(** * What a proxy changes before forwarding a request (RFC 9112 §3.2.2, RFC 9110 §7.6.2, §9.3.7)

    Two obligations of a forwarding proxy that [H1Ser.fwd] leaves out.

    - Host (RFC 9112 §3.2.2): "When a proxy receives a request with an
      absolute-form of request-target, the proxy MUST ignore the received
      Host header field (if any) and instead replace it with the host
      information of the request-target.  A proxy that forwards such a
      request MUST generate a new Host field value based on the received
      request-target rather than forward the received Host field value."
      [host_rewrite] does that.  [proxy_host_agrees]: after the rewrite,
      every back end, whatever its profile, finds in Host the authority of
      the target.  So a back end that (against RFC 9112 §3.2.2) routes on
      Host and one that routes on the target agree: a Host/target
      disagreement cannot cross a conforming proxy.

    - Max-Forwards (RFC 9110 §7.6.2): for TRACE and OPTIONS a proxy that
      receives 0 does not forward and answers itself; otherwise it
      forwards the value decremented, and it never generates the field
      (§9.3.7).  [mf_step] is that decision.  [mf_chain_ends]: a TRACE or
      OPTIONS request carrying Max-Forwards n reaches a final recipient
      after at most n proxies. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main H1Ser.
Import ListNotations.

(** ** Field-list helpers *)

Definition drop_named (nm : bytes) (fs : list field) : list field :=
  filter (fun f => negb (bytes_eqb (lower (fst f)) nm)) fs.

Lemma field_values_drop nm fs : field_values nm (drop_named nm fs) = [].
Proof.
  unfold field_values, drop_named. induction fs as [|[n v] fs IH]; [reflexivity|]. simpl.
  destruct (bytes_eqb (lower n) nm) eqn:E; simpl; [exact IH|rewrite E; exact IH].
Qed.

Lemma field_values_kept_gen nm opts fs :
  field_values nm (kept opts fs) = if hop opts nm then [] else field_values nm fs.
Proof.
  unfold field_values, kept. induction fs as [|[n v] fs IH]; [destruct (hop opts nm); reflexivity|]. simpl.
  destruct (bytes_eqb (lower n) nm) eqn:E.
  - apply bytes_eqb_eq in E. subst nm.
    destruct (hop opts (lower n)) eqn:H; simpl; [exact IH|]. assert (R : bytes_eqb (lower n) (lower n) = true) by (apply bytes_eqb_eq; reflexivity). rewrite R. simpl. f_equal. exact IH.
  - destruct (hop opts (lower n)); simpl; [exact IH|]. rewrite E. exact IH.
Qed.

(** ** Host *)

Definition s_Host : bytes := [x48; x6f; x73; x74].

Definition host_rewrite (r : request) : request :=
  match target_authority (req_target r) with
  | Some a => mkRequest (req_method r) (req_target r) (req_version r)
                ((s_Host, a) :: drop_named s_host (req_fields r)) (req_body r) (req_trailers r)
  | None => r
  end.

Lemma host_rewrite_target r : req_target (host_rewrite r) = req_target r.
Proof. unfold host_rewrite. destruct (target_authority (req_target r)); reflexivity. Qed.

Lemma host_rewrite_host r a : target_authority (req_target r) = Some a ->
  field_values s_host (req_fields (host_rewrite r)) = [a].
Proof.
  intros E. unfold host_rewrite. rewrite E. cbn [req_fields].
  change ((s_Host, a) :: drop_named s_host (req_fields r)) with ([(s_Host, a)] ++ drop_named s_host (req_fields r)).
  rewrite field_values_app, field_values_drop. reflexivity.
Qed.

Lemma ser_ok_host_one f : ser_ok f = true -> length (field_values s_host (req_fields f)) = 1.
Proof.
  unfold ser_ok. intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[[[[[_ _] _] _] _] _] Hho] _] _] _] _].
  unfold host_ok in Hho. rewrite !andb_true_iff, orb_true_iff in Hho.
  destruct Hho as [[_ [E|E]] _]; apply Nat.eqb_eq in E; [discriminate E|exact E].
Qed.

Lemma fwd_host ps r :
  field_values s_host (req_fields (fwd ps r)) =
  if hop (conn_options (req_fields r)) s_host then [] else field_values s_host (req_fields r).
Proof.
  unfold fwd. cbn [req_fields]. rewrite fwd_fields_split, !field_values_app, field_values_kept_gen.
  destruct (is_nil (req_body r)); simpl; rewrite ?app_nil_r; reflexivity.
Qed.

Theorem proxy_host_agrees q ps r a y :
  target_authority (req_target r) = Some a ->
  ser_ok (fwd ps (host_rewrite r)) = true ->
  exists f' c, spec q (ser (fwd ps (host_rewrite r)) ++ y) = OAccept f' y c /\
    effective_authority f' = Some a /\ map sq (field_values s_host (req_fields f')) = [sq a].
Proof.
  intros Ea Hok. pose proof (ser_ok_host_one _ Hok) as Hone.
  destruct (ser_all_profiles q _ y Hok) as (f' & c & E & (_ & Ht & _ & Hf & _ & _)).
  exists f', c. split; [exact E|]. split.
  - unfold effective_authority. rewrite <- Ht. cbn [fwd req_target]. rewrite host_rewrite_target, Ea. reflexivity.
  - rewrite <- (field_values_sim s_host _ _ Hf). rewrite fwd_host in *.
    destruct (hop (conn_options (req_fields (host_rewrite r))) s_host); [discriminate Hone|].
    rewrite (host_rewrite_host r a Ea). reflexivity.
Qed.

(** ** Max-Forwards *)

Definition s_TRACE : bytes := [x54; x52; x41; x43; x45].
Definition s_max_forwards : bytes := [x6d; x61; x78; x2d; x66; x6f; x72; x77; x61; x72; x64; x73].
Definition s_Max_Forwards : bytes := [x4d; x61; x78; x2d; x46; x6f; x72; x77; x61; x72; x64; x73].

(** Max-Forwards = 1*DIGIT, which is the grammar of Content-Length. *)
Definition mf_value (fs : list field) : option nat :=
  match field_values s_max_forwards fs with
  | [v] => if matchb content_length v then Some (decimal_value v) else None
  | _ => None
  end.

Definition mf_applies (m : bytes) : bool := bytes_eqb m s_TRACE || bytes_eqb m s_OPTIONS.

(** [None]: do not forward; answer as the final recipient. *)
Definition mf_step (r : request) : option request :=
  if mf_applies (req_method r) then
    match mf_value (req_fields r) with
    | Some 0 => None
    | Some (S n) =>
        Some (mkRequest (req_method r) (req_target r) (req_version r)
                (drop_named s_max_forwards (req_fields r) ++ [(s_Max_Forwards, dec n)])
                (req_body r) (req_trailers r))
    | None => Some r
    end
  else Some r.

Lemma mf_step_method r r' : mf_step r = Some r' -> req_method r' = req_method r.
Proof.
  unfold mf_step. destruct (mf_applies (req_method r)); [destruct (mf_value (req_fields r)) as [[|n]|]|];
    intros E; try discriminate E; injection E as <-; reflexivity.
Qed.

Theorem mf_zero_answers r : mf_applies (req_method r) = true -> mf_value (req_fields r) = Some 0 ->
  mf_step r = None.
Proof. intros Hm Hv. unfold mf_step. rewrite Hm, Hv. reflexivity. Qed.

Theorem mf_decrements r n r' : mf_applies (req_method r) = true -> mf_value (req_fields r) = Some (S n) ->
  mf_step r = Some r' -> mf_value (req_fields r') = Some n.
Proof.
  intros Hm Hv E. unfold mf_step in E. rewrite Hm, Hv in E. injection E as <-. cbn [req_fields].
  unfold mf_value. rewrite field_values_app, field_values_drop.
  destruct (dec_ok n) as [Hc Hd]. remember (dec n) as d eqn:Ed.
  simpl. apply matchb_spec in Hc. rewrite Hc, Hd. reflexivity.
Qed.

(** RFC 9110 §9.3.7: "A proxy MUST NOT generate a Max-Forwards header
    field while forwarding a request unless that request was received
    with a Max-Forwards field." *)
Theorem mf_not_generated r r' : field_values s_max_forwards (req_fields r) = [] ->
  mf_step r = Some r' -> field_values s_max_forwards (req_fields r') = [].
Proof.
  intros H E. unfold mf_step, mf_value in E. rewrite H in E.
  destruct (mf_applies (req_method r)); injection E as <-; exact H.
Qed.

(** A chain of [k] proxies, each applying [mf_step]. *)
Fixpoint chain (k : nat) (r : request) : option request :=
  match k with
  | 0 => Some r
  | S k' => match mf_step r with Some r' => chain k' r' | None => None end
  end.

Theorem mf_chain_ends n r : mf_applies (req_method r) = true -> mf_value (req_fields r) = Some n ->
  chain (S n) r = None.
Proof.
  revert r. induction n as [|n IH]; intros r Hm Hv.
  - simpl. rewrite (mf_zero_answers r Hm Hv). reflexivity.
  - cbn [chain]. destruct (mf_step r) as [r'|] eqn:E; [|reflexivity].
    apply IH; [rewrite (mf_step_method r r' E); exact Hm|exact (mf_decrements r n r' Hm Hv E)].
Qed.

(** ** The whole proxy *)

Definition proxy_fwd (ps : bytes) (r : request) : option request :=
  if negb (te_plain (req_fields r)) then None else
  match mf_step r with
  | Some r' => Some (fwd ps (host_rewrite r'))
  | None => None
  end.

(** A request with a transfer coding other than chunked is not forwarded
    (its content would lose the coding). *)
Theorem proxy_fwd_te_plain ps r f : proxy_fwd ps r = Some f -> te_plain (req_fields r) = true.
Proof. unfold proxy_fwd. destruct (te_plain (req_fields r)); [reflexivity|discriminate]. Qed.
