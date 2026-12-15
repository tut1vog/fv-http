(** * HAProxy 3.5.0 header lines under the "trusted" hardening profile

    [HapHeaders] transcribes [h1_headers_to_hdr_list] (src/h1.c, tag
    v3.5.0) for a connection with the "untrusted" hardening profile.  A
    connection with the "trusted" profile ([HTTP_HRD_TRUSTED_DEFAULT] =
    [HTTP_HRD_NONE], include/haproxy/http-t.h:323; the default "auto"
    choice for a client on a loopback, private, link-local or UNIX
    address) runs the same code with every [http_harden(...)] false.  This
    file transcribes the branches that then change:

    - obs-fold (src/h1.c:926 and :1019): instead of rejecting, the CR LF
      (or the bare LF) is overwritten with SP and the continuation is read
      as part of the value; the SP/HTAB that starts the continuation stays
      as received.  On an empty value (:926) the value simply starts after
      the fold;
    - CTL bytes other than NUL, CR, LF in a value are kept (:1001);
    - names with '_' are kept ([HTTP_HRD_DEL_USCORE_HDR_NAM], :1078);
    - Content-Length (src/http.c:790): a leading zero is trimmed from the
      cleaned value instead of rejected (:826), and a repeated equal value
      is merged (:852).

    Results:
    - [hap_trusted_conservative]: on every header section the untrusted
      model accepts, the trusted model accepts with the same flags, the
      same rest, and the same fields once the lines with '_' in the name
      (which the untrusted profile drops) are removed.  With
      [hap_headers_refines] this gives [hap_trusted_fields]: whatever
      [Fields hap_profile] reads (and [index_all] accepts), the trusted
      profile reads alike.
    - Witnesses of what the trusted profile adds, each against the
      untrusted model: [trusted_fold], [trusted_ctl], [trusted_uscore],
      [trusted_cl_zero], [trusted_cl_dup].  [trusted_fold_htab] is a
      departure from [hap_profile_trusted]: a fold that starts with HTAB
      leaves that HTAB inside the value, while RFC 9112 §5.2 (and so
      [Fields] with [unfold_obs_fold]) replaces the whole obs-fold by SP.

    What is not here: the request level ([HapReq]) under the trusted
    profile, where [HTTP_HRD_REJ_CL_TE] and [HTTP_HRD_REJ_LCASE_METHOD]
    are off too; and a refinement of the trusted machine against a
    relation of its own (the fold semantics above is not one of the
    deviations [Deviation.v] can express). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation HapReqLine HapHeaders.
Import ListNotations.

(** ** Content-Length without [REJ_CL_LEAD_ZERO] and [REJ_CL_DUP] *)

Fixpoint cl_digits_t (fuel : nat) (first : bool) (cl : N) (w : bytes) (x : bytes) : option (N * bytes * bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      match x with
      | c :: x' =>
          if is_dig c then
            (* a leading zero: [word.ptr = n], the cleaned value restarts *)
            let w := if (cl =? 0)%N && negb first then [] else w in
            if (ullong_max / 10 <? cl)%N then None
            else if (ullong_max <? cl * 10 + dval c)%N then None
            else cl_digits_t f false (cl * 10 + dval c)%N (c :: w) x'
          else if first then None else Some (cl, rev w, x)
      | [] => if first then None else Some (cl, rev w, [])
      end
  end.

Fixpoint cl_loop_t (fuel : nat) (prev : option N) (x : bytes) : option (N * bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      match x with
      | [] => None
      | c :: x' =>
          if hap_lws c then cl_loop_t f prev x'
          else
            match cl_digits_t (S (length x)) true 0 [] x with
            | None => None
            | Some (cl, w, r) =>
                match cl_tail r with
                | None => None
                | Some (more, r') =>
                    match prev with
                    | Some b => if negb (cl =? b)%N then None else
                                if more then cl_loop_t f (Some cl) r' else Some (cl, w)
                    | None => if more then cl_loop_t f (Some cl) r' else Some (cl, w)
                    end
                end
            end
      end
  end.

Definition cl_parse_t (prev : option N) (v : bytes) : option (N * bytes * bool) :=
  match cl_loop_t (S (length v)) prev v with
  | None => None
  | Some (cl, w) => Some (cl, w, match prev with None => true | Some _ => false end)
  end.

(** ** Indexing: [index] without the '_' rule *)

Definition index_t (tlr : bool) (s : ix) (f : field) : option (ix * list field) :=
  let (n, v) := f in
  if ieq n s_transfer_encoding then
    match te_parse s v with None => None | Some s' => Some (s', [(n, v)]) end
  else if ieq n s_content_length then
    match cl_parse_t (ix_clen s) v with
    | None => None
    | Some (cl, w, true) => Some (set_clen s cl, [(n, w)])
    | Some (cl, w, false) => Some (s, [])
    end
  else if ieq n s_connection then
    let (s', v') := conn_parse (negb tlr) s v in
    if is_nil v' then Some (s', []) else Some (s', [(n, v')])
  else if ieq n s_upgrade then
    let (s', v') := upg_parse (negb tlr) s v in
    if is_nil v' then Some (s', []) else Some (s', [(n, v')])
  else if negb (ix_resp s) && ieq n s_host then
    match ix_host s with
    | None => if auth_forbidden v then None else Some (set_host s v, [(n, v)])
    | Some h => if ieq2 v h then Some (s, []) else None
    end
  else Some (s, [(n, v)]).

(** ** The line machine *)

(** [TL2Lws n v pad]: a line ended, [pad] is what the C code writes over
    the line end if the next line turns out to be a fold: SP SP for CR LF,
    SP for a bare LF. *)
Inductive tst :=
| TFirst
| TName (n : bytes)
| TL1Sp (n : bytes)
| TL1Lf (n : bytes)
| TL1Lws (n : bytes)
| TVal (n v : bytes)
| TL2Lf (n v : bytes)
| TL2Lws (n v pad : bytes)
| TLastLf.

Inductive tstep_res :=
| TNx (st : tst)
| TFin
| TBad
| TEmit (f : field) (k : tstep_res).

Definition tname_step (n : bytes) (c : byte) : tstep_res :=
  if hap_tok c then TNx (TName (c :: n))
  else if byte_eqb c COLON then (if is_nil n then TBad else TNx (TL1Sp n))
  else TBad.

(** [http_msg_hdr_val2] without [REJ_CTL_IN_HDR]: only NUL is rejected
    ([err_pos = -2]). *)
Definition tval_step (n v : bytes) (c : byte) : tstep_res :=
  if (bnat c <? 32) || (bnat c =? 127) then
    if byte_eqb c x00 then TBad
    else if byte_eqb c CR then TNx (TL2Lf n v)
    else if byte_eqb c LF then TNx (TL2Lws n v [SP])
    else TNx (TVal n (c :: v))
  else TNx (TVal n (c :: v)).

Definition tfirst_step (c : byte) : tstep_res :=
  if negb (hap_crlf c) then tname_step [] c
  else if byte_eqb c CR then TNx TLastLf
  else TFin.

Definition tstep (st : tst) (c : byte) : tstep_res :=
  match st with
  | TFirst => tfirst_step c
  | TName n => tname_step n c
  | TL1Sp n =>
      if hap_spht c then TNx (TL1Sp n)
      else if negb (hap_crlf c) then tval_step n [] c
      else if byte_eqb c CR then TNx (TL1Lf n)
      else TNx (TL1Lws n)
  | TL1Lf n => if byte_eqb c LF then TNx (TL1Lws n) else TBad
  | TL1Lws n =>
      if hap_spht c then TNx (TL1Sp n)                 (* h1.c:926, then H1_MSG_HDR_L1_SP *)
      else TEmit (rev n, []) (tfirst_step c)
  | TVal n v => tval_step n v c
  | TL2Lf n v => if byte_eqb c LF then TNx (TL2Lws n v [SP; SP]) else TBad
  | TL2Lws n v pad =>
      if hap_spht c then TNx (TVal n (c :: pad ++ v))  (* h1.c:1019, then H1_MSG_HDR_VAL *)
      else TEmit (rev n, ctrim (rev v)) (tfirst_step c)
  | TLastLf => if byte_eqb c LF then TFin else TBad
  end.

Fixpoint trun (tlr : bool) (fuel : nat) (st : tst) (s : ix) (acc : list field) (x : bytes) : hres :=
  match fuel with
  | 0 => HMore
  | S f =>
      match x with
      | [] => HMore
      | c :: x' =>
          let fix go (k : tstep_res) (s : ix) (acc : list field) : hres :=
            match k with
            | TNx st' => trun tlr f st' s acc x'
            | TFin => HDone s (rev acc) x'
            | TBad => HErr
            | TEmit fl k' =>
                match index_t tlr s fl with
                | None => HErr
                | Some (s', o) => go k' s' (rev o ++ acc)
                end
            end in
          go (tstep st c) s acc
      end
  end.

Definition hap_headers_t (tlr : bool) (s : ix) (x : bytes) : hres := trun tlr (S (length x)) TFirst s [] x.

Fixpoint tgo (tlr : bool) (f : nat) (x' : bytes) (k : tstep_res) (s : ix) (acc : list field) : hres :=
  match k with
  | TNx st' => trun tlr f st' s acc x'
  | TFin => HDone s (rev acc) x'
  | TBad => HErr
  | TEmit fl k' =>
      match index_t tlr s fl with
      | None => HErr
      | Some (s', o) => tgo tlr f x' k' s' (rev o ++ acc)
      end
  end.

Lemma trun_cons tlr f st s acc c x : trun tlr (S f) st s acc (c :: x) = tgo tlr f x (tstep st c) s acc.
Proof.
  simpl. generalize (tstep st c) s acc. induction t as [st'| | |fl k IH]; intros s0 acc0; try reflexivity.
  simpl. destruct (index_t tlr s0 fl) as [[s' o]|]; [apply IH|reflexivity].
Qed.

(** ** Conservativity *)

Definition no_us (f : field) : bool := negb (has_us (fst f)).

Lemma cl_digits_t_ok fuel : forall first cl w x r,
  cl_digits fuel first cl w x = Some r -> cl_digits_t fuel first cl w x = Some r.
Proof.
  induction fuel as [|f IH]; intros first cl w x r H; [discriminate|].
  cbn [cl_digits] in H. cbn [cl_digits_t].
  destruct x as [|c x']; [exact H|].
  destruct (is_dig c); [|exact H].
  destruct ((cl =? 0)%N && negb first && rej_cl_lead_zero) eqn:Ez.
  - discriminate.
  - 
    assert (Ew : (if (cl =? 0)%N && negb first then [] else w) = w).
    { unfold rej_cl_lead_zero in Ez. rewrite andb_true_r in Ez. rewrite Ez. reflexivity. }
    rewrite Ew. destruct (ullong_max / 10 <? cl)%N; [discriminate|].
    destruct (ullong_max <? cl * 10 + dval c)%N; [discriminate|]. apply IH, H.
Qed.

Lemma cl_loop_t_ok fuel : forall prev x r, cl_loop fuel prev x = Some r -> cl_loop_t fuel prev x = Some r.
Proof.
  induction fuel as [|f IH]; intros prev x r H; [discriminate|].
  cbn [cl_loop] in H. cbn [cl_loop_t].
  destruct x as [|c x']; [exact H|].
  destruct (hap_lws c); [apply IH, H|].
  destruct (cl_digits (S (length (c :: x'))) true 0 [] (c :: x')) as [[[cl w] r0]|] eqn:Ed; [|discriminate].
  rewrite (cl_digits_t_ok _ _ _ _ _ _ Ed).
  destruct (cl_tail r0) as [[more r']|]; [|exact H].
  destruct prev as [b|].
  - unfold rej_cl_dup in H. rewrite orb_true_r in H. discriminate.
  - destruct more; [apply IH, H|exact H].
Qed.

Lemma cl_parse_t_ok prev v r : cl_parse prev v = Some r -> cl_parse_t prev v = Some r.
Proof.
  unfold cl_parse, cl_parse_t. intros H.
  destruct (cl_loop (S (length v)) prev v) as [[cl w]|] eqn:E; [|discriminate].
  rewrite (cl_loop_t_ok _ _ _ _ E). exact H.
Qed.

Lemma lower_us b : byte_eqb (lower_byte b) x5f = byte_eqb b x5f.
Proof. destruct b; reflexivity. Qed.

Lemma has_us_lower n : has_us (lower n) = has_us n.
Proof.
  unfold has_us, lower. induction n as [|b n IH]; [reflexivity|].
  cbn [map existsb]. rewrite lower_us, IH. reflexivity.
Qed.

(** A name with '_' is none of the names [index] looks at. *)
Lemma ieq_us n t : has_us n = true -> has_us t = false -> ieq n t = false.
Proof.
  intros Hn Ht. unfold ieq. destruct (bytes_eqb (lower n) t) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. rewrite <- E, has_us_lower, Hn in Ht. discriminate.
Qed.

Lemma filter_name n (o : list field) : has_us n = false -> Forall (fun f => fst f = n) o -> filter no_us o = o.
Proof.
  intros Hn H. induction H as [|[a b] o Ha _ IH]; [reflexivity|].
  cbn [fst] in Ha. subst a. cbn [filter]. unfold no_us at 1. cbn [fst]. rewrite Hn, IH. cbn [negb]. reflexivity.
Qed.

Lemma index_t_ok tlr s f s' o : index tlr s f = Some (s', o) ->
  exists o', index_t tlr s f = Some (s', o') /\ filter no_us o' = o.
Proof.
  destruct f as [n v]. unfold index, index_t. intros H.
  destruct (has_us n) eqn:Eu.
  - injection H as <- <-.
    rewrite !(ieq_us n _ Eu) by reflexivity. rewrite andb_false_r.
    exists [(n, v)]. split; [reflexivity|]. cbn [filter]. unfold no_us. cbn [fst]. rewrite Eu. reflexivity.
  - assert (K : forall o, Forall (fun f => fst f = n) o -> Some (s', o) = Some (s', o) ->
                exists o', Some (s', o) = Some (s', o') /\ filter no_us o' = o).
    { intros o0 Ho _. exists o0. split; [reflexivity|]. exact (filter_name n o0 Eu Ho). }
    destruct (ieq n s_transfer_encoding).
    { destruct (te_parse s v); [|discriminate]. injection H as <- <-. apply K; auto. }
    destruct (ieq n s_content_length).
    { destruct (cl_parse (ix_clen s) v) as [[[cl w] b]|] eqn:Ec; [|discriminate].
      rewrite (cl_parse_t_ok _ _ _ Ec). destruct b; injection H as <- <-; apply K; auto. }
    destruct (ieq n s_connection).
    { destruct (conn_parse (negb tlr) s v) as [s1 v1].
      destruct (is_nil v1); injection H as <- <-; apply K; auto. }
    destruct (ieq n s_upgrade).
    { destruct (upg_parse (negb tlr) s v) as [s1 v1].
      destruct (is_nil v1); injection H as <- <-; apply K; auto. }
    destruct (negb (ix_resp s) && ieq n s_host).
    { destruct (ix_host s) as [h|].
      - destruct (ieq2 v h); [|discriminate]. injection H as <- <-. apply K; auto.
      - destruct (auth_forbidden v); [discriminate|]. injection H as <- <-. apply K; auto. }
    injection H as <- <-. apply K; auto.
Qed.

(** The untrusted state a trusted state stands for: the pad is forgotten. *)
Definition proj (t : tst) : hst :=
  match t with
  | TFirst => HFirst
  | TName n => HName n
  | TL1Sp n => HL1Sp n
  | TL1Lf n => HL1Lf n
  | TL1Lws n => HL1Lws n
  | TVal n v => HVal n v
  | TL2Lf n v => HL2Lf n v
  | TL2Lws n v _ => HL2Lws n v
  | TLastLf => HLastLf
  end.

(** Where the untrusted step does not fail, the trusted step does the same. *)
Inductive RR : hstep_res -> tstep_res -> Prop :=
| RR_nx t : RR (HNx (proj t)) (TNx t)
| RR_fin : RR HFin TFin
| RR_bad k : RR HBad k
| RR_emit fl k k' : RR k k' -> RR (HEmit fl k) (TEmit fl k').

Lemma rr_first c : RR (first_step c) (tfirst_step c).
Proof.
  unfold first_step, tfirst_step, name_step, tname_step.
  destruct (negb (hap_crlf c)); [|destruct (byte_eqb c CR)];
    [destruct (hap_tok c); [|destruct (byte_eqb c COLON); [destruct (is_nil [])|]]| |];
    first [exact (RR_nx (TName _)) | exact (RR_nx (TL1Sp _)) | exact (RR_nx TLastLf) | constructor].
Qed.

Lemma rr_val n v c : RR (val_step n v c) (tval_step n v c).
Proof.
  unfold val_step, tval_step.
  destruct ((bnat c <? 32) || (bnat c =? 127)); [|exact (RR_nx (TVal _ _))].
  destruct (byte_eqb c x00); [constructor|].
  destruct (byte_eqb c CR); [exact (RR_nx (TL2Lf _ _))|].
  destruct (byte_eqb c LF); [exact (RR_nx (TL2Lws _ _ _))|].
  destruct (byte_eqb c HTAB); [exact (RR_nx (TVal _ _))|constructor].
Qed.

Lemma rr_step t c : RR (hstep (proj t) c) (tstep t c).
Proof.
  destruct t; cbn [proj hstep tstep].
  - apply rr_first.
  - unfold name_step, tname_step. destruct (hap_tok c); [exact (RR_nx (TName _))|].
    destruct (byte_eqb c COLON); [destruct (is_nil n); [constructor|exact (RR_nx (TL1Sp _))]|constructor].
  - destruct (hap_spht c); [exact (RR_nx (TL1Sp _))|].
    destruct (negb (hap_crlf c)); [apply rr_val|].
    destruct (byte_eqb c CR); [exact (RR_nx (TL1Lf _))|exact (RR_nx (TL1Lws _))].
  - destruct (byte_eqb c LF); [exact (RR_nx (TL1Lws _))|constructor].
  - destruct (hap_spht c); [constructor|]. constructor. apply rr_first.
  - apply rr_val.
  - destruct (byte_eqb c LF); [exact (RR_nx (TL2Lws _ _ _))|constructor].
  - destruct (hap_spht c); [constructor|]. constructor. apply rr_first.
  - destruct (byte_eqb c LF); constructor.
Qed.

Lemma filter_rev {A} (p : A -> bool) l : filter p (rev l) = rev (filter p l).
Proof.
  induction l as [|a l IH]; [reflexivity|]. cbn [rev filter].
  rewrite filter_app, IH. cbn [filter]. destruct (p a); [reflexivity|apply app_nil_r].
Qed.

Lemma trun_sim tlr f : forall t s acc acc' x s' fs r,
  filter no_us acc' = acc -> hrun tlr f (proj t) s acc x = HDone s' fs r ->
  exists fs', trun tlr f t s acc' x = HDone s' fs' r /\ filter no_us fs' = fs.
Proof.
  induction f as [|f IH]; intros t s acc acc' x s' fs r Ha H; [discriminate|].
  destruct x as [|c x]; [discriminate|].
  rewrite hrun_cons in H. rewrite trun_cons.
  generalize (rr_step t c). revert s acc acc' Ha H.
  generalize (hstep (proj t) c) (tstep t c).
  intros k k' s0 acc acc' Ha H Hr. revert s0 acc acc' Ha H.
  induction Hr as [t'| |k0|fl k0 k0' Hr IHr]; intros s0 acc acc' Ha H; cbn [hgo tgo] in *.
  - exact (IH t' s0 acc acc' x s' fs r Ha H).
  - injection H as <- <- <-. exists (rev acc'). split; [reflexivity|]. rewrite filter_rev, Ha. reflexivity.
  - discriminate.
  - destruct (index tlr s0 fl) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_t_ok _ _ _ _ _ Ei) as (o' & Ei' & Ho). rewrite Ei'.
    apply (IHr s1 (rev o ++ acc)); [|exact H].
    rewrite filter_app, filter_rev, Ho, Ha. reflexivity.
Qed.

(** Every header section the untrusted model accepts, the trusted model
    accepts alike: same flags, same rest, and the same fields once the
    names with '_' are left out. *)
Theorem hap_trusted_conservative tlr s x s' fs r :
  hap_headers tlr s x = HDone s' fs r ->
  exists fs', hap_headers_t tlr s x = HDone s' fs' r /\ filter no_us fs' = fs.
Proof. exact (trun_sim tlr (S (length x)) TFirst s [] [] x s' fs r eq_refl). Qed.

(** The same, from the RFC relation: whatever [Fields hap_profile] reads
    and [index_all] accepts, the trusted profile reads alike. *)
Theorem hap_trusted_fields tlr s x fs0 r s' fs first :
  Fields hap_profile (hpos tlr) None first x fs0 r -> index_all tlr s fs0 = Some (s', fs) ->
  exists fs', hap_headers_t tlr s x = HDone s' fs' r /\ filter no_us fs' = fs.
Proof.
  intros HF Hi. apply hap_trusted_conservative.
  apply (proj2 (hap_headers_refines tlr s x s' fs r first)). exists fs0. split; assumption.
Qed.

(** ** What the trusted profile adds *)

Section Witnesses.
  Local Open Scope string_scope.
  Import String.StringSyntax.

  (** obs-fold: CR LF becomes SP SP, the continuation's SP stays. *)
  Example trusted_fold :
    hap_headers false ix0 (s2b "a: b" ++ [CR; LF; SP] ++ s2b "c" ++ [CR; LF; CR; LF]) = HErr /\
    hap_headers_t false ix0 (s2b "a: b" ++ [CR; LF; SP] ++ s2b "c" ++ [CR; LF; CR; LF])
    = HDone ix0 [(s2b "a", s2b "b   c")] [].
  Proof. vm_compute. split; reflexivity. Qed.

  (** A fold that starts with HTAB leaves the HTAB in the value. *)
  Example trusted_fold_htab :
    hap_headers_t false ix0 (s2b "a: b" ++ [CR; LF; HTAB] ++ s2b "c" ++ [CR; LF; CR; LF])
    = HDone ix0 [(s2b "a", s2b "b" ++ [SP; SP; HTAB] ++ s2b "c")] [].
  Proof. vm_compute. reflexivity. Qed.

  (** The RFC replaces the whole obs-fold by SP ([unfold_obs_fold]), so
      no reading of the line by [Fields] puts an HTAB there. *)
  Lemma trusted_fold_htab_not_sp k :
    s2b "b" ++ [SP; SP; HTAB] ++ s2b "c" <> s2b "b" ++ repeat SP k ++ s2b "c".
  Proof.
    intros E. apply (f_equal (fun l => nth 3 l SP)) in E.
    destruct k as [|[|[|k]]]; cbn in E; discriminate.
  Qed.

  (** A control byte other than NUL, CR, LF stays in the value. *)
  Example trusted_ctl :
    hap_headers false ix0 (s2b "a: b" ++ [x01] ++ s2b "c" ++ [CR; LF; CR; LF]) = HErr /\
    hap_headers_t false ix0 (s2b "a: b" ++ [x01] ++ s2b "c" ++ [CR; LF; CR; LF])
    = HDone ix0 [(s2b "a", s2b "b" ++ [x01] ++ s2b "c")] [].
  Proof. vm_compute. split; reflexivity. Qed.

  (** A name with '_' is kept. *)
  Example trusted_uscore :
    hap_headers false ix0 (s2b "A_b: 1" ++ [CR; LF; CR; LF]) = HDone ix0 [] [] /\
    hap_headers_t false ix0 (s2b "A_b: 1" ++ [CR; LF; CR; LF]) = HDone ix0 [(s2b "A_b", s2b "1")] [].
  Proof. vm_compute. split; reflexivity. Qed.

  (** A leading zero in Content-Length is trimmed. *)
  Example trusted_cl_zero :
    hap_headers false ix0 (s2b "Content-Length: 05" ++ [CR; LF; CR; LF]) = HErr /\
    hap_headers_t false ix0 (s2b "Content-Length: 05" ++ [CR; LF; CR; LF])
    = HDone (set_clen ix0 5) [(s2b "Content-Length", s2b "5")] [].
  Proof. vm_compute. split; reflexivity. Qed.

  (** A repeated equal Content-Length is merged into the first. *)
  Example trusted_cl_dup :
    hap_headers false ix0 (s2b "Content-Length: 5" ++ [CR; LF] ++ s2b "content-length: 5" ++ [CR; LF; CR; LF]) = HErr /\
    hap_headers_t false ix0 (s2b "Content-Length: 5" ++ [CR; LF] ++ s2b "content-length: 5" ++ [CR; LF; CR; LF])
    = HDone (set_clen ix0 5) [(s2b "Content-Length", s2b "5")] [].
  Proof. vm_compute. split; reflexivity. Qed.

  (** A different repeated value is still rejected. *)
  Example trusted_cl_conflict :
    hap_headers_t false ix0 (s2b "Content-Length: 5" ++ [CR; LF] ++ s2b "content-length: 6" ++ [CR; LF; CR; LF]) = HErr.
  Proof. vm_compute. reflexivity. Qed.
End Witnesses.
