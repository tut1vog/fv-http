(** * HAProxy as an intermediary: its forwarding policy and its relay

    The counterpart, for HAProxy 3.5.0 in front, of [NgxPolicy] (V04)
    and [RelayClose] (V01).  The request HAProxy writes to the server
    ([Pair.hap_fwd_req], what [h1_make_headers] writes) is stated as an
    explicit relation [HapPolicy rin rout] between the request HAProxy
    read ([HapFull.hap_full_mr]) and the request it writes, with the
    dimensions it may not touch kept apart from the ones it rewrites:

    - not authorised, preserved: method, target, content, the Host
      values (HAProxy does not rewrite Host: the visible difference from
      nginx's [NgxPolicy]), and every field whose name is not in
      [Pair.hap_req_hidden] (same values, same order);
    - authorised, as declared: the version becomes HTTP/1.1; the framing
      is regenerated, either [Transfer-Encoding: chunked], no
      Content-Length and the trailers HAProxy read, or Content-Length
      equal to the length of the content, no Transfer-Encoding and no
      trailers; the hop-by-hop fields [hap_removed] (Connection,
      Upgrade, TE, Proxy-Connection) are removed.

    - [hap_fwd_policy]: every write of [hap_fwd_req] satisfies
      [HapPolicy] against the request HAProxy read, for either framing.
    - [hap_relay_close]: HAProxy's relay with its connection lifecycle:
      read with [HapReq.hap_req], forward with [hap_fwd_req] while
      [Pair.hap_fwd_ok] holds, stop after a request the parser closes on
      ([c]: [Connection: close], HTTP/1.0 without keep-alive).
    - [hap_relay_close_policy], [hap_relay_close_count]: the relay's
      writes are, position by position, [HapPolicy] images of the
      requests it read ([hap_reads_close]); as many writes as forwarded
      reads.
    - [hap_reads_close_mr]: the forwarded reads are a prefix of what
      HAProxy's reader [hap_full_mr] takes off the connection.
    - [hap_relay_close_after_close]: after a request HAProxy closes on,
      nothing more is read or forwarded.
    - [hap_mid_chain_gen], [hap_mid_chain_semantic]: front end -> HAProxy
      -> any back end faithful on the "name: value" bytes; positionwise
      [Rb ∘ HapPolicy ∘ R_hap], and on [N_hmid Nb] the back end's logical
      requests have the front end's meaning under [InstH1.W_h1]: since
      HAProxy keeps Host, no declared rewrite of the authority is needed
      (contrast [NgxE2E.W_e2e]).
    - [hap_rfc_mid_semantic], [hap_hap_mid_semantic]: the RFC back end of
      any profile, and HAProxy behind HAProxy.
    - [hap_policy_witness]: one write with Host "a", a kept "x-a", a
      kept "Keep-Alive" and a hop-by-hop "Proxy-Connection": HAProxy
      forwards Host "a", "x-a" and "Keep-Alive" unchanged and drops
      "Proxy-Connection".

    The policy is a model of HAProxy's default configuration (no
    [http-request set-header] / [del-header]), read from the source, not
    derived from its C code here; the correspondence of [hap_fwd_req]
    and [hap_req] with the C code is the external assumption already
    listed for [Pair] and [HapFull] in docs/trusted-base.md.  Nothing
    here runs HAProxy: everything is a statement about the model. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun FwdSer H1Ser ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine Middle InstH1 SpFull NgxPolicy NgxE2E ScopeCompose.
From FvHttp Require HapReq HapFull.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The policy *)

Definition hap_kept (nm : bytes) : bool := negb (existsb (bytes_eqb nm) hap_req_hidden).

(** The hidden names HAProxy does not regenerate. *)
Definition hap_removed : list bytes := [s_connection; s2b "upgrade"; s2b "te"; s2b "proxy-connection"].

Definition HapPolicy (rin rout : request) : Prop :=
  (* not authorised: preserved *)
  req_method rout = req_method rin /\ req_target rout = req_target rin /\ req_body rout = req_body rin /\
  field_values s_host (req_fields rout) = field_values s_host (req_fields rin) /\
  (forall nm, hap_kept nm = true -> field_values nm (req_fields rout) = field_values nm (req_fields rin)) /\
  (* authorised, as declared *)
  req_version rout = (1, 1) /\
  ((field_values s_transfer_encoding (req_fields rout) = [s_chunked] /\
    field_values s_content_length (req_fields rout) = [] /\ req_trailers rout = req_trailers rin) \/
   (field_values s_transfer_encoding (req_fields rout) = [] /\
    field_values s_content_length (req_fields rout) = [dec (length (req_body rin))] /\ req_trailers rout = [])) /\
  (forall nm, In nm hap_removed -> field_values nm (req_fields rout) = []).

Lemma hap_kept_host : hap_kept s_host = true.
Proof. reflexivity. Qed.

Lemma hap_kept_neq a nm :
  existsb (bytes_eqb a) hap_req_hidden = true -> hap_kept nm = true -> bytes_eqb a nm = false.
Proof.
  intros Ha Hk. destruct (bytes_eqb a nm) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst. unfold hap_kept in Hk. rewrite Ha in Hk. discriminate.
Qed.

Lemma hap_removed_hidden nm : In nm hap_removed -> existsb (bytes_eqb nm) hap_req_hidden = true.
Proof. intros H. repeat (destruct H as [<-|H]; [reflexivity|]). destruct H. Qed.

Lemma hap_removed_not nm a :
  In nm hap_removed -> In a [s_transfer_encoding; s_content_length] -> bytes_eqb a nm = false.
Proof.
  intros H Ha. repeat (destruct H as [<-|H]; [repeat (destruct Ha as [<-|Ha]; [reflexivity|]); destruct Ha|]). destruct H.
Qed.

Lemma lower_te' : lower (fst te_hdr) = s_transfer_encoding.
Proof. reflexivity. Qed.
Lemma lower_cl' n : lower (fst (cl_hdr n)) = s_content_length.
Proof. reflexivity. Qed.

(** ** One write *)

Theorem hap_fwd_policy part m u v fs chunked b tr :
  HapPolicy (mkRequest m u v fs b tr) (qw_full (hap_fwd_req part m u fs chunked b tr)).
Proof.
  set (ds := drop_names hap_req_hidden fs).
  assert (Dc : field_values s_content_length ds = []) by apply (drop_names_values _ _ _ hap_hidden_cl).
  assert (Dt : field_values s_transfer_encoding ds = []) by apply (drop_names_values _ _ _ hap_hidden_te).
  assert (Dk : forall nm, hap_kept nm = true -> field_values nm ds = field_values nm fs).
  { intros nm Hk. apply drop_names_kept. unfold hap_kept in Hk. destruct (existsb _ _); [discriminate|reflexivity]. }
  assert (Dr : forall nm, In nm hap_removed -> field_values nm ds = []).
  { intros nm Hn. apply drop_names_values, hap_removed_hidden, Hn. }
  assert (Kt : forall nm, hap_kept nm = true -> bytes_eqb s_transfer_encoding nm = false)
    by (intros; apply hap_kept_neq; [reflexivity|assumption]).
  assert (Kc : forall nm, hap_kept nm = true -> bytes_eqb s_content_length nm = false)
    by (intros; apply hap_kept_neq; [reflexivity|assumption]).
  unfold HapPolicy, hap_fwd_req. fold ds.
  destruct chunked; unfold qw_full; cbn [qw_m qw_t qw_fs qw_fr qw_body qtr req_method req_target
    req_version req_fields req_body req_trailers].
  - repeat split.
    + rewrite (fv_app_nil s_host _ te_hdr) by reflexivity. apply Dk, hap_kept_host.
    + intros nm Hk. rewrite (fv_app_nil nm _ te_hdr) by (rewrite lower_te'; exact (Kt nm Hk)). exact (Dk nm Hk).
    + left. split; [|split; [|reflexivity]].
      * rewrite fv_app_te, Dt. reflexivity.
      * rewrite (fv_app_nil s_content_length _ te_hdr) by reflexivity. exact Dc.
    + intros nm Hn. rewrite (fv_app_nil nm _ te_hdr)
        by (rewrite lower_te'; apply hap_removed_not; [exact Hn|left; reflexivity]). exact (Dr nm Hn).
  - repeat split.
    + rewrite (fv_app_nil s_host _ (cl_hdr (length b))) by reflexivity. apply Dk, hap_kept_host.
    + intros nm Hk. rewrite (fv_app_nil nm _ (cl_hdr (length b))) by (rewrite lower_cl'; exact (Kc nm Hk)).
      exact (Dk nm Hk).
    + right. split; [|split; [|reflexivity]].
      * rewrite (fv_app_nil s_transfer_encoding _ (cl_hdr (length b))) by reflexivity. exact Dt.
      * rewrite fv_app_cl, Dc. reflexivity.
    + intros nm Hn. rewrite (fv_app_nil nm _ (cl_hdr (length b)))
        by (rewrite lower_cl'; apply hap_removed_not; [exact Hn|right; left; reflexivity]). exact (Dr nm Hn).
Qed.

(** ** The relay *)

(** What HAProxy forwards for the request [q] it read: the framing it
    regenerates is chunked when the request it read was. *)
Definition hap_fwd_of (part : bytes -> list bytes) (q : request) : qwrite :=
  hap_fwd_req part (req_method q) (req_target q) (req_fields q) (chunked_of (req_fields q)) (req_body q) (req_trailers q).

Definition hap_ok_of (q : request) : bool :=
  hap_fwd_ok (req_method q) (req_target q) (req_fields q) (chunked_of (req_fields q)) (req_trailers q).

Lemma hap_fwd_of_policy part q : HapPolicy q (qw_full (hap_fwd_of part q)).
Proof. destruct q as [m t v fs b tr]. apply hap_fwd_policy. Qed.

Lemma hap_fwd_of_ok part q :
  (forall b, concat (part b) = b) -> hap_ok_of q = true -> qw_ok (hap_fwd_of part q).
Proof. intros Hp Ho. apply (proj1 (hap_fwd_is_qser part _ _ _ _ _ _ Ho (fun _ => Hp _))). Qed.

Lemma hap_fwd_of_front part q :
  (forall b, concat (part b) = b) -> hap_ok_of q = true -> hap_front (hap_fwd_of part q).
Proof. intros Hp Ho. do 7 eexists. split; [reflexivity|]. split; [exact Ho|]. intros _. apply Hp. Qed.

Fixpoint hap_reads_close (fuel : nat) (x : bytes) : list request :=
  match fuel with
  | 0 => []
  | S f =>
      match HapFull.hap_full_mr x with
      | MAcc q r c => if hap_ok_of q then q :: (if c then [] else hap_reads_close f r) else []
      | _ => []
      end
  end.

Fixpoint hap_relay_close (part : bytes -> list bytes) (fuel : nat) (x : bytes) : list qwrite :=
  match fuel with
  | 0 => []
  | S f =>
      match HapFull.hap_full_mr x with
      | MAcc q r c =>
          if hap_ok_of q then hap_fwd_of part q :: (if c then [] else hap_relay_close part f r) else []
      | _ => []
      end
  end.

(** In terms of [HapReq.hap_req]: the read loop of the relay. *)
Lemma hap_relay_close_unfold part f x :
  hap_relay_close part (S f) x =
  match HapReq.hap_req x with
  | HapReq.RAccept m u v fs b tr r c =>
      if hap_fwd_ok m u fs (chunked_of fs) tr
      then hap_fwd_req part m u fs (chunked_of fs) b tr :: (if c then [] else hap_relay_close part f r)
      else []
  | _ => []
  end.
Proof. cbn [hap_relay_close]. unfold HapFull.hap_full_mr. destruct (HapReq.hap_req x); reflexivity. Qed.

Theorem hap_relay_close_policy part fuel : forall x,
  Forall2 (fun rin w => HapPolicy rin (qw_full w)) (hap_reads_close fuel x) (hap_relay_close part fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [constructor|].
  cbn [hap_reads_close hap_relay_close].
  destruct (HapFull.hap_full_mr x) as [q r c| |]; try constructor.
  destruct (hap_ok_of q); [|constructor].
  constructor; [apply hap_fwd_of_policy|]. destruct c; [constructor|apply IH].
Qed.

(** No request is made up: as many writes as forwarded reads. *)
Corollary hap_relay_close_count part fuel x :
  length (hap_relay_close part fuel x) = length (hap_reads_close fuel x).
Proof. symmetry. exact (Forall2_length (hap_relay_close_policy part fuel x)). Qed.

Theorem hap_relay_close_front part fuel : (forall b, concat (part b) = b) -> forall x,
  Forall hap_front (hap_relay_close part fuel x).
Proof.
  intros Hp. induction fuel as [|f IH]; intros x; [constructor|].
  cbn [hap_relay_close]. destruct (HapFull.hap_full_mr x) as [q r c| |]; try constructor.
  destruct (hap_ok_of q) eqn:O; [|constructor].
  constructor; [apply hap_fwd_of_front; assumption|]. destruct c; [constructor|apply IH].
Qed.

Corollary hap_relay_close_ok part fuel x :
  (forall b, concat (part b) = b) -> Forall qw_ok (hap_relay_close part fuel x).
Proof. intros Hp. eapply Forall_impl; [apply hap_front_ok|]. apply hap_relay_close_front, Hp. Qed.

Theorem hap_reads_close_mr fuel : forall x,
  is_prefix (hap_reads_close fuel x) (mstream HapFull.hap_full_mr fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [hap_reads_close mstream].
  destruct (HapFull.hap_full_mr x) as [q r c| |]; try (exists 0; reflexivity).
  destruct (hap_ok_of q); [|exists 0; reflexivity].
  destruct c.
  - exists 1. reflexivity.
  - destruct (IH r) as [k Hk]. exists (S k). cbn [firstn]. rewrite Hk. reflexivity.
Qed.

(** After a request the connection closes on, nothing more is read or
    forwarded. *)
Theorem hap_relay_close_after_close part f x q r :
  HapFull.hap_full_mr x = MAcc q r true ->
  length (hap_reads_close (S f) x) <= 1 /\ length (hap_relay_close part (S f) x) <= 1.
Proof.
  intros E. cbn [hap_reads_close hap_relay_close]. rewrite E.
  destruct (hap_ok_of q); cbn; lia.
Qed.

(** ** The chain front end -> HAProxy -> back end *)

Definition R_hmid (Rb : request -> request -> Prop) (r3 r1 : request) : Prop :=
  exists rin rout, Rb r3 rout /\ HapPolicy rin rout /\ HapFull.R_hap rin r1.

Definition hap_hop2 (part : bytes -> list bytes) (fuel : nat) (ws : list qwrite) : list qwrite :=
  hap_relay_close part fuel (qstream ws).

Section Gen.
  Variable mr : mreader request byte.
  Variable Rb : request -> request -> Prop.
  Hypothesis Hb : faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr.

  Theorem hap_mid_chain_gen part fuel fuel2 ws :
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    prefix_by (R_hmid Rb) (mstream mr fuel2 (qstream_sp (hap_hop2 part fuel ws))) (map qw_full ws).
  Proof.
    intros Hws Hp. set (ws2 := hap_hop2 part fuel ws).
    pose proof (hop_mstream _ _ _ _ _ Hb ws2 (hap_relay_close_ok part fuel _ Hp) fuel2) as H3.
    pose proof (Forall2_prefix_by _ _ _ (Forall2_flip _ _ _ (hap_relay_close_policy part fuel (qstream ws)))) as H2.
    pose proof (prefix_by_map2 (fun rout rin => HapPolicy rin rout) (fun w rin => HapPolicy rin (qw_full w))
                  qw_full (fun r => r) _ _ (fun a b H => H) H2) as H2'.
    rewrite map_id in H2'.
    pose proof (is_prefix_prefix_by_l _ _ _ _ (hap_reads_close_mr fuel (qstream ws))
                  (hop_mstream _ _ _ _ _ HapFull.hap_full_exact ws Hws fuel)) as H1.
    pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ H3 H2') H1) as T.
    eapply prefix_by_impl; [|exact T].
    intros r3 r1 (rin & (rout & Hs & Hpol) & Hn). exists rin, rout. auto.
  Qed.
End Gen.

(** The observation scope across HAProxy: header fields (not trailers)
    that HAProxy's reader keeps ([HapFull.keep_hap]), that its writer
    does not regenerate ([hap_kept]), and that the back end keeps. *)
Definition N_hmid (Nb : bytes -> Prop) (n : h1_name) : Prop :=
  fst n = false /\ HapFull.keep_hap (snd n) = true /\ hap_kept (snd n) = true /\ Nb (snd n).

Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Lemma hmid_meaning Rb Nb i r3 r1 e e' :
    BackSem Rb Nb -> R_hmid Rb r3 r1 -> req_version r1 = (1, 1) ->
    same_meaning _ _ _ _ _ _ W_h1 (N_hmid Nb) (h1_lreq_of conn orgs i r3 e) (h1_lreq_of conn orgs i r1 e').
  Proof.
    intros HB (rin & rout & Hr & (Pm & Pt & Pb & Ph & Pk & Pv & _) & (Nm & Nt & Nv & Nb' & Nh & Nf)) V1.
    destruct (HB _ _ Hr) as (Sm & St & Sv & Sb & Sh & Sf).
    unfold same_meaning, h1_lreq_of, h1_content, h1_auth, h1_fields, W_h1.
    cbn [lr_content lr_auth lr_fields lr_id lr_org rw_content rw_auth rw_field].
    split; [rewrite Sm, St, Sv, Sb, Pm, Pt, Pb, Pv, Nm, Nt, Nb', V1; reflexivity|].
    split; [rewrite Sh, Ph, Nh; reflexivity|].
    split; [|split; reflexivity].
    intros [trl nm] (Htrl & Hh & Hk & Hn). cbn in Htrl, Hh, Hk, Hn. subst trl.
    rewrite (Sf nm Hn), (Pk nm Hk), (Nf nm Hh). reflexivity.
  Qed.

  Theorem hap_mid_chain_semantic mr Rb Nb part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    Semantic _ _ _ _ _ _ W_h1 (N_hmid Nb) (chain_read O conn orgs mr fuel2 (hap_hop2 part fuel ws)) (h1_sent O conn orgs ws).
  Proof.
    intros Hb HB Hws Hp. unfold Semantic, chain_read, h1_sent.
    pose proof (hap_mid_chain_gen mr Rb Hb part fuel fuel2 ws Hws Hp) as H.
    assert (V : Forall (fun r => req_version r = (1, 1)) (map qw_full ws)).
    { apply Forall_map. apply Forall_forall. intros w _. reflexivity. }
    pose proof (prefix_by_Forall_r _ _ _ _ H V) as H'.
    rewrite <- (mstream_at_fst _ _ mr fuel2 _ 0) in H'.
    replace (map qw_full ws) with (map (fun we => qw_full (fst we)) (ends qw_bytes ws 0)) in H'
      by (rewrite <- (map_map fst qw_full), ends_fst; reflexivity).
    apply prefix_by_unmap in H'.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H').
    intros i [r3 e] [w e'] [He Hv]. cbn in He, Hv |- *. eapply hmid_meaning; eassumption.
  Qed.

  (** The RFC back end of any profile. *)
  Corollary hap_rfc_mid_semantic q part fuel fuel2 ws :
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    Semantic _ _ _ _ _ _ W_h1 (N_hmid (fun _ => True))
      (h1_read_sp O conn orgs q fuel2 (hap_hop2 part fuel ws)) (h1_sent O conn orgs ws).
  Proof. apply (hap_mid_chain_semantic (spec_full_mr q) req_sim (fun _ => True)); [apply spec_full_exact_sp|apply req_sim_back]. Qed.

  (** HAProxy behind HAProxy. *)
  Corollary hap_hap_mid_semantic part fuel fuel2 ws :
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    Semantic _ _ _ _ _ _ W_h1 (N_hmid (fun nm => HapFull.keep_hap nm = true))
      (HapFull.hap_read_sp O conn orgs fuel2 (hap_hop2 part fuel ws)) (h1_sent O conn orgs ws).
  Proof.
    apply (hap_mid_chain_semantic HapFull.hap_full_mr HapFull.R_hap (fun nm => HapFull.keep_hap nm = true));
      [apply HapFull.hap_full_exact_sp|apply hap_back].
  Qed.
End Hop.

(** ** What HAProxy changes, and what it does not

    One write with Host "a", "x-a", "Keep-Alive" and "Proxy-Connection".
    HAProxy forwards Host "a" (nginx would write its configured value),
    "x-a" and "Keep-Alive" unchanged (nginx removes Keep-Alive), and
    drops "Proxy-Connection". *)
Definition w_hpol : qwrite :=
  mkQw hex (s2b "GET") (s2b "/") [(s2b "Host", s2b "a"); (s2b "x-a", s2b "1"); (s2b "Keep-Alive", s2b "5");
                                  (s2b "Proxy-Connection", s2b "x")] QLen [].

Theorem hap_policy_witness :
  qw_ok w_hpol /\
  exists w2, hap_hop2 (fun d => [d]) 2 [w_hpol] = [w2] /\
    field_values s_host (req_fields (qw_full w2)) = [s2b "a"] /\
    field_values s_host (req_fields (qw_full w2)) = field_values s_host (req_fields (qw_full w_hpol)) /\
    field_values (s2b "x-a") (req_fields (qw_full w2)) = [s2b "1"] /\
    field_values (s2b "keep-alive") (req_fields (qw_full w2)) = [s2b "5"] /\
    field_values (s2b "proxy-connection") (req_fields (qw_full w_hpol)) = [s2b "x"] /\
    field_values (s2b "proxy-connection") (req_fields (qw_full w2)) = [].
Proof.
  split.
  - split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]].
    cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. split; reflexivity.
  - eexists. split; [vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.
