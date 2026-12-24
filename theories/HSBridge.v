(** * HS-IV-C3-C, HS151-HS155: consuming the protocol line's definitions

    This round does not widen any execution domain.  The cross-review set
    three jobs: see what the protocol formalisation (HF) has changed under
    HS's feet, consume what HF has already defined instead of modelling it
    again, and say what the joint safety work (SD-II) needs from HS.

    What is machine-checked here is the one place where HF's work already
    reaches an HS definition: the reading of the Expect field.  HS-F68
    recorded that [HSHead.ExpectsContinue] compares a whole field value
    with [100-continue], while RFC 9110 10.1.1's Expect is a *list* of
    expectations.  HF reads it as a list - [mem s_100_continue
    (elems_lower s_expect (req_fields q))], with [Server.elems_lower] -
    so the question for HS is whether its own results survive that
    reading.  They do, and the two readings are related in one direction
    only, which is proved here.

    Everything else of HS152-HS155 is a registration, in the report: the
    dependency audit is [scripts/hs-deps.py], and RFC 9112 9 (framing and
    the persistent-connection duties) has no HF definition yet, so HS-O18
    stays open and nothing here replaces it with a model of HS's own. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Dead Ambiguity H1Ser FwdSer ReqFwd ESBytesRFC Server
  SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto HSRel HSResp HSKeep HSObs HSHead HSObl.
Import ListNotations.

(** ** HS153: the list reading of Expect

    A byte that no list parser treats specially: not a comma, not a
    DQUOTE, not optional whitespace. *)
Definition plain_byte (b : byte) : Prop :=
  b <> COMMA /\ b <> x22 /\ is_sp_htab b = false.

Lemma forall_rev {A} (P : A -> Prop) (l : list A) : Forall P l -> Forall P (rev l).
Proof.
  intros H. apply Forall_forall. intros x Hx.
  rewrite <- in_rev in Hx. exact (proj1 (Forall_forall P l) H x Hx).
Qed.

Lemma ltrim_plain u : Forall plain_byte u -> ltrim u = u.
Proof.
  destruct u as [|b u']; [reflexivity|].
  intros H. inversion H as [|? ? Hb _]; subst.
  destruct Hb as (_ & _ & Hs). cbn [ltrim]. rewrite Hs. reflexivity.
Qed.

Lemma trim_plain u : Forall plain_byte u -> trim u = u.
Proof.
  intros H. unfold trim. rewrite (ltrim_plain u H). unfold rtrim.
  rewrite (ltrim_plain (rev u) (forall_rev plain_byte u H)).
  apply rev_involutive.
Qed.

Lemma split_list_plain u : Forall plain_byte u -> split_list u = [u].
Proof.
  unfold split_list. induction u as [|b u' IH]; [reflexivity|].
  intros H. inversion H as [|? ? Hb Hu]; subst.
  destruct Hb as (Hc & Hq & _). cbn [split_list_aux].
  destruct (byte_eqb b COMMA) eqn:Ec;
    [exfalso; apply Hc, (proj1 (byte_eqb_eq b COMMA) Ec)|].
  destruct (byte_eqb b x22) eqn:Eq;
    [exfalso; apply Hq, (proj1 (byte_eqb_eq b x22) Eq)|].
  rewrite (IH Hu). reflexivity.
Qed.

Lemma elems_cons v vs : list_elems (v :: vs) = list_elems [v] ++ list_elems vs.
Proof.
  unfold list_elems. cbn [flat_map]. rewrite app_nil_r.
  rewrite map_app, filter_app. reflexivity.
Qed.

Lemma elems_single v : Forall plain_byte v -> v <> [] -> list_elems [v] = [v].
Proof.
  intros H Hv. unfold list_elems. cbn [flat_map]. rewrite app_nil_r.
  rewrite (split_list_plain v H). cbn [map filter].
  rewrite (trim_plain v H). destruct v as [|b v']; [contradiction|reflexivity].
Qed.

Lemma in_list_elems vals v : In v vals -> list_elems [v] = [v] -> In v (list_elems vals).
Proof.
  induction vals as [|w vals IH]; [contradiction|].
  intros [<-|Hin] He; rewrite elems_cons.
  - rewrite He. left; reflexivity.
  - apply in_or_app. right. exact (IH Hin He).
Qed.

(** Every byte of [100-continue] is plain, and [lower_byte] fixes each
    byte a list parser treats specially, so a value that lowercases to
    [100-continue] is plain throughout. *)
Lemma cont_byte_plain c : In c s_100_continue -> plain_byte c.
Proof.
  vm_compute. intros H.
  repeat (destruct H as [H|H];
          [subst; repeat split; (reflexivity || discriminate)|]).
  contradiction.
Qed.

Lemma lower_plain v : lower v = s_100_continue -> Forall plain_byte v.
Proof.
  intros Hl. apply Forall_forall. intros b Hb.
  assert (Hc : In (lower_byte b) s_100_continue).
  { rewrite <- Hl. unfold lower. apply in_map. exact Hb. }
  destruct (cont_byte_plain _ Hc) as (Hcm & Hdq & Hsp).
  repeat split.
  - intros ->. apply Hcm. reflexivity.
  - intros ->. apply Hdq. reflexivity.
  - destruct (is_sp_htab b) eqn:E; [|reflexivity].
    exfalso. apply orb_true_iff in E. destruct E as [E|E];
      apply byte_eqb_eq in E; subst; cbn in Hsp; discriminate.
Qed.

(** HF's reading: the expectation is an element of the Expect list. *)
Definition ExpectsContinueL (fs : list field) : Prop :=
  mem s_100_continue (elems_lower s_expect fs) = true.

(** One direction holds: a field value that *is* the expectation is also
    an element of the list. *)
Theorem expects_continue_list fs : ExpectsContinue fs -> ExpectsContinueL fs.
Proof.
  intros (v & Hin & Hl).
  assert (Hp : Forall plain_byte v) by exact (lower_plain v Hl).
  assert (Hv : v <> []).
  { intros ->. cbn in Hl. discriminate. }
  unfold ExpectsContinueL, mem, elems_lower.
  apply existsb_exists. exists (lower v). split.
  - apply in_map. exact (in_list_elems _ v Hin (elems_single v Hp Hv)).
  - rewrite Hl. apply bytes_eqb_eq. reflexivity.
Qed.

(** The other direction fails, which is HS-F68's gap, now in the form of
    the two readings rather than of one predicate: [HSObl.fs_exp_list]
    declares the expectation inside a list. *)
Theorem expects_continue_list_strict :
  ExpectsContinueL fs_exp_list /\ ~ ExpectsContinue fs_exp_list.
Proof.
  split; [vm_compute; reflexivity|exact expects_continue_list_gap].
Qed.

(** ** The sender obligation under HF's reading

    [ExpectSendOkL] asks of a send what 10.1.1 asks under the list
    reading.  Since the list reading recognises more field lists, the
    obligation is the stronger one. *)
Definition ExpectSendOkL (x : bytes) : Prop :=
  forall r rest close,
    Req lenient_req x r rest close -> ExpectsContinueL (req_fields r) -> req_body r <> [].

Theorem expect_send_ok_l_implies x : ExpectSendOkL x -> ExpectSendOk x.
Proof.
  intros H r rest close HR HE.
  exact (H r rest close HR (expects_continue_list _ HE)).
Qed.

(** A send that only the list reading catches: the HS-F68 field list on
    the wire, with no content. *)
Definition l_expect_l : bytes :=
  s_expect_sent ++ COLON :: (s_100_continue ++ [x2c; x20; x66; x6f; x6f]).
Definition msg_exp_l : bytes := SpecHead s_GET_m [x2f] [l_host; l_expect_l].
Definition fs_exp_l : list field :=
  [(s_Host, [x61]); (s_expect_sent, s_100_continue ++ [x2c; x20; x66; x6f; x6f])].

Lemma msg_exp_l_sends : SpecSends msg_exp_l.
Proof.
  exists s_GET_m, [x2f], [l_host; l_expect_l], fs_exp_l, [], [], [].
  split; [symmetry; apply app_nil_r|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [repeat (constructor; [apply matchb_spec; vm_compute; reflexivity|]); constructor|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [vm_compute; constructor|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  apply BB_none; vm_compute; reflexivity.
Qed.

Lemma spec_msg_exp_l :
  exists r rest close, spec lenient_req msg_exp_l = OAccept r rest close /\
                       req_fields r = fs_exp_l /\ req_body r = [].
Proof.
  eexists. eexists. eexists.
  split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

(** Parses of one byte string agree on field values only up to runs of
    spaces ([SpRun.req_sim], whose field component is [fs_sim]), so the
    statement about *every* parse needs that much: a plain value is its
    own squash, and squashed values are what parses share. *)
Lemma sq_plain u : Forall plain_byte u -> sq u = u.
Proof.
  induction u as [|b u' IH]; [reflexivity|].
  intros H. inversion H as [|? ? Hb Hu]; subst.
  destruct Hb as (_ & _ & Hs).
  assert (Hsp : isSP b = false).
  { unfold isSP. destruct (byte_eqb b SP) eqn:E; [|reflexivity].
    exfalso. unfold is_sp_htab in Hs. rewrite E in Hs. discriminate. }
  rewrite (sq_nsp b u' Hsp), (IH Hu). reflexivity.
Qed.

Lemma fs_sim_values nm fs fs' :
  fs_sim fs fs' -> map sq (field_values nm fs) = map sq (field_values nm fs').
Proof.
  intros H. induction H as [|f g fs fs' Hfg _ IH]; [reflexivity|].
  destruct Hfg as (Hn & Hv). unfold field_values in *. cbn [filter]. rewrite Hn.
  destruct (bytes_eqb (lower (fst g)) nm); cbn [map];
    [rewrite Hv, IH; reflexivity|exact IH].
Qed.

Lemma expects_continue_sim fs fs' :
  fs_sim fs fs' -> ExpectsContinue fs' ->
  exists v, In v (map sq (field_values s_expect fs)) /\ lower v = s_100_continue.
Proof.
  intros Hs (v & Hin & Hl). exists v. split; [|exact Hl].
  rewrite (fs_sim_values s_expect fs fs' Hs).
  rewrite <- (sq_plain v (lower_plain v Hl)). apply in_map. exact Hin.
Qed.

(** So the two obligations are not the same: this send meets the one HS
    stated and breaks the one HF's reading states. *)
Theorem expect_send_ok_l_stronger :
  ExpectSendOk msg_exp_l /\ ~ ExpectSendOkL msg_exp_l.
Proof.
  split.
  - intros r rest close HR HE.
    destruct spec_msg_exp_l as (r0 & rest0 & close0 & Es & Ef & _).
    destruct (req_unique lenient_req lenient_req msg_exp_l r rest close r0 rest0 close0
                HR (spec_accept lenient_req msg_exp_l r0 rest0 close0 Es))
      as ((_ & _ & _ & Efs & _) & _).
    exfalso.
    destruct (expects_continue_sim (req_fields r0) (req_fields r)
                (fs_sim_sym _ _ Efs) HE) as (v & Hv & Hl).
    rewrite Ef in Hv. vm_compute in Hv.
    destruct Hv as [<-|[]]. vm_compute in Hl. discriminate.
  - intros HO. destruct spec_msg_exp_l as (r & rest & close & Es & Ef & Eb).
    apply (HO r rest close (spec_accept lenient_req msg_exp_l r rest close Es)).
    + rewrite Ef. vm_compute. reflexivity.
    + exact Eb.
Qed.

(** ** HS153: this round's earlier results survive the swap

    The HS-IV-C3-A witness breaks the obligation under HF's reading too
    (it declares the bare value, which the list reading also recognises),
    and the HS-F61 witness meets it (its content is not empty, whatever
    the reading).  So the classification of both witnesses, and with it
    the HS-F61 and HS-F68 findings, does not depend on which reading of
    the Expect field is used. *)
Theorem msg_exp_breaks_expect_obligation_l :
  SpecSends msg_exp /\ ~ ExpectSendOkL msg_exp.
Proof.
  split; [exact msg_exp_sends|].
  intros HO. destruct spec_msg_exp as (r & rest & close & Es & Ef & Eb).
  apply (HO r rest close (spec_accept lenient_req msg_exp r rest close Es)).
  - rewrite Ef. exact (expects_continue_list fs_exp fs_exp_expects).
  - exact Eb.
Qed.

Theorem msg_exp_c_meets_expect_obligation_l :
  SpecSends msg_exp_c /\ ExpectsContinueL fs_exp_c /\ ExpectSendOkL msg_exp_c.
Proof.
  split; [exact msg_exp_c_sends|].
  split; [exact (expects_continue_list fs_exp_c fs_exp_c_expects)|].
  intros r rest close HR _.
  destruct spec_msg_exp_c as (r0 & rest0 & close0 & Es & Eb).
  destruct (req_unique lenient_req lenient_req msg_exp_c r rest close r0 rest0 close0
              HR (spec_accept lenient_req msg_exp_c r0 rest0 close0 Es))
    as ((_ & _ & _ & _ & Ebody & _) & _).
  rewrite Ebody, Eb. discriminate.
Qed.

(** ** HS155: the target theorem under the stronger sender class

    The sender class strengthened with HF's reading, and the domain built
    on it.  Both are smaller than this round's, so HS-IV-C3-B's theorem is
    inherited; the witness shows the domain is not empty. *)
Definition SpecSendsExpectL (x : bytes) : Prop := SpecSends x /\ ExpectSendOkL x.

Lemma spec_sends_expect_l_stronger :
  (forall x, SpecSendsExpectL x -> SpecSendsExpect x) /\
  ~ (forall x, SpecSendsExpect x -> SpecSendsExpectL x).
Proof.
  split.
  - intros x (Hs & Ho). split; [exact Hs|exact (expect_send_ok_l_implies x Ho)].
  - intros HA.
    destruct (HA msg_exp_l (conj msg_exp_l_sends (proj1 expect_send_ok_l_stronger)))
      as (_ & Ho).
    exact (proj2 expect_send_ok_l_stronger Ho).
Qed.

Definition NormExecEL (t : nexec) : Prop :=
  (forall k, k <= ne_n t -> Forall ExpectSendOkL (ne_ws t k)) /\ NormExec t.

Lemma norm_exec_el_e t : NormExecEL t -> NormExecE t.
Proof.
  intros (HE & HN). split; [|exact HN].
  intros k Lk. apply Forall_impl with (P := ExpectSendOkL); [|exact (HE k Lk)].
  intros x Hx. exact (expect_send_ok_l_implies x Hx).
Qed.

Theorem hs_norm_expect_l_no : HSNo NormExecEL ne_n nobs.
Proof.
  intros t C. exact (hs_norm_expect_no t (norm_exec_el_e t C)).
Qed.

Theorem hs_norm_expect_l_not_yes : ~ HSYes NormExecEL ne_n nobs.
Proof.
  intros (t & C & S). exact (hs_norm_expect_l_no t C S).
Qed.

Theorem hs_norm_expect_l_nonvacuous : NormExecEL t_wait.
Proof.
  destruct hs_norm_expect_nonvacuous as ((_ & HN) & _).
  split; [|exact HN].
  intros k _. cbn [ne_ws t_wait nwc_ws].
  constructor; [|constructor].
  exact (proj2 (proj2 msg_exp_c_meets_expect_obligation_l)).
Qed.

(** ** HS154: what the joint safety work needs from HS

    SD-II-D states its candidate property over a *joint* execution: both
    byte streams, with the response direction carrying bytes of its own
    and an attribution chain (which write produced a response, for which
    read, from which request).  HS's observation cannot answer any of
    that, and that is not a matter of degree: the response events of the
    normative-lifecycle domain do not appear in the observation at all.
    Any two states that differ only in what has been answered have the
    same observation. *)
Theorem npi_response_blind ws s ps cs f :
  npi ws (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s)
             (n_starts s) (n_open s) (n_heads s) ps cs f) = npi ws s.
Proof. destruct s; reflexivity. Qed.

(** So a correspondence between HS's domains and SD-II's joint executions
    has to come from an execution semantics that carries response bytes;
    HS does not build one here (the report registers this as HS-D5 and
    HS-D6, matching SD-II-D's U8).  What HS does have for that bridge is
    the request direction: on the sender side its class is [SpecSends],
    and the receiver's boundary conditions are the ones SD-II's R1 for
    the request direction asks for. *)
