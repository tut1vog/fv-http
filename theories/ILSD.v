(** * IL171–IL180 (file ILSD): interoperability languages and the SD request-smuggling definitions

    [ILExec] connected the IL languages with the ES contract.  This
    file goes one step further, to the SD v1.0 definitions of message
    ownership and boundary safety, through the existing SD theorems on
    executions: [SDMsg.h1_exec_msg_provfree] (the SD trace of every
    execution satisfies [ProvFree P_h1]), [SDTransChain.exec_hop_si],
    [SDTransChain.exec_hop_excl] (the hop of an execution has [HopSI]
    and [Exclusive]) and [SDConsolidate.bv_excl] / [SDAudit.BoundaryViolation].
    Those theorems take a message-end function [me] with two premises,
    [SDMsg.MsgFaithful] and [SDMsg.MsgStable].  Nothing SD is assumed
    here: the premises are derived; the SD definitions are unchanged.

    - IL171 audit: three boundaries.  The parser's remainder [r]; the
      position the execution consumes to ([CompTrace.SReadAcc] moves by
      [length (avail s) - length r]); the SD message end [me].  With
      [me_rem mr x := length x - length r] the SD message record of
      every execution is its consumption record, for every reader
      ([recm_rem_recf]); the two may differ from the true message end
      (closing reads that discard, [SDMsg.closing_read_adequate]).
    - IL172 [me_rem]: the message end read off the reader's acceptance.
    - IL173 [rem_faithful_iff]: for a faithful reader, [me_rem] is a
      faithful message end exactly when no accepted read discards bytes
      after the write ([NoDiscard]); IL persistence under [pkeep] gives
      [NoDiscard] ([pers_nodiscard]), so [pers_msgfaithful].
    - IL174 [stable_msgstable]: [accept_stable] gives [MsgStable] for
      [me_rem], for every reader.
    - IL175 [il_sd_safe]: [CompatP L (fone (pkeep mr))] and
      [accept_stable mr]: for every execution with writes in [L], the SD
      trace satisfies [ProvFree P_h1], the hop has [HopSI] and
      [Exclusive], no [BoundaryViolation], and the message record is the
      consumption record.  Nonempty writes come from [WF].
    - IL176 [il_sd_boundary]: the SD boundary statement alone.
    - IL177 the three layers.  Under stability, Strong and Persistent
      coincide under [pkeep] ([strong_stable_pers]), so Strong suffices
      ([il_sd_safe_strong]).  The Weak layer gives a faithful, stable
      reader ([ILExec.faithful_iff_weak]) but not the message end:
      [mr_skip1] closes one byte after the write; [me_rem] is not a
      faithful message end for it, another function is
      ([skip_needs_me]); with a message end supplied, the SD
      conclusions follow ([il_sd_safe_w]).
    - IL178 RFC instances: every profile, on [ILp fam_spec]
      ([spec_sd_safe]), on any sublanguage ([spec_sd_safe_sub]: [qw_ok],
      [Sat qw_ok]), and on the independent receiver grammar
      [ILRecv.RecvBO] ([e2e_recv]).
    - IL179 what IL does not give ([integrity_boundary]): boundary
      safety without content integrity beyond the observation
      ([ILExec.bad_full]: right boundaries, wrong version); boundary
      safety without continued reading ([ILExec.mr_cl]: at most one
      request); the Weak layer without a message end ([mr_skip1]).
    - IL180 [sd_closure], and [e2e_recv]: from the receiver grammar to
      [~ BoundaryViolation] on every execution.

    Model only: nothing is run against an implementation. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun ReqFwd CompSpec CompStream CompRefine CompTrace CompInst InstH1.
From FvHttp Require Import SDCorrespondence SDCarrier SDH1 SDMsg SDTrans SDGeneric SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILProfile ILSender ILRecv ILExec.
Import ListNotations.

(** ** IL172: the message end read off the acceptance *)

Definition me_rem {Q A : Type} (mr : mreader Q A) (x : list A) : nat :=
  match mr x with MAcc _ r _ => length x - length r | _ => 0 end.

Section Gen.
  Variables (A W Q Q' : Type) (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.

  (** ** IL171: the message record of [me_rem] is the consumption record *)
  Theorem recm_rem_recf h : SDMsg.Exec A W Q' wb P mr h -> recm A W Q' wb (me_rem mr) h = recf A W Q' h.
  Proof.
    induction 1 as [|s h e s' X IH St]; [reflexivity|].
    rewrite (recm_cons A W Q' wb (me_rem mr) s' s h), (recf_cons A W Q' s' s h), IH.
    destruct (Nat.eqb (length (s_got A W Q' s')) (length (s_got A W Q' s))) eqn:E; [reflexivity|].
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B Em|s B Em|s|s B Em];
      cbn [s_got s_pos] in *; rewrite ?Nat.eqb_refl in E; try discriminate E.
    unfold me_rem. rewrite Em. reflexivity.
  Qed.

  (** ** IL173 *)
  Definition NoDiscard : Prop := forall w y q r c, P w -> mr (wb w ++ y) = MAcc q r c -> r = y.

  Theorem rem_faithful_iff : faithful_tr wb view R P mr -> (MsgFaithful A W Q' wb P mr (me_rem mr) <-> NoDiscard).
  Proof.
    intros [_ Hf]. split.
    - intros H w y q r c Pw E. pose proof (H w y q r c Pw E) as M. unfold me_rem in M. rewrite E, length_app in M.
      destruct (Hf w y q r c Pw E) as [_ [Hr|(_ & y1 & ->)]]; [exact Hr|].
      rewrite length_app in M. destruct y1 as [|b y1]; [reflexivity|cbn in M; lia].
    - intros H w y q r c Pw E. unfold me_rem. rewrite E, (H w y q r c Pw E), length_app. lia.
  Qed.

  (** ** IL174 *)
  Theorem stable_msgstable : accept_stable mr -> MsgStable A Q' mr (me_rem mr).
  Proof.
    intros Hs x z q r c E. unfold me_rem. rewrite E, (Hs x z q r c E), !length_app. lia.
  Qed.

  (** With any message end the two premises give the SD conclusions. *)
  Theorem sd_safe_me me s t :
    faithful_tr wb view R P mr -> accept_stable mr ->
    MsgFaithful A W Q' wb P mr me -> MsgStable A Q' mr me -> (forall w, P w -> wb w <> []) ->
    SDMsg.Exec A W Q' wb P mr (s :: t) ->
    ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends A W wb (s_fwd A W Q' s)) (recm A W Q' wb me (s :: t))) /\
    HopSI (h1hop A W Q' wb me (s :: t) s) /\ Exclusive (hr (h1hop A W Q' wb me (s :: t) s)) /\
    ~ BoundaryViolation (h1hop A W Q' wb me (s :: t) s).
  Proof.
    intros Hf Hs Hm Hms Hne X.
    pose proof (h1_exec_msg_provfree A W Q Q' wb view R P mr Hf Hs me Hm Hms s t Hne X) as PF.
    pose proof (exec_hop_si A W Q Q' wb view R P mr Hf Hs me Hm s t X) as SI.
    pose proof (exec_hop_excl A W Q Q' wb view R P mr Hf Hs me Hm s t Hne X) as XB.
    split; [exact PF|split; [exact SI|split; [exact XB|]]].
    intros BV. apply (proj1 (bv_excl _ XB) BV), SI.
  Qed.
End Gen.

(** ** IL173 for the IL: persistence gives [NoDiscard] *)

Theorem pers_nodiscard L mr : CompatP L (fone (pkeep mr)) -> NoDiscard byte qwrite V qw_bytes L mr.
Proof.
  intros [_ Hp] w y q r c Lw E. specialize (Hp tt w y Lw). change (rcv (fone (pkeep mr)) tt) with (pkeep mr) in Hp.
  unfold pkeep in Hp. rewrite E in Hp. destruct q as [[m t] b]. injection Hp as _ _ _ ->. reflexivity.
Qed.

Theorem pers_msgfaithful L mr : CompatP L (fone (pkeep mr)) -> accept_stable mr ->
  MsgFaithful byte qwrite V qw_bytes L mr (me_rem mr).
Proof.
  intros Hc Hs. destruct (proj2 (es_contract_iff L mr) (conj Hc Hs)) as (F & _ & _).
  apply (rem_faithful_iff byte qwrite V V qw_bytes qw_view eq L mr F). apply pers_nodiscard, Hc.
Qed.

Lemma compat_ne L mr : CompatP L (fone (pkeep mr)) -> forall w, L w -> qw_bytes w <> [].
Proof.
  intros [Hn Hp] w Lw E. specialize (Hp tt w [] Lw). change (rcv (fone (pkeep mr)) tt) with (pkeep mr) in Hp.
  rewrite E in Hp. specialize (Hn tt). change (pkeep mr [] = None) in Hn. cbn [app] in Hp. rewrite Hn in Hp. discriminate Hp.
Qed.

(** ** IL175–IL176 *)

Theorem il_sd_safe L mr s t :
  CompatP L (fone (pkeep mr)) -> accept_stable mr ->
  SDMsg.Exec byte qwrite V qw_bytes L mr (s :: t) ->
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s)) (recm byte qwrite V qw_bytes (me_rem mr) (s :: t))) /\
  HopSI (h1hop byte qwrite V qw_bytes (me_rem mr) (s :: t) s) /\
  Exclusive (hr (h1hop byte qwrite V qw_bytes (me_rem mr) (s :: t) s)) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem mr) (s :: t) s) /\
  recm byte qwrite V qw_bytes (me_rem mr) (s :: t) = recf byte qwrite V (s :: t).
Proof.
  intros Hc Hs X. destruct (proj2 (es_contract_iff L mr) (conj Hc Hs)) as (F & _ & _).
  destruct (sd_safe_me byte qwrite V V qw_bytes qw_view eq L mr (me_rem mr) s t F Hs
              (pers_msgfaithful L mr Hc Hs) (stable_msgstable byte V mr Hs) (compat_ne L mr Hc) X) as (A1 & A2 & A3 & A4).
  split; [exact A1|split; [exact A2|split; [exact A3|split; [exact A4|]]]].
  exact (recm_rem_recf byte qwrite V qw_bytes L mr _ X).
Qed.

Corollary il_sd_boundary L mr s t :
  CompatP L (fone (pkeep mr)) -> accept_stable mr ->
  SDMsg.Exec byte qwrite V qw_bytes L mr (s :: t) ->
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem mr) (s :: t) s).
Proof. intros Hc Hs X. exact (proj1 (proj2 (proj2 (proj2 (il_sd_safe L mr s t Hc Hs X))))). Qed.

(** ** IL177: the three layers *)

Theorem strong_stable_pers L mr :
  sub L (ILs (fone (pkeep mr))) -> accept_stable mr -> sub L (ILp (fone (pkeep mr))).
Proof.
  intros H Hs w Lw [] y. change (pkeep mr (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y)).
  destruct (H w Lw tt) as [Hw Ha]. specialize (Hw []). specialize (Ha []).
  change (pkeep mr (qw_bytes w ++ []) <> None) in Ha.
  change (match pkeep mr (qw_bytes w ++ []) with
          | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ (r = [] \/ r = [])
          | None => True end) in Hw.
  destruct (pkeep mr (qw_bytes w ++ [])) as [[[[m t] b] r]|] eqn:E; [|contradiction Ha; reflexivity].
  destruct Hw as (-> & -> & -> & Hr). assert (r = []) as -> by (destruct Hr; assumption).
  destruct (keep_some _ _ _ _ _ _ E) as (c & E1). rewrite app_nil_r in E1.
  pose proof (Hs _ y _ _ _ E1) as E2. cbn [app] in E2. unfold pkeep. rewrite E2. reflexivity.
Qed.

Theorem il_sd_safe_strong L mr s t :
  WF (fone (pkeep mr)) -> sub L (ILs (fone (pkeep mr))) -> accept_stable mr ->
  SDMsg.Exec byte qwrite V qw_bytes L mr (s :: t) ->
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem mr) (s :: t) s).
Proof.
  intros Hn H Hs X. apply (il_sd_boundary L mr s t); [|exact Hs|exact X].
  apply compatP_iff. split; [exact Hn|]. apply strong_stable_pers; assumption.
Qed.

(** The Weak layer: a faithful, stable reader still needs a message end. *)
Theorem il_sd_safe_w L mr me s t :
  WF (fone (pclose mr)) -> sub L (ILw (fone (pclose mr))) -> CloseOK L mr -> accept_stable mr ->
  MsgFaithful byte qwrite V qw_bytes L mr me -> MsgStable byte V mr me -> (forall w, L w -> qw_bytes w <> []) ->
  SDMsg.Exec byte qwrite V qw_bytes L mr (s :: t) ->
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes me (s :: t) s).
Proof.
  intros Hn Hw Hc Hs Hm Hms Hne X. pose proof (proj2 (faithful_iff_weak L mr) (conj Hn (conj Hw Hc))) as F.
  exact (proj2 (proj2 (proj2 (sd_safe_me byte qwrite V V qw_bytes qw_view eq L mr me s t F Hs Hm Hms Hne X)))).
Qed.

(** Accept one byte after the write and close. *)
Definition mr_skip1 : mrd := fun x =>
  if pre (qw_bytes w0) x && Nat.ltb (length (qw_bytes w0)) (length x)
  then MAcc (qw_view w0) (skipn (S (length (qw_bytes w0))) x) true else MMore.

Definition me_w0 (x : bytes) : nat := if pre (qw_bytes w0) x then length (qw_bytes w0) else 0.

Lemma pre_app_long p x z : length p <= length x -> pre p (x ++ z) = pre p x.
Proof. intros L. unfold pre. rewrite firstn_app. replace (length p - length x) with 0 by lia. rewrite app_nil_r. reflexivity. Qed.

Lemma pre_len p x : pre p x = true -> length p <= length x.
Proof.
  unfold pre. intros E. apply bytes_eqb_eq in E. rewrite <- E, length_firstn. lia.
Qed.

Theorem skip_needs_me :
  faithful_tr qw_bytes qw_view eq L0 mr_skip1 /\ accept_stable mr_skip1 /\
  WF (fone (pclose mr_skip1)) /\ sub L0 (ILw (fone (pclose mr_skip1))) /\ CloseOK L0 mr_skip1 /\
  ~ sub L0 (ILs (fone (pkeep mr_skip1))) /\
  ~ MsgFaithful byte qwrite V qw_bytes L0 mr_skip1 (me_rem mr_skip1) /\
  MsgFaithful byte qwrite V qw_bytes L0 mr_skip1 me_w0 /\ MsgStable byte V mr_skip1 me_w0.
Proof.
  assert (Nil : mr_skip1 [] = MMore) by (unfold mr_skip1; rewrite (pre_nil _ w0_ne); reflexivity).
  assert (Acc : forall x q r c, mr_skip1 x = MAcc q r c ->
             pre (qw_bytes w0) x = true /\ length (qw_bytes w0) < length x /\ q = qw_view w0 /\
             r = skipn (S (length (qw_bytes w0))) x /\ c = true).
  { intros x q r c. unfold mr_skip1.
    destruct (pre (qw_bytes w0) x) eqn:E1; [|discriminate]. destruct (Nat.ltb_spec (length (qw_bytes w0)) (length x)) as [Lt|]; [|discriminate].
    intros H. injection H as <- <- <-. auto. }
  assert (F : faithful_tr qw_bytes qw_view eq L0 mr_skip1).
  { split; [intros q r c E; rewrite Nil in E; discriminate E|].
    intros w y q r c -> E. destruct (Acc _ _ _ _ E) as (_ & Lt & -> & -> & ->). split; [reflexivity|right].
    split; [reflexivity|]. rewrite length_app in Lt. destruct y as [|b y]; [cbn in Lt; lia|].
    exists [b]. rewrite skipn_app, skipn_all2 by lia. replace (S (length (qw_bytes w0)) - length (qw_bytes w0)) with 1 by lia.
    reflexivity. }
  assert (Hst : accept_stable mr_skip1).
  { intros x z q r c E. destruct (Acc _ _ _ _ E) as (Pr & Lt & -> & -> & ->). unfold mr_skip1.
    rewrite pre_app_long, Pr by lia. rewrite length_app.
    destruct (Nat.ltb_spec (length (qw_bytes w0)) (length x + length z)) as [_|]; [|lia]. cbn [andb].
    rewrite skipn_app. replace (S (length (qw_bytes w0)) - length x) with 0 by lia. reflexivity. }
  assert (Ay : mr_skip1 (qw_bytes w0 ++ [x00]) = MAcc (qw_view w0) [] true).
  { unfold mr_skip1. rewrite pre_app, length_app. cbn [length].
    destruct (Nat.ltb_spec (length (qw_bytes w0)) (length (qw_bytes w0) + 1)); [|lia]. cbn [andb].
    rewrite skipn_app, skipn_all2 by lia. replace (S (length (qw_bytes w0)) - length (qw_bytes w0)) with 1 by lia. reflexivity. }
  destruct (proj1 (faithful_iff_weak L0 mr_skip1) F) as (Hn & Hw & Hc).
  split; [exact F|split; [exact Hst|split; [exact Hn|split; [exact Hw|split; [exact Hc|split; [|split; [|split]]]]]]].
  - intros H. destruct (H w0 eq_refl tt) as [_ Ha]. apply (Ha []). change (pkeep mr_skip1 (qw_bytes w0 ++ []) = None).
    unfold pkeep, mr_skip1. rewrite app_nil_r.
    destruct (Nat.ltb_spec (length (qw_bytes w0)) (length (qw_bytes w0))); [lia|]. rewrite andb_false_r. reflexivity.
  - intros H. apply (rem_faithful_iff byte qwrite V V qw_bytes qw_view eq L0 mr_skip1 F) in H.
    specialize (H w0 [x00] _ _ _ eq_refl Ay). discriminate H.
  - intros w y q r c -> E. destruct (Acc _ _ _ _ E) as (Pr & _). unfold me_w0. rewrite Pr. reflexivity.
  - intros x z q r c E. destruct (Acc _ _ _ _ E) as (Pr & Lt & _). unfold me_w0. rewrite pre_app_long, Pr by lia. reflexivity.
Qed.

(** ** IL178: the RFC profiles *)

Lemma spec_compat_ilp q : CompatP (ILp fam_spec) (fone (pkeep (spec_view_mr q))).
Proof.
  split; [exact (proj1 (spec_compatP q))|].
  intros [] w y Hw. change (pkeep (spec_view_mr q) (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y)).
  rewrite keep_spec. exact (Hw q y).
Qed.

Lemma compat_sub L L' B : CompatP L' B -> sub L L' -> CompatP L B.
Proof. intros [Hn Hp] H. split; [exact Hn|]. intros i w y Lw. exact (Hp i w y (H w Lw)). Qed.

Theorem spec_sd_safe q s t :
  SDMsg.Exec byte qwrite V qw_bytes (ILp fam_spec) (spec_view_mr q) (s :: t) ->
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s))
                   (recm byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t))) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof.
  intros X. destruct (il_sd_safe _ _ s t (spec_compat_ilp q) (spec_view_stable q) X) as (A1 & _ & _ & A4 & _). auto.
Qed.

Theorem spec_sd_safe_sub L q s t : sub L (ILp fam_spec) ->
  SDMsg.Exec byte qwrite V qw_bytes L (spec_view_mr q) (s :: t) ->
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s))
                   (recm byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t))) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof.
  intros H X. destruct (il_sd_safe _ _ s t (compat_sub _ _ _ (spec_compat_ilp q) H) (spec_view_stable q) X) as (A1 & _ & _ & A4 & _). auto.
Qed.

Corollary spec_sd_ok q s t : SDMsg.Exec byte qwrite V qw_bytes qw_ok (spec_view_mr q) (s :: t) ->
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof. intros X. exact (proj2 (spec_sd_safe_sub qw_ok q s t ok_pers_spec X)). Qed.

Corollary spec_sd_sat q s t : SDMsg.Exec byte qwrite V qw_bytes (Sat qw_ok) (spec_view_mr q) (s :: t) ->
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof. intros X. exact (proj2 (spec_sd_safe_sub (Sat qw_ok) q s t sat_ok_ilp X)). Qed.

(** From the independent receiver grammar to SD boundary safety. *)
Definition RecvL : lang := fun w => RecvBO (qw_bytes w) (qw_view w).

Theorem e2e_recv q s t :
  SDMsg.Exec byte qwrite V qw_bytes RecvL (spec_view_mr q) (s :: t) ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  ProvFree P_h1 (SDCarrier.ctrace (SDH1.ends byte qwrite qw_bytes (s_fwd _ _ _ s))
                   (recm byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t))) /\
  ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s).
Proof.
  intros X. assert (Hs : sub RecvL (ILp fam_spec)) by (intros w H; apply ilp_recv, H).
  pose proof (compat_sub _ _ _ (spec_compat_ilp q) Hs) as C.
  split; [exact (proj1 (il_trace_safe RecvL _ s C (spec_view_stable q) (exec_reach _ _ _ _ _ _ s t X)))|].
  exact (spec_sd_safe_sub RecvL q s t Hs X).
Qed.

(** ** IL179: what the IL does not give *)

Lemma vmap_bad_view q x : vmap (bad_full q) x = spec_view_mr q x.
Proof. unfold vmap, bad_full. rewrite <- vmap_spec. unfold vmap. destruct (spec_full_mr q x); reflexivity. Qed.

Lemma bad_compat q : CompatP qw_ok (fone (pkeep (vmap (bad_full q)))).
Proof.
  destruct (spec_compatP q) as [Hn Hp]. split.
  - intros []. change (pkeep (vmap (bad_full q)) [] = None). unfold pkeep. rewrite vmap_bad_view. exact (Hn tt).
  - intros [] w y Hw. change (pkeep (vmap (bad_full q)) (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y)).
    unfold pkeep. rewrite vmap_bad_view. exact (Hp tt w y Hw).
Qed.

Lemma bad_stable q : accept_stable (vmap (bad_full q)).
Proof. intros x z v r c. rewrite !vmap_bad_view. apply spec_view_stable. Qed.

Theorem integrity_boundary q :
  (** boundaries right, content wrong outside the observation *)
  ((forall s t, SDMsg.Exec byte qwrite V qw_bytes qw_ok (vmap (bad_full q)) (s :: t) ->
      ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (vmap (bad_full q))) (s :: t) s)) /\
   forall w, qw_ok w -> ~ faithful_tr qw_bytes qw_full req_sim (fun w' => w' = w) (bad_full q)) /\
  (** boundaries right, at most one request read *)
  ((forall s t, SDMsg.Exec byte qwrite V qw_bytes qw_ok (mr_cl q) (s :: t) ->
      ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (mr_cl q)) (s :: t) s) /\ length (s_got _ _ _ s) <= 1)) /\
  (** the Weak layer: faithful and stable, the acceptance does not give the message end *)
  (faithful_tr qw_bytes qw_view eq L0 mr_skip1 /\ accept_stable mr_skip1 /\
   ~ MsgFaithful byte qwrite V qw_bytes L0 mr_skip1 (me_rem mr_skip1)).
Proof.
  split; [split|split].
  - intros s t X. exact (il_sd_boundary _ _ s t (bad_compat q) (bad_stable q) X).
  - exact (proj2 (vmap_not_lift q)).
  - intros s t X. split; [exact (il_sd_boundary _ _ s t (cl_compatP q) (cl_stable q) X)|].
    exact (cl_at_most_one q qw_ok s (exec_reach _ _ _ _ _ _ s t X)).
  - destruct skip_needs_me as (F & S & _ & _ & _ & _ & N & _). auto.
Qed.

(** ** IL180 *)

Theorem sd_closure :
  (forall (A W Q' : Type) (wb : W -> list A) (P : W -> Prop) (mr : mreader Q' A) h,
     SDMsg.Exec A W Q' wb P mr h -> recm A W Q' wb (me_rem mr) h = recf A W Q' h) /\
  (forall L mr, CompatP L (fone (pkeep mr)) -> accept_stable mr ->
     MsgFaithful byte qwrite V qw_bytes L mr (me_rem mr) /\ MsgStable byte V mr (me_rem mr)) /\
  (forall L mr s t, CompatP L (fone (pkeep mr)) -> accept_stable mr ->
     SDMsg.Exec byte qwrite V qw_bytes L mr (s :: t) ->
     ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem mr) (s :: t) s)) /\
  (forall L mr, sub L (ILs (fone (pkeep mr))) -> accept_stable mr -> sub L (ILp (fone (pkeep mr)))) /\
  (forall q s t, SDMsg.Exec byte qwrite V qw_bytes RecvL (spec_view_mr q) (s :: t) ->
     ~ BoundaryViolation (h1hop byte qwrite V qw_bytes (me_rem (spec_view_mr q)) (s :: t) s)) /\
  ~ MsgFaithful byte qwrite V qw_bytes L0 mr_skip1 (me_rem mr_skip1).
Proof.
  split; [intros A W Q' wb P mr h X; exact (recm_rem_recf A W Q' wb P mr h X)|].
  split; [intros L mr Hc Hs; exact (conj (pers_msgfaithful L mr Hc Hs) (stable_msgstable byte V mr Hs))|].
  split; [exact il_sd_boundary|]. split; [exact strong_stable_pers|].
  split; [intros q s t X; exact (proj2 (proj2 (e2e_recv q s t X)))|].
  destruct skip_needs_me as (_ & _ & _ & _ & _ & _ & N & _). exact N.
Qed.
