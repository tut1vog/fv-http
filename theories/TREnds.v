(** * SD-2.0-V: the reader's half of the way up, under any rule (SD2-47)

    [TREnd.run_no_bad]: in HF-X no response is said to end where it does
    not.  That uses nothing of how the origin reads requests, and so it is
    so of [QARead.Run] with any rule:

    - [run_grounded], [run_no_bad]: of the conditions of the core on the
      way up, that responses end rightly ([TRJoint.EndGrounded]) holds of
      every execution, whatever the origin does.  The proofs are those of
      [TREnd], with [QAKeep]'s facts of the state for HF-X's.
    - [read_mode], [skip_mode]: when the gateway leaves HTTP is settled by
      the request that it sent and the response that it read.
    - [level_exact]: so that both ends leave HTTP together says of the
      events only this: the origin has switched on an exchange exactly if
      the final response read for it is one that ends HTTP
      ([RRole.tunnel]).  This can fail under a rule that is not HF's. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXEnds TREnd TRSync TRLevel QARead QAKeep.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation inp t := (ins ToClient t).

Lemma run_seen r0 c d t k s : QARead.Run r0 c d t (k, s) -> seen t = c_end k.
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH S]; intros k s Eb; [injection Eb as <- <-; reflexivity|].
  destruct S as (O & -> & _). unfold seen in *. rewrite fold_left_app. cbn [fold_left]. rewrite (IH _ _ eq_refl). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as <- _.
  unfold Asks in O. destruct e; cbn [server_ev kapply with_mode c_end fst snd KOccurs] in *; destruct O as (O & _); try (cbn; destruct (c_end k0); reflexivity); destruct O as (O & _); now rewrite O.
Qed.
Lemma run_there r0 c d t k s : QARead.Run r0 c d t (k, s) ->
  c_all k = inp t /\ map qi_req (begun t) = c_sent k /\ kpos k <= length (inp t) /\ c_in k = skipn (kpos k) (inp t) /\ forall q os, c_wait k = q :: os -> request_at t (c_owner k) q.
Proof.
  intros R. pose proof (QAKeep.state_ins _ _ _ ToClient _ _ R) as E. cbn in E. pose proof (QAKeep.run_client _ _ _ _ _ R) as Rk. cbn [fst] in Rk. pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI.
  destruct (ki_suffix _ _ KI) as (u & Eu). assert (Ek : kpos k = length u) by (unfold kpos; rewrite Eu, length_app; lia).
  assert (B : map qi_req (begun t) = c_sent k) by exact (proj1 (QAKeep.begun_num _ _ _ _ _ R)).
  split; [exact E|]. split; [exact B|]. rewrite <- E, Eu, Ek. split; [rewrite length_app; lia|]. split; [now rewrite (skipn_cut u (c_in k) (length u) eq_refl)|].
  intros q os W. unfold request_at. rewrite B. destruct (ki_waits _ _ KI) as (dn & Ed). rewrite (owner_at _ _ Ed), Ed, nth_error_app2, Nat.sub_diag, W by lia. reflexivity.
Qed.
(** What an execution says is so. *)
Lemma said_fits r0 c d t k s e b i a z fin : QARead.Run r0 c d t (k, s) -> QARead.Step r0 c d (k, s) e b -> Declares e i a z fin ->
  i = c_owner k /\ a = kpos k /\ (exists q r ck, Fits t i a z q r ck /\ fin = is_final q r /\
    (reads (fst b) -> if fin then ck = CKeep /\ says_close (req_fields q) = false else says_close (rsp_fields r) = false)).
Proof.
  intros R (O & -> & Fa) D. destruct (run_there _ _ _ _ _ _ R) as (Ea & Es & Lk & Ei & Rq). unfold Asks in O.
  destruct D as [i r a z fin m|i st a z fin m]; cbn [server_ev xfacts fst snd KOccurs] in *; destruct O as (O & _).
  - destruct O as (Rd & q & os & ck & W & Cs & Ef & Em). destruct Fa as (-> & -> & Le & _). split; [reflexivity|]. split; [reflexivity|]. exists q, r, ck.
    rewrite Ei, skipn_on in Cs by lia. split; [|split; [exact Ef|]].
    + constructor; [exact (Rq _ _ W)|rewrite <- Ea; lia|]. rewrite (run_seen _ _ _ _ _ _ R). inversion Cs; subst; assumption.
    + cbn [xapply fst kapply reads c_mode]. unfold reads. cbn [c_mode]. rewrite Em. intros Rd'. destruct fin.
      * destruct ck; [|destruct Rd'; discriminate|destruct Rd'; discriminate]. split; [reflexivity|]. unfold after_final in Rd'. destruct (says_close (req_fields q)); [destruct Rd'; discriminate|reflexivity].
      * destruct (says_close (rsp_fields r)); [destruct Rd'; discriminate|reflexivity].
  - destruct O as (Rd & q & os & W & _ & Sk & Ef & Em). destruct Fa as (-> & -> & Le & _). split; [reflexivity|]. split; [reflexivity|]. rewrite Ei, skipn_on in Sk by lia.
    destruct (skipped_resp _ _ _ _ Sk) as (r & Rs & <- & Nc). exists q, r, CKeep. split; [|split; [exact Ef|]].
    + pose proof (Resp_length _ _ _ _ _ _ _ Rs) as L. rewrite !length_skipn in L. constructor; [exact (Rq _ _ W)|rewrite Ea in Le; lia|now apply resp_eof].
    + cbn [xapply fst kapply]. unfold reads. cbn [c_mode]. rewrite Em. intros Rd'. destruct fin; [|exact Nc]. split; [reflexivity|]. unfold after_final in Rd'. destruct (says_close (req_fields q)); [destruct Rd'; discriminate|reflexivity].
Qed.
Theorem run_start r0 c d t k s : QARead.Run r0 c d t (k, s) -> reads k -> Start t (c_owner k) (kpos k).
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH Stp]; intros k s Eb Rd; [injection Eb as <- <-; exact St_first|]. specialize (IH _ _ eq_refl).
  destruct (run_there _ _ _ _ _ _ R) as (Ea & Es & Lk & Ei & _). pose proof Stp as (O & Ex & Fa). rewrite Ex in Eb. unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as Ek _. unfold Asks in O.
  destruct (server_ev e) eqn:Sv. { rewrite (kapply_server _ _ Sv) in Ek. subst k0. apply St_wait, IH, Rd. }
  destruct e; try discriminate Sv; cbn [fst snd KOccurs xfacts] in *; destruct O as (O & _); subst k.
  - cbn [kapply] in *. unfold kpos, c_owner in *. cbn [c_all c_in c_sent c_wait] in *. rewrite !length_app. replace (length (c_all k0) + length y - (length (c_in k0) + length y)) with (length (c_all k0) - length (c_in k0)) by lia. apply St_wait, IH. exact Rd.
  - apply St_wait, IH. exact Rd.
  - cbn [kapply] in *. unfold kpos, c_owner in *. cbn [c_all c_in c_sent c_wait] in *. rewrite !length_app. replace (length (c_sent k0) + length [q] - (length (c_wait k0) + length [q])) with (length (c_sent k0) - length (c_wait k0)) by lia. apply St_wait, IH. left. apply O.
  - apply St_wait, IH. exact Rd.
  - destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ _ R Stp (D_read _ _ _ _ _ _)) as (Ei' & Ea' & q & r' & ck & F & Ef & G). rewrite Ex in G. specialize (G Rd). destruct O as (Rd0 & q' & os & _ & W & _).
    assert (Go : Goes t (c_owner k0) (kpos k0) e fin) by (rewrite Ei', Ea' in F; exists q, r', ck; auto). pose proof (St_next _ _ _ _ _ (IH Rd0) Go) as N. apply (St_wait _ (XcRead i r a e fin m)) in N.
    replace (c_owner (kapply (XcRead i r a e fin m) k0)) with (if fin then S (c_owner k0) else c_owner k0).
    2: { unfold c_owner. cbn [kapply c_sent c_wait]. destruct fin; [|reflexivity]. rewrite W. cbn [tl length]. pose proof (QAKeep.run_client _ _ _ _ _ R) as Rk. cbn [fst] in Rk. destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed). rewrite Ed, W, length_app. cbn [length]. lia. }
    replace (kpos (kapply (XcRead i r a e fin m) k0)) with e; [exact N|]. unfold kpos. cbn [kapply c_all c_in]. rewrite length_skipn, Ei, length_skipn, Ea. destruct F as [_ B _]. lia.
  - destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ _ R Stp (D_skip _ _ _ _ _ _)) as (Ei' & Ea' & q & r' & ck & F & Ef & G). rewrite Ex in G. specialize (G Rd). destruct O as (Rd0 & q' & os & W & _).
    assert (Go : Goes t (c_owner k0) (kpos k0) e fin) by (rewrite Ei', Ea' in F; exists q, r', ck; auto). pose proof (St_next _ _ _ _ _ (IH Rd0) Go) as N. apply (St_wait _ (XcSkip i st a e fin m)) in N.
    replace (c_owner (kapply (XcSkip i st a e fin m) k0)) with (if fin then S (c_owner k0) else c_owner k0).
    2: { unfold c_owner. cbn [kapply c_sent c_wait]. destruct fin; [|reflexivity]. rewrite W. cbn [tl length]. pose proof (QAKeep.run_client _ _ _ _ _ R) as Rk. cbn [fst] in Rk. destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed). rewrite Ed, W, length_app. cbn [length]. lia. }
    replace (kpos (kapply (XcSkip i st a e fin m) k0)) with e; [exact N|]. unfold kpos. cbn [kapply c_all c_in]. rewrite length_skipn, Ei, length_skipn, Ea. destruct F as [_ B _]. lia.
  - destruct O as (Rd0 & W & Sk & _). destruct Fa as (-> & -> & _). rewrite Ea.
    replace (kpos (kapply (XcExtra (kpos k0) (length (inp t))) k0)) with (length (inp t)) by (unfold kpos; cbn [kapply c_all c_in]; rewrite <- Ea; change (length (c_all k0) - length (c_in k0)) with (kpos k0); rewrite Sk; cbn; lia).
    apply (St_extra _ _ (kpos k0)); [exact (IH Rd0)|]. unfold c_owner. cbn [kapply c_sent c_wait]. rewrite W, <- Es, length_map. cbn. lia.
  - apply St_wait, IH. left. exact O.
  - destruct Rd as [Rd|Rd]; discriminate Rd.
Qed.
Theorem run_grounded r0 c d t1 e t2 b i a z fin : QARead.Run r0 c d (t1 ++ e :: t2) b -> Declares e i a z fin -> EndAt t1 i a z fin.
Proof.
  intros R D. destruct (QAKeep.run_at _ _ _ _ _ _ _ R) as ([k s] & b1 & R0 & S). destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ _ R0 S D) as (-> & -> & q & r & ck & F & Ef & _).
  exists t1, []. split; [now rewrite app_nil_r|]. split; [|exists q, r, ck; auto]. apply (run_start _ _ _ _ _ _ R0). destruct S as (O & _). unfold Asks in O. destruct D; cbn in O; apply O.
Qed.
Theorem run_no_bad r0 c d t b : QARead.Run r0 c d t b -> ~ BadEnd t.
Proof. intros R (t1 & e & t2 & i & a & z & fin & -> & D & N). exact (N (run_grounded _ _ _ _ _ _ _ _ _ _ _ R D)). Qed.


(** ** Leaving HTTP *)
Theorem read_mode r0 c d t b i r a z m b' : QARead.Run r0 c d t b -> QARead.Step r0 c d b (XcRead i r a z true m) b' -> exists q, request_at t i q /\ (m = MSwitched <-> tunnel (req_method q) (rsp_status r) = true).
Proof.
  destruct b as [k s]. intros R (O & _ & Fa). destruct (run_there _ _ _ _ _ _ R) as (_ & _ & _ & _ & Rq). unfold Asks in O. cbn [server_ev fst snd KOccurs xfacts] in *. destruct O as ((Rd & q & os & ck & W & Cs & _ & Em) & _). destruct Fa as (-> & _). exists q. split; [exact (Rq _ _ W)|].
  assert (C1 : m = MSwitched <-> ck = CTunnel).
  { rewrite Em. unfold after_final. unfold reads in Rd. destruct ck; [destruct (says_close _); [split; discriminate|]|split; discriminate|tauto]. split; [intros X; rewrite X in Rd; destruct Rd; discriminate|discriminate]. }
  rewrite C1. inversion Cs; subst; split; [intros ->; eapply tunnel_status; eassumption|intros X; eapply tunnel_kind; eassumption].
Qed.
Theorem skip_mode r0 c d t b i st a z fin m b' : QARead.Run r0 c d t b -> QARead.Step r0 c d b (XcSkip i st a z fin m) b' -> m <> MSwitched.
Proof.
  destruct b as [k s]. intros R (O & _ & _). unfold Asks in O. cbn [server_ev fst snd KOccurs] in O. destruct O as ((Rd & q & os & _ & _ & _ & _ & ->) & _). unfold after_final, reads in *. destruct fin; [destruct (says_close _); [discriminate|]|]; destruct Rd as [E|E]; rewrite E; discriminate.
Qed.
Definition Level (t : list xev) : Prop :=
  (forall t1 i r a z m t2 q, t = t1 ++ XcRead i r a z true m :: t2 -> request_at t1 i q -> (Left t1 i <-> tunnel (req_method q) (rsp_status r) = true)) /\
  (forall t1 i st a z m t2, t = t1 ++ XcSkip i st a z true m :: t2 -> ~ Left t1 i).
Theorem level_exact r0 c d t b : QARead.Run r0 c d t b -> (~ BadSwitch t <-> Level t).
Proof.
  intros R. split.
  - intros N. split.
    + intros t1 i r a z m t2 q -> Q. destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). destruct (read_mode _ _ _ _ _ _ _ _ _ _ _ R0 S) as (q' & Q' & M). unfold request_at in *. rewrite Q in Q'. injection Q' as <-. rewrite <- M.
      assert (D : (m = MSwitched <-> Left t1 i) \/ ~ (m = MSwitched <-> Left t1 i)).
      { assert (L : Left t1 i \/ ~ Left t1 i). { clear. induction t1 as [|e t [(gs & I)|N]]; [right; intros (? & [])|left; exists gs; now right|]. destruct e as [ | | | | | | | | | | | | | | | |j gs| | | | ]; try (right; intros (gs' & [E|I]); [discriminate E|apply N; now exists gs']). destruct (Nat.eq_dec j i) as [->|D]; [left; exists gs; now left|]. right. intros (gs' & [E|I]); [injection E as E _; exact (D E)|apply N; now exists gs']. }
        assert (E : m = MSwitched \/ m <> MSwitched) by (destruct m; auto; right; discriminate). tauto. }
      destruct D as [D|D]; [tauto|]. destruct N. exists t1, (XcRead i r a z true m), t2, i, m. split; [reflexivity|]. split; [left; eauto|exact D].
    + intros t1 i st a z m t2 -> L. destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). pose proof (skip_mode _ _ _ _ _ _ _ _ _ _ _ _ R0 S) as M. apply N. exists t1, (XcSkip i st a z true m), t2, i, m. split; [reflexivity|]. split; [right; eauto|]. tauto.
  - intros [H1 H2] (t1 & e & t2 & i & m & -> & [(r & a & z & ->)|(st & a & z & ->)] & N); destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S).
    + destruct (read_mode _ _ _ _ _ _ _ _ _ _ _ R0 S) as (q & Q & M). apply N. rewrite M, (H1 _ _ _ _ _ _ _ _ eq_refl Q). tauto.
    + pose proof (skip_mode _ _ _ _ _ _ _ _ _ _ _ _ R0 S) as M. pose proof (H2 _ _ _ _ _ _ _ eq_refl). tauto.
Qed.
