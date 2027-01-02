(** * DELTA-D2-C2-B (file LifeOld): the executions without a clock (D2-39)

    Every execution of [TcpWorld.lhist] is one of [LifeWorld.thist], with one
    worker on each side that never stops, in which no time passes at all: the
    same states, and the same notes but for one thing.  Where [TcpWorld] noted a
    timeout, here it is a trouble of nginx itself ([plain]), for no timer can
    have passed at time 0.  The fate of each attempt is the same, and an attempt
    that was repeated has the same cause.

    - [relabel]: [TcpWorld] has the execution with these notes too;
    - [timeless]: and [LifeWorld] has that one;
    - [timeless_same]: one with no timeout is there as it is.

    So what is excluded by the clock is the timeouts themselves when they come
    too early or out of order ([LifeTime]), and no state.  [steady_step] is one
    step of the embedding, and holds at any time.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TryConn TcpLine TcpWorld TcpFail TcpFacts LifeWorld LifeTime LifeEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

Definition plain (x : note) : note := match x with
  | NtEnd c j k n f (Some (Timed _)) => NtEnd c j k n f (Some Itself) | NtShut i (ReTimer _) => NtShut i ReOther | x => x end.
Lemma plain_untimed x : timed (plain x) = false. Proof. destruct x as [c j k n f [[| | |]|]|i [|t| |]]; reflexivity. Qed.
Lemma plain_same x : timed x = false -> plain x = x. Proof. destruct x as [c j k n f [[| | |]|]|i [|t| |]]; cbn; congruence. Qed.
Definition with_log (l : lworld) (L : list note) : lworld := LW (l_w l) (l_dir l) (l_cut l) (l_sent l) (l_saw l) L.

(** The one worker of each side. *)
Definition main (i : conn) : wid := match i with Dn _ => Px 0 | Up _ => Or 0 end.

Section WORLD.
Context {Tm : times}.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Thist := (thist rd cd1 cd2 hostv).

(** ** The notes do not decide what can happen *)
Lemma why_log l L k c x f q : Why l k c x f q -> Why (with_log l L) k c x f q.
Proof. intros W. destruct W; [econstructor 1|econstructor 2|econstructor 3|econstructor 4|econstructor 5|constructor 6]; eauto. Qed.
Lemma why_plain l L k c x f q : Why l k c x f q -> Why (with_log l L) k c x f (match q with Some (Timed _) => Some Itself | _ => q end).
Proof.
  intros W. pose proof (why_log _ L _ _ _ _ _ W) as W'. destruct q as [[z|t| |]|]; try exact W'. inversion W as [| |f0 co cl q0 P Fo Nf|ca q0 P Fo Sa De|ca q0 m P Fo Sa Me De|]; subst.
  - eapply WhCut; [exact P|exact I|discriminate].
  - eapply WhOwn; [exact P|exact I|exact Sa|reflexivity].
  - unfold decide in De. cbn [kind] in De. rewrite timed_out in De. discriminate De.
Qed.
Lemma relog l l' : Lstep l l' -> exists N, l_log l' = l_log l ++ N /\ (forall L, Lstep (with_log l L) (with_log l' (L ++ N))) /\ forall L, Lstep (with_log l L) (with_log l' (L ++ map plain N)).
Proof.
  intros S. assert (Nil : forall L : list note, L ++ [] = L) by (intros; apply app_nil_r). destruct S as [i s d T|i C|k c A B C E|k A B C|w' N S [R1 R2 R3 R4 R5] No].
  - exists []. cbn [l_log map]. split; [now rewrite Nil|]. split; intros L; rewrite Nil; refine (LsLine _ _ _ _ (with_log l L) i s d _); (destruct T as [n T1 T2 T3|T1 T2 T3|T1 T2 T3|T1 T2|T1 T2]; [exact (TvOctets (with_log l L) i s n T1 T2 T3)|exact (TvFin (with_log l L) i s T1 T2 T3)|exact (TvAbort (with_log l L) i s T1 T2 T3)|exact (TvRst (with_log l L) i s T1 T2)|exact (TvCut (with_log l L) i s T1 T2)]).
  - exists []. cbn [l_log map]. split; [now rewrite Nil|]. split; intros L; rewrite Nil; exact (LsCut _ _ _ _ (with_log l L) i C).
  - exists []. cbn [l_log map]. split; [now rewrite Nil|]. split; intros L; rewrite Nil; exact (LsCall _ _ _ _ (with_log l L) k c A B C E).
  - exists []. cbn [l_log map]. split; [now rewrite Nil|]. split; intros L; rewrite Nil; exact (LsSee _ _ _ _ (with_log l L) k A B C).
  - exists N. split; [reflexivity|]. split; intros L.
    + refine (LsDo _ _ _ _ (with_log l L) w' N S _ _); [split; assumption|]. destruct No as [A B|k c x f q Ex En Ef W|i r A B W]; [exact (NsNone (with_log l L) w' A B)|exact (NsEnd (with_log l L) w' k c x f q Ex En Ef (why_log _ L _ _ _ _ _ W))|exact (NsShut (with_log l L) w' i r A B W)].
    + refine (LsDo _ _ _ _ (with_log l L) w' (map plain N) S _ _); [split; assumption|]. destruct No as [A B|k c x f q Ex En Ef W|i r A B W]; cbn [map plain].
      * exact (NsNone (with_log l L) w' A B).
      * pose proof (NsEnd (with_log l L) w' k c x f _ Ex En Ef (why_plain _ L _ _ _ _ _ W)) as Z. destruct q as [[z|t| |]|]; exact Z.
      * destruct r as [|t| |]; (apply NsShut; [exact A|exact B|first [exact W|exact I]]).
Qed.
Theorem relabel h M : Lhist h M -> Lhist (fun n => with_log (h n) (map plain (l_log (h n)))) M.
Proof.
  intros [I S]. split.
  - destruct I as [A B C D E F]. split; auto. cbn [with_log l_log]. now rewrite F.
  - intros n L. destruct (relog _ _ (S n L)) as (N & E & _ & Q). rewrite E, map_app. apply Q.
Qed.

(** ** One worker on each side *)
Record Steady (t : tworld) : Prop := mkSteady {
  sy_tidy :> Tidy t; sy_acc : forall i, t_acc t i = None \/ t_acc t i = Some (main i); sy_own : forall c, t_own t c = None \/ t_own t c = Some (Px 0);
  sy_ph : forall i, t_ph t (main i) = Off \/ t_ph t (main i) = Run;
  sy_rest : forall W, W <> Px 0 -> W <> Or 0 -> t_ph t W = Off; sy_few : exists B, forall k, B <= k -> t_acc t (Dn k) = None }.
Definition At0 (t : tworld) : Prop := t_now t = 0 /\ (forall W, t_clk t W = 0) /\ forall q e, t_ent t q = Some e -> e_due e = hi (e_kind e).
Record Up_to (t t' : tworld) : Prop := mkUpTo { ut_star : star Tstep t t'; ut_steady : Steady t'; ut_now : t_now t' = t_now t; ut_zero : At0 t -> At0 t' }.
Lemma up_refl t : Steady t -> Up_to t t. Proof. intros S. split; auto. apply star_refl. Qed.
Lemma up_trans a b c : Up_to a b -> Up_to b c -> Up_to a c.
Proof. intros [A1 A2 A3 A4] [B1 B2 B3 B4]. split; auto; [exact (star_app _ _ _ _ A1 B1)|congruence]. Qed.
Lemma over_same a b : goes_over a b = true -> near (0 + hi b) (hi a) = true -> hi a = hi b.
Proof. destruct a, b; cbn [goes_over tkind_eqb orb]; intros E N; try discriminate E; try reflexivity; exfalso; revert N; vm_compute; discriminate. Qed.
Lemma set_zero e k x : (forall y, e = Some y -> e_due y = hi (e_kind y)) -> set_to 0 e k = Some x -> e_due x = hi (e_kind x).
Proof.
  intros H. unfold set_to. destruct k as [k|]; [|discriminate]. assert (P : put_due 0 e k (hi k) = hi k).
  { unfold put_due. destruct e as [y|]; [|reflexivity]. specialize (H y eq_refl). rewrite H. destruct (goes_over (e_kind y) k) eqn:G; [|reflexivity]. cbn [andb]. destruct (near (0 + hi k) (hi (e_kind y))) eqn:Nr; [exact (over_same _ _ G Nr)|reflexivity]. }
  destruct e as [y|]; [destruct (tkind_eqb (e_kind y) k); [intros [= <-]; exact (H _ eq_refl)|]|]; intros [= <-]; exact P.
Qed.
Lemma main_at i : main i = Px 0 \/ main i = Or 0. Proof. destruct i; auto. Qed.

Lemma ready_up t i : Steady t -> exists t', Up_to t t' /\ t_l t' = t_l t /\ t_ph t' (main i) = Run /\ t_acc t' = t_acc t /\ t_own t' = t_own t.
Proof.
  intros S. destruct (sy_ph _ S i) as [P|P]; [|exists t; split; [exact (up_refl _ S)|auto]]. pose proof (TsStart rd cd1 cd2 hostv t (main i) P) as St. eexists. split; [split|].
  - exact (star_one _ _ _ St).
  - split; [exact (tidy_step _ _ _ _ _ _ St S)|exact (sy_acc _ S)|exact (sy_own _ S)| | |].
    + intros j. cbn [t_ph]. destruct (wid_dec (main j) (main i)) as [->|N]; [rewrite set_w_at; auto|rewrite set_w_off by exact N; apply (sy_ph _ S)].
    + intros V N1 N2. cbn [t_ph]. rewrite set_w_off; [exact (sy_rest _ S V N1 N2)|]. destruct (main_at i) as [->| ->]; assumption.
    + exact (sy_few _ S).
  - reflexivity.
  - intros (A & B & C). split; [exact A|]. split; [|exact C]. intros W. cbn [t_clk]. destruct (wid_dec W (main i)) as [->|N]; [rewrite set_w_at; exact A|rewrite set_w_off by exact N; apply B].
  - cbn [t_l t_ph t_acc t_own]. rewrite set_w_at. auto.
Qed.
Lemma take_up t i : Steady t -> (forall c, i = Up c -> con_o (t_w t) c <> None) -> exists t', Up_to t t' /\ t_l t' = t_l t /\ t_acc t' i = Some (main i) /\ t_ph t' (main i) = Run.
Proof.
  intros S0 Co. destruct (ready_up t i S0) as (a & Ua & El & P & Ea & Eo). destruct (sy_acc _ S0 i) as [A|A]; [|exists a; rewrite Ea; auto]. pose proof (ut_steady _ _ Ua) as S.
  set (t1 := fun E => TW (t_l a) (t_now a) (t_clk a) (t_ph a) (fun j => if conn_eqb j i then Some (main i) else t_acc a j) (t_own a) E). set (E := fun q => set_to (clk_at (t1 (t_ent a)) q) (t_ent a q) (has (t1 (t_ent a)) q)).
  assert (St : Tstep a (t1 E)).
  { apply (TsAccept rd cd1 cd2 hostv a (main i) i E); [exact P|destruct i; exact Logic.I|congruence|unfold t_w; rewrite El; exact Co|]. intros q. exact (set_to_reset _ _ _). }
  exists (t1 E). split; [apply (up_trans _ a); [exact Ua|split]|].
  - exact (star_one _ _ _ St).
  - split; [exact (tidy_step _ _ _ _ _ _ St S)| |exact (sy_own _ S)|exact (sy_ph _ S)|exact (sy_rest _ S)|].
    + intros j. cbn [t1 t_acc]. destruct (conn_eqb j i) eqn:B; [apply conn_is in B as ->; auto|apply (sy_acc _ S)].
    + destruct (sy_few _ S) as (B & Q). exists (B + match i with Dn k => Datatypes.S k | Up _ => 0 end). intros k L. cbn [t1 t_acc]. destruct (conn_eqb (Dn k) i) eqn:Ek; [|apply Q; lia]. apply conn_is in Ek. subst i. lia.
  - reflexivity.
  - intros (Z1 & Z2 & Z3). split; [exact Z1|]. split; [exact Z2|]. intros q e. cbn [t1 t_ent]. unfold E. assert (Zc : clk_at (t1 (t_ent a)) q = 0) by (unfold clk_at; cbn [t1 t_clk]; destruct (qowner _ q); auto). rewrite Zc. apply set_zero. intros y. apply Z3.
  - cbn [t1 t_l t_acc t_ph]. rewrite (proj2 (conn_is i i) eq_refl). auto.
Qed.
Lemma work_up t W l' : Steady t -> (W = Px 0 \/ W = Or 0) -> t_ph t W = Run -> Lstep (t_l t) l' -> (forall c, con_o (l_w l') c <> None -> t_own t c = None -> W = Px 0) ->
  (forall i s, same_end (t_w t) (l_w l') i s \/ at_end (t_acc t) (own_next (t_own t) W (l_w l')) i s = Some W) -> (forall k, l_sent l' k = l_sent (t_l t) k /\ l_saw l' k = l_saw (t_l t) k \/ t_acc t (Dn k) = Some W) ->
  (exists N, l_log l' = l_log (t_l t) ++ N /\ Forall (fun x => timed x = false) N) -> exists t', Up_to t t' /\ t_l t' = l'.
Proof.
  intros S Wm P St Ow On Ca Fi. set (t1 := fun E => TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (own_next (t_own t) W (l_w l')) E). set (E := fun q => set_to (clk_at (t1 (t_ent t)) q) (t_ent t q) (has (t1 (t_ent t)) q)).
  assert (Ts : Tstep t (t1 E)).
  { apply (TsWork rd cd1 cd2 hostv t W None l' E St On Ca); [unfold Obeys; rewrite P; exact Logic.I|exact Fi|]. intros q. exact (set_to_reset _ _ _). }
  exists (t1 E). split; [split|reflexivity].
  - exact (star_one _ _ _ Ts).
  - split; [exact (tidy_step _ _ _ _ _ _ Ts S)|exact (sy_acc _ S)| |exact (sy_ph _ S)|exact (sy_rest _ S)|exact (sy_few _ S)]. intros c. cbn [t1 t_own]. unfold own_next. destruct (sy_own _ S c) as [Q|Q]; rewrite Q; [|auto]. destruct (con_o (l_w l') c) eqn:C; [|auto]. right. f_equal. apply (Ow c); [congruence|exact Q].
  - reflexivity.
  - intros (Z1 & Z2 & Z3). split; [exact Z1|]. split; [exact Z2|]. intros q e. cbn [t1 t_ent]. unfold E. assert (Zc : clk_at (t1 (t_ent t)) q = 0) by (unfold clk_at; cbn [t1 t_clk]; destruct (qowner _ q); auto). rewrite Zc. apply set_zero. intros y. apply Z3.
Qed.

(** A step of a worker, whatever its phase, once the timers are left to be set. *)
Lemma do_work t W fire l' : Lstep (t_l t) l' -> (forall i s, same_end (t_w t) (l_w l') i s \/ at_end (t_acc t) (own_next (t_own t) W (l_w l')) i s = Some W) -> (forall k, l_sent l' k = l_sent (t_l t) k /\ l_saw l' k = l_saw (t_l t) k \/ t_acc t (Dn k) = Some W) ->
  Obeys t W l' -> Fires t W fire l' -> exists t', Tstep t t' /\ t_l t' = l' /\ t_now t' = t_now t /\ t_clk t' = t_clk t /\ t_ph t' = t_ph t /\ t_acc t' = t_acc t /\ t_own t' = own_next (t_own t) W (l_w l').
Proof.
  intros St On Ca Ob Fi. set (t1 := fun E => TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (own_next (t_own t) W (l_w l')) E). exists (t1 (fun q => set_to (clk_at (t1 (t_ent t)) q) (t_ent t q) (has (t1 (t_ent t)) q))). split; [|repeat (split; [reflexivity|]); reflexivity].
  apply (TsWork rd cd1 cd2 hostv t W fire l' _ St On Ca Ob Fi). intros q. exact (set_to_reset _ _ _).
Qed.
Lemma pool_on t W k p' : Home t -> t_acc t (Dn k) = Some W -> (forall c, t_own t c = None \/ t_own t c = Some W) -> let w' := OWorld (o_ev (t_w t)) (after (o_px (t_w t)) k p') (o_or (t_w t)) in
  forall i s, same_end (t_w t) w' i s \/ at_end (t_acc t) (own_next (t_own t) W w') i s = Some W.
Proof.
  intros Ho A Ow w' i s. destruct i as [j|d], s; try (left; reflexivity).
  - destruct (Nat.eq_dec j k) as [->|N]; [right; exact A|left; cbn [same_end w' o_px]; now apply after_off].
  - cbn [at_end]. unfold own_next. destruct (Ow d) as [Q|Q]; rewrite Q; [|right; reflexivity]. destruct (con_o w' d) eqn:Ed; [right; reflexivity|]. left. cbn [same_end]. rewrite Ed. apply (ho_own _ Ho) in Q. now symmetry.
Qed.

(** ** One step *)
Lemma quiet_up t l' : Steady t -> Lstep (t_l t) l' -> Quiet (t_l t) l' -> exists t', Up_to t t' /\ t_l t' = l'.
Proof.
  intros S St Q. pose proof (TsQuiet rd cd1 cd2 hostv t l' St Q) as Ts. exists (TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) (t_ent t)). split; [split|reflexivity]; [exact (star_one _ _ _ Ts)| |reflexivity|auto].
  split; [exact (tidy_step _ _ _ _ _ _ Ts S)|exact (sy_acc _ S)|exact (sy_own _ S)|exact (sy_ph _ S)|exact (sy_rest _ S)|exact (sy_few _ S)].
Qed.
Lemma end_same w i s : same_end w w i s. Proof. destruct i, s; reflexivity. Qed.
Theorem steady_step t l' : Steady t -> Under cd1 cd2 hostv (t_l t) -> Lstep (t_l t) l' -> (exists N, l_log l' = l_log (t_l t) ++ N /\ Forall (fun x => timed x = false) N) -> exists t', Up_to t t' /\ t_l t' = l'.
Proof.
  intros S U St Fi. remember (t_l t) as l eqn:El. destruct St as [i s d T|i C|k c A B C E|k A B C|w' N Sp La No].
  - apply quiet_up; [exact S|rewrite <- El; exact (LsLine _ _ _ _ _ _ _ _ T)|]. rewrite <- El. split; cbn; auto. intros j s'. left. apply end_same.
  - apply quiet_up; [exact S|rewrite <- El; exact (LsCut _ _ _ _ _ _ C)|]. rewrite <- El. split; cbn; auto. intros j s'. left. apply end_same.
  - destruct (take_up t (Dn k) S ltac:(discriminate)) as (a & Ua & Ea & Aa & Pa). rewrite <- El in Ea. destruct (work_up a (Px 0) (LW (l_w l) (l_dir l) (l_cut l) (put k true (l_sent l)) (l_saw l) (l_log l))) as (b & Ub & Eb).
    + exact (ut_steady _ _ Ua). + auto. + exact Pa. + rewrite Ea. exact (LsCall _ _ _ _ _ _ _ A B C E). + auto.
    + intros j s'. left. unfold t_w. rewrite Ea. apply end_same.
    + intros j. cbn [l_sent l_saw]. rewrite Ea. destruct (Nat.eq_dec j k) as [->|N]; [right; exact Aa|left; rewrite put_off by exact N; auto].
    + rewrite Ea. exists []. cbn [l_log]. rewrite app_nil_r. auto.
    + exists b. split; [exact (up_trans _ _ _ Ua Ub)|exact Eb].
  - destruct (take_up t (Dn k) S ltac:(discriminate)) as (a & Ua & Ea & Aa & Pa). rewrite <- El in Ea. destruct (work_up a (Px 0) (LW (l_w l) (l_dir l) (l_cut l) (l_sent l) (put k true (l_saw l)) (l_log l))) as (b & Ub & Eb).
    + exact (ut_steady _ _ Ua). + auto. + exact Pa. + rewrite Ea. exact (LsSee _ _ _ _ _ _ A B C). + auto.
    + intros j s'. left. unfold t_w. rewrite Ea. apply end_same.
    + intros j. cbn [l_sent l_saw]. rewrite Ea. destruct (Nat.eq_dec j k) as [->|N]; [right; exact Aa|left; rewrite put_off by exact N; auto].
    + rewrite Ea. exists []. cbn [l_log]. rewrite app_nil_r. auto.
    + exists b. split; [exact (up_trans _ _ _ Ua Ub)|exact Eb].
  - assert (Snt : forall j, tx_of w' j = tx_of (l_w l) j -> (forall c, X.tx_on (tx_of (l_w l) j) = Some c -> con_o w' c = con_o (l_w l) c) -> sent_next l w' j = l_sent l j).
    { intros j Q Qc. unfold sent_next. rewrite Q. pose proof (un_sent _ _ _ _ U j) as F. destruct (X.tx_on (tx_of (l_w l) j)) as [c|]; [|destruct (l_sent l j); [contradiction F; reflexivity|reflexivity]]. cbn [wrote]. rewrite (Qc c eq_refl), Nat.ltb_irrefl. apply orb_false_r. }
    pose proof (LsDo _ _ _ _ _ _ _ Sp La No) as St. destruct Sp as [k e ev Cn R Ev Eo|k p' P Al Cv Cu|c u o' Cn B Cv].
    + (* a client *)
      apply quiet_up; [exact S|rewrite <- El; exact St|]. rewrite <- El. split; cbn [l_w l_log l_sent l_saw].
      * intros [j|d] []; try (left; reflexivity). right. eauto.
      * destruct No as [_ _|k0 c x f q _ (X1 & X2) _ _|i r _ (X1 & X2) _]; [apply app_nil_r| |exfalso; destruct i; cbn in X1, X2; unfold side_o in *; cbn in X2; congruence]. exfalso. unfold tx_of in X1, X2. cbn in X2. congruence.
      * intros j. apply Snt; reflexivity.
      * reflexivity.
    + (* the proxy, for client k *)
      destruct (take_up t (Dn k) S ltac:(discriminate)) as (a & Ua & Ea & Aa & Pa). rewrite <- El in Ea. destruct (work_up a (Px 0) _ (ut_steady _ _ Ua) (or_introl eq_refl) Pa (eq_ind_r (fun z => Lstep z _) St Ea)) as (b & Ub & Eb).
      * auto.
      * intros i s. unfold t_w. rewrite Ea. cbn [l_w]. destruct i as [j|d], s; try (left; reflexivity).
        -- destruct (Nat.eq_dec j k) as [->|Nq]; [right; exact Aa|left; cbn [same_end o_px]; now apply after_off].
        -- cbn [at_end]. unfold own_next. destruct (sy_own _ (ut_steady _ _ Ua) d) as [Q|Q]; rewrite Q; [|right; reflexivity]. destruct (con_o (OWorld (o_ev (l_w l)) (after (o_px (l_w l)) k p') (o_or (l_w l))) d) eqn:Ed; [right; reflexivity|]. left. cbn [same_end]. rewrite Ed.
           apply (ho_own _ (sy_tidy _ (ut_steady _ _ Ua))) in Q. unfold t_w in Q. rewrite Ea in Q. now symmetry.
      * intros j. cbn [l_sent l_saw]. rewrite Ea. destruct (Nat.eq_dec j k) as [->|Nq]; [right; exact Aa|]. left. split; [|reflexivity]. apply Snt; [unfold tx_of; cbn [o_px]; now rewrite after_off by exact Nq|]. intros c T. exact (proj1 (Al j c Nq T)).
      * rewrite Ea. exact Fi.
      * exists b. split; [exact (up_trans _ _ _ Ua Ub)|]. rewrite Ea in Eb. exact Eb.
    + (* an origin *)
      assert (Co : con_o (l_w l) c <> None) by (unfold con_o; rewrite Cn; discriminate).
      destruct (take_up t (Up c) S) as (a & Ua & Ea & Aa & Pa); [intros d [= <-]; unfold t_w; rewrite <- El; exact Co|]. rewrite <- El in Ea. destruct (work_up a (Or 0) _ (ut_steady _ _ Ua) (or_intror eq_refl) Pa (eq_ind_r (fun z => Lstep z _) St Ea)) as (b & Ub & Eb).
      * intros d Cd Od. apply (ho_own _ (sy_tidy _ (ut_steady _ _ Ua))) in Od. unfold t_w in Od. exfalso. apply Cd. exact Od.
      * intros i s. unfold t_w. rewrite Ea. cbn [l_w]. destruct i as [j|d], s; try (left; reflexivity). destruct (Nat.eq_dec d c) as [->|Nq]; [right; exact Aa|left; cbn [same_end o_or]; now apply put_off].
      * intros j. cbn [l_sent l_saw]. rewrite Ea. left. split; [apply Snt; reflexivity|reflexivity].
      * rewrite Ea. exact Fi.
      * exists b. split; [exact (up_trans _ _ _ Ua Ub)|]. rewrite Ea in Eb. exact Eb.
Qed.

(** ** All of it *)
Definition origin_of (l : lworld) : tworld := TW l 0 (fun _ => 0) (fun _ => Off) (fun _ => None) (fun _ => None) (fun _ => None).
Lemma origin_start l : lstart l -> tstart (origin_of l). Proof. intros S. split; auto. Qed.
Lemma steady_origin l : lstart l -> Steady (origin_of l) /\ At0 (origin_of l).
Proof. intros S. split; [split; auto; [exact (tidy_start rd _ (origin_start _ S))|exists 0; reflexivity]|]. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.
Theorem timeless_same h M : Lhist h M -> Forall (fun x => timed x = false) (l_log (h M)) -> exists g N f, Thist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> t_l (g (f n)) = h n /\ Steady (g (f n)) /\ At0 (g (f n)).
Proof.
  intros H Fa. destruct (steady_origin _ (Hist.hi_start _ _ _ _ H)) as (S0 & Z0). destruct (follow Tstep (fun l t => t_l t = l /\ Steady t /\ At0 t) h M (origin_of (h 0))) as (g & N & f & G0 & G & Fm & Mo & A).
  - auto.
  - intros n t L (E & S & Z). pose proof (Hist.hi_step _ _ _ _ H n L) as St. destruct (steady_step t (h (Datatypes.S n)) S) as (b & Ub & Eb).
    + rewrite E. exact (under_all _ _ _ _ _ _ n H ltac:(lia)).
    + rewrite E. exact St.
    + rewrite E. destruct (relog _ _ St) as (N & El & _). exists N. split; [exact El|]. destruct (lt_log _ _ (later_all _ _ _ _ _ _ (Datatypes.S n) M H ltac:(lia) (le_n M))) as (z & Ez). rewrite Ez, El, !Forall_app in Fa. apply Fa.
    + exists b. split; [exact (ut_star _ _ Ub)|]. split; [exact Eb|]. split; [exact (ut_steady _ _ Ub)|exact (ut_zero _ _ Ub Z)].
  - exists g, N, f. split; [split; [rewrite G0; exact (origin_start _ (Hist.hi_start _ _ _ _ H))|exact G]|]. auto.
Qed.
Theorem timeless h M : Lhist h M -> exists g N f, Thist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> t_l (g (f n)) = with_log (h n) (map plain (l_log (h n))) /\ Steady (g (f n)) /\ At0 (g (f n)).
Proof. intros H. apply (timeless_same _ M (relabel _ _ H)). cbn [with_log l_log]. apply Forall_map, Forall_forall. intros x _. apply plain_untimed. Qed.
End WORLD.
