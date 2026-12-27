(** REF-X02, X03, X07, X08 at the origin server: every run of the
    program's loop is one run of HF's server machine that keeps the care
    of [RefWalk.careful] at each step, over the very requests of
    [RefTrace.traced]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RSer SpRun Mono HFContext HFOctets HFServerRead HFDuplex HFPersist HFSeq HFServerConn HFLimits HFRequestFields HFExpectConn HFIngressDecisionRun.
From FvHttp Require HFH1Lifetime HFPipe.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefSwitch RefVerdict RefTrace RefWalk RefMethod.
Import ListNotations.

(** What the server decides from a header section: that an upload is too
    large, and, for a message whose content turns out to be malformed
    after a 100 was sent, the refusal.  HF's machine has one step for a
    final response in place of the rest of the content, so the second is
    recorded there too; it is the framing of the content, not the header
    section, that calls for it. *)
Definition early_decision : dec_t := fun h r =>
  (exists q f, HFExpectConn.req_head q = h /\ early_upload q = true /\ r = message f early413) \/
  In (rsp_status r) [400;501;505].

(** ** The duty to send a 100

    [owed ss]: in the stretch of the request now being read, the header
    section was alone in the input only in states whose input is still the
    present one, or the 100 went out while it was alone.  It is asked of a
    request as the program reads it ([reads]): HF leaves the spaces that
    replace an obs-fold open, and the program makes one choice. *)
Definition owed (ss : list sconn) := forall s rest q l1 s0 l2, ss = s :: rest -> ss = l1 ++ s0 :: l2 ->
  Owed q true -> OnReq q (l1 ++ [s0]) s -> HeadAlone q s0 -> HeadOf (s_in s0) q ->
  (exists y, s_in s = s_in s0 ++ y) /\ forall z, reads (s_in s ++ z) q -> s_in s0 = s_in s \/ Owes BySent q ss s.

Lemma owed_step c ss s s' : owed (s :: ss) -> SStep c s s' -> (forall q, s_log s' = s_log s ++ [Took q] -> reads (s_in s) q /\ HeadOf (s_in s) q) ->
  ExpectStep c BySent (s :: ss) s'.
Proof.
  intros O H Rd s1 rest q l1 s0 l2 [= <- <-] E _ Ow On Al Lg Lt. destruct (Rd _ Lg) as (R & x1 & _ & A).
  destruct (O s ss q l1 s0 l2 eq_refl E Ow On Al ltac:(exists []; split; [exact Al|exact A])) as (_ & X).
  destruct (X [] ltac:(now rewrite app_nil_r)) as [Y|Y]; [rewrite Y in Lt; lia|exact Y].
Qed.
Lemma owed_new ss s s' : (forall t, In t (s :: ss) -> length (s_log t) <= length (s_log s)) -> length (s_log s) < length (s_log s') -> owed (s' :: s :: ss).
Proof.
  intros M L s1 rest q l1 s0 l2 [= <- <-] E _ On _ _. destruct l1 as [|a l1]; [injection E as <- _; split; [exists []; now rewrite app_nil_r|now left]|].
  injection E as <- E. exfalso. apply Forall_app in On as [_ On]. inversion On as [|? ? [_ X] _]; subst.
  assert (I : In s0 (s :: ss)) by (rewrite E; apply in_elt). specialize (M _ I). rewrite X in M. lia.
Qed.
Lemma owed_same ss s s' y : owed (s :: ss) -> s_log s' = s_log s -> s_in s' = s_in s ++ y ->
  (y = [] \/ forall q z, OnReq q [s] s -> Owed q true -> HeadAlone q s -> HeadOf (s_in s) q -> reads (s_in s ++ z) q -> AnsweredNow s /\ s_left s = []) ->
  owed (s' :: s :: ss).
Proof.
  intros O L Y Q s1 rest q l1 s0 l2 [= <- <-] E Ow On Al F. destruct l1 as [|a l1]; [injection E as <- _; split; [exists []; now rewrite app_nil_r|now left]|].
  injection E as <- E. cbn [app] in On. inversion On as [|? ? A On']; subst.
  assert (On2 : OnReq q (l1 ++ [s0]) s) by (unfold OnReq in *; rewrite <- L; exact On').
  assert (Lift : Owes BySent q (s :: ss) s -> Owes BySent q (s' :: s :: ss) s').
  { intros (m1 & t & m2 & E1 & On1 & R). exists (s' :: m1),t,m2. split; [cbn; now rewrite E1|]. split; [|exact R].
    cbn [app]. constructor; [exact A|]. unfold OnReq in *. rewrite L. exact On1. }
  destruct (O s ss q l1 s0 l2 eq_refl E Ow On2 Al F) as [(v & V) X]. split; [exists (v ++ y); now rewrite Y, V, app_assoc|].
  intros z R. rewrite Y, <- app_assoc in R. destruct (X _ R) as [Z|Z]; [|right; exact (Lift Z)].
  destruct Q as [->|Q]; [left; now rewrite Y, app_nil_r|]. right. apply Lift.
  assert (S1 : OnReq q [s] s).
  { destruct l1 as [|b l1]; injection E as <- _; inversion On2; subst; constructor; auto; constructor. }
  unfold HeadAlone in Al. rewrite Z in Al, F. destruct (Q q _ S1 Ow Al F R) as [An Le].
  exists [],s,ss. repeat split; auto; apply An.
Qed.

(** ** Runs with care *)
Definition tended ss := Walk origin early_decision ss /\ owed ss.
Lemma tended_fresh : tended [sfresh].
Proof.
  split; [constructor|]. intros s rest q l1 s0 l2 [= <- <-] E _ _ _ _. destruct l1 as [|a [|b l1]]; try discriminate E. injection E as <- _. split; [now exists []|now left].
Qed.
Lemma tend_same ss s s' y : tended (s :: ss) -> SStep origin s s' -> careful origin early_decision s s' -> s_log s' = s_log s -> s_in s' = s_in s ++ y ->
  (y = [] \/ forall q z, OnReq q [s] s -> Owed q true -> HeadAlone q s -> HeadOf (s_in s) q -> reads (s_in s ++ z) q -> AnsweredNow s /\ s_left s = []) ->
  tended (s' :: s :: ss).
Proof.
  intros [W O] H C L Y Q. split; [|eapply owed_same; eauto]. apply WK_step; auto. eapply owed_step; eauto.
  intros q E. rewrite L in E. apply (f_equal (@length _)) in E. rewrite length_app in E. cbn in E. lia.
Qed.
Lemma walk_logs c dec s ss : Walk c dec (s :: ss) -> forall t, In t (s :: ss) -> length (s_log t) <= length (s_log s).
Proof.
  remember (s :: ss) as l eqn:E. intros W. revert s ss E. induction W as [|s0 ss0 s' W IH H _ _]; intros s ss E t I; injection E as <- <-.
  - destruct I as [<-|[]]. auto.
  - destruct I as [<-|I]; [auto|]. specialize (IH _ _ eq_refl t I). destruct (sstep_log _ _ _ H) as [->|(a & ->)]; [exact IH|rewrite length_app; lia].
Qed.
Lemma tend_new ss s s' : tended (s :: ss) -> SStep origin s s' -> careful origin early_decision s s' -> length (s_log s) < length (s_log s') ->
  (forall q, s_log s' = s_log s ++ [Took q] -> reads (s_in s) q /\ HeadOf (s_in s) q) -> tended (s' :: s :: ss).
Proof. intros [W O] H C L R. split; [apply WK_step; auto; eapply owed_step; eauto|]. apply owed_new; [exact (walk_logs _ _ _ _ W)|exact L]. Qed.

(** A step that logs, answers and begins nothing needs no care. *)
Lemma careful_quiet c dec s s' : s_log s' = s_log s -> s_said s' = s_said s -> s_pre s' = s_pre s -> begun s s' = [] -> careful c dec s s'.
Proof.
  intros L S P B.
  assert (F : finished s s' = []) by (unfold finished; rewrite S, P, skip_all; now destruct (pre_final _)).
  constructor.
  - exact (proj1 (refusal_quiet c _ _ L)).
  - now apply dec_same.
  - rewrite F. intros q r [].
  - rewrite F. intros q r [].
  - congruence.
Qed.
Lemma begun_same s s' : s_log s' = s_log s -> s_mode s' = s_mode s \/ s_mode s' = Halted -> begun s s' = [].
Proof. intros L M. unfold begun, fresh_entry. rewrite L, skip_all. destruct M as [->| ->]; now destruct (s_mode s). Qed.

(** ** The steps of the program *)
Section Steps.
Variables (a x : bytes) (e : ending) (l : list entry) (g : list (list response)) (o : bytes) (p : option request) (ss : list sconn).
Hypothesis Good : all_taken l.
Hypothesis T : tended (cursor a x e l g o p :: ss).

(** What comes in is added when the program has nothing to say: then no
    expecting head is alone, or the 100 is out. *)
Lemma alone_preview q z : HeadOf x q -> reads (x ++ z) q -> 1 <= snd (req_version q) -> preview x = Some (bare q).
Proof.
  intros (x1 & H & J & A & O & C) (d & K) V.
  destruct (head_found _ _ _ _ H) as (fs & G).
  pose proof (head_more _ z _ _ _ G) as M. unfold head_of in M,K. fold (line_of q) in M. rewrite M in K.
  injection K as E1 _. subst fs. unfold preview, head_of in *. rewrite G.
  destruct (req_version q) as [j v] eqn:W. cbn [fst snd] in *. subst j.
  rewrite A,O,C. apply Nat.leb_le in V. rewrite V. unfold bare. now rewrite W.
Qed.
Lemma tend_read y : e = EOpen -> drive EOpen x p = Pull -> tended (cursor (a ++ y) (x ++ y) EOpen l g o p :: cursor a x e l g o p :: ss).
Proof.
  intros -> D. eapply (tend_same _ _ _ y); [exact T|exact (W_arrive origin (cursor a x EOpen l g o p) y eq_refl ltac:(discriminate))|apply careful_quiet; auto; apply begun_same; auto|reflexivity|reflexivity|].
  right. intros q z On (X & V & _) _ F R. cbn [cursor s_in] in F, R. destruct p as [h|].
  - split; [|reflexivity]. split; [reflexivity|]. eexists. split; [now left|]. cbn. auto.
  - exfalso. pose proof (pull_silent _ q D (alone_preview _ _ F R V)) as N. change (expects_continue q = true) in X. congruence.
Qed.
Lemma tend_end e' : e = EOpen -> e' <> EOpen -> tended (cursor a x e' l g o p :: cursor a x e l g o p :: ss).
Proof.
  intros -> D. eapply (tend_same _ _ _ []); [exact T|exact (W_end origin (cursor a x EOpen l g o p) e' eq_refl D)|apply careful_quiet; auto; apply begun_same; auto|reflexivity|cbn; now rewrite app_nil_r|now left].
Qed.
End Steps.
