(** REF-X02, X03, X07, X08 at the origin server: every run of the
    program's loop is one run of HF's server machine that keeps the care
    of [RefWalk.careful] at each step, over the very requests of
    [RefTrace.traced]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RSer SpRun Mono HFContext HFOctets HFServerRead HFDuplex HFPersist HFSeq HFServerConn HFLimits HFStatus HFRequestFields HFExpectConn HFIngressDecisionRun.
From FvHttp Require HFH1Lifetime HFPipe HFIngressTransaction.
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

(** *** The 100 *)
Definition heading q := mkSconn a x e l (Bodying q) false (length l) g o [] WOpen [].
Lemma tend_head q : p = None -> HeadOf x q -> tended (heading q :: cursor a x e l g o p :: ss) /\ finished (cursor a x e l g o p) (heading q) = [].
Proof.
  intros -> H.
  assert (F : finished (cursor a x e l g o None) (heading q) = []) by (unfold finished; cbn [cursor heading s_said s_pre pre]; now rewrite skip_all).
  split; [|exact F]. eapply (tend_same _ _ _ []); [exact T|exact (W_pass origin (cursor a x e l g o None) (Bodying q) x eq_refl (R1_head _ _ _ _ _ H))| |reflexivity|cbn; now rewrite app_nil_r|now left].
  constructor.
  - exact (proj1 (refusal_quiet _ (cursor a x e l g o None) (heading q) eq_refl)).
  - now apply dec_same.
  - rewrite F. intros ? ? [].
  - rewrite F. intros ? ? [].
  - intros _. repeat split. exact Good.
  - now apply unsaid.
Qed.
Definition putting z l' g' w p' := mkSconn a z e l' (mode p') false (length l') g' o w WOpen (pre p').
Theorem emit_hundred q : p = None -> HeadOf x q -> 1 <= snd (req_version q) ->
  exists ss', tended (putting x l g (rser interim100) (Some q) :: ss') /\ finished_in (putting x l g (rser interim100) (Some q) :: ss') = finished_in (cursor a x e l g o p :: ss).
Proof.
  intros P H V. destruct (tend_head q P H) as [T1 F1].
  pose proof (W_early origin (heading q) q interim100 (rser interim100) CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl (hundred _)
    ltac:(discriminate) ltac:(intros _; split; [exact V|split; reflexivity]) ltac:(discriminate) ltac:(discriminate)) as A.
  cbn [app heading s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_pre] in A.
  assert (F : finished (heading q) (putting x l g (rser interim100) (Some q)) = []) by (unfold finished; cbn [heading putting s_said s_pre pre]; now rewrite skip_all).
  exists (heading q :: cursor a x e l g o p :: ss). split.
  - eapply (tend_same _ _ _ []); [exact T1|exact A| |reflexivity|cbn; now rewrite app_nil_r|now left]. constructor.
    + exact (proj1 (refusal_quiet _ (heading q) (putting x l g (rser interim100) (Some q)) eq_refl)).
    + eapply (dec_interim _ _ _ interim100); reflexivity.
    + rewrite F. intros ? ? [].
    + rewrite F. intros ? ? [].
    + intros N. now destruct N.
    + now apply unsaid.
  - unfold finished_in. rewrite !along_step, F, F1. now rewrite !app_nil_r.
Qed.

End Steps.

(** *** The answers *)
Lemma kept_quiet x q z : Req lenient_req x q z false -> says_close (req_fields q) = false.
Proof. intros R. pose proof (kept_req _ _ _ R) as K. exact (persists_close _ _ _ _ K). Qed.
Definition closing_state s z l' w s' := s_all s' = s_all s /\ s_in s' = z /\ s_end s' = s_end s /\ s_out s' = s_out s /\ s_left s' = w /\ s_write s' = WLast /\ s_log s' = l'.
(** A final answer before the content is in. *)
Lemma early_final f s ss q r u : tended (s :: ss) -> s_mode s = Bodying q -> s_write s = WOpen -> s_left s = [] -> s_done s = length (s_log s) -> pre_final (s_pre s) = false ->
  RspOctets rstrict (req_method q) u r CClose -> interim (rsp_status r) = false -> says_close (rsp_fields r) = true -> early_decision (HFExpectConn.req_head q) (message f r) ->
  exists s', tended (s' :: s :: ss) /\ closing_state s (s_in s) (s_log s) (wire f r u) s' /\ finished s s' = [(q,message f r)].
Proof.
  intros T M W L D P O I C E.
  pose proof (W_early origin s q _ _ _ true W L M D P (wire_ok f _ _ _ _ O) ltac:(discriminate) ltac:(rewrite same_status, I; discriminate) ltac:(auto)
    ltac:(intros _; split; [intros _ _; rewrite last_last; now rewrite same_close|discriminate])) as A.
  cbn [app] in A. match type of A with SStep _ _ ?s1 => set (s' := s1) in * end.
  assert (F : finished s s' = [(q,message f r)]).
  { unfold finished, s'. cbn [s_said s_pre]. rewrite skip_all, M, P. unfold pre_final in *. rewrite existsb_app, P. cbn [existsb fst]. rewrite same_status, I. cbn [negb andb]. rewrite map_app. cbn [map fst]. rewrite last_last. reflexivity. }
  exists s'. split; [|split; [now repeat split|exact F]].
  eapply (tend_same _ _ _ []); [exact T|exact A| |reflexivity|cbn; now rewrite app_nil_r|now left]. constructor.
  - exact (proj1 (refusal_quiet _ s s' eq_refl)).
  - intros q0 r0 t0 M0 E0 _. rewrite M in M0. injection M0 as <-. unfold s' in E0. cbn [s_pre] in E0. apply app_inv_head in E0. injection E0 as <- _. exact E.
  - rewrite F. intros ? ? _. left. discriminate.
  - rewrite F. intros q0 r0 [[= <- <-]|[]] _. now rewrite same_close.
  - intros N. destruct N. apply begun_same; auto.
  - now apply unsaid.
Qed.

(** A request that has come whole is taken and answered. *)
Definition taking (a z : bytes) e l g o p q (cl : bool) := taken a z e l g o p q cl.
Lemma tend_take a x e l g o p ss q z c : all_taken l -> tended (cursor a x e l g o p :: ss) -> (p = None \/ p = Some q) -> server_says reader e x = SRead q z c ->
  let cl := connection_close q c in Req lenient_req x q z cl /\
  tended (taken a z e l g o p q cl :: cursor a x e l g o p :: ss) /\ finished (cursor a x e l g o p) (taken a z e l g o p q cl) = [].
Proof.
  intros G T P E cl.
  assert (R : Req lenient_req x q z cl).
  { pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as H. rewrite E in H. apply safer_read in H. inversion H; assumption. }
  assert (F : finished (cursor a x e l g o p) (taken a z e l g o p q cl) = []) by (unfold finished; cbn [cursor taken s_said s_pre]; rewrite skip_all; now destruct p).
  split; [exact R|]. split; [|exact F]. apply tend_new; [exact T|exact (take_step _ _ _ _ _ _ _ _ _ _ P R)| |cbn [cursor taken s_log]; rewrite length_app; cbn; lia|].
  - constructor.
    + intros b B. cbn [cursor taken s_log] in B. apply app_inv_head in B. injection B as <-. exact I.
    + now apply dec_same.
    + rewrite F. intros ? ? [].
    + rewrite F. intros ? ? [].
    + intros N. destruct P as [->| ->]; [repeat split; exact G|now destruct N].
    + now apply unsaid.
  - intros q0 Q. cbn [cursor taken s_log s_in] in Q |- *. apply app_inv_head in Q. injection Q as <-. split; [exact (read_reads _ _ _ _ _ E)|].
    inversion R; subst. eexists. repeat split; eassumption.
Qed.
Lemma said_last p r : last (map fst (pre p) ++ [r]) none_yet = r.
Proof. destruct p; reflexivity. Qed.
Theorem emit_answer f a x e l g o p ss q z c r u : all_taken l -> tended (cursor a x e l g o p :: ss) -> (p = None \/ p = Some q) -> server_says reader e x = SRead q z c ->
  let cl := connection_close q c in reply q cl = (r,u,keep cl) ->
  exists s ss' g', tended (s :: ss') /\ (if cl then closing_state (cursor a x e l g o p) z (l ++ [Took q]) (wire f r u) s else s = putting a e o z (l ++ [Took q]) g' (wire f r u) None) /\
    finished_in (s :: ss') = finished_in (cursor a x e l g o p :: ss) ++ [(q,message f r)] /\
    ss' = taken a z e l g o p q cl :: cursor a x e l g o p :: ss.
Proof.
  intros G T P E cl A. destruct (tend_take _ _ _ _ _ _ _ _ _ _ _ G T P E) as (R & T1 & F1). fold cl in R, T1, F1. set (t := taken a z e l g o p q cl) in *.
  assert (W : Wrote (req_method q) (offers_upgrade q) [message f r] (wire f r u) false (keep cl)) by (apply rendered_wrote; exact (proj1 (reply_good _ _ _ _ _ A))).
  assert (C : says_close (rsp_fields (message f r)) = cl).
  { rewrite same_close. destruct (reply_good _ _ _ _ _ A) as [_ [[_ C]|[C _]]]; [exact C|now destruct cl]. }
  assert (Tl : Told Should (map fst (pre p) ++ [message f r]) (if cl then Stop else Next [])) by (intros _ X; rewrite said_last; destruct cl; [exact C|discriminate X]).
  pose proof (W_answer origin t (Took q) [message f r] (wire f r u) (keep cl) cl eq_refl eq_refl (idx l _) (group_ok p _ _ _ _ W) ltac:(destruct cl; discriminate)
    ltac:(destruct cl; congruence || discriminate) (fun D _ => D) Tl ltac:(discriminate) ltac:(destruct p; discriminate)) as H.
  match type of H with SStep _ _ ?s1 => set (s := s1) in * end.
  assert (F : finished t s = [(q,message f r)]).
  { unfold finished, s, t. cbn [taken s_said s_pre s_log s_done]. rewrite skip_app, idx. replace (pre_final (pre p)) with false by now destruct p. now rewrite said_last. }
  exists s,(t :: cursor a x e l g o p :: ss),(g ++ [map fst (pre p) ++ [message f r]]). split; [|split].
  - eapply (tend_same _ _ _ []); [exact T1|exact H| |reflexivity|cbn; now rewrite app_nil_r|now left]. constructor.
    + exact (proj1 (refusal_quiet _ t s eq_refl)).
    + now apply dec_nil.
    + rewrite F. intros q0 r0 [[= <- <-]|[]]. unfold s. cbn [s_write]. destruct cl eqn:Cl; [left; discriminate|right]. split; [exact C|].
      exact (kept_quiet _ _ _ R).
    + rewrite F. intros q0 r0 [[= <- <-]|[]] S. rewrite C. destruct cl eqn:Cl; [reflexivity|].
      pose proof (kept_quiet _ _ _ R). congruence.
    + intros N. destruct N. apply begun_same; [reflexivity|]. unfold s. cbn [s_mode]. destruct cl; auto.
    + intros st0 m0 g0 N0. unfold t in N0. cbn [taken s_log s_done] in N0. rewrite idx in N0. discriminate N0.
  - destruct cl; [now repeat split|]. unfold s, putting. cbn. rewrite length_app, Nat.add_1_r. reflexivity.
  - split; [|reflexivity]. unfold finished_in. rewrite !along_step, F, F1. now rewrite app_nil_r.
Qed.

(** The connection goes over to another protocol. *)
Theorem emit_switch f a x e l g o ss q z c r u : all_taken l -> tended (cursor a x e l g o None :: ss) -> server_says reader e x = SRead q z c ->
  reply q (connection_close q c) = (r,u,CTunnel) ->
  exists s ss', tended (s :: ss') /\ (s_all s = a /\ s_in s = z /\ s_end s = e /\ s_out s = o /\ s_left s = wire f r u /\ s_write s = WSwitched /\ s_log s = l ++ [Took q]) /\
    finished_in (s :: ss') = finished_in (cursor a x e l g o None :: ss) ++ [(q,message f r)].
Proof.
  intros G T E A. destruct (tend_take _ _ _ _ _ _ _ _ _ _ _ G T (or_introl eq_refl) E) as (R & T1 & F1). set (cl := connection_close q c) in *. set (t := taken a z e l g o None q cl) in *.
  destruct (rendered_good f _ _ _ _ _ (reply_good _ _ _ _ _ A)) as [W [[X _]|[_ S]]]; [destruct cl; discriminate X|].
  assert (Ln : Datatypes.S (length l) = length (l ++ [Took q])) by (rewrite length_app; cbn; lia).
  pose proof (W_switch origin t (Took q) [message f r] (wire f r u) eq_refl eq_refl (idx l _) Ln (group_ok None _ _ _ _ W) ltac:(discriminate) ltac:(intros q' [= <-]; exact S) eq_refl) as H.
  match type of H with SStep _ _ ?s1 => set (s := s1) in * end.
  assert (F : finished t s = [(q,message f r)]) by (unfold finished, s, t; cbn [taken s_said s_pre s_log s_done]; rewrite skip_app, idx; reflexivity).
  exists s,(t :: cursor a x e l g o None :: ss). split; [|split; [now repeat split|]].
  - eapply (tend_same _ _ _ []); [exact T1|exact H| |reflexivity|cbn; now rewrite app_nil_r|now left]. constructor.
    + exact (proj1 (refusal_quiet _ t s eq_refl)).
    + now apply dec_nil.
    + rewrite F. intros q0 r0 _. left. discriminate.
    + rewrite F. intros q0 r0 [[= <- <-]|[]] Sc. rewrite same_close. apply (reply_says _ _ _ _ _ A Sc). destruct cl; [reflexivity|].
      pose proof (kept_quiet _ _ _ R). congruence.
    + intros N. destruct N. apply begun_same; [reflexivity|]. now right.
    + intros st0 m0 g0 N0. unfold t in N0. cbn [taken s_log s_done] in N0. rewrite idx in N0. discriminate N0.
  - unfold finished_in. rewrite !along_step, F, F1. now rewrite app_nil_r.
Qed.

(** A message refused for its form, before or after a 100. *)
Theorem emit_refusal f a x e l g o ss st : all_taken l -> tended (cursor a x e l g o None :: ss) -> server_says reader e x = SRefuse (Some st) ->
  exists s ss' m, tended (s :: ss') /\ closing_state (cursor a x e l g o None) x (l ++ [Refused st m]) (wire f (bare_answer st) (rser (bare_answer st))) s /\
    finished_in (s :: ss') = finished_in (cursor a x e l g o None :: ss) /\ exists t, ss' = t :: cursor a x e l g o None :: ss.
Proof.
  intros G T E. destruct (refusal_method x st) as (m & M & Fx).
  destruct (refused_steps f a x e l g o st m E M) as (H & U). set (s0 := cursor a x e l g o None) in *. set (t := refused_at a x e l g o st m) in *. set (s := refused_said f a x e l g o st m) in *.
  assert (F1 : finished s0 t = []) by (unfold finished, s0, t; cbn [cursor refused_at s_said s_pre pre]; now rewrite skip_all).
  assert (F2 : finished t s = []) by (unfold finished, s, t; cbn [refused_said refused_at s_said s_pre s_log s_done]; rewrite skip_app, idx; reflexivity).
  exists s,(t :: s0 :: ss),m. split; [|split; [now repeat split|split; [unfold finished_in; rewrite !along_step, F1, F2; now rewrite !app_nil_r|now exists t]]].
  eapply (tend_same _ _ _ []); [apply tend_new; [exact T|exact H| |unfold s0, t; cbn [cursor refused_at s_log]; rewrite length_app; cbn; lia|]|exact U| |reflexivity|cbn; now rewrite app_nil_r|now left].
  - constructor.
    + intros b B. unfold s0, t in B. cbn [cursor refused_at s_log] in B. apply app_inv_head in B. injection B as <-. exact Fx.
    + now apply dec_same.
    + rewrite F1. intros ? ? [].
    + rewrite F1. intros ? ? [].
    + intros _. repeat split. exact G.
    + now apply unsaid.
  - intros q Q. unfold s0, t in Q. cbn [cursor refused_at s_log] in Q. apply app_inv_head in Q. discriminate Q.
  - constructor.
    + exact (proj1 (refusal_quiet _ t s eq_refl)).
    + now apply dec_nil.
    + rewrite F2. intros ? ? [].
    + rewrite F2. intros ? ? [].
    + intros N. destruct N. apply begun_same; [reflexivity|now left].
    + intros st0 m0 g0 _ Eg. unfold s, t in Eg. cbn [refused_said refused_at s_said] in Eg. apply app_inv_head in Eg. injection Eg as <-.
      eexists. split; [reflexivity|]. unfold brief. destruct (same_lengths f (bare_answer st)) as [-> ->]. split; reflexivity.
Qed.

(** *** Any part of it written, and the end *)
Definition sofar s v u := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s ++ v) u (s_write s) (s_pre s).
Lemma quiet_careful s s' : s_log s' = s_log s -> s_said s' = s_said s -> s_pre s' = s_pre s -> s_mode s' = s_mode s \/ s_mode s' = Halted -> careful origin early_decision s s'.
Proof. intros L S P M. apply careful_quiet; auto. now apply begun_same. Qed.
Lemma quiet_finished s s' : s_said s' = s_said s -> s_pre s' = s_pre s -> finished s s' = [].
Proof. intros S P. unfold finished. rewrite S, P, skip_all. now destruct (pre_final _). Qed.
Theorem write_part s ss v u : tended (s :: ss) -> s_left s = v ++ u -> s_write s = WOpen \/ s_write s = WLast \/ s_write s = WSwitched ->
  tended (sofar s v u :: s :: ss) /\ finished_in (sofar s v u :: s :: ss) = finished_in (s :: ss).
Proof.
  intros T L W. split; [|unfold finished_in; rewrite along_step, quiet_finished by reflexivity; apply app_nil_r].
  eapply (tend_same _ _ _ []); [exact T|exact (W_write origin s v u L W)|apply quiet_careful; auto|reflexivity|cbn; now rewrite app_nil_r|now left].
Qed.
(** The program closes: HF's server shuts its side, at whatever point. *)
Definition closed s := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WShut (s_pre s).
Theorem close_now s ss : tended (s :: ss) -> s_write s <> WGone ->
  tended (closed s :: s :: ss) /\ finished_in (closed s :: s :: ss) = finished_in (s :: ss).
Proof.
  intros T W. split; [|unfold finished_in; rewrite along_step, quiet_finished by reflexivity; apply app_nil_r].
  eapply (tend_same _ _ _ []); [exact T|exact (W_shut origin s W)|apply quiet_careful; auto|reflexivity|cbn; now rewrite app_nil_r|now left].
Qed.

Lemma read_headof e x q z c : server_says reader e x = SRead q z c -> HeadOf x q.
Proof.
  intros E. pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Q.
  inversion Q; subst. eexists. repeat split; eassumption.
Qed.

(** ** The loop

    [answered a qr]: the exchange of the session and the entry of the
    machine's run are about one request and one response. *)
Section Loop.
Variable R : renderer -> Prop.
(** What is known of each response that the machine records. *)
Variable known : request -> response -> Prop.
Hypothesis replies_known : forall f q cl r u k, R f -> reply q cl = (r,u,k) -> k <> CTunnel -> known q (message f r).
Local Abbreviation asked := HFIngressTransaction.message.
Definition matched (a : HFIngressTransaction.exchange) (qr : request * response) :=
  fst qr = asked a /\ last_words a (to_resp (snd qr)) /\ known (asked a) (snd qr).
Definition walks a x e o p xs := exists g ss, let s := cursor a x e (map Took (map asked xs)) g o p in
  tended (s :: ss) /\ Forall2 matched xs (finished_in (s :: ss)).
Definition walking evs e x p xs :=
  match p with
  | None => walks (got evs) x e (put evs) None xs
  | Some h => HeadOf x h /\ forall q, HeadOf x q -> walks (got evs) x e (put evs) (Some q) xs
  end.
Lemma all_asked xs : all_taken (map Took (map asked xs)).
Proof. apply Forall_forall. intros a I. apply in_map_iff in I as (q & <- & _). eauto. Qed.
Lemma quiet_more_finished s s' ss : s_said s' = s_said s -> s_pre s' = s_pre s -> finished_in (s' :: s :: ss) = finished_in (s :: ss).
Proof. intros S P. unfold finished_in. rewrite along_step, quiet_finished by assumption. apply app_nil_r. Qed.
Lemma writing s ss : tended (s :: ss) -> s_write s = WOpen \/ s_write s = WLast \/ s_write s = WSwitched ->
  tended (sofar s (s_left s) [] :: s :: ss) /\ finished_in (sofar s (s_left s) [] :: s :: ss) = finished_in (s :: ss).
Proof. intros T W. apply write_part; [exact T|now rewrite app_nil_r|exact W]. Qed.

Theorem run_walking evs e x p : Run R evs e x p -> exists xs ws t ps qs, traced R evs x p xs ws t ps qs /\ walking evs e x p xs.
Proof.
  apply (run_traced_with R walking).
  - exists [],[]. split; [exact tended_fresh|constructor].
  - intros evs0 x0 p0 y l J D.
    assert (A : forall h, (h = None <-> p0 = None) -> walks (got evs0) x0 EOpen (put evs0) h l -> walks (got (evs0 ++ [Got y])) (x0 ++ y) EOpen (put (evs0 ++ [Got y])) h l).
    { intros h N (g & ss & T & F). rewrite got_app, put_app, got_one, put_one, app_nil_r. exists g. eexists. split.
      - apply tend_read; [exact T|reflexivity|]. destruct h, p0; try exact D; exfalso; destruct N as [N1 N2]; [discriminate (N2 eq_refl)|discriminate (N1 eq_refl)].
      - rewrite quiet_more_finished by reflexivity. exact F. }
    destruct p0 as [h|]; [|now apply A]. destruct J as [H J]. split; [now apply head_of_more|].
    intros q Q. apply A; [split; discriminate|]. apply J. exact (proj1 (earlier_head _ _ _ _ H Q)).
  - intros evs0 x0 p0 e0 l J N.
    assert (A : forall h, walks (got evs0) x0 EOpen (put evs0) h l -> walks (got (evs0 ++ [Eof e0])) x0 e0 (put (evs0 ++ [Eof e0])) h l).
    { intros h (g & ss & T & F). rewrite got_app, put_app, got_one, put_one, !app_nil_r. exists g. eexists. split.
      - apply (tend_end _ _ _ _ _ _ _ _ T e0 eq_refl N).
      - rewrite quiet_more_finished by reflexivity. exact F. }
    destruct p0 as [h|]; [|now apply A]. destruct J as [H J]. split; [exact H|]. auto.
  - intros evs0 e0 x0 q l (g & ss & T & F) (X & V & C & Rd).
    destruct Rd as (d & Rd).
    pose proof (proj2 C) as Hd.
    split; [exact Hd|]. intros q' H'.
    assert (V' : 1 <= snd (req_version q')) by (rewrite <- (proj2 (earlier_head _ [] _ _ Hd (head_of_more _ _ [] H'))); exact V).
    rewrite got_app, put_app, got_one, put_one, app_nil_r.
    destruct (emit_hundred _ _ _ _ _ _ _ _ (all_asked _) T q' eq_refl H' V') as (ss' & T1 & F1).
    destruct (writing _ _ T1 (or_introl eq_refl)) as [T2 F2]. exists g. eexists. split; [exact T2|]. exact (eq_ind_r (Forall2 matched l) F (eq_trans F2 F1)).
  - intros f evs0 e0 x0 p0 q z c r u l Rf J E Cl A a Aq Lw.
    assert (W : exists h, (h = None \/ h = Some q) /\ walks (got evs0) x0 e0 (put evs0) h l).
    { destruct p0 as [h|]; [|exists None; auto]. exists (Some q). split; [auto|]. apply (proj2 J). exact (read_headof _ _ _ _ _ E). }
    destruct W as (h & Ph & g & ss & T & F). unfold walking, walks. rewrite got_app, put_app, got_one, put_one, app_nil_r.
    destruct (emit_answer f _ _ _ _ _ _ _ _ q z c r u (all_asked _) T Ph E) as (s & ss' & g' & T1 & Sh & F1 & _); [rewrite Cl; exact A|].
    rewrite Cl in Sh. subst s. destruct (writing _ _ T1 (or_introl eq_refl)) as [T2 F2].
    exists g'. eexists. cbv zeta. rewrite !map_app. cbn [map]. rewrite Aq. split; [exact T2|].
    refine (eq_ind_r (Forall2 matched (l ++ [a])) _ (eq_trans F2 F1)). apply Forall2_app; [exact F|]. constructor; [|constructor].
    split; [now rewrite Aq|]. split; [exact Lw|]. rewrite Aq. eapply replies_known; [exact Rf|exact A|discriminate].
Qed.

(** ** Each output

    What the program writes next, with what it adds to the record and to
    the answers: a 100, a whole request answered, the change to another
    protocol, an upload refused on its header section, a message refused
    for its form, and the same after a 100 was sent. *)
Inductive next_by f e x (p : option request) : list entry -> list (request * response) -> bytes -> cont -> Prop :=
| EB_hundred h : p = None -> expecting x h -> next_by f e x p [] [] (rser interim100) (Again x (Some h))
| EB_whole q z c r u : server_says reader e x = SRead q z c -> let cl := connection_close q c in reply q cl = (r,u,keep cl) ->
    next_by f e x p [Took q] [(q,message f r)] (wire f r u) (if cl then Last else Again z None)
| EB_switch q z c r u : p = None -> server_says reader e x = SRead q z c -> reply q (connection_close q c) = (r,u,CTunnel) ->
    next_by f e x p [Took q] [(q,message f r)] (wire f r u) (Handoff z)
| EB_large q : p = None -> HeadOf x q -> early_upload q = true ->
    next_by f e x p [] [(q,message f early413)] (wire f early413 (rser early413)) Last
| EB_refuse st m : p = None -> server_says reader e x = SRefuse (Some st) ->
    next_by f e x p [Refused st m] [] (wire f (bare_answer st) (rser (bare_answer st))) Last
| EB_late h st : p = Some h -> server_says reader e x = SRefuse (Some st) ->
    next_by f e x p [] [(h,message f (bare_answer st))] (wire f (bare_answer st) (rser (bare_answer st))) Last.
Definition stands_at s evs e w n := s_all s = got evs /\ s_end s = e /\ s_out s = put evs /\ s_left s = w /\
  match n with Last => s_write s = WLast | Handoff z => s_write s = WSwitched /\ s_in s = z | Again z _ => s_write s = WOpen /\ s_in s = z end.
Theorem next_walking f evs e x p xs w n : walking evs e x p xs -> drive_with f e x p = Output w n ->
  exists s ss more rs last, tended (s :: ss) /\ stands_at s evs e w n /\ s_log s = map Took (map asked xs) ++ more /\
    finished_in (s :: ss) = rs ++ last /\ Forall2 matched xs rs /\ next_by f e x p more last w n.
Proof.
  intros J D. destruct (push_does _ _ _ _ _ _ D) as [q -> X|q -> E Pr U|q z c r u E Ow cl A|q z c r u -> E Ow A|st E].
  - destruct J as (g & ss & T & F). destruct X as (X & V & [M Hd] & Rd).
    destruct (emit_hundred _ _ _ _ _ _ _ _ (all_asked _) T q eq_refl Hd V) as (ss' & T1 & F1).
    eexists. exists ss',[]. eexists. exists []. split; [exact T1|]. split; [now repeat split|]. split; [cbn; now rewrite app_nil_r|].
    split; [rewrite app_nil_r; exact F1|]. split; [exact F|]. constructor; [reflexivity|]. repeat split; auto.
  - destruct J as (g & ss & T & F). destruct (preview_sound _ _ Pr) as [Hd V].
    destruct (tend_head _ _ _ _ _ _ _ _ (all_asked _) T q eq_refl Hd) as [T1 F1].
    assert (O : rser_ok (req_method q) early413 = true).
    { unfold early_upload in U. apply andb_true_iff in U as [_ M]. apply bytes_eqb_eq in M. rewrite M. reflexivity. }
    assert (O' : RspOctets rstrict (req_method q) (rser early413) early413 CClose).
    { pose proof (octets_of _ _ O) as Z. unfold tunnel in Z. destruct (bytes_eqb _ s_CONNECT); exact Z. }
    destruct (early_final f _ _ q early413 (rser early413) T1 eq_refl eq_refl eq_refl eq_refl eq_refl O' eq_refl eq_refl) as (s & T2 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & F2).
    { left. exists q,f. auto. }
    exists s. eexists. exists [],(finished_in (cursor (got evs) x e (map Took (map asked xs)) g (put evs) None :: ss)),[(q,message f early413)].
    split; [exact T2|]. split; [now repeat split|]. split; [rewrite S7; now rewrite app_nil_r|].
    split; [unfold finished_in; rewrite !along_step, F1, F2; now rewrite app_nil_r|]. split; [exact F|]. now constructor.
  - assert (W : exists h, (h = None \/ h = Some q) /\ walks (got evs) x e (put evs) h xs).
    { destruct p as [h|]; [|exists None; auto]. exists (Some q). split; [auto|]. apply (proj2 J). exact (read_headof _ _ _ _ _ E). }
    destruct W as (h & Ph & g & ss & T & F).
    destruct (emit_answer f _ _ _ _ _ _ _ _ q z c r u (all_asked _) T Ph E A) as (s & ss' & g' & T1 & Sh & F1 & _). fold cl in Sh.
    exists s,ss',[Took q]. eexists. eexists. split; [exact T1|]. split; [|split].
    { destruct cl; [destruct Sh as (S1 & S2 & S3 & S4 & S5 & S6 & S7)|subst s]; now repeat split. }
    { destruct cl; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Sh))))))|now subst s]. } split; [exact F1|]. split; [exact F|]. eapply EB_whole; eauto.
  - destruct J as (g & ss & T & F).
    destruct (emit_switch f _ _ _ _ _ _ _ q z c r u (all_asked _) T E A) as (s & ss' & T1 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & F1).
    exists s,ss',[Took q]. eexists. eexists. split; [exact T1|]. split; [now repeat split|]. split; [exact S7|]. split; [exact F1|]. split; [exact F|]. eapply EB_switch; eauto.
  - destruct p as [h|].
    + destruct J as [Hd J]. destruct (J h Hd) as (g & ss & T & F).
      destruct (says_status _ _ _ _ E) as (j & Ej & I). injection Ej as <-.
      destruct (bare_ok (req_method h) st I) as [O K].
      pose proof (octets_of _ _ O) as O'. cbn [bare_answer rsp_status rsp_fields] in O'. rewrite K in O'.
      destruct (early_final f _ _ h (bare_answer st) (rser (bare_answer st)) T eq_refl eq_refl eq_refl eq_refl eq_refl O') as (s & T2 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & F2).
      { cbn [bare_answer rsp_status]. destruct I as [<-|[<-|[<-|[]]]]; reflexivity. }
      { reflexivity. }
      { right. now rewrite same_status. }
      exists s. eexists. exists [],(finished_in (cursor (got evs) x e (map Took (map asked xs)) g (put evs) (Some h) :: ss)),[(h,message f (bare_answer st))].
      split; [exact T2|]. split; [now repeat split|]. split; [rewrite S7; now rewrite app_nil_r|].
      split; [unfold finished_in; rewrite along_step, F2; reflexivity|]. split; [exact F|]. now constructor.
    + destruct J as (g & ss & T & F).
      destruct (emit_refusal f _ _ _ _ _ _ _ st (all_asked _) T E) as (s & ss' & m & T1 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & F1 & _).
      exists s,ss',[Refused st m]. eexists. exists []. split; [exact T1|]. split; [now repeat split|]. split; [exact S7|].
      split; [rewrite app_nil_r; exact F1|]. split; [exact F|]. now constructor.
Qed.
End Loop.
