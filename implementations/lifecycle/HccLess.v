(** * IV826, IV827, IV829: records of HCC v1 that say less

    [Less o o']: [o'] is [o] with the writer's list of messages left out, or
    with the last message read only begun.

    - [less_WF], [less_Consistent], [less_Safe]: with both writers' lists
      kept, a safe record stays safe;
    - [less_Gap]: with one of them left out it is a gap;
    - [unfinished_viol]: a list that holds only the messages that the writer
      has finished, beside a response to a later one, is a violation;
    - [content_unknown]: a listed message with unknown content is not
      complete;
    - [safe_needs_message]: so a safe record with a response numbered [k]
      lists more than [k] whole messages of the writer.

    These are facts about HCC v1 alone; its definitions are not changed.
    No axiom. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Spec RHccI RHop4 RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop3 RResolve H1Joint SMCore HCCv1.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section LESS.
Context {V : Type}.
(** [o'] says less than [o]: the writer's messages may be left out, and the
    last message read may be one that the reader has only begun. *)
Definition ReadLess (o o' : @iobs V) : Prop :=
  (ir o' = ir o /\ ip o' = ip o) \/
  (ip o = None /\ exists R sp0 v0 sp, ir o = R ++ [(sp0, v0)] /\ ir o' = R /\ ip o' = Some sp /\ fst sp = fst sp0 /\ fst sp < snd sp /\ snd sp <= snd sp0).
Record Less (o o' : @iobs V) : Prop := mkLess { le_w : iw o' = iw o \/ iw o' = None; le_r : ReadLess o o'; le_g : ig o' = ig o; le_c : ic o' = ic o }.

Lemma seq_front (l : list span) x : Seq (l ++ [x]) -> Seq l.
Proof.
  intros (E & N). split.
  - intros i j L Lj. pose proof (E i j L ltac:(rewrite length_app; cbn; lia)) as X. rewrite !app_nth1 in X by lia. exact X.
  - intros j Lj. pose proof (N j ltac:(rewrite length_app; cbn; lia)) as X. rewrite !app_nth1 in X by lia. exact X.
Qed.
Lemma less_wf o o' : Less o o' -> ObsWF o -> ObsWF o'.
Proof.
  intros [W R G C] (A1 & A2 & A3 & A4). unfold ObsWF. rewrite G, C. split; [destruct W as [->| ->]; [exact A1|discriminate]|]. split; [|auto].
  destruct R as [(-> & _)|(_ & R & sp0 & v0 & sp & E & -> & _)]; [exact A2|]. rewrite E, map_app in A2. exact (seq_front _ _ A2).
Qed.
Lemma less_ir o o' j x : Less o o' -> nth_error (ir o') j = Some x -> nth_error (ir o) j = Some x.
Proof.
  intros [_ R _ _] E. destruct R as [(Q & _)|(_ & R & sp0 & v0 & sp & Q & Q' & _)]; [rewrite <- Q; exact E|]. rewrite Q' in E. rewrite Q, nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
Qed.
Lemma less_hcci ok o o' xs : Less o o' -> HCCIx ok o xs -> HCCIx ok o' xs.
Proof.
  intros L (H & Hv & (W1 & W2 & W3) & (R1 & R2 & R3) & X). pose proof L as [W R G C]. exists H. split; [exact Hv|]. split; [|split; [|exact X]].
  - unfold CompatWI. rewrite C. split; [destruct W as [->| ->]; [exact W1|discriminate]|]. auto.
  - unfold CompatRI. rewrite G. split; [intros j sp v E; exact (R1 j sp v (less_ir _ _ _ _ L E))|]. split; [|exact R3].
    destruct R as [(Q & Q')|(No & R & sp0 & v0 & sp & Q & Q' & Ip & F & N & S)]; [rewrite Q, Q'; exact R2|]. rewrite Ip, Q'. intros sp1 E. injection E as <-.
    destruct (R1 (length R) sp0 v0 ltac:(rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity)) as (v1 & g & Eh & _). eauto 8.
Qed.
Lemma less_proc o o' k sp : Less o o' -> @RHop3.Proc V o k sp -> @RHop3.Proc V o' k sp.
Proof.
  intros [W R G C] P. destruct R as [(Q & Q')|(No & R & sp0 & v0 & sp1 & Q & Q' & Ip & F & N & S)].
  - unfold RHop3.Proc. rewrite Q, Q'. exact P.
  - unfold RHop3.Proc in *. rewrite Q', Ip. destruct P as [(v & E)|(-> & p & E & F')].
    + rewrite Q in E. destruct (Nat.lt_ge_cases k (length R)) as [L|L]; [left; exists v; rewrite nth_error_app1 in E by exact L; exact E|]. right.
      assert (k = length R) as -> by (pose proof (proj1 (nth_error_Some (R ++ [(sp0, v0)]) k) ltac:(congruence)) as X; rewrite length_app in X; cbn in X; lia).
      rewrite nth_error_app2, Nat.sub_diag in E by lia. injection E as -> ->. eauto.
    + congruence.
Qed.
Lemma less_in o o' x : Less o o' -> In x (ir o') -> In x (ir o).
Proof. intros L I. apply In_nth_error in I as (j & E). exact (nth_error_In _ _ (less_ir _ _ _ _ L E)). Qed.
Lemma less_iw o o' w : Less o o' -> iw o' = Some w -> iw o = Some w.
Proof. intros [[Q|Q] _ _ _] E; congruence. Qed.
Lemma less_wof o o' k x : Less o o' -> nth_error (@RHop3.wof V o') k = Some x -> nth_error (@RHop3.wof V o) k = Some x.
Proof. intros [[Q|Q] _ _ _] E; unfold RHop3.wof in *; rewrite Q in E; [exact E|destruct k; discriminate E]. Qed.
End LESS.

(** One client connection [o], one connection to the origin [u]. *)
Section OBS.
Variables (o u o' u' : @iobs qview) (fqs : list ((nat * nat) * nat)) (frs : list ((nat * nat) * nat * (nat * nat))) (own : list (nat * nat)) (pe : list nat) (st : list ((nat * nat) * nat)) (cr : bool) (en : list (nat * nat)) (b1 b2 : bool) (cv uv : list (span * rview) * list (span * rview)).
Definition two (o u : @iobs qview) : HCCv1.Observation := RH (Hop5 (Hop4 [(o, [])] u [] fqs [] frs own pe st true cr en) [(b1, [])] (b2, [])) [cv] uv.
Hypotheses (Lo : Less o o') (Lu : Less u u').
Hypotheses (No : forall s, ~ In (s, None) (ig o)) (Nu : forall s, ~ In (s, None) (ig u)).
Lemma one_conn {T} (x y : T) c : nth_error [x] c = Some y -> c = 0 /\ x = y.
Proof. destruct c as [|[|c]]; cbn; intros E; try discriminate E. injection E as ->. auto. Qed.
Theorem less_WF : HCCv1.WF (two o u) -> HCCv1.WF (two o' u').
Proof.
  intros (((W4 & F1 & F2) & Lc & Cc & (Cu & Eu) & I1 & I2) & S1 & S2 & S3). pose proof Lo as [_ _ Go Co]. pose proof Lu as [_ _ Gu Cu'].
  destruct W4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  assert (Ia : forall c i, cinst (h4 (h5 (two o' u'))) c i = cinst (h4 (h5 (two o u))) c i) by (intros [|[|c]] i; unfold cinst; cbn; rewrite ?Go; reflexivity).
  assert (Ib : forall k, uinst (h4 (h5 (two o' u'))) k = uinst (h4 (h5 (two o u))) k) by (intros k; unfold uinst; cbn; rewrite Cu'; reflexivity).
  assert (Ra : forall a, RefA (h4 (h5 (two o u))) a -> RefA (h4 (h5 (two o' u'))) a).
  { intros a (R1 & R2). split; [exact R1|]. intros o1 xs w E Ew. cbn in E. destruct (one_conn _ _ _ E) as (E0 & E1). injection E1 as <- <-. refine (R2 o [] w _ (less_iw _ _ _ Lo Ew)). cbn. rewrite E0. reflexivity. }
  assert (Rk : forall k, RefK (h4 (h5 (two o u))) k -> RefK (h4 (h5 (two o' u'))) k) by (intros k R w Ew; exact (R w (less_iw _ _ _ Lu Ew))).
  assert (CW : forall x x' p, Less x x' -> ConnWF qm rmeth x p -> ConnWF qm rmeth x' p).
  { intros x x' p L (B1 & B2 & B3 & B4 & B5 & B6). pose proof L as [_ _ G C]. unfold ConnWF. rewrite G, C. do 4 (split; [assumption|]). split.
    - intros s j r sp v I E. exact (B5 s j r sp v I (less_ir _ _ _ _ L E)).
    - intros i s r w sp v I Ew. exact (B6 i s r w sp v I (less_iw _ _ _ L Ew)). }
  assert (EW : forall (x x' : @iobs qview) v b, Less x x' -> EndWF rclose x v b -> EndWF rclose x' v b) by (intros x x' v b [_ _ G _] B; unfold EndWF, last_resp in *; rewrite G; exact B).
  assert (IP : forall x x' : @iobs qview, Less x x' -> IpOK x -> IpOK x').
  { intros x x' [_ R _ _] B sp E. destruct R as [(_ & Q)|(_ & R & sp0 & v0 & sp1 & _ & _ & Q & _ & N & _)]; [apply B; congruence|]. rewrite Q in E. injection E as <-. exact N. }
  assert (OW : forall x x' : @iobs qview, Less x x' -> XObsWF x [] -> XObsWF x' []) by (intros x x' L (B & _); split; [exact (less_wf _ _ L B)|constructor]).
  split; [split; [split; [|split; [exact F1|exact F2]]|]|].
  - split; [|split; [exact (OW _ _ Lu A2)|]].
    { intros c o1 xs E. destruct (one_conn _ _ _ E) as (_ & E1). injection E1 as <- <-. exact (OW _ _ Lo (A1 0 o [] eq_refl)). }
    split. { intros _ k L. apply (A3 eq_refl k). apply nth_error_Some in L. destruct (nth_error (RHop3.wof (up (h4 (h5 (two o' u'))))) k) as [x|] eqn:E; [|congruence]. apply nth_error_Some. change (nth_error (RHop3.wof u) k <> None). rewrite (less_wof _ _ _ _ Lu E). discriminate. }
    split. { intros Q c i m. rewrite Ia. exact (A4 Q c i m). }
    split. { intros a k I. destruct (A5 a k I). auto. }
    split. { intros k []. }
    split. { intros a m k n I. rewrite Ia, Ib. destruct (A7 a m k n I) as (? & ? & ?). auto. }
    split. { intros a I. exact (Ra a (A8 a I)). }
    split. { intros k I. exact (Rk k (A9 k I)). }
    split. { intros k n s I. rewrite Ib. exact (A10 k n s I). }
    split; [exact A11|]. intros a I. exact (Ra a (A12 a I)).
  - split; [exact Lc|]. split; [|split; [|split]].
    + intros c o1 xs E. destruct (one_conn _ _ _ E) as (-> & E1). injection E1 as <- <-. destruct (Cc 0 o [] eq_refl) as (B1 & B2). split; [exact (CW _ _ _ Lo B1)|exact (EW _ _ _ _ Lo B2)].
    + split; [exact (CW _ _ _ Lu Cu)|exact (EW _ _ _ _ Lu Eu)].
    + intros c o1 xs E. destruct (one_conn _ _ _ E) as (_ & E1). injection E1 as <- <-. exact (IP _ _ Lo (I1 0 o [] eq_refl)).
    + exact (IP _ _ Lu I2).
  - split; [exact S1|]. split; [exact S2|]. intros k n s0 s r I E. rewrite Ib in E. exact (S3 k n s0 s r I E).
Qed.
Theorem less_Consistent : HCCv1.Consistent (two o u) -> HCCv1.Consistent (two o' u').
Proof.
  intros (((A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10) & G1 & G2 & Rl) & T). pose proof Lo as [_ _ Go Co]. pose proof Lu as [_ _ Gu Cu'].
  assert (Ia : forall c i, cinst (h4 (h5 (two o' u'))) c i = cinst (h4 (h5 (two o u))) c i) by (intros [|[|c]] i; unfold cinst; cbn; rewrite ?Go; reflexivity).
  assert (Ib : forall k, uinst (h4 (h5 (two o' u'))) k = uinst (h4 (h5 (two o u))) k) by (intros k; unfold uinst; cbn; rewrite Cu'; reflexivity).
  assert (Cv : forall c i v, cval (h4 (h5 (two o' u'))) c i = Some v -> cval (h4 (h5 (two o u))) c i = Some v).
  { intros [|[|c]] i v; unfold cval; cbn; try (intros E; exact E). intros E. destruct (nth_error (RHop3.wof o') i) as [x|] eqn:Ex; [|discriminate E]. rewrite (less_wof _ _ _ _ Lo Ex). exact E. }
  assert (Pv : forall k v, pval (h4 (h5 (two o' u'))) k = Some v -> pval (h4 (h5 (two o u))) k = Some v).
  { intros k v. unfold pval; cbn. intros E. destruct (nth_error (RHop3.wof u') k) as [x|] eqn:Ex; [|discriminate E]. rewrite (less_wof _ _ _ _ Lu Ex). exact E. }
  split; [split; [|split; [exact G1|split; [exact G2|]]]|].
  - split. { intros c o1 xs E. destruct (one_conn _ _ _ E) as (-> & E1). injection E1 as <- <-. left. apply (less_hcci _ _ _ _ Lo). exact (proj1 (hccixr_no_conn _ _ _ _ _ No) (A1 0 o [] eq_refl)). }
    split. { left. apply (less_hcci _ _ _ _ Lu). exact (proj1 (hccixr_no_conn _ _ _ _ _ Nu) A2). }
    split. { intros c i k v v' I E1 E2. exact (A3 c i k v v' I (Cv _ _ _ E1) (Pv _ _ E2)). }
    do 4 (split; [assumption|]).
    split. { intros Q a m k n I n' L En. rewrite Ib in L. apply (A8 Q a m k n I n' L). destruct En as [En|[En|(i' & Li & En)]]; [left; exact En|right; left; exact En|right; right]. exists i'. rewrite Ia in En. auto. }
    split; [exact A9|]. intros a m k n sp v I E. destruct (A10 a m k n sp v I (less_wof _ _ _ _ Lu E)) as [P|(s & E1 & I1)]; [left; exact (less_proc _ _ _ _ Lu P)|destruct (Nu s I1)].
  - intros a m k n s s' ra rb I E1 E2. unfold hx in *. rewrite Ib in E1. rewrite Ia in E2. exact (Rl a m k n s s' ra rb I E1 E2).
  - intros c i k v v' I E1 E2. exact (T c i k v v' I (Cv _ _ _ E1) (Pv _ _ E2)).
Qed.
Theorem less_Complete : iw o' <> None -> iw u' <> None -> HCCv1.Complete (two o u) -> HCCv1.Complete (two o' u').
Proof.
  intros W1 W2 (((K4 & K5) & F1 & F2) & L1 & L2). pose proof Lo as [Qo _ Go Co]. pose proof Lu as [Qu _ Gu Cu']. destruct K4 as (A1 & A2 & A3 & A4 & A5 & A6).
  assert (Vw : forall x x', Less x x' -> iw x' <> None -> (exists w, iw x = Some w) /\ Views qfull x -> (exists w, iw x' = Some w) /\ Views qfull x').
  { intros x x' L N ((w & Ew) & B1 & B2). pose proof L as [[Q|Q] _ _ _]; [|congruence]. split; [exists w; congruence|]. split; [unfold RHop3.wof in *; rewrite Q; exact B1|]. intros y I. exact (B2 y (less_in _ _ _ L I)). }
  assert (CF : forall (x x' : @iobs qview) p, Less x x' -> ConnFull rfullc x p -> ConnFull rfullc x' p) by (intros x x' p [_ _ G C] B; unfold ConnFull in *; rewrite G, C; exact B).
  assert (Nr : forall (x x' : @iobs qview) b c i s, Less x x' -> (forall s, ~ In (s, None) (ig x)) -> ~ RResolve.Resolves0 x' b c i s).
  { intros x x' b c i s [_ _ G _] N (_ & (g & Eg) & _). apply (N s). rewrite <- G, Eg. apply in_or_app. right. left. reflexivity. }
  split; [split; [split; [|split; [|split; [|split]]]|split]|split].
  - split; [|split; [|split; [|split; [exact A4|split; [exact A5|]]]]].
    + intros c o1 xs E. destruct (one_conn _ _ _ E) as (-> & E1). injection E1 as <- <-. exact (Vw _ _ Lo W1 (A1 0 o [] eq_refl)).
    + exact (proj1 (Vw _ _ Lu W2 (conj A2 A3))).
    + exact (proj2 (Vw _ _ Lu W2 (conj A2 A3))).
    + intros a m k n n' I L. unfold uinst in L. cbn in L. rewrite Cu' in L. exact (A6 a m k n n' I L).
  - intros c o1 xs s E I. destruct (one_conn _ _ _ E) as (_ & E1). injection E1 as <- <-. rewrite Go in I. destruct (No s I).
  - cbn. intros s I. rewrite Gu in I. destruct (Nu s I).
  - intros c o1 xs c' i s E Rs. destruct (one_conn _ _ _ E) as (_ & E1). injection E1 as <- <-. destruct (Nr _ _ _ _ _ _ Lo No Rs).
  - intros c' i s Rs. destruct (Nr _ _ _ _ _ _ Lu Nu Rs).
  - intros c o1 xs E. destruct (one_conn _ _ _ E) as (-> & E1). injection E1 as <- <-. exact (CF _ _ _ Lo (F1 0 o [] eq_refl)).
  - exact (CF _ _ _ Lu F2).
  - intros c o1 xs s E I. destruct (one_conn _ _ _ E) as (_ & E1). injection E1 as <- <-. rewrite Go in I. destruct (No s I).
  - cbn. intros s I. rewrite Gu in I. destruct (Nu s I).
Qed.
(** With both writers known: the verdict stays "Safe". *)
Corollary less_Safe : iw o' <> None -> iw u' <> None -> HCCv1.Safe (two o u) -> HCCv1.Safe (two o' u').
Proof. intros A B (W & K & C). split; [exact (less_WF W)|]. split; [exact (less_Complete A B K)|exact (less_Consistent C)]. Qed.
(** With one of them left out: no conflict, and no safe verdict. *)
Corollary less_Gap : iw o' = None \/ iw u' = None -> HCCv1.WF (two o u) -> HCCv1.Consistent (two o u) -> HCCv1.Gap (two o' u').
Proof.
  intros N W C. split; [exact (less_WF W)|]. split; [|exact (less_Consistent C)]. intros (((K4 & _) & _) & _). destruct K4 as (A1 & (w & A2) & _). destruct N as [N|N].
  - destruct (A1 0 o' [] eq_refl) as ((w1 & E) & _). congruence.
  - cbn in A2. congruence.
Qed.
End OBS.

(** ** The writer's list when a message is not finished

    A response with number [k], and a list of the messages that the writer
    has finished, fewer than [k + 1]: no history has both. *)
Theorem unfinished_conflict {V : Type} (ok : V -> V -> Prop) (o : @iobs V) xs w s k : iw o = Some w -> In (s, Some k) (ig o) -> length w <= k -> ~ HCCIx ok o xs.
Proof.
  intros Ew I L (H & _ & (W1 & _) & (_ & _ & R3) & _). destruct (W1 w Ew) as (E1 & _). assert (Lh : length H = length w) by (apply (f_equal (@length _)) in E1; rewrite !length_map in E1; congruence).
  assert (X : In s (inst_at (ig o) k)). { unfold inst_at. apply in_map_iff. exists (s, Some k). split; [reflexivity|]. apply filter_In. split; [exact I|]. cbn. apply Nat.eqb_refl. }
  rewrite R3 in X. unfold resp_of in X. rewrite (proj2 (nth_error_None H k)) in X by lia. exact X.
Qed.
Theorem unfinished_viol (e : HCCv1.Observation) w s k : HCCv1.WF e -> (forall s, ~ In (s, None) (ig (up (hx e)))) -> iw (up (hx e)) = Some w -> In (s, Some k) (ig (up (hx e))) -> length w <= k -> HCCv1.Viol e.
Proof.
  intros W N Ew I L. apply (HCCv1.viol_of_cons5 e W). intros (_ & Cu & _). pose proof (proj1 (hccixr_no_conn _ _ _ _ _ N) Cu) as Cv. clear Cu. exact (unfinished_conflict _ _ _ _ _ _ Ew I L Cv).
Qed.
(** A message in the list whose content is not known. *)
Theorem content_unknown (e : HCCv1.Observation) w sp v : iw (up (hx e)) = Some w -> In (sp, v) w -> qc v = None -> ~ HCCv1.Complete e.
Proof.
  intros Ew I N (((K4 & _) & _) & _). destruct K4 as (_ & _ & (A3 & _) & _). specialize (A3 (sp, v)). unfold hx in Ew. unfold RHop3.wof in A3. rewrite Ew in A3. specialize (A3 I). unfold qfull in A3. cbn in A3. intuition congruence.
Qed.
(** What a safe verdict asks for: a response with number [k] on the
    connection to the origin, and the writer of that connection has more than
    [k] messages in its list, each one with its content.  So where the
    response came before its request was written, no record that lists only
    what was written is safe. *)
Theorem safe_needs_message (e : HCCv1.Observation) s k : (forall s, ~ In (s, None) (ig (up (hx e)))) -> In (s, Some k) (ig (up (hx e))) -> HCCv1.Safe e ->
  exists w, iw (up (hx e)) = Some w /\ k < length w /\ forall x, In x w -> qc (snd x) <> None.
Proof.
  intros N I (W & K & C). pose proof K as (((K4 & _) & _) & _). destruct K4 as (_ & (w & Ew) & _). change (iw (up (hx e)) = Some w) in Ew. exists w. split; [exact Ew|]. split.
  - destruct (Nat.lt_ge_cases k (length w)) as [L|L]; [exact L|]. destruct (unfinished_viol e w s k W N Ew I L) as (_ & X). destruct (X C).
  - intros (sp & v) Ix Nx. exact (content_unknown e w sp v Ew Ix Nx K).
Qed.
