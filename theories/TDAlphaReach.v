(** * TD61-TD67 (file TDAlphaReach): reachable histories, recovery, blame

    TD-IV-C, docs/td-iv-c-v1.md.

    - TD61.  [Visits hr s p]: the reader, run on the input [s], is about to
      take a step after [p] bytes.  Defined by the reader's own steps on
      the input alone: no writer, no message boundary, no target.
      [visits_det]: the visited positions form one chain.
    - TD62, TD63.  [HReadsR]: the demand of [TDAlphaDef.HReads], asked only
      where the reader gets to on a stream of the language.
      [reach_exact]: for Valid, Tight readers and [Lang M], it holds iff
      every writer of [M] is safe with the reader.  [hreads_reach],
      [reach_strict]: strictly weaker than [HReads];
      [reach_stateless]: the same as [TDContract.Reads] without state.
    - TD64.  [ReachOn S]: the same demand on the streams of a set [S] of
      message sequences.  [reach_on_exact]: for any [S] of well-formed
      sequences it is exactly safety on [S].  Language level
      ([reach_lang]), environment level ([reach_env_reuse]), writer level
      ([reach_writer]: the system's safety), execution level
      ([reach_exec]: the safety of one execution).
    - TD65.  [count_explain]: how many reads the record has, by outcome.
      [finished_record]: [Finished] is recovered from the record and the
      number of messages; [Parted] from the record ([parted_record]);
      the position of [Refused] and [Closed] from the record, their kind not
      ([TDAlphaMulti.same_record]).
    - TD66.  [blame_reader_reach], [blame_writer_reach]: a parting with one
      side's contract established refutes the other side's, for stateful
      readers and at every level.  [no_blame_without_writer].
    - TD67.  [t1_same], [table_same]: T1's observation and TD-beta's table
      do not tell a refusal from a close either; [explain_not_origin]: the
      outcome does not give the origin.
    - TD-F33.  [Served], [ReadsThrough]; [rfc_through]; [refuser_not_through].

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Prefix.
From FvHttp Require Import MTSufficiency JDDomain JCLocal JCComp TDContext TDJoint TDLayer TDContract TDAlpha TDAlphaDef TDBeta TDAlphaMulti.
Import ListNotations.

(** ** TD61: where the reader gets to *)
Inductive Visits (hr : hdesc) (s : bytes) : nat -> Prop :=
| V0 : Visits hr s 0
| VS p m c : Visits hr s p -> hr (firstn p s) (skipn p s) = Some (m, c, false) -> Visits hr s (p + c).

Lemma split_at (pre rest : bytes) : firstn (length pre) (pre ++ rest) = pre /\ skipn (length pre) (pre ++ rest) = rest.
Proof. induction pre as [|a pre IH]; [split; reflexivity|]. cbn. destruct IH as (A & B). rewrite A, B. split; reflexivity. Qed.

Lemma fix_at hr (pre rest : bytes) : fix_input hr (pre ++ rest) rest = hr pre rest.
Proof. unfold fix_input. rewrite length_app, Nat.add_sub. rewrite (proj1 (split_at pre rest)). reflexivity. Qed.

Theorem visits_det hr s : (forall h, Valid (hr h)) -> forall q, Visits hr s q -> forall p, Visits hr s p -> p < q ->
  exists m c, hr (firstn p s) (skipn p s) = Some (m, c, false) /\ Visits hr s (p + c) /\ p + c <= q.
Proof.
  intros V q. induction q as [q IHq] using lt_wf_ind. intros Hq p Hp L. inversion Hq as [|q' m' c' Hq' E']; subst; [lia|].
  destruct (V _ _ _ _ _ E') as (P' & P2 & _).
  destruct (lt_eq_lt_dec p q') as [[Lt|<-]|Gt].
  - destruct (IHq q' ltac:(lia) Hq' p Hp Lt) as (m & c & E & Vp & Le). exists m, c. split; [exact E|]. split; [exact Vp|lia].
  - exists m', c'. split; [exact E'|]. split; [exact Hq|lia].
  - exfalso. inversion Hp as [|p'' m'' c'' Hp'' E'']; subst; [lia|]. destruct (V _ _ _ _ _ E'') as (P'' & P3 & _).
    destruct (lt_eq_lt_dec p'' q') as [[Lt2|<-]|Gt2].
    + destruct (IHq q' ltac:(lia) Hq' p'' Hp'' Lt2) as (m & c & E & _ & Le). rewrite E in E''. injection E'' as <- <-. lia.
    + rewrite E' in E''. injection E'' as <- <-. lia.
    + destruct (IHq (p'' + c'') L Hp q' Hq' Gt) as (m & c & E & _ & Le). rewrite E in E'. injection E' as <- <-. lia.
Qed.

(** ** TD62, TD63: the demand where the reader gets to *)
Definition HReadsR (M : bytes -> Prop) (hr : hdesc) : Prop := forall hs x ts, Forall M hs -> M x -> Forall M ts ->
  Visits hr (concat hs ++ concat (x :: ts)) (length (concat hs)) ->
  match hr (concat hs) (concat (x :: ts)) with Some (m, _, _) => m = length x | None => True end.

Lemma walk_reach hr x ts s : (forall h, Valid (hr h) /\ Tight (hr h)) -> forall hs pre,
  s = pre ++ concat hs ++ concat (x :: ts) -> Forall (fun y => y <> []) hs -> Visits hr s (length pre) -> Visits hr s (length pre + length (concat hs)) ->
  walk (fix_input hr s) (hs ++ x :: ts) = false ->
  match hr (pre ++ concat hs) (concat (x :: ts)) with Some (m, _, _) => m = length x | None => True end.
Proof.
  intros S hs. induction hs as [|y hs IH]; intros pre Es Hs Vp Vq Wk.
  - change (pre ++ concat [] ++ concat (x :: ts)) with (pre ++ concat (x :: ts)) in Es. change (pre ++ concat []) with (pre ++ []).
    rewrite app_nil_r. cbn [app] in Wk. cbn [walk] in Wk. subst s. rewrite fix_at in Wk.
    destruct (hr pre (concat (x :: ts))) as [((m, c), k)|]; [|exact I]. apply orb_false_iff in Wk as (Wk & _).
    apply negb_false_iff, Nat.eqb_eq in Wk. exact Wk.
  - inversion Hs as [|? ? My Mh]; subst. assert (Ly : 0 < length y) by (destruct y; [contradiction|cbn; lia]).
    assert (Ey : concat (y :: hs) = y ++ concat hs) by reflexivity.
    destruct (visits_det hr _ (fun h => proj1 (S h)) _ Vq _ Vp ltac:(rewrite Ey, length_app; lia)) as (m & c & E & Vc & _).
    destruct (split_at pre (concat (y :: hs) ++ concat (x :: ts))) as (A & B). rewrite A, B in E.
    change ((y :: hs) ++ x :: ts) with (y :: (hs ++ x :: ts)) in Wk. cbn [walk] in Wk.
    replace (concat (y :: hs ++ x :: ts)) with (concat (y :: hs) ++ concat (x :: ts)) in Wk
      by (rewrite <- concat_app; reflexivity).
    rewrite fix_at, E in Wk. apply orb_false_iff in Wk as (Wm & Wk). apply negb_false_iff, Nat.eqb_eq in Wm. subst m.
    cbn [negb andb] in Wk. destruct (fix_scope hr (pre ++ concat (y :: hs) ++ concat (x :: ts)) S) as (_ & T).
    pose proof (proj2 (S pre) _ _ _ _ E eq_refl) as Ec. subst c.
    replace (pre ++ concat (y :: hs)) with ((pre ++ y) ++ concat hs) by (rewrite Ey, app_assoc; reflexivity).
    apply (IH (pre ++ y)); [rewrite Ey, <- !app_assoc; reflexivity|exact Mh| | |].
    + rewrite length_app. exact Vc.
    + rewrite length_app, <- Nat.add_assoc. rewrite Ey, length_app in Vq. exact Vq.
    + rewrite Ey, <- !app_assoc. rewrite Ey, <- app_assoc in Wk. exact Wk.
Qed.

(** ** TD64: the same demand on any set of message sequences *)
Definition ReachOn (P : list bytes -> Prop) (hr : hdesc) : Prop := forall hs x ts, P (hs ++ x :: ts) ->
  Visits hr (concat hs ++ concat (x :: ts)) (length (concat hs)) ->
  match hr (concat hs) (concat (x :: ts)) with Some (m, _, _) => m = length x | None => True end.

Lemma reach_on_walk hr : (forall h, Tight (hr h)) -> forall w hs, ReachOn (eq (hs ++ w)) hr ->
  Visits hr (concat hs ++ concat w) (length (concat hs)) -> walk (fix_input hr (concat hs ++ concat w)) w = false.
Proof.
  intros T w. induction w as [|x t IH]; intros hs H Vis; [reflexivity|].
  cbn [walk]. rewrite fix_at. pose proof (H hs x t eq_refl Vis) as K.
  destruct (hr (concat hs) (concat (x :: t))) as [((m, c), k)|] eqn:E; [|reflexivity]. subst m. rewrite Nat.eqb_refl. cbn [negb orb].
  destruct k; [reflexivity|]. cbn [negb andb]. pose proof (T _ _ _ _ _ E eq_refl) as ->.
  assert (Eq : concat (hs ++ [x]) ++ concat t = concat hs ++ concat (x :: t)) by (rewrite concat_app; cbn; rewrite app_nil_r, <- app_assoc; reflexivity).
  specialize (IH (hs ++ [x])). rewrite Eq in IH. apply IH.
  - rewrite <- app_assoc. exact H.
  - rewrite concat_app, length_app. cbn [concat]. rewrite app_nil_r.
    destruct (split_at (concat hs) (concat (x :: t))) as (A & B).
    apply (VS hr _ _ (length x) (length x) Vis). rewrite A, B. exact E.
Qed.

Theorem reach_at_exact w hr : WOk w -> (forall h, Valid (hr h) /\ Tight (hr h)) ->
  (ReachOn (eq w) hr <-> ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr)).
Proof.
  intros O S. destruct (fix_scope hr (concat w) S) as (V & T). unfold hsys. rewrite <- (walk_safe w _ O V T). split.
  - intros H. exact (reach_on_walk hr (fun h => proj2 (S h)) w [] H (V0 hr _)).
  - intros Wk hs x ts E Vis. subst w. assert (C : concat (hs ++ x :: ts) = concat hs ++ concat (x :: ts)) by apply concat_app.
    rewrite C in Wk. apply Forall_app in O as (Oh & _).
    exact (walk_reach hr x ts _ S hs [] eq_refl Oh (V0 hr _) Vis Wk).
Qed.

Theorem reach_on_exact P hr : (forall w, P w -> WOk w) -> (forall h, Valid (hr h) /\ Tight (hr h)) ->
  (ReachOn P hr <-> forall w, P w -> ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr)).
Proof.
  intros O S. split.
  - intros H w Pw. apply (reach_at_exact w hr (O w Pw) S). intros hs x ts E Vis. subst w. exact (H hs x ts Pw Vis).
  - intros H hs x ts Pw Vis. exact (proj2 (reach_at_exact _ hr (O _ Pw) S) (H _ Pw) hs x ts eq_refl Vis).
Qed.

Lemma reach_lang_iff M hr : HReadsR M hr <-> ReachOn (Writes M) hr.
Proof.
  split.
  - intros H hs x ts Wt Vis. apply Forall_app in Wt as (Hs & Wx). inversion Wx; subst. exact (H hs x ts Hs H2 H3 Vis).
  - intros H hs x ts Hs Mx Mt Vis. apply H; [apply Forall_app; split; [exact Hs|constructor; assumption]|exact Vis].
Qed.

Theorem reach_sound M w hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) -> Writes M w -> HReadsR M hr ->
  ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr).
Proof.
  intros L S W H. apply reach_lang_iff in H. exact (proj1 (reach_on_exact (Writes M) hr (fun w => writes_ok M w L) S) H w W).
Qed.

Theorem reach_needed M hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) ->
  (forall w, Writes M w -> ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr)) -> HReadsR M hr.
Proof. intros L S H. apply reach_lang_iff. exact (proj2 (reach_on_exact (Writes M) hr (fun w => writes_ok M w L) S) H). Qed.

Corollary reach_exact M hr : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) ->
  (HReadsR M hr <-> forall w, Writes M w -> ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr)).
Proof. intros L S. split; [intros H w W; exact (reach_sound M w hr L S W H)|exact (reach_needed M hr L S)]. Qed.

Theorem hreads_reach M hr : HReads M hr -> HReadsR M hr.
Proof. intros H hs x ts Hs Mx Mt _. exact (H hs x ts Hs Mx Mt). Qed.

Lemma counted_lang : Lang Counted.
Proof. intros x (n & y & -> & _). discriminate. Qed.

Theorem reach_strict : HReadsR Counted once /\ ~ HReads Counted once.
Proof.
  destruct hreads_not_needed as (S & Sf & N). split; [|exact N]. exact (reach_needed Counted once counted_lang S Sf).
Qed.

Theorem reach_stateless M r : Lang M -> Valid r -> Tight r -> (HReadsR M (stateless r) <-> Reads M r).
Proof.
  intros L V T. rewrite (reach_exact M _ L (fun _ => conj V T)), (contract_exact M r L V T). reflexivity.
Qed.


(** ** TD64: four levels of reachability *)
Theorem reach_mono P P' hr : (forall w, P w -> P' w) -> ReachOn P' hr -> ReachOn P hr.
Proof. intros I H hs x ts Pw Vis. exact (H hs x ts (I _ Pw) Vis). Qed.

(** Language level: one proof per reader, for every writer of the language. *)
Theorem reach_lang M hr : HReadsR M hr <-> ReachOn (Writes M) hr.
Proof. exact (reach_lang_iff M hr). Qed.

(** Environment level: the proof of the language level is reused in every
    environment inside the language. *)
Theorem reach_env_reuse M (E : list bytes -> Prop) hr : (forall w, E w -> Writes M w) -> HReadsR M hr -> ReachOn E hr.
Proof. intros I H. apply reach_lang in H. exact (reach_mono E (Writes M) hr I H). Qed.

(** An environment can accept a reader the language does not. *)
Theorem reach_env_strict : ReachOn (Writes GenMsg) (stateless picky) /\ ~ HReadsR RfcMsg (stateless picky).
Proof.
  destruct lang_tradeoff as (_ & _ & (_ & C) & D). destruct picky_scope as (V & T). split.
  - apply reach_lang, hreads_reach, (C _ eq_refl).
  - rewrite (reach_stateless RfcMsg picky rfc_lang' V T). intros H. apply D. split.
    + intros w <-. repeat constructor. exact (gen_rfc _ gen_chunked).
    + intros hr <-. apply hreads_stateless, H.
Qed.

(** Writer level: the demand on the outputs of the given writers is the
    safety of the system; it is a property of the pair, not of the reader. *)
Theorem reach_writer W R : (forall w, W w -> WOk w) -> InScope R -> ((forall hr, R hr -> ReachOn W hr) <-> SysSafe W R).
Proof.
  intros O S. split.
  - intros H e (w & hr & Ww & Rh & ->). exact (proj1 (reach_on_exact W hr O (S hr Rh)) (H hr Rh) w Ww).
  - intros H hr Rh. apply (reach_on_exact W hr O (S hr Rh)). intros w Ww. apply H. exists w, hr. auto.
Qed.

(** Execution level: the demand on one execution is the safety of that execution. *)
Theorem reach_exec w hr : WOk w -> (forall h, Valid (hr h) /\ Tight (hr h)) ->
  (ReachOn (eq w) hr <-> ~ QCross (hsys w hr) /\ ~ QEnd (hsys w hr)).
Proof. exact (reach_at_exact w hr). Qed.

(** ** TD65: what the record tells of the outcome *)
Lemma count_explain r : Valid r -> Tight r -> forall w f p i, WOk w -> length (concat w) <= f ->
  match explain i r w with
  | Finished => length (go f r p (concat w)) = length w
  | Refused j | Closed j => i + length (go f r p (concat w)) = j /\ j < i + length w
  | Parted _ _ _ => True
  end.
Proof.
  intros V T w. induction w as [|x t IH]; intros f p i O L.
  - cbn [explain concat]. destruct f as [|f]; [reflexivity|]. cbn [go]. destruct (r []) as [((m, c), k)|] eqn:E; [|reflexivity].
    destruct (V _ _ _ _ E) as (A & B & C). cbn in C. lia.
  - inversion O as [|? ? Ox Ot]; subst. assert (Lx : 0 < length x) by (destruct x; [contradiction|cbn; lia]).
    assert (Lc : concat (x :: t) = x ++ concat t) by reflexivity.
    destruct f as [|f]; [rewrite Lc, length_app in L; lia|]. cbn [explain go].
    destruct (r (concat (x :: t))) as [((m, c), k)|] eqn:E; [|cbn; lia].
    destruct (m =? length x) eqn:Q; [apply Nat.eqb_eq in Q; subst m|exact I].
    destruct k.
    + destruct t; cbn; [reflexivity|]. split; [lia|cbn; lia].
    + pose proof (T _ _ _ _ E eq_refl) as ->. rewrite Lc, skipn_app, Nat.sub_diag, skipn_all. cbn [app skipn].
      rewrite Lc, length_app in L. specialize (IH f (p + length x) (S i) Ot ltac:(lia)).
      destruct (explain (S i) r t); cbn [length]; [lia|lia|lia|exact I].
Qed.

Theorem finished_record w r : WOk w -> Valid r -> Tight r ->
  (explain 0 r w = Finished <-> ~ QEnd (sys w r) /\ length (rd (sys w r)) = length w).
Proof.
  intros O V T. pose proof (count_explain r V T w (length (concat w)) 0 0 O (le_n _)) as K.
  change (rd (sys w r)) with (go (length (concat w)) r 0 (concat w)). split.
  - intros E. rewrite E in K. split; [|exact K]. intros Q. apply (parted_record w r O V T) in Q as (j & n & m & P). congruence.
  - intros (N & L). destruct (explain 0 r w) as [|j|j|j n m] eqn:E; [reflexivity|lia|lia|].
    exfalso. apply N, (parted_record w r O V T). eauto.
Qed.

(** The position of a refusal or a close is in the record; their kind is not
    ([TDAlphaMulti.same_record]). *)
Theorem stop_position w r j : WOk w -> Valid r -> Tight r ->
  (explain 0 r w = Refused j \/ explain 0 r w = Closed j) -> length (rd (sys w r)) = j /\ j < length w.
Proof.
  intros O V T H. pose proof (count_explain r V T w (length (concat w)) 0 0 O (le_n _)) as K.
  change (rd (sys w r)) with (go (length (concat w)) r 0 (concat w)). destruct H as [E|E]; rewrite E in K; exact K.
Qed.

(** ** TD66: blame, for readers with state *)
Theorem blame_reader_reach M W R w hr j n m : Lang M -> InScope R -> WritesAll M W -> W w -> R hr ->
  explain 0 (fix_input hr (concat w)) w = Parted j n m -> ~ HReadsR M hr /\ ~ HReads M hr /\ ~ ReadsAll M R.
Proof.
  intros L S Hw Ww Rh E. assert (N : ~ HReadsR M hr).
  { intros H. destruct (fix_scope hr (concat w) (S hr Rh)) as (V & T).
    apply (proj2 (reach_sound M w hr L (S hr Rh) (Hw w Ww) H)), (parted_record w _ (writes_ok M w L (Hw w Ww)) V T). eauto. }
  split; [exact N|]. split; [intros H; exact (N (hreads_reach M hr H))|]. intros H. exact (N (hreads_reach M hr (H hr Rh))).
Qed.

Theorem blame_writer_reach M w hr j n m : Lang M -> (forall h, Valid (hr h) /\ Tight (hr h)) -> WOk w -> HReadsR M hr ->
  explain 0 (fix_input hr (concat w)) w = Parted j n m -> ~ Writes M w.
Proof.
  intros L S O H E Wm. destruct (fix_scope hr (concat w) S) as (V & T).
  apply (proj2 (reach_sound M w hr L S Wm H)), (parted_record w _ O V T). eauto.
Qed.

(** Without the writer's contract, a parting does not blame the reader. *)
Theorem no_blame_without_writer : Reads Counted lenb /\ ~ Writes Counted [[one; ax; dx]] /\ explain 0 lenb [[one; ax; dx]] = Parted 0 3 2.
Proof. split; [exact (proj2 counted_reads)|]. split; [exact (proj1 open_safe)|]. reflexivity. Qed.

(** ** TD67: what the other observations tell *)
Theorem t1_same : t1_obs (sys w22 closer) = t1_obs (sys w22 stopper) /\ table (sys w22 closer) = table (sys w22 stopper) /\
  explain 0 closer w22 <> explain 0 stopper w22.
Proof. destruct same_record as (_ & _ & _ & _ & E & A & B). rewrite E, A, B. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

Theorem explain_not_origin : let w := [[one; ax]] in
  explain 0 (interp (Cut 1)) w = explain 0 (interp (Fixed 1)) w /\ origin (sys w (interp (Cut 1))) <> origin (sys w (interp (Fixed 1))).
Proof. cbn zeta. split; [reflexivity|]. vm_compute. discriminate. Qed.

(** ** TD-F33: reading through a language *)
Definition Served (o : dstop) : Prop := match o with Finished | Closed _ => True | _ => False end.

(** Every reader of [R], on every output of [W] in the normal language [N],
    neither refuses nor parts. *)
Definition ReadsThrough (N : bytes -> Prop) W R : Prop :=
  forall w hr, W w -> R hr -> Writes N w -> Served (explain 0 (fix_input hr (concat w)) w).

Lemma rfc_serves ws : Forall RfcMsg ws -> forall i, Served (explain i (rfc_read lenient_req) ws).
Proof.
  induction ws as [|x t IH]; intros F i; [exact I|]. inversion F as [|? ? Mx Mt]; subst.
  destruct (hub_rfc x t Mx Mt) as (c & k & E). cbn [explain]. rewrite E, Nat.eqb_refl.
  destruct k; [destruct t; exact I|]. exact (IH Mt (S i)).
Qed.

Theorem rfc_through W : ReadsThrough RfcMsg W (eq (stateless (rfc_read lenient_req))).
Proof. intros w hr _ <- Wn. exact (rfc_serves w Wn 0). Qed.

Theorem refuser_not_through : ~ ReadsThrough RfcMsg (eq [msg_chunked]) (eq refuser).
Proof.
  intros H. destruct rfc_inhabited as (Mc & _). exact (H [msg_chunked] refuser eq_refl eq_refl (Forall_cons _ Mc (Forall_nil _))).
Qed.
