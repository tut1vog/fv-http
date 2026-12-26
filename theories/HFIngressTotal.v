(** RFC 9112 §§2, 6, 8. Constructive progress for the new decision
    relation. Use the old reader only to establish header validity.
    Its suffix is never used to decide where a CONNECT message ends. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound
  Complete Early Wait Dead Main Prefix Response HFContext HFOctets HFWaits
  HFServerRead HFH1Detail HFIngressDecision.
Import ListNotations.

Lemma forget_content p x q rest c :
  FramedRequest p x q rest c -> exists a b, Req p x a b c.
Proof.
  intros F. destruct F as [x m t v n fs data b tr r f c H V T O K B P].
  destruct (bytes_eqb m s_CONNECT) eqn:M.
  - eexists. eexists. eapply R_intro; [exact H|exact V|exact T|exact O|exact K| |exact P].
    unfold ReqBody. rewrite M. repeat split; try reflexivity. eapply Body_framing; eauto.
  - eexists. eexists. eapply R_intro; [exact H|exact V|exact T|exact O|exact K| |exact P].
    unfold ReqBody. rewrite M. exact B.
Qed.

Definition blocked x :=
  forall y q r c, ~FramedRequest lenient_req (x++y) q r c.

Lemma reject_blocked lim lv e x : blocked x ->
  decision lim lv e x (SRefuse (Some 400)).
Proof.
  intros N. apply Reject. split.
  - left. split; [auto|]. split; [|auto]. intros (y&q&r&c&R).
    apply (N y q r c). eapply request_mono; [apply profile_le_strict|exact R].
  - split; [unfold limit; intuition discriminate|].
    split; [auto|]. split; [discriminate|]. intros _ rest ->. left.
    intros (y&q&r&c&R). apply (N y q r c).
    apply (request_mono _ _ _ _ _ _ (profile_le_strict lenient_req)) in R.
    remember (rest ++ y) as z eqn:Z.
    destruct R as [z m t v n fs d b tr r f c H V T O K B P].
    refine (ReadRequest _ _ _ _ _ _ _ _ _ _ _ _ _ _ V T O K B P).
    apply (H_skip_empty lenient_req _ z); [reflexivity| |exact H].
    rewrite Z. reflexivity.
Qed.

Lemma waiting lim lv e x : may_wait x -> exists v, decision lim lv e x v.
Proof.
  intros M. destruct e; [eexists; apply Wait; auto| |];
  destruct (blank x) eqn:B; try (eexists; apply Idle; [discriminate|exact B]);
  (exists (SRefuse (Some 400)); apply Incomplete;
  [discriminate|exact (proj1 M)|apply blank_begun; exact B|auto|auto]).
Qed.

Lemma need_more x : spec lenient_req x = ONeedMore -> may_wait x.
Proof.
  intros E. pose proof (spec_sound lenient_req x eq_refl) as S. rewrite E in S.
  destruct S as [I [V [D [C A]]]].
  assert (F : forall m t n fs data, Head lenient_req x (m,t,(1,n)) fs data ->
    bytes_eqb m s_CONNECT = false).
  { intros m t n fs data H. destruct (bytes_eqb m s_CONNECT) eqn:M; auto.
    destruct (V (Head_ended _ _ _ _ _ H)) as (k&u&j&gs&d&f&G&T&O&K&B).
    destruct (head_one _ _ _ _ _ _ _ _ H G) as [L _]. injection L as <- <- <-.
    assert (R : Req lenient_req x (mkRequest m t (1,n) gs [] []) d true).
    { eapply R_intro; [exact G|reflexivity|exact T|exact O|exact K| |discriminate].
      unfold ReqBody. rewrite M. repeat split; exact B. }
    destruct (spec_complete _ _ _ _ _ R) as (?&?&P&_). congruence. }
  split.
  - intros (q&r&c&R). destruct (forget_content _ _ _ _ _ R) as (a&b&H).
    apply I. eauto.
  - split; [exact V|]. split; [exact D|]. split.
    + intros (m&t&n&fs&data&H&N&B). apply C. exists m,t,n,fs,data. repeat split; auto. eapply F; eauto.
    + split; [exact A|]. intros (m&t&n&fs&data&H&N&B).
      apply (req_wait_not_over _ _ E). exists m,t,n,fs,data. repeat split; auto. eapply F; eauto.
Qed.

(** The same prefix test as Early.exec_wait_not_early also applies to
    a header for which the old parser has already returned success. *)
Lemma accepted_prefix x q r c :
  Req lenient_req x q r c -> ~ HeadEarlyBad x.
Proof.
  intros R (m&t&v&n&d&S&Bad).
  destruct (exec_fuel_complete _ _ _ _ _ R (Datatypes.S (length x)) ltac:(lia)) as (a&b&H&_).
  unfold exec_fuel in H. destruct (early lenient_req _ _) eqn:E; [discriminate|].
  apply (ReqStart_mono strict lenient_req (profile_le_strict _)) in S.
  destruct (head_pre_complete _ _ _ _ S (Datatypes.S (length x)) ltac:(lia)) as (f&P&L).
  unfold early in E. rewrite P in E.
  destruct (negb (v =? 1)) eqn:V; [discriminate|]. apply negb_false_iff,Nat.eqb_eq in V.
  destruct Bad as [B|[B|(fs&F&B)]]; [contradiction|rewrite B in E; discriminate|].
  apply (FieldsSoFar_mono strict lenient_req (profile_le_strict _)) in F.
  destruct (fields_pre_complete _ _ _ _ _ F f true L) as [z Z]. rewrite Z in E.
  destruct B as [B|B].
  - rewrite (host_bad_app _ _ B), orb_true_r in E. discriminate.
  - rewrite conn_noctl_app,B in E. cbn in E. rewrite orb_true_r in E. discriminate.
Qed.

Lemma body_progress n fs d :
  body_exec lenient_req (S (length d)) n fs d <> OutOfFuel.
Proof.
  intros H. unfold body_exec in H. cbv zeta in H.
  destruct (field_values s_transfer_encoding fs);
    [destruct (field_values s_content_length fs)|];
    repeat match goal with H : (if ?b then _ else _) = OutOfFuel |- _ =>
      destruct b; try discriminate end; try discriminate.
  apply res_map_oof in H. pose proof (chunk_loop_fuel _ _ _ H). lia.
Qed.

Lemma same_data x rl fs d y q r c :
  Head lenient_req x rl fs d ->
  FramedRequest lenient_req (x++y) q r c ->
  exists n b tr f, snd rl = (1,n) /\
    body_exec lenient_req (S (length (d++y))) n fs (d++y) = Ok (b,tr,f) r.
Proof.
  intros H R. destruct (head_cut _ _ _ _ _ H) as (u&->&_&G).
  rewrite <- app_assoc in R.
  inversion R as [z m t v n gs data b tr rest f close A V T O K B P]; subst.
  destruct (head_one _ _ _ _ _ _ _ _ A (G (d++y))) as [E [F U]].
  subst data. subst rl.
  destruct (body_exec_complete _ _ _ _ _ _ _ _ _ B F (S (length (d++y))) ltac:(lia))
    as (tr2&D&_). exists n,b,tr2,f. split; [reflexivity|exact D].
Qed.

Lemma body_failed x rl fs d st :
  Head lenient_req x rl fs d ->
  body_exec lenient_req (S (length d)) (snd (snd rl)) fs d = Err st ->
  blocked x.
Proof.
  intros H E y q r c R.
  destruct (same_data _ _ _ _ _ _ _ _ H R) as (n&b&tr&f&V&B).
  pose proof (body_exec_prefix lenient_req (S (length d)) (S (length (d++y)))
    (snd (snd rl)) fs d y ltac:(rewrite length_app; lia) ltac:(rewrite E; exact I)) as P.
  rewrite E in P. rewrite V in P. cbn [snd extend] in P. congruence.
Qed.

Lemma body_wait x m t n fs d :
  Head lenient_req x (m,t,(1,n)) fs d ->
  HeadValid x -> ~HeadEarlyBad x ->
  body_exec lenient_req (S (length d)) n fs d = More -> may_wait x.
Proof.
  intros H V A E.
  assert (N : ~ chunk_status ChunksOver x).
  { intros (k&u&j&gs&data&G&T&C).
    destruct (head_lenient_same _ _ _ _ _ _ _ _ H G) as [_ [<- W]].
    unfold body_exec in E. cbv zeta in E.
    destruct (field_values s_transfer_encoding fs) eqn:F.
    - apply T. now apply W.
    - repeat match goal with H : (if ?b then _ else _) = More |- _ =>
        destruct b; try discriminate end.
      apply res_map_more in E. exact (chunks_over_not_more _ _ C _ E). }
  split.
  - intros (q&r&c&R). apply (request_mono _ _ _ _ _ _ (profile_le_strict lenient_req)) in R.
    rewrite <- (app_nil_r x) in R.
    destruct (same_data _ _ _ _ _ _ _ _ H R) as (j&b&tr&f&L&B).
    rewrite app_nil_r in B. cbn [snd] in L. congruence.
  - split; [auto|]. split.
    + intros D. exact (head_dead_not_ended _ D (Head_ended _ _ _ _ _ H)).
    + split; [|auto]. intros (k&u&j&gs&data&G&T&C).
      apply N. exists k,u,j,gs,data. split; [exact G|]. split; [exact T|now constructor].
Qed.

Theorem progress lim lv e x : exists v, decision lim lv e x v.
Proof.
  destruct (spec lenient_req x) as [q r c|st|] eqn:E.
  - pose proof (spec_accept _ _ _ _ _ E) as R.
    pose proof (accepted_prefix _ _ _ _ R) as A.
    destruct R as [x m t v n fs d b tr r f c H V T O K B P]. subst v.
    destruct (body_exec lenient_req (S (length d)) n fs d)
      as [[[data trailers] forced] rest|s| |] eqn:D.
    + exists (SRead (mkRequest m t (1,n) fs data trailers) rest true). apply Read. eapply ReadRequest;
        [exact H|reflexivity|exact T|exact O|exact K| |discriminate].
      eapply body_exec_sound; exact D.
    + eexists. apply reject_blocked. eapply body_failed; [exact H|exact D].
    + apply waiting. eapply body_wait; [exact H| |exact A|exact D].
      exists m,t,n,fs,d,f. repeat split; try assumption.
      unfold ReqBody in B. destruct (bytes_eqb m s_CONNECT); [tauto|eapply Body_framing; eauto].
    + contradiction (body_progress _ _ _ D).
  - eexists. apply reject_blocked. intros y q r c R.
    destruct (forget_content _ _ _ _ _ R) as (a&b&H).
    destruct (spec_complete _ _ _ _ _ H) as (z&k&F&_).
    rewrite (spec_prefix_reject _ _ y _ E) in F. discriminate.
  - apply waiting. now apply need_more.
Qed.
