(** * DELTA-IV (B2): runs, and what they tell apart

    First the runs of [EarlyCases] (B2-08): the judgement of SD 2.1 on each is
    the one that they had, and it is said which of the two ways it goes
    wrong ([idle_sd], [first_sd]: no source; [node_sd]: another source).

    Then runs that show that a premise is needed, or that two things that
    look alike are not the same.  They are runs of the model.

    - [label_alone]: every label is right and SD 2.1 finds a desync, for the
      source had read nothing of the request;
    - [right_shifted]: the source finds two requests where the proxy put one.
      Its second response has the number that the proxy's next request has:
      [right] holds, and nothing was made for that request;
    - [lines_apart]: the attribution holds, and the lines have a desync;
    - [head_apart]: the lines have none, the source is of the weak form and
      the proxy puts nothing after a request with a body as it sees it; but
      the source has found the end of the head where the proxy has not, and
      the attribution fails.  So [ConnSafe.late_safe] needs more than SD 2.1
      asks of the lines;
    - [half_taken], [half_whole]: a response that is given up in its midst;
      what was used of it was right, and to take it for a whole one is a
      desync. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource EarlyCases.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The earlier runs *)
Lemma verdict_wrong c S ph sh : joint (pool c) S ph sh -> ~ right ph sh -> Conn_desync ph sh.
Proof. intros J N. apply (joint_desync _ _ (pool_orderly c) _ _ J). tauto. Qed.
Theorem idle_sd : exists ph, joint (pool true) (upto idle_t) ph idle_t /\ Conn_desync ph idle_t /\ sourceless ph idle_t /\ ~ misgiven ph idle_t.
Proof.
  assert (J : exists ph, joint (pool true) (upto idle_t) ph idle_t /\ claims ph = [0; 1]).
  { eexists. split; [eapply (play_run true idle_t [inl (Put (whole 0)); inr (Take (whole 0)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin); inr (Emit (Item None Fin)); inl (Put (whole 1)); inl (Come Fin); inl (Got 1 Fin); inr Shut]); [auto|vm_compute; reflexivity]|reflexivity]. }
  destruct J as (ph & J & C). exists ph. split; [exact J|]. pose proof (joint_sound _ _ (pool_orderly true) _ _ J) as So. pose proof (same_ok _ _ So (joint_same _ _ _ _ J) true) as F.
  assert (Sl : sourceless ph idle_t) by (apply (sourceless_is _ _ So F); exists 1, 1; rewrite C; split; reflexivity). split; [apply (desync_is _ _ So); auto|]. split; [exact Sl|].
  intros M. apply (misgiven_is _ _ So F) in M as (m & j & i & j' & Cm & Ni & Ci & Ne & _). rewrite C in Cm. destruct m as [|[|m]]; cbn in *; [injection Cm as <-; injection Ni as <-; cbn in Ci; congruence|injection Ni as <-; discriminate Ci|destruct m; discriminate Cm].
Qed.
Theorem first_sd : exists ph, joint (pool true) (node true true) ph first_t /\ claims ph = [0] /\ Conn_desync ph first_t /\ sourceless ph first_t.
Proof.
  destruct first_run as (ph & J & _ & C & N). exists ph. split; [exact J|]. split; [exact C|]. split; [exact (verdict_wrong _ _ _ _ J N)|]. exists 0, 0. split; [unfold used_for; now rewrite C|now left].
Qed.
Theorem node_sd : joint (pool false) (node true false) ph1 sh1 /\ Conn_desync ph1 sh1 /\ misgiven ph1 sh1 /\ ~ sourceless ph1 sh1.
Proof.
  destruct node_run as (J & _ & _ & N). split; [exact J|]. split; [exact (verdict_wrong _ _ _ _ J N)|]. pose proof (joint_sound _ _ (pool_orderly false) _ _ J) as So. pose proof (same_ok _ _ So (joint_same _ _ _ _ J) true) as F. split.
  - apply (misgiven_is _ _ So F). exists 1, 1, (Item (Some 0) Fin), 0. repeat split; try reflexivity; discriminate.
  - intros L. apply (sourceless_is _ _ So F) in L as (m & j & _ & M). destruct m as [|[|m]]; try discriminate M. destruct m; discriminate M.
Qed.
Theorem spare_sd : exists ph, joint (pool true) (node true false) ph sh1 /\ ~ unique sh1 /\ ~ Conn_desync ph sh1.
Proof.
  destruct spare_run as (ph & J & _ & U & R). exists ph. split; [exact J|]. split; [exact U|]. exact (proj2 (single_safe _ _ (pool_orderly true) (proj1 (node_weak true false (or_intror eq_refl))) _ _ J) R).
Qed.
Theorem on_sd : exists ph, joint (pool true) (upto on_t) ph on_t /\ ~ settled on_t /\ ~ Conn_desync ph on_t.
Proof.
  destruct on_run as (ph & J & _ & L & R). exists ph. split; [exact J|]. split; [exact L|]. apply (joint_safe _ _ (pool_orderly true) _ _ J). split; [exact R|]. intros m j _ M. destruct m as [|[|m]]; try discriminate M. destruct m; discriminate M.
Qed.
Theorem good_sd : exists ph, joint (pool false) (node false false) ph good_t /\ claims ph = [0; 0; 0; 1] /\ ~ Conn_desync ph good_t.
Proof.
  destruct good_run as (ph & J & _ & C & R). exists ph. split; [exact J|]. split; [exact C|]. exact (proj2 (single_safe _ _ (pool_orderly false) (proj1 (node_weak false false (or_introl eq_refl))) _ _ J) R).
Qed.

(** ** Runs in which the ends may differ *)
Definition gone_p (h : list pev) : bool := existsb (fun e => match e with Leave => true | _ => false end) h.
Definition gone_s (h : list sev) : bool := existsb (fun e => match e with Shut => true | _ => false end) h.
Definition does2 (c : bool) (s : list sev) (t : list ev) (e : ev) : bool := match e with
  | inl (Put p) => nextb (puts (px t)) p && (p_no p <=? fins (gots (px t))) && freeb c (px t) p && negb (gone_p (px t))
  | inl (Come k) => length (comes (px t)) <? length (emits (sc t))
  | inl (Got j k) => (j =? fins (gots (px t))) && existsb (fun p => p_no p =? j) (puts (px t)) && match nth_error (comes (px t)) (length (gots (px t))) with Some k' => if kind_dec k' k then true else false | None => false end
  | inl Leave => true
  | inr x => (if list_eq_dec sev_dec (sc t ++ [x]) (firstn (length (sc t ++ [x])) s) then true else false) &&
      match x with Take p => (length (takes (sc t)) <? length (puts (px t))) && nextb (takes (sc t)) p | Emit _ => negb (gone_s (sc t)) | Shut => true end end.
Fixpoint play2 (c : bool) (s : list sev) (t l : list ev) : bool := match l with [] => true | e :: l => does2 c s t e && play2 c s (t ++ [e]) l end.
Lemma gone_p_no h : gone_p h = false -> ~ In Leave h.
Proof. intros H I. assert (gone_p h = true) by (apply existsb_exists; now exists Leave). congruence. Qed.
Lemma gone_s_no h : gone_s h = false -> ~ In Shut h.
Proof. intros H I. assert (gone_s h = true) by (apply existsb_exists; now exists Shut). congruence. Qed.
Lemma play2_run c s l : forall t, crun (pool c) (upto s) t -> play2 c s t l = true -> crun (pool c) (upto s) (t ++ l).
Proof.
  induction l as [|e l IH]; intros t R H; [now rewrite app_nil_r|]. cbn [play2] in H. apply andb_true_iff in H as [B H]. change (e :: l) with ([e] ++ l). rewrite app_assoc. apply IH; [|exact H]. clear IH H.
  assert (Pp : pool c (px t)) by (destruct (proj1 (crun_said _ _ _ R)) as [->|X]; [constructor|exact X]). pose proof (crun_sound _ _ (pool_orderly c) _ R) as So. destruct e as [[p|k|j k|]|x]; cbn [does2] in B.
  - rewrite !andb_true_iff, Nat.leb_le, negb_true_iff in B. destruct B as [[[B1 B2] B3] B4]. apply CPut; [exact R| |now apply gone_p_no]. constructor; auto; [apply nextb_row; [apply (so_puts _ _ So)|exact B1]|now apply freeb_free].
  - apply Nat.ltb_lt in B. destruct (nth_in _ _ B) as [i N]. apply (CCome _ _ _ i); [exact R|now constructor|exact N].
  - rewrite !andb_true_iff, Nat.eqb_eq in B. destruct B as [[B1 B2] B3]. destruct (nth_error (comes (px t)) (length (gots (px t)))) as [k'|] eqn:N; [|discriminate B3]. destruct (kind_dec k' k) as [->|]; [|discriminate B3].
    apply existsb_exists in B2 as (p & I & E). apply Nat.eqb_eq in E. apply CGot; auto. rewrite <- E. constructor; auto. lia.
  - apply CLeave; [exact R|now constructor].
  - apply andb_true_iff in B as [B1 B2]. destruct (list_eq_dec sev_dec (sc t ++ [x]) (firstn (length (sc t ++ [x])) s)) as [U|]; [|discriminate B1]. destruct x as [p|i|].
    + apply andb_true_iff in B2 as [B2 B3]. apply Nat.ltb_lt in B2. destruct (nth_in _ _ B2) as [q N]. apply (CTake _ _ _ q); auto. apply nextb_row; [apply (so_takes _ _ So)|exact B3].
    + apply CEmit; [exact R|exact U|]. apply gone_s_no. now apply negb_true_iff.
    + now apply CShut.
Qed.
Lemma play2_all c s (S : source) l : (forall h, upto s h -> S h) -> play2 c s [] l = true -> crun (pool c) S l.
Proof. intros M H. exact (crun_less _ _ _ _ _ (fun _ H => H) M (play2_run c s l [] (C0 _ _) H)). Qed.
Ltac by_place := let m := fresh "m" in let L := fresh "L" in let X := fresh "X" in intros m L;
  repeat first [exfalso; cbn in L; lia|destruct m as [|m]; [cbn; split; intros X; intros; first [reflexivity|discriminate X|exfalso; cbn in *; lia|exfalso; cbn in *; intuition discriminate]|]].

Definition label_t : list ev := [inl (Put (whole 0)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin); inr (Take (whole 0))].
Theorem label_alone : exists S, crun (pool true) S label_t /\ right (px label_t) (sc label_t) /\ (forall l, line_ok (px label_t) (sc label_t) l) /\ Conn_desync (px label_t) (sc label_t).
Proof.
  exists (upto (sc label_t)). assert (R : crun (pool true) (upto (sc label_t)) label_t) by (apply (play2_all true (sc label_t)); [auto|vm_compute; reflexivity]). split; [exact R|]. split; [|split].
  - intros [|m] j C; [injection C as <-; eexists; split; reflexivity|destruct m; discriminate C].
  - intros []; by_place.
  - apply (desync_is _ _ (crun_sound _ _ (pool_orderly true) _ R)). right. right. left. exists 0, 0. split; [reflexivity|now left].
Qed.
(** The proxy: one request of two pieces, and then the next.  The source: the
    first piece is a request, and so is the second. *)
Definition shift_t : list ev := [inl (Put (Piece 0 Headed)); inl (Put (whole 0)); inr (Take (whole 0)); inr (Take (whole 1)); inr (Emit (Item (Some 0) Fin)); inr (Emit (Item (Some 1) Fin));
  inl (Come Fin); inl (Got 0 Fin); inl (Put (whole 1)); inl (Come Fin); inl (Got 1 Fin)].
Theorem right_shifted : exists S, gives begun S /\ gives once S /\ crun (pool false) S shift_t /\ right (px shift_t) (sc shift_t) /\ grounded (px shift_t) (sc shift_t) /\ sourceless (px shift_t) (sc shift_t) /\ line_desync (px shift_t) (sc shift_t) true.
Proof.
  exists (upto (sc shift_t)). assert (R : crun (pool false) (upto (sc shift_t)) shift_t) by (apply (play2_all false (sc shift_t)); [auto|vm_compute; reflexivity]).
  assert (Cut : forall h i, upto (sc shift_t) (h ++ [Emit i]) -> (h = [Take (whole 0); Take (whole 1)] /\ i = Item (Some 0) Fin) \/ (h = [Take (whole 0); Take (whole 1); Emit (Item (Some 0) Fin)] /\ i = Item (Some 1) Fin)).
  { intros h i U. unfold upto in U. rewrite length_app in U. destruct h as [|a [|b [|c [|d h]]]]; cbn in U; try discriminate U; [left|right|]; try (injection U; intros; subst; auto; fail). destruct (length h) in U; destruct h; discriminate U. }
  split; [|split; [|split; [exact R|split; [|split; [|split]]]]].
  - intros h i U _. destruct (Cut _ _ U) as [[-> ->]|[-> ->]]; [exists (whole 0)|exists (whole 1)]; cbn; auto.
  - intros h i U _ n C E. unfold ended in E. destruct (Cut _ _ U) as [[-> ->]|[-> ->]]; cbn in C, E; [destruct E|]. injection C as <-. destruct E as [E|[]]. discriminate E.
  - intros [|[|m]] j C; [injection C as <-; eexists; split; reflexivity|injection C as <-; eexists; split; reflexivity|destruct m; discriminate C].
  - intros [|[|m]] j C N; try discriminate N. destruct m; discriminate N.
  - exists 1, 1. split; [reflexivity|]. right. exists 1. split; [reflexivity|]. intros [Op _]. discriminate Op.
  - destruct (ok_or _ _ true (crun_sound _ _ (pool_orderly false) _ R)) as [K|K]; [|exact K]. destruct (K 0 ltac:(cbn; lia)) as [X _]. discriminate (X eq_refl ltac:(left; cbn; lia)).
Qed.
Definition apart_t : list ev := [inl (Put (Piece 0 Headed)); inl (Put (whole 0)); inr (Take (whole 0)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin)].
Theorem lines_apart : exists S, crun (pool true) S apart_t /\ attributed (px apart_t) (sc apart_t) /\ line_desync (px apart_t) (sc apart_t) true.
Proof.
  exists (upto (sc apart_t)). assert (R : crun (pool true) (upto (sc apart_t)) apart_t) by (apply (play2_all true (sc apart_t)); [auto|vm_compute; reflexivity]). split; [exact R|]. split.
  - intros [|m] j C; [injection C as <-|destruct m; discriminate C]. exists 0. split; [|reflexivity]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|cbn; lia].
  - destruct (ok_or _ _ true (crun_sound _ _ (pool_orderly true) _ R)) as [K|K]; [|exact K]. destruct (K 0 ltac:(cbn; lia)) as [X _]. discriminate (X eq_refl ltac:(left; cbn; lia)).
Qed.
(** The source is the Node.js of [EarlyCases.node_run], with the same history. *)
Definition head_t : list ev := [inl (Put (Piece 0 Early)); inr (Take (Piece 0 Headed)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 0 Fin);
  inl (Put (whole 0)); inl (Put (whole 1)); inr (Emit (Item (Some 0) Fin)); inl (Come Fin); inl (Got 1 Fin); inr Shut; inl Leave].
Theorem head_apart : weak (node true false) /\ bare (pool true) /\ crun (pool true) (node true false) head_t /\ (forall l, line_ok (px head_t) (sc head_t) l) /\ misgiven (px head_t) (sc head_t).
Proof.
  split; [apply node_weak; auto|]. split; [exact pool_bare|]. split; [apply (play2_all true sh1); [exact (upto_node _ _ _ _ sh1_node)|vm_compute; reflexivity]|]. split; [intros []; by_place|].
  exists 1, 1, 0. split; [reflexivity|]. split; [|discriminate]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|cbn; lia].
Qed.
(** The source gives up in the midst of its response; the proxy leaves in the midst of its request. *)
Definition half_t (k : kind) : list ev := [inl (Put (Piece 0 Headed)); inr (Take (Piece 0 Headed)); inr (Emit (Item (Some 0) Part)); inr Shut; inl (Come k); inl (Got 0 k); inl Leave].
Theorem half_taken : exists S, crun (pool true) S (half_t Part) /\ claims (px (half_t Part)) = [0] /\ fins (gots (px (half_t Part))) = 0 /\ ~ Conn_desync (px (half_t Part)) (sc (half_t Part)).
Proof.
  exists (upto (sc (half_t Part))). assert (R : crun (pool true) (upto (sc (half_t Part))) (half_t Part)) by (apply (play2_all true (sc (half_t Part))); [auto|vm_compute; reflexivity]). split; [exact R|]. split; [reflexivity|]. split; [reflexivity|].
  apply (safe_is _ _ (crun_sound _ _ (pool_orderly true) _ R)). split; [by_place|]. split; [by_place|]. intros [|m] j C; [injection C as <-|destruct m; discriminate C]. exists 0. split; [|reflexivity]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|cbn; lia].
Qed.
Theorem half_whole : exists S, crun (pool true) S (half_t Fin) /\ attributed (px (half_t Fin)) (sc (half_t Fin)) /\ line_desync (px (half_t Fin)) (sc (half_t Fin)) false.
Proof.
  exists (upto (sc (half_t Fin))). assert (R : crun (pool true) (upto (sc (half_t Fin))) (half_t Fin)) by (apply (play2_all true (sc (half_t Fin))); [auto|vm_compute; reflexivity]). split; [exact R|]. split.
  - intros [|m] j C; [injection C as <-|destruct m; discriminate C]. exists 0. split; [|reflexivity]. split; [reflexivity|]. split; [reflexivity|]. split; [exact I|cbn; lia].
  - destruct (ok_or _ _ false (crun_sound _ _ (pool_orderly true) _ R)) as [K|K]; [|exact K]. destruct (K 0 ltac:(cbn; lia)) as [X _]. discriminate (X eq_refl ltac:(right; cbn; auto)).
Qed.

(** ** What does not follow *)
Theorem right_not_sd : ~ (forall P S t, orderly P -> gives begun S -> crun P S t -> right (px t) (sc t) -> ~ Conn_desync (px t) (sc t)).
Proof.
  intros H. destruct right_shifted as (S & B & _ & R & Rt & _ & _ & D). apply (H _ _ _ (pool_orderly false) B R Rt). apply (desync_is _ _ (crun_sound _ _ (pool_orderly false) _ R)). now left.
Qed.
Theorem lines_not_enough : ~ (forall P S t, orderly P -> bare P -> weak S -> crun P S t -> (forall l, line_ok (px t) (sc t) l) -> ~ Conn_desync (px t) (sc t)).
Proof.
  intros H. destruct head_apart as (W & B & R & K & M). apply (H _ _ _ (pool_orderly true) B W R K). apply (desync_is _ _ (crun_sound _ _ (pool_orderly true) _ R)). tauto.
Qed.
