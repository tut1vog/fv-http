(** * DELTA-IV (B1): what a source must promise, for an orderly proxy to be right

    The conditions are on the two sides apart.  None speaks of [right], or of
    the other side.

    - [right_once]: the source answers only what it has begun to read, and
      gives nothing for a request after its final response.  Then each
      orderly proxy is right, with early responses, with bodies half sent.
    - [right_late]: the source may give more for an answered request, until
      its body is read.  Then the proxy is right if no request follows, on
      the same connection, one that had a body ([bare_on], [bare_runs]).
    - [right_bare]: the same, with the rule of the proxy alone ([bare]).
    - [one_final]: under the first, a request has at most one final response.

    These are sufficient conditions.  EarlyExact says what is lost without
    them, and for which proxies.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section SAFE.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.

(** ** Claims *)
Lemma claim_order ph : ph = [] \/ P ph -> forall m j, nth_error (claims ph) m = Some j -> j = fins (firstn m (gots ph)) /\ exists p, In p (puts ph) /\ p_no p = j.
Proof.
  induction ph as [|e ph IH] using rev_ind; intros H m j E; [destruct m; discriminate E|].
  assert (H' : P (ph ++ [e])) by (destruct H as [H|H]; [destruct ph; discriminate H|exact H]). pose proof (or_cut _ O _ _ H') as C. specialize (IH C m j).
  assert (L : length (claims ph) = length (gots ph)) by (clear; induction ph as [|[]]; cbn; auto).
  rewrite claims_app in E. rewrite gots_app, puts_app. destruct e as [q|k|j' k|]; cbn [claims gots puts flat_map app] in *; rewrite ?app_nil_r in *;
    try (destruct (IH E) as (A & p & B & D); split; [exact A|exists p; rewrite ?in_app_iff; auto]; fail).
  destruct (Nat.lt_ge_cases m (length (claims ph))) as [Lt|Ge].
  - rewrite nth_error_app1 in E by exact Lt. rewrite firstn_app. replace (m - length (gots ph)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact (IH E).
  - rewrite nth_error_app2 in E by exact Ge. destruct (m - length (claims ph)) as [|x] eqn:Z; [|destruct x; discriminate E]. injection E as ->. split; [|exact (or_wait _ O _ _ _ H')].
    rewrite firstn_app, firstn_all2 by lia. replace (m - length (gots ph)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact (or_order _ O _ _ _ H').
Qed.
Lemma gots_front ph sh : Wire ph sh -> exists z, map i_kind (emits sh) = gots ph ++ z.
Proof. intros W. destruct (wi_down _ _ W) as (z & A). destruct (wi_use _ _ W) as (y & B). exists (y ++ z). rewrite A, B, app_assoc. reflexivity. Qed.
(** If the items are in place as far as the proxy uses them, it is right. *)
Lemma right_front ph sh good ext : ph = [] \/ P ph -> Wire ph sh -> emits sh = good ++ ext -> placed 0 good = true ->
  (length good < length (gots ph) -> forall p, In p (puts ph) -> p_no p < fins (map i_kind good)) -> right ph sh.
Proof.
  intros H W E G X m j C. destruct (claim_order _ H _ _ C) as (J & p & I & N). destruct (gots_front _ _ W) as (z & Z).
  assert (Lt : m < length (gots ph)) by (rewrite <- (wi_len _ _ W); apply nth_error_Some; rewrite C; discriminate).
  assert (F : forall x, x <= length (gots ph) -> firstn x (gots ph) = firstn x (map i_kind (emits sh))) by (intros x Le; rewrite Z, firstn_app; replace (x - length (gots ph)) with 0 by lia; cbn; rewrite app_nil_r; reflexivity).
  rewrite F, E, map_app in J by lia. destruct (Nat.lt_ge_cases m (length good)) as [A|A].
  - destruct (nth_error good m) as [i|] eqn:Q; [|apply nth_error_None in Q; lia]. exists i. rewrite E, nth_error_app1 by exact A. split; [exact Q|]. rewrite (placed_nth _ _ _ G Q), J. rewrite firstn_app, length_map. replace (m - length good) with 0 by lia. cbn. rewrite app_nil_r. reflexivity.
  - exfalso. specialize (X ltac:(lia) p I). rewrite firstn_app, firstn_all2 in J by (rewrite length_map; exact A). rewrite fins_app in J. lia.
Qed.

(** ** Requests at the source *)
Lemma put_low ph sh p : ph = [] \/ P ph -> Wire ph sh -> In p (puts ph) -> p_no p <= fins (map i_kind (emits sh)).
Proof. intros H W I. destruct (gots_front _ _ W) as (z & ->). rewrite fins_app. pose proof (put_turn _ _ _ O H I). lia. Qed.
Lemma take_put ph sh p : Wire ph sh -> In p (takes sh) -> In p (puts ph).
Proof. intros W I. destruct (wi_up _ _ W) as (z & ->). apply in_or_app. auto. Qed.
Lemma spaced_take sh p : spaced sh -> row (takes sh ++ [p]) -> (forall n, n < p_no p -> ended sh n) -> spaced (sh ++ [Take p]).
Proof.
  intros (_ & A) R B. split; [rewrite takes_app; exact R|]. intros a b q E n Lt. destruct (snoc_split _ _ _ _ _ E) as [(_ & -> & Q)|(b' & _ & ->)]; [injection Q as ->; auto|exact (A _ _ _ eq_refl _ Lt)].
Qed.
Lemma spaced_other sh e : spaced sh -> takes [e] = [] -> spaced (sh ++ [e]).
Proof.
  intros (R & A) N. split; [rewrite takes_app, N, app_nil_r; exact R|]. intros a b q E n Lt. destruct (snoc_split _ _ _ _ _ E) as [(_ & _ & <-)|(b' & _ & ->)]; [discriminate N|exact (A _ _ _ eq_refl _ Lt)].
Qed.
Lemma spaced_nil : spaced []. Proof. split; [constructor|]. intros [|] b p E; discriminate E. Qed.
Lemma spaced_low sh p n : spaced sh -> In p (takes sh) -> n < p_no p -> ended sh n.
Proof. intros (_ & A) I Lt. unfold takes in I. apply in_flat_map in I as ([q|i|] & I & J); cbn in J; try contradiction. destruct J as [->|[]]. apply in_split in I as (a & b & ->). apply ended_app. exact (A _ _ _ eq_refl _ Lt). Qed.
Lemma take_row ph sh p : ph = [] \/ P ph -> Wire ph sh -> nth_error (puts ph) (length (takes sh)) = Some p -> row (takes sh ++ [p]) /\ In p (puts ph).
Proof. intros H W N. destruct (wi_up _ _ W) as (z & Z). destruct (nth_more _ _ _ _ Z N) as (y & Y). pose proof (or_all _ _ O H) as R. rewrite Y in R. split; [exact (row_front _ _ R)|exact (nth_error_In _ _ N)]. Qed.

(** ** One final response for one request, and nothing after it *)
Section ONCE.
Hypotheses (Sb : gives begun S) (So : gives once S).
Lemma once_run ph sh : joint P S ph sh -> spaced sh /\ placed 0 (emits sh) = true.
Proof.
  intros J. induction J as [|ph sh p J IH _|ph sh i J IH _ _|ph sh j k J IH _ _|ph sh J IH _|ph sh p J (IH & G) _ N|ph sh i J (IH & G) H|ph sh J (IH & G) _]; auto.
  - split; [exact spaced_nil|reflexivity].
  - pose proof (joint_said _ _ _ _ J) as (H & _). pose proof (joint_wire _ _ _ _ J) as W. destruct (take_row _ _ _ H W N) as (R & I). split; [|rewrite emits_app; cbn; rewrite app_nil_r; exact G].
    apply spaced_take; auto. intros n Lt. apply placed_fin; [exact G|]. pose proof (put_low _ _ _ H W I). lia.
  - split; [apply spaced_other; auto|]. rewrite emits_app. cbn [emits flat_map app]. apply placed_snoc. split; [exact G|]. destruct (Sb _ _ H IH) as (p & I & C). rewrite C. f_equal.
    pose proof (So _ _ H IH _ C) as No. unfold ended in No. rewrite (placed_fin _ G) in No. destruct (p_no p) as [|c] eqn:E; [lia|]. assert (A : ended sh c) by (apply (spaced_low _ _ _ IH I); lia). apply (placed_fin _ G) in A. lia.
  - split; [apply spaced_other; auto|]. rewrite emits_app. cbn. rewrite app_nil_r. exact G.
Qed.
Theorem right_once ph sh : joint P S ph sh -> right ph sh.
Proof.
  intros J. destruct (once_run _ _ J) as (_ & G). pose proof (joint_wire _ _ _ _ J) as W. apply (right_front _ _ (emits sh) []); [exact (proj1 (joint_said _ _ _ _ J))|exact W|rewrite app_nil_r; reflexivity|exact G|].
  intros L. exfalso. destruct (gots_front _ _ W) as (z & Z). apply (f_equal (@length _)) in Z. rewrite length_map, length_app in Z. lia.
Qed.
(** The number of final responses: at most one for each request, and in the order of the requests. *)
Theorem one_final ph sh a b n k : joint P S ph sh -> emits sh = a ++ Item (Some n) Fin :: b -> ~ In (Item (Some n) k) b.
Proof.
  intros J E I. destruct (once_run _ _ J) as (_ & G). apply in_split in I as (c & d & ->). rewrite E in G. change (a ++ Item (Some n) Fin :: c ++ Item (Some n) k :: d) with (a ++ [Item (Some n) Fin] ++ c ++ [Item (Some n) k] ++ d) in G.
  rewrite !app_assoc in G. apply placed_front, placed_snoc in G as (_ & C). cbn [i_cause] in C. rewrite !map_app, !fins_app in C. pose proof (placed_front 0 (a ++ [Item (Some n) Fin]) (c ++ [Item (Some n) k] ++ d)) as F.
  destruct (once_run _ _ J) as (_ & G). rewrite E in G. replace (a ++ Item (Some n) Fin :: c ++ Item (Some n) k :: d) with ((a ++ [Item (Some n) Fin]) ++ c ++ [Item (Some n) k] ++ d) in G by (rewrite <- app_assoc; reflexivity). apply F, placed_snoc in G as (_ & C').
  cbn in C, C'. injection C as C. injection C' as C'. lia.
Qed.
End ONCE.

(** ** More for an answered request, while its body is not read *)
Section LATE.
Hypotheses (Sb : gives begun S) (Sl : gives late S) (B : forall ph sh, joint P S ph sh -> bare_on ph).
(** Nothing is put after a request that had a body. *)
Lemma bare_low ph sh c p : joint P S ph sh -> In (Piece c Headed) (puts ph) -> In p (puts ph) -> p_no p <= c.
Proof.
  intros J I K. destruct (Nat.le_gt_cases (p_no p) c) as [|Gt]; [assumption|exfalso]. pose proof (proj1 (joint_said _ _ _ _ J)) as H.
  destruct (row_has _ _ (Datatypes.S c) (or_all _ _ O H) K Gt) as (q & Q & N). exact (B _ _ J _ _ Q N I).
Qed.
(** The items in place, and then some for one request, the last. *)
Definition extra (sh : list sev) (good ext : list item) : Prop :=
  ext = [] \/ exists c, fins (map i_kind good) = Datatypes.S c /\ In (Piece c Headed) (takes sh) /\ (forall i, In i ext -> i_cause i = Some c).
Lemma late_run ph sh : joint P S ph sh -> spaced sh /\ (forall i, In i (emits sh) -> begun sh i) /\ exists good ext, emits sh = good ++ ext /\ placed 0 good = true /\ extra sh good ext.
Proof.
  assert (M : forall sh e i, begun sh i -> begun (sh ++ [e]) i) by (intros s e i (p & I & C); exists p; rewrite takes_app, in_app_iff; auto).
  assert (X : forall sh e good ext, extra sh good ext -> extra (sh ++ [e]) good ext) by (intros s e good ext [E|(c & F & I & C)]; [left; exact E|right; exists c; rewrite takes_app, in_app_iff; auto]).
  intros J. induction J as [|ph sh p J IH _|ph sh i J IH _ _|ph sh j k J IH _ _|ph sh J IH _|ph sh p J (IH & Bg & good & ext & E & G & Ex) _ N|ph sh i J (IH & Bg & good & ext & E & G & Ex) H|ph sh J (IH & Bg & good & ext & E & G & Ex) _]; auto.
  - split; [exact spaced_nil|]. split; [intros i []|]. exists [], []. repeat split. left. reflexivity.
  - pose proof (joint_said _ _ _ _ J) as (H & _). pose proof (joint_wire _ _ _ _ J) as W. destruct (take_row _ _ _ H W N) as (R & I). rewrite emits_app. cbn [emits flat_map]. rewrite app_nil_r. split; [|split; [auto|exists good, ext; auto]].
    apply spaced_take; auto. intros n Lt. unfold ended. rewrite E. apply in_or_app. left. apply (placed_fin _ G). destruct Ex as [->|(c & F & Hc & _)].
    + pose proof (put_low _ _ _ H W I) as L. rewrite E, app_nil_r in L. lia.
    + pose proof (bare_low _ _ _ _ J (take_put _ _ _ W Hc) I). lia.
  - pose proof (joint_said _ _ _ _ J) as (Hp & _). pose proof (joint_wire _ _ _ _ J) as W. split; [apply spaced_other; auto|]. rewrite emits_app. cbn [emits flat_map app]. split; [intros x Q; apply in_app_or in Q as [Q|[<-|[]]]; [auto|apply M, Sb; auto]|].
    destruct (Sb _ _ H IH) as (q & I & C). pose proof (Sl _ _ H IH _ C) as L. pose proof (proj1 IH) as R. destruct Ex as [->|(c & F & Hc & Ce)].
    + rewrite app_nil_r in E. rewrite E. assert (Le : p_no q <= fins (map i_kind good)) by (destruct (p_no q) as [|c] eqn:Z; [lia|]; assert (A : ended sh c) by (apply (spaced_low _ _ _ IH I); lia); unfold ended in A; rewrite E in A; apply (placed_fin _ G) in A; lia).
      destruct (Nat.eq_dec (p_no q) (fins (map i_kind good))) as [Q|Q].
      * exists (good ++ [i]), []. rewrite app_nil_r. repeat split; [apply placed_snoc; split; [exact G|rewrite C, Q; reflexivity]|left; reflexivity].
      * exists good, [i]. repeat split; [exact G|]. right. exists (p_no q). assert (A : ended sh (p_no q)) by (unfold ended; rewrite E; apply (placed_fin _ G); lia). destruct (L A) as (Hd & NL). repeat split; [|rewrite takes_app, in_app_iff; auto|intros x [<-|[]]; exact C].
        destruct (Nat.eq_dec (fins (map i_kind good)) (Datatypes.S (p_no q))) as [|Ne]; [assumption|exfalso]. apply NL. assert (A' : ended sh (Datatypes.S (p_no q))) by (unfold ended; rewrite E; apply (placed_fin _ G); lia).
        destruct (Bg _ A') as (r & Ir & Cr). injection Cr as Cr. apply (row_done _ _ _ R Ir). lia.
    + exists good, (ext ++ [i]). rewrite E, app_assoc. repeat split; [exact G|]. right. exists c. repeat split; [exact F|rewrite takes_app, in_app_iff; auto|]. intros x Q. apply in_app_or in Q as [Q|[<-|[]]]; [auto|]. rewrite C. f_equal.
      pose proof (bare_low _ _ _ _ J (take_put _ _ _ W Hc) (take_put _ _ _ W I)) as Le. destruct (Nat.eq_dec (p_no q) c) as [|Ne]; [assumption|exfalso].
      assert (A : ended sh (p_no q)) by (unfold ended; rewrite E; apply in_or_app; left; apply (placed_fin _ G); lia). apply (proj2 (L A)). apply (row_done _ _ _ R Hc). cbn. lia.
  - split; [apply spaced_other; auto|]. rewrite emits_app. cbn [emits flat_map]. rewrite app_nil_r. split; [auto|]. exists good, ext. auto.
Qed.
Theorem right_late ph sh : joint P S ph sh -> right ph sh.
Proof.
  intros J. destruct (late_run _ _ J) as (_ & _ & good & ext & E & G & Ex). pose proof (joint_wire _ _ _ _ J) as W. pose proof (proj1 (joint_said _ _ _ _ J)) as H. apply (right_front _ _ good ext); auto.
  intros L p I. destruct Ex as [->|(c & F & Hc & _)].
  - exfalso. destruct (gots_front _ _ W) as (z & Z). apply (f_equal (@length _)) in Z. rewrite E, app_nil_r, length_map, length_app in Z. lia.
  - pose proof (bare_low _ _ _ _ J (take_put _ _ _ W Hc) I). lia.
Qed.
End LATE.
Lemma bare_runs : bare P -> forall ph sh, joint P S ph sh -> bare_on ph.
Proof.
  intros B ph sh J n p Q N I. pose proof (proj1 (joint_said _ _ _ _ J)) as H. destruct (put_cut _ _ _ O H Q) as (a & b & -> & A). apply (B _ _ _ A N). rewrite puts_app in I. apply in_app_or in I as [I|[I|I]]; [exact I|subst p; cbn in N; lia|].
  pose proof (or_all _ _ O H) as R. rewrite puts_app in R. pose proof (row_up _ _ _ _ R I) as L. cbn in L. lia.
Qed.
(** The same with a rule of the proxy alone as the premise.  This is the form
    to use for a given proxy; it is sufficient, and nothing says that it is
    necessary for a given source. *)
Corollary right_bare ph sh : bare P -> gives begun S -> gives late S -> joint P S ph sh -> right ph sh.
Proof. intros B Sb Sl. exact (right_late Sb Sl (bare_runs B) ph sh). Qed.
End SAFE.
