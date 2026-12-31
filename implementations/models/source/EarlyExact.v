(** * DELTA-IV (B1): against a source of the weak form, which proxies are right

    [weak]: the source answers what it has begun to read, and may give more
    for an answered request while its body is not read.  Two such sources:

    - [wrun false]: all that the weak form allows;
    - [wrun true]: the same, but it gives such an item once at most, and then
      does nothing except close.

    [reuse_wrong]: if an orderly proxy uses what comes, and is right with
    either of them, then in no run does a request follow one that had a body.
    [exact_weak]: with [right_late], this is the exact line for the class of
    all weak sources.

    So these do not help the proxy: that the request was wholly written; that
    no octet was there when the connection was used again; that the source
    closes at once after the item.  The proxy sees none of what decides:
    whether the source has read the end of the body.

    The line is for this class.  A proxy may be right on more connections
    with one source of the class, or if it can tell a late item from a
    response.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition weak (S : source) : Prop := gives begun S /\ gives late S.
(** No item so far was more than the one response. *)
Definition fresh (l : list item) : Prop := forall a i b n, l = a ++ i :: b -> i_cause i = Some n -> ~ In (Item (Some n) Fin) a.
Definition going (tight : bool) (h : list sev) : Prop := if tight then ~ In Shut h /\ fresh (emits h) else True.
Inductive wrun (tight : bool) : source :=
| W0 : wrun tight []
| WTake h p : wrun tight h -> going tight h -> row (takes h ++ [p]) -> wrun tight (h ++ [Take p])
| WEmit h i : wrun tight h -> going tight h -> begun h i -> late h i -> wrun tight (h ++ [Emit i])
| WShut h : wrun tight h -> wrun tight (h ++ [Shut]).

(** After it has put a piece of a request, the proxy may take what comes, and
    may use the next item that it has as a part of the response.  It is what
    the proxy can do, not that it does so in the end. *)
Record eager (P : proxy) : Prop := mkEager {
  ea_come : forall h p k, P (h ++ [Put p]) -> P ((h ++ [Put p]) ++ [Come k]);
  ea_use : forall h p r k, P ((h ++ [Put p]) ++ r) -> r = [] \/ (exists k', r = [Come k']) -> p_no p = fins (gots h) -> nth_error (comes ((h ++ [Put p]) ++ r)) (length (gots h)) = Some k -> P (((h ++ [Put p]) ++ r) ++ [Got (p_no p) k]) }.

Lemma wrun_emit t h i : wrun t (h ++ [Emit i]) -> begun h i /\ late h i.
Proof. intros W. inversion W as [E|h' p _ _ _ E|h' i' _ _ B L E|h' _ E]; [destruct h; discriminate E| | |]; apply app_inj_tail in E as (<- & E); try discriminate E. injection E as ->. auto. Qed.
Lemma wrun_weak t : weak (wrun t). Proof. split; intros h i W _; apply (wrun_emit _ _ _ W). Qed.
Lemma wrun_cause t h i : wrun t h -> In i (emits h) -> begun h i.
Proof.
  assert (M : forall s e j, begun s j -> begun (s ++ [e]) j) by (intros s e j (p & I & C); exists p; rewrite takes_app, in_app_iff; auto).
  induction 1 as [|h p _ IH _ _|h j _ IH _ B _|h _ IH]; [intros []| | |]; rewrite emits_app, in_app_iff; cbn; intros I; apply M; [|destruct I as [I|[<-|[]]]; auto|]; destruct I as [I|[]]; auto.
Qed.
Lemma placed_fresh l : placed 0 l = true -> fresh l.
Proof.
  intros G a i b n -> C I. replace (a ++ i :: b) with ((a ++ [i]) ++ b) in G by (rewrite <- app_assoc; reflexivity). apply placed_front, placed_snoc in G as (G & C'). rewrite C in C'. injection C' as ->. apply (placed_fin _ G) in I. lia.
Qed.
Lemma fin_at l x : x < fins l -> exists m, nth_error l m = Some Fin /\ fins (firstn m l) = x.
Proof.
  revert x. induction l as [|k l IH]; intros x Lt; [cbn in Lt; lia|]. destruct k; try (destruct (IH x Lt) as (m & A & B); exists (S m); auto; fail).
  destruct x as [|x]; [exists 0; auto|]. destruct (IH x ltac:(cbn in Lt; unfold fins; lia)) as (m & A & B). exists (S m). split; [exact A|]. cbn. unfold fins in B. rewrite B. reflexivity.
Qed.

Section REUSE.
Variables (P : proxy) (t : bool).
Hypotheses (O : orderly P) (E : eager P).
Let J := joint P (wrun t).
Lemma joint_cut a b sh : J (a ++ b) sh -> exists sh', J a sh'.
Proof.
  unfold J. intros H. remember (a ++ b) as ph eqn:Q. revert a b Q.
  induction H as [|ph sh p H IH X|ph sh i H IH X N|ph sh j k H IH X N|ph sh H IH X|ph sh p H IH X N|ph sh i H IH X|ph sh H IH X]; intros a b Q; [destruct a; [exists []; constructor|discriminate Q]| | | | |eauto|eauto|eauto];
    (destruct b as [|x b _] using rev_ind; [rewrite app_nil_r in Q; subst a; eexists; econstructor; eauto|rewrite app_assoc in Q; apply app_inj_tail in Q as (-> & _); eauto]).
Qed.
Lemma run_wrun ph sh : J ph sh -> wrun t sh. Proof. intros H. destruct (proj2 (joint_said _ _ _ _ H)) as [->|W]; [constructor|exact W]. Qed.

(** The same run for the proxy, but the source has not yet read the end of
    request c, and is not closed. *)
Lemma unread c all : row all -> In (Piece c Headed) all -> (forall q, In q all -> p_no q <= c) -> forall ph sh, J ph sh -> (exists z, all = puts ph ++ z) ->
  exists s, J ph s /\ emits s = emits sh /\ ~ In Shut s /\ ~ In (Piece c Last) (takes s) /\ (takes sh = takes s \/ takes sh = takes s ++ [Piece c Last]).
Proof.
  intros R Hc Low. unfold J. induction 1 as [|ph sh p H IH X|ph sh i H IH X N|ph sh j k H IH X N|ph sh H IH X|ph sh p H IH X N|ph sh i H IH X|ph sh H IH X]; intros (z & Z).
  - exists []. repeat split; auto. constructor.
  - rewrite puts_app, <- app_assoc in Z. destruct (IH (ex_intro _ _ Z)) as (s & A & B). exists s. split; [constructor; auto|exact B].
  - rewrite puts_app, <- app_assoc in Z. destruct (IH (ex_intro _ _ Z)) as (s & A & B & C). exists s. split; [constructor; auto; rewrite B; exact N|auto].
  - rewrite puts_app, <- app_assoc in Z. destruct (IH (ex_intro _ _ Z)) as (s & A & B). exists s. split; [constructor; auto|exact B].
  - rewrite puts_app, <- app_assoc in Z. destruct (IH (ex_intro _ _ Z)) as (s & A & B). exists s. split; [constructor; auto|exact B].
  - destruct (IH (ex_intro _ _ Z)) as (s & A & B & C & D & F). pose proof (proj1 (joint_said _ _ _ _ H)) as Hp. destruct (take_row _ O _ _ _ Hp (joint_wire _ _ _ _ H) N) as (R' & I).
    assert (Le : p_no p <= c) by (apply Low; rewrite Z; apply in_or_app; auto). destruct (row_last _ _ R') as (U & _ & V).
    destruct F as [F|F].
    + assert (Dp : p = Piece c Last \/ p <> Piece c Last) by (destruct p as [n []]; destruct (Nat.eq_dec n c) as [->|]; (left; congruence) || (right; congruence)). destruct Dp as [->|Ne].
      * exists s. rewrite emits_app, takes_app. cbn. rewrite app_nil_r, F. repeat split; auto.
      * exists (s ++ [Take p]). rewrite !emits_app, !takes_app. cbn. rewrite !app_nil_r, F. repeat split; auto.
        -- constructor; [exact A| |rewrite <- F; exact N]. constructor; [exact (run_wrun _ _ A)| |rewrite <- F; exact R'].
           assert (G : going t sh) by (inversion X as [Q|h' p' _ G _ Q|h' i' _ _ _ _ Q|h' _ Q]; try (destruct sh; discriminate Q); apply app_inj_tail in Q as (<- & Q); try discriminate Q; exact G).
           unfold going in *. destruct t; [|exact Logic.I]. rewrite B. tauto.
        -- intros Q. apply in_app_or in Q as [Q|[Q|[]]]; [auto|discriminate Q].
        -- intros Q. apply in_app_or in Q as [Q|[Q|[]]]; [auto|congruence].
    + exfalso. assert (Q : In (Piece c Last) (takes sh)) by (rewrite F, in_app_iff; right; left; reflexivity). specialize (U _ Q). cbn in U. apply (V _ Q); [cbn; lia|reflexivity].
  - destruct (IH (ex_intro _ _ Z)) as (s & A & B & C & D & F). destruct (wrun_emit _ _ _ X) as (Bg & Lt).
    assert (G : going t sh) by (inversion X as [Q|h' p' _ G _ Q|h' i' _ G _ _ Q|h' _ Q]; try (destruct sh; discriminate Q); apply app_inj_tail in Q as (<- & Q); try discriminate Q; exact G).
    assert (Hs : In (Piece c Last) (takes sh) -> In (Piece c Headed) (takes s)).
    { intros Q. pose proof (take_put _ _ _ (joint_wire _ _ _ _ H) Q) as Q'. destruct F as [F|F]; [exfalso; apply D; rewrite <- F; exact Q|].
      destruct (wi_up _ _ (joint_wire _ _ _ _ H)) as (y & Y). rewrite Z, Y, F, <- !app_assoc in Hc, R. apply in_app_or in Hc as [Hc|[Hc|Hc]]; [exact Hc|discriminate Hc|exfalso].
      apply in_split in Hc as (u & v & W). cbn [app] in W. rewrite W in R. replace (takes s ++ [Piece c Last] ++ u ++ Piece c Headed :: v) with (((takes s ++ [Piece c Last] ++ u) ++ [Piece c Headed]) ++ v) in R by (rewrite <- !app_assoc; reflexivity). apply row_front in R. destruct (row_last _ _ R) as (_ & _ & V). apply (V (Piece c Last)); [rewrite !in_app_iff; cbn; auto|reflexivity|reflexivity]. }
    exists (s ++ [Emit i]). rewrite !emits_app, !takes_app. cbn. rewrite !app_nil_r, B. repeat split; auto.
    + constructor; [exact A|]. constructor; [exact (run_wrun _ _ A)|unfold going in *; destruct t; [rewrite B; tauto|exact Logic.I]| |].
      * destruct Bg as (q & Q & Cq). destruct F as [F|F]; rewrite F in Q; [exists q; auto|]. apply in_app_or in Q as [Q|[<-|[]]]; [exists q; auto|]. exists (Piece c Headed). split; [apply Hs; rewrite F, in_app_iff; right; left; reflexivity|exact Cq].
      * intros n Cn En. destruct (Lt n Cn) as (Hd & Nl); [unfold ended in *; rewrite <- B; exact En|]. destruct F as [F|F]; rewrite F in *; [auto|]. rewrite in_app_iff in Hd, Nl. destruct Hd as [Hd|[Hd|[]]]; [|discriminate Hd]. auto.
    + intros Q. apply in_app_or in Q as [Q|[Q|[]]]; [auto|discriminate Q].
  - destruct (IH (ex_intro _ _ Z)) as (s & A & B & C & D & F). exists s. rewrite emits_app, takes_app. cbn. rewrite !app_nil_r. auto.
Qed.
(** It can go on to read the head, and no more. *)
Lemma to_head c ph : ph = [] \/ P ph -> In (Piece c Headed) (puts ph) -> forall w s, J ph s -> puts ph = takes s ++ w -> ~ In Shut s -> fresh (emits s) -> ~ In (Piece c Last) (takes s) ->
  exists s', J ph s' /\ emits s' = emits s /\ ~ In Shut s' /\ In (Piece c Headed) (takes s') /\ ~ In (Piece c Last) (takes s').
Proof.
  intros Hp Hc w. induction w as [|x w IH]; intros s A W Sh Fr Nl.
  - exists s. rewrite app_nil_r in W. rewrite <- W. rewrite <- W in Nl. auto.
  - assert (Dh : In (Piece c Headed) (takes s) \/ ~ In (Piece c Headed) (takes s)) by (destruct (in_dec (fun a b : piece => ltac:(decide equality; [decide equality|apply Nat.eq_dec]) : {a = b} + {a <> b}) (Piece c Headed) (takes s)); auto).
    destruct Dh as [Dh|Dh]; [exists s; auto|]. pose proof (or_all _ _ O Hp) as R.
    destruct (IH (s ++ [Take x])) as (s' & A' & B' & C').
    + constructor; [exact A| |rewrite W, nth_error_app2, Nat.sub_diag by lia; reflexivity]. constructor; [exact (run_wrun _ _ A)|unfold going; destruct t; auto|]. rewrite W in R. change (x :: w) with ([x] ++ w) in R. rewrite app_assoc in R. exact (row_front _ _ R).
    + rewrite takes_app, <- app_assoc. exact W.
    + intros Q. apply in_app_or in Q as [Q|[Q|[]]]; [auto|discriminate Q].
    + rewrite emits_app. cbn. rewrite app_nil_r. exact Fr.
    + rewrite takes_app. intros Q. apply in_app_or in Q as [Q|[Q|[]]]; [auto|]. subst x. rewrite W in Hc, R. apply in_app_or in Hc as [Hc|[Hc|Hc]]; [auto|discriminate Hc|].
      apply in_split in Hc as (u & v & ->). replace (takes s ++ Piece c Last :: u ++ Piece c Headed :: v) with (((takes s ++ Piece c Last :: u) ++ [Piece c Headed]) ++ v) in R by (rewrite <- !app_assoc; reflexivity). apply row_front in R. destruct (row_last _ _ R) as (_ & _ & V).
      apply (V (Piece c Last)); [rewrite in_app_iff; cbn; auto|reflexivity|reflexivity].
    + exists s'. rewrite B', emits_app. cbn. rewrite app_nil_r. auto.
Qed.

Hypothesis Rt : forall ph sh, J ph sh -> right ph sh.
(** If all that was given is used, all is in its place. *)
Lemma all_placed ph sh : J ph sh -> length (emits sh) <= length (gots ph) -> placed 0 (emits sh) = true /\ map i_kind (emits sh) = gots ph.
Proof.
  intros H Le. pose proof (joint_wire _ _ _ _ H) as W. pose proof (proj1 (joint_said _ _ _ _ H)) as Hp. destruct (gots_front _ _ W) as (z & Z).
  assert (z = []) as -> by (apply (f_equal (@length _)) in Z; rewrite length_map, length_app in Z; destruct z; [reflexivity|cbn in Z; lia]). rewrite app_nil_r in Z. split; [|exact Z].
  assert (K : forall a b, emits sh = a ++ b -> placed 0 a = true).
  { induction a as [|i a IH] using rev_ind; intros b Q; [reflexivity|]. rewrite <- app_assoc in Q. apply placed_snoc. split; [exact (IH _ Q)|].
    assert (Lt : length a < length (claims ph)) by (rewrite (wi_len _ _ W), <- Z, length_map, Q, !length_app; cbn; lia). destruct (nth_error (claims ph) (length a)) as [j|] eqn:C; [|apply nth_error_None in C; lia].
    destruct (Rt _ _ H _ _ C) as (i' & N & Ci). rewrite Q, nth_error_app2, Nat.sub_diag in N by lia. injection N as <-. rewrite Ci. f_equal. destruct (claim_order _ O _ Hp _ _ C) as (-> & _). rewrite <- Z, Q, map_app, firstn_app, length_map, Nat.sub_diag, firstn_all2 by (rewrite length_map; lia). cbn. rewrite app_nil_r. reflexivity. }
  apply (K _ []). rewrite app_nil_r. reflexivity.
Qed.
(** The next request is begun, and an item of before is still to be used. *)
Lemma stale a p sh i : J (a ++ [Put p]) sh -> p_no p = fins (gots a) -> nth_error (emits sh) (length (gots a)) = Some i -> i_cause i <> Some (p_no p) -> False.
Proof.
  intros H T N Ne. assert (Hp : P (a ++ [Put p])) by (destruct (proj1 (joint_said _ _ _ _ H)) as [Q|Q]; [destruct a; discriminate Q|exact Q]).
  pose proof (joint_wire _ _ _ _ H) as W. destruct (wi_down _ _ W) as (y & Y). destruct (wi_use _ _ W) as (z & Z).
  assert (Cm : comes (a ++ [Put p]) = comes a) by (rewrite comes_app; cbn; apply app_nil_r). assert (Gm : gots (a ++ [Put p]) = gots a) by (rewrite gots_app; cbn; apply app_nil_r). rewrite Cm, Gm in *.
  assert (Fin : forall r, J ((a ++ [Put p]) ++ r) sh -> P ((a ++ [Put p]) ++ r) -> gots ((a ++ [Put p]) ++ r) = gots a -> r = [] \/ (exists k', r = [Come k']) -> nth_error (comes ((a ++ [Put p]) ++ r)) (length (gots a)) = Some (i_kind i) -> False).
  { intros r Hr Pr Gr Sr Nr. pose proof (JGot _ _ _ _ _ _ Hr (ea_use _ E _ _ _ _ Pr Sr T Nr) ltac:(rewrite Gr; exact Nr)) as F. specialize (Rt _ _ F (length (gots a)) (p_no p)). destruct Rt as (i' & N' & C').
    - pose proof (wi_len _ _ (joint_wire _ _ _ _ Hr)) as L. rewrite Gr in L. rewrite claims_app, nth_error_app2, L, Nat.sub_diag by lia. reflexivity.
    - rewrite N in N'. injection N' as <-. auto. }
  destruct z as [|k z].
  - rewrite app_nil_r in Z. apply (Fin [Come (i_kind i)]).
    + constructor; [exact H|apply (ea_come _ E), Hp|rewrite Cm, Z; exact N].
    + apply (ea_come _ E), Hp.
    + rewrite gots_app, Gm. cbn. apply app_nil_r.
    + right. eauto.
    + rewrite comes_app, Cm, Z, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - apply (Fin []); rewrite ?app_nil_r; auto. rewrite Cm, Z, nth_error_app2, Nat.sub_diag by lia. apply (map_nth_error i_kind) in N. rewrite Y, Z, <- app_assoc, nth_error_app2, Nat.sub_diag in N by lia. exact N.
Qed.
Theorem reuse_wrong ph sh : J ph sh -> bare_on ph.
Proof.
  revert sh. induction ph as [|e a IH] using rev_ind; intros sh H; [intros n p []|]. destruct (joint_cut _ _ _ H) as (sa & Ha). specialize (IH _ Ha).
  assert (Hp : P (a ++ [e])) by (destruct (proj1 (joint_said _ _ _ _ H)) as [Q|Q]; [destruct a; discriminate Q|exact Q]). pose proof (or_row _ O _ Hp) as R.
  destruct e as [p|k|j k|]; unfold bare_on in *; rewrite puts_app in *; cbn [puts flat_map app] in *; rewrite ?app_nil_r in *; try exact IH.
  intros n q Q N I. apply in_app_or in I as [I|[I|[]]].
  2: { subst p. destruct (row_last _ _ R) as (U & _). apply in_app_or in Q as [Q|[<-|[]]]; [specialize (U _ Q)|]; cbn in *; lia. }
  apply in_app_or in Q as [Q|[<-|[]]]; [exact (IH _ _ Q N I)|]. destruct (row_last _ _ R) as (U & _).
  assert (Low : forall r, In r (puts a) -> p_no r <= n) by (intros r Ir; specialize (U _ Ir); destruct (Nat.eq_dec (p_no r) (S n)) as [Z|]; [destruct (IH _ _ Ir Z I)|lia]).
  pose proof (proj1 (joint_said _ _ _ _ Ha)) as Hpa. pose proof (or_turn _ O _ _ Hp) as T.
  assert (F : fins (gots a) = S n).
  { destruct (Nat.le_gt_cases (fins (gots a)) (S n)) as [|Gt]; [lia|exfalso]. destruct (fin_at _ _ Gt) as (m & A & B). pose proof (wi_len _ _ (joint_wire _ _ _ _ Ha)) as L.
    destruct (nth_error (claims a) m) as [j|] eqn:C; [|apply nth_error_None in C; assert (m < length (gots a)) by (apply nth_error_Some; rewrite A; discriminate); lia].
    destruct (claim_order _ O _ Hpa _ _ C) as (Q & r & Ir & Nr). specialize (Low _ Ir). lia. }
  assert (St : forall s i, J a s -> nth_error (emits s) (length (gots a)) = Some i -> False).
  { intros s i Hs Ni. apply (stale a p s i); [constructor; auto|lia|exact Ni|]. intros C. destruct (wrun_cause _ _ _ (run_wrun _ _ Hs) (nth_error_In _ _ Ni)) as (r & Ir & Cr). rewrite C in Cr. injection Cr as Cr. pose proof (Low _ (take_put _ _ _ (joint_wire _ _ _ _ Hs) Ir)). lia. }
  destruct (nth_error (emits sa) (length (gots a))) as [i|] eqn:Ni; [exact (St _ _ Ha Ni)|]. apply nth_error_None in Ni.
  destruct (all_placed _ _ Ha Ni) as (G & K). destruct (unread n (puts a) (or_all _ _ O Hpa) I Low _ _ Ha (ex_intro _ [] (eq_sym (app_nil_r _)))) as (s & Hs & Es & Sh & Nl & _).
  destruct (wi_up _ _ (joint_wire _ _ _ _ Hs)) as (w & W). destruct (to_head n a Hpa I w s Hs W Sh ltac:(rewrite Es; apply placed_fresh, G) Nl) as (s' & Hs' & Es' & Sh' & Hd & Nl').
  apply (St (s' ++ [Emit (Item (Some n) Part)]) (Item (Some n) Part)).
  - constructor; [exact Hs'|]. constructor; [exact (run_wrun _ _ Hs')|unfold going; destruct t; [rewrite Es', Es; split; [exact Sh'|apply placed_fresh, G]|exact Logic.I]|exists (Piece n Headed); auto|]. intros m C _. injection C as <-. auto.
  - rewrite emits_app, Es', Es, <- K, length_map, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
End REUSE.

(** ** The exact line, for the class of all weak sources *)
(** Where all is right, the requests come to the source in turn. *)
Lemma right_spaced P S : orderly P -> (forall ph sh, joint P S ph sh -> right ph sh) -> forall ph sh, joint P S ph sh -> spaced sh.
Proof.
  intros O Rt. induction 1 as [|ph sh p J IH _|ph sh i J IH _ _|ph sh j k J IH _ _|ph sh J IH _|ph sh p J IH _ N|ph sh i J IH _|ph sh J IH _]; auto; try (apply spaced_other; auto; fail); [exact spaced_nil|].
  pose proof (proj1 (joint_said _ _ _ _ J)) as H. pose proof (joint_wire _ _ _ _ J) as W. destruct (take_row _ O _ _ _ H W N) as (R & I). apply spaced_take; auto. intros n Lt. pose proof (put_turn _ _ _ O H I) as T.
  destruct (fin_at (gots ph) n ltac:(lia)) as (m & A & B). destruct (nth_error (claims ph) m) as [j|] eqn:C.
  - destruct (claim_order _ O _ H _ _ C) as (Q & _). rewrite B in Q. subst j. destruct (Rt _ _ J _ _ C) as (i & Ni & Ci). destruct (gots_front _ _ W) as (z & Z).
    assert (K : i_kind i = Fin) by (apply (map_nth_error i_kind) in Ni; rewrite Z, nth_error_app1 in Ni by (apply nth_error_Some; rewrite A; discriminate); congruence).
    unfold ended. apply nth_error_In in Ni. destruct i as [c k]. cbn in Ci, K. subst c k. exact Ni.
  - exfalso. apply nth_error_None in C. rewrite (wi_len _ _ W) in C. assert (m < length (gots ph)) by (apply nth_error_Some; rewrite A; discriminate). lia.
Qed.
Lemma weak_wrun P S : orderly P -> weak S -> (forall ph sh, joint P S ph sh -> right ph sh) -> forall ph sh, joint P S ph sh -> joint P (wrun false) ph sh.
Proof.
  intros O (Sb & Sl) Rt ph sh J. induction J as [|ph sh p J IH X|ph sh i J IH X N|ph sh j k J IH X N|ph sh J IH X|ph sh p J IH X N|ph sh i J IH X|ph sh J IH X]; [constructor|constructor; auto|constructor; auto|constructor; auto|constructor; auto| | |].
  - constructor; [exact IH| |exact N]. constructor; [exact (run_wrun _ _ _ _ IH)|exact Logic.I|]. exact (proj1 (take_row _ O _ _ _ (proj1 (joint_said _ _ _ _ J)) (joint_wire _ _ _ _ J) N)).
  - pose proof (right_spaced _ _ O Rt _ _ J) as Sp. constructor; [exact IH|]. constructor; [exact (run_wrun _ _ _ _ IH)|exact Logic.I|auto|auto].
  - constructor; [exact IH|]. constructor. exact (run_wrun _ _ _ _ IH).
Qed.
Theorem exact_weak P : orderly P -> eager P ->
  ((forall S, weak S -> forall ph sh, joint P S ph sh -> right ph sh) <-> (forall S, weak S -> forall ph sh, joint P S ph sh -> bare_on ph)).
Proof.
  intros O E. split.
  - intros Rt S W ph sh J. apply (reuse_wrong P false O E (Rt _ (wrun_weak false)) ph sh). exact (weak_wrun _ _ O W (Rt _ W) _ _ J).
  - intros B S (Sb & Sl) ph sh J. exact (right_late _ _ O Sb Sl (B _ (conj Sb Sl)) _ _ J).
Qed.
