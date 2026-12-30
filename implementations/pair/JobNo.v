(** * IV1258, IV1259 (file JobNo): the number that a response is told to be
      for, counted another way

    [NgxSide.OutEv] has the number of the request at hand ([e_no]), and that is
    read off the list of requests that were read ([NgxSide.now]).  SD 2.1
    takes this number for what the response was made for.  Is it more than a
    name for the place where the state is?

    Here the starts of handlers are counted, along the history: each step in
    which the request at hand is given to a handler, and was not before
    ([starts], [jobs]).  This count looks at no list, at no number, and at no
    response.

    - [job_answer] (IV1258): when a response is added, by the proxy or by the
      origin, its number is that of the handler that was started last, counted
      from 0.  So a response is told to be for request [i] just when it was
      written in the job that the [i]th start of a handler began;
    - [job_sent] (IV1259): when the proxy begins a request on a connection to
      a server, the number that is kept with it is that of its last job too.

    What this does not say: that the C code writes in a job only what it has
    for that job's request object.  In the model there is one object at a time
    on a connection, and a step of a handler is a step of that object.  No
    axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts Compose Hist CommFacts.
From DMNginx Require Import NgxSide.
From DMNginx Require NgxOrigin NgxFacts.
From DMNgxProxy Require Import NgxProxy.
From DMNgxProxy Require Import NgxProxyFacts NgxProxyLife.
From FvNgxBridge Require ReqLineStep.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree PairFacts.
From IVPair Require Import ClientRun WholeLined ConnRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** A handler has the request at hand. *)
Definition handed (n : st) : bool := match s_cur n with Some o => o_hand o | None => false end.
Definition starts (n n' : st) : nat := if handed n' then if handed n then 0 else 1 else 0.
Fixpoint jobs (n : nat -> st) (k : nat) : nat := match k with 0 => 0 | S k' => jobs n k' + starts (n k') (n (S k')) end.
Definition Counted (n : st) (j : nat) : Prop := match s_cur n with
  | Some o => if o_hand o then j = S (now n) /\ (o_left o = false -> s_lives n <> []) else j = length (s_lives n) /\ o_left o = true | None => j = length (s_lives n) end.
Lemma counted_step cd n n' j : moves cd n n' -> Counted n j -> Counted n' (j + starts n n').
Proof.
  intros [S|h b u A|x u A] C.
  - destruct S; unfold Counted, starts, handed, now in *; cbn [s_cur s_lives o_hand o_left] in *; rewrite ?length_app; cbn [length]; try (rewrite Nat.add_0_r); try exact C; try (destruct (o_hand o); rewrite Nat.add_0_r; exact C); try (destruct hd; rewrite Nat.add_0_r; exact C); try (split; [lia|reflexivity]); try lia.
    + destruct C as (-> & ->). split; [lia|discriminate].
    + destruct C as (-> & _). split; [lia|intros _ Q; destruct ls; discriminate Q].
    + destruct C as (-> & C). specialize (C eq_refl). destruct ls; [destruct (C eq_refl)|reflexivity].
    + destruct C as (-> & C). specialize (C eq_refl). destruct ls; [destruct (C eq_refl)|reflexivity].
    + destruct cur as [o|]; [destruct (o_hand o)|]; rewrite Nat.add_0_r; exact C.
  - destruct A. unfold Counted, starts, handed, now in *; cbn [s_cur s_lives o_hand o_left] in *. rewrite Nat.add_0_r. exact C.
  - destruct A. unfold Counted, starts, handed, now in *; cbn [s_cur s_lives o_hand o_left] in *. rewrite Nat.add_0_r. exact C.
Qed.
Lemma starts_same n : starts n n = 0. Proof. unfold starts. destruct (handed n); reflexivity. Qed.
(** A step that adds a response is one of a handler, in its job. *)
Lemma added cd n n' i e : moves cd n n' -> nth_error (s_resp n) i = None -> nth_error (s_resp n') i = Some e -> handed n = true /\ handed n' = true /\ e_no e = now n /\ now n' = now n.
Proof.
  assert (Sn : forall (E : list out_ev) x, nth_error E i = None -> nth_error (E ++ [x]) i = Some e -> e = x).
  { intros E x N I. apply nth_error_None in N. rewrite nth_error_app2 in I by exact N. destruct (i - length E) as [|z]; [injection I as <-; reflexivity|destruct z; discriminate I]. }
  intros [S|h b u A|x u A] N I.
  - destruct S; cbn [s_resp] in *; try congruence. rewrite (Sn _ _ N I). unfold handed, now. cbn [s_cur s_lives e_no]. auto.
  - destruct A. cbn [s_resp] in *. rewrite (Sn _ _ N I). auto.
  - destruct A as [s lf b kp bg at0 tb nx out g w t k ls E F n y _]. cbn [s_resp] in *. exfalso. apply nth_error_None in N. assert (L : i < length (E ++ [OutEv n true (y ++ x) u])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in *. lia.
Qed.

Section ALONG.
Variables (cd : code) (n : nat -> st) (M : nat).
Hypotheses (N0 : n 0 = s0) (Nn : forall k, k < M -> n (S k) = n k \/ moves cd (n k) (n (S k))).
Lemma counted_all k : k <= M -> Counted (n k) (jobs n k).
Proof.
  induction k as [|k IH]; intros K; [rewrite N0; reflexivity|]. cbn [jobs]. destruct (Nn k ltac:(lia)) as [Q|S]; [rewrite Q, starts_same, Nat.add_0_r; apply IH; lia|]. exact (counted_step _ _ _ _ S (IH ltac:(lia))).
Qed.
Lemma job_now k : k <= M -> handed (n k) = true -> jobs n k = S (now (n k)).
Proof. intros K Q. pose proof (counted_all k K) as C. unfold Counted, handed in *. destruct (s_cur (n k)) as [o|]; [|discriminate Q]. rewrite Q in C. exact (proj1 C). Qed.
Theorem job_added k i e : k < M -> nth_error (s_resp (n k)) i = None -> nth_error (s_resp (n (S k))) i = Some e -> handed (n (S k)) = true /\ jobs n (S k) = S (e_no e) /\ jobs n k = S (e_no e).
Proof.
  intros K N I. destruct (Nn k K) as [Q|S0]; [rewrite Q in I; congruence|]. destruct (added _ _ _ _ _ S0 N I) as (Q1 & Q2 & -> & Q). split; [exact Q2|]. rewrite <- Q at 1. split; apply job_now; auto; lia.
Qed.
End ALONG.

Section WHOLE.
Variables (c : HFClientConn.ccfg) (cd1 cd2 : code) (hostv : bytes).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Variables (h : nat -> whole) (M : nat).
Hypothesis H : whist c cd1 cd2 hostv h M.
(** The client side of the proxy, and the origin. *)
Definition proxy_at (k : nat) : st := p_n (jo_px (w_j (h k))).
Definition origin_at (k : nat) : st := jo_or (w_j (h k)).
Lemma at_start : jo_px (w_j (h 0)) = p0 /\ origin_at 0 = s0.
Proof. destruct (hi_start _ _ _ _ H) as (_ & _ & (p & o & Ip & Io & _ & E)). unfold origin_at. rewrite E. cbn in *. auto. Qed.
Lemma proxy_moves k : k < M -> proxy_at (S k) = proxy_at k \/ moves cd1 (proxy_at k) (proxy_at (S k)).
Proof.
  intros K. unfold proxy_at. destruct (hi_step _ _ _ _ H k K) as [e k' _ _ _|j' S1]; [left; reflexivity|]. destruct S1; [destruct H0|exact (pstep_moves _ _ _ _ H0)|left; reflexivity|left; reflexivity].
Qed.
Lemma origin_moves k : k < M -> origin_at (S k) = origin_at k \/ moves cd2 (origin_at k) (origin_at (S k)).
Proof.
  intros K. unfold origin_at. destruct (hi_step _ _ _ _ H k K) as [e k' _ _ _|j' S1]; [left; reflexivity|]. destruct S1; [destruct H0|left; reflexivity|left; reflexivity|right]. apply sized_is in H0. destruct H0; [apply MSide; assumption|eapply MAnswer; eassumption].
Qed.
(** IV1258 *)
Theorem job_answer : (forall k i e, k < M -> nth_error (s_resp (proxy_at k)) i = None -> nth_error (s_resp (proxy_at (S k))) i = Some e -> handed (proxy_at (S k)) = true /\ jobs proxy_at (S k) = S (e_no e)) /\
  forall k i e, k < M -> nth_error (s_resp (origin_at k)) i = None -> nth_error (s_resp (origin_at (S k))) i = Some e -> handed (origin_at (S k)) = true /\ jobs origin_at (S k) = S (e_no e).
Proof.
  destruct at_start as (S1 & S2). split; intros k i e K N I.
  - destruct (job_added cd1 proxy_at M ltac:(unfold proxy_at; rewrite S1; reflexivity) proxy_moves k i e K N I) as (A & B & _). auto.
  - destruct (job_added cd2 origin_at M S2 origin_moves k i e K N I) as (A & B & _). auto.
Qed.
Lemma proxy_prun k : k <= M -> prun cd1 (ReqLineStep.zs hostv) (jo_px (w_j (h k))).
Proof.
  induction k as [|k IH]; intros K; [rewrite (proj1 at_start); constructor|]. specialize (IH ltac:(lia)). destruct (hi_step _ _ _ _ H k ltac:(lia)) as [e k' _ _ _|j' S1]; [exact IH|]. destruct S1; [destruct H0|exact (PRS _ _ _ _ IH H0)|exact IH|exact IH].
Qed.
Lemma new_ask n cs t sr n' cs' t' sr' u m a : pstep cd1 (ReqLineStep.zs hostv) (P n cs t sr) (P n' cs' t' sr') -> prun cd1 (ReqLineStep.zs hostv) (P n cs t sr) ->
  on_conn (P n cs t sr) u None (fun v => nth_error (u_att v) m) = None -> on_conn (P n' cs' t' sr') u None (fun v => nth_error (u_att v) m) = Some a -> n' = n /\ Awaits n (a_no a).
Proof.
  intros S R N I. pose proof (iv_tx _ _ (px_inv _ _ _ R)) as Tx. unfold on_conn in *. cbn [p_cs p_tx p_n] in *.
  assert (Same : forall k v v', nth_error cs k = Some v -> u_att v' = u_att v -> match nth_error (setn k v' cs) u with Some w => nth_error (u_att w) m | None => None end = Some a -> False).
  { intros k v v' E Q I'. destruct (Nat.eq_dec u k) as [->|Ne]; [rewrite (setn_at _ _ _ _ E), Q in I'; rewrite E in N; congruence|rewrite setn_off in I' by exact Ne; congruence]. }
  assert (New : forall w no x, nth_error (u_att w) m = None -> nth_error (u_att (asks w no x)) m = Some a -> a_no a = no).
  { intros w no x N1 I1. apply nth_error_None in N1. cbn [asks u_att] in I1. rewrite nth_error_app2 in I1 by exact N1. destruct (m - length (u_att w)) as [|z]; [injection I1 as <-; reflexivity|destruct z; discriminate I1]. }
  inversion S; subst; try congruence; try (exfalso; eapply Same; [eassumption| |exact I]; reflexivity).
  - split; [reflexivity|]. destruct (Tx _ eq_refl) as (_ & _ & _ & Aw). cbn in Aw. destruct (Nat.lt_ge_cases u (length cs)) as [L|L]; [exfalso; rewrite nth_error_app1 in I by exact L; discriminate (eq_trans (eq_sym N) I)|]. rewrite nth_error_app2 in I by exact L. destruct (u - length cs) as [|z]; [|destruct z; discriminate I]. cbn [nth_error] in I. rewrite (New uc0 _ _ ltac:(destruct m; reflexivity) I). exact Aw.
  - split; [reflexivity|]. destruct (Tx _ eq_refl) as (_ & _ & _ & Aw). cbn in Aw. match goal with E : nth_error cs ?k = Some ?v |- _ => destruct (Nat.eq_dec u k) as [->|Ne]; [rewrite (setn_at _ _ _ _ E) in I; rewrite E in N; rewrite (New _ _ _ N I); exact Aw|exfalso; rewrite setn_off in I by exact Ne; discriminate (eq_trans (eq_sym N) I)] end.
Qed.
(** IV1259 *)
Theorem job_sent k u j i : k < M -> sent_for (jo_px (w_j (h k))) u j = None -> sent_for (jo_px (w_j (h (S k)))) u j = Some i -> handed (proxy_at (S k)) = true /\ jobs proxy_at (S k) = S i.
Proof.
  intros K N I. pose proof (proxy_prun k ltac:(lia)) as R. destruct at_start as (S1 & _).
  assert (St : jo_px (w_j (h (S k))) = jo_px (w_j (h k)) \/ pstep cd1 (ReqLineStep.zs hostv) (jo_px (w_j (h k))) (jo_px (w_j (h (S k))))) by (destruct (hi_step _ _ _ _ H k K) as [e k' _ _ _|j' S2]; [left; reflexivity|]; destruct S2; [destruct H0|right; exact H0|left; reflexivity|left; reflexivity]).
  destruct St as [Q|S2]; [rewrite Q in I; congruence|].
  assert (Aw : proxy_at (S k) = proxy_at k /\ Awaits (proxy_at k) i).
  { unfold proxy_at. unfold sent_for, on_conn in N, I. destruct (jo_px (w_j (h k))) as [n cs t sr], (jo_px (w_j (h (S k)))) as [n' cs' t' sr']. cbn [p_cs] in *.
    destruct (nth_error cs' u) as [v'|] eqn:E'; [|discriminate I]. destruct (nth_error (u_att v') j) as [a|] eqn:Ea; [|discriminate I]. injection I as <-.
    refine (new_ask _ _ _ _ _ _ _ _ u j a S2 R _ _); unfold on_conn; cbn [p_cs]; [|rewrite E'; exact Ea]. destruct (nth_error cs u) as [v|]; [|reflexivity]. destruct (nth_error (u_att v) j); [discriminate N|reflexivity]. }
  destruct Aw as (Q & (o & Eo & _ & _ & Ho & Nw)). assert (Hd : handed (proxy_at (S k)) = true) by (rewrite Q; unfold handed; rewrite Eo; exact Ho). split; [exact Hd|].
  rewrite <- Nw, <- Q. apply (job_now cd1 proxy_at M ltac:(unfold proxy_at; rewrite S1; reflexivity) proxy_moves); [lia|exact Hd].
Qed.
End WHOLE.
