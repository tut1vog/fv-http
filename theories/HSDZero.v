(** * HSD-III-B B01–B04: an [Idled] entry is a wait on which nothing came

    HSD-F07 asked how [ServerIdled], which goes by the log, stands to the
    precise rule on no octet at all ([HSDInterp.ZeroWait]).  The log does
    not tell blank input from none; but on an HF connection the input of
    the server is the beginning of what the client wrote, and the client
    writes only requests of the strict grammar, none of which begins with
    an empty line.  So the two never come apart, at the first entry or at
    any later one.

    - [head_crlf], [texts_rest], [texts_no_crlf]: no request of the strict
      grammar, and so no rest of the client's octets at a request
      boundary, begins with CR LF.
    - [take_at_boundary] (B03–B04): what the server has not read when it
      takes entry [j] is what follows the client's first [j] requests,
      at a persistent connection too ([HFConn.conn_split],
      [HFSeq.sequence_boundary]).
    - [idled_nothing] (B01–B02): at every [Idled] entry of every run,
      nothing at all is unread.  [idled_zero_wait]: every [Idled] entry
      is a [ZeroWait].
    - [zero_idled_iff], [admit_idled_iff]: [ServerIdled] and [ZRule
      ZNone] let in the same runs, so the strict server of HSD-III-A is the
      precise one ([S₂]) and not a stronger rule.
    - [idled_taken]: an [Idled] entry of the log was taken by an event
      of the run.

    What is not shown here, and is left to B05–B10: a run in which the
    client writes blank lines (outside HF's clients), and the point of
    judgement put at [XsAnswer] instead of at the [XsTake]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFXRun HSDInterp.
Import ListNotations. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** No strict request begins with an empty line *)
Lemma head_crlf x rl fs x1 : ~ Head strict (CR :: LF :: x) rl fs x1.
Proof.
  intros H. inversion H as [? ? ? ? ? K|? c ? ? ? ? E L _]; subst; try discriminate.
  inversion L as [m t v _ _ _ E1|]; subst; [|discriminate]. cbn in E. injection E as E _. destruct m; discriminate E.
Qed.
Lemma req_crlf x q r c : ~ Req strict (CR :: LF :: x) q r c.
Proof. intros R. inversion R; subst. exact (head_crlf _ _ _ _ H). Qed.
Lemma octets_crlf u q c w : ReqOctets strict u q c -> ~ exists r, u ++ r = CR :: LF :: w.
Proof. intros (_ & R) (r & E). pose proof (R r) as R'. rewrite E in R'. exact (req_crlf _ _ _ _ R'). Qed.

Lemma octets_split u1 u2 q1 q2 c1 c2 v1 v2 : ReqOctets strict u1 q1 c1 -> ReqOctets strict u2 q2 c2 -> u1 ++ v1 = u2 ++ v2 -> u1 = u2 /\ v1 = v2.
Proof.
  intros [_ R1] [_ R2] E. pose proof (R1 v1) as X1. pose proof (R2 v2) as X2. rewrite E in X1.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ X1 X2) as [Ev _]. subst v2. apply app_inv_tail in E. split; [exact E|reflexivity].
Qed.
Lemma texts_rest qs v i u w : Texts qs v -> Texts (firstn i qs) u -> v = u ++ w -> Texts (skipn i qs) w.
Proof.
  intros T. revert i u w. induction T as [|q u0 c qs v U T IH]; intros i u w Tu E.
  - destruct i; cbn in Tu |- *; inversion Tu; subst; [symmetry in E; apply app_eq_nil in E as [_ ->]; constructor|].
    symmetry in E; apply app_eq_nil in E as [_ ->]; constructor.
  - destruct i as [|i]; cbn in Tu |- *.
    + inversion Tu; subst. cbn in E. rewrite <- E. exact (X_cons _ _ _ _ _ U T).
    + inversion Tu as [|q' u1 c1 qs' v1 U1 T1]; subst. rewrite <- app_assoc in E.
      destruct (octets_split _ _ _ _ _ _ _ _ U U1 E) as (<- & Ev). exact (IH _ _ _ T1 Ev).
Qed.
Lemma texts_no_crlf qs v w : Texts qs v -> v <> CR :: LF :: w.
Proof. intros T E. destruct T as [|q u c qs v U _]; [discriminate E|]. exact (octets_crlf _ _ _ _ U (ex_intro _ v E)). Qed.

(** Blank and not empty: an empty line comes first. *)
Lemma blank_crlf_head y : blank y = true -> y <> [] -> exists w, y = CR :: LF :: w.
Proof.
  intros B N. destruct y as [|a [|b w]]; [contradiction|discriminate B|]. cbn [blank] in B.
  apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [Ba Bb]. apply byte_eqb_eq in Ba, Bb. subst. exists w. reflexivity.
Qed.

(** ** B03–B04: where entry [j] is taken *)
Lemma take_parts c d t b k j en a e md w : XRun c d t b -> nth_error t k = Some (XsTake j en a e md w) ->
  let s0 := snd (replay (firstn k t)) in let b1 := replay (firstn (S k) t) in
  s_mode s0 = Reading -> JRun c d jfresh b1 /\ s_all (snd b1) = s_all s0 /\ s_log (snd b1) = s_log s0 ++ [en] /\ j = len (s_log s0) /\
  Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s0) (s_log s0) Reading (s_in s0).
Proof.
  intros X N s0 b1 Md. destruct (run_before _ _ _ _ _ _ X N) as (X0 & S1). pose proof (XR_step _ _ _ _ _ _ X0 S1) as X1.
  pose proof (xrun_state _ _ _ _ X1) as E1. destruct (xstep_parts _ _ _ _ _ S1) as (_ & Eb & F).
  split; [exact (xrun_jrun _ _ _ _ X1)|]. unfold b1. rewrite Eb. cbn [xapply snd]. unfold xapply. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact (proj1 F)|].
  pose proof (server_log _ _ (run_server _ _ _ X0)) as Q. fold s0 in Q. rewrite Md in Q. exact Q.
Qed.

Theorem take_at_boundary c d t b k j en a e md w : XRun c d t b -> nth_error t k = Some (XsTake j en a e md w) ->
  s_mode (snd (replay (firstn k t))) = Reading ->
  exists u qs, s_all (snd (replay (firstn k t))) = u ++ s_in (snd (replay (firstn k t))) /\ Texts (firstn j qs) u /\
    exists b', Texts qs (u ++ s_in (snd (replay (firstn k t))) ++ b').
Proof.
  intros X N Md. destruct (take_parts _ _ _ _ _ _ _ _ _ _ _ X N Md) as (J & Ea & El & Ej & Q).
  set (s0 := snd (replay (firstn k t))) in *. destruct (replay (firstn (S k) t)) as [k1 s1] eqn:B1. cbn [snd] in Ea, El.
  assert (Nj : nth_error (s_log s1) j = Some en) by (rewrite El, Ej, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (conn_split _ _ _ _ _ _ J Nj) as (u & y & Ey & Tu & Qy & _).
  assert (Fj : firstn j (s_log s1) = s_log s0) by (rewrite El, Ej, firstn_app, Nat.sub_diag, firstn_all; cbn; apply app_nil_r).
  rewrite Fj, Ea in Qy. assert (Ly : y = s_in s0) by (eapply sequence_boundary; [exact Qy|exact Q|reflexivity]).
  subst y. exists u, (c_sent k1). split; [rewrite <- Ea; exact Ey|]. split; [exact Tu|].
  destruct (conn_ends _ _ _ _ J) as (R1 & _ & (b' & Bo) & _). exists (b' ++ c_left k1).
  pose proof (client_texts _ _ R1) as T. rewrite Bo, Ey, <- !app_assoc in T. exact T.
Qed.

(** ** B01–B02: an [Idled] entry is a wait on which nothing came *)
Theorem idled_nothing c d t b k j m a e md w : XRun c d t b -> nth_error t k = Some (XsTake j (Idled m) a e md w) ->
  s_in (snd (replay (firstn k t))) = [].
Proof.
  intros X N. destruct (take_facts _ _ _ _ _ _ _ _ _ _ _ X N) as (_ & Md & Bl).
  destruct (take_at_boundary _ _ _ _ _ _ _ _ _ _ _ X N Md) as (u & qs & _ & Tu & b' & T).
  destruct (s_in _) as [|y0 y] eqn:Y; [reflexivity|exfalso].
  destruct (blank_crlf_head _ Bl ltac:(discriminate)) as (w' & Ew). rewrite Ew in T.
  pose proof (texts_rest _ _ _ _ _ T Tu eq_refl) as Tr. exact (texts_no_crlf _ _ _ Tr eq_refl).
Qed.

Corollary idled_zero_wait c d t b k j m a e md w : XRun c d t b -> nth_error t k = Some (XsTake j (Idled m) a e md w) -> ZeroWait t j.
Proof. intros X N. exists k, m, a, e, md, w. split; [exact N|exact (idled_nothing _ _ _ _ _ _ _ _ _ _ _ X N)]. Qed.

(** An [Idled] entry in the log was taken by an event of the run. *)
Lemma idled_taken c d t b j m : XRun c d t b -> nth_error (s_log (snd (replay t))) j = Some (Idled m) ->
  exists k a e md w, nth_error t k = Some (XsTake j (Idled m) a e md w).
Proof.
  intros X. induction X as [|t b e' b' X IH S1]; intros N; [cbn in N; destruct j; discriminate N|].
  pose proof (xrun_state _ _ _ _ X) as Eb. subst b. rewrite replay_snoc in N.
  destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F).
  destruct (Nat.lt_ge_cases j (len (s_log (snd (replay t))))) as [Lt|Ge].
  - assert (N0 : nth_error (s_log (snd (replay t))) j = Some (Idled m)).
    { destruct e'; cbn in N; try exact N; rewrite nth_error_app1 in N by exact Lt; exact N. }
    destruct (IH N0) as (k & a & e & md & w & Nk). exists k, a, e, md, w. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Nk.
  - destruct e'; cbn in N; try (exfalso; assert (nth_error (s_log (snd (replay t))) j = None) as Z by (apply nth_error_None; exact Ge); congruence).
    rename i into j0. cbn in F. destruct F as (Fj & _). rewrite nth_error_app2 in N by exact Ge.
    destruct (j - len (s_log (snd (replay t)))) as [|z] eqn:Z; [|destruct z; discriminate N]. injection N as ->.
    exists (len t), a, e, m0, due. rewrite nth_error_app2, Nat.sub_diag by lia. cbn. f_equal. f_equal. lia.
Qed.

Theorem zero_idled_iff c d t b : XRun c d t b -> (ServerIdled t <-> ZRule ZNone t).
Proof.
  intros X. split; [exact (idled_zero _ _ _ _ X)|]. intros Z n e' N ((* Answers_idle *) j & gs & w & m & -> & E).
  destruct (run_before _ _ _ _ _ _ X N) as (X0 & _). destruct (idled_taken _ _ _ _ _ _ X0 E) as (k & a & e & md & w' & Nk).
  apply (Z n _ j N). split; [exists gs, w; reflexivity|]. exact (idled_zero_wait _ _ _ _ _ _ _ _ _ _ _ X0 Nk).
Qed.
Corollary admit_idled_iff L cx c d t : Admit L Strict cx c d t <-> AdmitZ L ZNone cx c d t.
Proof.
  assert (X : forall B, Base L c d B -> XRun c d B (replay B)) by (intros B Bs; destruct L; [exact (proj1 (proj2 Bs))|exact (proj1 (proj2 (proj1 Bs)))]).
  split; [exact (admit_zero _ _ _ _ _ _)|]. intros (B & Z & C). split; [exact B|split; [|exact C]]. exact (proj2 (zero_idled_iff _ _ _ _ (X _ B)) Z).
Qed.
Corollary safe_idled_iff L cx : Safe L Strict cx <-> SafeZ L ZNone cx.
Proof. split; intros H c d t A; apply H; apply admit_idled_iff; exact A. Qed.
