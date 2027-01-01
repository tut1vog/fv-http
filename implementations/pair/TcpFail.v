(** * DELTA-D2-C2-A (file TcpFail): why an attempt failed, and whether another
      follows (D2-33, DELTA-O77)

    [NgxProxy.PRetry] asks if an octet of the request was written.  The source
    asks for [u->request_sent], which is set before the first call to write,
    for the kind of the failure, and, before both, if the client is known to
    be gone (ngx_http_upstream_next, 4691).  The state of [TcpWorld] has these
    three, and here it is said that it decides by them and by nothing else.

    - [next_rule]: an attempt that ends before a whole head, with a cause, is
      followed by another exactly if [decide] says so, and only if nginx has
      not found its client gone;
    - [decide_is]: that is: the connection was from the cache, its end was
      found (not a timeout, not a bad head), and no call to write was made or
      the method is not POST, LOCK, PATCH;
    - [again_iff]: the whole condition: these three, and nginx has not found its
      client gone, which [decide] does not ask;
    - [retry_gate]: of the retries of [phist_o], those with such a cause are
      there, and only those.  So the older model is wider by just this;
    - [unsent_put]: with no call, no octet was written.  The other direction
      fails ([TcpTwo]): this is the difference between the two rules;
    - [log_book]: the ends of the book of D2-B and the notes are the same, one
      for one: each attempt that ended has its cause on record;
    - [log_true]: and what [Found] asks for the cause was so when the note was
      made.  For a timer and a bad head that is less than the cause itself, and
      for [Itself] it is nothing: see [TcpWorld.Found];
    - [again_note], [own_note], [timed_note], [eof_note]: what the notes say.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From DMJoint Require ReqMade.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.


(** ** The decision *)
Theorem decide_is ca sent o q : decide ca sent o q = true <-> ca = true /\ (exists z, q = Stopped z) /\ (sent = false \/ o = false).
Proof.
  unfold decide. destruct q as [z|t| |]; cbn [kind].
  - rewrite default_again. split; [intros (A & _ & B); eauto|intros (A & _ & B); auto].
  - rewrite default_again. split; [intros (_ & A & _); discriminate A|intros (_ & (z & A) & _); discriminate A].
  - rewrite default_again. split; [intros (_ & A & _); discriminate A|intros (_ & (z & A) & _); discriminate A].
  - split; [discriminate|intros (_ & (z & A) & _); discriminate A].
Qed.
Theorem next_rule l k c x ca f q m : Why l k c x f (Some q) -> X.t_ph x = X.THead c ca -> X.method_of (side_o (l_w l) k) m ->
  f = (if decide ca (l_sent l k) (once_b m) q then FAgain else FOwn) /\ l_saw l k = false /\ Found l k c x q.
Proof.
  intros W P M. inversion W; subst; try congruence.
  - assert (ca0 = ca) as -> by congruence. match goal with H : forall m, _ -> decide _ _ _ _ = false |- _ => rewrite (H _ M) end. auto.
  - assert (ca0 = ca) as -> by congruence. assert (m0 = m) as ->; [|match goal with H : decide _ _ _ _ = true |- _ => rewrite H end; auto].
    match goal with H : X.method_of _ m0 |- _ => revert H M end. unfold X.method_of, NgxOrigin.holds. intros (o & E & (l0 & L & ->)) (o' & E' & (l1 & L' & ->)). assert (o' = o) as -> by congruence. now rewrite (DMJoint.ReqMade.shown_one _ _ _ L L').
Qed.

(** The whole condition, in one place.  [decide_is] alone leaves out [l_saw]. *)
Theorem again_iff l k c x ca f q m : Why l k c x f q -> X.t_ph x = X.THead c ca -> X.method_of (side_o (l_w l) k) m ->
  (f = FAgain <-> ca = true /\ (exists z, q = Some (Stopped z)) /\ l_saw l k = false /\ (l_sent l k = false \/ ~ X.once m)).
Proof.
  intros W P M. split.
  - intros ->. destruct q as [q|]; [|inversion W]. destruct (next_rule _ _ _ _ _ _ _ _ W P M) as (D & Sa & _). destruct (decide ca (l_sent l k) (once_b m) q) eqn:E; [|discriminate D].
    apply decide_is in E as (A & (z & ->) & B). split; [exact A|]. split; [eauto|]. split; [exact Sa|]. destruct B as [B|B]; [auto|right; apply once_not; exact B].
  - intros (-> & (z & ->) & _ & B). destruct (next_rule _ _ _ _ _ _ _ _ W P M) as (D & _). rewrite D. replace (decide true (l_sent l k) (once_b m) (Stopped z)) with true; [reflexivity|].
    symmetry. apply decide_is. split; [reflexivity|]. split; [eauto|]. destruct B as [B|B]; [auto|right; apply once_not; exact B].
Qed.

(** ** What was written, and the flag *)
Lemma put_kept cd host p p' x x' c : Y.pbody cd host p p' -> X.p_tx p = Some x -> X.p_tx p' = Some x' -> X.tx_on (Some x) = Some c -> X.tx_on (Some x') <> None ->
  X.t_put x' = X.t_put x \/ exists u u', nth_error (X.p_cs p) c = Some u /\ nth_error (X.p_cs p') c = Some u' /\ len (X.u_wire u) < len (X.u_wire u').
Proof.
  intros S E E' T N. revert E E'. destruct S as [[s1 s2 S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 k ca u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p0 k ca u _ _ _|n n' cs sr no x1 p0 _ _] _|n' _ ->]; cbn [X.p_tx X.p_cs]; intros E E'; try discriminate; try (left; congruence).
  - revert E E'. destruct S; intros E E'; cbn [X.p_tx X.p_cs] in *; try discriminate; try (left; congruence); try (injection E as <-; injection E' as <-; left; reflexivity); try (injection E' as <-; contradiction N; reflexivity).
    (* written *) injection E as <-. injection E' as <-. right. cbn in H, T. assert (k = c) as -> by congruence. exists u. eexists. split; [assumption|]. split; [eapply XF.setn_at; eassumption|]. cbn [X.u_wire]. rewrite length_app. destruct y; [contradiction|cbn; lia].
  - injection E as <-. injection E' as <-. left. reflexivity.
Qed.
Lemma put_new cd host p p' x' : Y.pbody cd host p p' -> X.tx_on (X.p_tx p) = None -> X.p_tx p' = Some x' -> X.tx_on (Some x') <> None -> X.t_put x' = 0.
Proof.
  intros S T E' N. revert T E'. destruct S as [[s1 s2 S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 k ca u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p0 k ca u _ _ _|n n' cs sr no x1 p0 _ _] _|n' _ ->]; cbn [X.p_tx X.p_cs]; intros T E'; try discriminate; try congruence.
  revert T E'. destruct S; intros T E'; cbn [X.p_tx X.p_cs] in *; try discriminate; try congruence; try (injection E' as <-; cbn in *; congruence).
Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).

Definition Unsent (l : lworld) : Prop := forall k x c, tx_of (l_w l) k = Some x -> X.tx_on (Some x) = Some c -> l_sent l k = false -> X.t_put x = 0.
Lemma unsent_step l l' : Lstep l l' -> Unsent l -> Unsent l'.
Proof.
  intros S U k x c E T Se. destruct S as [i s d _|i _|j d _ _ _ _|j _ _ _|w' N S _ _]; cbn [l_w l_sent] in *; try (exact (U _ _ _ E T Se)).
  - destruct (Nat.eq_dec k j) as [->|Nj]; [rewrite put_at in Se; discriminate Se|rewrite put_off in Se by exact Nj; exact (U _ _ _ E T Se)].
  - unfold sent_next in Se. rewrite E, T in Se. destruct (X.tx_on (tx_of (l_w l) k)) as [c0|] eqn:T0.
    + apply orb_false_iff in Se as (Se & Gr). apply Nat.ltb_ge in Gr. destruct (tx_of (l_w l) k) as [x0|] eqn:E0; [|discriminate T0]. pose proof (U _ _ _ E0 T0 Se) as Z.
      destruct S as [j e ev _ _ _ _|j p' S _ _ _|d u o' _ _ _]; try (unfold tx_of in E, E0; cbn [o_px] in *; congruence).
      destruct (Nat.eq_dec k j) as [->|Nj]; [|unfold tx_of in E, E0; cbn [o_px] in E; rewrite after_off in E by exact Nj; congruence]. unfold tx_of in E, E0. cbn [o_px] in E. rewrite after_at in E. cbn [q_tx] in E.
      destruct (put_kept _ _ _ _ _ _ _ S E0 E T0 ltac:(congruence)) as [Q|(u & u' & A & B & L)]; [congruence|exfalso]. cbn [wrote] in Gr. unfold con_o in Gr. cbn [o_px after m_cs as_one X.p_cs] in *. rewrite A, B in Gr. lia.
    + destruct S as [j e ev _ _ _ _|j p' S _ _ _|d u o' _ _ _]; try (unfold tx_of in E, T0; cbn [o_px] in *; congruence).
      destruct (Nat.eq_dec k j) as [->|Nj]; [|unfold tx_of in E, T0; cbn [o_px] in E; rewrite after_off in E by exact Nj; congruence]. unfold tx_of in E. cbn [o_px] in E. rewrite after_at in E. exact (put_new _ _ _ _ _ S T0 E ltac:(congruence)).
Qed.
Lemma unsent_start l : lstart l -> Unsent l.
Proof. intros [[_ A _] _ _ _ _ _] k x c E. unfold tx_of in E. rewrite A in E. discriminate E. Qed.
Theorem unsent_put h M n k x c : Lhist h M -> n <= M -> tx_of (l_w (h n)) k = Some x -> X.tx_on (Some x) = Some c -> l_sent (h n) k = false -> X.t_put x = 0.
Proof. intros H L. exact (Hist.hist_all _ _ Unsent h M unsent_start (fun a b J S => unsent_step a b S J) H n L k x c). Qed.

(** ** Which retries of the older model are there *)
Lemma ends_who w w' k c : Step w w' -> Ends w w' k c -> exists p', Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p' /\ w' = OWorld (o_ev w) (after (o_px w) k p') (o_or w) /\ X.tx_on (X.p_tx p') = None /\ as_one (after (o_px w) k p') k = p'.
Proof.
  intros S (T & T'). unfold tx_of in T, T'. destruct S as [j e ev _ _ _ _|j p' S _ _ _|d u o' _ _ _]; cbn [o_px] in T'; try congruence.
  destruct (Nat.eq_dec k j) as [->|Nj]; [|rewrite after_off in T' by exact Nj; congruence]. exists p'. split; [exact S|]. split; [reflexivity|]. rewrite after_at in T'. split; [exact T'|]. unfold as_one. rewrite after_at. destruct p'; reflexivity.
Qed.
Lemma again_who w w' k c : Step w w' -> Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FAgain ->
  exists x u, tx_of w k = Some x /\ X.t_ph x = X.THead c true /\ con_o w c = Some u /\ (exists m, X.method_of (side_o w k) m /\ (X.t_put x = 0 \/ once_b m = false)) /\
  w' = OWorld (o_ev w) (after (o_px w) k (X.P (side_o w k) (X.setn c (X.closed u) (m_cs (o_px w))) (Some (X.Tx (X.t_no x) (X.t_text x) 0 X.TWait)) (q_src (m_cl (o_px w) k)))) (o_or w).
Proof.
  intros S En F. destruct (ends_who _ _ _ _ S En) as (p' & P & -> & T' & A). cbn [o_px] in F. rewrite A in F. destruct En as (T & _). unfold tx_of in *. unfold fate_of in F. cbn [as_one X.p_tx] in F. destruct (q_tx (m_cl (o_px w) k)) as [x|] eqn:E; [|discriminate F].
  destruct (X.p_tx p') as [x'|] eqn:E'.
  - destruct (X.t_ph x') eqn:Ph'; try (cbn in T'; rewrite Ph' in T'; discriminate T').
    destruct (retry_only _ _ _ _ c x' P ltac:(cbn [as_one X.p_tx]; rewrite E; exact T) E' Ph') as (n & cs & no & t & p & sr & u & Q & Q' & U & (m & st & Me & Se & De)). unfold as_one in Q. rewrite E in Q. injection Q as Qn Qc Qx Qs. subst x n cs sr p'. exists (X.Tx no t p (X.THead c true)), u. cbn [X.t_ph X.t_no X.t_text X.t_put]. unfold con_o, side_o. do 3 (split; [auto|]). split; [|reflexivity]. exists m. split; [exact Me|]. apply default_again in De as (_ & _ & [->|De]); [left; destruct p; [reflexivity|discriminate (Se ltac:(lia))]|auto].
  - exfalso. destruct (X.t_ph x); try discriminate F; try (destruct (D.s_shut (X.p_n (as_one (o_px w) k))); discriminate F). destruct (D.s_shut (X.p_n (as_one (o_px w) k))); [discriminate F|]. destruct (last_ended (X.p_cs p') c); discriminate F.
Qed.
Theorem retry_gate l w' k c x : Fit l -> Step (l_w l) w' -> Ends (l_w l) w' k c -> fate_of (as_one (o_px (l_w l)) k) (as_one (o_px w') k) c = FAgain -> tx_of (l_w l) k = Some x ->
  (exists l', Lstep l l' /\ l_w l' = w') <-> l_saw l k = false /\ (exists z, Found l k c x (Stopped z)) /\ (exists m, X.method_of (side_o (l_w l) k) m /\ (l_sent l k = false \/ ~ X.once m)).
Proof.
  intros Fi S En F E. pose proof (again_who _ _ _ _ S En F) as (x0 & u & E0 & Ph & U & _ & Ew). assert (x0 = x) as -> by congruence. split.
  - intros (l' & S' & E'). assert (Ne : l_w l' <> l_w l) by (rewrite E'; destruct En as (A & B); congruence). destruct S' as [i s d _|i _|j d _ _ _ _|j _ _ _|w1 N S1 La No]; try (contradiction Ne; reflexivity). cbn [l_w] in E'. subst w1.
    destruct No as [Nn _|k1 c1 x1 f q T1 En1 -> W|i r Nn _ _]; [destruct (Nn _ _ En)| |destruct (Nn _ _ En)]. assert (k1 = k) as ->.
    { destruct (Nat.eq_dec k1 k) as [|Nk]; [assumption|]. destruct En1 as (A & B). rewrite Ew in B. unfold tx_of in A, B. cbn [o_px] in B. rewrite after_off in B by exact Nk. congruence. }
    assert (c1 = c) as -> by (destruct En, En1; congruence). assert (x1 = x) as -> by congruence. rewrite F in W. inversion W as [| | | |ca q0 m P1 Fo Sa Me De|]; subst. apply decide_is in De as (_ & (z & ->) & De). split; [exact Sa|]. split; [eauto|]. exists m. split; [exact Me|]. destruct De as [De|De]; [auto|right; now apply once_not].
  - intros (Sa & (z & Fo) & (m & Me & Se)).
    assert (Cs : forall d, con_o w' d = if d =? c then Some (X.closed u) else con_o (l_w l) d).
    { intros d. rewrite Ew. unfold con_o. cbn [o_px after m_cs X.p_cs]. destruct (Nat.eqb_spec d c) as [->|Nd]; [exact (XF.setn_at _ _ _ _ U)|apply XF.setn_off; exact Nd]. }
    assert (Ss : forall j, side_o w' j = side_o (l_w l) j).
    { intros j. rewrite Ew. unfold side_o. cbn [o_px]. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite after_at|rewrite after_off by exact Nj]; reflexivity. }
    assert (Wr : forall i s, wrote w' i s = wrote (l_w l) i s /\ took w' i s = took (l_w l) i s).
    { intros [j|d] []; cbn [wrote took]; rewrite ?Ss; try (split; reflexivity); try (rewrite Ew; split; reflexivity). rewrite Cs. destruct (Nat.eqb_spec d c) as [->|]; [rewrite U|]; split; reflexivity. }
    assert (Bk : forall i, back w' i = back (l_w l) i) by (intros [j|d]; cbn [back]; [apply Ss|rewrite Ew; reflexivity]).
    eexists. split; [apply (LsDo _ _ _ _ l w' [NtEnd c (pred (asked_on (m_cs (o_px (l_w l))) c)) k (X.t_no x) FAgain (Some (Stopped z))] S)|reflexivity].
    + split.
      * intros i s. rewrite (proj2 (Wr i s)). apply (fi_read _ Fi).
      * intros i s. left. apply Wr.
      * intros j. left. rewrite Ew. reflexivity.
      * intros i A B. rewrite Bk in B. congruence.
      * intros j Sj. unfold Leaving. rewrite Ss. assert (Nj : j <> k) by congruence. split; [left; rewrite Ew; unfold tx_of; cbn [o_px]; now rewrite after_off by exact Nj|]. split; [reflexivity|]. intros d _. apply Wr.
    + refine (NsEnd _ _ k c x FAgain _ E En (eq_sym F) _). refine (WhAgain _ _ _ _ true _ m Ph Fo Sa Me _). apply decide_is. split; [reflexivity|]. split; [eauto|]. destruct Se as [Se|Se]; [auto|right; now apply once_not].
Qed.

(** ** The notes *)
Definition Noted (l : lworld) : Prop := exists L T, trun cd1 (zs hostv) (o_px (l_w l)) L T /\ forall c j k m f, In (End c j k m f) T <-> exists q, In (NtEnd c j k m f q) (l_log l).
Lemma ends_tries w w' k c : Step w w' -> Ends w w' k c -> tries k (as_one (o_px w) k) (as_one (o_px w') k) = [End c (pred (asked_on (m_cs (o_px w)) c)) k (no_of (tx_of w k)) (fate_of (as_one (o_px w) k) (as_one (o_px w') k) c)].
Proof. intros _ (T & T'). unfold tries, tx_of in *. cbn [as_one X.p_tx X.p_cs]. now rewrite T, T'. Qed.
Lemma noted_step l l' : Lstep l l' -> Noted l -> Noted l'.
Proof.
  intros S (L & T & R & I). destruct S as [i s d _|i _|j d _ _ _ _|j _ _ _|w' N S _ No]; try (exists L, T; split; [exact R|exact I]).
  assert (Cl : forall m (A : list entry) (B : list note), (forall c j k i f, In (End c j k i f) A <-> exists q, In (NtEnd c j k i f q) B) -> forall L', trun cd1 (zs hostv) m L' (T ++ A) -> o_px w' = m -> Noted (LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ B))).
  { intros m A B Q L' R' <-. exists L', (T ++ A). split; [exact R'|]. intros c j k i f. cbn [l_log]. rewrite in_app_iff, I, Q. split; [intros [(q & J)|(q & J)]; exists q; apply in_or_app; auto|intros (q & J); apply in_app_or in J as [J|J]; eauto]. }
  assert (Em : forall B, (forall c j k i f q, ~ In (NtEnd c j k i f q) B) -> forall c j k i f, In (End c j k i f) [] <-> exists q, In (NtEnd c j k i f q) B) by (intros B Q c j k i f; split; [intros []|intros (q & J); destruct (Q _ _ _ _ _ _ J)]).
  destruct S as [k e ev C Rd E O|k p' S Al Cv Cu|c u o' U S Cv]; cbn [o_px] in *.
  - refine (Cl _ [] N _ L _ eq_refl); [|rewrite app_nil_r; exact R]. apply Em. destruct No as [_ _|k0 c0 x f q T1 (A & B) _ _|i r _ _ _]; [intros ? ? ? ? ? ? []| |intros ? ? ? ? ? ? [J|[]]; discriminate J]. unfold tx_of in A, B. cbn [o_px] in B. congruence.
  - assert (Aa : as_one (after (o_px (l_w l)) k p') k = p') by (unfold as_one; rewrite after_at; destruct p'; reflexivity).
    refine (Cl _ (tries k (as_one (o_px (l_w l)) k) p') N _ _ (TRS _ _ _ _ _ _ _ R S Al) eq_refl).
    assert (Nt : (forall c, ~ Ends (l_w l) (OWorld (o_ev (l_w l)) (after (o_px (l_w l)) k p') (o_or (l_w l))) k c) -> forall c j k0 i f, ~ In (End c j k0 i f) (tries k (as_one (o_px (l_w l)) k) p')).
    { intros Q c j k0 i f. unfold tries. cbn [as_one X.p_tx X.p_cs]. destruct (X.tx_on (q_tx (m_cl (o_px (l_w l)) k))) as [c0|] eqn:T0, (X.tx_on (X.p_tx p')) as [c1|] eqn:T1; try (exact (fun H => H)); [|intros [J|[]]; discriminate J]. destruct (Q c0). split; [exact T0|]. unfold tx_of. cbn [o_px]. rewrite after_at. exact T1. }
    destruct No as [Nn _|k0 c0 x f q T1 En -> W|i r Nn _ _].
    + intros c j k0 i f. split; [intros J; destruct (Nt (fun c => Nn k c) _ _ _ _ _ J)|intros (q & [])].
    + assert (k0 = k) as -> by (destruct (Nat.eq_dec k0 k) as [|Nk]; [assumption|]; destruct En as (A & B); unfold tx_of in A, B; cbn [o_px] in B; rewrite after_off in B by exact Nk; congruence).
      pose proof (ends_tries _ _ _ _ (OwPool _ _ _ _ _ k p' S Al Cv Cu) En) as Q. cbn [o_px] in *. rewrite Aa in *. rewrite Q, T1. cbn [no_of]. intros c j k0 i f. split; [intros [J|[]]; injection J as <- <- <- <- <-; exists q; left; reflexivity|intros (q0 & [J|[]]); injection J as <- <- <- <- <- _; left; reflexivity].
    + intros c j k0 i0 f. split; [intros J; destruct (Nt (fun c => Nn k c) _ _ _ _ _ J)|intros (q & [J|[]]); discriminate J].
  - refine (Cl _ [] N _ L _ eq_refl); [|rewrite app_nil_r; exact R]. apply Em. destruct No as [_ _|k0 c0 x f q T1 (A & B) _ _|i r _ _ _]; [intros ? ? ? ? ? ? []| |intros ? ? ? ? ? ? [J|[]]; discriminate J]. unfold tx_of in A, B. cbn [o_px] in B. congruence.
Qed.
Theorem log_book h M n : Lhist h M -> n <= M -> Noted (h n).
Proof.
  intros H L. refine (Hist.hist_all _ _ Noted h M _ (fun a b J S => noted_step a b S J) H n L). intros l [[_ A _] _ _ _ _ B]. exists [], []. rewrite A, B. split; [constructor|]. intros c j k m f. split; [intros []|intros (q & [])].
Qed.

(** Each note was true at the step that made it. *)
Definition True_at (l l' : lworld) (a : note) : Prop := match a with
  | NtEnd c j k m f q => exists x, tx_of (l_w l) k = Some x /\ X.t_no x = m /\ j = pred (asked_on (m_cs (o_px (l_w l))) c) /\ Ends (l_w l) (l_w l') k c /\ f = fate_of (as_one (o_px (l_w l)) k) (as_one (o_px (l_w l')) k) c /\ Why l k c x f q
  | NtShut i r => Shuts (l_w l) (l_w l') i /\ Shut_why l i r end.
Theorem log_true h M n a : Lhist h M -> n <= M -> In a (l_log (h n)) -> exists m, m < n /\ True_at (h m) (h (S m)) a.
Proof.
  intros H. induction n as [|n IH]; intros L I; [rewrite (ls_log _ (Hist.hi_start _ _ _ _ H)) in I; destruct I|].
  assert (Old : In a (l_log (h n)) -> exists m, m < S n /\ True_at (h m) (h (S m)) a) by (intros J; destruct (IH ltac:(lia) J) as (m & Lm & Q); exists m; split; [lia|exact Q]).
  pose proof (Hist.hi_step _ _ _ _ H n ltac:(lia)) as St. remember (h (S n)) as l' eqn:E'. destruct St as [i s d _|i _|j d _ _ _ _|j _ _ _|w' N S _ No]; cbn [l_log] in I; try (exact (Old I)).
  apply in_app_or in I as [I|I]; [exact (Old I)|]. exists n. split; [lia|]. rewrite <- E'. destruct No as [_ _|k c x f q T1 En Ef W|i r _ Sh Wy]; [destruct I|destruct I as [<-|[]]|destruct I as [<-|[]]]; cbn [True_at l_w]; [|auto]. exists x. auto 8.
Qed.

(** ** What they say *)
Section SAY.
Variables (h : nat -> lworld) (M n : nat).
Hypotheses (H : Lhist h M) (Ln : n <= M).
Corollary again_note c j k m q : In (NtEnd c j k m FAgain q) (l_log (h n)) -> exists i x z b, i < n /\ tx_of (l_w (h i)) k = Some x /\ q = Some (Stopped z) /\ X.t_ph x = X.THead c true /\ Found (h i) k c x (Stopped z) /\ l_saw (h i) k = false /\
  X.method_of (side_o (l_w (h i)) k) b /\ (X.once b -> l_sent (h i) k = false /\ X.t_put x = 0).
Proof.
  intros I. destruct (log_true _ _ _ _ H Ln I) as (i & Li & x & E & _ & _ & En & _ & W). inversion W as [| | | |ca q0 b P Fo Sa Me De|]; subst. apply decide_is in De as (-> & (z & ->) & De). exists i, x, z, b. do 7 (split; [auto|]). intros O.
  assert (Se : l_sent (h i) k = false) by (destruct De as [De|De]; [exact De|apply once_not in De; contradiction]). split; [exact Se|]. refine (unsent_put h M i k x c H ltac:(lia) E _ Se). cbn. now rewrite P.
Qed.
Corollary own_note c j k m q : In (NtEnd c j k m FOwn q) (l_log (h n)) -> exists i x ca y, i < n /\ tx_of (l_w (h i)) k = Some x /\ q = Some y /\ X.t_ph x = X.THead c ca /\ Found (h i) k c x y /\ l_saw (h i) k = false /\
  forall b z, X.method_of (side_o (l_w (h i)) k) b -> y = Stopped z -> ca = true -> l_sent (h i) k = true /\ X.once b.
Proof.
  intros I. destruct (log_true _ _ _ _ H Ln I) as (i & Li & x & E & _ & _ & En & _ & W). inversion W as [| | |ca q0 P Fo Sa De| |]; subst. exists i, x, ca, q0. do 6 (split; [auto|]). intros b z Me -> ->. specialize (De _ Me).
  assert (Q : ~ (l_sent (h i) k = false \/ once_b b = false)) by (intros Q; assert (X1 : decide true (l_sent (h i) k) (once_b b) (Stopped z) = true) by (apply decide_is; eauto); congruence).
  split; [destruct (l_sent (h i) k); [reflexivity|destruct Q; auto]|]. apply once_is. destruct (once_b b); [reflexivity|destruct Q; auto].
Qed.
(** A timer never makes a second attempt, and what it did is what it was set
    for. *)
Corollary timed_note c j k m f t : In (NtEnd c j k m f (Some (Timed t))) (l_log (h n)) -> (f = FOwn \/ f = FCut) /\ exists i x, i < n /\ tx_of (l_w (h i)) k = Some x /\ armed_tx (l_sent (h i) k) x t.
Proof.
  intros I. destruct (log_true _ _ _ _ H Ln I) as (i & Li & x & E & _ & _ & En & _ & W). inversion W as [| |f0 co cl q0 P Fo Nf|ca q0 P Fo Sa De|ca q0 b P Fo Sa Me De|]; subst; cbn [Found] in Fo; try (split; [auto|exists i, x; auto]; fail).
  apply decide_is in De as (_ & (z & Q) & _). discriminate Q.
Qed.
(** A response that ends with the connection is whole only when the origin had
    closed, and all that it wrote had come and was read. *)
Corollary eof_note c j k m f : In (NtEnd c j k m f (Some (Stopped Fin))) (l_log (h n)) -> exists i, i < n /\ quit (l_w (h i)) (Up c) Back = true /\ took (l_w (h i)) (Up c) Front = wrote (l_w (h i)) (Up c) Back.
Proof.
  intros I. destruct (log_true _ _ _ _ H Ln I) as (i & Li & x & E & _ & _ & En & _ & W). exists i. split; [exact Li|]. pose proof (fit_all _ _ _ _ _ _ i H ltac:(lia)) as Fi.
  assert (Fo : Found (h i) k c x (Stopped Fin)) by (inversion W; subst; assumption). destruct Fo as (T & Q). destruct (fi_fin _ Fi _ _ T) as (A & B). split; [exact A|congruence].
Qed.
(** Each that failed has a cause. *)
Corollary fail_note c j k m f : In (NtEnd c j k m f None) (l_log (h n)) -> f = FDone \/ f = FLeft.
Proof. intros I. destruct (log_true _ _ _ _ H Ln I) as (i & Li & x & E & _ & _ & En & _ & W). inversion W; auto. Qed.
End SAY.
End WORLD.
