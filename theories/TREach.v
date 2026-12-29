(** * SD-2.0-V: what is known where the gateway did not write one message
      at a time (SD2-43)

    [TRStory.DownConsistent] looks at messages only for as long as the
    gateway wrote one after the other on the whole connection
    ([TRStory.Serial2]).  After that it says nothing of kinds and ends,
    and that it says nothing is not that all is well.

    - [one i d]: of a story, what concerns exchange [i].  [Covered]: of
      each exchange the messages were written one after the other; what
      was done for others in between does not matter.
    - [Each]: [Consistent] of every exchange by itself, and [Owned].
      [each_stays]: once it fails it fails for good.  [each_can]: and it
      does not fail for what is only not finished.
    - [covered_told]: where [Covered] holds, [Each] settles every response
      that the client filed: it is a message of its exchange, of that
      kind and length, whole or about to be.
    - [serial_covered], [serial_each]: where the whole was written in
      order, [Covered] holds and [Each] adds nothing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRStory TRMend.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Each.
Context {B : Type}.
Variable ref : nat -> list B -> option (bool * nat).
Local Abbreviation story := (story B).
Implicit Types d : story.
Definition about (i : nat) (x : fact2 B) : bool := match x with Was (Do _) => false | Was (Sub s) => sub_to s =? i | Wrote j _ _ => j =? i | Took2 j _ _ => j =? i end.
Definition one (i : nat) (d : story) : story := filter (about i) d.
Definition Covered (d : story) : Prop := forall i, Serial2 (one i d).
Definition Each (d : story) : Prop := Owned d /\ forall i, Consistent ref (one i d).
Lemma one_app i d d' : one i (d ++ d') = one i d ++ one i d'.
Proof. apply filter_app. Qed.
Theorem each_stays d d' : ~ Each d -> ~ Each (d ++ d').
Proof.
  intros N [H1 H2]. apply N. split; [exact (owned_before _ _ H1)|]. intros i. specialize (H2 i). rewrite one_app in H2. destruct (mend_app ref (one i d) (one i d')) as (z & E). unfold Consistent in *. rewrite E in H2.
  destruct H2 as [O H2]. split; [exact (owned_before _ _ O)|]. intros d0 d1 E1 S. apply (H2 d0 (d1 ++ z)); [now rewrite E1, app_assoc|exact S].
Qed.
Theorem covered_back d d' : Covered (d ++ d') -> Covered d.
Proof. intros H i. specialize (H i). rewrite one_app in H. exact (serial_front _ _ H). Qed.

(** ** Messages by their lengths *)
Definition mes : Type := nat * bool * nat * bool.   (* for whom, final, length, whole *)
Definition size_ (x : mes) : nat := snd (fst x).
Definition sum_ (l : list mes) : nat := list_sum (map size_ l).
Fixpoint place (p : nat) (l : list mes) : list msgd := match l with [] => [] | (a, f, n, w) :: r => Msg a f p (p + n) w :: place (p + n) r end.
Lemma sum_app l l' : sum_ (l ++ l') = sum_ l + sum_ l'.
Proof. unfold sum_. now rewrite map_app, list_sum_app. Qed.
Lemma place_app p l l' : place p (l ++ l') = place p l ++ place (p + sum_ l) l'.
Proof. revert p. induction l as [|[[[a f] n] w] l IH]; intros p; [cbn; now rewrite Nat.add_0_r|]. cbn [place app]. rewrite IH. change (sum_ ((a, f, n, w) :: l)) with (n + sum_ l). now rewrite Nat.add_assoc. Qed.
Lemma place_nth l : forall p k m, nth_error (place p l) k = Some m <-> exists a f n w, nth_error l k = Some (a, f, n, w) /\ m = Msg a f (p + sum_ (firstn k l)) (p + sum_ (firstn k l) + n) w.
Proof.
  induction l as [|[[[a f] n] w] l IH]; intros p k m; [cbn; split; [destruct k; discriminate|intros (? & ? & ? & ? & E & _); destruct k; discriminate E]|]. destruct k as [|k]; cbn [place nth_error firstn].
  - unfold sum_. cbn. rewrite Nat.add_0_r. split; [intros [= <-]; eauto 8|intros (? & ? & ? & ? & [= <- <- <- <-] & ->); reflexivity].
  - rewrite IH. change (sum_ ((a, f, n, w) :: firstn k l)) with (n + sum_ (firstn k l)). rewrite Nat.add_assoc. reflexivity.
Qed.
Lemma place_len p l : len (place p l) = len l.
Proof. revert p. induction l as [|[[[a f] n] w] l IH]; intros p; [reflexivity|]. cbn. now rewrite IH. Qed.

(** The story of a gateway that writes in order: messages [L] done, one
    maybe open, [X] the octets of that. *)
Record Lined (d : story) (L : list mes) (c : option (nat * bool)) (X : list B) : Prop := {
  ln_writer : writer_of d = Wr (place 0 L) (match c with Some (a, f) => Some (a, f, sum_ L) | None => None end) (sum_ L + len X) true;
  ln_none : c = None -> X = [];
  ln_tail : skipn (sum_ L) (octets d) = X }.
Definition for_ (i : nat) (x : mes) : bool := fst (fst (fst x)) =? i.
Definition c_for (i : nat) (c : option (nat * bool)) : bool := match c with Some (a, _) => a =? i | None => false end.
Lemma octets_len d : w_pos (writer_of d) = len (octets d).
Proof. unfold writer_of, octets. apply pos_bytes. Qed.
Lemma lined_len d L c X : Lined d L c X -> len (octets d) = sum_ L + len X.
Proof. intros [W _ _]. rewrite <- octets_len, W. reflexivity. Qed.
Lemma writer_snoc d x : writer_of (d ++ [x]) = writes_on (writer_of d) (ev_back x).
Proof. now rewrite writer_app. Qed.
Lemma lined_open d L i f s : Lined d L None [] -> Lined (d ++ [Was (Sub (Open i f s))]) L (Some (i, f)) [].
Proof. intros [W _ T]. constructor; [rewrite writer_snoc, W; cbn; now rewrite Nat.add_0_r|discriminate|]. rewrite octets_app. cbn. now rewrite app_nil_r. Qed.
Lemma lined_done d L i f X (b : bool) : Lined d L (Some (i, f)) X -> Lined (d ++ [Was (Sub (if b then Close i else Abort i))]) (L ++ [(i, f, len X, b)]) None [].
Proof.
  intros H. pose proof (lined_len _ _ _ _ H) as Ln. destruct H as [W _ T]. constructor; [|reflexivity|].
  - rewrite writer_snoc, W, place_app, sum_app. unfold sum_ at 4. cbn. rewrite !Nat.add_0_r. destruct b; cbn; now rewrite Nat.eqb_refl.
  - rewrite octets_app, sum_app. destruct b; cbn; rewrite app_nil_r, Nat.add_0_r; apply skipn_all2; lia.
Qed.
Lemma lined_put d L i f X bs y : Lined d L (Some (i, f)) X -> Lined (d ++ [Wrote i bs y]) L (Some (i, f)) (X ++ bs).
Proof.
  intros H. pose proof (lined_len _ _ _ _ H) as Ln. destruct H as [W _ T]. constructor; [|discriminate|].
  - rewrite writer_snoc, W, length_app. cbn. rewrite Nat.eqb_refl. f_equal. lia.
  - rewrite octets_app. cbn. rewrite app_nil_r, skipn_app, T. replace (sum_ L - len (octets d)) with 0 by lia. reflexivity.
Qed.
Lemma lined_none d L c X x : Lined d L c X -> writes_on (writer_of d) (ev_back x) = writer_of d -> octets [x] = [] -> Lined (d ++ [x]) L c X.
Proof. intros [W N T] E O. constructor; [now rewrite writer_snoc, E|exact N|]. now rewrite octets_app, O, app_nil_r. Qed.
Theorem lined d : Serial2 d -> exists L c X, Lined d L c X /\ forall i, Lined (one i d) (filter (for_ i) L) (if c_for i c then c else None) (if c_for i c then X else []).
Proof.
  induction d as [|x d IH] using rev_ind; intros S; [exists [], None, []; split; [|intros i]; constructor; reflexivity|]. destruct (IH (serial_front _ _ S)) as (L & c & X & H & G). clear IH.
  assert (Same : writes_on (writer_of d) (ev_back x) = writer_of d -> octets [x] = [] -> (forall i, one i [x] = [] \/ writes_on (writer_of (one i d)) (ev_back x) = writer_of (one i d)) ->
    exists L c X, Lined (d ++ [x]) L c X /\ forall i, Lined (one i (d ++ [x])) (filter (for_ i) L) (if c_for i c then c else None) (if c_for i c then X else [])).
  { intros E O K. exists L, c, X. split; [now apply lined_none|]. intros i. rewrite one_app. specialize (K i). unfold one at 2. unfold one at 1 in K. cbn [filter] in *. destruct (about i x); [|rewrite app_nil_r; apply G]. destruct K as [K|K]; [discriminate K|]. now apply lined_none. }
  unfold Serial2 in S. rewrite writer_snoc, (ln_writer _ _ _ _ H) in S.
  assert (Go : forall j L' c' X', about j x = true -> (forall i, i <> j -> about i x = false) -> Lined (d ++ [x]) L' c' X' -> Lined (one j d ++ [x]) (filter (for_ j) L') (if c_for j c' then c' else None) (if c_for j c' then X' else []) ->
    (forall i, i <> j -> filter (for_ i) L' = filter (for_ i) L /\ c_for i c' = false /\ c_for i c = false) -> exists L c X, Lined (d ++ [x]) L c X /\ forall i, Lined (one i (d ++ [x])) (filter (for_ i) L) (if c_for i c then c else None) (if c_for i c then X else [])).
  { intros j L' c' X' A N H1 H2 K. exists L', c', X'. split; [exact H1|]. intros i. rewrite one_app. unfold one at 2. cbn [filter]. destruct (Nat.eq_dec i j) as [->|D]; [now rewrite A|]. rewrite (N _ D), app_nil_r. destruct (K _ D) as (-> & -> & K3). specialize (G i). now rewrite K3 in G. }
  destruct x as [[y|[j f s|j|j|j]]|j bs y|j f n].
  - apply Same; [destruct (writer_of d) eqn:Q; reflexivity|reflexivity|intros i; now left].
  - (* begun *)
    destruct c as [[a g]|]; [cbn in S; discriminate S|]. pose proof (ln_none _ _ _ _ H eq_refl) as ->. apply (Go j L (Some (j, f)) []); [apply Nat.eqb_refl|intros i D; now apply Nat.eqb_neq; intros <-|now apply lined_open| |].
    + cbn [c_for]. rewrite Nat.eqb_refl. apply lined_open. exact (G j).
    + intros i D. cbn. split; [reflexivity|]. split; [apply Nat.eqb_neq; congruence|reflexivity].
  - (* ended *)
    destruct c as [[a g]|]; [|cbn in S; discriminate S]. cbn in S. destruct (Nat.eqb_spec a j) as [->|D]; [|discriminate S]. apply (Go j (L ++ [(j, g, len X, true)]) None []); [apply Nat.eqb_refl|intros i D; now apply Nat.eqb_neq; intros <-|exact (lined_done _ _ _ _ _ true H)| |].
    + specialize (G j). cbn [c_for] in *. rewrite Nat.eqb_refl in G. rewrite filter_app. cbn. rewrite Nat.eqb_refl. exact (lined_done _ _ _ _ _ true G).
    + intros i D. rewrite filter_app. cbn. rewrite (proj2 (Nat.eqb_neq j i)) by congruence. now rewrite app_nil_r.
  - (* given up *)
    destruct (c_for j c) eqn:C.
    + destruct c as [[a g]|]; [|discriminate C]. cbn in C. apply Nat.eqb_eq in C as ->. apply (Go j (L ++ [(j, g, len X, false)]) None []); [apply Nat.eqb_refl|intros i D; now apply Nat.eqb_neq; intros <-|exact (lined_done _ _ _ _ _ false H)| |].
      * specialize (G j). cbn [c_for] in *. rewrite Nat.eqb_refl in G. rewrite filter_app. cbn. rewrite Nat.eqb_refl. exact (lined_done _ _ _ _ _ false G).
      * intros i D. rewrite filter_app. cbn. rewrite (proj2 (Nat.eqb_neq j i)) by congruence. now rewrite app_nil_r.
    + apply Same; [rewrite (ln_writer _ _ _ _ H); cbn; destruct c as [[a g]|]; [cbn in C; now rewrite C|reflexivity]|reflexivity|].
      intros i. destruct (Nat.eq_dec j i) as [<-|D]; [right|left; cbn; now rewrite (proj2 (Nat.eqb_neq j i) D)]. specialize (G j). rewrite C in G. rewrite (ln_writer _ _ _ _ G). reflexivity.
  - apply Same; [destruct (writer_of d); reflexivity|reflexivity|intros i; right; destruct (writer_of (one i d)); reflexivity].
  - (* written *)
    cbn in S. destruct c as [[a g]|]; [|discriminate S]. apply Nat.eqb_eq in S as ->. apply (Go j L (Some (j, g)) (X ++ bs)); [apply Nat.eqb_refl|intros i D; now apply Nat.eqb_neq; intros <-|now apply lined_put| |].
    + specialize (G j). cbn [c_for] in *. rewrite Nat.eqb_refl in *. now apply lined_put.
    + intros i D. cbn. rewrite (proj2 (Nat.eqb_neq j i)) by congruence. auto.
  - apply Same; [destruct (writer_of d); reflexivity|reflexivity|intros i; right; destruct (writer_of (one i d)); reflexivity].
Qed.
Theorem serial_covered d : Serial2 d -> Covered d.
Proof. intros S i. destruct (lined _ S) as (L & c & X & _ & G). unfold Serial2. now rewrite (ln_writer _ _ _ _ (G i)). Qed.

(** ** The filings against the messages *)
Definition as_mes (x : nat * bool * nat) : mes := (x, true).
Definition Form (F : list (nat * bool * nat)) (L : list mes) (c : option (nat * bool)) (e : nat) : Prop :=
  (exists L', L = map as_mes F ++ L') \/ exists F0 j f n, F = F0 ++ [(j, f, n)] /\ L = map as_mes F0 /\ c = Some (j, f) /\ e <= n.
Lemma sum_filed F : sum_ (map as_mes F) = gone F.
Proof. unfold sum_, gone. now rewrite map_map. Qed.
Lemma down_form d L c X : Lined d L c X -> (Down d <-> Form (filed d) L c (len X)).
Proof.
  intros [W _ _]. set (F := filed d). split.
  - intros H. assert (A : forall k, k <= len F -> k <= len L -> firstn k L = map as_mes (firstn k F)).
    { induction k as [|k IH]; intros L1 L2; [reflexivity|]. destruct (nth_error F k) as [[[j f] n]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (nth_error L k) as [x|] eqn:E'; [|apply nth_error_None in E'; lia].
      rewrite (firstn_S _ _ _ E), (firstn_S _ _ _ E'), map_app, <- IH by lia. do 2 f_equal. cbn. destruct (H _ _ _ _ E) as [(m & N & Wh & T & K & _ & En)|(K & _)]; [|rewrite W in K; cbn in K; rewrite place_len in K; lia].
      rewrite W in N. cbn in N. apply place_nth in N as (a & g & n' & w & N & ->). rewrite E' in N. injection N as ->. cbn in *. subst. replace n' with n by lia. reflexivity. }
    destruct (Nat.le_gt_cases (len F) (len L)) as [Le|Gt].
    + left. exists (skipn (len F) L). rewrite <- (firstn_skipn (len F) L) at 1. now rewrite (A _ (Nat.le_refl _) Le), firstn_all.
    + right. destruct (nth_error F (len L)) as [[[j f] n]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (H _ _ _ _ E) as [(m & N & _)|(_ & C & P)]; [rewrite W in N; cbn in N; assert (len L < len (place 0 L)) by (apply nth_error_Some; congruence); rewrite place_len in *; lia|].
      rewrite W in C, P. cbn in C, P. destruct c as [[a g]|]; [|discriminate C]. injection C as -> -> C. pose proof (A (len L) ltac:(lia) (Nat.le_refl _)) as Q. rewrite firstn_all in Q. exists (firstn (len L) F), j, f, n. split; [|split; [exact Q|split; [reflexivity|lia]]].
      rewrite <- (firstn_S _ _ _ E). symmetry. apply firstn_all2. destruct (nth_error F (S (len L))) as [[[j' f'] n']|] eqn:E2; [|now apply nth_error_None in E2]. exfalso.
      destruct (H _ _ _ _ E2) as [(m & N & _)|(K & _)]; rewrite W in *; cbn [w_done] in *; [assert (S (len L) < len (place 0 L)) by (apply nth_error_Some; congruence); rewrite place_len in *; lia|rewrite place_len in K; lia].
  - intros H k j f n E. fold F in E. assert (Old : forall F0 L', (exists z, F = F0 ++ z) -> L = map as_mes F0 ++ L' -> k < len F0 -> Same d k j f n).
    { intros F0 L' (z & Ez) El Lk. fold F in E. rewrite Ez, nth_error_app1 in E by exact Lk. exists (Msg j f (sum_ (firstn k L)) (sum_ (firstn k L) + n) true). rewrite W. cbn [w_done]. split; [apply place_nth; exists j, f, n, true; split; [|reflexivity]; rewrite El, nth_error_app1 by (now rewrite length_map); now rewrite nth_error_map, E|].
      cbn. repeat split. unfold from_. fold F. rewrite <- sum_filed, El, Ez, !firstn_app, length_map. replace (k - len F0) with 0 by lia. cbn. now rewrite !app_nil_r, firstn_map. }
    destruct H as [(L' & El)|(F0 & j0 & f0 & n0 & Ef & El & -> & Le)].
    + left. apply (Old F L'); [exists []; now rewrite app_nil_r|exact El|apply nth_error_Some; congruence].
    + fold F in E. rewrite Ef in E. destruct (Nat.lt_ge_cases k (len F0)) as [Lk|Lk]; [left; apply (Old F0 []); [eauto|now rewrite app_nil_r|exact Lk]|]. rewrite nth_error_app2 in E by exact Lk. destruct (k - len F0) as [|q] eqn:Q; [|destruct q; discriminate E]. injection E as -> -> ->. assert (k = len F0) as -> by lia.
      right. unfold Pending, from_. fold F. rewrite W, Ef. cbn. rewrite place_len, El, length_map, sum_filed, firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. repeat split. lia.
Qed.
Lemma form_filter i F L c e : Form F L c e -> Form (filter (fun x => fst (fst x) =? i) F) (filter (for_ i) L) (if c_for i c then c else None) (if c_for i c then e else 0).
Proof.
  assert (M : forall F, filter (for_ i) (map as_mes F) = map as_mes (filter (fun x => fst (fst x) =? i) F)) by (intros F1; induction F1 as [|[[a g] m] F1 IH]; [reflexivity|]; cbn; destruct (a =? i); cbn; now rewrite IH).
  intros [(L' & ->)|(F0 & j & f & n & -> & -> & -> & Le)].
  - left. exists (filter (for_ i) L'). now rewrite filter_app, M.
  - rewrite filter_app, M. cbn. destruct (j =? i); [right; exists (filter (fun x => fst (fst x) =? i) F0), j, f, n; auto|]. left. exists []. now rewrite !app_nil_r.
Qed.
Lemma filed_one i d : filed (one i d) = filter (fun x => fst (fst x) =? i) (filed d).
Proof. induction d as [|x d IH] using rev_ind; [reflexivity|]. rewrite one_app, !filed_app, filter_app, IH. f_equal. destruct x as [[y|s]|j bs y|j f n]; cbn; try destruct (sub_to s =? i); try reflexivity; destruct (j =? i); reflexivity. Qed.
Theorem down_one i d : Serial2 d -> Down d -> Down (one i d).
Proof. intros S H. destruct (lined _ S) as (L & c & X & G & Gi). apply (down_form _ _ _ _ (Gi i)). rewrite filed_one. replace (len (if c_for i c then X else [])) with (if c_for i c then len X else 0) by now destruct (c_for i c). apply form_filter. now apply (down_form _ _ _ _ G). Qed.
(** The octets of the open message are the same in both, so what is
    complete is so in both. *)
Lemma mend_one i d : Serial2 d -> mend ref (one i d) = one i (mend ref d).
Proof.
  induction d as [|x d IH] using rev_ind; intros S; [reflexivity|]. pose proof (serial_front _ _ S) as S'. specialize (IH S'). rewrite mend_snoc, !one_app. unfold one at 2 4. cbn [filter].
  assert (A : about i (mend1 ref (mend ref d) x) = about i x) by (destruct x as [[y|[j f s|j|j|j]]|j bs y|j f n]; cbn [mend1]; try reflexivity; now destruct (complete _ _ j)). rewrite A. destruct (about i x) eqn:Q; [|now rewrite !app_nil_r].
  rewrite mend_snoc, IH. f_equal. f_equal. destruct x as [[y|[j f s|j|j|j]]|j bs y|j f n]; try reflexivity. cbn in Q. apply Nat.eqb_eq in Q as ->. cbn [mend1]. replace (complete ref (one i (mend ref d)) i) with (complete ref (mend ref d) i); [reflexivity|].
  destruct (lined (mend ref d) ltac:(now apply mend_ok)) as (L & c & X & G & Gi). specialize (Gi i). unfold complete. rewrite (ln_writer _ _ _ _ G), (ln_writer _ _ _ _ Gi). cbn [w_cur w_pos]. destruct c as [[a g]|]; [|reflexivity]. cbn [c_for] in *. destruct (Nat.eqb_spec a i) as [->|D].
  - rewrite Nat.eqb_refl. cbn [andb]. rewrite (ln_tail _ _ _ _ G), (ln_tail _ _ _ _ Gi). destruct (ref i X) as [[f n]|]; [|reflexivity]. f_equal. apply Bool.eq_iff_eq_true. rewrite !Nat.eqb_eq. lia.
  - reflexivity.
Qed.
Lemma one_front i d e0 e1 : one i d = e0 ++ e1 -> exists d0 d1, d = d0 ++ d1 /\ one i d0 = e0.
Proof.
  revert e0 e1. induction d as [|x d IH] using rev_ind; intros e0 e1 E; [cbn in E; symmetry in E; apply app_eq_nil in E as [-> _]; exists [], []; auto|].
  destruct e1 as [|y e1 _] using rev_ind; [rewrite app_nil_r in E; exists (d ++ [x]), []; split; [now rewrite app_nil_r|exact E]|]. rewrite one_app in E. unfold one at 2 in E. cbn [filter] in E.
  assert (G : exists z, one i d = e0 ++ z) by (destruct (about i x); [rewrite app_assoc in E; apply app_inj_tail in E as [E _]; eauto|rewrite app_nil_r in E; eauto]). destruct G as (z & G). destruct (IH _ _ G) as (d0 & d1 & -> & <-). exists d0, (d1 ++ [x]). split; [now rewrite app_assoc|reflexivity].
Qed.
Lemma one_owned i d : Owned (one i d).
Proof.
  intros k j f n p q E _ O. apply nth_error_In in E, O. rewrite filed_one in E. apply filter_In in E as [_ E]. cbn in E. apply Nat.eqb_eq in E as ->.
  unfold owners, one in O. apply in_flat_map in O as (x & I & O). apply filter_In in I as [_ A]. destruct x as [y|j bs y|j g m]; try destruct O. apply repeat_spec in O. subst. now apply Nat.eqb_eq in A.
Qed.
Theorem serial_each d : Serial2 d -> Consistent ref d -> Each d.
Proof.
  intros S C. apply consistent_iff in C as [O H]. split; [exact O|]. intros i. apply consistent_iff. split; [apply one_owned|]. intros e0 e1 E _. apply one_front in E as (d0 & d1 & -> & <-). pose proof (serial_front _ _ S) as S0. rewrite (mend_one _ _ S0). apply down_one; [now apply mend_ok|]. exact (H _ _ eq_refl S0).
Qed.

(** ** What it settles *)
Theorem covered_told d : Each d -> Covered d -> forall j k f n, nth_error (filed (one j d)) k = Some (j, f, n) -> Same (mend ref (one j d)) k j f n \/ Pending (mend ref (one j d)) k j f n.
Proof. intros [_ H] C j k f n E. specialize (H j). apply consistent_iff in H as [_ H]. apply (H (one j d) []); [now rewrite app_nil_r|exact (C j)|]. now rewrite (proj1 (mend_same ref _)). Qed.
(** Whether it is known at all, and what it is then. *)
Definition ToldAll (d : story) : Prop := Owned d /\ forall j k f n, nth_error (filed (one j d)) k = Some (j, f, n) -> Same (mend ref (one j d)) k j f n \/ Pending (mend ref (one j d)) k j f n.
Lemma filed_mine i d k j f n : nth_error (filed (one i d)) k = Some (j, f, n) -> j = i.
Proof. intros E. apply nth_error_In in E. rewrite filed_one in E. apply filter_In in E as [_ E]. now apply Nat.eqb_eq in E. Qed.

(** ** What is only not finished *)
Lemma count_filed i d : Owned d -> gone (filed d) <= len (owners d) -> gone (filed (one i d)) <= len (owners (one i d)).
Proof.
  intros O L. rewrite filed_one. assert (Oi : owners (one i d) = filter (Nat.eqb i) (owners d)).
  { clear. induction d as [|x d IH] using rev_ind; [reflexivity|]. rewrite one_app, !owners_app, filter_app, IH. f_equal. unfold one. destruct x as [[y|s]|j bs y|j f n]; cbn; try destruct (sub_to s =? i); try reflexivity; [|destruct (j =? i); reflexivity].
    rewrite app_nil_r. destruct (Nat.eqb_spec j i) as [->|D]; cbn; rewrite ?app_nil_r; induction (len bs) as [|q IHq]; cbn; rewrite ?Nat.eqb_refl; try reflexivity; [now rewrite <- IHq|]. now rewrite (proj2 (Nat.eqb_neq i j)) by congruence. }
  rewrite Oi. assert (G : forall k, k <= len (filed d) -> gone (filter (fun x => fst (fst x) =? i) (firstn k (filed d))) <= len (filter (Nat.eqb i) (firstn (gone (firstn k (filed d))) (owners d)))).
  { induction k as [|k IH]; intros Lk; [cbn; lia|]. specialize (IH ltac:(lia)). destruct (nth_error (filed d) k) as [[[j f] n]|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (gone_upto _ _ _ _ _ E) as Gu. rewrite (firstn_S _ _ _ E), filter_app, !gone_app. set (a := gone (firstn k (filed d))) in *.
    replace (a + gone [(j, f, n)]) with (a + n) by (cbn; lia). rewrite <- (firstn_skipn a (firstn (a + n) (owners d))), firstn_firstn, Nat.min_l by lia. rewrite skipn_firstn_comm, filter_app, length_app. replace (a + n - a) with n by lia. enough (gone (filter (fun x => fst (fst x) =? i) [(j, f, n)]) <= len (filter (Nat.eqb i) (firstn n (skipn a (owners d))))) by lia.
    cbn. destruct (Nat.eqb_spec j i) as [->|D]; [|cbn; lia]. cbn. rewrite Nat.add_0_r. assert (A : filter (Nat.eqb i) (firstn n (skipn a (owners d))) = firstn n (skipn a (owners d))).
    { apply forallb_filter_id, forallb_forall. intros q I. change (In q (slice a n (owners d))) in I. apply in_slice in I as (p & Lp & Ep). apply Nat.eqb_eq. symmetry. exact (O _ _ _ _ _ _ E Lp Ep). }
    rewrite A, length_firstn, length_skipn. lia. }
  specialize (G _ (Nat.le_refl _)). rewrite firstn_all in G. rewrite <- (firstn_skipn (gone (filed d)) (owners d)) at 1. rewrite filter_app, length_app. lia.
Qed.
Lemma owners_len d : len (owners d) = len (octets d).
Proof. induction d as [|x d IH] using rev_ind; [reflexivity|]. rewrite owners_app, octets_app, !length_app, IH. f_equal. destruct x as [[y|s]|j bs y|j f n]; cbn; rewrite ?app_nil_r, ?repeat_length; reflexivity. Qed.
(** Whatever [Each] lets stand can still come right: one more word of the
    gateway's is wanting at most. *)
Theorem each_can d i : Owned d -> gone (filed d) <= len (octets d) -> Serial2 (one i d) -> Down (one i d) -> Agree2 (one i d) \/ Agree2 (one i (d ++ [Was (Sub (Close i))])).
Proof.
  intros O L S H. rewrite <- owners_len in L. pose proof (count_filed i d O L) as Ln. destruct (lined _ S) as (M & c & X & G & _). rewrite owners_len, (lined_len _ _ _ _ G) in Ln. assert (All : forall d' L', Lined d' L' None [] -> (exists z, L' = map as_mes (filed d') ++ z) -> Agree2 d').
  { intros d' L' G' Z k j f n E. destruct (proj2 (down_form _ _ _ _ G') (or_introl Z) _ _ _ _ E) as [Q|(_ & C & _)]; [exact Q|]. rewrite (ln_writer _ _ _ _ G') in C. discriminate C. }
  pose proof (proj1 (down_form _ _ _ _ G) H) as [(z & Z)|(F0 & j & f & n & Ef & El & Ec & Le)].
  - left. intros k j f n E. destruct (H _ _ _ _ E) as [Q|(K & _)]; [exact Q|]. rewrite (ln_writer _ _ _ _ G) in K. cbn in K. rewrite place_len, Z, length_app, length_map in K. assert (k < len (filed (one i d))) by (apply nth_error_Some; congruence). lia.
  - right. assert (j = i) as -> by (apply (filed_mine i d (len F0) j f n); rewrite Ef, nth_error_app2, Nat.sub_diag by lia; reflexivity). subst c. rewrite one_app. unfold one at 2. cbn [filter about sub_to]. rewrite Nat.eqb_refl. apply (All _ _ (lined_done _ _ _ _ _ true G)). exists []. rewrite filed_app, Ef, El, app_nil_r. cbn. rewrite app_nil_r, map_app. cbn.
    rewrite Ef, gone_app, El, sum_filed in Ln. unfold gone at 2 in Ln. cbn in Ln. replace (len X) with n by lia. reflexivity.
Qed.
End Each.
