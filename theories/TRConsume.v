(** * SD-TR: reading too little and reading too much, as one condition

    [TRGround] settles who a response belongs to.  Here is what an origin
    takes for a request, whether it answers or not (SD-II's V-C11 and
    V-C12).  [p_eps] has, for each request that the origin has begun, the
    octets that it has counted as part of it so far: a decision that it
    cannot take back.  Octets that only lie in a buffer are not there, and
    nothing in this file depends on them.

    [Intact]: each begins where a request was written and has nothing
    beyond that request.  It is two conditions ([intact_two]), and neither
    gives the other ([kinds_apart]):

    - [Starts]: no request is begun inside another.  This is what may happen
      to a rest left unread (V-C11).  [EOK] has it ([eok_starts]).
    - [Within]: nothing beyond the end is counted in (V-C12, at all times).

    [intact_judge]: with [EOK] it gives [Judge], so responses are right.
    [later_apart]: not the other way round.  To read past the end after the
    answer was given leaves that answer right, and is an error still.

    [Sets]: the same said with sets alone, every octet counted in for a
    request was written for it, and no two requests share an exchange.
    [sets_short]: that is less.  It does not say that the reading began at
    the first octet ([mid_start]).  [sets_start]: with that it is [Intact].
    [end_short]: neither says that an end was taken where it is.
    [octets_once]: that no octet is in two requests is no condition, a
    stream gives it; and that every octet is in one is not asked.

    [rest_open]: as long as part of a request is left, one more step of the
    origin makes a request of it.  Nobody has to write anything for that,
    and nothing that the gateway did before rules it out.  [rest_sealed]:
    what does is that the origin counts in nothing more from there.
    [broken_for_good]: an error made is not mended. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun TREarly TRGround.
Import ListNotations.
Local Abbreviation len := List.length.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

(** ** The condition *)
Definition Intact (s : state) : Prop := forall c j a m, nth_error (eps s c) j = Some (a, m) -> exists i b, In (Sent i c a b) (st_log s) /\ a + m <= b.
Definition Starts (s : state) : Prop := forall c j a m, nth_error (eps s c) j = Some (a, m) -> exists i b, In (Sent i c a b) (st_log s).
Definition Within (s : state) : Prop := forall c j a m i a' b, nth_error (eps s c) j = Some (a, m) -> In (Sent i c a' b) (st_log s) -> a' <= a < b -> a + m <= b.

(** Requests stand one after another. *)
Lemma log_grows s x s' : does s x = Some s' -> exists z, st_log s' = st_log s ++ z.
Proof.
  destruct s as [f o l r]. destruct x; cbn [does]; repeat match goal with |- (if ?q then _ else None) = _ -> _ => destruct q; [|discriminate] | |- match ?q with _ => _ end = _ -> _ => destruct q; try discriminate end; intros [= <-]; cbn [st_log]; eauto; apply grown.
Qed.
Lemma sent_step s x s' i c a b : does s x = Some s' -> In (Sent i c a b) (st_log s') -> In (Sent i c a b) (st_log s) \/ (a = len (p_up (st_pipe s c)) /\ a < b).
Proof.
  destruct s as [f o l r]. destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 j n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does].
  1: { destruct (0 <? n) eqn:L; [|discriminate]. apply Nat.ltb_lt in L. intros [= <-]. cbn [st_log st_pipe]. intros I. apply in_app_or in I as [I|[I|[]]]; [now left|]. injection I as -> -> <- <-. right. lia. }
  all: repeat match goal with |- (if ?q then _ else None) = _ -> _ => destruct q; [|discriminate] | |- match ?q with _ => _ end = _ -> _ => destruct q; try discriminate end; intros [= <-]; cbn [st_log]; intros I; try (now left); apply in_app_or in I as [I|I]; try (now left).
  all: try (apply place_only in I; discriminate I); destruct I as [I|[]]; discriminate I.
Qed.
Lemma sent_in h s : Run h s -> forall i c a b, In (Sent i c a b) (st_log s) -> a < b <= len (p_up (st_pipe s c)).
Proof.
  intros R i c a b I. assert (L : a < b).
  { induction R as [|s x s' R IH D _]; [destruct I|]. destruct (sent_step _ _ _ _ _ _ _ D I) as [J|[_ L]]; auto. }
  split; [exact L|]. pose proof (t_up _ _ _ (told_run _ _ R) _ _ _ _ (b - 1) I ltac:(lia)) as E. assert (b - 1 < len (p_up (st_pipe s c))) by (apply nth_error_Some; now rewrite E). lia.
Qed.
Theorem sent_apart h s : Run h s -> forall i c a b i' a' b', In (Sent i c a b) (st_log s) -> In (Sent i' c a' b') (st_log s) -> (i = i' /\ a = a' /\ b = b') \/ b <= a' \/ b' <= a.
Proof.
  induction 1 as [|s x s' R IH D _]; [intros i c a b i' a' b' []|]. intros i c a b i' a' b' I J.
  destruct x as [i0 c0 n| | | | | | | | | | | | |].
  1: { destruct s as [f o l r]. pose proof (sent_in _ _ R) as Q. cbn [does] in D. destruct (0 <? n); [|discriminate D]. injection D as <-. cbn [st_log st_pipe] in *. apply in_app_or in I as [I|[I|[]]]; apply in_app_or in J as [J|[J|[]]].
    - exact (IH _ _ _ _ _ _ _ I J).
    - injection J as <- <- <- <-. right. left. exact (proj2 (Q _ _ _ _ I)).
    - injection I as <- <- <- <-. right. right. exact (proj2 (Q _ _ _ _ J)).
    - left. injection I as <- <- <- <-. injection J as <- <- <-. auto. }
  all: assert (N : forall i c a b, In (Sent i c a b) (st_log s') -> In (Sent i c a b) (st_log s)) by
    (clear -D; intros i c a b I; destruct s as [f o l r]; cbn [does] in D; repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_log] in *;
     first [exact I|apply in_app_or in I as [I|I]; [exact I|first [apply place_only in I; discriminate I|destruct I as [I|[]]; discriminate I]]]); exact (IH _ _ _ _ _ _ _ (N _ _ _ _ I) (N _ _ _ _ J)).
Qed.
Theorem intact_two h s : Run h s -> (Intact s <-> Starts s /\ Within s).
Proof.
  intros R. split.
  - intros H. split; [intros c j a m E; destruct (H _ _ _ _ E) as (i & b & I & _); eauto|]. intros c j a m i a' b E I L. destruct (H _ _ _ _ E) as (i1 & b1 & I1 & L1). pose proof (sent_in _ _ R _ _ _ _ I1).
    destruct (sent_apart _ _ R _ _ _ _ _ _ _ I I1) as [(_ & _ & ->)|[Q|Q]]; lia.
  - intros [H1 H2] c j a m E. destruct (H1 _ _ _ _ E) as (i & b & I). exists i, b. split; [exact I|]. apply (H2 _ _ _ _ _ _ _ E I). pose proof (sent_in _ _ R _ _ _ _ I). lia.
Qed.
Theorem eok_starts h s : Run h s -> EOK (st_log s) -> Starts s.
Proof. intros R K c j a m E. exact (began_at_one _ _ _ _ K (proj1 (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E))). Qed.
Theorem octets_once h s : Run h s -> forall c j j' a m a' m' x, nth_error (eps s c) j = Some (a, m) -> nth_error (eps s c) j' = Some (a', m') -> a <= x < a + m -> a' <= x < a' + m' -> j = j'.
Proof.
  intros R c j j' a m a' m' x E E' L L'. destruct (Nat.lt_trichotomy j j') as [Q|[Q|Q]]; [|exact Q|].
  - pose proof (starts_forward _ _ R _ _ _ _ _ _ _ E E' Q). lia.
  - pose proof (starts_forward _ _ R _ _ _ _ _ _ _ E' E Q). lia.
Qed.

(** ** What it gives for responses *)
(** How much had been read at an answer is no more than what is read now. *)
Lemma eps_grow s x s' : does s x = Some s' -> forall c j a m, nth_error (eps s c) j = Some (a, m) -> exists m', nth_error (eps s' c) j = Some (a, m') /\ m <= m'.
Proof.
  destruct s as [f o l r]. intros D c j a m E. cbn [st_pipe] in E.
  assert (Se : forall c0 p, (forall m0 a0, nth_error (p_eps (f c0)) j = Some (a0, m0) -> exists m', nth_error (p_eps p) j = Some (a0, m') /\ m0 <= m') -> exists m', nth_error (p_eps (set f c0 p c)) j = Some (a, m') /\ m <= m').
  { intros c0 p H. destruct (Nat.eq_dec c c0) as [->|N]; [rewrite set_same; exact (H _ _ E)|rewrite (set_other _ _ _ _ N); eauto]. }
  destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 k n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does] in D.
  4: { destruct (rev (p_eps (f c0))) as [|[a0 m0] e0] eqn:Er; [discriminate D|]. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe]. assert (Ee : p_eps (f c0) = rev e0 ++ [(a0, m0)]) by (rewrite <- (rev_involutive (p_eps (f c0))), Er; reflexivity).
    apply Se. intros m1 a1 E1. cbn [p_eps]. rewrite Ee in E1. destruct (Nat.lt_ge_cases j (len (rev e0))) as [Lj|Lj]; [rewrite nth_error_app1 in * by exact Lj; eauto|]. rewrite nth_error_app2 in * by exact Lj. destruct (j - len (rev e0)) as [|[|?]]; try discriminate E1. injection E1 as <- <-. exists (m0 + n). split; [reflexivity|lia]. }
  all: repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; try (now eauto); apply Se; intros m1 a1 E1; cbn [p_eps]; eauto using nth_old.
Qed.
Lemma read_then h s : Run h s -> forall c u m, In ((c, u), m) (st_read s) -> exists j a m', In (Answered c j (fst u) (snd u)) (st_log s) /\ nth_error (eps s c) j = Some (a, m') /\ m <= m'.
Proof.
  induction 1 as [|s x s' R IH D _]; [intros c u m []|]. intros c u m I.
  assert (Old : In ((c, u), m) (st_read s) -> exists j a m', In (Answered c j (fst u) (snd u)) (st_log s') /\ nth_error (eps s' c) j = Some (a, m') /\ m <= m').
  { intros J. destruct (IH _ _ _ J) as (j & a & m' & I1 & E & L). destruct (eps_grow _ _ _ D _ _ _ _ E) as (m2 & E2 & L2). destruct (log_grows _ _ _ D) as (z & ->). exists j, a, m2. split; [apply in_or_app; now left|]. split; [exact E2|lia]. }
  destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 k n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|].
  6: { destruct s as [f o l r]. cbn [does] in D. destruct (nth_error (p_eps (f c0)) k) as [[a1 m1]|] eqn:E1; [|discriminate D]. destruct (0 <? n); [|discriminate D]. injection D as <-. cbn [st_read] in I. apply in_app_or in I as [I|[I|[]]]; [exact (Old I)|].
    injection I as <- <- <-. exists k, a1, m1. cbn [st_log st_pipe fst snd]. split; [apply in_elt|]. rewrite set_same. auto. }
  all: apply Old; destruct s as [f o l r]; cbn [does] in D; repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; exact I.
Qed.
Lemma said_one p c j j' s e : EOK p -> In (Answered c j s e) p -> In (Answered c j' s e) p -> j = j'.
Proof.
  intros K I J. destruct (two_places _ _ _ I J) as [E|[(u & v & E & Q)|(u & v & E & Q)]]; [now injection E|exfalso|exfalso]; rewrite E in K; pose proof (proj1 (eok_iff _) K u _ v eq_refl) as F; cbn [allowed_ fits] in F; rewrite !andb_true_iff in F; destruct F as [_ F]; apply negb_true_iff in F;
    apply (proj2 (in_said _ _ _ _ _)) in Q; destruct (has_msg _ _ _ Q) as (z & Z); rewrite Z in F; discriminate F.
Qed.
Theorem intact_judge s : Run true s -> EOK (st_log s) -> Intact s -> Judge s.
Proof.
  intros R K H. split; [exact K|]. intros i P. unfold kept_in. destruct (by_nat i _) as [[c n|]|] eqn:E1; [|reflexivity|reflexivity].
  pose proof (proj1 (in_used _ _ _ _) (look_nat _ _ _ E1)) as I1. destruct (looked_up _ _ _ _ K I1) as (u & j & a & b & k & F1 & F2 & F3 & F4). rewrite F1, F2, F3, F4.
  destruct u as [u1 u2]. pose proof (proj1 (in_said _ _ _ _ _) (look_msg _ _ _ F2)) as J2. destruct (t_said _ _ _ (told_run _ _ R) _ _ _ _ J2) as (_ & _ & m0 & _ & _ & _ & M & _). destruct (has_msg _ _ _ M) as (m & Em).
  match goal with |- context [by_msg ?q ?l] => destruct (by_msg q l) as [m1|] eqn:Em1; pose proof (eq_trans (eq_sym Em1) Em) as Z; [injection Z as ->|discriminate Z] end.
  destruct (read_then _ _ R _ _ _ (look_msg _ _ _ Em)) as (j' & a' & m' & J3 & E3 & L). cbn [fst snd] in J3. rewrite (said_one _ _ _ _ _ _ K J3 J2) in E3. destruct (H _ _ _ _ E3) as (i' & b' & I' & L').
  apply look_span, in_began in F3. rewrite (began_same _ _ _ _ _ _ R F3 (proj1 (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E3))) in *. apply look_span, in_sent in F4. destruct (start_one _ _ _ _ _ _ _ K F4 I') as [_ <-]. apply Nat.leb_le. lia.
Qed.
Theorem intact_right s : Run true s -> EOK (st_log s) -> Intact s -> Right s.
Proof. intros R K H. exact (right_sound s R (intact_judge s R K H)). Qed.

(** ** Said with sets *)
(** Every octet counted in for a request was written for one exchange, and
    two requests are not of the same one. *)
Definition Sets (s : state) : Prop := forall c, exists g : nat -> nat,
  (forall j a m y, nth_error (eps s c) j = Some (a, m) -> a <= y < a + m -> nth_error (p_up (st_pipe s c)) y = Some (g j)) /\
  (forall j j', j < len (eps s c) -> j' < len (eps s c) -> g j = g j' -> j = j').
Lemma tag_one h s i c a b y k : Run h s -> In (Sent i c a b) (st_log s) -> a <= y < b -> nth_error (p_up (st_pipe s c)) y = Some k -> k = i.
Proof. intros R I L E. rewrite (t_up _ _ _ (told_run _ _ R) _ _ _ _ _ I L) in E. now injection E. Qed.
Theorem sets_start h s : Run h s -> Once s -> (Intact s <-> Sets s /\ Starts s).
Proof.
  intros R On. pose proof (told_run _ _ R) as T. split.
  - intros H. split; [|exact (proj1 (proj1 (intact_two _ _ R) H))]. intros c. exists (fun j => match nth_error (eps s c) j with Some (a, _) => match nth_error (p_up (st_pipe s c)) a with Some k => k | None => 0 end | None => 0 end).
    assert (G : forall j a m, nth_error (eps s c) j = Some (a, m) -> exists i b, In (Sent i c a b) (st_log s) /\ a + m <= b /\ nth_error (p_up (st_pipe s c)) a = Some i).
    { intros j a m E. destruct (H _ _ _ _ E) as (i & b & I & L). exists i, b. split; [exact I|]. split; [exact L|]. apply (t_up _ _ _ T _ _ _ _ _ I). pose proof (sent_in _ _ R _ _ _ _ I). lia. }
    split.
    + intros j a m y E L. rewrite E. destruct (G _ _ _ E) as (i & b & I & Lb & ->). apply (t_up _ _ _ T _ _ _ _ _ I). lia.
    + intros j j' L L'. destruct (nth_error (eps s c) j) as [[a m]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (nth_error (eps s c) j') as [[a' m']|] eqn:E'; [|apply nth_error_None in E'; lia].
      destruct (G _ _ _ E) as (i & b & I & _ & ->). destruct (G _ _ _ E') as (i' & b' & I' & _ & ->). intros <-. pose proof (On _ _ _ _ _ _ I I') as <-. destruct (t_eps _ _ _ T _ _ _ _ E) as (_ & P & _). destruct (t_eps _ _ _ T _ _ _ _ E') as (_ & P' & _). apply (octets_once _ _ R c j j' a m a m' a E E'); lia.
  - intros [S B] c j a m E. destruct (B _ _ _ _ E) as (i & b & I). exists i, b. split; [exact I|]. destruct (S c) as (g & G & _). destruct (t_eps _ _ _ T _ _ _ _ E) as (_ & P & Lp). pose proof (t_pos _ _ _ T c) as Lu. pose proof (sent_in _ _ R _ _ _ _ I) as Lb.
    pose proof (tag_one _ _ _ _ _ _ _ _ R I (conj (le_n a) (proj1 Lb)) (G _ _ _ a E ltac:(lia))) as Gj. destruct (Nat.le_gt_cases (a + m) b) as [Q|Q]; [exact Q|exfalso].
    pose proof (G _ _ _ b E ltac:(lia)) as Eb. rewrite Gj in Eb. destruct (covered _ _ R _ _ _ Eb) as (a1 & b1 & I1 & L1). pose proof (On _ _ _ _ _ _ I I1) as <-. destruct (sent_apart _ _ R _ _ _ _ _ _ _ I I1) as [(_ & _ & ->)|[Z|Z]]; lia.
Qed.

(** ** What is left unread *)
(** Wherever part of a request is left, whatever anybody did before, the
    origin can make a request of it at its next step. *)
Theorem rest_open h s i c a b : Run h s -> In (Sent i c a b) (st_log s) -> a < p_pos (st_pipe s c) < b -> exists s', does s (Begin c 1) = Some s' /\ Run h s' /\ ~ Starts s'.
Proof.
  intros R I L. destruct (sent_in _ _ R _ _ _ _ I) as [_ Lb].
  assert (D : exists s', does s (Begin c 1) = Some s') by (destruct s as [f o l r]; cbn [does]; cbn [st_pipe] in *; replace (p_pos (f c) + 1 <=? len (p_up (f c))) with true by (symmetry; apply Nat.leb_le; lia); cbn; eauto).
  destruct D as (s' & D). exists s'. split; [exact D|]. assert (R' : Run h s') by exact (R_step _ _ _ _ R D (fun _ => eq_refl)). split; [exact R'|]. intros H.
  assert (E : nth_error (eps s' c) (len (eps s c)) = Some (p_pos (st_pipe s c), 1)).
  { destruct s as [f o l r]. cbn [does] in D. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe]. rewrite set_same. cbn [p_eps]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct (H _ _ _ _ E) as (i1 & b1 & I1). pose proof (sent_in _ _ R' _ _ _ _ I1). destruct (log_grows _ _ _ D) as (z & Z).
  destruct (sent_apart _ _ R' _ _ _ _ _ _ _ (eq_ind_r (fun l => In _ l) (in_or_app _ _ _ (or_introl I)) Z) I1) as [(_ & Q & _)|[Q|Q]]; lia.
Qed.
Definition reads (c : nat) (x : act) : bool := match x with Pass c' _ | Begin c' _ | More c' _ => c' =? c | _ => false end.
Theorem rest_sealed h c e : forall s s', play h s e = Some s' -> existsb (reads c) e = false -> eps s' c = eps s c /\ p_pos (st_pipe s' c) = p_pos (st_pipe s c).
Proof.
  induction e as [|x e IH]; intros s s'; cbn [play existsb]; [now intros [= <-]|]. destruct (negb h || true_put s x); [|discriminate]. destruct (does s x) as [s1|] eqn:D; [|discriminate]. intros P N. apply orb_false_iff in N as [N1 N2]. destruct (IH _ _ P N2) as [-> ->].
  destruct s as [f o l r]. assert (Se : forall c0 p, (c0 = c -> p_eps p = p_eps (f c) /\ p_pos p = p_pos (f c)) -> p_eps (set f c0 p c) = p_eps (f c) /\ p_pos (set f c0 p c) = p_pos (f c)) by (intros c0 p H; unfold set; destruct (Nat.eqb_spec c c0) as [->|]; auto).
  destruct x; cbn [does reads] in *; repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; auto;
    apply Se; intros ->; first [rewrite Nat.eqb_refl in N1; discriminate N1|split; reflexivity].
Qed.
(** An error made is not mended. *)
Theorem broken_for_good h e : forall s s', Run h s -> play h s e = Some s' -> Intact s' -> Intact s.
Proof.
  induction e as [|x e IH]; intros s s' R; cbn [play]; [now intros [= <-]|]. destruct (negb h || true_put s x) eqn:T; [|discriminate]. destruct (does s x) as [s1|] eqn:D; [|discriminate]. intros P H.
  assert (R1 : Run h s1) by (apply (R_step _ _ _ _ R D); intros ->; exact T). specialize (IH _ _ R1 P H). intros c j a m E. destruct (eps_grow _ _ _ D _ _ _ _ E) as (m' & E' & L). destruct (IH _ _ _ _ E') as (i & b & I & L'). exists i, b. split; [|lia].
  destruct (sent_step _ _ _ _ _ _ _ D I) as [J|[J _]]; [exact J|exfalso]. destruct (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E) as (_ & P1 & P2). pose proof (t_pos _ _ _ (told_run _ _ R) c). lia.
Qed.

(** ** Runs *)
Definition elsewhere (x : act) : bool := match x with Pass c _ | Begin c _ | More c _ => negb (c =? 0) | _ => false end.
Lemma only_here e s : play true start e = Some s -> existsb elsewhere e = false -> forall c, c <> 0 -> eps s c = [].
Proof.
  intros P N c Nc. apply (rest_sealed true c e start s P). clear P. induction e as [|x e IH]; [reflexivity|]. cbn [existsb] in *. apply orb_false_iff in N as [N1 N2]. rewrite (IH N2), orb_false_r. destruct x; cbn in *; try reflexivity; apply negb_false_iff, Nat.eqb_eq in N1; subst; apply Nat.eqb_neq; congruence.
Qed.
Definition startsb (s : state) : bool := forallb (fun q => existsb (fun x => match x with Sent _ 0 a _ => a =? fst q | _ => false end) (st_log s)) (eps s 0).
Definition withinb (s : state) : bool := forallb (fun q => forallb (fun x => match x with Sent _ 0 a b => negb ((a <=? fst q) && (fst q <? b)) || (fst q + snd q <=? b) | _ => true end) (st_log s)) (eps s 0).
Lemma startsb_ok s : (forall c, c <> 0 -> eps s c = []) -> (startsb s = true <-> Starts s).
Proof.
  intros N. unfold startsb. rewrite forallb_forall. split.
  - intros H c j a m E. destruct (Nat.eq_dec c 0) as [->|Nc]; [|rewrite (N _ Nc) in E; destruct j; discriminate E]. specialize (H _ (nth_error_In _ _ E)). apply existsb_exists in H as (x & I & Q). destruct x as [i [|c] a' b| | | | | | | | |]; try discriminate Q. apply Nat.eqb_eq in Q. cbn in Q. subst a'. eauto.
  - intros H [a m] I. apply In_nth_error in I as (j & E). destruct (H _ _ _ _ E) as (i & b & I). apply existsb_exists. exists (Sent i 0 a b). split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma withinb_ok s : (forall c, c <> 0 -> eps s c = []) -> (withinb s = true <-> Within s).
Proof.
  intros N. unfold withinb. rewrite forallb_forall. split.
  - intros H c j a m i a' b E I L. destruct (Nat.eq_dec c 0) as [->|Nc]; [|rewrite (N _ Nc) in E; destruct j; discriminate E]. specialize (H _ (nth_error_In _ _ E)). rewrite forallb_forall in H. specialize (H _ I). cbn [fst snd] in H.
    replace (a' <=? a) with true in H by (symmetry; apply Nat.leb_le; lia). replace (a <? b) with true in H by (symmetry; apply Nat.ltb_lt; lia). now apply Nat.leb_le in H.
  - intros H [a m] I. apply In_nth_error in I as (j & E). apply forallb_forall. intros [i [|c] a' b| | | | | | | | |] J; try reflexivity. cbn [fst snd]. destruct (Nat.leb_spec a' a) as [L1|]; [|reflexivity]. destruct (Nat.ltb_spec a b) as [L2|]; [|reflexivity]. cbn. apply Nat.leb_le. exact (H _ _ _ _ _ _ _ E J (conj L1 L2)).
Qed.
(** What can be done with a true record, and what is so at the end. *)
Definition Reads (e : list act) (k j b w : bool) : Prop := exists s, play true start e = Some s /\ Run true s /\
  (k = true <-> EOK (st_log s)) /\ (j = true <-> Judge s) /\ (b = true <-> Starts s) /\ (w = true <-> Within s) /\ (b && w = true <-> Intact s).
Definition what e := match play true start e with Some s => Some (eokb (st_log s), judgeb s, startsb s, withinb s) | None => None end.
Lemma reads_by e k j b w : what e = Some (k, j, b, w) -> existsb elsewhere e = false -> Reads e k j b w.
Proof.
  unfold what. destruct (play true start e) as [s|] eqn:P; [|discriminate]. intros [= <- <- <- <-] N. pose proof (only_here _ _ P N) as O. pose proof (play_run true e start s (R_start true) P) as R. exists s. split; [exact P|]. split; [exact R|]. split; [apply eokb_ok|]. split; [apply judgeb_ok|].
  split; [exact (startsb_ok _ O)|]. split; [exact (withinb_ok _ O)|]. rewrite andb_true_iff, (startsb_ok _ O), (withinb_ok _ O). symmetry. exact (intact_two _ _ R).
Qed.
(** The first request is left after five octets, and the rest is taken for
    another one. *)
Definition rest_taken := two ++ [Begin 0 5; Begin 0 5].
(** Five octets thrown away, and a request begun in the middle. *)
Definition mid_start := two ++ [Pass 0 5; Begin 0 5].
(** The end taken where it is not, and nothing after it. *)
Definition short_end := two ++ [Begin 0 5; End 0].
(** Answered early and stopped. *)
Definition left_rest := two ++ [Begin 0 5; Say 0 0 5; Hear 0 5; Pick 0 0 0; Copy 0 0 0 5; Stop].
Theorem consume_runs :
  Reads early_then_next true true true true /\ Reads left_rest true true true true /\ Reads overrun true false true false /\ Reads overrun_later true true true false /\
  Reads rest_taken false false false true /\ Reads mid_start false false false true /\ Reads short_end false false true true.
Proof. repeat split. all: apply reads_by; vm_compute; reflexivity. Qed.
Theorem kinds_apart : (exists s, Run true s /\ Starts s /\ ~ Within s) /\ exists s, Run true s /\ Within s /\ ~ Starts s.
Proof.
  destruct consume_runs as (_ & _ & (s & _ & R & _ & _ & B & W & _) & _ & (s' & _ & R' & _ & _ & B' & W' & _) & _). split; [exists s|exists s']; (split; [assumption|]); (split; [tauto|]); intros H; [apply W in H|apply B' in H]; discriminate H.
Qed.
Theorem later_apart : exists s, Run true s /\ Judge s /\ Right s /\ ~ Intact s.
Proof.
  destruct consume_runs as (_ & _ & _ & (s & _ & R & _ & J & _ & _ & I) & _). exists s. assert (Js : Judge s) by now apply J. split; [exact R|]. split; [exact Js|]. split; [exact (right_sound s R Js)|]. intros H. apply I in H. discriminate H.
Qed.
Theorem end_short : exists s, Run true s /\ Intact s /\ ~ EOK (st_log s).
Proof.
  destruct consume_runs as (_ & _ & _ & _ & _ & _ & (s & _ & R & K & _ & _ & _ & I)). exists s. split; [exact R|]. split; [now apply I|]. intros H. apply K in H. discriminate H.
Qed.
Theorem sets_short : exists s, Run true s /\ Once s /\ Sets s /\ ~ Starts s.
Proof.
  destruct consume_runs as (_ & _ & _ & _ & _ & (s & P & R & _ & _ & B & _) & _). exists s. split; [exact R|]. assert (O : forall c, c <> 0 -> eps s c = []) by (apply (only_here _ _ P); reflexivity).
  assert (E : Some s = play true start mid_start) by now rewrite P. vm_compute in E. injection E as ->. split; [|split; [|intros H; apply B in H; discriminate H]].
  - intros i c a b a' b' I I'. cbn in I, I'. repeat destruct I as [I|I]; try discriminate I; try contradiction; injection I as <- <- <- <-; repeat destruct I' as [I'|I']; try discriminate I'; try contradiction; injection I'; congruence.
  - intros c. exists (fun _ => 0). destruct (Nat.eq_dec c 0) as [->|Nc]; [|rewrite (O _ Nc); split; [intros [|j]; discriminate|cbn; lia]]. split.
    + intros [|[|j]] a m y E L; try discriminate E. injection E as <- <-. do 10 (destruct y as [|y]; [reflexivity || lia|]). lia.
    + cbn. lia.
Qed.
(** Judged right, with nothing wrong so far, everything written that ever
    will be and the connection stopped; and still the rest can be taken
    for a request. *)
Theorem rest_undecided : exists s s', play true start left_rest = Some s /\ Run true s /\ Judge s /\ Intact s /\ In Halt (st_log s) /\ does s (Begin 0 1) = Some s' /\ Run true s' /\ ~ Intact s'.
Proof.
  destruct consume_runs as (_ & (s & P & R & _ & J & _ & _ & I) & _). assert (E : Some s = play true start left_rest) by now rewrite P. vm_compute in E.
  destruct (rest_open true s 0 0 0 10 R) as (s' & D & R' & N); [injection E as ->; cbn; tauto|injection E as ->; cbn; lia|]. exists s, s'. split; [exact P|]. split; [exact R|]. split; [now apply J|]. split; [now apply I|]. split; [injection E as ->; cbn; tauto|]. split; [exact D|]. split; [exact R'|]. intros H. exact (N (proj1 (proj1 (intact_two _ _ R') H))).
Qed.
