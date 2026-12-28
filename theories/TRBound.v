(** * SD-TR: where a request ends, and every way to misread a request

    [TRConsume.Intact] says that a request is begun where one was written
    and that nothing beyond its end is counted in.  It does not say what is
    so when the origin declares a request over ([TRConsume.end_short]).

    - [EndCorrect]: where it declares that, the request in which it began
      ends.  Nothing is asked of an origin that declares nothing: to leave
      a request unread, answered or not, is no error.  Octets thrown away
      before the declaration count towards the end.
    - [BoundaryOK := Starts /\ Within /\ EndCorrect].  [three_apart]: none
      of the three follows from the other two.

    [Misread] is what [BoundaryOK] is measured by.  It mentions neither
    spans nor records.  A writer gives every octet its place in its message
    ([marks]: the how-manieth octet of a request of what length).  A
    reader claims a place for every octet that it counts in, and that a
    request was over ([claims]).  [Misread]: some claim is not so.

    - [bound_exactly]: [BoundaryOK] if and only if nothing was misread, in
      every execution, with no condition on the gateway or its record.
    - [misread_for_good]: what was misread stays so.
    - [eok_bound]: [TREarly.EOK] and [Within] give [BoundaryOK]; [EOK]
      alone does not ([later_misread]), and [Judge] does not.
    - [bound_judge]: [EOK] and [BoundaryOK] give [Judge], hence [Right].
      [bound_alone]: [BoundaryOK] alone does not: a response can go to the
      wrong exchange with every request read as it was written. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun TREarly TRGround TRConsume.
Import ListNotations.
Local Abbreviation len := List.length.
Local Abbreviation eps s c := (p_eps (st_pipe s c)).

Definition EndCorrect (s : state) : Prop := forall c j x a m i a' b, In (Consumed c j x) (st_log s) -> nth_error (eps s c) j = Some (a, m) -> In (Sent i c a' b) (st_log s) -> a' <= a < b -> x = b.
Definition BoundaryOK (s : state) : Prop := Starts s /\ Within s /\ EndCorrect s.

(** ** What the two sides say of each octet *)
(** The writer: each octet's place in its request, and the length. *)
Definition marks_of (x : act) (c : nat) : list (nat * nat) := match x with Write _ c' n => if c' =? c then map (fun o => (o, n)) (seq 0 n) else [] | _ => [] end.
Definition marks (e : list act) (c : nat) : list (nat * nat) := flat_map (fun x => marks_of x c) e.
Inductive claim :=
| Octet (c y o : nat)   (* octet y of connection c is octet o of a request *)
| Over (c y o : nat).   (* and a request ends before octet y, after o octets *)
Definition claims_at (s : state) (x : act) : list claim :=
  match x with
  | Begin c n => map (fun q => Octet c (p_pos (st_pipe s c) + q) q) (seq 0 n)
  | More c n => match rev (eps s c) with (a, m) :: _ => map (fun q => Octet c (p_pos (st_pipe s c) + q) (m + q)) (seq 0 n) | [] => [] end
  | End c => match rev (eps s c) with (a, _) :: _ => [Over c (p_pos (st_pipe s c)) (p_pos (st_pipe s c) - a)] | [] => [] end
  | _ => [] end.
Fixpoint claims (s : state) (e : list act) : list claim :=
  match e with [] => [] | x :: e => claims_at s x ++ match does s x with Some s' => claims s' e | None => [] end end.
Definition So (e : list act) (k : claim) : Prop :=
  match k with
  | Octet c y o => exists n, nth_error (marks e c) y = Some (o, n)
  | Over c y o => exists n, 0 < n /\ 0 < y /\ nth_error (marks e c) (y - 1) = Some (n - 1, n) /\ o = n end.
Definition Misread (e : list act) : Prop := exists k, In k (claims start e) /\ ~ So e k.

(** ** The same, step by step *)
Lemma claims_app e : forall s e' s', play false s e = Some s' -> claims s (e ++ e') = claims s e ++ claims s' e'.
Proof.
  induction e as [|x e IH]; intros s e' s'; cbn [play app claims]; [now intros [= <-]|]. cbn [negb orb]. destruct (does s x) as [s1|]; [|discriminate]. intros P. now rewrite (IH _ _ _ P), app_assoc.
Qed.
Lemma play_app h e : forall s e', play h s (e ++ e') = match play h s e with Some s' => play h s' e' | None => None end.
Proof. induction e as [|x e IH]; intros s e'; [reflexivity|]. cbn [app play]. destruct (negb h || true_put s x); [|reflexivity]. destruct (does s x); [apply IH|reflexivity]. Qed.
Lemma play_free h e : forall s s', play h s e = Some s' -> play false s e = Some s'.
Proof. induction e as [|x e IH]; intros s s'; cbn [play]; [auto|]. cbn [negb orb]. destruct (negb h || true_put s x); [|discriminate]. destruct (does s x); [apply IH|discriminate]. Qed.
Definition writes (x : act) : bool := match x with Write _ _ _ => true | _ => false end.
Lemma unwritten s x s' : does s x = Some s' -> writes x = false -> (forall i c a b, In (Sent i c a b) (st_log s') <-> In (Sent i c a b) (st_log s)) /\ forall c, p_up (st_pipe s' c) = p_up (st_pipe s c).
Proof.
  intros D W. split.
  - intros i c a b. split; [|intros I; destruct (log_grows _ _ _ D) as (z & ->); apply in_or_app; now left]. destruct s as [f o l r]. destruct x; try discriminate W; cbn [does] in D;
      repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_log]; intros I; try exact I;
      apply in_app_or in I as [I|I]; try exact I; first [apply place_only in I; discriminate I|destruct I as [I|[]]; discriminate I].
  - intros c. destruct s as [f o l r]. destruct x; try discriminate W; cbn [does] in D;
      repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; try reflexivity;
      unfold set; match goal with |- context [if ?q then _ else _] => destruct q eqn:Q; [apply Nat.eqb_eq in Q; subst|]; reflexivity end.
Qed.
(** The marks lie as the record says. *)
Lemma marks_ok e : forall s, play false start e = Some s -> forall c, len (marks e c) = len (p_up (st_pipe s c)) /\
  forall y o n, nth_error (marks e c) y = Some (o, n) <-> exists i a, In (Sent i c a (a + n)) (st_log s) /\ y = a + o /\ o < n.
Proof.
  induction e as [|x e IH] using rev_ind; intros s P c.
  - injection P as <-. split; [reflexivity|]. intros y o n. split; [destruct y; discriminate|intros (i & a & [] & _)].
  - rewrite play_app in P. destruct (play false start e) as [s0|] eqn:P0; [|discriminate P]. cbn [play negb orb] in P. destruct (does s0 x) as [s1|] eqn:D; [|discriminate P]. injection P as ->. specialize (IH _ eq_refl c). destruct IH as [L IH].
    unfold marks in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. change (flat_map (fun x0 => marks_of x0 c) e) with (marks e c) in *.
    assert (Old : (forall i a b, In (Sent i c a b) (st_log s) <-> In (Sent i c a b) (st_log s0)) -> p_up (st_pipe s c) = p_up (st_pipe s0 c) -> marks_of x c = [] ->
      len (marks e c ++ marks_of x c) = len (p_up (st_pipe s c)) /\ forall y o n, nth_error (marks e c ++ marks_of x c) y = Some (o, n) <-> exists i a, In (Sent i c a (a + n)) (st_log s) /\ y = a + o /\ o < n).
    { intros Q1 Q2 Q3. rewrite Q3, app_nil_r, Q2. split; [exact L|]. intros y o n. rewrite IH. split; intros (i & a & I & R); exists i, a; (split; [now apply Q1|exact R]). }
    destruct x as [i0 c0 k| | | | | | | | | | | | |].
    1: { destruct s0 as [f o0 l r]. cbn [does] in D. destruct (0 <? k) eqn:Lk; [|discriminate D]. apply Nat.ltb_lt in Lk. injection D as <-. cbn [st_log st_pipe marks_of] in *. destruct (Nat.eqb_spec c0 c) as [->|Nc].
      - rewrite set_same. cbn [p_up]. rewrite !length_app, length_map, length_seq, repeat_length. split; [lia|]. intros y o n. destruct (Nat.lt_ge_cases y (len (marks e c))) as [Ly|Ly].
        + rewrite nth_error_app1, IH by exact Ly. split; [intros (i & a & I & R); exists i, a; split; [apply in_or_app; now left|exact R]|]. intros (i & a & I & R). apply in_app_or in I as [I|[I|[]]]; [eauto|]. injection I as <- Ea _. lia.
        + rewrite nth_error_app2 by exact Ly. split.
          * intros E. rewrite nth_error_map in E. destruct (nth_error (seq 0 k) _) as [q|] eqn:Q; [|discriminate E]. injection E as -> ->. assert (Lq : y - len (marks e c) < n) by (rewrite <- (length_seq n 0); apply nth_error_Some; now rewrite Q).
            rewrite (nth_error_nth' _ 0), seq_nth in Q by (rewrite ?length_seq; exact Lq). injection Q as <-. exists i0, (len (p_up (f c))). split; [apply in_elt|]. lia.
          * intros (i & a & I & Ey & Lo). apply in_app_or in I as [I|[I|[]]].
            -- exfalso. assert (X : nth_error (marks e c) y = Some (o, n)) by (apply IH; eauto). assert (y < len (marks e c)) by (apply nth_error_Some; now rewrite X). lia.
            -- injection I as <- <- En. assert (k = n) as -> by lia. replace (y - len (marks e c)) with o by lia. rewrite nth_error_map, (nth_error_nth' _ 0), seq_nth by (rewrite ?length_seq; exact Lo). reflexivity.
      - rewrite app_nil_r, (set_other _ _ _ _ (not_eq_sym Nc)). split; [exact L|]. intros y o n. rewrite IH. split; intros (i & a & I & R); exists i, a; (split; [|exact R]); [apply in_or_app; now left|]. apply in_app_or in I as [I|[I|[]]]; [exact I|]. injection I as _ E _ _. now destruct Nc. }
    all: destruct (unwritten _ _ _ D eq_refl) as [U1 U2]; apply Old; [intros; apply U1|apply U2|reflexivity].
Qed.

(** What was claimed, told from the state. *)
Lemma eps_step s x s' : does s x = Some s' -> forall c, eps s' c = eps s c \/
  (exists n, x = Begin c n /\ eps s' c = eps s c ++ [(p_pos (st_pipe s c), n)]) \/
  exists n e a m, x = More c n /\ eps s c = e ++ [(a, m)] /\ eps s' c = e ++ [(a, m + n)] /\ a + m = p_pos (st_pipe s c).
Proof.
  destruct s as [f o l r]. intros D c. destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 j n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does] in D.
  3: { destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe]. unfold set. destruct (Nat.eqb_spec c c0) as [->|]; [|now left]. right. left. exists n. split; reflexivity. }
  3: { destruct (rev (p_eps (f c0))) as [|[a m] e] eqn:E; [discriminate D|]. destruct (_ && _) eqn:G; [|discriminate D]. apply andb_true_iff in G as [G _]. apply Nat.eqb_eq in G. injection D as <-. cbn [st_pipe]. unfold set. destruct (Nat.eqb_spec c c0) as [->|]; [|now left]. right. right.
       exists n, (rev e), a, m. split; [reflexivity|]. split; [rewrite <- (rev_involutive (p_eps (f c0))), E; reflexivity|]. split; [reflexivity|exact G]. }
  all: left; repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; try reflexivity;
    unfold set; match goal with |- context [if ?q then _ else _] => destruct q eqn:Q; [apply Nat.eqb_eq in Q; subst|]; reflexivity end.
Qed.
Lemma done_step s x s' c j y : does s x = Some s' -> In (Consumed c j y) (st_log s') <-> In (Consumed c j y) (st_log s) \/ (x = End c /\ y = p_pos (st_pipe s c) /\ len (eps s c) = S j).
Proof.
  destruct s as [f o l r]. intros D. destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 k n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does] in D.
  5: { destruct (len (p_eps (f c0))) as [|k] eqn:E; [discriminate D|]. injection D as <-. cbn [st_log st_pipe]. rewrite in_app_iff. cbn [In]. split.
       - intros [I|[I|[]]]; [now left|]. injection I as <- <- <-. right. auto.
       - intros [I|(X & -> & L)]; [now left|]. injection X as <-. right. left. rewrite E in L. injection L as ->. reflexivity. }
  all: repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_log];
    (split; [intros I; left|intros [I|(X & _)]; [|discriminate X]]); try exact I; try (apply in_or_app; now left);
    apply in_app_or in I as [I|I]; try exact I; first [apply place_only in I; discriminate I|destruct I as [I|[]]; discriminate I].
Qed.
Lemma last_ep s c a m e : rev (eps s c) = (a, m) :: e -> nth_error (eps s c) (len (eps s c) - 1) = Some (a, m).
Proof. intros E. assert (Q : eps s c = rev e ++ [(a, m)]) by (rewrite <- (rev_involutive (eps s c)), E; reflexivity). rewrite Q, length_app, nth_error_app2 by (cbn; lia). cbn. now replace (len (rev e) + 1 - 1 - len (rev e)) with 0 by lia. Qed.
Theorem claims_are e : forall s, play false start e = Some s ->
  (forall c y o, In (Octet c y o) (claims start e) <-> exists j a m, nth_error (eps s c) j = Some (a, m) /\ o < m /\ y = a + o) /\
  (forall c y o, In (Over c y o) (claims start e) <-> exists j a m, In (Consumed c j y) (st_log s) /\ nth_error (eps s c) j = Some (a, m) /\ o = y - a) /\
  forall c j y, In (Consumed c j y) (st_log s) -> 0 < y <= len (p_up (st_pipe s c)) /\ exists a m, nth_error (eps s c) j = Some (a, m).
Proof.
  induction e as [|x e IH] using rev_ind; intros s P.
  - injection P as <-. cbn [claims st_log start st_pipe p_eps]. split; [|split].
    + intros c y o. split; [intros []|intros ([|j] & a & m & E & _); discriminate E].
    + intros c y o. split; [intros []|intros (j & a & m & [] & _)].
    + intros c j y [].
  - rewrite play_app in P. destruct (play false start e) as [s0|] eqn:P0; [|discriminate P]. cbn [play negb orb] in P. destruct (does s0 x) as [s1|] eqn:D; [|discriminate P]. injection P as ->. destruct (IH _ eq_refl) as (I1 & I2 & I3).
    rewrite (claims_app _ _ _ _ P0). cbn [claims]. rewrite D, app_nil_r. pose proof (play_run false _ _ _ (R_start false) P0) as R0. pose proof (told_run _ _ R0) as T0. assert (R : Run false s) by exact (R_step _ _ _ _ R0 D (fun E => False_ind _ (diff_false_true E))).
    split; [|split].
    + intros c y o. rewrite in_app_iff, I1. destruct (eps_step _ _ _ D c) as [E|[(n & -> & E)|(n & e0 & a & m & -> & E0 & E & Ep)]].
      * rewrite E. split; [intros [H|H]; [exact H|exfalso]|now left]. destruct x as [| |c0 n|c0 n|c0| | | | | | | | |]; cbn [claims_at] in H; try contradiction.
        -- apply in_map_iff in H as (q & Q & Iq). injection Q as -> _ _. apply (f_equal (@len _)) in E. destruct s0 as [f o0 l r]. cbn [does] in D. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe] in E. rewrite set_same in E. cbn [p_eps] in E. rewrite length_app in E. cbn in E. lia.
        -- destruct (rev (eps s0 c0)) as [|[a m] e0] eqn:Er; [contradiction|]. apply in_map_iff in H as (q & Q & Iq). injection Q as -> _ _. apply in_seq in Iq. destruct s0 as [f o0 l r]. cbn [st_pipe] in Er. cbn [does] in D. rewrite Er in D. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe] in E. rewrite set_same in E. cbn [p_eps] in E.
           rewrite <- (rev_involutive (p_eps (f c))), Er in E. cbn [rev] in E. apply app_inj_tail in E as [_ E]. injection E as E. lia.
        -- destruct (rev _) as [|[? ?] ?]; [contradiction|]. destruct H as [H|[]]. discriminate H.
      * rewrite E. cbn [claims_at]. split.
        -- intros [(j & a & m & N & R')|H]; [exists j, a, m; split; [now apply nth_old|exact R']|]. apply in_map_iff in H as (q & Q & Iq). apply in_seq in Iq. injection Q as <- <-. exists (len (eps s0 c)), (p_pos (st_pipe s0 c)), n. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [lia|reflexivity].
        -- intros (j & a & m & N & L & ->). destruct (Nat.lt_ge_cases j (len (eps s0 c))) as [Lj|Lj]; [rewrite (nth_error_app1 (eps s0 c) _ Lj) in N; left; exists j, a, m; auto|]. rewrite (nth_error_app2 (eps s0 c) _ Lj) in N. destruct (j - _) as [|[|?]]; try discriminate N. injection N as <- <-. right. apply in_map_iff. exists o. split; [reflexivity|]. apply in_seq. lia.
      * rewrite E, E0. cbn [claims_at]. rewrite E0, rev_app_distr. cbn [rev app]. split.
        -- intros [(j & a1 & m1 & N & L & ->)|H].
           ++ destruct (Nat.lt_ge_cases j (len e0)) as [Lj|Lj]; [rewrite nth_error_app1 in N by exact Lj; exists j, a1, m1; rewrite nth_error_app1 by exact Lj; auto|]. rewrite nth_error_app2 in N by exact Lj. destruct (j - len e0) as [|[|?]] eqn:Z; try discriminate N. injection N as <- <-. exists j, a, (m + n). rewrite nth_error_app2, Z by exact Lj. split; [reflexivity|]. split; [lia|reflexivity].
           ++ apply in_map_iff in H as (q & Q & Iq). apply in_seq in Iq. injection Q as <- <-. exists (len e0), a, (m + n). rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. lia.
        -- intros (j & a1 & m1 & N & L & ->). destruct (Nat.lt_ge_cases j (len e0)) as [Lj|Lj]; [rewrite nth_error_app1 in N by exact Lj; left; exists j, a1, m1; rewrite nth_error_app1 by exact Lj; auto|]. rewrite nth_error_app2 in N by exact Lj. destruct (j - len e0) as [|[|?]] eqn:Z; try discriminate N. injection N as <- <-.
           destruct (Nat.lt_ge_cases o m) as [Lo|Lo]; [left; exists j, a, m; rewrite nth_error_app2, Z by exact Lj; auto|]. right. apply in_map_iff. exists (o - m). split; [f_equal; lia|]. apply in_seq. lia.
    + intros c y o. rewrite in_app_iff, I2. split.
      * intros [(j & a & m & I & N & ->)|H].
        -- destruct (eps_grow _ _ _ D _ _ _ _ N) as (m' & N' & _). exists j, a, m'. split; [apply (done_step _ _ _ _ _ _ D); now left|auto].
        -- destruct x as [| |c0 n|c0 n|c0| | | | | | | | |]; cbn [claims_at] in H; try contradiction.
           ++ apply in_map_iff in H as (q & Q & _). discriminate Q.
           ++ destruct (rev _) as [|[? ?] ?]; [contradiction|]. apply in_map_iff in H as (q & Q & _). discriminate Q.
           ++ destruct (rev (eps s0 c0)) as [|[a m] e0] eqn:Er; [contradiction|]. destruct H as [H|[]]. injection H as <- <- <-. pose proof (last_ep _ _ _ _ _ Er) as N. destruct (eps_grow _ _ _ D _ _ _ _ N) as (m' & N' & _). exists (len (eps s0 c0) - 1), a, m'. split; [|auto]. apply (done_step _ _ _ _ _ _ D). right. split; [reflexivity|]. split; [reflexivity|].
              assert (len (eps s0 c0) <> 0) by (intros Z; apply length_zero_iff_nil in Z; rewrite Z in Er; discriminate Er). lia.
      * intros (j & a & m & I & N & ->). apply (done_step _ _ _ _ _ _ D) in I as [I|(-> & -> & L)].
        -- left. destruct (I3 _ _ _ I) as (_ & a1 & m1 & N1). destruct (eps_grow _ _ _ D _ _ _ _ N1) as (m2 & N2 & _). rewrite N in N2. injection N2 as <- _. exists j, a, m1. auto.
        -- right. cbn [claims_at]. destruct (rev (eps s0 c)) as [|[a1 m1] e0] eqn:Er; [apply (f_equal (@rev _)) in Er; rewrite rev_involutive in Er; rewrite Er in L; discriminate L|]. left. f_equal. pose proof (last_ep _ _ _ _ _ Er) as N1. replace (len (eps s0 c) - 1) with j in N1 by lia. destruct (eps_grow _ _ _ D _ _ _ _ N1) as (m2 & N2 & _). rewrite N in N2. injection N2 as <- _. reflexivity.
    + assert (Up : forall c, len (p_up (st_pipe s0 c)) <= len (p_up (st_pipe s c))).
      { intros c. destruct (marks_ok _ _ P0 c) as [L0 _]. assert (P : play false start (e ++ [x]) = Some s) by (rewrite play_app, P0; cbn [play negb orb]; now rewrite D). destruct (marks_ok _ _ P c) as [L1 _]. unfold marks in *. rewrite flat_map_app, length_app in L1. lia. }
      intros c j y I. apply (done_step _ _ _ _ _ _ D) in I as [I|(-> & -> & L)].
      * destruct (I3 _ _ _ I) as (Ly & a & m & N). split; [specialize (Up c); lia|]. destruct (eps_grow _ _ _ D _ _ _ _ N) as (m' & N' & _). eauto.
      * destruct (nth_error (eps s0 c) j) as [[a m]|] eqn:N; [|apply nth_error_None in N; lia]. destruct (t_eps _ _ _ T0 _ _ _ _ N) as (_ & Q1 & Q2). pose proof (t_pos _ _ _ T0 c). specialize (Up c). split; [lia|]. destruct (eps_grow _ _ _ D _ _ _ _ N) as (m' & N' & _). eauto.
Qed.

(** ** The measure *)
Theorem bound_exactly e s : play false start e = Some s -> (BoundaryOK s <-> ~ Misread e).
Proof.
  intros P. pose proof (play_run false _ _ _ (R_start false) P) as R. pose proof (told_run _ _ R) as T. destruct (claims_are _ _ P) as (C1 & C2 & C3). assert (M : forall c y o n, nth_error (marks e c) y = Some (o, n) <-> exists i a, In (Sent i c a (a + n)) (st_log s) /\ y = a + o /\ o < n) by (intros c; exact (proj2 (marks_ok _ _ P c))).
  assert (Len : forall i c a b, In (Sent i c a b) (st_log s) -> exists n, 0 < n /\ b = a + n) by (intros i c a b I; pose proof (sent_in _ _ R _ _ _ _ I); exists (b - a); lia).
  split.
  - intros (H1 & H2 & H3) (k & I & N). apply N. destruct k as [c y o|c y o]; cbn [So].
    + apply C1 in I as (j & a & m & E & L & ->). destruct (H1 _ _ _ _ E) as (i & b & J). destruct (Len _ _ _ _ J) as (n & Ln & ->). exists n. apply M. exists i, a. split; [exact J|]. split; [reflexivity|]. pose proof (H2 _ _ _ _ _ _ _ E J). lia.
    + apply C2 in I as (j & a & m & I & E & ->). destruct (H1 _ _ _ _ E) as (i & b & J). destruct (Len _ _ _ _ J) as (n & Ln & ->). pose proof (H3 _ _ _ _ _ _ _ _ I E J ltac:(lia)) as ->. exists n. split; [exact Ln|]. split; [lia|]. split; [|lia]. apply M. exists i, a. split; [exact J|]. lia.
  - intros N. assert (N' : forall k, In k (claims start e) -> ~ ~ So e k) by (intros k I X; apply N; exists k; auto).
    assert (Dec : forall k, So e k \/ ~ So e k).
    { intros [c y o|c y o]; cbn [So]; [destruct (nth_error (marks e c) y) as [[o' n']|] eqn:E; [destruct (Nat.eq_dec o' o) as [->|Q]; [left; eauto|right; intros (n & X); congruence]|right; intros (n & X); discriminate X]|].
      destruct (nth_error (marks e c) (y - 1)) as [[o' n']|] eqn:E; [|right; intros (n & _ & _ & X & _); discriminate X]. destruct (Nat.eq_dec o n') as [->|Q]; [|right; intros (n & _ & _ & X & Y); injection X as _ ->; now apply Q].
      destruct (Nat.eq_dec y 0) as [->|Ny]; [right; intros (n & _ & X & _); lia|]. destruct (Nat.eq_dec n' 0) as [->|Nn]; [right; intros (n & X & _ & _ & Y); lia|]. destruct (Nat.eq_dec o' (n' - 1)) as [->|Q]; [left; exists n'; repeat split; auto; lia|right; intros (n & _ & _ & X & Y); injection X as X1 X2; subst; now apply Q]. }
    assert (All : forall k, In k (claims start e) -> So e k) by (intros k I; destruct (Dec k) as [Q|Q]; [exact Q|destruct (N' _ I Q)]).
    assert (H1 : Starts s).
    { intros c j a m E. destruct (t_eps _ _ _ T _ _ _ _ E) as (_ & Lm & _). destruct (All (Octet c a 0)) as (n & X); [apply C1; exists j, a, m; split; [exact E|lia]|]. apply M in X as (i & a' & I & Ea & _). rewrite Nat.add_0_r in Ea. subst a'. eauto. }
    split; [exact H1|]. split.
    + intros c j a m i a' b E I L. destruct (H1 _ _ _ _ E) as (i1 & b1 & J). destruct (Len _ _ _ _ J) as (n & Ln & ->). destruct (sent_apart _ _ R _ _ _ _ _ _ _ I J) as [(-> & -> & ->)|[Q|Q]]; [|lia|pose proof (Len _ _ _ _ I) as (? & ? & ?); lia].
      destruct (Nat.le_gt_cases m n) as [Q|Q]; [lia|exfalso]. destruct (All (Octet c (a + n) n)) as (n' & X); [apply C1; exists j, a, m; auto|]. apply M in X as (i2 & a2 & J2 & Ea & L2). assert (a2 = a) as -> by lia.
      destruct (sent_apart _ _ R _ _ _ _ _ _ _ J J2) as [(_ & _ & Q2)|[Q2|Q2]]; lia.
    + intros c j x a m i a' b I E J L. destruct (H1 _ _ _ _ E) as (i1 & b1 & J1). destruct (Len _ _ _ _ J1) as (n & Ln & ->). destruct (sent_apart _ _ R _ _ _ _ _ _ _ J J1) as [(-> & -> & ->)|[Q|Q]]; [|lia|lia].
      destruct (All (Over c x (x - a))) as (n' & Ln' & Lx & X & En); [apply C2; exists j, a, m; auto|]. apply M in X as (i2 & a2 & J2 & Ea & L2). assert (a2 = a) as -> by lia.
      destruct (sent_apart _ _ R _ _ _ _ _ _ _ J1 J2) as [(_ & _ & Q2)|[Q2|Q2]]; lia.
Qed.
Theorem misread_for_good e e' s s' : play false start e = Some s -> play false s e' = Some s' -> Misread e -> Misread (e ++ e').
Proof.
  intros P P' (k & I & N). exists k. rewrite (claims_app _ _ _ _ P). split; [apply in_or_app; now left|]. intros H. apply N. pose proof (play_run false _ _ _ (R_start false) P) as R. pose proof (told_run _ _ R) as T.
  assert (Ap : forall c y, y < len (marks e c) -> nth_error (marks (e ++ e') c) y = nth_error (marks e c) y) by (intros c y L; unfold marks; rewrite flat_map_app; now apply nth_error_app1).
  destruct (claims_are _ _ P) as (C1 & C2 & C3). destruct k as [c y o|c y o]; cbn [So] in *; destruct (marks_ok _ _ P c) as [L _].
  - apply C1 in I as (j & a & m & E & Lo & ->). destruct (t_eps _ _ _ T _ _ _ _ E) as (_ & _ & Lp). pose proof (t_pos _ _ _ T c). rewrite Ap in H by lia. exact H.
  - apply C2 in I as (j & a & m & I & _ & _). destruct (C3 _ _ _ I) as (Ly & _). rewrite Ap in H by lia. exact H.
Qed.

(** ** Next to the other judgements *)
Theorem eok_end h s : Run h s -> EOK (st_log s) -> EndCorrect s.
Proof.
  intros R K c j x a m i a' b I E J L. pose proof I as I0. apply in_split in I as (u & v & Eq). rewrite Eq in K. pose proof (proj1 (eok_iff _) K u _ v eq_refl) as F. cbn [allowed_ fits] in F. apply andb_true_iff in F as [_ F].
  destruct (by_span (c, j) _) as [a1|] eqn:E1; [|discriminate F]. destruct (by_span (c, a1) _) as [[b1 i1]|] eqn:E2; [|discriminate F]. apply Nat.eqb_eq in F. subst b1. apply look_span, in_began in E1. apply look_span, in_sent in E2.
  assert (Sub : forall z, In z u -> In z (st_log s)) by (intros z Iz; rewrite Eq; apply in_or_app; now left). apply Sub in E1, E2. pose proof (began_same _ _ _ _ _ _ R E1 (proj1 (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E))) as ->.
  pose proof (sent_in _ _ R _ _ _ _ E2). destruct (sent_apart _ _ R _ _ _ _ _ _ _ J E2) as [(_ & _ & Q)|[Q|Q]]; lia.
Qed.
Theorem eok_bound h s : Run h s -> EOK (st_log s) -> (BoundaryOK s <-> Within s).
Proof. intros R K. unfold BoundaryOK. pose proof (eok_starts _ _ R K). pose proof (eok_end _ _ R K). tauto. Qed.
Theorem bound_judge s : Run true s -> EOK (st_log s) -> BoundaryOK s -> Judge s.
Proof. intros R K (H1 & H2 & _). apply (intact_judge s R K). apply (intact_two _ _ R). auto. Qed.
Theorem bound_right s : Run true s -> EOK (st_log s) -> BoundaryOK s -> Right s.
Proof. intros R K H. exact (right_sound s R (bound_judge s R K H)). Qed.

(** ** Runs *)
Definition sob (e : list act) (k : claim) : bool :=
  match k with
  | Octet c y o => match nth_error (marks e c) y with Some (o', _) => o' =? o | None => false end
  | Over c y o => match y with 0 => false | S y => match nth_error (marks e c) y with Some (o', n) => (S o' =? n) && (o =? n) | None => false end end end.
Lemma sob_ok e k : sob e k = true <-> So e k.
Proof.
  destruct k as [c y o|c [|y] o]; cbn [sob So].
  - destruct (nth_error (marks e c) y) as [[o' n]|]; [rewrite Nat.eqb_eq|]; split; [intros ->; eauto|intros (n' & E); congruence|discriminate|intros (n' & E); discriminate E].
  - split; [discriminate|intros (n & _ & L & _); lia].
  - rewrite Nat.sub_succ, Nat.sub_0_r. destruct (nth_error (marks e c) y) as [[o' n]|]; [rewrite andb_true_iff, !Nat.eqb_eq|]; split.
    + intros [<- ->]. exists (S o'). repeat split; try lia. f_equal. f_equal. lia.
    + intros (n' & L & _ & E & ->). injection E as -> ->. lia.
    + discriminate.
    + intros (n' & _ & _ & E & _). discriminate E.
Qed.
Definition misreadb (e : list act) : bool := existsb (fun k => negb (sob e k)) (claims start e).
Lemma misreadb_ok e : misreadb e = true <-> Misread e.
Proof.
  unfold misreadb, Misread. rewrite existsb_exists. split; intros (k & I & N); exists k; (split; [exact I|]).
  - intros H. apply sob_ok in H. rewrite H in N. discriminate N.
  - apply negb_true_iff, not_true_iff_false. intros H. apply N. now apply sob_ok.
Qed.
(** What can be done with a true record; whether the record is accepted,
    whether it is judged right, whether the responses are right, and
    whether the requests were read as they were written. *)
Definition Bounds (e : list act) (k j r b : bool) : Prop := exists s, play true start e = Some s /\ Run true s /\
  (k = true <-> EOK (st_log s)) /\ (j = true <-> Judge s) /\ (r = true <-> Right s) /\ (b = true <-> BoundaryOK s) /\ (b = true <-> ~ Misread e).
Definition sees e := match play true start e with Some s => Some (eokb (st_log s), judgeb s, rightb s, negb (misreadb e)) | None => None end.
Lemma bounds_by e k j r b : sees e = Some (k, j, r, b) -> Bounds e k j r b.
Proof.
  unfold sees. destruct (play true start e) as [s|] eqn:P; [|discriminate]. intros [= <- <- <- <-]. exists s. split; [exact P|]. split; [exact (play_run true e start s (R_start true) P)|]. split; [apply eokb_ok|]. split; [apply judgeb_ok|]. split; [apply rightb_ok|].
  assert (N : negb (misreadb e) = true <-> ~ Misread e) by (rewrite negb_true_iff, <- misreadb_ok; destruct (misreadb e); split; congruence). split; [|exact N]. rewrite N. symmetry. exact (bound_exactly _ _ (play_free _ _ _ _ P)).
Qed.
(** Answered early, the rest thrown away to its end, then the next. *)
Definition rest_thrown := two ++ [Begin 0 3; Say 0 0 5; Pass 0 7; End 0; Begin 0 10; End 0].
(** Too much thrown away. *)
Definition too_much_thrown := two ++ [Begin 0 3; Say 0 0 5; Pass 0 10; End 0].
Theorem bound_runs :
  Bounds early_then_next true true true true /\ Bounds rest_thrown true true true true /\ Bounds left_rest true true true true /\
  Bounds rest_taken false false true false /\ Bounds overrun true false false false /\ Bounds overrun_later true true true false /\
  Bounds short_end false false true false /\ Bounds too_much_thrown false false true false /\ Bounds crossed false false false true.
Proof. repeat split. all: apply bounds_by; vm_compute; reflexivity. Qed.
Theorem three_apart : (exists s, Run true s /\ ~ Starts s /\ Within s /\ EndCorrect s) /\ (exists s, Run true s /\ Starts s /\ ~ Within s /\ EndCorrect s) /\ exists s, Run true s /\ Starts s /\ Within s /\ ~ EndCorrect s.
Proof.
  destruct consume_runs as (_ & _ & (s1 & P1 & R1 & _ & _ & B1 & W1 & _) & _ & (s2 & P2 & R2 & _ & _ & B2 & W2 & _) & _ & (s3 & P3 & R3 & _ & _ & B3 & W3 & _)).
  assert (V : forall e s, play true start e = Some s -> existsb (fun x => match x with Consumed _ _ _ => true | _ => false end) (match play true start e with Some s => st_log s | None => [] end) = false -> EndCorrect s).
  { intros e s P N c j x a m i a' b I. exfalso. rewrite P in N. apply Bool.not_true_iff_false in N. apply N. apply existsb_exists. exists (Consumed c j x). auto. }
  split; [|split].
  - exists s2. split; [exact R2|]. split; [intros H; apply B2 in H; discriminate H|]. split; [now apply W2|]. apply (V _ _ P2). vm_compute. reflexivity.
  - exists s1. split; [exact R1|]. split; [now apply B1|]. split; [intros H; apply W1 in H; discriminate H|]. apply (V _ _ P1). vm_compute. reflexivity.
  - exists s3. assert (S3 : Starts s3) by now apply B3. assert (T3 : Within s3) by now apply W3. split; [exact R3|]. split; [exact S3|]. split; [exact T3|]. intros E. apply (proj1 (bound_exactly _ _ (play_free _ _ _ _ P3)) (conj S3 (conj T3 E))). apply misreadb_ok. vm_compute. reflexivity.
Qed.
(** Everything about the responses is right, and a request was misread. *)
Theorem later_misread : exists e s, play true start e = Some s /\ EOK (st_log s) /\ Judge s /\ Right s /\ Misread e.
Proof.
  destruct bound_runs as (_ & _ & _ & _ & _ & (s & P & _ & K & J & R & _) & _). exists overrun_later, s. split; [exact P|]. split; [now apply K|]. split; [now apply J|]. split; [now apply R|]. apply misreadb_ok. vm_compute. reflexivity.
Qed.
(** Every request read as it was written, and a response at the wrong one. *)
Theorem bound_alone : exists s, Run true s /\ BoundaryOK s /\ ~ Right s.
Proof.
  destruct bound_runs as (_ & _ & _ & _ & _ & _ & _ & _ & (s & _ & R & _ & _ & N & B & _)). exists s. split; [exact R|]. split; [now apply B|]. intros H. apply N in H. discriminate H.
Qed.
