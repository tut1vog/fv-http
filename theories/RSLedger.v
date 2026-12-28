(** One connection as its two ends have it on record, and what HCC-X1 says
    of it.

    Each end keeps its own books: for every exchange, the messages that it
    wrote or read, each under its instance (carrier and ordinal), and how
    far it got.  [observed] puts the two books side by side in the form of
    HCC-X v0.1 ([XOne.obs]); nothing in it is a judgement, and neither book
    is made from the other.

    [Linked] says of two books what the closed systems of [RefClosed],
    [RefH2Closed] and [RefH3Closed] prove: the messages read in an exchange
    are the first of those written in it, instance for instance, and the
    end of a message is read only where it was written.  It does not speak
    of verdicts.  From it follows that nothing is in conflict
    ([linked_agrees]), and [Settled] adds what makes the observation
    complete ([settled_safe]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOne XOneView XOneDec.
Import ListNotations.
Set Default Goal Selector "!".

Record line := Line { key : nat; msgs : list (iid * view1); stage : st }.
Record book := Book { out : list line; into : list line }.
Definition entries (l : list line) := flat_map (fun x => map (fun m => (key x,m)) (msgs x)) l.
Definition writes l : list (@wrec view1) := map (fun e => Wr (fst (snd e)) (Some (fst e)) (snd (snd e))) (entries l).
Definition reads l : list (@rrec view1) := map (fun p => Rd (fst p) (Some (fst (snd p))) (Some (fst (snd (snd p)))) (snd (snd (snd p)))) (indexed (entries l)).
Definition stages l := map (fun x => (key x,stage x)) l.
(** The records are complete: a book leaves out nothing of its own end. *)
Definition observed c s : @obs view1 :=
  Obs (Dir (writes (out c)) (reads (into s)) true true) (Dir (writes (out s)) (reads (into c)) true true)
    (stages (out c)) (stages (into c)) (stages (into s)) (stages (out s)) FromHF FromHF.

Definition Conflicts := Conflict vok1 final1.
Definition Agrees o := WF o /\ ~ Conflicts o.
Definition Fulfils := SafeHF vok1 vfull1 final1.
Definition Open_ := Gap vok1 vfull1 final1.

(** ** What the ends of a connection have to do with each other *)
Definition same_msg (a b : iid * view1) := fst a = fst b /\ vok1 (snd a) (snd b).
Definition Carried (w r : list line) := forall x, In x r -> msgs x <> [] \/ stage x = Ended ->
  exists y, In y w /\ key y = key x /\ (exists ms rest, msgs y = ms ++ rest /\ Forall2 same_msg ms (msgs x)) /\ (stage x = Ended -> stage y = Ended).
Definition ids l := map (fun e => fst (snd e)) (entries l).
Record Linked c s : Prop := {
  ln_keys : NoDup (map key (out c)) /\ NoDup (map key (into c)) /\ NoDup (map key (into s)) /\ NoDup (map key (out s));
  ln_asked : (forall x, In x (out c) -> msgs x <> []) /\ (forall x, In x (into s) -> msgs x <> []);
  ln_known : incl (map key (into c)) (map key (out c)) /\ incl (map key (out s)) (map key (into s));
  ln_ids : NoDup (ids (out c)) /\ NoDup (ids (into s)) /\ NoDup (ids (out s)) /\ NoDup (ids (into c));
  ln_up : Carried (out c) (into s);
  ln_down : Carried (out s) (into c);
  ln_final : forall x, In x (into c) -> length (filter (fun m => final1 (snd m)) (msgs x)) <= 1 }.

Lemma in_entries l e : In e (entries l) <-> exists x, In x l /\ fst e = key x /\ In (snd e) (msgs x).
Proof.
  unfold entries. rewrite in_flat_map. split; intros (x & I & H); exists x; (split; [exact I|]).
  - apply in_map_iff in H as (m & <- & M). auto.
  - destruct H as [K M]. apply in_map_iff. exists (snd e). split; [destruct e; cbn in *; now rewrite K|exact M].
Qed.
Lemma in_writes l y : In y (writes l) <-> exists x m, In x l /\ In m (msgs x) /\ y = Wr (fst m) (Some (key x)) (snd m).
Proof.
  unfold writes. rewrite in_map_iff. split.
  - intros (e & <- & I). apply in_entries in I as (x & I & K & M). exists x,(snd e). rewrite K. auto.
  - intros (x & m & I & M & ->). exists (key x,m). split; [reflexivity|]. apply in_entries. exists x. auto.
Qed.
Lemma in_reads l r : In r (reads l) -> exists x m, In x l /\ In m (msgs x) /\ rk r = Some (key x) /\ rs r = Some (fst m) /\ rv r = snd m /\ nth_error (entries l) (rp r) = Some (key x,m).
Proof.
  unfold reads. rewrite in_map_iff. intros ([n e] & <- & I). apply indexed_nth in I. pose proof (nth_error_In _ _ I) as J. apply in_entries in J as (x & J & K & M).
  exists x,(snd e). cbn. rewrite K. repeat (split; [auto|]). rewrite I. destruct e; cbn in *; now rewrite K.
Qed.
Lemma index_of {A} (l : list A) n a : nth_error l n = Some a -> In (n,a) (indexed l).
Proof.
  unfold indexed. assert (G : forall l b n, nth_error l n = Some a -> In (b + n,a) (combine (seq b (length l)) l)); [|exact (G l 0 n)].
  clear. induction l as [|x l IH]; intros b [|n] N; try discriminate N; cbn in *; [injection N as ->; left; f_equal; lia|right]. replace (b + S n) with (S b + n) by lia. auto.
Qed.
Lemma reads_in l x m : In x l -> In m (msgs x) -> exists r, In r (reads l) /\ rk r = Some (key x) /\ rs r = Some (fst m) /\ rv r = snd m.
Proof.
  intros I M. assert (J : In (key x,m) (entries l)) by (apply in_entries; exists x; auto). apply In_nth_error in J as (n & N).
  exists (Rd n (Some (key x)) (Some (fst m)) (snd m)). split; [|auto]. unfold reads. apply in_map_iff. exists (n,(key x,m)). split; [reflexivity|now apply index_of].
Qed.
Lemma in_wkeys {V} (d : @dir V) k : In k (wkeys d) <-> exists y, In y (w d) /\ wk y = Some k.
Proof. unfold wkeys. rewrite somes_in, in_map_iff. firstorder. Qed.
Lemma in_rkeys {V} (d : @dir V) k : In k (rkeys d) <-> exists x, In x (r d) /\ rk x = Some k.
Proof. unfold rkeys. rewrite somes_in, in_map_iff. firstorder. Qed.
Lemma writes_keys l r0 a b k : In k (wkeys (Dir (writes l) r0 a b)) <-> exists x, In x l /\ key x = k /\ msgs x <> [].
Proof.
  rewrite in_wkeys. cbn [w]. split.
  - intros (y & Y & K). apply in_writes in Y as (x & m & X & M & ->). cbn in K. injection K as K. exists x. split; [exact X|]. split; [exact K|]. intros E. rewrite E in M. destruct M.
  - intros (x & X & <- & N). destruct (msgs x) as [|m l0] eqn:E; [now destruct N|]. exists (Wr (fst m) (Some (key x)) (snd m)). split; [|reflexivity]. apply in_writes. exists x,m. rewrite E. cbn. auto.
Qed.
Lemma reads_keys l w0 a b k : In k (rkeys (Dir w0 (reads l) a b)) <-> exists x, In x l /\ key x = k /\ msgs x <> [].
Proof.
  rewrite in_rkeys. cbn [r]. split.
  - intros (y & Y & K). apply in_reads in Y as (x & m & X & M & K' & _). rewrite K in K'. injection K' as ->. exists x. split; [exact X|]. split; [reflexivity|]. intros E. rewrite E in M. destruct M.
  - intros (x & X & <- & N). destruct (msgs x) as [|m l0] eqn:E; [now destruct N|]. destruct (reads_in l x m X) as (r1 & R & K & _); [rewrite E; now left|]. exists r1. auto.
Qed.
Lemma ids_writes l : map wi (writes l) = ids l.
Proof. unfold writes, ids. rewrite map_map. reflexivity. Qed.
Lemma places l : NoDup (map rp (reads l)).
Proof.
  unfold reads. rewrite map_map. cbn [rp]. unfold indexed. generalize (entries l) as e. generalize 0 as b. intros b e. revert b.
  induction e as [|x e IH]; intros b; cbn; constructor; [|apply IH]. intros I. apply in_map_iff in I as ([n a] & E & I). cbn in E. subst n. apply combine_seq_nth in I as [L _]. lia.
Qed.
Lemma keyed_once l x y : NoDup (map key l) -> In x l -> In y l -> key x = key y -> x = y.
Proof.
  induction l as [|a l IH]; [intros _ []|]. cbn. intros N X Y E. inversion N as [|? ? A B]; subst.
  destruct X as [<-|X], Y as [<-|Y]; auto; exfalso; apply A; [rewrite E|rewrite <- E]; now apply in_map.
Qed.
Lemma stage_of l x : NoDup (map key l) -> In x l -> lookup (stages l) (key x) = Some (stage x).
Proof.
  intros N I. destruct (lookup (stages l) (key x)) as [s|] eqn:L.
  - apply lookup_in, in_map_iff in L as (y & E & J). injection E as K <-. now rewrite (keyed_once _ _ _ N I J (eq_sym K)).
  - exfalso. unfold lookup in L. destruct (find _ _) eqn:F; [discriminate|]. pose proof (find_none _ _ F (key x,stage x) (in_map _ _ _ I)) as X. cbn in X. now rewrite Nat.eqb_refl in X.
Qed.
Lemma staged l k s : lookup (stages l) k = Some s -> exists x, In x l /\ key x = k /\ stage x = s.
Proof. intros L. apply lookup_in, in_map_iff in L as (x & E & I). injection E as <- <-. eauto. Qed.
Lemma stage_keys l : map fst (stages l) = map key l.
Proof. unfold stages. now rewrite map_map. Qed.

Lemma forall2_in {A B} (R : A -> B -> Prop) l l' b : Forall2 R l l' -> In b l' -> exists a, In a l /\ R a b.
Proof. induction 1 as [|x y l l' H F IH]; [intros []|]. intros [<-|I]; [exists x; cbn; auto|]. destruct (IH I) as (a & J & K). exists a. cbn. auto. Qed.
Lemma carried_msg wl rl x m : Carried wl rl -> In x rl -> In m (msgs x) -> exists y n, In y wl /\ key y = key x /\ In n (msgs y) /\ same_msg n m.
Proof.
  intros C X M. destruct (C x X) as (y & Y & K & (ms & rest & E & F) & _); [left; intros Z; rewrite Z in M; destruct M|].
  destruct (forall2_in _ _ _ _ F M) as (n & N & S). exists y,n. rewrite E. split; [exact Y|]. split; [exact K|]. split; [apply in_or_app; now left|exact S].
Qed.
Lemma at_once {A B} (f : A -> B) l i j a b : NoDup (map f l) -> nth_error l i = Some a -> nth_error l j = Some b -> f a = f b -> i = j.
Proof.
  intros N I J E. apply (proj1 (NoDup_nth_error (map f l)) N).
  - rewrite length_map. apply nth_error_Some. congruence.
  - rewrite !nth_error_map, I, J. cbn. now rewrite E.
Qed.
Lemma carried_quiet wl rl : NoDup (ids wl) -> NoDup (ids rl) -> Carried wl rl -> ~ DirConflict vok1 (Dir (writes wl) (reads rl) true true).
Proof.
  intros Nw Nr C. apply noconf_dir; cbn [w r].
  - now rewrite ids_writes.
  - intros x y i X Y Sx Sy. cbn [r] in *. apply in_reads in X as (a & m & _ & _ & _ & Ex & _ & Px), Y as (b & n & _ & _ & _ & Ey & _ & Py).
    refine (at_once (fun e => fst (snd e)) _ _ _ _ _ Nr Px Py _). cbn. congruence.
  - intros x X. apply in_reads in X as (a & m & A & M & K & S & V & _). destruct (carried_msg _ _ _ _ C A M) as (y & n & Y & Ky & N & [I O]).
    left. exists (Wr (fst n) (Some (key y)) (snd n)). cbn. split; [apply in_writes; eauto|]. rewrite S, K, V, I, Ky. auto.
Qed.
Lemma ended_there wl rl : NoDup (map key wl) -> NoDup (map key rl) -> Carried wl rl -> ~ EndConflict (stages wl) (stages rl).
Proof.
  intros Nw Nr C (k & s & R & W & N). apply staged in R as (x & X & <- & E). destruct (C x X (or_intror E)) as (y & Y & K & _ & En).
  rewrite <- K, (stage_of _ _ Nw Y) in W. injection W as <-. exact (N (En E)).
Qed.
Lemma one_final l i j a b : length (filter (fun m : iid * view1 => final1 (snd m)) l) <= 1 -> nth_error l i = Some a -> nth_error l j = Some b -> final1 (snd a) = true -> final1 (snd b) = true -> i = j.
Proof.
  revert i j. induction l as [|x l IH]; intros i j L I J A B; [destruct i; discriminate|]. cbn in L.
  assert (Z0 : forall n c, final1 (snd x) = true -> nth_error l n = Some c -> final1 (snd c) = true -> False).
  { intros n c X N F. rewrite X in L. cbn in L. apply nth_error_In in N. assert (G : In c (filter (fun m => final1 (snd m)) l)) by (apply filter_In; auto). destruct (filter _ l); [destruct G|cbn in L; lia]. }
  destruct i as [|i], j as [|j]; cbn in I, J; auto.
  - injection I as ->. destruct (Z0 _ _ A J B).
  - injection J as ->. destruct (Z0 _ _ B I A).
  - f_equal. eapply IH; eauto. destruct (final1 (snd x)); cbn in L; lia.
Qed.
Theorem linked_agrees c s : Linked c s -> Agrees (observed c s).
Proof.
  intros [(K1 & K2 & K3 & K4) [A1 A2] [N1 N2] (I1 & I2 & I3 & I4) Up Dn Fi]. split.
  - unfold WF, DirWF, Keyed, StWF. cbn [rqs rsp cq cr sq sr w r observed]. rewrite !ids_writes, !stage_keys.
    assert (Kw : forall l, (forall x, In x l -> msgs x <> []) -> forall r0 a b k, In k (map key l) -> In k (wkeys (Dir (writes l) r0 a b))) by (intros l H r0 a b k I; apply in_map_iff in I as (x & <- & X); apply writes_keys; eauto).
    assert (Kr : forall l, (forall x, In x l -> msgs x <> []) -> forall r0 a b k, In k (map key l) -> In k (rkeys (Dir r0 (reads l) a b))) by (intros l H r0 a b k I; apply in_map_iff in I as (x & <- & X); apply reads_keys; eauto).
    split; [split; [exact I1|apply places]|]. split; [split; [exact I3|apply places]|]. split.
    { split; [intros y Y; apply in_writes in Y as (x & m & _ & _ & ->); discriminate|intros y Y; apply in_reads in Y as (x & m & _ & _ & -> & _); discriminate]. }
    repeat split; auto.
  - intros [C|[C|[C|[C|[C|C]]]]].
    + exact (carried_quiet _ _ I1 I2 Up C).
    + exact (carried_quiet _ _ I3 I4 Dn C).
    + destruct C as [(_ & k & K & N)|(_ & k & K & N)]; cbn [rsp rqs observed] in *; apply N.
      * apply writes_keys in K as (x & X & <- & _). pose proof (N2 _ (in_map key _ _ X)) as J. apply in_map_iff in J as (y & E & Y). apply reads_keys. eauto.
      * apply reads_keys in K as (x & X & <- & _). pose proof (N1 _ (in_map key _ _ X)) as J. apply in_map_iff in J as (y & E & Y). apply writes_keys. eauto.
    + destruct C as (x & y & k & X & Y & P & Kx & Ky & Fx & Fy). cbn [rsp r observed] in X, Y. apply P. clear P.
      apply in_reads in X as (a & m & A & _ & Ka & _ & Va & Pa), Y as (b & n & B & _ & Kb & _ & Vb & Pb). rewrite Kx in Ka. rewrite Ky in Kb. injection Ka as Ka. injection Kb as Kb. rewrite Va in Fx. rewrite Vb in Fy.
      assert (a = b) as <- by (apply (keyed_once _ _ _ K2 A B); congruence). clear - A Pa Pb Fx Fy Fi K2. revert Pa Pb Fi A K2. generalize (rp x) as i, (rp y) as j. unfold entries.
      induction (into c) as [|z l IH]; intros i j Pa Pb Fi A K2; [destruct A|]. cbn [flat_map] in *. cbn [map] in K2. inversion K2 as [|? ? N1 N2]; subst.
      assert (Far : forall h q, In a l -> nth_error (map (fun m => (key z,m)) (msgs z)) h = Some (key a,q) -> False).
      { intros h q I E. apply nth_error_In, in_map_iff in E as (? & E & _). injection E as E _. apply N1. rewrite E. now apply in_map. }
      assert (Near : forall h q, a = z -> nth_error (flat_map (fun x => map (fun m => (key x,m)) (msgs x)) l) h = Some (key a,q) -> False).
      { intros h q Az E. subst z. apply nth_error_In in E. apply (in_entries l) in E as (u & U & E & _). cbn in E. apply N1. rewrite E. now apply in_map. }
      destruct (Nat.lt_ge_cases i (length (map (fun m => (key z,m)) (msgs z)))) as [Li|Li], (Nat.lt_ge_cases j (length (map (fun m => (key z,m)) (msgs z)))) as [Lj|Lj].
      * rewrite nth_error_app1 in Pa, Pb by assumption. destruct A as [->|A]; [|destruct (Far _ _ A Pa)]. rewrite nth_error_map in Pa, Pb.
        destruct (nth_error (msgs a) i) eqn:Ei; [|discriminate]. destruct (nth_error (msgs a) j) eqn:Ej; [|discriminate]. injection Pa as ->. injection Pb as ->. exact (one_final _ _ _ _ _ (Fi a (or_introl eq_refl)) Ei Ej Fx Fy).
      * rewrite nth_error_app1 in Pa by assumption. rewrite nth_error_app2 in Pb by assumption. destruct A as [->|A]; [destruct (Near _ _ eq_refl Pb)|destruct (Far _ _ A Pa)].
      * rewrite nth_error_app2 in Pa by assumption. rewrite nth_error_app1 in Pb by assumption. destruct A as [->|A]; [destruct (Near _ _ eq_refl Pa)|destruct (Far _ _ A Pb)].
      * rewrite nth_error_app2 in Pa, Pb by assumption. destruct A as [->|A]; [destruct (Near _ _ eq_refl Pa)|]. enough (i - length (map (fun m => (key z,m)) (msgs z)) = j - length (map (fun m => (key z,m)) (msgs z))) by lia.
        apply IH; auto. intros u U. apply Fi. now right.
    + exact (ended_there _ _ K1 K3 Up C).
    + exact (ended_there _ _ K4 K2 Dn C).
Qed.

(** ** When the evidence is complete *)
Definition known l := forall x m, In x l -> In m (msgs x) -> vfull1 (snd m).
Definition over l := forall x, In x l -> stage x <> Going.
Definition at_key (l : list line) k y := In y l /\ key y = k.
(** Every message written was read, or its exchange broken off. *)
Definition arrived (w r : list line) := forall x m, In x w -> In m (msgs x) ->
  In (fst m) (ids r) \/ stage x = Aborted \/ exists y, at_key r (key x) y /\ stage y = Aborted.
Record Settled c s : Prop := {
  st_known : known (out c) /\ known (into s) /\ known (out s) /\ known (into c);
  st_over : over (out c) /\ over (into s) /\ over (out s) /\ over (into c);
  st_met : forall x, In x (out c) -> (exists y, at_key (into c) (key x) y) /\
    ((exists y z, at_key (into s) (key x) y /\ at_key (out s) (key x) z) \/ (stage x = Aborted /\ forall y, ~ at_key (into s) (key x) y));
  st_arrived : arrived (out c) (into s) /\ arrived (out s) (into c);
  st_final : forall x, In x (into c) -> stage x = Ended -> exists m, In m (msgs x) /\ final1 (snd m) = true }.
Lemma in_ids l i : In i (ids l) <-> exists x m, In x l /\ In m (msgs x) /\ i = fst m.
Proof.
  unfold ids. rewrite in_map_iff. split.
  - intros (e & <- & I). apply in_entries in I as (x & I & _ & M). eauto 6.
  - intros (x & m & I & M & ->). exists (key x,m). split; [reflexivity|]. apply in_entries. exists x. auto.
Qed.
Lemma taken_arrived wl rl : NoDup (map key wl) -> NoDup (map key rl) -> (Taken (Dir (writes wl) (reads rl) true true) (stages wl) (stages rl) <-> arrived wl rl).
Proof.
  intros Nw Nr. split.
  - intros T x m X M. destruct (T (Wr (fst m) (Some (key x)) (snd m))) as [(y & Y & S)|(k & K & [L|L])]; cbn [w r wi wk] in *.
    + apply in_writes. eauto.
    + left. apply in_reads in Y as (z & n & Z & N & _ & E & _). rewrite S in E. injection E as E. apply in_ids. eauto.
    + injection K as <-. right. left. rewrite (stage_of _ _ Nw X) in L. now injection L.
    + injection K as <-. right. right. apply staged in L as (z & Z & K & E). exists z. repeat split; assumption.
  - intros A y Y. cbn [w r] in *. apply in_writes in Y as (x & m & X & M & ->). cbn [wi wk]. destruct (A x m X M) as [I|[E|(z & [Z K] & E)]].
    + left. apply in_ids in I as (z & n & Z & N & E). destruct (reads_in _ _ _ Z N) as (r1 & R & _ & S & _). exists r1. rewrite S, E. auto.
    + right. exists (key x). split; [reflexivity|]. left. now rewrite (stage_of _ _ Nw X), E.
    + right. exists (key x). split; [reflexivity|]. right. now rewrite <- K, (stage_of _ _ Nr Z), E.
Qed.
Lemma closed_over l ks : NoDup (map key l) -> (forall x, In x l -> In (key x) ks) -> Closed (stages l) ks -> over l.
Proof. intros N K C x X E. destruct (C _ (K x X)) as (t & L & Z0). rewrite (stage_of _ _ N X), E in L. injection L as <-. discriminate. Qed.
Lemma over_closed l x : NoDup (map key l) -> over l -> In x l -> exists t, lookup (stages l) (key x) = Some t /\ closed t = true.
Proof. intros N O X. exists (stage x). split; [exact (stage_of _ _ N X)|]. pose proof (O x X). now destruct (stage x). Qed.
(** The candidate's verdict, read off the two books. *)
Theorem fulfils_settled c s : Linked c s -> (Fulfils (observed c s) <-> Settled c s).
Proof.
  intros L. pose proof (linked_agrees _ _ L) as [W C]. destruct L as [(K1 & K2 & K3 & K4) [A1 A2] [N1 N2] (I1 & I2 & I3 & I4) Up Dn Fi].
  assert (Met : forall x, In x (into s) -> exists y, at_key (out c) (key x) y).
  { intros x X. destruct (Up x X (or_introl (A2 x X))) as (y & Y & K & _). exists y. split; assumption. }
  assert (Kq : forall r0 a b k, In k (wkeys (Dir (writes (out c)) r0 a b)) <-> exists x, at_key (out c) k x).
  { intros r0 a b k. rewrite writes_keys. split; [intros (x & X & K & _); exists x; split; assumption|intros (x & X & K); exists x; auto]. }
  assert (Kr : forall w0 a b k, In k (rkeys (Dir w0 (reads (into s)) a b)) <-> exists x, at_key (into s) k x).
  { intros r0 a b k. rewrite reads_keys. split; [intros (x & X & K & _); exists x; split; assumption|intros (x & X & K); exists x; auto]. }
  split.
  - intros ((_ & _ & Ev & F) & _). unfold Evidence, Full in Ev. cbn [rqs rsp w r observed] in Ev. destruct Ev as (_ & _ & _ & _ & _ & _ & _ & (F1 & F2) & (F3 & F4)).
    unfold Finished in F. cbv zeta in F. cbn [rqs rsp cq cr sq sr observed] in F. destruct F as (C1 & C2 & C3 & T1 & T2 & Fn). apply taken_arrived in T1, T2; try assumption. constructor.
    + split; [|split; [|split]]; intros x m X M.
      * apply (F1 (Wr (fst m) (Some (key x)) (snd m))), in_writes. eauto.
      * destruct (reads_in _ _ _ X M) as (r1 & R & _ & _ & <-). auto.
      * apply (F3 (Wr (fst m) (Some (key x)) (snd m))), in_writes. eauto.
      * destruct (reads_in _ _ _ X M) as (r1 & R & _ & _ & <-). auto.
    + assert (S3 : over (into s) /\ over (out s)).
      { split; intros x X E.
        - destruct (Met x X) as (y & Y & Ky). destruct (C3 (key x)) as [(_ & Q & _)|(Q & _)]; [apply Kq; exists y; split; assumption| |apply Q, Kr; exists x; split; [exact X|reflexivity]].
          destruct (Q (key x) (or_introl eq_refl)) as (t & L & Z0). rewrite (stage_of _ _ K3 X), E in L. injection L as <-. discriminate.
        - pose proof (N2 _ (in_map key _ _ X)) as J. apply in_map_iff in J as (z & Kz & Z). destruct (Met z Z) as (y & Y & Ky).
          destruct (C3 (key x)) as [(_ & _ & Q)|(Q & _)]; [apply Kq; exists y; split; [exact Y|congruence]| |apply Q, Kr; exists z; split; assumption].
          destruct (Q (key x) (or_introl eq_refl)) as (t & L & Z0). rewrite (stage_of _ _ K4 X), E in L. injection L as <-. discriminate. }
      split; [|split; [exact (proj1 S3)|split; [exact (proj2 S3)|]]]; eapply closed_over; try eassumption.
      * intros x X. apply Kq. exists x. split; [exact X|reflexivity].
      * intros x X. apply Kq. pose proof (N1 _ (in_map key _ _ X)) as J. apply in_map_iff in J as (y & Ky & Y). exists y. split; assumption.
    + intros x X. assert (Kx : In (key x) (wkeys (Dir (writes (out c)) (reads (into s)) true true))) by (apply Kq; exists x; split; [exact X|reflexivity]). split.
      * destruct (C2 _ Kx) as (t & L & _). apply staged in L as (y & Y & K & _). exists y. split; assumption.
      * destruct (C3 _ Kx) as [(R & _ & Q)|(R & Ab)].
        -- left. apply Kr in R as (y & Y). destruct (Q _ (or_introl eq_refl)) as (t & L & _). apply staged in L as (z & Z & K & _). exists y,z. split; [exact Y|split; assumption].
        -- right. rewrite (stage_of _ _ K1 X) in Ab. split; [now injection Ab|]. intros y Y. apply R, Kr. eauto.
    + split; assumption.
    + intros x X E. destruct (Fn (key x)) as (y & Y & K & Fy); [now rewrite (stage_of _ _ K2 X), E|]. apply in_reads in Y as (z & m & Z & M & K' & _ & V & _). rewrite K in K'. injection K' as K'.
      rewrite (keyed_once _ _ _ K2 X Z K'). exists m. rewrite <- V. auto.
  - intros [(Kn1 & Kn2 & Kn3 & Kn4) (O1 & O2 & O3 & O4) M [T1 T2] F]. split; [|split; reflexivity]. split; [exact W|]. split; [exact C|]. split.
    + unfold Evidence, Indep, Recorded, Sourced, Traced, Full. cbn [rqs rsp pc ps wc rc w r observed].
      assert (Src : forall l x, In x (reads l) -> rs x <> None) by (intros l x X; apply in_reads in X as (a & m & _ & _ & _ & -> & _); discriminate).
      assert (Tr : forall wl rl, Carried wl rl -> forall x i, In x (reads rl) -> rs x = Some i -> In i (map wi (writes wl))).
      { intros wl rl Ca x i X S. apply in_reads in X as (a & m & A & M' & _ & E & _). rewrite S in E. injection E as ->. destruct (carried_msg _ _ _ _ Ca A M') as (y & n & Y & _ & N & [I _]).
        rewrite <- I. apply in_map_iff. exists (Wr (fst n) (Some (key y)) (snd n)). split; [reflexivity|]. apply in_writes. eauto. }
      assert (Kw : forall l, known l -> forall y, In y (writes l) -> vfull1 (wv y)) by (intros l H y Y; apply in_writes in Y as (x & m & X & M' & ->); exact (H _ _ X M')).
      assert (Kv : forall l, known l -> forall y, In y (reads l) -> vfull1 (rv y)) by (intros l H y Y; apply in_reads in Y as (x & m & X & M' & _ & _ & -> & _); exact (H _ _ X M')).
      split; [split; discriminate|]. split; [split; reflexivity|]. split; [split; reflexivity|]. split; [apply Src|]. split; [apply Src|]. split; [now apply Tr|]. split; [now apply Tr|].
      split; split; [apply Kw|apply Kv|apply Kw|apply Kv]; assumption.
    + unfold Finished. cbv zeta. cbn [rqs rsp cq cr sq sr observed]. split; [|split; [|split; [|split; [|split]]]].
      * intros k K. apply Kq in K as (x & X & <-). exact (over_closed _ _ K1 O1 X).
      * intros k K. apply Kq in K as (x & X & <-). destruct (M x X) as [(y & Y & <-) _]. exact (over_closed _ _ K2 O4 Y).
      * intros k K. apply Kq in K as (x & X & <-). destruct (M x X) as [_ [(y & z & Y & Z & Kz)|[Ab N]]].
        -- left. split; [apply Kr; eauto|]. split; intros k [<-|[]]; [destruct Y as [Y <-]; exact (over_closed _ _ K3 O2 Y)|rewrite <- Kz; exact (over_closed _ _ K4 O3 Z)].
        -- right. split; [intros R; apply Kr in R as (y & Y); exact (N y Y)|]. now rewrite (stage_of _ _ K1 X), Ab.
      * now apply taken_arrived.
      * now apply taken_arrived.
      * intros k L. apply staged in L as (x & X & <- & E). destruct (F _ X E) as (m & M' & Fm). destruct (reads_in _ _ _ X M') as (r1 & R & K & _ & V). exists r1. rewrite V. auto.
Qed.
(** What is not settled is a gap, and nothing worse. *)
Corollary unsettled_open c s : Linked c s -> ~ Settled c s -> Open_ (observed c s).
Proof.
  intros L N. pose proof (linked_agrees _ _ L) as [W C]. split; [exact W|]. split; [exact C|]. intros X. apply N, (fulfils_settled _ _ L). split; [split; [exact W|split; [exact C|exact X]]|split; reflexivity].
Qed.
