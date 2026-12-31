(** * IV1361, IV1362 (file PoolSource): what a source promises and what a proxy
      promises, with many clients

    [DMSource.EarlyConn] has one connection of a proxy and a source, each with
    its own rules, and says when what the proxy uses as a response to request
    j was made for request j ([right]).  A proxy serves many clients, over many
    connections, to servers that need not be the same program.  Here is the
    whole of that.

    Of a connection the proxy does what its rules let it do ([P]), and the
    server what its own do ([Sv c]).  With many clients there are three rules
    more.  Each is about one connection and speaks of what the proxy knows:
    - it is lent when nobody has it, and every request on it has its final
      response ([WLend]); what was left in its buffer is dropped then;
    - only he who has it writes on it, one request ([WPut]);
    - an octet is given to him who has the connection it was read from
      ([WGive]).
    No rule says whom an octet was made for: that is known to the server only,
    and it is not on the wire.

    [Whole_right]: each octet that was given to [o] was made by the server for
    a request that was sent for [o].

    - [whole_right] (IV1361): if on each connection the proxy and the server
      are right, the whole is.  The number of clients, connections and
      requests, and how the clients take turns, do not matter;
    - [whole_exact] (IV1362): if some connection can go wrong, then there is an
      execution of the whole where a client gets an octet that was not made for
      it.  So sharing asks nothing more of the two than one connection does,
      and forgives nothing: with one client a wrong response is mixed up with
      another of his own, with many it is somebody else's;
    - [once_whole], [late_whole]: with the promises of [EarlySafe], for a
      source that is silent after its final response, and for one that is not.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Arguments fins : simpl never.
Definition set_at {A : Type} (f : nat -> A) (c : nat) (v : A) : nat -> A := fun c' => if c' =? c then v else f c'.
Lemma set_same {A : Type} (f : nat -> A) c v : set_at f c v c = v. Proof. unfold set_at. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma set_other {A : Type} (f : nat -> A) c v c' : c' <> c -> set_at f c v c' = f c'. Proof. unfold set_at. destruct (Nat.eqb_spec c' c); congruence. Qed.

Section WHOLE.
Variables (P : proxy) (Sv : nat -> source) (O : Type).
(** [O]: a request of a client, so whom something is for. *)
Record whole := Whole {
  w_p : nat -> list pev;             (* what the proxy did on each connection *)
  w_s : nat -> list sev;             (* and the server at its other end *)
  w_sent : nat -> list O;            (* whom each request on it was sent for *)
  w_has : nat -> option O;           (* who has it *)
  w_buf : nat -> list nat;           (* the octets read and not dropped, by their places in the stream *)
  w_gave : list (O * nat * nat) }.   (* what was given: to whom, from which connection, which octet *)
Definition whole0 : whole := Whole (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => None) (fun _ => []) [].
Definition is_put (e : pev) : bool := match e with Put _ => true | _ => false end.
Inductive wstep (g : whole) : whole -> Prop :=
| WLend c o : w_has g c = None -> fins (gots (w_p g c)) = length (w_sent g c) ->
    wstep g (Whole (w_p g) (w_s g) (set_at (w_sent g) c (w_sent g c ++ [o])) (set_at (w_has g) c (Some o)) (set_at (w_buf g) c []) (w_gave g))
| WPut c o p : w_has g c = Some o -> S (p_no p) = length (w_sent g c) -> joint P (Sv c) (w_p g c ++ [Put p]) (w_s g c) ->
    wstep g (Whole (set_at (w_p g) c (w_p g c ++ [Put p])) (w_s g) (w_sent g) (w_has g) (w_buf g) (w_gave g))
| WRead c e : is_put e = false -> joint P (Sv c) (w_p g c ++ [e]) (w_s g c) ->
    wstep g (Whole (set_at (w_p g) c (w_p g c ++ [e])) (w_s g) (w_sent g) (w_has g)
      (set_at (w_buf g) c (match e with Got _ _ => length (gots (w_p g c)) :: w_buf g c | _ => w_buf g c end)) (w_gave g))
| WServer c e : joint P (Sv c) (w_p g c) (w_s g c ++ [e]) ->
    wstep g (Whole (w_p g) (set_at (w_s g) c (w_s g c ++ [e])) (w_sent g) (w_has g) (w_buf g) (w_gave g))
| WGive c o m : w_has g c = Some o -> In m (w_buf g c) -> wstep g (Whole (w_p g) (w_s g) (w_sent g) (w_has g) (w_buf g) ((o, c, m) :: w_gave g))
| WBack c : wstep g (Whole (w_p g) (w_s g) (w_sent g) (set_at (w_has g) c None) (w_buf g) (w_gave g)).
Inductive wrun : whole -> Prop := W0 : wrun whole0 | WS g g' : wrun g -> wstep g g' -> wrun g'.

Definition Whole_right (g : whole) : Prop := forall o c m, In (o, c, m) (w_gave g) ->
  exists i j, nth_error (emits (w_s g c)) m = Some i /\ i_cause i = Some j /\ nth_error (w_sent g c) j = Some o.

Hypothesis Or : orderly P.
(** What is kept, of one connection. *)
Record On_conn (g : whole) (c : nat) : Prop := mkOnConn {
  oc_joint : joint P (Sv c) (w_p g c) (w_s g c);
  oc_puts : forall p, In p (puts (w_p g c)) -> p_no p < length (w_sent g c);
  oc_fins : fins (gots (w_p g c)) <= length (w_sent g c);
  oc_has : forall o, w_has g c = Some o -> exists l, w_sent g c = l ++ [o] /\ length l <= fins (gots (w_p g c)) /\ forall m, In m (w_buf g c) -> nth_error (claims (w_p g c)) m = Some (length l);
  oc_gave : forall o m, In (o, c, m) (w_gave g) -> exists j, nth_error (claims (w_p g c)) m = Some j /\ nth_error (w_sent g c) j = Some o }.
Lemma claims_gots h : length (claims h) = length (gots h). Proof. unfold claims, gots. induction h as [|[]]; cbn; auto. Qed.
Lemma nth_front {A : Type} (l l' : list A) n x : nth_error l n = Some x -> nth_error (l ++ l') n = Some x.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma got_claim ph sh c j k : joint P (Sv c) (ph ++ [Got j k]) sh -> j = fins (gots ph) /\ exists p, In p (puts ph) /\ p_no p = j.
Proof. intros J. destruct (proj1 (joint_said _ _ _ _ J)) as [E|H]; [destruct ph; discriminate E|]. split; [exact (or_order _ Or _ _ _ H)|exact (or_wait _ Or _ _ _ H)]. Qed.

Lemma conn_step g g' : wstep g g' -> (forall c, On_conn g c) -> forall c, On_conn g' c.
Proof.
  intros X K c'. destruct X as [c o Hn Hf|c o p Ho Np J|c e Ne J|c e J|c o m Ho Hm|c].
  - destruct (K c') as [A B C D E]. destruct (Nat.eq_dec c' c) as [->|N]; [|split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?(set_other _ _ _ _ N); assumption].
    split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same; [exact A|intros p I; rewrite length_app; pose proof (B p I); cbn [length]; lia|rewrite length_app; cbn [length]; lia| |].
    + intros o' Q. injection Q as <-. exists (w_sent g c). split; [reflexivity|]. split; [lia|intros m []].
    + intros o' m I. destruct (E _ _ I) as (j & E1 & E2). exists j. split; [exact E1|apply nth_front; exact E2].
  - destruct (K c') as [A B C D E]. destruct (Nat.eq_dec c' c) as [->|N]; [|split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?(set_other _ _ _ _ N); assumption].
    split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same; rewrite ?gots_app, ?claims_app, ?puts_app; cbn [gots claims puts flat_map app]; rewrite ?app_nil_r; try assumption.
    intros q I. apply in_app_or in I as [I|[<-|[]]]; [exact (B _ I)|lia].
  - destruct (K c') as [A B C D E]. destruct (Nat.eq_dec c' c) as [->|N]; [|split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?(set_other _ _ _ _ N); assumption].
    destruct e as [p|k|j k|]; [discriminate Ne| | |];
      try (split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same; rewrite ?gots_app, ?claims_app, ?puts_app; cbn [gots claims puts flat_map app]; rewrite ?app_nil_r; assumption).
    destruct (got_claim _ _ _ _ _ J) as (Ej & p & I & Np). pose proof (B _ I) as Lt.
    split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same; rewrite ?gots_app, ?claims_app, ?puts_app, ?fins_app; cbn [gots claims puts flat_map app]; rewrite ?app_nil_r; try assumption.
    + assert (fins [k] <= 1) by (clear; unfold fins; destruct k; cbn; auto). lia.
    + intros o Q. destruct (D _ Q) as (l & D1 & D2 & D3). exists l. split; [exact D1|]. split; [lia|]. intros m [<-|M]; [|apply nth_front; auto].
      rewrite <- claims_gots, nth_error_app2, Nat.sub_diag by lia. cbn. f_equal. rewrite D1, length_app in Lt. cbn in Lt. lia.
    + intros o m M. destruct (E _ _ M) as (j' & E1 & E2). exists j'. split; [apply nth_front; exact E1|exact E2].
  - destruct (K c') as [A B C D E]. destruct (Nat.eq_dec c' c) as [->|N]; split; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?(set_other _ _ _ _ N); assumption.
  - destruct (K c') as [A B C D E]. split; cbn [w_p w_s w_sent w_has w_buf w_gave]; try assumption. intros o' m' [Q|I]; [|exact (E _ _ I)]. injection Q as <- <- <-.
    destruct (D _ Ho) as (l & D1 & _ & D3). exists (length l). split; [exact (D3 _ Hm)|]. rewrite D1, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - destruct (K c') as [A B C D E]. split; cbn [w_p w_s w_sent w_has w_buf w_gave]; try assumption. destruct (Nat.eq_dec c' c) as [->|N]; [rewrite set_same; discriminate|rewrite (set_other _ _ _ _ N); exact D].
Qed.
Lemma conn_all g : wrun g -> forall c, On_conn g c.
Proof.
  induction 1 as [|g g' _ IH X]; [|exact (conn_step _ _ X IH)]. intros c. split; cbn; [apply J0|intros p []|apply le_n|discriminate|intros o m []].
Qed.
(** IV1361 *)
Theorem whole_right g : (forall c ph sh, joint P (Sv c) ph sh -> right ph sh) -> wrun g -> Whole_right g.
Proof.
  intros H R o c m I. destruct (conn_all _ R c) as [J _ _ _ E]. destruct (E _ _ I) as (j & E1 & E2). destruct (H _ _ _ J _ _ E1) as (i & I1 & I2). exists i, j. auto.
Qed.
Theorem once_whole g : (forall c, gives begun (Sv c) /\ gives once (Sv c)) -> wrun g -> Whole_right g.
Proof. intros H. apply whole_right. intros c ph sh. destruct (H c). apply right_once; assumption. Qed.
Theorem late_whole g : bare P -> (forall c, gives begun (Sv c) /\ gives late (Sv c)) -> wrun g -> Whole_right g.
Proof. intros B H. apply whole_right. intros c ph sh. destruct (H c). apply right_late; try assumption. apply bare_runs; assumption. Qed.

(** ** The other way: each execution on one connection is one of the whole *)
Variable f : nat -> O.
Hypothesis Inj : forall a b, f a = f b -> a = b.
(** Each request is that of another client, and what is read is given at once. *)
Record Shown (c : nat) (ph : list pev) (sh : list sev) (g : whole) (n : nat) : Prop := mkShown {
  sn_run : wrun g;
  sn_p : w_p g c = ph;
  sn_s : w_s g c = sh;
  sn_sent : w_sent g c = map f (seq 0 n);
  sn_has : forall n', n = S n' -> w_has g c = Some (f n') /\ exists p, In p (puts ph) /\ p_no p = n';
  sn_gave : forall m j, nth_error (claims ph) m = Some j -> In (f j, c, m) (w_gave g) }.
Lemma shown c ph sh : joint P (Sv c) ph sh -> exists g n, Shown c ph sh g n.
Proof.
  intros J. induction J as [|ph sh p J (g & n & X) H|ph sh i J (g & n & X) H N|ph sh j k J (g & n & X) H N|ph sh J (g & n & X) H|ph sh p J (g & n & X) H N|ph sh i J (g & n & X) H|ph sh J (g & n & X) H].
  - exists whole0, 0. split; try reflexivity; [constructor|discriminate|intros [|m] j E; discriminate E].
  - pose proof (JPut _ _ _ _ _ J H) as J'. destruct X as [R Ep Es Et Eh Eg]. pose proof (conn_all _ R c) as K. pose proof (oc_fins _ _ K) as F. rewrite Ep, Et, length_map, length_seq in F.
    pose proof (or_turn _ Or _ _ H) as T.
    assert (Lo : forall n', n = S n' -> n' <= p_no p).
    { intros n' En. destruct (Eh _ En) as (_ & q & Iq & <-). pose proof (or_row _ Or _ H) as Rw. rewrite puts_app in Rw. exact (proj1 (row_last _ _ Rw) _ Iq). }
    assert (St : forall g1, wrun g1 -> w_p g1 c = ph -> w_s g1 c = sh -> w_sent g1 c = map f (seq 0 (S (p_no p))) -> w_has g1 c = Some (f (p_no p)) -> w_gave g1 = w_gave g -> exists g' n', Shown c (ph ++ [Put p]) sh g' n').
    { intros g1 R1 P1 S1 T1 H1 G1. exists (Whole (set_at (w_p g1) c (w_p g1 c ++ [Put p])) (w_s g1) (w_sent g1) (w_has g1) (w_buf g1) (w_gave g1)), (S (p_no p)).
      split; [eapply WS; [exact R1|]; refine (WPut _ c (f (p_no p)) p H1 _ _); [rewrite T1, length_map, length_seq; reflexivity|rewrite P1, S1; exact J']|..]; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?P1; try assumption; try reflexivity.
      - intros n' En. injection En as <-. split; [exact H1|]. exists p. rewrite puts_app, in_app_iff. cbn [puts flat_map app In]. auto.
      - intros m j E. rewrite claims_app in E. cbn [claims flat_map app] in E. rewrite app_nil_r in E. rewrite G1. auto. }
    destruct (Nat.eq_dec n (S (p_no p))) as [En|Nn].
    + destruct (Eh _ En) as (Hh & _). apply (St g); auto. rewrite Et, En. reflexivity.
    + assert (n = p_no p) as En by (destruct n as [|n']; [lia|specialize (Lo _ eq_refl); lia]). assert (Hf : fins (gots ph) = n) by lia.
      set (g1 := Whole (w_p g) (w_s g) (w_sent g) (set_at (w_has g) c None) (w_buf g) (w_gave g)). assert (R1 : wrun g1) by (eapply WS; [exact R|apply WBack]).
      eapply (St (Whole (w_p g1) (w_s g1) (set_at (w_sent g1) c (w_sent g1 c ++ [f (p_no p)])) (set_at (w_has g1) c (Some (f (p_no p)))) (set_at (w_buf g1) c []) (w_gave g1))); cbn [w_p w_s w_sent w_has w_buf w_gave g1]; rewrite ?set_same; auto.
      * eapply WS; [exact R1|]. refine (WLend g1 c (f (p_no p)) _ _); cbn [w_p w_s w_sent w_has g1]; [apply set_same|]. rewrite Ep, Et, length_map, length_seq. exact Hf.
      * rewrite Et, En, seq_S, map_app. reflexivity.
  - pose proof (JCome _ _ _ _ _ J H N) as J'. destruct X as [R Ep Es Et Eh Eg]. eexists _, n. split; [eapply WS; [exact R|]; refine (WRead _ c (Come (i_kind i)) eq_refl _); rewrite Ep, Es; exact J'|..]; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?Ep; auto; rewrite ?puts_app, ?claims_app; cbn [puts claims flat_map app]; rewrite ?app_nil_r; auto.
  - pose proof (JGot _ _ _ _ _ _ J H N) as J'. destruct X as [R Ep Es Et Eh Eg]. pose proof (got_claim _ _ _ _ _ J') as (Ej & p & I & Np).
    pose proof (oc_puts _ _ (conn_all _ R c) p) as Lt. rewrite Ep, Et, length_map, length_seq in Lt. specialize (Lt I).
    destruct n as [|n']; [lia|]. destruct (Eh _ eq_refl) as (Hh & q & Iq & Nq).
    assert (j = n') as ->. { pose proof (put_turn _ _ _ Or (proj1 (joint_said _ _ _ _ J)) Iq). lia. }
    set (g1 := Whole (set_at (w_p g) c (w_p g c ++ [Got n' k])) (w_s g) (w_sent g) (w_has g) (set_at (w_buf g) c (length (gots (w_p g c)) :: w_buf g c)) (w_gave g)).
    assert (R1 : wrun g1) by (eapply WS; [exact R|]; refine (WRead _ c (Got n' k) eq_refl _); rewrite Ep, Es; exact J').
    exists (Whole (w_p g1) (w_s g1) (w_sent g1) (w_has g1) (w_buf g1) ((f n', c, length (gots ph)) :: w_gave g1)), (S n').
    split; [eapply WS; [exact R1|]; apply WGive; [exact Hh|]; cbn; rewrite set_same, Ep; left; reflexivity|..]; cbn [w_p w_s w_sent w_has w_buf w_gave g1]; rewrite ?set_same, ?Ep; auto.
    + rewrite puts_app. cbn [puts flat_map app]. rewrite app_nil_r. exact Eh.
    + intros m j E. rewrite claims_app in E. destruct (Nat.lt_ge_cases m (length (claims ph))) as [L|L]; [rewrite nth_error_app1 in E by exact L; right; auto|].
      rewrite nth_error_app2 in E by exact L. destruct (m - length (claims ph)) as [|x] eqn:D; [|destruct x; discriminate E]. cbn in E. injection E as <-. left. rewrite <- claims_gots. f_equal. lia.
  - pose proof (JLeave _ _ _ _ J H) as J'. destruct X as [R Ep Es Et Eh Eg]. eexists _, n. split; [eapply WS; [exact R|]; refine (WRead _ c Leave eq_refl _); rewrite Ep, Es; exact J'|..]; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?Ep; auto; rewrite ?puts_app, ?claims_app; cbn [puts claims flat_map app]; rewrite ?app_nil_r; auto.
  - pose proof (JTake _ _ _ _ _ J H N) as J'. destruct X as [R Ep Es Et Eh Eg]. eexists _, n. split; [eapply WS; [exact R|]; refine (WServer _ c (Take p) _); rewrite Ep, Es; exact J'|..]; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?Es; auto.
  - pose proof (JEmit _ _ _ _ _ J H) as J'. destruct X as [R Ep Es Et Eh Eg]. eexists _, n. split; [eapply WS; [exact R|]; refine (WServer _ c (Emit i) _); rewrite Ep, Es; exact J'|..]; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?Es; auto.
  - pose proof (JShut _ _ _ _ J H) as J'. destruct X as [R Ep Es Et Eh Eg]. eexists _, n. split; [eapply WS; [exact R|]; refine (WServer _ c Shut _); rewrite Ep, Es; exact J'|..]; cbn [w_p w_s w_sent w_has w_buf w_gave]; rewrite ?set_same, ?Es; auto.
Qed.
Lemma shown_right c ph sh : joint P (Sv c) ph sh -> exists g n, wrun g /\ w_sent g c = map f (seq 0 n) /\ (Whole_right g -> right ph sh).
Proof.
  intros J. destruct (shown _ _ _ J) as (g & n & [R Ep Es Et _ Eg]). exists g, n. split; [exact R|]. split; [exact Et|]. intros H m j E.
  destruct (H _ _ _ (Eg _ _ E)) as (i & j' & I1 & I2 & I3). rewrite Es in I1. exists i. split; [exact I1|]. rewrite I2. f_equal.
  rewrite Et, nth_error_map in I3. destruct (nth_error (seq 0 n) j') as [x|] eqn:Q; [|discriminate I3]. injection I3 as I3. apply Inj in I3 as ->.
  assert (L : j' < n) by (rewrite <- (length_seq n 0); apply nth_error_Some; congruence). rewrite (nth_error_nth' _ 0) in Q by (rewrite length_seq; exact L). rewrite seq_nth in Q by exact L. injection Q as <-. reflexivity.
Qed.
Theorem whole_wrong c ph sh : joint P (Sv c) ph sh -> ~ right ph sh -> exists g n, wrun g /\ w_sent g c = map f (seq 0 n) /\ ~ Whole_right g.
Proof. intros J N. destruct (shown_right _ _ _ J) as (g & n & R & A & C). exists g, n. split; [exact R|]. split; [exact A|]. intros H. exact (N (C H)). Qed.
(** IV1362 *)
Theorem whole_exact : (forall g, wrun g -> Whole_right g) <-> forall c ph sh, joint P (Sv c) ph sh -> right ph sh.
Proof.
  split; [|intros H g; exact (whole_right g H)]. intros H c ph sh J. destruct (shown_right _ _ _ J) as (g & n & R & _ & C). exact (C (H _ R)).
Qed.
End WHOLE.
