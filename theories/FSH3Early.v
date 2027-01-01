(** * FS-III-A, FS48: an early response does not depend on what has not
      come

    A server may answer before it has the whole of the request (RFC 9114
    §4.1).  What it has answered must then not depend on the rest.  That
    is not said here by a flag of the execution.  It is a comparison of
    two executions:

    - [seen h]: what the server has seen and done in [h], in order: the
      octets that have come on each lane, the ends that it was told of,
      and its own acts.  What the client has written and what has not
      come is no part of it, nor is the client's state;
    - [known_]: this settles all that the transport holds of the server's
      side, its table of responses, and what it has decoded;
    - [acts_local]: so after two executions with the same [seen] the same
      acts of the server are possible;
    - [duty_blind]: and the same of them conform, whichever reading is
      taken;
    - [hidden], [unseen_tail]: what the client does, and what comes to
      the client, leaves [seen] as it is.

    A server is a set of executions, closed under beginnings and under
    what is not its own ([Server]).  [Independent B]: what it may do next
    goes by [seen] alone.

    - [independent_iff]: that is so exactly if the server is given by a
      relation between what it has seen and what it does.  The relation is
      where the state of the application and the choices that the protocol
      leaves are; it is fixed when two executions are compared;
    - [not_come_blind], [not_sent_blind]: of such a server, with two
      requests that differ only where they have not come, and with the
      request not written yet, the same responses;
    - [first_difference]: of a server that always makes the same choice,
      two executions first differ, to it, in something that came.

    [no_trace_property]: [Independent] is no property of single
    executions, so nothing that is asked of a connection ([FSH3Conf.Conf])
    can have it in it.  It is asked of the server apart. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3End HFXBackH3 HXMade3 FSH3Local FSH3Conf FSH3Stage.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What the server sees *)
Inductive sight := Came (i : nat) (b : bytes) | Over_ (i : nat) | Did (e : sev).
Definition acts (e : sev) : bool := match e with
  | SApply _ | SOf (MMake _) | SOf (MPut _ _) => true
  | SOf (MConn (CX (XArrive _ _ _))) | SOf (MConn (CEnd _ _)) => false
  | SOf (MConn x) => by_c AtServer x end.
Definition xof (e : sev) : option xev := match e with SOf (MPut _ (CX x)) | SOf (MConn (CX x)) => Some x | _ => None end.
Definition after (s : ist) (e : sev) : ist := match xof e with Some x => xnext s x | None => s end.
Definition shows (s : ist) (e : sev) : list sight := match e with
  | SOf (MConn (CX (XArrive AtClient i m))) => [Came i (firstn m (skipn (x_come s AtClient i) (x_txt s AtClient i)))]
  | SOf (MConn (CEnd AtServer i)) => [Over_ i]
  | _ => if acts e then [Did e] else [] end.
Fixpoint seen_ (s : ist) (h : list sev) : list sight := match h with [] => [] | e :: r => shows s e ++ seen_ (after s e) r end.
Definition seen : list sev -> list sight := seen_ ist0.
Definition then_ (s : ist) (h : list sev) : ist := fold_left after h s.
Lemma seen_app_ a b : forall s, seen_ s (a ++ b) = seen_ s a ++ seen_ (then_ s a) b.
Proof. induction a as [|e a IH]; intros s; [reflexivity|]. cbn [app seen_]. rewrite IH, app_assoc. reflexivity. Qed.
Lemma xstep_next s e s' : XStep s e s' -> s' = xnext s e. Proof. intros S. now inversion S. Qed.
Lemma mrun_last m e s' : MRun (m ++ [e]) s' -> exists s, MRun m s /\ match e with
  | MMake src => s' = s /\ x_live s AtServer = true /\ Named src
  | MPut n e => CStep s e s' /\ carries e = true /\ n < len (makes m)
  | MConn e => CStep s e s' /\ carries e = false end.
Proof. intros R. inversion R as [E|t s src M L N E|t s n x s1 M S C L E|t s x s1 M S C E]; [destruct m; discriminate E| | |]; apply app_inj_tail in E as [-> <-]; eauto 8. Qed.
Lemma mrun_det m s s' : MRun m s -> MRun m s' -> s = s'.
Proof. intros A B. exact (xrun_det _ _ _ (crun_x _ _ (under_run _ _ A)) (crun_x _ _ (under_run _ _ B))). Qed.
Lemma srun_then h s : SRun h s -> s = then_ ist0 h.
Proof.
  induction 1 as [|h s e s' R IH M|h s i R IH L D]; [reflexivity| |]; unfold then_ in *; rewrite fold_left_app; cbn [fold_left]; rewrite <- IH; [|reflexivity].
  apply mrun_last in M as (s0 & M & S). rewrite (mrun_det _ _ _ M (srun_m _ _ R)) in S. destruct e as [src|n e|e]; [apply S| |]; destruct S as [S _]; (inversion S; subst; [now apply xstep_next|reflexivity..]).
Qed.
Lemma seen_snoc h e s : SRun h s -> seen (h ++ [e]) = seen h ++ shows s e.
Proof. intros R. unfold seen. rewrite seen_app_, <- (srun_then _ _ R). cbn [seen_]. now rewrite app_nil_r. Qed.

(** ** What that settles *)
Definition dx (a : sight) : option xev := match a with Did e => xof e | _ => None end.
Definition k_out (i : nat) (v : list sight) : bytes := flat_map (fun a => match dx a with Some (XSay _ j b _ _) => if i =? j then b else [] | _ => [] end) v.
Definition k_in (i : nat) (v : list sight) : bytes := flat_map (fun a => match a with Came j b => if i =? j then b else [] | _ => [] end) v.
Definition k_took (i : nat) (v : list sight) : bytes := flat_map (fun a => match dx a with Some (XRead _ j b _) => if i =? j then b else [] | _ => [] end) v.
Definition k_fin (i : nat) (v : list sight) : bool := existsb (fun a => match dx a with Some (XFin _ j) => i =? j | _ => false end) v.
Definition k_reset (i : nat) (v : list sight) : bool := existsb (fun a => match dx a with Some (XReset _ j) => i =? j | _ => false end) v.
Definition k_stop (i : nat) (v : list sight) : bool := existsb (fun a => match dx a with Some (XStop _ j) => i =? j | _ => false end) v.
Definition k_gone (v : list sight) : bool := existsb (fun a => match dx a with Some (XRefuse _ _) | Some (XLeave _) => true | _ => false end) v.
Definition k_makes (v : list sight) : list (option nat) := flat_map (fun a => match a with Did (SOf (MMake src)) => [src] | _ => [] end) v.
Definition k_dec (i : nat) (v : list sight) : bool := existsb (fun a => match dx a with Some (XDec _ (Deliver s _ _) _) => stream s =? i | _ => false end) v.
Record Known (v : list sight) (h : list sev) (s : ist) : Prop := {
  kn_out : forall i, x_txt s AtServer i = k_out i v;
  kn_in : forall i, firstn (x_come s AtClient i) (x_txt s AtClient i) = k_in i v;
  kn_come : forall i, x_come s AtClient i <= len (x_txt s AtClient i);
  kn_took : forall i, x_took s AtClient i = len (k_took i v);
  kn_fin : forall i, x_fin s AtServer i = k_fin i v;
  kn_reset : forall i, x_reset s AtServer i = k_reset i v;
  kn_stop : forall i, x_stop s AtClient i = k_stop i v;
  kn_live : x_live s AtServer = negb (k_gone v);
  kn_makes : makes (bare h) = k_makes v;
  kn_dec : forall i, decoded i (wire h) = k_dec i v }.
Lemma firstn_more {A} n m (l : list A) : firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof. revert l. induction n as [|n IH]; intros [|x l]; cbn; [reflexivity|reflexivity|now rewrite firstn_nil|now rewrite IH]. Qed.
Lemma known_quiet v h s e s' : Known v h s -> (forall i, x_txt s' AtServer i = x_txt s AtServer i /\ x_come s' AtClient i = x_come s AtClient i /\ (exists z, x_txt s' AtClient i = x_txt s AtClient i ++ z) /\ x_took s' AtClient i = x_took s AtClient i /\
    x_fin s' AtServer i = x_fin s AtServer i /\ x_reset s' AtServer i = x_reset s AtServer i /\ x_stop s' AtClient i = x_stop s AtClient i) -> x_live s' AtServer = x_live s AtServer -> makes (bare [e]) = [] -> (forall i, decoded i (wire [e]) = false) -> Known v (h ++ [e]) s'.
Proof.
  intros [K1 K2 K3 K4 K5 K6 K7 K8 K9 K10] Q L M D. split; try (intros i; destruct (Q i) as (Q1 & Q2 & (z & Q3) & Q4 & Q5 & Q6 & Q7)).
  - now rewrite Q1. - rewrite Q2, Q3, firstn_app. replace (x_come s AtClient i - len (x_txt s AtClient i)) with 0 by (specialize (K3 i); lia). cbn [firstn]. rewrite app_nil_r. apply K2. - rewrite Q2, Q3, length_app. specialize (K3 i). lia.
  - now rewrite Q4. - now rewrite Q5. - now rewrite Q6. - now rewrite Q7. - now rewrite L. - rewrite bare_app, makes_app, M, app_nil_r. exact K9. - rewrite wire_app, decoded_app, D, orb_false_r. apply K10.
Qed.
Local Ltac quiet_ := refine (known_quiet _ _ _ _ _ ltac:(eassumption) _ _ _ _); [intros q; cbn [xnext x_txt x_come x_took x_fin x_reset x_stop]; unfold at_lane; cbn [same_side opposite andb]; repeat split; try (exists []; now rewrite app_nil_r); try (destruct (q =? _) eqn:Qi; [apply Nat.eqb_eq in Qi as ->; eauto|exists []; now rewrite app_nil_r])|reflexivity|reflexivity|intros q; reflexivity].
Local Ltac mine_ := match goal with K : Known _ _ _ |- _ => destruct K as [K1 K2 K3 K4 K5 K6 K7 K8 K9 K10] end; split; try (let q := fresh "q" in intros q);
  unfold k_out, k_in, k_took, k_fin, k_reset, k_stop, k_gone, k_makes, k_dec in *; rewrite ?flat_map_app, ?existsb_app, ?bare_app, ?makes_app, ?wire_app, ?decoded_app; cbn [shows acts by_c by_x xnext x_txt x_come x_took x_fin x_reset x_stop x_live]; unfold at_lane, at_side; cbn [same_side opposite andb flat_map existsb dx xof bare wire under makes app decoded orb];
  rewrite ?app_nil_r, ?orb_false_r; try (destruct (_ =? _) eqn:Qi; [apply Nat.eqb_eq in Qi; subst|]); rewrite ?app_nil_r, ?orb_false_r, ?orb_true_r, ?length_app; auto.
Theorem known_ h s : SRun h s -> Known (seen h) h s.
Proof.
  induction 1 as [|h s e s' R IH M|h s i R IH L D].
  - split; reflexivity || (intros; cbn; lia).
  - rewrite (seen_snoc _ _ _ R). apply mrun_last in M as (s0 & M & S). rewrite (mrun_det _ _ _ M (srun_m _ _ R)) in S. destruct e as [src|n e|e].
    + destruct S as (-> & _). mine_. now rewrite K9.
    + destruct S as (S & C & _). destruct e as [[[] i txt u fs| | | | | | | |]|w x|w x]; try discriminate C. inversion S as [x s1 X| |]; subst. apply xstep_next in X as ->. mine_; now rewrite ?K1, ?K9.
    + destruct S as (S & C). inversion S as [x s1 X|w i L1 S1 F1 T1|w i L1]; subst.
      * pose proof (xstep_next _ _ _ X) as ->. destruct x as [[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]; cbn [shows acts by_c by_x same_side]; rewrite ?app_nil_r; try quiet_; try solve [mine_; rewrite ?K1, ?K4, ?K5, ?K6, ?K7, ?K8, ?K10; reflexivity].
        inversion X; subst. mine_. rewrite firstn_more, K2. reflexivity.
      * destruct w; cbn [shows acts by_c same_side]; rewrite ?app_nil_r; [quiet_|]. mine_.
      * destruct w; cbn [shows acts by_c same_side]; rewrite ?app_nil_r; [quiet_|]. mine_.
  - rewrite (seen_snoc _ _ _ R). cbn [shows acts]. mine_.
Qed.

(** ** The same acts are possible *)
Lemma mstep h s e s' : SRun h s -> match e with
  | MMake src => s' = s /\ x_live s AtServer = true /\ Named src
  | MPut n e => CStep s e s' /\ carries e = true /\ n < len (makes (bare h))
  | MConn e => CStep s e s' /\ carries e = false end -> SRun (h ++ [SOf e]) s'.
Proof. intros R H. apply (S_of _ s); [exact R|]. apply srun_m in R. destruct e; [destruct H as (-> & L & N); now constructor|destruct H as (S & C & L)|destruct H as (S & C)]; econstructor; eauto. Qed.
Theorem acts_local h1 s1 h2 s2 e s1' : SRun h1 s1 -> SRun h2 s2 -> seen h1 = seen h2 -> acts e = true -> SRun (h1 ++ [e]) s1' -> exists s2', SRun (h2 ++ [e]) s2'.
Proof.
  intros R1 R2 E A R. pose proof (known_ _ _ R1) as [K1 K2 K3 K4 K5 K6 K7 K8 K9 K10]. pose proof (known_ _ _ R2) as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10]. rewrite <- E in *.
  assert (Det : forall s, SRun h1 s -> s = s1) by (intros s Q; rewrite (srun_then _ _ Q); symmetry; exact (srun_then _ _ R1)).
  apply srun_last in R as (s & R & S). apply Det in R as ->. destruct e as [e|i].
  - apply mrun_last in S as (s & M & S). rewrite (mrun_det _ _ _ M (srun_m _ _ R1)) in S. clear M. assert (Lv : x_live s2 AtServer = x_live s1 AtServer) by congruence. destruct e as [src|n e|e].
    + exists s2. apply (mstep _ _ _ _ R2). destruct S as (_ & L & N). now rewrite Lv.
    + destruct S as (S & C & L). destruct e as [[[] i txt u fs| | | | | | | |]|w x|w x]; try discriminate C. inversion S as [x s0 X| |]; subst. inversion X; subst. eexists. apply (mstep _ _ _ _ R2). split; [constructor; constructor; congruence|]. split; [exact C|]. now rewrite L9, <- K9.
    + destruct S as (S & C). cbn [acts] in A. assert (X2 : exists s2', CStep s2 e s2'); [|destruct X2 as (s2' & S2); exists s2'; apply (mstep _ _ _ _ R2); auto].
      destruct e as [x|w i|w i]; [|discriminate A|destruct w; [discriminate A|]; inversion S; subst; exists s2; constructor; congruence]. inversion S as [x0 s0 X| |]; subst.
      destruct x as [[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]; try discriminate A; inversion X; subst; cbn [opposite] in *; eexists; constructor; try (constructor; congruence).
      assert (Le : x_come s2 AtClient i = x_come s1 AtClient i) by (rewrite <- (firstn_length_le _ (K3 i)), <- (firstn_length_le _ (L3 i)); congruence).
      assert (Lt : x_took s2 AtClient i = x_took s1 AtClient i) by congruence.
      assert (Cut : forall (l : bytes) a b n, a + b <= n -> firstn b (skipn a l) = firstn b (skipn a (firstn n l))) by (intros l a b n Q; rewrite skipn_firstn_comm, firstn_firstn; f_equal; lia).
      constructor; [congruence|cbn [opposite]; congruence|cbn [opposite]; now rewrite Le, Lt|]. cbn [opposite].
      match goal with H : x_took s1 AtClient i + _ <= _, H' : firstn _ _ = txt |- _ => rewrite Lt, (Cut _ _ _ (x_come s1 AtClient i)) by exact H; rewrite <- Le, L2, <- K2, <- Cut by exact H; exact H' end.
  - destruct S as (_ & L & D). exists s2. apply S_apply; [exact R2|congruence|]. now rewrite L10, <- K10.
Qed.

(** ** Its own events, and its duties *)
Definition owns (a : sight) : list cev := match a with Came i b => [CX (XArrive AtClient i (len b))] | Over_ i => [CEnd AtServer i] | Did (SOf (MPut _ e)) | Did (SOf (MConn e)) => [e] | Did _ => [] end.
Theorem seen_own h s : SRun h s -> own AtServer (wire h) = flat_map owns (seen h).
Proof.
  induction 1 as [|h s e s' R IH M|h s i R IH L D]; [reflexivity| |]; rewrite (seen_snoc _ _ _ R), wire_app, own_app, flat_map_app, IH; [f_equal|reflexivity].
  apply mrun_last in M as (s0 & M & S). rewrite (mrun_det _ _ _ M (srun_m _ _ R)) in S. destruct e as [src|n e|e]; [reflexivity| |].
  - destruct S as (_ & C & _). destruct e as [[[] i txt u fs| | | | | | | |]|w x|w x]; try discriminate C. reflexivity.
  - destruct S as (S & _). destruct e as [x|[] i|[] i]; try reflexivity. destruct x as [[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]; try reflexivity.
    inversion S as [x0 s1 X| |]; subst. inversion X; subst. cbn. rewrite length_firstn, length_skipn. do 3 f_equal. lia.
Qed.
(** Whether the next act conforms goes by what the server has seen. *)
Theorem duty_blind {ord : bool} v r cfg h1 s1 h2 s2 e : SRun h1 s1 -> SRun h2 s2 -> seen h1 = seen h2 ->
  (EndConf_ ord v r cfg AtServer (own AtServer (wire (h1 ++ [e]))) <-> EndConf_ ord v r cfg AtServer (own AtServer (wire (h2 ++ [e])))).
Proof. intros R1 R2 E. now rewrite !wire_app, !own_app, (seen_own _ _ R1), (seen_own _ _ R2), E. Qed.
Theorem written_same h1 s1 h2 s2 : SRun h1 s1 -> SRun h2 s2 -> seen h1 = seen h2 -> makes (bare h1) = makes (bare h2) /\ forall i, said AtServer i (xs (wire h1)) = said AtServer i (xs (wire h2)).
Proof.
  intros R1 R2 E. split; [rewrite (kn_makes _ _ _ (known_ _ _ R1)), (kn_makes _ _ _ (known_ _ _ R2)); now rewrite E|]. intros i. rewrite <- (own_said_ AtServer i (wire h1)), <- (own_said_ AtServer i (wire h2)), (seen_own _ _ R1), (seen_own _ _ R2). now rewrite E.
Qed.

(** ** What it does not see *)
Definition hidden (e : sev) : bool := match e with SOf (MConn x) => negb (by_c AtServer x) | _ => false end.
Lemma unseen_tail es : forall h s, forallb hidden es = true -> SRun (h ++ es) s -> seen (h ++ es) = seen h.
Proof.
  induction es as [|e es IH] using rev_ind; intros h s H R; [now rewrite app_nil_r|]. rewrite forallb_app in H. apply andb_true_iff in H as [H1 H2]. rewrite app_assoc in *. destruct (srun_last _ _ _ R) as (s0 & R0 & _). rewrite (seen_snoc _ _ _ R0), (IH _ _ H1 R0).
  cbn in H2. rewrite andb_true_r in H2. destruct e as [[| |e]|]; try discriminate H2. destruct e as [[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]; try discriminate H2; apply app_nil_r.
Qed.

(** ** Servers *)
Record Server (B : list sev -> Prop) : Prop := {
  sv_start : B [];
  sv_runs : forall h, B h -> exists s, SRun h s;
  sv_front : forall a b, B (a ++ b) -> B a;
  sv_open : forall h e s, B h -> acts e = false -> SRun (h ++ [e]) s -> B (h ++ [e]) }.
Definition Independent (B : list sev -> Prop) : Prop := forall h1 h2 e, B h1 -> B h2 -> seen h1 = seen h2 -> acts e = true -> B (h1 ++ [e]) -> B (h2 ++ [e]).
Definition Obeys (R : list sight -> sev -> Prop) (h : list sev) : Prop := (exists s, SRun h s) /\ forall a e b, h = a ++ e :: b -> acts e = true -> R (seen a) e.
Lemma obeys_snoc R h e : (exists s, SRun (h ++ [e]) s) -> Obeys R h -> (acts e = true -> R (seen h) e) -> Obeys R (h ++ [e]).
Proof.
  intros S (_ & O) N. split; [exact S|]. intros a x b E A. destruct b as [|y b _] using rev_ind; [apply app_inj_tail in E as [-> ->]; auto|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. exact (O _ _ _ eq_refl A).
Qed.
Lemma obeys_front R a b : Obeys R (a ++ b) -> Obeys R a.
Proof. intros ((s & S) & O). split; [exact (srun_front _ _ _ S)|]. intros a0 e b0 E A. apply (O a0 e (b0 ++ b)); [now rewrite E, <- app_assoc|exact A]. Qed.
Theorem obeys_server R : Server (Obeys R) /\ Independent (Obeys R).
Proof.
  split.
  - split; [split; [exists ist0; constructor|intros [|? a] e b E; discriminate E]|intros h (S & _); exact S|apply obeys_front|].
    intros h e s O A S. apply obeys_snoc; [now exists s|exact O|congruence].
  - intros h1 h2 e O1 O2 E A O. destruct O1 as ((s1 & S1) & _). pose proof O as ((s & S) & P). destruct O2 as ((s2 & S2) & O2). apply obeys_snoc; [exact (acts_local _ _ _ _ _ _ S1 S2 E A S)|split; [now exists s2|exact O2]|].
    intros _. rewrite <- E. exact (P h1 e [] eq_refl A).
Qed.
Theorem independent_iff B : Server B -> (Independent B <-> exists R, forall h, B h <-> Obeys R h).
Proof.
  intros Sv. split.
  - intros I. exists (fun v e => exists h, B h /\ seen h = v /\ B (h ++ [e])). intros h. split.
    + intros H. split; [exact (sv_runs _ Sv _ H)|]. intros a e b -> A. exists a. split; [exact (sv_front _ Sv _ _ H)|]. split; [reflexivity|]. apply (sv_front _ Sv _ b). now rewrite <- app_assoc.
    + induction h as [|e h IH] using rev_ind; intros O; [exact (sv_start _ Sv)|]. specialize (IH (obeys_front _ _ _ O)). destruct O as ((s & S) & O). destruct (acts e) eqn:A; [|exact (sv_open _ Sv _ _ _ IH A S)].
      destruct (O h e [] eq_refl A) as (h' & H' & E & H''). exact (I h' h e H' IH E A H'').
  - intros (R & H) h1 h2 e H1 H2 E A H3. apply H in H1, H2, H3. apply H. exact (proj2 (obeys_server R) _ _ _ H1 H2 E A H3).
Qed.
Theorem every_run : Server (fun h => exists s, SRun h s) /\ Independent (fun h => exists s, SRun h s).
Proof.
  split; [split; [exists ist0; constructor|auto|intros a b (s & R); exact (srun_front _ _ _ R)|eauto]|]. intros h1 h2 e (s1 & R1) (s2 & R2) E A (s & R). exact (acts_local _ _ _ _ _ _ R1 R2 E A R).
Qed.

(** ** What an early response does not depend on *)
Section Early.
Variable B : list sev -> Prop.
Hypothesis Sv : Server B.
Hypothesis In_ : Independent B.
(** Any run of acts, not only the next one. *)
Theorem not_come_blind es : forall h1 h2, B h1 -> B h2 -> seen h1 = seen h2 -> forallb acts es = true -> (B (h1 ++ es) <-> B (h2 ++ es)).
Proof.
  assert (One : forall es h1 h2, B h1 -> B h2 -> seen h1 = seen h2 -> forallb acts es = true -> B (h1 ++ es) -> B (h2 ++ es)).
  { induction es0 as [|e l IH]; intros h1 h2 H1 H2 E A H; [now rewrite app_nil_r|]. cbn [forallb] in A. apply andb_true_iff in A as [A1 A2]. change (e :: l) with ([e] ++ l) in *. rewrite app_assoc in *.
    pose proof (sv_front _ Sv _ _ H) as F. pose proof (In_ _ _ _ H1 H2 E A1 F) as G. refine (IH _ _ F G _ A2 H). destruct (sv_runs _ Sv _ H1) as (s1 & R1), (sv_runs _ Sv _ H2) as (s2 & R2). rewrite (seen_snoc _ _ _ R1), (seen_snoc _ _ _ R2), E. f_equal. clear - A1. destruct e as [[| |[[| []| | | | | | |]|[] |]]|]; try reflexivity; discriminate A1. }
  intros h1 h2 H1 H2 E A. split; apply One; auto.
Qed.
(** [more]: what the client goes on to do, and what comes to the client. *)
Theorem not_sent_blind h more es s : B h -> SRun (h ++ more) s -> forallb hidden more = true -> forallb acts es = true -> B (h ++ more) /\ (B (h ++ es) <-> B ((h ++ more) ++ es)).
Proof.
  intros H R M A. assert (H' : B (h ++ more)).
  { clear es A. revert s R M. induction more as [|e l IH] using rev_ind; intros s R M; [now rewrite app_nil_r|]. rewrite forallb_app in M. apply andb_true_iff in M as [M1 M2]. rewrite app_assoc in *. destruct (srun_last _ _ _ R) as (s0 & R0 & _). refine (sv_open _ Sv _ _ _ (IH _ R0 M1) _ R).
    cbn in M2. rewrite andb_true_r in M2. destruct e as [[| |e]|]; try discriminate M2. destruct e as [[]|? ?|? ?]; try reflexivity; now apply negb_true_iff in M2. }
  split; [exact H'|]. apply not_come_blind; auto. symmetry. exact (unseen_tail _ _ _ M R).
Qed.
End Early.
(** A server that always makes the same choice: [f] has the state of the
    application and the policy in it. *)
Lemma seen_split h s : SRun h s -> forall v e w, seen h = v ++ Did e :: w -> exists a b, h = a ++ e :: b /\ seen a = v /\ acts e = true.
Proof.
  induction 1 as [|h s x s' R IH M|h s i R IH L D]; intros v e w E; [destruct v; discriminate E| |].
  - assert (Q : shows s (SOf x) = [] \/ (exists a, shows s (SOf x) = [a] /\ (a = Did (SOf x) /\ acts (SOf x) = true \/ forall y, a <> Did y))).
    { destruct x as [src|n c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]]; cbn; first [now left|right; eexists; split; [reflexivity|first [left; split; reflexivity|right; discriminate]]]. }
    rewrite (seen_snoc _ _ _ R) in E. destruct Q as [Q|(a & Q & Qa)]; rewrite Q in E; [rewrite app_nil_r in E; destruct (IH _ _ _ E) as (a & b & -> & S & A); exists a, (b ++ [SOf x]); split; [now rewrite <- app_assoc|auto]|].
    destruct w as [|z w _] using rev_ind.
    + apply app_inj_tail in E as [<- ->]. destruct Qa as [[Qa A]|Qa]; [injection Qa as ->; exists h, []; auto|destruct (Qa _ eq_refl)].
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. destruct (IH _ _ _ E) as (a0 & b & -> & S & A). exists a0, (b ++ [SOf x]). split; [now rewrite <- app_assoc|auto].
  - rewrite (seen_snoc _ _ _ R) in E. cbn [shows acts] in E. destruct w as [|z w _] using rev_ind.
    + apply app_inj_tail in E as [<- E]. injection E as <-. exists h, []. auto.
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. destruct (IH _ _ _ E) as (a0 & b & -> & S & A). exists a0, (b ++ [SApply i]). split; [now rewrite <- app_assoc|auto].
Qed.
Theorem first_difference (f : list sight -> option sev) h1 h2 v a1 w1 a2 w2 : Obeys (fun v e => f v = Some e) h1 -> Obeys (fun v e => f v = Some e) h2 ->
  seen h1 = v ++ a1 :: w1 -> seen h2 = v ++ a2 :: w2 -> a1 <> a2 -> (exists i b, a1 = Came i b \/ a2 = Came i b) \/ (exists i, a1 = Over_ i \/ a2 = Over_ i).
Proof.
  intros ((s1 & R1) & O1) ((s2 & R2) & O2) E1 E2 N. destruct a1 as [i b|i|e1]; [left; eauto|right; eauto|]. destruct a2 as [i b|i|e2]; [left; eauto|right; eauto|]. exfalso. apply N.
  destruct (seen_split _ _ R1 _ _ _ E1) as (x1 & y1 & F1 & S1 & A1), (seen_split _ _ R2 _ _ _ E2) as (x2 & y2 & F2 & S2 & A2). pose proof (O1 _ _ _ F1 A1) as P1. pose proof (O2 _ _ _ F2 A2) as P2. rewrite S1 in P1. rewrite S2 in P2. congruence.
Qed.
