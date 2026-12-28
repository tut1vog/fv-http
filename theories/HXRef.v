(** * HF-X-II, HFX20 (file HXRef): the executions of the reference proxy

    [RefRelayJoint.Joint] is one execution of the reference proxy's
    program with a client and with a server on each connection it opens.
    [joint_history]: every one of them has its history in [HFXProxy], over
    all its connections at once.  [RefRelayJoint.joint_runs] gave, for
    each upstream connection, a run with that one alone, in which a
    response that came over another counts as made locally; here it is one
    execution, and each response names the connection it came from.

    [Recorded] is what the history says next to the program's own books:
    a request sent on connection [c] is made of the request the connection
    was opened for ([w_ups]), and a response is made of the one the
    program's record names ([w_org]), or is its own.

    [ref_program] is what the program makes of what, one message at a
    time; it says nothing of which request or response.  That the proxy
    never mispairs is not in it, nor in [HFXProxy.PRun]: it is a theorem
    on the history ([ref_pairs]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFExpectConn HFConn HFRoles HFInterleave HFProxy RefLife RefOutbound RefTransport RefProxy RefRelay RefRelayJoint HFXRun HFXInst HFXProxy HFXHops HFXLink.
From FvHttp Require RefWalk.
Import ListNotations.

Set Default Goal Selector "!".

Section Ref.
Variables (cd : ccfg) (sd : scfg) (dd : dec_t) (lv : elevel).
Local Abbreviation F := (h1_front cd hop).

Definition ref_program : program F := mkProgram F
  (fun v q' => forwarded_as (asked_as v) q')
  (fun _ => False)
  (fun h x => exists n u q, h_view h = Read n u /\ forwarded_as q (h_req h) /\ passed_as (req_method q) u (ri_rsp x) /\ FwdResp Should gateway (req_method q) u (ri_rsp x))
  (fun _ _ => False)
  (fun x => own_answer (ri_rsp x)).

Definition Recorded (t : list (pev F)) (w : world) : Prop :=
  (forall x src, In (x, src) (gives t) -> match w_org w (ri_group x) (ri_ord x) with
     | None => src = Own
     | Some (c, n) => exists k h u kc, src = OfHand k /\ nth_error (picks t) k = Some h /\ h_conn h = c /\ h_for h = 0 /\ h_view h = Read n u /\ nth_error (w_ups w) c = Some (ri_group x, kc) end) /\
  (forall y, In y (sends t) -> exists k i v kc, sd_src y = Some k /\ nth_error (holds t) k = Some (i, v) /\ nth_error (w_ups w) (sd_conn y) = Some (i, kc)).

Fixpoint pairs (n : nat) (ups : list (nat * cconn)) (svs : list (sconn * list sconn)) : list (cconn * sconn) :=
  match ups with [] => [] | (_, k) :: m => (k, fst (server_at svs n)) :: pairs (S n) m svs end.
Lemma pairs_app n a b svs : pairs n (a ++ b) svs = pairs n a svs ++ pairs (n + length a) b svs.
Proof. revert n. induction a as [|[i k] a IH]; intros n; cbn; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH. do 3 f_equal. lia. Qed.
Lemma pairs_length n a svs : length (pairs n a svs) = length a.
Proof. revert n. induction a as [|[i k] a IH]; intros n; cbn; auto. Qed.
Lemma pairs_nth n a svs c i k : nth_error a c = Some (i, k) -> nth_error (pairs n a svs) c = Some (k, fst (server_at svs (n + c))).
Proof. revert n c. induction a as [|[j k0] a IH]; intros n [|c] N; try discriminate N; cbn in *; [injection N as <- <-; rewrite Nat.add_0_r; reflexivity|]. replace (n + S c) with (S n + c) by lia. exact (IH (S n) c N). Qed.
Lemma pairs_same n a svs svs' : (forall c, n <= c < n + length a -> fst (server_at svs' c) = fst (server_at svs c)) -> pairs n a svs' = pairs n a svs.
Proof. revert n. induction a as [|[i k] a IH]; intros n H; [reflexivity|]. cbn [pairs length] in *. rewrite H by lia. f_equal. apply IH. intros c L. apply H. lia. Qed.

Local Abbreviation Run := (PRun ref_program upc sd jfresh).
Definition at_ w kd svs := mkPst (F := F) (kd, w_srv w) (pairs 0 (w_ups w) svs).
Definition Hist w kd svs : Prop := exists t, Run t (at_ w kd svs) /\ Recorded t w /\ forall s, s = w_srv w \/ In s (w_past w) -> Held cd hop t s.

Lemma same_no_gens e s : sapply e s = s -> ev_gens e = [].
Proof.
  destruct e; intros E; try reflexivity; exfalso; cbn [sapply] in E.
  - apply (f_equal s_done) in E. cbn in E. lia.
  - apply (f_equal s_done) in E. cbn in E. lia.
  - apply (f_equal (fun s => length (s_pre s))) in E. cbn in E. rewrite length_app in E. cbn in E. lia.
Qed.
(** What is generated is said. *)
Lemma gives_said t w kd svs x src : Run t (at_ w kd svs) -> In (x, src) (gives t) -> said_at (w_srv w) (ri_group x) (ri_ord x) (ri_rsp x).
Proof.
  intros R I. pose proof (h1_down _ _ _ _ _ _ _ R) as D. destruct (proj1 (gens_place _ _ _ _ _ D) x) as (ws & A & B); [|exists ws; auto].
  rewrite <- (h1_gives _ _ _ _ _ _ _ R). change x with (fst (x, src)). apply in_map. exact I.
Qed.
Lemma recorded_later t w kd svs w' : Run t (at_ w kd svs) -> later w w' -> Recorded t w -> Recorded t w'.
Proof.
  intros R [L1 _ L3] [A B]. split.
  - intros x src I. destruct (L1 _ _ _ (gives_said _ _ _ _ _ _ R I)) as [_ ->]. specialize (A _ _ I). destruct (w_org w (ri_group x) (ri_ord x)) as [[c n]|]; [|exact A].
    destruct A as (k & h & u & kc & E & N & C & Z & V & U). destruct (L3 _ _ _ U) as (kc' & U' & _). exists k, h, u, kc'. auto 9.
  - intros y I. destruct (B _ I) as (k & i & v & kc & E & N & U). destruct (L3 _ _ _ U) as (kc' & U' & _). exists k, i, v, kc'. auto.
Qed.
Lemma seen_held t w i q : (forall s, s = w_srv w \/ In s (w_past w) -> Held cd hop t s) -> seen w i q -> exists n v, nth_error (holds t) n = Some (i, v) /\ asked_as v = q.
Proof.
  intros H [N|(-> & s & I & L & M)]; cbn [here writer] in *.
  - destruct (H _ (or_introl eq_refl) cfresh i (Whole q) N) as (n & Nn). exists n, (Whole q). auto.
  - assert (I' : s = w_srv w \/ In s (w_past w)) by (destruct I as [I|I]; [left; symmetry; exact I|right; exact I]).
    destruct (H _ I' cfresh _ (Headed q) (conj eq_refl M)) as (n & Nn). cbn [snd] in Nn. exists n, (Headed q). rewrite <- L. auto.
Qed.

(** *** One step of the relation *)
Lemma hist_down w s' org kd svs : Hist w kd svs -> JStep cd hop (kd, w_srv w) (kd, s') -> later w (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) ->
  Linked (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) -> Hist (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) kd svs.
Proof.
  intros (t & R & Rc & H) J Lt [_ B _ _]. pose proof (h1_down _ _ _ _ _ _ _ R) as D. destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ D) J) as (e & X).
  pose (W := fun x o => match org (ri_group x) (ri_ord x) with None => o = None
    | Some (c, n) => exists h u kc, o = Some h /\ h_conn h = c /\ h_for h = 0 /\ h_view h = Read n u /\ nth_error (w_ups w) c = Some (ri_group x, kc) end).
  destruct (down_on cd upc hop sd ref_program t _ _ _ e W R (H _ (or_introl eq_refl)) X) as (t' & R' & _ & _ & Sn & Gv & Hd).
  { intros x I. pose proof (XR_step _ _ _ _ _ _ D X) as Xr. destruct (proj1 (gens_place _ _ _ _ _ Xr) x) as (ws & N1 & N2); [unfold gens; rewrite flat_snoc; apply in_or_app; right; exact I|].
    specialize (B (ri_group x) (ri_ord x) (ri_rsp x) (ex_intro _ ws (conj N1 N2))). subst W. cbn beta. cbn [w_org w_ups] in B. destruct (org (ri_group x) (ri_ord x)) as [[c n]|].
    - destruct B as (k & q & q' & u & Nk & _ & Es & Ng & Fw & Fq & Pa & _). pose proof (pairs_nth 0 _ svs _ _ _ Nk) as Np. cbn [Nat.add] in Np.
      destruct (reads_got _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R) c _ Np)) as (Eg & _). rewrite <- Eg, nth_error_map in Ng.
      destruct (nth_error (reads_in (up_ev c t)) n) as [y|] eqn:Ny; [|discriminate Ng]. injection Ng as Eo Er.
      exists (Some (mkHand c 0 (rd_from y) q' (Read n u))). split; [eexists _, _, k; repeat split; exact Nk|]. split.
      + exists k, (fst (server_at svs c)). split; [exact Np|]. split; [cbn; rewrite Es; reflexivity|]. cbn. exists (rd_to y), (rd_final y). rewrite Ny. destruct y. cbn in *. congruence.
      + exists n, u, q. auto.
    - exists None. split; [reflexivity|exact B]. }
  destruct (records_kept F t t') as (E1 & E2 & E3 & E4 & _). destruct (recorded_later _ _ _ _ _ R Lt Rc) as [A1 A2]. exists (t ++ t'). split; [exact R'|]. split; [split|].
  - intros x src I. rewrite E4 in I. rewrite E2. apply in_app_or in I as [I|I].
    + specialize (A1 _ _ I). cbn [w_org w_ups] in *. destruct (org (ri_group x) (ri_ord x)) as [[c n]|]; [|exact A1]. destruct A1 as (k & h & u & kc & Es & N & Z). exists k, h, u, kc. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact Z].
    + destruct (Gv _ _ I) as (o & Wo & No). subst W. cbn beta in Wo. cbn [w_org w_ups]. destruct (org (ri_group x) (ri_ord x)) as [[c n]|].
      * destruct Wo as (h & u & kc & -> & Z). destruct src as [|k|k]; try contradiction No. cbn in No. rewrite E2 in No. exists k, h, u, kc. auto.
      * subst o. destruct src; try contradiction No. reflexivity.
  - intros y I. rewrite E3, Sn, app_nil_r in I. destruct (A2 _ I) as (k & i & v & kc & Es & N & U). exists k, i, v, kc. rewrite E1. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact U].
  - intros s [->|[<-|I]]; [exact Hd|exact (held_more _ _ _ _ _ (H _ (or_introl eq_refl)))|exact (held_more _ _ _ _ _ (H _ (or_intror I)))].
Qed.

Lemma hist_open w i kd svs : Hist w kd svs -> server_at svs (length (w_ups w)) = fresh_server -> Hist (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i, cfresh)]) (w_org w)) kd svs.
Proof.
  intros (t & R & Rc & H) Un. exists (t ++ [POpen]). split.
  - unfold at_. cbn [w_srv w_ups]. rewrite pairs_app. cbn [pairs Nat.add]. rewrite Un. exact (PR_step _ _ _ _ _ _ _ _ _ R (PS_open _ _ _ _ _ _ _)).
  - destruct (records_kept F t [POpen]) as (E1 & E2 & E3 & E4 & _). destruct (recorded_later _ _ _ _ _ R (later_open w i) Rc) as [A1 A2].
    split; [split|intros s I; exact (held_more _ _ _ _ _ (H s I))].
    + intros x src I. rewrite E4, app_nil_r in I. rewrite E2. cbn [picks flat_map]. rewrite app_nil_r. exact (A1 _ _ I).
    + intros y I. rewrite E3, app_nil_r in I. rewrite E1. cbn [holds flat_map]. rewrite app_nil_r. exact (A2 _ I).
Qed.

(** A step on connection [length l], by either end. *)
Lemma hist_up w w' kd svs svs' l i k k' m s s' : Hist w kd svs -> w_ups w = l ++ (i, k) :: m -> w' = mkWorld (w_srv w) (w_past w) (l ++ (i, k') :: m) (w_org w) ->
  later w w' -> Linked w' -> fst (server_at svs (length l)) = s -> fst (server_at svs' (length l)) = s' -> (forall c, c <> length l -> server_at svs' c = server_at svs c) ->
  JStep upc sd (k, s) (k', s') -> Hist w' kd svs'.
Proof.
  intros (t & R & Rc & H) Eu Ew Lt [A _ _ _] E1 E2 E3 J. subst w'. cbn [w_ups w_srv w_past] in *.
  assert (P : pairs 0 (w_ups w) svs = pairs 0 l svs ++ (k, s) :: pairs (S (length l)) m svs) by (rewrite Eu, pairs_app; cbn; rewrite E1; reflexivity).
  assert (P' : pairs 0 (l ++ (i, k') :: m) svs' = pairs 0 l svs ++ (k', s') :: pairs (S (length l)) m svs).
  { rewrite pairs_app. cbn. rewrite E2. f_equal; [|f_equal]; apply pairs_same; intros c L; rewrite E3 by lia; reflexivity. }
  assert (R0 : Run t (mkPst (F := F) (kd, w_srv w) (pairs 0 l svs ++ (k, s) :: pairs (S (length l)) m svs))) by (rewrite <- P; exact R).
  assert (Nl : nth_error (pairs 0 l svs ++ (k, s) :: pairs (S (length l)) m svs) (length l) = Some (k, s)) by (rewrite <- (pairs_length 0 l svs) at 2; apply nth_self).
  pose proof (proj1 (up_proj _ _ _ _ _ _ _ R0) _ _ Nl) as Xu. destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ Xu) J) as (e & X).
  destruct (up_on cd upc hop sd ref_program t _ (pairs 0 l svs) _ _ (pairs (S (length l)) m svs) e (fun _ j => j = i) R0 X) as (e1 & R' & _ & _ & Gv & Ho & Sn).
  { intros x I. destruct (xstep_parts _ _ _ _ _ X) as (_ & Eb & _). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as Ek _.
    destruct e; try contradiction I. destruct I as [<-|[]]. cbn [qi_req]. destruct (A (length l) i k') as [Z|(q0 & q' & Z & O & Fq)]; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|..]; rewrite Ek in Z; cbn [kapply c_sent] in Z.
    - destruct (c_sent k); discriminate Z.
    - assert (q = q') by (destruct (c_sent k) as [|a0 [|? ?]]; cbn in Z; congruence). subst q'. destruct (seen_held t w i q0 H O) as (n & v & Nn & <-). exists n, i, v. auto. }
  destruct (records_kept F t [e1]) as (F1 & F2 & F3 & F4 & _). destruct (recorded_later _ _ _ _ _ R Lt Rc) as [A1 A2]. exists (t ++ [e1]). split; [unfold at_; cbn [w_srv w_ups]; rewrite P'; exact R'|].
  split; [split|intros s0 I; exact (held_more _ _ _ _ _ (H _ I))].
  - intros x src I. rewrite F4, Gv, app_nil_r in I. specialize (A1 _ _ I). cbn [w_org w_ups] in *. rewrite F2. destruct (w_org w (ri_group x) (ri_ord x)) as [[c n]|]; [|exact A1].
    destruct A1 as (k0 & h & u & kc & Es & N & Z). exists k0, h, u, kc. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact Z].
  - intros y I. rewrite F3 in I. rewrite F1. apply in_app_or in I as [I|I].
    + destruct (A2 _ I) as (k0 & j & v & kc & Es & N & U). exists k0, j, v, kc. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact U].
    + destruct (Sn _ I) as (Ec & n & j & v & Es & N & ->). exists n, i, v, k'. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|]. cbn [w_ups]. rewrite Ec, pairs_length, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

(** *** Along the relation, with the peers where they are
    The conditions on the ends are those of [RefRelayJoint.runs_on]. *)
Theorem hist_on w w' kd svs : reaches w w' -> Linked w -> unopened w svs -> fed (wires_of w) (wires_of w') kd svs -> Hist w kd svs -> Hist w' kd svs.
Proof.
  intros P L0 Un Fd R0. induction P as [|w1 s' org P IH S Ca A B L|w1 i P IH L|w1 l i k k' m P IH E S L]; [exact R0|..].
  - destruct (sstep_ends _ _ _ S) as [E1 E2].
    specialize (IH (fed_back _ (wires_of w1) _ _ _ Fd (conj E1 E2) ltac:(intros c0 i u N0; exists u; split; [exact N0|split; [exists []; symmetry; apply app_nil_r|auto]]))).
    apply hist_down; [exact IH| |now apply later_down|exact L]. destruct Fd as [[F1 F2] _]. cbn [wires_of w_srv d_came d_end] in F1, F2.
    apply J_server; [exact S|exact F1|]. intros X Y. apply F2; [|exact Y]. destruct (s_end (w_srv w)) eqn:Z; [reflexivity|..];
      destruct (relays_end _ _ P ltac:(cbn; congruence)) as [Q _]; cbn in Q; congruence.
  - apply hist_open; [|exact (Un _ (reaches_count _ _ P))]. apply IH. eapply fed_back; [exact Fd|split; [exists []; symmetry; apply app_nil_r|auto]|].
    intros c0 j0 u N0. exists u. split; [|split; [exists []; symmetry; apply app_nil_r|auto]].
    unfold wires_of in *. cbn [d_ups w_ups] in *. rewrite map_app. now apply nth_more.
  - destruct (kstep_ends _ _ _ S) as [E1 E2].
    assert (Fb : fed (wires_of w) (wires_of w1) kd svs).
    { eapply fed_back; [exact Fd|split; [exists []; symmetry; apply app_nil_r|auto]|]. intros c0 j0 u N0.
      apply ups_wire in N0 as (k0 & N0 & ->). rewrite E in N0. destruct (nth_swap _ _ (i,k') _ _ _ N0) as [[-> D]|[_ N1]].
      - injection D as -> ->. eexists. split; [apply ups_wire; exists k'; split; [cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|reflexivity]|]. exact (conj E1 E2).
      - eexists. split; [apply ups_wire; exists k0; split; [exact N1|reflexivity]|]. split; [exists []; symmetry; apply app_nil_r|auto]. }
    eapply (hist_up w1 _ kd svs svs l i k k' m); [exact (IH Fb)|exact E|reflexivity|eapply later_up; eassumption|exact L|reflexivity|reflexivity|reflexivity|].
    destruct (fe_up _ _ _ _ Fd (length l) i (snd (wire_of (i,k')))) as [G1 G2].
    { apply ups_wire. exists k'. split; [cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|reflexivity]. }
    cbn [wire_of fst snd u_came u_end] in G1, G2. apply J_client; [exact S|exact G1|]. intros X Y. apply G2; [|exact Y].
    unfold end_at. destruct (nth_error (d_ups (wires_of w)) (length l)) as [[j0 u0]|] eqn:Z; [|reflexivity].
    destruct (u_end u0) eqn:Ue; [reflexivity|..]; (exfalso; assert (Ne : u_end u0 <> EOpen) by congruence;
      destruct (ups_end _ _ P _ _ _ Z Ne) as (u1 & Z1 & Z2); apply ups_wire in Z1 as (k1 & Z1 & ->); rewrite E, nth_error_app2, Nat.sub_diag in Z1 by reflexivity; injection Z1 as _ <-; cbn in Z2; congruence).
Qed.

Local Abbreviation tog := (together cd sd dd lv).
Lemma went_hist t r kd svs w t' r' svs' w' : tog t r kd svs w -> length svs = length (d_ups (ledger t)) -> reaches w w' ->
  wires_of w' = RefRelay.shown (r_phase r') (ledger t') -> fed (ledger t) (ledger t') kd svs' -> (forall c, server_at svs' c = server_at svs c) -> Hist w kd svs -> Hist w' kd svs'.
Proof.
  intros T Len P W' Fd Sv (t0 & R & Rc & H). apply (hist_on w w' kd svs' P (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T))).
  - intros c Hc. rewrite Sv. exact (unopened_length _ _ _ _ _ _ _ _ _ T Len c Hc).
  - rewrite W', (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)). now apply fed_shown.
  - exists t0. split; [|auto]. unfold at_ in *. rewrite (pairs_same 0 _ svs svs'); [exact R|]. intros c _. rewrite Sv. reflexivity.
Qed.

Lemma client_hist t r kd kd' svs w : tog t r kd svs w -> Hist w kd svs -> length svs = length (d_ups (ledger t)) -> KStep cd kd kd' -> Begins (c_all kd') (d_sent (ledger t)) ->
  FinFrom (c_end kd) (c_end kd') (fst (relay_next r) = Quit) (c_all kd') (d_sent (ledger t)) -> exists w', tog t r kd' svs w' /\ Hist w' kd' svs.
Proof.
  intros T Hi Len S B Fi.
  assert (X : exists w', tog t r kd svs w' /\ Hist w' kd svs /\ FinFrom (c_end kd) (c_end kd') (WriteEnded (w_srv w')) (c_all kd') (d_sent (ledger t))).
  { destruct (c_end kd) eqn:E0; [|exists w; split; [exact T|split; [exact Hi|intros X; discriminate X]]..]. destruct (c_end kd') eqn:E1; [exists w; split; [exact T|split; [exact Hi|intros _ X; discriminate X]]| |exists w; split; [exact T|split; [exact Hi|intros _ X; discriminate X]]].
    destruct (Fi eq_refl eq_refl) as [Q A]. destruct (quit_closed _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) Q) as (w' & P & T' & W & Sh).
    assert (Wi : wires_of w' = RefRelay.shown (r_phase r) (ledger t)) by (rewrite W; exact (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T))).
    assert (Fd : fed (ledger t) (ledger t) kd svs) by (eapply quiet_fed; [exact T|reflexivity]).
    exists w'. split; [eapply went_on; [exact T|exact Len|exact P|exact T'|exact Wi|exact Fd|reflexivity]|]. split; [exact (went_hist _ _ _ _ _ _ _ _ _ T Len P Wi Fd (fun _ => eq_refl) Hi)|].
    intros _ _. split; [left; exact Sh|exact A]. }
  destruct X as (w' & T' & Hi' & F'). exists w'. assert (Eo : s_out (w_srv w') = d_sent (ledger t)).
  { change (s_out (w_srv w')) with (d_sent (wires_of w')). rewrite (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T')). now destruct (r_phase r). }
  assert (J : JStep cd hop (kd, w_srv w') (kd', w_srv w')) by (apply J_client; [exact S|rewrite Eo; exact B|rewrite Eo; exact F']).
  split.
  - destruct T' as [R C A Sv Ru]. constructor; auto.
    + exact (begins_trans _ _ _ A (proj1 (kstep_out _ _ _ S))).
    + intros wf c i kf L N. eapply downstream; [exact (Ru wf c i kf L N)|apply client_move; exact J|].
      exact (aligned_in _ _ _ _ _ wf c i kf kd' svs (relays_linked _ R) L N).
  - destruct Hi' as (t0 & R & Rc & H). pose proof (h1_down _ _ _ _ _ _ _ R) as D. destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ D) J) as (e & X). destruct (down_on cd upc hop sd ref_program t0 _ _ _ e (fun _ _ => False) R (H _ (or_introl eq_refl)) X) as (t' & R' & _ & _ & Sn & Gv & Hd).
    { intros x I. exfalso. destruct (xstep_parts _ _ _ _ _ X) as (_ & Eb & _). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as _ Es. rewrite (same_no_gens _ _ (eq_sym Es)) in I. destruct I. }
    destruct Rc as [A1 A2]. destruct (records_kept F t0 t') as (E1 & E2 & E3 & E4 & _). exists (t0 ++ t'). split; [exact R'|]. split; [split|intros s I; exact (held_more _ _ _ _ _ (H _ I))].
    + intros x src I. rewrite E4 in I. apply in_app_or in I as [I|I]; [|destruct (Gv _ _ I) as (o & [] & _)]. specialize (A1 _ _ I). rewrite E2. destruct (w_org w' (ri_group x) (ri_ord x)) as [[c n]|]; [|exact A1].
      destruct A1 as (k & h & u & kc & Es & N & Z). exists k, h, u, kc. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact Z].
    + intros y I. rewrite E3, Sn, app_nil_r in I. destruct (A2 _ I) as (k & i & v & kc & Es & N & U). exists k, i, v, kc. rewrite E1. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact U].
Qed.

Lemma server_hist t r kd l s past s' m i u w : tog t r kd (l ++ (s,past) :: m) w -> Hist w kd (l ++ (s,past) :: m) -> nth_error (d_ups (ledger t)) (length l) = Some (i,u) ->
  SStep sd s s' -> Begins (s_all s') (u_sent u) -> FinFrom (s_end s) (s_end s') (released r (ledger t) (length l)) (s_all s') (u_sent u) -> Hist w kd (l ++ (s',s :: past) :: m).
Proof.
  intros [R C A Sv Ru] Hi N S B Fi. pose proof (relays_linked _ R) as L0.
  assert (Nk : exists k, nth_error (w_ups w) (length l) = Some (i,k) /\ u = snd (wire_of (i,k))).
  { apply ups_wire. rewrite (co_wires _ _ _ C). destruct (r_phase r); try exact N. cbn [RefRelay.shown open_up d_ups]. now apply nth_more. }
  destruct Nk as (k & Nk & ->). cbn [wire_of snd u_sent] in B, Fi. destruct (nth_error_split _ _ Nk) as (la & lb & E & El).
  assert (Q : forall x c, server_at (l ++ x :: m) c = if c =? length la then x else server_at (l ++ fresh_server :: m) c) by (intros x c; rewrite El; apply server_at_mid).
  eapply (hist_up w w kd _ _ la i k k lb s s' Hi E); [destruct w; cbn in *; rewrite E; reflexivity|apply later_refl|exact L0|rewrite Q, Nat.eqb_refl; reflexivity|rewrite Q, Nat.eqb_refl; reflexivity| |].
  - intros c D. rewrite (Q (s',s :: past) c), (Q (s,past) c), (proj2 (Nat.eqb_neq _ _) D). reflexivity.
  - apply J_server; [exact S|exact B|]. intros Y Z. destruct (Fi Y Z) as [Rl Eq]. split; [|exact Eq]. left. exact (released_closed _ _ _ _ _ _ (co_tracks _ _ _ C) (co_wires _ _ _ C) Rl Nk).
Qed.

(** ** Every execution of the program among its peers *)
Theorem joint_hist t r kd svs : Joint cd sd dd lv t r kd svs -> exists w, tog t r kd svs w /\ Hist w kd svs.
Proof.
  intros J. induction J as [|t r kd svs J (w & T & Hi)|t r kd svs o ev J (w & T & Hi) O Fd|t r kd kd' svs J (w & T & Hi) K B Fi|t r kd l s past s' m i u J (w & T & Hi) N S X D B Fi].
  - exists world0. split.
    + constructor.
      * constructor.
      * constructor; [exact tracks_open|reflexivity|reflexivity].
      * apply begins_nil.
      * intros [|c]; discriminate.
      * intros wf c i kf L N. replace (point_at world0 [] c) with start by (unfold point_at; destruct c; reflexivity). apply HFInterleave.initial.
        split; [reflexivity|]. split; [reflexivity|discriminate].
    + exists []. split; [apply PR_here|]. split; [split; [intros x src []|intros y []]|]. intros s [->|[]] k i v S. destruct v as [q|q]; cbn in S; [destruct S as [_ S]; discriminate S|destruct i; discriminate S].
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. destruct (next_from w (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) RL_start) as (w' & P & T' & W).
    pose proof (W _ (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T))) as Wi. assert (Fd : fed (ledger t) (ledger t) kd svs) by (eapply quiet_fed; [exact T|reflexivity]).
    exists w'. split; [eapply went_on; [exact T|exact Len|exact P|exact T'|exact Wi|exact Fd|reflexivity]|exact (went_hist _ _ _ _ _ _ _ _ _ T Len P Wi Fd (fun _ => eq_refl) Hi)].
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. destruct (did_from w (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) _ _ _ _ O (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) RL_start) as (w' & P & T' & W).
    assert (Wi : wires_of w' = RefRelay.shown (r_phase (relay_did r o)) (ledger (t ++ [ev]))) by (rewrite (W _ (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T))), (told _ _ _ O); unfold ledger; now rewrite fold_left_app).
    assert (Sv : forall c, server_at (joined ev svs) c = server_at svs c).
    { intros c. assert (Mo : server_at (svs ++ [fresh_server]) c = server_at svs c).
      { clear. unfold server_at. destruct (Nat.lt_trichotomy c (length svs)) as [L|[->|L]]; [now rewrite app_nth1|rewrite app_nth2 by lia; rewrite Nat.sub_diag; symmetry; apply nth_overflow; lia|].
        rewrite !nth_overflow by (rewrite ?length_app; cbn; lia). reflexivity. }
      destruct ev; cbn [joined]; auto. }
    exists w'. split; [eapply went_on; [exact T|exact Len|exact P|exact T'|exact Wi|exact Fd|exact Sv]|exact (went_hist _ _ _ _ _ _ _ _ _ T Len P Wi Fd Sv Hi)].
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. eapply client_hist; eassumption.
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. exists w. split; [eapply server_goes; eassumption|eapply server_hist; eassumption].
Qed.
Theorem joint_history t r kd svs : Joint cd sd dd lv t r kd svs -> exists w h, reaches world0 w /\ Corresponds t r w /\ Run h (at_ w kd svs) /\ Recorded h w.
Proof. intros J. destruct (joint_hist _ _ _ _ J) as (w & T & (h & R & Rc & _)). exists w, h. split; [exact (to_world _ _ _ _ _ _ _ _ _ T)|]. split; [exact (to_same _ _ _ _ _ _ _ _ _ T)|]. auto. Qed.

(** ** What the books say of the three relations
    On such a history a response given for request [i] was read on a
    connection of which every request was made of request [i]. *)
Theorem ref_pairs h w kd svs x src : Run h (at_ w kd svs) -> Linked w -> Recorded h w -> In (x, src) (gives h) ->
  src = Own /\ own_answer (ri_rsp x) \/
  exists k hd c, src = OfHand k /\ nth_error (picks h) k = Some hd /\ h_conn hd = c /\ h_for hd = 0 /\
    SentFor cd hop h (ri_group x) c 0 /\ forall i j, SentFor cd hop h i c j -> i = ri_group x /\ j = 0.
Proof.
  intros R L [A B] I. pose proof (gives_said _ _ _ _ _ _ R I) as Sd. pose proof (lk_replies _ L _ _ _ Sd) as Rp. specialize (A _ _ I).
  destruct (w_org w (ri_group x) (ri_ord x)) as [[c n]|]; [right|left; auto]. destruct A as (k & hd & u & kc & Es & N & Ec & Ef & _ & U). exists k, hd, c. do 4 (split; [assumption|]).
  destruct Rp as (k1 & q & q' & u1 & U1 & _ & Sk & _). rewrite U in U1. injection U1 as <-.
  pose proof (proj1 (up_proj _ _ _ _ _ _ _ R) c _ (pairs_nth 0 _ svs _ _ _ U)) as Xu. cbn [Nat.add] in Xu.
  assert (Num : forall y, In y (sends h) -> sd_conn y = c -> qi_num (sd_inst y) = 0 /\ exists k i v, sd_src y = Some k /\ nth_error (holds h) k = Some (i, v) /\ i = ri_group x).
  { intros y Iy Ey. split.
    - assert (I1 : In (sd_inst y) (begun (up_ev c h))) by (rewrite <- (sends_begun _ _ _ _ _ _ _ c R); apply in_map, filter_In; split; [exact Iy|apply Nat.eqb_eq; exact Ey]).
      apply In_nth_error in I1 as (j & Nj). destruct (begun_back _ _ _ _ _ _ _ Xu Nj) as [Nq ->]. rewrite Sk in Nq. destruct j as [|[|j]]; [reflexivity|discriminate Nq|destruct j; discriminate Nq].
    - destruct (B _ Iy) as (k0 & i & v & kc' & E1 & E2 & E3). rewrite Ey, U in E3. injection E3 as <- _. eauto 6. }
  split.
  - destruct (begun_nth _ _ _ _ _ 0 q' Xu ltac:(rewrite Sk; reflexivity)) as (y0 & Ny & _). rewrite <- (sends_begun _ _ _ _ _ _ _ c R), nth_error_map in Ny.
    destruct (nth_error (filter _ (sends h)) 0) as [y|] eqn:Nf; [|discriminate Ny]. apply nth_error_In, filter_In in Nf as [Iy Ey]. apply Nat.eqb_eq in Ey.
    destruct (Num _ Iy Ey) as (E0 & k0 & i & v & E1 & E2 & ->). exists y, k0, v. auto 6.
  - intros i j (y & k0 & v & Iy & Ey & Ej & E1 & E2). destruct (Num _ Iy Ey) as (E0 & k1 & i1 & v1 & F1 & F2 & ->). rewrite E1 in F1. injection F1 as <-. rewrite E2 in F2. injection F2 as -> _. split; [reflexivity|congruence].
Qed.
End Ref.
