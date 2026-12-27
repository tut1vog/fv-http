(** REF-X05.  The proxy among its peers: one execution of the program
    together with a client on the downstream connection and a server on
    each upstream one.

    [Joint t r kd svs]: the program has the history [t] and stands at [r];
    [kd] is the client, any run of HF's client machine; [svs] are the
    servers, one for each upstream connection in the order in which they
    were opened, each a run of HF's server machine that keeps its duties
    on [Expect].  They move in any order.  What one end reads is what the
    other has written, and an end is seen only when the other has closed.

    [joint_runs]: there is one execution of HF's relation behind it, and to
    each upstream connection it is, with the same downstream connection,
    a run of [HFInterleave.run].  That relation has one upstream
    connection; a response that came over another one is a reply made
    locally to it, and [other_answer] says which it was. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFExpectConn HFConn HFRoles HFInterleave HFProxy RefLife RefOutbound RefTransport RefProxy RefRelay.
From FvHttp Require RefWalk.
Import ListNotations.

(** ** Going on keeps what was said *)
Record later (w wf : world) : Prop := {
  la_said : forall i h r, said_at (w_srv w) i h r -> said_at (w_srv wf) i h r /\ w_org wf i h = w_org w i h;
  la_seen : forall i q, seen w i q -> seen wf i q;
  la_ups : forall c i k, nth_error (w_ups w) c = Some (i,k) -> exists k', nth_error (w_ups wf) c = Some (i,k') /\
    forall n e, nth_error (c_got k) n = Some e -> nth_error (c_got k') n = Some e }.
Lemma later_refl w : later w w.
Proof. constructor; eauto. Qed.
Lemma later_trans a b c : later a b -> later b c -> later a c.
Proof.
  intros [A1 A2 A3] [B1 B2 B3]. constructor.
  - intros i h r H. destruct (A1 _ _ _ H) as [H1 E1]. destruct (B1 _ _ _ H1) as [H2 E2]. split; [exact H2|congruence].
  - auto.
  - intros c0 i k N. destruct (A3 _ _ _ N) as (k1 & N1 & G1). destruct (B3 _ _ _ N1) as (k2 & N2 & G2). eauto.
Qed.
Lemma kstep_got c k k' : KStep c k k' -> exists new, c_got k' = c_got k ++ new.
Proof. destruct 1; try (destruct (interim_up _ _)); cbn [c_got]; first [exists []; symmetry; apply app_nil_r|eauto]. Qed.
Lemma nth_more {A} (l m : list A) n a : nth_error l n = Some a -> nth_error (l ++ m) n = Some a.
Proof. intros N. rewrite nth_error_app1; [exact N|eapply nth_lt; exact N]. Qed.

(** ** One end on the wires *)
Definition fresh_server : sconn * list sconn := (sfresh,[]).
Definition server_at (svs : list (sconn * list sconn)) c := nth c svs fresh_server.
Definition end_at W c := match nth_error (d_ups W) c with Some (_,u) => u_end u | None => EOpen end.
(** What came on the wires from [V] to [V'] is what the peers sent. *)
Record fed V V' (kd : cconn) (svs : list (sconn * list sconn)) : Prop := {
  fe_down : Begins (d_came V') (c_out kd) /\ FinFrom (d_end V) (d_end V') (SendEnded kd) (d_came V') (c_out kd);
  fe_up : forall c i u, nth_error (d_ups V') c = Some (i,u) -> let s := fst (server_at svs c) in
    Begins (u_came u) (s_out s) /\ FinFrom (end_at V c) (u_end u) (WriteEnded s) (u_came u) (s_out s) }.

Section Peers.
Variables (cd : ccfg) (sd : scfg) (dd : dec_t) (lv : elevel).
Definition line_down := Line cd hop relay_dec BySent.
Definition line_up := Line upc sd dd lv.

Definition point_at w svs c : point :=
  match nth_error (w_ups w) c with Some (_,k) => Pt k (fst (server_at svs c)) (snd (server_at svs c)) | None => start end.
Definition down_at w kd := Pt kd (w_srv w) (w_past w).
Definition runs w kd svs := forall wf c i kf, later w wf -> nth_error (w_ups wf) c = Some (i,kf) ->
  run (link_to line_down line_up wf c i) (down_at w kd) (point_at w svs c).

Lemma aligned_in w wf c i kf kd svs : Linked w -> later w wf -> nth_error (w_ups wf) c = Some (i,kf) ->
  aligned (link_to line_down line_up wf c i) (down_at w kd) (point_at w svs c).
Proof.
  intros [A B _ _] [L1 L2 L3] N.
  assert (Rd : HFInterleave.reader (point_at w svs c) = match nth_error (w_ups w) c with Some (_,k) => k | None => cfresh end) by (unfold point_at; destruct (nth_error (w_ups w) c) as [[? ?]|]; reflexivity).
  constructor.
  - rewrite Rd. intros j q' S. destruct (nth_error (w_ups w) c) as [[i0 k]|] eqn:N0; [|destruct j; discriminate].
    destruct (L3 _ _ _ N0) as (k' & N1 & _). rewrite N in N1. injection N1 as <- _.
    destruct (A c i k N0) as [Z|(q & p & Z & O & F)]; rewrite Z in S; [destruct j; discriminate|].
    destruct j as [|[|j]]; try discriminate. injection S as <-. exists q. split; [exact O|]. intros rr. split; [reflexivity|exact (proj1 F)].
  - intros j g h r G H. assert (Sd : said_at (w_srv w) j h r) by (exists g; auto). specialize (B j h r Sd). destruct (L1 _ _ _ Sd) as [_ Eo].
    unfold HFInterleave.reply. cbn [HFInterleave.origin link_to]. rewrite Eo. destruct (w_org w j h) as [[c' n]|] eqn:E; [|left; exact B].
    destruct B as (k' & q & q' & u & N' & O & S & T & F & _). destruct (Nat.eqb_spec c' c) as [->|D].
    + destruct (L3 _ _ _ N') as (k2 & N2 & _). rewrite N in N2. injection N2 as <- _. split; [reflexivity|]. exists q,q',u. split; [exact O|].
      rewrite Rd, N'. rewrite S. split; [reflexivity|]. split; [exact T|]. split; [reflexivity|exact F].
    + right. destruct (L3 _ _ _ N') as (k2 & N2 & G2). exists c',n,k2,q,u. auto 9.
Qed.

(** ** One step of the relation is one move for each upstream connection *)
Lemma sstep_ends d s s' : SStep d s s' -> Begins (s_all s) (s_all s') /\ (s_end s <> EOpen -> s_end s' = s_end s /\ s_all s' = s_all s).
Proof. intros H. split; [apply (sstep_out _ _ _ H)|]. destruct H; cbn; auto; congruence. Qed.
Lemma kstep_ends d k k' : KStep d k k' -> Begins (c_all k) (c_all k') /\ (c_end k <> EOpen -> c_end k' = c_end k /\ c_all k' = c_all k).
Proof. intros H. split; [apply (kstep_out _ _ _ H)|]. destruct H; try (destruct (interim_up _ _)); cbn; auto; congruence. Qed.

Lemma later_down w s' org : (forall i h r, said_at (w_srv w) i h r -> said_at s' i h r /\ org i h = w_org w i h) ->
  (forall i q, seen w i q -> seen (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) i q) -> later w (mkWorld s' (w_srv w :: w_past w) (w_ups w) org).
Proof. intros A B. constructor; [exact A|exact B|]. cbn [w_ups]. eauto. Qed.
Lemma later_open w i : later w (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w)).
Proof. constructor; cbn [w_srv w_org w_ups]; auto. intros c j k N. exists k. split; [now apply nth_more|auto]. Qed.
Lemma later_up w l i k k' m : w_ups w = l ++ (i,k) :: m -> KStep upc k k' -> later w (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)).
Proof.
  intros E S. constructor; cbn [w_srv w_org w_ups]; auto. intros c j k0 N. rewrite E in N.
  destruct (nth_swap _ _ (i,k') _ _ _ N) as [[-> D]|[Ne N']]; [|eauto]. injection D as -> ->. exists k'. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
  destruct (kstep_got _ _ _ S) as (new & ->). intros n e. apply nth_more.
Qed.
Lemma reaches_later w w' : reaches w w' -> later w w'.
Proof.
  induction 1 as [|w1 s' org R IH S Ca A B L|w1 i R IH L|w1 l i k k' m R IH E S L]; [apply later_refl|..]; (eapply later_trans; [exact IH|]).
  - now apply later_down.
  - apply later_open.
  - eapply later_up; eassumption.
Qed.

Lemma ups_wire w c i u : nth_error (d_ups (wires_of w)) c = Some (i,u) <-> exists k, nth_error (w_ups w) c = Some (i,k) /\ u = snd (wire_of (i,k)).
Proof.
  unfold wires_of. cbn [d_ups]. rewrite nth_error_map. destruct (nth_error (w_ups w) c) as [[j k]|]; cbn.
  - split; [intros [= <- <-]; eauto|intros (k0 & [= <- <-] & ->); reflexivity].
  - split; [discriminate|intros (? & ? & _); discriminate].
Qed.
Lemma relays_end w w' : reaches w w' -> d_end (wires_of w) <> EOpen -> d_end (wires_of w') = d_end (wires_of w) /\ d_came (wires_of w') = d_came (wires_of w).
Proof.
  intros P N. induction P as [|w1 s' org P [IH1 IH2] S Ca A B L|w1 i P IH L|w1 l i k k' m P IH E S L]; [auto| |exact IH|exact IH].
  cbn [wires_of w_srv d_end d_came] in *. destruct (sstep_ends _ _ _ S) as [_ X]. destruct X as [X Y]; [congruence|]. split; congruence.
Qed.
Lemma reaches_count w w' : reaches w w' -> length (w_ups w) <= length (w_ups w').
Proof.
  induction 1 as [|w1 s' org P IH S Ca A B L|w1 i P IH L|w1 l i k k' m P IH E S L]; cbn [w_ups] in *; auto.
  - rewrite length_app. lia.
  - rewrite E in IH. rewrite length_app in *. exact IH.
Qed.
Lemma ups_end w w' : reaches w w' -> forall c i u, nth_error (d_ups (wires_of w)) c = Some (i,u) -> u_end u <> EOpen ->
  exists u', nth_error (d_ups (wires_of w')) c = Some (i,u') /\ u_end u' = u_end u.
Proof.
  intros P c i u N Ne. induction P as [|w1 s' org P IH S Ca A B L|w1 j P IH L|w1 l j k k' m P IH E S L]; [eauto|exact IH| |].
  - destruct IH as (u' & N' & E'). exists u'. split; [|exact E']. unfold wires_of in *. cbn [d_ups w_ups] in *. rewrite map_app. now apply nth_more.
  - destruct IH as (u' & N' & E'). apply ups_wire in N' as (k0 & N0 & ->). rewrite E in N0. destruct (nth_swap _ _ (j,k') _ _ _ N0) as [[-> D]|[_ N1]].
    + injection D as -> ->. eexists. split; [apply ups_wire; exists k'; split; [cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|reflexivity]|].
      cbn in *. destruct (kstep_ends _ _ _ S) as [_ X]. destruct X as [X _]; congruence.
    + eexists. split; [apply ups_wire; exists k0; split; [exact N1|reflexivity]|exact E'].
Qed.
Lemma fed_back V0 V V' kd svs : fed V0 V' kd svs ->
  Begins (d_came V) (d_came V') /\ (d_end V <> EOpen -> d_end V' = d_end V /\ d_came V' = d_came V) ->
  (forall c i u, nth_error (d_ups V) c = Some (i,u) -> exists u', nth_error (d_ups V') c = Some (i,u') /\
     Begins (u_came u) (u_came u') /\ (u_end u <> EOpen -> u_end u' = u_end u /\ u_came u' = u_came u)) -> fed V0 V kd svs.
Proof.
  intros [[A1 A2] B] [C1 C2] D. constructor.
  - split; [exact (begins_trans _ _ _ C1 A1)|]. intros E0 E1. destruct C2 as [C2 C3]; [congruence|]. rewrite <- C3. apply A2; congruence.
  - intros c i u N s. destruct (D _ _ _ N) as (u' & N' & D1 & D2). destruct (B _ _ _ N') as [B1 B2]. split; [exact (begins_trans _ _ _ D1 B1)|].
    intros E0 E1. destruct D2 as [D2 D3]; [congruence|]. rewrite <- D3. apply B2; congruence.
Qed.

(** A connection not opened yet stands at its beginning. *)
Definition unopened w svs := forall c, length (w_ups w) <= c -> server_at svs c = fresh_server.
Lemma begins_nil x : Begins [] x.
Proof. exists x. reflexivity. Qed.
Theorem runs_on w w' kd svs : reaches w w' -> Linked w -> unopened w svs -> fed (wires_of w) (wires_of w') kd svs -> runs w kd svs -> runs w' kd svs.
Proof.
  intros P L0 Un F R0. induction P as [|w1 s' org P IH S Ca A B L|w1 i P IH L|w1 l i k k' m P IH E S L]; [exact R0|..];
    pose proof (reaches_linked _ L0 _ P) as L1; intros wf c j kf W N.
  - assert (Lt : later w1 (mkWorld s' (w_srv w1 :: w_past w1) (w_ups w1) org)) by now apply later_down.
    destruct (sstep_ends _ _ _ S) as [E1 E2].
    specialize (IH (fed_back _ (wires_of w1) _ _ _ F (conj E1 E2) ltac:(intros c0 i u N0; exists u; split; [exact N0|split; [exists []; symmetry; apply app_nil_r|auto]]))).
    specialize (IH wf c j kf (later_trans _ _ _ Lt W) N). eapply downstream; [exact IH| |].
    + unfold down_at. cbn [w_srv w_past]. destruct F as [[F1 F2] _]. cbn [wires_of w_srv d_came d_end] in F1, F2.
      apply server_move; [|exact S|now apply proxy_free|exact (RefWalk.ca_early _ _ _ _ Ca)].
      apply J_server; [exact S|exact F1|]. intros X Y. apply F2; [|exact Y]. destruct (s_end (w_srv w)) eqn:Z; [reflexivity|..];
        destruct (relays_end _ _ P ltac:(cbn; congruence)) as [Q _]; cbn in Q; congruence.
    + change (point_at w1 svs c) with (point_at (mkWorld s' (w_srv w1 :: w_past w1) (w_ups w1) org) svs c). exact (aligned_in _ wf c j kf kd svs L W N).
  - assert (Fb : fed (wires_of w) (wires_of w1) kd svs).
    { eapply fed_back; [exact F|split; [exists []; symmetry; apply app_nil_r|auto]|]. intros c0 j0 u N0. exists u. split; [|split; [exists []; symmetry; apply app_nil_r|auto]].
      unfold wires_of in *. cbn [d_ups w_ups] in *. rewrite map_app. now apply nth_more. }
    specialize (IH Fb wf c j kf (later_trans _ _ _ (later_open _ _) W) N).
    replace (point_at (mkWorld (w_srv w1) (w_past w1) (w_ups w1 ++ [(i,cfresh)]) (w_org w1)) svs c) with (point_at w1 svs c); [exact IH|].
    unfold point_at. cbn [w_ups]. destruct (Nat.lt_trichotomy c (length (w_ups w1))) as [X|[->|X]].
    + now rewrite nth_error_app1.
    + rewrite nth_error_app2, Nat.sub_diag by reflexivity. rewrite (proj2 (nth_error_None _ _) (Nat.le_refl _)). cbn [nth_error].
      rewrite Un; [reflexivity|]. exact (reaches_count _ _ P).
    + rewrite !(proj2 (nth_error_None _ _)); [reflexivity|rewrite length_app; cbn; lia|lia].
  - assert (Lt : later w1 (mkWorld (w_srv w1) (w_past w1) (l ++ (i,k') :: m) (w_org w1))) by (eapply later_up; eassumption).
    destruct (kstep_ends _ _ _ S) as [E1 E2].
    assert (Fb : fed (wires_of w) (wires_of w1) kd svs).
    { eapply fed_back; [exact F|split; [exists []; symmetry; apply app_nil_r|auto]|]. intros c0 j0 u N0.
      apply ups_wire in N0 as (k0 & N0 & ->). rewrite E in N0. destruct (nth_swap _ _ (i,k') _ _ _ N0) as [[-> D]|[_ N1]].
      - injection D as -> ->. eexists. split; [apply ups_wire; exists k'; split; [cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|reflexivity]|]. exact (conj E1 E2).
      - eexists. split; [apply ups_wire; exists k0; split; [exact N1|reflexivity]|]. split; [exists []; symmetry; apply app_nil_r|auto]. }
    specialize (IH Fb wf c j kf (later_trans _ _ _ Lt W) N).
    change (down_at (mkWorld (w_srv w1) (w_past w1) (l ++ (i,k') :: m) (w_org w1)) kd) with (down_at w1 kd).
    destruct (Nat.eq_dec c (length l)) as [->|D].
    + assert (Pa : point_at w1 svs (length l) = Pt k (fst (server_at svs (length l))) (snd (server_at svs (length l)))) by (unfold point_at; rewrite E, nth_error_app2, Nat.sub_diag by reflexivity; reflexivity).
      assert (Pb : point_at (mkWorld (w_srv w1) (w_past w1) (l ++ (i,k') :: m) (w_org w1)) svs (length l) = Pt k' (fst (server_at svs (length l))) (snd (server_at svs (length l)))).
      { unfold point_at. cbn [w_ups]. rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity. }
      eapply upstream; [exact IH| |exact (aligned_in _ wf _ j kf kd svs L W N)]. rewrite Pa, Pb. apply client_move.
      destruct (fe_up _ _ _ _ F (length l) i (snd (wire_of (i,k')))) as [G1 G2].
      { apply ups_wire. exists k'. split; [cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|reflexivity]. }
      cbn [wire_of fst snd u_came u_end] in G1, G2. apply J_client; [exact S|exact G1|]. intros X Y. apply G2; [|exact Y].
      unfold end_at. destruct (nth_error (d_ups (wires_of w)) (length l)) as [[j0 u0]|] eqn:Z; [|reflexivity].
      destruct (u_end u0) eqn:Ue; [reflexivity|..]; (exfalso; assert (Ne : u_end u0 <> EOpen) by congruence;
        destruct (ups_end _ _ P _ _ _ Z Ne) as (u1 & Z1 & Z2); apply ups_wire in Z1 as (k1 & Z1 & ->); rewrite E, nth_error_app2, Nat.sub_diag in Z1 by reflexivity; injection Z1 as _ <-; cbn in Z2; congruence).
    + replace (point_at (mkWorld (w_srv w1) (w_past w1) (l ++ (i,k') :: m) (w_org w1)) svs c) with (point_at w1 svs c); [exact IH|].
      unfold point_at. cbn [w_ups]. rewrite E. destruct (Nat.lt_trichotomy c (length l)) as [X|[X|X]]; [now rewrite !nth_error_app1|contradiction|].
      rewrite !nth_error_app2 by lia. destruct (c - length l) eqn:Y; [lia|reflexivity].
Qed.

(** ** The program among its peers *)
(** The program is through with upstream connection [c], and closes it. *)
Definition released r W c := match r_phase r with Asking _ _ _ _ | Hearing _ _ _ _ _ => S c < length (d_ups W) | _ => c < length (d_ups W) end.
Definition joined ev (svs : list (sconn * list sconn)) := match ev with Opened | NotOpened => svs ++ [fresh_server] | _ => svs end.
Inductive Joint : list event -> relay -> cconn -> list (sconn * list sconn) -> Prop :=
| JT_open : Joint [] relay_open cfresh []
(** the program: a step of its own, or an order carried out; *)
| JT_next t r kd svs : Joint t r kd svs -> Joint t (snd (relay_next r)) kd svs
| JT_did t r kd svs o ev : Joint t r kd svs -> tells (fst (relay_next r)) o ev ->
    fed (ledger t) (ledger (t ++ [ev])) kd (joined ev svs) -> Joint (t ++ [ev]) (relay_did r o) kd (joined ev svs)
(** the client, which sees the end once the program has closed; *)
| JT_client t r kd kd' svs : Joint t r kd svs -> KStep cd kd kd' -> Begins (c_all kd') (d_sent (ledger t)) ->
    FinFrom (c_end kd) (c_end kd') (fst (relay_next r) = Quit) (c_all kd') (d_sent (ledger t)) -> Joint t r kd' svs
(** the server on one of the upstream connections. *)
| JT_server t r kd l s past s' m i u : Joint t r kd (l ++ (s,past) :: m) -> nth_error (d_ups (ledger t)) (length l) = Some (i,u) ->
    SStep sd s s' -> ExpectStep sd lv (s :: past) s' -> EarlyDec dd s s' -> Begins (s_all s') (u_sent u) ->
    FinFrom (s_end s) (s_end s') (released r (ledger t) (length l)) (s_all s') (u_sent u) -> Joint t r kd (l ++ (s',s :: past) :: m).

Lemma joint_exec t r kd svs : Joint t r kd svs -> RelayExec t r /\ length svs = length (d_ups (ledger t)).
Proof.
  induction 1 as [|t r kd svs J [E L]|t r kd svs o ev J [E L] T F|t r kd kd' svs J IH K B F|t r kd l s past s' m i u J [E L] N S X D B F]; auto.
  - split; [constructor|reflexivity].
  - split; [now apply RX_next|exact L].
  - split; [econstructor; eassumption|]. unfold ledger in *. rewrite fold_left_app. cbn [fold_left]. set (W := fold_left log1 t _) in *.
    assert (On : forall A (f : A -> A) l0, length (on_last f l0) = length l0) by (intros A f l0; induction l0 as [|a [|b l0] IH] using list_ind; cbn in *; congruence).
    destruct ev; cbn [log1 joined last_up open_up d_ups]; rewrite ?On, ?length_app; cbn; lia.
  - split; [exact E|]. rewrite length_app in *. exact L.
Qed.

Lemma released_closed r w W c i k : tracks r w -> wires_of w = shown (r_phase r) W -> released r W c -> nth_error (w_ups w) c = Some (i,k) -> c_mode k = MClosed.
Proof.
  intros T E Rl N. assert (Len : length (w_ups w) = length (d_ups (shown (r_phase r) W))) by (rewrite <- E; unfold wires_of; cbn [d_ups]; now rewrite length_map).
  destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp F Md Fi|r w Hp B Hl Hw Cl]; cbn [w_ups r_phase] in *.
  - exact (proj2 (proj2 B _ _ (nth_error_In _ _ N))).
  - assert (Lt : c < length ups).
    { rewrite length_app in Len. cbn in Len. unfold released in Rl. cbn [r_phase] in Rl. destruct Fi as [([->| ->] & _)|[-> _]]; cbn [shown open_up d_ups] in Len; rewrite ?length_app in Len; cbn in Len; lia. }
    rewrite nth_error_app1 in N by exact Lt. exact (proj2 (proj2 B _ _ (nth_error_In _ _ N))).
  - exact (proj2 (B _ _ (nth_error_In _ _ N))).
Qed.

Lemma shown_nth ph W c i u : nth_error (d_ups (shown ph W)) c = Some (i,u) -> nth_error (d_ups W) c = Some (i,u) \/ u = mkUp [] [] EOpen /\ length (d_ups W) <= c.
Proof.
  destruct ph; cbn [shown open_up d_ups]; auto. intros N. destruct (Nat.lt_ge_cases c (length (d_ups W))) as [L|L]; [rewrite nth_error_app1 in N by exact L; auto|].
  rewrite nth_error_app2 in N by exact L. destruct (c - length (d_ups W)) as [|[|?]]; try discriminate. injection N as _ <-. auto.
Qed.
Lemma shown_end ph W c : end_at (shown ph W) c = end_at W c.
Proof.
  unfold end_at. destruct (nth_error (d_ups W) c) as [[i u]|] eqn:N.
  - destruct ph; cbn [shown open_up d_ups]; rewrite ?N; try reflexivity. now rewrite nth_error_app1, N by (eapply nth_lt; exact N).
  - destruct (nth_error (d_ups (shown ph W)) c) as [[i u]|] eqn:M; [|reflexivity]. destruct (shown_nth _ _ _ _ _ M) as [X|[-> _]]; [congruence|reflexivity].
Qed.
Lemma fed_shown ph ph' W W' kd svs : fed W W' kd svs -> fed (shown ph W) (shown ph' W') kd svs.
Proof.
  intros [A B]. constructor.
  - destruct ph, ph'; exact A.
  - intros c i u N s. rewrite shown_end. destruct (shown_nth _ _ _ _ _ N) as [M|[-> _]]; [exact (B _ _ _ M)|]. split; [apply begins_nil|]. intros _ Y. discriminate Y.
Qed.

Record together t r kd svs w : Prop := {
  to_world : relays w;
  to_same : Corresponds t r w;
  to_client : Begins (s_all (w_srv w)) (c_out kd);
  to_server : forall c i u, nth_error (d_ups (ledger t)) c = Some (i,u) -> Begins (u_came u) (s_out (fst (server_at svs c)));
  to_runs : runs w kd svs }.
Lemma quiet_fed W t r kd svs w : together t r kd svs w -> W = ledger t -> fed W W kd svs.
Proof.
  intros T ->. pose proof (to_client _ _ _ _ _ T) as A. constructor.
  - assert (E : d_came (ledger t) = s_all (w_srv w)) by (change (s_all (w_srv w)) with (d_came (wires_of w)); rewrite (co_wires _ _ _ (to_same _ _ _ _ _ T)); now destruct (r_phase r)).
    rewrite E. split; [exact A|]. intros X Y. congruence.
  - intros c i u N s. split; [exact (to_server _ _ _ _ _ T _ _ _ N)|]. unfold end_at. rewrite N. intros X Y. congruence.
Qed.
Lemma unopened_length t r kd svs w : together t r kd svs w -> length svs = length (d_ups (ledger t)) -> unopened w svs.
Proof.
  intros T L c H. unfold server_at. apply nth_overflow. rewrite L. etransitivity; [|exact H].
  rewrite <- (length_map wire_of). change (map wire_of (w_ups w)) with (d_ups (wires_of w)). rewrite (co_wires _ _ _ (to_same _ _ _ _ _ T)). destruct (r_phase r); cbn [shown open_up d_ups]; rewrite ?length_app; lia.
Qed.
Lemma runs_same w kd svs svs' : (forall c, server_at svs' c = server_at svs c) -> runs w kd svs -> runs w kd svs'.
Proof. intros E R wf c i kf L N. specialize (R wf c i kf L N). unfold point_at in *. now rewrite E. Qed.
Lemma went_on t r kd svs w t' r' svs' w' : together t r kd svs w -> length svs = length (d_ups (ledger t)) -> reaches w w' -> tracks r' w' ->
  wires_of w' = shown (r_phase r') (ledger t') -> fed (ledger t) (ledger t') kd svs' -> (forall c, server_at svs' c = server_at svs c) -> together t' r' kd svs' w'.
Proof.
  intros T Len P T' W' F Sv. pose proof (relays_linked _ (to_world _ _ _ _ _ T)) as L. constructor.
  - exact (reaches_trans _ _ _ (to_world _ _ _ _ _ T) P).
  - constructor; [exact T'|exact W'|exact (tracks_left _ _ T')].
  - assert (E : s_all (w_srv w') = d_came (ledger t')) by (change (s_all (w_srv w')) with (d_came (wires_of w')); rewrite W'; now destruct (r_phase r')).
    rewrite E. exact (proj1 (fe_down _ _ _ _ F)).
  - intros c i u N. exact (proj1 (fe_up _ _ _ _ F _ _ _ N)).
  - apply (runs_on w w' kd svs' P L).
    + intros c H. rewrite Sv. exact (unopened_length _ _ _ _ _ T Len c H).
    + rewrite W', (co_wires _ _ _ (to_same _ _ _ _ _ T)). now apply fed_shown.
    + exact (runs_same _ _ _ _ Sv (to_runs _ _ _ _ _ T)).
Qed.

(** *** The peers' own steps *)
Lemma client_goes t r kd kd' svs w : together t r kd svs w -> length svs = length (d_ups (ledger t)) -> KStep cd kd kd' -> Begins (c_all kd') (d_sent (ledger t)) ->
  FinFrom (c_end kd) (c_end kd') (fst (relay_next r) = Quit) (c_all kd') (d_sent (ledger t)) -> exists w', together t r kd' svs w'.
Proof.
  intros T Len S B F.
  assert (X : exists w', together t r kd svs w' /\ FinFrom (c_end kd) (c_end kd') (WriteEnded (w_srv w')) (c_all kd') (d_sent (ledger t))).
  { destruct (c_end kd) eqn:E0; [|exists w; split; [exact T|intros X; discriminate X]..]. destruct (c_end kd') eqn:E1; [exists w; split; [exact T|intros _ X; discriminate X]| |exists w; split; [exact T|intros _ X; discriminate X]].
    destruct (F eq_refl eq_refl) as [Q A]. destruct (quit_closed _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ T)) (relays_linked _ (to_world _ _ _ _ _ T)) Q) as (w' & P & T' & W & Sh).
    exists w'. split; [|intros _ _; split; [left; exact Sh|exact A]].
    eapply went_on; [exact T|exact Len|exact P|exact T'|rewrite W; exact (co_wires _ _ _ (to_same _ _ _ _ _ T))|eapply quiet_fed; [exact T|reflexivity]|reflexivity]. }
  destruct X as (w' & T' & F'). exists w'. assert (Eo : s_out (w_srv w') = d_sent (ledger t)).
  { change (s_out (w_srv w')) with (d_sent (wires_of w')). rewrite (co_wires _ _ _ (to_same _ _ _ _ _ T')). now destruct (r_phase r). }
  destruct T' as [R C A Sv Ru]. constructor; auto.
  - exact (begins_trans _ _ _ A (proj1 (kstep_out _ _ _ S))).
  - intros wf c i kf L N. eapply downstream; [exact (Ru wf c i kf L N)| |].
    + apply client_move. apply J_client; [exact S|rewrite Eo; exact B|rewrite Eo; exact F'].
    + exact (aligned_in _ wf c i kf kd' svs (relays_linked _ R) L N).
Qed.
Lemma server_at_mid l x m c : server_at (l ++ x :: m) c = if c =? length l then x else server_at (l ++ fresh_server :: m) c.
Proof.
  unfold server_at. destruct (Nat.eqb_spec c (length l)) as [->|D]; [rewrite app_nth2 by lia; now rewrite Nat.sub_diag|].
  destruct (Nat.lt_ge_cases c (length l)) as [L|L]; [now rewrite !app_nth1|]. rewrite !app_nth2 by exact L. destruct (c - length l) eqn:E; [lia|reflexivity].
Qed.
Lemma server_goes t r kd l s past s' m i u w : together t r kd (l ++ (s,past) :: m) w -> length (l ++ (s,past) :: m) = length (d_ups (ledger t)) ->
  nth_error (d_ups (ledger t)) (length l) = Some (i,u) -> SStep sd s s' -> ExpectStep sd lv (s :: past) s' -> EarlyDec dd s s' -> Begins (s_all s') (u_sent u) ->
  FinFrom (s_end s) (s_end s') (released r (ledger t) (length l)) (s_all s') (u_sent u) -> together t r kd (l ++ (s',s :: past) :: m) w.
Proof.
  intros [R C A Sv Ru] Len N S X D B F. pose proof (relays_linked _ R) as L0.
  assert (Nk : exists k, nth_error (w_ups w) (length l) = Some (i,k) /\ u = snd (wire_of (i,k))).
  { apply ups_wire. rewrite (co_wires _ _ _ C). destruct (r_phase r); try exact N. cbn [shown open_up d_ups]. now apply nth_more. }
  destruct Nk as (k & Nk & ->). cbn [wire_of snd u_sent] in B, F. constructor; auto.
  - intros c j u0 M. rewrite server_at_mid. specialize (Sv _ _ _ M). rewrite server_at_mid in Sv. destruct (c =? length l); [|exact Sv].
    cbn [fst] in *. exact (begins_trans _ _ _ Sv (proj1 (sstep_out _ _ _ S))).
  - intros wf c j kf L M. specialize (Ru wf c j kf L M). destruct (Nat.eq_dec c (length l)) as [->|Ne].
    + assert (P : forall x, point_at w (l ++ x :: m) (length l) = Pt k (fst x) (snd x)) by (intros x; unfold point_at; rewrite Nk, server_at_mid, Nat.eqb_refl; reflexivity).
      eapply upstream; [exact Ru| |exact (aligned_in _ wf _ j kf kd _ L0 L M)]. rewrite !P. cbn [fst snd]. apply server_move; [|exact S|exact X|exact D].
      apply J_server; [exact S|exact B|]. intros Y Z. destruct (F Y Z) as [Rl E]. split; [|exact E]. left. exact (released_closed _ _ _ _ _ _ (co_tracks _ _ _ C) (co_wires _ _ _ C) Rl Nk).
    + assert (P : point_at w (l ++ (s',s :: past) :: m) c = point_at w (l ++ (s,past) :: m) c).
      { unfold point_at. rewrite (server_at_mid l (s',s :: past) m c), (server_at_mid l (s,past) m c). now rewrite (proj2 (Nat.eqb_neq _ _) Ne). }
      rewrite P. exact Ru.
Qed.

Theorem joint_together t r kd svs : Joint t r kd svs -> exists w, together t r kd svs w.
Proof.
  intros J. induction J as [|t r kd svs J (w & T)|t r kd svs o ev J (w & T) O F|t r kd kd' svs J (w & T) K B F|t r kd l s past s' m i u J (w & T) N S X D B F].
  - exists world0. constructor.
    + constructor.
    + constructor; [exact tracks_open|reflexivity|reflexivity].
    + apply begins_nil.
    + intros [|c]; discriminate.
    + intros wf c i kf L N. replace (point_at world0 [] c) with start by (unfold point_at; destruct c; reflexivity). apply HFInterleave.initial.
      split; [reflexivity|]. split; [reflexivity|discriminate].
  - destruct (joint_exec _ _ _ _ J) as [_ Len]. destruct (next_from w (relays_linked _ (to_world _ _ _ _ _ T)) _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ T)) RL_start) as (w' & P & T' & W).
    exists w'. eapply went_on; [exact T|exact Len|exact P|exact T'|exact (W _ (co_wires _ _ _ (to_same _ _ _ _ _ T)))|eapply quiet_fed; [exact T|reflexivity]|reflexivity].
  - destruct (joint_exec _ _ _ _ J) as [_ Len]. destruct (did_from w (relays_linked _ (to_world _ _ _ _ _ T)) _ _ _ _ O (co_tracks _ _ _ (to_same _ _ _ _ _ T)) RL_start) as (w' & P & T' & W).
    exists w'. eapply went_on; [exact T|exact Len|exact P|exact T'| |exact F|].
    + rewrite (W _ (co_wires _ _ _ (to_same _ _ _ _ _ T))), (told _ _ _ O). unfold ledger. now rewrite fold_left_app.
    + intros c. assert (Mo : forall c, server_at (svs ++ [fresh_server]) c = server_at svs c).
      { clear. intros c. unfold server_at. destruct (Nat.lt_trichotomy c (length svs)) as [L|[->|L]]; [now rewrite app_nth1|rewrite app_nth2 by lia; rewrite Nat.sub_diag; symmetry; apply nth_overflow; lia|].
        rewrite !nth_overflow by (rewrite ?length_app; cbn; lia). reflexivity. }
      destruct ev; cbn [joined]; auto.
  - destruct (joint_exec _ _ _ _ J) as [_ Len]. eapply client_goes; eassumption.
  - destruct (joint_exec _ _ _ _ J) as [_ Len]. exists w. eapply server_goes; eassumption.
Qed.

(** One downstream connection, and as many upstream ones as were opened:
    a single state of HF's relation, and for each connection a run of
    [HFInterleave] over that same downstream one. *)
Theorem joint_runs t r kd svs : Joint t r kd svs -> RelayExec t r /\ length svs = length (d_ups (ledger t)) /\ exists w, relays w /\ Corresponds t r w /\
  EJPath cd hop relay_dec BySent (kd,w_srv w) (w_srv w :: w_past w) /\
  forall c i k, nth_error (w_ups w) c = Some (i,k) -> exists s past, (nth_error svs c = Some (s,past) \/ c = length svs /\ s = sfresh /\ past = []) /\
    run (link_to line_down line_up w c i) (Pt kd (w_srv w) (w_past w)) (Pt k s past).
Proof.
  intros J. destruct (joint_exec _ _ _ _ J) as [E L]. destruct (joint_together _ _ _ _ J) as (w & T). split; [exact E|]. split; [exact L|].
  exists w. split; [exact (to_world _ _ _ _ _ T)|]. split; [exact (to_same _ _ _ _ _ T)|]. split.
  - pose proof (to_runs _ _ _ _ _ T _ (length (w_ups w)) 0 cfresh (later_open w 0) ltac:(cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity)) as R.
    exact (proj1 (proj2 (projections _ _ _ R))).
  - intros c i k N. pose proof (to_runs _ _ _ _ _ T w c i k (later_refl w) N) as R. unfold point_at, down_at in R. rewrite N in R.
    destruct (nth_error svs c) as [[s past]|] eqn:Q.
    + exists s,past. split; [now left|]. unfold server_at in R. now rewrite (nth_error_nth _ _ _ Q) in R.
    + exists sfresh,[]. apply nth_error_None in Q. unfold server_at in R. rewrite nth_overflow in R by exact Q. split; [right|exact R]. split; [|auto].
      apply nth_lt in N. rewrite <- (length_map wire_of) in N. change (map wire_of (w_ups w)) with (d_ups (wires_of w)) in N.
      rewrite (co_wires _ _ _ (to_same _ _ _ _ _ T)) in N. rewrite L in *. destruct (r_phase r); cbn [shown open_up d_ups] in N; rewrite ?length_app in N; cbn in N; lia.
Qed.
End Peers.
