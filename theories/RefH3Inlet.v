(** What comes to a program of [RefH3Dynamic] from another one, and what it
    passes on to its controller.

    [side_in] and [side_out] compare the two wires at one side: the events
    of the transport with those that the controller gets, the acts of the
    program with those of the controller.  [way_over] has the streams of
    one direction ([RefH3Link.link]) and the SETTINGS.  [inlet_right]:
    whatever a transport as in [RefH3Wide] brings, the program does not
    give up, and its controller gets events that such a transport between
    the two controllers could have brought. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide RefH3Life RefH3Press RefH3Joint RefH3Dynamic RefH3Follow RefH3Link RefH3Whole.
Import ListNotations.

(** ** SETTINGS *)
Definition said_settings room wait : settings_list := [(1,room);(7,wait)].
Lemma vint_length n : 1 <= length (vint n) <= 2. Proof. unfold vint. destruct (_ <? _); cbn; lia. Qed.
Lemma settings_read room wait r : room < vlimit -> wait < vlimit -> read_one Open (settings_of room wait ++ r) = Next (FSettings (said_settings room wait)) r.
Proof.
  intros A B. unfold settings_of. set (pl := flat_map _ _). assert (E : pl = vint 1 ++ vint room ++ vint 7 ++ vint wait) by (unfold pl; cbn [flat_map fst snd]; now rewrite app_nil_r, <- !app_assoc).
  assert (L : length pl < vlimit) by (rewrite E, !length_app; pose proof (vint_length 1); pose proof (vint_length room); pose proof (vint_length 7); pose proof (vint_length wait); unfold vlimit; lia).
  unfold read_one. rewrite frame_back by (auto; unfold vlimit; lia). unfold decode. cbn [HFH3ControlWire.tag HFH3ControlWire.payload]. unfold settings_payload.
  assert (P : 2 <= length pl) by (rewrite E, !length_app; pose proof (vint_length 1); pose proof (vint_length room); lia).
  assert (R : forall n, read_pairs (Datatypes.S (Datatypes.S n)) pl = Some (said_settings room wait)).
  { intros n. rewrite E. cbn [read_pairs]. assert (N : forall k x, exists b y, vint k ++ x = b :: y) by (intros k x; unfold vint; destruct (_ <? _); cbn; eauto).
    destruct (N 1 (vint room ++ vint 7 ++ vint wait)) as (b1 & y1 & N1). rewrite N1, <- N1, vint_read by (unfold vlimit; lia). rewrite vint_read by exact A. destruct (N 7 (vint wait)) as (b2 & y2 & N2). rewrite N2, <- N2, vint_read by (unfold vlimit; lia).
    rewrite <- (app_nil_r (vint wait)), vint_read by exact B. now destruct n. }
  destruct (length pl) as [|[|n]] eqn:Lp; [lia|lia|]. now rewrite (R n).
Qed.
Lemma settings_enter who room wait : exists st, enter who NeedSettings (FSettings (said_settings room wait)) = Live st. Proof. cbn. eauto. Qed.
Lemma settings_in room wait : setting_in (said_settings room wait) 1 = room /\ setting_in (said_settings room wait) 7 = wait. Proof. split; reflexivity. Qed.

(** The control stream of a side with these limits: on the wire [S], and as
    its controller writes it [s]; what has come of each, [R] and [r]. *)
Definition greeted room wait (S s : bytes) := (S = [] /\ s = []) \/ exists q, S = vint 0 ++ settings_of room wait ++ q /\ s = my_hello ++ q.
Definition greeting_read room wait (wc : way) (R r : bytes) := match wc with
  | Untyped [] => R = [] /\ r = []
  | Greeting b => R = vint 0 ++ b /\ r = [] /\ forall f y, read_one Open b <> Next f y
  | Straight => exists q, R = vint 0 ++ settings_of room wait ++ q /\ r = my_hello ++ q
  | _ => False end.

(** ** The two wires at one side *)
Definition req := identifiers AtClient Bidi.
Definition single e := match e with H3Reset _ _ | H3Stopped _ _ => True | _ => False end.
Record side_in (r : bool) (room wait : nat) (E E' : list event3) (y : dyn3) : Prop := {
  si_open : begun E <-> begun E';
  si_over : In H3Ends E <-> In H3Ends E';
  si_single : forall e, single e -> In e E <-> In e E';
  si_fin : forall id, finned E' id <-> exists l, lane_of (m_lanes (y_in y)) id = Some l /\ read_out l = true;
  si_came : forall id, finned E id -> exists l, lane_of (m_lanes (y_in y)) id = Some l /\ spent l = true;
  si_ended : forall id l, lane_of (m_lanes (y_in y)) id = Some l -> l_fin l = true -> finned E id;
  si_ways : forall p, In p (y_ways y) -> match snd p with Greeting _ | Straight => fst p = my_control (negb r) | Instructions _ => fst p = my_encoder (negb r) | Feedback _ => fst p = my_decoder (negb r) | Untyped _ => False end;
  si_enc : way_of (y_ways y) (my_control (negb r)) <> Straight -> y_enc y = None;
  si_room : y_room y = room /\ y_wait y = wait }.
Record side_out (w : bool) (A A' : list action3) : Prop := {
  so_acts : forall a, sendless a -> In a A <-> In a A';
  so_ended : forall id, ended_by A id <-> ended_by A' id;
  so_whole : forall id b fin, In (H3Send id b fin) A' -> req id -> fin = true;
  so_only : forall id, sent A id <> [] -> req id \/ id = my_control w \/ id = my_decoder w \/ id = my_encoder w }.
(** One direction: [w] writes, with [A] and [A']; the other side has read
    [E] and passed on [E'].  [rw], [ww] are the limits of the writer, [rr]
    and [wr] those of the reader; [G] is what has come to the writer on the
    reader's decoder stream. *)
Record way_over (w : bool) rw ww rr wr outs (yw yr : dyn3) (A A' : list action3) (E E' : list event3) (G : bytes) : Prop := {
  wo_link : link w rr wr outs (y_enc yw) (y_deaf yw) (way_of (y_ways yw) (my_decoder (negb w))) (y_in yr) (way_of (y_ways yr) (my_encoder w)) (sent A) (sent A') (heard E) G;
  wo_wrote : greeted rw ww (sent A (my_control w)) (sent A' (my_control w));
  wo_read : greeting_read rw ww (way_of (y_ways yr) (my_control w)) (heard E (my_control w)) (heard E' (my_control w));
  wo_told : forall id, req id -> heard E' id = told (y_in yr) id;
  wo_ended : forall id, finned E id -> ended_by A id }.

(** ** Numbers *)
Lemma apart w id : req id -> id <> my_control w /\ id <> my_decoder w /\ id <> my_encoder w.
Proof. intros [_ M]. destruct w; repeat split; intros ->; vm_compute in M; discriminate. Qed.
Lemma uni_apart w : my_control w <> my_decoder w /\ my_control w <> my_encoder w /\ my_decoder w <> my_encoder w.
Proof. destruct w; repeat split; vm_compute; discriminate. Qed.
Lemma uni_here r id : id = my_control (negb r) \/ id = my_decoder (negb r) \/ id = my_encoder (negb r) -> peer_uni r id = true.
Proof. intros [->|[->| ->]]; destruct r; vm_compute; reflexivity. Qed.
Lemma req_here r id : req id -> peer_uni r id = false /\ request_id id = true.
Proof. intros N. split; [|now apply request_right]. destruct N as [_ M]. unfold peer_uni. rewrite M. destruct r; cbn; apply andb_false_r. Qed.
Lemma way_there ws id : way_of ws id <> Untyped [] -> exists w, In (id,w) ws /\ way_of ws id = w.
Proof.
  unfold way_of. destruct (find _ ws) as [[j w]|] eqn:F; [|congruence]. intros _. apply find_some in F as [I E]. cbn [fst] in E. apply Nat.eqb_eq in E. subst j. eauto.
Qed.
Lemma way_new ws id w j : way_of ((id,w) :: ws) j = if id =? j then w else way_of ws j.
Proof. unfold way_of. cbn [find fst]. now destruct (_ =? _). Qed.
Lemma way_none r room wait E E' y id : side_in r room wait E E' y -> id <> my_control (negb r) -> id <> my_decoder (negb r) -> id <> my_encoder (negb r) -> way_of (y_ways y) id = Untyped [].
Proof.
  intros H N1 N2 N3. pose proof (way_there (y_ways y) id) as X. destruct (way_of (y_ways y) id) as [[|b x]|b| |b|b]; [reflexivity|..]; destruct (X ltac:(discriminate)) as (w & I & <-); apply (si_ways _ _ _ _ _ _ H) in I; cbn [snd fst] in I; congruence || contradiction.
Qed.

(** ** Two readings of one event *)
Lemma begun_snoc_iff E E' e es : (begun E <-> begun E') -> (begun [e] <-> begun es) -> begun (E ++ [e]) <-> begun (E' ++ es).
Proof. unfold begun. intros A B. rewrite !in_app_iff, A. now rewrite B. Qed.
Lemma news_only m m' e : In e (news m m') -> exists d, e = H3Came d. Proof. intros I. apply news_from in I as (l & _ & _ & -> & _). eauto. Qed.
Lemma finned_news m m' id : NoDup (map l_id (m_lanes m')) -> finned (news m m') id <-> exists l', lane_of (m_lanes m') id = Some l' /\ now_out m l' = true.
Proof.
  intros N. split.
  - intros (d & I & Ed & F). apply news_from in I as (l' & J & _ & X & _). injection X as ->. cbn [r3_sid r3_fin] in *. subst id. exists l'. split; [|exact F]. revert J N. clear. unfold lane_of. induction (m_lanes m') as [|a ls IH]; [intros []|]. cbn [map find]. intros [->|J] N; [now rewrite Nat.eqb_refl|].
    inversion N as [|? ? N1 N2]; subst. destruct (Nat.eqb_spec (l_id a) (l_id l')) as [Q|_]; [destruct N1; rewrite Q; now apply in_map|auto].
  - intros (l' & L & F). apply lane_in in L as [I <-]. exists (mkDelivery (l_id l') (flat_map retell (fresh_news m l')) (now_out m l')). split; [|auto]. unfold news. apply in_flat_map. exists l'. split; [exact I|]. destruct (news1_shape m l') as [(_ & _ & X)|(-> & _)]; [congruence|now left].
Qed.
Lemma snoc_in {A} (l : list A) x y : In y (l ++ [x]) <-> In y l \/ x = y. Proof. rewrite in_app_iff. cbn. tauto. Qed.
Lemma finned_app_iff a b id : finned (a ++ b) id <-> finned a id \/ finned b id.
Proof. split; [intros (d & I & X); apply in_app_or in I as [I|I]; [left|right]; now exists d|intros [(d & I & X)|(d & I & X)]; exists d; (split; [apply in_or_app; auto|exact X])]. Qed.
Lemma finned_came d id : finned [H3Came d] id <-> r3_sid d = id /\ r3_fin d = true.
Proof. split; [intros (x & [[= ->]|[]] & X); exact X|intros X; exists d; split; [now left|exact X]]. Qed.

(** ** What a transport brings to a program whose connection is open *)
Section Inlet.
Variables (cuts r : bool) (room wait room' wait' : nat) (theirs mine_ : list (list part)) (P R p q : trace3) (y yp : dyn3) (Ep Ep' : list event3) (Gp : bytes).
Local Abbreviation kc := (my_control (negb r)).
Local Abbreviation kd := (my_decoder (negb r)).
Local Abbreviation ke := (my_encoder (negb r)).
Hypothesis Sv : c_server (y_base y) = r.
Hypothesis Rooms : (room < vlimit /\ wait < vlimit) /\ room' < vlimit /\ wait' < vlimit.
Hypothesis Hi : side_in r room wait (events3 R) (events3 q) y.
Hypothesis Ho : side_out r (acts3 R) (acts3 q).
Hypothesis Hp : side_out (negb r) (acts3 P) (acts3 p).
Hypothesis Win : way_over (negb r) room' wait' room wait theirs yp y (acts3 P) (acts3 p) (events3 R) (events3 q) Gp.
Hypothesis Wout : way_over r room wait room' wait' mine_ y yp (acts3 R) (acts3 q) Ep Ep' (heard (events3 R) kd).
Hypothesis Op : open_for q.
Hypothesis Ended : forall id, ended_by (acts3 p) id -> req id.
Hypothesis Named : forall id code, In (H3Drop id code) (acts3 p) \/ In (H3Quit id code) (acts3 p) \/ In (H3Quit id code) (acts3 q) -> req id.
Hypothesis Settled : forall id, reset_in (events3 q) id -> exists l, lane_of (m_lanes (y_in y)) id = Some l /\ (read_out l = true \/ l_quit l = true).
Hypothesis Known : r = false -> forall id, req id -> sent (acts3 P) id <> [] \/ ended_by (acts3 P) id -> lane_of (m_lanes (y_in y)) id <> None.
Hypothesis Scans : r = true -> forall id ps, script theirs id = Some ps -> exists s, scan Request (meant ps) = Some s.
Hypothesis Said : sent (acts3 P) kd = [] \/ sent (acts3 P) kd = vint 3 ++ flat_map write_feedback (reports (m_log (y_in yp))).
Hypothesis On : sent (acts3 R) (my_encoder r) <> [].

Record brought e y1 pre es : Prop := {
  br_base : y_base y1 = y_base y;
  br_batch : batch cuts p q es;
  br_in : side_in r room wait (events3 R ++ [e]) (events3 q ++ es) y1;
  br_onto : onto (y_in y) (y_in y1);
  br_log : exists ys, m_log (y_in y1) = m_log (y_in y) ++ ys;
  br_read : way_over (negb r) room' wait' room wait theirs yp y1 (acts3 P) (acts3 p) (events3 R ++ [e]) (events3 q ++ es) Gp;
  br_wrote : way_over r room wait room' wait' mine_ y1 yp (acts3 R ++ pre) (acts3 q) Ep Ep' (heard (events3 R ++ [e]) kd);
  br_pre : pre = [] \/ exists x, pre = [H3Send (my_encoder r) x false] }.
Lemma log_same : exists ys, m_log (y_in y) = m_log (y_in y) ++ ys. Proof. exists []. now rewrite app_nil_r. Qed.
Lemma heard_quiet es e id : (forall d, e <> H3Came d) -> heard (es ++ [e]) id = heard es id.
Proof. intros N. rewrite heard_snoc. destruct e; try apply app_nil_r. destruct (N d eq_refl). Qed.
Lemma finned_quiet es e id : (forall d, e <> H3Came d) -> finned (es ++ [e]) id <-> finned es id.
Proof. intros N. rewrite finned_app_iff. split; [intros [X|(d & [X|[]] & _)]; [exact X|destruct (N d X)]|auto]. Qed.
(** Events that the program passes on as they are. *)
Lemma passed e : (forall d, e <> H3Came d) -> idle3 e \/ carries cuts p q e -> inlet y e = Brings y [] [e] -> brought e y [] [e].
Proof.
  intros N B _. pose proof Hi as [A1 A2 A3 A4 A5 A6 A7 A8 A9]. pose proof Win as [B1 B2 B3 B4 B5]. constructor; auto; try reflexivity.
  - now apply BA_one.
  - constructor; auto; unfold begun in *; intros; rewrite ?in_app_iff, ?(finned_quiet _ _ _ N) in *; auto; try (now rewrite A1); try (now rewrite A2); try (now rewrite (A3 _ H)). now apply A6 with l.
  - apply onto_refl.
  - apply log_same.
  - constructor; auto; [eapply link_ext; [exact B1| | |]; try reflexivity; [intros id _; repeat split; now apply heard_quiet|now apply heard_quiet]|now rewrite !heard_quiet by exact N|intros id Nu; rewrite heard_quiet by exact N; auto|intros id X; rewrite (finned_quiet _ _ _ N) in X; auto].
  - rewrite app_nil_r, heard_quiet by exact N. exact Wout.
Qed.
Lemma idle_brought e : idle3 e -> inlet y e = Brings y [] [e] /\ brought e y [] [e].
Proof.
  intros I. assert (E : inlet y e = Brings y [] [e]) by (destruct I as [->|(j & ->)]; reflexivity). split; [exact E|]. apply passed; [destruct I as [->|(j & ->)]; discriminate|now left|exact E].
Qed.
Lemma reset_brought id code : carries cuts P R (H3Reset id code) -> inlet y (H3Reset id code) = Brings y [] [H3Reset id code] /\ brought (H3Reset id code) y [] [H3Reset id code].
Proof.
  intros B. inversion B as [| |? ? Oo Nf Nr X| |]; subst.
  assert (X' : In (H3Drop id code) (acts3 p) \/ In (H3Quit id code) (acts3 q)) by (destruct X as [X|X]; [left; apply (so_acts _ _ _ Hp)|right; apply (so_acts _ _ _ Ho)]; auto; exact I).
  assert (Nu : req id) by (apply (Named id code); tauto). destruct (apart (negb r) _ Nu) as (N1 & N2 & N3).
  assert (E : inlet y (H3Reset id code) = Brings y [] [H3Reset id code]) by (cbn [inlet]; now rewrite (way_none _ _ _ _ _ _ _ Hi N1 N2 N3)). split; [exact E|]. apply passed; [discriminate|right|exact E]. apply C_reset; [exact Op| | |exact X'].
  - intros F. apply (si_fin _ _ _ _ _ _ Hi) in F as (l & L & Ro). apply Nf, (si_ended _ _ _ _ _ _ Hi _ _ L). unfold read_out in Ro. now destruct (l_fin l).
  - intros (k & I). apply Nr. exists k. now apply (si_single _ _ _ _ _ _ Hi).
Qed.
Lemma stopped_brought id code : carries cuts P R (H3Stopped id code) -> inlet y (H3Stopped id code) = Brings y [] [H3Stopped id code] /\ brought (H3Stopped id code) y [] [H3Stopped id code].
Proof.
  intros B. inversion B as [| | |? ? Oo Ns X|]; subst. apply (so_acts _ _ _ Hp) in X; [|exact I]. assert (Nu : req id) by (apply (Named id code); tauto). destruct (apart r _ Nu) as (_ & _ & N3).
  assert (E : inlet y (H3Stopped id code) = Brings y [] [H3Stopped id code]) by (cbn [inlet]; rewrite Sv, (proj2 (Nat.eqb_neq _ _) N3); reflexivity). split; [exact E|]. apply passed; [discriminate|right|exact E]. apply C_stopped; [exact Op| |exact X].
  intros (k & I). apply Ns. exists k. now apply (si_single _ _ _ _ _ _ Hi).
Qed.

(** *** Octets *)
Section Came.
Variables (d : ref3_delivery) (z : bytes).
Let id := r3_sid d.
Let e := H3Came d.
Let E1 := events3 R ++ [e].
Hypothesis Nf : ~ finned (events3 R) id.
Hypothesis Nr : ~ reset_in (events3 R) id.
Hypothesis Eq : heard (events3 R) id ++ r3_data d ++ z = sent (acts3 P) id.
Hypothesis Some_ : r3_data d <> [] \/ r3_fin d = true.
Hypothesis Fin : r3_fin d = true -> z = [] /\ ended_by (acts3 P) id.
Lemma heard_here : heard E1 id = heard (events3 R) id ++ r3_data d. Proof. unfold E1, e, id. rewrite heard_snoc. cbn [heard1]. now rewrite Nat.eqb_refl. Qed.
Lemma heard_there j : j <> id -> heard E1 j = heard (events3 R) j. Proof. intros N. unfold E1, e. apply heard_other. intros X. apply N. symmetry. exact X. Qed.
Lemma fin_req : r3_fin d = true -> req id. Proof. intros F. apply Ended, (so_ended _ _ _ Hp), Fin, F. Qed.
Lemma ended1 j : finned E1 j -> ended_by (acts3 P) j.
Proof. unfold E1. rewrite finned_app_iff. intros [X|X]; [now apply (wo_ended _ _ _ _ _ _ _ _ _ _ _ _ _ Win)|]. apply finned_came in X as [<- X]. now apply Fin. Qed.
Lemma which : req id \/ id = kc \/ id = kd \/ id = ke.
Proof. destruct Some_ as [D|F]; [|left; exact (fin_req F)]. apply (so_only _ _ _ Hp). rewrite <- Eq. intros X. apply app_eq_nil in X as [_ X]. now apply app_eq_nil in X as [X _]. Qed.
(** The streams go on: what has been read is passed on. *)
Theorem refresh_right y0 m wi : y_base y0 = y_base y -> y_in y0 = y_in y -> y_enc y0 = y_enc y -> y_deaf y0 = y_deaf y -> y_room y0 = y_room y /\ y_wait y0 = y_wait y ->
  way_of (y_ways y0) ke = wi -> way_of (y_ways y0) kd = way_of (y_ways y) kd -> way_of (y_ways y0) kc = way_of (y_ways y) kc -> id <> kc -> id <> kd ->
  (forall x, In x (y_ways y0) -> In x (y_ways y) \/ exists b, x = (ke,Instructions b)) ->
  reads (negb r) room wait theirs (y_enc yp) (y_deaf yp) (way_of (y_ways yp) (my_decoder (negb (negb r)))) wi (sent (acts3 P)) (sent (acts3 p)) (heard E1) Gp (y_in y) m ->
  (forall j l, lane_of (m_lanes m) j = Some l -> l_fin l = true -> finned E1 j) -> (forall j, finned E1 j -> exists l, lane_of (m_lanes m) j = Some l /\ spent l = true) ->
  exists y1 es, refresh y0 m = Brings y1 [] es /\ brought e y1 [] es.
Proof.
  intros Y1 Y2 Y3 Y4 Y5 Wi Wd Wc Nc Nd Ws (m2 & Sw & Lk & On' & Lg) Hf Hc. pose proof Hi as [A1 A2 A3 A4 A5 A6 A7 A8 A9]. pose proof Win as [B1 B2 B3 B4 B5]. pose proof Wout as [C1 C2 C3 C4 C5].
  unfold refresh. rewrite Y1. unfold me. rewrite Sv. unfold reader in Sw. rewrite negb_involutive in Sw. rewrite Sw, Y2. set (m' := counted m2) in *. exists (set_in y0 m'),(news (y_in y) m'). split; [reflexivity|].
  assert (Nd' : NoDup (map l_id (m_lanes m'))) by (destruct Lk as (? & ? & ? & ? & ? & ? & ? & [Lk _ _ _ _ _]); exact (lanes_apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lk)).
  assert (Lk' := Lk). destruct Lk' as (e0 & x0 & W0 & z0 & past0 & fb0 & due0 & [Rw _ _ _ _ _]).
  assert (Same : forall j, match lane_of (m_lanes m) j with Some l => exists l', lane_of (m_lanes m') j = Some l' /\ l_fin l' = l_fin l /\ l_quit l' = l_quit l | None => lane_of (m_lanes m') j = None end).
  { intros j. pose proof (swept_lookup _ _ _ Sw j) as X. unfold m'. rewrite (proj1 (counted_facts m2)). destruct (lane_of (m_lanes m) j); [|exact X]. destruct X as (l' & L & _ & (_ & _ & X1 & X2 & _)). eauto. }
  assert (Hf' : forall j l', lane_of (m_lanes m') j = Some l' -> l_fin l' = true -> finned E1 j).
  { intros j l' L F. specialize (Same j). destruct (lane_of (m_lanes m) j) as [l|] eqn:X; [|congruence]. destruct Same as (l1 & L1 & F1 & _). apply (Hf _ _ X). congruence. }
  assert (Hc' : forall j, finned E1 j -> exists l, lane_of (m_lanes m') j = Some l /\ spent l = true).
  { intros j F. destruct (Hc _ F) as (l & L & S). specialize (Same j). rewrite L in Same. destruct Same as (l1 & L1 & F1 & Q1). exists l1. split; [exact L1|]. unfold spent in *. congruence. }
  assert (Told : forall j, req j -> heard (events3 q ++ news (y_in y) m') j = told m' j) by (intros j Nu; rewrite heard_app, (B4 _ Nu); symmetry; now apply told_grows).
  assert (Quiet : forall j l l', lane_of (m_lanes (y_in y)) j = Some l -> read_out l = true \/ l_quit l = true -> lane_of (m_lanes m') j = Some l' -> l' = l /\ fresh_news (y_in y) l' = [] /\ now_out (y_in y) l' = false).
  { intros j l l' L S L'. specialize (On' j). rewrite L in On'. destruct On' as (l1 & L1 & _ & _ & _ & _ & X). specialize (X S). assert (l' = l) as -> by congruence. split; [reflexivity|]. unfold fresh_news, now_out. destruct (lane_in _ _ _ L) as [_ ->]. rewrite L, skipn_all. split; [reflexivity|]. now destruct (read_out l). }
  assert (Fresh : forall l', In l' (m_lanes m') -> flat_map retell (fresh_news (y_in y) l') <> [] \/ now_out (y_in y) l' = true -> forall l, lane_of (m_lanes (y_in y)) (l_id l') = Some l -> read_out l = true \/ l_quit l = true -> False).
  { intros l' I S l L X. assert (L' : lane_of (m_lanes m') (l_id l') = Some l') by (clear - I Nd'; unfold lane_of; induction (m_lanes m') as [|a ls IH]; [destruct I|]; cbn [map find] in *; inversion Nd' as [|? ? N1 N2]; subst; destruct I as [->|I]; [now rewrite Nat.eqb_refl|]; destruct (Nat.eqb_spec (l_id a) (l_id l')) as [Q|_]; [destruct N1; rewrite Q; now apply in_map|auto]).
    destruct (Quiet _ _ _ L X L') as (_ & Q1 & Q2). rewrite Q1, Q2 in S. destruct S as [S|S]; [now apply S|discriminate]. }
  assert (Look : forall l', In l' (m_lanes m') -> lane_of (m_lanes m') (l_id l') = Some l').
  { intros l' I. clear - I Nd'. unfold lane_of. induction (m_lanes m') as [|a ls IH]; [destruct I|]. cbn [map find] in *. inversion Nd' as [|? ? N1 N2]; subst. destruct I as [->|I]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (l_id a) (l_id l')) as [Q|_]; [destruct N1; rewrite Q; now apply in_map|auto]. }
  constructor; auto; try reflexivity.
  - (* the controller's transport could have brought it *)
    apply BA_news; [|now apply news_apart]. intros x I. split; [now apply news_only in I|]. apply news_from in I as (l' & I & N1 & -> & S). pose proof (Look _ I) as L'. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rw L') as (Nu & _ & _).
    destruct (rows_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rw L') as (rest & Er & Eo). pose proof (told_grows _ _ (l_id l') On' Nd') as Tg. rewrite <- (B4 _ Nu) in Tg. assert (Hn : heard (news (y_in y) m') (l_id l') = flat_map retell (fresh_news (y_in y) l')).
    { apply (app_inv_head (told (y_in y) (l_id l'))). rewrite <- told_grows by assumption. unfold told, fresh_news. rewrite L'. specialize (On' (l_id l')). destruct (lane_of (m_lanes (y_in y)) (l_id l')) as [l|]; [|reflexivity]. destruct On' as (l1 & L1 & _ & _ & _ & (more & Ev) & _). assert (l1 = l') as -> by congruence. rewrite Ev, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. now rewrite flat_map_app. }
    apply C_came with (z := rest); cbn [r3_sid r3_data r3_fin].
    + exact Op.
    + intros X. apply A4 in X as (l & L & Ro). exact (Fresh _ I S _ L (or_introl Ro)).
    + intros X. destruct (Settled _ X) as (l & L & Y). exact (Fresh _ I S _ L Y).
    + rewrite <- Er, <- Hn, app_assoc, <- Tg. unfold told. now rewrite L'.
    + exact S.
    + intros F. unfold now_out in F. apply andb_true_iff in F as [F _]. assert (Q : l_quit l' = false).
      { destruct (l_quit l') eqn:Q; [|reflexivity]. exfalso. pose proof (On' (l_id l')) as X. destruct (lane_of (m_lanes (y_in y)) (l_id l')) as [l|] eqn:L; [|rewrite L' in X; congruence]. destruct X as (l1 & L1 & _ & Q1 & _). apply (Fresh _ I S _ L). right. congruence. }
      split; [exact (Eo F Q)|]. apply (so_ended _ _ _ Hp), ended1, (Hf' _ _ L'). unfold read_out in F. now destruct (l_fin l').
  - (* its events *)
    constructor; cbn [set_in y_in y_ways y_enc y_room y_wait]; rewrite ?Y3; auto.
    + apply begun_snoc_iff; [exact A1|]. unfold begun. split; [intros [X|[]]; discriminate|intros X; apply news_only in X as (? & X); discriminate].
    + rewrite !in_app_iff, A2. split; (intros [X|X]; [now left|exfalso]); [destruct X as [X|[]]; discriminate|apply news_only in X as (? & X); discriminate].
    + intros x Sx. rewrite !in_app_iff, (A3 _ Sx). split; (intros [X|X]; [now left|exfalso]); [destruct X as [<-|[]]; exact Sx|apply news_only in X as (? & ->); exact Sx].
    + intros j. rewrite finned_app_iff, (finned_news _ _ _ Nd'), A4. split.
      * intros [(l & L & Ro)|(l' & L' & F)]; [|exists l'; split; [exact L'|]; unfold now_out in F; now apply andb_true_iff in F]. pose proof (On' j) as X. rewrite L in X. destruct X as (l1 & L1 & _). destruct (Quiet _ _ _ L (or_introl Ro) L1) as (-> & _). eauto.
      * intros (l' & L' & Ro). destruct (now_out (y_in y) l') eqn:F; [right; eauto|]. left. unfold now_out in F. rewrite Ro in F. cbn [andb] in F. destruct (lane_in _ _ _ L') as [_ Id]. rewrite Id in F. destruct (lane_of (m_lanes (y_in y)) j) as [l|]; [|discriminate]. exists l. split; [reflexivity|]. now destruct (read_out l).
    + intros x I. destruct (Ws _ I) as [X|(b & ->)]; [now apply A7|reflexivity].
    + intros X. apply A8. now rewrite <- Wc.
    + destruct A9. destruct Y5. split; congruence.
  - (* what comes from the peer *)
    constructor; cbn [set_in y_in y_ways].
    + rewrite Wi. exact Lk.
    + exact B2.
    + rewrite Wc. fold E1. rewrite heard_there by congruence. rewrite heard_app. replace (heard (news (y_in y) m') kc) with (@nil byte); [rewrite app_nil_r; exact B3|]. symmetry.
      enough (X : forall l', In l' (m_lanes m') -> heard (news1 (y_in y) l') kc = []) by (unfold news; clear - X; induction (m_lanes m') as [|a ls IH]; [reflexivity|]; cbn [flat_map]; rewrite heard_app, (X a (or_introl eq_refl)); apply IH; intros; apply X; now right).
      intros l' I. destruct (news1_shape (y_in y) l') as [(-> & _)|(-> & _)]; [reflexivity|]. destruct (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rw (Look _ I)) as (Nu & _). unfold heard. cbn [flat_map heard1 r3_sid]. rewrite (proj2 (Nat.eqb_neq _ _)); [reflexivity|]. exact (proj1 (apart (negb r) _ Nu)).
    + exact Told.
    + exact ended1.
  - rewrite app_nil_r. fold E1. rewrite heard_there by congruence. constructor; auto. cbn [set_in y_enc y_deaf y_ways]. rewrite Y3, Y4, Wd. exact C1.
Qed.
(** A message, or a part of one. *)
Lemma lane_named j l : lane_of (m_lanes (y_in y)) j = Some l -> req j.
Proof. destruct (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ Win) as (? & ? & ? & ? & ? & ? & ? & [Lk _ _ _ _ _]). intros L. exact (proj1 (lane_req _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lk L)). Qed.
Lemma poured_goes m1 : link (negb r) room wait theirs (y_enc yp) (y_deaf yp) (way_of (y_ways yp) (my_decoder (negb (negb r)))) m1 (way_of (y_ways y) ke) (sent (acts3 P)) (sent (acts3 p)) (heard (events3 R)) Gp -> m_log m1 = m_log (y_in y) -> onto (y_in y) m1 ->
  (exists l, lane_of (m_lanes m1) id = Some l /\ l_quit l = false) -> (forall j l, lane_of (m_lanes m1) j = Some l -> lane_of (m_lanes (y_in y)) j = Some l \/ l_fin l = false) -> (forall j l, lane_of (m_lanes (y_in y)) j = Some l -> lane_of (m_lanes m1) j = Some l) -> req id ->
  exists y1 es, refresh y (pour m1 id (r3_data d) (r3_fin d)) = Brings y1 [] es /\ brought e y1 [] es.
Proof.
  intros Lk Lg On' (l & L & Q) Old Keep Nu. destruct (apart (negb r) _ Nu) as (N1 & N2 & N3).
  pose proof (link_pours _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z (r3_fin d) _ Lk L Q Eq (fun F => proj1 (Fin F))) as (m2 & Sw & Lk2 & On2 & Lg2).
  apply refresh_right with (wi := way_of (y_ways y) ke); auto.
  - exists m2. split; [exact Sw|]. split; [|split; [exact (onto_trans _ _ _ On' On2)|now rewrite <- Lg]]. eapply link_ext; [exact Lk2| | |]; try reflexivity.
    + intros j _. split; [reflexivity|]. split; [reflexivity|]. unfold put_s. destruct (Nat.eqb_spec j id) as [->|Nj]; [apply heard_here|now apply heard_there].
    + unfold put_s. change (RefH3Link.ke (negb r)) with ke. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. apply heard_there. congruence.
  - intros j l1. cbn [pour m_lanes]. rewrite change_lookup by (intros a; unfold poured; now destruct (_ || _)). intros L1 F1. unfold E1. rewrite finned_app_iff. destruct (Nat.eqb_spec j id) as [->|_].
    + rewrite L in L1. injection L1 as <-. unfold poured in F1. rewrite Q, orb_false_r in F1. destruct (l_fin l) eqn:Fl.
      * left. destruct (Old _ _ L) as [X|X]; [exact (si_ended _ _ _ _ _ _ Hi _ _ X Fl)|congruence].
      * right. apply finned_came. split; [reflexivity|exact F1].
    + left. destruct (Old _ _ L1) as [X|X]; [exact (si_ended _ _ _ _ _ _ Hi _ _ X F1)|congruence].
  - intros j F. unfold E1 in F. rewrite finned_app_iff in F. cbn [pour m_lanes]. rewrite change_lookup by (intros a; unfold poured; now destruct (_ || _)).
    assert (X : exists l1, lane_of (m_lanes m1) j = Some l1 /\ (spent l1 = true \/ (j = id /\ r3_fin d = true))).
    { destruct F as [F|F]; [|apply finned_came in F as [<- F]; eauto]. destruct (si_came _ _ _ _ _ _ Hi _ F) as (l1 & L1 & S1). eauto. }
    destruct X as (l1 & L1 & S1). rewrite L1. destruct (Nat.eqb_spec j id) as [->|Nj]; cbn [option_map]; eexists; (split; [reflexivity|]); [|destruct S1 as [S1|[S1 _]]; [exact S1|contradiction]].
    unfold poured. destruct (l_fin l1 || l_quit l1) eqn:S2; [exact S2|]. destruct S1 as [S1|[_ S1]]; [unfold spent in S1; congruence|]. unfold spent. cbn [l_fin l_quit]. now rewrite S1.
Qed.
Lemma request_brought : req id -> exists y1 es, inlet y e = Brings y1 [] es /\ brought e y1 [] es.
Proof.
  intros Nu. destruct (req_here r _ Nu) as [H1 H2]. destruct (apart (negb r) _ Nu) as (N1 & N2 & N3).
  assert (E0 : inlet y e = came_request y d) by (cbn [inlet e]; rewrite Sv; fold id; now rewrite H1, H2). rewrite E0. unfold came_request. cbv zeta. fold id. pose proof (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ Win) as Lk. destruct (lane_of (m_lanes (y_in y)) id) as [l|] eqn:L.
  - destruct (l_quit l) eqn:Q; [|apply poured_goes; auto; [apply onto_refl|eauto]].
    exists y,[]. split; [reflexivity|]. pose proof Hi as [A1 A2 A3 A4 A5 A6 A7 A8 A9]. pose proof Win as [B1 B2 B3 B4 B5]. constructor; auto; try reflexivity.
    + apply BA_news; [intros ? []|constructor].
    + rewrite app_nil_r. constructor; auto; intros; rewrite ?finned_app_iff, ?snoc_in in *; unfold begun in *; rewrite ?snoc_in in *; try (rewrite <- ?A1, <- ?A2, <- ?(A3 _ H)); try (split; [intros [X|X]; [exact X|rewrite <- X in *; first [discriminate|contradiction]]|auto]).
      * destruct H as [H|H]; [auto|]. apply finned_came in H as [<- _]. fold id. exists l. split; [exact L|]. unfold spent. rewrite Q. apply orb_true_r.
      * left. now apply A6 with l0.
    + apply onto_refl.
    + apply log_same.
    + rewrite app_nil_r. constructor; auto; [|fold E1; rewrite heard_there by congruence; exact B3|exact ended1].
      eapply link_ext; [exact (link_unread _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lk L Q Eq)| | |]; try reflexivity.
      * intros j _. split; [reflexivity|]. split; [reflexivity|]. unfold put_s. destruct (Nat.eqb_spec j id) as [->|Nj]; [apply heard_here|now apply heard_there].
      * unfold put_s. change (RefH3Link.ke (negb r)) with ke. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. apply heard_there. congruence.
    + rewrite app_nil_r. fold E1. rewrite heard_there by congruence. exact Wout.
  - rewrite Sv. replace (if r then refresh y (pour (enroll (y_in y) id Request) id (r3_data d) (r3_fin d)) else Brings y [] [H3Came d]) with (if Bool.bool_dec r true then refresh y (pour (enroll (y_in y) id Request) id (r3_data d) (r3_fin d)) else Brings y [] [H3Came d]) by (destruct r; reflexivity). destruct (Bool.bool_dec r true) as [Er|Er]; [|apply not_true_is_false in Er].
    + assert (Lk' := link_enrolls _ _ _ _ _ _ _ _ _ _ _ _ _ id Request Lk Nu L (Scans Er id)). apply poured_goes; auto.
      * apply onto_enroll. now apply lane_out.
      * exists (new_lane id Request). split; [|reflexivity]. cbn [enroll m_lanes]. rewrite lane_app, L. unfold lane_of. cbn. now rewrite Nat.eqb_refl.
      * intros j l. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes (y_in y)) j); [auto|]. unfold lane_of. cbn. destruct (_ =? _); [|discriminate]. intros [= <-]. now right.
      * intros j l L1. cbn [enroll m_lanes]. now rewrite lane_app, L1.
    + exfalso. apply (Known Er _ Nu); [|exact L]. destruct Some_ as [D|F]; [left|right; exact (proj2 (Fin F))]. rewrite <- Eq. intros X. apply app_eq_nil in X as [_ X]. now apply app_eq_nil in X as [X _].
Qed.
(** *** The unidirectional streams *)
Lemma not_request j : ~ req j -> ~ finned (events3 q) j /\ ~ reset_in (events3 q) j.
Proof.
  intros N. split; intros X; apply N.
  - apply (si_fin _ _ _ _ _ _ Hi) in X as (l & L & _). now apply lane_named with l.
  - destruct (Settled _ X) as (l & L & _). now apply lane_named with l.
Qed.
Lemma uni_open : id = kc \/ id = kd \/ id = ke -> r3_fin d = false /\ r3_data d <> [] /\ ~ req id /\ peer_uni r id = true.
Proof.
  intros U. assert (Nr' : ~ req id) by (intros Nu; destruct (apart (negb r) _ Nu) as (A & B & C); tauto). assert (F : r3_fin d = false) by (apply not_true_is_false; intros F; exact (Nr' (fin_req F))). split; [exact F|]. split; [destruct Some_ as [X|X]; [exact X|congruence]|]. split; [exact Nr'|now apply uni_here].
Qed.
Lemma opener k x y1 t : k < 64 -> x <> [] -> x ++ y1 = vint k ++ t -> exists x', x = vint k ++ x' /\ x' ++ y1 = t.
Proof. intros K N E'. unfold vint in *. rewrite (proj2 (Nat.ltb_lt _ _) K) in *. destruct x as [|b x']; [congruence|]. injection E' as -> E'. exists x'. auto. Qed.
Lemma opened_type k x : k < 64 -> read_type (fun _ => false) Open (vint k ++ x) = Typed (classify (fun _ => false) k) x.
Proof. intros K. unfold read_type. now rewrite vint_read by (unfold vlimit; lia). Qed.
Lemma no_way j : way_of (y_ways y) j = Untyped [] -> forall w, ~ In (j,w) (y_ways y).
Proof.
  intros W w I. pose proof (si_ways _ _ _ _ _ _ Hi) as F. unfold way_of in W. destruct (find _ (y_ways y)) as [[i v]|] eqn:X.
  - apply find_some in X as [X _]. cbn [snd] in W. subst v. exact (F _ X).
  - pose proof (find_none _ _ X _ I) as Y. cbn [fst] in Y. rewrite Nat.eqb_refl in Y. discriminate.
Qed.
Lemma uni_in y1 es : y_in y1 = y_in y -> r3_fin d = false -> es = [] \/ (exists d', es = [H3Came d'] /\ r3_fin d' = false) ->
  (forall x, In x (y_ways y1) -> In x (y_ways y) \/ match snd x with Greeting _ | Straight => fst x = kc | Instructions _ => fst x = ke | Feedback _ => fst x = kd | Untyped _ => False end) ->
  (way_of (y_ways y1) kc <> Straight -> y_enc y1 = None) -> y_room y1 = y_room y /\ y_wait y1 = y_wait y -> side_in r room wait (events3 R ++ [e]) (events3 q ++ es) y1.
Proof.
  intros Yi F Es Ws En [Y1 Y2]. pose proof Hi as [A1 A2 A3 A4 A5 A6 A7 A8 A9].
  assert (Es' : forall x, In x es -> exists d', x = H3Came d') by (intros x I; destruct Es as [->|(d' & -> & _)]; [destruct I|destruct I as [<-|[]]; eauto]).
  assert (Fe : forall j, ~ finned es j) by (intros j (x & I & _ & X); destruct Es as [->|(d' & -> & G)]; [destruct I|destruct I as [[= <-]|[]]; congruence]).
  assert (Fd : forall j, finned (events3 R ++ [e]) j <-> finned (events3 R) j) by (intros j; rewrite finned_app_iff; split; [intros [X|X]; [exact X|apply finned_came in X as [_ X]; congruence]|auto]).
  constructor; rewrite ?Yi, ?Y1, ?Y2; auto.
  - apply begun_snoc_iff; [exact A1|]. split; [intros [X|[]]; discriminate|intros X; apply Es' in X as (? & X); discriminate].
  - rewrite !in_app_iff, A2. split; (intros [X|X]; [now left|exfalso]); [destruct X as [X|[]]; discriminate|apply Es' in X as (? & X); discriminate].
  - intros x Sx. rewrite !in_app_iff, (A3 _ Sx). split; (intros [X|X]; [now left|exfalso]); [destruct X as [<-|[]]; exact Sx|apply Es' in X as (? & ->); exact Sx].
  - intros j. rewrite <- A4, finned_app_iff. pose proof (Fe j). tauto.
  - intros j X. apply Fd in X. auto.
  - intros j l L X. apply Fd. now apply A6 with l.
  - intros x I. destruct (Ws _ I) as [X|X]; [now apply A7|exact X].
Qed.
Lemma uni_told y1 es : y_in y1 = y_in y -> es = [] \/ (exists d', es = [H3Came d'] /\ r3_sid d' = kc) -> forall j, req j -> heard (events3 q ++ es) j = told (y_in y1) j.
Proof.
  intros Yi Es j Nu. rewrite Yi, heard_app, (wo_told _ _ _ _ _ _ _ _ _ _ _ _ _ Win _ Nu). destruct Es as [->|(d' & -> & I)]; [apply app_nil_r|]. unfold heard. cbn [flat_map heard1]. rewrite I, (proj2 (Nat.eqb_neq _ _)); [apply app_nil_r|]. intros X. exact (proj1 (apart (negb r) _ Nu) (eq_sym X)).
Qed.
Lemma link_over y1 w : r3_fin d = false -> y_in y1 = y_in y -> way_of (y_ways y1) ke = way_of (y_ways y) ke -> id <> ke -> ~ req id ->
  w = way_of (y_ways y1) ke -> link (negb r) room wait theirs (y_enc yp) (y_deaf yp) (way_of (y_ways yp) (my_decoder (negb (negb r)))) (y_in y1) w (sent (acts3 P)) (sent (acts3 p)) (heard E1) Gp.
Proof.
  intros F Yi W N Nq ->. rewrite Yi, W. eapply link_ext; [exact (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ Win)| | |]; try reflexivity.
  - intros j Nu. split; [reflexivity|]. split; [reflexivity|]. apply heard_there. intros ->. exact (Nq Nu).
  - apply heard_there. exact (fun X => N (eq_sym X)).
Qed.
(** The decoder stream of the peer. *)
Lemma feedback_brought : id = kd -> exists y1, inlet y e = Brings y1 [] [] /\ brought e y1 [] [] /\ y_in y1 = y_in y.
Proof.
  intros U. destruct (uni_open ltac:(auto)) as (F & D & Nq & Pu). destruct (uni_apart (negb r)) as (U1 & U2 & U3).
  assert (Sd : heard E1 kd ++ z = vint 3 ++ flat_map write_feedback (reports (m_log (y_in yp)))).
  { rewrite <- U, heard_here, <- app_assoc, Eq, U. destruct Said as [X|X]; [|exact X]. rewrite U in Eq. rewrite X in Eq. apply app_eq_nil in Eq as [_ Eq]. now apply app_eq_nil in Eq as [Eq _]. }
  pose proof (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ Wout) as Lk. pose proof heard_here as Hh. rewrite U in Hh.
  assert (Ne : heard E1 kd <> []) by (rewrite Hh; intros X; now apply app_eq_nil in X as [_ X]).
  assert (Go : forall b x, way_of (y_ways y) kd = Feedback b \/ (way_of (y_ways y) kd = Untyped [] /\ b = []) -> (way_of (y_ways y) kd = Untyped [] -> heard E1 kd = vint 3 ++ x) -> (way_of (y_ways y) kd <> Untyped [] -> heard E1 kd = heard (events3 R) kd ++ x) ->
    exists y1, feedback_came y kd (b ++ x) = Brings y1 [] [] /\ brought e y1 [] [] /\ y_in y1 = y_in y).
  { intros b x W W1 W2. destruct (link_hears _ _ _ _ _ _ _ _ _ _ _ _ _ b x z _ Lk Ne Sd W W1 W2) as (ep & deaf' & rest & H1 & H2). unfold feedback_came. rewrite H1. eexists. split; [reflexivity|]. split; [|reflexivity]. pose proof Wout as [C1 C2 C3 C4 C5]. pose proof Win as [B1 B2 B3 B4 B5].
    assert (Wn : forall j, j <> kd -> way_of ((kd,Feedback rest) :: y_ways y) j = way_of (y_ways y) j) by (intros j Nj; rewrite way_new; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
    constructor; try reflexivity.
    - apply BA_news; [intros ? []|constructor].
    - apply uni_in; try reflexivity; auto; cbn [set_ways set_deaf set_enc y_ways y_enc].
      + intros a [<-|I]; [right; reflexivity|now left].
      + rewrite Wn by exact U1. intros X. now rewrite (si_enc _ _ _ _ _ _ Hi X).
    - apply onto_refl.
    - apply log_same.
    - rewrite app_nil_r. constructor; auto.
      + apply link_over; auto; first [rewrite U; exact U3|cbn [set_ways set_deaf set_enc y_ways]; apply Wn; congruence].
      + cbn [set_ways set_deaf set_enc y_ways]. rewrite Wn by exact U1. fold E1. rewrite heard_there by (rewrite U; exact U1). exact B3.
      + exact ended1.
    - rewrite app_nil_r. fold E1. constructor; auto. cbn [set_ways set_deaf set_enc y_ways y_enc y_deaf]. rewrite way_new, Nat.eqb_refl. exact H2.
    - now left. }
  cbn [inlet e]. rewrite Sv. fold id. rewrite Pu. unfold came_uni. cbv zeta. fold id. rewrite F, U.
  destruct Lk as (? & ? & ? & ? & ? & ? & ? & [_ _ _ _ _ Fe]). destruct Fe as [(W & G0 & _)|(b & rest & W & G0 & _)]; rewrite W.
  - rewrite Hh, G0 in Sd. cbn [app] in Sd. destruct (opener 3 _ _ _ ltac:(lia) D Sd) as (x' & Ex & _). cbn [app]. rewrite Ex, opened_type by lia. cbn [classify].
    destruct (existsb is_feedback (y_ways y)) eqn:X; [exfalso; apply existsb_exists in X as ([i v] & I & X); destruct v; try discriminate; pose proof (si_ways _ _ _ _ _ _ Hi _ I) as Y; cbn [snd fst] in Y; subst i; exact (no_way _ W _ I)|].
    cbn [came_typed]. apply (Go [] x'); [now right|intros _; rewrite Hh, G0; exact Ex|congruence].
  - cbn [came_typed]. apply Go; [now left|congruence|intros _; exact Hh].
Qed.
(** Its encoder stream: streams that waited may go on. *)
Lemma instructions_brought : id = ke -> exists y1 es, inlet y e = Brings y1 [] es /\ brought e y1 [] es.
Proof.
  intros U. destruct (uni_open ltac:(auto)) as (F & D & Nq & Pu). destruct (uni_apart (negb r)) as (U1 & U2 & U3).
  pose proof (wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ Win) as Lk. pose proof heard_here as Hh. rewrite U in Hh.
  assert (Sd : sent (acts3 P) ke = heard E1 ke ++ z) by (rewrite Hh, <- app_assoc, <- U; symmetry; exact Eq).
  assert (Ne : heard E1 ke <> []) by (rewrite Hh; intros X; now apply app_eq_nil in X as [_ X]).
  assert (Go : forall b x, (way_of (y_ways y) ke = Instructions b \/ (way_of (y_ways y) ke = Untyped [] /\ b = [])) -> (heard E1 ke = heard (events3 R) ke ++ x \/ (heard (events3 R) ke = [] /\ heard E1 ke = vint 2 ++ x)) -> (way_of (y_ways y) ke = Untyped [] -> heard E1 ke = vint 2 ++ x) ->
    exists y1 es, instructions_came y ke (b ++ x) = Brings y1 [] es /\ brought e y1 [] es).
  { intros b x W W1 W2. destruct (link_instructs _ _ _ _ _ _ _ _ _ _ _ _ _ b x z (heard E1) Lk) as (m1 & rest & I & Re); auto; [intros j Nu; apply heard_there; intros ->; exact (Nq Nu)|]. unfold instructions_came. change (RefH3Link.ke (negb r)) with ke in I. rewrite I.
    assert (Wn : forall j, j <> ke -> way_of ((ke,Instructions rest) :: y_ways y) j = way_of (y_ways y) j) by (intros j Nj; rewrite way_new; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
    pose proof (instruct_lanes _ _ _ _ _ _ I) as Ls. apply refresh_right with (wi := Instructions rest); try reflexivity; try (split; reflexivity); cbn [set_ways y_ways].
    - rewrite way_new. now rewrite Nat.eqb_refl.
    - now apply Wn.
    - now apply Wn.
    - rewrite U. congruence.
    - rewrite U. congruence.
    - intros a [<-|J]; [right; eauto|now left].
    - exact Re.
    - rewrite Ls. intros j l L X. unfold E1. rewrite finned_app_iff. left. exact (si_ended _ _ _ _ _ _ Hi _ _ L X).
    - rewrite Ls. intros j X. unfold E1 in X. rewrite finned_app_iff in X. destruct X as [X|X]; [exact (si_came _ _ _ _ _ _ Hi _ X)|]. apply finned_came in X as [_ X]. congruence. }
  cbn [inlet e]. rewrite Sv. fold id. rewrite Pu. unfold came_uni. cbv zeta. fold id. rewrite F, U.
  destruct Lk as (? & x0 & ? & ? & ? & ? & ? & [_ _ _ _ In_ _]). change (RefH3Link.ke (negb r)) with ke in In_. destruct In_ as [(W & G0 & X)|(b & rest & W & _)]; rewrite W.
  - assert (S2 : sent (acts3 P) ke = vint 2 ++ x0) by (destruct X as [(X & _)|X]; [rewrite Sd in X; apply app_eq_nil in X as [X _]; contradiction|exact X]). rewrite S2, Hh, G0 in Sd. cbn [app] in Sd. symmetry in Sd. destruct (opener 2 _ _ _ ltac:(lia) D Sd) as (x' & Ex & _). cbn [app]. rewrite Ex, opened_type by lia. cbn [classify].
    destruct (existsb is_instructions (y_ways y)) eqn:Y; [exfalso; apply existsb_exists in Y as ([i v] & I & Y); destruct v; try discriminate; pose proof (si_ways _ _ _ _ _ _ Hi _ I) as Z; cbn [snd fst] in Z; subst i; exact (no_way _ W _ I)|].
    cbn [came_typed]. apply (Go [] x'); [now right|right; split; [exact G0|rewrite Hh, G0; exact Ex]|intros _; rewrite Hh, G0; exact Ex].
  - cbn [came_typed]. apply Go; [now left|now left|congruence].
Qed.
(** Its control stream: with the SETTINGS there is an encoder. *)
Lemma greeting_brought : id = kc -> exists y1 pre es, inlet y e = Brings y1 pre es /\ brought e y1 pre es.
Proof.
  intros U. destruct (uni_open ltac:(auto)) as (F & D & Nq & Pu). destruct (uni_apart (negb r)) as (U1 & U2 & U3). destruct (not_request _ Nq) as [Nf' Nr'].
  pose proof heard_here as Hh. pose proof Wout as [C1 C2 C3 C4 C5]. pose proof Win as [B1 B2 B3 B4 B5]. rewrite U in Hh, Nf', Nr'. rewrite <- heard_there in C1 by (rewrite U; congruence). fold E1 in C1.
  assert (X : exists t, sent (acts3 P) kc = vint 0 ++ settings_of room' wait' ++ t /\ sent (acts3 p) kc = my_hello ++ t).
  { destruct B2 as [(X & _)|X]; [|exact X]. rewrite <- U, <- Eq in X. apply app_eq_nil in X as [_ X]. now apply app_eq_nil in X as [X _]. }
  destruct X as (t & St & st). assert (Eq' : heard E1 kc ++ z = vint 0 ++ settings_of room' wait' ++ t) by (rewrite <- St, Hh, <- app_assoc, <- U; exact Eq).
  assert (Ca : forall x, x <> [] -> heard (events3 q) kc ++ x ++ z = sent (acts3 p) kc -> batch cuts p q [H3Came (mkDelivery kc x false)]).
  { intros x Nx Ex. apply BA_one. right. apply C_came with (z := z); cbn [r3_sid r3_data r3_fin]; auto; discriminate. }
  (* before the end of the first frame *)
  assert (Go : forall b x, way_of (y_ways y) kc <> Straight -> heard (events3 q) kc = [] -> heard E1 kc = vint 0 ++ (b ++ x) -> x <> [] \/ b = [] -> exists y1 pre es, greeting_came y kc (b ++ x) false = Brings y1 pre es /\ brought e y1 pre es).
  { intros b x W H0 H1 _. rewrite H1, <- app_assoc in Eq'. apply app_inv_head in Eq'. set (B := b ++ x) in *. pose proof (settings_read room' wait' t (proj1 (proj2 Rooms)) (proj2 (proj2 Rooms))) as Rs. rewrite <- Eq' in Rs.
    pose proof (read_part false B z _ _ Rs ltac:(discriminate)) as Rp. cbn iota in Rp. unfold greeting_came. pose proof (si_enc _ _ _ _ _ _ Hi W) as Ne.
    assert (Wait : (forall f y1, read_one Open B <> Next f y1) -> exists y1 pre es, Brings (set_ways y ((kc,Greeting B) :: y_ways y)) [] [] = Brings y1 pre es /\ brought e y1 pre es).
    { intros Nn. do 3 eexists. split; [reflexivity|]. assert (Wn : forall j, j <> kc -> way_of ((kc,Greeting B) :: y_ways y) j = way_of (y_ways y) j) by (intros j Nj; rewrite way_new; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence). constructor; try reflexivity.
      - apply BA_news; [intros ? []|constructor].
      - apply uni_in; try reflexivity; auto. intros a [<-|I]; [right; reflexivity|now left].
      - apply onto_refl.
      - apply log_same.
      - rewrite app_nil_r. constructor; auto; [| |exact ended1].
        + apply link_over; auto; first [rewrite U; exact U2|cbn [set_ways y_ways]; apply Wn; congruence].
        + cbn [set_ways y_ways]. rewrite way_new, Nat.eqb_refl. cbn [greeting_read]. auto.
      - rewrite app_nil_r. constructor; auto. cbn [set_ways y_ways y_enc y_deaf]. rewrite Wn by congruence. exact C1.
      - now left. }
    destruct (read_one Open B) as [| | | |f y1] eqn:Rb; try (apply Wait; intros; congruence); [destruct Rp|]. destruct Rp as [-> Rp]. destruct (settings_enter (me (y_base y)) room' wait') as (st0 & ->). destruct (settings_in room' wait') as [-> ->].
    destruct (adopt room' wait') as [en a] eqn:Ad. do 3 eexists. split; [reflexivity|].
    assert (Wn : forall j, j <> kc -> way_of ((kc,Straight) :: (kc,Greeting []) :: y_ways y) j = way_of (y_ways y) j) by (intros j Nj; rewrite !way_new; now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence).
    assert (Pre : forall j, sent (match a with [] => [] | _ => [H3Send (my_encoder (c_server (y_base y))) a false] end) j = if j =? my_encoder r then a else []) by (intros j; rewrite Sv; destruct a; [now destruct (_ =? _)|]; unfold sent; cbn [flat_map sent1]; rewrite app_nil_r, Nat.eqb_sym; reflexivity).
    constructor; try reflexivity.
    - apply Ca; [unfold my_hello, vint; discriminate|]. rewrite H0, st. cbn [app]. now rewrite <- app_assoc, Rp.
    - apply uni_in; try reflexivity; auto; [right; eexists; split; reflexivity| |]; cbn [set_enc set_ways y_ways].
      + intros c [<-|[<-|I]]; [right; reflexivity|right; reflexivity|now left].
      + rewrite way_new, Nat.eqb_refl. congruence.
    - apply onto_refl.
    - apply log_same.
    - constructor; auto; [| | |exact ended1].
      + apply link_over; auto; first [rewrite U; exact U2|cbn [set_enc set_ways y_ways]; apply Wn; congruence].
      + cbn [set_enc set_ways y_ways]. rewrite way_new, Nat.eqb_refl. cbn [greeting_read]. exists y1. split; [|rewrite heard_app, H0; unfold heard; cbn [flat_map heard1 r3_sid r3_data app]; now rewrite Nat.eqb_refl, app_nil_r].
        fold E1. rewrite H1. f_equal. apply (app_inv_tail z). now rewrite Eq', <- app_assoc, Rp.
      + apply uni_told; [reflexivity|right; eexists; split; reflexivity].
    - constructor; auto.
      + cbn [set_enc set_ways y_ways y_enc y_deaf]. rewrite Wn by congruence. rewrite Ne in C1. eapply link_ext; [exact (link_adopts _ _ _ _ _ _ _ _ _ _ _ _ _ _ C1 On Ad)| | |]; try reflexivity.
        * intros j Nu. split; [|split; reflexivity]. rewrite sent_app, Pre, (proj2 (Nat.eqb_neq _ _) (proj2 (proj2 (apart r _ Nu)))), app_nil_r. symmetry. apply put_s_other. exact (proj2 (proj2 (apart r _ Nu))).
        * rewrite sent_app, Pre, put_s_same. now rewrite Nat.eqb_refl.
      + rewrite sent_app, Pre, (proj2 (Nat.eqb_neq _ _)), app_nil_r by apply uni_apart. exact C2.
      + intros j X. destruct (C5 _ X) as (b0 & X'). exists b0. apply in_or_app. now left.
    - rewrite Sv. destruct a; [now left|right; eauto]. }
  cbn [inlet e]. rewrite Sv. fold id. rewrite Pu. unfold came_uni. cbv zeta. fold id. rewrite F, U.
  unfold greeting_read in B3. destruct (way_of (y_ways y) kc) as [b|b| |b|b] eqn:W; try contradiction.
  - destruct b; [|contradiction]. destruct B3 as [B3 B3']. rewrite Hh, B3 in Eq'. cbn [app] in Eq'. destruct (opener 0 _ _ _ ltac:(lia) D Eq') as (x' & Ex & _). cbn [app]. rewrite Ex, opened_type by lia. cbn [classify].
    destruct (existsb is_control (y_ways y)) eqn:Y; [exfalso; apply existsb_exists in Y as ([i v] & I & Y); destruct v; try discriminate; pose proof (si_ways _ _ _ _ _ _ Hi _ I) as Z; cbn [snd fst] in Z; subst i; exact (no_way _ W _ I)|].
    cbn [came_typed]. apply (Go [] x'); [congruence|exact B3'|rewrite Hh, B3; exact Ex|now right].
  - destruct B3 as (B3 & B3' & _). cbn [came_typed]. apply Go; [congruence|exact B3'|rewrite Hh, B3, <- app_assoc; reflexivity|left; exact D].
  - destruct B3 as (t' & B3 & B3'). exists y,[],[e]. split; [reflexivity|].
    assert (Ex : heard (events3 q) kc ++ r3_data d ++ z = sent (acts3 p) kc) by (rewrite B3', st, <- app_assoc; f_equal; rewrite Hh, B3, <- !app_assoc in Eq'; now apply app_inv_head, app_inv_head in Eq').
    assert (De : e = H3Came (mkDelivery kc (r3_data d) false)) by (unfold e; rewrite <- U, <- F; now destruct d). constructor; try reflexivity.
    + rewrite De. now apply Ca.
    + apply uni_in; try reflexivity; auto; [right; exists d; auto|apply (si_enc _ _ _ _ _ _ Hi)].
    + apply onto_refl.
    + apply log_same.
    + constructor; auto; [| | |exact ended1].
      * apply link_over; auto. rewrite U. exact U2.
      * rewrite W. exists (t' ++ r3_data d). fold E1. rewrite Hh, B3, heard_snoc, B3'. unfold e. cbn [heard1]. fold id. rewrite U, Nat.eqb_refl, <- !app_assoc. auto.
      * apply uni_told; [reflexivity|right; exists d; auto].
    + rewrite app_nil_r. now constructor.
    + now left.
Qed.
End Came.
(** Whatever comes.  What comes on the decoder stream is not reading. *)
Definition aside e (y1 : dyn3) (es : list event3) := forall d, e = H3Came d -> r3_sid d = kd -> es = [] /\ y_in y1 = y_in y.
Theorem inlet_right e : e <> H3Ends -> idle3 e \/ carries cuts P R e -> exists y1 pre es, inlet y e = Brings y1 pre es /\ brought e y1 pre es /\ aside e y1 es.
Proof.
  intros Ne [I|B].
  { destruct (idle_brought _ I). do 3 eexists. split; [eassumption|]. split; [eassumption|]. intros d ->. destruct I as [I|(j & I)]; discriminate. }
  pose proof B as B0. destruct B as [Id|d z Oo Nf Nr E S F|id code _ _ _ _|id code _ _ _|_ _].
  - exfalso. destruct Op as [Bg _]. apply (si_open _ _ _ _ _ _ Hi) in Bg. exact (idle_begun _ Id Bg).
  - destruct (uni_apart (negb r)) as (U1 & U2 & U3). destruct (which d z E S F) as [U|[U|[U|U]]].
    + edestruct request_brought as (y1 & es & X1 & X2); eauto. do 3 eexists. split; [exact X1|]. split; [exact X2|]. intros d' [= <-] X. exfalso. destruct (apart (negb r) _ U) as (_ & N & _). exact (N X).
    + edestruct greeting_brought as (y1 & pre & es & X1 & X2); eauto. do 3 eexists. split; [exact X1|]. split; [exact X2|]. intros d' [= <-] X. exfalso. congruence.
    + edestruct feedback_brought as (y1 & X1 & X2 & X3); eauto. do 3 eexists. split; [exact X1|]. split; [exact X2|]. intros d' _ _. auto.
    + edestruct instructions_brought as (y1 & es & X1 & X2); eauto. do 3 eexists. split; [exact X1|]. split; [exact X2|]. intros d' [= <-] X. exfalso. congruence.
  - destruct (reset_brought _ _ B0). do 3 eexists. split; [eassumption|]. split; [eassumption|]. intros d X. discriminate.
  - destruct (stopped_brought _ _ B0). do 3 eexists. split; [eassumption|]. split; [eassumption|]. intros d X. discriminate.
  - congruence.
Qed.
End Inlet.
