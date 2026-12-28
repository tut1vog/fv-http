(** A program with the dynamic table, by itself, whatever the peer does.

    [Input3] says how the octets of the peer have been read: the request
    streams and the encoder stream make a history of HF, with the table and
    the number of waiting streams that this side has announced, and what
    the controller inside has been told is that reading and nothing else.
    [RefH3Writes.wrote] says what has been written: the messages of the
    controller, with field sections that are read back as they were meant
    by a peer whose table stands to this encoder as [sections_read] asks:
    that is a premise there, and does not follow for any two endpoints that
    each keep to RFC 9204. [Dynamic3] puts the two around a run
    of the controller, for which all that is known of the controller holds;
    and when the connection has been given up, it has the ground, on the
    octets of the peer. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackBridge HFQpackDecode HFQpackTransit RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Support RefH3Conform RefH3Acts RefH3Pair RefH3Whole RefH3Sends RefH3Press RefH3Joint RefH3Dynamic
  RefH3Follow RefH3Link RefH3Inlet RefH3Heeds RefH3Lone RefH3Relay RefH3Encodes RefH3Writes RefH3Clean RefH3Blame RefH3Tried.
From FvHttp Require RefAim RefH3Verdict.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).

(** ** The way in *)
Record Input3 who room wait (es ies : list event3) d xs ls : Prop := {
  in_history : exists seen, (forall i, In (i,HFH3Control.Encoder) seen -> identifiers (opposite who) Uni i /\ kind_told es i HFH3Control.Encoder) /\ held who seen (init_decoder room wait) d xs ls;
  in_table : table_told es who room (resident_table d);
  (** A request stream: how far it has been read, and what the controller
      has heard of it. *)
  in_requests : forall id, req id -> match lane_of ls id with
    | None => heard es id = [] /\ heard ies id = [] /\ ~ finned ies id
    | Some l => (exists z, heard es id = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = [])) /\ (l_fin l = true -> finned es id) /\
        heard ies id = flat_map retell (l_events l) /\ (finned ies id <-> read_out l = true) end;
  (** The control stream goes on to the controller, with this layer's
      reading of the SETTINGS; the QPACK streams, and one whose type is not
      yet known, do not. *)
  in_streams : forall id, identifiers (opposite who) Uni id ->
    (greets who (heard es id) (heard ies id) /\ (finned es id <-> finned ies id)) \/ (heard ies id = [] /\ ~ finned ies id /\ ~ finned es id);
  in_foreign : forall id, ~ identifiers (opposite who) Uni id -> ~ req id -> heard ies id = heard es id /\ (finned es id <-> finned ies id);
  in_others : others ies = others es }.
Theorem input_right es ies y : reads es y -> relayed es ies y -> filed es y -> Input3 (me (y_base y)) (y_room y) (y_wait y) es ies (m_dec (y_in y)) (m_log (y_in y)) (m_lanes (y_in y)).
Proof.
  intros [H Fr _] [R1 R2 R3 R4 R5] F. constructor.
  - exists (coders y). split; [|exact (hd_mind _ _ H)]. intros i I. apply coders_in in I as (b & I). split; [exact (hd_ways _ _ H _ _ I)|exact (fl_named _ _ F _ _ I)].
  - exact (heeds_table _ _ H).
  - intros id Nu. destruct (R1 id Nu) as [T D]. unfold told in T. destruct (lane_of (m_lanes (y_in y)) id) as [l|] eqn:L.
    + split; [exact (hd_lanes _ _ H _ _ L)|]. split; [exact (R5 _ _ L)|]. split; [exact T|]. rewrite D. unfold done_in. rewrite L. split; [intros (l' & [= <-] & X); exact X|eauto].
    + split; [apply (Fr id Nu); unfold ids; now apply lane_out|]. split; [exact T|]. rewrite D. unfold done_in. rewrite L. now intros (l' & [=] & _).
  - intros id U. specialize (R2 id U). destruct (way_of _ _); auto.
  - exact R3.
  - exact R4.
Qed.

(** ** The way out *)
Lemma settings_small ty b ps rest : read_one ty b = Next (FSettings ps) rest -> forall i, in_range (setting_in ps i).
Proof.
  intros R i. assert (T : exists pl, settings_payload pl = Some ps).
  { unfold read_one in R. destruct (envelope b) as [[t z]|]; [|destruct ty, b; discriminate]. destruct (decode t) as [f|] eqn:D; [|discriminate]. injection R as -> _. destruct t as [n pl]. exists pl. unfold decode in D. cbn [tag HFH3ControlWire.payload] in D.
    do 14 (destruct n as [|n]; [first [discriminate|destruct (settings_payload pl); cbn [option_map] in D; [now injection D as ->|discriminate]|unfold singleton in D; destruct (take_integer pl) as [[? [|? ?]]|]; discriminate]|]). discriminate. }
  destruct T as (pl & T). apply exact_pairs in T. assert (Z0 : in_range 0) by (unfold in_range; cbn; lia).
  assert (F : Forall (fun p => in_range (snd p)) ps) by (clear R; induction T as [|pl j mid v tail pairs _ B _ IH]; [constructor|constructor; [exact (integer_range _ _ _ B)|exact IH]]).
  clear R T. unfold setting_in, values. induction F as [|p ps P F IH]; [exact Z0|]. cbn [filter]. destruct (_ =? _); [exact P|]. apply IH.
Qed.
(** The peer has applied instructions of the encoder stream up to the
    table [u], and [x] of it is still to come; it has not acknowledged the
    section, nor told of more insertions than it has made. Then the section
    in the frame says [fs], or waits for insertions that are in [x]. *)
Theorem sections_read server es e l cap id fs z : ledger server es (Some e) l cap -> fits fs = true -> head_as cap l id fs z ->
  (forall u, parse_section lim u id z = Some (plain_section id fs) /\ decode_section u false (plain_section id fs) = Decoded fs) \/
  exists s, z = block_in cap s /\ stream s = id /\ forall u x, replay lim u x (dynamic e) -> (ric s = 0 \/ (In s (HFQpackState.outstanding e) /\ expand (dynamic e) (HFQpackSection.base s) (HFQpackSection.lines s) = Some fs /\ HFQpackState.known e <= inserted u)) ->
    parse_section lim u id z = Some s /\ decode_section u false s = if inserted u <? ric s then Wait else Decoded fs.
Proof.
  intros (bound & (i & ps & b & rest & st & _ & _ & Rd & _ & Ec & _) & C) Ft [->|(s & Sa & W & ->)].
  - left. intros u. split; [now apply RefH3Support.section_back|apply plain_decoded].
  - right. exists s. split; [reflexivity|]. pose proof (ws_stream _ _ _ W) as Es. split; [exact Es|]. intros u x Rp Q. rewrite <- Es. apply (coded_reads _ _ _ _ _ _ _ x C); auto.
    pose proof (settings_small _ _ _ _ Rd 1) as P. unfold in_range in P. unfold small. rewrite Ec. lia.
Qed.

(** ** Together *)
(** [T] is what the program has done, [t] what the controller inside has
    done meanwhile. *)
Record Dynamic3 c0 room wait (T : trace3) (y : dyn3) (t : trace3) c : Prop := {
  dy_inner : runs3 c0 t c /\ (y_base y = c \/ (live c /\ exists w, y_base y = with_life c (Failed3 w)));
  (** While it goes on, the reading is as [Input3] says. This holds at
      each earlier moment of a run too, for that is a run. *)
  dy_reads : live (y_base y) -> Input3 (me c0) room wait (events3 T) (events3 t) (m_dec (y_in y)) (m_log (y_in y)) (m_lanes (y_in y));
  (** What it writes, up to its end; [tail] is the giving up. *)
  dy_writes : (acts3 T = acts3 t /\ Forall sendless (acts3 T)) \/ exists A tail l, acts3 T = A ++ tail /\ wrote (c_server c0) room wait (events3 T) (y_enc y) (m_log (y_in y)) A (acts3 t) l /\
    (tail = [] \/ exists w, c_life (y_base y) = Failed3 w /\ tail = lost (y_base y) ++ [H3Close (code3 w)]);
  dy_after : (forall w, c_life (y_base y) = Failed3 w -> forall e, dyn3_did y e = (y,[])) /\ (c_life (y_base y) = Finished3 -> forall e, dyn3_did y e = (y,[])) }.
(** The connection is given up at one event, for a reason on the octets of
    the peer; or the transport has brought octets after the end of a
    stream, which QUIC excludes. Nothing is done afterwards. *)
Definition Given_up c0 room wait (T : trace3) y w := exists T1 y' e T2, T = T1 ++ (e,snd (dyn3_did y' e)) :: T2 /\ lone (dyn3_open c0 room wait) T1 y' /\ live (y_base y') /\ y = fst (dyn3_did y' e) /\ Forall (fun p => snd p = []) T2 /\
  (past_end (events3 T1 ++ [e]) \/ told_off room wait (events3 T1) (acts3 T1) (y_base y') e w).
Theorem dynamic3_holds c0 room wait T y : opened3 c0 -> lone (dyn3_open c0 room wait) T y -> exists t c, nested (dyn3_open c0 room wait) T y t /\ Dynamic3 c0 room wait T y t c.
Proof.
  intros Op Lo. destruct (lone_nested _ _ _ Lo) as (t & N). destruct (nested_runs _ _ _ _ _ _ N) as (c & R & B). exists t,c. split; [exact N|]. constructor.
  - auto.
  - intros L. destruct (lone_reads c0 Op _ _ _ _ Lo) as (Rm & Wt & Rd & _). pose proof (nested_filed _ _ _ Op _ _ _ N L) as [F _]. pose proof (input_right _ _ _ (Rd L) (nested_relayed _ _ _ Op _ _ _ N L) F) as I.
    rewrite Rm, Wt in I. pose proof (nested_live _ _ _ _ _ _ N L) as R1. unfold me in *. now rewrite (runs_server _ _ _ Op R1) in I.
  - destruct (nested_wrote _ _ _ Op _ _ _ N) as [L A1 A2 _ _ _|_ E F|A tail l Ev late _ Ea W _ _ _ Tl].
    + left. rewrite A1, A2. auto.
    + left. auto.
    + right. exists A,tail,l. auto.
  - unfold dyn3_did. split; [intros w ->; auto|intros ->; auto].
Qed.
Theorem dynamic3_given_up c0 room wait T y w : opened3 c0 -> lone (dyn3_open c0 room wait) T y -> modest (y_in y) -> c_life (y_base y) = Failed3 w -> Given_up c0 room wait T y w.
Proof.
  intros Op Lo Mo F. destruct (lone_nested _ _ _ Lo) as (t & N). destruct (nested_grounds _ _ _ Op _ _ _ _ N Mo F) as (T1 & y' & t1 & e & T2 & A & B & C). exists T1,y',e,T2. split; [exact A|]. split; [exact (nested_lone _ _ _ _ B)|exact C].
Qed.
(** Whatever comes, and however long it is: the fault lies with the peer,
    with a bound of this side or with the transport, never with this
    program. *)
Lemma instruct_reason : forall n b m sid w, instruct n m sid b = inr w -> w <> Stuck.
Proof.
  induction n as [|n IH]; intros b m sid w; cbn [instruct]; [discriminate|]. destruct (read_instruction _ _) as [[cmd r]|].
  - destruct (apply_instruction _ _); [apply IH|now intros [= <-]].
  - destruct (short b); [discriminate|]. intros [= <-]. destruct (read_instruction _ _); discriminate.
Qed.
Lemma refresh_reason y m w : refresh y m = Halts w -> w <> Stuck.
Proof. unfold refresh. destruct (swept _ _) as [m1|[i f]]; [discriminate|now intros [= <-]]. Qed.
Lemma inlet_reason y e w : inlet y e = Halts w -> w <> Stuck.
Proof.
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try discriminate.
  - destruct (peer_uni _ _).
    + assert (T : forall v, came_typed y (r3_sid d) v (r3_fin d) = Halts w -> w <> Stuck).
      { intros v. destruct v as [b|b| |b|b]; cbn [came_typed]; try discriminate.
        - unfold greeting_came. destruct (read_one Open b) as [| | | |g z]; try discriminate; try (destruct (r3_fin d); discriminate). destruct g; try discriminate. destruct (enter _ _ _); [|discriminate]. destruct (adopt _ _); discriminate.
        - destruct (r3_fin d); [now intros [= <-]|]. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [apply refresh_reason|]. intros [= <-]. exact (instruct_reason _ _ _ _ _ I).
        - destruct (r3_fin d); [now intros [= <-]|]. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] z]|]; [discriminate|now intros [= <-]]. }
      unfold came_uni. cbv zeta. destruct (way_of _ _) as [b|b| |b|b]; try (apply T); [|discriminate].
      destruct (read_type _ _ _) as [| |k z]; try (destruct (r3_fin d); discriminate). destruct k; try discriminate; (destruct (existsb _ _); [now intros [= <-]|apply T]).
    + destruct (request_id _); [|discriminate]. unfold came_request. cbv zeta. destruct (lane_of _ _) as [l|]; [destruct (l_quit l); [discriminate|apply refresh_reason]|destruct (c_server _); [apply refresh_reason|discriminate]].
  - destruct (way_of _ _); try discriminate; now intros [= <-].
  - destruct (_ =? _); [now intros [= <-]|discriminate].
Qed.
Theorem dynamic3_sound c0 room wait T y w : opened3 c0 -> lone (dyn3_open c0 room wait) T y -> c_life (y_base y) = Failed3 w -> blame3 w <> OfThisSide.
Proof.
  intros Op Lo F. enough (N : w <> Stuck) by (destruct w; try discriminate; [now destruct f|now destruct N]). destruct (lone_nested _ _ _ Lo) as (t & Ne). clear Lo. revert w F.
  induction Ne as [|T y t e N IH]; intros w; [cbn [dyn3_open y_base]; rewrite (proj1 (opened_waits _ Op)); discriminate|].
  destruct (c_life (y_base y)) as [| | |v] eqn:Li.
  3,4: unfold dyn3_did; rewrite Li; cbn [fst]; rewrite Li; first [discriminate|intros [= <-]; exact (IH _ eq_refl)].
  all: assert (L : live (y_base y)) by (unfold live; rewrite Li; auto); pose proof (nested_live _ _ _ _ _ _ N L) as R; destruct (did_base y e) as [D|(_ & _ & u & X & D)]; rewrite D.
  1,3: intros F ->; destruct (fed_right _ (given y e) _ _ R) as [R' _]; destruct (RefH3Verdict.given_up _ _ _ _ Op R' F) as (? & ? & ? & ? & Ua); exact (proj1 (RefH3Verdict.ua_cause _ _ _ _ _ _ _ _ Ua) eq_refl).
  all: cbn; intros [= <-]; exact (inlet_reason _ _ _ X).
Qed.
(** So every request that a client has put on the wire is one of its jobs,
    for the origin of the connection; only its field sections may be
    written otherwise. *)
Theorem dynamic3_asks c0 room wait T y t c o : opened3 c0 -> Dynamic3 c0 room wait T y t c -> c_server c0 = false -> RefAim.site https (c_name c0) = Some o ->
  forall id, req id -> sent (acts3 T) id <> [] -> exists k j cap l, id = stream_of k /\ nth_error (c_jobs c0) k = Some j /\ asked3 (acts3 t) (c_name c0) k j /\ RefAim.request_origin (ask3 (c_name c0) j) = Some o /\
    restates cap l id (sent (acts3 t) id) (sent (acts3 T) id).
Proof.
  intros Op D Sv St id Nu Ne. destruct (dy_writes _ _ _ _ _ _ _ D) as [[_ F]|(A & tail & l & E & W & Tl)].
  - destruct Ne. induction F as [|a acts Fa F IH]; [reflexivity|]. destruct a; try destruct Fa; exact IH.
  - assert (Z : sent tail id = []) by (destruct Tl as [->|(w & _ & ->)]; [reflexivity|unfold lost; destruct (c_server (y_base y)); reflexivity]). rewrite E, sent_app, Z, app_nil_r in *.
    destruct (wr_requests _ _ _ _ _ _ _ _ _ W) as (cap & _ & Rs). specialize (Rs id Nu). assert (Ne' : sent (acts3 t) id <> []) by (intros X; rewrite X in Rs; inversion Rs as [Y|x0 y0 fs t0 z Q _ _ Y]; [now destruct Ne|]; apply app_eq_nil in Y as [_ Y]; unfold put_message, put_frame in Y; cbn in Y; discriminate Y).
    destruct (RefH3Verdict.asked_origin _ _ _ _ Op (proj1 (dy_inner _ _ _ _ _ _ _ D)) Sv St id Nu Ne') as (k & j & X1 & X2 & X3 & X4). exists k,j,cap,l. auto.
Qed.
