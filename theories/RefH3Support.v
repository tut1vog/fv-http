(** What a peer may send and be sure of being understood.

    RFC 9204 and RFC 9114 leave a sender many ways to write one message.
    [part] names a family of them: field sections with references to the
    static table or literals, in any number of frames; DATA frames of any
    division; and frames of unknown types anywhere between them.  A peer
    in [supplied] sends such messages, cut and interleaved in any way that
    QUIC allows, with SETTINGS on its control stream, a decoder stream and
    streams of unknown types.  [part_ok] and [script_ok] are computed.

    The program does not give up a connection to such a peer
    ([supported_lives]).  The server answers every request that has come to
    its end ([server_serves]), and the client gets every response and ends
    the connection ([client_done]).

    The family is one that is proved, not the limit of what the programs
    take: the dynamic table, GOAWAY, resets and other settings are read
    too ([RefH3Conform], [RefH3Fault]), but without a promise of progress.
    The transport is trusted for the events ([supplied]); that it delivers
    them in the end is not said here. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3Control HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts.
From FvHttp Require RefH2App Server HFQpackInput.
Import ListNotations String.StringSyntax.

(** ** Messages in parts *)
Inductive part := P_fields (fs : list field) | P_data (b : bytes) | P_other (ty : nat) (pl : bytes).
Definition put_part p := match p with P_fields fs => put_frame 1 (block_of fs) | P_data b => put_frame 0 b | P_other ty pl => put_frame ty pl end.
Definition part_frame p := match p with P_fields fs => FHeaders (block_of fs) | P_data b => FData b | P_other ty pl => FUnknown ty pl end.
Definition part_event p := match p with P_fields fs => Headers fs | P_data b => Data b | P_other _ _ => Unknown end.
Definition part_ok p :=
  match p with
  | P_fields fs => fits fs
  | P_data b => length b <? vlimit
  | P_other ty pl => (ty <? vlimit) && (length pl <? vlimit) && match decode (Raw ty pl) with Some (FUnknown _ _) => true | _ => false end end.
Definition written := flat_map put_part.
Definition meant := map part_event.
Definition starts (x y : bytes) := exists z, y = x ++ z.
Lemma part_back p r : part_ok p = true -> read_one Open (put_part p ++ r) = Next (part_frame p) r.
Proof.
  destruct p as [fs|b|ty pl]; cbn [part_ok put_part part_frame].
  - unfold fits. intros F. apply andb_true_iff in F as [_ F]. apply Nat.ltb_lt in F. exact (headers_back Open _ r F).
  - intros F. apply Nat.ltb_lt in F. exact (data_back Open _ r F).
  - rewrite !andb_true_iff, !Nat.ltb_lt. intros [[A B] C]. unfold read_one. rewrite (frame_back _ _ _ A B). destruct (decode (Raw ty pl)) as [f|] eqn:D; [|discriminate].
    destruct f; try discriminate. f_equal. unfold decode in D. cbn [tag HFH3ControlWire.payload] in D.
    unfold singleton in D. do 14 (destruct ty as [|ty]; [try discriminate; try (destruct (take_integer pl) as [[? [|]]|]; discriminate); try (destruct (settings_payload pl); discriminate); injection D as <- <-; reflexivity|]). injection D as <- <-. reflexivity.
Qed.
(** What follows holds of every way to write the parts that is read back:
    [RefH3Clean] has another, for messages of any length. *)
Lemma section_back t id fs : fits fs = true -> parse_section lim t id (block_of fs) = Some (plain_section id fs).
Proof. intros F. exact (plain_back t id _ (fits_tame _ F)). Qed.
Section Parts.
Variables (put : part -> bytes) (ok : part -> bool).
Hypothesis Back : forall p r, ok p = true -> read_one Open (put p ++ r) = Next (part_frame p) r.
Hypothesis Sect : forall t id fs, ok (P_fields fs) = true -> parse_section lim t id (block_of fs) = Some (plain_section id fs).
Lemma read_nothing f y : read_one Open [] = Next f y -> False. Proof. discriminate. Qed.
(** A reader that has not got everything has got some of the parts whole. *)
Lemma framed_parts_by x fs y : framed x fs y -> forall ps z, forallb ok ps = true -> x ++ z = flat_map put ps ->
  exists a b, ps = a ++ b /\ fs = map part_frame a /\ y ++ z = flat_map put b.
Proof.
  induction 1 as [x|x f y fs w R F IH]; intros ps z Ok E; [exists [],ps; auto|]. destruct ps as [|p ps].
  - cbn in E. apply app_eq_nil in E as [-> _]. destruct (read_nothing _ _ R).
  - cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 O2]. pose proof (read_more _ _ _ z R) as R'. rewrite E in R'. change (flat_map put (p :: ps)) with (put p ++ flat_map put ps) in R'. rewrite (Back _ _ O1) in R'. injection R' as <- Y.
    destruct (IH _ _ O2 (eq_sym Y)) as (a & b & -> & -> & B). exists (p :: a),b. auto.
Qed.
Lemma next_part_by x z ps f y : forallb ok ps = true -> x ++ z = flat_map put ps -> read_one Open x = Next f y -> exists p r, ps = p :: r /\ f = part_frame p /\ ok p = true /\ y ++ z = flat_map put r.
Proof.
  intros Ok E R. destruct ps as [|p ps].
  - cbn in E. apply app_eq_nil in E as [-> _]. destruct (read_nothing _ _ R).
  - cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 O2]. pose proof (read_more _ _ _ z R) as R'. rewrite E in R'. change (flat_map put (p :: ps)) with (put p ++ flat_map put ps) in R'. rewrite (Back _ _ O1) in R'. injection R' as <- Y. exists p,ps. auto.
Qed.
Lemma no_tear_by e x z ps : forallb ok ps = true -> x ++ z = flat_map put ps -> (e = Fin -> z = []) -> e <> HFH3ControlWire.Reset -> read_one e x <> FrameError.
Proof.
  intros Ok E F N R. unfold read_one in R. destruct (envelope x) as [[r y]|] eqn:En.
  - destruct (decode r) eqn:D; [discriminate|]. pose proof (HFInterimSeries.suffix3 _ _ _ z En) as En'. rewrite E in En'. destruct ps as [|p ps]; [discriminate|].
    cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 _]. pose proof (Back p (flat_map put ps) O1) as B. change (flat_map put (p :: ps)) with (put p ++ flat_map put ps) in En'. unfold read_one in B. rewrite En', D in B. discriminate.
  - destruct e; [discriminate| |contradiction]. rewrite (F eq_refl), app_nil_r in E. subst x. destruct ps as [|p ps]; [discriminate|].
    cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 _]. pose proof (Back p (flat_map put ps) O1) as B. change (flat_map put (p :: ps)) with (put p ++ flat_map put ps) in En. unfold read_one in B. rewrite En in B. discriminate.
Qed.

(** ** What the log says of them *)
Lemma traced_block who seen : forall xs d0 d, trace lim who seen d0 xs d -> forall id push b s, In (Block id push b, Begin s) xs -> exists t, parse_section lim t id b = Some s.
Proof.
  induction 1 as [|d s o n tail final [_ O] _ _ IH]; intros id push b s0; [intros []|]. intros [E|I]; [|eauto]. injection E as -> ->. destruct O as (_ & _ & P & _). eauto.
Qed.
Lemma traced_given who seen : forall xs d0 d, trace lim who seen d0 xs d -> forall src s fs f, In (src, Deliver s fs f) xs -> exists t p, decode_section t p s = Decoded fs.
Proof.
  induction 1 as [|d s o n tail final [O _] _ _ IH]; intros src s0 fs f; [intros []|]. intros [E|I]; [|eauto]. injection E as -> ->. inversion O; subst. eauto.
Qed.
Lemma any_decoded t p id fs : decode_section t p (plain_section id fs) = Decoded fs.
Proof.
  unfold decode_section, plain_section. cbn [ric HFQpackSection.base lines]. rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_0_l _)). unfold needed, refs. cbn [HFQpackSection.base lines]. rewrite plain_none, plain_says. cbn. now rewrite andb_false_r.
Qed.
Lemma halted_plain_by who seen d0 d xs l s a z ps : lane_ok d xs l -> trace lim who seen d0 xs d -> l_halt l = Some s -> forallb ok ps = true -> l_seen l ++ z = flat_map put ps -> 
  a = l_frames l -> exists pre fs r, ps = pre ++ P_fields fs :: r /\ l_frames l = map part_frame (pre ++ [P_fields fs]) /\ s = plain_section (l_id l) fs /\ ok (P_fields fs) = true.
Proof.
  intros [_ Fr (fs0 & _ & T) _ _ _ _ _] Tr H Ok E _. rewrite H in T. destruct T as (_ & b & Fb & Ib). destruct (framed_parts_by _ _ _ Fr _ _ Ok E) as (p1 & p2 & -> & F1 & _).
  destruct p1 as [|p p1 _] using rev_ind; [rewrite F1 in Fb; destruct fs0; discriminate|]. rewrite map_app in F1. rewrite F1 in Fb. apply app_inj_tail in Fb as [_ Fb]. destruct p as [fs|?|? ?]; try discriminate. injection Fb as <-.
  exists p1,fs,p2. rewrite <- app_assoc in *. split; [reflexivity|]. split; [now rewrite F1, map_app|].
  rewrite forallb_app in Ok. cbn [app forallb] in Ok. rewrite !andb_true_iff in Ok. destruct Ok as (_ & O & _). destruct (traced_block _ _ _ _ _ Tr _ _ _ _ Ib) as (t & P). rewrite (Sect _ _ _ O) in P. injection P as <-. auto.
Qed.
Lemma item_given id xs its x : deliveries id xs = map (fun x => (compressed x,decoded x,notice x)) its -> In x its -> exists src, In (src, Deliver (compressed x) (decoded x) (notice x)) xs.
Proof.
  intros D I. assert (J : In (compressed x,decoded x,notice x) (deliveries id xs)) by (rewrite D; now apply (in_map (fun x => (compressed x,decoded x,notice x)))).
  unfold deliveries in J. apply in_flat_map in J as ((src & op) & J1 & J2). cbn [snd] in J2. destruct op; try destruct J2. destruct (_ =? _); [|destruct J2]. destruct J2 as [E|[]]. injection E as -> -> ->. eauto.
Qed.
(** The events are those of the parts. *)
Lemma plain_events_by who seen d0 d id xs : trace lim who seen d0 xs d -> forall fs es its, tells id xs fs es its -> (forall x, In x its -> exists src, In (src, Deliver (compressed x) (decoded x) (notice x)) xs) ->
  forall ps, forallb ok ps = true -> fs = map part_frame ps -> es = meant ps.
Proof.
  intros Tr. induction 1 as [|b fs es its T IH|ty pl fs es its T IH|b s h fs es its T IH I]; intros G ps Ok E.
  1: now destruct ps.
  all: destruct ps as [|p ps _] using rev_ind; [destruct fs; discriminate|]; rewrite map_app in E; cbn [map] in E; apply app_inj_tail in E as [E Ep]; rewrite forallb_app in Ok; apply andb_true_iff in Ok as [O1 O2];
    unfold meant; rewrite map_app; cbn [map].
  - destruct p; try discriminate. injection Ep as <-. cbn [part_event]. f_equal. now apply IH.
  - destruct p; try discriminate. cbn [part_event]. f_equal. now apply IH.
  - destruct p as [f0| |]; try discriminate. injection Ep as ->. cbn [part_event]. rewrite (IH (fun x X => G x (in_or_app _ _ _ (or_introl X))) _ O1 E). f_equal. f_equal. f_equal.
    cbn [forallb] in O2. rewrite andb_true_r in O2. destruct (traced_block _ _ _ _ _ Tr _ _ _ _ I) as (t & P). rewrite (Sect _ _ _ O2) in P. injection P as <-.
    destruct (G (Item None (plain_section id f0) h (acknowledge (plain_section id f0)))) as (src & D); [apply in_or_app; right; now left|]. destruct (traced_given _ _ _ _ _ Tr _ _ _ _ D) as (t' & q & X). cbn [compressed decoded] in X. rewrite any_decoded in X. now injection X.
Qed.
Lemma lane_events_by who seen d0 d xs l ps z : lane_ok d xs l -> trace lim who seen d0 xs d -> l_halt l = None -> forallb ok ps = true -> l_seen l ++ z = flat_map put ps ->
  exists a b, ps = a ++ b /\ l_events l = meant a /\ l_rest l ++ z = flat_map put b.
Proof.
  intros [_ Fr (fs0 & Te & T) _ _ Gv _ _] Tr H Ok E. rewrite H in T. subst fs0. destruct (framed_parts_by _ _ _ Fr _ _ Ok E) as (a & b & -> & F1 & F2). exists a,b. split; [reflexivity|]. split; [|exact F2].
  rewrite forallb_app in Ok. apply andb_true_iff in Ok as [O1 _]. eapply plain_events_by; eauto. intros x I. now apply item_given with (id := l_id l) (its := l_items l).
Qed.

(** ** No flaw *)
Lemma scan_prefix d a b s : scan d (a ++ b) = Some s -> exists s', scan d a = Some s'.
Proof. unfold scan. rewrite resume. destruct (consume d (Await []) a); [eauto|discriminate]. Qed.
(** On what a peer of the family has sent, no lane is refused. *)
Definition clear_by (es : list event3) (part : nat -> bytes -> bool -> HFH3Frames.direction -> Prop) id := exists ps z, forallb ok ps = true /\ heard es id ++ z = flat_map put ps /\
  forall x fin dir, part id x fin dir -> (fin = true -> exists a b, ps = a ++ b /\ x = flat_map put a) /\ exists s, scan dir (meant ps) = Some s.
Lemma never_crowded who seen d0 d xs ls s : held who seen d0 d xs ls -> ric s = 0 -> (forall x, In x ls -> l_halt x = None \/ exists fs, l_halt x = Some (plain_section (l_id x) fs)) ->
  blocked_count (actual d) (pending d ++ [s]) = 0.
Proof.
  intros H R P. unfold blocked_count, blocked_ids. replace (filter _ _) with (@nil section); [reflexivity|]. symmetry.
  assert (A : forall x, In x (pending d ++ [s]) -> ric x = 0).
  { intros x I. apply in_app_or in I as [I|[<-|[]]]; [|exact R]. pose proof (he_known _ _ _ _ _ _ H _ I) as K. apply in_map_iff in K as (l & E & K). pose proof (he_lanes _ _ _ _ _ _ H) as F. rewrite Forall_forall in F.
    pose proof (lo_pending _ _ _ (F _ K)) as M. assert (J : In x (mine (l_id l) (pending d))) by (apply mine_in; [exact I|now symmetry]). rewrite M in J. destruct (l_quit l); [destruct J|]. unfold waits in J.
    destruct (P _ K) as [W|(fs & W)]; rewrite W in J; [destruct J|]. destruct J as [<-|[]]. reflexivity. }
  induction (pending d ++ [s]) as [|x l IH]; [reflexivity|]. cbn [filter]. rewrite (A x (or_introl eq_refl)). cbn. apply IH. intros y Y. apply A. now right.
Qed.
Theorem flawless_by es who part id f : (forall j, identifiers AtClient Bidi j -> clear_by es part j) -> ~ flawed_at es who part id f.
Proof.
  intros Cl (l & d & Il & Nu & Q & Pt & (z0 & Z & Z0) & Al & (xs & seen & a & b & H & Hd) & Fr & Sc & G).
  destruct (Cl _ Nu) as (ps & z & Ok & W & Pz). destruct (Pz _ _ _ Pt) as [Fz (s & Ps)]. pose proof (he_trace _ _ _ _ _ _ H) as Tr. pose proof (he_lanes _ _ _ _ _ _ H) as Ls. rewrite Forall_forall in Ls.
  assert (Lo : lane_ok d xs l) by (apply Ls, in_or_app; right; now left).
  assert (W' : l_seen l ++ (z0 ++ z) = flat_map put ps) by (rewrite app_assoc, <- Z; exact W).
  assert (E0 : l_fin l = false -> z0 ++ z = z) by (intros F; now rewrite (Z0 F)).
  destruct (framed_parts_by _ _ _ Fr _ _ Ok W') as (p1 & p2 & Eps & F1 & F2). pose proof Ok as Ok'. rewrite Eps, forallb_app in Ok'. apply andb_true_iff in Ok' as [O1 O2].
  assert (Nx : forall fr, next_frame l fr -> exists p r, p2 = p :: r /\ fr = part_frame p /\ ok p = true) by (intros fr (y & R); destruct (next_part_by _ _ _ _ _ O2 F2 R) as (p & r & A & B & C & _); eauto).
  assert (Hf : forall s0, l_halt l = Some s0 -> exists pre fs r, ps = pre ++ P_fields fs :: r /\ l_events l = meant pre /\ s0 = plain_section (l_id l) fs).
  { intros s0 Hs. destruct (halted_plain_by _ _ _ _ _ _ _ _ _ _ Lo Tr Hs Ok W' eq_refl) as (pre & fs & r & A & B & C & D). exists pre,fs,r. split; [exact A|]. split; [|exact C].
    destruct Lo as [_ _ (f0 & Te & T) _ _ Gv _ _]. rewrite Hs in T. destruct T as (_ & b0 & Fb & _). rewrite B, map_app in Fb. apply app_inj_tail in Fb as [Fb _]. subst f0.
    eapply plain_events_by; [exact Tr|exact Te|intros x I; now apply item_given with (id := l_id l) (its := l_items l)| |reflexivity]. rewrite A, forallb_app in Ok. now apply andb_true_iff in Ok. }
  destruct f; cbn [flaw_ground] in G.
  - destruct (l_fin l) eqn:Fi.
    + destruct (Fz eq_refl) as (a1 & b1 & E1 & E2). pose proof Ok as Ok1. rewrite E1, forallb_app in Ok1. apply andb_true_iff in Ok1 as [Ok1 _]. rewrite <- (app_nil_r (l_seen l)) in E2.
      destruct (framed_parts_by _ _ _ Fr _ _ Ok1 E2) as (a2 & b2 & E3 & _ & E4). rewrite E3, forallb_app in Ok1. apply andb_true_iff in Ok1 as [_ Ok1]. revert G. apply (no_tear_by _ _ _ _ Ok1 E4); [auto|discriminate].
    + revert G. apply (no_tear_by _ _ _ _ O2 F2); discriminate.
  - destruct G as (fr & N & P). destruct (Nx _ N) as (p & r & _ & -> & _). destruct p; discriminate.
  - destruct G as (_ & p & b0 & N). destruct (Nx _ N) as (q & r & _ & E & _). destruct q; discriminate.
  - destruct G as (N & P & _). destruct (Nx _ N) as (q & r & _ & E & O). destruct q as [fs| |]; try discriminate. injection E as ->. rewrite (Sect _ _ _ O) in P. discriminate.
  - destruct G as (N & P & _). destruct (Nx _ N) as (q & r & _ & E & O). destruct q as [fs| |]; try discriminate. injection E as ->. rewrite (Sect _ _ _ O) in P. discriminate.
  - destruct G as (b0 & s0 & N & P & C). destruct (Nx _ N) as (q & r & _ & E & O). destruct q as [fs| |]; try discriminate. injection E as ->. rewrite (Sect _ _ _ O) in P. injection P as <-.
    rewrite (never_crowded _ _ _ _ _ _ (plain_section (l_id l) fs) H eq_refl) in C; [lia|]. intros x X. destruct (l_halt x) as [s0|] eqn:Hx; [right|now left]. pose proof (Ls _ X) as Lx.
    destruct (Hd _ X) as (z1 & Z1). destruct (Cl _ (lo_id _ _ _ Lx)) as (ps1 & z2 & Ok1 & W1 & _). rewrite Z1, <- app_assoc in W1.
    destruct (halted_plain_by _ _ _ _ _ _ _ _ _ _ Lx Tr Hx Ok1 W1 eq_refl) as (? & fs1 & ? & _ & _ & -> & _). eauto.
  - destruct G as (s0 & Hs & D). destruct (Hf _ Hs) as (pre & fs & r & _ & _ & ->). rewrite any_decoded in D. discriminate.
  - destruct G as (e & N & G). assert (X : exists pre p r, ps = pre ++ p :: r /\ l_events l = meant pre /\ e = part_event p).
    { destruct G as [(Hs & fr & Nf & Ev)|(s0 & fs & Hs & D & ->)].
      - destruct (lane_events_by _ _ _ _ _ _ _ _ Lo Tr Hs Ok W') as (a1 & b1 & E1 & E2 & E3). destruct Nf as (y & R). rewrite E1, forallb_app in Ok. apply andb_true_iff in Ok as [_ Ok]. destruct (next_part_by _ _ _ _ _ Ok E3 R) as (p & r & -> & -> & _).
        exists a1,p,r. split; [exact E1|]. split; [exact E2|]. destruct p; cbn in Ev; try discriminate; now injection Ev as <-.
      - destruct (Hf _ Hs) as (pre & fs0 & r & A & B & ->). rewrite any_decoded in D. injection D as ->. exists pre,(P_fields fs),r. auto. }
    destruct X as (pre & p & r & E1 & E2 & ->). rewrite E1 in Ps. unfold meant in Ps, E2. rewrite map_app in Ps. cbn [map] in Ps. change (part_event p :: map part_event r) with ([part_event p] ++ map part_event r) in Ps. rewrite app_assoc in Ps.
    destruct (scan_prefix _ _ _ _ Ps) as (s' & S'). rewrite E2 in N. congruence.
Qed.
End Parts.
(** For the messages of this program. *)
Lemma framed_parts x fs y : framed x fs y -> forall ps z, forallb part_ok ps = true -> x ++ z = written ps ->
  exists a b, ps = a ++ b /\ fs = map part_frame a /\ y ++ z = written b.
Proof. eapply (framed_parts_by put_part part_ok part_back). Qed.
Lemma next_part x z ps f y : forallb part_ok ps = true -> x ++ z = written ps -> read_one Open x = Next f y -> exists p r, ps = p :: r /\ f = part_frame p /\ part_ok p = true /\ y ++ z = written r.
Proof. eapply (next_part_by put_part part_ok part_back). Qed.
Lemma no_tear e x z ps : forallb part_ok ps = true -> x ++ z = written ps -> (e = Fin -> z = []) -> e <> HFH3ControlWire.Reset -> read_one e x <> FrameError.
Proof. eapply (no_tear_by put_part part_ok part_back). Qed.
Lemma halted_plain who seen d0 d xs l s a z ps : lane_ok d xs l -> trace lim who seen d0 xs d -> l_halt l = Some s -> forallb part_ok ps = true -> l_seen l ++ z = written ps -> 
  a = l_frames l -> exists pre fs r, ps = pre ++ P_fields fs :: r /\ l_frames l = map part_frame (pre ++ [P_fields fs]) /\ s = plain_section (l_id l) fs /\ fits fs = true.
Proof. eapply (halted_plain_by put_part part_ok part_back section_back). Qed.
Lemma plain_events who seen d0 d id xs : trace lim who seen d0 xs d -> forall fs es its, tells id xs fs es its -> (forall x, In x its -> exists src, In (src, Deliver (compressed x) (decoded x) (notice x)) xs) ->
  forall ps, forallb part_ok ps = true -> fs = map part_frame ps -> es = meant ps.
Proof. eapply (plain_events_by part_ok section_back). Qed.
Lemma lane_events who seen d0 d xs l ps z : lane_ok d xs l -> trace lim who seen d0 xs d -> l_halt l = None -> forallb part_ok ps = true -> l_seen l ++ z = written ps ->
  exists a b, ps = a ++ b /\ l_events l = meant a /\ l_rest l ++ z = written b.
Proof. eapply (lane_events_by put_part part_ok part_back section_back). Qed.
Definition clear_part (es : list event3) (part : nat -> bytes -> bool -> HFH3Frames.direction -> Prop) id := exists ps z, forallb part_ok ps = true /\ heard es id ++ z = written ps /\
  forall x fin dir, part id x fin dir -> (fin = true -> x = written ps) /\ exists s, scan dir (meant ps) = Some s.
Theorem flawless es who part id f : (forall j, identifiers AtClient Bidi j -> clear_part es part j) -> ~ flawed_at es who part id f.
Proof.
  intros H. apply (flawless_by put_part part_ok part_back section_back). intros j J. destruct (H j J) as (ps & z & A & B & C). exists ps,z. split; [exact A|]. split; [exact B|].
  intros x fin dir P. destruct (C _ _ _ P) as [C1 C2]. split; [|exact C2]. intros F. exists ps,[]. rewrite app_nil_r. auto.
Qed.

(** ** The family *)
(** On its unidirectional streams: SETTINGS, as this program writes them,
    a decoder stream without instructions, and anything under a type that
    RFC 9114 does not know. *)
Definition greeting3 server id y := (id = my_control (negb server) /\ y = my_hello) \/ (id = my_decoder (negb server) /\ y = vint 3) \/
  (identifiers (side3 (negb server)) Uni id /\ exists ty z, 3 < ty < vlimit /\ y = vint ty ++ z).
(** The message on the k-th request stream. *)
Definition script (msgs : list (list part)) id := if request_id id then nth_error msgs (id / 4) else None.
(** [h] is what has come on the stream of [d] by now, [d] included. *)
Definition arrival server msgs h (d : ref3_delivery) :=
  (exists ps, script msgs (r3_sid d) = Some ps /\ starts h (written ps) /\ (r3_fin d = true -> h = written ps)) \/
  (exists y, greeting3 server (r3_sid d) y /\ starts h y /\ (r3_fin d = true -> r3_sid d <> my_control (negb server) /\ r3_sid d <> my_decoder (negb server))).
Inductive supplied server msgs : list event3 -> Prop :=
| SU_none : supplied server msgs []
| SU_begin : supplied server msgs [H3Begin alpn_h3]
| SU_came es d : supplied server msgs es -> es <> [] -> arrival server msgs (heard (es ++ [H3Came d]) (r3_sid d)) d -> supplied server msgs (es ++ [H3Came d]).
Definition ask_fine ps := let h := opening (meant ps) in forallb part_ok ps && request_ok (method3 h) (meant ps) && willing h.
Definition reply_fine m ps := forallb part_ok ps && reply_ok m (meant ps).
(** A client's peer has one response for each request. *)
Definition script_ok c0 msgs := if c_server c0 then forallb ask_fine msgs
  else (length msgs =? length (c_jobs c0)) && forallb (fun p => reply_fine (job_method (fst p)) (snd p)) (combine (c_jobs c0) msgs).

Lemma supplied_snoc server msgs es e : supplied server msgs (es ++ [e]) -> supplied server msgs es /\ ((es = [] /\ e = H3Begin alpn_h3) \/ (es <> [] /\ exists d, e = H3Came d /\ arrival server msgs (heard (es ++ [e]) (r3_sid d)) d)).
Proof.
  intros H. inversion H as [E|E|es0 d A B C E].
  - now destruct es.
  - destruct es as [|x [|]]; try discriminate. injection E as <-. split; [constructor|now left].
  - apply app_inj_tail in E as [-> <-]. split; [exact A|]. right. split; [exact B|]. exists d. auto.
Qed.
Lemma supplied_front server msgs a b : supplied server msgs (a ++ b) -> supplied server msgs a.
Proof. induction b as [|e b IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. intros H. exact (IH (proj1 (supplied_snoc _ _ _ _ H))). Qed.
Lemma supplied_events server msgs es : supplied server msgs es -> forall e, In e es -> e = H3Begin alpn_h3 \/ exists d, e = H3Came d.
Proof.
  induction 1 as [| |es d _ IH _ _]; intros e I; [destruct I|destruct I as [<-|[]]; now left|]. apply in_app_or in I as [I|[<-|[]]]; eauto.
Qed.
Lemma heard_other es d id : r3_sid d <> id -> heard (es ++ [H3Came d]) id = heard es id.
Proof. intros N. rewrite heard_snoc. cbn [heard1]. now rewrite (proj2 (Nat.eqb_neq _ _) N), app_nil_r. Qed.
Lemma script_request msgs id ps : script msgs id = Some ps -> identifiers AtClient Bidi id /\ nth_error msgs (id / 4) = Some ps /\ id = stream_of (id / 4).
Proof.
  unfold script. destruct (request_id id) eqn:R; [|discriminate]. apply request_right in R. intros E. split; [exact R|]. split; [exact E|]. destruct R as [_ R]. cbn [residue] in R.
  unfold stream_of, HFH3Transport.number. cbn [residue]. pose proof (Nat.div_mod_eq id 4). lia.
Qed.
Lemma greeting_uni server id y : greeting3 server id y -> identifiers (side3 (negb server)) Uni id.
Proof. intros [[-> _]|[[-> _]|[N _]]]; [| |exact N]; destruct server; split; vm_compute; reflexivity. Qed.
Theorem supplied_heard server msgs es : supplied server msgs es -> forall id, heard es id = [] \/ (exists ps, script msgs id = Some ps /\ starts (heard es id) (written ps)) \/ exists y, greeting3 server id y /\ starts (heard es id) y.
Proof.
  induction 1 as [| |es d _ IH _ A]; intros id; [now left|now left|]. destruct (Nat.eq_dec (r3_sid d) id) as [<-|N]; [|rewrite (heard_other _ _ _ N); apply IH]. right.
  destruct A as [(ps & A & B & _)|(y & A & B & _)]; eauto.
Qed.
Theorem supplied_ends server msgs es : supplied server msgs es -> forall d, In (H3Came d) es -> r3_fin d = true -> identifiers AtClient Bidi (r3_sid d) ->
  exists ps, script msgs (r3_sid d) = Some ps /\ heard es (r3_sid d) = written ps.
Proof.
  induction 1 as [| |es e S IH _ A]; intros d I F Nu; [destruct I|destruct I as [I|[]]; discriminate|]. apply in_app_or in I as [I|[I|[]]].
  - destruct (IH _ I F Nu) as (ps & P & H). exists ps. split; [exact P|]. destruct (Nat.eq_dec (r3_sid e) (r3_sid d)) as [E|N]; [|now rewrite (heard_other _ _ _ N)].
    destruct A as [(ps' & A & (z & B) & _)|(y & A & _)]; [|destruct (uni_request _ _ (greeting_uni _ _ _ A)); now rewrite E]. rewrite E in A, B. assert (ps' = ps) as -> by congruence.
    rewrite heard_snoc, H in *. rewrite <- (app_nil_r (written ps)) in B at 1. rewrite <- app_assoc in B. apply app_inv_head in B. symmetry in B. apply app_eq_nil in B as [-> _]. now rewrite app_nil_r.
  - injection I as ->. destruct A as [(ps & A & _ & B)|(y & A & _)]; [eauto|]. destruct (uni_request _ _ (greeting_uni _ _ _ A) Nu).
Qed.

(** ** The unidirectional streams of the family *)
Definition settings_frame := put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings).
Lemma typed_split n x z k r : n < vlimit -> x = vint n ++ z -> forall w, x = w -> forall h t, h ++ t = w -> RefH3Door.typed h k r -> k = classify (fun _ => false) n /\ r ++ t = z.
Proof.
  intros L -> w <- h t E T. pose proof (typed_more _ _ _ t T) as T'. rewrite E in T'. unfold RefH3Door.typed, read_type in T'. rewrite (vint_read _ _ L) in T'. injection T' as <- <-. auto.
Qed.
Lemma greeting_typed server id y h k r : greeting3 server id y -> starts h y -> RefH3Door.typed h k r ->
  (k = Control /\ id = my_control (negb server) /\ starts r settings_frame) \/ (k = HFH3Control.Decoder /\ id = my_decoder (negb server) /\ r = []) \/ exists ty, k = IgnoreStream ty.
Proof.
  intros G (z & E) T. destruct G as [[-> ->]|[[-> ->]|(_ & ty & w & L & ->)]].
  - destruct (typed_split 0 my_hello settings_frame k r ltac:(unfold vlimit; lia) eq_refl _ eq_refl _ _ (eq_sym E) T) as [-> F]. left. split; [reflexivity|]. split; [reflexivity|]. exists z. now symmetry.
  - destruct (typed_split 3 (vint 3) [] k r ltac:(unfold vlimit; lia) (eq_sym (app_nil_r _)) _ eq_refl _ _ (eq_sym E) T) as [-> F]. right. left. apply app_eq_nil in F as [-> _]. auto.
  - destruct (typed_split ty _ w k r (proj2 L) eq_refl _ eq_refl _ _ (eq_sym E) T) as [-> _]. right. right. exists ty. destruct ty as [|[|[|[|ty]]]]; try lia. reflexivity.
Qed.
Lemma settings_whole (who : HFH3Control.side) : read_one Open settings_frame = Next (FSettings my_settings) [].
Proof. pose proof (proj1 (settings_back who [])) as R. now rewrite app_nil_r in R. Qed.
Lemma settings_next (who : HFH3Control.side) x z f y : x ++ z = settings_frame -> read_one Open x = Next f y -> f = FSettings my_settings /\ y = [].
Proof. intros E R. pose proof (read_more _ _ _ z R) as R'. rewrite E, (settings_whole who) in R'. injection R' as <- Y. symmetry in Y. apply app_eq_nil in Y as [-> _]. auto. Qed.
Lemma settings_drunk who x st y : starts x settings_frame -> drunk who NeedSettings x st y -> (st = NeedSettings /\ y = x) \/ (exists p, st = Active p None None) /\ y = [].
Proof.
  intros (z & E) D. induction D as [|st1 y f w st2 _ IH R T U]; [now left|]. destruct IH as [[-> ->]|[_ ->]]; [|destruct (read_nothing _ _ R)].
  destruct (settings_next who _ _ _ _ (eq_sym E) R) as [-> ->]. apply first_is_settings in T as (? & p & _ & _ & ->). right. eauto.
Qed.
Lemma settings_unrefused who x st y r : starts x settings_frame -> drunk who NeedSettings x st y -> ~ refused_frame who st y r.
Proof.
  intros S D. destruct (settings_drunk _ _ _ _ S D) as [[-> ->]|[_ ->]].
  2: { intros [[R _]|(f & w & R & _)]; discriminate. }
  destruct S as (z & E). intros [[R _]|(f & w & R & T)].
  - unfold read_one in R. destruct (envelope x) as [[q y]|] eqn:En; [|discriminate]. destruct (decode q) eqn:Dq; [discriminate|]. pose proof (HFInterimSeries.suffix3 _ _ _ z En) as En'. rewrite <- E in En'.
    pose proof (settings_whole who) as W. unfold read_one in W. rewrite En', Dq in W. discriminate.
  - destruct (settings_next who _ _ _ _ (eq_sym E) R) as [-> ->]. cbn [transition] in T. destruct T as [(p & _ & T)|[B _]]; [discriminate|]. destruct B as [B|(p & _ & B)]; [|apply B; exact I].
    inversion B as [i v I P|N|]; subst.
    + destruct I as [I|[I|[]]]; injection I as <- <-; cbn in P; intuition discriminate.
    + apply N. repeat constructor; cbn; intuition discriminate.
Qed.
Theorem supplied_uni server msgs es who dr id b (over : Prop) : supplied server msgs es -> (forall j k, In (j,k) (d_kinds dr) -> identifiers (side3 (negb server)) Uni j /\ exists r, RefH3Door.typed (heard es j) k r) ->
  (over -> id <> my_control (negb server) /\ id <> my_decoder (negb server)) -> identifiers (side3 (negb server)) Uni id -> ~ faulted who (d_kinds dr) id (heard es id) over b.
Proof.
  intros S Ks Ov Nu. assert (Ty : forall j k r, identifiers (side3 (negb server)) Uni j -> RefH3Door.typed (heard es j) k r ->
    (k = Control /\ j = my_control (negb server) /\ starts r settings_frame) \/ (k = HFH3Control.Decoder /\ j = my_decoder (negb server) /\ r = []) \/ exists ty, k = IgnoreStream ty).
  { intros j k r Nj T. destruct (supplied_heard _ _ _ S j) as [E|[(ps & P & _)|(y & G & Sy)]]; [rewrite E in T; discriminate|destruct (uni_request _ _ Nj (proj1 (script_request _ _ _ P)))|exact (greeting_typed _ _ _ _ _ _ G Sy T)]. }
  assert (Go : forall r, ~ (exists rest st y, RefH3Door.typed (heard es id) Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y r)).
  { intros r (rest & st & y & T & D & F). destruct (Ty _ _ _ Nu T) as [(_ & _ & X)|[(X & _)|(ty & X)]]; try discriminate. exact (settings_unrefused _ _ _ _ _ X D F). }
  destruct b as [r]. destruct r; cbn [faulted]; try apply Go.
  - intros (k & r & T & N & R). inversion R as [|A]; subst. apply A. pose proof (Ty _ _ _ Nu T) as X. destruct X as [(-> & E & _)|[(-> & E & _)|(ty & ->)]]; [| |discriminate];
      intros _ O; apply in_map_iff in O as ((j & q) & Q & I); cbn [snd] in Q; subst q; destruct (Ks _ _ I) as (Nj & r' & T');
      destruct (Ty _ _ _ Nj T') as [(X & E' & _)|[(X & E' & _)|(ty & X)]]; try discriminate; apply N; rewrite E, <- E'; exact (in_map fst _ _ I).
  - intros [O (k & C & X)]. destruct (Ov O) as [N1 N2]. assert (T : exists r, RefH3Door.typed (heard es id) k r) by (destruct X as [X|X]; [exact (proj2 (Ks _ _ X))|exact X]). destruct T as (r & T).
    destruct (Ty _ _ _ Nu T) as [(_ & E & _)|[(_ & E & _)|(ty & ->)]]; [exact (N1 E)|exact (N2 E)|discriminate].
  - intros [(r & T)|X]; [|exact (Go _ X)]. destruct (Ty _ _ _ Nu T) as [(X & _)|[(X & _)|(ty & X)]]; discriminate.
Qed.

(** ** No reason to give up *)
Lemma opened_way c0 t c : opened3 c0 -> alive c0 t c -> c_server c = c_server c0 /\ c_name c = c_name c0 /\ c_jobs c = c_jobs c0.
Proof. intros Op [[_ ->]|(_ & _ & (A & B & C & _))]; auto. Qed.
Theorem alive_tidy c0 t c : opened3 c0 -> runs3 c0 t c -> tidy (events3 t) c.
Proof.
  intros Op R. destruct (opened_fresh _ Op) as (_ & M0 & G0 & _). destruct (proj1 (h3_run _ _ _ Op R)) as [[E _]|(es & acts & c1 & [_ K _ E (x & X) _])].
  - rewrite E. apply tidy_none; assumption.
  - rewrite E, X. exact (tidy_app _ x _ K).
Qed.
Lemma ask_scan ps : ask_fine ps = true -> forallb part_ok ps = true /\ exists s, scan Request (meant ps) = Some s.
Proof.
  unfold ask_fine. rewrite !andb_true_iff. intros [[A B] _]. split; [exact A|]. unfold request_ok in B. destruct (scan Request (meant ps)); [eauto|discriminate].
Qed.
Lemma reply_scan m ps : reply_fine m ps = true -> forallb part_ok ps = true /\ exists s, scan (Reply m) (meant ps) = Some s.
Proof. unfold reply_fine. rewrite andb_true_iff. intros [A B]. split; [exact A|]. unfold reply_ok in B. destruct (scan (Reply m) (meant ps)); [eauto|discriminate]. Qed.
Lemma script_reply c0 msgs k ps : script_ok c0 msgs = true -> c_server c0 = false -> nth_error msgs k = Some ps -> exists j, nth_error (c_jobs c0) k = Some j /\ reply_fine (job_method j) ps = true.
Proof.
  unfold script_ok. intros H E0. rewrite E0 in H. apply andb_true_iff in H as [L F]. apply Nat.eqb_eq in L. revert k L F. generalize (c_jobs c0). induction msgs as [|m msgs IH]; intros [|j js] [|k] L F E; try discriminate; cbn [combine forallb nth_error] in *.
  - injection E as ->. apply andb_true_iff in F as [F _]. eauto.
  - apply andb_true_iff in F as [_ F]. injection L as L. exact (IH js k L F E).
Qed.
Theorem supplied_lives c0 t c msgs e w : opened3 c0 -> script_ok c0 msgs = true -> runs3 c0 t c -> alive c0 t c -> supplied (c_server c0) msgs (events3 t ++ [e]) -> ~ stopped c e w.
Proof.
  intros Op Ok R A S St. pose proof (stops_grounded _ _ _ _ _ Op A St) as G. destruct (opened_way _ _ _ Op A) as (Sv & _ & Jb).
  pose proof (alive_tidy _ _ _ Op R) as Tid.
  pose proof (supplied_snoc _ _ _ _ S) as [S0 Le].
  assert (Dr : doored (me c) (heard (events3 t)) (c_door c)).
  { destruct A as [[W ->]|(So & _)]; [|exact (co_door _ _ _ (proj1 (so_core _ _ _ So)))].
    assert (D0 : c_door c0 = shut_door) by (destruct Op as [(name & ->)|(name & jobs & E)]; [reflexivity|]; unfold conn3_client in E; destruct (_ && _); [now injection E as <-|discriminate]).
    rewrite D0. constructor; cbn; try (now intros ? ? []); [constructor| |auto]. intros id _ _. rewrite (waiting_quiet _ _ W). split; [reflexivity|]. discriminate. }
  assert (Mo : opposite (me c) = side3 (negb (c_server c0))) by (unfold me; rewrite Sv; now destruct (c_server c0)).
  assert (Ks : forall j k, In (j,k) (d_kinds (c_door c)) -> identifiers (side3 (negb (c_server c0))) Uni j /\ exists r, RefH3Door.typed (heard (events3 t ++ [e]) j) k r).
  { intros j k I. rewrite <- Mo. split; [exact (dr_numbers _ _ _ Dr _ _ I)|]. destruct (dr_typed _ _ _ Dr _ _ I) as (r & T & _). rewrite heard_snoc. eexists. exact (typed_more _ _ _ _ T). }
  assert (Fine : forall id ps, script msgs id = Some ps -> forallb part_ok ps = true).
  { intros id ps P. destruct (script_request _ _ _ P) as (_ & Nt & _). unfold script_ok in Ok. destruct (c_server c0) eqn:Sv0; [rewrite forallb_forall in Ok; exact (proj1 (ask_scan _ (Ok _ (nth_error_In _ _ Nt))))|].
    destruct (script_reply c0 msgs _ _ ltac:(unfold script_ok; now rewrite Sv0) Sv0 Nt) as (q & _ & F). exact (proj1 (reply_scan _ _ F)). }
  assert (Tys : forall id k r, RefH3Door.typed (heard (events3 t ++ [e]) id) k r -> k <> HFH3Control.Encoder /\ (k = HFH3Control.Decoder -> r = [])).
  { intros id k r T. destruct (supplied_heard _ _ _ S id) as [E|[(ps & P & (z & Sp))|(y & Gr & Sy)]]; [rewrite E in T; discriminate| |].
    - destruct ps as [|p ps]; [symmetry in Sp; apply app_eq_nil in Sp as [E _]; rewrite E in T; discriminate|]. destruct (script_request _ _ _ P) as (Nu & Nt & _).
      cbn [written flat_map] in Sp. unfold put_part in Sp.
      assert (Hd : exists ty q, ty < vlimit /\ ty <> 2 /\ ty <> 3 /\ written (p :: ps) = vint ty ++ q).
      { pose proof (Fine _ _ P) as O. cbn [forallb] in O. apply andb_true_iff in O as [O _]. cbn [written flat_map]. destruct p as [fs|b|ty pl]; cbn [put_part]; unfold put_frame; rewrite <- !app_assoc.
        - exists 1. eexists. split; [unfold vlimit; lia|]. do 2 (split; [discriminate|]). reflexivity.
        - exists 0. eexists. split; [unfold vlimit; lia|]. do 2 (split; [discriminate|]). reflexivity.
        - exists ty. eexists. cbn [part_ok] in O. rewrite !andb_true_iff, Nat.ltb_lt in O. destruct O as [[O _] D]. split; [exact O|]. split; [intros ->; discriminate|]. split; [|reflexivity].
          intros ->. unfold decode, singleton in D. cbn [tag HFH3ControlWire.payload] in D. destruct (take_integer pl) as [[? [|]]|]; discriminate. }
      destruct Hd as (ty & q & Lt & N2 & N3 & Hd). change (written (p :: ps) = heard (events3 t ++ [e]) id ++ z) in Sp. rewrite Hd in Sp.
      destruct (typed_split ty _ q k r Lt eq_refl _ eq_refl _ _ (eq_sym Sp) T) as [-> _]. destruct ty as [|[|[|[|ty]]]]; try lia; split; discriminate.
    - destruct (greeting_typed _ _ _ _ _ _ Gr Sy T) as [(-> & _)|[(-> & _ & ->)|(ty & ->)]]; split; congruence. }
  assert (Clear : forall j, identifiers AtClient Bidi j -> clear_part (events3 t ++ [e]) (part_then (events3 t ++ [e]) c e) j).
  { intros j Nu. pose proof (proj2 (request_right j) Nu) as Rq. destruct (script msgs j) as [ps|] eqn:P.
    - destruct (script_request _ _ _ P) as (_ & Nt & Ej).
      assert (Hs : starts (heard (events3 t ++ [e]) j) (written ps)).
      { destruct (supplied_heard _ _ _ S j) as [E|[(ps' & P' & X)|(y & Gr & _)]]; [exists (written ps); now rewrite E|congruence|destruct (uni_request _ _ (greeting_uni _ _ _ Gr) Nu)]. }
      destruct Hs as (z & Z). exists ps,z.
      split; [exact (Fine _ _ P)|]. split; [now symmetry|]. intros x fin dir [Pf Pd]. split.
      + intros F. destruct (Pf F) as [(l & L & Sn & Fi & _)|(Hx & d & -> & Ed & Fi)].
        * destruct (proj1 Tid _ _ L Fi) as (es1 & d & es2 & Ev & Ed & Fd & Hd). rewrite <- Sn, <- Hd. rewrite Ev in S0. change (H3Came d :: es2) with ([H3Came d] ++ es2) in S0. rewrite app_assoc in S0. apply supplied_front in S0. rewrite <- Ed in Nu |- *.
          destruct (supplied_ends _ _ _ S0 d (in_or_app _ _ _ (or_intror (in_eq _ _))) Fd Nu) as (ps' & P' & ->). congruence.
        * rewrite <- Hx, <- Ed. rewrite <- Ed in Nu. destruct (supplied_ends _ _ _ S d (in_or_app _ _ _ (or_intror (in_eq _ _))) Fi Nu) as (ps' & P' & ->). congruence.
      + unfold script_ok in Ok. destruct (c_server c0) eqn:Sv0.
        * assert (dir = Request) as ->.
          { destruct Pd as [(x' & fin' & l & L & _ & _ & <- & _)|[_ ->]]; [|reflexivity]. destruct A as [[_ ->]|(So & _)]; [destruct (opened_fresh _ Op) as (_ & M0 & _); rewrite M0 in L; discriminate|]. pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sv in Sd. exact (proj1 (se_lanes _ Sd _ _ L)). }
          rewrite forallb_forall in Ok. exact (proj2 (ask_scan _ (Ok _ (nth_error_In _ _ Nt)))).
        * destruct Pd as [(x' & fin' & l & L & _ & _ & <- & _)|[X _]]; [|congruence]. destruct A as [[_ ->]|(So & _)]; [destruct (opened_fresh _ Op) as (_ & M0 & _); rewrite M0 in L; discriminate|]. pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sv in Sd.
          destruct (script_reply c0 msgs _ _ ltac:(unfold script_ok; now rewrite Sv0) Sv0 Nt) as (q & Nq & F). rewrite <- Jb in Nq. assert (Lq : j / 4 < count c) by (unfold count; apply nth_error_Some; congruence).
          destruct (as_jobs _ _ _ Sd _ _ Lq Nq) as (l' & _ & L' & D & _). rewrite <- Ej in L'. assert (l' = l) as -> by congruence. rewrite D. exact (proj2 (reply_scan _ _ F)).
    - exists [],[]. assert (E : heard (events3 t ++ [e]) j = []) by (destruct (supplied_heard _ _ _ S j) as [E|[(ps' & P' & _)|(y & Gr & _)]]; [exact E|congruence|destruct (uni_request _ _ (greeting_uni _ _ _ Gr) Nu)]).
      split; [reflexivity|]. split; [now rewrite E|]. intros x fin dir [Pf _]. split; [|exists (Await []); reflexivity]. intros F. destruct (Pf F) as [(l & L & Sn & Fi & _)|(Hx & _)]; [|cbn; congruence].
      destruct (proj1 Tid _ _ L Fi) as (es1 & d & es2 & Ev & Ed & Fd & Hd). assert (I : In (H3Came d) (events3 t)) by (rewrite Ev; apply in_or_app; right; now left). rewrite <- Ed in Nu. destruct (supplied_ends _ _ _ S0 d I Fd Nu) as (ps' & P' & _). congruence. }
  destruct w as [id b| | | |id f|id|id| |]; cbn [ground] in G.
  - destruct G as [Nu G]. rewrite Mo in Nu. revert G. apply (supplied_uni _ _ _ _ _ _ _ _ S Ks); [|exact Nu]. intros [(d & -> & <- & F)|(code & ->)].
    + destruct Le as [[_ X]|(_ & d' & X & Ar)]; [discriminate|]. injection X as <-. destruct Ar as [(ps & P & _)|(y & _ & _ & X)]; [destruct (uni_request _ _ Nu (proj1 (script_request _ _ _ P)))|exact (X F)].
    + destruct Le as [[_ X]|(_ & d' & X & _)]; discriminate.
  - destruct G as (seen & u & y & (id & r & _ & _ & T & _) & _). exact (proj1 (Tys _ _ _ T) eq_refl).
  - destruct G as (seen & u & y & (id & r & _ & _ & T & _) & _). exact (proj1 (Tys _ _ _ T) eq_refl).
  - destruct G as (id & r & y & f & z & _ & T & H & Rd & _). rewrite (proj2 (Tys _ _ _ T) eq_refl) in H.
    assert (y = []) as ->; [|discriminate]. clear -H. induction H as [|y id z _ IH E]; [reflexivity|]. subst y. discriminate.
  - exact (flawless _ _ _ _ _ Clear G).
  - destruct G as (_ & code & ->). destruct Le as [[_ X]|(_ & d' & X & _)]; discriminate.
  - destruct G as (Sc & M & G). destruct Le as [[_ ->]|(_ & d & -> & Ar)]; [destruct G as [(d & X & _)|(code & X)]; discriminate|]. destruct G as [(d' & X & E)|(code & X)]; [injection X as <-|discriminate].
    destruct Ar as [(ps & P & _)|(y & Gr & _)]; [pose proof (proj2 (proj1 (script_request _ _ _ P))) as N|pose proof (proj2 (greeting_uni _ _ _ Gr)) as N]; rewrite E, M in N; [discriminate|destruct (c_server c0); discriminate].
  - unfold outside in G. destruct A as [[W ->]|(So & Rn & _)].
    + rewrite (proj1 (opened_fresh _ Op)) in G. destruct Le as [[_ ->]|(N & d & -> & _)]; [now apply G|]. destruct W as [_ W]. destruct (events3 t) as [|x es]; [now apply N|]. inversion W as [|? ? [I|(j & I)] _]; subst; destruct (supplied_events _ _ _ S0 _ (or_introl eq_refl)) as [X|(q & X)]; discriminate.
    + rewrite Rn in G. destruct Le as [[E ->]|(_ & d & -> & Ar)].
      * assert (t = []) as -> by (destruct t; [reflexivity|discriminate]). pose proof (proj1 (opened_fresh _ Op)) as W0. inversion R as [|t' c' e' R' E1 E2]; [congruence|destruct t'; discriminate].
      * destruct G as (G1 & G2 & _). rewrite Mo in G1. destruct Ar as [(ps & P & _)|(y & Gr & _)]; [|exact (G1 (greeting_uni _ _ _ Gr))]. destruct (script_request _ _ _ P) as (Nu & Nt & Ej). destruct G2 as [G2|[Sc G2]]; [exact (G2 Nu)|].
        pose proof (proj2 (so_core _ _ _ So)) as Sd. unfold side in Sd. rewrite Sc in Sd. rewrite Sv in Sc. destruct (script_reply c0 msgs _ _ Ok Sc Nt) as (q & Nq & _). rewrite <- Jb in Nq. assert (Lq : r3_sid d / 4 < count c) by (unfold count; apply nth_error_Some; congruence).
        destruct (as_jobs _ _ _ Sd _ _ Lq Nq) as (l' & _ & L' & _). rewrite <- Ej in L'. unfold known in G2. rewrite L' in G2. discriminate.
  - exact G.
Qed.

(** ** What has ended *)
(** A lane that has ended, or is not read any more, stays so. *)
Definition spent l := l_fin l || l_quit l.
Definition keeps c c' := c_cut c' = c_cut c /\ forall id l, lane_of (m_lanes (c_in c)) id = Some l -> exists l', lane_of (m_lanes (c_in c')) id = Some l' /\ (spent l = true -> spent l' = true).
Lemma keeps_same c c' : c_cut c' = c_cut c -> m_lanes (c_in c') = m_lanes (c_in c) -> keeps c c'.
Proof. intros A B. split; [exact A|]. intros id l L. rewrite B. eauto. Qed.
Lemma keeps_trans a b c : keeps a b -> keeps b c -> keeps a c.
Proof. intros [A1 A2] [B1 B2]. split; [congruence|]. intros id l L. destruct (A2 _ _ L) as (l1 & L1 & S1), (B2 _ _ L1) as (l2 & L2 & S2). exists l2. auto. Qed.
Lemma keeps_cease c c0 id : c_cut c = c_cut c0 -> m_lanes (c_in c) = change (m_lanes (c_in c0)) id RefH3Mind.left -> keeps c0 c.
Proof.
  intros A B. split; [exact A|]. intros j l L. rewrite B, change_lookup, L by reflexivity. destruct (j =? id); [|eauto]. eexists. split; [reflexivity|]. intros _. unfold spent. cbn. apply orb_true_r.
Qed.
Lemma say_keeps c id dir data fin c' a : say c id dir data fin = Goes c' a -> keeps c c'.
Proof. unfold say. destruct (swept _ _); [|discriminate]. intros [= <- _]. now apply keeps_same. Qed.
Lemma then_keeps c r k c' a : and_then r k = Goes c' a -> (forall c1 b, r = Goes c1 b -> keeps c c1) -> (forall c1 c2 b, k c1 = Goes c2 b -> keeps c1 c2) -> keeps c c'.
Proof. destruct r as [c1 b|]; [|discriminate]. cbn [and_then]. destruct (k c1) as [c2 b2|] eqn:E; [|discriminate]. intros [= <- _] A B. exact (keeps_trans _ _ _ (A _ _ eq_refl) (B _ _ _ E)). Qed.
Lemma each_keeps {A} (k : conn3 -> A -> result3) : (forall c x c' a, k c x = Goes c' a -> keeps c c') -> forall l c c' a, each k l c = Goes c' a -> keeps c c'.
Proof. intros H. induction l as [|x l IH]; intros c c' a; cbn [each]; [intros [= <- _]; now apply keeps_same|]. intros E. eapply then_keeps; [exact E|apply H|apply IH]. Qed.
Lemma serve3_keeps c id c' a : serve3 c id = Goes c' a -> keeps c c'.
Proof.
  unfold serve3. destruct (lane_of _ _) as [l|]; [|intros [= <- _]; now apply keeps_same]. destruct (due c l) as [|m|h b stop|code]; try (intros [= <- _]; now apply keeps_same); [apply say_keeps|].
  intros E. eapply then_keeps; [exact E|intros c1 b1; apply say_keeps|]. intros c1 c2 b2. destruct stop; intros [= <- _]; [now apply keeps_cease with id|now apply keeps_same].
Qed.
Lemma collect3_keeps c id c' a : collect3 c id = Goes c' a -> keeps c c'.
Proof.
  unfold collect3. destruct (lane_of _ _) as [l|]; [|intros [= <- _]; now apply keeps_same]. destruct (got c id); [intros [= <- _]; now apply keeps_same|]. destruct (whole l); [intros [= <- _]; now apply keeps_same|].
  destruct (peer_cut c); [|intros [= <- _]; now apply keeps_same]. destruct (_ <=? _); intros [= <- _]; [now apply keeps_cease with id|now apply keeps_same].
Qed.
Lemma finish_keeps c c' a : finish c = Goes c' a -> keeps c c'.
Proof. unfold finish. destruct (forallb _ _); intros [= <- _]; now apply keeps_same. Qed.
Lemma settle_keeps c c' a : settle c = Goes c' a -> keeps c c'.
Proof.
  unfold settle. destruct (swept (me c) (c_in c)) as [m|[id f]] eqn:E; [|discriminate]. set (c1 := with_in c (counted m)).
  assert (K : keeps c c1).
  { split; [reflexivity|]. intros id l L. pose proof (swept_lookup _ _ _ E id) as X. rewrite L in X. destruct X as (l' & L' & _ & (_ & _ & Fi & Qu & _)). exists l'. change (m_lanes (c_in c1)) with (m_lanes (counted m)). rewrite (proj1 (counted_facts m)).
    split; [exact L'|]. unfold spent. now rewrite Fi, Qu. }
  intros H. eapply keeps_trans; [exact K|]. destruct (c_server c1); [exact (each_keeps _ serve3_keeps _ _ _ _ H)|]. eapply then_keeps; [exact H|intros c2 b; apply each_keeps, collect3_keeps|apply finish_keeps].
Qed.
Lemma instruct_lanes : forall fuel m sid x m' y, instruct fuel m sid x = inl (m',y) -> m_lanes m' = m_lanes m.
Proof.
  induction fuel as [|n IH]; intros m sid x m' y; cbn [instruct]; [now intros [= <- _]|]. destruct (read_instruction lim x) as [[cmd rest]|].
  - destruct (apply_instruction _ _); [|discriminate]. intros H. apply IH in H. exact H.
  - destruct (short x); [now intros [= <- _]|discriminate].
Qed.
(** Every request stream of the peer that the transport has ended is taken
    for ended, unless it is not read any more. *)
Definition closing es c := (forall d, In (H3Came d) es -> r3_fin d = true -> identifiers AtClient Bidi (r3_sid d) -> exists l, lane_of (m_lanes (c_in c)) (r3_sid d) = Some l /\ spent l = true) /\
  (~ In H3Leave es -> c_cut c = None).
Lemma closing_keeps es c c' : keeps c c' -> closing es c -> closing es c'.
Proof.
  intros [K1 K2] [A B]. split; [|intros N; rewrite K1; auto]. intros d I F Nu. destruct (A _ I F Nu) as (l & L & S). destruct (K2 _ _ L) as (l' & L' & S'). eauto.
Qed.
Lemma closing_snoc es e c : closing es c -> (forall d, e = H3Came d -> r3_fin d = true -> identifiers AtClient Bidi (r3_sid d) -> exists l, lane_of (m_lanes (c_in c)) (r3_sid d) = Some l /\ spent l = true) -> closing (es ++ [e]) c.
Proof.
  intros [A B] H. split; [|intros N; apply B; intros I; apply N, in_or_app; now left]. intros d I. apply in_app_or in I as [I|[I|[]]]; [now apply A|now apply H].
Qed.
Lemma refuse3_keeps c id stop c' a : refuse3 c id stop = Goes c' a -> keeps c c' /\ exists l, lane_of (m_lanes (c_in c')) id = Some l /\ spent l = true.
Proof.
  unfold refuse3. set (c0 := match lane_of (m_lanes (c_in c)) id with Some _ => c | None => with_in c (enroll (c_in c) id Request) end).
  assert (K : keeps c c0 /\ exists l, lane_of (m_lanes (c_in c0)) id = Some l).
  { unfold c0. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [split; [now apply keeps_same|eauto]|]. change (m_lanes (c_in (with_in c (enroll (c_in c) id Request)))) with (m_lanes (c_in c) ++ [new_lane id Request]). split.
    - split; [reflexivity|]. intros j x X. exists x. change (m_lanes (c_in (with_in c (enroll (c_in c) id Request)))) with (m_lanes (c_in c) ++ [new_lane id Request]). now rewrite lane_app, X.
    - rewrite lane_app, L. unfold lane_of. cbn. rewrite Nat.eqb_refl. eauto. }
  destruct K as [K (l & L)]. intros [= <- _]. split; [eapply keeps_trans; [exact K|now apply keeps_cease with id]|]. exists (RefH3Mind.left l).
  change (m_lanes (c_in (with_gone (with_in c0 (cease (c_in c0) id)) id))) with (change (m_lanes (c_in c0)) id RefH3Mind.left). rewrite change_lookup, Nat.eqb_refl, L by reflexivity. split; [reflexivity|]. unfold spent. cbn. apply orb_true_r.
Qed.
Lemma poured_spent data l : spent (poured data true l) = true.
Proof. unfold poured, spent. destruct (l_fin l || l_quit l) eqn:E; [exact E|reflexivity]. Qed.
Theorem step_closing es c e c' a : running_step c e = Goes c' a -> closing es c -> closing (es ++ [e]) c'.
Proof.
  intros H C.
  assert (Dull : keeps c c' -> (forall d, e = H3Came d -> ~ identifiers AtClient Bidi (r3_sid d)) -> closing (es ++ [e]) c') by (intros K D; apply closing_snoc; [now apply closing_keeps with c|intros d E _ Nu; destruct (D _ E Nu)]).
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step] in H; try discriminate.
  - cbv zeta in H. destruct (peer_uni _ _) eqn:U.
    + apply peer_uni_right in U. apply Dull; [|intros d' [= <-] Nu; exact (uni_request _ _ U Nu)]. unfold uni_came in H. cbv zeta in H. destruct (uni_step _ _ _ _ _) as [dr|]; [|discriminate].
      assert (K0 : forall c1, m_lanes (c_in c1) = m_lanes (c_in c) -> c_cut c1 = c_cut c -> settle c1 = Goes c' a -> keeps c c') by (intros c1 E1 E2 E3; eapply keeps_trans; [now apply keeps_same with (c' := c1)|now apply settle_keeps with a]).
      destruct (kind_of _ _) as [k|]; [|exact (K0 (with_door c dr) eq_refl eq_refl H)]. destruct k; try exact (K0 (with_door c dr) eq_refl eq_refl H).
      * destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [|discriminate]. apply instruct_lanes in I. exact (K0 (with_ins (with_in (with_door c dr) m) z) I eq_refl H).
      * destruct (attend _ _); [|discriminate]. injection H as <- _. now apply keeps_same.
    + destruct (request_id _) eqn:Q; [|destruct (_ && _); discriminate]. unfold request_step in H. cbv zeta in H. unfold known in H.
      assert (Pr : forall c1 l, c_cut c1 = c_cut c -> (forall j x, lane_of (m_lanes (c_in c)) j = Some x -> lane_of (m_lanes (c_in c1)) j = Some x) -> lane_of (m_lanes (c_in c1)) (r3_sid d) = Some l ->
        settle (with_in c1 (pour (c_in c1) (r3_sid d) (r3_data d) (r3_fin d))) = Goes c' a -> closing (es ++ [H3Came d]) c').
      { intros c1 l Ct Ln L E. set (c2 := with_in c1 (pour (c_in c1) (r3_sid d) (r3_data d) (r3_fin d))) in *. apply closing_keeps with c2; [exact (settle_keeps _ _ _ E)|].
        assert (Li : forall j, lane_of (m_lanes (c_in c2)) j = if j =? r3_sid d then option_map (poured (r3_data d) (r3_fin d)) (lane_of (m_lanes (c_in c1)) j) else lane_of (m_lanes (c_in c1)) j).
        { intros j. change (m_lanes (c_in c2)) with (change (m_lanes (c_in c1)) (r3_sid d) (poured (r3_data d) (r3_fin d))). apply change_lookup. intros x. unfold poured. now destruct (_ || _). }
        apply closing_snoc.
        - apply closing_keeps with c; [|exact C]. split; [exact Ct|]. intros j x X. rewrite Li, (Ln _ _ X). destruct (j =? _); [|eauto]. eexists. split; [reflexivity|]. intros Sx. unfold poured. unfold spent in Sx. rewrite Sx. exact Sx.
        - intros d' [= <-] F _. rewrite Li, Nat.eqb_refl, L. eexists. split; [reflexivity|]. rewrite F. apply poured_spent. }
      destruct (lane_of (m_lanes (c_in c)) (r3_sid d)) as [l|] eqn:L; [exact (Pr c l eq_refl (fun _ _ X => X) L H)|]. destruct (negb _); [discriminate|]. destruct (late _ _).
      * destruct (refuse3_keeps _ _ _ _ _ H) as [K X]. apply closing_snoc; [now apply closing_keeps with c|]. intros d' [= <-] _ _. exact X.
      * apply (Pr (with_in c (enroll (c_in c) (r3_sid d) Request)) (new_lane (r3_sid d) Request)); [reflexivity| | |exact H]; intros; change (m_lanes (c_in (with_in c (enroll (c_in c) (r3_sid d) Request)))) with (m_lanes (c_in c) ++ [new_lane (r3_sid d) Request]); rewrite lane_app.
        -- now rewrite H0.
        -- rewrite L. unfold lane_of. cbn. now rewrite Nat.eqb_refl.
  - apply Dull; [|discriminate]. destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|injection H as <- _; now apply keeps_same]|]. destruct (request_id _); [|destruct (_ && _); discriminate].
    destruct (c_server c); [destruct (over3 c id); [injection H as <- _; now apply keeps_same|exact (proj1 (refuse3_keeps _ _ _ _ _ H))]|]. destruct (known c id); [|discriminate]. destruct (got c id); [injection H as <- _; now apply keeps_same|].
    eapply keeps_trans; [|exact (finish_keeps _ _ _ H)]. now apply keeps_cease with id.
  - apply Dull; [|discriminate]. destruct (my_critical c id); [discriminate|]. destruct (_ && _); [exact (proj1 (refuse3_keeps _ _ _ _ _ H))|injection H as <- _; now apply keeps_same].
  - destruct C as [C1 C2]. split; [|intros N; destruct N; apply in_or_app; right; now left]. intros d I. apply in_app_or in I as [I|[I|[]]]; [|discriminate].
    unfold leave3 in H. destruct (c_server c), (c_cut c); try (injection H as <- _; now apply C1). destruct (_ <? _)%Z; injection H as <- _; now apply C1.
  - apply Dull; [|discriminate]. unfold cancel3 in H. destruct (negb _); [injection H as <- _; now apply keeps_same|]. destruct (c_server c).
    + destruct (over3 c id); [injection H as <- _; now apply keeps_same|exact (proj1 (refuse3_keeps _ _ _ _ _ H))].
    + destruct (got c id); [injection H as <- _; now apply keeps_same|]. cbn [leave and_then] in H. destruct (finish _) as [c2 a2|] eqn:F; [|discriminate]. injection H as <- _.
      eapply keeps_trans; [|exact (finish_keeps _ _ _ F)]. now apply keeps_cease with id.
Qed.
Theorem run_closing c0 t c : opened3 c0 -> runs3 c0 t c -> c_life c = Running3 -> closing (events3 t) c.
Proof.
  intros Op R. induction R as [|t c e R IH]; [intros X; rewrite (proj1 (opened_fresh _ Op)) in X; discriminate|]. rewrite events3_snoc. unfold conn3_did. destruct (c_life c) as [| | |w] eqn:Li.
  - assert (W : waiting t /\ c = c0).
    { pose proof (coursed _ _ _ Op R) as Co. inversion Co as [t1 c1 [A|(_ & X & _)] E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w A B D E1 E2|t1 c1 e1 A [B|(w & B)] E1 E2]; subst; try congruence; discriminate. }
    destruct W as [[_ W] ->]. destruct e as [p|d|id code|id code| | |id]; cbn [fst]; try discriminate; [|congruence|congruence].
    destruct (bytes_eqb p alpn_h3); [|discriminate]. destruct (begin3 c0) as [c' a|w] eqn:B; [|discriminate]. cbn [fst]. intros _. split.
    + intros d I. exfalso. apply in_app_or in I as [I|[I|[]]]; [|discriminate]. rewrite Forall_forall in W. destruct (W _ I) as [X|(q & X)]; discriminate.
    + intros _. assert (C0 : c_cut c0 = None).
      { destruct Op as [(name & ->)|(name & jobs & E)]; [reflexivity|]. unfold conn3_client in E. destruct (_ && _); [now injection E as <-|discriminate]. }
      unfold begin3 in B. eapply then_keeps with (c := c0) in B; [rewrite (proj1 B); exact C0|intros c1 b [= <- _]; now apply keeps_same|]. intros c1 c2 b. cbv beta. destruct (c_server c1); [intros [= <- _]; now apply keeps_same|].
      intros E. eapply then_keeps; [exact E| |apply finish_keeps]. apply each_keeps. clear. intros c [k j] c' a. unfold ask_one. cbv zeta. intros E. apply say_keeps in E. eapply keeps_trans; [|exact E]. split; [reflexivity|]. intros id l L. exists l. cbn [with_in c_in enroll m_lanes]. now rewrite lane_app, L.
  - specialize (IH eq_refl). assert (E : e = H3Ends \/ e <> H3Ends) by (destruct e; auto; right; discriminate). destruct E as [->|E]; [discriminate|].
    replace (match e with H3Ends => (with_life c Finished3,lost c) | _ => match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end end)
      with (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) by (destruct e; try reflexivity; contradiction).
    unfold live_step. destruct (running_step c e) as [c' a|w] eqn:St; [|discriminate]. cbn [fst]. intros _. exact (step_closing _ _ _ _ _ St IH).
  - cbn [fst]. congruence.
  - cbn [fst]. congruence.
Qed.

(** ** The run goes on *)
Theorem supported_lives c0 t c msgs : opened3 c0 -> script_ok c0 msgs = true -> runs3 c0 t c -> supplied (c_server c0) msgs (events3 t) ->
  (t = [] /\ c = c0) \/ (sound (events3 t) (acts3 t) c /\ c_life c = Running3) \/ (c_server c0 = false /\ sound (events3 t) (acts3 t) c /\ c_life c = Finished3) \/
  (c_server c0 = false /\ c_life c = Finished3 /\ exists t1 t2, t = t1 ++ t2 /\ sound (events3 t1) (acts3 t1) c /\ acts3 t2 = []).
Proof.
  intros Op Ok R. pose proof R as R0. induction R as [|t c e R IH]; intros S; [now left|]. right. specialize (IH R). rewrite events3_snoc in S. pose proof (proj1 (supplied_snoc _ _ _ _ S)) as S0. specialize (IH S0).
  assert (NE : e <> H3Ends) by (intros ->; destruct (supplied_events _ _ _ S _ (in_or_app _ _ _ (or_intror (in_eq _ _)))) as [X|(d & X)]; discriminate).
  assert (Al : alive c0 t c -> let c' := fst (conn3_did c e) in let t' := t ++ [(e,snd (conn3_did c e))] in sound (events3 t') (acts3 t') c' /\ (c_life c' = Running3 \/ c_server c0 = false /\ c_life c' = Finished3)).
  { intros A. cbv zeta. pose proof (supplied_lives _ _ _ _ _ Misused Op Ok R A S) as _. assert (Nf : forall w, ~ stopped c e w) by (intros w; exact (supplied_lives _ _ _ _ _ w Op Ok R A S)).
    pose proof A as A0. destruct A as [[Wt ->]|(So & Rn & Fo)]; rewrite events3_snoc, acts3_snoc; unfold conn3_did.
    - pose proof (proj1 (opened_fresh _ Op)) as W0. rewrite W0. destruct e as [p|d|id code|id code| | |id]; try (destruct (Nf Misused); unfold stopped; rewrite W0; repeat split; try discriminate; solve [now intros ? [= <-]|now intros [|(? & ?)]]); try contradiction.
      2,3: solve [ destruct (supplied_events _ _ _ S _ (in_or_app _ _ _ (or_intror (in_eq _ _)))) as [X|(? & X)]; discriminate].
      destruct (supplied_events _ _ _ S _ (in_or_app _ _ _ (or_intror (in_eq _ _)))) as [X|(d & X)]; [injection X as ->|discriminate]. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
      destruct (begin_right (events3 t) c0 alpn_h3 Op (fun id => waiting_quiet t id Wt)) as (c' & a & -> & So & Fo). cbn [fst snd]. rewrite (proj1 Wt). split; [exact So|].
      pose proof (so_life _ _ _ So) as L. unfold lifeful in L. rewrite (proj1 Fo) in L. destruct (c_server c0); [now left|]. destruct (all_got c'); auto.
    - rewrite Rn. pose proof (live_right _ _ _ e So Rn) as L. replace (match e with H3Ends => (with_life c Finished3,lost c) | _ => match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end end)
        with (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) by (destruct e; try reflexivity; contradiction).
      destruct (live_step c e) as [c' a|w] eqn:St; [|destruct (Nf w); unfold stopped; rewrite Rn; auto]. cbn [fst snd]. destruct L as [S' F]. split; [exact S'|].
      pose proof (so_life _ _ _ S') as Lf. unfold lifeful in Lf. rewrite (proj1 F), (proj1 Fo) in Lf. destruct (c_server c0); [now left|]. destruct (all_got c'); auto. }
  assert (Fw : c_life c <> Waiting3 -> c_life c <> Failed3 Misused -> True) by trivial. clear Fw.
  destruct IH as [[-> ->]|[[So Rn]|[(Sv & So & Fi)|(Sv & Fi & t1 & t2 & E1 & So & E2)]]].
  - destruct (Al (or_introl (conj (conj eq_refl (Forall_nil _)) eq_refl))) as [X [Y|[Y1 Y2]]]; auto.
  - assert (A : alive c0 t c).
    { pose proof (coursed _ _ _ Op R) as Co. inversion Co as [t1' c1 A E1' E2'|t1' c1 _ X _ E1' E2'|t1' c1 A E1' E2'|t1' c1 e1 w A B D E1' E2'|t1' c1 e1 A [B|(w & B)] E1' E2']; subst; auto; try congruence; discriminate. }
    destruct (Al A) as [X [Y|[Y1 Y2]]]; auto.
  - right. right. unfold conn3_did. rewrite Fi. cbn [fst snd]. split; [exact Sv|]. split; [exact Fi|]. exists t,[(e,[])]. auto.
  - right. right. unfold conn3_did. rewrite Fi. cbn [fst snd]. split; [exact Sv|]. split; [exact Fi|]. exists t1,(t2 ++ [(e,[])]). rewrite E1, app_assoc. split; [reflexivity|]. split; [exact So|]. now rewrite acts3_snoc, E2.
Qed.

(** ** A message that has come to its end *)
Lemma put_part_some p : put_part p <> [].
Proof. destruct p; cbn [put_part]; unfold put_frame, vint; destruct (_ <? _); discriminate. Qed.
Theorem read_whole es acts n c id l ps s : core es acts n c -> stillness c -> lane_of (m_lanes (c_in c)) id = Some l -> l_fin l = true -> l_quit l = false -> l_seen l = written ps -> forallb part_ok ps = true ->
  scan (l_dir l) (meant ps) = Some s -> whole l = true /\ l_events l = meant ps /\ l_phase l = s.
Proof.
  intros [K _] St L Fi Q Sn Ok Sc. destruct (in_lane _ _ _ _ _ K L) as (_ & Il & Lo). pose proof (he_trace _ _ _ _ _ _ (co_in _ _ _ K)) as Tr. unfold stillness in St. rewrite Forall_forall in St. specialize (St _ (proj1 (lane_in _ _ _ L))).
  assert (E : l_seen l ++ [] = written ps) by now rewrite app_nil_r. unfold chew1 in St. rewrite Q in St.
  destruct (l_halt l) as [s0|] eqn:H.
  { destruct (halted_plain _ _ _ _ _ _ _ _ _ _ Lo Tr H Ok E eq_refl) as (pre & fs & r & _ & _ & -> & _). rewrite any_decoded in St. destruct (step _ _ _); discriminate. }
  destruct (lane_events _ _ _ _ _ _ _ _ Lo Tr H Ok E) as (a & b & -> & Ev & Re). rewrite app_nil_r in Re. destruct b as [|p b].
  - cbn in Re. rewrite app_nil_r in *. split; [unfold whole; now rewrite Fi, Q, H, Re|]. split; [exact Ev|]. pose proof (lo_scan _ _ _ Lo) as X. rewrite Ev, Sc in X. now injection X.
  - exfalso. rewrite forallb_app in Ok. cbn [forallb] in Ok. rewrite !andb_true_iff in Ok. destruct Ok as (_ & O & _). change (written (p :: b)) with (put_part p ++ written b) in Re.
    rewrite Fi, Re, (read_end _ _ _ _ (part_back p (written b) O)) in St. destruct p as [fs|b0|ty pl]; cbn [part_frame] in St; [|now replace (placement (me c) Requested (FData b0)) with true in St by (now destruct (me c)); unfold tell in St; destruct (step _ _ _)|now replace (placement (me c) Requested (FUnknown ty pl)) with true in St by (now destruct (me c)); unfold tell in St; destruct (step _ _ _)].
    replace (placement (me c) Requested (FHeaders (block_of fs))) with true in St by (now destruct (me c)). rewrite (section_back _ _ _ O) in St. destruct (enqueue _ _); discriminate.
Qed.
(** The content of a message, whatever its frames. *)
Definition body_of (es : list event) := flat_map (fun e => match e with Data b => b | _ => [] end) es.
Definition body_in p := match p with Content _ _ bs | Ended _ _ bs _ => concat bs | Await _ => [] end.
Lemma body_consumed d : forall es p s, consume d p es = Some s -> body_in s = body_in p ++ body_of es.
Proof.
  induction es as [|e es IH]; intros p s; cbn [consume]; [intros [= <-]; cbn; now rewrite app_nil_r|]. destruct (step d p e) as [q|] eqn:S; [|discriminate]. intros H. rewrite (IH _ _ H). cbn [body_of flat_map]. rewrite app_assoc. f_equal.
  destruct p as [i|i h bs|i h bs t], e; cbn [step] in S; try discriminate;
    repeat match type of S with (if ?b then _ else _) = _ => destruct b | (match ?b with _ => _ end) = _ => destruct b end; try discriminate; injection S as <-; cbn [body_in]; rewrite ?app_nil_r; try reflexivity.
  rewrite concat_app. cbn. now rewrite app_nil_r.
Qed.
Lemma body_scanned d es s : scan d es = Some s -> body_in s = body_of es. Proof. exact (body_consumed d es _ s). Qed.
(** A lane has the events of some of the parts, and if there is a head it
    is that of the message. *)
Lemma lane_meant who seen d0 d xs l ps z : lane_ok d xs l -> trace lim who seen d0 xs d -> forallb part_ok ps = true -> l_seen l ++ z = written ps -> exists a b, ps = a ++ b /\ l_events l = meant a.
Proof.
  intros Lo Tr Ok E. destruct (l_halt l) as [s0|] eqn:Hs; [|destruct (lane_events _ _ _ _ _ _ _ _ Lo Tr Hs Ok E) as (a & b & A & B & _); eauto].
  destruct (halted_plain _ _ _ _ _ _ _ _ _ _ Lo Tr Hs Ok E eq_refl) as (pre & fs & r & A & B & _ & _). exists pre,(P_fields fs :: r). split; [exact A|].
  destruct Lo as [_ _ (f0 & Te & T) _ _ Gv _ _]. rewrite Hs in T. destruct T as (_ & b0 & Fb & _). rewrite B, map_app in Fb. apply app_inj_tail in Fb as [Fb _]. subst f0.
  eapply plain_events; [exact Tr|exact Te|intros x I; now apply item_given with (id := l_id l) (its := l_items l)| |reflexivity]. rewrite A, forallb_app in Ok. now apply andb_true_iff in Ok.
Qed.
Definition head_in p := match p with Content _ h _ | Ended _ h _ _ => Some h | Await _ => None end.
Lemma head_consumed d h : forall es p s, consume d p es = Some s -> head_in p = Some h -> head_in s = Some h.
Proof.
  induction es as [|e es IH]; intros p s; cbn [consume]; [now intros [= <-]|]. destruct (step d p e) as [q|] eqn:S; [|discriminate]. intros H E. apply (IH _ _ H). exact (step_head _ _ _ _ S _ E).
Qed.
Lemma early_head who seen d0 d xs l ps z s h : lane_ok d xs l -> trace lim who seen d0 xs d -> forallb part_ok ps = true -> l_seen l ++ z = written ps -> scan (l_dir l) (meant ps) = Some s -> head_of l = Some h -> head_in s = Some h.
Proof.
  intros Lo Tr Ok E Sc H. destruct (lane_meant _ _ _ _ _ _ _ _ Lo Tr Ok E) as (a & b & -> & Ev). pose proof (lo_scan _ _ _ Lo) as Sl. rewrite Ev in Sl. unfold meant in Sc. rewrite map_app in Sc. unfold scan in *. rewrite resume in Sc.
  fold (meant a) in Sc. rewrite Sl in Sc. exact (head_consumed _ _ _ _ _ Sc H).
Qed.
Lemma supplied_sid server msgs es : supplied server msgs es -> forall d, In (H3Came d) es -> r3_sid d mod 4 = 0 -> identifiers AtClient Bidi (r3_sid d).
Proof.
  induction 1 as [| |es e S IH _ A]; intros d I M; [destruct I|destruct I as [I|[]]; discriminate|]. apply in_app_or in I as [I|[I|[]]]; [auto|]. injection I as ->. destruct A as [(ps & P & _)|(y & G & _)]; [exact (proj1 (script_request _ _ _ P))|].
  pose proof (proj2 (greeting_uni _ _ _ G)) as X. rewrite M in X. destruct server; discriminate.
Qed.
Lemma stream_mod k : stream_of k mod 4 = 0. Proof. exact (classified AtClient Bidi k). Qed.
Lemma stream_div k : stream_of k / 4 = k. Proof. unfold stream_of, HFH3Transport.number. cbn [residue]. rewrite Nat.add_0_r. now apply Nat.div_mul. Qed.
(** The state of a stream whose message has come. *)
Lemma arrived c0 t c msgs k ps d dir : opened3 c0 -> script_ok c0 msgs = true -> runs3 c0 t c -> supplied (c_server c0) msgs (events3 t) -> sound (events3 t) (acts3 t) c -> c_life c = Running3 ->
  nth_error msgs k = Some ps -> In (H3Came d) (events3 t) -> r3_sid d = stream_of k -> r3_fin d = true -> forallb part_ok ps = true -> (exists s, scan dir (meant ps) = Some s) ->
  (forall l, lane_of (m_lanes (c_in c)) (stream_of k) = Some l -> l_dir l = dir) ->
  exists l, lane_of (m_lanes (c_in c)) (stream_of k) = Some l /\ (l_quit l = true \/ (whole l = true /\ l_events l = meant ps /\ scan dir (meant ps) = Some (l_phase l))).
Proof.
  intros Op Ok R S So Rn Nk I Ed Fd O (s & Sc) Di. pose proof (supplied_sid _ _ _ S _ I ltac:(rewrite Ed; apply stream_mod)) as Nu.
  destruct (proj1 (run_closing _ _ _ Op R Rn) _ I Fd Nu) as (l & L & Sp). rewrite Ed in *. exists l. split; [exact L|]. destruct (l_quit l) eqn:Q; [now left|right]. unfold spent in Sp. rewrite Q, orb_false_r in Sp.
  assert (Sn : l_seen l = written ps).
  { destruct (alive_tidy _ _ _ Op R) as [T _]. destruct (T _ _ L Sp) as (es1 & d1 & es2 & Ev & E1 & F1 & Hd). rewrite <- Hd. rewrite Ev in S. change (H3Came d1 :: es2) with ([H3Came d1] ++ es2) in S. rewrite app_assoc in S. apply supplied_front in S.
    destruct (supplied_ends _ _ _ S d1 (in_or_app _ _ _ (or_intror (in_eq _ _))) F1 ltac:(now rewrite E1)) as (ps' & P' & E'). rewrite E1 in *. rewrite E'. destruct (script_request _ _ _ P') as (_ & Nt & _). rewrite stream_div in Nt. congruence. }
  pose proof (Di _ L) as D. rewrite <- D in Sc. destruct (read_whole _ _ _ _ _ _ _ _ (so_core _ _ _ So) (so_still _ _ _ So) L Sp Q Sn O Sc) as (A & B & C). rewrite <- D, C. auto.
Qed.

(** ** Every request is answered *)
Theorem server_serves c0 t c msgs k ps d : opened3 c0 -> c_server c0 = true -> script_ok c0 msgs = true -> runs3 c0 t c -> supplied true msgs (events3 t) ->
  nth_error msgs k = Some ps -> In (H3Came d) (events3 t) -> r3_sid d = stream_of k -> r3_fin d = true ->
  c_life c = Running3 /\ let r := decide3 (c_name c0) (opening (meant ps)) (body_of (meant ps)) in
  exists i, (i = [] \/ i = [RefH2App.go_ahead]) /\ sent (acts3 t) (stream_of k) = put_notes i ++ put_message (RefH2App.section_of r) (rsp_body r) /\ shut (acts3 t) (stream_of k) = true.
Proof.
  intros Op Sv Ok R S Nk I Ed Fd. pose proof S as S'. rewrite <- Sv in S'.
  destruct (supported_lives _ _ _ _ Op Ok R S') as [[-> _]|[[So Rn]|[(X & _)|(X & _)]]]; [destruct I| |congruence|congruence]. split; [exact Rn|].
  assert (Sc : c_server c = true /\ c_name c = c_name c0).
  { pose proof (coursed _ _ _ Op R) as Co. inversion Co as [t1' c1 A E1' E2'|t1' c1 _ X _ E1' E2'|t1' c1 A E1' E2'|t1' c1 e1 w A B D E1' E2'|t1' c1 e1 A [B|(w & B)] E1' E2']; subst; try congruence; try discriminate. destruct (opened_way _ _ _ Op A) as (A1 & A2 & _). rewrite A1. auto. }
  destruct Sc as [Sc Nm]. pose proof Ok as Ok'. unfold script_ok in Ok'. rewrite Sv, forallb_forall in Ok'. pose proof (Ok' _ (nth_error_In _ _ Nk)) as Fine. clear Ok'. destruct (ask_scan _ Fine) as [O Sa]. pose proof (so_core _ _ _ So) as K. pose proof (proj2 K) as Sd. unfold side in Sd. rewrite Sc in Sd.
  destruct (arrived _ _ _ _ _ _ _ Request Op Ok R S' So Rn Nk I Ed Fd O Sa) as (l & L & W); [intros x X; exact (proj1 (se_lanes _ Sd _ _ X))|].
  assert (Hd : whole l = true -> l_events l = meant ps -> scan Request (meant ps) = Some (l_phase l) -> head_of l = Some (opening (meant ps)) /\ content_of l = body_of (meant ps)).
  { intros _ _ Sx. unfold ask_fine in Fine. rewrite !andb_true_iff in Fine. destruct Fine as [[_ Q] _]. unfold request_ok in Q. rewrite Sx in Q. pose proof (body_scanned _ _ _ Sx) as Bo. unfold content_of, head_of. unfold body_in in Bo.
    destruct (l_phase l) as [i|i h bs|i h bs tr] eqn:Ph; cbn [RefH3Message.settled] in Q; try discriminate; destruct i; try discriminate; (split; [|exact Bo]); f_equal; symmetry.
    - exact (opening_ok Request _ _ _ bs None ltac:(now rewrite Sx) eq_refl).
    - exact (opening_ok Request _ _ _ bs (Some tr) ltac:(now rewrite Sx) eq_refl). }
  pose proof (so_content _ _ _ So) as Con. pose proof (content_done _ _ _ _ K Con) as Up.
  assert (Ov : replied c (stream_of k) = true \/ In (stream_of k) (c_gone c)).
  { destruct W as [Q|(W & _)]; [apply (proj2 (se_lanes _ Sd _ _ L)) in Q; apply over_in in Q; tauto|]. specialize (Up _ _ L). rewrite Sc in Up. auto. }
  assert (Rp : replied c (stream_of k) = true).
  { destruct Ov as [X|G]; [exact X|exfalso]. destruct (alive_tidy _ _ _ Op R) as [_ T]. destruct (T _ G) as [(code & [X|[X|X]])|[(m & X & _)|(l' & L' & Wl & U)]].
    - destruct (supplied_events _ _ _ S _ X) as [Y|(q & Y)]; discriminate.
    - destruct (supplied_events _ _ _ S _ X) as [Y|(q & Y)]; discriminate.
    - destruct (supplied_events _ _ _ S _ X) as [Y|(q & Y)]; discriminate.
    - rewrite (proj2 (run_closing _ _ _ Op R Rn)) in X; [discriminate|]. intros Y. destruct (supplied_events _ _ _ S _ Y) as [Z|(q & Z)]; discriminate.
    - assert (l' = l) as -> by congruence. destruct W as [Q|(W & Ev & Sx)]; [destruct (whole_flat _ Wl) as (_ & _ & X & _); congruence|]. destruct (Hd W Ev Sx) as [H _]. rewrite H, Ev in U. unfold ask_fine in Fine. rewrite !andb_true_iff in Fine. destruct Fine as [[_ F1] F2]. rewrite F1, F2 in U. discriminate. }
  destruct (answers_right _ _ _ _ _ K eq_refl Sc Rp) as [_ (i & b & A)]. unfold head_at in A. rewrite L in A. cbv zeta in A. destruct A as (A1 & A2 & A3 & A4 & _ & _ & _ & A5).
  destruct Sa as (s & Sa).
  assert (Op_ : head_in s = Some (opening (meant ps)) /\ RefH2App.is_connect (opening (meant ps)) = false).
  { unfold ask_fine in Fine. rewrite !andb_true_iff in Fine. destruct Fine as [[_ Q] _]. pose proof Q as Q'. apply request_finished in Q' as [Nc _]. unfold request_ok in Q. rewrite Sa in Q.
    assert (Hs : head_in s = Some (opening (meant ps)) /\ asks (method3 (opening (meant ps))) (opening (meant ps)) = true).
    { destruct s as [i0|i0 h bs|i0 h bs tr]; cbn [RefH3Message.settled] in Q; try discriminate; destruct i0; try discriminate; rewrite !andb_true_iff in Q; destruct Q as [[[_ Q] _] _].
      - rewrite <- (opening_ok Request (meant ps) _ _ bs None ltac:(now rewrite Sa) eq_refl) in Q |- *. auto.
      - rewrite <- (opening_ok Request (meant ps) _ _ bs (Some tr) ltac:(now rewrite Sa) eq_refl) in Q |- *. auto. }
    destruct Hs as [H1 H2]. split; [exact H1|]. destruct (asks_ok _ _ H2) as [_ [M _]]. rewrite (connect_is _ M). destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. contradiction. }
  assert (Wl : whole l = true /\ l_events l = meant ps /\ scan Request (meant ps) = Some (l_phase l)).
  { destruct W as [Q|W]; [exfalso|exact W]. pose proof Rp as Rp'. unfold replied in Rp'. destruct (lane_of (m_lanes (c_out c)) (stream_of k)) as [o|] eqn:O1; [|discriminate]. destruct (se_said _ Sd _ _ O1) as (l' & h & L' & Hh & An). assert (l' = l) as -> by congruence.
    destruct (answered_said _ _ _ _ An Rp') as (i' & b' & _ & _ & _ & X). destruct X as [(C & _)|(_ & X & _)]; [|destruct (whole_flat _ X) as (_ & _ & Y & _); congruence].
    destruct (in_lane _ _ _ _ _ (proj1 K) L) as (_ & _ & Lo). destruct (co_heard _ _ _ (proj1 K) _ _ L) as (z & Z & _). pose proof (supplied_sid _ _ _ S _ I ltac:(rewrite Ed; apply stream_mod)) as Nu.
    destruct (supplied_ends _ _ _ S _ I Fd Nu) as (ps' & P' & E'). destruct (script_request _ _ _ P') as (_ & Nt & _). rewrite Ed, stream_div in Nt. assert (ps' = ps) as -> by congruence. rewrite Ed, Z in E'.
    rewrite <- (proj1 (se_lanes _ Sd _ _ L)) in Sa. pose proof (early_head _ _ _ _ _ _ _ _ _ _ Lo (he_trace _ _ _ _ _ _ (co_in _ _ _ (proj1 K))) O E' Sa Hh) as X. destruct Op_ as [Y1 Y2]. rewrite Y1 in X. injection X as X. congruence. }
  destruct Wl as (Wl & Ev & Sx). destruct (Hd Wl Ev Sx) as [H1 H2]. rewrite H1 in *. rewrite <- Nm. cbv zeta. exists i.
  assert (b = body_of (meant ps)) as <-.
  { destruct A5 as [(C & _)|(_ & _ & B & _)]; [destruct Op_; congruence|]. rewrite (B _ eq_refl). exact H2. }
  auto.
Qed.

(** ** Every response is taken *)
(** No GOAWAY comes from a peer of the family. *)
Lemma supplied_uncut es acts c server msgs : base es acts c -> supplied server msgs es -> peer_cut c = None.
Proof.
  intros K S. unfold peer_cut. destruct (d_st (c_door c)) as [|p [n|] m] eqn:D; try reflexivity. destruct (RefH3Door.settled _ _ _ _ _ _ (co_door _ _ _ K) D) as (id & rest & I & T & Dr).
  pose proof (dr_numbers _ _ _ (co_door _ _ _ K) _ _ I) as Nu. destruct (supplied_heard _ _ _ S id) as [E|[(ps & P & _)|(y & G & Sy)]]; [rewrite E in T; discriminate|destruct (uni_request _ _ Nu (proj1 (script_request _ _ _ P)))|].
  destruct (greeting_typed _ _ _ _ _ _ G Sy T) as [(_ & _ & X)|[(X & _)|(ty & X)]]; try discriminate. destruct (settings_drunk _ _ _ _ X Dr) as [[Y _]|[(q & Y) _]]; discriminate.
Qed.
Theorem client_done c0 t c msgs : opened3 c0 -> c_server c0 = false -> script_ok c0 msgs = true -> runs3 c0 t c -> supplied false msgs (events3 t) -> t <> [] ->
  (forall k, k < length msgs -> exists d, In (H3Came d) (events3 t) /\ r3_sid d = stream_of k /\ r3_fin d = true) ->
  c_life c = Finished3 /\ forall k j ps, nth_error (c_jobs c0) k = Some j -> nth_error msgs k = Some ps ->
    exists i h bs tr st, RefH3Message.settled (scan (Reply (job_method j)) (meant ps)) = Some (i,h,bs,tr) /\ replies h = Some st /\ In (stream_of k,Answered3 st (concat bs)) (outcomes c).
Proof.
  intros Op Sv Ok R S Ne All. pose proof S as S'. rewrite <- Sv in S'.
  assert (Jobs : forall k ps, nth_error msgs k = Some ps -> exists j, nth_error (c_jobs c0) k = Some j /\ reply_fine (job_method j) ps = true) by (intros k ps; exact (script_reply c0 msgs k ps Ok Sv)).
  assert (Len : length msgs = length (c_jobs c0)) by (unfold script_ok in Ok; rewrite Sv in Ok; apply andb_true_iff in Ok as [L _]; now apply Nat.eqb_eq).
  assert (Ways : c_server c = false /\ c_jobs c = c_jobs c0).
  { destruct (proj1 (h3_run _ _ _ Op R)) as [[E _]|(es & acts & c1 & [_ _ (A & _ & B & _) E _ _])]; rewrite E; [auto|]. split; [exact (eq_trans A Sv)|exact B]. }
  destruct Ways as [Sc Jb]. pose proof (alive_tidy _ _ _ Op R) as [Fin _].
  assert (Dirs : forall es acts, core es acts (count c) c -> forall k j, nth_error (c_jobs c) k = Some j -> exists l, lane_of (m_lanes (c_in c)) (stream_of k) = Some l /\ l_dir l = Reply (job_method j)).
  { intros es acts [_ Sd] k j Nj. unfold side in Sd. rewrite Sc in Sd. destruct (as_jobs _ _ _ Sd k j) as (l & _ & L & D & _); [unfold count; apply nth_error_Some; congruence|exact Nj|eauto]. }
  assert (Sou : exists t1 t2, t = t1 ++ t2 /\ sound (events3 t1) (acts3 t1) c /\ c_life c = Finished3).
  { destruct (supported_lives _ _ _ _ Op Ok R S') as [[-> _]|[[So Rn]|[(_ & So & Fi)|(_ & Fi & t1 & t2 & E & So & _)]]]; [now destruct Ne| |exists t,[]; rewrite app_nil_r; auto|eauto].
    exfalso. pose proof (so_core _ _ _ So) as K. pose proof (so_life _ _ _ So) as Lf. unfold lifeful in Lf. rewrite Sc, Rn in Lf. enough (all_got c = true) by (rewrite H in Lf; discriminate).
    unfold all_got. apply forallb_forall. intros id I. unfold lane_ids in I. pose proof (proj2 K) as Sd. unfold side in Sd. rewrite Sc in Sd.
    destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|now apply lane_out in L]. destruct (as_only _ _ _ Sd id l (or_introl L)) as (k & Lk & _ & ->).
    destruct (nth_error msgs k) as [ps|] eqn:Nk; [|apply nth_error_None in Nk; unfold count in Lk; rewrite Jb in Lk; lia]. destruct (Jobs _ _ Nk) as (j & Nj & Fr). destruct (reply_scan _ _ Fr) as [O Sa].
    destruct (All k) as (d & Id & Ed & Fd); [apply nth_error_Some; congruence|]. rewrite <- Jb in Nj.
    destruct (arrived _ _ _ _ _ _ _ (Reply (job_method j)) Op Ok R S' So Rn Nk Id Ed Fd O Sa) as (l' & L' & W); [intros x X; destruct (Dirs _ _ K _ _ Nj) as (y & Y & D); congruence|]. assert (l' = l) as -> by congruence.
    destruct W as [Q|(W & _)]; [exact (as_quit _ _ _ Sd _ _ L Q)|]. pose proof (content_done _ _ _ _ K (so_content _ _ _ So) _ _ L) as Up. rewrite Sc in Up. apply Up. now left. }
  destruct Sou as (t1 & t2 & Et & So & Fi). split; [exact Fi|]. intros k j ps Nj Nk. destruct (Jobs _ _ Nk) as (j' & Nj' & Fr). assert (j' = j) as -> by congruence. rewrite <- Jb in Nj. destruct (reply_scan _ _ Fr) as [O (s & Sa)].
  pose proof (so_core _ _ _ So) as K. pose proof (proj2 K) as Sd. unfold side in Sd. rewrite Sc in Sd. destruct (Dirs _ _ K _ _ Nj) as (l & L & D).
  assert (Q : reply_ok (job_method j) (meant ps) = true) by (unfold reply_fine in Fr; now apply andb_true_iff in Fr).
  assert (T : exists i h bs tr, RefH3Message.settled (scan (Reply (job_method j)) (meant ps)) = Some (i,h,bs,tr)).
  { unfold reply_ok in Q. destruct (RefH3Message.settled _) as [[[[i h] bs] tr]|]; [|discriminate]. eauto 6. }
  destruct T as (i & h & bs & tr & T). destruct (reply_status _ _ _ _ _ _ T Q) as (st & Rs). exists i,h,bs,tr,st. split; [exact T|]. split; [exact Rs|].
  assert (Ev1 : events3 t = events3 t1 ++ events3 t2) by (rewrite Et; unfold events3; now rewrite map_app).
  assert (S1 : supplied false msgs (events3 t1)) by (rewrite Ev1 in S; exact (supplied_front _ _ _ _ S)).
  assert (Only : forall x, In (stream_of k,x) (c_got c) -> x = Answered3 st (concat bs)).
  { intros x X. destruct (as_got _ _ _ Sd _ _ X) as (l' & L' & Ri). assert (l' = l) as -> by congruence.
    assert (Wh : whole l = true -> outcome_of (job_method j) l = Answered3 st (concat bs)).
    { intros W. destruct (whole_flat _ W) as (_ & _ & Qu & Fl). destruct (Fin _ _ L Fl) as (es1 & d1 & es2 & Ev & E1 & F1 & Hd). rewrite Ev in S. change (H3Came d1 :: es2) with ([H3Came d1] ++ es2) in S. rewrite app_assoc in S. apply supplied_front in S.
      destruct (supplied_ends _ _ _ S d1 (in_or_app _ _ _ (or_intror (in_eq _ _))) F1) as (ps' & P' & E'); [rewrite E1; exact (proj1 (in_lane _ _ _ _ _ (proj1 K) L))|]. rewrite E1 in *. destruct (script_request _ _ _ P') as (_ & Nt & _). rewrite stream_div in Nt. assert (ps' = ps) as -> by congruence.
      rewrite E' in Hd. rewrite <- D in Sa. destruct (read_whole _ _ _ _ _ _ _ _ K (so_still _ _ _ So) L Fl Qu (eq_sym Hd) O Sa) as (_ & Ev' & Ph). rewrite D in Sa. rewrite <- Ph in Sa. unfold outcome_of. rewrite Ev', Q.
      rewrite <- Ev' in Sa, T. destruct (settled_head _ _ _ _ _ _ Sa T) as [H1 H2]. rewrite H1, Rs, H2. reflexivity. }
    destruct x as [st' b'|code| | | |]; cbn [outcome_right] in Ri.
    - destruct Ri as (W & m & Dm & ->). rewrite D in Dm. injection Dm as <-. exact (Wh W).
    - destruct Ri as [_ Ri]. destruct (supplied_events _ _ _ S1 _ Ri) as [Y|(q & Y)]; discriminate.
    - destruct Ri as (_ & n & P & _). rewrite (supplied_uncut _ _ _ _ _ (proj1 K) S1) in P. discriminate.
    - destruct Ri as (W & m & Dm & ->). rewrite D in Dm. injection Dm as <-. exact (Wh W).
    - destruct Ri.
    - destruct Ri as [_ Ri]. destruct (supplied_events _ _ _ S1 _ Ri) as [Y|(q & Y)]; discriminate. }
  assert (G : got c (stream_of k) = true).
  { pose proof (so_life _ _ _ So) as Lf. unfold lifeful in Lf. rewrite Sc, Fi in Lf. destruct (all_got c) eqn:G; [|discriminate]. unfold all_got in G. rewrite forallb_forall in G. apply G. unfold lane_ids. destruct (lane_in _ _ _ L) as [I <-]. now apply in_map. }
  unfold outcomes. apply in_map_iff. exists (stream_of k). split.
  - f_equal. destruct (find _ (c_got c)) as [[a x]|] eqn:F.
    + apply find_some in F as [F1 F2]. cbn [fst] in F2. apply Nat.eqb_eq in F2. subst a. exact (Only _ F1).
    + unfold got in G. apply existsb_exists in G as (y & Y1 & Y2). pose proof (find_none _ _ F _ Y1) as X. cbv beta in X. congruence.
  - apply in_map_iff. exists (k,j). split; [reflexivity|]. clear -Nj. change k with (0 + k) at 1. revert k Nj. generalize 0. induction (c_jobs c) as [|x l IH]; intros n [|k] Nj; try discriminate; cbn [length seq combine].
    + injection Nj as ->. rewrite Nat.add_0_r. now left.
    + right. replace (n + S k) with (S n + k) by lia. now apply IH.
Qed.

(** ** The messages of the two programs belong to the family *)
Definition message_parts fs b := P_fields fs :: map P_data (pieces b).
Definition note_parts (i : list (list field)) := map P_fields i.
Lemma message_written fs b : written (message_parts fs b) = put_message fs b /\ meant (message_parts fs b) = says fs b.
Proof.
  unfold message_parts, written, meant, put_message, put_content, says. cbn [flat_map map put_part part_event]. rewrite flat_map_concat_map, !map_map, <- flat_map_concat_map. split; reflexivity.
Qed.
Lemma notes_written i : written (note_parts i) = put_notes i /\ meant (note_parts i) = map Headers i.
Proof. unfold note_parts, written, meant, put_notes. rewrite flat_map_concat_map, !map_map, <- flat_map_concat_map. split; reflexivity. Qed.
Lemma message_fine fs b : fits fs = true -> forallb part_ok (message_parts fs b) = true.
Proof.
  intros F. unfold message_parts. cbn [forallb part_ok]. rewrite F. apply forallb_forall. intros p I. apply in_map_iff in I as (x & <- & I). cbn [part_ok].
  pose proof (chop_short (length b) b (le_n _)) as S. rewrite Forall_forall in S. apply Nat.ltb_lt, (S _ I).
Qed.
Theorem job_supported name j : job3_ok name j = true -> ask_fine (message_parts (ask3 name j) (job_body j)) = true /\ written (message_parts (ask3 name j) (job_body j)) = put_message (ask3 name j) (job_body j).
Proof.
  intros J. destruct (job_sent _ _ J) as (F & Q & _). destruct (message_written (ask3 name j) (job_body j)) as [W M]. split; [|exact W]. unfold ask_fine. rewrite M, (message_fine _ _ F). change (opening (says (ask3 name j) (job_body j))) with (ask3 name j).
  assert (E : method3 (ask3 name j) = job_method j) by (destruct j as [[m p] b]; unfold ask3; destruct (_ || _); reflexivity). rewrite E, Q. destruct j as [[m p] b]. unfold willing. apply orb_true_iff. right. unfold ask3. destruct (_ || _); reflexivity.
Qed.
Theorem reply_supported m r i : fitting3 m r -> fits (RefH2App.section_of r) = true -> m <> s_CONNECT -> (i = [] \/ i = [RefH2App.go_ahead]) ->
  reply_fine m (note_parts i ++ message_parts (RefH2App.section_of r) (rsp_body r)) = true /\ written (note_parts i ++ message_parts (RefH2App.section_of r) (rsp_body r)) = put_notes i ++ put_message (RefH2App.section_of r) (rsp_body r).
Proof.
  intros F Fi N I. destruct (message_written (RefH2App.section_of r) (rsp_body r)) as [W M]. destruct (notes_written i) as [W' M']. split; [|unfold written; rewrite flat_map_app; fold (written (note_parts i)); fold (written (message_parts (RefH2App.section_of r) (rsp_body r))); now rewrite W, W'].
  unfold reply_fine. rewrite forallb_app, (message_fine _ _ Fi), andb_true_r. apply andb_true_iff. split; [destruct I as [-> | ->]; vm_compute; reflexivity|].
  unfold meant. rewrite map_app. fold (meant (note_parts i)) (meant (message_parts (RefH2App.section_of r) (rsp_body r))). rewrite M, M'. apply fitting_reply; [exact F|exact N|now apply infos].
Qed.
(** The family has more in it: a request in two DATA frames, one of them
    empty, with a reserved frame type (RFC 9114 §7.2.8) before, between
    and after them. *)
(** So the family holds what the two programs write to each other. The
    server's answer to a job of the client meets the premises of
    [reply_supported], whatever content goes with it; such a job is never a
    CONNECT. Answers to CONNECT, which other clients may ask for, are not
    claimed to be in the family. *)
Theorem answer_supported here name j b i : job3_ok name j = true -> (i = [] \/ i = [RefH2App.go_ahead]) -> let r := decide3 here (ask3 name j) b in
  let ps := note_parts i ++ message_parts (RefH2App.section_of r) (rsp_body r) in
  reply_fine (job_method j) ps = true /\ written ps = put_notes i ++ put_message (RefH2App.section_of r) (rsp_body r).
Proof.
  intros J I r ps. assert (M : field_values (HFUri.B ":method") (ask3 name j) = [job_method j]) by (destruct j as [[m p] c]; unfold ask3; destruct (_ || _); reflexivity).
  apply reply_supported; [exact (proj1 (decided3 here _ b _ M))|exact (answer_fits here _ b _ M)|exact (proj1 (request_finished _ _ (proj1 (proj2 (job_sent _ _ J)))))|exact I].
Qed.
Example wider : ask_fine [P_other 33 [x00]; P_fields [(HFUri.B ":method",HFUri.B "POST");(HFUri.B ":scheme",https);(HFUri.B ":authority",HFUri.B "a.example");(HFUri.B ":path",HFUri.B "/")]; P_data []; P_other 64 []; P_data (HFUri.B "ab"); P_other 95 (HFUri.B "xyz")] = true.
Proof. vm_compute. reflexivity. Qed.
