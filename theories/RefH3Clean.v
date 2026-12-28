(** What the layer with the dynamic table passes on is not refused.

    The controller inside reads the request streams a second time, as the
    layer has written them ([RefH3Dynamic.retell]). It must not find fault
    with them: a flaw would be this program's own doing, and the peer
    would be blamed for it. [told_clean] excludes that for any messages
    whose sections and pieces of content are shorter than 2^62 octets, the
    bound of QUIC on what a frame can hold. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Support RefH3Conform RefH3Acts RefH3Dynamic.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).

(** ** The messages, as they are passed on *)
Local Opaque Nat.mul.
Definition short_enough (b : bytes) := length b <? 64 * top.
Definition clean e := match e with
  | Headers h => forallb (fun f => short_enough (fst f) && short_enough (snd f)) h && short_enough (block_of h)
  | Data b => short_enough b
  | _ => true end.
Lemma short_small b : short_enough b = true -> small (N.of_nat (length b)).
Proof.
  unfold short_enough, small. rewrite Nat.ltb_lt. intros L. assert (E : N.of_nat (64 * top) = (2 ^ 62)%N) by (rewrite Nat2N.inj_mul; unfold top; rewrite Nat2N.inj_pow; vm_compute; reflexivity). set (k := 64 * top) in *. clearbody k. lia.
Qed.
Lemma short_tame f : short_enough (fst f) && short_enough (snd f) = true -> tame (plain_line f).
Proof.
  rewrite andb_true_iff. intros [A B]. unfold plain_line. destruct (static_row f) as [i|] eqn:E.
  - clear A B. apply static_right in E as [_ E]. cbn [tame]. unfold small. lia.
  - destruct f as [n v]. cbn [tame fst snd] in *. split; now apply short_small.
Qed.
Definition loud p := match p with P_fields fs => retell (Headers fs) | P_data b => retell (Data b) | P_other _ _ => [] end.
Definition loud_ok p := match p with P_fields fs => clean (Headers fs) | P_data b => clean (Data b) | P_other _ _ => false end.
Lemma loud_back p r : loud_ok p = true -> read_one Open (loud p ++ r) = Next (part_frame p) r.
Proof.
  destruct p as [fs|b|ty pl]; cbn [loud_ok loud part_frame clean]; [rewrite andb_true_iff; intros [_ L]|intros L|discriminate]; unfold short_enough in L; rewrite Nat.ltb_lt in L.
  - exact (retell_back Open (Headers fs) r L).
  - exact (retell_back Open (Data b) r L).
Qed.
Lemma loud_section t id fs : loud_ok (P_fields fs) = true -> parse_section lim t id (block_of fs) = Some (plain_section id fs).
Proof.
  cbn [loud_ok clean]. rewrite andb_true_iff, forallb_forall. intros [T _]. apply plain_back. apply Forall_map, Forall_forall. intros f I. exact (short_tame _ (T _ I)).
Qed.
(** Frames that say nothing are left out. *)
Definition parts_of es := flat_map (fun e => match e with Headers h => [P_fields h] | Data b => [P_data b] | _ => [] end) es.
Lemma parts_loud es : flat_map loud (parts_of es) = flat_map retell es.
Proof. induction es as [|e es IH]; [reflexivity|]. unfold parts_of in *. cbn [flat_map]. rewrite flat_map_app, IH. f_equal. destruct e; try reflexivity; apply app_nil_r. Qed.
Lemma parts_fine es : forallb clean es = true -> forallb loud_ok (parts_of es) = true.
Proof. induction es as [|e es IH]; [reflexivity|]. cbn [forallb]. rewrite andb_true_iff. intros [A B]. unfold parts_of in *. cbn [flat_map]. rewrite forallb_app, (IH B), andb_true_r. destruct e; try reflexivity; cbn [forallb loud_ok]; now rewrite A. Qed.
(** Only what a lane can hold: no promise and nothing out of place. *)
Definition plain_event e := match e with Headers _ | Data _ | Unknown => true | _ => false end.
Lemma parts_meant d es : forallb plain_event es = true -> forall p, consume d p (meant (parts_of es)) = consume d p es.
Proof.
  induction es as [|e es IH]; [reflexivity|]. cbn [forallb]. rewrite andb_true_iff. intros [A B] p. unfold parts_of, meant in *. cbn [flat_map]. rewrite map_app, resume. destruct e; try discriminate; cbn [map part_event consume app step]; try (now rewrite IH).
  - destruct (match p with Content _ _ _ => _ | _ => _ end); [now rewrite IH|reflexivity].
  - destruct (match p with Await _ => _ | _ => _ end); [now rewrite IH|reflexivity].
Qed.
(** The events of a lane are such. *)
Lemma tells_plain id xs fs es its : tells id xs fs es its -> forallb plain_event es = true.
Proof. induction 1; [reflexivity|..]; rewrite forallb_app, IHtells; reflexivity. Qed.

(** ** The controller's reading *)
(** Which way a request stream goes. *)
Definition way_in c id dir := if c_server c then dir = Request else exists j, nth_error (c_jobs c) (id / 4) = Some j /\ dir = Reply (job_method j).
Definition nourished c es id := exists evs, heard es id = flat_map retell evs /\ forallb clean evs = true /\ forallb plain_event evs = true /\ forall dir, way_in c id dir -> exists p, scan dir evs = Some p.
Lemma lane_way es acts n c id l : core es acts n c -> lane_of (m_lanes (c_in c)) id = Some l -> way_in c id (l_dir l).
Proof.
  intros [_ S] L. unfold way_in, side in *. destruct (c_server c) eqn:Sv; [exact (proj1 (se_lanes _ S _ _ L))|]. destruct (asking_dir _ _ _ _ _ S L) as (k & j & _ & -> & N & D). exists j. split; [|exact D].
  replace (stream_of k / 4) with k; [exact N|]. apply Nat.div_unique with 0; [lia|]. unfold stream_of, HFH3Transport.number, residue. lia.
Qed.
Theorem told_clean c0 t c e w : opened3 c0 -> alive c0 t c -> (forall id, req id -> nourished c (events3 t ++ [e]) id) -> stopped c e w -> forall id f, w <> Flawed id f.
Proof.
  intros Op A N S id f ->. pose proof (stops_grounded _ _ _ _ _ Op A S) as G. cbn [ground] in G.
  destruct A as [[_ ->]|(So & R & _)]; [unfold stopped in S; rewrite (proj1 (opened_fresh _ Op)) in S; destruct S; discriminate|].
  pose proof (so_core _ _ _ So) as Co. pose proof (proj1 Co) as Ba.
  revert G. apply (flawless_by loud loud_ok loud_back loud_section). intros j J. destruct (N j J) as (evs & H & C & Pl & Sc). exists (parts_of evs),[]. rewrite app_nil_r, parts_loud. split; [now apply parts_fine|]. split; [exact H|].
  assert (Sc' : forall dir, way_in c j dir -> exists s, scan dir (meant (parts_of evs)) = Some s) by (intros dir D; unfold scan; rewrite (parts_meant _ _ Pl); exact (Sc _ D)).
  intros x fin dir [P1 P2]. split; [|apply Sc'; destruct P2 as [(x' & fin' & l & L & _ & _ & <- & _)|[Sv ->]]; [exact (lane_way _ _ _ _ _ _ Co L)|unfold way_in; now rewrite Sv]].
  intros F. destruct (P1 F) as [(l & L & Sn & Fi & _ & Q)|(Hx & _)]; [|exists (parts_of evs),[]; rewrite app_nil_r, parts_loud; split; [reflexivity|congruence]].
  (* a lane that has ended and has been read *)
  pose proof L as L'. apply lane_in in L' as [I Il]. pose proof (so_still _ _ _ So) as St. unfold stillness in St. rewrite Forall_forall in St. specialize (St _ I).
  destruct (in_lane _ _ _ _ _ Ba L) as (_ & _ & Lo). destruct (co_heard _ _ _ Ba _ _ L) as (z & Z & _). pose proof (he_trace _ _ _ _ _ _ (co_in _ _ _ Ba)) as Tr.
  assert (E : l_seen l ++ (z ++ heard1 j e) = flat_map loud (parts_of evs)) by (rewrite parts_loud, <- H, heard_snoc, Z, app_assoc; reflexivity). pose proof (parts_fine _ C) as Ok.
  assert (Hn : l_halt l = None).
  { destruct (l_halt l) as [s|] eqn:Hs; [|reflexivity]. destruct (halted_plain_by loud loud_ok loud_back loud_section _ _ _ _ _ _ _ _ _ _ Lo Tr Hs Ok E eq_refl) as (? & fs & ? & _ & _ & -> & _). unfold chew1 in St. rewrite Q, Hs, any_decoded in St. destruct (step _ _ _); discriminate. }
  destruct (lane_events_by loud loud_ok loud_back loud_section _ _ _ _ _ _ _ _ Lo Tr Hn Ok E) as (a & b & E1 & _ & E2). exists a,b. split; [exact E1|].
  assert (Rs : l_rest l = []).
  { unfold chew1 in St. rewrite Q, Hn, Fi in St. destruct (read_one Fin (l_rest l)) as [p| | | |fr r] eqn:Rd; try discriminate.
    - unfold read_one in Rd. destruct (envelope _) as [[? ?]|]; [destruct (decode _); discriminate|]. now destruct (l_rest l).
    - unfold read_one in Rd. destruct (envelope _) as [[? ?]|]; [destruct (decode _); discriminate|]. now destruct (l_rest l).
    - unfold read_one in Rd. destruct (envelope _) as [[? ?]|]; [destruct (decode _); discriminate|]. now destruct (l_rest l).
    - exfalso. destruct (placement _ _ _); [|discriminate]. destruct fr; unfold tell in St; repeat match type of St with context [match ?x with _ => _ end] => destruct x end; discriminate. }
  rewrite Rs in E2. rewrite <- Sn. rewrite E1, flat_map_app, <- E2 in E. cbn [app] in E. now apply app_inv_tail in E.
Qed.
