(** * FS-VI-C, FS117, FS118, FS124, FS125 (file FS23Nine): the formal
      candidate of SD 2.3

    One entry for the three versions, direct or through an intermediary.

    Transactions and when an octet belongs to one:
    - HTTP/1.1: the request by its place on the connection; as in SD 2.2,
      when the response is made.  Nothing is changed;
    - HTTP/2, HTTP/3: a request of the client ([TReq], as in SD 2.2, when
      the response is made), or a request that the server promised ([TPush],
      when an octet of the response is used: [RUse]).

    - [engine23_of], [side23_of]: the executions and what is read off them;
      [lawful23_of], [lawful23s_of], [wider23_of];
    - [Viol23_of], [Open23_of], [Safe23_of]: one connection, [one_same]:
      for an execution of SD 2.2 the verdict of SD 2.2.  With pushes, a safe
      one may be relied on if the identifiers are clear ([FS23Trust]);
    - [Sd23_desync], [sd23_exact], [sd23_is], [sd23_source], [sd23_more],
      [sd23_stays]: the nine pairs;
    - [Sd23_viol], [Sd23_pending], [Sd23_quiet]: a desync; none, but some end
      is open; neither.  [sd23_kept]: for every execution of SD 2.2 through
      an intermediary ([Keeps_of]) the three are those of SD 2.2;
    - [Plain_of], [Covered]: no promise and no promised response on any of
      the connections.  [Sd23_safe] is [Sd23_quiet] of an execution that is
      [Covered].  [sd23_back]: and such an execution is one of SD 2.2, with
      the same verdict.  So a theorem on all executions of SD 2.2 is one on
      all that are [Covered] ([transfer]), and on no other;
    - [no_blind_draw2], [no_blind_draw3]: when an intermediary draws an octet
      of a promised response, the promise is there, or the octet was wrongly
      used before.  Any other early drawing is no execution here, and nothing
      is said of it.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXInst HFXOctets QARead QABound HFH2Control HFXH2Free TRHop TRCommon TROrigin TRGate TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks FSEnd FSEnd21 FSCandSide FSCandState FSJoin FSJoinState FSJoinAsk FSJoinGap FSH3Side FSFinal FSFinalNine FS23Move FS23H2 FS23H2Old FSH3Push FSH3Push23 FSH3PushOld FS23Narrow FS23Kept.
From FvHttp Require TRMade1 TRMade2 TRMade3 FSPush23.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation Given := FSPush23.Given.

(** ** The three versions *)
Section Three.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation E0 := (engine_of r cc sc).
Definition engine23_of (v : version) : engine := match v with Http1 => engine1 r cc sc | Http2 => engine2p | Http3 => engine3p end.
Local Abbreviation E := engine23_of.
Definition side23_of (v : version) : list (g_ev (E v)) -> side (g_L (E v)) (g_X (E v)) := match v with Http1 => side22 r cc sc | Http2 => side2p | Http3 => side23 RUse end.
Theorem lawful23_of v : Lawful (E v).
Proof. destruct v; [exact (lawful1 _ _ _ So)|exact lawful2p|exact lawful3p]. Qed.
Theorem lawful23s_of v : Lawful (with_side (E v) (side23_of v)).
Proof. destruct v; [exact (lawful22 _ _ _ So)|exact lawful2p|exact lawful3s]. Qed.
Theorem wider23_of v : Wider (E v) (side23_of v).
Proof.
  destruct v; [exact (wider_of r cc sc Http1)| |exact wider3p]. constructor; cbn [engine23_of engine2p side23_of g_side g_run]; [auto|auto|auto|reflexivity|auto|auto|exact few2p].
Qed.
(** What is not settled. *)
Definition Open23_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => Unsettled (TRMade1.conn t) | Http2 => Open2 | Http3 => Open23 end.
Definition Viol23_of (v : version) (t : list (g_ev (E v))) : Prop := Desync_on (side23_of v t).
Definition Safe23_of (v : version) (t : list (g_ev (E v))) : Prop := ~ Viol23_of v t /\ ~ Open23_of v t.
Theorem direct_stays v t t' : g_run (E v) (t ++ t') -> g_good (E v) (t ++ t') -> Viol23_of v t -> Viol23_of v (t ++ t').
Proof.
  intros R G. pose proof (lawful23s_of v) as L. pose proof (lawful23_of v) as L0. exact (side_stays _ _ (g_grows _ L _ _ R) (g_fair _ L _ (g_front _ L0 _ _ R) (g_good_front _ L0 _ _ G)) (g_fair _ L _ R G) (g_desync_stays _ L _ _ R G)).
Qed.

(** *** Next to SD 2.2 *)
(** For which executions of SD 2.2. *)
Definition Keeps_of (v : version) : list (g_ev (E0 v)) -> Prop := match v with Http3 => Bare3 | _ => fun _ => True end.
Definition moves_of (v : version) : Moves (E0 v) (E v) (sideF_of r cc sc v) (side23_of v) (Keeps_of v) := match v with Http1 => moves_id (engine1 r cc sc) (side22 r cc sc) | Http2 => moves2 | Http3 => moves3 end.
Definition into (v : version) (t : list (g_ev (E0 v))) : list (g_ev (E v)) := map (mv _ _ _ _ _ (moves_of v)) t.
Lemma into_open v t : g_run (E0 v) t -> Keeps_of v t -> g_good (E0 v) t -> (Open23_of v (into v t) <-> Unsettled_of v r cc sc t).
Proof.
  destruct v; cbn.
  - unfold into. cbn. now rewrite map_id.
  - intros _ _ _. exact (up_open t).
  - intros (s & W) U G. exact (old_open _ _ W U).
Qed.
Theorem one_same v t : g_run (E0 v) t -> Keeps_of v t -> g_good (E0 v) t -> g_run (E v) (into v t) /\ g_good (E v) (into v t) /\ (Viol23_of v (into v t) <-> Desync_on (sideF_of r cc sc v t)) /\ (Open23_of v (into v t) <-> Unsettled_of v r cc sc t).
Proof.
  intros R K G. split; [exact (mv_run _ _ _ _ _ (moves_of v) t R K)|]. split; [exact (mv_good _ _ _ _ _ (moves_of v) t R K G)|]. split; [exact (mv_viol _ _ _ _ _ (moves_of v) t R K G)|exact (into_open v t R K G)].
Qed.
(** Nothing is promised, and no response is of a promise. *)
Definition Plain_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun _ => True | Http2 => Bare2 | Http3 => Bare3p end.
Definition backs_of (v : version) : Moves (E v) (E0 v) (side23_of v) (sideF_of r cc sc v) (Plain_of v) := match v with Http1 => moves_id (engine1 r cc sc) (side22 r cc sc) | Http2 => moves2_back | Http3 => moves3_back end.
Definition outof (v : version) (t : list (g_ev (E v))) : list (g_ev (E0 v)) := map (mv _ _ _ _ _ (backs_of v)) t.
Lemma outof_keeps v t : g_run (E v) t -> Plain_of v t -> Keeps_of v (outof v t) /\ into v (outof v t) = t.
Proof.
  destruct v; cbn.
  - intros _ _. split; [exact I|]. unfold into, outof. cbn. now rewrite !map_id.
  - intros _ (_ & B & C). split; [exact I|]. exact (down_up _ B C).
  - intros (s & R) B. destruct (down3_old _ _ R B) as [Eo En]. split; [|exact En]. unfold outof. cbn [backs_of moves3_back moves_back mv]. unfold Bare3. change (Bare_uni (TRMade3.conn (map down3 t))). rewrite Eo, old_conn. exact (proj1 (proj2 B)).
Qed.
Lemma outof_open v t : g_run (E v) t -> g_good (E v) t -> Plain_of v t -> (Unsettled_of v r cc sc (outof v t) <-> Open23_of v t).
Proof.
  intros R G P. destruct (outof_keeps v t R P) as [K Eq]. rewrite <- Eq at 2. symmetry. apply into_open; [exact (mv_run _ _ _ _ _ (backs_of v) t R P)|exact K|exact (mv_good _ _ _ _ _ (backs_of v) t R P G)].
Qed.
End Three.

(** ** The nine pairs *)
Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine23_of rd cd sd vd).
Local Abbreviation B := (engine23_of ru cu su vu).
Local Abbreviation sA := (side23_of rd cd sd vd).
Local Abbreviation sB := (side23_of ru cu su vu).
Local Abbreviation La := (lawful23_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful23_of ru cu su Su vu).
Local Abbreviation La2 := (lawful23s_of rd cd sd Sd vd).
Local Abbreviation Lb2 := (lawful23s_of ru cu su Su vu).
Local Abbreviation Wa := (wider23_of rd cd sd vd).
Local Abbreviation A0 := (engine_of rd cd sd vd).
Local Abbreviation B0 := (engine_of ru cu su vu).
Local Abbreviation Ma := (moves_of rd cd sd vd).
Local Abbreviation Mb := (moves_of ru cu su vu).
Local Abbreviation Na := (backs_of rd cd sd vd).
Local Abbreviation Nb := (backs_of ru cu su vu).
Definition Sd23_facts : list (jev A B) -> _ := FL_facts A B sA sB.
Definition Sd23_desync : list (jev A B) -> Prop := FL_desync A B sA sB.
Theorem sd23_exact t : JRun A B t -> Goods A B t -> (Core (Sd23_facts t) <-> ~ Sd23_desync t).
Proof. exact (finalg_exact _ _ _ _ La Lb La2 Lb2 Wa t). Qed.
Theorem sd23_is t : JRun A B t -> Goods A B t -> (Sd23_desync t <-> Desync_on (sA (dn A B t)) \/ (exists c, Desync_on (sB (ups A B c t))) \/
  Misdrawn (sA (dn A B t)) (fun c => sB (ups A B c t)) (snt_ A B t) (drew_ A B t) \/ exists c j, Early A B sA sB t c j).
Proof. exact (finalg_is _ _ _ _ La Lb La2 Lb2 Wa t). Qed.
Theorem sd23_source t x p n : JRun A B t -> Goods A B t -> On_record A B t -> ~ Sd23_desync t -> s_takes (sA (dn A B t)) x p n -> exists l, Rec_of A B t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (sB (ups A B c t)) y p' q' /\ s_deeds (sB (ups A B c t)) (Asked q' j) /\ Is_asked (g_side B (ups A B c t)) j /\ snt_ A B t c j (ClientRequest n).
Proof. exact (finalg_source _ _ _ _ La Lb La2 Lb2 Wa t x p n). Qed.
Theorem sd23_more t t' : JRun A B (t ++ t') -> forall f, Sd23_facts t f -> Sd23_facts (t ++ t') f.
Proof. exact (finalg_more _ _ _ _ La Lb La2 Lb2 t t'). Qed.
Theorem sd23_stays t t' : JRun A B (t ++ t') -> Goods A B (t ++ t') -> Sd23_desync t -> Sd23_desync (t ++ t').
Proof. exact (finalg_stays _ _ _ _ La Lb La2 Lb2 Wa t t'). Qed.
Theorem sd23_all m : (forall m1 m2, m = m1 ++ m2 -> g_base_run A (bdn A B m1) /\ forall c, g_base_run B (bups A B c m1)) -> exists t, JRun A B t /\ g_conn A (dn A B t) = bdn A B m /\ forall c, g_conn B (ups A B c t) = bups A B c m.
Proof. exact (link_all _ _ La Lb m). Qed.

(** *** Three states *)
Definition Sd23_open (t : list (jev A B)) : Prop := Open23_of rd cd sd vd (dn A B t) \/ exists c, Open23_of ru cu su vu (ups A B c t).
Definition Sd23_viol : list (jev A B) -> Prop := Sd23_desync.
Definition Sd23_pending (t : list (jev A B)) : Prop := ~ Sd23_viol t /\ Sd23_open t.
Definition Sd23_quiet (t : list (jev A B)) : Prop := ~ Sd23_viol t /\ ~ Sd23_open t.
Theorem sd23_apart t : ~ (Sd23_viol t /\ Sd23_pending t) /\ ~ (Sd23_viol t /\ Sd23_quiet t) /\ ~ (Sd23_pending t /\ Sd23_quiet t).
Proof. unfold Sd23_pending, Sd23_quiet. tauto. Qed.
Theorem sd23_some t : ~ ~ (Sd23_viol t \/ Sd23_pending t \/ Sd23_quiet t).
Proof. unfold Sd23_pending, Sd23_quiet. tauto. Qed.

(** *** What SD 2.2 has, through an intermediary *)
Definition Keeps (t : list (jev A0 B0)) : Prop := Keeps_of rd cd sd vd (dn A0 B0 t) /\ forall c, Keeps_of ru cu su vu (ups A0 B0 c t).
Definition lift23 : list (jev A0 B0) -> list (jev A B) := move A0 B0 A B _ _ _ _ _ _ Ma Mb.
Local Abbreviation Lo := (lawful_of rd cd sd Sd vd).
Local Abbreviation Lp := (lawful_of ru cu su Su vu).
Local Abbreviation Lo2 := (lawfulF_of rd cd sd Sd vd).
Local Abbreviation Lp2 := (lawfulF_of ru cu su Su vu).
Local Abbreviation Wo := (wider_of rd cd sd vd).
Theorem lift_dn t : dn A B (lift23 t) = into rd cd sd vd (dn A0 B0 t).
Proof. apply move_dn. Qed.
Theorem lift_ups c t : ups A B c (lift23 t) = into ru cu su vu (ups A0 B0 c t).
Proof. apply move_ups. Qed.
Theorem lift_run t : JRun A0 B0 t -> Keeps t -> JRun A B (lift23 t).
Proof. exact (move_run _ _ _ _ _ _ _ _ _ _ Ma Mb Lo Lp t). Qed.
Theorem lift_goods t : JRun A0 B0 t -> Keeps t -> Goods A0 B0 t -> Goods A B (lift23 t).
Proof. exact (move_goods _ _ _ _ _ _ _ _ _ _ Ma Mb Lo Lp t). Qed.
Theorem sd23_kept t : JRun A0 B0 t -> Keeps t -> Goods A0 B0 t ->
  (Sd23_viol (lift23 t) <-> Final_viol rd ru cd sd cu su vd vu t) /\ (Sd23_open (lift23 t) <-> Final_open rd ru cd sd cu su vd vu t) /\
  (Sd23_pending (lift23 t) <-> Final_pending rd ru cd sd cu su vd vu t) /\ (Sd23_quiet (lift23 t) <-> Final_safe rd ru cd sd cu su vd vu t).
Proof.
  intros R K G. assert (V : Sd23_viol (lift23 t) <-> Final_viol rd ru cd sd cu su vd vu t) by exact (move_viol _ _ _ _ _ _ _ _ _ _ Ma Mb Lo Lp Lo2 Lp2 Wo La Lb La2 Lb2 Wa t R K G).
  assert (Op : Sd23_open (lift23 t) <-> Final_open rd ru cd sd cu su vd vu t).
  { unfold Sd23_open, Final_open. rewrite lift_dn, (into_open _ _ _ _ _ (jrun_dn _ _ Lo t R) (proj1 K) (proj1 G)).
    assert (Q : (exists c, Open23_of ru cu su vu (ups A B c (lift23 t))) <-> exists c, Unsettled_of vu ru cu su (ups A0 B0 c t)) by (split; intros (c & X); exists c; [rewrite lift_ups in X|rewrite lift_ups]; apply (into_open _ _ _ _ _ (jrun_up _ _ Lp t c R) (proj2 K c) (proj2 G c)); exact X). now rewrite Q. }
  split; [exact V|]. split; [exact Op|]. unfold Sd23_pending, Sd23_quiet, Final_pending, Final_safe. rewrite V, Op. tauto.
Qed.

(** *** What is covered *)
(** The first release speaks for intermediaries between connections on which
    nothing is promised.  One that passes on a pushed response, ends it, or
    makes one of its own is not covered, whatever its execution comes to. *)
Definition Covered (t : list (jev A B)) : Prop := Plain_of rd cd sd vd (dn A B t) /\ forall c, Plain_of ru cu su vu (ups A B c t).
Definition Sd23_safe (t : list (jev A B)) : Prop := Covered t /\ Sd23_quiet t.
(** The states of an old execution are kept ([sd23_kept]).  That it may be
    called safe formally asks that it is covered besides. *)
Corollary sd23_formal_kept t : JRun A0 B0 t -> Keeps t -> Goods A0 B0 t -> (Sd23_safe (lift23 t) <-> Covered (lift23 t) /\ Final_safe rd ru cd sd cu su vd vu t).
Proof. intros R K G. destruct (sd23_kept t R K G) as (_ & _ & _ & Q). unfold Sd23_safe. now rewrite Q. Qed.
Definition drop23 : list (jev A B) -> list (jev A0 B0) := move A B A0 B0 _ _ _ _ _ _ Na Nb.
Theorem drop_dn t : dn A0 B0 (drop23 t) = outof rd cd sd vd (dn A B t).
Proof. apply move_dn. Qed.
Theorem drop_ups c t : ups A0 B0 c (drop23 t) = outof ru cu su vu (ups A B c t).
Proof. apply move_ups. Qed.
Theorem sd23_back t : JRun A B t -> Goods A B t -> Covered t -> JRun A0 B0 (drop23 t) /\ Goods A0 B0 (drop23 t) /\ Keeps (drop23 t) /\
  (Final_viol rd ru cd sd cu su vd vu (drop23 t) <-> Sd23_viol t) /\ (Final_open rd ru cd sd cu su vd vu (drop23 t) <-> Sd23_open t).
Proof.
  intros R G K. split; [exact (move_run _ _ _ _ _ _ _ _ _ _ Na Nb La Lb t R K)|]. split; [exact (move_goods _ _ _ _ _ _ _ _ _ _ Na Nb La Lb t R K G)|].
  pose proof (jrun_dn _ _ La t R) as Rd. pose proof (fun c => jrun_up _ _ Lb t c R) as Ru. split; [split; [rewrite drop_dn; exact (proj1 (outof_keeps _ _ _ _ _ Rd (proj1 K)))|intros c; rewrite drop_ups; exact (proj1 (outof_keeps _ _ _ _ _ (Ru c) (proj2 K c)))]|].
  split; [exact (move_viol _ _ _ _ _ _ _ _ _ _ Na Nb La Lb La2 Lb2 Wa Lo Lp Lo2 Lp2 Wo t R K G)|].
  unfold Sd23_open, Final_open. rewrite drop_dn, (outof_open _ _ _ _ _ Rd (proj1 G) (proj1 K)).
  assert (Q : (exists c, Unsettled_of vu ru cu su (ups A0 B0 c (drop23 t))) <-> exists c, Open23_of ru cu su vu (ups A B c t)) by (split; intros (c & X); exists c; [rewrite drop_ups in X|rewrite drop_ups]; apply (outof_open _ _ _ _ _ (Ru c) (proj2 G c) (proj2 K c)); exact X). now rewrite Q.
Qed.
(** So what holds of all executions of SD 2.2 of some kind holds of all that
    are covered, and come from that kind. *)
Theorem transfer (Dom : list (jev A0 B0) -> Prop) : (forall t, JRun A0 B0 t -> Goods A0 B0 t -> Dom t -> Final_safe rd ru cd sd cu su vd vu t) ->
  forall t, JRun A B t -> Goods A B t -> Covered t -> Dom (drop23 t) -> Sd23_safe t.
Proof.
  intros H t R G K D. destruct (sd23_back t R G K) as (R0 & G0 & _ & V & O). destruct (H _ R0 G0 D) as [Nv No]. split; [exact K|]. split; [now rewrite <- V|now rewrite <- O].
Qed.
(** And it says nothing of an execution with a push anywhere. *)
Theorem safe_covers t : Sd23_safe t -> Plain_of rd cd sd vd (dn A B t) /\ forall c, Plain_of ru cu su vu (ups A B c t).
Proof. intros [K _]. exact K. Qed.
Theorem not_covered t c : ~ Plain_of rd cd sd vd (dn A B t) \/ ~ Plain_of ru cu su vu (ups A B c t) -> ~ Sd23_safe t.
Proof. intros H [[Kd Ku] _]. destruct H as [N|N]; [exact (N Kd)|exact (N (Ku c))]. Qed.
End Pairs.

(** ** An octet whose promise is not there *)
Lemma came2_promised t s x p k q t0 : HRun t s -> Came2 t x p -> Octet2 t p k -> Made2 t k (Some (FSH3Push.TPush q)) t0 -> Given (hconn t) q \/ Late2 t p q.
Proof.
  intros R (_ & H) O M. destruct (H (ex_intro _ k O)) as [(l & y & k' & t0' & O' & M' & Rd & _)|(k' & src & t0' & O' & M' & Z)]; rewrite <- (octet2_one _ _ _ _ O O') in M'; destruct (made2_one _ _ _ _ _ _ M M') as [Eq <-].
  - injection Eq as <-. left. exact (proj1 Rd).
  - right. exact (Z _ (eq_sym Eq)).
Qed.
Lemma came3_promised t s i p k q t0 : QRun t s -> Came3 t i p -> FSH3Push.Octet t i p k -> FSH3Push.Made t k (Some (FSH3Push.TPush q)) t0 -> Promised q (FSH3Push.conn t) \/ Late RUse t i p q t0.
Proof.
  intros R (_ & _ & H) O M. destruct (H (ex_intro _ k O)) as [(l & y & k' & t0' & O' & M' & Rd & _)|(k' & src & t0' & O' & M' & Z)]; rewrite <- (FSH3Push.octet_one _ _ _ _ _ O O') in M'; destruct (FSH3Push.made_one _ _ _ _ _ _ M M') as [Eq <-].
  - injection Eq as <-. left. exact (proj1 Rd).
  - right. exact (Z _ (eq_sym Eq)).
Qed.
Section Blind.
Variable a : engine.
Hypothesis La : Lawful a.
Theorem no_blind_draw2 t x p c y p' : JRun a engine2p t -> drew_ a engine2p t x p c y p' -> exists t1 e ds t2 l, t = t1 ++ JDn a engine2p e ds :: t2 /\ New_made a (dn a engine2p t1) e x p /\ ds x p = Some l /\ In (c, (y, p')) l /\
  forall k q t0, Octet2 (ups a engine2p c t1) p' k -> Made2 (ups a engine2p c t1) k (Some (FSH3Push.TPush q)) t0 -> Given (hconn (ups a engine2p c t1)) q \/ Late2 (ups a engine2p c t1) p' q.
Proof.
  intros R (l & Rc & I). destruct (drawn_when _ _ _ _ _ _ _ _ _ Rc I R) as (t1 & e & ds & t2 & -> & Nm & Ds & C). exists t1, e, ds, t2, l. split; [reflexivity|]. split; [exact Nm|]. split; [exact Ds|]. split; [exact I|]. intros k q t0 O M.
  destruct (jrun_up _ _ lawful2p _ c (jrun_front _ _ _ _ R)) as (s & R1). exact (came2_promised _ _ _ _ _ _ _ R1 C O M).
Qed.
Theorem no_blind_draw3 t x p c i p' : JRun a engine3p t -> drew_ a engine3p t x p c i p' -> exists t1 e ds t2 l, t = t1 ++ JDn a engine3p e ds :: t2 /\ New_made a (dn a engine3p t1) e x p /\ ds x p = Some l /\ In (c, (i, p')) l /\
  forall k q t0, FSH3Push.Octet (ups a engine3p c t1) i p' k -> FSH3Push.Made (ups a engine3p c t1) k (Some (FSH3Push.TPush q)) t0 -> Promised q (FSH3Push.conn (ups a engine3p c t1)) \/ Late RUse (ups a engine3p c t1) i p' q t0.
Proof.
  intros R (l & Rc & I). destruct (drawn_when _ _ _ _ _ _ _ _ _ Rc I R) as (t1 & e & ds & t2 & -> & Nm & Ds & C). exists t1, e, ds, t2, l. split; [reflexivity|]. split; [exact Nm|]. split; [exact Ds|]. split; [exact I|]. intros k q t0 O M.
  destruct (jrun_up _ _ lawful3p _ c (jrun_front _ _ _ _ R)) as (s & R1). exact (came3_promised _ _ _ _ _ _ _ R1 C O M).
Qed.
End Blind.
