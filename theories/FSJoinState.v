(** * FS-S10-C: SD 2.2 through an intermediary: a desync, none, or not
      settled (S10-C06)

    [FSCandState] has the three states of one HTTP/1.1 connection.  Here
    they are of an execution with an intermediary, for each of the nine
    pairs.

    - [Open_end]: on a connection of any version, a reader has ended a
      message exactly where its writer has stopped so far, and the writer
      has neither ended it there nor given it up.  [open_more]: if the
      writer goes on, or gives up later, that is a desync;
    - [same_closed2], [same_closed3]: over HTTP/2 and HTTP/3 there is none
      where a reader has what was written and takes no message for over
      before it is told so.  An end that a reader makes on its own
      is not excluded, and there is no execution with one here;
    - [Unsettled_of]: of HTTP/1.1, [FSCandState.Unsettled]; of the other
      two, [Open_end].  [Join_open]: on some connection;
    - [Join_viol], [Join_pending], [Join_safe]; [join_apart], [join_some]:
      no two of them, and it cannot be that none.  This is no procedure
      that tells which ([join_some] is a double negation);
    - [join_safe_is]: safe is the core of the whole with nothing open.
      [join_safe_parts]: and that is each connection safe, and nothing
      known to be taken from a wrong one;
    - [join_old_safe], [join_withdrawn_is]: against SD 2.1;
    - [join_safe_source]: with the sources on record, what the client uses
      was made for its request.  Without, it does not follow
      ([FSJoinEx.nine_same]).
    "Open" is of the ends of messages alone.  Requests not answered yet
    and octets not read yet are not counted.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QABound HFH2Control HFXH2Free TRHop TRCommon TROrigin TRGate TRDesync TRDesyncVia TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRFreeTwo TRFreeRun FSEnd FSEnd21 FSCandSide FSCandState FSJoin.
From FvHttp Require TRMade1 TRMade2 TRMade3 TRSides TRConn3 TRDesyncThree HFXH3End HFXH3Units HFXH3Free TRExact3.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** An end that is not in force, on any connection *)
Definition Open_end {L X} (s : side L X) : Prop := exists l a z, a < z /\ s_deeds s (Got l a z true) /\ s_deeds s (Put l a z Open_) /\ ~ s_deeds s (Put l a z Over) /\ ~ s_deeds s (Put l a z Cut).
Theorem open_more {X Y} (s s' : side X Y) l a z z' e : s_deeds s (Got l a z true) -> (forall d, s_deeds s d -> s_deeds s' d) -> s_deeds s' (Put l a z' e) -> a < z' -> z < z' \/ e = Cut -> Desync (s_deeds s').
Proof. intros G M P L [Q|Q]; left; [exact (DM_short _ _ _ _ _ _ P (M _ G) Q)|subst e; exact (DM_cut _ _ _ _ _ P (M _ G) L)]. Qed.
(** *** HTTP/2 *)
Theorem same_closed2 t : (forall who, Consistent who (TRMade2.conn t)) -> ~ Open_end (TRSides.side2 t).
Proof.
  intros C (l & a & z & _ & G & _ & N & _). apply N. clear N. cbn [TRSides.side2 s_deeds] in *. set (c := TRMade2.conn t) in *.
  assert (Al : forall up, exists k, took2 c up = firstn k (wrote2 c up)).
  { intros up. unfold took2, wrote2. pose proof (C (other (from_ up))) as E. unfold Consistent in E. replace (other (other (from_ up))) with (from_ up) in E by (now destruct up). rewrite E. apply firstn_frames. }
  assert (Wr : forall up, Rows 0 (wrote2 c up)) by (intros up; apply frames_rows; lia).
  inversion G as [| | | | |up j i n m m' I J T E| |]; subst. destruct (Al up) as (k & Ek). assert (I2 : In m (by_ (wrote2 c up) up (Nat.min n k) j)) by (unfold by_ in *; now rewrite Ek, firstn_firstn in I).
  destruct T as (p & a1 & b1 & a2 & b2 & F & F' & L & L'). pose proof (by_stream2 _ _ (Wr up) _ _ _ _ _ _ _ _ _ _ _ _ I2 J F F' L L') as ->.
  destruct (said_all _ Wr _ _ _ _ I2) as (m2 & J2 & _ & _ & _ & _ & Sm). assert (O : m_ext m = Over) by (destruct (m_ext m); [discriminate|reflexivity|discriminate]).
  rewrite (Sm ltac:(rewrite O; discriminate)) in J2. rewrite <- O. exact (G_put _ _ _ _ up i m J2).
Qed.
(** *** HTTP/3 *)
Section H3.
Import TRConn3 TRDesyncThree HFXH3End HFXH3Units HFXH3Free.
Theorem same_closed3 t s : TRMade3.WRun t s -> (forall w, Sound3 w (xs (TRMade3.conn t))) -> Prompted (TRMade3.conn t) -> ~ Open_end (TRSides.side3 t).
Proof.
  intros R Sd Pr (l & a & z & _ & G & _ & N & _). apply N. clear N. cbn [TRSides.side3 s_deeds] in *. destruct G as [_ G]. split; [exact I|]. apply TRMade3.wrun_c in R. set (c := TRMade3.conn t) in *.
  inversion G as [| | | | | | |up i t1 t2 d f z0 l0 h Rq E D I Lz|up i t1 t2 d f z0 l0 h Rq E D I Lz| |]; subst.
  - apply In_nth_error in I as (k & N). destruct (read3_said _ _ R Sd up i false t1 t2 d k _ _ _ _ E ltac:(discriminate) D N) as (z' & h' & N' & _ & Q). specialize (Q eq_refl). subst z'.
    assert (Hl : true = negb l0) by exact (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N). pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N') as Hl'. rewrite <- Hl in Hl'. subst h'. exact (T_put _ _ _ _ _ _ _ Rq (nth_error_In _ _ N')).
  - apply In_nth_error in I as (k & N). pose proof (Pr _ _ _ _ E) as Ce. destruct (read3_said _ _ R Sd up i true t1 (CDone (rdr up) i :: t2) d k _ _ _ _ E (fun _ => Ce) D N) as (z' & h' & N' & _ & Q). specialize (Q eq_refl). subst z'.
    destruct l0.
    + exact (T_fin _ up i _ _ true true Rq (proj2 (over_all _ _ R Sd Pr up i _ _ E)) (nth_error_In _ _ (ended3' _ _ _ _ _ _ N'))).
    + pose proof (flags3 _ _ _ _ _ _ _ _ (place_sorted _ _ _ _) N') as Hl'. cbn in Hl'. subst h'. exact (T_put _ _ _ _ _ _ _ Rq (nth_error_In _ _ N')).
Qed.
End H3.

(** ** What is not settled, by version *)
Definition Unsettled_of (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with Http1 => fun t => Unsettled (TRMade1.conn t) | Http2 => fun t => Open_end (TRSides.side2 t) | Http3 => fun t => Open_end (TRSides.side3 t) end.
(** What each of them asks for, to have nothing open. *)
Definition Settles_of (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with
  | Http1 => fun t => (forall g, In g (gens (TRMade1.conn t)) -> stop g <= wrote_ (TRMade1.conn t)) \/ In XsShut (TRMade1.conn t) /\ forall g, Ended_here (TRMade1.conn t) g -> exists y, nth_error (begun (TRMade1.conn t)) (ri_group g) = Some y
  | Http2 => fun t => forall who, Consistent who (TRMade2.conn t)
  | Http3 => fun t => (forall w, TRConn3.Sound3 w (HFXH3End.xs (TRMade3.conn t))) /\ HFXH3End.Prompted (TRMade3.conn t) end.
Theorem settles_of v r c s t : g_run (engine_of r c s v) t -> Settles_of v r c s t -> ~ Unsettled_of v r c s t.
Proof.
  destruct v; cbn.
  - intros _ [F|[S Q]]; [exact (settled_full _ F)|exact (settled_shut _ S Q)].
  - intros _. apply same_closed2.
  - intros (b & R) [Sd Pr]. exact (same_closed3 _ _ R Sd Pr).
Qed.

(** ** The nine pairs *)
Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Local Abbreviation A2 := (engine22_of rd cd sd vd).
Local Abbreviation B2 := (engine22_of ru cu su vu).
Local Abbreviation to22 := (to22 rd ru cd sd cu su vd vu).
Local Abbreviation Some_edge := (Some_edge rd ru cd sd cu su vd vu).
Definition Join_open (t : list (jev A2 B2)) : Prop := Unsettled_of vd rd cd sd (dn A2 B2 t) \/ exists c, Unsettled_of vu ru cu su (ups A2 B2 c t).
Definition Join_viol (t : list (jev A2 B2)) : Prop := Link_desync A2 B2 t.
Definition Join_pending (t : list (jev A2 B2)) : Prop := ~ Join_viol t /\ Join_open t.
Definition Join_safe (t : list (jev A2 B2)) : Prop := ~ Join_viol t /\ ~ Join_open t.
Theorem join_apart t : ~ (Join_viol t /\ Join_pending t) /\ ~ (Join_viol t /\ Join_safe t) /\ ~ (Join_pending t /\ Join_safe t).
Proof. unfold Join_pending, Join_safe. tauto. Qed.
Theorem join_some t : ~ ~ (Join_viol t \/ Join_pending t \/ Join_safe t).
Proof. unfold Join_pending, Join_safe. tauto. Qed.
Theorem join_viol_stays t t' : JRun A2 B2 (t ++ t') -> Goods A2 B2 (t ++ t') -> Join_viol t -> Join_viol (t ++ t').
Proof. exact (join_stays rd ru cd sd cu su Sd Su vd vu t t'). Qed.
Theorem join_safe_is t : JRun A2 B2 t -> Goods A2 B2 t -> (Join_safe t <-> Core (Link_facts A2 B2 t) /\ ~ Join_open t).
Proof. intros R G. unfold Join_safe, Join_viol. now rewrite (join_exact rd ru cd sd cu su Sd Su vd vu t R G). Qed.
(** One connection by itself. *)
Definition Safe_of (v : version) r c s (t : list (g_ev (engine_of r c s v))) : Prop := ~ Desync_on (side22_of r c s v t) /\ ~ Unsettled_of v r c s t.
Theorem safe_of_h1 r c s t : Safe_of Http1 r c s t <-> Safe r c s t. Proof. reflexivity. Qed.
Theorem join_safe_parts t : JRun A2 B2 t -> Goods A2 B2 t -> (Join_safe t <-> Safe_of vd rd cd sd (dn A2 B2 t) /\ (forall c, Safe_of vu ru cu su (ups A2 B2 c t)) /\
  ~ Misdrawn (g_side A2 (dn A2 B2 t)) (fun c => g_side B2 (ups A2 B2 c t)) (snt_ A2 B2 t) (drew_ A2 B2 t)).
Proof.
  intros R G. unfold Join_safe, Join_viol, Join_open. rewrite (join_is rd ru cd sd cu su Sd Su vd vu t R G). unfold Safe_of. split.
  - intros [N O]. split; [split; intros X; [apply N; now left|apply O; now left]|]. split; [intros c; split; intros X; [apply N; right; left; now exists c|apply O; right; now exists c]|intros X; apply N; now do 2 right].
  - intros ([N1 O1] & H & M). split; [intros [X|[(c & X)|X]]; [exact (N1 X)|exact (proj1 (H c) X)|exact (M X)]|intros [X|(c & X)]; [exact (O1 X)|exact (proj2 (H c) X)]].
Qed.
Theorem join_settled t : JRun A2 B2 t -> Settles_of vd rd cd sd (dn A2 B2 t) -> (forall c, Settles_of vu ru cu su (ups A2 B2 c t)) -> ~ Join_open t.
Proof.
  intros R Qd Qu [X|(c & X)]; [refine (settles_of _ _ _ _ _ _ Qd X); exact (jrun_dn _ _ (lawful22_of rd cd sd Sd vd) _ R)|refine (settles_of _ _ _ _ _ _ (Qu c) X); exact (jrun_up _ _ (lawful22_of ru cu su Su vu) _ c R)].
Qed.
Theorem join_safe_source t x p n : JRun A2 B2 t -> Goods A2 B2 t -> On_record A2 B2 t -> Join_safe t -> s_takes (g_side A2 (dn A2 B2 t)) x p n -> exists l, Rec_of A2 B2 t x p (Some l) /\
  forall c y p', In (c, (y, p')) l -> exists q' j, s_for (g_side B2 (ups A2 B2 c t)) y p' q' /\ s_deeds (g_side B2 (ups A2 B2 c t)) (Asked q' j) /\ snt_ A2 B2 t c j (ClientRequest n).
Proof. intros R G O [N _]. exact (join_source rd ru cd sd cu su Sd Su vd vu t x p n R G O N). Qed.

(** *** Against SD 2.1 *)
(** An end which the client made where the server stopped, and the server
    has shut, and what it wrote is whole for the request. *)
Definition Whole_end (v : version) r c s : list (g_ev (engine_of r c s v)) -> Prop := match v with Http1 => fun t => exists g, Ended_here (TRMade1.conn t) g /\ In XsShut (TRMade1.conn t) /\ Is_whole by_request (TRMade1.conn t) g | _ => fun _ => False end.
Lemma edge_why v r c s t : Solid r -> g_run (engine_of r c s v) t -> ~ Desync_on (side22_of r c s v t) -> Edge_of r c s v t -> ~ ~ (Unsettled_of v r c s t \/ Whole_end v r c s t).
Proof.
  intros So. destruct v; cbn; [|tauto|tauto]. intros (b & R) N D X. assert (O : Desync_on (pledge1 r c s t)) by (apply (old_new _ _ _ So _ _ R); now right).
  destruct (withdrawn_is r c s So t b R O N) as (g & E & _ & Y). apply Y. intros [[_ P]|[S W]]; apply X; [now left|right; now exists g].
Qed.
(** No verdict is withdrawn for want of a decision. *)
Theorem join_withdrawn_is t : JRun A B t -> Goods A B t -> Link_desync A B t -> ~ Join_viol (to22 t) ->
  ~ ~ (Join_pending (to22 t) \/ Whole_end vd rd cd sd (dn A B t) \/ exists c, Whole_end vu ru cu su (ups A B c t)).
Proof.
  intros R G O N X. pose proof (proj1 (join_old_new rd ru cd sd cu su Sd Su vd vu t R G) O) as [D|D]; [exact (N D)|]. assert (N' := N). unfold Join_viol in N'.
  rewrite (join_is rd ru cd sd cu su Sd Su vd vu _ (proj1 (to22_run rd ru cd sd cu su vd vu t) R) (proj1 (to22_goods rd ru cd sd cu su vd vu t) G)) in N'.
  assert (Ed : dn A2 B2 (to22 t) = dn A B t) by exact (cast_dn A B _ _ t). assert (Eu : forall c, ups A2 B2 c (to22 t) = ups A B c t) by (intros c; exact (cast_ups A B _ _ c t)).
  destruct D as [D|(c & D)].
  - refine (edge_why vd rd cd sd _ Sd (jrun_dn _ _ (lawful_of rd cd sd Sd vd) _ R) _ D _); [intros Y; apply N'; left; rewrite Ed; exact Y|]. intros [U|W]; apply X; [left; split; [exact N|]; left; rewrite Ed; exact U|right; now left].
  - refine (edge_why vu ru cu su _ Su (jrun_up _ _ (lawful_of ru cu su Su vu) _ c R) _ D _); [intros Y; apply N'; right; left; exists c; rewrite Eu; exact Y|]. intros [U|W]; apply X; [left; split; [exact N|]; right; exists c; rewrite Eu; exact U|right; right; now exists c].
Qed.
(** What SD 2.1 found nothing in is safe, where nothing is open. *)
Theorem join_old_safe t : JRun A B t -> Goods A B t -> ~ Link_desync A B t -> ~ Join_open (to22 t) -> Join_safe (to22 t).
Proof. intros R G N O. split; [exact (proj1 (join_no_more rd ru cd sd cu su Sd Su vd vu t R G N))|exact O]. Qed.
End Pairs.
