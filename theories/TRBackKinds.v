(** * SD-2.0-IX: the three versions before an intermediary and behind it

    [TRBack] asks a few things of each side by itself.  Here HTTP/1.1,
    HTTP/2 and HTTP/3 have them before the intermediary ([down_of]) and
    behind it ([up_of]); so the theorems hold of the nine pairs, by one
    proof ([pairs_is], [pairs_exact], [pairs_wrong], [pairs_unknown],
    [pairs_twice], [pairs_right]).

    Behind the intermediary, on HTTP/2 and HTTP/3, a response in hand
    answers the request on its stream ([hand_two], [hand_three]).  On
    HTTP/2 there always is one, and it has a source ([two_known]).  An
    HTTP/3 server may have answered on a stream on which nothing was
    asked; whose that response is, is then not known. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import HFH2Push HFH2Control HFH2State HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXBack HFXBackH1 HFXBackH2 HFXBackH3 QARead QAPair QABound TRBook TRCommon TRHop TRStreams TRPledge TRStand TROnePlace TROrigin TRGate TRVia2 TRConn3 TRVia3 TRCross TRTalk TRBack.
From FvHttp Require HFHpack HFXH3Free HFXH3Life HFH3Control.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Before the intermediary *)
(** HTTP/1.1: a request stands at an octet; a response begins at one. *)
Theorem talk1_ r cc sc t : Talk (Wire_ r cc sc t) req1.
Proof.
  destruct (talk1 t) as [A B C D E G]. constructor.
  - intros m r0 [H|(? & ? & _ & H)]; [exact (A _ _ H)|discriminate H].
  - intros p q H. apply answers_same in H. eauto.
  - intros p q Q H. apply answers_same in H. exact (C _ _ Q H).
  - intros p q q' H H'. apply answers_same in H, H'. eauto.
  - intros p q S H. apply stray_same in S. apply answers_same in H. exact (E _ _ S H).
  - intros a c Q [S|(? & ? & _ & [= ->])] Ec U; [exact (G _ _ Q S Ec U)|reflexivity].
Qed.
(** The facts are those of [TRPledge]: what the server is bound to take for
    whole is among them, and so they are facts of the events under a rule.
    The rule that the server reads by is any that is [Solid], [Moves] and
    [Stops]; [h1_front] and [h1_back] are the cases of HF's rule. *)
Section Down1.
Variables (r : rule) (cd : ccfg) (sd : scfg).
Hypothesis So : Solid r.
Hypothesis Mo : Moves r.
Hypothesis St : Stops r.
Definition Asked_in (l : list xev) (i : nat) (a : @spot bool) : Prop := exists b p, QARead.Run r cd sd l b /\ Stand l b i p /\ a = (true, p).
Definition Stood1_ (l : list xev) (x : rinst) (m : @spot bool) : Prop := m = (false, ri_at x) /\ ri_at x < wrote_ l.
Variable step : cconn * sconn -> xev -> cconn * sconn -> Prop.
Definition front1 : front := mkFront (cconn * sconn) xev qview rinst step shown ev_gens (fun g => (ri_group g, ri_ord g)).
Hypothesis Go : forall l d, FRun front1 jfresh l d -> QARead.Run r cd sd l d.
Theorem down1_by : Down_ok front1 jfresh (Wire_ r cd sd) Stood1_ Asked_in req1.
Proof.
  constructor.
  - intros l d _. exact (talk1_ r cd sd l).
  - intros l d i a _ (b & p & _ & _ & ->). reflexivity.
  - intros l d i a a' _ (b & p & R & S & ->) (b' & p' & R' & S' & ->). rewrite (run_det r cd sd _ _ _ R' R) in S'. now rewrite (stand_one _ _ _ _ _ S S').
  - intros l1 l2 d1 d i v R1 Sh R. apply Go in R1, R. destruct (shown_stand r cd sd So _ _ _ _ R1 Sh) as [(a & At) Q]. specialize (Q _ At).
    pose proof (stand_stays r cd sd So St _ _ _ _ _ _ R1 R Q (fun b1 Rb => run_det r cd sd _ _ _ Rb R1)) as Qi. exists (true, a). split; [exists d, a; auto|].
    intros j (b & p & Rb & Qj & E). injection E as <-. rewrite (run_det r cd sd _ _ _ Rb R) in Qj. exact (held_one r cd sd So Mo St _ _ _ _ _ _ _ _ R1 Sh R Qi Qj).
  - intros l d x m q R _ I (-> & _) A. apply Go in R. apply answers_same, wire_answers in A as (g & l0 & w & a & n & _ & L & E & ->). injection E as E. rewrite <- E in L. exists d, a. split; [exact R|]. split; [|reflexivity]. exact (stand_label r cd sd So St _ _ _ _ _ R I L).
Qed.
End Down1.
Definition Asked1_ (cd : ccfg) (sd : scfg) : list xev -> nat -> @spot bool -> Prop := Asked_in (std sd) cd sd.
Definition Facts1 (cd : ccfg) (sd : scfg) : list xev -> @fact nat bool -> Prop := Wire_ (std sd) cd sd.
Lemma frun_h1 cd sd l d : FRun (h1_front cd sd) jfresh l d -> QARead.Run (std sd) cd sd l d.
Proof. intros R. apply run_std. induction R as [|l d e d' _ IH S]; [constructor|exact (XR_step _ _ _ _ _ _ IH S)]. Qed.
Theorem down1_ok cd sd : Down_ok (h1_front cd sd) jfresh (Facts1 cd sd) Stood1_ (Asked1_ cd sd) req1.
Proof. exact (down1_by (std sd) cd sd (solid_std sd) (moves_std sd) (stops_std sd) (XStep cd sd) (frun_h1 cd sd)). Qed.
(** The server before which it stands goes by any such rule. *)
Definition h1_front_ (r : rule) (cd : ccfg) (sd : scfg) : front := front1 (QARead.Step r cd sd).
Lemma frun_rule r cd sd l d : FRun (h1_front_ r cd sd) jfresh l d -> QARead.Run r cd sd l d.
Proof. induction 1 as [|l d e d' _ IH S]; [constructor|exact (Run_step _ _ _ _ _ _ _ IH S)]. Qed.
Theorem down1_rule r cd sd : Solid r -> Moves r -> Stops r -> Down_ok (h1_front_ r cd sd) jfresh (Wire_ r cd sd) Stood1_ (Asked_in r cd sd) req1.
Proof. intros So Mo St. exact (down1_by r cd sd So Mo St _ (frun_rule r cd sd)). Qed.
(** HTTP/2 and HTTP/3: it is the stream. *)
Section Down2.
Variables (pol : HFHpack.policy) (limit : Z).
Local Abbreviation F := (h2_front pol limit).
Definition Dn2_ (l : list hev) : @fact nat line2 -> Prop := Conn2 (conn_of l).
Definition Asked2_ (l : list hev) (i : nat) (a : @spot line2) : Prop := a = (inl (i, true), 0).
Definition Stood2_ (l : list hev) (x : nat * nat * answer2) (m : @spot line2) : Prop :=
  exists f z la h, nth_error (spans true 0 (said_units Server (fst (fst x)) (conn_of l))) (snd (fst x)) = Some (f, z, la, h) /\ m = (inl (fst (fst x), false), f).
Theorem down2_ok : Down_ok F hst0 Dn2_ Stood2_ Asked2_ req2.
Proof.
  constructor.
  - intros l d R. destruct (front_wire _ _ _ _ R) as (A & _ & W). rewrite A in W. exact (talk2 _ _ _ _ W).
  - intros l d i a _ ->. exists i. reflexivity.
  - intros l d i a a' _ -> ->. reflexivity.
  - intros l1 l2 d1 d i v _ _ _. eexists. split; [reflexivity|]. intros j E. now injection E.
  - intros l d x m q _ _ _ (f & z & la & h & _ & ->) A. apply conn2_answers in A as (i & f' & z' & l' & h' & _ & E & ->). injection E as <- _. reflexivity.
Qed.
End Down2.
Section Down3.
Local Abbreviation F := h3_front.
Definition Dn3_ (l : list hev3) : @fact nat line3 -> Prop := Conn3 (cevs_of l).
(** A request is before the intermediary on a stream of the client's. *)
Definition Asked3_ (l : list hev3) (i : nat) (a : @spot line3) : Prop := is_req i /\ a = ((i, true), 0).
Definition Stood3_ (l : list hev3) (x : nat * nat * answer2) (m : @spot line3) : Prop :=
  is_req (fst (fst x)) /\ exists f z la h, nth_error (spans3 false 0 (wrote3 false (fst (fst x)) (cevs_of l) (cevs_of l))) (snd (fst x)) = Some (f, z, la, h) /\ m = ((fst (fst x), false), f).
Theorem down3_ok : Down_ok F hst30 Dn3_ Stood3_ Asked3_ req3.
Proof.
  constructor.
  - intros l d _. exact (talk3 _).
  - intros l d i a _ (Rq & ->). exists i. auto.
  - intros l d i a a' _ (_ & ->) (_ & ->). reflexivity.
  - intros l1 l2 d1 d i v _ (Rq & _) _. eexists. split; [split; [exact Rq|reflexivity]|]. intros j (_ & E). now injection E.
  - intros l d x m q _ _ _ (Rq & f & z & la & h & _ & ->) A. split; [exact Rq|]. apply conn3_answers in A as (i & f' & z' & l' & h' & _ & _ & E & -> & _). injection E as <- _. reflexivity.
Qed.
End Down3.

(** ** Behind it *)
Definition req_at1 (n : nat) : @spot bool := (true, n).
Definition rsp_at1 (n : nat) : @spot bool := (false, n).
(** A stream, and the place on the half of its client or its server. *)
Definition req_at {A : Type} (x : nat * nat) : @spot ((nat * bool) + A) := (inl (fst x, true), snd x).
Definition rsp_at {A : Type} (x : nat * nat) : @spot ((nat * bool) + A) := (inl (fst x, false), snd x).
Lemma req_apart A x y : req_at (A := A) x = req_at y -> x = y.
Proof. destruct x, y. unfold req_at. cbn. congruence. Qed.
(** On HTTP/3 the lines are the halves of the streams alone. *)
Definition req_at3 (x : nat * nat) : @spot line3 := ((fst x, true), snd x).
Definition rsp_at3 (x : nat * nat) : @spot line3 := ((fst x, false), snd x).
Lemma req_apart3 x y : req_at3 x = req_at3 y -> x = y.
Proof. destruct x, y. unfold req_at3. cbn. congruence. Qed.
(** Behind it HTTP/1.1: the server there goes by any [Solid] rule. *)
Definition back1 (step : cconn * sconn -> xev -> cconn * sconn -> Prop) : back := mkBack (cconn * sconn) xev qinst rsp1 nat jfresh step (fun _ e => hd_error (ev_begun e)) qi_at shows1 r1_at.
Lemma asks_back1 step l : asks_of (back1 step) l = begun l.
Proof.
  induction l as [|e l IH] using rev_ind; [reflexivity|]. rewrite asks_snoc, IH. unfold begun. rewrite flat_map_app. f_equal. cbn [flat_map]. rewrite app_nil_r. destruct e; reflexivity.
Qed.
Theorem up1_by r cu su step : (forall l b, BConn (back1 step) l b -> QARead.Run r cu su l b) -> Up_ok_ (back1 step) (Wire_ r cu su) req_at1 req1.
Proof.
  intros Go. constructor.
  - intros l b _. exact (talk1_ _ _ _ l).
  - reflexivity.
  - intros x y E. now injection E.
  - intros l b C. apply Go in C. rewrite asks_back1. change (NoDup (map qi_at (begun l))). destruct (begun_place _ _ _ _ _ C) as (_ & Pl). apply NoDup_nth_error. intros i j Li E.
    destruct (nth_error (map qi_at (begun l)) i) as [a|] eqn:Ni; [|apply nth_error_None in Ni; lia]. symmetry in E. rewrite nth_error_map in Ni, E. destruct (nth_error (begun l) i) as [x|] eqn:Xi; [|discriminate Ni]. destruct (nth_error (begun l) j) as [y|] eqn:Yj; [|discriminate E]. cbn in Ni, E. injection Ni as Ni. injection E as E.
    destruct (Pl _ _ Xi) as (_ & _ & P1). destruct (Pl _ _ Yj) as (_ & _ & P2). apply (of_one _ _ _ _ _ a _ _ C); [exists x|exists y]; (split; [assumption|lia]).
Qed.
Lemma conn_std cu su l b : BConn (h1_back cu su) l b -> QARead.Run (std su) cu su l b.
Proof. intros C. apply run_std. exact (conn_h1 _ _ _ _ C). Qed.
Theorem up1_ok cu su : Up_ok_ (h1_back cu su) (Facts1 cu su) req_at1 req1.
Proof. exact (up1_by _ _ _ _ (conn_std cu su)). Qed.
Definition h1_back_ (r : rule) (cu : ccfg) (su : scfg) : back := back1 (QARead.Step r cu su).
Lemma conn_rule r cu su l b : BConn (h1_back_ r cu su) l b -> QARead.Run r cu su l b.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (Run_step _ _ _ _ _ _ _ IH S)]. Qed.
Theorem up1_rule r cu su : Up_ok_ (h1_back_ r cu su) (Wire_ r cu su) req_at1 req1.
Proof. exact (up1_by _ _ _ _ (conn_rule r cu su)). Qed.
Theorem up2_ok pol limit : Up_ok_ (h2_back pol limit) Conn2 req_at req2.
Proof.
  constructor.
  - intros l b C. exact (talk2 _ _ _ _ (conn_h2 _ _ _ _ C)).
  - intros l b a _ _. exists (q2_stream a). reflexivity.
  - apply req_apart.
  - exact (h2_once pol limit).
Qed.
Definition Up3_ (l : list HFXH3Free.xev) : @fact nat line3 -> Prop := Conn3 (map CX l).
Lemma asks_req l a : In a (asks_of h3_back l) -> is_req (q2_stream a).
Proof.
  induction l as [|e l IH] using rev_ind; [intros []|]. rewrite asks_snoc. intros I. apply in_app_or in I as [I|I]; [exact (IH I)|]. destruct (b_asks h3_back l e) as [a'|] eqn:E; [|destruct I]. destruct I as [->|[]]. apply asks3_some in E as (_ & _ & _ & _ & O & _). exact (proj1 (Nat.eqb_eq _ _) O).
Qed.
Theorem up3_ok : Up_ok_ h3_back Up3_ req_at3 req3.
Proof.
  constructor.
  - intros l b _. exact (talk3 _).
  - intros l b a _ I. exists (q2_stream a). split; [exact (asks_req _ _ I)|reflexivity].
  - apply req_apart3.
  - exact h3_once.
Qed.

(** ** On HTTP/2 and HTTP/3 a response answers the request on its stream *)
Lemma spans_nth ans us : forall a k, k < len (spans ans a us) -> exists z la h, nth_error (spans ans a us) k = Some (a + k, z, la, h).
Proof.
  induction us as [|u us IH]; intros a k L; [cbn in L; lia|]. cbn [spans] in *. destruct (ans && interim_unit u); (destruct k as [|k]; [rewrite Nat.add_0_r; cbn [nth_error]; eauto|]); [|cbn in L; lia].
  destruct (IH (S a) k ltac:(cbn in L; lia)) as (z & la & h & E). exists z, la, h. cbn [nth_error]. rewrite E. do 4 f_equal. lia.
Qed.
Lemma parts_spans us k m : nth_error (parts us) k = Some m -> exists z la h, In (k, z, la, h) (spans true 0 us).
Proof.
  intros N. destruct (spans_nth true us 0 k) as (z & la & h & E).
  - apply nth_error_Some. intros Z. apply spans_parts in Z. congruence.
  - exists z, la, h. exact (nth_error_In _ _ E).
Qed.
Lemma units_more who i t t' : exists vs, said_units who i (t ++ t') = said_units who i t ++ vs.
Proof. unfold said_units. rewrite HFXH2Wire.said_app. destruct (uscan_more (HFXH2Wire.said_ who t) (HFXH2Wire.said_ who t')) as (us & E). rewrite E, stream_app. eexists. reflexivity. Qed.
Lemma shown_answers pol limit l l' b r : BConn (h2_back pol limit) l b -> shows2 l r -> Conn2 (l ++ l') (Answers (rsp_at (p2_stream r, p2_start r)) (req_at (p2_stream r, 0))).
Proof.
  intros C S. destruct (shown2_said _ _ _ _ _ C S) as (_ & m & _ & _ & N & _). destruct (units_more Server (p2_stream r) l l') as (vs & E). destruct (parts_more _ vs _ _ N) as (y & N' & _). rewrite <- E in N'.
  destruct (parts_spans _ _ _ N') as (z & la & h & I). apply C_stream. exact (R_answers inl _ ((p2_stream r, false), p2_start r) ((p2_stream r, true), 0) (T_for _ _ _ _ _ _ I)).
Qed.
Lemma begins_place d e l : forall a n k w, In (k, w) (responses3 e (frames3 a n d l)) -> exists z la h, In (k, z, la, h) (spans3 false 0 (place a n d l)).
Proof.
  induction l as [|[txt u] l IH]; intros a n k w I; [destruct I|]. cbn [frames3 place] in *. destruct u as [ty|[]|c|f]; try exact (IH _ _ _ _ I); [destruct I|]. cbn [responses3 spans3] in *. destruct (d n) as [fs|]; [|destruct I]. destruct (interim_fields fs).
  - destruct I as [I|I]; [injection I as <- _; do 3 eexists; left; reflexivity|]. destruct (IH _ _ _ _ I) as (z & la & h & J). exists z, la, h. right. exact J.
  - destruct I as [I|[]]. injection I as <- _. do 3 eexists. left. reflexivity.
Qed.
(** The intermediary is taken to read what the server wrote. *)
Lemma shown_answers3 (l l' : list HFXH3Free.xev) b s r : BConn h3_back (l ++ l') b -> (forall w, Sound3 w (l ++ l')) -> shows3 l s r -> ~ Unasked_at (map CX (l ++ l')) (p2_stream r) (p2_start r) ->
  Up3_ (l ++ l') (Answers (rsp_at3 (p2_stream r, p2_start r)) (req_at3 (p2_stream r, 0))).
Proof.
  intros C Sd (Rq & d & e & D & _ & I) Nu. apply conn_h3 in C. destruct (xrun_c _ _ C) as [CR X]. assert (X1 : xs (map CX l) = l) by (clear; induction l as [|x l IH]; [reflexivity|cbn; now f_equal]).
  destruct (begins_place _ _ _ _ _ _ _ I) as (z & la & h & J). apply In_nth_error in J as (j & J). unfold Up3_.
  assert (Be : Below (place 0 0 d (HFXH3Free.heard HFH3Control.AtClient (p2_stream r) l)) (wrote3 false (p2_stream r) (map CX (l ++ l')) (map CX (l ++ l')))).
  { rewrite <- X1 at 1. refine (read_below _ _ false (p2_stream r) (map CX l) (map CX l') d (map_app _ _ _) _); [intros w; rewrite X; exact (Sd w)|]. intros j0 fs E. destruct (D _ _ E) as (sc & f & In0 & Es). exists sc, f. rewrite X. split; [apply in_or_app; left; exact In0|exact Es]. }
  destruct (spans3_up false false 0 0 _ _ (le_n _) Be 0 _ _ _ _ _ (place_sorted _ _ _ _) ltac:(discriminate) J) as (z' & h' & N & _).
  exact (N_for _ (p2_stream r) _ _ _ _ (proj1 (Nat.eqb_eq _ _) Rq) (nth_error_In _ _ N) Nu).
Qed.

Section Hands.
Variables (F : front) (d0 : f_st F).
Section Two.
Variables (pol : HFHpack.policy) (limit : Z).
Local Abbreviation B := (h2_back pol limit).
Variable G : plan F B.
Local Abbreviation At h := (rsp_at (p2_stream (tk_rs h), p2_start (tk_rs h))).
Local Abbreviation Its h := (req_at (p2_stream (tk_rs h), 0)).
Local Abbreviation UpB t := (fun c => Conn2 (ups_b c t)).
Local Abbreviation Rec t := (SentB F B (req_at : _ -> @spot line2) t).
Theorem hand_two t s k h : BRun G d0 t s -> nth_error (picks_b t) k = Some h -> UpB t (tk_conn h) (Answers (At h) (Its h)).
Proof.
  intros R N. destruct (pick_before _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & E & _ & R1 & b & Nb & S). assert (Eu : ups_b (tk_conn h) t = ups_b (tk_conn h) t1 ++ ups_b (tk_conn h) (BPick h :: t2)) by (rewrite E; apply flat_map_app).
  rewrite Eu. exact (shown_answers _ _ _ _ _ _ (proj1 (up_part _ _ _ _ _ _ R1) _ _ Nb) S).
Qed.
Theorem for_two t s k h o : BRun G d0 t s -> nth_error (picks_b t) k = Some h -> (For_ (UpB t) (Rec t) (tk_conn h) (At h) o <-> Rec t (tk_conn h) (Its h) o).
Proof.
  intros R N. split; [|intros S; exact (ex_intro _ _ (conj (hand_two _ _ _ _ R N) S))]. intros (q & A & S). apply conn2_answers in A as (i & f & z & la & h' & _ & E & ->). injection E as -> _. exact S.
Qed.
(** Whose it is, is always on record. *)
Theorem two_known t s k h : BRun G d0 t s -> nth_error (picks_b t) k = Some h -> exists o, For_ (UpB t) (Rec t) (tk_conn h) (At h) o.
Proof.
  intros R N. destruct (pick_before _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & E & _ & R1 & b & Nb & S). destruct (shown2_asked _ _ _ _ _ (proj1 (up_part _ _ _ _ _ _ R1) _ _ Nb) S) as (a & I & Es).
  rewrite <- (sends_asked _ _ _ _ _ _ _ R1) in I. apply in_map_iff in I as (x & <- & I). apply filter_In in I as [I C]. apply Nat.eqb_eq in C. assert (I2 : In x (sends_b t)) by (rewrite E; destruct (records_stay F B t1 (BPick h :: t2)) as (_ & _ & -> & _); apply in_or_app; auto).
  destruct (In_nth_error _ _ I2) as (n & Nx). destruct (send_before _ _ _ _ _ _ _ _ R Nx) as (u & e & v & Eu & _ & _ & Ok).
  assert (O : exists o, origin_b F B t (sn_src x) = Some o).
  { destruct (sn_src x) as [j|]; [|exists ProxyOwn; reflexivity]. destruct Ok as (i & w & Nh & _). exists (ClientRequest i). cbn. rewrite Eu. destruct (records_stay F B u (BSend (sn_conn x) e (sn_ask x) (Some j) :: v)) as (-> & _). rewrite (nth_kept _ _ _ _ Nh). reflexivity. }
  destruct O as (o & O). exists o. apply (for_two _ _ _ _ _ R N). exists x. split; [exact I2|]. split; [exact C|]. split; [|exact O]. cbn [b_at h2_back]. now rewrite Es.
Qed.
End Two.
Section Three.
Local Abbreviation B := h3_back.
Variable G : plan F B.
Local Abbreviation At h := (rsp_at3 (p2_stream (tk_rs h), p2_start (tk_rs h))).
Local Abbreviation Its h := (req_at3 (p2_stream (tk_rs h), 0)).
Local Abbreviation UpB t := (fun c => Up3_ (ups_b c t)).
(** The server had something of the request when it began this response. *)
Local Abbreviation Asked_for t h := (~ Unasked_at (map CX (ups_b (tk_conn h) t)) (p2_stream (tk_rs h)) (p2_start (tk_rs h))).
Local Abbreviation Rec t := (SentB F B req_at3 t).
Theorem hand_three t s k h : BRun G d0 t s -> nth_error (picks_b t) k = Some h -> (forall w, Sound3 w (ups_b (tk_conn h) t)) -> Asked_for t h -> UpB t (tk_conn h) (Answers (At h) (Its h)).
Proof.
  intros R N Sd Nu. destruct (pick_before _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & E & _ & R1 & b & Nb & S). assert (Eu : ups_b (tk_conn h) t = ups_b (tk_conn h) t1 ++ ups_b (tk_conn h) (BPick h :: t2)) by (rewrite E; apply flat_map_app).
  destruct (up_part_all _ _ _ _ _ _ (tk_conn h) R) as (b' & C). rewrite Eu in *. exact (shown_answers3 _ _ _ _ _ C Sd S Nu).
Qed.
(** For whom it is on record, that one asked on its stream. *)
Theorem three_rec (t : list (bev F B)) (h : taken B) o : For_ (UpB t) (Rec t) (tk_conn h) (At h) o -> Rec t (tk_conn h) (Its h) o.
Proof. intros (q & A & S). apply conn3_answers in A as (i & f & z & la & h' & _ & _ & E & -> & _). injection E as -> _. exact S. Qed.
Theorem for_three t s k h o : BRun G d0 t s -> nth_error (picks_b t) k = Some h -> (forall w, Sound3 w (ups_b (tk_conn h) t)) -> Asked_for t h ->
  (For_ (UpB t) (Rec t) (tk_conn h) (At h) o <-> Rec t (tk_conn h) (Its h) o).
Proof.
  intros R N Sd Nu. split; [exact (three_rec t h o)|intros S; exact (ex_intro _ _ (conj (hand_three _ _ _ _ R N Sd Nu) S))].
Qed.
(** Nothing was asked on that stream: whose it is cannot be told. *)
Theorem three_unasked t s k h : BRun G d0 t s -> nth_error (picks_b t) k = Some h -> (forall x, In x (sends_b t) -> sn_conn x = tk_conn h -> q2_stream (sn_ask x) <> p2_stream (tk_rs h)) ->
  forall o, ~ For_ (UpB t) (Rec t) (tk_conn h) (At h) o.
Proof.
  intros R N No o (q & A & (x & I & C & Eq & _)). apply conn3_answers in A as (i & f & z & la & h' & _ & _ & E & Eq' & _). rewrite Eq' in Eq. injection E as E _. injection Eq as Eq. apply (No _ I C). congruence.
Qed.
End Three.
End Hands.

(** ** Any before, any behind *)
Record before := Before { bf_F : front; bf_0 : f_st bf_F; bf_L : Type; bf_Dn : list (f_ev bf_F) -> @fact nat bf_L -> Prop; bf_Stood : list (f_ev bf_F) -> f_rs bf_F -> @spot bf_L -> Prop;
  bf_Asked : list (f_ev bf_F) -> nat -> @spot bf_L -> Prop; bf_Q : @spot bf_L -> Prop; bf_ok : Down_ok bf_F bf_0 bf_Dn bf_Stood bf_Asked bf_Q }.
Record behind := Behind { bh_B : back; bh_L : Type; bh_Up : list (b_ev bh_B) -> @fact nat bh_L -> Prop; bh_q : b_loc bh_B -> @spot bh_L; bh_p : b_loc bh_B -> @spot bh_L;
  bh_Q : @spot bh_L -> Prop; bh_ok : Up_ok_ bh_B bh_Up bh_q bh_Q }.
(** What an endpoint of each version is configured with. *)
Record config := Config { cf_client : ccfg; cf_server : scfg; cf_policy : HFHpack.policy; cf_limit : Z }.
Definition before_of (k : config) (v : version) : before := match v with
  | Http1 => Before (h1_front (cf_client k) (cf_server k)) jfresh _ _ _ _ _ (down1_ok (cf_client k) (cf_server k))
  | Http2 => Before (h2_front (cf_policy k) (cf_limit k)) hst0 _ _ _ _ _ (down2_ok (cf_policy k) (cf_limit k))
  | Http3 => Before h3_front hst30 _ _ _ _ _ down3_ok end.
Definition behind_of (k : config) (v : version) : behind := match v with
  | Http1 => Behind (h1_back (cf_client k) (cf_server k)) _ (Facts1 (cf_client k) (cf_server k)) req_at1 rsp_at1 _ (up1_ok (cf_client k) (cf_server k))
  | Http2 => Behind (h2_back (cf_policy k) (cf_limit k)) _ Conn2 req_at rsp_at _ (up2_ok (cf_policy k) (cf_limit k))
  | Http3 => Behind h3_back _ Up3_ req_at3 rsp_at3 _ up3_ok end.
Section Pairs.
Variables (a : before) (b : behind) (G : plan (bf_F a) (bh_B b)).
Local Abbreviation Run := (BRun G (bf_0 a)).
Local Abbreviation event := (bev (bf_F a) (bh_B b)).
Definition down_facts (t : list event) := bf_Dn a (downs_b t).
Definition up_facts (t : list event) (c : nat) := bh_Up b (ups_b c t).
Definition sent_for (t : list event) := SentB (bf_F a) (bh_B b) (bh_q b) t.
Definition given_from (t : list event) := GivenB (bf_F a) (bh_B b) (bf_Stood a) (bh_p b) t.
Definition whole_ (t : list event) := AllB (bf_F a) (bh_B b) (bf_Dn a) (bf_Stood a) (bf_Asked a) (bh_Up b) (bh_q b) (bh_p b) t.
Definition in_step_b (t : list event) := InStepB (bf_F a) (bh_B b) (bf_Dn a) (bf_Stood a) (bh_Up b) (bh_q b) (bh_p b) t.
Definition answers_for (t : list event) (h : taken (bh_B b)) (o : Origin nat) := For_ (up_facts t) (sent_for t) (tk_conn h) (bh_p b (b_from (bh_B b) (tk_rs h))) o.
Theorem pairs_is t s : Run t s -> (in_step_b t <-> Core (whole_ t) /\ Known (whole_ t)).
Proof. exact (run_is _ _ G _ _ _ _ _ _ _ _ _ (bf_ok a) (bh_ok b) t s). Qed.
Theorem pairs_exact t s : Run t s -> (Core (whole_ t) <-> No_clash_ (down_facts t) (up_facts t) (sent_for t) (given_from t)).
Proof. exact (run_exact _ _ G _ _ _ _ _ _ _ _ _ (bf_ok a) (bh_ok b) t s). Qed.
Theorem pairs_wrong t s x src h m q o : Run t s -> In (x, src) (gives_b t) -> bf_Stood a (downs_b t) x m -> hand_b _ _ t src = Some h -> down_facts t (Answers m q) -> answers_for t h o -> o <> ClientRequest (fst (f_at (bf_F a) x)) -> ~ Core (whole_ t).
Proof. exact (run_wrong _ _ G _ _ _ _ _ _ _ _ _ (bf_ok a) (bh_ok b) t s x src h m q o). Qed.
Theorem pairs_astray t x src h m q : In (x, src) (gives_b t) -> bf_Stood a (downs_b t) x m -> hand_b _ _ t src = Some h -> down_facts t (Answers m q) -> up_facts t (tk_conn h) (Stray (bh_p b (b_from (bh_B b) (tk_rs h)))) -> ~ Core (whole_ t).
Proof. exact (run_astray _ _ _ _ _ _ _ _ t x src h m q). Qed.
Theorem pairs_unknown t s x src h m q : Run t s -> In (x, src) (gives_b t) -> bf_Stood a (downs_b t) x m -> hand_b _ _ t src = Some h -> down_facts t (Answers m q) -> (forall o, ~ answers_for t h o) -> ~ in_step_b t /\ (Core (whole_ t) -> ~ Known (whole_ t)).
Proof. exact (run_unknown _ _ G _ _ _ _ _ _ _ _ _ (bf_ok a) (bh_ok b) t s x src h m q). Qed.
Theorem pairs_twice t s x x' src src' h m m' q q' o : Run t s -> In (x, src) (gives_b t) -> bf_Stood a (downs_b t) x m -> hand_b _ _ t src = Some h -> down_facts t (Answers m q) ->
  In (x', src') (gives_b t) -> bf_Stood a (downs_b t) x' m' -> hand_b _ _ t src' = Some h -> down_facts t (Answers m' q') -> fst (f_at (bf_F a) x) <> fst (f_at (bf_F a) x') -> answers_for t h o -> ~ Core (whole_ t).
Proof. exact (run_twice _ _ G _ _ _ _ _ _ _ _ _ (bf_ok a) (bh_ok b) t s x x' src src' h m m' q q' o). Qed.
Theorem pairs_right t s x src h m q : Run t s -> in_step_b t -> In (x, src) (gives_b t) -> bf_Stood a (downs_b t) x m -> hand_b _ _ t src = Some h -> down_facts t (Answers m q) ->
  bf_Asked a (downs_b t) (fst (f_at (bf_F a) x)) q /\ exists y k v, In y (sends_b t) /\ sn_conn y = tk_conn h /\ up_facts t (tk_conn h) (Answers (bh_p b (b_from (bh_B b) (tk_rs h))) (bh_q b (b_at (bh_B b) (sn_ask y)))) /\
    sn_src y = Some k /\ nth_error (holds_b t) k = Some (fst (f_at (bf_F a) x), v) /\ pl_send G v (sn_ask y).
Proof. exact (run_right _ _ G _ _ _ _ _ _ _ _ (bf_ok a) t s x src h m q). Qed.
End Pairs.
