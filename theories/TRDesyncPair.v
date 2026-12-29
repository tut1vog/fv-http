(** * SD-2.0-X: the core and desync through an intermediary, with HTTP/1.1
      or HTTP/3 on either side (SD2-F50)

    A side of the intermediary is what [TRBack] asks of it, together with
    the deeds of its connection ([TRDesync]) and the connection's own
    theorem, that the core holds there exactly where there is no desync.

    - [sides_exact]: then it is so for the whole execution, whichever two
      sides are put together, where every response that is given for a
      request was made for some request on that connection
      ([Given_labelled]).
    - [down_one], [down_three]; [up_one], [up_three]: HTTP/1.1, under any
      rules for reading requests, and HTTP/3 are such sides, before the
      intermediary and behind it.
    - [one_labelled]: with HTTP/1.1 before the intermediary the last
      premise holds in every execution.  With HTTP/3 it is one: it leaves
      out that the intermediary gives a response on a stream before it has
      read anything of the request there ([three_labelled]).
    - [four_exact]: the four pairs.
    HTTP/2 is not among them: in the executions of HF-X both ends of such a
    connection cut and file alike, so nothing there could break the core,
    and to say that it is exact would say nothing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Front HFXBack HFXBackH1 HFXBackH2 HFXBackH3 HFXBackH3Done HFXH3Free HFXH3Units HFXH3Life QARead QABound TRCommon TROrigin TRHop TRStand TROnePlace TRConn3 TRVia3 TRCross TRTalk TRBack TRBackKinds TRDesync TRPledge TRDesyncVia TRDesyncThree TRExact3 TRKindEx TRSecure.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Record side_down := Side_down {
  dw_F : front; dw_0 : f_st dw_F; dw_L : Type; dw_K : list (f_ev dw_F) -> @fact nat dw_L -> Prop; dw_Stood : list (f_ev dw_F) -> f_rs dw_F -> @spot dw_L -> Prop;
  dw_Asked : list (f_ev dw_F) -> nat -> @spot dw_L -> Prop; dw_Q : @spot dw_L -> Prop; dw_ok : Down_ok dw_F dw_0 dw_K dw_Stood dw_Asked dw_Q;
  dw_E : list (f_ev dw_F) -> deed dw_L -> Prop; dw_Good : list (f_ev dw_F) -> Prop; dw_in : forall l d, dw_E l d -> inner d;
  dw_exact : forall l d, FRun dw_F dw_0 l d -> dw_Good l -> (~ Desync (dw_E l) <-> Core (dw_K l)) }.
Record side_up := Side_up {
  uw_B : back; uw_L : Type; uw_K : list (b_ev uw_B) -> @fact nat uw_L -> Prop; uw_q : b_loc uw_B -> @spot uw_L; uw_p : b_loc uw_B -> @spot uw_L; uw_Q : @spot uw_L -> Prop; uw_ok : Up_ok_ uw_B uw_K uw_q uw_Q;
  uw_E : list (b_ev uw_B) -> deed uw_L -> Prop; uw_Good : list (b_ev uw_B) -> Prop; uw_in : forall l d, uw_E l d -> inner d;
  uw_exact : forall l b, BConn uw_B l b -> uw_Good l -> (~ Desync (uw_E l) <-> Core (uw_K l));
  uw_made : forall l p q, uw_K l (Answers p q) <-> uw_E l (Made_at p q); uw_none : forall l p, uw_K l (Stray p) <-> uw_E l (Made_unasked p) }.

Section Sides.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)).
Local Abbreviation event := (bev (dw_F a) (uw_B b)).
Definition facts_all (t : list event) := AllB (dw_F a) (uw_B b) (dw_K a) (dw_Stood a) (dw_Asked a) (uw_K b) (uw_q b) (uw_p b) t.
Definition deeds_all (t : list event) := Deeds (dw_Asked a (downs_b t)) (SentB (dw_F a) (uw_B b) (uw_q b) t) (GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t) (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)).
Definition Given_labelled (t : list event) : Prop := forall m i w q0, GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t m i w -> dw_Asked a (downs_b t) i q0 -> exists q, dw_K a (downs_b t) (Answers m q).
Theorem sides_exact t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> (forall c, uw_Good b (ups_b c t)) -> Given_labelled t -> (Core (facts_all t) <-> ~ Desync (deeds_all t)).
Proof.
  intros R Gd Gu La. symmetry. refine (whole_exact _ _ _ _ _ (run_down _ _ G _ _ _ _ _ _ _ (dw_ok a) _ _ R) (run_up _ _ G _ _ _ _ (uw_ok b) _ _ R) (run_held _ _ G _ _ _ _ _ _ (dw_ok a) _ _ R) _ _ (dw_in a _) (fun c => uw_in b _) _ _ _ _ _).
  - exact (dw_exact a _ _ (down_part _ _ _ _ _ _ R) Gd).
  - intros c. destruct (up_part_all _ _ _ _ _ _ c R) as (u & U). exact (uw_exact b _ _ U (Gu c)).
  - intros c. exact (uw_made b _).
  - intros c. exact (uw_none b _).
  - exact La.
Qed.
End Sides.

(** ** HTTP/1.1 *)
Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Hypothesis Mo : Moves r.
Hypothesis St : Stops r.
Definition down_one : side_down.
Proof.
  refine (Side_down (h1_front_ r cc sc) jfresh _ _ _ _ _ (down1_rule r cc sc So Mo St) (deeds_ r cc sc) (fun _ => True) (inner1 r cc sc) _). intros l d R _. symmetry. exact (pledged_core r cc sc So _ _ (frun_rule _ _ _ _ _ R)).
Defined.
Definition up_one : side_up.
Proof.
  refine (Side_up (h1_back_ r cc sc) _ _ _ rsp_at1 _ (up1_rule r cc sc) (deeds_ r cc sc) (fun _ => True) (inner1 r cc sc) _ (answers_made r cc sc) (stray_unasked r cc sc)).
  intros l b C _. symmetry. exact (pledged_core r cc sc So _ _ (conn_rule _ _ _ _ _ C)).
Defined.
Theorem one_labelled b (G : plan (dw_F down_one) (uw_B b)) t s : BRun G (dw_0 down_one) t s -> Given_labelled down_one b t.
Proof.
  intros R m i w a (x & src & I & (-> & _) & -> & _) (d & p & Rb & Sb & _). assert (Ig : In x (gens (downs_b t))) by (change (In x (flat_map (f_puts (dw_F down_one)) (downs_b t))); rewrite <- (gives_put _ _ _ _ _ _ R); exact (in_map fst _ _ I)).
  destruct (stand_labelled _ _ _ So Mo _ _ _ _ Rb Ig Sb) as (a' & n & L). rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[g l] w0] & E & Ig). cbn in E. subst g. exists (true, a'). left. exact (W_for _ _ _ _ _ _ Ig L).
Qed.
End One.

(** ** HTTP/3 *)
(** Each end is of one mind with itself ([TRExact3]). *)
Definition Good3 (l : list cev) : Prop := One_way l /\ Done_then l /\ Full_frames l.
Lemma inner_three t d : deeds3 t d -> inner d.
Proof. intros []; exact I. Qed.
Lemma made_three t p q : Conn3 t (Answers p q) <-> deeds3 t (Made_at p q).
Proof. split; intros H; inversion H; subst; [eapply T_made|eapply N_for]; eassumption. Qed.
Lemma none_three t p : Conn3 t (Stray p) <-> deeds3 t (Made_unasked p).
Proof. split; intros H; inversion H; subst; [eapply T_unasked|eapply N_none]; eassumption. Qed.
Definition down_three : side_down.
Proof.
  refine (Side_down h3_front hst30 _ _ _ _ _ down3_ok (fun l => deeds3 (cevs_of l)) (fun l => Good3 (cevs_of l)) (fun l => inner_three _) _). intros l d R (A & B & C). destruct (front3_wire _ _ R) as (E & _ & W). rewrite E in W. symmetry. exact (exact3 _ _ W A B C).
Defined.
Definition up_three : side_up.
Proof.
  refine (Side_up h3_done_back _ _ _ rsp_at3 _ up3d_ok deeds3 Good3 inner_three _ made_three none_three). intros l b W (A & B & C). symmetry. exact (exact3 _ _ (conn_done _ _ W) A B C).
Defined.
Theorem three_labelled b (t : list (bev (dw_F down_three) (uw_B b))) : (forall m i w f, GivenB (dw_F down_three) (uw_B b) (dw_Stood down_three) (uw_p b) t m i w -> m = ((i, false), f) -> ~ Unasked_at (cevs_of (downs_b t)) i f) -> Given_labelled down_three b t.
Proof.
  intros H m i w a Gv _. pose proof Gv as (x & src & _ & (Rq & f & z & la & h & N & ->) & -> & _). eexists. refine (N_for _ (fst (f_at (dw_F down_three) x)) f z la h Rq (nth_error_In _ _ N) (H _ _ _ _ Gv eq_refl)).
Qed.

(** ** The four pairs *)
Section Four.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Definition down_ends (three : bool) : side_down := if three then down_three else down_one rd cd sd Sd Md Td.
Definition up_ends (three : bool) : side_up := if three then up_three else up_one ru cu su Su.
Theorem four_exact vd vu (G : plan (dw_F (down_ends vd)) (uw_B (up_ends vu))) t s : BRun G (dw_0 (down_ends vd)) t s -> dw_Good (down_ends vd) (downs_b t) -> (forall c, uw_Good (up_ends vu) (ups_b c t)) -> (vd = true -> Given_labelled (down_ends vd) (up_ends vu) t) ->
  (Core (facts_all (down_ends vd) (up_ends vu) t) <-> ~ Desync (deeds_all (down_ends vd) (up_ends vu) t)).
Proof.
  intros R Gd Gu La. refine (sides_exact _ _ G t s R Gd Gu _). destruct vd; [exact (La eq_refl)|exact (one_labelled rd cd sd Sd Md Td (up_ends vu) G t s R)].
Qed.
End Four.
