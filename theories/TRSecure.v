(** * SD-2.0: the stronger condition over the nine pairs (SD2-F41)

    One condition for an intermediary with any version of HTTP on either
    side ([Secure_b]): the facts satisfy the core; what must be known is
    known; each message that an end of any connection held to be whole was
    held so on grounds ([End_down], [End_up]); and each response in hand was
    given on grounds for whose it is ([TRWhose.Justified_o]).

    With HTTP/3 behind the intermediary the connection is HF-X's with the
    reader's own acts ([HFXBackH3Done.h3_done_back]), since the end that
    may declare too soon is there the intermediary itself.
    - [behind_done]: the three versions behind it, that one included.
    - [secure_is]: the condition is that all is in step, and the grounds.
    - [unjust_stays_b]: without its grounds an execution does not come to
      satisfy it by going on.
    - [secure_filed]: nothing is given for another's request; with
      [secure_when]: and at the time of each giving the intermediary's own
      records said for whom it was.
    - [ends_ruled]: on HTTP/1.1 and HTTP/2 the rules of every execution see
      to the grounds for the end; only HTTP/3 has them checked.
    - [origins_ruled]: with HTTP/1.1 or HTTP/2 behind it, the intermediary
      has by its rules some origin on record for each response it gives,
      and only whether it is the right one is to be checked; with HTTP/3
      there may be none ([TRWhoseEx.ahead_astray]), and the core is broken
      then.
    - [nine_secure]: each of the nine pairs has an execution that satisfies
      it, and one on the same connections, event for event, that does not. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx HFXBack HFXBackH1 HFXBackH2 HFXBackH3 HFXBackH3Done TRSafe TRCommon TROrigin TRHop TRStreams TRVia2 TRConn3 TRVia3 TRVia3Ex TRJust TRJustOne TRJustTwo TRJustVia2 TRJustEx TRCross TRTalk TRNine TRNineEx TRBack TRBackKinds TRBackPlay TRBackEx TRWhose TRWhoseKinds TRWhoseEx TRWhoseStream.
From FvHttp Require HFXH3Free HFH3Control QARead.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Theorem up3d_ok : Up_ok_ h3_done_back Conn3 req_at3 req3.
Proof.
  constructor.
  - intros l b _. exact (talk3 _).
  - intros l b a _ I. rewrite asks_done in I. exists (q2_stream a). split; [exact (asks_req _ _ I)|reflexivity].
  - apply req_apart3.
  - exact h3_done_once.
Qed.
Definition behind_done (k : config) (v : version) : behind := match v with
  | Http1 => behind_of k Http1 | Http2 => behind_of k Http2
  | Http3 => Behind h3_done_back _ Conn3 req_at3 rsp_at3 _ up3d_ok end.
Definition takes_ (k : config) (v : version) : let B := bh_B (behind_done k v) in list (b_ask B) -> b_rs B -> b_ask B -> Prop :=
  match v with Http1 => Takes1 | Http2 => Takes_ | Http3 => Takes_ end.
Lemma takes3d_ok : Takes_ok h3_done_back Takes_.
Proof. constructor; [intros l l' r a [I E]; split; [apply in_or_app; auto|exact E]|]. intros l s r a a' _ [_ E] [_ E']. cbn. congruence. Qed.
Lemma takes_right k v : Takes_ok (bh_B (behind_done k v)) (takes_ k v).
Proof. destruct v; [exact (takes1_ok _ _)|exact (takes2_ok _ _)|exact takes3d_ok]. Qed.
Definition End_down (k : config) (v : version) : list (f_ev (bf_F (before_of k v))) -> Prop :=
  match v with Http1 => fun l => Justified1 (cf_server k) l | Http2 => fun l => Justified2 (conn_of l) | Http3 => fun l => Justified3 (cevs_of l) end.
Definition End_up (k : config) (v : version) : list (b_ev (bh_B (behind_done k v))) -> Prop :=
  match v with Http1 => fun l => Justified1 (cf_server k) l | Http2 => Justified2 | Http3 => Justified3 end.

Section Pair.
Variables (k : config) (vd vu : version).
Local Abbreviation a := (before_of k vd).
Local Abbreviation b := (behind_done k vu).
Variable G : plan (bf_F a) (bh_B b).
Local Abbreviation Run := (BRun G (bf_0 a)).
Local Abbreviation event := (bev (bf_F a) (bh_B b)).
Definition Grounds_b (t : list event) : Prop := End_down k vd (downs_b t) /\ (forall c, End_up k vu (ups_b c t)) /\ Justified_o _ _ (takes_ k vu) t.
Definition Secure_b (t : list event) : Prop := Core (whole_ a b t) /\ Known (whole_ a b t) /\ Grounds_b t.
Theorem secure_is t s : Run t s -> (Secure_b t <-> in_step_b a b t /\ Grounds_b t).
Proof. intros R. rewrite (pairs_is a b G t s R). unfold Secure_b. tauto. Qed.
Lemma just2_prefix t t' : Justified2 (t ++ t') -> Justified2 t. Proof. intros _. apply just2_all. Qed.
Lemma end_down_prefix l l' : End_down k vd (l ++ l') -> End_down k vd l.
Proof. unfold End_down. destruct vd; [apply just1_prefix|intros _; apply just2_all|]. rewrite cevs_app. apply just_prefix. Qed.
Lemma end_up_prefix l l' : End_up k vu (l ++ l') -> End_up k vu l.
Proof. unfold End_up. destruct vu; [apply just1_prefix|intros _; apply just2_all|apply just_prefix]. Qed.
Theorem unjust_stays_b t t' : ~ Grounds_b t -> ~ Grounds_b (t ++ t') /\ ~ Secure_b (t ++ t').
Proof.
  intros N. assert (N' : ~ Grounds_b (t ++ t')).
  { intros (D & U & O). apply N. destruct (records_stay _ _ t t') as (_ & _ & _ & _ & Ed & Eu). split; [rewrite Ed in D; exact (end_down_prefix _ _ D)|]. split; [intros c; specialize (U c); rewrite Eu in U; exact (end_up_prefix _ _ U)|exact (just_o_prefix _ _ _ _ _ O)]. }
  split; [exact N'|]. intros (_ & _ & Gr). exact (N' Gr).
Qed.
Theorem secure_filed t s x src h m q o : Run t s -> Secure_b t -> In (x, src) (gives_b t) -> bf_Stood a (downs_b t) x m -> hand_b _ _ t src = Some h -> down_facts a b t (Answers m q) -> answers_for a b t h o -> o = ClientRequest (fst (f_at (bf_F a) x)).
Proof.
  intros R (C & _) I S H A Fo. assert (Dec : {o = ClientRequest (fst (f_at (bf_F a) x))} + {o <> ClientRequest (fst (f_at (bf_F a) x))}) by (repeat decide equality). destruct Dec as [E|N]; [exact E|]. destruct (pairs_wrong a b G t s x src h m q o R I S H A Fo N C).
Qed.
Theorem secure_when t t1 e srcs t2 x src h : Secure_b t -> t = t1 ++ BGive e srcs :: t2 -> In (x, src) (combine (f_puts (bf_F a) e) srcs) -> hand_b _ _ t1 src = Some h ->
  Whose _ _ (takes_ k vu) t1 h (ClientRequest (fst (f_at (bf_F a) x))).
Proof. intros (_ & _ & _ & _ & J) E I H. exact (J _ _ _ _ _ _ E I _ H). Qed.
End Pair.

(** ** What the rules of an execution see to *)
Theorem ends_ruled k vd vu G t s : BRun (F := bf_F (before_of k vd)) (B := bh_B (behind_done k vu)) G (bf_0 (before_of k vd)) t s ->
  (vd <> Http3 -> End_down k vd (downs_b t)) /\ (vu <> Http3 -> forall c, End_up k vu (ups_b c t)).
Proof.
  intros R. split.
  - intros N. pose proof (down_part _ _ _ _ _ _ R) as D. destruct vd; [|apply just2_all|now destruct N]. apply frun_h1 in D. apply QARead.run_std in D. exact (just1_run _ _ _ _ D).
  - intros N c. destruct (up_part_all _ _ _ _ _ _ c R) as (w & U). destruct vu; [|apply just2_all|now destruct N]. apply conn_h1 in U. exact (just1_run _ _ _ _ U).
Qed.
Theorem origins_ruled k v : v <> Http3 -> Asked_first (bh_B (behind_done k v)) (takes_ k v).
Proof. intros N. destruct v; [exact (first1 _ _)|exact (first2 _ _)|now destruct N]. Qed.

(** ** Each pair has both *)
Definition upd_ (v : version) : Type := let b := behind_done kf v in Two_up (bh_B b) (bh_Up b) (bh_q b) (bh_p b).
Definition up3_d : upd_ Http3.
Proof.
  refine (Build_Two_up h3_done_back _ _ _ (heads3 ++ [say_d 0; fin_ 0; say_d 4; fin_ 4]) (fun b => Request2 (str3 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str3 b) 0 begun_) (fun a => q2_stream a =? 0) q3 m3 _ _ _ _ _ _ _).
  - exists (state_ (heads3 ++ [say_d 0; fin_ 0; say_d 4; fin_ 4])). split; [refine (crun_conn _ _ (goes_ _ _)); vm_compute; reflexivity|]. intros b. cbn [behind_done bh_B b_shows h3_done_back]. left. cbn [p2_stream p2_start p2_seen]. split; [now destruct b|]. exists (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end), false.
    split; [intros [|j] fs E0; [injection E0 as <-; exists (sec_ (str3 b) blk_ok), None; destruct b; (split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity])|discriminate E0]|]. split; [discriminate|]. destruct b; vm_compute; left; reflexivity.
  - cbn [behind_done bh_B]. rewrite asks_done. apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - apply sample3_of; [refine (conn3_core _ _ (goes_ _ _) _ _ _); [vm_compute; reflexivity|intros []; TRJustEx.sound3|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|apply in_turn; vm_compute; reflexivity|]. two3.
  - exact idle3.
Defined.
Definition upd_two (v : version) : upd_ v := match v with Http1 => up1 | Http2 => up2_h | Http3 => up3_d end.
Lemma takes_two v b : takes_ kf v (asks_of (bh_B (behind_done kf v)) (tu_l _ _ _ _ (upd_two v))) (tu_r _ _ _ _ (upd_two v) b) (tu_a _ _ _ _ (upd_two v) b).
Proof.
  destruct v.
  - cbn [takes_ behind_done behind_of bh_B kf cf_client cf_server upd_two]. unfold Takes1. rewrite asks_h1. destruct b; vm_compute; reflexivity.
  - exact (ta2 b).
  - cbn [takes_ behind_done bh_B upd_two]. rewrite asks_done. split; [|reflexivity]. destruct b; vm_compute; auto.
Qed.
Section Nine.
Variables vd vu : version.
Local Abbreviation a := (before_of kf vd).
Local Abbreviation b := (behind_done kf vu).
Definition anyd_ : plan (bf_F a) (bh_B b) := any_plan (bf_F a) (bh_B b).
Definition told_ (pick : bool -> bool) : list (bev (bf_F a) (bh_B b)) := played _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) pick.
End Nine.
Lemma ends_d3 vu pick : End_down kf Http3 (downs_b (told_ Http3 vu pick)).
Proof.
  destruct (played_records _ _ _ _ _ _ _ _ (down_two Http3) (upd_two vu) pick) as (W & _). unfold told_. rewrite W. cbn [End_down down_two td_l1 td_l2 down3]. refine (eq_ind_r Justified3 _ conn_three). apply groundsb_right. vm_compute. reflexivity.
Qed.
Lemma ends_u3 vd pick c : End_up kf Http3 (ups_b c (told_ vd Http3 pick)).
Proof.
  destruct (played_records _ _ _ _ _ _ _ _ (down_two vd) (upd_two Http3) pick) as (_ & U0 & Un & _). unfold told_. destruct c as [|c]; [rewrite U0|rewrite (Un (S c)) by lia]; apply groundsb_right; vm_compute; reflexivity.
Qed.
Theorem nine_ends vd vu pick : End_down kf vd (downs_b (told_ vd vu pick)) /\ forall c, End_up kf vu (ups_b c (told_ vd vu pick)).
Proof.
  destruct (played_run _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) pick) as (s & R). destruct (ends_ruled kf vd vu _ _ _ R) as [Ed Eu]. split.
  - destruct vd; [apply Ed; discriminate|apply Ed; discriminate|apply ends_d3].
  - destruct vu; [apply Eu; discriminate|apply Eu; discriminate|apply ends_u3].
Qed.
Theorem nine_secure vd vu : let a := before_of kf vd in let b := behind_done kf vu in let told_ := told_ vd vu in let anyd_ := anyd_ vd vu in (exists s, BRun anyd_ (bf_0 a) (told_ own_) s) /\ Secure_b kf vd vu (told_ own_) /\ (exists s, BRun anyd_ (bf_0 a) (told_ negb) s) /\ (forall l, ~ Secure_b kf vd vu (told_ negb ++ l)) /\ ~ Core (whole_ a b (told_ negb)) /\
  downs_b (told_ own_) = downs_b (told_ negb) /\ forall c, ups_b c (told_ own_) = ups_b c (told_ negb).
Proof.
  cbv zeta.
  destruct (played_run _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) own_) as (s & R). destruct (played_run _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) negb) as (s' & R'). split; [exists s; exact R|]. split; [|split; [exists s'; exact R'|split; [|split]]].
  - apply (secure_is kf vd vu _ _ _ R). split; [exact (played_right _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) own_ (fun _ => eq_refl))|]. destruct (nine_ends vd vu own_) as [Ed Eu]. split; [exact Ed|]. split; [exact Eu|]. exact (played_grounds _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) _ (takes_two vu) own_ (fun _ => eq_refl)).
  - intros l (_ & _ & _ & _ & J). exact (played_none _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) _ (takes_right kf vu) (uo_once _ _ _ _ (bh_ok (behind_done kf vu))) (takes_two vu) negb l true ltac:(discriminate) J).
  - exact (played_wrong _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) negb _ _ _ (bf_ok (before_of kf vd)) (bh_ok (behind_done kf vu)) true ltac:(discriminate)).
  - exact (played_same _ _ _ _ _ _ _ _ (down_two vd) (upd_two vu) own_ negb).
Qed.
