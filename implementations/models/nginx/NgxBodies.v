(** * DELTA64: the content of a body, received, taken and left

    On [NgxChunk.client_run], so for the origin and for the client side of
    the proxy, and for a body in either form.

    - [Form]: what the reader has at each moment is the content of the octets
      that it passed, from the place where the body starts ([body_forms]);
      if the body ended for it, it ended where the message ends;
    - [Ledger]: the events [Took] cover exactly the octets that the reader
      passed, and those of one request are all of one kind;
    - [ContentPresent]: the octet came and is content of the body.  Each of
      the three classes has it as a part, so none can be had by a denial
      alone;
    - [content_conserved]: what is present is processed, discarded or pending,
      and only one of these; [absent_no_class]: what is not present is none of
      them.  So a place that did not come ([not_come_no_class]), an octet of
      the chunk framing and a request without a body have no class.  The
      events [Covered] are of octets, the framing included ([class_came]);
    - [present_stays], [processed_stays], [discarded_stays],
      [completed_none_pending], [abandoned_stays_pending]: processed and
      discarded are for ever; a request that was read to its end has nothing
      pending; if the reading stopped in the middle, what came and waits is
      pending for ever, and nothing else becomes so;
    - [content_bounded]: the reader never holds more than 1 MiB of a chunked
      body;
    - [heads_run]: the head that the handler has is the head that was read.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From NginxFV Require SpecChunked SpecBodyCaller SpecRequestLine.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxContent NgxChunk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation blen := PL.blen.

(** ** Up to the handler *)
Definition Placed (s : cst) : Prop := match c_ph s with
  | PLine c => exists o, CL.Inv o c | PHost c k => (0 <= CL.c_d c <= blen (CL.c_w c) /\ 0 <= k <= blen (CL.cbuf c))%Z
  | PHead h => HI h | PPrh h k | PClose h k => HI h /\ (0 <= k + 1 <= blen (HSC.hbuf h))%Z | _ => True end.
Lemma line_pos c o k : CL.Inv o c -> RL.r_pos (line_call c) = Some k -> (0 <= k <= blen (CL.cbuf c))%Z.
Proof.
  intros (D & R & _) E. apply CL.reach_bound in R as (R1 & R2). unfold line_call, RL.parse in E. pose proof (RL.run_pos (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as P. rewrite length_skipn in P. unfold PL.blen in *.
  destruct (RL.run (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as [k' s|k' s|rc s]; cbn [RL.finish RL.r_pos] in E; [injection E as <-|injection E as <-|discriminate E]; lia.
Qed.
Section BODIES.
Variable cd : code.
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Local Abbreviation K0 := (cd_mem cd).
Local Abbreviation Run := (client_run cd).
Local Abbreviation Cl := (client cd).
Lemma placed_start K r q : Placed (start_in K r q).
Proof. exists (Z.of_nat (length K)). apply CL.inv_init. unfold PL.blen. rewrite length_app. lia. Qed.
Lemma placed_step s s' : Step s s' -> (forall h i, c_ph s <> PClose h i) -> Placed s -> Placed s'.
Proof.
  intros S N P. unfold Placed in *. destruct S; cbn [c_ph] in *; try exact I; try exact P; try contradiction.
  - destruct P as (o & P). exists o. exact (CL.inv_step _ _ _ P H).
  - destruct P as (o & P). split; [exact (proj1 P)|exact (line_pos _ _ _ P H0)].
  - destruct P as (D & K). exact (hi_start _ _ D K).
  - exact (proj1 (hi_step _ _ P H)).
  - exact (proj1 (hi_step _ _ P (HSC.HLine h k m H H0))).
  - exact (proj1 (hi_step _ _ P (HSC.HLine h k m H H0))).
  - split; [exact P|exact (empty_in _ _ _ P H)].
  - destruct (N h k eq_refl).
Qed.

(** ** The body, as far as it was read *)
Definition the_len (at0 : cst) : Z := Z.max 0 (Q.rq_cl (c_rq at0)).
Definition chunked (at0 : cst) : bool := (Q.rq_ch (c_rq at0) =? 1)%Z.
(** [at0] is the state at the handler: the body starts at [stands at0]. *)
Inductive Form (at0 c : cst) : Prop :=
| FNine v : c_ph at0 = PEnd (E09 v) -> c = at0 -> Form at0 c
| FChunk k : chunked at0 = true -> c_ph c = PChunk k -> Reads (stands at0) k -> Form at0 c
| FChunkEnd W p x : chunked at0 = true -> c_ph c = PEnd (EAcc W p x) -> (0 <= stands at0 < p /\ p <= blen W)%Z -> after d0 (WireBytes W (stands at0) p) = DFin -> x = ContentBytes d0 W (stands at0) p -> Form at0 c
| FShort e : chunked at0 = true -> c_ph c = PEnd e -> (forall W p x, e <> EAcc W p x) -> (0 <= stands at0 <= blen (got (PEnd e)))%Z -> Form at0 c
| FLen l : chunked at0 = false -> c_ph c = PLen l -> LI l -> (0 <= stands at0 <= stands c)%Z -> (0 <= BSC.l_rest l)%Z -> (stands c + BSC.l_rest l = stands at0 + the_len at0)%Z -> BSC.l_out l = WireBytes (BSC.l_w l) (stands at0) (stands c) -> Form at0 c
| FLenEnd W p x : chunked at0 = false -> c_ph c = PEnd (EAcc W p x) -> (0 <= stands at0)%Z -> p = (stands at0 + the_len at0)%Z -> (p <= blen W)%Z -> x = WireBytes W (stands at0) p -> Form at0 c.
Lemma form_start h i q r lh tr tr' : let s := St (PClose h i) q lh tr in Placed s -> Form s (St (body_of q h i) (with_keep q r) lh tr').
Proof.
  intros s ((D & X) & I). assert (Lb : blen (HSC.hbuf h) = (blen (HSC.h_w h) - HSC.h_d h)%Z) by (apply blen_skip; exact D). unfold body_of. destruct (Q.rq_ch q =? 1)%Z eqn:C; [|destruct (Q.rq_cl q <? 0)%Z eqn:L].
  - eapply FChunk; [exact C|reflexivity|]. unfold s. cbn [stands c_ph]. apply reads_start; [exact D|exact I].
  - eapply FLenEnd; [exact C|reflexivity|unfold s, the_len; cbn [stands c_ph c_rq]..|]; [lia|lia|lia|rewrite wire_none; reflexivity].
  - eapply FLen; [exact C|reflexivity|split; [exact D|exact I]|unfold s, the_len, stands; cbn..|]; [lia|lia|lia|]. unfold s, stands; cbn. rewrite wire_none. reflexivity.
Qed.
Lemma length_inv s s' : Step s s' -> (forall h i, c_ph s <> PClose h i) -> by_length s -> by_length s' -> exists c q ls tr, s = St (PLen c) q ls tr /\
  ((exists c', s' = St (PLen c') q ls tr /\ BSC.LStep c c') \/ (BSC.l_rest c = 0%Z /\ s' = St (PEnd (EAcc (BSC.l_w c) (BSC.l_d c + BSC.l_p c) (BSC.l_out c))) q ls tr)).
Proof.
  intros S N B B'. unfold by_length in *. destruct S; cbn [c_ph] in *; try contradiction; [do 4 eexists; split; [reflexivity|left; eauto]|do 4 eexists; split; [reflexivity|right; auto]].
Qed.
Lemma form_length at0 s s' : Step s s' -> (forall h i, c_ph s <> PClose h i) -> by_length s -> by_length s' -> Form at0 s -> Form at0 s' /\ (stands s <= stands s')%Z.
Proof.
  intros S N B B' F. destruct (length_inv _ _ S N B B') as (c & q & ls & tr & -> & [(c' & -> & X)|(E0 & ->)]); clear S N B B'.
  - destruct F as [v P Q|k C P _|W p x C P _ _ _|e C P _ _|l C P I R0 R1 R2 O|W p x C P _ _ _ _]; try discriminate P; [subst at0; discriminate P|]. injection P as <-. pose proof (fromL_step 0 c c' ltac:(destruct I; lia) I X) as (_ & _ & I' & _).
    pose proof I as (D & Pp). assert (Lb : blen (BSC.lbuf c) = (blen (BSC.l_w c) - BSC.l_d c)%Z) by (apply blen_skip; exact D).
    assert (G : (stands (St (PLen c) q ls tr) <= stands (St (PLen c') q ls tr))%Z) by (unfold stands; cbn; destruct X; cbn; lia). split; [|exact G].
    unfold stands in *. cbn [c_ph] in *. eapply FLen; [exact C|reflexivity|exact I'|unfold stands; cbn [c_ph]..]; destruct X as [c more|c t T1 T2|c Pf]; cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in *; try lia; change BSC.blen with blen in *.
    + rewrite wire_grow by lia. exact O.
    + rewrite O. unfold BSC.lbuf. replace (BSC.seg (skipn (Z.to_nat (BSC.l_d c)) (BSC.l_w c)) (BSC.l_p c) (BSC.l_p c + t)) with (WireBytes (BSC.l_w c) (BSC.l_d c + BSC.l_p c) (BSC.l_d c + (BSC.l_p c + t))); [symmetry; apply wire_app; lia|].
      unfold WireBytes, BSC.seg. rewrite skipn_plus by lia. do 2 f_equal; lia.
    + rewrite Z.add_0_r. exact O.
  - destruct F as [v P Q|k C P _|W p x C P _ _ _|e C P _ _|l C P I R0 R1 R2 O|W p x C P _ _ _ _]; try discriminate P; [subst at0; discriminate P|]. injection P as <-. unfold stands in *. cbn [c_ph] in *. split; [|lia].
    destruct I as (D & Pp). assert (Lb : blen (BSC.lbuf c) = (blen (BSC.l_w c) - BSC.l_d c)%Z) by (apply blen_skip; exact D).
    eapply FLenEnd; [exact C|reflexivity|unfold stands; lia..|exact O].
Qed.
Lemma form_chunks at0 s s' : Step s s' -> in_chunks s -> in_chunks s' \/ whole s' -> Form at0 s -> Form at0 s' /\ (place s <= place s')%Z.
Proof.
  intros S C W F. destruct (chunk_inv _ _ _ S C W) as (c & P & _ & _ & A). destruct F as [v P0 ->|k Ch Pk R|W0 p x _ P' _ _ _|e _ P' _ _|l _ P' _ _ _ _ _|W0 p x _ P' _ _ _ _]; rewrite P in *; try discriminate; try congruence.
  injection Pk as <-. unfold place. rewrite P. destruct A as [(c' & P' & X)|(kb & sz & E & P')]; rewrite P'.
  - pose proof (reads_step _ _ _ R X) as R'. split; [exact (FChunk _ _ c' Ch P' R')|]. destruct X as [c more|c k q1 sz1 A|c k q1 sz1 A|c t Q R1 T|c Pf]; unfold stands_k; cbn [BSC.k_d BSC.k_p]; try lia; pose proof (chunk_pos _ _ _ _ _ _ _ _ _ A); lia.
  - destruct (reads_end _ _ _ _ R E) as (L & Fi & O & _). split; [|unfold stands; rewrite P'; lia]. eapply FChunkEnd; [exact Ch|exact P'| |exact Fi|exact O]. destruct (re_from _ _ R). lia.
Qed.
Lemma form_whole at0 c : Form at0 c -> whole c -> (place c <= blen (got (c_ph c)))%Z /\ ((exists v, c_ph at0 = PEnd (E09 v)) -> c <> at0).
Proof.
  intros F W. split; [|intros (v & E) ->; destruct W as (w & p & x & W); rewrite E in W; discriminate W]. rewrite (place_whole _ W). destruct W as (w & p & x & W). unfold stands. rewrite W. destruct F as [v P ->|k _ P _|W0 p0 x0 _ P L _ _|e _ P N _|l _ P _ _ _ _ _|W0 p0 x0 _ P L _ L' _]; rewrite W in P; try discriminate P; injection P as <-; subst; cbn [got]; [lia|destruct (N w p x eq_refl)|exact L'].
Qed.

(** ** The invariant of the current request *)
Definition Kept_ctl (k : ctl) : Prop := k_call k = NotCalled -> k_disc k = false /\ k_read k = false.
Record Body (s : st) : Prop := mkBody {
  bo_early : forall o, s_cur s = Some o -> o_hand o = false -> o_left o = true /\ Placed (o_c o);
  bo_late : forall o, s_cur s = Some o -> o_hand o = true -> exists at0, o_at o = Some at0 /\ Form at0 (o_c o) /\ (o_left o = false -> exists ls l, s_lives s = ls ++ [l] /\ l_end l = o_c o /\ l_at l = at0);
  bo_lives : forall l, In l (s_lives s) -> Form (l_at l) (l_end l) /\ (whole (l_end l) \/ exists v, c_ph (l_end l) = PEnd (E09 v));
  bo_ctl : Kept_ctl (s_ctl s) }.
Lemma kept_same k k' : k_call k' = k_call k -> (k_disc k = false -> k_disc k' = false) -> (k_read k = false -> k_read k' = false) -> Kept_ctl k -> Kept_ctl k'.
Proof. unfold Kept_ctl. intros -> A B H E. destruct (H E). auto. Qed.
Lemma kept_final k a b : Kept_ctl k -> Kept_ctl (final k a b). Proof. unfold final. destruct (k_cnt k =? 1); apply kept_same; auto. Qed.
Lemma kept_ended k : Kept_ctl (ended k). Proof. intros _. auto. Qed.
Lemma kept_gone k : Kept_ctl k -> Kept_ctl (gone k). Proof. unfold Kept_ctl, gone. cbn. destruct (k_call k); cbn; try discriminate. intros H E. split; [reflexivity|apply H, E]. Qed.
Lemma kept_again k h : Kept_ctl (again k h). Proof. destruct h; intros E; discriminate E. Qed.
Lemma body0 : Body s0. Proof. split; try (intros; discriminate); [intros l []|intros _; auto]. Qed.
Lemma work_at k : at_work k -> Kept_ctl k -> k_call k <> NotCalled.
Proof. intros (_ & [(h & E)|[E|E]]) K N; [congruence|destruct (K N); congruence|destruct (K N); congruence]. Qed.
Lemma body_side s s' : side cd s s' -> Body s -> Body s'.
Proof.
  intros S [A B L K]. destruct S; (split; cbn [s_cur s_lives s_ctl] in *; [| |try exact L|]).
  all: try exact A. all: try exact B. all: try exact K.
  all: try (apply kept_final; exact K). all: try (apply kept_gone; exact K). all: try apply kept_ended. all: try apply kept_again. all: try (intros X; discriminate X). all: try (intros _; split; reflexivity).
  all: try (intros o1 [= <-] Hh; cbn [o_hand o_left o_c o_at] in *; try discriminate Hh; first [exact (A _ eq_refl Hh)|exact (B _ eq_refl Hh)|exact (B _ eq_refl eq_refl)]).
  all: try (intros o1 X; discriminate X).
  - intros o [= <-] _. split; [reflexivity|]. destruct H; apply placed_start.
  - intros o [= <-] _. destruct (A _ eq_refl eq_refl) as (A1 & A2). split; [exact A1|exact (placed_step _ _ H H0 A2)].
  - intros o [= <-] _. exists s. destruct (A _ eq_refl eq_refl) as (A1 & A2). cbn [o_left o_at o_c] in *. split; [reflexivity|]. split; [apply form_start; exact A2|congruence].
  - intros o [= <-] _. destruct (B _ eq_refl eq_refl) as (at1 & Ea & Fa & _). cbn [o_at o_c o_left] in *. exists at1. split; [exact Ea|]. split; [exact (proj1 (form_length _ _ _ H H0 H2 H3 Fa))|discriminate].
  - intros o [= <-] _. destruct (B _ eq_refl eq_refl) as (at1 & [= <-] & Fa & _). cbn [o_at o_c o_left] in *. exists at0. split; [reflexivity|]. split; [exact Fa|]. intros _. do 2 eexists. split; [reflexivity|]. split; reflexivity.
  - intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (L _ I)|]. destruct (B _ eq_refl eq_refl) as (at1 & [= <-] & Fa & _). cbn [l_at l_end o_c] in *. auto.
Qed.
Lemma body_chunk s s' : chunk cd s s' -> Body s -> Body s'.
Proof.
  intros S [A B L K]. destruct S; (split; cbn [s_cur s_lives s_ctl] in *; [| |exact L|]).
  all: try exact K. all: try apply kept_again. all: try (intros X; discriminate X). all: try (intros o1 X; discriminate X). all: try exact A. all: try exact B. all: try (intros o1 [= <-] X; discriminate X).
  - intros o [= <-] _. exists s. destruct (A _ eq_refl eq_refl) as (A1 & A2). cbn [o_left o_at o_c] in *. split; [reflexivity|]. split; [apply form_start; exact A2|congruence].
  - intros _. split; reflexivity.
  - intros o [= <-] _. destruct (B _ eq_refl eq_refl) as (at1 & [= <-] & Fa & _). cbn [o_at o_c o_left] in *. exists at0. split; [reflexivity|]. split; [exact (proj1 (form_chunks _ _ _ H H1 H2 Fa))|discriminate].
  - intros o [= <-] _. destruct (B _ eq_refl eq_refl) as (at1 & [= <-] & Fa & _). cbn [o_at o_c o_left] in *. exists at0. split; [reflexivity|]. split; [|discriminate]. destruct (refuses_body_step cd _ _ _ _ _ q lh tr H) as (_ & G & N & _).
    destruct Fa as [v P0 <-|k0 Ch Pk R|W0 p x _ P' _ _ _|e0 _ P' _ _|l _ P' _ _ _ _ _|W0 p x _ P' _ _ _ _]; try discriminate. injection Pk as <-. eapply FShort; [exact Ch|reflexivity|exact N|]. rewrite G. destruct (re_from _ _ R). pose proof (kbuf_len _ (re_in _ _ R)). pose proof (blen_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))). lia.
  - unfold spoiled. destruct (k_disc k); [apply kept_gone; exact K|apply kept_ended].
  - intros _. split; reflexivity.
Qed.
Lemma body_client s s' : Cl s s' -> Body s -> Body s'.
Proof.
  intros [S|S|[(o & o' & E & E' & (Q1 & Q2 & Q3 & _ & Q5 & _)) _ _ _ Ct Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->] B; [exact (body_side _ _ S B)|exact (body_chunk _ _ S B)| | |destruct B as [A B L K]; split; assumption|].
  - destruct B as [A B L K]. split; rewrite ?Li, ?Ct; auto; intros x Ex H; rewrite E' in Ex; injection Ex as <-; rewrite ?Q1, ?Q2, ?Q3, ?Q5 in *; [exact (A _ E H)|exact (B _ E H)].
  - destruct B as [A B L K]. destruct S; (split; cbn [s_cur s_lives s_ctl] in *; [| |exact L|intros X; discriminate X]); intros o [= <-] X; try discriminate X; cbn [o_left o_c]; destruct (A _ eq_refl eq_refl) as (_ & A2); (split; [reflexivity|]).
    + destruct (refuses_step _ _ _ _ _ _ H) as (St & _ & N & _). exact (placed_step _ _ St N A2).
    + exact A2.
  - destruct B as [A B L K]. split; cbn [s_cur s_lives s_ctl] in *; [intros o [= <-] X; discriminate X| | |intros X; discriminate X].
    + intros o [= <-] _. exists s1. cbn. split; [reflexivity|]. split; [exact (FNine _ _ _ P eq_refl)|]. intros _. do 2 eexists. split; [reflexivity|]. split; reflexivity.
    + intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (L _ I)|]. cbn. split; [exact (FNine _ _ _ P eq_refl)|eauto].
Qed.
Theorem body_forms s : Run s -> Body s.
Proof. induction 1 as [|s s' _ IH S]; [exact body0|exact (body_client _ _ S IH)]. Qed.

(** ** What the events cover *)
Definition Covered (F : list oct_ev) (n : nat) (h : how) (z : Z) : Prop := exists a b, In (Took n h a b) F /\ (a <= z < b)%Z.
Lemma covered_app F G n h z : Covered (F ++ G) n h z <-> Covered F n h z \/ Covered G n h z.
Proof. unfold Covered. split; [intros (a & b & I & Z0); apply in_app_or in I as [I|I]; [left|right]; eauto|intros [(a & b & I & Z0)|(a & b & I & Z0)]; exists a, b; (split; [apply in_or_app; auto|exact Z0])]. Qed.
Lemma covered_one x y n h a b m h' z : Covered (came x y ++ took n h a b) m h' z <-> m = n /\ h' = h /\ (a <= z < b)%Z.
Proof.
  unfold Covered, came, took. split.
  - intros (u & v & I & Z0). apply in_app_or in I as [I|I]; [destruct (x <? y)%Z; [destruct I as [I|[]]; discriminate I|destruct I]|]. destruct (a <? b)%Z; [destruct I as [I|[]]; injection I as <- <- <- <-; auto|destruct I].
  - intros (-> & -> & Z0). exists a, b. split; [|exact Z0]. apply in_or_app. right. rewrite (proj2 (Z.ltb_lt a b)) by lia. left. reflexivity.
Qed.
Lemma covered_none G : (forall n h a b, ~ In (Took n h a b) G) -> forall n h z, ~ Covered G n h z.
Proof. intros H n h z (a & b & I & _). exact (H _ _ _ _ I). Qed.
Definition with_body (o : obj) : Prop := o_hand o = true /\ o_left o = true.
Record Ledger (s : st) : Prop := mkLedger {
  le_new : forall n h z, Covered (s_octs s) n h z -> n < length (s_lives s) \/ (n = length (s_lives s) /\ exists o, s_cur s = Some o /\ with_body o);
  le_one : forall n h h' z z', Covered (s_octs s) n h z -> Covered (s_octs s) n h' z' -> h = h';
  le_life : forall n l, nth_error (s_lives s) n = Some l -> forall z, (stands (l_at l) <= z < place (l_end l))%Z <-> exists h, Covered (s_octs s) n h z;
  le_cur : forall o at0, s_cur s = Some o -> with_body o -> o_at o = Some at0 -> (in_chunks (o_c o) \/ by_length (o_c o) -> forall z, (stands at0 <= z < place (o_c o))%Z <-> exists h, Covered (s_octs s) (length (s_lives s)) h z) /\
    forall h z, Covered (s_octs s) (length (s_lives s)) h z -> (stands at0 <= z < blen (got (c_ph (o_c o))))%Z;
  le_way : forall o h z, s_cur s = Some o -> with_body o -> Covered (s_octs s) (length (s_lives s)) h z -> h = way (s_ctl s) /\ k_call (s_ctl s) <> NotCalled }.
Lemma ledger0 : Ledger s0.
Proof. split; cbn; try discriminate; try (intros; match goal with H : Covered _ _ _ _ |- _ => destruct H as (a & b & [] & _) end). intros [|n] l E; discriminate E. Qed.
Lemma ledger_frame s s' : Ledger s -> s_lives s' = s_lives s -> (forall n h z, Covered (s_octs s') n h z <-> Covered (s_octs s) n h z) ->
  (forall o', s_cur s' = Some o' -> with_body o' -> exists o, s_cur s = Some o /\ with_body o /\ o_c o' = o_c o /\ o_at o' = o_at o) -> (forall o, s_cur s = Some o -> with_body o -> exists o', s_cur s' = Some o' /\ with_body o') ->
  (k_call (s_ctl s) <> NotCalled -> (exists o, s_cur s = Some o /\ with_body o) -> way (s_ctl s') = way (s_ctl s) /\ k_call (s_ctl s') <> NotCalled) -> Ledger s'.
Proof.
  intros [A B C D E] L O B1 B2 W. split; rewrite ?L.
  - intros n h z I. apply O in I. destruct (A _ _ _ I) as [X|(X & o & Y1 & Y2)]; [auto|right; split; [exact X|exact (B2 _ Y1 Y2)]].
  - intros n h h' z z' I J. apply O in I, J. exact (B _ _ _ _ _ I J).
  - intros n l N z. rewrite (C _ _ N z). split; intros (h & X); exists h; apply O; exact X.
  - intros o' at0 X1 X2 X3. destruct (B1 _ X1 X2) as (o & Y1 & Y2 & Y3 & Y4). rewrite Y3, Y4 in *. destruct (D _ _ Y1 Y2 X3) as (D1 & D2). split; [intros X z; rewrite (D1 X z); split; intros (h & V); exists h; apply O; exact V|intros h z V; apply O in V; exact (D2 _ _ V)].
  - intros o' h z X1 X2 V. destruct (B1 _ X1 X2) as (o & Y1 & Y2 & _). apply O in V. destruct (E _ _ _ Y1 Y2 V) as (E1 & E2). destruct (W E2) as (W1 & W2); [eauto|]. rewrite W1. auto.
Qed.
(** The reader goes on: from [c] to [c']. *)
Lemma ledger_read c c' sn rs mo kp bg at0 tb nx out g w t k ls E F d x y : Ledger (N (Some (Obj c true true sn rs mo kp bg (Some at0) tb)) nx out false g w t k ls E F) ->
  k_call k <> NotCalled -> in_chunks c \/ by_length c -> (stands at0 <= place c <= place c')%Z -> (place c' <= blen (got (c_ph c')))%Z -> (blen (got (c_ph c)) <= blen (got (c_ph c')))%Z ->
  Ledger (N (Some (Obj c' true true sn rs mo kp bg (Some at0) tb)) nx out false (g ++ d) w t k ls E (F ++ came x y ++ took (length ls) (way k) (place c) (place c'))).
Proof.
  intros [A B C D W] Nc Ic P1 P2 P3. cbn [s_cur s_lives s_octs s_ctl] in *. specialize (D _ _ eq_refl (conj eq_refl eq_refl) eq_refl) as (D1 & D2). specialize (D1 Ic). cbn [o_c] in *.
  assert (S : forall n h z, Covered (F ++ came x y ++ took (length ls) (way k) (place c) (place c')) n h z <-> Covered F n h z \/ (n = length ls /\ h = way k /\ (place c <= z < place c')%Z)) by (intros; rewrite covered_app, covered_one; reflexivity).
  assert (Wy : forall h z, Covered F (length ls) h z -> h = way k) by (intros h z V; exact (proj1 (W _ _ _ eq_refl (conj eq_refl eq_refl) V))).
  split; cbn [s_cur s_lives s_octs s_ctl].
  - intros n h z I. apply S in I as [I|(-> & _)]; [destruct (A _ _ _ I) as [X|(X & _)]; [auto|]|]; right; (split; [auto|]); eexists; (split; [reflexivity|split; reflexivity]).
  - intros n h h' z z' I J. apply S in I, J. destruct I as [I|(-> & -> & _)], J as [J|(Q & -> & _)]; [exact (B _ _ _ _ _ I J)|subst n; exact (Wy _ _ I)|symmetry; exact (Wy _ _ J)|reflexivity].
  - intros n l N z. assert (n < length ls) by (apply nth_error_Some; congruence). rewrite (C _ _ N z). split; intros (h & X); exists h; [apply S; auto|]. apply S in X as [X|(-> & _)]; [exact X|lia].
  - intros o at1 [= <-] _ [= <-]. cbn [o_c]. split.
    + intros _ z. split.
      * intros Z0. destruct (Z.lt_ge_cases z (place c)) as [L|G]; [|exists (way k); apply S; right; auto with zarith; lia]. destruct (proj1 (D1 z)) as (h & X); [lia|]. exists h. apply S. auto.
      * intros (h & X). apply S in X as [X|(_ & _ & X)]; [|lia]. assert (Y : exists h, Covered F (length ls) h z) by eauto. apply D1 in Y. lia.
    + intros h z X. apply S in X as [X|(_ & _ & X)]; [specialize (D2 _ _ X)|]; lia.
  - intros o h z [= <-] _ X. split; [|exact Nc]. apply S in X as [X|(_ & X & _)]; [exact (Wy _ _ X)|exact X].
Qed.
(** The handler gets the request: nothing of its body was taken. *)
Lemma ledger_start c c' lf sn rs mo kp kp' bg at0 tb nx out g w t k k' ls E F : Ledger (N (Some (Obj c false lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) -> (place c' <= stands c)%Z ->
  Ledger (N (Some (Obj c' true lf sn rs mo kp' bg (Some c) tb)) nx out false g w t k' ls E F).
Proof.
  intros [A B C D W] P. cbn [s_cur s_lives s_octs s_ctl] in *. assert (No : forall h z, ~ Covered F (length ls) h z) by (intros h z I; destruct (A _ _ _ I) as [X|(_ & o & [= <-] & X & _)]; [lia|discriminate X]).
  split; cbn [s_cur s_lives s_octs s_ctl].
  - intros n h z I. destruct (A _ _ _ I) as [X|(-> & _)]; [auto|destruct (No _ _ I)].
  - exact B.
  - exact C.
  - intros o at1 [= <-] _ [= <-]. cbn [o_c]. split; [intros _ z; split; [lia|intros (h & X); destruct (No _ _ X)]|intros h z X; destruct (No _ _ X)].
  - intros o h z [= <-] _ X. destruct (No _ _ X).
Qed.
(** The body is at its end. *)
Lemma ledger_end o o' nx out g w t k ls E F l nx' out' g' w' t' k' E' : Ledger (N (Some o) nx out false g w t k ls E F) -> o_left o' = false ->
  (forall z, (stands (l_at l) <= z < place (l_end l))%Z <-> exists h, Covered F (length ls) h z) -> Ledger (N (Some o') nx' out' false g' w' t' k' (ls ++ [l]) E' F).
Proof.
  intros [A B C D W] L H. cbn [s_cur s_lives s_octs s_ctl] in *. split; cbn [s_cur s_lives s_octs s_ctl].
  - intros n h z I. left. rewrite length_app. cbn. destruct (A _ _ _ I) as [X|(X & _)]; lia.
  - exact B.
  - intros n l0 N. destruct (Nat.lt_ge_cases n (length ls)) as [X|X]; [rewrite nth_error_app1 in N by exact X; exact (C _ _ N)|]. rewrite nth_error_app2 in N by exact X. destruct (n - length ls) as [|m] eqn:Q; [|destruct m; discriminate N]. injection N as <-. replace n with (length ls) by lia. exact H.
  - intros o1 at1 [= <-] (_ & X). congruence.
  - intros o1 h z [= <-] (_ & X). congruence.
Qed.
Lemma form_low at0 c : Form at0 c -> in_chunks c \/ by_length c -> (0 <= stands at0 <= place c /\ place c <= blen (got (c_ph c)))%Z.
Proof.
  intros F W. destruct F as [v P ->|k _ P R|W0 p x _ P L _ _|e _ P N _|l _ P I L _ _ _|W0 p x _ P L Q L' _]; [|set (z := stands at0) in *; clearbody z..]; unfold in_chunks, by_length, place, stands in *; rewrite P in *; cbn [got] in *; cbv beta iota in *.
  - destruct W as [(? & W)|[]]. discriminate W.
  - destruct (re_from _ _ R) as (R1 & R2). pose proof (kbuf_len _ (re_in _ _ R)). pose proof (blen_pos (skipn (Z.to_nat (BSC.k_p k)) (BSC.kbuf k))). lia.
  - lia.
  - destruct W as [(? & W)|W]; [discriminate W|]. destruct e; try contradiction. destruct (N _ _ _ eq_refl).
  - destruct I as (D & Pp). assert (Lb : blen (BSC.lbuf l) = (blen (BSC.l_w l) - BSC.l_d l)%Z) by (apply blen_skip; exact D). lia.
  - unfold the_len in Q. lia.
Qed.
Lemma got_grow s d s' : got (c_ph s') = got (c_ph s) ++ d -> (blen (got (c_ph s)) <= blen (got (c_ph s')))%Z.
Proof. intros ->. rewrite blen_app. pose proof (blen_pos d). lia. Qed.
Lemma whole_length s : whole s -> by_length s. Proof. intros (w & p & x & E). unfold by_length. rewrite E. exact I. Qed.
Lemma plain_events F G : (forall n h a b, ~ In (Took n h a b) G) -> forall n h z, Covered (F ++ G) n h z <-> Covered F n h z.
Proof. intros N n h z. rewrite covered_app. pose proof (covered_none G N n h z). tauto. Qed.
Lemma way_final k a b : way (final k a b) = way k /\ (k_call k <> NotCalled -> k_call (final k a b) <> NotCalled). Proof. unfold final, way. destruct (k_cnt k =? 1); auto. Qed.
Lemma way_back k : way (Ctl (k_cnt k) (came_back (k_call k)) (k_disc k) (k_read k) (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k)) = way k /\ (k_call k <> NotCalled -> came_back (k_call k) <> NotCalled).
Proof. unfold way. cbn. destruct (k_call k); split; auto; discriminate. Qed.
Local Ltac same_objs := first [intros o' [= <-] ?; eexists; split; [reflexivity|]; split; [assumption|]; split; reflexivity|intros o' [= <-] (? & ?); cbn [o_hand o_left] in *; congruence|intros o' ?; discriminate].
Local Ltac same_back := intros o0 [= <-] (? & ?); cbn [o_hand o_left] in *; first [congruence|eexists; split; [reflexivity|split; assumption]].
Lemma ledger_side s s' : side cd s s' -> Body s -> Ledger s -> Ledger s'.
Proof.
  intros S Bo Le. pose proof Le as Le0. pose proof Bo as [BA BB _ BK]. destruct S.
  all: try (apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|intros; first [reflexivity|apply plain_events; intros ? ? ? ? [Q|[]]; discriminate Q]|same_objs|same_back|]; intros Nc Cw; first [split; [reflexivity|exact Nc]|exact (conj (proj1 (way_final _ _ _)) (proj2 (way_final _ _ _) Nc))|exact (conj (proj1 (way_back _)) (proj2 (way_back _) Nc))|contradiction|idtac]; fail).
  all: cbn [s_cur s_lives s_octs s_ctl] in *.
  - apply (ledger_start s s' lf sn rs mo kp _ bg at0 tb nx out g w t k c1 ls E F Le). rewrite place_length by exact H0. unfold s, s', by_length, stands, body_of in *. cbn [c_ph] in *. destruct (Q.rq_ch q =? 1)%Z; [destruct H0|]. destruct (Q.rq_cl q <? 0)%Z; cbn; lia.
  - destruct (BB _ eq_refl eq_refl) as (a0 & Ea & Fa & _). cbn [o_at o_c] in *. subst at0. destruct (form_length _ _ _ H H0 H2 H3 Fa) as (Fa' & Mn). destruct (form_low _ _ Fa (or_intror H2)) as (L1 & L2). destruct (form_low _ _ Fa' (or_intror H3)) as (L3 & L4). rewrite <- (place_length _ H2), <- (place_length _ H3) in *.
    apply (ledger_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Le); [exact (work_at _ H4 BK)|auto|lia|exact L4|exact (got_grow _ _ _ H1)].
  - apply (ledger_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Le); [reflexivity|]. cbn [l_at l_end]. destruct Le as [_ _ _ D _]. exact (proj1 (D _ _ eq_refl (conj eq_refl eq_refl) eq_refl) (or_intror (whole_length _ H))).
  - apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|reflexivity|same_objs|same_back|]. intros _ _. unfold way, again. rewrite H0. destruct h; split; try reflexivity; discriminate.
  - apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|intros; apply plain_events; intros ? ? ? ? [Q|[]]; discriminate Q|same_objs|same_back|]. intros _ (o & [= <-] & (_ & X)). discriminate X.
  - apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|intros; apply plain_events; intros ? ? ? ? [Q|[]]; discriminate Q|same_objs|same_back|]. intros _ (o & [= <-] & (_ & X)). discriminate X.
  - apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|intros; apply plain_events; intros ? ? ? ? [Q|[]]; discriminate Q|intros o X Y; exists o; auto|intros o X Y; exists o; auto|auto].
Qed.
Lemma ledger_chunk s s' : chunk cd s s' -> Body s -> Ledger s -> Ledger s'.
Proof.
  intros S Bo Le. pose proof Le as Le0. pose proof Bo as [BA BB _ BK]. destruct S; cbn [s_cur s_lives s_octs s_ctl] in *.
  - apply (ledger_start s s' lf sn rs mo kp _ bg at0 tb nx out g w t k c1 ls E F Le). unfold s, s', place, stands, body_of. cbn [c_ph]. rewrite H0. unfold stands_k. cbn. lia.
  - destruct (BB _ eq_refl eq_refl) as (a0 & [= <-] & Fa & _). cbn [o_at o_c] in *. destruct (form_chunks _ _ _ H H1 H2 Fa) as (Fa' & Mn). assert (Ic : in_chunks s' \/ by_length s') by (destruct H2; auto using whole_length). destruct (form_low _ _ Fa (or_introl H1)) as (L1 & L2). destruct (form_low _ _ Fa' Ic) as (L3 & L4).
    apply (ledger_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Le); [exact (work_at _ H4 BK)|auto|lia|exact L4|exact (got_grow _ _ _ H0)].
  - apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|reflexivity|same_objs|same_back|]. intros _ _. unfold way, again. rewrite H0. destruct h; split; try reflexivity; discriminate.
  - destruct (BB _ eq_refl eq_refl) as (a0 & [= <-] & Fa & _). cbn [o_at o_c] in *. destruct (refuses_body_step cd _ _ _ _ _ q lh tr H) as (_ & G & N & _). assert (Nb : ~ (in_chunks (St (PEnd e) q lh tr) \/ by_length (St (PEnd e) q lh tr))) by (intros [(c0 & X)|X]; [discriminate X|unfold by_length in X; cbn in X; destruct e; try contradiction; exact (N _ _ _ eq_refl)]).
    destruct Le as [A B C D W]. cbn [s_cur s_lives s_octs s_ctl] in *. assert (Wy : way (spoiled k) = way k /\ (k_call k <> NotCalled -> k_call (spoiled k) <> NotCalled)) by (unfold spoiled, gone, ended, way; destruct (k_disc k), (k_call k); split; auto; discriminate).
    split; cbn [s_cur s_lives s_octs s_ctl]; [|exact B|exact C| |].
    + intros n h z1 J. destruct (A _ _ _ J) as [X|(X & _)]; [auto|]. right. split; [exact X|]. eexists. split; [reflexivity|split; reflexivity].
    + intros o at1 [= <-] _ [= <-]. cbn [o_c]. split; [intros X; destruct (Nb X)|]. change (got (c_ph (St (PEnd e) q lh tr))) with (got (PEnd e)). rewrite G. exact (proj2 (D _ _ eq_refl (conj eq_refl eq_refl) eq_refl)).
    + intros o h z1 [= <-] _ X. destruct (W _ _ _ eq_refl (conj eq_refl eq_refl) X) as (W1 & W2). rewrite (proj1 Wy). split; [exact W1|exact (proj2 Wy W2)].
  - apply (ledger_frame _ _ Le0); cbn [s_cur s_lives s_octs s_ctl]; [reflexivity|intros; apply plain_events; intros ? ? ? ? [Q|[]]; discriminate Q|same_objs|same_back|]. intros _ (o & [= <-] & (_ & X)). discriminate X.
Qed.
Lemma ledger_client s s' : Cl s s' -> Body s -> Ledger s -> Ledger s'.
Proof.
  intros [S|S|[(o & o' & E & E' & (Q1 & Q2 & Q3 & _ & Q5 & _)) _ _ _ Ct Li Oc]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->] B L; [exact (ledger_side _ _ S B L)|exact (ledger_chunk _ _ S B L)|..].
  - apply (ledger_frame _ _ L); [exact Li|rewrite Oc; reflexivity| | |rewrite Ct; auto].
    + intros x Ex (H1 & H2). rewrite E' in Ex. injection Ex as <-. exists o. unfold with_body. rewrite <- Q2, <- Q3. auto 6.
    + intros x Ex (H1 & H2). rewrite E in Ex. injection Ex as <-. exists o'. unfold with_body. rewrite Q2, Q3. auto.
  - apply (ledger_frame _ _ L); destruct S; cbn [s_cur s_lives s_octs s_ctl]; try reflexivity; try same_objs; try same_back; intros X; destruct (X eq_refl).
  - apply (ledger_frame _ _ L); cbn; [reflexivity|intros; apply plain_events; intros ? ? ? ? [Q|[]]; discriminate Q| | |auto]; intros o X Y; exists o; auto.
  - apply (ledger_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L); [reflexivity|]. cbn [l_at l_end]. intros z. unfold place, stands. rewrite P. split; [lia|]. intros (h & X). destruct (le_new _ L _ _ _ X) as [Y|(_ & o & [= <-] & Y & _)]; [cbn in Y; lia|discriminate Y].
Qed.
Theorem ledger_run s : Run s -> Ledger s.
Proof. induction 1 as [|s s' R IH S]; [exact ledger0|exact (ledger_client _ _ S (body_forms _ R) IH)]. Qed.

(** ** The content of a body *)
(** The places of the content that came, in the octets [W] of the request. *)
Definition content_places (at0 : cst) (W : list Z) : list Z :=
  if chunked at0 then ContentOrigin d0 W (stands at0) (blen W) else PlainOrigin (stands at0) (Z.min (stands at0 + the_len at0) (blen W)).
Lemma wire_rest W a : WireBytes W a (blen W) = skipn (Z.to_nat a) W.
Proof. unfold WireBytes, BSC.seg. apply firstn_all2. rewrite length_skipn. unfold PL.blen. lia. Qed.
Lemma places_grow at0 W d z : In z (content_places at0 W) -> In z (content_places at0 (W ++ d)).
Proof.
  unfold content_places. destruct (chunked at0).
  - unfold ContentOrigin. rewrite !wire_rest, skipn_app, marks_app, spots_app. intros I. apply in_or_app. auto.
  - unfold PlainOrigin. rewrite blen_app. pose proof (blen_pos d). set (m := Z.to_nat (Z.min (stands at0 + the_len at0) (blen W) - stands at0)). intros I.
    replace (Z.to_nat (Z.min (stands at0 + the_len at0) (blen W + blen d) - stands at0)) with (m + (Z.to_nat (Z.min (stands at0 + the_len at0) (blen W + blen d) - stands at0) - m)) by (unfold m; lia). rewrite repeat_app, spots_app. apply in_or_app. auto.
Qed.
(** Request [n] has its body from [at0] on, and [W] came. *)
Inductive BodyAt (s : st) (n : nat) (at0 : cst) (W : list Z) : Prop :=
| OfLife l : nth_error (s_lives s) n = Some l -> at0 = l_at l -> W = got (c_ph (l_end l)) -> BodyAt s n at0 W
| OfCur o : n = length (s_lives s) -> s_cur s = Some o -> with_body o -> o_at o = Some at0 -> W = got (c_ph (o_c o)) -> BodyAt s n at0 W.
(** At [z] there is an octet of the content of request [n], and it came. *)
Definition ContentPresent (s : st) (n : nat) (z : Z) : Prop := exists at0 W, BodyAt s n at0 W /\ In z (content_places at0 W).
(** No event is of [z].  This alone says nothing of [z]: it may not have come. *)
Definition Untaken (s : st) (n : nat) (z : Z) : Prop := forall h, ~ Covered (s_octs s) n h z.
Definition RequestContentProcessed (s : st) (n : nat) (z : Z) : Prop := ContentPresent s n z /\ Covered (s_octs s) n Processed z.
Definition RequestContentDiscarded (s : st) (n : nat) (z : Z) : Prop := ContentPresent s n z /\ Covered (s_octs s) n Discarded z.
Definition RequestContentPending (s : st) (n : nat) (z : Z) : Prop := ContentPresent s n z /\ Untaken s n z.
Lemma body_at_one s n at0 W at1 W1 : BodyAt s n at0 W -> BodyAt s n at1 W1 -> at0 = at1 /\ W = W1.
Proof.
  assert (Lt : forall l, nth_error (s_lives s) n = Some l -> n < length (s_lives s)) by (intros l E; apply nth_error_Some; congruence).
  intros [l E -> ->|o En E _ A ->] [l1 E1 -> ->|o1 En1 E1 _ A1 ->]; [|specialize (Lt _ E); lia|specialize (Lt _ E1); lia|]; rewrite E in E1; injection E1 as <-; [auto|]. rewrite A in A1. injection A1 as <-. auto.
Qed.
Lemma present_in s n at0 W z : BodyAt s n at0 W -> (ContentPresent s n z <-> In z (content_places at0 W)).
Proof. intros B. split; [intros (a & V & B1 & I); destruct (body_at_one _ _ _ _ _ _ B B1) as (-> & ->); exact I|intros I; exists at0, W; auto]. Qed.
Lemma covered_dec F n h z : Covered F n h z \/ ~ Covered F n h z.
Proof.
  induction F as [|e F IH]; [right; intros (a & b & [] & _)|]. change (e :: F) with ([e] ++ F). rewrite covered_app. destruct IH as [IH|IH]; [auto|].
  assert (D : Covered [e] n h z \/ ~ Covered [e] n h z); [|tauto]. destruct e as [m h' a b|a b|a b|m|]; try (right; intros (u & v & [I|[]] & _); discriminate I).
  destruct (Nat.eq_dec m n) as [->|M]; [|right; intros (u & v & [I|[]] & _); injection I as -> _ _ _; destruct (M eq_refl)]. assert (Hd : h' = h \/ h' <> h) by (destruct h, h'; auto; right; discriminate).
  destruct Hd as [->|Hd]; [|right; intros (u & v & [I|[]] & _); injection I as -> _ _; destruct (Hd eq_refl)]. destruct (Z.le_gt_cases a z); [destruct (Z.lt_ge_cases z b); [left; exists a, b; split; [left; reflexivity|lia]|]|]; right; intros (u & v & [I|[]] & X); injection I as -> ->; lia.
Qed.
(** Conservation: of three, exactly one. *)
Theorem content_conserved s n z : Run s -> ContentPresent s n z ->
  (RequestContentProcessed s n z /\ ~ RequestContentDiscarded s n z /\ ~ RequestContentPending s n z) \/ (~ RequestContentProcessed s n z /\ RequestContentDiscarded s n z /\ ~ RequestContentPending s n z) \/
  (~ RequestContentProcessed s n z /\ ~ RequestContentDiscarded s n z /\ RequestContentPending s n z).
Proof.
  intros R Pr. unfold RequestContentProcessed, RequestContentDiscarded, RequestContentPending, Untaken. pose proof (le_one _ (ledger_run _ R) n) as One. destruct (covered_dec (s_octs s) n Processed z) as [P|P], (covered_dec (s_octs s) n Discarded z) as [D|D].
  - discriminate (One _ _ _ _ P D).
  - left. split; [auto|]. split; [intros (_ & X); exact (D X)|]. intros (_ & X). exact (X _ P).
  - right. left. split; [intros (_ & X); exact (P X)|]. split; [auto|]. intros (_ & X). exact (X _ D).
  - right. right. split; [intros (_ & X); exact (P X)|]. split; [intros (_ & X); exact (D X)|]. split; [exact Pr|]. intros [|]; assumption.
Qed.
(** What is not there has no class. *)
Theorem absent_no_class s n z : ~ ContentPresent s n z -> ~ RequestContentProcessed s n z /\ ~ RequestContentDiscarded s n z /\ ~ RequestContentPending s n z.
Proof. intros N. split; [|split]; intros (X & _); exact (N X). Qed.
Lemma body_at_form s n at0 W : Run s -> BodyAt s n at0 W -> exists c, Form at0 c /\ W = got (c_ph c).
Proof.
  intros R B. pose proof (body_forms _ R) as Bo. destruct B as [l E -> ->|o -> E (H1 & H2) A ->]; [exists (l_end l); split; [exact (proj1 (bo_lives _ Bo _ (nth_error_In _ _ E)))|reflexivity]|].
  destruct (bo_late _ Bo _ E H1) as (a & A' & F & _). rewrite A in A'. injection A' as <-. eauto.
Qed.
(** Nothing is said to be taken that did not come, or that is not of the body. *)
Theorem class_came s n at0 W h z : Run s -> BodyAt s n at0 W -> Covered (s_octs s) n h z -> (stands at0 <= z < blen W)%Z.
Proof.
  intros R B C. pose proof (ledger_run _ R) as L. pose proof (body_forms _ R) as Bo. destruct B as [l E -> ->|o -> E X A ->]; [|exact (proj2 (le_cur _ L _ _ E X A) _ _ C)].
  assert (Y : exists h, Covered (s_octs s) n h z) by eauto. apply (le_life _ L _ _ E) in Y. destruct (bo_lives _ Bo _ (nth_error_In _ _ E)) as (F & [Wh|(v & P)]); [pose proof (proj1 (form_whole _ _ F Wh)); lia|]. unfold place in Y. rewrite P in Y. unfold stands in Y at 2. rewrite P in Y. destruct F as [v' P' Q| | |e _ _ _ G| |]; try congruence; [unfold stands in Y; rewrite <- Q, P in Y|]; lia.
Qed.
(** What is present came, and is behind the head. *)
Theorem present_came s n at0 W z : Run s -> BodyAt s n at0 W -> ContentPresent s n z -> (stands at0 <= z < blen W)%Z.
Proof.
  intros R B P. apply (present_in _ _ _ _ _ B) in P. destruct (body_at_form _ _ _ _ R B) as (c & F & _).
  assert (Lo : (0 <= stands at0)%Z) by (destruct F as [v P0 _|k _ _ X|? ? ? _ _ X _ _|? _ _ _ X|? _ _ _ X _ _ _|? ? ? _ _ X _ _ _]; [unfold stands; rewrite P0; lia|destruct (re_from _ _ X); lia|lia..]).
  pose proof (blen_pos W). unfold content_places in P. destruct (chunked at0).
  - unfold ContentOrigin in P. apply spots_in in P. rewrite marks_len, wire_rest, length_skipn in P. unfold PL.blen in *. lia.
  - unfold PlainOrigin in P. apply spots_in in P. rewrite repeat_length in P. lia.
Qed.
Corollary not_come_no_class s n at0 W z : Run s -> BodyAt s n at0 W -> (blen W <= z)%Z -> ~ RequestContentProcessed s n z /\ ~ RequestContentDiscarded s n z /\ ~ RequestContentPending s n z.
Proof. intros R B L. apply absent_no_class. intros P. pose proof (present_came _ _ _ _ _ R B P). lia. Qed.
(** Of one request all that is taken is taken in one way. *)
Theorem one_way s n z z' : Run s -> RequestContentProcessed s n z -> ~ RequestContentDiscarded s n z'.
Proof. intros R (_ & P) (_ & D). discriminate (le_one _ (ledger_run _ R) _ _ _ _ _ P D). Qed.
(** Where the reader stands: it has all content before, none behind. *)
Theorem pending_behind s o at0 z : Run s -> s_cur s = Some o -> with_body o -> o_at o = Some at0 -> in_chunks (o_c o) \/ by_length (o_c o) -> In z (content_places at0 (got (c_ph (o_c o)))) ->
  (RequestContentPending s (length (s_lives s)) z <-> (place (o_c o) <= z)%Z).
Proof.
  intros R E B A I J. destruct (le_cur _ (ledger_run _ R) _ _ E B A) as (D & _). specialize (D I z). destruct (body_at_form s (length (s_lives s)) at0 _ R (OfCur _ _ _ _ o eq_refl E B A eq_refl)) as (c & F & _).
  assert (Lo : (stands at0 <= z)%Z).
  { destruct (bo_late _ (body_forms _ R) _ E (proj1 B)) as (a & A' & F' & _). rewrite A in A'. injection A' as <-. destruct (form_low _ _ F' I) as (L1 & L2). unfold content_places in J. destruct (chunked at0); [apply origin_in in J; lia|]. unfold PlainOrigin in J. apply spots_in in J. lia. }
  assert (Pr : ContentPresent s (length (s_lives s)) z) by (do 2 eexists; split; [exact (OfCur _ _ _ _ o eq_refl E B A eq_refl)|exact J]).
  unfold RequestContentPending, Untaken. split; [intros (_ & X); destruct (Z.lt_ge_cases z (place (o_c o))) as [L|G]; [|exact G]; destruct (proj1 D (conj Lo L)) as (h & Y); destruct (X h Y)|]. intros G. split; [exact Pr|]. intros h Y. assert (Z1 : exists h, Covered (s_octs s) (length (s_lives s)) h z) by eauto. apply D in Z1. lia.
Qed.
(** A request that was read to its end has nothing pending. *)
Theorem completed_none_pending s n l z : Run s -> nth_error (s_lives s) n = Some l -> whole (l_end l) -> ~ RequestContentPending s n z.
Proof.
  intros R E Wh (J & P). apply (present_in _ _ _ _ _ (OfLife _ _ _ _ l E eq_refl eq_refl)) in J. pose proof (le_life _ (ledger_run _ R) _ _ E z) as D. destruct (bo_lives _ (body_forms _ R) _ (nth_error_In _ _ E)) as (F & _). assert (G : (stands (l_at l) <= z < place (l_end l))%Z); [|destruct (proj1 D G) as (h & X); exact (P h X)]. clear D P E.
  rewrite (place_whole _ Wh). destruct (form_low _ _ F (or_intror (whole_length _ Wh))) as (L1 & L2). rewrite (place_whole _ Wh) in *. destruct Wh as (W0 & p0 & x0 & Wh).
  unfold content_places in J. destruct F as [v Pv Q|k _ Pk _|W p x C Pk L Fi _|e _ Pe N _|k _ Pk _ _ _ _ _|W p x C Pk L Q L' _]; try congruence.
  - rewrite C in J. assert (Sp : stands (l_end l) = p) by (unfold stands; rewrite Pk; reflexivity). rewrite Sp in *. rewrite Pk in J, L2. cbn [got] in J, L2. destruct (content_app d0 W (stands (l_at l)) p (blen W)) as (_ & _ & O); [lia|lia|lia|]. rewrite Fi in O. rewrite O in J.
    apply in_app_or in J as [J|J]; [apply origin_in in J; lia|]. exfalso. unfold ContentOrigin in J. rewrite after_end_marks in J. destruct (spots_false _ _ _ J).
  - rewrite C in J. assert (Sp : stands (l_end l) = p) by (unfold stands; rewrite Pk; reflexivity). rewrite Sp in *. rewrite Pk in J. cbn [got] in J. unfold PlainOrigin in J. apply spots_in in J. rewrite repeat_length in J. unfold the_len in *. lia.
Qed.
(** So all its content was processed, or all was discarded. *)
Corollary completed_taken s n l z : Run s -> nth_error (s_lives s) n = Some l -> whole (l_end l) -> ContentPresent s n z -> RequestContentProcessed s n z \/ RequestContentDiscarded s n z.
Proof. intros R E Wh P. destruct (content_conserved _ _ _ R P) as [(X & _)|[(_ & X & _)|(_ & _ & X)]]; [auto..|]. destruct (completed_none_pending _ _ _ _ R E Wh X). Qed.
(** The octets of the content are what the reader has. *)
Theorem content_whole s l W p x : Run s -> In l (s_lives s) -> c_ph (l_end l) = PEnd (EAcc W p x) -> x = map (fun z => nth (Z.to_nat z) W 0%Z) (content_places (l_at l) W).
Proof.
  intros R I P. destruct (bo_lives _ (body_forms _ R) _ I) as (F & _). unfold content_places. destruct F as [v Pv Q|k _ Pk _|W1 p1 x1 C Pk L Fi O|e _ Pe N _|k _ Pk _ _ _ _ _|W1 p1 x1 C Pk L Q L' O]; try congruence.
  - rewrite Pk in P. injection P as -> -> ->. rewrite C, <- content_at by lia. destruct (content_app d0 W (stands (l_at l)) p (blen W)) as (_ & B & _); [lia|lia|lia|]. rewrite Fi in B. rewrite B, O. unfold ContentBytes at 3. rewrite after_end_marks, picks_false, app_nil_r. reflexivity.
  - rewrite Pk in P. injection P as -> -> ->. rewrite C, plain_content; [|unfold the_len in *; lia|lia]. rewrite O. f_equal. lia.
Qed.

(** ** For ever *)
Theorem class_stays s s' n h z : Cl s s' -> Covered (s_octs s) n h z -> Covered (s_octs s') n h z.
Proof. intros S (a & b & I & X). destruct (client_onward _ _ _ S) as (_ & _ & _ & M). exists a, b. split; [exact (more_in _ _ _ M I)|exact X]. Qed.
(** More octets of the request may come; what is content remains so. *)
Lemma body_at_on s s' n at0 W : Cl s s' -> BodyAt s n at0 W -> exists d, BodyAt s' n at0 (W ++ d).
Proof.
  intros S [l E -> ->|o -> E (H1 & H2) A ->].
  - exists []. rewrite app_nil_r. destruct (client_onward _ _ _ S) as (_ & (ls & L) & _). refine (OfLife _ _ _ _ l _ eq_refl eq_refl). rewrite L, nth_error_app1; [exact E|]. apply nth_error_Some. congruence.
  - destruct S as [S|S|[(o1 & o' & E1 & E' & (Q1 & Q2 & Q3 & _ & Q5 & _)) _ _ _ _ Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at1 tb nx out g w t ls E0 F P -> ->].
    1, 2: destruct S; cbn [s_cur s_lives] in *; try discriminate E; try (injection E as <-); cbn [o_hand o_left o_c o_at] in *; try discriminate H1; try discriminate H2.
    all: try (exists []; rewrite app_nil_r; eapply OfCur; cbn [s_cur s_lives]; [reflexivity|first [reflexivity|eassumption]|split; first [reflexivity|assumption]|first [reflexivity|assumption]|reflexivity]; fail).
    all: try (exists d; eapply OfCur; cbn [s_cur s_lives]; [reflexivity|reflexivity|split; reflexivity|exact A|cbn [o_c]; congruence]; fail).
    + injection A as <-. exists []. rewrite app_nil_r. eapply OfLife; cbn [s_lives]; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|reflexivity|reflexivity].
    + exists []. rewrite app_nil_r. destruct (refuses_body_step cd _ _ _ _ _ q lh tr H) as (_ & G & _). eapply OfCur; cbn [s_cur s_lives]; [reflexivity|reflexivity|split; reflexivity|exact A|cbn [o_c]; symmetry; exact G].
    + rewrite E in E1. injection E1 as <-. exists []. rewrite app_nil_r. apply (OfCur _ _ _ _ o'); [rewrite Li; reflexivity|exact E'|split; congruence|congruence|congruence].
    + exfalso. destruct S; cbn in E; injection E as <-; discriminate H1.
    + exfalso. cbn in E. injection E as <-. discriminate H1.
Qed.
Theorem present_stays s s' n z : Cl s s' -> ContentPresent s n z -> ContentPresent s' n z.
Proof. intros S (a & W & B & I). destruct (body_at_on _ _ _ _ _ S B) as (d & B'). exists a, (W ++ d). split; [exact B'|exact (places_grow _ _ _ _ I)]. Qed.
Corollary processed_stays s s' n z : Cl s s' -> RequestContentProcessed s n z -> RequestContentProcessed s' n z.
Proof. intros S (P & C). split; [exact (present_stays _ _ _ _ S P)|exact (class_stays _ _ _ _ _ S C)]. Qed.
Corollary discarded_stays s s' n z : Cl s s' -> RequestContentDiscarded s n z -> RequestContentDiscarded s' n z.
Proof. intros S (P & C). split; [exact (present_stays _ _ _ _ S P)|exact (class_stays _ _ _ _ _ S C)]. Qed.
(** The reading of the body stopped in the middle. *)
Definition Stopped (s : st) (o : obj) : Prop := s_cur s = Some o /\ with_body o /\ (s_shut s = true \/ k_ling (s_ctl s) = true \/ k_gone (s_ctl s) = true \/ ended_short (o_c o)).
Lemma stopped_step s s' o : Cl s s' -> Stopped s o -> exists o', Stopped s' o' /\ o_c o' = o_c o /\ o_at o' = o_at o /\ s_lives s' = s_lives s /\ forall n h z, Covered (s_octs s') n h z <-> Covered (s_octs s) n h z.
Proof.
  assert (Ff : forall k a b, k_ling (final k a b) = k_ling k /\ k_gone (final k a b) = k_gone k) by (intros k a b; unfold final; destruct (k_cnt k =? 1); auto).
  assert (Same0 : forall F, forall n h z, Covered F n h z <-> Covered F n h z) by reflexivity.
  assert (Ev : forall F e n h z, (forall n h a b, e <> Took n h a b) -> (Covered (F ++ [e]) n h z <-> Covered F n h z)) by (intros F e n h z N; apply plain_events; intros ? ? ? ? [Q|[]]; exact (N _ _ _ _ Q)).
  intros S (E & (H1 & H2) & X). destruct S as [S|S|[(o1 & o' & E1 & E' & (Q1 & Q2 & Q3 & _ & Q5 & _)) _ Sh _ Ct Li Oc]|S|a b _ Sh0 _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E0 F P -> ->].
  - destruct S; cbn [s_cur s_shut s_ctl s_lives s_octs] in *; try discriminate E; try (injection E as <-); cbn [o_hand o_left o_c o_at] in *; try discriminate H1; try discriminate H2.
    all: try (match goal with W : at_work _ |- _ => pose proof W as ((W1 & W2) & _) end).
    all: try (destruct X as [X|[X|[X|X]]]; [discriminate X|congruence|congruence|]; exfalso; first [exact (short_stuck cd _ _ X H)|exact (short_whole _ X H)]).
    all: eexists; (split; [split; [first [reflexivity|eassumption]|split; [split; first [reflexivity|assumption]|]]|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]); cbn [o_c s_shut s_ctl k_ling k_gone gone lingers with_call]; rewrite ?(proj1 (Ff _ _ _)), ?(proj2 (Ff _ _ _)).
    all: try exact X. all: try (intros; apply Ev; discriminate). all: try (intros; reflexivity). all: auto.
    all: try (destruct h; exact X). all: destruct X as [X|[X|[X|X]]]; auto.
  - destruct S; cbn [s_cur s_shut s_ctl s_lives s_octs] in *; try discriminate E; try (injection E as <-); cbn [o_hand o_left o_c o_at] in *; try discriminate H1; try discriminate H2.
    + exfalso. match goal with W : at_work _ |- _ => destruct W as ((W1 & W2) & _) end. destruct X as [X|[X|[X|X]]]; [discriminate X|congruence|congruence|exact (short_stuck cd _ _ X H)].
    + eexists. split; [split; [reflexivity|split; [split; reflexivity || assumption|]]|split; [reflexivity|split; [reflexivity|split; [reflexivity|reflexivity]]]]. destruct h; exact X.
    + exfalso. match goal with W : at_work _ |- _ => destruct W as ((W1 & W2) & _) end. destruct X as [X|[X|[X|(e0 & X & _)]]]; [discriminate X|congruence|congruence|discriminate X].
  - rewrite E in E1. injection E1 as <-. exists o'. unfold Stopped, with_body. rewrite Q1, Q2, Q3, Q5, Sh, Ct, Li, Oc. split; [auto|]. auto.
  - exfalso. destruct S; cbn in E; injection E as <-; discriminate H1.
  - exists o. split; [split; [exact E|split; [split; assumption|]]|]; [destruct X as [X|X]; [congruence|right; exact X]|]. cbn. repeat (split; [reflexivity|]). intros. apply Ev. discriminate.
  - cbn in E. injection E as <-. discriminate H1.
Qed.
Inductive goes (s : st) : st -> Prop := Go0 : goes s s | GoS s1 s2 : goes s s1 -> Cl s1 s2 -> goes s s2.
(** What was pending when the reading stopped is pending for ever, and no
    content comes any more: what had not come by then never gets a class. *)
Theorem abandoned_stays_pending s s' o at0 z : Stopped s o -> o_at o = Some at0 -> goes s s' ->
  let n := length (s_lives s) in let W := got (c_ph (o_c o)) in length (s_lives s') = n /\ BodyAt s' n at0 W /\ (RequestContentPending s' n z <-> RequestContentPending s n z).
Proof.
  intros X A G n W. assert (Y : exists o', Stopped s' o' /\ o_c o' = o_c o /\ o_at o' = o_at o /\ s_lives s' = s_lives s /\ forall n h z, Covered (s_octs s') n h z <-> Covered (s_octs s) n h z).
  { induction G as [|s1 s2 _ (o1 & X1 & C1 & A1 & L1 & O1) S]; [exists o; split; [exact X|]; repeat (split; [reflexivity|]); intros; reflexivity|]. destruct (stopped_step _ _ _ S X1) as (o2 & X2 & C2 & A2 & L2 & O2). exists o2. split; [exact X2|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. intros n1 h z1. rewrite O2. apply O1. }
  destruct Y as (o' & (E' & B' & _) & C' & A' & L' & O'). rewrite L'. split; [reflexivity|]. destruct X as (E & B & _).
  assert (B1 : BodyAt s n at0 W) by exact (OfCur _ _ _ _ o eq_refl E B A eq_refl). assert (B2 : BodyAt s' n at0 W) by (refine (OfCur _ _ _ _ o' _ E' B' _ _); [rewrite L'; reflexivity|congruence|unfold W; congruence]). split; [exact B2|].
  unfold RequestContentPending, Untaken. rewrite (present_in _ _ _ _ _ B1), (present_in _ _ _ _ _ B2). split; intros (I & P); (split; [exact I|]); intros h Y; apply O' in Y; exact (P h Y).
Qed.

(** ** The limit of the reader *)
Definition Bounded (s : st) : Prop := forall o c, s_cur s = Some o -> with_body o -> c_ph (o_c o) = PChunk c -> (k_call (s_ctl s) = NotCalled -> BSC.k_out c = []) /\ (way (s_ctl s) = Processed -> (held_in c <= max_body)%Z).
Lemma take_held c c' : BSC.KStep c c' -> BSC.k_out c' = BSC.k_out c \/ (held_in c' <= held_in c + BSC.k_sz c)%Z.
Proof.
  intros X. destruct X as [c more|c k q1 sz1 A|c k q1 sz1 A|c t Q T1 T|c Pf]; try (left; reflexivity). right. unfold held_in. cbn [BSC.k_out]. rewrite length_app. unfold BSC.seg. rewrite length_firstn. lia.
Qed.
Lemma bounded_frame s s' : Bounded s -> (forall o', s_cur s' = Some o' -> with_body o' -> exists o, s_cur s = Some o /\ with_body o /\ o_c o' = o_c o) ->
  (k_call (s_ctl s') = NotCalled -> k_call (s_ctl s) = NotCalled) -> (k_call (s_ctl s) <> NotCalled -> way (s_ctl s') = way (s_ctl s)) -> Bounded s'.
Proof.
  intros B H C W o' c E X P. destruct (H _ E X) as (o & E1 & X1 & Q). rewrite Q in P. destruct (B _ _ E1 X1 P) as (B1 & B2). split; [auto|]. intros Pr. assert (D : k_call (s_ctl s) = NotCalled \/ k_call (s_ctl s) <> NotCalled) by (destruct (k_call (s_ctl s)); auto; right; discriminate). destruct D as [K|K]; [unfold held_in; rewrite (B1 K); discriminate|]. apply B2. rewrite <- (W K). exact Pr.
Qed.
Lemma back_none c : came_back c = NotCalled -> c = NotCalled. Proof. destruct c; auto; discriminate. Qed.
Theorem content_bounded s : Run s -> Bounded s.
Proof.
  induction 1 as [|s s' R IH S]; [intros o c E; discriminate E|]. pose proof (bo_ctl _ (body_forms _ R)) as BK.
  destruct S as [S|S|[(o1 & o' & E1 & E' & (Q1 & Q2 & Q3 & _ & Q5 & _)) _ Sh _ Ct Li Oc]|S|a b _ Sh0 _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E0 F P -> ->].
  - destruct S; try (apply (bounded_frame _ _ IH); cbn [s_cur s_ctl]; [first [same_objs|intros o X Y; exists o; auto]| |]; first [exact (fun X => X)|intros; reflexivity|discriminate|exact (back_none _)|intros _; exact (proj1 (way_final _ _ _))|intros _; exact (proj1 (way_back _))|unfold final; destruct (k_cnt k =? 1); exact (fun X => X)|contradiction|idtac]; fail).
    + intros o c [= <-] _ P. cbn [o_c] in P. unfold by_length in H0. rewrite P in H0. contradiction.
    + intros o c [= <-] _ P. cbn [o_c] in P. unfold by_length in H3. rewrite P in H3. contradiction.
    + apply (bounded_frame _ _ IH); cbn [s_cur s_ctl]; [same_objs|destruct h; discriminate|]. intros _. unfold way, again. rewrite H0. destruct h; reflexivity.
    + intros o c E1; discriminate E1.
    + intros o c E1; discriminate E1.
  - destruct S; cbn [s_cur s_ctl] in *.
    + intros o c [= <-] _ P. cbn [o_c] in P. unfold s', body_of in P. rewrite H0 in P. cbn in P. injection P as <-. split; [reflexivity|discriminate].
    + intros o c' [= <-] _ P. cbn [o_c s_ctl] in *. split; [intros N; destruct (work_at _ H4 BK N)|]. intros W. destruct (chunk_inv _ _ _ H H1 H2) as (c & P0 & _ & _ & A). destruct (IH _ _ eq_refl (conj eq_refl eq_refl) P0) as (_ & B). specialize (B W). specialize (H3 W). rewrite P0, P in H3.
      destruct A as [(c1 & P1 & X)|(kb & sz & _ & P1)]; rewrite P in P1; [injection P1 as <-|discriminate P1]. unfold held_in in *. destruct H3 as [->|L]; [exact B|]. destruct (take_held _ _ X) as [->|T]; [exact B|]. unfold held_in in T. lia.
    + apply (bounded_frame _ _ IH); cbn [s_cur s_ctl]; [same_objs|destruct h; discriminate|]. intros _. unfold way, again. rewrite H0. destruct h; reflexivity.
    + intros o c1 [= <-] _ P. discriminate P.
    + intros o c1 E1. discriminate E1.
  - apply (bounded_frame _ _ IH); [|rewrite Ct; auto..]. intros x Ex (H1 & H2). rewrite E' in Ex. injection Ex as <-. exists o1. unfold with_body. rewrite <- Q2, <- Q3. auto.
  - destruct S; intros o c [= <-] (X & _); discriminate X.
  - apply (bounded_frame _ _ IH); cbn; auto. intros o X Y. exists o. auto.
  - intros o c [= <-] (_ & X). discriminate X.
Qed.

(** ** The request itself *)
(** What was read of the head is what the handler has: only the decision on
    the connection was added. *)
Definition SameAsk (at0 c : cst) : Prop := (c_rq c = c_rq at0 \/ exists r, c_rq c = with_keep (c_rq at0) r) /\ c_ls c = c_ls at0.
Record Heads (s : st) : Prop := mkHeads {
  he_cur : forall o, s_cur s = Some o -> o_hand o = true -> exists at0, o_at o = Some at0 /\ SameAsk at0 (o_c o);
  he_lives : forall l, In l (s_lives s) -> SameAsk (l_at l) (l_end l) }.
Lemma ask_len s s' : Step s s' -> by_length s -> c_rq s' = c_rq s /\ c_ls s' = c_ls s.
Proof. intros S B. unfold by_length in B. destruct S; cbn in *; try contradiction; auto. Qed.
Lemma ask_on at0 c c' : c_rq c' = c_rq c /\ c_ls c' = c_ls c -> SameAsk at0 c -> SameAsk at0 c'.
Proof. intros (E & F) (A & B). split; [destruct A as [A|(r & A)]; [left|right; exists r]; congruence|congruence]. Qed.
Lemma heads_side s s' : side cd s s' -> Heads s -> Heads s'.
Proof.
  intros S [A L]. destruct S; (split; cbn [s_cur s_lives] in *; [|try exact L]); try exact A.
  all: try (intros o1 [= <-] Hh; cbn [o_hand o_c o_at] in *; try discriminate Hh; first [exact (A _ eq_refl Hh)|exact (A _ eq_refl eq_refl)]). all: try (intros o1 X; discriminate X).
  - intros o [= <-] _. eexists. split; [reflexivity|]. split; [right; eexists; reflexivity|reflexivity].
  - intros o [= <-] _. destruct (A _ eq_refl eq_refl) as (at1 & E1 & X). exists at1. split; [exact E1|]. exact (ask_on _ _ _ (ask_len _ _ H H2) X).
  - intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (L _ I)|]. destruct (A _ eq_refl eq_refl) as (at1 & [= <-] & X). exact X.
Qed.
Theorem heads_run s : Run s -> Heads s.
Proof.
  induction 1 as [|s s' _ IH S]; [split; [intros; discriminate|intros l []]|].
  destruct S as [S|S|[(o & o' & Eo & E' & (Q1 & Q2 & _ & _ & Q5 & _)) _ _ _ _ Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->]; [exact (heads_side _ _ S IH)| | | |destruct IH; split; assumption|].
  - destruct IH as [A L]. destruct S; (split; cbn [s_cur s_lives] in *; [|exact L]); try exact A; try (intros o1 X; discriminate X).
    + intros o [= <-] _. eexists. split; [reflexivity|]. split; [right; eexists; reflexivity|reflexivity].
    + intros o [= <-] _. destruct (A _ eq_refl eq_refl) as (at1 & E1 & X). exists at1. split; [exact E1|]. destruct (chunk_inv cd _ _ H H1 H2) as (c & _ & R1 & R2 & _). exact (ask_on _ _ _ (conj R1 R2) X).
    + intros o [= <-] _. destruct (A _ eq_refl eq_refl) as (at1 & E1 & X). exists at1. split; [exact E1|]. exact X.
  - destruct IH as [A L]. split; [|rewrite Li; exact L]. intros x Ex H. rewrite E' in Ex. injection Ex as <-. rewrite Q1, Q5. apply (A _ Eo). congruence.
  - destruct IH as [A L]. destruct S; (split; cbn [s_cur s_lives] in *; [|exact L]); intros o [= <-] X; discriminate X.
  - destruct IH as [A L]. split; cbn [s_cur s_lives] in *; [intros o [= <-] _; exists s1; split; [reflexivity|split; auto]|]. intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (L _ I)|split; auto].
Qed.
End BODIES.
