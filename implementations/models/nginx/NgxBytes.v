(** * DELTA76: where the octets of a body are on the line

    [NgxBodies] counts places in the octets [W] that the reader of one request
    has; a connection counts its own.  [OnLine l z q]: place [z] of life [l]
    is place [q] of the line.  For every run of [NgxChunk.client_run], so for
    the origin and for the client side of the proxy:

    - [extent_run]: the body of a request that was read to its end starts not
      before the request, and what came for it is among the octets that nginx
      took from the connection;
    - [body_on_line]: so each octet from the start of the body to its end lies
      between the first octet and the end of the message, whether it is
      content or part of the framing;
    - [took_not_lost]: what was taken is not dropped: the places in [Lost a b]
      are all behind the octets taken;
    - [body_place_there], [open_place_there]: each place of a body, of a
      request read whole or of the one at hand, is a place of the line.  This
      needs the contract of keepalive ([KeptOk], [LateOk]): what the next
      request begins with is what was behind the last body.

    - [first_life], [first_open]: the first octet of a request that was read, or
      that its handler has, has come, and has a place on the line.

    Not here: that two requests have no octet in common.  In the joint system
    that follows from where each begins and ends ([ReqAgree.SameRequest]).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From NginxFV Require SpecHeaderCaller SpecLineCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxContent NgxChunk NgxBodies NgxOctets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation blen := PL.blen.

(** ** The reader goes forward *)
(** The reader is not before place [o], and behind it once the line is read. *)
Definition Past (o : Z) (s : cst) : Prop := match c_ph s with
  | PLine c => CL.Inv o c | PHost c k => (0 <= CL.c_d c <= blen (CL.c_w c) /\ 0 <= k <= blen (CL.cbuf c) /\ o < CL.c_d c + k)%Z
  | PHead h => HI h /\ (o < HSC.h_d h + HSC.h_pos h)%Z | PPrh h k | PClose h k => HI h /\ (0 <= k + 1 <= blen (HSC.hbuf h))%Z /\ (o < HSC.h_d h + (k + 1))%Z | PEnd (E09 w) => (o < blen w)%Z | _ => True end.
Lemma line_past c o k : CL.Inv o c -> RL.r_rc (line_call c) = RL.NGX_OK -> RL.r_pos (line_call c) = Some k -> (0 <= k <= blen (CL.cbuf c) /\ o < CL.c_d c + k)%Z.
Proof.
  intros (D & R & (B & _)) Rc E. apply CL.reach_bound in R as (R1 & R2). unfold line_call, RL.parse in Rc, E. pose proof (RL.run_pos (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as P. rewrite length_skipn in P. unfold PL.blen in *.
  destruct (RL.run (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as [k' s|k' s|rc s]; cbn [RL.finish RL.r_pos RL.r_rc] in Rc, E; [discriminate Rc|injection E as <-|discriminate E]; lia.
Qed.
Lemma head_past h h' o : HI h -> HSC.HStep h h' -> (o < HSC.h_d h + HSC.h_pos h)%Z -> (o < HSC.h_d h' + HSC.h_pos h')%Z.
Proof.
  intros I S L. pose proof I as (D & P0 & Pb & T & M). destruct S as [c more|c m1 E|c E1 E2|c a E1 E2 E3|c k m1 E F]; cbn [HSC.h_d HSC.h_pos]; try lia.
  - change HSC.blen with PL.blen. lia.
  - pose proof (head_call_run _ I) as R. unfold head_call in R. rewrite E in R. lia.
Qed.
Lemma past_start K r q : Past (starts_at (start_in K r q)) (start_in K r q).
Proof. apply CL.inv_init. unfold PL.blen. rewrite length_app. lia. Qed.
Section BYTES.
Variable cd : code.
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Local Abbreviation K0 := (cd_mem cd).
Local Abbreviation Run := (client_run cd).
Local Abbreviation Cl := (client cd).
Lemma past_step o s s' : Step s s' -> (forall h i, c_ph s <> PClose h i) -> Past o s -> Past o s'.
Proof.
  intros S N P. unfold Past in *. destruct S; cbn [c_ph] in *; try exact I; try exact P; try contradiction.
  - exact (CL.inv_step _ _ _ P H).
  - destruct (line_past _ _ _ P H H0) as (A & B). destruct P as (D & _). auto.
  - destruct P as (D & K & L). unfold PL.blen, CL.cbuf in *. rewrite length_skipn in K. lia.
  - destruct P as (D & K & L). split; [exact (hi_start _ _ D K)|exact L].
  - destruct P as (P & L). split; [exact (proj1 (hi_step _ _ P H))|exact (head_past _ _ _ P H L)].
  - destruct P as (P & L). pose proof (HSC.HLine h k m H H0) as St. split; [exact (proj1 (hi_step _ _ P St))|exact (head_past _ _ _ P St L)].
  - destruct P as (P & L). pose proof (HSC.HLine h k m H H0) as St. split; [exact (proj1 (hi_step _ _ P St))|exact (head_past _ _ _ P St L)].
  - destruct P as (P & L). split; [exact P|]. split; [exact (empty_in _ _ _ P H)|]. pose proof (head_call_run _ P) as R. rewrite H in R. lia.
  - destruct (N h k eq_refl).
Qed.

(** ** One request on the line *)
(** What came for it is the end of what was taken from the connection. *)
Definition Fits (g tb : list Z) (bg c : cst) : Prop := (exists c0, c_ph bg = PLine c0 /\ CL.c_d c0 = 0%Z) /\ length (got (c_ph bg)) <= length (got (c_ph c)) /\ length K0 + length g + length (got (c_ph bg)) = length tb + length (got (c_ph c)).
Record Extent (s : st) : Prop := mkExtent {
  ex_cur : forall o, s_cur s = Some o -> o_left o = true -> Fits (s_got s) (o_tb o) (o_beg o) (o_c o) /\ (o_hand o = false -> Past (starts_at (o_beg o)) (o_c o)) /\
    (o_hand o = true -> exists at0, o_at o = Some at0 /\ (starts_at (o_beg o) < stands at0)%Z) /\ (o_hand o = true -> starts_at (o_beg o) < blen (got (c_ph (o_c o))))%Z;
  ex_life : forall l, In l (s_lives s) -> length K0 + length (s_got s) + length (got (c_ph (l_beg l))) >= length (l_tb l) + length (got (c_ph (l_end l))) /\
    (whole (l_end l) -> (starts_at (l_beg l) < stands (l_at l))%Z \/ l_at l = l_end l) /\ (starts_at (l_beg l) < blen (got (c_ph (l_end l))))%Z }.
Lemma fits_more g tb bg c c' d : got (c_ph c') = got (c_ph c) ++ d -> Fits g tb bg c -> Fits (g ++ d) tb bg c'.
Proof. unfold Fits. intros -> (L & A & B). rewrite !length_app. split; [exact L|lia]. Qed.
Lemma fits_same g tb bg c c' : got (c_ph c') = got (c_ph c) -> Fits g tb bg c -> Fits g tb bg c'.
Proof. unfold Fits. intros ->. auto. Qed.
Lemma extent0 : Extent s0. Proof. split; [discriminate|intros l []]. Qed.
(** What is not changed: the requests, and the octets that came. *)
Lemma close_in o s h k : c_ph s = PClose h k -> Past o s -> (o < stands s /\ o < blen (got (c_ph s)))%Z.
Proof. unfold Past, stands. intros ->. intros (D & K & L). split; [exact L|]. destruct D as (D & _). cbn [got]. unfold HSC.hbuf in K. unfold PL.blen, HSC.blen in *. rewrite length_skipn in K. lia. Qed.
Lemma extent_same s s' : s_got s' = s_got s -> s_lives s' = s_lives s ->
  (forall o', s_cur s' = Some o' -> o_left o' = true -> exists o, s_cur s = Some o /\ o_left o = true /\ got (c_ph (o_c o')) = got (c_ph (o_c o)) /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o /\
    (o_hand o' = false -> o_hand o = false /\ (o_c o' = o_c o \/ Step (o_c o) (o_c o') /\ forall h i, c_ph (o_c o) <> PClose h i)) /\
    (o_hand o' = true -> o_hand o = true /\ o_at o' = o_at o \/ o_hand o = false /\ o_at o' = Some (o_c o) /\ exists h i, c_ph (o_c o) = PClose h i)) -> Extent s -> Extent s'.
Proof.
  intros Eg El C [A B]. split; [|rewrite El, Eg; exact B]. intros o' E' L'. destruct (C _ E' L') as (o & E & L & G & Bg & Tb & H0 & H1). destruct (A _ E L) as (F & P & Q & Q'). rewrite Eg, Bg, Tb. split; [exact (fits_same _ _ _ _ _ G F)|]. split; [|split].
  - intros Hh. destruct (H0 Hh) as (H & [->|(St & N)]); [exact (P H)|exact (past_step _ _ _ St N (P H))].
  - intros Hh. destruct (H1 Hh) as [(H & ->)|(H & -> & h & i & Ph)]; [exact (Q H)|]. exists (o_c o). split; [reflexivity|]. exact (proj1 (close_in _ _ _ _ Ph (P H))).
  - intros Hh. rewrite G. destruct (H1 Hh) as [(H & _)|(H & _ & h & i & Ph)]; [exact (Q' H)|exact (proj2 (close_in _ _ _ _ Ph (P H)))].
Qed.
Lemma extent_read c c' hd lf sn rs mo kp bg at0 tb nx out g w t k ls E F d w' E' F' : got (c_ph c') = got (c_ph c) ++ d -> (hd = false -> Step c c' /\ forall h i, c_ph c <> PClose h i) ->
  Extent (N (Some (Obj c hd lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) -> lf = true -> Extent (N (Some (Obj c' hd lf sn rs mo kp bg at0 tb)) nx out false (g ++ d) w' t k ls E' F').
Proof.
  intros G S [A B] ->. destruct (A _ eq_refl eq_refl) as (Fi & P & Q & Q'). cbn [o_c o_beg o_tb o_hand o_at s_got s_lives] in *. split; cbn [s_cur s_got s_lives].
  - intros o [= <-] _. cbn [o_c o_beg o_tb o_hand o_at]. split; [exact (fits_more _ _ _ _ _ _ G Fi)|]. split; [intros ->; destruct (S eq_refl) as (St & N); exact (past_step _ _ _ St N (P eq_refl))|]. split; [exact Q|]. intros Hh. specialize (Q' Hh). rewrite G. unfold PL.blen in *. rewrite length_app. lia.
  - intros l I. destruct (B l I) as (X & Y). split; [rewrite length_app; lia|exact Y].
Qed.
Lemma extent_side s s' : side cd s s' -> Body s -> Extent s -> Extent s'.
Proof.
  intros S Bo Ex. destruct S; try ((eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]); cbn [s_cur]; first [discriminate|intros o1 [= <-] L; eexists; split; [reflexivity|]; cbn [o_left o_c o_beg o_tb o_hand o_at] in *; repeat split; auto; fail]).
  - (* a new request *) destruct Ex as [_ B]. split; cbn [s_cur s_got s_lives] in *.
    + intros o [= <-] _. cbn [o_c o_beg o_tb o_hand o_at]. split; [split; [destruct H; eexists; split; reflexivity|rewrite !length_app; lia]|]. split; [intros _|split; discriminate]. destruct H; apply past_start.
    + intros l I. destruct (B l I) as (X & Y). split; [rewrite length_app; lia|exact Y].
  - destruct (bo_early _ Bo _ eq_refl eq_refl) as (Lf & _). exact (extent_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 (fun _ => conj H H0) Ex Lf).
  - (* the handler *) (eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]). cbn [s_cur]. intros o1 [= <-] L. eexists. split; [reflexivity|]. cbn [o_left o_c o_beg o_tb o_hand o_at] in *. split; [exact L|]. split; [subst s'; cbn; unfold body_of; destruct (_ =? 1)%Z; [reflexivity|]; destruct (_ <? 0)%Z; reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X|]. intros _. right. split; [reflexivity|]. split; [reflexivity|]. subst s. cbn. eauto.
  - (eapply extent_read; [exact H1| |exact Ex|reflexivity]); intros X; discriminate X.
  - (* it was read to its end *) destruct Ex as [A B]. destruct (A _ eq_refl eq_refl) as (Fi & _ & Q & Q'). destruct (Q eq_refl) as (a & [= <-] & Le). specialize (Q' eq_refl). split; cbn [s_cur s_got s_lives] in *; [intros o [= <-] X; discriminate X|].
    intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (B l I)|]. cbn [l_beg l_tb l_end l_at o_c o_beg o_tb] in *. unfold Fits in Fi. split; [lia|]. split; [intros _; left; exact Le|exact Q'].
  - (eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]). cbn [s_cur]. intros o1 E1 L. exists o1. repeat split; auto.
Qed.
Lemma extent_client s s' : Cl s s' -> Body s -> Extent s -> Extent s'.
Proof.
  intros [S|S|[(o & o' & E & E' & (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _)) _ _ Go _ Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->] Bo Ex; [exact (extent_side _ _ S Bo Ex)| | | |(eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]); cbn [s_cur]; intros o1 E1 L; exists o1; repeat split; auto|].
  - destruct S; try ((eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]); cbn [s_cur]; first [discriminate|intros o1 [= <-] L; eexists; split; [reflexivity|]; cbn [o_left o_c o_beg o_tb o_hand o_at] in *; repeat split; auto; fail]).
    + (eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]). cbn [s_cur]. intros o1 [= <-] L. eexists. split; [reflexivity|]. cbn [o_left o_c o_beg o_tb o_hand o_at] in *. split; [exact L|]. split; [subst s'; cbn; rewrite (chunk_first _ _ _ H0); reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [intros X; discriminate X|]. intros _. right. split; [reflexivity|]. split; [reflexivity|]. subst s. cbn. eauto.
    + (eapply extent_read; [exact H0| |exact Ex|reflexivity]); intros X; discriminate X.
    + (eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]). cbn [s_cur]. intros o1 [= <-] L. eexists. split; [reflexivity|]. cbn [o_left o_c o_beg o_tb o_hand o_at] in *. destruct (refuses_body_step cd _ _ _ _ _ q lh tr H) as (_ & G & _). split; [reflexivity|]. split; [exact G|]. repeat split; auto; discriminate.
  - refine (extent_same _ _ Go Li _ Ex). intros o1 E1 L1. rewrite E' in E1. injection E1 as <-. exists o. rewrite Q1, Q2, Q3, Q4, Q5, Q6 in *. repeat split; auto.
  - destruct S.
    + destruct (refuses_step _ _ _ _ _ _ H) as (St & G & N & _). (eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]). cbn [s_cur]. intros o1 [= <-] L. eexists. split; [reflexivity|]. cbn [o_left o_c o_beg o_tb o_hand o_at] in *. repeat split; auto; discriminate.
    + (eapply extent_same; [| | |exact Ex]; [reflexivity|reflexivity|]). cbn [s_cur]. intros o1 [= <-] L. eexists. split; [reflexivity|]. cbn [o_left o_c o_beg o_tb o_hand o_at] in *. repeat split; auto; discriminate.
  - destruct Ex as [A B]. destruct (A _ eq_refl eq_refl) as (Fi & Pa & _). specialize (Pa eq_refl). split; cbn [s_cur s_got s_lives] in *; [intros o [= <-] X; discriminate X|].
    intros l I. apply in_app_or in I as [I|[<-|[]]]; [exact (B l I)|]. cbn [l_beg l_tb l_end l_at o_c o_beg o_tb] in *. unfold Fits in Fi. split; [lia|]. split; [intros _; right; reflexivity|]. unfold Past in Pa. rewrite P in *. exact Pa.
Qed.
Theorem extent_run s : Run s -> Extent s.
Proof. induction 1 as [|s s' R IH S]; [exact extent0|exact (extent_client _ _ S (body_forms _ _ R) IH)]. Qed.

(** ** Taken, and not dropped *)
Definition Halted (s : st) : Prop := k_ling (s_ctl s) = true \/ exists o, s_cur s = Some o /\ o_hand o = false /\ o_left o = true /\ (exists e, c_ph (o_c o) = PEnd e) /\ k_call (s_ctl s) = Back Discarded.
Record Dropping (s : st) : Prop := mkDropping { dr_far : forall x y, In (Lost x y) (s_octs s) -> (Z.of_nat (length (s_got s)) <= x)%Z /\ Halted s; dr_pos : (0 <= lost (s_octs s))%Z }.
Lemma quiet_took_came a b n h x y : Forall quiet_ev (came a b ++ took n h x y).
Proof. apply Forall_app. split; [apply quiet_came|apply quiet_took]. Qed.
Lemma halted_step s s' : Cl s s' -> Halted s -> Halted s' /\ s_got s' = s_got s.
Proof.
  intros S [L|(o & Eo & Ho & Lf & (e & Pe) & K)].
  - destruct S as [S|S|S|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->]; [destruct S|destruct S|destruct S as [_ _ _ Go Ct _ _]; split; [left; congruence|exact Go]|destruct S| |]; cbn [s_ctl s_got] in *; subst; try discriminate L; try congruence;
      try (match goal with W : at_work _ |- _ => destruct W as ((_ & W) & _); congruence end); (split; [left; cbn|reflexivity]); first [exact L|reflexivity|destruct h; exact L|unfold final; destruct (k_cnt k =? 1); exact L].
  - destruct S as [S|S|S|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P0 -> ->]; [destruct S|destruct S| |destruct S| |]; cbn [s_cur s_ctl s_got] in *; subst; try discriminate K; try discriminate Eo.
    all: try (injection Eo as <-; cbn [o_hand o_left o_c] in *; subst; try discriminate; try congruence).
    all: try (split; [|reflexivity]; first [left; reflexivity|right; eexists; cbn [s_cur s_ctl]; split; [first [reflexivity|eassumption]|]; cbn [o_hand o_left o_c]; eauto; fail]).
    + split; [|reflexivity]. right. eexists. split; [reflexivity|]. cbn [o_hand o_left o_c s_ctl]. split; [reflexivity|]. split; [reflexivity|]. split; [eauto|]. unfold final. destruct (k_cnt k =? 1); exact K.
    + destruct S as [(o1 & o' & E1 & E2 & (Q1 & Q2 & Q3 & _)) _ _ Go Ct _ _]. rewrite Eo in E1. injection E1 as <-. split; [|exact Go]. right. exists o'. rewrite Q1, Q2, Q3, Ct. eauto 8.
Qed.
Lemma client_octs s s' : Cl s s' -> (exists G, s_octs s' = s_octs s ++ G /\ Forall quiet_ev G) \/
  (exists a b, (a < b)%Z /\ a = read_to s /\ s_octs s' = s_octs s ++ [Lost a b] /\ s_got s' = s_got s /\ Halted s /\ Halted s').
Proof.
  intros S. pose proof (halted_step _ _ S) as Hs. destruct S as [S|S|S|S|a b (o & Eo & Ho & Lf & _ & _ & _ & (e & Pe) & K) Sh G Lt Ea ->|s1 v kp bg at0 tb nx out g w t ls E F P0 -> ->].
  - destruct S; cbn [s_octs s_got]; try (left; eexists; split; [first [reflexivity|symmetry; apply app_nil_r]|]; repeat constructor; try (apply Forall_app; split); auto using quiet_came, quiet_took; fail).
    right. exists a, b. split; [assumption|]. split; [assumption|]. split; [reflexivity|]. split; [reflexivity|]. split; left; assumption.
  - left. destruct S; cbn [s_octs]; eexists; (split; [first [reflexivity|symmetry; apply app_nil_r]|]); repeat constructor; try (apply Forall_app; split); auto using quiet_came, quiet_took.
  - left. exists []. rewrite app_nil_r. split; [exact (sa_octs _ _ S)|constructor].
  - left. exists []. destruct S; (split; [symmetry; apply app_nil_r|constructor]).
  - right. assert (C : Halted s) by (right; eauto 10). exists a, b. split; [exact Lt|]. split; [exact Ea|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact C|exact (proj1 (Hs C))].
  - left. exists []. split; [symmetry; apply app_nil_r|constructor].
Qed.
Lemma dropping_run s : Run s -> Dropping s.
Proof.
  induction 1 as [|s s' _ [Far Pos] S]; [split; [intros x y []|cbn; lia]|]. destruct (client_octs _ _ S) as [(G & E & Q)|(a & b & Lt & Ea & E & Eg & H1 & H2)].
  - split; [|rewrite E, lost_app, (quiet_lost _ Q); lia]. intros x y I. rewrite E in I. destruct (Far x y (quiet_in _ _ _ _ Q I)) as (L & H). destruct (halted_step _ _ S H) as (H' & ->). auto.
  - split; [|rewrite E, lost_app; cbn; lia]. intros x y I. rewrite E in I. rewrite Eg. split; [|exact H2]. apply in_app_or in I as [I|[[= <- <-]|[]]]; [exact (proj1 (Far _ _ I))|]. unfold read_to in *. lia.
Qed.
Theorem took_not_lost s q : Run s -> SideTaken s q -> ~ SideDropped s q.
Proof. intros R (_ & L) (x & y & I & J). destruct (dr_far _ (dropping_run _ R) _ _ I). lia. Qed.

(** ** The octets of a message *)
(** Place [z] of what the reader has for the life is place [q] of the line. *)
Definition OnLine (l : life) (z : Z) (q : nat) : Prop := Z.of_nat q = (shift K0 (l_beg l) (l_tb l) + z)%Z.
Theorem life_taken s l q : Run s -> In l (s_lives s) -> (Z.of_nat q < shift K0 (l_beg l) (l_tb l) + blen (got (c_ph (l_end l))))%Z -> SideTaken s (Z.of_nat q) /\ ~ SideDropped s (Z.of_nat q).
Proof.
  intros R I L. assert (T : SideTaken s (Z.of_nat q)); [|split; [exact T|exact (took_not_lost _ _ R T)]]. destruct (ex_life _ (extent_run _ R) _ I) as (X & _). unfold SideTaken, shift, PL.blen in *. lia.
Qed.
Theorem body_on_line s l n z q : Run s -> nth_error (s_lives s) n = Some l -> whole (l_end l) -> (stands (l_at l) <= z < place (l_end l))%Z -> OnLine l z q ->
  (shift K0 (l_beg l) (l_tb l) + starts_at (l_beg l) <= Z.of_nat q < shift K0 (l_beg l) (l_tb l) + stands (l_end l))%Z /\ SideTaken s (Z.of_nat q) /\ ~ SideDropped s (Z.of_nat q).
Proof.
  intros R E Wh L O. pose proof (nth_error_In _ _ E) as I. rewrite (place_whole _ Wh) in L. unfold OnLine in O. pose proof (body_forms _ _ R) as Bo. destruct (bo_lives _ Bo _ I) as (F & _). pose proof (proj1 (form_whole _ _ F Wh)) as Lw. rewrite (place_whole _ Wh) in Lw.
  destruct (ex_life _ (extent_run _ R) _ I) as (_ & X). destruct (proj1 X Wh) as [Y|Y]; [|rewrite Y in L; lia]. split; [lia|]. apply (life_taken _ _ _ R I). lia.
Qed.

(** ** The place is there *)
(** By the contract of keepalive, the next request gets what is behind the
    body in the buffer and nothing else: so what it begins with was read from
    the connection, and each request begins at or behind the first octet. *)
Hypothesis KeptOk : forall x, cd_set cd x -> SE.kept_ok x.
Hypothesis LateOk : forall x, cd_late cd x -> SE.copied_ok x.
Definition ahead (x : SE.kept) : nat := length (SH.hd_next (SE.kp_hand x)).
Definition Root (bg : cst) (tb : list Z) : Prop := (0 <= shift K0 bg tb + starts_at bg)%Z.
Definition InBuf (o : obj) : Prop := forall at0 h k, o_at o = Some at0 -> c_ph at0 = PClose h k -> (stands at0 <= blen (got (c_ph at0)))%Z.
Definition Done (s : st) (o : obj) : Prop := exists l, In l (s_lives s) /\ l_beg l = o_beg o /\ l_tb l = o_tb o /\ l_end l = o_c o /\ o_at o = Some (l_at l) /\ (whole (o_c o) \/ o_keep o = false).
Record Rooted (s : st) : Prop := mkRooted {
  rt_cur : forall o, s_cur s = Some o -> Root (o_beg o) (o_tb o) /\ InBuf o /\ (o_hand o = true -> o_left o = false -> Done s o);
  rt_life : forall l, In l (s_lives s) -> Root (l_beg l) (l_tb l);
  rt_next : forall x, s_next s = Some x -> ahead x <= length (s_got s) }.
Lemma rooted0 : Rooted s0. Proof. split; [discriminate|intros l []|discriminate]. Qed.
Lemma rooted_same s s' : length (s_got s) <= length (s_got s') -> s_lives s' = s_lives s -> s_next s' = s_next s ->
  (forall o', s_cur s' = Some o' -> exists o, s_cur s = Some o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o /\ o_at o' = o_at o /\
    (o_hand o' = true -> o_left o' = false -> o_hand o = true /\ o_left o = false /\ o_c o' = o_c o /\ (o_keep o = false -> o_keep o' = false))) -> Rooted s -> Rooted s'.
Proof.
  intros Eg El En C [A B D]. split; [|rewrite El; exact B|rewrite En; intros x E; specialize (D x E); lia].
  intros o' E'. destruct (C _ E') as (o & E & Bg & Tb & Ea & H). destruct (A _ E) as (F & Ib & G). rewrite Bg, Tb. split; [exact F|]. split; [unfold InBuf in *; rewrite Ea; exact Ib|]. intros Hh Hl. destruct (H Hh Hl) as (Hh0 & Hl0 & Ec & Ek).
  destruct (G Hh0 Hl0) as (l & I & L1 & L2 & L3 & L4 & L5). exists l. rewrite El, Bg, Tb, Ec, Ea. repeat (split; [assumption|]). destruct L5; auto.
Qed.
(** What keepalive leaves of the octets of a request is part of what came. *)
Lemma left_ahead s l x : Extent s -> In l (s_lives s) -> Root (l_beg l) (l_tb l) -> (starts_at (l_beg l) <= stands (l_at l))%Z -> (Z.of_nat (ahead x) <= blen (got (c_ph (l_end l))) - stands (l_at l))%Z -> ahead x <= length (s_got s).
Proof. intros Ex I R L A. destruct (ex_life _ Ex _ I) as (X & _). unfold Root, shift, PL.blen in *. lia. Qed.
Lemma exit_room h k x : SJ.ExitRep h k (SE.kp_parsed x) (SE.kp_head x) -> Z.of_nat (length (skipn (SE.kp_head x) (SE.kp_parsed x))) = Z.max 0 (blen (HSC.h_w h) - (HSC.h_d h + (k + 1))).
Proof. intros [D L P _ _]. rewrite length_skipn, L. unfold SJ.HSC.hbuf. rewrite length_skipn. change SJ.HSC.blen with PL.blen in *. change (SJ.HSC.h_w h) with (HSC.h_w h) in *. change (SJ.HSC.h_d h) with (HSC.h_d h) in *. unfold PL.blen in *. lia. Qed.
Lemma handed_len d : SH.handed d -> length (SH.hd_next d) = length (SE.found d).
Proof. intros (E & _). rewrite E. reflexivity. Qed.
Lemma kept_room s0 x : Left s0 x -> SE.kept_ok x -> (Z.of_nat (ahead x) <= Z.max 0 (blen (got (c_ph s0)) - stands s0))%Z.
Proof.
  intros (h & k & Ph & Xr & _) (F & Hd). unfold ahead. rewrite (handed_len _ Hd), F. unfold stands. rewrite Ph. cbn [got]. rewrite <- (exit_room _ _ _ Xr), !length_skipn. lia.
Qed.
Lemma rrun_len h0 n0 r : rrun h0 n0 r -> length (r_hin r) + length (r_buf r) <= length h0 + length (r_rd r).
Proof.
  induction 1 as [|r r' _ IH S]; [cbn; lia|]. destruct S; cbn [r_hin r_buf r_rd] in *; rewrite ?length_app, ?length_skipn; lia.
Qed.
Lemma late_room s0 x d : Left s0 x -> Later (cd_late cd) x d -> (Z.of_nat (ahead x) <= Z.max 0 (blen (got (c_ph s0)) - stands s0) + Z.of_nat (length d))%Z.
Proof.
  intros (h & k & Ph & Xr & _) (cr & r & C & Rr & _ & Rd & U & Ex & Hh). destruct (LateOk _ C) as (F & Hd). unfold ahead. rewrite <- Hh, (handed_len _ Hd), F, U, Ex, length_app. unfold stands. rewrite Ph. cbn [got]. rewrite <- (exit_room _ _ _ Xr). pose proof (rrun_len _ _ _ Rr) as L. rewrite Rd in L. lia.
Qed.
Lemma behind_room c x : NgxChunk.Behind (cd_late cd) c x -> (0 <= place c <= blen (got (c_ph c)))%Z -> (Z.of_nat (ahead x) = blen (got (c_ph c)) - place c)%Z.
Proof.
  intros (cr & C & Hh & E) L. destruct (LateOk _ C) as (F & Hd). unfold ahead. rewrite <- Hh, (handed_len _ Hd), F, E, length_skipn. unfold PL.blen in *. lia.
Qed.
(** The request that keepalive looks at was read whole, and its body starts
    not before it. *)
Lemma done_life s s1 bg at0 tb kp : Body s -> Extent s -> s_cur s = Some (Obj s1 true false true [] false kp bg (Some at0) tb) -> Done s (Obj s1 true false true [] false kp bg (Some at0) tb) -> kp = true ->
  exists l, In l (s_lives s) /\ l_beg l = bg /\ l_tb l = tb /\ l_end l = s1 /\ l_at l = at0 /\ whole s1 /\ (0 <= stands at0 <= place s1 /\ place s1 <= blen (got (c_ph s1)))%Z /\ ((starts_at bg <= stands at0)%Z \/ at0 = s1).
Proof.
  intros Bo Ex _ (l & I & L1 & L2 & L3 & L4 & L5) ->. cbn [o_beg o_tb o_c o_at o_keep] in *. injection L4 as L4. destruct L5 as [W|]; [|discriminate]. exists l. repeat (split; [auto; fail|]).
  destruct (bo_lives _ Bo _ I) as (F & _). rewrite L3, <- L4 in F. split; [exact (form_low _ _ F (or_intror (whole_length _ W)))|]. destruct (ex_life _ Ex _ I) as (_ & X). rewrite L3, <- L4, L1 in X. destruct (proj1 X W) as [Y|Y]; [left; lia|right; exact Y].
Qed.
Lemma root_next x g : length (SH.hd_next (SE.kp_hand x)) <= length g -> forall q, Root (start_in (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) (SH.hd_next (SE.kp_hand x)) q) (K0 ++ g ++ []).
Proof. intros L q. unfold Root, shift. cbn [start_in c_ph got CL.c_w starts_at CL.c_pos]. rewrite !length_app. cbn [length]. lia. Qed.
Lemma root_first w g q : Root (start_in K0 w q) (K0 ++ g ++ w).
Proof. unfold Root, shift. cbn [start_in c_ph got CL.c_w starts_at CL.c_pos]. rewrite !length_app. lia. Qed.
(** A body in chunks ends behind its start. *)
Lemma own_end c : Form c c -> whole c -> Q.rq_ch (c_rq c) = 1%Z -> False.
Proof.
  intros F (w & p & x & W) Ch. destruct F as [v P _|k _ P _|W0 p0 x0 _ P L _ _|e _ P N _|l C P _ _ _ _ _|W0 p0 x0 C P _ _ _ _]; first [congruence|destruct (N w p x); congruence|unfold chunked in C; rewrite Ch in C; discriminate C|idtac].
  rewrite W in P. injection P as <- <- <-. unfold stands in L. rewrite W in L. lia.
Qed.
Lemma placed_in s0 o : Placed s0 -> o_at o = Some s0 -> InBuf o.
Proof.
  intros P E a h k Ea Ph. rewrite E in Ea. injection Ea as <-. unfold Placed in P. unfold stands. rewrite Ph in *. cbn [got]. destruct P as ((D & _) & I). assert (Lb : blen (HSC.hbuf h) = (blen (HSC.h_w h) - HSC.h_d h)%Z) by (apply blen_skip; exact D). lia.
Qed.
Lemma whole_not_close s h k : whole s -> c_ph s <> PClose h k. Proof. intros (w & p & x & E). rewrite E. discriminate. Qed.
Local Ltac keeps := intros o1 [= <-]; eexists; split; [reflexivity|]; cbn [o_beg o_tb o_hand o_left o_c o_at o_keep]; repeat split; auto; discriminate.
Lemma rooted_side s s' : side cd s s' -> Body s -> Extent s -> Rooted s -> Rooted s'.
Proof.
  intros S Bo Ex Rt. destruct S; try (eapply rooted_same; [| | | |exact Rt]; [cbn; rewrite ?length_app; lia|reflexivity|reflexivity|]; cbn [s_cur]; first [discriminate|keeps|intros o1 E1; exists o1; repeat split; auto; fail]).
  - (* a new request *) destruct Rt as [A B D]. assert (R0 : Root s (K0 ++ g ++ d)) by (destruct H; [apply root_first|apply root_next; exact (D _ eq_refl)]).
    split; cbn [s_cur s_lives s_next s_got] in *; [intros o [= <-]; split; [exact R0|]; split; [intros ? ? ?; discriminate|discriminate]|exact B|intros x E1; specialize (D x E1); rewrite length_app; lia].
  - destruct (bo_early _ Bo _ eq_refl eq_refl) as (Lf & _). cbn [o_left] in Lf. subst lf. destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & _). split; cbn [s_cur s_lives s_next s_got] in *; [|exact B|exact D].
    intros o [= <-]. split; [exact R0|]. split; [|discriminate]. refine (placed_in s _ (proj2 (bo_early _ Bo _ eq_refl eq_refl)) _); reflexivity.
  - (* it was read to its end *) destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & Ib & _). cbn [o_beg o_tb] in R0. split; cbn [s_cur s_lives s_next s_got] in *; [|intros l I; apply in_app_or in I as [I|[<-|[]]]; [exact (B l I)|exact R0]|exact D].
    intros o [= <-]. split; [exact R0|]. split; [exact Ib|]. intros _ _. eexists. split; [apply in_or_app; right; left; reflexivity|]. cbn [l_beg l_tb l_end l_at o_beg o_tb o_c o_at]. repeat split; auto.
  - destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & Ib & Dn). destruct (done_life _ _ _ _ _ _ Bo Ex eq_refl (Dn eq_refl eq_refl) eq_refl) as (l & I & Eb & Et & Ee & Ea & W & (P1 & P2) & [St| ->]); [|destruct H0 as (h & k0 & Ph & _); destruct (whole_not_close _ _ _ W Ph)].
    split; cbn [s_cur s_lives s_next s_got] in *; [discriminate|exact B|]. intros x' [= <-]. rewrite <- Eb, <- Ea in St. refine (left_ahead _ l x Ex I (B l I) St _). pose proof (kept_room _ _ H0 (KeptOk _ H)) as K. rewrite Ea, Ee. rewrite <- H1 in K. lia.
  - destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & Ib & Dn). destruct (done_life _ _ _ _ _ _ Bo Ex eq_refl (Dn eq_refl eq_refl) eq_refl) as (l & I & Eb & Et & Ee & Ea & W & (P1 & P2) & [St| ->]); [|destruct H as (h & k0 & Ph & _); destruct (whole_not_close _ _ _ W Ph)].
    split; cbn [s_cur s_lives s_next s_got] in *; [discriminate|exact B|]. intros x' [= <-]. rewrite <- Eb, <- Ea in St. refine (left_ahead _ l x Ex I (B l I) St _). pose proof (late_room _ _ _ H H1) as K. rewrite Ea, Ee. rewrite H0 in *. assert (Pc : (stands at0 <= blen (got (c_ph at0)))%Z) by (destruct H as (h & k0 & Ph & _); exact (Ib _ _ _ eq_refl Ph)). unfold PL.blen in *. rewrite length_app in *. lia.
Qed.
Lemma rooted_client s s' : Cl s s' -> Body s -> Extent s -> Rooted s -> Rooted s'.
Proof.
  intros [S|S|[(o & o' & E & E' & (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7)) Nx _ Go _ Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E F P -> ->] Bo Ex Rt; [exact (rooted_side _ _ S Bo Ex Rt)| | | | |].
  - destruct S; try (eapply rooted_same; [| | | |exact Rt]; [cbn; rewrite ?length_app; lia|reflexivity|reflexivity|]; cbn [s_cur]; first [discriminate|keeps|intros o1 E1; exists o1; repeat split; auto; fail]).
    + destruct (bo_early _ Bo _ eq_refl eq_refl) as (Lf & _). cbn [o_left] in Lf. subst lf. destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & _). split; cbn [s_cur s_lives s_next s_got] in *; [|exact B|exact D].
      intros o [= <-]. split; [exact R0|]. split; [|discriminate]. refine (placed_in s _ (proj2 (bo_early _ Bo _ eq_refl eq_refl)) _); reflexivity.
    + destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & Ib & Dn). destruct (done_life _ _ _ _ _ _ Bo Ex eq_refl (Dn eq_refl eq_refl) eq_refl) as (l & I & Eb & Et & Ee & Ea & W & (P1 & P2) & St).
      assert (P0 : (0 <= place s <= blen (got (c_ph s)))%Z) by lia. pose proof (behind_room _ _ H0 P0) as K. split; cbn [s_cur s_lives s_next s_got] in *; [discriminate|exact B|]. intros x' [= <-]. destruct (ex_life _ Ex _ I) as (X & _). pose proof (B _ I) as R1. cbn [s_got] in X.
      assert (St' : (starts_at bg <= place s)%Z) by (destruct St as [St| ->]; [lia|]; exfalso; destruct (bo_lives _ Bo _ I) as (Fm & _); rewrite Ee, Ea in Fm; exact (own_end _ Fm W H)).
      unfold Root, shift, PL.blen in *. rewrite Eb, Et in *. rewrite Ee in X. lia.
  - refine (rooted_same _ _ _ Li Nx _ Rt); [rewrite Go; lia|]. intros o1 E1. rewrite E' in E1. injection E1 as <-. exists o. rewrite Q1, Q2, Q3, Q4, Q5, Q6 in *. repeat split; auto.
  - destruct S; (eapply rooted_same; [| | | |exact Rt]; [cbn; lia|reflexivity|reflexivity|]); cbn [s_cur]; keeps.
  - eapply rooted_same; [| | | |exact Rt]; [cbn; lia|reflexivity|reflexivity|]. cbn [s_cur]. intros o1 E1. exists o1. repeat split; auto.
  - destruct Rt as [A B D]. destruct (A _ eq_refl) as (R0 & _). cbn [o_beg o_tb] in R0. split; cbn [s_cur s_lives s_next s_got] in *; [|intros l I; apply in_app_or in I as [I|[<-|[]]]; [exact (B l I)|exact R0]|exact D].
    intros o [= <-]. split; [exact R0|]. split; [intros a h k [= <-] Ph; congruence|]. intros _ _. eexists. split; [apply in_or_app; right; left; reflexivity|]. cbn [l_beg l_tb l_end l_at o_beg o_tb o_c o_at o_keep]. auto 8.
Qed.
Theorem rooted_run s : Run s -> Rooted s.
Proof. induction 1 as [|s s' R IH S]; [exact rooted0|exact (rooted_client _ _ S (body_forms _ _ R) (extent_run _ R) IH)]. Qed.
(** Each octet of a message has its place on the line. *)
Theorem on_line_there s l z : Run s -> In l (s_lives s) -> (starts_at (l_beg l) <= z)%Z -> exists q, OnLine l z q.
Proof. intros R I L. pose proof (rt_life _ (rooted_run _ R) _ I) as X. unfold Root in X. exists (Z.to_nat (shift K0 (l_beg l) (l_tb l) + z)). unfold OnLine. lia. Qed.
Theorem body_place_there s l z : Run s -> In l (s_lives s) -> whole (l_end l) -> (stands (l_at l) <= z < place (l_end l))%Z -> exists q, OnLine l z q.
Proof.
  intros R I W L. apply (on_line_there s l z R I). destruct (ex_life _ (extent_run _ R) _ I) as (_ & X). destruct (proj1 X W) as [Y|Y]; [lia|]. rewrite Y in L. rewrite (place_whole _ W) in L. lia.
Qed.
Theorem open_place_there s o at0 z : Run s -> s_cur s = Some o -> o_hand o = true -> o_left o = true -> o_at o = Some at0 -> (stands at0 <= z)%Z -> exists q, Z.of_nat q = (shift K0 (o_beg o) (o_tb o) + z)%Z.
Proof.
  intros R E Hh Hl Ea L. destruct (rt_cur _ (rooted_run _ R) _ E) as (X & _). destruct (ex_cur _ (extent_run _ R) _ E Hl) as (_ & _ & Q). destruct (proj1 Q Hh) as (a & Ea' & St). assert (a = at0) as -> by congruence. unfold Root in X. exists (Z.to_nat (shift K0 (o_beg o) (o_tb o) + z)). lia.
Qed.
(** The first octet of a request that its handler has, or that was read, has a
    place on the line, and it has come. *)
Theorem first_life s l : Run s -> In l (s_lives s) -> (0 <= shift K0 (l_beg l) (l_tb l) + starts_at (l_beg l) < Z.of_nat (length (s_got s)))%Z.
Proof. intros R I. pose proof (rt_life _ (rooted_run _ R) _ I) as X. destruct (ex_life _ (extent_run _ R) _ I) as (L & _ & B). unfold Root, shift, PL.blen in *. lia. Qed.
Theorem first_open s o : Run s -> s_cur s = Some o -> o_hand o = true -> o_left o = true -> (0 <= shift K0 (o_beg o) (o_tb o) + starts_at (o_beg o) < Z.of_nat (length (s_got s)))%Z.
Proof. intros R E Hh Hl. destruct (rt_cur _ (rooted_run _ R) _ E) as (X & _). destruct (ex_cur _ (extent_run _ R) _ E Hl) as ((_ & _ & F) & _ & _ & B). specialize (B Hh). unfold Root, shift, PL.blen in *. lia. Qed.
End BYTES.
