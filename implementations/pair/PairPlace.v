(** * IV1203, IV1204 (file PairPlace): where a server of the pair read its
      requests, from its own run

    [PairFacts.req_at] says from where to where an nginx read its request
    number [i], in one state.  For the origin, [PairFacts.got_is_put_req]
    compares that with what the proxy wrote.  Here nothing is known of the
    writer: not that it sent requests, nor how many, nor where they end.

    - [starts_where]: request [0] begins at the first octet, and request
      [S i] where request [i] ended.  So a request begins at the same octet
      in every state that shows it;
    - [read_before]: the end of request [i] is not before what was taken of
      it in any other state of the history;
    - [reads_meet] (IV1204): two readings with an octet in common, in two
      states of one history, are of the same request, and one that is whole
      goes at least as far as the other.

    These are about one server, and hold for the proxy toward its client and
    for the origin.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace NgxOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree PartRead PairFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Local Abbreviation got := IVNgxCaller.got.
Module XL := DMNgxProxy.NgxProxyLife.

(** Where request [n] begins, by the requests that were read before it. *)
Definition start_of (cd : D.code) (s : D.st) (n : nat) : nat := match n with 0 => 0 | S m => match nth_error (D.s_lives s) m with Some l => end_of cd l | None => 0 end end.

Lemma moves_lives cd s s' : XL.moves cd s s' -> More (D.s_lives s) (D.s_lives s').
Proof. intros M. destruct M as [Sd|h b u A|x u A]; [destruct Sd; cbn [D.s_lives]; first [apply more_refl|apply more_app]|destruct A; apply more_refl|destruct A; apply more_refl]. Qed.

Section OF.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation Step := (CStep Q.conf_default V Call Disp PCall KR).
Local Abbreviation cdx := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Definition Seen (s : D.st) : Prop := exists x t, Xrun x /\ NR x t /\ Alike s t.

(** ** The place of the reader goes forward *)
Lemma refused_stays s s' : Star s s' -> scan s = None -> scan s' = None.
Proof.
  induction 1 as [s|s s1 s2 X _ IH]; intros E; [exact E|]. exfalso. destruct s as [p q ls tr]. unfold scan in E. cbn [c_ph] in E. destruct p as [| | | | | | |e]; try discriminate E. exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X).
Qed.
Lemma along_own r q s s' : Q.Fresh q -> Star (start r q) s -> Star s s' -> forall a b, scan s = Some a -> scan s' = Some b -> (a <= b)%Z.
Proof.
  intros F R St. pose proof (at_star _ _ _ _ _ _ _ _ R (at_start _ _ _ _ _ _ r q F)) as I. clear R. induction St as [s|s s1 s2 X St IH]; intros a b A B; [rewrite A in B; injection B as <-; lia|].
  destruct (scan s1) as [c|] eqn:C; [|rewrite (refused_stays _ _ St C) in B; discriminate B]. pose proof (scan_mono Q.conf_default V Call Disp PCall KR s s1 a c I X A C). specialize (IH (at_step _ _ _ _ _ _ _ _ I X) c b eq_refl B). lia.
Qed.
Lemma along K r q s s' a b : Q.Fresh q -> Star (start_in K r q) s -> Star s s' -> scan s = Some a -> scan s' = Some b -> (a <= b)%Z.
Proof.
  intros F R St A B. destruct (entry_refines K _ _ _ _ _ _ _ _ _ F R) as (t & Rt & Rl). pose proof (at_star _ _ _ _ _ _ _ _ Rt (at_start _ _ _ _ _ _ r q F)) as I.
  destruct (sim_star K _ _ _ _ _ _ _ _ St t I Rl) as (t' & St' & Rl'). rewrite (srel_scan _ _ _ Rl) in A. rewrite (srel_scan _ _ _ Rl') in B.
  destruct (scan t) as [a1|] eqn:A1; [|discriminate A]. destruct (scan t') as [b1|] eqn:B1; [|discriminate B]. injection A as <-. injection B as <-. pose proof (along_own r q t t' F Rt St' a1 b1 A1 B1). lia.
Qed.
Lemma accepted_scan s : accepted s -> scan s = Some (stands s).
Proof. intros (W & pos & out & E). unfold scan, stands. rewrite E. reflexivity. Qed.

(** A request that was read whole has an octet. *)
Lemma past_start K r q s : Q.Fresh q -> Star (start_in K r q) s -> accepted s -> (PL.blen K < stands s)%Z.
Proof.
  intros F St Ac. destruct (entry_refines K _ _ _ _ _ _ _ _ _ F St) as (t & Rt & Rl). pose proof (srel_scan _ _ _ Rl) as Sc. rewrite (accepted_scan _ Ac) in Sc. destruct Ac as (W & pos & out & E). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite E in Pr.
  destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr.
  destruct (accept_parts Q.conf_default V Call Disp PCall KR W' t _ _ _ ltac:(exists r, q; split; [exact F|]; split; [exact Rt|]; exists []; rewrite Et; symmetry; apply app_nil_r) Et) as (hd & bd & lat & z & _ & _ & _ & Pp & _).
  unfold scan in Sc. rewrite Et in Sc. cbn [option_map] in Sc. injection Sc as Sc. lia.
Qed.

(** ** In the model of the IV line *)
Lemma object_facts x o : Xrun x -> j_cur (x_j x) = Some o -> o_left o = true -> Star (o_beg o) (o_req o) /\ exists d, got (c_ph (o_req o)) = got (c_ph (o_beg o)) ++ d /\ K0 ++ j_got (x_j x) = o_tb o ++ d.
Proof.
  intros X Eo Lo. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & _ & Gt & Cu). unfold x_j in *. rewrite Eo in Cu. destruct Cu as (o' & Eo' & B1 & B2 & _ & B3 & B4 & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo' in Iv.
  pose proof (ob_run _ _ _ _ _ _ _ _ _ _ _ _ Iv) as Rn. destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & G & Rd). rewrite (sm_got _ _ Sm), Gt in Rd. rewrite B1, B3, B4 in *. split; [exact Rn|]. exists d. auto.
Qed.
Lemma life_run x n l : Xrun x -> nth_error (j_lives (x_j x)) n = Some l -> Star (l_beg l) (l_end l) /\ accepted (l_end l).
Proof.
  intros X En. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & _). unfold x_j in *. rewrite <- Ls in En.
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l L En) as (St & Ac & _). auto.
Qed.
Lemma first_begun x bg tb : Xrun x -> begun (x_j x) 0 bg tb -> exists w q, bg = start_in K0 w q /\ Q.Fresh q /\ tb = K0 ++ w.
Proof.
  intros X Bn. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & _ & Cu). unfold x_j in *.
  assert (Bn' : begun (i_j i') 0 bg tb) by (refine (begun_same _ _ _ _ _ Ls _ Bn); intros o Eo; rewrite Eo in Cu; destruct Cu as (o' & Eo' & _ & B2 & _ & B3 & B4 & _); exists o'; auto).
  exact (proj1 (begun_facts V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i' E' 0 bg tb L Bn') eq_refl).
Qed.
Definition xstart (x : xst) (n : nat) : Z := match n with 0 => 0%Z | S m => match nth_error (j_lives (x_j x)) m with Some l => (base K0 (l_tb l) (l_beg l) + stands (l_end l))%Z | None => 0%Z end end.
Lemma begun_place x : Xrun x -> forall n bg tb, begun (x_j x) n bg tb -> exists K r q, bg = start_in K r q /\ Q.Fresh q /\ (base K0 tb bg + Z.of_nat (len K) = xstart x n)%Z /\ (0 <= xstart x n)%Z.
Proof.
  intros X. induction n as [|n IH]; intros bg tb Bn.
  - destruct (first_begun x bg tb X Bn) as (w & q & -> & F & ->). exists K0, w, q. split; [reflexivity|]. split; [exact F|]. unfold base, xstart. cbn [start_in c_ph got CL.c_w]. rewrite !length_app. lia.
  - destruct (begun_before _ _ _ _ Bn) as (l & El). destruct (IH _ _ (begun_life _ _ _ El)) as (K & r & q & Eb & F & P & N0).
    destruct (handed_rest V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf x n l bg tb X El Bn) as (K' & r' & q' & Eb' & F' & _ & Pl).
    destruct (sp_past _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x X) n l El) as (_ & _ & Ee). destruct (life_run x n l X El) as (St & Ac).
    pose proof (along K r q (l_beg l) (l_end l) (PL.blen K) _ F ltac:(rewrite Eb; constructor) St ltac:(rewrite Eb; reflexivity) (accepted_scan _ Ac)) as Le.
    exists K', r', q'. split; [exact Eb'|]. split; [exact F'|]. unfold xstart. rewrite El, Ee, <- Pl. split; [reflexivity|]. rewrite Pl, <- Ee. unfold PL.blen in Le. lia.
Qed.

(** ** The same in the model of the pair *)
Lemma shift_base bg tb : NgxFacts.shift K0 bg tb = base K0 tb bg.
Proof. unfold NgxFacts.shift, base. lia. Qed.
Lemma lives_same x t s n l : NR x t -> Alike s t -> nth_error (D.s_lives s) n = Some l -> exists l0, nth_error (j_lives (x_j x)) n = Some l0 /\ l = ml l0.
Proof. intros N A El. rewrite <- (al_lives _ _ A), (nr_lives _ _ N), nth_error_map in El. destruct (nth_error (j_lives (x_j x)) n) as [l0|]; [|discriminate El]. injection El as <-. eauto. Qed.
Lemma lives_back x t s n l0 : NR x t -> Alike s t -> nth_error (j_lives (x_j x)) n = Some l0 -> nth_error (D.s_lives s) n = Some (ml l0).
Proof. intros N A El. rewrite <- (al_lives _ _ A), (nr_lives _ _ N), nth_error_map, El. reflexivity. Qed.
Lemma lives_len x t s : NR x t -> Alike s t -> len (D.s_lives s) = len (j_lives (x_j x)).
Proof. intros N A. rewrite <- (al_lives _ _ A), (nr_lives _ _ N). apply length_map. Qed.
Lemma cur_same x t s o : NR x t -> Alike s t -> D.s_cur s = Some o -> exists o0, j_cur (x_j x) = Some o0 /\ o_req o0 = D.o_c o /\ o_left o0 = D.o_left o /\ o_beg o0 = D.o_beg o /\ o_tb o0 = D.o_tb o.
Proof.
  intros N A Eo. pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. destruct (j_cur (x_j x)) as [o0|]; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 _ Q3 _ _ _ Q6 _ Q8. exists o0. auto 8.
Qed.
Lemma start_same x t s n : Xrun x -> NR x t -> Alike s t -> n <= len (D.s_lives s) -> Z.of_nat (start_of cdx s n) = xstart x n.
Proof.
  intros X N A Le. destruct n as [|m]; [reflexivity|]. cbn [start_of xstart]. destruct (nth_error (D.s_lives s) m) as [l|] eqn:El; [|apply nth_error_None in El; lia].
  destruct (lives_same _ _ _ _ _ N A El) as (l0 & El0 & ->). rewrite El0. destruct (begun_place x X m _ _ (begun_life _ _ _ El0)) as (K & r & q & Eb & F & P & N0). destruct (life_run x m l0 X El0) as (St & Ac).
  pose proof (along K r q (l_beg l0) (l_end l0) (PL.blen K) _ F ltac:(rewrite Eb; constructor) St ltac:(rewrite Eb; reflexivity) (accepted_scan _ Ac)) as L. unfold end_of. cbn [ml D.l_beg D.l_tb D.l_end ocd D.cd_mem]. rewrite shift_base. change (D.stands (l_end l0)) with (stands (l_end l0)). unfold PL.blen in L. lia.
Qed.
(** Of a request that was read whole, and of the one at hand. *)
Theorem whole_at s i l : Seen s -> nth_error (D.s_lives s) i = Some l -> first_of cdx l = start_of cdx s i /\ first_of cdx l < end_of cdx l /\
  exists K r q, D.l_beg l = start_in K r q /\ Q.Fresh q /\ Star (D.l_beg l) (D.l_end l) /\ scan (D.l_end l) = Some (D.stands (D.l_end l)) /\ (Z.of_nat (end_of cdx l) = NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + D.stands (D.l_end l))%Z.
Proof.
  intros (x & t & X & N & A) El. assert (Li : i < len (D.s_lives s)) by (apply nth_error_Some; congruence). pose proof (start_same x t s i X N A ltac:(lia)) as Es. destruct (lives_same _ _ _ _ _ N A El) as (l0 & El0 & ->).
  destruct (begun_place x X i _ _ (begun_life _ _ _ El0)) as (K & r & q & Eb & F & P & N0). destruct (life_run x i l0 X El0) as (St & Ac).
  pose proof (past_start K r q _ F ltac:(rewrite <- Eb; exact St) Ac) as L.
  unfold first_of, end_of. cbn [ml D.l_beg D.l_tb D.l_end ocd D.cd_mem]. rewrite !shift_base. change (D.stands (l_end l0)) with (stands (l_end l0)).
  assert (Sa : NgxFacts.starts_at (l_beg l0) = Z.of_nat (len K)) by (rewrite Eb; reflexivity). rewrite Sa. unfold PL.blen in L.
  split; [lia|]. split; [lia|]. exists K, r, q. split; [exact Eb|]. split; [exact F|]. split; [exact St|]. split; [exact (accepted_scan _ Ac)|lia].
Qed.
Theorem half_at s b e : Seen s -> half s = Some (b, e) -> exists o c K r q, D.s_cur s = Some o /\ D.o_left o = true /\ D.o_beg o = start_in K r q /\ Q.Fresh q /\ Star (D.o_beg o) (D.o_c o) /\ scan (D.o_c o) = Some c /\
  b = start_of cdx s (len (D.s_lives s)) /\ b < e /\ (Z.of_nat e = NgxFacts.shift K0 (D.o_beg o) (D.o_tb o) + c)%Z.
Proof.
  intros (x & t & X & N & A) H. unfold half in H. destruct (D.s_cur s) as [o|] eqn:Eo; [|discriminate H]. destruct (D.o_left o) eqn:Lo; [|discriminate H]. destruct (Nat.eqb_spec (taken o) 0) as [|Tn]; [discriminate H|].
  destruct (cur_same _ _ _ _ N A Eo) as (o0 & Eo0 & Q1 & Q2 & Q3 & Q4). rewrite Lo in Q2. destruct (object_facts x o0 X Eo0 Q2) as (St & d & G & Rd).
  destruct (begun_place x X (len (j_lives (x_j x))) (o_beg o0) (o_tb o0)) as (K & r & q & Eb & F & P & N0); [right; split; [reflexivity|]; exists o0; auto|].
  rewrite Q1, Q3, Q4 in *. pose proof (start_same x t s _ X N A (le_n _)) as Es. rewrite (lives_len _ _ _ N A) in Es at 2. unfold taken in *. rewrite Eb in Tn, H. cbn [scan start_in c_ph CL.c_d CL.c_pos] in Tn, H. destruct (scan (D.o_c o)) as [c|] eqn:Ec; [|destruct (Tn eq_refl)].
  assert (Gt : D.s_got s = j_got (x_j x)) by (rewrite <- (al_got _ _ A); exact (nr_got _ _ N)).
  exists o, c, K, r, q. split; [reflexivity|]. split; [exact Lo|]. split; [exact Eb|]. split; [exact F|]. split; [exact St|]. split; [exact Ec|]. rewrite shift_base. injection H as <- <-.
  apply (f_equal (@length Z)) in G, Rd. rewrite !length_app in *. rewrite Gt. unfold base in *. rewrite Eb in *. cbn [start_in c_ph got CL.c_w] in *. rewrite !length_app in *. unfold PL.blen in *. lia.
Qed.
(** Such a request has a version, so its life ends where its last state
    stands. *)
Lemma life_here s i l : Seen s -> nth_error (D.s_lives s) i = Some l -> life_end cdx l = end_of cdx l.
Proof.
  intros Sn El. destruct (whole_at s i l Sn El) as (_ & _ & _ & _ & _ & _ & _ & _ & Sc & _). unfold life_end. destruct (c_ph (D.l_end l)) as [| | | | | | |e] eqn:Ph; try reflexivity. destruct e; try reflexivity. unfold scan in Sc. rewrite Ph in Sc. discriminate Sc.
Qed.
Theorem starts_where s i a z g fin : Seen s -> req_at cdx s i = Some (a, z, g, fin) -> a = start_of cdx s i /\ i <= len (D.s_lives s) /\ a < z /\ fin = true.
Proof.
  intros Sn H. unfold req_at in H. destruct (nth_error (D.s_lives s) i) as [l|] eqn:El.
  - rewrite (life_here _ _ _ Sn El) in H. injection H as <- <- <- <-. destruct (whole_at s i l Sn El) as (E & L & _). split; [exact E|]. split; [apply Nat.lt_le_incl, nth_error_Some; congruence|auto].
  - destruct (Nat.eqb_spec i (len (D.s_lives s))) as [->|]; [|discriminate H]. destruct (half s) as [(b, e)|] eqn:Hf; [|discriminate H]. injection H as <- <- <- <-. destruct (half_at s b e Sn Hf) as (o & c & K & r & q & _ & _ & _ & _ & _ & _ & E & L & _). split; [exact E|]. split; [apply le_n|]. split; [exact L|reflexivity].
Qed.

(** A request that a handler has was begun: its header section is behind the
    reader. *)
Theorem handed_half s o : Seen s -> D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> exists b e, half s = Some (b, e).
Proof.
  intros (x & t & X & N & A) Eo Lo Ho. pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. destruct (j_cur (x_j x)) as [o0|] eqn:Eo0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Qh Q2 _ _ _ Q3 _ Q4.
  rewrite Lo in Q2. rewrite Ho in Qh. destruct (sp_open _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x X) o0 Eo0 Qh Q2) as (_ & _ & By & _).
  destruct (begun_place x X (len (j_lives (x_j x))) (o_beg o0) (o_tb o0)) as (K & r & q & Eb & F & _ & _); [right; split; [reflexivity|]; exists o0; auto|].
  assert (Hd : exists s1, Star (o_beg o0) s1 /\ (exists h k, c_ph s1 = PClose h k) /\ Star s1 (o_req o0)).
  { pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & _ & _ & Cu). unfold x_j in Eo0. rewrite Eo0 in Cu. destruct Cu as (o' & Eo' & B1 & _ & Bh & B3 & _).
    destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo' in Iv.
    destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv ltac:(congruence)) as (s1 & _ & S1 & Ph & S2 & _). rewrite B1, B3 in *. exists s1. auto. }
  destruct Hd as (s1 & S1 & (h & k & Ph) & S2). pose proof S1 as S1'. rewrite Eb in S1'. destruct (entry_refines K _ _ _ _ _ _ _ _ _ F S1') as (t1 & R1 & Rl). pose proof (at_star _ _ _ _ _ _ _ _ R1 (at_start _ _ _ _ _ _ r q F)) as I1.
  assert (T : In CaPrh (c_tr t1)). { pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ph in Pr. unfold IVNgxCallerRun.At in I1. destruct (c_ph t1); cbn [prel] in Pr; try contradiction Pr. destruct I1 as (_ & ->). apply in_or_app. right. left. reflexivity. }
  pose proof (srel_scan _ _ _ Rl) as Sc. destruct (scan t1) as [a1|] eqn:A1; [|unfold scan in Sc; rewrite Ph in Sc; discriminate Sc]. cbn [option_map] in Sc.
  pose proof (head_pos Q.conf_default V Call Disp PCall KR _ _ R1 (at_start _ _ _ _ _ _ r q F) (fun H => match H with end) T a1 A1) as Pos.
  assert (Se : exists c, scan (o_req o0) = Some c) by (unfold by_length in By; unfold scan; destruct (c_ph (o_req o0)) as [| | | | | | |e]; try contradiction By; [eauto|destruct e; try contradiction By; eauto]). destruct Se as (c & Se).
  pose proof (along K r q _ _ _ _ F S1' S2 Sc Se) as Le.
  unfold half. rewrite Eo, Lo. unfold taken. rewrite <- Q1, <- Q3, Eb, Se. cbn [scan start_in c_ph CL.c_d CL.c_pos]. destruct (Nat.eqb_spec (Z.to_nat (c - (0 + PL.blen K))) 0) as [Z0|_]; [unfold PL.blen in *; lia|]. eauto.
Qed.

(** ** Along a history *)
(** The request at hand in one state, seen from a later one: it is still at
    hand, or it was read whole. *)
Definition Carried (o : D.obj) (n : nat) (s : D.st) : Prop :=
  (len (D.s_lives s) = n /\ exists o', D.s_cur s = Some o' /\ D.o_left o' = true /\ D.o_beg o' = D.o_beg o /\ D.o_tb o' = D.o_tb o /\ Star (D.o_c o) (D.o_c o')) \/
  exists l, nth_error (D.s_lives s) n = Some l /\ D.l_beg l = D.o_beg o /\ D.l_tb l = D.o_tb o /\ Star (D.o_c o) (D.l_end l).
Lemma carried_step o n s s' : XL.moves cdx s s' -> Carried o n s -> Carried o n s'.
Proof.
  intros M [(En & o1 & Eo & Lo & Bo & To & St)|(l & El & X)]; [|right; exists l; split; [exact (more_nth _ _ _ _ (moves_lives _ _ _ M) El)|exact X]].
  assert (One : forall a b, Step a b -> Star (D.o_c o) a -> Star (D.o_c o) b) by (intros a b X Y; exact (cstar_trans _ _ _ _ _ _ _ _ _ Y (cstar_one _ _ _ _ _ _ _ _ X))).
  destruct M as [Sd|h b u A|x u A].
  - destruct Sd; cbn [D.s_cur D.s_lives] in *; try discriminate Eo; try (left; split; [exact En|]; exists o1; repeat (split; [assumption|]); assumption); injection Eo as <-; cbn [D.o_left D.o_beg D.o_tb D.o_c] in *; subst;
      try (left; split; [reflexivity|]; eexists; split; [reflexivity|]; cbn [D.o_left D.o_beg D.o_tb D.o_c]; repeat (split; [first [reflexivity|assumption]|]); first [assumption|eapply One; [|exact St]; first [eassumption|apply SClose; assumption]]); try discriminate Lo.
    right. eexists. split; [cbn [D.s_lives]; rewrite nth_error_app2 by apply le_n; rewrite Nat.sub_diag; reflexivity|]. cbn. auto.
  - destruct A. cbn [D.s_cur D.s_lives] in *. injection Eo as <-. left. split; [exact En|]. eexists. split; [reflexivity|]. auto.
  - destruct A. cbn [D.s_cur D.s_lives] in *. injection Eo as <-. left. split; [exact En|]. eexists. split; [reflexivity|]. auto.
Qed.

Section HISTORY.
Variables (h : nat -> D.st) (M : nat).
Hypothesis Hs : forall k, k <= M -> Seen (h k).
Hypothesis Hm : forall k, k < M -> h (S k) = h k \/ XL.moves cdx (h k) (h (S k)).
Lemma lives_more k k' : k <= k' -> k' <= M -> More (D.s_lives (h k)) (D.s_lives (h k')).
Proof. induction 1 as [|k' L IH]; intros B; [apply more_refl|]. specialize (IH ltac:(lia)). destruct (Hm k' ltac:(lia)) as [->|X]; [exact IH|exact (more_trans _ _ _ IH (moves_lives _ _ _ X))]. Qed.
Lemma carried_along k o : D.s_cur (h k) = Some o -> D.o_left o = true -> forall k', k <= k' -> k' <= M -> Carried o (len (D.s_lives (h k))) (h k').
Proof.
  intros Eo Lo. induction 1 as [|k' L IH]; intros B; [left; split; [reflexivity|]; exists o; repeat split; auto; constructor|]. specialize (IH ltac:(lia)). destruct (Hm k' ltac:(lia)) as [->|X]; [exact IH|exact (carried_step _ _ _ _ X IH)].
Qed.
Lemma start_same_all k k' i : k <= M -> k' <= M -> i <= len (D.s_lives (h k)) -> i <= len (D.s_lives (h k')) -> start_of cdx (h k) i = start_of cdx (h k') i.
Proof.
  assert (W : forall k k', k <= k' -> k' <= M -> i <= len (D.s_lives (h k)) -> start_of cdx (h k) i = start_of cdx (h k') i).
  { intros a b L B Li. destruct i as [|m]; [reflexivity|]. cbn [start_of]. destruct (nth_error (D.s_lives (h a)) m) as [l|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (more_nth _ _ _ _ (lives_more a b L B) E). reflexivity. }
  intros B B' L L'. destruct (Nat.le_ge_cases k k'); [exact (W _ _ H B' L)|symmetry; exact (W _ _ H B L')].
Qed.
Theorem read_start k k' i a z g fin a' z' g' fin' : k <= M -> k' <= M -> req_at cdx (h k) i = Some (a, z, g, fin) -> req_at cdx (h k') i = Some (a', z', g', fin') -> a = a' /\ fin = fin'.
Proof.
  intros B B' R R'. destruct (starts_where _ _ _ _ _ _ (Hs k B) R) as (-> & L & _ & ->). destruct (starts_where _ _ _ _ _ _ (Hs k' B') R') as (-> & L' & _ & ->). split; [exact (start_same_all _ _ _ B B' L L')|reflexivity].
Qed.
Theorem read_before k k' i a z g fin l : k <= M -> k' <= M -> req_at cdx (h k) i = Some (a, z, g, fin) -> nth_error (D.s_lives (h k')) i = Some l -> z <= end_of cdx l.
Proof.
  intros B B' R El. unfold req_at in R. destruct (nth_error (D.s_lives (h k)) i) as [l1|] eqn:E1.
  - rewrite (life_here _ _ _ (Hs k B) E1) in R. injection R as _ <- _ _. assert (l1 = l) as ->; [|apply le_n]. destruct (Nat.le_ge_cases k k') as [L|L]; [pose proof (more_nth _ _ _ _ (lives_more _ _ L B') E1)|pose proof (more_nth _ _ _ _ (lives_more _ _ L B) El)]; congruence.
  - destruct (Nat.eqb_spec i (len (D.s_lives (h k)))) as [->|]; [|discriminate R]. destruct (half (h k)) as [(b, e)|] eqn:Hf; [|discriminate R]. injection R as <- <- _ _.
    destruct (half_at _ _ _ (Hs k B) Hf) as (o & c & K & r & q & Eo & Lo & Eb & F & St & Ec & _ & _ & Ee).
    destruct (Nat.le_ge_cases k k') as [L|L]; [|pose proof (more_nth _ _ _ _ (lives_more _ _ L B) El); congruence].
    destruct (carried_along k o Eo Lo k' L B') as [(En & _)|(l1 & El1 & Bl & Tl & Sl)]; [assert (len (D.s_lives (h k)) < len (D.s_lives (h k'))) by (apply nth_error_Some; congruence); lia|]. rewrite El in El1. injection El1 as <-.
    destruct (whole_at _ _ _ (Hs k' B') El) as (_ & _ & _ & _ & _ & _ & _ & _ & Sc & Ez). rewrite Bl, Tl in Ez. rewrite Eb in St. pose proof (along K r q _ _ _ _ F St Sl Ec Sc). lia.
Qed.
(** IV1204 *)
Theorem reads_meet k k' i i' a z g fin a' z' g' fin' : k <= M -> k' <= M -> req_at cdx (h k) i = Some (a, z, g, fin) -> req_at cdx (h k') i' = Some (a', z', g', fin') -> Nat.max a a' < Nat.min z z' -> i = i' /\ a = a' /\ fin = fin' /\ (g = Complete -> z' <= z).
Proof.
  assert (W : forall k k' i i' a z g fin a' z' g' fin', k <= M -> k' <= M -> req_at cdx (h k) i = Some (a, z, g, fin) -> req_at cdx (h k') i' = Some (a', z', g', fin') -> i < i' -> z <= a').
  { clear k k' i i' a z g fin a' z' g' fin'. intros k k' i i' a z g fin a' z' g' fin' B B' R R' L. destruct (starts_where _ _ _ _ _ _ (Hs k' B') R') as (-> & L' & _). destruct (nth_error (D.s_lives (h k')) i) as [l|] eqn:El; [|apply nth_error_None in El; lia].
    pose proof (read_before k k' i _ _ _ _ l B B' R El) as Z1. assert (Z2 : end_of cdx l = start_of cdx (h k') (S i)) by (cbn [start_of]; rewrite El; reflexivity). rewrite Z2 in Z1. clear Z2 El l R'. revert L'. induction L as [|n L IH]; intros L'; [exact Z1|]. specialize (IH ltac:(lia)).
    destruct (nth_error (D.s_lives (h k')) n) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (whole_at _ _ _ (Hs k' B') El) as (E1 & E2 & _). cbn [start_of]. rewrite El. lia. }
  intros B B' R R' O. assert (i = i') as <-.
  { destruct (Nat.lt_trichotomy i i') as [L|[L|L]]; [pose proof (W _ _ _ _ _ _ _ _ _ _ _ _ B B' R R' L); lia|exact L|pose proof (W _ _ _ _ _ _ _ _ _ _ _ _ B' B R' R L); lia]. }
  destruct (read_start _ _ _ _ _ _ _ _ _ _ _ B B' R R') as (<- & <-). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros ->.
  assert (Q : exists l, nth_error (D.s_lives (h k)) i = Some l /\ z = end_of cdx l). { unfold req_at in R. destruct (nth_error (D.s_lives (h k)) i) as [l|] eqn:E1; [rewrite (life_here _ _ _ (Hs k B) E1) in R; injection R as _ <- _; eauto|]. destruct (_ =? _); [|discriminate R]. destruct (half (h k)) as [(b, e)|]; discriminate R. }
  destruct Q as (l & El & ->). exact (read_before k' k i _ _ _ _ l B' B R' El).
Qed.
End HISTORY.
End OF.
