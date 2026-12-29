(** * SD-2.0-X: [k_cross] alone (SD2-X, independence of the core)

    An intermediary hands a client the response that was made for another's
    request.  Each connection by itself is as it should be.

    - [cross_alone]: whatever the versions, if the core holds of each
      connection then of the whole every other clause holds.  So where it
      fails there it is [k_cross] that fails;
    - [crossed_only]: an execution, HTTP/1.1 on both sides ([HFXPairEx.tale]
      1).  The other five clauses hold, [k_cross] does not, and by the
      deeds alone it is a desync of attribution;
    - [crossed_else]: with the same events on all connections, and the
      response made for that request handed on, the core holds.  So no
      other clause can be made to say it by what is on the wire. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXBack HFXBackH1 QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRCommon TRHop TRStand TROrigin TRActual TRNumber TRCheck TRCross TRTalk TRBack TRBackKinds TROnePlace TRDesync TRPledge TRDesyncVia TRHistPart TRKindEx.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** All but one of the clauses. *)
Definition But_cross {E L} (P : @fact E L -> Prop) : Prop := P_line P /\ P_answer P /\ P_stray P /\ P_life P /\ P_out P.
Lemma but_cross {E L} (P : @fact E L -> Prop) : Core P <-> But_cross P /\ P_cross P.
Proof. rewrite core_parts. unfold But_cross, Others. tauto. Qed.
Lemma less_but {E L} (P Q : @fact E L -> Prop) : (forall f, match f with Relays _ _ | Own _ => True | _ => P f -> Q f end) -> Core Q -> But_cross P.
Proof.
  intros H C. split; [|split; [|split; [|split]]].
  - intros c d A B. exact (k_line _ C _ _ (H (Says c) A) (H (Says d) B)).
  - intros m q c d x y A B D. exact (k_answer _ C _ _ _ _ _ _ (H (Answers m q) A) (H (Says c) B) (H (Says d) D)).
  - intros m c A B. exact (k_stray _ C _ _ (H (Stray m) A) (H (Says c) B)).
  - intros c d x A B. exact (k_life _ C _ _ _ (H (Says c) A) (H (Says d) B)).
  - intros m b b' A B. exact (k_out _ C _ _ _ (H (Exits m b) A) (H (Exits m b') B)).
Qed.
Theorem cross_alone {H E L} (K : H -> @fact E L -> Prop) (M : @fact (H * E) (H * L) -> Prop) : (forall h, Core (K h)) -> But_cross (Joined K M).
Proof.
  intros C. apply (less_but _ (Joined K (fun _ => False))).
  - intros [c|m q|m r|m|m|m b]; try exact I; intros J; inversion J; subst; now constructor.
  - apply hops_core; [exact C|]. intros m q r _ J. inversion J as [| | | |? ? []|].
Qed.

(** ** The execution *)
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation tc n := (map (ev1 cx origin2 F) (tale n)).
Lemma tale_down n : n < 2 -> Core (Facts1 cl2 px (down_ev (tale n))).
Proof.
  intros L. destruct (tale_run n L) as (s & R). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as Rd. refine (settled_core _ _ _ (solid_std px) _ _ Rd _ _); [vm_compute; reflexivity|]. apply run_std in Rd. apply (fair_by _ _ _ _ Rd). vm_compute. reflexivity.
Qed.
Lemma tale_up n c : n < 2 -> Core (Facts1 cx origin2 (up_ev c (tale n))).
Proof.
  intros L. destruct (tale_run n L) as (s & R). destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as (b & Ru). refine (settled_core _ _ _ (solid_std origin2) _ _ Ru _ _); [destruct c as [|[|c]]; vm_compute; reflexivity|].
  apply run_std in Ru. apply (fair_by _ _ _ _ Ru). destruct c as [|[|c]]; vm_compute; reflexivity.
Qed.
Local Opaque tale.
Theorem crossed_only : (exists s, BRun (plan1 cx origin2 F copier) jfresh (tc 1) s) /\
  D_attribution (deeds1_ cl2 px cx origin2 (tc 1)) /\ But_cross (AllB F (h1_back cx origin2) (Facts1 cl2 px) Stood1_ (Asked1_ cl2 px) (Facts1 cx origin2) req_at1 rsp_at1 (tc 1)) /\ ~ core1_ cl2 px cx origin2 (tc 1).
Proof.
  destruct (tale_run 1 Nat.lt_1_2) as (s & R). pose proof (into_b _ _ _ _ _ _ _ R) as Rb. destruct (same_wires _ _ _ _ _ _ _ R) as (W & U).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as Rd.
  assert (As : forall i a, (i, a) = (0, 0) \/ (i, a) = (1, len ga) -> Asked1_ cl2 px (downs_b (tc 1)) i (true, a)).
  { intros i a Q. rewrite W. eexists _, a. split; [exact Rd|]. split; [left|reflexivity]. destruct Q as [[= -> ->]|[= -> ->]]; eexists _, _, _; split; vm_compute; reflexivity. }
  assert (D : D_attribution (deeds1_ cl2 px cx origin2 (tc 1))).
  { refine (DA_passed _ (dn_ (false, 0)) (up_at 1 (false, 0)) (dn_ (true, 0)) (up_at 1 (true, 0)) (dn_ (true, len ga)) _ _ _ _).
    - refine (V_passed _ _ _ _ _ (false, 0) 0 1 (false, 0) (true, 0) _ (As 0 0 (or_introl eq_refl))). exists x0, (OfHand 1). split; [vm_compute; auto|]. split; [split; [reflexivity|vm_compute; lia]|]. split; vm_compute; reflexivity.
    - refine (V_up _ _ _ _ _ 1 (Made_at (false, 0) (true, 0)) _). rewrite U. left. refine (H_made _ x0 true false 0 (len gb) _ _); [vm_compute; auto|vm_compute; reflexivity].
    - refine (V_behalf _ _ _ _ _ 1 (true, 0) 1 (true, len ga) _ (As 1 (len ga) (or_intror eq_refl))). assert (E : map (fun y => (sn_conn y, b_at (h1_back cx origin2) (sn_ask y), sn_src y)) (sends_b (tc 1)) = [(0, 0, Some 0); (1, 0, Some 1)]) by (vm_compute; reflexivity).
      assert (I : In (1, 0, Some 1) (map (fun y => (sn_conn y, b_at (h1_back cx origin2) (sn_ask y), sn_src y)) (sends_b (tc 1)))) by (rewrite E; right; left; reflexivity). apply in_map_iff in I as (y & Ey & I). pose proof (f_equal snd Ey) as E3. pose proof (f_equal (fun z => snd (fst z)) Ey) as E2. pose proof (f_equal (fun z => fst (fst z)) Ey) as E1. cbn [fst snd] in E1, E2, E3. exists y. split; [exact I|]. split; [exact E1|]. split; [exact (f_equal req_at1 (eq_sym E2))|]. refine (eq_trans (f_equal (origin_b F (h1_back cx origin2) (tc 1)) E3) _). vm_compute. reflexivity.
    - vm_compute. discriminate. }
  assert (N : ~ core1_ cl2 px cx origin2 (tc 1)).
  { intros C. refine (one_back (std px) (std origin2) cl2 px cx origin2 (XStep cl2 px) (XStep cx origin2) (solid_std px) (moves_std px) (stops_std px) (solid_std origin2) (frun_h1 cl2 px) (conn_std cx origin2) _ _ _ Rb C _). right. right. now left. }
  split; [eexists; exact Rb|]. split; [exact D|]. split; [|exact N].
  apply cross_alone. apply sides_core. split; [rewrite W; exact (tale_down 1 Nat.lt_1_2)|intros c; rewrite U; exact (tale_up 1 c Nat.lt_1_2)].
Qed.
(** So it is this clause. *)
Corollary crossed_which : ~ P_cross (AllB F (h1_back cx origin2) (Facts1 cl2 px) Stood1_ (Asked1_ cl2 px) (Facts1 cx origin2) req_at1 rsp_at1 (tc 1)).
Proof. intros X. destruct crossed_only as (_ & _ & B & N). apply N. exact (proj2 (but_cross _) (conj B X)). Qed.
(** The response made for the same request, handed on: nothing is wrong,
    and there is no difference on any connection. *)
Theorem crossed_else : (exists s, BRun (plan1 cx origin2 F copier) jfresh (tc 0) s) /\ core1_ cl2 px cx origin2 (tc 0) /\ ~ Desync (deeds1_ cl2 px cx origin2 (tc 0)) /\
  downs_b (tc 0) = downs_b (tc 1) /\ forall c, ups_b c (tc 0) = ups_b c (tc 1).
Proof.
  destruct (tale_run 0 Nat.lt_0_2) as (s & R). pose proof (into_b _ _ _ _ _ _ _ R) as Rb. destruct (same_wires _ _ _ _ _ _ _ R) as (W & U).
  destruct (tale_run 1 Nat.lt_1_2) as (s1 & R1). destruct (same_wires _ _ _ _ _ _ _ R1) as (W1 & U1).
  assert (Gv : forall m i src, GivenB F (h1_back cx origin2) Stood1_ rsp_at1 (tc 0) m i src -> m = (false, 0) /\ i = 0 /\ src = Some (0, (false, 0))).
  { intros m i src (x & s0 & I & (-> & _) & -> & ->). vm_compute in I. destruct I as [I|[]]. injection I as <- <-. split; [reflexivity|]. split; vm_compute; reflexivity. }
  assert (C : core1_ cl2 px cx origin2 (tc 0)).
  { refine (clash_free _ _ _ _ _ (run_down F (h1_back cx origin2) (plan1 cx origin2 F copier) jfresh (Facts1 cl2 px) Stood1_ (Asked1_ cl2 px) req1 req_at1 rsp_at1 (down1_ok cl2 px) _ _ Rb) (run_up F (h1_back cx origin2) (plan1 cx origin2 F copier) jfresh (Facts1 cx origin2) req_at1 req1 (up1_ok cx origin2) _ _ Rb) _).
    split; [rewrite W; exact (tale_down 0 Nat.lt_0_2)|]. split; [intros c; rewrite U; exact (tale_up 0 c Nat.lt_0_2)|]. split.
    - intros m i c p q o G A (q' & A' & S). apply Gv in G as (-> & -> & E). injection E as -> ->. destruct S as (x & I & Cx & _ & O).
      assert (E : map (fun y => (sn_conn y, sn_src y)) (sends_b (tc 0)) = [(0, Some 0); (1, Some 1)]) by (vm_compute; reflexivity). apply (in_map (fun y => (sn_conn y, sn_src y))) in I. rewrite E, Cx in I. destruct I as [I|[I|[]]]; [|discriminate I]. injection I as I. rewrite <- I in O. vm_compute in O. now injection O.
    - intros m i c p q G _ M. apply Gv in G as (_ & _ & E). injection E as -> ->. rewrite U in M. apply stray_same, wire_stray in M as (g & l & w & I & L & _). vm_compute in I. destruct I as [I|[]]; injection I as <- <- <-; vm_compute in L; discriminate L. }
  split; [eexists; exact Rb|]. split; [exact C|]. split; [|split; [rewrite W, W1; vm_compute; reflexivity|intros c; rewrite U, U1; destruct c as [|[|c]]; vm_compute; reflexivity]].
  exact (one_back (std px) (std origin2) cl2 px cx origin2 (XStep cl2 px) (XStep cx origin2) (solid_std px) (moves_std px) (stops_std px) (solid_std origin2) (frun_h1 cl2 px) (conn_std cx origin2) _ _ _ Rb C).
Qed.
