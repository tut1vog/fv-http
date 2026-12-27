(** * SD-II-T-III-A, T44-T60: HCC v1's historical derivations, regressed onto HCC-X1 with HTTP/1.1 boundaries

    [alpha o vw xs] is the HCC-X1 observation ([XOneH1B.hobs]) of one
    HTTP/1.1 hop of HCC v1 ([RHccI.iobs]): the writer's requests with
    their intervals ([iw], the record complete exactly when present), the
    reader's reads ([ir]) and its partial last read ([ip]), the responses
    the reader wrote ([ig], each for its request or connection-level) and
    the writer's response records ([ic]), the response views of [vw], the
    relevant components' divisions of [xs].  It is the interface that
    carries HCC v1's historical violations over (F226): it carries no
    lifecycle and no close, both origins are [External] (an HCC v1
    observation is not an HF execution), and it is never used to claim a
    safe verdict or a correspondence with normal executions.  The views
    are HCC v1's ([XOneH1B.HQ], [XOneH1B.HR]); the response components
    HCC v1 does not observe (fields, content, trailer fields) are unknown.

    For every predicate HCC v1's strict and conditional derivations use
    ([SHist1], [SHist2], [SHist3], [HCCv1.ph01], [HCCv1.ph23]), the same
    predicate gives an HCC-X1 violation of [alpha] (T53-T60), through one
    of HCC-X1's own clauses:

    | predicate                         | units (strict / conditional)   | HCC-X1 clause |
    | [SLHist.StartInside] via [RHist5.Rep] | PH-01                      | [Boundary] ([x_ph01]) |
    | [SLHist.TwoInOne] via [RHist5.Rep]    | PH-09, PH-23               | [Boundary] ([x_ph23]) |
    | [SHist3.StartsInside]             | PH-05, PH-08, PH-19 (partial reads) / PH-33, PH-04 | [Boundary] ([x_starts_inside]) |
    | [SHist2.BodyAsNext]               | PH-05, PH-18 / PH-21           | [Boundary] ([x_body_next]) |
    | [SHist2.EarlyCut]                 | PH-19 / PH-20                  | [Boundary] ([x_early_cut]) |
    | [SHist2.BodyAsNextO] on a client hop | — / PH-32                   | [Boundary] ([x_body_next_o]) |
    | [SHist3.Crosses]                  | PH-22 / PH-06                  | [Boundary] ([x_crosses]) |
    | [SHist3.CrossRecord]              | PH-40 / PH-41                  | [Boundary] of the responses ([x_cross_record]) |
    | [SHist3.OverReadNext]             | PH-39                          | [Boundary] of the responses ([x_ph39_next]) |
    | [SHist1.RoleSplit]                | PH-24                          | [Changed], [Misattr] or [Boundary] ([x_role_split]) |
    | [SHist1.TargetSplit]              | PH-13, PH-14 / PH-54, PH-15, PH-16, PH-53 | the same ([x_target_split]) |
    | [SHist2.FieldSplit]               | PH-10 / PH-30                  | the same ([x_field_split]) |
    | method split ([SHist1.role_not_hccixr]) | — / PH-29                | the same ([x_method_split]) |
    | [SHist2.ComponentSplit]           | — / PH-03, PH-07               | [CompConflict] ([x_component_split]) |

    Request instances are identified by the bytes: a read whose interval
    is no written request's interval has no delivery evidence, and with
    the writer's record complete that is the boundary clause; a read with
    another written request's interval is a misattribution; a read with
    its own request's interval and another view is a changed content. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri RHop4 RField5 RResp5 RHccI RHop5 HCCv1 XOne XOneDec XOneH1B.
From Stdlib Require Finite.
From FvHttp Require H1Joint SMCore SLHist SFinal SNTarget RHist5 SHist1 SHist2 SHist3.
Import ListNotations.

Local Notation span := (nat * nat)%type.

Definition qrec (p : nat * (span * qview)) : span * option nat * hv := (fst (snd p), Some (fst p), HQ (snd (snd p))).

Definition rvof (l : list (span * rview)) (s : span) : rview :=
  match find (fun x => span_eqb (fst x) s) l with Some x => snd x | None => RV None None None None None end.

Definition relevantb (c : cobs) : bool := cduty c && csame c.

Definition qnone : qview := QV None None None None None None.
Definition prec (o : @iobs qview) (s : span) : span * option nat * hv := (s, Some (length (ir o)), HQ qnone).

Definition alpha (o : @iobs qview) (vw : list (span * rview) * list (span * rview)) (xs : list cobs) : hobs :=
  HObs (BDir (match iw o with Some w => map qrec (indexed w) | None => [] end) (map qrec (indexed (ir o))) (option_map (prec o) (ip o))
          (match iw o with Some _ => true | None => false end) true)
       (BDir (map (fun x => (fst x, snd x, HR (rvof (fst vw) (fst x)))) (ig o))
             (map (fun x => (snd x, Some (fst x), HR (rvof (snd vw) (snd x)))) (ic o)) None true true)
       (map cdiv (filter relevantb xs)) [] [] [] [] External External false.

(** ** Well-formedness carries over *)
Lemma combine_seq_map_snd {A} (l : list A) b : map snd (combine (seq b (length l)) l) = l.
Proof. revert b. induction l as [|a l IH]; intros b; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma map_snd_indexed {A} (l : list A) : map snd (indexed l) = l.
Proof. apply combine_seq_map_snd. Qed.

Lemma combine_seq_map_fst {A} (l : list A) b : map fst (combine (seq b (length l)) l) = seq b (length l).
Proof. revert b. induction l as [|a l IH]; intros b; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma map_fst_indexed {A} (l : list A) : map fst (indexed l) = seq 0 (length l).
Proof. apply combine_seq_map_fst. Qed.

Lemma bsp_qrecs (l : list (span * qview)) : map bsp (map qrec (indexed l)) = map fst l.
Proof. rewrite map_map. unfold bsp, qrec. cbn. rewrite <- (map_snd_indexed l) at 2. rewrite map_map. reflexivity. Qed.

Lemma nodup_seq_ids (l : list (span * option nat * hv)) :
  NoDup (map wi (map (fun p => Wr (0, fst p) (bkey (snd p)) (bval (snd p))) (indexed l))).
Proof.
  rewrite !map_map. cbn.
  assert (E : map (fun x : nat * (span * option nat * hv) => ((0, fst x) : iid)) (indexed l) = map (fun n => ((0, n) : iid)) (seq 0 (length l)))
    by (rewrite <- map_fst_indexed, map_map; reflexivity).
  rewrite E. apply Finite.Injective_map_NoDup; [intros a b X; injection X as X; exact X|apply seq_NoDup].
Qed.

Lemma nodup_seq_pos (l : list (span * option nat * hv)) (f : span -> option iid) (extra : list (@rrec hv)) :
  (forall x, In x extra -> rp x = length l) -> length extra <= 1 ->
  NoDup (map rp (map (fun p => Rd (fst p) (bkey (snd p)) (f (bsp (snd p))) (bval (snd p))) (indexed l) ++ extra)).
Proof.
  intros E L. rewrite map_app, map_map. cbn. rewrite map_fst_indexed. apply NoDup_app; [apply seq_NoDup| |].
  - destruct extra as [|x [|y t]]; [constructor|constructor; [intros []|constructor]|cbn in L; lia].
  - intros a A B. apply in_map_iff in B as (x & <- & B). rewrite (E x B) in A. apply in_seq in A. lia.
Qed.

Lemma pos_xdir b : NoDup (map rp (r (xdir b))).
Proof.
  apply nodup_seq_pos; destruct (bp b) as [z|]; cbn; [intros x [<-|[]]; reflexivity|intros x []|lia|lia].
Qed.

Lemma qrecs_keyed (l : list (span * qview)) x : In x (map qrec (indexed l)) -> bkey x <> None.
Proof. intros X. apply in_map_iff in X as (p & <- & _). discriminate. Qed.

Lemma alpha_wf o vw xs : ObsWF o -> IpOK o -> HWF (alpha o vw xs).
Proof.
  intros (Sw & Sr & Sg & Sc) Ip. split; [|split; (split; [|split])].
  - split; [split; [apply nodup_seq_ids|apply pos_xdir]|split; [split; [apply nodup_seq_ids|apply pos_xdir]|]].
    split; [apply keyed_xdir|].
    + intros x X. unfold alpha, hq, bw in X. destruct (iw o) as [w|]; [exact (qrecs_keyed _ _ X)|destruct X].
    + intros x X. exact (qrecs_keyed _ _ X).
    + intros x X. unfold alpha, hq, bp in X. destruct (ip o); cbn in X; [injection X as <-; discriminate|discriminate X].
    + repeat split; first [apply NoDup_nil | intros k K; destruct K].
  - unfold alpha, hq, bw. destruct (iw o) as [w|] eqn:E; [rewrite bsp_qrecs; exact (Sw w eq_refl)|split; [intros i j L1 L2; cbn in L2; lia|intros j L; cbn in L; lia]].
  - unfold alpha, hq, br. rewrite bsp_qrecs. exact Sr.
  - intros p P. unfold alpha, hq, bp in P. destruct (ip o) as [sp|] eqn:E; [|discriminate P]. cbn in P. injection P as <-. exact (Ip sp E).
  - unfold alpha, hr, bw. rewrite map_map. exact Sg.
  - unfold alpha, hr, br. rewrite map_map. exact Sc.
  - intros p P. discriminate P.
Qed.

(** ** Membership *)
Lemma qrec_in (l : list (span * qview)) s v : In (s, v) l -> exists j, In (s, Some j, HQ v) (map qrec (indexed l)).
Proof.
  intros I. apply In_nth_error in I as (j & N). exists j. apply in_map_iff. exists (j, (s, v)). split; [reflexivity|exact (indexed_of_nth _ _ _ N)].
Qed.

Lemma in_bsp_qrecs (l : list (span * qview)) s : In s (map bsp (map qrec (indexed l))) <-> In s (map fst l).
Proof. rewrite bsp_qrecs. tauto. Qed.

(** ** Boundaries (T41-T48) *)
Theorem starts_inside_x o vw xs : ObsWF o -> SHist3.StartsInsideO o -> Boundary (hq (alpha o vw xs)).
Proof.
  intros (Sw & _) (w & a & b & s & Ew & Iw & Rs & L). pose proof (Sw w Ew) as Sq. cbn. rewrite Ew. split; [reflexivity|].
  destruct Rs as [(v & I)|E].
  - left. destruct (qrec_in _ _ _ I) as (j & J). exists (s, Some j, HQ v). split; [exact J|]. cbn. rewrite in_bsp_qrecs.
    intros Is. exact (SHist3.seq_no_inside _ (a, b) s Sq Iw Is L).
  - right. exists (prec o s). split; [rewrite E; reflexivity|]. intros (y & Y & F & _). apply (SHist3.seq_no_inside _ (a, b) (bsp y) Sq Iw); [|cbn in *; lia].
    apply in_bsp_qrecs. apply in_map. exact Y.
Qed.

Theorem crosses_x o vw xs : ObsWF o -> SHist3.CrossesO o -> Boundary (hq (alpha o vw xs)).
Proof.
  intros (Sw & _) (w & a & b & s & Ew & Iw & Rs & L). pose proof (Sw w Ew) as Sq. cbn. rewrite Ew. split; [reflexivity|].
  destruct Rs as [(v & I)|E].
  - left. destruct (qrec_in _ _ _ I) as (j & J). exists (s, Some j, HQ v). split; [exact J|]. cbn. rewrite in_bsp_qrecs.
    intros Is. exact (SHist3.seq_no_inside _ s (a, b) Sq Is Iw L).
  - right. exists (prec o s). split; [rewrite E; reflexivity|]. intros (y & Y & F & G). apply (SHist3.seq_no_inside _ (bsp y) (a, b) Sq); [|exact Iw|cbn in *; lia].
    apply in_bsp_qrecs. apply in_map. exact Y.
Qed.

Theorem cross_record_x o vw xs : ObsWF o -> SHist3.CrossRecordO o -> Boundary (hr (alpha o vw xs)).
Proof.
  intros (_ & _ & Sg & _) (i & s & t & g & Ic & It & L). cbn. split; [reflexivity|]. left.
  exists (s, Some i, HR (rvof (snd vw) s)). split; [apply in_map_iff; exists (i, s); auto|]. cbn. rewrite map_map. cbn. intros Is.
  apply (SHist3.seq_no_inside _ s t Sg Is); [|exact L]. apply in_map_iff. exists (t, g). auto.
Qed.

(** Two reads inside one write: the second starts inside it. *)
Lemma two_in_one_starts (o : @iobs qview) x : ObsWF o -> RHist5.Rep x o -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> SHist3.StartsInsideO o.
Proof.
  intros (_ & (Er & Nr) & _) ((w & Ew & Mw) & Mr) (k & j0 & j1 & (L0 & L1) & Lk & (A0 & B0 & C0) & (A1 & B1 & C1)).
  rewrite <- Mw in Lk, A0, B0, A1, B1. rewrite <- Mr in L1, A0, B0, C0, A1, B1, C1.
  pose proof (Er j0 j1 L0 L1) as X.
  exists w, (fst (nth k (map fst w) (0, 0))), (snd (nth k (map fst w) (0, 0))), (nth j1 (map fst (ir o)) (0, 0)).
  split; [exact Ew|split; [rewrite <- surjective_pairing; apply nth_In; exact Lk|split; [left; apply SHist3.in_fst; apply nth_In; exact L1|lia]]].
Qed.

Lemma start_inside_starts (o : @iobs qview) x : RHist5.Rep x o -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) -> SHist3.StartsInsideO o.
Proof.
  intros ((w & Ew & Mw) & Mr) (j & k & Lj & Lk & _ & L). rewrite <- Mw in Lk, L. rewrite <- Mr in Lj, L.
  exists w, (fst (nth k (map fst w) (0, 0))), (snd (nth k (map fst w) (0, 0))), (nth j (map fst (ir o)) (0, 0)).
  split; [exact Ew|split; [rewrite <- surjective_pairing; apply nth_In; exact Lk|split; [left; apply SHist3.in_fst; apply nth_In; exact Lj|exact L]]].
Qed.

(** ** Views (T48) *)

Lemma nth_combine_seq {A} (l : list A) b n a : nth_error l n = Some a -> nth_error (combine (seq b (length l)) l) n = Some (b + n, a).
Proof.
  revert b n. induction l as [|c l IH]; intros b n N; [destruct n; discriminate|].
  destruct n as [|n]; cbn in N |- *; [injection N as ->; rewrite Nat.add_0_r; reflexivity|].
  rewrite (IH (S b) n N). f_equal. f_equal. lia.
Qed.

Lemma nth_indexed {A} (l : list A) n a : nth_error l n = Some a -> nth_error (indexed l) n = Some (n, a).
Proof. intros N. exact (nth_combine_seq l 0 n a N). Qed.

Lemma nth_qrecs (l : list (span * qview)) j s v : nth_error l j = Some (s, v) -> nth_error (map qrec (indexed l)) j = Some (s, Some j, HQ v).
Proof. intros N. rewrite nth_error_map, (nth_indexed _ _ _ N). reflexivity. Qed.

(** One request, the writer's and the reader's views not agreeing: a
    conflict of HCC-X1, whichever written request the read's bytes are. *)
Theorem view_split_x o vw xs wl j sp v sp' v' : iw o = Some wl -> nth_error wl j = Some (sp, v) -> nth_error (ir o) j = Some (sp', v') ->
  ~ qok1 v v' -> DirConflict hok (rqs (xone (alpha o vw xs))) \/ Boundary (hq (alpha o vw xs)).
Proof.
  intros Ew Nw Nr N. set (bw0 := map qrec (indexed wl)).
  assert (Xr : In (Rd j (Some j) (srcof bw0 sp') (HQ v')) (r (xdir (hq (alpha o vw xs))))).
  { cbn. rewrite Ew. apply in_or_app. left. apply in_map_iff. exists (j, (sp', Some j, HQ v')). split; [reflexivity|].
    apply indexed_of_nth. exact (nth_qrecs _ _ _ _ Nr). }
  destruct (srcof bw0 sp') as [i|] eqn:S.
  - destruct (srcof_some _ _ _ S) as (n & y & -> & Ny & By).
    assert (Yw : In (Wr (0, n) (bkey y) (bval y)) (w (xdir (hq (alpha o vw xs))))).
    { cbn. rewrite Ew. apply in_map_iff. exists (n, y). split; [reflexivity|exact (indexed_of_nth _ _ _ Ny)]. }
    unfold bw0 in Ny. rewrite nth_error_map in Ny. destruct (nth_error (indexed wl) n) as [[n' [s1 v1]]|] eqn:Iw; [|discriminate Ny].
    cbn in Ny. injection Ny as <-. pose proof (indexed_nth _ _ _ (nth_error_In _ _ Iw)) as Wn.
    assert (En : n' = n).
    { symmetry. apply (proj1 (NoDup_nth_error (map fst (indexed wl)))) ; [rewrite map_fst_indexed; apply seq_NoDup| |].
      - rewrite length_map. apply nth_error_Some. rewrite Iw. discriminate.
      - rewrite !nth_error_map, Iw. cbn. pose proof (nth_error_In _ _ Iw) as I. apply indexed_nth in I.
        rewrite (nth_indexed _ _ _ I). reflexivity. }
    subst n'. cbn in By, Yw. destruct (Nat.eq_dec n j) as [->|D].
    + rewrite Nw in Wn. injection Wn as <- <-. left. right. left.
      exists (Rd j (Some j) (Some (0, j)) (HQ v')), (Wr (0, j) (Some j) (HQ v)). cbn.
      split; [exact Xr|split; [exact Yw|split; [reflexivity|split; [reflexivity|intros H; exact (N (hok_HQ _ _ H))]]]].
    + left. left. exists (Rd j (Some j) (Some (0, n)) (HQ v')), (Wr (0, n) (Some n) (HQ v1)). cbn.
      split; [exact Xr|split; [exact Yw|split; [reflexivity|intros E; injection E as E; exact (D (eq_sym E))]]].
  - right. cbn. rewrite Ew. split; [reflexivity|left]. exists (sp', Some j, HQ v'). split; [|exact (srcof_none _ _ S)].
    apply nth_error_In with j. exact (nth_qrecs _ _ _ _ Nr).
Qed.

Lemma comp_x o vw xs : SHist2.CompSplitO o xs -> CompConflict (hq (alpha o vw xs)) (hcomp (alpha o vw xs)).
Proof.
  intros (c & I & (D & Sm) & S). exists (cdiv c). split; [apply in_map; apply filter_In; split; [exact I|unfold relevantb; rewrite D, Sm; reflexivity]|].
  cbn. rewrite bsp_qrecs. exact S.
Qed.

(** ** On HCC v1's observation *)
Definition alpha_e (e : HCCv1.Observation) : hobs := alpha (SHist1.up_of e) (uvw e) (ux (hx e)).

Lemma wf_e e : HCCv1.WF e -> HWF (alpha_e e).
Proof. intros W. apply alpha_wf; [exact (SHist3.up_obswf e W)|]. destruct W as ((_ & _ & _ & _ & _ & Ip) & _). exact Ip. Qed.

Lemma req_side_viol o : HWF o -> DirConflict hok (rqs (xone o)) \/ Boundary (hq o) -> HViol o.
Proof. intros W [C|B]; [exact (req_viol o W C)|exact (boundary_viol o W (or_introl B))]. Qed.

Theorem x_ph01 e x : HCCv1.WF e -> RHist5.Rep x (SHist1.up_of e) -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) -> HViol (alpha_e e).
Proof. intros W R F. apply boundary_viol; [exact (wf_e e W)|left]. apply starts_inside_x; [exact (SHist3.up_obswf e W)|exact (start_inside_starts _ x R F)]. Qed.

Theorem x_ph23 e x : HCCv1.WF e -> RHist5.Rep x (SHist1.up_of e) -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> HViol (alpha_e e).
Proof.
  intros W R F. apply boundary_viol; [exact (wf_e e W)|left].
  apply starts_inside_x; [exact (SHist3.up_obswf e W)|exact (two_in_one_starts _ x (SHist3.up_obswf e W) R F)].
Qed.

Theorem x_starts_inside e : HCCv1.WF e -> SHist3.StartsInside e -> HViol (alpha_e e).
Proof. intros W F. apply boundary_viol; [exact (wf_e e W)|left]. exact (starts_inside_x _ _ _ (SHist3.up_obswf e W) F). Qed.

Theorem x_body_next e : HCCv1.WF e -> SHist2.BodyAsNext e -> HViol (alpha_e e).
Proof. intros W F. apply x_starts_inside; [exact W|]. apply SHist3.read_inside_starts. exact (SHist2.body_inside qs _ F). Qed.

Theorem x_early_cut e : HCCv1.WF e -> SHist2.EarlyCut e -> HViol (alpha_e e).
Proof. intros W F. apply x_starts_inside; [exact W|]. apply SHist3.read_inside_starts. exact (SHist2.cut_inside _ F). Qed.

Theorem x_crosses e : HCCv1.WF e -> SHist3.Crosses e -> HViol (alpha_e e).
Proof. intros W F. apply boundary_viol; [exact (wf_e e W)|left]. exact (crosses_x _ _ _ (SHist3.up_obswf e W) F). Qed.

Theorem x_cross_record e : HCCv1.WF e -> SHist3.CrossRecord e -> HViol (alpha_e e).
Proof. intros W F. apply boundary_viol; [exact (wf_e e W)|right]. exact (cross_record_x _ _ _ (SHist3.up_obswf e W) F). Qed.

Theorem x_ph39_next e : HCCv1.WF e -> SHist3.OverReadNext e -> HViol (alpha_e e).
Proof. intros W F. exact (x_cross_record e W (SHist3.over_next_cross e F)). Qed.

Theorem x_role_split e : HCCv1.WF e -> SHist1.RoleSplit e -> HViol (alpha_e e).
Proof.
  intros W (w & j & sp & v & sp' & v' & n & n' & Ew & Nw & Nr & S & S' & D). apply req_side_viol; [exact (wf_e e W)|].
  apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (_ & _ & _ & _ & _ & A). exact (D (A n n' S S')).
Qed.

Theorem x_target_split e : HCCv1.WF e -> SHist1.TargetSplit e -> HViol (alpha_e e).
Proof.
  intros W (w & j & sp & v & sp' & v' & t & t' & x & x' & Ew & Nw & Nr & T & T' & I & I' & D). apply req_side_viol; [exact (wf_e e W)|].
  apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (_ & A & _). exact (D (A t t' T T' x x' I I')).
Qed.

Theorem x_field_split e : HCCv1.WF e -> SHist2.FieldSplit e -> HViol (alpha_e e).
Proof.
  intros W (w & j & sp & v & sp' & v' & f & f' & Ew & Nw & Nr & F & F' & D). apply req_side_viol; [exact (wf_e e W)|].
  apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (_ & _ & A & _). exact (D (A f f' F F')).
Qed.

(** PH-29's local fact: one request, two methods. *)
Theorem x_method_split e w j sp v sp' v' m m' : HCCv1.WF e -> iw (SHist1.up_of e) = Some w -> nth_error w j = Some (sp, v) ->
  nth_error (ir (SHist1.up_of e)) j = Some (sp', v') -> qm v = Some m -> qm v' = Some m' -> m <> m' -> HViol (alpha_e e).
Proof.
  intros W Ew Nw Nr M M' D. apply req_side_viol; [exact (wf_e e W)|]. apply (view_split_x _ _ _ w j sp v sp' v' Ew Nw Nr). intros (A & _). exact (D (A m m' M M')).
Qed.

Theorem x_component_split e : HCCv1.WF e -> SHist2.ComponentSplit e -> HViol (alpha_e e).
Proof. intros W F. apply comp_viol; [exact (wf_e e W)|exact (comp_x _ _ _ F)]. Qed.

(** PH-32: the same fact on a client hop. *)
Theorem x_body_next_o o vw xs : ObsWF o -> IpOK o -> SHist2.BodyAsNextO qs o -> HViol (alpha o vw xs).
Proof.
  intros Wf Ip F. apply boundary_viol; [exact (alpha_wf o vw xs Wf Ip)|left]. apply (starts_inside_x _ _ _ Wf).
  destruct (SHist2.body_inside qs o F) as (w & Ew & j & k & Lj & Lk & Ne & L).
  exists w, (fst (nth k (map fst w) (0, 0))), (snd (nth k (map fst w) (0, 0))), (nth j (map fst (ir o)) (0, 0)).
  split; [exact Ew|split; [rewrite <- surjective_pairing; apply nth_In; exact Lk|split; [left; apply SHist3.in_fst; apply nth_In; exact Lj|exact L]]].
Qed.
