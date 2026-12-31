(** * SK-II-A: delivery of upstream-derived bytes, without a persistence
    hypothesis on either connection.  The domain is the B4 front history. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFServerRead HFServerConn HFClientConn.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxFacts NgxRefuse.
From DMNgxProxy Require NgxProxyWide NgxProxyChunk.
From DMJoint Require PairTwo ChunkPass WidePass.
From DMJoint Require Import NgxCorr ReqMade ReqAgree RespAgree PairFacts BothRefuse.
From DMJoint Require BodyAgree ReuseAgree.
From IVPair Require Import PairLined ClientRun FrontRun RefusedPassed WidePassed WideWhole PartHeld
  RefuseTurn RefuseFirm RefuseNgx RefuseWit.
From IVPair Require ConnSide ConnDrawn RefuseTaken RefuseInstance WholeWit RefusedWit TakenFrom.
From IVWhole Require Import OneDomain.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module PW := DMNgxProxy.NgxProxyWide.
Module NR := DMNginx.NgxRefuse.
Module RT := IVPair.RefuseTaken.
Local Abbreviation len := List.length.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation A := (Both_all c cd1 cd2 hostv h M).
Local Abbreviation J := (OneDomain.jb cd1 cd2 hostv h M).
Local Abbreviation Px := (jo_px J).
Local Abbreviation Ox := (jo_or J).
Local Abbreviation Nx := (X.p_n Px).
Local Abbreviation Dom := (body_at c cd1 cd2 hostv Ct1 h M H Do M (le_n M)).
Local Abbreviation L := (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).

(** Client interpretation agrees with the proxy's record even if the
    downstream response is incomplete. *)
Lemma used_number p i d e :
  ConnSide.Used_c A Down tt p i -> ConnDrawn.In_resp Nx d p ->
  nth_error (D.s_resp Nx) d = Some e -> D.e_no e = i.
Proof.
  intros U [_ R] E.
  destruct (ConnSide.used_in A Down L p i U) as (k & j & I & An & _).
  assert (Ip : ConnSide.In_put A Down M d p).
  { exists (upto (D.s_resp Nx) d), (upto (D.s_resp Nx) (S d)),
      (grade_of (D.e_upto e)), (D.e_final e). split; [|exact R].
    apply (resp_is c cd1 cd2 hostv h M H _ _ _ _ _ _ _ (or_introl eq_refl)).
    split; [apply le_n|]. change (resp_at Nx d = Some (upto (D.s_resp Nx) d, upto (D.s_resp Nx) (S d), grade_of (D.e_upto e), D.e_final e)).
    unfold resp_at. rewrite E. reflexivity. }
  pose proof (ConnSide.in_one A Down L _ _ _ _ _ I Ip) as ->.
  refine (li_answer A L M k Down d _ _ _ An).
  apply (lift_f c cd1 cd2 hostv h M H). split; [apply le_n|].
  change (option_map D.e_no (nth_error (D.s_resp Nx) d) = Some (D.e_no e)).
  now rewrite E.
Qed.

Definition Inside (q m : nat) : Prop :=
  upto (D.s_resp Ox) m <= q < upto (D.s_resp Ox) (S m).

(** The position q is a dependency in an actual write step. No equality of
    byte values is required for transformed fields. *)
Theorem delivered_for p i u q :
  ConnSide.Used_c A Down tt p i -> RT.real_took_b c cd1 cd2 hostv h M tt p u tt q ->
  u = 0 /\ exists m, Inside q m /\ sent_for Px 0 m = Some i /\
    (exists g, nth_error (D.s_resp Ox) m = Some g /\ D.e_no g = m) /\
    exists d e, In (d, Some (0, m)) (X.p_src Px) /\
      nth_error (D.s_resp Nx) d = Some e /\ D.e_no e = i.
Proof.
  intros U [_ (k & b & y & f & r & K & Ac & I & ->)].
  destruct (RefuseInstance.row_at_origin c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do
    k p u b y f r K Ac I) as (-> & d & m & eo & Src & Ir & _ & R & _).
  destruct (BodyAgree.body_passed_on cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex J d 0 m Dom Src)
    as [_ (l & a & t & g & w & x & e & v & Chain)].
  destruct Chain as [(Ed & _) _ (Ea & Na & _) _ (Eg & Ng & _) _ _ _ _].
  pose proof (used_number p i d e U Ir Ed) as Ni.
  split; [reflexivity|]. exists m. split; [exact R|]. split.
  - destruct (ReuseAgree.asked_at Px m a Ea) as (z & cs & _ & Ez & Et).
    unfold sent_for, on_conn. rewrite Ez, Et. cbn [option_map]. now rewrite Na, Ni.
  - split; [exists g; auto|exists d, e; auto].
Qed.

Definition Contributes (i m : nat) : Prop :=
  exists p q, ConnSide.Used_c A Down tt p i /\
    RT.real_took_b c cd1 cd2 hostv h M tt p 0 tt q /\ Inside q m.

Lemma contributor i m : Contributes i m ->
  sent_for Px 0 m = Some i /\ exists d e, In (d, Some (0, m)) (X.p_src Px) /\
    nth_error (D.s_resp Nx) d = Some e /\ D.e_no e = i.
Proof.
  intros (p & q & U & T & B).
  destruct (delivered_for p i 0 q U T) as (_ & n & R & S0 & _ & W).
  assert (m = n) as ->.
  { unfold Inside in *. destruct (Nat.lt_trichotomy m n) as [Lt|[Eq|Gt]]; [|exact Eq|].
    - pose proof (ReuseAgree.upto_le (D.s_resp Ox) (S m) n Lt). lia.
    - pose proof (ReuseAgree.upto_le (D.s_resp Ox) (S n) m Gt). lia. }
  auto.
Qed.

Theorem delivery_isolation i j m n :
  Contributes i m -> Contributes j n -> (m = n <-> i = j).
Proof.
  intros C C'.
  destruct (contributor _ _ C) as (_ & d & e & S1 & E1 & <-).
  destruct (contributor _ _ C') as (_ & d' & e' & S2 & E2 & <-).
  exact (proj1 (BodyAgree.body_passed_apart cd1 cd2 hostv Free []
    J d d' m n e e' Dom S1 S2 E1 E2)).
Qed.

Theorem reuse_requires_completion m n :
  m < n -> n < len (asked Px) ->
  ReuseAgree.Settled Px Ox m /\ ReuseAgree.Separated Px Ox m n.
Proof.
  exact (BodyAgree.body_settled cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex J m n Dom).
Qed.

(** Inspect the state BEFORE a new attempt is added on an existing
    connection, not merely the final state of the history. *)
Local Abbreviation at_j := (OneDomain.jb cd1 cd2 hostv h).
Theorem before_reuse k u cs :
  k < M -> X.p_cs (jo_px (at_j k)) = u :: cs ->
  asked (jo_px (at_j (S k))) <> asked (jo_px (at_j k)) ->
  let p := jo_px (at_j k) in let s := jo_or (at_j k) in
  X.there u = [] /\ X.u_got u = D.octz (D.s_wire s) /\
  D.s_wire s = NgxFacts.texts (D.s_resp s) /\ len (D.s_resp s) = len (asked p) /\
  (forall i, i < len (asked p) -> ReuseAgree.Settled p s i) /\
  exists a, asked (jo_px (at_j (S k))) = asked p ++ [a].
Proof.
  intros K. pose proof (hj_hist c cd1 cd2 hostv h M H) as Hj.
  refine (BodyAgree.body_moment cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex
    (at_j k) (at_j (S k)) u cs (body_at c cd1 cd2 hostv Ct1 h M H Do k ltac:(lia)) _).
  exact (BodyAgree.both_step cd1 cd2 hostv Free [] _ _
    (hist_run _ _ _ _ _ _ Hj k ltac:(lia)) (hi_step _ _ _ _ Hj k K)).
Qed.

(** The origin may still write the error page, but from the moment
    of refusal it will no longer advance the request stream. *)
Local Abbreviation hj_ := (WidePassed.hj cd1 cd2 hostv h).
Local Abbreviation origin k := (jo_or (hj_ k)).

Lemma origin_tail k t : k <= t -> t <= M ->
  NR.tail cd2 (sized_step cd2) (origin k) (origin t).
Proof.
  intros Le. induction Le as [|t Le IH]; intros B; [constructor|].
  specialize (IH ltac:(lia)).
  pose proof (hi_step _ _ _ _ (hj_hist c cd1 cd2 hostv h M H) t B) as Step.
  destruct Step; [exact IH|exact IH|exact IH|].
  eapply NR.TS; [exact IH|eassumption].
Qed.

Theorem after_refusal k : k <= M -> refused_b cd1 cd2 hostv h k (Up 0) = true ->
  D.s_got Ox = D.s_got (origin k) /\ D.s_lives Ox = D.s_lives (origin k) /\
  D.s_resp Ox = D.s_resp (origin k).
Proof.
  intros K R.
  assert (Run : NR.wide_run cd2 (sized_step cd2) (origin k)).
  { pose proof (origin_tail 0 k (Nat.le_0_l k) K) as T.
    destruct (hi_start _ _ _ _ (hj_hist c cd1 cd2 hostv h M H))
      as (p & o & _ & Init & _ & E).
    change (o = D.s0) in Init. rewrite E in T. cbn [jo_or] in T. subst o.
    clear K R. induction T; [constructor|eapply NR.WRS; eassumption]. }
  destruct (NR.refused_split cd2 _ Run) as [Base|(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & C & _)].
  - unfold refused_b in R. apply existsb_exists in R as (e & I & Eq).
    apply Nat.eqb_eq in Eq.
    pose proof (hu_for _ (held_origin cd2 _ Base) e I) as Lt.
    change (D.e_no e = taken_n (origin k)) in Eq. lia.
  - destruct (NR.closing_tail cd2 _ (NR.origin_base cd2) _ _ (origin_tail k M K (le_n M)) C)
      as [_ F].
    exact (conj (NR.fr_got _ _ F) (conj (NR.fr_lives _ _ F) (NR.fr_resp _ _ F))).
Qed.

(** A refusal beyond the accepted requests occupies exactly the last
    response position. This does not assert that the client received it. *)
Theorem refusal_last : refused_b cd1 cd2 hostv h M (Up 0) = true ->
  len (D.s_resp Ox) = S (taken_n Ox) /\
  exists e, nth_error (D.s_resp Ox) (taken_n Ox) = Some e /\ D.e_final e = true.
Proof.
  intros R. unfold refused_b in R. apply existsb_exists in R as (e & I & Eq).
  apply Nat.eqb_eq in Eq. change (D.e_no e = taken_n Ox) in Eq.
  change (In e (D.s_resp Ox)) in I. apply In_nth_error in I as (i & Ei).
  destruct (BodyAgree.body_gave cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex J i e Dom Ei)
    as (N & Fin & _).
  assert (i = taken_n Ox) as Id by congruence. rewrite Id in Ei.
  split; [|exists e; exact (conj Ei Fin)].
  assert (Lo : taken_n Ox < len (D.s_resp Ox)) by (apply nth_error_Some; congruence).
  assert (Hi : nth_error (D.s_resp Ox) (S (taken_n Ox)) = None).
  { destruct (nth_error (D.s_resp Ox) (S (taken_n Ox))) as [g|] eqn:E; [|reflexivity].
    destruct (BodyAgree.body_gave cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex J _ _ Dom E)
      as (Ng & _).
    destruct (near_turn c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do (Up 0)
      (or_intror eq_refl)) as [rf [_ _ For _]].
    specialize (For g (nth_error_In _ _ E)).
    change (D.e_no g < taken_n Ox \/ rf = true /\ D.e_no g = taken_n Ox /\ D.e_final g = true) in For.
    lia. }
  apply nth_error_None in Hi. lia.
Qed.
(** At the status digit (offset 9), the copy branch is forced if
    the output is not the CR of the proxy's own text. *)
Lemma status_dependency i d m p :
  In (d, Some (0, m)) (X.p_src Px) ->
  p = upto (D.s_resp Nx) d + 9 ->
  nth_error (NgxFacts.texts (D.s_resp Nx)) p <> Some x0d ->
  (exists e, nth_error (D.s_resp Nx) d = Some e /\ D.e_no e = i) ->
  ConnSide.Used_c A Down tt p i -> Contributes i m.
Proof.
  intros Src -> NotCR (e & Ed & Ei) U.
  destruct (RT.passed_page c cd1 cd2 hostv Ct1 h M H d 0 m Src)
    as (k & b & y & f & K & Ac & [(q & ->)|(-> & _)]).
  - destruct (ConnSide.used_in A Down L _ _ U) as (t & _ & _ & _ & Wr).
    assert (T : RT.real_took_b c cd1 cd2 hostv h M tt
        (upto (D.s_resp Nx) d + 9) 0 tt (b + q)).
    { split; [exists t; exact Wr|]. exists k, b, y, (TakenFrom.Copy q), q.
      split; [exact K|]. split; [exact Ac|]. split; [left; reflexivity|reflexivity]. }
    destruct (delivered_for _ _ _ _ U T) as (_ & n & B & _ & _ & j & other & S0 & Ej & Fi).
    pose proof (BodyAgree.body_passed_apart cd1 cd2 hostv Free []
      J d j m n e other Dom Src S0 Ed Ej) as Apart.
    assert (m = n) as -> by (apply (proj2 (proj1 Apart)); congruence).
    exists (upto (D.s_resp Nx) d + 9), (b + q). auto.
  - exfalso. apply NotCR. exact (RT.account_says c cd1 cd2 hostv Ct1 h M H _ _ _ _ _ _ K Ac).
Qed.
End FRONT.

(** SK-Q4-T1. With a well-formed upstream Host field, the forwarding
    domain follows from the proxy execution itself (DELTA-III-D). *)
Section CONFIGURED.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ho : HostOk hostv).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Variables (h : nat -> seen Ws Os) (M : nat).
Hypothesis H : front_hist c Ws Os h M.
Local Abbreviation J := (OneDomain.jb cd1 cd2 hostv h M).
Lemma forwarding_domain : BDom cd1 cd2 hostv (h M).
Proof.
  pose proof (BodyAgree.both_is_body cd1 cd2 hostv Free [] _
    (hist_run _ _ _ _ _ _ (hj_hist c cd1 cd2 hostv h M H) M (le_n M))) as Run.
  pose proof (proj1 (ChunkPass.body_roles cd1 cd2 hostv Free [] J Run)) as Pr.
  constructor. unfold Reach. apply Forall_forall. intros l I.
  exact (WidePass.run_passed cd1 hostv _ l Ct1 Ho
    (NgxProxyChunk.pbody_client_run _ _ _ Pr)
    (WidePass.client_octets cd1 cd2 hostv Free [] J Run) I).
Qed.

Theorem configured_delivery : Contracts cd2 -> hostv <> [] -> Expecting cd2 ->
  (forall p i u q, ConnSide.Used_c (Both_all c cd1 cd2 hostv h M) Down tt p i ->
    RT.real_took_b c cd1 cd2 hostv h M tt p u tt q ->
    u = 0 /\ exists m g, Inside cd1 cd2 hostv h M q m /\
      sent_for (jo_px J) 0 m = Some i /\
      nth_error (D.s_resp (jo_or J)) m = Some g /\ D.e_no g = m) /\
  (forall i j m n, Contributes c cd1 cd2 hostv h M i m ->
    Contributes c cd1 cd2 hostv h M j n -> (m = n <-> i = j)).
Proof.
  intros Ct2 Nh Ex. split.
  - intros p i u q U T.
    destruct (delivered_for c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H forwarding_domain
      p i u q U T) as (-> & m & B & Sent & (g & E & N) & _).
    split; [reflexivity|]. exists m, g. auto.
  - exact (delivery_isolation c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H forwarding_domain).
Qed.
End CONFIGURED.

Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Exw := RefusedWit.cdw_expecting.
Local Abbreviation Nhw := RefusedWit.host_there.
Section WIT.
Local Abbreviation cw := (WholeWit.cw RoleUA Must).
Local Abbreviation cu := (mkCcfg RoleProxy true Must).
Local Abbreviation sc := (mkScfg true true no_limits Must (fun _ => False)).
Local Abbreviation su := (mkScfg false true no_limits Must (fun _ => False)).
Local Abbreviation Ws := (wide_steps cdw hostb).
Local Abbreviation Os := (refusing_steps cdw).

(** The first digit of an origin error status is used by the client and
    really comes from upstream. This example uses persistent connections. *)
Theorem refusal_contributes : exists h M,
  front_hist cw Ws Os h M /\ BDom cdw cdw hostb (h M) /\
  refused_b cdw cdw hostb h M (Up 0) = true /\
  Contributes cw cdw cdw hostb h M 0 0.
Proof.
  destruct (origin_refuses RoleUA Must cw cu sc su ltac:(repeat split) ltac:(repeat split))
    as (h & M & qd & qu & H & Do & _ & _ & R & So & Er & Us & _).
  exists h, M. split; [exact H|]. split; [exact Do|]. split; [exact R|].
  assert (L9 : 9 < len RR.ptext) by (vm_compute; lia).
  specialize (Us 9 L9).
  pose proof (proj2 (proj1 (RT.made_from cw cdw cdw hostb h M H _ _ _ _) So)) as Is.
  apply (status_dependency cw cdw cdw hostb Ct Ct Nhw Exw h M H Do 0 0 0 9 Is eq_refl).
  - change (nth_error (NgxFacts.texts (D.s_resp (X.p_n (jo_px
      (WidePassed.hj cdw cdw hostb h M))))) 9 <> Some x0d).
    rewrite Er. vm_compute. discriminate.
  - exists (D.OutEv 0 true RR.ptext D.Whole). split; [|reflexivity].
    change (nth_error (D.s_resp (X.p_n (jo_px (WidePassed.hj cdw cdw hostb h M)))) 0 =
      Some (D.OutEv 0 true RR.ptext D.Whole)). now rewrite Er.
  - exact Us.
Qed.
End WIT.

(** Replay the HEAD then POST control on a single upstream connection
    inside the very same domain that allows either side to refuse. *)
Section REUSE.
Local Abbreviation cp := PairTwo.cdp.
Local Abbreviation co := PairTwo.cdr.
Local Abbreviation cw := (WholeWit.cw RoleUA Must).
Local Abbreviation Ps := (wide_steps cp hostb).
Local Abbreviation Os := (refusing_steps co).
Definition replay (w : whole cp co hostb) : seen Ps Os :=
  mkSeen (w_t w) (w_k w) (@Joint (proxy_by Ps) (origin_by Os)
    (jo_client (w_j w)) (jo_px (w_j w)) (jo_net (w_j w)) (jo_or (w_j w))).

Lemma replay_history h M : whist cw cp co hostb h M ->
  front_hist cw Ps Os (fun k => replay (h k)) M.
Proof.
  intros H. split.
  - destruct (hi_start _ _ _ _ H) as (Et & Ek & p & o & Ip & Io & Co & E).
    split; [exact Et|]. split; [exact Ek|].
    exists p, o. split; [exact Ip|]. split; [exact Io|]. split; [exact Co|].
    unfold replay. cbn [f_j]. now rewrite E.
  - intros k K.
    pose proof (ReuseAgree.px_of cp co hostb Free [] _
      (hist_run _ _ _ _ _ _ (wrun_joint cw cp co hostb h M H) k ltac:(lia))) as R.
    pose proof (hi_step _ _ _ _ H k K) as St.
    destruct St as [e k' A B C|j' S0].
    + apply FClient; assumption.
    + apply FServer. unfold replay. cbn [f_j].
      destruct S0; cbn [jo_client jo_px jo_net jo_or] in *.
      * contradiction.
      * apply JoProxy; [|assumption|assumption]. apply PW.WBase; [assumption|].
        intros (x & v & E & Ha & P). destruct (PW.run_versioned _ _ _ R _ v E Ha P).
      * apply JoNet; assumption.
      * apply JoOrigin; [apply NR.WBase; assumption|assumption].
Qed.

Theorem two_deliveries : exists h M,
  front_hist cw Ps Os h M /\ BDom cp co hostb (h M) /\
  len (asked (jo_px (f_j (h M)))) = 2 /\
  Contributes cw cp co hostb h M 0 0 /\ Contributes cw cp co hostb h M 1 1.
Proof.
  destruct (WholeWit.two_whole RoleUA Must) as (h & M & H & [_ Reach0] & Et & Ek & Bo).
  set (g := fun k => replay (h k)).
  pose proof (replay_history h M H) as Run.
  assert (Do : BDom cp co hostb (g M)) by (constructor; exact Reach0).
  exists g, M. split; [exact Run|]. split; [exact Do|]. split.
  - change (len (asked (jo_px (w_j (h M)))) = 2).
    unfold asked. rewrite (proj1 (PairTwo.bo_conn _ Bo)). reflexivity.
  - assert (U : forall f, client_facts cw WholeWit.t3 (WholeWit.kof WholeWit.t3) f ->
        Both_all cw cp co hostb g M M f).
    { intros f X0. left. split; [apply le_n|right].
      change (client_facts cw (w_t (h M)) (w_k (h M)) f).
      now rewrite Et, Ek. }
    pose proof (status_dependency cw cp co hostb PairTwo.cdp_contracts PairTwo.cdr_contracts
      Nhw PairTwo.cdr_expecting g M Run Do) as Status.
    split.
    + apply (Status 0 0 0 9).
      * change (In (0, Some (0, 0)) (X.p_src (jo_px (w_j (h M))))).
        rewrite (PairTwo.bo_src _ Bo). now left.
      * reflexivity.
      * change (nth_error (NgxFacts.texts (D.s_resp (X.p_n (jo_px (w_j (h M)))))) 9 <> Some x0d).
        rewrite (proj1 (PairTwo.bo_down _ Bo)). vm_compute. discriminate.
      * change (exists e, nth_error (D.s_resp (X.p_n (jo_px (w_j (h M))))) 0 = Some e /\ D.e_no e = 0).
        rewrite (proj1 (PairTwo.bo_down _ Bo)). eexists. split; reflexivity.
      * exists M, 0, 0, PairTwo.n1, Complete, true. split.
        -- apply U. left. split; [reflexivity|exists 0; vm_compute; reflexivity].
        -- split; [vm_compute; lia|]. apply U. left. exists 0, PairTwo.n1, true. vm_compute. reflexivity.
    + apply (Status 1 1 1 (PairTwo.n1 + 9)).
      * change (In (1, Some (0, 1)) (X.p_src (jo_px (w_j (h M))))).
        rewrite (PairTwo.bo_src _ Bo). right. now left.
      * change (PairTwo.n1 + 9 = upto (D.s_resp (X.p_n (jo_px (w_j (h M))))) 1 + 9).
        rewrite (proj1 (PairTwo.bo_down _ Bo)). vm_compute. reflexivity.
      * change (nth_error (NgxFacts.texts (D.s_resp (X.p_n (jo_px (w_j (h M)))))) (PairTwo.n1 + 9) <> Some x0d).
        rewrite (proj1 (PairTwo.bo_down _ Bo)). vm_compute. discriminate.
      * change (exists e, nth_error (D.s_resp (X.p_n (jo_px (w_j (h M))))) 1 = Some e /\ D.e_no e = 1).
        rewrite (proj1 (PairTwo.bo_down _ Bo)). eexists. split; reflexivity.
      * exists M, 1, PairTwo.n1, (PairTwo.n1 + PairTwo.n2), Complete, true. split.
        -- apply U. left. split; [reflexivity|exists 1; vm_compute; reflexivity].
        -- split; [vm_compute; lia|]. apply U. left.
          exists PairTwo.n1, (PairTwo.n1 + PairTwo.n2), true. vm_compute. reflexivity.
Qed.
End REUSE.
