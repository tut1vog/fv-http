(** * SD134-SD137 (file SDTransJoint): a front translator, an HTTP/1.1 intermediary, a back end, on one run

    SD134, the joint execution.  A front system [X] (a step [StpX], an
    HTTP/1.1 connection [s1 x] it writes to, the intermediary's
    reading side) and a second HTTP/1.1 connection (hop 2, a
    [CompTrace] state) the intermediary writes to.  [KStep]:
    - [KF]: a step of the front system in which the intermediary
      commits nothing on hop 1;
    - [KW]: a step of the front system in which the intermediary
      commits request [q] on hop 1 and, in the same step, writes
      [fwd q] on hop 2 (store-and-forward, every commit forwarded: strict
      one-to-one, no rejection path);
    - [KB]: a step of hop 2's reader (delivery, read, close).
    [kfront]: the front part of a joint run is a run of [StpX].
    [kinv]: hop 2 is a reachable [CompTrace] state whose writes are
    [map fwd] of the intermediary's commits.

    SD135, the trace.  [ktrace o h K]: each joint step contributes the
    front's commits with hop 1's write starts and ends, the
    intermediary's commits with hop 2's write starts and ends, and hop
    2's commits; commit events of hop 0 carry the owner [o c].
    [local_ktrace0], [local_ktrace1]: the two segments' local traces
    are [SDTransChain.ctrace] of the same run, counted by the front's
    commits and hop 1's commits, and by hop 1's and hop 2's commits.
    [chain_once]: in such a trace every commit appears once.
    [joint_trace]: [LifeSafe] of both local traces, the identities of
    every event, every commit has its event ([CommitCover]'s content),
    [CommitOnce].

    SD136-SD137, the intermediary's hops, from its execution:
    [h1_bridge]: hop 1 is [BridgeSafe] and its owner relation is the
    identity ([Own B1 p j <-> p = j /\ p < commits]), so the owner
    function [idown] is faithful ([h1_owner]); [joint_seg]: the segment
    hop 1 -> hop 2 has [TransSource] and [TransInj], hop 2 has [HopSI]
    and [Exclusive], [MidSafe] holds at hop 1 for the relation [MidR]
    (the request read is [R1]-related to the view of the write that
    owns it), and the segment has [SemFull] for [c = cv3 (fwd a)].

    SD140, [lift]: a front run whose intermediary commits at most one
    request a step, each forwarded in [P3], is the front part of a
    joint run that has written all of them on hop 2. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace InstH1 SDH1 SDMsg SDGeneric SDGenericH1 SDObsJoint
  SDTrans SDTransChain SDTransMulti SDTransStrong SDTransH23.
Import ListNotations.

(** ** SD135: every commit of a chain trace appears once *)
Section Once.
  Variables (X : Type) (init : X) (step : X -> X -> Prop) (ncm ngot : X -> nat).
  Hypothesis Init : ncm init = 0 /\ ngot init = 0.
  Hypothesis StepK : forall Y Z, step Y Z ->
    (ngot Z = ngot Y /\ ncm Y <= ncm Z) \/ (ncm Z = ncm Y /\ ngot Y <= ngot Z).

  Lemma at3 tr T C p e : At (tr ++ T ++ C) p e ->
    (p < length tr /\ At tr p e) \/
    (length tr <= p < length tr + length T /\ nth_error T (p - length tr) = Some e) \/
    (length tr + length T <= p /\ nth_error C (p - length tr - length T) = Some e).
  Proof.
    unfold At. intros E. destruct (Nat.lt_ge_cases p (length tr)) as [L|L].
    - left. rewrite nth_error_app1 in E by exact L. auto.
    - right. rewrite nth_error_app2 in E by exact L. destruct (Nat.lt_ge_cases (p - length tr) (length T)) as [L'|L'].
      + left. rewrite nth_error_app1 in E by exact L'. split; [lia|exact E].
      + right. rewrite nth_error_app2 in E by exact L'. split; [lia|]. replace (p - length tr - length T) with (p - length tr - length T) by lia. exact E.
  Qed.

  Theorem chain_once Y h : ReachH X init step Y h -> (forall Z, In Z (h ++ [Y]) -> ngot Z <= ncm Z) ->
    (forall p p' j, At (ctrace X ncm ngot h Y) p (ACommit j) -> At (ctrace X ncm ngot h Y) p' (ACommit j) -> p = p') /\
    (forall p p' j, At (ctrace X ncm ngot h Y) p (BCommit j) -> At (ctrace X ncm ngot h Y) p' (BCommit j) -> p = p').
  Proof.
    induction 1 as [|Y Y' h H IH St]; intros Bd.
    - unfold ctrace. cbn. split; intros p; destruct p; discriminate.
    - assert (Bd' : forall Z, In Z (h ++ [Y]) -> ngot Z <= ncm Z) by (intros Z Hz; apply Bd; rewrite <- app_assoc;
        apply in_app_or in Hz as [Hz|Hz]; apply in_or_app; [left; exact Hz|right; destruct Hz as [<-|[]]; left; reflexivity]).
      destruct (IH Bd') as [IA IB].
      destruct (chain_inv X init step ncm ngot Init StepK Y h H Bd') as (I1 & _).
      rewrite ctrace_snoc. unfold stepev. set (tr := ctrace X ncm ngot h Y) in *.
      set (T := flat_map triple (seq (ncm Y) (ncm Y' - ncm Y))). set (C := map BCommit (seq (ngot Y) (ngot Y' - ngot Y))).
      assert (TA : forall p j, nth_error T p = Some (ACommit j) -> exists k, p = 3 * k /\ j = ncm Y + k).
      { intros p j E. destruct (flat3_nth _ _ _ _ E) as (k & r & _ & Lr & -> & Et).
        destruct r as [|[|[|r]]]; cbn in Et; try lia; try discriminate Et. injection Et as <-. exists k. split; lia. }
      assert (TB : forall p j, nth_error T p = Some (BCommit j) -> False).
      { intros p j E. destruct (flat3_nth _ _ _ _ E) as (k & r & _ & Lr & -> & Et).
        destruct r as [|[|[|r]]]; cbn in Et; try lia; discriminate Et. }
      assert (CA : forall p j, nth_error C p = Some (ACommit j) -> False).
      { intros p j E. unfold C in E. rewrite nth_error_map in E. destruct (nth_error (seq _ _) p); discriminate E. }
      assert (CB : forall p j, nth_error C p = Some (BCommit j) -> j = ngot Y + p).
      { intros p j E. unfold C in E. rewrite nth_error_map, nth_error_seq in E.
        destruct (Nat.ltb_spec p (ngot Y' - ngot Y)); [|discriminate E]. injection E as <-. reflexivity. }
      split.
      + intros p p' j A A'.
        destruct (at3 tr T C p _ A) as [(Lp & Ap)|[(Lp & Ep)|(Lp & Ep)]];
          destruct (at3 tr T C p' _ A') as [(Lp' & Ap')|[(Lp' & Ep')|(Lp' & Ep')]];
          try (exfalso; eapply CA; eassumption).
        * exact (IA p p' j Ap Ap').
        * exfalso. pose proof (I1 p _ Ap) as L. destruct (TA _ _ Ep') as (k & _ & ->). cbn in L. lia.
        * exfalso. pose proof (I1 p' _ Ap') as L. destruct (TA _ _ Ep) as (k & _ & ->). cbn in L. lia.
        * destruct (TA _ _ Ep) as (k & Ek & Ej). destruct (TA _ _ Ep') as (k' & Ek' & Ej'). lia.
      + intros p p' j A A'.
        destruct (at3 tr T C p _ A) as [(Lp & Ap)|[(Lp & Ep)|(Lp & Ep)]];
          destruct (at3 tr T C p' _ A') as [(Lp' & Ap')|[(Lp' & Ep')|(Lp' & Ep')]];
          try (exfalso; eapply TB; eassumption).
        * exact (IB p p' j Ap Ap').
        * exfalso. pose proof (proj1 (I1 p _ Ap)) as L. pose proof (CB _ _ Ep'). lia.
        * exfalso. pose proof (proj1 (I1 p' _ Ap')) as L. pose proof (CB _ _ Ep). lia.
        * pose proof (CB _ _ Ep). pose proof (CB _ _ Ep'). lia.
  Qed.
End Once.

(** ** Projections of a three-block step *)
Lemma local_app k a b : local k (a ++ b) = local k a ++ local k b.
Proof. unfold local. apply flat_map_app. Qed.

Lemma local_flat_map {T} k (f : T -> list gev) l : local k (flat_map f l) = flat_map (fun x => local k (f x)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [flat_map]. rewrite local_app, IH. reflexivity. Qed.

Lemma local_map {T} k (f : T -> gev) l : local k (map f l) = flat_map (fun x => olist (proj k (f x))) l.
Proof. induction l as [|a l IH]; [reflexivity|]. change (local k (map f (a :: l))) with (olist (proj k (f a)) ++ local k (map f l)). rewrite IH. reflexivity. Qed.

Lemma flat_map_single {T V} (f : T -> V) l : flat_map (fun x => [f x]) l = map f l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma flat_map_nil {T V} l : flat_map (fun _ : T => @nil V) l = [].
Proof. induction l; [reflexivity|]. exact IHl. Qed.

Section KTrace.
  Variable K : Type.
  Variables (n0 n1 n2 : K -> nat).

  Definition kev (o : nat -> nat) (Y Z : K) : list gev :=
    flat_map (fun c => [GCommit 0 c (o c); GStart 1 c c; GFin 1 c]) (seq (n0 Y) (n0 Z - n0 Y)) ++
    flat_map (fun g => [GCommit 1 g g; GStart 2 g g; GFin 2 g]) (seq (n1 Y) (n1 Z - n1 Y)) ++
    map (fun g => GCommit 2 g g) (seq (n2 Y) (n2 Z - n2 Y)).

  Fixpoint kctl (o : nat -> nat) (l : list K) : list gev :=
    match l with
    | Y :: r => match r with Z :: _ => kev o Y Z ++ kctl o r | [] => [] end
    | [] => []
    end.

  Lemma local_kev0 o Y Z : local 0 (kev o Y Z) = stepev K n0 n1 Y Z.
  Proof.
    unfold kev, stepev. rewrite !local_app, !local_flat_map, local_map. cbn.
    rewrite flat_map_nil, app_nil_r, flat_map_single. reflexivity.
  Qed.

  Lemma local_kev1 o Y Z : local 1 (kev o Y Z) = stepev K n1 n2 Y Z.
  Proof.
    unfold kev, stepev. rewrite !local_app, !local_flat_map, local_map. cbn.
    rewrite flat_map_nil, flat_map_single. reflexivity.
  Qed.

  Lemma local_kctl0 o l : local 0 (kctl o l) = ctl K n0 n1 l.
  Proof.
    induction l as [|Y r IH]; [reflexivity|]. destruct r as [|Z r]; [reflexivity|].
    change (kctl o (Y :: Z :: r)) with (kev o Y Z ++ kctl o (Z :: r)). rewrite local_app, local_kev0, IH. reflexivity.
  Qed.

  Lemma local_kctl1 o l : local 1 (kctl o l) = ctl K n1 n2 l.
  Proof.
    induction l as [|Y r IH]; [reflexivity|]. destruct r as [|Z r]; [reflexivity|].
    change (kctl o (Y :: Z :: r)) with (kev o Y Z ++ kctl o (Z :: r)). rewrite local_app, local_kev1, IH. reflexivity.
  Qed.

  (** The shapes of the events. *)
  Definition KShape (o : nat -> nat) (g : gev) : Prop :=
    match g with
    | GCommit 0 c j => j = o c
    | GCommit 1 g j => j = g
    | GCommit 2 g j => j = g
    | GStart 1 j i => i = j
    | GStart 2 j i => i = j
    | GFin 1 _ | GFin 2 _ => True
    | _ => False
    end.

  Lemma kctl_shape o l g : In g (kctl o l) -> KShape o g.
  Proof.
    induction l as [|Y r IH]; [intros []|]. destruct r as [|Z r]; [intros []|]. change (kctl o (Y :: Z :: r)) with (kev o Y Z ++ kctl o (Z :: r)). intros Hg.
    apply in_app_or in Hg as [Hg|Hg]; [|exact (IH Hg)]. unfold kev in Hg.
    repeat (apply in_app_or in Hg as [Hg|Hg]).
    - apply in_flat_map in Hg as (c & _ & Hg). destruct Hg as [<-|[<-|[<-|[]]]]; reflexivity.
    - apply in_flat_map in Hg as (c & _ & Hg). destruct Hg as [<-|[<-|[<-|[]]]]; reflexivity.
    - apply in_map_iff in Hg as (c & <- & _). reflexivity.
  Qed.
End KTrace.

(** ** SD136: an HTTP/1.1 hop of an execution is a bridge, and its owner is the identity *)
Section H1B.
  Variables (wb : qwrite -> bytes) (view : qwrite -> request) (R : request -> request -> Prop) (P : qwrite -> Prop).
  Variable mr : mreader request byte.
  Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb P mr me.
  Hypothesis Hne : forall w, P w -> wb w <> [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation cm ws j := (cum byte qwrite wb ws j).

  Lemma h1w_form s w : In w (h1_w (ends byte qwrite wb (fwds s))) ->
    exists j, j < length (fwds s) /\ w_id _ w = j /\ w_anchor _ w = cm (fwds s) j.
  Proof.
    intros Iw. destruct (in_h1_w _ _ Iw) as (j & Lj & ->). rewrite length_ends' in Lj.
    exists j. split; [exact Lj|]. split; [reflexivity|]. cbn. apply prev_ends_cum. lia.
  Qed.

  Lemma h1w_eq s w w' : In w (h1_w (ends byte qwrite wb (fwds s))) -> In w' (h1_w (ends byte qwrite wb (fwds s))) ->
    w_id _ w = w_id _ w' -> w = w'.
  Proof. intros Iw Iw' E. destruct (in_h1_w _ _ Iw) as (j & _ & ->). destruct (in_h1_w _ _ Iw') as (j' & _ & ->). cbn in E. subst. reflexivity. Qed.

  Theorem h1_bridge s t : Exec byte qwrite request wb P mr (s :: t) ->
    BridgeSafe (h1hop byte qwrite request wb me (s :: t) s) /\
    (forall p j, Own (h1hop byte qwrite request wb me (s :: t) s) p j <-> p = j /\ p < length (got s)) /\
    length (hr (h1hop byte qwrite request wb me (s :: t) s)) = length (got s) /\
    length (hw (h1hop byte qwrite request wb me (s :: t) s)) = length (fwds s).
  Proof.
    intros Xe. destruct (exec_facts _ _ _ _ wb view R P mr Hf Hs me Hmf s t Xe) as (Lm & Lg & F).
    pose proof (trace_safe _ _ _ _ wb view R P mr Hf Hs s (exec_reach _ _ _ _ _ _ s t Xe)) as (Fp & _).
    pose proof (exec_hop_si _ _ _ _ wb view R P mr Hf Hs me Hmf s t Xe) as SI.
    pose proof (exec_hop_excl _ _ _ _ wb view R P mr Hf Hs me Hmf s t Hne Xe) as XB.
    set (B := h1hop byte qwrite request wb me (s :: t) s) in *.
    assert (Inj : forall a b, a <= length (fwds s) -> b <= length (fwds s) -> cm (fwds s) a = cm (fwds s) b -> a = b).
    { intros a b La Lb E. destruct (Nat.lt_trichotomy a b) as [L|[->|L]]; [|reflexivity|].
      - pose proof (cum_strict _ _ wb P (fwds s) Hne Fp a b L Lb). lia.
      - pose proof (cum_strict _ _ wb P (fwds s) Hne Fp b a L La). lia. }
    assert (LR : length (hr B) = length (got s)) by (unfold B, h1hop; cbn [hr]; rewrite length_h1_r; exact Lm).
    assert (LW : length (hw B) = length (fwds s)) by (unfold B, h1hop; cbn [hw]; rewrite length_h1_w; apply length_ends').
    assert (Fw : forall p j, Own B p j -> p = j /\ p < length (got s)).
    { intros p j (m & w & E & Iw & <- & [A _]). unfold B, h1hop in E, Iw. cbn [hr hw] in E, Iw.
      destruct (h1w_form s w Iw) as (j & Lj & Ej & Aw). rewrite Ej.
      assert (Lp : p < length (got s)) by (rewrite <- LR; apply nth_error_Some; unfold B, h1hop; cbn [hr]; congruence).
      unfold h1_r in E. rewrite nth_error_map, nth_error_seq in E. rewrite Lm in E.
      destruct (Nat.ltb_spec p (length (got s))); [|lia]. cbn [option_map Nat.add] in E. injection E as <-. cbn [r_anchor] in A.
      assert (A2 : cm (fwds s) p = cm (fwds s) j) by (rewrite <- Aw, <- (proj1 (F p Lp)); exact A).
      split; [apply Inj; lia|exact Lp]. }
    split; [split; [exact SI|split; [exact XB|]]|].
    - intros w w' Iw Iw' E. unfold B, h1hop in Iw, Iw'. cbn [hw] in Iw, Iw'.
      destruct (h1w_form s w Iw) as (j & Lj & Ej & Aw). destruct (h1w_form s w' Iw') as (j' & Lj' & Ej' & Aw').
      apply (h1w_eq s); [exact Iw|exact Iw'|]. rewrite Ej, Ej'. apply Inj; lia.
    - split; [|split; [exact LR|exact LW]]. intros p j. split; [exact (Fw p j)|]. intros (<- & Lp).
      destruct (nth_error (hr B) p) as [m|] eqn:E; [|apply nth_error_None in E; lia].
      destruct (SI m (nth_error_In _ _ E)) as (w & Iw & Ow).
      assert (O : Own B p (w_id _ w)) by (exists m, w; auto). pose proof (Fw _ _ O) as (Ep & _). rewrite <- Ep in O. exact O.
  Qed.

  Definition idown (n p : nat) : option nat := if Nat.ltb p n then Some p else None.

  Corollary h1_owner s t : Exec byte qwrite request wb P mr (s :: t) ->
    forall p j, idown (length (got s)) p = Some j <-> Own (h1hop byte qwrite request wb me (s :: t) s) p j.
  Proof.
    intros Xe p j. rewrite (proj1 (proj2 (h1_bridge s t Xe)) p j). unfold idown.
    destruct (Nat.ltb_spec p (length (got s))) as [L|L]; split; intros Hq; try discriminate; try lia.
    - injection Hq as <-. auto.
    - destruct Hq as [<- _]. reflexivity.
  Qed.
End H1B.

(** ** Projection inversions *)
Lemma proj_bcommit k g j : proj k g = Some (BCommit j) -> exists p, g = GCommit (S k) p j.
Proof.
  destruct g as [k' p' j'|k' p'|k' j' i'|k' j'|k' j']; cbn;
    repeat match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end; intros E; try discriminate E.
  injection E as ->. subst. eauto.
Qed.

Lemma proj_s k j i : proj k (GStart (S k) j i) = Some (BStart j i).
Proof. unfold proj. rewrite Nat.eqb_refl. reflexivity. Qed.

(** ** SD134: the joint system *)
Definition bev (e : ev qwrite) : Prop := match e with EWrite _ _ | EAbort _ _ _ => False | _ => True end.

Section Joint.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variables (wb1 : qwrite -> bytes) (view1 : qwrite -> request) (R1 : request -> request -> Prop) (P1 : qwrite -> Prop).
  Variable mr1 : mreader request byte.
  Hypotheses (Hf1 : faithful_tr wb1 view1 R1 P1 mr1) (Hs1 : accept_stable mr1).
  Variable me1 : list byte -> nat.
  Hypothesis Hmf1 : MsgFaithful byte qwrite request wb1 P1 mr1 me1.
  Hypothesis Hne1 : forall w, P1 w -> wb1 w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).

  Inductive KStep : X * St -> X * St -> Prop :=
  | KF x x' s : StpX x x' -> got (s1 x') = got (s1 x) -> KStep (x, s) (x', s)
  | KW x x' s s' q : StpX x x' -> got (s1 x') = got (s1 x) ++ [q] -> Step3 s (EWrite qwrite (fwd q)) s' ->
      KStep (x, s) (x', s')
  | KB x s s' e : bev e -> Step3 s e s' -> KStep (x, s) (x, s').

  Definition k0 : X * St := (x0, init byte qwrite request).

  Theorem kfront K h : ReachH _ k0 KStep K h -> exists hx, ReachH X x0 StpX (fst K) hx.
  Proof.
    induction 1 as [|Y Y' h H (hx & Hx) St]; [exists []; constructor|].
    destruct St as [x x' s Sx _|x x' s s' q Sx _ _|x s s' e _ _]; cbn in *.
    - exists (hx ++ [x]). econstructor; eassumption.
    - exists (hx ++ [x]). econstructor; eassumption.
    - exists hx. exact Hx.
  Qed.

  Hypothesis X0 : got (s1 x0) = [].

  Theorem kinv K h : ReachH _ k0 KStep K h ->
    Reach byte qwrite request wb3 P3 mr3 (snd K) /\ fwds (snd K) = map fwd (got (s1 (fst K))) /\
    s_tail _ _ _ (snd K) = [] /\ s_fclosed _ _ _ (snd K) = false.
  Proof.
    induction 1 as [|Y Y' h H (R & F & Tl & Fc) St].
    - cbn. rewrite X0. split; [constructor|]. auto.
    - destruct St as [x x' s Sx G|x x' s s' q Sx G W|x s s' e B W]; cbn in *.
      + rewrite G. auto.
      + split; [econstructor; eassumption|]. inversion W; subst; cbn. rewrite G, map_app, F. auto.
      + split; [econstructor; eassumption|].
        inversion W; subst; cbn in *; try contradiction; auto.
  Qed.

  (** SD140: a front run whose reads grow by at most one request a step,
      every request of which the intermediary forwards in [P3], lifts to a
      joint run in which hop 2 has received every forwarded request. *)
  Theorem lift x h : ReachH X x0 StpX x h ->
    (forall y y', StpX y y' -> got (s1 y') = got (s1 y) \/ exists q, got (s1 y') = got (s1 y) ++ [q]) ->
    Forall (fun q => P3 (fwd q)) (got (s1 x)) ->
    exists hk, ReachH _ k0 KStep (x, CompTrace.St byte qwrite request (map fwd (got (s1 x))) [] false 0 [] 0 false) hk.
  Proof.
    intros H G. induction H as [|y y' h H IH Sy]; intros F.
    - exists []. unfold k0, init. rewrite X0. constructor.
    - destruct (G y y' Sy) as [E|(q & E)]; rewrite E in F |- *.
      + destruct (IH F) as (hk & Hk). eexists. eapply RHS; [exact Hk|]. apply KF; [exact Sy|exact E].
      + apply Forall_app in F as (F & Fq). inversion Fq; subst. destruct (IH F) as (hk & Hk).
        eexists. eapply RHS; [exact Hk|]. eapply KW; [exact Sy|exact E|].
        rewrite map_app. apply (SWrite byte qwrite request wb3 P3 mr3 (CompTrace.St byte qwrite request _ [] false 0 [] 0 false)); [assumption|reflexivity].
  Qed.

  (** ** SD135: the trace of a joint run *)
  Variable ncm : X -> nat.
  Definition n0 (K : X * St) : nat := ncm (fst K).
  Definition n1 (K : X * St) : nat := length (got (s1 (fst K))).
  Definition n2 (K : X * St) : nat := length (got (snd K)).

  Definition ktrace (o : nat -> nat) (h : list (X * St)) (K : X * St) : list gev := kctl _ n0 n1 n2 o (h ++ [K]).

  Lemma local_ktrace0 o h K : local 0 (ktrace o h K) = ctrace _ n0 n1 h K.
  Proof. apply local_kctl0. Qed.
  Lemma local_ktrace1 o h K : local 1 (ktrace o h K) = ctrace _ n1 n2 h K.
  Proof. apply local_kctl1. Qed.

  Hypothesis FInit : ncm x0 = 0.
  Hypothesis FStepK : forall x x', StpX x x' ->
    (length (got (s1 x')) = length (got (s1 x)) /\ ncm x <= ncm x') \/ (ncm x' = ncm x /\ length (got (s1 x)) <= length (got (s1 x'))).

  Lemma stepk0 Y Z : KStep Y Z -> (n1 Z = n1 Y /\ n0 Y <= n0 Z) \/ (n0 Z = n0 Y /\ n1 Y <= n1 Z).
  Proof.
    unfold n0, n1. intros St. destruct St as [x x' s Sx G|x x' s s' q Sx G W|x s s' e B W]; cbn.
    - destruct (FStepK x x' Sx) as [[E L]|[E L]]; [left|right]; lia.
    - destruct (FStepK x x' Sx) as [[E L]|[E L]]; [|right; lia]. rewrite G, length_app in E. cbn in E. lia.
    - left. lia.
  Qed.

  Lemma stepk1 Y Z : KStep Y Z -> (n2 Z = n2 Y /\ n1 Y <= n1 Z) \/ (n1 Z = n1 Y /\ n2 Y <= n2 Z).
  Proof.
    unfold n1, n2. intros St. destruct St as [x x' s Sx G|x x' s s' q Sx G W|x s s' e B W]; cbn.
    - left. rewrite G. lia.
    - left. inversion W; subst; cbn. rewrite G, length_app. lia.
    - right. split; [reflexivity|exact (step_got_mono _ _ _ _ _ _ W)].
  Qed.

  Lemma init01 : n0 k0 = 0 /\ n1 k0 = 0.
  Proof. unfold n0, n1, k0. cbn. rewrite FInit, X0. auto. Qed.
  Lemma init12 : n1 k0 = 0 /\ n2 k0 = 0.
  Proof. unfold n1, n2, k0. cbn. rewrite X0. auto. Qed.

  Lemma proj_inj k tr t t' e : nth_error tr t = Some e -> nth_error tr t' = Some e ->
    (exists d, proj k e = Some d) -> cnt k tr t = cnt k tr t' -> t = t'.
  Proof.
    intros E E' (d & D) C. destruct (Nat.lt_trichotomy t t') as [L|[->|L]]; [|reflexivity|].
    - exfalso. pose proof (local_at_of k tr t e d E D) as A. pose proof (cnt_mono k tr (S t) t' L).
      assert (cnt k tr (S t) = S (cnt k tr t)); [|lia].
      unfold cnt. rewrite (firstn_S_nth_error _ tr t e E) by exact E. rewrite local_app, length_app. cbn [local flat_map].
      rewrite D. cbn. lia.
    - exfalso. pose proof (cnt_mono k tr (S t') t L).
      assert (cnt k tr (S t') = S (cnt k tr t')); [|lia].
      unfold cnt. rewrite (firstn_S_nth_error _ tr t' e E'). rewrite local_app, length_app. cbn [local flat_map].
      rewrite D. cbn. lia.
  Qed.

  (** ** SD136-SD137: the intermediary's segment *)
  Definition hop1 (x : X) (t1 : list St) : hop nat := h1hop byte qwrite request wb1 me1 (s1 x :: t1) (s1 x).
  Definition hop2 (s : St) (t3 : list St) : hop nat := h1hop byte qwrite request wb3 me3 (s :: t3) s.

  Variables (cv1 cv3 : qwrite -> request).
  Definition cr1 (x : X) (p : nat) : option request := nth_error (got (s1 x)) p.
  Definition cw1 (x : X) (j : nat) : option request := option_map cv1 (nth_error (fwds (s1 x)) j).
  Definition cw2 (s : St) (j : nat) : option request := option_map cv3 (nth_error (fwds s) j).
  Definition MidR (b b' : request) : Prop := exists w, P1 w /\ b = cv1 w /\ R1 b' (view1 w).
  Definition RelF (a c : request) : Prop := c = cv3 (fwd a).

  Theorem joint_seg K h t1 t3 : ReachH _ k0 KStep K h ->
    Exec byte qwrite request wb1 P1 mr1 (s1 (fst K) :: t1) -> Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) ->
    let B1 := hop1 (fst K) t1 in let B2 := hop2 (snd K) t3 in let src := srcw (fwds (snd K)) in
    TransSource B1 B2 src /\ TransInj B2 src /\ HopSI B2 /\ Exclusive (hr B2) /\
    (forall p j b, Own B1 p j -> cw1 (fst K) j = Some b -> exists b', cr1 (fst K) p = Some b' /\ MidR b b') /\
    SemFull _ _ _ B2 src (cr1 (fst K)) (cw2 (snd K)) RelF.
  Proof.
    intros H X1 X3 B1 B2 src. destruct (kinv K h H) as (_ & Ef & _).
    destruct (h1_bridge wb1 view1 R1 P1 mr1 Hf1 Hs1 me1 Hmf1 Hne1 _ _ X1) as (_ & Own1 & LR1 & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & _) & _ & _ & LW2).
    pose proof (trace_safe _ _ _ _ wb1 view1 R1 P1 mr1 Hf1 Hs1 _ (exec_reach _ _ _ _ _ _ _ _ X1)) as (Fp & (k & Lk & F2) & _).
    assert (Lf : length (fwds (snd K)) = length (got (s1 (fst K)))) by (rewrite Ef, length_map; reflexivity).
    assert (Src : forall w, In w (hw B2) -> w_id _ w < length (got (s1 (fst K))) /\ src (w_id _ w) = Some (w_id _ w)).
    { intros w Iw. unfold B2, hop2, h1hop in Iw. cbn [hw] in Iw.
      destruct (h1w_form wb3 (snd K) w Iw) as (j & Lj & Ej & _). rewrite Ej. split; [lia|].
      unfold src, srcw. destruct (Nat.ltb_spec j (length (fwds (snd K)))); [reflexivity|lia]. }
    split; [|split; [|split; [exact SI2|split; [exact XB2|split]]]].
    - intros w Iw. destruct (Src w Iw) as (L & E). exists (w_id _ w). split; [exact E|]. unfold B1, hop1. rewrite LR1. exact L.
    - intros w w' i Iw Iw' E E'. destruct (Src w Iw) as (_ & S). destruct (Src w' Iw') as (_ & S').
      rewrite S in E. rewrite S' in E'. unfold B2, hop2, h1hop in Iw, Iw'. cbn [hw] in Iw, Iw'.
      apply (h1w_eq wb3 (snd K)); [exact Iw|exact Iw'|congruence].
    - intros p j b O E. apply Own1 in O as (<- & Lp). unfold cw1 in E.
      destruct (nth_error (fwds (s1 (fst K))) p) as [w|] eqn:Ew; [|discriminate E]. injection E as <-.
      destruct (nth_error (got (s1 (fst K))) p) as [b'|] eqn:Eb; [|apply nth_error_None in Eb; lia].
      exists b'. split; [exact Eb|]. exists w. split; [rewrite Forall_forall in Fp; exact (Fp w (nth_error_In _ _ Ew))|].
      split; [reflexivity|].
      assert (Lp' : p < k) by (pose proof (Forall2_length F2) as L2; rewrite length_firstn, length_map in L2; lia).
      assert (Ev : nth_error (firstn k (map view1 (fwds (s1 (fst K))))) p = Some (view1 w))
        by (rewrite nth_error_firstn; destruct (Nat.ltb_spec p k); [rewrite nth_error_map, Ew; reflexivity|lia]).
      exact (Forall2_nth_error_local _ _ _ F2 p b' (view1 w) Eb Ev).
    - split; [|split].
      + intros w i Iw E. destruct (Src w Iw) as (L & S). rewrite S in E. injection E as <-.
        unfold cr1. destruct (nth_error (got (s1 (fst K))) (w_id _ w)) eqn:Eg; [eauto|apply nth_error_None in Eg; lia].
      + intros w Iw. destruct (Src w Iw) as (L & _). unfold cw2.
        destruct (nth_error (fwds (snd K)) (w_id _ w)) eqn:Eg; [cbn; eauto|apply nth_error_None in Eg; lia].
      + intros w i c Iw E Ec. destruct (Src w Iw) as (L & S). rewrite S in E. injection E as <-.
        unfold cw2 in Ec. rewrite Ef, nth_error_map in Ec. unfold cr1.
        destruct (nth_error (got (s1 (fst K))) (w_id _ w)) as [a|]; [|discriminate Ec]. cbn in Ec. injection Ec as <-.
        exists a. split; reflexivity.
  Qed.

  (** ** SD135: the trace of a joint run, its two segments, its commits *)
  Theorem joint_trace (o : nat -> nat) K h : ReachH _ k0 KStep K h ->
    (forall Z, In Z (h ++ [K]) -> n1 Z <= n0 Z) ->
    let tr := ktrace o h K in
    LifeSafe (local 0 tr) /\ LifeSafe (local 1 tr) /\
    (forall t c j, nth_error tr t = Some (GCommit 0 c j) -> c < n0 K /\ j = o c) /\
    (forall t g j, nth_error tr t = Some (GCommit 1 g j) -> g < n1 K /\ j = g) /\
    (forall t g j, nth_error tr t = Some (GCommit 2 g j) -> g < n2 K /\ j = g) /\
    (forall t k p j, nth_error tr t = Some (GCommit k p j) -> k <= 2) /\
    (forall t k j i, nth_error tr t = Some (GStart (S k) j i) -> i = j /\ ((k = 0 /\ j < n0 K) \/ (k = 1 /\ j < n1 K))) /\
    (forall c, c < n0 K -> exists t, nth_error tr t = Some (GCommit 0 c (o c))) /\
    (forall g, g < n1 K -> exists t, nth_error tr t = Some (GCommit 1 g g)) /\
    (forall g, g < n2 K -> exists t, nth_error tr t = Some (GCommit 2 g g)) /\
    CommitOnce tr.
  Proof.
    intros H Bd01 tr.
    assert (Bd12 : forall Z, In Z (h ++ [K]) -> n2 Z <= n1 Z).
    { intros Z Hz. destruct (hist_prefix k0 KStep (fun _ => @nil nat) ltac:(intros; exists []; reflexivity) K h H Z Hz) as (RZ & _).
      apply reachh_iff in RZ as (hz & HZ). destruct (kinv Z hz HZ) as (Rz & Ef & _).
      pose proof (trace_safe _ _ _ _ wb3 view3 R3 P3 mr3 Hf3 Hs3 _ Rz) as (_ & P & _).
      pose proof (prefix_by_length _ _ _ P) as L. rewrite length_map, Ef, length_map in L. unfold n1, n2. exact L. }
    destruct (SDTransChain.chain_life _ k0 KStep n0 n1 init01 stepk0 K h H Bd01) as (LS0 & _ & _ & _ & _ & BA0 & BS0 & BC0 & _ & EC0).
    destruct (chain_inv _ k0 KStep n0 n1 init01 stepk0 K h H Bd01) as (_ & IA0 & _).
    destruct (SDTransChain.chain_life _ k0 KStep n1 n2 init12 stepk1 K h H Bd12) as (LS1 & _ & _ & _ & _ & _ & BS1 & BC1 & _ & EC1).
    destruct (chain_once _ k0 KStep n0 n1 init01 stepk0 K h H Bd01) as [OA0 OB0].
    destruct (chain_once _ k0 KStep n1 n2 init12 stepk1 K h H Bd12) as [_ OB1].
    pose proof (local_ktrace0 o h K) as Q0. pose proof (local_ktrace1 o h K) as Q1. fold tr in Q0, Q1.
    rewrite <- Q0 in BA0, BS0, BC0, EC0, IA0, OA0, OB0. rewrite <- Q1 in BS1, BC1, EC1, OB1.
    assert (Sh : forall t g, nth_error tr t = Some g -> KShape o g) by (intros t g E; exact (kctl_shape _ n0 n1 n2 o _ g (nth_error_In _ _ E))).
    assert (C0 : forall t c j, nth_error tr t = Some (GCommit 0 c j) -> c < n0 K /\ j = o c).
    { intros t c j E. split; [exact (BA0 _ _ (local_at_of 0 tr t _ _ E (proj_a 0 c j)))|exact (Sh t _ E)]. }
    assert (C1 : forall t g j, nth_error tr t = Some (GCommit 1 g j) -> g < n1 K /\ j = g).
    { intros t g j E. pose proof (Sh t _ E) as Ej. cbn in Ej. subst j. split; [|reflexivity].
      exact (BC0 _ _ (local_at_of 0 tr t _ _ E (proj_b 0 g g))). }
    assert (C2 : forall t g j, nth_error tr t = Some (GCommit 2 g j) -> g < n2 K /\ j = g).
    { intros t g j E. pose proof (Sh t _ E) as Ej. cbn in Ej. subst j. split; [|reflexivity].
      exact (BC1 _ _ (local_at_of 1 tr t _ _ E (proj_b 1 g g))). }
    assert (Ck : forall t k p j, nth_error tr t = Some (GCommit k p j) -> k <= 2).
    { intros t k p j E. pose proof (Sh t _ E) as Sk. destruct k as [|[|[|k]]]; [lia|lia|lia|contradiction]. }
    split; [rewrite Q0; exact LS0|]. split; [rewrite Q1; exact LS1|].
    split; [exact C0|]. split; [exact C1|]. split; [exact C2|]. split; [exact Ck|].
    split.
    { intros t k j i E. pose proof (Sh t _ E) as Sk. destruct k as [|[|k]]; [| |contradiction]; cbn in Sk; subst i.
      - destruct (BS0 _ _ _ (local_at_of 0 tr t _ _ E (proj_s 0 j j))) as (_ & L). auto.
      - destruct (BS1 _ _ _ (local_at_of 1 tr t _ _ E (proj_s 1 j j))) as (_ & L). auto. }
    split.
    { intros c Lc. destruct (IA0 c Lc) as (q & A). destruct (local_at_to 0 tr q _ A) as (t & g & E & Pg & _).
      apply proj_acommit in Pg as (j & ->). exists t. rewrite <- (proj2 (C0 t c j E)). exact E. }
    split.
    { intros g Lg. destruct (EC0 g Lg) as (q & A). destruct (local_at_to 0 tr q _ A) as (t & e & E & Pe & _).
      apply proj_bcommit in Pe as (p & ->). destruct (C1 t p g E) as (_ & ->). exists t. exact E. }
    split.
    { intros g Lg. destruct (EC1 g Lg) as (q & A). destruct (local_at_to 1 tr q _ A) as (t & e & E & Pe & _).
      apply proj_bcommit in Pe as (p & ->). destruct (C2 t p g E) as (_ & ->). exists t. exact E. }
    intros t t' k p j j' E E'. pose proof (Ck t k p j E) as Lk.
    destruct k as [|[|[|k]]]; [| | |lia].
    - destruct (C0 t p j E) as (_ & ->). destruct (C0 t' p j' E') as (_ & ->).
      apply (proj_inj 0 tr t t' _ E E'); [eexists; apply proj_a|].
      exact (OA0 _ _ p (local_at_of 0 tr t _ _ E (proj_a 0 p _)) (local_at_of 0 tr t' _ _ E' (proj_a 0 p _))).
    - destruct (C1 t p j E) as (_ & ->). destruct (C1 t' p j' E') as (_ & ->).
      apply (proj_inj 0 tr t t' _ E E'); [eexists; apply proj_b|].
      exact (OB0 _ _ p (local_at_of 0 tr t _ _ E (proj_b 0 p p)) (local_at_of 0 tr t' _ _ E' (proj_b 0 p p))).
    - destruct (C2 t p j E) as (_ & ->). destruct (C2 t' p j' E') as (_ & ->).
      apply (proj_inj 1 tr t t' _ E E'); [eexists; apply proj_b|].
      exact (OB1 _ _ p (local_at_of 1 tr t _ _ E (proj_b 1 p p)) (local_at_of 1 tr t' _ _ E' (proj_b 1 p p))).
  Qed.
End Joint.

(** A back-end step reads at most one request. *)
Lemma step_got_one wb P mr s e s' : CompTrace.Step byte qwrite request wb P mr s e s' ->
  s_got _ _ _ s' = s_got _ _ _ s \/ exists q, s_got _ _ _ s' = s_got _ _ _ s ++ [q].
Proof. intros St. inversion St; subst; cbn; eauto. Qed.
