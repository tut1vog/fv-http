(** * SD286-SD295 (file SIChk): authorization results and check duties

    SD-II-I (docs/sd-ii-i-v1.md).  SD-II-H separated an object satisfying
    the authorization policy ([SHAuth.AuthDel]) from the system having made
    the checks ([SHAuth.AuthDelChk]).  This round: is a missing mandatory
    check a violation of an independent guarantee, and what is R6?

    SD286: two independent statements on the live objects acted on: the
    authorization result ([SHAuth.AuthCum], [SHAuth.AuthDel] with
    [SHAuth.RespCover]) and the check duty [CheckDuty Must]: every
    component the policy obliges to check [q] ([Must q k]) on the way of
    an object [q] applies to made a passed check of [q] on that way.
    [Must] is given with the policy, like [Resp].

    SD287 ([backed_covered], [covered_not_backed], [delchk_not_covered]);
    SD288-SD289 ([result_without_checks], [AuthChk2], [chk2_delchk],
    [own_unchecked]); SD290 ([duty_violation], [duty_live_delchk],
    [duty_strict_chk2]); SD291-SD292 ([u0_one_check], [u0_no_repeat]);
    SD293 ([anc_start_live], [cover_live], [cover_bad_src], [hx_wf]);
    SD295, the candidate [R6c] ([u0_r6c], [gated_duty], [r6c_parts]).

    After the review of c695943 (SDII-F55 to F59): [ThroughDuty]
    ([duty_not_through], [hx_through]); [duty_del_chk2], [chk2_not_duty],
    [deleg_duty_differ]; [hx_gated_duty]; violation facts [MissingCheck],
    [NoLiveResp], [Unauthorized] ([missing_duty], [noresp_cover],
    [unauth_del], [duty_iff], [cover_not_live]).

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import HISem SGSem SHAuth Bytes ReqFwd TwoHop HIHttp.
From FvHttp Require NgxReq H1Joint SFAuth.
Import ListNotations.

Section Duty.
  Context {V A N Q : Type}.
  Variables (P : @policy V A N Q) (e : @exec V Q) (Need : Q -> nat -> nat -> Prop)
    (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> V -> Prop) (Must : Q -> nat -> Prop).

  (** SD286 *)
  Definition CheckDuty : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j ->
    forall k i, anc P e k i m j -> Must q k -> exists v, chk e k i v q.

  (** SD289: the responsible component's own authorization is also a check
      it made, or a check of a delegate. *)
  Definition AuthChk2 (Deleg : Q -> nat -> nat -> Prop) : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j ->
    forall k i, anc P e k i m j -> Resp q k ->
      ((exists v, chk e k i v q) /\ AllowK q k (view e m j)) \/
      exists k' i' v', k < k' /\ Deleg q k k' /\ anc P e k i k' i' /\ anc P e k' i' m j /\ Resp q k' /\
        chk e k' i' v' q /\ AllowK q k' (view e m j).

  Theorem chk2_delchk Deleg : AuthChk2 Deleg -> AuthDelChk P e Need Resp AllowK Deleg.
  Proof.
    intros D m j q Lv U Nd k i H R. destruct (D m j q Lv U Nd k i H R) as [(_ & G)|X]; [left; exact G|right; exact X].
  Qed.

  (** SD287 *)
  Theorem backed_covered : Backed P e Need -> Covered P e Need.
  Proof. intros B m j q Lv U Nd. destruct (B m j q Lv U Nd) as (k & i & v & H & C & _). exists k, i, v. split; assumption. Qed.

  (** SD290: a missing mandatory check violates the duty, whatever the result. *)
  Theorem duty_violation m j q k i : Live P e m j -> used e m j -> Need q m j -> anc P e k i m j -> Must q k ->
    (forall v, ~ chk e k i v q) -> ~ CheckDuty.
  Proof. intros Lv U Nd H Mu Nc D. destruct (D m j q Lv U Nd k i H Mu) as (v & C). exact (Nc v C). Qed.

  (** With the responsible components as the ones that must check, the duty
      is the coverage [SHAuth.live_deleg_pair] needs. *)
  Theorem duty_live_delchk Deleg : CheckDuty -> (forall q k, Must q k <-> Resp q k) -> R3dec_live P e ->
    (forall q k w, p_guard P q k w -> AllowK q k w) -> (forall q k, p_renews P q k -> Resp q k) ->
    RenewDeleg P Resp Deleg -> AuthDelChk P e Need Resp AllowK Deleg.
  Proof.
    intros D Eq L S Rr RD. apply (live_deleg_pair P e Need Resp AllowK Deleg L); [|exact S|exact Rr|exact RD].
    intros m j q Lv U Nd k i H R. exact (D m j q Lv U Nd k i H (proj2 (Eq q k) R)).
  Qed.

  (** Under the strict decision clause, every responsible component that
      checked authorizes the object itself. *)
  Theorem duty_strict_chk2 Deleg : CheckDuty -> (forall q k, Resp q k -> Must q k) -> R3dec_strict P e ->
    (forall q k w, p_guard P q k w -> AllowK q k w) -> AuthChk2 Deleg.
  Proof.
    intros D Mr St S m j q Lv U Nd k i H R. left. destruct (D m j q Lv U Nd k i H (Mr q k R)) as (v & C).
    split; [exists v; exact C|]. exact (S q k _ (St k i v q C m j H)).
  Qed.

  (** ** SD293: source validity *)
  Definition SrcWF : Prop := forall m j' j, j' < msgs e (S m) -> src e m j' j -> j < msgs e m.

  Theorem anc_start_live k i m j : SrcWF -> anc P e k i m j -> k < m -> Live P e k i.
  Proof.
    intros W H. induction H as [|m j j' H IH Lm Lj Sr]; [lia|]. intros L.
    destruct (Nat.eq_dec k m) as [->|Ne].
    - rewrite (anc_self _ _ _ _ _ H). split; [lia|exact (W m j' j Lj Sr)].
    - destruct (IH ltac:(pose proof (anc_le _ _ _ _ _ _ H); lia)) as (Lk & Li). split; [exact Lk|exact Li].
  Qed.

  Definition RespCoverL : Prop :=
    forall m j q, Live P e m j -> used e m j -> Need q m j -> exists k i, Live P e k i /\ anc P e k i m j /\ Resp q k.

  Theorem cover_live : SrcWF -> RespCover P e Need Resp -> RespCoverL.
  Proof.
    intros W Rc m j q Lv U Nd. destruct (Rc m j q Lv U Nd) as (k & i & H & R). exists k, i. split; [|split; assumption].
    destruct (Nat.eq_dec k m) as [->|Ne].
    - rewrite (anc_self _ _ _ _ _ H). exact Lv.
    - apply (anc_start_live k i m j W H). pose proof (anc_le _ _ _ _ _ _ H). lia.
  Qed.

  (** ** SD295: a candidate R6.  The responsibility is covered from a live
      source, every mandatory check was made, and the authorization result
      holds under the policy's delegation. *)
  Definition R6c (Deleg : Q -> nat -> nat -> Prop) : Prop :=
    RespCoverL /\ CheckDuty /\ AuthDel P e Need Resp AllowK Deleg.

  Theorem r6c_parts Deleg : R6c Deleg -> RespCover P e Need Resp /\ CheckDuty /\ AuthDel P e Need Resp AllowK Deleg.
  Proof.
    intros (Rc & D & Au). split; [|split; assumption]. intros m j q Lv U Nd. destruct (Rc m j q Lv U Nd) as (k & i & _ & H & R).
    exists k, i. split; assumption.
  Qed.

  (** The R6 of [H1Integrity] ([Gated] at the front end for every purpose)
      is the duty with every purpose mandatory at the front end. *)
  Theorem gated_duty : (forall q, Gated P e q 0) -> (forall q k, Must q k -> k = 0) -> (forall m j, used e m j -> 0 < m) -> CheckDuty.
  Proof. intros G M Us m j q _ U _ k i H Mu. rewrite (M q k Mu) in H |- *. exact (G q i m j (Us m j U) H). Qed.
End Duty.

(** ** SD287-SD288: witnesses *)

(** Covered, not backed: [SHAuth.decision_lost_auth_kept]'s execution. *)
Theorem covered_not_backed : Covered gw_pol (gw True c_only) needh /\ ~ Backed gw_pol (gw True c_only) needh.
Proof.
  destruct decision_lost_auth_kept as (_ & _ & _ & _ & _ & _ & _ & Cv & _). split; [exact Cv|exact decision_lost_not_backed].
Qed.

(** No checks and nobody responsible: the delegated result holds with
    checks, coverage does not. *)
Theorem delchk_not_covered : let e := exn h_plain h_plain in
  AuthDelChk Ph e needh (fun _ _ => False) (fun _ _ v => gp tt 0 v) (fun _ _ _ => False) /\ ~ Covered Ph e needh.
Proof.
  intros e. split; [intros m j q _ _ _ k i _ []|].
  intros Cv. destruct (Cv 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl) as (k & i & v & _ & []).
Qed.

(** SD288: the front end is responsible and its restriction holds on what
    is acted on, and no check was made.  The cumulative result, coverage
    from a live source and [AuthDelChk] hold (the restriction holds
    itself); the duty to check at the front end and [AuthChk2] fail; with
    no mandatory check the duty holds. *)
Definition resp_front {Q : Type} (_ : Q) (k : nat) : Prop := k = 0.

Theorem result_without_checks : let e := exn h_plain h_plain in
  AuthCum Ph e needh resp_front (fun _ _ v => gp tt 0 v) /\ RespCoverL Ph e needh resp_front /\
  AuthDelChk Ph e needh resp_front (fun _ _ v => gp tt 0 v) (fun _ _ _ => False) /\
  ~ CheckDuty Ph e needh resp_front /\ ~ AuthChk2 Ph e needh resp_front (fun _ _ v => gp tt 0 v) (fun _ _ _ => False) /\
  CheckDuty Ph e needh (fun _ _ => False).
Proof.
  intros e. assert (G : gp tt 0 h_plain) by (unfold gp; vm_compute; discriminate).
  assert (Lv : Live Ph e 1 0) by (split; cbn; lia).
  assert (A01 : anc Ph e 0 0 1 0) by (apply anc1_01; reflexivity).
  split; [intros m j q _ _ _ k i _ _; destruct m; exact G|]. split; [|split; [|split; [|split]]].
  - intros m j [] _ (-> & ->) _. exists 0, 0. split; [split; cbn; lia|]. split; [exact A01|reflexivity].
  - intros m j q _ _ _ k i _ _. left. destruct m; exact G.
  - intros D. destruct (D 1 0 tt Lv (conj eq_refl eq_refl) eq_refl 0 0 A01 eq_refl) as (v & []).
  - intros D. destruct (D 1 0 tt Lv (conj eq_refl eq_refl) eq_refl 0 0 A01 eq_refl) as [((v & []) & _)|(k' & i' & v' & _ & [] & _)].
  - intros m j q _ _ _ k i _ [].
Qed.

(** SD289: [AuthDelChk] lets the responsible component's own restriction
    stand without its check. *)
Theorem own_unchecked : let e := exn h_plain h_plain in
  AuthDelChk Ph e needh resp_front (fun _ _ v => gp tt 0 v) (fun _ _ _ => False) /\
  ~ AuthChk2 Ph e needh resp_front (fun _ _ v => gp tt 0 v) (fun _ _ _ => False).
Proof. destruct result_without_checks as (_ & _ & D & _ & N & _). split; [exact D|exact N]. Qed.

(** ** SD291-SD292: the joint run [u0]: the front end checks, the back end
    does not check again. *)
Section U0.
  Variable rn : bool -> nat -> Prop.
  Let chk := H1Joint.chk_of H1Joint.u0 (fun _ q => negb q).
  Let e := H1Joint.hxe H1Joint.u0 chk.
  Let Pp := H1Joint.P1 SFAuth.ga SFAuth.da rn.
  Let Nd := fun q m j => m = 1 /\ SFAuth.Ra q (view e m j).

  Lemma u0_len : length (back (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0)) = 1.
  Proof. vm_compute. reflexivity. Qed.

  Lemma u0_anc k i j : anc Pp e k i 1 j -> (k = 1 /\ i = j) \/ (k = 0 /\ i = j).
  Proof.
    intros H. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; [left; split; reflexivity|].
    cbn in Sr. subst j0. pose proof (anc_le _ _ _ _ _ _ H0) as Le. assert (k = 0) as -> by lia.
    right. split; [reflexivity|exact (anc_self _ _ _ _ _ H0)].
  Qed.

  Lemma u0_need q m j : Live Pp e m j -> Nd q m j -> m = 1 /\ j = 0 /\ q = false.
  Proof.
    intros (_ & Lj) (-> & Rq & _). split; [reflexivity|]. split; [|exact Rq].
    change (j < length (back (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0))) in Lj.
    rewrite u0_len in Lj. lia.
  Qed.

  Lemma u0_chk0 : chk 0 0 (nth 0 (map wview (H1Joint.h_ws H1Joint.u0)) fv0) false.
  Proof. split; [reflexivity|split; [cbn; lia|split; reflexivity]]. Qed.

  (** The front end must check, the back end need not: the duty holds. *)
  Theorem u0_one_check : CheckDuty Pp e Nd resp_front.
  Proof.
    intros m j q Lv _ N k i H Mu. destruct (u0_need q m j Lv N) as (-> & -> & ->). unfold resp_front in Mu. subst k.
    destruct (u0_anc 0 i 0 H) as [(F & _)|(_ & ->)]; [discriminate F|]. eexists. exact u0_chk0.
  Qed.

  (** A policy that also asks the back end to check is not met: repeating
      the check is a choice of the policy. *)
  Theorem u0_no_repeat : ~ CheckDuty Pp e Nd (fun _ _ => True).
  Proof.
    intros D. assert (N0 : Nd false 1 0) by (split; [reflexivity|split; [reflexivity|vm_compute; reflexivity]]).
    destruct (D 1 0 false ltac:(split; [cbn; lia|change (0 < length (back (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0))); rewrite u0_len; lia])
      eq_refl N0 1 0 (anc_refl _ _ _ _) I) as (v & (F & _)). discriminate F.
  Qed.

  (** SD295 on [u0]: the candidate R6 holds with the front end responsible
      and the only one that must check, cumulative result, no delegation. *)
  Theorem u0_r6c : R6c Pp e Nd resp_front SFAuth.ga resp_front (fun _ _ _ => False).
  Proof.
    split; [|split; [exact u0_one_check|]].
    - intros m j q Lv U N. destruct (u0_need q m j Lv N) as (-> & -> & ->). exists 0, 0.
      split; [split; [cbn; lia|cbn; lia]|]. split; [|reflexivity].
      apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|change (0 < length (back (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0))); rewrite u0_len; lia|reflexivity].
    - apply cum_del. exact (auth_control_cum rn).
  Qed.
End U0.

(** ** SD293: a source that is not a message *)
Definition exs : @exec fview unit :=
  Exec (fun _ => 1) (fun _ _ _ => True) (fun k _ => match k with 0 => h_plain | _ => h_plain end) (fun k j => k = 1 /\ j = 0)
    (fun _ _ _ _ => False).

Theorem cover_bad_src : RespCover Ph exs needh resp_front /\ ~ SrcWF exs.
Proof.
  split.
  - intros m j [] _ (-> & ->) _. exists 0, 5. split; [|reflexivity].
    apply (anc_step _ _ 0 5 0 5 0); [constructor|cbn; lia|cbn; lia|exact I].
  - intros W. specialize (W 0 0 5 ltac:(cbn; lia) I). cbn in W. lia.
Qed.

(** The joint run's sources are messages ([H1Joint.back_le]). *)
Theorem hx_wf {Q : Type} u (chk : nat -> nat -> fview -> Q -> Prop) : H1Joint.H1Exec u -> SrcWF (H1Joint.hxe u chk).
Proof.
  intros X m j' j Lj Sr. cbn in Sr. subst j'. pose proof (H1Joint.back_le u (proj1 X)) as Lb.
  destruct m as [|m]; cbn in *; lia.
Qed.

(** ** SDII-F55 to F58 *)
Section Duty2.
  Context {V A N Q : Type}.
  Variables (P : @policy V A N Q) (e : @exec V Q) (Need : Q -> nat -> nat -> Prop)
    (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> V -> Prop) (Must : Q -> nat -> Prop).

  (** F55: [CheckDuty] is a duty on the way: a mandatory component the
      object passes through must have checked it.  [ThroughDuty] is a
      required passage: the object must come through each mandatory
      component, from a live message of it, and be checked there. *)
  Definition ThroughDuty : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j ->
    forall k, Must q k -> exists i v, Live P e k i /\ anc P e k i m j /\ chk e k i v q.

  (** F56: a component that must check always, and [CheckDuty] with every
      responsible component mandatory, turn [AuthDel] into [AuthChk2]. *)
  Theorem duty_del_chk2 Deleg : CheckDuty P e Need Must -> (forall q k, Resp q k -> Must q k) ->
    AuthDel P e Need Resp AllowK Deleg -> AuthChk2 P e Need Resp AllowK Deleg.
  Proof.
    intros D Rm Ad m j q Lv U Nd k i H R. destruct (Ad m j q Lv U Nd k i H R) as [G|(k' & i' & L & Dl & A1 & A2 & R' & G)].
    - left. split; [exact (D m j q Lv U Nd k i H (Rm q k R))|exact G].
    - right. destruct (D m j q Lv U Nd k' i' A2 (Rm q k' R')) as (v' & C'). exists k', i', v'. repeat split; assumption.
  Qed.

  (** F58: violation facts.  Each is a witness that refutes its component;
      these directions need no extra premise. *)
  Definition MissingCheck : Prop := exists m j q k i, Live P e m j /\ used e m j /\ Need q m j /\ anc P e k i m j /\
    Must q k /\ forall v, ~ chk e k i v q.
  Definition NoLiveResp : Prop := exists m j q, Live P e m j /\ used e m j /\ Need q m j /\
    forall k i, Live P e k i -> anc P e k i m j -> ~ Resp q k.
  Definition Unauthorized (Deleg : Q -> nat -> nat -> Prop) : Prop := exists m j q k i, Live P e m j /\ used e m j /\ Need q m j /\
    anc P e k i m j /\ Resp q k /\ ~ AllowK q k (view e m j) /\
    forall k' i', k < k' -> Deleg q k k' -> anc P e k i k' i' -> anc P e k' i' m j -> Resp q k' -> ~ AllowK q k' (view e m j).

  Theorem missing_duty : MissingCheck -> ~ CheckDuty P e Need Must.
  Proof. intros (m & j & q & k & i & Lv & U & Nd & H & Mu & Nc). exact (duty_violation P e Need Must m j q k i Lv U Nd H Mu Nc). Qed.

  Theorem noresp_cover : NoLiveResp -> ~ RespCoverL P e Need Resp.
  Proof.
    intros (m & j & q & Lv & U & Nd & Nr) Rc. destruct (Rc m j q Lv U Nd) as (k & i & Lk & H & R). exact (Nr k i Lk H R).
  Qed.

  Theorem unauth_del Deleg : Unauthorized Deleg -> ~ AuthDel P e Need Resp AllowK Deleg.
  Proof.
    intros (m & j & q & k & i & Lv & U & Nd & H & R & Na & Nd') Ad.
    destruct (Ad m j q Lv U Nd k i H R) as [G|(k' & i' & L & Dl & A1 & A2 & R' & G)]; [exact (Na G)|exact (Nd' k' i' L Dl A1 A2 R' G)].
  Qed.

  (** The converse for the duty: when whether a component checked a
      message is decidable, the duty holds exactly when no check is missing.
      So [~ CheckDuty] is [~ ~ MissingCheck]; extracting the witness itself
      needs classical logic, or a finite execution to search. *)
  Theorem duty_iff : (forall k i q, (exists v, chk e k i v q) \/ ~ (exists v, chk e k i v q)) ->
    (CheckDuty P e Need Must <-> ~ MissingCheck).
  Proof.
    intros Dc. split; [intros D M; exact (missing_duty M D)|].
    intros Nm m j q Lv U Nd k i H Mu. destruct (Dc k i q) as [C|C]; [exact C|].
    exfalso. apply Nm. exists m, j, q, k, i. split; [exact Lv|]. split; [exact U|]. split; [exact Nd|]. split; [exact H|]. split; [exact Mu|].
    intros v Cv. exact (C (ex_intro _ v Cv)).
  Qed.
End Duty2.

(** F55: the mandatory component is not on the way.  Component 1's message
    has no source; the front end must check.  [CheckDuty] holds vacuously,
    [ThroughDuty] does not. *)
Definition exo1 : @exec fview unit :=
  Exec (fun _ => 1) (fun _ _ _ => False) (fun _ _ => h_plain) (fun k j => k = 1 /\ j = 0) (fun _ _ _ _ => False).

Lemma exo1_anc k i : anc Ph exo1 k i 1 0 -> k = 1 /\ i = 0.
Proof. intros H. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; [split; reflexivity|destruct Sr]. Qed.

Theorem duty_not_through : CheckDuty Ph exo1 needh resp_front /\ ~ ThroughDuty Ph exo1 needh resp_front.
Proof.
  split.
  - intros m j [] _ (-> & ->) _ k i H Mu. destruct (exo1_anc k i H) as (-> & _). discriminate Mu.
  - intros T. destruct (T 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl 0 eq_refl) as (i & v & _ & _ & []).
Qed.

(** On the joint run every object the back end acts on comes through the
    front end ([SFAuth.anc_read]), so with mandatory checks at the front end
    the two duties agree. *)
Theorem hx_through {Q : Type} (g : Q -> nat -> fview -> Prop) d rn u chk Need Must : H1Joint.H1Exec u ->
  (forall q k, Must q k -> k = 0) ->
  CheckDuty (H1Joint.P1 g d rn) (H1Joint.hxe u chk) Need Must -> ThroughDuty (H1Joint.P1 g d rn) (H1Joint.hxe u chk) Need Must.
Proof.
  intros X M D m j q (Lm & Lj) U Nd k Mu. pose proof (M q k Mu) as ->. cbn in U. subst m. cbn in Lj.
  pose proof (SFAuth.anc_read g d rn u chk j Lj) as A. pose proof (H1Joint.back_le u (proj1 X)) as Lb.
  destruct (D 1 j q (conj (le_n 1) Lj) eq_refl Nd 0 j A Mu) as (v & C). exists j, v.
  split; [split; [cbn; lia|cbn; lia]|]. split; [exact A|exact C].
Qed.

(** F56: always mandatory vs. only when substituting.  Both components are
    responsible, the front end checked and its restriction holds, the back
    end did not check.  [AuthDelChk] holds (nothing is substituted), the
    duty with the back end mandatory does not; with the front end alone it
    does.  [chk2_not_duty]: with only the front end responsible, [AuthChk2]
    holds and a duty that also names the back end fails, so the converse
    of [duty_del_chk2] does not hold. *)
Theorem deleg_duty_differ : let e := exh h_plain h_plain in
  AuthDelChk Ph e needh resp_all (fun _ _ v => gp tt 0 v) (fun _ k k' => k = 0 /\ k' = 1) /\
  ~ CheckDuty Ph e needh (fun _ _ => True) /\ CheckDuty Ph e needh resp_front.
Proof.
  intros e. assert (G : gp tt 0 h_plain) by (unfold gp; vm_compute; discriminate).
  split; [|split].
  - intros m j [] _ (-> & ->) _ k i _ _. left. exact G.
  - intros D. destruct (D 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl 1 0 (anc_refl _ _ _ _) I) as (v & (F & _)). discriminate F.
  - intros m j [] _ (-> & ->) _ k i H Mu. unfold resp_front in Mu. subst k.
    destruct (anc_into1 Ph e 0 i (fun j i' (E : j = i') => E) H) as [(F & _)|(_ & ->)]; [discriminate F|].
    exists h_plain. repeat split.
Qed.

Theorem chk2_not_duty : let e := exh h_plain h_plain in
  AuthChk2 Ph e needh resp_front (fun _ _ v => gp tt 0 v) (fun _ _ _ => False) /\ ~ CheckDuty Ph e needh (fun _ _ => True).
Proof.
  intros e. assert (G : gp tt 0 h_plain) by (unfold gp; vm_compute; discriminate).
  split; [|exact (proj1 (proj2 deleg_duty_differ))].
  intros m j [] _ (-> & ->) _ k i H Rk. unfold resp_front in Rk. subst k.
  destruct (anc_into1 Ph e 0 i (fun j i' (E : j = i') => E) H) as [(F & _)|(_ & ->)]; [discriminate F|].
  left. split; [exists h_plain; repeat split|exact G].
Qed.

(** F57: on the joint run, with every purpose applying to what the back end
    acts on and mandatory at the front end, the duty and the R6 of
    [H1Integrity] coincide.  In general only [gated_duty] holds. *)
Theorem hx_gated_duty {Q : Type} (g : Q -> nat -> fview -> Prop) d rn u chk :
  (forall q, Gated (H1Joint.P1 g d rn) (H1Joint.hxe u chk) q 0) <->
  CheckDuty (H1Joint.P1 g d rn) (H1Joint.hxe u chk) (fun _ m _ => m = 1) (fun _ k => k = 0).
Proof.
  split.
  - intros G. apply gated_duty; [exact G|intros q k M; exact M|intros m j U; cbn in U; lia].
  - intros D q i m j L H. assert (Hm : m = 1) by (destruct m as [|[|m]]; [lia|reflexivity|inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; cbn in Lm; lia]).
    subst m. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst. cbn in Sr. subst j0.
    exact (D 1 j q (conj (le_n 1) Lj) eq_refl eq_refl 0 i H eq_refl).
Qed.

(** F58: a responsible component is named, and the only way to the object
    starts at a message the front end does not have. *)
Definition exs5 : @exec fview unit :=
  Exec (fun _ => 1) (fun _ _ i => i = 5) (fun _ _ => h_plain) (fun k j => k = 1 /\ j = 0) (fun _ _ _ _ => False).

Theorem cover_not_live : RespCover Ph exs5 needh resp_front /\ ~ RespCoverL Ph exs5 needh resp_front.
Proof.
  split.
  - intros m j [] _ (-> & ->) _. exists 0, 5. split; [|reflexivity].
    apply (anc_step _ _ 0 5 0 5 0); [constructor|cbn; lia|cbn; lia|reflexivity].
  - intros Rc. destruct (Rc 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl) as (k & i & (_ & Li) & H & Rk).
    unfold resp_front in Rk. subst k. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst. cbn in Sr. subst j0.
    rewrite (anc_self _ _ _ _ _ H0) in Li. cbn in Li. lia.
Qed.
