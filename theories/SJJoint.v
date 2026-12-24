(** * SD296-SD305 (file SJJoint): the HTTP/1.1 joint security property, candidate 0.1

    SD-II-J (docs/sd-ii-j-v1.md).  [SH1] puts the chosen candidates on one
    pair of executions: the event-level joint execution [x] of
    [H1Joint.jexec] (request and response spans, production, the client's
    reading) and the view-level execution [e] of [HISem.exec] (component 0:
    what the front end wrote; component 1: what the back end read and
    processed).

    SD296, the four parts:
    - [R1o]: [H1Joint.R1req] and [H1Joint.R1resp] (the SD234 candidate);
      the source of a read is [H1Joint.req_src], the write with the same
      span, computed from the events.
    - [R3s]: [HISem.Authorized], [HISem.R3sem] and [HISem.R3int]: every
      step is framed, every message of the back end comes from a message
      of the front end and keeps what the step is not granted, and every
      check record is on the checker's own view.  [R3dec_live] and
      [R3dec_strict] are not in it (SD295).
    - [SIChk.R6c]: [RespCoverL], [CheckDuty] and [AuthDel].
    - [H1Joint.R7j]: every response the front end reads is given to the
      request it really answers ([actual]), both computed from the events.

    SD297-SD300, [Bind x e]: the two executions are about the same
    requests.  The back end's messages of [e] are the reads of [x], the
    front end's are its writes; the source of read [j] in [e] is the
    source [req_src] computes; the read a read response was produced for
    is a live, processed object of [e].  [split_binding]: the four parts
    hold and [Bind] fails: [R7j] gives the response to request 0, whose
    content is [/a] and which nobody checked, while the object [R6c]
    authorized and [R3s] relates to the front end comes from request 1.
    So the four local properties together are not the joint guarantee.
    [sh1_e2e]: under [SH1], each response the front end reads is given to
    the request [i] it answers, it was produced for a read [j] that is a
    live processed object of [e], [i] is the source of [j] in both
    executions, the step from [i] to [j] keeps what it is not granted, and
    the obligations of [R6c] hold on [j].

    On the joint run.  [h1_bind]: [Bind] holds on every run of
    [H1Joint.H1Exec], with the view-level execution [H1Joint.hxe]: the
    identity source of [hxe] is the one the spans give.  [h1_resp_view]:
    the response given to request [j] is the back end's [serve] on its own
    view of read [j], the object [R6c] is about.  [sh1_h1]: on every run,
    [SH1] holds exactly when [R3int] and [R6c] do; [R1o], [R7j] and [Bind]
    are never what fails.  SD302, [sh1_u0]: SD-II-D's [u0] meets [SH1]
    with an obligation on a processed object and a response read by the
    front end and given to it.  SD303: [u0_no_repeat] (the back end need
    not check again) on the same run; a close never fails [SH1]
    ([sh1_h1]: every run, closes included).  SD304, [sh1_unchecked]: the
    same run with a front end that checks nothing fails [SH1], through
    [CheckDuty].

    After the review of e9d46c4 (SDII-F60 to F64): [Bind] is split into
    [BindRep] (the two records have the same shape) and [BindObj] (they
    agree on sources and processed reads); it binds indices, sources and
    the processed state, not contents.  [split_binding] fails [BindObj]
    with [BindRep] holding.  [h1_views]: on the joint run the views are
    the run's own writes and reads.  [sh1_proc]: the guarantee from a
    processed object, with or without a response.  [sh1_unchecked] now
    also shows [R3s], [RespCoverL] and [AuthDel]: only [CheckDuty] fails.
    [hxe] counts every read of the back end as processed ([used]): a
    modelling convention, not a fact about reading.

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes ReqFwd TwoHop HIHttp HISem SGSem SHAuth SIChk.
From FvHttp Require H1Joint SFAuth RPair.
Import ListNotations.

Abbreviation jexec := H1Joint.jexec.

(** ** SD296: the four parts *)
Definition R1o (x : jexec) : Prop := H1Joint.R1req x /\ H1Joint.R1resp x.

Section Joint.
  Context {A N Q : Type}.
  Variables (P : @policy fview A N Q) (Need : Q -> nat -> nat -> Prop)
    (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> fview -> Prop) (Must : Q -> nat -> Prop)
    (Deleg : Q -> nat -> nat -> Prop).

  Definition R3s (e : @exec fview Q) : Prop := Authorized P /\ R3sem P e /\ R3int P e.

  (** The read a read response was produced for. *)
  Definition prod_of (x : jexec) (r : nat) : option nat :=
    match H1Joint.resp_src x r with Some w => nth_error (H1Joint.x_prod x) w | None => None end.

  (** SD297-SD300 *)
  (** SDII-F60, F61: [Bind] binds indices, sources and the processed
      state, not contents ([jexec] holds spans, no views).  [BindRep]: the
      two records have the same shape (one hop, as many messages);
      [BindObj]: they agree on which write each read comes from and which
      reads the read responses were produced for are processed. *)
  Definition BindRep (x : jexec) (e : @exec fview Q) : Prop :=
    p_last P = 1 /\ msgs e 0 = length (H1Joint.x_cw x) /\ msgs e 1 = length (H1Joint.x_sr x).
  Definition BindObj (x : jexec) (e : @exec fview Q) : Prop :=
    (forall j i, j < msgs e 1 -> (src e 0 j i <-> H1Joint.req_src x j = Some i)) /\
    (forall r j, r < length (H1Joint.x_cr x) -> prod_of x r = Some j -> j < length (H1Joint.x_sr x) -> used e 1 j).
  Definition Bind (x : jexec) (e : @exec fview Q) : Prop := BindRep x e /\ BindObj x e.

  Definition SH1 (x : jexec) (e : @exec fview Q) : Prop :=
    R1o x /\ R3s e /\ R6c P e Need Resp AllowK Must Deleg /\ H1Joint.R7j x /\ Bind x e.

  Lemma actual_prod x r i : H1Joint.actual x r = Some i ->
    exists j, prod_of x r = Some j /\ j < length (H1Joint.x_sr x) /\ H1Joint.req_src x j = Some i.
  Proof.
    unfold H1Joint.actual, prod_of. destruct (H1Joint.resp_src x r) as [w|]; [|discriminate].
    destruct (nth_error (H1Joint.x_prod x) w) as [j|]; [|discriminate].
    destruct (Nat.ltb_spec j (length (H1Joint.x_sr x))); [|discriminate]. intros E. exists j. auto.
  Qed.

  (** What a response the front end reads is about, under [SH1]. *)
  Theorem sh1_e2e x e : SH1 x e -> forall r, r < length (H1Joint.x_cr x) ->
    exists i j, H1Joint.client x r = Some i /\ H1Joint.actual x r = Some i /\ prod_of x r = Some j /\
      H1Joint.req_src x j = Some i /\ src e 0 j i /\ Live P e 1 j /\ used e 1 j /\ Live P e 0 i /\
      allowed (p_nf P) (p_st P 0) (view e 0 i) (view e 1 j) /\
      forall q, Need q 1 j ->
        (exists k i', Live P e k i' /\ anc P e k i' 1 j /\ Resp q k) /\
        (forall k i', anc P e k i' 1 j -> Must q k -> exists v, chk e k i' v q) /\
        (forall k i', anc P e k i' 1 j -> Resp q k -> AllowK q k (view e 1 j) \/
          exists k' i'', k < k' /\ Deleg q k k' /\ anc P e k i' k' i'' /\ anc P e k' i'' 1 j /\ Resp q k' /\ AllowK q k' (view e 1 j)).
  Proof.
    intros (_ & (_ & S & _) & (Cv & Du & Au) & R7 & ((Pl & M0 & M1) & (Bs & Bu))) r Lr.
    destruct (R7 r Lr) as (i & Ea & Ec). destruct (actual_prod x r i Ea) as (j & Pj & Lj & Sj).
    assert (Sr : src e 0 j i) by (apply (proj2 (Bs j i ltac:(lia))); exact Sj).
    assert (Lv : Live P e 1 j) by (split; lia). assert (U : used e 1 j) by exact (Bu r j Lr Pj Lj).
    destruct (S 0 j ltac:(lia) ltac:(lia)) as ((i0 & Li0 & S0) & Al).
    exists i, j. split; [exact Ec|]. split; [exact Ea|]. split; [exact Pj|]. split; [exact Sj|]. split; [exact Sr|].
    split; [exact Lv|]. split; [exact U|]. split.
    - assert (i0 = i) as ->.
      { assert (E : H1Joint.req_src x j = Some i0) by (apply (proj1 (Bs j i0 ltac:(lia))); exact S0).
        rewrite Sj in E. injection E as ->. reflexivity. }
      split; [lia|exact Li0].
    - split; [exact (Al i Sr)|]. intros q Nq. split; [exact (Cv 1 j q Lv U Nq)|]. split.
      + intros k i' H Mu. exact (Du 1 j q Lv U Nq k i' H Mu).
      + intros k i' H Rk. exact (Au 1 j q Lv U Nq k i' H Rk).
  Qed.

  (** SDII-F62: from a processed object, with or without a response. *)
  Theorem sh1_proc x e : SH1 x e -> forall j, Live P e 1 j -> used e 1 j ->
    exists i, Live P e 0 i /\ src e 0 j i /\ H1Joint.req_src x j = Some i /\
      allowed (p_nf P) (p_st P 0) (view e 0 i) (view e 1 j) /\
      forall q, Need q 1 j ->
        (exists k i', Live P e k i' /\ anc P e k i' 1 j /\ Resp q k) /\
        (forall k i', anc P e k i' 1 j -> Must q k -> exists v, chk e k i' v q) /\
        (forall k i', anc P e k i' 1 j -> Resp q k -> AllowK q k (view e 1 j) \/
          exists k' i'', k < k' /\ Deleg q k k' /\ anc P e k i' k' i'' /\ anc P e k' i'' 1 j /\ Resp q k' /\ AllowK q k' (view e 1 j)).
  Proof.
    intros (_ & (_ & S & _) & (Cv & Du & Au) & _ & ((Pl & _ & _) & (Bs & _))) j Lv U.
    destruct Lv as (_ & Lj). destruct (S 0 j ltac:(lia) Lj) as ((i & Li & Sr) & Al).
    exists i. split; [split; [lia|exact Li]|]. split; [exact Sr|]. split; [exact (proj1 (Bs j i Lj) Sr)|].
    split; [exact (Al i Sr)|]. assert (Lv : Live P e 1 j) by (split; [lia|exact Lj]).
    intros q Nq. split; [exact (Cv 1 j q Lv U Nq)|]. split.
    - intros k i' H Mu. exact (Du 1 j q Lv U Nq k i' H Mu).
    - intros k i' H Rk. exact (Au 1 j q Lv U Nq k i' H Rk).
  Qed.
End Joint.

(** ** SD298: the four parts on different objects *)
Definition xs : jexec := H1Joint.j_two [0; 1] [true; true] [true; true].

Lemma xs_r7 : H1Joint.R7j xs.
Proof.
  intros r L. cbn in L. destruct r as [|[|r]]; [exists 0|exists 1|lia]; split; vm_compute; reflexivity.
Qed.

(** The front end wrote [/a] (request 0) and the public request (request
    1); the back end's two reads both have the content of request 1, and
    in [es] both come from it. *)
Definition es : @exec fview bool :=
  Exec (fun _ => 2) (fun _ _ i => i = 1)
    (fun k j => match k, j with 0, 0 => SFAuth.v_adm | _, _ => SFAuth.v_pub end)
    (fun k _ => k = 1) (fun k i v q => k = 0 /\ i = 1 /\ v = SFAuth.v_pub /\ q = false).
Definition Ps : @policy fview ha (list bytes) bool := H1Joint.P1 SFAuth.ga SFAuth.da (fun _ _ => False).
Definition Ns (q : bool) (m _ : nat) : Prop := m = 1 /\ q = false.

Lemma es_anc k i m j : anc Ps es k i m j -> (k = m /\ i = j) \/ (k = 0 /\ m = 1 /\ i = 1).
Proof.
  induction 1 as [|m j j' H IH Lm Lj Sr]; [left; auto|]. cbn in Lm, Sr. subst j. assert (m = 0) as -> by lia.
  destruct IH as [[-> ->]|(_ & F & _)]; [right; auto|discriminate F].
Qed.

Theorem split_binding :
  R1o xs /\ R3s Ps es /\ R6c Ps es Ns resp_front SFAuth.ga resp_front (fun _ _ _ => False) /\ H1Joint.R7j xs /\
  ~ Bind Ps xs es /\ BindRep Ps xs es /\ ~ BindObj xs es /\
  H1Joint.client xs 0 = Some 0 /\ H1Joint.actual xs 0 = Some 0 /\ view es 0 0 = SFAuth.v_adm /\
  src es 0 0 1 /\ (forall v q, ~ chk es 0 0 v q) /\ ~ SFAuth.ga false 0 SFAuth.v_adm.
Proof.
  assert (Ls : forall j, j < 2 -> anc Ps es 0 1 1 j).
  { intros j L. apply (anc_step _ _ 0 1 0 1 j); [constructor|cbn; lia|cbn; lia|reflexivity]. }
  split; [split; exact H1Joint.r1_two|]. split; [|split; [|split; [exact xs_r7|split]]].
  - split; [intros k _ x a _; reflexivity|]. split.
    + intros k j Lk Lj. cbn in Lk. assert (k = 0) as -> by lia. split; [exists 1; cbn; lia|].
      intros i ->. intros x. destruct j as [|[|j]]; reflexivity.
    + intros k i v q (-> & -> & -> & ->). split; [vm_compute; reflexivity|]. split; [|intros x _; reflexivity].
      intros a b E G. cbn [Ps H1Joint.P1 hpol p_guard p_dom p_nf SFAuth.ga SFAuth.da] in *. rewrite <- (E HPath eq_refl). exact G.
  - split; [|split].
    + intros m j q (_ & Lj) _ (-> & ->). exists 0, 1. split; [split; cbn; lia|]. split; [exact (Ls j Lj)|reflexivity].
    + intros m j q (_ & Lj) _ (-> & ->) k i H Mu. unfold resp_front in Mu. subst k.
      destruct (es_anc 0 i 1 j H) as [(F & _)|(_ & _ & ->)]; [discriminate F|]. exists SFAuth.v_pub. cbn. auto.
    + intros m j q (_ & Lj) _ (-> & ->) k i H Rk. left. unfold resp_front in Rk. subst k.
      destruct (es_anc 0 i 1 j H) as [(F & _)|(_ & _ & ->)]; [discriminate F|].
      cbn [view es]. destruct j; vm_compute; reflexivity.
  - intros (_ & Bs & _). specialize (proj1 (Bs 0 1 ltac:(cbn; lia)) eq_refl). vm_compute. discriminate.
  - split; [split; [reflexivity|split; reflexivity]|]. split.
    { intros (Bs & _). specialize (proj1 (Bs 0 1 ltac:(cbn; lia)) eq_refl). vm_compute. discriminate. }
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros v q (_ & F & _); discriminate F|]. vm_compute. discriminate.
Qed.

(** ** SD297-SD300 on the joint run *)
Lemma r1_req_src x j : H1Joint.R1req x -> j < length (H1Joint.x_sr x) -> H1Joint.req_src x j = Some j.
Proof.
  intros (N & _ & k & Lk & E) L. unfold H1Joint.req_src. rewrite E in L |- *. rewrite length_firstn in L.
  rewrite nth_firstn. destruct (Nat.ltb_spec j k); [|lia]. apply H1Joint.idx_nth; [exact N|lia].
Qed.

Lemma r1_resp_src x r : H1Joint.R1resp x -> r < length (H1Joint.x_cr x) -> H1Joint.resp_src x r = Some r.
Proof.
  intros (N & _ & k & Lk & E) L. unfold H1Joint.resp_src. rewrite E in L |- *. rewrite length_firstn in L.
  rewrite nth_firstn. destruct (Nat.ltb_spec r k); [|lia]. apply H1Joint.idx_nth; [exact N|lia].
Qed.

Lemma nth_error_seq0 n r j : nth_error (seq 0 n) r = Some j -> j = r /\ r < n.
Proof.
  intros E. assert (L : r < length (seq 0 n)) by (apply nth_error_Some; rewrite E; discriminate).
  rewrite length_seq in L. rewrite (nth_error_nth' _ 0) in E by (rewrite length_seq; exact L).
  injection E as <-. rewrite seq_nth by exact L. split; [reflexivity|exact L].
Qed.

Lemma nth_error_firstn_lt {X} n (l : list X) j : j < length (firstn n l) -> nth_error (firstn n l) j = nth_error l j.
Proof.
  intros L. rewrite <- (firstn_skipn n l) at 2. rewrite nth_error_app1 by exact L. reflexivity.
Qed.

Section H1.
  Context {Q : Type}.
  Variables (g : Q -> nat -> fview -> Prop) (d : Q -> nat -> ha -> Prop) (rn : Q -> nat -> Prop)
    (Need : Q -> nat -> nat -> Prop) (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> fview -> Prop)
    (Must : Q -> nat -> Prop) (Deleg : Q -> nat -> nat -> Prop).
  Let P := H1Joint.P1 g d rn.

  (** SD297-SD299: on every run the two executions are about the same requests. *)
  Theorem h1_bind u (chk : nat -> nat -> fview -> Q -> Prop) : H1Joint.H1Exec u -> Bind P (H1Joint.h1x u) (H1Joint.hxe u chk).
  Proof.
    intros X. destruct (H1Joint.h1_transport u X) as (_ & A & _).
    assert (M1 : msgs (H1Joint.hxe u chk) 1 = length (H1Joint.x_sr (H1Joint.h1x u))).
    { cbn [H1Joint.hxe hx msgs H1Joint.h1x H1Joint.x_sr]. rewrite length_map, <- (H1Joint.same_reading u), length_map. reflexivity. }
    split; [split; [reflexivity|split]|].
    - cbn [H1Joint.hxe hx msgs H1Joint.h1x H1Joint.x_cw]. rewrite H1Joint.length_spans_of, length_map. reflexivity.
    - exact M1.
    - split; [|intros r j _ _ _; reflexivity].
      intros j i L. rewrite (r1_req_src _ j A) by lia. cbn [H1Joint.hxe hx src].
      split; [intros ->; reflexivity|intros E; injection E as ->; reflexivity].
  Qed.

  (** SD300: the response given to request [j] is the back end's answer to
      its own view of read [j]. *)
  Theorem h1_resp_view u (chk : nat -> nat -> fview -> Q -> Prop) : H1Joint.H1Exec u -> forall r, r < length (H1Joint.x_cr (H1Joint.h1x u)) ->
    H1Joint.client (H1Joint.h1x u) r = Some r /\ H1Joint.actual (H1Joint.h1x u) r = Some r /\
    prod_of (H1Joint.h1x u) r = Some r /\ r < msgs (H1Joint.hxe u chk) 1 /\
    nth_error (H1Joint.swrites u) r = Some (H1Joint.h_serve u (view (H1Joint.hxe u chk) 1 r)).
  Proof.
    intros X r Lr. destruct (H1Joint.h1_transport u X) as (_ & A & B & _ & _ & R7).
    destruct (R7 r Lr) as (i & Ea & Ec). destruct (actual_prod (H1Joint.h1x u) r i Ea) as (j & Pj & Lj & Sj).
    rewrite (r1_req_src _ j A Lj) in Sj. injection Sj as <-.
    assert (Pj' := Pj). unfold prod_of in Pj'. rewrite (r1_resp_src _ r B Lr) in Pj'. cbn [H1Joint.h1x H1Joint.x_prod] in Pj'.
    destruct (nth_error_seq0 _ _ _ Pj') as (-> & Lw).
    split; [exact Ec|]. split; [exact Ea|]. split; [exact Pj|].
    assert (Ls : r < length (H1Joint.sreads u)) by (cbn [H1Joint.h1x H1Joint.x_sr] in Lj; rewrite length_map in Lj; exact Lj).
    split; [cbn [H1Joint.hxe hx msgs]; rewrite <- (H1Joint.same_reading u), length_map; exact Ls|].
    unfold H1Joint.swrites in *. destruct (RPair.upto_close_firstn (map (fun s => H1Joint.h_serve u (snd s)) (H1Joint.sreads u))) as (n & En).
    rewrite En in Lw |- *. rewrite (nth_error_firstn_lt _ _ _ Lw), nth_error_map.
    rewrite (nth_error_nth' _ ((0, 0), fv0) Ls).
    cbn [option_map H1Joint.hxe hx view]. rewrite <- (H1Joint.same_reading u).
    rewrite (nth_indep _ fv0 (snd (((0, 0), fv0) : (nat * nat) * fview))) by (rewrite length_map; exact Ls).
    rewrite map_nth. reflexivity.
  Qed.

  (** SDII-F60: on the joint run the views of [hxe] are the run's own
      objects: component 0 holds the views of the front end's writes, and
      read [j] of the back end is the view its reader gave for the span
      [x_sr] records, which is the span of write [j], with the same
      normal forms as write [j]. *)
  Theorem h1_views u (chk : nat -> nat -> fview -> Q -> Prop) : H1Joint.H1Exec u ->
    (forall i, i < msgs (H1Joint.hxe u chk) 0 -> view (H1Joint.hxe u chk) 0 i = wview (nth i (H1Joint.h_ws u) qw0)) /\
    forall j, j < msgs (H1Joint.hxe u chk) 1 ->
      nth j (H1Joint.x_sr (H1Joint.h1x u)) (0, 0) = fst (nth j (H1Joint.sreads u) ((0, 0), fv0)) /\
      view (H1Joint.hxe u chk) 1 j = snd (nth j (H1Joint.sreads u) ((0, 0), fv0)) /\
      nth j (H1Joint.x_sr (H1Joint.h1x u)) (0, 0) = nth j (H1Joint.x_cw (H1Joint.h1x u)) (0, 0) /\
      forall a, hnf a (view (H1Joint.hxe u chk) 1 j) = hnf a (view (H1Joint.hxe u chk) 0 j).
  Proof.
    intros X. split.
    - intros i L. cbn [H1Joint.hxe hx view msgs] in *. change fv0 with (wview qw0). apply map_nth.
    - intros j L. destruct (H1Joint.h1_transport u X) as (_ & (_ & _ & k & Lk & Er) & _).
      assert (Ls : j < length (H1Joint.sreads u)) by (cbn [H1Joint.hxe hx msgs] in L; rewrite <- (H1Joint.same_reading u), length_map in L; exact L).
      split; [|split; [|split]].
      + cbn [H1Joint.h1x H1Joint.x_sr]. change (0, 0) with (fst (((0, 0), fv0) : (nat * nat) * fview)) at 1. apply map_nth.
      + cbn [H1Joint.hxe hx view]. rewrite <- (H1Joint.same_reading u). change fv0 with (snd (((0, 0), fv0) : (nat * nat) * fview)) at 1. apply map_nth.
      + rewrite Er. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|].
        exfalso. assert (E := f_equal (@length _) Er). cbn [H1Joint.h1x H1Joint.x_sr] in E. rewrite length_map, length_firstn in E. lia.
      + intros a. exact (proj2 (twohop_r3sem _ _ _ g d rn chk (proj1 X) 0 j ltac:(cbn; lia) L) j eq_refl a).
  Qed.

  (** On every run only the policy part can fail. *)
  Theorem sh1_h1 u (chk : nat -> nat -> fview -> Q -> Prop) : H1Joint.H1Exec u ->
    (SH1 P Need Resp AllowK Must Deleg (H1Joint.h1x u) (H1Joint.hxe u chk) <->
     R3int P (H1Joint.hxe u chk) /\ R6c P (H1Joint.hxe u chk) Need Resp AllowK Must Deleg).
  Proof.
    intros X. split; [intros (_ & (_ & _ & I) & R & _); auto|]. intros (I & R).
    destruct (H1Joint.transport_integrity u X) as (A & B & R7).
    destruct (twohop_r3plus (H1Joint.h_q u) (H1Joint.h_fuel u) (H1Joint.h_ws u) g d rn chk (proj1 X) I) as (F & _).
    split; [split; assumption|]. split; [split; [exact F|split; [exact (twohop_r3sem _ _ _ g d rn chk (proj1 X))|exact I]]|].
    split; [exact R|]. split; [exact R7|exact (h1_bind u chk X)].
  Qed.
End H1.

(** ** SD302-SD304 on SD-II-D's [u0] *)
Section U0.
  Variable rn : bool -> nat -> Prop.
  Let Pp := H1Joint.P1 SFAuth.ga SFAuth.da rn.
  Let Nd (chk : nat -> nat -> fview -> bool -> Prop) := fun q m j => m = 1 /\ SFAuth.Ra q (view (H1Joint.hxe H1Joint.u0 chk) m j).

  (** SD302: a run with an obligation on a processed object and a response
      read by the front end and given to that request. *)
  Theorem sh1_u0 : let chk := H1Joint.chk_of H1Joint.u0 (fun _ q => negb q) in
    SH1 Pp (Nd chk) resp_front SFAuth.ga resp_front (fun _ _ _ => False) (H1Joint.h1x H1Joint.u0) (H1Joint.hxe H1Joint.u0 chk) /\
    Live Pp (H1Joint.hxe H1Joint.u0 chk) 1 0 /\ used (H1Joint.hxe H1Joint.u0 chk) 1 0 /\ Nd chk false 1 0 /\
    length (H1Joint.x_cr (H1Joint.h1x H1Joint.u0)) = 1 /\
    H1Joint.client (H1Joint.h1x H1Joint.u0) 0 = Some 0 /\ H1Joint.actual (H1Joint.h1x H1Joint.u0) 0 = Some 0.
  Proof.
    intros chk. split.
    - apply (proj2 (sh1_h1 SFAuth.ga SFAuth.da rn _ _ _ _ _ H1Joint.u0 chk H1Joint.u0_exec)). split.
      + exact (proj1 (proj2 (proj2 (proj2 (proj2 (SFAuth.auth_control rn)))))).
      + exact (u0_r6c rn).
    - split; [split; [cbn; lia|exact H1Joint.u0_reads]|]. split; [reflexivity|].
      split; [split; [reflexivity|split; [reflexivity|vm_compute; reflexivity]]|].
      split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  Qed.

  (** SD304: the same run with a front end that checks nothing fails
      [SH1], through [CheckDuty]; its transport and binding still hold. *)
  Theorem sh1_unchecked : let chk := H1Joint.chk_of H1Joint.u0 (fun _ _ => false) in
    ~ SH1 Pp (Nd chk) resp_front SFAuth.ga resp_front (fun _ _ _ => False) (H1Joint.h1x H1Joint.u0) (H1Joint.hxe H1Joint.u0 chk) /\
    ~ CheckDuty Pp (H1Joint.hxe H1Joint.u0 chk) (Nd chk) resp_front /\
    R3s Pp (H1Joint.hxe H1Joint.u0 chk) /\ RespCoverL Pp (H1Joint.hxe H1Joint.u0 chk) (Nd chk) resp_front /\
    AuthDel Pp (H1Joint.hxe H1Joint.u0 chk) (Nd chk) resp_front SFAuth.ga (fun _ _ _ => False) /\
    R1o (H1Joint.h1x H1Joint.u0) /\ H1Joint.R7j (H1Joint.h1x H1Joint.u0) /\ Bind Pp (H1Joint.h1x H1Joint.u0) (H1Joint.hxe H1Joint.u0 chk).
  Proof.
    intros chk.
    assert (D : ~ CheckDuty Pp (H1Joint.hxe H1Joint.u0 chk) (Nd chk) resp_front).
    { intros D. destruct (D 1 0 false ltac:(split; [cbn; lia|exact H1Joint.u0_reads]) eq_refl
        ltac:(split; [reflexivity|split; [reflexivity|vm_compute; reflexivity]]) 0 0) as (v & (_ & _ & _ & F)).
      - apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|exact H1Joint.u0_reads|reflexivity].
      - reflexivity.
      - discriminate F. }
    destruct (H1Joint.transport_integrity H1Joint.u0 H1Joint.u0_exec) as (A & B & R7).
    assert (I : R3int Pp (H1Joint.hxe H1Joint.u0 chk)) by (intros k i v q (_ & _ & _ & F); discriminate F).
    assert (Nu : forall q m j, Live Pp (H1Joint.hxe H1Joint.u0 chk) m j -> Nd chk q m j -> m = 1 /\ j = 0 /\ q = false).
    { intros q m j (_ & Lj) (-> & Rq & _). split; [reflexivity|]. split; [|exact Rq].
      change (j < length (back (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0))) in Lj.
      rewrite u0_len in Lj. lia. }
    split; [intros (_ & _ & (_ & D' & _) & _); exact (D D')|]. split; [exact D|].
    split.
    { destruct (twohop_r3plus (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0) SFAuth.ga SFAuth.da rn chk (proj1 H1Joint.u0_exec) I) as (F & _).
      split; [exact F|split; [exact (twohop_r3sem _ _ _ SFAuth.ga SFAuth.da rn chk (proj1 H1Joint.u0_exec))|exact I]]. }
    split.
    { intros m j q Lv _ N. destruct (Nu q m j Lv N) as (-> & -> & ->). exists 0, 0.
      split; [split; [cbn; lia|cbn; lia]|]. split; [|reflexivity].
      apply (anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|exact H1Joint.u0_reads|reflexivity]. }
    split.
    { intros m j q Lv _ N k i H Rk. destruct (Nu q m j Lv N) as (-> & -> & ->). left. unfold resp_front in Rk. subst k.
      vm_compute. reflexivity. }
    split; [split; assumption|]. split; [exact R7|exact (h1_bind SFAuth.ga SFAuth.da rn H1Joint.u0 chk H1Joint.u0_exec)].
  Qed.
End U0.
