(** * FS-I-B, FS15 and FS17: which reading of HTTP/1.1 is inside which

    - [zero_kept], [decide_make], [make_send] (FS17): of a server's own
      events, S₂ at the decision gives S₂ at the making of the response,
      and that gives S₂ at the sending.  What makes it so is that a server
      that gave up on a wait reads no more ([halted_in]), so octets that
      have come stay come;
    - [bare_made]: on a run of both ends, a server that keeps to H₂ ([Bare],
      a rule it can check by itself) keeps H₁ on the text, and so on what is
      sent.  So [HeadJoint] can be had from the server alone, though it can
      not be stated of the server alone ([FSApart.head_not_local]);
    - [idle_leb], [head_leb], [client_leb], [lvl_leb], [conf_mono]: the
      orders, and that a smaller reading has fewer runs, at both levels
      (FS15);
    - [conf_front]: what has happened so far in a conforming run conforms.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSRefuse TRStandard HSDInterp HSDZero HSDLate HSDH1 HSDWireSem FSHead FSLocal FSInterp.
Import ListNotations. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** A server that has given up reads no more *)
Lemma slocal_front d l l' : SLocal d (l ++ l') -> SLocal d l. Proof. apply every_front. Qed.
Lemma slocal_at d h1 e h2 : SLocal d (h1 ++ e :: h2) -> SLocal d h1 /\ SOccurs d e (sreplay h1) /\ sfacts e (sreplay h1).
Proof. intros H. change (e :: h2) with ([e] ++ h2) in H. rewrite app_assoc in H. apply slocal_front in H. apply every_snoc in H as (H & _ & O & F). auto. Qed.
Lemma halted_in d h l : SLocal d (h ++ l) -> s_mode (sreplay h) = Halted ->
  s_mode (sreplay (h ++ l)) = Halted /\ s_log (sreplay (h ++ l)) = s_log (sreplay h) /\ exists y, s_in (sreplay (h ++ l)) = s_in (sreplay h) ++ y.
Proof.
  intros S M. induction l as [|e l IH] using rev_ind; [rewrite app_nil_r; split; [exact M|split; [reflexivity|exists []; symmetry; apply app_nil_r]]|].
  rewrite app_assoc in *. apply every_snoc in S as (S & Se & O & F). destruct (IH S) as (Mh & Lg & y & Ey). rewrite sreplay_snoc.
  destruct e; try discriminate Se; cbn [sapply SOccurs s_mode s_log s_in] in *; try (split; [assumption|split; [assumption|eauto]]; fail);
    try (match goal with |- context [if ?b then _ else _] => destruct b end; eauto; fail); try (split; [reflexivity|split; [assumption|eauto]]; fail).
  - split; [exact Mh|split; [exact Lg|]]. exists (y ++ y0). rewrite Ey, app_assoc. reflexivity.
  - exfalso. destruct O as (_ & R & _). rewrite Mh in R. inversion R.
  - exfalso. destruct O as (_ & R & _). congruence.
  - destruct O as (_ & [(R & _)|(_ & -> & ->)]); [congruence|]. rewrite Nat.sub_diag. cbn [skipn]. eauto.
Qed.
(** An entry of the log was taken by an event. *)
Lemma taken_local d l j en : SLocal d l -> nth_error (s_log (sreplay l)) j = Some en -> exists h1 a z md b h2, l = h1 ++ XsTake j en a z md b :: h2.
Proof.
  intros S. induction l as [|e l IH] using rev_ind; [intros N; destruct j; discriminate N|]. apply every_snoc in S as (S & Se & _ & F). rewrite sreplay_snoc. intros N.
  destruct (nth_error (s_log (sreplay l)) j) as [en'|] eqn:N0.
  - assert (en' = en) as ->. { destruct e; cbn [sapply s_log] in N; try congruence. rewrite nth_error_app1 in N by (apply nth_error_Some; congruence). congruence. }
    destruct (IH S eq_refl) as (h1 & a & z & md & b & h2 & ->). exists h1, a, z, md, b, (h2 ++ [e]). rewrite <- app_assoc. reflexivity.
  - destruct e; cbn [sapply s_log] in N; try congruence. apply nth_error_None in N0. rewrite nth_error_app2 in N by exact N0.
    destruct (j - len (s_log (sreplay l))) as [|n] eqn:J; [|destruct n; discriminate N]. injection N as ->. destruct F as (-> & _). cbn [snd] in *.
    exists l, a, e, m, due, []. do 2 f_equal. f_equal. lia.
Qed.
Lemma log_app l l' j en : nth_error (s_log (sreplay l)) j = Some en -> nth_error (s_log (sreplay (l ++ l'))) j = Some en.
Proof.
  intros N. induction l' as [|e l' IH] using rev_ind; [rewrite app_nil_r; exact N|]. rewrite app_assoc, sreplay_snoc.
  destruct e; cbn [sapply s_log]; try exact IH. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact IH.
Qed.
Lemma idled_after d h1 j m a z md b : SLocal d (h1 ++ [XsTake j (Idled m) a z md b]) ->
  s_mode (sreplay (h1 ++ [XsTake j (Idled m) a z md b])) = Halted /\ s_in (sreplay (h1 ++ [XsTake j (Idled m) a z md b])) = s_in (sreplay h1).
Proof.
  intros S. apply every_snoc in S as (_ & _ & O & _). rewrite sreplay_snoc. destruct O as (_ & R & En). cbn [sapply s_mode s_in]. inversion En; subst. split; [reflexivity|].
  inversion R as [| | | |z0 a0 B M0 E1| | |]; subst; congruence.
Qed.
(** What is not there now was not there at the decision. *)
Theorem zero_kept d h j : SLocal d h -> Unheard h j -> Zero h j.
Proof.
  intros S ((m & N) & Z). destruct (taken_local _ _ _ _ S N) as (h1 & a & z & md & b & h2 & ->). exists h1, m, a, z, md, b, h2. split; [reflexivity|].
  change (XsTake j (Idled m) a z md b :: h2) with ([XsTake j (Idled m) a z md b] ++ h2) in *. rewrite app_assoc in *.
  destruct (idled_after _ _ _ _ _ _ _ _ (slocal_front _ _ _ S)) as (M & I). destruct (halted_in _ _ _ S M) as (_ & _ & y & E). rewrite E, I in Z. apply app_eq_nil in Z. tauto.
Qed.
Theorem decide_make d l : SLocal d l -> Every (IdleStep WDecide) l -> Every (IdleStep WMake) l.
Proof.
  intros S D n e N j gs w E U. refine (D n e N j gs w E (zero_kept d _ _ _ U)). rewrite <- (firstn_skipn n l) in S. exact (slocal_front _ _ _ S).
Qed.

(** ** From the making to the sending *)
(** A response made before the content of a request came in is for that
    request, or for one that was never taken. *)
Lemma early_place d h1 g cl h2 : SLocal d (h1 ++ XsEarly g cl :: h2) ->
  let s := sreplay (h1 ++ XsEarly g cl :: h2) in
  (len (s_log s) = ri_group g /\ ((exists q, s_mode s = Bodying q) \/ s_mode s = Halted)) \/ exists q, nth_error (s_log s) (ri_group g) = Some (Took q).
Proof.
  change (XsEarly g cl :: h2) with ([XsEarly g cl] ++ h2). rewrite app_assoc. induction h2 as [|e h2 IH] using rev_ind; intros S.
  - rewrite app_nil_r in *. apply every_snoc in S as (_ & _ & O & F). rewrite sreplay_snoc. cbn [sapply s_log s_mode]. left. destruct O as (_ & _ & _ & _ & q & k & Mq & _).
    unfold sfacts in F. cbn [xfacts snd] in F. destruct F as (_ & -> & Dn & _). split; [symmetry; exact Dn|]. destruct cl; [now right|left; eauto].
  - rewrite app_assoc in *. pose proof S as S'. apply every_snoc in S as (S & Se & O & F). rewrite sreplay_snoc. destruct (IH S) as [(L & M)|(q & N)].
    2: { right. exists q. pose proof (log_app _ [e] _ _ N) as X. rewrite sreplay_snoc in X. exact X. }
    destruct e; try discriminate Se; cbn [sapply SOccurs s_mode s_log] in *; try (left; split; [exact L|exact M]; fail); try (left; split; [exact L|now right]; fail).
    + destruct O as (_ & R & _). destruct M as [(q & M)|M]; rewrite M in R; inversion R; subst. right. eexists. rewrite nth_error_app2, L, Nat.sub_diag by lia. reflexivity.
    + destruct O as (_ & R & _). destruct M as [(q0 & M)|M]; congruence.
    + left. split; [exact L|right]. destruct O as (_ & [(R & _)|(_ & _ & ->)]); [destruct M as [(q0 & M)|M]; congruence|reflexivity].
    + left. split; [exact L|]. match goal with |- context [if ?b then _ else _] => destruct b end; [now right|exact M].
    + left. split; [exact L|]. match goal with |- context [if ?b then _ else _] => destruct b end; [now right|exact M].
Qed.
Lemma answers_group s i gs g : Answers s i gs -> In g gs -> ri_group g = i.
Proof. intros (_ & _ & E & _) I. rewrite E in I. exact (insts_group _ _ _ _ _ _ I). Qed.
Lemma idled_no_switch m ws w : ~ Replied (Idled m) ws w CTunnel.
Proof.
  intros (r & d & -> & St & W). inversion W as [r0 u k U In_ Up|r0 u C|r0 u k0 ws w0 d0 k U In_ Cl W0]; subst.
  - pose proof (proj2 (U false) []) as R. inversion R; subst. cbn [rsp_status] in *.
    match goal with K : conn_ok ?c _ _ CTunnel |- _ => assert (c = CTunnel) as -> by (destruct c; cbn in K; intuition congruence) end.
    match goal with X : RBody _ _ _ _ _ _ _ _ _ _ CTunnel |- _ => inversion X; subst end; try congruence; repeat match goal with X : (if ?b then CClose else CKeep) = CTunnel |- _ => destruct b; discriminate X | X : CTunnel = (if ?b then CClose else CKeep) |- _ => destruct b; discriminate X end.
    all: match goal with X : tunnel _ 408 = true |- _ => unfold tunnel in X; cbn in X; rewrite ?andb_false_r in X; discriminate X end.
  - inversion W0.
Qed.
Theorem make_send d l : SLocal d l -> Every (IdleStep WMake) l -> Every (IdleStep WSend) l.
Proof.
  intros S Mk n e N v g -> (Ig & _) U. assert (Sh : SLocal d (firstn n l)) by (rewrite <- (firstn_skipn n l) in S; exact (slocal_front _ _ _ S)).
  assert (Mh : Every (IdleStep WMake) (firstn n l)) by (rewrite <- (firstn_skipn n l) in Mk; exact (every_front _ _ _ Mk)).
  set (h := firstn n l) in *. clearbody h. clear N Mk S. pose proof U as ((m & Lg) & Z). destruct (zero_kept _ _ _ Sh U) as (h0 & m0 & a0 & z0 & md0 & b0 & h3 & Eh & _).
  unfold gens in Ig. apply in_flat_map in Ig as (e0 & I0 & Ig). apply in_split in I0 as (h1 & h2 & ->). destruct (slocal_at _ _ _ _ Sh) as (S1 & O & F).
  (* the entry was in the log when the response was made, and nothing had come *)
  assert (Main : forall en, nth_error (s_log (sreplay h1)) (ri_group g) = Some en -> Unheard h1 (ri_group g)).
  { intros en N1. pose proof (log_app _ (e0 :: h2) _ _ N1) as N2. rewrite Lg in N2. injection N2 as <-. split; [eauto|].
    destruct (taken_local _ _ _ _ S1 N1) as (k1 & a & z & md & b & k2 & ->). change (XsTake (ri_group g) (Idled m) a z md b :: k2) with ([XsTake (ri_group g) (Idled m) a z md b] ++ k2) in *.
    rewrite app_assoc in S1. rewrite app_assoc in Sh. destruct (idled_after _ _ _ _ _ _ _ _ (slocal_front _ _ _ S1)) as (M & _). destruct (halted_in _ _ _ S1 M) as (M1 & _).
    destruct (halted_in _ _ _ Sh M1) as (_ & _ & y & E). rewrite app_assoc in Z. rewrite E in Z. rewrite app_assoc. apply app_eq_nil in Z. tauto. }
  assert (At : nth_error (h1 ++ e0 :: h2) (len h1) = Some e0) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct e0 as [| | | | | | | | | | | | | | |i gs cl|i gs|g0 cl| | |]; try contradiction Ig; cbn [ev_gens] in Ig; unfold sfacts in F; cbn [xfacts snd] in F.
  - rewrite (answers_group _ _ _ _ F Ig) in *. destruct F as (_ & _ & _ & en & N1 & _). pose proof (Mh _ _ At i gs cl eq_refl) as X. rewrite firstn_app, Nat.sub_diag, firstn_all in X. cbn in X. rewrite app_nil_r in X. exact (X (Main _ N1)).
  - rewrite (answers_group _ _ _ _ F Ig) in *. pose proof F as (_ & Ei & _ & en & N1 & _). pose proof (Main _ N1) as ((m1 & N2) & _). destruct O as (_ & _ & a & N3 & _ & Rp & _). rewrite Ei in N2. rewrite N2 in N3. injection N3 as <-. exact (idled_no_switch _ _ _ Rp).
  - destruct Ig as [->|[]]. pose proof (early_place _ _ _ _ _ Sh) as X. cbv zeta in X. destruct X as [(L & _)|(q & N3)]; [|congruence].
    assert (X : nth_error (s_log (sreplay (h1 ++ XsEarly g cl :: h2))) (ri_group g) <> None) by congruence. apply nth_error_Some in X. lia.
Qed.

(** ** H₂ gives H₁ *)
Lemma gens_sevs t : gens (sevs t) = gens t.
Proof. unfold gens, sevs. induction t as [|e t IH]; [reflexivity|]. cbn [filter flat_map]. destruct (server_ev e) eqn:E; cbn [flat_map]; rewrite IH; [reflexivity|]. destruct e; try discriminate E; reflexivity. Qed.
Lemma cut_head g ws us n : Cut s_HEAD ws us -> nth_error ws n = Some (ri_rsp g) -> nth_error us n = Some (ri_text g) -> WireHead g.
Proof. intros C N1 N2. destruct (cut_in _ _ _ _ _ _ C N1 N2) as [(h & U)|U]; [exact (wire_keeps_head _ _ U)|destruct (head_close_none _ _ _ U)]. Qed.
(** What a refusal was framed for, where the octets fix the method: the
    method of the client's request at that place. *)
Lemma fixed_is c d t h1 j st m a z md b h2 q : XRun c d t (replay t) -> t = h1 ++ XsTake j (Refused st m) a z md b :: h2 -> nth_error (c_sent (fst (replay t))) j = Some q ->
  MethodFixed (s_in (snd (replay h1))) m -> m = req_method q.
Proof.
  intros X E Q (_ & Fx). assert (N : nth_error t (len h1) = Some (XsTake j (Refused st m) a z md b)) by (rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (F1 : firstn (len h1) t = h1) by (rewrite E, firstn_app, Nat.sub_diag, firstn_all; cbn; apply app_nil_r).
  destruct (run_before _ _ _ _ _ _ X N) as (_ & S1). rewrite F1 in S1.
  assert (Md : s_mode (snd (replay h1)) = Reading). { destruct S1 as (O & _). unfold Occurs in O. cbn [server_ev SOccurs snd] in O. destruct O as ((_ & R & _) & _). inversion R; subst; congruence. }
  destruct (take_parts _ _ _ _ _ _ _ _ _ _ _ X N ltac:(rewrite F1; exact Md)) as (J & _ & El & Ej & _). rewrite F1 in El, Ej.
  (* the client's octets at that place, in the whole run *)
  pose proof (xrun_jrun _ _ _ _ X) as Jt. destruct (replay t) as [k s] eqn:Rt. cbn [fst] in Q.
  assert (Nj : nth_error (s_log s) j = Some (Refused st m)).
  { replace s with (snd (replay t)) by (rewrite Rt; reflexivity). rewrite E. change (XsTake j (Refused st m) a z md b :: h2) with ([XsTake j (Refused st m) a z md b] ++ h2). rewrite app_assoc. apply log_grows. rewrite replay_snoc. cbn [xapply snd]. unfold xapply. cbn [snd sapply s_log]. rewrite Ej, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct (conn_ends _ _ _ _ Jt) as (R1 & _ & (w & Bo) & _). pose proof (client_texts _ _ R1) as Tk.
  assert (Pre : exists y, s_all s = s_all (snd (replay h1)) ++ y).
  { replace s with (snd (replay t)) by (rewrite Rt; reflexivity). rewrite E, !all_arrived, map_app, concat_app. eauto. }
  destruct Pre as (y & Ey). destruct (conn_split _ _ _ _ _ _ Jt Nj) as (u1 & y1 & E1 & T1 & Q1 & _). destruct (texts_nth _ _ _ _ Tk Q) as (u2 & ui & rest & cl & E2 & T2 & Ui).
  assert (Ql : Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (s_log (snd (replay h1))) Reading (s_in (snd (replay h1)) ++ y)).
  { rewrite Ey. pose proof (server_log _ _ (run_server _ _ _ (proj1 (run_before _ _ _ _ _ _ X N)))) as Q0. rewrite F1, Md in Q0. exact (sequence_more _ _ _ _ _ _ _ y Q0). }
  assert (Lj : len (firstn j (s_log s)) = len (s_log (snd (replay h1)))) by (rewrite length_firstn, Nat.min_l; [exact Ej|apply Nat.lt_le_incl, nth_error_Some; congruence]).
  pose proof (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ Q1 Ql Lj) as ->.
  assert (Eq : u1 ++ (s_in (snd (replay h1)) ++ y ++ w ++ c_left k) = u2 ++ (ui ++ rest)) by (rewrite <- E2, Bo, E1, <- !app_assoc; reflexivity).
  pose proof (texts_unique _ _ _ _ _ T1 T2 Eq) as <-. apply app_inv_head in Eq.
  pose proof (proj2 (octets_strict lenient_req _ _ _ Ui) rest) as Rq. cbv beta in Rq. rewrite <- Eq in Rq. inversion Rq as [x0 m0 t0 maj minor fs x1 b0 tr x2 forced cl' Hh]; subst. destruct (Head_start _ _ _ _ _ Hh) as (x3 & Rs). cbn [req_method].
  symmetry. exact (Fx _ _ _ _ _ Rs).
Qed.
Theorem bare_made c d t : XRun c d t (replay t) -> Bare (sevs t) -> H1wire t.
Proof.
  intros X Ba g q I N M. pose proof I as I0. destruct (replay t) as [k s] eqn:Rt. cbn [fst] in N.
  destruct (proj1 (HFXInst.gens_place _ _ _ _ _ X) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ X) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  destruct (nth_error (s_log s) (ri_group g)) as [en|] eqn:Nl.
  2: { destruct (B eq_refl) as (q0 & Q0 & ->). rewrite N in Q0. injection Q0 as <-. rewrite M in C. exact (cut_head _ _ _ _ C N1 N2). }
  assert (Es : s = sreplay (sevs t)) by (rewrite <- replay_server, Rt; reflexivity). pose proof (run_ends_of _ _ _ _ X) as (_ & Sl & _). pose proof Nl as Nl0. rewrite Es in Nl0.
  destruct (taken_local _ _ _ _ Sl Nl0) as (h1 & a & z & md & b & h2 & Et). pose proof (Ba g h1 en a z md b h2 ltac:(rewrite gens_sevs; exact I0) Et) as Bg.
  destruct en as [q'|st f|f]; [|destruct Bg as [Fx|Wh]; [|exact Wh]|exact Bg].
  - pose proof (A _ eq_refl) as ->. destruct (conn_requests _ _ _ _ _ _ (xrun_jrun _ _ _ _ X) Nl) as (q0 & Q0 & (Em & _) & _). rewrite N in Q0. injection Q0 as <-. cbn [amethod] in C. rewrite <- Em, M in C. exact (cut_head _ _ _ _ C N1 N2).
  - pose proof (A _ eq_refl) as ->. destruct (part_split _ _ _ _ _ Et) as (t1 & t2 & Et' & E1 & _). rewrite <- Rt in X.
    pose proof (fixed_is _ _ _ _ _ _ _ _ _ _ _ _ q X Et' ltac:(rewrite Rt; exact N) ltac:(rewrite replay_server; unfold sevs; rewrite E1; exact Fx)) as ->. cbn [amethod] in C. rewrite M in C. exact (cut_head _ _ _ _ C N1 N2).
Qed.

(** ** The orders *)
Definition idle_leb (z z' : idle) : bool := match z, z' with _, WAny | WDecide, _ | WFirst, WFirst | WMake, WMake | WMake, WSend | WSend, WSend => true | _, _ => false end.
Definition head_leb (h h' : headr) : bool := match h, h' with HBare, _ | _, HKnown | HMade, HMade | HMade, HSent | HSent, HSent => true | _, _ => false end.
Definition client_leb (x x' : creading) : bool := match x, x' with CRefuses, _ | _, CFiles => true | _, _ => false end.
Definition lvl_leb (L L' : lvl) : bool := match L, L' with LShould, _ | _, LMust => true | _, _ => false end.
Definition conf_le Ls Lc si ci Ls' Lc' si' ci' : bool :=
  lvl_leb Ls Ls' && lvl_leb Lc Lc' && idle_leb (idle_of si) (idle_of si') && head_leb (head_of si) (head_of si') && client_leb ci ci'.
Theorem idle_mono d z z' l : idle_leb z z' = true -> SLocal d l -> Every (IdleStep z) l -> Every (IdleStep z') l.
Proof.
  intros Le S H. assert (Any : Every (IdleStep WAny) l) by (intros n e _; exact I).
  destruct z, z'; try discriminate Le; try exact H; try exact Any.
  - revert H. apply every_mono. intros h e H j gs w E Z. destruct (H j gs w E Z).
  - exact (decide_make _ _ S H).
  - exact (make_send _ _ S (decide_make _ _ S H)).
  - exact (make_send _ _ S H).
Qed.
Theorem head_mono c d h h' t : head_leb h h' = true -> XRun c d t (replay t) -> HeadLocal h (sevs t) /\ HeadJoint h t -> HeadLocal h' (sevs t) /\ HeadJoint h' t.
Proof.
  intros Le X (A & B). destruct h, h'; try discriminate Le; cbn [HeadLocal HeadJoint] in *; split; auto; try exact I.
  - exact (wire_sent _ B).
  - exact (wire_sent _ (bare_made _ _ _ X A)).
  - exact (bare_made _ _ _ X A).
Qed.
Theorem conf_mono Ls Lc si ci Ls' Lc' si' ci' c d t : conf_le Ls Lc si ci Ls' Lc' si' ci' = true -> Conf Ls Lc si ci c d t -> Conf Ls' Lc' si' ci' c d t.
Proof.
  unfold conf_le. rewrite !andb_true_iff. intros ((((A & B) & Z) & H) & K) C. pose proof (conf_run _ _ _ _ _ _ _ C) as X. destruct C as ((C1 & C2 & C3) & (S1 & S2 & S3 & S4 & S5 & S6) & N & J).
  destruct (head_mono _ _ _ _ _ H X (conj S6 J)) as (S6' & J'). split; [split; [|split; [exact C2|]]|split; [|split; [exact N|exact J']]].
  - intros E. apply C1. rewrite E in B. destruct Lc; [discriminate B|reflexivity].
  - destruct ci'; [intros n e _; exact I|]. destruct ci; [discriminate K|exact C3].
  - split; [exact S1|split; [|split; [exact S3|split; [exact S4|split; [exact (idle_mono _ _ _ _ Z S3 S5)|exact S6']]]]]. intros E. apply S2. rewrite E in A. destruct Ls; [discriminate A|reflexivity].
Qed.

(** ** What has happened so far *)
Lemma sent_app t t' i q : nth_error (c_sent (fst (replay t))) i = Some q -> nth_error (c_sent (fst (replay (t ++ t')))) i = Some q.
Proof.
  intros N. induction t' as [|e t' IH] using rev_ind; [rewrite app_nil_r; exact N|]. rewrite app_assoc, replay_snoc.
  destruct e; cbn; try exact IH. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact IH.
Qed.
Lemma gens_app t t' : gens (t ++ t') = gens t ++ gens t'. Proof. apply flat_map_app. Qed.
Theorem conf_front Ls Lc si ci c d t t' : Conf Ls Lc si ci c d (t ++ t') -> Conf Ls Lc si ci c d t.
Proof.
  intros ((C1 & C2 & C3) & (S1 & S2 & S3 & S4 & S5 & S6) & N & J). rewrite kevs_app in *. rewrite sevs_app in *.
  split; [split; [exact C1|split; [exact (every_front _ _ _ C2)|exact (every_front _ _ _ C3)]]|]. split; [|split; [exact (every_front _ _ _ N)|]].
  - split; [exact S1|split; [exact S2|split; [exact (every_front _ _ _ S3)|split; [exact (every_front _ _ _ S4)|split; [exact (every_front _ _ _ S5)|]]]]].
    destruct (head_of si); try exact I. intros g h1 en a z md b h2 I0 E. apply (S6 g h1 en a z md b (h2 ++ sevs t')); [rewrite gens_app; apply in_or_app; now left|rewrite E, <- app_assoc; reflexivity].
  - destruct (head_of si); try exact I; intros g q I0 Q M; pose proof (J g q ltac:(rewrite gens_app; apply in_or_app; now left) (sent_app _ _ _ _ Q) M) as Jg; [|exact Jg].
    destruct Jg as (h & x & E & R & D). exists h, x. split; [exact E|split; [exact R|]]. destruct D as [D|D]; [now left|right]. unfold outs in *. rewrite flat_map_app, length_app in D. lia.
Qed.
