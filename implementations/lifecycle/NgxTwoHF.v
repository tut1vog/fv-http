(** * IV271-IV278: two requests on one nginx connection, as a run of HF's server

    HF's server ([HFServerConn.SRun]) takes octets as they arrive
    ([W_arrive]) and one request at a time ([W_take]).  Here an execution of
    [NgxTwo.TwoExec] is followed by such a run, state by state.

    - [hf_at] (IV271): the HF state of a state of nginx, given which request
      it is at and what was taken before.  HF takes a request in one step
      ([W_take]), so until then its input holds all octets received since
      the request's start, also those that nginx's parser has been through;
    - [hf_star] (IV272): every step of nginx is an arrival, of no octets if
      it reads nothing;
    - [hf_take] (IV273, IV276): the end of a request is one [W_take];
    - [persists_goes_on] (IV275): under [ReqPersists] the reading that HF has
      of [ser q] is one after which it may go on ([HFSeq.MayGoOn]).  Both
      halves come from the one premise;
    - [TwoTaken]: the run.  [tt_take1] (IV274) says that after the first
      request HF's state is the one of the entry of nginx's second;
    - [ngx_two_taken] (IV277): it exists for every given execution that is
      [Continuous], if the first request persists;
    - [taken_requests] (IV278): what HF took, what nginx has, and where;
    - [persist_needed], [ngx_two_taken_iff]: no HF server takes anything
      behind a request that does not persist, so the condition is exact;
    - [taken_only]: a run of HF's server to which no more than these two
      requests has arrived has taken nothing else.  It need not have taken
      anything.

    HF's server is an origin server here ([k_proxy] is false); its limits,
    its level and the rest are arbitrary.  The run answers nothing: there is
    no evidence yet of what nginx sends.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Mono H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import HFContext HFOctets HFServerRead HFPersist HFSeq HFServerConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import NgxLife LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo ConnHS NgxTwoHS.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The state (IV271) *)

(** [log]: taken before; [base]: their octets; [K]: what lies before the
    request in nginx's buffer. *)
Definition hf_at (log : list entry) (base : bytes) (K : list Z) (s : cst) : sconn :=
  let x := dec (skipn (length K) (got (c_ph s))) in mkSconn (base ++ x) x EOpen log Reading false 0 [] [] [] WOpen [].

Lemma dec_app a b : dec (a ++ b) = dec a ++ dec b.
Proof. exact (map_app _ a b). Qed.
Lemma dec_enc x : dec (enc x) = x.
Proof. exact (NgxHF.D.bs_zs x). Qed.
Lemma enc_app a b : enc (a ++ b) = enc a ++ enc b.
Proof. exact (map_app _ a b). Qed.
Lemma enc_length a : length (enc a) = length a.
Proof. exact (length_map _ a). Qed.
Lemma skip_all {A} (a b : list A) : skipn (length a) (a ++ b) = b.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Section Sim.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).
  Variable d : scfg.

  (** ** Octets arrive (IV272) *)
  Lemma hf_step log base K s s' a : got (c_ph s) = K ++ a -> CStep C V Call Disp PCall KR s s' -> SStep d (hf_at log base K s) (hf_at log base K s').
  Proof.
    intros E X. destruct (step_reads _ _ _ _ _ _ _ _ X) as (y & Ey & _). unfold hf_at. rewrite Ey, E, <- app_assoc, !skip_all, dec_app. cbv zeta.
    rewrite app_assoc. exact (W_arrive d (mkSconn (base ++ dec a) (dec a) EOpen log Reading false 0 [] [] [] WOpen []) (dec y) eq_refl ltac:(discriminate)).
  Qed.
  Lemma hf_star log base K s s' a : got (c_ph s) = K ++ a -> Star s s' -> SRun d (hf_at log base K s) (hf_at log base K s').
  Proof.
    intros E St. revert a E. induction St as [s|s s1 s2 X _ IH]; intros a E; [apply SR_here|].
    destruct (step_reads _ _ _ _ _ _ _ _ X) as (y & Ey & _).
    exact (srun_trans _ _ _ _ (SR_step _ _ _ _ (SR_here _ _) (hf_step _ _ _ _ _ _ E X)) (IH (a ++ y) ltac:(rewrite Ey, E, app_assoc; reflexivity))).
  Qed.

  (** ** One request is taken (IV273, IV275) *)
  Lemma ser_read q y : ser_ok q = true -> Req lenient_req (ser q ++ y) q y (negb (persistent 1 (req_fields q))).
  Proof. intros O. exact (Req_mono strict lenient_req (profile_le_strict lenient_req) _ _ _ _ (ser_roundtrip q y O)). Qed.
  Lemma ser_minor q : ser_ok q = true -> snd (req_version q) = 1%nat.
  Proof. unfold ser_ok. intros O. repeat (apply andb_true_iff in O as [O ?]). apply Nat.eqb_eq. assumption. Qed.
  Lemma persists_iff_ser q : ser_ok q = true -> ReqPersists false q <-> persistent 1 (req_fields q) = true.
  Proof. intros O. unfold ReqPersists. rewrite (ser_minor q O), persists_iff. tauto. Qed.
  Theorem persists_goes_on q y : ser_ok q = true -> ReqPersists false q -> exists c, Req lenient_req (ser q ++ y) q y c /\ MayGoOn false q c.
  Proof.
    intros O P. eexists. split; [exact (ser_read q y O)|]. split; [|exact P]. apply (persists_iff_ser q O) in P. rewrite P. reflexivity.
  Qed.

  (** After the request: it reads on if it persists. *)
  Definition took (log : list entry) (base : bytes) (q : request) (y : bytes) : sconn :=
    let on := persistent 1 (req_fields q) in
    mkSconn (base ++ ser q ++ y) y EOpen (log ++ [Took q]) (if on then Reading else Halted) (negb on) 0 [] [] [] WOpen [].
  Lemma hf_take log base K s q y : k_proxy d = false -> ser_ok q = true -> dec (skipn (length K) (got (c_ph s))) = ser q ++ y ->
    SStep d (hf_at log base K s) (took log base q y).
  Proof.
    intros Px O E. unfold hf_at, took. rewrite E. cbv zeta. set (s0 := mkSconn (base ++ ser q ++ y) (ser q ++ y) EOpen log Reading false 0 [] [] [] WOpen []).
    refine (W_take d s0 (Took q) (if persistent 1 (req_fields q) then Reading else Halted) y (negb (persistent 1 (req_fields q))) eq_refl _ _); rewrite ?Px; subst s0; cbn [s_mode s_in s_end].
    - apply (R1_take _ _ _ q y _ _ _ (ser_read q y O)). destruct (persistent 1 (req_fields q)) eqn:P; [right; split; [reflexivity|]|left; reflexivity].
      split; [reflexivity|apply (persists_iff_ser q O); exact P].
    - apply E_took; [rewrite ?Px, (persists_iff_ser q O)|]; destruct (persistent 1 (req_fields q)); cbn [negb]; congruence.
  Qed.
End Sim.

(** ** The run (IV277) *)
Local Abbreviation start1 e := (start_in (e_k0 e) (e_w1 e) (e_q1 e)).
Local Abbreviation start2 e := (start_in (e_k e) (e_r e) (e_q2 e)).
(** HF's state while nginx reads the first request, and the second. *)
Definition hf1 (e : exec) : cst -> sconn := hf_at [] [] (e_k0 e).
Definition hf2 (q1 : request) (e : exec) : cst -> sconn := hf_at [Took q1] (ser q1) (e_k e).

Section Run.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** [h]: HF's state behind both requests.  [tt_first], [tt_second]: the HF
      run goes through the state of every state on nginx's way. *)
  Record TwoTaken (d : scfg) (q1 q2 : request) (later : list bytes) (e : exec) (h : sconn) : Prop := mkTwoTaken {
    tt_first : forall s, Star (start1 e) s -> Star s (e_s1 e) -> SRun d sfresh (hf1 e s) /\ SRun d (hf1 e s) (hf1 e (e_s1 e));
    tt_take1 : SStep d (hf1 e (e_s1 e)) (hf2 q1 e (start2 e));
    tt_second : forall s, Star (start2 e) s -> Star s (e_s2 e) -> SRun d (hf2 q1 e (start2 e)) (hf2 q1 e s) /\ SRun d (hf2 q1 e s) (hf2 q1 e (e_s2 e));
    tt_take2 : SStep d (hf2 q1 e (e_s2 e)) h;
    tt_log : s_log h = [Took q1; Took q2];
    tt_rest1 : forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> s_in (hf2 q1 e (start2 e)) = dec (skipn (Z.to_nat p) W);
    tt_rest2 : forall W p o, c_ph (e_s2 e) = PEnd (EAcc W p o) -> s_in h = dec (skipn (Z.to_nat p) W);
    tt_all : s_all h = ser q1 ++ ser q2 ++ s_in h;
    tt_stream : exists z, xs (ser q1 :: ser q2 :: later) = s_all h ++ z;
    tt_mode : s_mode h = if persistent 1 (req_fields q2) then Reading else Halted;
    tt_quiet : s_said h = [] /\ s_out h = [] /\ s_end h = EOpen }.

  Theorem taken_run d q1 q2 later e h : Star (start1 e) (e_s1 e) -> Star (start2 e) (e_s2 e) -> TwoTaken d q1 q2 later e h -> SRun d sfresh h.
  Proof.
    intros S1 S2 T. destruct (tt_first _ _ _ _ _ _ T _ (CS0 _ _ _ _ _ _ _) S1) as [A B]. destruct (tt_second _ _ _ _ _ _ T _ (CS0 _ _ _ _ _ _ _) S2) as [_ D].
    pose proof (SR_step _ _ _ _ (srun_trans _ _ _ _ A B) (tt_take1 _ _ _ _ _ _ T)) as R. exact (SR_step _ _ _ _ (srun_trans _ _ _ _ R D) (tt_take2 _ _ _ _ _ _ T)).
  Qed.

  Lemma end_inside K r q s W p o : Q.Fresh q -> Star (start_in K r q) s -> c_ph s = PEnd (EAcc W p o) -> (Z.to_nat p <= length W)%nat.
  Proof.
    intros F St E. destruct (entry_refines K _ _ _ _ _ _ _ _ _ F St) as (t & St2 & R). pose proof (sr_ph _ _ _ R) as Ph. rewrite E in Ph.
    destruct (c_ph t) as [| | | | | | |et] eqn:Et; try contradiction Ph. cbn [prel] in Ph. destruct et as [| | | | | | |W' p' o'|]; try discriminate Ph. injection Ph as -> -> _.
    destruct (NgxLife.accept_parts C V Call Disp PCall KR W' t W' p' o' ltac:(exists r, q; split; [exact F|]; split; [exact St2|]; exists []; rewrite Et, app_nil_r; reflexivity) Et)
      as (hd & bd & lat & z & EW1 & _ & _ & Pp & Lp & _).
    apply (f_equal (@length Z)) in EW1. rewrite !length_app in EW1. unfold PL.blen in *. rewrite length_app in Lp. rewrite length_app. lia.
  Qed.
End Run.

(** Of the octets [a ++ b], [X] has arrived, and [a] is in it. *)
Lemma cut_front (a b : bytes) X z : enc (a ++ b) = X ++ z -> (length a <= length X)%nat -> dec X = a ++ dec (skipn (length a) X).
Proof.
  intros E L. rewrite <- (firstn_skipn (length a) X) at 1. rewrite dec_app. f_equal. apply (f_equal (firstn (length a))) in E.
  rewrite (firstn_app _ X), (proj2 (Nat.sub_0_le _ _) L), firstn_O, app_nil_r in E. rewrite <- E, enc_app, <- (enc_length a).
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. apply dec_enc.
Qed.

Theorem ngx_two_taken
    (IR : SI.req_init -> Prop) (IRm : forall i, IR i -> i = SI.new_request)
    (BR : SE.kept -> Prop) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x)
    on V Call Disp PCall KR (CS : Calls on V Call Disp PCall ST.TargetP KR)
    q1 q2 later (O1 : ser_ok q1 = true) (O2 : ser_ok q2 = true) (Sh : NgxHF.Short (xs (ser q1 :: ser q2 :: later)))
    d (Px : k_proxy d = false) e x :
  TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (ser q1 :: ser q2 :: later))) e -> TwoRepr IR BR x e -> Continuous e ->
  ReqPersists false q1 -> exists h, SRun d sfresh h /\ TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h.
Proof.
  intros T R G P. pose proof (ngx_two_requests_continuous IR IRm BR BRm BRi _ _ _ _ _ _ CS false q1 q2 later O1 O2 Sh e x T R G) as [Cf Rs (W1 & y & z & G1 & G2 & Ew) _].
  destruct T as [Hd _ Bo (Wa & p1 & o1 & E1) _ Nx (Wb & p2 & o2 & E2) _ _]. destruct R as [(i & Ii & Ri) B _ _ _ Rn].
  assert (F1 : Q.Fresh (e_q1 e)) by (apply init_fresh; rewrite <- (IRm _ Ii); exact Ri).
  assert (F2 : Q.Fresh (e_q2 e)) by (apply init_fresh; rewrite <- (proj2 (proj2 (BRm x B))); exact Rn).
  pose proof (cstar_trans _ _ _ _ _ _ _ _ _ Hd Bo) as S1.
  pose proof (end_inside _ _ _ _ _ _ _ _ _ _ _ _ _ F1 S1 E1) as L1. pose proof (end_inside _ _ _ _ _ _ _ _ _ _ _ _ _ F2 Nx E2) as L2.
  rewrite (tc_end1 _ _ _ _ _ Cf _ _ _ E1) in L1. rewrite (tc_end2 _ _ _ _ _ Cf _ _ _ E2) in L2.
  pose proof (Rs _ _ _ E1) as Er. rewrite (tc_end1 _ _ _ _ _ Cf _ _ _ E1) in Er.
  pose proof G1 as G1'. pose proof G2 as G2'. rewrite E1 in G1'. rewrite E2 in G2'. cbn [got] in G1', G2'. subst Wa Wb.
  rewrite skip_front in Er. rewrite !length_app in L1, L2.
  assert (L1' : (length (ser q1) <= length W1)%nat) by lia.
  (* the octets of the two requests, as they arrived *)
  assert (D1 : dec W1 = ser q1 ++ dec (e_r e)) by (rewrite Er; exact (cut_front (ser q1) _ W1 _ Ew ltac:(lia))).
  assert (Ew2 : enc (ser q2 ++ xs later) = (e_r e ++ y) ++ z).
  { change (xs (ser q1 :: ser q2 :: later)) with (ser q1 ++ ser q2 ++ xs later) in Ew. rewrite enc_app in Ew.
    apply (f_equal (skipn (length (ser q1)))) in Ew. rewrite <- (enc_length (ser q1)), skip_all, enc_length in Ew.
    rewrite Ew, skipn_app, (proj2 (Nat.sub_0_le _ _) L1'), <- Er, <- app_assoc. reflexivity. }
  assert (L2' : (length (ser q2) <= length (e_r e ++ y))%nat) by lia.
  pose proof (cut_front (ser q2) _ (e_r e ++ y) _ Ew2 L2') as D2. set (rest := dec (skipn (length (ser q2)) (e_r e ++ y))) in *.
  assert (P1 : persistent 1 (req_fields q1) = true) by (apply (persists_iff_ser q1 O1); exact P).
  assert (A1 : dec (skipn (length (e_k0 e)) (got (c_ph (e_s1 e)))) = ser q1 ++ dec (e_r e)) by (rewrite G1, skip_all; exact D1).
  assert (A2 : dec (skipn (length (e_k e)) (got (c_ph (e_s2 e)))) = ser q2 ++ rest) by (rewrite G2, skip_all; exact D2).
  assert (Go : got (c_ph (start2 e)) = e_k e ++ e_r e) by reflexivity.
  (* the state behind the first request is that of the second's entry *)
  assert (Eq : took [] [] q1 (dec (e_r e)) = hf2 q1 e (start2 e)).
  { unfold took, hf2, hf_at. rewrite Go, skip_all, P1. reflexivity. }
  set (h := took [Took q1] (ser q1) q2 rest). exists h.
  assert (Tk : TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h).
  { constructor.
    - intros s St Sr. destruct (star_reads _ _ _ _ _ _ _ _ St) as (a & Ga). change (got (c_ph s) = (e_k0 e ++ e_w1 e) ++ a) in Ga. rewrite <- app_assoc in Ga.
      split; [|exact (hf_star _ _ _ _ _ _ d _ _ _ _ _ _ Ga Sr)].
      refine (SR_step _ _ _ _ (SR_here _ _) _). unfold hf1, hf_at. rewrite Ga, skip_all. exact (W_arrive d sfresh (dec (e_w1 e ++ a)) eq_refl ltac:(discriminate)).
    - rewrite <- Eq. exact (hf_take d [] [] (e_k0 e) _ q1 _ Px O1 A1).
    - intros s St Sr. destruct (star_reads _ _ _ _ _ _ _ _ St) as (a & Ga). rewrite Go, <- app_assoc in Ga.
      split; [exact (hf_star _ _ _ _ _ _ d _ _ _ _ _ _ Go St)|exact (hf_star _ _ _ _ _ _ d _ _ _ _ _ _ Ga Sr)].
    - exact (hf_take d [Took q1] (ser q1) (e_k e) _ q2 _ Px O2 A2).
    - reflexivity.
    - intros W p o E. rewrite <- (Rs _ _ _ E). unfold hf2, hf_at. cbn [s_in]. rewrite Go, skip_all. reflexivity.
    - intros W p o E. rewrite (tc_end2 _ _ _ _ _ Cf _ _ _ E). rewrite E in G2. cbn [got] in G2. rewrite G2, skip_front. reflexivity.
    - reflexivity.
    - exists (dec z). change (s_all h) with (ser q1 ++ ser q2 ++ rest). transitivity (dec (W1 ++ y ++ z)); [rewrite <- Ew; symmetry; apply dec_enc|].
      rewrite !dec_app, D1, <- D2, dec_app, <- !app_assoc. reflexivity.
    - reflexivity.
    - repeat split. }
  split; [exact (taken_run _ _ _ _ _ _ d q1 q2 later e h S1 Nx Tk)|exact Tk].
Qed.

(** ** What was taken, and where (IV278) *)
Lemma ser_octets q : ser_ok q = true -> ReqOctets strict (ser q) q (negb (persistent 1 (req_fields q))).
Proof.
  intros O. split; [|intros z; exact (ser_roundtrip q z O)]. intros E. pose proof (ser_roundtrip q [] O) as X. rewrite E in X. apply req_octets in X as (u & Eu & Nu & _).
  symmetry in Eu. apply app_eq_nil in Eu as [-> _]. exact (Nu eq_refl).
Qed.

Theorem taken_requests V Call Disp PCall KR strictd d q1 q2 later e h : ser_ok q1 = true -> ser_ok q2 = true ->
  SRun d sfresh h -> TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h -> TwoConform strictd q1 q2 later e ->
  (* HF's reader takes each request at its place of what arrived *)
  Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all h) [Took q1; Took q2] (s_mode h) (s_in h) /\
  ReqOctets strict (ser q1) q1 (negb (persistent 1 (req_fields q1))) /\ ReqOctets strict (ser q2) q2 (negb (persistent 1 (req_fields q2))) /\
  s_all h = ser q1 ++ ser q2 ++ s_in h /\
  (* and nginx ends there, with a request that corresponds *)
  (forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> Z.to_nat p = (length (e_k0 e) + length (ser q1))%nat) /\
  (forall W p o, c_ph (e_s2 e) = PEnd (EAcc W p o) -> Z.to_nat p = (length (e_k e) + length (ser q2))%nat) /\
  (exists r o, Agrees (e_k0 e ++ enc (xs (ser q1 :: ser q2 :: later))) (e_s1 e) (RsAcc r o (enc (xs (ser q2 :: later)))) /\ NgxHF.Corresponds q1 (NgxHF.ngx_reads r o)) /\
  (exists r o, Agrees (e_k e ++ enc (xs (ser q2 :: later))) (e_s2 e) (RsAcc r o (enc (xs later))) /\ NgxHF.Corresponds q2 (NgxHF.ngx_reads r o)).
Proof.
  intros O1 O2 R T Cf.
  split; [rewrite <- (tt_log _ _ _ _ _ _ _ _ _ _ _ _ T); exact (server_log _ _ R)|].
  split; [exact (ser_octets q1 O1)|]. split; [exact (ser_octets q2 O2)|]. split; [exact (tt_all _ _ _ _ _ _ _ _ _ _ _ _ T)|].
  split; [exact (tc_end1 _ _ _ _ _ Cf)|]. split; [exact (tc_end2 _ _ _ _ _ Cf)|]. split; [exact (tc_req1 _ _ _ _ _ Cf)|exact (tc_req2 _ _ _ _ _ Cf)].
Qed.

(** ** What the condition is for *)

(** No HF server, whatever it is configured to, takes anything behind a
    request that does not persist. *)
Theorem persist_needed d h q1 l : SRun d sfresh h -> s_log h = Took q1 :: l -> l <> [] -> ReqPersists (k_proxy d) q1.
Proof.
  intros R E N. assert (D : ReqPersists (k_proxy d) q1 \/ ~ ReqPersists (k_proxy d) q1).
  { unfold ReqPersists. rewrite persists_iff. destruct (persistent _ _); [|right; intros [X _]; discriminate X].
    destruct (k_proxy d); [|left; auto]. destruct (snd (req_version q1)) as [|n]; [right; intros [_ [X|[X|X]]]; [lia|discriminate X..]|left; split; [reflexivity|left; lia]]. }
  destruct D as [D|D]; [exact D|]. exfalso. pose proof (server_log _ _ R) as Q. rewrite E in Q. destruct (sequence_last _ _ _ _ [] _ _ _ _ Q D) as [X _]. exact (N X).
Qed.

(** So for a given execution the condition is exact (IV-F85): HF's server can
    follow it if and only if its first request persists. *)
Theorem ngx_two_taken_iff
    (IR : SI.req_init -> Prop) (IRm : forall i, IR i -> i = SI.new_request)
    (BR : SE.kept -> Prop) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x)
    on V Call Disp PCall KR (CS : Calls on V Call Disp PCall ST.TargetP KR)
    q1 q2 later (O1 : ser_ok q1 = true) (O2 : ser_ok q2 = true) (Sh : NgxHF.Short (xs (ser q1 :: ser q2 :: later)))
    d (Px : k_proxy d = false) e x :
  TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (ser q1 :: ser q2 :: later))) e -> TwoRepr IR BR x e -> Continuous e ->
  (ReqPersists false q1 <-> exists h, SRun d sfresh h /\ TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h).
Proof.
  intros T R G. split; [exact (ngx_two_taken IR IRm BR BRm BRi _ _ _ _ _ _ CS q1 q2 later O1 O2 Sh d Px e x T R G)|].
  intros (h & Rn & Tk). rewrite <- Px. exact (persist_needed d h q1 [Took q2] Rn (tt_log _ _ _ _ _ _ _ _ _ _ _ _ Tk) ltac:(discriminate)).
Qed.

(** And whatever run of HF's server one takes: what it took from a prefix of
    these octets are these requests, but for the spaces in a run of them
    ([SpRun.req_sim]). *)
Theorem taken_only d h q1 q2 b i q' : ser_ok q1 = true -> ser_ok q2 = true -> SRun d sfresh h -> s_all h ++ b = ser q1 ++ ser q2 ->
  nth_error (s_log h) i = Some (Took q') -> exists q, nth_error [q1; q2] i = Some q /\ req_sim q q'.
Proof.
  intros O1 O2 R E N. refine (sequence_sent _ _ _ _ _ _ _ [q1; q2] (ser q1 ++ ser q2) b (server_log _ _ R) _ (eq_sym E) i q' N).
  rewrite <- (app_nil_r (ser q2)). exact (X_cons _ _ _ _ _ (ser_octets q1 O1) (X_cons _ _ _ _ _ (ser_octets q2 O2) X_none)).
Qed.
