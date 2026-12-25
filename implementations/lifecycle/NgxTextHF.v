(** * IV443, IV444, IV448: two given texts on one nginx connection, as a run of HF

    [NgxTwoHF] and [NgxTwoSafe] follow nginx with HF's server and client
    for requests in the form [ser q].  A sender writes other octets for the
    same request: HAProxy puts a space behind the colon.  Here the same is
    shown for any texts [u1], [u2] that the strict grammar reads as [q1],
    [q2] ([Text]); no text is brought into another form.

    - [TextTaken], [ngx_texts_taken] (IV443): the run of HF's server along a
      given execution, taking [q1] from [u1] and [q2] from [u2].
      [text_taken_ser]: for [ser q1], [ser q2] it is [NgxTwoHF.TwoTaken];
    - [texts_taken_iff]: that run exists if and only if the first request
      persists;
    - [texts_cover] (IV444): a client of HF that wrote exactly the octets
      [x], for any [x] that begins the texts [us].  Only the requests
      before the last text must not say "close";
    - [ngx_texts_safe] (IV448): with a client that wrote at least what
      arrived, the two are one run of the connection, whose hop is
      [NgxTwoSafe.ngx_obs]; so that hop is not smuggling, and both requests
      that nginx accepted are written out.

    HF and HS are used as they are.  Request direction, one connection, two
    accepted requests; what the server answers is not said.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Mono H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HSJoint.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import ConnSafe NgxLife LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo ConnHS NgxTwoHS NgxTwoHF NgxTwoSafe.
Import ListNotations.
Local Open Scope nat_scope.

(** ** A text of an HTTP/1.1 request *)
Record Text (u : bytes) (q : request) : Prop := mkText {
  tx_reads : ReqOctets strict u q (negb (persistent 1 (req_fields q)));
  tx_minor : snd (req_version q) = 1 }.
Lemma ser_text q : ser_ok q = true -> Text (ser q) q.
Proof. intros O. split; [exact (ser_octets q O)|exact (ser_minor q O)]. Qed.
Lemma text_persists u q : Text u q -> ReqPersists false q <-> persistent 1 (req_fields q) = true.
Proof. intros [_ M]. unfold ReqPersists. rewrite M, persists_iff. tauto. Qed.
Lemma text_read u q y : Text u q -> Req lenient_req (u ++ y) q y (negb (persistent 1 (req_fields q))).
Proof. intros [[_ R] _]. exact (Req_mono strict lenient_req (profile_le_strict lenient_req) _ _ _ _ (R y)). Qed.

(** ** HF's server takes one text (IV443) *)
Definition took_text (log : list entry) (base u : bytes) (q : request) (y : bytes) : sconn :=
  let on := persistent 1 (req_fields q) in
  mkSconn (base ++ u ++ y) y EOpen (log ++ [Took q]) (if on then Reading else Halted) (negb on) 0 [] [] [] WOpen [].
Lemma hf_take_text d log base K s u q y : k_proxy d = false -> Text u q -> dec (skipn (length K) (got (c_ph s))) = u ++ y ->
  SStep d (hf_at log base K s) (took_text log base u q y).
Proof.
  intros Px O E. unfold hf_at, took_text. rewrite E. cbv zeta. set (s0 := mkSconn (base ++ u ++ y) (u ++ y) EOpen log Reading false 0 [] [] [] WOpen []).
  refine (W_take d s0 (Took q) (if persistent 1 (req_fields q) then Reading else Halted) y (negb (persistent 1 (req_fields q))) eq_refl _ _); rewrite ?Px; subst s0; cbn [s_mode s_in s_end].
  - apply (R1_take _ _ _ q y _ _ _ (text_read u q y O)). destruct (persistent 1 (req_fields q)) eqn:P; [right; split; [reflexivity|]|left; reflexivity].
    split; [reflexivity|apply (text_persists u q O); exact P].
  - apply E_took; [rewrite ?Px, (text_persists u q O)|]; destruct (persistent 1 (req_fields q)); cbn [negb]; congruence.
Qed.

Local Abbreviation start1 e := (start_in (e_k0 e) (e_w1 e) (e_q1 e)).
Local Abbreviation start2 e := (start_in (e_k e) (e_r e) (e_q2 e)).
(** HF's state while nginx reads the second request. *)
Definition hf2_text (u1 : bytes) (q1 : request) (e : exec) : cst -> sconn := hf_at [Took q1] u1 (e_k e).

(** ** The run (IV443) *)
Section Run.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** As [NgxTwoHF.TwoTaken], for given texts. *)
  Record TextTaken (d : scfg) (u1 u2 : bytes) (q1 q2 : request) (later : list bytes) (e : exec) (h : sconn) : Prop := mkTextTaken {
    xt_first : forall s, Star (start1 e) s -> Star s (e_s1 e) -> SRun d sfresh (hf1 e s) /\ SRun d (hf1 e s) (hf1 e (e_s1 e));
    xt_take1 : SStep d (hf1 e (e_s1 e)) (hf2_text u1 q1 e (start2 e));
    xt_second : forall s, Star (start2 e) s -> Star s (e_s2 e) -> SRun d (hf2_text u1 q1 e (start2 e)) (hf2_text u1 q1 e s) /\ SRun d (hf2_text u1 q1 e s) (hf2_text u1 q1 e (e_s2 e));
    xt_take2 : SStep d (hf2_text u1 q1 e (e_s2 e)) h;
    xt_log : s_log h = [Took q1; Took q2];
    xt_rest1 : forall W p o, c_ph (e_s1 e) = PEnd (EAcc W p o) -> s_in (hf2_text u1 q1 e (start2 e)) = dec (skipn (Z.to_nat p) W);
    xt_rest2 : forall W p o, c_ph (e_s2 e) = PEnd (EAcc W p o) -> s_in h = dec (skipn (Z.to_nat p) W);
    xt_all : s_all h = u1 ++ u2 ++ s_in h;
    xt_stream : exists z, xs (u1 :: u2 :: later) = s_all h ++ z;
    xt_mode : s_mode h = if persistent 1 (req_fields q2) then Reading else Halted;
    xt_quiet : s_said h = [] /\ s_out h = [] /\ s_end h = EOpen }.

  Theorem text_taken_ser d q1 q2 later e h : TextTaken d (ser q1) (ser q2) q1 q2 later e h <-> TwoTaken C V Call Disp PCall KR d q1 q2 later e h.
  Proof. split; intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11]; constructor; assumption. Qed.

  Theorem text_taken_run d u1 u2 q1 q2 later e h : Star (start1 e) (e_s1 e) -> Star (start2 e) (e_s2 e) -> TextTaken d u1 u2 q1 q2 later e h -> SRun d sfresh h.
  Proof.
    intros S1 S2 T. destruct (xt_first _ _ _ _ _ _ _ _ T _ (CS0 _ _ _ _ _ _ _) S1) as [A B]. destruct (xt_second _ _ _ _ _ _ _ _ T _ (CS0 _ _ _ _ _ _ _) S2) as [_ D].
    pose proof (SR_step _ _ _ _ (srun_trans _ _ _ _ A B) (xt_take1 _ _ _ _ _ _ _ _ T)) as R. exact (SR_step _ _ _ _ (srun_trans _ _ _ _ R D) (xt_take2 _ _ _ _ _ _ _ _ T)).
  Qed.
End Run.

(** ** The client (IV444) *)

(** It wrote the texts [us] of [qs], and of [q]'s text all but [u]. *)
Definition text_client (us : list bytes) (qs : list request) (q : request) (v u : bytes) (e : bool) : cconn :=
  mkCconn [] [] EOpen (qs ++ [q]) (qs ++ [q]) [] (xs us ++ v) u (if e then MClosed else if says_close (req_fields q) then MQuiet else MSend).
Definition text_between (us : list bytes) (qs : list request) : cconn := mkCconn [] [] EOpen qs qs [] (xs us) [] MSend.

Lemma xs_snoc us u : xs (us ++ [u]) = xs us ++ u.
Proof. unfold xs. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. reflexivity. Qed.
Lemma text_next c us qs q cl v u : c_persist c = true -> ReqOctets strict (v ++ u) q cl -> KRun c cfresh (text_between us qs) -> KRun c cfresh (text_client us qs q v u false).
Proof.
  intros Cp O R. refine (KR_step _ _ _ _ (KR_step _ _ _ _ R (K_start c (text_between us qs) q (v ++ u) _ eq_refl eq_refl eq_refl O _ (fun _ => eq_refl))) _); [intros X; congruence|].
  refine (K_write c (mkCconn [] [] EOpen (qs ++ [q]) (qs ++ [q]) [] (xs us) (v ++ u) (if says_close (req_fields q) then MQuiet else MSend)) v u _ eq_refl).
  unfold reads. cbn [c_mode]. destruct (says_close (req_fields q)); auto.
Qed.
Lemma text_goes c us : c_persist c = true -> forall qs, TextsOf us qs -> Forall Goes qs -> KRun c cfresh (text_between us qs).
Proof.
  intros Cp. induction us as [|u us IH] using rev_ind; intros qs O G; [inversion O; subst; apply KR_here|].
  apply Forall2_app_inv_l in O as (qs1 & l & O & O1 & ->). inversion O1 as [|? q ? ? (cl & U) O2]; subst. inversion O2; subst. apply Forall_app in G as [G Gq]. inversion_clear Gq as [|? ? Gq' _].
  rewrite <- (app_nil_r u) in U. pose proof (text_next c us qs1 q cl u [] Cp U (IH qs1 O G)) as R. unfold text_client in R. rewrite Gq' in R. unfold text_between. rewrite xs_snoc. exact R.
Qed.
Theorem text_run c us qs q cl v u e : c_persist c = true -> TextsOf us qs -> Forall Goes qs -> ReqOctets strict (v ++ u) q cl -> KRun c cfresh (text_client us qs q v u e).
Proof.
  intros Cp O G U. pose proof (text_next c us qs q cl v u Cp U (text_goes c us Cp qs O G)) as R. destruct e; [|exact R]. exact (KR_step _ _ _ _ R (K_close c _)).
Qed.

(** Octets that begin the texts [us] end inside or behind one of them. *)
Lemma cut_texts us x z : x <> [] -> xs us = x ++ z -> exists us1 v u us2, us = us1 ++ (v ++ u) :: us2 /\ x = xs us1 ++ v /\ v <> [].
Proof.
  revert x. induction us as [|w us IH]; intros x N E; [destruct x; [contradiction|discriminate E]|]. change (xs (w :: us)) with (w ++ xs us) in E.
  apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
  - exists [], x, l, us. rewrite <- E1. auto.
  - destruct l as [|b l].
    + rewrite app_nil_r in E1. subst w. exists [], x, [], us. rewrite app_nil_r. auto.
    + destruct (IH (b :: l) ltac:(discriminate) E2) as (us1 & v & u & us2 & -> & E3 & Nv). exists (w :: us1), v, u, us2. split; [reflexivity|]. split; [|exact Nv].
      change (xs (w :: us1)) with (w ++ xs us1). rewrite E1, E3, app_assoc. reflexivity.
Qed.

(** A client that has written exactly [x].  What it has begun are the first
    [n] of the texts. *)
Theorem texts_cover c us qs x z e : c_persist c = true -> TextsOf us qs -> Forall Goes (removelast qs) -> x <> [] -> xs us = x ++ z ->
  exists k n, ConnSafe.Client c k x /\ c_out k = x /\ (e = true -> ConnSafe.Ended k x) /\ c_sent k = firstn n qs /\ TextsOf (firstn n us) (c_sent k) /\ xs (firstn n us) = c_out k ++ c_left k.
Proof.
  intros Cp O G N E. destruct (cut_texts us x z N E) as (us1 & v & u & us2 & -> & Ex & _).
  apply Forall2_app_inv_l in O as (qs1 & l & O1 & O2 & ->). inversion O2 as [|? q ? qs2 (cl & U) O3]; subst l. subst.
  assert (G1 : Forall Goes qs1) by (rewrite removelast_app in G by discriminate; apply Forall_app in G; tauto).
  assert (L : length us1 = length qs1) by (clear - O1; induction O1; cbn; congruence).
  assert (Fq : firstn (S (length qs1)) (qs1 ++ q :: qs2) = qs1 ++ [q]) by (rewrite firstn_app, firstn_all2 by lia; replace (S (length qs1) - length qs1) with 1 by lia; reflexivity).
  assert (Fu : forall (T : Type) (a : T) (l1 l2 : list T), length l1 = length qs1 -> firstn (S (length qs1)) (l1 ++ a :: l2) = l1 ++ [a]) by (intros T a l1 l2 El; rewrite <- El, firstn_app, firstn_all2 by lia; replace (S (length l1) - length l1) with 1 by lia; reflexivity).
  exists (text_client us1 qs1 q v u e), (S (length qs1)). rewrite Fq, !Fu by exact L. unfold ConnSafe.Client, ConnSafe.Ended. cbn [text_client c_all c_out c_end c_sent c_left].
  split; [split; [exact (text_run c us1 qs1 q cl v u e Cp O1 G1 U)|]; split; [reflexivity|]; split; [exists []; rewrite app_nil_r; reflexivity|discriminate]|].
  split; [reflexivity|]. split; [intros ->; split; [left; reflexivity|reflexivity]|]. split; [reflexivity|].
  split; [apply Forall2_app; [exact O1|constructor; [exists cl; exact U|constructor]]|]. rewrite xs_snoc, app_assoc. reflexivity.
Qed.

(** ** Along a given execution *)
Section Main.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IRm : forall i, IR i -> i = SI.new_request.
  Variable BR : SE.kept -> Prop.
  Hypothesis BRm : forall x, BR x -> SE.kept_ok x.
  Hypothesis BRi : forall x, BR x -> SE.kept_in x.
  Variable on : S.guard -> bool.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
  Variables (u1 u2 : bytes) (q1 q2 : request).
  Variable later : list bytes.
  Hypothesis O1 : Text u1 q1.
  Hypothesis O2 : Text u2 q2.
  Hypothesis Sh : NgxHF.Short (xs (u1 :: u2 :: later)).
  Variable e : exec.
  Variable x : SE.kept.
  Hypothesis T : TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (u1 :: u2 :: later))) e.
  Hypothesis R : TwoRepr IR BR x e.
  Hypothesis G : Continuous e.
  Local Abbreviation Taken := (TextTaken Q.conf_default V Call Disp PCall KR).

  Local Definition joined := text_joined IR IRm BR BRm BRi on V Call Disp PCall KR CS u1 u2 q1 q2 _ _ later (tx_reads _ _ O1) (tx_reads _ _ O2) Sh e x T R G.
  Local Definition the_ends := text_ends IR IRm BR BRm BRi on V Call Disp PCall KR CS u1 u2 q1 q2 _ _ later (tx_reads _ _ O1) (tx_reads _ _ O2) Sh e x T R G.
  Local Definition places := text_readers_at IR IRm BR BRm BRi on V Call Disp PCall KR CS u1 u2 q1 q2 _ _ later (tx_reads _ _ O1) (tx_reads _ _ O2) Sh e x T R G.

  Theorem ngx_texts_taken d : k_proxy d = false -> ReqPersists false q1 -> exists h, SRun d sfresh h /\ Taken d u1 u2 q1 q2 later e h.
  Proof.
    intros Px P. pose proof joined as [Cf Rs (W1 & y & z & G1 & G2 & Ew) _]. destruct the_ends as (Wa & p1 & o1 & Wb & p2 & o2 & E1 & E2 & Z1 & Z2 & L1 & L2 & _).
    destruct T as [Hd _ Bo _ _ Nx _ _ _]. pose proof (cstar_trans _ _ _ _ _ _ _ _ _ Hd Bo) as S1.
    pose proof (Rs _ _ _ E1) as Er. pose proof G1 as G1'. pose proof G2 as G2'. rewrite E1 in G1'. rewrite E2 in G2'. cbn [got] in G1', G2'. subst Wa Wb. rewrite Z1, skip_front in Er. rewrite Z1 in L1. rewrite Z2 in L2. rewrite length_app in L1, L2.
    assert (L1' : length u1 <= length W1) by exact (proj2 (Nat.add_le_mono_l _ _ _) L1).
    (* the octets of the two requests, as they arrived *)
    assert (D1 : dec W1 = u1 ++ dec (e_r e)) by (rewrite Er; exact (NgxTwoHF.cut_front u1 _ W1 _ Ew L1')).
    assert (Ew2 : enc (u2 ++ xs later) = (e_r e ++ y) ++ z).
    { change (xs (u1 :: u2 :: later)) with (u1 ++ u2 ++ xs later) in Ew. rewrite enc_app in Ew. apply (f_equal (skipn (length u1))) in Ew. rewrite <- (enc_length u1), skip_all, enc_length in Ew.
      rewrite Ew, skipn_app, (proj2 (Nat.sub_0_le (length u1) (length W1)) L1'), <- Er, <- app_assoc. reflexivity. }
    assert (L2' : length u2 <= length (e_r e ++ y)) by exact (proj2 (Nat.add_le_mono_l _ _ _) L2).
    pose proof (NgxTwoHF.cut_front u2 _ (e_r e ++ y) _ Ew2 L2') as D2. set (rest := dec (skipn (length u2) (e_r e ++ y))) in *.
    assert (P1 : persistent 1 (req_fields q1) = true) by (apply (text_persists u1 q1 O1); exact P).
    assert (A1 : dec (skipn (length (e_k0 e)) (got (c_ph (e_s1 e)))) = u1 ++ dec (e_r e)) by (rewrite G1, skip_all; exact D1).
    assert (A2 : dec (skipn (length (e_k e)) (got (c_ph (e_s2 e)))) = u2 ++ rest) by (rewrite G2, skip_all; exact D2).
    assert (Go : got (c_ph (start2 e)) = e_k e ++ e_r e) by reflexivity.
    (* the state behind the first request is that of the second's entry *)
    assert (Eq : took_text [] [] u1 q1 (dec (e_r e)) = hf2_text u1 q1 e (start2 e)).
    { unfold took_text, hf2_text, hf_at. rewrite Go, skip_all, P1. reflexivity. }
    set (h := took_text [Took q1] u1 u2 q2 rest). exists h.
    assert (Tk : Taken d u1 u2 q1 q2 later e h).
    { constructor.
      - intros s St Sr. destruct (star_reads _ _ _ _ _ _ _ _ St) as (a & Ga). change (got (c_ph s) = (e_k0 e ++ e_w1 e) ++ a) in Ga. rewrite <- app_assoc in Ga.
        split; [|exact (hf_star _ _ _ _ _ _ d _ _ _ _ _ _ Ga Sr)].
        refine (SR_step _ _ _ _ (SR_here _ _) _). unfold hf1, hf_at. rewrite Ga, skip_all. exact (W_arrive d sfresh (dec (e_w1 e ++ a)) eq_refl ltac:(discriminate)).
      - rewrite <- Eq. exact (hf_take_text d [] [] (e_k0 e) _ u1 q1 _ Px O1 A1).
      - intros s St Sr. destruct (star_reads _ _ _ _ _ _ _ _ St) as (a & Ga). rewrite Go, <- app_assoc in Ga.
        split; [exact (hf_star _ _ _ _ _ _ d _ _ _ _ _ _ Go St)|exact (hf_star _ _ _ _ _ _ d _ _ _ _ _ _ Ga Sr)].
      - exact (hf_take_text d [Took q1] u1 (e_k e) _ u2 q2 _ Px O2 A2).
      - reflexivity.
      - intros W p o E. rewrite <- (Rs _ _ _ E). unfold hf2_text, hf_at. cbn [s_in]. rewrite Go, skip_all. reflexivity.
      - intros W p o E. rewrite (xc_end2 _ _ _ _ _ _ _ Cf _ _ _ E). rewrite E in G2. cbn [got] in G2. rewrite G2, skip_front. reflexivity.
      - reflexivity.
      - exists (dec z). change (s_all h) with (u1 ++ u2 ++ rest). transitivity (dec (W1 ++ y ++ z)); [rewrite <- Ew; symmetry; apply dec_enc|].
        rewrite !dec_app, D1, <- D2, dec_app, <- !app_assoc. reflexivity.
      - reflexivity.
      - repeat split. }
    split; [exact (text_taken_run _ _ _ _ _ _ d u1 u2 q1 q2 later e h S1 Nx Tk)|exact Tk].
  Qed.

  (** The condition is exact, as for [ser] ([NgxTwoHF.persist_needed]). *)
  Theorem texts_taken_iff d : k_proxy d = false -> (ReqPersists false q1 <-> exists h, SRun d sfresh h /\ Taken d u1 u2 q1 q2 later e h).
  Proof.
    intros Px. split; [exact (ngx_texts_taken d Px)|]. intros (h & Rn & Tk). rewrite <- Px. exact (persist_needed d h q1 [Took q2] Rn (xt_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk) ltac:(discriminate)).
  Qed.

  (** What arrived in nginx is what arrived in HF's run. *)
  Lemma texts_arrived d h : Taken d u1 u2 q1 q2 later e h -> s_all h = arrived e.
  Proof.
    intros Tk. pose proof joined as [_ Rs (W & y & z & G1 & G2 & Ew) _]. destruct the_ends as (W1 & p1 & o1 & W2 & p2 & o2 & E1 & E2 & P1 & P2 & L1 & L2 & _).
    destruct (xt_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk) as (z' & Ez). pose proof (Rs _ _ _ E1) as Er. pose proof (xt_rest2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk _ _ _ E2) as Si.
    assert (Ar : arrived e = dec (W ++ y)). { unfold arrived. rewrite G1, G2, app_assoc, !skip_all, dec_app. reflexivity. }
    assert (Ls : length (s_all h) = length (arrived e)).
    { rewrite Ar, (xt_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk), Si. rewrite E1 in G1. rewrite E2 in G2. cbn [got] in G1, G2.
      rewrite !length_app, !dec_length, length_skipn, length_app. apply (f_equal (@length Z)) in Er, G1, G2. rewrite length_skipn in Er. rewrite !length_app in G1, G2. pose proof (length_app (e_r e) y). lia. }
    assert (Ea : s_all h ++ z' = arrived e ++ dec z).
    { rewrite <- Ez, Ar, <- dec_app, <- app_assoc, <- Ew. symmetry. apply dec_enc. }
    apply (f_equal (firstn (length (s_all h)))) in Ea. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, Ls, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Ea. exact Ea.
  Qed.
  (** It is a front part of what was there for nginx to read. *)
  Lemma texts_arrived_front : ReqPersists false q1 -> exists z, xs (u1 :: u2 :: later) = arrived e ++ z.
  Proof.
    intros P. set (d := mkScfg false true no_limits Should (fun _ => True)). destruct (ngx_texts_taken d eq_refl P) as (h & _ & Tk). rewrite <- (texts_arrived d h Tk). exact (xt_stream _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk).
  Qed.

  (** ** One run of the connection (IV448) *)
  Record Joint (c : ccfg) (d : scfg) (k : cconn) (us : list bytes) (h : sconn) : Prop := mkJoint {
    jo_taken : Taken d u1 u2 q1 q2 later e h;
    jo_run : JRun c d jfresh (k, h);
    jo_obs : conn_obs k h = ngx_obs us e;
    jo_safe : ~ ChainSmuggling (ngx_obs us e) 0;
    jo_written : Written k 0 /\ Written k 1 /\ exists b, c_out k = u1 ++ u2 ++ b;
    jo_safe_out : ~ ChainSmuggling (conn_obs_out k h) 0 }.

  Theorem ngx_texts_safe c d k us : k_proxy d = false -> ReqPersists false q1 -> ConnSafe.Client c k (arrived e) -> TextsOf us (c_sent k) -> xs us = c_out k ++ c_left k ->
    exists h, Joint c d k us h.
  Proof.
    intros Px P Ck F E. destruct (ngx_texts_taken d Px P) as (h & Rn & Tk). pose proof (texts_arrived d h Tk) as Ar. rewrite <- Ar in Ck.
    pose proof (NgxTwoSafe.joint c d k h Ck Rn ltac:(rewrite (proj2 (proj2 (xt_quiet _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk))); discriminate)) as J.
    destruct Ck as (_ & _ & (b & B) & _). pose proof (xt_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk) as L. pose proof (xt_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tk) as Al.
    assert (Eo : conn_obs k h = ngx_obs us e).
    { unfold ngx_obs. rewrite places. apply (obs_same k h us [u1; u2] [q1; q2] (s_in h ++ b ++ c_left k) F E L).
      - constructor; [eexists; exact (tx_reads _ _ O1)|constructor; [eexists; exact (tx_reads _ _ O2)|constructor]].
      - rewrite B, Al, <- !app_assoc. cbn. rewrite app_nil_r, <- !app_assoc. reflexivity. }
    exists h. split; [exact Tk|exact J|exact Eo|rewrite <- Eo; exact (hs_conn_no _ _ _ _ J)| |exact (hs_conn_out_no _ _ _ _ J)].
    split; [apply (conn_read_written _ _ _ _ _ J); exists q1; rewrite L; reflexivity|]. split; [apply (conn_read_written _ _ _ _ _ J); exists q2; rewrite L; reflexivity|].
    exists (s_in h ++ b). rewrite B, Al, <- !app_assoc. reflexivity.
  Qed.
End Main.
