(** * DELTA15: what the nginx origin reads does not depend on its responses

    IV's results on where the requests of nginx lie on a connection
    ([NgxSpans], [NgxPlace]) are about IV's nginx, whose responses are those
    that HAProxy passes.  The origin of [NgxOrigin] has more.  Here each run
    of the origin is set beside a run that gives a short fixed response
    wherever the origin gives one, and sends it at once.  Both read the same
    octets and hold the same requests ([Alike]), so the results on reading
    hold for the origin with any response.

    - [reads_as]: such a run exists, and it is a run of IV's nginx;
    - [origin_place]: the finished request number [n] lies where message [n]
      of a stream of whole messages lies;
    - [origin_holds]: and its fields are those of that message;
    - [origin_hand]: the request that a handler has is the one of its message,
      also when the body has not come yet, and whatever length it has.
    The stream is any one of whole texts of the strict grammar.  Who wrote
    it is not said, and nothing here is about a proxy.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit SpecChunked SpecTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From IVLife Require BodyCount.
From DMJoint Require Import NgxCorr.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The same reading *)
Definition strip (o : D.obj) : D.obj := D.Obj (D.o_c o) (D.o_hand o) (D.o_left o) (D.o_sent o) [] false (D.o_keep o) (D.o_beg o) (D.o_at o) (D.o_tb o).
Definition num (e : D.out_ev) : nat * bool := (D.e_no e, D.e_final e).
Record Alike (s t : D.st) : Prop := mkAlike {
  al_cur : D.s_cur t = option_map strip (D.s_cur s); al_next : D.s_next t = D.s_next s; al_out : D.s_out t = []; al_shut : D.s_shut t = D.s_shut s;
  al_got : D.s_got t = D.s_got s; al_test : D.s_test t = D.s_test s; al_ctl : D.s_ctl t = D.s_ctl s; al_lives : D.s_lives t = D.s_lives s;
  al_resp : map num (D.s_resp t) = map num (D.s_resp s); al_octs : D.s_octs t = D.s_octs s }.
Definition short (k : bool) : nresp := NResp 200 [x4f; x4b] [] [] k [] [].
Lemma short_ok k : nresp_ok (short k). Proof. split; try reflexivity; [cbn; lia|split; discriminate|vm_compute; discriminate]. Qed.

(** ** How the bodies are read

    The octets of a connection may be more than nginx can count: only for a
    body that is read as chunked it matters ([BodyCount.Fits], DELTA-O13-B).
    Neither role reads one so. *)
(** A request that was handed over is read by its length, and no body is
    read as chunked. *)
Definition Phases (s : D.st) : Prop := forall o, D.s_cur s = Some o -> (match c_ph (D.o_c o) with PChunk _ => False | PLen _ | PEnd (EAcc _ _ _) => D.o_hand o = true | _ => True end) /\ (D.o_hand o = true -> D.by_length (D.o_c o)).
Lemma phases_side cd s s' : D.side cd s s' -> Phases s -> Phases s'.
Proof.
  intros S IH o1 E1. destruct S; cbn [D.s_cur] in *; try discriminate E1; try (injection E1 as <-); cbn [D.o_c D.o_hand] in *; try exact (IH _ eq_refl); try exact (IH _ E1).
  - destruct (DMNginx.NgxEnds.starts_line _ _ _ _ H) as (c & ->). split; [exact Logic.I|discriminate].
  - specialize (IH _ eq_refl). cbn [D.o_c D.o_hand] in IH. split; [|discriminate]. destruct IH as (IH & _). destruct H; cbn [c_ph] in *; try exact Logic.I; try contradiction; try discriminate IH. exfalso. exact (H0 _ _ eq_refl).
  - split; [|intros _; assumption]. unfold D.by_length in *. match goal with |- match c_ph ?x with _ => _ end => destruct (c_ph x) as [| | | | | | |[]] end; try contradiction; auto.
  - split; [|intros _; assumption]. unfold D.by_length in *. match goal with |- match c_ph ?x with _ => _ end => destruct (c_ph x) as [| | | | | | |[]] end; try contradiction; auto.
Qed.
Lemma phases_origin cd s : O.origin_run cd s -> Phases s.
Proof.
  induction 1 as [|s s' _ IH S]; [intros o E; discriminate E|]. destruct S as [S|h b m r A _ _ _]; [exact (phases_side _ _ _ S IH)|]. destruct A; intros o1 E1; cbn [D.s_cur] in E1; injection E1 as <-; exact (IH _ eq_refl).
Qed.
(** Of a request with the handler: how its body is framed was fixed when it
    was handed over. *)
Definition Framed (a e : cst) : Prop := (exists h k, c_ph a = PClose h k) /\ Q.rq_cl (c_rq e) = Q.rq_cl (c_rq a) /\ Q.rq_ch (c_rq e) <> 1%Z.
Definition Frames (n : D.st) : Prop := (forall m l, nth_error (D.s_lives n) m = Some l -> Framed (D.l_at l) (D.l_end l)) /\
  forall o, D.s_cur n = Some o -> D.o_hand o = true -> exists a, D.o_at o = Some a /\ Framed a (D.o_c o).
Lemma body_rq C V Call Disp PCall KR s s' : CStep C V Call Disp PCall KR s s' -> D.by_length s -> c_rq s' = c_rq s.
Proof. intros S B. destruct S; cbn [c_rq]; try reflexivity; destruct B. Qed.
Lemma frames_side cd s s' : D.side cd s s' -> Frames s -> Frames s'.
Proof.
  intros S (H1 & H2). destruct S; try exact (conj H1 H2); (split; [try exact H1|]); try (intros o1 E1 Ho1; try discriminate E1; injection E1 as <-; cbn [D.o_hand D.o_at D.o_c] in *; try discriminate Ho1; try exact (H2 _ eq_refl eq_refl); try exact (H2 _ eq_refl Ho1)).
  - eexists. split; [reflexivity|]. subst s s'. split; [do 2 eexists; reflexivity|]. cbn [c_rq]. split; [reflexivity|]. match goal with Q : D.by_length _ |- _ => revert Q end. unfold D.by_length, body_of. cbn [c_ph with_keep Q.rq_ch].
    destruct (Q.rq_ch q =? 1)%Z eqn:Q1; [intros []|]. intros _. apply Z.eqb_neq. exact Q1.
  - destruct (H2 _ eq_refl eq_refl) as (a & Ea & Fr). exists a. split; [exact Ea|]. cbn [D.o_c] in Fr. unfold Framed in *. match goal with Q : CStep _ _ _ _ _ _ _ _, B : D.by_length s |- _ => rewrite (body_rq _ _ _ _ _ _ _ _ Q B) end. exact Fr.
  - intros m l En. cbn [D.s_lives] in En, H1. destruct (Nat.lt_ge_cases m (length ls)) as [L|L]; [rewrite nth_error_app1 in En by exact L; exact (H1 _ _ En)|]. rewrite nth_error_app2 in En by exact L. destruct (m - length ls) as [|k0]; [|destruct k0; discriminate En]. injection En as <-.
    destruct (H2 _ eq_refl eq_refl) as (a & Ea & Fr). injection Ea as <-. exact Fr.
Qed.
Lemma frames_answer h b u s s' : D.answer h b u s s' -> Frames s -> Frames s'.
Proof. intros S (H1 & H2). destruct S. split; [exact H1|]. intros o1 E1 _. injection E1 as <-. exact (H2 _ eq_refl eq_refl). Qed.
Lemma frames_origin cd s : O.origin_run cd s -> Frames s.
Proof.
  induction 1 as [|s s' _ IH S]; [split; [intros [|m] l E; discriminate E|discriminate]|]. destruct S as [S|h b m r A _ _ _]; [exact (frames_side _ _ _ S IH)|exact (frames_answer _ _ _ _ _ A IH)].
Qed.
(** [os]: the requests of the connection.  Each that was read whole, and the
    one at hand if it was. *)
Definition Fitting (os : list bytes) (s : D.st) : Prop := (forall n l, nth_error (D.s_lives s) n = Some l -> BodyCount.Fits (concat (skipn n os)) (D.l_end l)) /\
  forall o, D.s_cur s = Some o -> D.o_left o = true -> D.whole (D.o_c o) -> BodyCount.Fits (concat (skipn (length (D.s_lives s)) os)) (D.o_c o).
Lemma fitting_len os s : Frames s -> Phases s -> Fitting os s.
Proof.
  intros (F1 & F2) P. split; [intros n l El; left; exact (proj2 (proj2 (F1 _ _ El)))|]. intros o Eo _ (W & pos & out & Ac). left. pose proof (proj1 (P _ Eo)) as Ho. rewrite Ac in Ho. destruct (F2 _ Eo Ho) as (a & _ & _ & _ & N). exact N.
Qed.
Lemma fitting_origin os cd s : O.origin_run cd s -> Fitting os s.
Proof. intros R. exact (fitting_len _ _ (frames_origin _ _ R) (phases_origin _ _ R)). Qed.

Section CORR.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Definition ocd : D.code := cd Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects.
Local Abbreviation Ivs := (iv_step Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Inductive ivs : D.st -> D.st -> Prop := Iv0 t : ivs t t | IvS t t1 t2 : Ivs t t1 -> ivs t1 t2 -> ivs t t2.
Lemma iv_one t t' : D.side ocd t t' -> ivs t t'. Proof. intros S. eapply IvS; [apply IvSide; exact S|apply Iv0]. Qed.
Lemma alike_side s s' t : D.side ocd s s' -> Alike s t -> exists t', ivs t t' /\ Alike s' t'.
Proof.
  intros S A. destruct t as [cur nx' out' sh' g' w' t0 k' ls' E' F'].
  destruct S; destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]; cbn in A1, A2, A3, A4, A5, A6, A7, A8, A9, A10; subst; unfold strip; cbn.
  all: try (eexists; split; [apply Iv0|split; cbn; reflexivity || assumption]).
  - eexists. split; [apply iv_one; apply (D.NNew ocd); [exact H|reflexivity]|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NRead ocd); eassumption || reflexivity|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; eapply (D.NHandler ocd); eassumption || reflexivity|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; eapply (D.NCall ocd) with (h := h); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NHundred ocd); eassumption|]. split; try reflexivity. cbn. rewrite !map_app, A9. reflexivity.
  - eexists. split; [apply iv_one; apply (D.NNoKeep ocd)|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NBody ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NBodyEnd ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; eapply (D.NAgain ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NGone ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NFinResp ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NFinDrop ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; eapply (D.NKeep ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; eapply (D.NKeepLate ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NLinger ocd); eassumption|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NLost ocd); eassumption || reflexivity|]. split; try reflexivity; assumption.
  - eexists. split; [apply iv_one; apply (D.NShut ocd)|]. split; try reflexivity; assumption.
Qed.
Lemma alike_answer h b u s s' t m : D.answer h b u s s' -> O.holds s (fun o => D.Meth (D.o_c o) m /\ (D.o_left o = false -> D.whole (D.o_c o))) -> Alike s t -> exists t', ivs t t' /\ Alike s' t'.
Proof.
  intros S (o & Eo & Me & Wh) A. destruct t as [cur nx' out' sh' g' w' t0 k' ls' E' F'].
  destruct S as [sc lf kp bg at0 tb nx out g w t k ls E F Hh a]. subst a. cbn in Eo. injection Eo as <-. destruct A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10]; cbn [D.s_cur D.s_next D.s_out D.s_shut D.s_got D.s_test D.s_ctl D.s_lives D.s_resp D.s_octs option_map D.o_c D.o_keep D.o_left] in *. clear Hh. subst.
  assert (exists x, x = ngx_text m (short kp) /\ x <> []) as (x & Ex & Nx) by (eexists; split; [reflexivity|discriminate]).
  eexists. split.
  - eapply IvS; [eapply (IvAnswer _ _ _ _ _ _ _ _ _ _ _ _ _ x [] m (short kp)); [apply D.NAnswer; exact Nx|apply short_ok|rewrite app_nil_r; exact Ex|eexists; split; [reflexivity|auto]]|].
    apply iv_one. pose proof (D.NSend ocd) as X. change ([] ++ x) with x. rewrite <- (app_nil_r x) at 1. apply X. exact Nx.
  - split; try reflexivity. cbn. rewrite !map_app, A9. reflexivity.
Qed.
Lemma alike_step s s' t : O.origin_step ocd s s' -> Alike s t -> exists t', ivs t t' /\ Alike s' t'.
Proof.
  intros [S|h b m r S Ok Tx (o & Eo & Me & Ke & Wh)] A; [exact (alike_side _ _ _ S A)|]. exact (alike_answer _ _ _ _ _ _ m S (ex_intro _ o (conj Eo (conj Me Wh))) A).
Qed.

Variable on : S.guard -> bool.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Lemma iv_runs t t' x : ivs t t' -> Xrun x -> NR x t -> exists x', Xrun x' /\ NR x' t'.
Proof.
  intros S. revert x. induction S as [t|t t1 t2 S _ IH]; intros x R N; [eauto|]. destruct (ngx_back _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 (fields _ _ _ _ _ _ _ _ _ _ _ _ R)) S N) as (x1 & X1 & N1).
  exact (IH x1 (XRS _ _ _ _ _ _ _ _ _ _ _ _ _ _ R X1) N1).
Qed.
Theorem reads_as s : O.origin_run ocd s -> exists x t, Xrun x /\ NR x t /\ Alike s t.
Proof.
  induction 1 as [|s s' R (x & t & X & N & A) S]; [exists x0, D.s0; split; [constructor|]; split; [apply nr0|split; reflexivity]|].
  destruct (alike_step _ _ _ S A) as (t' & T & A'). destruct (iv_runs _ _ _ T X N) as (x' & X' & N'). exists x', t'. auto.
Qed.

Lemma begins_so s : O.origin_run ocd s -> (forall n l, nth_error (D.s_lives s) n = Some l -> exists K r q, D.l_beg l = D.start_in K r q) /\ forall o, D.s_cur s = Some o -> exists K r q, D.o_beg o = D.start_in K r q.
Proof.
  induction 1 as [|s1 s2 R1 (I1 & I2) S]; [split; [intros [|n] l X; discriminate X|discriminate]|]. destruct S as [S|h b m r S _ _ _]; destruct S; try (subst a); cbn [D.s_lives D.s_cur] in *;
    (split; [try exact I1|try exact I2; try discriminate; intros o1 X; injection X as <-; try exact (I2 _ eq_refl)]).
  - inversion H; subst; do 3 eexists; reflexivity.
  - intros n l X. destruct (Nat.lt_ge_cases n (length ls)) as [L|L]; [rewrite nth_error_app1 in X by exact L; exact (I1 _ _ X)|]. rewrite nth_error_app2 in X by exact L. destruct (n - length ls) as [|k0]; [|destruct k0; discriminate X]. injection X as <-. exact (I2 _ eq_refl).
Qed.
(** ** Where the requests lie, and what they are *)
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Variables (s : D.st) (z : list Z).
Hypotheses (R : O.origin_run ocd s) (Ew : enc (concat os) = D.s_got s ++ z).
Local Abbreviation Fh := (fitting_origin os _ _ R).
Lemma live_of x t n l : NR x t -> Alike s t -> nth_error (D.s_lives s) n = Some l -> exists l0, nth_error (j_lives (x_j x)) n = Some l0 /\ l = ml l0.
Proof. intros N A El. rewrite <- (al_lives _ _ A), (nr_lives _ _ N), nth_error_map in El. destruct (nth_error (j_lives (x_j x)) n) as [l0|]; [|discriminate El]. injection El as <-. eauto. Qed.
Lemma got_of x t : NR x t -> Alike s t -> enc (concat os) = j_got (i_j (x_i x)) ++ z.
Proof. intros N A. rewrite Ew, <- (al_got _ _ A), (nr_got _ _ N). reflexivity. Qed.
Lemma fit_of x t : NR x t -> Alike s t -> Fitting os s -> BodyCount.Fit os (i_j (x_i x)).
Proof.
  intros N A (F1 & F2). assert (Ls : D.s_lives s = map ml (j_lives (x_j x))) by (rewrite <- (al_lives _ _ A); exact (nr_lives _ _ N)). split.
  - intros n l El. apply (F1 n (ml l)). rewrite Ls, nth_error_map. unfold x_j. rewrite El. reflexivity.
  - intros o Eo Lo Ac. pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N) in C1. unfold x_j in C1. rewrite Eo in C1. destruct (D.s_cur s) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 _ _ _.
    rewrite Q1 in *. pose proof (F2 _ eq_refl ltac:(congruence) Ac) as X. rewrite Ls, length_map in X. exact X.
Qed.
Theorem origin_few : length (D.s_lives s) <= length os.
Proof.
  destruct (reads_as s R) as (x & t & X & N & A). pose proof (BodyCount.lives_few on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ _ z (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) (got_of _ _ N A) (fit_of _ _ N A Fh)) as L.
  rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map. exact L.
Qed.
Theorem origin_place n l : nth_error (D.s_lives s) n = Some l ->
  (Z.to_nat (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + NgxFacts.starts_at (D.l_beg l)), Z.to_nat (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + D.stands (D.l_end l))) = place os n.
Proof.
  intros El. destruct (reads_as s R) as (x & t & X & N & A). destruct (live_of _ _ _ _ N A El) as (l0 & El0 & ->).
  rewrite <- (BodyCount.life_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ _ z (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) (got_of _ _ N A) (fit_of _ _ N A Fh) n l0 El0).
  destruct (proj1 (begins_so s R) _ _ El) as (K & r & q & Eb). unfold HccEarlyRun.life_at, NgxFacts.shift, NgxOctets.base. cbn [ml D.l_beg D.l_tb D.l_end] in *. rewrite Eb. cbn [D.start_in c_ph got CL.c_w scan NgxFacts.starts_at CL.c_d CL.c_pos].
  f_equal; f_equal; [lia|]. unfold D.stands, stands. destruct (c_ph (l_end l0)) as [| | | | | | |[]]; lia.
Qed.
Theorem origin_got n l : nth_error (D.s_lives s) n = Some l -> snd (place os n) <= length (D.s_got s).
Proof.
  intros El. destruct (reads_as s R) as (x & t & X & N & A). destruct (live_of _ _ _ _ N A El) as (l0 & El0 & ->).
  rewrite <- (al_got _ _ A), (nr_got _ _ N). exact (BodyCount.life_got on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ _ z (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) (got_of _ _ N A) (fit_of _ _ N A Fh) n l0 El0).
Qed.
Theorem origin_holds n l a : nth_error (D.s_lives s) n = Some l -> nth_error qs n = Some a -> exists d, Held (D.l_end l) d /\ NgxHF.Corresponds a d.
Proof.
  intros El Ea. destruct (reads_as s R) as (x & t & X & N & A). destruct (live_of _ _ _ _ N A El) as (l0 & El0 & ->).
  exact (BodyCount.life_holds on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ _ z (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) (got_of _ _ N A) (fit_of _ _ N A Fh) n l0 a El0 Ea).
Qed.
End CORR.

(** ** The request that a handler has

    Its header section was read whole; the body may still be arriving.
    Nothing is asked of the count of the body ([BodyCount], DELTA-O13). *)
Lemma handed_length cd s : O.origin_run cd s -> forall o, D.s_cur s = Some o -> D.o_hand o = true -> D.by_length (D.o_c o).
Proof.
  induction 1 as [|s1 s2 R1 I S]; [discriminate|]. destruct S as [S|h b m r S _ _ _]; destruct S; try (subst a); cbn [D.s_cur] in *; intros o1 X Y; try discriminate X; try exact (I _ X Y); injection X as <-; cbn [D.o_hand D.o_c] in *; try discriminate Y; try exact (I _ eq_refl Y); try assumption.
Qed.
Section HAND.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Variables (os : list bytes) (qs : list request).
Hypothesis Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs.
Theorem origin_hand s z o : O.origin_run (ocd V Call Disp PCall KR IR BR CR K0 Expects) s -> enc (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_hand o = true ->
  exists a s2 d, nth_error qs (D.now s) = Some a /\ Held s2 d /\ NgxHF.Corresponds a d /\ c_rq s2 = c_rq (D.o_c o) /\ c_ls s2 = c_ls (D.o_c o).
Proof.
  intros R Ew Eo Ho. destruct (reads_as V Call Disp PCall KR IR BR CR K0 Expects s R) as (x & t & X & N & A). pose proof (got_of os s z Ew x t N A) as Gx. pose proof (fit_of os s x t N A (fitting_origin os _ _ R)) as Fx. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ x X) as El.
  pose proof (al_cur _ _ A) as C1. rewrite (nr_cur _ _ N), Eo in C1. unfold x_j in C1. destruct (j_cur (i_j (x_i x))) as [o0|] eqn:E0; [|discriminate C1]. cbn [option_map] in C1. injection C1 as Q1 Q2 Q3 Q4 _ Q5 _ _ _.
  assert (Ll : length (D.s_lives s) = length (j_lives (i_j (x_i x)))) by (rewrite <- (al_lives _ _ A), (nr_lives _ _ N), length_map; reflexivity).
  unfold D.now. rewrite Eo. destruct (D.o_left o) eqn:Lo.
  - destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ El) as (i' & E' & L & Ls & Gt & Cu). pose proof Cu as Cu0. rewrite E0 in Cu. destruct Cu as (o' & Eo' & B1 & B2 & B3 & _).
    rewrite <- Gt in Gx. destruct (BodyCount.hand_klog on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os i' E' z o' L Gx (BodyCount.fit_same os _ _ Ls Cu0 Fx)) as (a & s2 & d & Ea & H & Co & G1 & G2); [|exact Eo'|congruence|congruence|].
    + intros o1 X1 _. rewrite Eo' in X1. injection X1 as <-. rewrite B1, Q1. pose proof (handed_length _ _ R o Eo Ho) as By. unfold D.by_length in By. unfold scan.
      destruct (c_ph (D.o_c o)) as [| | | | |c0| |e]; try contradiction; [split; [discriminate|exact Logic.I]|]. destruct e; try contradiction. split; [discriminate|exact Logic.I].
    + exists a, s2, d. rewrite Ll, <- Ls. split; [exact Ea|]. split; [exact H|]. split; [exact Co|]. rewrite G1, G2, B1, Q1. auto.
  - destruct (elog_done Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ _ El E0 ltac:(congruence)) as (_ & ls & l & E1 & E2). rewrite Ll, E1, length_app, Nat.add_comm. cbn [length Nat.add pred].
    pose proof (origin_few V Call Disp PCall KR IR BR CR K0 Expects on CS IRm BRm BRi CRm Xf os qs Os s z R Ew) as Fw. rewrite Ll, E1, length_app in Fw. cbn [length] in Fw. rewrite (Forall2_length Os) in Fw.
    destruct (nth_some qs (length ls) ltac:(lia)) as (a & Ea). destruct (BodyCount.life_holds on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os _ _ z El Gx Fx (length ls) l a) as (d & H & Co); [rewrite E1, nth_error_app2, Nat.sub_diag by lia; reflexivity|exact Ea|].
    exists a, (D.o_c o), d. rewrite E2, Q1 in H. auto.
Qed.
End HAND.
