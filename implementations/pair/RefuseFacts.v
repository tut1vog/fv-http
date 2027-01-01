(** * DELTA-D1-A (file RefuseFacts): what a state says of each transaction, and
      where each octet of an answer is from, with refusals

    A transaction is a client [k] and the number [j] of a request on its
    connection.  Everything here is read from one state of
    [RefuseWorld.phist_r], or from one step; nothing asks what comes later.

    - [answered_one], [answered_stays] (D1-04, D1-07): a transaction has at most
      one answer with one maker, and later steps do not change it;
    - [on_its_way] (D1-04): while nginx waits for the response to a request
      that it has sent, the state names the connection and the place of the
      attempt there, and the client that it was sent for;
    - [not_yet] (D1-06, D1-07): in that time, and before, the transaction has
      no answer, so nobody is its maker: it is not decided;
    - [gives_all], [gives_text] (D1-06): each step that gives a client octets has
      an account of each octet: nginx's own, copied from a place on a
      connection, or made from octets at some places there;
    - [refusal_own]: the page of a refusal by the proxy is its own in every
      octet;
    - [each_octet]: each octet that a client was given was put there at one
      step, with one such account.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From FvHttp Require Import HFClientConn.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require PassOn.
From IVPair Require Import ClientRun PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld TakenFrom.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Pwide := (pwide cd host).
Local Abbreviation wrun := (wrun cd host).
Local Abbreviation octs n := (texts (s_resp n)).

(** ** An answer stays where it is, with its number *)
Lemma resp_keeps s s' i e : Pwide s s' -> nth_error (s_resp (p_n s)) i = Some e -> exists e', nth_error (s_resp (p_n s')) i = Some e' /\ e_no e' = e_no e /\ e_final e' = e_final e.
Proof.
  intros W E. assert (Ba : forall s1, Pstep s s1 -> exists e', nth_error (s_resp (p_n s1)) i = Some e' /\ e_no e' = e_no e /\ e_final e' = e_final e).
  { intros s1 S. destruct (on_resp _ _ (proj1 (pstep_onward _ _ _ _ S)) _ _ E) as (_ & e' & A & B & C & _). eauto. }
  destruct (headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & L & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & N & -> & ->)|(s1 & S & _ & A & _)]]]]; cbn [p_n] in *.
  - exact (Ba _ S).
  - destruct (last_fe _ _ _ L) as (x & R & _). exists e. rewrite R, nth_error_app1 by (apply nth_error_Some; congruence). auto.
  - exists e. auto.
  - destruct (nines_facts _ _ _ N) as (o & o' & l & _ & _ & _ & R & _). exists e. rewrite R. auto.
  - destruct (Ba _ S) as (e1 & E1 & N1 & F1). destruct (ev_back _ _ _ _ (al_resp _ _ A) E1) as (e' & E' & Q1 & Q2 & _). exists e'. split; [exact E'|]. split; congruence.
Qed.

(** ** A transaction whose request is on its way (D1-04) *)
Theorem on_its_way s k x c : wrun s -> q_tx (m_cl s k) = Some x -> tx_on (q_tx (m_cl s k)) = Some c -> exists u r a,
  nth_error (m_cs s) c = Some u /\ S r = length (u_att u) /\ nth_error (u_att u) r = Some a /\ a_no a = t_no x /\ a_text a = t_text x /\ nth_error (m_who s c) r = Some k.
Proof.
  intros R Ex O. destruct (po_seen _ _ (wide_all _ _ _ R) k) as (vs & vt & vr & pl & A). pose proof (xw_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ A)) as G. pose proof (se_tx _ _ _ _ _ _ _ _ _ A) as Ht. rewrite O in Ht. destruct Ht as (v & b & u & Pv & Vv & Cc & Et).
  rewrite Ex in O, Et. cbn [moved option_map] in Et. destruct (iv_conn _ _ (go_inv _ _ G) _ _ Vv) as ((l & a & q & (Ea & _) & H & _) & _). cbn [p_tx] in H.
  assert (Ov : tx_on vt = Some v) by (rewrite Et; unfold tx_on in *; cbn [t_ph] in *; destruct (t_ph x); cbn in *; congruence). destruct (H _ Et Ov) as (_ & H1 & H2). cbn [t_no t_text] in H1, H2.
  exists (sh b u), (length (u_att b) + length l), (sh_att b a). split; [exact Cc|]. cbn [sh u_att]. rewrite Ea, map_app, !length_app, length_map. cbn [length]. split; [cbn; lia|]. split.
  { rewrite nth_error_app2 by lia. replace (length (u_att b) + length l - length (u_att b)) with (length (map (sh_att b) l)) by (rewrite length_map; lia). rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  split; [exact H1|]. split; [exact H2|]. apply (se_who _ _ _ _ _ _ _ _ _ A _ _ _ _ _ Pv Vv). rewrite Ea, length_app. cbn. lia.
Qed.

(** ** Each octet of an answer (D1-06) *)
(** What a step writes, with where it is from.  [PtStep] is the account of
    [TakenFrom]; the rest is what a proxy that refuses does besides. *)
Inductive gives (p p' : pst) : nat -> nat -> atext -> Prop :=
| PtStep c b t : Pstep p p' -> wrote cd p p' c b t -> gives p p' c b t
| PtLast x : last cd (p_n p) (p_n p') -> ~ NgxEnds.Nine (p_n p) -> octs (p_n p') = octs (p_n p) ++ x -> gives p p' 0 0 (own_ x)
| PtNine x : ServesNine (p_n p) -> own9 (p_n p) (p_n p') -> octs (p_n p') = octs (p_n p) ++ x -> gives p p' 0 0 (own_ x)
| PtNone : octs (p_n p') = octs (p_n p) -> gives p p' 0 0 [].
Lemma nine_text b u n n' : answer9 b u n n' -> octs n' = octs n ++ b.
Proof. intros A. destruct A. cbn [s_resp]. rewrite texts_app. f_equal. unfold texts. cbn. apply app_nil_r. Qed.
Theorem gives_all p p' : Pwide p p' -> exists c b t, gives p p' c b t.
Proof.
  intros W. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh Go Lt Ea|n n' cs sr N|n n' cs sr no x p0 k0 ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f Aw|n n' cs sr N O|n n' cs sr no x p0 k0 ca u N E O|n n' cs sr no x p0 N O].
  - destruct (wrote_all _ _ _ _ S) as (c & b & t & Wr). exists c, b, t. exact (PtStep _ _ _ _ _ S Wr).
  - destruct (last_fe _ _ _ L) as (x & R & _). exists 0, 0, (own_ x). apply PtLast; [exact L|exact N|]. cbn [p_n]. rewrite R, texts_app. f_equal. unfold texts. cbn. apply app_nil_r.
  - exists 0, 0, []. apply PtNone. reflexivity.
  - destruct (nines_facts _ _ _ N) as (o & o' & l & _ & _ & _ & R & _). exists 0, 0, []. apply PtNone. cbn [p_n]. now rewrite R.
  - exists 0, 0, []. apply PtNone. cbn [p_n]. rewrite (nine_text _ _ _ _ Aw). apply app_nil_r.
  - destruct O as (m & r & A & X). exists 0, 0, (own_ (r_body r)). apply PtNine; [exact N|exists m, r; auto|exact (nine_text _ _ _ _ A)].
  - destruct O as (m & r & A & X). exists 0, 0, (own_ (r_body r)). apply PtNine; [exact N|exists m, r; auto|exact (nine_text _ _ _ _ A)].
  - destruct O as (m & r & A & X). exists 0, 0, (own_ (r_body r)). apply PtNine; [exact N|exists m, r; auto|exact (nine_text _ _ _ _ A)].
Qed.
Theorem gives_text p p' c b t : gives p p' c b t -> octs (p_n p') = octs (p_n p) ++ plain t.
Proof. intros [c0 b0 t0 _ W|x _ _ E|x _ _ E|E]; [exact (wrote_text _ _ _ _ _ _ W)|rewrite plain_own; exact E|rewrite plain_own; exact E|rewrite E; symmetry; apply app_nil_r]. Qed.
(** An octet that was copied is the one that lies there. *)
Theorem gives_copy p p' c b t i y q : gives p p' c b t -> nth_error t i = Some (y, Copy q) -> exists u z, nth_error (p_cs p) c = Some u /\ nth_error (u_got u) (b + q) = Some z /\ zo z = y.
Proof.
  intros [c0 b0 t0 _ W|x _ _ _|x _ _ _|_] E; [exact (wrote_copy _ _ _ _ _ _ _ _ _ W E)|discriminate (own_at _ _ _ _ E)|discriminate (own_at _ _ _ _ E)|destruct i; discriminate E].
Qed.
(** The step of a refusal: each octet is nginx's own, and the text is its
    page for the status that the rule of the refusal names. *)
Lemma last_cur n n' : last cd n n' -> exists x, s_cur n = Some x /\ o_hand x = false /\ o_sent x = false /\ length (s_resp n') = S (length (s_resp n)).
Proof. intros L. destruct L; cbn [s_cur s_resp]; rewrite length_app; cbn; eexists; (split; [reflexivity|]); repeat split; lia. Qed.
Lemma last_no_step n n' cs sr sr' : last cd n n' -> ~ Pstep (P n cs None sr) (P n' cs None sr').
Proof.
  intros L S. destruct (last_closing _ _ _ L) as (o & E & H & _ & So & _).
  destruct (last_cur _ _ L) as (x & Ex & Hx & Sx & Lr). inversion S; subst.
  - match goal with A : side _ _ _ |- _ => pose proof (side_fe _ _ _ A) as Fe end. destruct (last_fe _ _ _ L) as (y & R & _). pose proof (proj1 (Fe (length (s_resp n)) (OutEv (length (s_lives n)) true y Whole))) as Q.
    destruct Q as (Q & _); [split; [rewrite R, nth_error_app2, Nat.sub_diag by lia; reflexivity|reflexivity]|]. apply nth_error_Some_lt in Q. lia.
  - match goal with A : own _ _ |- _ => destruct A as (h & b & m & r & A & _); destruct A; cbn in Ex; injection Ex as <-; discriminate Hx end.
  - lia.
  - lia.
Qed.
Lemma last_writes n n' : last cd n n' -> ~ NgxEnds.Nine n -> exists x, x <> [] /\ octs n' = octs n ++ x.
Proof.
  intros L N. destruct L as [s0 s1 z0 hd0 nine0 kp bg at0 tb nx out g w t0 ls E0 F h b1 r0 H1 H2 H3 H4 H5 H6 H7|]; [|exfalso; apply N; do 2 eexists; split; [reflexivity|]; split; [reflexivity|eassumption]].
  cbn [s_resp]. exists (h ++ b1). split; [intros Q; apply app_eq_nil in Q as (Q & _); contradiction|]. rewrite texts_app. f_equal. unfold texts. cbn. apply app_nil_r.
Qed.
Theorem refusal_own s k s' c b t : Refuses cd s k s' -> gives (as_one s k) (as_one s' k) c b t -> exists s2 z hd nine r o, t = own_ (refusal hd nine r) /\
  s_cur (q_n (m_cl s k)) = Some o /\ refuses cd (o_c o) s2 z hd nine /\ r_code r = z /\ 400 <= z.
Proof.
  intros Rf Pt. pose proof Rf as (n' & L & N & T & Es). destruct (refusal_apart _ _ _ _ Rf) as ((e & s2 & z & hd & nine & r & o & E1 & _ & _ & _ & _ & Eo & Hr & _ & Hz & Ge & _ & Et) & _). cbv zeta in *.
  assert (Ot : octs (q_n (m_cl s' k)) = octs (q_n (m_cl s k)) ++ refusal hd nine r) by (rewrite E1, texts_app, <- Et; f_equal; unfold texts; cbn; apply app_nil_r).
  assert (Ea : as_one s' k = P n' (m_cs s) None (q_src (m_cl s k) ++ [(length (s_resp (q_n (m_cl s k))), None)])) by (rewrite Es; unfold as_one; rewrite after_at; reflexivity).
  exists s2, z, hd, nine, r, o. split; [|auto]. destruct Pt as [c0 b0 t0 S _|x _ _ E|x V _ _|E].
  - exfalso. rewrite Ea in S. unfold as_one in S. rewrite T in S. exact (last_no_step _ _ _ _ _ L S).
  - cbn [as_one p_n] in E. rewrite Ot in E. apply app_inv_head in E as <-. reflexivity.
  - exfalso. destruct V as (y & v & Ey & Hy & _). destruct (last_cur _ _ L) as (y' & Ey' & Hy' & _). cbn [as_one p_n] in Ey. congruence.
  - exfalso. destruct (last_writes _ _ L N) as (x & Nx & Ex). rewrite Ea in E. cbn [as_one p_n] in E. rewrite Ex in E. apply Nx. apply (app_inv_head (octs (q_n (m_cl s k)))). rewrite app_nil_r. exact E.
Qed.
End PROXY.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : code) (hostv : bytes).
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation hist := (phist_r cc cd1 cd2 hostv).
Local Abbreviation Basic := (Basic_r cd1 cd2 hostv).
Local Abbreviation side_ w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation octs w k := (texts (s_resp (side_ w k))).
(** Transaction [(k, j)] has an answer at this moment, and [x] made it. *)
Definition Answered (w : world) (k j : nat) (x : maker) : Prop := exists i e, nth_error (s_resp (side_ w k)) i = Some e /\ e_final e = true /\ e_no e = j /\ made_by w k i x.
Theorem answered_one w k j x y : Basic w -> Answered w k j x -> Answered w k j y -> x = y.
Proof.
  intros B (i & e & E & F & N & M) (i' & e' & E' & F' & N' & M'). destruct (wide_client _ _ _ k (br_px _ _ _ _ B)) as (vs & vt & vr & _ & G).
  destruct (DMJoint.PassOn.good_numbered _ _ G) as (kn & Nm). cbn [p_n] in Nm. assert (i = i') as <- by exact (place_one _ _ _ _ _ _ Nm (conj E F) (conj E' F') (eq_trans N (eq_sym N'))). exact (made_one _ _ _ _ _ _ _ _ B M M').
Qed.
(** Each final answer that there is belongs to a transaction. *)
Theorem answered_all w k i e : Basic w -> nth_error (s_resp (side_ w k)) i = Some e -> e_final e = true -> exists x, Answered w k (e_no e) x.
Proof. intros B E F. destruct (made_known _ _ _ _ _ _ _ B E F) as (x & M). exists x, i, e. auto. Qed.
Lemma answered_step w w' k j x : pstep_r cc cd1 cd2 hostv w w' -> Answered w k j x -> Answered w' k j x.
Proof.
  intros S (i & e & E & F & N & M). pose proof (fact_step _ _ _ _ _ _ _ _ _ S M) as M'. destruct S as [k0 e0 k' _ _ _|k0 p' W _ _ _|c u o' _ _ _]; cbn [w_px] in *; try (exists i, e; solve [auto]).
  destruct (Nat.eq_dec k k0) as [->|Ne]; [|exists i, e; cbn [w_px]; rewrite after_off by exact Ne; auto].
  destruct (resp_keeps _ _ _ _ _ _ W E) as (e' & E' & N' & F'). exists i, e'. cbn [w_px]. rewrite after_at. cbn [q_n]. split; [exact E'|]. split; [congruence|]. split; [congruence|exact M'].
Qed.
Theorem answered_stays h M n m k j x : hist h M -> n <= m -> m <= M -> Answered (h n) k j x -> Answered (h m) k j x.
Proof. intros H L Lm A. induction L as [|m L IH]; [exact A|]. exact (answered_step _ _ _ _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia)) (IH ltac:(lia))). Qed.
(** Two moments of one execution never name two makers. *)
Corollary answered_same h M n m k j x y : hist h M -> n <= M -> m <= M -> Answered (h n) k j x -> Answered (h m) k j y -> x = y.
Proof.
  intros H Ln Lm A A'. destruct (Nat.le_ge_cases n m) as [L|L].
  - exact (answered_one _ _ _ _ _ (basic_wide _ _ _ _ h M m H Lm) (answered_stays _ _ _ _ _ _ _ H L Lm A) A').
  - exact (answered_one _ _ _ _ _ (basic_wide _ _ _ _ h M n H Ln) A (answered_stays _ _ _ _ _ _ _ H L Ln A')).
Qed.
(** While nginx looks for a connection or waits for the head of a response,
    the transaction has no answer and no maker. *)
Theorem not_yet w k x : Basic w -> q_tx (m_cl (w_px w) k) = Some x -> match t_ph x with TWait | THead _ _ => True | _ => False end -> forall y, ~ Answered w k (t_no x) y.
Proof.
  intros B Ex Ph y (i & e & E & F & N & _). destruct (po_seen _ _ (wide_all _ _ _ (br_px _ _ _ _ B)) k) as (vs & vt & vr & pl & A). pose proof (xw_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ A)) as G.
  pose proof (se_tx _ _ _ _ _ _ _ _ _ A) as Ht. assert (V : exists x', vt = Some x' /\ t_no x' = t_no x /\ match t_ph x' with TWait | THead _ _ => True | _ => False end).
  { rewrite Ex in Ht. destruct (tx_on (Some x)) as [c|]; [destruct Ht as (v & _ & _ & _ & _ & _ & ->)|subst vt; eauto]. eexists. split; [reflexivity|]. split; [reflexivity|]. cbn [t_ph]. destruct (t_ph x); cbn; auto. }
  destruct V as (x' & Ev & N' & Ph'). destruct (iv_tx _ _ (go_inv _ _ G) _ Ev) as (_ & _ & _ & Aw). assert (Aw' : Awaits (side_ w k) (t_no x)) by (rewrite <- N'; destruct (t_ph x'); [exact Aw|exact Aw|destruct Ph'|destruct Ph']).
  destruct Aw' as (o & Eo & Lo & So & Ho & No). destruct (go_turns _ _ G) as [T|((o' & Eo' & Ho' & _) & _)]; cbn [p_n] in *; [|congruence].
  assert (I : In (e_no e) (map e_no (finals (side_ w k)))) by (apply in_map, filter_In; split; [exact (nth_error_In _ _ E)|exact F]). rewrite (tu_no _ T) in I. apply in_seq in I. unfold given in I. rewrite Eo, So in I. lia.
Qed.

(** ** Octet by octet along an execution *)
Definition Put_at (h : nat -> world) (n k p c b : nat) (y : byte) (f : from) : Prop := exists t i, gives cd1 (zs hostv) (as_one (w_px (h n)) k) (as_one (w_px (h (S n))) k) c b t /\ p = length (octs (h n) k) + i /\ nth_error t i = Some (y, f).
Lemma octs_grow w w' k : pstep_r cc cd1 cd2 hostv w w' -> exists x, octs w' k = octs w k ++ x.
Proof.
  intros S. destruct S as [k0 e0 k' _ _ _|k0 p' W _ _ _|c u o' _ _ _]; cbn [w_px]; try (exists []; symmetry; apply app_nil_r).
  destruct (Nat.eq_dec k k0) as [->|Ne]; [|rewrite after_off by exact Ne; exists []; symmetry; apply app_nil_r]. rewrite after_at. cbn [q_n]. destruct (gives_all _ _ _ _ W) as (c & b & t & P0). exists (plain t). exact (gives_text _ _ _ _ _ _ _ P0).
Qed.
Theorem each_octet h M k p : hist h M -> p < length (octs (h M) k) -> exists n c b y f, n < M /\ Put_at h n k p c b y f /\ nth_error (octs (h M) k) p = Some y.
Proof.
  intros H. assert (Go : forall m, m <= M -> p < length (octs (h m) k) -> exists n c b y f, n < m /\ Put_at h n k p c b y f /\ nth_error (octs (h m) k) p = Some y); [|exact (Go M (le_n M))].
  induction m as [|m IH]; intros Lm Lp; [rewrite (sw_px _ (Hist.hi_start _ _ _ _ H)) in Lp; cbn in Lp; lia|]. pose proof (Hist.hi_step _ _ _ _ H m Lm) as S.
  destruct (octs_grow _ _ k S) as (x & Ex). destruct (Nat.lt_ge_cases p (length (octs (h m) k))) as [Lt|Ge].
  { destruct (IH ltac:(lia) Lt) as (n & c & b & y & f & Ln & T & E). exists n, c, b, y, f. split; [lia|]. split; [exact T|]. rewrite Ex, nth_error_app1 by exact Lt. exact E. }
  assert (Z : exists c b t, gives cd1 (zs hostv) (as_one (w_px (h m)) k) (as_one (w_px (h (Datatypes.S m))) k) c b t).
  { remember (h m) as w eqn:Ew. remember (h (Datatypes.S m)) as w' eqn:Ew'. destruct S as [k0 e0 k' _ _ _|k0 p' W _ _ _|c u o' _ _ _]; cbn [w_px] in *; try (exfalso; lia).
    destruct (Nat.eq_dec k k0) as [->|Ne]; [|rewrite after_off in Lp by exact Ne; exfalso; lia]. destruct (gives_all _ _ _ _ W) as (c & b & t & P0). exists c, b, t. replace (as_one (after (w_px w) k0 p') k0) with p'; [exact P0|]. unfold as_one. rewrite after_at. now destruct p'. }
  destruct Z as (c & b & t & P0). pose proof (gives_text _ _ _ _ _ _ _ P0) as Tx. cbn [as_one p_n] in Tx. rewrite Tx, length_app in Lp. unfold plain in Lp. rewrite length_map in Lp.
  destruct (nth_error t (p - length (octs (h m) k))) as [(y & f)|] eqn:Et; [|apply nth_error_None in Et; lia]. exists m, c, b, y, f. split; [lia|]. split; [exists t, (p - length (octs (h m) k)); split; [exact P0|]; split; [lia|exact Et]|].
  rewrite Tx, nth_error_app2 by exact Ge. unfold plain. rewrite nth_error_map, Et. reflexivity.
Qed.
End WORLD.
