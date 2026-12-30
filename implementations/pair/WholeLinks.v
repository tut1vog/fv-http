(** * IV1255-IV1257 (file WholeLinks): nginx in front of nginx, judged by
      SD 2.1

    This is another statement than [WholeSafe.whole_safe], which is of SD 2.0
    and stays as it is.  There a response of the proxy has one origin, given
    by where it begins.  Here every octet has its own.

    [h] is a history of a client, the proxy, the network and the origin
    ([ClientRun.whist]).  With it is put on record
    - [taken_w]: for an octet that the proxy makes at the moment [k], all
      octets that it took from the buffers of its server connections in that
      step ([ConnDrawn.drawn]).  This is what was done to the buffers.  It is
      not read off the request at hand, and nothing says that it is right;
    - [sent_w]: for a request that the proxy begins on a connection, the
      request of the client that was at hand when that request was made
      ([NgxProxy.t_no], kept in [a_no]).

    - [whole_possible], [whole_run] (IV1255): the history with these records
      is an execution of [TRLink.JRun], for any number [N] of server
      connections that are looked at, at least one;
    - [whole_chained] (IV1256): all is on record, and it is of what the proxy
      has it for;
    - [whole_sd21] (IV1257): no desync, in the sense of SD 2.1, at any moment.
      [whole_core21]: the frozen core of the facts holds.  [whole_source]:
      each octet that the client uses for request [i] has its list of octets
      on record, and each of these was made by the origin for a request that
      the proxy had sent for [i].  An octet of nginx's own has the empty list.
    The connections are the sides [ConnSide.conn_side], for execution that
    goes on while it writes.  That [TRLinks.pledge1] judges the same is not
    proved (IV-O605), so this is a result about that side.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRLinkDuty.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide ConnRun ConnDrawn WholeConn LinkRun.
From IVPair Require PairInst PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation says := (Whole_says c cd1 cd2 hostv).
Local Abbreviation px w := (jo_px (w_j (w : whole))).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).

Definition sent_w (h : nat -> whole) (k u j : nat) : option (TROrigin.Origin nat) := option_map (@TROrigin.ClientRequest nat) (sent_for (px (h k)) u j).
Definition taken_w (h : nat -> whole) (k : nat) : list (nat * (unit * nat)) := match k with 0 => [] | S k' => drawn (px (h k')) (px (h k)) end.
Definition front_ := front c cd1 cd2 hostv.
Definition rear_ := rear c cd1 cd2 hostv.
(** The events of the first [n] moments, with the records. *)
Definition whole_links (N : nat) (h : nat -> whole) (n : nat) : list (TRLink.jev front_ rear_) :=
  links whole says (wstart cd1 cd2 hostv) (wstep c cd1 cd2 hostv) Dom is_down is_up h N (sent_w h) (fun k _ => Some (taken_w h k)) n.

Lemma begun_px (w : whole) u j : Begun_at whole says u j w <-> exists a, on_conn (px w) u None (fun v => nth_error (X.u_att v) j) = Some a.
Proof.
  assert (Q : forall x z, says w (Put (Line (Up u) ToServer) j x z Complete true) <-> on_conn (px w) u None (fun v => att_at v j) = Some (x, z, Complete, true)).
  { intros x z. split; [intros [Y|Y]; [|destruct Y]; destruct u; exact Y|intros Y; left; destruct u; exact Y]. }
  unfold Begun_at. split.
  - intros (x & z & Y). apply Q in Y. unfold on_conn, att_at in *. destruct (nth_error (X.p_cs (px w)) u) as [v|]; [|discriminate Y]. destruct (nth_error (X.u_att v) j) as [a|]; [eauto|discriminate Y].
  - intros (a & Y). do 2 eexists. apply Q. unfold on_conn, att_at in *. destruct (nth_error (X.p_cs (px w)) u) as [v|]; [|discriminate Y]. rewrite Y. reflexivity.
Qed.
Lemma sent_begun (w : whole) u j : Begun_at whole says u j w -> exists i, sent_for (px w) u j = Some i.
Proof. intros B. apply begun_px in B as (a & E). unfold sent_for, on_conn in *. destruct (nth_error (X.p_cs (px w)) u) as [v|]; [|discriminate E]. rewrite E. eexists. reflexivity. Qed.
Lemma made_px (w : whole) p : Made_at_ whole says p w <-> p < len (texts (D.s_resp (X.p_n (px w)))).
Proof. unfold Made_at_. split; [intros [Y|Y]; [exact Y|destruct Y]|intros Y; left; exact Y]. Qed.
(** What a step does to the proxy: nothing, or it is a step of the proxy, and
    then the client did nothing. *)
Lemma step_px w w' : wstep c cd1 cd2 hostv w w' -> px w' = px w \/ (X.pstep cd1 (zs hostv) (px w) (px w') /\ w_t w' = w_t w).
Proof. intros [e k' _ _ _|j' S]; [left; reflexivity|]. destruct S; [destruct H|right; split; [assumption|reflexivity]|left; reflexivity|left; reflexivity]. Qed.

Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation dom := (do_k c cd1 cd2 hostv h M H Do).
Lemma prun_k k : k <= M -> X.prun cd1 (zs hostv) (px (h k)). Proof. intros K. exact (dom_proxy _ _ _ _ (dom k K)). Qed.
Lemma goes_w : Goes_on whole (wstart cd1 cd2 hostv) (wstep c cd1 cd2 hostv) Dom (seen whole h (S M)).
Proof.
  assert (N : forall k s, nth_error (seen whole h (S M)) k = Some s -> k <= M /\ s = h k).
  { intros k s E. unfold seen in E. assert (K : k < S M) by (assert (Y : k < len (map h (seq 0 (S M)))) by (apply nth_error_Some; congruence); rewrite length_map, length_seq in Y; exact Y).
    split; [lia|]. rewrite nth_error_map, (nth_error_nth' _ 0) in E by (rewrite length_seq; exact K). cbn [option_map] in E. rewrite seq_nth in E by exact K. injection E as <-. reflexivity. }
  constructor.
  - intros s E. apply N in E as (_ & ->). exact (hi_start _ _ _ _ H).
  - intros k s s' E E'. apply N in E as (_ & ->), E' as (K & ->). exact (hi_step _ _ _ _ H k ltac:(lia)).
  - intros s I. apply In_nth_error in I as (k & E). apply N in E as (K & ->). exact (dom k K).
Qed.
Lemma none_first u j : ~ Begun_at whole says u j (h 0).
Proof.
  intros B. apply begun_px in B as (a & E). destruct (hi_start _ _ _ _ H) as (_ & _ & (p & o & Ip & _ & _ & Ej)). rewrite Ej in E. cbn in Ip. subst p. unfold on_conn in E. cbn in E. destruct u; discriminate E.
Qed.
(** The client had begun the request before the proxy begins one for it. *)
Lemma asked_before k u j i : k <= M -> sent_for (px (h k)) u j = Some i -> Newly whole h (Begun_at whole says u j) k -> exists k' x z, k' < k /\ says (h k') (Put from_client i x z Complete true).
Proof.
  intros K E (B & No). destruct k as [|k]; [destruct (none_first _ _ B)|]. destruct (step_px _ _ (hi_step _ _ _ _ H k ltac:(lia))) as [Q|(_ & Q)].
  - destruct (No k ltac:(lia)). apply begun_px. rewrite <- Q. apply begun_px. exact B.
  - pose proof (hist_front _ _ _ _ _ K H) as H1. pose proof (wrun_joint c cd1 cd2 hostv h _ H1) as Hj.
    destruct (PairCover.behalf_place cd1 cd2 hostv Free [] (fun k => w_j (h k)) (S k) Hj (proj1 (dom _ K)) (S k) u j i) as (a & z & q & _ & (k2 & z2 & g & fin & (K2 & G))); [split; [apply le_n|exact E]|].
    destruct (WholeLined.asked_is cd1 cd2 hostv Ct1 (h k2) (jo_k c cd1 cd2 hostv h M H k2 ltac:(lia)) (dom k2 ltac:(lia)) _ _ _ _ _ G) as (x & Ei & _).
    destruct (client_along c cd1 cd2 hostv h M H k2 (S k) K2 K) as ((y & Ey) & _). exists k. do 2 eexists. split; [lia|]. refine (proj2 (put_client c cd1 cd2 hostv h M k i x ltac:(lia) _)). rewrite <- Q, Ey. apply nth_app. exact Ei.
Qed.
Lemma taken_step k u y q : k <= M -> In (u, (y, q)) (taken_w h k) -> exists k', k = S k' /\ X.pstep cd1 (zs hostv) (px (h k')) (px (h k)) /\ In (u, (y, q)) (drawn (px (h k')) (px (h k))).
Proof.
  intros K I. destruct k as [|k]; [destruct I|]. exists k. split; [reflexivity|]. split; [|exact I]. destruct (step_px _ _ (hi_step _ _ _ _ H k ltac:(lia))) as [Q|(S & _)]; [|exact S]. exfalso. cbn [taken_w] in I. rewrite drawn_same in I by (rewrite Q; reflexivity). destruct I.
Qed.
(** The first octet of a response that was made from one upstream was taken
    from something: the lists are not all empty. *)
Theorem source_first i u m : says (h M) (Source i u m) -> exists a z g fin, says (h M) (Put to_client i a z g fin) /\ forall k, k <= M -> Newly whole h (Made_at_ whole says a) k -> exists q, In (u, (tt, q)) (taken_w h k).
Proof.
  intros [So|[]]. unfold PairFacts.jsays in So. cbn [PairFacts.says] in So. pose proof (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) as L.
  destruct (XL.so_of _ _ _ (proj1 (XL.px_src _ _ _ (prun_k M (le_n M)))) _ _ _ So) as (e & _ & (Ee & Fe) & _ & _).
  assert (P : says (h M) (Put to_client i (upto (D.s_resp (X.p_n (px (h M)))) i) (upto (D.s_resp (X.p_n (px (h M)))) (S i)) (grade_of (D.e_upto e)) (D.e_final e))) by (left; unfold PairFacts.jsays; cbn [PairFacts.says put]; unfold resp_at; rewrite Ee; reflexivity).
  do 4 eexists. split; [exact P|]. set (a := upto _ i) in *. set (z := upto _ (S i)) in *. intros k K (Md & No).
  assert (G : forall k f, k <= M -> says (h k) f -> Upto_w c cd1 cd2 hostv h M k f) by (intros k0 f K0 X0; split; assumption).
  assert (Az : a < z) by exact (li_some _ L _ _ _ _ _ _ _ (G M _ (le_n M) P)).
  destruct (cover c cd1 cd2 hostv h M H Do k Down ToClient a (G k _ K Md)) as (i1 & a1 & z1 & g1 & fin1 & P1 & R1).
  assert (i1 = i) as -> by exact (same_number _ L _ _ _ _ _ _ _ _ _ _ _ _ _ a P1 (G M _ (le_n M) P) R1 ltac:(lia)). destruct (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ P1 (G M _ (le_n M) P)) as (-> & ->).
  assert (Rk : forall k0 a0 z0 g0 fin0, Upto_w c cd1 cd2 hostv h M k0 (Put to_client i a0 z0 g0 fin0) -> exists e0, nth_error (D.s_resp (X.p_n (px (h k0)))) i = Some e0 /\ D.e_final e0 = fin0).
  { intros k0 a0 z0 g0 fin0 (_ & [Y|Y]); [|destruct Y]. unfold PairFacts.jsays in Y. cbn [PairFacts.says put] in Y. unfold resp_at in Y. destruct (nth_error (D.s_resp (X.p_n (px (h k0)))) i) as [e0|]; [|discriminate Y]. injection Y as _ _ _ <-. eauto. }
  destruct (Rk _ _ _ _ _ P1) as (e1 & E1 & F1). rewrite Fe in F1.
  destruct k as [|k]; [exfalso; destruct (hi_start _ _ _ _ H) as (_ & _ & (p & o & Ip & _ & _ & Ej)); rewrite Ej in E1; cbn in Ip; subst p; destruct i; discriminate E1|].
  assert (E0 : nth_error (D.s_resp (X.p_n (px (h k)))) i = None).
  { destruct (nth_error (D.s_resp (X.p_n (px (h k)))) i) as [e0|] eqn:E0; [exfalso|reflexivity]. apply (No k (le_n _)).
    assert (P0 : says (h k) (Put to_client i (upto (D.s_resp (X.p_n (px (h k)))) i) (upto (D.s_resp (X.p_n (px (h k)))) (S i)) (grade_of (D.e_upto e0)) (D.e_final e0))) by (left; unfold PairFacts.jsays; cbn [PairFacts.says put]; unfold resp_at; rewrite E0; reflexivity).
    apply (G k _ ltac:(lia)) in P0. pose proof (li_some _ L _ _ _ _ _ _ _ P0). destruct (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ P0 (G M _ (le_n M) P)) as (Q & _). rewrite Q in P0. exact (proj2 (there_made c cd1 cd2 hostv h M H k Down i _ _ _ _ a P0 ltac:(lia))). }
  destruct (step_px _ _ (hi_step _ _ _ _ H k ltac:(lia))) as [Q|(S1 & _)]; [rewrite Q in E1; congruence|].
  pose proof (XL.so_all _ _ _ (proj1 (XL.px_src _ _ _ (prun_k (S k) K))) i e1 (conj E1 F1)) as I1. apply in_map_iff in I1 as ((i2 & x) & Q & I1). cbn in Q. subst i2.
  assert (Lst : forall f, Lasting f = true -> jsays (w_j (h (S k))) f -> jsays (w_j (h M)) f).
  { intros f Lf Y. exact (PairInst.last_so cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M (wrun_joint c cd1 cd2 hostv h M H) (proj1 Do) (S k) f K Y Lf). }
  assert (x = Some (u, m)) as ->.
  { pose proof (XL.so_nd _ _ _ (proj1 (XL.px_src _ _ _ (prun_k M (le_n M))))) as Nd. assert (I2 : In (i, x) (X.p_src (px (h M)))) by (destruct x as [(u' & m')|]; [exact (Lst (Source i u' m') eq_refl I1)|exact (Lst (SelfMade i) eq_refl I1)]).
    clear - Nd I2 So. induction (X.p_src (px (h M))) as [|y l IH]; [destruct So|]. cbn in Nd. apply NoDup_cons_iff in Nd as (N1 & N2). destruct So as [->|So], I2 as [E|I2]; [congruence|exfalso; apply N1; exact (in_map fst _ _ I2)|subst y; exfalso; apply N1; exact (in_map fst _ _ So)|exact (IH So N2 I2)]. }
  exact (head_taken _ _ _ _ _ _ _ _ (prun_k k ltac:(lia)) S1 E0 E1 I1).
Qed.
Variable N : nat.
Hypothesis Np : 0 < N.
(** IV1255 *)
Theorem whole_possible : Possible whole says h N (sent_w h) (fun k _ => Some (taken_w h k)) (S M).
Proof.
  constructor.
  - intros k u j i K U E Nw. unfold sent_w in E. destruct (sent_for (px (h k)) u j) as [i'|] eqn:E'; [|discriminate E]. injection E as ->. exact (asked_before k u j i ltac:(lia) E' Nw).
  - intros k p l u y q K E I Nw. injection E as <-. destruct (taken_step k u y q ltac:(lia) I) as (k' & -> & S & I'). destruct (drawn_there _ _ _ _ _ _ _ (prun_k k' ltac:(lia)) S I') as (v & Ev & L).
    assert (u = 0) as ->. { destruct u as [|u]; [reflexivity|]. rewrite (PairInst.later_empty _ _ _ _ _ _ _ _ (proj1 (dom (Datatypes.S k') ltac:(lia))) Ev) in L. cbn in L. lia. }
    split; [exact Np|]. exists (Datatypes.S k'). split; [apply le_n|]. left. unfold PairFacts.jsays. cbn [PairFacts.says arrived]. unfold on_conn. rewrite Ev. exact L.
Qed.
(** IV1256 *)
Theorem whole_chained : Chained whole says h N (sent_w h) (fun k _ => Some (taken_w h k)) (S M).
Proof.
  constructor.
  - intros k p K (Md & No). eexists. split; [reflexivity|]. intros u y q I. destruct (taken_step k u y q ltac:(lia) I) as (k' & -> & S & I').
    apply made_px in Md. assert (L : ~ p < len (texts (D.s_resp (X.p_n (px (h k')))))) by (intros L; exact (No k' ltac:(lia) (proj2 (made_px _ _) L))).
    destruct (step_drawn _ _ _ _ p u y q (prun_k k' ltac:(lia)) S ltac:(lia) I') as (i & m & v & r & Is & (Li & Lp) & Ev & Er & Hr).
    destruct (nth_error (D.s_resp (X.p_n (px (h (Datatypes.S k'))))) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
    exists i, m. do 8 eexists. split; [left; unfold PairFacts.jsays; cbn [PairFacts.says put]; unfold resp_at; rewrite Ee; reflexivity|]. split; [exact Lp|]. split; [left; exact Is|].
    assert (Rd : on_conn (px (h (Datatypes.S k'))) u None (fun v => rd_at v m) = Some (X.r_beg r, NgxProxyOctets.rd_to v r, match X.r_end r with Some _ => Complete | None => if X.u_open v then SoFar else GivenUp end, X.r_fin r)) by (unfold on_conn, rd_at; rewrite Ev, Er; reflexivity).
    split; [left; unfold PairFacts.jsays; cbn [PairFacts.says got]; destruct u; exact Rd|exact Hr].
  - intros k u j K U (B & _). destruct (sent_begun _ _ _ B) as (i & E). exists i. unfold sent_w. rewrite E. split; [reflexivity|]. left. exact E.
Qed.

Local Abbreviation Ls := (whole_lin c cd1 cd2 hostv Ct1 Ct2 Nh Ex).
Local Abbreviation Fs := (fun l u R _ => whole_fir c cd1 cd2 hostv Ct1 Ct2 Nh Ex l u R).
Local Abbreviation Da := (whole_dask c cd1 cd2 hostv).
Local Abbreviation Dg := (whole_dgen c cd1 cd2 hostv).
Local Abbreviation Ou := (fun u => ex_intro _ u eq_refl : is_up (Up u)).
Theorem whole_run n : n <= S M -> TRLink.JRun front_ rear_ (whole_links N h n).
Proof. exact (links_run _ _ _ _ _ is_down is_up Ls Fs h N _ _ (S M) goes_w eq_refl Ou whole_possible n). Qed.
Theorem whole_record n : n <= S M -> TRLink.On_record front_ rear_ (whole_links N h n).
Proof. exact (links_record _ _ _ _ _ is_down is_up Ls Fs h N _ _ (S M) goes_w eq_refl whole_chained n). Qed.
(** IV1257 *)
Theorem whole_sd21 n : n <= S M -> ~ TRLink.Link_desync front_ rear_ (whole_links N h n).
Proof. exact (links_right _ _ _ _ _ is_down is_up Ls Fs Da Dg h N _ _ (S M) goes_w eq_refl Ou whole_possible whole_chained n). Qed.
Theorem whole_core21 n : n <= S M -> TRCommon.Core (TRLink.Link_facts front_ rear_ (whole_links N h n)).
Proof. exact (links_core _ _ _ _ _ is_down is_up Ls Fs Da Dg h N _ _ (S M) goes_w eq_refl Ou whole_possible whole_chained n). Qed.
Theorem whole_source n x p i : n <= S M -> TRRelay.s_takes (TRLink.g_side front_ (TRLink.dn front_ rear_ (whole_links N h n))) x p i -> exists l, TRLink.Rec_of front_ rear_ (whole_links N h n) x p (Some l) /\
  forall u y q, In (u, (y, q)) l -> exists q' j, TRRelay.s_for (TRLink.g_side rear_ (TRLink.ups front_ rear_ u (whole_links N h n))) y q q' /\ TRRelay.s_deeds (TRLink.g_side rear_ (TRLink.ups front_ rear_ u (whole_links N h n))) (TRDesync.Asked q' j) /\
    TRLink.snt_ front_ rear_ (whole_links N h n) u j (TROrigin.ClientRequest i).
Proof. exact (links_source _ _ _ _ _ is_down is_up Ls Fs Da Dg h N _ _ (S M) goes_w eq_refl Ou whole_possible whole_chained n x p i). Qed.
End HISTORY.
End WHOLE.
