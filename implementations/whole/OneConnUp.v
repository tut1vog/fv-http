(** * DELTA-IV (B4): the connection to the origin, in the facts of the chain

    For a history of the whole chain ([FrontRun.front_hist]) in the domain of
    [WideWhole], its last state is one of [BodyPair.BodyDomain]
    ([OneDomain.body_at]), so [NgxBook] has a history of [crun] for the first
    connection to the origin.  Here it is said what this one has to do with
    [WideWhole.Both_all], the facts of the chain, moment by moment:

    - [begins_is]: a request begins on that connection in the state exactly
      where the proxy has an attempt of which it has written an octet;
    - [read_came]: what the proxy ever read there as a part of a response is
      among what has come in the history;
    - [up_near]: the history has what [PartLink.Within] asks: no desync, and
      each request and each octet in it is one of which the chain tells.

    Nothing is asked of the connection here, as [RefuseNgx.Kept_b] does.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets.
From FvHttp Require Import RRole HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvHttp Require TRCommon TRDesync TRRelay TRLink TRLinkReal.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree Refused RefusedReads BothRefuse ChunkPass BodyPair.
From DMJoint Require BodyAgree BodyFacts PairFacts.
From DMSource Require EarlyConn.
From DMAttr Require LineCuts ConnRun ConnSide ConnSafe ConnEngine ConnBook ConnUnits ConnReal ConnDuty.
From IVPair Require Import PairLined ClientRun FrontRun RefusedPassed RefusedLined RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole RefuseFirm.
From IVPair Require ConnSide PartLink.
From IVConn Require NgxView NgxBook NgxReal NgxOwn.
From IVWhole Require Import OneDomain.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module BF := DMJoint.BodyFacts.
Module EC := DMSource.EarlyConn.
Module CR := DMAttr.ConnRun.
Module CS := DMAttr.ConnSide.
Module CB := DMAttr.ConnBook.
Module CU := DMAttr.ConnUnits.
Module CL := DMAttr.ConnReal.
Module LC := DMAttr.LineCuts.
Module NK := IVConn.NgxBook.
Module RL := IVConn.NgxReal.
Module PL := IVPair.PartLink.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
(** The kind of connection that [ConnDuty.impl_registers] speaks of. *)
Definition up_engine : TRLink.engine := DMAttr.ConnEngine.conn_engine CB.turned CB.made_once.
Definition up_lawful : TRLink.Lawful up_engine := DMAttr.ConnEngine.conn_lawful CB.turned CB.made_once CB.turned_orderly.

Section STATE.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation Shown := (NK.shown cd1 cd2 hostv).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
(** Attempt [i] of the proxy is on the wire, from octet [q] on. *)
Definition On_wire (p : X.pst) (i q : nat) : Prop := exists x, nth_error (asked p) i = Some x /\ q = X.a_beg x /\ q < len (X.up_gives p).
Lemma begins_is (j : Jt) g i q : Dom j -> Shown j g -> (CL.begins g i q <-> On_wire (jo_px j) i q).
Proof.
  intros Do V. pose proof (NK.msgs_pos _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) as Po. pose proof (NK.put_len _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) as Pl. pose proof (NK.gives_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) as Gl.
  pose proof (CB.gd_put _ (NK.view_good _ _ _ _ _ Ct1 Ct2 Nh Ex j g Do V)) as Rw. rewrite (NK.vw_put _ _ _ _ V) in Rw.
  set (ms := NgxOwn.put_msgs (jo_px j)) in *. rewrite CU.pieces_len in Gl.
  assert (Pc : forall i x, nth_error (asked (jo_px j)) i = Some x -> X.a_beg x < len (X.up_gives (jo_px j)) -> CL.begins g i (X.a_beg x)).
  { intros i0 x Ax Lt. destruct (NgxOwn.asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i0 x Ax) as (_ & Bg). fold ms in Bg. pose proof (NgxOwn.body_le _ _ _ _ _ Ct1 Ct2 Nh Ex j Do i0 x Ax) as Bl.
    assert (Nx : nth_error (NK.put_of (jo_px j)) (X.a_beg x) = Some (EC.Piece i0 (CU.mark (NgxHeads.head_of (jo_px j) x) (len (X.a_text x)) 0))).
    { unfold NK.put_of. rewrite nth_error_firstn. destruct (Nat.ltb_spec (X.a_beg x) (len (X.up_gives (jo_px j)))); [|lia]. rewrite Bg, <- (Nat.add_0_r (CU.total _)). apply CU.piece_nth; [exact (NgxView.msgs_at _ _ _ _ Ax)|lia]. }
    rewrite <- (NK.vw_put _ _ _ _ V) in Nx, Rw. apply CL.begins_place; [exact Rw|exact (LC.nth_low _ _ _ Nx)| |eauto].
    rewrite (NK.vw_put _ _ _ _ V). unfold NK.put_of, CR.lasts. rewrite <- firstn_map. fold (CR.lasts (CU.pieces 0 ms)). rewrite CU.cuts_pieces. apply CU.opens_first; [lia|]. rewrite Bg, <- firstn_map. apply CU.cuts_open; [exact Po|]. rewrite length_map. unfold ms, NgxOwn.put_msgs, NgxView.msgs_of. rewrite length_map. apply Nat.lt_le_incl, nth_error_Some. congruence. }
  split; [|intros (x & Ax & -> & Lt); exact (Pc i x Ax Lt)].
  intros ((Op & Lq) & Nu). unfold CS.put_marks in Op, Lq. rewrite CL.of_puts, (NK.vw_put _ _ _ _ V) in Op, Lq. unfold CR.lasts in Lq. rewrite length_map, Pl in Lq.
  assert (Lt : q < CU.total (map snd ms)) by lia. destruct (CU.total_find _ _ Lt) as (n & z & En & Bd). pose proof En as En0. unfold ms, NgxOwn.put_msgs in En. rewrite NgxView.msgs_snd, nth_error_map in En. destruct (nth_error (asked (jo_px j)) n) as [x|] eqn:Ax; [|discriminate En]. injection En as <-.
  destruct (NgxOwn.asked_ok _ _ _ _ _ Ct1 Ct2 Nh Ex j Do n x Ax) as (_ & Bg). fold ms in Bg. rewrite <- firstn_map in Bg. rewrite <- Bg in Bd.
  assert (q = X.a_beg x) as ->.
  { destruct (Nat.eq_dec q (X.a_beg x)) as [E|N]; [exact E|exfalso]. destruct q as [|q]; [lia|]. cbn [LC.opens] in Op. unfold NK.put_of, CR.lasts in Op. rewrite <- firstn_map in Op. fold (CR.lasts (CU.pieces 0 ms)) in Op. rewrite CU.cuts_pieces, nth_error_firstn in Op. destruct (q <? _); [|discriminate Op].
    pose proof (CU.cut_nth _ _ _ (q - X.a_beg x) En0 ltac:(lia)) as Cn. rewrite <- Bg in Cn. replace (X.a_beg x + (q - X.a_beg x)) with q in Cn by lia. fold ms in Op. rewrite Op in Cn. injection Cn as Cn. symmetry in Cn. destruct (len (X.a_text x)); [discriminate Cn|]. apply Nat.eqb_eq in Cn. lia. }
  exists x. split; [|auto]. destruct (Pc n x Ax Lq) as (_ & Nu'). congruence.
Qed.
End STATE.

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation A := (Both_all c cd1 cd2 hostv h M).
Local Abbreviation jb := (jb cd1 cd2 hostv h).
Local Abbreviation jsays := (BF.jsays cd1 cd2 hostv).
Local Abbreviation Shown := (NK.shown cd1 cd2 hostv).
Local Abbreviation dom k K := (body_at c cd1 cd2 hostv Ct1 h M H Do k K).
Local Abbreviation book := (NK.nginx_book cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex).
Local Abbreviation lift := (lift_f c cd1 cd2 hostv h M H).

(** The two vocabularies say the same of a state. *)
Lemma same_says k f : wsays cd1 cd2 hostv (WidePassed.hj cd1 cd2 hostv h k) f <-> jsays (jb k) f.
Proof. unfold wsays, BF.jsays. destruct f; reflexivity. Qed.
Lemma up_fact k f : k <= M -> jsays (jb k) f -> A k f.
Proof. intros K X. apply lift. split; [exact K|]. now apply same_says. Qed.
Lemma got_back k m a z g fin : A k (Got answering m a z g fin) -> k <= M /\ jsays (jb k) (Got answering m a z g fin).
Proof.
  intros [X|[(_ & X & _)|(_ & X & _)]]; [|discriminate X|discriminate X]. destruct X as (K & [X|X]); [|destruct X]. split; [exact K|]. apply same_says.
  exact (proj2 (proj1 (b_same c cd1 cd2 hostv h M H k _) (conj K X))).
Qed.

(** ** What has come stays *)
Lemma got_grows j k : j <= k -> k <= M -> exists b, NK.got_of (jo_px (jb k)) = NK.got_of (jo_px (jb j)) ++ b.
Proof.
  intros L. induction L as [|k L IH]; intros K; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (b0 & E0). assert (K0 : k <= M) by lia. destruct (book _ (dom k K0)) as (_ & g & _ & _ & V).
  pose proof (BodyAgree.both_step cd1 cd2 hostv Free [] _ _ (hist_run _ _ _ _ _ _ (hj_hist c cd1 cd2 hostv h M H) k K0) (hi_step _ _ _ _ (hj_hist c cd1 cd2 hostv h M H) k K)) as St.
  destruct (NK.step_view _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ g (dom k K0) V St (dom (S k) K)) as [V'|(g' & V' & _ & Mv)].
  - exists b0. pose proof (NK.vw_got _ _ _ _ V') as X1. pose proof (NK.vw_got _ _ _ _ V) as X0. rewrite <- E0. exact (eq_trans (eq_sym X1) X0).
  - pose proof (NK.vw_got _ _ _ _ V') as X1. pose proof (eq_trans (NK.vw_got _ _ _ _ V) E0) as X0.
    assert (E1 : exists b, CB.n_got g' = CB.n_got g ++ b) by (destruct Mv as [a b _ E _ _ _ _ _|a b _ _ _ _ E _]; [eauto|exists []; now rewrite app_nil_r]).
    destruct E1 as (b1 & E1). exists (b0 ++ b1). rewrite app_assoc, <- X0, <- E1. exact (eq_sym X1).
Qed.
(** What was taken for a request at some moment is so in the last state. *)
Lemma takes_last k m n : k <= M -> RL.nx_takes cd1 cd2 hostv (jb k) tt m n -> RL.nx_takes cd1 cd2 hostv (jb M) tt m n.
Proof.
  intros K T. destruct (book _ (dom k K)) as (_ & s & _ & _ & V). destruct (book _ (dom M (le_n M))) as (_ & s' & _ & _ & V').
  destruct (proj1 (RL.takes_is _ _ _ _ _ Ct1 Ct2 Nh Ex _ s (dom k K) V _ _) T) as (Lt & En). subst n. apply (RL.takes_is _ _ _ _ _ Ct1 Ct2 Nh Ex _ s' (dom M (le_n M)) V'). unfold CL.used_at.
  destruct (got_grows k M K (le_n M)) as (b & E). rewrite <- (NK.vw_got _ _ _ _ V), <- (NK.vw_got _ _ _ _ V') in E. rewrite E, length_app, firstn_app. replace (m - len (CB.n_got s)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. split; [lia|reflexivity].
Qed.
Lemma paired_back k m n : A k (Paired (Up 0) m n) -> jsays (jb k) (Paired (Up 0) m n).
Proof.
  intros [X|[(_ & X & _)|(_ & X & _)]]; [|discriminate X|discriminate X]. destruct X as (K & [X|X]); [|destruct X]. apply same_says.
  exact (proj2 (proj1 (b_same c cd1 cd2 hostv h M H k _) (conj K X))).
Qed.
Lemma read_here k m a z g fin q : A k (Got answering m a z g fin) -> a <= q < z -> q < len (NK.got_of (jo_px (jb M))).
Proof.
  intros G Q. apply got_back in G as (K & G). destruct (book _ (dom M (le_n M))) as (_ & s & _ & _ & V).
  assert (P : exists n, jsays (jb k) (Paired (Up 0) m n)).
  { unfold BF.jsays in *. cbn [BF.says BF.got BF.took_for] in *. unfold BF.on_conn in *. destruct (nth_error (X.p_cs (jo_px (jb k))) 0) as [u|]; [|discriminate G]. unfold BF.rd_at in G. destruct (nth_error (X.u_rd u) m) as [r|]; [|discriminate G]. eexists. reflexivity. }
  destruct P as (n & P). assert (T : RL.nx_takes cd1 cd2 hostv (jb k) tt q n) by (exists m, a, z, g, fin; auto).
  apply (takes_last k _ _ K) in T. destruct (proj1 (RL.takes_is _ _ _ _ _ Ct1 Ct2 Nh Ex _ s (dom M (le_n M)) V _ _) T) as (Lt & _). now rewrite (NK.vw_got _ _ _ _ V) in Lt.
Qed.

(** ** The history of the connection *)
Section BOOK.
Variables (t : list CR.ev) (g : CB.snap).
Hypotheses (R : CR.crun CB.turned CB.made_once t) (Sh : CB.shows t g) (V : Shown (jb M) g).
Local Abbreviation Dm := (dom M (le_n M)).
Local Abbreviation duties := (RL.nginx_duties cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex).
(** The side of SD 2.1 by nginx's own records is that of the history. *)
Lemma up_same : TRLinkReal.Same_side (RL.nginx_side cd1 cd2 hostv (jb M) g) (TRLink.g_side up_engine t).
Proof.
  pose proof (DMAttr.ConnDuty.du_cuts _ _ _ _ _ _ _ duties _ _ Dm V) as C.
  exact (CL.side_from g _ _ _ (DMAttr.ConnDuty.du_takes _ _ _ _ _ _ _ duties _ _ Dm V) (DMAttr.ConnDuty.du_for _ _ _ _ _ _ _ duties _ _ Dm V) (DMAttr.ConnDuty.du_none _ _ _ _ _ _ _ duties _ Dm) t R Sh (CB.shows_lines _ _ Sh C true)).
Qed.
Lemma up_quiet : ~ TRRelay.Desync_on (TRLink.g_side up_engine t).
Proof. exact (proj2 (CB.book_safe t g R Sh (DMAttr.ConnDuty.du_cuts _ _ _ _ _ _ _ duties _ _ Dm V))). Qed.
(** What it has as asked: the attempts of the proxy that are on the wire. *)
Lemma up_asked q i : TRRelay.s_deeds (TRLink.g_side up_engine t) (TRDesync.Asked q i) <-> exists a, q = (true, a) /\ On_wire (jo_px (jb M)) i a.
Proof.
  assert (E : TRRelay.s_deeds (TRLink.g_side up_engine t) (TRDesync.Asked q i) <-> TRRelay.s_deeds (RL.nginx_side cd1 cd2 hostv (jb M) g) (TRDesync.Asked q i)) by (split; [exact (TRLinkReal.wi_deeds _ _ (proj2 up_same) _)|exact (TRLinkReal.wi_deeds _ _ (proj1 up_same) _)]). rewrite E. split.
  - intros X. apply DMAttr.ConnEngine.asked_is in X as (a & -> & As). exists a. split; [reflexivity|]. now apply (begins_is _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ Dm V).
  - intros (a & -> & W). apply DMAttr.ConnEngine.asked_is. exists a. split; [reflexivity|]. now apply (begins_is _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ Dm V) in W.
Qed.
Lemma read_came k m a z gr fin q : A k (Got answering m a z gr fin) -> a <= q < z -> forall y, TRLink.g_came up_engine t y q.
Proof. intros G Q y. cbn [TRLink.g_came up_engine DMAttr.ConnEngine.conn_engine]. rewrite (CB.sh_come _ _ Sh), (NK.vw_got _ _ _ _ V). exact (read_here _ _ _ _ _ _ _ G Q). Qed.
Lemma wire_put i a : On_wire (jo_px (jb M)) i a -> exists z, A M (Put asking i a z Complete true).
Proof. intros (x & Ax & -> & _). exists (X.a_beg x + len (X.a_text x)). apply up_fact; [apply le_n|]. apply RL.says_asked. eauto 6. Qed.
Theorem up_near : PL.Within A up_engine (Up 0) t.
Proof.
  constructor.
  - exact R.
  - exact Logic.I.
  - exact up_quiet.
  - intros [] p N. apply (TRLinkReal.wi_none _ _ (proj2 up_same)) in N. exact (DMAttr.ConnDuty.du_none _ _ _ _ _ _ _ duties _ Dm p N).
  - exists (fun a => (true, a)). split; [now intros a a' [= ->]|]. split.
    + intros q i X. apply up_asked in X as (a & -> & W). destruct (wire_put _ _ W) as (z & P). eauto.
    + intros [] p q F. apply (TRLinkReal.wi_for _ _ (proj2 up_same)) in F. destruct F as (E & i & a & z & gr & fin & n & z' & gr' & fin' & P & Q & An & As).
      apply RL.says_asked in As as As'. destruct As' as (_ & _ & _ & _ & -> & ->).
      exists M, i, n, (snd q), z', M. split; [exists a, z, gr, fin; split; [exact (up_fact M _ (le_n M) P)|exact Q]|]. split; [exact (up_fact M _ (le_n M) An)|]. split; [destruct q; cbn in *; congruence|exact (up_fact M _ (le_n M) As)].
Qed.
End BOOK.
End FRONT.
