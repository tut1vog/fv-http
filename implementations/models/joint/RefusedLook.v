(** * DELTA52, DELTA55: what was read of a request that is refused, or that
    has the form of HTTP/0.9

    [NgxLook] says how far the parser looked in the refusing step, in the
    buffer.  Here, in the request's own octets:

    - [open_look]: for a reader that began a request behind the octets [K] of
      the ones before, the position is not before the end of [K]: no octet of
      an earlier request is looked at again;
    - [joint_look]: in a joint execution the origin that refuses request [n]
      has received an initial part of what the proxy wrote for request [n] and
      no octet behind it, and looked at an initial part of that ([front] is
      where request [n] starts on the connection).  Where a limit is the
      reason inside a line, it looked at all it had received;
    - [nine_ends], [nine_after]: a request in the form of HTTP/0.9 ends at the
      LF of its line, which is an exact function of the octets received
      ([nine_end]); so such a request has a place on the connection like
      others, though its last state keeps no position.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Pair HFOctets.
From NginxFV Require SpecTarget.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNginx Require Import NgxLook.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxPlace.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead Refused LineRead RefusedReads.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation blen := (fun l : list Z => Z.of_nat (length l)).
Local Abbreviation pl w := (RL.parse w 0 RL.fresh).

Section CALLER.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation At := (IVNgxCallerRun.At Q.conf_default V Call Disp PCall KR).
(** Phases in which a request can be refused. *)
Definition Reads (p : phase) : Prop := match p with PLine _ | PHost _ _ | PHead _ | PPrh _ _ => True | _ => False end.
Lemma at_in t : At t -> Reads (c_ph t) -> In_buffer (c_ph t) /\ (0 <= began (c_ph t))%Z.
Proof.
  intros A R. unfold In_buffer, IVNgxCallerRun.At in *. destruct (c_ph t) as [c|c k|h|h k|h k|c|c|e]; try contradiction R; cbn [began got].
  - destruct A as ([w1 St] & _). pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold PL.blen; lia)) St) as (D & Re & _). apply CL.reach_bound in Re as (P1 & P2). unfold CL.cbuf, PL.blen in *. rewrite length_skipn in P2. lia.
  - destruct A as (ver & q0 & ([w1 St] & Rc & Ps & _) & _). pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold PL.blen; lia)) St) as (D & Re & _). apply CL.reach_bound in Re as (P1 & P2). unfold line_call, RL.parse in Ps.
    pose proof (RL.run_pos (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as Rp. destruct (RL.run _ _ _ _) as [k' s|k' s|rc s]; cbn [RL.finish RL.r_pos] in Ps; [injection Ps as <-|injection Ps as <-|discriminate Ps];
      unfold CL.cbuf, PL.blen in *; rewrite !length_skipn in *; lia.
  - destruct A as (c & k & ver & Hg & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as (D & P1 & P2 & _). unfold HSC.hbuf, PL.blen in *. rewrite length_skipn in P2. lia.
  - destruct A as (c & k0 & ver & m & Hg & Hd & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as I. pose proof (head_call_run h I) as Rn. rewrite Hd in Rn. destruct I as (D & P1 & P2 & _). unfold HSC.hbuf, PL.blen in *. rewrite length_skipn in *. lia.
Qed.
(** Behind [K]. *)
Lemma began_behind K s t : srel K s t -> Reads (c_ph t) -> began (c_ph s) = (blen K + began (c_ph t))%Z.
Proof.
  intros [P _ _ _] R. destruct (c_ph s) as [c|c k|h|h k|h k|c|c|e], (c_ph t) as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e']; cbn [prel Reads] in *; try contradiction; cbn [began]; destruct P as (j & P).
  - destruct P as (A & P & _). destruct A as (_ & _ & _ & _ & A). unfold PL.blen in *. lia.
  - destruct P as (A & P & _). destruct A as (_ & _ & _ & _ & A). unfold PL.blen in *. lia.
  - destruct P as (A & P & _). destruct A as (_ & _ & _ & _ & A). unfold PL.blen in *. lia.
  - destruct P as (A & P & _). destruct A as (_ & _ & _ & _ & A). unfold PL.blen in *. lia.
Qed.
Lemma reads_same K s t : srel K s t -> Reads (c_ph s) -> Reads (c_ph t).
Proof. intros [P _ _ _]. destruct (c_ph s), (c_ph t); cbn [prel Reads] in *; try contradiction; auto. Qed.
Lemma in_behind K s t : srel K s t -> At t -> Reads (c_ph s) -> In_buffer (c_ph s) /\ (blen K <= began (c_ph s))%Z.
Proof.
  intros R A Rs. pose proof (reads_same _ _ _ R Rs) as Rt. destruct (at_in t A Rt) as ((_ & B) & P). pose proof (began_behind _ _ _ R Rt) as E. pose proof (srel_got _ _ _ R) as G. cbv beta in *; split; [|lia].
  split; [|rewrite E, G, length_app; lia]. destruct R as [Pr _ _ _]. destruct (c_ph s) as [c|c k|h|h k|h k|c|c|e], (c_ph t) as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e']; cbn [prel Reads] in *; try contradiction; destruct Pr as (j & Q); unfold al, Hrel, Lrel in *;
    [destruct Q as ((_ & D & _ & J & _) & Q2 & Q3 & _)|destruct Q as ((_ & D & _ & J & _) & Q2 & Q3)|destruct Q as ((_ & D & _ & J & _) & Q2 & Q3 & _)|destruct Q as ((_ & D & _ & J & _) & Q2 & Q3)]; lia.
Qed.
Lemma refuses_reads cd s s2 z hd nine : NR.refuses cd s s2 z hd nine -> Reads (c_ph s).
Proof. intros R. destruct R; exact Logic.I. Qed.
Theorem open_look cd K s t s2 z hd nine : srel K s t -> At t -> NR.refuses cd s s2 z hd nine ->
  exists i, (look (c_ph s) = blen K + Z.of_nat i)%Z /\ i <= length (got (c_ph t)) /\ (Asks (c_ph s) -> i = length (got (c_ph t))) /\ got (c_ph s2) = K ++ got (c_ph t).
Proof.
  intros R A Rf. destruct (in_behind _ _ _ R A (refuses_reads _ _ _ _ _ _ Rf)) as (I & B). destruct (refusal_looks _ _ _ _ _ _ Rf I) as (G & (L1 & L2) & L3). pose proof (srel_got _ _ _ R) as Gs. rewrite G, Gs in *. rewrite length_app in *.
  exists (Z.to_nat (look (c_ph s) - blen K)). split; [lia|]. split; [lia|]. split; [intros X; specialize (L3 X); lia|reflexivity].
Qed.

(** ** HTTP/0.9 *)
(** Behind the LF of the line. *)
Definition nine_end (w : list Z) : nat := match RL.r_pos (pl w) with Some k => Z.to_nat k | None => 0 end.
Theorem nine_ends r q w t : Q.Fresh q -> Star (start r q) t -> c_ph t = PEnd (E09 w) ->
  RL.r_rc (pl w) = RL.NGX_OK /\ (exists v, RL.r_version (pl w) = Some v /\ (v < 1000)%Z) /\ RL.r_pos (pl w) = Some (Z.of_nat (nine_end w)) /\ nine_end w <= length w /\
  forall x, RL.r_pos (pl (w ++ x)) = Some (Z.of_nat (nine_end w)).
Proof.
  intros F St E. destruct (nine_star _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ r q F) w E) as [X|(c & k & ver & L & V9 & Ec)]; [discriminate X|].
  destruct (line_continuity c k ver [] L) as (R1 & R2 & R3 & _ & _ & R4 & R5). subst w; rewrite app_nil_r in R1, R2, R3. unfold nine_end. rewrite R3. unfold CL.cbuf, PL.blen in *. rewrite length_skipn in R5.
  rewrite Z2Nat.id by lia. split; [exact R1|]. split; [eauto|]. split; [reflexivity|]. split; [lia|]. intros x. destruct (line_continuity c k ver x L) as (_ & _ & R & _). exact R.
Qed.
(** The same behind the octets [K] of the requests before. *)
Theorem nine_after K r q s w : Q.Fresh q -> Star (start_in K r q) s -> c_ph s = PEnd (E09 w) ->
  exists own t, w = K ++ own /\ Star (start r q) t /\ c_ph t = PEnd (E09 own) /\ RL.r_rc (pl own) = RL.NGX_OK /\ RL.r_pos (pl own) = Some (Z.of_nat (nine_end own)) /\ length K + nine_end own <= length w.
Proof.
  intros F St E. destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F St) as (t & St' & [P _ _ _]). rewrite E in P. destruct (c_ph t) as [| | | | | | |e] eqn:Et; cbn [prel] in P; try contradiction P. destruct e as [| |own| | | | | |]; try discriminate P. injection P as ->.
  destruct (nine_ends _ _ _ _ F St' Et) as (R1 & _ & R2 & R3 & _). exists own, t. rewrite length_app. auto 10 with arith.
Qed.
End CALLER.

(** ** Both together *)
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation PX := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Theorem joint_look j o s2 code hd nine : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_left o = true -> D.o_sent o = false -> NR.refuses cd2 (D.o_c o) s2 code hd nine ->
  let n := length (D.s_lives (jo_or j)) in exists a K own i, nth_error (asked (jo_px j)) n = Some a /\ S n = length (asked (jo_px j)) /\
    let front := length (concat (map X.a_text (firstn n (asked (jo_px j))))) in
    length (D.s_got (jo_or j)) = front + length own /\ got (c_ph s2) = K ++ own /\ own = firstn (length own) (enc (X.a_text a)) /\
    (look (c_ph (D.o_c o)) = blen K + Z.of_nat i)%Z /\ i <= length own <= length (X.a_text a) /\ (Asks (c_ph (D.o_c o)) -> i = length own).
Proof.
  intros (J & Rc) Eo Lo So Rf n. destruct (refused_shape _ _ _ _ _ Ct1 Ct2 Nh Ex j o s2 code hd nine (conj J Rc) Eo Lo Rf) as (_ & _ & a & _ & Ea & _). fold n in Ea.
  destruct (both_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j J Rc) as ([_ Gn _ _] & _). rewrite Eo, So in Gn. unfold D.now in Gn. rewrite Eo, Lo in Gn.
  assert (Al : S n = length (asked (jo_px j))).
  { pose proof (proj1 (nth_error_Some (asked (jo_px j)) n) ltac:(congruence)) as L. destruct (Nat.eq_dec (S n) (length (asked (jo_px j)))) as [E|N]; [exact E|exfalso].
    destruct (reuse_settled _ _ _ _ _ Ct1 Ct2 Nh Ex j n (S n) (conj J Rc) ltac:(lia) ltac:(lia)) as ([_ (r & e & u & cs & _ & _ & Ee & _)] & _). apply nth_error_Some in Ee || (assert (X : nth_error (D.s_resp (jo_or j)) n <> None) by congruence; apply nth_error_Some in X; lia). }
  pose proof (sized_joined _ _ _ _ _ _ J) as Jj. destruct (roles_run _ _ _ _ _ _ Jj) as (R1 & R2). destruct (asked_all _ _ Ct1 Nh _ R1 Rc) as (qs & Fq).
  pose proof (texts_read _ _ _ Fq) as Os. destruct (origin_got_front _ _ _ _ _ _ Jj) as (z & Ew). cbn [jo_px jo_or] in *.
  destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  destruct (origin_open on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf _ qs Os (proj2 Rc) _ z o R2 Ew Eo Lo) as (K & R0 & q & t & F & Er & St & Rl). fold n in Er.
  destruct (open_look V Call Disp PCall KR _ K _ t s2 _ _ _ Rl (at_star _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ R0 q F)) Rf) as (i & L1 & L2 & L3 & L4).
  assert (Sk : concat (skipn n (map X.a_text (asked (jo_px j)))) = X.a_text a).
  { rewrite (from_cons _ n (X.a_text a)) by (rewrite nth_error_map, Ea; reflexivity). rewrite skipn_all2 by (rewrite length_map; lia). apply app_nil_r. }
  rewrite Sk in Er. exists a, K, (got (c_ph t)), i. split; [exact Ea|]. split; [exact Al|]. cbv zeta.
  assert (Lt : length (X.a_text a) = length (got (c_ph t)) + length z) by (rewrite <- length_app, <- Er; unfold ReqLineStep.zs; rewrite length_map; reflexivity).
  split; [|split; [exact L4|split; [|split; [exact L1|split; [lia|exact L3]]]]].
  - rewrite <- firstn_map. rewrite <- (firstn_skipn n (map X.a_text (asked (jo_px j)))), concat_app, Sk in Ew. apply (f_equal (@length Z)) in Ew. unfold ReqLineStep.zs in Ew. rewrite length_map, !length_app in Ew. pose proof (eq_trans (eq_sym Ew) (f_equal (Nat.add _) Lt)) as E. rewrite Nat.add_assoc in E. exact (proj1 (Nat.add_cancel_r _ _ _) E).
  - rewrite Er, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. reflexivity.
Qed.
End PAIR.
