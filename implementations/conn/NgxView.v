(** * DELTA-IV (B3): what a state of nginx + nginx shows of a connection

    An octet is a unit.  Each side is read from its own records only:
    - [wrote]: the octets that the proxy wrote, each with the request it is of
      and whether its head, or all of it, ends there;
    - [own]: the octets that the origin took, with the ends that the origin
      itself found ([NgxHeads.head_place], [end_of], [half] and [to_come]);
    - [made]: the octets of the origin's responses, by their number and kind;
    - [used_k]: the octets that the proxy used, with the ends that it found.
    [NgxFront] compares them.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxContent NgxBodies NgxEnds.
From IVLife Require BodyCount.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd BodyAgree.
From IVPair Require PairPlace.
From IVConn Require HandLen.
From FvHttp Require Import TRCommon TRDesync.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnBook ConnUnits.
From IVConn Require Import NgxHeads.
From DMJoint Require BodyFacts BodySide.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation octz := D.octz.
Module BF := DMJoint.BodyFacts.

(** ** The proxy *)
Definition msgs_of (p : X.pst) (l : list X.att) : list (nat * nat) := map (fun a => (head_of p a, len (X.a_text a))) l.
Definition wrote (p : X.pst) (u : X.uconn) : list piece := firstn (len (X.u_wire u)) (pieces 0 (msgs_of p (X.u_att u))).
Definition rd_k (k : nat) (r : X.rd) : list kind := match X.r_end r with
  | Some e => if X.r_fin r then msg_k (e - X.r_beg r) else repeat Inter (e - X.r_beg r)
  | None => repeat (if X.r_fin r then Part else Inter) (k - X.r_beg r) end.
Definition used_k (u : X.uconn) : list kind := flat_map (rd_k (X.u_used u)) (X.u_rd u).

(** ** The origin *)
Definition ev_k (e : D.out_ev) : list kind := let z := len (D.e_text e) in
  if D.e_final e then match D.e_upto e with D.Whole => msg_k z | _ => repeat Part z end else repeat Inter z.
Definition made (s : D.st) : list item := flat_map (fun e => map (Item (Some (D.e_no e))) (ev_k e)) (D.s_resp s).
Definition lens (s : D.st) : list nat := map (fun e => len (D.e_text e)) (D.s_resp s).
Definition own_msg (cd : D.code) (l : D.life) : nat * nat := (head_place cd (D.l_beg l) (D.l_at l) (D.l_tb l) - first_of cd l, end_of cd l - first_of cd l).
(** Of the request that a handler has: what was taken, and what the count
    says that is to come. *)
Definition own_now (cd : D.code) (s : D.st) : list piece := match D.s_cur s, half s with
  | Some o, Some (b, e) => match D.o_at o with
      | Some at0 => if (D.o_left o && D.o_hand o)%bool then firstn (e - b) (msg_p (len (D.s_lives s)) (head_place cd (D.o_beg o) at0 (D.o_tb o) - b) (e - b + Z.to_nat (D.to_come (D.o_c o)))) else []
      | None => [] end
  | _, _ => [] end.
Definition own (cd : D.code) (s : D.st) : list piece := pieces 0 (map (own_msg cd) (D.s_lives s)) ++ own_now cd s.

(** ** Lengths *)
Lemma lens_at s i e : nth_error (D.s_resp s) i = Some e -> nth_error (lens s) i = Some (len (D.e_text e)). Proof. intros E. unfold lens. now rewrite nth_error_map, E. Qed.
Lemma upto_total s n : upto (D.s_resp s) n = total (firstn n (lens s)).
Proof. unfold upto, lens, total, NgxFacts.texts. rewrite firstn_map, length_concat, map_map. reflexivity. Qed.
Lemma whole_total l : len (XF.whole_of l) = total (map (fun a => len (X.a_text a)) l).
Proof. unfold XF.whole_of, total. rewrite length_concat, map_map. reflexivity. Qed.
Lemma msgs_snd p l : map snd (msgs_of p l) = map (fun a => len (X.a_text a)) l. Proof. unfold msgs_of. rewrite map_map. reflexivity. Qed.
Lemma msgs_at p l n a : nth_error l n = Some a -> nth_error (msgs_of p l) n = Some (head_of p a, len (X.a_text a)). Proof. intros E. unfold msgs_of. now rewrite nth_error_map, E. Qed.
Lemma resp_some m r : O.resp_ok r -> 0 < len (O.resp_text m r).
Proof. intros Ok. pose proof (RH.head_read m r [] Ok) as H. destruct (O.resp_text m r); [vm_compute in H; discriminate H|cbn; lia]. Qed.
Lemma gave_some hostv p i e : Gave hostv p i e -> 0 < len (D.e_text e).
Proof. intros (_ & _ & _ & a & q & r & _ & _ & Ok & _ & T). rewrite T. exact (resp_some _ _ Ok). Qed.
(** The line of a request is of its head. *)
Lemma asked_body host p a : XF.Asked host (X.p_n p) (X.a_no a) (X.a_text a) -> body_of p a + 2 <= len (X.a_text a).
Proof.
  intros (l & o & El & Ec & Ea & lo & _ & Tx). unfold body_of. rewrite El. assert (Eb : X.body_octs o = X.body_octs (life_obj l)) by (unfold X.body_octs, X.body_chunked; rewrite Ec, Ea; reflexivity).
  rewrite Tx, Eb. unfold D.zoct. rewrite length_map, length_app. unfold X.up_head, X.PR.request. rewrite !length_app. cbn [length]. unfold X.PR.s_http11. cbn [length]. lia.
Qed.
Lemma att_long host p u a : XF.AttOk host (X.p_n p) u -> In a (X.u_att u) -> 2 <= len (X.a_text a) /\ 1 <= head_of p a.
Proof. intros A I. apply In_nth_error in I as (m & E). destruct (A _ _ E) as (As & _). pose proof (asked_body _ _ _ As). unfold head_of. lia. Qed.

(** ** The origin's responses, if each has its number and is final *)
Lemma made_from E : forall n, (forall i e, nth_error E i = Some e -> D.e_no e = n + i /\ D.e_final e = true /\ D.e_upto e = D.Whole) ->
  flat_map (fun e => map (Item (Some (D.e_no e))) (ev_k e)) E = items n (map (fun e => len (D.e_text e)) E).
Proof.
  induction E as [|e E IH]; intros n H; [reflexivity|]. cbn [flat_map map items]. destruct (H 0 e eq_refl) as (A1 & A2 & A3). unfold ev_k. rewrite A1, A2, A3, Nat.add_0_r. unfold msg_i. f_equal. apply IH. intros i e' F. destruct (H (S i) e' F) as (B1 & B2). split; [lia|exact B2].
Qed.
Lemma made_items hostv p s : GivenTo hostv p s -> made s = items 0 (lens s).
Proof. intros G. apply made_from. intros i e E. destruct (G i e E) as (A1 & A2 & A3 & _). auto. Qed.
Lemma lens_pos hostv p s : GivenTo hostv p s -> Forall (lt 0) (lens s).
Proof. intros G. unfold lens. apply Forall_map, Forall_forall. intros e I. apply In_nth_error in I as (i & E). exact (gave_some _ _ _ _ (G i e E)). Qed.

(** ** What the proxy used, if its records are right *)
Lemma rds_kinds E k : forall l n, (forall i r, nth_error l i = Some r -> X.r_beg r = upto E (n + i) /\ X.r_fin r = true /\ X.r_end r = Some (upto E (n + S i))) -> n + len l <= len E ->
  flat_map (rd_k k) l = kinds (firstn (len l) (skipn n (map (fun e => len (D.e_text e)) E))).
Proof.
  induction l as [|r l IH]; intros n H L; [reflexivity|]. cbn [len] in L. destruct (nth_error E n) as [e|] eqn:Ee; [|apply nth_error_None in Ee; cbn in L; lia]. destruct (H 0 r eq_refl) as (A1 & A2 & A3). rewrite Nat.add_0_r in A1. replace (n + 1) with (S n) in A3 by lia.
  cbn [flat_map len]. unfold rd_k at 1. rewrite A3, A2, A1, (upto_next _ _ _ Ee). replace (upto E n + len (D.e_text e) - upto E n) with (len (D.e_text e)) by lia.
  assert (Sk : skipn n (map (fun e => len (D.e_text e)) E) = len (D.e_text e) :: skipn (S n) (map (fun e => len (D.e_text e)) E)).
  { clear - Ee. revert n Ee. induction E as [|x E IH]; intros [|n] F; try discriminate F; cbn in *; [now injection F as ->|exact (IH n F)]. }
  rewrite Sk. cbn [firstn]. unfold kinds. cbn [flat_map]. f_equal. apply (IH (S n)); [|cbn in L; lia]. intros i r' F. destruct (H (S i) r' F) as (B1 & B2 & B3). replace (S n + i) with (n + S i) by lia. replace (S n + S i) with (n + S (S i)) by lia. auto.
Qed.
Lemma kinds_front l n : firstn (total (firstn n l)) (kinds l) = kinds (firstn n l).
Proof. rewrite <- (firstn_skipn n l) at 2. rewrite kinds_app, firstn_app, kinds_len, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2; [reflexivity|rewrite kinds_len; lia]. Qed.
Lemma msg_k_part z k : k < z -> firstn k (msg_k z) = repeat Part k.
Proof. destruct z as [|z]; [lia|]. intros L. rewrite msg_k_snoc, firstn_app, repeat_length. replace (k - z) with 0 by lia. rewrite firstn_O, app_nil_r. rewrite <- (Nat.sub_add k z) at 1 by lia. rewrite Nat.add_comm, repeat_app, firstn_app, repeat_length, Nat.sub_diag, firstn_O, app_nil_r. now rewrite firstn_all2 by (rewrite repeat_length; lia). Qed.
Lemma kinds_part l n z k : nth_error l n = Some z -> k < z -> firstn (total (firstn n l) + k) (kinds l) = kinds (firstn n l) ++ repeat Part k.
Proof.
  intros E L. assert (Q : l = firstn n l ++ z :: skipn (S n) l).
  { clear L. revert n E. induction l as [|x l IH]; intros [|n] E; try discriminate E; cbn in *; [now injection E as ->|f_equal; exact (IH n E)]. }
  rewrite Q at 2. rewrite kinds_app, firstn_app, kinds_len, firstn_all2 by (rewrite kinds_len; lia). f_equal. replace (total (firstn n l) + k - total (firstn n l)) with k by lia. unfold kinds. cbn [flat_map]. rewrite firstn_app, msg_k_len. replace (k - z) with 0 by lia. now rewrite firstn_O, app_nil_r, msg_k_part.
Qed.
