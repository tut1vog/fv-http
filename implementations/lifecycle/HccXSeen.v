(** * IV852 to IV854, IV862: an observation of HCC-X v0.1 from a state of the
      three programs

    [look] makes the observation from lists: the messages and responses that
    HAProxy recorded, and the requests, responses and the reading at hand
    that nginx recorded.  [seen] takes the lists from a state of
    [HccEarly.egrun].  Both are functions: nothing in them is chosen, but
    for [all] (list the message that is still being written), [wc] (say that
    the list is complete) and the views.  [Views] says what each view must
    be, from the record of the program whose view it is.  How it is meant,
    and what the interface has no place for, is said in [HccXRun].

    No program run is judged here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5 RField5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate HccLateWit.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccLess HccEarly HccEarlyWit HccEarlyTwo NgxOctets HapNums NgxPlace HapWire HccWhose.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccEarlyRun HccOctets HccXLess.
From FvHttp Require Import HFOctets XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView HFUri HFConnEx Exec.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope nat_scope.

(** ** The extraction (IV852 to IV854) *)
(** Views are not part of the extraction: [Views] says what each must be. *)
Record views := Vs { v_wr : nat -> RField5.qview; v_rd : nat -> RField5.qview; v_ans : nat -> hv; v_got : nat -> hv }.
Section LOOK.
(** From HAProxy: the messages that it has made, how many octets the kernel
    has of them, and the places at which it read responses.  From nginx: the
    places of its finished requests, that of the one it has begun, whether it
    has closed the connection, and its responses. *)
Variables (log : list (HapEmit.phi * htx)) (sent : nat) (R : list ev).
Variables (ls : list (nat * nat)) (ip : option (nat * nat)) (over : bool) (E : list ev).
(** [all]: also the message that HAProxy is still writing, with the octets
    of it that it has made.  [wc]: the list is said to be complete. *)
Variables (all wc : bool) (v : views).
Definition listed : list nat := filter (fun k => all || match nth_error log k with Some m => hx_eom (snd m) | None => false end) (seq 0 (length log)).
Definition sent_whole (k : nat) : bool :=
  match nth_error log k with Some m => hx_eom (snd m) && (snd (place (map HC.text log) k) <=? sent) | None => false end.
Definition look_q : bdir :=
  BDir (map (fun k => (place (map HC.text log) k, Some k, HQ (v_wr v k))) listed)
       (map (fun x => (snd x, Some (fst x), HQ (v_rd v (fst x)))) (indexed ls))
       (option_map (fun s => (s, Some (length ls), HQ XOneH1Hist.qnone)) ip) wc true.
Definition look_r : bdir :=
  BDir (map (fun x => (ev_at (snd x), Some (ev_no (snd x)), v_ans v (fst x))) (indexed E))
       (map (fun x => (ev_at (snd x), Some (ev_no (snd x)), v_got v (fst x))) (indexed R)) None true true.
Definition fin_of (k : nat) (l : list ev) : bool := existsb (fun x => ev_fin x && (ev_no x =? k)) l.
Definition reqs : list nat := seq 0 (length ls) ++ match ip with Some _ => [length ls] | None => [] end.
(** What is not at its end is cut off when nginx has closed, else it goes on. *)
Definition open_st : st := if over then Aborted else Going.
Definition look : hobs :=
  HObs look_q look_r []
    (map (fun k => (k, if sent_whole k then Ended else Going)) listed)
    (map (fun k => (k, if fin_of k R then Ended else Going)) listed)
    (map (fun k => (k, if k <? length ls then Ended else open_st)) reqs)
    (map (fun k => (k, if fin_of k E then Ended else open_st)) reqs)
    External External false.
End LOOK.

Section SEEN.
Variables (K : Type) (cx : HFTargetUri.inbound) (K0 : list Z).
Definition hlog (e : est K) := b_log (p_back (p_of K (h_s K e))).
Definition nj (e : est K) : jst := x_j (h_n K e).
Definition seen (all wc : bool) (e : est K) (v : views) : hobs :=
  look (hlog e) (length (sent_of K (h_s K e))) (l_R (h_l K e)) (map (life_at K0) (j_lives (nj e))) (NgxPartial.ngx_ip (nj e)) (j_over (nj e)) (put 0 (x_e (h_n K e))) all wc v.

(** *** What the views are of *)
Definition plain (fs : list field) : list field := filter (fun f => negb (bytes_eqb (lower (fst f)) RField5.s_conn)) fs.
Definition fin_view (m : bytes) (code : nat) (fs : list field) (body : bytes) (cl : bool) : hv :=
  HV (Some XOneView.QFinal) (Some (H1Ser.dec code)) None (Some fs) (Some body) (Some []) None (Some m) (Some (bnd_of m code body)) (Some cl).
Definition mid_view (m : bytes) : hv := HV (Some XOneView.QInterim) (Some (H1Ser.dec 100)) None (Some []) (Some []) (Some []) None (Some m) (Some NoBody) (Some false).
(** The method of nginx's request object number [k], read off its fields. *)
Definition of_object (j : jst) (k : nat) (m : bytes) : Prop :=
  (exists l, nth_error (j_lives j) k = Some l /\ Meth (l_end l) m) \/ (k = length (j_lives j) /\ exists o, j_cur j = Some o /\ o_left o = true /\ Meth (o_req o) m).
Record Views (e : est K) (v : views) : Prop := mkViews {
  (* HAProxy's record of its messages *)
  vw_wr : forall k m, nth_error (hlog e) k = Some m -> if hx_eom (snd m) then exists a c, ReqOctets strict (HC.text m) a c /\ v_wr v k = qv_of cx (place (map HC.text (hlog e)) k) a else v_wr v k = XOneH1Hist.qnone;
  (* nginx's request objects *)
  vw_rd : forall n l, nth_error (j_lives (nj e)) n = Some l -> exists d, NgxJoint.Held (l_end l) d /\ v_rd v n = qv_of cx (life_at K0 l) d;
  (* nginx's responses *)
  vw_ans : forall n x, nth_error (x_e (h_n K e)) n = Some x -> exists m, of_object (nj e) (t_no x) m /\
    if t_fin x then exists r, nresp_ok r /\ t_txt x = ngx_text m r /\ v_ans v n = fin_view m (nr_code r) (plain (ngx_fields r)) (ngx_body m r) (negb (nr_keep r)) else t_txt x = s100 /\ v_ans v n = mid_view m;
  (* what HAProxy read as responses *)
  vw_got : forall n x, nth_error (l_R (h_l K e)) n = Some x -> exists g, nth_error (hlog e) (ev_no x) = Some g /\ let m := meth_of (snd g) in let t := at_place (p_in (p_of K (h_s K e))) (ev_at x) in
    if ev_fin x then exists r, Reads1 true m t [] r /\ v_got v n = fin_view m (rp_code r) (plain (rp_fields r)) (rp_body r) (rp_close r) else exists why, Reads100 t [] why /\ v_got v n = mid_view m }.

(** *** Never safe while a request with a response is unread (IV855, IV857) *)
Theorem begun_not_safe all wc e v : NgxPartial.ngx_ip (nj e) <> None -> ~ HSafe (seen all wc e v).
Proof. intros N. apply partial_not_safe. left. unfold seen. cbn [hq look look_q bp]. destruct (NgxPartial.ngx_ip (nj e)); [discriminate|congruence]. Qed.
(** And not with another record of what nginx has begun to read, nor with
    none at all: the response is there, and no whole read is. *)
Theorem ahead_not_safe o e v all wc k t : hr o = hr (seen all wc e v) -> br (hq o) = br (hq (seen all wc e v)) -> In (Tev k true t) (x_e (h_n K e)) -> length (j_lives (nj e)) <= k -> ~ HSafe o.
Proof.
  intros Hr Hb I L. apply In_nth_error in I as (n & En). pose proof (put_nth _ 0 _ _ En) as Ep. cbn [t_no t_fin t_txt] in Ep.
  eapply (unread_not_safe o _ k); [rewrite Hr; unfold seen; cbn [hr look look_r bw]; apply in_map_iff; eexists; split; [reflexivity|exact (indexed_of_nth _ _ _ Ep)]|reflexivity|].
  rewrite Hb. unfold seen; cbn [hq look look_q br]. intros x Ix Kx. apply in_map_iff in Ix as ([m l] & <- & Ix). cbn in Kx. injection Kx as ->. apply indexed_nth in Ix. pose proof (nth_lt _ _ _ Ix) as Q. rewrite length_map in Q. lia.
Qed.
End SEEN.

(** The observation does not depend on what became of the octets of a body. *)
Theorem fate_unseen (K : Type) K0 c s l r i E k k' f f' all wc v : seen K K0 all wc (HccEarly.Est K c s l r (X i E k f)) v = seen K K0 all wc (HccEarly.Est K c s l r (X i E k' f')) v.
Proof. reflexivity. Qed.

