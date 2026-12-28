(** * IV852 to IV858: states of a run, as HCC-X v0.1 sees them

    [seen] makes an observation of HCC-X v0.1 on one HTTP/1.1 connection
    ([XOneH1B.hobs]) from a state of [HccEarly.egrun].  The connection is the
    one between HAProxy (it writes the requests) and nginx.  Each side gives
    only its own records:

    - HAProxy: the messages it has made, with what the kernel has of them,
      and the places at which it read responses;
    - nginx: the places of its finished requests in its own numbers
      ([life_at]), the part it has taken of the request at hand
      ([NgxPartial.ngx_ip]), its responses, and whether it has closed.

    No record of one side is made from the other's.  An exchange is named by
    each side with its own count.  What the views are of is said by [Views]:
    the request that the octets of a message are ([ReqOctets]), the one that
    nginx's object holds, the response that nginx made, and the one that
    HAProxy parsed.  Unknown parts stay unknown.  Three things are chosen
    here, because the interface has no place for them:

    - a message that HAProxy is still writing is listed with the octets made
      so far and an unknown view ([all = true]).  The interface has a place
      for a part that was read, but none for a part that was written;
    - the field "Connection" is left out of the fields of responses at both
      sides, and is shown by the close flag: HAProxy takes it out when it
      reads ([raw] shows what happens if only one side leaves it out);
    - what became of an octet of a body (processed, discarded, dropped by the
      lingering close, not taken) is not shown: [fate_unseen].

    [run_seen], one run, with another end [g] of its first request:

    | state | verdict |
    | [a], [d], [e]: a response, its request not read to the end | Gap |
    | [a], [d], only whole messages listed, the list said to be complete | Viol |
    | the same, the list not said to be complete | Gap |
    | [b], [c]: the body discarded, the connection kept | Safe |
    | [b], with "Connection" in the fields at one side only | Viol |
    | [f]: two such requests on one connection | Safe |
    | [g]: the connection closed on the body | Gap |

    The two Viol are faults of the record, not of the programs.  [e] is safe
    for HCC v1 ([HccEarlyTwo.Verdict]).

    [begun_not_safe], [ahead_not_safe]: while a request with a response is not
    read to its end, no such record is safe, with whatever views.
    [closed_never_safe]: once nginx has closed on it, none ever is.

    The origins are [External]: these are function models, not HF.  Runs of
    function models; no octet of them was sent to a real program.  No axiom. *)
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

(** ** The views of the run *)
Definition q_msg : request := mkRequest (HFUri.B "POST") (HFUri.B "/form") (1, 1) [(HFUri.B "host", HFUri.B "a.example"); (HFUri.B "expect", HFUri.B "100-continue"); (HFUri.B "content-length", HFUri.B "5")] bd [].
Lemma msg_ok : ser_ok q_msg = true. Proof. vm_compute. reflexivity. Qed.
Lemma msg_octets : ReqOctets strict t_exp q_msg false.
Proof.
  assert (X : Exec.spec strict t_exp = OAccept q_msg [] false) by (vm_compute; reflexivity).
  apply HFConnEx.req_by in X. apply req_octets in X as (u & E & O). rewrite app_nil_r in E. rewrite E. exact O.
Qed.
Definition at_k (k : nat) : nat * nat := (k * length t_exp, k * length t_exp + length t_exp).
Definition vq (k : nat) : RField5.qview := qv_of cxh (at_k k) q_msg.
Definition RM : hv := mid_view m_post.
Definition RF (fs : list field) : hv := fin_view m_post 200 fs (ngx_body m_post (rep true)) false.
Definition va (fs : list field) (n : nat) : hv := if Nat.even n then RM else RF fs.
Definition own_fields : list field := plain (ngx_fields (rep true)).
(** The first [w] messages are at their end. *)
Definition vws (w : nat) : views := Vs (fun k => if k <? w then vq k else XOneH1Hist.qnone) vq (va own_fields) (va own_fields).
Lemma got_fields : plain (rp_fields (value_of m_post (rep true))) = own_fields. Proof. vm_compute. reflexivity. Qed.

(** ** What HAProxy's part of each state shows *)
Definition logs (x : qst * lst) := b_log (p_back (q_p (fst x))).
Definition sents (x : qst * lst) : nat := length (b_sent (p_back (q_p (fst x)))).
Definition n_th : nat := Eval vm_compute in length th.
Definition n_t : nat := Eval vm_compute in length t_exp.
Definition R1 : list ev := Eval vm_compute in put 0 EA.
Definition R2 : list ev := Eval vm_compute in put 0 E5.
Definition mW : phi * htx := (phi0, h_exp).
Definition mP : phi * htx := (phi0, h_part).
Definition Shows (x : qst * lst) (l : list (phi * htx)) (n : nat) (r : list ev) (i : bytes) : Prop := logs x = l /\ sents x = n /\ l_R (snd x) = r /\ p_in (q_p (fst x)) = i.
Local Transparent V5 U1 U2 U3 U4 U5 U6.
Local Ltac all_vm := repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
Lemma shows : Shows V2 [mP] n_th R1 i2 /\ Shows V4 [mW] n_t R1 i2 /\ Shows V5 [mW] n_t R1 i2 /\ Shows U4 [mW; mP] (n_t + n_th) R2 i4 /\ Shows U6 [mW; mW] (n_t + n_t) R2 i4.
Proof. unfold Shows. all_vm. Qed.
Local Opaque V5 U1 U2 U3 U4 U5 U6.
Lemma events : put 0 EA = R1 /\ put 0 E5 = R2. Proof. all_vm. Qed.

(** ** The verdicts on what is seen *)
Ltac ex1 := split; [intros i j L1 L2; vm_compute in L2; do 5 (destruct j as [|j]; [try lia; do 4 (destruct i as [|i]; [try lia; vm_compute; lia|]); lia|]); lia|intros j L; vm_compute in L; do 5 (destruct j as [|j]; [try lia; vm_compute; lia|]); lia].
Ltac exc := split; [ex1|split; [ex1|partok]].
Ltac hw := split; [apply wfb_ok; vm_compute; reflexivity|split; exc].
Ltac safe := apply hsafe_of_safe; [apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity|meth|reflexivity|reflexivity|exc|exc|nobound|nobound|nocomp].
Lemma hok_none' a : h1k a = Some XOneView.QReq -> hok a (HQ XOneH1Hist.qnone).
Proof. intros K. repeat split; intros x y E F; first [discriminate F|cbn in F; congruence]. Qed.
Ltac fine_ok := intros x X; vm_compute in X; repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end;
  first [ left; first [ eexists; split; [vm_compute; left; reflexivity|]; view_ok | eexists; split; [vm_compute; right; left; reflexivity|]; view_ok
                      | eexists; split; [vm_compute; right; right; left; reflexivity|]; view_ok | eexists; split; [vm_compute; right; right; right; left; reflexivity|]; view_ok ]
        | right; right; split; [reflexivity|]; intros i Q; vm_compute in Q; first [discriminate Q|injection Q as <-; vm_compute; tauto] ]
with view_ok := split; [reflexivity|split; [reflexivity|first [exact (hok_refl _)|apply hok_none'; reflexivity]]].
Ltac no_x := apply (noconf_run hok hfinal);
  [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity
  |fine_ok|fine_ok|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity].
Ltac nb3 P N := vm_compute in P; first [discriminate P | injection P as <-; apply N; vm_compute;
  first [eexists; split; [left; reflexivity|split; [reflexivity|lia]] | eexists; split; [right; left; reflexivity|split; [reflexivity|lia]]]].
Ltac no_bound := let B := fresh "B" in let T := fresh "T" in intros (T & B); first [discriminate T|revert T B; let X := fresh "X" in intros T B; destruct B as [(x & X & N)|(x & X & N)]; [nb1 X N|nb3 X N]].
Ltac no_c := intros [C|[C|[C|[C|[C|C]]]]]; [revert C; no_x|revert C; no_bound|revert C; no_bound|revert C; nooverlap|revert C; nooverlap|revert C; nocomp].
Ltac begun := intros (_ & _ & (_ & _ & _ & _ & _ & _ & P & _)); vm_compute in P; discriminate P.
Ltac gap := split; [hw|split; [intros (C & _); revert C; no_c|begun]].
Ltac short_list := apply boundary_viol; [hw|left]; split; [vm_compute; reflexivity|right]; eexists; split; [vm_compute; reflexivity|];
  intros (y & Y & S & _); vm_compute in Y; repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; vm_compute in S; discriminate S.

(** The first request answered; no octet of its body has been sent. *)
Definition look_a := look [mP] n_th R1 [] (Some (0, n_th)) false R1.
(** Its body discarded to the end. *)
Definition look_b := look [mW] n_t R1 [at_k 0] None false R1.
(** The second request answered, ahead of its body, on the same connection. *)
Definition look_d := look [mW; mP] (n_t + n_th) R2 [at_k 0] (Some (n_t, n_t + n_th)) false R2.
(** HAProxy has sent the second body too. *)
Definition look_e := look [mW; mW] (n_t + n_t) R2 [at_k 0] (Some (n_t, n_t + n_th)) false R2.
(** Both bodies discarded to their ends. *)
Definition look_f := look [mW; mW] (n_t + n_t) R2 [at_k 0; at_k 1] None false R2.
(** The first request answered, and the connection closed on its body. *)
Definition look_g := look [mP] n_th R1 [] (Some (0, n_th)) true R1.

Lemma a_gap : HGap (look_a true true (vws 0)). Proof. gap. Qed.
Lemma a_short : HViol (look_a false true (vws 0)) /\ HGap (look_a false false (vws 0)). Proof. split; [short_list|gap]. Qed.
Lemma b_safe : HSafe (look_b true true (vws 1)). Proof. safe. Qed.
Lemma d_gap : HGap (look_d true true (vws 1)). Proof. gap. Qed.
Lemma d_short : HViol (look_d false true (vws 1)) /\ HGap (look_d false false (vws 1)). Proof. split; [short_list|gap]. Qed.
Lemma e_gap : HGap (look_e true true (vws 2)). Proof. gap. Qed.
Lemma f_safe : HSafe (look_f true true (vws 2)). Proof. safe. Qed.
Lemma g_gap : HGap (look_g true true (vws 0)). Proof. gap. Qed.

(** The same exchange, with nginx's own "Connection" field among the fields
    of what it wrote.  HAProxy takes that field out when it reads, and keeps
    what it says as a flag. *)
Definition raw : views := Vs vq vq (va (ngx_fields (rep true))) (va own_fields).
Lemma b_raw : HViol (look_b true true raw).
Proof.
  split; [hw|]. split.
  - left. right. left. right. left. exists (Rd 1 (Some 0) (Some (0, 1)) (RF own_fields)), (Wr (0, 1) (Some 0) (RF (ngx_fields (rep true)))).
    split; [vm_compute; right; left; reflexivity|]. split; [vm_compute; right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros (_ & _ & _ & F & _). pose proof (F _ _ eq_refl eq_refl RField5.s_conn) as Q. vm_compute in Q. destruct Q as (Q & _). discriminate Q.
  - intros k (pre & z & prew & y & _ & _ & _ & Ew & N & _). exfalso.
    assert (I : In y (bw (hr (look_b true true raw)))) by (rewrite Ew; apply in_or_app; right; left; reflexivity). unfold look_b, look, look_r in I. cbn [hr bw] in I. apply in_map_iff in I as (x & <- & _). discriminate N.
Qed.

(** ** The states of the run *)
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Ex := (seen unit []).
Local Abbreviation VIEWS := (Views unit cxh []).
Lemma seen_is e x log n R i ls ip ov E E' all wc v : Hap_at e x -> Shows x log n R i -> map (life_at []) (j_lives (nj unit e)) = ls -> NgxPartial.ngx_ip (nj unit e) = ip -> j_over (nj unit e) = ov -> x_e (h_n unit e) = E -> put 0 E = E' ->
  Ex all wc e v = look log n R ls ip ov E' all wc v.
Proof. intros (P & L) (S1 & S2 & S3 & _) <- <- <- <- <-. unfold seen, hlog, sent_of. rewrite P, L. unfold logs in S1. unfold sents in S2. rewrite S1, S2, S3. reflexivity. Qed.

Lemma held_msg i E z os n l : klog Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) none1 calls1 [] Asks100 i E -> Forall (fun o => o = t_exp) os -> length os <= 2 -> enc (concat os) = j_got (i_j i) ++ z -> nth_error (j_lives (i_j i)) n = Some l -> n < length os ->
  NgxJoint.Held (l_end l) q_msg.
Proof.
  intros R Fo Lo Ew El Ln. assert (Os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os (map (fun _ => q_msg) os)) by (clear - Fo; induction Fo as [|o l -> _ IH]; [constructor|constructor; [eexists; exact msg_octets|exact IH]]).
  assert (Sh : NgxHF.Short (concat os)) by (destruct os as [|o1 [|o2 [|]]]; cbn in Lo; [| | |lia]; repeat match goal with H : Forall _ (_ :: _) |- _ => inversion_clear H; subst end; unfold NgxHF.Short; vm_compute; discriminate).
  assert (Ea : nth_error (map (fun _ => q_msg) os) n = Some q_msg) by (rewrite nth_error_map; destruct (nth_error os n) eqn:X; [reflexivity|apply nth_error_None in X; lia]).
  destruct (life_request _ _ _ _ _ _ NgxHFWitness.calls _ _ _ _ _ (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same os _ Os Sh i E z n l q_msg R Ew El Ea) as (d & H & Co).
  rewrite (NgxHF.corresponds_plain _ _ Co) in H; [exact H|]. split; vm_compute; reflexivity.
Qed.
Lemma held_view e n l : nth_error (j_lives (nj unit e)) n = Some l -> NgxJoint.Held (l_end l) q_msg -> life_at [] l = at_k n -> exists d, NgxJoint.Held (l_end l) d /\ vq n = qv_of cxh (life_at [] l) d.
Proof. intros _ H Q. exists q_msg. split; [exact H|]. rewrite Q. reflexivity. Qed.

Lemma text_fin : HccFeedWit.fin1 = ngx_text m_post (rep true). Proof. vm_compute. reflexivity. Qed.
Lemma reads_fin t : t = HccFeedWit.fin1 -> exists r, Reads1 true m_post t [] r /\ RF own_fields = fin_view m_post (rp_code r) (plain (rp_fields r)) (rp_body r) (rp_close r).
Proof. intros ->. exists (value_of m_post (rep true)). split; [rewrite text_fin; exact (NgxRespText.ngx_reads true m_post (rep true) [] (rep_ok true) eq_refl)|]. rewrite got_fields. reflexivity. Qed.
Lemma reads_mid t : t = s100 -> exists why, Reads100 t [] why /\ RM = mid_view m_post.
Proof. intros ->. exists w100. split; [exact (reads_s100 [])|reflexivity]. Qed.
Lemma answers_fin j k : of_object j k m_post -> exists m, of_object j k m /\ exists r, nresp_ok r /\ HccFeedWit.fin1 = ngx_text m r /\ RF own_fields = fin_view m (nr_code r) (plain (ngx_fields r)) (ngx_body m r) (negb (nr_keep r)).
Proof. intros H. exists m_post. split; [exact H|]. exists (rep true). split; [exact (rep_ok true)|]. split; [exact text_fin|reflexivity]. Qed.

(** The views [vws w] are what [Views] asks for, in the states of the run. *)
Lemma run_views e x log n E w ls : Hap_at e x ->
  (Shows x log n R1 i2 /\ x_e (h_n unit e) = EA \/ Shows x log n R2 i4 /\ x_e (h_n unit e) = E5 /\ of_object (nj unit e) 1 m_post /\ 1 < length log) -> E = x_e (h_n unit e) -> of_object (nj unit e) 0 m_post ->
  log = repeat mW w ++ (if length log =? w then [] else [mP]) -> 0 < length log <= 2 -> j_lives (nj unit e) = ls -> (forall k l, nth_error ls k = Some l -> NgxJoint.Held (l_end l) q_msg /\ life_at [] l = at_k k) ->
  VIEWS e (vws w).
Proof.
  intros (P & L) Sh _ O0 Lg Ll Ls Hl.
  assert (Lo : hlog unit e = log) by (unfold hlog; rewrite P; destruct Sh as [((S1 & _) & _)|((S1 & _) & _)]; exact S1).
  assert (Mt : forall k g, nth_error log k = Some g -> meth_of (snd g) = m_post).
  { intros k g Eg. apply nth_error_In in Eg. rewrite Lg in Eg. apply in_app_or in Eg as [Eg|Eg]; [apply repeat_spec in Eg; subst g; vm_compute; reflexivity|]. destruct (length log =? w); [destruct Eg|]. destruct Eg as [<-|[]]. vm_compute. reflexivity. }
  split.
  - rewrite Lo. intros k m Em. destruct log as [|g1 [|g2 [|]]]; cbn [length] in *; try lia; destruct w as [|[|[|w]]]; cbn in Lg; try discriminate Lg; injection Lg as; subst;
      destruct k as [|[|k]]; cbn [nth_error] in Em; try (destruct k; discriminate Em); try discriminate Em; injection Em as <-; cbn [mW mP snd hx_eom h_exp h_part]; first [reflexivity|exists q_msg, false; split; [exact msg_octets|vm_compute; reflexivity]].
  - rewrite Ls. intros k l El. destruct (Hl k l El) as (H & Q). exists q_msg. split; [exact H|]. rewrite Q. reflexivity.
  - intros k y Ey. destruct Sh as [(_ & Ev)|(_ & Ev & O1 & _)]; rewrite Ev in Ey;
      (do 4 (destruct k as [|k]; [first [discriminate Ey|injection Ey as <-]; cbn [t_no t_fin t_txt]; first [exact (answers_fin _ _ O0)|exact (answers_fin _ _ O1)|exists m_post; split; [first [exact O0|exact O1]|split; reflexivity]]|]); destruct k; discriminate Ey).
  - rewrite Lo. unfold p_of in *. intros k y Ey. rewrite L in Ey.
    assert (Lg' : forall j, j < length log -> exists g, nth_error log j = Some g /\ meth_of (snd g) = m_post) by (intros j Lj; destruct (nth_error log j) as [g|] eqn:Eg; [exists g; split; [reflexivity|exact (Mt _ _ Eg)]|apply nth_error_None in Eg; lia]).
    destruct Sh as [((_ & _ & Er & Ei) & _)|((_ & _ & Er & Ei) & _ & _ & L1)]; rewrite Er in Ey; rewrite P, Ei;
      (do 4 (destruct k as [|k]; [first [discriminate Ey|injection Ey as <-; cbn [ev_no ev_fin ev_at];
        match goal with |- exists g, nth_error _ ?j = Some g /\ _ => destruct (Lg' j ltac:(lia)) as (g & Eg & Mg) end; exists g; split; [exact Eg|]; cbv zeta; rewrite Mg; first [apply reads_mid; vm_compute; reflexivity|apply reads_fin; vm_compute; reflexivity]]|]); destruct k; discriminate Ey).
Qed.

Lemma no_ip j o : j_cur j = Some o -> o_left o = false -> NgxPartial.ngx_ip j = None.
Proof. intros E L. unfold NgxPartial.ngx_ip. rewrite E, L. reflexivity. Qed.
Lemma none_ip j : j_cur j = None -> NgxPartial.ngx_ip j = None.
Proof. intros E. unfold NgxPartial.ngx_ip. rewrite E. reflexivity. Qed.
Lemma held_at e os n l : Erun2 e -> NgxEarly.early (nj unit e) = false -> Forall (fun o => o = t_exp) os -> length os <= 2 -> j_got (nj unit e) = enc (concat os) -> nth_error (j_lives (nj unit e)) n = Some l -> n < length os -> NgxJoint.Held (l_end l) q_msg.
Proof.
  intros R Ea Fo Lo Gt El Ln. destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (Od & _).
  refine (held_msg _ _ [] os n l (settled _ _ _ _ _ _ _ _ _ _ _ (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same _ _ (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Od) Ea) Fo Lo _ El Ln).
  rewrite app_nil_r. symmetry. exact Gt.
Qed.
Lemma of_life j k l : nth_error (j_lives j) k = Some l -> NgxJoint.Held (l_end l) q_msg -> of_object j k m_post.
Proof. intros E H. left. exists l. split; [exact E|exact (held_meth _ _ H)]. Qed.

(** One run ([a] to [f]), and another end of its first request ([g]).  For
    each state: the views are what [Views] asks for, and the verdict. *)
Theorem run_seen : exists a b c d e f g,
  Erun2 a /\ go a b /\ go b c /\ go c d /\ go d e /\ go e f /\ go a g /\
  (* IV855: a response, and nothing of the body sent *)
  (h_c unit a = hd2 /\ h_r unit a = th /\ NgxEarly.early (nj unit a) = true /\ VIEWS a (vws 0) /\
     HGap (Ex true true a (vws 0)) /\ HViol (Ex false true a (vws 0)) /\ HGap (Ex false false a (vws 0))) /\
  (* IV856: the body discarded, and the connection kept *)
  (h_c unit b = hd2 ++ bd /\ NgxEarly.early (nj unit b) = false /\ (forall h q, Went h 0 q (x_f (h_n unit b)) <-> h = Discarded /\ (Z.of_nat (length th) <= q < Z.of_nat (length t_exp))%Z) /\ VIEWS b (vws 1) /\ HSafe (Ex true true b (vws 1)) /\ HViol (Ex true true b raw)) /\
  (j_cur (nj unit c) = None /\ j_over (nj unit c) = false /\ VIEWS c (vws 1) /\ HSafe (Ex true true c (vws 1))) /\
  (* IV858: the connection used again *)
  (h_c unit d = (hd2 ++ bd) ++ hd2 /\ NgxEarly.early (nj unit d) = true /\ VIEWS d (vws 1) /\ HGap (Ex true true d (vws 1)) /\ HViol (Ex false true d (vws 1)) /\ HGap (Ex false false d (vws 1))) /\
  (h_c unit e = all_c /\ h_n unit e = h_n unit d /\ VIEWS e (vws 2) /\ Verdict (gof unit e) /\ HGap (Ex true true e (vws 2))) /\
  (h_c unit f = all_c /\ NgxEarly.early (nj unit f) = false /\ j_over (nj unit f) = false /\ x_e (h_n unit f) = E5 /\ VIEWS f (vws 2) /\ HSafe (Ex true true f (vws 2))) /\
  (* IV857: the connection closed *)
  (h_c unit g = hd2 /\ h_r unit g = th /\ x_f (h_n unit g) = [FShut] /\ j_over (nj unit g) = true /\ VIEWS g (vws 0) /\ HGap (Ex true true g (vws 0))).
Proof.
  destruct run_all as (a & b & c & d & e & l1 & o & cc & (Ra & G1 & G2 & G3 & G4 & (Ha1 & Ha2 & _ & Ha4 & Ha5 & _ & Ha7) & (Hb1 & _ & _ & Hb4 & Hb5 & Hb6 & _ & _ & Hb9) & (Hc1 & _ & Hc3 & Hc4) & (Hd1 & _ & _ & Hd4 & Hd5 & _ & Hd7 & Hd8 & _) & (He1 & He2 & _ & Tw)) &
    (Pa & Pb & Pc & Pd & Pe) & Ia & Id & At1 & _ & Gb & (ob1 & Cb & Lb) & (Va & Vb & Vc) & (oa1 & Ca & La & Ma) & Md & Vd & (f & l2 & o2 & G5 & Hf1 & _ & Pf & Hf4 & Vf & Hf5 & Hf6 & Cf & Lf & Gf & At2 & _) & (g & o3 & G6 & Hg1 & Hg2 & Pg & Hg4 & Hg5 & Vg & Hg6 & Cg & Lg & Mg & Ig)).
  assert (Rb : Erun2 b) by exact (go_run _ _ Ra G1). assert (Rf : Erun2 f) by exact (go_run _ _ (go_run _ _ (go_run _ _ (go_run _ _ Rb G2) G3) G4) G5).
  assert (H1 : NgxJoint.Held (l_end l1) q_msg).
  { refine (held_at b [t_exp] 0 l1 Rb Hb4 ltac:(repeat constructor) ltac:(cbn; lia) _ _ ltac:(cbn; lia)); [unfold nj; rewrite Gb; cbn [concat]; rewrite app_nil_r; reflexivity|unfold nj; rewrite Hb6; reflexivity]. }
  assert (H2 : NgxJoint.Held (l_end l2) q_msg).
  { refine (held_at f [t_exp; t_exp] 1 l2 Rf Hf4 ltac:(repeat constructor) ltac:(cbn; lia) _ _ ltac:(cbn; lia)); [unfold nj; rewrite Gf; cbn [concat]; rewrite app_nil_r; reflexivity|unfold nj; rewrite Hf6; reflexivity]. }
  destruct shows as (S2 & S4 & S5 & T4 & T6). destruct events as (E1 & E2).
  assert (L0 : forall k l, nth_error (@nil life) k = Some l -> NgxJoint.Held (l_end l) q_msg /\ life_at [] l = at_k k) by (intros [|k] l X; discriminate X).
  assert (L1 : forall k l, nth_error [l1] k = Some l -> NgxJoint.Held (l_end l) q_msg /\ life_at [] l = at_k k) by (intros [|[|k]] l X; try discriminate X; injection X as <-; split; [exact H1|exact At1]).
  assert (L2 : forall k l, nth_error [l1; l2] k = Some l -> NgxJoint.Held (l_end l) q_msg /\ life_at [] l = at_k k) by (intros [|[|[|k]]] l X; try discriminate X; injection X as <-; split; [exact H1|exact At1|exact H2|rewrite At2; vm_compute; reflexivity]).
  assert (M1 : map (life_at []) [l1] = [at_k 0]) by (cbn [map]; rewrite At1; reflexivity).
  assert (M2 : map (life_at []) [l1; l2] = [at_k 0; at_k 1]) by (cbn [map]; rewrite At1, At2; vm_compute; reflexivity).
  assert (He6 : j_lives (nj unit e) = [l1]) by (unfold nj; rewrite He2; exact Hd7).
  assert (Oa : of_object (nj unit a) 0 m_post) by (right; unfold nj; rewrite Ha7; split; [reflexivity|eauto]).
  assert (Og : of_object (nj unit g) 0 m_post) by (right; unfold nj; rewrite Hg6; split; [reflexivity|eauto]).
  assert (O1 : forall x, j_lives (nj unit x) = [l1] -> of_object (nj unit x) 0 m_post) by (intros x X; apply (of_life _ 0 l1); [rewrite X; reflexivity|exact H1]).
  assert (Od : of_object (nj unit d) 1 m_post).
  { right. unfold nj. rewrite Hd7. split; [reflexivity|]. exists o. split; [exact Hd8|]. split; [|exact Md]. assert (X := tw_left _ _ _ _ Tw). exact X. }
  assert (Oe : of_object (nj unit e) 1 m_post) by (unfold nj; rewrite He2; exact Od).
  assert (Sa : forall x, Hap_at x V2 -> j_lives (nj unit x) = [] -> NgxPartial.ngx_ip (nj unit x) = Some (0, length th) -> x_e (h_n unit x) = EA -> forall al wc v, Ex al wc x v = look [mP] n_th R1 [] (Some (0, n_th)) (j_over (nj unit x)) R1 al wc v).
  { intros x P Q I Q2 al wc v. apply (seen_is x V2 [mP] n_th R1 i2 [] (Some (0, n_th)) _ EA R1 al wc v P S2); [rewrite Q; reflexivity|exact I|reflexivity|exact Q2|exact E1]. }
  assert (Sb : forall x y, Hap_at x y -> Shows y [mW] n_t R1 i2 -> j_lives (nj unit x) = [l1] -> NgxPartial.ngx_ip (nj unit x) = None -> j_over (nj unit x) = false -> x_e (h_n unit x) = EA -> forall al wc v, Ex al wc x v = look_b al wc v).
  { intros x y P Q Q1 I Q2 Q3 al wc v. apply (seen_is x y [mW] n_t R1 i2 [at_k 0] None false EA R1 al wc v P Q); [rewrite Q1; exact M1|exact I|exact Q2|exact Q3|exact E1]. }
  assert (Sd : forall al wc v, Ex al wc d v = look_d al wc v).
  { intros al wc v. apply (seen_is d U4 _ _ R2 i4 [at_k 0] (Some (n_t, n_t + n_th)) false E5 R2 al wc v Pd T4); [unfold nj; rewrite Hd7; exact M1|exact Id|exact Vd|exact Hd5|exact E2]. }
  assert (Se : forall al wc v, Ex al wc e v = look_e al wc v).
  { intros al wc v. apply (seen_is e U6 _ _ R2 i4 [at_k 0] (Some (n_t, n_t + n_th)) false E5 R2 al wc v Pe T6); [rewrite He6; exact M1|unfold nj; rewrite He2; exact Id|unfold nj; rewrite He2; exact Vd|rewrite He2; exact Hd5|exact E2]. }
  assert (Sf : forall al wc v, Ex al wc f v = look_f al wc v).
  { intros al wc v. apply (seen_is f U6 _ _ R2 i4 [at_k 0; at_k 1] None false E5 R2 al wc v Pf T6); [unfold nj; rewrite Hf6; exact M2|exact (no_ip _ _ Cf Lf)|exact Vf|exact Hf5|exact E2]. }
  exists a, b, c, d, e, f, g. do 7 (split; [assumption|]). split; [|split; [|split; [|split; [|split; [|split]]]]].
  - do 3 (split; [assumption|]). split; [refine (run_views a V2 [mP] n_th _ 0 [] Pa (or_introl (conj S2 Ha5)) eq_refl Oa eq_refl _ Ha7 L0); cbn; lia|].
    rewrite !(Sa a Pa Ha7 Ia Ha5). unfold nj. rewrite Va. split; [exact a_gap|exact a_short].
  - do 2 (split; [assumption|]). split; [exact Hb9|]. split; [refine (run_views b V4 [mW] n_t _ 1 [l1] Pb (or_introl (conj S4 Hb5)) eq_refl (O1 b Hb6) eq_refl _ Hb6 L1); cbn; lia|].
    rewrite !(Sb b V4 Pb S4 Hb6 (no_ip _ _ Cb Lb) Vb Hb5). split; [exact b_safe|exact b_raw].
  - do 2 (split; [assumption|]). split; [refine (run_views c V5 [mW] n_t _ 1 [l1] Pc (or_introl (conj S5 Hc4)) eq_refl (O1 c Hc3) eq_refl _ Hc3 L1); cbn; lia|].
    rewrite (Sb c V5 Pc S5 Hc3 (none_ip _ Hc1) Vc Hc4). exact b_safe.
  - do 2 (split; [assumption|]). split; [refine (run_views d U4 [mW; mP] _ _ 1 [l1] Pd (or_intror (conj T4 (conj Hd5 (conj Od _)))) eq_refl (O1 d Hd7) eq_refl _ Hd7 L1); cbn; lia|].
    rewrite !Sd. split; [exact d_gap|exact d_short].
  - do 2 (split; [assumption|]). split; [refine (run_views e U6 [mW; mW] _ _ 2 [l1] Pe (or_intror (conj T6 (conj _ (conj Oe _)))) eq_refl (O1 e He6) eq_refl _ He6 L1); [rewrite He2; exact Hd5|cbn; lia|cbn; lia]|].
    split; [exact (two_verdict _ _ _ _ Tw)|]. rewrite Se. exact e_gap.
  - do 4 (split; [assumption|]). split; [refine (run_views f U6 [mW; mW] _ _ 2 [l1; l2] Pf (or_intror (conj T6 (conj Hf5 (conj _ _)))) eq_refl _ eq_refl _ Hf6 L2); [apply (of_life _ 1 l2); [unfold nj; rewrite Hf6; reflexivity|exact H2]|cbn; lia|apply (of_life _ 0 l1); [unfold nj; rewrite Hf6; reflexivity|exact H1]|cbn; lia]|].
    rewrite Sf. exact f_safe.
  - do 4 (split; [assumption|]). split; [refine (run_views g V2 [mP] n_th _ 0 [] Pg (or_introl (conj S2 Hg4)) eq_refl Og eq_refl _ Hg6 L0); cbn; lia|].
    rewrite (Sa g Pg Hg6 Ig Hg4). unfold nj. rewrite Vg. exact g_gap.
Qed.

(** *** Closed: never safe, in any later state (IV857) *)
Lemma go_later a b : go a b -> later_on unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Sends2 hd2 [] a b.
Proof. induction 1 as [|x y _ IH S]; [constructor|econstructor; [exact IH|exact S]]. Qed.
Theorem closed_never_safe g g' : j_over (nj unit g) = true -> NgxPartial.ngx_ip (nj unit g) <> None -> go g g' -> forall all wc v, ~ HSafe (Ex all wc g' v).
Proof.
  intros Ov N G all wc v. destruct (closed_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (go_later _ _ G) Ov) as (Q & _). apply begun_not_safe. unfold nj in *. rewrite Q. exact N.
Qed.
(** The same for the end by the lingering close, where the octets of the body
    came and were dropped. *)
Theorem lingers_never_safe : exists g, Erun2 g /\ x_f (h_n unit g) = [FLost (Z.of_nat (length th)) (Z.of_nat (length t_exp)); FShut] /\ x_e (h_n unit g) = EA /\ forall g', go g g' -> forall all wc v, ~ HSafe (Ex all wc g' v).
Proof.
  destruct lingers as (a & b & o & Ra & G & _ & (_ & _ & _ & Ev & Ov & _ & _ & Fx & _ & Ip)). exists b. split; [exact (go_run _ _ Ra G)|]. split; [exact Fx|]. split; [exact Ev|].
  intros g' G'. exact (closed_never_safe b g' Ov Ip G').
Qed.
