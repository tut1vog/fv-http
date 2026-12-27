(** * SD-II-T-I: HCC-X0 run on the HF instances of HTTP/1.1, HTTP/2, HTTP/3 (T20)

    Each side's view of a message is computed from the HF message:
    method, target (HCC v1's fixed identity [RCore5.tview_of] on method,
    path and authority or Host), content.  The extraction mirrors the
    server side as in [XH2], [XH1] (T1-5). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 SFinal XCand.
From FvHttp Require HFMulti HFMultiEx XStream XH1 XH2 XH3 XH3J HFH3Audit HFH3Fields SNTarget HFTargetUri HFResource HFOrigin HFH3Examples HFH2Frames HFH2Message HFH3Frames HFContext HFClientConn.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition lookup (n : bytes) (fs : list field) : option bytes :=
  match find (fun f => bytes_eqb (fst f) n) fs with Some f => Some (snd f) | None => None end.

(** F204: the target identity is made with the request's own scheme.
    [cx_of] gives the connection context that fixes the scheme named by
    [:scheme]; a missing or unknown [:scheme] gives no context and no
    target view, so the view is incomplete instead of read as [http]. *)
Definition cx_of (s : option bytes) : option HFTargetUri.inbound :=
  match s with
  | Some s => if bytes_eqb s (B "https") then Some (HFTargetUri.mkIn (Some HFResource.Https) true None)
              else if bytes_eqb s (B "http") then Some (HFTargetUri.mkIn (Some HFResource.Http) false None) else None
  | None => None
  end.

Definition sec (m s p a : option bytes) (c : bytes) : mview :=
  match m, cx_of s, p, a with
  | Some m, Some cx, Some p, Some a => MV true (Some m) (Some (tview_of cx (m, p, [(B "Host", a)], []))) (Some c)
  | _, _, _, _ => MV true m None (Some c)
  end.

Definition head_view (fs : list field) (c : bytes) : mview :=
  match lookup (B ":method") fs with
  | Some _ => sec (lookup (B ":method") fs) (lookup (B ":scheme") fs) (lookup (B ":path") fs) (lookup (B ":authority") fs) c
  | None => MV false (lookup (B ":status") fs) None (Some c)
  end.

(** HTTP/2 events of one stream: the first header block that is not an
    interim (1xx) response. *)
Definition interim_fs (fs : list field) : bool :=
  match lookup (B ":status") fs with Some (c :: _) => Byte.eqb c "1"%byte | _ => false end.
Definition h2view (es : list HFH2Frames.event) : mview :=
  match find (fun e => match e with HFH2Frames.Head _ fs => negb (interim_fs fs) | _ => false end) es with
  | Some (HFH2Frames.Head _ fs) => head_view fs (HFH2Message.body es)
  | _ => MV false None None None
  end.

(** HTTP/3 frames of one stream. *)
Definition h3body := flat_map (fun e => match e with HFH3Frames.Data b => b | _ => [] end).
Definition h3view (es : list HFH3Frames.event) : mview :=
  match filter (fun e => match e with HFH3Frames.Headers _ => true | _ => false end) es with
  | HFH3Frames.Headers fs :: _ => head_view fs (h3body es)
  | _ => MV false None None None
  end.

(** HTTP/1.1 messages. *)
Definition h1view (v : XH1.v1) : mview :=
  match v with
  | inl q => MV true (Some (req_method q)) (Some (tview_of SNTarget.cxh (req_method q, req_target q, req_fields q, []))) (Some (req_body q))
  | inr r => MV false (Some (B "rsp")) None (Some (rsp_body r))
  end.

Definition vmap {A} (f : A -> mview) (o : @XStream.xobs A) : @XStream.xobs mview :=
  let g := map (fun x => (fst x, f (snd x))) in
  XStream.XObs (g (XStream.wq o)) (g (XStream.rq o)) (g (XStream.wr o)) (g (XStream.rr o)) (XStream.cx o).

Lemma keys_vmap {A} (f : A -> mview) l : XStream.keys (map (fun x => (fst x, f (snd x))) l) = XStream.keys l.
Proof. unfold XStream.keys. rewrite map_map. reflexivity. Qed.

Lemma wf_vmap {A} (f : A -> mview) o : XStream.XWF o -> XStream.XWF (vmap f o).
Proof. unfold XStream.XWF, vmap. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx]. rewrite !keys_vmap. exact (fun W => W). Qed.

(** With the server side mirrored, the views agree. *)
Lemma cons_mirror {A} (f : A -> mview) o : XStream.rq o = XStream.wq o -> XStream.rr o = XStream.wr o -> XStream.XCons mok (vmap f o).
Proof.
  intros Q R. unfold vmap. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx]. rewrite Q, R. split; intros k v I; exists v; split; [exact I|apply mok_refl|exact I|apply mok_refl].
Qed.

Lemma complete_vmap {A} (f : A -> mview) o : (forall k, In k (XStream.keys (XStream.wq o)) -> In k (XStream.keys (XStream.rq o))) ->
  (forall k, In k (XStream.keys (XStream.wq o)) -> In k (XStream.keys (XStream.rr o)) \/ In k (XStream.cx o)) ->
  (forall x, In x (XStream.wq o ++ XStream.rq o ++ XStream.wr o ++ XStream.rr o) -> mfull (f (snd x))) ->
  XStream.XComplete mfull (vmap f o).
Proof.
  intros A1 A2 F. unfold XStream.XComplete, vmap. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx]. rewrite !keys_vmap. split; [exact A1|split; [exact A2|]].
  intros x I. rewrite <- !map_app in I. apply in_map_iff in I. destruct I as (y & <- & Y). exact (F y Y).
Qed.

Ltac full_by := intros x I; cbn in I; repeat (destruct I as [<-|I]; [split; [vm_compute; discriminate|split; [vm_compute; intros Q; first [discriminate Q|eexists _, _; split; [reflexivity|split; reflexivity]]|vm_compute; discriminate]]|]); destruct I.

(** ** HTTP/2: the two HF executions are safe under HCC-X0 in both
    completion orders; attribution by completion order is a violation. *)
Theorem h2_inorder : XSafe (vmap h2view (XH2.xobs_of [1; 3] XH2.inorder)).
Proof.
  split; [apply wf_vmap; exact (proj1 XH2.inorder_safe)|split; [|apply cons_mirror; reflexivity]].
  destruct XH2.inorder_safe as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.



Theorem h2_reverse : XSafe (vmap h2view (XH2.xobs_of [1; 3] XH2.reverse)).
Proof.
  split; [apply wf_vmap; exact (proj1 XH2.reverse_safe)|split; [|apply cons_mirror; reflexivity]].
  destruct XH2.reverse_safe as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.

Theorem h2_order_proxy : XViol (vmap h2view XH2.order_proxy).
Proof.
  split; [apply wf_vmap; exact (proj1 XH2.order_proxy_viol)|]. intros (_ & R).
  destruct (R 1 (h2view (XH2.srsp XH2.reverse 3)) (or_introl eq_refl)) as (r & I & (_ & _ & Cn)).
  cbn in I. destruct I as [E|[E|[]]]; [|discriminate E]. inversion E; subst r. revert Cn. vm_compute. intros Cn. specialize (Cn _ _ eq_refl eq_refl). discriminate Cn.
Qed.

Theorem h2_early : XSafe (vmap h2view (XH2.xobs_of [1] XH2.early)).
Proof.
  split; [apply wf_vmap; exact (proj1 XH2.early_safe)|split; [|apply cons_mirror; reflexivity]].
  destruct XH2.early_safe as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.

(** F200: the same attribution by order on an execution whose two
    responses have the same content is safe under HCC-X0. *)
Theorem h2_same_proxy : XSafe (vmap h2view XH2.same_proxy).
Proof.
  pose proof (proj2 XH2.same_proxy_correct) as S. rewrite (proj1 XH2.same_proxy_correct) in S |- *.
  split; [apply wf_vmap; exact (proj1 S)|split; [|apply cons_mirror; reflexivity]].
  destruct S as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.

(** ** HTTP/3. *)
Theorem h3_two : XSafe (vmap h3view (XH3.xh3 [(4, XH3.rs4); (0, XH3.rs0)])).
Proof.
  split; [apply wf_vmap; exact (proj1 XH3.h3_safe)|split; [|apply cons_mirror; reflexivity]].
  destruct XH3.h3_safe as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.

Theorem h3_swapped : XViol (vmap h3view (XH3.xh3 [(0, XH3.rs4); (4, XH3.rs0)])).
Proof.
  split; [apply wf_vmap; exact (proj1 XH3.h3_swapped_viol)|]. intros (_ & R).
  destruct (R 0 (h3view XH3.rs4) (or_introl eq_refl)) as (r & I & (_ & _ & Cn)).
  cbn in I. destruct I as [E|[E|[]]]; [discriminate E|]. inversion E; subst r. revert Cn. vm_compute. intros Cn. specialize (Cn _ _ eq_refl eq_refl). discriminate Cn.
Qed.

(** F202: the two streams as two transactions of one HTTP/3 connection
    ([XH3J.two_rows], on the two endpoints' journals): safe. *)
Theorem h3_joint : HFH3Audit.completed_set XH3J.server XH3J.client HFH3Fields.unextended HFH3Examples.no_hop HFH3Examples.no_extra XH3J.nocheck XH3J.rows /\
  XSafe (vmap h3view XH3J.obs).
Proof. split; [exact XH3J.two_rows|rewrite (proj1 XH3J.obs_rows); exact h3_two]. Qed.

(** ** HTTP/1.1: HF's client run with an unanswered second request is a
    gap under HCC-X0 as well. *)
Theorem h1_unanswered ro : exists s, HFClientConn.KRun (HFClientConn.mkCcfg ro true HFContext.Should) HFClientConn.cfresh s /\
  XGap (vmap h1view (XH1.xobs_h1 s)).
Proof.
  destruct (XH1.h1_unanswered_gap ro) as (s & R & (W & N & _) & _). exists s. split; [exact R|].
  split; [apply wf_vmap; exact W|split; [|apply cons_mirror; reflexivity]].
  intros (C1 & C & _). apply N. split; [|split; [|intros x _; exact I]].
  - unfold vmap in C1. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx] in C1. rewrite !keys_vmap in C1. exact C1.
  - unfold vmap in C. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx] in C. rewrite !keys_vmap in C. exact C.
Qed.

(** F203: the complete pipelined run of [HFMultiEx.two_done], with the
    server's own log and responses: safe under HCC-X0. *)
Theorem h1_pipeline : HFMulti.Steady HFMultiEx.cl2 HFMultiEx.origin2 (HFMultiEx.two_k, HFMultiEx.two_s) /\
  XSafe (vmap h1view (XH1.xobs_conn HFMultiEx.two_k HFMultiEx.two_s)).
Proof.
  destruct XH1.h1_pipeline_safe as (Sy & W & (C1 & C2 & _) & Cs). split; [exact Sy|].
  split; [apply wf_vmap; exact W|split; [apply complete_vmap; [exact C1|exact C2|]; rewrite XH1.pipe_obs_eq; full_by|]].
  rewrite XH1.pipe_obs_eq. split; intros k v I; exists v; split; [exact I|apply mok_refl|exact I|apply mok_refl].
Qed.

(** T07 under HCC-X0: the view of the stream with a 103 is the final
    response's. *)
Theorem h2_interim : XSafe (vmap h2view (XH2.xobs_of [1] XH2.interim)) /\ mm (h2view (XH2.srsp XH2.interim 1)) = Some (B "200").
Proof.
  split; [|reflexivity].
  split; [apply wf_vmap; exact (proj1 (proj1 XH2.interim_safe))|split; [|apply cons_mirror; reflexivity]].
  destruct (proj1 XH2.interim_safe) as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.

(** ** F204: the scheme is kept. *)
Definition https_id (v : mview) : Prop :=
  exists t i, mt v = Some t /\ tcls t = SNTarget.TIdent /\ tid t = Some i /\ HFOrigin.o_scheme (HFOrigin.i_origin i) = HFResource.Https.

(** The HTTP/2 and HTTP/3 requests of the instances above are https
    targets, on both sides. *)
Theorem h2_https : https_id (h2view (XH2.sreq XH2.inorder 1)) /\ https_id (h2view (XH2.sreq XH2.inorder 3)) /\
  https_id (h2view (XH2.sreq XH2.reverse 1)) /\ https_id (h2view (XH2.sreq XH2.reverse 3)).
Proof. repeat split; (eexists _, _; split; [reflexivity|split; [reflexivity|split; [reflexivity|reflexivity]]]). Qed.

Theorem h3_https : https_id (h3view HFH3Examples.qstream).
Proof. eexists _, _; split; [reflexivity|split; [reflexivity|split; [reflexivity|reflexivity]]]. Qed.

(** The same authority, path and query under two schemes: two targets. *)
Definition hs (s : bytes) : list field := [(B ":method", B "GET"); (B ":scheme", s); (B ":authority", B "a"); (B ":path", B "/x?q")].
Definition sobs (s s' : bytes) : @XStream.xobs mview :=
  XStream.XObs [(1, head_view (hs s) [])] [(1, head_view (hs s') [])] [] [] [].

Theorem scheme_viol : XViol (sobs (B "https") (B "http")).
Proof.
  split; [split; [repeat constructor; intros []|split; [repeat constructor; intros []|split; [constructor|split; [constructor|split; [intros k []|intros k []]]]]]|].
  intros (Q & _). destruct (Q 1 _ (or_introl eq_refl)) as (v & [E|[]] & (_ & T & _)). injection E as <-.
  revert T. vm_compute. intros T. specialize (T _ _ eq_refl eq_refl _ _ eq_refl eq_refl). discriminate T.
Qed.

(** A missing or unknown [:scheme] is not read as [http]: no target view. *)
Theorem scheme_missing : mt (head_view [(B ":method", B "GET"); (B ":authority", B "a"); (B ":path", B "/x")] []) = None /\
  mt (head_view (hs (B "ftp")) []) = None /\ ~ mfull (head_view (hs (B "ftp")) []).
Proof.
  split; [reflexivity|split; [reflexivity|]]. intros (_ & D & _). destruct (D eq_refl) as (t & x & E & _). discriminate E.
Qed.

(** ** F201: mirrored keys alone do not make HCC-X0 safe.  No event, two
    keys: safe for the mirrored observation ([XH2.mirror_empty]), a gap
    for HCC-X0, whose views must be full. *)
Theorem x0_empty_gap : XGap (vmap h2view (XH2.xobs_of [1; 3] [])).
Proof.
  split; [apply wf_vmap; exact (proj1 XH2.mirror_empty)|split; [|apply cons_mirror; reflexivity]].
  intros (_ & _ & F). destruct (F (1, h2view [])) as (M & _); [cbn; auto|]. apply M. reflexivity.
Qed.

(** ** F205: lifecycle.  An early response followed by a reset, and the
    same without the reset (the request still open), give one HCC-X0
    observation and one verdict, Safe: HCC-X0 does not see whether the
    request ended, was aborted or is still being sent.  An expressive
    gap, registered (T1-9); the lifecycle is T-II's (T29-T32). *)
Theorem x0_lifecycle_gap : vmap h2view (XH2.xobs_of [1] XH2.early) = vmap h2view (XH2.xobs_of [1] XH2.early_open) /\
  XSafe (vmap h2view (XH2.xobs_of [1] XH2.early_open)) /\ XSafe (vmap h2view (XH2.xobs_of [1] XH2.early)).
Proof.
  assert (E : vmap h2view (XH2.xobs_of [1] XH2.early) = vmap h2view (XH2.xobs_of [1] XH2.early_open)) by reflexivity.
  split; [exact E|split; [rewrite <- E|]; exact h2_early].
Qed.

(** Cancellation under HCC-X0 itself ([mok], [mfull]): HF's cancelled
    request with the cancellation recorded is safe; without the record,
    a gap. *)
Theorem h2_cancel : XSafe (vmap h2view XH2.cancel_obs).
Proof.
  destruct (proj2 XH2.cancel_safe) as (W & (C1 & C2 & _) & _).
  split; [apply wf_vmap; exact W|split; [apply complete_vmap; [exact C1|exact C2|]; full_by|apply cons_mirror; reflexivity]].
Qed.

Theorem h2_cancel_unrecorded : XGap (vmap h2view (XStream.XObs (XStream.wq XH2.cancel_obs) (XStream.rq XH2.cancel_obs) [] [] [])).
Proof.
  destruct XH2.cancel_unrecorded_gap as (W & N & _).
  split; [apply wf_vmap; exact W|split; [|apply cons_mirror; reflexivity]].
  intros (_ & C & _). apply N. split; [intros k K; exact K|split; [|intros x _; exact I]].
  intros k K. destruct (C k K) as [X|X]; [left|right]; exact X.
Qed.
