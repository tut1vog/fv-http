(** * SD-II-T-I: HCC-X0 run on the HF instances of HTTP/1.1, HTTP/2, HTTP/3 (T20)

    Each side's view of a message is computed from the HF message:
    method, target (HCC v1's fixed identity [RCore5.tview_of] on method,
    path and authority or Host), content.  The extraction mirrors the
    server side as in [XH2], [XH1] (T1-5). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 SFinal XCand.
From FvHttp Require XStream XH1 XH2 XH3 SNTarget HFH2Frames HFH2Message HFH3Frames HFContext HFClientConn.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition lookup (n : bytes) (fs : list field) : option bytes :=
  match find (fun f => bytes_eqb (fst f) n) fs with Some f => Some (snd f) | None => None end.

Definition sec (m p a : option bytes) (c : bytes) : mview :=
  match m, p, a with
  | Some m, Some p, Some a => MV true (Some m) (Some (tview_of SNTarget.cxh (m, p, [(B "Host", a)], []))) (Some c)
  | _, _, _ => MV true m None (Some c)
  end.

Definition head_view (fs : list field) (c : bytes) : mview :=
  match lookup (B ":method") fs with
  | Some _ => sec (lookup (B ":method") fs) (lookup (B ":path") fs) (lookup (B ":authority") fs) c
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

Ltac full_by := intros x I; cbn in I; repeat (destruct I as [<-|I]; [split; [vm_compute; discriminate|split; [vm_compute; intros Q; first [discriminate Q|eexists _, _; split; reflexivity]|vm_compute; discriminate]]|]); destruct I.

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

(** T07 under HCC-X0: the view of the stream with a 103 is the final
    response's. *)
Theorem h2_interim : XSafe (vmap h2view (XH2.xobs_of [1] XH2.interim)) /\ mm (h2view (XH2.srsp XH2.interim 1)) = Some (B "200").
Proof.
  split; [|reflexivity].
  split; [apply wf_vmap; exact (proj1 (proj1 XH2.interim_safe))|split; [|apply cons_mirror; reflexivity]].
  destruct (proj1 XH2.interim_safe) as (_ & (C1 & C2 & _) & _). apply complete_vmap; [exact C1|exact C2|]. full_by.
Qed.
