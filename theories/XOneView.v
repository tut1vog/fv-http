(** * SD-II-T-II: the message view of HCC-X1 (T30, T33-T35)

    One view per message instance: its role (request, interim response,
    final response, T33), the method of a request or the status of a
    response, the target identity of a request with its own scheme (T34,
    [XRun.cx_of]), the fields and trailer fields compared by
    [RField5.fsame] (SD-II-N's per-name comparison, T35), the content.
    The target is compared only between determined identities
    ([SFinal.tok_u]); a request whose target is not identified, or whose
    class is outside the identity domain, is incomplete (F204).

    Extraction (T30): on HTTP/2 every header block of a response stream
    that is an interim (1xx) response is an instance of its own; the
    first header block that is not one starts the final response, which
    takes the stream's content and, as trailer fields, the fields of the
    later header blocks.  On HTTP/3 likewise for the [Headers] frames.
    On HTTP/1.1 the responses HF records are already one per instance
    (interim or final by status). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 RHop4 SFinal.
From FvHttp Require RField5 SNTarget XRun H1Ser HFH2Frames HFH2Message HFH3Frames.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Inductive role1 := QReq | QInterim | QFinal.

Record view1 := V1 { vrole : role1; vm : option bytes; vt : option tview; vf : option (list field); vc : option bytes; vtr : option (list field) }.

Definition vok1 (a b : view1) : Prop :=
  vrole a = vrole b /\ agree eq (vm a) (vm b) /\ agree tok_u (vt a) (vt b) /\
  agree RField5.fsame (vf a) (vf b) /\ agree eq (vc a) (vc b) /\ agree RField5.fsame (vtr a) (vtr b).

Definition vfull1 (a : view1) : Prop :=
  vm a <> None /\ (vrole a = QReq -> exists t x, vt a = Some t /\ tcls t = SNTarget.TIdent /\ tid t = Some x) /\
  vf a <> None /\ vc a <> None /\ vtr a <> None.

Definition final1 (a : view1) : bool := match vrole a with QFinal => true | _ => false end.

Lemma fsame_refl fs : RField5.fsame fs fs.
Proof. intros n. apply SNField.fkeep_eq. reflexivity. Qed.

Lemma vok1_refl a : vok1 a a.
Proof.
  split; [reflexivity|split; [intros x y E F; congruence|split; [|split; [|split; [intros x y E F; congruence|]]]]].
  - intros t t' E F. rewrite E in F. injection F as <-. apply tok_u_of_eq. reflexivity.
  - intros x y E F. rewrite E in F. injection F as <-. apply fsame_refl.
  - intros x y E F. rewrite E in F. injection F as <-. apply fsame_refl.
Qed.

(** ** Fields *)
Definition pseudo (f : field) : bool := match fst f with c :: _ => Byte.eqb c ":"%byte | [] => false end.
Definition regular (fs : list field) : list field := filter (fun f => negb (pseudo f)) fs.
Definition target_of (fs : list field) : option tview :=
  match XRun.lookup (B ":method") fs, XRun.cx_of (XRun.lookup (B ":scheme") fs), XRun.lookup (B ":path") fs, XRun.lookup (B ":authority") fs with
  | Some m, Some cx, Some p, Some a => Some (tview_of cx (m, p, [(B "Host", a)], []))
  | _, _, _, _ => None
  end.

Definition rqview (fs : list field) (c : bytes) (tr : list field) : view1 :=
  V1 QReq (XRun.lookup (B ":method") fs) (target_of fs) (Some (regular fs)) (Some c) (Some tr).
Definition imview (fs : list field) : view1 := V1 QInterim (XRun.lookup (B ":status") fs) None (Some (regular fs)) (Some []) (Some []).
Definition fnview (fs : list field) (c : bytes) (tr : list field) : view1 :=
  V1 QFinal (XRun.lookup (B ":status") fs) None (Some (regular fs)) (Some c) (Some tr).

(** ** HTTP/2 *)
Definition h2heads (es : list HFH2Frames.event) : list (list field) :=
  flat_map (fun e => match e with HFH2Frames.Head _ fs => [fs] | _ => [] end) es.

Definition h2req (es : list HFH2Frames.event) : option view1 :=
  match h2heads es with fs :: tr => Some (rqview fs (HFH2Message.body es) (flat_map regular tr)) | [] => None end.

(** Response instances: the interim ones, then the final one. *)
Fixpoint rinst (hs : list (list field)) (c : bytes) : list view1 :=
  match hs with
  | [] => []
  | fs :: tl => if XRun.interim_fs fs then imview fs :: rinst tl c else [fnview fs c (flat_map regular tl)]
  end.

Definition h2rsp (es : list HFH2Frames.event) : list view1 := rinst (h2heads es) (HFH2Message.body es).

(** ** HTTP/3 *)
Definition h3heads (es : list HFH3Frames.event) : list (list field) :=
  flat_map (fun e => match e with HFH3Frames.Headers fs => [fs] | _ => [] end) es.
Definition h3req (es : list HFH3Frames.event) : option view1 :=
  match h3heads es with fs :: tr => Some (rqview fs (XRun.h3body es) (flat_map regular tr)) | [] => None end.
Definition h3rsp (es : list HFH3Frames.event) : list view1 := rinst (h3heads es) (XRun.h3body es).

(** ** HTTP/1.1: the target with the connection's scheme. *)
Definition h1req (cx : HFTargetUri.inbound) (q : request) : view1 :=
  V1 QReq (Some (req_method q)) (Some (tview_of cx (req_method q, req_target q, req_fields q, []))) (Some (req_fields q)) (Some (req_body q)) (Some (req_trailers q)).
Definition h1rsp (r : response) : view1 :=
  V1 (if rsp_status r <? 200 then QInterim else QFinal) (Some (H1Ser.dec (rsp_status r))) None (Some (rsp_fields r)) (Some (rsp_body r)) (Some (rsp_trailers r)).

Definition is_some {A} (x : option A) : bool := match x with Some _ => true | None => false end.
Definition tident (t : tview) : bool := match tcls t, tid t with SNTarget.TIdent, Some _ => true | _, _ => false end.
Definition fullb1 (a : view1) : bool :=
  is_some (vm a) && match vrole a with QReq => match vt a with Some t => tident t | None => false end | _ => true end &&
  is_some (vf a) && is_some (vc a) && is_some (vtr a).

Lemma fullb1_ok a : fullb1 a = true -> vfull1 a.
Proof.
  unfold fullb1, vfull1. intros H. rewrite !andb_true_iff in H. destruct H as ((((M & T) & F) & C) & R).
  split; [destruct (vm a); [discriminate|discriminate M]|split; [|split; [destruct (vf a); [discriminate|discriminate F]|split; [destruct (vc a); [discriminate|discriminate C]|destruct (vtr a); [discriminate|discriminate R]]]]].
  intros E. rewrite E in T. destruct (vt a) as [t|]; [|discriminate T]. unfold tident in T.
  destruct (tcls t) eqn:K; try discriminate T. destruct (tid t) as [x|] eqn:I; [|discriminate T]. exists t, x. auto.
Qed.
