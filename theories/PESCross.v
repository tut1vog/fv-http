(** * PES-III-C1 (PES65, PES67): the classifier, context and method
    fields of [E2EContracts], by owner.

    The three fields are not codec synchronisation; each says that two
    descriptions agree.  This file states, for each, which descriptions
    and which components, and what a component-local contract can and
    cannot give.

    - PES65, [c_info : forall fs, info fs = info_st fs].  [info] is the
      client's classifier of interim responses (a parameter of the
      execution); [info_st] is the shared reference classifier
      ([ESMsgFrame.info_st], from [H2Resp.informational]).  The field is
      a component-correctness condition of the client against a common
      specification, not a cross-component condition.
      [pes65_info]: a client Profile that is projected onto [info]
      (every step outputs [info fs]), that is correct against [info_st]
      (every step outputs [info_st fs]) and that is total at one state
      gives [c_info].  [pes65_info_total]: totality cannot be dropped.
    - PES67, [c_ctx : forall q l, Rv q (view (fwd l)) -> qctx q = lctx l].
      [qctx] belongs to the reader (back end), [lctx] to the dispatcher
      (proxy).  [pes67_ctx]: two component-local interpretation
      contracts (each context is the context of the intent its own
      message carries) and IP's intent equivalence along [Rv] give the
      field ([ESTermRFC.hcx_of_ieq]).  [pes67_ctx_cross]: the two local
      contracts alone do not: the intent equivalence is a separate
      cross-component contract.
    - PES67, [c_hv : forall fs h, hv fs = Some h -> hmeth p fs = Some (hm h)].
      Both sides belong to the proxy's HTTP/2 front end: the streaming
      header validator [hv] and ES240's head parser [req_head].
      [pes67_hv]: the field is equivalent to: every validated head
      parses under [req_head] to a request whose method is [hm h] (a
      refinement of the parser by the validator on the method observer).
      [pes67_hv_not_local]: a validator that is total and deterministic
      on its own can still break it.

    Nothing here changes a frozen definition.  No axiom. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import INVCore P3Core IPIntent ESTermRFC.
From FvHttp Require Spec ESMsgFrame ESReq H2Msg.
Import ListNotations.

Local Abbreviation field := Spec.field.

(** ** PES65: [c_info] *)
Section Info.
  Variable info : list field -> bool.

  (** A client classifier Profile is projected onto [info] when every
      step outputs [info fs]; it is correct against the shared
      specification when every step outputs [info_st fs]. *)
  Definition ProjInfo (P : @SP (list field) bool) : Prop :=
    forall s fs b s', sp_step P s fs b s' -> b = info fs.
  Definition InfoCorrect (P : @SP (list field) bool) : Prop :=
    forall s fs b s', sp_step P s fs b s' -> b = ESMsgFrame.info_st fs.
  Definition TotalAt (P : @SP (list field) bool) (s : sp_st P) : Prop :=
    forall fs, exists b s', sp_step P s fs b s'.

  Theorem pes65_info P s :
    ProjInfo P -> InfoCorrect P -> TotalAt P s -> forall fs, info fs = ESMsgFrame.info_st fs.
  Proof.
    intros Hp Hc Ht fs. destruct (Ht fs) as [b [s' H]].
    rewrite <- (Hp _ _ _ _ H). exact (Hc _ _ _ _ H).
  Qed.
End Info.

(** Without totality the field does not follow: a client Profile with
    no step is projected onto every classifier and is correct. *)
Definition NoCls : @SP (list field) bool := mkSP unit (fun _ => True) (fun _ _ _ _ => False).

Theorem pes65_info_total :
  ProjInfo (fun _ => true) NoCls /\ InfoCorrect NoCls /\
  ~ (forall fs, (fun _ : list field => true) fs = ESMsgFrame.info_st fs).
Proof.
  split; [intros s fs b s' H; destruct H |]. split; [intros s fs b s' H; destruct H |].
  intros H. specialize (H []). discriminate H.
Qed.

(** ** PES67: [c_ctx] *)
Section Ctx.
  Variables (A Wr Qv Q' L I Ctx : Type).
  Variables (view : Wr -> Qv) (Rv : Q' -> Qv -> Prop) (fwd : L -> Wr).
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).
  Variables (S1 : Sem L I) (S2 : Sem Q' I) (ictx : I -> Ctx).

  (** The dispatcher's local contract and the reader's local contract:
      each context is the context of the intent its own message
      carries.  Neither mentions the other component. *)
  Definition LCtxD : Prop := forall l i, S1 l i -> lctx l = ictx i.
  Definition LCtxR : Prop := forall q i, S2 q i -> qctx q = ictx i.
  (** The cross-component contract: along [Rv], what the reader read
      is interpretable and carries the dispatched intent, up to the
      context. *)
  Definition XIntent : Prop :=
    forall q l, Rv q (view (fwd l)) -> Interpretable S2 q /\ IEq S2 S1 (obs_ker ictx) q l.

  Theorem pes67_ctx : LCtxD -> LCtxR -> XIntent ->
    forall q l, Rv q (view (fwd l)) -> qctx q = lctx l.
  Proof.
    intros Hl Hq Hx q l H.
    exact (hcx_of_ieq Q' L I Ctx S1 S2 ictx qctx lctx (fun q l => Rv q (view (fwd l))) Hl Hq
             (fun q l H => proj1 (Hx q l H)) (fun q l H => proj2 (Hx q l H)) q l H).
  Qed.
End Ctx.

(** The two local contracts without the cross-component one: the
    dispatcher and the reader each interpret their own message
    faithfully, the reader reads what was dispatched ([Rv] holds), and
    the contexts still differ. *)
Theorem pes67_ctx_cross :
  let S : Sem bool bool := fun x i => i = x in
  LCtxD bool bool bool (fun l => l) S (fun i => i) /\ LCtxR bool bool bool (fun q => q) S (fun i => i) /\
  ~ (forall q l : bool, (fun _ _ : bool => True) q l -> (fun q : bool => q) q = (fun l : bool => l) l).
Proof.
  intros S. split; [intros l i H; exact (eq_sym H) |]. split; [intros q i H; exact (eq_sym H) |].
  intros H. specialize (H true false I). discriminate H.
Qed.

(** ** PES67: [c_hv] *)
Section Hv.
  Variables (H : Type) (p : H2Msg.mprofile) (hv : list field -> option H) (hm : H -> list Init.Byte.byte).

  Definition HvRefines : Prop :=
    forall fs h, hv fs = Some h -> exists q, ESReq.req_head p fs = Some q /\ H2Msg.q_method q = hm h.

  Theorem pes67_hv : HvRefines <-> forall fs h, hv fs = Some h -> ESReq.hmeth p fs = Some (hm h).
  Proof.
    split.
    - intros Hr fs h E. destruct (Hr fs h E) as [q [Q M]]. unfold ESReq.hmeth. rewrite Q. simpl. rewrite M. reflexivity.
    - intros Hc fs h E. specialize (Hc fs h E). unfold ESReq.hmeth in Hc.
      destruct (ESReq.req_head p fs) as [q|] eqn:Q; [| discriminate Hc].
      exists q. split; [reflexivity |]. simpl in Hc. injection Hc as Hc. exact Hc.
  Qed.
End Hv.

(** A validator that accepts every head (total, deterministic, no
    state) breaks [c_hv] on the empty field list, which [req_head]
    rejects: the agreement is not a property of the validator alone. *)
Theorem pes67_hv_not_local p :
  ~ (forall fs (h : unit), (fun _ : list field => Some tt) fs = Some h -> ESReq.hmeth p fs = Some ((fun _ : unit => @nil Init.Byte.byte) h)).
Proof.
  intros Hc. specialize (Hc [] tt eq_refl). unfold ESReq.hmeth, ESReq.req_head in Hc. vm_compute in Hc. discriminate Hc.
Qed.
