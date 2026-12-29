(** * SD-2.0-VI: a refusal framed blindly (SD2-F21, HS291)

    [HSIdle.head_desync_run] as events, up to the first response read.  The
    client sends a HEAD; the server has two octets of it, refuses with a
    414 and, not knowing the method, gives it content.  The client takes
    the header section for all of it.

    [blind_ends]: every "should" of the reading rules is kept, the
    requests are read as they were written, each octet rests on the
    request it is filed under, and the client threw nothing away.  Only
    the end is another: [TRHop.Ends_] fails, and with it the common core.
    This is in the model; it says nothing of any software. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber TRStandard.
Import ListNotations. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition gb := mkRinst 0 0 r414body t414body 0.
Definition zb : nat := len t414body - len smug_t.
Definition blind : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XcStart 1 gq gu (len head_u); XsArrive pre2; XsTake 0 (Refused 414 as_get) 0 0 Passing false; XsAnswer 0 [gb] false; XsWrite t414body; XcArrive t414body;
  XcRead 0 r414head 0 zb true MSend].
Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Lemma blind_run : exists b, XRun cl_should srv_lim blind b.
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (R : XRun cl_should srv_lim [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 head_q head_u 0). { plain; [|repeat split; exists false; exact head_u_octets]. repeat split; [eexists; exact head_u_octets|discriminate]. }
  step (XcWrite head_u). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XcStart 1 gq gu (len head_u)). { plain; [|repeat split; eexists; exact V]. repeat split; [eexists; exact V|discriminate]. }
  step (XsArrive pre2). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XsTake 0 (Refused 414 as_get) 0 0 Passing false).
  { plain; [|repeat split; vm_compute; lia]. split; [reflexivity|]. split; [|exact ends_pre2].
    apply (R1_refuse false lim_pre2 Should 414 as_get Passing pre2 pre2); [|left; split; [reflexivity|left; reflexivity]].
    exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|]. split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|]. apply SS_refuse. exact refusal_pre2. }
  step (XsAnswer 0 [gb] false).
  { pose proof r414body_wrote as W. plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 414 as_get), CKeep. split; [reflexivity|]. split; [exists r414body, false; split; [reflexivity|]; split; [reflexivity|exact W]|]. repeat split; try discriminate; intros; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 414 as_get). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E). inversion C as [|r0 u0 B|r0 u0 k0 ws0 us0 U0 C0]; subst; [cbn in E; rewrite app_nil_r in E; subst u0; exact (Cut_close _ _ _ B)|]. inversion C0; subst. cbn in E. rewrite app_nil_r in E. subst u0. exact C. }
  step (XsWrite t414body). { plain; [split; [|now left]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive t414body). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 r414head 0 zb true MSend).
  { plain.
    - split; [now left|]. exists head_q, [gq], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma gb_framed : Framed gb.
Proof. pose proof r414body_wrote as W. inversion W; subst; [exists as_get, CKeep; assumption|]. match goal with X : Wrote _ _ [] _ _ _ |- _ => inversion X end. Qed.
Theorem blind_ends : exists b, XRun cl_should srv_lim blind b /\ obeys (c_lv cl_should) Should /\ obeys (k_lv srv_lim) Should /\ BoundaryB blind /\ HopB blind /\ Out_ blind /\ Straight_ blind /\
  ~ Framings (fst b) (snd b) /\ ~ Ends_ blind /\ ~ Core (Wire blind).
Proof.
  destruct blind_run as (b & R). exists b. assert (E : ~ Ends_ blind).
  { intros E. destruct (E gb true false 0 0 zb true false) as (_ & _ & X & _); [now left|now left|apply Nat.ltb_lt; vm_compute; reflexivity|]. specialize (X gb_framed). vm_compute in X. discriminate X. }
  assert (S : Straight_ blind) by (vm_compute; reflexivity).
  split; [exact R|]. split; [exact I|]. split; [exact I|]. split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|].
  split; [intros g s i z s' Ig If _; unfold gives_ in Ig; unfold files_ in If; cbn in Ig, If; destruct Ig as [Ig|[]]; destruct If as [If|[]]; congruence|]. split; [exact S|]. split; [intros F; exact (E (ends_standard _ _ _ _ R F S))|]. split; [exact E|].
  intros C. apply (hop_is _ _ _ (solid_std _) _ _ (run_embeds _ _ _ _ R)) in C. exact (E (proj1 (proj2 (proj2 C)))).
Qed.
