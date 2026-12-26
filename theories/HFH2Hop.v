(** RFC 9113 §§4, 6, 8, 10, 11. Compose the control, compression
    and stream layers on a single hop. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes HFH2Frames HFH2Message HFH2Control
  HFH2ControlSettings HFH2StateErrors HFH2Envelope.
From FvHttp Require HFHpack HFHpackTable HFHpackAudit HFH2Tunnel.
Import ListNotations.

Theorem start_capacity dir :
  HFHpackTable.capacity (HFHpack.current (HFHpackAudit.start dir)) = 4096%N /\
  capacity defaults = 4096%Z.
Proof. split; reflexivity. Qed.

Theorem priority_interruption p verify ctx q flags id pl :
  to_block verify (Header 5 2 flags id) pl = inr (Other (Z.to_nat id)) /\
  step (HFHpack.decode p) verify ctx (Some q) (Other (Z.to_nat id)) =
    ConnectionError HFH2Frames.ProtocolError.
Proof. split; [reflexivity|apply interleaving; discriminate]. Qed.

Theorem compressed p verify ctx n op a b u fs :
  HFHpack.decode p ctx (a ++ b) = Some (u,fs) ->
  run (HFHpack.decode p) verify ctx None [First (S n) op false a; More (S n) true b]
    [(S n,Fields op fs)] u None.
Proof. apply fragmented. Qed.
Theorem no_client_push v : ~push_allowed Client v.
Proof. intros [H _]. discriminate. Qed.

(** Passing a received advisory value on is optional. Even an exact
    copy becomes a setting on a new hop. *)
Definition advertisement v (out : option Z) :=
  out = None \/ out = max_fields v.
Theorem forwarding_optional v :
  advertisement v None /\ advertisement v (max_fields v).
Proof. unfold advertisement. auto. Qed.
Theorem incoming_limit who s n t :
  set_one who s (6%Z,n) = Applied t -> max_fields (peer t) = Some n.
Proof. destruct s as [[a b c d e f] ws]. cbn [set_one peer]. intros H. injection H as <-. reflexivity. Qed.

(** A completed, non-aborted tunnel trace. If the client already
    closed its sending direction, no duplicate final frame is due. *)
Definition answer_fin (already : bool) input output :=
  HFH2Tunnel.closed input ->
  match already with true => output = [] | false => HFH2Tunnel.closed output end.
Theorem empty_answer input : answer_fin false input [(true,[])].
Proof. intros _. exists [],[]. split; constructor. Qed.
Theorem one_end input output pre data post :
  HFH2Tunnel.closed input -> answer_fin false input output ->
  output = pre ++ (true,data)::post -> post = [].
Proof. intros C F E. exact (HFH2Tunnel.fin_only_last _ _ _ _ (F C) E). Qed.

Inductive registry := Frames | Settings.
Inductive region := FormerExperimental | Ordinary.
Definition uniform {A : Type} (policy : registry -> region -> A) :=
  forall r, policy r FormerExperimental = policy r Ordinary.
Theorem same_policy {A : Type} (normal : registry -> A) :
  uniform (fun r _ => normal r).
Proof. intro r; reflexivity. Qed.
