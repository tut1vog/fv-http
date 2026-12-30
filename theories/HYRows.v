(** Recover both QPACK journals and both audit rows on the SD example. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackTable HFQpackSection
 HFQpackState HFQpackDecode HFQpackBridge HFH3ControlWire HFH3Control HFH3ControlSettings
 HFH3Session HFH3Fields HFH3Frames HFH3Lifecycle HFH3Transport HFH3Audit HFH3Examples
 HFXH3Free HYDirect3 HYStream3 HYJoint.
Import ListNotations.
Definition zero := init_decoder 0 0.
Definition entered i b :=
  match section_of i b with Some s => [(Block i None b,Begin s)] | _ => [] end.
Definition extract w t := flat_map (fun e => match e with
  | XRead r i _ (UFrame (FHeaders b)) =>
      match w,r with AtServer,AtServer | AtClient,AtClient => entered i b | _,_ => [] end
  | XDec r op _ => match w,r with AtServer,AtServer | AtClient,AtClient => [(Local,op)] | _,_ => [] end
  | _ => [] end) (events t).
Definition round i b fs :=
  match section_of i b with Some s => [(Block i None b,Begin s);(Local,Deliver s fs None)] | _ => [] end.
Lemma two_steps w i b fs s tail :
  identifiers AtClient Bidi i -> section_of i b = Some s ->
  ric s = 0 -> stream s = i -> decode_section (start 0) false s = Decoded fs ->
  HFH3Audit.trace unlimited w [] zero tail zero ->
  HFH3Audit.trace unlimited w [] zero (round i b fs ++ tail) zero.
Proof.
  intros I P R S D T. unfold round. rewrite P.
  pose (d := HFQpackDecode.Decoder (start 0) 0 [s] 0).
  assert (A : decoder_step zero (Begin s) d).
  { apply begin_section. unfold enqueue,zero,init_decoder. cbn. rewrite R. reflexivity. }
  eapply more with (next:=d); [|intros id f F;discriminate|].
  - split; [exact A|]. split;[now left|]. split;[intros pid E;discriminate|exact (conj P A)].
  - eapply more with (next:=zero);[|intros id f F;discriminate|exact T].
    split; [|constructor].
    pose proof (deliver d s [] fs false ltac:(cbn;now rewrite Nat.eqb_refl) D) as H.
    unfold acknowledge in H. cbn in H. rewrite R in H. exact H.
Qed.
Ltac parse_round :=
  eapply two_steps; [split;vm_compute;reflexivity|vm_compute;reflexivity|reflexivity|reflexivity|reflexivity|].
Lemma server_ok j :
  receiver_log unlimited AtServer [] default_value (extract AtServer (pair j)) zero.
Proof.
  split; [constructor|].
  change (HFH3Audit.trace unlimited AtServer [] zero
    (round 0 getblock query ++ round 4 getblock query ++ []) zero).
  parse_round. parse_round. constructor.
Qed.
Lemma client_ok j :
  receiver_log unlimited AtClient [] default_value (extract AtClient (pair j)) zero.
Proof.
  split; [constructor|].
  change (HFH3Audit.trace unlimited AtClient [] zero
    (round 4 ansblock answer ++ round 0 ansblock answer ++ []) zero).
  parse_round. parse_round. constructor.
Qed.
Definition server j := Endpoint AtServer unlimited [] default_value _ zero (server_ok j).
Definition client j := Endpoint AtClient unlimited [] default_value _ zero (client_ok j).
Definition row t i := Transaction i i (snd (lane heard AtServer t i))
  (snd (lane heard AtClient t i)) get.
Definition rows t := map (row t) [0;4].
Definition none (_ : nat) (_ : list field) := False.
Definition item_for i b fs :=
  match section_of i b with Some s => [Item None s fs None] | None => [] end.
Lemma row_ok j i : j = 0 \/ j = 4 -> i = 0 \/ i = 4 ->
  HFH3Audit.paired (server j) (client j) unextended no_hop no_extra none i i
    (snd (lane heard AtServer (pair j) i)) (snd (lane heard AtClient (pair j) i)) get.
Proof.
  intros J I. destruct (normal_three _ J) as (_ & _ & M).
  destruct (M i I) as (C & O). split; [destruct I as [->| ->];vm_compute;reflexivity|].
  split.
  - split; [exact (proj1 O)|]. split; [reflexivity|].
    exact (conj (proj1 (proj2 (proj2 O))) (proj2 (proj2 (proj2 C)))).
  - split; split; [intros s H;contradiction| |intros s H;contradiction|].
    + split; [intros f;vm_compute;intuition discriminate|].
      exists (item_for i getblock query). destruct I as [->| ->];split;
        [split;reflexivity|constructor;[reflexivity|constructor]|split;reflexivity|constructor;[reflexivity|constructor]].
    + split; [intros f;vm_compute;intuition discriminate|].
      exists (item_for i ansblock answer). destruct I as [->| ->];split;
        [split;reflexivity|constructor;[reflexivity|repeat constructor]|split;reflexivity|constructor;[reflexivity|repeat constructor]].
Qed.
Theorem audit j : j = 0 \/ j = 4 ->
  completed_set (server j) (client j) unextended no_hop no_extra none (rows (pair j)).
Proof.
  intros J. split; [repeat constructor;cbn;intuition discriminate|].
  constructor; [apply row_ok;auto|constructor;[apply row_ok;auto|constructor]].
Qed.
