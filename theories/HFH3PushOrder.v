(** RFC 9114 §§3.1 and 4.6. Origin checks use the origin of the
    request even if the alternative destination has another name. *)
From Stdlib Require Import List Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFResource HFOrigin HFAuthority
  HFH3ControlWire HFH3Control HFH3Session HFH3Transport HFH3AuditControl.
Import ListNotations.

Definition selection (alternative : Prop) offers selected :=
  alternative \/ negotiated offers selected.
Theorem ordinary_alpn offers selected :
  selection False offers selected -> In alpn_h3 offers /\ selected = alpn_h3.
Proof. intros [H|[I ->]]; [contradiction|auto]. Qed.

Inductive medium := AltSvcField | H2AltSvcFrame.
Record announcement := Announce {
  carried : medium; token : bytes; host : bytes; port : nat
}.
Definition h3_record a := token a = alpn_h3 /\ (1 <= Z.of_nat (port a) <= 65535)%Z.
Section Check.
Context {Addr Cert : Type} (W : world Addr Cert).
Definition route (c : channel Addr Cert) o a :=
  h3_record a /\ ch_host c = host a /\ ch_port c = port a /\ alternate W c o.
Inductive attempt (c : channel Addr Cert) o a :
    bool -> bool -> Prop :=
| declined : attempt c o a false false
| tried : route c o a -> attempt c o a true false
| sent accepted :
    route c o a -> request_on W c o accepted -> attempt c o a true true.
Theorem original c o a opened :
  o_scheme o = Https -> attempt c o a opened true ->
  opened = true /\ ch_host c = host a /\ ch_port c = port a /\
  exists k, ch_cert c = Some k /\
    ((exists i, identity o = Some i /\ w_valid W k i) \/ w_pinned W k o).
Proof.
  intros H A. inversion A as [| |accepted [_ [B [P _]]] [_ [_ V]]]; subst.
  split; [reflexivity|]. split; [exact B|]. split; [exact P|exact (V H)].
Qed.
(** An attempt can fail. Record execution of the check separately from
    its result, including a negative decision. *)
Definition verification c o accepted (ran passed : Prop) :=
  ran /\ (passed <-> request_on W c o accepted).
Definition consider c o accepted already ran passed authority :=
  (~already -> verification c o accepted ran passed) /\
  verify_origin already ran (~passed) authority.
Theorem same_check c o accepted ran passed authority :
  consider c o accepted False ran passed authority ->
  ran /\ (passed <-> request_on W c o accepted) /\
  (~passed -> ~authority).
Proof.
  intros [H [_ A]]. destruct (H (fun p => p)) as [R V].
  exact (conj R (conj V A)).
Qed.
End Check.

(** Allocation history records first uses, not repetitions. *)
Inductive allocations : list nat -> Prop :=
| initial : allocations []
| allocate prior id : allocations prior -> sequential (length prior) id False ->
    allocations (prior ++ [id]).
Theorem from_zero ids : allocations ids -> ids = seq 0 (length ids).
Proof.
  induction 1 as [|xs i H IH [E|F]]; [reflexivity| |contradiction].
  subst i. rewrite length_app. cbn [length]. rewrite seq_app. cbn. now rewrite <- IH.
Qed.
Theorem same_pairs limit past id fs old long_gap why :
  promise_sent limit past id fs long_gap why -> In (id,old) past ->
  forall i, nth_error fs i = nth_error old i.
Proof. intros [_ [C _]] I i. now rewrite (C _ I). Qed.

Record association := Associate { carrier : nat; pid : nat; request : list field }.
Definition related id xs :=
  map carrier (filter (fun a => pid a =? id) xs).
Theorem related_exact id xs stream :
  In stream (related id xs) <-> exists fs, In (Associate stream id fs) xs.
Proof.
  unfold related. rewrite in_map_iff. split.
  - intros [[s p fs] [E I]]. apply filter_In in I as [I N]. apply Nat.eqb_eq in N.
    cbn in E,N. subst. eauto.
  - intros [fs I]. exists (Associate stream id fs). split; [reflexivity|].
    apply filter_In. split; [exact I|now apply Nat.eqb_eq].
Qed.
Definition associations considered id xs := associated_use considered (related id xs).
Definition ordered id (earlier : list (nat * frame)) (why : Prop) :=
  prefer_initial (exists stream block, In (stream,FPromise id block) earlier) why.
Theorem reference_after id earlier :
  ordered id earlier False -> exists stream block, In (stream,FPromise id block) earlier.
Proof. intros [H|H]; [exact H|contradiction]. Qed.

Definition refusal id cacheable safe content authority (writes : list frame) why used stored :=
  reject_promise cacheable safe content authority (In (FCancel id) writes) why used stored.
Theorem invalid id cacheable safe content authority writes used stored :
  (~cacheable \/ ~safe \/ content \/ ~authority) ->
  refusal id cacheable safe content authority writes False used stored ->
  In (FCancel id) writes /\ ~used /\ ~stored.
Proof. intros H R. specialize (R H). tauto. Qed.
Definition awaiting (t : transport) stream old more saved :=
  waiting (allowance t stream) old more saved /\ length more <= connection t.
Theorem bounded t stream old more saved :
  awaiting t stream old more saved ->
  length more <= Nat.min (allowance t stream - length old) (connection t).
Proof. intros [B L]. apply Nat.min_glb; [eapply waiting_bound; exact B|exact L]. Qed.
Definition expiry elapsed patience (aborted : bool) (saved : bytes) why :=
  wait_for_promise (patience <= elapsed) (aborted = true) (saved = []) why.
Theorem expired_buffer elapsed patience aborted saved :
  patience <= elapsed -> expiry elapsed patience aborted saved False ->
  aborted = true /\ saved = [].
Proof. intros T H. destruct (H T); tauto. Qed.
