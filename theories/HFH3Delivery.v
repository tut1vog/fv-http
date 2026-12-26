(** RFC 9114 §§4.1, 4.6, 7.2.2, 7.2.5. Store a parsed QPACK section,
    not the compressed bytes alone. Delivery is ordered per stream. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFQpackTable HFQpackSection HFQpackState
  HFQpackWire HFQpackDecode HFQpackBridge HFH3ControlWire.
From FvHttp Require HFH3Frames HFH3Lifecycle.
Import ListNotations.

Inductive source := HeaderBlock | PromisedBlock (push_id : nat).
Definition wire src x := match src with
  | HeaderBlock => FHeaders x | PromisedBlock id => FPromise id x end.
Definition message_event src fs := match src with
  | HeaderBlock => HFH3Frames.Headers fs
  | PromisedBlock _ => HFH3Frames.Promise end.

(** Count occurrences ahead of this block on the same stream.
    Identical sections are distinct queue entries. Intervening
    cancellations of this stream invalidate the delivery witness. *)
Definition earlier d id :=
  length (filter (fun s => stream s =? id) (pending d)).
Definition remaining id n op :=
  match op with
  | Deliver s _ _ =>
      if stream s =? id then match n with 0 => None | S k => Some k end else Some n
  | Abandon i _ => if i =? id then None else Some n
  | _ => Some n end.
Inductive between id : decoder -> nat -> decoder -> Prop :=
| same d : between id d 0 d
| step d t u op n k : remaining id n op = Some k -> decoder_step d op t ->
    between id t k u -> between id d n u.

Theorem cancelled id n f : remaining id n (Abandon id f) = None.
Proof. cbn [remaining]. now rewrite Nat.eqb_refl. Qed.
Theorem prior s n fs f :
  remaining (stream s) (S n) (Deliver s fs f) = Some n /\
  remaining (stream s) 0 (Deliver s fs f) = None.
Proof. cbn [remaining]. now rewrite Nat.eqb_refl. Qed.

Definition consume p d id raw_frame src s ready fs feedback final event :=
  exists bytes_ queued,
    decode raw_frame = Some (wire src bytes_) /\
    receive_block p d id bytes_ s queued /\ between id queued (earlier d id) ready /\
    decoder_step ready (Deliver s fs feedback) final /\ event = message_event src fs.
Theorem processed p d id r src s u fs f t e :
  consume p d id r src s u fs f t e ->
  stream s = id /\ ric s <= actual u /\
  HFH3Lifecycle.ready (fun i => i < actual u) (refs s) /\
  e = message_event src fs.
Proof.
  intros (x & q & _ & R & _ & S & E).
  split; [eapply receipt_stream; exact R|].
  split; [eapply not_early; exact S|]. split; [|exact E].
  exact (references_processed _ _ _ _ _ _ (conj S eq_refl)).
Qed.
Theorem blocked p d id r src s u fs f t e i :
  In i (refs s) -> actual u <= i -> ~consume p d id r src s u fs f t e.
Proof.
  intros I L C. destruct (processed _ _ _ _ _ _ _ _ _ _ _ C) as [_ [_ [R _]]].
  unfold HFH3Lifecycle.ready in R. rewrite Forall_forall in R. specialize (R i I). lia.
Qed.
Theorem headers p d id block s u fs f t e :
  consume p d id (Raw 1 block) HeaderBlock s u fs f t e ->
  parse_section p (resident_table d) id block = Some s /\
  deliver_fields u s fs f t e.
Proof.
  intros (x & q & E & [P _] & _ & S & A). injection E as <-.
  split; [exact P|]. split; assumption.
Qed.
Theorem promise p d id pl push block s u fs f t e :
  take_integer pl = Some (push,block) ->
  consume p d id (Raw 5 pl) (PromisedBlock push) s u fs f t e ->
  parse_section p (resident_table d) id block = Some s /\
  e = HFH3Frames.Promise /\ ric s <= actual u.
Proof.
  intros L (x & q & E & [P _] & _ & S & A).
  cbn [decode tag payload wire] in E. rewrite L in E. injection E as <-.
  split; [exact P|]. split; [exact A|]. eapply not_early; exact S.
Qed.
