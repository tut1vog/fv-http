(** RFC 9114 Appendix A.2. Payload projections for porting frame
    definitions. Stream scheduling and application rewrites are separate.
    Stream numbers, GOAWAY cuts and push IDs belong to different spaces. *)
From Stdlib Require Import List ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3FrameUse
  HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFQpackTransit.
From FvHttp Require HFGoaway HFH2Envelope HFH2Frames HFH2EnvelopeSignals
  HFHpack HFHpackTable HFH3Delivery HFH3Lifecycle.
Import ListNotations.

Definition data limit verify input rest out sender kind :=
  exists h pl i fin pad body,
    HFH2Envelope.extract limit input = HFH2Envelope.Packet h pl rest /\
    HFH2Envelope.to_block verify h pl = inr (HFH2Frames.Data i fin pad pl) /\
    HFH2Frames.unpad verify pad pl = Some body /\ encoded sender kind (FData body) out.
Theorem stripped limit verify input rest out sender kind :
  data limit verify input rest out sender kind ->
  exists pl pad body, HFH2Frames.unpad verify pad pl = Some body /\
    read_one Open out = Next (FData body) [].
Proof. intros (h & pl & i & fin & pad & body & _ & _ & U & E).
  exists pl,pad,body. split; auto. now apply one_image in E.
Qed.

Definition protected_marks result s :=
  Forall2 (fun f l => snd f = HFHpack.Never -> never_index l = true)
    (HFHpack.fields result) (HFQpackSection.lines s).
Definition recompress c changes block result p cap bound e pending d id y s next :=
  HFHpack.encode c changes (HFHpack.plain result) block result /\
  history p cap bound e pending d /\
  parse_section p (dynamic e) id y = Some s /\
  emit e s (HFHpack.plain result) next /\ protected_marks result s.
Theorem table_order c changes block result p cap bound e pending d id y s next :
  recompress c changes block result p cap bound e pending d id y s next ->
  HFHpack.decode HFHpack.arbitrary c block =
    Some (HFHpack.next c result,HFHpack.plain result) /\
  replay p (resident_table d) pending (dynamic e) /\
  (pending = [] -> resident_table d = dynamic e).
Proof.
  intros [H [Q _]]. split; [exact (HFHpack.in_order _ _ _ _ _ H)|].
  split; [exact (in_transit _ _ _ _ _ _ Q)|]. intros ->. exact (synchronized _ _ _ _ _ Q).
Qed.

Definition fields_image (bind : nat -> nat -> Prop) op compressed f :=
  match op with
  | HFH2Frames.Headers _ => f = FHeaders compressed
  | HFH2Frames.Promise old => exists pid, bind old pid /\ f = FPromise pid compressed
  end.
Definition headers verify h pl i op last first rest c changes result p cap bound e pending d
    id y s next bind sender kind f out :=
  HFH2Envelope.to_block verify h pl = inr (HFH2Frames.First i op last first) /\
  (last = true -> rest = []) /\
  recompress c changes (first ++ rest) result p cap bound e pending d id y s next /\
  fields_image bind op y f /\ encoded sender kind f out.
Theorem push_mapping v h pl i old last first rest c changes result p cap bound e pending d
    id y s next bind sender kind f out :
  headers v h pl i (HFH2Frames.Promise old) last first rest c changes result p cap
    bound e pending d id y s next bind sender kind f out ->
  exists pid, bind old pid /\ read_one Open out = Next (FPromise pid y) [].
Proof.
  intros [_ [_ [_ [[pid [B ->]] W]]]]. exists pid. split; auto. now apply one_image in W.
Qed.
Definition goaway pl g peer prev cut processed sender out :=
  HFH2EnvelopeSignals.parse_notice pl = Some g /\
  peer = goaway_side (HFH3Transport.opposite sender) /\
  HFGoaway.send peer prev cut processed /\ encoded sender Control (FGoaway cut) out.
Theorem no_diagnostics pl g peer prev cut processed sender out :
  goaway pl g peer prev cut processed sender out ->
  read_one Open out = Next (FGoaway cut) [].
Proof. intros [_ [_ [_ W]]]. now apply one_image in W. Qed.
