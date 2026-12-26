(** RFC 9114 §§6-7. Sender and recipient view of the same frames.
    Frame layout and QPACK validity are distinct checks. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3ControlSettings
  HFH3Control HFH3Transport HFH3SessionPolicy HFH3Session.
From FvHttp Require HFH3Frames HFH3Lifecycle HFH3Delivery HFH3PushOrder.
Import ListNotations.

Definition emits sender kind f :=
  placement (opposite sender) kind f = true.
Theorem promise_side sender kind id block :
  emits sender kind (FPromise id block) -> sender = AtServer /\ kind = Requested.
Proof. destruct sender,kind; discriminate || auto. Qed.
Theorem maximum_side sender kind id :
  emits sender kind (FMaxPush id) -> sender = AtClient /\ kind = Control.
Proof. destruct sender,kind; discriminate || auto. Qed.
Definition starts_push limit previous id header rest :=
  within limit id /\ ~In id previous /\
  exists y, take_integer header = Some (1,y) /\ take_integer y = Some (id,rest).
Theorem no_limit previous id input rest : ~ starts_push None previous id input rest.
Proof. intros [H _]. exact H. Qed.
Theorem once limit previous id input rest :
  starts_push limit previous id input rest ->
  forall l x y, ~ starts_push l (id::previous) id x y.
Proof. intros _ l x y [_ [N _]]. apply N. now left. Qed.
Definition push_stream limit previous id input rest sid ext hop other m events :=
  starts_push limit previous id input rest /\ identifiers AtServer Uni sid /\
  HFH3Lifecycle.pushed ext hop other sid m events.

Definition push_frame p d stream pl id block s ready fs feedback final :=
  identifiers AtClient Bidi stream /\ take_integer pl = Some (id,block) /\
  HFH3Delivery.consume p d stream (Raw 5 pl) (HFH3Delivery.PromisedBlock id) s
    ready fs feedback final HFH3Frames.Promise.
Theorem promise_ready p d stream pl id block s ready fs feedback final :
  push_frame p d stream pl id block s ready fs feedback final ->
  identifiers AtClient Bidi stream /\
  HFH3Lifecycle.ready (fun i => i < HFQpackDecode.actual ready) (HFQpackSection.refs s).
Proof.
  intros [I [_ C]]. split; [exact I|].
  exact (proj1 (proj2 (proj2 (HFH3Delivery.processed _ _ _ _ _ _ _ _ _ _ _ C)))).
Qed.

(** A complete frame image must consume exactly the fields specified by
    its type. Nonminimal QUIC variable-length integers are retained. *)
Definition encoded sender kind f bytes :=
  emits sender kind f /\ exists r, envelope bytes = Some (r,[]) /\ decode r = Some f.
Theorem one_image sender kind f bytes :
  encoded sender kind f bytes -> read_one Open bytes = Next f [].
Proof. intros [_ [r [E D]]]. unfold read_one. now rewrite E,D. Qed.
Theorem exact_size sender kind f bytes :
  encoded sender kind f bytes ->
  exists r mid, take_integer bytes = Some (tag r,mid) /\
    take_integer mid = Some (length (payload r),payload r) /\ decode r = Some f.
Proof.
  intros [_ [r [E D]]]. destruct (envelope_exact _ _ _ E) as (mid & body & T & S & B & _).
  rewrite app_nil_r in B. subst body. eauto.
Qed.
Definition append_read e pending next := read_one e (pending ++ next).
Theorem resume e x saved y :
  read_one Open x = More saved -> append_read e saved y = read_one e (x ++ y).
Proof.
  unfold read_one at 1. destruct (envelope x) as [[r z]|];
    [destruct (decode r); discriminate|]. intros E. injection E as <-. reflexivity.
Qed.
Definition malformed_payload r := decode r = None.
Theorem frame_error e x r rest :
  envelope x = Some (r,rest) -> malformed_payload r ->
  read_one e x = FrameError /\ wire_code (control_reason BadFrame) = 262.
Proof. unfold malformed_payload,read_one. intros E D. rewrite E,D. auto. Qed.
Definition consistent_lengths (measured : list (nat * bytes)) :=
  Forall (fun pair => fst pair = length (snd pair)) measured.
Theorem each_length measured n block :
  consistent_lengths measured -> In (n,block) measured -> n = length block.
Proof. unfold consistent_lengths. rewrite Forall_forall. intros F I. exact (F _ I). Qed.

Theorem data_destination who k b :
  emits who k (FData b) -> k = Requested \/ k = Pushed.
Proof. destruct k; discriminate || auto. Qed.
Theorem reserved_allowed who n pl :
  emits who Requested (FUnknown (reserved_type n) pl) /\
  emits who Pushed (FUnknown (reserved_type n) pl) /\
  emits who Control (FUnknown (reserved_type n) pl).
Proof. repeat split. Qed.
Theorem reserved_neutral n pl d a b :
  decode (Raw (reserved_type n) pl) = Some (FUnknown (reserved_type n) pl) /\
  HFH3Frames.scan d (a ++ HFH3Frames.Unknown :: b) = HFH3Frames.scan d (a ++ b).
Proof. split; [apply reserved_frame|apply HFH3Frames.unknown_anywhere]. Qed.
Theorem prohibited who k ty pl :
  In ty [2;6;8;9] ->
  decode (Raw ty pl) = Some (FProhibited ty) /\
  placement_error who k (FProhibited ty) = Some Unexpected /\
  wire_code (control_reason Unexpected) = 261.
Proof. intros [<-|[<-|[<-|[<-|F]]]]; try contradiction; repeat split. Qed.

Definition first_values who mode default :=
  match who with AtServer => default | AtClient => initial mode default end.
Theorem default_server mode base : first_values AtServer mode base = base.
Proof. reflexivity. Qed.
Theorem default_client base old :
  first_values AtClient OneRTT base = base /\
  first_values AtClient (ZeroRTT (Some old)) base = old /\
  first_values AtClient (ZeroRTT None) base = base.
Proof. auto. Qed.

Definition resumed {A : Type} (valid : parameters -> A -> Prop) ext base old fresh pairs f :=
  f = FSettings pairs /\ process_settings ext base pairs (Applied fresh) /\
  resumption_check valid ext base old fresh pairs.
Theorem announced {A : Type} (valid : parameters -> A -> Prop) ext base old fresh pairs f i :
  resumed valid ext base old fresh pairs f ->
  implemented ext i -> old i <> base i ->
  f = FSettings pairs /\ values pairs i <> [].
Proof. intros [E [_ [_ P]]] K D. auto. Qed.
Definition resume_close {A : Type} (valid : parameters -> A -> Prop) ext base old fresh pairs code :=
  resumption_error valid ext base old fresh pairs True -> code = wire_code Settings.
Theorem incompatible {A : Type} (valid : parameters -> A -> Prop) ext base old fresh pairs code item :
  valid old item -> ~valid fresh item ->
  resume_close valid ext base old fresh pairs code -> code = 265.
Proof. intros O N R. apply R. now apply reduced_limit with (item:=item). Qed.
Theorem omitted {A : Type} (valid : parameters -> A -> Prop) ext base old fresh pairs code i :
  implemented ext i -> old i <> base i -> values pairs i = [] ->
  resume_close valid ext base old fresh pairs code -> code = 265.
Proof. intros K D E R. apply R. now apply missing_nondefault with (i:=i). Qed.

Theorem never_again limit older later id input rest :
  starts_push limit older id input rest ->
  forall l x y, ~ starts_push l (later ++ id::older) id x y.
Proof. intros _ l x y [_ [N _]]. apply N. apply in_or_app. right. now left. Qed.

Theorem data_in_message d prefix body suffix state :
  HFH3Frames.scan d (prefix ++ HFH3Frames.Data body :: suffix) = Some state ->
  exists i h bs, HFH3Frames.scan d prefix = Some (HFH3Frames.Content i h bs) /\
  HFH3Frames.consume d (HFH3Frames.Content i h (bs ++ [body])) suffix = Some state.
Proof.
  unfold HFH3Frames.scan. rewrite HFH3Frames.resume.
  destruct (HFH3Frames.consume d _ prefix) as [[i|i h bs|i h bs tr]|];
    try discriminate. intros H. exists i,h,bs. auto.
Qed.

(** An extension supplies its layout relation, giving a full partition
    of the payload. A sized substructure includes the encoding of its
    length. Each such encoding is parsed at its actual byte width. *)
Inductive layout_tree := Leaf (b : bytes)
  | Pair (a b : layout_tree) | Sized (prefix : bytes) (child : layout_tree).
Fixpoint image tree :=
  match tree with
  | Leaf b => b | Pair a b => image a ++ image b
  | Sized p c => p ++ image c end.
Fixpoint verified tree : Prop :=
  match tree with
  | Leaf _ => True | Pair a b => verified a /\ verified b
  | Sized p c => take_integer p = Some (length (image c),[]) /\ verified c end.
Inductive subtree (item : layout_tree) : layout_tree -> Prop :=
| here : subtree item item
| lhs a b : subtree item a -> subtree item (Pair a b)
| rhs a b : subtree item b -> subtree item (Pair a b)
| inside p c : subtree item c -> subtree item (Sized p c).
Definition checked_image (description : nat -> layout_tree -> Prop) x r tree :=
  envelope x = Some (r,[]) /\ description (tag r) tree /\
  payload r = image tree /\ verified tree.
Theorem nested description x r tree p c :
  checked_image description x r tree -> subtree (Sized p c) tree ->
  take_integer p = Some (length (image c),[]).
Proof.
  intros [_ [_ [_ V]]] S. induction S; cbn in V; intuition.
Qed.
Theorem outer_size description x r tree :
  checked_image description x r tree ->
  exists mid, take_integer x = Some (tag r,mid) /\
    take_integer mid = Some (length (image tree),image tree).
Proof.
  intros [E [_ [P _]]]. destruct (envelope_exact _ _ _ E) as (mid & body & T & S & B & _).
  rewrite app_nil_r in B. subst body. rewrite <- P. eauto.
Qed.
