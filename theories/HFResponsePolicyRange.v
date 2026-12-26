(** RFC 9110 §§14.1-14.6. Unit extensions, field syntax, client advice
    and safe integer conversion. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Origin
  HFContext HFVia HFSyntax HFMultipart HFProcessing HFPartial HFCacheAge.
Import ListNotations.

(** [binary_decimal] accumulates in unbounded binary integers. *)
Lemma binary_fold ds n :
  fold_left accumulate ds (N.of_nat n) =
  N.of_nat (fold_left (fun acc b => acc * 10 + (bnat b - 48)) ds n).
Proof.
  revert n. induction ds as [|b ds IH]; intros n; [reflexivity|].
  cbn [fold_left]. rewrite <- IH. unfold accumulate at 1.
  rewrite Nat2N.inj_add, Nat2N.inj_mul. reflexivity.
Qed.
Theorem exact_position n ds :
  Digits n ds -> binary_decimal ds = N.of_nat n.
Proof. intros [_ [_ <-]]. exact (binary_fold ds 0). Qed.
Inductive conversion := Position (n : N) | NeedsWider (n : N).
Definition convert limit ds :=
  let n := binary_decimal ds in
  if N.leb n limit then Position n else NeedsWider n.
Theorem no_wrap n ds limit :
  Digits n ds ->
  ((N.of_nat n <= limit)%N /\ convert limit ds = Position (N.of_nat n)) \/
  ((limit < N.of_nat n)%N /\ convert limit ds = NeedsWider (N.of_nat n)).
Proof.
  intros D. unfold convert. rewrite (exact_position _ _ D).
  destruct (N.leb_spec (N.of_nat n) limit); auto.
Qed.

Definition range_unit name := matches token name /\ lower name <> s_none.
Definition custom w := w <> [] /\
  Forall (fun c => 33 <= bnat c <= 126 /\ c <> COMMA) w.
Inductive shape := Numeric (s : rspec) | Other (w : bytes).
Inductive syntax : shape -> bytes -> Prop :=
| ToEnd a x : Digits a x -> syntax (Numeric (SInt a None)) (x ++ [x2d])
| Interval a z x y : Digits a x -> Digits z y -> a <= z ->
    syntax (Numeric (SInt a (Some z))) (x ++ x2d :: y)
| Suffix n x : Digits n x -> syntax (Numeric (SSuffix n)) (x2d :: x)
| Extension w : custom w -> syntax (Other w) w.
Definition member (supports : bytes -> shape -> Prop) unit w :=
  exists s, syntax s w /\
    (if bytes_eqb unit s_bytes
     then match s with Numeric _ => True | Other _ => False end
     else supports unit s).
Definition specifier sending supports unit specs w :=
  exists name padding tail,
    range_unit name /\ lower name = unit /\ specs <> [] /\ Blank padding /\
    w = name ++ EQ :: padding ++ tail /\
    (if sending : bool then Send COMMA (member supports unit) specs tail
     else Recv COMMA (member supports unit) specs tail).
Definition satisfiable_by (satisfies : bytes -> bytes -> Prop) unit specs :=
  exists w, In w specs /\ satisfies unit w.
Theorem byte_syntax supports w :
  member supports s_bytes w -> exists s, syntax (Numeric s) w.
Proof.
  intros [[s|v] [S H]]; [eauto|]. discriminate || contradiction.
Qed.
Theorem all_defined sending supports unit specs w v :
  specifier sending supports unit specs w -> In v specs -> member supports unit v.
Proof.
  intros (name & pad & tail & N & E & L & B & W & G) I.
  assert (R : Recv COMMA (member supports unit) specs tail).
  { destruct sending; [apply send_recv|]; exact G. }
  clear G W. inversion R; subst.
  all: match goal with H : Tail _ _ _ _ |- _ =>
    try (destruct I as [<-|I]; [assumption|]);
    clear - H I; induction H; cbn in I; intuition congruence end.
Qed.

Inductive where_sent := Header | Trailer.
Definition unit_advertisement (supported : bytes -> Prop) names w :=
  names <> [] /\ Send COMMA Token names w /\
  ((map lower names = [s_none] /\ forall u, ~ supported u) \/
    Forall (fun n => lower n <> s_none /\ supported (lower n)) names).
Definition advertise supported (where_ : where_sent) names w :=
  unit_advertisement supported names w.
Theorem trailer_allowed supported names w :
  advertise supported Header names w <-> advertise supported Trailer names w.
Proof. reflexivity. Qed.
Theorem none_allowed :
  advertise (fun _ => False) Header [s_none] s_none.
Proof.
  split; [discriminate|]. split.
  - change (Send COMMA Token [s_none] (s_none ++ [])).
    apply S_some; [apply matchb_spec; reflexivity|constructor].
  - left. split; [reflexivity|auto].
Qed.

(** The advertised names influence optional client policy only. The
    actual reply is read even if support was advertised earlier. *)
Definition ask (_ : list bytes) lv multi first overhead held specs q :=
  RangeAsk lv multi first overhead held specs q.
Definition read_reply (_ : list bytes) r learned := Learns r learned.
Theorem optional_advice old new lv multi first gap held specs q :
  ask old lv multi first gap held specs q <-> ask new lv multi first gap held specs q.
Proof. reflexivity. Qed.
Theorem no_promise old r :
  status r = 200 -> read_reply old r [(0,rbody r)].
Proof. intros E. constructor. exact E. Qed.

(** A field in one part of a multipart response is checked in the same
    way as a field of a single part. [defined] applies to the actual
    status, and extension decoders must reject invalid content ranges. *)
Record receiver := Receiver {
  knows : bytes -> Prop;
  extension_value : bytes -> bytes -> Prop;
  extension_status : nat -> Prop
}.
Definition understood r u := u = s_bytes \/ knows r u.
Definition valid_content r u w :=
  if bytes_eqb u s_bytes
  then exists c, parse_content_range w = Some c /\ crange_valid c /\
    match c with CRUnsat _ => False | _ => True end
  else extension_value r u w.
Definition field_unit w u := exists raw rest,
  split_first SP w = Some (raw,rest) /\ lower raw = u.
Definition on_content r code u w (proxy joins forwarded : bool) (why : Prop) :=
  field_unit w u /\
  (joins = true ->
    (code = 206 \/ extension_status r code) /\ understood r u /\ valid_content r u w) /\
  (code = 206 -> ~ understood r u -> proxy = true -> forwarded = true \/ why).
Theorem unknown_unit r u w joins fw :
  ~ understood r u -> on_content r 206 u w true joins fw False ->
  joins = false /\ fw = true.
Proof.
  intros U [_ [J F]]. destruct joins; [destruct (J eq_refl) as [_ [K _]]; contradiction|].
  destruct (F eq_refl U eq_refl); intuition.
Qed.
Theorem invalid_range r code u w proxy joins forwarded why :
  ~ valid_content r u w -> on_content r code u w proxy joins forwarded why -> joins = false.
Proof. intros V [_ [J _]]. destruct joins; [destruct (J eq_refl) as [_ [_ H]]; contradiction|auto]. Qed.

Definition complete_size (known difficult : bool) len a z v (why : Prop) :=
  (RangeText (CRSat a z len) v /\ known = true) \/
  (RangeText (CRSatU a z) v /\ (known = false \/ difficult = true \/ why)).
Definition put_policy q (supported : bool) (why : Prop) reply :=
  req_method q = s_PUT -> present s_content_range q ->
  supported = false -> status reply = 400 \/ why.
Theorem partial_unsupported q reply :
  req_method q = s_PUT -> present s_content_range q ->
  put_policy q false False reply -> status reply = 400.
Proof. intros M P H. destruct (H M P eq_refl); tauto. Qed.

(** Use on methods with no extension-defined Content-Range semantics. *)
Theorem non_put_ignored supported q :
  req_method q <> s_PUT ->
  request_content_range supported (req_method q) (req_fields q) = CRIgnore.
Proof.
  intros N. apply content_range_ignored_unless_put.
  destruct (bytes_eqb (req_method q) s_PUT) eqn:E; auto.
  apply bytes_eqb_eq in E. contradiction.
Qed.

(** multipart/byteranges is independent of the range unit. The registered
    transfer encoding constraint is distinct from HTTP transfer codings. *)
Inductive mime_encoding := SevenBit | EightBit | Binary.
Definition multipart_ranges (part : bytes -> Prop) media boundary body :=
  ByteRanges media boundary /\
  exists ps, ps <> [] /\ MultiBody true boundary ps body /\
    Apart boundary ps /\ Forall part ps.
Theorem inspect_all part media boundary body :
  multipart_ranges part media boundary body ->
  exists ps, ps <> [] /\ MultiBody true boundary ps body /\
    forall p, In p ps -> part p.
Proof.
  intros [_ (ps & N & M & _ & F)]. exists ps. split; [assumption|].
  split; [assumption|]. now apply Forall_forall.
Qed.
