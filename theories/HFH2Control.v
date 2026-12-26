(** RFC 9113 §§3, 4.1-4.2, 6.5-6.5.1. Unsigned wire integers are
    represented in Z to avoid unary representations of 32-bit values.
    The reserved stream bit is ignored by receivers. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes HFUri.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope Z_scope.

Inductive endpoint := Client | Server.
Definition other e := match e with Client => Server | Server => Client end.

Inductive transport :=
| Clear (known : Prop)
| TLS (offered : list bytes) (selected : bytes).

Definition negotiated t :=
  match t with
  | Clear known => known
  | TLS offers result =>
      In [x68;x32] offers /\ ~ In (B "h2c") offers /\ result = [x68;x32]
  end.

Theorem tls_h2_only offers result :
  negotiated (TLS offers result) -> result <> B "h2c" /\ ~ In (B "h2c") offers.
Proof. intros [_ [N ->]]. split; [discriminate|exact N]. Qed.

Definition magic := B "PRI * HTTP/2.0" ++ [CR;LF;CR;LF] ++ B "SM" ++ [CR;LF;CR;LF].
Definition prefix who := match who with Client => magic | Server => [] end.

Example magic_len : length magic = 24%nat.
Proof. reflexivity. Qed.

Inductive error := Protocol | FrameSize | FlowControl | SettingsTimeout | Compression.
Inductive result (A : Type) :=
| Wait | Failed (reason : error) | Read (data : A) (rest : bytes).
Arguments Wait {A}.
Arguments Failed {A} _.
Arguments Read {A} _ _.

Definition need {A} (eof : bool) : result A :=
  if eof then Failed Protocol else Wait.

Fixpoint expect (eof : bool) (pattern input : bytes) : result unit :=
  match pattern,input with
  | [],_ => Read tt input
  | _,[] => need eof
  | x::p,y::r => if byte_eqb x y then expect eof p r else Failed Protocol
  end.

Theorem expect_exact eof p w r : expect eof p w = Read tt r <-> w = p ++ r.
Proof.
  revert w. induction p as [|x p IH]; intros w; [cbn; split; congruence|].
  destruct w as [|y w].
  - destruct eof; cbn; split; discriminate.
  - cbn [expect app]. destruct (byte_eqb x y) eqn:E.
    + apply byte_eqb_eq in E. subst. rewrite IH. split; congruence.
    + split; [discriminate|]. intros H. injection H as <- _.
      rewrite (proj2 (byte_eqb_eq y y) eq_refl) in E. discriminate.
Qed.

Definition u8 (a : byte) := Z.of_nat (bnat a).
Definition u16 a b := 256 * u8 a + u8 b.
Definition u24 a b c := 256 * u16 a b + u8 c.
Definition u32 a b c d := 256 * u24 a b c + u8 d.
Definition stream_id a b c d := u32 a b c d mod 2147483648.

Definition parameter := (Z * Z)%type.
Fixpoint parameters (w : bytes) : option (list parameter) :=
  match w with
  | [] => Some []
  | a::b::c::d::e::f::xs =>
      match parameters xs with
      | Some ps => Some ((u16 a b,u32 c d e f)::ps)
      | None => None end
  | _ => None
  end.

Theorem six_bytes w ps :
  parameters w = Some ps -> length w = (6 * length ps)%nat.
Proof.
  revert w. induction ps as [|x ps IH]; intros w;
    destruct w as [|a [|b [|c [|d [|e [|f xs]]]]]]; try discriminate; try reflexivity;
    cbn [parameters]; destruct (parameters xs) eqn:E; try discriminate.
  intros H. injection H as _ ->. specialize (IH _ E). cbn [length]. lia.
Qed.

Inductive packet := Settings (ps : list parameter) | Ack.

Definition payload (ack : bool) (pl : bytes) (rest : bytes) :=
  if ack then match pl with [] => Read Ack rest | _ => Failed FrameSize end
  else match parameters pl with
       | None => Failed FrameSize | Some ps => Read (Settings ps) rest end.

(** Called for a first frame or for a known SETTINGS type. A type
    mismatch on the first frame is a preface error. *)
Definition read_settings (eof : bool) (limit : Z) (w : bytes) : result packet :=
  match w with
  | a::b::c::ty::flags::d::e::f::g::xs =>
    let len := u24 a b c in
    let n := Z.to_nat len in
    let ack := Z.odd (u8 flags) in
    if negb (byte_eqb ty x04) || negb (stream_id d e f g =? 0) then Failed Protocol
    else if (limit <? len) || negb (len mod 6 =? 0) || (ack && negb (len =? 0))
         then Failed FrameSize
    else if Nat.ltb (length xs) n then need eof
    else payload ack (firstn n xs) (skipn n xs)
  | _ => need eof
  end.

Definition read_preface_at (limit : Z) (sender : endpoint) eof w : result (list parameter) :=
  match expect eof (prefix sender) w with
  | Failed e => Failed e
  | Wait => Wait
  | Read _ rest =>
    match read_settings eof limit rest with
    | Failed e => Failed e
    | Wait => Wait
    | Read Ack _ => Failed Protocol
    | Read (Settings ps) tail => Read ps tail
    end
  end.

Definition read_preface := read_preface_at 16384.

Definition invalid_preface (why : error) (goaway_sent : bool) :=
  why = Protocol /\ (goaway_sent = true \/ goaway_sent = false).

Theorem goaway_optional :
  invalid_preface Protocol true /\ invalid_preface Protocol false.
Proof. unfold invalid_preface. auto. Qed.

Theorem preface_exact sender eof w ps rest :
  read_preface sender eof w = Read ps rest ->
  exists x, w = prefix sender ++ x /\
    read_settings eof 16384 x = Read (Settings ps) rest.
Proof.
  unfold read_preface, read_preface_at.
  destruct (expect eof (prefix sender) w) as [|e|[] x] eqn:E; try discriminate.
  destruct (read_settings eof 16384 x) as [|e|[v|] r] eqn:R; try discriminate.
  intros H. injection H as -> ->. exists x. split; [apply expect_exact in E; exact E|exact R].
Qed.

Theorem ack_empty pl rest suffix : payload true pl rest = Read Ack suffix ->
  pl = [] /\ rest = suffix.
Proof. destruct pl; cbn; [intros E; injection E; auto|discriminate]. Qed.

Theorem settings_width pl rest ps suffix :
  payload false pl rest = Read (Settings ps) suffix ->
  length pl = (6 * length ps)%nat /\ rest = suffix.
Proof.
  cbn [payload]. destruct (parameters pl) eqn:E; [|discriminate].
  intros H. injection H as -> ->. split; [apply six_bytes; exact E|reflexivity].
Qed.

Definition empty_settings : bytes := [x00;x00;x00;x04;x00;x00;x00;x00;x00].
Definition ack_frame : bytes := [x00;x00;x00;x04;x01;x00;x00;x00;x00].

Theorem empty_allowed who eof rest :
  read_preface who eof (prefix who ++ empty_settings ++ rest) = Read [] rest.
Proof. destruct who; reflexivity. Qed.

Example invalid_first : read_preface Server false ack_frame = Failed Protocol.
Proof. reflexivity. Qed.
Example short_open : read_preface Client false magic = Wait.
Proof. reflexivity. Qed.
Example short_eof : read_preface Client true magic = Failed Protocol.
Proof. reflexivity. Qed.
Example wrong_type :
  read_preface Server false [x00;x00;x00;x06;x00;x00;x00;x00;x00] = Failed Protocol.
Proof. reflexivity. Qed.
Example wrong_stream :
  read_settings false 16384 [x00;x00;x00;x04;x00;x00;x00;x00;x01] = Failed Protocol.
Proof. reflexivity. Qed.
Example reserved_and_unused :
  read_settings false 16384 [x00;x00;x00;x04;xff;x80;x00;x00;x00] = Read Ack [].
Proof. reflexivity. Qed.
Example ack_nonempty :
  read_settings false 16384 [x00;x00;x06;x04;x01;x00;x00;x00;x00] = Failed FrameSize.
Proof. reflexivity. Qed.
Example bad_length :
  read_settings false 16384 [x00;x00;x05;x04;x00;x00;x00;x00;x00] = Failed FrameSize.
Proof. reflexivity. Qed.
Example decode_one :
  read_settings false 16384
    [x00;x00;x06;x04;x00;x00;x00;x00;x00;x00;x04;x00;x01;x00;x00;x61] =
  Read (Settings [(4,65536)]) [x61].
Proof. reflexivity. Qed.
