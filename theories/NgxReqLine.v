(** * nginx 1.31.10 request line: a byte-level model and its refinement.

    [rstep]/[rrun] transcribe [ngx_http_parse_request_line] from
    src/http/ngx_http_parse.c (release-1.31.10, not Win32), state by
    state, including the fall-through chains between the host and port
    states.  The pointers ([request_start], [schema_start], [uri_start],
    ...) are replaced by the bytes they delimit: the method and the
    request-target are accumulated in reverse.  The flags [complex_uri],
    [quoted_uri], [plus_in_uri], [args_start] and [uri_ext] only guide the
    later URI processing and are left out; they never decide acceptance.
    The check for HTTP/0.9 with a method other than GET, done after the
    loop, is in [ngx_reqline].

    Results:
    - [ngx_reqline_refines]: the model accepts exactly the lines of the
      deviation grammar [NgxRL] (leading CR/LF bytes, [NgxLine], CRLF or
      LF), with the same method, target and version.
    - [ngx_*_needed]: four ways the grammar leaves RFC 9112 §3, each with a
      witness that nginx accepts and no profile does: target bytes outside
      request-target ('#', obs-text), a minor version of several digits,
      HTTP/0.9 for GET, and leading CR bytes that are not empty lines. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation NgxChunked Exec Mono Complete.
Import ListNotations.

(** ** Byte classes, as the C code tests them *)

Definition in_rng (lo hi : nat) (b : byte) : bool := (lo <=? bnat b) && (bnat b <=? hi).
Definition is_digit (b : byte) : bool := in_rng 48 57 b.
(** [c = ch | 0x20; c >= 'a' && c <= 'z'] *)
Definition is_alpha (b : byte) : bool := in_rng 97 122 (match Byte.of_nat (Nat.lor (bnat b) 32) with Some c => c | None => b end).
Definition method_char (b : byte) : bool := in_rng 65 90 b || byte_eqb b x5f || byte_eqb b x2d.
Definition is_ctl (b : byte) : bool := (bnat b <? 32) || (bnat b =? 127).

(** The [usual] bitmap (non-Win32). *)
Definition usual_words : list N :=
  [0; 2147432406; 4294967295; 2147483647; 4294967295; 4294967295; 4294967295; 4294967295]%N.
Definition usual (b : byte) : bool := N.testbit (nth (bnat b / 32) usual_words 0%N) (N.of_nat (bnat b mod 32)).

Definition b_is (c : byte) (b : byte) : bool := byte_eqb b c.

(** ** The model *)

Inductive rst :=
| RStart
| RMethod (m : bytes)
| RSpBeforeUri (m : bytes)
| RSchema (m t : bytes)
| RSchemaSlash (m t : bytes)
| RSchemaSlash2 (m t : bytes)
| RSpBeforeHost (m : bytes)
| RHostStart (m t : bytes)
| RHost (m t : bytes)
| RHostEnd (m t : bytes)
| RHostIp (m t : bytes)
| RPortStart (m t : bytes)
| RPort (m t : bytes)
| RAfterSlash (m t : bytes)
| RCheckUri (m t : bytes)
| RUri (m t : bytes)
| RHttp09 (m t : bytes)
| RH (m t : bytes) | RHT (m t : bytes) | RHTT (m t : bytes) | RHTTP (m t : bytes)
| RFirstMajor (m t : bytes)
| RMajor (m t : bytes) (maj : nat)
| RFirstMinor (m t : bytes) (maj : nat)
| RMinor (m t : bytes) (maj mi : nat)
| RSpAfterDigit (m t : bytes) (maj mi : nat)
| RAlmost (m t : bytes) (maj mi : nat).

Inductive rstep_res := RNext (st : rst) | RDone (m t : bytes) (maj mi : nat) | RInvalid.

(** "CONNECT" and "GET", reversed like the accumulated method. *)
Definition connect_rev : bytes := rev [x43; x4f; x4e; x4e; x45; x43; x54].
Definition get_bytes : bytes := [x47; x45; x54].
Definition is_connect (m : bytes) : bool := bytes_eqb m connect_rev.

Definition digit_val (b : byte) : nat := bnat b - 48.

(** sw_host_end, and the chains that fall into it. *)
Definition host_end_step (m t : bytes) (ch : byte) : rstep_res :=
  if b_is x3a ch then RNext (RPortStart m (ch :: t))
  else if is_connect m then RInvalid
  else if b_is x2f ch then RNext (RAfterSlash m (ch :: t))
  else if b_is x3f ch then RNext (RUri m (ch :: t))
  else if b_is SP ch then RNext (RHttp09 m t)
  else RInvalid.

Definition host_step (m t : bytes) (ch : byte) : rstep_res :=
  if is_alpha ch || is_digit ch || b_is x2e ch || b_is x2d ch then RNext (RHost m (ch :: t))
  else host_end_step m t ch.

Definition host_start_step (m t : bytes) (ch : byte) : rstep_res :=
  if b_is x5b ch then RNext (RHostIp m (ch :: t)) else host_step m t ch.

Definition ip_char (b : byte) : bool :=
  is_digit b || is_alpha b || b_is x3a b
  || b_is x2d b || b_is x2e b || b_is x5f b || b_is x7e b
  || b_is x21 b || b_is x24 b || b_is x26 b || b_is x27 b || b_is x28 b || b_is x29 b
  || b_is x2a b || b_is x2b b || b_is x2c b || b_is x3b b || b_is x3d b.

Definition port_rest (m t : bytes) (ch : byte) : rstep_res :=
  if is_connect m then (if b_is SP ch then RNext (RHttp09 m t) else RInvalid)
  else if b_is x2f ch then RNext (RAfterSlash m (ch :: t))
  else if b_is x3f ch then RNext (RUri m (ch :: t))
  else if b_is SP ch then RNext (RHttp09 m t)
  else RInvalid.

Definition port_step (m t : bytes) (ch : byte) : rstep_res :=
  if is_digit ch then RNext (RPort m (ch :: t)) else port_rest m t ch.

Definition rstep (st : rst) (ch : byte) : rstep_res :=
  match st with
  | RStart =>
      if b_is CR ch || b_is LF ch then RNext RStart
      else if method_char ch then RNext (RMethod [ch]) else RInvalid
  | RMethod m =>
      if b_is SP ch then RNext (if is_connect m then RSpBeforeHost m else RSpBeforeUri m)
      else if method_char ch then RNext (RMethod (ch :: m)) else RInvalid
  | RSpBeforeUri m =>
      if b_is x2f ch then RNext (RAfterSlash m [ch])
      else if is_alpha ch then RNext (RSchema m [ch])
      else if b_is SP ch then RNext (RSpBeforeUri m) else RInvalid
  | RSchema m t =>
      if is_alpha ch then RNext (RSchema m (ch :: t))
      else if is_digit ch || b_is x2b ch || b_is x2d ch || b_is x2e ch then RNext (RSchema m (ch :: t))
      else if b_is x3a ch then RNext (RSchemaSlash m (ch :: t)) else RInvalid
  | RSchemaSlash m t => if b_is x2f ch then RNext (RSchemaSlash2 m (ch :: t)) else RInvalid
  | RSchemaSlash2 m t => if b_is x2f ch then RNext (RHostStart m (ch :: t)) else RInvalid
  | RSpBeforeHost m => if b_is SP ch then RNext (RSpBeforeHost m) else host_start_step m [] ch
  | RHostStart m t => host_start_step m t ch
  | RHost m t => host_step m t ch
  | RHostEnd m t => host_end_step m t ch
  | RHostIp m t =>
      if b_is x5d ch then RNext (RHostEnd m (ch :: t))
      else if ip_char ch then RNext (RHostIp m (ch :: t)) else RInvalid
  | RPortStart m t =>
      if is_digit ch then RNext (RPort m (ch :: t))
      else if is_connect m then RInvalid else port_step m t ch
  | RPort m t => port_step m t ch
  | RAfterSlash m t =>
      if usual ch then RNext (RCheckUri m (ch :: t))
      else if b_is SP ch then RNext (RHttp09 m t)
      else if b_is CR ch then RNext (RAlmost m t 0 9)
      else if b_is LF ch then RDone m t 0 9
      else if b_is x2e ch || b_is x25 ch || b_is x2f ch || b_is x3f ch || b_is x23 ch then RNext (RUri m (ch :: t))
      else if b_is x2b ch then RNext (RAfterSlash m (ch :: t))
      else if is_ctl ch then RInvalid
      else RNext (RCheckUri m (ch :: t))
  | RCheckUri m t =>
      if usual ch then RNext (RCheckUri m (ch :: t))
      else if b_is x2f ch then RNext (RAfterSlash m (ch :: t))
      else if b_is x2e ch then RNext (RCheckUri m (ch :: t))
      else if b_is SP ch then RNext (RHttp09 m t)
      else if b_is CR ch then RNext (RAlmost m t 0 9)
      else if b_is LF ch then RDone m t 0 9
      else if b_is x25 ch || b_is x3f ch || b_is x23 ch then RNext (RUri m (ch :: t))
      else if b_is x2b ch then RNext (RCheckUri m (ch :: t))
      else if is_ctl ch then RInvalid
      else RNext (RCheckUri m (ch :: t))
  | RUri m t =>
      if usual ch then RNext (RUri m (ch :: t))
      else if b_is SP ch then RNext (RHttp09 m t)
      else if b_is CR ch then RNext (RAlmost m t 0 9)
      else if b_is LF ch then RDone m t 0 9
      else if b_is x23 ch then RNext (RUri m (ch :: t))
      else if is_ctl ch then RInvalid
      else RNext (RUri m (ch :: t))
  | RHttp09 m t =>
      if b_is SP ch then RNext (RHttp09 m t)
      else if b_is CR ch then RNext (RAlmost m t 0 9)
      else if b_is LF ch then RDone m t 0 9
      else if b_is x48 ch then RNext (RH m t) else RInvalid
  | RH m t => if b_is x54 ch then RNext (RHT m t) else RInvalid
  | RHT m t => if b_is x54 ch then RNext (RHTT m t) else RInvalid
  | RHTT m t => if b_is x50 ch then RNext (RHTTP m t) else RInvalid
  | RHTTP m t => if b_is x2f ch then RNext (RFirstMajor m t) else RInvalid
  | RFirstMajor m t =>
      if in_rng 49 57 ch then (if 1 <? digit_val ch then RInvalid else RNext (RMajor m t (digit_val ch)))
      else RInvalid
  | RMajor m t maj =>
      if b_is x2e ch then RNext (RFirstMinor m t maj)
      else if is_digit ch then
        (if 1 <? maj * 10 + digit_val ch then RInvalid else RNext (RMajor m t (maj * 10 + digit_val ch)))
      else RInvalid
  | RFirstMinor m t maj => if is_digit ch then RNext (RMinor m t maj (digit_val ch)) else RInvalid
  | RMinor m t maj mi =>
      if b_is CR ch then RNext (RAlmost m t maj mi)
      else if b_is LF ch then RDone m t maj mi
      else if b_is SP ch then RNext (RSpAfterDigit m t maj mi)
      else if negb (is_digit ch) then RInvalid
      else if 99 <? mi then RInvalid
      else RNext (RMinor m t maj (mi * 10 + digit_val ch))
  | RSpAfterDigit m t maj mi =>
      if b_is SP ch then RNext (RSpAfterDigit m t maj mi)
      else if b_is CR ch then RNext (RAlmost m t maj mi)
      else if b_is LF ch then RDone m t maj mi else RInvalid
  | RAlmost m t maj mi => if b_is LF ch then RDone m t maj mi else RInvalid
  end.

Inductive lres := LDone (rl : reqline) (rest : bytes) | LErr | LMore.

(** After the loop: [r->http_version == 9 && r->method != NGX_HTTP_GET]. *)
Definition rfin (m t : bytes) (maj mi : nat) (x : bytes) : lres :=
  if (maj * 1000 + mi =? 9) && negb (bytes_eqb (rev m) get_bytes) then LErr
  else LDone (rev m, rev t, (maj, mi)) x.

Fixpoint rrun (fuel : nat) (st : rst) (x : bytes) : lres :=
  match fuel with
  | 0 => LMore
  | S f =>
      match x with
      | [] => LMore
      | ch :: x' =>
          match rstep st ch with
          | RNext st' => rrun f st' x'
          | RDone m t maj mi => rfin m t maj mi x'
          | RInvalid => LErr
          end
      end
  end.

Definition ngx_reqline (x : bytes) : lres := rrun (S (length x)) RStart x.

(** ** Running the model *)

Definition cont (f : nat) (res : rstep_res) (y : bytes) (rl : reqline) (r : bytes) : Prop :=
  match res with
  | RNext st' => rrun f st' y = LDone rl r
  | RDone m t maj mi => rfin m t maj mi y = LDone rl r
  | RInvalid => False
  end.

Lemma rrun_cons f st c x :
  rrun (S f) st (c :: x) =
  match rstep st c with
  | RNext st' => rrun f st' x
  | RDone m t maj mi => rfin m t maj mi x
  | RInvalid => LErr
  end.
Proof. reflexivity. Qed.

Lemma rrun_next f st c x st' : rstep st c = RNext st' -> rrun (S f) st (c :: x) = rrun f st' x.
Proof. intros E. rewrite rrun_cons, E. reflexivity. Qed.

Lemma rrun_inv f st x rl r : rrun f st x = LDone rl r ->
  exists f0 c x', f = S f0 /\ x = c :: x' /\ cont f0 (rstep st c) x' rl r.
Proof.
  intros H. destruct f as [|f0]; [discriminate|]. destruct x as [|c x']; [discriminate|].
  exists f0, c, x'. split; [reflexivity|split; [reflexivity|]].
  rewrite rrun_cons in H. unfold cont. destruct (rstep st c); auto. discriminate.
Qed.

Lemma cont_next f st' y rl r : cont f (RNext st') y rl r = (rrun f st' y = LDone rl r).
Proof. reflexivity. Qed.

(** A loop: a state family [S] that stays in the family on bytes in [P]. *)
Section Loop.
  Variables (A : Type) (S : A -> rst) (P : byte -> bool) (nx : A -> byte -> A) (E : A -> byte -> rstep_res).
  Hypothesis HS : forall a b, rstep (S a) b = if P b then RNext (S (nx a b)) else E a b.

  Lemma loop_fwd u : forall a y f, Forall (fun b => P b = true) u -> length (u ++ y) < f ->
    exists f', length y < f' /\ rrun f (S a) (u ++ y) = rrun f' (S (fold_left nx u a)) y.
  Proof.
    induction u as [|b u IH]; intros a y f Hu Hl.
    - exists f. split; [exact Hl|reflexivity].
    - inversion Hu as [|? ? Hb Hu']; subst. destruct f as [|f]; [simpl in Hl; lia|].
      rewrite <- app_comm_cons, (rrun_next f (S a) b (u ++ y) (S (nx a b))) by (rewrite HS, Hb; reflexivity).
      exact (IH (nx a b) y f Hu' ltac:(simpl in Hl; lia)).
  Qed.

  Lemma loop_back x : forall a f rl r, rrun f (S a) x = LDone rl r ->
    exists u b y f', f' < f /\ x = u ++ b :: y /\ Forall (fun b => P b = true) u /\ P b = false /\
      cont f' (E (fold_left nx u a) b) y rl r.
  Proof.
    induction x as [|c x IH]; intros a f rl r H.
    - apply rrun_inv in H as (f0 & c & x' & _ & Ex & _). discriminate.
    - apply rrun_inv in H as (f0 & c' & x' & -> & Ex & H). injection Ex as <- <-.
      rewrite HS in H. destruct (P c) eqn:Ep.
      + destruct (IH _ _ _ _ H) as (u & b & y & f' & Hf & -> & Hu & Hb & H').
        exists (c :: u), b, y, f'. split; [lia|split; [reflexivity|split; [constructor; assumption|split; assumption]]].
      + exists [], c, x, f0. split; [lia|split; [reflexivity|split; [constructor|split; assumption]]].
  Qed.
End Loop.

(** ** The nginx request-line grammar

    This is the deviation at the request-line decision point: nginx reads
    the request line with its own grammar instead of RFC 9112 §3.  It is
    written with byte classes, one per C state family. *)

Definition is_crlf (b : byte) : bool := b_is CR b || b_is LF b.
Definition uri_byte (b : byte) : bool := negb (is_ctl b) && negb (b_is SP b).
Definition scheme_char (b : byte) : bool := is_alpha b || is_digit b || b_is x2b b || b_is x2d b || b_is x2e b.
Definition reg_char (b : byte) : bool := is_alpha b || is_digit b || b_is x2e b || b_is x2d b.
Definition all (P : byte -> bool) (u : bytes) : Prop := Forall (fun b => P b = true) u.
Definition sp_star (w : bytes) : Prop := all (b_is SP) w.

Inductive NHost : bytes -> Prop :=
| NH_reg h : all reg_char h -> NHost h
| NH_ip ipc : all ip_char ipc -> NHost (x5b :: ipc ++ [x5d]).

Definition port_opt (po : bytes) : Prop := po = [] \/ exists ds, po = x3a :: ds /\ all is_digit ds.
Definition tail_opt (r : bytes) : Prop :=
  r = [] \/ exists b u, r = b :: u /\ (b = x2f \/ b = x3f) /\ all uri_byte u.

(** A request-target for any method but CONNECT; the flag says whether it
    ends in one of the URI states (so CR or LF may follow directly). *)
Inductive NTarget : bytes -> bool -> Prop :=
| NT_path u : all uri_byte u -> NTarget (x2f :: u) true
| NT_abs a s h po r : is_alpha a = true -> all scheme_char s -> NHost h -> port_opt po -> tail_opt r ->
    NTarget (a :: s ++ [x3a; x2f; x2f] ++ h ++ po ++ r) (negb (is_nil r)).

(** The CONNECT target: host ":" 1*DIGIT. *)
Inductive CTarget : bytes -> Prop :=
| CT h ds : NHost h -> ds <> [] -> all is_digit ds -> CTarget (h ++ x3a :: ds).

Definition http_1_dot : bytes := [x48; x54; x54; x50; x2f; x31; x2e].

(** A request line without its line end. *)
Inductive NgxLine : bytes -> reqline -> Prop :=
| NL_ver m w1 t ue w2 mi w3 :
    m <> [] -> all method_char m -> w1 <> [] -> sp_star w1 ->
    (if is_connect (rev m) then CTarget t else NTarget t ue) ->
    w2 <> [] -> sp_star w2 -> mi <> [] -> all is_digit mi -> decimal_value mi <= 999 -> sp_star w3 ->
    NgxLine (m ++ w1 ++ t ++ w2 ++ http_1_dot ++ mi ++ w3) (m, t, (1, decimal_value mi))
| NL_09 w1 t ue w3 :
    w1 <> [] -> sp_star w1 -> NTarget t ue -> sp_star w3 -> (w3 <> [] \/ ue = true) ->
    NgxLine (get_bytes ++ w1 ++ t ++ w3) (get_bytes, t, (0, 9)).

(** Leading CR and LF bytes, the line, and CRLF or LF. *)
Definition NgxRL (x : bytes) (rl : reqline) (x' : bytes) : Prop :=
  exists lead c eol, x = lead ++ c ++ eol ++ x' /\ all is_crlf lead /\ NgxLine c rl /\
    (eol = [CR; LF] \/ eol = [LF]).

(** ** Normal forms of the steps, by computation over all bytes *)

Inductive ukind := UA | UC | UU.
Definition ust (k : ukind) (m t : bytes) : rst :=
  match k with UA => RAfterSlash m t | UC => RCheckUri m t | UU => RUri m t end.
Definition unext (k : ukind) (b : byte) : ukind :=
  match k with
  | UA => if usual b then UC
          else if b_is x2e b || b_is x25 b || b_is x2f b || b_is x3f b || b_is x23 b then UU
          else if b_is x2b b then UA else UC
  | UC => if usual b then UC else if b_is x2f b then UA
          else if b_is x25 b || b_is x3f b || b_is x23 b then UU else UC
  | UU => UU
  end.
Definition uri_exit (m t : bytes) (b : byte) : rstep_res :=
  if b_is SP b then RNext (RHttp09 m t)
  else if b_is CR b then RNext (RAlmost m t 0 9)
  else if b_is LF b then RDone m t 0 9 else RInvalid.

Lemma nf_uri k m t b :
  rstep (ust k m t) b = if uri_byte b then RNext (ust (unext k b) m (b :: t)) else uri_exit m t b.
Proof. destruct k, b; vm_compute; reflexivity. Qed.

Definition method_exit (m : bytes) (b : byte) : rstep_res :=
  if b_is SP b then RNext (if is_connect m then RSpBeforeHost m else RSpBeforeUri m) else RInvalid.
Lemma nf_method m b :
  rstep (RMethod m) b = if method_char b then RNext (RMethod (b :: m)) else method_exit m b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Definition spuri_exit (m : bytes) (b : byte) : rstep_res :=
  if b_is x2f b then RNext (RAfterSlash m [b]) else if is_alpha b then RNext (RSchema m [b]) else RInvalid.
Lemma nf_spuri m b :
  rstep (RSpBeforeUri m) b = if b_is SP b then RNext (RSpBeforeUri m) else spuri_exit m b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Definition schema_exit (m t : bytes) (b : byte) : rstep_res :=
  if b_is x3a b then RNext (RSchemaSlash m (b :: t)) else RInvalid.
Lemma nf_schema m t b :
  rstep (RSchema m t) b = if scheme_char b then RNext (RSchema m (b :: t)) else schema_exit m t b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Definition ip_exit (m t : bytes) (b : byte) : rstep_res :=
  if b_is x5d b then RNext (RHostEnd m (b :: t)) else RInvalid.
Lemma nf_ip m t b :
  rstep (RHostIp m t) b = if ip_char b then RNext (RHostIp m (b :: t)) else ip_exit m t b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Lemma nf_host m t b :
  rstep (RHost m t) b = if reg_char b then RNext (RHost m (b :: t)) else host_end_step m t b.
Proof. reflexivity. Qed.

Lemma nf_port m t b :
  rstep (RPort m t) b = if is_digit b then RNext (RPort m (b :: t)) else port_rest m t b.
Proof. reflexivity. Qed.

Definition minor_exit (m t : bytes) (maj mi : nat) (b : byte) : rstep_res :=
  if b_is CR b then RNext (RAlmost m t maj mi)
  else if b_is LF b then RDone m t maj mi
  else if b_is SP b then RNext (RSpAfterDigit m t maj mi) else RInvalid.
Lemma nf_minor m t maj mi b :
  rstep (RMinor m t maj mi) b =
  if is_digit b then (if 99 <? mi then RInvalid else RNext (RMinor m t maj (mi * 10 + digit_val b)))
  else minor_exit m t maj mi b.
Proof. destruct b; vm_compute; reflexivity. Qed.

Definition h09_exit (m t : bytes) (b : byte) : rstep_res :=
  if b_is CR b then RNext (RAlmost m t 0 9)
  else if b_is LF b then RDone m t 0 9
  else if b_is x48 b then RNext (RH m t) else RInvalid.
Definition spd_exit (m t : bytes) (maj mi : nat) (b : byte) : rstep_res :=
  if b_is CR b then RNext (RAlmost m t maj mi)
  else if b_is LF b then RDone m t maj mi else RInvalid.

(** Facts about single bytes. *)
Lemma method_not_crlf b : method_char b = true -> is_crlf b = false.
Proof. destruct b; vm_compute; first [reflexivity | discriminate]. Qed.
Lemma method_not_sp b : method_char b = true -> b_is SP b = false.
Proof. destruct b; vm_compute; first [reflexivity | discriminate]. Qed.
Lemma alpha_spuri b : is_alpha b = true -> b_is SP b = false /\ b_is x2f b = false.
Proof. destruct b; vm_compute; first [split; reflexivity | discriminate]. Qed.
Lemma reg_not_lbr b : reg_char b = true -> b_is x5b b = false /\ b_is SP b = false.
Proof. destruct b; vm_compute; first [split; reflexivity | discriminate]. Qed.
Lemma uri_not_sp b : uri_byte b = true -> b_is SP b = false.
Proof. destruct b; vm_compute; first [reflexivity | discriminate]. Qed.
Lemma digit_not_sp b : is_digit b = true -> b_is SP b = false.
Proof. destruct b; vm_compute; first [reflexivity | discriminate]. Qed.
Lemma sp_is b : b_is SP b = true -> b = SP.
Proof. intros H. apply byte_eqb_eq. exact H. Qed.

Lemma fold_cons_rev (u t : bytes) : fold_left (fun t b => b :: t) u t = rev u ++ t.
Proof. revert t. induction u as [|b u IH]; intros t; [reflexivity|]. simpl. rewrite IH, <- app_assoc. reflexivity. Qed.

Definition dstep (acc : nat) (b : byte) : nat := acc * 10 + digit_val b.
Lemma fold_dstep_ge u : forall acc, acc <= fold_left dstep u acc.
Proof. induction u as [|b u IH]; intros acc; simpl; [lia|]. specialize (IH (dstep acc b)). unfold dstep in *. lia. Qed.

(** ** Forwards *)


Lemma method_fwd u a y f : all method_char u -> length (u ++ y) < f ->
  exists f', length y < f' /\ rrun f (RMethod a) (u ++ y) = rrun f' (RMethod (rev u ++ a)) y.
Proof.
  intros Hu Hl. destruct (loop_fwd bytes RMethod method_char (fun m b => b :: m) method_exit nf_method u a y f Hu Hl)
    as (f' & Hl' & E). exists f'. split; [exact Hl'|]. rewrite E, fold_cons_rev. reflexivity.
Qed.

Lemma sploop_fwd (S : rst) (E : byte -> rstep_res) w y f :
  (forall b, rstep S b = if b_is SP b then RNext S else E b) ->
  sp_star w -> length (w ++ y) < f -> exists f', length y < f' /\ rrun f S (w ++ y) = rrun f' S y.
Proof.
  intros HS Hw Hl.
  destruct (loop_fwd unit (fun _ => S) (b_is SP) (fun a _ => a) (fun _ b => E b) (fun _ b => HS b) w tt y f Hw Hl)
    as (f' & Hl' & E'). exists f'. split; [exact Hl'|]. rewrite E'. reflexivity.
Qed.

Lemma uri_fwd k m t u y f : all uri_byte u -> length (u ++ y) < f ->
  exists f' k', length y < f' /\ rrun f (ust k m t) (u ++ y) = rrun f' (ust k' m (rev u ++ t)) y.
Proof.
  intros Hu Hl.
  destruct (loop_fwd (ukind * bytes) (fun a => ust (fst a) m (snd a)) uri_byte
              (fun a b => (unext (fst a) b, b :: snd a)) (fun a b => uri_exit m (snd a) b)
              (fun a b => nf_uri (fst a) m (snd a) b) u (k, t) y f Hu Hl) as (f' & Hl' & E).
  exists f', (fst (fold_left (fun a b => (unext (fst a) b, b :: snd a)) u (k, t))).
  split; [exact Hl'|]. cbn [fst snd] in E. rewrite E. f_equal. f_equal.
  clear. revert k t.
  induction u as [|b u IH]; intros k t; [reflexivity|]. simpl. rewrite IH, <- app_assoc. reflexivity.
Qed.

(** What may follow a request-target. *)
Definition After (m tr : bytes) (ue : bool) (st : rst) : Prop :=
  rstep st SP = RNext (RHttp09 m tr) /\
  (ue = true -> rstep st CR = RNext (RAlmost m tr 0 9) /\ rstep st LF = RDone m tr 0 9).

Lemma after_uri k m tr : After m tr true (ust k m tr).
Proof. split; [|intros _; split]; rewrite nf_uri; reflexivity. Qed.

Definition HostTerm (m t : bytes) (st : rst) : Prop :=
  forall b, reg_char b = false -> b_is x5b b = false -> rstep st b = host_end_step m t b.

Lemma host_fwd m tr h y f : NHost h -> length (h ++ y) < f ->
  exists f' st, length y < f' /\ rrun f (RHostStart m tr) (h ++ y) = rrun f' st y /\ HostTerm m (rev h ++ tr) st.
Proof.
  intros Hh Hl. destruct Hh as [h Hr | ipc Hi].
  - destruct h as [|b0 h].
    + exists f, (RHostStart m tr). split; [exact Hl|split; [reflexivity|]].
      intros b Hb Hlb. cbn [rstep rev app]. unfold host_start_step, host_step. rewrite Hlb. unfold reg_char in Hb. rewrite Hb. reflexivity.
    + inversion Hr as [|? ? Hb0 Hr']; subst. destruct f as [|f]; [simpl in Hl; lia|].
      destruct (reg_not_lbr b0 Hb0) as [Hlb _].
      rewrite <- app_comm_cons, (rrun_next f _ b0 (h ++ y) (RHost m (b0 :: tr)))
        by (cbn [rstep]; unfold host_start_step, host_step; rewrite Hlb; unfold reg_char in Hb0; rewrite Hb0; reflexivity).
      destruct (loop_fwd bytes (RHost m) reg_char (fun t b => b :: t) (host_end_step m) (nf_host m)
                  h (b0 :: tr) y f Hr' ltac:(simpl in Hl; lia)) as (f' & Hl' & E).
      exists f', (RHost m (rev h ++ b0 :: tr)). split; [exact Hl'|split].
      * rewrite E, fold_cons_rev. reflexivity.
      * intros b Hb _. rewrite nf_host, Hb. simpl. rewrite <- app_assoc. reflexivity.
  - destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, (rrun_next f _ x5b _ (RHostIp m (x5b :: tr))) by reflexivity.
    rewrite <- app_assoc.
    destruct (loop_fwd bytes (RHostIp m) ip_char (fun t b => b :: t) (ip_exit m) (nf_ip m)
                ipc (x5b :: tr) ([x5d] ++ y) f Hi ltac:(simpl in Hl; rewrite !length_app in Hl |- *; simpl in Hl |- *; lia))
      as (f1 & Hl1 & E). rewrite E, fold_cons_rev. destruct f1 as [|f1]; [simpl in Hl1; lia|].
    simpl app. rewrite (rrun_next f1 _ x5d y (RHostEnd m (x5d :: rev ipc ++ x5b :: tr))) by (rewrite nf_ip; reflexivity).
    exists f1, (RHostEnd m (x5d :: rev ipc ++ x5b :: tr)). split; [simpl in Hl1; lia|split; [reflexivity|]].
    intros b _ _. simpl. rewrite rev_app_distr. simpl. rewrite <- app_assoc. reflexivity.
Qed.

Definition PortTerm (m t : bytes) (st : rst) : Prop :=
  rstep st x2f = RNext (RAfterSlash m (x2f :: t)) /\ rstep st x3f = RNext (RUri m (x3f :: t)) /\
  rstep st SP = RNext (RHttp09 m t).

Lemma port_fwd m t st po y f : is_connect m = false -> HostTerm m t st -> port_opt po -> length (po ++ y) < f ->
  exists f' st', length y < f' /\ rrun f st (po ++ y) = rrun f' st' y /\ PortTerm m (rev po ++ t) st'.
Proof.
  intros Hc Ht Hpo Hl. destruct Hpo as [-> | (ds & -> & Hds)].
  - exists f, st. split; [exact Hl|split; [reflexivity|]].
    unfold PortTerm. simpl. repeat split; rewrite Ht by reflexivity; unfold host_end_step; rewrite Hc; reflexivity.
  - destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, (rrun_next f st x3a _ (RPortStart m (x3a :: t)))
      by (rewrite Ht by reflexivity; reflexivity).
    destruct ds as [|d0 ds].
    + exists f, (RPortStart m (x3a :: t)). split; [simpl in Hl; lia|split; [reflexivity|]].
      unfold PortTerm. repeat split; cbn [rstep]; unfold port_step, port_rest; rewrite Hc; reflexivity.
    + inversion Hds as [|? ? Hd0 Hds']; subst. destruct f as [|f]; [simpl in Hl; lia|].
      rewrite <- app_comm_cons, (rrun_next f _ d0 _ (RPort m (d0 :: x3a :: t)))
        by (simpl; rewrite Hd0; reflexivity).
      destruct (loop_fwd bytes (RPort m) is_digit (fun t b => b :: t) (port_rest m) (nf_port m)
                  ds (d0 :: x3a :: t) y f Hds' ltac:(simpl in Hl; lia)) as (f' & Hl' & E).
      exists f', (RPort m (rev ds ++ d0 :: x3a :: t)). split; [exact Hl'|split].
      * rewrite E, fold_cons_rev. reflexivity.
      * unfold PortTerm. rewrite !nf_port. simpl. unfold port_rest. rewrite Hc. simpl.
        rewrite <- !app_assoc. simpl. auto.
Qed.

Lemma target_fwd m t ue y f : is_connect m = false -> NTarget t ue -> length (t ++ y) < f ->
  exists f' st, length y < f' /\ rrun f (RSpBeforeUri m) (t ++ y) = rrun f' st y /\ After m (rev t) ue st.
Proof.
  intros Hc Ht Hl. destruct Ht as [u Hu | a s h po r Ha Hs Hh Hpo Hr].
  - destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, (rrun_next f _ x2f _ (ust UA m [x2f])) by reflexivity.
    destruct (uri_fwd UA m [x2f] u y f Hu ltac:(simpl in Hl; lia)) as (f' & k' & Hl' & E).
    exists f', (ust k' m (rev u ++ [x2f])). split; [exact Hl'|split; [exact E|apply after_uri]].
  - destruct f as [|f]; [simpl in Hl; lia|].
    destruct (alpha_spuri a Ha) as [Hsp Hsl].
    rewrite <- app_comm_cons, (rrun_next f _ a _ (RSchema m [a]))
      by (rewrite nf_spuri, Hsp; unfold spuri_exit; rewrite Hsl, Ha; reflexivity).
    rewrite <- app_assoc.
    destruct (loop_fwd bytes (RSchema m) scheme_char (fun t b => b :: t) (schema_exit m) (nf_schema m)
                s [a] (([x3a; x2f; x2f] ++ h ++ po ++ r) ++ y) f Hs ltac:(simpl in Hl; rewrite !length_app in Hl |- *; simpl in Hl |- *; lia)) as (f1 & Hl1 & E1).
    rewrite E1, fold_cons_rev. clear E1.
    destruct f1 as [|[|[|f1]]]; simpl in Hl1; try lia. simpl app.
    rewrite (rrun_next _ _ x3a _ (RSchemaSlash m (x3a :: rev s ++ [a]))) by (rewrite nf_schema; reflexivity).
    rewrite (rrun_next _ _ x2f _ (RSchemaSlash2 m (x2f :: x3a :: rev s ++ [a]))) by reflexivity.
    rewrite (rrun_next _ _ x2f _ (RHostStart m (x2f :: x2f :: x3a :: rev s ++ [a]))) by reflexivity.
    set (tr := x2f :: x2f :: x3a :: rev s ++ [a]).
    rewrite <- !app_assoc.
    destruct (host_fwd m tr h (po ++ r ++ y) f1 Hh ltac:(rewrite !length_app in Hl1 |- *; simpl in Hl1 |- *; rewrite ?length_app in Hl1; lia)) as (f2 & st2 & Hl2 & E2 & Ht2).
    rewrite E2. clear E2.
    destruct (port_fwd m _ st2 po _ f2 Hc Ht2 Hpo Hl2) as (f3 & st3 & Hl3 & E3 & Hp3). rewrite E3. clear E3.
    match goal with |- context [After m (rev ?T) _ _] =>
      replace (rev T) with (rev r ++ rev po ++ rev h ++ tr)
        by (unfold tr; cbn [rev]; do 3 (rewrite ?rev_app_distr; simpl); rewrite <- !app_assoc; simpl; reflexivity)
    end. destruct Hr as [-> | (b & u & -> & Hb & Hu)].
    + exists f3, st3. split; [exact Hl3|split; [reflexivity|]]. simpl.
      split; [exact (proj2 (proj2 Hp3))|intros H; discriminate H].
    + destruct f3 as [|f3]; [simpl in Hl3; lia|].
      destruct Hb as [-> | ->].
      * rewrite <- app_comm_cons, (rrun_next _ _ x2f _ (ust UA m (x2f :: rev po ++ rev h ++ tr)))
          by exact (proj1 Hp3).
        destruct (uri_fwd UA m (x2f :: rev po ++ rev h ++ tr) u y f3 Hu ltac:(simpl in Hl3; lia)) as (f' & k' & Hl' & E).
        exists f', (ust k' m (rev u ++ x2f :: rev po ++ rev h ++ tr)). split; [exact Hl'|split; [exact E|]].
        simpl. rewrite <- !app_assoc. apply after_uri.
      * rewrite <- app_comm_cons, (rrun_next _ _ x3f _ (ust UU m (x3f :: rev po ++ rev h ++ tr)))
          by exact (proj1 (proj2 Hp3)).
        destruct (uri_fwd UU m (x3f :: rev po ++ rev h ++ tr) u y f3 Hu ltac:(simpl in Hl3; lia)) as (f' & k' & Hl' & E).
        exists f', (ust k' m (rev u ++ x3f :: rev po ++ rev h ++ tr)). split; [exact Hl'|split; [exact E|]].
        simpl. rewrite <- !app_assoc. apply after_uri.
Qed.

Lemma spbh_start m b z f : b_is SP b = false ->
  rrun f (RSpBeforeHost m) (b :: z) = rrun f (RHostStart m []) (b :: z).
Proof. intros H. destruct f as [|f]; [reflexivity|]. rewrite !rrun_cons. cbn [rstep]. rewrite H. reflexivity. Qed.

Lemma connect_fwd m t y f : is_connect m = true -> CTarget t -> length (t ++ y) < f ->
  exists f' st, length y < f' /\ rrun f (RSpBeforeHost m) (t ++ y) = rrun f' st y /\
    rstep st SP = RNext (RHttp09 m (rev t)).
Proof.
  intros Hc Ht Hl. destruct Ht as [h ds Hh Hne Hds].
  assert (Hfirst : exists b z, (h ++ x3a :: ds) ++ y = b :: z /\ b_is SP b = false).
  { destruct Hh as [h Hr | ipc Hi].
    - destruct h as [|b0 h]; [exists x3a; eexists; split; reflexivity|].
      inversion Hr as [|? ? Hb0 _]; subst. exists b0; eexists; split; [reflexivity|].
      exact (proj2 (reg_not_lbr b0 Hb0)).
    - exists x5b; eexists; split; reflexivity. }
  destruct Hfirst as (b & z & Ebz & Hb). rewrite Ebz, spbh_start by exact Hb. rewrite <- Ebz. clear Ebz b z Hb.
  rewrite <- app_assoc, <- app_comm_cons.
  destruct (host_fwd m [] h (x3a :: ds ++ y) f Hh ltac:(rewrite <- app_assoc, <- app_comm_cons in Hl; exact Hl))
    as (f1 & st1 & Hl1 & E1 & Ht1). rewrite E1. clear E1.
  destruct f1 as [|f1]; [simpl in Hl1; lia|].
  rewrite (rrun_next _ st1 x3a _ (RPortStart m (x3a :: rev h ++ []))) by (rewrite Ht1 by reflexivity; reflexivity).
  destruct ds as [|d0 ds]; [congruence|]. inversion Hds as [|? ? Hd0 Hds']; subst.
  destruct f1 as [|f1]; [simpl in Hl1; lia|].
  rewrite <- app_comm_cons, (rrun_next _ _ d0 _ (RPort m (d0 :: x3a :: rev h ++ []))) by (cbn [rstep]; rewrite Hd0; reflexivity).
  destruct (loop_fwd bytes (RPort m) is_digit (fun t b => b :: t) (port_rest m) (nf_port m)
              ds (d0 :: x3a :: rev h ++ []) y f1 Hds' ltac:(simpl in Hl1; lia)) as (f2 & Hl2 & E2).
  exists f2, (RPort m (rev ds ++ d0 :: x3a :: rev h ++ [])). split; [exact Hl2|split].
  - rewrite E2, fold_cons_rev. reflexivity.
  - rewrite nf_port. simpl. unfold port_rest. rewrite Hc. simpl.
    rewrite rev_app_distr, app_nil_r. simpl. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma minor_fwd m t maj ds : forall acc y f, all is_digit ds -> fold_left dstep ds acc <= 999 ->
  length (ds ++ y) < f ->
  exists f', length y < f' /\ rrun f (RMinor m t maj acc) (ds ++ y) = rrun f' (RMinor m t maj (fold_left dstep ds acc)) y.
Proof.
  induction ds as [|d ds IH]; intros acc y f Hds Hle Hl.
  - exists f. split; [exact Hl|reflexivity].
  - inversion Hds as [|? ? Hd Hds']; subst. destruct f as [|f]; [simpl in Hl; lia|].
    assert (Hacc : acc <= 99).
    { pose proof (fold_dstep_ge ds (dstep acc d)) as G. simpl in Hle. unfold dstep in *. lia. }
    rewrite <- app_comm_cons, (rrun_next f _ d _ (RMinor m t maj (dstep acc d)))
      by (rewrite nf_minor, Hd, (proj2 (Nat.ltb_ge 99 acc) Hacc); reflexivity).
    exact (IH (dstep acc d) y f Hds' Hle ltac:(simpl in Hl; lia)).
Qed.

Lemma http_prefix g m tr z : rrun (7 + g) (RHttp09 m tr) (http_1_dot ++ z) = rrun g (RFirstMinor m tr 1) z.
Proof. reflexivity. Qed.

Lemma rfin_ver m tr v y : rfin m tr 1 v y = LDone (rev m, rev tr, (1, v)) y.
Proof. unfold rfin. rewrite (proj2 (Nat.eqb_neq _ 9)) by lia. reflexivity. Qed.

Lemma eol_fwd (st : rst) (m tr : bytes) (maj mi : nat) eol y f :
  rstep st CR = RNext (RAlmost m tr maj mi) -> rstep st LF = RDone m tr maj mi ->
  (eol = [CR; LF] \/ eol = [LF]) -> length (eol ++ y) < f ->
  rrun f st (eol ++ y) = rfin m tr maj mi y.
Proof.
  intros Hcr Hlf [-> | ->] Hl; destruct f as [|[|f]]; simpl in Hl; try lia.
  - simpl app. rewrite (rrun_next _ _ CR _ _ Hcr), rrun_cons. reflexivity.
  - simpl app. rewrite rrun_cons, Hlf. reflexivity.
Qed.

Lemma ver_fwd m tr w mi w3 eol y f :
  sp_star w -> mi <> [] -> all is_digit mi -> decimal_value mi <= 999 -> sp_star w3 ->
  (eol = [CR; LF] \/ eol = [LF]) -> length (w ++ http_1_dot ++ mi ++ w3 ++ eol ++ y) < f ->
  rrun f (RHttp09 m tr) (w ++ http_1_dot ++ mi ++ w3 ++ eol ++ y) = LDone (rev m, rev tr, (1, decimal_value mi)) y.
Proof.
  intros Hw Hne Hmi Hle Hw3 Heol Hl.
  destruct (sploop_fwd (RHttp09 m tr) (h09_exit m tr) w _ f (fun b => eq_refl) Hw Hl) as (f1 & Hl1 & E1).
  rewrite E1. clear E1.
  destruct f1 as [|[|[|[|[|[|[|f1]]]]]]]; simpl in Hl1; try lia.
  change (S (S (S (S (S (S (S f1))))))) with (7 + f1). rewrite http_prefix.
  destruct mi as [|d0 mi]; [congruence|]. inversion Hmi as [|? ? Hd0 Hmi']; subst.
  destruct f1 as [|f1]; [simpl in Hl1; lia|].
  rewrite <- app_comm_cons, (rrun_next _ _ d0 _ (RMinor m tr 1 (digit_val d0))) by (cbn [rstep]; rewrite Hd0; reflexivity).
  destruct (minor_fwd m tr 1 mi (digit_val d0) (w3 ++ eol ++ y) f1 Hmi' Hle ltac:(simpl in Hl1; lia)) as (f2 & Hl2 & E2).
  rewrite E2. clear E2. change (fold_left dstep mi (digit_val d0)) with (decimal_value (d0 :: mi)).
  set (v := decimal_value (d0 :: mi)). rewrite <- (rfin_ver m tr v y).
  destruct w3 as [|s0 w3].
  - apply (eol_fwd _ _ _ _ _ eol y); [rewrite nf_minor; reflexivity|rewrite nf_minor; reflexivity|exact Heol|exact Hl2].
  - inversion Hw3 as [|? ? Hs0 Hw3']; subst. apply sp_is in Hs0. subst s0.
    destruct f2 as [|f2]; [simpl in Hl2; lia|].
    rewrite <- app_comm_cons, (rrun_next _ _ SP _ (RSpAfterDigit m tr 1 v)) by (rewrite nf_minor; reflexivity).
    destruct (sploop_fwd (RSpAfterDigit m tr 1 v) (spd_exit m tr 1 v) w3 (eol ++ y) f2 (fun b => eq_refl) Hw3'
                ltac:(simpl in Hl2; lia)) as (f3 & Hl3 & E3).
    rewrite E3. apply (eol_fwd _ _ _ _ _ eol y); [reflexivity|reflexivity|exact Heol|exact Hl3].
Qed.

Lemma rfin_09 tr y : rfin (rev get_bytes) tr 0 9 y = LDone (get_bytes, rev tr, (0, 9)) y.
Proof. reflexivity. Qed.

Lemma end09_fwd st tr ue w3 eol y f :
  After (rev get_bytes) tr ue st -> sp_star w3 -> (w3 <> [] \/ ue = true) ->
  (eol = [CR; LF] \/ eol = [LF]) -> length (w3 ++ eol ++ y) < f ->
  rrun f st (w3 ++ eol ++ y) = LDone (get_bytes, rev tr, (0, 9)) y.
Proof.
  intros [Hsp Hue] Hw3 Hor Heol Hl. rewrite <- rfin_09.
  destruct w3 as [|s0 w3].
  - destruct Hor as [H|H]; [congruence|]. destruct (Hue H) as [Hcr Hlf].
    exact (eol_fwd st _ _ 0 9 eol y f Hcr Hlf Heol Hl).
  - inversion Hw3 as [|? ? Hs0 Hw3']; subst. apply sp_is in Hs0. subst s0.
    destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, (rrun_next _ _ SP _ _ Hsp).
    destruct (sploop_fwd (RHttp09 (rev get_bytes) tr) (h09_exit (rev get_bytes) tr) w3 (eol ++ y) f
                (fun b => eq_refl) Hw3' ltac:(simpl in Hl; lia)) as (f1 & Hl1 & E1).
    rewrite E1. apply (eol_fwd _ _ _ _ _ eol y); [reflexivity|reflexivity|exact Heol|exact Hl1].
Qed.

Theorem ngx_reqline_complete x rl x' : NgxRL x rl x' -> forall f, length x < f -> rrun f RStart x = LDone rl x'.
Proof.
  intros (lead & c & eol & -> & Hlead & Hc & Heol) f Hf.
  destruct (loop_fwd unit (fun _ => RStart) is_crlf (fun a _ => a)
              (fun _ b => if method_char b then RNext (RMethod [b]) else RInvalid) (fun _ b => eq_refl)
              lead tt _ f Hlead Hf) as (f1 & Hl1 & E1).
  rewrite E1. clear E1. simpl fold_left.
  destruct Hc as [m w1 t ue w2 mi w3 Hmne Hm Hw1ne Hw1 Ht Hw2ne Hw2 Hmine Hmi Hle Hw3
                 | w1 t ue w3 Hw1ne Hw1 Ht Hw3 Hor].
  - destruct m as [|m0 m]; [congruence|]. inversion Hm as [|? ? Hm0 Hm']; subst.
    destruct f1 as [|f1]; [simpl in Hl1; lia|].
    rewrite <- !app_assoc, <- app_comm_cons.
    rewrite (rrun_next _ _ m0 _ (RMethod [m0])) by (cbn [rstep]; pose proof (method_not_crlf m0 Hm0) as Hmc; unfold is_crlf in Hmc;
      rewrite Hmc, Hm0; reflexivity).
    destruct (method_fwd m [m0] (w1 ++ t ++ w2 ++ http_1_dot ++ mi ++ w3 ++ eol ++ x') f1 Hm' ltac:(clear -Hl1; rewrite ?length_app in *; cbn [length] in *; rewrite ?length_app in *; lia))
      as (f2 & Hl2 & E2). rewrite E2. clear E2.
    destruct w1 as [|s1 w1]; [congruence|]. inversion Hw1 as [|? ? Hs1 Hw1']; subst. apply sp_is in Hs1. subst s1.
    destruct f2 as [|f2]; [simpl in Hl2; lia|].
    change (rev m ++ [m0]) with (rev (m0 :: m)) in *.
    rewrite <- app_comm_cons, (rrun_next _ _ SP _ (if is_connect (rev (m0 :: m)) then RSpBeforeHost (rev (m0 :: m)) else RSpBeforeUri (rev (m0 :: m))))
      by (rewrite nf_method; reflexivity).
    set (mm := m0 :: m) in *.
    destruct (is_connect (rev mm)) eqn:Ec.
    + destruct (sploop_fwd (RSpBeforeHost (rev mm)) (host_start_step (rev mm) []) w1 (t ++ w2 ++ http_1_dot ++ mi ++ w3 ++ eol ++ x') f2 (fun b => eq_refl) Hw1'
                  ltac:(clear -Hl2; rewrite ?length_app in *; cbn [length] in *; rewrite ?length_app in *; lia)) as (f3 & Hl3 & E3). rewrite E3. clear E3.
      destruct (connect_fwd (rev mm) t _ f3 Ec Ht Hl3) as (f4 & st4 & Hl4 & E4 & Hst4). rewrite E4. clear E4.
      destruct w2 as [|s2 w2]; [congruence|]. inversion Hw2 as [|? ? Hs2 Hw2']; subst. apply sp_is in Hs2. subst s2.
      destruct f4 as [|f4]; [simpl in Hl4; lia|].
      rewrite <- app_comm_cons, (rrun_next _ _ SP _ _ Hst4).
      rewrite (ver_fwd (rev mm) (rev t) w2 mi w3 eol x' f4 Hw2' Hmine Hmi Hle Hw3 Heol ltac:(clear -Hl4; cbn [app length] in Hl4; lia)).
      rewrite !rev_involutive. reflexivity.
    + destruct (sploop_fwd (RSpBeforeUri (rev mm)) (spuri_exit (rev mm)) w1 (t ++ w2 ++ http_1_dot ++ mi ++ w3 ++ eol ++ x') f2 (nf_spuri (rev mm)) Hw1'
                  ltac:(clear -Hl2; rewrite ?length_app in *; cbn [length] in *; rewrite ?length_app in *; lia)) as (f3 & Hl3 & E3). rewrite E3. clear E3.
      destruct (target_fwd (rev mm) t ue _ f3 Ec Ht Hl3) as (f4 & st4 & Hl4 & E4 & [Hst4 _]). rewrite E4. clear E4.
      destruct w2 as [|s2 w2]; [congruence|]. inversion Hw2 as [|? ? Hs2 Hw2']; subst. apply sp_is in Hs2. subst s2.
      destruct f4 as [|f4]; [simpl in Hl4; lia|].
      rewrite <- app_comm_cons, (rrun_next _ _ SP _ _ Hst4).
      rewrite (ver_fwd (rev mm) (rev t) w2 mi w3 eol x' f4 Hw2' Hmine Hmi Hle Hw3 Heol ltac:(clear -Hl4; cbn [app length] in Hl4; lia)).
      rewrite !rev_involutive. reflexivity.
  - destruct f1 as [|[|[|[|f1]]]]; simpl in Hl1; try lia.
    rewrite <- !app_assoc. simpl app.
    destruct w1 as [|s1 w1]; [congruence|]. inversion Hw1 as [|? ? Hs1 Hw1']; subst. apply sp_is in Hs1. subst s1.
    replace (rrun (S (S (S (S f1)))) RStart (x47 :: x45 :: x54 :: (SP :: w1) ++ t ++ w3 ++ eol ++ x'))
      with (rrun f1 (RSpBeforeUri (rev get_bytes)) (w1 ++ t ++ w3 ++ eol ++ x')) by reflexivity.
    destruct (sploop_fwd (RSpBeforeUri (rev get_bytes)) (spuri_exit (rev get_bytes)) w1 (t ++ w3 ++ eol ++ x') f1 (nf_spuri _) Hw1'
                ltac:(clear -Hl1; rewrite ?length_app in *; cbn [length] in *; rewrite ?length_app in *; lia)) as (f2 & Hl2 & E2).
    rewrite E2. clear E2.
    destruct (target_fwd (rev get_bytes) t ue (w3 ++ eol ++ x') f2 eq_refl Ht ltac:(clear -Hl2; rewrite ?length_app in *; lia))
      as (f3 & st3 & Hl3 & E3 & Haft). rewrite E3. clear E3.
    rewrite (end09_fwd st3 (rev t) ue w3 eol x' f3 Haft Hw3 Hor Heol Hl3), rev_involutive. reflexivity.
Qed.

(** ** Backwards *)

Definition eol_ok (eol : bytes) : Prop := eol = [CR; LF] \/ eol = [LF].

Lemma b_is_eq c b : b_is c b = true -> b = c.
Proof. intros H. apply byte_eqb_eq. exact H. Qed.

Lemma rfin_inv1 m t v y rl r : rfin m t 1 v y = LDone rl r -> y = r /\ rl = (rev m, rev t, (1, v)).
Proof.
  unfold rfin. rewrite (proj2 (Nat.eqb_neq _ 9)) by lia. simpl. intros H. injection H as <- <-. auto.
Qed.

Lemma rfin_inv09 m t y rl r : rfin m t 0 9 y = LDone rl r -> y = r /\ rev m = get_bytes /\ rl = (get_bytes, rev t, (0, 9)).
Proof.
  unfold rfin. simpl. destruct (bytes_eqb (rev m) get_bytes) eqn:E; simpl; [|discriminate].
  apply bytes_eqb_eq in E. rewrite E. intros H. injection H as <- <-. auto.
Qed.

Lemma eol_cr f m t maj mi y rl r : rrun f (RAlmost m t maj mi) y = LDone rl r ->
  exists eol z, CR :: y = eol ++ z /\ eol_ok eol /\ rfin m t maj mi z = LDone rl r.
Proof.
  intros H. apply rrun_inv in H as (f0 & c & y' & -> & -> & H). cbn [rstep cont] in H.
  destruct (b_is LF c) eqn:E; [|contradiction]. apply b_is_eq in E. subst c.
  exists [CR; LF], y'. split; [reflexivity|split; [left; reflexivity|exact H]].
Qed.

Lemma eol_lf m t maj mi y rl r : rfin m t maj mi y = LDone rl r ->
  exists eol z, LF :: y = eol ++ z /\ eol_ok eol /\ rfin m t maj mi z = LDone rl r.
Proof. intros H. exists [LF], y. split; [reflexivity|split; [right; reflexivity|exact H]]. Qed.

(** Where a run in [st] that ends the line through CR or LF can go. *)
Definition EolEnd (m t : bytes) (maj mi : nat) (x : bytes) (r : bytes) (rl : reqline) : Prop :=
  exists eol, x = eol ++ r /\ eol_ok eol /\ rfin m t maj mi r = LDone rl r.

Lemma eol_end_cr f m t maj mi y rl r : rrun f (RAlmost m t maj mi) y = LDone rl r -> EolEnd m t maj mi (CR :: y) r rl.
Proof.
  intros H. destruct (eol_cr _ _ _ _ _ _ _ _ H) as (eol & z & E & Ho & Hf).
  pose proof Hf as Hf'. unfold rfin in Hf'. destruct (_ && _); [discriminate|]. injection Hf' as _ <-.
  exists eol. auto.
Qed.

Lemma eol_end_lf m t maj mi y rl r : rfin m t maj mi y = LDone rl r -> EolEnd m t maj mi (LF :: y) r rl.
Proof.
  intros Hf. pose proof Hf as Hf'. unfold rfin in Hf'. destruct (_ && _); [discriminate|]. injection Hf' as _ <-.
  exists [LF]. split; [reflexivity|split; [right; reflexivity|exact Hf]].
Qed.

Lemma spd_back m t maj mi x : forall f rl r, rrun f (RSpAfterDigit m t maj mi) x = LDone rl r ->
  exists w z, x = w ++ z /\ sp_star w /\ EolEnd m t maj mi z r rl.
Proof.
  intros f rl r H.
  destruct (loop_back unit (fun _ => RSpAfterDigit m t maj mi) (b_is SP) (fun a _ => a) (fun _ b => spd_exit m t maj mi b)
              (fun _ b => eq_refl) x tt f rl r H) as (w & b & y & f' & _ & -> & Hw & _ & H').
  exists w, (b :: y). split; [reflexivity|split; [exact Hw|]].
  unfold spd_exit in H'. destruct (b_is CR b) eqn:E1.
  - apply b_is_eq in E1. subst b. exact (eol_end_cr _ _ _ _ _ _ _ _ H').
  - destruct (b_is LF b) eqn:E2; [|contradiction]. apply b_is_eq in E2. subst b. exact (eol_end_lf _ _ _ _ _ _ _ H').
Qed.

Lemma digit_le9 b : is_digit b = true -> digit_val b <= 9.
Proof. destruct b; vm_compute; intros; first [lia | discriminate]. Qed.

Lemma minor_back x : forall m t maj acc f rl r, acc <= 999 -> rrun f (RMinor m t maj acc) x = LDone rl r ->
  exists ds b y f', x = ds ++ b :: y /\ all is_digit ds /\ fold_left dstep ds acc <= 999 /\
    cont f' (minor_exit m t maj (fold_left dstep ds acc) b) y rl r.
Proof.
  induction x as [|c x IH]; intros m t maj acc f rl r Hacc H.
  - apply rrun_inv in H as (f0 & c & x' & _ & Ex & _). discriminate.
  - apply rrun_inv in H as (f0 & c' & x' & -> & Ex & H). injection Ex as <- <-.
    rewrite nf_minor in H. destruct (is_digit c) eqn:Ed.
    + destruct (99 <? acc) eqn:Ea; [contradiction|]. apply Nat.ltb_ge in Ea.
      pose proof (digit_le9 c Ed) as H9.
      destruct (IH m t maj (dstep acc c) f0 rl r ltac:(unfold dstep; lia) H) as (ds & b & y & f' & -> & Hds & Hle & H').
      exists (c :: ds), b, y, f'. split; [reflexivity|split; [constructor; assumption|split; assumption]].
    + exists [], c, x, f0. split; [reflexivity|split; [constructor|split; [simpl; exact Hacc|exact H]]].
Qed.

Definition VerTail (m tr : bytes) (x : bytes) (rl : reqline) (r : bytes) : Prop :=
  exists w mi w3 eol, x = w ++ http_1_dot ++ mi ++ w3 ++ eol ++ r /\ sp_star w /\ mi <> [] /\ all is_digit mi /\
    decimal_value mi <= 999 /\ sp_star w3 /\ eol_ok eol /\ rl = (rev m, rev tr, (1, decimal_value mi)).

Definition Tail09 (m tr : bytes) (x : bytes) (rl : reqline) (r : bytes) : Prop :=
  exists w eol, x = w ++ eol ++ r /\ sp_star w /\ eol_ok eol /\ rev m = get_bytes /\ rl = (get_bytes, rev tr, (0, 9)).

Lemma first_major c : in_rng 49 57 c = true -> (1 <? digit_val c) = false -> c = x31.
Proof. destruct c; vm_compute; intros; first [reflexivity | discriminate]. Qed.

Lemma step_ch f st y rl r c' st' : rrun (S f) st (c' :: y) = LDone rl r -> rstep st c' = RNext st' -> rrun f st' y = LDone rl r.
Proof. intros H E. rewrite (rrun_next _ _ _ _ _ E) in H. exact H. Qed.

Ltac fixed_byte H ch :=
  let f0 := fresh "f" in let c0 := fresh "c" in let y0 := fresh "y" in
  apply rrun_inv in H as (f0 & c0 & y0 & -> & -> & H); cbn [rstep cont] in H;
  match type of H with context [if b_is ch ?b then _ else _] =>
    let E := fresh "E" in destruct (b_is ch b) eqn:E; [|contradiction]; apply b_is_eq in E; subst b; cbn [cont] in H
  end.

Lemma ver_back m tr x f rl r : rrun f (RHttp09 m tr) x = LDone rl r -> VerTail m tr x rl r \/ Tail09 m tr x rl r.
Proof.
  intros H.
  destruct (loop_back unit (fun _ => RHttp09 m tr) (b_is SP) (fun a _ => a) (fun _ b => h09_exit m tr b)
              (fun _ b => eq_refl) x tt f rl r H) as (w & b & y & f' & _ & -> & Hw & _ & H').
  clear H. unfold h09_exit in H'. destruct (b_is CR b) eqn:E1; [|destruct (b_is LF b) eqn:E2].
  - apply b_is_eq in E1. subst b. destruct (eol_end_cr _ _ _ _ _ _ _ _ H') as (eol & E & Ho & Hf).
    apply rfin_inv09 in Hf as (_ & Hm & ->). right. exists w, eol. rewrite E. auto.
  - apply b_is_eq in E2. subst b. destruct (eol_end_lf _ _ _ _ _ _ _ H') as (eol & E & Ho & Hf).
    apply rfin_inv09 in Hf as (_ & Hm & ->). right. exists w, eol. rewrite E. auto.
  - destruct (b_is x48 b) eqn:E3; [|contradiction]. apply b_is_eq in E3. subst b. left. cbn [cont] in H'.
    fixed_byte H' x54. fixed_byte H' x54. fixed_byte H' x50. fixed_byte H' x2f.
    apply rrun_inv in H' as (f5 & c5 & y5 & -> & -> & H'). cbn [rstep] in H'.
    destruct (in_rng 49 57 c5) eqn:Er; [|contradiction]. destruct (1 <? digit_val c5) eqn:El; [contradiction|].
    pose proof (first_major c5 Er El) as ->. cbn [cont] in H'. change (digit_val x31) with 1 in H'.
    apply rrun_inv in H' as (f6 & c6 & y6 & -> & -> & H'). cbn [rstep] in H'.
    destruct (b_is x2e c6) eqn:Ed.
    2:{ destruct (is_digit c6); [|contradiction]. destruct (1 <? 1 * 10 + digit_val c6) eqn:E10; [contradiction|].
        apply Nat.ltb_ge in E10. lia. }
    apply b_is_eq in Ed. subst c6. cbn [cont] in H'.
    apply rrun_inv in H' as (f7 & d0 & y7 & -> & -> & H'). cbn [rstep] in H'.
    destruct (is_digit d0) eqn:Hd0; [|contradiction]. cbn [cont] in H'.
    destruct (minor_back y7 m tr 1 (digit_val d0) f7 rl r ltac:(pose proof (digit_le9 d0 Hd0); lia) H')
      as (ds & b & y8 & f8 & -> & Hds & Hle & H8).
    change (fold_left dstep ds (digit_val d0)) with (decimal_value (d0 :: ds)) in *.
    set (v := decimal_value (d0 :: ds)) in *.
    assert (Hend : exists w3 z, b :: y8 = w3 ++ z /\ sp_star w3 /\ EolEnd m tr 1 v z r rl).
    { unfold minor_exit in H8. destruct (b_is CR b) eqn:F1; [|destruct (b_is LF b) eqn:F2].
      - apply b_is_eq in F1. subst b. exists [], (CR :: y8). split; [reflexivity|split; [constructor|]].
        exact (eol_end_cr _ _ _ _ _ _ _ _ H8).
      - apply b_is_eq in F2. subst b. exists [], (LF :: y8). split; [reflexivity|split; [constructor|]].
        exact (eol_end_lf _ _ _ _ _ _ _ H8).
      - destruct (b_is SP b) eqn:F3; [|contradiction]. apply b_is_eq in F3. subst b. cbn [cont] in H8.
        destruct (spd_back _ _ _ _ _ _ _ _ H8) as (w3 & z & -> & Hw3 & Hz).
        exists (SP :: w3), z. split; [reflexivity|split; [constructor; [reflexivity|exact Hw3]|exact Hz]]. }
    destruct Hend as (w3 & z & Ez & Hw3 & eol & -> & Ho & Hf). apply rfin_inv1 in Hf as (_ & ->).
    exists w, (d0 :: ds), w3, eol. rewrite Ez. split; [reflexivity|].
    split; [exact Hw|split; [discriminate|split; [constructor; assumption|split; [exact Hle|]]]].
    split; [exact Hw3|split; [exact Ho|reflexivity]].
Qed.

(** How a line may finish after a request-target whose bytes, reversed, are [tr]. *)
Definition FinV (m tr : bytes) (x : bytes) (rl : reqline) (r : bytes) : Prop :=
  exists x1, x = SP :: x1 /\ VerTail m tr x1 rl r.
Definition Fin09 (m tr : bytes) (ue : bool) (x : bytes) (rl : reqline) (r : bytes) : Prop :=
  exists w3 eol, x = w3 ++ eol ++ r /\ sp_star w3 /\ (w3 <> [] \/ ue = true) /\ eol_ok eol /\
    rev m = get_bytes /\ rl = (get_bytes, rev tr, (0, 9)).
Definition Fin m tr ue x rl r : Prop := FinV m tr x rl r \/ Fin09 m tr ue x rl r.

Lemma h09_fin m tr ue y f rl r : rrun f (RHttp09 m tr) y = LDone rl r -> Fin m tr ue (SP :: y) rl r.
Proof.
  intros H. destruct (ver_back _ _ _ _ _ _ H) as [Hv | (w & eol & -> & Hw & Ho & Hm & Hrl)].
  - left. exists y. auto.
  - right. exists (SP :: w), eol. split; [reflexivity|].
    split; [constructor; [reflexivity|exact Hw]|split; [left; discriminate|auto]].
Qed.

Lemma end09_fin m t z rl r : EolEnd m t 0 9 z r rl -> Fin m t true z rl r.
Proof.
  intros (eol & -> & Ho & Hf). apply rfin_inv09 in Hf as (_ & Hm & Hrl).
  right. exists [], eol. split; [reflexivity|split; [constructor|split; [right; reflexivity|auto]]].
Qed.

Lemma fold_uri_snd u : forall k t,
  snd (fold_left (fun a b => (unext (fst a) b, b :: snd a)) u (k, t)) = rev u ++ t.
Proof. induction u as [|b u IH]; intros k t; [reflexivity|]. simpl. rewrite IH, <- app_assoc. reflexivity. Qed.

Lemma uri_back k m t x f rl r : rrun f (ust k m t) x = LDone rl r ->
  exists u y, x = u ++ y /\ all uri_byte u /\ Fin m (rev u ++ t) true y rl r.
Proof.
  intros H.
  destruct (loop_back (ukind * bytes) (fun a => ust (fst a) m (snd a)) uri_byte
              (fun a b => (unext (fst a) b, b :: snd a)) (fun a b => uri_exit m (snd a) b)
              (fun a b => nf_uri (fst a) m (snd a) b) x (k, t) f rl r H) as (u & b & y & f' & _ & -> & Hu & _ & H').
  rewrite fold_uri_snd in H'. exists u, (b :: y). split; [reflexivity|split; [exact Hu|]].
  unfold uri_exit in H'. destruct (b_is SP b) eqn:E0; [|destruct (b_is CR b) eqn:E1; [|destruct (b_is LF b) eqn:E2]].
  - apply b_is_eq in E0. subst b. exact (h09_fin _ _ _ _ _ _ _ H').
  - apply b_is_eq in E1. subst b. exact (end09_fin _ _ _ _ _ (eol_end_cr _ _ _ _ _ _ _ _ H')).
  - apply b_is_eq in E2. subst b. exact (end09_fin _ _ _ _ _ (eol_end_lf _ _ _ _ _ _ _ H')).
  - contradiction.
Qed.

Lemma host_back m tr c x f rl r : cont f (host_start_step m tr c) x rl r ->
  exists h b y f', c :: x = h ++ b :: y /\ NHost h /\ cont f' (host_end_step m (rev h ++ tr) b) y rl r.
Proof.
  intros H. unfold host_start_step in H. destruct (b_is x5b c) eqn:E.
  - apply b_is_eq in E. subst c. cbn [cont] in H.
    destruct (loop_back bytes (RHostIp m) ip_char (fun t b => b :: t) (ip_exit m) (nf_ip m) x (x5b :: tr) f rl r H)
      as (ipc & b & y & f1 & _ & -> & Hi & _ & H1).
    rewrite fold_cons_rev in H1. unfold ip_exit in H1. destruct (b_is x5d b) eqn:E1; [|contradiction].
    apply b_is_eq in E1. subst b. cbn [cont] in H1.
    apply rrun_inv in H1 as (f2 & b2 & y2 & -> & -> & H2). cbn [rstep] in H2.
    exists (x5b :: ipc ++ [x5d]), b2, y2, f2. split; [simpl; rewrite <- app_assoc; reflexivity|].
    split; [apply NH_ip; exact Hi|].
    replace (rev (x5b :: ipc ++ [x5d]) ++ tr) with (x5d :: rev ipc ++ x5b :: tr)
      by (simpl; rewrite rev_app_distr; simpl; rewrite <- !app_assoc; reflexivity).
    exact H2.
  - unfold host_step in H. destruct (is_alpha c || is_digit c || b_is x2e c || b_is x2d c) eqn:Er.
    + cbn [cont] in H.
      destruct (loop_back bytes (RHost m) reg_char (fun t b => b :: t) (host_end_step m) (nf_host m) x (c :: tr) f rl r H)
        as (u & b & y & f1 & _ & -> & Hu & _ & H1).
      rewrite fold_cons_rev in H1. exists (c :: u), b, y, f1. split; [reflexivity|].
      split; [apply NH_reg; constructor; [exact Er|exact Hu]|]. simpl. rewrite <- app_assoc. exact H1.
    + exists [], c, x, f. split; [reflexivity|split; [apply NH_reg; constructor|exact H]].
Qed.

Lemma rest_back m t b y f rl r : is_connect m = false -> cont f (port_rest m t b) y rl r ->
  exists rr z, b :: y = rr ++ z /\ tail_opt rr /\ Fin m (rev rr ++ t) (negb (is_nil rr)) z rl r.
Proof.
  intros Hc H. unfold port_rest in H. rewrite Hc in H.
  destruct (b_is x2f b) eqn:E1; [|destruct (b_is x3f b) eqn:E2; [|destruct (b_is SP b) eqn:E3]].
  - apply b_is_eq in E1. subst b. cbn [cont] in H. change (RAfterSlash m (x2f :: t)) with (ust UA m (x2f :: t)) in H.
    destruct (uri_back _ _ _ _ _ _ _ H) as (u & z & -> & Hu & Hf).
    exists (x2f :: u), z. split; [reflexivity|split; [right; exists x2f, u; auto|]].
    simpl. rewrite <- app_assoc. exact Hf.
  - apply b_is_eq in E2. subst b. cbn [cont] in H. change (RUri m (x3f :: t)) with (ust UU m (x3f :: t)) in H.
    destruct (uri_back _ _ _ _ _ _ _ H) as (u & z & -> & Hu & Hf).
    exists (x3f :: u), z. split; [reflexivity|split; [right; exists x3f, u; auto|]].
    simpl. rewrite <- app_assoc. exact Hf.
  - apply b_is_eq in E3. subst b. cbn [cont] in H.
    exists [], (SP :: y). split; [reflexivity|split; [left; reflexivity|exact (h09_fin _ _ _ _ _ _ _ H)]].
  - contradiction.
Qed.

Lemma hostend_back m t b y f rl r : is_connect m = false -> cont f (host_end_step m t b) y rl r ->
  exists po rr z, b :: y = po ++ rr ++ z /\ port_opt po /\ tail_opt rr /\
    Fin m (rev rr ++ rev po ++ t) (negb (is_nil rr)) z rl r.
Proof.
  intros Hc H. unfold host_end_step in H. destruct (b_is x3a b) eqn:E.
  - apply b_is_eq in E. subst b. cbn [cont] in H.
    apply rrun_inv in H as (f1 & c & y1 & -> & -> & H1). cbn [rstep] in H1. rewrite Hc in H1.
    destruct (is_digit c) eqn:Ed.
    + cbn [cont] in H1.
      destruct (loop_back bytes (RPort m) is_digit (fun t b => b :: t) (port_rest m) (nf_port m) y1 (c :: x3a :: t) f1 rl r H1)
        as (ds & b2 & y2 & f2 & _ & -> & Hds & _ & H2).
      rewrite fold_cons_rev in H2.
      destruct (rest_back _ _ _ _ _ _ _ Hc H2) as (rr & z & Ez & Hrr & Hf).
      exists (x3a :: c :: ds), rr, z. split; [simpl; rewrite Ez; reflexivity|].
      split; [right; exists (c :: ds); split; [reflexivity|constructor; assumption]|split; [exact Hrr|]].
      replace (rev rr ++ rev (x3a :: c :: ds) ++ t) with (rev rr ++ rev ds ++ c :: x3a :: t)
        by (simpl; rewrite <- !app_assoc; reflexivity). exact Hf.
    + unfold port_step in H1. rewrite Ed in H1.
      destruct (rest_back _ _ _ _ _ _ _ Hc H1) as (rr & z & Ez & Hrr & Hf).
      exists [x3a], rr, z. split; [simpl; rewrite Ez; reflexivity|].
      split; [right; exists []; split; [reflexivity|constructor]|split; [exact Hrr|exact Hf]].
  - rewrite Hc in H. assert (H' : cont f (port_rest m t b) y rl r) by (unfold port_rest; rewrite Hc; exact H).
    destruct (rest_back _ _ _ _ _ _ _ Hc H') as (rr & z & Ez & Hrr & Hf).
    exists [], rr, z. split; [exact Ez|split; [left; reflexivity|split; [exact Hrr|exact Hf]]].
Qed.

Lemma target_back m x f rl r : is_connect m = false -> rrun f (RSpBeforeUri m) x = LDone rl r ->
  exists w t ue y, x = w ++ t ++ y /\ sp_star w /\ NTarget t ue /\ Fin m (rev t) ue y rl r.
Proof.
  intros Hc H.
  destruct (loop_back unit (fun _ => RSpBeforeUri m) (b_is SP) (fun a _ => a) (fun _ b => spuri_exit m b)
              (fun _ b => nf_spuri m b) x tt f rl r H) as (w & b & y & f1 & _ & -> & Hw & _ & H1).
  clear H. unfold spuri_exit in H1. destruct (b_is x2f b) eqn:E1.
  - apply b_is_eq in E1. subst b. cbn [cont] in H1. change (RAfterSlash m [x2f]) with (ust UA m [x2f]) in H1.
    destruct (uri_back _ _ _ _ _ _ _ H1) as (u & z & -> & Hu & Hf).
    exists w, (x2f :: u), true, z. split; [reflexivity|split; [exact Hw|split; [apply NT_path; exact Hu|exact Hf]]].
  - destruct (is_alpha b) eqn:Ea; [|contradiction]. cbn [cont] in H1.
    destruct (loop_back bytes (RSchema m) scheme_char (fun t b => b :: t) (schema_exit m) (nf_schema m) y [b] f1 rl r H1)
      as (s & b2 & y2 & f2 & _ & -> & Hs & _ & H2).
    rewrite fold_cons_rev in H2. unfold schema_exit in H2. destruct (b_is x3a b2) eqn:E2; [|contradiction].
    apply b_is_eq in E2. subst b2. cbn [cont] in H2.
    fixed_byte H2 x2f. fixed_byte H2 x2f.
    apply rrun_inv in H2 as (f3 & c & y3 & -> & -> & H3). cbn [rstep] in H3.
    set (tr := x2f :: x2f :: x3a :: rev s ++ [b]) in H3.
    destruct (host_back _ _ _ _ _ _ _ H3) as (h & b3 & y4 & f4 & E4 & Hh & H4).
    destruct (hostend_back _ _ _ _ _ _ _ Hc H4) as (po & rr & z & E5 & Hpo & Hrr & Hf).
    exists w, (b :: s ++ [x3a; x2f; x2f] ++ h ++ po ++ rr), (negb (is_nil rr)), z.
    split.
    { f_equal. simpl. f_equal. rewrite <- !app_assoc. f_equal. simpl. do 3 f_equal.
      rewrite E4, E5. rewrite <- !app_assoc. reflexivity. }
    split; [exact Hw|split; [apply NT_abs; assumption|]].
    replace (rev (b :: s ++ [x3a; x2f; x2f] ++ h ++ po ++ rr)) with (rev rr ++ rev po ++ rev h ++ tr)
      by (unfold tr; cbn [rev]; do 3 (rewrite ?rev_app_distr; simpl); rewrite <- !app_assoc; simpl; reflexivity).
    exact Hf.
Qed.

Lemma connect_not_get m : is_connect m = true -> rev m <> get_bytes.
Proof. intros H. apply bytes_eqb_eq in H. subst m. vm_compute. discriminate. Qed.

Lemma connect_back m x f rl r : is_connect m = true -> rrun f (RSpBeforeHost m) x = LDone rl r ->
  exists w t y, x = w ++ t ++ SP :: y /\ sp_star w /\ CTarget t /\ VerTail m (rev t) y rl r.
Proof.
  intros Hc H.
  destruct (loop_back unit (fun _ => RSpBeforeHost m) (b_is SP) (fun a _ => a) (fun _ b => host_start_step m [] b)
              (fun _ b => eq_refl) x tt f rl r H) as (w & b & y & f1 & _ & -> & Hw & _ & H1).
  clear H. destruct (host_back _ _ _ _ _ _ _ H1) as (h & b2 & y2 & f2 & E2 & Hh & H2).
  rewrite app_nil_r in H2. unfold host_end_step in H2. destruct (b_is x3a b2) eqn:Ec2.
  2:{ rewrite Hc in H2. contradiction. }
  apply b_is_eq in Ec2. subst b2. cbn [cont] in H2.
  apply rrun_inv in H2 as (f3 & d0 & y3 & -> & -> & H3). cbn [rstep] in H3. rewrite Hc in H3.
  destruct (is_digit d0) eqn:Ed; [|contradiction]. cbn [cont] in H3.
  destruct (loop_back bytes (RPort m) is_digit (fun t b => b :: t) (port_rest m) (nf_port m) y3 (d0 :: x3a :: rev h) f3 rl r H3)
    as (ds & b4 & y4 & f4 & _ & -> & Hds & _ & H4).
  rewrite fold_cons_rev in H4. unfold port_rest in H4. rewrite Hc in H4.
  destruct (b_is SP b4) eqn:E4; [|contradiction]. apply b_is_eq in E4. subst b4. cbn [cont] in H4.
  replace (rev ds ++ d0 :: x3a :: rev h) with (rev (h ++ x3a :: d0 :: ds)) in H4
    by (rewrite rev_app_distr; simpl; rewrite <- !app_assoc; reflexivity).
  destruct (ver_back _ _ _ _ _ _ H4) as [Hv | (w' & eol & _ & _ & _ & Hm & _)].
  - exists w, (h ++ x3a :: d0 :: ds), y4. split.
    { f_equal. rewrite E2. rewrite <- !app_assoc. reflexivity. }
    split; [exact Hw|split; [apply CT; [exact Hh|discriminate|constructor; assumption]|exact Hv]].
  - exfalso. exact (connect_not_get m Hc Hm).
Qed.

Ltac app_norm := repeat progress (rewrite <- ?app_assoc; cbn [app]).

Theorem ngx_reqline_sound x f rl x' : rrun f RStart x = LDone rl x' -> NgxRL x rl x'.
Proof.
  intros H.
  destruct (loop_back unit (fun _ => RStart) is_crlf (fun a _ => a)
              (fun _ b => if method_char b then RNext (RMethod [b]) else RInvalid) (fun _ b => eq_refl)
              x tt f rl x' H) as (lead & b & y & f1 & _ & -> & Hlead & _ & H1).
  clear H. destruct (method_char b) eqn:Hm0; [|contradiction]. cbn [cont] in H1.
  destruct (loop_back bytes RMethod method_char (fun m b => b :: m) method_exit nf_method y [b] f1 rl x' H1)
    as (u & b2 & y2 & f2 & _ & -> & Hu & _ & H2).
  rewrite fold_cons_rev in H2. change (rev u ++ [b]) with (rev (b :: u)) in H2.
  unfold method_exit in H2. destruct (b_is SP b2) eqn:Esp; [|contradiction]. apply b_is_eq in Esp. subst b2.
  cbn [cont] in H2. assert (Hmm : all method_char (b :: u)) by (constructor; assumption).
  destruct (is_connect (rev (b :: u))) eqn:Ec.
  - destruct (connect_back _ _ _ _ _ Ec H2) as (w & t & y3 & -> & Hw & Ht & Hv).
    destruct Hv as (w' & mi & w3 & eol & -> & Hw' & Hmine & Hmi & Hle & Hw3 & Ho & Hrl).
    rewrite !rev_involutive in Hrl. subst rl.
    exists lead, ((b :: u) ++ (SP :: w) ++ t ++ (SP :: w') ++ http_1_dot ++ mi ++ w3), eol.
    split; [app_norm; reflexivity|split; [exact Hlead|split; [|exact Ho]]].
    apply NL_ver with (ue := true); try assumption; try discriminate.
    + constructor; [reflexivity|exact Hw].
    + rewrite Ec. exact Ht.
    + constructor; [reflexivity|exact Hw'].
  - destruct (target_back _ _ _ _ _ Ec H2) as (w & t & ue & y3 & -> & Hw & Ht & Hf).
    destruct Hf as [(y4 & -> & Hv) | (w3 & eol & -> & Hw3 & Hor & Ho & Hg & Hrl)].
    + destruct Hv as (w' & mi & w3 & eol & -> & Hw' & Hmine & Hmi & Hle & Hw3 & Ho & Hrl).
      rewrite !rev_involutive in Hrl. subst rl.
      exists lead, ((b :: u) ++ (SP :: w) ++ t ++ (SP :: w') ++ http_1_dot ++ mi ++ w3), eol.
      split; [app_norm; reflexivity|split; [exact Hlead|split; [|exact Ho]]].
      apply NL_ver with (ue := ue); try assumption; try discriminate.
      * constructor; [reflexivity|exact Hw].
      * rewrite Ec. exact Ht.
      * constructor; [reflexivity|exact Hw'].
    + rewrite rev_involutive in Hg, Hrl. subst rl.
      exists lead, (get_bytes ++ (SP :: w) ++ t ++ w3), eol.
      split; [rewrite <- Hg; app_norm; reflexivity|split; [exact Hlead|split; [|exact Ho]]].
      apply NL_09 with (ue := ue); try assumption; try discriminate.
      constructor; [reflexivity|exact Hw].
Qed.

(** The request-line refinement: the nginx model and the deviation grammar agree. *)
Theorem ngx_reqline_refines x rl x' : ngx_reqline x = LDone rl x' <-> NgxRL x rl x'.
Proof.
  split.
  - apply ngx_reqline_sound.
  - intros H. apply (ngx_reqline_complete x rl x' H). lia.
Qed.

(** ** The deviations are used

    Each witness is a line that nginx accepts and that no profile's
    [ReqLine] accepts; the last is a head that no profile's [Head] accepts.
    Refutation goes through the most permissive profile and the executable
    request-line check. *)

Lemma no_reqline c : reqline_exec lenient c = None -> forall p rl, ~ ReqLine p c rl.
Proof.
  intros E p rl H. apply (ReqLine_mono p lenient (profile_le_lenient p)) in H.
  apply reqline_exec_complete in H. congruence.
Qed.

(** "GET /a#b HTTP/1.1": a fragment in the target. *)
Definition w_frag : bytes := [x47; x45; x54; SP; x2f; x61; x23; x62; SP; x48; x54; x54; x50; x2f; x31; x2e; x31].

Theorem ngx_target_bytes_needed :
  ngx_reqline (w_frag ++ [CR; LF]) = LDone (get_bytes, [x2f; x61; x23; x62], (1, 1)) [] /\
  forall p rl, ~ ReqLine p w_frag rl.
Proof. split; [vm_compute; reflexivity|apply no_reqline; vm_compute; reflexivity]. Qed.

(** "GET / HTTP/1.10": a minor version of more than one digit. *)
Definition w_ver : bytes := [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31; x30].

Theorem ngx_version_digits_needed :
  ngx_reqline (w_ver ++ [CR; LF]) = LDone (get_bytes, [x2f], (1, 10)) [] /\
  forall p rl, ~ ReqLine p w_ver rl.
Proof. split; [vm_compute; reflexivity|apply no_reqline; vm_compute; reflexivity]. Qed.

(** "GET /": an HTTP/0.9 simple request. *)
Definition w_09 : bytes := [x47; x45; x54; SP; x2f].

Theorem ngx_http09_needed :
  ngx_reqline (w_09 ++ [CR; LF]) = LDone (get_bytes, [x2f], (0, 9)) [] /\
  forall p rl, ~ ReqLine p w_09 rl.
Proof. split; [vm_compute; reflexivity|apply no_reqline; vm_compute; reflexivity]. Qed.

(** "\r\r\nGET / HTTP/1.1\r\n\r\n": nginx skips any run of CR and LF before
    the method; the RFC skips only empty lines, and "\r\r\n" is not one. *)
Definition w_lead : bytes :=
  [CR; CR; LF] ++ [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ [CR; LF; CR; LF].

Theorem ngx_leading_crlf_needed :
  ngx_reqline w_lead = LDone (get_bytes, [x2f], (1, 1)) [CR; LF] /\
  forall p rl fs x', ~ Head p w_lead rl fs x'.
Proof.
  split; [vm_compute; reflexivity|]. intros p rl fs x' H.
  apply (Head_mono p lenient (profile_le_lenient p)) in H.
  inversion H as [x0 x1 rl0 fs0 x0' _ E _ | x0 c x1 rl0 fs0 x0' E Hr _]; subst.
  - vm_compute in E. discriminate E.
  - vm_compute in E. injection E as <- _. revert Hr. apply no_reqline. vm_compute. reflexivity.
Qed.
