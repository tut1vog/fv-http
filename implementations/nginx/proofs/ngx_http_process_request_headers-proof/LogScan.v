(** * The arguments of an nginx log format (ngx_vslprintf, nginx-1.31.10
    src/core/ngx_string.c:165-481), as nginx/ngx_log_error_core-ideal-general
    (revision 3) reads them: [fmt_args s] lists, in order, the variadic
    arguments the format [s] makes ngx_vslprintf read with [va_arg], or is
    [None] for a format the ideal does not cover ([%v], [%f], or a
    conversion cut off by the end of the format).

    After a [%] (:185): width digits (:198-200); then the flags loop
    (:203-246): [u] (unsigned), [m], [X] and [x] (unsigned, hex), ['*']
    (reads a [size_t] precision for [%s], :237-239), ['.'] and its digits
    (ends the flags, :228-235); then the conversion character (:250-457):
    - [V]: an [ngx_str_t *] (:252-253);
    - [s]: a [u_char *], a NUL-terminated string, or after a ['*'] the
      [size_t] read for it and that many bytes (:268-271; ngx_sprintf_str
      :579-587, where a precision of [(size_t) -1] means NUL-terminated);
    - 64-bit integers: [O] [off_t], [T] [time_t] and [r] [rlim_t] printed
      signed (:276-289, :409-412); [M] [ngx_msec_t] (:291-300); [z], [i],
      [l], [L], [A]: [ssize_t]/[size_t], [ngx_int_t]/[ngx_uint_t], [long],
      [int64_t], [ngx_atomic_int_t] and their unsigned forms after [u],
      [X] or [x] (:302-366, comment :91-99);
    - 32-bit integers: [d] and [D] ([int]/[u_int], [int32_t]/[uint32_t] by
      the flags, :323-345), [P] [ngx_pid_t] (:281-284), [c] [int]
      (:423-428);
    - [p]: a [void *] (:415-421);
    - [Z], [N], [%] and any other character: no argument (:430-457);
    - [v] ([ngx_variable_value_t *], :260-266) and [f] ([double],
      :368-407): not covered.
    A format that ends inside a conversion (a lone [%], or [%] and flags)
    makes ngx_vslprintf copy the NUL and read past it (the [default:] case,
    :455-457, copies [*fmt++]): [None].  Extra ['*'] before a conversion
    other than [s] (or before the last one of an [s]) each read a [size_t]
    that is not used ([FSZ]). *)

From Stdlib Require Import ZArith List.
From compcert Require Import Integers.
From NginxFV Require LogFmt.
Import ListNotations.
Local Open Scope Z.

Inductive fconv :=
  | FV     (* %V: an ngx_str_t * *)
  | FS     (* %s: a NUL-terminated u_char * *)
  | FSN    (* %*s: a size_t length, then a u_char * with that many bytes *)
  | FSZ    (* an unused '*' precision: a size_t *)
  | FI     (* a 64-bit integer printed signed *)
  | FUI    (* a 64-bit integer printed unsigned *)
  | FD     (* a 32-bit int printed signed *)
  | FUD    (* a 32-bit int printed unsigned *)
  | FP.    (* %p: a void * *)

(** What a conversion character reads, with sign [sg] ([false] after [u],
    [X] or [x]). *)
Inductive fkind := KArg (c : fconv) | KStr | KNone | KBad.

Definition in_z (z : Z) (l : list Z) : bool := existsb (Z.eqb z) l.

Definition conv_kind (sg : bool) (z : Z) : fkind :=
  if z =? 86 then KArg FV                                   (* V *)
  else if z =? 115 then KStr                                (* s *)
  else if in_z z [122; 105; 108; 76; 65]                    (* z i l L A *)
       then KArg (if sg then FI else FUI)
  else if in_z z [79; 84; 114] then KArg FI                 (* O T r *)
  else if z =? 77 then KArg FUI                             (* M *)
  else if in_z z [100; 68] then KArg (if sg then FD else FUD) (* d D *)
  else if in_z z [80; 99] then KArg FD                      (* P c *)
  else if z =? 112 then KArg FP                             (* p *)
  else if in_z z [118; 102] then KBad                       (* v f *)
  else KNone.                                               (* Z N % other *)

(** The arguments of one conversion after [k] ['*']. *)
Definition conv_args (sg : bool) (k : nat) (z : Z) : option (list fconv) :=
  match conv_kind sg z with
  | KArg c => Some (repeat FSZ k ++ [c])
  | KStr => match k with O => Some [FS] | S k' => Some (repeat FSZ k' ++ [FSN]) end
  | KNone => Some (repeat FSZ k)
  | KBad => None
  end.

Definition app_opt (a : option (list fconv)) (r : option (list fconv)) : option (list fconv) :=
  match a, r with Some l, Some l' => Some (l ++ l') | _, _ => None end.

(** The scanner's state: plain text; after [%] in the width; in the flags
    ([sg]: no [u], [X] or [x] seen; [k]: the ['*'] seen); after ['.'] in the
    precision digits. *)
Inductive fstate := FPlain | FWidth | FFlags (sg : bool) (k : nat) | FFrac (sg : bool) (k : nat).

Definition flag_step (sg : bool) (k : nat) (z : Z) (s' : list Byte.int)
  (scan : fstate -> list Byte.int -> option (list fconv)) : option (list fconv) :=
  if z =? 117 then scan (FFlags false k) s'                         (* u *)
  else if z =? 109 then scan (FFlags sg k) s'                       (* m *)
  else if orb (z =? 88) (z =? 120) then scan (FFlags false k) s'    (* X x *)
  else if z =? 42 then scan (FFlags sg (S k)) s'                    (* * *)
  else if z =? 46 then scan (FFrac sg k) s'                         (* . *)
  else app_opt (conv_args sg k z) (scan FPlain s').

Fixpoint fscan (q : fstate) (s : list Byte.int) : option (list fconv) :=
  match s with
  | [] => match q with FPlain => Some [] | _ => None end
  | c :: s' =>
      let z := Byte.unsigned c in
      match q with
      | FPlain => if z =? 37 then fscan FWidth s' else fscan FPlain s'
      | FWidth => if LogFmt.is_digit z then fscan FWidth s'
                  else flag_step true O z s' fscan
      | FFlags sg k => flag_step sg k z s' fscan
      | FFrac sg k => if LogFmt.is_digit z then fscan (FFrac sg k) s'
                      else app_opt (conv_args sg k z) (fscan FPlain s')
      end
  end.

(** The variadic arguments the format [s] reads, in order, or [None]. *)
Definition fmt_args (s : list Byte.int) : option (list fconv) := fscan FPlain s.

(** ** The formats of LogFmt (%V, %i, %ui, %% only) are covered *)

Definition fconv_of (c : LogFmt.conv) : fconv :=
  match c with LogFmt.CV => FV | LogFmt.CI => FI | LogFmt.CUI => FUI end.

Definition st_of (q : LogFmt.st) : fstate :=
  match q with
  | LogFmt.Plain => FPlain
  | LogFmt.Width => FWidth
  | LogFmt.Flags sg => FFlags sg O
  | LogFmt.Frac sg => FFrac sg O
  end.

Lemma conv_of_args sg z o :
  LogFmt.conv_of sg z = Some o ->
  conv_args sg O z = Some (match o with Some c => [fconv_of c] | None => [] end).
Proof.
  unfold LogFmt.conv_of, conv_args, conv_kind, in_z. intros H.
  destruct (Z.eqb_spec z 86); [subst; inversion H; reflexivity|].
  destruct (Z.eqb_spec z 105); [subst; inversion H; subst; simpl; destruct sg; reflexivity|].
  destruct (Z.eqb_spec z 37); [subst; inversion H; reflexivity|]. discriminate.
Qed.

Lemma scan_fscan : forall s q l,
  LogFmt.scan q s = Some l -> fscan (st_of q) s = Some (map fconv_of l).
Proof.
  induction s as [|c s IH]; intros q l H.
  - destruct q; simpl in *; try discriminate. inversion H; reflexivity.
  - assert (Hconv : forall sg z, match LogFmt.conv_of sg z with
                      | Some o => LogFmt.push o (LogFmt.scan LogFmt.Plain s) | None => None end = Some l ->
                    app_opt (conv_args sg O z) (fscan FPlain s) = Some (map fconv_of l)).
    { intros sg z H1. destruct (LogFmt.conv_of sg z) as [o|] eqn:E; [|discriminate].
      rewrite (conv_of_args _ _ _ E).
      destruct o as [c'|]; simpl in H1.
      - destruct (LogFmt.scan LogFmt.Plain s) as [l'|] eqn:E2; [|discriminate].
        inversion H1; subst. pose proof (IH _ _ E2) as E3. simpl in E3. rewrite E3. reflexivity.
      - pose proof (IH LogFmt.Plain l H1) as E3. simpl in E3. rewrite E3. reflexivity. }
    assert (H42 : forall sg, LogFmt.conv_of sg 42 = None) by reflexivity.
    revert H. simpl. generalize (Byte.unsigned c) as z. intros z H.
    destruct q; simpl in H |- *.
    + destruct (z =? 37); [apply (IH LogFmt.Width) | apply (IH LogFmt.Plain)]; exact H.
    + destruct (LogFmt.is_digit z); [apply (IH LogFmt.Width); exact H|].
      unfold flag_step.
      destruct (z =? 117); [apply (IH (LogFmt.Flags false)); exact H|].
      destruct (z =? 109); [apply (IH (LogFmt.Flags true)); exact H|].
      destruct (orb (z =? 88) (z =? 120)); [apply (IH (LogFmt.Flags false)); exact H|].
      destruct (Z.eqb_spec z 42).
      { subst z. simpl in H. discriminate. }
      destruct (z =? 46); [apply (IH (LogFmt.Frac true)); exact H|].
      apply Hconv; exact H.
    + unfold flag_step.
      destruct (z =? 117); [apply (IH (LogFmt.Flags false)); exact H|].
      destruct (z =? 109); [apply (IH (LogFmt.Flags sg)); exact H|].
      destruct (orb (z =? 88) (z =? 120)); [apply (IH (LogFmt.Flags false)); exact H|].
      destruct (Z.eqb_spec z 42).
      { subst z. simpl in H. discriminate. }
      destruct (z =? 46); [apply (IH (LogFmt.Frac sg)); exact H|].
      apply Hconv; exact H.
    + destruct (LogFmt.is_digit z); [apply (IH (LogFmt.Frac sg)); exact H|].
      apply Hconv; exact H.
Qed.

(** Every format a stand-in states with [LogFmt.fmt_convs] has the same
    arguments here. *)
Lemma fmt_convs_args s l :
  LogFmt.fmt_convs s = Some l -> fmt_args s = Some (map fconv_of l).
Proof. apply (scan_fscan s LogFmt.Plain). Qed.

(** The format ending in a lone [%], or in a cut conversion, is not
    covered (ngx_string.c:479-482 would read past the NUL). *)
Example lone_percent : fmt_args (map Byte.repr [97; 37]) = None.
Proof. reflexivity. Qed.
Example cut_flags : fmt_args (map Byte.repr [37; 42; 117]) = None.
Proof. reflexivity. Qed.
