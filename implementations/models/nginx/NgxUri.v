(** * DELTA51, DELTA-F11: when nginx refuses the target of a request

    ngx_http_process_request_uri refuses a request exactly if
    ngx_http_parse_complex_uri does, and calls that only if the request line
    parser set one of three flags.  [run] is ngx_http_parse_complex_uri as it
    is in the source of 1.31.10 (src/http/ngx_http_parse.c, 1285-1657, without
    NGX_WIN32, with the default "merge_slashes on"), read by hand: it is not
    proved of the C function.  [uri_bad] is the condition of the refusal.

    What is refused: "%" without two hex digits behind it, a coded zero octet
    ("%00"), and ".." that climbs above the first "/" ([climbs]).
    [out]: the path that was written, the last octet first.  No axiom. *)
From Stdlib Require Import ZArith List Bool.
From FvNgxBridge Require Import IVNgxSemObs.
From FvNgxBridge Require IVNgxCaller.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module RL := IVNgxCaller.RL.

(** sw_usual, sw_slash, sw_dot, sw_dot_dot; sw_quoted and sw_quoted_second
    with the state that they go back to. *)
Inductive plain := Usual | Slash | Dot | DotDot.
Inductive ust := UAt (p : plain) | UHex (p : plain) | UHex2 (p : plain) (d : Z).
Inductive verdict := Good (out : list Z) | Bad.
Inductive next := On (u : ust) (out : list Z) | Halt (v : verdict).
(** "u -= 4", and back to the slash before. *)
Fixpoint to_slash (out : list Z) : option (list Z) := match out with [] => None | c :: out' => if c =? 47 then Some out else to_slash out' end.
Definition climb (out : list Z) : option (list Z) := to_slash (skipn 3 out).
Definition is_stop (c : Z) : bool := (c =? 63) || (c =? 35).
Definition plainly (p : plain) (c : Z) (out : list Z) : next :=
  if c =? 37 then On (UHex p) out else
  match p with
  | Usual => if is_stop c then Halt (Good out) else On (UAt (if c =? 47 then Slash else Usual)) (c :: out)
  | Slash => if is_stop c then Halt (Good out) else if c =? 47 then On (UAt Slash) out else On (UAt (if c =? 46 then Dot else Usual)) (c :: out)
  | Dot => if is_stop c then Halt (Good (tl out)) else if c =? 47 then On (UAt Slash) (tl out) else On (UAt (if c =? 46 then DotDot else Usual)) (c :: out)
  | DotDot => if is_stop c || (c =? 47) then match climb out with None => Halt Bad | Some o => if is_stop c then Halt (Good o) else On (UAt Slash) o end else On (UAt Usual) (c :: out)
  end.
Definition digit (c : Z) : bool := (48 <=? c) && (c <=? 57).
Definition letter (c : Z) : bool := (97 <=? Z.lor c 32) && (Z.lor c 32 <=? 102).
Definition one (u : ust) (c : Z) (out : list Z) : next := match u with
  | UAt p => plainly p c out
  | UHex p => if digit c then On (UHex2 p (c - 48)) out else if letter c then On (UHex2 p (Z.lor c 32 - 87)) out else Halt Bad
  | UHex2 p d =>
      if digit c then let x := 16 * d + (c - 48) in if (x =? 37) || (x =? 35) then On (UAt Usual) (x :: out) else if x =? 0 then Halt Bad else plainly p x out
      else if letter c then let x := 16 * d + (Z.lor c 32 - 87) in if x =? 63 then On (UAt Usual) (x :: out) else plainly p x out
      else Halt Bad end.
Definition stop (u : ust) (out : list Z) : verdict := match u with
  | UAt Dot => Good (tl out) | UAt DotDot => match climb out with Some o => Good o | None => Bad end | UAt _ => Good out | _ => Bad end.
Fixpoint run (u : ust) (l out : list Z) : verdict := match l with [] => stop u out | c :: l => match one u c out with On u' out' => run u' l out' | Halt v => v end end.
Definition parse_uri (l : list Z) (empty : bool) : verdict := run (UAt Usual) l (if empty then [47] else []).
Definition bad (v : verdict) : bool := match v with Bad => true | Good _ => false end.

(** The octets from [uri_start] to [uri_end]. *)
Definition uri_of (line : list Z) (m : RL.st) : list Z := match RL.s_us m, RL.s_ue m with RL.PAt a, RL.PAt b => firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) line) | _, _ => [] end.
Definition uri_bad (line : list Z) (m : RL.st) : bool := (RL.s_cx m || RL.s_qu m || RL.s_em m) && bad (parse_uri (uri_of line m) (RL.s_em m)).

(** Without "%" and "." nothing is refused. *)
Lemma plain_good l : (forall c, In c l -> c <> 37 /\ c <> 46) -> forall p out, p = Usual \/ p = Slash -> bad (run (UAt p) l out) = false.
Proof.
  induction l as [|c l IH]; intros H p out P; [destruct P as [-> | ->]; reflexivity|]. destruct (H c (or_introl eq_refl)) as (N1 & N2). apply Z.eqb_neq in N1, N2.
  assert (H' : forall c, In c l -> c <> 37 /\ c <> 46) by (intros x I; apply H; right; exact I). cbn [run one]. unfold plainly. rewrite N1.
  destruct P as [-> | ->]; destruct (is_stop c); try reflexivity; destruct (c =? 47); try (apply IH; auto; fail). rewrite N2. apply IH; auto.
Qed.
Theorem simple_good line m : (forall c, In c (uri_of line m) -> c <> 37 /\ c <> 46) -> uri_bad line m = false.
Proof. intros H. unfold uri_bad, parse_uri. rewrite (plain_good _ H Usual _ (or_introl eq_refl)). apply andb_false_r. Qed.

(** ** Cases *)
Definition says (s : list Z) : bool := bad (parse_uri s false).
Example climbs : says [47; 46; 46] = true /\ says [47; 97; 47; 46; 46; 47; 46; 46; 47] = true /\ says [47; 97; 47; 46; 46; 47; 98] = false.      (* "/.." "/a/../../" "/a/../b" *)
Proof. vm_compute. auto. Qed.
Example coded : says [47; 37; 48; 48] = true /\ says [47; 37; 103; 48] = true /\ says [47; 37; 50] = true /\ says [47; 37; 50; 53] = false.      (* "/%00" "/%g0" "/%2" "/%25" *)
Proof. vm_compute. auto. Qed.
Example coded_dots : says [47; 37; 50; 101; 46; 47] = true /\ says [47; 63; 47; 46; 46; 37] = false.                                          (* "/%2e./" "/?/..%" *)
Proof. vm_compute. auto. Qed.
