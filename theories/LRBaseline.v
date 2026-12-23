(** * LR-II-B: agreement with a fixed baseline and agreement of any two
    (docs/lr-v3.md)

    Two shapes of theorem about a family of recipients:
    - [Base S]: whatever the baseline [S] accepts, each recipient reads as
      [S] does, or does not accept (verilith-http's [theorem_request_unique]);
    - [Pair]: any two recipients that accept agree ([Ambiguity.req_unique]).

    - LR25.  [pair_base], [base_pair]: each follows from the other under
      stated conditions; the counterexamples show that each is needed.
      [pair_split]: for a baseline in the family, [Pair] is [Base] plus
      agreement where the baseline does not accept.  [pair_top]: where one
      recipient reads all that the others read, [Pair] says only that this
      one is unambiguous.  [silent]: [Base] says nothing off the baseline.
    - LR23, LR25.  [req_top]: [req_unique] is the unambiguity of the most
      lenient grammar.
    - LR26.  [req_framing]: two profiles that accept also agree on the end of
      the head and on how the body is framed.
    - LR24.  [vh_head], a transcription of the head grammar of verilith-http
      0.1.0: neither it nor the profiles accept all that the other does
      ([lf_not_vh], [vh_not_rfc]).

    The definitions of TD-alpha are used as they are. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Mono SpRun Complete Main Ambiguity.
Import ListNotations.

(** ** Two shapes of agreement *)
Section Shapes.
  Context {C X V : Type}.
  Variable R : C -> X -> V -> Prop.   (* recipient [c] reads [x] as [v] *)
  Variable E : V -> V -> Prop.        (* the two readings agree *)

  Definition Pair := forall x p q u v, R p x u -> R q x v -> E u v.
  Definition Base (S : X -> V -> Prop) := forall x p u v, S x u -> R p x v -> E u v.
  (** The baseline only as a gate: any two agree on what it accepts. *)
  Definition Gate (S : X -> V -> Prop) := forall x s p q u v, S x s -> R p x u -> R q x v -> E u v.
  Definition Unamb (S : X -> V -> Prop) := forall x u v, S x u -> S x v -> E u v.

  (** From any two to a baseline: the baseline is read by the family. *)
  Theorem pair_base (S : X -> V -> Prop) : (forall a b c, E a b -> E b c -> E a c) ->
    (forall x u, S x u -> exists c w, R c x w /\ E u w) -> Pair -> Base S.
  Proof. intros T I P x p u v Su Rv. destruct (I x u Su) as (c & w & Rw & Euw). exact (T _ _ _ Euw (P x c p w v Rw Rv)). Qed.

  Corollary pair_base_in c : Pair -> Base (R c).
  Proof. intros P x p u v. apply P. Qed.

  (** From a baseline to any two: it accepts whatever two of them accept. *)
  Theorem base_pair (S : X -> V -> Prop) : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) ->
    (forall x p q u v, R p x u -> R q x v -> exists s, S x s) -> Base S -> Pair.
  Proof. intros Y T I B x p q u v Ru Rv. destruct (I x p q u v Ru Rv) as (s & Ss). exact (T _ _ _ (Y _ _ (B x p s u Ss Ru)) (B x q s v Ss Rv)). Qed.

  Theorem base_gate (S : X -> V -> Prop) : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) -> Base S -> Gate S.
  Proof. intros Y T B x s p q u v Ss Ru Rv. exact (T _ _ _ (Y _ _ (B x p s u Ss Ru)) (B x q s v Ss Rv)). Qed.

  Theorem gate_base c : Gate (R c) -> Base (R c).
  Proof. intros G x p u v Ru Rv. exact (G x u c p u v Ru Ru Rv). Qed.

  (** What [Pair] says beyond [Base], for a baseline in the family. *)
  Theorem pair_split c : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) ->
    (forall x, (exists s, R c x s) \/ ~ exists s, R c x s) ->
    (Pair <-> Base (R c) /\ forall x, (~ exists s, R c x s) -> forall p q u v, R p x u -> R q x v -> E u v).
  Proof.
    intros Y T D. split.
    - intros P. split; [exact (pair_base_in c P)|]. intros x _ p q u v. apply P.
    - intros (B & O) x p q u v Ru Rv. destruct (D x) as [(s & Rs)|N]; [|exact (O x N p q u v Ru Rv)].
      exact (base_gate (R c) Y T B x s p q u v Rs Ru Rv).
  Qed.

  (** One recipient reads all that the others read: [Pair], [Base] at that
      recipient and its unambiguity are one statement.  Nothing is asked of [E]. *)
  Theorem pair_top t : (forall c x v, R c x v -> R t x v) -> (Pair <-> Unamb (R t)) /\ (Pair <-> Base (R t)).
  Proof.
    intros M. split; split.
    - intros P x u v. apply P.
    - intros U x p q u v Ru Rv. exact (U x u v (M _ _ _ Ru) (M _ _ _ Rv)).
    - exact (pair_base_in t).
    - intros B x p q u v Ru Rv. exact (B x q u v (M _ _ _ Ru) Rv).
  Qed.

  (** Two readings that disagree exclude such a recipient. *)
  Theorem conflict_no_top x p q u v : R p x u -> R q x v -> ~ E u v ->
    ~ Pair /\ forall S : X -> V -> Prop, (forall c y w, R c y w -> S y w) -> ~ Unamb S.
  Proof. intros Ru Rv N. split; [intros P; exact (N (P x p q u v Ru Rv))|]. intros S M U. exact (N (U x u v (M _ _ _ Ru) (M _ _ _ Rv))). Qed.
End Shapes.

(** A theorem that says "reads as the baseline, or rejects" gives [Base]
    where each recipient has at most one reading. *)
Theorem verdict_base {C X V} (R : C -> X -> V -> Prop) (E : V -> V -> Prop) (S : X -> V -> Prop) :
  (forall c x u v, R c x u -> R c x v -> u = v) ->
  (forall x u, S x u -> forall p, (exists v, R p x v /\ E u v) \/ forall v, ~ R p x v) -> Base R E S.
Proof.
  intros F H x p u v Su Rv. destruct (H x u Su p) as [(w & Rw & Ew)|N]; [|destruct (N v Rv)].
  rewrite (F _ _ _ _ Rv Rw). exact Ew.
Qed.

(** Off the baseline nothing follows: whatever the baseline, a family
    containing it agrees with it and has two members that disagree. *)
Theorem silent {X V} (S : X -> V -> Prop) (E : V -> V -> Prop) x0 u v :
  Unamb E S -> (forall s, ~ S x0 s) -> ~ E u v ->
  let R := fun (c : option bool) x w => match c with None => S x w | Some b => x = x0 /\ w = if b then u else v end in
  Base R E S /\ ~ Pair R E.
Proof.
  intros U N D R. split.
  - intros x [b|] a w Sa Rw; [destruct Rw as (-> & _); destruct (N a Sa)|exact (U x a w Sa Rw)].
  - intros P. apply D. exact (P x0 (Some true) (Some false) u v (conj eq_refl eq_refl) (conj eq_refl eq_refl)).
Qed.

(** *** Each condition is needed *)
(** The baseline must accept what two recipients accept, even if it is one
    of them and agreement is equality. *)
Theorem base_not_pair : exists (R : option bool -> unit -> bool -> Prop), Base R eq (R None) /\ ~ Pair R eq.
Proof.
  exists (fun c _ w => match c with None => False | Some b => w = b end). split; [intros x p u v []|].
  intros P. discriminate (P tt (Some true) (Some false) true false eq_refl eq_refl).
Qed.

(** Agreement must be transitive: "differ by at most one". *)
Theorem base_not_trans : let E := fun a b : nat => a <= S b /\ b <= S a in let R := fun (c : nat) (_ : unit) w => w = c /\ c <= 2 in
  (forall a b, E a b -> E b a) /\ (forall p q u v, R p tt u -> R q tt v -> exists s, R 1 tt s) /\ Base R E (R 1) /\ ~ Pair R E.
Proof.
  cbn zeta. split; [intros a b (A & B); split; assumption|]. split; [intros; exists 1; split; [reflexivity|lia]|]. split.
  - intros x p u v (-> & _) (-> & L). lia.
  - intros P. destruct (P tt 0 2 0 2) as (_ & L); [split; [reflexivity|lia]..|lia].
Qed.

(** Agreement must be symmetric: "no longer than". *)
Theorem base_not_sym : let R := fun (c : nat) (_ : unit) w => w = c in
  Base R le (R 0) /\ (forall p q u v, R p tt u -> R q tt v -> exists s, R 0 tt s) /\ ~ Pair R le.
Proof.
  cbn zeta. split; [intros x p u v -> _; lia|]. split; [intros; exists 0; reflexivity|].
  intros P. specialize (P tt 1 0 1 0 eq_refl eq_refl). lia.
Qed.

(** The baseline must be read by the family. *)
Theorem pair_not_base : exists (R : unit -> unit -> bool -> Prop) S, Pair R eq /\ Unamb eq S /\ ~ Base R eq S.
Proof.
  exists (fun _ _ w => w = true), (fun _ w => w = false). split; [intros x p q u v -> ->; reflexivity|]. split; [intros x u v -> ->; reflexivity|].
  intros B. discriminate (B tt tt false true eq_refl eq_refl).
Qed.

(** *** Strength of the conclusion *)
Theorem pair_weaken {C X V} (R : C -> X -> V -> Prop) (E E' : V -> V -> Prop) : (forall u v, E u v -> E' u v) -> Pair R E -> Pair R E'.
Proof. intros H P x p q u v Ru Rv. exact (H _ _ (P x p q u v Ru Rv)). Qed.

(** Agreement on one component says nothing of the other. *)
Theorem part_not_whole : let R := fun (c : bool) (_ : unit) w => w = (0, c) in
  Pair R (fun u v => fst u = fst v) /\ ~ Pair R (fun u v => snd u = snd v).
Proof. cbn zeta. split; [intros x p q u v -> ->; reflexivity|]. intros P. discriminate (P tt true false _ _ eq_refl eq_refl). Qed.

(** ** The profiles *)
Definition Reads1 (p : Profile) (x : bytes) (v : request * bytes) : Prop := exists c, Req p x (fst v) (snd v) c.
Definition same1 (u v : request * bytes) : Prop := req_sim (fst u) (fst v) /\ snd u = snd v.

(** [req_unique] is [Pair]; as [lenient] reads all that the others read, it
    says that the most lenient grammar is unambiguous. *)
Theorem req_top : (forall p x v, Reads1 p x v -> Reads1 lenient x v) /\ (Pair Reads1 same1 <-> Unamb same1 (Reads1 lenient)) /\ Pair Reads1 same1.
Proof.
  assert (M : forall p x v, Reads1 p x v -> Reads1 lenient x v) by (intros p x v (c & H); exists c; exact (Req_mono p lenient (profile_le_lenient p) _ _ _ _ H)).
  split; [exact M|]. split; [exact (proj1 (pair_top Reads1 same1 lenient M))|].
  intros x p q u v (c & Hu) (d & Hv). exact (req_unique p q x _ _ _ _ _ _ Hu Hv).
Qed.

(** ** The end of the head and the framing *)
Lemma head_unique p q x rl1 fs1 x1 rl2 fs2 x2 : Head p x rl1 fs1 x1 -> Head q x rl2 fs2 x2 -> rl1 = rl2 /\ fs_sim fs1 fs2 /\ x1 = x2.
Proof.
  intros H1 H2. apply (Head_mono p lenient (profile_le_lenient p)) in H1. apply (Head_mono q lenient (profile_le_lenient q)) in H2.
  destruct (head_loop_complete lenient _ _ _ _ H1 (S (length x))) as (f1 & E1 & S1); [lia|].
  destruct (head_loop_complete lenient _ _ _ _ H2 (S (length x))) as (f2 & E2 & S2); [lia|].
  rewrite E1 in E2. injection E2 as <- <- <-. split; [reflexivity|]. split; [exact (fs_sim_trans _ _ _ S1 (fs_sim_sym _ _ S2))|reflexivity].
Qed.

(** What verilith-http's [Reading] holds: where the head ends, and the
    framing: [None] for chunked, [Some n] for a length. *)
Definition framing_of (r : request) : option nat :=
  match field_values s_transfer_encoding (req_fields r) with [] => Some (length (req_body r)) | _ => None end.

Definition ReadsF (p : Profile) (x : bytes) (v : nat * option nat * bytes * bytes) : Prop :=
  exists r c x1, Req p x r (snd v) c /\ Head p x (req_method r, req_target r, req_version r) (req_fields r) x1 /\
    fst (fst (fst v)) = length x - length x1 /\ snd (fst (fst v)) = framing_of r /\ snd (fst v) = req_body r.

Theorem req_framing : (forall p x r rest c, Req p x r rest c -> exists h, ReadsF p x (h, framing_of r, req_body r, rest)) /\ Pair ReadsF eq.
Proof.
  split.
  - intros p x r rest c H. inversion H; subst. eexists. do 3 eexists. cbn [fst snd]. split; [exact H|]. split; [eassumption|]. repeat split.
  - intros x p q [[[h1 f1] b1] k1] [[[h2 f2] b2] k2] (r1 & c1 & x1 & R1 & H1 & A1 & B1 & D1) (r2 & c2 & x2 & R2 & H2 & A2 & B2 & D2).
    cbn [fst snd] in *. destruct (req_unique p q x _ _ _ _ _ _ R1 R2) as ((_ & _ & _ & _ & Eb & _) & Ek).
    destruct (head_unique _ _ _ _ _ _ _ _ _ H1 H2) as (_ & Sf & Ex). rewrite A1, A2, B1, B2, D1, D2, Ek, Eb, Ex.
    assert (F : framing_of r1 = framing_of r2); [|rewrite F; reflexivity].
    unfold framing_of. rewrite Eb. pose proof (field_values_sim s_transfer_encoding _ _ Sf) as V.
    destruct (field_values s_transfer_encoding (req_fields r1)), (field_values s_transfer_encoding (req_fields r2)); (reflexivity || discriminate V).
Qed.

(** ** The head grammar of verilith-http 0.1.0 *)
(** Transcribed by hand from src/spec.rs of the published crate (sha256
    aa57f705...d947a8): [parse_request] and what it calls.  Positions became
    suffixes of the input and the spans of the parts are dropped; what is
    kept is where the head ends.  The transcription is not checked against
    Verus.  The framing decision ([request_body]) is not transcribed. *)
Inductive vres := VDone (rest : bytes) | VPartial | VInvalid.
Definition vbind (r : vres) (k : bytes -> vres) : vres := match r with VDone x => k x | _ => r end.

Definition vin (lo hi : nat) (b : byte) : bool := (lo <=? bnat b) && (bnat b <=? hi).
Definition vh_digit : byte -> bool := vin 48 57.
Definition vh_tchar (b : byte) : bool :=
  vh_digit b || vin 65 90 b || vin 97 122 b || existsb (Nat.eqb (bnat b)) [33; 35; 36; 37; 38; 39; 42; 43; 45; 46; 94; 95; 96; 124; 126].
Definition vh_target (b : byte) : bool := vin 33 126 b || (128 <=? bnat b).
Definition vh_value (b : byte) : bool := (bnat b =? 9) || ((32 <=? bnat b) && negb (bnat b =? 127)).
Definition vh_ows (b : byte) : bool := (bnat b =? 32) || (bnat b =? 9).

Fixpoint run_end (k : byte -> bool) (x : bytes) : bytes := match x with b :: t => if k b then run_end k t else x | [] => [] end.
(** [run_then]: a nonempty run of [k], then the byte [d]. *)
Definition run_then (k : byte -> bool) (d : byte) (x : bytes) : vres :=
  match run_end k x with
  | [] => VPartial
  | b :: t => if (length (b :: t) =? length x) || negb (byte_eqb b d) then VInvalid else VDone t
  end.
Fixpoint vlit (s x : bytes) : vres :=
  match s, x with [], _ => VDone x | _, [] => VPartial | a :: s', b :: x' => if byte_eqb a b then vlit s' x' else VInvalid end.
Definition vcrlf : bytes := [CR; LF].
Definition vh_version (x : bytes) : vres :=
  vbind (vlit [x48; x54; x54; x50; x2f; x31; x2e] x) (fun y => match y with [] => VPartial | b :: t => if vh_digit b then VDone t else VInvalid end).
Fixpoint skip_empty (f : nat) (x : bytes) : vres :=
  match f, x with
  | 0, _ | _, [] => VPartial
  | S f', b :: t => if byte_eqb b CR then match t with [] => VPartial | c :: t' => if byte_eqb c LF then skip_empty f' t' else VInvalid end else VDone x
  end.
Definition vh_header (x : bytes) : vres :=
  vbind (run_then vh_tchar COLON x) (fun y => vlit vcrlf (run_end vh_value (run_end vh_ows y))).
Fixpoint vh_headers (f max : nat) (x : bytes) : vres :=
  match f, x with
  | 0, _ | _, [] => VPartial
  | S f', b :: _ => if byte_eqb b CR then vlit vcrlf x else match max with 0 => VInvalid | S m => vbind (vh_header x) (vh_headers f' m) end
  end.
Definition vh_head (max : nat) (x : bytes) : vres :=
  vbind (skip_empty (S (length x)) x) (fun x1 => vbind (run_then vh_tchar SP x1) (fun x2 => vbind (run_then vh_target SP x2) (fun x3 =>
  vbind (vh_version x3) (fun x4 => vbind (vlit vcrlf x4) (fun x5 => vh_headers (S (length x)) max x5))))).

(** "GET / HTTP/1.1" and "Host: a", with lines that end in [e]. *)
Definition small_req (t e : bytes) : bytes :=
  [x47; x45; x54; x20] ++ t ++ [x20; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ e ++ [x48; x6f; x73; x74; x3a; x20; x61] ++ e ++ e.

(** Both accept the plain request, and find the same end of the head. *)
Theorem vh_common max : 1 <= max -> vh_head max (small_req [x2f] vcrlf) = VDone [] /\ exists r c, Req strict (small_req [x2f] vcrlf) r [] c.
Proof.
  intros M. destruct max as [|m]; [lia|]. split; [vm_compute; reflexivity|].
  destruct (spec strict (small_req [x2f] vcrlf)) as [r k c| |] eqn:Q; [|vm_compute in Q; discriminate Q..].
  exists r, c. pose proof (spec_accept _ _ _ _ _ Q) as H. vm_compute in Q. injection Q as _ <- _. exact H.
Qed.

(** Lines that end in LF alone: two different profiles accept and [strict]
    does not, so [req_unique] speaks of it; the grammar of verilith-http
    rejects it, so [theorem_request_unique] does not. *)
Theorem lf_not_vh : let x := small_req [x2f] [LF] in
  (forall max, vh_head max x = VInvalid) /\ (forall v, ~ Reads1 strict x v) /\
  exists p q u v, p <> q /\ p <> lenient /\ Reads1 p x u /\ Reads1 q x v.
Proof.
  cbn zeta. split; [intros max; reflexivity|]. split.
  - intros [r k] (c & H). apply spec_complete in H as (r' & c' & E & _). vm_compute in E. discriminate E.
  - pose (p := mkProfile true true false false false false false false false false false false false false false false false false false false false false false false).
    exists p, lenient.
    destruct (spec p (small_req [x2f] [LF])) as [r k c| |] eqn:Q; [|vm_compute in Q; discriminate Q..].
    destruct (spec lenient (small_req [x2f] [LF])) as [r' k' c'| |] eqn:Q'; [|vm_compute in Q'; discriminate Q'..].
    exists (r, k), (r', k'). split; [discriminate|]. split; [discriminate|].
    split; [exists c; exact (spec_accept _ _ _ _ _ Q)|exists c'; exact (spec_accept _ _ _ _ _ Q')].
Qed.

(** The target "a", in no form that RFC 9112 gives a target: verilith-http
    leaves the URI grammar to another layer and accepts the head; no
    profile accepts the request. *)
Theorem vh_not_rfc max : 1 <= max -> let x := small_req [x61] vcrlf in vh_head max x = VDone [] /\ forall p v, ~ Reads1 p x v.
Proof.
  intros M x. destruct max as [|m]; [lia|]. split; [vm_compute; reflexivity|].
  intros p v H. apply (proj1 req_top) in H as (c & H). apply spec_complete in H as (r' & c' & E & _). vm_compute in E. discriminate E.
Qed.

(** *** Why the family of verilith-http has no such form *)
(** Two of its recipients, on two Content-Length lines that differ: the
    first counts, or the last ([cl_pick] = 1, 2 in src/rfc.rs). *)
Definition cl_reads (last_wins : bool) (vs : list nat) (n : nat) : Prop :=
  match vs with [] => False | a :: t => n = if last_wins then last t a else a end.

Theorem cl_conflict : ~ Pair cl_reads eq /\ forall S : list nat -> nat -> Prop, (forall c y w, cl_reads c y w -> S y w) -> ~ Unamb eq S.
Proof. exact (conflict_no_top cl_reads eq [3; 5] false true 3 5 eq_refl eq_refl ltac:(discriminate)). Qed.
