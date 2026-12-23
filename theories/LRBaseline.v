(** * LR-II-B: agreement with a fixed baseline and agreement of any two
    (docs/lr-v3.md)

    Two shapes of theorem about a family of recipients:
    - [Base S]: whatever the baseline [S] accepts, each recipient reads as
      [S] does, or does not accept (verilith-http's [theorem_request_unique]);
    - [Pair]: any two recipients that accept agree ([Ambiguity.req_unique]).

    - LR25.  [two_base], [base_pair]: each follows from the other under
      stated sufficient conditions.  A counterexample per condition shows
      that the rule fails without it, not that every instance needs it:
      [cover_not_needed].  [euclid_exact]: which relations "agree" carry the
      rule for every family.
      [two_split]: for a baseline in the family, [Pair] is [Base] plus
      agreement where the baseline does not accept.  [two_top]: where one
      recipient reads all that the others read, [Pair] says only that this
      one is unambiguous.  [silent]: [Base] says nothing off the baseline.
      Nothing asks that the two recipients differ, so [Pair] includes that
      each has one reading up to [E] ([two_distinct]).
    - LR23, LR25.  [req_top]: [req_unique] says that [lenient], the greatest
      profile, gives one reading per input up to [same1].  This is not
      unambiguity in the sense of one parse tree: [same1] ignores the number
      of SP an obs-fold became and the close flag ([same1_not_eq],
      [close_free]).  [lenient] takes whitespace before a field colon, which
      a server must reject; [req_top_rfc] is the same statement for the
      profiles that do not, with [lenient_req] on top.
    - LR26.  [req_framing]: two profiles that accept also agree on the end of
      the head and on the projection [framing_of].  [framing_faithful]: what
      that projection says of the body, for methods other than CONNECT.
    - LR24.  [vh_head], a transcription of the head grammar of verilith-http
      0.1.0: neither it nor the profiles accept all that the other does
      ([lf_not_vh], [vh_not_rfc]).

    The definitions of TD-alpha are used as they are. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono SpRun Complete Main Ambiguity.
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
  Theorem two_base (S : X -> V -> Prop) : (forall a b c, E a b -> E b c -> E a c) ->
    (forall x u, S x u -> exists c w, R c x w /\ E u w) -> Pair -> Base S.
  Proof. intros T I P x p u v Su Rv. destruct (I x u Su) as (c & w & Rw & Euw). exact (T _ _ _ Euw (P x c p w v Rw Rv)). Qed.

  Corollary two_base_in c : Pair -> Base (R c).
  Proof. intros P x p u v. apply P. Qed.

  (** From a baseline to any two: it accepts whatever two of them accept,
      and two readings that agree with one of its readings agree.  The two
      recipients may be the same, so this says that it accepts whatever one
      of them accepts ([cover_one]). *)
  Definition Euclid := forall s u v, E s u -> E s v -> E u v.

  Lemma sym_trans_euclid : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) -> Euclid.
  Proof. intros Y T s u v A B. exact (T _ _ _ (Y _ _ A) B). Qed.

  Theorem base_pair_euclid (S : X -> V -> Prop) : Euclid ->
    (forall x p q u v, R p x u -> R q x v -> exists s, S x s) -> Base S -> Pair.
  Proof. intros H I B x p q u v Ru Rv. destruct (I x p q u v Ru Rv) as (s & Ss). exact (H _ _ _ (B x p s u Ss Ru) (B x q s v Ss Rv)). Qed.

  Lemma cover_one (S : X -> V -> Prop) :
    (forall x p q u v, R p x u -> R q x v -> exists s, S x s) <-> (forall x p u, R p x u -> exists s, S x s).
  Proof. split; [intros H x p u Ru; exact (H x p p u u Ru Ru)|intros H x p q u v Ru _; exact (H x p u Ru)]. Qed.

  Theorem base_pair (S : X -> V -> Prop) : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) ->
    (forall x p q u v, R p x u -> R q x v -> exists s, S x s) -> Base S -> Pair.
  Proof. intros Y T. exact (base_pair_euclid S (sym_trans_euclid Y T)). Qed.

  (** Two different recipients, and each with itself. *)
  Theorem two_distinct : (forall p q : C, p = q \/ p <> q) ->
    (Pair <-> (forall x p q u v, p <> q -> R p x u -> R q x v -> E u v) /\ forall p, Unamb (R p)).
  Proof.
    intros D. split.
    - intros P. split; [intros x p q u v _; apply P|intros p x u v; apply P].
    - intros (A & B) x p q u v Ru Rv. destruct (D p q) as [<-|N]; [exact (B p x u v Ru Rv)|exact (A x p q u v N Ru Rv)].
  Qed.

  Theorem base_gate (S : X -> V -> Prop) : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) -> Base S -> Gate S.
  Proof. intros Y T B x s p q u v Ss Ru Rv. exact (T _ _ _ (Y _ _ (B x p s u Ss Ru)) (B x q s v Ss Rv)). Qed.

  Theorem gate_base c : Gate (R c) -> Base (R c).
  Proof. intros G x p u v Ru Rv. exact (G x u c p u v Ru Ru Rv). Qed.

  (** What [Pair] says beyond [Base], for a baseline in the family. *)
  Theorem two_split c : (forall a b, E a b -> E b a) -> (forall a b c, E a b -> E b c -> E a c) ->
    (forall x, (exists s, R c x s) \/ ~ exists s, R c x s) ->
    (Pair <-> Base (R c) /\ forall x, (~ exists s, R c x s) -> forall p q u v, R p x u -> R q x v -> E u v).
  Proof.
    intros Y T D. split.
    - intros P. split; [exact (two_base_in c P)|]. intros x _ p q u v. apply P.
    - intros (B & O) x p q u v Ru Rv. destruct (D x) as [(s & Rs)|N]; [|exact (O x N p q u v Ru Rv)].
      exact (base_gate (R c) Y T B x s p q u v Rs Ru Rv).
  Qed.

  (** One recipient reads all that the others read: [Pair], [Base] at that
      recipient and its unambiguity are one statement.  Nothing is asked of [E]. *)
  Theorem two_top t : (forall c x v, R c x v -> R t x v) -> (Pair <-> Unamb (R t)) /\ (Pair <-> Base (R t)).
  Proof.
    intros M. split; split.
    - intros P x u v. apply P.
    - intros U x p q u v Ru Rv. exact (U x u v (M _ _ _ Ru) (M _ _ _ Rv)).
    - exact (two_base_in t).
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

(** The relations for which the rule holds whatever the family and the
    baseline that covers it. *)
Theorem euclid_exact {V} (E : V -> V -> Prop) : Euclid E <->
  forall (C X : Type) (R : C -> X -> V -> Prop) (S : X -> V -> Prop),
    (forall x p q u v, R p x u -> R q x v -> exists s, S x s) -> Base R E S -> Pair R E.
Proof.
  split; [intros H C X R S; exact (base_pair_euclid R E S H)|].
  intros H s u v A B.
  apply (H bool unit (fun c _ w => w = if c then u else v) (fun _ w => w = s)) with (x := tt) (p := true) (q := false); eauto.
  intros x [] a w -> ->; assumption.
Qed.

(** Weaker than symmetric and transitive: neither holds here. *)
Theorem euclid_weaker : let E := fun a b : nat => b = 1 in
  Euclid E /\ ~ (forall a b, E a b -> E b a).
Proof. cbn zeta. split; [intros s u v _ H; exact H|]. intros H. discriminate (H 0 1 eq_refl). Qed.

(** *** The rule fails without each condition *)
(** This does not make the conditions necessary: here the baseline accepts
    nothing, a recipient accepts, and both statements hold. *)
Theorem cover_not_needed : let R := fun (_ x w : unit) => True in let S := fun x w : unit => False in
  Base R eq S /\ Pair R eq /\ ~ forall x p q u v, R p x u -> R q x v -> exists s, S x s.
Proof.
  cbn zeta. split; [intros x p u v []|]. split; [intros x p q [] [] _ _; reflexivity|].
  intros H. destruct (H tt tt tt tt tt I I) as (_ & []).
Qed.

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
Theorem two_not_base : exists (R : unit -> unit -> bool -> Prop) S, Pair R eq /\ Unamb eq S /\ ~ Base R eq S.
Proof.
  exists (fun _ _ w => w = true), (fun _ w => w = false). split; [intros x p q u v -> ->; reflexivity|]. split; [intros x u v -> ->; reflexivity|].
  intros B. discriminate (B tt tt false true eq_refl eq_refl).
Qed.

(** *** Strength of the conclusion *)
Theorem two_weaken {C X V} (R : C -> X -> V -> Prop) (E E' : V -> V -> Prop) : (forall u v, E u v -> E' u v) -> Pair R E -> Pair R E'.
Proof. intros H P x p q u v Ru Rv. exact (H _ _ (P x p q u v Ru Rv)). Qed.

(** Agreement on one component says nothing of the other. *)
Theorem part_not_whole : let R := fun (c : bool) (_ : unit) w => w = (0, c) in
  Pair R (fun u v => fst u = fst v) /\ ~ Pair R (fun u v => snd u = snd v).
Proof. cbn zeta. split; [intros x p q u v -> ->; reflexivity|]. intros P. discriminate (P tt true false _ _ eq_refl eq_refl). Qed.

(** ** The profiles *)
Definition Reads1 (p : Profile) (x : bytes) (v : request * bytes) : Prop := exists c, Req p x (fst v) (snd v) c.
Definition same1 (u v : request * bytes) : Prop := req_sim (fst u) (fst v) /\ snd u = snd v.

(** [req_unique] is [Pair]; as [lenient] reads all that the others read, it
    says that [lenient] gives one reading up to [same1].  [lenient] is the
    greatest profile of the proof, not a server that RFC 9112 allows. *)
Theorem req_top : (forall p x v, Reads1 p x v -> Reads1 lenient x v) /\ (Pair Reads1 same1 <-> Unamb same1 (Reads1 lenient)) /\ Pair Reads1 same1.
Proof.
  assert (M : forall p x v, Reads1 p x v -> Reads1 lenient x v) by (intros p x v (c & H); exists c; exact (Req_mono p lenient (profile_le_lenient p) _ _ _ _ H)).
  split; [exact M|]. split; [exact (proj1 (two_top Reads1 same1 lenient M))|].
  intros x p q u v (c & Hu) (d & Hv). exact (req_unique p q x _ _ _ _ _ _ Hu Hv).
Qed.

(** The profiles for requests, those that do not take whitespace before a
    field colon (RFC 9112, section 5.1), have a greatest element of their own. *)
Definition ReqProfile := { p : Profile | ws_colon p = false }.
Definition top_req : ReqProfile := exist _ lenient_req eq_refl.
Definition ReadsR (p : ReqProfile) : bytes -> request * bytes -> Prop := Reads1 (proj1_sig p).

Theorem req_top_rfc : (forall p x v, ReadsR p x v -> ReadsR top_req x v) /\ (Pair ReadsR same1 <-> Unamb same1 (Reads1 lenient_req)) /\ Pair ReadsR same1.
Proof.
  assert (M : forall p x v, ReadsR p x v -> ReadsR top_req x v).
  { intros (p & W) x v (c & H). exists c. exact (Req_mono p lenient_req (profile_le_lenient_req p W) _ _ _ _ H). }
  split; [exact M|]. split; [exact (proj1 (two_top ReadsR same1 top_req M))|].
  intros x (p & Wp) (q & Wq) u v. exact (proj2 (proj2 req_top) x p q u v).
Qed.

(** What [same1] leaves out.  The close flag: it may always be set, and the
    same input is read with and without it. *)
Theorem close_free : (forall p x r k c, Req p x r k c -> Req p x r k true) /\
  exists x r, Req strict x r [] true /\ Req strict x r [] false.
Proof.
  assert (A : forall p x r k c, Req p x r k c -> Req p x r k true).
  { intros p x r k c H. inversion H; subst. econstructor; eauto. discriminate. }
  split; [exact A|].
  set (x := [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x31; CR; LF; x48; x6f; x73; x74; x3a; x20; x61; CR; LF; CR; LF]).
  destruct (spec strict x) as [r k c| |] eqn:Q; [|vm_compute in Q; discriminate Q..].
  exists x, r. pose proof (spec_accept _ _ _ _ _ Q) as H. vm_compute in Q. injection Q as _ <- <-. split; [exact (A _ _ _ _ _ H)|exact H].
Qed.

(** Nor is it equality of requests: one profile reads this input, whose last
    field is folded, with one SP and with two. *)
Theorem same1_not_eq : exists p x u v, ws_colon p = false /\ Reads1 p x u /\ Reads1 p x v /\ same1 u v /\ u <> v.
Proof.
  set (x := [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x31; CR; LF; x48; x6f; x73; x74; x3a; x20; x61; CR; LF; x41; x3a; x62; CR; LF; x20; x63; CR; LF; CR; LF]).
  set (r := fun n => (mkRequest [x47; x45; x54] [x2f] (1, 1) [([x48; x6f; x73; x74], [x61]); ([x41], [x62] ++ repeat SP (S n) ++ [x63])] [] [], @nil byte)).
  assert (H : forall n, n <= 1 -> Reads1 lenient_req x (r n)).
  { intros n L. exists true. apply (R_intro lenient_req x [x47; x45; x54] [x2f] 1 1 _ [] [] [] [] false true); try reflexivity.
    - apply (H_start _ x [x47; x45; x54; x20; x2f; x20; x48; x54; x54; x50; x2f; x31; x2e; x31] (skipn 16 x)); [reflexivity| |].
      + apply (RL_strict _ [x47; x45; x54] [x2f] [x48; x54; x54; x50; x2f; x31; x2e; x31]); apply matchb_spec; vm_compute; reflexivity.
      + apply (F_field _ _ _ _ _ (skipn 25 x) [x48; x6f; x73; x74] [x20; x61] []); [reflexivity|apply matchb_spec; vm_compute; reflexivity|reflexivity|].
        apply (F_field _ _ _ _ _ (skipn 30 x) [x41] [x62] [([x48; x6f; x73; x74], [x61])]); [reflexivity|apply matchb_spec; vm_compute; reflexivity|vm_compute; reflexivity|].
        apply (F_obs_fold _ _ _ _ (skipn 34 x) [x41] [x62] x20 [x63] n); [reflexivity..|].
        apply F_end; [reflexivity|]. destruct n as [|[|n]]; [vm_compute; reflexivity..|lia].
    - apply B_none; reflexivity.
    - discriminate. }
  exists lenient_req, x, (r 0), (r 1). split; [reflexivity|]. split; [apply H; lia|]. split; [apply H; lia|]. split; [|discriminate].
  destruct (H 0) as (c & A); [lia|]. destruct (H 1) as (d & B); [lia|]. exact (req_unique _ _ _ _ _ _ _ _ _ A B).
Qed.

(** ** The end of the head and the framing *)
Lemma head_unique p q x rl1 fs1 x1 rl2 fs2 x2 : Head p x rl1 fs1 x1 -> Head q x rl2 fs2 x2 -> rl1 = rl2 /\ fs_sim fs1 fs2 /\ x1 = x2.
Proof.
  intros H1 H2. apply (Head_mono p lenient (profile_le_lenient p)) in H1. apply (Head_mono q lenient (profile_le_lenient q)) in H2.
  destruct (head_loop_complete lenient _ _ _ _ H1 (S (length x))) as (f1 & E1 & S1); [lia|].
  destruct (head_loop_complete lenient _ _ _ _ H2 (S (length x))) as (f2 & E2 & S2); [lia|].
  rewrite E1 in E2. injection E2 as <- <- <-. split; [reflexivity|]. split; [exact (fs_sim_trans _ _ _ S1 (fs_sim_sym _ _ S2))|reflexivity].
Qed.

(** After verilith-http's [Reading], which holds where the head ends and the
    framing: [None] where there is a Transfer-Encoding field, else the
    length of the body.  A projection defined here; that it means what the
    other project's framing means is not proved. *)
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

(** For a method other than CONNECT, [None] is a body read by the chunked
    grammar and [Some n] one of the [n] bytes that Content-Length gives, or
    no body and neither field.  For CONNECT there is no body, whatever the
    two fields are, and the projection does not tell. *)
Theorem framing_faithful p x r k c : Req p x r k c ->
  if bytes_eqb (req_method r) s_CONNECT then req_body r = [] else
  exists rl fs x1, Head p x rl fs x1 /\ fs = req_fields r /\
  match framing_of r with
  | None => Chunked p x1 (req_body r) (req_trailers r) k
  | Some n => x1 = req_body r ++ k /\ length (req_body r) = n /\ req_trailers r = [] /\
      ((field_values s_content_length fs = [] /\ n = 0) \/
       (cl_elems (field_values s_content_length fs) <> [] /\ Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs))))
  end.
Proof.
  intros H. inversion H as [x0 m t maj minor fs x1 body tr x' forced c0 Hh Hm Ht Ho Hc Hb Hl]; subst. unfold framing_of.
  cbn [req_method req_body req_fields req_trailers]. unfold ReqBody in Hb.
  destruct (bytes_eqb m s_CONNECT); [apply Hb|]. do 3 eexists. split; [exact Hh|]. split; [reflexivity|].
  inversion Hb as [? ? ? ? N _ _ _ _ _ _ _ _ Ch|? n ? ? T N _ F _ E L|? T L]; subst.
  - destruct (field_values s_transfer_encoding fs); [destruct (N eq_refl)|exact Ch].
  - rewrite T. repeat split. right. split; assumption.
  - rewrite T. repeat split. left. split; [exact L|reflexivity].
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

(** Lines that end in LF alone: two different profiles for requests
    accept and [strict] does not, so [req_unique] speaks of it; the grammar of verilith-http
    rejects it, so [theorem_request_unique] does not. *)
Theorem lf_not_vh : let x := small_req [x2f] [LF] in
  (forall max, vh_head max x = VInvalid) /\ (forall v, ~ Reads1 strict x v) /\
  exists p q u v, p <> q /\ ws_colon p = false /\ ws_colon q = false /\ Reads1 p x u /\ Reads1 q x v.
Proof.
  cbn zeta. split; [intros max; reflexivity|]. split.
  - intros [r k] (c & H). apply spec_complete in H as (r' & c' & E & _). vm_compute in E. discriminate E.
  - pose (p := mkProfile true true false false false false false false false false false false false false false false false false false false false false false false).
    exists p, lenient_req.
    destruct (spec p (small_req [x2f] [LF])) as [r k c| |] eqn:Q; [|vm_compute in Q; discriminate Q..].
    destruct (spec lenient_req (small_req [x2f] [LF])) as [r' k' c'| |] eqn:Q'; [|vm_compute in Q'; discriminate Q'..].
    exists (r, k), (r', k'). split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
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
