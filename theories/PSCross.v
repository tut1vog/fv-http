(** * PS-IV-A (PS101–PS110): a common observation basis for HTTP/1.1,
      HTTP/2 and HTTP/3

    Protocol Security branch, phase PS-IV-A ([docs/ps-v11.md]).  Nothing
    here redefines a protocol: every reader is an existing one
    ([Exec.spec] for HTTP/1.1, [H2Msg.accept] for HTTP/2,
    [H3Msg.h3_accept] for HTTP/3), and every guarantee about them is an
    existing theorem ([Ambiguity.req_unique], [H2Msg.accept_profile_free],
    [H2Msg.accept_monotone], [H2Msg.accept_cl_consistent],
    [H3Msg.h3_accept_refines_h2], [DowngradeAgree.from_data_reads_one]),
    restated on one vocabulary so that the three protocols can be put in
    one matrix.

    - PS102 [pclass], [layer], [verdict], [guarantee]: five property
      classes, the evidence layers S1–S6 and the verdicts, including
      [VIncomparable] and [VUnrepresentable].  [CoAgree], [CrossAgree],
      [AllAcc], [NonEmpty], [Sub]: properties of a family of readers
      indexed by profiles.  [sub_coagree], [sub_allacc], [sub_nonempty]:
      a reader that accepts a subset inherits the universal properties
      and passes on its non-emptiness, in opposite directions.
    - PS103 [cobs_h1], [cobs_h2]: the common observation is
      [PSH1Chain.view] (method, target, content).  On HTTP/2 and HTTP/3
      the target is [:path]; an absolute-form HTTP/1.1 target is not
      the same bytes ([downgrade_cobs]).
    - PS104 [pos_h1], [close_h1], [sobs]: protocol-specific observations
      (the remaining bytes of the connection, the close flag, the stream
      id).
    - PS105 [h1_cobs_coagree], [h1_pos_coagree]: HTTP/1.1.
    - PS106 [h2_id_coagree], [h2_cobs_coagree], [h2_length],
      [h2_monotone]: HTTP/2.
    - PS107 [h3_sub_h2], [h3_id_coagree], [h3_length], [h3_monotone],
      [h3_h2_cross]: HTTP/3, through the HTTP/2 message layer.
      [downgrade_cobs]: the HTTP/1.1 reading of an HTTP/2 request
      translated at [BfClFromData].
    - PS108 [factor_expressible], [h1_boundary_unrep],
      [h2_stream_unrep], [h2_authority_unrep]: what the common
      observation can and cannot express.
    - PS109 [h1_get_ok], [h2_get_ok], [h3_get_ok], [common_instance],
      [h3_mp_ok_strict]: non-empty positive instances.
    - PS110 [h3_not_above_h2_delivery]: the same conforming profile on
      the same input, accepted by HTTP/2 and rejected by HTTP/3, so
      acceptance-set inclusion orders universal properties one way and
      delivery the other way; no protocol order is assumed.

    No axioms, no funext, no decidable equality on messages. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec SpRun H2Msg.
From FvHttp Require Exec Main Ambiguity H3Msg Downgrade H2Trans DowngradeAgree H2Frame
  PSRealize PFExpress PSH1Chain.
Import ListNotations.

(** ** PS102: property classes, evidence layers, verdicts *)

Inductive proto := PH1 | PH2 | PH3.

(** Length agreement, boundary integrity, identity uniqueness, semantic
    integrity, delivery. *)
Inductive pclass := CLength | CBoundary | CIdentity | CSemantic | CDelivery.

(** S1 specification message structure, S2 single-protocol message
    model, S3 connection/execution semantics, S4 multi-component
    composition, S5 implementation function model, S6 source refinement
    and deployment. *)
Inductive layer := S1 | S2 | S3 | S4 | S5 | S6.

Inductive verdict :=
| VProved (l : layer)
| VUnknown
| VOutOfScope
| VIncomparable
| VUnrepresentable.

(** [Guarantee(p, φ, A)]: protocol, property class, premises, conclusion,
    evidence layer.  [Holds] is the guarantee as a sufficient condition;
    it says nothing about necessity. *)
Record guarantee := mkGuarantee {
  g_proto : proto; g_class : pclass; g_premise : Prop; g_concl : Prop; g_layer : layer }.

Definition Holds (g : guarantee) : Prop := g_premise g -> g_concl g.

(** A family of readers: a profile, an input, and the message accepted. *)
Definition CoAgree {P I M O} (rd : P -> I -> option M) (o : M -> O) : Prop :=
  forall p1 p2 i m1 m2, rd p1 i = Some m1 -> rd p2 i = Some m2 -> o m1 = o m2.

Definition CrossAgree {P1 P2 I M1 M2 O} (rd1 : P1 -> I -> option M1) (rd2 : P2 -> I -> option M2)
    (o1 : M1 -> O) (o2 : M2 -> O) : Prop :=
  forall p1 p2 i m1 m2, rd1 p1 i = Some m1 -> rd2 p2 i = Some m2 -> o1 m1 = o2 m2.

Definition AllAcc {P I M} (rd : P -> I -> option M) (S : I -> M -> Prop) : Prop :=
  forall p i m, rd p i = Some m -> S i m.

Definition NonEmpty {P I M} (rd : P -> I -> option M) : Prop :=
  exists p i m, rd p i = Some m.

(** [rd'] accepts a subset of what [rd] accepts, with the same result. *)
Definition Sub {P I M} (rd' rd : P -> I -> option M) : Prop :=
  forall p i m, rd' p i = Some m -> rd p i = Some m.

Theorem coagree_map {P I M O O'} (rd : P -> I -> option M) (o : M -> O) (f : O -> O') :
  CoAgree rd o -> CoAgree rd (fun m => f (o m)).
Proof. intros H p1 p2 i m1 m2 A1 A2. rewrite (H p1 p2 i m1 m2 A1 A2). reflexivity. Qed.

Theorem sub_coagree {P I M O} (rd' rd : P -> I -> option M) (o : M -> O) :
  Sub rd' rd -> CoAgree rd o -> CoAgree rd' o.
Proof. intros S H p1 p2 i m1 m2 A1 A2. exact (H p1 p2 i m1 m2 (S _ _ _ A1) (S _ _ _ A2)). Qed.

Theorem sub_allacc {P I M} (rd' rd : P -> I -> option M) S :
  Sub rd' rd -> AllAcc rd S -> AllAcc rd' S.
Proof. intros Sb H p i m A. exact (H p i m (Sb _ _ _ A)). Qed.

Theorem sub_nonempty {P I M} (rd' rd : P -> I -> option M) :
  Sub rd' rd -> NonEmpty rd' -> NonEmpty rd.
Proof. intros Sb (p & i & m & A). exists p, i, m. exact (Sb _ _ _ A). Qed.

Theorem sub_cross {P I M O} (rd' rd : P -> I -> option M) (o : M -> O) :
  Sub rd' rd -> CoAgree rd o -> CrossAgree rd' rd o o.
Proof. intros Sb H p1 p2 i m1 m2 A1 A2. exact (H p1 p2 i m1 m2 (Sb _ _ _ A1) A2). Qed.

(** ** PS103, PS104: common and protocol-specific observations *)

(** HTTP/1.1: the request, the remaining bytes of the connection, the
    close flag. *)
Definition h1_msg : Type := (request * bytes * bool)%type.

Definition h1_read (p : Profile) (x : bytes) : option h1_msg :=
  match Exec.spec p x with
  | OAccept r rest c => Some (r, rest, c)
  | _ => None
  end.

Definition cobs_h1 (m : h1_msg) : PSH1Chain.view :=
  let '(r, _, _) := m in (req_method r, req_target r, req_body r).

Definition pos_h1 (m : h1_msg) : bytes := let '(_, rest, _) := m in rest.
Definition close_h1 (m : h1_msg) : bool := let '(_, _, c) := m in c.

(** HTTP/2 and HTTP/3 message layer: header section, DATA payloads,
    trailer section. *)
Definition h2_in : Type := (list field * list bytes * list field)%type.

Definition h2_read (p : mprofile) (i : h2_in) : option h2req :=
  let '(fs, data, tr) := i in accept p fs data tr.

Definition h3_read (p : mprofile) (i : h2_in) : option h2req :=
  let '(fs, data, tr) := i in H3Msg.h3_accept p fs data tr.

Definition cobs_h2 (q : h2req) : PSH1Chain.view := (q_method q, q_path q, q_body q).

(** A multiplexed message: stream id and request. *)
Definition sobs : Type := (nat * h2req)%type.

(** ** PS105: HTTP/1.1 *)

Lemma h1_read_req p x r rest c : h1_read p x = Some (r, rest, c) -> Req p x r rest c.
Proof.
  unfold h1_read. destruct (Exec.spec p x) eqn:E; try discriminate.
  intros H. injection H as <- <- <-. exact (Main.spec_accept p x _ _ _ E).
Qed.

Theorem h1_cobs_coagree : CoAgree h1_read cobs_h1.
Proof.
  intros p1 p2 x [[r1 rest1] c1] [[r2 rest2] c2] A1 A2.
  destruct (Ambiguity.req_unique p1 p2 x r1 rest1 c1 r2 rest2 c2
              (h1_read_req _ _ _ _ _ A1) (h1_read_req _ _ _ _ _ A2)) as [(Em & Et & _ & _ & Eb & _) _].
  cbn. rewrite Em, Et, Eb. reflexivity.
Qed.

Theorem h1_pos_coagree : CoAgree h1_read pos_h1.
Proof.
  intros p1 p2 x [[r1 rest1] c1] [[r2 rest2] c2] A1 A2.
  exact (proj2 (Ambiguity.req_unique p1 p2 x r1 rest1 c1 r2 rest2 c2
                  (h1_read_req _ _ _ _ _ A1) (h1_read_req _ _ _ _ _ A2))).
Qed.

(** ** PS106: HTTP/2 *)

Theorem h2_id_coagree : CoAgree h2_read (fun q => q).
Proof. intros p1 p2 [[fs d] tr] m1 m2. exact (accept_profile_free p1 p2 fs d tr m1 m2). Qed.

Theorem h2_cobs_coagree : CoAgree h2_read cobs_h2.
Proof. exact (coagree_map h2_read (fun q => q) cobs_h2 h2_id_coagree). Qed.

Theorem h2_length :
  AllAcc h2_read (fun i q => cl_consistent (q_fields q) (snd (fst i)) = true).
Proof. intros p [[fs d] tr] m. exact (accept_cl_consistent p fs d tr m). Qed.

Theorem h2_monotone p q : mp_le p q = true -> forall i m, h2_read q i = Some m -> h2_read p i = Some m.
Proof. intros L [[fs d] tr] m. exact (accept_monotone p q fs d tr m L). Qed.

(** ** PS107: HTTP/3 through the HTTP/2 message layer *)

Theorem h3_sub_h2 : Sub h3_read h2_read.
Proof. intros p [[fs d] tr] m. exact (H3Msg.h3_accept_refines_h2 p fs d tr m). Qed.

Theorem h3_id_coagree : CoAgree h3_read (fun q => q).
Proof. exact (sub_coagree h3_read h2_read _ h3_sub_h2 h2_id_coagree). Qed.

Theorem h3_length :
  AllAcc h3_read (fun i q => cl_consistent (q_fields q) (snd (fst i)) = true).
Proof. exact (sub_allacc h3_read h2_read _ h3_sub_h2 h2_length). Qed.

(** [H3Msg.h3_authority_ok] does not read the profile, so the HTTP/2
    order on profiles carries over. *)
Theorem h3_monotone p q : mp_le p q = true -> forall i m, h3_read q i = Some m -> h3_read p i = Some m.
Proof.
  intros L [[fs d] tr] m. cbn. unfold H3Msg.h3_accept.
  destruct (accept q fs d tr) as [r|] eqn:A; [|discriminate].
  rewrite (accept_monotone p q fs d tr r L A). exact (fun H => H).
Qed.

(** An HTTP/3 reader and an HTTP/2 reader, at any two profiles, that both
    accept the same message input produce the same request. *)
Theorem h3_h2_cross : CrossAgree h3_read h2_read (fun q => q) (fun q => q).
Proof. exact (sub_cross h3_read h2_read _ h3_sub_h2 h2_id_coagree). Qed.

(** The HTTP/1.1 reading of a request translated at [BfClFromData]: one
    request, the rest of the connection untouched, and the common
    observation with [H2Trans.target] in the target slot.  It equals the
    HTTP/2 observation exactly when the translation leaves [:path] as it
    is. *)
Theorem downgrade_cobs b t q y :
  H2Trans.tp_body t = Downgrade.BfClFromData -> DowngradeAgree.h1_ok t q = true ->
  exists m, h1_read b (H2Trans.serialize t q ++ y) = Some m /\ pos_h1 m = y /\
    cobs_h1 m = (q_method q, H2Trans.target t q, q_body q) /\
    (H2Trans.target t q = q_path q -> cobs_h1 m = cobs_h2 q).
Proof.
  intros Hb Hok. destruct (DowngradeAgree.from_data_reads_one b t q y Hb Hok) as (r & E & Em & Et & _ & _ & Eb & _).
  exists (r, y, negb (Spec.persistent 1 (DowngradeAgree.h1_fields t q))).
  unfold h1_read. rewrite E. split; [reflexivity|]. split; [reflexivity|].
  cbn in Em, Et, Eb |- *. rewrite <- Em, <- Et, <- Eb.
  split; [reflexivity|]. intros T. unfold cobs_h2. rewrite T. reflexivity.
Qed.

(** ** PS108: observation adequacy *)

(** A property of the common observation is exactly expressible on it,
    over any set of realizable behaviours. *)
Theorem factor_expressible {U B} (W : U -> Prop) (pi : U -> B) (S : B -> Prop) :
  PFExpress.Expressible (R := PSRealize.rsys W) (M := PSRealize.osys) pi (fun u => S (pi u)).
Proof.
  apply PSRealize.expressible_iff. intros u v _ _ E. rewrite E. reflexivity.
Qed.

Definition RealH1 (m : h1_msg) : Prop := exists p x, h1_read p x = Some m.
Definition RealH2 (q : h2req) : Prop := exists p i, h2_read p i = Some q.
(** PS-F25: [RealS] constrains only the message part; any stream id is
    paired with any acceptable message.  Connection-level realizability
    of the pair is an obligation of PS-IV-C. *)
Definition RealS (u : sobs) : Prop := RealH2 (snd u).

Definition h1_get : bytes := H2Frame.h1_request ++ [x0d; x0a].
Definition v_get : PSH1Chain.view := ([x47; x45; x54], [x2f], []).

(** The connection position is not a function of the common
    observation: the same request, followed by nothing or by one more
    byte. *)
Theorem h1_boundary_unrep :
  PSRealize.UnrepW RealH1 cobs_h1 (fun m => pos_h1 m = []) /\
  ~ PFExpress.Expressible (R := PSRealize.rsys RealH1) (M := PSRealize.osys) cobs_h1 (fun m => pos_h1 m = []).
Proof.
  assert (U : PSRealize.UnrepW RealH1 cobs_h1 (fun m => pos_h1 m = [])).
  { destruct (h1_read Spec.strict h1_get) as [m1|] eqn:E1; [|vm_compute in E1; discriminate].
    destruct (h1_read Spec.strict (h1_get ++ [x41])) as [m2|] eqn:E2; [|vm_compute in E2; discriminate].
    exists m1, m2. split; [exists Spec.strict, h1_get; exact E1|].
    split; [exists Spec.strict, (h1_get ++ [x41]); exact E2|].
    vm_compute in E1, E2. injection E1 as <-. injection E2 as <-.
    split; [reflexivity|]. split; [reflexivity|]. discriminate. }
  split; [exact U|]. exact (PSRealize.unrepw_not_expressible RealH1 cobs_h1 _ U).
Qed.

(** The stream id is not a function of the message: the same request on
    streams 1 and 3. *)
Theorem h2_stream_unrep :
  PSRealize.UnrepW RealS (fun u => cobs_h2 (snd u)) (fun u => fst u = 1) /\
  ~ PFExpress.Expressible (R := PSRealize.rsys RealS) (M := PSRealize.osys)
      (fun u => cobs_h2 (snd u)) (fun u => fst u = 1).
Proof.
  assert (U : PSRealize.UnrepW RealS (fun u => cobs_h2 (snd u)) (fun u => fst u = 1)).
  { destruct (h2_read p_strict (fl_get, [], [])) as [q|] eqn:E; [|vm_compute in E; discriminate].
    exists (1, q), (3, q). split; [exists p_strict, (fl_get, [], []); exact E|].
    split; [exists p_strict, (fl_get, [], []); exact E|].
    split; [reflexivity|]. split; [reflexivity|]. discriminate. }
  split; [exact U|]. exact (PSRealize.unrepw_not_expressible RealS _ _ U).
Qed.

Definition fl_get_b : list field :=
  [(pname PkMethod, [x47; x45; x54]); (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f]); (pname PkAuthority, [x62])].

(** [:authority] is not in the common observation. *)
Theorem h2_authority_unrep :
  PSRealize.UnrepW RealH2 cobs_h2 (fun q => q_authority q = Some [x61]) /\
  ~ PFExpress.Expressible (R := PSRealize.rsys RealH2) (M := PSRealize.osys)
      cobs_h2 (fun q => q_authority q = Some [x61]).
Proof.
  assert (U : PSRealize.UnrepW RealH2 cobs_h2 (fun q => q_authority q = Some [x61])).
  { destruct (h2_read p_strict (fl_get, [], [])) as [q1|] eqn:E1; [|vm_compute in E1; discriminate].
    destruct (h2_read p_strict (fl_get_b, [], [])) as [q2|] eqn:E2; [|vm_compute in E2; discriminate].
    exists q1, q2. split; [exists p_strict, (fl_get, [], []); exact E1|].
    split; [exists p_strict, (fl_get_b, [], []); exact E2|].
    vm_compute in E1, E2. injection E1 as <-. injection E2 as <-.
    split; [reflexivity|]. split; [reflexivity|]. discriminate. }
  split; [exact U|]. exact (PSRealize.unrepw_not_expressible RealH2 cobs_h2 _ U).
Qed.

(** ** PS109: non-empty positive instances *)

Theorem h3_mp_ok_strict : H3Msg.h3_mp_ok p_strict = true.
Proof. vm_compute. reflexivity. Qed.

Theorem h1_get_ok :
  exists m, h1_read Spec.strict h1_get = Some m /\ cobs_h1 m = v_get /\ pos_h1 m = [].
Proof.
  destruct (h1_read Spec.strict h1_get) as [m|] eqn:E; [|vm_compute in E; discriminate].
  exists m. split; [reflexivity|]. vm_compute in E. injection E as <-. split; reflexivity.
Qed.

Theorem h2_get_ok : exists q, h2_read p_strict (fl_get, [], []) = Some q /\ cobs_h2 q = v_get.
Proof.
  destruct (h2_read p_strict (fl_get, [], [])) as [q|] eqn:E; [|vm_compute in E; discriminate].
  exists q. split; [reflexivity|]. vm_compute in E. injection E as <-. reflexivity.
Qed.

Theorem h3_get_ok : exists q, h3_read p_strict (fl_get, [], []) = Some q /\ cobs_h2 q = v_get.
Proof.
  destruct (h3_read p_strict (fl_get, [], [])) as [q|] eqn:E; [|vm_compute in E; discriminate].
  exists q. split; [reflexivity|]. vm_compute in E. injection E as <-. reflexivity.
Qed.

(** The three readers are non-empty, and on these inputs they agree on
    the common observation.  This is one instance, not a translation
    theorem: the inputs are chosen, not derived from each other. *)
Theorem common_instance :
  NonEmpty h1_read /\ NonEmpty h2_read /\ NonEmpty h3_read /\
  exists m q3 q2, h1_read Spec.strict h1_get = Some m /\
    h2_read p_strict (fl_get, [], []) = Some q2 /\ h3_read p_strict (fl_get, [], []) = Some q3 /\
    cobs_h1 m = cobs_h2 q2 /\ cobs_h2 q2 = cobs_h2 q3.
Proof.
  destruct h1_get_ok as (m & E1 & C1 & _). destruct h2_get_ok as (q2 & E2 & C2).
  destruct h3_get_ok as (q3 & E3 & C3).
  split; [exists Spec.strict, h1_get, m; exact E1|].
  split; [exists p_strict, (fl_get, [], []), q2; exact E2|].
  split; [exists p_strict, (fl_get, [], []), q3; exact E3|].
  exists m, q3, q2. repeat split; try assumption; congruence.
Qed.

(** ** PS110: no protocol order *)

Definition fl_port : list field :=
  [(pname PkMethod, [x47; x45; x54]); (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f]); (pname PkAuthority, [x61; x3a; x38; x30]); (host_name, [x61])].

(** At one HTTP/3-conforming profile, HTTP/2 accepts ":authority a:80,
    host a" (equal after scheme-based normalization) and HTTP/3 rejects
    it (byte equality).  With [h3_sub_h2], universal message properties
    pass from HTTP/2 to HTTP/3, and delivery on a given input passes the
    other way only. *)
Theorem h3_not_above_h2_delivery :
  H3Msg.h3_mp_ok p_strict = true /\
  (exists q, h2_read p_strict (fl_port, [], []) = Some q) /\
  h3_read p_strict (fl_port, [], []) = None.
Proof.
  split; [exact h3_mp_ok_strict|]. split; [|vm_compute; reflexivity].
  destruct (h2_read p_strict (fl_port, [], [])) as [q|] eqn:E; [exists q; reflexivity|].
  vm_compute in E. discriminate.
Qed.
