(** * PS-IV-B (PS111–PS120): framing and length determinacy across
      HTTP/1.1, HTTP/2 and HTTP/3

    Protocol Security branch, phase PS-IV-B ([docs/ps-v12.md]).  The
    vocabulary is [PSCross] ([CoAgree], [Sub]); the frame decoders are
    the existing ones ([H2Wire.frames], [H2Wire.glue], [H2Wire.front],
    [H2Frame.scan], [H3Frame.h3_run], [H3Wire.h3_front], [H3Msg.h3_read]).

    A deterministic function agrees with itself ([const_coagree]); that
    is not a protocol property.  What each statement below varies is
    named in its reader's parameter: the HTTP/2 frame-size limit and
    padding verification, the HTTP/2 SETTINGS_MAX_FRAME_SIZE of the
    frame scan, the HTTP/3 role, stream kind and end-of-stream flag, the
    HTTP/3 rejected frame types, the message profile.  The fixed state is
    named in the input: the HTTP/2 continuation state, the HTTP/3
    end-of-stream flag of the whole-stream reader, the field-section
    decoder.

    - PS112 [OnlyRejects], [only_rejects_coagree]: a family whose every
      member accepts only what one fixed function produces agrees on
      co-acceptance.  This is the HTTP/2 and HTTP/3 frame-layer shape.
      HTTP/1.1 is different: its profiles change the reading, and every
      reading is one of the relational [lenient] reader
      ([h1_below_lenient]); agreement there is [Ambiguity.req_unique].
    - PS113, PS118 [h2_frames_consumed], [h2_frames_declared],
      [h3_frames_consumed]: consumed bytes against frame lengths.
    - PS114 [h1_rest_coagree]: the HTTP/1.1 boundary.
    - PS115 [h2_frames_only_rejects], [h2_frames_coagree],
      [h2_units_coagree], [h2_stream_coagree], [h2_scan_coagree].
    - PS116 [h3_scan_end_free], [h3_frames_only_rejects],
      [h3_frames_coagree].
    - PS117 [h2_full_coagree], [h3_full_coagree]: frame layer composed
      with the message layer, for a fixed field-section decoder.
    - PS119 [h2_demo_ok], [h3_demo_ok]: non-empty instances.

    No axioms, no funext. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Msg.
From FvHttp Require H2Wire H2Frame H3Wire H3Frame H3Msg Ambiguity Mono Exec Main PSCross.
Import ListNotations.

(** ** PS112: determinacy notions *)

(** A single function, presented as a family over any parameter set,
    agrees with itself.  Stated to show that [CoAgree] carries content
    only when the parameter changes the reading. *)
Theorem const_coagree {P I M} (d : I -> option M) :
  PSCross.CoAgree (fun (_ : P) => d) (fun m => m).
Proof. intros p1 p2 i m1 m2 A1 A2. rewrite A1 in A2. injection A2 as ->. reflexivity. Qed.

(** Every member of the family accepts only what [base] produces. *)
Definition OnlyRejects {P I M} (rd : P -> I -> option M) (base : I -> option M) : Prop :=
  forall p i m, rd p i = Some m -> base i = Some m.

Theorem only_rejects_coagree {P I M} (rd : P -> I -> option M) base :
  OnlyRejects rd base -> PSCross.CoAgree rd (fun m => m).
Proof.
  intros H p1 p2 i m1 m2 A1 A2. pose proof (H _ _ _ A1) as B1. pose proof (H _ _ _ A2) as B2.
  rewrite B1 in B2. injection B2 as ->. reflexivity.
Qed.

(** HTTP/1.1: every profile's reading is a reading of [lenient], with
    the same request, remaining bytes and close flag.  [lenient] is a
    relation, not a function; that it is unique up to [req_sim] is the
    content of [Ambiguity.req_unique]. *)
Theorem h1_below_lenient p x r rest c :
  PSCross.h1_read p x = Some (r, rest, c) -> Req lenient x r rest c.
Proof.
  intros H. apply (Mono.Req_mono p lenient (Mono.profile_le_lenient p)).
  exact (PSCross.h1_read_req p x r rest c H).
Qed.

(** ** PS114: HTTP/1.1 consumed boundary *)

(** Two profiles that both accept leave the same bytes on the
    connection; with the input fixed, the consumed part is the same
    length. *)
Theorem h1_rest_coagree p1 p2 x m1 m2 :
  PSCross.h1_read p1 x = Some m1 -> PSCross.h1_read p2 x = Some m2 ->
  PSCross.pos_h1 m1 = PSCross.pos_h1 m2 /\
  length x - length (PSCross.pos_h1 m1) = length x - length (PSCross.pos_h1 m2).
Proof.
  intros A1 A2. pose proof (PSCross.h1_pos_coagree p1 p2 x m1 m2 A1 A2) as E.
  split; [exact E|]. rewrite E. reflexivity.
Qed.

(** ** PS115: HTTP/2 frame layer *)

Definition h2_frames_read (ok : nat -> bool) (x : bytes) : option (list H2Wire.frame) :=
  match H2Wire.frames ok x with H2Wire.WOk fs => Some fs | _ => None end.

Theorem h2_frames_only_rejects :
  OnlyRejects h2_frames_read (h2_frames_read H2Wire.no_limit).
Proof.
  intros ok x fs. unfold h2_frames_read.
  destruct (H2Wire.frames ok x) as [g| |] eqn:F; try discriminate.
  intros H. injection H as <-. rewrite (H2Wire.frames_no_limit ok x g F). reflexivity.
Qed.

Theorem h2_frames_coagree : PSCross.CoAgree h2_frames_read (fun fs => fs).
Proof. exact (only_rejects_coagree _ _ h2_frames_only_rejects). Qed.

(** Frame-size limit and padding verification together: the decoded
    unit sequence of the connection. *)
Definition h2_units_read (pv : (nat -> bool) * bool) (x : bytes) : option (list H2Wire.unit_) :=
  match H2Wire.frames (fst pv) x with
  | H2Wire.WOk fs => match H2Wire.glue (snd pv) fs with H2Wire.GOk us => Some us | _ => None end
  | _ => None
  end.

Theorem h2_units_coagree : PSCross.CoAgree h2_units_read (fun us => us).
Proof.
  intros [o1 v1] [o2 v2] x u1 u2. unfold h2_units_read; cbn [fst snd].
  destruct (H2Wire.frames o1 x) as [f1| |] eqn:F1; try discriminate.
  destruct (H2Wire.glue v1 f1) as [g1| |] eqn:G1; try discriminate. intros H1. injection H1 as <-.
  destruct (H2Wire.frames o2 x) as [f2| |] eqn:F2; try discriminate.
  destruct (H2Wire.glue v2 f2) as [g2| |] eqn:G2; try discriminate. intros H2. injection H2 as <-.
  exact (H2Wire.units_profile_free o1 o2 v1 v2 x f1 f2 g1 g2 F1 G1 F2 G2).
Qed.

(** One stream's message, the stream id part of the input. *)
Definition h2_stream_read (pv : (nat -> bool) * bool) (i : nat * bytes) : option H2Wire.h2msg :=
  match H2Wire.front (fst pv) (snd pv) (fst i) (snd i) with H2Wire.AOk m => Some m | _ => None end.

Theorem h2_stream_coagree : PSCross.CoAgree h2_stream_read (fun m => m).
Proof.
  intros [o1 v1] [o2 v2] [sid x] m1 m2. unfold h2_stream_read, H2Wire.front; cbn [fst snd].
  destruct (H2Wire.frames o1 x) as [f1| |] eqn:F1; try discriminate.
  destruct (H2Wire.glue v1 f1) as [g1| |] eqn:G1; try discriminate.
  destruct (H2Wire.assemble sid g1) eqn:A1; try discriminate. intros H1. injection H1 as <-.
  destruct (H2Wire.frames o2 x) as [f2| |] eqn:F2; try discriminate.
  destruct (H2Wire.glue v2 f2) as [g2| |] eqn:G2; try discriminate.
  destruct (H2Wire.assemble sid g2) eqn:A2; try discriminate. intros H2. injection H2 as <-.
  exact (H2Wire.assemble_profile_free o1 o2 v1 v2 x sid f1 f2 g1 g2 m m0 F1 G1 A1 F2 G2 A2).
Qed.

(** The frame scan of [H2Frame] with SETTINGS_MAX_FRAME_SIZE as the
    parameter and the continuation state fixed in the input; a clean
    scan (no stream error, no connection error). *)
Definition h2_scan_read (max : nat) (i : H2Frame.cont_state * list H2Wire.frame) : option (list H2Wire.frame) :=
  match H2Frame.scan max (fst i) (snd i) with
  | (a, [], None) => Some a
  | _ => None
  end.

Lemma h2_scan_read_iff max i a : h2_scan_read max i = Some a <-> H2Frame.scan max (fst i) (snd i) = (a, [], None).
Proof.
  unfold h2_scan_read. destruct (H2Frame.scan max (fst i) (snd i)) as [[a' se] err].
  destruct se, err; split; intros H; try discriminate; try (injection H as <-; reflexivity).
  all: injection H; intros; subst; reflexivity.
Qed.

Theorem h2_scan_coagree : PSCross.CoAgree h2_scan_read (fun a => a).
Proof.
  intros m1 m2 [st fs] a1 a2 A1 A2. apply h2_scan_read_iff in A1, A2. cbn [fst snd] in A1, A2.
  destruct (Nat.le_ge_cases m1 m2) as [L|L].
  - rewrite (H2Frame.scan_mono m1 m2 st fs a1 L A1) in A2. injection A2 as ->. reflexivity.
  - rewrite (H2Frame.scan_mono m2 m1 st fs a2 L A2) in A1. injection A1 as ->. reflexivity.
Qed.

(** ** PS113, PS118: lengths at the HTTP/2 frame layer *)

Definition h2_wire_len (fs : list H2Wire.frame) : nat :=
  fold_right (fun f n => 9 + length (H2Wire.f_payload f) + n) 0 fs.

Lemma h2_frames_fuel_consumed ok fuel : forall x fs,
  H2Wire.frames_fuel ok fuel x = H2Wire.WOk fs -> length x = h2_wire_len fs.
Proof.
  induction fuel as [|fuel IH]; intros x fs H; [discriminate|].
  cbn [H2Wire.frames_fuel] in H.
  destruct x as [|a [|b [|c [|ty [|fl [|s1 [|s2 [|s3 [|s4 rest]]]]]]]]]; try discriminate.
  - injection H as <-. reflexivity.
  - destruct (ok (H2Wire.be24 a b c)); cbn [negb] in H; [|discriminate].
    destruct (H2Wire.take (H2Wire.be24 a b c) rest) as [[pl rest']|] eqn:T; [|discriminate].
    destruct (H2Wire.frames_fuel ok fuel rest') as [g| |] eqn:E; try discriminate.
    injection H as <-. destruct (H2Wire.take_length _ _ _ _ T) as [Lp ->].
    change (length (a :: b :: c :: ty :: fl :: s1 :: s2 :: s3 :: s4 :: pl ++ rest') = 9 + length pl + h2_wire_len g).
    cbn [length]. rewrite length_app, (IH rest' g E). lia.
Qed.

(** Every byte is consumed: an accepted input is exactly its frames, nine
    header bytes and the payload each. *)
Theorem h2_frames_consumed ok x fs :
  H2Wire.frames ok x = H2Wire.WOk fs -> length x = h2_wire_len fs.
Proof. apply h2_frames_fuel_consumed. Qed.

Lemma h2_frames_fuel_declared ok fuel : forall x fs,
  H2Wire.frames_fuel ok fuel x = H2Wire.WOk fs ->
  Forall (fun f => ok (length (H2Wire.f_payload f)) = true) fs.
Proof.
  induction fuel as [|fuel IH]; intros x fs H; [discriminate|].
  cbn [H2Wire.frames_fuel] in H.
  destruct x as [|a [|b [|c [|ty [|fl [|s1 [|s2 [|s3 [|s4 rest]]]]]]]]]; try discriminate.
  - injection H as <-. constructor.
  - destruct (ok (H2Wire.be24 a b c)) eqn:O; cbn [negb] in H; [|discriminate].
    destruct (H2Wire.take (H2Wire.be24 a b c) rest) as [[pl rest']|] eqn:T; [|discriminate].
    destruct (H2Wire.frames_fuel ok fuel rest') as [g| |] eqn:E; try discriminate.
    injection H as <-. destruct (H2Wire.take_length _ _ _ _ T) as [Lp _].
    constructor; [cbn [H2Wire.f_payload]; rewrite Lp; exact O|exact (IH rest' g E)].
Qed.

(** The declared length of each frame is its payload length, and it
    passed the receiver's limit. *)
Theorem h2_frames_declared ok x fs :
  H2Wire.frames ok x = H2Wire.WOk fs ->
  Forall (fun f => ok (length (H2Wire.f_payload f)) = true) fs.
Proof. apply h2_frames_fuel_declared. Qed.

(** ** PS116: HTTP/3 frame layer *)

(** The end-of-stream flag only decides what a truncated scan means: an
    accepted scan is the same whichever flag the receiver holds. *)
Theorem h3_scan_end_free e x fs :
  H3Frame.h3_scan e x = H3Frame.SOk fs -> H3Frame.h3_scan_fuel (S (length x)) x = H3Frame.SOk fs.
Proof.
  unfold H3Frame.h3_scan. destruct (H3Frame.h3_scan_fuel (S (length x)) x) as [g|er|]; intros H.
  - exact H.
  - discriminate.
  - destruct e; discriminate.
Qed.

Definition h3_frames_read (prm : H3Frame.h3role * H3Frame.skind * bool) (x : bytes) : option (list H3Wire.h3frame) :=
  let '(r, sk, e) := prm in
  match H3Frame.h3_run r sk e x with H3Frame.SOk fs => Some fs | _ => None end.

Definition h3_scan_base (x : bytes) : option (list H3Wire.h3frame) :=
  match H3Frame.h3_scan_fuel (S (length x)) x with H3Frame.SOk fs => Some fs | _ => None end.

(** Role, stream kind and end-of-stream flag all vary. *)
Theorem h3_frames_only_rejects : OnlyRejects h3_frames_read h3_scan_base.
Proof.
  intros [[r sk] e] x fs. unfold h3_frames_read, h3_scan_base.
  destruct (H3Frame.h3_run r sk e x) as [g| |] eqn:R; try discriminate. intros H. injection H as <-.
  rewrite (h3_scan_end_free e x g (H3Frame.h3_run_only_rejects r sk e x g R)). reflexivity.
Qed.

Theorem h3_frames_coagree : PSCross.CoAgree h3_frames_read (fun fs => fs).
Proof. exact (only_rejects_coagree _ _ h3_frames_only_rejects). Qed.

Definition h3_wire_min (fs : list H3Wire.h3frame) : nat :=
  fold_right (fun f n => 2 + length (H3Wire.h3_payload f) + n) 0 fs.

Lemma h3_scan_fuel_consumed fuel : forall x fs,
  H3Frame.h3_scan_fuel fuel x = H3Frame.SOk fs -> h3_wire_min fs <= length x.
Proof.
  induction fuel as [|fuel IH]; intros x fs H; [discriminate|].
  cbn [H3Frame.h3_scan_fuel] in H. destruct x as [|b x']; [injection H as <-; cbn; lia|].
  destruct (H3Wire.varint (b :: x')) as [[ty x1]|] eqn:V1; [|discriminate].
  destruct (H3Wire.varint x1) as [[len x2]|] eqn:V2; [|discriminate].
  destruct (H2Wire.take len x2) as [[pl rest]|] eqn:T; [|discriminate].
  destruct (H3Frame.h3_scan_fuel fuel rest) as [g| |] eqn:S; try discriminate.
  injection H as <-. pose proof (H3Wire.varint_len _ _ _ V1). pose proof (H3Wire.varint_len _ _ _ V2).
  destruct (H2Wire.take_length _ _ _ _ T) as [_ ->]. pose proof (IH rest g S).
  unfold h3_wire_min in *. cbn [fold_right length H3Wire.h3_payload] in *. rewrite length_app in *. lia.
Qed.

(** At least one byte of type and one of length per frame, then the
    payload: the payloads of an accepted stream never exceed what was
    read. *)
Theorem h3_frames_consumed prm x fs :
  h3_frames_read prm x = Some fs -> h3_wire_min fs <= length x.
Proof.
  intros H. pose proof (h3_frames_only_rejects prm x fs H) as B. unfold h3_scan_base in B.
  destruct (H3Frame.h3_scan_fuel (S (length x)) x) as [g| |] eqn:S; try discriminate.
  injection B as <-. exact (h3_scan_fuel_consumed _ _ _ S).
Qed.

(** ** PS117: frame layer composed with the message layer *)

(** HTTP/2, one stream, with a fixed field-section decoder [dec]
    standing for HPACK.  Varies: frame-size limit, padding verification,
    message profile. *)
Definition h2_full (dec : bytes -> option (list field))
    (prm : (nat -> bool) * bool * mprofile) (i : nat * bytes) : option h2req :=
  let '(ok, v, p) := prm in
  match h2_stream_read (ok, v) i with
  | Some m =>
      match dec (H2Wire.m_header m) with
      | None => None
      | Some hs =>
          match H2Wire.m_trailer m with
          | None => accept p hs (H2Wire.m_data m) []
          | Some t => match dec t with None => None | Some tr => accept p hs (H2Wire.m_data m) tr end
          end
      end
  | None => None
  end.

Theorem h2_full_coagree dec : PSCross.CoAgree (h2_full dec) (fun q => q).
Proof.
  intros [[o1 v1] p1] [[o2 v2] p2] i q1 q2. unfold h2_full.
  destruct (h2_stream_read (o1, v1) i) as [m1|] eqn:S1; [|discriminate].
  destruct (h2_stream_read (o2, v2) i) as [m2|] eqn:S2; [|discriminate].
  rewrite (h2_stream_coagree (o1, v1) (o2, v2) i m1 m2 S1 S2).
  destruct (dec (H2Wire.m_header m2)) as [hs|]; [|discriminate].
  destruct (H2Wire.m_trailer m2) as [t|]; [destruct (dec t) as [tr|]; [|discriminate]|];
    intros A1 A2; exact (accept_profile_free _ _ _ _ _ _ _ A1 A2).
Qed.

(** HTTP/3, one request stream: [H3Msg.h3_read] with the decoder and the
    end-of-stream flag fixed.  Varies: rejected frame types, message
    profile. *)
Definition h3_full (dec : bytes -> option (list field)) (ended : bool)
    (prm : (nat -> bool) * mprofile) (x : bytes) : option h2req :=
  H3Msg.h3_read (fst prm) dec (snd prm) ended x.

Theorem h3_full_coagree dec ended : PSCross.CoAgree (h3_full dec ended) (fun q => q).
Proof.
  intros [r1 p1] [r2 p2] x q1 q2. unfold h3_full, H3Msg.h3_read; cbn [fst snd].
  destruct (H3Wire.h3_front r1 ended x) as [m1| | | |] eqn:F1; try discriminate.
  destruct (H3Wire.h3_front r2 ended x) as [m2| | | |] eqn:F2; try discriminate.
  rewrite (H3Wire.h3_front_profile_free r1 r2 ended x m1 m2 F1 F2).
  destruct (dec (H3Wire.n_header m2)) as [hs|]; [|discriminate].
  destruct (H3Wire.n_trailer m2) as [t|]; [destruct (dec t) as [tr|]; [|discriminate]|];
    intros A1 A2; exact (H3Msg.h3_accept_profile_free _ _ _ _ _ _ _ A1 A2).
Qed.

(** ** PS119: non-empty instances *)

(** The decoder is a stand-in that returns [fl_get] for any header
    block; HPACK and QPACK are not modelled here. *)
Definition dec_get : bytes -> option (list field) := fun _ => Some fl_get.

Theorem h2_demo_ok :
  h2_frames_read H2Wire.no_limit H2Wire.demo_get <> None /\
  h2_stream_read (H2Wire.no_limit, false) (1, H2Wire.demo_get) = Some (H2Wire.mkH2Msg [x41] [] None) /\
  exists q, h2_full dec_get (H2Wire.no_limit, false, p_strict) (1, H2Wire.demo_get) = Some q /\
    PSCross.cobs_h2 q = PSCross.v_get.
Proof.
  split; [vm_compute; discriminate|]. split; [vm_compute; reflexivity|].
  destruct (h2_full dec_get (H2Wire.no_limit, false, p_strict) (1, H2Wire.demo_get)) as [q|] eqn:E;
    [|vm_compute in E; discriminate].
  exists q. split; [reflexivity|]. vm_compute in E. injection E as <-. reflexivity.
Qed.

(** HEADERS (type 1), length 1, payload [x00], on a stream that has
    ended. *)
Definition h3_demo : bytes := [x01; x01; x00].

Theorem h3_demo_ok :
  h3_frames_read (H3Frame.H3Server, H3Frame.SkRequest, true) h3_demo <> None /\
  exists q, h3_full dec_get true (fun _ => false, p_strict) h3_demo = Some q /\
    PSCross.cobs_h2 q = PSCross.v_get.
Proof.
  split; [vm_compute; discriminate|].
  destruct (h3_full dec_get true (fun _ => false, p_strict) h3_demo) as [q|] eqn:E;
    [|vm_compute in E; discriminate].
  exists q. split; [reflexivity|]. vm_compute in E. injection E as <-. reflexivity.
Qed.
