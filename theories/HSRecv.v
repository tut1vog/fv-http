(** * HS31-HS40 (file HSRecv): the premises the boundary proof uses, and
    which recipients meet the obligation

    HS-II-B left two open obligations on the recipient side.  HS-O7: a
    recipient that takes RFC 9112 §2.2's leniency (a single LF as a line
    terminator, a bare CR, obs-fold, CTL octets in a field value) was not
    known to be inside the obligation class.  HS-O8: the profile-based
    recipient of the formalisation ([Spec.spec], [ReqFwd.be_spec]) was not
    known to meet the obligation either, so the H1-v3 domain's only witness
    was a back end that recognises one message.

    This file closes both, and audits what the boundary proof uses.

    - [SpecFrames] (HS31, HS33): the sender premises the boundary proof
      actually needs: head lines that are non-empty and LF-free, field
      lines that decode, and a body framed by §6.3.  [spec_sends_frames]:
      every [SpecSends] message is one.  [frames_end] re-proves HS27, HS28
      from this weaker premise, so the audit is machine-checked and not a
      reading of the proof script: the grammar of the request-line, the
      target form, Host, the Content-Length and Transfer-Encoding
      conditions and the absence of CONNECT play no part in it.
      [frames_not_sends]: the premise is strictly weaker.
    - [BoundaryOn], [frames_on_iff] (HS33, HS34, HS35): on a class of
      compliant streams the framing obligation [HSSpec.RfcFramesOn] is
      *equivalent* to "every accept stops at the end of the message".  So
      the obligation is not stronger than the conclusion needs, and a
      recipient is in the class exactly when it keeps boundaries on
      compliant input - whatever it does with any other input, and however
      lenient its parse is.
    - [be_spec_frames] (HS36, HS37): every profile-based recipient of the
      formalisation is in the class, for every profile a request parser may
      take ([Spec.ws_colon] false, RFC 9112 §5.1).  In particular
      [be_spec lenient_req], the most lenient RFC request parser there is:
      it accepts bare LF line terminators, bare CR, obs-fold and CTL octets
      ([lenient_accepts_lf] shows it accepting a message that the strict
      parser does not accept).  This closes HS-O7 without extending the
      recipient grammar - leniency outside the compliant domain is
      invisible to the boundary property - and HS-O8.
    - [hs_h1v4_no] (HS39): NO on H1-v4, the domain whose senders are
      [SpecFrames] and whose recipients meet [RfcFramesOn SpecFrames].  The
      obligation is antitone in the sender class ([frames_on_antitone]), so
      H1-v4 has more senders and fewer recipients than H1-v3 and neither
      domain of executions is claimed to contain the other (HS-F14).  What
      [frames_on_iff] characterises is boundary correctness on a given
      input domain, not [HSMain.HSNo]: the chain-level conclusion follows
      from it through [HSSpec.hs_reduction_reader], and the converse is not
      studied (HS-F15).
    - [hs_h1v3_nonvacuous_spec] (HS38): the H1-v3 domain contains an
      execution whose recipient is [be_spec lenient_req] and whose two
      messages are framed the two ways RFC 9112 §6.3 allows, by
      Content-Length and by chunked transfer coding. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HSDomain HSMain HSSend HSSpec.
Import ListNotations.

(** ** HS31: the premises the boundary proof uses

    [HSSpec.spec_end_framed] takes a [SpecSends] message apart and uses
    three things about it: the head is a sequence of non-empty LF-free
    lines ended by an empty line, those lines decode to the fields, and the
    body is what §6.3 frames for those fields.  [SpecFrames] is exactly
    that much. *)
Definition SpecFrames (x : bytes) : Prop :=
  exists rl ls gs bb c tr,
    x = hdlines (rl :: ls) ++ CRLF_b ++ bb /\
    LineOk rl /\ Forall LineOk ls /\
    map decode_line ls = map Some gs /\
    BodyBytes gs bb c tr [].

Lemma spec_sends_frames x : SpecSends x -> SpecFrames x.
Proof.
  intros (m & t & ls & gs & bb & c & tr & Ex & Hm & Ht & _ & _ & Hls & Hdec & _ & _ & _ & _ & Hbb).
  exists (m ++ SP :: t ++ SP :: s_HTTP11), ls, gs, bb, c, tr.
  split; [rewrite Ex; unfold SpecHead; rewrite <- !app_assoc; reflexivity|].
  split; [exact (reqline_ok m t Hm Ht)|].
  split; [exact (Forall_impl _ field_line_ok Hls)|].
  split; [exact Hdec|exact Hbb].
Qed.

Lemma spec_frames_nonempty x : SpecFrames x -> 0 < length x.
Proof.
  intros (rl & ls & gs & bb & c & tr & -> & [Hne _] & _).
  rewrite hdlines_cons, !length_app.
  destruct rl as [|b u]; [exact (match Hne eq_refl with end)|cbn [length]; lia].
Qed.

(** HS27, HS28 again, from the weaker premise: the recipient's accept ends
    where the message ends.  Nothing below mentions the request-line
    grammar, the target form, Host, Content-Length, Transfer-Encoding or
    CONNECT, so those sender conditions are not premises of the boundary
    property. *)
Theorem frames_end x y rest : SpecFrames x -> FramedAccept (x ++ y) rest -> rest = y.
Proof.
  intros (rl & ls & gs & bb & c & tr & Ex & Hrl & Hls & Hdec & Hbb)
         (rl2 & ls2 & gs2 & z & tr2 & wb & Ex2 & Hrl2 & Hls2 & Hdec2 & Hbb2).
  assert (E : hdlines (rl :: ls) ++ CRLF_b ++ (bb ++ y) = hdlines (rl2 :: ls2) ++ CRLF_b ++ z).
  { rewrite <- Ex2, Ex. rewrite <- !app_assoc. reflexivity. }
  destruct (hdlines_inj (rl :: ls) _ (rl2 :: ls2) _
              (Forall_cons _ Hrl Hls) (Forall_cons _ Hrl2 Hls2) E) as [Els Ez].
  injection Els as _ <-.
  assert (Egs : gs = gs2) by (apply map_Some_inj; rewrite <- Hdec, <- Hdec2; reflexivity).
  subst gs2. rewrite <- Ez in Hbb2.
  pose proof (body_bytes_suffix gs bb c tr [] y Hbb) as Hbby. cbn [app] in Hbby.
  exact (eq_sym (body_bytes_unique _ _ _ _ _ _ _ _ Hbby Hbb2)).
Qed.

(** HS32: the sender's own framing is a framed accept at the right end,
    whatever content a recipient hands on. *)
Lemma frames_framed x y : SpecFrames x -> FramedAccept (x ++ y) y.
Proof.
  intros (rl & ls & gs & bb & c & tr & Ex & Hrl & Hls & Hdec & Hbb).
  exists rl, ls, gs, (bb ++ y), tr, c.
  split; [rewrite Ex, <- !app_assoc; reflexivity|].
  split; [exact Hrl|]. split; [exact Hls|]. split; [exact Hdec|].
  pose proof (body_bytes_suffix gs bb c tr [] y Hbb) as H. cbn [app] in H. exact H.
Qed.

(** ** HS33, HS34, HS35: the obligation, on a compliant domain, is the
    boundary property

    [BoundaryOn P be]: the recipient takes nothing from no input and every
    accept on a stream of the class [P] stops at the end of the message.
    On a class of compliant streams this is exactly [RfcFramesOn P]. *)
Definition BoundaryOn (P : bytes -> Prop) (be : backend) : Prop :=
  be [] = None /\
  forall x y m t b rest, P x -> be (x ++ y) = Some (m, t, b, rest) -> rest = y.

Theorem frames_on_iff (P : bytes -> Prop) be :
  (forall x, P x -> SpecFrames x) -> (RfcFramesOn P be <-> BoundaryOn P be).
Proof.
  intros HP. split.
  - intros [Hn Ha]. split; [exact Hn|].
    intros x y m t b rest Hx He. exact (frames_end x y rest (HP x Hx) (Ha _ _ _ _ _ _ Hx He)).
  - intros [Hn Hb]. split; [exact Hn|].
    intros x y m t b rest Hx He. rewrite (Hb x y m t b rest Hx He).
    exact (frames_framed x y (HP x Hx)).
Qed.

Corollary rfc_frames_of_boundary (P : bytes -> Prop) be :
  (forall x, P x -> SpecFrames x) -> BoundaryOn P be -> RfcFramesOn P be.
Proof. intros HP H. exact (proj2 (frames_on_iff P be HP) H). Qed.

(** HS-F14: the obligation is antitone in the sender class.  Its body is
    universally quantified over the inputs a sender of the class produces,
    so asking it on a larger class asks for more: the recipients of H1-v4
    are a subset of those of H1-v3, while the senders go the other way.
    Nothing here, and nothing below, claims an inclusion between the two
    domains of executions. *)
Lemma frames_on_antitone (P Q : bytes -> Prop) be :
  (forall x, P x -> Q x) -> RfcFramesOn Q be -> RfcFramesOn P be.
Proof.
  intros HPQ [Hn Ha]. split; [exact Hn|].
  intros x y m t b rest Hx He. exact (Ha _ _ _ _ _ _ (HPQ x Hx) He).
Qed.

Corollary frames_on_frames_sends be :
  RfcFramesOn SpecFrames be -> RfcFramesOn SpecSends be.
Proof. exact (frames_on_antitone SpecSends SpecFrames be spec_sends_frames). Qed.

Corollary rfc_reads_boundary be : RfcReads be -> BoundaryOn SpecSends be.
Proof.
  intros H. apply (frames_on_iff SpecSends be (fun x Hx => spec_sends_frames x Hx)).
  exact (rfc_reads_frames SpecSends be H).
Qed.

(** ** HS36, HS37: the formalisation's own RFC recipients are in the class

    [ReqFwd.be_spec q] is the recipient of the formalisation at profile
    [q]: it accepts what [Spec.Req q] relates and hands on the request's
    method, target and content.  [Main.spec_sound] puts every accept of it
    inside [Spec.Allowed], and [HSSend.rfc_sends_accept_unique] says that
    an accept of [Allowed] on an H1-v2 write stops at the end of that
    write; [HSSpec.spec_sends_covered] makes every [SpecSends] message such
    a write.  So on the compliant domain every profile recipient keeps the
    boundary, and by [frames_on_iff] it is in the obligation class.

    The profile is arbitrary among those a request parser may take
    (RFC 9112 §5.1 forbids whitespace before a field colon, [ws_colon]):
    all the other leniency decisions of RFC 9112 §2.2, §5.1, §6.1, §7 and
    RFC 9110 §5.5 are allowed.  This is HS-O7 and HS-O8. *)
Theorem be_spec_frames q : ws_colon q = false -> RfcFramesOn SpecSends (be_spec q).
Proof.
  intros Hw. apply (rfc_frames_of_boundary SpecSends (be_spec q) (fun x Hx => spec_sends_frames x Hx)).
  split.
  - unfold be_spec. rewrite spec_nil. reflexivity.
  - intros x y m t b rest Hx He.
    destruct (spec_sends_covered x Hx) as (w & Hrs & Exw).
    unfold be_spec in He.
    destruct (spec q (x ++ y)) as [r rest' c|s|] eqn:Es; [|discriminate He|discriminate He].
    injection He as _ _ _ Er. rewrite <- Er.
    pose proof (spec_sound q (x ++ y) Hw) as HA. rewrite Es in HA.
    rewrite <- Exw in HA.
    exact (proj2 (rfc_sends_accept_unique w y r rest' c Hrs HA)).
Qed.

(** The most lenient RFC request parser is in the class. *)
Corollary be_spec_lenient_frames : RfcFramesOn SpecSends (be_spec lenient_req).
Proof. apply be_spec_frames. reflexivity. Qed.

Corollary be_spec_strict_frames : RfcFramesOn SpecSends (be_spec strict).
Proof. apply be_spec_frames. reflexivity. Qed.

(** [be_spec lenient_req] really is a lenient recipient: it accepts a
    message whose lines end in a bare LF, which the strict parser does not
    accept (RFC 9112 §2.2: "recipients MAY instead recognize a single LF as
    a line terminator").  HS-O7 asked whether such a recipient is inside
    the obligation class; [be_spec_lenient_frames] says it is.  The
    leniency is invisible to the boundary property because no compliant
    sender writes a bare LF: it only decides what happens on streams
    outside the domain. *)
Definition accepts (q : Profile) (x : bytes) : bool :=
  match spec q x with OAccept _ _ _ => true | _ => false end.

Definition msg_lf : bytes := (s_GET_m ++ SP :: [x2f] ++ SP :: s_HTTP11) ++ LF :: l_host ++ [LF; LF].

Lemma lenient_accepts_lf : accepts strict msg_lf = false /\ accepts lenient_req msg_lf = true.
Proof. vm_compute. split; reflexivity. Qed.

(** ** HS38: the two framings of RFC 9112 §6.3, read by a profile recipient

    [msg_cl] is framed by Content-Length, [msg_ch] by the chunked transfer
    coding. *)
Definition s_hello : bytes := [x68; x65; x6c; x6c; x6f].
Definition l_cl : bytes := s_content_length ++ COLON :: [x35].
Definition l_te : bytes := s_transfer_encoding ++ COLON :: s_chunked.
Definition gs_cl : list field := [(s_Host, [x61]); (s_content_length, [x35])].
Definition gs_te : list field := [(s_Host, [x61]); (s_transfer_encoding, s_chunked)].

Definition msg_cl : bytes := SpecHead s_GET_m [x2f] [l_host; l_cl] ++ s_hello.

Lemma cl_values : field_values s_content_length gs_cl = [[x35]].
Proof. vm_compute. reflexivity. Qed.
Lemma cl_elems_cl : cl_elems (field_values s_content_length gs_cl) = [[x35]].
Proof. vm_compute. reflexivity. Qed.
Lemma cl5 : matches content_length [x35].
Proof. apply matchb_spec. vm_compute. reflexivity. Qed.

Lemma msg_cl_sends : SpecSends msg_cl.
Proof.
  exists s_GET_m, [x2f], [l_host; l_cl], gs_cl, s_hello, s_hello, [].
  split; [reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [constructor; [apply matchb_spec; vm_compute; reflexivity|
          constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]]|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [rewrite cl_values; constructor; [exact cl5|constructor]|].
  split; [intros H; exfalso; apply H; vm_compute; reflexivity|].
  eapply BB_length.
  - vm_compute; reflexivity.
  - rewrite cl_elems_cl. discriminate.
  - rewrite cl_elems_cl. constructor; [exact cl5|constructor].
  - rewrite cl_elems_cl. constructor; [vm_compute; reflexivity|constructor].
  - symmetry; apply app_nil_r.
  - vm_compute; reflexivity.
Qed.

Definition ch_bytes : bytes := [x35] ++ CRLF_b ++ s_hello ++ CRLF_b ++ [x30] ++ CRLF_b ++ CRLF_b.
Definition msg_ch : bytes := SpecHead s_GET_m [x2f] [l_host; l_te] ++ ch_bytes.

Lemma te_elems_val : te_elems gs_te = [s_chunked].
Proof. vm_compute. reflexivity. Qed.

Lemma te_last : te_chunked_last gs_te.
Proof.
  split; [vm_compute; discriminate|].
  split; [rewrite te_elems_val; discriminate|].
  split; [rewrite te_elems_val; constructor;
          [apply matchb_spec; vm_compute; reflexivity|constructor]|].
  rewrite te_elems_val. vm_compute. reflexivity.
Qed.

Lemma cbody_ch : CBody ch_bytes s_hello [] [].
Proof.
  replace s_hello with (s_hello ++ @nil byte) by (apply app_nil_r).
  eapply CB_chunk with (hs := [x35]) (e := []) (d := s_hello)
                       (x1 := [x30] ++ CRLF_b ++ CRLF_b).
  - apply matchb_spec; vm_compute; reflexivity.
  - apply matchb_spec; vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - discriminate.
  - unfold ch_bytes. rewrite <- !app_assoc. reflexivity.
  - eapply CB_last with (zs := [x30]) (e := []) (ls := []) (x' := []).
    + apply matchb_spec; vm_compute; reflexivity.
    + apply matchb_spec; vm_compute; reflexivity.
    + constructor.
    + vm_compute; reflexivity.
Qed.

Lemma msg_ch_sends : SpecSends msg_ch.
Proof.
  exists s_GET_m, [x2f], [l_host; l_te], gs_te, ch_bytes, s_hello, [].
  split; [reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [apply matchb_spec; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [constructor; [apply matchb_spec; vm_compute; reflexivity|
          constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]]|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [vm_compute; constructor|].
  split; [intros _; split; [vm_compute; reflexivity|
          unfold te_once; rewrite te_elems_val; vm_compute; reflexivity]|].
  eapply BB_chunked; [exact te_last|exact cbody_ch|reflexivity].
Qed.


(** HS32: why the content a recipient hands on had to be separated from
    the framing (HS-F10).  The wire bytes of the chunked body are not a
    §6.3 content for these fields, so a recipient that hands on what it
    read off the wire cannot meet [RfcReads]; it can meet [RfcFramesOn],
    whose content is existentially quantified, and [frames_framed] gives
    its witness. *)
Lemma body_bytes_chunked_content gs x c tr rest :
  te_chunked_last gs -> BodyBytes gs x c tr rest -> exists ls, CBody x c ls rest.
Proof.
  intros Hte H. destruct Hte as (Hne & _).
  destruct H as [x c ls tr x' _ HC _|x n body x' Hte0 _ _ _ _ _|x Hte0 _].
  - exists ls. exact HC.
  - exfalso. exact (Hne Hte0).
  - exfalso. exact (Hne Hte0).
Qed.

Lemma wire_body_not_content : ~ exists tr rest, BodyBytes gs_te ch_bytes ch_bytes tr rest.
Proof.
  intros (tr & rest & H).
  destruct (body_bytes_chunked_content gs_te ch_bytes ch_bytes tr rest te_last H) as [ls HC].
  destruct (cbody_unique _ _ _ _ _ _ _ HC cbody_ch) as [Ecc _].
  unfold ch_bytes, s_hello, CRLF_b in Ecc. discriminate Ecc.
Qed.

Definition t_v3s : gexec bytes := GX 1 (fun _ => [msg_cl; msg_ch]) (fun _ => be_spec lenient_req) (fun _ => 3).

Theorem hs_h1v3_nonvacuous_spec :
  H1v3 t_v3s /\ (forall k, k <= 1 -> length (hr (gobs (fun x : bytes => x) t_v3s k)) = 2) /\
  ~ ChainSmuggling (gobs (fun x : bytes => x) t_v3s) 1.
Proof.
  assert (C : H1v3 t_v3s).
  { intros k _. split.
    - constructor; [exact msg_cl_sends|constructor; [exact msg_ch_sends|constructor]].
    - exact be_spec_lenient_frames. }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_h1v3_no _ C)].
Qed.


(** ** HS39: NO on H1-v4

    H1-v4 keeps of the sender only what the boundary proof uses
    ([SpecFrames]) and of the recipient only the obligation on those
    streams. *)
Definition H1v4 : gexec bytes -> Prop := GCompliantR bytes SpecFrames (RfcFramesOn SpecFrames).

Theorem hs_h1v4_no : HSNo H1v4 gx_n (gobs (fun x : bytes => x)).
Proof.
  apply (hs_reduction_reader bytes (fun x : bytes => x) SpecFrames (RfcFramesOn SpecFrames)).
  - exact spec_frames_nonempty.
  - intros be [H _]. exact H.
  - intros be w y m t b r [_ Ha] Hw He. exact (frames_end w y r Hw (Ha _ _ _ _ _ _ Hw He)).
Qed.

Corollary hs_h1v4_not_yes : ~ HSYes H1v4 gx_n (gobs (fun x : bytes => x)).
Proof. apply hs_no_iff. exact hs_h1v4_no. Qed.


Theorem hs_h1v4_nonvacuous : H1v4 t_v3 /\ ~ ChainSmuggling (gobs (fun x : bytes => x) t_v3) 1.
Proof.
  assert (C : H1v4 t_v3).
  { intros k _. split.
    - constructor; [apply spec_sends_frames; exact msg_get_sends|
        constructor; [apply spec_sends_frames; exact msg_get_sends|constructor]].
    - exact (rfc_reads_frames SpecFrames be_one be_one_reads). }
  split; [exact C|exact (hs_h1v4_no _ C)].
Qed.


(** The sender premise is strictly weaker: "A" is a head line that no RFC
    request-line grammar accepts, and the boundary proof does not care. *)
Definition msg_a : bytes := hdlines [[x41]] ++ CRLF_b.

Lemma line_a_ok : LineOk [x41].
Proof. split; [discriminate|constructor; [vm_compute; reflexivity|constructor]]. Qed.

Lemma msg_a_frames : SpecFrames msg_a.
Proof.
  exists [x41], [], [], [], [], [].
  split; [unfold msg_a; rewrite app_nil_r; reflexivity|].
  split; [exact line_a_ok|].
  split; [constructor|]. split; [reflexivity|]. apply BB_none; reflexivity.
Qed.


Lemma msg_a_not_sends : ~ SpecSends msg_a.
Proof.
  intros (m & t & ls & gs & bb & c & tr & Ex & Hm & Ht & _ & _ & Hls & _ & _ & _ & _ & _ & _).
  assert (E : hdlines [[x41]] ++ CRLF_b ++ [] =
              hdlines ((m ++ SP :: t ++ SP :: s_HTTP11) :: ls) ++ CRLF_b ++ bb).
  { rewrite app_nil_r. unfold msg_a in Ex. rewrite Ex. unfold SpecHead.
    rewrite <- !app_assoc. reflexivity. }
  destruct (hdlines_inj [[x41]] _ _ _
              (Forall_cons _ line_a_ok (Forall_nil _))
              (Forall_cons _ (reqline_ok m t Hm Ht) (Forall_impl _ field_line_ok Hls)) E) as [Els _].
  injection Els as Erl _.
  apply (f_equal (@length byte)) in Erl.
  rewrite length_app in Erl; cbn [length] in Erl.
  rewrite length_app in Erl; cbn [length] in Erl. lia.
Qed.

Theorem frames_not_sends : exists x, SpecFrames x /\ ~ SpecSends x.
Proof. exists msg_a. split; [exact msg_a_frames|exact msg_a_not_sends]. Qed.
