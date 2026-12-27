(** REF's application defines x-ref as a single optional completion marker.
    A recipient can keep it separately or discard it, never merge it. *)
From Stdlib Require Import List Bool Arith Strings.String.
From FvHttp Require Import Abnf RefClient RefServer HFField HFTrailer HFSend HFDecode HFExact Facts.
Import ListNotations.

Definition ref_defs : defs := fun n =>
  if bytes_eqb n (list_byte_of_string "x-ref") then Some (mkDef KSingle true None)
  else std false n.

Definition ref_trailers hd tr := TrailerGen Should ref_defs true (fun _ => false) hd tr.

Lemma ref_announcement hd :
  LinesOk ref_defs (hd ++ trailers) ->
  In (list_byte_of_string "x-ref") (elems_lower s_trailer hd) ->
  ref_trailers hd trailers.
Proof.
  intros L A. constructor.
  - reflexivity.
  - intros f [<-|[]]. reflexivity.
  - exact L.
  - reflexivity.
  - intros _ f [<-|[]]. exact A.
Qed.

Theorem chunk_response_trailers cl b :
  ref_trailers (rsp_fields (chunk_message cl b)) (rsp_trailers (chunk_message cl b)).
Proof.
  apply ref_announcement.
  - apply lines_ok_iff. destruct cl; vm_compute; reflexivity.
  - destruct cl; left; reflexivity.
Qed.

Definition chunk_extra (expect up : bool) :=
  (if expect then [(s_expect,s_100_continue)] else []) ++
  (if up then [(s_connection,s_upgrade);(s_upgrade,list_byte_of_string "ref")] else []) ++
  [(list_byte_of_string "trailer",list_byte_of_string "x-ref")].
Definition client_fields h expect up :=
  (s_host,h) :: chunk_extra expect up ++ frame_fields true [].

Theorem chunk_request_trailers h expect up :
  ref_trailers (client_fields h expect up) trailers.
Proof.
  apply ref_announcement.
  - apply lines_ok_iff. destruct expect, up; vm_compute; reflexivity.
  - destruct expect, up; left; reflexivity.
Qed.

(** HFSend asks for the peer's HTTP/1.1 capability. The choice of chunking
    on requests also depends on whether length is known in advance. *)
Theorem chunk_request_framing h expect up :
  ReqFraming Should true false (client_fields h expect up) /\
  ReqFraming Lax true true (client_fields h expect up).
Proof.
  split; constructor; try reflexivity; try (intros _ H; discriminate);
    try (intros H; contradiction); destruct expect, up; first [reflexivity|apply le_n].
Qed.

Definition ref_framing q r := RspFraming Should true q (rsp_status r) (rsp_fields r).

Theorem chunk_response_framing q cl b :
  1 <= snd (req_version q) -> bytes_eqb (req_method q) s_CONNECT = false ->
  ref_framing q (chunk_message cl b).
Proof.
  intros V C. constructor.
  - unfold no_cl,tunnel. rewrite C. discriminate.
  - destruct cl; reflexivity.
  - exact (fun _ => V).
  - destruct cl; apply le_n.
  - intros _ _. unfold rsp_kind. destruct (tunnel _ _); try discriminate; destruct (no_body _ _), cl; discriminate.
Qed.

Lemma echo_framing q cl b : bytes_eqb (req_method q) s_CONNECT = false ->
  ref_framing q (echo cl b).
Proof.
  intros C. constructor.
  - unfold no_cl,tunnel. rewrite C. discriminate.
  - destruct cl; intros H; exfalso; apply H; reflexivity.
  - destruct cl; intros H; exfalso; apply H; reflexivity.
  - destruct cl; apply Nat.le_0_l.
  - intros _ _. unfold rsp_kind. destruct (tunnel _ _); try discriminate; destruct (no_body _ _), cl; discriminate.
Qed.

Lemma empty_ok_framing q cl :
  bytes_eqb (req_method q) s_CONNECT = true \/ bytes_eqb (req_method q) s_HEAD = true ->
  ref_framing q (empty_ok cl).
Proof.
  intros M. constructor.
  - destruct cl; split; reflexivity.
  - destruct cl; reflexivity.
  - destruct cl; intros H; exfalso; apply H; reflexivity.
  - destruct cl; apply Nat.le_0_l.
  - intros _ _. unfold rsp_kind,tunnel,no_body.
    destruct M as [->| ->]; destruct (bytes_eqb _ s_CONNECT) || idtac; discriminate.
Qed.

Lemma upgrade_framing q : ref_framing q upgrade.
Proof.
  constructor; [split; reflexivity|reflexivity|intros H; exfalso; apply H; reflexivity|apply Nat.le_0_l|].
  intros _ _. unfold rsp_kind,tunnel. destruct (bytes_eqb _ s_CONNECT); discriminate.
Qed.

Lemma interim100_framing q : ref_framing q interim100.
Proof.
  constructor; [split; reflexivity|reflexivity|intros H; exfalso; apply H; reflexivity|apply Nat.le_0_l|].
  intros _ _. unfold rsp_kind,tunnel,no_body. destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); discriminate.
Qed.

Lemma early413_framing q : ref_framing q early413.
Proof.
  constructor.
  - unfold no_cl,tunnel. destruct (bytes_eqb _ s_CONNECT); discriminate.
  - intros H; exfalso; apply H; reflexivity.
  - intros H; exfalso; apply H; reflexivity.
  - apply Nat.le_0_l.
  - intros _ _. unfold rsp_kind. destruct (tunnel _ _); try discriminate; destruct (no_body _ _); discriminate.
Qed.

Lemma problem_framing q cl p :
  ref_framing q (problem_reply (req_method q) cl p).
Proof.
  constructor.
  - unfold no_cl,tunnel. destruct p; destruct (bytes_eqb _ s_CONNECT); discriminate.
  - intros H; exfalso; apply H; destruct p, cl; reflexivity.
  - intros H; exfalso; apply H; destruct p, cl; reflexivity.
  - destruct p, cl; apply Nat.le_0_l.
  - intros _ _. unfold rsp_kind. destruct (tunnel _ _); [discriminate|].
    unfold no_body. destruct (bytes_eqb _ s_HEAD), p, cl; discriminate.
Qed.

Theorem reply_framing q cl r w k : reply q cl = (r,w,k) ->
  ref_framing q r /\
  TrailerGen Should ref_defs (negb (is_nil_list (field_values s_transfer_encoding (rsp_fields r))))
    (fun _ => false) (rsp_fields r) (rsp_trailers r).
Proof.
  unfold reply. destruct (policy q) as [p|].
  - intros [= <- <- <-]. split; [apply problem_framing|].
    apply no_trailers, lines_ok_iff. destruct p, cl; vm_compute; reflexivity.
  - destruct (bytes_eqb (req_method q) s_CONNECT) eqn:C.
    + intros [= <- <- <-]. split; [apply empty_ok_framing; auto|].
      apply no_trailers, lines_ok_iff. reflexivity.
    + destruct (can_upgrade q).
      * intros [= <- <- <-]. split; [apply upgrade_framing|].
        apply no_trailers, lines_ok_iff. reflexivity.
      * destruct (bytes_eqb (req_method q) s_HEAD) eqn:H.
        -- intros [= <- <- <-]. split; [apply empty_ok_framing; auto|].
           apply no_trailers, lines_ok_iff. destruct cl; reflexivity.
        -- destruct (_ && _) eqn:T; intros [= <- <- <-]; split.
           ++ apply chunk_response_framing; [|assumption].
              apply andb_true_iff in T as [_ V]. now apply Nat.leb_le.
           ++ exact (chunk_response_trailers cl (echo_body q)).
           ++ now apply echo_framing.
           ++ apply no_trailers, lines_ok_iff. destruct cl; reflexivity.
Qed.

(** Relate the fields above to the actual wire and the builder's checks.
    The host must be a valid field value as written, including its trim. *)
Definition client_chunk_wire m t h b expect up :=
  make_request m t h (chunk_extra expect up) true b trailers.
Definition client_chunk_message m t h b expect up :=
  mkRequest m t (1,1) (client_fields h expect up) b trailers.

Lemma client_chunk_octets m t h b expect up :
  matches method_r m -> matches request_target t -> target_ok strict m t = true ->
  bytes_eqb m s_CONNECT = false ->
  field_ok (s_host,h) = true -> matchb host_value h = true ->
  ReqOctets strict (client_chunk_wire m t h b expect up)
    (client_chunk_message m t h b expect up) false.
Proof.
  intros M T A C F H.
  set (fs := client_fields h expect up).
  assert (L : forallb field_ok fs = true).
  { unfold fs, client_fields. cbn [forallb]. rewrite F. destruct expect, up; reflexivity. }
  assert (Host : host_ok 1 fs = true).
  { unfold host_ok. replace (field_values s_host fs) with [h] by (destruct expect, up; reflexivity).
    cbn [forallb]. rewrite H. reflexivity. }
  assert (TE : field_values s_transfer_encoding fs = [s_chunked]) by (destruct expect, up; reflexivity).
  assert (CL : field_values s_content_length fs = []) by (destruct expect, up; reflexivity).
  split; [destruct m; discriminate|]. intros z.
  replace (client_chunk_wire m t h b expect up ++ z) with
    ((m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
     (flat_map ser_field fs ++ CRLF_b ++ encode_chunks [b] trailers ++ z)).
  2: { unfold client_chunk_wire, make_request, ser. cbn [req_method req_target req_fields req_body].
       repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  eapply R_intro with (forced:=negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0)).
  - assert (V : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
    eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method M)|].
      constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_target T)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version V)].
    + exact (RL_strict strict m t s_HTTP11 M T V).
    + exact (ser_fields_ok fs None [] true (encode_chunks [b] trailers ++ z) eq_refl L).
  - reflexivity.
  - exact A.
  - exact Host.
  - exact (conn_noctl_fields fs L).
  - unfold ReqBody. rewrite C. apply B_chunked.
    + rewrite TE. discriminate.
    + rewrite TE. discriminate.
    + rewrite TE. change (Forall (matches transfer_coding) [s_chunked]). constructor; [apply matchb_spec; reflexivity|constructor].
    + rewrite TE. reflexivity.
    + rewrite CL. contradiction.
    + discriminate.
    + rewrite TE. intros N; exfalso; apply N; reflexivity.
    + rewrite TE. discriminate.
    + rewrite TE. discriminate.
    + pose proof (chunks_productive [b] trailers z eq_refl) as D.
      cbn [List.concat app] in D. rewrite app_nil_r in D. exact D.
  - intros _. split; [rewrite CL; reflexivity|destruct expect, up; reflexivity].
Qed.

Theorem build_chunk_fields m t h b expect up :
  matches method_r m -> matches request_target t -> target_ok strict m t = true ->
  bytes_eqb m s_CONNECT = false ->
  field_ok (s_host,h) = true -> matchb host_value h = true ->
  let q := client_chunk_message m t h b expect up in
  exists u n, build m t h b true expect up = Some (u,n) /\
    ReqOctets strict u q false /\ ref_trailers (req_fields q) (req_trailers q).
Proof.
  intros M T A C F H q.
  pose proof (client_chunk_octets m t h b expect up M T A C F H) as U.
  destruct (check_q_productive _ _ _ U) as (a & E & R).
  exists (client_chunk_wire m t h b expect up).
  destruct (checked_q _ _ E) as (cl & _ & Q).
  assert (G : req_fields a = client_fields h expect up).
  { destruct U as [_ P]. specialize (P []). specialize (Q []).
    inversion P; inversion Q; subst; cbn [req_fields]. eapply head_exact; eassumption. }
  assert (V : field_values s_host (client_fields h expect up) = [h])
    by (destruct expect, up; reflexivity).
  destruct R as (D & I & _ & _ & J & _).
  cbn [client_chunk_message req_method req_target req_body] in D,I,J.
  unfold build. change (make_request _ _ _ _ _ _ _) with (client_chunk_wire m t h b expect up).
  rewrite E,G,V, <- D, <- I, <- J.
  assert (Refl : forall x, bytes_eqb x x = true) by (intros x; apply bytes_eqb_eq; reflexivity).
  cbn [bytes_list_eqb]. rewrite !Refl.
  eexists. split; [reflexivity|]. split; [exact U|apply chunk_request_trailers].
Qed.

Corollary early_reply_framing x r cl : early_reply x = Some (r,cl) ->
  forall q, ref_framing q r.
Proof.
  unfold early_reply. destruct (preview x) as [a|]; [|discriminate].
  destruct (connect_payload a) eqn:C.
  - intros [= <- <-] q. unfold head_refusal.
    assert (M : req_method a = s_CONNECT).
    { unfold connect_payload in C. apply andb_true_iff in C as [C _]. now apply bytes_eqb_eq. }
    rewrite M. constructor.
    + unfold no_cl,tunnel. destruct (bytes_eqb _ s_CONNECT); discriminate.
    + intros H; exfalso; apply H; reflexivity.
    + intros H; exfalso; apply H; reflexivity.
    + apply Nat.le_0_l.
    + intros _ _. unfold rsp_kind. destruct (tunnel _ _); try discriminate; destruct (no_body _ _); discriminate.
  - destruct (_ && _); [|destruct (expects_continue a); [|discriminate]];
      intros [= <- <-] q; [apply early413_framing|apply interim100_framing].
Qed.

Lemma known_length_chunk_request h expect up :
  ~ ReqFraming Should true true (client_fields h expect up).
Proof.
  intros R. apply (qf_length _ _ _ _ R ltac:(exact I) eq_refl).
  destruct expect, up; reflexivity.
Qed.
