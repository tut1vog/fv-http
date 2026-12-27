(** Nonempty common domain for all six directions. H1 and H3 exchange
    arbitrary DATA allowed by their length encoding, H2 is exhibited
    symbolically for each byte, without assuming successful conversion. *)
From Stdlib Require Import List Bool Arith Strings.String.
From FvHttp Require Import H2Wire H2Frame H2State H2Send H2Msg H2Enc H2Resp
    H3Wire H3Send H3Msg H3Stream2 RefH2 RefH2Proof RefH3 RefCore RefAdequacy RefRound
    RefBridge RefBridgeWire HFProcessing HFReceive.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.
Local Abbreviation length := List.length.

Definition job s b := Query (B "POST") (scheme s) (B "a") (B "/") [] b.
Definition ok b := Reply 200 [] b.
Definition encodable v s b :=
  (exists x, write_query v s (job s b) = Some x /\ read_query v s x = Some (job s b)) /\
  (exists y, write_reply v (B "POST") (ok b) = Some y /\ read_reply v (B "POST") y = Some (ok b)).

Theorem one_encodes s b : encodable 1 s b.
Proof.
  split.
  - exists (ser (post_query b)).
    pose proof (proj1 (arbitrary_body b)) as A.
    split.
    + change (to1 s (job s b) = Some (ser (post_query b))). unfold to1. change (pack1 (job s b)) with (post_query b).
      unfold post_query. rewrite A. destruct s; reflexivity.
    + change (parse1 s (ser (post_query b)) = Some (job s b)). unfold parse1, post_query.
      rewrite (checked_fixed _ _ _ _ A). destruct s; reflexivity.
  - set (r := pack1r (ok b)).
    assert (O : rser_ok (B "POST") r = true).
    { unfold rser_ok,rframe_ok,r,pack1r,ok. cbn [rsp_fields rsp_status rsp_body payload status lines].
      rewrite dec_cl_ok by reflexivity.
      assert (F : field_ok (s_content_length,H1Ser.dec (length b)) = true).
      { unfold field_ok. cbn [fst snd]. rewrite dec_flr, dec_trim, (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity. }
      cbn [forallb]. rewrite F. reflexivity. }
    exists (rser r). split.
    + unfold write_reply,to1r. fold r. rewrite O. reflexivity.
    + destruct (check_r_productive _ _ _ _ (octets_of _ _ O)) as (u & c & C & _).
      pose proof (proj2 (checked_r _ _ _ _ C false) []) as U. rewrite app_nil_r in U.
      pose proof (rser_roundtrip _ _ false [] O) as R. rewrite app_nil_r in R.
      pose proof (strict_response_unique _ _ _ _ _ _ _ _ _ R eq_refl U) as E.
      change (parse1r (B "POST") (rser r) = Some (ok b)). unfold parse1r. rewrite C,E. reflexivity.
Qed.

Theorem three_encodes s b : vi_ok (length b) = true -> encodable 3 s b.
Proof.
  intros V. split.
  - assert (A : exists w, ref3_emit (section (job s b)) b = Some w).
    { destruct s. all: eapply ref3_emit_total; [vm_compute; reflexivity|reflexivity|exact V]. }
    destruct A as (w & E). exists w. split.
    + destruct s; exact E.
    + destruct (ref3_emit_ok _ _ _ E) as (h & D & F & G).
      cbn [read_query]. unfold ref3_read. rewrite G. unfold h3_read. rewrite F.
      cbn [n_header n_data n_trailer]. rewrite D.
      pose proof (proj2 (proj2 (proj2 (to23_sound (job s b) (section (job s b)) b
        ltac:(destruct s; reflexivity))))) as R.
      change p_h3 with mp_strictest. rewrite R. destruct s; reflexivity.
  - destruct (ref3_response_total _ V) as (w & E). exists w. split.
    + exact E.
    + destruct (ref3_emit_ok _ _ _ E) as (h & D & F & G).
      cbn [read_reply]. unfold ref3_read_response. rewrite G,F. cbn [n_header n_trailer n_data].
      rewrite D. unfold accept_resp,project_resp. cbn [List.concat]. rewrite app_nil_r. reflexivity.
Qed.

Lemma two_one role fs b :
  frames h2_limit (flat_map h2_wire (h2_block 1 fs b)) = WOk (h2_block 1 fs b) ->
  send_run_ok (ss0 role) StOpen H2Frame.CNone (h2_block 1 fs b) = true ->
  forallb short fs = true ->
  encode role 2 (Some (fs,b)) =
    Some (emit_preface role [] ++ flat_map h2_wire (h2_block 1 fs b)).
Proof.
  intros F W S. unfold encode,h2_write.
  rewrite S,W,F,(proj2 (frames_same _ _) eq_refl). reflexivity.
Qed.

Lemma exact2_ok r x y : h2_incoming r x = Some y ->
  h2_prefix r x = Some y ->
  (match frames h2_limit y with WOk fs => forallb (fun f => f_sid f <=? 1) fs
   | _ => false end) = true ->
  exact2 r x = true.
Proof.
  intros I P F. unfold exact2. rewrite I,P,(proj2 (bytes_eqb_eq _ _) eq_refl). exact F.
Qed.

Theorem two_encodes b : encodable 2 false [b].
Proof.
  split.
  - set (fs := section (job false [b])).
    set (x := emit_preface RClient [] ++ flat_map h2_wire (h2_block 1 fs [b])).
    exists x. split.
    + change (encode RClient 2 (Some (fs,[b])) = Some x).
      apply two_one; vm_compute; reflexivity.
    + assert (X : exact2 RServer x = true).
      { apply (exact2_ok _ _ (emit_preface RServer [] ++ flat_map h2_wire (h2_block 1 fs [b]))); vm_compute; reflexivity. }
      cbn [read_query]. rewrite X. vm_compute. reflexivity.
  - set (fs := [st_ n200]).
    set (x := emit_preface RServer [] ++ flat_map h2_wire (h2_block 1 fs [b])).
    exists x. split.
    + change (encode RServer 2 (Some (fs,[b])) = Some x).
      apply two_one; vm_compute; reflexivity.
    + assert (X : exact2 RClient x = true).
      { apply (exact2_ok _ _ x); vm_compute; reflexivity. }
      cbn [read_reply]. rewrite X. vm_compute. reflexivity.
Qed.

Definition exchange src dst s b :=
  exists x y w v,
    read_query src s x = Some (job s b) /\
    bridge_request_as src dst s x = Some y /\ read_query dst s y = Some (job s b) /\
    read_reply dst (B "POST") w = Some (ok b) /\
    bridge_response dst src (B "POST") w = Some v /\ read_reply src (B "POST") v = Some (ok b).

Lemma encodes_exchange src dst s b : encodable src s b -> encodable dst s b -> exchange src dst s b.
Proof.
  intros [(x & _ & X) (v & V & T)] [(y & Y & G) (w & _ & W)].
  exists x,y,w,v. split; [exact X|]. split.
  - apply request_conversion. exists (job s b). auto.
  - split; [exact G|]. split; [exact W|]. split; [|exact T].
    apply response_conversion. exists (ok b). auto.
Qed.

Theorem h1_h3_exchange s b : vi_ok (length b) = true ->
  exchange 1 3 s b /\ exchange 3 1 s b.
Proof.
  intros V. split; apply encodes_exchange; auto using one_encodes,three_encodes.
Qed.

Theorem all_pairs src dst b :
  In src [1;2;3] -> In dst [1;2;3] -> exchange src dst false [b].
Proof.
  assert (E : forall v, In v [1;2;3] -> encodable v false [b]).
  { intros v [<-|[<-|[<-|[]]]]; [apply one_encodes|apply two_encodes|apply three_encodes; reflexivity]. }
  auto using encodes_exchange.
Qed.
