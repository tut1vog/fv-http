(** A symbolic two-stream family. The payload octets are variables,
    not a fixed packet capture. *)
From Stdlib Require Import List Bool Arith Strings.String.
From FvHttp Require Import Bytes H2Wire H2Frame H2Send H2Msg H2Enc H2Resp RefH2 RefH2Proof.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.
Definition h2_pair a b : list h2_job := [(B "POST",B "a",B "/",[a]);(B "POST",B "b",B "/two",[b])].
Definition h2_round jobs :=
  match h2_open jobs with
  | None => None
  | Some x => match h2_serve x with
    | None => None
    | Some (ack,y) => h2_read jobs (h2_hello ++ ack ++ y)
    end end.
Lemma h2_validate r fs : frames h2_limit (flat_map h2_wire fs) = WOk fs ->
  send_run_ok (ss0 r) H2State.StOpen CNone fs = true ->
  h2_write r fs = Some (flat_map h2_wire fs).
Proof.
  intros E S. unfold h2_write. rewrite S,E,(proj2 (frames_same fs fs) eq_refl). reflexivity.
Qed.
Lemma pair_open a b :
  h2_open (h2_pair a b) = Some (emit_preface H2State.RClient [] ++ flat_map h2_wire (h2_jobs (h2_pair a b))).
Proof.
  assert (W : h2_write H2State.RClient (h2_jobs (h2_pair a b)) = Some (flat_map h2_wire (h2_jobs (h2_pair a b)))).
  { apply h2_validate; vm_compute; reflexivity. }
  unfold h2_open. rewrite W. vm_compute. reflexivity.
Qed.
Lemma pair_reply i b : i = 1 \/ i = 3 ->
  h2_reply (i,mkH2Req (B "POST") http_s (Some (if Nat.eqb i 1 then B "a" else B "b"))
    (if Nat.eqb i 1 then B "/" else B "/two") [] [b] []) =
  Some (flat_map h2_wire (h2_block i [st_ n200] [b])).
Proof.
  intros [-> | ->]; apply h2_validate; vm_compute; reflexivity.
Qed.
Definition pair_wire a b := emit_preface H2State.RClient [] ++ flat_map h2_wire (h2_jobs (h2_pair a b)).
Definition pair_request (i:nat) b := mkH2Req (B "POST") http_s
  (Some (if Nat.eqb i 1 then B "a" else B "b")) (if Nat.eqb i 1 then B "/" else B "/two") [] [b] [].
Definition settings_ack := h2_wire H2Settings.ack_frame.
Lemma pair_request_ok a b :
  h2_receive H2State.RServer [] h2_req (pair_wire a b) =
    Some (settings_ack,[(3,pair_request 3 b);(1,pair_request 1 a)]).
Proof. vm_compute. reflexivity. Qed.
Definition answer_wire i b := flat_map h2_wire (h2_block i [st_ n200] [b]).
Lemma pair_serve a b :
  h2_serve (pair_wire a b) = Some (settings_ack,answer_wire 3 b ++ answer_wire 1 a).
Proof.
  unfold h2_serve. rewrite pair_request_ok. cbn [h2_map].
  unfold pair_request. rewrite (pair_reply 3 b (or_intror eq_refl)),(pair_reply 1 a (or_introl eq_refl)).
  vm_compute. reflexivity.
Qed.
Lemma pair_read a b :
  h2_read (h2_pair a b) (h2_hello ++ settings_ack ++ (answer_wire 3 b ++ answer_wire 1 a)) =
    Some (settings_ack,[(3,200,[b]);(1,200,[a])]).
Proof. vm_compute. reflexivity. Qed.
Theorem h2_interleaved a b :
  h2_round (h2_pair a b) = Some (settings_ack,[(3,200,[b]);(1,200,[a])]).
Proof.
  unfold h2_round. rewrite pair_open. fold (pair_wire a b). rewrite pair_serve. apply pair_read.
Qed.
