(** * SD219 (file HIResp): R7, which request a response answers

    First version of the requirement R7 of SD-II (docs/sd-ii-b-v1.md), for a
    connection without request identifiers (HTTP/1.1).  A candidate, not a
    frozen definition.

    The client sent requests [0 .. n-1] on one connection.  [r_for r] is the
    request the response [r] was made for ([None]: made for something the
    client did not send); [r_final r] says it is not a 1xx.  [assoc fin k n rs]
    is what RFC 9112 §9.2 tells the client to do: each response goes to the
    first outstanding request, which stays outstanding until the client sees a
    final response ([fin], what the client takes for final).

    [R7 fin n rs]: every response is given to a request, and to the one it
    was made for.  [Emits k n rs]: responses in request order, any number of
    interim ones before each final one.  [r7_iff_emits]: for a client that
    recognizes final responses, [R7] is exactly [Emits 0 n].

    Domain (SDII-F10).  [n] and the order of the requests are given, as if
    all were sent before the first response; one connection, up to where it
    is closed or stops being HTTP.  Not expressed: that a response comes
    after its request was sent, which requests are still waiting, what a
    close ends, and a switch of protocol (101, CONNECT).  [Emits] allows any
    prefix, so a missing response is not a violation here.

    Witnesses: [r7_interim] (a 100 before the final response is fine),
    [r7_swapped] (pipelined answers in the wrong order, on a request hop
    with [HopSI] and [Exclusive]: PH-42, side by side,
    not yet one joint execution), [r7_split] (an answer to a request
    the client did not send: PH-09, PH-23), [r7_interim_as_final] (PH-40). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDAudit.
Import ListNotations.

Record resp := Resp { r_for : option nat; r_final : bool }.

Fixpoint assoc (fin : resp -> bool) (k n : nat) (rs : list resp) : list (option nat * resp) :=
  match rs with
  | [] => []
  | r :: q => (if k <? n then Some k else None, r) :: assoc fin (if fin r then S k else k) n q
  end.

Definition Right (p : option nat * resp) : Prop := exists k, fst p = Some k /\ r_for (snd p) = Some k.
Definition R7 (fin : resp -> bool) (n : nat) (rs : list resp) : Prop := Forall Right (assoc fin 0 n rs).

Inductive Emits (n : nat) : nat -> list resp -> Prop :=
| em_nil k : Emits n k []
| em_interim k q : k < n -> Emits n k q -> Emits n k (Resp (Some k) false :: q)
| em_final k q : k < n -> Emits n (S k) q -> Emits n k (Resp (Some k) true :: q).

Lemma assoc_emits n rs : forall k, Forall Right (assoc r_final k n rs) <-> Emits n k rs.
Proof.
  induction rs as [|[f b] q IH]; intros k; [split; intros _; constructor|]. cbn [assoc r_final]. split.
  - intros H. inversion H as [|p l (k' & E & F) Hq]; subst. cbn [fst snd r_for] in E, F.
    destruct (Nat.ltb_spec k n) as [L|L]; [|discriminate E]. injection E as <-. subst f.
    destruct b; constructor; auto; apply IH; exact Hq.
  - intros H. inversion H as [|k0 q0 L Hq|k0 q0 L Hq]; subst;
      (constructor; [exists k; cbn [fst snd r_for]; destruct (Nat.ltb_spec k n); [auto|lia]|apply IH; exact Hq]).
Qed.

Theorem r7_iff_emits n rs : R7 r_final n rs <-> Emits n 0 rs.
Proof. apply assoc_emits. Qed.

Theorem r7_interim : R7 r_final 1 [Resp (Some 0) false; Resp (Some 0) true].
Proof. apply r7_iff_emits. repeat constructor. Qed.

Theorem r7_pipelined : R7 r_final 2 [Resp (Some 0) true; Resp (Some 1) true].
Proof. apply r7_iff_emits. repeat constructor. Qed.

(** The request hop [Hna] carries two requests, both read exactly. *)
Theorem r7_swapped :
  HopSI Hna /\ Exclusive (hr Hna) /\ length (hr Hna) = 2 /\ ~ R7 r_final 2 [Resp (Some 1) true; Resp (Some 0) true].
Proof.
  split; [exact (proj1 si_not_integrity)|]. split.
  - intros j k a b Ej Ek E. destruct j as [|[|[|j]]], k as [|[|[|k]]]; cbn in Ej, Ek; try discriminate; try reflexivity;
      injection Ej as <-; injection Ek as <-; discriminate E.
  - split; [reflexivity|]. intros H. apply r7_iff_emits in H. inversion H.
Qed.

Theorem r7_split : ~ R7 r_final 2 [Resp (Some 0) true; Resp None true; Resp (Some 1) true].
Proof. intros H. apply r7_iff_emits in H. inversion H as [| |k q L Hq]; subst. inversion Hq. Qed.

(** A client that takes a 100 for the final response gives the real one to the next request. *)
Theorem r7_interim_as_final :
  R7 r_final 2 [Resp (Some 0) false; Resp (Some 0) true] /\ ~ R7 (fun _ => true) 2 [Resp (Some 0) false; Resp (Some 0) true].
Proof.
  split; [apply r7_iff_emits; repeat constructor|].
  intros H. inversion H as [|p l _ Hq]; subst. inversion Hq as [|p' l' (k & E & F) _]; subst. cbn in E, F.
  injection E as <-. discriminate F.
Qed.
