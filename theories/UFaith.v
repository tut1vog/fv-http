(** * SD-II-V F264: PH-29 and PH-30 on faithful observations

    In [UMech.m30] and [UMech.m29_viol] hop B's write record is what the
    strict grammar delimits in the proxy's bytes.  The strict grammar
    rejects them, so the record is empty and marked complete: the origin's
    take has no written message, and the forwarded stream has no request on
    B ([XTwo.Dangling]).  By [UErr2.dangling_unfaithful] Dangling never holds
    on a faithful observation of a physical proxy, and the empty complete
    write record is itself unfaithful: the proxy did generate a message
    (its octets).  So those verdicts do not show a communication error.

    Here hop B is recorded faithfully: the proxy's write record holds the
    one message it generated, over all of its octets, with the view of the
    request it meant to forward ([UMech.req30], [req29]); the origin's read
    record holds its own take over the same octets.

    The read interval is shown by the parser's remainder, not by the
    stream's [SWait]: [SWait] also comes when the bytes left are too few for
    the next message ([swait_partial]: one request read, one octet left,
    still [SWait]).  F269:
    - PH-30 ([x30_exact]): the first parse of the proxy's 75 octets accepts
      and leaves nothing, so the origin consumed exactly [0, 75).
    - PH-29 ([x29_exact]): the origin's reader ([UMech.b_junk]) cuts the
      request line [l] (36 octets, up to CRLF) from the rest [t] (32
      octets), with [x29 = l ++ t]; keeps the first three tokens of [l]
      (19 octets); and parses that line followed by the same [t].  The
      parse of the rewritten input (51 octets) accepts and leaves nothing,
      so all of [t] is consumed, and the rewritten line is all of it.  That
      the 36 octets of [l] count as read is the reader's line cut itself:
      [cut_line] runs over [l] to the CRLF.  This, and the interval
      [0, 68) it gives, rests on the reader model [UMech.b_junk], which
      UMech supplies; it is stated as supplied here too.

    Supplied premises, stated: the proxy's generated instance has the view
    of the request it meant (the stream's fields and target as the HTTP/2
    request gave them); for PH-29 the octets the origin's junk-tolerant
    reader takes are those the proxy wrote, and its reading is the line cut
    and token keep of [UMech.junk_tolerant].

    - [f30], [f29]: the hop is well formed, faithful ([UErr.Faithful]),
      a v0.1 violation by Changed alone, and an independent error: the
      origin took the proxy's message for its exchange with another view
      ([UErr.EAlter]);
    - [f30_two], [f29_two]: the two-hop observation with that hop is a v0.1
      violation, and has no Dangling: the violation does not rest on the
      record checks. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require HFUri.
From FvHttp Require Import Bytes Spec Exec Stream Downgrade H2Msg H2Trans XOneView XOneH1B XOneH1Ex XOne XOneDec XTwo XTwoHF UErr UMech.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.
Local Notation s2b := HFUri.B.

Definition x30 : bytes := Eval vm_compute in serialize t_base (mk (s2b "GET") (s2b "/") fs30).
Definition x29 : bytes := Eval vm_compute in serialize t_base (mk m29 (s2b "/public") []).

(** PH-30: the first parse accepts and leaves no octet. *)
Lemma x30_exact : spec b_fold x30 = OAccept (nth 0 rd30 dreq) [] false /\ length x30 = 75.
Proof. split; vm_compute; reflexivity. Qed.

(** PH-29: the line cut, the rewritten input, and its parse leaving no octet. *)
Lemma x29_exact : let '(l, t) := cut_line x29 in
  x29 = l ++ t /\ junk_tolerant x29 = join_sp (firstn 3 (split_on SP l)) ++ t /\
  spec strict (junk_tolerant x29) = OAccept (nth 0 rd29 dreq) [] false /\
  length l = 36 /\ length t = 32 /\ length (junk_tolerant x29) = 51 /\ length x29 = 68.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** [SWait] alone says nothing about consumption: one request read, one
    octet left, still [SWait]. *)
Lemma swait_partial : stream b_fold (x30 ++ firstn 1 x30) = ([nth 0 rd30 dreq], SWait) /\
  spec b_fold (x30 ++ firstn 1 x30) = OAccept (nth 0 rd30 dreq) (firstn 1 x30) false.
Proof. split; vm_compute; reflexivity. Qed.

(** The request the proxy meant (PH-29): the stream's method and target. *)
Definition req29 : request :=
  mkRequest m29 (s2b "/public") (1, 1) [(s2b "host", s2b "a"); (s2b "content-length", s2b "0")] [] [].

(** Hop B, faithfully: one generated message over all the octets. *)
Definition fhop (n : nat) (q r : request) : hobs :=
  HObs (BDir [((0, n), Some 0, reqv q)] [((0, n), Some 0, reqv r)] None true true) (BDir [] [] None true true)
       [] [(0, Ended)] [] [(0, Ended)] [] External External false.
Definition fgt (q : request) : @gt hv := GT [Wr (0, 0) (Some 0) (reqv q)] (fun p => if Nat.eqb p 0 then Some (0, 0) else None).

Lemma fhop_faithful n q r : Faithful (rqs (xone (fhop n q r))) (fgt q).
Proof.
  split; [intros y Y; exact Y|split; [intros _ y Y; exact Y|split; [|repeat constructor; intros []]]].
  intros x i X S. cbn in X. destruct X as [<-|[]]. unfold srcof in S. cbn in S. rewrite !Nat.eqb_refl in S. cbn in S. injection S as <-. reflexivity.
Qed.

Lemma fhop_changed n q r : ~ hok (reqv q) (reqv r) -> Changed hok (rqs (xone (fhop n q r))).
Proof.
  intros N. exists (Rd 0 (Some 0) (srcof [((0, n), Some 0, reqv q)] (0, n)) (reqv r)), (Wr (0, 0) (Some 0) (reqv q)).
  split; [cbn; left; reflexivity|split; [cbn; left; reflexivity|split; [|split; [reflexivity|exact N]]]].
  unfold srcof. cbn. rewrite !Nat.eqb_refl. reflexivity.
Qed.

Lemma m29_intent' : ~ hok (reqv req29) (reqv (nth 0 rd29 dreq)).
Proof. intros (_ & M & _). specialize (M _ _ eq_refl eq_refl). vm_compute in M. discriminate M. Qed.

Theorem f30 : HWF (fhop 75 req30 (nth 0 rd30 dreq)) /\ Faithful (rqs (xone (fhop 75 req30 (nth 0 rd30 dreq)))) (fgt req30) /\
  HViol (fhop 75 req30 (nth 0 rd30 dreq)) /\ EAlter (rqs (xone (fhop 75 req30 (nth 0 rd30 dreq)))) (fgt req30).
Proof.
  assert (W : HWF (fhop 75 req30 (nth 0 rd30 dreq))) by hwf.
  pose proof (fhop_changed 75 _ _ m30_intent) as C. split; [exact W|split; [apply fhop_faithful|split]].
  - apply req_viol; [exact W|right; left; exact C].
  - exact (changed_err hok hok_refl _ _ (fhop_faithful _ _ _) C).
Qed.

Theorem f29 : HWF (fhop 68 req29 (nth 0 rd29 dreq)) /\ Faithful (rqs (xone (fhop 68 req29 (nth 0 rd29 dreq)))) (fgt req29) /\
  HViol (fhop 68 req29 (nth 0 rd29 dreq)) /\ EAlter (rqs (xone (fhop 68 req29 (nth 0 rd29 dreq)))) (fgt req29).
Proof.
  assert (W : HWF (fhop 68 req29 (nth 0 rd29 dreq))) by hwf.
  pose proof (fhop_changed 68 _ _ m29_intent') as C. split; [exact W|split; [apply fhop_faithful|split]].
  - apply req_viol; [exact W|right; left; exact C].
  - exact (changed_err hok hok_refl _ _ (fhop_faithful _ _ _) C).
Qed.

(** ** The two hops *)
Definition ftwo (v : view1) (n : nat) (q r : request) : two (@obs view1) hobs :=
  Two (ahop 1 v) (fhop n q r) [(1, 0)] true [] [] true [] [].

Lemma ftwo_nodangling v n q r : ~ Dangling J21 (ftwo v n q r).
Proof.
  intros (kA & kB & [E|[]] & [(_ & N)|(_ & N)]); injection E as <- <-; apply N; cbn; left; reflexivity.
Qed.

Theorem f30_two : TViol J21 (ftwo va30 75 req30 (nth 0 rd30 dreq)) /\ ~ Dangling J21 (ftwo va30 75 req30 (nth 0 rd30 dreq)).
Proof.
  destruct f30 as (_ & _ & (_ & C) & _). split; [|apply ftwo_nodangling].
  split; [twf|left; right; exact C].
Qed.

Theorem f29_two : TViol J21 (ftwo va29 68 req29 (nth 0 rd29 dreq)) /\ ~ Dangling J21 (ftwo va29 68 req29 (nth 0 rd29 dreq)).
Proof.
  destruct f29 as (_ & _ & (_ & C) & _). split; [|apply ftwo_nodangling].
  split; [twf|left; right; exact C].
Qed.
