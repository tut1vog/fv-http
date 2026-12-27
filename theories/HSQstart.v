(** * HS491–HS493: where the content starts, taken from the execution

    F214: [HSOne.qvf] gives both components' request views the same body
    start, through an outside function [g : request -> nat], so "the same
    request value has the same content start" holds by definition and not
    by any property of the octets.  [RField5]'s F177 says what [qs] is:
    the start of the content relative to the start of the message **as
    the component framed it**.  This file takes that number from the
    execution on each side and compares the two.

    - [HeadStart p x n]: parsing [x] under [p], the head takes the first
      [n] octets.  It is unique on fixed octets ([head_start_one]), and
      the same under [strict] and [lenient_req] ([head_start_sl]), so it
      does not depend on which of the two profiles framed the message.
    - [SentStart k i n]: the client's own framing of its [i]th request,
      read off the octets it wrote ([HFOctets.ReqOctets] inside
      [HSJoint.WriteSpan]).
    - [TookStart d s i n]: the server's own parse of the [i]th request it
      read ([Spec.Req] inside [HSJoint.ReadSpan]).
    - [start_agree] (HS493): on a joint run the two numbers are equal.
      Neither side is given the other's: the writer's comes from
      [c_out k ++ c_left k], the reader's from [s_all s], and the proof
      goes through [HSJoint.conn_span_match] (the intervals coincide) and
      [HFOctets.req_one_cut] (one cut of the same octets).

    What this does not do: it does not show that the number is a function
    of the request *value*, which is what [HSOne.qvf] assumes.  It gives
    the per-index value from the run and, for the runs HS-V-B uses, the
    fixed function that is faithful on them ([ser_start], [gu_start]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint HSDomain HSMain HSOct HSTrip HSJoint HSSpec HSAnswer HSRefuse HSSpan HSParse HSFixed HSHccFix HSProjReq RCore5 RField5 HSQview HFMultiEx HSProjEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The head's share of a message, from the octets *)

Definition HeadStart (p : Profile) (x : bytes) (n : nat) : Prop :=
  exists rl fs x1, Head p x rl fs x1 /\ n + length x1 = length x.

Lemma head_start_one p x n n' : HeadStart p x n -> HeadStart p x n' -> n = n'.
Proof.
  intros (rl & fs & x1 & H & E) (rl' & fs' & x2 & H' & E').
  destruct (head_one p x rl fs x1 rl' fs' x2 H H') as (_ & _ & <-). lia.
Qed.

Lemma head_start_sl x n n' : HeadStart strict x n -> HeadStart lenient_req x n' -> n = n'.
Proof.
  intros (rl & fs & x1 & H & E) Hl.
  exact (head_start_one lenient_req x n n' (ex_intro _ rl (ex_intro _ fs (ex_intro _ x1 (conj (head_strict_lenient _ _ _ _ H) E)))) Hl).
Qed.

(** The head's share does not change when more octets follow. *)
Lemma head_start_more p x z n : HeadStart p x n -> HeadStart p (x ++ z) n.
Proof.
  intros (rl & fs & x1 & H & E).
  destruct (head_cut _ _ _ _ _ H) as (u & Ex & _ & G).
  exists rl, fs, (x1 ++ z). split.
  - rewrite Ex, <- app_assoc. exact (G (x1 ++ z)).
  - rewrite !length_app. lia.
Qed.

Lemma req_head_start p x q x' cl : Req p x q x' cl -> exists n, HeadStart p x n.
Proof.
  intros R. destruct R as [x0 m t maj minor fs x1 body tr x1' forced close H _ _ _ _ _ _].
  destruct (head_cut _ _ _ _ _ H) as (u & Ex & _ & _).
  exists (length u), (m, t, (maj, minor)), fs, x1.
  split; [exact H|rewrite Ex, length_app; reflexivity].
Qed.

(** ** HS491: the sending side's content start *)

Definition SentStart (k : cconn) (i n : nat) : Prop :=
  exists u ui q cl rest,
    nth_error (c_sent k) i = Some q /\
    c_out k ++ c_left k = u ++ ui ++ rest /\
    Texts (firstn i (c_sent k)) u /\
    ReqOctets strict ui q cl /\
    HeadStart strict ui n.

Theorem sent_start_exists c d k s i q : JRun c d jfresh (k, s) ->
  nth_error (c_sent k) i = Some q -> exists n, SentStart k i n.
Proof.
  intros R Nq.
  destruct (conn_write_at c d k s i q R Nq) as (u & ui & q0 & cl & rest & Nq0 & Ec & T & U & _ & _).
  destruct U as (Nn & RU). pose proof (RU []) as Rq. rewrite app_nil_r in Rq.
  destruct (req_head_start _ _ _ _ _ Rq) as (n & Hs).
  exists n, u, ui, q0, cl, rest. split; [exact Nq0|]. split; [exact Ec|].
  split; [exact T|]. split; [exact (conj Nn RU)|exact Hs].
Qed.

Theorem sent_start_det k i n n' : SentStart k i n -> SentStart k i n' -> n = n'.
Proof.
  intros (u & ui & q & cl & rest & Nq & Ec & T & U & Hs)
         (u' & ui' & q' & cl' & rest' & Nq' & Ec' & T' & U' & Hs').
  assert (Eu : u = u') by (apply (texts_unique (firstn i (c_sent k)) u u' (ui ++ rest) (ui' ++ rest') T T'); rewrite <- Ec; exact Ec').
  subst u'.
  assert (Eq : ui ++ rest = ui' ++ rest') by (apply (app_inv_head u); rewrite <- Ec; exact Ec').
  destruct U as (_ & RU). destruct U' as (_ & RU').
  pose proof (RU rest) as X1. pose proof (RU' rest') as X2. rewrite Eq in X1.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ X1 X2) as (Er & _).
  assert (Eui : ui = ui') by (rewrite Er in Eq; exact (app_inv_tail _ _ _ Eq)).
  subst ui'. exact (head_start_one strict ui n n' Hs Hs').
Qed.

(** ** HS492: the reading side's content start *)

Definition TookStart (d : scfg) (s : sconn) (i n : nat) : Prop :=
  exists u y q' r c',
    s_all s = u ++ y /\
    Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (firstn i (s_log s)) Reading y /\
    nth_error (s_log s) i = Some (Took q') /\
    Req lenient_req y q' r c' /\
    HeadStart lenient_req y n.

Theorem took_start_exists c d k s i q' : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some (Took q') -> exists n, TookStart d s i n.
Proof.
  intros R Nl.
  destruct (conn_read_at c d k s i q' R Nl) as (u & y & q0 & r & c0 & Es & Sq & N & Rq & _ & _).
  destruct (req_head_start _ _ _ _ _ Rq) as (n & Hs).
  exists n, u, y, q0, r, c0. split; [exact Es|]. split; [exact Sq|].
  split; [exact N|]. split; [exact Rq|exact Hs].
Qed.

Theorem took_start_det d s i n n' : TookStart d s i n -> TookStart d s i n' -> n = n'.
Proof.
  intros (u & y & q & r & cl & Es & Sq & N & Rq & Hs)
         (u' & y' & q' & r' & cl' & Es' & Sq' & N' & Rq' & Hs').
  assert (Ey : y = y') by exact (sequence_reading_det _ _ _ _ _ _ _ Sq Sq').
  subst y'. exact (head_start_one lenient_req y n n' Hs Hs').
Qed.

(** ** HS493: the two sides agree *)

Theorem start_agree c d k s i n n' : JRun c d jfresh (k, s) ->
  SentStart k i n -> TookStart d s i n' -> n = n'.
Proof.
  intros R (u & ui & q & cl & rest & Nq & Ec & T & U & Hs)
           (u1 & y & q' & r & c' & Es & Sq & N & Rq & Hs').
  (* the two intervals coincide *)
  assert (W : WriteSpan k i (length u) (length u + length ui))
    by (exists u, ui, q, cl, rest; split; [exact Nq|]; split; [exact Ec|]; split; [exact T|]; split; [exact U|]; split; reflexivity).
  assert (Rd : ReadSpan d s i (length u1) (length (s_all s) - length r))
    by (exists u1, y, q', r, c'; split; [exact Es|]; split; [exact Sq|]; split; [exact N|]; split; [exact Rq|]; split; reflexivity).
  destruct (conn_span_match c d k s i (length u1) (length (s_all s) - length r) (length u) (length u + length ui) R Rd W) as (Ea & Eb).
  (* the reader's message octets *)
  destruct (proj1 (req_octets lenient_req y q' r c') Rq) as (u2 & Ey & _).
  assert (Elen : length (s_all s) = length u1 + length y) by (rewrite Es, length_app; reflexivity).
  assert (Ery : length y = length u2 + length r) by (rewrite Ey, length_app; reflexivity).
  assert (Eui : length u2 = length ui) by lia.
  (* the client's stream, split the same way on both sides *)
  destruct (conn_ends _ _ _ _ R) as (_ & _ & (bb & B) & _).
  assert (Eall : c_out k ++ c_left k = u1 ++ (y ++ bb ++ c_left k))
    by (rewrite B, Es, <- !app_assoc; reflexivity).
  assert (E1 : u1 ++ (y ++ bb ++ c_left k) = u ++ (ui ++ rest)) by (rewrite <- Eall; exact Ec).
  destruct (app_split_len u1 _ u _ Ea E1) as (_ & E2).
  rewrite Ey, <- !app_assoc in E2.
  destruct (app_split_len u2 _ ui _ Eui E2) as (Eu2 & _).
  subst u2.
  (* the writer's head, seen on the reader's octets *)
  assert (Hy : HeadStart strict y n) by (rewrite Ey; exact (head_start_more strict ui r n Hs)).
  exact (head_start_sl y n n' Hy Hs').
Qed.

(** ** The fixed function, and the runs HS-V-B uses

    The alternative F214 allows: show that the executed start is the one
    a fixed function gives, and say where that holds.  [qstart] is that
    function — the serialiser's head, [H1Ser.ser] minus the content — and
    it is the executed start on the octets the HS-V-B witnesses write.
    It is not claimed for every request value: a component may frame the
    same value with other octets, and then its own start is the one
    [SentStart] reads off those octets. *)

Definition qstart (q : request) : nat := length (ser q) - length (req_body q).

Lemma gu_head_start : HeadStart strict gu (qstart gq).
Proof.
  exists (req_method gq, req_target gq, (1, 1)), (req_fields gq), (req_body gq).
  split.
  - apply (head_loop_sound strict (S (length gu))). vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Theorem one_sent_start : SentStart one_done_k 0 (qstart gq).
Proof.
  exists [], gu, gq, false, []. cbn [c_sent c_out c_left one_done_k nth_error app firstn].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact X_none|]. split; [exact gu_octets|exact gu_head_start].
Qed.

(** A request with a content, so that the start is an interior offset:
    the client's own octets put the content after the head, and the
    number is neither [0] nor the whole message. *)
Definition pq : request :=
  mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Content-Length", B "3")] (B "abc") [].

Lemma pq_octets : ReqOctets strict (ser pq) pq false.
Proof.
  split; [vm_compute; discriminate|].
  intros z. exact (ser_roundtrip pq z ltac:(vm_compute; reflexivity)).
Qed.

Lemma pq_head_start : HeadStart strict (ser pq) (qstart pq).
Proof.
  exists (req_method pq, req_target pq, (1, 1)), (req_fields pq), (req_body pq).
  split.
  - apply (head_loop_sound strict (S (length (ser pq)))). vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma pq_start_interior : 0 < qstart pq /\ qstart pq < length (ser pq).
Proof. vm_compute. split; lia. Qed.

(** ** What the two executed starts give the candidate

    With the start taken from each side's own octets, the two request
    views still agree on [RField5.qs] — and now because the numbers were
    proved equal ([start_agree]), not because one function produced both.
    The rest of [RField5.qok] is HS-V-A's ([HSQview.qv_qok]), on the
    [SpRun.req_sim] the run itself gives ([HFConn.conn_requests]). *)

Theorem start_views c d k s i n n' q' cx : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some (Took q') -> SentStart k i n -> TookStart d s i n' ->
  exists q, nth_error (c_sent k) i = Some q /\
    (QN q -> QN q' -> qok (qv_of cx n q) (qv_of cx n' q')) /\ n = n'.
Proof.
  intros R Nl Sw Sr.
  assert (En : n = n') by exact (start_agree c d k s i n n' R Sw Sr).
  destruct (conn_requests c d k s i q' R Nl) as (q & Nq & Sim & _).
  exists q. split; [exact Nq|]. split; [|exact En].
  intros Nv Nv'. rewrite <- En. exact (qv_qok cx n q q' Sim Nv Nv').
Qed.
