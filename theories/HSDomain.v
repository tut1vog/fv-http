(** * HS04-HS06 (file HSDomain): standard-compliant HTTP/1.1 hops, and the observation map to SD 1.0

    HS (HTTP Standard Safety) asks whether an execution in which every
    participant follows the HTTP standard can exhibit request smuggling in
    the sense of the frozen SD 1.0 ([SDCore.ChainSmuggling]).  This file
    fixes, for HTTP/1.1, what one compliant hop is and how it is observed.
    Nothing here uses a Profile, TD or an implementation model: the only
    imports are the RFC layer ([Spec], [Ambiguity]), the RFC writer
    ([H1Ser], [ReqFwd]) and the frozen SD carrier ([SDGeneric], [SDTrans],
    [SDGenericH1]).

    HS04, the domain of one hop (classification in [docs/hs-v1.md], HS04):
    - [WriterCompliant ws]: the sender writes the requests [ws] on the
      connection, each one by [ReqFwd.qser] and accepted by [qw_ok]: the
      strict request grammar, HTTP/1.1, exactly one Host, framing fields
      that agree with the framing actually used (Content-Length equal to
      the content length, or [Transfer-Encoding: chunked] without
      Content-Length), no CONNECT.  These are sender MUSTs of RFC 9112
      §3, §5, §6.1-§6.3, §7.1 and RFC 9110 §5.5, §7.2.  The canonical
      layout (single SP, no OWS, "name:value", no chunk extensions) is a
      *modeling restriction* of the sender: RFC-permitted sender choices
      outside it are not in the domain yet (HS-O1).
    - [ReaderCompliant be]: the recipient takes nothing from no input, and
      every request it takes is an RFC-permitted parse of the bytes in
      front of it, i.e. an accept of [Spec.Allowed], with the method,
      target and content of that parse and its remainder.  [Allowed] is
      the repository's RFC 9112 recipient relation; its correspondence to
      the RFC text is the "concept" edge of [docs/architecture.md] and is
      HS-O2.  A recipient may reject, wait or close at any point: those
      choices take no request and are all inside the domain.

    HS05, the observation map [pi]: the SD 1.0 HTTP/1.1 carrier is the
    byte offset on one connection ([SDGenericH1]).  Writer message [i] is
    the [i]-th write, [prev cs i, cs_i) with [cs = cums 0 ws]; reader
    message [j] is the [j]-th request the recipient takes, anchored where
    it starts reading it and covering the bytes it consumed for it
    ([rends]).  Consumption end and message end coincide ([ce = me]): an
    HTTP/1.1 recipient that takes a request consumes exactly its bytes.

    HS06, faithfulness of [pi]: it is computed from the execution alone
    (the writes and what the recipient's own parse leaves as remainder);
    no conclusion about boundaries is put into it.  [pi_reader_is_run]
    says the reader messages are exactly the offsets of the recipient's
    run; [pi_writer_is_writes] says the writer messages are exactly the
    writes; [pi_can_violate] shows that the same map does report a
    [BoundaryViolation] for a recipient that is not compliant, so [pi]
    does not presuppose the target property.

    The bridge from [ReaderCompliant] to [ReqFwd.faithful] is
    [reader_faithful]: by [Ambiguity.allowed_accept_iff] an RFC-permitted
    accept is a profile's accept, by [ReqFwd.qser_roundtrip] the strict
    profile reads the compliant write back, and by [Ambiguity.req_unique]
    two accepts on one input have the same remainder and the same request
    up to SP runs. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate.
Import ListNotations.

(** ** HS04: the compliant hop *)

Definition WriterCompliant (ws : list qwrite) : Prop := Forall qw_ok ws.

Definition ReaderCompliant (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists q c, Allowed x (OAccept q r c) /\ req_method q = m /\ req_target q = t /\ req_body q = b.

(** The request a compliant write carries. *)
Definition qw_req (w : qwrite) : request :=
  mkRequest (qw_m w) (qw_t w) (1, 1) (qw_fs w) (qw_body w) (qtr (qw_fr w)).

Lemma qw_req_strict w y : qw_ok w ->
  Req strict (qw_bytes w ++ y) (qw_req w) y (negb (persistent 1 (qw_fs w))).
Proof. intros (Hx & Hok & Hfr). exact (qser_roundtrip _ _ _ _ _ _ y Hx Hok Hfr). Qed.

(** Every RFC-permitted accept of a compliant write followed by anything
    stops at the end of the write and carries the written request. *)
Theorem allowed_on_write w y q r c : qw_ok w -> Allowed (qw_bytes w ++ y) (OAccept q r c) ->
  req_sim q (qw_req w) /\ r = y.
Proof.
  intros Hw HA. apply allowed_accept_iff in HA as (p & _ & _ & Hp).
  exact (req_unique p strict _ _ _ _ _ _ _ Hp (qw_req_strict w y Hw)).
Qed.

Theorem reader_faithful be : ReaderCompliant be -> faithful be.
Proof.
  intros [Hn Ha]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Ha _ _ _ _ _ E) as (q & c & HA & <- & <- & <-).
  destruct (allowed_on_write w y q r c Hw HA) as ((Hm & Ht & _ & _ & Hb & _) & ->).
  cbn in Hm, Ht, Hb. auto.
Qed.

(** Every profile whose relation is inside [Allowed] is a compliant
    recipient ([ws_colon] is a response-only choice, [Main.spec_sound]). *)
Theorem spec_reader_compliant q : ws_colon q = false -> ReaderCompliant (be_spec q).
Proof.
  intros Hw. split; [reflexivity|]. intros x m t b r E. unfold be_spec in E.
  pose proof (spec_sound q x Hw) as HA.
  destruct (spec q x) as [rq rest c|st|] eqn:S; try discriminate.
  injection E as <- <- <- <-. exists rq, c. auto.
Qed.

(** ** HS05: the observation map *)

Fixpoint cums (off : nat) (ws : list qwrite) : list nat :=
  match ws with
  | [] => []
  | w :: r => (off + length (qw_bytes w)) :: cums (off + length (qw_bytes w)) r
  end.

(** The ends of what the recipient takes, as offsets on the connection:
    it reads from [x], at offset [off]; a take leaves the remainder [r]
    and so consumed [length x - length r] bytes. *)
Fixpoint rends (be : backend) (fuel off : nat) (x : bytes) : list nat :=
  match fuel with
  | 0 => []
  | S f =>
      match be x with
      | Some (_, _, _, r) => (off + (length x - length r)) :: rends be f (off + (length x - length r)) r
      | None => []
      end
  end.

Definition pi_ends (ws : list qwrite) (be : backend) (fuel : nat) : list nat := rends be fuel 0 (qstream ws).

Definition pi (ws : list qwrite) (be : backend) (fuel : nat) : hop nat :=
  Hop (h1_w (cums 0 ws)) (h1_r (pi_ends ws be fuel) (pi_ends ws be fuel)).

(** ** HS06: what the map reads *)

Theorem pi_writer_is_writes ws be fuel : hw (pi ws be fuel) = h1_w (cums 0 ws).
Proof. reflexivity. Qed.

(** The recipient's run, one take at a time.  [startp off l j] is where
    take [j] starts when the run starts at [off]; at [off = 0] it is
    [prev l j]. *)
Definition startp (off : nat) (l : list nat) (j : nat) : nat :=
  match j with 0 => off | S j' => nth j' l 0 end.

Lemma startp_0 l j : startp 0 l j = prev l j.
Proof. destruct j; reflexivity. Qed.

Fixpoint takes (be : backend) (fuel : nat) (x : bytes) : list (bytes * bytes) :=
  match fuel with
  | 0 => []
  | S f => match be x with Some (_, _, _, r) => (x, r) :: takes be f r | None => [] end
  end.

Theorem pi_reader_is_run be fuel : forall off x,
  length (rends be fuel off x) = length (takes be fuel x) /\
  forall j, j < length (takes be fuel x) ->
    exists y r, nth_error (takes be fuel x) j = Some (y, r) /\
      nth j (rends be fuel off x) 0 = startp off (rends be fuel off x) j + (length y - length r).
Proof.
  induction fuel as [|f IH]; intros off x; [split; [reflexivity|cbn; lia]|].
  cbn [rends takes]. destruct (be x) as [[[[m t] b] r]|]; [|split; [reflexivity|cbn; lia]].
  destruct (IH (off + (length x - length r)) r) as [L H]. split; [cbn; rewrite L; reflexivity|].
  intros [|j] Lj.
  - exists x, r. split; [reflexivity|]. cbn. lia.
  - cbn in Lj. destruct (H j ltac:(lia)) as (y & r' & E & N). exists y, r'. split; [exact E|].
    cbn [nth startp]. rewrite N. destruct j as [|j]; reflexivity.
Qed.

(** ** Offsets *)

Lemma qw_bytes_nonempty w : 0 < length (qw_bytes w).
Proof. unfold qw_bytes, qser. rewrite length_app. cbn. lia. Qed.

Lemma qstream_cons w ws : qstream (w :: ws) = qw_bytes w ++ qstream ws.
Proof. reflexivity. Qed.

Lemma cums_length off ws : length (cums off ws) = length ws.
Proof. revert off. induction ws as [|w ws IH]; intros off; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma cums_gt ws : forall off i, i < length ws -> off < nth i (cums off ws) 0.
Proof.
  induction ws as [|w ws IH]; intros off i L; cbn in L; [lia|].
  pose proof (qw_bytes_nonempty w). destruct i as [|i]; cbn [cums nth]; [lia|].
  pose proof (IH (off + length (qw_bytes w)) i ltac:(lia)). lia.
Qed.

Lemma cums_incr ws : forall off, Incr (cums off ws).
Proof.
  induction ws as [|w ws IH]; intros off j Lj; cbn [cums length] in *; [lia|].
  pose proof (qw_bytes_nonempty w). rewrite cums_length in Lj.
  destruct j as [|j]; [cbn; lia|].
  cbn [prev nth]. destruct j as [|j].
  - apply cums_gt. lia.
  - pose proof (IH (off + length (qw_bytes w)) (S j) ltac:(rewrite cums_length; lia)) as I.
    cbn [prev] in I. exact I.
Qed.

Lemma prev_firstn_lt (l : list nat) k j : j < k -> prev (firstn k l) j = prev l j.
Proof.
  intros L. destruct j as [|j]; [reflexivity|]. cbn [prev]. rewrite nth_firstn.
  destruct (Nat.ltb_spec j k); [reflexivity|lia].
Qed.

Lemma nth_firstn_lt' (l : list nat) k j : j < k -> nth j (firstn k l) 0 = nth j l 0.
Proof. intros L. rewrite nth_firstn. destruct (Nat.ltb_spec j k); [reflexivity|lia]. Qed.

Lemma incr_firstn l k : Incr l -> Incr (firstn k l).
Proof.
  intros I j Lj. rewrite length_firstn in Lj.
  rewrite prev_firstn_lt, nth_firstn_lt' by lia. apply I. lia.
Qed.

(** ** The recipient follows the writes *)

(** Under faithfulness the recipient's ends are a prefix of the writer's:
    it takes the first [k] writes, one each, and then stops. *)
Theorem rends_prefix be : faithful be -> forall ws, Forall qw_ok ws -> forall fuel off,
  exists k, k <= length ws /\ rends be fuel off (qstream ws) = firstn k (cums off ws).
Proof.
  intros [Hn Hf] ws Hws fuel. revert ws Hws. induction fuel as [|f IH]; intros ws Hws off.
  - exists 0. split; [lia|reflexivity].
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [rends qstream flat_map]. rewrite Hn. reflexivity.
    + inversion Hws as [|? ? Hw Hws']; subst. rewrite qstream_cons. cbn [rends].
      specialize (Hf w (qstream ws) Hw).
      destruct (be (qw_bytes w ++ qstream ws)) as [[[[m t] b] r]|] eqn:E.
      * destruct Hf as (_ & _ & _ & ->).
        replace (length (qw_bytes w ++ qstream ws) - length (qstream ws)) with (length (qw_bytes w))
          by (rewrite length_app; lia).
        destruct (IH ws Hws' (off + length (qw_bytes w))) as (k & Lk & Ek).
        exists (S k). split; [cbn; lia|]. rewrite Ek. reflexivity.
      * exists 0. split; [lia|reflexivity].
Qed.

(** ** HS09 (one hop): boundary integrity of a compliant hop *)

Theorem pi_boundary ws be fuel : WriterCompliant ws -> faithful be ->
  HopSI (pi ws be fuel) /\ Exclusive (hr (pi ws be fuel)).
Proof.
  intros Hws Hf.
  destruct (rends_prefix be Hf ws Hws fuel 0) as (k & Lk & Ek).
  unfold pi, pi_ends. rewrite Ek. set (cs := cums 0 ws).
  assert (Ic : Incr cs) by apply cums_incr.
  assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
  assert (Lc : length cs = length ws) by apply cums_length.
  split.
  - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij).
    apply in_seq in Ij. rewrite length_firstn in Ij.
    exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
    + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
    + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
      split; [reflexivity|]. intros u Hu. exact Hu.
  - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
    split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
    pose proof (Ie j Lj). lia.
Qed.

Corollary pi_no_violation ws be fuel : WriterCompliant ws -> ReaderCompliant be ->
  ~ BoundaryViolation (pi ws be fuel).
Proof.
  intros Hw Hr [V|V]; apply V; apply (pi_boundary ws be fuel Hw (reader_faithful be Hr)).
Qed.

(** ** HS06: the map does not presuppose the property *)

(** A recipient outside the domain: it takes the first byte as a request,
    whatever it is.  On a one-write stream the same [pi] reports a reader
    message that starts inside the write but ends before it ends, and then
    one that starts in the middle of the write: [~ HopSI]. *)
Definition be_byte : backend := fun x => match x with [] => None | _ :: r => Some ([], [], [], r) end.

Definition w_get : qwrite := mkQw hex [x47; x45; x54] [x2f] [([x48; x6f; x73; x74], [x61])] QLen [].

Lemma w_get_ok : qw_ok w_get.
Proof.
  split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. cbn. split; vm_compute; reflexivity.
Qed.

Theorem pi_can_violate : WriterCompliant [w_get] /\ ~ ReaderCompliant be_byte /\
  BoundaryViolation (pi [w_get] be_byte 2).
Proof.
  split; [constructor; [exact w_get_ok|constructor]|]. split.
  - intros Hr. pose proof (reader_faithful be_byte Hr) as [_ Hf].
    specialize (Hf w_get [] w_get_ok). vm_compute in Hf. destruct Hf as (H & _). discriminate H.
  - left. unfold HopSI, StructIntegrity. intros H.
    destruct (H (RM 1 (iv 1 2))) as (w & Iw & Ea & _).
    + vm_compute. right. left. reflexivity.
    + vm_compute in Iw. destruct Iw as [<-|[]]. vm_compute in Ea. discriminate Ea.
Qed.
