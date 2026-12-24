(** * HS156-HS164 (file HSOct): the sender class described by octets

    Up to here every HS sender class is a class of writes: a record
    ([ReqFwd.qwrite], [HSSend.xwrite]) with a serialiser, or the byte
    predicate [HSSpec.SpecSends] read off the grammar.  The protocol
    semantics being built on the other side (HF-III-A, docs/hf-iii-a-v1.md)
    describes a client write differently: the octets [u] are what a request
    is *spelled* as, that is, [u] is not empty and on every stream [u ++ z]
    the strict reader takes the request [q] and leaves exactly [z].  This
    file takes that description as an HS sender class and proves the HS
    target on it.

    - [SendsOctets] repeats, word for word, the text of [HFOctets.ReqOctets],
      which is now in main (#649); [sends_octets_req_octets] (HS163)
      identifies the two, and [OctetSender] is written with the protocol
      line's own definition, so there is no second copy to drift.
    - [OctetSender u]: [u] spells some request to the strict reader, said
      with [HFOctets.ReqOctets] itself.
    - [hs_octet_no] (HS156): NO on the domain whose senders are
      [OctetSender] and whose recipients are [HSDomain.ReaderCompliant].
      The proof is [HSMain.hs_h1_reduction]; what it needs,
      [octet_sender_selfdelim], comes from [Ambiguity.req_unique] through
      [HSSend.selfdelim_of_req], so the reduction needs no new carrier
      argument.
    - [xw_octets], [xw_octet_sender] (HS157): every write of the OWS layer
      [HSSend.xw_ok] spells its request, so its bytes are an [OctetSender]
      message.  This is the sending-side correspondence HS-D6 asked for, in
      the direction HS can state: the strict writer class sits inside the
      octet class.
    - [octet_sender_get], [hs_octet_nonvacuous] (HS158): the domain is not
      empty, and an execution of it with two messages and the strict reader
      has no chain smuggling.
    - [h1v2_not_octets], [octets_not_h1v2] (HS159, HS160): the octet class
      and H1-v2 ([HSSend.RfcSends]) are incomparable.  [xw_ext] is an H1-v2
      write the strict reader rejects (501), so its bytes spell nothing;
      [u10] is "GET / HTTP/1.0" with no fields, which spells a request but
      is the bytes of no H1-v2 write (H1-v2 writes HTTP/1.1).  So the NO
      theorem on H1-v2 says nothing about octet senders, and this one says
      nothing about H1-v2: they are two domains, each with its own NO.
    - [hs_octet_boundary] (HS161): the carrier properties behind the NO,
      exposed in the form the protocol side states its single-exchange
      results in.
    - [octet_one_cut] (HS162): the class is prefix-free, which is the
      octet-level form of "one exchange ends in one place".
    - [octets_not_spec_sends] (HS164): one side of the comparison with
      [HSSpec.SpecSends] needs no syntactic inversion: [spec_sends_covered]
      sends every [SpecSends] message to an H1-v2 write, and [u10] is the
      bytes of none, so the octet class is not inside [SpecSends].  The
      other direction is still open.

    What is quantified over what (HS-F77).  The class [OctetSender] is a
    statement about *one* request write: those octets, under any suffix.
    [GCompliant] then asks [Forall OctetSender (gx_ws t k)], so the NO
    theorem covers every finite list of such writes, and the witness
    [t_oct] uses two messages: the quantification is not narrower than the
    older HS domains'.  What is not covered is the *connection*: several
    exchanges answered on one connection, persistent-connection lifetime,
    and which response belongs to which request.  The execution model is
    still HS's own [HSMain.gexec]; only the description of one write is
    borrowed, and [OctetSender] is not derived from any protocol execution
    relation here.  This file also says nothing about Expect timing or
    proxies. *)


From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HFOctets HSDomain HSMain HSSend HSSpec.
Import ListNotations.

Definition SendsOctets (p : Profile) (u : bytes) (q : request) (close : bool) : Prop :=
  u <> [] /\ forall z, Req p (u ++ z) q z close.

Definition OctetSender (u : bytes) : Prop := exists q c, ReqOctets strict u q c.

(** HS163: the two texts are the same statement, so nothing below depends on
    which one is read. *)
Theorem sends_octets_req_octets p u q c : SendsOctets p u q c <-> ReqOctets p u q c.
Proof. unfold SendsOctets, ReqOctets, Spells. split; exact (fun H => H). Qed.

Corollary octet_sender_sends u : OctetSender u <-> exists q c, SendsOctets strict u q c.
Proof.
  split; intros (q & c & H); exists q, c;
    [apply sends_octets_req_octets|apply sends_octets_req_octets]; exact H.
Qed.

Lemma octet_sender_selfdelim : SelfDelim bytes (fun x : bytes => x) OctetSender.
Proof.
  apply selfdelim_of_req. intros u y (q & c & _ & H). exists strict, q, c. exact (H y).
Qed.

Lemma octet_sender_nonempty : NonEmptyW bytes (fun x : bytes => x) OctetSender.
Proof.
  intros u (q & c & Hne & _). destruct u as [|b u]; [exfalso; exact (Hne eq_refl)|cbn [length]; lia].
Qed.

Theorem hs_octet_no : HSNo (GCompliant OctetSender) gx_n (gobs (fun x : bytes => x)).
Proof. exact (hs_h1_reduction _ _ _ octet_sender_selfdelim octet_sender_nonempty). Qed.

Corollary hs_octet_not_yes : ~ HSYes (GCompliant OctetSender) gx_n (gobs (fun x : bytes => x)).
Proof. apply hs_no_iff. exact hs_octet_no. Qed.

Theorem xw_octets w : xw_ok w ->
  SendsOctets strict (qw_bytes w) (xw_req w) (negb (persistent 1 (map trimf (qw_fs w)))).
Proof.
  intros Hw. split.
  - unfold qw_bytes, qser. destruct (qw_m w) as [|b u] eqn:Em; [|cbn [app]; discriminate].
    exfalso. destruct Hw as (_ & Hok & _). unfold xser_ok in Hok.
    rewrite !andb_true_iff in Hok. destruct Hok as [[[[[Hm _] _] _] _] _].
    apply matchb_spec in Hm. rewrite Em in Hm.
    exact (not_nullable_nonempty _ _ token_nn Hm eq_refl).
  - intros z. exact (xw_roundtrip w z Hw).
Qed.

Corollary xw_octet_sender w : xw_ok w -> OctetSender (qw_bytes w).
Proof.
  intros Hw. exists (xw_req w), (negb (persistent 1 (map trimf (qw_fs w)))). exact (xw_octets w Hw).
Qed.

(** ** Witnesses *)

Definition q_get : request := mkRequest s_GET_m [x2f] (1, 1) [(s_Host, [x61])] [] [].

Lemma msg_get_octets z : Req strict (msg_get ++ z) q_get z false.
Proof. apply (exec_fuel_sound strict 50). vm_compute. reflexivity. Qed.

Theorem octet_sender_get : OctetSender msg_get.
Proof.
  exists q_get, false. split; [intros H; vm_compute in H; discriminate H|exact msg_get_octets].
Qed.

Definition t_oct : gexec bytes := GX 1 (fun _ => [msg_get; msg_get]) (fun _ => be_spec strict) (fun _ => 3).

Theorem hs_octet_nonvacuous :
  GCompliant OctetSender t_oct /\
  (forall k, k <= 1 -> length (hr (gobs (fun x : bytes => x) t_oct k)) = 2) /\
  ~ ChainSmuggling (gobs (fun x : bytes => x) t_oct) 1.
Proof.
  assert (C : GCompliant OctetSender t_oct).
  { intros k _. split.
    - constructor; [exact octet_sender_get|constructor; [exact octet_sender_get|constructor]].
    - exact (spec_reader_compliant strict eq_refl). }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_octet_no _ C)].
Qed.

(** ** The two sender classes are incomparable *)

Theorem h1v2_not_octets : RfcSends xw_ext /\ ~ OctetSender (xw_bytes xw_ext).
Proof.
  split; [exact xw_ext_ok|]. intros (q & c & _ & H).
  pose proof (H []) as H0. rewrite app_nil_r in H0.
  destruct (spec_complete strict _ _ _ _ H0) as (r' & c' & Es & _).
  rewrite xw_ext_strict_rejects in Es. discriminate Es.
Qed.

Definition u10 : bytes := s_GET_m ++ SP :: [x2f] ++ SP :: s_HTTP10 ++ CRLF_b ++ CRLF_b.
Definition q10 : request := mkRequest s_GET_m [x2f] (1, 0) [] [] [].

Lemma u10_octets z : Req strict (u10 ++ z) q10 z true.
Proof. apply (exec_fuel_sound strict 50). vm_compute. reflexivity. Qed.

Theorem octets_not_h1v2 : OctetSender u10 /\ forall w, RfcSends w -> xw_bytes w <> u10.
Proof.
  split.
  - exists q10, true. split; [intros H; vm_compute in H; discriminate H|exact u10_octets].
  - intros w Hw E. pose proof (rfc_sends_roundtrip w [] Hw) as HR.
    rewrite E in HR. pose proof (u10_octets []) as H0.
    destruct (req_unique p_tc strict _ _ _ _ _ _ _ HR H0) as [(_ & _ & Hv & _) _].
    cbn in Hv. discriminate Hv.
Qed.

(** ** The boundary itself

    [hs_octet_no] is the boundary statement of [SDCore] read on the
    observation; this corollary exposes the two carrier properties
    directly, which is the form the protocol-semantics side states its
    single-exchange results in. *)

Theorem hs_octet_boundary t : GCompliant OctetSender t ->
  forall k, k <= gx_n t -> HopSI (gobs (fun x : bytes => x) t k) /\
                           Exclusive (hr (gobs (fun x : bytes => x) t k)).
Proof.
  intros C k Lk. destruct (C k Lk) as [Hw Hr].
  exact (gpi_boundary bytes (fun x : bytes => x) OctetSender
           octet_sender_selfdelim octet_sender_nonempty _ _ _ Hw Hr).
Qed.

(** ** One cut

    The sender class is prefix-free: on one stream no two of its messages
    end in different places.  This is the premise the carrier needs, and
    the octet-level form of a single-exchange cut. *)

Theorem octet_one_cut u u' z z' : OctetSender u -> OctetSender u' ->
  u ++ z = u' ++ z' -> u = u' /\ z = z'.
Proof.
  intros (q & c & _ & H) (q' & c' & _ & H') E.
  pose proof (H z) as H1. pose proof (H' z') as H2. rewrite <- E in H2.
  destruct (req_unique strict strict _ _ _ _ _ _ _ H1 H2) as [_ Ez].
  subst z'. split; [exact (app_inv_tail _ _ _ E)|reflexivity].
Qed.

(** ** One side of the comparison with the specification sender (HS164)

    [HSSpec.spec_sends_covered] says every [SpecSends] message is the bytes
    of an H1-v2 write, and [octets_not_h1v2] gives an octet-sender message
    that is the bytes of none.  So one direction of the comparison needs no
    syntactic inversion at all; the other direction stays open. *)

Theorem octets_not_spec_sends : OctetSender u10 /\ ~ SpecSends u10.
Proof.
  split; [exact (proj1 octets_not_h1v2)|].
  intros HS. destruct (spec_sends_covered u10 HS) as (w & Hw & E).
  exact (proj2 octets_not_h1v2 w Hw E).
Qed.
