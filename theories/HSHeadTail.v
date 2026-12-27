(** * HS-IV-R: the tail record, through the head alone

    [theories/HSTail.v] put the clause at the exceptional index on its
    own, and [theories/HSStrong.v] showed the whole invariant is more
    than the property needs.  What is still missing is a clause at that
    index weak enough to hold where the framing disagrees, and strong
    enough to give [HFMulti.GI]'s own clause there.

    This file gives one, for the case the disagreement is about: a method
    with no body of its own.  [HFDuplex.SentAs] asks for the head and for
    the record's body to be a prefix of the response's; where the record
    has no body the second half is free, so **head agreement alone
    settles the clause** ([sentas_of_head], [gotat_single_head]).  The
    head agreement is the one HS-IV-Q already proved from a common byte
    start ([HSRHead.rhead_prefix_one] through [head_octets_reason]).

    This is what makes the HEAD case tractable: a client that asked HEAD
    files a record with no body, whatever the server framed, so the
    clause at that index does not depend on the framing.  What it does
    depend on is that the client read from the response's own start --
    which is exactly what fails one step later in
    [HSStrong.strict_without_minvc]'s family, and is not supplied here.

    The limit (HS380) is stated as [sentas_split]: for a method that does
    carry a body, head agreement leaves the body half of
    [HFDuplex.SentAs] open, and nothing in this file closes it.  No new
    execution domain is added. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS378: where the record has no body, the head is the whole clause *)
Theorem sentas_of_head (r r' : response) :
  rsp_version r = rsp_version r' -> rsp_status r = rsp_status r' -> rsp_reason r = rsp_reason r' ->
  fs_sim (rsp_fields r) (rsp_fields r') -> rsp_body r' = [] -> SentAs r r'.
Proof.
  intros Ev Es Er Ef Eb. split; [exact Ev|]. split; [exact Es|]. split; [exact Er|]. split; [exact Ef|].
  exists (rsp_body r). rewrite Eb. reflexivity.
Qed.

(** And [HFDuplex.SentAs] is exactly the head and that body half, so the
    statement above is not a weakening in disguise (HS380). *)
Theorem sentas_split (r r' : response) : SentAs r r' <->
  (rsp_version r = rsp_version r' /\ rsp_status r = rsp_status r' /\ rsp_reason r = rsp_reason r' /\
   fs_sim (rsp_fields r) (rsp_fields r')) /\ (exists b, rsp_body r = rsp_body r' ++ b).
Proof.
  split.
  - intros (Ev & Es & Er & Ef & Bd). split; [repeat (split; [assumption|]); exact Ef|exact Bd].
  - intros ((Ev & Es & Er & Ef) & Bd). split; [exact Ev|]. split; [exact Es|]. split; [exact Er|].
    split; [exact Ef|exact Bd].
Qed.

(** ** A response read for a bodiless method has no body

    [Response.RB_nobody] is the only constructor available then, so the
    record the client builds carries nothing. *)
Theorem resp_body_nil rp eof m x r x' c : Resp rp eof m x r x' c ->
  tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = true -> rsp_body r = [].
Proof.
  intros H. destruct H as [x0 maj minor st rs fs x1 body tr x2 c0 c1 Hh Em Hb Hc].
  cbn [rsp_status rsp_body]. intros Nt Nb.
  destruct Hb as [y Ht|y Ht Nb'|y Ht Nb' Tc Ee|y Ht Nb' Et Ec Ee|y body0 tr0 y' forced Ht Nb' Hv Bd];
    [congruence|reflexivity|congruence|congruence|congruence].
Qed.

(** ** The head agreement from a common start, with the reason phrase

    [HSRHead.head_octets_close] drops the reason, which
    [HFDuplex.SentAs] needs; [HSRHead.rhead_prefix_one] has it, so this
    reads it off directly. *)
Theorem head_octets_reason u r y rq eof m2 r2 x2 c2 : HeadOctets u r -> Resp rq eof m2 (u ++ y) r2 x2 c2 ->
  rsp_version r2 = rsp_version r /\ rsp_status r2 = rsp_status r /\ rsp_reason r2 = rsp_reason r /\
  fs_sim (rsp_fields r2) (rsp_fields r).
Proof.
  intros (x' & Hh) H2. inversion H2; subst.
  match goal with Hh2 : RHead rq (u ++ y) ?V ?S ?R ?F ?X |- _ =>
    destruct (rhead_prefix_one rstrict rq u y (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) x'
                V S R F X Hh Hh2) as (Ev & Es & Er & _ & Ef)
  end.
  cbn [rsp_version rsp_status rsp_reason rsp_fields].
  split; [exact (eq_sym Ev)|]. split; [exact (eq_sym Es)|]. split; [exact (eq_sym Er)|].
  exact (fs_sim_sym _ _ Ef).
Qed.

(** ** HS379: the clause at an index with one response and a bodiless method

    The group there is one response, the client filed one record, read
    from that response's own start, for a method that carries no body.
    Then [HFMulti.GI]'s clause at that index holds -- with no framing
    condition, and nothing said about the rest of the connection. *)
Theorem sentas_of_start u r y rq eof m2 r2 x2 c2 : HeadOctets u r -> Resp rq eof m2 (u ++ y) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true -> SentAs r r2.
Proof.
  intros Ho H2 Nt Nb.
  destruct (head_octets_reason u r y rq eof m2 r2 x2 c2 Ho H2) as (Ev & Es & Er & Ef).
  exact (sentas_of_head r r2 (eq_sym Ev) (eq_sym Es) (eq_sym Er) (fs_sim_sym _ _ Ef)
           (resp_body_nil rq eof m2 (u ++ y) r2 x2 c2 H2 Nt Nb)).
Qed.

Theorem gotat_single_head n k s u r r2 y rq eof m2 x2 c2 :
  nth_error (vgroups s) n = Some [r] -> got_of n (c_got k) = [r2] ->
  HeadOctets u r -> Resp rq eof m2 (u ++ y) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  GotAt n k s.
Proof.
  intros Nw Eg Ho H2 Nt Nb. exists [r]. split; [exact Nw|]. rewrite Eg. cbn [length firstn].
  split; [constructor; [exact (sentas_of_start u r y rq eof m2 r2 x2 c2 Ho H2 Nt Nb)|constructor]|].
  intros _. reflexivity.
Qed.

(** Put through the split of [theories/HSTail.v]: the prefix, plus one
    such index, is the whole invariant. *)
Corollary gotinv_tail_head n k s u r r2 y rq eof m2 x2 c2 :
  GotInvBut n k s ->
  nth_error (vgroups s) n = Some [r] -> got_of n (c_got k) = [r2] ->
  HeadOctets u r -> Resp rq eof m2 (u ++ y) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  GotInv k s.
Proof.
  intros B Nw Eg Ho H2 Nt Nb.
  exact (gotinv_of_but n k s B (fun _ => gotat_single_head n k s u r r2 y rq eof m2 x2 c2 Nw Eg Ho H2 Nt Nb)).
Qed.

(** ** A HEAD request is such a method

    [Response.no_body] holds of it outright, and [RSer.tunnel] does not,
    so the clause at a HEAD's index never depends on how the server
    framed its answer -- which is the case HS-IV-Q's timeout entries are
    about. *)
Theorem head_no_body st : no_body s_HEAD st = true.
Proof. unfold no_body. rewrite (proj2 (bytes_eqb_eq s_HEAD s_HEAD) eq_refl). reflexivity. Qed.

(** [Response.tunnel] is not about the method alone: a 101 is a tunnel
    whatever was asked ([Response.tunnel]'s second disjunct), which is
    the upgrade case HS-F159 already had to separate.  So the HEAD
    corollary carries that one exclusion, and nothing else. *)
Theorem head_not_tunnel st : st <> 101 -> tunnel s_HEAD st = false.
Proof.
  intros N. unfold tunnel.
  assert (E : (st =? 101) = false) by (apply Nat.eqb_neq; exact N).
  assert (Eb : bytes_eqb s_HEAD s_CONNECT = false) by (vm_compute; reflexivity).
  rewrite E, Eb. reflexivity.
Qed.

Corollary gotat_head_index n k s u r r2 y rq eof x2 c2 :
  nth_error (vgroups s) n = Some [r] -> got_of n (c_got k) = [r2] ->
  HeadOctets u r -> Resp rq eof s_HEAD (u ++ y) r2 x2 c2 -> rsp_status r2 <> 101 ->
  GotAt n k s.
Proof.
  intros Nw Eg Ho H2 N.
  exact (gotat_single_head n k s u r r2 y rq eof s_HEAD x2 c2 Nw Eg Ho H2
           (head_not_tunnel _ N) (head_no_body _)).
Qed.
