(** * SC07 (file SCHS): reusing [HSProto.hs_proto_no] on local executions

    SC-I asks whether the HS protocol safety theorem can be reused for the
    local executions of TD.  The first-round HS baseline is
    [HSProto.hs_proto_no : HSNo ProtoExec ce_n cobs]; nothing here changes
    [ProtoExec], [CStep] or SD 1.0.

    A local execution of the PAIR / DEV kind is a list of writes on one
    connection, a back end (a framing function [ReqFwd.backend]) and a
    number of reads.  Its SD 1.0 observation is the one HS-I already uses
    ([HSDomain.pi]): writer message [i] is the [i]-th write, reader message
    [j] is the [j]-th take of the back end, both as byte intervals.  Here
    the same observation is stated on byte strings ([hobs]); [pi_hobs]
    says the two agree.

    The two obligations of SC07:

    - execution coverage ([sc07_cover]): every local execution whose writes
      are [HSSpec.SpecSends] and whose back end is in [HSProto.ProtoRecv]
      is observed exactly as some one-hop [ProtoExec] execution.  The HS
      execution is built from the local one only: write everything,
      deliver everything, read everything, then commit as long as the
      framing function accepts ([commit_loop]).  The only fact about the
      recipient that the construction needs is that what it leaves is a
      suffix of what it was given ([spec_suffix]), a property of the RFC
      relation [Spec.Req] proved here from its definition.
    - property transfer ([sc07_transfer]): the relation is equality of SD
      observations, so [S_H(h) -> S_i(e)] is immediate, and
      [hs_proto_no] gives [~ BoundaryViolation] on the local observation.

    And the converse direction, which the four historical claims need
    ([sc07_nogo]): an observation with a boundary violation is the
    observation of no [ProtoExec] execution.  So a local execution that
    violates SD 1.0 cannot be covered by HS, whatever the correspondence;
    [sc07_writer_or_reader] turns that into an attribution: either some
    write is not [SpecSends], or the back end is not in [ProtoRecv].

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec HSLife HSConn HSCons HSProto.
Import ListNotations.

(** ** What a recipient leaves is a suffix of its input *)

Definition Suf (x y : bytes) : Prop := exists u, x = u ++ y.

Lemma suf_refl x : Suf x x.
Proof. exists []. reflexivity. Qed.

Lemma suf_trans x y z : Suf x y -> Suf y z -> Suf x z.
Proof. intros (u & ->) (v & ->). exists (u ++ v). rewrite app_assoc. reflexivity. Qed.

Lemma suf_cons b x y : Suf x y -> Suf (b :: x) y.
Proof. intros (u & ->). exists (b :: u). reflexivity. Qed.

Lemma split_lf_suf x r x' : split_lf x = Some (r, x') -> Suf x x'.
Proof.
  revert r. induction x as [|b x IH]; intros r H; cbn in H; [discriminate|].
  destruct (byte_eqb b LF).
  - injection H as _ <-. exists [b]. reflexivity.
  - destruct (split_lf x) as [[r' z]|] eqn:E; [|discriminate].
    injection H as _ <-. apply suf_cons. exact (IH r' eq_refl).
Qed.

Lemma next_line_suf b x c x' : next_line b x = LOk c x' -> Suf x x'.
Proof.
  unfold next_line. destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  pose proof (split_lf_suf _ _ _ E) as S.
  destruct (strip_cr raw); [intros H; injection H as _ <-; exact S|].
  destruct b; [intros H; injection H as _ <-; exact S|discriminate].
Qed.

Lemma line_suf b1 b2 x c x' : line b1 b2 x = LOk c x' -> Suf x x'.
Proof.
  unfold line. destruct (next_line b1 x) as [c0 z| |] eqn:E; try discriminate.
  intros H. injection H as _ <-. exact (next_line_suf _ _ _ _ E).
Qed.

Lemma pline_suf p pos x c x' : pline p pos x = LOk c x' -> Suf x x'.
Proof. apply line_suf. Qed.

Lemma fields_suf p pos cur first x fs x' : Fields p pos cur first x fs x' -> Suf x x'.
Proof.
  induction 1.
  - exact (pline_suf _ _ _ _ _ H).
  - exact (suf_trans _ _ _ (pline_suf _ _ _ _ _ H) IHFields).
  - exact (suf_trans _ _ _ (pline_suf _ _ _ _ _ H0) IHFields).
  - exact (suf_trans _ _ _ (pline_suf _ _ _ _ _ H0) IHFields).
  - exact (suf_trans _ _ _ (pline_suf _ _ _ _ _ H0) IHFields).
Qed.

Lemma head_suf p x rl fs x' : Head p x rl fs x' -> Suf x x'.
Proof.
  induction 1.
  - exact (suf_trans _ _ _ (pline_suf _ _ _ _ _ H0) IHHead).
  - exact (suf_trans _ _ _ (pline_suf _ _ _ _ _ H) (fields_suf _ _ _ _ _ _ _ H1)).
Qed.

Lemma chunked_suf p x d tr x' : Chunked p x d tr x' -> Suf x x'.
Proof.
  induction 1.
  - exact (suf_trans _ _ _ (line_suf _ _ _ _ _ H) (fields_suf _ _ _ _ _ _ _ H2)).
  - apply (suf_trans _ _ _ (line_suf _ _ _ _ _ H)). subst x1.
    apply (suf_trans _ x2); [exists (d ++ [CR; LF]); rewrite <- app_assoc; reflexivity|exact IHChunked].
Qed.

Lemma body_suf p minor fs x b tr x' f : Body p minor fs x b tr x' f -> Suf x x'.
Proof.
  intros H. inversion H; subst.
  - exact (chunked_suf _ _ _ _ _ H9).
  - exists b. reflexivity.
  - apply suf_refl.
Qed.

Lemma req_suf p x r x' c : Req p x r x' c -> Suf x x'.
Proof.
  intros H. inversion H as [x0 m t maj minor fs x1 body tr x'0 forced close Hh _ _ _ _ Hb _]; subst.
  apply (suf_trans _ _ _ (head_suf _ _ _ _ _ Hh)). unfold ReqBody in Hb.
  destruct (bytes_eqb m s_CONNECT).
  - destruct Hb as (_ & _ & -> & _). apply suf_refl.
  - exact (body_suf _ _ _ _ _ _ _ _ Hb).
Qed.

Theorem spec_suffix q x r rest c : spec q x = OAccept r rest c -> Suf x rest.
Proof. intros E. exact (req_suf _ _ _ _ _ (spec_accept _ _ _ _ _ E)). Qed.

Definition BeSuf (be : backend) : Prop := forall x m t b r, be x = Some (m, t, b, r) -> Suf x r.

Lemma be_spec_suf q : BeSuf (be_spec q).
Proof.
  intros x m t b r E. unfold be_spec in E.
  destruct (spec q x) as [rq rest c| |] eqn:S; try discriminate.
  injection E as _ _ _ <-. exact (spec_suffix _ _ _ _ _ S).
Qed.

Lemma proto_recv_suf be : ProtoRecv be -> BeSuf be.
Proof. intros (q & _ & ->). apply be_spec_suf. Qed.

(** ** The local observation, on byte strings *)

Definition hobs (ws : list bytes) (be : backend) (fuel : nat) : hop nat :=
  Hop (h1_w (xc ws)) (h1_r (rends be fuel 0 (xs ws)) (rends be fuel 0 (xs ws))).

Lemma xs_map ws : xs (map qw_bytes ws) = qstream ws.
Proof. unfold xs, qstream. induction ws as [|w ws IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. reflexivity. Qed.

Lemma xlen_cons w ws k : xlen (S k) (w :: ws) = length w + xlen k ws.
Proof. unfold xlen. cbn [firstn xs flat_map]. rewrite length_app. reflexivity. Qed.

Lemma cums_xlen ws : forall off,
  cums off ws = map (fun i => off + xlen (S i) (map qw_bytes ws)) (List.seq 0 (length ws)).
Proof.
  induction ws as [|w ws IH]; intros off; [reflexivity|].
  cbn [cums length List.seq map]. f_equal.
  - cbn [map]. rewrite xlen_cons. unfold xlen. cbn. lia.
  - rewrite IH, <- seq_shift, map_map. apply map_ext. intros i.
    cbn [map]. rewrite xlen_cons. lia.
Qed.

Lemma cums_xc ws : cums 0 ws = xc (map qw_bytes ws).
Proof. rewrite cums_xlen. unfold xc. rewrite length_map. apply map_ext. intros i. lia. Qed.

(** [HSDomain.pi], the observation of HS-I and of the TD-side SD 1.0
    statements in [SCPair], is [hobs] on the bytes of the writes. *)
Theorem pi_hobs ws be fuel : pi ws be fuel = hobs (map qw_bytes ws) be fuel.
Proof. unfold pi, pi_ends, hobs. rewrite xs_map, cums_xc. reflexivity. Qed.

(** ** Building the HS execution *)

Lemma xfull_all ws : xfull ws (length (xs ws)) = length ws.
Proof.
  induction ws as [|w ws IH]; [reflexivity|]. cbn [xfull xs flat_map length].
  rewrite length_app. replace (length w <=? length w + length (flat_map (fun x : bytes => x) ws)) with true
    by (symmetry; apply Nat.leb_le; lia).
  replace (length w + length (flat_map (fun x : bytes => x) ws) - length w)
    with (length (flat_map (fun x : bytes => x) ws)) by lia.
  unfold xs in IH. rewrite IH. reflexivity.
Qed.

Lemma xc_length ws : length (xc ws) = length ws.
Proof. unfold xc. rewrite length_map, List.length_seq. reflexivity. Qed.

Definition s_all (ws : list bytes) : cst :=
  CS (length (xs ws)) (length (xs ws)) (length (xs ws)) 0 [] true.

Lemma s_all_reach ws be : CReach ws be (s_all ws).
Proof.
  set (L := length (xs ws)).
  assert (R1 : CReach ws be (CS L 0 0 0 [] true)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (CS_write ws be (CS 0 0 0 0 [] true) L eq_refl ltac:(cbn [c_sent]; lia)). }
  assert (R2 : CReach ws be (CS L L 0 0 [] true)).
  { eapply RNext; [exact R1|].
    exact (CS_deliver ws be (CS L 0 0 0 [] true) L eq_refl ltac:(cbn [c_deliv c_sent]; lia)). }
  eapply RNext; [exact R2|].
  exact (CS_read ws be (CS L L 0 0 [] true) L eq_refl ltac:(cbn [c_read c_deliv]; lia)).
Qed.

Lemma cbuf_all ws s : c_read s = length (xs ws) -> cbuf ws s = skipn (c_pos s) (xs ws).
Proof. intros E. unfold cbuf. rewrite E, firstn_all. reflexivity. Qed.

(** Commit as long as the framing function accepts: the ends committed are
    exactly the ends of the local run [rends]. *)
Lemma commit_loop ws be : BeSuf be -> forall fuel s,
  CReach ws be s -> c_open s = true -> c_read s = length (xs ws) ->
  exists s', CReach ws be s' /\ c_sent s' = c_sent s /\
    c_ends s' = c_ends s ++ rends be fuel (c_pos s) (skipn (c_pos s) (xs ws)).
Proof.
  intros HS fuel. induction fuel as [|f IH]; intros s HR Ho Hr.
  - exists s. split; [exact HR|]. split; [reflexivity|]. cbn [rends]. rewrite app_nil_r. reflexivity.
  - cbn [rends]. destruct (be (skipn (c_pos s) (xs ws))) as [[[[m t] b] r]|] eqn:E.
    + destruct (HS _ _ _ _ _ E) as (u & Eu).
      assert (Hb : cbuf ws s = skipn (c_pos s) (xs ws)) by (apply cbuf_all; exact Hr).
      assert (St : CStep ws be s (CCommit m)
                (CS (c_sent s) (c_deliv s) (c_read s)
                    (c_pos s + (length (cbuf ws s) - length r))
                    (c_ends s ++ [c_pos s + (length (cbuf ws s) - length r)]) true)).
      { apply (CS_commit ws be s m t b r); [exact Ho|]. rewrite Hb. exact E. }
      rewrite Hb in St.
      assert (R1 : CReach ws be (CS (c_sent s) (c_deliv s) (c_read s)
                    (c_pos s + (length (skipn (c_pos s) (xs ws)) - length r))
                    (c_ends s ++ [c_pos s + (length (skipn (c_pos s) (xs ws)) - length r)]) true))
        by (eapply RNext; [exact HR|exact St]).
      destruct (IH _ R1 eq_refl Hr) as (s' & R' & Es & Ee).
      exists s'. split; [exact R'|]. split; [exact Es|].
      rewrite Ee. cbn [c_ends c_pos].
      assert (Lu : length (skipn (c_pos s) (xs ws)) - length r = length u)
        by (rewrite Eu, length_app; lia).
      rewrite Lu.
      assert (Sk : skipn (c_pos s + length u) (xs ws) = r).
      { rewrite Nat.add_comm, <- skipn_skipn, Eu, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
      rewrite Sk, <- app_assoc. reflexivity.
    + exists s. split; [exact HR|]. split; [reflexivity|]. rewrite app_nil_r. reflexivity.
Qed.

Definition one_hop (ws : list bytes) (be : backend) (s : cst) : cexec :=
  CE 0 (fun _ => ws) (fun _ => be) (fun _ => s).

(** Every local run of a framing function with suffix remainders is the
    SD observation of a reachable state of [CStep]. *)
Theorem cstate_of_run ws be fuel : BeSuf be ->
  exists s, CReach ws be s /\ cpi ws s = hobs ws be fuel.
Proof.
  intros HS.
  destruct (commit_loop ws be HS fuel (s_all ws) (s_all_reach ws be) eq_refl eq_refl) as (s & R & Es & Ee).
  exists s. split; [exact R|]. unfold cpi, zpi, hobs, z_of_c. cbn [z_sent z_ends].
  rewrite Es, Ee. cbn [s_all c_sent c_ends c_pos skipn app].
  rewrite xfull_all, <- (xc_length ws), firstn_all. reflexivity.
Qed.

(** ** SC07: execution coverage *)
Theorem sc07_cover ws be fuel : Forall SpecSends ws -> ProtoRecv be ->
  exists t, ProtoExec t /\ ce_n t = 0 /\ cobs t 0 = hobs ws be fuel.
Proof.
  intros Hws Hr.
  destruct (cstate_of_run ws be fuel (proto_recv_suf be Hr)) as (s & R & E).
  exists (one_hop ws be s). split; [|split; [reflexivity|exact E]].
  intros k _. cbn [ce_ws ce_be ce_st one_hop]. auto.
Qed.

(** ** SC07: property transfer *)
Theorem sc07_transfer ws be fuel : Forall SpecSends ws -> ProtoRecv be ->
  ~ BoundaryViolation (hobs ws be fuel).
Proof.
  intros Hws Hr B. destruct (sc07_cover ws be fuel Hws Hr) as (t & P & N & E).
  apply (hs_proto_no t P). exists 0. split; [rewrite N; lia|]. rewrite E. exact B.
Qed.

(** The same on the PAIR observation [HSDomain.pi]. *)
Theorem sc07_transfer_pi ws be fuel : Forall (fun w => SpecSends (qw_bytes w)) ws -> ProtoRecv be ->
  ~ BoundaryViolation (pi ws be fuel).
Proof.
  intros Hws Hr. rewrite pi_hobs. apply sc07_transfer; [|exact Hr].
  apply Forall_map. exact Hws.
Qed.

(** ** The converse: a violating observation is not an HS observation *)
Theorem sc07_nogo (H : hop nat) : BoundaryViolation H ->
  ~ exists t k, ProtoExec t /\ k <= ce_n t /\ cobs t k = H.
Proof.
  intros B (t & k & P & Lk & E). apply (hs_proto_no t P). exists k. split; [exact Lk|]. rewrite E. exact B.
Qed.

(** Attribution: a local execution whose SD 1.0 observation has a
    boundary violation has a write outside [SpecSends] or a back end
    outside [ProtoRecv].  Classical reading only in the conclusion's
    form: stated as the negation of the conjunction. *)
Theorem sc07_writer_or_reader ws be fuel : BoundaryViolation (hobs ws be fuel) ->
  ~ (Forall SpecSends ws /\ ProtoRecv be).
Proof. intros B [Hws Hr]. exact (sc07_transfer ws be fuel Hws Hr B). Qed.

Corollary sc07_writer_of_reader ws be fuel : BoundaryViolation (hobs ws be fuel) ->
  ProtoRecv be -> ~ Forall SpecSends ws.
Proof. intros B Hr Hws. exact (sc07_transfer ws be fuel Hws Hr B). Qed.

Corollary sc07_reader_of_writer ws be fuel : BoundaryViolation (hobs ws be fuel) ->
  Forall SpecSends ws -> ~ ProtoRecv be.
Proof. intros B Hws Hr. exact (sc07_transfer ws be fuel Hws Hr B). Qed.

(** ** The coverage domain is not empty *)
Theorem sc07_nonvacuous :
  exists t, ProtoExec t /\ ce_n t = 0 /\
    cobs t 0 = hobs [msg_get; msg_get] (be_spec strict) 3 /\
    length (hr (hobs [msg_get; msg_get] (be_spec strict) 3)) = 2.
Proof.
  destruct (sc07_cover [msg_get; msg_get] (be_spec strict) 3
              (Forall_cons _ msg_get_sends (Forall_cons _ msg_get_sends (Forall_nil _)))
              (ex_intro _ strict (conj eq_refl eq_refl))) as (t & P & N & E).
  exists t. split; [exact P|]. split; [exact N|]. split; [exact E|]. vm_compute. reflexivity.
Qed.
