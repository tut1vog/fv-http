(** * AD2: a client that sends any bytes

    In [ImplConn] the client writes whole, well-formed requests
    ([qw_ok]); it may only stop part-way through one ([CAbort]).  That is
    the setting of the joint model, whose hop-1 statements ("the back
    end's i-th request is the client's i-th request") need a client that
    meant some requests.  An attacker does not: it sends any bytes, in
    any pieces, and stops or closes whenever it likes.

    Here the client of the implementation-level connection is that
    attacker ([RSend]: any bytes; [RFin]: close at any point), and nginx
    forwards every request it accepts (no [JStop]).  What is claimed is
    the hop that smuggling attacks: between nginx and the back end.

    nginx writes the target it forwards, [r->unparsed_uri] as the C code
    leaves it ([ImplTarget.c_uri]): for an absolute-form target that is
    its path ([ImplTarget.fwq]).  When [empty_path_in_uri] is set
    (absolute-form, no path, a query) nginx builds the target from
    [r->uri] and [r->args] instead; that write is not modelled
    ([RAcceptEm]: any bytes) and such requests are outside the theorem.

    [impl_raw_secure]: for every reachable state, with a valid
    [proxy_pass] host, a connection shorter than 10^64 bytes, and, for
    each committed request, the target nginx forwards and the forwarded
    fields in RFC syntax and no [empty_path_in_uri] ([RawScope]):

    - the bytes on the upstream connection are the [qw_bytes_sp]
      serialisations of [fwd_of] of nginx's commits (with the target
      nginx forwards), in order;
    - the back end's requests are, position by position, [req_sim] images
      of those writes ([prefix_by]): it reads no request nginx did not
      send, in no other order, and none spanning two of nginx's writes;
    - while the back end keeps the connection open, it stands exactly at
      the end of the [|got|]-th write;
    - every write is the [NgxPolicy] image of the request nginx committed;
    - each committed request is nginx's C decision ([c_req]) on a
      contiguous stretch [sl w a e] of the client's bytes [w] ([FromWire]);
    - the committed requests consumed consecutive stretches of [w], in
      order, without gap or overlap, from its first byte to [b->pos]
      ([ImplTiles.Tiles]).

    [raw_closed_frozen]: once nginx closed the client connection, nothing
    more is committed, forwarded or written, whatever the client sends. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  NgxPolicy InstH1 SpFull.
From FvNgxBridge Require ReqLineStep ReqLineUri ImplDecide ImplTarget ImplConn ImplScope ImplTiles HeaderLowcase.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module U := FvNgxBridge.ReqLineUri.
Abbreviation zs := ReqLineStep.zs.

#[local] Opaque D.lim.

Section Raw.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Record rk := RK { r_wire : bytes; r_fclosed : bool; r_net : nat }.
  Record rst := RS { rkk : rk; rn : I.nst; ru : I.ust }.

  Definition rinit : rst := RS (RK [] false 0) (I.Nn [] 0 [] false [] []) (I.U 0 [] 0 false).

  Inductive RStep : rst -> rst -> Prop :=
  (* the client: any bytes, then perhaps a close *)
  | RSend w net n u b : RStep (RS (RK w false net) n u) (RS (RK (w ++ b) false net) n u)
  | RFin w net n u : RStep (RS (RK w false net) n u) (RS (RK w true net) n u)
  | RNet k n u d : r_net k <= d -> d <= length (r_wire k) ->
      RStep (RS k n u) (RS (RK (r_wire k) (r_fclosed k) d) n u)
  (* nginx *)
  | RRecv k n u d : I.n_closed n = false -> length (I.n_in n) <= d -> d <= r_net k ->
      RStep (RS k n u)
        (RS k (I.Nn (I.n_in n ++ zs (firstn (d - length (I.n_in n)) (skipn (length (I.n_in n)) (r_wire k))))
                    (I.n_pos n) (I.n_reqs n) false (I.n_fq n) (I.n_out n)) u)
  | RAccept k n u q r c : I.n_closed n = false -> D.c_req early (I.cbuf n) = D.CAcc q r c ->
      T.c_em (I.cbuf n) = false ->
      RStep (RS k n u)
        (RS k (I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length r)) (I.n_reqs n ++ [q]) c
                    (I.n_fq n ++ [T.fwq q]) (I.n_out n ++ I.cwrite_k hostv (T.set_t q (T.c_uri (I.cbuf n))) (HeaderLowcase.c_keys (I.cbuf n)))) u)
  (* [empty_path_in_uri]: nginx forwards a target rebuilt from [r->uri]
     and [r->args], not modelled; any bytes *)
  | RAcceptEm k n u q r c w : I.n_closed n = false -> D.c_req early (I.cbuf n) = D.CAcc q r c ->
      T.c_em (I.cbuf n) = true ->
      RStep (RS k n u)
        (RS k (I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length r)) (I.n_reqs n ++ [q]) c
                    (I.n_fq n ++ [q]) (I.n_out n ++ w)) u)
  | RReject k n u : I.n_closed n = false -> D.c_req early (I.cbuf n) = D.CRej ->
      RStep (RS k n u) (RS k (I.Nn (I.n_in n) (I.n_pos n) (I.n_reqs n) true (I.n_fq n) (I.n_out n)) u)
  | RClose k n u :
      RStep (RS k n u) (RS k (I.Nn (I.n_in n) (I.n_pos n) (I.n_reqs n) true (I.n_fq n) (I.n_out n)) u)
  (* the back end *)
  | RUDeliver k n u d : I.u_dlv u <= d -> d <= length (I.n_out n) ->
      RStep (RS k n u) (RS k n (I.U d (I.u_got u) (I.u_pos u) (I.u_bclosed u)))
  | RURead k n u q r c : I.u_bclosed u = false -> mr2 (I.cavail2 n u) = MAcc q r c ->
      RStep (RS k n u) (RS k n (I.U (I.u_dlv u) (I.u_got u ++ [q]) (I.u_pos u + (length (I.cavail2 n u) - length r)) c))
  | RURej k n u : I.u_bclosed u = false -> mr2 (I.cavail2 n u) = MRej ->
      RStep (RS k n u) (RS k n (I.U (I.u_dlv u) (I.u_got u) (I.u_pos u) true))
  | RUClose k n u :
      RStep (RS k n u) (RS k n (I.U (I.u_dlv u) (I.u_got u) (I.u_pos u) true)).

  Inductive RReach : rst -> Prop :=
  | RRInit : RReach rinit
  | RRStep c c' : RReach c -> RStep c c' -> RReach c'.

  Lemma rstep_wire c c' : RStep c c' -> length (r_wire (rkk c)) <= length (r_wire (rkk c')).
  Proof. intros St. destruct St; cbn; rewrite ?length_app; lia. Qed.

  Lemma rstep_reqs c c' : RStep c c' -> forall q, In q (I.n_reqs (rn c)) -> In q (I.n_reqs (rn c')).
  Proof.
    intros St q Hq. destruct St; cbn [rn I.n_reqs]; try exact Hq.
    all: apply in_or_app; left; exact Hq.
  Qed.

  (** Hop 2 as a [CompTrace] state. *)
  Definition beta (c : rst) : CompTrace.st byte qwrite request :=
    St byte qwrite request (map (I.fw hostv part) (I.n_fq (rn c))) [] false
       (I.u_dlv (ru c)) (I.u_got (ru c)) (I.u_pos (ru c)) (I.u_bclosed (ru c)).

  Abbreviation Reach2 := (CompTrace.Reach byte qwrite request qw_bytes_sp qw_ok mr2).

  (** A committed request is nginx's decision on a contiguous stretch
      of the client's bytes. *)
  Definition FromWire (w : bytes) (q : D.creq) : Prop := ImplTiles.WireSlice early w q.

  Definition RInv (c : rst) : Prop :=
    I.n_in (rn c) = zs (firstn (length (I.n_in (rn c))) (r_wire (rkk c))) /\
    length (I.n_in (rn c)) <= r_net (rkk c) /\ r_net (rkk c) <= length (r_wire (rkk c)) /\
    I.n_fq (rn c) = map T.fwq (I.n_reqs (rn c)) /\
    I.n_out (rn c) = zs (flat_map qw_bytes_sp (map (I.fw hostv part) (I.n_fq (rn c)))) /\
    (I.n_pos (rn c) <= length (I.n_in (rn c)) /\
     ImplTiles.Tiles early (r_wire (rkk c)) 0 (I.n_reqs (rn c)) (I.n_pos (rn c))) /\
    Reach2 (beta c).

  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.

  (** What the theorem covers: the request nginx forwards (target
      rewritten by [ImplTarget.fwq]) has its target and fields in RFC
      syntax, and the target was not an absolute-form one with an empty
      path and a query ([empty_path_in_uri]). *)
  Definition RawScope (q : D.creq) : bool :=
    S.TargetFieldsOk (T.fwq q) && negb (U.em_of (D.bs (D.c_t q))).

  (** A request nginx accepted from the wire is forwardable, with the
      target nginx forwards, once that target and the fields are in RFC
      syntax. *)
  Lemma fwdable_from_wire w q :
    (Z.of_nat (length w) < 10 ^ 64)%Z -> FromWire w q -> RawScope q = true ->
    ok_of hostv (D.areq (T.fwq q)) = true /\ (Z.of_nat (length (D.c_body (T.fwq q))) < 10 ^ 64)%Z.
  Proof.
    intros Lw (a & e & r & cl & Hae & Le & E) Ht. apply andb_true_iff in Ht as [Ht _].
    assert (Lx : length (ImplTiles.sl w a e) <= length w) by (rewrite ImplTiles.length_sl by exact Le; lia).
    destruct (S.c_req_method_token _ _ _ _ _ E) as [Hm Hn].
    pose proof (S.c_req_body_le _ _ _ _ _ E).
    split; [apply (S.ok_of_split hostv (T.fwq q) (proj1 Hc) Hm Hn); split; [exact Hc|exact Ht]|cbn [D.c_body T.fwq T.set_t]; lia].
  Qed.

  Lemma enc_fwq q : I.Enc q -> I.Enc (T.fwq q).
  Proof.
    intros (m & t & v & fs & b & ->). exists m, (U.uri_of t), v, fs, b.
    unfold T.fwq, T.set_t. cbn [D.c_m D.c_t D.c_v D.c_fs D.c_body]. rewrite D.bs_zs. reflexivity.
  Qed.

  Ltac rinv_easy Hin H1 H2 Hfq Hout Hf :=
    split; [exact Hin|]; split; [lia|]; split; [lia|]; split; [exact Hfq|]; split; [exact Hout|];
    split; [exact Hf|].

  Theorem rinv_reach c : RReach c ->
    (Z.of_nat (length (r_wire (rkk c))) < 10 ^ 64)%Z ->
    (forall q, In q (I.n_reqs (rn c)) -> RawScope q = true) ->
    RInv c.
  Proof.
    induction 1 as [|c c' R IH St]; intros Lw Ht.
    - unfold RInv, rinit, beta. cbn. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [split; [lia|reflexivity]|]. apply RInit.
    - assert (Lw0 : (Z.of_nat (length (r_wire (rkk c))) < 10 ^ 64)%Z) by (pose proof (rstep_wire c c' St); lia).
      assert (Ht0 : forall q, In q (I.n_reqs (rn c)) -> RawScope q = true).
      { intros q Hq. apply Ht. exact (rstep_reqs c c' St q Hq). }
      destruct (IH Lw0 Ht0) as (Hin & H1 & H2 & Hfq & Hout & Hf & R2). clear IH.
      destruct St as [w net n u b|w net n u|k n u d L1 L2|k n u d Cl L1 L2
                     |k n u q r cl Cl E Em|k n u q r cl w Cl E Em|k n u Cl E|k n u|k n u d L1 L2
                     |k n u q r cl B E|k n u B E|k n u];
        cbn [rkk rn ru r_wire r_fclosed r_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out
             I.u_dlv I.u_got I.u_pos I.u_bclosed] in *; unfold RInv; unfold beta in *;
        cbn [rkk rn ru r_wire r_fclosed r_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out
             I.u_dlv I.u_got I.u_pos I.u_bclosed].
      + (* send *)
        rewrite I.firstn_ext_app by lia.
        split; [exact Hin|]. split; [lia|]. split; [rewrite length_app; lia|]. split; [exact Hfq|].
        split; [exact Hout|]. split; [|exact R2].
        split; [exact (proj1 Hf)|apply ImplTiles.tiles_ext; exact (proj2 Hf)].
      + rinv_easy Hin H1 H2 Hfq Hout Hf. exact R2.
      + rinv_easy Hin H1 H2 Hfq Hout Hf. exact R2.
      + destruct (I.recv_any_split (I.n_in n) (r_wire k) d Hin L1 ltac:(lia)) as [E1 E2].
        rewrite E2. split; [exact E1|]. split; [lia|]. split; [lia|]. split; [exact Hfq|].
        split; [exact Hout|]. split; [split; [lia|exact (proj2 Hf)]|exact R2].
      + (* accept: forward *)
        destruct (ImplTiles.tiles_accept early (r_wire k) (I.n_in n) (I.n_pos n) (I.n_reqs n) q r cl
                    Hin ltac:(lia) (proj1 Hf) (proj2 Hf) E) as [Tl Lp].
        assert (Fw : FromWire (r_wire k) q)
          by (apply (ImplTiles.tiles_slice early _ _ _ _ q Tl); apply in_or_app; right; left; reflexivity).
        set (x0 := skipn (I.n_pos n) (firstn (length (I.n_in n)) (r_wire k))).
        assert (Eb : I.cbuf n = zs x0).
        { unfold I.cbuf, x0. rewrite Hin at 1. unfold ReqLineStep.zs. rewrite <- skipn_map. reflexivity. }
        rewrite Eb in E, Em.
        assert (Hs : RawScope q = true) by (apply Ht; apply in_or_app; right; left; reflexivity).
        destruct (fwdable_from_wire (r_wire k) q Lw Fw Hs) as [Ok Bd].
        destruct (I.c_req_enc_shape early x0 q r cl E) as [Enq _].
        assert (Ew : I.cwrite_k hostv (T.set_t q (T.c_uri (I.cbuf n))) (HeaderLowcase.c_keys (I.cbuf n)) = I.cwrite hostv (T.fwq q)).
        { rewrite Eb, (I.cwrite_k_bridge _ hostv _ _ _ _ _ E), (proj1 (T.c_uri_bridge _ _ _ _ _ E)). reflexivity. }
        split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [rewrite Hfq, map_app; reflexivity|].
        split.
        { rewrite Ew, Hout, (I.cwrite_bridge hostv part (T.fwq q) (enc_fwq q Enq) (proj1 Hc) Bd), map_app, flat_map_app.
          cbn [map flat_map]. rewrite app_nil_r, ReqLineStep.zs_app. reflexivity. }
        split; [split; [exact Lp|exact Tl]|].
        eapply CompTrace.RStep; [exact R2|]. rewrite map_app. cbn [map].
        apply SWrite; [exact (fwd_of_ok hostv true part (D.areq (T.fwq q)) Hp Ok)|reflexivity].
      + (* accept, empty path: outside the premise *)
        exfalso.
        assert (Eb : I.cbuf n = zs (skipn (I.n_pos n) (firstn (length (I.n_in n)) (r_wire k)))).
        { unfold I.cbuf. rewrite Hin at 1. unfold ReqLineStep.zs. rewrite <- skipn_map. reflexivity. }
        rewrite Eb in E, Em. rewrite (proj2 (T.c_uri_bridge _ _ _ _ _ E)) in Em.
        assert (Hs : RawScope q = true) by (apply Ht; apply in_or_app; right; left; reflexivity).
        unfold RawScope in Hs. rewrite Em in Hs. rewrite andb_false_r in Hs. discriminate Hs.
      + rinv_easy Hin H1 H2 Hfq Hout Hf. exact R2.
      + rinv_easy Hin H1 H2 Hfq Hout Hf. exact R2.
      + (* back end: delivery *)
        rinv_easy Hin H1 H2 Hfq Hout Hf. eapply CompTrace.RStep; [exact R2|].
        apply SDeliver; cbn [s_dlv]; [exact L1|].
        unfold wire. cbn [s_fwd s_tail carrier]. rewrite app_nil_r. unfold carrier.
        rewrite Hout, I.length_zs in L2. exact L2.
      + assert (Ea : I.cavail2 n u = avail byte qwrite request qw_bytes_sp
                       (St byte qwrite request (map (I.fw hostv part) (I.n_fq n)) [] false
                          (I.u_dlv u) (I.u_got u) (I.u_pos u) (I.u_bclosed u))).
        { unfold I.cavail2, avail, wire. cbn [s_dlv s_pos s_fwd s_tail]. rewrite Hout, D.bs_zs, app_nil_r. reflexivity. }
        rinv_easy Hin H1 H2 Hfq Hout Hf. eapply CompTrace.RStep; [exact R2|].
        rewrite Ea in E |- *. apply SReadAcc; [exact B|exact E].
      + assert (Ea : I.cavail2 n u = avail byte qwrite request qw_bytes_sp
                       (St byte qwrite request (map (I.fw hostv part) (I.n_fq n)) [] false
                          (I.u_dlv u) (I.u_got u) (I.u_pos u) (I.u_bclosed u))).
        { unfold I.cavail2, avail, wire. cbn [s_dlv s_pos s_fwd s_tail]. rewrite Hout, D.bs_zs, app_nil_r. reflexivity. }
        rinv_easy Hin H1 H2 Hfq Hout Hf. eapply CompTrace.RStep; [exact R2|].
        rewrite Ea in E. apply SReadRej; [exact B|exact E].
      + rinv_easy Hin H1 H2 Hfq Hout Hf. eapply CompTrace.RStep; [exact R2|]. apply SBClose.
  Qed.

  (** ** Provenance on every run (no [RawScope]) *)

  (** Where the committed requests come from does not depend on what
      nginx forwards: on every reachable state, scope or not, the buffer
      is a prefix of the client's bytes and the committed requests tile
      them from 0 to [b->pos]. *)
  Definition RTiles (c : rst) : Prop :=
    I.n_in (rn c) = zs (firstn (length (I.n_in (rn c))) (r_wire (rkk c))) /\
    length (I.n_in (rn c)) <= r_net (rkk c) /\ r_net (rkk c) <= length (r_wire (rkk c)) /\
    I.n_pos (rn c) <= length (I.n_in (rn c)) /\
    ImplTiles.Tiles early (r_wire (rkk c)) 0 (I.n_reqs (rn c)) (I.n_pos (rn c)).

  Theorem rtiles_reach c : RReach c -> RTiles c.
  Proof.
    induction 1 as [|c c' R IH St].
    - unfold RTiles, rinit. cbn. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|reflexivity].
    - destruct IH as (Hin & H1 & H2 & Hp0 & Ht).
      destruct St as [w net n u b|w net n u|k n u d L1 L2|k n u d Cl L1 L2
                     |k n u q r cl Cl E Em|k n u q r cl w Cl E Em|k n u Cl E|k n u|k n u d L1 L2
                     |k n u q r cl B E|k n u B E|k n u];
        cbn [rkk rn ru r_wire r_fclosed r_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out] in *;
        unfold RTiles; cbn [rkk rn ru r_wire r_fclosed r_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out].
      + rewrite I.firstn_ext_app by lia.
        split; [exact Hin|]. split; [lia|]. split; [rewrite length_app; lia|]. split; [exact Hp0|].
        apply ImplTiles.tiles_ext. exact Ht.
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + destruct (I.recv_any_split (I.n_in n) (r_wire k) d Hin L1 ltac:(lia)) as [E1 E2].
        rewrite E2. split; [exact E1|]. split; [lia|]. split; [lia|]. split; [lia|exact Ht].
      + destruct (ImplTiles.tiles_accept early (r_wire k) (I.n_in n) (I.n_pos n) (I.n_reqs n) q r cl
                    Hin ltac:(lia) Hp0 Ht E) as [Tl Lp].
        split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Lp|exact Tl].
      + destruct (ImplTiles.tiles_accept early (r_wire k) (I.n_in n) (I.n_pos n) (I.n_reqs n) q r cl
                    Hin ltac:(lia) Hp0 Ht E) as [Tl Lp].
        split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Lp|exact Tl].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
      + split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [exact Hp0|exact Ht].
  Qed.

  (** AD2 follow-up: on every reachable state of the arbitrary-byte
      connection, without [RawScope] or a length bound, the committed
      requests consumed consecutive stretches of the client's bytes, in
      order, from byte 0 to [b->pos], each nginx's decision on a stretch
      of those bytes. *)
  Corollary raw_tiles c : RReach c ->
    ImplTiles.Tiles early (r_wire (rkk c)) 0 (I.n_reqs (rn c)) (I.n_pos (rn c)).
  Proof. intros R. destruct (rtiles_reach c R) as (_ & _ & _ & _ & Ht). exact Ht. Qed.

  (** Each commit consumed at least one byte: no more committed requests
      than [b->pos], and [b->pos] never passes the bytes received. *)
  Corollary raw_progress c : RReach c ->
    length (I.n_reqs (rn c)) <= I.n_pos (rn c) /\ I.n_pos (rn c) <= length (I.n_in (rn c)).
  Proof.
    intros R. destruct (rtiles_reach c R) as (_ & _ & _ & Hq & Ht).
    pose proof (ImplTiles.tiles_count early _ _ _ _ Ht). lia.
  Qed.

  Corollary raw_from_wire c q : RReach c -> In q (I.n_reqs (rn c)) -> FromWire (r_wire (rkk c)) q.
  Proof. intros R Hq. exact (ImplTiles.tiles_slice early _ _ _ _ q (raw_tiles c R) Hq). Qed.

  (** ** Close *)

  Lemma rstep_closed c c' : RStep c c' -> I.n_closed (rn c) = true ->
    I.n_closed (rn c') = true /\ I.n_reqs (rn c') = I.n_reqs (rn c) /\ I.n_fq (rn c') = I.n_fq (rn c) /\
    I.n_out (rn c') = I.n_out (rn c).
  Proof. intros St H. destruct St; cbn in *; try congruence; auto. Qed.

  Inductive RStar : rst -> rst -> Prop :=
  | RS0 c : RStar c c
  | RS1 c c' c'' : RStep c c' -> RStar c' c'' -> RStar c c''.

  Theorem raw_closed_frozen c c' : RStar c c' -> I.n_closed (rn c) = true ->
    I.n_closed (rn c') = true /\ I.n_reqs (rn c') = I.n_reqs (rn c) /\ I.n_fq (rn c') = I.n_fq (rn c) /\
    I.n_out (rn c') = I.n_out (rn c).
  Proof.
    induction 1 as [c|c c1 c2 St _ IH]; intros H; [auto|].
    destruct (rstep_closed c c1 St H) as (H1 & E1 & E2 & E3).
    destruct (IH H1) as (H2 & F1 & F2 & F3). rewrite F1, F2, F3. auto.
  Qed.
End Raw.

(** ** The theorem *)

Theorem impl_raw_secure (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (q : Profile) c :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  RReach early hostv (spec_full_mr q) c ->
  (Z.of_nat (length (r_wire (rkk c))) < 10 ^ 64)%Z ->
  (forall r, In r (I.n_reqs (rn c)) -> RawScope r = true) ->
  let ws := map (fun r => I.fw hostv part (T.fwq r)) (I.n_reqs (rn c)) in
  D.bs (I.n_out (rn c)) = flat_map qw_bytes_sp ws /\
  prefix_by req_sim (I.u_got (ru c)) (map qw_full ws) /\
  (I.u_bclosed (ru c) = false ->
     I.u_pos (ru c) = length (flat_map qw_bytes_sp (firstn (length (I.u_got (ru c))) ws))) /\
  (forall r, In r (I.n_reqs (rn c)) -> NgxPolicy hostv (D.areq (T.fwq r)) (qw_full (I.fw hostv part (T.fwq r)))) /\
  (forall r, In r (I.n_reqs (rn c)) -> FromWire early (r_wire (rkk c)) r) /\
  ImplTiles.Tiles early (r_wire (rkk c)) 0 (I.n_reqs (rn c)) (I.n_pos (rn c)).
Proof.
  intros Hc Hp R Lw Ht ws.
  destruct (rinv_reach early hostv part (spec_full_mr q) Hc Hp c R Lw Ht) as (_ & _ & _ & Hfq & Hout & Hf & R2).
  pose proof (trace_safe byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok (spec_full_mr q)
                (spec_full_tr_sp q) (spec_full_stable q) _ R2) as (_ & Pf & Bd & _).
  unfold beta in Pf, Bd. cbn [s_got s_fwd s_bclosed s_pos] in Pf, Bd. rewrite Hfq, map_map in Pf, Bd, Hout.
  rewrite map_map in Pf.
  split; [rewrite Hout; apply D.bs_zs|]. split; [unfold ws; rewrite map_map; exact Pf|]. split.
  - intros B. rewrite (Bd B). unfold carrier. reflexivity.
  - split; [intros r _; apply fwd_of_policy|].
    split; [intros r Hr; exact (ImplTiles.tiles_slice early _ _ _ _ r (proj2 Hf) Hr)|exact (proj2 Hf)].
Qed.
