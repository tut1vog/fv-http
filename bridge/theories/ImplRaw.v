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

    [impl_raw_secure]: for every reachable state, with a valid
    [proxy_pass] host, a connection shorter than 10^64 bytes and the
    targets and forwarded fields of the committed requests in RFC syntax
    ([ImplScope.TargetFieldsOk]):

    - the bytes on the upstream connection are the [qw_bytes_sp]
      serialisations of [fwd_of] of nginx's commits, in order;
    - the back end's requests are, position by position, [req_sim] images
      of those writes ([prefix_by]): it reads no request nginx did not
      send, in no other order, and none spanning two of nginx's writes;
    - while the back end keeps the connection open, it stands exactly at
      the end of the [|got|]-th write;
    - every write is the [NgxPolicy] image of the request nginx committed;
    - each committed request is nginx's C decision ([c_req]) on a stretch
      of the client's bytes.

    [raw_closed_frozen]: once nginx closed the client connection, nothing
    more is committed, forwarded or written, whatever the client sends. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  NgxPolicy InstH1 SpFull.
From FvNgxBridge Require ReqLineStep ImplDecide ImplConn ImplScope.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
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
      RStep (RS k n u)
        (RS k (I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length r)) (I.n_reqs n ++ [q]) c
                    (I.n_fq n ++ [q]) (I.n_out n ++ I.cwrite hostv q)) u)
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
    apply in_or_app; left; exact Hq.
  Qed.

  (** Hop 2 as a [CompTrace] state. *)
  Definition beta (c : rst) : CompTrace.st byte qwrite request :=
    St byte qwrite request (map (I.fw hostv part) (I.n_fq (rn c))) [] false
       (I.u_dlv (ru c)) (I.u_got (ru c)) (I.u_pos (ru c)) (I.u_bclosed (ru c)).

  Abbreviation Reach2 := (CompTrace.Reach byte qwrite request qw_bytes_sp qw_ok mr2).

  Definition FromWire (w : bytes) (q : D.creq) : Prop :=
    exists x r cl, D.c_req early (zs x) = D.CAcc q r cl /\ length x <= length w.

  Definition RInv (c : rst) : Prop :=
    I.n_in (rn c) = zs (firstn (length (I.n_in (rn c))) (r_wire (rkk c))) /\
    length (I.n_in (rn c)) <= r_net (rkk c) /\ r_net (rkk c) <= length (r_wire (rkk c)) /\
    I.n_fq (rn c) = I.n_reqs (rn c) /\
    I.n_out (rn c) = zs (flat_map qw_bytes_sp (map (I.fw hostv part) (I.n_fq (rn c)))) /\
    (forall q, In q (I.n_reqs (rn c)) -> FromWire (r_wire (rkk c)) q) /\
    Reach2 (beta c).

  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.

  Lemma from_wire_mono w w' q : length w <= length w' -> FromWire w q -> FromWire w' q.
  Proof. intros L (x & r & cl & E & Lx). exists x, r, cl. split; [exact E|lia]. Qed.

  (** A request nginx accepted from the wire is forwardable once its
      target and fields are. *)
  Lemma fwdable_from_wire w q :
    (Z.of_nat (length w) < 10 ^ 64)%Z -> FromWire w q -> S.TargetFieldsOk q = true -> I.Fwdable hostv q.
  Proof.
    intros Lw (x & r & cl & E & Lx) Ht.
    destruct (S.c_req_method_token _ _ _ _ _ E) as [Hm Hn].
    pose proof (S.c_req_body_le _ _ _ _ _ E).
    split; [apply (S.ok_of_split hostv q (proj1 Hc) Hm Hn); split; [exact Hc|exact Ht]|lia].
  Qed.

  Ltac rinv_easy Hin H1 H2 Hfq Hout Hf :=
    split; [exact Hin|]; split; [lia|]; split; [lia|]; split; [exact Hfq|]; split; [exact Hout|];
    split; [exact Hf|].

  Theorem rinv_reach c : RReach c ->
    (Z.of_nat (length (r_wire (rkk c))) < 10 ^ 64)%Z ->
    (forall q, In q (I.n_reqs (rn c)) -> S.TargetFieldsOk q = true) ->
    RInv c.
  Proof.
    induction 1 as [|c c' R IH St]; intros Lw Ht.
    - unfold RInv, rinit, beta. cbn. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [intros q []|]. apply RInit.
    - assert (Lw0 : (Z.of_nat (length (r_wire (rkk c))) < 10 ^ 64)%Z) by (pose proof (rstep_wire c c' St); lia).
      assert (Ht0 : forall q, In q (I.n_reqs (rn c)) -> S.TargetFieldsOk q = true).
      { intros q Hq. apply Ht. exact (rstep_reqs c c' St q Hq). }
      destruct (IH Lw0 Ht0) as (Hin & H1 & H2 & Hfq & Hout & Hf & R2). clear IH.
      destruct St as [w net n u b|w net n u|k n u d L1 L2|k n u d Cl L1 L2
                     |k n u q r cl Cl E|k n u Cl E|k n u|k n u d L1 L2|k n u q r cl B E|k n u B E|k n u];
        cbn [rkk rn ru r_wire r_fclosed r_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out
             I.u_dlv I.u_got I.u_pos I.u_bclosed] in *; unfold RInv; unfold beta in *;
        cbn [rkk rn ru r_wire r_fclosed r_net I.n_in I.n_pos I.n_reqs I.n_closed I.n_fq I.n_out
             I.u_dlv I.u_got I.u_pos I.u_bclosed].
      + (* send *)
        rewrite I.firstn_ext_app by lia.
        split; [exact Hin|]. split; [lia|]. split; [rewrite length_app; lia|]. split; [exact Hfq|].
        split; [exact Hout|]. split; [|exact R2].
        intros q Hq. apply (from_wire_mono w); [rewrite length_app; lia|exact (Hf q Hq)].
      + rinv_easy Hin H1 H2 Hfq Hout Hf. exact R2.
      + rinv_easy Hin H1 H2 Hfq Hout Hf. exact R2.
      + destruct (I.recv_any_split (I.n_in n) (r_wire k) d Hin L1 ltac:(lia)) as [E1 E2].
        rewrite E2. split; [exact E1|]. split; [lia|]. split; [lia|]. split; [exact Hfq|].
        split; [exact Hout|]. split; [exact Hf|exact R2].
      + (* accept: forward *)
        assert (Fw : FromWire (r_wire k) q).
        { exists (skipn (I.n_pos n) (firstn (length (I.n_in n)) (r_wire k))), r, cl. split.
          - unfold I.cbuf in E. rewrite Hin in E at 1. unfold ReqLineStep.zs in E |- *. rewrite <- skipn_map. exact E.
          - rewrite length_skipn, length_firstn. lia. }
        assert (Fq : I.Fwdable hostv q) by (apply (fwdable_from_wire (r_wire k)); [exact Lw|exact Fw|apply Ht; apply in_or_app; right; left; reflexivity]).
        destruct Fq as [Ok Bd].
        destruct Fw as (x & r0 & cl0 & Ex & _). destruct (I.c_req_enc_shape early x q r0 cl0 Ex) as [Enq _].
        split; [exact Hin|]. split; [lia|]. split; [lia|]. split; [rewrite Hfq; reflexivity|].
        split.
        { rewrite Hout, (I.cwrite_bridge hostv part q Enq (proj1 Hc) Bd), map_app, flat_map_app.
          cbn [map flat_map]. rewrite app_nil_r, ReqLineStep.zs_app. reflexivity. }
        split.
        { intros q' Hq'. apply in_app_or in Hq' as [Hq'|[<-|[]]]; [exact (Hf q' Hq')|].
          exists (skipn (I.n_pos n) (firstn (length (I.n_in n)) (r_wire k))), r, cl. split.
          - unfold I.cbuf in E. rewrite Hin in E at 1. unfold ReqLineStep.zs in E |- *. rewrite <- skipn_map. exact E.
          - rewrite length_skipn, length_firstn. lia. }
        eapply CompTrace.RStep; [exact R2|]. rewrite map_app. cbn [map].
        apply SWrite; [exact (fwd_of_ok hostv true part (D.areq q) Hp Ok)|reflexivity].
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
  (forall r, In r (I.n_reqs (rn c)) -> S.TargetFieldsOk r = true) ->
  let ws := map (I.fw hostv part) (I.n_reqs (rn c)) in
  D.bs (I.n_out (rn c)) = flat_map qw_bytes_sp ws /\
  prefix_by req_sim (I.u_got (ru c)) (map qw_full ws) /\
  (I.u_bclosed (ru c) = false ->
     I.u_pos (ru c) = length (flat_map qw_bytes_sp (firstn (length (I.u_got (ru c))) ws))) /\
  (forall r, In r (I.n_reqs (rn c)) -> NgxPolicy hostv (D.areq r) (qw_full (I.fw hostv part r))) /\
  (forall r, In r (I.n_reqs (rn c)) -> FromWire early (r_wire (rkk c)) r).
Proof.
  intros Hc Hp R Lw Ht ws.
  destruct (rinv_reach early hostv part (spec_full_mr q) Hc Hp c R Lw Ht) as (_ & _ & _ & Hfq & Hout & Hf & R2).
  pose proof (trace_safe byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok (spec_full_mr q)
                (spec_full_tr_sp q) (spec_full_stable q) _ R2) as (_ & Pf & Bd & _).
  unfold beta in Pf, Bd. cbn [s_got s_fwd s_bclosed s_pos] in Pf, Bd. rewrite Hfq in Pf, Bd, Hout.
  split; [rewrite Hout; apply D.bs_zs|]. split; [exact Pf|]. split.
  - intros B. rewrite (Bd B). unfold carrier. reflexivity.
  - split; [intros r _; apply fwd_of_policy|exact Hf].
Qed.
