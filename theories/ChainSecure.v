(** * Z03: one composite chain specification, on the same execution

    [ChainSecure X O B L A := X /\ O /\ B /\ L /\ A], with [XSecure]
    kept as its first component.  For each front protocol the five parts
    are stated on one execution [S] and proved together:

    - [X]: [XSpec.XSecure]: every back-end commit is the image, under the
      protocol's relation, of a distinct request nginx accepted;
    - [O] (origin): if the back end's origin record agrees with the front
      end's through the commit list ([CrossOrigin.OriginAgree]), the
      origin the back end attributes to its i-th request is the stream
      nginx committed i-th, and that stream's request is related to it;
    - [B] (boundary): the back end's read position is the end of the
      [|got|]-th write on hop 2 (no request read across a boundary), and
      for HTTP/2 the back end's body is exactly the stream's DATA, for
      HTTP/3 the committed bytes are all of the stream's bytes;
    - [L] (lifecycle): HTTP/1.1: the back end committed no more requests
      than nginx wrote, nginx wrote no more than it committed on hop 1;
      HTTP/2: each committed stream was opened and ended, and neither
      half-closed by nginx nor reset, at its commit; HTTP/3: each was
      opened and had all its bytes (Data Recvd), the commit's outcome is
      unchanged at the end of the run;
    - [A] (commit accepted): HTTP/1.1: nginx committed the front request
      at that position; HTTP/2: nginx's message layer accepted it
      ([H2Accept.H2ImplementationAccepted]) and every RFC profile it is
      compatible with accepts it with the same content; HTTP/3: the RFC
      9114 message layer accepted the committed bytes at commit time.

    All five are conclusions of the same premises as the existing final
    theorems; [Sat] shows those premises are met non-trivially. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair ReqFwdSp CompSpec CompStream CompRefine CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair ScopeCompose ChainTrace SecObs H2Chain H3Chain SFChain XSpec CrossOrigin H2Accept H3Bound SpFull.
From FvHttp Require H2State QpackH3 Qpack H3Msg H2Msg H1Ser Abnf Hpack.
Import ListNotations.

Definition ChainSecure (X O B L A : Prop) : Prop := X /\ O /\ B /\ L /\ A.

(** Hop 2's read position is at a write boundary. *)
Definition BoundaryHop (wb : qwrite -> bytes) (s2 : CompTrace.st byte qwrite request) : Prop :=
  s_bclosed _ _ _ s2 = false ->
  s_pos _ _ _ s2 = length (flat_map wb (firstn (length (s_got _ _ _ s2)) (s_fwd _ _ _ s2))).

Lemma forall2_nth_r {X Y} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall i b, nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ R a b.
Proof.
  induction 1 as [|x y l1 l2 Hr F IH]; intros [|i] b E; cbn in E; try discriminate.
  - injection E as <-. exists x. auto.
  - exact (IH i b E).
Qed.

(** ** HTTP/1.1 *)
Section H1.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable q : Profile.
  Variable O : Type.
  Variables (orgsB orgsF : nat -> O).

  Definition OriginSecure1 (S : jst) : Prop :=
    let n := length (s_got _ _ _ (j2 S)) in
    OriginAgree O orgsB orgsF (seq 0 n) n ->
    forall i a, nth_error (s_got _ _ _ (j2 S)) i = Some a ->
      exists r1, orgsB i = orgsF i /\ front_h1 S i r1 /\ R_chain req_sim hostv a r1.

  (** R03: the counts, and the closed client connection frozen: once
      nginx has closed it, no step of the joint execution changes its
      commits or its hop-2 writes ([SecObs.trace_closed_frozen]). *)
  Definition LifecycleSecure1 (S : jst) : Prop :=
    length (s_got _ _ _ (j2 S)) <= length (s_fwd _ _ _ (j2 S)) /\
    length (s_fwd _ _ _ (j2 S)) <= length (s_got _ _ _ (j1 S)) /\
    (s_bclosed _ _ _ (j1 S) = true -> forall S', JStep lim early hostv buffering part (spec_full_mr q) S S' ->
       s_got _ _ _ (j1 S') = s_got _ _ _ (j1 S) /\ s_fwd _ _ _ (j2 S') = s_fwd _ _ _ (j2 S) /\
       s_bclosed _ _ _ (j1 S') = true).

  Definition CommitAccepted1 (S : jst) : Prop :=
    forall i a, nth_error (s_got _ _ _ (j2 S)) i = Some a ->
      exists rin w, nth_error (s_got _ _ _ (j1 S)) i = Some rin /\ nth_error (s_fwd _ _ _ (j2 S)) i = Some w /\
        NgxPolicy hostv rin (qw_full w).

  Definition ChainSecure1 (S : jst) : Prop :=
    ChainSecure
      (XSecure (seq 0 (length (s_got _ _ _ (j2 S)))) (front_h1 S) (fun q a => R_chain req_sim hostv a q) (s_got _ _ _ (j2 S)))
      (OriginSecure1 S) (BoundaryHop qw_bytes_sp (j2 S)) (LifecycleSecure1 S) (CommitAccepted1 S).

  Theorem h1_chain_secure S : JReach lim early hostv buffering part (spec_full_mr q) S -> ChainSecure1 S.
  Proof.
    intros H.
    pose proof (h1_xsecure lim early hostv buffering part (spec_full_mr q) req_sim (spec_full_tr_sp q) (spec_full_stable q) S H) as X.
    destruct (chain_trace_safe lim early hostv buffering part (spec_full_mr q) req_sim (spec_full_tr_sp q) (spec_full_stable q) S H)
      as ((_ & (_ & P2 & B2 & _) & (F & _)) & _).
    assert (L1 : length (s_got _ _ _ (j2 S)) <= length (s_fwd _ _ _ (j2 S))).
    { destruct P2 as (k & Lk & F2). pose proof (Forall2_length F2) as E. rewrite length_firstn, length_map in E. lia. }
    assert (L2 : length (s_fwd _ _ _ (j2 S)) <= length (s_got _ _ _ (j1 S))).
    { pose proof (Forall2_length F) as E. rewrite length_firstn in E. lia. }
    split; [exact X|]. split; [|split; [exact B2|split; [split; [exact L1|split; [exact L2|intros C S' St; exact (trace_closed_frozen _ _ _ _ _ _ S S' St C)]]|]]].
    - intros Ag i a Ea. destruct X as [C _]. destruct (C i a Ea) as (u & r1 & Eu & Fr & Rr).
      assert (Li : i < length (s_got _ _ _ (j2 S))) by (apply nth_error_Some; congruence).
      rewrite nth_error_seq in Eu. destruct (Nat.ltb_spec i (length (s_got _ _ _ (j2 S)))); [|lia].
      injection Eu as <-. exists r1. split; [|split; [exact Fr|exact Rr]].
      rewrite (Ag i Li), seq_nth by exact Li. reflexivity.
    - intros i a Ea.
      assert (Li : i < length (s_fwd _ _ _ (j2 S))).
      { assert (i < length (s_got _ _ _ (j2 S))) by (apply nth_error_Some; congruence). lia. }
      destruct (nth_error (s_fwd _ _ _ (j2 S)) i) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
      destruct (forall2_nth_r _ _ _ F i w Ew) as (rin & Er & Hp).
      apply nth_error_firstn_some in Er. exists rin, w. auto.
  Qed.
End H1.

(** ** HTTP/2 (store and forward) *)
Section H2.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Variable q : Profile.
  Variable O : Type.
  Variables (orgsB orgsF : nat -> O).

  Definition OriginSecure2 (S : hj) : Prop :=
    OriginAgree O orgsB orgsF (h_cm S) (length (s_got _ _ _ (h_s2 S))) ->
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s rin, nth_error (h_cm S) i = Some s /\ orgsB i = orgsF s /\ front_h2 S s rin /\ R_h2 hostv rin a.

  Definition BoundarySecure2 (S : hj) : Prop :=
    BoundaryHop qw_bytes_sp (h_s2 S) /\
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s x, nth_error (h_log S) i = Some (s, x) /\ req_body a = concat (i_data x).

  Definition LifecycleSecure2 (S : hj) : Prop :=
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s k c al en hb rs cm, nth_error (h_cm S) i = Some s /\ k <= length (h_fr S) /\
        h2_run p r limit false H2State.conn0 [] [] [] [] [] (map fst (firstn k (h_fr S))) = Some (c, al, en, hb, rs, cm) /\
        In s cm /\ In s al /\ In s en /\ ~ In s hb /\ ~ In s rs.

  Definition CommitAccepted2 (S : hj) : Prop :=
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s x rin, nth_error (h_log S) i = Some (s, x) /\ H2ImplementationAccepted x rin /\
        forall mp, H2Compat mp x -> exists qr, H2RFCMessageAccepted mp x qr /\ H2Msg.q_body qr = req_body a.

  Definition ChainSecure2 (S : hj) : Prop :=
    ChainSecure (XSecure (h_cm S) (front_h2 S) (R_h2 hostv) (s_got _ _ _ (h_s2 S)))
      (OriginSecure2 S) (BoundarySecure2 S) (LifecycleSecure2 S) (CommitAccepted2 S).

  Theorem h2_chain_secure S :
    H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
    HReach p r limit false hostv buffering part hp ch qw_bytes_sp (spec_full_mr q) S -> rt_ok (h_ws S) ->
    ChainSecure2 S.
  Proof.
    intros Hh Hp H Rt.
    destruct (h2_chain_store_forward p r limit hostv buffering part hp ch q S Hh Hp H Rt) as [SF _].
    split; [exact (h2_xsecure p r limit false hostv buffering part hp ch q S Hh Hp H Rt)|].
    split; [|split; [split|split]].
    - intros Ag i a Ea.
      destruct (h2_origin_corresp O p r limit false hostv buffering part hp ch q Hh Hp orgsF orgsB S H Rt Ag i a Ea)
        as (s & x & rin & Es & Eo & El & Er & Hr & _).
      exists s, rin. split; [exact Es|]. split; [exact Eo|]. split; [|exact Hr].
      exists x. split; [exact (nth_error_In _ _ El)|exact Er].
    - destruct (h2_chain_safe p r limit false hostv buffering part hp ch Hh Hp qw_bytes_sp (spec_full_mr q)
                  (spec_full_tr_ws_sp q) (spec_full_stable q) S H Rt) as ((_ & _ & B & _) & _).
      exact B.
    - intros i a Ea. destruct (SF i a Ea) as (s & x & k & c & al & en & hb & rs & cm & hst & I & rin & Es & El & Lk & Er & Ic & Ia & Ie & Nh & Nr & Ei & Ex & Hq & Hr & Eb).
      exists s, x. auto.
    - intros i a Ea. destruct (SF i a Ea) as (s & x & k & c & al & en & hb & rs & cm & hst & I & rin & Es & El & Lk & Er & Ic & Ia & Ie & Nh & Nr & _).
      exists s, k, c, al, en, hb, rs, cm. auto 10.
    - intros i a Ea.
      destruct (h2_commit_accepted p r limit hostv buffering part hp ch q S Hh Hp H Rt i a Ea)
        as (s & x & rin & _ & El & Ia & _ & _ & C).
      exists s, x, rin. split; [exact El|]. split; [exact Ia|].
      intros mp Cm. destruct (C mp Cm) as (qr & A & Eb & _). exists qr. auto.
  Qed.
End H2.

(** ** HTTP/3 (store and forward) *)
Section H3.
  Variables (lim : nat) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (q : Profile) (t0 : Qpack.dqtable).
  Variable O : Type.
  Variables (orgsB orgsF : nat -> O).

  Definition OriginSecure3 (S : j3) : Prop :=
    OriginAgree O orgsB orgsF (t_cm (j_h3 S)) (length (s_got _ _ _ (j_s2 S))) ->
    forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
      exists s rin, nth_error (t_cm (j_h3 S)) i = Some s /\ orgsB i = orgsF s /\ front_h3 reject S s rin /\ R_h2 hostv rin a.

  Definition BoundarySecure3 (S : j3) : Prop :=
    BoundaryHop qw_bytes_sp (j_s2 S) /\
    forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
      exists s c0 x, nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\ x = t_rb (j_h3 S) s.

  Definition LifecycleSecure3 (S : j3) : Prop :=
    forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
      exists s c0 x, nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\
        In s (h3_opened (t_n (j_h3 S))) /\ In s (t_dr (j_h3 S)) /\
        H3Msg.h3_outcome_q reject (QpackH3.dq_conn s (t_c (j_h3 S))) mp true x =
        H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true x.

  Definition CommitAccepted3 (S : j3) : Prop :=
    forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
      exists s c0 x rq, nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\
        H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true x = H3Msg.OAccept rq.

  Definition ChainSecure3 (S : j3) : Prop :=
    ChainSecure (XSecure (t_cm (j_h3 S)) (front_h3 reject S) (R_h2 hostv) (s_got _ _ _ (j_s2 S)))
      (OriginSecure3 S) (BoundarySecure3 S) (LifecycleSecure3 S) (CommitAccepted3 S).

  Theorem h3_chain_secure S :
    H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
    J3Reach lim false reject mp qpf sget promised hostv buffering part qw_bytes_sp (spec_full_mr q) t0 S ->
    rt_ok (t_ws (j_h3 S)) -> ChainSecure3 S.
  Proof.
    intros Hh Hp H Rt.
    destruct (h3_chain_store_forward lim reject mp qpf sget promised hostv buffering part q t0 S Hh Hp H Rt) as [SF _].
    split; [exact (h3_xsecure lim false reject mp qpf sget promised hostv buffering part q t0 S Hh Hp H Rt)|].
    split; [|split; [split|split]].
    - intros Ag i a Ea.
      destruct (h3_origin_corresp O lim false reject mp qpf sget promised hostv buffering part q t0 Hh Hp orgsF orgsB S H Rt Ag i a Ea)
        as (s & c0 & x & rin & Es & Eo & El & Hr & R & _).
      exists s, rin. split; [exact Es|]. split; [exact Eo|]. split; [|exact R].
      exists c0, x. split; [exact (nth_error_In _ _ El)|exact Hr].
    - destruct (h3_chain_safe lim false reject mp qpf sget promised hostv buffering part qw_bytes_sp (spec_full_mr q) t0
                  Hh Hp (spec_full_tr_ws_sp q) (spec_full_stable q) S H Rt) as ((_ & _ & B & _) & _).
      exact B.
    - intros i a Ea. destruct (SF i a Ea) as (s & c0 & x & rin & rq & _ & El & _ & _ & _ & Ex & _).
      exists s, c0, x. auto.
    - intros i a Ea. destruct (SF i a Ea) as (s & c0 & x & rin & rq & _ & El & Io & Idr & A0 & _ & Af & _).
      exists s, c0, x. split; [exact El|]. split; [exact Io|]. split; [exact Idr|]. rewrite Af, A0. reflexivity.
    - intros i a Ea. destruct (SF i a Ea) as (s & c0 & x & rin & rq & _ & El & _ & _ & A0 & _).
      exists s, c0, x, rq. auto.
  Qed.
End H3.

(** ** R02: the strongest HTTP/3 entry point

    On the bound execution ([H3Bound.J3ReachB], sections read off the
    HEADERS bytes), the composite specification and the binding of every
    commit's header fields to its bytes, in one statement. *)
Definition FieldsBound3 (reject : nat -> bool) (mp : H2Msg.mprofile) (qpf : Qpack.qprofile)
  (sget : nat -> option field) (S : j3) : Prop :=
  forall s c0 x, In (s, c0, x) (t_log (j_h3 S)) ->
    x = t_rb (j_h3 S) s /\
    exists m hs q k sec r tb t1,
      H3Wire.h3_front reject true x = H3Wire.NOk m /\
      QpackH3.dq_conn s c0 0 (H3Wire.n_header m) = H3Msg.QdOk hs /\
      H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true x = H3Msg.OAccept q /\
      QpackH3.sec_at c0 s 0 = Some (k, sec) /\
      H3Live.qprefix_parse (H3Wire.n_header m) = Some r /\ InstQpack.qsec_of_raw tb r = Some sec /\
      QpackH3.tbl_later t1 (QpackH3.qc_tbl c0) /\ QpackH3.qdec_sec qpf sget t1 sec = H3Msg.QdOk hs.

Theorem h3_chain_secure_bound lim reject mp qpf sget promised hostv buffering part q t0 O orgsB orgsF S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  J3ReachB lim reject mp qpf sget promised hostv buffering part qw_bytes_sp (spec_full_mr q) t0 S ->
  rt_ok (t_ws (j_h3 S)) ->
  ChainSecure3 reject mp hostv O orgsB orgsF S /\ FieldsBound3 reject mp qpf sget S.
Proof.
  intros Hh Hp H Rt. split.
  - exact (h3_chain_secure lim reject mp qpf sget promised hostv buffering part q t0 O orgsB orgsF S Hh Hp
             (j3reachb_reach _ _ _ _ _ _ _ _ _ _ _ _ S H) Rt).
  - intros s c0 x I. exact (h3_commit_fields_bound _ _ _ _ _ _ _ _ _ _ _ _ S s c0 x H I).
Qed.

