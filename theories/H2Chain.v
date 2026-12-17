(** * X04-X07: HTTP/2 client -> nginx -> HTTP/1.1 back end, one execution

    The H1 chain ([ChainTrace]) has nginx read HTTP/1.1.  Here nginx
    reads HTTP/2: the front half is [DownOrder.H2ReachF] (the HTTP/2
    connection state machine [H2State.conn_recv], with the frame step
    that commits a stream also writing its translation), the back half
    one [CompTrace] hop to an HTTP/1.1 back end.

    - X05 (write classes): nginx's HTTP/2 writes are in [qw_ok_ws] (field
      values may carry edge whitespace), not [qw_ok].  [qw_full_ws] is
      what an RFC receiver reads off such a write (values trimmed);
      [spec_full_exact_ws]: every RFC profile is [faithful_exact] on
      [qw_ok_ws_rt] up to [req_sim] against [qw_full_ws];
      [qw_ok_ws_rt_of_ok]: a [qw_ok] write is in [qw_ok_ws_rt] and the two
      observations agree on it.  The classes are compatible through that
      observation, not equal.
    - X06 (the translation is nginx's): [h2tr s w] is
      [NgxH2Pair.ngx_v2_fwd NgxH2.ngx_h2_section] applied to stream [s]'s
      decoded field block and DATA ([msg s], the client's input), with
      nginx's configuration; no abstract [fwd] is left.
    - X04 (the HTTP/2 request and its HTTP/1.1 image): [h2_req s] is the
      request nginx accepted on stream [s] (method, [:path], the fields it
      kept, the DATA concatenation); [R_h2]: the back end's request is,
      up to [req_sim] and trimming, an [NgxPolicy] image of it.
    - X07: the joint system [HStep]/[HReach] and, at every reachable
      state ([h2_chain_safe], [h2_chain_corresp]): the back end's i-th
      commit is the i-th stream nginx committed, [R_h2]-related to the
      request of that stream; the stream is one nginx opened; distinct
      commits come from distinct streams.  Each back-end commit has
      exactly one front-end stream, and no stream is used twice.

    Model assumptions as in [DownOrder] and [ChainTrace]: store-and-
    forward (the commit step writes), one back-end connection, HPACK
    decoding and DATA reassembly given by [msg] (A7).  The RFC back end
    needs targets in [request-target] ([Hrt]), the condition of
    [NgxH2Pair.pair_h2_ngx_rfc]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd ReqFwdDev Pair
  CompSpec CompStream CompRefine CompTrace InstIdent InstH1 CrossId DownOrder NgxPolicy
  NgxH2Pair ChainTrace.
From FvHttp Require Import Exec Main.
From FvHttp Require H2State H2Wire H2Msg NgxH2 Ambiguity H1Ser Abnf ChainBatch.
Import ListNotations.

(** ** X05: the widened write class *)

Definition trim_req (r : request) : request :=
  mkRequest (req_method r) (req_target r) (req_version r) (map trimf (req_fields r)) (req_body r) (req_trailers r).

Definition qw_full_ws (w : qwrite) : request := trim_req (qw_full w).

Lemma spec_full_exact_ws q :
  faithful_exact byte qwrite request request qw_bytes qw_full_ws req_sim qw_ok_ws_rt (spec_full_mr q).
Proof.
  split.
  - intros v r c E. unfold spec_full_mr in E. rewrite spec_nil in E. discriminate E.
  - intros w y v r c Hw E. unfold spec_full_mr in E.
    destruct (spec q (qw_bytes w ++ y)) as [r0 rest c0| |] eqn:S; try discriminate E.
    injection E as <- <- _. apply spec_accept in S.
    destruct (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ S (roundtrip_ws_rt w y Hw)) as [Hs ->].
    split; [exact Hs|reflexivity].
Qed.

Lemma spec_full_tr_ws q : faithful_tr qw_bytes qw_full_ws req_sim qw_ok_ws_rt (spec_full_mr q).
Proof.
  destruct (spec_full_exact_ws q) as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

Lemma qw_ok_ws_rt_of_ok w : qw_ok w -> qw_ok_ws_rt w /\ qw_full_ws w = qw_full w.
Proof.
  intros (Hx & Hq & Hfr).
  pose proof (qser_ok_ctl_wider _ _ _ Hq) as Hc. pose proof (qser_ok_dev_wider _ _ _ Hc) as Hd.
  assert (Hdev : qw_ok_dev w) by (split; [exact Hx|split; [exact Hd|exact Hfr]]).
  pose proof (qser_ok_dev_fields _ _ _ Hd) as Hfs.
  split.
  - split; [exact (qw_ok_dev_ws w Hdev)|]. unfold qser_ok in Hq. rewrite !andb_true_iff in Hq.
    destruct Hq as [[[[[_ Ht] Htg] _] _] _]. rewrite Ht, Htg. reflexivity.
  - unfold qw_full_ws, trim_req, qw_full. cbn. rewrite (map_trimf_ctl _ Hfs). reflexivity.
Qed.

Lemma step_back_frame_P P mr (s s' : CompTrace.st byte qwrite request) e :
  CompTrace.Step byte qwrite request qw_bytes P mr s e s' -> back_ev e ->
  s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
Proof. intros H B. inversion H; subst; cbn in *; auto; contradiction. Qed.

(** ** X06, X04: nginx's translation of a stream, and the request it accepted *)
Section H2Chain.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  (** The client's input: stream [s]'s decoded field block and DATA. *)
  Variable msg : nat -> list field * list bytes.
  (** nginx's [r->headers_in.chunked] for stream [s]: left free. *)
  Variable ch : nat -> bool.

  Definition h2tr (s : nat) (w : qwrite) : Prop :=
    ngx_v2_fwd NgxH2.ngx_h2_section hostv buffering part (fst (msg s)) (ch s) (concat (snd (msg s))) = Some w.

  Definition h2_req (s : nat) : option request :=
    match NgxH2.ngx_h2_section (fst (msg s)) with
    | Some (ps, kept) =>
        match H2Msg.ps_method ps, H2Msg.ps_path ps with
        | Some m, Some t => Some (mkRequest m t (2, 0) kept (concat (snd (msg s))) [])
        | _, _ => None
        end
    | None => None
    end.

  Definition R_h2 (rin a : request) : Prop :=
    exists rout, NgxPolicy hostv rin rout /\ req_sim a (trim_req rout).

  Lemma h2tr_policy s w : h2tr s w -> exists rin, h2_req s = Some rin /\ NgxPolicy hostv rin (qw_full w).
  Proof.
    unfold h2tr, h2_req, ngx_v2_fwd.
    destruct (NgxH2.ngx_h2_section (fst (msg s))) as [[ps kept]|]; [|discriminate].
    destruct (H2Msg.ps_method ps) as [m|]; [|discriminate]. destruct (H2Msg.ps_path ps) as [t|]; [|discriminate].
    intros E. injection E as <-. eexists. split; [reflexivity|]. apply ngx_fwd_policy.
  Qed.

  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.

  Lemma h2tr_front s w : h2tr s w -> ngx_h2_front w.
  Proof.
    intros H. exists hostv, buffering, part, (fst (msg s)), (ch s), (concat (snd (msg s))).
    split; [exact H|]. split; [exact Hhost|]. intros _. apply Hpart.
  Qed.

  Lemma h2tr_ws s w : h2tr s w -> qw_ok_ws w.
  Proof. intros H. apply ngx_h2_front_ws, (h2tr_front s), H. Qed.

  (** ** X07: the joint system *)
  Abbreviation st := (CompTrace.st byte qwrite request).

  Record hj := HJ {
    h_c : H2State.conn; h_al : list nat; h_en : list nat; h_hb : list nat; h_rs : list nat; h_cm : list nat;
    h_ws : list qwrite; h_s2 : st;
  }.

  Definition hinit : hj := HJ H2State.conn0 [] [] [] [] [] [] (init _ _ _).

  Variable mr2 : mreader request byte.
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes qw_ok_ws_rt mr2).

  Definition cmn (S : hj) (f : H2Wire.frame) (res : H2State.conn_step_result) (c' : H2State.conn) : list nat :=
    committed_by early c' (h_en S ++ ended_by (h_c S) c' f) (hb_next (h_hb S) f res) (h_rs S ++ reset_by f res) (h_cm S) f.

  Definition write_all (s : st) (nw : list qwrite) : st :=
    St _ _ _ (s_fwd _ _ _ s ++ nw) (s_tail _ _ _ s) false (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s).

  Inductive HStep : hj -> hj -> Prop :=
  | HFrame S f res c' nw :
      H2State.conn_recv p r limit (h_c S) f = res -> survives res c' ->
      Forall2 h2tr (cmn S f res c') nw -> s_fclosed _ _ _ (h_s2 S) = false ->
      HStep S (HJ c' (h_al S ++ opened_by (h_c S) c' f) (h_en S ++ ended_by (h_c S) c' f) (hb_next (h_hb S) f res)
                 (h_rs S ++ reset_by f res) (h_cm S ++ cmn S f res c') (h_ws S ++ nw) (write_all (h_s2 S) nw))
  | HBack S e s2' : back_ev e -> Step2 (h_s2 S) e s2' ->
      HStep S (HJ (h_c S) (h_al S) (h_en S) (h_hb S) (h_rs S) (h_cm S) (h_ws S) s2').

  Inductive HReach : hj -> Prop :=
  | HR0' : HReach hinit
  | HRS S S' : HReach S -> HStep S S' -> HReach S'.

  Definition hfwd (_ : H2State.conn) (s : nat) (w : qwrite) : Prop := h2tr s w.

  (** The front half is a [DownOrder.H2ReachF] run, and hop 2 carries
      exactly its writes. *)
  Theorem hreach_h2f S : HReach S ->
    H2ReachF p r limit early hfwd (h_c S) (h_al S) (h_en S) (h_hb S) (h_rs S) (h_cm S) (h_ws S) /\
    s_fwd _ _ _ (h_s2 S) = h_ws S /\ s_tail _ _ _ (h_s2 S) = [] /\ s_fclosed _ _ _ (h_s2 S) = false.
  Proof.
    induction 1 as [|S S' _ (Hf & Ef & Et & Ec) St].
    - split; [apply HF0|]. cbn. auto.
    - inversion St as [S0 f res c' nw Er Sv Fw Fc | S0 e s2' Be S2]; subst; cbn [h_c h_al h_en h_hb h_rs h_cm h_ws h_s2].
      + split; [|unfold write_all; cbn; rewrite Ef; auto].
        eapply HFStep; [exact Hf|reflexivity|exact Sv|]. exact Fw.
      + split; [exact Hf|]. destruct (step_back_frame_P _ _ _ _ _ S2 Be) as (E1 & E2 & E3).
        rewrite E1, E2, E3. auto.
  Qed.

  Hypothesis Hrt : forall s w, h2tr s w -> rt_target w = true.

  Lemma h2tr_ok s w : h2tr s w -> qw_ok_ws_rt w.
  Proof. intros H. split; [exact (h2tr_ws s w H)|]. exact (Hrt s w H). Qed.

  Lemma forall2_ok l nw : Forall2 h2tr l nw -> Forall qw_ok_ws_rt nw.
  Proof. induction 1; constructor; [apply (h2tr_ok _ _ H)|exact IHForall2]. Qed.

  Lemma write_all_reach s nw : Reach _ _ _ qw_bytes qw_ok_ws_rt mr2 s -> s_fclosed _ _ _ s = false ->
    Forall qw_ok_ws_rt nw -> Reach _ _ _ qw_bytes qw_ok_ws_rt mr2 (write_all s nw).
  Proof.
    revert s. induction nw as [|w nw IH] using rev_ind; intros s R Fc F.
    - unfold write_all. rewrite app_nil_r. destruct s; cbn in *. subst. exact R.
    - apply Forall_app in F as [F1 F2]. inversion F2 as [|? ? Pw _]; subst.
      pose proof (IH s R Fc F1) as R1.
      replace (write_all s (nw ++ [w])) with
        (St _ _ _ (s_fwd _ _ _ (write_all s nw) ++ [w]) (s_tail _ _ _ (write_all s nw)) false
            (s_dlv _ _ _ (write_all s nw)) (s_got _ _ _ (write_all s nw)) (s_pos _ _ _ (write_all s nw))
            (s_bclosed _ _ _ (write_all s nw)))
        by (unfold write_all; cbn; rewrite app_assoc; reflexivity).
      eapply CompTrace.RStep; [exact R1|]. apply SWrite; [exact Pw|reflexivity].
  Qed.

  Theorem hreach_reach2 S : HReach S -> Reach _ _ _ qw_bytes qw_ok_ws_rt mr2 (h_s2 S).
  Proof.
    induction 1 as [|S S' H IH St]; [apply CompTrace.RInit|].
    inversion St as [S0 f res c' nw Er Sv Fw Fc | S0 e s2' Be S2]; subst; cbn [h_s2].
    - apply write_all_reach; [exact IH|exact Fc|].
      exact (forall2_ok _ _ Fw).
    - eapply CompTrace.RStep; [exact IH|exact S2].
  Qed.

  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes qw_full_ws req_sim qw_ok_ws_rt mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Theorem h2_chain_safe S : HReach S ->
    Inv byte qwrite request request qw_bytes qw_full_ws req_sim qw_ok_ws_rt (h_s2 S) /\
    prefix_by req_sim (s_got _ _ _ (h_s2 S)) (map qw_full_ws (h_ws S)) /\
    length (h_ws S) = length (h_cm S) /\ Forall2 h2tr (h_cm S) (h_ws S).
  Proof.
    intros H. pose proof (trace_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ (hreach_reach2 S H)) as I.
    destruct (hreach_h2f S H) as (Hf & Ef & _).
    split; [exact I|]. split; [destruct I as (_ & P & _); rewrite <- Ef; exact P|].
    clear -Hf. induction Hf as [|c al en hb rs cm ws f res c' nw R [L F] Ec Sv Fw].
    - split; constructor.
    - split; [rewrite !length_app, L, (Forall2_length Fw); reflexivity|]. apply Forall2_app; [exact F|exact Fw].
  Qed.

  (** Each back-end commit has exactly one front-end stream: the i-th
      stream nginx committed, opened on the connection, translated into
      the i-th write; its request is [R_h2]-related to the commit; and
      distinct commits have distinct streams. *)
  Theorem h2_chain_corresp S : HReach S ->
    (forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
       exists s w rin, nth_error (h_cm S) i = Some s /\ nth_error (h_ws S) i = Some w /\ h2tr s w /\
         In s (h_al S) /\ h2_req s = Some rin /\ R_h2 rin a) /\
    (forall i j, i < length (s_got _ _ _ (h_s2 S)) -> j < length (s_got _ _ _ (h_s2 S)) ->
       nth i (h_cm S) 0 = nth j (h_cm S) 0 -> i = j).
  Proof.
    intros H. destruct (h2_chain_safe S H) as (_ & P & L & F).
    destruct (hreach_h2f S H) as (Hf & _).
    destruct (h2_downgrade_id p r limit early 0 _ _ _ _ _ _ (h2f_h2 _ _ _ _ _ _ _ _ _ _ _ _ Hf)) as [Inj Dom].
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    split.
    - intros i a Ea. destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ P) i a Ea) as (v & Ev & Hs).
      apply nth_error_firstn_some in Ev. rewrite nth_error_map in Ev.
      destruct (nth_error (h_ws S) i) as [w|] eqn:Ew; [|discriminate Ev]. injection Ev as <-.
      destruct (forall2_nth_error _ _ _ _ _ F Ew) as (s & Es & Ht).
      destruct (h2tr_policy s w Ht) as (rin & Er & Pol).
      assert (Li : i < length (h_cm S)) by (apply nth_error_Some; congruence).
      exists s, w, rin. split; [exact Es|]. split; [first [exact Ew|reflexivity]|]. split; [exact Ht|].
      split; [pose proof (Dom i Li) as D; rewrite (nth_error_nth _ _ 0 Es) in D; exact D|]. split; [exact Er|].
      exists (qw_full w). split; [exact Pol|exact Hs].
    - intros i j Li Lj E. apply Inj; [lia|lia|exact E].
  Qed.
End H2Chain.
