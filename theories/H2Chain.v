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

    Y01: the client's input is the run's own frames.  Each stream's
    field block, decoded with the connection's HPACK state, and its DATA
    payloads are read off the frames the connection accepted ([sin],
    [in_frame], [in_run]); a commit logs the stream's input of that
    moment ([h_log]); [h2_commit_input_bound], [h2_commit_fields_exact],
    [h2_commit_body_exact] tie the back end's request to those frames.
    Y02: the RFC back end needs targets in [request-target], asked of the
    run's writes only ([rt_ok]).  Y03: hop 2's serializer is a parameter;
    [spec_full_exact_ws_sp] and [h2_chain_corresp_sp] are the statements
    on the bytes nginx sends ([ReqFwdSp.qw_bytes_sp]).

    Model assumptions as in [DownOrder] and [ChainTrace]: store-and-
    forward (the commit step writes), one back-end connection; nginx's
    HPACK decoder is [Hpack.hdecode_st] (A7). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd ReqFwdDev Pair
  CompSpec CompStream CompRefine CompTrace InstIdent InstH1 CrossId DownOrder NgxPolicy
  NgxH2Pair ChainTrace.
From FvHttp Require Import Exec Main.
From FvHttp Require H2State H2Wire H2Msg NgxH2 Ambiguity H1Ser Abnf ChainBatch Hpack NgxHeaders.
From FvHttp Require Import ReqFwdSp Abnf.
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

Lemma step_back_frame_P wb P mr (s s' : CompTrace.st byte qwrite request) e :
  CompTrace.Step byte qwrite request wb P mr s e s' -> back_ev e ->
  s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
Proof. intros H B. inversion H; subst; cbn in *; auto; contradiction. Qed.

(** ** Y03: nginx's own serialization ([ReqFwdSp.qw_bytes_sp])

    nginx writes "name: value" (one SP after the colon).  That is
    [qw_bytes] of [sp_w w], the write with one SP in front of each value
    ([ReqFwdSp.qw_bytes_sp_w]); on [qw_ok_ws_rt] the extra SP is edge
    whitespace the RFC reader trims, so [sp_w w] stays in the class and
    reads as the same trimmed request ([qw_full_ws_sp]).  The RFC back end
    is faithful on [qw_bytes_sp] too ([spec_full_exact_ws_sp]), so the
    cross-protocol theorems hold with the bytes nginx actually sends
    ([h2_chain_corresp_sp], [H3Chain.h3_chain_corresp_sp]). *)
Lemma trimf_sp f : trimf (fst f, SP :: snd f) = trimf f.
Proof. destruct f as [n v]. reflexivity. Qed.

Lemma map_trimf_sp fs : map trimf (sp_values fs) = map trimf fs.
Proof. induction fs as [|f fs IH]; [reflexivity|]. cbn [sp_values map]. rewrite trimf_sp. f_equal. exact IH. Qed.

Lemma flr_ok_sp f : flr_ok f = true -> flr_ok (fst f, SP :: snd f) = true.
Proof.
  unfold flr_ok. cbn [snd]. intros H. apply matchb_spec in H. apply matchb_spec.
  pose proof (alpha_ok_sound _ _ _ NgxHeaders.field_rest_ctl_vbyte H) as Hv.
  apply NgxHeaders.flr_ctl_all. constructor.
  - apply NgxHeaders.vbyte_not_ctl_end. reflexivity.
  - eapply Forall_impl; [|exact Hv]. intros b Hb. apply NgxHeaders.vbyte_not_ctl_end. exact Hb.
Qed.

Lemma forallb_flr_sp fs : forallb flr_ok fs = true -> forallb flr_ok (sp_values fs) = true.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [sp_values map forallb]. rewrite !andb_true_iff.
  intros [H1 H2]. split; [exact (flr_ok_sp f H1)|exact (IH H2)].
Qed.

Lemma qw_ok_ws_rt_sp w : qw_ok_ws_rt w -> qw_ok_ws_rt (sp_w w).
Proof.
  destruct w as [hx m t fs fr body]. intros ((Hx & Hq & Hfr) & Ht). unfold sp_w. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  split; [|exact Ht]. split; [exact Hx|]. split.
  - cbn [qw_m qw_t qw_fs]. unfold qser_ok_ws in *. rewrite andb_true_iff in *. destruct Hq as [Hd Hf].
    rewrite map_trimf_sp. split; [exact Hd|exact (forallb_flr_sp _ Hf)].
  - cbn [qw_fs qw_fr qw_body]. rewrite map_trimf_sp. exact Hfr.
Qed.

Lemma qw_full_ws_sp w : qw_full_ws (sp_w w) = qw_full_ws w.
Proof. destruct w as [hx m t fs fr body]. unfold qw_full_ws, trim_req, qw_full, sp_w. cbn. rewrite map_trimf_sp. reflexivity. Qed.

Lemma spec_full_exact_ws_sp q :
  faithful_exact byte qwrite request request qw_bytes_sp qw_full_ws req_sim qw_ok_ws_rt (spec_full_mr q).
Proof.
  destruct (spec_full_exact_ws q) as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. rewrite <- qw_bytes_sp_w in E.
  destruct (Hf (sp_w w) y v r c (qw_ok_ws_rt_sp w Hw) E) as [H1 H2]. rewrite qw_full_ws_sp in H1. auto.
Qed.

Lemma spec_full_tr_ws_sp q : faithful_tr qw_bytes_sp qw_full_ws req_sim qw_ok_ws_rt (spec_full_mr q).
Proof.
  destruct (spec_full_exact_ws_sp q) as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

(** Y02: the target condition of the RFC back end ([rt_target]), asked
    of a run's own writes rather than of every write nginx could make. *)
Definition rt_ok (ws : list qwrite) : Prop := Forall (fun w => rt_target w = true) ws.

Lemma ok_rt_ok nw : Forall qw_ok_ws nw -> rt_ok nw -> Forall qw_ok_ws_rt nw.
Proof. induction 1 as [|w l Hw _ IH]; intros R; inversion R; subst; constructor; [split; assumption|apply IH; assumption]. Qed.

(** ** Y01: a stream's input, read off the frames of the run

    [sin]: what the frames of one execution put on a stream so far -- the
    field block being collected ([i_blk], HEADERS then CONTINUATION
    fragments, padding and priority stripped), the decoded header
    section ([i_fs]), the DATA payloads in order (padding stripped,
    [i_data]), the decoded trailer section ([i_tr]).  A block is decoded
    when its END_HEADERS arrives, with the connection's HPACK state
    ([Hpack.hdecode_st], blocks in arrival order: RFC 9113 §4.3); a
    decoding failure is a connection error, and the run has no step
    then.  Padding is stripped without verification
    ([H2Wire.strip_pad_irrelevant]: verifying can only reject). *)
Record sin := SIn { i_blk : bytes; i_fs : option (list field); i_data : list bytes; i_tr : option (list field) }.

Definition sin0 : sin := SIn [] None [] None.

Definition upd_in (I : nat -> sin) (s : nat) (x : sin) : nat -> sin := fun s' => if Nat.eqb s' s then x else I s'.

Section Input.
  Variable hp : Hpack.hprofile.

  Definition close_blk (hst : Hpack.hstate) (I : nat -> sin) (s : nat) (blk : bytes) (endh : bool)
    : option (Hpack.hstate * (nat -> sin)) :=
    let x := I s in
    if endh then
      match Hpack.hdecode_st hp hst blk with
      | None => None
      | Some (fs, hst') =>
          Some (hst', upd_in I s (match i_fs x with
                                  | None => SIn [] (Some fs) (i_data x) (i_tr x)
                                  | Some _ => SIn [] (i_fs x) (i_data x) (Some fs)
                                  end))
      end
    else Some (hst, upd_in I s (SIn blk (i_fs x) (i_data x) (i_tr x))).

  Definition in_frame0 (hst : Hpack.hstate) (I : nat -> sin) (f : H2Wire.frame) : option (Hpack.hstate * (nat -> sin)) :=
    let s := H2Wire.f_sid f in
    let fl := H2Wire.f_flags f in
    if Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS then
      match H2Wire.strip_headers false fl (H2Wire.f_payload f) with
      | Some frag => close_blk hst I s frag (H2Wire.has_flag fl H2Wire.FL_END_HEADERS)
      | None => None
      end
    else if Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION then
      close_blk hst I s (i_blk (I s) ++ H2Wire.f_payload f) (H2Wire.has_flag fl H2Wire.FL_END_HEADERS)
    else if Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA then
      match H2Wire.strip_pad false (H2Wire.has_flag fl H2Wire.FL_PADDED) (H2Wire.f_payload f) with
      | Some d => let x := I s in Some (hst, upd_in I s (SIn (i_blk x) (i_fs x) (i_data x ++ [d]) (i_tr x)))
      | None => None
      end
    else Some (hst, I).

  (** Z06: a frame the stream did not accept ([ok] false: the connection
      answered with a stream error) still goes through the HPACK decoder,
      which keeps the connection's table in step (RFC 9113 §4.3), but
      adds nothing to the stream's input.  R01: the field block it
      carries is still assembled ([i_blk]), so that a CONTINUATION that
      follows a rejected HEADERS frame decodes the whole block: the
      decoder state does not depend on which frames the streams accepted
      ([H2Glue.in_run_ok_hst]). *)
  Definition keep_blk (I I' : nat -> sin) (s : nat) : nat -> sin :=
    upd_in I s (SIn (i_blk (I' s)) (i_fs (I s)) (i_data (I s)) (i_tr (I s))).

  Definition in_frame (hst : Hpack.hstate) (I : nat -> sin) (f : H2Wire.frame) (ok : bool)
    : option (Hpack.hstate * (nat -> sin)) :=
    match in_frame0 hst I f with
    | Some (hst', I') => Some (hst', if ok then I' else keep_blk I I' (H2Wire.f_sid f))
    | None => None
    end.

  Definition in0 : Hpack.hstate * (nat -> sin) := (Hpack.hstate0 hp, fun _ => sin0).

  Fixpoint in_run (st : Hpack.hstate * (nat -> sin)) (fs : list (H2Wire.frame * bool)) : option (Hpack.hstate * (nat -> sin)) :=
    match fs with
    | [] => Some st
    | (f, ok) :: fs' => match in_frame (fst st) (snd st) f ok with Some st' => in_run st' fs' | None => None end
    end.

  Lemma in_run_app st fs f ok : in_run st (fs ++ [(f, ok)]) =
    match in_run st fs with Some st' => in_frame (fst st') (snd st') f ok | None => None end.
  Proof.
    revert st. induction fs as [|[g o] fs IH]; intros st; cbn.
    - destruct (in_frame (fst st) (snd st) f ok) as [[a b]|]; reflexivity.
    - destruct (in_frame (fst st) (snd st) g o) as [st1|]; [apply IH|reflexivity].
  Qed.
End Input.

(** Whether the stream accepted the frame. *)
Definition ok_of (res : H2State.conn_step_result) : bool :=
  match res with H2State.CStepOk _ => true | _ => false end.

(** ** X06, X04: nginx's translation of a stream, and the request it accepted *)
Section H2Chain.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  (** The connection's HPACK decoder profile. *)
  Variable hp : Hpack.hprofile.
  (** nginx's [r->headers_in.chunked] for stream [s]: left free. *)
  Variable ch : nat -> bool.

  (** nginx's write for stream [s] whose input in this run is [x]: the
      decoded header section and the DATA payloads of the frames read. *)
  Definition h2tr (x : sin) (s : nat) (w : qwrite) : Prop :=
    match i_fs x with
    | Some hs => ngx_v2_fwd NgxH2.ngx_h2_section hostv buffering part hs (ch s) (concat (i_data x)) = Some w
    | None => False
    end.

  Definition h2_req (x : sin) : option request :=
    match i_fs x with
    | Some hs =>
        match NgxH2.ngx_h2_section hs with
        | Some (ps, kept) =>
            match H2Msg.ps_method ps, H2Msg.ps_path ps with
            | Some m, Some t => Some (mkRequest m t (2, 0) kept (concat (i_data x)) [])
            | _, _ => None
            end
        | None => None
        end
    | None => None
    end.

  Definition R_h2 (rin a : request) : Prop :=
    exists rout, NgxPolicy hostv rin rout /\ req_sim a (trim_req rout).

  Lemma h2tr_policy x s w : h2tr x s w -> exists rin, h2_req x = Some rin /\ NgxPolicy hostv rin (qw_full w).
  Proof.
    unfold h2tr, h2_req, ngx_v2_fwd. destruct (i_fs x) as [hs|]; [|contradiction].
    destruct (NgxH2.ngx_h2_section hs) as [[ps kept]|]; [|discriminate].
    destruct (H2Msg.ps_method ps) as [m|]; [|discriminate]. destruct (H2Msg.ps_path ps) as [t|]; [|discriminate].
    intros E. injection E as <-. eexists. split; [reflexivity|]. apply ngx_fwd_policy.
  Qed.

  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.

  Lemma h2tr_front x s w : h2tr x s w -> ngx_h2_front w.
  Proof.
    unfold h2tr. destruct (i_fs x) as [hs|] eqn:E; [|contradiction]. intros H.
    exists hostv, buffering, part, hs, (ch s), (concat (i_data x)).
    split; [exact H|]. split; [exact Hhost|]. intros _. apply Hpart.
  Qed.

  Lemma h2tr_ws x s w : h2tr x s w -> qw_ok_ws w.
  Proof. intros H. apply ngx_h2_front_ws, (h2tr_front x s), H. Qed.

  (** ** X07: the joint system *)
  Abbreviation st := (CompTrace.st byte qwrite request).

  (** [h_fr]: the frames of the run the connection survived, in order, each
      with whether its stream accepted it ([ok_of]);
      [h_hp], [h_in]: the HPACK state and the streams' inputs they give;
      [h_log]: each commit with the stream's input at that moment. *)
  Record hj := HJ {
    h_c : H2State.conn; h_al : list nat; h_en : list nat; h_hb : list nat; h_rs : list nat; h_cm : list nat;
    h_ws : list qwrite; h_s2 : st;
    h_fr : list (H2Wire.frame * bool); h_hp : Hpack.hstate; h_in : nat -> sin; h_log : list (nat * sin);
  }.

  Definition hinit : hj := HJ H2State.conn0 [] [] [] [] [] [] (init _ _ _) [] (Hpack.hstate0 hp) (fun _ => sin0) [].

  (** Hop 2's serializer: [qw_bytes], or nginx's [qw_bytes_sp] (Y03). *)
  Variable wb : qwrite -> bytes.
  Variable mr2 : mreader request byte.
  Abbreviation Step2 := (CompTrace.Step byte qwrite request wb qw_ok_ws_rt mr2).

  Definition cmn (S : hj) (f : H2Wire.frame) (res : H2State.conn_step_result) (c' : H2State.conn) : list nat :=
    committed_by early c' (h_en S ++ ended_by (h_c S) c' f) (hb_next (h_hb S) f res) (h_rs S ++ reset_by f res) (h_cm S) f.

  Definition write_all (s : st) (nw : list qwrite) : st :=
    St _ _ _ (s_fwd _ _ _ s ++ nw) (s_tail _ _ _ s) false (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s).

  Inductive HStep : hj -> hj -> Prop :=
  | HFrame S f res c' hst' I' nw :
      H2State.conn_recv p r limit (h_c S) f = res -> survives res c' ->
      in_frame hp (h_hp S) (h_in S) f (ok_of res) = Some (hst', I') ->
      Forall2 (fun s w => h2tr (I' s) s w) (cmn S f res c') nw -> s_fclosed _ _ _ (h_s2 S) = false ->
      HStep S (HJ c' (h_al S ++ opened_by (h_c S) c' f) (h_en S ++ ended_by (h_c S) c' f) (hb_next (h_hb S) f res)
                 (h_rs S ++ reset_by f res) (h_cm S ++ cmn S f res c') (h_ws S ++ nw) (write_all (h_s2 S) nw)
                 (h_fr S ++ [(f, ok_of res)]) hst' I' (h_log S ++ map (fun s => (s, I' s)) (cmn S f res c')))
  | HBack S e s2' : back_ev e -> Step2 (h_s2 S) e s2' ->
      HStep S (HJ (h_c S) (h_al S) (h_en S) (h_hb S) (h_rs S) (h_cm S) (h_ws S) s2' (h_fr S) (h_hp S) (h_in S) (h_log S)).

  Inductive HReach : hj -> Prop :=
  | HR0' : HReach hinit
  | HRS S S' : HReach S -> HStep S S' -> HReach S'.

  (** The front half, forgetting the inputs, is a [DownOrder.H2ReachF] run. *)
  Definition hfwd (_ : H2State.conn) (s : nat) (w : qwrite) : Prop := exists x, h2tr x s w.

  Lemma forall2_ex (I : nat -> sin) l nw :
    Forall2 (fun s w => h2tr (I s) s w) l nw -> Forall2 (fun s w => exists x, h2tr x s w) l nw.
  Proof. induction 1; constructor; [eexists; eassumption|assumption]. Qed.

  Theorem hreach_h2f S : HReach S ->
    H2ReachF p r limit early hfwd (h_c S) (h_al S) (h_en S) (h_hb S) (h_rs S) (h_cm S) (h_ws S) /\
    s_fwd _ _ _ (h_s2 S) = h_ws S /\ s_tail _ _ _ (h_s2 S) = [] /\ s_fclosed _ _ _ (h_s2 S) = false.
  Proof.
    induction 1 as [|S S' _ (Hf & Ef & Et & Ec) St].
    - split; [apply HF0|]. cbn. auto.
    - inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_c h_al h_en h_hb h_rs h_cm h_ws h_s2].
      + split; [|unfold write_all; cbn; rewrite Ef; auto].
        eapply HFStep; [exact Hf|reflexivity|exact Sv|]. exact (forall2_ex _ _ _ Fw).
      + split; [exact Hf|]. destruct (step_back_frame_P _ _ _ _ _ _ S2 Be) as (E1 & E2 & E3).
        rewrite E1, E2, E3. auto.
  Qed.

  (** Y01: the inputs are a function of the run's frames, and every
      commit is logged with its stream's input, as the frames read up to
      that commit give it. *)
  Theorem hreach_inputs S : HReach S ->
    in_run hp (in0 hp) (h_fr S) = Some (h_hp S, h_in S) /\
    map fst (h_log S) = h_cm S /\
    Forall2 (fun e w => h2tr (snd e) (fst e) w) (h_log S) (h_ws S) /\
    forall i s x, nth_error (h_log S) i = Some (s, x) ->
      exists k hst I, k <= length (h_fr S) /\ in_run hp (in0 hp) (firstn k (h_fr S)) = Some (hst, I) /\ x = I s.
  Proof.
    induction 1 as [|S S' H (Er & Em & Fl & Lg) St].
    - split; [reflexivity|]. split; [reflexivity|]. split; [constructor|]. intros i s x E. destruct i; discriminate E.
    - inversion St as [S0 f res c' hst' I' nw Ec Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_fr h_hp h_in h_log h_cm h_ws];
        [|split; [exact Er|]; split; [exact Em|]; split; [exact Fl|exact Lg]].
      split; [rewrite in_run_app, Er; exact Ei|].
      split; [rewrite map_app, map_map, Em; cbn; rewrite map_id; reflexivity|].
      split.
      + apply Forall2_app; [exact Fl|]. clear -Fw. induction Fw; constructor; [exact H|exact IHFw].
      + intros i s x E. destruct (Nat.lt_ge_cases i (length (h_log S))) as [Li|Li];
          [rewrite nth_error_app1 in E by exact Li|rewrite nth_error_app2 in E by exact Li].
        * destruct (Lg i s x E) as (k & hst & I & Lk & Ek & ->). exists k, hst, I.
          split; [rewrite length_app; lia|]. split; [|reflexivity].
          rewrite firstn_app, (proj2 (Nat.sub_0_le k (length (h_fr S))) Lk), firstn_O, app_nil_r. exact Ek.
        * apply nth_error_In in E. apply in_map_iff in E as (s0 & Eq & _). injection Eq as E1 E2. subst.
          exists (length (h_fr S ++ [(f, ok_of (H2State.conn_recv p r limit (h_c S) f))])), hst', I'. split; [lia|]. split; [|reflexivity].
          rewrite firstn_all, in_run_app, Er. exact Ei.
  Qed.

  Lemma forall2_ok (I : nat -> sin) l nw : Forall2 (fun s w => h2tr (I s) s w) l nw -> Forall qw_ok_ws nw.
  Proof. induction 1; constructor; [apply (h2tr_ws _ _ _ H)|exact IHForall2]. Qed.

  Lemma write_all_reach s nw : Reach _ _ _ wb qw_ok_ws_rt mr2 s -> s_fclosed _ _ _ s = false ->
    Forall qw_ok_ws_rt nw -> Reach _ _ _ wb qw_ok_ws_rt mr2 (write_all s nw).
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

  Theorem hreach_reach2 S : HReach S -> rt_ok (h_ws S) -> Reach _ _ _ wb qw_ok_ws_rt mr2 (h_s2 S).
  Proof.
    induction 1 as [|S S' H IH St]; intros Rt; [apply CompTrace.RInit|].
    inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_s2 h_ws] in *.
    - unfold rt_ok in Rt. apply Forall_app in Rt as [R1 R2].
      apply write_all_reach; [exact (IH R1)|exact Fc|exact (ok_rt_ok _ (forall2_ok _ _ _ Fw) R2)].
    - eapply CompTrace.RStep; [exact (IH Rt)|exact S2].
  Qed.

  Hypothesis Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Theorem h2_chain_safe S : HReach S -> rt_ok (h_ws S) ->
    Inv byte qwrite request request wb qw_full_ws req_sim qw_ok_ws_rt (h_s2 S) /\
    prefix_by req_sim (s_got _ _ _ (h_s2 S)) (map qw_full_ws (h_ws S)) /\
    length (h_ws S) = length (h_cm S).
  Proof.
    intros H Rt. pose proof (trace_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ (hreach_reach2 S H Rt)) as I.
    destruct (hreach_h2f S H) as (Hf & Ef & _).
    split; [exact I|]. split; [destruct I as (_ & P & _); rewrite <- Ef; exact P|].
    destruct (hreach_inputs S H) as (_ & Em & Fl & _).
    rewrite <- Em, length_map. symmetry. exact (Forall2_length Fl).
  Qed.

  (** Each back-end commit has exactly one front-end stream: the i-th
      stream nginx committed, opened on the connection, with the input
      the frames of this run gave it at that commit ([x]); nginx's write
      is the translation of that input; the back end's request is
      [R_h2]-related to the request read off it; distinct commits have
      distinct streams. *)
  Theorem h2_chain_corresp S : HReach S -> rt_ok (h_ws S) ->
    (forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
       exists s w x rin, nth_error (h_cm S) i = Some s /\ nth_error (h_ws S) i = Some w /\
         nth_error (h_log S) i = Some (s, x) /\ h2tr x s w /\
         In s (h_al S) /\ h2_req x = Some rin /\ R_h2 rin a) /\
    (forall i j, i < length (s_got _ _ _ (h_s2 S)) -> j < length (s_got _ _ _ (h_s2 S)) ->
       nth i (h_cm S) 0 = nth j (h_cm S) 0 -> i = j).
  Proof.
    intros H Rt. destruct (h2_chain_safe S H Rt) as (_ & P & L).
    destruct (hreach_h2f S H) as (Hf & _). destruct (hreach_inputs S H) as (_ & Em & Fl & _).
    destruct (h2_downgrade_id p r limit early 0 _ _ _ _ _ _ (h2f_h2 _ _ _ _ _ _ _ _ _ _ _ _ Hf)) as [Inj Dom].
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    split.
    - intros i a Ea. destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ P) i a Ea) as (v & Ev & Hs).
      apply nth_error_firstn_some in Ev. rewrite nth_error_map in Ev.
      destruct (nth_error (h_ws S) i) as [w|] eqn:Ew; [|discriminate Ev]. injection Ev as <-.
      destruct (forall2_nth_error _ _ _ _ _ Fl Ew) as ([s x] & El & Ht). cbn in Ht.
      assert (Es : nth_error (h_cm S) i = Some s) by (rewrite <- Em, nth_error_map, El; reflexivity).
      destruct (h2tr_policy x s w Ht) as (rin & Er & Pol).
      assert (Li : i < length (h_cm S)) by (apply nth_error_Some; congruence).
      exists s, w, x, rin. split; [exact Es|]. split; [first [exact Ew|reflexivity]|]. split; [exact El|].
      split; [exact Ht|].
      split; [pose proof (Dom i Li) as D; rewrite (nth_error_nth _ _ 0 Es) in D; exact D|]. split; [exact Er|].
      exists (qw_full w). split; [exact Pol|exact Hs].
    - intros i j Li Lj E. apply Inj; [lia|lia|exact E].
  Qed.

  (** Y01, the targets: the back end's i-th request is bound to this run.
      Its stream's input [x] is what the run's frames up to that commit
      give ([h2_commit_input_bound]); its method and target are the
      [:method] and [:path] of the header section decoded from the
      run's HEADERS/CONTINUATION fragments, and the request nginx read
      kept exactly the fields of that section that [NgxH2.ngx_h2_section]
      keeps ([h2_commit_fields_exact]); its content is the concatenation
      of the run's DATA payloads on that stream ([h2_commit_body_exact]). *)
  Theorem h2_commit_input_bound S : HReach S ->
    forall i s x, nth_error (h_log S) i = Some (s, x) ->
      nth_error (h_cm S) i = Some s /\
      exists k hst I, k <= length (h_fr S) /\ in_run hp (in0 hp) (firstn k (h_fr S)) = Some (hst, I) /\ x = I s.
  Proof.
    intros H i s x E. destruct (hreach_inputs S H) as (_ & Em & _ & Lg).
    split; [rewrite <- Em, nth_error_map, E; reflexivity|exact (Lg i s x E)].
  Qed.

  Theorem h2_commit_fields_exact S : HReach S -> rt_ok (h_ws S) ->
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s x hs ps kept, nth_error (h_log S) i = Some (s, x) /\ nth_error (h_cm S) i = Some s /\
        i_fs x = Some hs /\ NgxH2.ngx_h2_section hs = Some (ps, kept) /\
        H2Msg.ps_method ps = Some (req_method a) /\ H2Msg.ps_path ps = Some (req_target a) /\
        R_h2 (mkRequest (req_method a) (req_target a) (2, 0) kept (concat (i_data x)) []) a.
  Proof.
    intros H Rt i a Ea. destruct (h2_chain_corresp S H Rt) as [C _].
    destruct (C i a Ea) as (s & w & x & rin & Es & _ & El & _ & _ & Er & Hr).
    unfold h2_req in Er. destruct (i_fs x) as [hs|] eqn:Ef; [|discriminate].
    destruct (NgxH2.ngx_h2_section hs) as [[ps kept]|] eqn:Esec; [|discriminate].
    destruct (H2Msg.ps_method ps) as [m|] eqn:Em; [|discriminate]. destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|discriminate].
    injection Er as <-.
    destruct Hr as (rout & Pol & Sim). pose proof Pol as (Pm & Pt & _). pose proof Sim as (Sm & St & _).
    cbn [trim_req req_method req_target] in Sm, St. cbn in Pm, Pt.
    assert (Ema : req_method a = m) by congruence. assert (Eta : req_target a = t) by congruence.
    exists s, x, hs, ps, kept. rewrite Ema, Eta. split; [exact El|]. split; [exact Es|].
    split; [exact Ef|]. split; [exact Esec|]. split; [exact Em|]. split; [exact Et|].
    exists rout. split; [exact Pol|exact Sim].
  Qed.

  Theorem h2_commit_body_exact S : HReach S -> rt_ok (h_ws S) ->
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s x, nth_error (h_log S) i = Some (s, x) /\ nth_error (h_cm S) i = Some s /\
        req_body a = concat (i_data x).
  Proof.
    intros H Rt i a Ea. destruct (h2_chain_corresp S H Rt) as [C _].
    destruct (C i a Ea) as (s & w & x & rin & Es & _ & El & _ & _ & Er & (rout & Pol & Sim)).
    exists s, x. split; [exact El|]. split; [exact Es|].
    destruct Pol as (_ & _ & Pb & _). destruct Sim as (_ & _ & _ & _ & Sb & _). cbn [trim_req req_body] in Sb.
    rewrite Sb, Pb. unfold h2_req in Er. destruct (i_fs x) as [hs|]; [|discriminate].
    destruct (NgxH2.ngx_h2_section hs) as [[ps kept]|]; [|discriminate].
    destruct (H2Msg.ps_method ps); [|discriminate]. destruct (H2Msg.ps_path ps); [|discriminate].
    injection Er as <-. reflexivity.
  Qed.
End H2Chain.

(** Y03: with the bytes nginx sends ([qw_bytes_sp]) and an RFC back end
    of any profile, every hypothesis but the configuration's and
    [rt_ok] discharged. *)
Corollary h2_chain_corresp_sp p r limit early hostv buffering part hp ch q S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  HReach p r limit early hostv buffering part hp ch qw_bytes_sp (spec_full_mr q) S -> rt_ok (h_ws S) ->
  (forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
     exists s w x rin, nth_error (h_cm S) i = Some s /\ nth_error (h_ws S) i = Some w /\
       nth_error (h_log S) i = Some (s, x) /\ h2tr hostv buffering part ch x s w /\
       In s (h_al S) /\ h2_req x = Some rin /\ R_h2 hostv rin a) /\
  (forall i j, i < length (s_got _ _ _ (h_s2 S)) -> j < length (s_got _ _ _ (h_s2 S)) ->
     nth i (h_cm S) 0 = nth j (h_cm S) 0 -> i = j).
Proof.
  intros Hh Hp H Rt.
  exact (h2_chain_corresp p r limit early hostv buffering part hp ch Hh Hp qw_bytes_sp (spec_full_mr q)
           (spec_full_tr_ws_sp q) (spec_full_stable q) S H Rt).
Qed.
