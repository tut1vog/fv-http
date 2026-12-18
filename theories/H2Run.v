(** * X08, Y01: a non-vacuous HTTP/2 -> nginx -> HTTP/1.1 execution

    An executable step for [H2Chain.HStep] ([hstep_fn], sound:
    [hrun_sound]) and one concrete run through it ([chain_h2_witness]),
    on the HTTP/2 connection state machine with the lenient profile and
    HPACK's [Hpack.p_std].  The frames carry the request: field blocks
    HPACK-encoded in the HEADERS payloads, the content in DATA payloads.

    - stream 1 opens with HEADERS (END_HEADERS): POST /a, its block
      inserts ":authority: a" into the connection's dynamic table;
    - stream 3 opens and ends in one HEADERS frame: GET /b, its block
      takes ":authority" from the dynamic table entry stream 1 made
      (index 62), so the decoding depends on the order of the run;
      nginx commits it first and writes its translation (Host rewritten
      to b); the back end reads it while stream 1 is still open;
    - stream 1 sends DATA "h", then DATA "i" with END_STREAM; nginx
      commits it and writes POST /a with content "hi"; the back end
      reads it.

    Two concurrent streams, committed in the opposite order from the one
    they were opened in.  [chain_h2_witness_corresp] applies
    [H2Chain.h2_chain_corresp] with every hypothesis discharged, and
    [chain_h2_witness_bound] the Y01 statements: the back end's second
    request has content "hi", the DATA payloads of this run on stream
    1, and method and target from the block decoded off this run's
    HEADERS frame.  A model run, evaluated by [vm_compute]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair RelayClose ChainTrace ChainRun H2Chain.
From FvHttp Require H2State H2Wire NgxH2 H1Ser Abnf Hpack.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Inductive hev := HEFrame (f : H2Wire.frame) | HEBack (e : ev qwrite).

Section Fn.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable hp : Hpack.hprofile.
  Variable ch : nat -> bool.
  Variable wb : qwrite -> bytes.
  Variable mr2 : mreader request byte.

  Definition w_of (x : sin) (s : nat) : option qwrite :=
    match i_fs x with
    | Some hs => ngx_v2_fwd NgxH2.ngx_h2_section hostv buffering part hs (ch s) (concat (i_data x))
    | None => None
    end.

  Fixpoint ws_of (I : nat -> sin) (cs : list nat) : option (list qwrite) :=
    match cs with
    | [] => Some []
    | s :: cs' => match w_of (I s) s, ws_of I cs' with Some w, Some nw => Some (w :: nw) | _, _ => None end
    end.

  Lemma ws_of_sound I cs nw : ws_of I cs = Some nw ->
    Forall2 (fun s w => h2tr hostv buffering part ch (I s) s w) cs nw.
  Proof.
    revert nw. induction cs as [|s cs IH]; intros nw E; cbn in E.
    - injection E as <-. constructor.
    - destruct (w_of (I s) s) as [w|] eqn:Ew; [|discriminate]. destruct (ws_of I cs) as [nw'|] eqn:En; [|discriminate].
      injection E as <-. constructor; [|apply IH; reflexivity].
      unfold w_of in Ew. unfold h2tr. destruct (i_fs (I s)); [exact Ew|discriminate].
  Qed.

  Definition c_of (res : H2State.conn_step_result) : option H2State.conn :=
    match res with H2State.CStepOk c' | H2State.CStepStream _ _ c' => Some c' | H2State.CStepConn _ => None end.

  Lemma c_of_survives res c' : c_of res = Some c' -> survives res c'.
  Proof. destruct res; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

  Definition hstep_fn (S : hj) (e : hev) : option hj :=
    match e with
    | HEFrame f =>
        let res := H2State.conn_recv p r limit (h_c S) f in
        match c_of res, in_frame hp (h_hp S) (h_in S) f (ok_of res) with
        | Some c', Some (hst', I') =>
            match ws_of I' (cmn early S f res c') with
            | None => None
            | Some nw =>
                if s_fclosed _ _ _ (h_s2 S) then None else
                Some (HJ c' (h_al S ++ opened_by (h_c S) c' f) (h_en S ++ ended_by (h_c S) c' f) (hb_next (h_hb S) f res)
                         (h_rs S ++ reset_by f res) (h_cm S ++ cmn early S f res c') (h_ws S ++ nw) (write_all (h_s2 S) nw)
                         (h_fr S ++ [(f, ok_of res)]) hst' I' (h_log S ++ map (fun s => (s, I' s)) (cmn early S f res c')))
            end
        | _, _ => None
        end
    | HEBack e =>
        match e with
        | EWrite _ _ | EAbort _ _ _ => None
        | _ => option_map (fun s2' => HJ (h_c S) (h_al S) (h_en S) (h_hb S) (h_rs S) (h_cm S) (h_ws S) s2'
                                         (h_fr S) (h_hp S) (h_in S) (h_log S))
                 (step_fn byte qwrite request wb mr2 (h_s2 S) e)
        end
    end.

  Fixpoint hrun (S : hj) (es : list hev) : option hj :=
    match es with
    | [] => Some S
    | e :: es => match hstep_fn S e with Some S' => hrun S' es | None => None end
    end.

  Abbreviation HR := (HReach p r limit early hostv buffering part hp ch wb mr2).

  Lemma hstep_fn_sound S e S' : hstep_fn S e = Some S' -> HStep p r limit early hostv buffering part hp ch wb mr2 S S'.
  Proof.
    intros H. destruct e as [f|e]; cbn [hstep_fn] in H.
    - destruct (c_of _) as [c'|] eqn:Ec; [|discriminate].
      destruct (in_frame hp (h_hp S) (h_in S) f _) as [[hst' I']|] eqn:Ei; [|discriminate].
      destruct (ws_of _ _) as [nw|] eqn:Ew; [|discriminate].
      destruct (s_fclosed _ _ _ (h_s2 S)) eqn:Fc; [discriminate|]. injection H as <-.
      eapply HFrame; [reflexivity|apply c_of_survives, Ec|exact Ei|apply ws_of_sound, Ew|exact Fc].
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (step_fn _ _ _ _ _ _ _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
        (refine (HBack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (step_fn_sound _ _ _ _ qw_ok_ws_rt _ _ _ _ _ E)); exact I).
  Qed.

  Theorem hrun_sound es : forall S S', HR S -> hrun S es = Some S' -> HR S'.
  Proof.
    induction es as [|e es IH]; intros S S' R H; cbn in H.
    - injection H as <-. exact R.
    - destruct (hstep_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' (HRS _ _ _ _ _ _ _ _ _ _ _ _ _ R (hstep_fn_sound S e S1 E)) H).
  Qed.
End Fn.

(** ** The run *)

(** HPACK literals (RFC 7541 §6.2): without indexing ([lit]) or with
    incremental indexing ([lit_ix]), new name, no Huffman coding; short
    strings only. *)
Definition hstr (x : bytes) : bytes := match Byte.of_nat (length x) with Some b => b :: x | None => x end.
Definition lit (n v : String.string) : bytes := Byte.x00 :: hstr (b2 n) ++ hstr (b2 v).
Definition lit_ix (n v : String.string) : bytes := Byte.x40 :: hstr (b2 n) ++ hstr (b2 v).
Definition opt_of {A} (o : option A) (d : A) : A := match o with Some a => a | None => d end.

(** Stream 1: POST /a, ":authority: a" inserted into the dynamic table. *)
Definition blk1 : bytes :=
  lit ":method" "POST" ++ lit ":scheme" "https" ++ lit_ix ":authority" "a" ++ lit ":path" "/a" ++ lit "x-k" "v".
(** Stream 3: GET /b, ":authority" from the dynamic table (index 62). *)
Definition blk3 : bytes :=
  lit ":method" "GET" ++ lit ":scheme" "https" ++ [Byte.xbe] ++ lit ":path" "/b".

Definition f_open1 := H2Wire.mkFrame H2Wire.FT_HEADERS H2Wire.FL_END_HEADERS 1 blk1.
Definition f_req3 := H2Wire.mkFrame H2Wire.FT_HEADERS (H2Wire.FL_END_HEADERS + H2Wire.FL_END_STREAM) 3 blk3.
Definition f_d1 := H2Wire.mkFrame H2Wire.FT_DATA 0 1 (b2 "h").
Definition f_end1 := H2Wire.mkFrame H2Wire.FT_DATA H2Wire.FL_END_STREAM 1 (b2 "i").

Definition ch_ex (_ : nat) : bool := false.
Definition hostv_h2 : bytes := b2 "b".
Definition part_h2 (d : bytes) : list bytes := [d].

Abbreviation hrun_h2 := (hrun H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).

(** Deliver everything written so far, then read. *)
Definition ev_read (S : hj) : list hev :=
  [HEBack (EDeliver qwrite (length (concat (map ReqFwdSp.qw_bytes_sp (h_ws S))))); HEBack (ERead qwrite)].

Definition run_a : option hj := hrun_h2 (hinit Hpack.p_std) [HEFrame f_open1; HEFrame f_req3].
Definition run_b : option hj := match run_a with Some X => hrun_h2 X (ev_read X) | None => None end.
Definition run_c : option hj := match run_b with Some X => hrun_h2 X [HEFrame f_d1; HEFrame f_end1] | None => None end.
Definition run_d : option hj := match run_c with Some X => hrun_h2 X (ev_read X) | None => None end.

Lemma run_d_some : exists S, run_d = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Abbreviation HRex := (HReach H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).

Lemma run_d_reach S : run_d = Some S -> HRex S.
Proof.
  unfold run_d, run_c, run_b. destruct run_a as [Sa|] eqn:Ea; [|discriminate].
  destruct (hrun_h2 Sa (ev_read Sa)) as [Sb|] eqn:Eb; [|discriminate].
  destruct (hrun_h2 Sb _) as [Sc|] eqn:Ec; [|discriminate]. intros Ed.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HR0' _ _ _ _ _ _ _ _ _ _ _) Ea) as Ra.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra Eb) as Rb.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb Ec) as Rc.
  exact (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rc Ed).
Qed.

Definition hobserve (S : hj) :=
  (h_al S, h_cm S, length (h_ws S), length (s_got _ _ _ (h_s2 S)),
   map (fun r => (req_method r, req_target r, field_values s_host (req_fields r), req_body r)) (s_got _ _ _ (h_s2 S)),
   map (fun e => (fst e, i_data (snd e))) (h_log S)).

Theorem chain_h2_witness :
  exists S, HRex S /\
    hobserve S = ([1; 3], [3; 1], 2, 2,
                  [(b2 "GET", b2 "/b", [b2 "b"], []); (b2 "POST", b2 "/a", [b2 "b"], b2 "hi")],
                  [(3, []); (1, [b2 "h"; b2 "i"])]) /\
    h_fr S = [(f_open1, true); (f_req3, true); (f_d1, true); (f_end1, true)] /\ rt_ok (h_ws S).
Proof.
  destruct run_d_some as [S HS]. exists S. split; [exact (run_d_reach S HS)|].
  vm_compute in HS. injection HS as <-. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  repeat constructor.
Qed.

Lemma hostv_h2_ok : H1Ser.field_ok (host_hdr hostv_h2) && Abnf.matchb host_value hostv_h2 = true.
Proof. vm_compute. reflexivity. Qed.

(** [h2_chain_corresp] with every hypothesis discharged. *)
Theorem chain_h2_witness_corresp :
  exists S, HRex S /\ h_cm S = [3; 1] /\ length (s_got _ _ _ (h_s2 S)) = 2 /\
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists x rin, nth_error (h_log S) i = Some (nth i [3; 1] 0, x) /\ h2_req x = Some rin /\ R_h2 hostv_h2 rin a.
Proof.
  destruct chain_h2_witness as (S & H & O & _ & Rt).
  unfold hobserve in O. injection O as _ Ecm _ Lg _ _.
  exists S. split; [exact H|]. split; [exact Ecm|]. split; [exact Lg|].
  intros i a Ea.
  destruct (h2_chain_corresp_sp _ _ _ _ _ _ part_h2 _ _ strict S hostv_h2_ok (fun b => app_nil_r b) H Rt) as [C _].
  destruct (C i a Ea) as (s & w & x & rin & Es & _ & El & _ & _ & Er & Hr).
  rewrite Ecm in Es. exists x, rin. rewrite (nth_error_nth _ _ 0 Es). auto.
Qed.

(** Y01 on the run: the back end's second request is stream 1's; its
    content is the DATA payloads of this run on stream 1 and its method
    and target come from the block decoded off this run's HEADERS frame,
    with the HPACK state the frames before it left. *)
Theorem chain_h2_witness_bound :
  exists S a, HRex S /\ nth_error (s_got _ _ _ (h_s2 S)) 1 = Some a /\
    req_body a = b2 "hi" /\ req_method a = b2 "POST" /\ req_target a = b2 "/a" /\
    exists x, nth_error (h_log S) 1 = Some (1, x) /\ i_data x = [b2 "h"; b2 "i"] /\
      exists k hst I, k <= 4 /\ in_run Hpack.p_std (in0 Hpack.p_std) (firstn k [(f_open1, true); (f_req3, true); (f_d1, true); (f_end1, true)]) = Some (hst, I) /\ x = I 1.
Proof.
  destruct chain_h2_witness as (S & H & O & Ef & Rt).
  destruct (nth_error (s_got _ _ _ (h_s2 S)) 1) as [a|] eqn:Ea;
    [|unfold hobserve in O; injection O as _ _ _ Lg _ _; apply nth_error_None in Ea; lia].
  destruct (h2_commit_body_exact _ _ _ _ _ _ part_h2 _ _ hostv_h2_ok (fun b => app_nil_r b) ReqFwdSp.qw_bytes_sp (spec_full_mr strict)
              (spec_full_tr_ws_sp strict) (spec_full_stable strict) S H Rt 1 a Ea) as (s & x & El & Es & Eb).
  destruct (h2_commit_fields_exact _ _ _ _ _ _ part_h2 _ _ hostv_h2_ok (fun b => app_nil_r b) ReqFwdSp.qw_bytes_sp (spec_full_mr strict)
              (spec_full_tr_ws_sp strict) (spec_full_stable strict) S H Rt 1 a Ea)
    as (s' & x' & hs & ps & kept & El' & _ & Efs & Esec & Em & Et & _).
  rewrite El in El'. injection El' as <- <-.
  destruct (h2_commit_input_bound _ _ _ _ _ _ _ _ _ _ _ S H 1 s x El) as (_ & k & hst & I & Lk & Ek & Ex).
  unfold hobserve in O. injection O as _ Ecm _ _ Eg Elg.
  rewrite Ecm in Es. injection Es as <-.
  assert (Ed : i_data x = [b2 "h"; b2 "i"]).
  { assert (E1 : nth_error (map (fun e => (fst e, i_data (snd e))) (h_log S)) 1 = Some (1, i_data x))
      by (rewrite nth_error_map, El; reflexivity).
    rewrite Elg in E1. injection E1 as <-. reflexivity. }
  exists S, a. split; [exact H|]. split; [exact Ea|].
  split; [rewrite Eb, Ed; reflexivity|].
  assert (Er : nth_error (map (fun r => (req_method r, req_target r, field_values s_host (req_fields r), req_body r))
                            (s_got _ _ _ (h_s2 S))) 1 = Some (req_method a, req_target a, field_values s_host (req_fields a), req_body a))
    by (rewrite nth_error_map, Ea; reflexivity).
  rewrite Eg in Er. injection Er as Em' Et' _ _.
  split; [symmetry; exact Em'|]. split; [symmetry; exact Et'|].
  exists x. split; [exact El|]. split; [exact Ed|].
  exists k, hst, I. rewrite Ef in Lk, Ek. split; [exact Lk|]. split; [exact Ek|exact Ex].
Qed.
