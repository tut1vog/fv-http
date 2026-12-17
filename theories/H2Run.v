(** * X08: a non-vacuous HTTP/2 -> nginx -> HTTP/1.1 execution

    An executable step for [H2Chain.HStep] ([hstep_fn], sound:
    [hrun_sound]) and one concrete run ([chain_h2_witness]) through it,
    on the HTTP/2 connection state machine with the lenient profile:

    - stream 1 is opened (HEADERS, END_HEADERS) and left open;
    - stream 3 is opened and ended in one HEADERS frame, so nginx commits
      it first and writes its translation (GET /b, Host rewritten to b);
    - the back end reads it while stream 1 is still open;
    - stream 1 ends (DATA, END_STREAM); nginx commits it and writes its
      translation (POST /a with content "hi");
    - the back end reads it.

    Two concurrent streams, committed in the opposite order from the one
    they were opened in; the back end commits both, the first one
    before the second stream ended.  [chain_h2_witness_corresp] applies
    [H2Chain.h2_chain_corresp] to the final state: commit 0 is stream 3,
    commit 1 is stream 1.  A model run, evaluated by [vm_compute]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair RelayClose ChainTrace ChainRun H2Chain.
From FvHttp Require H2State H2Wire NgxH2 H1Ser Abnf.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Inductive hev := HEFrame (f : H2Wire.frame) | HEBack (e : ev qwrite).

Section Fn.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable msg : nat -> list field * list bytes.
  Variable ch : nat -> bool.
  Variable mr2 : mreader request byte.

  Definition w_of (s : nat) : option qwrite :=
    ngx_v2_fwd NgxH2.ngx_h2_section hostv buffering part (fst (msg s)) (ch s) (concat (snd (msg s))).

  Fixpoint ws_of (cs : list nat) : option (list qwrite) :=
    match cs with
    | [] => Some []
    | s :: cs' => match w_of s, ws_of cs' with Some w, Some nw => Some (w :: nw) | _, _ => None end
    end.

  Lemma ws_of_sound cs nw : ws_of cs = Some nw -> Forall2 (h2tr hostv buffering part msg ch) cs nw.
  Proof.
    revert nw. induction cs as [|s cs IH]; intros nw E; cbn in E.
    - injection E as <-. constructor.
    - destruct (w_of s) as [w|] eqn:Ew; [|discriminate]. destruct (ws_of cs) as [nw'|] eqn:En; [|discriminate].
      injection E as <-. constructor; [exact Ew|apply IH; reflexivity].
  Qed.

  Definition c_of (res : H2State.conn_step_result) : option H2State.conn :=
    match res with H2State.CStepOk c' | H2State.CStepStream _ _ c' => Some c' | H2State.CStepConn _ => None end.

  Lemma c_of_survives res c' : c_of res = Some c' -> survives res c'.
  Proof. destruct res; cbn; intros H; try discriminate; injection H as <-; reflexivity. Qed.

  Definition hstep_fn (S : hj) (e : hev) : option hj :=
    match e with
    | HEFrame f =>
        let res := H2State.conn_recv p r limit (h_c S) f in
        match c_of res with
        | None => None
        | Some c' =>
            match ws_of (cmn early S f res c') with
            | None => None
            | Some nw =>
                if s_fclosed _ _ _ (h_s2 S) then None else
                Some (HJ c' (h_al S ++ opened_by (h_c S) c' f) (h_en S ++ ended_by (h_c S) c' f) (hb_next (h_hb S) f res)
                         (h_rs S ++ reset_by f res) (h_cm S ++ cmn early S f res c') (h_ws S ++ nw) (write_all (h_s2 S) nw))
            end
        end
    | HEBack e =>
        match e with
        | EWrite _ _ | EAbort _ _ _ => None
        | _ => option_map (fun s2' => HJ (h_c S) (h_al S) (h_en S) (h_hb S) (h_rs S) (h_cm S) (h_ws S) s2')
                 (step_fn byte qwrite request qw_bytes mr2 (h_s2 S) e)
        end
    end.

  Fixpoint hrun (S : hj) (es : list hev) : option hj :=
    match es with
    | [] => Some S
    | e :: es => match hstep_fn S e with Some S' => hrun S' es | None => None end
    end.

  Abbreviation HR := (HReach p r limit early hostv buffering part msg ch mr2).

  Lemma hstep_fn_sound S e S' : hstep_fn S e = Some S' -> HStep p r limit early hostv buffering part msg ch mr2 S S'.
  Proof.
    intros H. destruct e as [f|e]; cbn [hstep_fn] in H.
    - destruct (c_of _) as [c'|] eqn:Ec; [|discriminate].
      destruct (ws_of _) as [nw|] eqn:Ew; [|discriminate].
      destruct (s_fclosed _ _ _ (h_s2 S)) eqn:Fc; [discriminate|]. injection H as <-.
      eapply HFrame; [reflexivity|apply c_of_survives, Ec|apply ws_of_sound, Ew|exact Fc].
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (step_fn _ _ _ _ _ _ _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
        (refine (HBack _ _ _ _ _ _ _ _ _ _ _ _ _ _ (step_fn_sound _ _ _ _ qw_ok_ws_rt _ _ _ _ _ E)); exact I).
  Qed.

  Theorem hrun_sound es : forall S S', HR S -> hrun S es = Some S' -> HR S'.
  Proof.
    induction es as [|e es IH]; intros S S' R H; cbn in H.
    - injection H as <-. exact R.
    - destruct (hstep_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' (HRS _ _ _ _ _ _ _ _ _ _ _ _ R (hstep_fn_sound S e S1 E)) H).
  Qed.
End Fn.

(** ** The run *)
Definition m1 : list field * list bytes :=
  ([(b2 ":method", b2 "POST"); (b2 ":scheme", b2 "https"); (b2 ":authority", b2 "a"); (b2 ":path", b2 "/a");
    (b2 "x-k", b2 "v")], [b2 "h"; b2 "i"]).
Definition m3 : list field * list bytes :=
  ([(b2 ":method", b2 "GET"); (b2 ":scheme", b2 "https"); (b2 ":authority", b2 "a"); (b2 ":path", b2 "/b")], []).

Definition msg_ex (s : nat) : list field * list bytes := if Nat.eqb s 1 then m1 else m3.
Definition ch_ex (_ : nat) : bool := false.
Definition hostv_h2 : bytes := b2 "b".
Definition part_h2 (d : bytes) : list bytes := [d].

Definition f_open1 := H2Wire.mkFrame H2Wire.FT_HEADERS H2Wire.FL_END_HEADERS 1 [].
Definition f_req3 := H2Wire.mkFrame H2Wire.FT_HEADERS (H2Wire.FL_END_HEADERS + H2Wire.FL_END_STREAM) 3 [].
Definition f_end1 := H2Wire.mkFrame H2Wire.FT_DATA H2Wire.FL_END_STREAM 1 [].

Definition wq (s : nat) : list byte :=
  match w_of hostv_h2 true part_h2 msg_ex ch_ex s with Some w => qw_bytes w | None => [] end.

Definition hev_ex : list hev :=
  [HEFrame f_open1; HEFrame f_req3;
   HEBack (EDeliver qwrite (length (wq 3))); HEBack (ERead qwrite);
   HEFrame f_end1;
   HEBack (EDeliver qwrite (length (wq 3 ++ wq 1))); HEBack (ERead qwrite)].

Abbreviation HRex := (HReach H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 msg_ex ch_ex (spec_full_mr strict)).

Definition hrun_ex : option hj :=
  hrun H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 msg_ex ch_ex (spec_full_mr strict) (hinit) hev_ex.

Lemma hrun_ex_some : exists S, hrun_ex = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Definition hobserve (S : hj) :=
  (h_al S, h_cm S, length (h_ws S), length (s_got _ _ _ (h_s2 S)),
   map (fun r => (req_method r, req_target r, field_values s_host (req_fields r), req_body r)) (s_got _ _ _ (h_s2 S))).

Theorem chain_h2_witness :
  exists S, HRex S /\
    hobserve S = ([1; 3], [3; 1], 2, 2,
                  [(b2 "GET", b2 "/b", [b2 "b"], []); (b2 "POST", b2 "/a", [b2 "b"], b2 "hi")]).
Proof.
  destruct hrun_ex_some as [S HS]. exists S. split.
  - exact (hrun_sound _ _ _ _ _ _ _ _ _ _ hev_ex hinit S (HR0' _ _ _ _ _ _ _ _ _ _) HS).
  - unfold hrun_ex in HS. vm_compute in HS. injection HS as <-. vm_compute. reflexivity.
Qed.

(** The hypotheses of [H2Chain] hold for this configuration and input. *)
Lemma hostv_h2_ok : H1Ser.field_ok (host_hdr hostv_h2) && Abnf.matchb host_value hostv_h2 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma rt_ex s w : h2tr hostv_h2 true part_h2 msg_ex ch_ex s w -> rt_target w = true.
Proof.
  unfold h2tr, msg_ex. destruct (Nat.eqb s 1); intros H; vm_compute in H; injection H as <-; vm_compute; reflexivity.
Qed.

Theorem chain_h2_witness_corresp :
  exists S, HRex S /\ h_cm S = [3; 1] /\ length (s_got _ _ _ (h_s2 S)) = 2 /\
    forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists rin, h2_req msg_ex (nth i [3; 1] 0) = Some rin /\ R_h2 hostv_h2 rin a.
Proof.
  destruct chain_h2_witness as (S & H & O).
  unfold hobserve in O. injection O as Eal Ecm Lw Lg _.
  exists S. split; [exact H|]. split; [exact Ecm|]. split; [exact Lg|].
  intros i a Ea.
  destruct (h2_chain_corresp H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 msg_ex ch_ex
              hostv_h2_ok (fun b => app_nil_r b) (spec_full_mr strict) rt_ex (spec_full_tr_ws strict) (spec_full_stable strict)
              S H) as [C _].
  destruct (C i a Ea) as (s & w & rin & Es & _ & _ & _ & Er & Hr).
  rewrite Ecm in Es. exists rin. rewrite (nth_error_nth _ _ 0 Es). split; [exact Er|exact Hr].
Qed.
