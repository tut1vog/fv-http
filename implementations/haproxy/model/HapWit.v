(** * IV98: the runs of [HapState] are inhabited

    A small header stage and trailer stage, written for this file only,
    that satisfy [StagesOk], and finished runs on them: a chunked request
    that arrives in three pieces ([wit_chunk]), one read whole
    ([wit_chunk1]), a counted body in two pieces ([wit_count]), a run that
    ends in an error after the stream has started ([wit_err]).  So the
    premises of [HapObs] hold together, without any candidate.  Runs on
    HAProxy's header grammar, as the reference side models it, are in
    [bridge/IVHapCand.v]. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs.
Import ListNotations.

(** The header section: ['C'] LF is a chunked body, ['L'] and an octet a
    counted one of as many octets, anything else an error at 0. *)
Definition toy_head (x : octs) (r : headret) : Prop :=
  r = match x with
      | [] => HrWait 0 0
      | a :: x' =>
          if oct_eqb a x43 then match x' with
            | [] => HrWait 1 1
            | b :: _ => HrDone 2 MSize F_CHNK 0 (HLine [a] [b] []) []
            end
          else if oct_eqb a x4c then match x' with
            | [] => HrWait 1 1
            | b :: _ => HrDone 2 MData F_CLEN (N.of_nat (oct_nat b)) (HLine [a] [b] []) []
            end
          else HrErr 0 0
      end.

(** The trailer section: CRLF. *)
Definition toy_tlr (x : octs) (r : tlrret) : Prop :=
  r = match crlf_scan x with CrOk _ => TrDone 2 [] | CrWait => TrWait | CrBad => TrErr 0 end.

Definition toy_stages : hstages := HStages toy_head toy_tlr.

Ltac toy_cases H :=
  repeat match type of H with
  | context [match ?x with [] => _ | _ :: _ => _ end] => destruct x
  | context [if ?b then _ else _] => destruct b
  end; try discriminate H.

Theorem toy_ok : StagesOk toy_stages.
Proof.
  constructor; cbn [st_head st_tlr toy_stages]; unfold toy_head, toy_tlr, crlf_scan.
  - intros x n st fl len l hs H. toy_cases H; injection H as -> _ _ _ _ _; cbn; lia.
  - intros x n st fl len l hs H. toy_cases H; injection H as _ -> -> -> _ _; cbn; auto.
  - intros c x y st fl len l hs r H ->. destruct c as [|a [|b c]]; cbn [app length] in H |- *.
    + toy_cases H.
    + toy_cases H.
    + toy_cases H; symmetry; exact H.
  - intros x n ts H. toy_cases H; injection H as -> _; cbn; lia.
  - intros c x y ts r H ->. destruct c as [|a [|b c]]; cbn [app length] in H |- *; toy_cases H; symmetry; exact H.
Qed.

(** They also answer on every buffer, once. *)
Theorem toy_total : StageTotal toy_stages.
Proof. split; intros x; eexists; reflexivity. Qed.
Theorem toy_fun : StageFun toy_stages.
Proof. split; intros x r r' -> ->; reflexivity. Qed.
Theorem toy_live : StageLive toy_stages.
Proof. split; [exists [x43; x0a]|exists [oCR; oLF]]; repeat eexists; reflexivity. Qed.

(** Stages that never answer meet [StagesOk] and nothing else: no run on
    them gets past the header section, so [StagesOk] alone says nothing
    about a request being read. *)
Definition mute_stages : hstages := HStages (fun _ _ => False) (fun _ _ => False).
Theorem mute_ok : StagesOk mute_stages.
Proof. constructor; cbn; intros; contradiction. Qed.
Theorem mute_empty : ~ StageLive mute_stages /\ ~ StageTotal mute_stages.
Proof. split; [intros [(x & n & st & fl & len & l & hs & H) _]; exact H|intros [H _]; destruct (H []) as [r K]; exact K]. Qed.
Theorem mute_runs b h q : HapRun mute_stages (hapreq0 b) h q -> q_state q = MHdr 0 /\ Forall (fun e => hev_call e = false) h.
Proof.
  intros H. remember (hapreq0 b) as q0 eqn:E. induction H as [|q h q1 e q2 H IH St]; [subst; split; [reflexivity|constructor]|].
  destruct (IH E) as (Hs & Hf). destruct St; try congruence; try contradiction.
  split; [exact Hs|]. apply Forall_app. split; [exact Hf|repeat constructor].
Qed.

(** ** Runs *)

(** Chunked: [abc], in one chunk. *)
Definition w_c1 : octs := [x43; x0a; x33].                              (* C LF 3 *)
Definition w_c2 : octs := [x0d; x0a; x61; x62].                         (* CRLF ab *)
Definition w_c3 : octs := [x63; x0d; x0a; x30; x0d; x0a; x0d; x0a; x21]. (* c CRLF 0 CRLF CRLF ! *)

(** A comparison of two numbers that are written out. *)
Ltac le_c := first [lia | vm_compute; first [discriminate | repeat constructor]].

(** One step at the front of a run. *)
Lemma hrun_step C q e q1 h q2 : HStage C q e q1 -> HapRun C q1 h q2 -> HapRun C q (e :: h) q2.
Proof. intros H1 H2. exact (hrun_app C _ _ _ _ _ (HRunS C _ [] _ _ _ (HRun0 C q) H1) H2). Qed.

Theorem wit_chunk : exists h q, HapRun toy_stages (hapreq0 w_c1) h q /\ q_state q = MDone /\ h_recvd h = w_c2 ++ w_c3 /\
  q_data q = [x61; x62; x63] /\ q_buf q = [x21] /\ In (EvWait MSize) h.
Proof.
  eexists _, _. split.
  - eapply hrun_step; [apply SHead with (k := 0) (n := 2); reflexivity|]. cbn [hapreq0 q_buf skipn w_c1 firstn].
    eapply hrun_step; [apply SSizeWait with (r := 0%Z) (n := 0%N); reflexivity|].
    eapply hrun_step; [apply SRecv with (d := w_c2); reflexivity|]. cbn [q_buf app w_c2 q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs].
    eapply hrun_step; [apply SSize with (r := 3%Z) (n := 3%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
    eapply hrun_step; [apply SData with (k := 2); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
    eapply hrun_step; [apply SDataWait; cbn; [reflexivity|reflexivity|discriminate|reflexivity]|].
    eapply hrun_step; [apply SRecv with (d := w_c3); reflexivity|]. cbn.
    eapply hrun_step; [apply SData with (k := 1); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
    eapply hrun_step; [apply SCrlf with (r := 2%Z); [reflexivity|reflexivity|reflexivity|reflexivity]|]. cbn.
    eapply hrun_step; [apply SSize with (r := 3%Z) (n := 0%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
    eapply hrun_step; [apply STlr with (n := 2) (ts := []); reflexivity|]. cbn.
    apply HRun0.
  - cbn; repeat split; auto 8.
Qed.

Theorem wit_chunk1 : exists h q, HapRun toy_stages (hapreq0 (w_c1 ++ w_c2 ++ w_c3)) h q /\ q_state q = MDone /\ h_recvd h = [].
Proof.
  eexists _, _. split.
  - eapply hrun_step; [apply SHead with (k := 0) (n := 2); reflexivity|]. cbn.
    eapply hrun_step; [apply SSize with (r := 3%Z) (n := 3%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
    eapply hrun_step; [apply SData with (k := 3); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
    eapply hrun_step; [apply SCrlf with (r := 2%Z); [reflexivity|reflexivity|reflexivity|reflexivity]|]. cbn.
    eapply hrun_step; [apply SSize with (r := 3%Z) (n := 0%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
    eapply hrun_step; [apply STlr with (n := 2) (ts := []); reflexivity|]. cbn.
    apply HRun0.
  - cbn; repeat split; auto 8.
Qed.

(** So [hrun_result] applies to both, and says they gave the same. *)
Corollary wit_same : exists h1 q1 h2 q2, HapRun toy_stages (hapreq0 w_c1) h1 q1 /\ HapRun toy_stages (hapreq0 (w_c1 ++ w_c2 ++ w_c3)) h2 q2 /\
  h1 <> h2 /\ h_used h1 = h_used h2 /\ q_data q1 = q_data q2.
Proof.
  destruct wit_chunk as (h1 & q1 & R1 & D1 & E1 & _). destruct wit_chunk1 as (h2 & q2 & R2 & D2 & E2).
  exists h1, q1, h2, q2. split; [exact R1|]. split; [exact R2|]. split; [intros ->; rewrite E1 in E2; discriminate|].
  destruct (hrun_result toy_stages toy_ok _ _ _ _ _ _ [] [] R1 D1 R2 D2) as (U & _ & _ & _ & K & _).
  - rewrite E1, E2, !app_nil_r. reflexivity.
  - split; assumption.
Qed.

Theorem wit_count : exists h q, HapRun toy_stages (hapreq0 [x4c; x03; x61]) h q /\ q_state q = MDone /\
  q_data q = [x61; x62; x63] /\ q_buf q = [x21].
Proof.
  eexists _, _. split.
  - eapply hrun_step; [apply SHead with (k := 0) (n := 2); reflexivity|]. cbn.
    eapply hrun_step; [apply SData with (k := 1); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
    eapply hrun_step; [apply SRecv with (d := [x62; x63; x21]); reflexivity|]. cbn.
    eapply hrun_step; [apply SData with (k := 2); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
    apply HRun0.
  - cbn; repeat split; auto 8.
Qed.

(** An error in the body, after the stream got the header section and
    payload: both stay given. *)
Theorem wit_err : exists h q l, HapRun toy_stages (hapreq0 (w_c1 ++ w_c2 ++ [x63; x21])) h q /\ q_err q <> None /\
  q_line q = Some l /\ q_data q = [x61; x62; x63].
Proof.
  eexists _, _, _. split.
  - eapply hrun_step; [apply SHead with (k := 0) (n := 2); reflexivity|]. cbn.
    eapply hrun_step; [apply SSize with (r := 3%Z) (n := 3%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|]. cbn.
    eapply hrun_step; [apply SData with (k := 3); [reflexivity|reflexivity|le_c|le_c|le_c]|]. cbn.
    eapply hrun_step; [apply SCrlfErr with (r := (-1)%Z); reflexivity|]. cbn.
    apply HRun0.
  - cbn; repeat split; try reflexivity; discriminate.
Qed.
