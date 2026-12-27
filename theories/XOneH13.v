(** * SD-II-T-II: HCC-X1 on HTTP/1.1 and HTTP/3 executions of HF (T25, T27, T39)

    HTTP/1.1 ([HFMultiEx.two_done]): both sides from HF, independently.
    The client's records are its own: the requests it sent ([c_sent]), the
    responses it read, in the order it read them, each with the request it
    took it for ([c_got]: delivery evidence is the position [j] of the
    response on the connection, attribution is [c_owner]).  The server's
    records are its own: the requests it read ([s_log], delivery evidence
    the position on the connection), the responses it wrote for each
    request ([s_said]), numbered by their position in its output.  That
    the client's reads are the server's writes delivered as written is
    computed, not assumed ([h1_delivered]).

    HTTP/3 ([XH3J]): the header sections and the streams they arrived on
    come from the two receiving endpoints' QPACK journals; the content
    and the written sides come from the transaction rows, an external
    input (T27, HF's audit has no sender's log).  A read record is made
    only for a stream whose section the receiver's journal delivered. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri XOne XOneDec XOneView.
From FvHttp Require HFDuplexEx HFSeq HFClientConn HFServerConn HFMulti HFMultiEx SNTarget XH1 XH3 XH3J HFH3Audit HFQpackSection XOneH2.
Import ListNotations.

(** ** HTTP/1.1 *)
Definition cx1 := SNTarget.cxh.

Definition h1_cw (k : HFClientConn.cconn) : list (nat * nat * view1) :=
  map (fun iq => (fst iq, fst iq, h1req cx1 (snd iq))) (XOneH2.indexed (HFClientConn.c_sent k)).
Definition h1_sr (s : HFServerConn.sconn) : list (nat * option nat * view1) :=
  flat_map (fun ia => match snd ia with HFSeq.Took q => [(fst ia, Some (fst ia), h1req cx1 q)] | _ => [] end) (XOneH2.indexed (HFServerConn.s_log s)).
Definition said (s : HFServerConn.sconn) : list (nat * response) :=
  flat_map (fun iws => map (fun r => (fst iws, r)) (snd iws)) (XOneH2.indexed (HFServerConn.s_said s)).
Definition h1_sw (s : HFServerConn.sconn) : list (nat * nat * view1) :=
  map (fun mr => (fst mr, fst (snd mr), h1rsp (snd (snd mr)))) (XOneH2.indexed (said s)).
Definition h1_cr (k : HFClientConn.cconn) : list (nat * option nat * view1) :=
  map (fun jr => (fst (snd jr), Some (fst jr), h1rsp (snd (snd jr)))) (XOneH2.indexed (HFClientConn.c_got k)).

Definition has_final (l : list response) : bool := existsb (fun r => 200 <=? rsp_status r) l.

Definition h1_cq (k : HFClientConn.cconn) : list (nat * st) := map (fun i => (i, Ended)) (seq 0 (length (HFClientConn.c_sent k))).
Definition h1_crs (k : HFClientConn.cconn) : list (nat * st) :=
  map (fun i => (i, if has_final (HFMulti.got_of i (HFClientConn.c_got k)) then Ended else Going)) (seq 0 (length (HFClientConn.c_sent k))).
Definition h1_sq (s : HFServerConn.sconn) : list (nat * st) := map (fun x => (fst (fst x), Ended)) (h1_sr s).
Definition h1_srs (s : HFServerConn.sconn) : list (nat * st) :=
  map (fun x => (fst (fst x), if has_final (nth (fst (fst x)) (HFServerConn.s_said s) []) then Ended else Going)) (h1_sr s).

Definition h1obs (k : HFClientConn.cconn) (s : HFServerConn.sconn) : @obs view1 :=
  Obs (Dir (h1_cw k) (h1_sr s)) (Dir (h1_sw s) (h1_cr k)) (h1_cq k) (h1_crs k) (h1_sq s) (h1_srs s) FromHF FromHF.

Theorem h1_delivered : r (rqs (h1obs HFMultiEx.two_k HFMultiEx.two_s)) = delivered (w (rqs (h1obs HFMultiEx.two_k HFMultiEx.two_s))) /\
  r (rsp (h1obs HFMultiEx.two_k HFMultiEx.two_s)) = delivered (w (rsp (h1obs HFMultiEx.two_k HFMultiEx.two_s))).
Proof. split; vm_compute; reflexivity. Qed.

Theorem h1_pipeline : HFMulti.Steady HFMultiEx.cl2 HFMultiEx.origin2 (HFMultiEx.two_k, HFMultiEx.two_s) /\
  Safe vok1 vfull1 final1 (h1obs HFMultiEx.two_k HFMultiEx.two_s).
Proof.
  split; [exact (proj1 HFMultiEx.two_done)|].
  apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); [vm_compute; reflexivity|vm_compute; reflexivity|exact (proj1 h1_delivered)|exact (proj2 h1_delivered)| |];
    intros k L; [change (h1_sq HFMultiEx.two_s) with (h1_cq HFMultiEx.two_k) in L|change (h1_crs HFMultiEx.two_k) with (h1_srs HFMultiEx.two_s) in L]; exact L.
Qed.

(** ** HTTP/3 *)
Definition jstreams (j : HFH3Audit.log) : list nat :=
  flat_map (fun x => match snd x with HFQpackDecode.Deliver s _ _ => [HFQpackSection.stream s] | _ => [] end) j.

Definition in_j (j : HFH3Audit.log) (s : nat) : bool := existsb (Nat.eqb s) (jstreams j).

Definition h3_cw (rows : list HFH3Audit.transaction) : list (nat * nat * view1) :=
  flat_map (fun x => match h3req (HFH3Audit.request_events x) with Some v => [(16 * HFH3Audit.request_id x, HFH3Audit.request_id x, v)] | None => [] end) rows.
Definition h3_sr (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : list (nat * option nat * view1) :=
  flat_map (fun x => if in_j j (HFH3Audit.request_id x) then
    match h3req (HFH3Audit.request_events x) with Some v => [(HFH3Audit.request_id x, Some (16 * HFH3Audit.request_id x), v)] | None => [] end else []) rows.
Definition h3_sw (rows : list HFH3Audit.transaction) : list (nat * nat * view1) :=
  flat_map (fun x => map (fun nv => (16 * HFH3Audit.response_id x + 1 + fst nv, HFH3Audit.response_id x, snd nv))
    (XOneH2.indexed (h3rsp (HFH3Audit.response_events x)))) rows.
Definition h3_cr (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : list (nat * option nat * view1) :=
  flat_map (fun x => if in_j j (HFH3Audit.response_id x) then
    map (fun nv => (HFH3Audit.response_id x, Some (16 * HFH3Audit.response_id x + 1 + fst nv), snd nv)) (XOneH2.indexed (h3rsp (HFH3Audit.response_events x))) else []) rows.
Definition jst (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : list (nat * st) :=
  map (fun x => (HFH3Audit.request_id x, if in_j j (HFH3Audit.request_id x) then Ended else Going)) rows.
Definition rst (rows : list HFH3Audit.transaction) : list (nat * st) := map (fun x => (HFH3Audit.request_id x, Ended)) rows.

Definition h3obs (sj cj : HFH3Audit.log) (rows : list HFH3Audit.transaction) : @obs view1 :=
  Obs (Dir (h3_cw rows) (h3_sr sj rows)) (Dir (h3_sw rows) (h3_cr cj rows)) (rst rows) (jst cj rows) (jst sj rows) (rst rows) External External.

(** The header sections the journals decoded are the rows' header
    sections, stream by stream. *)
Theorem h3_journal_headers :
  map (fun x => snd (fst x)) (HFH3Audit.deliveries 0 XH3J.sjournal) = [HFH3Examples.query] /\
  map (fun x => snd (fst x)) (HFH3Audit.deliveries 4 XH3J.sjournal) = [HFH3Examples.query] /\
  map (fun x => snd (fst x)) (HFH3Audit.deliveries 0 XH3J.cjournal) = [HFH3Examples.answer] /\
  map (fun x => snd (fst x)) (HFH3Audit.deliveries 4 XH3J.cjournal) = [HFH3Examples.answer] /\
  jstreams XH3J.cjournal = [4; 0].
Proof. repeat split; reflexivity. Qed.

Theorem h3_joint : HFH3Audit.completed_set XH3J.server XH3J.client HFH3Fields.unextended HFH3Examples.no_hop HFH3Examples.no_extra XH3J.nocheck XH3J.rows /\
  Safe vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal XH3J.rows).
Proof.
  split; [exact XH3J.two_rows|].
  apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity| |];
    intros k L; [change (jst XH3J.sjournal XH3J.rows) with (rst XH3J.rows) in L|change (jst XH3J.cjournal XH3J.rows) with (rst XH3J.rows) in L]; exact L.
Qed.

(** Without the client's journal entry for stream 0 (its response
    section not delivered), the observation is not complete: a gap. *)
Definition cj_only4 : HFH3Audit.log := firstn 2 XH3J.cjournal.

Theorem h3_missing : Gap vok1 vfull1 final1 (h3obs XH3J.sjournal cj_only4 XH3J.rows).
Proof.
  pose proof (proj2 h3_joint) as (_ & C & _).
  split; [apply (wfb_ok final1); vm_compute; reflexivity|split].
  - intros [X|[X|[X|X]]].
    + apply C. left. exact X.
    + apply (noconf_dir vok1 vok1_refl _ (nodupb_ok (map wid (w (rsp (h3obs XH3J.sjournal cj_only4 XH3J.rows)))) ltac:(vm_compute; reflexivity))); [|exact X].
      intros k s v I. assert (Inc : incl (h3_cr cj_only4 XH3J.rows) (delivered (h3_sw XH3J.rows))).
      { intros y Y. vm_compute in Y. vm_compute. tauto. }
      exact (delivered_ok _ _ _ _ (Inc _ I)).
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. vm_compute in W. destruct W as [W|[W|[]]]; inversion W; subst; exact (N eq_refl).
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. vm_compute in W. destruct W as [W|[W|[]]]; inversion W; subst; exact (N eq_refl).
  - intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (_ & F & _). destruct (F 0 ltac:(vm_compute; auto)) as (s & L & X). vm_compute in L. injection L as <-. discriminate X.
Qed.

(** ** Violations on HTTP/1.1 and HTTP/3 (T39) *)

(** The client records the first response read as the answer to the
    second request and the second as the first's: both responses are
    [ok3_r], so only the instance shows it. *)
Definition swapped_k : HFClientConn.cconn :=
  HFClientConn.mkCconn (HFClientConn.c_all HFMultiEx.two_k) [] (HFClientConn.c_end HFMultiEx.two_k) (HFClientConn.c_sent HFMultiEx.two_k) []
    [(1, HFDuplexEx.ok3_r); (0, HFDuplexEx.ok3_r)] (HFClientConn.c_out HFMultiEx.two_k) [] (HFClientConn.c_mode HFMultiEx.two_k).

Theorem h1_swapped : Viol vok1 final1 (h1obs swapped_k HFMultiEx.two_s).
Proof.
  apply misattr_viol; [apply (wfb_ok final1); vm_compute; reflexivity|].
  exists 1, 0, (h1rsp HFDuplexEx.ok3_r), 0, 0, (h1rsp HFDuplexEx.ok3_r).
  split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|discriminate]]].
Qed.

(** The client gives stream 4's response instance to stream 0. *)
Definition h3_cr_swap (j : HFH3Audit.log) rows := map (fun x => (if Nat.eqb (rkey x) 4 then 0 else if Nat.eqb (rkey x) 0 then 4 else rkey x, snd (fst x), snd x)) (h3_cr j rows).

Definition h3obs_swap := let o := h3obs XH3J.sjournal XH3J.cjournal XH3J.rows in
  Obs (rqs o) (Dir (w (rsp o)) (h3_cr_swap XH3J.cjournal XH3J.rows)) (cq o) (cr o) (sq o) (sr o) (pc o) (ps o).

Theorem h3_swapped : Viol vok1 final1 h3obs_swap.
Proof.
  set (x := nth 1 (h3_sw XH3J.rows) (0, 0, V1 QReq None None None None None)).
  apply misattr_viol; [apply (wfb_ok final1); vm_compute; reflexivity|].
  exists 0, (wid x), (snd x), (wid x), (wkey x), (snd x).
  split; [|split; [change (In x (h3_sw XH3J.rows)); apply nth_In; vm_compute; lia|split; [reflexivity|vm_compute; discriminate]]].
  unfold h3obs_swap, h3_cr_swap. cbn [rsp r]. apply in_map_iff. exists (wkey x, Some (wid x), snd x). split; [vm_compute; reflexivity|].
  vm_compute. tauto.
Qed.
