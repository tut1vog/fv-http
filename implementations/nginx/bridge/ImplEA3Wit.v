(** * EA3-09: a non-empty two-way run of [ImplBi]

    A run of the two-way implementation model [ImplBi], not of the
    request/response model: client 0 sends a POST with [Expect] and a
    body ([ImplPool.Witness.b0]); nginx accepts it and leases the
    connection; the back end gets the bytes and reads one request; it
    answers 100 and then 200; nginx reads the exchange with the RFC
    reader and hands both responses to the client.  [ea3_sat]: the state
    reached is in the deployment of [ImplBi.bi_impl_secure], its own
    two-way observation is [BSafe], the model state it is related to by
    the forward simulation has the same observation, and the run is not
    trivial: one request, one answer of two responses, one response event
    handed to client 0, nothing but answers from the back end. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require ChainRun ClosePolicy ExpectResp.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope HeaderLowcase ImplRaw ImplPool ImplRR ImplRRWit
  ImplEA ImplEAWit ImplEA2 ImplEA2Wit ImplEA3 ImplBi.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplEA FvNgxBridge.ImplEA2 FvNgxBridge.ImplEA3
  FvNgxBridge.ImplBi.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module R := FvNgxBridge.ImplRaw.
Module PW := FvNgxBridge.ImplPool.Witness.
Module W2 := FvNgxBridge.ImplEA2Wit.
Module RW := FvNgxBridge.ImplRRWit.

Abbreviation never := ClosePolicy.never.
Abbreviation hv := ChainRun.hostv_ex.
Abbreviation pt := ChainRun.part_ex.
Abbreviation mr := (spec_full_mr strict).
Abbreviation rfc := RW.rfc.
Abbreviation r100 := ExpectResp.r100.
Abbreviation rA := ExpectResp.rA.
Abbreviation BSt := (BStep never hv pt mr rfc).
Abbreviation BR := (IR bst binit BSt).

Definition raw (x : bst) (c' : R.rst) : bst := BS c' (b_y x) (b_ev x) (b_busy x).

Definition bacc (x : bst) : bst :=
  BS (W2.acc (b_c x)) (setpend (b_y x) [length (I.n_reqs (R.rn (b_c x)))]) (b_ev x) true.

Definition ansi (x : bst) (r : response) : bst :=
  setb x (let y := b_y x in
          RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y ++ [r]) (r_bad y)).
Definition ansf (x : bst) (r : response) : bst :=
  setb x (let y := b_y x in
          RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y ++ [r_cur y ++ [r]]) [] (r_bad y)).

Definition xo (x : bst) (k : nat) : res (list response * conn) :=
  rfc (r_fin (b_y x)) (offers_upgrade (bfr hv pt (b_c x) k)) (req_method (bfr hv pt (b_c x) k))
      (skipn (r_pos (b_y x)) (r_in (b_y x))).

Definition bread (x : bst) (k : nat) (ks : list nat) : bst :=
  let y := b_y x in let o := xo x k in
  BS (b_c x)
     (RU (r_in y) (length (r_in y) - length (RW.ox o)) ks (negb (is_keep (RW.oc o))) (r_fin y) (r_ans y) (r_cur y) (r_bad y))
     (b_ev x ++ [EV 0 k 0 (RW.ors o) (RW.oc o) (r_pos y) (length (r_in y) - length (RW.ox o))])
     (b_busy x).

Definition x1 := raw binit W2.c1.
Definition x2 := raw x1 W2.c2.
Definition x3 := raw x2 W2.c3.
Definition x4 := bacc x3.
Definition x5 := raw x4 W2.c5.
Definition x6 := raw x5 W2.c6.
Definition x7 := ansi x6 r100.
Definition x8 := ansf x7 rA.
Definition x9 := bread x8 0 [].

(** Steps stated on any state, so that no unification evaluates the
    decoder, the readers or the state. *)
Lemma raw_step x c' : R.RStep never hv mr (b_c x) c' -> I.n_reqs (R.rn c') = I.n_reqs (R.rn (b_c x)) ->
  BSt x (raw x c').
Proof. intros St E. exact (BRaw never hv pt mr rfc x c' St E). Qed.

Lemma acc_step x : b_busy x = false -> I.n_closed (R.rn (b_c x)) = false ->
  D.c_req never (I.cbuf (R.rn (b_c x))) = D.CAcc (PW.acc_q (D.c_req never (I.cbuf (R.rn (b_c x)))))
    (PW.acc_r (D.c_req never (I.cbuf (R.rn (b_c x))))) (PW.acc_c (D.c_req never (I.cbuf (R.rn (b_c x))))) ->
  ImplTarget.c_em (I.cbuf (R.rn (b_c x))) = false -> bidle (b_y x) ->
  BSt x (bacc x).
Proof.
  destruct x as [[k n u] y ev bz]. cbn [b_busy b_c b_y b_ev R.rn]. intros -> H1 H2 H3 H4.
  unfold bacc, W2.acc. cbv zeta. cbn [b_c b_y b_ev R.rkk R.rn R.ru].
  exact (BAccept never hv pt mr rfc k n u y ev _ _ _ H1 H2 H3 H4).
Qed.

Lemma ansi_step x r : r_fin (b_y x) = false -> length (r_ans (b_y x)) < length (I.u_got (R.ru (b_c x))) ->
  interim (rsp_status r) = true -> one_ok (bgot (b_c x) (length (r_ans (b_y x)))) r = true -> BSt x (ansi x r).
Proof. intros H1 H2 H3 H4. exact (BAnsI never hv pt mr rfc x r H1 H2 H3 H4). Qed.

Lemma ansf_step x r : r_fin (b_y x) = false -> length (r_ans (b_y x)) < length (I.u_got (R.ru (b_c x))) ->
  interim (rsp_status r) = false ->
  server_ok (bgot (b_c x) (length (r_ans (b_y x)))) (r_cur (b_y x) ++ [r]) = true -> BSt x (ansf x r).
Proof. intros H1 H2 H3 H4. exact (BAnsF never hv pt mr rfc x r H1 H2 H3 H4). Qed.

Lemma read_step x k ks : b_busy x = true -> r_pend (b_y x) = k :: ks -> r_dead (b_y x) = false ->
  xo x k = Ok (RW.ors (xo x k), RW.oc (xo x k)) (RW.ox (xo x k)) -> BSt x (bread x k ks).
Proof. intros H1 H2 H3 H4. exact (BRead never hv pt mr rfc x k ks _ _ _ H1 H2 H3 H4). Qed.

Lemma dec4 : D.c_req never (I.cbuf (R.rn (b_c x3))) =
  D.CAcc (PW.acc_q (D.c_req never (I.cbuf (R.rn (b_c x3))))) (PW.acc_r (D.c_req never (I.cbuf (R.rn (b_c x3)))))
         (PW.acc_c (D.c_req never (I.cbuf (R.rn (b_c x3))))).
Proof. vm_compute. reflexivity. Qed.

Lemma ok7 : one_ok (bgot (b_c x6) (length (r_ans (b_y x6)))) r100 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ok8 : server_ok (bgot (b_c x7) (length (r_ans (b_y x7)))) (r_cur (b_y x7) ++ [rA]) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma xo8 : xo x8 0 = Ok (RW.ors (xo x8 0), RW.oc (xo x8 0)) (RW.ox (xo x8 0)).
Proof. vm_compute. reflexivity. Qed.

Ltac side := lazymatch goal with
             | |- _ < _ => apply Nat.ltb_lt; vm_compute; reflexivity
             | |- _ <= _ => apply Nat.leb_le; vm_compute; reflexivity
             | |- bidle _ => unfold bidle; vm_compute; repeat split
             | |- _ => vm_compute; reflexivity
             end.

Lemma reach9 : BR x9.
Proof.
  assert (R3 : BR x3).
  { apply (IR1 _ _ _ x2); [apply (IR1 _ _ _ x1); [apply (IR1 _ _ _ binit); [apply IR0|]|]|].
    - apply raw_step; [exact (R.RSend never hv mr [] 0 W2.n0 W2.u0 PW.b0)|reflexivity].
    - apply raw_step; [|reflexivity].
      exact (R.RNet never hv mr (R.rkk W2.c1) W2.n0 W2.u0 (length PW.b0) ltac:(side) ltac:(side)).
    - apply raw_step; [|reflexivity].
      exact (R.RRecv never hv mr (R.rkk W2.c2) W2.n0 W2.u0 (length PW.b0) ltac:(side) ltac:(side) ltac:(side)). }
  assert (R4 : BR x4) by (apply (IR1 _ _ _ x3 x4 R3); apply acc_step; [reflexivity|side|exact dec4|side|side]).
  assert (R6 : BR x6).
  { apply (IR1 _ _ _ x5); [apply (IR1 _ _ _ x4); [exact R4|]|].
    - apply raw_step; [apply W2.dlv_step; side|reflexivity].
    - apply raw_step; [apply W2.read_step; [side|exact W2.rd6]|reflexivity]. }
  assert (R8 : BR x8).
  { apply (IR1 _ _ _ x7); [apply (IR1 _ _ _ x6); [exact R6|]|].
    - apply ansi_step; [side|side|side|exact ok7].
    - apply ansf_step; [side|side|side|exact ok8]. }
  apply (IR1 _ _ _ x8 x9 R8). apply read_step; [reflexivity|reflexivity|reflexivity|exact xo8].
Qed.

Lemma dep9 : DepB x9.
Proof. split; [side|]. intros r Hr. vm_compute in Hr. destruct Hr as [<-|[]]. vm_compute. reflexivity. Qed.

(** EA3-09: the two-way implementation theorem on a run of the
    implementation, the related model state reached by model steps, and
    the run is not trivial. *)
Theorem ea3_sat :
  BR x9 /\ DepB x9 /\ BSafe never hv pt strict (boi x9) /\
  (exists s, MR rrs rinit (RRStep never hv pt mr rfc) s /\ BEmb x9 s /\ bo s 0 = boi x9) /\
  length (v_log (boi x9)) = 1 /\ map (fun a => length a) (v_ans (boi x9)) = [2] /\
  map (fun e => (e_cl e, e_id e, length (e_rs e))) (v_ev (boi x9)) = [(0, 0, 2)] /\ v_bad (boi x9) = false.
Proof.
  split; [exact reach9|]. split; [exact dep9|].
  split; [exact (bi_impl_secure never hv pt strict rstrict rfc x9 ImplEAWit.deploy_sat reach9 dep9)|].
  split.
  { destruct (fsim_std_covered _ _ _ _ _ _ _ (bi_fsim never hv pt mr rfc) x9 reach9) as (s & Rs & E).
    exists s. split; [exact Rs|]. split; [exact E|].
    symmetry. exact (bi_obs_preserved never hv pt strict rfc x9 s reach9 Rs E). }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.
