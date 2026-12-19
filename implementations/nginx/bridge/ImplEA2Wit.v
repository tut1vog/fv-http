(** * EA2-09: a non-empty cross-model run

    A run of [ImplRaw] itself, not of the model: client 0 sends a POST
    with a body ([ImplPool.Witness.b0]), nginx reads it, accepts it and
    writes the forwarded request upstream, the back end gets the bytes
    and reads one request.  [ea2_sat]: the state reached is in the
    deployment of [ImplEA2.raw_impl_secure], its own observation is
    [SafeObs], it is embedded in a reachable pool state with the same
    observation, and the run is not trivial: one request accepted, one
    request read by the back end, some bytes written upstream. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require ChainRun ClosePolicy.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope HeaderLowcase ImplRaw ImplPool ImplEA ImplEA2.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplEA FvNgxBridge.ImplEA2.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module T := FvNgxBridge.ImplTarget.
Module S := FvNgxBridge.ImplScope.
Module R := FvNgxBridge.ImplRaw.
Module PW := FvNgxBridge.ImplPool.Witness.

Abbreviation never := ClosePolicy.never.
Abbreviation hv := ChainRun.hostv_ex.
Abbreviation pt := ChainRun.part_ex.
Abbreviation mr := (spec_full_mr strict).

Definition n0 : I.nst := I.Nn [] 0 [] false [] [].
Definition u0 : I.ust := I.U 0 [] 0 false.

Definition c1 : R.rst := R.RS (R.RK ([] ++ PW.b0) false 0) n0 u0.
Definition c2 : R.rst := R.RS (R.RK (R.r_wire (R.rkk c1)) (R.r_fclosed (R.rkk c1)) (length PW.b0)) n0 u0.

Definition recv (c : R.rst) (d : nat) : R.rst :=
  let k := R.rkk c in let n := R.rn c in
  R.RS k (I.Nn (I.n_in n ++ zs (firstn (d - length (I.n_in n)) (skipn (length (I.n_in n)) (R.r_wire k))))
               (I.n_pos n) (I.n_reqs n) false (I.n_fq n) (I.n_out n)) (R.ru c).

Definition acc (c : R.rst) : R.rst :=
  let k := R.rkk c in let n := R.rn c in
  let o := D.c_req never (I.cbuf n) in
  R.RS k (I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length (PW.acc_r o))) (I.n_reqs n ++ [PW.acc_q o])
               (PW.acc_c o) (I.n_fq n ++ [T.fwq (PW.acc_q o)])
               (I.n_out n ++ I.cwrite_k hv (T.set_t (PW.acc_q o) (T.c_uri (I.cbuf n))) (HeaderLowcase.c_keys (I.cbuf n))))
       (R.ru c).

Definition dlv (c : R.rst) : R.rst :=
  let u := R.ru c in
  R.RS (R.rkk c) (R.rn c) (I.U (length (I.n_out (R.rn c))) (I.u_got u) (I.u_pos u) (I.u_bclosed u)).

Definition read (c : R.rst) : R.rst :=
  let n := R.rn c in let u := R.ru c in
  let o := mr (I.cavail2 n u) in
  R.RS (R.rkk c) n (I.U (I.u_dlv u) (I.u_got u ++ [PW.acc_a o]) (I.u_pos u + (length (I.cavail2 n u) - length (PW.acc_b o)))
                       (PW.acc_cb o)).

Definition c3 := recv c2 (length PW.b0).
Definition c4 := acc c3.
Definition c5 := dlv c4.
Definition c6 := read c5.

Abbreviation RReach := (R.RReach never hv mr).

(** The steps, stated on any state, so that no unification evaluates the
    decoder or the reader. *)
Lemma acc_step c : I.n_closed (R.rn c) = false ->
  D.c_req never (I.cbuf (R.rn c)) = D.CAcc (PW.acc_q (D.c_req never (I.cbuf (R.rn c))))
    (PW.acc_r (D.c_req never (I.cbuf (R.rn c)))) (PW.acc_c (D.c_req never (I.cbuf (R.rn c)))) ->
  T.c_em (I.cbuf (R.rn c)) = false ->
  R.RStep never hv mr c (acc c).
Proof. destruct c as [k n u]. intros H1 H2 H3. unfold acc. cbv zeta. cbn [R.rkk R.rn R.ru]. exact (R.RAccept never hv mr k n u _ _ _ H1 H2 H3). Qed.

Lemma read_step c : I.u_bclosed (R.ru c) = false ->
  mr (I.cavail2 (R.rn c) (R.ru c)) = MAcc (PW.acc_a (mr (I.cavail2 (R.rn c) (R.ru c))))
    (PW.acc_b (mr (I.cavail2 (R.rn c) (R.ru c)))) (PW.acc_cb (mr (I.cavail2 (R.rn c) (R.ru c)))) ->
  R.RStep never hv mr c (read c).
Proof. destruct c as [k n u]. intros H1 H2. unfold read. cbv zeta. cbn [R.rkk R.rn R.ru]. exact (R.RURead never hv mr k n u _ _ _ H1 H2). Qed.

Lemma dlv_step c : I.u_dlv (R.ru c) <= length (I.n_out (R.rn c)) -> R.RStep never hv mr c (dlv c).
Proof. destruct c as [k n u]. intros H. unfold dlv. cbv zeta. cbn [R.rkk R.rn R.ru]. exact (R.RUDeliver never hv mr k n u _ H (le_n _)). Qed.

Lemma dec4 : D.c_req never (I.cbuf (R.rn c3)) = D.CAcc (PW.acc_q (D.c_req never (I.cbuf (R.rn c3))))
    (PW.acc_r (D.c_req never (I.cbuf (R.rn c3)))) (PW.acc_c (D.c_req never (I.cbuf (R.rn c3)))).
Proof. vm_compute. reflexivity. Qed.

Lemma rd6 : mr (I.cavail2 (R.rn c5) (R.ru c5)) = MAcc (PW.acc_a (mr (I.cavail2 (R.rn c5) (R.ru c5))))
    (PW.acc_b (mr (I.cavail2 (R.rn c5) (R.ru c5)))) (PW.acc_cb (mr (I.cavail2 (R.rn c5) (R.ru c5)))).
Proof. vm_compute. reflexivity. Qed.

Ltac side := lazymatch goal with
             | |- _ < _ => apply Nat.ltb_lt; vm_compute; reflexivity
             | |- _ <= _ => apply Nat.leb_le; vm_compute; reflexivity
             | |- _ => vm_compute; reflexivity
             end.

Lemma reach6 : RReach c6.
Proof.
  assert (R2 : RReach c2).
  { eapply R.RRStep; [eapply R.RRStep; [apply R.RRInit|]|].
    - exact (R.RSend never hv mr [] 0 n0 u0 PW.b0).
    - unfold c2. apply (R.RNet never hv mr (R.rkk c1) n0 u0 (length PW.b0)); side. }
  assert (R3 : RReach c3).
  { eapply R.RRStep; [exact R2|]. apply (R.RRecv never hv mr (R.rkk c2) n0 u0 (length PW.b0)); side. }
  assert (R4 : RReach c4).
  { eapply R.RRStep; [exact R3|]. apply acc_step; [side|exact dec4|side]. }
  assert (R5 : RReach c5).
  { eapply R.RRStep; [exact R4|]. apply dlv_step. side. }
  eapply R.RRStep; [exact R5|]. apply read_step; [side|exact rd6].
Qed.

Lemma dep6 : DepI c6.
Proof.
  split; [side|]. intros r Hr. vm_compute in Hr. destruct Hr as [<-|[]]. vm_compute. reflexivity.
Qed.

Lemma host : S.HostCfg hv.
Proof. exact PW.host15. Qed.

(** EA2-09: the implementation theorem on a run of the implementation,
    and the cross-model relation on the same run. *)
Theorem ea2_sat :
  RReach c6 /\ DepI c6 /\ SafeObs never hv pt strict (oi c6) /\
  (exists p, PReach never hv mr p /\ Emb c6 p /\ om p = oi c6) /\
  length (o_reqs (oi c6)) = 1 /\ length (o_got (oi c6)) = 1 /\ o_out (oi c6) <> [] /\
  length (o_wire (oi c6)) = length PW.b0.
Proof.
  split; [exact reach6|]. split; [exact dep6|].
  split; [exact (raw_impl_secure never hv pt strict host (fun b => app_nil_r b) c6 reach6 dep6)|].
  split.
  { destruct (raw_embeds never hv mr c6 reach6) as (p & Rp & E). exists p. split; [exact Rp|]. split; [exact E|].
    symmetry. exact (emb_obs c6 p E). }
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. vm_compute. reflexivity.
Qed.
