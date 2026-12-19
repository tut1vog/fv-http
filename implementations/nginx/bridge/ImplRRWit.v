(** * RR09: runs of [ImplRR] with two clients on one upstream connection

    [rr_sat]: nginx reads exchanges with [Response.spec_exchange]; client 0
    sends a POST, client 1 a GET; both go over upstream connection 0, one
    after the other.  The back end answers the POST with a 100 and then a
    200, and the GET with a 200.  Each client is handed the answer to its
    own request, and every premise of [ImplRR.rr_e2e] holds.

    [naive_leak]: the same clients and back end, but nginx reads the first
    response as the whole answer ([naive]).  It hands the 100 to client 0,
    puts the connection back in the pool (nothing unread, nothing
    waiting), sends client 1's GET on it, and then reads the 200 the back
    end wrote for client 0's POST as the answer to client 1's GET.  The
    back end wrote nothing but conforming answers ([r_bad] is false). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompStream InstH1 SpFull Response RSer Server.
From FvHttp Require ChainRun NgxReq ClosePolicy ExpectResp.
From Stdlib Require String.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplTiles HeaderLowcase ImplRaw ImplPool ImplRR.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module PW := FvNgxBridge.ImplPool.Witness.

Abbreviation never := ClosePolicy.never.
Abbreviation hv := ChainRun.hostv_ex.
Abbreviation pt := ChainRun.part_ex.
Abbreviation mr := (spec_full_mr strict).
Abbreviation r100 := ExpectResp.r100.
Abbreviation rA := ExpectResp.rA.
Abbreviation rB := ExpectResp.rB.

(** nginx taking the first response as the final one. *)
Definition naive : xreader := fun eof up m x =>
  match resp_exec rstrict eof (S (length x)) m x with
  | Ok (r, c) x1 => Ok ([r], c) x1
  | Err s => Err s
  | More => More
  | OutOfFuel => OutOfFuel
  end.

Definition rfc : xreader := spec_exchange rstrict.

(** ** The pool part *)

Definition deliver (p : pst) (u : nat) : pst :=
  setu p u (setbe (p_up p u)
    (I.U (length (u_out (p_up p u))) (I.u_got (u_be (p_up p u))) (I.u_pos (u_be (p_up p u))) (I.u_bclosed (u_be (p_up p u))))).

Definition t10 := PW.fwd PW.s9 0 0.
Definition t11 := deliver t10 0.
Definition t12 := PW.read t11 0.
Definition t13 := setu t12 0 (setl (p_up t12 0) LIdle).
Definition t14 := PW.fwd t13 1 0.
Definition t15 := deliver t14 0.
Definition t16 := PW.read t15 0.

Lemma dec1' : D.c_req never (ccbuf (p_cl t13 1)) =
  D.CAcc (PW.acc_q (D.c_req never (ccbuf (p_cl t13 1)))) (PW.acc_r (D.c_req never (ccbuf (p_cl t13 1))))
         (PW.acc_c (D.c_req never (ccbuf (p_cl t13 1)))).
Proof. vm_compute. reflexivity. Qed.

Lemma rd12 : mr (uavail (p_up t11 0)) =
  MAcc (PW.acc_a (mr (uavail (p_up t11 0)))) (PW.acc_b (mr (uavail (p_up t11 0)))) (PW.acc_cb (mr (uavail (p_up t11 0)))).
Proof. vm_compute. reflexivity. Qed.

Lemma rd16 : mr (uavail (p_up t15 0)) =
  MAcc (PW.acc_a (mr (uavail (p_up t15 0)))) (PW.acc_b (mr (uavail (p_up t15 0)))) (PW.acc_cb (mr (uavail (p_up t15 0)))).
Proof. vm_compute. reflexivity. Qed.

Lemma got12 : length (I.u_got (u_be (p_up t12 0))) = 1.
Proof. vm_compute. reflexivity. Qed.

Lemma ok0 : server_ok (got t12 0 0) [r100; rA] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ok0i : one_ok (got t12 0 0) r100 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ok1 : server_ok (got t16 0 1) [rB] = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Steps of [ImplRR], as functions *)

Definition F : nat -> rup := fun _ => rfresh.

Definition acc (s : rrs) (i u : nat) : rrs :=
  RR (PW.fwd (r_p s) i u) (fset (r_u s) u (setpend (r_u s u) [length (p_log (r_p s))])) (r_ev s)
     (r_mk s ++ [length (r_in (r_u s u))]).
Definition ansi (s : rrs) (u : nat) (r : response) : rrs :=
  setr s u (let y := r_u s u in
            RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y ++ [r]) (r_bad y)).
Definition ansf (s : rrs) (u : nat) (r : response) : rrs :=
  setr s u (let y := r_u s u in
            RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y ++ [r_cur y ++ [r]]) [] (r_bad y)).
Definition rel (s : rrs) (u : nat) : rrs := setp s (setu (r_p s) u (setl (p_up (r_p s) u) LIdle)).

Definition xo (xr : xreader) (s : rrs) (u k : nat) : res (list response * conn) :=
  xr (r_fin (r_u s u)) (offers_upgrade (fr hv pt (r_p s) k)) (req_method (fr hv pt (r_p s) k))
     (skipn (r_pos (r_u s u)) (r_in (r_u s u))).
Definition ors (o : res (list response * conn)) : list response := match o with Ok (rs, _) _ => rs | _ => [] end.
Definition oc (o : res (list response * conn)) : conn := match o with Ok (_, c) _ => c | _ => CClose end.
Definition ox (o : res (list response * conn)) : bytes := match o with Ok _ x => x | _ => [] end.

Definition rd (xr : xreader) (s : rrs) (u k i : nat) : rrs :=
  let y := r_u s u in
  let o := xo xr s u k in
  RR (r_p s)
     (fset (r_u s) u (RU (r_in y) (length (r_in y) - length (ox o)) [] (negb (is_keep (oc o))) (r_fin y)
                         (r_ans y) (r_cur y) (r_bad y)))
     (r_ev s ++ [EV i k u (ors o) (oc o) (r_pos y) (length (r_in y) - length (ox o))])
     (r_mk s).

Section Steps.
  Variable xr : xreader.
  Abbreviation RS := (RRStep never hv pt mr xr).

  Lemma read_rr s u k i : u < p_nu (r_p s) -> r_pend (r_u s u) = [k] -> r_dead (r_u s u) = false ->
    u_lease (p_up (r_p s) u) = LBusy i ->
    xo xr s u k = Ok (ors (xo xr s u k), oc (xo xr s u k)) (ox (xo xr s u k)) ->
    RS s (rd xr s u k i).
  Proof. intros Hu Pe De Li X. exact (RRead never hv pt mr xr s u k [] i _ _ _ Hu Pe De Li X). Qed.

  Lemma lease_setbe p u b v : u_lease (p_up (setu p u (setbe (p_up p u) b)) v) = u_lease (p_up p v).
  Proof. cbn [setu p_up]. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne]; reflexivity. Qed.

  Lemma log_setu p u y : p_log (setu p u y) = p_log p.
  Proof. reflexivity. Qed.

  Lemma pool_rr s p' : PStep never hv mr (r_p s) p' -> p_log p' = p_log (r_p s) ->
    (forall u, u < p_nu (r_p s) -> u_lease (p_up p' u) = u_lease (p_up (r_p s) u)) -> RS s (setp s p').
  Proof. intros St Lg Ll. exact (RPool never hv pt mr xr s p' St Lg Ll). Qed.
End Steps.

Ltac side := lazymatch goal with
             | |- _ < _ => apply Nat.ltb_lt; vm_compute; reflexivity
             | |- _ <= _ => apply Nat.leb_le; vm_compute; reflexivity
             | |- _ => vm_compute; reflexivity
             end.

(** ** The common start: two clients sent, client 0's request forwarded and read *)

Definition w9 : rrs := RR PW.s9 F [] [].
Definition w10 := acc w9 0 0.
Definition w11 := setp w10 t11.
Definition w12 := setp w11 t12.

Section Start.
  Variable xr : xreader.
  Abbreviation RRx := (RRReach never hv pt mr xr).

  Lemma reach12 : RRx w12.
  Proof.
    assert (R3 : RRx (RR PW.s3 F [] [])).
    { refine (RR1 _ _ _ _ _ (RR PW.s2 F [] []) _ _ (pool_rr xr (RR PW.s2 F [] []) PW.s3 _ eq_refl _));
        [|apply PUpOpen|intros v Hv; vm_compute in Hv; lia].
      refine (RR1 _ _ _ _ _ (RR PW.s1 F [] []) _ _ (pool_rr xr (RR PW.s1 F [] []) PW.s2 _ eq_refl _));
        [|apply PConnect|intros v Hv; vm_compute in Hv; lia].
      refine (RR1 _ _ _ _ _ rinit _ (RR0 _ _ _ _ _) (pool_rr xr rinit PW.s1 _ eq_refl _)); [apply PConnect|intros v Hv; vm_compute in Hv; lia]. }
    assert (R6 : RRx (RR PW.s6 F [] [])).
    { refine (RR1 _ _ _ _ _ (RR PW.s5 F [] []) _ _ (pool_rr xr (RR PW.s5 F [] []) PW.s6 _ eq_refl _));
        [|apply (PRecv never hv mr PW.s5 0 (length PW.b0)); side|intros v Hv; reflexivity].
      refine (RR1 _ _ _ _ _ (RR PW.s4 F [] []) _ _ (pool_rr xr (RR PW.s4 F [] []) PW.s5 _ eq_refl _));
        [|apply (PNet never hv mr PW.s4 0 (length PW.b0)); side|intros v Hv; reflexivity].
      refine (RR1 _ _ _ _ _ (RR PW.s3 F [] []) _ R3 (pool_rr xr (RR PW.s3 F [] []) PW.s4 _ eq_refl _));
        [apply (PSend never hv mr PW.s3 0 PW.b0); side|intros v Hv; reflexivity]. }
    assert (R9 : RRx w9).
    { refine (RR1 _ _ _ _ _ (RR PW.s8 F [] []) _ _ (pool_rr xr (RR PW.s8 F [] []) PW.s9 _ eq_refl _));
        [|apply (PRecv never hv mr PW.s8 1 (length PW.b1)); side|intros v Hv; reflexivity].
      refine (RR1 _ _ _ _ _ (RR PW.s7 F [] []) _ _ (pool_rr xr (RR PW.s7 F [] []) PW.s8 _ eq_refl _));
        [|apply (PNet never hv mr PW.s7 1 (length PW.b1)); side|intros v Hv; reflexivity].
      refine (RR1 _ _ _ _ _ (RR PW.s6 F [] []) _ R6 (pool_rr xr (RR PW.s6 F [] []) PW.s7 _ eq_refl _));
        [apply (PSend never hv mr PW.s6 1 PW.b1); side|intros v Hv; reflexivity]. }
    assert (R10 : RRx w10).
    { refine (RR1 _ _ _ _ _ w9 _ R9 _). unfold w10, acc, PW.fwd.
      refine (RAccept never hv pt mr xr w9 0 0 _ _ _ _ _ _ _ _ _ _); [side| |reflexivity|reflexivity|reflexivity|reflexivity].
      apply (PAccept never hv mr PW.s9 0 0 _ _ _); try side.
      intros v Hv. replace v with 0 by (vm_compute in Hv; lia). vm_compute. discriminate. }
    assert (R11 : RRx w11).
    { refine (RR1 _ _ _ _ _ w10 _ R10 (pool_rr xr w10 t11 _ eq_refl _)).
      - unfold t11, deliver. apply (PUDeliver never hv mr t10 0); side.
      - intros v Hv. unfold t11, deliver. rewrite lease_setbe. reflexivity. }
    refine (RR1 _ _ _ _ _ w11 _ R11 (pool_rr xr w11 t12 _ eq_refl _)).
    - unfold t12. exact (PW.read_step t11 0 ltac:(side) ltac:(side) rd12).
    - intros v Hv. unfold t12, PW.read. rewrite lease_setbe. reflexivity.
  Qed.
End Start.

Section Run.
  Variable xr : xreader.
  Abbreviation RRx := (RRReach never hv pt mr xr).

  Lemma ansi_rr s u r : RRx s -> u < p_nu (r_p s) -> r_fin (r_u s u) = false ->
    length (r_ans (r_u s u)) < length (I.u_got (u_be (p_up (r_p s) u))) ->
    interim (rsp_status r) = true -> one_ok (got (r_p s) u (length (r_ans (r_u s u)))) r = true ->
    RRx (ansi s u r).
  Proof. intros R A B C E G. exact (RR1 _ _ _ _ _ _ _ R (RAnsI never hv pt mr xr s u r A B C E G)). Qed.

  Lemma ansf_rr s u r : RRx s -> u < p_nu (r_p s) -> r_fin (r_u s u) = false ->
    length (r_ans (r_u s u)) < length (I.u_got (u_be (p_up (r_p s) u))) ->
    interim (rsp_status r) = false -> server_ok (got (r_p s) u (length (r_ans (r_u s u)))) (r_cur (r_u s u) ++ [r]) = true ->
    RRx (ansf s u r).
  Proof. intros R A B C E G. exact (RR1 _ _ _ _ _ _ _ R (RAnsF never hv pt mr xr s u r A B C E G)). Qed.

  Lemma rd_rr s u k i : RRx s -> u < p_nu (r_p s) -> r_pend (r_u s u) = [k] -> r_dead (r_u s u) = false ->
    u_lease (p_up (r_p s) u) = LBusy i ->
    xo xr s u k = Ok (ors (xo xr s u k), oc (xo xr s u k)) (ox (xo xr s u k)) -> RRx (rd xr s u k i).
  Proof. intros R A B C E G. exact (RR1 _ _ _ _ _ _ _ R (read_rr xr s u k i A B C E G)). Qed.

  Lemma rel_rr s u i : RRx s -> u < p_nu (r_p s) -> u_lease (p_up (r_p s) u) = LBusy i ->
    r_pend (r_u s u) = [] -> r_dead (r_u s u) = false -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
    r_fin (r_u s u) = false -> RRx (rel s u).
  Proof.
    intros R A B C E G H.
    exact (RR1 _ _ _ _ _ _ _ R (RRelease never hv pt mr xr s u A (PRelease never hv mr (r_p s) u i A B) C E G H)).
  Qed.

  Lemma acc_rr s i : RRx s -> i < p_nc (r_p s) -> 0 < p_nu (r_p s) -> c_closed (p_cl (r_p s) i) = false ->
    D.c_req never (ccbuf (p_cl (r_p s) i)) =
      D.CAcc (PW.acc_q (D.c_req never (ccbuf (p_cl (r_p s) i)))) (PW.acc_r (D.c_req never (ccbuf (p_cl (r_p s) i))))
             (PW.acc_c (D.c_req never (ccbuf (p_cl (r_p s) i)))) ->
    T.c_em (ccbuf (p_cl (r_p s) i)) = false -> u_lease (p_up (r_p s) 0) = LIdle -> FreeOf (r_p s) i ->
    r_pend (r_u s 0) = [] -> r_dead (r_u s 0) = false -> r_pos (r_u s 0) = length (r_in (r_u s 0)) ->
    r_fin (r_u s 0) = false -> RRx (acc s i 0).
  Proof.
    intros R Hi Hu Cl E Em Li Fr A B C G. refine (RR1 _ _ _ _ _ s _ R _). unfold acc, PW.fwd.
    exact (RAccept never hv pt mr xr s i 0 _ _ _ _ Hu (PAccept never hv mr (r_p s) i 0 _ _ _ Hi Hu Cl E Em Li Fr) A B C G).
  Qed.
End Run.

(** ** RR09: the run with the RFC exchange reader *)

Definition w13 := ansi w12 0 r100.
Definition w14 := ansf w13 0 rA.
Definition w15 := rd rfc w14 0 0 0.
Definition w16 := rel w15 0.
Definition w17 := acc w16 1 0.
Definition w18 := setp w17 (deliver (r_p w17) 0).
Definition w19 := setp w18 (PW.read (r_p w18) 0).
Definition w20 := ansf w19 0 rB.
Definition w21 := rd rfc w20 0 1 1.

Lemma rd18 : mr (uavail (p_up (r_p w18) 0)) =
  MAcc (PW.acc_a (mr (uavail (p_up (r_p w18) 0)))) (PW.acc_b (mr (uavail (p_up (r_p w18) 0))))
       (PW.acc_cb (mr (uavail (p_up (r_p w18) 0)))).
Proof. vm_compute. reflexivity. Qed.

Lemma reach21 : RRReach never hv pt mr rfc w21.
Proof.
  pose proof (reach12 rfc) as R12.
  assert (R13 : RRReach never hv pt mr rfc w13) by (apply ansi_rr; [exact R12|side..]).
  assert (R14 : RRReach never hv pt mr rfc w14) by (apply ansf_rr; [exact R13|side..]).
  assert (R15 : RRReach never hv pt mr rfc w15) by (apply rd_rr; [exact R14|side..]).
  assert (R16 : RRReach never hv pt mr rfc w16) by (apply (rel_rr rfc w15 0 0); [exact R15|side..]).
  assert (R17 : RRReach never hv pt mr rfc w17).
  { apply acc_rr; [exact R16|side|side|side|side|side|side| |side|side|side|side].
    intros v Hv. replace v with 0 by (vm_compute in Hv; lia). vm_compute. discriminate. }
  assert (R18 : RRReach never hv pt mr rfc w18).
  { refine (RR1 _ _ _ _ _ w17 _ R17 (pool_rr rfc w17 (deliver (r_p w17) 0) _ (log_setu (r_p w17) 0 _) _)).
    - unfold deliver. apply (PUDeliver never hv mr (r_p w17) 0); side.
    - intros v Hv. unfold deliver. rewrite lease_setbe. reflexivity. }
  assert (R19 : RRReach never hv pt mr rfc w19).
  { refine (RR1 _ _ _ _ _ w18 _ R18 (pool_rr rfc w18 (PW.read (r_p w18) 0) _ (log_setu (r_p w18) 0 _) _)).
    - exact (PW.read_step (r_p w18) 0 ltac:(side) ltac:(side) rd18).
    - intros v Hv. unfold PW.read. rewrite lease_setbe. reflexivity. }
  assert (R20 : RRReach never hv pt mr rfc w20) by (apply ansf_rr; [exact R19|side..]).
  apply rd_rr; [exact R20|side..].
Qed.

Lemma bound21 : Bound (r_p w21).
Proof. intros i Hi. vm_compute in Hi. assert (i = 0 \/ i = 1) as [->| ->] by lia; vm_compute; reflexivity. Qed.

Lemma scope21 : Scope (r_p w21).
Proof.
  intros i q Hi Hq. vm_compute in Hi. assert (i = 0 \/ i = 1) as [->| ->] by lia;
    vm_compute in Hq; destruct Hq as [<-|[]]; vm_compute; reflexivity.
Qed.

(** RR09: every premise of [rr_e2e] holds; one upstream connection carries
    client 0's POST and then client 1's GET; client 0 is handed the 100
    and the 200 the back end wrote for the POST, client 1 the 200 for the
    GET. *)
Theorem rr_sat :
  RRReach never hv pt mr rfc w21 /\ S.HostCfg hv /\ Bound (r_p w21) /\ Scope (r_p w21) /\
  p_nc (r_p w21) = 2 /\ p_nu (r_p w21) = 1 /\
  map (fun e => (fst (fst e), snd (fst e))) (p_log (r_p w21)) = [(0, 0); (1, 0)] /\
  r_bad (r_u w21 0) = false /\ r_ans (r_u w21 0) = [[r100; rA]; [rB]] /\
  map e_cl (r_ev w21) = [0; 1] /\ map e_id (r_ev w21) = [0; 1] /\ map e_u (r_ev w21) = [0; 0] /\
  map e_rs (r_ev w21) = [[r100; rA]; [rB]].
Proof.
  split; [exact reach21|]. split; [exact PW.host15|]. split; [exact bound21|]. split; [exact scope21|].
  vm_compute. repeat split; reflexivity.
Qed.

(** ** RR05: the run with a reader that takes the first response as the answer *)

Definition n13 := ansi w12 0 r100.
Definition n14 := rd naive n13 0 0 0.
Definition n15 := rel n14 0.
Definition n16 := acc n15 1 0.
Definition n17 := ansf n16 0 rA.
Definition n18 := rd naive n17 0 1 1.

Lemma reach18 : RRReach never hv pt mr naive n18.
Proof.
  pose proof (reach12 naive) as R12.
  assert (R13 : RRReach never hv pt mr naive n13) by (apply ansi_rr; [exact R12|side..]).
  assert (R14 : RRReach never hv pt mr naive n14) by (apply rd_rr; [exact R13|side..]).
  assert (R15 : RRReach never hv pt mr naive n15) by (apply (rel_rr naive n14 0 0); [exact R14|side..]).
  assert (R16 : RRReach never hv pt mr naive n16).
  { apply acc_rr; [exact R15|side|side|side|side|side|side| |side|side|side|side].
    intros v Hv. replace v with 0 by (vm_compute in Hv; lia). vm_compute. discriminate. }
  assert (R17 : RRReach never hv pt mr naive n17) by (apply ansf_rr; [exact R16|side..]).
  apply rd_rr; [exact R17|side..].
Qed.

(** The back end only ever wrote conforming answers, and only one: to the
    first request it read on the connection, client 0's.  nginx hands
    the 100 of that answer to client 0 and its 200 to client 1. *)
Theorem naive_leak :
  RRReach never hv pt mr naive n18 /\
  map (fun e => (fst (fst e), snd (fst e))) (p_log (r_p n18)) = [(0, 0); (1, 0)] /\
  length (I.u_got (u_be (p_up (r_p n18) 0))) = 1 /\
  r_bad (r_u n18 0) = false /\ r_ans (r_u n18 0) = [[r100; rA]] /\
  map e_cl (r_ev n18) = [0; 1] /\ map e_id (r_ev n18) = [0; 1] /\
  map e_rs (r_ev n18) = [[r100]; [rA]].
Proof. split; [exact reach18|]. vm_compute. repeat split; reflexivity. Qed.

(** ** RRC10: the reader contract on the two readers

    [rfc] meets [ExchangeRefines] for [rstrict], so [rr_sat] is an
    instance of [rr_e2e_indexed].  [naive] does not: at [n13] the back
    end has written only the 100; [naive] reads those bytes as a whole
    exchange, where [spec_exchange] still waits for the final response.
    [naive_leak] is what that breach of contract costs. *)
Theorem rfc_refines : ExchangeRefines rfc rstrict.
Proof. exact (refines_spec rstrict). Qed.

Theorem naive_not_refines : ~ ExchangeRefines naive rstrict.
Proof.
  intro H.
  destruct (H (r_fin (r_u n13 0)) (offers_upgrade (fr hv pt (r_p n13) 0)) (req_method (fr hv pt (r_p n13) 0))
              (skipn (r_pos (r_u n13 0)) (r_in (r_u n13 0)))
              (ors (xo naive n13 0 0)) (oc (xo naive n13 0 0)) (ox (xo naive n13 0 0)))
    as [rs' [E _]].
  - vm_compute. reflexivity.
  - revert E. vm_compute. discriminate.
Qed.


(** ** INT pre-work: the contract alone is not coverage

    A reader that never reads anything meets [ExchangeRefines] for free;
    it is not [ExchangeComplete]: on the bytes of [w20] the RFC reader
    reads client 1's exchange, it does not. *)
Definition xnever : xreader := fun _ _ _ _ => More.

Theorem never_vacuous : ExchangeRefines xnever rstrict /\ ~ ExchangeComplete xnever rstrict.
Proof.
  split; [intros eof up m x rs c x' E; discriminate E|].
  intros H.
  destruct (H (r_fin (r_u w20 0)) (offers_upgrade (fr hv pt (r_p w20) 1)) (req_method (fr hv pt (r_p w20) 1))
              (skipn (r_pos (r_u w20 0)) (r_in (r_u w20 0)))
              (ors (xo rfc w20 0 1)) (oc (xo rfc w20 0 1)) (ox (xo rfc w20 0 1)) I) as (rs' & E).
  - vm_compute. reflexivity.
  - discriminate E.
Qed.

Theorem rfc_complete : ExchangeRefines rfc rstrict /\ ExchangeComplete rfc rstrict.
Proof. split; [exact rfc_refines|exact (spec_complete_x rstrict)]. Qed.
