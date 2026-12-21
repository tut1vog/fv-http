(** * PC-F04: a run of nginx next to HAProxy that does something

    [PCCore.conforms_stop]: a system that never moves conforms to every
    profile, and a composition whose synchronisation never fires would
    conform for the same reason.  [nginx_hap_witness] is a reachable run
    of [PCNginxHap.ParNH] inside the domain of [nginx_hap_conforms]:

    - the client writes two requests ([ChainRun.w_post], a POST with a
      body, and [RelayClose.w_close], with [Connection: close]);
    - the kernel and [recv] bring all of it to nginx;
    - nginx commits each request ([ImplDecide.c_req] on the bytes) and,
      in the same synchronised step, HAProxy receives nginx's forward;
    - HAProxy's kernel queue and [rcv_buf] bring the forwarded bytes in,
      and HAProxy commits both requests.

    Every committed request is [Fwdable] and HAProxy never gave up, so
    [nginx_hap_conforms] and [nginx_hap_frozen] apply to it
    ([nginx_hap_witness_frozen]).  The run is computed ([pexec], [prun])
    and checked by [vm_compute]; [pexec_sound] makes each computed step
    a [ParNH] step.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace RelayClose ChainRun
  INVCore INVEvent PCCore PCChain PCComp HapReq HapFull PCHap.
From FvNgxBridge Require ReqLineStep ImplDecide ImplTarget HeaderLowcase ImplConn PCNginxComp PCNginxHap.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Module I := FvNgxBridge.ImplConn.
Module NC := FvNgxBridge.PCNginxComp.
Module NH := FvNgxBridge.PCNginxHap.

Inductive pcmd := PWr (w : qwrite) | PNet (d : nat) | PRecv (d : nat) | PAcc | PB (k : hcmd).

Section Run.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.

  Import I.

  Definition pexec (x : (kst * nst) * hst) (k : pcmd) : option (pev (option nev) (option bev) * ((kst * nst) * hst)) :=
    let '((kk, n), y) := x in
    match k with
    | PWr w => if k_fclosed kk then None
               else Some (PL (Some (NWrite w)), ((K (k_fwd kk ++ [w]) (k_tail kk) false (k_net kk), n), y))
    | PNet d => if Nat.leb (k_net kk) d && Nat.leb d (length (cwire kk))
                then Some (PL None, ((K (k_fwd kk) (k_tail kk) (k_fclosed kk) d, n), y)) else None
    | PRecv d => if negb (n_closed n) && Nat.leb (length (n_in n)) d && Nat.leb d (k_net kk)
                 then Some (PL (Some (NDlv d)),
                   ((kk, Nn (n_in n ++ ReqLineStep.zs (firstn (d - length (n_in n)) (skipn (length (n_in n)) (cwire kk))))
                            (n_pos n) (n_reqs n) false (n_fq n) (n_out n)), y)) else None
    | PAcc => if n_closed n then None else
              match D.c_req early (cbuf n) with
              | D.CAcc q r c =>
                  let w := fwd_of hostv true part (D.areq q) in
                  Some (PS (Some (NFwd (D.areq q) c)) (Some (BRecv w)),
                        ((kk, Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) c
                                 (n_fq n ++ [q]) (n_out n ++ cwrite_k hostv (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n)))),
                         HS (h_ws y ++ [w]) (h_net y) (h_rcvd y) (h_buf y) (h_reqs y) (h_closed y) (h_gave y)))
              | _ => None
              end
    | PB (PCHap.CRecv _) => None
    | PB hk => match hexec y hk with Some (l, y') => Some (PR l, ((kk, n), y')) | None => None end
    end.

  Lemma pexec_sound x k p x' : pexec x k = Some (p, x') -> (forall w, k = PWr w -> qw_ok w) ->
    NH.ParNH early hostv part hfull x p x'.
  Proof.
    destruct x as [[kk n] y]. intros E Ok. unfold pexec in E.
    destruct k as [w|d|d| |hk].
    - destruct kk as [fw tl fc net]. cbn in E. destruct fc; [discriminate E|]. injection E as <- <-.
      apply ParL; [reflexivity|]. apply NC.NLWrite. exact (Ok w eq_refl).
    - destruct (Nat.leb (k_net kk) d) eqn:E1; destruct (Nat.leb d (length (cwire kk))) eqn:E2; cbn in E; try discriminate E.
      injection E as <- <-. apply Nat.leb_le in E1, E2. apply ParL; [exact I|]. apply NC.NLNet; assumption.
    - destruct (n_closed n) eqn:C; cbn in E; [discriminate E|].
      destruct (Nat.leb (length (n_in n)) d) eqn:E1; destruct (Nat.leb d (k_net kk)) eqn:E2; cbn in E; try discriminate E.
      injection E as <- <-. apply Nat.leb_le in E1, E2. apply ParL; [reflexivity|]. apply NC.NLRecv; assumption.
    - destruct (n_closed n) eqn:C; [discriminate E|].
      destruct (D.c_req early (cbuf n)) as [q r c| |] eqn:Er; try discriminate E. injection E as <- <-.
      apply ParS.
      + exists (fwd_of hostv true part (D.areq q)). split; reflexivity.
      + apply NC.NLAccept; assumption.
      + apply HRecv.
    - destruct hk as [w|d|d| |]; [discriminate E| | | |];
        destruct (hexec y _) as [[l y']|] eqn:Eh; try discriminate E; injection E as <- <-;
        (apply ParR; [|exact (hexec_sound hfull y _ l y' Eh)]);
        unfold hexec in Eh; cbn in Eh;
        repeat match type of Eh with
        | context [if ?b then _ else _] => destruct b; cbn in Eh
        | context [match hap_req ?z with _ => _ end] => destruct (hap_req z); cbn in Eh
        end; try discriminate Eh; injection Eh as <- _; reflexivity.
  Qed.

  Fixpoint prun (h : list (tr ((kst * nst) * hst) (pev (option nev) (option bev)))) x (ks : list pcmd) :=
    match ks with
    | [] => Some (h, x)
    | k :: ks' => match pexec x k with Some (p, x') => prun (h ++ [(x, p, x')]) x' ks' | None => None end
    end.

  Lemma prun_sound ks h x h' x' :
    HReach _ _ (NH.ParNHInit) (NH.ParNH early hostv part hfull) h x ->
    Forall (fun k => forall w, k = PWr w -> qw_ok w) ks -> prun h x ks = Some (h', x') ->
    HReach _ _ (NH.ParNHInit) (NH.ParNH early hostv part hfull) h' x'.
  Proof.
    revert h x. induction ks as [|k ks IH]; intros h x H Ok E; cbn in E; [injection E as <- <-; exact H|].
    inversion Ok as [|? ? Ok1 Oks]; subst.
    destruct (pexec x k) as [[p x1]|] eqn:Ek; [|discriminate E].
    exact (IH _ _ (HNext _ _ _ _ h x p x1 H (pexec_sound x k p x1 Ek Ok1)) Oks E).
  Qed.
End Run.

Definition never (_ _ : bytes) : bool := false.

Definition L1 : nat := length (qw_bytes w_post ++ qw_bytes w_close).

Definition pcmds_ex : list pcmd :=
  [PWr w_post; PWr w_close; PNet L1; PRecv L1; PAcc; PAcc].

Definition pinit : (I.kst * I.nst) * hst := ((I.ck I.cinit, I.cn I.cinit), hinit).

(** HAProxy's half, once nginx has forwarded: everything it received
    (96 bytes, the length of the two forwards). *)
Definition pcmds_b (n : nat) : list pcmd := [PB (CKern n); PB (CRcv n); PB CRead; PB CRead].

Definition prun_ex : option (list (tr ((I.kst * I.nst) * hst) (pev (option nev) (option bev))) * ((I.kst * I.nst) * hst)) :=
  prun never hostv_ex part_ex [] pinit (pcmds_ex ++ pcmds_b 96).

(** Unfold the run's name before anything else, so that checking a
    proof never evaluates the run outside [vm_compute]. *)
Strategy expand [prun_ex].

Lemma prun_ex_some : exists h x, prun_ex = Some (h, x).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

(** The checks, as one boolean the run is computed against. *)
Definition fwdable_b (q : D.creq) : bool :=
  ok_of hostv_ex (D.areq q) && Z.ltb (Z.of_nat (length (D.c_body q))) (10 ^ 64) && T.is_origin q.

Lemma fwdable_b_ok q : fwdable_b q = true -> I.Fwdable hostv_ex q.
Proof.
  unfold fwdable_b. rewrite !andb_true_iff, Z.ltb_lt. intros ((Ok & Lt) & Ho). split; [exact Ok|split; assumption].
Qed.

Definition check_res (o : option (list (tr ((I.kst * I.nst) * hst) (pev (option nev) (option bev))) * ((I.kst * I.nst) * hst))) : bool :=
  match o with
  | Some (_, x) =>
      forallb fwdable_b (I.n_reqs (snd (fst x))) && negb (h_gave (snd x)) &&
      Nat.eqb (length (I.n_reqs (snd (fst x)))) 2 && Nat.eqb (length (h_ws (snd x))) 2 &&
      Nat.eqb (length (h_reqs (snd x))) 2
  | None => false
  end.

Lemma check_ex_true : check_res prun_ex = true.
Proof. vm_compute. reflexivity. Qed.

Lemma run_reach hfull h x : prun_ex = Some (h, x) ->
  HReach _ _ NH.ParNHInit (NH.ParNH never hostv_ex part_ex hfull) h x.
Proof.
  intros E.
  assert (Ok : Forall (fun k => forall w, k = PWr w -> qw_ok w) (pcmds_ex ++ pcmds_b 96)).
  { pose proof qw_ok_ex as K. inversion K as [|? ? K1 K']; inversion K' as [|? ? K2 _].
    unfold pcmds_ex, pcmds_b. cbn [app].
    repeat (apply Forall_cons; [intros w Hw; first [discriminate Hw|injection Hw as <-; assumption]|]).
    apply Forall_nil. }
  unfold prun_ex in E.
  refine (prun_sound never hostv_ex part_ex hfull (pcmds_ex ++ pcmds_b 96) [] pinit h x _ Ok E).
  apply HInit. split; reflexivity.
Qed.

Theorem nginx_hap_witness hfull : exists h x,
  HReach _ _ NH.ParNHInit (NH.ParNH never hostv_ex part_ex hfull) h x /\
  NC.AllFwdableN hostv_ex (fst x) /\ h_gave (snd x) = false /\
  length (I.n_reqs (snd (fst x))) = 2 /\ length (h_ws (snd x)) = 2 /\ length (h_reqs (snd x)) = 2.
Proof.
  destruct prun_ex_some as (h & x & E). exists h, x.
  split; [exact (run_reach hfull h x E)|].
  pose proof check_ex_true as C. rewrite E in C. unfold check_res in C.
  rewrite !andb_true_iff, !Nat.eqb_eq, negb_true_iff, forallb_forall in C.
  destruct C as ((((Fa & Gv) & L1) & L2) & L3).
  split; [intros q Hq; exact (fwdable_b_ok q (Fa q Hq))|].
  repeat split; assumption.
Qed.

Theorem nginx_hap_witness_frozen hfull : exists h x,
  HReach _ _ NH.ParNHInit (NH.ParNH never hostv_ex part_ex hfull) h x /\ length (h_reqs (snd x)) = 2 /\
  FrozenAfterClose (proj obs NH.nh_obs (evs h)).
Proof.
  destruct (nginx_hap_witness hfull) as (h & x & H & Fa & Gv & _ & _ & L).
  exists h, x. split; [exact H|split; [exact L|]].
  apply (NH.nginx_hap_frozen never hostv_ex part_ex ltac:(vm_compute; discriminate) (fun b => app_nil_r b) hfull h x H Fa Gv).
Qed.
