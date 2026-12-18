(** * IR07: the chain security of [ChainSecure] for nginx as it runs

    [ChainSecure.h1_chain_secure] proves [ChainSecure1] (one stream per
    back-end commit, origin, boundary, lifecycle, commit accepted) for
    every reachable state of the model [JReach].  [ImplConn.creach_jreach]
    maps every reachable state of the implementation-level connection to
    a reachable model state.  Composed:

    - [impl_chain_secure]: for every reachable implementation state in
      which every committed request passes the forwarding premise
      ([Fwdable]), [ChainSecure1] holds of its abstraction, and the bytes
      nginx's C writer put upstream are the [qw_bytes_sp] carrier of the
      model's writes;
    - [impl_no_smuggle], [impl_boundary], [impl_lifecycle]: the same
      conclusions read back on the implementation's own fields -- the
      back end's i-th request is the image of the client's i-th write;
      while open, the back end stands at the end of the bytes of the
      [|got|]-th request nginx wrote; the back end committed no more
      requests than nginx forwarded, nginx forwarded no more than it
      committed;
    - [impl_sat]: a concrete run (one client POST, nginx reads it in one
      [recv()], forwards it, the back end reads it) meets every premise,
      with the decision and the writer evaluated on the C side, so the
      theorem is not vacuous. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec SpRun CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace ChainSecure
  XSpec InstH1 SpFull ClosePolicy ChainRun ScopeCompose.
From FvNgxBridge Require ReqLineStep ImplDecide ImplTarget ImplConn HeaderLowcase.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.

Section Secure.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (q : Profile).
  Variable O : Type.
  Variables (orgsB orgsF : nat -> O).
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Abbreviation CReachI := (I.CReach early hostv (spec_full_mr q)).
  Abbreviation alpha := (I.alpha hostv part).

  Definition AllFwdable (c : I.cst) : Prop := forall r, In r (I.n_reqs (I.cn c)) -> I.Fwdable hostv r.

  Theorem impl_chain_secure c : CReachI c -> AllFwdable c ->
    ChainSecure1 D.lim early hostv true part q O orgsB orgsF (alpha c) /\
    D.bs (I.n_out (I.cn c)) = flat_map qw_bytes_sp (map (I.fw hostv part) (I.n_fq (I.cn c))).
  Proof.
    intros R Fa. destruct (I.creach_jreach early hostv part (spec_full_mr q) Hh Hp c R Fa) as [Inv J].
    split; [exact (h1_chain_secure D.lim early hostv true part q O orgsB orgsF _ J)|].
    destruct Inv as (_ & _ & _ & _ & Ho). rewrite Ho. apply D.bs_zs.
  Qed.

  (** No smuggling, on the implementation's fields: the back end's i-th
      request is related by [R_chain] to the client's i-th write. *)
  Corollary impl_no_smuggle c : CReachI c -> AllFwdable c ->
    forall i a, nth_error (I.u_got (I.cu c)) i = Some a ->
      exists w, nth_error (I.k_fwd (I.ck c)) i = Some w /\ R_chain req_sim hostv a (qw_full w).
  Proof.
    intros R Fa i a E. destruct (impl_chain_secure c R Fa) as [((X & _) & _) _].
    destruct (X i a E) as (u & r1 & Eu & Fr & Rr).
    assert (Li : i < length (I.u_got (I.cu c))) by (apply nth_error_Some; congruence).
    cbn [I.alpha j2 s_got] in Eu. rewrite nth_error_seq in Eu.
    destruct (Nat.ltb_spec i (length (I.u_got (I.cu c)))); [|lia]. injection Eu as <-.
    unfold front_h1 in Fr. cbn [I.alpha j1 s_fwd] in Fr. rewrite nth_error_map in Fr.
    destruct (nth_error (I.k_fwd (I.ck c)) i) as [w|]; [|discriminate]. injection Fr as <-.
    exists w. auto.
  Qed.

  (** While the back end keeps the connection open it stands at the end
      of the bytes of the first [|got|] requests nginx wrote. *)
  Corollary impl_boundary c : CReachI c -> AllFwdable c -> I.u_bclosed (I.cu c) = false ->
    I.u_pos (I.cu c) =
    length (flat_map qw_bytes_sp (firstn (length (I.u_got (I.cu c))) (map (I.fw hostv part) (I.n_fq (I.cn c))))).
  Proof.
    intros R Fa B. destruct (impl_chain_secure c R Fa) as [(_ & _ & Bd & _) _]. exact (Bd B).
  Qed.

  Corollary impl_lifecycle c : CReachI c -> AllFwdable c ->
    length (I.u_got (I.cu c)) <= length (I.n_fq (I.cn c)) /\ length (I.n_fq (I.cn c)) <= length (I.n_reqs (I.cn c)).
  Proof.
    intros R Fa. destruct (impl_chain_secure c R Fa) as [(_ & _ & _ & L & _) _].
    destruct L as (L1 & L2 & _). cbn [I.alpha j1 j2 s_got s_fwd] in L1, L2. idtac.
    rewrite ?length_map in L1; rewrite ?length_map in L2. split; lia.
  Qed.
End Secure.

(** ** A run that meets every premise *)

Section Witness.
  Abbreviation never := ClosePolicy.never.
  Abbreviation hv := ChainRun.hostv_ex.
  Abbreviation pt := ChainRun.part_ex.
  Abbreviation mr := (spec_full_mr strict).

  Definition k1 : I.kst := I.K [w_post] [] false 0.
  Definition dl : nat := length (qw_bytes w_post).
  Definition k2 : I.kst := I.K [w_post] [] false dl.
  Definition n0 : I.nst := I.Nn [] 0 [] false [] [].
  Definition u0 : I.ust := I.U 0 [] 0 false.
  Definition inb : list Z := [] ++ ReqLineStep.zs (firstn (dl - 0) (skipn 0 (I.cwire k2))).
  Definition n3 : I.nst := I.Nn inb 0 [] false [] [].

  Definition dec3 : D.cout := D.c_req never (I.cbuf n3).
  Definition acc_q (o : D.cout) : D.creq := match o with D.CAcc q _ _ => q | _ => D.CReq [] [] 0 [] [] end.
  Definition acc_r (o : D.cout) : list Z := match o with D.CAcc _ r _ => r | _ => [] end.
  Definition acc_c (o : D.cout) : bool := match o with D.CAcc _ _ c => c | _ => true end.
  Definition q4 := acc_q dec3.
  Definition r4 := acc_r dec3.
  Definition c4 := acc_c dec3.
  Definition n4 : I.nst :=
    I.Nn (I.n_in n3) (I.n_pos n3 + (length (I.cbuf n3) - length r4)) (I.n_reqs n3 ++ [q4]) c4
      (I.n_fq n3 ++ [q4]) (I.n_out n3 ++ I.cwrite_k hv (ImplTarget.set_t q4 (ImplTarget.c_uri (I.cbuf n3))) (HeaderLowcase.c_keys (I.cbuf n3))).
  Definition dl2 : nat := length (I.n_out n4).
  Definition u5 : I.ust := I.U dl2 [] 0 false.
  Definition rd5 := mr (I.cavail2 n4 u5).
  Definition a5 : request := match rd5 with MAcc a _ _ => a | _ => mkRequest [] [] (0, 0) [] [] [] end.
  Definition r5 : bytes := match rd5 with MAcc _ r _ => r | _ => [] end.
  Definition c5 : bool := match rd5 with MAcc _ _ c => c | _ => true end.
  Definition u6 : I.ust :=
    I.U (I.u_dlv u5) (I.u_got u5 ++ [a5]) (I.u_pos u5 + (length (I.cavail2 n4 u5) - length r5)) c5.

  Definition final : I.cst := I.C k2 n4 u6.

  Lemma dec3_eq : D.c_req never (I.cbuf n3) = D.CAcc q4 r4 c4.
  Proof. vm_compute. reflexivity. Qed.

  Lemma rd5_eq : mr (I.cavail2 n4 u5) = MAcc a5 r5 c5.
  Proof. vm_compute. reflexivity. Qed.

  Lemma final_reach : I.CReach never hv mr final.
  Proof.
    assert (Ok : qw_ok w_post) by (pose proof qw_ok_ex as K; inversion K; assumption).
    assert (R1 : I.CReach never hv mr (I.C k1 n0 u0))
      by (eapply I.CRStep; [apply I.CRInit|exact (I.CWrite never hv mr [] [] 0 n0 u0 w_post Ok)]).
    assert (R2 : I.CReach never hv mr (I.C k2 n0 u0)).
    { eapply I.CRStep; [exact R1|]. apply (I.CNet never hv mr k1 n0 u0 dl); cbn; [lia|].
      apply Nat.leb_le. vm_compute. reflexivity. }
    assert (R3 : I.CReach never hv mr (I.C k2 n3 u0)).
    { eapply I.CRStep; [exact R2|]. apply (I.CRecv never hv mr k2 n0 u0 dl); cbn; [reflexivity|lia|lia]. }
    assert (R4 : I.CReach never hv mr (I.C k2 n4 u0)).
    { unfold n4. refine (I.CRStep _ _ _ _ _ R3 _). refine (I.CAccept never hv mr k2 n3 u0 q4 r4 c4 _ _).
      - reflexivity.
      - exact dec3_eq. }
    assert (R5 : I.CReach never hv mr (I.C k2 n4 u5)).
    { eapply I.CRStep; [exact R4|]. apply (I.CUDeliver never hv mr k2 n4 u0 dl2); cbn; [lia|unfold dl2; lia]. }
    eapply I.CRStep; [exact R5|]. exact (I.CURead never hv mr k2 n4 u5 a5 r5 c5 eq_refl rd5_eq).
  Qed.

  Lemma final_fwdable : AllFwdable hv final.
  Proof.
    intros r [<-|[]]. split; [|split]; vm_compute; reflexivity.
  Qed.

  #[local] Opaque dec3 rd5 q4 r4 c4 a5 r5 c5.

  Lemma final_nontrivial :
    I.n_fq (I.cn final) <> [] /\ I.u_got (I.cu final) <> [] /\ I.n_reqs (I.cn final) <> [].
  Proof. cbn. repeat split; discriminate. Qed.

  Theorem impl_sat :
    exists c, I.CReach never hv mr c /\ AllFwdable hv c /\
      I.n_fq (I.cn c) <> [] /\ I.u_got (I.cu c) <> [] /\
      ChainSecure1 D.lim never hv true pt strict nat id id (I.alpha hv pt c).
  Proof.
    exists final. split; [exact final_reach|]. split; [exact final_fwdable|].
    split; [exact (proj1 final_nontrivial)|]. split; [exact (proj1 (proj2 final_nontrivial))|].
    refine (proj1 (impl_chain_secure never hv pt strict nat id id _ _ final final_reach final_fwdable)).
    - discriminate.
    - intros b. apply app_nil_r.
  Qed.
End Witness.
