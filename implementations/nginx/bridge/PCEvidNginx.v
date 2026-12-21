(** * PC32, PC36, PC39: the evidence an nginx implementation needs

    - [ngx_impl_profile]: an implementation with [PCEvid.Evidence]
      against nginx's connection model [PCNginxComp.CNStep], whose
      environment keeps every committed request [Fwdable]
      ([AllFwdableN] on the projected state), conforms to the
      front-end profile [NStep D.lim].
    - [nh_impl_profile]: two implementations, one with evidence against
      [CNStep] and one against [PCHap.HBStep hfull], side by side,
      conform to the chain profile; this is [PCEvid.evidence_par] and
      [PCNginxHap.nginx_hap_conforms].
    - PC32 [a1_reads]: the abstraction [a1] reads [k_fwd], [k_tail],
      [k_fclosed], the length of [n_in], [n_pos], [n_reqs], [n_closed];
      not [k_net], the bytes of [n_in], [n_fq] or [n_out].  A projection
      to [CNStep]'s state must still produce those, because [CNStep]
      reads them ([cbuf], [cwire]).
    - PC36 [CNStepG]: [CNStep] with [D.c_req early] replaced by a
      relation [g]; [cnstepg_graph]: with [graph (D.c_req early)] it is
      [CNStep]; [ngx_contract_profile]: every [g] contained in that
      graph conforms.

    The real nginx (the C event loop, [ngx_http_read_request_header],
    the buffer moves) is not instantiated: its [Evidence] is the list of
    open obligations in [docs/pc-evidence.tsv].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp HapFull PCHap PCEvid.
From FvNgxBridge Require ReqLineStep ImplDecide ImplTarget HeaderLowcase ImplConn PCNginxComp PCNginxHap.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Module I := FvNgxBridge.ImplConn.
Module NC := FvNgxBridge.PCNginxComp.
Module NH := FvNgxBridge.PCNginxHap.

Section EvNginx.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Import I.
  Abbreviation xn := (kst * nst)%type.

  (** ** PC32 *)
  Lemma a1_reads k n k' n' :
    k_fwd k' = k_fwd k -> k_tail k' = k_tail k -> k_fclosed k' = k_fclosed k ->
    length (n_in n') = length (n_in n) -> n_pos n' = n_pos n -> n_reqs n' = n_reqs n -> n_closed n' = n_closed n ->
    NC.a1 hostv part (k', n') = NC.a1 hostv part (k, n).
  Proof.
    intros E1 E2 E3 E4 E5 E6 E7. unfold NC.a1, alpha. cbn. rewrite E1, E2, E3, E4, E5, E6, E7. reflexivity.
  Qed.

  (** ** PC39 *)
  Section Impl.
    Variables (SI EI : Type) (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option (option nev)).
    Variables (pi : SI -> xn) (Inv Env : SI -> Prop).

    Theorem ngx_impl_profile :
      Evidence SI EI xn (option nev) InitI StepI lab NC.CNInit (NC.CNStep early hostv) pi Inv Env ->
      (forall i, Env i -> NC.AllFwdableN hostv (pi i)) ->
      ConformsOn SI EI st nev nev InitI StepI (obind EI (option nev) nev lab (fun l => l))
        SInit (NStep D.lim early hostv) (@Some nev) (fun _ i => Env i).
    Proof.
      intros Ev Hd. exact (evidence_to_profile SI EI xn (option nev) InitI StepI lab NC.CNInit (NC.CNStep early hostv)
        pi Inv Env st nev nev SInit (NStep D.lim early hostv) (fun l => l) (@Some nev) (NC.AllFwdableN hostv)
        Ev Hd (NC.nginx_comp_conforms early hostv part Hh Hp)).
    Qed.
  End Impl.

  (** ** PC36 *)
  Inductive CNStepG (g : list Z -> D.cout -> Prop) : xn -> option nev -> xn -> Prop :=
  | GWrite fw0 tl net n w : qw_ok w ->
      CNStepG g (K fw0 tl false net, n) (Some (NWrite w)) (K (fw0 ++ [w]) tl false net, n)
  | GAbort fw0 tl net n w j : qw_ok w -> j < length (qw_bytes w) ->
      CNStepG g (K fw0 tl false net, n) (Some (NAbort w j)) (K fw0 (firstn j (qw_bytes w)) true net, n)
  | GNet k n d : k_net k <= d -> d <= length (cwire k) ->
      CNStepG g (k, n) None (K (k_fwd k) (k_tail k) (k_fclosed k) d, n)
  | GRecv k n d : n_closed n = false -> length (n_in n) <= d -> d <= k_net k ->
      CNStepG g (k, n) (Some (NDlv d))
        (k, Nn (n_in n ++ ReqLineStep.zs (firstn (d - length (n_in n)) (skipn (length (n_in n)) (cwire k))))
               (n_pos n) (n_reqs n) false (n_fq n) (n_out n))
  | GAccept k n q r c : n_closed n = false -> g (cbuf n) (D.CAcc q r c) ->
      CNStepG g (k, n) (Some (NFwd (D.areq q) c))
        (k, Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) c
               (n_fq n ++ [q]) (n_out n ++ cwrite_k hostv (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n))))
  | GReject k n : n_closed n = false -> g (cbuf n) D.CRej ->
      CNStepG g (k, n) (Some (NMid true)) (k, Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n))
  | GClose k n :
      CNStepG g (k, n) (Some NClose) (k, Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n)).

  Lemma cnstepg_mono (g g' : list Z -> D.cout -> Prop) : (forall x y, g x y -> g' x y) ->
    forall s e s', CNStepG g s e s' -> CNStepG g' s e s'.
  Proof. intros W s e s' St. destruct St; econstructor; eauto. Qed.

  Theorem cnstepg_graph x l x' : CNStepG (graph (list Z) D.cout (D.c_req early)) x l x' <-> NC.CNStep early hostv x l x'.
  Proof.
    unfold graph. split; intros St; destruct St.
    - apply NC.NLWrite; assumption.
    - apply NC.NLAbort; assumption.
    - apply NC.NLNet; assumption.
    - apply NC.NLRecv; assumption.
    - apply NC.NLAccept; [assumption|symmetry; assumption].
    - apply NC.NLReject; [assumption|symmetry; assumption].
    - apply NC.NLClose.
    - apply GWrite; assumption.
    - apply GAbort; assumption.
    - apply GNet; assumption.
    - apply GRecv; assumption.
    - apply GAccept; [assumption|symmetry; assumption].
    - apply GReject; [assumption|symmetry; assumption].
    - apply GClose.
  Qed.

  Lemma ngx_id_evidence :
    Evidence xn (option nev) xn (option nev) NC.CNInit (CNStepG (graph (list Z) D.cout (D.c_req early))) (@Some (option nev))
      NC.CNInit (NC.CNStep early hostv) (fun x => x) (fun _ => True) (NC.AllFwdableN hostv).
  Proof.
    split.
    - intros x Ix. split; [exact Ix|exact Logic.I].
    - intros i e i' _ _ _ L. discriminate L.
    - intros i e i' v _ St _ L. injection L as <-. split; [apply cnstepg_graph; exact St|exact Logic.I].
    - intros i e i' St. apply (NC.allfwdablen_back early hostv i e i'). apply cnstepg_graph. exact St.
  Qed.

  Theorem ngx_contract_profile (g : list Z -> D.cout -> Prop) : (forall x y, g x y -> y = D.c_req early x) ->
    ConformsOn xn (option nev) st nev nev NC.CNInit (CNStepG g)
      (obind (option nev) (option nev) nev (@Some (option nev)) (fun l => l))
      SInit (NStep D.lim early hostv) (@Some nev) (fun _ x => NC.AllFwdableN hostv x).
  Proof.
    intros Hg. apply (ngx_impl_profile xn (option nev) NC.CNInit (CNStepG g) (@Some (option nev)) (fun x => x) (fun _ => True)).
    - exact (evidence_contract xn (option nev) xn (option nev) (list Z) D.cout NC.CNInit CNStepG (@Some (option nev))
        NC.CNInit (NC.CNStep early hostv) (fun x => x) (fun _ => True) (NC.AllFwdableN hostv) cnstepg_mono g (D.c_req early) Hg
        ngx_id_evidence).
    - intros i Di. exact Di.
  Qed.

  (** ** PC39: nginx and HAProxy implementations side by side *)
  Section Pair.
    Variable hfull : bytes -> bool.
    Variables (SI1 EI1 : Type) (InitI1 : SI1 -> Prop) (StepI1 : SI1 -> EI1 -> SI1 -> Prop) (lab1 : EI1 -> option (option nev)).
    Variables (pi1 : SI1 -> xn) (Inv1 Env1 : SI1 -> Prop).
    Variables (SI2 EI2 : Type) (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop) (lab2 : EI2 -> option (option bev)).
    Variables (pi2 : SI2 -> hst) (Inv2 Env2 : SI2 -> Prop).

    Abbreviation noutN := (nout hostv true part).
    Abbreviation AN := (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutN)).
    Abbreviation AH := (AloneCB (option bev) bev (fun l => l) (PAlone2 bev qwrite bin)).
    Abbreviation SNH := (SyncC (option nev) nev (option bev) (fun l => l) (SyncACB nev (option bev) bev (fun l => l) (PSync nev bev qwrite noutN bin))).

    Definition ParImpl : SI1 * SI2 -> pev EI1 EI2 -> SI1 * SI2 -> Prop :=
      Par SI1 EI1 SI2 EI2 StepI1 StepI2 (AloneI1 EI1 (option nev) lab1 AN) (AloneI2 EI2 (option bev) lab2 AH)
        (SyncI EI1 (option nev) EI2 (option bev) lab1 lab2 SNH).

    Definition nh_impl_obs : pev EI1 EI2 -> option obs :=
      obind (pev EI1 EI2) (pev (option nev) (option bev)) obs (lab_par EI1 (option nev) EI2 (option bev) lab1 lab2) NH.nh_obs.

    Theorem nh_impl_profile :
      Evidence SI1 EI1 xn (option nev) InitI1 StepI1 lab1 NC.CNInit (NC.CNStep early hostv) pi1 Inv1 Env1 ->
      Evidence SI2 EI2 hst (option bev) InitI2 StepI2 lab2 HInitP (HBStep hfull) pi2 Inv2 Env2 ->
      (forall i, Env1 i -> NC.AllFwdableN hostv (pi1 i)) ->
      (forall i, Env2 i -> h_gave (pi2 i) = false) ->
      ConformsOn (SI1 * SI2) (pev EI1 EI2) jst obs obs (ParInit SI1 SI2 InitI1 InitI2) ParImpl nh_impl_obs
        JInit (JStepL D.lim early hostv true part hap_full_mr) (@Some obs)
        (fun _ x => Env1 (fst x) /\ Env2 (snd x)).
    Proof.
      intros E1 E2 D1 D2.
      pose proof (evidence_par SI1 EI1 xn (option nev) SI2 EI2 hst (option bev) InitI1 StepI1 lab1 NC.CNInit (NC.CNStep early hostv)
        pi1 Inv1 Env1 InitI2 StepI2 lab2 HInitP (HBStep hfull) pi2 Inv2 Env2 AN AH SNH E1 E2) as Ev.
      exact (evidence_to_profile _ _ _ _ _ _ _ _ _ _ _ _ jst obs obs JInit (JStepL D.lim early hostv true part hap_full_mr)
        NH.nh_obs (@Some obs) (fun x => NC.AllFwdableN hostv (fst x) /\ h_gave (snd x) = false) Ev
        (fun x Ex => conj (D1 _ (proj1 Ex)) (D2 _ (proj2 Ex)))
        (NH.nginx_hap_conforms early hostv part Hh Hp hfull)).
    Qed.
  End Pair.
End EvNginx.
