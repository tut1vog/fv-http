(** * PES-IV-B-FINAL (PES144): the PES guarantees on one joint run of
    nginx's implementation model and the RFC reference back end

    [P3NgxRfc.joint_witness] (P3-144) is a run of [PCNgxConn.IStep] next
    to the reference back end [BStep (spec_full_mr strict)], built from
    the main line's two-request run: two client writes, two deliveries
    to nginx, and twice a forward, a hop-2 delivery and a back-end
    commit.  [pes144]: on that same run,

    - the final nginx state is in nginx's environment [PCNgxConn.Env];
    - the PES observation of its chain trace ([PESChain.pesh]) has two
      inputs (the two forwards) and two outputs (the two commits);
    - both forwards meet the acceptance condition [PESChainInst.KA_s]
      (computed by [ka_b]; a property of the reference parser,
      PES-F13);
    - the observation satisfies [GuarE] for nginx's forward writer and
      [CausalE], by [PESNgxChain.pes143].

    The premises of [pes143] are met as follows: the local contracts are
    the main line's function-model contracts [PCNgxDecide.lc_graph], the
    back end's [Evidence] is the reflexive fact [P3NgxRfc.bref_evidence]
    (a model fact, not evidence about a back-end product).  Nothing here
    runs nginx or a server.  Model only.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid P3Core P3Compose P3ADec P3Ord P3PC P3Chain.
From FvHttp Require RelayClose ChainRun InstH1 NgxReq PESSys PESChain PESChainInst.
From FvNgxBridge Require ImplDecide ImplConn PCNginxComp PCNgxDecide PCNgxConn PCNgxConnRun P3NgxChain P3NgxRfc PESNgxChain.
Import ListNotations.

Local Abbreviation hv := ChainRun.hostv_ex.
Local Abbreviation pt := ChainRun.part_ex.
Local Abbreviation tw := (fun h : list (tr (PCNgxConn.ist * st) (pev PCNgxConn.iev bev)) => INVEvent.proj obs P3NgxRfc.obsW (evs h)).

Definition pes_check : bool :=
  match P3NgxRfc.prun_ex with
  | Some (h, _) =>
      let t := PESChain.pesh (tw h) in
      Nat.eqb (length (ins t)) 2 && Nat.eqb (length (outs t)) 2 &&
      forallb (fun q => PESChainInst.ka_b (PESChain.fwdf hv true pt q)) (ins t)
  | None => false
  end.

Lemma pes_check_ok : pes_check = true.
Proof. vm_compute. reflexivity. Qed.

Theorem pes144 : exists h x, P3NgxRfc.prun_ex = Some (h, x) /\
  HReach _ _ P3NgxRfc.InitW P3NgxRfc.ParW h x /\ PCNgxConn.Env hv (fst x) /\
  length (ins (PESChain.pesh (tw h))) = 2 /\ length (outs (PESChain.pesh (tw h))) = 2 /\
  Forall (fun q => PESChainInst.KA_s (PESChain.fwdf hv true pt q)) (ins (PESChain.pesh (tw h))) /\
  PESSys.GuarE (PESChain.Wc hv true pt) (PESChain.pesh (tw h)) /\ PESSys.CausalE (PESChain.pesh (tw h)).
Proof.
  destruct P3NgxRfc.joint_witness as (h & x & Ep & H & Ev & _ & _).
  pose proof pes_check_ok as C. unfold pes_check in C. rewrite Ep in C.
  rewrite !andb_true_iff, !Nat.eqb_eq, forallb_forall in C. destruct C as ((Li & Lo) & Ka).
  assert (K : Forall (fun q => PESChainInst.KA_s (PESChain.fwdf hv true pt q)) (ins (PESChain.pesh (tw h)))).
  { apply Forall_forall. intros q Hq. exact (PESChainInst.ka_b_ok _ (Ka q Hq)). }
  exists h, x. split; [exact Ep|]. split; [exact H|]. split; [exact Ev|]. split; [exact Li|]. split; [exact Lo|].
  split; [exact K|].
  refine (PESNgxChain.pes143 RelayClose.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
            (fun _ => false) hv pt _ (fun b => app_nil_r b) PCNgxDecide.lc_graph strict st bev SInit (BStep (InstH1.spec_full_mr strict))
            (@Some bev) (fun s => s) (fun _ => True) (fun _ => True) (P3NgxRfc.bref_evidence _) h x H Ev I K).
  unfold ChainRun.hostv_ex. cbn. discriminate.
Qed.
