(** * P3-IV-B-FINAL (P3-142 to P3-144): nginx's implementation model with the RFC reference back end

    [P3NgxChain.conn_backend_conforms] takes the back end's [Evidence] as
    a premise.  Here the back end is the reference back-end profile
    [PCComp.BStep mr2] itself, with the RFC reader
    [InstH1.spec_full_mr strict] (the back end of [ChainRun] and of
    [PESChainInst]).

    - P3-142 [bref_evidence]: the reference back end has [Evidence]
      against itself (identity projection, trivial invariant and
      environment).  This is a reflexive model fact, not evidence about
      any back-end product.
    - P3-143 [ngx_rfc_conforms], [ngx_rfc_p3]: [PCNgxConn.IStep] next to
      the RFC reference back end conforms to the joint profile
      [PCChain.JStepL] on nginx's own environment [PCNgxConn.Env]
      (the back end adds no condition); its P3 reading.  The premises
      are nginx's: the local contracts [L], [hostv <> []], [part].
    - P3-144 [pexec], [prun], [prun_sound], [pcmds_ex], [joint_witness]:
      one run of that composition, built from the main line's
      two-request run ([PCNgxConnRun.icmds_ex]): after each forward the
      back end receives the forwarded bytes, they are delivered and the
      back end reads.  The run is reachable, its final nginx state is in
      [Env], the back end commits two requests, and its chain
      observation is computed ([ctag]): two client writes, two
      deliveries to nginx, and twice a forward, a hop-2 delivery and a
      back-end commit.  [joint_witness_chain]: with the function-model
      contracts of [PCNgxDecide] the observation is a [JStepL] trace,
      by [ngx_rfc_conforms].

    The run is a term of the model evaluated by [vm_compute]; nothing
    here runs nginx or a server.  The edge from nginx's C code to
    [IStep] is the main line's manual source audit.  Model only.  No
    axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid P3Core P3Compose P3ADec P3Ord P3PC P3Chain.
From FvHttp Require RelayClose ChainRun InstH1 NgxReq.
From NginxFV Require SpecRequestLine SpecPrhHeader SpecChunked.
From FvNgxBridge Require ImplDecide ImplConn PCNginxComp PCNgxDecide PCNgxConn PCNgxConnRun P3PCNgx P3NgxChain.
Import ListNotations.

(** ** P3-142: the reference back end, against itself *)
Theorem bref_evidence mr2 :
  Evidence st bev st bev SInit (BStep mr2) (@Some bev) SInit (BStep mr2) (fun s => s) (fun _ => True) (fun _ => True).
Proof.
  split.
  - intros i Ii. split; [exact Ii|exact I].
  - intros i e i' _ _ _ Lb. discriminate Lb.
  - intros i e i' v _ St _ Lb. injection Lb as <-. split; [exact St|exact I].
  - intros i e i' _ _. exact I.
Qed.

Abbreviation mrR := (InstH1.spec_full_mr strict).

(** ** P3-143 *)
Section Rfc.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> SpecRequestLine.st -> bool -> Prop.
  Variable HandR : list field -> option NgxReq.nix -> Prop.
  Variable PrhR : SpecPrhHeader.prh_in -> SpecPrhHeader.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> NgxReq.nix -> bool -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.
  Hypothesis L : PCNgxDecide.LocalContracts HostR HandR PrhR TgtR CloseR.

  Abbreviation IStepM := (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv).
  Abbreviation noutN := (nout hostv true part).
  Abbreviation AN := (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutN)).
  Abbreviation SN := (SyncC (option nev) nev bev (fun l => l) (SyncACB nev bev bev (@Some bev) (PSync nev bev qwrite noutN bin))).
  Abbreviation AB := (AloneCB bev bev (@Some bev) (PAlone2 bev qwrite bin)).
  Abbreviation ParR := (Par PCNgxConn.ist PCNgxConn.iev st bev IStepM (BStep mrR)
    (AloneI1 PCNgxConn.iev (option nev) PCNgxConn.lab AN) (AloneI2 bev bev (@Some bev) AB)
    (SyncI PCNgxConn.iev (option nev) bev bev PCNgxConn.lab (@Some bev) SN)).
  Abbreviation obsR := (obind (pev PCNgxConn.iev bev) (pev (option nev) bev) obs
    (lab_par PCNgxConn.iev (option nev) bev bev PCNgxConn.lab (@Some bev)) (PCNginxComp.nb_obs bev (@Some bev))).

  Theorem ngx_rfc_conforms :
    ConformsOn (PCNgxConn.ist * st) (pev PCNgxConn.iev bev) jst obs obs (ParInit PCNgxConn.ist st PCNgxConn.IInit SInit) ParR obsR
      JInit (JStepL ImplDecide.lim early hostv true part mrR) (@Some obs) (fun _ x => PCNgxConn.Env hostv (fst x) /\ True).
  Proof.
    exact (P3NgxChain.conn_backend_conforms early HostR HandR PrhR TgtR CloseR full hostv part Hh Hp L mrR
      st bev SInit (BStep mrR) (@Some bev) (fun s => s) (fun _ => True) (fun _ => True) (bref_evidence mrR)).
  Qed.

  Theorem ngx_rfc_p3 :
    OObsLeOn (lsp (ParInit PCNgxConn.ist st PCNgxConn.IInit SInit) ParR obsR jio) (JProf ImplDecide.lim early hostv true part mrR)
      (fun x => PCNgxConn.Env hostv (fst x) /\ True).
  Proof.
    exact (P3NgxChain.conn_backend_p3 early HostR HandR PrhR TgtR CloseR full hostv part Hh Hp L mrR
      st bev SInit (BStep mrR) (@Some bev) (fun s => s) (fun _ => True) (fun _ => True) (bref_evidence mrR)).
  Qed.
End Rfc.

(** ** P3-144: one run of the composition *)
Abbreviation hv := ChainRun.hostv_ex.
Abbreviation pt := ChainRun.part_ex.
Abbreviation StepW := (PCNgxConn.IStep RelayClose.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt
  PCNgxDecide.gClose (fun _ => false) hv).
Abbreviation sf2 := (ChainRun.step_fn byte qwrite request qw_bytes_sp mrR).
Abbreviation noutW := (nout hv true pt).
Abbreviation ParW := (Par PCNgxConn.ist PCNgxConn.iev st bev StepW (BStep mrR)
  (AloneI1 PCNgxConn.iev (option nev) PCNgxConn.lab (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutW)))
  (AloneI2 bev bev (@Some bev) (AloneCB bev bev (@Some bev) (PAlone2 bev qwrite bin)))
  (SyncI PCNgxConn.iev (option nev) bev bev PCNgxConn.lab (@Some bev)
    (SyncC (option nev) nev bev (fun l => l) (SyncACB nev bev bev (@Some bev) (PSync nev bev qwrite noutW bin))))).
Abbreviation obsW := (obind (pev PCNgxConn.iev bev) (pev (option nev) bev) obs
  (lab_par PCNgxConn.iev (option nev) bev bev PCNgxConn.lab (@Some bev)) (PCNginxComp.nb_obs bev (@Some bev))).
Abbreviation InitW := (ParInit PCNgxConn.ist st PCNgxConn.IInit SInit).

(** An nginx command; the back end delivering everything written to it;
    the back end reading. *)
Inductive pcmd := PNg (k : PCNgxConnRun.icmd) | PDlvAll | PRead.

Definition pexec (x : PCNgxConn.ist * st) (k : pcmd) : option (pev PCNgxConn.iev bev * (PCNgxConn.ist * st)) :=
  match k with
  | PNg c =>
      match PCNgxConnRun.iexec RelayClose.never hv (fst x) c with
      | Some (e, x1) =>
          match e with
          | PCNgxConn.EAcc q cl =>
              if ok_of hv (ImplDecide.areq q) then
                match sf2 (snd x) (EWrite qwrite (fwd_of hv true pt (ImplDecide.areq q))) with
                | Some s2 => Some (PS e (BRecv (fwd_of hv true pt (ImplDecide.areq q))), (x1, s2))
                | None => None
                end
              else None
          | _ => Some (PL e, (x1, snd x))
          end
      | None => None
      end
  | PDlvAll =>
      match sf2 (snd x) (EDeliver qwrite (length (wire _ _ _ qw_bytes_sp (snd x)))) with
      | Some s2 => Some (PR (BDlv (length (wire _ _ _ qw_bytes_sp (snd x)))), (fst x, s2))
      | None => None
      end
  | PRead =>
      match sf2 (snd x) (ERead qwrite) with
      | Some s2 => Some (PR (BRead (s_got _ _ _ s2) (s_bclosed _ _ _ s2)), (fst x, s2))
      | None => None
      end
  end.

Lemma pt_ok : forall b, concat (pt b) = b.
Proof. intros b. apply app_nil_r. Qed.

Definition pok (k : pcmd) : Prop := forall w, k = PNg (PCNgxConnRun.CWr w) -> qw_ok w.

Lemma pexec_sound x k p x' : pexec x k = Some (p, x') -> pok k -> ParW x p x'.
Proof.
  destruct x as [x1 x2]. intros E Ok. destruct k as [c| |]; cbn [pexec fst snd] in E.
  - destruct (PCNgxConnRun.iexec RelayClose.never hv x1 c) as [[e x1']|] eqn:Ei; [|discriminate E].
    assert (St : StepW x1 e x1').
    { apply (PCNgxConnRun.iexec_sound RelayClose.never hv x1 c e x1' Ei). intros w Hw. apply Ok. rewrite Hw. reflexivity. }
    destruct e; try (injection E as <- <-; apply ParL; [cbv [AloneI1 AloneC PAlone1 PCNgxConn.lab nout]; first [exact I|reflexivity]|exact St]).
    destruct (ok_of hv (ImplDecide.areq q)) eqn:O; [|discriminate E].
    destruct (sf2 x2 _) as [s2|] eqn:E2; [|discriminate E]. injection E as <- <-.
    apply ParS; [|exact St|].
    + cbv [SyncI SyncC SyncACB PSync PCNgxConn.lab nout bin]. eexists. split; reflexivity.
    + apply BSRecv. exact (ChainRun.step_fn_sound _ _ _ _ qw_ok _ _ (EWrite qwrite (fwd_of hv true pt (ImplDecide.areq q))) _ (fwd_of_ok hv true pt _ pt_ok O) E2).
  - destruct (sf2 x2 _) as [s2|] eqn:E2; [|discriminate E]. injection E as <- <-.
    apply ParR; [cbv [AloneI2 AloneCB AloneCR PAlone2 bin]; reflexivity|].
    apply BSDlv. exact (ChainRun.step_fn_sound _ _ _ _ qw_ok _ _ (EDeliver qwrite _) _ I E2).
  - destruct (sf2 x2 _) as [s2|] eqn:E2; [|discriminate E]. injection E as <- <-.
    apply ParR; [cbv [AloneI2 AloneCB AloneCR PAlone2 bin]; reflexivity|].
    apply BSRead. exact (ChainRun.step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E2).
Qed.

Fixpoint prun (h : list (tr (PCNgxConn.ist * st) (pev PCNgxConn.iev bev))) x (ks : list pcmd) :=
  match ks with
  | [] => Some (h, x)
  | k :: ks' => match pexec x k with Some (p, x') => prun (h ++ [(x, p, x')]) x' ks' | None => None end
  end.

Lemma prun_sound ks h x h' x' : HReach _ _ InitW ParW h x -> Forall pok ks -> prun h x ks = Some (h', x') ->
  HReach _ _ InitW ParW h' x'.
Proof.
  revert h x. induction ks as [|k ks IH]; intros h x H Ok E; cbn in E; [injection E as <- <-; exact H|].
  inversion Ok as [|? ? Ok1 Oks]; subst.
  destruct (pexec x k) as [[p x1]|] eqn:Ek; [|discriminate E].
  exact (IH _ _ (HNext _ _ _ _ h x p x1 H (pexec_sound x k p x1 Ek Ok1)) Oks E).
Qed.

(** The main line's two requests, with the back end after each forward. *)
Definition pcmds_ex : list pcmd :=
  map PNg (firstn 13 PCNgxConnRun.icmds_ex) ++ [PDlvAll; PRead] ++ map PNg (skipn 13 PCNgxConnRun.icmds_ex) ++ [PDlvAll; PRead].

Definition pinit : PCNgxConn.ist * st := (PCNgxConnRun.iinit, init byte qwrite request).

Definition prun_ex := prun [] pinit pcmds_ex.

Definition ctag (o : obs) : nat :=
  match o with
  | OWrite _ => 1 | OAbort _ _ => 2 | ODlv1 _ => 3 | OFwd _ _ => 4 | OStop _ => 5 | OMid1 _ => 6 | OClose1 => 7
  | ODlv2 _ => 8 | ORead2 _ _ => 9 | OClose2 => 10
  end.

Definition ctags_ex : list nat := [1; 1; 3; 3; 4; 8; 9; 4; 8; 9]%nat.

Definition pcheck (o : option (list (tr (PCNgxConn.ist * st) (pev PCNgxConn.iev bev)) * (PCNgxConn.ist * st))) : bool :=
  match o with
  | Some (h, x) =>
      forallb PCNgxConnRun.fwdable_b (ImplConn.n_reqs (PCNgxConn.i_n (fst x))) &&
      Z.leb (Z.of_nat (length (ImplConn.n_in (PCNgxConn.i_n (fst x))))) (SpecChunked.MAXOFF - 9) &&
      Nat.eqb (length (s_got _ _ _ (snd x))) 2 &&
      PCNgxConnRun.neqb (map ctag (proj obs obsW (evs h))) ctags_ex
  | None => false
  end.

Lemma prun_ex_some : exists h x, prun_ex = Some (h, x).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Lemma pcheck_ex : pcheck prun_ex = true.
Proof. vm_compute. reflexivity. Qed.

Lemma pcmds_ok : Forall pok pcmds_ex.
Proof.
  pose proof ChainRun.qw_ok_ex as K. inversion K as [|? ? K1 K']; inversion K' as [|? ? K2 _].
  unfold pcmds_ex, PCNgxConnRun.icmds_ex. cbn [firstn skipn map app].
  repeat (apply Forall_cons; [intros w Hw; first [discriminate Hw|injection Hw as <-; assumption]|]).
  apply Forall_nil.
Qed.

(** ** P3-144 *)
Theorem joint_witness : exists h x, prun_ex = Some (h, x) /\
  HReach _ _ InitW ParW h x /\ PCNgxConn.Env hv (fst x) /\
  length (s_got _ _ _ (snd x)) = 2%nat /\ map ctag (proj obs obsW (evs h)) = ctags_ex.
Proof.
  destruct prun_ex_some as (h & x & E). exists h, x. split; [exact E|].
  pose proof pcheck_ex as C. rewrite E in C. unfold pcheck in C.
  rewrite !andb_true_iff, Nat.eqb_eq, Z.leb_le, forallb_forall in C.
  destruct C as (((Fa & Hm) & L2) & Tg).
  split; [|split; [split; [intros q Hq; exact (PCNgxConnRun.fwdable_b_ok q (Fa q Hq))|exact Hm]|split; [exact L2|exact (PCNgxConnRun.neqb_ok _ _ Tg)]]].
  unfold prun_ex in E. refine (prun_sound pcmds_ex [] pinit h x _ pcmds_ok E).
  apply HInit. split; reflexivity.
Qed.

(** The run's chain observation is a trace of the joint profile. *)
Theorem joint_witness_chain : exists h x, prun_ex = Some (h, x) /\
  HReach _ _ InitW ParW h x /\ PCNgxConn.Env hv (fst x) /\ length (s_got _ _ _ (snd x)) = 2%nat /\
  map ctag (proj obs obsW (evs h)) = ctags_ex /\
  FinTrace jst obs obs JInit (JStepL ImplDecide.lim RelayClose.never hv true pt mrR) (@Some obs) (proj obs obsW (evs h)).
Proof.
  destruct joint_witness as (h & x & Ep & H & Ev & L2 & Tg). exists h, x.
  split; [exact Ep|]. split; [exact H|split; [exact Ev|split; [exact L2|split; [exact Tg|]]]].
  refine (ngx_rfc_conforms RelayClose.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
    (fun _ => false) hv pt _ pt_ok PCNgxDecide.lc_graph h x H (conj Ev I)).
  unfold ChainRun.hostv_ex. cbn. discriminate.
Qed.
