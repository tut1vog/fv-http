(** * PC-F23: a run of nginx's staged connection beside HAProxy's

    [PCNgxHapStage.nh_stage_profile] would hold of a composition whose
    synchronisation never fires ([PCCore.conforms_stop]).  This file gives
    a reachable run of [PCEvidNginx.ParImpl] with [PCNgxConn.IStep] on the
    left and [PCHapImpl.IStepH] on the right, the five nginx local
    relations at their function models ([PCNgxDecide.lc_graph]):

    - nginx runs [PCNgxConnRun.icmds_ex]: two requests written, a wait in
      the request-line parser, then both requests committed; each commit
      ([EAcc]) is one synchronised step in which HAProxy receives nginx's
      forward ([IRecv]);
    - HAProxy's kernel and [rcv_buf] bring the forwards in, in two
      deliveries cut inside the first forward's body; the first request
      is read by stage calls (the header section, then the body over the
      two deliveries), the second by two calls (its header section, then
      the end of its body); both are committed.

    [nh_stage_witness]: the run is reachable, nginx's environment
    ([PCNgxConn.Env]) and HAProxy's ([IEnv], so also [IGave]) hold at its
    end, nginx committed two requests, HAProxy received two writes and
    committed two requests, and the run has two synchronised steps.
    [nh_stage_witness_dis]: the same run is inside the environment of
    [PCNgxHapStage.nh_stage_profile_dis].  The run is computed ([jexec],
    [jrun]) and checked by [vm_compute].

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace RelayClose ChainRun
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapStage PCHapImpl.
From FvNgxBridge Require ImplDecide ImplConn PCNginxComp PCNgxDecide PCNgxConn PCNgxConnRun PCEvidNginx PCNgxHapStage.
Import ListNotations.

Inductive jcmd := JN (k : PCNgxConnRun.icmd) | JH (k : PCHapImpl.icmd).

Abbreviation NIst := PCNgxConn.ist.
Abbreviation NIev := PCNgxConn.iev.

Section Run.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.

  Abbreviation StepN := (PCNgxConn.IStep early PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt
                          PCNgxDecide.gClose (fun _ => false) hostv).
  Abbreviation StepJ := (PCEvidNginx.ParImpl hostv part NIst NIev StepN PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev
                          (IStepH hfull) ilab).
  Abbreviation InitJ := (ParInit NIst PCHapImpl.ist PCNgxConn.IInit IInitH).

  Definition hrecv (i : PCHapImpl.ist) (w : qwrite) : PCHapImpl.ist :=
    IS (i_ws i ++ [w]) (i_net i) (i_rcvd i) (i_hist i) (i_buf i) (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i).

  Definition fwd (q : ImplDecide.creq) : qwrite := fwd_of hostv true part (ImplDecide.areq q).

  Definition jexec (x : NIst * PCHapImpl.ist) (k : jcmd) : option (pev NIev PCHapImpl.iev * (NIst * PCHapImpl.ist)) :=
    match k with
    | JN k =>
        match PCNgxConnRun.iexec early hostv (fst x) k with
        | Some (PCNgxConn.EAcc q c, n') =>
            Some (PS (PCNgxConn.EAcc q c) (IO (BRecv (fwd q))), (n', hrecv (snd x) (fwd q)))
        | Some (e, n') => Some (PL e, (n', snd x))
        | None => None
        end
    | JH (KRecv _) => None
    | JH k => match PCHapImpl.iexec (snd x) k with Some (e, y') => Some (PR e, (fst x, y')) | None => None end
    end.

  Lemma jexec_sound x k p x' : jexec x k = Some (p, x') -> (forall w, k = JN (PCNgxConnRun.CWr w) -> qw_ok w) ->
    StepJ x p x'.
  Proof.
    destruct x as [n y]. intros E Ok. unfold jexec in E. cbn [fst snd] in E.
    destruct k as [kn|kh].
    - destruct (PCNgxConnRun.iexec early hostv n kn) as [[e n']|] eqn:En; [|discriminate E].
      assert (Sn : StepN n e n') by (apply (PCNgxConnRun.iexec_sound early hostv n kn e n' En);
                                     intros w ->; exact (Ok w eq_refl)).
      destruct e; injection E as <- <-;
        try (apply ParL; [cbn; first [exact I|reflexivity]|exact Sn]).
      apply ParS; [|exact Sn|apply IRecv]. cbn. exists (fwd q). split; reflexivity.
    - destruct kh as [w|d|d| |]; [discriminate E| | | |];
        destruct (PCHapImpl.iexec y _) as [[e y']|] eqn:Eh; try discriminate E; injection E as <- <-;
        (apply ParR; [|exact (iexec_sound hfull y _ e y' Eh)]);
        unfold PCHapImpl.iexec in Eh; cbn in Eh;
        repeat match type of Eh with
        | context [if ?b then _ else _] => destruct b; cbn in Eh
        | context [match scall ?p ?z with _ => _ end] => destruct (scall p z); cbn in Eh
        end; try discriminate Eh; injection Eh as <- _; cbn; first [exact I|reflexivity].
  Qed.

  Fixpoint jrun (h : list (tr (NIst * PCHapImpl.ist) (pev NIev PCHapImpl.iev))) x (ks : list jcmd) :=
    match ks with
    | [] => Some (h, x)
    | k :: ks' => match jexec x k with Some (p, x') => jrun (h ++ [(x, p, x')]) x' ks' | None => None end
    end.

  Lemma jrun_sound ks h x h' x' : HReach _ _ InitJ StepJ h x ->
    Forall (fun k => forall w, k = JN (PCNgxConnRun.CWr w) -> qw_ok w) ks -> jrun h x ks = Some (h', x') ->
    HReach _ _ InitJ StepJ h' x'.
  Proof.
    revert h x. induction ks as [|k ks IH]; intros h x H Ok E; cbn in E; [injection E as <- <-; exact H|].
    inversion Ok as [|? ? Ok1 Oks]; subst.
    destruct (jexec x k) as [[p x1]|] eqn:Ek; [|discriminate E].
    exact (IH _ _ (HNext _ _ _ _ h x p x1 H (jexec_sound x k p x1 Ek Ok1)) Oks E).
  Qed.
End Run.

(** HAProxy's half: the two forwards are [LF] bytes; the first delivery
    stops [CUT] bytes before the end of the first forward (inside its
    body).  The header stage, a body call, the second delivery, the last
    body call, the end of the first request, then the second request in
    one call. *)
Definition jcmds_h (L0 LF CUT : nat) : list jcmd :=
  [JH (KKern LF); JH (KRcv (L0 - CUT)); JH KCall; JH KCall; JH (KRcv LF); JH KCall; JH KCall; JH KCall; JH KCall].

Definition jinit : NIst * PCHapImpl.ist := (PCNgxConnRun.iinit, PCHapImpl.iinit).

Definition jcmds (L0 LF CUT : nat) : list jcmd := map JN PCNgxConnRun.icmds_ex ++ jcmds_h L0 LF CUT.

Definition jcmds_ex : list jcmd := jcmds 50 96 1.

Definition jrun_ex := jrun never hostv_ex part_ex [] jinit jcmds_ex.

Strategy expand [jrun_ex].

Lemma jrun_ex_some : exists h x, jrun_ex = Some (h, x).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Definition summ_j (o : option (list (tr (NIst * PCHapImpl.ist) (pev NIev PCHapImpl.iev)) * (NIst * PCHapImpl.ist))) :=
  match o with
  | Some (h, x) =>
      Some (forallb PCNgxConnRun.fwdable_b (ImplConn.n_reqs (PCNgxConn.i_n (fst x))),
            Z.leb (Z.of_nat (length (ImplConn.n_in (PCNgxConn.i_n (fst x))))) (NginxFV.SpecChunked.MAXOFF - 9),
            length (ImplConn.n_reqs (PCNgxConn.i_n (fst x))),
            length (i_ws (snd x)), length (i_reqs (snd x)), i_gave (snd x),
            length (filter (fun t => match t with (_, PS _ _, _) => true | _ => false end) h),
            length (filter (fun t => match t with (_, PR ISil, _) => true | _ => false end) h))
  | None => None
  end.

Lemma summ_j_ex : summ_j jrun_ex = Some (true, true, 2, 2, 2, false, 2, 4).
Proof. vm_compute. reflexivity. Qed.

Definition nsync (h : list (tr (NIst * PCHapImpl.ist) (pev NIev PCHapImpl.iev))) : nat :=
  length (filter (fun t => match t with (_, PS _ _, _) => true | _ => false end) h).
Definition hsil (h : list (tr (NIst * PCHapImpl.ist) (pev NIev PCHapImpl.iev))) : nat :=
  length (filter (fun t => match t with (_, PR ISil, _) => true | _ => false end) h).

Lemma run_reach hfull h x : jrun_ex = Some (h, x) ->
  HReach _ _ (ParInit NIst PCHapImpl.ist PCNgxConn.IInit IInitH)
    (PCEvidNginx.ParImpl hostv_ex part_ex NIst NIev
       (PCNgxConn.IStep never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
          (fun _ => false) hostv_ex) PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab) h x.
Proof.
  intros E.
  assert (Ok : Forall (fun k => forall w, k = JN (PCNgxConnRun.CWr w) -> qw_ok w) jcmds_ex).
  { pose proof qw_ok_ex as K. inversion K as [|? ? K1 K']; inversion K' as [|? ? K2 _].
    unfold jcmds_ex, jcmds, jcmds_h, PCNgxConnRun.icmds_ex. cbn [map app].
    repeat (apply Forall_cons; [intros w Hw; first [discriminate Hw|injection Hw as <-; assumption]|]).
    apply Forall_nil. }
  unfold jrun_ex in E. refine (jrun_sound never hostv_ex part_ex hfull jcmds_ex [] jinit h x _ Ok E).
  apply HInit. split; reflexivity.
Qed.

(** ** PC-F23 *)
Theorem nh_stage_witness hfull : exists h x,
  HReach _ _ (ParInit NIst PCHapImpl.ist PCNgxConn.IInit IInitH)
    (PCEvidNginx.ParImpl hostv_ex part_ex NIst NIev
       (PCNgxConn.IStep never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
          (fun _ => false) hostv_ex) PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab) h x /\
  PCNgxConn.Env hostv_ex (fst x) /\ IGave (snd x) /\
  length (ImplConn.n_reqs (PCNgxConn.i_n (fst x))) = 2 /\
  length (i_ws (snd x)) = 2 /\ length (i_reqs (snd x)) = 2 /\ nsync h = 2 /\ hsil h = 4.
Proof.
  destruct jrun_ex_some as (h & x & E). exists h, x.
  split; [exact (run_reach hfull h x E)|].
  pose proof summ_j_ex as K. rewrite E in K. unfold summ_j in K. injection K as Fa Hm L1 L2 L3 G S1 S2.
  rewrite forallb_forall in Fa. apply Z.leb_le in Hm.
  split; [split; [intros q Hq; exact (PCNgxConnRun.fwdable_b_ok q (Fa q Hq))|exact Hm]|].
  split; [exact G|]. split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact S1|exact S2].
Qed.

(** The run is in the environment of [nh_stage_profile_dis], so that
    theorem is not vacuous on it. *)
Corollary nh_stage_witness_dis hfull : exists h x,
  HReach _ _ (ParInit NIst PCHapImpl.ist PCNgxConn.IInit IInitH)
    (PCEvidNginx.ParImpl hostv_ex part_ex NIst NIev
       (PCNgxConn.IStep never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
          (fun _ => false) hostv_ex) PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab) h x /\
  (PCNgxConn.Env hostv_ex (fst x) /\ IGave (snd x)) /\ PCNgxDecide.LocalContracts PCNgxDecide.gHost PCNgxDecide.gHand
     PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose /\ nsync h = 2.
Proof.
  destruct (nh_stage_witness hfull) as (h & x & H & En & G & _ & _ & _ & S & _).
  exists h, x. split; [exact H|]. split; [split; assumption|]. split; [exact PCNgxDecide.lc_graph|exact S].
Qed.
