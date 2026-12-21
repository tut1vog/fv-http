(** * PC107, PC108: an HAProxy connection that parses by stages, and its
    evidence against [PCHap.HBStep]

    [PCHap.HBStep] parses the whole buffer at once ([hap_req (h_buf x)])
    and deletes a request when it is complete.  HAProxy 3.5.0 instead
    calls a stage function on what its input buffer holds, deletes what
    the call consumed, and keeps the stage it reached
    ([h1_process_demux], see [PCHapStage]).  This file is that
    connection, and the [PCEvid.Evidence] that it conforms to [HBStep].

    PC107 [IStepH] is defined without [HBStep] and without [hap_req]:
    - the peer, the kernel and [raw_sock_to_buf] are as in [HBStep]
      ([IRecv], [IKern], [IRcv]);
    - [ICall]: a stage call that consumes ([PCHapStage.scall] gives
      [SGo]); not observed; the consumed bytes leave the buffer, the
      stage and the body handed on so far are kept;
    - [IDone]: the stage call ends the message ([SFin]): the request is
      committed with the body handed on, the buffer keeps what follows;
    - [IErr]: the stage call fails ([SErr]): 400 and close;
    - [IGive]: the stage call waits ([SWait]) and the request does not
      fit ([hfull]): close;
    - [IClose].
    [i_hist] is a ghost: the bytes consumed by the calls of the current
    request ([ICall] appends what the call consumed, [IDone] starts it
    again).  It is written only from what the implementation consumed,
    and no step of [IStepH] reads it except [IGive], where [hfull] is
    read on the request so far (the size condition is a parameter, as
    in [HBStep]; that HAProxy's real condition is this one is not
    proved, H14b in docs/pc-evidence.tsv).  No [IStepH] step has an
    [HBStep] step or [hap_req] as a premise (PC-F18).

    [pi] projects the stream, the counters, the requests and the flags
    unchanged, and [h_buf] to the logical input [i_hist ++ i_buf]
    (PC105).  [IInv] is [PCHapStage.SInv]; [IEnv] is [DomH] read on the
    implementation's own state.

    [hap_stage_evidence]: [Evidence IStepH ... (HBStep hfull)], each of
    its four obligations proved here (InitCorr [istep_init],
    InternalPres [istep_internal], ObsStepSim [istep_obs], EnvBack
    [istep_envback]).  What is not proved is that HAProxy's C stage
    functions are [scall]: that is H8a–H8g (local contracts of each
    stage), and [hap_stage_profile] is conditional on them in this
    sense, not on H8i, which is what this file and [PCHapStage] prove.

    PC108 [ihap_witness_cl], [ihap_witness_chunk], [ihap_witness_one]:
    reachable runs in [IEnv] that commit a request read in parts (a
    Content-Length body split over two deliveries; a chunked body split
    inside its size line, data and trailer section), and a request read
    whole by one call.  Non-vacuity: [PCCore.conforms_stop] shows a
    system that stops conforms to anything.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec FwdSer CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace RelayClose ChainRun
  INVCore INVEvent PCCore PCChain PCComp HapReq HapFull PCHap PCEvid PCEvidHap PCHapStage.
Import ListNotations.

(** ** PC107: the staged connection *)
Record ist := IS {
  i_ws : list qwrite;
  i_net : nat;
  i_rcvd : nat;
  i_hist : bytes;
  i_buf : bytes;
  i_ph : phase;
  i_out : bytes;
  i_reqs : list request;
  i_closed : bool;
  i_gave : bool }.

Definition iinit : ist := IS [] 0 0 [] [] PHead [] [] false false.
Definition IInitH (i : ist) : Prop := i = iinit.
Definition iwire (i : ist) : bytes := flat_map qw_bytes_sp (i_ws i).

(** The events: a silent stage call, the kernel (seen by the model as a
    hidden step), and the observed ones. *)
Inductive iev := ISil | IK (d : nat) | IO (l : bev).

Definition ilab (e : iev) : option (option bev) :=
  match e with ISil => None | IK _ => Some None | IO l => Some (Some l) end.

Definition setcl (i : ist) (c g : bool) : ist :=
  IS (i_ws i) (i_net i) (i_rcvd i) (i_hist i) (i_buf i) (i_ph i) (i_out i) (i_reqs i) c g.

Section Impl.
  Variable hfull : bytes -> bool.

  Inductive IStepH : ist -> iev -> ist -> Prop :=
  | IRecv i w :
      IStepH i (IO (BRecv w))
        (IS (i_ws i ++ [w]) (i_net i) (i_rcvd i) (i_hist i) (i_buf i) (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i))
  | IKern i d : i_net i <= d -> d <= length (iwire i) ->
      IStepH i (IK d) (IS (i_ws i) d (i_rcvd i) (i_hist i) (i_buf i) (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i))
  | IRcv i d : i_closed i = false -> i_rcvd i <= d -> d <= i_net i ->
      IStepH i (IO (BDlv d))
        (IS (i_ws i) (i_net i) d (i_hist i) (i_buf i ++ firstn (d - i_rcvd i) (skipn (i_rcvd i) (iwire i)))
            (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i))
  | ICall i c d p' : i_closed i = false -> scall (i_ph i) (i_buf i) = SGo c d p' ->
      IStepH i ISil
        (IS (i_ws i) (i_net i) (i_rcvd i) (i_hist i ++ c) (skipn (length c) (i_buf i)) p' (i_out i ++ d)
            (i_reqs i) (i_closed i) (i_gave i))
  | IDone i t b tr r : i_closed i = false -> scall (i_ph i) (i_buf i) = SFin t b tr r ->
      IStepH i (IO (BRead (i_reqs i ++ [hreq_of (mm t) (mu t) (mv t) (mfs t) (i_out i ++ b) tr]) (mc t)))
        (IS (i_ws i) (i_net i) (i_rcvd i) [] r PHead []
            (i_reqs i ++ [hreq_of (mm t) (mu t) (mv t) (mfs t) (i_out i ++ b) tr]) (mc t) (i_gave i))
  | IErr i : i_closed i = false -> scall (i_ph i) (i_buf i) = SErr ->
      IStepH i (IO (BRead (i_reqs i) true)) (setcl i true (i_gave i))
  | IGive i : i_closed i = false -> scall (i_ph i) (i_buf i) = SWait -> hfull (i_hist i ++ i_buf i) = true ->
      IStepH i (IO (BRead (i_reqs i) true)) (setcl i true true)
  | IClose i :
      IStepH i (IO BClose) (setcl i true (i_gave i)).

  (** PC105: the projection, the invariant, the environment *)
  Definition ipi (i : ist) : hst :=
    HS (i_ws i) (i_net i) (i_rcvd i) (i_hist i ++ i_buf i) (i_reqs i) (i_closed i) (i_gave i).
  Definition IInv (i : ist) : Prop := SInv (i_hist i) (i_buf i) (i_ph i) (i_out i).
  Definition IEnv (i : ist) : Prop := Forall qw_ok (i_ws i) /\ i_gave i = false.

  Lemma ienv_domh i : IEnv i -> DomH (ipi i).
  Proof. intros D. exact D. Qed.

  (** ** The four obligations *)
  Theorem istep_init : InitCorr ist hst IInitH HInitP ipi IInv.
  Proof. intros i ->. split; [reflexivity|apply sinv_init]. Qed.

  (** [InternalPres] and [ObsStepSim] do not read the environment: they
      hold for any [E]. *)
  Theorem istep_internal (E : ist -> Prop) : InternalPres ist iev hst (option bev) IStepH ilab ipi IInv E.
  Proof.
    intros i e i' Iv St _ L. destruct St; try discriminate L.
    destruct (sinv_go _ _ _ _ _ _ _ Iv H0) as (z & Eb & Iz).
    assert (Ez : skipn (length c) (i_buf i) = z) by (rewrite Eb, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
    unfold ipi, IInv. cbn [i_ws i_net i_rcvd i_hist i_buf i_ph i_out i_reqs i_closed i_gave]. rewrite Ez.
    split; [|exact Iz]. rewrite <- app_assoc, <- Eb. reflexivity.
  Qed.

  Theorem istep_obs (E : ist -> Prop) : ObsStepSim ist iev hst (option bev) IStepH ilab (HBStep hfull) ipi IInv E.
  Proof.
    intros i e i' v Iv St _ L. destruct St; cbn [ilab] in L; try discriminate L; injection L as <-.
    - split; [exact (HRecv hfull (ipi i) w)|exact Iv].
    - split; [exact (HKernel hfull (ipi i) d H H0)|exact Iv].
    - split; [|exact (sinv_recv _ _ _ _ _ Iv)].
      pose proof (HRcv hfull (ipi i) d H H0 H1) as K. unfold ipi in *. cbn [h_buf h_ws h_net h_rcvd h_reqs h_closed h_gave] in K.
      cbn [i_ws i_net i_rcvd i_hist i_buf i_ph i_out i_reqs i_closed i_gave]. rewrite <- app_assoc in K. exact K.
    - destruct (stage_fin _ _ _ _ _ _ _ _ Iv H0) as (Hr & q & Eb).
      split; [|apply sinv_init].
      pose proof (HAcc hfull (ipi i) (mm t) (mu t) (mv t) (mfs t) (i_out i ++ b) tr r (mc t) H Hr) as K.
      unfold ipi in *. cbn [h_buf h_ws h_net h_rcvd h_reqs h_closed h_gave] in K.
      cbn [i_ws i_net i_rcvd i_hist i_buf i_ph i_out i_reqs i_closed i_gave app].
      assert (Sk : skipn (length (i_hist i ++ i_buf i) - length r) (i_hist i ++ i_buf i) = r)
        by (rewrite Eb, app_assoc; apply skipn_suffix).
      rewrite Sk in K. exact K.
    - split; [|exact Iv]. exact (HRej hfull (ipi i) H (stage_err _ _ _ _ Iv H0)).
    - split; [|exact Iv]. exact (HGive hfull (ipi i) H (stage_wait _ _ _ _ Iv H0) H1).
    - split; [|exact Iv]. exact (HClose hfull (ipi i)).
  Qed.

  Theorem istep_envback : EnvBack ist iev IStepH IEnv.
  Proof.
    intros i e i' St (Fw & G). destruct St; cbn in Fw, G; try discriminate G; split; try assumption.
    apply Forall_app in Fw. exact (proj1 Fw).
  Qed.

  Theorem hap_stage_evidence : Evidence ist iev hst (option bev) IInitH IStepH ilab HInitP (HBStep hfull) ipi IInv IEnv.
  Proof. split; [exact istep_init|exact (istep_internal IEnv)|exact (istep_obs IEnv)|exact istep_envback]. Qed.

  (** PC-F22: the environment without the [qw_ok] half.  In a
      composition with nginx, what HAProxy receives is nginx's forwards,
      and [PCEvidNginx.nh_impl_profile] discharges [qw_ok] there; so the
      HAProxy side needs only that it never gave up. *)
  Definition IGave (i : ist) : Prop := i_gave i = false.

  Theorem igave_envback : EnvBack ist iev IStepH IGave.
  Proof. intros i e i' St G. unfold IGave in *. destruct St; cbn in G; try discriminate G; exact G. Qed.

  Theorem hap_stage_evidence_gave :
    Evidence ist iev hst (option bev) IInitH IStepH ilab HInitP (HBStep hfull) ipi IInv IGave.
  Proof. split; [exact istep_init|exact (istep_internal IGave)|exact (istep_obs IGave)|exact igave_envback]. Qed.

  (** The staged connection conforms to the back-end profile on [IEnv]. *)
  Theorem hap_stage_profile :
    ConformsOn ist iev st bev bev IInitH IStepH (obind iev (option bev) bev ilab (fun l => l))
      SInit (BStep hap_full_mr) (@Some bev) (fun _ i => IEnv i).
  Proof. exact (hap_impl_profile hfull ist iev IInitH IStepH ilab ipi IInv IEnv hap_stage_evidence ienv_domh). Qed.

  (** And to [HBStep] itself, on the same environment. *)
  Theorem hap_stage_conn :
    ConformsOn ist iev hst (option bev) (option bev) IInitH IStepH ilab HInitP (HBStep hfull) (@Some (option bev))
      (fun _ i => IEnv i).
  Proof. exact (hap_impl_conn hfull ist iev IInitH IStepH ilab ipi IInv IEnv hap_stage_evidence). Qed.
End Impl.

(** ** PC108: runs that do something *)
Inductive icmd := KRecv (w : qwrite) | KKern (d : nat) | KRcv (d : nat) | KCall | KClose.

(** One step chosen by the stage call's outcome ([KCall]: [SGo] is a
    silent call, [SFin] a commit, [SErr] a rejection; a wait is refused
    by the executor). *)
Definition iexec (i : ist) (k : icmd) : option (iev * ist) :=
  match k with
  | KRecv w => Some (IO (BRecv w),
      IS (i_ws i ++ [w]) (i_net i) (i_rcvd i) (i_hist i) (i_buf i) (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i))
  | KKern d => if Nat.leb (i_net i) d && Nat.leb d (length (iwire i))
               then Some (IK d, IS (i_ws i) d (i_rcvd i) (i_hist i) (i_buf i) (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i))
               else None
  | KRcv d => if negb (i_closed i) && Nat.leb (i_rcvd i) d && Nat.leb d (i_net i)
              then Some (IO (BDlv d), IS (i_ws i) (i_net i) d (i_hist i)
                         (i_buf i ++ firstn (d - i_rcvd i) (skipn (i_rcvd i) (iwire i)))
                         (i_ph i) (i_out i) (i_reqs i) (i_closed i) (i_gave i))
              else None
  | KCall => if i_closed i then None else
             match scall (i_ph i) (i_buf i) with
             | SGo c d p' => Some (ISil, IS (i_ws i) (i_net i) (i_rcvd i) (i_hist i ++ c) (skipn (length c) (i_buf i)) p'
                                          (i_out i ++ d) (i_reqs i) (i_closed i) (i_gave i))
             | SFin t b tr r =>
                 Some (IO (BRead (i_reqs i ++ [hreq_of (mm t) (mu t) (mv t) (mfs t) (i_out i ++ b) tr]) (mc t)),
                       IS (i_ws i) (i_net i) (i_rcvd i) [] r PHead []
                          (i_reqs i ++ [hreq_of (mm t) (mu t) (mv t) (mfs t) (i_out i ++ b) tr]) (mc t) (i_gave i))
             | SErr => Some (IO (BRead (i_reqs i) true), setcl i true (i_gave i))
             | SWait => None
             end
  | KClose => Some (IO BClose, setcl i true (i_gave i))
  end.

Lemma iexec_sound hfull i k e i' : iexec i k = Some (e, i') -> IStepH hfull i e i'.
Proof.
  destruct k as [w|d|d| |]; cbn.
  - intros H. injection H as <- <-. apply IRecv.
  - destruct (Nat.leb (i_net i) d) eqn:E1; destruct (Nat.leb d (length (iwire i))) eqn:E2; cbn; intros H; try discriminate H.
    injection H as <- <-. apply Nat.leb_le in E1, E2. apply IKern; assumption.
  - destruct (i_closed i) eqn:C; cbn; [discriminate|].
    destruct (Nat.leb (i_rcvd i) d) eqn:E1; destruct (Nat.leb d (i_net i)) eqn:E2; cbn; intros H; try discriminate H.
    injection H as <- <-. apply Nat.leb_le in E1, E2. rewrite <- C. apply IRcv; assumption.
  - destruct (i_closed i) eqn:C; [discriminate|].
    destruct (scall (i_ph i) (i_buf i)) as [c d p'| | |t b tr r] eqn:E; intros H; try discriminate H; injection H as <- <-.
    + try rewrite <- C; apply ICall; assumption.
    + try rewrite <- C; apply IErr; assumption.
    + try rewrite <- C; apply IDone; assumption.
  - intros H. injection H as <- <-. apply IClose.
Qed.

Fixpoint irun (h : list (tr ist iev)) (i : ist) (ks : list icmd) : option (list (tr ist iev) * ist) :=
  match ks with
  | [] => Some (h, i)
  | k :: ks' => match iexec i k with Some (e, i') => irun (h ++ [(i, e, i')]) i' ks' | None => None end
  end.

Lemma irun_sound hfull ks h i h' i' : HReach ist iev IInitH (IStepH hfull) h i -> irun h i ks = Some (h', i') ->
  HReach ist iev IInitH (IStepH hfull) h' i'.
Proof.
  revert h i. induction ks as [|k ks IH]; intros h i H E; cbn in E; [injection E as <- <-; exact H|].
  destruct (iexec i k) as [[e i1]|] eqn:Ek; [|discriminate E].
  exact (IH _ _ (HNext _ _ _ _ h i e i1 H (iexec_sound hfull i k e i1 Ek)) E).
Qed.

Import String.StringSyntax.
Local Open Scope string_scope.

(** A chunked request; [w_chunk] is its write. *)
Definition w_chunk : qwrite :=
  mkQw hex (b2 "POST") (b2 "/c") [(b2 "Host", b2 "a"); (b2 "Transfer-Encoding", b2 "chunked")]
    (QChunk [b2 "hi"] []) (b2 "hi").

Lemma qw_ok_chunk : qw_ok w_chunk.
Proof. split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]]. cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. repeat split. Qed.

Definition lp (w : qwrite) : nat := length (qw_bytes_sp w).

(** Content-Length: the header section and the first body byte in one
    delivery, the second body byte in another; the header stage, then
    two body calls, then the end of the message. *)
Definition icmds_cl : list icmd :=
  [KRecv w_post; KKern (lp w_post); KRcv (lp w_post - 1); KCall; KCall; KRcv (lp w_post); KCall; KCall].

(** Chunked: delivered in five parts, cut inside the header section,
    inside the size line, inside the data, and before the empty trailer
    section. *)
Definition icmds_chunk : list icmd :=
  [KRecv w_chunk; KKern (lp w_chunk); KRcv 20; KRcv 58; KCall; KRcv 61; KCall; KCall;
   KRcv 67; KCall; KCall; KCall; KRcv (lp w_chunk); KCall].

(** A request read whole by one call ([w_close] has no body). *)
Definition icmds_one : list icmd := [KRecv w_close; KKern (lp w_close); KRcv (lp w_close); KCall].


Lemma irun_cl_some : exists h i, (irun [] iinit icmds_cl) = Some (h, i).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.
Lemma irun_chunk_some : exists h i, (irun [] iinit icmds_chunk) = Some (h, i).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.
Lemma irun_one_some : exists h i, (irun [] iinit icmds_one) = Some (h, i).
Proof. vm_compute. do 2 eexists. reflexivity. Qed.

Definition silent_calls (h : list (tr ist iev)) : nat :=
  length (filter (fun t => match t with (_, ISil, _) => true | _ => false end) h).

Lemma qw_ok_post : qw_ok w_post.
Proof. pose proof qw_ok_ex as K. inversion K. assumption. Qed.
Lemma qw_ok_close : qw_ok w_close.
Proof. pose proof qw_ok_ex as K. inversion K as [|? ? _ K']. inversion K'. assumption. Qed.

Definition summ (o : option (list (tr ist iev) * ist)) :
    option (list qwrite * list request * nat * bytes * bytes * bool * bool) :=
  match o with
  | Some (h, i) => Some (i_ws i, i_reqs i, silent_calls h, i_hist i, i_buf i, i_closed i, i_gave i)
  | None => None
  end.

Definition hreq_cl : request := hreq_of (b2 "POST") (b2 "/a") (b2 "HTTP/1.1") (qw_fs w_post) (b2 "hi") [].
Definition hreq_chunk : request := hreq_of (b2 "POST") (b2 "/c") (b2 "HTTP/1.1") (qw_fs w_chunk) (b2 "hi") [].

Lemma summ_cl : summ (irun [] iinit icmds_cl) = Some ([w_post], [hreq_cl], 3, [], [], false, false).
Proof. vm_compute. reflexivity. Qed.
Lemma summ_chunk : summ (irun [] iinit icmds_chunk) = Some ([w_chunk], [hreq_chunk], 6, [], [], false, false).
Proof. vm_compute. reflexivity. Qed.
Lemma summ_one : exists q, summ (irun [] iinit icmds_one) = Some ([w_close], [q], 0, [], [], true, false).
Proof. vm_compute. eexists. reflexivity. Qed.

(** A Content-Length body read by two calls over two deliveries (three
    silent calls: the header section, then one body byte each). *)
Theorem ihap_witness_cl hfull : exists h i,
  HReach ist iev IInitH (IStepH hfull) h i /\ IEnv i /\
  i_reqs i = [hreq_cl] /\ silent_calls h = 3 /\ i_hist i = [] /\ i_buf i = [].
Proof.
  destruct irun_cl_some as (h & i & E). exists h, i.
  split; [exact (irun_sound hfull icmds_cl [] iinit h i (HInit _ _ _ _ iinit eq_refl) E)|].
  pose proof summ_cl as K. rewrite E in K. cbn [summ] in K. injection K as Ew Er Es Eh Eb _ Eg.
  split; [split; [rewrite Ew; constructor; [exact qw_ok_post|constructor]|exact Eg]|]. split; [exact Er|split; [exact Es|split; [exact Eh|exact Eb]]].
Qed.

(** A chunked body read by six silent calls over five deliveries. *)
Theorem ihap_witness_chunk hfull : exists h i,
  HReach ist iev IInitH (IStepH hfull) h i /\ IEnv i /\
  i_reqs i = [hreq_chunk] /\ silent_calls h = 6 /\ i_hist i = [] /\ i_buf i = [].
Proof.
  destruct irun_chunk_some as (h & i & E). exists h, i.
  split; [exact (irun_sound hfull icmds_chunk [] iinit h i (HInit _ _ _ _ iinit eq_refl) E)|].
  pose proof summ_chunk as K. rewrite E in K. cbn [summ] in K. injection K as Ew Er Es Eh Eb _ Eg.
  split; [split; [rewrite Ew; constructor; [exact qw_ok_chunk|constructor]|exact Eg]|]. split; [exact Er|split; [exact Es|split; [exact Eh|exact Eb]]].
Qed.

(** A request read whole by one call, committed with close. *)
Theorem ihap_witness_one hfull : exists h i,
  HReach ist iev IInitH (IStepH hfull) h i /\ IEnv i /\
  length (i_reqs i) = 1 /\ i_closed i = true /\ silent_calls h = 0.
Proof.
  destruct irun_one_some as (h & i & E). exists h, i.
  split; [exact (irun_sound hfull icmds_one [] iinit h i (HInit _ _ _ _ iinit eq_refl) E)|].
  destruct summ_one as (q & K). rewrite E in K. cbn [summ] in K. injection K as Ew Er Es Eh Eb Ec Eg.
  split; [split; [rewrite Ew; constructor; [exact qw_ok_close|constructor]|exact Eg]|]. split; [rewrite Er; reflexivity|split; [exact Ec|exact Es]].
Qed.
