(** * IV119 The C contract of the body, on the runs of a request

    [BodySpecs] states what one call of [h1_parse_msg_data] does from a
    request [q].  Here [q] is what a run from the start of the request left:
    the contract's precondition then follows ([data_pre]), and its
    postcondition is a longer run of the same request with the account of
    the octets, the invariant and the finality of [HapObs] ([data_run]). *)
From FvHap.Verif Require Import BodySpecs.
From Stdlib Require Import List NArith ZArith Lia.
From compcert Require Import Integers Values.
From VST.floyd Require Import proofauto.
From HapFV Require Import HapOct HapChunk HapState HapObs HapBody HapBodyObs HapWit.
From FvHap.Model Require Import Conv.
From FvHap.Verif Require Import Specs ExtLemmas.
Import ListNotations.
Local Open Scope Z_scope.

Section Obs.
  Variable C : hstages.
  Hypothesis OK : StagesOk C.
  Hypothesis FIT : HeadFit C.

  (** The precondition of [h1_parse_msg_data]: of the request, only that a
      run led to it and that it is in its body; of the memory, that the
      octets from [ofs] on are its buffer and that no error is flagged. *)
  Theorem data_pre b h q l ofs f : HapRun C (hapreq0 b) h q -> is_body q -> q_err q = None ->
    0 <= ofs <= Zlength l -> W l ofs = q_buf q -> clean f ->
    BPre l ofs q f /\ (q_flags q < 2 ^ 32)%N /\
    ((hflag F_CLEN (q_flags q) = true /\ hflag F_CHNK (q_flags q) = false /\ q_state q = MData) \/
     (hflag F_CLEN (q_flags q) = false /\ hflag F_CHNK (q_flags q) = true /\ is_body q)).
  Proof.
    intros R B E L Q F. destruct (run_ready C OK FIT b h q R B) as [I K]. destruct (run_fits C FIT b h q R) as [U V].
    split; [exact (conj L (conj Q (conj E (conj I (conj F V)))))|]. split; [exact U|exact K].
  Qed.

  (** What a call shows, by how it ended.  In every case the run goes on by
      the events [ev], every octet of the connection is either in [h_used]
      or still in the buffer, and nothing was received during the call.
      - [BOk]: the value returned is the number of octets used, the payload
        handed on is that of the request.
      - [BErr]: the request's error is final.
      - [BLimit]: C flags an error where the request only waits: the run
        goes on by a wait, and [q'] has no error. *)
  Theorem data_run b h q e ofs ev q' f' ep es ep' es' ret d :
    HapRun C (hapreq0 b) h q -> BodyRun C q ev q' -> data_post C e ofs ev q' f' ep es ep' es' ret (q_data q) d ->
    HapRun C (hapreq0 b) (h ++ ev) q' /\ h_recvd (h ++ ev) = h_recvd h /\ b ++ h_recvd h = h_used (h ++ ev) ++ q_buf q' /\
    RqInv C q' (h_used (h ++ ev)) /\
    match e with
    | BOk => ret = zlen (b_used ev) /\ d = q_data q' /\ q_err q' = None
    | BErr => ret = 0 /\ flagged f' /\ q_err q' <> None /\ (forall k q2, HapRun C q' k q2 -> k = [] /\ q2 = q')
    | BLimit => ret = 0 /\ flagged f' /\ d = q_data q' /\ q_err q' = None /\ b_used ev = [] /\
                HapRun C (hapreq0 b) ((h ++ ev) ++ [EvWait MSize]) q'
    end.
  Proof.
    intros R B P. destruct (call_extends C OK b h q ev q' R B) as (T & V & U & A & I).
    pose proof (call_payload C b h q ev q' R B) as D.
    split; [exact T|]. split; [exact V|]. split; [rewrite U, <- List.app_assoc; exact A|]. split; [rewrite U; exact I|].
    destruct e; cbn in P.
    - destruct P as (E & Rt & _ & _ & _ & Dd & _). rewrite D. auto.
    - destruct P as (s & p & E & Rt & F & _). split; [exact Rt|]. split; [exact F|].
      assert (N : q_err q' <> None) by (rewrite E; discriminate). split; [exact N|].
      intros k q2 K. exact (hrun_err_final C q' k q2 N K).
    - destruct P as (E & _ & Z & Rt & S & W & F & _ & _ & Dd). split; [exact Rt|]. split; [exact F|].
      split; [rewrite D; exact Dd|]. split; [exact E|]. split.
      + destruct (b_used ev); [reflexivity|]. exfalso. unfold zlen in Z. rewrite Zlength_correct in Z. cbn [length] in Z. lia.
      + unfold BWait in W. rewrite S in W. exact (HRunS C (hapreq0 b) (h ++ ev) q' _ q' T W).
  Qed.

  (** A call that reaches the end of a counted body: the message is the one
      of [hrun_done], and what the calls handed on is its body. *)
  Theorem data_done b h q ofs ev q' f' ep es ep' es' ret d :
    HapRun C (hapreq0 b) h q -> BodyRun C q ev q' -> data_post C BOk ofs ev q' f' ep es ep' es' ret (q_data q) d ->
    q_state q' = MDone ->
    exists c w st len l, HHead C c st (q_flags q') len l (q_hdrs q') /\ b ++ h_recvd h = c ++ w ++ q_buf q' /\
      HBody C (q_flags q') len st w d (q_tlrs q').
  Proof.
    intros R B P Dn. destruct (data_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ R B P) as (T & V & _ & _ & _ & D & _).
    destruct (hrun_done C OK b _ _ T Dn) as (c & w & st & len & l & Hh & _ & _ & A & Hb). rewrite V in A. rewrite D. eauto 10.
  Qed.
End Obs.

(** ** The contract is about calls that exist (IV120)

    On the stages of [HapWit]: one call of each end, each from a request
    that meets [BPre] with the octets at the start of the buffer. *)
Definition ob (b : HapFV.HapOct.octs) : list Integers.byte := map (fun c => Byte.repr (Z.of_nat (HapFV.HapOct.oct_nat c))) b.
Definition ends (e : bend) (x : HapFV.HapOct.octs) : Prop :=
  exists ev q' f' ep' es' ret d, let q := w_q MSize 0 0 x [] in
    W (ob x) 0 = x /\ BPre (ob x) 0 q Int.zero /\ BodyRun toy_stages q ev q' /\ BRep (ob x) (ob x) 0 (zlen (b_used ev)) q' /\
    data_post toy_stages e 0 ev q' f' Vundef Vundef ep' es' ret (q_data q) d.

Import Init.Byte.
Theorem ends_ok : ends BOk [x33; x0d; x0a; x61; x62; x63; x0d; x0a; x30].
Proof.
  destruct wit_call as (ev & q' & R & L & Lu & Pay & S & Bf & Wt).
  exists ev, q', Int.zero, Vundef, Vundef, 8, [x61; x62; x63]. cbv zeta.
  assert (Z8 : zlen (b_used ev) = 8) by (unfold zlen; rewrite Zlength_correct, Lu; reflexivity).
  assert (E' : q_err q' = None) by (inversion Wt; auto).
  split; [reflexivity|]. split; [unfold BPre, BInv, clean; cbn; repeat split; discriminate || reflexivity|]. split; [exact R|].
  unfold BRep. rewrite Z8, Bf. split; [split; [reflexivity|split; [discriminate|reflexivity]]|].
  cbn. rewrite Z8, Pay. repeat split; auto. left. left. exact Wt.
Qed.

(** An octet that no size line starts with. *)
Theorem ends_err : ends BErr [x67].
Proof.
  set (q := w_q MSize 0 0 [x67] []).
  pose proof (br_size_err0 toy_stages q (-1) 0 eq_refl eq_refl eq_refl eq_refl eq_refl) as R.
  eexists _, _, Int.one, _, _, 0, []. cbv zeta. split; [reflexivity|].
  split; [unfold BPre, BInv, clean; cbn; repeat split; discriminate || reflexivity|]. split; [exact R|].
  split; [split; [reflexivity|split; [discriminate|reflexivity]]|].
  exists MSize, 0%nat. repeat split; auto. 
Qed.

(** A size line that has not ended when the buffer is full. *)
Theorem ends_limit : ends BLimit [x33; x3b; x61].
Proof.
  exists [], (w_q MSize 0 0 [x33; x3b; x61] []), Int.one, (Vint (Int.repr 0)), (Vint (Int.repr (zst MSize))), 0, []. cbv zeta. split; [reflexivity|].
  split; [unfold BPre, BInv, clean; cbn; repeat split; discriminate || reflexivity|].
  split; [apply br_nil; reflexivity|]. split; [split; [reflexivity|split; [discriminate|reflexivity]]|].
  cbn. repeat split; auto.
  match goal with |- BWait _ ?z => exact (SSizeWait toy_stages z 0 0 eq_refl eq_refl eq_refl eq_refl) end.
Qed.
