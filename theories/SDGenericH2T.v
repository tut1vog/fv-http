(** * SD73: the HTTP/2 instance on the execution's own commit times

    SD-R30.  [SDGenericH2.h2_chain_si] chooses, for each commit, *some*
    prefix of the run whose input matches the log.  Here the execution
    carries a ghost record of when each commit happened: [HReachT S ks]
    is [HReach S] with [ks], for each logged commit, the number of
    frames the run had read at the step that made it.  The ghost does
    not constrain the run ([hreach_timed_iff]).
    - [hreach_timed]: the i-th log entry is the stream's input after
      exactly [ks_i] frames;
    - [h2_chain_si_timed]: the commits paired with their actual times
      ([combine (h_cm S) ks], a function of the execution) satisfy
      structural integrity;
    - [h2_reach_witness]: the concrete two-stream run of [H2Run] (stream
      1 opened first, committed second; its frames not contiguous) is a
      reachable execution where this holds with two commits, an
      execution-level witness next to the reader-level [h2_benign].

    SD-R31.  [enter_undercount]: a HEADERS frame with an empty fragment,
    labelled stream 1 and read by nginx, changes no stream input, so it
    is in the writer's footprint and not in the reader's.  The reader
    footprint is a state-change footprint; it is not shown to be the
    message's provenance (see [docs/smuggling-h3-v10.md]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1 SDGeneric SDGenericWF SDGenericH2 H2Chain H2Run.
From FvHttp Require H2Wire Hpack H2State ReqFwdSp.
Import ListNotations.

Section Timed.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).

  Inductive HReachT : hj -> list nat -> Prop :=
  | HT0 : HReachT (hinit hp) []
  | HTS S S' ks : HReachT S ks -> HStep p r limit early hostv buffering part hp ch wb mr2 S S' ->
      HReachT S' (ks ++ repeat (length (h_fr S')) (length (h_log S') - length (h_log S))).

  Theorem hreach_timed_iff S : HReach p r limit early hostv buffering part hp ch wb mr2 S <-> exists ks, HReachT S ks.
  Proof.
    split.
    - induction 1 as [|S S' _ (ks & K) St]; [exists []; constructor|]. eexists. eapply HTS; eassumption.
    - intros (ks & K). induction K as [|S S' ks _ IH St]; [constructor|]. eapply HRS; eassumption.
  Qed.

  Theorem hreach_timed S ks : HReachT S ks ->
    length ks = length (h_log S) /\
    forall i s x, nth_error (h_log S) i = Some (s, x) ->
      exists k hst I, nth_error ks i = Some k /\ k <= length (h_fr S) /\
        in_run hp (in0 hp) (firstn k (h_fr S)) = Some (hst, I) /\ x = I s.
  Proof.
    induction 1 as [|S S' ks K (Lk & IH) St].
    - split; [reflexivity|]. intros [|i] s x E; discriminate E.
    - pose proof (proj2 (hreach_timed_iff S) (ex_intro _ ks K)) as HR.
      destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (Er & _ & _ & _).
      inversion St as [S0 f res c' hst' I' nw Ec Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_fr h_log].
      + assert (Hd : forall a b, a + b - a = b) by lia.
        rewrite !length_app, !length_map, Hd.
        split; [rewrite repeat_length; lia|].
        intros i s x E. destruct (Nat.lt_ge_cases i (length (h_log S))) as [Li|Li].
        * rewrite nth_error_app1 in E by exact Li. destruct (IH i s x E) as (k & hst & I & Ek & Lk' & Ek2 & ->).
          exists k, hst, I. split; [rewrite nth_error_app1 by lia; exact Ek|]. split; [lia|].
          split; [|reflexivity]. rewrite firstn_app, (proj2 (Nat.sub_0_le k (length (h_fr S))) Lk'), firstn_O, app_nil_r. exact Ek2.
        * rewrite nth_error_app2 in E by exact Li. rewrite nth_error_map in E.
          destruct (nth_error (cmn early S f (H2State.conn_recv p r limit (h_c S) f) c') (i - length (h_log S)))
            as [s0|] eqn:Es; [|discriminate E]. injection E as <- <-.
          eexists; exists hst', I'.
          split; [rewrite nth_error_app2 by lia; apply nth_error_repeat; rewrite Lk;
                  apply nth_error_Some; rewrite Es; discriminate|].
          split; [lia|]. split; [|reflexivity]. rewrite <- length_app, firstn_all, in_run_app, Er. exact Ei.
      + rewrite Nat.sub_diag, app_nil_r. split; [exact Lk|exact IH].
  Qed.

  Lemma nth_error_combine {A B} (l1 : list A) (l2 : list B) i a b :
    nth_error (combine l1 l2) i = Some (a, b) -> nth_error l1 i = Some a /\ nth_error l2 i = Some b.
  Proof.
    revert l2 i. induction l1 as [|x l1 IH]; intros [|y l2] [|i] E; cbn in *; try discriminate.
    - injection E as -> ->. auto.
    - exact (IH l2 i E).
  Qed.

  Theorem h2_chain_si_timed S ks : HReachT S ks ->
    StructIntegrity (h2_w (h_fr S)) (h2_r (in0 hp) (ngx_step hp) snd (h_fr S) (combine (h_cm S) ks)).
  Proof.
    intros K. pose proof (proj2 (hreach_timed_iff S) (ex_intro _ ks K)) as HR.
    destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & Fl & _).
    destruct (hreach_timed S ks K) as (_ & T).
    apply h2_si; [apply ngx_routed|intros s; reflexivity|].
    intros [s k] Ic. apply In_nth_error in Ic as (i & Ei). apply nth_error_combine in Ei as [Es Ek].
    rewrite <- Em, nth_error_map in Es. destruct (nth_error (h_log S) i) as [[s0 x]|] eqn:El; [|discriminate Es].
    injection Es as <-. destruct (T i s0 x El) as (k' & hst & I & Ek' & _ & Er & ->).
    rewrite Ek in Ek'. injection Ek' as <-. exists I. split.
    - cbn. unfold inp. rewrite ngx_run, Er. reflexivity.
    - cbn. destruct (forall2_in_l _ _ _ (s0, I s0) Fl (nth_error_In _ _ El)) as (w & _ & Ht).
      cbn in Ht. unfold h2tr in Ht. intros E. rewrite E in Ht. exact Ht.
  Qed.
End Timed.

(** SD-R33: an execution-level witness. *)
Theorem h2_reach_witness :
  exists S ks,
    HReachT H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
      ReqFwdSp.qw_bytes_sp (spec_full_mr strict) S ks /\
    h_cm S = [3; 1] /\ length ks = 2 /\
    StructIntegrity (h2_w (h_fr S)) (h2_r (in0 Hpack.p_std) (ngx_step Hpack.p_std) snd (h_fr S) (combine (h_cm S) ks)).
Proof.
  destruct chain_h2_witness as (S & H & O & _ & _). unfold hobserve in O. injection O as _ Ecm _ _ _ Elog.
  apply hreach_timed_iff in H as (ks & K). exists S, ks. split; [exact K|]. split; [exact Ecm|].
  split; [|exact (h2_chain_si_timed _ _ _ _ _ _ _ _ _ _ _ S ks K)].
  destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S ks K) as (Lk & _). rewrite Lk.
  apply (f_equal (@length _)) in Elog. rewrite length_map in Elog. exact Elog.
Qed.

(** SD-R31: the reader's footprint can be smaller than the writer's
    frames of the stream, without any violation. *)
Definition uf : frs := [(H2Wire.mkFrame H2Wire.FT_HEADERS 0 1 [], true)].

Theorem enter_undercount hp :
  WFoot uf 1 (SDGenericH2.HFrame 0) /\ ~ RFoot (in0 hp) (ngx_step hp) snd uf 1 1 (SDGenericH2.HFrame 0).
Proof.
  split.
  - exists (H2Wire.mkFrame H2Wire.FT_HEADERS 0 1 []), true. auto.
  - intros [_ (I & I' & E0 & E1 & N)]. vm_compute in E0, E1. injection E0 as <-. injection E1 as <-.
    apply N. vm_compute. reflexivity.
Qed.
