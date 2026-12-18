(** * Z07: the premises of the final theorems are satisfiable, non-trivially

    Each final security theorem is an implication.  A theorem whose
    premises no run meets says nothing, so for each one this file gives a
    concrete run that meets every premise and is non-trivial: the front
    end accepted at least one request, nginx forwarded at least one
    write, and the back end committed at least one request.

    - [h1_final_sat]: [XSpec.h1_xsecure] (premises [faithful_tr],
      [accept_stable], [JReach]).
    - [h2_final_sat]: [XSpec.h2_xsecure], [SFChain.h2_chain_store_forward]
      (premises Host check, [part], [HReach] with [early = false],
      [rt_ok]).
    - [h2_final_strict_sat]: [SFChain.h2_commit_final], which also needs
      "closed" strict: the same frames under [H2State.p_strict].
    - [h3_final_sat]: [XSpec.h3_xsecure], [SFChain.h3_chain_store_forward],
      [SFChain.h3_commit_final].

    The conclusions are then instantiated on the same runs, so that each
    theorem is seen to apply. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair RelayClose ScopeCompose ChainTrace ChainRun H2Chain H3Chain H2Run H3Run SFChain XSpec SpFull ChainSecure H3Bound.
From FvHttp Require H2State H2Wire H1Ser Abnf Hpack ReqFwdSp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** HTTP/1.1 *)
Definition NonTrivial1 (S : jst) : Prop :=
  s_got _ _ _ (j1 S) <> [] /\ s_fwd _ _ _ (j2 S) <> [] /\ s_got _ _ _ (j2 S) <> [].

Theorem h1_final_sat :
  exists S, faithful_tr ReqFwdSp.qw_bytes_sp qw_full req_sim qw_ok (spec_full_mr strict) /\
    accept_stable (spec_full_mr strict) /\
    JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\ NonTrivial1 S /\
    XSecure (seq 0 (length (s_got _ _ _ (j2 S)))) (front_h1 S) (fun q a => R_chain req_sim hostv_ex a q)
      (s_got _ _ _ (j2 S)).
Proof.
  destruct chain_run_witness as (S & H & O & _).
  unfold observe in O.
  exists S. split; [apply spec_full_tr_sp|]. split; [apply spec_full_stable|]. split; [exact H|].
  split; [|exact (h1_xsecure _ _ _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) S H)].
  injection O as Lf1 Lg1 _ Lf2 Lg2 _ _ _.
  repeat split; intros E; [rewrite E in Lg1|rewrite E in Lf2|rewrite E in Lg2]; discriminate.
Qed.

(** ** HTTP/2 *)
Definition NonTrivial2 (S : hj) : Prop := h_cm S <> [] /\ h_ws S <> [] /\ s_got _ _ _ (h_s2 S) <> [].

Theorem h2_final_sat :
  exists S, H1Ser.field_ok (host_hdr hostv_h2) && Abnf.matchb host_value hostv_h2 = true /\
    (forall b, concat (part_h2 b) = b) /\ HRex S /\ rt_ok (h_ws S) /\ NonTrivial2 S /\
    XSecure (h_cm S) (front_h2 S) (R_h2 hostv_h2) (s_got _ _ _ (h_s2 S)).
Proof.
  destruct chain_h2_witness as (S & H & O & _ & Rt).
  exists S. split; [exact hostv_h2_ok|]. split; [exact (fun b => app_nil_r b)|]. split; [exact H|]. split; [exact Rt|].
  split; [|exact (h2_xsecure _ _ _ _ _ _ part_h2 _ _ strict S hostv_h2_ok (fun b => app_nil_r b) H Rt)].
  unfold hobserve in O. injection O as _ Ecm Lw Lg _ _.
  repeat split; intros E; [rewrite E in Ecm|rewrite E in Lw|rewrite E in Lg]; discriminate.
Qed.

(** The same frames with "closed" strict. *)
Abbreviation hrun_st := (hrun H2State.p_strict H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).
Abbreviation HRst := (HReach H2State.p_strict H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).

Definition st_a : option hj := hrun_st (hinit Hpack.p_std) [HEFrame f_open1; HEFrame f_req3].
Definition st_b : option hj := match st_a with Some X => hrun_st X (ev_read X) | None => None end.
Definition st_c : option hj := match st_b with Some X => hrun_st X [HEFrame f_d1; HEFrame f_end1] | None => None end.
Definition st_d : option hj := match st_c with Some X => hrun_st X (ev_read X) | None => None end.

Lemma st_d_some : exists S, st_d = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma st_d_reach S : st_d = Some S -> HRst S.
Proof.
  unfold st_d, st_c, st_b. destruct st_a as [Sa|] eqn:Ea; [|discriminate].
  destruct (hrun_st Sa (ev_read Sa)) as [Sb|] eqn:Eb; [|discriminate].
  destruct (hrun_st Sb _) as [Sc|] eqn:Ec; [|discriminate]. intros Ed.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HR0' _ _ _ _ _ _ _ _ _ _ _) Ea) as Ra.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra Eb) as Rb.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb Ec) as Rc.
  exact (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rc Ed).
Qed.

Theorem h2_final_strict_sat :
  exists S, H2State.sp_closed_strict H2State.p_strict = true /\
    H1Ser.field_ok (host_hdr hostv_h2) && Abnf.matchb host_value hostv_h2 = true /\
    (forall b, concat (part_h2 b) = b) /\ HRst S /\ rt_ok (h_ws S) /\ NonTrivial2 S /\
    hobserve S = ([1; 3], [3; 1], 2, 2,
                  [(b2 "GET", b2 "/b", [b2 "b"], []); (b2 "POST", b2 "/a", [b2 "b"], b2 "hi")],
                  [(3, []); (1, [b2 "h"; b2 "i"])]) /\
    (forall s x, In (s, x) (h_log S) ->
       i_fs (h_in S s) = i_fs x /\ i_data (h_in S s) = i_data x /\ i_fs x <> None).
Proof.
  destruct st_d_some as [S HS]. pose proof (st_d_reach S HS) as H.
  vm_compute in HS. injection HS as <-.
  eexists. split; [reflexivity|]. split; [exact hostv_h2_ok|]. split; [exact (fun b => app_nil_r b)|].
  split; [exact H|]. split; [repeat constructor|].
  split; [repeat split; vm_compute; discriminate|]. split; [vm_compute; reflexivity|].
  exact (h2_commit_final H2State.p_strict _ _ _ _ _ _ _ _ _ eq_refl _ H).
Qed.

(** ** HTTP/3 *)
Definition NonTrivial3 (S : j3) : Prop :=
  t_cm (j_h3 S) <> [] /\ t_ws (j_h3 S) <> [] /\ s_got _ _ _ (j_s2 S) <> [].

Theorem h3_final_sat :
  exists S, H1Ser.field_ok (host_hdr hostv3) && Abnf.matchb host_value hostv3 = true /\
    (forall b, concat (part3 b) = b) /\ JRex S /\ rt_ok (t_ws (j_h3 S)) /\ NonTrivial3 S /\
    XSecure (t_cm (j_h3 S)) (front_h3 reject3 S) (R_h2 hostv3) (s_got _ _ _ (j_s2 S)) /\
    t_log (j_h3 S) <> [] /\
    (forall s c0 x, In (s, c0, x) (t_log (j_h3 S)) -> x = t_rb (j_h3 S) s).
Proof.
  destruct chain_h3_witness as (S & H & O & Rt).
  exists S. split; [exact hostv3_ok|]. split; [exact (fun b => app_nil_r b)|]. split; [exact H|]. split; [exact Rt|].
  unfold j3observe in O. injection O as _ _ Ecm Lw Lg _.
  split; [repeat split; intros E; [rewrite E in Ecm|rewrite E in Lw|rewrite E in Lg]; discriminate|].
  split; [exact (h3_xsecure _ _ _ _ _ _ _ _ _ part3 strict _ S hostv3_ok (fun b => app_nil_r b) H Rt)|].
  split.
  - destruct (h3_chain_store_forward _ _ _ _ _ _ _ _ part3 strict _ S hostv3_ok (fun b => app_nil_r b) H Rt) as [C _].
    destruct (s_got _ _ _ (j_s2 S)) as [|a l] eqn:Eg; [discriminate Lg|].
    destruct (C 0 a eq_refl) as (s & c0 & x & _ & _ & _ & El & _). intros E. rewrite E in El. discriminate El.
  - intros s c0 x I. exact (proj1 (h3_commit_final _ _ _ _ _ _ _ _ _ _ _ _ _ H s c0 x I)).
Qed.

(** ** Z03 on the same runs: the composite specification holds,
    non-trivially, for any origin records. *)
Theorem chain_secure_sat (O : Type) (orgsB orgsF : nat -> O) :
  (exists S, JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\ NonTrivial1 S /\
     ChainSecure1 1000 never hostv_ex true part_ex strict O orgsB orgsF S) /\
  (exists S, HRex S /\ NonTrivial2 S /\
     ChainSecure2 H2State.p_lenient H2State.RServer 100 hostv_h2 O orgsB orgsF S) /\
  (exists S, JRex S /\ NonTrivial3 S /\
     ChainSecure3 reject3 H3Msg.p_h3 hostv3 O orgsB orgsF S) /\
  (exists S, JRB_rfc S /\ NonTrivial3 S /\
     ChainSecure3 reject_rfc H3Msg.p_h3 hostv3 O orgsB orgsF S).
Proof.
  split; [|split; [|split]].
  - destruct h1_final_sat as (S & _ & _ & H & N & _). exists S. split; [exact H|]. split; [exact N|].
    exact (h1_chain_secure 1000 never hostv_ex true part_ex strict O orgsB orgsF S H).
  - destruct h2_final_sat as (S & Hh & Hp & H & Rt & N & _). exists S. split; [exact H|]. split; [exact N|].
    exact (h2_chain_secure _ _ _ _ _ part_h2 _ _ strict O orgsB orgsF S Hh Hp H Rt).
  - destruct h3_final_sat as (S & Hh & Hp & H & Rt & N & _). exists S. split; [exact H|]. split; [exact N|].
    exact (h3_chain_secure _ _ _ _ _ _ _ _ part3 strict _ O orgsB orgsF S Hh Hp H Rt).
  - destruct h3_witness_bound_sat as (S & H & Rt & Ecm & Lg & _).
    pose proof (j3reachb_reach _ _ _ _ _ _ _ _ _ _ _ _ S H) as Hr.
    exists S. split; [exact H|].
    split.
    + split; [rewrite Ecm; discriminate|]. split; [|intros E; rewrite E in Lg; discriminate].
      destruct (h3_chain_safe _ _ _ _ _ _ _ _ _ part3 _ _ _ hostv3_ok (fun b => app_nil_r b)
                  (spec_full_tr_ws_sp strict) (spec_full_stable strict) S Hr Rt) as ((_ & P & _) & _).
      intros E. pose proof (prefix_by_length _ _ _ P) as L. destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S Hr) as (_ & Ef & _). rewrite Ef, E, Lg in L. cbn in L. lia.
    + exact (h3_chain_secure _ _ _ _ _ _ _ _ part3 strict _ O orgsB orgsF S hostv3_ok (fun b => app_nil_r b) Hr Rt).
Qed.

(** ** R03: the origin condition fires.  On the HTTP/2 run the commit list
    is [[3; 1]] and the back end got two requests.  A back-end record
    [orgs_b2] that gives request [i] the origin of the [i]-th committed
    stream, and front-end labels that name each stream by its number,
    agree through the commit list ([OriginAgree]) with two distinct
    origins; [ChainSecure2]'s origin conjunct then gives each back-end
    request its stream, carrying that stream's origin. *)
Definition orgs_b2 (i : nat) : nat := nth i [3; 1] 0.
Definition orgs_f2 (s : nat) : nat := s.

Theorem h2_origin_fires_sat :
  exists S, HRex S /\ NonTrivial2 S /\
    CrossOrigin.OriginAgree nat orgs_b2 orgs_f2 (h_cm S) (length (s_got _ _ _ (h_s2 S))) /\
    orgs_b2 0 <> orgs_b2 1 /\
    length (s_got _ _ _ (h_s2 S)) = 2 /\
    (forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
      exists s rin, nth_error (h_cm S) i = Some s /\ orgs_b2 i = orgs_f2 s /\
        front_h2 S s rin /\ R_h2 hostv_h2 rin a).
Proof.
  destruct chain_h2_witness as (S & H & Ob & _ & Rt).
  pose proof Ob as Ob'. unfold hobserve in Ob'. injection Ob' as _ Ecm Lw Lg _ _.
  assert (Hc : ChainSecure2 H2State.p_lenient H2State.RServer 100 hostv_h2 nat orgs_b2 orgs_f2 S)
    by exact (h2_chain_secure _ _ _ _ _ part_h2 _ _ strict nat orgs_b2 orgs_f2 S hostv_h2_ok (fun b => app_nil_r b) H Rt).
  assert (A : CrossOrigin.OriginAgree nat orgs_b2 orgs_f2 (h_cm S) (length (s_got _ _ _ (h_s2 S)))).
  { intros i Hi. rewrite Lg in Hi. rewrite Ecm. unfold orgs_b2, orgs_f2.
    destruct i as [|[|i]]; [reflexivity|reflexivity|lia]. }
  exists S. split; [exact H|]. split.
  - repeat split; intros E; [rewrite E in Ecm|rewrite E in Lw|rewrite E in Lg]; discriminate.
  - split; [exact A|]. split; [unfold orgs_b2; cbn; discriminate|]. split; [exact Lg|].
    destruct Hc as (_ & Ho & _). exact (Ho A).
Qed.
