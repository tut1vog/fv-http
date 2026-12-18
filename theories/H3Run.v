(** * Y04: a non-vacuous HTTP/3 -> nginx -> HTTP/1.1 execution

    An executable step for [H3Chain.J3Step] in store and forward
    ([j3step_fn], sound: [j3run_sound]) and one concrete run through it
    ([chain_h3_witness]):

    - stream 0 sends its HEADERS frame and leaves the stream open;
    - stream 4 sends a HEADERS frame and its FIN, all its data arrives;
    - the QPACK sections of both streams arrive (static references: a
      GET of "/" on stream 4, a POST of "/a" on stream 0);
    - nginx commits stream 4 (Data Recvd, request accepted at that QPACK
      state) and writes its translation; the back end reads it;
    - stream 0 sends a DATA frame "hi" and its FIN, all its data arrives;
      nginx commits stream 0 and writes POST /a with content "hi", read
      off the DATA frame of this run; the back end reads it.

    Every hypothesis of [H3Chain.h3_chain_corresp] is met for this
    configuration (Host value, [part], the RFC back end [spec_full_mr
    strict] reading the bytes nginx sends, [ReqFwdSp.qw_bytes_sp], its
    stability, and [rt_ok] of the run's writes), so
    [chain_h3_witness_corresp] instantiates it: commit 0 is stream 4,
    commit 1 is stream 0, each [R_h2]-related to the request nginx
    accepted on that stream with the QPACK state it committed under.
    QPACK decoding (a section is bound to its stream, not to the HEADERS
    bytes) stays the model's (A7/A9). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  DownOrder NgxPolicy NgxH2Pair RelayClose ChainTrace ChainRun H2Chain H3Chain.
From FvHttp Require H2Msg NgxH3 H3Wire H3Msg QpackH3 Qpack H1Ser Abnf.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Inductive h3ev :=
| E3Frame (sid : nat) (d : bytes) (fin : bool)
| E3All (sid : nat)
| E3Qpack (e : QpackH3.qcev)
| E3Commit (sid : nat)
| E3Back (e : ev qwrite).

Section Fn.
  Variables (lim : nat) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable wb : qwrite -> bytes.
  Variable mr2 : mreader request byte.

  (** nginx's write for a stream ([chunked] is false: the request has a
      known length when it is forwarded whole). *)
  Definition f_fn (c0 : QpackH3.qconn) (s : nat) (x : bytes) : option qwrite :=
    match H3Wire.h3_front reject true x with
    | H3Wire.NOk m =>
        match QpackH3.dq_conn s c0 0 (H3Wire.n_header m) with
        | H3Msg.QdOk hs => ngx_v2_fwd NgxH3.ngx3_section hostv buffering part hs false (concat (H3Wire.n_data m))
        | _ => None
        end
    | _ => None
    end.

  Lemma f_fn_sound c0 s x w : f_fn c0 s x = Some w -> ngx_h3_fwd reject hostv buffering part c0 s x w.
  Proof.
    unfold f_fn. destruct (H3Wire.h3_front reject true x) as [m| | | |] eqn:Ef; try discriminate.
    destruct (QpackH3.dq_conn s c0 0 (H3Wire.n_header m)) as [hs| |] eqn:Ed; try discriminate.
    intros E. exists m, hs, false. auto.
  Qed.

  Definition accepted_b (c : QpackH3.qconn) (s : nat) (x : bytes) : bool :=
    match H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c) mp true x with H3Msg.OAccept _ => true | _ => false end.

  Lemma accepted_b_sound c dr rb s :
    memb s dr && accepted_b c s (rb s) = true -> commit_ok false reject mp c dr rb s.
  Proof.
    rewrite andb_true_iff. intros [M A]. split; [exact (memb_true _ _ M)|].
    unfold accepted_b in A. destruct (H3Msg.h3_outcome_q _ _ _ _ _) as [| | | | |q|] eqn:Eo; try discriminate.
    exists q. exact Eo.
  Qed.

  Definition h3s_fn (t : h3st) (e : h3ev) : option (h3st * list qwrite) :=
    match e with
    | E3Frame sid d fin =>
        if Nat.eqb (sid mod 4) 0 && Nat.ltb (sid / 4) lim && negb (memb sid (t_sk t)) then
          Some (H3St (Nat.max (t_n t) (S (sid / 4))) (t_sk t ++ (if fin then [sid] else [])) (t_dr t) (t_cm t) (t_c t)
                     (upd (t_rb t) sid (t_rb t sid ++ d)) (t_log t) (t_ws t), [])
        else None
    | E3All sid =>
        if memb sid (t_sk t) && negb (memb sid (t_dr t)) then
          Some (H3St (t_n t) (t_sk t) (t_dr t ++ [sid]) (t_cm t) (t_c t) (t_rb t) (t_log t) (t_ws t), [])
        else None
    | E3Qpack ev =>
        match QpackH3.qc_step qpf sget promised (t_c t) ev with
        | Some c' => Some (H3St (t_n t) (t_sk t) (t_dr t) (t_cm t) c' (t_rb t) (t_log t) (t_ws t), [])
        | None => None
        end
    | E3Commit sid =>
        if memb sid (h3_opened (t_n t)) && negb (memb sid (t_cm t)) && (memb sid (t_dr t) && accepted_b (t_c t) sid (t_rb t sid)) then
          match f_fn (t_c t) sid (t_rb t sid) with
          | Some w => Some (H3St (t_n t) (t_sk t) (t_dr t) (t_cm t ++ [sid]) (t_c t) (t_rb t)
                               (t_log t ++ [(sid, t_c t, t_rb t sid)]) (t_ws t ++ [w]), [w])
          | None => None
          end
        else None
    | E3Back _ => None
    end.

  Lemma h3s_fn_sound t e t' nw : h3s_fn t e = Some (t', nw) ->
    H3S lim false reject mp qpf sget promised hostv buffering part t t' nw.
  Proof.
    destruct e as [sid d fin|sid|ev|sid|e]; cbn [h3s_fn]; intros H.
    - destruct (Nat.eqb (sid mod 4) 0) eqn:E1; [|discriminate]. destruct (Nat.ltb (sid / 4) lim) eqn:E2; [|discriminate].
      destruct (memb sid (t_sk t)) eqn:E3; [discriminate|]. injection H as <- <-.
      apply SFrame; [apply Nat.eqb_eq, E1|apply Nat.ltb_lt, E2|apply memb_false, E3].
    - destruct (memb sid (t_sk t)) eqn:E1; [|discriminate]. destruct (memb sid (t_dr t)) eqn:E2; [discriminate|].
      injection H as <- <-. apply SAll; [apply memb_true, E1|apply memb_false, E2].
    - destruct (QpackH3.qc_step qpf sget promised (t_c t) ev) as [c'|] eqn:E; [|discriminate].
      injection H as <- <-. eapply SQpack. exact E.
    - destruct (memb sid (h3_opened (t_n t))) eqn:E1; [|discriminate]. destruct (memb sid (t_cm t)) eqn:E2; [discriminate|].
      destruct (memb sid (t_dr t) && accepted_b (t_c t) sid (t_rb t sid)) eqn:E3; [|discriminate].
      destruct (f_fn (t_c t) sid (t_rb t sid)) as [w|] eqn:Ew; [|discriminate]. cbn in H. injection H as <- <-.
      apply SCommit; [apply memb_true, E1|apply memb_false, E2|apply accepted_b_sound, E3|apply f_fn_sound, Ew].
    - discriminate.
  Qed.

  Definition j3step_fn (S : j3) (e : h3ev) : option j3 :=
    match e with
    | E3Back e =>
        match e with
        | EWrite _ _ | EAbort _ _ _ => None
        | _ => option_map (fun s2' => J3 (j_h3 S) s2') (step_fn byte qwrite request wb mr2 (j_s2 S) e)
        end
    | _ =>
        if s_fclosed _ _ _ (j_s2 S) then None else
        match h3s_fn (j_h3 S) e with
        | Some (t', nw) => Some (J3 t' (write_all (j_s2 S) nw))
        | None => None
        end
    end.

  Fixpoint j3run (S : j3) (es : list h3ev) : option j3 :=
    match es with
    | [] => Some S
    | e :: es => match j3step_fn S e with Some S' => j3run S' es | None => None end
    end.

  Abbreviation JS := (J3Step lim false reject mp qpf sget promised hostv buffering part wb mr2).

  Lemma j3step_fn_sound S e S' : j3step_fn S e = Some S' -> JS S S'.
  Proof.
    intros H. destruct e as [sid d fin|sid|qe|sid|e]; cbv beta iota delta [j3step_fn] in H;
      try (destruct (s_fclosed _ _ _ (j_s2 S)) eqn:Fc; [discriminate H|];
           match type of H with context[h3s_fn ?t ?x] => destruct (h3s_fn t x) as [[t' nw]|] eqn:E end;
           [|discriminate H]; injection H as <-;
           apply J3Front; [eapply h3s_fn_sound; exact E|exact Fc]).
    destruct e as [w|w k|d| |]; try discriminate H;
      destruct (step_fn _ _ _ _ _ _ _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
      (refine (J3Back _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (step_fn_sound _ _ _ _ qw_ok_ws_rt _ _ _ _ _ E)); exact I).
  Qed.

  Variable t0 : Qpack.dqtable.
  Abbreviation JR := (J3Reach lim false reject mp qpf sget promised hostv buffering part wb mr2 t0).

  Theorem j3run_sound es : forall S S', JR S -> j3run S es = Some S' -> JR S'.
  Proof.
    induction es as [|e es IH]; intros S S' R H; cbn in H.
    - injection H as <-. exact R.
    - destruct (j3step_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' (J3RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (j3step_fn_sound S e S1 E)) H).
  Qed.
End Fn.

(** ** The run *)
Definition f_post : field := (H2Msg.pname H2Msg.PkMethod, b2 "POST").
Definition f_path_a : field := (H2Msg.pname H2Msg.PkPath, b2 "/a").

(** Static table: entries 0-3 are [H3Msg]'s GET request, 4-5 a POST method and path. *)
Definition sget3 : nat -> option field :=
  fun i => nth_error [H3Msg.f_method; H3Msg.f_scheme; H3Msg.f_authority; H3Msg.f_path; f_post; f_path_a] i.

Definition sec_get : QpackH3.qsec :=
  QpackH3.mkQSec 0 0 [QpackH3.FStatic 0 None; QpackH3.FStatic 1 None; QpackH3.FStatic 2 None; QpackH3.FStatic 3 None].
Definition sec_post : QpackH3.qsec :=
  QpackH3.mkQSec 0 0 [QpackH3.FStatic 4 None; QpackH3.FStatic 1 None; QpackH3.FStatic 2 None; QpackH3.FStatic 5 None].

(** HEADERS (type 1, length 0) and DATA (type 0, length 2, "hi"). *)
Definition b_hdr : bytes := [Byte.x01; Byte.x00].
Definition b_data : bytes := [Byte.x00; Byte.x02] ++ b2 "hi".

Definition hostv3 : bytes := b2 "b".
Definition part3 (d : bytes) : list bytes := [d].
Definition reject3 (_ : nat) : bool := false.

Abbreviation j3run3 := (j3run 100 reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp (spec_full_mr strict)).

Definition ev_front1 : list h3ev :=
  [E3Frame 0 b_hdr false; E3Frame 4 b_hdr true; E3All 4;
   E3Qpack (QpackH3.CSection 4 0 sec_get); E3Qpack (QpackH3.CSection 0 1 sec_post); E3Commit 4].

Definition run1 : option j3 := j3run3 (j3init QpackH3.ex_t0) ev_front1.

Definition ev_mid (S : j3) : list h3ev :=
  [E3Back (EDeliver qwrite (length (concat (map ReqFwdSp.qw_bytes_sp (t_ws (j_h3 S)))))); E3Back (ERead qwrite);
   E3Frame 0 b_data true; E3All 0; E3Commit 0].

Definition run2 : option j3 :=
  match run1 with Some X => j3run3 X (ev_mid X) | None => None end.

Definition ev_end (S : j3) : list h3ev :=
  [E3Back (EDeliver qwrite (length (concat (map ReqFwdSp.qw_bytes_sp (t_ws (j_h3 S)))))); E3Back (ERead qwrite)].

Definition run3 : option j3 :=
  match run2 with Some X => j3run3 X (ev_end X) | None => None end.

Lemma run3_some : exists S, run3 = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Abbreviation JRex := (J3Reach 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp (spec_full_mr strict) QpackH3.ex_t0).

Lemma run3_reach S : run3 = Some S -> JRex S.
Proof.
  unfold run3, run2. destruct run1 as [S1|] eqn:E1; [|discriminate].
  destruct (j3run3 S1 (ev_mid S1)) as [S2|] eqn:E2; [|discriminate]. intros E3.
  pose proof (j3run_sound _ _ _ _ _ _ _ _ _ _ _ _ ev_front1 _ _ (J3R0 _ _ _ _ _ _ _ _ _ _ _ _ _) E1) as R1.
  pose proof (j3run_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 E2) as R2.
  exact (j3run_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R2 E3).
Qed.

Definition j3observe (S : j3) :=
  (t_sk (j_h3 S), t_dr (j_h3 S), t_cm (j_h3 S), length (t_ws (j_h3 S)), length (s_got _ _ _ (j_s2 S)),
   map (fun r => (req_method r, req_target r, field_values s_host (req_fields r), req_body r)) (s_got _ _ _ (j_s2 S))).

Theorem chain_h3_witness :
  exists S, JRex S /\
    j3observe S = ([4; 0], [4; 0], [4; 0], 2, 2,
                   [(b2 "GET", b2 "/", [b2 "b"], []); (b2 "POST", b2 "/a", [b2 "b"], b2 "hi")]) /\
    rt_ok (t_ws (j_h3 S)).
Proof.
  destruct run3_some as [S HS]. exists S. split; [exact (run3_reach S HS)|].
  vm_compute in HS. injection HS as <-. split; [vm_compute; reflexivity|].
  repeat constructor.
Qed.

Lemma hostv3_ok : H1Ser.field_ok (host_hdr hostv3) && Abnf.matchb host_value hostv3 = true.
Proof. vm_compute. reflexivity. Qed.

(** [h3_chain_corresp] with every hypothesis discharged: each back-end
    commit has exactly one stream, the one nginx committed in that
    position, with the bytes and QPACK state of that commit; stream 4's
    GET is commit 0, stream 0's POST (content "hi" from its DATA frame)
    is commit 1. *)
Theorem chain_h3_witness_corresp :
  exists S, JRex S /\ t_cm (j_h3 S) = [4; 0] /\ length (s_got _ _ _ (j_s2 S)) = 2 /\
    (forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
      exists c0 x rin, nth_error (t_log (j_h3 S)) i = Some (nth i [4; 0] 0, c0, x) /\
        H3Req reject3 c0 (nth i [4; 0] 0) x rin /\ R_h2 hostv3 rin a) /\
    (forall i j, i < 2 -> j < 2 -> nth i (t_cm (j_h3 S)) 0 = nth j (t_cm (j_h3 S)) 0 -> i = j).
Proof.
  destruct chain_h3_witness as (S & H & O & Rt).
  unfold j3observe in O. injection O as _ _ Ecm _ Lg _.
  exists S. split; [exact H|]. split; [exact Ecm|]. split; [exact Lg|].
  destruct (h3_chain_corresp_sp _ _ _ _ _ _ _ _ _ part3 strict _ S hostv3_ok (fun b => app_nil_r b) H Rt) as [C Inj].
  split.
  - intros i a Ea. destruct (C i a Ea) as (s & w & c0 & x & rin & Es & _ & El & _ & _ & Hr & R).
    rewrite Ecm in Es. exists c0, x, rin. rewrite (nth_error_nth _ _ 0 Es). auto.
  - intros i j Li Lj E. apply Inj; [lia|lia|exact E].
Qed.
