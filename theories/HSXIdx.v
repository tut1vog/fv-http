(** * HS637: the client's filing order, from the execution rules

    HS636's [HSXPin.recs_match] carries [HSXPin.RecIndexed] as a
    premise: the j-th record the client filed belongs to group j.  The
    review (HS-F275) is right that this already carries part of the
    attribution obligation, so this file derives it instead of assuming
    it, on the runs the review named: no interim response is filed, and
    no group is skipped.

    Both conditions are stated on the runs of a configuration, not on
    the records of the two ends:

    - every response the client filed is final for the request it is
      filed under, so a step that files advances the place of the first
      waiting request ([HFClientConn.ki_final] does that work);
    - no group below that place is left without a record, so a step
      that advances the place also files.

    Given those, the keys of [c_got] are [0, 1, ...] in order
    ([got_keys_seq]), and the labels of the run carry exactly those keys
    ([recs_keys]), so [RecIndexed] follows ([recs_indexed]).

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFCut
  HFDuplexEx HFMultiEx SORead H1Joint
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSLayout HSProjReq HSProjResp HSPipe HSFull HSAfter HSXObs HSXViews HSXFirst HSXPipe HSXTile HSXMixed HSXJoin HSXPin HSXSem HSGot
  RCore5 RField5.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The runs this file is about *)

Definition FilesInOrder (c : ccfg) (d : scfg) : Prop :=
  forall l k s, STRun c d l (k, s) ->
    (forall i r q, In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q -> is_final q r = true) /\
    (forall i, i < c_owner k -> got_of i (c_got k) <> []).

(** ** What one step does to the records and to the place *)

Lemma jstep_got c d k s k' s' : KInv c k -> JStep c d (k, s) (k', s') ->
  (c_got k' = c_got k /\ c_owner k' = c_owner k) \/
  (c_got k' = c_got k /\ c_owner k' = S (c_owner k)) \/
  (exists r q os, c_got k' = c_got k ++ [(c_owner k, r)] /\ c_sent k' = c_sent k /\
     c_wait k = q :: os /\ (c_owner k' = c_owner k \/ c_owner k' = S (c_owner k))).
Proof.
  intros KI H.
  inversion H as [k0 k1 s0 KS B F E1 E2|k0 s0 s1 SS B F E1 E2]; subst.
  - destruct (kstep_got _ _ _ KI KS) as [(Eg & [Eo|Eo])|(r & q & os & x' & ck & _ & Ew & _ & _ & _ & Es & Eg & Eo)].
    + left. split; [exact Eg|exact Eo].
    + right. left. split; [exact Eg|exact Eo].
    + right. right. exists r, q, os. split; [exact Eg|]. split; [exact Es|]. split; [exact Ew|exact Eo].
  - left. split; [reflexivity|reflexivity].
Qed.

Lemma jlab_rec k s k' s' i r : c_got k' = c_got k ++ [(i, r)] ->
  jlab (k, s) (k', s') = JRec i (cpos k) (cpos k').
Proof.
  intros Eg. unfold jlab. cbn [fst].
  rewrite Eg, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

(** ** The labels of a run carry the keys of [c_got] *)

Theorem recs_keys c d l b : STRun c d l b ->
  map (fun x => fst (fst x)) (recs l) = map fst (c_got (fst b)).
Proof.
  induction 1 as [|l b b' R IH H Dn]; [reflexivity|].
  destruct b as (k, s). destruct b' as (k', s'). cbn [fst] in *.
  pose proof (strun_steady _ _ _ _ R) as Sy.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (Rk & _ & _ & _).
  pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI.
  destruct (jstep_got _ _ _ _ _ _ KI H) as [(Eg & _)|[(Eg & _)|(r & q & os & Eg & _)]].
  - rewrite recs_snoc, (jlab_none_eq _ _ _ _ Eg), app_nil_r, Eg. exact IH.
  - rewrite recs_snoc, (jlab_none_eq _ _ _ _ Eg), app_nil_r, Eg. exact IH.
  - rewrite recs_snoc, (jlab_rec _ _ _ _ _ _ Eg).
    cbn [map]. rewrite map_app, IH, Eg, map_app. cbn [map fst]. reflexivity.
Qed.

(** ** The keys are [0, 1, ...] *)

Lemma nth_error_seq_start st n j v : nth_error (seq st n) j = Some v -> v = st + j.
Proof.
  revert st j. induction n as [|n IH]; intros st [|j] N; cbn [seq nth_error] in N; try discriminate.
  - injection N as <-. lia.
  - apply IH in N. lia.
Qed.

Theorem got_keys_seq c d l k s :
  FilesInOrder c d -> STRun c d l (k, s) ->
  map fst (c_got k) = seq 0 (c_owner k) /\ length (c_got k) = c_owner k.
Proof.
  intros Fio T. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction T as [|l b b' R IH H Dn]; intros k0 s0 Eb.
  - injection Eb as <- <-. cbn. split; [reflexivity|reflexivity].
  - subst b'. destruct b as (k, s). cbn [fst snd] in *.
    pose proof (strun_steady _ _ _ _ R) as Sy.
    destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (Rk & _ & _ & _).
    pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI.
    pose proof (ST_step _ _ _ _ _ R H Dn) as R'.
    pose proof (strun_steady _ _ _ _ R') as Sy'.
    destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy')) as (Rk' & _ & _ & _).
    pose proof (krun_inv _ _ _ (cfresh_inv c) Rk') as KI'.
    destruct (IH k s eq_refl) as (Eseq & Elen).
    assert (Below : forall j r, In (j, r) (c_got k) -> j < c_owner k).
    { intros j r I. assert (Ik : In j (map fst (c_got k)))
        by (apply (in_map fst _ (j, r)) in I; exact I).
      rewrite Eseq in Ik. apply in_seq in Ik. lia. }
    destruct (jstep_got _ _ _ _ _ _ KI H) as [(Eg & Eo)|[(Eg & Eo)|(r & q & os & Eg & Es & Ew & Eo)]].
    + rewrite Eg, Eo. split; [exact Eseq|exact Elen].
    + exfalso. destruct (Fio _ _ _ R') as (_ & NoSkip). cbn [fst snd] in NoSkip.
      apply (NoSkip (c_owner k) ltac:(lia)). rewrite Eg. exact (got_of_none _ _ Below).
    + destruct (ki_waits _ _ KI) as (done & Ed).
      pose proof (owner_at _ _ Ed) as Eow.
      assert (Nq : nth_error (c_sent k0) (c_owner k) = Some q).
      { rewrite Es, Ed, Eow, nth_error_app2, Nat.sub_diag by lia. rewrite Ew. reflexivity. }
      assert (Fin : is_final q r = true).
      { destruct (Fio _ _ _ R') as (AllFinal & _). cbn [fst snd] in AllFinal.
        apply (AllFinal (c_owner k) r q); [rewrite Eg; apply in_or_app; right; left; reflexivity|exact Nq]. }
      assert (Lo : c_owner k < c_owner k0)
        by (exact (ki_final _ _ KI' (c_owner k) r q
             ltac:(rewrite Eg; apply in_or_app; right; left; reflexivity) Nq Fin)).
      assert (Eo' : c_owner k0 = S (c_owner k)) by (destruct Eo as [E|E]; lia).
      rewrite Eg, Eo', map_app. cbn [map fst].
      split; [rewrite Eseq, seq_S; cbn [Nat.add]; reflexivity|].
      rewrite length_app. cbn [length]. lia.
Qed.

(** ** HS-F275: [RecIndexed] is a theorem on these runs *)

Theorem recs_indexed c d l k s : FilesInOrder c d -> STRun c d l (k, s) -> HSXPin.RecIndexed l.
Proof.
  intros Fio T j x N.
  pose proof (recs_keys _ _ _ _ T) as Ek. cbn [fst] in Ek.
  destruct (got_keys_seq _ _ _ _ _ Fio T) as (Eseq & _).
  assert (Ej : nth_error (map (fun y => fst (fst y)) (recs l)) j = Some (fst (fst x)))
    by (rewrite nth_error_map, N; reflexivity).
  rewrite Ek, Eseq in Ej. apply nth_error_seq_start in Ej. lia.
Qed.

(** ** HS-F276: the octets are the server's output, under complete delivery

    [HSXPin.recs_match] states its layout against [c_all k], what the
    client received.  [HFConn.conn_ends] already puts that inside the
    server's output; once the client has received all of it and has
    nothing left unparsed, the two coincide, so the intervals are
    intervals of the server's own output. *)

Theorem match_bytes c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (forall j ws, j < c_owner k -> nth_error (vgroups s) j = Some ws -> ws <> []) ->
  HSXPin.RecIndexed l ->
  rlen (recs l) = cpos k ->
  length (recs l) = c_owner k ->
  c_owner k <= length (c_sent k) ->
  c_in k = [] -> length (s_out s) <= length (c_all k) ->
  exists us, s_out s = concat us /\ length us = c_owner k /\
    (forall i u, nth_error us i = Some u -> exists q ws h,
       nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
       Wrote (req_method q) (offers_upgrade q) ws u false h) /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u, nth_error us i = Some u /\
         a = length (concat (firstn i us)) /\ e = a + length u).
Proof.
  intros T F Rk Lt Ne Ri Er Lr Lo Ein Ll.
  assert (Ec : cpos k + length (c_in k) = length (c_all k))
    by (unfold cpos; rewrite Ein; cbn [length]; lia).
  destruct (HSXPin.recs_match _ _ _ _ _ T F Rk Lt Ne Ri Er Lr Lo Ec) as (us & Ea & Lu & Hw & Hc).
  rewrite Ein, app_nil_r in Ea.
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & _ & _ & Bo).
  destruct Bo as (b & Eb).
  assert (Zb : b = []).
  { destruct b as [|x b]; [reflexivity|].
    exfalso. rewrite Eb, length_app in Ll. cbn [length] in Ll. lia. }
  subst b. rewrite app_nil_r in Eb.
  exists us. split; [rewrite Eb, Ea; reflexivity|]. split; [exact Lu|].
  split; [exact Hw|exact Hc].
Qed.

(** ** HS-F277: the other two archived runs

    The single request of HS630 and the heterogeneous pipeline of HS633
    meet the premises of [HSXPin.recs_match] as well.  No new run is
    built: the framing premise comes from [HSAnswer.framings_no_refusal]
    (both servers refused nothing), and the rest are facts of those
    runs' own states. *)

Theorem first_match : exists us, c_all ak4 = concat us ++ c_in ak4 /\
  length us = c_owner ak4 /\
  (forall i u, nth_error us i = Some u -> exists q ws h,
     nth_error (c_sent ak4) i = Some q /\ nth_error (vgroups as4) i = Some ws /\
     Wrote (req_method q) (offers_upgrade q) ws u false h) /\
  (forall i a e, In (i, a, e) (recs HSXFirst.l_first) -> i < c_owner ak4 ->
     exists u, nth_error us i = Some u /\
       a = length (concat (firstn i us)) /\ e = a + length u).
Proof.
  assert (NR : NoRefusal as4).
  { intros i a N. destruct i as [|[|[|i]]]; vm_compute in N;
      first [discriminate N | injection N as <-; eexists; reflexivity | destruct i; discriminate N]. }
  assert (Lt : forall j r, In (j, r) (c_got ak4) -> j < c_owner ak4).
  { intros j r I. vm_compute in I.
    destruct I as [E|F]; [injection E as <- _|contradiction]. vm_compute. lia. }
  assert (Ne : forall j ws, j < c_owner ak4 -> nth_error (vgroups as4) j = Some ws -> ws <> []).
  { intros j ws L N. assert (Lj : j < 1) by (vm_compute in L; lia).
    destruct j as [|j]; [|lia]. vm_compute in N. injection N as <-. discriminate. }
  assert (Ri : HSXPin.RecIndexed HSXFirst.l_first).
  { intros [|j] x N; vm_compute in N;
      [injection N as <-; reflexivity|destruct j; discriminate N]. }
  exact (HSXPin.recs_match cl2 origin_idle HSXFirst.l_first ak4 as4 HSXFirst.first_run
    (framings_no_refusal _ _ NR) ltac:(left; reflexivity) Lt Ne Ri
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity)).
Qed.

Theorem mix_match : exists us, c_all HSXMixed.mix_k = concat us ++ c_in HSXMixed.mix_k /\
  length us = c_owner HSXMixed.mix_k /\
  (forall i u, nth_error us i = Some u -> exists q ws h,
     nth_error (c_sent HSXMixed.mix_k) i = Some q /\
     nth_error (vgroups HSXMixed.mix_s) i = Some ws /\
     Wrote (req_method q) (offers_upgrade q) ws u false h) /\
  (forall i a e, In (i, a, e) (recs HSXMixed.l_mix) -> i < c_owner HSXMixed.mix_k ->
     exists u, nth_error us i = Some u /\
       a = length (concat (firstn i us)) /\ e = a + length u).
Proof.
  assert (NR : NoRefusal HSXMixed.mix_s).
  { intros i a N. destruct i as [|[|[|i]]]; vm_compute in N;
      first [discriminate N | injection N as <-; eexists; reflexivity | destruct i; discriminate N]. }
  assert (Lt : forall j r, In (j, r) (c_got HSXMixed.mix_k) -> j < c_owner HSXMixed.mix_k).
  { intros j r I. vm_compute in I.
    destruct I as [E|[E|F]]; [injection E as <- _|injection E as <- _|contradiction];
      vm_compute; lia. }
  assert (Ne : forall j ws, j < c_owner HSXMixed.mix_k ->
    nth_error (vgroups HSXMixed.mix_s) j = Some ws -> ws <> []).
  { intros j ws L N. assert (Lj : j < 2) by (vm_compute in L; lia).
    destruct j as [|[|j]]; [| |lia]; vm_compute in N; injection N as <-; discriminate. }
  assert (Ri : HSXPin.RecIndexed HSXMixed.l_mix).
  { intros [|[|j]] x N; vm_compute in N;
      [injection N as <-; reflexivity|injection N as <-; reflexivity|destruct j; discriminate N]. }
  exact (HSXPin.recs_match cl2 origin2 HSXMixed.l_mix HSXMixed.mix_k HSXMixed.mix_s
    HSXMixed.mix_run (framings_no_refusal _ _ NR) ltac:(left; reflexivity) Lt Ne Ri
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity)).
Qed.

(** ** HS637: interval, attribution and the whole group's semantics at once

    The review pointed at [HSGot.steady_said_sim], which already gives
    the whole group: on a steady connection with the framing and reading
    obligations, the responses the client filed for group [i] are
    [Response.rsp_sim] to the group the server decided - content equal,
    fields and trailers similar.  [SORead.strun_steady] turns the run of
    HS636 into that [Steady], so the two halves compose without any new
    execution evidence. *)

Theorem recs_full c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (forall j ws, j < c_owner k -> nth_error (vgroups s) j = Some ws -> ws <> []) ->
  HSXPin.RecIndexed l ->
  rlen (recs l) = cpos k ->
  length (recs l) = c_owner k ->
  c_owner k <= length (c_sent k) ->
  cpos k + length (c_in k) = length (c_all k) ->
  exists us, c_all k = concat us ++ c_in k /\ length us = c_owner k /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u q ws h, nth_error us i = Some u /\
         a = length (concat (firstn i us)) /\ e = a + length u /\
         nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
         Wrote (req_method q) (offers_upgrade q) ws u false h /\
         Forall2 rsp_sim ws (got_of i (c_got k))).
Proof.
  intros T F Rk Lt Ne Ri Er Lr Lo Ec.
  destruct (HSXPin.recs_match _ _ _ _ _ T F Rk Lt Ne Ri Er Lr Lo Ec) as (us & Ea & Lu & Hw & Hc).
  pose proof (strun_steady _ _ _ _ T) as Sy.
  exists us. split; [exact Ea|]. split; [exact Lu|].
  intros i a e I Li.
  destruct (Hc i a e I Li) as (u & Nu & Ea1 & Ee1).
  destruct (Hw i u Nu) as (q & ws & h & Nq & Nws & W).
  destruct (HSGot.steady_said_sim _ _ _ _ i Sy F Rk Li) as (ws' & Nws' & Fsim).
  assert (Ews : ws' = ws) by exact (HSXPin.nth_error_det _ _ _ _ Nws' Nws).
  subst ws'.
  exists u, q, ws, h. split; [exact Nu|]. split; [exact Ea1|]. split; [exact Ee1|].
  split; [exact Nq|]. split; [exact Nws|]. split; [exact W|exact Fsim].
Qed.

(** ** HS637: what is missing between [SpRun.fs_sim] and HCC-X's [RField5.fsame]

    [Response.rsp_sim] gives the fields and the trailers only up to
    [SpRun.fs_sim]: same name, and values equal after [sq], which
    squeezes runs of spaces.  HCC-X's agreement uses [RField5.fsame],
    which for a name outside [HFField.std_lists] asks for the values
    themselves to be equal.  Those are not the same demand, and the gap
    is exactly the space runs: two field lists can be [fs_sim] and not
    [fsame].  So the step from [rsp_sim] to HCC-X's view agreement needs
    either the list-valued reading of the name or a normalisation of its
    value - it does not follow from [rsp_sim] alone. *)

Definition fx1 : list field := [(B "x-a", B "p  q")].
Definition fx2 : list field := [(B "x-a", B "p q")].

Theorem fs_sim_not_fsame : fs_sim fx1 fx2 /\ ~ fsame fx1 fx2.
Proof.
  split.
  - constructor; [split; [reflexivity|vm_compute; reflexivity]|constructor].
  - intros H. specialize (H (B "x-a")). vm_compute in H. discriminate H.
Qed.
