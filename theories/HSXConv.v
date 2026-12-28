(** * HS638: the filing condition along one run, and the server's own record

    HS637's [HSXIdx.FilesInOrder] is stated on every run of a
    configuration.  The review (HS-F281) is right that this is too
    strong: a configuration that allows interim responses does not
    thereby make each of its normal executions file one.  This file
    states the same two conditions along the run at hand and its
    prefixes ([FiledRun]), re-derives the filing order from that, and
    checks the condition is not vacuous on HS630's run.

    It also closes HS-F282: [HFMulti.vgroups_below] turns the group
    [HSGot.steady_said_sim] names into the server's own completed record
    [s_said], once the index is below [s_done]; [HFMulti.received_written]
    gives that bound from the run itself, with no two-end assumption.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFCut
  HFDuplexEx HFMultiEx SORead H1Joint
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSLayout HSProjReq HSProjResp HSPipe HSFull HSAfter HSXObs HSXViews HSXFirst HSXPipe HSXTile HSXMixed HSXJoin HSXPin HSXSem HSGot HSXIdx
  RCore5 RField5 SNField.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The filing condition, state by state

    [FiledAt] is what [HSXIdx.FilesInOrder] asked of every state of
    every run: each filed response is final for the request it is filed
    under, and no place below the first waiting one is left without a
    record.  Both are read off one client state. *)

Definition FiledAt (k : cconn) : Prop :=
  (forall i r q, In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q -> is_final q r = true) /\
  (forall i, i < c_owner k -> got_of i (c_got k) <> []).

(** [FiledRun] is [SORead.STRun] with [FiledAt] demanded at each state
    the run passes through - the run at hand and its prefixes, not every
    run of the configuration. *)

Inductive FiledRun (c : ccfg) (d : scfg) : list jev -> cconn * sconn -> Prop :=
| FR_here : FiledRun c d [] jfresh
| FR_step l b b' : FiledRun c d l b -> JStep c d b b' ->
    s_done (snd b') <= length (c_sent (fst b')) -> FiledAt (fst b') ->
    FiledRun c d (l ++ [jlab b b']) b'.

Lemma filed_strun c d l b : FiledRun c d l b -> STRun c d l b.
Proof. induction 1 as [|l b b' _ IH H Dn _]; [apply ST_here|exact (ST_step _ _ _ _ _ IH H Dn)]. Qed.

(** The old hypothesis is a special case: a configuration all of whose
    runs file in order gives [FiledRun] for each of them. *)
Lemma filed_of_order c d l b : HSXIdx.FilesInOrder c d -> STRun c d l b -> FiledRun c d l b.
Proof.
  intros Fio. induction 1 as [|l b b' R IH H Dn]; [apply FR_here|].
  apply (FR_step _ _ _ _ _ IH H Dn). destruct b' as (k', s').
  exact (Fio _ _ _ (ST_step _ _ _ _ _ R H Dn)).
Qed.

(** ** The filing order, from the condition along the run *)

Theorem got_keys_filed c d l k s : FiledRun c d l (k, s) ->
  map fst (c_got k) = seq 0 (c_owner k) /\ length (c_got k) = c_owner k.
Proof.
  intros Fr. remember (k, s) as b eqn:Eb. revert k s Eb.
  induction Fr as [|l b b' Fr IH H Dn Fa]; intros k0 s0 Eb.
  - injection Eb as <- <-. cbn. split; [reflexivity|reflexivity].
  - subst b'. destruct b as (k, s). cbn [fst snd] in *.
    pose proof (filed_strun _ _ _ _ Fr) as R.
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
    destruct (HSXIdx.jstep_got _ _ _ _ _ _ KI H) as [(Eg & Eo)|[(Eg & Eo)|(r & q & os & Eg & Es & Ew & Eo)]].
    + rewrite Eg, Eo. split; [exact Eseq|exact Elen].
    + exfalso. destruct Fa as (_ & NoSkip). cbn [fst snd] in NoSkip.
      apply (NoSkip (c_owner k) ltac:(lia)). rewrite Eg. exact (got_of_none _ _ Below).
    + destruct (ki_waits _ _ KI) as (done & Ed).
      pose proof (owner_at _ _ Ed) as Eow.
      assert (Nq : nth_error (c_sent k0) (c_owner k) = Some q).
      { rewrite Es, Ed, Eow, nth_error_app2, Nat.sub_diag by lia. rewrite Ew. reflexivity. }
      assert (Fin : is_final q r = true).
      { destruct Fa as (AllFinal & _). cbn [fst snd] in AllFinal.
        apply (AllFinal (c_owner k) r q); [rewrite Eg; apply in_or_app; right; left; reflexivity|exact Nq]. }
      assert (Lo : c_owner k < c_owner k0)
        by (exact (ki_final _ _ KI' (c_owner k) r q
             ltac:(rewrite Eg; apply in_or_app; right; left; reflexivity) Nq Fin)).
      assert (Eo' : c_owner k0 = S (c_owner k)) by (destruct Eo as [E|E]; lia).
      rewrite Eg, Eo', map_app. cbn [map fst].
      split; [rewrite Eseq, seq_S; cbn [Nat.add]; reflexivity|].
      rewrite length_app. cbn [length]. lia.
Qed.

Theorem recs_indexed_filed c d l k s : FiledRun c d l (k, s) -> HSXPin.RecIndexed l.
Proof.
  intros Fr j x N.
  pose proof (HSXIdx.recs_keys _ _ _ _ (filed_strun _ _ _ _ Fr)) as Ek. cbn [fst] in Ek.
  destruct (got_keys_filed _ _ _ _ _ Fr) as (Eseq & _).
  assert (Ej : nth_error (map (fun y => fst (fst y)) (recs l)) j = Some (fst (fst x)))
    by (rewrite nth_error_map, N; reflexivity).
  rewrite Ek, Eseq in Ej. apply HSXIdx.nth_error_seq_start in Ej. lia.
Qed.

(** ** HS-F282: from the group the client read to the server's own record *)

Theorem said_index c d k s i : Steady c d (k, s) -> Framings k s -> reads k ->
  pre_final (s_pre s) = false -> i < c_owner k -> i < s_done s.
Proof.
  intros Sy F Rk P L. pose proof (received_written _ _ _ _ _ Sy F Rk L) as W.
  destruct W as [W|(W & _)]; rewrite (vdone_open _ P) in W; lia.
Qed.

Theorem said_group c d k s i : Steady c d (k, s) -> Framings k s -> reads k ->
  pre_final (s_pre s) = false -> i < c_owner k ->
  nth_error (vgroups s) i = nth_error (s_said s) i.
Proof.
  intros Sy F Rk P L. apply vgroups_below;
    [exact (said_done _ _ (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy)))))
    |exact (said_index _ _ _ _ _ Sy F Rk P L)].
Qed.

(** ** HS-F279: reading the field as a list does not close the gap

    The report of HS637 said that "the name is read as a list" would be
    enough to get from [SpRun.fs_sim] to [RField5.fsame].  That is too
    quick.  [Spec.list_elems] splits on commas and trims the edges of
    each element; a run of spaces inside an element survives it.  So for
    a name in [HFField.std_lists] too, [fs_sim] does not give
    [SNField.FKeep]. *)

Definition gx1 : list field := [(B "via", B "a  b")].
Definition gx2 : list field := [(B "via", B "a b")].

Theorem fs_sim_not_fkeep_list : fs_sim gx1 gx2 /\ ~ FKeep (B "via") gx1 gx2.
Proof.
  split.
  - constructor; [split; [reflexivity|vm_compute; reflexivity]|constructor].
  - intros H. vm_compute in H. destruct H as (E & _). discriminate E.
Qed.

(** What [fs_sim] does give, for every name: the values, and the
    elements of the list reading of those values, agree after [SpRun.sq].
    So the sufficient condition that is still missing is a
    normalisation of the value, not the list reading. *)

Lemma fsim_values n fs fs' : fs_sim fs fs' ->
  map sq (field_values n fs) = map sq (field_values n fs').
Proof.
  unfold field_values. induction 1 as [|f g fs fs' (En & Ev) _ IH]; [reflexivity|].
  cbn [filter]. rewrite En. destruct (bytes_eqb (lower (fst g)) n).
  - cbn [map]. rewrite Ev, IH. reflexivity.
  - exact IH.
Qed.

Theorem fs_sim_elems n fs fs' : fs_sim fs fs' ->
  map sq (list_elems (field_values n fs)) = map sq (list_elems (field_values n fs')).
Proof.
  intros S. rewrite <- 2 list_elems_sq. rewrite (fsim_values n _ _ S). reflexivity.
Qed.

(** ** The filing condition at the state the run ends in *)

Lemma filed_at_last c d l b : FiledRun c d l b -> FiledAt (fst b).
Proof.
  destruct 1 as [|l0 b0 b1 Fr H Dn Fa];
    [cbn; split; [intros i r q I _; destruct I|intros i L; cbn in L; lia]|exact Fa].
Qed.

(** ** The response correspondence of a normal HTTP/1.1 pipeline

    This is HS-VI-B's first group in one statement, with no HCC-X
    notion in it.  On a run that files in order, with the framings, the
    client still reading and no fully written response left unlogged,
    every record the client filed comes with:

    - the bytes it consumed, as an interval of the text the server wrote;
    - the request it belongs to, by its place in [c_sent];
    - the group the server completed for that request, by the same
      place in its own [s_said];
    - that group's text, as [HFDuplex.Wrote] produced it;
    - and the group matching the client's records for that place
      response by response, up to [Response.rsp_sim].

    The two premises that are not discharged here are the byte count
    [rlen (recs l) = cpos k] (every consumed byte is covered by a
    record) and [pre_final (s_pre s) = false]; both are conditions on
    one end. *)

Theorem normal_match c d l k s :
  FiledRun c d l (k, s) -> Framings k s -> reads k ->
  pre_final (s_pre s) = false -> rlen (recs l) = cpos k ->
  exists us, c_all k = concat us ++ c_in k /\ length us = c_owner k /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u q ws h, nth_error us i = Some u /\
         a = length (concat (firstn i us)) /\ e = a + length u /\
         nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
         Wrote (req_method q) (offers_upgrade q) ws u false h /\
         Forall2 rsp_sim ws (got_of i (c_got k))).
Proof.
  intros Fr F Rk P Er.
  pose proof (filed_strun _ _ _ _ Fr) as T.
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (got_keys_filed _ _ _ _ _ Fr) as (Eseq & Elen).
  destruct (filed_at_last _ _ _ _ Fr) as (_ & NoSkip). cbn [fst] in NoSkip.
  assert (Below : forall j r, In (j, r) (c_got k) -> j < c_owner k).
  { intros j r I. assert (Ik : In j (map fst (c_got k)))
      by (apply (in_map fst _ (j, r)) in I; exact I).
    rewrite Eseq in Ik. apply in_seq in Ik. lia. }
  assert (Ne : forall j ws, j < c_owner k -> nth_error (vgroups s) j = Some ws -> ws <> []).
  { intros j ws L N. destruct (HSGot.steady_said_sim _ _ _ _ _ Sy F Rk L) as (ws' & N' & Sim).
    rewrite N in N'. injection N' as <-. intros Ez. subst ws.
    destruct (got_of j (c_got k)) as [|x xs] eqn:Eg; [exact (NoSkip j L Eg)|inversion Sim]. }
  assert (Elr : length (recs l) = c_owner k).
  { pose proof (HSXIdx.recs_keys _ _ _ _ T) as Ek. cbn [fst] in Ek.
    transitivity (length (map (fun y => fst (fst y)) (recs l)));
      [symmetry; apply length_map|].
    rewrite Ek. transitivity (length (c_got k)); [apply length_map|exact Elen]. }
  assert (Ec : cpos k + length (c_in k) = length (c_all k)).
  { destruct (steady_minv _ _ _ Sy F) as (_ & _ & _ & M). cbn [fst snd] in M.
    destruct (M Rk) as (cons0 & T0 & Ca & _). unfold cpos. rewrite Ca, length_app. lia. }
  destruct (HSXIdx.recs_full _ _ _ _ _ T F Rk Below Ne (recs_indexed_filed _ _ _ _ _ Fr)
    Er Elr ltac:(unfold c_owner; lia) Ec) as (us & Ca & Lu & Hrec).
  exists us. split; [exact Ca|]. split; [exact Lu|].
  intros i a e I Li. destruct (Hrec i a e I Li) as (u & q & ws & h & Nu & Ea & Ee & Nq & Nw & W & Sim).
  assert (Ns : nth_error (s_said s) i = Some ws)
    by (rewrite <- (said_group _ _ _ _ _ Sy F Rk P Li); exact Nw).
  exists u, q, ws, h. split; [exact Nu|]. split; [exact Ea|]. split; [exact Ee|].
  split; [exact Nq|]. split; [exact Ns|]. split; [exact W|exact Sim].
Qed.

(** ** HS-F281: the condition is not vacuous

    HS630's run files in order at every state it passes through, so the
    general theorems above apply to it.  The step witnesses are the ones
    [HSXFirst.first_run] uses; what is added here is [FiledAt] at each
    state. *)

Theorem first_filed : FiledRun cl2 origin_idle HSXFirst.l_first (ak4, as4).
Proof.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") HFDuplexEx.ok3 HFDuplexEx.ok3_r CKeep) by exact after_ok3_octets.
  assert (Wr : Replied (Took gq) [HFDuplexEx.ok3_r] HFDuplexEx.ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (HFDuplexEx.ok3 ++ z) (CRead HFDuplexEx.ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Fq : forall k : cconn, c_got k = [] -> c_owner k = 0 -> FiledAt k).
  { intros k Eg Eo. split; [intros i r q I _; rewrite Eg in I; destruct I|].
    intros i L. rewrite Eo in L. lia. }
  assert (F1 : FiledAt ak1) by (apply Fq; reflexivity).
  assert (F2 : FiledAt ak2) by (apply Fq; reflexivity).
  assert (F3 : FiledAt ak3) by (apply Fq; reflexivity).
  assert (F4 : FiledAt ak4).
  { split.
    - intros i r q I N. cbn in I. destruct I as [E|[]]. injection E as <- <-.
      cbn in N. injection N as <-. vm_compute. reflexivity.
    - intros i L. assert (Ei : i = 0) by (vm_compute in L; lia). subst i.
      vm_compute. discriminate. }
  assert (T1 : FiledRun cl2 origin_idle [JNone] (ak1, sfresh)).
  { exact (FR_step cl2 origin_idle [] (cfresh, sfresh) (ak1, sfresh) (FR_here _ _)
             (J_client cl2 origin_idle cfresh ak1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F1). }
  assert (T2 : FiledRun cl2 origin_idle [JNone; JNone] (ak2, sfresh)).
  { exact (FR_step cl2 origin_idle [JNone] (ak1, sfresh) (ak2, sfresh) T1
             (J_client cl2 origin_idle ak1 ak2 sfresh
                (K_write cl2 ak1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F2). }
  assert (T3 : FiledRun cl2 origin_idle [JNone; JNone; JNone] (ak2, as1)).
  { exact (FR_step cl2 origin_idle [JNone; JNone] (ak2, sfresh) (ak2, as1) T2
             (J_server cl2 origin_idle ak2 sfresh as1
                (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F2). }
  assert (T4 : FiledRun cl2 origin_idle [JNone; JNone; JNone; JNone] (ak2, as2)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (FR_step cl2 origin_idle [JNone; JNone; JNone] (ak2, as1) (ak2, as2) T3
             (J_server cl2 origin_idle ak2 as1 as2
                (W_take origin_idle as1 (Took gq) Reading [] false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F2).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T5 : FiledRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3)).
  { refine (FR_step cl2 origin_idle [JNone; JNone; JNone; JNone] (ak2, as2) (ak2, as3) T4
             (J_server cl2 origin_idle ak2 as2 as3
                (W_answer origin_idle as2 (Took gq) [HFDuplexEx.ok3_r] HFDuplexEx.ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F2).
    intros _ E. discriminate E. }
  assert (T6 : FiledRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4)).
  { exact (FR_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3) (ak2, as4) T5
             (J_server cl2 origin_idle ak2 as3 as4
                (W_write origin_idle as3 HFDuplexEx.ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F2). }
  assert (T7 : FiledRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4)).
  { exact (FR_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4) (ak3, as4) T6
             (J_client cl2 origin_idle ak2 ak3 as4
                (K_arrive cl2 ak2 HFDuplexEx.ok3 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F3). }
  pose proof (Cs []) as C1. rewrite app_nil_r in C1.
  exact (FR_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4) (ak4, as4) T7
           (J_client cl2 origin_idle ak3 ak4 as4
              (K_final cl2 ak3 gq [] HFDuplexEx.ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia) F4).
Qed.

(** ** HS630's run under the general theorem *)

Theorem first_normal : exists us, c_all ak4 = concat us ++ c_in ak4 /\
  length us = c_owner ak4 /\
  (forall i a e, In (i, a, e) (recs HSXFirst.l_first) -> i < c_owner ak4 ->
     exists u q ws h, nth_error us i = Some u /\
       a = length (concat (firstn i us)) /\ e = a + length u /\
       nth_error (c_sent ak4) i = Some q /\ nth_error (s_said as4) i = Some ws /\
       Wrote (req_method q) (offers_upgrade q) ws u false h /\
       Forall2 rsp_sim ws (got_of i (c_got ak4))).
Proof.
  assert (NR : NoRefusal as4).
  { intros i a N. destruct i as [|[|[|i]]]; vm_compute in N;
      first [discriminate N | injection N as <-; eexists; reflexivity | destruct i; discriminate N]. }
  exact (normal_match cl2 origin_idle HSXFirst.l_first ak4 as4 first_filed
    (framings_no_refusal _ _ NR) ltac:(left; reflexivity)
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
Qed.

(** ** HS-F280: what would close the field gap, and where the
    information is lost

    [SpRun.fs_sim] becomes outright equality as soon as both sides'
    values are already squeezed, so "the value is normalised" is a
    sufficient condition that can be checked at each end on its own.
    This is the only one of the two conditions the HS637 report named
    that survives ([fs_sim_not_fkeep_list] rules out the other). *)

Definition Squeezed (fs : list field) : Prop := Forall (fun f => sq (snd f) = snd f) fs.

Theorem fs_sim_norm fs fs' : fs_sim fs fs' -> Squeezed fs -> Squeezed fs' -> fs = fs'.
Proof.
  induction 1 as [|f g fs fs' (En & Ev) _ IH]; intros N1 N2; [reflexivity|].
  inversion N1 as [|f0 fs0 E1 N1' Ex1]; subst. inversion N2 as [|g0 fs0' E2 N2' Ex2]; subst.
  destruct f as (n1, v1). destruct g as (n2, v2). cbn [fst snd] in *.
  f_equal; [f_equal; [exact En|rewrite <- E1, <- E2; exact Ev]|exact (IH N1' N2')].
Qed.

Lemma fsame_same fs : fsame fs fs.
Proof.
  intros n. unfold FKeep. destruct (memb n HFField.std_lists);
    [split; [reflexivity|intros _; reflexivity]|reflexivity].
Qed.

Corollary fs_sim_fsame_norm fs fs' : fs_sim fs fs' -> Squeezed fs -> Squeezed fs' -> fsame fs fs'.
Proof. intros S N1 N2. rewrite (fs_sim_norm _ _ S N1 N2). apply fsame_same. Qed.

(** So for a response pair the client and the server agree on, the HCC-X
    field view follows once both ends' field and trailer values are
    squeezed. *)
Corollary rsp_sim_fsame r r' : rsp_sim r r' ->
  Squeezed (rsp_fields r) -> Squeezed (rsp_fields r') ->
  Squeezed (rsp_trailers r) -> Squeezed (rsp_trailers r') ->
  fsame (rsp_fields r) (rsp_fields r') /\ fsame (rsp_trailers r) (rsp_trailers r').
Proof.
  intros (_ & _ & _ & Sf & _ & St) N1 N2 N3 N4.
  split; [exact (fs_sim_fsame_norm _ _ Sf N1 N2)|exact (fs_sim_fsame_norm _ _ St N3 N4)].
Qed.
