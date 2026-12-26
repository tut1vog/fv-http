(** * SD-II-O, second round, part 2 (file SOResp): the source of each response in a group (SD353-C)

    [SORead.InstAttribV] places every response record inside the text of
    the right group.  It says nothing about where in the group: the review
    of #696 (section 4) asks whether a group's source being right makes
    each response's source right.  It does not:

    - [lax_inst_v]: on HS's lax crossing run ([HSIdle.lax_crossing_run],
      HS274) the server's only group is the connection's own 408 whose
      body is the text of a 200 ([HSIdle.r408b]); a lax client skips the
      408's head and files the 200 under its request 0.  The record lies
      inside group 0's text and the group is the answer to log entry 0:
      [InstAttribV] holds, on the record of that step ([lax_label]).  The
      client has a 200 the server never decided.
    - [InstAttribR] asks more: the record's octets are exactly the text of
      one response of the group ([Piece]: its place among the group's
      interim responses and the final one).  [lax_not_r]: it fails there.
    - Controls, on given records: the pipeline's two records pass
      ([pipe_r]); the swap of [SORead.swap_not_inst] fails ([swap_not_r]);
      [attrib_r_v]: [InstAttribR] gives the group containment of
      [InstAttribV].

    - [inst_attrib_r] (O-O2-6): on every labelled HF run whose client is
      still reading, [InstAttribR] holds for the records of complete
      groups ([recs_p] is the invariant; [wrote_piece] cuts a group's text
      at the responses read; [HFDuplex.front_read] makes the client's
      lenient text the server's strict one); [pipeline_r].

    The lax run is not [Steady]
    ([HSIdle.head_known_not_attrib]), so it is outside
    [SORead.inst_attrib_v] and no HF guarantee is contradicted. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response Server HFContext HFOctets HFSeq HFServerConn HFClientRead HFClientConn HFConn HFDuplex HFMulti HFDuplexEx HFMultiEx HSRefuse HSIdle SORead.
Import ListNotations.

(** The [j]-th response [r] of a group written as [w] has text [t], after
    the texts [p] of the interim responses before it. *)
Inductive Piece (m : bytes) (up : bool) : list response -> bytes -> nat -> response -> bytes -> bytes -> Prop :=
| P_last r w d k : Wrote m up [r] w d k -> Piece m up [r] w 0 r [] w
| P_first r u k0 ws w : RspOctets rstrict m u r k0 -> interim (rsp_status r) = true -> ws <> [] -> Piece m up (r :: ws) (u ++ w) 0 r [] u
| P_next r u k0 ws w j r' p t : RspOctets rstrict m u r k0 -> interim (rsp_status r) = true -> Piece m up ws w j r' p t ->
    Piece m up (r :: ws) (u ++ w) (S j) r' (u ++ p) t.

Lemma piece_within m up ws w j r p t : Piece m up ws w j r p t -> exists z, w = p ++ t ++ z.
Proof.
  induction 1 as [r w d k _|r u k0 ws w _ _ _|r u k0 ws w j r' p t _ _ _ (z & Ez)].
  - exists []. rewrite app_nil_r. reflexivity.
  - exists w. reflexivity.
  - exists z. rewrite Ez, !app_assoc. reflexivity.
Qed.

(** The candidate by response: the record is the text of one response of
    group [i], at its place, in what the server wrote and the client got. *)
Definition InstAttribR (k : cconn) (s : sconn) (l : list jev) : Prop :=
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
  exists v0 w ws m up j r p t, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\ nth_error (vgroups s) i = Some ws /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ Piece m up ws w j r p t /\
    a = length v0 + length p /\ e = length v0 + length p + length t.

Corollary attrib_r_v k s l i a e : InstAttribR k s l -> In (i, a, e) (recs l) -> i < c_owner k ->
  exists v0 w ws, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\ nth_error (vgroups s) i = Some ws /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ length v0 <= a /\ e <= length v0 + length w.
Proof.
  intros IA I L. destruct (IA _ _ _ I L) as (v0 & w & ws & m & up & j & r & p & t & G & N & B1 & B2 & P & Ea & Ee).
  exists v0, w, ws. destruct (piece_within _ _ _ _ _ _ _ _ P) as (z & Ez).
  repeat (split; [eassumption|]). split; [lia|]. rewrite Ez, !length_app. lia.
Qed.

(** ** The lax crossing run *)
Definition l_lax : list jev := [JRec 0 (length head408) (length head408 + length smug_t)].

Lemma lax_label : jlab (km4, sm4 []) (km5, sm4 []) = JRec 0 (length head408) (length head408 + length smug_t).
Proof. vm_compute. reflexivity. Qed.

Lemma split408' : t408b = head408 ++ smug_t.
Proof. exact split408. Qed.

Theorem lax_inst_v : exists m, JRun cl_lax origin_late jfresh (km5, sm4 m) /\ InstAttribV km5 (sm4 m) l_lax /\
  c_got km5 = [(0, smug_r)] /\ s_said (sm4 m) = [[r408b]] /\ rsp_status smug_r = 200 /\ rsp_status r408b = 408.
Proof.
  destruct lax_crossing_run as (m & J). exists m. split; [exact J|]. split; [|repeat split].
  destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (run_inv _ _ _ (fresh_inv origin_late) Rs) as Iv.
  destruct (si_said _ _ Iv) as (h & u & U & P & _). cbn [s_out s_left s_pre sm4 s_done s_log s_said pre_text firstn] in U, P.
  change [Idled m] with ([] ++ [Idled m]) in P. change [[r408b]] with ([] ++ [[r408b]]) in P.
  destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w & Eu & P0 & Rp).
  assert (Ev : v' = []) by (inversion P0 as [|l rs v a ws w0 k0 _ _ E1 E2 E3 E4]; [reflexivity|destruct l; discriminate E1]).
  subst v'. cbn [app] in Eu. subst u. rewrite !app_nil_r in U. subst w.
  intros i a e I L. cbn in I. destruct I as [I|[]]. injection I as <- <- <-.
  exists [], (head408 ++ smug_t), [r408b]. cbn [firstn]. split; [constructor|]. split; [reflexivity|].
  split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; rewrite app_nil_r; reflexivity|].
  assert (0 < length smug_t) by (vm_compute; lia).
  split; [cbn [length]; lia|]. split; [vm_compute; lia|].
  left. split; [cbn; lia|]. exists (Idled m), h. split; [reflexivity|]. split; [reflexivity|]. exact Rp.
Qed.

(** [InstAttribR] says no: the only response of group 0 is the final 408,
    whose text starts at 0; the record starts after its head. *)
Theorem lax_not_r m : ~ InstAttribR km5 (sm4 m) l_lax.
Proof.
  intros IA. destruct (IA 0 (length head408) (length head408 + length smug_t) ltac:(left; reflexivity) ltac:(vm_compute; lia))
    as (v0 & w & ws & m' & up & j & r & p & t & G & N & _ & _ & P & Ea & _).
  cbn [firstn] in G. assert (E0 : v0 = []) by (remember [] as e0 eqn:Ee in G; destruct G as [|qs rs v' q' ws' w' h' _ _]; [reflexivity|destruct qs; discriminate Ee]).
  subst v0.
  cbn [vgroups sm4 s_said s_pre nth_error app] in N. injection N as <-.
  inversion P as [r0 w0 d k W|r0 u k0 ws0 w0 _ It Ne|r0 u k0 ws0 w0 j0 r' p0 t0 _ It P']; subst.
  - cbn in Ea. assert (0 < length head408) by (vm_compute; lia). lia.
  - exact (Ne eq_refl).
  - inversion P'.
Qed.

(** ** Controls on given records *)
Definition l_pipe : list jev := [JRec 0 0 (length ok3); JRec 1 (length ok3) (length ok3 + length ok3)].

Lemma ok3_piece : Piece (req_method gq) (offers_upgrade gq) [ok3_r] ok3 0 ok3_r [] ok3.
Proof. exact (P_last _ _ _ _ _ _ ok3_wrote). Qed.

Theorem pipe_r : InstAttribR two_k two_s l_pipe.
Proof.
  intros i a e I L. cbn in I. destruct I as [I|[I|[]]]; injection I as <- <- <-.
  - exists [], ok3, [ok3_r], (req_method gq), (offers_upgrade gq), 0, ok3_r, [], ok3. cbn [firstn].
    split; [constructor|]. split; [reflexivity|].
    split; [exists ok3; reflexivity|]. split; [exists ok3; reflexivity|]. split; [exact ok3_piece|]. cbn. split; reflexivity.
  - exists ok3, ok3, [ok3_r], (req_method gq), (offers_upgrade gq), 0, ok3_r, [], ok3.
    split; [change (firstn 1 (c_sent two_k)) with ([] ++ [gq]); change (firstn 1 (vgroups two_s)) with ([] ++ [[ok3_r]]);
      change ok3 with ([] ++ ok3) at 1; exact (GT_snoc _ _ _ _ _ _ _ GT_nil ok3_wrote)|].
    split; [reflexivity|]. split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; rewrite app_nil_r; reflexivity|].
    split; [exact ok3_piece|]. split; vm_compute; reflexivity.
Qed.

Theorem swap_not_r : ~ InstAttribR two_k two_s l_swap.
Proof.
  intros IA. destruct (IA 1 0 (length ok3) ltac:(cbn; left; reflexivity) ltac:(vm_compute; lia))
    as (v0 & w & ws & m & up & j & r & p & t & G0 & _ & B1 & _ & _ & Ea & _).
  change (firstn 1 (c_sent two_k)) with [gq] in G0. change (firstn 1 (vgroups two_s)) with [[ok3_r]] in G0.
  destruct (gtexts_one _ _ _ G0) as (h0 & W0).
  assert (E : v0 = ok3).
  { destruct B1 as (b & Eb). cbn [c_all two_k] in Eb. rewrite <- app_assoc in Eb.
    exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W0 ok3_wrote (eq_sym Eb)). }
  subst v0. assert (0 < length ok3) by (vm_compute; lia). lia.
Qed.

(** ** Toward O-O2-6: a group's text, cut at the responses read *)
Lemma itext_nil' m p : IText m [] p -> p = [].
Proof. intros T. remember [] as e0 eqn:Ee in T. destruct T as [|l p0 r u k0 _ _ _ _]; [reflexivity|destruct l; discriminate Ee]. Qed.

Lemma itext_cons m r l p : IText m (r :: l) p ->
  exists u p' k0, p = u ++ p' /\ RspOctets rstrict m u r k0 /\ interim (rsp_status r) = true /\ says_close (rsp_fields r) = false /\ IText m l p'.
Proof.
  intros T. remember (r :: l) as L eqn:EL. revert r l EL.
  induction T as [|l0 p0 r0 u0 k0 T IH U I0 N]; intros r l EL; [discriminate EL|].
  destruct l0 as [|r1 l1].
  - cbn [app] in EL. injection EL as <- <-. rewrite (itext_nil' _ _ T).
    exists u0, [], k0. rewrite app_nil_r. cbn [app]. split; [reflexivity|]. split; [exact U|]. split; [exact I0|]. split; [exact N|constructor].
  - cbn [app] in EL. injection EL as <- El. destruct (IH r1 l1 eq_refl) as (u & p' & k1 & -> & U1 & I1 & N1 & T1).
    exists u, (p' ++ u0), k1. rewrite <- app_assoc. split; [reflexivity|]. split; [exact U1|]. split; [exact I1|]. split; [exact N1|].
    subst l. exact (IT_snoc _ _ _ _ _ _ T1 U I0 N).
Qed.

Lemma wrote_cut m up l p ws w d k b1 b2 : IText m l p -> Wrote m up (l ++ ws) w d k -> p ++ b1 = w ++ b2 -> ws <> [] ->
  exists w', w = p ++ w' /\ Wrote m up ws w' d k.
Proof.
  revert p w b1. induction l as [|r l IH]; intros p w b1 T W Eb Ne.
  - rewrite (itext_nil' _ _ T). exists w. auto.
  - destruct (itext_cons _ _ _ _ T) as (u & p' & k0 & -> & U & I0 & _ & T').
    cbn [app] in W. remember (r :: l ++ ws) as L eqn:EL in W.
    destruct W as [r' u' k' U' I' Hu|r' u' C|r' u' k1 ws' w' d' k'' U' I' N' W'].
    1,2: exfalso; apply Ne; injection EL as _ E; symmetry in E; apply app_eq_nil in E as [_ ->]; reflexivity.
    injection EL as <- ->. rewrite <- !app_assoc in Eb.
    destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U U' Eb) as [<- Eb'].
    destruct (IH _ _ _ T' W' Eb' Ne) as (w0 & -> & W0).
    exists w0. split; [rewrite app_assoc; reflexivity|exact W0].
Qed.

Lemma piece_lift m up l p ws w j r p0 t : IText m l p -> Piece m up ws w j r p0 t ->
  Piece m up (l ++ ws) (p ++ w) (length l + j) r (p ++ p0) t.
Proof.
  revert p. induction l as [|r1 l IH]; intros p T P.
  - rewrite (itext_nil' _ _ T). exact P.
  - destruct (itext_cons _ _ _ _ T) as (u & p' & k0 & -> & U & I0 & _ & T').
    rewrite <- !app_assoc. cbn [app length]. exact (P_next _ _ _ _ _ _ _ _ _ _ _ U I0 (IH _ T' P)).
Qed.

(** The response after the [l] read is a piece of the group, its text cut
    from the common stream. *)
Lemma wrote_piece m up l p r rest w d k b1 b2 : IText m l p -> Wrote m up (l ++ r :: rest) w d k -> p ++ b1 = w ++ b2 ->
  exists t, Piece m up (l ++ r :: rest) w (length l) r p t /\ (exists z, w = p ++ t ++ z) /\
    (rest = [] -> w = p ++ t) /\ (rest <> [] -> interim (rsp_status r) = true) /\ (d = false -> exists k0, RspOctets rstrict m t r k0).
Proof.
  intros T W Eb. destruct (wrote_cut _ _ _ _ _ _ _ _ _ _ T W Eb ltac:(discriminate)) as (w' & -> & W').
  destruct rest as [|r2 rest].
  - exists w'. pose proof (piece_lift _ _ _ _ _ _ _ _ _ _ T (P_last _ _ _ _ _ _ W')) as P. rewrite Nat.add_0_r, app_nil_r in P.
    split; [exact P|]. split; [exists []; rewrite app_nil_r; reflexivity|]. split; [reflexivity|]. split; [intros X; contradiction|].
    intros ->. remember [r] as L eqn:EL in W'. remember false as d0 eqn:Ed in W'.
    destruct W' as [r' u' k' U' I' Hu|r' u' C|r' u' k1 ws' w0 d' k'' U' I' N' W0]; [injection EL as <-; exists k'; exact U'|discriminate Ed|].
    injection EL as _ ->. destruct (wrote_nonempty _ _ _ _ _ _ W0 eq_refl).
  - remember (r :: r2 :: rest) as L eqn:EL in W'.
    destruct W' as [r' u' k' U' I' Hu|r' u' C|r' u k0 ws' w0 d' k'' U I0 N W0]; [discriminate EL|discriminate EL|].
    injection EL as E1 E2. subst r' ws'.
    exists u. pose proof (piece_lift _ _ _ _ _ _ _ _ _ _ T (P_first m up _ u k0 (r2 :: rest) w0 U I0 ltac:(discriminate))) as P.
    rewrite Nat.add_0_r, app_nil_r in P. split; [exact P|]. split; [exists w0; rewrite app_assoc; reflexivity|].
    split; [discriminate|]. split; [intros _; exact I0|intros _; exists k0; exact U].
Qed.

(** ** O-O2-6: [InstAttribR] on HF runs *)
Lemma got_of_app' i l t : got_of i (l ++ t) = got_of i l ++ got_of i t.
Proof. unfold got_of. rewrite filter_app, map_app. reflexivity. Qed.

Lemma vext_grows s s' o i ws : VExt s s' o -> nth_error (vgroups s) i = Some ws -> exists z, nth_error (vgroups s') i = Some (ws ++ z).
Proof.
  intros [E|[(ws1 & E & _)|(l & w0 & w1 & E0 & E1 & _)]] N.
  - exists []. rewrite E, app_nil_r. exact N.
  - exists []. rewrite E, app_nil_r, nth_error_app1; [exact N|apply nth_error_Some; rewrite N; discriminate].
  - rewrite E0 in N. rewrite E1. destruct (Nat.lt_ge_cases i (length l)) as [L|L].
    + exists []. rewrite app_nil_r, nth_error_app1 by exact L. rewrite nth_error_app1 in N by exact L. exact N.
    + rewrite nth_error_app2 in N |- * by exact L. destruct (i - length l) as [|j]; cbn in N |- *; [injection N as <-; exists w1; reflexivity|destruct j; discriminate N].
Qed.

Lemma vext_firstn s s' o i : VExt s s' o -> i <= o -> firstn i (vgroups s') = firstn i (vgroups s).
Proof.
  intros [E|[(ws1 & E & L)|(l & w0 & w1 & E0 & E1 & L)]] Li.
  - rewrite E. reflexivity.
  - rewrite E. apply firstn_app_le. lia.
  - rewrite E0, E1, !firstn_app_le by lia. reflexivity.
Qed.

(** What a record keeps: the place of its group, the texts of the
    responses of its group read before it, and the client's own reading. *)
Definition RecP (k : cconn) (s : sconn) (i a e : nat) : Prop :=
  i <= c_owner k /\
  exists q V0 l0 pn ro e0 xs r' x' ck u, nth_error (c_sent k) i = Some q /\
    GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) V0 /\ IText (req_method q) l0 pn /\
    S (length l0) <= length (got_of i (c_got k)) /\ (exists ws z, nth_error (vgroups s) i = Some ws /\ ws = l0 ++ z) /\
    ClientSays ro e0 (req_method q) xs (CRead r' x' ck) /\ xs = u ++ x' /\ Begins (V0 ++ pn ++ xs) (c_all k) /\
    a = length V0 + length pn /\ e = length V0 + length pn + length u.

Theorem recs_p c d l b : STRun c d l b -> Framings (fst b) (snd b) -> reads (fst b) -> forall i a e, In (i, a, e) (recs l) -> RecP (fst b) (snd b) i a e.
Proof.
  induction 1 as [|l b b' T IH H Dn]; intros F Rk i a e I; [cbn in I; contradiction|].
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (SY_step _ _ _ _ Sy H Dn) as Sy'.
  pose proof (framings_back _ _ _ _ H F) as F0.
  destruct (jstep_kept _ _ _ _ H) as (_ & _ & Gs & Ow & _). destruct (jstep_streams _ _ _ _ H) as (Ga & _ & _).
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (Rk0 & Rs0 & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  rewrite recs_snoc in I.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - (* a client step *)
    pose proof (reads_back _ _ _ S1 Rk) as Rk'. pose proof (kstep_got _ _ _ KI S1) as Kg.
    assert (Gg : forall j, length (got_of j (c_got k)) <= length (got_of j (c_got k'))).
    { intros j. destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)]; rewrite Eg; [lia|rewrite got_of_app', length_app; lia]. }
    assert (Keep : forall i a e, RecP k s' i a e -> RecP k' s' i a e).
    { intros i0 a0 e0 (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Lg & Wz & Cs & Ex & B & Ea & Ee).
      split; [lia|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
      assert (Li : i0 < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
      split; [destruct Gs as (t & Et); rewrite Et, nth_error_app1 by exact Li; exact Nq|].
      split; [rewrite (firstn_grows i0 (c_sent k) (c_sent k') ltac:(lia) Gs); exact G|]. split; [exact It|].
      split; [specialize (Gg i0); lia|]. split; [exact Wz|]. split; [exact Cs|]. split; [exact Ex|].
      split; [exact (begins_grows _ _ _ B Ga)|]. split; [exact Ea|exact Ee]. }
    apply in_app_or in I as [I|I]; [exact (Keep _ _ _ (IH F0 Rk' _ _ _ I))|].
    destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & Ew & Cs & Ei & Ea & Es & Eg & Ow1)].
    + rewrite (jlab_same (k, s') (k', s') Eg) in I. destruct I.
    + unfold jlab in I. cbn [fst] in I. rewrite Eg, nth_error_app2, Nat.sub_diag in I by lia. cbn in I.
      destruct I as [I|[]]. injection I as <- <- <-.
      destruct (steady_xinv _ _ _ Sy F0 Rk') as (V0 & pre & E0 & G0 & _ & It). cbn [fst snd] in *.
      destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & Eu & _).
      destruct (steady_minv _ _ _ Sy' F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
      assert (Eo : got_of (c_owner k) (c_got k') = got_of (c_owner k) (c_got k) ++ [r]) by (rewrite Eg, got_of_snoc, Nat.eqb_refl; reflexivity).
      assert (Ng : got_of (c_owner k) (c_got k') <> []) by (rewrite Eo; intros Z; apply app_eq_nil in Z as [_ Z]; discriminate Z).
      destruct (GI0 (c_owner k) (or_introl Ng)) as (ws & Nw & Fa & _).
      destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eow.
      assert (Nq : nth_error (c_sent k) (c_owner k) = Some q) by (rewrite Wd, Ew, Eow, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      set (n := length (got_of (c_owner k) (c_got k))).
      assert (Ln : S n <= length ws).
      { apply Forall2_length in Fa. rewrite length_firstn, Eo, length_app in Fa. cbn [length] in Fa. fold n in Fa. lia. }
      split; [lia|]. exists q, V0, (firstn n ws), pre, (c_role c), (c_end k), (c_in k), r, x', ck, u.
      split; [rewrite Es; exact Nq|]. split; [rewrite Es; exact G0|]. split; [exact (It ws q Nw Nq)|].
      split; [rewrite length_firstn, Eo, length_app; cbn [length]; fold n; lia|].
      split; [exists ws, (skipn n ws); split; [exact Nw|symmetry; apply firstn_skipn]|].
      split; [exact Cs|]. split; [exact Eu|]. split; [rewrite Ea, E0; exists []; rewrite !app_nil_r; reflexivity|].
      assert (Ek : c_all k = (V0 ++ pre) ++ c_in k) by (rewrite <- app_assoc; exact E0).
      split; [rewrite (cpos_app _ _ Ek), length_app; reflexivity|].
      unfold cpos. rewrite Ea, Ei, E0, Eu, !length_app. lia.
  - (* a server step *)
    rewrite jlab_same in I by reflexivity. cbn -[recs] in I. rewrite app_nil_r in I.
    destruct (IH F0 Rk _ _ _ I) as (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
    pose proof (sstep_vext _ _ _ _ _ R S1 (steady_minv _ _ _ Sy F0)) as Vx.
    destruct (vext_grows _ _ _ _ _ Vx Nw) as (z' & Nw').
    split; [exact Lo|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
    split; [exact Nq|]. split; [rewrite (vext_firstn _ _ _ _ Vx Lo); exact G|]. split; [exact It|]. split; [exact Lg|].
    split; [exists (ws ++ z'), (z ++ z'); split; [exact Nw'|rewrite Ez, app_assoc; reflexivity]|].
    auto.
Qed.

(** O-O2-6: on every labelled HF run the client is still reading, each
    record of a complete group is exactly the text of one response of it. *)
Theorem inst_piece c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
  exists v0 w ws m up j r p t, GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\ nth_error (vgroups s) i = Some ws /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ Piece m up ws w j r p t /\
    a = length v0 + length p /\ e = length v0 + length p + length t /\
    S j <= length (got_of i (c_got k)) /\ length (got_of i (c_got k)) = length ws.
Proof.
  intros T F Rk i a e I L.
  destruct (recs_p _ _ _ _ T F Rk _ _ _ I) as (_ & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
  cbn [fst snd] in *.
  destruct (inst_source _ _ _ _ _ T F Rk _ _ _ I L) as (v0 & w & q' & ws' & h & G0 & Nq' & Nw' & W & B1 & B2 & _).
  rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
  assert (BV : Begins V0 (c_all k)) by (destruct B as (y & Ey); exists (pn ++ xs ++ y); rewrite Ey, <- !app_assoc; reflexivity).
  assert (Bv : Begins v0 (c_all k)) by (destruct B1 as (y & Ey); exists (w ++ y); rewrite Ey, <- app_assoc; reflexivity).
  pose proof (begins_unique_gtexts _ _ _ _ _ G G0 BV Bv) as <-.
  pose proof (strun_steady _ _ _ _ T) as Sy. destruct (steady_minv _ _ _ Sy F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
  destruct (GI0 i (or_intror L)) as (ws1 & Nw1 & _ & Le). rewrite Nw in Nw1. injection Nw1 as <-. specialize (Le L).
  destruct z as [|r rest]; [rewrite Ez, app_nil_r in Le; lia|].
  destruct B as (y & Ey). destruct B1 as (y' & Ey').
  assert (Es : pn ++ (xs ++ y) = w ++ y') by (rewrite Ey in Ey'; rewrite <- !app_assoc in Ey'; apply app_inv_head in Ey'; exact Ey').
  rewrite Ez in W.
  destruct (wrote_piece _ _ _ _ _ _ _ _ _ _ _ It W Es) as (t & P & (zz & Ew) & _ & _ & Oc).
  destruct (Oc eq_refl) as (k0 & U).
  assert (Et : t ++ (zz ++ y') = xs ++ y).
  { rewrite Ew in Es. rewrite <- !app_assoc in Es. apply app_inv_head in Es. symmetry. exact Es. }
  destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U Et Cs) as (_ & Ev & _).
  assert (Etu : t = u).
  { rewrite Ev, Ex, <- app_assoc in Et. exact (app_inv_tail _ _ _ Et). }
  subst t. rewrite <- Ez in W, P.
  exists V0, w, ws, (req_method q), (offers_upgrade q), (length l0), r, pn, u.
  split; [exact G0|]. split; [exact Nw|]. split; [exists y'; exact Ey'|]. split; [exact B2|]. split; [exact P|]. split; [exact Ea|]. split; [exact Ee|]. split; [exact Lg|exact Le].
Qed.

Theorem inst_attrib_r c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> InstAttribR k s l.
Proof.
  intros T F Rk i a e I L. destruct (inst_piece _ _ _ _ _ T F Rk _ _ _ I L) as (v0 & w & ws & m & up & j & r & p & t & G & N & B1 & B2 & P & Ea & Ee & _).
  exists v0, w, ws, m, up, j, r, p, t. auto 10.
Qed.

Corollary pipeline_r : exists l, STRun cl2 origin2 l (two_k, two_s) /\ InstAttribR two_k two_s l.
Proof.
  destruct two_done as (Sy & F & _). destruct (steady_strun _ _ _ Sy) as (l & T).
  exists l. split; [exact T|exact (inst_attrib_r _ _ _ _ _ T F (or_introl eq_refl))].
Qed.

(** ** Toward O-O1-5 (PH-40): which pieces are interim *)
Lemma piece_index m up ws w j r p t : Piece m up ws w j r p t -> nth_error ws j = Some r.
Proof. induction 1; cbn; auto. Qed.

Lemma piece_interim m up ws w j r p t : Piece m up ws w j r p t -> S j < length ws -> interim (rsp_status r) = true.
Proof.
  induction 1 as [r w d k _|r u k0 ws w _ I0 _|r u k0 ws w j r' p t _ _ _ IH]; cbn [length]; intros L.
  - lia.
  - exact I0.
  - apply IH. lia.
Qed.

Lemma piece_last m up ws w j r p t : Piece m up ws w j r p t -> S j = length ws -> interim (rsp_status r) = false.
Proof.
  induction 1 as [r w d k W|r u k0 ws w _ _ Ne|r u k0 ws w j r' p t _ _ _ IH]; cbn [length]; intros L.
  - remember [r] as L0 eqn:EL in W. destruct W as [r' u' k' _ I'|r' u' C|r' u' k1 ws' w' d' k'' _ _ _ W'].
    + injection EL as <-. exact I'.
    + injection EL as <-. exact (proj1 (byclose_final _ _ _ C)).
    + injection EL as _ ->. destruct (wrote_nonempty _ _ _ _ _ _ W' eq_refl).
  - destruct ws; [contradiction|cbn in L; lia].
  - apply IH. lia.
Qed.

(** PH-40 on the new records: the client's last record under a complete
    group (as many records as responses it took there) is the text of the
    group's final response, never an interim one; every earlier record is
    an interim response. *)
Theorem last_read_final c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
  exists ws w m up j r p t, nth_error (vgroups s) i = Some ws /\ Piece m up ws w j r p t /\ nth_error ws j = Some r /\
    (S j = length (got_of i (c_got k)) -> interim (rsp_status r) = false) /\
    (S j < length (got_of i (c_got k)) -> interim (rsp_status r) = true).
Proof.
  intros T F Rk i a e I L. destruct (inst_piece _ _ _ _ _ T F Rk _ _ _ I L) as (v0 & w & ws & m & up & j & r & p & t & _ & N & _ & _ & P & _ & _ & Lg & Le).
  exists ws, w, m, up, j, r, p, t. split; [exact N|]. split; [exact P|]. split; [exact (piece_index _ _ _ _ _ _ _ _ P)|].
  split; intros X; [apply (piece_last _ _ _ _ _ _ _ _ P)|apply (piece_interim _ _ _ _ _ _ _ _ P)]; lia.
Qed.
