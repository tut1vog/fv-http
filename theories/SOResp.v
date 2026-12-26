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
From FvHttp Require Import Bytes Spec Response Server HFContext HFOctets HFSeq HFServerConn HFClientRead HFClientConn HFConn HFDuplex HFMulti HFDuplexEx HFMultiEx HSRefuse HSIdle SORead HFServerRead H1Ser HFExpectEx HFExpectConnEx.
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
Definition RecP (k : cconn) (s : sconn) (i n a e : nat) : Prop :=
  i <= c_owner k /\
  exists q V0 l0 pn ro e0 xs r' x' ck u, nth_error (c_sent k) i = Some q /\
    GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) V0 /\ IText (req_method q) l0 pn /\
    length l0 = n /\ S n <= length (got_of i (c_got k)) /\ (exists ws z, nth_error (vgroups s) i = Some ws /\ ws = l0 ++ z) /\
    ClientSays ro e0 (req_method q) xs (CRead r' x' ck) /\ xs = u ++ x' /\ Begins (V0 ++ pn ++ xs) (c_all k) /\
    a = length V0 + length pn /\ e = length V0 + length pn + length u.

(** ** SDII-F114: the place of a record among those of its request *)
Definition recs_at (i : nat) (l : list jev) : list (nat * nat) :=
  map (fun x => (snd (fst x), snd x)) (filter (fun x => Nat.eqb (fst (fst x)) i) (recs l)).

Lemma recs_at_snoc i l x : recs_at i (l ++ [x]) = recs_at i l ++
  match x with JRec j a e => if Nat.eqb j i then [(a, e)] else [] | JNone => [] end.
Proof. unfold recs_at. rewrite recs_snoc, filter_app, map_app. destruct x as [j a e|]; cbn; [destruct (Nat.eqb j i)|]; reflexivity. Qed.

Lemma in_recs_at i a e l : In (i, a, e) (recs l) -> exists n, nth_error (recs_at i l) n = Some (a, e).
Proof.
  intros I. apply In_nth_error. unfold recs_at. apply in_map_iff. exists (i, a, e). split; [reflexivity|].
  apply filter_In. split; [exact I|apply Nat.eqb_refl].
Qed.

(** The client's records are its readings: one record for each response
    it took, under the same request. *)
Theorem recs_got c d l b : STRun c d l b -> map (fun x => fst (fst x)) (recs l) = map fst (c_got (fst b)).
Proof.
  induction 1 as [|l b b' T IH H Dn]; [reflexivity|].
  rewrite recs_snoc, map_app, IH.
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (steady_run _ _ _ Sy) as R.
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  destruct (conn_ends _ _ _ _ R) as (Rk0 & _ & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - destruct (kstep_got _ _ _ KI S1) as [(Eg & _)|(r & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)].
    + rewrite jlab_same by exact Eg. cbn. rewrite app_nil_r, Eg. reflexivity.
    + unfold jlab. cbn [fst]. rewrite Eg, nth_error_app2, Nat.sub_diag by lia. cbn. rewrite map_app. reflexivity.
  - rewrite jlab_same by reflexivity. cbn. rewrite app_nil_r. reflexivity.
Qed.

Lemma count_map {A : Type} (f : A -> nat) i l : length (filter (fun x => Nat.eqb (f x) i) l) = length (filter (fun j => Nat.eqb j i) (map f l)).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (Nat.eqb (f x) i); cbn; rewrite IH; reflexivity. Qed.

Corollary recs_at_count c d l k s i : STRun c d l (k, s) -> length (recs_at i l) = length (got_of i (c_got k)).
Proof.
  intros T. pose proof (recs_got _ _ _ _ T) as E. cbn [fst] in E.
  unfold recs_at, got_of. rewrite !length_map, (count_map (fun x => fst (fst x))), (count_map fst), E. reflexivity.
Qed.

Theorem recs_p c d l b : STRun c d l b -> Framings (fst b) (snd b) -> reads (fst b) ->
  forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> RecP (fst b) (snd b) i n a e.
Proof.
  induction 1 as [|l b b' T IH H Dn]; intros F Rk i n a e I; [destruct n; discriminate I|].
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (SY_step _ _ _ _ Sy H Dn) as Sy'.
  pose proof (framings_back _ _ _ _ H F) as F0.
  destruct (jstep_kept _ _ _ _ H) as (_ & _ & Gs & Ow & _). destruct (jstep_streams _ _ _ _ H) as (Ga & _ & _).
  destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (Rk0 & Rs0 & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
  rewrite recs_at_snoc in I.
  inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
  - (* a client step *)
    pose proof (reads_back _ _ _ S1 Rk) as Rk'. pose proof (kstep_got _ _ _ KI S1) as Kg.
    assert (Gg : forall j, length (got_of j (c_got k)) <= length (got_of j (c_got k'))).
    { intros j. destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & _ & _ & _ & _ & _ & Eg & _)]; rewrite Eg; [lia|rewrite got_of_app', length_app; lia]. }
    assert (Keep : forall i n a e, RecP k s' i n a e -> RecP k' s' i n a e).
    { intros i0 n0 a0 e0 (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & Wz & Cs & Ex & B & Ea & Ee).
      split; [lia|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
      assert (Li : i0 < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
      split; [destruct Gs as (t & Et); rewrite Et, nth_error_app1 by exact Li; exact Nq|].
      split; [rewrite (firstn_grows i0 (c_sent k) (c_sent k') ltac:(lia) Gs); exact G|]. split; [exact It|]. split; [exact Ln|].
      split; [specialize (Gg i0); lia|]. split; [exact Wz|]. split; [exact Cs|]. split; [exact Ex|].
      split; [exact (begins_grows _ _ _ B Ga)|]. split; [exact Ea|exact Ee]. }
    destruct (Nat.lt_ge_cases n (length (recs_at i l))) as [Lt|Ge].
    { rewrite nth_error_app1 in I by exact Lt. exact (Keep _ _ _ _ (IH F0 Rk' _ _ _ _ I)). }
    rewrite nth_error_app2 in I by exact Ge.
    destruct Kg as [(Eg & _)|(r & q & os & x' & ck & _ & Ew & Cs & Ei & Ea & Es & Eg & Ow1)].
    + rewrite (jlab_same (k, s') (k', s') Eg) in I. destruct (n - length (recs_at i l)); discriminate I.
    + unfold jlab in I. cbn [fst] in I. rewrite Eg, nth_error_app2, Nat.sub_diag in I by lia. cbn in I.
      destruct (Nat.eqb (c_owner k) i) eqn:Ei0; [|destruct (n - length (recs_at i l)); discriminate I].
      apply Nat.eqb_eq in Ei0. subst i.
      destruct (n - length (recs_at (c_owner k) l)) as [|n1] eqn:En; [|destruct n1; discriminate I].
      cbn in I. injection I as <- <-.
      assert (Enl : n = length (recs_at (c_owner k) l)) by lia.
      rewrite (recs_at_count _ _ _ _ _ _ T) in Enl.
      destruct (steady_xinv _ _ _ Sy F0 Rk') as (V0 & pre & E0 & G0 & _ & It). cbn [fst snd] in *.
      destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & Eu & _).
      destruct (steady_minv _ _ _ Sy' F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
      assert (Eo : got_of (c_owner k) (c_got k') = got_of (c_owner k) (c_got k) ++ [r]) by (rewrite Eg, got_of_snoc, Nat.eqb_refl; reflexivity).
      assert (Ng : got_of (c_owner k) (c_got k') <> []) by (rewrite Eo; intros Z; apply app_eq_nil in Z as [_ Z]; discriminate Z).
      destruct (GI0 (c_owner k) (or_introl Ng)) as (ws & Nw & Fa & _).
      destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eow.
      assert (Nq : nth_error (c_sent k) (c_owner k) = Some q) by (rewrite Wd, Ew, Eow, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      assert (Ln : S n <= length ws).
      { apply Forall2_length in Fa. rewrite length_firstn, Eo, length_app in Fa. cbn [length] in Fa. lia. }
      split; [lia|]. exists q, V0, (firstn n ws), pre, (c_role c), (c_end k), (c_in k), r, x', ck, u.
      split; [rewrite Es; exact Nq|]. split; [rewrite Es; exact G0|]. split; [rewrite Enl; exact (It ws q Nw Nq)|].
      split; [rewrite length_firstn; lia|].
      split; [rewrite Eo, length_app; cbn [length]; lia|].
      split; [exists ws, (skipn n ws); split; [exact Nw|symmetry; apply firstn_skipn]|].
      split; [exact Cs|]. split; [exact Eu|]. split; [rewrite Ea, E0; exists []; rewrite !app_nil_r; reflexivity|].
      assert (Ek : c_all k = (V0 ++ pre) ++ c_in k) by (rewrite <- app_assoc; exact E0).
      split; [rewrite (cpos_app _ _ Ek), length_app; reflexivity|].
      unfold cpos. rewrite Ea, Ei, E0, Eu, !length_app. lia.
  - (* a server step *)
    rewrite jlab_same in I by reflexivity. rewrite app_nil_r in I.
    destruct (IH F0 Rk _ _ _ _ I) as (Lo & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
    pose proof (sstep_vext _ _ _ _ _ R S1 (steady_minv _ _ _ Sy F0)) as Vx.
    destruct (vext_grows _ _ _ _ _ Vx Nw) as (z' & Nw').
    split; [exact Lo|]. exists q, V0, l0, pn, ro, e1, xs, r', x', ck, u.
    split; [exact Nq|]. split; [rewrite (vext_firstn _ _ _ _ Vx Lo); exact G|]. split; [exact It|]. split; [exact Ln|]. split; [exact Lg|].
    split; [exists (ws ++ z'), (z ++ z'); split; [exact Nw'|rewrite Ez, app_assoc; reflexivity]|].
    auto.
Qed.

(** O-O2-6: on every labelled HF run the client is still reading, each
    record of a complete group is exactly the text of one response of it. *)
(** The [n]-th record under a complete group [i] is the [n]-th response of
    it, at its place; the group has as many responses as the client took. *)
Theorem inst_piece c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> forall i n a e, nth_error (recs_at i l) n = Some (a, e) -> i < c_owner k ->
  exists q v0 w ws h r p t, nth_error (c_sent k) i = Some q /\ GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\
    nth_error (vgroups s) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\ Piece (req_method q) (offers_upgrade q) ws w n r p t /\
    a = length v0 + length p /\ e = length v0 + length p + length t /\
    length (recs_at i l) = length ws.
Proof.
  intros T F Rk i n a e In0 L.
  destruct (recs_p _ _ _ _ T F Rk _ _ _ _ In0) as (_ & q & V0 & l0 & pn & ro & e1 & xs & r' & x' & ck & u & Nq & G & It & Ln & Lg & (ws & z & Nw & Ez) & Cs & Ex & B & Ea & Ee).
  cbn [fst snd] in *.
  assert (I : In (i, a, e) (recs l)).
  { apply nth_error_In in In0. unfold recs_at in In0. apply in_map_iff in In0 as ([[i' a'] e'] & E & Ix).
    apply filter_In in Ix as [Ix Q]. cbn in E, Q. injection E as -> ->. apply Nat.eqb_eq in Q. subst i'. exact Ix. }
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
  subst t. rewrite <- Ez in W, P. rewrite Ln in P.
  exists q, V0, w, ws, h, r, pn, u.
  split; [exact Nq|]. split; [exact G0|]. split; [exact Nw|]. split; [exact W|]. split; [exists y'; exact Ey'|]. split; [exact B2|]. split; [exact P|].
  split; [exact Ea|]. split; [exact Ee|]. rewrite (recs_at_count _ _ _ _ _ _ T). exact Le.
Qed.

Theorem inst_attrib_r c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> InstAttribR k s l.
Proof.
  intros T F Rk i a e I L. destruct (in_recs_at _ _ _ _ I) as (n & In0).
  destruct (inst_piece _ _ _ _ _ T F Rk _ _ _ _ In0 L) as (q & v0 & w & ws & h & r & p & t & _ & G & N & _ & B1 & B2 & P & Ea & Ee & _).
  exists v0, w, ws, (req_method q), (offers_upgrade q), n, r, p, t. auto 10.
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


(** ** The pieces of a group: one at each place, in order *)
Lemma piece_det m up ws w j r p t r' p' t' : Piece m up ws w j r p t -> Piece m up ws w j r' p' t' -> r = r' /\ p = p' /\ t = t'.
Proof.
  intros P. revert r' p' t'. induction P as [r w d k _|r u k0 ws w U1 _ Ne|r u k0 ws w j r1 p t U _ P IH]; intros r' p' t' P'.
  - remember [r] as L eqn:EL in P'. remember 0 as z eqn:Ez in P'.
    destruct P' as [r2 w2 d2 k2 _|r2 u2 k2 ws2 w2 _ _ Ne2|r2 u2 k2 ws2 w2 j2 r3 p2 t2 _ _ _]; [injection EL as <-; auto|injection EL as _ E; contradiction|discriminate Ez].
  - remember (r :: ws) as L eqn:EL in P'. remember (u ++ w) as W eqn:EW in P'. remember 0 as z eqn:Ez in P'.
    destruct P' as [r2 w2 d2 k2 _|r2 u2 k2 ws2 w2 U2 _ _|r2 u2 k2 ws2 w2 j2 r3 p2 t2 _ _ _]; [injection EL as _ E; subst; contradiction| |discriminate Ez].
    injection EL as <- <-. split; [reflexivity|split; [reflexivity|]].
    destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U2 U1 EW) as [-> _]. reflexivity.
  - remember (r :: ws) as L eqn:EL in P'. remember (u ++ w) as W eqn:EW in P'. remember (S j) as z eqn:Ez in P'.
    destruct P' as [r2 w2 d2 k2 _|r2 u2 k2 ws2 w2 _ _ _|r2 u2 k2 ws2 w2 j2 r3 p2 t2 U2 _ P2]; [discriminate Ez|discriminate Ez|].
    injection EL as <- <-. injection Ez as <-.
    destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U2 U EW) as [E1 E2]. subst u2 w2.
    destruct (IH _ _ _ P2) as (-> & -> & ->). auto.
Qed.

Lemma piece_nonempty m up ws w j r p t : Piece m up ws w j r p t -> t <> [].
Proof.
  induction 1 as [r w d k W|r u k0 ws w U _ _|]; [exact (wrote_text_nonempty _ _ _ _ _ _ W)|exact (proj1 (U false))|assumption].
Qed.

Lemma piece_order m up ws w j r p t j' r' p' t' : Piece m up ws w j r p t -> Piece m up ws w j' r' p' t' -> j < j' -> length p + length t <= length p'.
Proof.
  intros P. revert j' r' p' t'. induction P as [r w d k _|r u k0 ws w U _ _|r u k0 ws w j r1 p t U _ P IH]; intros j' r' p' t' P' L.
  - remember [r] as Lw eqn:EL in P'. destruct P' as [| |r2 u2 k2 ws2 w2 j2 r3 p2 t2 _ _ P2]; [lia|lia|].
    injection EL as _ ->. remember [] as e0 eqn:Ee in P2. destruct P2; discriminate Ee.
  - remember (r :: ws) as Lw eqn:EL in P'. remember (u ++ w) as W eqn:EW in P'.
    destruct P' as [| |r2 u2 k2 ws2 w2 j2 r3 p2 t2 U2 _ P2]; [lia|lia|].
    injection EL as <- <-. destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U2 U EW) as [E1 _]. subst u2. cbn [length]. rewrite length_app. lia.
  - remember (r :: ws) as Lw eqn:EL in P'. remember (u ++ w) as W eqn:EW in P'.
    destruct P' as [| |r2 u2 k2 ws2 w2 j2 r3 p2 t2 U2 _ P2]; [lia|lia|].
    injection EL as <- <-. destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U2 U EW) as [E1 E2]. subst u2 w2.
    rewrite !length_app. pose proof (IH _ _ _ _ P2 ltac:(lia)). lia.
Qed.

(** ** SDII-F113, F114: the candidate by group, with one set of witnesses

    For each complete group [i]: the request the client sent in place [i]
    ([q], whose method and upgrade read the group, [GTexts]), the start
    [v0], the group [ws] and its text [w] that the server wrote and the
    client got; the records under [i], in the order of [recs], are the
    responses of [ws] one by one, as many as there are; and the group's
    source is that of [InstAttribV]: log entry [i] that it answers, or the
    early responses of the request, with the same [ws] and [w]. *)
Definition InstAttribRV (k : cconn) (s : sconn) (l : list jev) : Prop :=
  forall i, i < c_owner k ->
  exists q v0 w ws h, nth_error (c_sent k) i = Some q /\ GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\
    nth_error (vgroups s) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\
    length (recs_at i l) = length ws /\
    (forall n a e, nth_error (recs_at i l) n = Some (a, e) ->
       exists r p t, Piece (req_method q) (offers_upgrade q) ws w n r p t /\ a = length v0 + length p /\ e = length v0 + length p + length t) /\
    ((i < s_done s /\ exists x h', nth_error (s_log s) i = Some x /\ nth_error (s_said s) i = Some ws /\ Replied x ws w h') \/
     (i = s_done s /\ pre_final (s_pre s) = true /\ ws = map fst (s_pre s) /\ PreWell (req_method q) (s_pre s))).

Theorem rv_r k s l : InstAttribRV k s l -> InstAttribR k s l.
Proof.
  intros RV i a e I L. destruct (in_recs_at _ _ _ _ I) as (n & N).
  destruct (RV i L) as (q & v0 & w & ws & h & _ & G & Nw & _ & B1 & B2 & _ & Pc & _).
  destruct (Pc _ _ _ N) as (r & p & t & P & Ea & Ee).
  exists v0, w, ws, (req_method q), (offers_upgrade q), n, r, p, t. auto 10.
Qed.

(** F113: the strengthened candidate gives the whole of [InstAttribV]. *)
Theorem rv_v k s l : InstAttribRV k s l -> InstAttribV k s l.
Proof.
  intros RV i a e I L. destruct (in_recs_at _ _ _ _ I) as (n & N).
  destruct (RV i L) as (q & v0 & w & ws & h & Nq & G & Nw & W & B1 & B2 & _ & Pc & Src).
  destruct (Pc _ _ _ N) as (r & p & t & P & Ea & Ee).
  destruct (piece_within _ _ _ _ _ _ _ _ P) as (z & Ez). pose proof (piece_nonempty _ _ _ _ _ _ _ _ P) as Nt.
  assert (0 < length t) by (destruct t; [contradiction|cbn; lia]).
  exists v0, w, ws. split; [exact G|]. split; [exact Nw|]. split; [exact B1|]. split; [exact B2|].
  split; [lia|]. split; [rewrite Ez, !length_app in *; lia|].
  destruct Src as [(Ld & x & h' & Nx & Ns & Rp)|(Ei & Pf & Ew & Pw)].
  - left. split; [exact Ld|]. exists x, h'. auto.
  - right. split; [exact Ei|]. split; [exact Pf|]. split; [exact Ew|]. exists q, h. auto.
Qed.

(** F114: under one group, records are in the order of the responses,
    each after the one before. *)
Theorem rv_increasing k s l i n n' a e a' e' : InstAttribRV k s l -> i < c_owner k ->
  nth_error (recs_at i l) n = Some (a, e) -> nth_error (recs_at i l) n' = Some (a', e') -> n < n' -> e <= a'.
Proof.
  intros RV L N N' Lt. destruct (RV i L) as (q & v0 & w & ws & h & _ & _ & _ & _ & _ & _ & _ & Pc & _).
  destruct (Pc _ _ _ N) as (r & p & t & P & Ea & Ee). destruct (Pc _ _ _ N') as (r' & p' & t' & P' & Ea' & _).
  pose proof (piece_order _ _ _ _ _ _ _ _ _ _ _ _ P P' Lt). lia.
Qed.

Lemma gtexts_in_nonempty qs rs v : GTexts qs rs v -> forall ws, In ws rs -> ws <> [].
Proof.
  induction 1 as [|qs rs v q ws w h _ IH W]; intros ws' I; [destruct I|].
  apply in_app_or in I as [I|[<-|[]]]; [exact (IH _ I)|exact (wrote_nonempty _ _ _ _ _ _ W)].
Qed.

(** The theorem: every labelled HF run the client is still reading. *)
Theorem inst_attrib_rv c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> InstAttribRV k s l.
Proof.
  intros T F Rk i L.
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (steady_minv _ _ _ Sy F) as [GI0 _]. unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
  destruct (GI0 i (or_intror L)) as (ws0 & Nw0 & _ & Le). specialize (Le L).
  destruct (steady_xinv _ _ _ Sy F Rk) as (V & pre & _ & GV & _ & _). cbn [fst snd] in GV.
  assert (Ne : ws0 <> []).
  { apply (gtexts_in_nonempty _ _ _ GV).
    assert (Lg : i < length (vgroups s)) by (apply nth_error_Some; rewrite Nw0; discriminate).
    rewrite <- (firstn_skipn (c_owner k) (vgroups s)) in Nw0.
    rewrite nth_error_app1 in Nw0 by (rewrite length_firstn; lia).
    apply nth_error_In in Nw0. exact Nw0. }
  assert (C : length (recs_at i l) = length ws0) by (rewrite (recs_at_count _ _ _ _ _ _ T); exact Le).
  destruct (nth_error (recs_at i l) 0) as [[a0 e0]|] eqn:N0; [|apply nth_error_None in N0; destruct ws0; [contradiction|cbn in C; lia]].
  destruct (inst_piece _ _ _ _ _ T F Rk _ _ _ _ N0 L) as (q & v0 & w & ws & h & r0 & p0 & t0 & Nq & G & Nw & W & B1 & B2 & _ & _ & _ & Cn).
  exists q, v0, w, ws, h. split; [exact Nq|]. split; [exact G|]. split; [exact Nw|]. split; [exact W|]. split; [exact B1|]. split; [exact B2|].
  split; [exact Cn|]. split.
  - intros n a e N. destruct (inst_piece _ _ _ _ _ T F Rk _ _ _ _ N L) as (q' & v0' & w' & ws' & h1 & r & p & t & Nq' & G' & Nw' & W' & B1' & _ & P & Ea & Ee & _).
    rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
    assert (Bv : Begins v0 (c_all k)) by (destruct B1 as (y & Ey); exists (w ++ y); rewrite Ey, <- app_assoc; reflexivity).
    assert (Bv' : Begins v0' (c_all k)) by (destruct B1' as (y & Ey); exists (w' ++ y); rewrite Ey, <- app_assoc; reflexivity).
    pose proof (begins_unique_gtexts _ _ _ _ _ G' G Bv' Bv) as ->.
    assert (Ew : w' = w).
    { destruct B1 as (y & Ey). destruct B1' as (y' & Ey'). rewrite Ey in Ey'. rewrite <- !app_assoc in Ey'. apply app_inv_head in Ey'.
      symmetry. exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W W' Ey'). }
    subst w'. exists r, p, t. auto.
  - destruct (conn_ends _ _ _ _ (steady_run _ _ _ Sy)) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls.
    destruct (Nat.lt_ge_cases i (s_done s)) as [Ld|Ge].
    + left. split; [exact Ld|].
      destruct (group_interval _ _ _ _ _ Sy F Rk L Ld) as (v0' & w' & t & t' & q' & x & ws' & h0 & h' & Ca & _ & G' & _ & Nq' & Nx & Nw' & W' & Rp).
      rewrite Nq in Nq'. injection Nq' as <-. rewrite <- (vgroups_below _ _ Ls Ld), Nw in Nw'. injection Nw' as <-.
      rewrite <- (firstn_vgroups s i Ls ltac:(lia)) in G'.
      assert (Bv : Begins v0 (c_all k)) by (destruct B1 as (y & Ey); exists (w ++ y); rewrite Ey, <- app_assoc; reflexivity).
      assert (Bv' : Begins v0' (c_all k)) by (exists (w' ++ t ++ c_in k); exact Ca).
      pose proof (begins_unique_gtexts _ _ _ _ _ G' G Bv' Bv) as ->.
      assert (Ew : w' = w).
      { destruct B1 as (y & Ey). rewrite Ca in Ey. rewrite <- !app_assoc in Ey. apply app_inv_head in Ey.
        exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W' W Ey). }
      subst w'. exists x, h'. split; [exact Nx|]. split; [rewrite <- (vgroups_below _ _ Ls Ld); exact Nw|exact Rp].
    + assert (I0 : In (i, a0, e0) (recs l)).
      { assert (X : In (a0, e0) (recs_at i l)) by exact (nth_error_In _ _ N0).
        unfold recs_at in X. apply in_map_iff in X as ([[i' a'] e'] & E & Ix). apply filter_In in Ix as [Ix Q]. cbn in E, Q.
        injection E as -> ->. apply Nat.eqb_eq in Q. subst i'. exact Ix. }
      destruct (inst_early _ _ _ _ _ T F Rk _ _ _ I0 L Ge) as (Ei & Pf & v1 & w1 & q1 & h2 & _ & Nq1 & Pw & Nw1 & _).
      right. split; [exact Ei|]. split; [exact Pf|]. rewrite Nw in Nw1. injection Nw1 as ->. split; [reflexivity|].
      rewrite Nq in Nq1. injection Nq1 as <-. exact Pw.
Qed.

(** ** F113, F114: controls *)
Lemma gtexts_nil v : GTexts [] [] v -> v = [].
Proof. intros G. remember [] as e0 eqn:Ee in G. destruct G as [|qs rs v' q' ws' w' h' _ _]; [reflexivity|destruct qs; discriminate Ee]. Qed.

Lemma piece_zero m up ws w r p t : Piece m up ws w 0 r p t -> p = [].
Proof. intros P. remember 0 as z eqn:Ez in P. destruct P; [reflexivity|reflexivity|discriminate Ez]. Qed.

(** The pipeline: the HF theorem on the run of two requests. *)
Corollary pipeline_rv : exists l, STRun cl2 origin2 l (two_k, two_s) /\ InstAttribRV two_k two_s l.
Proof.
  destruct two_done as (Sy & F & _). destruct (steady_strun _ _ _ Sy) as (l & T).
  exists l. split; [exact T|exact (inst_attrib_rv _ _ _ _ _ T F (or_introl eq_refl))].
Qed.

Corollary swap_not_rv : ~ InstAttribRV two_k two_s l_swap.
Proof. intros RV. exact (swap_not_r (rv_r _ _ _ RV)). Qed.

(** HS274: [InstAttribV] holds and the strengthened candidate does not. *)
Corollary lax_not_rv m : ~ InstAttribRV km5 (sm4 m) l_lax.
Proof. intros RV. exact (lax_not_r m (rv_r _ _ _ RV)). Qed.

(** The same 408, read whole (an abstract client state: the 408 and
    nothing else under request 0). *)
Definition k408 : cconn := mkCconn t408b [] EOpen [gq] [] [(0, r408b)] gu [] MSend.
Definition l408 : list jev := [JRec 0 0 (length t408b)].

Theorem idle408_rv : exists m, InstAttribRV k408 (sm4 m) l408 /\ InstAttribV km5 (sm4 m) l_lax /\ ~ InstAttribRV km5 (sm4 m) l_lax.
Proof.
  destruct lax_crossing_run as (m & J). exists m. split; [|split; [|exact (lax_not_rv m)]].
  2:{ destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (run_inv _ _ _ (fresh_inv origin_late) Rs) as Iv.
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
      left. split; [cbn; lia|]. exists (Idled m), h. split; [reflexivity|]. split; [reflexivity|]. exact Rp. }
  destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (run_inv _ _ _ (fresh_inv origin_late) Rs) as Iv.
  destruct (si_said _ _ Iv) as (h & u & U & P & _). cbn [s_out s_left s_pre sm4 s_done s_log s_said pre_text firstn] in U, P.
  change [Idled m] with ([] ++ [Idled m]) in P. change [[r408b]] with ([] ++ [[r408b]]) in P.
  destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w & Eu & P0 & Rp).
  assert (Ev : v' = []) by (inversion P0 as [|l rs v a ws w0 k0 _ _ E1 E2 E3 E4]; [reflexivity|destruct l; discriminate E1]).
  subst v'. cbn [app] in Eu. subst u. rewrite !app_nil_r in U. subst w. rewrite <- split408' in Rp.
  assert (W : Wrote (req_method gq) (offers_upgrade gq) [r408b] t408b false CClose)
    by (change (offers_upgrade gq) with false; apply r408b_wrote; vm_compute; discriminate).
  intros i L. assert (i = 0) as -> by (cbn in L; lia).
  exists gq, [], t408b, [r408b], CClose. cbn [firstn]. split; [reflexivity|]. split; [constructor|]. split; [reflexivity|].
  split; [exact W|]. split; [exists []; rewrite app_nil_r; reflexivity|].
  split; [exists []; cbn [sm4 s_out]; rewrite <- split408', app_nil_r; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros n a e N. destruct n as [|n]; [|destruct n; discriminate N]. cbn in N. injection N as <- <-.
    exists r408b, [], t408b. split; [exact (P_last _ _ _ _ _ _ W)|]. cbn. split; reflexivity.
  - left. split; [cbn; lia|]. exists (Idled m), h. split; [reflexivity|]. split; [reflexivity|]. exact Rp.
Qed.

(** A duplicated record: each record is a response's text, so
    [InstAttribR] holds; the count does not. *)
Definition l_dup : list jev := [JRec 0 0 (length ok3); JRec 0 0 (length ok3); JRec 1 (length ok3) (length ok3 + length ok3)].

Theorem dup_r : InstAttribR two_k two_s l_dup.
Proof.
  intros i a e I L. apply (pipe_r i a e); [|exact L]. cbn in I |- *. destruct I as [I|[I|[I|[]]]]; auto.
Qed.

Theorem dup_not_rv : ~ InstAttribRV two_k two_s l_dup.
Proof. intros RV. destruct (RV 0 ltac:(vm_compute; lia)) as (q & v0 & w & ws & h & _ & _ & Nw & _ & _ & _ & C & _).
  cbn in Nw. injection Nw as <-. vm_compute in C. discriminate C.
Qed.

(** One group of two responses, a 100 and then the final 200
    ([HFExpectConnEx]); the client's records in order, and swapped. *)
Definition k_e : cconn := mkCconn (t100 ++ ok3) [] EOpen [q_e] [] [(0, r100); (0, ok3_r)] (ser q_e) [] MSend.
Definition l_e : list jev := [JRec 0 0 (length t100); JRec 0 (length t100) (length t100 + length ok3)].
Definition l_eswap : list jev := [JRec 0 (length t100) (length t100 + length ok3); JRec 0 0 (length t100)].

Lemma ok3_wrote_e : Wrote (req_method q_e) (offers_upgrade q_e) [ok3_r] ok3 false CKeep.
Proof. apply W_final; [exact u200|vm_compute; reflexivity|vm_compute; discriminate]. Qed.

Lemma e_piece0 : Piece (req_method q_e) (offers_upgrade q_e) [r100; ok3_r] (t100 ++ ok3) 0 r100 [] t100.
Proof. exact (P_first _ _ _ _ _ [ok3_r] ok3 u100 eq_refl ltac:(discriminate)). Qed.

Lemma e_piece1 : Piece (req_method q_e) (offers_upgrade q_e) [r100; ok3_r] (t100 ++ ok3) 1 ok3_r t100 ok3.
Proof.
  pose proof (P_next _ _ _ _ _ [ok3_r] ok3 0 ok3_r [] ok3 u100 eq_refl (P_last _ _ _ _ _ _ ok3_wrote_e)) as P.
  rewrite app_nil_r in P. exact P.
Qed.

Lemma e_rv_gen l : recs_at 0 l = [(0, length t100); (length t100, length t100 + length ok3)] -> InstAttribRV k_e c8 l.
Proof.
  intros Er i L. assert (i = 0) as -> by (cbn in L; lia).
  exists q_e, [], (t100 ++ ok3), [r100; ok3_r], CKeep. cbn [firstn].
  split; [reflexivity|]. split; [constructor|]. split; [reflexivity|]. split; [exact group_e|].
  split; [exists []; rewrite app_nil_r; reflexivity|]. split; [exists []; rewrite app_nil_r; reflexivity|].
  rewrite Er. split; [reflexivity|]. split.
  - intros n a e N. destruct n as [|[|n]]; cbn in N.
    + injection N as <- <-. exists r100, [], t100. split; [exact e_piece0|]. cbn. split; reflexivity.
    + injection N as <- <-. exists ok3_r, t100, ok3. split; [exact e_piece1|]. cbn. split; reflexivity.
    + destruct n; discriminate N.
  - left. split; [cbn; lia|]. exists (Took q_e), CKeep. split; [reflexivity|]. split; [reflexivity|]. exact replied_100.
Qed.

(** Normal: a 100 before the final response passes. *)
Theorem expect_rv : InstAttribRV k_e c8 l_e.
Proof. apply e_rv_gen. reflexivity. Qed.

(** Swapped within the group: each record is still one response's text
    ([InstAttribR] holds); the order is not. *)
Theorem eswap_r : InstAttribR k_e c8 l_eswap.
Proof.
  pose proof (rv_r _ _ _ expect_rv) as R. intros i a e I L. apply (R i a e); [|exact L]. cbn in I |- *. destruct I as [I|[I|[]]]; auto.
Qed.

Theorem eswap_not_rv : ~ InstAttribRV k_e c8 l_eswap.
Proof.
  intros RV. destruct (RV 0 ltac:(cbn; lia)) as (q & v0 & w & ws & h & _ & G & _ & _ & _ & _ & _ & Pc & _).
  cbn [firstn] in G. apply gtexts_nil in G. subst v0.
  destruct (Pc 0 (length t100) (length t100 + length ok3) eq_refl) as (r & p & t & P & Ea & _).
  rewrite (piece_zero _ _ _ _ _ _ _ P) in Ea. assert (0 < length t100) by (vm_compute; lia). cbn in Ea. lia.
Qed.

(** ** F114: the last record under a complete group is its final response

    From the candidate alone: the record at place [n] under group [i] is
    the text of response [n] of the group, at the place [a, e) the
    candidate gives; the last place holds the final response, every
    earlier one an interim response.  On HF runs: [inst_attrib_rv]. *)
Theorem rv_last_final k s l i n a e : InstAttribRV k s l -> i < c_owner k -> nth_error (recs_at i l) n = Some (a, e) ->
  exists q v0 w ws r p t, nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
    Piece (req_method q) (offers_upgrade q) ws w n r p t /\ nth_error ws n = Some r /\
    a = length v0 + length p /\ e = length v0 + length p + length t /\ Begins (v0 ++ w) (s_out s) /\
    (S n = length (recs_at i l) -> interim (rsp_status r) = false) /\
    (S n < length (recs_at i l) -> interim (rsp_status r) = true).
Proof.
  intros RV L N. destruct (RV i L) as (q & v0 & w & ws & h & Nq & _ & Nw & _ & _ & B2 & C & Pc & _).
  destruct (Pc _ _ _ N) as (r & p & t & P & Ea & Ee).
  exists q, v0, w, ws, r, p, t. split; [exact Nq|]. split; [exact Nw|]. split; [exact P|].
  split; [exact (piece_index _ _ _ _ _ _ _ _ P)|]. split; [exact Ea|]. split; [exact Ee|]. split; [exact B2|].
  rewrite C. split; intros X; [apply (piece_last _ _ _ _ _ _ _ _ P)|apply (piece_interim _ _ _ _ _ _ _ _ P)]; exact X.
Qed.

Corollary last_read_final c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> forall i n a e, i < c_owner k -> nth_error (recs_at i l) n = Some (a, e) ->
  exists q v0 w ws r p t, nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
    Piece (req_method q) (offers_upgrade q) ws w n r p t /\ nth_error ws n = Some r /\
    a = length v0 + length p /\ e = length v0 + length p + length t /\ Begins (v0 ++ w) (s_out s) /\
    (S n = length (recs_at i l) -> interim (rsp_status r) = false) /\
    (S n < length (recs_at i l) -> interim (rsp_status r) = true).
Proof. intros T F Rk i n a e L N. exact (rv_last_final _ _ _ _ _ _ _ (inst_attrib_rv _ _ _ _ _ T F Rk) L N). Qed.

(** ** F115: one record over two response texts of its group

    [inside x y]: [x] is a nonempty interval within [y] (as
    [SLHist.inside]).  Under the candidate, no record holds the texts of two
    responses of its group: the record is exactly one response's text, and
    the texts of a group's responses are nonempty and in order. *)
Definition inside' (x y : nat * nat) : Prop := fst y <= fst x /\ snd x <= snd y /\ fst x < snd x.

Lemma piece_inside_piece m up ws w j r p t n r' p' t' o : Piece m up ws w j r p t -> Piece m up ws w n r' p' t' ->
  inside' (o + length p, o + length p + length t) (o + length p', o + length p' + length t') -> j = n.
Proof.
  intros P P' (I1 & I2 & _). pose proof (piece_nonempty _ _ _ _ _ _ _ _ P) as N.
  assert (0 < length t) by (destruct t; [contradiction|cbn; lia]). cbn [fst snd] in I1, I2.
  destruct (Nat.lt_trichotomy j n) as [Lt|[Eq|Gt]]; [|exact Eq|].
  - pose proof (piece_order _ _ _ _ _ _ _ _ _ _ _ _ P P' Lt). lia.
  - pose proof (piece_order _ _ _ _ _ _ _ _ _ _ _ _ P' P Gt). lia.
Qed.

Theorem rv_one_over_two k s l i n a e : InstAttribRV k s l -> i < c_owner k -> nth_error (recs_at i l) n = Some (a, e) ->
  exists q v0 w ws h r p t, nth_error (c_sent k) i = Some q /\ GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\
    nth_error (vgroups s) i = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws w false h /\
    Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\
    Piece (req_method q) (offers_upgrade q) ws w n r p t /\ a = length v0 + length p /\ e = length v0 + length p + length t /\
    forall j0 j1 r0 p0 t0 r1 p1 t1, j0 < j1 ->
      Piece (req_method q) (offers_upgrade q) ws w j0 r0 p0 t0 -> Piece (req_method q) (offers_upgrade q) ws w j1 r1 p1 t1 ->
      ~ (inside' (length v0 + length p0, length v0 + length p0 + length t0) (a, e) /\
         inside' (length v0 + length p1, length v0 + length p1 + length t1) (a, e)).
Proof.
  intros RV L N. destruct (RV i L) as (q & v0 & w & ws & h & Nq & G & Nw & W & B1 & B2 & _ & Pc & _).
  destruct (Pc _ _ _ N) as (r & p & t & P & Ea & Ee).
  exists q, v0, w, ws, h, r, p, t. do 9 (split; [assumption|]). subst a e.
  intros j0 j1 r0 p0 t0 r1 p1 t1 Lt P0 P1 (I0 & I1).
  pose proof (piece_inside_piece _ _ _ _ _ _ _ _ _ _ _ _ _ P0 P I0).
  pose proof (piece_inside_piece _ _ _ _ _ _ _ _ _ _ _ _ _ P1 P I1). lia.
Qed.

(** ** O-O2-3 with HS #711: the server's obligation in place of [Framings]

    [HSIdle.BodyAgrees] (HS304) is [Framings] restated
    ([HSIdle.framings_body_rule]), so on the labelled runs the strengthened
    candidate needs only it.  [Steady] (the labelled run) and [reads] stay:
    the client's obligation [HSIdle.Keeps] (HS303) does not give the
    reading invariant [HFMulti.XInv] that the proof uses (see the report,
    section on O-O2-3). *)
Theorem body_agrees_rv c d l k s : STRun c d l (k, s) -> BodyAgrees k s -> reads k -> InstAttribRV k s l.
Proof. intros T B Rk. exact (inst_attrib_rv _ _ _ _ _ T (proj2 (framings_body_rule k s) B) Rk). Qed.

(** F117: the method of an [Idled] group, under the server's obligation.
    In [HSIdle.Crossing0] the group is one 408 written with the method [m]
    of the [Idled] entry; [HSIdle.idle_group_client] carries it to the
    method and upgrade of the request registered at that place, and
    [HSIdle.framings_body_rule] gives its premise from [BodyAgrees]. *)
Lemma idle_wrote_body k s i m q ws w dd kk r : BodyAgrees k s -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> ws = [r] -> rsp_status r = 408 -> Wrote m false ws w dd kk ->
  Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof. intros B. exact (idle_group_client k s i m q ws w dd kk r (proj2 (framings_body_rule k s) B)). Qed.

(** [Crossing0] is a state before the client has registered a request at
    the place ([nth_error (c_sent k) (c_owner k) = None]); the conversion is
    for a later client state [k'] that has registered [q] there, as in
    [HSIdle.crossing0_ahead]. *)
Corollary crossing0_wrote_body k k' s T q : BodyAgrees k' s -> Crossing0 k s T -> nth_error (c_sent k') (c_owner k) = Some q ->
  exists ws, nth_error (vgroups s) (c_owner k) = Some ws /\ exists dd kk, Wrote (req_method q) (offers_upgrade q) ws T dd kk.
Proof.
  intros B (_ & _ & _ & _ & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr) Q.
  exists ws. split; [rewrite (vgroups_nopre _ Pn); exact Nw|]. exists dd, kk.
  exact (idle_wrote_body _ _ _ _ _ _ _ _ _ _ B Na Q Ews St Wr).
Qed.
