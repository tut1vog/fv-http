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

    Not proved: [InstAttribR] on every HF run (the per-response invariant,
    obligation O-O2-6); the lax run is not [Steady]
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
