(** * IV103-IV106: whole runs of the label machine

    The results of [MachRun] put together for a request ([WRES], what
    [H1Main.body_ok] says of the C code) and for a trailer section
    ([TRES], the same header machine with [tlast]). *)
From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM MachL HdRunM HdRun MachExt MachRun.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Bits of the flags word *)
Definition keep (m : Z) (x y : int) : Prop := Int.and x (Int.repr m) = Int.and y (Int.repr m).

Lemma keep_iand m k x y : keep m x y -> Int.and (Int.repr m) (Int.repr k) = Int.repr k -> iand x k = iand y k.
Proof.
  unfold keep, iand. intros H E. rewrite <- E, <- !Int.and_assoc, H. reflexivity.
Qed.
Lemma keep_refl m x : keep m x x.
Proof. reflexivity. Qed.
Lemma keep_trans m x y z : keep m x y -> keep m y z -> keep m x z.
Proof. unfold keep. congruence. Qed.
Lemma keep_sub m k x y : keep m x y -> Int.and (Int.repr m) (Int.repr k) = Int.repr k -> keep k x y.
Proof. unfold keep. intros H E. rewrite <- E, <- !Int.and_assoc, H. reflexivity. Qed.
Lemma keep_or m k x : Int.and (Int.repr k) (Int.repr m) = Int.zero -> keep m (Int.or x (Int.repr k)) x.
Proof. unfold keep. intros E. rewrite Int.and_or_distrib_l, E. apply Int.or_zero. Qed.
Lemma iand_or_ne x k j : Int.and (Int.repr k) (Int.repr j) = Int.zero -> iand (Int.or x (Int.repr k)) j = iand x j.
Proof. unfold iand. intros E. rewrite Int.and_or_distrib_l, E, Int.or_zero. reflexivity. Qed.
Lemma iand_or1 x : iand (Int.or x Int.one) 1 = true.
Proof.
  unfold iand. rewrite Int.and_or_distrib_l. change (Int.repr 1) with Int.one. rewrite Int.and_idem.
  apply negb_true_iff. apply Int.eq_false. intros H. apply (f_equal (fun z => Int.testbit z 0)) in H.
  rewrite Int.bits_or, Int.bits_zero in H by (vm_compute; split; congruence). change (Int.testbit Int.one 0) with true in H.
  rewrite orb_true_r in H. discriminate.
Qed.

(** What each parser of a field value may do to [h1m->flags]:
    [h1_parse_xfer_enc_header] leaves [CLEN] (1), [CONN_CLO] (32),
    [CONN_KAL] (64) and the bits that no parser writes ([RESP] 4, [TOLOWER]
    8, [NO_PHDR] 1024, [HDRS_ONLY] 2048, [CLEAN_CONN_HDR] 4096,
    [METH_CONNECT] 8192, [METH_HEAD] 16384), and sets [CHNK] (2) only with
    [XFER_ENC] (512); the parsers of Connection and Upgrade also leave
    [CHNK] and [XFER_ENC], but may set [CONN_CLO] and [CONN_KAL].  Read from
    c/hap_h1.c. *)
Definition te_link (f : int) : Prop := iand f 2 = true -> iand f 512 = true.
Definition ccs_bits (cc : ccs) : Prop :=
  (forall v f, keep 31853 (snd (te_c cc v f)) f /\ (te_link f -> te_link (snd (te_c cc v f)))) /\
  (forall v f, let '(f', _, _) := conn_c cc v f in keep 32271 f' f) /\
  (forall v f r fo fx, let '(f', _, _, _, _) := upg_c cc v f r fo fx in keep 32271 f' f).

(** The invariant: chunked only with Transfer-Encoding; a length only with
    [H1_MF_CLEN]; [curr_len = body_len]. *)
Definition finv (s : hs) : Prop := te_link (hflags s) /\ (iand (hflags s) 1 = false -> hcl s = Int64.zero) /\ hcl s = hbl s.
Definition fkeep (s s' : hs) : Prop := (finv s -> finv s') /\ keep 31756 (hflags s') (hflags s).

Lemma fkeep_refl s : fkeep s s.
Proof. split; [auto|reflexivity]. Qed.
Lemma fkeep_trans s1 s2 s3 : fkeep s1 s2 -> fkeep s2 s3 -> fkeep s1 s3.
Proof. intros [A1 A2] [B1 B2]. split; [auto|exact (keep_trans _ _ _ _ B2 A2)]. Qed.
Lemma fkeep_same s s' : hflags s' = hflags s -> hcl s' = hcl s -> hbl s' = hbl s -> fkeep s s'.
Proof. intros A B C. split; [unfold finv; rewrite A, B, C; auto|rewrite A; reflexivity]. Qed.

Section S.
Variables (hnum h1st rules : int) (sk : Z) (cc : ccs).
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hlen : ccs_len cc.

Local Notation HI := (HINV sk hnum).
Local Notation hst1 x := (hstep x sk rules h1st).
Local Notation hcmp := (hcomplete cc sk rules h1st hnum).
Local Notation run := (hrun hnum h1st rules sk cc).
Local Notation lab r := (fst (fst r)).
Local Notation sta r := (snd (fst r)).

Definition hstop (L : hlbl) : bool := match L with LastLf' | HOod | HInvalid | HFull | HUnsup => true | _ => false end.

Lemma hrun_stop n L X s : hstop L = true -> run n L X s = (L, s, X).
Proof. destruct n; [reflexivity|]. destruct L; try discriminate; reflexivity. Qed.

Lemma hstop_cases L : hstop L = false -> hlab L = true \/ L = Complete.
Proof. destruct L; try discriminate; auto. Qed.

Lemma hrun_S n L X s : hlab L = true -> run (S n) L X s = run n (fst (hst1 X L s)) X (snd (hst1 X L s)).
Proof. intros H. cbn [hrun]. rewrite H. destruct (hst1 X L s). reflexivity. Qed.
Lemma hrun_C n X s : run (S n) Complete X s = run n (lab (hcmp X s)) (snd (hcmp X s)) (sta (hcmp X s)).
Proof. cbn [hrun hlab]. destruct (hcmp X s) as [[L s'] X']. reflexivity. Qed.

Lemma hrun_keep n : forall L X s, HI L X s -> HI (lab (run n L X s)) (snd (run n L X s)) (sta (run n L X s)) /\
  length (snd (run n L X s)) = length X.
Proof.
  induction n as [|n IH]; intros L X s H; [cbn; auto|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; auto|].
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S by exact E. apply IH. exact (hinv_step sk rules h1st hnum L X s E H).
  - subst L. rewrite hrun_C. pose proof (hcomplete_len sk rules h1st hnum cc Hlen X s H) as Hl.
    destruct (IH _ _ _ (hinv_cmp sk rules h1st hnum cc Hwf Hlen X s H)) as (A & B). split; [exact A|congruence].
Qed.

Lemma hrun_mono n : forall L X s, HI L X s -> lab (run n L X s) = LastLf' -> hpi s <= hpi (sta (run n L X s)).
Proof.
  induction n as [|n IH]; intros L X s H; [cbn; lia|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; cbn; lia|].
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S by exact E. intros K. specialize (IH _ _ _ (hinv_step sk rules h1st hnum L X s E H) K).
    pose proof (hstep_mono sk rules h1st X L s). lia.
  - subst L. rewrite hrun_C. intros K. specialize (IH _ _ _ (hinv_cmp sk rules h1st hnum cc Hwf Hlen X s H) K).
    destruct (hcomplete_mono sk rules h1st hnum cc Hwf X s H) as [G|[G|G]]; [rewrite G, hrun_stop in K by reflexivity; discriminate..|lia].
Qed.

Lemma hrun_more n k : forall L X s, hstop (lab (run n L X s)) = true -> run (n + k) L X s = run n L X s.
Proof.
  induction n as [|n IH]; intros L X s H; [apply hrun_stop; exact H|].
  destruct (hstop L) eqn:Es; [rewrite !hrun_stop by exact Es; reflexivity|]. cbn [Nat.add].
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite !hrun_S in * by exact E. apply IH. exact H.
  - subst L. rewrite !hrun_C in *. apply IH. exact H.
Qed.

(** A run on a prefix is the run on the whole, as long as it does not reach
    the end of the prefix. *)
Lemma hrun_ext n a : forall L c s, HI L c s ->
  (lab (run n L (c ++ a) s) = LastLf' /\ hpi (sta (run n L (c ++ a) s)) < nb c) \/ lab (run n L c s) <> HOod ->
  run n L (c ++ a) s = (fst (run n L c s), snd (run n L c s) ++ a).
Proof.
  induction n as [|n IH]; intros L c s H K; [reflexivity|].
  destruct (hstop L) eqn:Es; [rewrite !hrun_stop by exact Es; reflexivity|].
  assert (HB : HI L (c ++ a) s).
  { pose proof (nb_app c a) as Hn. pose proof (nb_pos a) as Ha. clear -H Hn Ha Es.
    assert (G : hcom sk hnum c s -> hcom sk hnum (c ++ a) s).
    { intros ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4). unfold hcom, WFH. rewrite !Hn.
      repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
      intros i np nl hp hln Hi. destruct (C4 _ _ _ _ _ Hi) as (P1 & P2 & P3). unfold vok. rewrite length_app. lia. }
    destruct L; try discriminate Es; cbn [HINV] in H |- *; 
      first [exact (G H) | destruct H as [H0 H]; split; [exact (G H0)|exact H]]. }
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite !hrun_S in * by exact E.
    assert (Ex : hst1 (c ++ a) L s = hst1 c L s).
    { apply (hstep_ext sk rules h1st hnum); [exact E|exact H|]. destruct K as [[K1 K2]|K].
      - left. pose proof (hrun_mono n _ _ _ (hinv_step sk rules h1st hnum L _ s E HB) K1). lia.
      - right. intros G. apply K. rewrite G, hrun_stop by reflexivity. reflexivity. }
    rewrite Ex in *. apply IH; [exact (hinv_step sk rules h1st hnum L c s E H)|exact K].
  - subst L. rewrite !hrun_C in *.
    pose proof (hcomplete_len sk rules h1st hnum cc Hlen c s H) as Hl.
    assert (Ex : hcmp (c ++ a) s = (fst (hcmp c s), snd (hcmp c s) ++ a)).
    { apply (hcomplete_ext sk rules h1st hnum cc Hwf Hlen); [exact H|]. destruct K as [[K1 K2]|K].
      - left. split.
        + pose proof (hrun_mono n _ _ _ (hinv_cmp sk rules h1st hnum cc Hwf Hlen _ s HB) K1). lia.
        + intros G. rewrite G, hrun_stop in K1 by reflexivity. discriminate.
      - right. intros G. apply K. rewrite G, hrun_stop by reflexivity. reflexivity. }
    rewrite Ex in *. cbn [fst snd] in *. apply IH; [exact (hinv_cmp sk rules h1st hnum cc Hwf Hlen c s H)|].
    replace (nb (snd (hcmp c s))) with (nb c) by (unfold nb; lia). exact K.
Qed.

(** *** Flags and length *)
Section BITS.
Hypothesis Hbits : ccs_bits cc.

Definition dst (r : dres) : hs := match r with DSkip s _ | DAdd s _ _ | DOut _ s _ => s end.

Lemma hchain_bits X s np nl vp vl : fkeep s (dst (hchain cc rules h1st X s np nl vp vl)).
Proof.
  destruct Hbits as (Bt & Bc & Bu). unfold hchain. cbv zeta.
  destruct (negb _ && _); [apply fkeep_refl|]. destruct (_ && _); [apply fkeep_refl|].
  destruct (ieqb _ s_te).
  { set (v := MachC.sub X vp vl). destruct (Bt v (hflags s)) as (B1 & B2).
    assert (G : fkeep s (hset_fl s (snd (te_c cc v (hflags s))))).
    { split; [|cbn; exact (keep_sub _ 31756 _ _ B1 eq_refl)].
      intros (I1 & I2 & I3). unfold finv. cbn [hflags hcl hbl hset_fl]. rewrite (keep_iand _ 1 _ _ B1 eq_refl). auto. }
    destruct (Int.lt _ _); [exact G|]. destruct (Int.eq _ _); exact G. }
  destruct (ieqb _ s_cl).
  { destruct (cl_c cc _ _ _ _ _ _) as [[[[[r bl] off] len] fo] fx].
    destruct (Int.lt _ _); [apply fkeep_same; reflexivity|]. destruct (Int.eq _ _); [apply fkeep_same; reflexivity|].
    cbn [dst]. split; cbn [hflags hset_len hset_fl hset_hd].
    - intros (I1 & I2 & I3). unfold finv, te_link. cbn [hflags hcl hbl hset_len hset_fl hset_hd].
      change Int.one with (Int.repr 1). rewrite !iand_or_ne by reflexivity. split; [exact I1|]. split; [|reflexivity].
      change (Int.repr 1) with Int.one. rewrite iand_or1. discriminate.
    - change Int.one with (Int.repr 1). apply keep_or. reflexivity. }
  destruct (ieqb _ s_conn).
  { pose proof (Bc (MachC.sub X vp vl) (hflags s)) as B. destruct (conn_c cc _ _) as [[fl len] ys].
    assert (G : fkeep s (hset_fl s fl)).
    { split; [|cbn; exact (keep_sub _ 31756 _ _ B eq_refl)]. intros (I1 & I2 & I3). unfold finv, te_link. cbn [hflags hcl hbl hset_fl].
      rewrite (keep_iand _ 1 _ _ B eq_refl), (keep_iand _ 2 _ _ B eq_refl), (keep_iand _ 512 _ _ B eq_refl). auto. }
    destruct (Int64.eq _ _); exact G. }
  destruct (ieqb _ s_upg).
  { pose proof (Bu (MachC.sub X vp vl) (hflags s) rules (hfound s) (hfixed s)) as B. destruct (upg_c cc _ _ _ _ _) as [[[[fl len] ys] fo] fx].
    assert (G : fkeep s (hset_hd (hset_fl s fl) fo fx)).
    { split; [|cbn; exact (keep_sub _ 31756 _ _ B eq_refl)]. intros (I1 & I2 & I3). unfold finv, te_link. cbn [hflags hcl hbl hset_fl hset_hd].
      rewrite (keep_iand _ 1 _ _ B eq_refl), (keep_iand _ 2 _ _ B eq_refl), (keep_iand _ 512 _ _ B eq_refl). auto. }
    destruct (Int64.eq _ _); exact G. }
  destruct (negb _ && _); [|apply fkeep_refl].
  destruct (hidx s =? -1); [destruct (auth_c cc _); apply fkeep_same; reflexivity|].
  destruct (nth _ _ _) as [[[np' nl'] hp] hln]. destruct (negb _); [apply fkeep_same; reflexivity|].
  unfold hharden. destruct (harden _ _ _ _) as [[fo fx] r]. destruct (negb _); apply fkeep_same; reflexivity.
Qed.

Lemma hbody_bits X s np nl vp vl : fkeep s (dst (hbody cc rules h1st X s np nl vp vl)).
Proof.
  unfold hbody. cbv zeta.
  match goal with |- context [let '(_, _) := ?b in _] => assert (Es : fkeep s (fst b)); [|destruct b as [s0 us]] end.
  { unfold hharden. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
      repeat match goal with |- context [harden ?p ?q ?r ?t] => destruct (harden p q r t) as [[? ?] ?] end; apply fkeep_same; reflexivity. }
  cbn [fst] in Es. destruct us; [exact Es|]. exact (fkeep_trans _ _ _ Es (hchain_bits _ _ _ _ _ _)).
Qed.

Lemma htail_bits X s : fkeep s (snd (htail sk X s)).
Proof. unfold htail. cbv zeta. repeat match goal with |- context [if ?c then _ else _] => destruct c end; apply fkeep_same; reflexivity. Qed.

Lemma hcomplete_bits X s : fkeep s (sta (hcmp X s)).
Proof.
  unfold hcomplete. cbv zeta. destruct (_ <=? _); [apply fkeep_same; reflexivity|].
  match goal with |- context [hbody ?a ?b ?c ?d ?s0 ?e ?f ?g ?h] => pose proof (hbody_bits d s0 e f g h) as B; destruct (hbody a b c d s0 e f g h) as [s' X'|s' X' [vp vl]|L s' X'];
    assert (B0 : fkeep s s0) by (apply fkeep_same; reflexivity); pose proof (fkeep_trans _ _ _ B0 B) as B1; cbn [dst] in B1; clear B B0 end.
  - pose proof (htail_bits X' s') as T. destruct (htail sk X' s'). exact (fkeep_trans _ _ _ B1 T).
  - match goal with |- context [htail sk X' ?s3] => pose proof (htail_bits X' s3) as T; assert (B2 : fkeep s' s3) by (apply fkeep_same; reflexivity); destruct (htail sk X' s3) end.
    exact (fkeep_trans _ _ _ B1 (fkeep_trans _ _ _ B2 T)).
  - exact B1.
Qed.

Lemma hstep_bits X L s : fkeep s (snd (hst1 X L s)).
Proof.
  destruct L; cbv [hstep hval2 heat hharden]; cbv zeta; cases_if; apply fkeep_same; reflexivity.
Qed.

Lemma hrun_bits n : forall L X s, fkeep s (sta (run n L X s)).
Proof.
  induction n as [|n IH]; intros L X s; [apply fkeep_refl|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; apply fkeep_refl|].
  destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S by exact E. exact (fkeep_trans _ _ _ (hstep_bits X L s) (IH _ _ _)).
  - subst L. rewrite hrun_C. exact (fkeep_trans _ _ _ (hcomplete_bits X s) (IH _ _ _)).
Qed.

(** *** Enough transitions *)
Hypothesis Hr5 : iand rules 512 = true.
Hypothesis Hdel : (if Int.eq h1st (Int.repr 29) then iand rules 128 else iand rules 64) = false.

Definition hrank (L : hlbl) : Z :=
  match L with
  | HdrFirst' => 2 | HdrL1Sp => 5 | HdrL1Lf | HdrVal | HdrVal2 => 4 | HdrL2Lf | HdrL1Lws | HdrL2Lws => 3 | Complete => 2 | HdrName => 1 | _ => 0
  end.

Lemma hstep_down X L s : hlab L = true -> hpi s < nb X -> iand (hflags s) 8 = false ->
  fst (hst1 X L s) <> HUnsup /\
  (hstop (fst (hst1 X L s)) = false -> 8 * (nb X - hpi (snd (hst1 X L s))) + hrank (fst (hst1 X L s)) < 8 * (nb X - hpi s) + hrank L).
Proof.
  intros HL Hp Hf. unfold iand in Hf. pose proof (fun fo fx => harden_r rules fo fx 512 Hr5) as H5.
  destruct L; try discriminate HL; cbv [hstep hval2 heat hharden]; cbv zeta; rewrite ?Hf, ?andb_false_r;
    repeat match goal with |- context [harden rules ?fo ?fx (Int.repr 512)] =>
      let K := fresh in pose proof (H5 fo fx) as K; destruct (harden rules fo fx (Int.repr 512)) as [[? ?] ?]; cbn [snd] in K; subst end;
    cases_if;
    cbn [fst snd hpi hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hstop hrank]; (split; [discriminate|intros ?; try discriminate; lia]) || (try discriminate).
Qed.

Lemma hchain_noun X s np nl vp vl : match hchain cc rules h1st X s np nl vp vl with DOut L _ _ => L = HInvalid | _ => True end.
Proof.
  unfold hchain. cbv zeta. unfold hharden.
  assert (E1 : negb (Int.eq h1st (Int.repr 29)) && iand rules 64 = false) by (destruct (Int.eq h1st (Int.repr 29)); [reflexivity|exact Hdel]).
  assert (E2 : Int.eq h1st (Int.repr 29) && iand rules 128 = false) by (destruct (Int.eq h1st (Int.repr 29)); [exact Hdel|reflexivity]).
  rewrite E1, E2.
  repeat match goal with
  | |- context [match ?t with _ => _ end] =>
      lazymatch t with context [match _ with _ => _ end] => fail | _ => destruct t end
  end; try exact I; reflexivity.
Qed.

Lemma hcomplete_down X s : HI Complete X s ->
  lab (hcmp X s) <> HUnsup /\ (hstop (lab (hcmp X s)) = false -> hrank (lab (hcmp X s)) <= 1).
Proof.
  intros _. unfold hcomplete. cbv zeta. destruct (_ <=? _); [cbn; split; [discriminate|lia]|].
  unfold hbody. cbv zeta.
  match goal with |- context [let '(_, _) := ?b in _] => destruct b as [s0 us] end.
  assert (T : forall Y t, fst (htail sk Y t) <> HUnsup /\ (hstop (fst (htail sk Y t)) = false -> hrank (fst (htail sk Y t)) <= 1)).
  { intros Y t. unfold htail. cbv zeta. repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; split; try discriminate; lia. }
  destruct us.
  - specialize (T X s0). destruct (htail sk X s0). exact T.
  - match goal with |- context [hchain cc rules h1st X s0 ?p ?q ?r ?t] => pose proof (hchain_noun X s0 p q r t) as N; destruct (hchain cc rules h1st X s0 p q r t) as [s' X'|s' X' [vp vl]|L s' X'] end.
    + specialize (T X' s'). destruct (htail sk X' s'). exact T.
    + match goal with |- context [htail sk X' ?s3] => specialize (T X' s3); destruct (htail sk X' s3) end. exact T.
    + subst L. cbn. split; [discriminate|discriminate].
Qed.

Lemma hinv_pos L X s : hstop L = false -> HI L X s -> 0 <= hpi s < nb X.
Proof.
  intros Es H. destruct L; try discriminate Es; cbn [HINV] in H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; unfold hcom, WFH in *; repeat match goal with H : _ /\ _ |- _ => destruct H end; lia.
Qed.

Lemma hrun_total : forall m L X s, HI L X s -> L <> HUnsup -> iand (hflags s) 8 = false -> 8 * (nb X - hpi s) + hrank L < Z.of_nat m ->
  exists n, hstop (lab (run n L X s)) = true /\ lab (run n L X s) <> HUnsup.
Proof.
  induction m as [|m IH]; intros L X s H Hu Hf Hm.
  - destruct (hstop L) eqn:Es; [exists O; auto|]. pose proof (hinv_pos _ _ _ Es H). destruct L; cbn [hrank] in Hm; lia.
  - destruct (hstop L) eqn:Es; [exists O; auto|]. pose proof (hinv_pos _ _ _ Es H) as Hp.
    destruct (hstop_cases _ Es) as [E|E].
    + destruct (hstep_down X L s E (proj2 Hp) Hf) as (N & D).
      pose proof (hinv_step sk rules h1st hnum L X s E H) as H'. cbv zeta in H'.
      pose proof (hstep_bits X L s) as [_ B].
      destruct (hstop (fst (hst1 X L s))) eqn:Es'; [exists 1%nat; rewrite hrun_S by exact E; auto|].
      destruct (IH _ _ _ H' N) as (n & K); [rewrite (keep_iand _ 8 _ _ B eq_refl); exact Hf|specialize (D eq_refl); lia|].
      exists (S n). rewrite hrun_S by exact E. exact K.
    + subst L. destruct (hcomplete_down X s H) as (N & D).
      pose proof (hinv_cmp sk rules h1st hnum cc Hwf Hlen X s H) as H'. pose proof (hcomplete_bits X s) as [_ B].
      pose proof (hcomplete_len sk rules h1st hnum cc Hlen X s H) as Hl.
      destruct (hstop (lab (hcmp X s))) eqn:Es'; [exists 1%nat; rewrite hrun_C; auto|].
      destruct (IH _ _ _ H' N) as (n & K); [rewrite (keep_iand _ 8 _ _ B eq_refl); exact Hf| |exists (S n); rewrite hrun_C; exact K].
      specialize (D eq_refl). cbn [hrank] in Hm. replace (nb (snd (hcmp X s))) with (nb X) by (unfold nb; lia).
      destruct (hcomplete_mono sk rules h1st hnum cc Hwf X s H) as [G|[G|G]]; [rewrite G in Es'; discriminate|contradiction|lia].
Qed.
End BITS.
End S.
