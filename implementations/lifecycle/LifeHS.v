(** * IV199: the two callers and the events of HS, as SFDiscard reads them

    [SFDiscard] reads a receiver's life off the executions of
    [HSKeep]/[HSObs]: octets read, a head stage, commits with a start and
    an end, octets abandoned, answers, a close.  This file relates the
    states of the two callers to such executions.  What HS says of an
    implementation here is what the implementation's own semantics
    records, and no more:

    - [KRead]: octets that the caller read ([got]; [d_recvd]).  The writes
      and deliveries before them are the environment's: on the stream
      [xs ws] they are taken to happen just before the read;
    - [KHead]: the header section was read and accepted (nginx:
      [ngx_http_process_request_header] returned NGX_OK; HAProxy: the
      parser is past the header states);
    - [KCommit]: the request was read to its end (nginx [EAcc], HAProxy
      [DBlk]).  HS lets a receiver commit only what its relation [R]
      reads; that is a premise, and where HF reads the request it is
      met ([ngx_client], [hap_client]).

    [ngx_sim]: every step of nginx's caller is some steps of HS.
    [ngx_reach], [hap_reach]: so the states are reachable in HS, with
    [k_skip] 0.  [ngx_client], [hap_client]: for the octets of a client,
    the committed span is the client's first write, and SFDiscard's
    [ProcOrigin] holds.

    How to read them (IV-F58, IV-F61).  The commit is "the request was
    read to its end", which is not "an application processed it".  With
    one commit, the part of [ProcOrigin] that tells two commits apart
    holds vacuously.  [ngx_sim] is a simulation step by step; [hap_reach]
    is only that a state is reachable, by an execution that reads
    everything at once.  The writes and deliveries of [hs_grow] are an
    environment chosen for that, and not events of the callers.

    What has no counterpart, in either direction:
    - [KAbandon], [KProv], [KFinal], [KClose], [KAbort]: neither semantics
      has an event of that kind, so none is mapped to them.  [k_skip = 0]
      and [k_open = true] below say that, and not that the programs never
      drop octets or close;
    - an ending without acceptance (a refusal, a cut): it is mapped to the
      state before it;
    - HS consumes a request in one step, at the commit; both callers take
      it in parts and HAProxy hands the data on as it comes.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser SDCorrespondence INVCore HSExec HSRel HSKeep HSObs.
From FvHttp Require SFOrigin SFDiscard HapFull.
From FvHttp Require Import HFOctets.
From HapFV Require HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From FvHapBridge Require Import HeadSpec.
From IVHF Require NgxHF HapHF.
From IVLife Require NgxLife HapLife.
From IVLife Require Import ConnSafe.
Import ListNotations.

Module ND := SFDiscard.
Abbreviation dec := NgxHF.D.bs (only parsing).
Abbreviation enc := ReqLineStep.zs (only parsing).

(** ** Executions of HS with one request *)
Section HS.
  Variables (strict : bool) (ws : list bytes) (R : rrel).
  Local Abbreviation Star := (ND.OStar strict ws R).

  (** After requests that ended at [es], the last one at [b]: [n] octets
      more were read, and the head of the next request perhaps; and that
      request committed.  [hs_...]: the first request, [b] = 0. *)
  Definition reading_at (b : nat) (es ss : list nat) (n hd : nat) : ost := OS (KS (b + n) (b + n) (b + n) b es true (length es + hd) [] 0 0) ss.
  Definition committed_at (b : nat) (es ss : list nat) (n e : nat) : ost := OS (KS (b + n) (b + n) (b + n) (b + e) (es ++ [b + e]) true (length es + 1) [] 0 0) (ss ++ [b]).
  Definition reading (n hd : nat) : ost := reading_at 0 [] [] n hd.
  Definition committed (n e : nat) : ost := committed_at 0 [] [] n e.

  Lemma star_trans o1 o2 o3 : Star o1 o2 -> Star o2 o3 -> Star o1 o3.
  Proof. induction 1 as [o|o e o1 o' X _ IH]; intros H; [exact H|]. exact (ND.OStar_step _ _ _ _ _ _ _ X (IH H)). Qed.

  Lemma one_other k e k' st : KStep strict ws R k e k' -> (forall m, e <> KCommit m) -> Star (OS k st) (OS k' st).
  Proof. intros X N. exact (ND.OStar_step _ _ _ _ _ _ _ (OS_other strict ws R (OS k st) e k' N X) (ND.OStar_refl _ _ _ _)). Qed.

  Section At.
  Variables (b : nat) (es ss : list nat).
  Lemma hs_grow_at n d hd : b + (n + d) <= length (xs ws) -> Star (reading_at b es ss n hd) (reading_at b es ss (n + d) hd).
  Proof.
    intros L. unfold reading_at. rewrite Nat.add_assoc in *. set (p := b + n) in *. set (h := length es + hd).
    eapply star_trans; [exact (one_other _ _ _ ss (KS_write strict ws R (KS p p p b es true h [] 0 0) d eq_refl L) ltac:(intros; discriminate))|].
    eapply star_trans; [exact (one_other _ _ _ ss (KS_deliver strict ws R (KS (p + d) p p b es true h [] 0 0) d eq_refl (le_n _)) ltac:(intros; discriminate))|].
    exact (one_other _ _ _ ss (KS_read strict ws R (KS (p + d) (p + d) p b es true h [] 0 0) d eq_refl (le_n _)) ltac:(intros; discriminate)).
  Qed.

  Lemma hs_head_at n : 0 < n -> Star (reading_at b es ss n 0) (reading_at b es ss n 1).
  Proof.
    intros L. unfold reading_at. rewrite Nat.add_0_r, Nat.add_1_r.
    exact (one_other _ _ _ ss (KS_head strict ws R (KS (b + n) (b + n) (b + n) b es true (length es) [] 0 0) eq_refl eq_refl (Nat.lt_add_pos_r _ _ L)) ltac:(intros; discriminate)).
  Qed.

  Lemma hs_commit_at n e m rest : b + n <= length (xs ws) -> R (firstn n (skipn b (xs ws))) m rest -> length rest = n - e -> e <= n ->
    Star (reading_at b es ss n 1) (committed_at b es ss n e).
  Proof.
    intros L H Lr Le. set (k := KS (b + n) (b + n) (b + n) b es true (length es + 1) [] 0 0).
    assert (Eb : kbuf ws k = firstn n (skipn b (xs ws))) by (unfold kbuf, HSCons.cbuf, k; cbn; try rewrite skipn_firstn_comm; f_equal; lia).
    assert (Lb : length (kbuf ws k) = n) by (rewrite Eb, length_firstn, length_skipn; lia).
    pose proof (OS_commit strict ws R (OS k ss) m rest eq_refl ltac:(cbn; lia) (fun _ => eq_refl)) as X. cbn [o_k o_starts] in X. rewrite Eb in X at 1. specialize (X H).
    eapply ND.OStar_step; [exact X|]. rewrite Lb, Lr. unfold k, committed_at. cbn [k_sent k_deliv k_read k_pos k_ends k_head k_prov k_fin k_skip].
    replace (n - (n - e)) with e by lia. apply ND.OStar_refl.
  Qed.
  End At.
  Lemma hs_grow n d hd : n + d <= length (xs ws) -> Star (reading n hd) (reading (n + d) hd).
  Proof. exact (hs_grow_at 0 [] [] n d hd). Qed.
  Lemma hs_head n : 0 < n -> Star (reading n 0) (reading n 1).
  Proof. exact (hs_head_at 0 [] [] n). Qed.
  Lemma hs_commit n e m rest : n <= length (xs ws) -> R (firstn n (xs ws)) m rest -> length rest = n - e -> e <= n -> Star (reading n 1) (committed n e).
  Proof. exact (hs_commit_at 0 [] [] n e m rest). Qed.

  Lemma hs_start : OReach strict ws R (reading 0 0).
  Proof. apply RInit. split; reflexivity. Qed.
End HS.

(** The span of the first write has one source, the first write. *)
Lemma first_origin w later n e : 0 < length w -> e = length w -> ND.ProcOrigin (w :: later) (committed n e).
Proof.
  intros L ->. set (cs := xc (w :: later)).
  assert (S : ND.ssrc cs 0 (length w) = [0]).
  { unfold ND.ssrc. rewrite (filter_ext_in _ (fun i => i =? 0)).
    - unfold cs. rewrite xc_length. cbn [length seq filter Nat.eqb]. f_equal. assert (G : forall k j, filter (fun i => i =? 0) (seq (S j) k) = []) by (induction k as [|k IH]; intros j; [reflexivity|exact (IH (S j))]). apply G.
    - intros i Hi. apply in_seq in Hi. unfold cs in Hi. rewrite xc_length in Hi. unfold cs. rewrite xc_prev, xc_nth by lia. unfold SFOrigin.ovl.
      destruct i as [|i]; [apply Nat.ltb_lt; unfold xlen; cbn [firstn]; rewrite xs_cons; change (xs []) with (@nil byte); rewrite app_nil_r; cbn [length]; rewrite Nat.min_id; exact L|]. cbn [Nat.eqb]. apply Nat.ltb_ge. eapply Nat.le_trans; [apply Nat.le_min_r|]. eapply Nat.le_trans; [|apply Nat.le_max_l]. unfold xlen. cbn [firstn]. rewrite xs_cons, length_app. apply Nat.le_add_r. }
  unfold ND.ProcOrigin, ND.SpanOrigin, ND.ospans, committed, committed_at. cbn [o_starts o_k k_ends combine length app Nat.add]. split.
  - intros j Lj. assert (j = 0) as -> by lia. exists 0. exact S.
  - intros j k i Lj Lk _ _. lia.
Qed.

(** ** nginx *)
Local Open Scope Z_scope.

Definition is_prh (c : call) : bool := match c with CaPrh => true | _ => false end.
(** The header section was read and accepted. *)
Definition headed (s : cst) : bool := existsb is_prh (c_tr s) && match c_ph s with PEnd (EPrh _ _) => false | _ => true end.

Definition ngx_hs_at (b : nat) (es ss : list nat) (s : cst) : ost :=
  let n := length (got (c_ph s)) in
  match c_ph s with
  | PEnd (EAcc _ pos _) => committed_at b es ss n (Z.to_nat pos)
  | _ => reading_at b es ss n (if headed s then 1 else 0)%nat
  end.
Definition ngx_hs (s : cst) : ost := ngx_hs_at 0 [] [] s.

Section Ngx.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.
  Variables (strict : bool) (ws : list bytes) (R : rrel).
  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Run := (CallerRun C V Call Disp PCall KR).
  Local Abbreviation At := (IVNgxCallerRun.At C V Call Disp PCall KR).
  Local Abbreviation HStar := (ND.OStar strict ws R).

  Section Base.
  Variables (b : nat) (es ss : list nat).
  Hypothesis Lws : (b <= length (xs ws))%nat.
  (** What was read is the start of the connection's octets from [b] on. *)
  Definition OnStreamAt (s : cst) : Prop := exists z, skipn b (xs ws) = dec (got (c_ph s)) ++ z.
  (** Where the caller accepts, the relation reads a request that ends at
      the same octet. *)
  Definition Admits (s : cst) : Prop := forall W pos out, c_ph s = PEnd (EAcc W pos out) ->
    exists m rest, R (dec W) m rest /\ length rest = (length W - Z.to_nat pos)%nat.

  Lemma dec_len l : length (dec l) = length l.
  Proof. unfold NgxHF.D.bs. apply length_map. Qed.
  Lemma on_len s : OnStreamAt s -> (b + length (got (c_ph s)) <= length (xs ws))%nat /\ firstn (length (got (c_ph s))) (skipn b (xs ws)) = dec (got (c_ph s)).
  Proof.
    intros (z & E). pose proof (f_equal (@length _) E) as L. rewrite length_skipn, length_app, dec_len in L. split; [lia|]. rewrite E. rewrite <- (dec_len (got (c_ph s))), firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r.
  Qed.

  Lemma prh_app tr c : existsb is_prh (tr ++ [c]) = existsb is_prh tr || is_prh c.
  Proof. rewrite existsb_app. cbn. rewrite orb_false_r. reflexivity. Qed.
  Lemma prh_before ls : existsb is_prh (before ls) = false.
  Proof. unfold before. cbn. induction ls as [|l ls IH]; [reflexivity|exact IH]. Qed.
  Lemma prh_in ls r : existsb is_prh (before ls ++ CaPrh :: r) = true.
  Proof. rewrite existsb_app. cbn. apply orb_true_r. Qed.

  (** Every step of the caller is some steps of HS: reads, the head
      stage, the commit; and none of the other kinds. *)
  Theorem ngx_sim_at s s' : At s -> Step s s' -> OnStreamAt s' -> Admits s' -> HStar (ngx_hs_at b es ss s) (ngx_hs_at b es ss s').
  Proof.
    intros I X On Ad. pose proof (on_len _ On) as (Ln & Fn). destruct (NgxLife.step_reads C V Call Disp PCall KR s s' X) as (d & Ed & Kp).
    assert (Grow : forall h, HStar (reading_at b es ss (length (got (c_ph s))) h) (reading_at b es ss (length (got (c_ph s'))) h)).
    { intros h. rewrite Ed, length_app in *. apply hs_grow_at. exact Ln. }
    assert (Acc : forall W pos out, c_ph s' = PEnd (EAcc W pos out) -> got (c_ph s') = got (c_ph s) -> (0 <= pos <= PL.blen W) ->
      HStar (reading_at b es ss (length (got (c_ph s))) 1) (ngx_hs_at b es ss s')).
    { intros W pos out E G B. destruct (Ad _ _ _ E) as (m & rest & Hr & Lr). unfold ngx_hs_at. rewrite E in *. cbn [got] in *. rewrite <- G.
      apply (hs_commit_at strict ws R b es ss _ _ m rest); [exact Ln|rewrite Fn; exact Hr|exact Lr|unfold PL.blen in B; lia]. }
    destruct X as
      [c c' q ls tr X|c q ls tr N1 N2|c k ver q ls tr Rc Ps Vr|c k q ls tr H|c k q n ls tr H W|c k q n ls tr H W
      |h h' q ls tr X N|h k m q ls tr Dn F E|h k m l x n q ls tr Dn F E Hd|h k m l q ls tr Dn F E Hd|h m q ls tr Iv|h k m q ls tr Dn
      |h k q x o ls tr Rx En Pc Rt|h k q x o ls tr Rx En Pc Rt|h k q r ls tr Kr|c c' q ls tr X|c q ls tr Z0|c c' q ls tr X|c kb sz q ls tr Dn|c sz q ls tr Iv|p y q ls tr N].
    all: try (unfold ngx_hs_at, headed; cbn [c_ph c_tr] in *; rewrite ?prh_app, ?orb_false_r, ?andb_true_r; exact (Grow _)).
    - (* the header processing refuses *)
      unfold IVNgxCallerRun.At in I. cbn [c_ph c_tr c_ls c_rq] in I. destruct I as (c & k1 & ver & m & _ & _ & ->).
      unfold ngx_hs_at, headed. cbn [c_ph c_tr]. rewrite prh_before, andb_false_r. exact (Grow _).
    - (* and accepts *)
      unfold IVNgxCallerRun.At in I. cbn [c_ph c_tr c_ls c_rq] in I. destruct I as (c & k1 & ver & m & Hg & Dl & ->).
      unfold ngx_hs_at, headed. cbn [c_ph c_tr got]. rewrite prh_app, prh_before. cbn [is_prh orb andb]. apply hs_head_at.
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (head_call_run h Hi) as Rr. rewrite Dl in Rr. destruct Hi as (D & P0 & _).
      unfold HSC.hbuf in Rr. rewrite blen_skip in Rr by exact D. unfold PL.blen in Rr. lia.
    - (* handed over; with no body the request is complete *)
      unfold IVNgxCallerRun.At in I. cbn [c_ph c_tr c_ls c_rq] in I. destruct I as (Hd & ->).
      assert (H1 : headed (St (PClose h k) q ls (before ls ++ [CaPrh])) = true) by (unfold headed; cbn [c_ph c_tr]; rewrite prh_in; reflexivity).
      assert (H0 : ngx_hs_at b es ss (St (PClose h k) q ls (before ls ++ [CaPrh])) = reading_at b es ss (length (HSC.h_w h)) 1) by (unfold ngx_hs_at; rewrite H1; reflexivity). rewrite H0.
      destruct (NgxLife.headed_in C V Call Disp PCall _ _ _ _ Hd) as ((D & _) & Ek). unfold HSC.hbuf in Ek. rewrite blen_skip in Ek by exact D.
      unfold body_of in *. destruct (Q.rq_ch q =? 1).
      { unfold ngx_hs_at, headed. cbn [c_ph c_tr]. rewrite <- app_assoc. cbn [app]. rewrite prh_in. exact (Grow _). }
      destruct (Q.rq_cl q <? 0).
      { eapply (Acc (HSC.h_w h)); [reflexivity|reflexivity|lia]. }
      unfold ngx_hs_at, headed. cbn [c_ph c_tr]. rewrite <- app_assoc. cbn [app]. rewrite prh_in. exact (Grow _).
    - (* the body's end, by length *)
      pose proof (NgxLife.scan_in C V Call Disp PCall KR _ _ I eq_refl eq_refl) as B. cbn [c_ph got] in B.
      unfold IVNgxCallerRun.At in I. cbn [c_ph c_tr c_ls c_rq] in I. destruct I as (h & kh & _ & _ & _ & _ & ->).
      unfold ngx_hs_at at 1, headed. cbn [c_ph c_tr]. rewrite prh_in. eapply (Acc (BSC.l_w c)); [reflexivity|reflexivity|exact B].
    - (* and by the last chunk *)
      pose proof (NgxLife.scan_in C V Call Disp PCall KR _ _ I eq_refl eq_refl) as B. cbn [c_ph got] in B.
      unfold IVNgxCallerRun.At in I. cbn [c_ph c_tr c_ls c_rq] in I. destruct I as (h & kh & (q4 & r & Hd & _) & _ & Sb & ->).
      destruct (NgxLife.headed_in C V Call Disp PCall _ _ _ _ Hd) as (Hi & Ek). destruct (NgxLife.chunk_in _ _ _ _ Hi Ek Sb) as (D & P0).
      unfold BSC.kcall in Dn. pose proof (chunk_done_pos _ _ _ _ _ _ _ Dn) as Kb. rewrite length_skipn in Kb. unfold BSC.kbuf in *. rewrite blen_skip in P0 by exact D. rewrite length_skipn in Kb.
      unfold ngx_hs_at at 1, headed. cbn [c_ph c_tr]. rewrite prh_in. eapply (Acc (BSC.k_w c)); [reflexivity|reflexivity|unfold PL.blen in *; lia].
    - (* cut off *)
      unfold ngx_hs_at, headed. cbn [c_ph c_tr]. destruct p; try contradiction N; exact (Grow _).
  Qed.

  (** And so are several steps, as far as the last state shows it. *)
  Lemma on_back s s' : CStar C V Call Disp PCall KR s s' -> OnStreamAt s' -> OnStreamAt s.
  Proof.
    induction 1 as [s|s s1 s2 X _ IH]; intros On; [exact On|]. destruct (IH On) as (z & E). destruct (NgxLife.step_reads _ _ _ _ _ _ _ _ X) as (d & Ed & _).
    rewrite Ed in E. exists (dec d ++ z). rewrite E. unfold NgxHF.D.bs. rewrite map_app, app_assoc. reflexivity.
  Qed.
  Theorem ngx_star_at s s' : CStar C V Call Disp PCall KR s s' -> At s -> OnStreamAt s' -> Admits s' -> HStar (ngx_hs_at b es ss s) (ngx_hs_at b es ss s').
  Proof.
    induction 1 as [s|s s1 s2 X Y IH]; intros I On Ad; [apply ND.OStar_refl|].
    assert (Ad1 : Admits s1).
    { intros W pos out E. inversion Y as [|? s3 ? X' _]; subst; [exact (Ad _ _ _ E)|]. exfalso. destruct s1 as [p q ls tr]. cbn [c_ph] in E. subst p. exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X'). }
    exact (star_trans strict ws R _ _ _ (ngx_sim_at _ _ I X (on_back _ _ Y On) Ad1) (IH (at_step _ _ _ _ _ _ _ _ I X) On Ad)).
  Qed.
  End Base.

  Definition OnStream (s : cst) : Prop := OnStreamAt 0 s.
  Theorem ngx_sim s s' : At s -> Step s s' -> OnStream s' -> Admits s' -> HStar (ngx_hs s) (ngx_hs s').
  Proof. exact (ngx_sim_at 0 [] [] (Nat.le_0_l _) s s'). Qed.

  (** So a state of the caller is reachable in HS; what was abandoned
      there is nothing. *)
  Theorem ngx_reach w s : Run w s -> OnStream s -> Admits s -> OReach strict ws R (ngx_hs s).
  Proof.
    intros (w1 & q0 & F & St & _) On Ad.
    pose proof (on_len 0 (Nat.le_0_l _) _ (on_back 0 _ _ St On)) as (L & _).
    refine (proj1 (ND.ostar_ext _ _ _ _ _ (hs_start strict ws R) (star_trans strict ws R _ _ _ (hs_grow strict ws R 0 (length w1) 0 L) _))).
    exact (ngx_star_at 0 [] [] (Nat.le_0_l _) _ _ St (at_start _ _ _ _ _ _ w1 q0 F) On Ad).
  Qed.
End Ngx.

(** nginx accepted a request on octets that begin with a text [u] of the
    request [q]: any octets that the strict grammar reads as [q] and no
    further, whatever follows ([HFOctets.ReqOctets]; IV386 to IV388).  It
    stops where [u] ends, what it stored is [q]'s ([NgxHF]), and HS may
    commit there. *)
Theorem ngx_first_text on V Call Disp PCall KR u q cl later s W pos out :
  Calls on V Call Disp PCall ST.TargetP KR -> ReqOctets strict u q cl -> let ws := u :: later in NgxHF.Short (xs ws) ->
  CallerRun Q.conf_default V Call Disp PCall KR (enc (xs ws)) s -> c_ph s = PEnd (EAcc W pos out) ->
  Z.to_nat pos = length u /\ (exists z, xs ws = dec W ++ z) /\ Admits RelRfc s /\
  exists r, Agrees (enc (xs ws)) s (RsAcc r out (enc (xs later))) /\ NgxHF.Corresponds q (NgxHF.ngx_reads r out).
Proof.
  intros CS U ws Sh Rn E. assert (Ex : xs ws = u ++ xs later) by reflexivity.
  assert (B : Forall ST.isb (enc (xs ws))).
  { apply Forall_forall. intros z I. apply in_map_iff in I as (b & <- & _). destruct b; vm_compute; split; congruence. }
  destruct (caller_refines Q.conf_default V Call Disp PCall ST.TargetP KR _ s Rn ltac:(unfold Done; rewrite E; exact I) B (cs_target _ _ _ _ _ _ _ CS)) as (r & Wr & A).
  { intros H. exists (ST.target_history (enc (xs ws))). exact (ST.target_total _ B H). }
  unfold Agrees in A. rewrite E in A. destruct A as (l & Sl & ->).
  pose proof (proj2 U (xs later)) as Rd. cbv beta in Rd. rewrite <- Ex in Rd.
  destruct (NgxHF.request_same on Q.any_srv V Call Disp PCall ST.TargetP KR CS _ _ _ _ _ _ _ _ NgxHF.strict_reader Sh Rd Wr) as (Co & Er).
  destruct (NgxLife.accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E) as (hd & bd & lat & z & EW & Ew & _ & Pp & Lp & _).
  assert (Pw : 0 <= pos <= PL.blen W) by (rewrite EW, app_assoc, blen_app, Lp; pose proof (blen_pos lat); lia).
  assert (Lpos : Z.to_nat pos = length u).
  { apply (f_equal (@length _)) in Er. rewrite length_skipn, Ex in Er. unfold ReqLineStep.zs in Er. rewrite !length_map, length_app in Er.
    apply (f_equal (@length _)) in Ew. unfold ReqLineStep.zs in Ew. rewrite length_map, Ex, !length_app in Ew. unfold PL.blen in Pw. lia. }
  assert (Ez : xs ws = dec W ++ dec z).
  { rewrite <- (NgxHF.D.bs_zs (xs ws)), Ew. unfold NgxHF.D.bs. apply map_app. }
  split; [exact Lpos|]. split; [exists (dec z); exact Ez|]. split.
  - intros W' pos' out' E'. rewrite E in E'. injection E' as <- <- <-.
    assert (Es : dec W = u ++ skipn (length u) (dec W)).
    { rewrite <- (firstn_skipn (length u) (dec W)) at 1. f_equal. apply (f_equal (firstn (length u))) in Ez. rewrite Ex, !firstn_app, firstn_all, Nat.sub_diag in Ez.
      replace (length u - length (dec W))%nat with 0%nat in Ez by (rewrite dec_len; unfold PL.blen in Pw; lia). cbn [firstn] in Ez. rewrite !app_nil_r in Ez. symmetry. exact Ez. }
    exists (req_method q), (skipn (length u) (dec W)). split; [|rewrite length_skipn, dec_len, Lpos; reflexivity].
    exists strict. split; [reflexivity|]. eexists q, _. split; [|reflexivity]. rewrite Es at 1. exact (proj2 U _).
  - eexists. split; [|exact Co]. unfold Agrees. rewrite E. exists l. split; [exact Sl|]. f_equal. symmetry. exact Er.
Qed.

(** For the text [ser q]. *)
Theorem ngx_first on V Call Disp PCall KR q later s W pos out :
  Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q = true -> let ws := ser q :: later in NgxHF.Short (xs ws) ->
  CallerRun Q.conf_default V Call Disp PCall KR (enc (xs ws)) s -> c_ph s = PEnd (EAcc W pos out) ->
  Z.to_nat pos = length (ser q) /\ (exists z, xs ws = dec W ++ z) /\ Admits RelRfc s /\
  exists r, Agrees (enc (xs ws)) s (RsAcc r out (enc (xs later))) /\ NgxHF.Corresponds q (NgxHF.ngx_reads r out).
Proof. intros CS O. exact (ngx_first_text on V Call Disp PCall KR (ser q) q _ later s W pos out CS (ser_octets q O)). Qed.

(** The client wrote [q], then anything; nginx read as much as it liked
    and accepted.  In HS that is one commit, of the client's first write. *)
Theorem ngx_client_text on V Call Disp PCall KR strictd u q cl later s W pos out :
  Calls on V Call Disp PCall ST.TargetP KR -> ReqOctets strict u q cl -> let ws := u :: later in NgxHF.Short (xs ws) ->
  CallerRun Q.conf_default V Call Disp PCall KR (enc (xs ws)) s -> c_ph s = PEnd (EAcc W pos out) ->
  Z.to_nat pos = length u /\ OReach strictd ws RelRfc (ngx_hs s) /\ ND.ospans (ngx_hs s) = [(0, length u)]%nat /\
  k_skip (o_k (ngx_hs s)) = 0%nat /\ ND.ProcOrigin ws (ngx_hs s).
Proof.
  intros CS O ws Sh Rn E. destruct (ngx_first_text _ _ _ _ _ _ _ _ _ _ _ _ _ _ CS O Sh Rn E) as (Lpos & (z & Ez) & Ad & _).
  assert (On : OnStream ws s) by (exists z; rewrite E; exact Ez).
  split; [exact Lpos|]. split; [exact (ngx_reach Q.conf_default V Call Disp PCall KR strictd ws RelRfc _ s Rn On Ad)|].
  unfold ngx_hs, ngx_hs_at. rewrite E, Lpos. split; [reflexivity|]. split; [reflexivity|]. apply first_origin; [|reflexivity].
  destruct (NgxLife.accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E) as (_ & _ & _ & _ & _ & _ & _ & Pp & _). lia.
Qed.
Theorem ngx_client on V Call Disp PCall KR strictd q later s W pos out :
  Calls on V Call Disp PCall ST.TargetP KR -> ser_ok q = true -> let ws := ser q :: later in NgxHF.Short (xs ws) ->
  CallerRun Q.conf_default V Call Disp PCall KR (enc (xs ws)) s -> c_ph s = PEnd (EAcc W pos out) ->
  Z.to_nat pos = length (ser q) /\ OReach strictd ws RelRfc (ngx_hs s) /\ ND.ospans (ngx_hs s) = [(0, length (ser q))]%nat /\
  k_skip (o_k (ngx_hs s)) = 0%nat /\ ND.ProcOrigin ws (ngx_hs s).
Proof. intros CS O. exact (ngx_client_text on V Call Disp PCall KR strictd (ser q) q _ later s W pos out CS (ser_octets q O)). Qed.

(** ** HAProxy *)
Local Open Scope nat_scope.
Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.

Section Hap.
  Variables (K : Type) (Kok : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
  Hypotheses (OK : IncOk K Kok C) (UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b).
  Variables (strict : bool) (ws : list bytes) (R : rrel).

  (** The octets of the buffer that the call has not used. *)
  Definition left (x : dloc * dst K) : bytes := skipn (offs (fst x)) (d_buf K (snd x)).
  (** [n]: the octets received. *)
  Definition hap_hs_at (b0 : nat) (es ss : list nat) (n : nat) (x : dloc * dst K) : ost :=
    match d_stat K (snd x) with
    | DBlk => committed_at b0 es ss n (n - length (left x))
    | _ => reading_at b0 es ss n (match d_st K (snd x) with MHdr _ => 0 | _ => 1 end)
    end.
  Definition hap_hs (n : nat) (x : dloc * dst K) : ost := hap_hs_at 0 [] [] n x.

  (** From the octets the request found in the buffer, [b], to the state
      after [tr]: one execution of HS between the two, not the image of
      each step. *)
  Theorem hap_star_at b0 es ss b tr o w : b0 <= length (xs ws) -> HapDemux.DRun K C rk cap b tr (o, w) -> d_stat K w = DGo \/ d_stat K w = DBlk ->
    let v := b ++ d_recvd K tr in (exists z, skipn b0 (xs ws) = v ++ z) ->
    (d_stat K w = DBlk -> exists m rest, R v m rest /\ length rest = length (left (o, w))) ->
    ND.OStar strict ws R (reading_at b0 es ss (length b) 0) (hap_hs_at b0 es ss (length v) (o, w)).
  Proof.
    intros Lb0 Rn G v (z & Ez) Ad. destruct (HapLife.owned K Kok C rk cap OK UNDO _ _ _ _ Rn G) as (y & m & Ly & _ & _ & X). fold v in Ly.
    assert (Lv : b0 + length v <= length (xs ws)) by (apply (f_equal (@length _)) in Ez; rewrite length_skipn, length_app in Ez; lia).
    set (St0 := reading_at b0 es ss (length b) 0). assert (R0 : ND.OStar strict ws R St0 (reading_at b0 es ss (length v) 0)).
    { unfold v in *. rewrite length_app in *. apply hs_grow_at. exact Lv. }
    assert (Hd : (forall k, d_st K w <> MHdr k) -> 0 < length v /\ length (left (o, w)) <= length v).
    { intros N. assert (X' : exists u, y = u ++ left (o, w) /\ u <> []) by (destruct (d_st K w); [exfalso; exact (N _ eq_refl)|destruct X as (k & h0 & evs & q & _ & _ & E & Ne & _); exists (h_used evs); auto..]).
      destruct X' as (u & E & Ne). rewrite <- Ly, E, length_app. destruct u; [congruence|cbn [length]; lia]. }
    assert (R1 : (forall k, d_st K w <> MHdr k) -> ND.OStar strict ws R St0 (reading_at b0 es ss (length v) 1)).
    { intros N. exact (star_trans strict ws R _ _ _ R0 (hs_head_at strict ws R b0 es ss _ (proj1 (Hd N)))). }
    unfold hap_hs_at. cbn [snd]. destruct G as [G|G]; rewrite G.
    - destruct (d_st K w) eqn:S; [exact R0|apply R1; discriminate..].
    - destruct (Ad G) as (m0 & rest & Hr & Lr).
      assert (N : forall k, d_st K w <> MHdr k).
      { intros k S. destruct (demux_sem K Kok C rk cap OK UNDO _ _ _ Rn) as (r & _ & A). unfold Agrees in A. rewrite G in A.
        destruct r as [b1 s0|k0 p0|q]; [destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|exact A|]. destruct A as (-> & A). specialize (A eq_refl). cbn [q_state d_view] in A. congruence. }
      refine (star_trans strict ws R _ _ _ (R1 N) (hs_commit_at strict ws R b0 es ss _ _ m0 rest Lv _ _ _)); [|rewrite Lr; pose proof (proj2 (Hd N)); lia|lia].
      rewrite Ez, firstn_app, firstn_all, Nat.sub_diag, app_nil_r. exact Hr.
  Qed.

  Theorem hap_reach b tr o w : HapDemux.DRun K C rk cap b tr (o, w) -> d_stat K w = DGo \/ d_stat K w = DBlk ->
    let v := b ++ d_recvd K tr in (exists z, xs ws = v ++ z) ->
    (d_stat K w = DBlk -> exists m rest, R v m rest /\ length rest = length (left (o, w))) ->
    OReach strict ws R (hap_hs (length v) (o, w)).
  Proof.
    intros Rn G v (z & Ez) Ad. assert (Lb : 0 + length b <= length (xs ws)) by (rewrite Ez; unfold v; rewrite !length_app; lia).
    refine (proj1 (ND.ostar_ext _ _ _ _ _ (hs_start strict ws R) (star_trans strict ws R _ _ _ (hs_grow strict ws R 0 (length b) 0 Lb) _))).
    exact (hap_star_at 0 [] [] b tr o w (Nat.le_0_l _) Rn G (ex_intro _ z Ez) Ad).
  Qed.
End Hap.

(** HAProxy completed a request on octets that begin with the client's
    [q], with the premise [HeadSpec.HeadReads] (a theorem for its label
    machine, IV295), in a run that rewrote and undid nothing: what is
    left is what follows [q], what it holds is [q]'s ([HapHF]), and HS may
    commit there. *)
Theorem hap_first K Kok Kq C cap q y b tr o w :
  IncOk K Kok C -> QuietOk K Kok C Kq -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> ser_ok q = true -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap b tr (o, w) -> d_stat K w = DBlk -> b ++ d_recvd K tr = ser q ++ y ->
  left K (o, w) = y /\ 0 < length (ser q) /\
  (exists m rest, RelRfc (b ++ d_recvd K tr) m rest /\ length rest = length (left K (o, w))) /\
  exists l, d_line K w = Some l /\ HapHF.HapCorresponds q (HapHF.hap_request (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w))).
Proof.
  intros OK QOK HR Hc O Nc NT Rn G Ev. pose proof (ser_roundtrip q y O) as Rd.
  assert (Hh : exists h, field_values s_host (req_fields q) = [h]).
  { pose proof O as O'. unfold ser_ok in O'. rewrite !andb_true_iff in O'. destruct O' as [[[[[_ Hh] _] _] _] _]. exact (HapFull.host_one _ Hh). }
  assert (El : left K (o, w) = y /\ exists l, d_line K w = Some l /\ HapHF.HapCorresponds q (HapHF.hap_request (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w)))).
  { destruct (d_line K w) as [l|] eqn:Dl.
    - assert (X : HapHF.Completes K Kq C cap (ser q ++ y) (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w)) (left K (o, w))).
      { exists b, tr, o, w. split; [exact Rn|]. split; [exact G|]. split; [symmetry; exact Ev|]. split; [reflexivity|]. split; [exact Dl|]. repeat split. }
      destruct (HapHF.hap_same K Kok Kq C cap OK QOK HR Hc strict _ _ _ q y _ X Rd Nc NT Hh) as (Co & E). split; [exact E|]. exists l. split; [reflexivity|exact Co].
    - exfalso. destruct (demux_done K Kok (quiet_stages K Kq C) (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ Rn G) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & X & _). congruence. }
  assert (Lq : 0 < length (ser q)).
  { destruct (ser q) as [|a l] eqn:Es; [|cbn; lia]. exfalso. pose proof (ser_roundtrip q [] O) as X. rewrite Es in X. apply (rel_rfc_empty (req_method q) []). exists strict. split; [reflexivity|]. eexists q, _. split; [exact X|reflexivity]. }
  destruct El as (El & Co). split; [exact El|]. split; [exact Lq|]. split; [|exact Co].
  exists (req_method q), y. split; [|rewrite El; reflexivity]. exists strict. split; [reflexivity|]. eexists q, _. split; [|reflexivity]. rewrite Ev. exact Rd.
Qed.

(** IV302: a completed request was received whole.  [z]: the octets of the
    stream that the run has not received. *)
Theorem hap_whole K Kok Kq C cap q y z b tr o w :
  IncOk K Kok C -> QuietOk K Kok C Kq -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> ser_ok q = true -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
  HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap b tr (o, w) -> d_stat K w = DBlk -> (b ++ d_recvd K tr) ++ z = ser q ++ y ->
  b ++ d_recvd K tr = ser q ++ left K (o, w) /\ y = left K (o, w) ++ z.
Proof.
  intros OK QOK HR Hc O Nc NT Rn G Ev. pose proof (ser_roundtrip q y O) as Rd.
  assert (Hh : exists h, field_values s_host (req_fields q) = [h]).
  { pose proof O as O'. unfold ser_ok in O'. rewrite !andb_true_iff in O'. destruct O' as [[[[[_ Hh] _] _] _] _]. exact (HapFull.host_one _ Hh). }
  destruct (d_line K w) as [l|] eqn:Dl.
  - assert (X : HapHF.Completes K Kq C cap (b ++ d_recvd K tr) (HReqd l (d_hdrs K w) (d_flags K w) (d_data K w) (d_tlrs K w)) (left K (o, w))).
    { exists b, tr, o, w. split; [exact Rn|]. split; [exact G|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Dl|]. repeat split. }
    rewrite <- Ev in Rd. destruct (HapHF.hap_ahead K Kok Kq C cap OK QOK HR Hc strict _ _ _ _ q y _ X Rd Nc NT Hh) as (_ & <-).
    split; [|reflexivity]. rewrite app_assoc in Ev. exact (app_inv_tail _ _ _ Ev).
  - exfalso. destruct (demux_done K Kok (quiet_stages K Kq C) (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ Rn G) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & X & _). congruence.
Qed.

(** The first request of the connection, received whole and completed. *)
Theorem hap_client K Kok Kq C cap strictd q later y b tr o w :
  IncOk K Kok C -> QuietOk K Kok C Kq -> HeadReads (whole0 K C) -> (Z.of_nat cap <= 2147483647)%Z -> ser_ok q = true -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
  let ws := ser q :: later in HapDemux.DRun K (quiet_stages K Kq C) (no_undo K) cap b tr (o, w) -> d_stat K w = DBlk ->
  b ++ d_recvd K tr = ser q ++ y -> (exists z, xs ws = (b ++ d_recvd K tr) ++ z) ->
  let h := hap_hs K (length (b ++ d_recvd K tr)) (o, w) in
  left K (o, w) = y /\ OReach strictd ws RelRfc h /\ ND.ospans h = [(0, length (ser q))] /\ k_skip (o_k h) = 0 /\ ND.ProcOrigin ws h.
Proof.
  intros OK QOK HR Hc O Nc NT ws Rn G Ev On h. destruct (hap_first _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc O Nc NT Rn G Ev) as (El & Lq & Ad & _).
  split; [exact El|]. split.
  - exact (hap_reach K Kok (quiet_stages K Kq C) (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) strictd ws RelRfc b tr o w Rn (or_intror G) On (fun _ => Ad)).
  - subst h. unfold hap_hs, hap_hs_at. cbn [snd]. rewrite G, El, Ev, length_app. replace (length (ser q) + length y - length y) with (length (ser q)) by lia.
    split; [reflexivity|]. split; [reflexivity|]. apply first_origin; [exact Lq|reflexivity].
Qed.
