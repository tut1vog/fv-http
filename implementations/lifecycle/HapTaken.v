(** * IV893: what HAProxy has read on the client connection, by its own counts

    [taken] are the places of the requests that HAProxy has read to their
    ends, and [taking] is that of the request it is reading.  Both are
    functions of the state of the client connection ([HapFeed.front]):
    - a request begins where, counted in octets received, the buffer began
      when its stream was made;
    - it ends at the octets received so far, less those that are left in the
      buffer;
    - in the header section nothing leaves the buffer; there it is
      [h1m->next], as far as the parser has looked ([HapPartial.seen]).
    What the client meant to write is not looked at.

    [taken_at], [taking_at]: when what arrived is a front part of the
    requests [qs], these are the places of [qs], and the request at hand is
    the next one, not farther than its end.

    [taken_at] needs no more than [HapFeedSrc] does.  [taking_at] needs
    [HeadStops] too (IV-O411), for a header section that is not complete.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HFOctets.
From FvHttp Require HapReq.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HeadStop HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HeadEnd HapPartial HapFwdObs HapFeed HapFeedOut HapFeedSrc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section STATE.
Variable K : Type.
(** [n]: the octets received when the stream began in the state [x]. *)
Fixpoint taken_from (n : nat) (x : dst K) (g : list (item K)) : list (nat * nat) :=
  match g with
  | [] => []
  | i :: g => let n' := n + length (d_recvd K (i_steps K i)) in (n - length (d_buf K x), n' - length (d_buf K (i_end i))) :: taken_from (n' + length (i_idle K i)) (i_next K i) g
  end.
Fixpoint start_from (n : nat) (x : dst K) (g : list (item K)) : nat :=
  match g with [] => n - length (d_buf K x) | i :: g => start_from (n + length (d_recvd K (i_steps K i)) + length (i_idle K i)) (i_next K i) g end.
Variable f : front K.
Local Abbreviation w := (cur K f).
Definition n_first : nat := length (d_buf K (f_from K f)).
(** All octets that this connection has got. *)
Definition n_got : nat := n_first + length (later_got K (f_kept K f) (f_tr K f)).
Definition here : nat := start_from n_first (f_from K f) (f_kept K f).
Definition upto : nat := match d_st K w with MHdr _ => here + d_next K w | _ => n_got - length (left K (f_at K f)) end.
Definition is_done : bool := match d_st K w with MDone => true | _ => false end.
Definition taken : list (nat * nat) := taken_from n_first (f_from K f) (f_kept K f) ++ (if is_done then [(here, upto)] else []).
Definition taking : option (nat * nat) := if is_done then None else if here <? upto then Some (here, upto) else None.
(** The state of the request with that number. *)
Definition done_count : nat := nreq K f + (if is_done then 1 else 0).
End STATE.

Section PLACES.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.

Lemma from_places M x g tr y : Log K Q (no_undo K) kf cap M cap x g tr y -> forall e B n qs v z, x = begin K Q e B -> length B <= cap -> length B <= n ->
  length g < length qs -> Forall Plain qs -> (B ++ later_got K g tr) ++ z = xs (map ser qs) ++ v ->
  taken_from K n x g = map (fun k => (n - length B + xlen k (map ser qs), n - length B + xlen (S k) (map ser qs))) (seq 0 (length g)) /\ start_from K n x g = n - length B + xlen (length g) (map ser qs).
Proof.
  intros Lg. remember cap as cap' eqn:Ec in Lg at 2. revert Ec.
  induction Lg as [cap' x tr y S|cap' x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros -> e B n qs v z -> LB Ln Lq Pq E; cbn [taken_from start_from length seq map i_steps i_idle i_end i_next]; rewrite begin_buf.
  - split; [reflexivity|]. unfold xlen. cbn [firstn]. cbn. lia.
  - destruct qs as [|q qs]; [cbn in Lq; lia|]. inversion_clear Pq as [|? ? Pl Pq']. cbn [map] in E |- *. rewrite xs_cons, <- (app_assoc (ser q)) in E. rewrite got_kept in E. cbn [i_steps i_idle i_end i_next] in *.
    assert (E' : (B ++ d_recvd K tr) ++ ((d ++ later_got K g tr2) ++ z) = ser q ++ xs (map ser qs) ++ v) by (rewrite <- E, <- !app_assoc; reflexivity).
    destruct (cut_kept K Kok Kq C kf OK QOK IO HR _ _ _ _ _ _ _ _ _ _ _ _ _ Hcap Pl LB S A N A' E') as (E1 & E2 & Ew). cbn [length] in Lq.
    pose proof (f_equal (@length _) E1) as Ll. rewrite !length_app in Ll.
    destruct (IH eq_refl e' (d_buf K w ++ d) (n + length (d_recvd K tr) + length d) qs v z Ew Lc ltac:(rewrite length_app; lia) ltac:(lia) Pq' ltac:(rewrite E2, <- !app_assoc; reflexivity)) as (I1 & I2).
    rewrite I1, I2, !length_app. split.
    + f_equal; [unfold xlen at 1; cbn [firstn]; rewrite xlen_cons; unfold xlen; cbn; f_equal; lia|]. rewrite <- seq_shift, map_map. apply map_ext. intros k. rewrite !xlen_cons. f_equal; lia.
    + rewrite xlen_cons. lia.
Qed.

(** In the header section the parser has not looked beyond the request: this
    is [HapPartial.partial] for that case, wherever the program stands. *)
Lemma head_within_msg (HS : HeadStops K C Kq) B tr o w u q cl k z y : ReqOctets strict u q cl -> DRun K Q (no_undo K) cap B tr (o, w) -> d_st K w = MHdr k -> d_stat K w = DGo ->
  (B ++ d_recvd K tr) ++ z = u ++ y -> d_next K w < length u.
Proof.
  intros U R S G E. set (v := B ++ d_recvd K tr) in *. destruct (run_head K Kok Kq C OK cap _ _ _ _ _ R S G) as (Eb & X). fold v in Eb, X. pose proof (quiet_next K Kok Kq C kf OK IO cap _ _ X) as Lv. cbn [d_sv sv_next] in Lv.
  destruct (octets_end _ _ _ U) as (a & r & X0 & Y0 & Ea & Na1 & Na2 & Eu). rewrite Eu, !length_app. cbn [blank length]. destruct (Nat.lt_ge_cases (length v) (length X0 + 3)) as [Ls|Ls]; [lia|].
  assert (Ev : v = X0 ++ lf_cr_lf ++ firstn (length v - (length X0 + 3)) (Y0 ++ y)).
  { apply (f_equal (firstn (length v))) in E. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in E. rewrite E at 1. rewrite Eu, <- !app_assoc, firstn_app, firstn_all2 by lia. f_equal.
    change (blank ++ Y0 ++ y) with (lf_cr_lf ++ Y0 ++ y). rewrite firstn_app, firstn_all2 by (cbn; lia). f_equal. f_equal. cbn [lf_cr_lf length]. lia. }
  destruct v as [|a' v'] eqn:Dv; [cbn in Ls; lia|]. assert (a' = a) by (rewrite Ea in E; injection E as E _; exact E). subst a'.
  pose proof (HS _ _ a v' X0 _ X eq_refl Na1 Na2 Ev) as L. cbn [d_sv sv_next] in L. lia.
Qed.

Variables (qs : list request) (B : octs) (s : sst K) (l : HapInterim.lst) (z v : bytes).
Hypotheses (Pq : Forall Plain qs) (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation ts := (map ser qs).
Hypotheses (Wr : had K B s ++ z = xs ts ++ v) (Lq : nreq K f < length qs) (Live : d_stat K w = DGo \/ d_stat K w = DBlk).

Lemma got_all : n_got K f = length (had K B s).
Proof. destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & _). unfold n_got, n_first, had. rewrite Ef, begin_buf, length_app. reflexivity. Qed.
Lemma kept_places : taken_from K (n_first K f) (f_from K f) (f_kept K f) = map (place ts) (seq 0 (nreq K f)) /\ here K f = xlen (nreq K f) ts.
Proof.
  destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X. unfold here, n_first. rewrite Ef, begin_buf.
  destruct (from_places _ _ _ _ _ X false B (length B) qs v z eq_refl LB (le_n _) Lq Pq Wr) as (E1 & E2). rewrite Nat.sub_diag in E1, E2. split; [exact E1|exact E2].
Qed.
Lemma ser_longer q : length (req_body q) < length (ser q).
Proof. unfold ser. repeat (rewrite length_app || cbn [length]). lia. Qed.
Theorem now_place : exists q, nth_error qs (nreq K f) = Some q /\ upto K f <= length (had K B s) /\
  (d_st K w = MDone -> upto K f = here K f + length (ser q)) /\ ((forall k, d_st K w <> MHdr k) -> here K f < upto K f <= here K f + length (ser q)).
Proof.
  destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
  destruct (front_reads K Kok Kq C kf OK QOK IO HR cap Hcap _ _ _ _ _ X false B qs v z eq_refl LB Lq Pq Wr) as (_ & B1 & q & v1 & tr1 & Eq & Rn & E1 & E2). fold (had K B s) in E2.
  assert (Hh : length (had K B s) = here K f + length (B1 ++ d_recvd K tr1)) by (rewrite E2, length_app, (proj2 kept_places), <- firstn_map; reflexivity).
  destruct (proj1 (Forall_forall _ _) Pq q (nth_error_In _ _ Eq)) as (Ok & Nc & NT). exists q. split; [exact Eq|]. unfold upto. rewrite got_all. unfold cur in *. destruct (f_at K f) as [o w0] eqn:Ea. cbn [snd] in *. pose proof (ser_longer q) as Lb.
  assert (Dc : (exists k, d_st K w0 = MHdr k) \/ forall k, d_st K w0 <> MHdr k) by (destruct (d_st K w0); [left; eauto|right; discriminate..]).
  destruct Dc as [(k & S)|N].
  - rewrite S. split; [|split; [discriminate|intros Q; destruct (Q k eq_refl)]].
    destruct Live as [G|G].
    + destruct (run_head K Kok Kq C OK cap _ _ _ _ _ Rn S G) as (_ & Qu). pose proof (quiet_next K Kok Kq C kf OK IO cap _ _ Qu) as Le. cbn [d_sv sv_next] in Le. lia.
    + destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hcap Ok Nc NT Rn G E1) as (E3 & _). destruct (at_end K Kok Kq C OK QOK HR cap Hcap _ _ _ _ _ _ Ok Nc Rn G E3) as (_ & _ & _ & Sd). congruence.
  - assert (Le : forall T (x y : T), match d_st K w0 with MHdr _ => x | _ => y end = y) by (intros T x y; destruct (d_st K w0) as [k| | | | |]; [destruct (N k eq_refl)|reflexivity..]). rewrite Le.
    destruct Live as [G|G].
    + destruct (at_hand K Kok Kq C OK QOK HR cap Hcap _ _ _ _ _ _ _ Ok Nc Rn N G E1) as (lin & c & H & Es & Eb & Lr & Ds). change (skipn (offs o) (d_buf K w0)) with (left K (o, w0)) in Eb.
      apply (f_equal (@length _)) in Eb, Es. rewrite !length_app in Eb. rewrite length_app in Es. rewrite length_app in Hh.
      split; [lia|]. split; [intros Sd; destruct Ds as [Q|(_ & Q)]; [congruence|]; rewrite Q in Lr; cbn in Lr; lia|intros _; lia].
    + destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hcap Ok Nc NT Rn G E1) as (E3 & _). rewrite E3, length_app in Hh. split; [lia|]. split; intros _; lia.
Qed.
(** *** The requests that are read *)
Theorem taken_at : taken K f = map (place ts) (seq 0 (done_count K f)) /\ done_count K f <= length qs /\ forall k, k < done_count K f -> snd (place ts k) <= length (had K B s).
Proof.
  destruct now_place as (q & Eq & Le & Dn & _). destruct kept_places as (E1 & E2). pose proof (xlen_next ts (nreq K f) (ser q) (map_nth_error ser _ _ Eq)) as Nx.
  assert (Low : forall k, k <= nreq K f -> xlen k ts <= length (had K B s)).
  { intros k Lk. apply (Nat.le_trans _ (xlen (nreq K f) ts)); [unfold xlen; replace (firstn k ts) with (firstn k (firstn (nreq K f) ts)) by (rewrite firstn_firstn; f_equal; lia); rewrite <- (firstn_skipn k (firstn (nreq K f) ts)) at 2; rewrite xs_app, length_app; lia|].
    rewrite <- E2. unfold upto in Le. destruct (d_st K w) eqn:Sd; [lia|..]; destruct now_place as (q' & _ & Le' & _ & Up); specialize (Up ltac:(congruence)); lia. }
  unfold taken, done_count. unfold is_done in *. destruct (d_st K w) eqn:Sd; cbv iota; rewrite ?app_nil_r, ?Nat.add_0_r; try (split; [exact E1|]; split; [lia|]; intros m L; exact (Low (S m) L)).
  specialize (Dn eq_refl). rewrite E1, seq_app, map_app. split; [cbn; f_equal; f_equal; unfold place; rewrite Dn, E2; f_equal; lia|]. split; [lia|]. intros k L. destruct (Nat.eq_dec k (nreq K f)) as [->|Ne]; [|exact (Low (S k) ltac:(lia))]. unfold place. cbn [snd]. lia.
Qed.
(** *** The one that is being read *)
Hypothesis HS : HeadStops K C Kq.                                               (* IV-O411 *)
Theorem taking_at sp : taking K f = Some sp -> done_count K f = nreq K f /\ exists q, nth_error qs (nreq K f) = Some q /\ fst sp = fst (place ts (nreq K f)) /\ fst sp < snd sp /\ snd sp <= snd (place ts (nreq K f)) /\ snd sp <= length (had K B s).
Proof.
  destruct now_place as (q & Eq & Le & _ & Up). destruct kept_places as (_ & E2). pose proof (xlen_next ts (nreq K f) (ser q) (map_nth_error ser _ _ Eq)) as Nx. unfold taking, done_count. destruct (is_done K f) eqn:Id; [discriminate|]. destruct (Nat.ltb_spec (here K f) (upto K f)) as [L|L]; [|discriminate]. intros T. injection T as <-.
  split; [lia|]. exists q. split; [exact Eq|]. unfold place. cbn [fst snd]. split; [exact E2|]. split; [exact L|]. split; [|exact Le]. rewrite Nx, <- E2.
  assert (Dc : (exists k, d_st K w = MHdr k) \/ forall k, d_st K w <> MHdr k) by (destruct (d_st K w); [left; eauto|right; discriminate..]). destruct Dc as [(k & S)|N]; [|exact (proj2 (Up N))].
  destruct (front_exe _ _ _ _ _ _ _ R) as (Ef & X). unfold Exe in X. cbn [to_exec x_start x_kept x_steps x_end] in X. rewrite Ef in X.
  destruct (front_reads K Kok Kq C kf OK QOK IO HR cap Hcap _ _ _ _ _ X false B qs v z eq_refl LB Lq Pq Wr) as (_ & B1 & q1 & v1 & tr1 & Eq1 & Rn & E1 & _). assert (Q1 : Some q = Some q1) by (rewrite <- Eq; exact Eq1). injection Q1 as <-.
  destruct (proj1 (Forall_forall _ _) Pq q (nth_error_In _ _ Eq)) as (Ok & Nc & NT). unfold upto. rewrite S. unfold cur in *. destruct (f_at K f) as [o w0] eqn:Ea. cbn [snd] in *.
  destruct Live as [G|G].
  - pose proof (head_within_msg HS _ _ _ _ _ _ _ _ _ _ (ser_octets q Ok) Rn S G E1) as P. lia.
  - destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hcap Ok Nc NT Rn G E1) as (E3 & _). destruct (at_end K Kok Kq C OK QOK HR cap Hcap _ _ _ _ _ _ Ok Nc Rn G E3) as (_ & _ & _ & Sd). congruence.
Qed.
End PLACES.
