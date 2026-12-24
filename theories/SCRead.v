(** * SC27, SC28 (file SCRead): the close-aware observation and the count
      bound for any message reader

    [SCSub.pim] and [TSL2B.Excess] are stated for any message reader
    [CompStream.mreader]; SC-II used them on [ReqFwd.be_mr] and on
    [mr_eclose] only.

    - SC27.  [er mr] is the reader that never closes and otherwise takes
      as [mr]; [zr mr] is [pi]'s convention, a closing take swallows
      everything left.  For every reader the close-aware ends are a
      prefix of those of [er mr] ([mends_er]), and they agree with those
      of [zr mr] except that a closing last take may end earlier
      ([mends_zr]).  So the close-aware observation adds no violation to
      either ([mobs_er_safe], [mobs_zr_safe]) and equals the first when
      no take closes ([mobs_noclose]).  Both are one-sided: a violation
      that disappears is not shown harmless.
    - SC28, HO-2 and HO-4 ([SameTake], [same_prefix], [same_eq]): a
      reader that takes as a back end does, up to closing, has as stream
      a prefix of the back end's, and the same stream when no take
      closes.  [CompInst.spec_view_mr q] and [be_spec q] ([ho2_same]),
      [NgxNgx.ngx_mr lim early] and [be_ngx lim] ([ho4_same]).
    - SC28, HO-6 ([mexcess_bv]): more takes than writer messages is an
      SD 1.0 violation for every message reader and every list of writer
      messages.  [NoExcessM] is the count bound at that generality;
      [NoExcess] is its [be_mr] case ([noexcess_embed]); the readers of
      the four TD-L2 claims are instances as they stand
      ([four_not_noexcessm]).  Members of TS-Sigma whose own SD gives a
      count bound: MPAIR and MDEV (SC-II), MH2 ([sdh2_noexcess], and SD
      1.0: [sdh2_sd10]), MBRW ([sdbrw_noexcess]), MTIME ([sdtime_count]),
      MSD ([sdmsd_count]).

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDCore HSDomain HSExec SCHS SCPair SCCount SCSub SCChar.
From FvHttp Require CompStream CompInst Refine Expect ExpectTiming ConnState TSCand TSL2 TSL2X TSL2B BodyDev Pair
  NgxReq NgxNgx H2Trans DowngradeAgree SpRun Browser MTSDCarrier.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Import CompStream(mreader, mstream).

(** ** The observation, on byte strings and any reader *)

Definition mobs {Q} (ws : list bytes) (mr : mreader Q byte) (fuel : nat) : hop nat :=
  Hop (h1_w (xc ws)) (h1_r (mends mr fuel 0 (xs ws)) (mends mr fuel 0 (xs ws))).

Lemma pim_mobs {Q} ws (mr : mreader Q byte) fuel : pim ws mr fuel = mobs (map qw_bytes ws) mr fuel.
Proof. unfold pim, mobs. rewrite xs_map, cums_xc. reflexivity. Qed.

Lemma hobs_mobs ws be fuel : hobs ws be fuel = mobs ws (be_mr be) fuel.
Proof. unfold hobs, mobs. rewrite mends_be_mr. reflexivity. Qed.

Lemma mends_ndecr {Q} (mr : mreader Q byte) : forall fuel off x j, j < length (mends mr fuel off x) ->
  startp off (mends mr fuel off x) j <= nth j (mends mr fuel off x) 0.
Proof.
  induction fuel as [|f IH]; intros off x j Lj; [cbn in Lj; lia|]. cbn [mends] in *.
  destruct (mr x) as [q r c| |]; try (cbn in Lj; lia).
  destruct j as [|j]; [cbn; lia|]. cbn [length] in Lj. destruct c; [cbn in Lj; lia|].
  specialize (IH (off + (length x - length r)) r j ltac:(lia)). destruct j as [|j]; cbn in *; exact IH.
Qed.

Lemma xc_nth ws i : i < length ws -> nth i (xc ws) 0 = xlen (S i) ws.
Proof.
  intros L. unfold xc. rewrite (nth_indep _ 0 (xlen (S 0) ws)) by (rewrite length_map, List.length_seq; exact L).
  rewrite (map_nth (fun i => xlen (S i) ws)), List.seq_nth by exact L. reflexivity.
Qed.

Lemma xc_incr ws : Forall (fun w => w <> []) ws -> Incr (xc ws).
Proof.
  intros N i Li. rewrite xc_length in Li. rewrite xc_nth by exact Li.
  assert (P : prev (xc ws) i = xlen i ws).
  { destruct i as [|i]; [reflexivity|]. cbn [prev]. apply xc_nth. lia. }
  assert (F : xlen (S i) ws = xlen i ws + length (nth i ws [])).
  { unfold xlen. rewrite (@firstn_S_snoc bytes ws i [] Li), xs_app, length_app. cbn [xs flat_map]. rewrite app_nil_r. reflexivity. }
  rewrite P, F.
  rewrite Forall_forall in N. specialize (N (nth i ws []) (nth_In _ _ Li)).
  destruct (nth i ws []) as [|b l]; [contradiction|]. cbn [length]. lia.
Qed.

Definition SD10m {Q} (ws : list bytes) (mr : mreader Q byte) (fuel : nat) : Prop :=
  HopSI (mobs ws mr fuel) /\ Exclusive (hr (mobs ws mr fuel)).

Theorem sd10m_aligned {Q} ws (mr : mreader Q byte) fuel : Forall (fun w => w <> []) ws ->
  SD10m ws mr fuel <-> Aligned (xc ws) (mends mr fuel 0 (xs ws)).
Proof.
  intros N. apply aligned_iff; [exact (xc_incr ws N)|].
  intros j Lj. rewrite <- startp_0. apply mends_ndecr. exact Lj.
Qed.

(** ** SC27: closing *)

Definition er {Q} (mr : mreader Q byte) : mreader Q byte := fun x =>
  match mr x with CompStream.MAcc q r _ => CompStream.MAcc q r false | o => o end.
Definition zr {Q} (mr : mreader Q byte) : mreader Q byte := fun x =>
  match mr x with CompStream.MAcc q r c => CompStream.MAcc q (if c then [] else r) false | o => o end.

Fixpoint NoClose {Q} (mr : mreader Q byte) (fuel : nat) (x : bytes) : Prop :=
  match fuel with
  | 0 => True
  | S f => match mr x with CompStream.MAcc _ r c => c = false /\ NoClose mr f r | _ => True end
  end.

Theorem mends_er {Q} (mr : mreader Q byte) : forall fuel off x,
  exists k, mends mr fuel off x = firstn k (mends (er mr) fuel off x).
Proof.
  induction fuel as [|f IH]; intros off x; [exists 0; reflexivity|]. cbn [mends]. unfold er at 1.
  destruct (mr x) as [q r c| |]; try (exists 0; reflexivity).
  destruct c; [exists 1; reflexivity|]. destruct (IH (off + (length x - length r)) r) as (k & E).
  exists (S k). cbn [firstn]. rewrite E. reflexivity.
Qed.

Lemma mends_noclose {Q} (mr : mreader Q byte) : forall fuel off x,
  NoClose mr fuel x -> mends mr fuel off x = mends (er mr) fuel off x.
Proof.
  induction fuel as [|f IH]; intros off x N; [reflexivity|]. cbn [mends NoClose] in *. unfold er at 1.
  destruct (mr x) as [q r c| |]; try reflexivity. destruct N as (-> & N). rewrite (IH _ _ N). reflexivity.
Qed.

(** Same length, same ends but the last, which may be earlier. *)
Definition Shrunk (l l' : list nat) : Prop :=
  length l = length l' /\ (forall j, S j < length l -> nth j l 0 = nth j l' 0) /\
  (forall j, j < length l -> nth j l 0 <= nth j l' 0).

Theorem mends_zr {Q} (mr : mreader Q byte) : (forall q r c, mr [] <> CompStream.MAcc q r c) ->
  forall fuel off x, Shrunk (mends mr fuel off x) (mends (zr mr) fuel off x).
Proof.
  intros Hn. induction fuel as [|f IH]; intros off x.
  - split; [reflexivity|]. split; intros j Lj; cbn in Lj; lia.
  - cbn [mends]. unfold zr at 1.
    destruct (mr x) as [q r c| |] eqn:E; try (split; [reflexivity|split; intros j Lj; cbn in Lj; lia]).
    destruct c.
    + assert (Z : forall o, mends (zr mr) f o [] = []).
      { intros o. destruct f; [reflexivity|]. cbn [mends]. unfold zr at 1.
        destruct (mr []) as [q0 r0 c0| |] eqn:E0; [exfalso; exact (Hn _ _ _ eq_refl)|reflexivity|reflexivity]. }
      rewrite Z. split; [reflexivity|]. split.
      * intros j Lj. cbn in Lj. lia.
      * intros [|j] Lj; [cbn; lia|cbn in Lj; lia].
    + destruct (IH (off + (length x - length r)) r) as (L & A & B). split; [cbn; rewrite L; reflexivity|]. split.
      * intros [|j] Lj; [reflexivity|]. cbn [nth length] in *. apply A. lia.
      * intros [|j] Lj; [cbn; lia|]. cbn [nth length] in *. apply B. lia.
Qed.

Lemma aligned_firstn cs es k : Aligned cs es -> Aligned cs (firstn k es).
Proof.
  intros (L & A & B). split; [rewrite length_firstn; lia|].
  split; intros j Lj; rewrite length_firstn in Lj; rewrite nth_firstn_lt' by lia; [apply A|apply B]; lia.
Qed.

Lemma aligned_shrunk cs l l' : Shrunk l l' -> Aligned cs l' -> Aligned cs l.
Proof.
  intros (L & A & B) (L' & A' & B'). split; [lia|]. split; intros j Lj.
  - rewrite (A j Lj). apply A'. lia.
  - specialize (B j Lj). specialize (B' j ltac:(lia)). lia.
Qed.

(** Closing adds no violation to what the framing alone gives. *)
Theorem mobs_er_safe {Q} ws (mr : mreader Q byte) fuel : Forall (fun w => w <> []) ws ->
  SD10m ws (er mr) fuel -> SD10m ws mr fuel.
Proof.
  intros N S. apply (sd10m_aligned ws mr fuel N). apply (sd10m_aligned ws (er mr) fuel N) in S.
  destruct (mends_er mr fuel 0 (xs ws)) as (k & ->). apply aligned_firstn. exact S.
Qed.

(** Nor to what [pi]'s convention gives. *)
Theorem mobs_zr_safe {Q} ws (mr : mreader Q byte) fuel : (forall q r c, mr [] <> CompStream.MAcc q r c) ->
  Forall (fun w => w <> []) ws -> SD10m ws (zr mr) fuel -> SD10m ws mr fuel.
Proof.
  intros Hn N S. apply (sd10m_aligned ws mr fuel N). apply (sd10m_aligned ws (zr mr) fuel N) in S.
  exact (aligned_shrunk _ _ _ (mends_zr mr Hn fuel 0 (xs ws)) S).
Qed.

(** When no take closes, the two observations are equal. *)
Theorem mobs_noclose {Q} ws (mr : mreader Q byte) fuel : NoClose mr fuel (xs ws) -> mobs ws mr fuel = mobs ws (er mr) fuel.
Proof. intros N. unfold mobs. rewrite (mends_noclose mr fuel 0 _ N). reflexivity. Qed.

(** The converse of [mobs_zr_safe] fails: SC-I's connection. *)
Theorem mobs_zr_strict : exists ws (mr : mreader (bytes * bytes * bytes) byte) fuel,
  Forall (fun w => w <> []) ws /\ ~ BoundaryViolation (mobs ws mr fuel) /\ BoundaryViolation (mobs ws (zr mr) fuel).
Proof.
  exists (map qw_bytes [w_get; w_get]), (mr_eclose (fun _ _ => true) strict), 3. destruct close_aware_safe as (V & S & _).
  split; [repeat constructor; discriminate|]. split; [rewrite <- pim_mobs; exact S|].
  rewrite pi_hobs, hobs_mobs in V.
  replace (mobs (map qw_bytes [w_get; w_get]) (zr (mr_eclose (fun _ _ => true) strict)) 3)
    with (mobs (map qw_bytes [w_get; w_get]) (be_mr be_close) 3); [exact V|].
  unfold mobs. replace (mends (zr (mr_eclose (fun _ _ => true) strict)) 3 0 (xs (map qw_bytes [w_get; w_get])))
    with (mends (be_mr be_close) 3 0 (xs (map qw_bytes [w_get; w_get]))) by (vm_compute; reflexivity).
  reflexivity.
Qed.

(** ** SC28: HO-2 and HO-4 *)

(** The reader takes exactly what the back end takes; it may close. *)
Definition SameTake (mr : mreader (bytes * bytes * bytes) byte) (be : backend) : Prop :=
  forall x, match mr x with
            | CompStream.MAcc (m, t, b) r _ => be x = Some (m, t, b, r)
            | _ => be x = None
            end.

Theorem same_prefix mr be : SameTake mr be -> forall fuel x,
  exists k, mstream mr fuel x = firstn k (be_stream be fuel x).
Proof.
  intros S. induction fuel as [|f IH]; intros x; [exists 0; reflexivity|]. cbn [CompStream.mstream be_stream].
  specialize (S x). destruct (mr x) as [[[m t] b] r c| |]; try (exists 0; reflexivity).
  rewrite S. destruct c; [exists 1; reflexivity|]. destruct (IH r) as (k & E). exists (Datatypes.S k).
  cbn [firstn]. rewrite E. reflexivity.
Qed.

Theorem same_eq mr be : SameTake mr be -> forall fuel x, NoClose mr fuel x ->
  mstream mr fuel x = be_stream be fuel x.
Proof.
  intros S. induction fuel as [|f IH]; intros x N; [reflexivity|]. cbn [CompStream.mstream be_stream NoClose] in *.
  specialize (S x). destruct (mr x) as [[[m t] b] r c| |]; try (rewrite S; reflexivity).
  rewrite S. destruct N as (-> & N). rewrite (IH r N). reflexivity.
Qed.

Lemma same_ends mr be : SameTake mr be -> forall fuel off x, mends (er mr) fuel off x = rends be fuel off x.
Proof.
  intros S. induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [mends rends]. unfold er at 1.
  specialize (S x). destruct (mr x) as [[[m t] b] r c| |]; rewrite S; [rewrite IH|..]; reflexivity.
Qed.

(** SD 1.0 of the back end carries over to the reader, closing or not. *)
Theorem same_sd10 mr be : SameTake mr be -> forall ws fuel, Forall (fun w => w <> []) ws ->
  ~ BoundaryViolation (hobs ws be fuel) -> ~ BoundaryViolation (mobs ws mr fuel).
Proof.
  intros S ws fuel N B.
  assert (E : hobs ws be fuel = mobs ws (er mr) fuel) by (unfold hobs, mobs; rewrite (same_ends mr be S); reflexivity).
  rewrite E in B. assert (P : SD10m ws (er mr) fuel).
  { apply (sd10m_aligned ws (er mr) fuel N).
    destruct (aligned_dec (xc ws) (mends (er mr) fuel 0 (xs ws))) as [A|A]; [exact A|]. exfalso. apply B.
    destruct (exclusive_dec (hr (mobs ws (er mr) fuel))) as [X|X]; [left|right; exact X].
    intros H. apply A, (sd10m_aligned ws (er mr) fuel N). split; assumption. }
  destruct (mobs_er_safe ws mr fuel N P) as (H & X). intros [K|K]; auto.
Qed.

Theorem ho2_same q : SameTake (CompInst.spec_view_mr q) (be_spec q).
Proof. intros x. unfold CompInst.spec_view_mr, be_spec. destruct (spec q x); reflexivity. Qed.

Theorem ho4_same lim early : SameTake (NgxNgx.ngx_mr lim early) (be_ngx lim).
Proof. intros x. unfold NgxNgx.ngx_mr, be_ngx. destruct (NgxReq.ngx_req lim x); reflexivity. Qed.

(** ** SC28: HO-6, any reader and any writer segmentation *)

Theorem mexcess_bv {Q} (ws : list bytes) (mr : mreader Q byte) fuel :
  TSL2B.Excess mr fuel (xs ws) (length ws) -> BoundaryViolation (mobs ws mr fuel).
Proof.
  unfold TSL2B.Excess. intros E. apply excess_bv. unfold mobs. cbn [hw hr].
  rewrite length_h1_w', length_h1_r', length_xc, mends_mstream_length. exact E.
Qed.

(** [W] is a class of connections, each a list of writer messages. *)
Definition NoExcessM {Q} (W : list bytes -> Prop) (mr : mreader Q byte) : Prop :=
  forall fuel ws, W ws -> ~ TSL2B.Excess mr fuel (xs ws) (length ws).

Theorem sd10m_noexcess {Q} (W : list bytes -> Prop) (mr : mreader Q byte) :
  (forall fuel ws, W ws -> ~ BoundaryViolation (mobs ws mr fuel)) -> NoExcessM W mr.
Proof. intros H fuel ws Hws E. exact (H fuel ws Hws (mexcess_bv ws mr fuel E)). Qed.

Theorem noexcess_embed F be :
  NoExcess F be <-> NoExcessM (fun bs => exists ws, Forall F ws /\ bs = map qw_bytes ws) (be_mr be).
Proof.
  split.
  - intros H fuel bs (ws & Hws & ->) E. rewrite xs_map, length_map in E. exact (H fuel ws Hws E).
  - intros H fuel ws Hws E. apply (H fuel (map qw_bytes ws)); [exists ws; auto|]. rewrite xs_map, length_map. exact E.
Qed.

Lemma one_not_noexcessm {Q} x (mr : mreader Q byte) fuel : TSL2B.Excess mr fuel x 1 -> ~ NoExcessM (fun ws => ws = [x]) mr.
Proof. intros E H. apply (H fuel [x] eq_refl). unfold xs. cbn [flat_map length]. rewrite app_nil_r. exact E. Qed.

(** The four TD-L2 claims, each with its own reader and its own writer
    message, from TD's [Excess] theorems. *)
Theorem four_not_noexcessm :
  ~ NoExcessM (fun ws => ws = [TSL2B.x_l21]) (TSL2B.r_l21 BodyDev.cl0_all) /\
  ~ NoExcessM (fun ws => ws = [TSL2B.x_l22 false]) TSL2B.r_l22 /\
  ~ NoExcessM (fun ws => ws = [TSL2X.w_get_cl]) (TSL2B.r_l23 (BodyDev.cl0_methods [Pair.s2b "GET"])) /\
  ~ NoExcessM (fun ws => ws = [TSL2B.x_l24]) TSL2B.r_l24.
Proof.
  split; [exact (one_not_noexcessm _ _ _ (proj1 TSL2B.l21_excess))|].
  split; [exact (one_not_noexcessm _ _ _ (proj1 TSL2B.l22_excess))|].
  split; [exact (one_not_noexcessm _ _ _ (proj1 TSL2B.l23_excess))|].
  exact (one_not_noexcessm _ _ _ TSL2B.l24_excess).
Qed.

(** ** Members of TS-Sigma whose SD gives a count bound *)

(** MH2: the writer messages are the translated requests in [h1_ok]. *)
Definition H2Conn (t : H2Trans.tprofile) (ws : list bytes) : Prop :=
  Forall (fun x => exists q, DowngradeAgree.h1_ok t q = true /\ x = H2Trans.serialize t q) ws.

Lemma sdh2_ends t p : TSCand.SD_h2 (t, p) -> forall fuel ws off, H2Conn t ws ->
  exists k, k <= length ws /\
    mends (CompInst.spec_view_mr p) fuel off (xs ws) = firstn k (map (fun i => off + xlen (S i) ws) (List.seq 0 (length ws))).
Proof.
  intros H. induction fuel as [|f IH]; intros ws off Hws; [exists 0; split; [lia|reflexivity]|].
  cbn [mends]. unfold CompInst.spec_view_mr at 1. destruct Hws as [|x ws (q & Hq & ->) Hws].
  - cbn [xs flat_map]. rewrite spec_nil. exists 0. split; [lia|reflexivity].
  - rewrite xs_cons. destruct (H q (xs ws) Hq) as (r & c & E & _). cbn [fst snd] in E. rewrite E.
    replace (length (H2Trans.serialize t q ++ xs ws) - length (xs ws)) with (length (H2Trans.serialize t q))
      by (rewrite length_app; lia).
    destruct (IH ws (off + length (H2Trans.serialize t q)) Hws) as (k & Lk & Ek).
    exists (if c then 1 else S k). split; [cbn; destruct c; lia|].
    cbn [length List.seq map]. rewrite <- List.seq_shift, map_map.
    destruct c; cbn [firstn]; rewrite xlen_cons; unfold xlen at 1; cbn [firstn xs flat_map length]; rewrite Nat.add_0_r;
      [reflexivity|]. f_equal. rewrite Ek. f_equal. apply map_ext. intros i. rewrite xlen_cons. lia.
Qed.

Lemma h2conn_nonempty t p ws : TSCand.SD_h2 (t, p) -> H2Conn t ws -> Forall (fun w => w <> []) ws.
Proof.
  intros H Hws. eapply Forall_impl; [|exact Hws]. intros x (q & Hq & ->) E.
  destruct (H q [] Hq) as (r & c & A & _). cbn [fst snd] in A. rewrite E in A. cbn [app] in A.
  rewrite spec_nil in A. discriminate A.
Qed.

(** MH2's own SD gives SD 1.0 on the connections its translator writes. *)
Theorem sdh2_sd10 t p : TSCand.SD TSCand.MH2 (TSCand.sys TSCand.MH2 (t, p)) ->
  forall fuel ws, H2Conn t ws -> ~ BoundaryViolation (mobs ws (CompInst.spec_view_mr p) fuel).
Proof.
  intros H fuel ws Hws. pose proof (h2conn_nonempty t p ws H Hws) as N.
  destruct (sdh2_ends t p H fuel ws 0 Hws) as (k & _ & E).
  assert (S : SD10m ws (CompInst.spec_view_mr p) fuel).
  { apply (sd10m_aligned ws _ fuel N). rewrite E. apply aligned_firstn.
    change (map (fun i => 0 + xlen (S i) ws) (List.seq 0 (length ws))) with (xc ws).
    split; [lia|]. split; intros j _; lia. }
  destruct S as (S & X). intros [K|K]; auto.
Qed.

Corollary sdh2_noexcess t p : TSCand.SD TSCand.MH2 (TSCand.sys TSCand.MH2 (t, p)) ->
  NoExcessM (H2Conn t) (CompInst.spec_view_mr p).
Proof. intros H. apply sd10m_noexcess. exact (sdh2_sd10 t p H). Qed.

(** MBRW: the writes are those of allowed fetches. *)
Theorem sdbrw_noexcess (A : Browser.fetch -> Prop) wr be : TSCand.SD_brw (A, wr, be) ->
  NoExcess (fun w => exists f, A f /\ w = wr f) be.
Proof.
  intros H. apply noexcess_iff. intros fuel ws Hws.
  assert (E : exists fs, Forall A fs /\ ws = map wr fs).
  { induction Hws as [|w ws (f & Af & ->) _ (fs & Afs & ->)]; [exists []; auto|]. exists (f :: fs). auto. }
  destruct E as (fs & Afs & ->). destruct (H fuel fs Afs) as (k & Lk & E). unfold Refine.observed in E.
  rewrite E, length_firstn. unfold Refine.forwarded in *. rewrite length_map in *. lia.
Qed.

(** MTIME: the reference count is the number of requests sent in full. *)
Theorem sdtime_count bes : TSCand.SD_time bes -> forall i fuel ws, Forall ExpectTiming.c_ok ws ->
  length (ConnState.be_cstream bes i fuel (ExpectTiming.cwire ws)) <= length (ExpectTiming.csent ws).
Proof.
  intros H i fuel ws Hws. destruct (H i fuel ws Hws) as (k & Lk & E). rewrite E, length_map, length_firstn. lia.
Qed.

(** MSD: its SD is SD 1.0 on the hop. *)
Theorem sdmsd_count (H : hop nat) : TSCand.SD TSCand.MSD H -> length (hr H) <= length (hw H).
Proof. intros (S & X). exact (count_bound_pos H S X). Qed.
