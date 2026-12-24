(** * SC14-SC18 (file SCSub): SD_pair and SD 1.0 on the constructible
      systems of MPAIR and MDEV, and the close convention of pi

    SC-I proved [SCPair.sdpair_sd10_incomparable] over the general PAIR
    space (any write class, any [ReqFwd.backend]); neither witness back
    end is one that [TSCand.sys MPAIR] ([be_spec q]) or [TSCand.sys MDEV]
    ([BodyDev.be_xspec d q]) builds.  This file asks the question on
    those systems.

    - The bridge ([ViewTight], [tight_pair_sd10]): if, on the writes of
      [F], a take that reports a write's own view ends exactly where the
      write ends, then [SD_pair] gives SD 1.0.  SD_pair fixes the views of
      the takes; tightness turns correct views into correct ends.
    - SC14/SC15, the direction SD_pair => SD 1.0: [be_spec q] and every
      [be_xspec d q] are tight on [qw_ok_ctl] ([spec_tight],
      [xspec_tight]).  So on the constructible MDEV systems with writes in
      [qw_ok_ctl], SD_pair implies SD 1.0 ([mdev_pair_sd10]); on the
      constructible MPAIR systems with such writes both always hold
      ([mpair_both]).  The SC-I counterexample of this direction cannot
      occur there.  Outside [qw_ok_ctl] tightness fails for [be_spec]
      ([spec_not_tight]: a write that declares a chunk longer than it
      sends); whether SD_pair => SD 1.0 then fails on MPAIR is not
      settled here.
    - SC14/SC15, the direction SD 1.0 => SD_pair: it fails on both
      constructible subdomains ([mpair_sd10_not_pair],
      [mdev_sd10_not_pair]): a chunked write whose declared view carries
      content its bytes do not send.  The writes of the witness are
      outside [qw_ok]: the back end reads the bytes correctly, the writer
      misdeclares what it sent.
    - SC16/SC17 (close): [ReqFwd.backend] has no close; [be_mr] drops
      #605's close flag; [pi] counts a closing take as consuming up to
      the end of the remaining bytes.  [mends] is the close-aware ends:
      a take ends where the parser's request ends, and the reader stops
      after a close.  On non-closing readers it is [rends]
      ([mends_be_mr]): pi is faithful there.  On the answer-and-close
      reader of SC-I's counterexample, the close-aware observation has
      no violation ([close_aware_safe]) where pi has one
      ([SCPair.sdpair_not_sd10]); more generally, on every
      answer-early-and-close reader [mr_eclose], SD_pair gives SD 1.0 on
      the close-aware observation ([eclose_pair_sd10m]).  The SC-I
      direction SD_pair -/-> SD 1.0 is a property of pi's close
      convention, not of the component.

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main ReqFwd ReqFwdDev FwdSer
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HSDomain SCPair.
From FvHttp Require CompStream Refine Expect TSCand BodyDev Pair.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** From prefix ends to SD 1.0 *)

Lemma sd10_of_prefix ws be fuel k : rends be fuel 0 (qstream ws) = firstn k (cums 0 ws) -> SD10pos ws be fuel.
Proof.
  intros Ek.
  unfold SD10pos, pi, pi_ends. rewrite Ek. set (cs := cums 0 ws).
  assert (Ic : Incr cs) by apply cums_incr.
  assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
  split.
  - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij).
    apply in_seq in Ij. rewrite length_firstn in Ij.
    exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
    + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
    + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
      split; [reflexivity|]. intros u Hu. exact Hu.
  - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
    split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
    pose proof (Ie j Lj). lia.
Qed.

Lemma firstn_nil_same {A B} k (l : list A) (l' : list B) :
  length l = length l' -> firstn k l = [] -> firstn k l' = [].
Proof.
  intros L E. apply length_zero_iff_nil. apply (f_equal (@length A)) in E.
  rewrite length_firstn in *. cbn in E. lia.
Qed.

(** ** The bridge: tight back ends *)

Definition ViewTight (F : qwrite -> Prop) (be : backend) : Prop :=
  forall w y m t b r, F w -> be (qw_bytes w ++ y) = Some (m, t, b, r) -> (m, t, b) = qw_view w -> r = y.

Lemma tight_rends F be : ViewTight F be -> forall fuel ws off k, Forall F ws ->
  be_stream be fuel (qstream ws) = map qw_view (firstn k ws) ->
  rends be fuel off (qstream ws) = firstn k (cums off ws).
Proof.
  intros T fuel. induction fuel as [|f IH]; intros ws off k Hws E.
  - cbn in *. symmetry. apply (firstn_nil_same k ws); [symmetry; apply cums_length|].
    symmetry in E. apply map_eq_nil in E. exact E.
  - cbn [rends be_stream] in *. destruct (be (qstream ws)) as [[[[m t] b] r]|] eqn:Eb.
    + destruct ws as [|w ws]; [destruct k; discriminate E|]. destruct k as [|k]; [discriminate E|].
      cbn [firstn map] in E.
      pose proof (f_equal (@hd _ (m, t, b)) E) as Ev. pose proof (f_equal (@tl _) E) as Es.
      cbn [hd tl] in Ev, Es. clear E.
      apply Forall_cons_iff in Hws as [Hw Hws'].
      rewrite qstream_cons in Eb |- *.
      pose proof (T w (qstream ws) m t b r Hw Eb Ev) as ->.
      replace (length (qw_bytes w ++ qstream ws) - length (qstream ws)) with (length (qw_bytes w))
        by (rewrite length_app; lia).
      cbn [cums firstn]. f_equal. apply IH; assumption.
    + symmetry. apply (firstn_nil_same k ws); [symmetry; apply cums_length|].
      symmetry in E. apply map_eq_nil in E. exact E.
Qed.

Theorem tight_pair_sd10 F be : ViewTight F be -> TSCand.SD_pair (F, be) -> SD10sys F be.
Proof.
  intros T P fuel ws Hws. apply sd10_of_pos.
  destruct (P fuel ws Hws) as (k & Lk & E). unfold Refine.observed, Refine.forwarded in E.
  rewrite firstn_map in E.
  apply (sd10_of_prefix ws be fuel k). apply (tight_rends F be T); assumption.
Qed.

(** ** SC14/SC15: the constructible back ends are tight on [qw_ok_ctl] *)

Lemma spec_tight q : ViewTight qw_ok_ctl (be_spec q).
Proof.
  intros w y m t b r Hw E _. destruct (faithful_ctl_spec q) as [_ Hf].
  specialize (Hf w y Hw). rewrite E in Hf. tauto.
Qed.

Lemma xspec_tight d q : ViewTight qw_ok_ctl (BodyDev.be_xspec d q).
Proof.
  intros w y m t b r Hw E V. destruct (faithful_ctl_spec q) as [_ Hf].
  specialize (Hf w y Hw). unfold be_spec in Hf. unfold BodyDev.be_xspec in E.
  destruct (spec q (qw_bytes w ++ y)) as [rq rest c| |]; try discriminate E.
  destruct Hf as (_ & _ & Hb & ->).
  assert (Vb : b = qw_body w) by (unfold qw_view in V; congruence).
  destruct (BodyDev.skips _ _ _ _); injection E as _ _ Eb Er; subst r.
  - rewrite Hb, <- Vb, <- Eb. reflexivity.
  - reflexivity.
Qed.

(** MDEV, the direction of SC-I's first counterexample: on writes in
    [qw_ok_ctl] it cannot fail. *)
Theorem mdev_pair_sd10 (F : qwrite -> Prop) d q : (forall w, F w -> qw_ok_ctl w) ->
  TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (F, d, q)) -> SD10sys F (BodyDev.be_xspec d q).
Proof.
  intros HF P. apply (tight_pair_sd10 F); [|exact P].
  intros w y m t b r Hw. exact (xspec_tight d q w y m t b r (HF w Hw)).
Qed.

(** MPAIR on such writes: both hold. *)
Theorem mpair_both (F : qwrite -> Prop) q : (forall w, F w -> qw_ok_ctl w) ->
  TSCand.SD TSCand.MPAIR (TSCand.sys TSCand.MPAIR (F, q)) /\ SD10sys F (be_spec q).
Proof.
  intros HF. assert (Hf : faithful_on F (be_spec q)).
  { destruct (faithful_ctl_spec q) as [Hn H]. split; [exact Hn|]. intros w y Hw. exact (H w y (HF w Hw)). }
  exact (core_both_sys F (be_spec q) Hf).
Qed.

(** Outside [qw_ok_ctl], [be_spec] is not tight: the write declares a
    chunk of 6 bytes and sends 1; the parser takes the next 5 bytes of
    the write, and, on the bytes that follow, ends past the write while
    reporting exactly the write's view. *)
Definition hx6 (n : nat) : bytes := if Nat.eqb n 1 then [x36] else hex n.
Definition s_host : bytes := Pair.s2b "Host".
Definition s_te : bytes := Pair.s2b "Transfer-Encoding".
Definition w_six : qwrite :=
  mkQw hx6 (Pair.s2b "POST") [x2f] [(s_host, [x61]); (s_te, Pair.s2b "chunked")] (QChunk [[x61]] [])
    [x61; x0d; x0a; x30; x0d; x0a].
Definition y_six : bytes := [x30; x0d; x0a; x0d; x0a].

Lemma six_take : be_spec strict (qw_bytes w_six ++ y_six) =
  Some (qw_m w_six, qw_t w_six, qw_body w_six, []).
Proof. vm_compute. reflexivity. Qed.

Theorem spec_not_tight : ~ ViewTight (fun w => w = w_six) (be_spec strict).
Proof.
  intros T. pose proof (T w_six y_six _ _ _ _ eq_refl six_take eq_refl) as E. discriminate E.
Qed.

(** ** SC14/SC15: SD 1.0 does not give SD_pair on the constructible systems *)

(** An empty chunked request, and the same bytes with a declared view
    that carries two bytes of content. *)
Definition w_ch : qwrite :=
  mkQw hex (Pair.s2b "POST") [x2f] [(s_host, [x61]); (s_te, Pair.s2b "chunked")] (QChunk [] []) [].
Definition w_lie : qwrite :=
  mkQw hex (Pair.s2b "POST") [x2f] [(s_host, [x61]); (s_te, Pair.s2b "chunked")] (QChunk [] []) [x7a; x7a].

Lemma w_ch_ok : qw_ok_ctl w_ch.
Proof. apply qw_ok_ctl_wider. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. cbn. repeat split; vm_compute; reflexivity. Qed.

Lemma lie_bytes : qw_bytes w_lie = qw_bytes w_ch.
Proof. reflexivity. Qed.

Lemma cums_bytes ws ws' : map qw_bytes ws = map qw_bytes ws' -> forall off, cums off ws = cums off ws'.
Proof.
  revert ws'. induction ws as [|w ws IH]; intros [|w' ws'] E off; try discriminate E; [reflexivity|].
  cbn in E. injection E as Ew Es. cbn [cums]. rewrite Ew, (IH ws' Es). reflexivity.
Qed.

Lemma qstream_bytes ws ws' : map qw_bytes ws = map qw_bytes ws' -> qstream ws = qstream ws'.
Proof.
  revert ws'. induction ws as [|w ws IH]; intros [|w' ws'] E; try discriminate E; [reflexivity|].
  cbn in E. injection E as Ew Es. rewrite !qstream_cons, Ew, (IH ws' Es). reflexivity.
Qed.

Lemma pi_bytes ws ws' be be' fuel : map qw_bytes ws = map qw_bytes ws' ->
  (forall x, option_map snd (be x) = option_map snd (be' x)) -> pi ws be fuel = pi ws' be' fuel.
Proof.
  intros E B. unfold pi, pi_ends. rewrite (cums_bytes ws ws' E 0), (qstream_bytes ws ws' E).
  rewrite (rends_ext be be' B). reflexivity.
Qed.

Lemma lie_sd10 be : faithful_on qw_ok_ctl be -> SD10sys (fun w => w = w_lie) be.
Proof.
  intros Hf fuel ws Hws.
  assert (E : map qw_bytes ws = map qw_bytes (map (fun _ => w_ch) ws)).
  { induction Hws as [|w ws -> _ IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
  unfold SD10. rewrite (pi_bytes ws _ be be fuel E (fun x => eq_refl)).
  apply sd10_of_pos. apply (pi_boundary_on qw_ok_ctl); [|exact Hf].
  apply Forall_forall. intros w Hw. apply in_map_iff in Hw as (? & <- & _). exact w_ch_ok.
Qed.

Lemma lie_not_pair be : be (qw_bytes w_lie) = Some (qw_m w_lie, qw_t w_lie, [], []) ->
  ~ TSCand.SD_pair ((fun w => w = w_lie), be).
Proof.
  intros B H. destruct (H 1 [w_lie] (Forall_cons _ eq_refl (Forall_nil _))) as (k & Lk & E).
  unfold Refine.observed, Refine.forwarded in E.
  replace (qstream [w_lie]) with (qw_bytes w_lie) in E by (unfold qstream; cbn [flat_map]; symmetry; apply app_nil_r).
  cbn [snd be_stream] in E. rewrite B in E. cbn in Lk. destruct k as [|[|k]]; [discriminate E| |lia].
  cbn in E. injection E as E. discriminate E.
Qed.

Theorem mpair_sd10_not_pair :
  SD10sys (fun w => w = w_lie) (be_spec strict) /\
  ~ TSCand.SD TSCand.MPAIR (TSCand.sys TSCand.MPAIR ((fun w => w = w_lie), strict)).
Proof.
  split; [exact (lie_sd10 _ (faithful_ctl_spec strict))|].
  apply lie_not_pair. vm_compute. reflexivity.
Qed.

Lemma xspec_rfc q x : BodyDev.be_xspec BodyDev.rfc_bdev q x = be_spec q x.
Proof. unfold BodyDev.be_xspec, be_spec. destruct (spec q x); reflexivity. Qed.

Theorem mdev_sd10_not_pair :
  SD10sys (fun w => w = w_lie) (BodyDev.be_xspec BodyDev.rfc_bdev strict) /\
  ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV ((fun w => w = w_lie), BodyDev.rfc_bdev, strict)).
Proof.
  split.
  - apply lie_sd10. destruct (faithful_ctl_spec strict) as [Hn Hf]. split.
    + rewrite xspec_rfc. exact Hn.
    + intros w y Hw. rewrite xspec_rfc. exact (Hf w y Hw).
  - apply lie_not_pair. rewrite xspec_rfc. vm_compute. reflexivity.
Qed.

(** ** SC16/SC17: consumption, close and discard *)

(** The close-aware ends of a message reader: a take ends where the
    reader's request ends; after a close the reader takes nothing more. *)
Fixpoint mends {Q} (mr : CompStream.mreader Q byte) (fuel off : nat) (x : bytes) : list nat :=
  match fuel with
  | 0 => []
  | S f =>
      match mr x with
      | CompStream.MAcc _ r c =>
          (off + (length x - length r)) :: (if c then [] else mends mr f (off + (length x - length r)) r)
      | _ => []
      end
  end.

Definition pim {Q} (ws : list qwrite) (mr : CompStream.mreader Q byte) (fuel : nat) : hop nat :=
  Hop (h1_w (cums 0 ws)) (h1_r (mends mr fuel 0 (qstream ws)) (mends mr fuel 0 (qstream ws))).

(** On a reader that never closes, the close-aware ends are pi's. *)
Theorem mends_be_mr be : forall fuel off x, mends (be_mr be) fuel off x = rends be fuel off x.
Proof.
  induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [mends rends]. unfold be_mr.
  destruct (be x) as [[[[m t] b] r]|]; [rewrite IH; reflexivity|reflexivity].
Qed.

Corollary pim_be_mr ws be fuel : pim ws (be_mr be) fuel = pi ws be fuel.
Proof. unfold pim, pi, pi_ends. rewrite mends_be_mr. reflexivity. Qed.

(** The same count as the stream. *)
Lemma mends_mstream_length {Q} (mr : CompStream.mreader Q byte) : forall fuel off x,
  length (mends mr fuel off x) = length (CompStream.mstream mr fuel x).
Proof.
  induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [mends CompStream.mstream].
  destruct (mr x) as [q r c| |]; try reflexivity. destruct c; cbn [length]; [reflexivity|rewrite IH; reflexivity].
Qed.

(** Answer early and close: the request is the parser's, the close flag
    is set when [early] fires, the bytes after the request stay where
    they are (they are discarded by the close, not consumed). *)
Definition mr_eclose (early : bytes -> bytes -> bool) (q : Profile) : CompStream.mreader (bytes * bytes * bytes) byte :=
  fun x => match be_spec q x with
           | Some (m, t, b, r) => CompStream.MAcc (m, t, b) r (early m t)
           | None => CompStream.MRej
           end.

(** It reports the views [Expect.be_eclose] reports. *)
Lemma eclose_stream early q : forall fuel x,
  be_stream (Expect.be_eclose early q) fuel x = CompStream.mstream (mr_eclose early q) fuel x.
Proof.
  intros fuel. induction fuel as [|f IH]; intros x; [reflexivity|]. cbn [be_stream CompStream.mstream].
  unfold Expect.be_eclose, mr_eclose. destruct (be_spec q x) as [[[[m t] b] r]|]; [|reflexivity].
  destruct (early m t).
  - destruct f; [reflexivity|]. cbn [be_stream]. unfold Expect.be_eclose, be_spec. rewrite spec_nil. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma eclose_mends early q fuel ws off k : Forall qw_ok_ctl ws ->
  CompStream.mstream (mr_eclose early q) fuel (qstream ws) = map qw_view (firstn k ws) ->
  mends (mr_eclose early q) fuel off (qstream ws) = firstn k (cums off ws).
Proof.
  destruct (faithful_ctl_spec q) as [Hn Hf].
  revert ws off k. induction fuel as [|f IH]; intros ws off k Hws E.
  - cbn in *. symmetry. apply (firstn_nil_same k ws); [symmetry; apply cums_length|].
    symmetry in E. apply map_eq_nil in E. exact E.
  - cbn [mends CompStream.mstream] in *. unfold mr_eclose in *.
    destruct (be_spec q (qstream ws)) as [[[[m t] b] r]|] eqn:Eb.
    + destruct ws as [|w ws]; [destruct k; discriminate E|]. destruct k as [|k]; [discriminate E|].
      apply Forall_cons_iff in Hws as [Hw Hws'].
      rewrite qstream_cons in Eb |- *. specialize (Hf w (qstream ws) Hw). rewrite Eb in Hf.
      destruct Hf as (_ & _ & _ & ->).
      replace (length (qw_bytes w ++ qstream ws) - length (qstream ws)) with (length (qw_bytes w))
        by (rewrite length_app; lia).
      cbn [cums firstn]. f_equal. cbn [firstn map] in E.
      pose proof (f_equal (@tl _) E) as Es. cbn [tl] in Es. clear E. rename Es into E.
      destruct (early m t).
      * symmetry. apply (firstn_nil_same k ws); [symmetry; apply cums_length|].
        symmetry in E. apply map_eq_nil in E. exact E.
      * apply IH; assumption.
    + symmetry. apply (firstn_nil_same k ws); [symmetry; apply cums_length|].
      symmetry in E. apply map_eq_nil in E. exact E.
Qed.

Lemma pim_of_prefix {Q} ws (mr : CompStream.mreader Q byte) fuel k :
  mends mr fuel 0 (qstream ws) = firstn k (cums 0 ws) ->
  HopSI (pim ws mr fuel) /\ Exclusive (hr (pim ws mr fuel)).
Proof.
  intros Ek.
  unfold pim. rewrite Ek. set (cs := cums 0 ws).
  assert (Ic : Incr cs) by apply cums_incr.
  assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
  split.
  - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij).
    apply in_seq in Ij. rewrite length_firstn in Ij.
    exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
    + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
    + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
      split; [reflexivity|]. intros u Hu. exact Hu.
  - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
    split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
    pose proof (Ie j Lj). lia.
Qed.

(** On the close-aware observation, SD_pair gives SD 1.0 for every
    answer-early-and-close reader. *)
Theorem eclose_pair_sd10m (F : qwrite -> Prop) early q : (forall w, F w -> qw_ok_ctl w) ->
  TSCand.SD_pair (F, Expect.be_eclose early q) ->
  forall fuel ws, Forall F ws -> ~ BoundaryViolation (pim ws (mr_eclose early q) fuel).
Proof.
  intros HF P fuel ws Hws.
  destruct (P fuel ws Hws) as (k & _ & E). unfold Refine.observed, Refine.forwarded in E.
  cbn [snd] in E. rewrite firstn_map, eclose_stream in E.
  assert (Hok : Forall qw_ok_ctl ws) by (eapply Forall_impl; [exact HF|exact Hws]).
  destruct (pim_of_prefix ws _ fuel k (eclose_mends early q fuel ws 0 k Hok E)) as [S X].
  intros [N|N]; auto.
Qed.

(** SC-I's counterexample, read close-aware: the reader answers the first
    request and closes; the second write is discarded, not consumed.
    pi reports a violation ([SCPair.sdpair_not_sd10]); the close-aware
    observation does not. *)
Theorem close_aware_safe :
  BoundaryViolation (pi [w_get; w_get] be_close 3) /\
  ~ BoundaryViolation (pim [w_get; w_get] (mr_eclose (fun _ _ => true) strict) 3) /\
  be_stream be_close 3 (qstream [w_get; w_get]) =
    CompStream.mstream (mr_eclose (fun _ _ => true) strict) 3 (qstream [w_get; w_get]).
Proof.
  split; [exact (proj2 (proj2 sdpair_not_sd10))|]. split; [|apply eclose_stream].
  apply (eclose_pair_sd10m qw_ok_ctl (fun _ _ => true) strict (fun w H => H) be_close_pair).
  constructor; [exact w_get_ctl|constructor; [exact w_get_ctl|constructor]].
Qed.

(** ** SC15/SC18: a deviating back end that drops content and keeps
    boundaries (fixed connections)

    On MDEV with writes in [qw_ok_ctl] the remaining direction is
    SD 1.0 without SD_pair.  [cl0_all] reads a POST with one byte of
    content as having none and leaves the byte unread; the byte cannot
    start a request, so the reader stops.  SD_pair fails (a system-level
    refutation: one connection suffices).  SD 1.0 holds on the
    connections of one, two and three such writes ([sp_sd10_123]): one
    reader message, starting where the first write starts and ending
    before it ends.  The system-level SD 1.0 claim for all connections is
    not proved here: it needs the parser to reject every input that
    starts with this byte followed by a write, a fact about [Exec.spec]
    on open inputs. *)
Definition w_sp : qwrite :=
  mkQw hex (Pair.s2b "POST") (Pair.s2b "/x") [(s_host, [x61]); (Pair.s2b "Content-Length", [x31])] QLen [x20].

Lemma w_sp_ok : qw_ok_ctl w_sp.
Proof. apply qw_ok_ctl_wider. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. cbn. split; vm_compute; reflexivity. Qed.

Lemma one_short_pos cs a : 0 < a -> a <= nth 0 cs 0 -> cs <> [] ->
  HopSI (Hop (h1_w cs) (h1_r [a] [a])) /\ Exclusive (hr (Hop (h1_w cs) (h1_r [a] [a]))).
Proof.
  intros Ha Lc Nc. split.
  - intros m Hm. cbn in Hm. destruct Hm as [<-|[]].
    exists (WM 0 (prev cs 0) (iv (prev cs 0) (nth 0 cs 0))). split.
    + unfold h1_w. apply in_map_iff. exists 0. split; [reflexivity|]. apply in_seq.
      destruct cs; [contradiction|cbn; lia].
    + unfold Owns. cbn. split; [reflexivity|]. unfold iv. intros u Hu. lia.
  - intros j k x y Ej Ek _. cbn in Ej, Ek. destruct j as [|[|j]], k as [|[|k]]; try discriminate; reflexivity.
Qed.

Definition be_sp : backend := BodyDev.be_xspec BodyDev.cl0_all strict.

Theorem sp_sd10_123 : forall n, 1 <= n <= 3 -> SD10 (repeat w_sp n) be_sp 4.
Proof.
  intros n Hn. apply sd10_of_pos.
  destruct n as [|[|[|[|n]]]]; try lia; unfold SD10pos;
    [replace (pi (repeat w_sp 1) be_sp 4) with (Hop (h1_w [47]) (h1_r [46] [46])) by (vm_compute; reflexivity)
    |replace (pi (repeat w_sp 2) be_sp 4) with (Hop (h1_w [47; 94]) (h1_r [46] [46])) by (vm_compute; reflexivity)
    |replace (pi (repeat w_sp 3) be_sp 4) with (Hop (h1_w [47; 94; 141]) (h1_r [46] [46])) by (vm_compute; reflexivity)];
    apply one_short_pos; cbn; (lia || discriminate).
Qed.

Theorem sp_not_pair : ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV ((fun w => w = w_sp), BodyDev.cl0_all, strict)).
Proof.
  intros H. destruct (H 1 [w_sp] (Forall_cons _ eq_refl (Forall_nil _))) as (k & Lk & E).
  cbn in Lk. destruct k as [|[|k]]; [vm_compute in E; discriminate E| |lia].
  vm_compute in E. discriminate E.
Qed.

(** ** SC12 (SC-F10): what each projection drops, on one input each

    Same complete view stream, different ends: on a request followed by
    one byte, the RFC back end leaves the byte, the answer-and-close back
    end drops it.  Same ends, different view stream: the relabelling back
    end of SC-I frames as the RFC back end and reports another method. *)
Definition x_tail : bytes := qw_bytes w_get ++ [x5a].

Theorem stream_same_ends_differ :
  be_stream be_close 3 x_tail = be_stream (be_spec strict) 3 x_tail /\
  rends be_close 3 0 x_tail = [27] /\ rends (be_spec strict) 3 0 x_tail = [26].
Proof. vm_compute. repeat split. Qed.

Theorem ends_same_stream_differ :
  rends be_relabel 3 0 (qstream [w_get]) = rends (be_spec strict) 3 0 (qstream [w_get]) /\
  be_stream be_relabel 3 (qstream [w_get]) <> be_stream (be_spec strict) 3 (qstream [w_get]).
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
