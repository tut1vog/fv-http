(** * HS51-HS60 (file HSLife): the request lifecycle, and where the dynamic
    boundary guarantee comes from

    HS-III-A proved the execution-level boundary invariant from two
    conditions on the recipient: the HS-II framing obligation
    ([HSRecv.BoundaryOn]) and [HSExec.PrefixStable].  The second had no
    established relation to the RFC's own obligations (HS-O10), and its
    read step merged three things the RFC keeps apart: processing what has
    arrived, completing a message by its framing, and committing a request
    that SD 1.0 then observes.

    This file separates them and asks where the guarantee actually comes
    from.

    - [reader] (HS52, HS56): a recipient with an internal state and two
      relations - [rd_process] (incremental processing, consumes nothing,
      produces no request) and [rd_commit] (a request is committed and
      bytes are consumed).  Relations, not functions: the recipient may be
      nondeterministic and may keep whatever state it likes.  The stateless
      [ReqFwd.backend] of HS-I to HS-III-A is the special case [fun_reader]
      with [St = unit].
    - [CommitsComplete] (HS51, HS58): the obligation this file uses.  Read
      it precisely: on a prefix of a stream of complete requests (an
      [Arrival]), *when a commit happens* the bytes it consumes are exactly
      one complete request of the domain, and what is left over is kept as
      the remainder ([u = x ++ rest] with [P x]).  That is more than "a
      complete request has arrived": it also fixes the remainder.  Its
      normative content is RFC 9110 6.1's notion of a complete message (all
      the bytes the framing indicates have arrived) plus the
      back-to-back reading of a persistent connection; it says nothing
      about stability of accepts under later bytes, and its derivation from
      the RFC is open (HS-O10).
    - [y_boundary] (HS59): from that obligation alone - [PrefixStable],
      [BoundaryOn], determinism and statelessness are not premises of it -
      every reachable state has consumed exactly the first [k] requests of
      the sender.  (This is not a claim that the obligation implies
      [BoundaryOn]: the two quantify over different inputs and over
      different recipient shapes; what holds is the restricted form
      [commits_complete_boundary_on_arrivals].)  The
      premature-accept case is excluded by prefix uniqueness of complete
      requests ([frames_prefix_unique]), which is a fact about the RFC
      framing, not an extra assumption.
    - [hs_h1v6_no] (HS59): NO on the resulting domain H1-v6, which contains
      stateful nondeterministic recipients.
    - [reader_commits_complete] (HS57): the HS-III-A conditions imply this
      one, with [PrefixStable] weakened to [RestStable] (only the remainder
      component has to be stable - that is all the boundary argument ever
      reads).  [rest_stable_weaker] shows the weakening is strict.  So
      H1-v5 embeds in H1-v6 ([x_in_h1v6]).
    - [ypi] (HS53, HS54, HS55): the observation map.  Write messages come
      from completed writes ([xfull_spec] pins that down), read messages
      from commits and from nothing else ([y_ends_only_commit]); a run that
      only writes and processes has no read messages ([y_quiet_boundary]),
      and a premature commit is visible ([ypi_can_violate]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv HSExec.
Import ListNotations.

(** ** HS51: complete requests are prefix-free

    If a complete request is a prefix of a complete request, they are
    equal.  This is [HSRecv.frames_end] read backwards, and it is what
    makes "commit only when a complete request has arrived" strong enough:
    a recipient cannot commit on half of one, because half of a complete
    request is not a complete request. *)
Lemma frames_prefix_unique x y : SpecFrames x -> SpecFrames (x ++ y) -> y = [].
Proof.
  intros Hx Hxy.
  pose proof (frames_framed (x ++ y) [] Hxy) as HA. rewrite app_nil_r in HA.
  symmetry. exact (frames_end x y [] Hx HA).
Qed.

Corollary spec_sends_prefix_unique x y : SpecSends x -> SpecSends (x ++ y) -> y = [].
Proof.
  intros Hx Hxy.
  exact (frames_prefix_unique x y (spec_sends_frames x Hx) (spec_sends_frames _ Hxy)).
Qed.

Lemma complete_prefix_eq x y x' y' :
  SpecFrames x -> SpecFrames x' -> x ++ y = x' ++ y' -> x = x'.
Proof.
  intros Hx Hx' E. destruct (app_eq_app _ _ _ _ E) as (l & [(E1 & E2)|(E1 & E2)]).
  - subst x. rewrite (frames_prefix_unique x' l Hx' Hx), app_nil_r. reflexivity.
  - subst x'. rewrite (frames_prefix_unique x l Hx Hx'), app_nil_r. reflexivity.
Qed.

(** A commit that consumed a complete request consumed the sender's next
    request: both are complete and both are prefixes of what is left of the
    stream. *)
Lemma commit_at_message (P : bytes -> Prop) ws k x y z :
  (forall u, P u -> SpecFrames u) -> Forall P ws -> k < length ws ->
  x ++ y ++ z = xs (skipn k ws) -> P x -> x = nth k ws [].
Proof.
  intros HP Hws Lw E Hx.
  assert (Hwk : P (nth k ws [])) by (apply (proj1 (Forall_forall _ ws) Hws); apply nth_In; exact Lw).
  rewrite (skipn_nth_cons k ws []) in E by exact Lw. rewrite xs_cons in E.

  exact (complete_prefix_eq x (y ++ z) (nth k ws []) (xs (skipn (S k) ws))
           (HP x Hx) (HP _ Hwk) E).
Qed.

(** ** HS52, HS56: a recipient with an internal state, and three events

    [Arrival P u]: [u] is what has arrived of a stream of complete
    requests.  The obligation below is required on those inputs only - the
    recipient's behaviour on streams the domain never produces is not
    constrained, exactly as in HS-II-C. *)
Definition Arrival (P : bytes -> Prop) (u : bytes) : Prop :=
  exists ws n, Forall P ws /\ u = firstn n (xs ws).

Lemma forall_skipn {A} (P : A -> Prop) k (l : list A) : Forall P l -> Forall P (skipn k l).
Proof.
  revert l. induction k as [|k IH]; intros [|a l] H; cbn [skipn]; try exact H.
  apply IH. inversion H; assumption.
Qed.

Lemma arrival_state ws k d (P : bytes -> Prop) :
  Forall P ws -> Arrival P (firstn d (xs (skipn k ws))).
Proof. intros Hws. exists (skipn k ws), d. split; [apply forall_skipn; exact Hws|reflexivity]. Qed.

Section Life.
Variable St : Type.

Record reader := RD {
  rd_process : St -> bytes -> St -> Prop;
  rd_commit : St -> bytes -> bytes -> bytes -> bytes -> bytes -> St -> Prop
}.

(** ** HS51, HS58: the obligation, read off RFC 9110 6.1

    A request is committed only once it is complete - all the bytes its
    framing indicates have arrived - and the commit consumes exactly it.
    Nothing about later bytes, nothing about the recipient's state. *)
Definition CommitsComplete (P : bytes -> Prop) (rd : reader) : Prop :=
  forall st u m t b rest st', Arrival P u -> rd_commit rd st u m t b rest st' ->
    exists x, P x /\ u = x ++ rest.

Record yst := YS { y_sent : nat; y_pos : nat; y_ends : list nat; y_open : bool; y_rd : St }.

Inductive YEv := YWrite (n : nat) | YProcess | YCommit (m t b : bytes) | YClose.

Definition y_in (ws : list bytes) (s : yst) : bytes := skipn (y_pos s) (firstn (y_sent s) (xs ws)).

Inductive YStep (ws : list bytes) (rd : reader) : yst -> YEv -> yst -> Prop :=
| YS_write s n :
    y_open s = true -> y_sent s + n <= length (xs ws) ->
    YStep ws rd s (YWrite n) (YS (y_sent s + n) (y_pos s) (y_ends s) true (y_rd s))
| YS_process s st' :
    y_open s = true -> rd_process rd (y_rd s) (y_in ws s) st' ->
    YStep ws rd s YProcess (YS (y_sent s) (y_pos s) (y_ends s) true st')
| YS_commit s m t b rest st' :
    y_open s = true -> rd_commit rd (y_rd s) (y_in ws s) m t b rest st' ->
    YStep ws rd s (YCommit m t b)
      (YS (y_sent s) (y_sent s - length rest) (y_ends s ++ [y_sent s - length rest]) true st')
| YS_close s :
    YStep ws rd s YClose (YS (y_sent s) (y_pos s) (y_ends s) false (y_rd s)).

Definition YInit (s0 : St) (s : yst) : Prop := s = YS 0 0 [] true s0.
Definition YReach (ws : list bytes) (rd : reader) (s0 : St) : yst -> Prop :=
  Reach yst YEv (YInit s0) (YStep ws rd).

Definition YInv (ws : list bytes) (s : yst) : Prop :=
  y_ends s = firstn (length (y_ends s)) (xc ws) /\
  y_pos s = xlen (length (y_ends s)) ws /\
  length (y_ends s) <= length ws /\
  y_pos s <= y_sent s /\ y_sent s <= length (xs ws).

(** HS54: only a commit changes the read messages. *)
Lemma y_ends_only_commit ws rd s e s' :
  YStep ws rd s e s' -> y_ends s' <> y_ends s -> exists m t b, e = YCommit m t b.
Proof.
  intros Hstep Hne. destruct Hstep as [s n|s st'|s m t b rest st'|s];
    cbn [y_ends] in Hne;
    [exfalso; exact (Hne eq_refl)|exfalso; exact (Hne eq_refl)
    |exists m, t, b; reflexivity|exfalso; exact (Hne eq_refl)].
Qed.

(** HS54, HS-F26: and a commit adds exactly one read message. *)
Lemma y_commit_ends ws rd s m t b s' :
  YStep ws rd s (YCommit m t b) s' ->
  exists e, y_ends s' = y_ends s ++ [e] /\ length (y_ends s') = S (length (y_ends s)).
Proof.
  intros Hstep. inversion Hstep; subst.
  eexists. split; [reflexivity|]. cbn [y_ends]. rewrite length_app. cbn [length]. lia.
Qed.

(** ** HS59: the boundary invariant, from [CommitsComplete] alone *)
Lemma y_inv_step ws rd (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> CommitsComplete P rd ->
  forall s e s', YInv ws s -> YStep ws rd s e s' -> YInv ws s'.
Proof.
  intros HPf HPne Hws Hcc s e s' (Ee & Ep & Lk & Lps & Ls) Hstep.
  destruct Hstep as [s n Ho Hn|s st' Ho Hpr|s m t b rest st' Ho Hco|s].
  - repeat split; cbn [y_sent y_pos y_ends]; [exact Ee|exact Ep|exact Lk|lia|lia].
  - repeat split; cbn [y_sent y_pos y_ends]; [exact Ee|exact Ep|exact Lk|lia|lia].
  - (* commit *)
    assert (Ein : y_in ws s
                  = firstn (y_sent s - y_pos s) (xs (skipn (length (y_ends s)) ws))).
    { unfold y_in. rewrite skipn_firstn_comm, Ep, xs_skip_firstn. reflexivity. }
    assert (Lu : length (y_in ws s) = y_sent s - y_pos s).
    { unfold y_in. rewrite length_skipn, length_firstn, Nat.min_l by exact Ls. reflexivity. }
    destruct (Hcc (y_rd s) (y_in ws s) m t b rest st'
                (eq_ind_r (Arrival P) (arrival_state ws (length (y_ends s)) _ P Hws) Ein) Hco)
      as (x & Hx & Eu).
    assert (Lw : length (y_ends s) < length ws).
    { destruct (Nat.lt_ge_cases (length (y_ends s)) (length ws)) as [L|L]; [exact L|exfalso].
      assert (Ek : length (y_ends s) = length ws) by lia.
      rewrite Ein, Ek, skipn_all in Eu.
      replace (xs (@nil bytes)) with (@nil byte) in Eu by reflexivity.
      rewrite firstn_nil in Eu.
      destruct x as [|c x]; [exact (Nat.lt_irrefl 0 (HPne [] Hx))|discriminate Eu]. }
    assert (Ex : x = nth (length (y_ends s)) ws []).
    { apply (commit_at_message P ws (length (y_ends s)) x rest
               (skipn (y_sent s - y_pos s) (xs (skipn (length (y_ends s)) ws))) HPf Hws Lw);
        [|exact Hx].
      rewrite app_assoc, <- Eu, Ein. apply firstn_skipn. }
    assert (Lx : length (y_in ws s) = length x + length rest)
      by (rewrite Eu, length_app; reflexivity).
    assert (Epos : y_sent s - length rest = y_pos s + length (nth (length (y_ends s)) ws [])).
    { rewrite <- Ex. rewrite Lu in Lx. lia. }
    repeat split; cbn [y_sent y_pos y_ends].
    + rewrite length_app; cbn [length]; rewrite Epos, Nat.add_1_r.
      rewrite (firstn_S_snoc (xc ws) (length (y_ends s)) 0)
        by (rewrite xc_length; exact Lw).
      rewrite (xc_nth ws (length (y_ends s)) Lw),
              (xlen_S (length (y_ends s)) ws Lw), <- Ep, <- Ee.
      reflexivity.
    + rewrite length_app; cbn [length]; rewrite Nat.add_1_r.
      rewrite (xlen_S (length (y_ends s)) ws Lw), <- Ep. exact Epos.
    + rewrite length_app; cbn [length]; lia.
    + lia.
    + exact Ls.
  - repeat split; cbn [y_sent y_pos y_ends]; [exact Ee|exact Ep|exact Lk|lia|lia].
Qed.

Theorem y_boundary ws rd (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> CommitsComplete P rd ->
  forall s, YReach ws rd s0 s -> YInv ws s.
Proof.
  intros HPf HPne Hws Hcc. apply (ind_invariant yst YEv (YInit s0) (YStep ws rd)).
  split.
  - intros s ->. repeat split; cbn; lia.
  - intros s e s' H Hst. exact (y_inv_step ws rd P HPf HPne Hws Hcc s e s' H Hst).
Qed.
End Life.

Arguments RD {St}.
Arguments rd_process {St}.
Arguments rd_commit {St}.
Arguments CommitsComplete {St}.
Arguments YS {St}.
Arguments y_sent {St}.
Arguments y_pos {St}.
Arguments y_ends {St}.
Arguments y_open {St}.
Arguments y_rd {St}.
Arguments y_in {St}.
Arguments YStep {St}.
Arguments YInit {St}.
Arguments YReach {St}.
Arguments YInv {St}.
Arguments y_ends_only_commit {St}.
Arguments y_inv_step {St}.
Arguments y_boundary {St}.

(** ** HS53: write-message identity and write completion

    The write messages of the observation are the first [xfull ws n]
    messages.  These two lemmas pin that number down: the bytes of those
    messages have all been written, and one more message has not. *)
Lemma xlen_xfull ws n : xlen (xfull ws n) ws <= n.
Proof.
  revert n. induction ws as [|w ws IH]; intros n; cbn [xfull]; [unfold xlen; cbn [firstn xs flat_map length]; lia|].
  destruct (Nat.leb_spec (length w) n) as [Hle|Hlt].
  - assert (E : xlen (S (xfull ws (n - length w))) (w :: ws)
                = length w + xlen (xfull ws (n - length w)) ws).
    { unfold xlen. cbn [firstn]. rewrite xs_cons, length_app. reflexivity. }
    rewrite E. specialize (IH (n - length w)). lia.
  - unfold xlen. cbn [firstn xs flat_map length]. lia.
Qed.

Lemma xfull_next ws n : xfull ws n < length ws -> n < xlen (S (xfull ws n)) ws.
Proof.
  revert n. induction ws as [|w ws IH]; intros n L; cbn [xfull] in *; [cbn [length] in L; lia|].
  destruct (Nat.leb_spec (length w) n) as [Hle|Hlt].
  - assert (E : xlen (S (S (xfull ws (n - length w)))) (w :: ws)
                = length w + xlen (S (xfull ws (n - length w))) ws).
    { unfold xlen. cbn [firstn]. rewrite xs_cons, length_app. reflexivity. }
    rewrite E. cbn [length] in L. specialize (IH (n - length w) ltac:(lia)). lia.
  - assert (E : xlen 1 (w :: ws) = length w).
    { unfold xlen. cbn [firstn]. rewrite xs_cons.
      replace (xs (@nil bytes)) with (@nil byte) by reflexivity.
      rewrite app_nil_r. reflexivity. }
    rewrite E. exact Hlt.
Qed.

Theorem xfull_spec ws n k :
  k <= length ws -> xlen k ws <= n -> (k = length ws \/ n < xlen (S k) ws) ->
  xfull ws n = k.
Proof.
  intros Lk Hle Hnext.
  pose proof (xfull_ge ws k n Hle Lk) as Lge.
  pose proof (xfull_le ws n) as Lle.
  destruct (Nat.eq_dec (xfull ws n) k) as [E|Ne]; [exact E|exfalso].
  assert (Lw : k < xfull ws n) by lia.
  destruct Hnext as [Ek|Hn]; [lia|].
  assert (Hmono : xlen (S k) ws <= xlen (xfull ws n) ws).
  { unfold xlen.
    assert (E2 : firstn (xfull ws n) ws = firstn (S k) ws ++ skipn (S k) (firstn (xfull ws n) ws)).
    { rewrite <- (firstn_skipn (S k) (firstn (xfull ws n) ws)) at 1.
      rewrite firstn_firstn, Nat.min_l by lia. reflexivity. }
    rewrite E2, xs_app, length_app. lia. }
  pose proof (xlen_xfull ws n). lia.
Qed.

(** ** HS54, HS59: the observation map and NO on H1-v6

    Read messages come from commits ([y_ends_only_commit]); write messages
    from completed writes ([xfull_spec]).  Same SD 1.0 carrier as HS-I to
    HS-III-A, unchanged. *)
Definition ypi {St} (ws : list bytes) (s : yst St) : hop nat :=
  Hop (h1_w (firstn (xfull ws (y_sent s)) (xc ws))) (h1_r (y_ends s) (y_ends s)).

Theorem ypi_boundary {St} ws rd (P : bytes -> Prop) (s0 : St) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> CommitsComplete P rd ->
  forall s, YReach ws rd s0 s -> HopSI (ypi ws s) /\ Exclusive (hr (ypi ws s)).
Proof.
  intros HPf HPne Hws Hcc s HR.
  destruct (y_boundary ws rd P s0 HPf HPne Hws Hcc s HR) as (Ee & Ep & Lk & Lps & Ls).
  assert (Hne' : Forall (fun w : bytes => 0 < length w) ws)
    by (apply (Forall_impl _ HPne Hws)).
  assert (Lkf : length (y_ends s) <= xfull ws (y_sent s))
    by (apply xfull_ge; [rewrite <- Ep; exact Lps|exact Lk]).
  pose proof (xfull_le ws (y_sent s)) as Lf.
  unfold ypi. rewrite Ee.
  replace (firstn (length (y_ends s)) (xc ws))
    with (firstn (length (y_ends s)) (firstn (xfull ws (y_sent s)) (xc ws)))
    by (rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  apply hop_firstn_boundary.
  - apply incr_firstn, xc_incr, Hne'.
  - rewrite length_firstn, xc_length. lia.
Qed.

Section Chain.
Variable St : Type.

Record yexec := YE {
  ye_n : nat;
  ye_ws : nat -> list bytes;
  ye_rd : nat -> reader St;
  ye_s0 : nat -> St;
  ye_st : nat -> yst St }.

Definition YCompliant (P : bytes -> Prop) (t : yexec) : Prop :=
  forall k, k <= ye_n t ->
    Forall P (ye_ws t k) /\ CommitsComplete P (ye_rd t k) /\
    YReach (ye_ws t k) (ye_rd t k) (ye_s0 t k) (ye_st t k).

Definition yobs (t : yexec) : forall k, hop nat := fun k => ypi (ye_ws t k) (ye_st t k).

Theorem hs_life_reduction (P : bytes -> Prop) :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  HSNo (YCompliant P) ye_n yobs.
Proof.
  intros HPf HPne. apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & Hcc & HR).
  exact (ypi_boundary (ye_ws t k) (ye_rd t k) P (ye_s0 t k) HPf HPne Hws Hcc (ye_st t k) HR).
Qed.

Definition H1v6 : yexec -> Prop := YCompliant SpecSends.

Theorem hs_h1v6_no : HSNo H1v6 ye_n yobs.
Proof. apply hs_life_reduction; [exact spec_sends_frames|exact spec_sends_nonempty]. Qed.

Corollary hs_h1v6_not_yes : ~ HSYes H1v6 ye_n yobs.
Proof. apply hs_no_iff. exact hs_h1v6_no. Qed.
End Chain.

Arguments YE {St}.
Arguments ye_n {St}.
Arguments ye_ws {St}.
Arguments ye_rd {St}.
Arguments ye_s0 {St}.
Arguments ye_st {St}.
Arguments YCompliant {St}.
Arguments yobs {St}.
Arguments H1v6 {St}.

(** ** HS57: what the boundary argument actually needs

    [HSExec.PrefixStable] fixes the whole accept - method, target, body and
    remainder - under later bytes.  The boundary argument reads only the
    remainder, so this weaker condition is enough. *)
Definition RestStable (be : backend) : Prop :=
  forall x y m t b r, be x = Some (m, t, b, r) ->
    exists m' t' b', be (x ++ y) = Some (m', t', b', r ++ y).

Lemma prefix_rest_stable be : PrefixStable be -> RestStable be.
Proof. intros H x y m t b r He. exists m, t, b. exact (H x y m t b r He). Qed.

Lemma be_spec_rest_stable q : RestStable (be_spec q).
Proof. apply prefix_rest_stable, be_spec_prefix_stable. Qed.

(** The weakening is strict: this recipient keeps its remainders stable and
    changes the request it reports. *)
Definition be_wobbly : backend := fun x =>
  match be_spec lenient_req x with
  | Some (m, t, b, r) => Some (if length x =? length msg_get then [] else m, t, b, r)
  | None => None
  end.

Lemma be_wobbly_rest_stable : RestStable be_wobbly.
Proof.
  intros x y m t b r He. unfold be_wobbly in *.
  destruct (be_spec lenient_req x) as [[[[m0 t0] b0] r0]|] eqn:E; [|discriminate He].
  injection He as _ <- <- <-.
  rewrite (be_spec_prefix_stable lenient_req x y m0 t0 b0 r0 E).
  eexists. eexists. eexists. reflexivity.
Qed.

Lemma be_wobbly_not_prefix_stable : ~ PrefixStable be_wobbly.
Proof.
  intros Hst.
  destruct (be_wobbly msg_get) as [[[[m0 t0] b0] r0]|] eqn:E.
  - pose proof (Hst msg_get [x41] m0 t0 b0 r0 E) as H.
    revert E H. vm_compute. intros E H. injection E as <- <- <- <-. discriminate H.
  - revert E. vm_compute. discriminate.
Qed.

(** ** HS56: the stateless recipients of HS-I to HS-III-A are a special case *)
Definition fun_reader (be : backend) : reader unit :=
  RD (fun _ _ _ => False) (fun _ u m t b rest _ => be u = Some (m, t, b, rest)).

(** HS57, HS58: the HS-III-A conditions give the RFC-shaped one.  Stated
    for any recipient, of any state type, whose commits are those of a
    backend - so a recipient that keeps state alongside the parse is
    covered too ([rd_count] below). *)
Lemma commits_complete_of_backend {St} (P : bytes -> Prop) be (rd : reader St) :
  (forall st u m t b rest st', rd_commit rd st u m t b rest st' -> be u = Some (m, t, b, rest)) ->
  (forall x, P x -> 0 < length x) -> BoundaryOn P be -> RestStable be ->
  CommitsComplete P rd.
Proof.
  intros Hbe HPne [Hnil Hbd] Hrs st u m t b rest st' (ws & n & Hws & Eu) Hco.
  pose proof (Hbe st u m t b rest st' Hco) as He.
  destruct ws as [|w ws'].
  - exfalso. subst u.
    replace (xs (@nil bytes)) with (@nil byte) in He by reflexivity.
    rewrite firstn_nil, Hnil in He. discriminate He.
  - assert (Hw : P w) by (inversion Hws; assumption).
    rewrite xs_cons in Eu.
    destruct (Nat.lt_ge_cases n (length w)) as [Hlt|Hge].
    + exfalso.
      assert (Eu2 : u = firstn n w).
      { rewrite Eu, firstn_app. replace (n - length w) with 0 by lia.
        cbn [firstn]. apply app_nil_r. }
      rewrite Eu2 in He.
      destruct (Hrs _ (skipn n w) _ _ _ _ He) as (m' & t' & b' & He2).
      rewrite firstn_skipn in He2.
      assert (He3 : be (w ++ []) = Some (m', t', b', rest ++ skipn n w))
        by (rewrite app_nil_r; exact He2).
      pose proof (Hbd w [] m' t' b' _ Hw He3) as Er.
      apply app_eq_nil in Er as (_ & Er).
      pose proof (length_skipn n w) as Lsk. rewrite Er in Lsk. cbn [length] in Lsk. lia.
    + exists w. split; [exact Hw|].
      assert (Eu2 : u = w ++ firstn (n - length w) (xs ws'))
        by (rewrite Eu, firstn_app, firstn_all2 by lia; reflexivity).
      rewrite Eu2 in He. rewrite Eu2.
      rewrite (Hbd w _ m t b rest Hw He). reflexivity.
Qed.

Corollary reader_commits_complete (P : bytes -> Prop) be :
  (forall x, P x -> 0 < length x) -> BoundaryOn P be -> RestStable be ->
  CommitsComplete P (fun_reader be).
Proof.
  intros HPne Hbd Hrs.
  exact (commits_complete_of_backend P be (fun_reader be)
           (fun st u m t b rest st' H => H) HPne Hbd Hrs).
Qed.

Corollary be_spec_commits_complete q :
  ws_colon q = false -> CommitsComplete SpecSends (fun_reader (be_spec q)).
Proof.
  intros Hw.
  apply (reader_commits_complete SpecSends (be_spec q) spec_sends_nonempty);
    [exact (proj1 (be_spec_xreader q Hw))|exact (be_spec_rest_stable q)].
Qed.

(** HS-F24: the converse, restricted.  [CommitsComplete] does *not* imply
    [HSRecv.BoundaryOn] as stated - the two quantify over different inputs
    ([BoundaryOn] over every suffix, this one over arrivals only) and over
    different recipient shapes.  On the inputs both speak about, and for a
    function recipient, it does give the boundary property. *)
Lemma commits_complete_boundary_on_arrivals (P : bytes -> Prop) be :
  (forall x, P x -> SpecFrames x) -> CommitsComplete P (fun_reader be) ->
  forall x y m t b rest, P x -> Arrival P (x ++ y) ->
    be (x ++ y) = Some (m, t, b, rest) -> rest = y.
Proof.
  intros HPf Hcc x y m t b rest Hx HA He.
  destruct (Hcc tt (x ++ y) m t b rest tt HA He) as (x' & Hx' & Ex).
  pose proof (complete_prefix_eq x y x' rest (HPf x Hx) (HPf x' Hx') Ex) as E.
  subst x'. symmetry. exact (app_inv_head x y rest Ex).
Qed.

(** A genuinely stateful recipient in the class: it keeps a counter beside
    the parse, and processes without consuming. *)
Definition rd_count (be : backend) : reader nat :=
  RD (fun n _ n' => n' = n)
     (fun n u m t b rest n' => be u = Some (m, t, b, rest) /\ n' = S n).

Corollary rd_count_complete q :
  ws_colon q = false -> CommitsComplete SpecSends (rd_count (be_spec q)).
Proof.
  intros Hw.
  apply (commits_complete_of_backend SpecSends (be_spec q) (rd_count (be_spec q))
           (fun st u m t b rest st' H => proj1 H) spec_sends_nonempty);
    [exact (proj1 (be_spec_xreader q Hw))|exact (be_spec_rest_stable q)].
Qed.

(** The obligation is strictly weaker than the HS-III-A one: this recipient
    satisfies it and is outside [HSExec.XReader]. *)
Lemma be_wobbly_boundary : BoundaryOn SpecSends be_wobbly.
Proof.
  split.
  - unfold be_wobbly, be_spec. rewrite spec_nil. reflexivity.
  - intros x y m t b rest Hx He. unfold be_wobbly in He.
    destruct (be_spec lenient_req (x ++ y)) as [[[[m0 t0] b0] r0]|] eqn:E; [|discriminate He].
    injection He as _ _ _ <-.
    exact (proj2 (proj1 (be_spec_xreader lenient_req eq_refl)) x y m0 t0 b0 r0 Hx E).
Qed.

Theorem h1v6_strictly_wider :
  CommitsComplete SpecSends (fun_reader be_wobbly) /\ ~ XReader SpecSends be_wobbly.
Proof.
  split.
  - apply (reader_commits_complete SpecSends be_wobbly spec_sends_nonempty);
      [exact be_wobbly_boundary|exact be_wobbly_rest_stable].
  - intros [_ Hst]. exact (be_wobbly_not_prefix_stable Hst).
Qed.

(** Every H1-v5 execution is an H1-v6 execution with the same observation. *)
Definition y_of_x (s : xst) : yst unit := YS (x_sent s) (x_pos s) (x_ends s) (x_open s) tt.

Lemma x_to_y ws be s : XReach ws be s -> YReach ws (fun_reader be) tt (y_of_x s).
Proof.
  intros HR. induction HR as [s Hi|s e s' HR IH Hst].
  - apply RInit. unfold XInit in Hi. subst s. reflexivity.
  - destruct Hst as [s n Ho Hn|s m t b rest Ho He|s].
    + eapply RNext; [exact IH|].
      exact (YS_write unit ws (fun_reader be) (y_of_x s) n Ho Hn).
    + eapply RNext; [exact IH|].
      exact (YS_commit unit ws (fun_reader be) (y_of_x s) m t b rest tt Ho He).
    + eapply RNext; [exact IH|].
      exact (YS_close unit ws (fun_reader be) (y_of_x s)).
Qed.

Theorem x_in_h1v6 (t : xexec) : HSExec.H1v5 t ->
  exists t' : yexec unit,
    H1v6 t' /\ ye_n t' = xe_n t /\ forall k, yobs t' k = xobs t k.
Proof.
  intros C.
  exists (YE (xe_n t) (xe_ws t) (fun k => fun_reader (xe_be t k)) (fun _ => tt)
             (fun k => y_of_x (xe_st t k))).
  split; [|split; [reflexivity|intros k; reflexivity]].
  intros k Lk. destruct (C k Lk) as (Hws & Hr & HR).
  split; [exact Hws|]. split.
  - exact (reader_commits_complete SpecSends (xe_be t k) spec_sends_nonempty
             (proj1 Hr) (prefix_rest_stable _ (proj2 Hr))).
  - exact (x_to_y (xe_ws t k) (xe_be t k) (xe_st t k) HR).
Qed.

(** ** HS55: faithfulness on intermediate and completed states

    Three checks.  First, a half-written message is not a violation: with
    the formalisation's own recipient, the state after writing three bytes
    of the first request is reachable and its observation is sound - an
    execution in progress is not reported as smuggling. *)
Theorem y_partial_write_safe :
  YReach ws1 (fun_reader (be_spec lenient_req)) tt (YS 3 0 [] true tt) /\
  HopSI (ypi ws1 (YS 3 0 [] true tt)) /\
  Exclusive (hr (ypi ws1 (YS 3 0 [] true tt))).
Proof.
  assert (HR : YReach ws1 (fun_reader (be_spec lenient_req)) tt (YS 3 0 [] true tt)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (YS_write unit ws1 (fun_reader (be_spec lenient_req)) (YS 0 0 [] true tt) 3
             eq_refl ltac:(cbn [y_sent]; vm_compute; lia)). }
  split; [exact HR|].
  exact (ypi_boundary ws1 (fun_reader (be_spec lenient_req)) SpecSends tt
           spec_sends_frames spec_sends_nonempty ws1_sends
           (be_spec_commits_complete lenient_req eq_refl) _ HR).
Qed.

(** Second, a commit before the message is complete is a violation, and the
    recipient that does it breaks the obligation.  [rd_eager] commits as
    soon as three bytes have arrived, consuming them all. *)
Definition rd_eager : reader unit :=
  RD (fun _ _ _ => False) (fun _ u _ _ _ rest _ => length u = 3 /\ rest = []).

Lemma rd_eager_not_complete : ~ CommitsComplete SpecSends rd_eager.
Proof.
  intros Hcc.
  assert (HA : Arrival SpecSends (firstn 3 (xs ws1)))
    by (exact (arrival_state ws1 0 3 SpecSends ws1_sends)).
  assert (Hco : rd_commit rd_eager tt (firstn 3 (xs ws1)) [] [] [] [] tt)
    by (cbn [rd_commit rd_eager]; split; [vm_compute; reflexivity|reflexivity]).
  destruct (Hcc tt (firstn 3 (xs ws1)) [] [] [] [] tt HA Hco) as (x & Hx & Ex).
  rewrite app_nil_r in Ex.
  pose proof (spec_sends_len x Hx) as L. rewrite <- Ex in L. revert L. vm_compute. lia.
Qed.

Definition s_eager_y : yst unit := YS 3 3 [3] true tt.

Lemma s_eager_y_reach : YReach ws1 rd_eager tt s_eager_y.
Proof.
  assert (R1 : YReach ws1 rd_eager tt (YS 3 0 [] true tt)).
  { eapply RNext; [apply RInit; reflexivity|].
    exact (YS_write unit ws1 rd_eager (YS 0 0 [] true tt) 3
             eq_refl ltac:(cbn [y_sent]; vm_compute; lia)). }
  eapply RNext; [exact R1|].
  assert (E : s_eager_y = YS 3 (3 - length (@nil byte)) ([] ++ [3 - length (@nil byte)]) true tt)
    by reflexivity.
  rewrite E.
  apply (YS_commit unit ws1 rd_eager (YS 3 0 [] true tt) [] [] [] [] tt); [reflexivity|].
  cbn [rd_commit rd_eager y_in y_sent y_pos]. split; [|reflexivity].
  replace (skipn 0 (firstn 3 (xs ws1))) with (firstn 3 (xs ws1)) by reflexivity.
  vm_compute. reflexivity.
Qed.

Theorem ypi_can_violate :
  Forall SpecSends ws1 /\ YReach ws1 rd_eager tt s_eager_y /\
  ~ HopSI (ypi ws1 s_eager_y) /\ ~ CommitsComplete SpecSends rd_eager.
Proof.
  split; [exact ws1_sends|]. split; [exact s_eager_y_reach|].
  split; [|exact rd_eager_not_complete].
  unfold ypi, s_eager_y. cbn [y_sent y_ends].
  replace (firstn (xfull ws1 3) (xc ws1)) with (@nil nat) by (vm_compute; reflexivity).
  unfold HopSI. cbn [hw hr]. unfold h1_r, h1_w. cbn [length List.seq map].
  intros HSI. destruct (HSI (RM (ms [3] 0) (iv (ms [3] 0) (nth 0 [3] 0))) (or_introl eq_refl))
    as (w & Hw & _). exact Hw.
Qed.

(** ** HS59: H1-v6 is not empty

    The H1-v5 witness of HS-III-A transports along [x_in_h1v6]: two hops,
    each with a Content-Length request and a chunked request, read by
    [be_spec lenient_req] seen as a stateful recipient. *)
Theorem hs_h1v6_nonvacuous :
  exists t : yexec unit,
    H1v6 t /\ (forall k, k <= ye_n t -> length (hr (yobs t k)) = 2) /\
    ~ ChainSmuggling (yobs t) (ye_n t).
Proof.
  destruct hs_h1v5_nonvacuous as (C5 & L5 & _).
  destruct (x_in_h1v6 t_v5 C5) as (t & C6 & En & Eo).
  exists t. split; [exact C6|]. split.
  - intros k Lk. rewrite Eo. apply L5. rewrite <- En. exact Lk.
  - exact (hs_h1v6_no unit t C6).
Qed.
