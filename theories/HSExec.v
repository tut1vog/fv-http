(** * HS41-HS50 (file HSExec): HTTP/1.1 as an execution, not as a stream of
    complete messages

    HS-I to HS-II asked: when every message on the connection is complete
    and compliant, do the hops agree on the request boundaries?  The answer
    is NO to smuggling ([HSSpec.hs_h1v3_no], [HSRecv.hs_h1v4_no]), but the
    recipient there runs on bytes that are all already there: the model has
    no notion of time, of a write arriving in pieces, or of a connection
    being closed.  This file puts those in.

    - [XStep] (HS43): a labelled transition system for one connection.  The
      sender has a list of messages to write; a write step appends any
      number of bytes of that stream (so a message may arrive in as many
      pieces as the network likes, RFC 9112 §2.1 puts no bound on it), a
      read step is one accept of the recipient on *what has arrived so
      far*, and a close step ends the connection for both sides (RFC 9112
      §9.6: after a close no further request is sent on it).  The states
      and the reachability predicate are [INVCore]'s (INV-I), so the
      invariant below is proved by its [ind_invariant] and not by a new
      induction scheme.
    - [XReader] (HS48): what the recipient has to satisfy.  Two things, and
      each is classified in docs/hs-iii-a-v1.md: [HSRecv.BoundaryOn] (the
      HS-II obligation: on the domain's streams every accept stops at the
      end of the message) and [PrefixStable] (an accept does not change
      when more bytes arrive after it).  The second is the *sufficient*
      condition this proof uses; how it relates to the RFC's own
      obligations on message completeness (RFC 9110 6.1), incremental
      processing and connection management (RFC 9112 9.3) is not
      established here (HS-O10), and it is not proved necessary for a
      recipient to be safe.  For the recipients of the formalisation it is
      a theorem ([be_spec_prefix_stable], from
      [Prefix.spec_prefix_accept]).
    - [x_boundary] (HS47): at every reachable state the bytes the recipient
      has consumed are exactly the first [k] messages of the sender, for
      some [k] - no accept ever ends inside a message, and none ever spans
      two.  This is the execution-level form of HS-II's boundary
      correctness, and it needs the dynamic hypotheses: a premature accept
      (on a message that has only partly arrived) is ruled out by
      [PrefixStable] together with the HS-II obligation.
    - [xpi] (HS44, HS45): the observation map from a state to the SD 1.0
      carrier: the write messages are the sender's *completely written*
      messages, the read messages are the recipient's accepts.  A
      half-written message contributes no write message, so a recipient
      that accepts half of one is visible as a boundary violation
      ([xpi_can_violate]): the map does not presuppose the answer.
    - [hs_h1v5_no] (HS49): NO on the execution domain H1-v5.  Non-vacuous
      with the formalisation's own recipient ([hs_h1v5_nonvacuous]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore INVCore HSDomain HSMain HSSend HSSpec HSRecv.
Import ListNotations.

(** ** The message stream and its boundaries *)

Definition xs (ws : list bytes) : bytes := flat_map (fun x : bytes => x) ws.

Lemma xs_cons w ws : xs (w :: ws) = w ++ xs ws.
Proof. reflexivity. Qed.

Lemma xs_app ws vs : xs (ws ++ vs) = xs ws ++ xs vs.
Proof. unfold xs. apply flat_map_app. Qed.

(** The number of bytes of the first [k] messages. *)
Definition xlen (k : nat) (ws : list bytes) : nat := length (xs (firstn k ws)).

(** The ends of the messages, as offsets on the connection. *)
Definition xc (ws : list bytes) : list nat := map (fun i => xlen (S i) ws) (List.seq 0 (length ws)).

Lemma firstn_S_snoc {A} (l : list A) k (d : A) :
  k < length l -> firstn (S k) l = firstn k l ++ [nth k l d].
Proof.
  revert k. induction l as [|a l IH]; intros [|k] L; cbn [length] in L; try lia.
  - reflexivity.
  - cbn [firstn nth app]. f_equal. apply IH. lia.
Qed.

Lemma xlen_S k ws : k < length ws -> xlen (S k) ws = xlen k ws + length (nth k ws []).
Proof.
  intros L. unfold xlen. rewrite (firstn_S_snoc ws k []) by exact L.
  rewrite xs_app, length_app. cbn [xs flat_map app]. rewrite app_nil_r. reflexivity.
Qed.

Lemma xc_length ws : length (xc ws) = length ws.
Proof. unfold xc. rewrite length_map, List.length_seq. reflexivity. Qed.

Lemma xc_nth ws i : i < length ws -> nth i (xc ws) 0 = xlen (S i) ws.
Proof.
  intros L. unfold xc.
  rewrite (nth_indep _ 0 (xlen 1 ws)) by (rewrite length_map, List.length_seq; exact L).
  change (xlen 1 ws) with ((fun i => xlen (S i) ws) 0).
  rewrite map_nth, List.seq_nth by exact L. reflexivity.
Qed.

Lemma xc_prev ws k : k <= length ws -> prev (xc ws) k = xlen k ws.
Proof.
  intros L. destruct k as [|k]; [reflexivity|]. cbn [prev]. apply xc_nth. lia.
Qed.

Lemma xc_incr ws : Forall (fun w : bytes => 0 < length w) ws -> Incr (xc ws).
Proof.
  intros Hne j Lj. rewrite xc_length in Lj.
  rewrite xc_prev by lia. rewrite xc_nth by lia. rewrite xlen_S by lia.
  assert (0 < length (nth j ws [])) by (apply (proj1 (Forall_forall _ ws) Hne); apply nth_In; lia).
  lia.
Qed.

(** The bytes of the first [k] messages are a prefix of the stream. *)
Lemma xs_skip_firstn ws k : skipn (xlen k ws) (xs ws) = xs (skipn k ws).
Proof.
  unfold xlen.
  assert (E : xs ws = xs (firstn k ws) ++ xs (skipn k ws))
    by (rewrite <- xs_app, firstn_skipn; reflexivity).
  rewrite E at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** The number of messages that are completely written after [n] bytes. *)
Fixpoint xfull (ws : list bytes) (n : nat) : nat :=
  match ws with
  | [] => 0
  | w :: r => if length w <=? n then S (xfull r (n - length w)) else 0
  end.

Lemma xfull_le ws n : xfull ws n <= length ws.
Proof. revert n. induction ws as [|w ws IH]; intros n; cbn; [lia|]. destruct (length w <=? n); [|lia]. specialize (IH (n - length w)). lia. Qed.

Lemma xfull_ge ws k n : xlen k ws <= n -> k <= length ws -> k <= xfull ws n.
Proof.
  revert k n. induction ws as [|w ws IH]; intros [|k] n H L; cbn [xfull]; try lia.
  - cbn [length] in L. lia.
  - cbn [length] in L.
    assert (E : xlen (S k) (w :: ws) = length w + xlen k ws).
    { unfold xlen. cbn [firstn]. rewrite xs_cons, length_app. reflexivity. }
    rewrite E in H. destruct (Nat.leb_spec (length w) n); [|lia].
    apply le_n_S. apply IH; lia.
Qed.

(** ** HS48: the recipient's obligations in an execution

    [PrefixStable]: once the recipient has taken a request from what has
    arrived, bytes that arrive later do not change that decision.  This is
    the condition the proofs below use; whether (and how much of) it
    follows from the RFC's obligations on message completeness and
    incremental processing is open (HS-O10, docs/hs-iii-a-v1.md 2).  For
    the recipients of the formalisation it is a theorem
    ([Prefix.spec_prefix_accept]).  The read step [XS_read] also merges
    several events the RFC keeps apart - processing what has arrived,
    completing a message by its framing, and committing a request that SD
    1.0 then observes - so the condition is stated on that merged step,
    which is itself a modelling choice (HS-III-B). *)
Definition PrefixStable (be : backend) : Prop :=
  forall x y m t b r, be x = Some (m, t, b, r) -> be (x ++ y) = Some (m, t, b, r ++ y).

Lemma be_spec_prefix_stable q : PrefixStable (be_spec q).
Proof.
  intros x y m t b r He. unfold be_spec in *.
  destruct (spec q x) as [rq rest c|st|] eqn:E; [|discriminate He|discriminate He].
  injection He as <- <- <- <-. rewrite (spec_prefix_accept q x y rq rest c E). reflexivity.
Qed.

Definition XReader (P : bytes -> Prop) (be : backend) : Prop :=
  BoundaryOn P be /\ PrefixStable be.

(** ** HS43: one connection as a labelled transition system

    The state: how many bytes of the sender's stream have been written,
    how many have been consumed, where each accept ended, and whether the
    connection is open. *)
Record xst := XS { x_sent : nat; x_pos : nat; x_ends : list nat; x_open : bool }.

Inductive XEv := XWrite (n : nat) | XRead (m t b : bytes) | XClose.

(** What the recipient can see: the bytes that have arrived and are not
    consumed yet. *)
Definition x_in (ws : list bytes) (s : xst) : bytes := skipn (x_pos s) (firstn (x_sent s) (xs ws)).

Inductive XStep (ws : list bytes) (be : backend) : xst -> XEv -> xst -> Prop :=
| XS_write s n :
    x_open s = true -> x_sent s + n <= length (xs ws) ->
    XStep ws be s (XWrite n) (XS (x_sent s + n) (x_pos s) (x_ends s) true)
| XS_read s m t b rest :
    x_open s = true -> be (x_in ws s) = Some (m, t, b, rest) ->
    XStep ws be s (XRead m t b)
      (XS (x_sent s) (x_sent s - length rest) (x_ends s ++ [x_sent s - length rest]) true)
| XS_close s :
    XStep ws be s XClose (XS (x_sent s) (x_pos s) (x_ends s) false).

Definition XInit (s : xst) : Prop := s = XS 0 0 [] true.

Definition XReach (ws : list bytes) (be : backend) : xst -> Prop :=
  Reach xst XEv XInit (XStep ws be).

(** ** HS47: the consumed bytes are always whole messages *)

Definition XInv (ws : list bytes) (s : xst) : Prop :=
  x_ends s = firstn (length (x_ends s)) (xc ws) /\
  x_pos s = xlen (length (x_ends s)) ws /\
  length (x_ends s) <= length ws /\
  x_pos s <= x_sent s /\ x_sent s <= length (xs ws).

Lemma x_inv_step ws be (P : bytes -> Prop) :
  Forall P ws -> XReader P be ->
  forall s e s', XInv ws s -> XStep ws be s e s' -> XInv ws s'.
Proof.
  intros Hws [[Hnil Hbd] Hst] s e s' (Ee & Ep & Lk & Lps & Ls) Hstep.
  destruct Hstep as [s n Ho Hn|s m t b rest Ho He|s].
  - repeat split; cbn [x_sent x_pos x_ends]; [exact Ee|exact Ep|exact Lk|lia|lia].
  - (* read *)
    assert (Ein : x_in ws s
                  = firstn (x_sent s - x_pos s) (xs (skipn (length (x_ends s)) ws))).
    { unfold x_in. rewrite skipn_firstn_comm, Ep, xs_skip_firstn. reflexivity. }
    destruct (Nat.lt_ge_cases (length (x_ends s)) (length ws)) as [Lw|Lw]; cycle 1.
    + (* nothing left to read: the input is empty *)
      exfalso. assert (Ek : length (x_ends s) = length ws) by lia.
      rewrite Ein, Ek, skipn_all in He.
      replace (xs (@nil bytes)) with (@nil byte) in He by reflexivity.
      rewrite firstn_nil, Hnil in He. discriminate He.
    + assert (Hwk : P (nth (length (x_ends s)) ws []))
        by (apply (proj1 (Forall_forall _ ws) Hws); apply nth_In; exact Lw).
      assert (Esk : xs (skipn (length (x_ends s)) ws)
                    = nth (length (x_ends s)) ws []
                      ++ xs (skipn (S (length (x_ends s))) ws))
        by (rewrite (skipn_nth_cons (length (x_ends s)) ws []) by exact Lw; reflexivity).
      assert (Elen : x_pos s + length (nth (length (x_ends s)) ws [])
                     + length (xs (skipn (S (length (x_ends s))) ws)) = length (xs ws)).
      { assert (E2 : xs ws = xs (firstn (length (x_ends s)) ws)
                             ++ xs (skipn (length (x_ends s)) ws))
          by (rewrite <- xs_app, firstn_skipn; reflexivity).
        rewrite E2, Esk, !length_app. unfold xlen in Ep. lia. }
      destruct (Nat.lt_ge_cases (x_sent s - x_pos s)
                                (length (nth (length (x_ends s)) ws []))) as [Hd|Hd].
      * (* the message has arrived only in part: no accept is possible *)
        exfalso.
        assert (Ep2 : x_in ws s
                      = firstn (x_sent s - x_pos s) (nth (length (x_ends s)) ws [])).
        { rewrite Ein, Esk, firstn_app.
          replace (x_sent s - x_pos s - length (nth (length (x_ends s)) ws [])) with 0 by lia.
          cbn [firstn]. rewrite app_nil_r. reflexivity. }
        rewrite Ep2 in He.
        pose proof (Hst _ (skipn (x_sent s - x_pos s) (nth (length (x_ends s)) ws []))
                        _ _ _ _ He) as Hw2.
        rewrite firstn_skipn in Hw2.
        assert (Hw3 : be (nth (length (x_ends s)) ws [] ++ [])
                      = Some (m, t, b, rest ++ skipn (x_sent s - x_pos s)
                                                     (nth (length (x_ends s)) ws [])))
          by (rewrite app_nil_r; exact Hw2).
        pose proof (Hbd _ [] m t b _ Hwk Hw3) as Er.
        apply app_eq_nil in Er as [_ Er].
        assert (Lsk : length (skipn (x_sent s - x_pos s) (nth (length (x_ends s)) ws []))
                      = length (nth (length (x_ends s)) ws []) - (x_sent s - x_pos s))
          by apply length_skipn.
        rewrite Er in Lsk. cbn [length] in Lsk. lia.
      * (* the message is there: the accept ends where it ends *)
        assert (Ein2 : x_in ws s
                       = nth (length (x_ends s)) ws []
                         ++ firstn (x_sent s - x_pos s
                                    - length (nth (length (x_ends s)) ws []))
                                   (xs (skipn (S (length (x_ends s))) ws))).
        { rewrite Ein, Esk, firstn_app, firstn_all2 by lia. reflexivity. }
        rewrite Ein2 in He.
        pose proof (Hbd _ _ m t b rest Hwk He) as Er.
        assert (Ly : length rest
                     = x_sent s - x_pos s - length (nth (length (x_ends s)) ws [])).
        { rewrite Er, length_firstn. lia. }
        assert (Epos : x_sent s - length rest
                       = x_pos s + length (nth (length (x_ends s)) ws []))
          by (rewrite Ly; lia).
        repeat split; cbn [x_sent x_pos x_ends].
        -- rewrite length_app; cbn [length]; rewrite Epos, Nat.add_1_r.
           rewrite (firstn_S_snoc (xc ws) (length (x_ends s)) 0)
             by (rewrite xc_length; exact Lw).
           rewrite (xc_nth ws (length (x_ends s)) Lw),
                   (xlen_S (length (x_ends s)) ws Lw), <- Ep, <- Ee.
           reflexivity.
        -- rewrite length_app; cbn [length]; rewrite Nat.add_1_r.
           rewrite (xlen_S (length (x_ends s)) ws Lw), <- Ep. exact Epos.
        -- rewrite length_app; cbn [length]; lia.
        -- rewrite Epos. lia.
        -- exact Ls.
  - repeat split; cbn [x_sent x_pos x_ends]; [exact Ee|exact Ep|exact Lk|lia|lia].
Qed.

Theorem x_boundary ws be (P : bytes -> Prop) :
  Forall P ws -> XReader P be -> forall s, XReach ws be s -> XInv ws s.
Proof.
  intros Hws Hr. apply (ind_invariant xst XEv XInit (XStep ws be)).
  split.
  - intros s ->. repeat split; cbn; lia.
  - intros s e s' H St. exact (x_inv_step ws be P Hws Hr s e s' H St).
Qed.

(** ** HS44: the observation map

    The write messages are the sender's messages that are *completely*
    written at this state; the read messages are the accepts.  A message
    that has only partly arrived is not a write message: a recipient that
    accepts part of it is therefore visible ([xpi_can_violate]). *)
Definition xpi (ws : list bytes) (s : xst) : hop nat :=
  Hop (h1_w (firstn (xfull ws (x_sent s)) (xc ws))) (h1_r (x_ends s) (x_ends s)).

(** The SD 1.0 carrier argument of HS-I, on a prefix of the write ends. *)
Lemma hop_firstn_boundary (cs : list nat) k :
  Incr cs -> k <= length cs ->
  HopSI (Hop (h1_w cs) (h1_r (firstn k cs) (firstn k cs))) /\
  Exclusive (hr (Hop (h1_w cs) (h1_r (firstn k cs) (firstn k cs)))).
Proof.
  intros Ic Lk.
  assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
  split.
  - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm.
    apply in_map_iff in Hm as (j & <- & Ij). apply in_seq in Ij. rewrite length_firstn in Ij.
    exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
    + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
    + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
      split; [reflexivity|]. intros u Hu. exact Hu.
  - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
    split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
    pose proof (Ie j Lj). lia.
Qed.

(** HS47, on the carrier: at every reachable state the hop has structural
    integrity and the reads are exclusive. *)
Theorem xpi_boundary ws be (P : bytes -> Prop) :
  (forall x, P x -> 0 < length x) -> Forall P ws -> XReader P be ->
  forall s, XReach ws be s -> HopSI (xpi ws s) /\ Exclusive (hr (xpi ws s)).
Proof.
  intros Hne Hws Hr s HR.
  destruct (x_boundary ws be P Hws Hr s HR) as (Ee & Ep & Lk & Lps & Ls).
  assert (Hne' : Forall (fun w : bytes => 0 < length w) ws)
    by (apply (Forall_impl _ Hne Hws)).
  assert (Lkf : length (x_ends s) <= xfull ws (x_sent s))
    by (apply xfull_ge; [rewrite <- Ep; exact Lps|exact Lk]).
  pose proof (xfull_le ws (x_sent s)) as Lf.
  unfold xpi. rewrite Ee.
  replace (firstn (length (x_ends s)) (xc ws))
    with (firstn (length (x_ends s)) (firstn (xfull ws (x_sent s)) (xc ws)))
    by (rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  apply hop_firstn_boundary.
  - apply incr_firstn, xc_incr, Hne'.
  - rewrite length_firstn, xc_length. lia.
Qed.

(** ** HS49: NO on the execution domain H1-v5

    A chain of hops; each hop has its sender's messages, its recipient, and
    a state its connection has reached. *)
Record xexec := XE { xe_n : nat; xe_ws : nat -> list bytes; xe_be : nat -> backend; xe_st : nat -> xst }.

Definition XCompliant (P : bytes -> Prop) (t : xexec) : Prop :=
  forall k, k <= xe_n t ->
    Forall P (xe_ws t k) /\ XReader P (xe_be t k) /\ XReach (xe_ws t k) (xe_be t k) (xe_st t k).

Definition xobs (t : xexec) : forall k, hop nat := fun k => xpi (xe_ws t k) (xe_st t k).

Theorem hs_exec_reduction (P : bytes -> Prop) :
  (forall x, P x -> 0 < length x) -> HSNo (XCompliant P) xe_n xobs.
Proof.
  intros Hne. apply hs_no_of_boundary. intros t C k Lk.
  destruct (C k Lk) as (Hws & Hr & HR).
  exact (xpi_boundary (xe_ws t k) (xe_be t k) P Hne Hws Hr (xe_st t k) HR).
Qed.

Definition H1v5 : xexec -> Prop := XCompliant SpecSends.

Theorem hs_h1v5_no : HSNo H1v5 xe_n xobs.
Proof. apply hs_exec_reduction. exact spec_sends_nonempty. Qed.

Corollary hs_h1v5_not_yes : ~ HSYes H1v5 xe_n xobs.
Proof. apply hs_no_iff. exact hs_h1v5_no. Qed.

(** ** HS46: the execution model and the message model agree

    One write step puts the whole stream on the connection; after it the
    recipient sees exactly what the message model of HS-II gave it. *)
Lemma x_write_all ws be : XReach ws be (XS (length (xs ws)) 0 [] true).
Proof.
  eapply RNext; [apply RInit; reflexivity|].
  apply (XS_write ws be (XS 0 0 [] true) (length (xs ws))); cbn; [reflexivity|lia].
Qed.

(** An accept at a message boundary consumes exactly that message. *)
Lemma x_read_at ws (P : bytes -> Prop) be k m t b rest :
  Forall P ws -> BoundaryOn P be -> k < length ws ->
  be (skipn (xlen k ws) (xs ws)) = Some (m, t, b, rest) ->
  length (xs ws) - length rest = xlen (S k) ws.
Proof.
  intros Hws [_ Hbd] Lw He.
  assert (Hwk : P (nth k ws [])) by (apply (proj1 (Forall_forall _ ws) Hws); apply nth_In; exact Lw).
  assert (Esk : xs (skipn k ws) = nth k ws [] ++ xs (skipn (S k) ws))
    by (rewrite (skipn_nth_cons k ws []) by exact Lw; reflexivity).
  assert (Elen : xlen k ws + length (nth k ws []) + length (xs (skipn (S k) ws)) = length (xs ws)).
  { assert (E2 : xs ws = xs (firstn k ws) ++ xs (skipn k ws))
      by (rewrite <- xs_app, firstn_skipn; reflexivity).
    rewrite E2, Esk, !length_app. unfold xlen. lia. }
  rewrite xs_skip_firstn, Esk in He.
  pose proof (Hbd _ _ m t b rest Hwk He) as Er.
  rewrite Er, (xlen_S k ws Lw). lia.
Qed.

(** Writing everything and then reading each message is a run of the
    execution model: the states the message model describes are reachable. *)
Lemma x_reads_reachable ws be (P : bytes -> Prop) :
  Forall P ws -> XReader P be ->
  forall k, k <= length ws ->
  (forall j, j < k -> exists m t b rest, be (skipn (xlen j ws) (xs ws)) = Some (m, t, b, rest)) ->
  XReach ws be (XS (length (xs ws)) (xlen k ws) (firstn k (xc ws)) true).
Proof.
  intros Hws Hr k. induction k as [|k IH]; intros Lk Hacc.
  - replace (xlen 0 ws) with 0 by reflexivity. cbn [firstn]. apply x_write_all.
  - assert (Lk' : k <= length ws) by lia.
    assert (IHr : XReach ws be (XS (length (xs ws)) (xlen k ws) (firstn k (xc ws)) true))
      by (apply IH; [exact Lk'|intros j Lj; apply Hacc; lia]).
    destruct (Hacc k ltac:(lia)) as (m & t & b & rest & He).
    assert (Ein : x_in ws (XS (length (xs ws)) (xlen k ws) (firstn k (xc ws)) true)
                  = skipn (xlen k ws) (xs ws))
      by (unfold x_in; cbn [x_sent x_pos]; rewrite firstn_all; reflexivity).
    assert (Epos : length (xs ws) - length rest = xlen (S k) ws)
      by (apply (x_read_at ws P be k m t b rest Hws (proj1 Hr)); [lia|exact He]).
    eapply RNext; [exact IHr|].
    assert (E : XS (length (xs ws)) (xlen (S k) ws) (firstn (S k) (xc ws)) true
                = XS (length (xs ws)) (length (xs ws) - length rest)
                     (firstn k (xc ws) ++ [length (xs ws) - length rest]) true).
    { rewrite Epos, (firstn_S_snoc (xc ws) k 0) by (rewrite xc_length; lia).
      rewrite (xc_nth ws k ltac:(lia)). reflexivity. }
    rewrite E.
    apply (XS_read ws be (XS (length (xs ws)) (xlen k ws) (firstn k (xc ws)) true) m t b rest).
    + reflexivity.
    + rewrite Ein. exact He.
Qed.

(** The most lenient RFC request parser accepts every message of the
    domain, wherever it sits in the stream: with it the runs below have
    real reads and not just writes. *)
Lemma be_spec_lenient_accepts x y : SpecSends x ->
  exists m t b, be_spec lenient_req (x ++ y) = Some (m, t, b, y).
Proof.
  intros Hx. destruct (spec_sends_covered x Hx) as (w & Hrs & Exw).
  destruct (rfc_sends_allowed w y Hrs) as (c & HA).
  cbn [Allowed] in HA. rewrite Exw in HA.
  destruct (spec_complete lenient_req (x ++ y) (rs_req w) y c HA) as (r' & c' & Es & _).
  unfold be_spec. rewrite Es. eauto.
Qed.

Lemma be_spec_xreader q : ws_colon q = false -> XReader SpecSends (be_spec q).
Proof.
  intros Hw. split.
  - apply (proj1 (frames_on_iff SpecSends (be_spec q) (fun x Hx => spec_sends_frames x Hx))).
    exact (be_spec_frames q Hw).
  - exact (be_spec_prefix_stable q).
Qed.

Lemma x_accepts_lenient ws j : Forall SpecSends ws -> j < length ws ->
  exists m t b rest, be_spec lenient_req (skipn (xlen j ws) (xs ws)) = Some (m, t, b, rest).
Proof.
  intros Hws Lj.
  assert (Hj : SpecSends (nth j ws []))
    by (apply (proj1 (Forall_forall _ ws) Hws); apply nth_In; exact Lj).
  rewrite xs_skip_firstn, (skipn_nth_cons j ws []) by exact Lj.
  rewrite xs_cons.
  destruct (be_spec_lenient_accepts (nth j ws []) (xs (skipn (S j) ws)) Hj) as (m & t & b & He).
  exists m, t, b, (xs (skipn (S j) ws)). exact He.
Qed.

(** Every message written and every message read: a run of the execution
    model whose hop carries the whole stream. *)
Lemma x_full_reach ws : Forall SpecSends ws ->
  XReach ws (be_spec lenient_req)
         (XS (length (xs ws)) (xlen (length ws) ws) (xc ws) true).
Proof.
  intros Hws.
  replace (xc ws) with (firstn (length ws) (xc ws))
    by (rewrite firstn_all2 by (rewrite xc_length; lia); reflexivity).
  apply (x_reads_reachable ws (be_spec lenient_req) SpecSends Hws
           (be_spec_xreader lenient_req eq_refl) (length ws) (Nat.le_refl _)).
  intros j Lj. exact (x_accepts_lenient ws j Hws Lj).
Qed.

(** H1-v5 is not empty: two requests, one with a [Content-Length] body and
    one chunked, written on one connection and both read by the most
    lenient RFC parser.  Both reads are in the observation. *)
Definition ws0 : list bytes := [msg_cl; msg_ch].

Lemma ws0_sends : Forall SpecSends ws0.
Proof. constructor; [exact msg_cl_sends|constructor; [exact msg_ch_sends|constructor]]. Qed.

Definition t_v5 : xexec :=
  XE 1 (fun _ => ws0) (fun _ => be_spec lenient_req)
     (fun _ => XS (length (xs ws0)) (xlen (length ws0) ws0) (xc ws0) true).

Theorem hs_h1v5_nonvacuous :
  H1v5 t_v5 /\ (forall k, k <= xe_n t_v5 -> length (hr (xobs t_v5 k)) = 2) /\
  ~ ChainSmuggling (xobs t_v5) (xe_n t_v5).
Proof.
  assert (C : H1v5 t_v5).
  { intros k _. cbn [xe_ws xe_be xe_st t_v5].
    split; [exact ws0_sends|].
    split; [exact (be_spec_xreader lenient_req eq_refl)|].
    exact (x_full_reach ws0 ws0_sends). }
  split; [exact C|].
  split; [intros k _; vm_compute; reflexivity|exact (hs_h1v5_no _ C)].
Qed.

(** ** HS45: the observation map does not presuppose the safety conclusion

    A recipient that cuts the stream every five bytes reaches, on the same
    two compliant writes, a state whose observation has no structural
    integrity: the second accept starts at offset 5, which is no write
    anchor.  So [xpi] can express a boundary violation of the execution
    model, and what rules it out above is [XReader], not the map. *)
Definition be_half : backend :=
  fun x => if 5 <=? length x then Some ([], [], [], skipn 5 x) else None.

Definition ws1 : list bytes := [msg_get; msg_get].

Lemma ws1_sends : Forall SpecSends ws1.
Proof. constructor; [exact msg_get_sends|constructor; [exact msg_get_sends|constructor]]. Qed.

Lemma ws1_len : 10 <= length (xs ws1).
Proof. vm_compute. lia. Qed.

Definition s_half : xst := XS (length (xs ws1)) 10 [5; 10] true.

Lemma s_half_reach : XReach ws1 be_half s_half.
Proof.
  pose proof ws1_len as LN.
  assert (R1 : XReach ws1 be_half (XS (length (xs ws1)) 5 [5] true)).
  { eapply RNext; [apply (x_write_all ws1 be_half)|].
    assert (E : XS (length (xs ws1)) 5 [5] true
                = XS (length (xs ws1))
                     (length (xs ws1) - length (skipn 5 (xs ws1)))
                     ([] ++ [length (xs ws1) - length (skipn 5 (xs ws1))]) true).
    { rewrite length_skipn. cbn [app].
      replace (length (xs ws1) - (length (xs ws1) - 5)) with 5 by lia. reflexivity. }
    rewrite E.
    apply (XS_read ws1 be_half (XS (length (xs ws1)) 0 [] true) [] [] [] (skipn 5 (xs ws1))).
    - reflexivity.
    - unfold x_in. cbn [x_sent x_pos]. rewrite firstn_all. cbn [skipn].
      unfold be_half. replace (5 <=? length (xs ws1)) with true by (symmetry; apply Nat.leb_le; lia).
      reflexivity. }
  assert (Ein : x_in ws1 (XS (length (xs ws1)) 5 [5] true) = skipn 5 (xs ws1))
    by (unfold x_in; cbn [x_sent x_pos]; rewrite firstn_all; reflexivity).
  eapply RNext; [exact R1|].
  assert (E : s_half
              = XS (length (xs ws1))
                   (length (xs ws1) - length (skipn 5 (skipn 5 (xs ws1))))
                   ([5] ++ [length (xs ws1) - length (skipn 5 (skipn 5 (xs ws1)))]) true).
  { unfold s_half. rewrite !length_skipn. cbn [app].
    replace (length (xs ws1) - (length (xs ws1) - 5 - 5)) with 10 by lia. reflexivity. }
  rewrite E.
  apply (XS_read ws1 be_half (XS (length (xs ws1)) 5 [5] true) [] [] []
                 (skipn 5 (skipn 5 (xs ws1)))).
  - reflexivity.
  - rewrite Ein. unfold be_half. rewrite length_skipn.
    replace (5 <=? length (xs ws1) - 5) with true by (symmetry; apply Nat.leb_le; lia).
    reflexivity.
Qed.

Lemma xpi_s_half : xpi ws1 s_half = Hop (h1_w (xc ws1)) (h1_r [5; 10] [5; 10]).
Proof.
  unfold xpi, s_half. cbn [x_sent x_ends].
  replace (firstn (xfull ws1 (length (xs ws1))) (xc ws1)) with (xc ws1)
    by (vm_compute; reflexivity).
  reflexivity.
Qed.

Theorem xpi_can_violate :
  Forall SpecSends ws1 /\ XReach ws1 be_half s_half /\ ~ HopSI (xpi ws1 s_half).
Proof.
  split; [exact ws1_sends|]. split; [exact s_half_reach|].
  rewrite xpi_s_half. unfold HopSI. cbn [hw hr]. intros HSI.
  assert (Ne : forall j, j < length [5; 10] -> ms [5; 10] j < nth j [5; 10] 0)
    by (intros j Lj; cbn [length] in Lj; destruct j as [|[|j]]; [vm_compute; lia|vm_compute; lia|lia]).
  apply (proj1 (h1_si_formula (xc ws1) [5; 10] [5; 10] Ne)) in HSI.
  destruct (HSI 1 ltac:(cbn [length]; lia)) as (i & Li & Ea & _).
  rewrite xc_length in Li. unfold ws1 in Li. cbn [length] in Li.
  destruct i as [|[|i]]; [revert Ea; vm_compute; discriminate
                         |revert Ea; vm_compute; discriminate|lia].
Qed.

(** The recipient of the violation is of course not in the domain: it is
    exactly the HS-II obligation that it breaks. *)
Theorem be_half_not_reader : ~ XReader SpecSends be_half.
Proof.
  intros [[_ Hbd] _].
  assert (He : be_half (msg_get ++ msg_get) = Some ([], [], [], skipn 5 (msg_get ++ msg_get)))
    by (unfold be_half; replace (5 <=? length (msg_get ++ msg_get)) with true
         by (symmetry; apply Nat.leb_le; vm_compute; lia); reflexivity).
  pose proof (Hbd msg_get msg_get [] [] [] _ msg_get_sends He) as Er.
  apply (f_equal (@length byte)) in Er. rewrite length_skipn, length_app in Er.
  revert Er. vm_compute. lia.
Qed.

(** ** HS48: [PrefixStable] does not follow from the HS-II obligation

    Here is a recipient that meets the whole HS-II obligation
    ([BoundaryOn] on the domain's streams) and still breaks the execution
    boundary, by accepting after three bytes - at that state the sender has
    written no complete message at all, so the hop has no write message for
    the accept.  So the dynamic conclusion needs something beyond the
    static framing obligation.  What it does *not* show is that
    [PrefixStable] is the thing it needs: no converse is proved here, and
    [PrefixStable] also fixes the method, target and body that the accept
    returns, which the boundary argument never reads (the read step of
    [x_inv_step] uses only the remainder component).  [be_spec] recipients
    satisfy it ([be_spec_prefix_stable]), but that is a theorem about them,
    not a consequence of the obligation. *)
Lemma spec_sends_len x : SpecSends x -> 5 <= length x.
Proof.
  intros (m & t & ls & gs & bb & c & tr & Ex & _). subst x.
  unfold SpecHead, hdlines. cbn [flat_map].
  unfold s_HTTP11, CRLF_b. rewrite !length_app. cbn [length]. lia.
Qed.

Definition be_eager : backend :=
  fun x => if length x =? 3 then Some ([], [], [], []) else be_spec lenient_req x.

Lemma be_eager_boundary : BoundaryOn SpecSends be_eager.
Proof.
  split.
  - unfold be_eager. cbn [length]. unfold be_spec. rewrite spec_nil. reflexivity.
  - intros x y m t b rest Hx He. unfold be_eager in He.
    pose proof (spec_sends_len x Hx) as L.
    replace (length (x ++ y) =? 3) with false in He
      by (symmetry; apply Nat.eqb_neq; rewrite length_app; lia).
    exact (proj2 (proj1 (be_spec_xreader lenient_req eq_refl)) x y m t b rest Hx He).
Qed.

Lemma be_eager_not_stable : ~ PrefixStable be_eager.
Proof.
  intros Hst.
  assert (Hx : be_eager (firstn 3 msg_get) = Some ([], [], [], []))
    by (vm_compute; reflexivity).
  pose proof (Hst _ (skipn 3 msg_get) _ _ _ _ Hx) as H.
  rewrite firstn_skipn in H. revert H. vm_compute. discriminate.
Qed.

Definition s_eager : xst := XS 3 3 [3] true.

Lemma s_eager_reach : XReach ws1 be_eager s_eager.
Proof.
  assert (R1 : XReach ws1 be_eager (XS 3 0 [] true)).
  { eapply RNext; [apply RInit; reflexivity|].
    apply (XS_write ws1 be_eager (XS 0 0 [] true) 3); cbn [x_open x_sent x_pos x_ends];
      [reflexivity|vm_compute; lia]. }
  eapply RNext; [exact R1|].
  assert (E : s_eager = XS 3 (3 - length (@nil byte)) ([] ++ [3 - length (@nil byte)]) true)
    by reflexivity.
  rewrite E.
  apply (XS_read ws1 be_eager (XS 3 0 [] true) [] [] [] []).
  - reflexivity.
  - unfold x_in. cbn [x_sent x_pos]. replace (skipn 0 (firstn 3 (xs ws1))) with (firstn 3 msg_get)
      by (vm_compute; reflexivity).
    exact (eq_refl : be_eager (firstn 3 msg_get) = Some ([], [], [], [])).
Qed.

Theorem xreader_needs_prefix_stable :
  BoundaryOn SpecSends be_eager /\ ~ PrefixStable be_eager /\
  XReach ws1 be_eager s_eager /\ ~ HopSI (xpi ws1 s_eager).
Proof.
  split; [exact be_eager_boundary|]. split; [exact be_eager_not_stable|].
  split; [exact s_eager_reach|].
  unfold xpi, s_eager. cbn [x_sent x_ends].
  replace (firstn (xfull ws1 3) (xc ws1)) with (@nil nat) by (vm_compute; reflexivity).
  unfold HopSI. cbn [hw hr]. unfold h1_r, h1_w. cbn [length List.seq map].
  intros HSI. destruct (HSI (RM (ms [3] 0) (iv (ms [3] 0) (nth 0 [3] 0))) (or_introl eq_refl))
    as (w & Hw & _). exact Hw.
Qed.
