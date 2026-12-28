(** * HF-X (file HFXHeadAt): where the header section of a request is

    [XsHead] says that the server read the header section of a request
    before its content, and gives no place, as nothing of the input is
    gone over by it.  The place is a fact of the execution all the same.
    It is given here in octets of the connection, those that came in and
    those that the client wrote; no text is made again from the request.

    - [headed_span]: the header section is the octets from [a] up to [z]
      of the input, where [a] is the end of what the server had gone over;
    - [untaken_stays]: as long as the request is not taken the server goes
      over nothing past [a], whatever it does;
    - [given_up_span]: so for a request that was given up
      ([HFXStatus.GivenUp]) the span is what the server read of it, and
      all of it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXEnds HFXStatus.
Import ListNotations.

Set Default Goal Selector "!".

Definition slice_ (x : bytes) a z : bytes := firstn (z - a) (skipn a x).
Section At.
Variables (c : ccfg) (d : scfg).
(** Nothing but the header section, and the whole of it. *)
Definition HeadText (h : bytes) (q : request) : Prop := Head lenient_req h (req_method q, req_target q, req_version q) (req_fields q) [].
Record HeadSpan (t : list xev) (i : nat) (q : request) (a z : nat) : Prop := {
  hs_head : In (XsHead i q) t;
  hs_in : a < z <= length (ins ToServer t);
  hs_text : HeadText (slice_ (ins ToServer t) a z) q;
  hs_out : slice_ (outs ToServer t) a z = slice_ (ins ToServer t) a z }.

Lemma slice_begins x y a z : Begins x y -> z <= length x -> slice_ y a z = slice_ x a z.
Proof.
  intros (r & ->) L. unfold slice_. rewrite skipn_app, firstn_app, length_skipn. replace (z - a - (length x - a)) with 0 by lia. cbn [firstn]. apply app_nil_r.
Qed.
Lemma grown t t' b' w : XRun c d (t ++ t') b' -> Begins (ins w t) (ins w (t ++ t')) /\ Begins (outs w t) (outs w (t ++ t')).
Proof. intros _. unfold ins, outs. rewrite !flat_map_app. split; eexists; reflexivity. Qed.
Theorem span_stays t t' b' i q a z : HeadSpan t i q a z -> XRun c d (t ++ t') b' -> HeadSpan (t ++ t') i q a z.
Proof.
  intros [H1 H2 H3 H4] R. destruct (grown _ _ _ ToServer R) as [G1 G2]. pose proof (begins_le _ _ G1) as L. constructor; [apply in_or_app; auto|lia|rewrite (slice_begins _ _ _ _ G1) by lia; exact H3|].
  rewrite (slice_begins _ _ _ _ (ins_outs ToServer _ _ _ _ R)) by lia. reflexivity.
Qed.

(** ** What the server has gone over *)
Lemma suffix_of t b : XRun c d t b -> exists v, s_all (snd b) = v ++ s_in (snd b).
Proof. intros R. destruct b as [k s]. apply (srun_suffix d). exact (proj1 (proj2 (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)))). Qed.
Lemma spos_step t b e b' : XRun c d t b -> XStep c d b e b' -> spos (snd b') = match over ToServer e with (_, z) :: _ => z | [] => spos (snd b) end.
Proof.
  intros R S. destruct (suffix_of _ _ R) as (v & V). destruct (xstep_parts _ _ _ _ _ S) as (_ & -> & F). destruct b as [k s]. cbn [snd fst] in *. unfold spos.
  assert (L : length (s_all s) = length v + length (s_in s)) by (rewrite V; apply length_app).
  destruct e; cbn [xapply sapply snd s_all s_in over]; try reflexivity; try (rewrite !length_app; lia); cbn [xfacts snd] in F; unfold spos in F; rewrite length_skipn; lia.
Qed.
Lemma spos_over t b : XRun c d t b -> forall a z, In (a, z) (overs ToServer t) -> z <= spos (snd b).
Proof.
  induction 1 as [|t b e b' R IH S]; intros a z I; [destruct I|]. unfold overs in *. rewrite snoc_flat in I. pose proof (spos_step _ _ _ _ R S) as E. destruct (xstep_parts _ _ _ _ _ S) as (_ & _ & F).
  apply in_app_or in I as [I|I]; [specialize (IH _ _ I)|]; destruct e; cbn [over] in *; try (destruct I; fail); try lia; cbn [xfacts] in F; try (destruct I as [[= <- <-]|[]]); lia.
Qed.

(** ** The header section *)
Theorem headed_span t b i q : XRun c d t b -> In (XsHead i q) t ->
  exists t1 t2 b1 z, t = t1 ++ XsHead i q :: t2 /\ XRun c d t1 b1 /\ HeadSpan t i q (spos (snd b1)) z /\ forall a' z', In (a', z') (overs ToServer t1) -> z' <= spos (snd b1).
Proof.
  intros R I. apply in_split in I as (t1 & t2 & E). rewrite E in R. destruct (split_run _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). exists t1, t2, b0.
  pose proof S as ((O & _) & _). cbn [SOccurs server_ev] in O. destruct O as (_ & _ & (x1 & H & _)). destruct (head_cut _ _ _ _ _ H) as (u & Eu & Nu & Hu). specialize (Hu []). rewrite app_nil_r in Hu.
  destruct (suffix_of _ _ R0) as (v & V). exists (spos (snd b0) + length u). split; [exact E|]. split; [exact R0|].
  assert (Pv : spos (snd b0) = length v) by (unfold spos; rewrite V, length_app; lia).
  assert (Al : ins ToServer t1 = v ++ u ++ x1) by (rewrite <- (ins_state ToServer _ _ _ _ R0); cbn [r_side]; rewrite V, Eu; reflexivity).
  split; [|exact (spos_over _ _ R0)]. rewrite E.
  destruct (grown _ _ _ ToServer R) as [G _]. pose proof (begins_le _ _ G) as L. rewrite Al, !length_app in L.
  assert (Sl : slice_ (ins ToServer t1) (spos (snd b0)) (spos (snd b0) + length u) = u).
  { rewrite Al, Pv. unfold slice_. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app]. replace (length v + length u - length v) with (length u) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. }
  assert (Sl' : slice_ (ins ToServer (t1 ++ XsHead i q :: t2)) (spos (snd b0)) (spos (snd b0) + length u) = u) by (rewrite (slice_begins _ _ _ _ G); [exact Sl|rewrite Al, !length_app; lia]).
  constructor; [apply in_or_app; right; left; reflexivity|split; [destruct u; [congruence|cbn; lia]|lia]|rewrite Sl'; exact Hu|].
  apply (slice_begins _ _ _ _ (ins_outs ToServer _ _ _ _ R)). lia.
Qed.
(** Until the request is taken the server goes over nothing more. *)
Theorem untaken_stays t1 i q t2 b1 b : XRun c d t1 b1 -> XRun c d (t1 ++ XsHead i q :: t2) b -> ~ Taken (t1 ++ XsHead i q :: t2) i ->
  spos (snd b) = spos (snd b1) /\ (s_mode (snd b) = Halted \/ exists q', s_mode (snd b) = Bodying q' /\ length (s_log (snd b)) = i).
Proof.
  intros R1. revert b. induction t2 as [|e t2 IH] using rev_ind; intros b R N.
  - apply xrun_last in R as (b0 & R0 & S). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R1) in S. rewrite (spos_step _ _ _ _ R1 S). destruct (xstep_parts _ _ _ _ _ S) as (_ & -> & F). split; [reflexivity|]. right. exists q. split; [reflexivity|]. symmetry. exact (proj1 F).
  - change (t1 ++ XsHead i q :: t2 ++ [e]) with (t1 ++ (XsHead i q :: t2) ++ [e]) in *. rewrite app_assoc in *. apply xrun_last in R as (b0 & R0 & S).
    assert (N0 : ~ Taken (t1 ++ XsHead i q :: t2) i) by (intros T; apply N; unfold Taken, takes in *; rewrite flat_map_app, map_app; apply in_or_app; auto).
    destruct (IH _ R0 N0) as [P M]. rewrite (spos_step _ _ _ _ R0 S), <- P. pose proof (proj1 S) as O. unfold Occurs in O. destruct (xstep_parts _ _ _ _ _ S) as (_ & -> & F).
    destruct b0 as [k s]. destruct e; cbn [xapply sapply snd fst s_mode s_log over server_ev SOccurs xfacts] in *; try (split; [reflexivity|]; auto; fail).
    all: destruct O as (O & _).
    + exfalso. destruct O as (_ & Rd & _). destruct M as [M|(q' & M & L)]; rewrite M in Rd; [inversion Rd|]. apply N. unfold Taken, takes. rewrite flat_map_app, map_app. apply in_or_app. right. left. cbn. destruct F as [-> _]. exact L.
    + exfalso. destruct M as [M|(q' & M & _)]; destruct O as (_ & O & _); congruence.
    + destruct F as (Fa & _ & Nb). destruct M as [M|(q' & M & _)]; [|destruct (Nb _ M)]. destruct O as (_ & [(O & _)|(_ & -> & ->)]); [congruence|]. auto.
    + split; [reflexivity|]. destruct cl; auto.
    + split; [reflexivity|]. destruct cl; auto.
Qed.
Theorem given_up_span t b i : XRun c d t b -> GivenUp c d t i -> exists q z, HeadSpan t i q (spos (snd b)) z /\ forall a' z', In (a', z') (overs ToServer t) -> z' <= spos (snd b).
Proof.
  intros R G. destruct (given_up_head _ _ _ _ G) as (q & I). destruct (headed_span _ _ _ _ R I) as (t1 & t2 & b1 & z & E & R1 & H & _). exists q, z. split; [|exact (spos_over _ _ R)].
  rewrite E in R. pose proof (gu_not _ _ _ _ G) as N. rewrite E in N. rewrite (proj1 (untaken_stays _ _ _ _ _ _ R1 R N)). exact H.
Qed.
End At.
