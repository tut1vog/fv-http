(** * SD-TR: from when each part of the core holds (TR77, TR78, TR79)

    The parts of [TRSync.Sync] do not all begin to bind when the thing
    has happened.  [TransactionLink] waits until an octet of the answer
    is out; the kind of a response is asked of a choice that may never
    come to anything.  Here are the same duties, each from the moment at
    which it cannot be taken back.  [Sync] is not changed: [Sync2] is a
    candidate.

    - [Crossing], [HopLinked]: the gateway has read, as the answer to one
      request, the response that the origin made to another.  It is a
      fact of one hop, known when the response is read.
      [link_from_hop]: with [Attribution] it gives [TransactionLink].
      [hop_from_link]: the converse, where the answer is out.
      [crossing_stays], [crossing_catches]: it is never mended, and
      whoever is given that response makes [Sync] fail.
    - [Committed], [KindTold]: the kind is asked of the choice in force
      when an octet is out.  [told_closes]: nothing else is told after
      what is final.
    - [Repeats], [OnceGiven]: no octet of a response is put twice on the
      stream of one exchange.  Writing it in parts is no repetition.
    - [Sync2], [sync_two]: what the candidate changes, exactly.
      [sync2_prefix], [desync2_stays]: it is not mended either.
      [substitution2]: content does not matter to it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The hop by itself (TR77, TR78) *)
(** The gateway's [k]-th response on connection [c] was read as the answer
    to the request written for one exchange, and the origin wrote its
    octets while answering the request of another. *)
Definition Crossing (l : list fact) (h : hist) (c k : nat) : Prop := exists y e i,
  nth_error (reads_in (wire c h)) k = Some y /\ owner (gather l) c k = Some e /\ nth_error (sent_ids c l) (rd_owner y) = Some i /\ e <> i.
Definition HopLinked (h : hist) : Prop := exists s, account h = Some s /\ forall c k, ~ Crossing (st_log s) h c k.

Lemma owner_first p q c k e : owner (gather p) c k = Some e -> owner (gather (p ++ q)) c k = Some e.
Proof.
  unfold owner. destruct (gather_more p q) as (a1 & b1 & c1 & d1 & e1 & f1 & ->). cbn zeta. cbn [f_read f_said f_began f_sent].
  destruct (by_span (c, k) (f_read (gather p))) as [u|] eqn:E1; [|discriminate]. rewrite (span_first _ _ _ _ E1). destruct (by_msg (c, u) (f_said (gather p))) as [j|] eqn:E2; [|discriminate]. rewrite (msg_first _ _ _ _ E2).
  destruct (by_span (c, j) (f_began (gather p))) as [a|] eqn:E3; [|discriminate]. rewrite (span_first _ _ _ _ E3). destruct (by_span (c, a) (f_sent (gather p))) as [x|] eqn:E4; [|discriminate]. rewrite (span_first _ _ _ _ E4). auto.
Qed.
Lemma ids_first c p q n i : nth_error (sent_ids c p) n = Some i -> nth_error (sent_ids c (p ++ q)) n = Some i.
Proof. intros E. unfold sent_ids in *. rewrite flat_map_app, nth_error_app1; [exact E|]. apply nth_error_Some. now rewrite E. Qed.
Lemma reads_first c h h' k y : nth_error (reads_in (wire c h)) k = Some y -> nth_error (reads_in (wire c (h ++ h'))) k = Some y.
Proof. intros E. unfold reads_in in *. rewrite wire_app, flat_map_app, nth_error_app1; [exact E|]. apply nth_error_Some. now rewrite E. Qed.
(** It stays so, whatever the gateway does about it. *)
Theorem crossing_stays l l' h h' c k : Crossing l h c k -> Crossing (l ++ l') (h ++ h') c k.
Proof. intros (y & e & i & A & B & C & D). exists y, e, i. split; [now apply reads_first|]. split; [now apply owner_first|]. split; [now apply ids_first|exact D]. Qed.
Theorem hop_prefix h h' s' : Actual (h ++ h') s' -> HopLinked (h ++ h') -> HopLinked h.
Proof.
  intros A' (s1 & E1 & L). rewrite (actual_account _ _ A') in E1. injection E1 as <-. destruct (actual_prefix _ _ _ A') as (s & A & P). exists s. split; [exact (actual_account _ _ A)|]. intros c k C. destruct (play_grows _ _ _ _ P) as ((z & Z) & _).
  apply (L c k). rewrite Z. now apply crossing_stays.
Qed.

Local Abbreviation ans_ l := (f_ans (gather l)).
(** What was put on a stream is, by the octets, of its own exchange. *)
Lemma placed_owner l i c k : EOK l -> In (Place i) l -> by_nat i (ans_ l) = Some (Of c k) -> owner (gather l) c k = Some i.
Proof.
  intros K I E. apply in_split in I as (a & b & ->). pose proof (proj1 (eok_iff _) K a (Place i) b eq_refl) as Al. cbn [allowed_] in Al. unfold right_place in Al. destruct (by_nat i (f_ans (gather a))) as [q|] eqn:Ea; [|discriminate Al].
  rewrite (ans_first _ _ _ _ Ea) in E. injection E as ->. destruct (owner (gather a) c k) as [j|] eqn:O; [|discriminate Al]. apply Nat.eqb_eq in Al as ->. now apply owner_first.
Qed.
Lemma asked_id h s c y q : Actual h s -> request_at (wire c h) (rd_owner y) q -> exists i, nth_error (sent_ids c (st_log s)) (rd_owner y) = Some i.
Proof.
  intros A Q. destruct (nth_error (sent_ids c (st_log s)) (rd_owner y)) as [i|] eqn:E; [eauto|]. exfalso. apply nth_error_None in E. rewrite (ids_begun _ _ _ A) in E. unfold request_at in Q. rewrite nth_error_map in Q.
  destruct (nth_error (begun (wire c h)) (rd_owner y)) eqn:N; [|discriminate Q]. assert (rd_owner y < len (begun (wire c h))) by (apply nth_error_Some; now rewrite N). lia.
Qed.
(** Asked of the hop, the link of what is delivered needs no asking. *)
Theorem link_from_hop h : Real h -> Attribution h -> HopLinked h -> TransactionLink h.
Proof.
  intros (s & A) (s1 & E1 & [K _]) (s2 & E2 & H). pose proof (actual_account _ _ A) as Q. rewrite Q in E1, E2. injection E1 as <-. injection E2 as <-. exists s. split; [exact Q|]. intros v I. pose proof (conversions_real _ _ _ A I) as S. unfold Linked, Source in *. destruct (cv_key v) as [c k].
  destruct S as (Ek & y & q & N & Rq & _). intros Pl. exists y. split; [exact N|]. destruct (asked_id _ _ _ _ _ A Rq) as (i & Ei). rewrite Ei. f_equal. destruct (Nat.eq_dec (cv_to v) i) as [D|D]; [now symmetry|exfalso]. apply (H c k). exists y, (cv_to v), i. split; [exact N|]. split; [now apply placed_owner|auto].
Qed.
(** The other way round only where something was delivered. *)
Theorem hop_from_link h s v : Actual h s -> Attribution h -> TransactionLink h -> In v (convs h) -> In (Place (cv_to v)) (st_log s) -> ~ Crossing (st_log s) h (fst (cv_key v)) (snd (cv_key v)).
Proof.
  intros A (s1 & E1 & [K _]) (s2 & E2 & L) I Pl (y & e & i & N & O & Si & D). pose proof (actual_account _ _ A) as Q. rewrite Q in E1, E2. injection E1 as <-. injection E2 as <-. pose proof (conversions_real _ _ _ A I) as S. specialize (L _ I). unfold Linked, Source in *. destruct (cv_key v) as [c k]. cbn [fst snd] in *.
  destruct S as (Ek & _). destruct (L Pl) as (y' & N' & Si'). rewrite N in N'. injection N' as <-. rewrite (placed_owner _ _ _ _ K Pl Ek) in O. injection O as <-. congruence.
Qed.
(** Once a crossing is there, whoever is given that response, the history
    is out of step by the definition in force. *)
Theorem crossing_catches h h' s s' c k v : Actual h s -> Crossing (st_log s) h c k -> Actual (h ++ h') s' -> In v (convs (h ++ h')) -> cv_key v = (c, k) -> In (Place (cv_to v)) (st_log s') -> ~ Sync (h ++ h').
Proof.
  intros A C A' I Ek Pl S. destruct (actual_prefix _ _ _ A') as (s0 & A0 & P). rewrite (actual_one _ _ _ A0 A) in P. destruct (play_grows _ _ _ _ P) as ((z & Z) & _).
  pose proof (hop_from_link _ _ _ A' (sy_attribution _ S) (sy_link _ S) I Pl) as N. rewrite Ek in N. cbn [fst snd] in N. apply N. rewrite Z. now apply crossing_stays.
Qed.

(** ** What a gateway has settled on, and what it has begun to tell (TR79, TR-F01) *)
(** [v] is the answer in force for its exchange at some moment at which an
    octet for that exchange was out. *)
Definition Committed (h : hist) (v : conv) : Prop := exists h1 h2 l1 l2 s, h = h1 ++ h2 /\ convs h1 = l1 ++ v :: l2 /\ (forall w, In w l2 -> cv_to w <> cv_to v) /\ account h1 = Some s /\ In (Place (cv_to v)) (st_log s).
Definition KindTold (h : hist) : Prop := forall v, Committed h v -> SameKind v.
Lemma committed_in h v : Committed h v -> In v (convs h).
Proof. intros (h1 & h2 & l1 & l2 & s & -> & E & _). rewrite convs_app, E. apply in_or_app. left. apply in_elt. Qed.
Theorem committed_stays h h' v : Committed h v -> Committed (h ++ h') v.
Proof. intros (h1 & h2 & l1 & l2 & s & -> & E & N & A & P). exists h1, (h2 ++ h'), l1, l2, s. split; [now rewrite app_assoc|auto]. Qed.
Theorem kind_prefix h h' : KindTold (h ++ h') -> KindTold h.
Proof. intros K v C. apply K. now apply committed_stays. Qed.
Theorem phase_told h : PhaseKept h -> KindTold h.
Proof. intros K v C. exact (K _ (committed_in _ _ C)). Qed.
(** Nothing final is followed by something else, of what was told. *)
Theorem told_closes h s v v' : Actual h s -> KindTold h -> Committed h v -> Committed h v' -> cv_to v = cv_to v' -> final_ (cv_out v) -> cv_key v' = cv_key v /\ final_ (cv_out v').
Proof.
  intros A K C C' T F. destruct (one_source _ _ _ _ A (committed_in _ _ C) (committed_in _ _ C') T) as [Ek Ei]. split; [now symmetry|]. pose proof (K _ C) as K1. pose proof (K _ C') as K2. unfold SameKind, final_ in *. congruence.
Qed.

(** ** One octet, once (TR-F02) *)
(** Some octet of the way back of a connection is put on the stream of an
    exchange, and later put there again. *)
Definition Repeats (e : list act) : Prop := exists e1 e2 e3 i c x n x' n', e = e1 ++ Copy i c x n :: e2 ++ Copy i c x' n' :: e3 /\ x < x' + n' /\ x' < x + n.
Definition OnceGiven (h : hist) : Prop := ~ Repeats (deeds h).
Theorem repeats_stay e e' : Repeats e -> Repeats (e ++ e').
Proof. intros (e1 & e2 & e3 & i & c & x & n & x' & n' & -> & L). exists e1, e2, (e3 ++ e'), i, c, x, n, x', n'. split; [|exact L]. rewrite <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity. Qed.
Theorem once_prefix h h' : OnceGiven (h ++ h') -> OnceGiven h.
Proof. intros O R. apply O. rewrite deeds_app. now apply repeats_stay. Qed.

(** ** The candidate *)
Record Sync2 (h : hist) : Prop := {
  s2_boundary : Boundary h; s2_attribution : Attribution h; s2_once : OnceGiven h; s2_kind : KindTold h; s2_switch : forall c, ~ BadSwitch (wire c h);
  s2_hop : HopLinked h; s2_ends : EndGrounded h }.
Theorem sync2_prefix h h' : Real (h ++ h') -> Sync2 (h ++ h') -> Sync2 h.
Proof.
  intros (s & A) [B J O K S L E]. constructor; [exact (boundary_prefix _ _ _ A B)|exact (attribution_prefix _ _ _ A J)|exact (once_prefix _ _ O)|exact (kind_prefix _ _ K)| |exact (hop_prefix _ _ _ A L)|exact (grounded_prefix _ _ E)].
  intros c X. apply (S c). rewrite wire_app. now apply bad_switch_stays.
Qed.
Theorem desync2_stays h h' : Real (h ++ h') -> ~ Sync2 h -> ~ Sync2 (h ++ h').
Proof. intros R N S. exact (N (sync2_prefix _ _ R S)). Qed.
(** Against the definition in force: it asks more in two places, and less
    in one. *)
Theorem sync_two h : Real h -> (Sync h /\ OnceGiven h /\ HopLinked h <-> Sync2 h /\ PhaseKept h).
Proof.
  intros R. split.
  - intros ([B J [P C S] L E] & O & H). split; [|exact P]. constructor; auto. now apply phase_told.
  - intros ([B J O K S H E] & P). split; [|auto]. constructor; auto; [constructor; auto; now apply closes_free|now apply link_from_hop].
Qed.

(** *** Other content, the same verdict *)
Definition TurnAlike (x x' : turn) : Prop := tn_acts x = tn_acts x' /\ tn_wire x = tn_wire x' /\ Forall2 Alike (tn_convs x) (tn_convs x').
Lemma turns_deal h h' : Forall2 TurnAlike h h' -> SameDeal h h'.
Proof.
  induction 1 as [|x x' h h' (A & W & C) _ [D1 D2 D3]]; [constructor; [reflexivity|reflexivity|constructor]|]. constructor.
  - unfold deeds in *. cbn [flat_map]. now rewrite A, D1.
  - intros c. unfold wire in *. cbn [flat_map]. now rewrite W, D2.
  - unfold convs in *. cbn [flat_map]. now apply Forall2_app.
Qed.
Lemma alike_apart l l' : Forall2 Alike l l' -> forall l1' v' l2', l' = l1' ++ v' :: l2' -> (forall w, In w l2' -> cv_to w <> cv_to v') -> exists l1 v l2, l = l1 ++ v :: l2 /\ Alike v v' /\ forall w, In w l2 -> cv_to w <> cv_to v.
Proof.
  intros F l1' v' l2' E N. destruct (alike_split _ _ F _ _ _ E) as (l1 & v & l2 & E' & K & F2). exists l1, v, l2. split; [exact E'|]. split; [exact K|]. intros w I X.
  destruct (alike_in _ _ (proj1 (iff_refl (Forall2 Alike l2' l2)) (ltac:(clear -F2; induction F2; constructor; [now apply alike_sym|assumption]))) _ I) as (w' & I' & K'). apply (N _ I'). rewrite (al_to _ _ K'), X. exact (al_to _ _ K).
Qed.
Lemma turns_sym h h' : Forall2 TurnAlike h h' -> Forall2 TurnAlike h' h.
Proof. induction 1 as [|x x' h h' (A & W & C) _ IH]; constructor; [|exact IH]. split; [now symmetry|]. split; [now symmetry|]. clear -C. induction C; constructor; [now apply alike_sym|assumption]. Qed.
Lemma two_one_way h h' : Forall2 TurnAlike h h' -> Sync2 h -> Sync2 h'.
Proof.
  intros T [B J O K S H E]. pose proof (turns_deal _ _ T) as [D W C]. assert (Q : account h' = account h) by (unfold account; now rewrite D). constructor.
  - destruct B as (s & Es & B). exists s. split; [now rewrite Q|exact B].
  - destruct J as (s & Es & J). exists s. split; [now rewrite Q|exact J].
  - unfold OnceGiven. now rewrite <- D.
  - intros v' (h1' & h2' & l1' & l2' & s & -> & Ev & N & A & P). apply Forall2_app_inv_r in T as (h1 & h2 & T1 & T2 & ->). pose proof (turns_deal _ _ T1) as [D1 _ C1].
    destruct (alike_apart _ _ C1 _ _ _ Ev N) as (l1 & v & l2 & Ev' & Kv & N'). unfold SameKind. rewrite <- (al_in _ _ Kv), <- (al_out _ _ Kv). apply K. exists h1, h2, l1, l2, s. split; [reflexivity|]. split; [exact Ev'|]. split; [exact N'|].
    split; [unfold account in *; now rewrite D1|now rewrite (al_to _ _ Kv)].
  - intros c. rewrite <- W. apply S.
  - destruct H as (s & Es & H). exists s. split; [now rewrite Q|]. intros c k (y & e & i & X). apply (H c k). exists y, e, i. now rewrite W.
  - intros c. rewrite <- W. apply E.
Qed.
Theorem substitution2 h h' : Forall2 TurnAlike h h' -> (Sync2 h <-> Sync2 h').
Proof. intros T. split; [exact (two_one_way _ _ T)|exact (two_one_way _ _ (turns_sym _ _ T))]. Qed.
