(** * SD-2.0-X: what a desync is, by what the parties did

    This is meant to be independent of [TRCommon.Core].  It is said of
    deeds that took effect: a message was made and put on a line; units of
    a line were taken for a message; a response was made while its maker was
    at some request, or at none; a requester took a unit for part of the
    answer to one of its requests; an intermediary gave one message on for
    another; an end went on after a message in some way.  No claim, no
    grounds, and nothing of what anyone could know.

    [Desync] is one of four:
    - [D_message]: one message was put, and the other end took units of it
      for a message with another beginning or another end, or took for whole
      what its sender had given up;
    - [D_consumption]: a unit of the response to one request was taken for
      part of the answer to another;
    - [D_attribution]: a response was used for a request that it was not
      made for: on one connection, or through an intermediary; or it was
      made for none;
    - [D_state]: after one message the two ends are not in the same state:
      the exchange goes on for the one and is over for the other, or only
      one has left HTTP.

    What it does not ask: that anyone noticed, or that harm came of it.
    What is no desync: to have been right without grounds ([TRFin]); to have
    changed a message on the way; to have broken a rule of the protocol.

    [Desync_] is the same where a response may serve a request other than
    its own, by reuse or because one request was sent for several; where
    there is nothing of the kind it is [Desync] ([lent_none]).

    [deeds1] reads the deeds of an HTTP/1.1 connection off its events.
    [no_desync_core], [desync_out]: in every execution, under any [Solid] rule for
    reading requests, the facts of the connection satisfy the core exactly
    where there is no desync ([core_is_no_desync]); so the core is never
    broken there for another reason ([violation_real]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TREnd TRLevel TRSync QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Deeds *)
Section Deeds.
Context {L : Type}.
(** A unit of a line, or the message that begins there. *)
Definition at_ : Type := (L * nat)%type.
Inductive extent := Open_   (* so far *) | Over   (* that is all *) | Cut   (* given up there *).
Inductive fate := Goes_on   (* more is to come for the same request *) | Ends_   | Leaves   (* and the connection leaves HTTP *).
Inductive deed :=
| Put (l : L) (a z : nat) (e : extent)       (* a sender made one message, and it is in the units from [a] to [z] *)
| Got (l : L) (a z : nat) (whole : bool)     (* its receiver took the units from [a] to [z] for one message; for all of it, or for its first part *)
| Then_ (reader : bool) (m : at_) (x : fate) (* how the one end or the other went on after a message *)
| Asked (q : at_) (n : nat)                  (* a requester sent there what is its [n]-th request *)
| Made_at (m q : at_)                        (* the response there was made when its maker was at the request there *)
| Made_unasked (m : at_)                     (* and this one when it had come upon none *)
| Used (p : at_) (n : nat)                   (* the requester took that unit for part of the answer to its [n]-th *)
| Passed (m r q : at_)                       (* an intermediary gave the message at [m], made of the response at [r], for the request at [q] *)
| Behalf (q' q : at_)                        (* it sent the request there for the one there *)
| Own_ask (q' : at_).                        (* it sent that one for itself *)
Variable E : deed -> Prop.
(** One message put, and units of it taken otherwise. *)
Inductive D_message : Prop :=
| DM_inside l a z e a' z' v : E (Put l a z e) -> E (Got l a' z' v) -> a < a' < z -> D_message                     (* taken to begin in its midst *)
| DM_across l a z e a' z' v : E (Put l a z e) -> E (Got l a' z' v) -> a' < a < z' -> a < z -> D_message                     (* one that began before runs into it *)
| DM_short l a z e z' : E (Put l a z e) -> E (Got l a z' true) -> z' < z -> D_message                              (* taken to be over before its end *)
| DM_long l a z z' v : E (Put l a z Over) -> E (Got l a z' v) -> a < z < z' -> D_message                                   (* taken to go on after it *)
| DM_cut l a z z' : E (Put l a z Cut) -> E (Got l a z' true) -> a < z -> D_message.                                         (* taken for whole, and given up *)
Definition D_consumption : Prop := exists l a z e p q n n', E (Put l a z e) /\ a <= p < z /\ E (Made_at (l, a) q) /\ E (Asked q n) /\ E (Used (l, p) n') /\ n <> n'.
Inductive D_attribution : Prop :=
| DA_other m q n n' : E (Made_at m q) -> E (Asked q n) -> E (Used m n') -> n <> n' -> D_attribution
| DA_none l a z e p n : E (Put l a z e) -> a <= p < z -> E (Made_unasked (l, a)) -> E (Used (l, p) n) -> D_attribution
| DA_passed m r q q' q0 : E (Passed m r q) -> E (Made_at r q') -> E (Behalf q' q0) -> q0 <> q -> D_attribution   (* the answer to what was sent for another *)
| DA_own m r q q' : E (Passed m r q) -> E (Made_at r q') -> E (Own_ask q') -> D_attribution
| DA_passed_none m r q : E (Passed m r q) -> E (Made_unasked r) -> D_attribution.                          (* an answer made of what answers nothing *)
Definition D_state : Prop := exists m x y, E (Then_ false m x) /\ E (Then_ true m y) /\ x <> y.
Definition Desync : Prop := D_message \/ D_consumption \/ D_attribution \/ D_state.
End Deeds.
Arguments deed : clear implicits.
Lemma desync_more {L} (E E' : deed L -> Prop) : (forall d, E d -> E' d) -> Desync E -> Desync E'.
Proof.
  intros H [D|[D|[D|D]]].
  - left. destruct D; [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; eauto.
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & A & B & C & F & G & N). exists l, a, z, e, p, q, n, n'. auto 8.
  - right. right. left. destruct D; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; eauto.
  - right. right. right. destruct D as (m & x & y & A & B & N). exists m, x, y. auto.
Qed.

(** ** Where a response may serve another request *)
(** A response belongs to the request that it was made for.  It may serve
    another by a relation of its own: it was stored and may be reused, or
    one request was sent for several.  [May r q] is that relation, for the
    response at [r] and the request at [q].  It has to come from what gives
    the right to do so, such as the rules for caches, and not from what the
    intermediary has written down.  Whether the two contents are the same
    does not enter, and what is not known to have been made for another
    request, or for none, is no desync ([unknown_none]). *)
Section Lent.
Context {L : Type}.
Variable May : @at_ L -> @at_ L -> Prop.
Variable E : deed L -> Prop.
Inductive D_attribution_ : Prop :=
| DL_other m q n n' : E (Made_at m q) -> E (Asked q n) -> E (Used m n') -> n <> n' -> D_attribution_
| DL_none l a z e p n : E (Put l a z e) -> a <= p < z -> E (Made_unasked (l, a)) -> E (Used (l, p) n) -> D_attribution_
| DL_passed m r q q' q0 : E (Passed m r q) -> E (Made_at r q') -> E (Behalf q' q0) -> q0 <> q -> ~ May r q -> D_attribution_
| DL_own m r q q' : E (Passed m r q) -> E (Made_at r q') -> E (Own_ask q') -> ~ May r q -> D_attribution_
| DL_passed_none m r q : E (Passed m r q) -> E (Made_unasked r) -> ~ May r q -> D_attribution_.
Definition Desync_ : Prop := D_message E \/ D_consumption E \/ D_attribution_ \/ D_state E.
Theorem unknown_none : (forall m q, ~ E (Made_at m q)) -> (forall m, ~ E (Made_unasked m)) -> ~ D_attribution_.
Proof. intros A B D. destruct D; first [eapply A; eassumption|eapply B; eassumption]. Qed.
Theorem lent_less : Desync_ -> Desync E.
Proof. intros [D|[D|[D|D]]]; [now left|right; now left| |right; right; now right]. right. right. left. destruct D; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; eauto. Qed.
End Lent.
(** Where nothing is reused or shared, as in every execution of these files, it is [Desync]. *)
Theorem lent_none {L} (E : deed L -> Prop) : Desync_ (fun _ _ => False) E <-> Desync E.
Proof.
  split; [apply lent_less|]. intros [D|[D|[D|D]]]; [now left|right; now left| |right; right; now right]. right. right. left.
  destruct D; [eapply DL_other|eapply DL_none|eapply DL_passed|eapply DL_own|eapply DL_passed_none]; eauto.
Qed.

(** ** An HTTP/1.1 connection *)
(** Two lines: requests ([true]) and responses; a unit is an octet. *)
Definition fate_of (last left : bool) : fate := if last then if left then Leaves else Ends_ else Goes_on.
Inductive deeds1 (t : list xev) : deed bool -> Prop :=
| H_ask i y : nth_error (begun t) i = Some y -> deeds1 t (Put true (qi_at y) (qi_at y + len (qi_text y)) Over)
| H_asked i y : nth_error (begun t) i = Some y -> deeds1 t (Asked (true, qi_at y) i)
| H_take t1 t2 a n f : t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> deeds1 t (Got true a (a + n) f)
| H_reply g l s : In (g, l, s) (gives_ t) -> Framed g -> deeds1 t (Put false (ri_at g) (stop g) Over)
| H_reply_out g l s : In (g, l, s) (gives_ t) -> deeds1 t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_)
| H_reply_shut g l s : In (g, l, s) (gives_ t) -> ~ Framed g -> In XsShut t -> deeds1 t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Over)
| H_then_s g l s : In (g, l, s) (gives_ t) -> deeds1 t (Then_ false (false, ri_at g) (fate_of l s))
| H_made g l s a n : In (g, l, s) (gives_ t) -> nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) -> deeds1 t (Made_at (false, ri_at g) (true, a))
| H_unasked g l s : In (g, l, s) (gives_ t) -> nth_error (bk_back (book_of t)) (ri_at g) = Some None -> deeds1 t (Made_unasked (false, ri_at g))
| H_read i a z f s : In (i, a, z, f, s) (files_ t) -> a < z -> deeds1 t (Got false a z true)
| H_used i a z f s p : In (i, a, z, f, s) (files_ t) -> a <= p < z -> deeds1 t (Used (false, p) i)
| H_then_c i a z f s : In (i, a, z, f, s) (files_ t) -> a < z -> deeds1 t (Then_ true (false, a) (fate_of f s)).

Section Sound.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation Run := (QARead.Run r cc sc).
Section Run_.
Variables (t : list xev) (b : cconn * sconn).
Hypothesis R : Run t b.
Hypothesis No : ~ Desync (deeds1 t).
Lemma no_msg : ~ D_message (deeds1 t). Proof. intros D. apply No. now left. Qed.
Lemma got_right t1 t2 a n f : t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y)) /\ 0 < len (qi_text y).
Proof.
  intros E I. pose proof R as R0. rewrite E in R0. destruct (whole_front _ _ _ _ _ _ R0) as (b1 & R1). pose proof (sd_got _ _ (sound _ _ _ (so_head _ So) _ _ R1) _ _ _ I) as Q. unfold in_reach in Q. cbn [fst snd] in Q.
  destruct (req_over _ _ _ So _ _ a R1 ltac:(lia)) as (i & y & Y & Lq). assert (Y' : nth_error (begun t) i = Some y) by (rewrite E, begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y). exists i, y. split; [exact Y'|].
  pose proof (H_ask t _ _ Y') as P. pose proof (H_take t _ _ _ _ _ E I) as G.
  assert (Ea : qi_at y = a) by (destruct (Nat.eq_dec (qi_at y) a) as [X|X]; [exact X|exfalso; apply no_msg; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]). subst a. split; [reflexivity|].
  split; [destruct (Nat.le_gt_cases n (len (qi_text y))) as [X|X]; [exact X|exfalso; apply no_msg; refine (DM_long _ _ _ _ _ _ P G _); lia]|]. split; [|lia]. intros ->.
  destruct (Nat.lt_trichotomy n (len (qi_text y))) as [X|[X|X]]; [exfalso; apply no_msg; refine (DM_short _ _ _ _ _ _ P G _); lia|exact X|exfalso; apply no_msg; refine (DM_long _ _ _ _ _ _ P G _); lia].
Qed.
Lemma read_right g l s i a z f s' : In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ l = f /\ (Framed g -> stop g = z) /\ Nat.min (stop g) (wrote_ t) <= z.
Proof.
  intros I J M. pose proof (file_out _ _ _ _ _ _ _ _ _ _ R J) as Lw. pose proof (H_reply_out t _ _ _ I) as P. pose proof (H_read t _ _ _ _ _ J ltac:(lia)) as G.
  assert (Ea : ri_at g = a). { destruct (Nat.lt_trichotomy (ri_at g) a) as [X|[X|X]]; [exfalso; apply no_msg; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia|exact X|exfalso; apply no_msg; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia]. }
  subst a. split; [reflexivity|]. split; [|split].
  - destruct (Bool.bool_dec l f) as [X|X]; [exact X|exfalso]. apply No. right. right. right. exists (false, ri_at g), (fate_of l s), (fate_of f s'). split; [exact (H_then_s t _ _ _ I)|]. split; [exact (H_then_c t _ _ _ _ _ J ltac:(lia))|]. destruct l, f, s, s'; try discriminate; now destruct X.
  - intros F. pose proof (H_reply t _ _ _ I F) as Pf. destruct (Nat.lt_trichotomy (stop g) z) as [X|[X|X]]; [exfalso; apply no_msg; refine (DM_long _ _ _ _ _ _ Pf G _); lia|exact X|exfalso; apply no_msg; exact (DM_short _ _ _ _ _ _ Pf G X)].
  - destruct (Nat.le_gt_cases (Nat.min (stop g) (wrote_ t)) z) as [X|X]; [exact X|exfalso]. apply no_msg. exact (DM_short _ _ _ _ _ _ P G X).
Qed.
Theorem no_desync_core : Core (Wire t).
Proof.
  apply (hop_core _ _ _ So _ _ R).
  - intros a n f I. destruct (got_right t [] a n f (eq_sym (app_nil_r t)) I) as (i & y & Y & A & B & C & _). exists y. split; [exact (nth_error_In _ _ Y)|auto].
  - intros i a z p I Lz. destruct (took_file _ _ _ _ I) as (f & s & J). pose proof (file_out _ _ _ _ _ _ _ _ _ _ R J) as Lw. pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ R) _ _ _ (file_took _ _ _ _ _ _ J)) as Z. destruct (gen_at _ _ _ So _ _ p R ltac:(lia)) as (g & l & s' & G & Lp).
    unfold Rests. rewrite (one_label _ _ _ So _ _ _ _ R (gives_in _ _ _ _ G) Lp). pose proof (H_reply_out t _ _ _ G) as P. pose proof (H_used t _ _ _ _ _ p J Lz) as U.
    pose proof (gen_low _ _ _ So _ _ _ R (gives_in _ _ _ _ G)) as Lo. destruct (nth_error (bk_back (book_of t)) (ri_at g)) as [[[a0 n]|]|] eqn:N; [| |apply nth_error_None in N; lia].
    + exists a0, n. split; [reflexivity|]. destruct (back_from _ _ _ _ N) as (t1 & t2 & f1 & E & K). destruct (got_right _ _ _ _ _ E K) as (j & y & Y & At & Le & _ & Py). subst a0.
      assert (i = j) as ->. { destruct (Nat.eq_dec i j) as [X|X]; [exact X|exfalso]. apply No. right. left. exists false, (ri_at g), (Nat.min (stop g) (wrote_ t)), Open_, p, (true, qi_at y), j, i. split; [exact P|]. split; [lia|]. split; [exact (H_made t _ _ _ _ _ G N)|]. split; [exact (H_asked t _ _ Y)|]. split; [exact U|auto]. }
      intros q Lq. exists y. split; [exact Y|]. lia.
    + exfalso. apply No. right. right. left. refine (DA_none _ _ _ _ _ _ _ P _ (H_unasked t _ _ _ G N) U). lia.
  - intros g l s i a z f s' I J M. exact (read_right _ _ _ _ _ _ _ _ I J M).
  - intros g s i z s' I J Lz. destruct (Bool.bool_dec s s') as [X|X]; [exact X|exfalso]. apply No. right. right. right. exists (false, ri_at g), (fate_of true s), (fate_of true s'). split; [exact (H_then_s t _ _ _ I)|]. split; [exact (H_then_c t _ _ _ _ _ J Lz)|]. destruct s, s'; try discriminate; now destruct X.
Qed.
End Run_.
(** The core is broken only where there is a desync. *)
Theorem violation_real t b : Run t b -> ~ Core (Wire t) -> ~ ~ Desync (deeds1 t).
Proof. intros R N D. exact (N (no_desync_core _ _ R D)). Qed.
(** And wherever there is one. *)
Section Back.
Variables (t : list xev) (b : cconn * sconn).
Hypothesis R : Run t b.
Hypothesis C : Core (Wire t).
Lemma put_reply a z e : deeds1 t (Put false a z e) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ z <= stop g /\ e <> Cut /\ (z = Nat.min (stop g) (wrote_ t) \/ Framed g /\ z = stop g /\ e = Over) /\ (e = Over -> z = stop g \/ z = wrote_ t).
Proof. intros H. inversion H as [| | |g l s I F|g l s I|g l s I F Sh| | | | | |]; subst; exists g, l, s; (split; [exact I|]); (split; [reflexivity|]); (split; [lia|]); (split; [discriminate|]); (split; [auto|]); try discriminate; intros _; lia. Qed.
Theorem desync_out : ~ Desync (deeds1 t).
Proof.
  destruct (core_hop _ _ _ So _ _ R C) as (B & H & En & Ou). destruct (filed _ _ _ _ _ R) as (_ & Fk & _).
  assert (Rq : forall a z e a' z' v, deeds1 t (Put true a z e) -> deeds1 t (Got true a' z' v) -> Nat.max a a' < Nat.min z z' \/ a <= a' < z -> a = a' /\ z' <= z /\ (v = true -> z' = z) /\ e = Over).
  { intros a z e a' z' v P G M. inversion P as [i y N| | | | | | | | | | |]; subst. inversion G as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst a' z' v. pose proof R as R0. pose proof B as B0. rewrite E in R0, B0. pose proof (boundary_back _ _ _ (so_head _ So) t1 t2 b R0 B0) as B1.
    destruct (B1 _ _ _ I) as (y' & Y' & At & Le & Al). apply In_nth_error in Y' as (j & Y'). assert (N' : nth_error (begun t) j = Some y') by (rewrite E, begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y').
    destruct (whole_front _ _ _ _ _ _ R0) as (b1 & R1). destruct (proj2 (begun_place _ _ _ _ _ R1) _ _ Y') as (_ & _ & Ps).
    assert (i = j) as <-. { apply (of_one _ _ _ _ _ (Nat.max (qi_at y) a0) _ _ R); [exists y|exists y']; (split; [assumption|lia]). }
    rewrite N in N'. injection N' as <-. split; [exact At|]. split; [lia|]. split; [|reflexivity]. intros ->. specialize (Al eq_refl). lia. }
  assert (Rs : forall a z e a' z' v, deeds1 t (Put false a z e) -> deeds1 t (Got false a' z' v) -> Nat.max a a' < Nat.min z z' -> a = a' /\ z <= z' /\ (e = Over -> z' <= z) /\ e <> Cut).
  { intros a z e a' z' v P G M. destruct (put_reply _ _ _ P) as (g & l & s & I & <- & Le & Ne & Z & Ov). inversion G as [| | | | | | | | |i a0 z0 f s' J Lz| |]; subst a' z' v. destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (A1 & _ & A3 & A4). split; [exact A1|].
    split; [destruct Z as [->|(F & -> & _)]; [exact A4|specialize (A3 F); lia]|]. split; [|exact Ne]. intros Eo. destruct (Ov Eo) as [->| ->]; [exact (end_in _ _ _ So _ _ _ _ _ _ _ _ _ _ R En I J ltac:(lia))|exact (file_out _ _ _ _ _ _ _ _ _ _ R J)]. }
  assert (Us : forall g l s p i, In (g, l, s) (gives_ t) -> ri_at g <= p < stop g -> deeds1 t (Used (false, p) i) -> exists a n y, nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y)).
  { intros g l s p i I Lp U. inversion U as [| | | | | | | | | |i0 a z f s' p0 J Lz|]; subst. destruct (H i a z p (file_took _ _ _ _ _ _ J) Lz) as (a0 & n & N & Al). rewrite (one_label _ _ _ So _ _ _ _ R (gives_in _ _ _ _ I) Lp) in N. destruct (Al a0 ltac:(lia)) as (y & Y & Ly). exists a0, n, y. auto. }
  intros [D|[D|[D|D]]].
  - assert (Gz : forall a z v, deeds1 t (Got false a z v) -> a < z) by (intros a z v G; inversion G; subst; assumption).
    assert (Gy : forall a z v, deeds1 t (Got true a z v) -> a <= z) by (intros a z v G; inversion G; subst; lia).
    destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct l.
    + destruct (Rq _ _ _ _ _ _ P G ltac:(lia)). lia.
    + pose proof (Gz _ _ _ G). destruct (Rs _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Rq _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Rs _ _ _ _ _ _ P G ltac:(lia)). lia.
    + pose proof (Gy _ _ _ G). destruct (Rq _ _ _ _ _ _ P G ltac:(lia)) as (_ & _ & Q & _). specialize (Q eq_refl). lia.
    + pose proof (Gz _ _ _ G). destruct (Rs _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Rq _ _ _ _ _ _ P G ltac:(lia)). lia.
    + destruct (Rs _ _ _ _ _ _ P G ltac:(lia)) as (_ & _ & Q & _). specialize (Q eq_refl). lia.
    + destruct (Rq _ _ _ _ _ _ P G ltac:(lia)) as (_ & _ & _ & Q). discriminate Q.
    + destruct (put_reply _ _ _ P) as (_ & _ & _ & _ & _ & _ & Q & _). now apply Q.
  - destruct D as (l & a & z & e & p & q & n & n' & P & Lp & Md & Ak & U & Ne). inversion Md as [| | | | | | |g l0 s a0 n0 I N| | | |]; subst. destruct (put_reply _ _ _ P) as (g' & l' & s' & I' & Ea & Le & _). assert (Eg : (g', l', s') = (g, l0, s)) by (exact (give_same _ _ _ So _ _ _ _ R I' I Ea)). injection Eg as -> -> ->.
    destruct (Us _ _ _ p _ I ltac:(lia) U) as (a1 & n1 & y & N1 & Y & Ly). rewrite N in N1. injection N1 as -> ->. inversion Ak as [|i y' Y'| | | | | | | | | |]; subst. pose proof (proj2 (begun_place _ _ _ _ _ R) _ _ Y') as (_ & _ & Ps). apply Ne. apply (of_one _ _ _ _ _ (qi_at y') _ _ R); [exists y'|exists y]; (split; [assumption|lia]).
  - destruct D as [m q n n' Md Ak U Ne|l a z e p n P Lp Mu U|m r0 q q' q0 P|m r0 q q' P|m r0 q P]; try (inversion P; fail).
    + inversion Md as [| | | | | | |g l0 s a0 n0 I N| | | |]; subst. pose proof (gen_some _ _ _ _ _ _ R (gives_in _ _ _ _ I)) as Lg.
      destruct (Us _ _ _ (ri_at g) _ I ltac:(lia) U) as (a1 & n1 & y & N1 & Y & Ly). rewrite N in N1. injection N1 as -> ->. inversion Ak as [|i y' Y'| | | | | | | | | |]; subst. pose proof (proj2 (begun_place _ _ _ _ _ R) _ _ Y') as (_ & _ & Ps). apply Ne. apply (of_one _ _ _ _ _ (qi_at y') _ _ R); [exists y'|exists y]; (split; [assumption|lia]).
    + inversion Mu as [| | | | | | | |g l0 s I N| | |]; subst. destruct (put_reply _ _ _ P) as (g' & l' & s' & I' & Ea & Le & _). assert (Eg : (g', l', s') = (g, l0, s)) by (exact (give_same _ _ _ So _ _ _ _ R I' I Ea)). injection Eg as -> -> ->.
      destruct (Us _ _ _ p _ I ltac:(lia) U) as (a1 & n1 & y & N1 & _). rewrite N in N1. discriminate N1.
  - destruct D as (m & x & y & A & A' & Ne). inversion A as [| | | | | |g l s I| | | | |]; subst. inversion A' as [| | | | | | | | | | |i a z f s' J Lz]; subst. pose proof (gen_some _ _ _ _ _ _ R (gives_in _ _ _ _ I)) as Lg.
    destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (_ & -> & _). destruct f; [|now apply Ne]. apply Ne. rewrite (Ou _ _ _ _ _ I J Lz). reflexivity.
Qed.
End Back.
(** The two are the same in every execution. *)
Theorem core_is_no_desync t b : Run t b -> (Core (Wire t) <-> ~ Desync (deeds1 t)).
Proof. intros R. split; [exact (desync_out _ _ R)|exact (no_desync_core _ _ R)]. Qed.
End Sound.
