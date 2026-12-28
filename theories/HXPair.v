(** * HF-X-II (file HXPair): where a mismatch can come from

    [HFXHops] keeps apart who a response was generated for, which one the
    intermediary took, and whom it reached.  Here is what the two
    connections give when each is in order by itself ([InOrder]: the
    conditions of [HXRead.read_gen], on that connection alone):

    - [hand_generated]: a response taken in hand has its generated
      instance, and it was generated for the request it was read for;
    - [delivered_group]: a response is delivered as the answer to the
      request it was generated for downstream;
    - [chain]: so of the way from the request a response was made for to
      the request it is delivered as the answer to, one link is left that
      the connections say nothing of: the intermediary gave, for request
      [ri_group x], a response from connection [h_conn h], request
      [h_for h].  Whether the latter was made of the former
      ([HFXHops.SentFor]) is its own doing: [HFXPairEx.crossed].

    [InOrder] is not in the execution: without it the client may take for
    an answer octets that are no generated response
    ([HXRead.cross_apart]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Spec Response HFServerConn HFClientConn HFConn HFMulti SOResp HFXRun HFXInst HFXProxy HFXHops HXRead.
Import ListNotations.

Set Default Goal Selector "!".

Record InOrder (t : list xev) (k : cconn) (s : sconn) : Prop := { io_steady : SteadyT t; io_framed : Framings k s; io_reads : reads k }.

Lemma read_at c d t k s y : XRun c d t (k, s) -> InOrder t k s -> In y (reads_in t) -> rd_owner y < c_owner k ->
  exists g, In g (gens t) /\ ri_group g = rd_owner y /\ ri_span g = (rd_from y, rd_to y).
Proof.
  intros R [Sy Fr Rd] I L. assert (X : In (rd_from y, rd_to y) (recs_at (rd_owner y) (jls t))).
  { unfold recs_at. rewrite jls_recs. apply in_map_iff. exists (rd_owner y, rd_from y, rd_to y). split; [reflexivity|]. apply filter_In. split; [|apply Nat.eqb_refl].
    apply in_map_iff. exists y. auto. }
  apply In_nth_error in X as (n & N). destruct (read_gen _ _ _ _ _ R Sy Fr Rd _ _ _ _ L N) as (g & A & B & _ & D). exists g. auto.
Qed.

Section Pair.
Variables (cd cu : ccfg) (sd su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Implicit Types t : list (pev F).
Local Abbreviation Run := (PRun G cu su jfresh).

Theorem hand_generated t s k h n r ku su' : Run t s -> nth_error (picks t) k = Some h -> h_view h = Read n r ->
  nth_error (p_up s) (h_conn h) = Some (ku, su') -> InOrder (up_ev (h_conn h) t) ku su' -> h_for h < c_owner ku ->
  exists g, GeneratedFor cd sd t (h_conn h) g (h_for h) /\ ri_at g = h_at h /\ forall x, In (x, OfHand k) (gives t) -> SelectedByProxy cd sd t (h_conn h) g x.
Proof.
  intros R N V Nu O L. destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R N V) as (e & fin & Nr). apply nth_error_In in Nr.
  destruct (read_at _ _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ Nu) O Nr L) as (g & A & B & D). cbn [rd_owner rd_from rd_to] in *. assert (E : ri_at g = h_at h) by (injection D as D _; exact D).
  exists g. split; [split; assumption|]. split; [exact E|]. intros x I. exists k, h. auto.
Qed.
Theorem delivered_group t s x i kd sd' : Run t s -> p_dn s = (kd, sd') -> InOrder (down_ev t) kd sd' -> i < c_owner kd -> In x (map fst (gives t)) -> DeliveredAs cd sd t x i -> ri_group x = i.
Proof.
  intros R Ep O L I (y & Iy & Es & <-). pose proof (h1_down _ _ _ _ _ _ _ R) as D. rewrite Ep in D. destruct (read_at _ _ _ _ _ _ D O Iy L) as (g & Ig & <- & Eg).
  rewrite (h1_gives _ _ _ _ _ _ _ R) in I. f_equal. apply (one_client _ _ _ _ _ _ _ _ _ y R I Ig Es). symmetry. exact Eg.
Qed.
Theorem chain t s x k h n r i kd sd' ku su' : Run t s -> p_dn s = (kd, sd') -> InOrder (down_ev t) kd sd' -> i < c_owner kd ->
  In (x, OfHand k) (gives t) -> nth_error (picks t) k = Some h -> h_view h = Read n r ->
  nth_error (p_up s) (h_conn h) = Some (ku, su') -> InOrder (up_ev (h_conn h) t) ku su' -> h_for h < c_owner ku -> DeliveredAs cd sd t x i ->
  exists g, GeneratedFor cd sd t (h_conn h) g (h_for h) /\ SelectedByProxy cd sd t (h_conn h) g x /\ DeliveredAs cd sd t x (ri_group x) /\ i = ri_group x.
Proof.
  intros R Ep Od Ld I N V Nu Ou Lu Dl. destruct (hand_generated _ _ _ _ _ _ _ _ R N V Nu Ou Lu) as (g & A & _ & B).
  assert (E : ri_group x = i) by (apply (delivered_group _ _ _ _ _ _ R Ep Od Ld); [apply (in_map fst) in I; exact I|exact Dl]).
  exists g. split; [exact A|]. split; [exact (B _ I)|]. rewrite E. auto.
Qed.
End Pair.
