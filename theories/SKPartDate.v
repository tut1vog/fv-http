(** * SK-Q7-E3-C2 (file SKPartDate): dates in the place of strong tags, and a
      date as the evidence that a response is later than a write (T139, T140)

    RFC 9110 §8.8.2.2 says when Last-Modified is a strong validator.  Here is
    what follows from it, and from what.
    - [Since]: what a true Last-Modified says: since that second the content
      did not change, for all requests that select the same representation;
    - [Told_after]: the condition that HF has ([HFCacheRangeUnion.strong],
      [HFCacheValidateUpdate.strong_time], see [told_strong], [told_time]) on
      the fields: Date is at least one second after Last-Modified.  What HF
      calls confidence in the clocks is [Tells_dates]: the origin's Date is
      not ahead of the clock that gives Last-Modified;
    - [dates_agree]: two responses with one Last-Modified have one content, if
      the earlier one is [Told_after].  The date of the later one does not
      matter;
    - [checked_date]: a 304 to If-Modified-Since with that Last-Modified says
      that the content is still the same;
    - [dated_body], [dated_octet], [dated_whole]: parts that are put together
      ([SKPart.one_body], [SKPart.merged_whole], with dates for tags).  All
      parts but the last one made need the date, and the client does not know
      which that is;
    - [SKPartDateEx]: without the second, with a Date from a clock that is
      ahead, or for two representations of one resource, one Last-Modified
      goes with two contents.  The last one is a difference from tags: a
      strong tag tells representations of one resource apart (§8.8.3), a date
      does not;
    - [making_later], [making_after]: for T140: a Date that is later than the
      Date of the answer to a write, both from the origin's clock, says that
      the response was made after the write, pushed or not; and then the
      answer that a cache gives is of a time after the write.

    [SKPartRun] has strong tags only ([No_dates]): the theorems on dates are
    of sets of responses, not of runs of a cache.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFUri HFOrigin Conditional Range Cache CacheMore Origin HFContext HFStatus HFMultipart HFReceive HFCacheRange HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheValidate HFCacheValidateUpdate SKReuse SKCacheRun SKCacheGrant SKPart SKPartRun.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition modified (cfg : cache_cfg) (fs : list field) : option nat := cache_date_field cfg s_last_modified fs.
Definition dated (cfg : cache_cfg) (fs : list field) : option nat := cache_date_field cfg s_date fs.
Definition Told_after (cfg : cache_cfg) (fs : list field) (l : nat) : Prop := modified cfg fs = Some l /\ exists d, dated cfg fs = Some d /\ l < d.
Lemma told_strong cfg x l : strong cfg x (VDate l) <-> Told_after cfg (headers (fragment x)) l /\ confident x = true.
Proof. unfold strong, Told_after, modified, dated. split; [intros (A & d & B & C & D); eauto|intros ((A & d & B & C) & D); eauto]. Qed.
Lemma told_time cfg sure fs : strong_time cfg sure fs = true <-> sure fs = true /\ exists l, Told_after cfg fs l.
Proof.
  unfold strong_time, Told_after, modified, dated. destruct (cache_date_field cfg s_last_modified fs) as [l|]; [|split; [discriminate|intros (_ & l & E & _); discriminate E]].
  destruct (cache_date_field cfg s_date fs) as [d|]; [|split; [discriminate|intros (_ & ? & _ & d & E & _); discriminate E]]. rewrite andb_true_iff, Nat.leb_le. split.
  - intros (A & B). split; [exact A|]. exists l. split; [reflexivity|]. exists d. auto.
  - intros (A & l' & E & d' & E' & L). injection E as <-. injection E' as <-. auto.
Qed.

Section Dates.
Variable W : world.
Variable year : nat.
Variable cfg : cache_cfg.
(** The origin's clock: seconds, for the moments of the world. *)
Variable sec : nat -> nat.
(** The two requests select one representation of one resource. *)
Variable Sel : request -> request -> Prop.
Definition Since (t : nat) (q : request) (l : nat) : Prop := forall t' q' r r', t' <= t -> l < sec t' -> Sel q' q -> W t' q' = Some r' -> W t q = Some r -> sh_body r' = sh_body r.
(** The time of the last change is true. *)
Definition Dated_world : Prop := forall t q r l, W t q = Some r -> r_lm (sh_rep r) = Some l -> Since t q l.
(** The origin says that time, and a Date that is not in the future. *)
Definition Tells_dates (t : nat) (q : request) (a : resp) : Prop := (forall r l, W t q = Some r -> modified cfg (rfields a) = Some l -> r_lm (sh_rep r) = Some l) /\ (forall d, dated cfg (rfields a) = Some d -> d <= sec t).
Hypothesis True_dates : Dated_world.

Theorem dates_agree t t' q q' a a' r r' l : t' <= t -> Sel q' q -> W t q = Some r -> W t' q' = Some r' -> Tells_dates t q a -> Tells_dates t' q' a' -> modified cfg (rfields a) = Some l -> Told_after cfg (rfields a') l -> sh_body r' = sh_body r.
Proof. intros L S E E' (M & _) (_ & D) Ml (_ & d & Ed & Ld). specialize (D _ Ed). apply (True_dates _ _ _ _ E (M _ _ E Ml) t' q' r r' L); [lia|exact S|exact E'|exact E]. Qed.
(** The 304 is made later than the stored response, and its request has no
    other condition. *)
Theorem checked_date t t' q q' a' r r' l : t' <= t -> Sel q' q -> W t q = Some r -> W t' q' = Some r' -> Tells_dates t' q' a' -> Told_after cfg (rfields a') l ->
  parse_conds year (req_fields q) = mkConds None None None (Some l) None false -> Warrants year q r -> sh_body r' = sh_body r.
Proof.
  intros L S E E' (_ & D) (_ & d & Ed & Ld) P Wa. unfold Warrants in Wa. rewrite P in Wa. cbn in Wa. unfold ims_step, step5 in Wa. cbn in Wa. rewrite andb_false_r in Wa. destruct (r_lm (sh_rep r)) as [m|] eqn:M; [|discriminate Wa].
  destruct (_ && (m <=? l)) eqn:K; [|discriminate Wa]. apply andb_true_iff in K as [_ K]. apply Nat.leb_le in K. specialize (D _ Ed). apply (True_dates _ _ _ _ E M t' q' r r' L); [lia|exact S|exact E'|exact E].
Qed.

(** ** Parts, as in [SKPart] *)
Definition Dated_part (l : nat) (s : source) : Prop := Tells_dates (so_at s) (so_ask s) (so_made s) /\ Told_after cfg (rfields (so_has s)) l.
Lemma dated_made s l : Fine W year s -> Dated_part l s -> Told_after cfg (rfields (so_made s)) l.
Proof. intros (_ & (_ & F & _) & _) (_ & D). rewrite <- F. exact D. Qed.
Theorem dated_body lm l : l <> [] -> (forall s, In s l -> Fine W year s /\ Dated_part lm s) -> (forall s s', In s l -> In s' l -> Sel (so_ask s) (so_ask s')) -> exists b, forall s, In s l -> (exists r, W (so_at s) (so_ask s) = Some r /\ sh_body r = b) /\ Forall (true_piece b) (so_ps s).
Proof.
  intros N H Sl. destruct l as [|s0 l]; [now destruct N|]. pose proof (or_introl eq_refl : In s0 (s0 :: l)) as I0. destruct (H s0 I0) as (F0 & D0). pose proof F0 as (T0 & R0 & Rd0 & G0 & C0). destruct (read_true _ _ _ _ _ _ _ _ T0 R0 Rd0 G0 C0) as (r0 & E0 & _). exists (sh_body r0). intros s I.
  destruct (H s I) as (F & D). pose proof F as (T & R & Rd & G & C). destruct (read_true _ _ _ _ _ _ _ _ T R Rd G C) as (r & E & _ & P & _). pose proof (dated_made _ _ F0 D0) as M0. pose proof (dated_made _ _ F D) as M.
  assert (Q : sh_body r = sh_body r0).
  { destruct (Nat.le_ge_cases (so_at s) (so_at s0)) as [L|L]; [exact (dates_agree _ _ _ _ _ _ _ _ _ L (Sl _ _ I I0) E0 E (proj1 D0) (proj1 D) (proj1 M0) M)|symmetry; exact (dates_agree _ _ _ _ _ _ _ _ _ L (Sl _ _ I0 I) E E0 (proj1 D) (proj1 D0) (proj1 M) M0)]. }
  split; [exists r; auto|]. rewrite <- Q. exact P.
Qed.
Theorem dated_octet lm l : (forall s, In s l -> Fine W year s /\ Dated_part lm s) -> (forall s s', In s l -> In s' l -> Sel (so_ask s) (so_ask s')) -> forall s, In s l -> exists r, W (so_at s) (so_ask s) = Some r /\ forall i v, has_byte (held l) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros H Sl s I. destruct (dated_body lm l ltac:(intros ->; destruct I) H Sl) as (b & B). destruct (B _ I) as ((r & E & <-) & _). exists r. split; [exact E|]. apply held_true. intros s' I'. exact (proj2 (B _ I')).
Qed.
Theorem dated_whole lm l s0 d : (forall s, In s l -> Fine W year s /\ Dated_part lm s) -> (forall s s', In s l -> In s' l -> Sel (so_ask s) (so_ask s')) -> In s0 l -> Told s0 (len d) -> (so_end s0 = false -> status (so_has s0) = 206 -> values s_content_range (so_has s0) <> []) ->
  (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 d] i v) -> forall s, In s l -> exists r, W (so_at s) (so_ask s) = Some r /\ d = sh_body r.
Proof.
  intros H Sl I0 T M C s I. destruct (dated_body lm l ltac:(intros ->; destruct I) H Sl) as (b & B). destruct (told_made _ _ _ _ (proj1 (H _ I0)) T M) as (r0 & E0 & L). destruct (B _ I0) as ((r0' & E0' & Q) & _). rewrite E0 in E0'. injection E0' as <-. rewrite Q in L.
  destruct (B _ I) as ((r & E & Qr) & _). exists r. split; [exact E|]. rewrite Qr. apply (all_there _ (held l)); [|exact C|exact L]. apply held_true. intros s' I'. exact (proj2 (B _ I')).
Qed.

(** ** A date and a write *)
(** [dw]: a second that is not before the write, such as the Date of the
    answer to it, if that Date is not behind. *)
Hypothesis Forward : forall t t', t <= t' -> sec t <= sec t'.
Theorem making_later tw dw t q a d : sec tw <= dw -> Tells_dates t q a -> dated cfg (rfields a) = Some d -> dw < d -> tw < t.
Proof. intros L (_ & D) E Ld. specialize (D _ E). destruct (le_lt_dec t tw) as [K|K]; [|exact K]. specialize (Forward _ _ K). lia. Qed.

(** In a run of a cache ([SKPartRun]): the time of any making of any response
    of the group will do for the whole answer. *)
Section Run.
Context {X : Type}.
Variable Saw : X -> exch -> bool -> Prop.
Variable Window : X -> nat -> Prop.
Variable rl : rules.
Variable sure : list field -> bool.
Variable reg : registry.
Variable strict : bool.
Variable cap : capability.
Variable Made : request -> nat -> resp -> Prop.
Variable Asked_by : X -> Prop.
Hypothesis True_ : forall q t a, Made q t a -> True_all W year t q a.
Hypothesis Own : forall x ex e, Saw x ex e -> Owned_part Made Asked_by x ex e.
Hypothesis Strong_ : Strong_res W.
Hypothesis No_dates : forall fs, sure fs = false.
Hypothesis Same_uri : forall u v, same_target rl u v -> u = v.
Theorem any_making past t0 t c w obs G out g z m a : prun Saw rl sure reg strict cap past t0 c -> t0 <= t -> PGrant Window rl strict past t c w obs G out g -> Body_get G -> In z (bits G) -> Made (x_ask (b_ex z)) m a -> Received a (b_ans z) (b_end z) ->
  exists s, W m (x_ask (b_ex z)) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof.
  intros R L Gr B I M Rc. pose proof (grant_inv Saw Window rl sure reg strict cap No_dates Same_uri _ _ _ _ _ _ _ _ _ R L Gr) as Iv. pose proof (proj1 (Forall_forall _ _) B) as Gs. destruct (iv_bits _ _ _ _ Iv _ I) as (_ & _ & Tg & Rd). destruct (Rd (Gs _ I)) as (Re & Nr).
  pose proof (True_ _ _ _ M) as T. destruct (read_true _ _ _ _ _ _ _ _ T Rc Re (proj1 (Gs _ I)) (proj2 (Gs _ I))) as (r & E & Te & F & _). exists r. split; [exact E|].
  assert (A : forall y, In y (bits G) -> Forall (true_piece (sh_body r)) (b_ps y) /\ forall n, Told_of y n -> n = len (sh_body r)).
  { intros y J. destruct (iv_one _ _ _ _ Iv) as [Mo|(_ & e & K & Tt)].
    - assert (Q : y = z) by (unfold bits in I, J; rewrite Mo in I, J; destruct I as [<-|[]], J as [<-|[]]; reflexivity). subst y. split; [exact F|]. intros n Tn.
      destruct (told_made W year (Source (x_ask (b_ex z)) m a (b_ans z) (b_end z) (b_ps z)) n) as (r' & E' & Q); [|exact Tn|exact Nr|cbn in E'; rewrite E in E'; injection E' as <-; exact Q]. split; [exact T|]. split; [exact Rc|]. split; [exact Re|exact (Gs _ I)].
    - destruct (bit_true _ _ _ _ _ True_ Own _ _ _ _ Iv J (Gs _ J)) as (g' & r' & _ & _ & E' & T' & F' & N'). destruct (iv_bits _ _ _ _ Iv _ J) as (_ & _ & Tg' & _).
      assert (Q : sh_body r' = sh_body r) by exact (Strong_ _ _ _ _ _ _ _ _ Tg' Tg E' E (T' _ (Tt _ J)) (Te _ (Tt _ I)) K). rewrite <- Q. auto. }
  assert (Pl : forall i v, has_byte (pool_of G) i v -> nth_error (sh_body r) i = Some v).
  { apply true_octet. apply Forall_forall. intros p Ip. apply in_flat_map in Ip as (y & Iy & Ip). exact (proj1 (Forall_forall _ _) (proj1 (A _ Iy)) _ Ip). }
  split; [|exact Pl]. intros d (C & y & Iy & Tn). exact (all_there _ _ _ Pl C (proj2 (A _ Iy) _ Tn)).
Qed.
(** T140.  One part with such a Date is enough, for all: the answer is of a
    time after the write, pushed or not, and no promise is looked at. *)
Theorem making_after past t0 t c w obs G out g z tw dw d : (forall q m a, Made q m a -> Tells_dates m q a) -> prun Saw rl sure reg strict cap past t0 c -> t0 <= t -> PGrant Window rl strict past t c w obs G out g -> Body_get G ->
  In z (bits G) -> sec tw <= dw -> dated cfg (rfields (b_ans z)) = Some d -> dw < d ->
  exists m s, tw < m <= t /\ W m (x_ask (b_ex z)) = Some s /\ (forall d, Whole_of G d -> d = sh_body s) /\ forall i v, has_byte (pool_of G) i v -> nth_error (sh_body s) i = Some v.
Proof.
  intros Tr R L Gr B I Lw Ed Ld. pose proof (grant_inv Saw Window rl sure reg strict cap No_dates Same_uri _ _ _ _ _ _ _ _ _ R L Gr) as Iv. destruct (iv_bits _ _ _ _ Iv _ I) as (S & Gt & _). destruct (Own _ _ _ S) as (m & a & M & Rc & Lm & _).
  destruct (any_making _ _ _ _ _ _ _ _ _ _ _ _ R L Gr B I M Rc) as (s & E & H). exists m, s. split; [|split; [exact E|exact H]]. split; [|lia]. apply (making_later tw dw m (x_ask (b_ex z)) a d Lw (Tr _ _ _ M)); [|exact Ld]. destruct Rc as (_ & F & _). unfold b_ans in Ed. now rewrite F in Ed.
Qed.
End Run.
End Dates.
