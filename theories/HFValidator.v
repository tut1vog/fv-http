(** * HF-II-C, validators (HF69, RFC 9110 §8.8)

    What the conditions, the ranges and the combining of parts take for
    granted when they compare validators ([HFConditional.StrongEq],
    [Client206.combinable], [HFPartial.h_date]) is a duty of the origin
    server that makes them.  Here it is said over all the states a
    resource goes through, and the use follows from the duty.

    - [TagsMarked]: a tag that is not marked weak identifies the data;
      [strong_same], [parts_same], [no_lost_update];
    - [WeakGroups]: what a weak tag promises;
    - [LastMod], [LmStrong]: when Last-Modified is as good
      ([lm_strong_same]), and that it is not otherwise ([same_second]);
    - [LastModSent], [TagSent]: when a server sends them, and with which
      value. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Cache CacheMore Origin Client206 Server HFContext HFConditional HFProcessing HFStatus HFMethod HFField HFPartial HFGenerate.
Import ListNotations.

(** ** Entity tags (§8.8.1, §8.8.3) *)
Section Tags.
Context {St : Type} (A : app St).
Variable Past : St -> Prop.   (* the states of the server, over all time *)
(** [p] is or was a representation of [u].  Several may be so at one time
    ([HFMethod.app] shows the selected one); then the states differ in
    what is selected. *)
Definition Version (u : bytes) (p : repr) : Prop := exists s, Past s /\ a_cur A s u = Some p.
(** §8.8.3: a tag without the characteristics of a strong validator MUST
    be marked weak; so one that is not has them: it is unique across all
    versions of all representations, but for those with the same data. *)
Definition TagsMarked (u : bytes) : Prop := forall p p' e e', Version u p -> Version u p' ->
  tag_of (p_fields p) = Some e -> tag_of (p_fields p') = Some e' -> StrongEq e e' -> p_data p = p_data p'.
(** §8.8.1 SHOULD: a weak tag changes when the old representation is not
    acceptable as a substitute; [good p p'] is the owner's judgement. *)
Definition WeakGroups (good : repr -> repr -> Prop) (u : bytes) : Prop := forall p p' e e', Version u p -> Version u p' ->
  tag_of (p_fields p) = Some e -> tag_of (p_fields p') = Some e' -> WeakEq e e' -> good p p'.

Lemma tag_kept p r e : ValidatorsOf p r -> tag_of (rfields r) = Some e -> tag_of (p_fields p) = Some e.
Proof.
  intros V T. destruct (V s_etag (or_introl eq_refl)) as [N|E]; unfold tag_of, values in *; [rewrite N in T; discriminate T|]. rewrite <- E. exact T.
Qed.
(** Two answers to GET with the same strong tag have the same content,
    whatever happened between them. *)
Theorem strong_same lv u s q s1 r e s' q' s1' r' e' : TagsMarked u -> Past s -> Past s' ->
  req_method q = s_GET -> a_target A q = u -> Effect A lv s q s1 r -> status r = 200 -> tag_of (rfields r) = Some e ->
  req_method q' = s_GET -> a_target A q' = u -> Effect A lv s' q' s1' r' -> status r' = 200 -> tag_of (rfields r') = Some e' ->
  strong_cmp e e' = true -> rbody r = rbody r'.
Proof.
  intros T P P' M U E Z G M' U' E' Z' G' C. destruct (get_200 A lv s q s1 r M E Z) as (p & K & B & V). destruct (get_200 A lv s' q' s1' r' M' E' Z') as (p' & K' & B' & V').
  rewrite B, B'. rewrite U in K. rewrite U' in K'. apply (T p p' e e'); [exists s; auto|exists s'; auto|exact (tag_kept _ _ _ V G)|exact (tag_kept _ _ _ V' G')|].
  unfold strong_cmp in C. rewrite !andb_true_iff, !negb_true_iff in C. destruct C as [[C1 C2] C3]. apply bytes_eqb_eq in C3. repeat split; assumption.
Qed.
(** §15.3.7.3: pieces taken at different times are pieces of one
    representation if they have the same strong tag; this is what
    [HFPartial.joined_true] starts from. *)
Theorem parts_same u p p' (a b : partial) last200 : TagsMarked u -> Version u p -> Version u p' ->
  tag_of (pt_fields a) = tag_of (p_fields p) -> tag_of (pt_fields b) = tag_of (p_fields p') ->
  true_piece (p_data p) (pt_piece a) -> true_piece (p_data p') (pt_piece b) -> MayCombine a b ->
  p_data p = p_data p' /\ true_piece (p_data p) (pt_piece (joined last200 a b true)).
Proof.
  intros T V V' E E' K K' C. assert (D : p_data p = p_data p').
  { unfold MayCombine, combinable in C. rewrite E, E' in C. destruct (tag_of (p_fields p)) as [e|] eqn:X; [|discriminate C]. destruct (tag_of (p_fields p')) as [e'|] eqn:Y; [|discriminate C].
    apply (T p p' e e' V V' X Y). rewrite !andb_true_iff in C. destruct C as [[C _] _]. unfold strong_cmp in C. rewrite !andb_true_iff, !negb_true_iff in C. destruct C as [[C1 C2] C3]. apply bytes_eqb_eq in C3. repeat split; assumption. }
  split; [exact D|]. apply (joined_true (p_data p) last200 a b true C K). rewrite D. exact K'.
Qed.
(** §13.1.1: a condition that names the strong tag of what the client has
    seen holds only while the data is what it has seen. *)
Theorem no_lost_update u seen now e e' : TagsMarked u -> Version u seen -> Version u now -> tag_of (p_fields seen) = Some e -> tag_of (p_fields now) = Some e' ->
  StrongEq e e' -> p_data now = p_data seen.
Proof. intros T V V' E E' C. symmetry. exact (T seen now e e' V V' E E' C). Qed.
End Tags.

(** ** Last-Modified as a validator (§8.8.2.2)

    A resource over time, in ticks finer than a second: [ch t], it
    changed at [t]; [sec t], the second of [t] on the server's clock. *)
Record history := mkHistory {
  h_data : nat -> bytes;
  h_ch : nat -> Prop;
  h_sec : nat -> nat;
  h_still : forall a b, a <= b -> (forall c, a < c <= b -> ~ h_ch c) -> h_data a = h_data b;
  h_clock : forall a b, a <= b -> h_sec a <= h_sec b
}.
(** [l] is the Last-Modified time at [t]: the second of the last change. *)
Definition LastMod (h : history) (t l : nat) : Prop := exists c, c <= t /\ h_ch h c /\ h_sec h c = l /\ forall x, c < x <= t -> ~ h_ch h x.
(** The three ways to deduce that it is strong.  Of a client or a cache
    with an entry of Date [d], [clock]: it has reason to believe that Date
    and Last-Modified are by the same clock, or far enough apart. *)
Inductive LmStrong (h : history) (t l : nat) : Prop :=
| LS_origin : (forall c c', h_ch h c -> h_ch h c' -> h_sec h c = l -> h_sec h c' = l -> c = c') -> LmStrong h t l
| LS_entry d : h_sec h t = d -> l + 1 <= d -> LmStrong h t l.
(** Then the same time later means the same data. *)
Theorem lm_strong_same h t t' l : t <= t' -> LastMod h t l -> LastMod h t' l -> LmStrong h t l -> h_data h t = h_data h t'.
Proof.
  intros L (c & C1 & C2 & C3 & C4) (c' & D1 & D2 & D3 & D4) S.
  assert (K : c' <= t). { destruct S as [U|d E G]; [rewrite (U c' c D2 C2 D3 C3); exact C1|]. destruct (Nat.le_gt_cases c' t) as [K|K]; [exact K|exfalso]. pose proof (h_clock h t c' (Nat.lt_le_incl _ _ K)). lia. }
  apply h_still; [exact L|]. intros x X. apply D4. lia.
Qed.
(** Otherwise it may not: two changes in one second, and an answer between
    them, whose Date is its Last-Modified. *)
Definition twice : history.
Proof.
  refine (mkHistory (fun t => if t =? 0 then [x61] else [x62]) (fun t => t <= 1) (fun _ => 5) _ _).
  - intros a b L H. destruct a as [|a]; destruct b as [|b]; try reflexivity; [exfalso; apply (H 1); lia|lia].
  - intros a b _. apply le_n.
Defined.
Example same_second : LastMod twice 0 5 /\ LastMod twice 1 5 /\ h_data twice 0 <> h_data twice 1 /\ ~ LmStrong twice 0 5.
Proof.
  assert (A : LastMod twice 0 5) by (exists 0; cbn; repeat split; lia). assert (C : LastMod twice 1 5) by (exists 1; cbn; repeat split; lia).
  assert (D : h_data twice 0 <> h_data twice 1) by discriminate. split; [exact A|]. split; [exact C|]. split; [exact D|]. intros S. exact (D (lm_strong_same _ _ _ _ (Nat.le_0_l 1) A C S)).
Qed.

(** ** Generation (§8.8.2.1, §8.8.3.1)

    [meta]: when the representation last changed, as far as the server can
    say; [assigned]: another system, with a clock, has set it. *)
Record LastModSent (lv : level) (k : clock) (assigned : bool) (meta : option civil) (fs : list field) : Prop := mkLastModSent {
  lm_none : k = NoClock -> assigned = false -> field_values s_last_modified fs = [];
  lm_value : forall v, In v (field_values s_last_modified fs) -> exists m t, meta = Some m /\ v = imf_render t /\ civil_ok t = true /\
    to_seconds t = match k with Clock _ b => Nat.min (to_seconds m) (to_seconds b) | NoClock => to_seconds m end;   (* never after the Date *)
  lm_one : length (field_values s_last_modified fs) <= 1;
  lm_sent : lv = Should -> meta <> None -> k <> NoClock \/ assigned = true -> field_values s_last_modified fs <> []
}.
Definition lm_stamp (k : clock) (assigned : bool) (meta : option civil) : list field :=
  match meta with
  | None => []
  | Some m => match k with
      | Clock _ b => [(s_last_modified, imf_render (if to_seconds m <=? to_seconds b then m else b))]
      | NoClock => if assigned then [(s_last_modified, imf_render m)] else []
      end
  end.
Theorem lm_stamp_ok k assigned meta : ClockOk k -> (forall m, meta = Some m -> civil_ok m = true) -> LastModSent Should k assigned meta (lm_stamp k assigned meta).
Proof.
  intros K M. destruct meta as [m|]; [specialize (M m eq_refl)|split; cbn; try congruence; try contradiction; auto].
  destruct k as [|a b]; cbn [lm_stamp].
  - destruct assigned; (split; [cbn; congruence| |cbn; lia|cbn; intros _ _ [H|H]; congruence]); intros v I; [|destruct I]. destruct I as [<-|[]]. exists m, m. auto.
  - split; [discriminate| |cbn; lia|cbn; discriminate]. intros v [<-|[]]. destruct (to_seconds m <=? to_seconds b) eqn:E; [apply Nat.leb_le in E|apply Nat.leb_gt in E]; [exists m, m|exists m, b]; repeat split; auto; try (rewrite Nat.min_l; lia); [exact (proj1 K)|rewrite Nat.min_r; lia].
Qed.
(** So a recipient never sees a change after the Date. *)
Theorem lm_before_date lv k assigned meta fs a b v : LastModSent lv k assigned meta fs -> k = Clock a b -> In v (field_values s_last_modified fs) ->
  exists t, v = imf_render t /\ to_seconds t <= to_seconds b.
Proof. intros L -> I. destruct (lm_value _ _ _ _ _ L v I) as (m & t & _ & E & _ & X). exists t. split; [exact E|]. rewrite X. apply Nat.le_min_r. Qed.
(** [found]: the tag the server can determine, with whether its making has
    the characteristics of a strong validator. *)
Record TagSent (lv : level) (found : option (bytes * bool)) (fs : list field) : Prop := mkTagSent {
  tg_value : forall v, In v (field_values s_etag fs) -> exists o st, found = Some (o, st) /\ exists w, v = etag_render (mkEtag w o) /\ (st = false -> w = true);
  tg_one : length (field_values s_etag fs) <= 1;
  tg_sent : lv = Should -> found <> None -> field_values s_etag fs <> []
}.
Theorem tag_stamp_ok found : TagSent Should found (match found with Some (o, st) => [(s_etag, etag_render (etag_gen st o))] | None => [] end).
Proof.
  destruct found as [[o st]|]; (split; [|cbn; lia|cbn; congruence]); [|intros v []]. intros v [<-|[]]. exists o, st. split; [reflexivity|]. exists (negb st). split; [reflexivity|intros ->; reflexivity].
Qed.
