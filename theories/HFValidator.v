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
      value; never a time after the Date of the message
      ([lm_not_after_date]), and only a tag that can be read ([tag_read]);
    - [Described]: a representation with all that its fields say, made
      ([describe_ok]) and read ([rep_arrives]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache CacheMore Origin Client206 Server SenderRules HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFUri HFVia HFSyntax HFProxy HFTurn HFReceive HFField HFPartial HFExact HFGenerate HFMedia HFRepr.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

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
    with an entry of Date [d]: Date and Last-Modified are by the same clock,
    [h_sec].  That is one of the two reasons §8.8.2.2 lets it go by; the
    other, that they are far enough apart to make a difference between
    clocks unlikely, is not modelled (HF-Q41). *)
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
Theorem same_second : LastMod twice 0 5 /\ LastMod twice 1 5 /\ h_data twice 0 <> h_data twice 1 /\ ~ LmStrong twice 0 5.
Proof.
  assert (A : LastMod twice 0 5) by (exists 0; cbn; repeat split; lia). assert (C : LastMod twice 1 5) by (exists 1; cbn; repeat split; lia).
  assert (D : h_data twice 0 <> h_data twice 1) by discriminate. split; [exact A|]. split; [exact C|]. split; [exact D|]. intros S. exact (D (lm_strong_same _ _ _ _ (Nat.le_0_l 1) A C S)).
Qed.

(** ** Generation (§8.8.2.1, §8.8.3.1)

    [org]: the message origination date, the one moment that both Date and
    Last-Modified go by; a server without a clock has none. *)
Definition Originated (lv : level) (k : clock) (org : option civil) : Prop :=
  match k, org with
  | NoClock, None => True
  | Clock a b, Some o => civil_ok o = true /\ (lv = Should -> to_seconds a <= to_seconds o <= to_seconds b)
  | _, _ => False
  end.
From FvHttp Require HFConditionalInstant.
Lemma modified_valid o m : civil_ok o = true -> civil_ok m = true ->
  civil_ok (HFConditionalInstant.last_modified o m) = true.
Proof.
  unfold HFConditionalInstant.last_modified.
  destruct (HFConditionalInstant.order m o); auto.
Qed.
(** [meta]: when the representation last changed, as far as the server can
    say; [assigned]: another system, with a clock, has set it. *)
Record LastModSent (lv : level) (k : clock) (org : option civil) (assigned : bool) (meta : option civil) (fs : list field) : Prop := mkLastModSent {
  lm_org : Originated lv k org;
  lm_date : forall o d, org = Some o -> In d (field_values s_date fs) -> d = imf_render o;
  lm_none : k = NoClock -> assigned = false -> field_values s_last_modified fs = [];
  lm_value : forall v, In v (field_values s_last_modified fs) -> exists m t, meta = Some m /\ v = imf_render t /\ civil_ok t = true /\
    t = match org with Some o => HFConditionalInstant.last_modified o m | None => m end;   (* a time in the future is replaced *)
  lm_one : length (field_values s_last_modified fs) <= 1;
  lm_sent : lv = Should -> meta <> None -> k <> NoClock \/ assigned = true -> field_values s_last_modified fs <> []
}.
Lemma imf_read y t : civil_ok t = true -> http_date y (imf_render t) = Some (to_seconds t).
Proof.
  intros C. apply http_date_render; [exact C|]. unfold civil_ok in C. rewrite !andb_true_iff in C. destruct C as [[[[[[[C _] _] _] _] _] _] _]. apply Nat.leb_le in C. change (10 ^ 4) with (S 9999). lia.
Qed.
(** MUST NOT be later than the Date of the message, as anyone reads the
    two. *)
Theorem lm_not_after_date lv lv' k org assigned meta st fs v d y : OriginDate lv' k st fs -> LastModSent lv k org assigned meta fs ->
  In v (field_values s_last_modified fs) -> In d (field_values s_date fs) ->
  exists tv td, http_date y v = Some tv /\ http_date y d = Some td /\ tv <= td.
Proof.
  intros O L I J. destruct (lm_value _ _ _ _ _ _ L v I) as (m & t & _ & -> & K & X). pose proof (lm_org _ _ _ _ _ _ L) as G. destruct k as [|a b].
  - rewrite (od_none _ _ _ _ O eq_refl) in J. destruct J.
  - destruct org as [o|]; [|destruct G]. rewrite (lm_date _ _ _ _ _ _ L o d eq_refl J), (imf_read y t K), (imf_read y o (proj1 G)). eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. rewrite X in K |- *.
    apply HFConditionalInstant.order_seconds; [exact K|exact (proj1 G)|apply HFConditionalInstant.no_future].
Qed.
Definition lm_stamp (org : option civil) (assigned : bool) (meta : option civil) : list field :=
  match meta with
  | None => []
  | Some m => match org with
      | Some o => [(s_last_modified, imf_render (HFConditionalInstant.last_modified o m))]
      | None => if assigned then [(s_last_modified, imf_render m)] else []
      end
  end.
Theorem lm_stamp_ok k org assigned meta : Originated Should k org -> (forall m, meta = Some m -> civil_ok m = true) -> LastModSent Should k org assigned meta (lm_stamp org assigned meta).
Proof.
  intros G M. assert (FV : forall v, field_values s_last_modified [(s_last_modified, v)] = [v]) by reflexivity.
  assert (NO : field_values s_last_modified [] = []) by reflexivity.
  assert (ND : field_values s_date (lm_stamp org assigned meta) = []) by (destruct meta as [m|]; [destruct org as [o|]; [|destruct assigned]|]; reflexivity).
  assert (DA : forall o d, org = Some o -> In d (field_values s_date (lm_stamp org assigned meta)) -> d = imf_render o) by (rewrite ND; intros o d _ []).
  destruct meta as [m|]; cbn [lm_stamp] in *.
  2: { split; [exact G|exact DA|rewrite NO; reflexivity|rewrite NO; intros v []|rewrite NO; exact (Nat.le_0_l 1)|intros _ N; destruct (N eq_refl)]. }
  specialize (M m eq_refl). destruct org as [o|]; [|destruct assigned].
  - destruct k as [|a b]; [destruct G|]. split; [exact G|exact DA|discriminate|rewrite FV|rewrite FV; exact (le_n 1)|rewrite FV; discriminate].
    intros v [<-|[]]. exists m. destruct G as [K _]. exists (HFConditionalInstant.last_modified o m).
    repeat split. now apply modified_valid.
  - split; [exact G|exact DA|discriminate|rewrite FV|rewrite FV; exact (le_n 1)|rewrite FV; discriminate]. intros v [<-|[]]. exists m, m. split; [reflexivity|]. split; [reflexivity|]. split; [exact M|reflexivity].
  - destruct k as [|a b]; [|destruct G]. split; [exact G|exact DA|rewrite NO; reflexivity|rewrite NO; intros v []|rewrite NO; exact (Nat.le_0_l 1)|]. intros _ _ [H|H]; [destruct (H eq_refl)|discriminate H].
Qed.
(** [found]: the tag the server can determine, with whether its making has
    the characteristics of a strong validator.  An opaque-tag has only the
    characters of etagc. *)
Record TagSent (lv : level) (found : option (bytes * bool)) (fs : list field) : Prop := mkTagSent {
  tg_value : forall v, In v (field_values s_etag fs) -> exists o st, found = Some (o, st) /\ forallb etagc o = true /\ exists w, v = etag_render (mkEtag w o) /\ (st = false -> w = true);
  tg_one : length (field_values s_etag fs) <= 1;
  tg_sent : lv = Should -> found <> None -> field_values s_etag fs <> []
}.
Definition TagOk (found : option (bytes * bool)) : Prop := forall o st, found = Some (o, st) -> forallb etagc o = true.
Definition tag_stamp (found : option (bytes * bool)) : list field := match found with Some (o, st) => [(s_etag, etag_render (etag_gen st o))] | None => [] end.
Theorem tag_stamp_ok found : TagOk found -> TagSent Should found (tag_stamp found).
Proof.
  intros K. destruct found as [[o st]|]; (split; [|cbn; lia|cbn; congruence]); [|intros v []]. intros v [<-|[]]. exists o, st. split; [reflexivity|]. split; [exact (K o st eq_refl)|]. exists (negb st). split; [reflexivity|intros ->; reflexivity].
Qed.
(** So what was sent is read, with its mark and every octet. *)
Theorem tag_read lv found fs v : TagSent lv found fs -> In v (field_values s_etag fs) ->
  exists o st w, found = Some (o, st) /\ read_etag v = Some (mkEtag w o, []) /\ (st = false -> w = true).
Proof. intros T I. destruct (tg_value _ _ _ T v I) as (o & st & F & K & w & -> & W). exists o, st, w. split; [exact F|]. split; [exact (etag_roundtrip (mkEtag w o) K)|exact W]. Qed.
(** A quote in the tag would end it early: nothing is sent for such a one. *)
Example tag_quote : (forall lv v, ~ TagSent lv (Some ([x61; x22; x62], true)) [(s_etag, v)]) /\ read_etag (etag_render (mkEtag false [x61; x22; x62])) <> Some (mkEtag false [x61; x22; x62], []).
Proof. split; [|vm_compute; discriminate]. intros lv v T. destruct (tg_value _ _ _ T v (or_introl eq_refl)) as (o & st & F & K & _). injection F as <- <-. vm_compute in K. discriminate K. Qed.

(** ** The whole representation

    What the server knows of what it sends; the content is [ab_data] with
    the codings [ab_codings] applied. *)
Record about := mkAbout {
  ab_ci : bytes -> bool;   (* the parameters of its type that are compared without case *)
  ab_type : option media; ab_codings : list bytes; ab_data : bytes; ab_langs : list bytes;
  ab_tag : option (bytes * bool); ab_changed : option civil; ab_assigned : bool
}.
Record Described (lv : level) (C : coders) (k : clock) (org : option civil) (a : about) (has : Prop) (fs : list field) (body : bytes) : Prop := mkDescribed {
  ds_type : CtypeSent lv (ab_ci a) (ab_type a) has fs;
  ds_codings : EncodingSent lv (ab_codings a) fs;
  ds_applied : Applied C (ab_codings a) (ab_data a) body;
  ds_langs : list_elems (field_values s_cl fs) = ab_langs a /\ LanguageSent fs;
  ds_tag : TagSent lv (ab_tag a) fs;
  ds_changed : LastModSent lv k org (ab_assigned a) (ab_changed a) fs
}.
Definition AboutOk (a : about) : Prop :=
  (forall m, ab_type a = Some m -> media_ok m) /\
  Forall (matches token) (ab_codings a) /\ map (coding_name Should) (ab_codings a) = ab_codings a /\ ~ In (B "identity") (ab_codings a) /\
  Forall (matches token) (ab_langs a) /\ Forall (fun t => is_language t = true) (ab_langs a) /\ TagOk (ab_tag a) /\ (forall m, ab_changed a = Some m -> civil_ok m = true).
(** The server's way takes the time of sending, as [HFGenerate.stamp]
    does for Date. *)
Definition sent_at (k : clock) : option civil := match k with Clock _ b => Some b | NoClock => None end.
Lemma sent_at_ok k : ClockOk k -> Originated Should k (sent_at k).
Proof. destruct k as [|a b]; [intros _; exact I|]. intros [H L]. split; [exact H|]. intros _. split; [exact L|apply le_n]. Qed.
Definition lang_field (l : list bytes) : list field := match l with [] => [] | _ => [(B "Content-Language", join_list l)] end.
Definition describe (k : clock) (a : about) : list field :=
  ctype_field (ab_type a) ++ encoding_field (ab_codings a) ++ lang_field (ab_langs a) ++ tag_stamp (ab_tag a) ++ lm_stamp (sent_at k) (ab_assigned a) (ab_changed a).
Lemma describe_values k a :
  field_values s_ctype (describe k a) = field_values s_ctype (ctype_field (ab_type a)) /\
  field_values s_ce (describe k a) = field_values s_ce (encoding_field (ab_codings a)) /\
  field_values s_cl (describe k a) = match ab_langs a with [] => [] | l => [join_list l] end /\
  field_values s_etag (describe k a) = field_values s_etag (tag_stamp (ab_tag a)) /\
  field_values s_last_modified (describe k a) = field_values s_last_modified (lm_stamp (sent_at k) (ab_assigned a) (ab_changed a)) /\
  field_values s_date (describe k a) = [].
Proof.
  destruct a as [ci ty co da la tg ch asg]. unfold describe. cbn [ab_type ab_codings ab_langs ab_tag ab_changed ab_assigned]. rewrite !fv_app.
  destruct ty as [m|], co as [|c co], la as [|l la], tg as [[o st]|], ch as [c'|], k as [|x y], asg; repeat split; reflexivity.
Qed.
Theorem describe_ok C k a has body : ClockOk k -> AboutOk a -> Applied C (ab_codings a) (ab_data a) body -> Described Should C k (sent_at k) a has (describe k a) body.
Proof.
  intros K (T & C1 & C2 & C3 & L1 & L2 & TG & M) AP. destruct (describe_values k a) as (E1 & E2 & E3 & E4 & E5 & E6).
  assert (LA : list_elems (field_values s_cl (describe k a)) = ab_langs a).
  { rewrite E3. destruct (ab_langs a) as [|l la]; [reflexivity|]. apply (respaced Token (l :: la) (join_list (l :: la)) (fun e H => proj1 (solid_token e H))). apply send_recv, join_sends. exact L1. }
  split.
  - pose proof (ctype_sent (ab_ci a) (ab_type a) has [] eq_refl T) as S. rewrite app_nil_r in S. unfold CtypeSent in *. rewrite E1. exact S.
  - destruct (encoding_sent _ C1 C2 C3) as [S1 S2 S3]. split; [rewrite E2; exact S1|unfold codings; rewrite E2; exact S2|exact S3].
  - exact AP.
  - split; [exact LA|]. unfold LanguageSent. rewrite LA. exact L2.
  - destruct (tag_stamp_ok (ab_tag a) TG) as [S1 S2 S3]. split; rewrite E4; assumption.
  - destruct (lm_stamp_ok k (sent_at k) (ab_assigned a) (ab_changed a) (sent_at_ok k K) M) as [S0 _ S1 S2 S3 S4]. split; [exact S0|rewrite E6; intros o d _ []|rewrite E5; assumption..].
Qed.
(** Stamped with its Date it obeys both rules at once: one moment serves
    for the two fields. *)
Theorem described_dated C k a has st body : ClockOk k -> AboutOk a -> Applied C (ab_codings a) (ab_data a) body ->
  OriginDate Should k st (stamp k st (describe k a)) /\ Described Should C k (sent_at k) a has (stamp k st (describe k a)) body.
Proof.
  intros K O AP. destruct (describe_values k a) as (_ & _ & _ & _ & _ & E6). split; [exact (stamp_ok k st _ K E6)|].
  assert (V : forall n, n <> s_date -> field_values n (stamp k st (describe k a)) = field_values n (describe k a)) by (intros n N; exact (stamp_other k st _ n N)).
  destruct (describe_ok C k a has body K O AP) as [D1 [D2 D2' D2''] D3 [D4 D4'] [D5 D5' D5''] [L0 _ L1 L2 L3 L4]]. split.
  - unfold CtypeSent in *. rewrite V by discriminate. exact D1.
  - split; [rewrite V by discriminate; exact D2|unfold codings; rewrite V by discriminate; exact D2'|exact D2''].
  - exact D3.
  - unfold LanguageSent in *. rewrite V by discriminate. auto.
  - split; rewrite V by discriminate; assumption.
  - split; [exact L0| |rewrite V by discriminate; assumption..]. intros o d E I. rewrite (stamp_date k st _ E6) in I. destruct k as [|x y]; [destruct I|]. injection E as <-. destruct (_ && _); [|destruct I]. destruct I as [<-|[]]. reflexivity.
Qed.
(** The tag is read as it was made. *)
Theorem describe_tag k a : AboutOk a -> tag_of (describe k a) = option_map (fun t => etag_gen (snd t) (fst t)) (ab_tag a).
Proof.
  intros (_ & _ & _ & _ & _ & _ & TG & _). destruct (describe_values k a) as (_ & _ & _ & E & _). unfold tag_of. rewrite E. destruct (ab_tag a) as [[o st]|]; [|reflexivity].
  change (field_values s_etag (tag_stamp (Some (o, st)))) with [etag_render (etag_gen st o)]. cbv beta iota. rewrite (etag_roundtrip (etag_gen st o) (TG o st eq_refl)). reflexivity.
Qed.
(** And every line of it can be sent: the values are field values. *)
Definition Vis (w : bytes) : Prop := Forall (fun b => vbyte_g field_vchar b = true) w.
Definition Fit (w : bytes) : Prop := Vis w /\ (exists x z, w = x :: z /\ is_sp_htab x = false) /\ exists z y, w = z ++ [y] /\ is_sp_htab y = false.
Lemma fit_field n w : matchb field_name n = true -> Fit w -> field_ok (n, w) = true.
Proof.
  intros N (F & (x & z & E & X) & (z' & y & E' & Y)). apply field_ok_value; [exact N|]. split; [apply matchb_spec; exact (flr_g_all field_vchar w vchar_not_ws F)|].
  subst w. destruct z' as [|x' z']; cbn [List.app] in E'; injection E' as -> ->; [unfold trim, rtrim; cbn [ltrim rev List.app]; rewrite Y; cbn [ltrim rev List.app]; rewrite Y; reflexivity|exact (trim_ends _ _ _ X Y)].
Qed.
Lemma fit_around a m b : Fit a -> Vis m -> Fit b -> Fit (a ++ m ++ b).
Proof.
  intros (A & (x & z & -> & X) & _) M (B0 & _ & (z' & y & -> & Y)). split; [apply Forall_app; split; [exact A|apply Forall_app; split; assumption]|]. split.
  - exists x, (z ++ m ++ z' ++ [y]). auto.
  - exists ((x :: z) ++ m ++ z'), y. rewrite <- !app_assoc. auto.
Qed.
Lemma fit_token t : matches token t -> Fit t.
Proof.
  intros T. destruct (plus_charclass tchar t eq_refl T) as [N F]. assert (G : Forall (fun b => vbyte_g field_vchar b = true /\ is_sp_htab b = false) t).
  { eapply Forall_impl; [|exact F]. intros b H. cbv beta in H. destruct b; vm_compute in H; first [discriminate H|split; vm_compute; reflexivity]. }
  split; [eapply Forall_impl; [|exact G]; intros b H; apply H|]. split.
  - destruct t as [|x z]; [congruence|]. exists x, z. split; [reflexivity|]. inversion G as [|? ? H _]. apply H.
  - destruct (exists_last N) as (z & y & ->). exists z, y. split; [reflexivity|]. apply Forall_app in G as [_ G]. inversion G as [|? ? H _]. apply H.
Qed.
Lemma fit_quoted v : Quotable v -> Fit (quote_string v).
Proof.
  intros Q. assert (V : Vis (quote_string v)).
  { pose proof (quote_string_ok v Q) as K. unfold Quotable in Q. unfold quote_string, Vis. constructor; [vm_compute; reflexivity|]. apply Forall_app. split; [|repeat constructor].
    clear K. induction Q as [|b v H _ IH]; [constructor|]. unfold escape_with. cbn [flat_map]. apply Forall_app. split; [|exact IH]. apply matchb_spec in H. destruct b; vm_compute in H; first [discriminate H|repeat constructor]. }
  split; [exact V|]. split; [eexists; eexists; split; [unfold quote_string; reflexivity|reflexivity]|]. unfold quote_string. rewrite app_comm_cons. eexists. eexists. split; [reflexivity|reflexivity].
Qed.
Lemma fit_media m : media_ok m -> Fit (media_text m).
Proof.
  destruct m as [t s ps]. intros (T & Sb & F). cbn [m_type m_sub m_params] in *. unfold media_text. cbn [m_type m_sub m_params].
  assert (G : forall w, Fit w -> Fit (w ++ flat_map (fun nv => SEMI :: fst nv ++ EQ :: value_text (snd nv)) ps)).
  { induction F as [|[n v] ps [N Q] _ IH]; intros w W; [rewrite app_nil_r; exact W|]. cbn [flat_map fst snd]. rewrite app_assoc. apply IH.
    replace (w ++ SEMI :: n ++ EQ :: value_text v) with (w ++ (SEMI :: n ++ [EQ]) ++ value_text v) by (cbn [List.app]; rewrite <- app_assoc; reflexivity).
    apply fit_around; [exact W|constructor; [vm_compute; reflexivity|apply Forall_app; split; [apply (fit_token n N)|repeat constructor]]|]. unfold value_text. destruct (matchb token v) eqn:M; [apply fit_token, matchb_spec; exact M|exact (fit_quoted v Q)]. }
  replace (t ++ SLASH :: s ++ flat_map (fun nv => SEMI :: fst nv ++ EQ :: value_text (snd nv)) ps) with ((t ++ [SLASH] ++ s) ++ flat_map (fun nv => SEMI :: fst nv ++ EQ :: value_text (snd nv)) ps) by (rewrite <- !app_assoc; reflexivity).
  apply G, fit_around; [exact (fit_token t T)|repeat constructor|exact (fit_token s Sb)].
Qed.
Lemma fit_list l : l <> [] -> Forall (matches token) l -> Fit (join_list l).
Proof.
  intros N F. induction F as [|t l T F IH]; [congruence|]. destruct l as [|t' l]; [exact (fit_token t T)|]. change (join_list (t :: t' :: l)) with (t ++ [COMMA; SP] ++ join_list (t' :: l)).
  apply fit_around; [exact (fit_token t T)|repeat constructor|apply IH; discriminate].
Qed.
Lemma fit_etag e : forallb etagc (opaque e) = true -> Fit (etag_render e).
Proof.
  intros K. destruct e as [w o]. cbn [opaque] in K. assert (V : Vis o).
  { apply Forall_forall. intros b I. rewrite forallb_forall in K. specialize (K b I). destruct b; vm_compute in K; first [discriminate K|vm_compute; reflexivity]. }
  assert (Q : Fit (x22 :: o ++ [x22])). { split; [constructor; [vm_compute; reflexivity|apply Forall_app; split; [exact V|repeat constructor]]|]. split; [exists x22, (o ++ [x22]); auto|exists (x22 :: o), x22; auto]. }
  unfold etag_render. cbn [weak opaque]. destruct w; [|exact Q]. change (Fit ([x57] ++ [x2f] ++ x22 :: o ++ [x22])). apply fit_around; [split; [repeat constructor|split; [exists x57, []|exists [], x57]; auto]|repeat constructor|exact Q].
Qed.
Theorem describe_sendable k a : ClockOk k -> AboutOk a -> Forall (fun f => field_ok f = true) (describe k a).
Proof.
  intros K (T & C1 & _ & _ & L1 & _ & TG & M). unfold describe. repeat (apply Forall_app; split).
  - destruct (ab_type a) as [m|]; [|constructor]. constructor; [|constructor]. apply fit_field; [vm_compute; reflexivity|exact (fit_media m (T m eq_refl))].
  - destruct (ab_codings a) as [|c l]; [constructor|]. constructor; [|constructor]. apply fit_field; [vm_compute; reflexivity|apply fit_list; [discriminate|exact C1]].
  - destruct (ab_langs a) as [|c l]; [constructor|]. constructor; [|constructor]. apply fit_field; [vm_compute; reflexivity|apply fit_list; [discriminate|exact L1]].
  - destruct (ab_tag a) as [[o st]|]; [|constructor]. constructor; [|constructor]. apply fit_field; [vm_compute; reflexivity|apply fit_etag; exact (TG o st eq_refl)].
  - assert (D : forall t, civil_ok t = true -> field_ok (s_last_modified, imf_render t) = true).
    { intros t O. pose proof (date_field_ok t O) as X. unfold field_ok in X |- *. cbn [fst snd] in X |- *. rewrite !andb_true_iff in X |- *. destruct X as [[_ X] Y]. split; [split; [vm_compute; reflexivity|exact X]|exact Y]. }
    unfold lm_stamp. destruct (ab_changed a) as [m|]; [|constructor]. destruct k as [|x y]; cbn [sent_at]; [destruct (ab_assigned a); [|constructor]|]; (constructor; [|constructor]); apply D; [exact (M m eq_refl)|]. apply modified_valid; [exact (proj1 K)|exact (M m eq_refl)].
Qed.
(** On a direct trip the client gets the data back in the type it has,
    with the tag and the time as they were sent. *)
Theorem rep_arrives {St} (A : app St) (L : local) lv lv' C k org a has c p rp s q s' r seen : lossless C -> Direct A L lv c p rp s q s' r seen ->
  Described lv' C k org a has (rfields r) (rbody r) -> exists f, final_of seen = Some f /\
    decode C (codings Should (rsp_fields f)) (rsp_body f) = Some (ab_data a) /\
    (forall Looks m m', ab_type a = Some m -> field_values s_ctype (rfields r) <> [] -> TypeTaken Looks (rsp_fields f) (rsp_body f) m' ->
       SameMedia (ab_ci a) m' m /\ (media_ok m -> values s_ctype r = [media_text m] -> m' = m)) /\
    list_elems (field_values s_cl (rsp_fields f)) = ab_langs a /\
    field_values s_etag (rsp_fields f) = values s_etag r /\ field_values s_last_modified (rsp_fields f) = values s_last_modified r.
Proof.
  intros LL (q' & ls & D) [D1 D2 D3 [D4 _] _ _]. destruct (direct_exact _ _ _ _ _ _ _ _ _ _ _ _ _ D) as (_ & w & W & ->). exists w. split; [apply last_app|].
  destruct W as (_ & _ & BD & W & _). assert (V : forall n, n <> s_content_length -> n <> s_date -> field_values n (rsp_fields w) = field_values n (rfields r)) by exact W.
  split; [|split; [|split; [|split]]].
  - unfold codings. rewrite (V s_ce) by discriminate. rewrite BD. exact (representation_data C lv' _ _ _ _ LL D2 D3).
  - intros Looks m m' E N T. rewrite E in D1. assert (CV : field_values s_ctype (rsp_fields w) = field_values s_ctype (rfields r)) by (apply V; discriminate). split.
    + apply (type_agreed Looks lv' (ab_ci a) m has (rsp_fields w) (rsp_body w)); [unfold CtypeSent in *; rewrite CV; exact D1|rewrite CV; exact N|exact T].
    + intros O X. apply (type_exact Looks m (rsp_fields w) (rsp_body w) m' O); [rewrite CV; exact X|exact T].
  - rewrite (V s_cl) by discriminate. exact D4.
  - apply V; discriminate.
  - apply V; discriminate.
Qed.
