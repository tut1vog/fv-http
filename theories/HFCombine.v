(** * HF-II-F, negotiation with conditions and ranges (HF93, HF94; RFC 9110 §12, §13, §14)

    One target, several representations: what a client has kept may be of
    another variant than the one the server would choose now.  The
    validators tell.  Nothing here is a new rule; it is what the rules of
    HF-I, HF-II-C and HF-II-E come to together.

    - [answer_tag]: the tag in a 200 or 206 is the tag of the variant
      that was chosen;
    - [negotiated_parts]: parts of two answers, to requests that may have
      negotiated differently, combine only within one variant;
      [negotiated_whole]: and when they are the whole, decoding gives the
      data of that variant: ranges are of the coded octets;
    - [negotiated_304]: a 304 to If-None-Match is about the variant
      chosen now, and [kept_is_current]: the one the client has kept
      under that tag is the same, whatever it had asked then;
    - [negotiated_if_range]: a 206 to If-Range is of the variant the
      client has a part of;
    - [ex_mixed]: without a strong tag nothing of this holds. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache CacheMore Origin Server Proxy ClientReq SenderRules Client206
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFAgent HFUri HFResource HFVia HFSyntax HFTurn HFReceive HFField HFPartial HFExact HFRelay HFTrip HFCheck HFGenerate HFMedia HFRepr HFValidator
  HFAuth HFAccess HFRequestFields HFAccept HFVary HFNegotiate HFNegotiated.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Section Combine.
Context {St : Type} (A : app St) (C : coders) (N : negotiator (St := St)).
Variable target_bare : forall q, a_target A (bare q) = a_target A q.
Abbreviation NApp := (negotiated A N).
Abbreviation Ex := (NegExchange A C N).

(** The version a retrieval is about. *)
Lemma effect_chosen lv s q y b : Subject A N s q -> req_method q = s_GET -> Effect NApp lv (s, q) (bare q) y b -> status b = 200 ->
  exists v, ng_sel N s q = Chosen v /\ rbody b = vr_body v /\ ValidatorsOf (shown N s (a_target A q) v) b.
Proof.
  intros SJ M F Z. destruct (get_200 NApp lv (s, q) (bare q) y b M F Z) as (p & P & B0 & V). cbn [negotiated a_target] in P. rewrite target_bare in P. change (a_cur NApp (s, q) (a_target A q) = Some p) in P.
  destruct (ng_sel N s q) as [v| |] eqn:S0.
  - rewrite (selected_chosen A N s q v SJ S0) in P. injection P as <-. exists v. auto.
  - rewrite (selected_none A N s q SJ) in P by (intros v; rewrite S0; discriminate). discriminate P.
  - rewrite (selected_none A N s q SJ) in P by (intros v; rewrite S0; discriminate). discriminate P.
Qed.
Theorem answer_tag L lv s q s' r e : Ex L lv s q s' r -> Subject A N s q -> req_method q = s_GET -> status r = 200 \/ status r = 206 -> tag_of (rfields r) = Some e ->
  exists v, ng_sel N s q = Chosen v /\ tag_of (p_fields (shown N s (a_target A q) v)) = Some e.
Proof.
  intros [E _] SJ M Z T. pose proof (proj1 SJ) as K. destruct (retrieval_cases NApp L lv (s, q) q (s', q) r K E) as [(y1 & F)|[(b & _ & G & _)|[(l & b & ps & mu & ((y1 & F) & _) & Z0 & _ & G)|H]]]; [| |  |lia].
  - destruct Z as [Z|Z]; [|exfalso; pose proof (effect_whole NApp lv (s, q) (bare q) y1 r K F); lia]. destruct (effect_chosen lv s q y1 r SJ M F Z) as (v & S0 & _ & V). exists v. split; [exact S0|exact (tag_kept _ _ _ V T)].
  - exfalso. lia.
  - destruct (effect_chosen lv s q y1 b SJ M F Z0) as (v & S0 & _ & V). exists v. split; [exact S0|]. apply (tag_kept _ _ _ V). destruct G as (_ & _ & _ & _ & _ & SF & _). unfold tag_of in *. rewrite <- (SF s_etag) by (cbn; tauto). exact T.
Qed.
(** What a client keeps of an answer is a piece of the chosen variant's
    octets, as they were sent: with its content codings on. *)
Theorem kept_piece L lv s q s' r a : Ex L lv s q s' r -> Subject A N s q -> req_method q = s_GET -> Kept r a -> exists v, ng_sel N s q = Chosen v /\ true_piece (vr_body v) (pt_piece a).
Proof.
  intros X SJ M (_ & _ & [(Z & F & D)|(l & H & I)]).
  - destruct (negotiated_200 A C N target_bare L lv s q s' r X SJ M Z) as (v & S0 & BD). exists v. split; [exact S0|]. unfold true_piece. rewrite F, D, BD. cbn [skipn]. symmetry. apply firstn_all.
  - destruct (negotiated_206 A C N target_bare L lv s q s' r X SJ (proj1 H)) as (v & l' & S0 & _ & H' & P). exists v. split; [exact S0|]. rewrite (holds_one r l l' H H') in I. rewrite Forall_forall in P. destruct (P _ I) as [T _]. exact T.
Qed.
Lemma combine_tags a b : MayCombine a b -> exists e e', tag_of (pt_fields a) = Some e /\ tag_of (pt_fields b) = Some e' /\ StrongEq e e'.
Proof.
  unfold MayCombine, combinable. destruct (tag_of (pt_fields a)) as [e|]; [|discriminate]. destruct (tag_of (pt_fields b)) as [e'|]; [|discriminate]. intros H. exists e, e'. split; [reflexivity|]. split; [reflexivity|].
  rewrite !andb_true_iff in H. destruct H as [[H _] _]. unfold strong_cmp in H. rewrite !andb_true_iff, !negb_true_iff in H. destruct H as [[H1 H2] H3]. apply bytes_eqb_eq in H3. repeat split; assumption.
Qed.

(** *** Two answers (§15.3.7.3)

    [Past]: the states and requests of the server, over all time.  The two
    requests may have asked for different things. *)
Section Two.
Variables (Past : St * request -> Prop) (u : bytes).
Hypothesis marked : TagsMarked NApp Past u.
Variables (L L0 : local) (lv lv0 : level) (s s1 s0 s2 : St) (q q0 : request) (r r0 : resp).
Hypotheses (X : Ex L lv s q s1 r) (X0 : Ex L0 lv0 s0 q0 s2 r0).
Hypotheses (P : Past (s, q)) (P0 : Past (s0, q0)) (SJ : Subject A N s q) (SJ0 : Subject A N s0 q0) (M : req_method q = s_GET) (M0 : req_method q0 = s_GET) (U : a_target A q = u) (U0 : a_target A q0 = u).
Lemma kept_status r1 a : Kept r1 a -> status r1 = 200 \/ status r1 = 206.
Proof. intros (_ & _ & [(Z & _)|(l & H & _)]); [left; exact Z|right; exact (proj1 H)]. Qed.
Theorem negotiated_parts last200 a b (fwd : bool) : Kept r a -> Kept r0 b -> MayCombine (if fwd then a else b) (if fwd then b else a) ->
  exists v v0, ng_sel N s q = Chosen v /\ ng_sel N s0 q0 = Chosen v0 /\ vr_body v = vr_body v0 /\ true_piece (vr_body v) (pt_piece (joined last200 a b fwd)).
Proof.
  intros KA KB MC. destruct (kept_piece L lv s q s1 r a X SJ M KA) as (v & S0 & T). destruct (kept_piece L0 lv0 s0 q0 s2 r0 b X0 SJ0 M0 KB) as (v0 & S1 & T0).
  assert (TG : exists e e0, tag_of (rfields r) = Some e /\ tag_of (rfields r0) = Some e0 /\ StrongEq e e0).
  { destruct KA as (_ & FA & _), KB as (_ & FB & _). rewrite <- FA, <- FB. destruct (combine_tags _ _ MC) as (e & e' & E & E' & Q). destruct fwd; [exists e, e'; auto|exists e', e]. split; [exact E'|]. split; [exact E|]. destruct Q as (Q1 & Q2 & Q3). repeat split; auto. }
  destruct TG as (e & e0 & E & E0 & Q). destruct (answer_tag L lv s q s1 r e X SJ M (kept_status r a KA) E) as (v' & S0' & TV). destruct (answer_tag L0 lv0 s0 q0 s2 r0 e0 X0 SJ0 M0 (kept_status r0 b KB) E0) as (v0' & S1' & TV0).
  rewrite S0 in S0'. injection S0' as <-. rewrite S1 in S1'. injection S1' as <-. rewrite U in TV. rewrite U0 in TV0.
  assert (D : vr_body v = vr_body v0) by exact (tags_tell A N Past u s q v s0 q0 v0 e e0 marked P P0 SJ SJ0 U U0 S0 S1 TV TV0 Q).
  exists v, v0. repeat (split; [assumption|]). apply (joined_true (vr_body v) last200 a b fwd MC T). rewrite D. exact T0.
Qed.
(** Once they are all there: the octets of the variant, and under the
    codings the server named, its data.  A part alone says nothing about
    the data: the ranges count the coded octets (§8.4, §14.1.2). *)
Theorem negotiated_whole last200 a b (fwd : bool) o : NegotiatorOk A C N lv -> lossless C -> Kept r a -> Kept r0 b -> MayCombine (if fwd then a else b) (if fwd then b else a) ->
  (forall v, ng_sel N s q = Chosen v -> Combined (length (vr_body v)) (joined last200 a b fwd) (AsComplete o)) ->
  exists v, ng_sel N s q = Chosen v /\ status o = 200 /\ rbody o = vr_body v /\ forall fs, EncodingSent lv (ab_codings (vr_about v)) fs -> decode C (codings Should fs) (rbody o) = Some (ab_data (vr_about v)).
Proof.
  intros K LL KA KB MC H. destruct (negotiated_parts last200 a b fwd KA KB MC) as (v & v0 & S0 & _ & _ & T). exists v. split; [exact S0|]. destruct (combined_whole (vr_body v) _ o T (H v S0)) as (Z & BD & _). split; [exact Z|]. split; [exact BD|].
  intros fs F. rewrite BD. apply (representation_data C lv (ab_codings (vr_about v))); [exact LL|exact F|]. pose proof (no_sel A C N lv K s q SJ) as G. rewrite S0 in G. exact (proj2 (no_about A C N lv K s _ v (chosen_offered _ _ _ _ _ _ G))).
Qed.
End Two.

(** *** 304 (§13.1.2, §15.4.5) *)
Lemma chosen_etag L lv s q e : Subject A N s q -> r_etag (x_rep (method_ctx NApp L lv (s, q) q)) = Some e ->
  exists v, ng_sel N s q = Chosen v /\ tag_of (p_fields (shown N s (a_target A q) v)) = Some e.
Proof.
  intros SJ H. unfold method_ctx in H. cbn [x_rep] in H. change (a_target NApp (bare q)) with (a_target A (bare q)) in H. rewrite target_bare in H. destruct (ng_sel N s q) as [v| |] eqn:S0.
  - rewrite (selected_chosen A N s q v SJ S0) in H. exists v. split; [reflexivity|]. unfold rep_of_repr in H. cbn [r_etag] in H. unfold tag_of. destruct (field_values s_etag _) as [|x [|? ?]]; try discriminate H. destruct (read_etag x) as [[t [|? ?]]|]; try discriminate H. exact H.
  - rewrite (selected_none A N s q SJ) in H by (intros v; rewrite S0; discriminate). discriminate H.
  - rewrite (selected_none A N s q SJ) in H by (intros v; rewrite S0; discriminate). discriminate H.
Qed.
Lemma only_304 L lv s q s' r : Exchange NApp L lv (s, q) q (s', q) r -> asks q = true -> status r = 304 -> Processing lv (method_ctx NApp L lv (s, q) q) q (ONotModified r).
Proof.
  intros [y' r' P (y1 & E & _)|o y' r' P O _|o y' r' P O _|y' r' P (_ & F & _) _] K Z.
  - exfalso. pose proof (effect_whole NApp lv (s, q) (bare q) y1 r' K E). lia.
  - destruct O as [->|O]; [exact P|exfalso]. inversion P as [? ? H|? ? H|? ? H|base r0 Ad V B G F|e r0 Ad V S0 F X|r0 Ad V AP SC Y NE F|b r0 Ad V B I|b base l parts multi r0 Ad V B G R Y Y' F|b base R0 r0 Ad V B G R Y Y' F X|b base Ad V B G R]; subst o; destruct O as [O|O]; try discriminate O; injection O as ->.
    + lia.
    + unfold is_2xx in Y. rewrite Z in Y. discriminate Y.
  - exfalso. destruct O as [-> | ->]; [pose proof (allowed_206 _ _ _ _ P) as (Y & _); lia|].
    inversion P; subst. match goal with W : status r' = 416 /\ _ |- _ => destruct W as [W _]; lia | W : Gen416 _ _ _ _ |- _ => destruct W as [W _]; lia end.
  - exfalso. unfold is_4xx in F. rewrite Z in F. discriminate F.
Qed.
(** The variant chosen now is named in the list, unless that was "*" or
    named nothing. *)
Theorem negotiated_304 L lv s q s' r l : Ex L lv s q s' r -> Subject A N s q -> status r = 304 -> etag_list (field_values s_if_none_match (req_fields q)) = Some (Some l) -> l <> [] ->
  exists v e t, ng_sel N s q = Chosen v /\ tag_of (p_fields (shown N s (a_target A q) v)) = Some e /\ In t l /\ WeakEq e t.
Proof.
  intros [E _] SJ Z LS NE. pose proof (only_304 L lv s q s' r E (proj1 SJ) Z) as P. destruct (allowed_304 _ _ _ _ P) as (_ & _ & _ & _ & [[_ H]|[H _]]).
  - destruct H as [[H _]|(l' & e & t & H & T & I & W)]; [congruence|]. assert (l' = l) as -> by congruence. destruct (chosen_etag L lv s q e SJ T) as (v & S0 & V). exists v, e, t. auto.
  - exfalso. apply H. unfold present. intros E0. rewrite E0 in LS. vm_compute in LS. apply NE. congruence.
Qed.
(** The client lists what it has kept, of whatever variant and however it
    had asked.  If the tags are strong, the kept answer under the tag
    that matched is what it would get now. *)
Theorem kept_is_current Past u L lv s q s' r l : TagsMarked NApp Past u -> Ex L lv s q s' r -> Past (s, q) -> Subject A N s q -> a_target A q = u -> status r = 304 ->
  etag_list (field_values s_if_none_match (req_fields q)) = Some (Some l) -> l <> [] -> (forall v e, ng_sel N s q = Chosen v -> tag_of (p_fields (shown N s u v)) = Some e -> weak e = false) ->
  (forall t, In t l -> weak t = false) ->
  exists v t, ng_sel N s q = Chosen v /\ In t l /\
    forall L0 lv0 s0 q0 s2 r0 a, Ex L0 lv0 s0 q0 s2 r0 -> Past (s0, q0) -> Subject A N s0 q0 -> req_method q0 = s_GET -> a_target A q0 = u -> Kept r0 a -> tag_of (rfields r0) = Some t -> true_piece (vr_body v) (pt_piece a).
Proof.
  intros TM X P SJ U Z LS NE SV SL. destruct (negotiated_304 L lv s q s' r l X SJ Z LS NE) as (v & e & t & S0 & V & I & W). rewrite U in V. exists v, t. split; [exact S0|]. split; [exact I|].
  intros L0 lv0 s0 q0 s2 r0 a X0 P0 SJ0 M0 U0 KA T0. assert (Z0 : status r0 = 200 \/ status r0 = 206) by (destruct KA as (_ & _ & [(Y & _)|(k & H & _)]); [left; exact Y|right; exact (proj1 H)]).
  destruct (kept_piece L0 lv0 s0 q0 s2 r0 a X0 SJ0 M0 KA) as (v0 & S1 & TP). destruct (answer_tag L0 lv0 s0 q0 s2 r0 t X0 SJ0 M0 Z0 T0) as (v0' & S1' & TV). rewrite S1 in S1'. injection S1' as <-. rewrite U0 in TV.
  rewrite (tags_tell A N Past u s q v s0 q0 v0 e t TM P P0 SJ SJ0 U U0 S0 S1 V TV); [exact TP|]. split; [exact (SV v e S0 V)|]. split; [exact (SL t I)|exact W].
Qed.

(** *** If-Range (§13.1.5) *)
Theorem negotiated_if_range Past u L lv s q s' r v0 s0 q0 t x : TagsMarked NApp Past u -> Ex L lv s q s' r -> Past (s, q) -> Past (s0, q0) -> Subject A N s q -> Subject A N s0 q0 -> a_target A q = u -> a_target A q0 = u ->
  status r = 206 -> field_values s_if_range (req_fields q) = [x] -> read_etag x = Some (t, []) -> ng_sel N s0 q0 = Chosen v0 -> tag_of (p_fields (shown N s0 u v0)) = Some t ->
  exists v l, ng_sel N s q = Chosen v /\ vr_body v = vr_body v0 /\ Holds206 r l /\ Forall (InData (vr_body v0)) l.
Proof.
  intros TM X P P0 SJ SJ0 U U0 Z IR RT S1 TV. destruct (negotiated_206 A C N target_bare L lv s q s' r X SJ Z) as (v & l & S0 & _ & H & D). exists v, l. split; [exact S0|].
  assert (PR : Processing lv (method_ctx NApp L lv (s, q) q) q (OPartial r)).
  { destruct X as [E _]. destruct E as [y' r' PE (y1 & E & _)|o y' r' PE O _|o y' r' PE O _|y' r' PE (_ & F & _) _].
    - exfalso. pose proof (effect_whole NApp lv (s, q) (bare q) y1 r' (proj1 SJ) E). lia.
    - exfalso. destruct O as [O|[O|O]]; subst o; [pose proof (allowed_304 _ _ _ _ PE) as (Y & _); lia| |]; inversion PE; subst; try lia.
    - destruct O as [->|O]; [exact PE|exfalso]. subst o. inversion PE; subst. match goal with W : Gen416 _ _ _ _ |- _ => destruct W as [W _]; lia end.
    - exfalso. unfold is_4xx in F. rewrite Z in F. discriminate F. }
  destruct (allowed_206 _ _ _ _ PR) as (_ & _ & (_ & _ & IO) & _). destruct IO as (y & Y & [(t' & e & R' & T & Q)|(NT & _)]); [unfold present; rewrite IR; discriminate| |exfalso; rewrite IR in Y; injection Y as <-; exact (NT t RT)].
  rewrite IR in Y. injection Y as <-. rewrite RT in R'. injection R' as <-. destruct (chosen_etag L lv s q e SJ T) as (v' & S0' & V). rewrite S0 in S0'. injection S0' as <-. rewrite U in V.
  assert (E : vr_body v = vr_body v0) by exact (tags_tell A N Past u s q v s0 q0 v0 e t TM P P0 SJ SJ0 U U0 S0 S1 V TV Q). split; [exact E|]. split; [exact H|]. rewrite <- E. exact D.
Qed.
End Combine.
(** What happens otherwise.  Two languages of one page under one strong
    tag, against [TagsMarked]: the parts combine, and the page is in no
    language.  Marked weak, as they must be, they do not combine; nor
    without a tag. *)
Definition ex_part (tag : option bytes) (first : nat) (d : bytes) : partial := mkPartial 206 (match tag with Some t => [(B "ETag", t)] | None => [] end) (CacheMore.mkPiece first d).
Definition one_tag : bytes := B """x""".
Example ex_mixed : let en := ex_part (Some one_tag) 0 (B "hel") in let fr := ex_part (Some one_tag) 3 (B "ut") in
  true_piece (B "hello") (pt_piece en) /\ true_piece (B "salut") (pt_piece fr) /\ MayCombine en fr /\ CacheMore.p_data (pt_piece (joined None en fr true)) = B "helut" /\
  ~ MayCombine (ex_part (Some (B "W/" ++ one_tag)) 0 (B "hel")) (ex_part (Some (B "W/" ++ one_tag)) 3 (B "ut")) /\ ~ MayCombine (ex_part None 0 (B "hel")) (ex_part None 3 (B "ut")).
Proof. cbv zeta. repeat split; try (vm_compute; reflexivity); intros H; vm_compute in H; discriminate H. Qed.
