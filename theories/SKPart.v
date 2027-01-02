(** * SK-Q7-E3-C (file SKPart): parts of one representation (T128, T129)

    RFC 9110 §15.3.7.3 and RFC 9111 §3.4 let a client put together what it
    has of a representation from several responses, if they share a strong
    validator.  Here it is shown from what the origin says, when it says it,
    what the result is.

    - [True_part]: a 206 is true when it is made: the representation that is
      selected then has the tag, the octets of each range are at the place
      where Content-Range puts them, and a complete length that is stated is
      the length of it (RFC 9110 §14.4, §15.3.7);
    - [Received]: the client has all of what was made, or a beginning of it;
    - [Read]: the octets, each with its place, that it has by this;
    - [source]: one response, with the request it was made for and when;
    - [one_body] (T129): responses for one resource that carry one strong tag
      are all of one content.  It is what the resource had at each of the
      times at which they were made, the last too;
    - [merged_octet], [merged_whole]: so each octet is where it belongs, and
      with no gap and a length that was stated the whole is this content.

    What is not asked for: that a response was made for the very request that
    the client takes it for.  The place of a part is in the part, so for the
    content it is enough that it was made for a request for the same resource
    ([one_body] has no other condition on the request).  [SKPartEx] has that
    it is not enough without this, or with a weak tag, or with a length that
    nobody stated.

    Entity tags only; dates as strong validators are not here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore Origin Client206 HFContext HFOrigin HFStatus HFMedia HFMultipart HFReceive HFRepr HFCacheRange SKReuse SKCacheRun.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What is stated of the length (RFC 9110 §8.6, §14.4) *)
Inductive Totals (a : resp) : nat -> Prop :=
| T_all n : status a = 200 -> values s_content_length a = [dec n] -> Totals a n
| T_one x z n : status a = 206 -> client_part (rfields a) = Some (CRSat x z n) -> Totals a n
| T_many v m bnd ts ps b x z n : status a = 206 -> values s_content_range a = [] -> values s_content_type a = [v] -> MediaText m v -> ByteRanges m bnd -> MultiBody false bnd ts (rbody a) -> Apart bnd ts ->
    Forall2 PartOf ps ts -> In b ps -> client_part (b_fields b) = Some (CRSat x z n) -> Totals a n.

(** ** What the client has of it *)
Definition Received (a a' : resp) (ended : bool) : Prop := status a' = status a /\ rfields a' = rfields a /\ exists z, rbody a = rbody a' ++ z /\ (ended = true -> z = []).
(** A 206 of several parts has to be there to its end. *)
Inductive Read (a : resp) (ended : bool) : list piece -> Prop :=
| R_200 : status a = 200 -> Read a ended [mkPiece 0 (rbody a)]
| R_206 ps : ended = true -> Holds206 a (placements ps) -> Read a ended ps
| R_cut x z : status a = 206 -> (client_part (rfields a) = Some (CRSatU x z) \/ exists n, client_part (rfields a) = Some (CRSat x z n)) -> Read a ended [mkPiece x (rbody a)].
(** As HF reads it. *)
Lemma extracted_read a ended ps : extracted ended a ps -> (ended = false -> status a = 206 -> values s_content_range a <> []) -> Read a ended ps.
Proof.
  intros E C. destruct E as [S F|ps H N|x z S F R L]; [exact (R_200 _ _ S)| |exact (R_cut _ _ _ z S R)]. destruct ended; [exact (R_206 _ _ _ eq_refl H)|]. destruct H as (S & [(p & P & E)|(M & _)]); [|destruct (C eq_refl S M)].
  destruct ps as [|q [|? ?]]; try discriminate E. injection E as E. unfold placed in P. destruct (client_part (rfields a)) as [[x z n|n|x z]|] eqn:Q; try discriminate P; (destruct (_ && _); [|discriminate P]); injection P as <-; destruct q as [x' d]; cbn in E; injection E as -> ->.
  - apply (R_cut _ _ x z S). right. eauto.
  - apply (R_cut _ _ x z S). now left.
Qed.

(** ** The origin *)
Section Origin.
Variable W : world.
Variable year : nat.
Definition True_part (t : nat) (q : request) (a : resp) : Prop := status a = 206 -> req_method q = s_GET -> exists r, W t q = Some r /\ Tells r a /\ (exists ps, Holds206 a ps) /\ forall ps, Holds206 a ps -> Forall (InData (sh_body r)) ps.
Definition True_length (t : nat) (q : request) (a : resp) : Prop := req_method q = s_GET -> forall r n, W t q = Some r -> Totals a n -> n = len (sh_body r).
Definition True_all (t : nat) (q : request) (a : resp) : Prop := True_at W year t q a /\ True_part t q a /\ True_length t q a.
(** A strong tag goes with one content, for all ways to write one URI (RFC
    9110 §4.2.3, §8.8.1). *)
Definition Strong_res : Prop := forall t t' q q' tg r r' e, target_of q = Some tg -> target_of q' = Some tg -> W t q = Some r -> W t' q' = Some r' -> tag_is r e -> tag_is r' e -> weak e = false -> sh_body r = sh_body r'.
Definition Content (a : resp) : Prop := status a = 200 \/ status a = 206.

Lemma prefix_piece b p z x : p ++ z = firstn (len (p ++ z)) (skipn x b) -> true_piece b (mkPiece x p).
Proof.
  intros E. unfold true_piece. cbn [p_data p_first]. apply (f_equal (firstn (len p))) in E. rewrite firstn_app, Nat.sub_diag, firstn_all, firstn_O, app_nil_r, firstn_firstn in E. rewrite length_app, Nat.min_l in E by lia. exact E.
Qed.
Theorem read_true t q a a' ended ps : True_all t q a -> Received a a' ended -> Read a' ended ps -> req_method q = s_GET -> Content a' ->
  exists r, W t q = Some r /\ Tells r a' /\ Forall (true_piece (sh_body r)) ps /\ forall n, Totals a n -> n = len (sh_body r).
Proof.
  intros ((T2 & _) & T6 & Tl) (S & F & z & B & En) R G C. assert (Tt : forall r, Tells r a -> Tells r a') by (intros r H e; rewrite F; apply H). inversion R as [S'|ps' E H|x y S' P]; subst.
  - destruct (T2 ltac:(congruence) G) as (r & E & T & Bo). exists r. split; [exact E|]. split; [now apply Tt|]. split; [|intros n; exact (Tl G _ _ E)]. constructor; [|constructor]. apply (prefix_piece _ _ z). cbn [skipn]. rewrite <- B, Bo. symmetry. apply firstn_all.
  - rewrite (En eq_refl), app_nil_r in B. assert (Q : a = a') by (destruct a, a'; cbn in *; congruence). subst a'. destruct (T6 (proj1 H) G) as (r & E & T & _ & I). exists r. split; [exact E|]. split; [exact T|]. split; [|intros n; exact (Tl G _ _ E)].
    specialize (I _ H). unfold placements in I. rewrite Forall_map in I. refine (Forall_impl _ _ I). intros p (Tp & _). cbn in Tp. destruct p; exact Tp.
  - destruct (T6 ltac:(congruence) G) as (r & E & T & (ps & H) & I). exists r. split; [exact E|]. split; [now apply Tt|]. split; [|intros n; exact (Tl G _ _ E)]. specialize (I _ H). constructor; [|constructor]. rewrite F in P.
    destruct H as (_ & [(p & Pl & ->)|(N & _)]); [|exfalso; unfold client_part in P; unfold values in N; rewrite N in P; destruct P as [P|(n & P)]; discriminate P].
    inversion I as [|? ? (Tp & _) _]; subst. unfold placed in Pl. assert (Q : p = (x, rbody a)) by (destruct P as [P|(n & P)]; rewrite P in Pl; (destruct (_ && _); [|discriminate Pl]); injection Pl as <-; reflexivity). subst p. cbn [fst snd] in Tp. apply (prefix_piece _ _ z). rewrite <- B. exact Tp.
Qed.
End Origin.

(** ** T128: one response with its source; T129: several *)
(** [so_made] was made at [so_at] for [so_ask]; the client has [so_has]. *)
Record source := Source { so_ask : request; so_at : nat; so_made : resp; so_has : resp; so_end : bool; so_ps : list piece }.
Definition Fine (W : world) (year : nat) (s : source) : Prop := True_all W year (so_at s) (so_ask s) (so_made s) /\ Received (so_made s) (so_has s) (so_end s) /\ Read (so_has s) (so_end s) (so_ps s) /\ req_method (so_ask s) = s_GET /\ Content (so_has s).
(** The identity of what it is a part of: the resource and the strong tag. *)
Definition Part_of (tg : ident) (e : etag) (s : source) : Prop := target_of (so_ask s) = Some tg /\ resp_etag (rfields (so_has s)) = Some e /\ weak e = false.
(** A length that the client was told, or a 200 that is all there. *)
Definition Told (s : source) (n : nat) : Prop := Totals (so_has s) n \/ (status (so_has s) = 200 /\ so_end s = true /\ n = len (rbody (so_has s))).
Definition held (l : list source) : list piece := flat_map so_ps l.

(** A stated length is in the fields, so it is there when the end is not;
    but those of several parts are in the content. *)
Lemma told_made W year s n : Fine W year s -> Told s n -> (so_end s = false -> status (so_has s) = 206 -> values s_content_range (so_has s) <> []) -> exists r, W (so_at s) (so_ask s) = Some r /\ n = len (sh_body r).
Proof.
  intros (T & R & Rd & G & C) H M. destruct (read_true _ _ _ _ _ _ _ _ T R Rd G C) as (r & E & _ & _ & L). exists r. split; [exact E|]. destruct R as (S & F & z & B & En). destruct H as [H|(S' & E' & ->)].
  - apply L. inversion H as [n0 S' V|x y n0 S' V|v m bnd ts ps b x y n0 S' Nr V V1 V2 V3 V4 V5 V6 V7]; subst; unfold values in *; try (rewrite F in *).
    + apply T_all; [congruence|exact V].
    + apply (T_one _ x y); [congruence|exact V].
    + destruct (so_end s); [|destruct (M eq_refl S' Nr)]. rewrite (En eq_refl), app_nil_r in B. rewrite <- B in V3. apply (T_many _ v m bnd ts ps b x y); try assumption. congruence.
  - rewrite S in S'. destruct (proj1 (proj1 T) S' G) as (r' & E'' & _ & Bo). rewrite E in E''. injection E'' as <-. rewrite (En E'), app_nil_r in B. congruence.
Qed.
Theorem one_body W year tg e l : Strong_res W -> l <> [] -> (forall s, In s l -> Fine W year s /\ Part_of tg e s) -> exists b, forall s, In s l -> (exists r, W (so_at s) (so_ask s) = Some r /\ sh_body r = b) /\ Forall (true_piece b) (so_ps s).
Proof.
  intros St N H. destruct l as [|s0 l]; [now destruct N|]. destruct (H s0 (or_introl eq_refl)) as ((T0 & R0 & Rd0 & G0 & C0) & P0 & E0 & K). destruct (read_true _ _ _ _ _ _ _ _ T0 R0 Rd0 G0 C0) as (r0 & Er & Te & _). exists (sh_body r0). intros s I.
  destruct (H s I) as ((T & R & Rd & G & C) & P & E & _). destruct (read_true _ _ _ _ _ _ _ _ T R Rd G C) as (r & Er' & Te' & F & _). assert (Q : sh_body r = sh_body r0) by exact (St _ _ _ _ _ _ _ _ P P0 Er' Er (Te' _ E) (Te _ E0) K).
  split; [exists r; auto|]. rewrite <- Q. exact F.
Qed.
(** With [HFCacheRange.has_byte]: each octet is at its place. *)
Lemma held_true b l : (forall s, In s l -> Forall (true_piece b) (so_ps s)) -> forall i v, has_byte (held l) i v -> nth_error b i = Some v.
Proof. intros H. apply true_octet. apply Forall_forall. intros p I. apply in_flat_map in I as (s & Is & I). exact (proj1 (Forall_forall _ _) (H _ Is) _ I). Qed.
Lemma all_there b ps d : (forall i v, has_byte ps i v -> nth_error b i = Some v) -> (forall i v, has_byte ps i v <-> has_byte [mkPiece 0 d] i v) -> len d = len b -> d = b.
Proof.
  intros H C L. apply nth_error_ext. intros i. destruct (nth_error d i) as [v|] eqn:E.
  - symmetry. apply H, C. exists (mkPiece 0 d), i. split; [now left|auto].
  - symmetry. apply nth_error_None in E. apply nth_error_None. lia.
Qed.
Theorem merged_octet W year tg e l : Strong_res W -> l <> [] -> (forall s, In s l -> Fine W year s /\ Part_of tg e s) -> forall s, In s l -> exists r, W (so_at s) (so_ask s) = Some r /\ forall i v, has_byte (held l) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros St N H s I. destruct (one_body _ _ _ _ _ St N H) as (b & B). destruct (B _ I) as ((r & E & <-) & _). exists r. split; [exact E|]. apply held_true. intros s' I'. exact (proj2 (B _ I')).
Qed.
Theorem merged_whole W year tg e l s0 d : Strong_res W -> (forall s, In s l -> Fine W year s /\ Part_of tg e s) -> In s0 l -> Told s0 (len d) -> (so_end s0 = false -> status (so_has s0) = 206 -> values s_content_range (so_has s0) <> []) ->
  (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 d] i v) -> forall s, In s l -> exists r, W (so_at s) (so_ask s) = Some r /\ d = sh_body r.
Proof.
  intros St H I0 T M C s I. assert (Nl : l <> []) by (intros ->; destruct I). destruct (one_body _ _ _ _ _ St Nl H) as (b & B). destruct (told_made _ _ _ _ (proj1 (H _ I0)) T M) as (r0 & E0 & L). destruct (B _ I0) as ((r0' & E0' & Q) & _). rewrite E0 in E0'. injection E0' as <-. rewrite Q in L.
  destruct (B _ I) as ((r & E & Qr) & _). exists r. split; [exact E|]. rewrite Qr. apply (all_there _ (held l)); [|exact C|exact L]. apply held_true. intros s' I'. exact (proj2 (B _ I')).
Qed.
