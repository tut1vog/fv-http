(** * HF-I-C, origin server: content without meaning, PUT, OPTIONS, TRACE (HF22, HF26 to HF29)

    What [HFMethod] asks of the resource owner's [rules], read as
    statements about the answers:

    - HF22: the content of a GET, HEAD or DELETE has no meaning (§9.3.1,
      §9.3.2, §9.3.5);
    - HF26: what a PUT stores fits the target; partial PUT (§9.3.4, §14.5);
    - HF27: a PUT changes its target and nothing else, or redirects;
    - HF28: OPTIONS, with "*" or a resource (§9.3.7);
    - HF29: TRACE reflects the request without its sensitive fields
      (§9.3.8). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Response H1Ser RSer Conditional Range Cache Origin Server
  HFContext HFConditional HFProcessing HFStatus HFMethod.
Import ListNotations.

Ltac meth := match goal with
  | H : req_method ?q = _, K : req_method ?q = _ |- _ => rewrite H in K; discriminate K
  | H : req_method ?q = _, K : is_safe (req_method ?q) = false |- _ => rewrite H in K; discriminate K
  | H : req_method ?q = _, K : _ \/ is_standard_method (req_method ?q) = false |- _ =>
      rewrite H in K; destruct K; discriminate
  end.
Ltac no2 := match goal with
  | X : RedirectOk _ _ _ _, Y : is_2xx _ = true |- _ => destruct (redirect_not_2xx _ _ _ _ X Y)
  | X : ErrorOk _ _ _ _, Y : is_2xx _ = true |- _ => destruct (error_not_2xx _ _ _ _ X Y)
  end.

Section Target.
Context {St : Type} (A : app St).

(** ** HF22: content without meaning *)

(** Content in a request with one of these methods "has no generally
    defined semantics, cannot alter the meaning or target". *)
Definition no_content_methods : list bytes := [s_GET; s_HEAD_c; s_DELETE_h].

Definition with_body (b : bytes) (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (req_fields q) b (req_trailers q).

(** The content does not choose the resource.  An origin server SHOULD NOT
    rely on private agreements to receive content: at the level [Should]
    this holds for all, below it may fail where there is an agreement. *)
Definition ContentFree (agreed : request -> bool) (lv : level) : Prop :=
  forall q b, In (req_method q) no_content_methods -> (agreed q = true -> lv = Should) ->
    a_target A (with_body b q) = a_target A q.

Lemma content_get_delete agreed lv s q s1 r b : ContentFree agreed lv -> (agreed q = true -> lv = Should) ->
  req_method q = s_GET \/ req_method q = s_DELETE_h ->
  Effect A lv s q s1 r -> is_2xx (status r) = true -> status r <> 202 -> Effect A lv s (with_body b q) s1 r.
Proof.
  intros CF AG M H Z N.
  assert (T : a_target A (with_body b q) = a_target A q).
  { apply CF; [|exact AG]. destruct M as [M|M]; rewrite M; cbn; auto. }
  assert (MH : req_method q <> s_HEAD_c) by (destruct M as [M|M]; rewrite M; discriminate).
  apply effect_core in H; [|exact MH]. destruct H as (H & F & SV & d & D). unfold Effect.
  replace (is_m s_HEAD_c (with_body b q)) with false
    by (symmetry; apply not_true_iff_false; intros X; apply is_m_eq in X; exact (MH X)).
  assert (V : Served A s q /\ Answers A lv s (with_body b q) s1 r).
  { inversion H; subst; try meth; try no2; try congruence;
      try (exfalso; match goal with X : req_method q = _ |- _ => destruct M as [M|M]; rewrite M in X; discriminate X end);
      (split; [assumption|]);
      (match goal with X : Served _ _ _ |- _ => assert (V' : Served A s (with_body b q)) by
         (unfold Served, Allowed, facts_of in *; cbn [f_implemented f_allow req_method with_body] in *; rewrite T; exact X) end).
    - eapply A_get; cbn [with_body req_method]; rewrite ?T; eauto.
    - eapply A_get_transformed; cbn [with_body req_method]; rewrite ?T; eauto.
    - eapply A_delete; cbn [with_body req_method]; rewrite ?T; eauto.
    - exfalso. match goal with X : _ \/ is_standard_method _ = false |- _ => destruct X as [X|X]; destruct M as [M|M]; rewrite M in X; discriminate X end. }
  destruct V as (V & HA). split; [exact HA|]. split; [exact F|]. split; [exact SV|]. exists Dispatched.
  split; [intros u X; exfalso; cbn [with_body req_method] in X; destruct M as [M|M]; rewrite M in X; discriminate X|]. intros _.
  unfold RefusalCode, facts_of, Allowed. cbn [f_allow with_body req_method]. rewrite T. destruct V as [V1 V2].
  cbn in V1, V2. split; [congruence|]. split; [intros _ X; destruct (X V2)|].
  intros X. exfalso. destruct M as [M|M]; rewrite M in X; discriminate X.
Qed.

(** Then a success is the same with any other content: for GET and
    DELETE at once, for HEAD because it is that of the GET.  A server may
    still refuse the request because of its content. *)
Theorem content_no_meaning agreed lv s q s1 r b : ContentFree agreed lv ->
  (forall k, agreed k = true -> lv = Should) \/ (agreed q = false /\ agreed (as_get q) = false) ->
  In (req_method q) no_content_methods ->
  Effect A lv s q s1 r -> is_2xx (status r) = true -> status r <> 202 -> Effect A lv s (with_body b q) s1 r.
Proof.
  intros CF AG M H Z N.
  assert (AG1 : agreed q = true -> lv = Should) by (destruct AG as [X|[X _]]; [apply X|congruence]).
  assert (AG2 : agreed (as_get q) = true -> lv = Should) by (destruct AG as [X|[_ X]]; [apply X|congruence]).
  destruct M as [M|[M|[M|[]]]]; symmetry in M.
  - exact (content_get_delete agreed lv s q s1 r b CF AG1 (or_introl M) H Z N).
  - unfold Effect in *. replace (is_m s_HEAD_c (with_body b q)) with true by (symmetry; apply is_m_eq; exact M).
    replace (is_m s_HEAD_c q) with true in H by (symmetry; apply is_m_eq; exact M).
    destruct H as (g & G & HO). exists g. split; [|exact HO]. destruct HO as (E & _). rewrite E in Z, N.
    exact (content_get_delete agreed lv s (as_get q) s1 g b CF AG2 (or_introl eq_refl) G Z N).
  - exact (content_get_delete agreed lv s q s1 r b CF AG1 (or_intror M) H Z N).
Qed.

(** ** HF26: what a PUT stores *)

(** A success stored a representation the target's constraints hold of,
    and no field the server does not recognize. *)
Theorem put_fits s q s1 r : req_method q = s_PUT_h -> Effect A Should s q s1 r ->
  is_2xx (status r) = true -> status r <> 202 ->
  exists p, a_put A s q p /\ SetAt A (a_target A q) (Some p) s s1 /\ PutFits A s1 q p.
Proof.
  intros M H Z N. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  inversion H; subst; try meth; try no2; try congruence. eauto.
Qed.

(** So a representation that cannot be made to fit is not accepted: the
    answer is a redirect or an error, or it is still pending (202). *)
Corollary put_misfit_refused s q s1 r : req_method q = s_PUT_h -> Effect A Should s q s1 r ->
  (forall p s2, a_put A s q p -> SetAt A (a_target A q) (Some p) s s2 -> ~ PutFits A s2 q p) ->
  is_2xx (status r) = false \/ status r = 202.
Proof.
  intros M H X. destruct (is_2xx (status r)) eqn:Z; [right|left; reflexivity].
  destruct (Nat.eq_dec (status r) 202) as [E|N]; [exact E|exfalso].
  destruct (put_fits _ _ _ _ M H Z N) as (p & P & Q & F). exact (X p s1 P Q F).
Qed.

(** Content-Range on a PUT for a target without partial PUT: 400, unless
    the server stopped early.  With any other method it is ignored
    ([Origin.content_range_ignored_unless_put]). *)
Theorem partial_put_unsupported s q s1 r : req_method q = s_PUT_h -> Effect A Should s q s1 r ->
  Served A s q -> r_moved (a_rules A) s q = None ->
  field_values s_content_range (req_fields q) <> [] -> r_partial_put (a_rules A) (a_target A q) = false ->
  status r = 400 \/ a_early A s q (status r).
Proof.
  intros M H V N C P. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (_ & _ & _ & d & D).
  destruct d; [right; apply D|left]. destruct D as [_ D]. destruct (D eq_refl) as (_ & _ & D'). apply D'; auto.
  unfold put_kind, request_content_range. rewrite M, P. change (bytes_eqb s_PUT_h s_PUT) with true.
  destruct (field_values s_content_range (req_fields q)); [congruence|reflexivity].
Qed.

(** What a supported partial PUT asks for: the octets of the range are
    the content, those before and after it stay. *)
Theorem patched_spec s q p : patched A s q = Some p ->
  exists c a z l, a_cur A s (a_target A q) = Some c /\ put_range q = Some (a, z, l) /\ a <= z /\ a <= length (p_data c) /\
    place_ok (r_extends (a_rules A) (a_target A q)) (place_of a z (length (p_data c))) = true /\
    length_ok z (length (p_data c)) l = true /\
    firstn a (p_data p) = firstn a (p_data c) /\
    firstn (S z - a) (skipn a (p_data p)) = req_body q /\
    skipn (S z) (p_data p) = skipn (S z) (p_data c) /\ p_fields p = p_fields c /\
    length (p_data p) = Nat.max (length (p_data c)) (S z).
Proof.
  unfold patched. destruct (a_cur A s (a_target A q)) as [c|]; [|discriminate].
  destruct (put_range q) as [[[a z] l]|]; [|discriminate]. cbv zeta. destruct (_ && _) eqn:E; [|discriminate].
  rewrite !andb_true_iff in E. destruct E as [[[E1 E0] EL] E3]. apply Nat.leb_le in E1. apply Nat.eqb_eq in E3.
  pose proof (place_start _ _ _ _ E1 E0) as E2.
  intros H. injection H as <-. exists c, a, z, l. cbn [p_data p_fields]. rewrite splice_length by assumption. unfold splice.
  assert (F : length (firstn a (p_data c)) = a) by (rewrite length_firstn; lia).
  repeat (split; [solve [reflexivity|assumption]|]). split; [|split; [|split; [|split; reflexivity]]].
  - rewrite firstn_app, F, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn, Nat.min_id. reflexivity.
  - rewrite skipn_app, F, Nat.sub_diag, skipn_all2 by lia. cbn [skipn List.app].
    rewrite firstn_app, E3, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all2. lia.
  - rewrite app_assoc, skipn_app, skipn_all2 by (rewrite length_app, F; lia).
    rewrite length_app, F, E3. replace (S z - (a + (S z - a))) with 0 by lia. reflexivity.
Qed.

(** Without an agreement to go further, only a range inside the current
    representation asks for something: the length stays, and is the one
    declared. *)
Theorem patched_inside s q p : r_extends (a_rules A) (a_target A q) = false -> patched A s q = Some p ->
  exists c a z l, a_cur A s (a_target A q) = Some c /\ put_range q = Some (a, z, l) /\
    a <= z < length (p_data c) /\ length (p_data p) = length (p_data c) /\ (l = None \/ l = Some (length (p_data c))).
Proof.
  intros X H. destruct (patched_spec _ _ _ H) as (c & a & z & l & C & R & O & _ & P & L & _ & _ & _ & _ & N).
  exists c, a, z, l. rewrite X in P. unfold place_of in P. destruct (Nat.ltb_spec z (length (p_data c))) as [Z|Z].
  - split; [exact C|]. split; [exact R|]. split; [lia|]. split; [lia|]. destruct l as [l|]; [right|left; reflexivity].
    cbn in L. apply Nat.eqb_eq in L. f_equal. lia.
  - destruct (a =? length (p_data c)); [discriminate|]. destruct (a <? length (p_data c)); discriminate.
Qed.

(** ** Partial PUT, what is asked and what is done

    [patched_spec] is about the request.  That a success did it depends
    on the application: [PartialPut R] says that whatever it stores for a
    partial PUT is what was asked, up to the transformation [R], and that
    it stores nothing when nothing was asked. *)
Definition PartialPut (R : repr -> repr -> Prop) : Prop := forall s q p,
  put_kind A q = CRPartialPut -> a_put A s q p -> exists p0, patched A s q = Some p0 /\ R p0 p.

(** Allowed deviations that leave the replacement itself exact: the
    metadata may change (a new ETag, a new Last-Modified). *)
Definition SameData (p0 p : repr) : Prop := p_data p = p_data p0.

Theorem partial_put_success R lv s q s1 r : PartialPut R -> req_method q = s_PUT_h -> put_kind A q = CRPartialPut ->
  Effect A lv s q s1 r -> is_2xx (status r) = true -> status r <> 202 ->
  exists p0 p, patched A s q = Some p0 /\ R p0 p /\ SetAt A (a_target A q) (Some p) s s1.
Proof.
  intros C M K H Z N. destruct (put_success A _ _ _ _ _ M H Z N) as (_ & p & P & X & _).
  destruct (C s q p K P) as (p0 & P0 & R0). exists p0, p. auto.
Qed.

(** With no deviation, a success did exactly what was asked. *)
Corollary partial_put_exact lv s q s1 r : PartialPut eq -> req_method q = s_PUT_h -> put_kind A q = CRPartialPut ->
  Effect A lv s q s1 r -> is_2xx (status r) = true -> status r <> 202 -> Asked A s q s1.
Proof.
  intros C M K H Z N. destruct (partial_put_success _ _ _ _ _ _ C M K H Z N) as (p0 & p & P & <- & X).
  unfold Asked, is_m. rewrite M. cbn. exists p0. unfold PutAsks. rewrite K. auto.
Qed.

(** Where the range asks for nothing, such an application never answers
    with a completed success. *)
Corollary partial_put_undefined R lv s q s1 r : PartialPut R -> req_method q = s_PUT_h -> put_kind A q = CRPartialPut ->
  Effect A lv s q s1 r -> patched A s q = None -> is_2xx (status r) = false \/ status r = 202.
Proof.
  intros C M K H X. destruct (is_2xx (status r)) eqn:Z; [right|left; reflexivity].
  destruct (Nat.eq_dec (status r) 202) as [E|N]; [exact E|exfalso].
  destruct (partial_put_success _ _ _ _ _ _ C M K H Z N) as (p0 & p & P & _). congruence.
Qed.

(** ** HF27: the target, and only the target *)

(** A PUT never picks another URI for what it stores.  A service that
    picks one is a POST, whose answer names what was created
    ([HFMethod.CreatedBy]). *)
Theorem put_only_target lv s q s1 r : req_method q = s_PUT_h -> Effect A lv s q s1 r ->
  is_2xx (status r) = true -> status r <> 202 -> forall u, u <> a_target A q -> a_cur A s1 u = a_cur A s u.
Proof. intros M H Z N. destruct (put_success A _ _ _ _ _ M H Z N) as (_ & p & _ & X & _). apply X. Qed.

(** §9.3.4: a PUT the server wants applied elsewhere changes nothing and
    gets a redirect that, if it has a Location, leads there; or the
    server stopped early for another reason. *)
Theorem put_moved_redirects lv s q s1 r u : req_method q = s_PUT_h -> Effect A lv s q s1 r -> Served A s q ->
  r_moved (a_rules A) s q = Some u -> Same A s s1 /\
  ((In (status r) put_redirects /\ forall v, values s_location r = [v] -> a_resolve A (a_target A q) v = Some u) \/
   a_early A s q (status r)).
Proof.
  intros M H V U. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _ & _ & d & D).
  destruct d.
  - destruct D as (D & _ & _ & _ & D'). auto.
  - destruct D as [D _]. destruct (D u M V U) as [D1 D2]. split; [|auto].
    assert (D3 : 300 <= status r < 400) by (cbn in D1; repeat (destruct D1 as [<-|D1]; [lia|]); destruct D1).
    inversion H; subst; try meth; try assumption; try (exfalso; lia).
    + exfalso. match goal with X : match ?c with _ => _ end |- _ => destruct c; [destruct X|]; lia end.
    + exfalso. match goal with X : ErrorOk _ _ _ _ |- _ => destruct X as (X & _) end. lia.
Qed.

(** A client that follows that redirect repeats the PUT, content and all,
    on the resource the server meant. *)
Theorem moved_keeps_put lv s q r u v q' : req_method q = s_PUT_h -> Served A s q -> r_moved (a_rules A) s q = Some u ->
  MovedOk A s q r -> values s_location r = [v] -> Follows lv (status r) (fun _ => a_resolve A (a_target A q)) q v q' ->
  req_method q' = s_PUT_h /\ req_target q' = u /\ req_body q' = req_body q.
Proof.
  intros M V U D L (_ & _ & T & F & B & _). destruct (D u M V U) as [I X]. rewrite (X v L) in T.
  assert (E : req_method q' = req_method q).
  { unfold MethodFollows in F. rewrite M in *. destruct (Nat.eqb_spec (status r) 303) as [E|_].
    - rewrite E in I. cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
    - destruct F as [F|(_ & F & _)]; [exact F|discriminate F]. }
  split; [congruence|]. split; [congruence|exact (B E)].
Qed.

(** A 303 would ask for a retrieval: following it never repeats the PUT.
    So it is not a way to move one. *)
Theorem see_other_no_put lv res q v q' : Follows lv 303 res q v q' -> req_method q' <> s_PUT_h.
Proof. intros (_ & _ & _ & F & _) E. cbn in F. rewrite E in F. destruct F as [[F|F] _]; discriminate F. Qed.

(** ** HF28: OPTIONS *)

(** Whatever its target, "*" included, it changes no resource. *)
Theorem options_no_action lv s q s1 r : req_method q = s_OPTIONS_c -> Effect A lv s q s1 r -> Same A s s1.
Proof. intros M. apply safe_effect. rewrite M. reflexivity. Qed.

(** A success shows the methods of the resource, and every field that
    speaks of an optional feature.  For "*" there is no resource, so no
    Allow is due. *)
Theorem options_shows s q s1 r : req_method q = s_OPTIONS_c -> Effect A Should s q s1 r -> is_2xx (status r) = true ->
  (req_target q <> asterisk -> AllowIs (a_allow A s (a_target A q)) r) /\
  ShowsOptions (r_options (a_rules A) s (a_target A q)) r.
Proof.
  intros M H Z. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  inversion H; subst; try meth; try no2. auto.
Qed.

(** ** HF29: TRACE *)

(** The content is the image of the request: whoever knows the format
    reads the request in it, without the sensitive fields, and it tells
    nothing about those. *)
Theorem trace_reflects s q s1 r : req_method q = s_TRACE_c -> Effect A Should s q s1 r -> is_2xx (status r) = true ->
  status r = 200 /\
  (exists q', r_read_image (a_rules A) (rbody r) = Some q' /\ req_sim (drop_sensitive (r_sensitive (a_rules A)) q) q') /\
  rbody r = a_reflect A (drop_sensitive (r_sensitive (a_rules A)) q).
Proof.
  intros M H Z. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  inversion H; subst; try meth; try no2.
  match goal with X : Should = Should -> status r = 200 /\ _ |- _ => destruct (X eq_refl) as (X1 & X2 & X3 & X4) end.
  split; [exact X1|]. rewrite X2. split; [exact X4|exact X3].
Qed.

Corollary trace_hides s q q' s1 s1' r r' : req_method q = s_TRACE_c -> req_method q' = s_TRACE_c ->
  Effect A Should s q s1 r -> Effect A Should s q' s1' r' -> is_2xx (status r) = true -> is_2xx (status r') = true ->
  drop_sensitive (r_sensitive (a_rules A)) q = drop_sensitive (r_sensitive (a_rules A)) q' -> rbody r = rbody r'.
Proof.
  intros M M' H H' Z Z' E. destruct (trace_reflects _ _ _ _ M H Z) as (_ & _ & ->).
  destruct (trace_reflects _ _ _ _ M' H' Z') as (_ & _ & ->). rewrite E. reflexivity.
Qed.
End Target.

(** Boundaries, on a representation of 10 octets: with and without an
    agreement to extend, is a range from [a] to [z] applied? *)
Example place_boundaries :
  map (fun p => (place_ok false (place_of (fst p) (snd p) 10), place_ok true (place_of (fst p) (snd p) 10)))
    [(0, 9); (9, 9); (8, 12); (9, 10); (10, 12); (11, 12)] =
  [(true, true); (true, true); (false, true); (false, true); (false, true); (false, false)] /\
  (length_ok 9 10 (Some 10), length_ok 9 10 (Some 11), length_ok 12 10 (Some 13), length_ok 12 10 (Some 10), length_ok 12 10 None)
  = (true, false, true, false, true).
Proof. split; reflexivity. Qed.

(** The client reads back what arrived, without the sensitive fields. *)
Theorem message_http_read sens q p : ser_ok (drop_sensitive sens q) = true ->
  exists q' c, spec p (message_http sens q) = OAccept q' [] c /\ req_sim (drop_sensitive sens q) q'.
Proof.
  intros H. destruct (ser_all_profiles p _ [] H) as (q' & c & E & S). rewrite app_nil_r in E. eauto.
Qed.
