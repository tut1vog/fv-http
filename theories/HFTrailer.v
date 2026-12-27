(** * HF-II-B, trailer fields (HF58, RFC 9110 §6.5, §6.6.2)

    - [TrailerGen]: when a sender may write a trailer section: explicit
      framing, and every name one whose definition allows it;
      [trailer_gen_ok]: any such section can be sent, announced;
    - [TrailerUse]: what a recipient makes of one: each line is dropped,
      kept apart from the header section, or merged where the definition
      says how; [not_merged]: other fields of the header section stay, so
      framing, routing and authentication never change afterwards;
    - [forwarded_permitted], [own_te]: through a proxy. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono SpRun Response H1Ser RSer Proxy Conditional Range Cache Origin Server ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFUri HFResource HFVia HFSyntax HFProxy HFField.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition s_trailer : bytes := B "trailer".
Definition s_Trailer : bytes := B "Trailer".
Definition s_trailers : bytes := B "trailers".
Definition key (f : field) : bytes := lower (fst f).

(** ** The sender (§6.5.1, §6.6.2) *)

Definition permitted (d : defs) (n : bytes) : bool := match d n with Some k => d_trailer k | None => false end.
(** The rule on repeated names is about the message, "whether in the headers
    or trailers" (§5.3): the two sections count together. *)
Definition MessageLinesOk (d : defs) (hd tr : list field) : Prop := LinesOk d (hd ++ tr).
Theorem message_lines d hd tr : MessageLinesOk d hd tr -> LinesOk d hd /\ LinesOk d tr /\
  forall n, repeats d n = false -> field_values n hd = [] \/ field_values n tr = [].
Proof.
  intros M. split; [|split]; intros n H.
  - apply M. rewrite fv_app, length_app. lia.
  - apply M. rewrite fv_app, length_app. lia.
  - destruct (field_values n hd) as [|v l] eqn:E1; [left; reflexivity|]. destruct (field_values n tr) as [|w k] eqn:E2; [right; reflexivity|].
    enough (repeats d n = true) by congruence. apply M. rewrite fv_app, E1, E2, length_app. cbn. lia.
Qed.
(** [explicit]: the framing of the message can carry a trailer section
    (in HTTP/1.1 the chunked coding); [needed]: fields the sender believes
    the user agent has to get. *)
Record TrailerGen (lv : level) (d : defs) (explicit : bool) (needed : bytes -> bool) (hd tr : list field) : Prop := mkTrailerGen {
  tg_framed : tr <> [] -> explicit = true;
  tg_permitted : forall f, In f tr -> permitted d (key f) = true;
  tg_lines : MessageLinesOk d hd tr;
  tg_needed : lv = Should -> forall f, In f tr -> needed (key f) = false;
  tg_announced : lv = Should -> forall f, In f tr -> In (key f) (elems_lower s_trailer hd)
}.
Theorem trailer_gen_obeys a b d ex nd hd tr : obeys a b -> TrailerGen a d ex nd hd tr -> TrailerGen b d ex nd hd tr.
Proof. intros O []. destruct (obeys_facts a b O) as (_ & _ & F). constructor; auto. Qed.
Theorem no_trailers lv d ex nd hd : LinesOk d hd -> TrailerGen lv d ex nd hd [].
Proof. intros L. constructor; try contradiction; try (intros ? ? []). unfold MessageLinesOk. rewrite app_nil_r. exact L. Qed.

Lemma low_low u : lower (lower u) = lower u.
Proof. unfold lower. rewrite map_map. apply map_ext. intros b. destruct b; vm_compute; reflexivity. Qed.
Lemma lower_token u : matches token u -> matches token (lower u).
Proof.
  intros M. pose proof (alpha_ok_sound (fun b => matchb tchar [b]) token u ltac:(vm_compute; reflexivity) M) as F.
  assert (S : forall l, Forall (fun b => matchb tchar [b] = true) l -> matches (RStar tchar) (lower l)).
  { induction 1 as [|b l X _ IH]; [constructor|]. change (lower (b :: l)) with (lower [b] ++ lower l). apply MStarCons; [|exact IH]. apply matchb_spec. clear -X. destruct b; vm_compute in X |- *; first [reflexivity|discriminate X]. }
  destruct F as [|b l X F]; [apply matchb_spec in M; discriminate M|]. change (lower (b :: l)) with (lower [b] ++ lower l). apply MSeq; [|exact (S l F)].
  apply matchb_spec. clear -X. destruct b; vm_compute in X |- *; first [reflexivity|discriminate X].
Qed.
Lemma token_one x : matches token x -> list_elems [x] = [x].
Proof.
  intros M. apply (recv_elems (matches token) [x] x); [intros e N; exact (proj1 (solid_token e N))|exact (proj2 (visible_rule token x ltac:(vm_compute; reflexivity) (proj2 (matchb_spec _ _) M)))|].
  apply send_recv. exact (join_sends (matches token) [x] (Forall_cons _ M (Forall_nil _))).
Qed.

(** The Trailer field that lists the names (§6.6.2). *)
Definition announce (tr : list field) : field := (s_Trailer, join_list (map key tr)).
Theorem announced hd tr : forallb (fun f => name_ok (fst f)) tr = true -> forall f, In f tr -> In (key f) (elems_lower s_trailer (hd ++ [announce tr])).
Proof.
  intros N f I. rewrite forallb_forall in N. unfold elems_lower, announce. rewrite fv_app, fv_cons. change (bytes_eqb (lower s_Trailer) s_trailer) with true. cbn [List.app].
  assert (T : Forall (matches token) (map key tr)).
  { apply Forall_forall. intros k J. apply in_map_iff in J as (g & <- & J). specialize (N g J). apply matchb_spec in N. unfold key. exact (lower_token (fst g) N). }
  assert (J : list_elems [join_list (map key tr)] = map key tr).
  { pose proof (combined_elems s_trailer (map (pair s_trailer) (map key tr))) as E.
    assert (FV : forall l, field_values s_trailer (map (pair s_trailer) l) = l).
    { induction l as [|x l IH]; [reflexivity|]. cbn [map]. rewrite fv_cons, IH. reflexivity. }
    unfold combined in E. rewrite FV in E. rewrite E.
    - clear -T. induction T as [|x l X _ IH]; [reflexivity|]. change (x :: l) with ([x] ++ l). rewrite elems_app, IH. f_equal. exact (token_one x X).
    - eapply Forall_impl; [|exact T]. intros e M. exact (so_whole _ _ (proj1 (solid_token e M))). }
  rewrite elems_app, map_app. apply in_or_app. right. change (field_values s_trailer []) with (@nil bytes). rewrite app_nil_r || cbn [List.app]. rewrite J. apply in_map_iff. exists (key f). split; [unfold key; apply low_low|apply in_map; exact I].
Qed.
(** The lines in the premise are those of the whole message, before the
    announcement, itself a list. *)
Theorem trailer_gen_ok d nd hd tr : forallb (fun f => name_ok (fst f)) tr = true -> (forall f, In f tr -> permitted d (key f) = true) -> MessageLinesOk d hd tr ->
  repeats d s_trailer = true -> (forall f, In f tr -> nd (key f) = false) -> TrailerGen Should d true nd (hd ++ [announce tr]) tr.
Proof.
  intros N P L R U. constructor; auto; [|intros _; exact (announced hd tr N)]. intros n K. destruct (bytes_eqb s_trailer n) eqn:E; [apply bytes_eqb_eq in E; subst n; exact R|].
  apply L. rewrite !fv_app in K. unfold announce in K. rewrite fv_cons in K. change (lower s_Trailer) with s_trailer in K. rewrite E in K. cbn [List.app] in K.
  change (field_values n []) with (@nil bytes) in K. rewrite app_nil_r in K. rewrite fv_app. exact K.
Qed.
(** One value: not in both sections, though once in each.  A list may be. *)
Example once_in_each : let hd := [(B "ETag", B """a""")] in let tr := [(B "etag", B """b""")] in
  LinesOk (std false) hd /\ LinesOk (std false) tr /\ (forall f, In f tr -> permitted (std false) (key f) = true) /\ ~ MessageLinesOk (std false) hd tr /\
  forall lv ex nd, ~ TrailerGen lv (std false) ex nd hd tr.
Proof.
  cbv zeta. assert (X : ~ MessageLinesOk (std false) [(B "ETag", B """a""")] [(B "etag", B """b""")]) by (unfold MessageLinesOk; rewrite <- lines_ok_iff; vm_compute; discriminate).
  split; [apply lines_ok_iff; vm_compute; reflexivity|]. split; [apply lines_ok_iff; vm_compute; reflexivity|]. split; [intros f [<-|[]]; vm_compute; reflexivity|]. split; [exact X|]. intros lv ex nd [_ _ L _ _]. exact (X L).
Qed.
Example list_in_both : let hd := [(B "Accept-Ranges", B "bytes")] in let tr := [(B "Accept-Ranges", B "x-rows")] in
  TrailerGen Should (std false) true (fun _ => false) (hd ++ [announce tr]) tr.
Proof.
  cbv zeta. apply trailer_gen_ok; [vm_compute; reflexivity|intros f [<-|[]]; vm_compute; reflexivity|apply lines_ok_iff; vm_compute; reflexivity|vm_compute; reflexivity|reflexivity].
Qed.
Example etag_in_trailer : let hd := [(B "Content-Type", B "text/plain")] in let tr := [(B "ETag", B """a""")] in
  TrailerGen Should (std false) true (fun _ => false) (hd ++ [announce tr]) tr.
Proof.
  cbv zeta. apply trailer_gen_ok; [vm_compute; reflexivity|intros f [<-|[]]; vm_compute; reflexivity|apply lines_ok_iff; vm_compute; reflexivity|vm_compute; reflexivity|reflexivity].
Qed.

(** With the definitions of RFC 9110 only ETag and Accept-Ranges may be
    there, and Authentication-Info and Proxy-Authentication-Info where the
    scheme allows it; none of the fields a
    recipient needs before the content, nor one it does not know. *)
Theorem std_permitted au n : permitted (std au) n = true -> In n [B "etag"; B "accept-ranges"] \/ (au = true /\ In n [B "authentication-info"; B "proxy-authentication-info"]).
Proof.
  unfold permitted, std, auth_info. destruct (mem n std_lists).
  - cbn [d_trailer]. intros H. apply orb_true_iff in H as [H|H]; [apply bytes_eqb_eq in H; subst; left; right; left; reflexivity|].
    apply andb_true_iff in H as [A H]. right. split; [exact A|]. apply orb_true_iff in H as [H|H]; apply bytes_eqb_eq in H; subst; [left|right; left]; reflexivity.
  - destruct (mem n std_single); [cbn [d_trailer]; intros H; apply bytes_eqb_eq in H; subst; left; left; reflexivity|]. destruct (bytes_eqb n _); discriminate.
Qed.
Definition early_names : list bytes :=
  [s_content_length; s_transfer_encoding; s_host; s_authorization; s_proxy_authorization; s_connection; s_max_forwards; s_te_n; s_expect; s_cache_control; s_range;
   s_if_match; s_if_none_match; s_if_modified_since; s_if_unmodified_since; s_if_range; s_content_type; B "content-encoding"; B "content-range"; s_trailer].
Corollary early_not_sent lv au ex nd hd tr : TrailerGen lv (std au) ex nd hd tr -> forall n, In n early_names -> field_values n tr = [].
Proof.
  intros G n I. destruct (field_values n tr) as [|v l] eqn:E; [reflexivity|exfalso]. assert (J : In v (field_values n tr)) by (rewrite E; left; reflexivity).
  unfold field_values in J. apply in_map_iff in J as (f & _ & J). apply filter_In in J as [J K]. apply bytes_eqb_eq in K. pose proof (tg_permitted _ _ _ _ _ _ G f J) as P. unfold key in P. rewrite K in P.
  assert (X : forallb (fun m => negb (permitted (std au) m)) early_names = true) by (destruct au; vm_compute; reflexivity). rewrite forallb_forall in X. specialize (X n I). rewrite P in X. discriminate X.
Qed.

(** ** The recipient (§6.5, §6.5.1, §6.5.2)

    [TrailerUse d hd tr hd' kept]: the header section [hd] becomes [hd'],
    and [kept] is the trailer section it keeps beside it. *)
Definition merges (d : defs) (n : bytes) : bool := match d n with Some k => match d_merge k with Some _ => true | None => false end | None => false end.
Inductive TrailerUse (d : defs) : list field -> list field -> list field -> list field -> Prop :=
| TU_nil hd : TrailerUse d hd [] hd []
| TU_drop hd f tr hd' k : TrailerUse d hd tr hd' k -> TrailerUse d hd (f :: tr) hd' k
| TU_keep hd f tr hd' k : TrailerUse d hd tr hd' k -> TrailerUse d hd (f :: tr) hd' (f :: k)
| TU_merge hd f tr hd1 hd' k df how : d (key f) = Some df -> d_merge df = Some how -> field_values (key f) hd1 = how (field_values (key f) hd) (snd f) -> (forall n, n <> key f -> field_values n hd1 = field_values n hd) ->
    TrailerUse d hd1 tr hd' k -> TrailerUse d hd (f :: tr) hd' k.
Theorem use_discard d hd tr : TrailerUse d hd tr hd [].
Proof. induction tr; constructor; assumption. Qed.
Theorem use_keep d hd tr : TrailerUse d hd tr hd tr.
Proof. induction tr; constructor; assumption. Qed.
(** A field whose definition does not say how, or that the recipient does
    not know, keeps the value it had before the content. *)
Theorem not_merged d hd tr hd' k : TrailerUse d hd tr hd' k -> forall n, merges d n = false -> field_values n hd' = field_values n hd.
Proof.
  induction 1 as [hd|hd f tr hd' k _ IH|hd f tr hd' k _ IH|hd f tr hd1 hd' k df how D M _ E _ IH]; intros n N; auto.
  rewrite (IH n N). apply E. intros ->. unfold merges in N. rewrite D, M in N. discriminate N.
Qed.
Corollary std_not_merged au hd tr hd' k : TrailerUse (std au) hd tr hd' k -> forall n, field_values n hd' = field_values n hd.
Proof.
  intros U n. apply (not_merged _ _ _ _ _ U). unfold merges, std. destruct (mem n std_lists); [reflexivity|]. destruct (mem n std_single); [reflexivity|]. destruct (bytes_eqb _ _); reflexivity.
Qed.
(** Whatever goes by the header section decides the same afterwards. *)
Corollary choices_stand {T : Type} au ns (g : list field -> T) hd tr hd' k : TrailerUse (std au) hd tr hd' k ->
  (forall fs fs', (forall n, In n ns -> field_values n fs = field_values n fs') -> g fs = g fs') -> g hd' = g hd.
Proof. intros U G. apply G. intros n _. exact (std_not_merged _ _ _ _ _ U n). Qed.
(** Lines of one name stay in the order received; those left out leave no
    trace. *)
Inductive Sub {T : Type} : list T -> list T -> Prop :=
| Sub_nil : Sub [] []
| Sub_skip x l m : Sub l m -> Sub l (x :: m)
| Sub_take x l m : Sub l m -> Sub (x :: l) (x :: m).
Theorem kept_order d hd tr hd' k : TrailerUse d hd tr hd' k -> forall n, Sub (field_values n k) (field_values n tr).
Proof.
  induction 1 as [hd|hd [m v] tr hd' k _ IH|hd [m v] tr hd' k _ IH|hd [m v] tr hd1 hd' k df how _ _ _ _ _ IH]; intros n; [constructor|..]; rewrite ?fv_cons; specialize (IH n);
    destruct (bytes_eqb (lower m) n); cbn [List.app]; auto using @Sub_skip, @Sub_take.
Qed.
(** Several lines mean what one line with all their members means. *)
Corollary trailer_members n tr : Forall Closed (field_values n tr) -> list_elems [combined n tr] = list_elems (field_values n tr).
Proof. exact (combined_elems n tr). Qed.

(** A definition that merges: the last member replaces the value.  The
    result is allowed there, and for no field of the RFC. *)
Example may_merge : let d := fun n => if bytes_eqb n (B "x-count") then Some (mkDef KSingle true (Some (fun _ v => [v]))) else std false n in
  let hd := [(B "X-Count", B "0"); (B "Host", B "a")] in let tr := [(B "X-Count", B "7"); (B "Host", B "b")] in let hd' := [(B "X-Count", B "7"); (B "Host", B "a")] in
  TrailerUse d hd tr hd' [] /\ forall au k, ~ TrailerUse (std au) hd tr hd' k.
Proof.
  cbv zeta. split.
  - eapply (TU_merge _ _ _ _ [(B "X-Count", B "7"); (B "Host", B "a")]); [vm_compute; reflexivity|reflexivity|vm_compute; reflexivity| |apply TU_drop, TU_nil]. intros n N. rewrite !fv_cons. destruct (bytes_eqb (lower (B "X-Count")) n) eqn:E; [|reflexivity].
    apply bytes_eqb_eq in E. subst n. exfalso. apply N. reflexivity.
  - intros au k U. pose proof (std_not_merged _ _ _ _ _ U (B "x-count")) as E. vm_compute in E. discriminate E.
Qed.

(** ** Through a proxy *)

(** What it passes on is still allowed there; it may also drop all of it
    ([HFProxy.no_trailers_ok]), and has to when its next connection has no
    explicit framing. *)
Theorem forwarded_permitted d px opts tr tr' : TrailersOk px opts tr tr' -> (forall n, px_blocks px n = false) -> (forall f, In f tr -> permitted d (key f) = true) ->
  (forall f, In f tr' -> permitted d (key f) = true) /\ (LinesOk d tr -> LinesOk d tr').
Proof.
  intros T B P. split.
  - intros f I. destruct (T (key f) (B _)) as [E|[E _]].
    + assert (J : In (snd f) (field_values (key f) tr')) by (unfold field_values; apply in_map, filter_In; split; [exact I|apply bytes_eqb_eq; reflexivity]). rewrite E in J. destruct J.
    + assert (J : In (snd f) (field_values (key f) tr')) by (unfold field_values; apply in_map, filter_In; split; [exact I|apply bytes_eqb_eq; reflexivity]). rewrite E in J.
      unfold field_values in J. apply in_map_iff in J as (g & _ & J). apply filter_In in J as [J K]. apply bytes_eqb_eq in K. unfold key in *. rewrite <- K. exact (P g J).
  - intros L n K. destruct (T n (B n)) as [E|[E _]]; rewrite E in K; [cbn in K; lia|exact (L n K)].
Qed.
(** Over the message: if the header section has gained no value of a name
    that may not repeat, the rule still holds after forwarding. *)
Theorem forwarded_lines d px opts hd hd' tr tr' : TrailersOk px opts tr tr' -> (forall n, px_blocks px n = false) ->
  (forall n, repeats d n = false -> length (field_values n hd') <= length (field_values n hd)) -> MessageLinesOk d hd tr -> MessageLinesOk d hd' tr'.
Proof.
  intros T B H L n K. destruct (repeats d n) eqn:R; [reflexivity|]. rewrite <- R. apply L. rewrite fv_app, length_app in K |- *. specialize (H n R).
  destruct (T n (B n)) as [E|[E _]]; rewrite E in K; cbn in K; lia.
Qed.

(** "trailers" in TE (§6.5.1, §10.1.4): trailer fields will not be
    dropped, by this client or one behind it.  It is for one connection:
    a proxy that says it speaks for itself, by its configuration. *)
Definition wants_trailers (fs : list field) : bool := mem s_trailers (elems_lower s_te_n fs).
Theorem own_te lv px q q' : FwdReq lv px q q' -> lv = Should -> wants_trailers (req_fields q') = true ->
  mem s_trailers (map lower (list_elems (px_gen px s_te_n))) = true /\ In s_te_n (conn_options (req_fields q')).
Proof.
  intros F -> W. destruct (fq_hop _ _ _ _ F) as (_ & _ & H). unfold wants_trailers, elems_lower in W. destruct (H s_te_n ltac:(cbn; tauto)) as [E|[[E I]|[N _]]]; [rewrite E in W; discriminate W| |congruence].
  rewrite E in W. destruct I as [I|[D _]]; [auto|discriminate].
Qed.
