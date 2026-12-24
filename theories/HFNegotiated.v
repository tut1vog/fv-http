(** * HF-II-E, a server that negotiates, and the whole round (HF81, HF88 to HF90; RFC 9110 §12)

    [HFMethod.app] has one selected representation for each resource and
    state.  Here it depends on the request as well, so the state of the
    server is taken together with the request it is answering:
    [negotiated] makes such an application of any other, and all that is
    proved of applications (conditions, ranges, validators, trips) holds
    of it.

    - [negotiator]: what the server has, heeds and chooses, and which
      names it puts into Vary; [NegotiatorOk]: its duties;
    - [Shows], [NegExchange]: the exchange of such a server, with 200,
      206, 304, 300 and 406.  This is the relation to use for it;
    - [serve_exists]: it can answer every GET and HEAD, whatever their
      conditions and ranges;
    - [negotiated_trip]: from the preferences of the client to the
      representation it gets. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache CacheMore Origin Server Proxy ClientReq SenderRules Client206
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFAgent HFUri HFResource HFVia HFSyntax HFTurn HFReceive HFField HFPartial HFExact HFRelay HFTrip HFCheck HFGenerate HFMedia HFRepr HFValidator
  HFAuth HFAccess HFRequestFields HFAccept HFVary HFNegotiate.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The preferences as fields *)
Definition opt_field {X} (n : bytes) (txt : X -> bytes) (o : option (list X)) : list field := match o with None => [] | Some l => [(n, join_list (map txt l))] end.
Definition ask_fields (p : wishes) : list field :=
  opt_field (B "Accept") range_text (ws_type p) ++ opt_field (B "Accept-Charset") pref_text (ws_charset p) ++ opt_field (B "Accept-Encoding") pref_text (ws_coding p) ++ opt_field (B "Accept-Language") pref_text (ws_language p).
Definition all_ok {X} (P : X -> Prop) (o : option (list X)) : Prop := match o with None => True | Some l => Forall P l end.
Definition AskOk (p : wishes) : Prop :=
  all_ok range_ok (ws_type p) /\ all_ok (pref_ok (matches token)) (ws_charset p) /\ all_ok (pref_ok (matches token)) (ws_coding p) /\ all_ok (pref_ok (matches language_range)) (ws_language p).
Definition Silent (fs : list field) : Prop := forall d, field_values (dim_field d) fs = [].
Lemma opt_values {X} n (txt : X -> bytes) o m : field_values m (opt_field n txt o) = if bytes_eqb (lower n) m then match o with None => [] | Some l => [join_list (map txt l)] end else [].
Proof. destruct o as [l|]; cbn [opt_field]; [|destruct (bytes_eqb _ _); reflexivity]. rewrite fv_cons. destruct (bytes_eqb _ _); reflexivity. Qed.
(** A user agent whose user has no control over the language preference
    MUST NOT send it (§12.5.4).  [control] is a fact about the user agent;
    [may_ask]: what is left of the wishes for it to send. *)
Definition AskBy (control : bool) (p : wishes) : Prop := AskOk p /\ (control = false -> ws_language p = None).
Definition may_ask (control : bool) (p : wishes) : wishes := if control then p else mkWishes (ws_type p) (ws_charset p) (ws_coding p) None.
Theorem may_ask_ok control p : AskOk p -> AskBy control (may_ask control p).
Proof. intros (A & A1 & A2 & A3). destruct control; (split; [repeat split; assumption|]); [discriminate|reflexivity]. Qed.
Theorem ask_control control p fs : AskBy control p -> Silent fs -> LanguageAsked control (fs ++ ask_fields p).
Proof.
  intros [_ H] N X. rewrite fv_app. change (B "accept-language") with (dim_field DLanguage). rewrite (N DLanguage). unfold ask_fields. rewrite !fv_app, !opt_values, (H X). vm_compute. reflexivity.
Qed.
(** The server reads what the client meant: each weight, each range, and
    whether a field is there. *)
Theorem ask_read p fs : AskOk p -> Silent fs -> wishes_of (fs ++ ask_fields p) = p.
Proof.
  intros (A & A1 & A2 & A3) N. assert (V : forall d, field_values (dim_field d) (fs ++ ask_fields p) = field_values (dim_field d) (ask_fields p)) by (intros d; rewrite fv_app, (N d); reflexivity).
  unfold wishes_of. rewrite !V. unfold ask_fields. rewrite !fv_app, !opt_values.
  assert (G : forall o, all_ok range_ok o -> if_there read_accept (match o with None => [] | Some l => [join_list (map range_text l)] end) = o).
  { intros [l|] H; [|reflexivity]. cbn [if_there]. f_equal. apply accept_read. exact (proj1 (accept_written l H)). }
  assert (G' : forall K o, all_ok (pref_ok K) o -> if_there read_prefs (match o with None => [] | Some l => [join_list (map pref_text l)] end) = o).
  { intros K [l|] H; [|reflexivity]. cbn [if_there]. f_equal. exact (prefs_read K l _ (proj1 (prefs_written K l H))). }
  destruct p as [t c e l]. cbn [ws_type ws_charset ws_coding ws_language] in *.
  repeat match goal with |- context [bytes_eqb (lower ?a) (dim_field ?d)] => let v := eval vm_compute in (bytes_eqb (lower a) (dim_field d)) in change (bytes_eqb (lower a) (dim_field d)) with v end.
  cbv iota. cbn [List.app]. rewrite !app_nil_r. rewrite (G t A), (G' _ c A1), (G' _ e A2), (G' _ l A3). reflexivity.
Qed.
Lemma fit_weight a n : Fit a -> n <= full -> Fit (a ++ if n =? full then [] else B ";q=" ++ write_q n).
Proof.
  intros F L. destruct (n =? full); [rewrite app_nil_r; exact F|]. apply fit_around; [exact F| |exact (fit_token _ (qvalue_token _ (proj1 (weight_written n L))))]. repeat (constructor; [vm_compute; reflexivity|]). constructor.
Qed.
Theorem ask_sendable p : AskOk p -> forallb field_ok (ask_fields p) = true.
Proof.
  intros (A & A1 & A2 & A3).
  assert (G : forall X (n : bytes) (txt : X -> bytes) (P : X -> Prop) o, matchb field_name n = true -> (forall x, P x -> Fit (txt x)) -> all_ok P o -> forallb field_ok (opt_field n txt o) = true).
  { intros X n txt P [[|x l]|] N F H; [| |reflexivity].
    - cbn [opt_field forallb map]. rewrite andb_true_r. unfold field_ok. cbn [fst snd]. rewrite N. reflexivity.
    - cbn [opt_field forallb]. rewrite andb_true_r. apply fit_field; [exact N|]. apply fit_join; [discriminate|]. apply Forall_map. eapply Forall_impl; [|exact H]. exact F. }
  assert (PF : forall K x, pref_ok K x -> Fit (pref_text x)) by (intros K x (_ & M & L); exact (fit_weight _ _ (fit_token _ M) L)).
  unfold ask_fields. rewrite !forallb_app, !andb_true_iff. repeat split.
  - apply (G _ _ _ range_ok); [vm_compute; reflexivity| |exact A]. intros x (O & _ & _ & L). exact (fit_weight _ _ (fit_media _ O) L).
  - refine (G _ _ _ _ _ _ (PF _) A1); vm_compute; reflexivity.
  - refine (G _ _ _ _ _ _ (PF _) A2); vm_compute; reflexivity.
  - refine (G _ _ _ _ _ _ (PF _) A3); vm_compute; reflexivity.
Qed.

(** ** The server *)
Section Serve.
Context {St : Type} (A : app St) (C : coders).
Record negotiator := mkNegotiator {
  ng_ranges : scheme_of_ranges;                (* how languages are matched *)
  ng_avail : St -> bytes -> list variant;      (* the representations of a resource; none: it is not negotiated *)
  ng_heeds : St -> bytes -> list dim;          (* the fields it takes into account *)
  ng_sel : St -> request -> selection;         (* its choice; the address of the client and the like are in the state *)
  ng_names : St -> bytes -> list bytes;        (* what it names in Vary *)
  ng_quiet : list bytes;                       (* what it leaves out of Vary on purpose *)
  ng_same : field_eq;                          (* when a field counts as the same, for what Vary says *)
  ng_reuse : St -> bytes -> bool;              (* it wishes the response to be selectively reused *)
  ng_list : St -> bytes -> bytes;              (* the list of alternatives, for 300 and 406 *)
  ng_clock : St -> clock
}.
Variable N : negotiator.
Definition asks (q : request) : bool := get_or_head (req_method q).
Definition Subject (s : St) (q : request) : Prop := asks q = true /\ ng_avail N s (a_target A q) <> [].
(** What one request has in common with another for Vary: a retrieval
    from the same resource. *)
Definition same_ask (u : bytes) (q q' : request) : Prop := asks q = true /\ asks q' = true /\ a_target A q = u /\ a_target A q' = u.
Record NegotiatorOk (lv : level) : Prop := mkNegotiatorOk {
  no_ranges : RangesOk (ng_ranges N);
  no_sel : forall s q, Subject s q -> Negotiates (ng_ranges N) lv (ng_heeds N s (a_target A q)) (wishes_of (req_fields q)) (ng_avail N s (a_target A q)) (ng_sel N s q);
  no_about : forall s u v, Offers (ng_avail N s u) v -> AboutOk (vr_about v) /\ Applied C (ab_codings (vr_about v)) (ab_data (vr_about v)) (vr_body v);
  no_names : forall s u, Forall (matches token) (ng_names N s u) /\ (ng_reuse N s u = true -> ng_names N s u <> []);
  (* what Vary says of the choice is so *)
  no_vary : forall s u, SelectedBy (same_ask u) (ng_sel N s) (ng_same N) (ng_quiet N) (vary_field (ng_names N s u));
  no_same : Wider exact_eq (ng_same N);
  no_list : forall s u, ng_list N s u <> [];
  no_clock : forall s, ClockOk (ng_clock N s)
}.
(** The representation it shows: as [HFValidator.describe] has it, with
    Vary. *)
Definition shown (s : St) (u : bytes) (v : variant) : repr := mkRepr (vr_body v) (describe (ng_clock N s) (vr_about v) ++ vary_field (ng_names N s u)).
Definition selected (x : St * request) (u : bytes) : option repr :=
  if asks (snd x) && bytes_eqb u (a_target A (snd x)) then
    match ng_avail N (fst x) u with
    | [] => a_cur A (fst x) u
    | _ => match ng_sel N (fst x) (snd x) with Chosen v => Some (shown (fst x) u v) | _ => None end
    end
  else a_cur A (fst x) u.
Definition Refused (x : St * request) : Prop := Subject (fst x) (snd x) /\ ng_sel N (fst x) (snd x) = NoneFits.
Definition negotiated : app (St * request) :=
  mkApp (St * request) (a_kind A) (a_general A) selected (a_target A) (a_implemented A) (fun x => a_allow A (fst x)) (a_defined A) (fun x => a_put A (fst x))
    (fun x q y l => a_act A (fst x) q (fst y) l /\ snd y = snd x) (fun x q y => a_partial A (fst x) q (fst y) /\ snd y = snd x)
    (fun x q st => a_early A (fst x) q st \/ (st = 406 /\ Refused x))
    (fun q x y => a_side A q (fst x) (fst y) /\ snd y = snd x)
    (fun x q c => a_sit A (fst x) q c \/ (c = SNotAcceptable /\ Refused x))
    (fun x => a_temporary A (fst x)) (fun x => a_preferred A (fst x)) (a_reflect A) (a_resolve A)
    (mkRules (fun x => r_consistent (a_rules A) (fst x)) (r_known (a_rules A)) (r_partial_put (a_rules A)) (r_extends (a_rules A)) (fun x => r_moved (a_rules A) (fst x)) (fun x => r_options (a_rules A) (fst x)) (r_sensitive (a_rules A)) (r_read_image (a_rules A)))
    (a_late A).
(** Where nothing is negotiated, it is the application it was. *)
Theorem not_negotiated x u : ng_avail N (fst x) u = [] \/ asks (snd x) = false \/ u <> a_target A (snd x) -> a_cur negotiated x u = a_cur A (fst x) u.
Proof.
  cbn [negotiated a_cur]. unfold selected. intros [E|[E|E]]; [rewrite E; destruct (_ && _); reflexivity|rewrite E; reflexivity|].
  destruct (bytes_eqb u (a_target A (snd x))) eqn:X; [apply bytes_eqb_eq in X; contradiction|]. rewrite andb_false_r. reflexivity.
Qed.
Lemma selected_chosen s q v : Subject s q -> ng_sel N s q = Chosen v -> a_cur negotiated (s, q) (a_target A q) = Some (shown s (a_target A q) v).
Proof.
  intros [K E] S0. cbn [negotiated a_cur]. unfold selected. cbn [fst snd]. rewrite K, (proj2 (bytes_eqb_eq _ _) eq_refl), S0. cbn [andb]. destruct (ng_avail N s (a_target A q)); [contradiction|reflexivity].
Qed.
Lemma selected_none s q : Subject s q -> (forall v, ng_sel N s q <> Chosen v) -> a_cur negotiated (s, q) (a_target A q) = None.
Proof.
  intros [K E] S0. cbn [negotiated a_cur]. unfold selected. cbn [fst snd]. rewrite K, (proj2 (bytes_eqb_eq _ _) eq_refl). cbn [andb]. destruct (ng_avail N s (a_target A q)); [contradiction|]. destruct (ng_sel N s q) as [w| |]; [destruct (S0 w eq_refl)|reflexivity|reflexivity].
Qed.

(** ** What its responses say (HF89)

    A representation is sent with 200, whole, or as [HFProcessing] makes
    of that a 206 or a 304; 406 is for "none fits", 300 for a list.  A
    list or a refusal is no 200, and since there are representations the
    answer is not 404 either.  Of course the server may fail for another
    reason, with a 4xx or a 5xx. *)
Definition told : list nat := [200; 206; 300; 304; 406].
Record Shows (lv : level) (s : St) (q : request) (r : resp) : Prop := mkShows {
  sw_406 : status r = 406 -> ng_sel N s q = NoneFits;
  sw_none : ng_sel N s q = NoneFits -> 400 <= status r /\ status r <> 404 /\ status r <> 410;
  sw_300 : status r = 300 -> ng_sel N s q = Listed;
  sw_list : ng_sel N s q = Listed -> 300 <= status r /\ status r <> 304 /\ status r <> 404 /\ status r <> 410;
  sw_about : forall v, ng_sel N s q = Chosen v -> status r = 200 ->
    exists org, Described lv C (ng_clock N s) org (vr_about v) (req_method q <> s_HEAD_c) (rfields r) (vr_body v);
  sw_vary : In (status r) told -> VarySent lv (ByOrigin (ng_reuse N s (a_target A q))) (rfields r) /\
    SelectedBy (same_ask (a_target A q)) (ng_sel N s) (ng_same N) (ng_quiet N) (rfields r)
}.
Definition NegExchange (L : local) (lv : level) (s : St) (q : request) (s' : St) (r : resp) : Prop :=
  Exchange negotiated L lv (s, q) q (s', q) r /\ (Subject s q -> Shows lv s q r).

(** *** What a retrieval can come to *)
Lemma retrieval_cases {T} (D : app T) L lv x q y r : asks q = true -> Exchange D L lv x q y r ->
  (exists y1, Effect D lv x (bare q) y1 r) \/
  (exists base, base_of D L lv x q base /\ Gen304 lv (method_ctx D L lv x q) q base r) \/
  (exists l base parts multi, base_of D L lv x q base /\ status base = 200 /\ req_method q = s_GET /\ Gen206 lv (method_ctx D L lv x q) q l base parts multi r) \/
  400 <= status r.
Proof.
  intros K [y' r' P (y1 & E & _)|o y' r' P O _|o y' r' P O _|y' r' P (_ & F & _) _].
  - left. exists y1. exact E.
  - inversion P as [? ? H|? ? H|? ? H|base r0 Ad V B G F|e r0 Ad V S0 F X|r0 Ad V AP SC Z NE F|b r0 Ad V B I|b base l parts multi r0 Ad V B G R Y Z F|b base R0 r0 Ad V B G R Y Z F X|b base Ad V B G R]; subst o; destruct O as [O|[O|O]]; try discriminate O; injection O as ->.
    + right. left. exists base. auto.
    + right. right. right. lia.
    + exfalso. unfold asks, get_or_head in K. apply orb_true_iff in K as [K|K]; apply bytes_eqb_eq in K; rewrite K in SC; discriminate SC.
  - inversion P as [? ? H|? ? H|? ? H|base r0 Ad V B G F|e r0 Ad V S0 F X|r0 Ad V AP SC Z NE F|b r0 Ad V B I|b base l parts multi r0 Ad V B G R Y Z F|b base R0 r0 Ad V B G R Y Z F X|b base Ad V B G R]; subst o; destruct O as [O|O]; try discriminate O; injection O as ->.
    + right. right. left. exists l, base, parts, multi. destruct G as (G1 & G2 & _). subst b. destruct (go_open _ _ _ _ V eq_refl) as (M & _). auto.
    + right. right. right. destruct Z as [Z _]. lia.
  - right. right. right. unfold is_4xx in F. apply andb_true_iff in F as [F _]. apply Nat.leb_le in F. exact F.
Qed.
Lemma core_whole {T} (D : app T) lv x q y r : req_method q = s_GET -> Core D lv x q y r -> status r = 200 \/ status r = 203 \/ status r = 204 \/ (300 <= status r /\ status r <> 304).
Proof.
  intros M (H & _). inversion H; subst; repeat match goal with X : context [req_method q] |- _ => match type of X with req_method q = s_GET => fail 1 | _ => rewrite M in X end end; try discriminate; try lia.
  - match goal with X : s_GET = s_POST_h \/ _ |- _ => destruct X; discriminate end.
  - match goal with X : RedirectOk _ _ _ _ |- _ => destruct X as (X1 & X2 & _) end. lia.
  - match goal with X : ErrorOk _ _ _ _ |- _ => destruct X as (X1 & _) end. lia.
Qed.
Lemma effect_whole {T} (D : app T) lv x q y r : asks q = true -> Effect D lv x q y r -> status r = 200 \/ status r = 203 \/ status r = 204 \/ (300 <= status r /\ status r <> 304).
Proof.
  intros K. unfold Effect. destruct (is_m s_HEAD_c q) eqn:E.
  - intros (g & G & S0 & _). rewrite S0. exact (core_whole D lv x (as_get q) y g eq_refl G).
  - apply core_whole. unfold asks, get_or_head in K. unfold is_m in E. rewrite E, orb_false_r in K. apply bytes_eqb_eq. exact K.
Qed.
Variable target_bare : forall q, a_target A (bare q) = a_target A q.   (* the target does not hang on Range or a condition, §7.1 *)
(** A 200 to GET is the whole of the representation that was chosen. *)
Theorem negotiated_200 L lv s q s' r : NegExchange L lv s q s' r -> Subject s q -> req_method q = s_GET -> status r = 200 ->
  exists v, ng_sel N s q = Chosen v /\ rbody r = vr_body v.
Proof.
  intros [E _] SJ M Z. pose proof (proj1 SJ) as K. destruct (retrieval_cases _ _ _ _ _ _ _ K E) as [(y1 & F)|[(b & _ & G & _)|[(l & b & ps & mu & _ & _ & _ & G & _)|H]]]; try congruence; [|lia].
  destruct (get_200 negotiated lv (s, q) (bare q) y1 r M F Z) as (p & P & B0 & _). cbn [negotiated a_target] in P. rewrite target_bare in P. change (a_cur negotiated (s, q) (a_target A q) = Some p) in P.
  destruct (ng_sel N s q) as [v| |] eqn:S0; [exists v; split; [reflexivity|]; rewrite (selected_chosen s q v SJ S0) in P; injection P as <-; exact B0|..]; rewrite (selected_none s q SJ) in P by (intros v; rewrite S0; discriminate); discriminate P.
Qed.
(** A 206 has pieces of it, each in its place, and the Vary and the tag of
    the whole. *)
Theorem negotiated_206 L lv s q s' r : NegExchange L lv s q s' r -> Subject s q -> status r = 206 ->
  exists v l, ng_sel N s q = Chosen v /\ l <> [] /\ Holds206 r l /\ Forall (InData (vr_body v)) l.
Proof.
  intros [E _] SJ Z. pose proof (proj1 SJ) as K. destruct (retrieval_cases _ _ _ _ _ _ _ K E) as [(y1 & F)|[(b & _ & G & _)|[(l & b & ps & mu & ((y1 & F) & _) & Z0 & M & G)|H]]]; [| congruence| |lia].
  - exfalso. pose proof (effect_whole _ _ _ (bare q) _ _ K F). lia.
  - destruct (get_200 negotiated lv (s, q) (bare q) y1 b M F Z0) as (p & P & _). cbn [negotiated a_target] in P. rewrite target_bare in P. change (a_cur negotiated (s, q) (a_target A q) = Some p) in P.
    assert (V : exists v, ng_sel N s q = Chosen v /\ p_data p = vr_body v).
    { destruct (ng_sel N s q) as [v| |] eqn:S0; [exists v; split; [reflexivity|]; rewrite (selected_chosen s q v SJ S0) in P; injection P as <-; reflexivity|..]; rewrite (selected_none s q SJ) in P by (intros v; rewrite S0; discriminate); discriminate P. }
    destruct V as (v & S0 & D). set (x := method_ctx negotiated L lv (s, q) q) in *.
    assert (X : x_data x = vr_body v). { rewrite <- D. subst x. unfold method_ctx. cbn [x_data negotiated a_target]. rewrite target_bare. change (match a_cur negotiated (s, q) (a_target A q) with Some p0 => p_data p0 | None => [] end = p_data p). rewrite P. reflexivity. }
    pose proof G as (_ & NE & PS & _). exists v, (map (fun p => (fst p, partial_body (x_data x) p)) ps). split; [exact S0|]. split; [destruct ps; [congruence|discriminate]|]. split; [exact (gen206_read _ _ _ _ _ _ _ _ G)|].
    rewrite <- X. apply Forall_forall. intros y I. apply in_map_iff in I as ([a z] & <- & I). rewrite Forall_forall in PS. assert (W : a <= z < length (x_data x)) by (apply (PS _ I)).
    destruct (partial_body_exact _ a z W) as [LE _]. unfold InData, true_piece. cbn [fst snd CacheMore.p_first CacheMore.p_data]. rewrite LE. split; [reflexivity|lia].
Qed.
(** 406 is for "nothing suits", by the one judge the server has in this
    negotiation.  What suits by every reading rules it out; what suits by
    one reading only does not ([HFNegotiate.conflict_open]). *)
Theorem negotiated_406 L lv s q s' r : NegotiatorOk lv -> NegExchange L lv s q s' r -> Subject s q -> status r = 406 ->
  let h := ng_heeds N s (a_target A q) in let p := wishes_of (req_fields q) in let av := ng_avail N s (a_target A q) in
  (exists J, JudgeOk (ng_ranges N) p J /\ forall u, In u av -> ~ SuitsBy J h (vr_about u)) /\ forall u, In u av -> ~ MustSuit (ng_ranges N) p h (vr_about u).
Proof.
  intros K [_ W] SJ Z h p av. pose proof (no_sel lv K s q SJ) as G. rewrite (sw_406 _ _ _ _ (W SJ) Z) in G. split; [|intros u I M; exact (not_406 _ _ _ _ _ _ I M G)].
  destruct G as (J & JK & G). exists J. split; [exact JK|]. intros u I M. apply (proj1 (by_406 J lv h p av) G). exists u. split; assumption.
Qed.
(** With 200: by that judge, what is sent suits if anything does.  So if
    something suits by every reading, what is sent suits by one at least. *)
Theorem negotiated_suits lv s q v : NegotiatorOk lv -> Subject s q -> ng_sel N s q = Chosen v ->
  let h := ng_heeds N s (a_target A q) in let p := wishes_of (req_fields q) in let av := ng_avail N s (a_target A q) in
  (exists J, JudgeOk (ng_ranges N) p J /\ forall u, In u av -> SuitsBy J h (vr_about u) -> SuitsBy J h (vr_about v)) /\
  forall u, In u av -> MustSuit (ng_ranges N) p h (vr_about u) -> MaySuit (ng_ranges N) p h (vr_about v).
Proof.
  intros K SJ S0 h p av. pose proof (no_sel lv K s q SJ) as G. rewrite S0 in G. split; [|intros u I F; exact (suits_if_possible _ _ _ _ _ _ _ G I F)].
  destruct G as (J & JK & G). exists J. split; [exact JK|]. intros u I. exact (by_suits J lv h p av v u G I).
Qed.
(** For the cache (HF-IV): a request that the Vary of a stored response
    matches is one for which the server makes the same choice.  This is
    for a cache whose equality is the one for which the Vary is a true
    one, or a narrower one ([vary_match] is the narrowest); for the same
    state of the server; and about the choice only, not about whether the
    response may be reused. *)
Theorem negotiated_reuse L lv s q s' r st q1 E : NegExchange L lv s q s' r -> Subject s q -> In (status r) told -> Wider E (ng_same N) ->
  s_resp st = rfields r -> s_req st = req_fields q -> asks q1 = true -> a_target A q1 = a_target A q -> Matches E (req_fields q1) st -> Agree (ng_same N) (ng_quiet N) (req_fields q1) (req_fields q) ->
  ng_sel N s q1 = ng_sel N s q.
Proof.
  intros [_ W] SJ T WE E1 E2 K1 U [M1 M2] Q. destruct (sw_vary _ _ _ _ (W SJ) T) as [_ V]. rewrite <- E1 in V.
  exact (vary_reuse _ _ _ _ st q q1 V E2 (conj K1 (conj (proj1 SJ) (conj U eq_refl))) (conj M1 (agree_wider _ _ _ _ _ WE M2)) Q).
Qed.
Theorem negotiated_vary_match L lv s q s' r st q1 : NegotiatorOk lv -> NegExchange L lv s q s' r -> Subject s q -> In (status r) told ->
  s_resp st = rfields r -> s_req st = req_fields q -> asks q1 = true -> a_target A q1 = a_target A q -> vary_match (req_fields q1) st = true -> Agree (ng_same N) (ng_quiet N) (req_fields q1) (req_fields q) ->
  ng_sel N s q1 = ng_sel N s q.
Proof. intros K X SJ T E1 E2 K1 U M Q. apply (negotiated_reuse L lv s q s' r st q1 exact_eq); auto; [exact (no_same lv K)|apply match_agrees; exact M]. Qed.
(** Two variants with one strong tag are the same octets
    ([HFValidator.TagsMarked], over all requests as over all time): so a
    304, or a range with If-Range, never mixes a gzip with a plain one. *)
Theorem tags_tell Past u s q v s0 q0 v0 e e0 : TagsMarked negotiated Past u -> Past (s, q) -> Past (s0, q0) -> Subject s q -> Subject s0 q0 -> a_target A q = u -> a_target A q0 = u ->
  ng_sel N s q = Chosen v -> ng_sel N s0 q0 = Chosen v0 -> tag_of (p_fields (shown s u v)) = Some e -> tag_of (p_fields (shown s0 u v0)) = Some e0 -> StrongEq e e0 -> vr_body v = vr_body v0.
Proof.
  intros T P P0 SJ SJ0 <- U0 S0 S1 E E0 Q. pose proof (selected_chosen _ _ _ SJ S0) as V. pose proof (selected_chosen _ _ _ SJ0 S1) as V0. rewrite U0 in V0.
  exact (T _ _ e e0 (ex_intro _ (s, q) (conj P V)) (ex_intro _ (s0, q0) (conj P0 V0)) E E0 Q).
Qed.

(** *** It can always answer

    A server that is allowed to serve the request can answer it with all
    that is asked above, whatever conditions and ranges it carries. *)
Lemma describe_none k a n : ~ In n [s_ctype; s_ce; s_cl; s_etag; s_last_modified] -> field_values n (describe k a) = [].
Proof.
  intros I. assert (X : forall m v, In (lower m) [s_ctype; s_ce; s_cl; s_etag; s_last_modified] -> field_values n [(m, v)] = []).
  { intros m v J. rewrite fv_cons. replace (bytes_eqb (lower m) n) with false; [reflexivity|]. symmetry. apply not_true_iff_false. intros Y. apply bytes_eqb_eq in Y. rewrite Y in J. exact (I J). }
  unfold describe, ctype_field, encoding_field, lang_field, tag_stamp, lm_stamp. rewrite !fv_app.
  repeat match goal with |- context [match ?o with _ => _ end] => destruct o end; rewrite ?X by (vm_compute; tauto); reflexivity.
Qed.
Lemma vary_only l n : n <> s_vary -> field_values n (vary_field l) = [].
Proof. intros I. destruct l as [|x l]; [reflexivity|]. unfold vary_field. rewrite fv_cons. replace (bytes_eqb (lower (B "Vary")) n) with false; [reflexivity|]. symmetry. apply not_true_iff_false. intros Y. apply bytes_eqb_eq in Y. exact (I (eq_sym Y)). Qed.
Lemma described_fields lv k org a has fs fs' body : (forall n, In n [s_ctype; s_ce; s_cl; s_etag; s_last_modified; Cache.s_date] -> field_values n fs' = field_values n fs) ->
  Described lv C k org a has fs body -> Described lv C k org a has fs' body.
Proof.
  intros E [D1 D2 D3 D4 D5 D6]. pose proof (E s_ctype ltac:(cbn; tauto)) as E1. pose proof (E s_ce ltac:(cbn; tauto)) as E2. pose proof (E s_cl ltac:(cbn; tauto)) as E3. pose proof (E s_etag ltac:(cbn; tauto)) as E4. pose proof (E s_last_modified ltac:(cbn; tauto)) as E5. pose proof (E _ ltac:(do 5 right; left; reflexivity)) as E6.
  constructor; [unfold CtypeSent in *; rewrite E1; exact D1| |exact D3| | |].
  - destruct D2 as [X Y Z]. constructor; unfold codings in *; rewrite ?E2; assumption.
  - unfold LanguageSent in *. rewrite E3. exact D4.
  - destruct D5 as [X Y Z]. constructor; rewrite ?E4; assumption.
  - destruct D6 as [W X Y Z T U]. constructor; rewrite ?E5, ?E6; assumption.
Qed.
Definition answer (s : St) (q : request) (m : bytes) : resp :=
  let u := a_target A q in let body w := if bytes_eqb m s_HEAD_c then [] else w in
  match ng_sel N s q with
  | Chosen v => mkResp 200 (p_fields (shown s u v)) (body (vr_body v))
  | NoneFits => mkResp 406 (vary_field (ng_names N s u)) (body (ng_list N s u))
  | Listed => mkResp 300 (vary_field (ng_names N s u)) (body (ng_list N s u))
  end.
Lemma answer_none s q m n : ~ In n [s_ctype; s_ce; s_cl; s_etag; s_last_modified; s_vary] -> values n (answer s q m) = [].
Proof.
  intros I. assert (V : n <> s_vary) by (intros ->; apply I; cbn; tauto). unfold values, answer. destruct (ng_sel N s q); cbn [rfields shown p_fields]; rewrite ?fv_app, ?(vary_only _ n V); [|reflexivity|reflexivity].
  rewrite describe_none; [reflexivity|]. intros J. apply I. cbn in *. tauto.
Qed.
Lemma wire_lines st fs b : (forall f, In f fs -> field_ok f = true /\ (In (lower (fst f)) sl_list_names -> full_line (snd f) = true) /\ ~ In (lower (fst f)) (sl_cache_control :: wire_free)) -> st <> 426 -> Wire (mkResp st fs b).
Proof.
  intros H N0. assert (V : forall n v, In v (field_values n fs) -> exists f, In f fs /\ lower (fst f) = n /\ snd f = v).
  { intros n v I. unfold field_values in I. apply in_map_iff in I as (f & E & I). apply filter_In in I as [I X]. apply bytes_eqb_eq in X. exists f. auto. }
  assert (Z : forall n, In n (sl_cache_control :: wire_free) -> field_values n fs = []).
  { intros n I. destruct (field_values n fs) as [|v l] eqn:E; [reflexivity|]. destruct (V n v) as (f & J & X & _); [rewrite E; left; reflexivity|]. exfalso. apply (proj2 (proj2 (H f J))). rewrite X. exact I. }
  split; [apply forallb_forall; intros f I; apply (H f I)|]. split; [|split; [intros n I; apply Z; right; exact I|exact N0]]. cbn [rfields]. unfold sender_lists_ok. apply andb_true_iff. split.
  - unfold no_empty_elems. apply forallb_forall. intros n I. unfold list_lines_ok. apply orb_true_iff. left. apply forallb_forall. intros v J. destruct (V n v J) as (f & F & <- & <-). exact (proj1 (proj2 (H f F)) I).
  - unfold cc_delta_ok. rewrite Z by (left; reflexivity). reflexivity.
Qed.
Lemma full_join l : l <> [] -> Forall (matches token) l -> full_line (join_list l) = true.
Proof.
  intros E F. assert (P : Forall plain_elem l).
  { eapply Forall_impl; [|exact F]. intros t M. split; [intros ->; apply matchb_spec in M; discriminate M|]. apply Forall_forall. intros b I. pose proof (proj1 (Forall_forall _ _) (token_all t M) b I) as X. cbn beta in X. split; [intros ->; vm_compute in X; discriminate X|]. split; [intros ->; vm_compute in X; discriminate X|]. apply not_true_iff_false. intros Y. destruct b; try discriminate Y; vm_compute in X; discriminate X. }
  destruct (join_list_elems l P E) as [_ H]. unfold full_line. apply forallb_forall. intros u I. rewrite Forall_forall in H. specialize (H u I). destruct (trim u); [contradiction|reflexivity].
Qed.
Lemma answer_wire lv s q m : NegotiatorOk lv -> Subject s q -> Wire (answer s q m).
Proof.
  intros K SJ. destruct (no_names lv K s (a_target A q)) as [NT _].
  assert (VF : forall f, In f (vary_field (ng_names N s (a_target A q))) -> field_ok f = true /\ (In (lower (fst f)) sl_list_names -> full_line (snd f) = true) /\ ~ In (lower (fst f)) (sl_cache_control :: wire_free)).
  { intros f I. destruct (ng_names N s (a_target A q)) as [|x l] eqn:E; [destruct I|]. destruct I as [<-|[]]. split; [apply fit_field; [vm_compute; reflexivity|apply fit_list; [discriminate|exact NT]]|]. split; [intros _; apply full_join; [discriminate|exact NT]|]. vm_compute. intuition discriminate. }
  unfold answer. destruct (ng_sel N s q) as [v| |] eqn:S0; [|apply wire_lines; [exact VF|discriminate]..]. apply wire_lines; [|discriminate].
  assert (OF : Offers (ng_avail N s (a_target A q)) v) by (pose proof (no_sel lv K s q SJ) as G; rewrite S0 in G; exact (chosen_offered _ _ _ _ _ _ G)). destruct (no_about lv K s _ v OF) as [O _].
  intros f I. cbn [shown p_fields] in I. apply in_app_iff in I as [I|I]; [|exact (VF f I)]. split; [exact (proj1 (Forall_forall _ _) (describe_sendable _ _ (no_clock lv K s) O) f I)|].
  destruct O as (_ & O2 & _). unfold describe, ctype_field, encoding_field, lang_field, tag_stamp, lm_stamp in I. rewrite !in_app_iff in I. repeat (destruct I as [I|I]);
    repeat match goal with X : In f (match ?o with _ => _ end) |- _ => destruct o eqn:? end; try contradiction; destruct I as [<-|[]]; (split; [|vm_compute; intuition discriminate]).
  all: try (intros X; exfalso; vm_compute in X; intuition discriminate).
  intros _. apply full_join; [discriminate|exact O2].
Qed.
Variable target_get : forall q, a_target A (as_get q) = a_target A q.
Hypothesis serves : ServerOk A.
(** The method is implemented, and allowed for the resource. *)
Definition Open (s : St) (q : request) : Prop := a_implemented A (req_method q) = true /\ a_implemented A s_GET = true /\ In s_GET (a_allow A s (a_target A q)).
Lemma answer_core lv s q g : NegotiatorOk lv -> Subject s q -> Open s q -> (ng_sel N s q = Listed -> a_preferred A s g = false) ->
  req_method g = s_GET -> a_target A g = a_target A q -> Core negotiated Should (s, q) g (s, q) (answer s q s_GET).
Proof.
  intros K SJ (_ & O1 & O2) PF M U. assert (SV : Served negotiated (s, q) g). { split; [cbn; rewrite M; exact O1|]. unfold Allowed. cbn. rewrite M, U. exact O2. }
  assert (NN : forall n, ~ In n [s_ctype; s_ce; s_cl; s_etag; s_last_modified; s_vary] -> values n (answer s q s_GET) = []) by (intros n; apply answer_none).
  assert (NB : ng_sel N s q = NoneFits \/ ng_sel N s q = Listed -> rbody (answer s q s_GET) <> []) by (intros H; unfold answer; destruct H as [-> | ->]; exact (no_list lv K s _)).
  split; [|split; [|split]].
  - destruct (ng_sel N s q) as [v| |] eqn:S0.
    + apply (A_get negotiated Should (s, q) g (shown s (a_target A q) v)); [exact M|exact SV|cbn [negotiated a_target]; rewrite U; exact (selected_chosen s q v SJ S0)|apply same_refl|..]; unfold answer; rewrite S0.
      * left. reflexivity.
      * reflexivity.
      * intros n _. right. reflexivity.
      * intros _ n _. reflexivity.
    + apply answers_err; [|unfold answer; rewrite S0; discriminate]. split; [unfold answer; rewrite S0; cbn; lia|]. split; [unfold answer; rewrite S0; cbn; left; right; split; [reflexivity|split; [exact SJ|exact S0]]|]. split.
      * assert (Z : status (answer s q s_GET) = 406) by (unfold answer; rewrite S0; reflexivity). split; [|rewrite Z; repeat split; intros; discriminate].
        intros n I. rewrite Z in I. exfalso. cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
      * intros _ _. apply NB. left. reflexivity.
    + apply A_redirect; [apply same_refl|]. assert (Z : status (answer s q s_GET) = 300) by (unfold answer; rewrite S0; reflexivity). unfold RedirectOk. rewrite Z.
      split; [lia|]. do 3 (split; [discriminate|]). split; [left; apply NN; vm_compute; intuition discriminate|]. split; [discriminate|]. split; [|intros _ _ _; apply NB; right; reflexivity].
      intros _ [I|[_ I]]; [exfalso; cbn in I; intuition discriminate|]. cbn in I. rewrite (PF eq_refl) in I. discriminate I.
  - apply framed_bare; [apply NN; vm_compute; intuition discriminate|apply NN; vm_compute; intuition discriminate|]. rewrite M. unfold answer. destruct (ng_sel N s q); intros [X|X]; discriminate X.
  - exact serves.
  - exists Dispatched. split; [intros u X; rewrite M in X; discriminate X|]. intros _. destruct SV as [V1 V2]. split; [|split].
    + intros X. cbn in V1, X. congruence.
    + intros _ X. destruct (X V2).
    + rewrite M. discriminate.
Qed.
Lemma answer_effect lv s q : NegotiatorOk lv -> Subject s q -> Open s q -> (ng_sel N s q = Listed -> a_preferred A s (checked (bare q)) = false) ->
  Effect negotiated Should (s, q) (bare q) (s, q) (answer s q (req_method q)).
Proof.
  intros K SJ O PF. pose proof (proj1 SJ) as K1. unfold checked in PF. unfold Effect. change (is_m s_HEAD_c (bare q)) with (bytes_eqb (req_method q) s_HEAD_c) in *. destruct (bytes_eqb (req_method q) s_HEAD_c) eqn:E.
  - pose proof E as E'. apply bytes_eqb_eq in E'. exists (answer s q s_GET). split; [apply (answer_core lv); auto; rewrite target_get; apply target_bare|]. rewrite E'.
    assert (V : forall n, values n (answer s q s_HEAD_c) = values n (answer s q s_GET)) by (intros n; unfold answer, values; destruct (ng_sel N s q); reflexivity).
    assert (L : forall n, ~ In n [s_ctype; s_ce; s_cl; s_etag; s_last_modified; s_vary] -> values n (answer s q s_HEAD_c) = []) by (intros n; apply answer_none).
    split; [unfold answer; destruct (ng_sel N s q); reflexivity|]. split; [apply framed_bare; [apply L; vm_compute; intuition discriminate|apply L; vm_compute; intuition discriminate|intros _; unfold answer; destruct (ng_sel N s q); reflexivity]|].
    split; [left; apply L; vm_compute; intuition discriminate|]. split; [intros n _; apply V|intros _ n _ _; left; apply V].
  - unfold asks, get_or_head in K1. rewrite E, orb_false_r in K1. pose proof K1 as M. apply bytes_eqb_eq in M. rewrite M. apply (answer_core lv); auto.
Qed.
Lemma told_vary lv s q fs m : NegotiatorOk lv -> field_values s_vary fs = values s_vary (answer s q m) ->
  VarySent Should (ByOrigin (ng_reuse N s (a_target A q))) fs /\ SelectedBy (same_ask (a_target A q)) (ng_sel N s) (ng_same N) (ng_quiet N) fs.
Proof.
  intros K E. set (u := a_target A q) in *. assert (E' : field_values s_vary fs = field_values s_vary (vary_field (ng_names N s u))).
  { rewrite E. unfold values, answer. fold u. destruct (ng_sel N s q); cbn [rfields shown p_fields]; [|reflexivity|reflexivity]. rewrite fv_app, describe_none by (vm_compute; intuition discriminate). reflexivity. }
  assert (EN : vary_names fs = vary_names (vary_field (ng_names N s u))) by (unfold vary_names; rewrite E'; reflexivity).
  destruct (no_names lv K s u) as [T1 T2]. split; [|unfold SelectedBy; rewrite EN; exact (no_vary lv K s u)].
  destruct (ng_names N s u) as [|x l] eqn:NM.
  - constructor; [exists []; right; exact E'|discriminate|]. intros _ Y. injection Y as Y. destruct (T2 Y eq_refl).
  - assert (W : VarySent Should (ByOrigin true) (vary_field (x :: l) ++ [])) by (apply vary_written; [reflexivity|exact T1|discriminate]). rewrite app_nil_r in W. destruct W as [W1 W2 W3].
    constructor; [rewrite E'; exact W1|discriminate|]. intros _ _. rewrite EN. exact (W3 eq_refl eq_refl).
Qed.
Lemma answer_shows lv s q : NegotiatorOk lv -> Subject s q -> Shows Should s q (answer s q (req_method q)).
Proof.
  intros K SJ. set (r := answer s q (req_method q)). assert (T : (forall v, ng_sel N s q = Chosen v -> status r = 200) /\ (ng_sel N s q = NoneFits -> status r = 406) /\ (ng_sel N s q = Listed -> status r = 300)) by (subst r; unfold answer; destruct (ng_sel N s q); repeat split; intros; congruence).
  destruct T as (T1 & T2 & T3). constructor.
  - intros Z. destruct (ng_sel N s q) as [v| |]; [rewrite (T1 v eq_refl) in Z; discriminate Z|reflexivity|rewrite (T3 eq_refl) in Z; discriminate Z].
  - intros X. rewrite (T2 X). lia.
  - intros Z. destruct (ng_sel N s q) as [v| |]; [rewrite (T1 v eq_refl) in Z; discriminate Z|rewrite (T2 eq_refl) in Z; discriminate Z|reflexivity].
  - intros X. rewrite (T3 X). lia.
  - intros v S0 _. exists (sent_at (ng_clock N s)). set (u := a_target A q).
    assert (OF : Offers (ng_avail N s u) v) by (pose proof (no_sel lv K s q SJ) as G; rewrite S0 in G; exact (chosen_offered _ _ _ _ _ _ G)). destruct (no_about lv K s u v OF) as [O AP].
    apply (described_fields Should _ _ _ _ (describe (ng_clock N s) (vr_about v))); [|exact (describe_ok C _ _ _ _ (no_clock lv K s) O AP)].
    intros n I. subst r. unfold answer. rewrite S0. cbn [rfields shown p_fields]. rewrite fv_app, (vary_only _ n), app_nil_r; [reflexivity|]. intros ->. vm_compute in I. intuition discriminate.
  - intros _. exact (told_vary lv s q (rfields r) (req_method q) K eq_refl).
Qed.
(** The same context, but with one answer to the bare request: what
    [HFProcessing.exec] makes of that answer is made of no other. *)
Definition only (x : ctx) (b : resp) : ctx :=
  mkCtx (x_role x) (x_year x) (x_rep x) (x_selects x) (x_pre x) (eq b) (x_data x) (x_applied x) (x_range x) (x_bytes x) (x_other x) (x_small x) (x_gap x) (x_uri x) (x_store x).
Theorem serve_exists L s q : NegotiatorOk Should -> Subject s q -> Open s q -> (ng_sel N s q = Listed -> a_preferred A s (checked (bare q)) = false) -> (forall k a, exists b, a_side A k a b) ->
  exists n s' r, NegExchange (with_pre n L) Should s q s' r /\ Wire r.
Proof.
  intros K SJ O PF SD. set (b := answer s q (req_method q)). set (LL := with_pre (status b) L). set (x := method_ctx negotiated LL Should (s, q) q). pose proof (proj1 SJ) as K1.
  pose proof (answer_effect Should s q K SJ O PF) as EF. fold b in EF. pose proof (answer_shows Should s q K SJ) as SH. fold b in SH.
  assert (OC : one_ctype b).
  { unfold one_ctype, b, answer. destruct (ng_sel N s q) as [v| |]; cbn [rfields shown p_fields]; [|rewrite vary_only by (vm_compute; discriminate); cbn; lia..]. rewrite fv_app, (vary_only _ s_content_type) by (vm_compute; discriminate). rewrite app_nil_r.
    change s_content_type with s_ctype. rewrite (proj1 (describe_values _ _)). destruct (ab_type (vr_about v)) as [m|]; cbn; lia. }
  assert (BO : base_of negotiated LL Should (s, q) q b) by (split; [exists (s, q); exact EF|split; [exact OC|reflexivity]]).
  assert (W : wf (only x b) q).
  { constructor; cbn [only x_base x_pre x_data x_store]; [intros _; exists b; reflexivity|intros _ r <-; reflexivity| |intros st []]. intros r <- M Z.
    destruct (get_200 negotiated Should (s, q) (bare q) (s, q) b M EF Z) as (p & P & B0 & _). subst x. unfold method_ctx. cbn [x_data]. rewrite P. exact B0. }
  destruct (chosen_exists x q b) as [bnd CH].
  pose proof (exec_level Should (only x b) q bnd b W (fun _ => eq_refl) OC (fun _ => CH)) as P1.
  assert (W1 : wf x q).
  { subst x. constructor; [intros _; exists b; exact BO|intros E r (_ & _ & X); exact (X E)| |intros st []]. intros r ((y1 & F) & _) M Z. destruct (get_200 negotiated Should (s, q) (bare q) y1 r M F Z) as (p & P & B0 & _). unfold method_ctx. cbn [x_data]. rewrite P. exact B0. }
  assert (W0 : Processing Should x q (exec (only x b) q bnd b)) by exact (exec_level Should x q bnd b W1 (fun _ => BO) OC (fun _ => CH)).
  destruct (SD (bare q) s) as (s1 & S1). destruct (SD q s) as (s2 & S2). exists (status b). fold LL.
  assert (CV : Admit (only x b) q -> exists v, ng_sel N s q = Chosen v).
  { intros (_ & PO & _). destruct (ng_sel N s q) as [v| |] eqn:S0; [exists v; reflexivity|..]; exfalso; unfold pre_ok in PO; change (x_pre (only x b)) with (status b) in PO; unfold b, answer in PO; rewrite S0 in PO; discriminate PO. }
  assert (KP : Admit (only x b) q -> forall r, status r <> 200 -> status r <> 300 -> status r <> 406 -> (In (status r) told -> field_values s_vary (rfields r) = values s_vary b) -> Shows Should s q r).
  { intros Ad r Z1 Z2 Z3 VV. destruct (CV Ad) as (v & S0). constructor; try congruence. intros I. exact (told_vary Should s q (rfields r) (req_method q) K (VV I)). }
  destruct (exec_wire (only x b) q bnd b eq_refl (answer_wire Should s q _ K SJ)) as (r0 & ER & WR).
  set (o := exec (only x b) q bnd b) in *. clearbody o. inversion P1 as [? H|? H|r Ad B|base r Ad V B G F|e r Ad V Z F X|r Ad V AP SC Z NE F|h r Ad V B I|h base l parts multi r Ad V B G R Y Z F|h base R0 r Ad V B G R Y Z F X|h base Ad V B G R]; subst o; try (cbn [only x_base] in B; subst); cbn [out_resp] in ER; try discriminate ER; try (injection ER as <-).
  - exists s1, b. split; [split; [apply E_method; [exact W0|exists (s, q); split; [exact EF|split; [exact S1|reflexivity]]]|intros _; exact SH]|exact WR].
  - exists s2, r. split; [split; [eapply E_kept; [exact W0|auto|split; [exact S2|reflexivity]]|]|exact WR]. intros _. destruct G as (Z & _ & KF & _). apply (KP Ad); try (rewrite Z; discriminate). intros _. apply KF. unfold keep304. cbn. tauto.
  - exists s2, r. split; [split; [eapply E_kept; [exact W0|auto|split; [exact S2|reflexivity]]|]|exact WR]. intros _. apply (KP Ad); try (rewrite Z; discriminate). rewrite Z. intros I. exfalso. cbn in I. intuition discriminate.
  - exfalso. unfold asks, get_or_head in K1. apply orb_true_iff in K1 as [K1|K1]; apply bytes_eqb_eq in K1; rewrite K1 in SC; discriminate SC.
  - exists s1, b. split; [split; [apply E_method; [exact W0|exists (s, q); split; [exact EF|split; [exact S1|reflexivity]]]|intros _; exact SH]|exact WR].
  - exists s2, r. split; [split; [eapply E_range; [exact W0|auto|split; [exact S2|reflexivity]]|]|exact WR]. intros _. destruct Z as (Z & _ & _ & _ & _ & KF & _). apply (KP Ad); try (rewrite Z; discriminate). intros _. apply KF. unfold keep304. cbn. tauto.
  - exists s2, r. split; [split; [eapply E_range; [exact W0|auto|split; [exact S2|reflexivity]]|]|exact WR]. intros _. destruct Z as (Z & _). apply (KP Ad); try (rewrite Z; discriminate). rewrite Z. intros I. exfalso. cbn in I. intuition discriminate.
Qed.
(** Without conditions and ranges the answer is [answer] itself. *)
Theorem serve_plain L s q s1 : NegotiatorOk Should -> Subject s q -> Open s q -> (ng_sel N s q = Listed -> a_preferred A s (checked (bare q)) = false) ->
  (forall n, In n bare_names -> field_values n (req_fields q) = []) -> a_side A (bare q) s s1 ->
  let r := answer s q (req_method q) in NegExchange (with_pre (status r) L) Should s q s1 r /\ Wire r.
Proof.
  intros K SJ O PF NB S1 r. pose proof (answer_effect Should s q K SJ O PF) as EF. fold r in EF. split; [|exact (answer_wire Should s q _ K SJ)]. split; [|intros _; exact (answer_shows Should s q K SJ)].
  set (LL := with_pre (status r) L). set (x := method_ctx negotiated LL Should (s, q) q).
  assert (OC : one_ctype r).
  { unfold one_ctype, r, answer. destruct (ng_sel N s q) as [v| |]; cbn [rfields shown p_fields]; [|rewrite vary_only by (vm_compute; discriminate); cbn; lia..]. rewrite fv_app, (vary_only _ s_content_type) by (vm_compute; discriminate). rewrite app_nil_r.
    change s_content_type with s_ctype. rewrite (proj1 (describe_values _ _)). destruct (ab_type (vr_about v)) as [m|]; cbn; lia. }
  assert (BO : x_base x r) by (split; [exists (s, q); exact EF|split; [exact OC|reflexivity]]).
  assert (AB : forall n, In n bare_names -> ~ present n q) by (intros n I X; exact (X (NB n I))).
  apply E_method; [|exists (s, q); split; [exact EF|split; [exact S1|reflexivity]]]. assert (AD : Admit x q \/ ~ Admit x q) by (rewrite <- admitb_spec; destruct (admitb x q); [left; reflexivity|right; discriminate]). destruct AD as [AD|AD]; [|exact (AP_plain Should x q r AD BO)].
  apply (AP_perform Should x q false r AD); [|exact BO|intros _; left; intros (X & _); discriminate X].
  apply P1_skip; [intros [_ X]; exact (AB s_if_match ltac:(cbn; tauto) X)|]. apply P2_skip; [intros [_ (d & lm & [X _])]; revert X; unfold DateIs; rewrite (NB s_if_unmodified_since) by (cbn; tauto); intros X; destruct X as (? & X & _); discriminate X|]. apply P3_skip; [exact (AB s_if_none_match ltac:(cbn; tauto))|].
  apply P4_skip; [intros (d & lm & [_ [X _]]); revert X; unfold DateIs; rewrite (NB s_if_modified_since) by (cbn; tauto); intros X; destruct X as (? & X & _); discriminate X|]. apply P5_full. intros (_ & X & _). exact (AB s_range ltac:(cbn; tauto) X).
Qed.
End Serve.
Arguments mkNegotiator {St}. Arguments ng_ranges {St}. Arguments ng_avail {St}. Arguments ng_heeds {St}. Arguments ng_sel {St}. Arguments ng_names {St}. Arguments ng_quiet {St}. Arguments ng_reuse {St}. Arguments ng_list {St}. Arguments ng_clock {St}.

(** ** The reference server

    [HFNegotiate.choose] for each resource, with a Vary that names the
    fields it reads. *)
Section Standard.
Context {St : Type} (A : app St) (C : coders).
Variables (R : scheme_of_ranges) (strict : bool) (avail : St -> bytes -> list variant) (heeds : St -> bytes -> list dim) (alts : St -> bytes -> bytes) (now : St -> clock).
Definition standard : negotiator :=
  mkNegotiator R avail heeds (fun s q => let u := a_target A q in choose R strict (by_weight R (heeds s u)) (heeds s u) (wishes_of (req_fields q)) (avail s u))
    (fun s u => fields_of_choice (heeds s u)) [] choice_eq (fun _ _ => true) alts now.
Theorem standard_ok : RangesOk R -> (forall s u v, Offers (avail s u) v -> AboutOk (vr_about v) /\ Applied C (ab_codings (vr_about v)) (ab_data (vr_about v)) (vr_body v)) ->
  (forall s u, alts s u <> []) -> (forall s, ClockOk (now s)) -> NegotiatorOk A C standard Should.
Proof.
  intros RO AO L K. assert (T : forall l, Forall (matches token) (map dim_field l)) by (intros l; apply Forall_map, Forall_forall; intros [] _; apply matchb_spec; vm_compute; reflexivity).
  constructor; try assumption.
  - intros s q _. apply choose_ok. exact RO.
  - intros s u. split; [apply T|]. intros _ E. cbn [ng_names standard] in E. unfold fields_of_choice in E. apply map_eq_nil in E.
    pose proof (proj2 (nodup_In eq_dim (DCoding :: heeds s u) DCoding) (or_introl eq_refl)) as I. revert E I. generalize (nodup eq_dim (DCoding :: heeds s u)). intros l -> [].
  - intros s u. right. cbn [ng_names ng_quiet standard]. rewrite app_nil_r. rewrite <- (app_nil_r (vary_field _)). unfold fields_of_choice. rewrite vary_field_names by (try reflexivity; apply T).
    assert (LW : map lower (map dim_field (nodup eq_dim (DCoding :: heeds s u))) = fields_of_choice (heeds s u)) by (unfold fields_of_choice; rewrite map_map; apply map_ext; intros []; reflexivity). rewrite LW.
    intros q q' (K1 & K2 & U1 & U2) G. cbn [ng_sel standard]. rewrite U1, U2. exact (choice_basis R (fun _ _ => True) strict (heeds s u) (avail s u) q q' I G).
  - apply rfc_wider.
Qed.
End Standard.

(** ** The client's side (HF90)

    What a client makes of the response it gets, from the fields alone:
    the same description. *)
Definition received (ci : bytes -> bool) (fs : list field) (data : bytes) : about :=
  mkAbout ci (match field_values s_ctype fs with [v] => read_media v | _ => None end) (codings Should fs) data (list_elems (field_values s_cl fs)) None None false.
Lemma name_weight_key key l c c' w : key c = key c' -> NameWeight key l c w -> NameWeight key l c' w.
Proof. intros E. unfold NameWeight, names_it. rewrite E. auto. Qed.
Lemma charset_same_media a b : SameMedia std_ci a b -> map lower (pvals s_charset (m_params a)) = map lower (pvals s_charset (m_params b)).
Proof. intros (_ & _ & H). exact (H s_charset). Qed.
(** What may suit at the server may suit at the client: type, charset,
    codings and languages are weighed alike on both sides.  If the server
    did not send the type, there is less to object to; one it does not
    know it does not make up. *)
Theorem received_fits R lv C k org a has fs body data p d : ab_ci a = std_ci -> (ab_type a = None -> field_values s_ctype fs = []) -> Described lv C k org a has fs body ->
  MayFit R p d a -> MayFit R p d (received std_ci fs data).
Proof.
  intros CI TK [D1 D2 _ [D4 _] _ _] (o & W & NZ). rewrite CI in D1. unfold CtypeSent in D1. destruct d; unfold MayFit, Weighs, received, charset_of in *; cbn [ab_type ab_codings ab_langs ab_ci] in *.
  - destruct (ws_type p) as [l|]; [|exists None; split; [cbn; reflexivity|discriminate]].
    destruct (field_values s_ctype fs) as [|v [|v' r]]; [exists None; split; [cbn; reflexivity|discriminate]| |destruct D1]. destruct D1 as (m & M & SM). rewrite (media_read m v M). destruct (ab_type a) as [t|]; [|discriminate (TK eq_refl)].
    destruct W as (w & -> & W). exists (Some w). split; [cbn|exact NZ]. exists w. split; [reflexivity|]. rewrite CI in W. exact (type_weight_same _ _ _ _ _ (same_media_sym _ _ _ (SM t eq_refl)) W).
  - destruct (ws_charset p) as [l|]; [|exists None; split; [cbn; reflexivity|discriminate]].
    destruct (field_values s_ctype fs) as [|v [|v' r]]; [exists None; split; [cbn; reflexivity|discriminate]| |destruct D1]. destruct D1 as (m & M & SM). rewrite (media_read m v M). destruct (ab_type a) as [t|]; [|discriminate (TK eq_refl)].
    pose proof (charset_same_media _ _ (SM t eq_refl)) as E. destruct (pvals s_charset (m_params m)) as [|c [|c' r]], (pvals s_charset (m_params t)) as [|b [|b' r']]; try discriminate E; try (exists None; split; [cbn; reflexivity|discriminate]).
    injection E as E. destruct W as (w & -> & W). exists (Some w). split; [cbn|exact NZ]. exists w. split; [reflexivity|]. exact (name_weight_key lower l b c w (eq_sym E) W).
  - exists o. split; [|exact NZ]. destruct (ws_coding p) as [l|]; [|exact W]. destruct D2 as [_ E _]. rewrite E. exact W.
  - exists o. split; [|exact NZ]. destruct (ws_language p) as [l|]; [|exact W]. rewrite D4. exact W.
Qed.

(** *** The round trip

    The client writes its wishes [p] into the request; the server reads
    [p], chooses, and sends the representation as it is described; the
    client reads the description, undoes the codings and has the data.
    If anything available suited it in the fields the server heeds, then
    what it got does, by its own reading of the response. *)
Section Trip.
Context {St : Type} (A : app St) (C : coders) (N : negotiator (St := St)).
Hypothesis target_bare : forall q, a_target A (bare q) = a_target A q.
Definition with_wishes (p : wishes) (q : request) : request := mkRequest (req_method q) (req_target q) (req_version q) (req_fields q ++ ask_fields p) (req_body q) (req_trailers q).
Theorem negotiated_trip L lv c pr rp p s q0 s' r seen ls : lossless C -> NegotiatorOk A C N lv -> AskOk p -> Silent (req_fields q0) -> let q := with_wishes p q0 in
  DirectVia (negotiated A N) L lv c pr rp (s, q) q q ls (s', q) r seen -> (Subject A N s q -> Shows A C N lv s q r) -> Subject A N s q -> req_method q = s_GET -> status r = 200 ->
  exists v f, ng_sel N s q = Chosen v /\ Negotiates (ng_ranges N) lv (ng_heeds N s (a_target A q)) p (ng_avail N s (a_target A q)) (Chosen v) /\ final_of seen = Some f /\
    decode C (codings Should (rsp_fields f)) (rsp_body f) = Some (ab_data (vr_about v)) /\
    list_elems (field_values s_cl (rsp_fields f)) = ab_langs (vr_about v) /\
    (ab_ci (vr_about v) = std_ci -> (ab_type (vr_about v) = None -> values s_ctype r = []) ->
       let got := received std_ci (rsp_fields f) (ab_data (vr_about v)) in
       (forall d, MayFit (ng_ranges N) p d (vr_about v) -> MayFit (ng_ranges N) p d got) /\
       forall u, In u (ng_avail N s (a_target A q)) -> MustSuit (ng_ranges N) p (ng_heeds N s (a_target A q)) (vr_about u) -> MaySuit (ng_ranges N) p (ng_heeds N s (a_target A q)) got).
Proof.
  intros LL K AO SI q D SH SJ M Z. assert (RP : wishes_of (req_fields q) = p) by exact (ask_read p (req_fields q0) AO SI).
  assert (X : Exchange (negotiated A N) L lv (s, q) q (s', q) r) by (destruct D as [w _ _ _ X _ _ _]; exact X).
  destruct (negotiated_200 A C N target_bare L lv s q s' r (conj X SH) SJ M Z) as (v & S0 & B0). pose proof (no_sel _ _ _ _ K s q SJ) as G. rewrite RP, S0 in G.
  destruct (sw_about _ _ _ _ _ _ _ (SH SJ) v S0 Z) as (org & DS). rewrite <- B0 in DS.
  destruct (rep_arrives (negotiated A N) L lv lv C (ng_clock N s) org (vr_about v) _ c pr rp (s, q) q (s', q) r seen LL (ex_intro _ q (ex_intro _ ls D)) DS) as (f & F1 & F2 & F3 & F4 & F5 & F6).
  exists v, f. split; [exact S0|]. split; [exact G|]. split; [exact F1|]. split; [exact F2|]. split; [exact F4|]. intros CI TK got.
  assert (V : forall n, n <> s_content_length -> n <> Cache.s_date -> field_values n (rsp_fields f) = values n r).
  { destruct (direct_fields (negotiated A N) L lv c pr rp (s, q) q (s', q) r seen (ex_intro _ q (ex_intro _ ls D))) as (f' & F1' & V). rewrite F1 in F1'. injection F1' as <-. exact V. }
  assert (H : forall d, MayFit (ng_ranges N) p d (vr_about v) -> MayFit (ng_ranges N) p d got).
  { intros d FT. pose proof (received_fits (ng_ranges N) lv C (ng_clock N s) org (vr_about v) _ (rfields r) (rbody r) (ab_data (vr_about v)) p d CI TK DS FT) as RF.
    replace got with (received std_ci (rfields r) (ab_data (vr_about v))); [exact RF|]. subst got. unfold received, codings. unfold values in V. rewrite (V s_ctype), (V s_ce), (V s_cl) by (vm_compute; discriminate). reflexivity. }
  split; [exact H|]. intros u I NF. pose proof (suits_if_possible _ _ _ _ _ _ _ G I NF) as SU. unfold MaySuit in *. apply Forall_forall. intros d J. exact (H d (proj1 (Forall_forall _ _) SU d J)).
Qed.
(** The request with the wishes can be sent wherever the one without
    can. *)
Definition AskReq (lv : level) (c : HFClient.client) (control : bool) (q : request) : Prop := HFClient.ClientReq lv c q /\ LanguageAsked control (req_fields q).
Theorem ask_request lv c control p q : AskBy control p -> Silent (req_fields q) -> req_method q <> s_TRACE_c -> HFClient.ClientReq lv c q -> AskReq lv c control (with_wishes p q).
Proof.
  intros AB SI NT (O & CO & T & Op & M). split; [|exact (ask_control control p _ AB SI)]. destruct AB as [AO _]. set (q' := with_wishes p q).
  assert (FV : forall m, forallb (fun d => negb (bytes_eqb (dim_field d) m)) [DType; DCharset; DCoding; DLanguage] = true -> field_values m (req_fields q') = field_values m (req_fields q)).
  { intros m H. unfold q', with_wishes. cbn [req_fields]. rewrite fv_app. unfold ask_fields. rewrite !fv_app, !opt_values. cbn [forallb] in H. rewrite !andb_true_iff, !negb_true_iff in H. destruct H as (H1 & H2 & H3 & H4 & _).
    change (lower (B "Accept")) with (dim_field DType). change (lower (B "Accept-Charset")) with (dim_field DCharset). change (lower (B "Accept-Encoding")) with (dim_field DCoding). change (lower (B "Accept-Language")) with (dim_field DLanguage).
    rewrite H1, H2, H3, H4. cbn [List.app]. apply app_nil_r. }
  assert (AL : forallb field_ok (req_fields q) = true -> forallb field_ok (req_fields q') = true) by (intros H; unfold q', with_wishes; cbn [req_fields]; rewrite forallb_app, H; exact (ask_sendable p AO)).
  assert (NE : no_empty_elems (req_fields q') = no_empty_elems (req_fields q)).
  { unfold no_empty_elems, sl_list_names. cbn [forallb]. rewrite !FV by reflexivity. reflexivity. }
  split; [|split; [exact CO|split; [|split]]].
  - revert O. unfold client_ok, ser_ok. cbv zeta. unfold sender_lists_ok. rewrite NE. unfold conn_options, elems_lower, host_ok, cl_ok, if_range_ok, cc_delta_ok. rewrite !FV by reflexivity.
    change (req_method q') with (req_method q). change (req_target q') with (req_target q). change (req_version q') with (req_version q). change (req_body q') with (req_body q). change (req_trailers q') with (req_trailers q).
    destruct (forallb field_ok (req_fields q)); [rewrite (AL eq_refl); auto|]. rewrite !andb_false_r. discriminate.
  - intros MT. destruct (NT MT).
  - intros MO B0. rewrite FV by reflexivity. exact (Op MO B0).
  - unfold MaxForwardsOk. rewrite !FV by reflexivity. exact M.
Qed.
(** And the trip takes place: for every GET or HEAD that a client may
    send there is one, with all the duties above. *)
Hypothesis target_get : forall q, a_target A (as_get q) = a_target A q.
Hypothesis serves : ServerOk A.
Lemma to_trip {T} (D : app T) L c pr rp x q y r : HFClient.ClientReq Should c q -> Exchange D L Should x q y r -> Wire r -> exists seen, DirectVia D L Should c pr rp x q q [] y r seen.
Proof.
  intros CQ X W. pose proof (reads_self pr q (client_ok_ser _ (proj1 CQ))) as R. assert (SM : req_sim q q) by (repeat split; apply fs_sim_refl).
  assert (SO : server_ok q ([] ++ [write (req_method q) r]) = true).
  { apply single_ok; [|exact (exchange_final _ _ _ _ _ _ _ X)]. apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ X)|exact (exchange_final _ _ _ _ _ _ _ X)|exact (exchange_required _ _ _ _ _ _ _ X)|exact (wire_sendable q r W)]. }
  destruct (server_seen rp q q _ SM SO) as (seen & VS & _). exists seen. eapply D_trip; eauto using write_writes.
Qed.
Theorem trip_exists L c control pr rp s q : AskReq Should c control q -> NegotiatorOk A C N Should -> Subject A N s q -> Open A s q -> (ng_sel N s q = Listed -> a_preferred A s (checked (bare q)) = false) -> (forall k a, exists b, a_side A k a b) ->
  exists n s' r seen, DirectVia (negotiated A N) (with_pre n L) Should c pr rp (s, q) q q [] (s', q) r seen /\ Shows A C N Should s q r.
Proof.
  intros [CQ _] K SJ O PF SD. destruct (serve_exists A C N target_bare target_get serves L s q K SJ O PF SD) as (n & s' & r & [X SH] & W). destruct (to_trip (negotiated A N) (with_pre n L) c pr rp (s, q) q (s', q) r CQ X W) as (seen & D).
  exists n, s', r, seen. split; [exact D|exact (SH SJ)].
Qed.

(** ** Reactive negotiation (§12.2)

    The list of a 300 or 406 is read by [choices], as in
    [HFAgent.MayChoose].  [ListTrue]: what it refers to are resources that
    have the variants.  Then a GET on one of them brings that variant,
    without any preference being sent. *)
Definition ListTrue (choices : resp -> list bytes) (s : St) (q : request) (r : resp) : Prop :=
  forall v, In v (choices r) -> exists u w, a_resolve A (a_target A q) v = Some u /\ In w (ng_avail N s (a_target A q)) /\ ng_avail N s u = [] /\ a_cur A s u = Some (shown N s u w).
Theorem reactive_trip choices L lv s q r v u q1 s1 r1 : ListTrue choices s q r -> In v (choices r) -> a_resolve A (a_target A q) v = Some u ->
  req_method q1 = s_GET -> a_target A q1 = u -> Exchange (negotiated A N) L lv (s, q1) q1 (s1, q1) r1 -> status r1 = 200 ->
  exists w, In w (ng_avail N s (a_target A q)) /\ rbody r1 = vr_body w.
Proof.
  intros T I R M U X Z. destruct (T v I) as (u' & w & R' & J & E & P). rewrite R in R'. injection R' as <-. exists w. split; [exact J|].
  assert (K : asks q1 = true) by (unfold asks, get_or_head; rewrite M; reflexivity).
  destruct (retrieval_cases _ _ _ _ _ _ _ K X) as [(y1 & F)|[(b & _ & G & _)|[(l & b & ps & mu & _ & _ & _ & G & _)|H]]]; try congruence; [|lia].
  destruct (get_200 (negotiated A N) lv (s, q1) (bare q1) y1 r1 M F Z) as (p & P1 & B0 & _). cbn [negotiated a_target] in P1. rewrite target_bare, U in P1.
  rewrite (not_negotiated A N (s, q1) u (or_introl E)) in P1. cbn [fst] in P1. rewrite P in P1. injection P1 as <-. exact B0.
Qed.
End Trip.

(** ** Preferences of the server (§12.3, §12.5.3)

    Accept and Accept-Encoding in a response are about the content of
    later requests to that resource, and are read as in a request.
    [takes]: the codings the server takes from a request, for its
    target. *)
Definition TakesTrue (takes : bytes -> bool) (r : resp) : Prop :=
  forall l c o, ws_coding (wishes_of (rfields r)) = Some l -> CodingWeight l c o -> (o <> Some 0 <-> takes (ckey c) = true).
(** A server may have several reasons to refuse a request; the 415 is for
    the one it gives.  [takes_type]: the media types it takes, of what the
    request says of its content. *)
Inductive refusal := UnsupportedCoding | UnsupportedMedia | OtherUnsupported.
Definition MediaRefused (takes_type : option media -> bool) (q : request) : Prop :=
  takes_type (match field_values s_ctype (req_fields q) with [v] => read_media v | _ => None end) = false.
Definition Grounds (takes : bytes -> bool) (takes_type : option media -> bool) (other : Prop) (q : request) (why : refusal) : Prop :=
  match why with UnsupportedCoding => CodingRefused takes q | UnsupportedMedia => MediaRefused takes_type q | OtherUnsupported => other end.
(** For a coding it ought to have the field; for another reason it MUST
    NOT (§12.5.3), even if the coding is not supported either. *)
Record Refuses415 (lv : level) (takes : bytes -> bool) (takes_type : option media -> bool) (other : Prop) (q : request) (why : refusal) (r : resp) : Prop := mkRefuses415 {
  r4_status : status r = 415;
  r4_grounds : Grounds takes takes_type other q why;
  r4_other : why <> UnsupportedCoding -> values (dim_field DCoding) r = [];
  r4_tells : lv = Should -> why = UnsupportedCoding -> values (dim_field DCoding) r <> [];
  r4_true : TakesTrue takes r
}.
(** So the client can tell whether it was the coding; if it was, there is
    one that is not supported, and when it repeats the request with
    codings the field finds acceptable, or none, the coding is no reason
    to refuse it again. *)
Theorem tells_apart takes tt o q why r : Refuses415 Should takes tt o q why r -> (values (dim_field DCoding) r <> [] <-> why = UnsupportedCoding).
Proof. intros [_ _ H1 H2 _]. split; [|exact (H2 eq_refl)]. intros V. destruct why; [reflexivity|destruct V; apply H1; discriminate..]. Qed.
Theorem told_coding lv takes tt o q why r : Refuses415 lv takes tt o q why r -> values (dim_field DCoding) r <> [] -> CodingRefused takes q.
Proof. intros [_ G H1 _ _] V. destruct why; [exact G|destruct V; apply H1; discriminate..]. Qed.
Theorem retry_accepted lv takes tt oth q why r q1 l : Refuses415 lv takes tt oth q why r -> ws_coding (wishes_of (rfields r)) = Some l ->
  (forall c, In c (list_elems (field_values s_ce (req_fields q1))) -> exists o, CodingWeight l c o /\ o <> Some 0) -> ~ CodingRefused takes q1.
Proof.
  intros [_ _ _ _ T] E H (n & I & X). unfold codings in I. apply in_map_iff in I as (c & <- & I). destruct (H c I) as (o & W & NZ). apply (T l c o E W) in NZ. unfold ckey in NZ. congruence.
Qed.

(** Both the type and the coding are not supported: the server may give
    either reason, and the field goes with the one it gives. *)
Theorem both_refused : let q := mkRequest s_POST_h [x2f] (1, 1) [(B "Content-Type", B "image/png"); (B "Content-Encoding", B "br")] [x61] [] in
  let takes c := bytes_eqb c (B "gzip") || bytes_eqb c s_identity in let tt m := match m with Some k => bytes_eqb (lower (m_type k)) (B "text") | None => true end in
  let tell := mkResp 415 [(B "Accept-Encoding", B "gzip")] [] in let bare415 := mkResp 415 [] [] in
  Refuses415 Should takes tt False q UnsupportedCoding tell /\ Refuses415 Should takes tt False q UnsupportedMedia bare415 /\
  ~ Refuses415 Must takes tt False q UnsupportedMedia tell /\ ~ Refuses415 Should takes tt False q UnsupportedCoding bare415.
Proof.
  intros q takes tt tell bare415. assert (C : CodingRefused takes q) by (exists (B "br"); split; [vm_compute; tauto|vm_compute; reflexivity]). assert (M : MediaRefused tt q) by (vm_compute; reflexivity).
  assert (NN : TakesTrue takes bare415) by (intros l c o E; vm_compute in E; discriminate E).
  split; [|split; [|split]].
  - constructor; [reflexivity|exact C|intros X; destruct (X eq_refl)|intros _ _; vm_compute; discriminate|].
    intros l c o E W. assert (L : l = [(B "gzip", 1000)]) by (vm_compute in E; injection E as <-; reflexivity). subst l. unfold CodingWeight, is_identity in W. unfold takes.
    destruct (bytes_eqb (ckey c) s_identity) eqn:I.
    + assert (Z : mentioned [(B "gzip", 1000)] c = false). { unfold mentioned. cbn [existsb fst]. unfold names_it. apply bytes_eqb_eq in I. rewrite I. vm_compute. reflexivity. }
      rewrite Z in W. cbn in W. rewrite W, orb_true_r. split; [reflexivity|discriminate].
    + cbn [andb] in W. destruct W as (w & -> & W). rewrite orb_false_r. apply rated_iff in W. unfold ratings in W. cbn [existsb map filter fst snd] in W. unfold topb in W. cbn [forallb fst] in W. replace (over_star (B "gzip") (B "gzip")) with false in W by reflexivity.
      assert (Q : names_it ckey c (B "gzip") = bytes_eqb (ckey c) (B "gzip")).
      { unfold names_it. replace (bytes_eqb (B "gzip") star) with false by reflexivity. replace (ckey (B "gzip")) with (B "gzip") by (vm_compute; reflexivity). cbn [orb]. apply eq_true_iff_eq. rewrite !bytes_eqb_eq. split; auto. }
      rewrite Q in W. destruct (bytes_eqb (ckey c) (B "gzip")); cbn in W; destruct W as [<-|[]]; split; intros X; try reflexivity; try discriminate X; try discriminate; destruct (X eq_refl).
  - constructor; [reflexivity|exact M|reflexivity|discriminate|exact NN].
  - intros [_ _ H _ _]. specialize (H ltac:(discriminate)). vm_compute in H. discriminate H.
  - intros [_ _ _ H _]. apply (H eq_refl eq_refl). vm_compute. reflexivity.
Qed.

(** ** It happens

    One resource with four representations: English and German HTML, the
    English one also with a content coding, and English plain text.  Three
    clients ask for it over a connection, and each gets what it wished,
    or the 406 it asked for. *)
Definition ex_media (s : bytes) : media := mkMedia (B "text") s [(B "charset", B "utf-8")].
Definition ex_v (sub lang : bytes) (cs : list bytes) (d b tag : bytes) : variant :=
  mkVariant (mkAbout std_ci (Some (ex_media sub)) cs d [lang] (Some (tag, true)) None false) b.
Definition ex_en := ex_v (B "html") (B "en") [] (B "hello") (B "hello") (B "en").
Definition ex_de := ex_v (B "html") (B "de") [] (B "hallo") (B "hallo") (B "de").
Definition ex_co := ex_v (B "html") (B "en") [B "mark"] (B "hello") (B "+hello") (B "en-mark").
Definition ex_tx := ex_v (B "plain") (B "en") [] (B "hi") (B "hi") (B "tx").
Definition ex_avail (_ : toy_state) (u : bytes) : list variant := if bytes_eqb u [x2f] then [ex_en; ex_de; ex_co; ex_tx] else [].
Definition ex_n (strict : bool) : negotiator (St := toy_state) :=
  standard toy basic strict ex_avail (fun _ _ => [DType; DLanguage; DCoding]) (fun _ _ => B "/en /de /txt") (fun _ => NoClock).
Lemma ex_ok strict : NegotiatorOk toy toy_coders (ex_n strict) Should.
Proof.
  apply standard_ok; [exact basic_ok| |discriminate|intros; exact I]. intros s u v OF.
  assert (G : forall w, In w [ex_en; ex_de; ex_co; ex_tx] -> (AboutOk (vr_about w) /\ Applied toy_coders (ab_codings (vr_about w)) (ab_data (vr_about w)) (vr_body w)) /\ AboutOk (vr_about (plain w))).
  { assert (TK : forall t, matchb token t = true -> matches token t) by (intros t H; apply matchb_spec; exact H).
    assert (MK : forall sub, matchb token sub = true -> media_ok (ex_media sub)).
    { intros sub H. split; [apply TK; reflexivity|]. split; [apply TK; exact H|]. constructor; [|constructor]. split; [apply TK; reflexivity|]. unfold Quotable. repeat (constructor; [apply matchb_spec; vm_compute; reflexivity|]). constructor. }
    assert (AK : forall sub lang cs d tag, matchb token sub = true -> matchb token lang = true -> is_language lang = true -> (cs = [] \/ cs = [B "mark"]) -> forallb etagc tag = true ->
      AboutOk (mkAbout std_ci (Some (ex_media sub)) cs d [lang] (Some (tag, true)) None false) /\ AboutOk (mkAbout std_ci (Some (ex_media sub)) [] d [lang] None None false)).
    { intros sub lang cs d tag H1 H2 H3 H4 H5. split; (split; [intros m E; injection E as <-; exact (MK sub H1)|]); cbn [ab_codings ab_langs ab_tag ab_changed].
      - split; [destruct H4 as [->| ->]; [constructor|constructor; [apply TK; reflexivity|constructor]]|]. split; [destruct H4 as [->| ->]; vm_compute; reflexivity|]. split; [destruct H4 as [->| ->]; [intros []|intros [X|[]]; discriminate X]|].
        split; [constructor; [apply TK; exact H2|constructor]|]. split; [constructor; [exact H3|constructor]|]. split; [intros o st E; injection E as <- <-; exact H5|discriminate].
      - split; [constructor|]. split; [reflexivity|]. split; [intros []|]. split; [constructor; [apply TK; exact H2|constructor]|]. split; [constructor; [exact H3|constructor]|]. split; [intros o st E; discriminate E|discriminate]. }
    intros w [<-|[<-|[<-|[<-|[]]]]]; cbn [ex_en ex_de ex_co ex_tx ex_v plain plain_about vr_about vr_body ab_codings ab_data ab_ci ab_type ab_langs ab_changed ab_assigned];
      match goal with |- (AboutOk (mkAbout _ (Some (ex_media ?sub)) ?cs ?d [?lang] (Some (?tag, _)) _ _) /\ _) /\ _ => destruct (AK sub lang cs d tag) as [X Y]; try reflexivity; [first [left; reflexivity|right; reflexivity]|] end;
      (split; [split; [exact X|]|exact Y]); try (apply AP_none).
    eapply AP_then; [|apply AP_none]. vm_compute. reflexivity. }
  assert (Z : forall w, In w (ex_avail s u) -> In w [ex_en; ex_de; ex_co; ex_tx]) by (intros w; unfold ex_avail; destruct (bytes_eqb u [x2f]); [auto|intros []]).
  destruct OF as [I|(w & I & ->)]; [exact (proj1 (G v (Z v I)))|]. split; [exact (proj2 (G w (Z w I)))|apply AP_none].
Qed.
Definition ex_q0 : request := mkRequest s_GET [x2f] (1, 1) [(s_Host, [x68])] [] [].
Definition ex_range (a b : bytes) (w : nat) : media * nat := (mkMedia a b [], w).
(** A reader of English who can undo the coding; one of German who can
    not; and one who wants an image and nothing else. *)
Definition ex_p1 : wishes := mkWishes (Some [ex_range (B "text") (B "html") 1000; ex_range star star 100]) None (Some [(B "mark", 1000); (B "identity", 500)]) (Some [(B "en", 900); (B "de", 500)]).
Definition ex_p2 : wishes := mkWishes (Some [ex_range (B "text") star 1000]) None None (Some [(B "de-CH", 1000); (B "de", 900); (star, 100)]).
Definition ex_p3 : wishes := mkWishes (Some [ex_range (B "image") star 1000]) None None None.
Definition ex_choice (strict : bool) (p : wishes) : selection := ng_sel (ex_n strict) toy_s (with_wishes p ex_q0).
Theorem ex_choices : ex_choice true ex_p1 = Chosen ex_co /\ ex_choice true ex_p2 = Chosen ex_de /\ ex_choice true ex_p3 = NoneFits /\ ex_choice false ex_p3 = Chosen ex_en /\ ex_choice true no_wishes = Chosen ex_en.
Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma ex_sent p : AskOk p -> AskReq Should door_c true (with_wishes p ex_q0).
Proof. intros AO. apply ask_request; [split; [exact AO|discriminate]|intros []; reflexivity|discriminate|exact door_q_ok]. Qed.
Lemma ex_ask p : In p [ex_p1; ex_p2; ex_p3] -> AskOk p.
Proof.
  assert (TK : forall t, matchb token t = true -> matches token t) by (intros t H; apply matchb_spec; exact H).
  assert (RK : forall a b w, matchb token a = true -> matchb token b = true -> (negb (bytes_eqb a star) || bytes_eqb b star) = true -> (w <=? full) = true -> range_ok (ex_range a b w)).
  { intros a b w H1 H2 H3 H4. split; [split; [apply TK; exact H1|split; [apply TK; exact H2|constructor]]|]. split; [exact H3|]. split; [reflexivity|]. apply Nat.leb_le. exact H4. }
  assert (PK : forall r n w, matchb r n = true -> matchb token n = true -> (w <=? full) = true -> pref_ok (matches r) (n, w)).
  { intros r n w H1 H2 H3. split; [apply matchb_spec; exact H1|]. split; [apply TK; exact H2|]. apply Nat.leb_le. exact H3. }
  intros [<-|[<-|[<-|[]]]]; (split; [|split; [|split]]); cbn [ex_p1 ex_p2 ex_p3 ws_type ws_charset ws_coding ws_language all_ok]; try exact I;
    repeat first [apply Forall_nil|apply Forall_cons]; first [apply RK; vm_compute; reflexivity|apply PK; vm_compute; reflexivity].
Qed.
(** The first two trips, from the fields of the request to the data in the
    hands of the client; what it got suits it in every field, as it reads
    the response itself. *)
Theorem ex_trips L pr rp p v : (p = ex_p1 /\ v = ex_co) \/ (p = ex_p2 /\ v = ex_de) -> let q := with_wishes p ex_q0 in
  exists n s' r seen f, DirectVia (negotiated toy (ex_n true)) (with_pre n L) Should door_c pr rp (toy_s, q) q q [] (s', q) r seen /\ Shows toy toy_coders (ex_n true) Should toy_s q r /\
    final_of seen = Some f /\ rsp_status f = 200 /\ decode toy_coders (codings Should (rsp_fields f)) (rsp_body f) = Some (ab_data (vr_about v)) /\
    forall d, MayFit basic p d (received std_ci (rsp_fields f) (ab_data (vr_about v))).
Proof.
  intros H q. assert (IP : In p [ex_p1; ex_p2; ex_p3]) by (destruct H as [[-> _]|[-> _]]; cbn; auto). pose proof (ex_ask p IP) as AO.
  assert (S0 : ng_sel (ex_n true) toy_s q = Chosen v) by (destruct ex_choices as (E1 & E2 & _); destruct H as [[-> ->]|[-> ->]]; [exact E1|exact E2]).
  assert (SJ : Subject toy (ex_n true) toy_s q) by (split; [reflexivity|vm_compute; discriminate]).
  destruct (toy_side (bare q) toy_s) as (s1 & SD).
  assert (NB : forall n, In n bare_names -> field_values n (req_fields q) = []).
  { intros n I. destruct IP as [<-|[<-|[<-|[]]]]; cbn in I; repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]); destruct I. }
  destruct (serve_plain toy toy_coders (ex_n true) (fun _ => eq_refl) (fun _ => eq_refl) (ok_server toy toy_ok) L toy_s q s1 (ex_ok true) SJ) as [[X SH] W];
    [split; [reflexivity|split; [reflexivity|cbn; tauto]]|reflexivity|exact NB|exact SD|]. set (r := answer toy (ex_n true) toy_s q (req_method q)) in *.
  destruct (to_trip (negotiated toy (ex_n true)) (with_pre (status r) L) door_c pr rp (toy_s, q) q (s1, q) r (proj1 (ex_sent p AO)) X W) as (seen & D).
  assert (Z : status r = 200) by (unfold r, answer; rewrite S0; reflexivity).
  destruct (negotiated_trip toy toy_coders (ex_n true) (fun _ => eq_refl) (with_pre (status r) L) Should door_c pr rp p toy_s ex_q0 s1 r seen [] (proj1 coding_order) (ex_ok true) AO ltac:(intros []; reflexivity) D SH SJ eq_refl Z)
    as (v' & f & S1 & _ & F1 & F2 & _ & F4). change (with_wishes p ex_q0) with q in S1. rewrite S0 in S1. injection S1 as <-.
  exists (status r), s1, r, seen, f. split; [exact D|]. split; [exact (SH SJ)|]. split; [exact F1|]. split; [|split; [exact F2|]].
  - destruct (direct_sees _ _ _ _ _ _ _ _ _ _ _ (ex_intro _ q (ex_intro _ [] D))) as (l & f' & _ & F' & ST & _). rewrite F1 in F'. injection F' as <-. rewrite ST. exact Z.
  - assert (KN : ab_ci (vr_about v) = std_ci /\ ab_type (vr_about v) <> None) by (destruct H as [[_ ->]|[_ ->]]; split; [reflexivity|discriminate|reflexivity|discriminate]). destruct KN as [KN1 KN2].
    destruct (F4 KN1 (fun E => False_ind _ (KN2 E))) as [T _]. intros d. apply T. apply (fitb_true basic basic_ok). destruct H as [[-> ->]|[-> ->]]; destruct d; vm_compute; reflexivity.
Qed.
(** The third is refused, and told what there is. *)
Theorem ex_refused L pr rp : let q := with_wishes ex_p3 ex_q0 in
  exists s' r seen f, DirectVia (negotiated toy (ex_n true)) (with_pre 406 L) Should door_c pr rp (toy_s, q) q q [] (s', q) r seen /\ Shows toy toy_coders (ex_n true) Should toy_s q r /\
    final_of seen = Some f /\ rsp_status f = 406 /\ rsp_body f = B "/en /de /txt".
Proof.
  intros q. pose proof (ex_ask ex_p3 ltac:(cbn; auto)) as AO. assert (S0 : ng_sel (ex_n true) toy_s q = NoneFits) by exact (proj1 (proj2 (proj2 ex_choices))).
  assert (SJ : Subject toy (ex_n true) toy_s q) by (split; [reflexivity|vm_compute; discriminate]). destruct (toy_side (bare q) toy_s) as (s1 & SD).
  assert (NB : forall n, In n bare_names -> field_values n (req_fields q) = []).
  { intros n I. cbn in I. repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]); destruct I. }
  destruct (serve_plain toy toy_coders (ex_n true) (fun _ => eq_refl) (fun _ => eq_refl) (ok_server toy toy_ok) L toy_s q s1 (ex_ok true) SJ) as [[X SH] W];
    [split; [reflexivity|split; [reflexivity|cbn; tauto]]|reflexivity|exact NB|exact SD|]. set (r := answer toy (ex_n true) toy_s q (req_method q)) in *.
  assert (Z : status r = 406 /\ rbody r = B "/en /de /txt") by (unfold r, answer; rewrite S0; split; reflexivity). destruct Z as [Z Z']. rewrite Z in X.
  destruct (to_trip (negotiated toy (ex_n true)) (with_pre 406 L) door_c pr rp (toy_s, q) q (s1, q) r (proj1 (ex_sent _ AO)) X W) as (seen & D).
  destruct (direct_sees _ _ _ _ _ _ _ _ _ _ _ (ex_intro _ q (ex_intro _ [] D))) as (l & f & _ & F & ST & BD & _). exists s1, r, seen, f. split; [exact D|]. split; [exact (SH SJ)|]. split; [exact F|]. split; congruence.
Qed.
(** Many answers are right.  Where only the type is wished for, the server
    may send the English page or the German one, by any rule of its own. *)
Definition ex_p4 : wishes := mkWishes (Some [ex_range (B "text") (B "html") 1000]) None None None.
Theorem ex_free lv : Negotiates basic lv [DType; DLanguage; DCoding] ex_p4 (ex_avail toy_s [x2f]) (Chosen ex_en) /\ Negotiates basic lv [DType; DLanguage; DCoding] ex_p4 (ex_avail toy_s [x2f]) (Chosen ex_de).
Proof.
  assert (NP : ~ PlainDue (weigh basic ex_p4) ex_p4 (ex_avail toy_s [x2f])) by (intros (_ & (y & l & X) & _); discriminate X).
  split; (apply (any_that_suits basic (weigh basic ex_p4)); [exact (weigh_judges basic basic_ok _)|cbn; tauto| |exact NP]); (constructor; [|constructor; [|constructor; [|constructor]]]); vm_compute; discriminate.
Qed.
(** A Vary that leaves out the language is wrong for this server: a store
    would give the reader of German the English page.  The full one keeps
    them apart. *)
Definition ex_p5 : wishes := mkWishes (Some [ex_range (B "text") star 1000]) None None (Some [(B "en", 1000)]).
Theorem ex_short_vary : let pick q := ng_sel (ex_n true) toy_s q in let same := fun q q' => a_target toy q = a_target toy q' in
  let short := [(B "Vary", B "Accept, Accept-Encoding")] in
  ~ SelectedBy same pick exact_eq [] short /\
  (forall st, s_req st = req_fields (with_wishes ex_p5 ex_q0) -> s_resp st = short -> vary_match (req_fields (with_wishes ex_p2 ex_q0)) st = true) /\
  SelectedBy same pick choice_eq [] [(B "Vary", B "Accept, Accept-Encoding, Accept-Language")].
Proof.
  intros pick same short. split; [|split].
  - intros [X|X]; [vm_compute in X; intuition discriminate|]. specialize (X (with_wishes ex_p5 ex_q0) (with_wishes ex_p2 ex_q0) eq_refl).
    assert (Y : pick (with_wishes ex_p5 ex_q0) <> pick (with_wishes ex_p2 ex_q0)) by (vm_compute; discriminate). apply Y, X. intros n J. vm_compute in J. repeat (destruct J as [<-|J]; [vm_compute; reflexivity|]). destruct J.
  - intros st E1 E2. unfold vary_match. rewrite E1, E2. vm_compute. reflexivity.
  - right. eapply (basis_more same pick choice_eq (fields_of_choice [DType; DLanguage; DCoding])); [|]. { intros n J. vm_compute in J |- *. tauto. }
    intros q q' E A. pose proof (choice_basis basic same true [DType; DLanguage; DCoding] (ex_avail toy_s (a_target toy q')) q q' E A) as CB. unfold pick, ex_n, standard. cbn [ng_sel]. cbv zeta. rewrite E. exact CB.
Qed.
(** A user agent without that control sends the rest of the wishes, and no
    Accept-Language; one with it sends the field. *)
Theorem ex_control : AskReq Should door_c false (with_wishes (may_ask false ex_p1) ex_q0) /\ field_values (B "accept-language") (req_fields (with_wishes (may_ask false ex_p1) ex_q0)) = [] /\
  AskReq Should door_c true (with_wishes ex_p1 ex_q0) /\ field_values (B "accept-language") (req_fields (with_wishes ex_p1 ex_q0)) = [B "en;q=0.900, de;q=0.500"].
Proof.
  assert (R : AskReq Should door_c false (with_wishes (may_ask false ex_p1) ex_q0)) by (apply ask_request; [apply may_ask_ok, ex_ask; cbn; auto|intros []; reflexivity|discriminate|exact door_q_ok]).
  split; [exact R|]. split; [exact (proj2 R eq_refl)|]. split; [apply ex_sent, ex_ask; cbn; auto|vm_compute; reflexivity].
Qed.
