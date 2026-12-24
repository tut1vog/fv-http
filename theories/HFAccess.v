(** * HF-II-D, authentication between client, proxy and origin server (HF77 to HF80; RFC 9110 §11, §15.5.2, §15.5.4, §15.5.8)

    Whether credentials are true is for the scheme and its database to
    say: a [guard] judges a request, a [wallet] knows schemes and has
    credentials.  HTTP says what follows from that.

    - [Challenged]: how a judgement shows in a response, the same for the
      origin server (401, WWW-Authenticate) and a proxy (407,
      Proxy-Authenticate); [guarded], [guard_answers]: any application of
      [HFMethod] can be put behind a guard;
    - [Answered]: the request a client sends to answer a challenge, a
      recovery of [HFAgent] ([answer_recovers], [answer_exists]);
    - [SentAuth], [Within]: where credentials may go by themselves;
    - [ProxyStep]: a proxy that asks, consumes or relays;
    - [InfoOk]: the two Authentication-Info fields;
    - [auth_direct], [auth_relay]: the scheme's credentials for a
      challenge the origin server made are what it is given back. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFCheck HFReceive HFTrip HFUri HFOrigin HFProxy HFRelay HFAgent HFExact
  HFResource HFVia HFSyntax HFField HFTrailer HFMedia HFValidator HFAuth.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The server's side (HF77, HF78) *)

(** What the scheme, or whatever else controls access, makes of a request
    (§11.4); [Open]: nothing is asked for this target. *)
Inductive verdict := Open | Omitted | Invalid | Incomplete | Inadequate | Accepted.
Definition Lacks (v : verdict) : Prop := In v [Omitted; Invalid; Incomplete].
Record guard := mkGuard {
  gd_judge : request -> verdict;
  gd_fits : request -> chal -> Prop       (* the challenge applies to the target, or to the proxy *)
}.
(** The two places: origin server and proxy. *)
Record place := mkPlace { pl_code : nat; pl_asks : bytes; pl_gives : bytes; pl_info : bytes }.
Definition at_origin : place := mkPlace 401 s_www_auth s_authorization s_auth_info.
Definition at_proxy : place := mkPlace 407 s_proxy_auth s_proxy_authorization s_proxy_auth_info.

(** §11.4, §11.6.1, §15.5.2 and the same for a proxy.  The refusal of
    adequate rights "ought to" be 403, or 404 if it is hidden
    (§15.5.4). *)
Record Challenged (lv : level) (pl : place) (g : guard) (q : request) (r : resp) : Prop := mkChallenged {
  cd_field : exists l, Challenges true l (values (pl_asks pl) r) /\ (status r = pl_code pl -> exists c, In c l /\ gd_fits g q c);
  cd_only : status r = pl_code pl -> Lacks (gd_judge g q);
  cd_asks : lv = Should -> Lacks (gd_judge g q) -> status r = pl_code pl;
  cd_refuses : lv = Should -> gd_judge g q = Inadequate -> status r = 403 \/ status r = 404
}.
Theorem challenged_obeys a b pl g q r : obeys a b -> Challenged a pl g q r -> Challenged b pl g q r.
Proof. intros O []. destruct (obeys_facts a b O) as (_ & _ & F). constructor; auto. Qed.
(** Its own challenge is among those a client reads. *)
Theorem challenge_applies lv pl g q r : Challenged lv pl g q r -> status r = pl_code pl ->
  exists c, In c (read_challenges (values (pl_asks pl) r)) /\ gd_fits g q c.
Proof. intros [(l & C & H) _ _ _] S. rewrite (challenges_read true l _ C). exact (H S). Qed.
(** [HFStatus.ErrorFields] asks for a list that is not empty; this is
    more. *)
Theorem challenged_field lv pl g q r : Challenged lv pl g q r -> status r = pl_code pl -> list_elems (values (pl_asks pl) r) <> [].
Proof.
  intros C S. destruct (challenge_applies lv pl g q r C S) as (c & I & _). intros E. unfold read_challenges in I. rewrite E in I. destruct I.
Qed.

(** *** Any application can be guarded

    The guard looks at the request before the method does. *)
Section Guarded.
Context {St : Type} (A : app St).
Definition guarded (g : guard) : app St :=
  mkApp St (a_kind A) (a_general A) (a_cur A) (a_target A) (a_implemented A) (a_allow A) (a_defined A) (a_put A) (a_act A) (a_partial A)
    (fun s q st => a_early A s q st \/ (st = 401 /\ Lacks (gd_judge g q)) \/ (st = 403 /\ gd_judge g q = Inadequate)) (a_side A)
    (fun s q c => a_sit A s q c \/ (c = SUnauthenticated /\ Lacks (gd_judge g q)) \/ (c = SForbidden /\ gd_judge g q = Inadequate))
    (a_temporary A) (a_preferred A) (a_reflect A) (a_resolve A) (a_rules A) (a_late A).
Theorem guarded_ok g : AppOk A -> AppOk (guarded g).
Proof.
  intros []. constructor; auto.
  - intros s q. destruct (ok_put s q) as [X|[X|X]]; [left; exact X|right; left; left; exact X|right; right; left; exact X].
  - intros s q. destruct (ok_reflect s q) as [X|X]; [left; exact X|right; left; exact X].
Qed.
Lemma guarded_wire g s : AppWire A s -> AppWire (guarded g) s.
Proof. intros []. constructor; auto. Qed.

(** The refusal: with the challenges [l], or 403. *)
Definition refusal (st : nat) (l : list chal) (m : bytes) : resp :=
  mkResp st (if st =? 401 then [(B "WWW-Authenticate", chal_text l)] else []) (if bytes_eqb m s_HEAD_c then [] else note).
Lemma refusal_values st l m n : values n (refusal st l m) = if (st =? 401) && bytes_eqb s_www_auth n then [chal_text l] else [].
Proof. unfold values, refusal. cbn [rfields]. destruct (st =? 401); [|reflexivity]. cbn [andb]. unfold field_values. cbn [filter fst]. change (lower (B "WWW-Authenticate")) with s_www_auth. destruct (bytes_eqb s_www_auth n); reflexivity. Qed.
Lemma refusal_core g s q st l : ServerOk A -> l <> [] -> Forall chal_ok l -> req_method q <> s_HEAD_c ->
  (st = 401 /\ Lacks (gd_judge g q)) \/ (st = 403 /\ gd_judge g q = Inadequate) -> Core (guarded g) Should s q s (refusal st l (req_method q)).
Proof.
  intros K N F M V. assert (R : 400 <= st < 600 /\ st <> 405 /\ st <> 413 /\ st <> 416 /\ st <> 426 /\ st <> 407 /\ st <> 501) by (destruct V as [[-> _]|[-> _]]; repeat split; first [lia|discriminate]).
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7). pose proof (refusal_values st l (req_method q)) as FV.
  assert (HM : bytes_eqb (req_method q) s_HEAD_c = false) by (apply not_true_iff_false; intros X; apply bytes_eqb_eq in X; exact (M X)).
  assert (NE : st = 401 -> list_elems (values s_www_auth (refusal st l (req_method q))) <> []).
  { intros ->. rewrite FV. cbn [Nat.eqb andb]. change (bytes_eqb s_www_auth s_www_auth) with true. cbv iota. intros E. destruct (challenges_written l F) as (_ & _ & W). unfold read_challenges in W. change (401 =? 401) with true in E. cbv iota in E. rewrite E in W. exact (N (eq_sym W)). }
  split; [|split; [|split]].
  - apply answers_err; [|exact R4]. split; [exact R1|]. split; [|split].
    + destruct V as [[-> V]|[-> V]]; cbn; left; right; [left|right]; auto.
    + split; [|split; [exact NE|split; [intros E; destruct (R2 E)|split; [intros E; destruct (R6 E)|split; [intros E; destruct (R5 E)|intros _ E; destruct (R3 E)]]]]].
      intros n I. cbn [status refusal] in I. unfold required_table in I. cbn [In] in I.
      repeat (destruct I as [I|I]; [pose proof (f_equal fst I) as E1; pose proof (f_equal snd I) as E2; cbn [fst snd] in E1, E2; first [lia|subst n; intros E; apply (NE (eq_sym E1)); rewrite E; reflexivity]|]). destruct I.
    + intros _ _. unfold refusal. cbn [rbody]. rewrite HM. discriminate.
  - apply framed_bare; [rewrite FV, andb_false_r; reflexivity|rewrite FV, andb_false_r; reflexivity|]. cbn [status refusal]. intros [B|B]; [|lia]. rewrite bodiless_error in B; [discriminate|exact M|lia].
  - exact K.
  - exists BeforeDispatch. split; [destruct V as [V|V]; right; [left|right]; exact V|]. split; [cbn; lia|]. split; [exact R2|]. split; [exact R7|apply same_refl].
Qed.
Lemma refusal_effect g s q st l : ServerOk A -> l <> [] -> Forall chal_ok l ->
  (st = 401 /\ Lacks (gd_judge g (checked q))) \/ (st = 403 /\ gd_judge g (checked q) = Inadequate) -> Effect (guarded g) Should s q s (refusal st l (req_method q)).
Proof.
  intros K N F V. unfold Effect, checked in *. destruct (is_m s_HEAD_c q) eqn:E.
  - apply is_m_eq in E. exists (refusal st l s_GET). split; [exact (refusal_core g s (as_get q) st l K N F ltac:(discriminate) V)|]. rewrite E.
    assert (X : forall n, values n (refusal st l s_HEAD_c) = values n (refusal st l s_GET)) by (intros n; rewrite !refusal_values; reflexivity).
    split; [reflexivity|]. split; [apply framed_bare; [rewrite refusal_values, andb_false_r; reflexivity|rewrite refusal_values, andb_false_r; reflexivity|reflexivity]|].
    split; [left; rewrite refusal_values, andb_false_r; reflexivity|]. split; [intros n _; apply X|intros _ n _ _; left; apply X].
  - apply refusal_core; try assumption. intros X. apply is_m_eq in X. congruence.
Qed.
(** Whatever the request asks for, and with whichever conditions, the
    guard can answer it as §11.4 says, and that is an exchange.  The guard
    judges HEAD as the GET it stands for. *)
Theorem guard_answers g L s s' q st l : ServerOk A -> l <> [] -> Forall chal_ok l -> (exists c, In c l /\ gd_fits g q c) -> a_side A (bare q) s s' ->
  gd_judge g (checked (bare q)) = gd_judge g q -> (st = 401 /\ Lacks (gd_judge g q)) \/ (st = 403 /\ gd_judge g q = Inadequate) ->
  Exchange (guarded g) (with_pre st L) Should s q s' (refusal st l (req_method q)) /\ Challenged Should at_origin g q (refusal st l (req_method q)).
Proof.
  intros K N F FT SD J V. assert (E : is_2xx st || (st =? 412) = false) by (destruct V as [[-> _]|[-> _]]; reflexivity).
  assert (X : Effect (guarded g) Should s (bare q) s (refusal st l (req_method q))) by (apply (refusal_effect g s (bare q) st l K N F); rewrite J; exact V).
  split.
  - apply E_method; [|exists s; split; [exact X|exact SD]]. apply AP_plain; [intros (_ & P & _); unfold pre_ok in P; cbn in P; congruence|].
    split; [exists s; exact X|]. split; [|reflexivity]. unfold one_ctype. pose proof (refusal_values st l (req_method q) s_content_type) as Y. unfold values in Y. rewrite Y, andb_false_r. cbn. lia.
  - assert (O : forall v w, v = w -> v = Inadequate -> Lacks w -> False) by (intros v w -> -> [Y|[Y|[Y|[]]]]; discriminate Y). constructor; cbn [at_origin pl_asks pl_code]; rewrite ?refusal_values.
    + destruct V as [[-> V]|[-> V]]; [exists l; split; [|intros _; exact FT]|exists []; split; [apply no_challenges|discriminate]].
      change ((401 =? 401) && bytes_eqb s_www_auth s_www_auth) with true. exact (proj1 (proj2 (challenges_written l F))).
    + cbn [status refusal]. intros ->. destruct V as [[_ V]|[V _]]; [exact V|discriminate V].
    + cbn [status refusal]. intros _ Y. destruct V as [[-> _]|[_ V]]; [reflexivity|destruct (O _ _ eq_refl V Y)].
    + cbn [status refusal]. intros _ Y. destruct V as [[_ V]|[-> _]]; [destruct (O _ _ eq_refl Y V)|left; reflexivity].
Qed.
(** Where the guard lets the request pass, the application answers as it
    would alone. *)
Lemma guarded_holds g s q c : Holds (facts_of A s q) q c -> Holds (facts_of (guarded g) s q) q c.
Proof. unfold Holds. destruct c; cbn; tauto. Qed.
Lemma guarded_error g lv s q r : ErrorOk lv (facts_of A s q) q r -> ErrorOk lv (facts_of (guarded g) s q) q r.
Proof. intros (E1 & E2 & E3 & E4). split; [exact E1|]. split; [exact (guarded_holds g s q _ E2)|]. split; [exact E3|exact E4]. Qed.
Lemma guarded_core g lv s q s1 r : Core A lv s q s1 r -> Core (guarded g) lv s q s1 r.
Proof.
  intros (H & F & S & d & D). split; [|split; [exact F|split; [exact S|exists d; destruct d; [cbn in *; tauto|exact D]]]]. destruct H.
  - eapply (A_get (guarded g)); eassumption.
  - eapply (A_get_transformed (guarded g)); eassumption.
  - eapply (A_put (guarded g)); eassumption.
  - eapply (A_delete (guarded g)); eassumption.
  - eapply (A_accepted (guarded g)); eassumption.
  - eapply (A_act (guarded g)); eassumption.
  - eapply (A_see_other (guarded g)); eassumption.
  - eapply (A_options (guarded g)); eassumption.
  - eapply (A_trace (guarded g)); eassumption.
  - eapply (A_connect (guarded g)); eassumption.
  - eapply (A_redirect (guarded g)); eassumption.
  - eapply (A_error (guarded g)); eauto using guarded_error.
Qed.
Lemma guarded_effect g lv s q s1 r : Effect A lv s q s1 r -> Effect (guarded g) lv s q s1 r.
Proof. unfold Effect. destruct (is_m s_HEAD_c q); [intros (h & H & K); exists h; split; [exact (guarded_core g _ _ _ _ _ H)|exact K]|apply guarded_core]. Qed.
Lemma guarded_prec g lv L s q st v : Prec lv (method_ctx A L lv s q) q st v -> Prec lv (method_ctx (guarded g) L lv s q) q st v.
Proof.
  induction 1; [eapply P1_true|eapply P1_false|eapply P1_skip|eapply P2_true|eapply P2_false|eapply P2_skip|eapply P3_true|eapply P3_false_get|eapply P3_false|
    eapply P3_skip|eapply P3_cache|eapply P4_true|eapply P4_false|eapply P4_perform|eapply P4_skip|eapply P5_range|eapply P5_full]; eassumption.
Qed.
Lemma guarded_processing g lv L s q o : Processing lv (method_ctx A L lv s q) q o -> Processing lv (method_ctx (guarded g) L lv s q) q o.
Proof.
  assert (B : forall r, base_of A L lv s q r -> base_of (guarded g) L lv s q r) by (intros r ((s1 & E) & H); split; [exists s1; exact (guarded_effect g _ _ _ _ _ E)|exact H]).
  intros [q' R K|q' R K|r N X|base r N P X H F|e r N P S F E|r N P Y M S T F|b r N P X M|b base l parts multi r N P X G R Y H F|b base R r N P X G Y D H F E|b base N P X G R];
    try apply (guarded_prec g) in P; try apply B in X.
  - exact (AP_forward lv (method_ctx (guarded g) L lv s q) q q' R K).
  - exact (AP_cache_forward lv (method_ctx (guarded g) L lv s q) q q' R K).
  - exact (AP_plain lv (method_ctx (guarded g) L lv s q) q r N X).
  - exact (AP_304 lv (method_ctx (guarded g) L lv s q) q base r N P X H F).
  - exact (AP_412 lv (method_ctx (guarded g) L lv s q) q e r N P S F E).
  - exact (AP_already lv (method_ctx (guarded g) L lv s q) q r N P Y M S T F).
  - exact (AP_perform lv (method_ctx (guarded g) L lv s q) q b r N P X M).
  - exact (AP_206 lv (method_ctx (guarded g) L lv s q) q b base l parts multi r N P X G R Y H F).
  - exact (AP_416 lv (method_ctx (guarded g) L lv s q) q b base R r N P X G Y D H F E).
  - exact (AP_reject lv (method_ctx (guarded g) L lv s q) q b base N P X G R).
Qed.
Theorem guard_open g lv L s q s' r : Exchange A L lv s q s' r -> Exchange (guarded g) L lv s q s' r.
Proof.
  intros [s1 t P (s2 & E & D)|o s1 t P O D|o s1 t P O D|s1 t P (R & H) D]; pose proof (guarded_processing g _ _ _ _ _ P) as P'.
  - apply E_method; [exact P'|exists s2; split; [exact (guarded_effect g _ _ _ _ _ E)|exact D]].
  - eapply E_kept; eassumption.
  - eapply E_range; eassumption.
  - eapply E_reject; [exact P'| |exact D]. split; [|exact H]. destruct R as (R1 & R2 & R3 & R4). split; [exact R1|]. split; [|split; [exact R3|exact R4]].
    revert R2. unfold Holds. destruct (situation_of (status t)); cbn; tauto.
Qed.

(** *** The entry for a server that enforces its guard

    [guarded] only adds answers: 401 and 403 become possible, and all that
    was possible still is ([guard_open]).  So [Exchange (guarded g)] does
    not say that a request without credentials is refused
    ([guard_not_enforced]).  A server that keeps §11.4 is one whose
    exchanges are also [Challenged]: this is the relation to use for it. *)
Definition AuthExchange (g : guard) (L : local) (lv : level) (s : St) (q : request) (s' : St) (r : resp) : Prop :=
  Exchange (guarded g) L lv s q s' r /\ Challenged lv at_origin g q r.
(** Every answer to a request that lacks credentials is the challenge, and
    the method was not applied: what changed is a side effect. *)
Theorem auth_refused g L s q s' r : AuthExchange g L Should s q s' r -> Lacks (gd_judge g q) ->
  status r = 401 /\ (exists c, In c (read_challenges (values s_www_auth r)) /\ gd_fits g q c) /\ exists s1 q0, Same A s s1 /\ a_side A q0 s1 s'.
Proof.
  intros [X C] V. pose proof (cd_asks _ _ _ _ _ C eq_refl V) as E. split; [exact E|]. split; [exact (challenge_applies _ _ _ _ _ C E)|].
  assert (I : In (status r) not_applied) by (rewrite E; left; reflexivity). exact (exchange_not_applied (guarded g) L Should s q s' r X I).
Qed.
Theorem auth_forbidden g L s q s' r : AuthExchange g L Should s q s' r -> gd_judge g q = Inadequate -> status r = 403 \/ status r = 404.
Proof. intros [_ C] V. exact (cd_refuses _ _ _ _ _ C eq_refl V). Qed.
(** Others are answered as before; the application does not answer 401 by
    itself, and what it says in WWW-Authenticate, if anything, is legal. *)
Theorem auth_passes g L lv s q s' r : gd_judge g q = Open \/ gd_judge g q = Accepted -> Exchange A L lv s q s' r -> status r <> 401 -> (exists l, Challenges true l (values s_www_auth r)) ->
  AuthExchange g L lv s q s' r.
Proof.
  intros V X N (l & C). split; [exact (guard_open g lv L s q s' r X)|]. assert (NL : ~ Lacks (gd_judge g q)) by (intros K; destruct V as [V|V]; rewrite V in K; cbn in K; repeat (destruct K as [K|K]; [discriminate K|]); exact K).
  constructor; cbn [at_origin pl_code pl_asks].
  - exists l. split; [exact C|]. intros E. destruct (N E).
  - intros E. destruct (N E).
  - intros _ K. destruct (NL K).
  - intros _ K. destruct V as [V|V]; rewrite V in K; discriminate K.
Qed.
(** What the refusals need of a guard: its judgement does not hang on the
    fields a server drops before it looks at the method, and for every
    request there is a legal challenge that applies. *)
Record GuardOk (g : guard) : Prop := mkGuardOk {
  go_stable : forall q, gd_judge g (checked (bare q)) = gd_judge g q;
  go_asks : forall q, Lacks (gd_judge g q) -> exists l c, Forall chal_ok l /\ In c l /\ gd_fits g q c
}.
Theorem auth_exists g L s q : AppOk A -> GuardOk g -> (forall k a, exists b, a_side A k a b) -> Lacks (gd_judge g q) ->
  exists s' r, AuthExchange g (with_pre 401 L) Should s q s' r.
Proof.
  intros K [J G] T V. destruct (G q V) as (l & c & F & I & FT). destruct (T (bare q) s) as (s' & SD). exists s', (refusal 401 l (req_method q)).
  apply (guard_answers g L s s' q 401 l (ok_server A K)); [intros ->; exact I|exact F|exists c; auto|exact SD|exact (J q)|left; auto].
Qed.
End Guarded.

(** ** The client's side (HF77, HF78, §11.4) *)
Record wallet := mkWallet {
  wl_knows : bytes -> bool;             (* the schemes it understands, by their names in lower case *)
  wl_rank : bytes -> nat;               (* how secure it thinks a scheme is *)
  wl_creds : chal -> chal -> Prop       (* credentials it has, or makes, for a challenge *)
}.
(** It ought to take the most secure scheme it understands. *)
Definition Picks (lv : level) (w : wallet) (l : list chal) (c : chal) : Prop :=
  In c l /\ wl_knows w (scheme c) = true /\ (lv = Should -> forall d, In d l -> wl_knows w (scheme d) = true -> wl_rank w (scheme d) <= wl_rank w (scheme c)).
(** The request repeated with credentials for a challenge of [r]; what
    concerns the other place stays. *)
Inductive Answered (lv : level) (pl : place) (w : wallet) (r : resp) (q q' : request) (c k : chal) : Prop :=
| An_creds t : status r = pl_code pl -> Picks lv w (read_challenges (values (pl_asks pl) r)) c -> wl_creds w c k -> scheme k = scheme c ->
    Creds true k t -> Differs [pl_gives pl] q q' -> field_values (pl_gives pl) (req_fields q') = [t] -> Answered lv pl w r q q' c k.
Theorem answered_obeys a b pl w r q q' c k : obeys a b -> Answered a pl w r q q' c k -> Answered b pl w r q q' c k.
Proof. intros O [t S (I & N & R) H1 H2 H3 H4 H5]. destruct (obeys_facts a b O) as (_ & _ & F). eapply An_creds; eauto. split; [exact I|]. split; [exact N|auto]. Qed.
(** It is one of the recoveries of §15.5. *)
Theorem answer_recovers lv lv' w r q q' c k a : Answered lv at_origin w r q q' c k \/ Answered lv at_proxy w r q q' c k -> Recovers lv' a q r q'.
Proof. intros [[t S _ _ _ _ D V]|[t S _ _ _ _ D V]]; [apply Rc_401|apply Rc_407]; auto; cbn [at_origin at_proxy pl_gives] in V; rewrite V; discriminate. Qed.
(** The server reads the credentials that were meant. *)
Theorem answer_read lv pl w r q q' c k : Answered lv pl w r q q' c k -> read_creds (field_values (pl_gives pl) (req_fields q')) = Some k.
Proof. intros [t _ _ _ _ C _ V]. rewrite V. exact (creds_read true k t C). Qed.

(** *** There is one, if a scheme is known and there are credentials *)
Definition with_field (n v : bytes) (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (filter (not_named (lower n)) (req_fields q) ++ [(n, v)]) (req_body q) (req_trailers q).
Lemma not_named_other n m fs : bytes_eqb n m = false -> field_values m (filter (not_named n) fs) = field_values m fs.
Proof.
  intros N. unfold field_values, not_named. induction fs as [|f l IH]; [reflexivity|]. cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:Y; cbn [negb].
  - apply bytes_eqb_eq in Y. rewrite Y, N. exact IH.
  - cbn [filter]. destruct (bytes_eqb (lower (fst f)) m); cbn [map]; rewrite IH; reflexivity.
Qed.
Lemma with_field_values n v q m : field_values m (req_fields (with_field n v q)) = if bytes_eqb (lower n) m then [v] else field_values m (req_fields q).
Proof.
  cbn [with_field req_fields]. rewrite H1Ser.field_values_app. destruct (bytes_eqb (lower n) m) eqn:E.
  - apply bytes_eqb_eq in E. subst m. rewrite field_values_drop_same. unfold field_values. cbn [filter fst]. rewrite eqb_refl_b. reflexivity.
  - rewrite (not_named_other _ _ _ E). unfold field_values at 2. cbn [filter fst]. rewrite E. apply app_nil_r.
Qed.
Lemma with_field_differs n v q : Differs [lower n] q (with_field n v q).
Proof.
  repeat (split; [reflexivity|]). intros m N. rewrite with_field_values. destruct (bytes_eqb (lower n) m) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. destruct (N (or_introl E)).
Qed.
Lemma most {T} (f : T -> nat) (p : T -> bool) l : (exists x, In x l /\ p x = true) -> exists x, In x l /\ p x = true /\ forall y, In y l -> p y = true -> f y <= f x.
Proof.
  induction l as [|a l IH]; intros (x & I & P); [destruct I|].
  destruct (existsb p l) eqn:E.
  - apply existsb_exists in E. destruct (IH E) as (y & I1 & P1 & M). destruct (p a) eqn:Q; [destruct (le_lt_dec (f a) (f y)) as [L|L]|].
    + exists y. split; [right; exact I1|]. split; [exact P1|]. intros z [<-|I2] P2; auto.
    + exists a. split; [left; reflexivity|]. split; [exact Q|]. intros z [<-|I2] P2; [auto|]. specialize (M z I2 P2). lia.
    + exists y. split; [right; exact I1|]. split; [exact P1|]. intros z [<-|I2] P2; [congruence|auto].
  - rewrite <- not_true_iff_false in E. destruct I as [->|I]; [|destruct E; apply existsb_exists; eauto].
    exists x. split; [left; reflexivity|]. split; [exact P|]. intros z [<-|I2] P2; [auto|]. destruct E. apply existsb_exists. eauto.
Qed.
Definition field_of (pl : place) : bytes := if pl_code pl =? 401 then B "Authorization" else B "Proxy-Authorization".
Lemma field_of_gives pl : pl = at_origin \/ pl = at_proxy -> lower (field_of pl) = pl_gives pl.
Proof. intros [->| ->]; reflexivity. Qed.
Theorem answer_exists pl w r q : pl = at_origin \/ pl = at_proxy -> status r = pl_code pl ->
  (exists c, In c (read_challenges (values (pl_asks pl) r)) /\ wl_knows w (scheme c) = true) ->
  (forall c, wl_knows w (scheme c) = true -> exists k, wl_creds w c k /\ scheme k = scheme c /\ chal_ok k) ->
  exists c k, chal_ok k /\ Answered Should pl w r q (with_field (field_of pl) (chal_text [k]) q) c k.
Proof.
  intros P S E H. destruct (most (fun c => wl_rank w (scheme c)) (fun c => wl_knows w (scheme c)) _ E) as (c & I & N & M). destruct (H c N) as (k & K1 & K2 & K3).
  exists c, k. split; [exact K3|]. apply An_creds with (t := chal_text [k]); auto.
  - split; [exact I|]. split; [exact N|]. intros _. exact M.
  - exact (proj1 (creds_written k K3)).
  - rewrite <- (field_of_gives pl P). apply with_field_differs.
  - rewrite with_field_values, (field_of_gives pl P), eqb_refl_b. reflexivity.
Qed.
(** And it can be sent where the request could. *)
Lemma fit_join l : l <> [] -> Forall Fit l -> Fit (join_list l).
Proof.
  intros N F. induction F as [|t l T F IH]; [congruence|]. destruct l as [|t' l]; [exact T|]. change (join_list (t :: t' :: l)) with (t ++ [COMMA; SP] ++ join_list (t' :: l)).
  apply fit_around; [exact T|repeat constructor|apply IH; discriminate].
Qed.
Lemma fit_param nv : param_ok nv -> Fit (param_text nv).
Proof.
  destruct nv as [n v]. intros [N Q]. cbn [fst snd] in *. unfold param_text. cbn [fst snd]. change (Fit (n ++ [EQ] ++ (if bytes_eqb (lower n) s_realm then quote_string v else value_text v))).
  apply fit_around; [exact (fit_token n N)|repeat constructor|]. destruct (bytes_eqb _ _); [exact (fit_quoted v Q)|]. unfold value_text. destruct (matchb token v) eqn:M; [apply fit_token, matchb_spec; exact M|exact (fit_quoted v Q)].
Qed.
Lemma fit_68 t : matches token68 t -> Fit t.
Proof.
  intros T. destruct (t68_shape t T) as (N & _ & a & k & E & _ & F). destruct (ends_plain t N) as [(b & r & E1 & I1) (r' & b' & E2 & I2)]; [eapply Forall_impl; [|exact F]; intros b H; apply H|].
  split; [|split; [exists b, r; split; [exact E1|exact I1]|exists r', b'; split; [exact E2|exact I2]]].
  apply seq_inv in T as (x & y & -> & X & Y). apply Forall_app. split.
  - destruct (plus_charclass char68 x eq_refl X) as [_ G]. eapply Forall_impl; [|exact G]. intros c H. cbv beta in H. destruct c; vm_compute in H; first [discriminate H|vm_compute; reflexivity].
  - clear -Y. remember (RStar (RChar x3d)) as r eqn:R. induction Y; try discriminate R; [constructor|]. injection R as ->. apply char_is in Y1. subst. constructor; [vm_compute; reflexivity|exact (IHY2 eq_refl)].
Qed.
Lemma chal_elems_fit c : chal_ok c -> Forall Fit (chal_elems c).
Proof.
  destruct c as [s [t|[|p ps]]]; intros [M K]; cbn [ch_scheme ch_info info_ok] in *; unfold chal_elems; cbn [ch_scheme ch_info].
  - constructor; [apply fit_around; [exact (fit_token s M)|repeat constructor|exact (fit_68 t K)]|constructor].
  - constructor; [exact (fit_token s M)|constructor].
  - destruct K as [K _]. inversion K as [|? ? P PS]; subst. constructor; [apply fit_around; [exact (fit_token s M)|repeat constructor|exact (fit_param p P)]|]. clear -PS. induction PS; constructor; auto using fit_param.
Qed.
Lemma fit_chals l : l <> [] -> Forall chal_ok l -> Fit (chal_text l).
Proof.
  intros N F. apply fit_join.
  - destruct l as [|[s [t|[|p ps]]] l]; [congruence|discriminate..].
  - clear N. induction F as [|c l C _ IH]; [constructor|]. cbn [flat_map]. apply Forall_app. split; [exact (chal_elems_fit c C)|exact IH].
Qed.
Theorem answer_sendable lv c pl k q : pl = at_origin \/ pl = at_proxy -> chal_ok k -> ClientReq lv c q -> (req_method q = s_TRACE_c -> c_sensitive c (pl_gives pl) = false) ->
  ClientReq lv c (with_field (field_of pl) (chal_text [k]) q).
Proof.
  intros P K (O & C & T & Op & M) TR. pose proof (field_of_gives pl P) as FG. set (n := field_of pl) in *. set (v := chal_text [k]) in *. set (q' := with_field n v q).
  assert (FV : forall m, bytes_eqb (pl_gives pl) m = false -> field_values m (req_fields q') = field_values m (req_fields q)) by (intros m N; unfold q'; rewrite with_field_values, FG, N; reflexivity).
  assert (FO : field_ok (n, v) = true) by (apply fit_field; [subst n; destruct P as [->| ->]; vm_compute; reflexivity|apply fit_chals; [discriminate|constructor; [exact K|constructor]]]).
  assert (AL : forallb field_ok (req_fields q) = true -> forallb field_ok (req_fields q') = true).
  { intros A. unfold q'. cbn [with_field req_fields]. rewrite forallb_app. apply andb_true_iff. split; [|cbn [forallb]; rewrite FO; reflexivity]. rewrite forallb_forall in A |- *. intros f I. apply filter_In in I as [I _]. exact (A f I). }
  assert (NE : no_empty_elems (req_fields q') = no_empty_elems (req_fields q)).
  { unfold no_empty_elems, sl_list_names. cbn [forallb]. rewrite !FV by (destruct P as [->| ->]; reflexivity). reflexivity. }
  assert (CL : client_ok q' = true).
  { revert O. unfold client_ok, ser_ok. cbv zeta. unfold sender_lists_ok. rewrite NE. unfold conn_options, elems_lower, host_ok, cl_ok, if_range_ok, cc_delta_ok. rewrite !FV by (destruct P as [->| ->]; reflexivity).
    change (req_method q') with (req_method q). change (req_target q') with (req_target q). change (req_version q') with (req_version q). change (req_body q') with (req_body q). change (req_trailers q') with (req_trailers q).
    destruct (forallb field_ok (req_fields q)); [rewrite (AL eq_refl); auto|]. rewrite !andb_false_r. discriminate. }
  split; [exact CL|]. split; [exact C|]. split; [|split].
  - intros MT f I. cbn [with_field req_fields] in I. apply in_app_or in I as [I|[<-|[]]]; [apply filter_In in I as [I _]; exact (T MT f I)|]. cbn [fst]. rewrite FG. exact (TR MT).
  - intros MO B. rewrite FV by (destruct P as [->| ->]; reflexivity). exact (Op MO B).
  - unfold MaxForwardsOk. rewrite !FV by (destruct P as [->| ->]; reflexivity). exact M.
Qed.

(** ** Where credentials may go by themselves (HF77, §11.5) *)

(** What the user agent remembers: these credentials were accepted for
    this URI, in answer to this challenge.  [sp_beyond]: the scheme
    explicitly lets the space reach outside its server; [sp_valid]: the
    time and the preferences that §11.5 leaves to scheme and user. *)
Record grant := mkGrant { gr_uri : uref; gr_chal : chal; gr_creds : chal }.
Record spaces := mkSpaces { sp_beyond : chal -> uref -> uref -> Prop; sp_valid : grant -> uref -> Prop; sp_realm : uref -> option (option bytes) }.
(** The protection space: the origin with the realm, if there is one.
    [sp_realm v]: the realm the client knows [v] to be in, if it knows. *)
Definition Within (sp : spaces) (g : grant) (v : uref) : Prop :=
  (SameOrigin (gr_uri g) v \/ sp_beyond sp (gr_chal g) (gr_uri g) v) /\ (forall rl, sp_realm sp v = Some rl -> rl = realm (gr_chal g)).
(** Why a request for [v] carries credentials [k]: in answer to a
    challenge of [v]; again, within the space; or because the user or a
    configuration gives them for that server ("usually, but not
    necessarily, after receiving a 401"). *)
Inductive SentAuth (sp : spaces) (log : list grant) (given : origin -> chal -> Prop) (answering : chal -> Prop) (v : uref) (k : chal) : Prop :=
| SA_answer : answering k -> SentAuth sp log given answering v k
| SA_again g : In g log -> gr_creds g = k -> Within sp g v -> sp_valid sp g v -> SentAuth sp log given answering v k
| SA_given o : origin_of v = Some o -> given o k -> SentAuth sp log given answering v k.
(** No credentials cross to another server on their own: not to another
    host, port or scheme. *)
Theorem stays_home sp log given v k : (forall c u w, ~ sp_beyond sp c u w) -> SentAuth sp log given (fun _ => False) v k ->
  (exists g, In g log /\ gr_creds g = k /\ SameOrigin (gr_uri g) v) \/ exists o, origin_of v = Some o /\ given o k.
Proof. intros N [[]|g I E [[S|B] _] _|o O G]; [left; eauto|destruct (N _ _ _ B)|right; eauto]. Qed.
(** Two realms of one server are two spaces. *)
Theorem realms_apart sp g v rl : sp_realm sp v = Some rl -> rl <> realm (gr_chal g) -> ~ Within sp g v.
Proof. intros E N [_ H]. exact (N (H rl E)). Qed.
(** A redirect: a user agent that makes this field itself carries it on
    only as it says for the new URI, so nothing of the old one leaks. *)
Theorem redirect_creds ag d u q st v u' q' : Redirects Should ag d u q st v u' q' -> ag_auto ag s_authorization = true ->
  field_values s_authorization (req_fields q') = field_values s_authorization (ag_fresh ag u' (req_method q')).
Proof. intros R A. apply (rd_auto _ _ _ _ _ _ _ _ _ R); [reflexivity|discriminate|exact A|]. unfold gone. apply andb_false_r. Qed.
(** One way to have them: from the log, for the URI at hand. *)
Definition remembered (ok : grant -> uref -> bool) (log : list grant) (v : uref) : list field :=
  match find (fun g => if same_origin_dec (gr_uri g) v then ok g v else false) log with Some g => [(B "Authorization", chal_text [gr_creds g])] | None => [] end.
Theorem remembered_ok sp ok log given v : (forall g, In g log -> chal_ok (gr_creds g)) ->
  (forall g, ok g v = true -> sp_valid sp g v /\ forall rl, sp_realm sp v = Some rl -> rl = realm (gr_chal g)) ->
  field_values s_authorization (remembered ok log v) = [] \/
  exists k, field_values s_authorization (remembered ok log v) = [chal_text [k]] /\ Creds true k (chal_text [k]) /\ SentAuth sp log given (fun _ => False) v k.
Proof.
  intros K H. unfold remembered. destruct (find _ log) as [g|] eqn:F; [|left; reflexivity]. right. apply find_some in F as [I F]. destruct (same_origin_dec _ _) as [S|]; [|discriminate F].
  exists (gr_creds g). split; [reflexivity|]. split; [exact (proj1 (creds_written _ (K g I)))|]. destruct (H g F) as [V R]. exact (SA_again sp log given _ v _ g I eq_refl (conj (or_introl S) R) V).
Qed.

(** ** A proxy that asks for authentication (HF78, §11.7) *)

(** It asks, or it goes on; then it consumes the credentials, unless the
    proxies authenticate a request together ([coop]).  What it sends of
    that field may be its own, for the next proxy ([HFProxy.HopAuth]). *)
Inductive ProxyStep (lv : level) (px : proxy) (g : guard) (coop : bool) (q : request) : request + resp -> Prop :=
| PS_ask r : status r = 407 -> Challenged lv at_proxy g q r -> ProxyStep lv px g coop q (inr r)
| PS_refuse r : gd_judge g q = Inadequate -> status r <> 407 -> Challenged lv at_proxy g q r -> ProxyStep lv px g coop q (inr r)
| PS_forward q' : FwdReq lv px q q' -> (lv = Should -> gd_judge g q = Open \/ gd_judge g q = Accepted) ->
    (gd_judge g q <> Open -> coop = false -> field_values s_proxy_authorization (req_fields q') = [] \/ field_values s_proxy_authorization (req_fields q') = px_gen px s_proxy_authorization) ->
    ProxyStep lv px g coop q (inl q').
(** A request without what the proxy asks for goes no further. *)
Theorem proxy_stops px g coop q x : ProxyStep Should px g coop q x -> Lacks (gd_judge g q) -> exists r c, x = inr r /\ status r = 407 /\ In c (read_challenges (values s_proxy_auth r)) /\ gd_fits g q c.
Proof.
  intros [r S C|r E N C|q' F O _] L.
  - destruct (challenge_applies _ _ _ _ _ C S) as (c & I & G). eauto 6.
  - rewrite E in L. destruct L as [L|[L|[L|[]]]]; discriminate L.
  - destruct (O eq_refl) as [E|E]; rewrite E in L; destruct L as [L|[L|[L|[]]]]; discriminate L.
Qed.
(** Consumed by the first that expects them: the next hop sees none of
    the client's; one that expects none may hand them on. *)
Theorem proxy_consumes lv px g q q' : ProxyStep lv px g false q (inl q') -> gd_judge g q <> Open -> px_gen px s_proxy_authorization = [] ->
  field_values s_proxy_authorization (req_fields q') = [].
Proof. intros H N G. inversion H as [| |? F O C]; subst. destruct (C N eq_refl) as [E|E]; congruence. Qed.
(** Whatever it does with its own, those for the origin server pass. *)
Theorem proxy_leaves lv px g coop q q' : ProxyStep lv px g coop q (inl q') -> ~ In s_authorization (conn_options (req_fields q)) ->
  field_values s_authorization (req_fields q') = field_values s_authorization (req_fields q).
Proof. intros H. inversion H as [| |? F _ _]; subst. exact (fq_auth _ _ _ _ F). Qed.
(** *** One proxy *)
Definition consumed (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (filter (not_named s_proxy_authorization) (req_fields q)) (req_body q) (req_trailers q).
Theorem consumed_ok lv px q q' : FwdReq lv px q q' -> FwdReq lv px q (consumed q') /\ field_values s_proxy_authorization (req_fields (consumed q')) = [].
Proof.
  intros F. assert (Z : field_values s_proxy_authorization (req_fields (consumed q')) = []) by apply field_values_drop_same.
  assert (V : forall n, bytes_eqb s_proxy_authorization n = false -> field_values n (req_fields (consumed q')) = field_values n (req_fields q')) by (intros n; apply not_named_other).
  assert (W : forall n, n <> s_proxy_authorization -> field_values n (req_fields (consumed q')) = field_values n (req_fields q')) by (intros n N; apply V; apply not_true_iff_false; intros X; apply bytes_eqb_eq in X; congruence).
  assert (CO : conn_options (req_fields (consumed q')) = conn_options (req_fields q')) by (unfold conn_options; rewrite V by reflexivity; reflexivity).
  split; [|exact Z]. destruct F. constructor; try assumption; try (rewrite V by reflexivity; assumption).
  - destruct fq_hop as (H1 & H2 & H3). unfold HopOk, Own, Kept. rewrite CO. split; [exact H1|]. split.
    + intros n I N. rewrite W by (intros ->; apply N; cbn; auto 8). exact (H2 n I N).
    + intros n I. rewrite W by (intros ->; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I). exact (H3 n I).
  - left. exact Z.
  - intros n E. rewrite W by (intros ->; apply E; cbn; auto 8). exact (fq_fields n E).
  - destruct fq_via as (old & E & H). exists old. rewrite V by reflexivity. auto.
  - unfold MfOk, mf_value in *. rewrite !V by reflexivity. exact fq_max.
Qed.
(** For every verdict there is something to do: ask, refuse, or go on
    without the credentials meant for it. *)
Definition proxy_refusal (st : nat) (l : list chal) : resp := mkResp st (if st =? 407 then [(B "Proxy-Authenticate", chal_text l)] else []) note.
Theorem proxy_step_exists px g q l q1 : (exists c, In c l /\ gd_fits g q c) -> Forall chal_ok l -> NameOk px -> relay_req px q = Some q1 -> exists x, ProxyStep Should px g false q x.
Proof.
  intros FT F NK R.
  assert (V : forall st, values s_proxy_auth (proxy_refusal st l) = if st =? 407 then [chal_text l] else []) by (intros st; unfold values, proxy_refusal; cbn [rfields]; destruct (st =? 407); reflexivity).
  assert (NO : exists l0, Challenges true l0 []) by (exists []; apply no_challenges).
  destruct (gd_judge g q) eqn:E.
  1, 6: destruct (consumed_ok Should px q q1 (relay_req_ok px q q1 NK R)) as [C Z]; exists (inl (consumed q1)); apply PS_forward; [exact C|auto|left; exact Z].
  4:{ exists (inr (proxy_refusal 403 l)). apply PS_refuse; [exact E|discriminate|]. constructor; cbn [at_proxy pl_asks pl_code]; rewrite ?V, ?E.
      - destruct NO as (l0 & NO). exists l0. split; [exact NO|discriminate].
      - discriminate.
      - intros _ [X|[X|[X|[]]]]; discriminate X.
      - intros _ _. left. reflexivity. }
  all: exists (inr (proxy_refusal 407 l)); apply PS_ask; [reflexivity|]; constructor; cbn [at_proxy pl_asks pl_code]; rewrite ?V, ?E;
    [exists l; split; [exact (proj1 (proj2 (challenges_written l F)))|intros _; exact FT]|intros _; cbn; tauto|reflexivity|discriminate].
Qed.
(** Along a chain where nobody before expects them and all hand them on,
    they reach the one that does. *)
Inductive HandedOn (lv : level) : list proxy -> request -> request -> Prop :=
| HO_here q : HandedOn lv [] q q
| HO_next px l q q1 q2 : FwdReq lv px q q1 -> Kept (req_fields q) (req_fields q1) s_proxy_authorization -> HandedOn lv l q1 q2 -> HandedOn lv (px :: l) q q2.
Theorem handed_on lv l q q' : HandedOn lv l q q' -> read_creds (field_values s_proxy_authorization (req_fields q')) = read_creds (field_values s_proxy_authorization (req_fields q)).
Proof. induction 1 as [|px l q q1 q2 _ [K _] _ IH]; [reflexivity|]. rewrite IH, K. reflexivity. Qed.

(** ** After the credentials were accepted (HF79, §11.6.3, §11.7.3) *)

(** What stands in one section, all lines together; [None]: nothing. *)
Definition InSection (l : option (list (bytes * bytes))) (vs : list bytes) : Prop := match l with None => vs = [] | Some l => vs <> [] /\ InfoLines true l vs end.
Definition read_section (vs : list bytes) : option (list (bytes * bytes)) := match vs with [] => None | _ => Some (read_info vs) end.
Lemma section_read l vs : InSection l vs -> read_section vs = l.
Proof. destruct l as [l|]; [intros [N I]|intros ->; reflexivity]. destruct vs as [|v vs]; [congruence|]. cbn [read_section]. rewrite (info_lines_read true l _ I). reflexivity. Qed.
(** [ps]: what the scheme of the request's credentials says of the
    parameters in the header section and of those in the trailer section.
    They come separately: whether a scheme looks at both together is its
    own affair ([each_alone]: it does not).  [tr]: it explicitly allows
    them as a trailer. *)
Definition meaning : Type := bytes -> option (list (bytes * bytes)) -> option (list (bytes * bytes)) -> Prop.
Definition each_alone (p : bytes -> list (bytes * bytes) -> Prop) : meaning := fun s h t => (forall l, h = Some l -> p s l) /\ (forall l, t = Some l -> p s l).
Record InfoOk (pl : place) (ps : meaning) (tr : bytes -> bool) (q : request) (r : resp) (trailers : list field) : Prop := mkInfoOk {
  io_field : exists h t, InSection h (values (pl_info pl) r) /\ InSection t (field_values (pl_info pl) trailers) /\
    (h <> None \/ t <> None -> exists k, read_creds (field_values (pl_gives pl) (req_fields q)) = Some k /\ ps (scheme k) h t);
  io_trailer : field_values (pl_info pl) trailers <> [] -> exists k, read_creds (field_values (pl_gives pl) (req_fields q)) = Some k /\ tr (scheme k) = true
}.
(** The client reads the parameters of all lines, and by the scheme it
    used. *)
Theorem info_meant pl ps tr q r ts k : InfoOk pl ps tr q r ts -> read_creds (field_values (pl_gives pl) (req_fields q)) = Some k ->
  values (pl_info pl) r <> [] \/ field_values (pl_info pl) ts <> [] -> ps (scheme k) (read_section (values (pl_info pl) r)) (read_section (field_values (pl_info pl) ts)).
Proof.
  intros [(h & t & H & T & M) _] K N. rewrite (section_read h _ H), (section_read t _ T). destruct M as (k' & K' & P).
  - destruct N as [N|N]; [left; intros ->; exact (N H)|right; intros ->; exact (N T)].
  - rewrite K in K'. injection K' as <-. exact P.
Qed.
(** A scheme that wants "a" and "b" together: two lines have them, and
    neither line does alone; and one that wants only one of the two is not
    content with two lines that each have one. *)
Definition has (n : bytes) (l : list (bytes * bytes)) : Prop := param_of n l <> None.
Definition both : bytes -> list (bytes * bytes) -> Prop := fun _ l => has (B "a") l /\ has (B "b") l.
Definition single : bytes -> list (bytes * bytes) -> Prop := fun _ l => ~ (has (B "a") l /\ has (B "b") l).
Theorem info_over_lines pl tr q k : pl = at_origin \/ pl = at_proxy -> read_creds (field_values (pl_gives pl) (req_fields q)) = Some k ->
  let la := [(B "a", B "1")] in let lb := [(B "b", B "2")] in let r := mkResp 200 [(pl_info pl, B "a=1"); (pl_info pl, B "b=2")] [] in
  AuthInfo true la (B "a=1") /\ AuthInfo true lb (B "b=2") /\ InfoOk pl (each_alone both) tr q r [] /\ (forall s, ~ both s la /\ ~ both s lb) /\
  ~ InfoOk pl (each_alone single) tr q r [] /\ forall s, single s la /\ single s lb.
Proof.
  intros P K la lb r.
  assert (W : forall n v, matches token n -> forallb (fun b => matchb pair_char [b]) v = true -> AuthInfo true [(n, v)] (param_text (n, v))).
  { intros n v N V. assert (O : param_ok (n, v)) by (split; [exact N|apply Forall_forall; intros b I; rewrite forallb_forall in V; apply matchb_spec; exact (V b I)]).
    pose proof (param_written _ O) as A. exists [param_text (n, v)]. split; [constructor; [exact A|constructor]|].
    assert (E : Element (param_text (n, v))) by (right; right; left; exists n, v; exact (proj1 A)). pose proof (S_some COMMA Element _ [] [] E (M_nil _ _)) as R. rewrite app_nil_r in R. exact R. }
  assert (A : AuthInfo true la (B "a=1")) by (apply (W (B "a") (B "1")); [apply matchb_spec; vm_compute; reflexivity|vm_compute; reflexivity]).
  assert (C : AuthInfo true lb (B "b=2")) by (apply (W (B "b") (B "2")); [apply matchb_spec; vm_compute; reflexivity|vm_compute; reflexivity]).
  assert (V : values (pl_info pl) r = [B "a=1"; B "b=2"]) by (destruct P as [->| ->]; reflexivity).
  assert (S1 : InSection (Some (la ++ lb)) (values (pl_info pl) r)).
  { rewrite V. split; [discriminate|]. exists [la; lb]. split; [reflexivity|]. split; [constructor; [exact A|constructor; [exact C|constructor]]|]. intros _. right. repeat constructor; discriminate. }
  assert (N : forall (x : bytes * bytes), Some (snd x) <> None) by (intros x H; discriminate H).
  split; [exact A|]. split; [exact C|]. split.
  { split; [|intros H; destruct (H eq_refl)]. exists (Some (la ++ lb)), None. split; [exact S1|]. split; [reflexivity|]. intros _. exists k. split; [exact K|]. split; [|discriminate]. intros l E. injection E as <-. split; vm_compute; discriminate. }
  split; [intros s; split; intros [H1 H2]; [apply H2|apply H1]; vm_compute; reflexivity|]. split.
  - intros I. pose proof (info_meant _ _ _ _ _ _ k I K) as M. rewrite V in M. destruct (M ltac:(left; discriminate)) as [M' _]. specialize (M' _ eq_refl). apply M'. split; vm_compute; discriminate.
  - intros s. split; intros [H1 H2]; [apply H2|apply H1]; vm_compute; reflexivity.
Qed.
(** The rule for the trailer section is that of [HFField.std]: the
    fields are allowed there if the scheme says so. *)
Theorem info_trailer pl ps tr q r ts k : pl = at_origin \/ pl = at_proxy -> InfoOk pl ps tr q r ts -> read_creds (field_values (pl_gives pl) (req_fields q)) = Some k ->
  field_values (pl_info pl) ts <> [] -> exists d, std (tr (scheme k)) (pl_info pl) = Some d /\ d_trailer d = true.
Proof.
  intros P [_ H] K N. destruct (H N) as (k' & K' & T). rewrite K in K'. injection K' as <-. rewrite T. destruct P as [->| ->]; eexists; split; reflexivity.
Qed.

(** ** The whole of it (HF80)

    A challenge and the credentials for it cross every hop octet for
    octet, so what is given back is what the scheme made for a challenge
    the server sent. *)
Section Rounds.
Context {St : Type} (A : app St).

(** An application that leaves the matter to its guard sends 401 only to
    a request the guard found wanting. *)
Theorem only_unauthenticated g L lv s q s' r : (forall s0 q0, ~ a_sit A s0 q0 SUnauthenticated) -> gd_judge g (checked (bare q)) = gd_judge g q ->
  Exchange (guarded A g) L lv s q s' r -> status r = 401 -> Lacks (gd_judge g q).
Proof.
  intros N J X E.
  assert (K : forall q0, Holds (facts_of (guarded A g) s q0) q0 (situation_of 401) -> Lacks (gd_judge g q0)).
  { intros q0 H. cbn in H. destruct H as [[H|[[_ H]|[H _]]]|[[H _]|[[H _]|[H _]]]]; try discriminate H; [destruct (N _ _ H)|exact H]. }
  assert (C : forall q0 s1 t, status t = 401 -> Core (guarded A g) lv s q0 s1 t -> Lacks (gd_judge g q0)).
  { intros q0 s1 t E1 (H & _). apply K. destruct H; unfold PlainOk, RedirectOk in *; rewrite ?E1 in *;
      try (exfalso; repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H | H : is_2xx _ = true |- _ => discriminate H | H : 401 = _ |- _ => discriminate H end; lia).
    - exfalso. destruct (a_cur (guarded A g) s _); [destruct H3; discriminate|discriminate].
    - destruct H as (_ & H & _). rewrite E1 in H. exact H. }
  rewrite <- J. inversion X; subst.
  - match goal with Y : MethodSem _ _ _ _ _ _ |- _ => destruct Y as (s1 & Z1 & _) end. unfold Effect in Z1. unfold checked. destruct (is_m s_HEAD_c (bare q)).
    + destruct Z1 as (h & Y & Z & _). apply (C _ s1 h); [congruence|exact Y].
    + exact (C _ s1 r E Z1).
  - exfalso. match goal with Y : _ \/ _ |- _ => destruct Y as [->|[->| ->]] end; match goal with Y : Processing _ _ _ _ |- _ => inversion Y; subst end.
    + match goal with Y : Gen304 _ _ _ _ _ |- _ => destruct Y as (Y & _); congruence end.
    + congruence.
    + match goal with Y : is_2xx _ = true |- _ => rewrite E in Y; discriminate Y end.
  - exfalso. match goal with Y : _ \/ _ |- _ => destruct Y as [->| ->] end; match goal with Y : Processing _ _ _ _ |- _ => inversion Y; subst end.
    + match goal with Y : Gen206 _ _ _ _ _ _ _ _ |- _ => destruct Y as (Y & _); congruence end.
    + match goal with Y : Gen416 _ _ _ _ |- _ => destruct Y as (Y & _); congruence end.
  - match goal with Y : RejectOk _ _ _ _ _ |- _ => destruct Y as ((_ & Z1 & _) & _) end. rewrite E in Z1. rewrite J. apply K. destruct Z1 as [Z1|Z1]; [exact Z1|discriminate Z1].
Qed.

(** *** What arrives *)
Definition Final (seen : list response) (r : resp) : Prop := exists f, final_of seen = Some f /\ to_resp f = r.
Lemma final_last ls w r : Final (ls ++ [w]) r -> to_resp w = r.
Proof. intros (f & F & E). pose proof (last_app ls w) as X. unfold final_of in F. rewrite X in F. injection F as <-. exact E. Qed.
Theorem asked_direct L lv c p rp s q q' ls s' r seen f : DirectVia A L lv c p rp s q q' ls s' r seen -> Final seen f ->
  q' = q /\ status f = status r /\ values s_www_auth f = values s_www_auth r.
Proof.
  intros D F. destruct (direct_exact A L _ _ _ _ _ _ _ _ _ _ _ D) as (-> & w & (_ & W1 & _ & W3 & _) & ->). apply final_last in F as <-.
  split; [reflexivity|]. split; [exact W1|]. apply W3; discriminate.
Qed.
(** Through a proxy, unless one of the two fields was named in Connection
    by its own sender. *)
Theorem asked_relay L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen f : RelayVia A L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen -> Final seen f ->
  (~ In s_authorization (conn_options (req_fields q)) -> field_values s_authorization (req_fields q3) = field_values s_authorization (req_fields q)) /\
  (status r = 401 -> status f = 401) /\ (~ In s_www_auth (conn_options (rfields r)) -> values s_www_auth f = values s_www_auth r).
Proof.
  intros R F. destruct (relay_exact A L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (_ & FQ & -> & w & (_ & W1 & _ & W3 & _) & FA).
  destruct (fwd_all_final _ _ _ _ _ _ _ FA) as (l & a & l' & a' & E1 & -> & FR & _). apply app_inj_tail in E1 as [_ <-]. apply final_last in F as <-.
  split; [exact (fq_auth _ _ _ _ FQ)|]. split.
  - intros S. cbn [to_resp status]. destruct (fr_status _ _ _ _ _ FR) as [X|(_ & X & _)]; congruence.
  - intros N. unfold values at 1. cbn [to_resp rfields]. rewrite (fr_untouched _ _ _ _ _ FR s_www_auth); [apply W3; discriminate|right; left; reflexivity|]. unfold conn_options in *. rewrite (W3 s_connection) by discriminate. exact N.
Qed.
End Rounds.

(** Two rounds with the origin server: it asks, the client answers what
    it saw, and the server reads credentials for one of its challenges.
    The method, the target and the content are those of the first request. *)
Theorem auth_direct {St : Type} (A : app St) g L L' lv lv' c p p' rp rp' w s q q0 ls s1 r seen f k0 k s2 q' q3 ls' s3 r' seen' :
  DirectVia A L lv c p rp s q q0 ls s1 r seen -> Final seen f -> Challenged lv at_origin g q0 r -> Answered lv' at_origin w f q q' k0 k ->
  DirectVia A L' lv c p' rp' s2 q' q3 ls' s3 r' seen' ->
  read_creds (field_values s_authorization (req_fields q3)) = Some k /\ wl_creds w k0 k /\ (exists l, Challenges true l (values s_www_auth r) /\ In k0 l) /\
  req_method q3 = req_method q0 /\ req_target q3 = req_target q0 /\ req_body q3 = req_body q0.
Proof.
  intros D F C An D'. destruct (asked_direct A _ _ _ _ _ _ _ _ _ _ _ _ _ D F) as (-> & _ & V). destruct (direct_exact A L' _ _ _ _ _ _ _ _ _ _ _ D') as (-> & _).
  split; [exact (answer_read _ _ _ _ _ _ _ _ An)|]. destruct An as [t S (I & _) H1 H2 _ (D1 & D2 & D3 & _) _]. split; [exact H1|]. split; [|auto].
  destruct (cd_field _ _ _ _ _ C) as (l & CL & _). exists l. split; [exact CL|]. pose proof (challenges_read true l _ CL) as E. cbn [at_origin pl_asks] in I, E. rewrite V, E in I. exact I.
Qed.
(** The same through a proxy, which touches neither field. *)
Theorem auth_relay {St : Type} (A : app St) g L L' lv lv' c px p1 p2 p3 p4 rp1 rp2 rp3 rp4 w s q a1 a2 a3 ls s1 r seen f k0 k s2 q' b1 b2 b3 ls' s3 r' seen' :
  RelayVia A L lv c px p1 p2 rp1 rp2 s q a1 a2 a3 ls s1 r seen -> Final seen f -> Challenged lv at_origin g a3 r -> Answered lv' at_origin w f q q' k0 k ->
  RelayVia A L' lv c px p3 p4 rp3 rp4 s2 q' b1 b2 b3 ls' s3 r' seen' ->
  ~ In s_www_auth (conn_options (rfields r)) -> ~ In s_authorization (conn_options (req_fields q)) ->
  read_creds (field_values s_authorization (req_fields b3)) = Some k /\ wl_creds w k0 k /\ exists l, Challenges true l (values s_www_auth r) /\ In k0 l.
Proof.
  intros D F C An D' N N'. destruct (asked_relay A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D F) as (_ & _ & V). specialize (V N). pose proof (answer_read _ _ _ _ _ _ _ _ An) as R.
  destruct An as [t S (I & _) H1 H2 _ (_ & _ & _ & DF) _]. split; [|split; [exact H1|]].
  - destruct (relay_exact A L' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D') as (_ & FQ & -> & _). rewrite (fq_auth _ _ _ _ FQ); [exact R|].
    unfold conn_options in *. rewrite DF; [exact N'|]. intros [X|[]]; discriminate X.
  - destruct (cd_field _ _ _ _ _ C) as (l & CL & _). exists l. split; [exact CL|]. pose proof (challenges_read true l _ CL) as E. cbn [at_origin pl_asks] in I, E. rewrite V, E in I. exact I.
Qed.

(** *** It happens

    A server that wants the scheme "basic" for everything, in front of the
    application of [HFMethod.toy]; a client that knows a password. *)
Definition ask_c : chal := mkChal (B "Basic") (IParams [(B "realm", B "a, b")]).
Definition key_c : chal := mkChal (B "Basic") (I68 (B "dTpw")).
Definition door : guard := mkGuard
  (fun q => match field_values s_authorization (req_fields q) with [] => Omitted
            | vs => match read_creds vs with Some (mkChal s (I68 t)) => if bytes_eqb (lower s) (B "basic") && bytes_eqb t (B "dTpw") then Accepted else Invalid | _ => Invalid end end)
  (fun _ c => scheme c = B "basic").
Definition keys : wallet := mkWallet (fun s => bytes_eqb s (B "basic")) (fun _ => 1) (fun c k => scheme c = B "basic" /\ k = key_c).
Lemma ask_ok : chal_ok ask_c.
Proof.
  split; [apply matchb_spec; vm_compute; reflexivity|]. split; [|constructor; [intros []|constructor]]. constructor; [|constructor]. split; [apply matchb_spec; vm_compute; reflexivity|].
  apply Forall_forall. intros b I. apply matchb_spec. cbn in I. repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]). destruct I.
Qed.
Lemma key_ok : chal_ok key_c.
Proof. split; apply matchb_spec; vm_compute; reflexivity. Qed.
(** The first round, for any application and any guard. *)
Lemma refusal_wire l m : l <> [] -> Forall chal_ok l -> Wire (refusal 401 l m).
Proof.
  intros N F. unfold refusal. cbn [Nat.eqb]. split; [|split; [vm_compute; reflexivity|split; [|discriminate]]]; cbn [rfields].
  - cbn [forallb]. rewrite andb_true_r. apply fit_field; [vm_compute; reflexivity|exact (fit_chals l N F)].
  - intros n I. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
Theorem first_round {St : Type} (A : app St) g L c p rp s s' q l : ClientReq Should c q -> AppOk A -> l <> [] -> Forall chal_ok l -> (exists x, In x l /\ gd_fits g q x) -> a_side A (bare q) s s' ->
  gd_judge g (checked (bare q)) = gd_judge g q -> Lacks (gd_judge g q) ->
  exists r seen f, DirectVia (guarded A g) (with_pre 401 L) Should c p rp s q q [] s' r seen /\ Final seen f /\ Challenged Should at_origin g q r /\
    status f = 401 /\ read_challenges (values s_www_auth f) = l.
Proof.
  intros C K N F FT SD J V. destruct (guard_answers A g L s s' q 401 l (ok_server A K) N F FT SD J (or_introl (conj eq_refl V))) as [X CH]. set (r := refusal 401 l (req_method q)) in *.
  pose proof (reads_self p q (client_ok_ser _ (proj1 C))) as R. assert (SM : req_sim q q) by (repeat split; apply fs_sim_refl).
  assert (SO : server_ok q ([] ++ [write (req_method q) r]) = true).
  { apply single_ok; [|cbn; lia]. apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ X)|cbn; lia|exact (exchange_required _ _ _ _ _ _ _ X)|exact (wire_sendable q r (refusal_wire l _ N F))]. }
  destruct (server_seen rp q q _ SM SO) as (seen & VS & _). exists r, seen, (to_resp (write (req_method q) r)).
  assert (D : DirectVia (guarded A g) (with_pre 401 L) Should c p rp s q q [] s' r seen) by (eapply D_trip; eauto using write_writes).
  split; [exact D|]. destruct (direct_exact _ _ _ _ _ _ _ _ _ _ _ _ _ D) as (_ & w & _ & E). pose proof (sees_exact _ _ _ _ _ SM SO VS) as E'. rewrite E' in E |- *.
  split; [exists (write (req_method q) r); split; reflexivity|]. split; [exact CH|]. split; [reflexivity|].
  unfold values. cbn [to_resp rfields]. rewrite write_others by discriminate. change (field_values s_www_auth (rfields r)) with (values s_www_auth r). unfold r. rewrite refusal_values. exact (proj2 (proj2 (challenges_written l F))).
Qed.
Definition door_q : request := mkRequest s_GET [x2f] (1, 1) [(s_Host, [x68])] [] [].
Definition door_c : client := mkClient true (fun _ _ => false) (fun _ => false).
Lemma door_q_ok : ClientReq Should door_c door_q.
Proof. split; [vm_compute; reflexivity|]. split; [intros _ _ X; destruct (X eq_refl)|]. split; [discriminate|]. split; [discriminate|]. left. reflexivity. Qed.
Theorem door_guard : GuardOk door.
Proof. constructor; [intros q; unfold checked; replace (field_values s_authorization (req_fields q)) with (field_values s_authorization (req_fields (bare q))) by (apply bare_keeps; intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I); destruct (is_m s_HEAD_c (bare q)); cbn [door gd_judge as_get req_fields]; rewrite ?bare_keeps by (intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I); reflexivity|intros q V; exists [ask_c], ask_c; split; [constructor; [exact ask_ok|constructor]|split; [left; reflexivity|reflexivity]]]. Qed.
(** Without [Challenged], the guarded application may let a request in. *)
Theorem guard_not_enforced L : exists s' r, Exchange (guarded toy door) (with_pre 200 L) Should toy_s door_q s' r /\ Lacks (gd_judge door door_q) /\ status r <> 401 /\ ~ AuthExchange toy door (with_pre 200 L) Should toy_s door_q s' r.
Proof.
  assert (V : Lacks (gd_judge door door_q)) by (left; reflexivity).
  destruct (exchange_nonempty toy (with_pre 200 L) toy_s door_q toy_ok ltac:(intros H; discriminate H) toy_side) as (s' & r & X).
  assert (N : status r <> 401).
  { intros E. set (o := mkGuard (fun _ => Open) (fun _ _ => True)). pose proof (only_unauthenticated toy o (with_pre 200 L) Should toy_s door_q s' r ltac:(intros s0 q0 [H|[H _]]; discriminate H) eq_refl (guard_open toy o _ _ _ _ _ _ X) E) as K.
    cbn in K. repeat (destruct K as [K|K]; [discriminate K|]). exact K. }
  exists s', r. split; [exact (guard_open toy door _ _ _ _ _ _ X)|]. split; [exact V|]. split; [exact N|]. intros A. exact (N (proj1 (auth_refused toy door _ _ _ _ _ A V))).
Qed.
Theorem door_opens L p rp p' rp' : exists s1 r seen f q' n ls s3 r' seen',
  DirectVia (guarded toy door) (with_pre 401 L) Should door_c p rp toy_s door_q door_q [] s1 r seen /\ Final seen f /\ Challenged Should at_origin door door_q r /\
  Answered Should at_origin keys f door_q q' ask_c key_c /\
  DirectVia (guarded toy door) (with_pre n L) Should door_c p' rp' s1 q' q' ls s3 r' seen' /\ gd_judge door q' = Accepted /\ status r' <> 401.
Proof.
  destruct (toy_side (bare door_q) toy_s) as (s1 & SD).
  destruct (first_round toy door L door_c p rp toy_s s1 door_q [ask_c] door_q_ok toy_ok ltac:(discriminate) (Forall_cons _ ask_ok (Forall_nil _)) (ex_intro _ ask_c (conj (or_introl eq_refl) eq_refl)) SD eq_refl (or_introl eq_refl))
    as (r & seen & f & D & F & C & S & RC).
  assert (AN : exists c k, chal_ok k /\ Answered Should at_origin keys f door_q (with_field (field_of at_origin) (chal_text [k]) door_q) c k).
  { apply answer_exists; [left; reflexivity|exact S|cbn [at_origin pl_asks]; rewrite RC; exists ask_c; split; [left; reflexivity|reflexivity]|]. intros c E. apply bytes_eqb_eq in E. exists key_c. split; [split; [exact E|reflexivity]|]. split; [symmetry; exact E|exact key_ok]. }
  destruct AN as (c & k & K & AN). assert (EK : k = key_c /\ c = ask_c). { destruct AN as [t _ (I & _) (_ & H) _ _ _ _]. split; [exact H|]. cbn [at_origin pl_asks] in I. rewrite RC in I. destruct I as [I|[]]. symmetry. exact I. }
  destruct EK as [-> ->]. set (q' := with_field (field_of at_origin) (chal_text [key_c]) door_q) in *.
  assert (CQ : ClientReq Should door_c q') by (apply answer_sendable; [left; reflexivity|exact K|exact door_q_ok|discriminate]).
  destruct (checked_direct_nonempty (guarded toy door) L door_c p' rp' s1 q' CQ (guarded_ok toy door toy_ok)) as (q2 & n & s3 & r' & seen' & _ & ls & D').
  { cbn in SD. subst s1. apply guarded_wire. destruct toy_wire. constructor; assumption. }
  { exact toy_side. }
  destruct (direct_exact _ _ _ _ _ _ _ _ _ _ _ _ _ D') as (-> & _). assert (J : gd_judge door q' = Accepted) by (vm_compute; reflexivity).
  exists s1, r, seen, f, q', n, ls, s3, r', seen'. do 5 (split; [assumption|]). split; [exact J|]. intros E.
  destruct D' as [w _ _ _ X _ _ _]. assert (L' : Lacks (gd_judge door q')).
  { apply (only_unauthenticated toy door (with_pre n L) Should s1 q' s3 r'); [|vm_compute; reflexivity|exact X|exact E]. intros s0 q0 [H|[H _]]; discriminate H. }
  rewrite J in L'. destruct L' as [H|[H|[H|[]]]]; discriminate H.
Qed.
