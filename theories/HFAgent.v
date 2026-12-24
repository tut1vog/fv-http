(** * HF-I-D, the user agent acts on a response (HF37, HF38)

    [Redirects lv ag d u q st v u' q']: having asked for the URI [u] with
    [q] and received the status [st] with the Location [v], RFC 9110 §15.4
    lets the user agent [ag] go on to [u'] with [q'].  [HFStatus.Follows]
    left the target a parameter; it is now that of [HFUri.redirect_to]
    ([redirects_follow]).  [redirect_req] is one way of doing it.

    [Walk]: a sequence of redirects under a policy, and what it is for a
    policy to intervene in a loop.

    [Recovers]: the request the definition of an error code lets a client
    send again (§15.5); [ReactOk] adds when it should and when the enclosed
    representation should be shown, and [Explains] what it should say. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy
  ClientReq SenderRules HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFUri HFProxy.
Import ListNotations.

(** ** HF37: automatic redirection *)

(** The user agent: which fields it makes itself, and what it knows. *)
Record agent := mkAgent {
  ag_auto : bytes -> bool;                    (* fields it generates: Referer, Cookie, cache validators, ... *)
  ag_fresh : uref -> bytes -> list field;     (* their values for a new URI and method *)
  ag_drops : bytes -> bool;                   (* fields given by the user that it removes for security, §15.4 item 2 *)
  ag_get : bool;                              (* it changes POST to GET on 301 and 302 *)
  ag_confirms : request -> bool               (* the user has agreed to redirect this unsafe request *)
}.

(** The request-target and Host for a URI.  Only http and https are
    requested with HTTP; userinfo is not sent (§4.2.4). *)
Definition http_uri (u : uref) : option (bytes * bytes) :=
  match u_sch u, u_auth u with
  | Some s, Some a => if mem (lower s) [Grammar.s_http; Grammar.s_https] then Some (s, after_at a []) else None
  | _, _ => None
  end.
Definition request_for (d : dest) (m : bytes) (u : uref) : option bytes :=
  match http_uri u with Some (s, a) => Some (request_target d false m s a (u_path u) (u_qry u)) | None => None end.

(** The method changed to GET or HEAD: what described the content goes
    with it. *)
Definition changed (m m' : bytes) : bool := negb (bytes_eqb m m').
Definition gone (m m' n : bytes) : bool := changed m m' && mem n content_fields.

Record Redirects (lv : level) (ag : agent) (d : dest) (u : uref) (q : request) (st : nat) (v : bytes) (u' : uref) (q' : request) : Prop := mkRd {
  rd_status : 300 <= st < 400 /\ st <> 304;
  rd_location : matchb uri_reference v = true;        (* recovering from another value is allowed, not defined, §10.2.2 *)
  rd_uri : u' = redirect_to u (parse_ref v);
  rd_target : request_for d (req_method q') u' = Some (req_target q');
  rd_host : forall s a, http_uri u' = Some (s, a) -> field_values s_host (req_fields q') = [a];
  rd_method : MethodFollows st (req_method q) (req_method q');
  rd_care : is_safe (req_method q') = true \/ ag_confirms ag q = true;
  rd_body : req_method q' = req_method q -> req_body q' = req_body q;
  rd_no_body : lv = Should -> req_method q' <> req_method q -> req_body q' = [];
  rd_content : lv = Should -> forall n, gone (req_method q) (req_method q') n = true -> field_values n (req_fields q') = [];
  rd_auto : lv = Should -> forall n, n <> s_host -> ag_auto ag n = true -> gone (req_method q) (req_method q') n = false ->
    field_values n (req_fields q') = field_values n (ag_fresh ag u' (req_method q'));
  rd_rest : lv = Should -> forall n, n <> s_host -> ag_auto ag n = false -> gone (req_method q) (req_method q') n = false ->
    field_values n (req_fields q') = if ag_drops ag n then [] else field_values n (req_fields q)
}.

Theorem redirects_obeys a b ag d u q st v u' q' : obeys a b -> Redirects a ag d u q st v u' q' -> Redirects b ag d u q st v u' q'.
Proof. intros O []. destruct (obeys_facts a b O) as (_ & _ & F). constructor; auto. Qed.

(** It is a redirect in the sense of HF-I-B, with the target defined. *)
Theorem redirects_follow lv ag d u q st v u' q' : Redirects lv ag d u q st v u' q' ->
  Follows lv st (fun _ v => request_for d (req_method q') (redirect_to u (parse_ref v))) q v q'.
Proof.
  intros []. subst u'. split; [tauto|]. split; [tauto|]. split; [exact rd_target0|]. split; [exact rd_method0|]. split; [exact rd_body0|].
  intros E N. split; [auto|]. intros n I. apply rd_content0; [exact E|]. unfold gone, changed. apply mem_In in I. rewrite I, andb_true_r.
  apply negb_true_iff, not_true_iff_false. intros X. apply bytes_eqb_eq in X. congruence.
Qed.

(** An unsafe request is repeated elsewhere only if the user agreed; one
    turned into a retrieval needs no agreement. *)
Theorem unsafe_redirect lv ag d u q st v u' q' : Redirects lv ag d u q st v u' q' -> is_safe (req_method q) = false ->
  ag_confirms ag q = true \/ is_safe (req_method q') = true.
Proof. intros [] _. tauto. Qed.
Theorem see_other_retrieves lv ag d u q v u' q' : Redirects lv ag d u q 303 v u' q' ->
  req_method q' = s_GET \/ req_method q' = s_HEAD_c.
Proof. intros []. destruct rd_method0 as [X _]. exact X. Qed.

(** *** One user agent *)
Definition next_method (ag : agent) (st : nat) (m : bytes) : bytes :=
  if st =? 303 then if bytes_eqb m s_HEAD_c then s_HEAD_c else s_GET
  else if ((st =? 301) || (st =? 302)) && bytes_eqb m s_POST_h && ag_get ag then s_GET else m.

Definition stays (ag : agent) (m m' : bytes) (n : bytes) : bool :=
  negb (bytes_eqb n s_host) && negb (gone m m' n) && negb (ag_auto ag n) && negb (ag_drops ag n).
Definition renewed (ag : agent) (m m' : bytes) (n : bytes) : bool :=
  negb (bytes_eqb n s_host) && negb (gone m m' n) && ag_auto ag n.
Definition pick (P : bytes -> bool) (fs : list field) : list field := filter (fun f => P (lower (fst f))) fs.

Definition redirect_req (ag : agent) (d : dest) (u : uref) (q : request) (st : nat) (v : bytes) : option (uref * request) :=
  let u' := redirect_to u (parse_ref v) in
  let m := req_method q in let m' := next_method ag st m in
  if (300 <=? st) && (st <? 400) && negb (st =? 304) && matchb uri_reference v && (is_safe m' || ag_confirms ag q) then
    match http_uri u', request_for d m' u' with
    | Some (_, a), Some t =>
        Some (u', mkRequest m' t (1, 1)
          ((s_host, a) :: pick (stays ag m m') (req_fields q) ++ pick (renewed ag m m') (ag_fresh ag u' m'))
          (if changed m m' then [] else req_body q) [])
    | _, _ => None
    end
  else None.

Lemma pick_values P n fs : field_values n (pick P fs) = if P n then field_values n fs else [].
Proof.
  unfold field_values, pick. induction fs as [|[k v] fs IH]; [destruct (P n); reflexivity|]. cbn [filter fst].
  destruct (bytes_eqb (lower k) n) eqn:E.
  - apply bytes_eqb_eq in E. subst n. destruct (P (lower k)); [|exact IH].
    cbn [filter fst]. rewrite eqb_refl_b. cbn [map]. rewrite IH. reflexivity.
  - destruct (P (lower k)); [cbn [filter fst]; rewrite E|]; exact IH.
Qed.

Theorem redirect_req_ok ag d u q st v u' q' : redirect_req ag d u q st v = Some (u', q') -> Redirects Should ag d u q st v u' q'.
Proof.
  unfold redirect_req. cbv zeta. set (m := req_method q). set (m' := next_method ag st m).
  destruct (_ && (is_safe m' || ag_confirms ag q)) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as [[[[G1 G2] G3] G4] G5].
  apply Nat.leb_le in G1. apply Nat.ltb_lt in G2. apply negb_true_iff, Nat.eqb_neq in G3.
  destruct (http_uri _) as [[s a]|] eqn:H; [|discriminate]. destruct (request_for d m' _) as [t|] eqn:T; [|discriminate].
  intros X. injection X as <- <-.
  assert (FV : forall n, field_values n ((s_host, a) :: pick (stays ag m m') (req_fields q) ++ pick (renewed ag m m') (ag_fresh ag (redirect_to u (parse_ref v)) m')) =
    (if bytes_eqb s_host n then [a] else []) ++ (if stays ag m m' n then field_values n (req_fields q) else []) ++
    (if renewed ag m m' n then field_values n (ag_fresh ag (redirect_to u (parse_ref v)) m') else [])).
  { intros n. change ((s_host, a) :: ?l) with ([(s_host, a)] ++ l). rewrite !H1Ser.field_values_app, !pick_values, fv_one. reflexivity. }
  constructor; cbn [req_method req_target req_fields req_body]; fold m; fold m'.
  - auto.
  - exact G4.
  - reflexivity.
  - exact T.
  - intros s0 a0 E. rewrite H in E. injection E as <- <-. rewrite FV. unfold stays, renewed. rewrite eqb_refl_b. reflexivity.
  - unfold MethodFollows, m', next_method. destruct (Nat.eqb_spec st 303).
    + destruct (bytes_eqb m s_HEAD_c) eqn:E; [split; auto|]. split; [auto|]. intros X. apply bytes_eqb_eq in X. congruence.
    + destruct (_ && _) eqn:E; [|left; reflexivity]. right. rewrite !andb_true_iff in E. destruct E as [[E1 E2] _].
      apply bytes_eqb_eq in E2. split; [|auto]. apply orb_true_iff in E1 as [E1|E1]; apply Nat.eqb_eq in E1; auto.
  - apply orb_true_iff in G5. exact G5.
  - intros E. unfold changed. rewrite E, eqb_refl_b. reflexivity.
  - intros _ N. unfold changed. rewrite (eqb_neq m m') by congruence. reflexivity.
  - intros _ n E. rewrite FV. unfold stays, renewed. rewrite E, !andb_false_r. cbn [andb].
    replace (bytes_eqb s_host n) with false; [reflexivity|]. symmetry. apply not_true_iff_false. intros X. apply bytes_eqb_eq in X. subst n.
    unfold gone in E. apply andb_true_iff in E as [_ E]. discriminate E.
  - intros _ n N A E. rewrite FV. unfold stays, renewed. rewrite A, E, (eqb_neq n s_host N), (eqb_neq s_host n (not_eq_sym N)). reflexivity.
  - intros _ n N A E. rewrite FV. unfold stays, renewed. rewrite A, E, (eqb_neq n s_host N), (eqb_neq s_host n (not_eq_sym N)).
    cbn [negb andb List.app]. rewrite app_nil_r. destruct (ag_drops ag n); reflexivity.
Qed.

(** §15.4.1, §15.5.7: from a list in the content of a 300 or 406 the user
    agent may choose by itself, if it understands the media type; it then
    goes on as if Location had named the choice.  What the list looks
    like, RFC 9110 leaves open: [choices] reads it. *)
Definition MayChoose (choices : resp -> list bytes) (lv : level) ag d u q (r : resp) u' q' : Prop :=
  (status r = 300 \/ status r = 406) /\ exists v, In v (choices r) /\ Redirects lv ag d u q 300 v u' q'.

(** ** Loops (§15.4)

    A step is told by its method and URI.  A policy looks at the steps
    made and says whether to make the next one automatically. *)
Definition policy := list bytes -> bytes -> bool.
Inductive Walk (go : policy) : list bytes -> Prop :=
| Wk_first k : Walk go [k]
| Wk_next k l : Walk go l -> go l k = true -> Walk go (k :: l).

(** §15.4 SHOULD: whatever finite set of steps the servers send it round
    in, it stops, and hands over to the user. *)
Definition Intervenes (go : policy) : Prop := forall loop, exists n, forall l, Walk go l -> incl l loop -> length l <= n.

(** Never to the same place twice; or never more than [n] times. *)
Definition by_visited : policy := fun l k => negb (mem k l).
Definition by_limit (n : nat) : policy := fun l _ => length l <=? n.

Lemma walk_nodup l : Walk by_visited l -> NoDup l.
Proof.
  induction 1 as [k|k l _ IH G]; [constructor; [intros []|constructor]|]. constructor; [|exact IH].
  intros I. apply mem_In in I. unfold by_visited in G. rewrite I in G. discriminate G.
Qed.
Theorem visited_intervenes : Intervenes by_visited.
Proof. intros loop. exists (length loop). intros l W I. exact (NoDup_incl_length (walk_nodup l W) I). Qed.
Theorem limit_intervenes n : Intervenes (by_limit n).
Proof.
  intros loop. exists (S n). intros l W _. induction W as [|k l _ _ G]; cbn [length]; [lia|]. apply Nat.leb_le in G. lia.
Qed.
(** Following blindly does not intervene. *)
Theorem always_loops : ~ Intervenes (fun _ _ => true).
Proof.
  intros H. destruct (H [[]]) as (n & N).
  assert (W : forall k, Walk (fun _ _ => true) (repeat [] (S k))).
  { induction k as [|k IH]; [apply Wk_first|]. apply (Wk_next _ [] (repeat [] (S k)) IH eq_refl). }
  specialize (N _ (W n)). rewrite repeat_length in N. enough (S n <= n) by lia. apply N.
  intros x I. apply repeat_spec in I. subst. left. reflexivity.
Qed.
(** Stopping at the first repetition loses no redirect that leads on. *)
Theorem visited_complete l : l <> [] -> NoDup l -> Walk by_visited l.
Proof.
  induction l as [|k l IH]; [congruence|]. intros _ N. inversion N as [|? ? I N']; subst. destruct l as [|k2 l]; [apply Wk_first|].
  apply Wk_next; [apply IH; [discriminate|exact N']|]. unfold by_visited. apply negb_true_iff, not_true_iff_false. intros M. apply mem_In in M. exact (I M).
Qed.

(** ** HF38: error responses *)

(** *** What the representation says (§15.5, §15.6) *)

(** The situation, and whether it is a permanent condition. *)
Record explanation := mkExp { ex_situation : situation; ex_permanent : bool }.

(** [reads] is how the reader understands the content, by its media type;
    [passing]: the cause will pass, which the server knows. *)
Definition Explains (reads : resp -> option explanation) (lv : level) (passing : bool) (q : request) (r : resp) : Prop :=
  lv = Should -> 400 <= status r < 600 -> req_method q <> s_HEAD_c ->
  reads r = Some (mkExp (situation_of (status r)) (negb passing)).

(** It is content, so [HFStatus.Explained] is the part of it that does not
    depend on the format. *)
Theorem explains_explained reads lv b q r : (forall x, reads x <> None -> rbody x <> []) -> 400 <= status r < 600 ->
  Explains reads lv b q r -> Explained lv q r.
Proof. intros F S H L N. apply F. rewrite (H L S N). discriminate. Qed.

(** A format there is: one octet, for the status the reader sees anyway. *)
Definition exp_body (passing : bool) : bytes := if passing then [x74] else [x70].
Definition exp_reads (r : resp) : option explanation :=
  match rbody r with
  | [b] => if byte_eqb b x74 then Some (mkExp (situation_of (status r)) false)
           else if byte_eqb b x70 then Some (mkExp (situation_of (status r)) true) else None
  | _ => None
  end.
Theorem explains_nonempty lv b q st fs : Explains exp_reads lv b q (mkResp st fs (exp_body b)).
Proof. intros _ _ _. destruct b; reflexivity. Qed.

(** Five codes have more to say.  The server knows it; [reads] is again
    how the content is understood.  §9.3.3: what became of the request and
    where the new resources are; §15.5.7, §15.5.10, §15.6.6 likewise. *)
Inductive told :=
| T_created (uris : list bytes)                      (* 201 *)
| T_choices (reps : list (bytes * bytes))            (* 406: characteristics and identifier of each *)
| T_conflict (source : bytes)                        (* 409 *)
| T_unsuitable (why : bytes)                         (* 409, 415 to PUT, §9.3.4 *)
| T_versions (why : bytes) (vs : list (nat * nat)).  (* 505 *)
Definition Owes (q : request) (st : nat) (t : told) : Prop :=
  match t with
  | T_created us => st = 201 /\ req_method q = s_POST_h /\ us <> []
  | T_choices _ => st = 406
  | T_conflict _ => st = 409
  | T_unsuitable _ => (st = 409 \/ st = 415) /\ req_method q = s_PUT_h
  | T_versions _ _ => st = 505
  end.
Definition Tells (reads : resp -> list told) (lv : level) (truth : list told) (q : request) (r : resp) : Prop :=
  lv = Should -> req_method q <> s_HEAD_c -> forall t, In t truth -> Owes q (status r) t -> In t (reads r).

(** An empty content tells nothing, so where something is owed there is
    content; which format says it is the application's choice. *)
Theorem tells_content reads truth q r t : (forall x, reads x <> [] -> rbody x <> []) -> Tells reads Should truth q r ->
  req_method q <> s_HEAD_c -> In t truth -> Owes q (status r) t -> rbody r <> [].
Proof. intros F T M I O. apply F. intros E. pose proof (T eq_refl M t I O) as X. rewrite E in X. destruct X. Qed.

(** *** What a client may send again *)

(** The facts it knows about its attempts. *)
Record attempts := mkAtt {
  at_auth : bool;          (* it has tried to authenticate already *)
  at_same : bool;          (* the challenge is that of the response before *)
  at_transit : bool;       (* the request is still outstanding *)
  at_fresh : bool;         (* it goes over a different connection *)
  at_waited : bool         (* the time in Retry-After has passed *)
}.

(** [q'] is [q] with other values for the fields [ns] only. *)
Definition Differs (ns : list bytes) (q q' : request) : Prop :=
  req_method q' = req_method q /\ req_target q' = req_target q /\ req_body q' = req_body q /\
  forall n, ~ In n ns -> field_values n (req_fields q') = field_values n (req_fields q).

Inductive Recovers (lv : level) (k : attempts) (q : request) (r : resp) (q' : request) : Prop :=
| Rc_401 : status r = 401 -> Differs [s_authorization] q q' -> field_values s_authorization (req_fields q') <> [] -> Recovers lv k q r q'
| Rc_403 : status r = 403 -> Differs [s_authorization] q q' ->
    (lv = Should -> field_values s_authorization (req_fields q') <> field_values s_authorization (req_fields q)) -> Recovers lv k q r q'
| Rc_407 : status r = 407 -> Differs [s_proxy_authorization] q q' -> field_values s_proxy_authorization (req_fields q') <> [] ->
    Recovers lv k q r q'
| Rc_408 : status r = 408 -> at_transit k = true -> q' = q -> Recovers lv k q r q'
| Rc_411 : status r = 411 -> Differs [s_content_length; s_transfer_encoding] q q' ->
    field_values s_content_length (req_fields q') = [dec (length (req_body q))] -> field_values s_transfer_encoding (req_fields q') = [] ->
    Recovers lv k q r q'
| Rc_413 : status r = 413 -> values s_retry_after r <> [] -> at_waited k = true -> q' = q -> Recovers lv k q r q'
| Rc_417 : status r = 417 -> mem s_100_continue (elems_lower s_expect (req_fields q)) = true -> Differs [s_expect] q q' ->
    mem s_100_continue (elems_lower s_expect (req_fields q')) = false -> Recovers lv k q r q'
| Rc_421 : status r = 421 -> at_fresh k = true -> q' = q -> Recovers lv k q r q'.

(** It is the same request in all that says what is asked. *)
Theorem recovers_same_ask lv k q r q' : Recovers lv k q r q' ->
  req_method q' = req_method q /\ req_target q' = req_target q /\ req_body q' = req_body q.
Proof. intros H. destruct H; subst; auto; match goal with X : Differs _ _ _ |- _ => destruct X as (A & B & C & _); auto end. Qed.

(** §15.5.4: refused credentials are not sent again automatically. *)
Theorem forbidden_not_again k q r q' : status r = 403 -> Recovers Should k q r q' ->
  field_values s_authorization (req_fields q') <> field_values s_authorization (req_fields q).
Proof. intros S H. destruct H; try congruence. auto. Qed.

(** §15.5.20: a 421 may be retried whatever the method. *)
Theorem misdirected_any lv k q r : status r = 421 -> at_fresh k = true -> Recovers lv k q r q.
Proof. intros. apply Rc_421; auto. Qed.

(** §15.5.8: only a proxy sends 407, and what changes concerns it only. *)
Theorem proxy_auth_keeps lv k q r q' n : status r = 407 -> Recovers lv k q r q' -> n <> s_proxy_authorization ->
  field_values n (req_fields q') = field_values n (req_fields q).
Proof. intros S H N. destruct H; try congruence. match goal with X : Differs _ _ _ |- _ => apply X end. intros [E|[]]. congruence. Qed.

(** §10.1.1 SHOULD: after a 417 to a request with 100-continue the client
    repeats it without the expectation.  [drop_expect] is how; the other
    recoveries are only allowed. *)
Definition drop_expect (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (filter (not_named s_expect) (req_fields q)) (req_body q) (req_trailers q).
Theorem retry_417 lv k q r : status r = 417 -> expects q = true -> Recovers lv k q r (drop_expect q) /\ expects (drop_expect q) = false.
Proof.
  intros S E. assert (X : expects (drop_expect q) = false).
  { unfold expects, drop_expect, elems_lower. cbn [req_fields]. rewrite not_named_gone. reflexivity. }
  split; [|exact X]. apply Rc_417; auto. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros n N. cbn [drop_expect req_fields]. unfold field_values, not_named. induction (req_fields q) as [|f l IH]; [reflexivity|]. cbn [filter].
  destruct (bytes_eqb (lower (fst f)) s_expect) eqn:Y; cbn [negb].
  - apply bytes_eqb_eq in Y. rewrite Y. replace (bytes_eqb s_expect n) with false; [exact IH|].
    symmetry. apply not_true_iff_false. intros Z. apply bytes_eqb_eq in Z. apply N. left. exact Z.
  - cbn [filter]. destruct (bytes_eqb (lower (fst f)) n); cbn [map]; rewrite IH; reflexivity.
Qed.

(** *** Shown to the user *)

(** [Later]: held back while the client goes on by itself. *)
Inductive showing := Shown | Later | NotShown.
Record reaction := mkReact { ra_shown : showing; ra_next : option request }.

(** The same challenge again after an attempt to authenticate, §15.5.2. *)
Definition challenged_again (k : attempts) (r : resp) : Prop := status r = 401 /\ at_same k = true /\ at_auth k = true.

(** §15.5, §15.6: the user agent SHOULD display any included
    representation.  Going on by itself does not lift that; [defer] says
    that this client's policy is to hold the representation back while it
    does, which is a reading of its own (HF-Q17), never for a repeated
    challenge, and never when it does not go on. *)
Definition ReactOk (lv : level) (defer : bool) (k : attempts) (q : request) (r : resp) (a : reaction) : Prop :=
  (forall q', ra_next a = Some q' -> Recovers lv k q r q') /\
  (lv = Should -> status r = 417 -> expects q = true -> ra_next a <> None) /\
  (lv = Should -> 400 <= status r < 600 -> rbody r <> [] ->
     ra_shown a = Shown \/ (defer = true /\ ra_next a <> None /\ ~ challenged_again k r /\ ra_shown a = Later)).

Theorem react_nonempty lv defer k q r : exists a, ra_shown a = Shown /\ ReactOk lv defer k q r a.
Proof.
  destruct (Nat.eq_dec (status r) 417) as [S|S].
  - destruct (expects q) eqn:E.
    + exists (mkReact Shown (Some (drop_expect q))). split; [reflexivity|]. split; [|split; [discriminate|auto]].
      intros q' X. injection X as <-. exact (proj1 (retry_417 lv k q r S E)).
    + exists (mkReact Shown None). split; [reflexivity|]. split; [discriminate|]. split; [congruence|auto].
  - exists (mkReact Shown None). split; [reflexivity|]. split; [discriminate|]. split; [congruence|auto].
Qed.

(** What the client does after each response, to the end: the request it
    says it goes on with is the one it sends.  [seen]: the answers with
    what became of them, latest first. *)
Inductive Episode (lv : level) (defer : bool) : request -> list (resp * showing) -> Prop :=
| Ep_first q r a k : ReactOk lv defer k q r a -> ra_next a = None -> Episode lv defer q [(r, ra_shown a)]
| Ep_next q r a k q' seen : ReactOk lv defer k q r a -> ra_next a = Some q' -> Episode lv defer q' seen ->
    Episode lv defer q (seen ++ [(r, ra_shown a)]).

(** Whatever was held back, if it ends with an error that explains itself
    the user sees that explanation. *)
Theorem episode_shown defer q seen : Episode Should defer q seen ->
  exists r sh rest, seen = (r, sh) :: rest /\ (400 <= status r < 600 -> rbody r <> [] -> sh = Shown).
Proof.
  induction 1 as [q r a k (_ & _ & H) N|q r a k q' seen _ _ _ (r0 & sh & rest & -> & H)].
  - exists r, (ra_shown a), []. split; [reflexivity|]. intros S B. destruct (H eq_refl S B) as [X|(_ & X & _)]; [exact X|congruence].
  - exists r0, sh, (rest ++ [(r, ra_shown a)]). split; [reflexivity|exact H].
Qed.

(** A client that does not defer shows every one of them. *)
Theorem episode_all_shown q seen : Episode Should false q seen ->
  Forall (fun x => 400 <= status (fst x) < 600 -> rbody (fst x) <> [] -> snd x = Shown) seen.
Proof.
  assert (R : forall k q r a, ReactOk Should false k q r a -> 400 <= status r < 600 -> rbody r <> [] -> ra_shown a = Shown).
  { intros k q0 r a (_ & _ & H) S B. destruct (H eq_refl S B) as [X|(X & _)]; [exact X|discriminate X]. }
  induction 1 as [q r a k H _|q r a k q' seen H _ _ IH]; [|apply Forall_app; split; [exact IH|]]; (constructor; [exact (R k q r a H)|constructor]).
Qed.

(** After a 417 to an expectation the next request is sent, asks for the
    same, and no longer expects; so a second 417 obliges to nothing. *)
Theorem episode_417 defer k q r a : ReactOk Should defer k q r a -> status r = 417 -> expects q = true ->
  exists q', ra_next a = Some q' /\ expects q' = false /\ req_method q' = req_method q /\ req_target q' = req_target q /\ req_body q' = req_body q.
Proof.
  intros (H1 & H2 & _) S E. specialize (H2 eq_refl S E). destruct (ra_next a) as [q'|]; [|congruence]. exists q'. split; [reflexivity|].
  specialize (H1 q' eq_refl). split; [|exact (recovers_same_ask _ _ _ _ _ H1)]. destruct H1; try congruence; assumption.
Qed.

(** So the user learns the situation and whether waiting helps, unless the
    request was HEAD or the client goes on. *)
Theorem user_learns reads defer k q r b a : (forall x, reads x <> None -> rbody x <> []) -> 400 <= status r < 600 ->
  Explains reads Should b q r -> req_method q <> s_HEAD_c -> ReactOk Should defer k q r a -> ra_next a = None ->
  ra_shown a = Shown /\ reads r = Some (mkExp (situation_of (status r)) (negb b)).
Proof.
  intros F S E M (_ & _ & H) N. pose proof (E eq_refl S M) as R. split; [|exact R].
  destruct (H eq_refl S ltac:(apply F; rewrite R; discriminate)) as [X|(_ & X & _)]; [exact X|congruence].
Qed.

(** *** Why sending it again is harmless *)
Section Recover.
Context {St : Type} (A : app St) (L : local).

(** After 401, 403, 407, 411 and 413 the first request was not applied, so
    the second is the only one that acts, for any method.  408, 417 and
    421 say nothing of the kind: their retries rest on what the codes say
    about the request having been received or directed. *)
Theorem recovers_not_applied lv k s q s1 r q' : Recovers lv k q r q' -> In (status r) [401; 403; 407; 411; 413] ->
  Exchange A L lv s q s1 r -> exists s0 j, Same A s s0 /\ a_side A j s0 s1.
Proof. intros _ I E. apply (exchange_not_applied A L lv s q s1 r E). cbn in I |- *. tauto. Qed.
End Recover.
