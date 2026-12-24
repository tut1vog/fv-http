(** * HF-I-C, client side: what is sent, and when it is sent again (HF21 to HF25)

    [ClientReq lv c q]: RFC 9110 lets a client that knows [c] send [q].
    What concerns the message as such is [ClientReq.client_ok], reused;
    added here are the duties that depend on the method and on facts
    outside the message.

    [MayPerform]: a user agent and the unsafe actions it offers (§9.2.1).

    [MayRetry]: an automatic retry after a connection failed before the
    response was read (§9.2.2), for a client and for a proxy.  [History]
    is a sequence of attempts; [Tries] is what lost attempts did to the
    resources, and [retry_as_asked] says that a retry of an idempotent
    request leaves them as one execution would. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq
  HFContext HFConditional HFProcessing HFStatus HFMethod HFTarget.
Import ListNotations.

(** ** HF21, HF22: the requests a client may send *)

Record client := mkClient {
  c_direct : bool;                        (* it talks to the origin server itself *)
  c_supported : bytes -> bytes -> bool;   (* that server has said, in or out of band, that content with
                                             this method and target has a purpose *)
  c_sensitive : bytes -> bool             (* fields with data a TRACE response must not disclose *)
}.

(** §8.3.1: media-type = type "/" subtype parameters. *)
Definition media_type : rule :=
  RSeq token (RSeq (RChar x2f) (RSeq token
    (RStar (RSeq OWS (RSeq (RChar x3b) (RSeq OWS (ROpt (RSeq token (RSeq (RChar x3d) (RAlt token quoted_string)))))))))).

(** "text/html;charset=utf-8" is one; "text" and "text/" are not. *)
Example media_type_examples :
  matchb media_type [x74;x65;x78;x74;x2f;x68;x74;x6d;x6c;x3b;x63;x68;x61;x72;x73;x65;x74;x3d;x75;x74;x66;x2d;x38] = true /\
  matchb media_type [x74;x65;x78;x74] = false /\ matchb media_type [x74;x65;x78;x74;x2f] = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** §9.3.1, §9.3.2, §9.3.5: content with GET, HEAD or DELETE only straight
    to an origin server that supports it. *)
Definition ContentOk (lv : level) (c : client) (q : request) : Prop :=
  lv = Should -> In (req_method q) no_content_methods -> req_body q <> [] ->
  c_direct c = true /\ c_supported c (req_method q) (req_target q) = true.

(** §9.3.8. *)
Definition TraceOk (c : client) (q : request) : Prop :=
  req_method q = s_TRACE_c -> forall f, In f (req_fields q) -> c_sensitive c (lower (fst f)) = false.

(** §9.3.7: a valid Content-Type, where [client_ok] asks for any. *)
Definition OptionsOk (q : request) : Prop :=
  req_method q = s_OPTIONS_c -> req_body q <> [] ->
  exists v, field_values s_content_type (req_fields q) = [v] /\ matchb media_type v = true.

(** §7.6.2: Max-Forwards = 1*DIGIT.  A client may send it, with TRACE and
    OPTIONS to choose the recipient. *)
Definition MaxForwardsOk (q : request) : Prop :=
  field_values s_max_forwards (req_fields q) = [] \/
  exists v, field_values s_max_forwards (req_fields q) = [v] /\ matchb (RPlus DIGIT) v = true.

Definition ClientReq (lv : level) (c : client) (q : request) : Prop :=
  client_ok q = true /\ ContentOk lv c q /\ TraceOk c q /\ OptionsOk q /\ MaxForwardsOk q.

Theorem client_obeys a b c q : obeys a b -> ClientReq a c q -> ClientReq b c q.
Proof. intros O. destruct (obeys_facts a b O) as (_ & _ & F). unfold ClientReq, ContentOk. tauto. Qed.

(** §9.3.8: a TRACE has no content, and leaving out the sensitive fields
    leaves out nothing. *)
Theorem client_trace lv c q : ClientReq lv c q -> req_method q = s_TRACE_c ->
  req_body q = [] /\ drop_sensitive (c_sensitive c) q = q.
Proof.
  intros (H & _ & T & _) M. split.
  - unfold client_ok in H. rewrite !andb_true_iff in H. destruct H as [[[_ H] _] _]. rewrite M in H.
    change (bytes_eqb s_TRACE_c s_TRACE) with true in H. cbn in H. destruct (req_body q); [reflexivity|discriminate].
  - apply client_ok_ser in H. unfold ser_ok in H. rewrite !andb_true_iff in H. destruct H as [[[_ Tr] _] _].
    assert (Tr0 : req_trailers q = []) by (destruct (req_trailers q); [reflexivity|discriminate Tr]). clear Tr. rename Tr0 into Tr. unfold drop_sensitive. specialize (T M).
    assert (F : filter (fun f => negb (c_sensitive c (lower (fst f)))) (req_fields q) = req_fields q).
    { induction (req_fields q) as [|f l IH]; [reflexivity|]. cbn [filter]. rewrite (T f (or_introl eq_refl)). cbn [negb].
      f_equal. apply IH. intros g G. apply T. right. exact G. }
    rewrite F, Tr. destruct q. cbn in *. subst. reflexivity.
Qed.

(** Through an intermediary there is never content with GET, HEAD or
    DELETE; private agreements reach the origin server only. *)
Theorem client_no_content c q : ClientReq Should c q -> In (req_method q) no_content_methods -> c_direct c = false ->
  req_body q = [].
Proof.
  intros (_ & C & _) M D. destruct (req_body q) as [|b l] eqn:B; [reflexivity|]. exfalso.
  destruct (C eq_refl M) as [X _]; [rewrite B; discriminate|]. congruence.
Qed.

(** Every standard method has a request each client may send. *)
Definition ex_host : bytes := [x68].
Definition ex_target (m : bytes) : bytes := if bytes_eqb m s_CONNECT_c then [x68; x3a; x38; x30] else [x2f].
Definition ex_req (m : bytes) : request :=
  mkRequest m (ex_target m) (1, 1) [([x48; x6f; x73; x74], if bytes_eqb m s_CONNECT_c then [x68; x3a; x38; x30] else ex_host)] [] [].

Theorem client_nonempty c m : In m standard_methods -> c_sensitive c s_host = false -> ClientReq Should c (ex_req m).
Proof.
  intros M S. split; [|split; [intros _ _ X; destruct (X eq_refl)|split; [|split; [intros _ X; destruct (X eq_refl)|left; reflexivity]]]].
  - cbn in M. repeat (destruct M as [<-|M]; [vm_compute; reflexivity|]). destruct M.
  - intros _ f F. cbn in F. destruct F as [<-|[]]. exact S.
Qed.

(** ** HF23: safe methods and who asks *)

(** Who starts a request: a user, shown (or not) that the action is
    unsafe, or a program on its own (a crawler, a prefetch). *)
Inductive trigger := ByUser (aware : bool) | ByAutomation.

(** §9.2.1: the user can be made aware of an unsafe action before it is
    requested.  What is shown on a screen is outside the model; that it
    is shown is not. *)
Definition MayPerform (lv : level) (t : trigger) (m : bytes) : Prop :=
  lv = Should -> t = ByUser false -> is_safe m = true.

Theorem unsafe_needs_awareness m : is_safe m = false -> ~ MayPerform Should (ByUser false) m.
Proof. intros U H. rewrite (H eq_refl eq_refl) in U. discriminate. Qed.

Section Retry.
Context {St : Type} (A : app St).

(** §9.2.1: a program that sends only safe requests asks for no change,
    however many it sends. *)
Inductive Crawl : St -> St -> Prop :=
| Cr_done s : Crawl s s
| Cr_step q s s1 s2 : is_safe (req_method q) = true -> Asked A s q s1 -> Crawl s1 s2 -> Crawl s s2.

Theorem crawl_harmless s s' : Crawl s s' -> Same A s s'.
Proof.
  induction 1 as [s|q s s1 s2 Z H _ IH]; [apply same_refl|].
  exact (same_trans A _ _ _ (standard_safe A _ Z _ _ _ eq_refl H) IH).
Qed.

(** §9.2.1, the resource owner's part: where parameters of the target
    select an unsafe action ("page?do=delete"), it is disabled for safe
    methods.  [purpose] is which action a target selects, a fact about
    the application the protocol cannot see. *)
Definition OwnerOk (purpose : request -> option (St -> St -> Prop)) : Prop :=
  forall q act s s', is_safe (req_method q) = true -> purpose q = Some act -> a_side A q s s' -> ~ act s s'.

Theorem owner_disables purpose lv s q s' r act : OwnerOk purpose -> is_safe (req_method q) = true ->
  purpose q = Some act -> MethodSem A lv s q s' r -> exists s1, Same A s s1 /\ ~ act s1 s'.
Proof.
  intros O Z P (s1 & E & S1). exists s1. split; [exact (safe_effect A _ _ _ _ _ Z E)|]. exact (O _ _ _ _ Z P S1).
Qed.

(** ** HF24, HF25: automatic retries *)

Inductive role := RClient | RProxy.

(** What the sender knows besides the method. *)
Record knowledge := mkKnow {
  k_idempotent : bool;   (* the semantics of this request are idempotent whatever the method *)
  k_unapplied : bool     (* the original request was never applied *)
}.

(** [again]: the attempt that failed was itself an automatic retry.

    RFC 9110 speaks of idempotent *methods* to clients and of
    "non-idempotent requests" to proxies.  A request with a non-idempotent
    method may have idempotent semantics ([k_idempotent]), and the text
    does not say whether a proxy that knows this may retry it.  The rule
    here is the conservative reading, by method: it leaves out the proxy
    that retries such a POST ([proxy_reading]); RFC 9110 does not clearly
    forbid it. *)
Definition MayRetry (lv : level) (reg : bytes -> option props) (ro : role) (k : knowledge) (again : bool) (q : request) : Prop :=
  (ro = RProxy -> c_idempotent (classify reg (req_method q)) = true) /\
  (lv = Should -> c_idempotent (classify reg (req_method q)) = true \/ k_idempotent k = true \/ k_unapplied k = true) /\
  (lv = Should -> again = false).

Theorem retry_obeys a b reg ro k g q : obeys a b -> MayRetry a reg ro k g q -> MayRetry b reg ro k g q.
Proof. intros O. destruct (obeys_facts a b O) as (_ & _ & F). unfold MayRetry. tauto. Qed.

(** The two readings differ on nothing else. *)
Definition proxy_by_request (reg : bytes -> option props) (k : knowledge) (q : request) : Prop :=
  c_idempotent (classify reg (req_method q)) = true \/ k_idempotent k = true.
Theorem proxy_reading lv reg k g q : MayRetry lv reg RProxy k g q -> proxy_by_request reg k q.
Proof. intros (H & _). left. exact (H eq_refl). Qed.
Theorem proxy_reading_gap reg k q : k_idempotent k = true -> c_idempotent (classify reg (req_method q)) = false ->
  proxy_by_request reg k q /\ forall lv g, ~ MayRetry lv reg RProxy k g q.
Proof. intros K M. split; [right; exact K|]. intros lv g (H & _). rewrite (H eq_refl) in M. discriminate M. Qed.

(** An idempotent method: anyone, once. *)
Theorem retry_idempotent lv reg ro k q : c_idempotent (classify reg (req_method q)) = true -> MayRetry lv reg ro k false q.
Proof. unfold MayRetry. auto. Qed.
(** A POST: never by a proxy; by a client that obeys the SHOULDs only if
    it knows more. *)
Theorem retry_post_proxy lv reg k g q : req_method q = s_POST_h -> ~ MayRetry lv reg RProxy k g q.
Proof. intros M (H & _). specialize (H eq_refl). rewrite M in H. discriminate H. Qed.
Theorem retry_post_client reg k q : req_method q = s_POST_h ->
  (MayRetry Should reg RClient k false q <-> k_idempotent k = true \/ k_unapplied k = true).
Proof.
  intros M. unfold MayRetry. rewrite M. change (c_idempotent (classify reg s_POST_h)) with false. split.
  - intros (_ & H & _). destruct (H eq_refl) as [X|X]; [discriminate X|exact X].
  - intros X. split; [discriminate|auto].
Qed.

(** The attempts at one request, latest first; each earlier one failed.
    A user may always ask again. *)
Inductive attempt := First | Automatic | ByHand.
Definition is_auto (a : attempt) : bool := match a with Automatic => true | _ => false end.
Inductive History (lv : level) (reg : bytes -> option props) (ro : role) (k : knowledge) (q : request) : list attempt -> Prop :=
| H_first : History lv reg ro k q [First]
| H_auto a l : History lv reg ro k q (a :: l) -> MayRetry lv reg ro k (is_auto a) q ->
    History lv reg ro k q (Automatic :: a :: l)
| H_hand l : History lv reg ro k q l -> History lv reg ro k q (ByHand :: l).

(** §9.2.2: a failed automatic retry is not retried automatically. *)
Theorem no_retry_of_retry reg ro k q l : ~ History Should reg ro k q (Automatic :: Automatic :: l).
Proof. intros H. inversion H; subst. match goal with X : MayRetry _ _ _ _ _ _ |- _ => destruct X as (_ & _ & X') end. discriminate (X' eq_refl). Qed.

Theorem proxy_history lv reg k q a l : History lv reg RProxy k q (a :: l) -> In Automatic (a :: l) ->
  c_idempotent (classify reg (req_method q)) = true.
Proof.
  remember (a :: l) as h eqn:E. intros H. clear a l E. induction H as [|a l H IH R|l H IH]; intros I.
  - destruct I as [I|[]]; discriminate I.
  - apply R. reflexivity.
  - destruct I as [I|I]; [discriminate I|exact (IH I)].
Qed.

(** What an attempt whose response was lost did to the resources: nothing
    or all that was asked.  An attempt broken off half way is neither;
    for that see [retry_after_partial]. *)
Definition Lost (q : request) (s s1 : St) : Prop := Same A s s1 \/ Asked A s q s1.
Inductive Tries (q : request) : St -> St -> Prop :=
| T_none s : Tries q s s
| T_more s s1 s2 : Lost q s s1 -> Tries q s1 s2 -> Tries q s s2.

Lemma put_asks_same s s1 q p : Same A s s1 -> PutAsks A s1 q p -> PutAsks A s q p.
Proof. intros H. unfold PutAsks, patched. rewrite (H (a_target A q)). auto. Qed.

Lemma set_at_same t v s s1 s2 : (forall u, u <> t -> a_cur A s1 u = a_cur A s u) -> SetAt A t v s1 s2 -> SetAt A t v s s2.
Proof. intros H [X Y]. split; [exact X|]. intros u N. rewrite (Y u N). exact (H u N). Qed.

(** One retry: the resources are as after a single execution. *)
Lemma lost_then_asked s q s1 s2 : c_idempotent (standard_props (req_method q)) = true ->
  Lost q s s1 -> Asked A s1 q s2 -> Asked A s q s2.
Proof.
  cbn [standard_props c_idempotent]. unfold Lost, Asked, is_m. intros I.
  destruct (is_safe (req_method q)).
  - intros [H|H] K; exact (same_trans A _ _ _ H K).
  - cbn [orb] in I. destruct (bytes_eqb (req_method q) s_PUT_h).
    + intros [H|(p & P & X)] (p1 & P1 & X1).
      * exists p1. split; [exact (put_asks_same _ _ _ _ H P1)|]. exact (set_at_same _ _ _ _ _ (fun u _ => H u) X1).
      * rewrite (put_asks_again A _ _ _ _ _ P (proj1 X) P1) in X1. exists p. split; [exact P|].
        exact (set_at_same _ _ _ _ _ (proj2 X) X1).
    + cbn [orb] in I. rewrite I. intros [H|X] X1; [exact (set_at_same _ _ _ _ _ (fun u _ => H u) X1)|].
      exact (set_at_same _ _ _ _ _ (proj2 X) X1).
Qed.

(** §9.2.2: however many attempts were lost, carried out or not, the last
    one leaves the resources as if it had been the only one.  This is
    about what is asked ([Asked]); for what an application does, see
    [HFTurn.retried_turn]. *)
Theorem retry_as_asked q s s1 s2 : c_idempotent (standard_props (req_method q)) = true ->
  Tries q s s1 -> Asked A s1 q s2 -> Asked A s q s2.
Proof.
  intros I T. induction T as [s|s a b L _ IH]; [auto|]. intros H. exact (lost_then_asked _ _ _ _ I L (IH H)).
Qed.

(** Even an attempt broken off half way does no harm if it touched only
    the target, for DELETE and for a PUT of a whole representation. *)
Theorem retry_after_partial q s s1 s2 : (forall u, u <> a_target A q -> a_cur A s1 u = a_cur A s u) ->
  req_method q = s_DELETE_h \/ (req_method q = s_PUT_h /\ put_kind A q <> CRPartialPut) ->
  Asked A s1 q s2 -> Asked A s q s2.
Proof.
  intros H M. unfold Asked, is_m. destruct M as [M|[M N]]; rewrite M; cbn.
  - apply set_at_same. exact H.
  - intros (p & P & X). exists p. split; [|exact (set_at_same _ _ _ _ _ H X)].
    unfold PutAsks in *. destruct (put_kind A q); congruence.
Qed.

(** Knowing that the original was never applied is enough for any method,
    if what the action does depends on the resources only. *)
Theorem retry_unapplied q s s1 s2 :
  (forall a b s' cr, Same A a b -> a_act A b q s' cr -> exists cr', a_act A a q s' cr') ->
  Same A s s1 -> Asked A s1 q s2 -> Asked A s q s2.
Proof.
  intros X H. unfold Asked. destruct (is_safe (req_method q)); [intros K; exact (same_trans A _ _ _ H K)|].
  destruct (is_m s_PUT_h q); [|destruct (is_m s_DELETE_h q)].
  - intros (p & P & Y). exists p. split; [exact (put_asks_same _ _ _ _ H P)|exact (set_at_same _ _ _ _ _ (fun u _ => H u) Y)].
  - exact (set_at_same _ _ _ _ _ (fun u _ => H u)).
  - intros (cr & Y). exact (X _ _ _ _ H Y).
Qed.
End Retry.

(** Without that knowledge a retried POST may act twice: the resource
    after the lost attempt and its retry is not what one POST gives. *)
Theorem retry_post_doubles : exists s1 s2,
  Lost toy (toy_q s_POST_h) toy_s s1 /\ Asked toy s1 (toy_q s_POST_h) s2 /\ ~ Asked toy toy_s (toy_q s_POST_h) s2.
Proof.
  eexists. eexists. split; [right; apply toy_act; reflexivity|]. split; [apply toy_act; reflexivity|].
  unfold Asked. change (is_safe (req_method (toy_q s_POST_h))) with false. change (is_m s_PUT_h (toy_q s_POST_h)) with false.
  change (is_m s_DELETE_h (toy_q s_POST_h)) with false. cbv iota. intros (cr & X & _).
  pose proof (f_equal (fun t : toy_state => option_map p_data (fst t [x2f])) X) as Y. vm_compute in Y. discriminate Y.
Qed.

(** An action selected by a parameter and not disabled: a GET that
    deletes, though GET is safe.  The protocol does not see it; the duty
    is the owner's ([OwnerOk]). *)
Definition careless : app toy_state :=
  mkApp _ (a_kind toy) (a_general toy) (a_cur toy) (a_target toy) (a_implemented toy) (a_allow toy) (a_defined toy) (a_put toy)
    (a_act toy) (a_partial toy) (a_early toy) (fun q s s' => s' = put_at (req_target q) None s) (a_sit toy) (a_temporary toy)
    (a_preferred toy) (a_reflect toy) (a_resolve toy) (a_rules toy) (a_late toy).

Theorem careless_owner :
  let purpose := fun q => Some (fun s s' : toy_state => s' = put_at (req_target q) None s) in
  Safe careless s_GET /\ ~ OwnerOk careless purpose.
Proof.
  cbv zeta. split; [apply standard_safe; reflexivity|]. intros H.
  exact (H (toy_q s_GET) _ toy_s _ eq_refl eq_refl eq_refl eq_refl).
Qed.
