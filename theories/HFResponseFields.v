(** * HF-II-D, what a response says of its context (HF74, HF75; RFC 9110 §10.2)

    - Allow: [AllowTrue]; [allow_405], [allow_usable]: consistent with
      405 and with the methods the resource can do;
    - Location: [location_meant], the target it names for the status it
      comes with;
    - Retry-After: [RetryAfter], with one reading ([retry_read]), and
      [due], the time before which a client ought not to ask again;
    - Server: [ServerSaid], the text of [HFRequestFields.Software];
    - [ResponseContext]: all of these for one response. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFCheck HFUri HFResource HFOrigin HFProxy HFAgent
  HFVia HFSyntax HFField HFMedia HFValidator HFAuth HFAccess HFRequestFields.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Allow (HF74, §10.2.1)

      Allow = #method

    [l]: the methods the resource supports when it answers. *)
Definition AllowField (l : list bytes) (vs : list bytes) : Prop :=
  exists ls, concat ls = l /\ Forall2 (Recv COMMA (matches token)) ls vs.
Theorem allow_read l vs : AllowField l vs -> list_elems vs = l.
Proof.
  intros (ls & <- & F). induction F as [|l w ls vs R _ IH]; [reflexivity|]. change (w :: vs) with ([w] ++ vs). rewrite HFField.elems_app, IH.
  rewrite (proj2 (proj2 (respaced _ l w (fun t M => proj1 (solid_token t M)) R))). reflexivity.
Qed.
(** Whatever response it is in, it names those methods. *)
Definition AllowTrue (l : list bytes) (r : resp) : Prop := values s_allow r = [] \/ (AllowIs l r /\ exists k, AllowField k (values s_allow r) /\ SentLines (matches token) (values s_allow r)).
(** One line says it, also when there is none: then the value is empty. *)
Theorem allow_written l r : Forall (matches token) l -> values s_allow r = [join_list l] -> AllowIs l r /\ AllowField l (values s_allow r) /\ (l = [] -> values s_allow r = [[]]).
Proof.
  intros F V. assert (A : AllowField l [join_list l]) by (exists [l]; split; [cbn; apply app_nil_r|constructor; [apply send_recv, join_sends; exact F|constructor]]).
  unfold AllowIs. rewrite V, (allow_read l _ A). split; [split; [discriminate|tauto]|]. split; [exact A|]. intros ->. reflexivity.
Qed.
(** A 405 lists what the resource does support, and the method that was
    refused is not in the list. *)
Theorem allow_405 lv f q r : ErrorOk lv f q r -> status r = 405 -> (forall m, In m (list_elems (values s_allow r)) <-> In m (f_allow f)) /\ ~ In (req_method q) (list_elems (values s_allow r)).
Proof.
  intros (_ & H & (_ & _ & A & _) & _) E. destruct (A E) as [_ I]. split; [exact I|]. rewrite E in H. cbn in H. destruct H as [_ N]. rewrite I. exact N.
Qed.
(** A method found there can be used: while the state is the same it is
    not refused for its name. *)
Theorem allow_usable {St : Type} (A : app St) s q q' r r' lv : AllowIs (a_allow A s (a_target A q)) r -> In (req_method q') (list_elems (values s_allow r)) -> a_target A q' = a_target A q ->
  ErrorOk lv (facts_of A s q') q' r' -> status r' <> 405.
Proof. intros [_ I] M T (_ & H & _) E. rewrite E in H. cbn in H. destruct H as [_ N]. apply N. unfold Allowed. cbn [facts_of f_allow]. rewrite T. apply I. exact M. Qed.
(** A proxy hands it on as it is, whatever the methods in it. *)
Theorem allow_untouched lv px m r r' l : FwdResp lv px m r r' -> ~ In s_allow (conn_options (rsp_fields r)) -> AllowTrue l (to_resp r) -> AllowTrue l (to_resp r').
Proof. intros F N. unfold AllowTrue, AllowIs, values. cbn [to_resp rfields]. rewrite (fr_untouched _ _ _ _ _ F s_allow (or_introl eq_refl) N). auto. Qed.

(** ** Location (HF75, §10.2.2)

    What the value names depends on the status: the resource created, or
    where to go on.  [u]: the reference the request was made from. *)
Definition location_meant (st : nat) (u : uref) (w : bytes) : option uref :=
  if st =? 201 then Some (created_at u (parse_ref w)) else if (300 <=? st) && (st <? 400) then Some (redirect_to u (parse_ref w)) else None.
Theorem location_redirects lv ag d u q st v u' q' : Redirects lv ag d u q st v u' q' -> location_meant st u v = Some u'.
Proof.
  intros R. destruct (rd_status _ _ _ _ _ _ _ _ _ R) as [[L1 L2] _]. unfold location_meant. replace (st =? 201) with false by (symmetry; apply Nat.eqb_neq; lia).
  apply Nat.leb_le in L1. apply Nat.ltb_lt in L2. rewrite L1, L2, (rd_uri _ _ _ _ _ _ _ _ _ R). reflexivity.
Qed.
(** The fragment is inherited when going on, never for what was created;
    a relative reference stays with the server. *)
Theorem location_fragment st u w v : location_meant st u w = Some v -> u_frag (parse_ref w) = None -> u_frag v = if st =? 201 then None else u_frag u.
Proof.
  unfold location_meant. destruct (st =? 201); [intros H F; injection H as <-; rewrite created_no_fragment; exact F|]. destruct (_ && _); [|discriminate].
  intros H F. injection H as <-. exact (proj2 (redirect_fragment u _) F).
Qed.
Theorem location_relative st u w v : location_meant st u w = Some v -> u_sch (parse_ref w) = None -> u_auth (parse_ref w) = None -> u_sch v = u_sch u /\ u_auth v = u_auth u.
Proof.
  intros H S A. pose proof (relative_same_origin u (parse_ref w) S A) as R. unfold location_meant in H. destruct (st =? 201); [injection H as <-; exact R|]. destruct (_ && _); [|discriminate H]. injection H as <-. exact R.
Qed.
(** It is no list: a comma is a character of the reference. *)
Example location_comma : matchb uri_reference (B "/a,b") = true /\ length (list_elems [B "/a,b"]) = 2 /\
  option_map print_ref (location_meant 302 (parse_ref (B "http://h/x#f")) (B "/a,b")) = Some (B "http://h/a,b#f") /\ location_meant 201 (parse_ref (B "http://h/x#f")) (B "/a,b") = Some (parse_ref (B "http://h/a,b")).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Retry-After (HF75, §10.2.3)

      Retry-After = HTTP-date / delay-seconds *)
Inductive retry := After (n : nat) | At (t : nat).
Definition delay_seconds : rule := RPlus DIGIT.
(** [y]: the reader's year, for dates with two digits; a sender writes
    the preferred form (§5.6.7). *)
Inductive RetryAfter (snd : bool) (y : nat) : retry -> bytes -> Prop :=
| RA_delay w : matches delay_seconds w -> RetryAfter snd y (After (decimal_value w)) w
| RA_date t w : http_date y w = Some t -> (snd = true -> exists c, civil_ok c = true /\ w = imf_render c) -> RetryAfter snd y (At t) w.
Definition read_retry (y : nat) (w : bytes) : option retry := if matchb delay_seconds w then Some (After (decimal_value w)) else option_map At (http_date y w).
(** No number is a date. *)
Lemma digits_no_date y w : matches delay_seconds w -> http_date y w = None.
Proof.
  intros M. destruct (plus_charclass DIGIT w eq_refl M) as [N F]. destruct F as [|b r H _]; [congruence|]. unfold http_date.
  enough (E : http_date_civil y (b :: r) = None) by (rewrite E; reflexivity).
  assert (D1 : read_one_of day_names (b :: r) = None) by (destruct b; vm_compute in H; first [discriminate H|reflexivity]).
  assert (D2 : read_one_of day_names_l (b :: r) = None) by (destruct b; vm_compute in H; first [discriminate H|reflexivity]).
  unfold http_date_civil, imf_fixdate, rfc850_date, asctime_date. rewrite D1, D2. reflexivity.
Qed.
Theorem retry_read snd y v w : RetryAfter snd y v w -> read_retry y w = Some v.
Proof.
  intros [x M|t x E _]; unfold read_retry; [apply matchb_spec in M; rewrite M; reflexivity|]. destruct (matchb delay_seconds x) eqn:M; [|rewrite E; reflexivity].
  apply matchb_spec in M. rewrite (digits_no_date y x M) in E. discriminate E.
Qed.
Corollary retry_one snd snd' y v v' w : RetryAfter snd y v w -> RetryAfter snd' y v' w -> v = v'.
Proof. intros A C. apply retry_read in A, C. congruence. Qed.
Theorem retry_accepted y w v : read_retry y w = Some v -> RetryAfter false y v w.
Proof.
  unfold read_retry. destruct (matchb delay_seconds w) eqn:M; [intros H; injection H as <-; apply RA_delay; apply matchb_spec; exact M|]. destruct (http_date y w) as [t|] eqn:E; [|discriminate].
  intros H. injection H as <-. apply RA_date; [exact E|discriminate].
Qed.
(** Every wait can be written, in either form. *)
Theorem delay_written y n : RetryAfter true y (After n) (dec n).
Proof. destruct (dec_ok n) as [D V]. rewrite <- V at 1. apply RA_delay. exact D. Qed.
Theorem date_written y c : civil_ok c = true -> c_year c < 10 ^ 4 -> RetryAfter true y (At (to_seconds c)) (imf_render c).
Proof. intros O Y. apply RA_date; [exact (http_date_render y c O Y)|]. intros _. exists c. auto. Qed.
Definition RetryOk (y : nat) (r : resp) : Prop := values s_retry_after r = [] \/ exists v w, values s_retry_after r = [w] /\ RetryAfter true y v w.
(** [rcv]: when the response came, in seconds; [due]: from when on to ask
    again, or to follow the redirect. *)
Definition due (rcv : nat) (v : retry) : nat := match v with After n => rcv + n | At t => t end.
Definition Waited (y rcv now : nat) (r : resp) : Prop := exists w v, values s_retry_after r = [w] /\ read_retry y w = Some v /\ due rcv v <= now.
(** What [HFAgent.at_waited] stands for. *)
Definition WaitKnown (y rcv now : nat) (r : resp) (k : attempts) : Prop := at_waited k = true -> Waited y rcv now r.
Theorem retry_413 lv k q r q' y rcv now : Recovers lv k q r q' -> status r = 413 -> WaitKnown y rcv now r k ->
  exists w v, values s_retry_after r = [w] /\ read_retry y w = Some v /\ due rcv v <= now.
Proof. intros R S W. destruct R; try congruence. exact (W H1). Qed.
(** The time always comes. *)
Theorem retry_comes y rcv r : RetryOk y r -> values s_retry_after r <> [] -> exists now, rcv <= now /\ Waited y rcv now r.
Proof.
  intros [E|(v & w & E & A)] N; [congruence|]. exists (rcv + due rcv v). split; [lia|]. exists w, v. split; [exact E|]. split; [exact (retry_read _ _ _ _ A)|lia].
Qed.
Example retry_examples : read_retry 2024 (B "120") = Some (After 120) /\ read_retry 2024 (B "Fri, 31 Dec 1999 23:59:59 GMT") = option_map At (http_date 2024 (B "Friday, 31-Dec-99 23:59:59 GMT")) /\
  read_retry 2024 (B "x") = None /\ read_retry 2024 (B "-1") = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Server (HF75, §10.2.4) *)
Definition s_server : bytes := B "server".
Definition ServerSaid (lv : level) (ad need : part -> Prop) (r : resp) : Prop :=
  values s_server r = [] \/ exists w l, values s_server r = [w] /\ Software l w /\ Identifies lv ad need l.

(** ** What HF-II-B left to the single fields

    Lines may be combined (§5.3): the list fields of this round are read
    from the members of all lines.  What a client drops because it is too
    large (§5.4) is never a challenge, or one of the other fields it acts
    on. *)
Theorem context_combine : CombineOk read_challenges /\ CombineOk (fun vs => map read_expectation (list_elems vs)) /\ CombineOk read_te /\ CombineOk read_info /\ CombineOk list_elems.
Proof.
  split; [exact (generic_ok (fun l => snd (read_group l)))|]. split; [exact (generic_ok (map read_expectation))|]. split; [exact (generic_ok (map read_tcoding))|]. split; [exact (generic_ok (map read_bad_param))|exact (generic_ok (fun l => l))].
Qed.
Theorem context_kept same dr cu lm fs fs' : DropContract same dr cu -> ClientDrops dr cu lm fs fs' ->
  forall n, In n [s_www_auth; s_proxy_auth; s_auth_info; s_proxy_auth_info; s_allow; s_location; s_retry_after] -> field_values n fs' = field_values n fs.
Proof.
  intros C D n I. apply (drops_framing _ _ _ _ _ _ C D). assert (P : forallb (fun n => mem n protected_names) [s_www_auth; s_proxy_auth; s_auth_info; s_proxy_auth_info; s_allow; s_location; s_retry_after] = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in P. apply mem_In. exact (P n I).
Qed.

(** ** All of it in one response

    What a server that says something of its context has to keep.  The
    code asks for some of the fields; that is [HFStatus.ErrorFields] and
    [HFStatus.RedirectOk]. *)
Definition LocationOk (r : resp) : Prop := values s_location r = [] \/ exists w, values s_location r = [w] /\ matches uri_reference w.
Record ResponseContext (lv : level) (y : nat) (al : list bytes) (ad need : part -> Prop) (r : resp) : Prop := mkResponseContext {
  rx_challenges : forall pl, pl = at_origin \/ pl = at_proxy -> exists l, Challenges true l (values (pl_asks pl) r);
  rx_allow : AllowTrue al r;
  rx_location : LocationOk r;
  rx_retry : RetryOk y r;
  rx_server : ServerSaid lv ad need r
}.
(** ** The answers of this development

    [HFCheck.err_resp], the answer to every check, keeps these rules. *)
Theorem err_fields y st al : Forall (matches token) al -> ResponseContext Should y al (fun _ => False) (fun _ => True) (err_resp st al).
Proof.
  intros F. assert (E : forall st n, n = s_www_auth \/ n = s_retry_after \/ n = s_server \/ n = s_allow \/ n = s_proxy_auth \/ n = s_location ->
    field_values n (err_more st) = if bytes_eqb s_www_auth n || bytes_eqb s_proxy_auth n then [tok] else if bytes_eqb s_retry_after n then [a_minute] else []).
  { intros k n H. unfold err_more. destruct (k =? 426); repeat (destruct H as [->|H]; [reflexivity|]); subst n; reflexivity. }
  constructor.
  - assert (C : Challenges true [mkChal tok (IParams [])] [tok]) by exact (proj1 (proj2 (challenges_written [mkChal tok (IParams [])] ltac:(constructor; [split; [apply matchb_spec; reflexivity|split; constructor]|constructor])))).
    intros pl [->| ->]; exists [mkChal tok (IParams [])]; cbn [at_origin at_proxy pl_asks]; rewrite err_values, E by tauto; exact C.
  - right. unfold AllowIs. rewrite err_values, E by tauto. change (bytes_eqb s_allow s_allow) with true. cbv iota. change (if bytes_eqb s_www_auth s_allow || bytes_eqb s_proxy_auth s_allow then [tok] else if bytes_eqb s_retry_after s_allow then [a_minute] else []) with (@nil bytes). rewrite app_nil_r.
    destruct al as [|m al].
    + split; [split; [discriminate|cbn; tauto]|]. exists []. split; [exists [[]]; split; [reflexivity|constructor; [apply R_none; constructor|constructor]]|split; [constructor; [exists []; constructor|constructor]|left; eexists; reflexivity]].
    + cbn [allow_lines]. assert (S1 : Forall (fun x => Send COMMA (matches token) [x] x) (m :: al)).
      { eapply Forall_impl; [|exact F]. intros x X. pose proof (S_some COMMA (matches token) x [] [] X (M_nil _ _)) as R. rewrite app_nil_r in R. exact R. }
      assert (A : AllowField (m :: al) (m :: al)).
      { exists (map (fun x => [x]) (m :: al)). split; [clear; induction (m :: al) as [|x l IH]; [reflexivity|]; cbn [map concat]; rewrite IH; reflexivity|]. clear E F. induction S1 as [|x l X _ IH]; [constructor|]. cbn [map]. constructor; [exact (send_recv _ _ _ _ X)|exact IH]. }
      split; [split; [discriminate|rewrite (allow_read _ _ A); tauto]|]. exists (m :: al). split; [exact A|]. split; [eapply Forall_impl; [|exact S1]; intros x X; exists [x]; exact X|]. right. eapply Forall_impl; [|exact F]. intros x X ->. apply matchb_spec in X. discriminate X.
  - left. rewrite err_values, E by tauto. reflexivity.
  - right. exists (After 60), a_minute. rewrite err_values, E by tauto. split; [reflexivity|]. apply (RA_delay true y a_minute). apply matchb_spec. reflexivity.
  - left. rewrite err_values, E by tauto. reflexivity.
Qed.
