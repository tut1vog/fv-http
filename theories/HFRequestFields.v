(** * HF-II-D, what a request says of its context (HF71 to HF73; RFC 9110 §10.1)

    - Expect: [Expectation], the text; [HeadAct], what a server or proxy
      may do once it has the head of a request, [head_not_waiting],
      [head_old], [head_exists]; the 417 and its answer;
    - From: [FromOk], and [Blind], a guard that does not look at it;
    - Referer: [RefererOk], with [referer_made], one way to write it;
    - User-Agent: [Software], the text it shares with Server
      ([software_read], [software_written]), and [UserAgentOk];
    - TE: [TCoding], with weights; [te_wants];
    - [RequestContext]: all of these for one request, and
      [context_request], one that has them all.

    When the content is on its way and how long a client waits is HF-III:
    here [early] says that some of it has come. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFUri HFResource HFOrigin HFTargetUri HFProxy HFAgent
  HFVia HFSyntax HFField HFTrailer HFMedia HFValidator HFAuth HFAccess.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** List members with parameters *)
Lemma tail_mono sep (E F : bytes -> Prop) l w : (forall e, E e -> F e) -> Tail sep E l w -> Tail sep F l w.
Proof. intros H. induction 1; constructor; solve [auto]. Qed.
Lemma more_tail sep E l w : More sep E l w -> Tail sep E l w.
Proof. induction 1; constructor; assumption. Qed.
Lemma tail_whole (E : bytes -> Prop) l w : (forall e, E e -> Whole COMMA e) -> Tail SEMI E l w -> Whole COMMA w.
Proof.
  intros H. assert (B : forall o, Blank o -> Whole COMMA o) by (intros o; exact (blank_whole COMMA eq_refl eq_refl o)). assert (S1 : Whole COMMA [SEMI]) by (apply whole_plain; [reflexivity|repeat constructor]).
  induction 1 as [|o1 o2 l w B1 B2 _ IH|o1 o2 e l w B1 B2 X _ IH]; [intros u; reflexivity| |].
  - change (o1 ++ SEMI :: o2 ++ w) with (o1 ++ [SEMI] ++ o2 ++ w). repeat apply whole_app; auto.
  - change (o1 ++ SEMI :: o2 ++ e ++ w) with (o1 ++ [SEMI] ++ o2 ++ e ++ w). repeat apply whole_app; auto.
Qed.
(** Something that begins with a token and has no white space at its end
    is a member of a list. *)
Lemma solid_member n u : matches token n -> Whole COMMA u -> trim (n ++ u) = n ++ u -> Solid COMMA (n ++ u).
Proof.
  intros N W T. destruct (solid_token n N) as [[(b & r & E & I1) _ WN] _]. split; [exists b, (r ++ u); rewrite E; auto| |apply whole_app; assumption].
  assert (X : n ++ u <> []) by (rewrite E; discriminate). destruct (exists_last X) as (v & y & L). exists v, y. split; [exact L|]. destruct (is_sp_htab y) eqn:Y; [exfalso|reflexivity].
  rewrite L in T. assert (Q : [y] = []) by (apply (trimmed_end v [y] T); repeat constructor; exact Y). discriminate Q.
Qed.
Lemma param_whole p : (exists n v, BadParam n v p) -> Whole COMMA p.
Proof. intros (n & v & H). exact (so_whole _ _ (solid_bad n v p H)). Qed.
Lemma param_solid_semi n v p : BadParam n v p -> Solid SEMI p.
Proof.
  intros (N & o1 & o2 & x & B1 & B2 & V & ->). destruct (solid_token n N) as [_ [(b & u & En & E1) _ WN]]. destruct (pvalue_solid SEMI v x eq_refl (fun t T => proj2 (solid_token t T)) V) as [_ (k & y & Ex & Y) WX]. split.
  - exists b, (u ++ o1 ++ EQ :: o2 ++ x). rewrite En. auto.
  - exists (n ++ o1 ++ EQ :: o2 ++ k), y. rewrite Ex, <- !app_assoc. cbn [List.app]. rewrite <- !app_assoc. auto.
  - apply whole_app; [exact WN|]. apply whole_app; [exact (blank_whole SEMI eq_refl eq_refl o1 B1)|]. change (EQ :: o2 ++ x) with ([EQ] ++ o2 ++ x). apply whole_app; [apply whole_plain; [reflexivity|repeat constructor]|].
    apply whole_app; [exact (blank_whole SEMI eq_refl eq_refl o2 B2)|exact WX].
Qed.

(** What only a recipient has to put up with, empty members, no sender
    writes (§5.6.1): not in a line, and not by a blank line among
    others. *)
Definition SentLines (E : bytes -> Prop) (vs : list bytes) : Prop := Forall (fun w => exists ws, Send COMMA E ws w) vs /\ NoGaps vs.

(** ** Expect (HF71, §10.1.1)

      expectation = token [ "=" ( token / quoted-string ) parameters ] *)
Record expectation := mkExpect { ex_name : bytes; ex_value : option bytes; ex_params : list (bytes * bytes) }.
Definition Expectation (e : expectation) (w : bytes) : Prop :=
  matches token (ex_name e) /\ trim w = w /\
  match ex_value e with
  | None => ex_params e = [] /\ w = ex_name e
  | Some v => exists x u, PValue v x /\ Params (ex_params e) u /\ w = (ex_name e ++ EQ :: x) ++ u
  end.
Definition read_expectation (w : bytes) : expectation :=
  match pieces (qsplit SEMI false false w) with
  | [] => mkExpect [] None []
  | p :: ps => match split_first EQ p with
               | Some (n, x) => mkExpect n (Some (read_value x)) (map read_param ps)
               | None => mkExpect p None [] end
  end.
Lemma params_shape l u : Params l u -> exists ps, Forall2 (fun nv p => Param (fst nv) (snd nv) p) l ps /\ Tail SEMI (fun p => exists n v, BadParam n v p) ps u.
Proof. intros (ps & F & T). exists ps. split; [exact F|]. eapply tail_mono; [|exact T]. intros p (n & v & H). exists n, v. exact (param_bad n v p H). Qed.
Theorem expectation_read e w : Expectation e w -> read_expectation w = e.
Proof.
  destruct e as [n [v|] ps]; cbn [ex_name ex_value ex_params]; intros (N & _ & H); unfold read_expectation.
  - destruct H as (x & u & V & P & ->). destruct (params_shape ps u P) as (qs & F & T). assert (PM : Param n v (n ++ EQ :: x)) by (split; [exact N|exists x; auto]).
    assert (SO : forall p, (exists n v, BadParam n v p) -> Solid SEMI p) by (intros p (a & b & H); exact (param_solid_semi a b p H)).
    rewrite (recv_reads SEMI _ SO eq_refl eq_refl ((n ++ EQ :: x) :: qs)) by (apply R_first; [exists n, v; exact (param_bad n v _ PM)|exact T]).
    rewrite split_first_app by (apply (no_char EQ token); [vm_compute; reflexivity|exact N]). rewrite (pvalue_reads v x V). assert (G : map read_param qs = ps).
    { clear -F. induction F as [|[a b] q l qs X _ IH]; [reflexivity|]. cbn [map]. rewrite (param_reads a b q X), IH. reflexivity. }
    rewrite G. reflexivity.
  - cbn [ex_name ex_value ex_params] in *. destruct H as [-> ->]. rewrite (recv_reads SEMI (matches token) (fun t M => proj2 (solid_token t M)) eq_refl eq_refl [n]) by (rewrite <- (app_nil_r n) at 2; apply R_first; [exact N|constructor]).
    destruct (split_first EQ n) as [[a b]|] eqn:E; [|reflexivity]. exfalso. apply split_first_spec in E. apply (no_char EQ token n); [vm_compute; reflexivity|exact N|]. rewrite E. apply in_or_app. right. left. reflexivity.
Qed.
Corollary expectation_one e e' w : Expectation e w -> Expectation e' w -> e = e'.
Proof. intros A C. apply expectation_read in A, C. congruence. Qed.
Lemma expectation_solid w : (exists e, Expectation e w) -> Solid COMMA w.
Proof.
  intros ([n [v|] ps] & N & T & H); cbn [ex_name ex_value ex_params] in *.
  - destruct H as (x & u & V & P & ->). destruct (params_shape ps u P) as (qs & _ & TL). rewrite <- app_assoc in T |- *. apply solid_member; [exact N| |exact T].
    apply whole_app; [|exact (tail_whole _ qs u param_whole TL)]. change (EQ :: x) with ([EQ] ++ x). apply whole_app; [apply whole_plain; [reflexivity|repeat constructor]|].
    exact (so_whole _ _ (pvalue_solid COMMA v x eq_refl (fun t M => proj1 (solid_token t M)) V)).
  - destruct H as [_ ->]. exact (proj1 (solid_token n N)).
Qed.
(** The field, with all its lines. *)
Definition ExpectField (es : list expectation) (vs : list bytes) : Prop :=
  exists ls, concat ls = es /\ Forall2 (fun l w => exists ws, Forall2 Expectation l ws /\ Recv COMMA (fun w => exists e, Expectation e w) ws w) ls vs.
Definition ExpectSent (es : list expectation) (vs : list bytes) : Prop := ExpectField es vs /\ SentLines (fun w => exists e, Expectation e w) vs.
Theorem expect_read es vs : ExpectField es vs -> map read_expectation (list_elems vs) = es.
Proof.
  intros (ls & <- & F). induction F as [|l w ls vs (ws & G & R) _ IH]; [reflexivity|]. change (w :: vs) with ([w] ++ vs). rewrite HFField.elems_app, map_app, IH. cbn [concat]. f_equal.
  rewrite (proj2 (proj2 (respaced _ ws w expectation_solid R))). clear R. induction G as [|e x l ws H _ IG]; [reflexivity|]. cbn [map]. rewrite (expectation_read e x H), IG. reflexivity.
Qed.
(** The only expectation defined, without regard to case; what the other
    modules test is this. *)
Definition is_continue (e : expectation) : bool := bytes_eqb (lower (ex_name e)) s_100_continue && match ex_value e with None => true | Some _ => false end.
Lemma continue_text e w : Expectation e w -> bytes_eqb (lower w) s_100_continue = is_continue e.
Proof.
  destruct e as [n [v|] ps]; intros (_ & _ & H); unfold is_continue; cbn [ex_name ex_value ex_params] in *; [|destruct H as [_ ->]; rewrite andb_true_r; reflexivity].
  destruct H as (x & u & _ & _ & ->). rewrite andb_false_r. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E.
  assert (I : In EQ s_100_continue) by (rewrite <- E; unfold lower; apply (in_map lower_byte _ EQ); apply in_or_app; left; apply in_or_app; right; left; reflexivity).
  vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
Qed.
Theorem expects_meant es q : ExpectField es (field_values s_expect (req_fields q)) -> (expects q = true <-> exists e, In e es /\ is_continue e = true).
Proof.
  intros H. pose proof (expect_read es _ H) as R. unfold expects, elems_lower. rewrite mem_In.
  assert (L : Forall (fun w => exists e, Expectation e w) (list_elems (field_values s_expect (req_fields q)))).
  { destruct H as (ls & _ & F). clear R. induction F as [|l w ls vs (ws & G & X) _ IH]; [constructor|]. change (w :: vs) with ([w] ++ vs). rewrite HFField.elems_app, (proj2 (proj2 (respaced _ ws w expectation_solid X))).
    apply Forall_app. split; [|exact IH]. clear X. induction G; constructor; eauto. }
  revert es H R L. generalize (list_elems (field_values s_expect (req_fields q))). intros ws es _ R L. subst es. rewrite in_map_iff. split.
  - intros (w & E & I). rewrite Forall_forall in L. destruct (L w I) as (e & X). exists e. split; [apply in_map_iff; exists w; split; [exact (expectation_read e w X)|exact I]|]. rewrite <- (continue_text e w X). apply bytes_eqb_eq. exact E.
  - intros (e & I & C). apply in_map_iff in I as (w & E & I). exists w. split; [|exact I]. rewrite Forall_forall in L. destruct (L w I) as (e' & X). rewrite (expectation_read e' w X) in E. subst e'. apply bytes_eqb_eq. rewrite (continue_text e w X). exact C.
Qed.

(** *** What a server does when it has the head

    [Owed]: an expectation it must act on: not one in an HTTP/1.0
    request, and only if content will follow. *)
Definition Owed (q : request) (content : bool) : Prop := expects q = true /\ 1 <= snd (req_version q) /\ content = true.
Inductive act := Final (r : resp) | Continue | ReadOn | Forward (q' : request).
(** [By r]: the method, the target and the head decide for the answer [r]
    (§10.1.1); [early]: some of the content has come; [old]: the proxy
    believes the next server to be HTTP/1.0 only. *)
Inductive HeadAct (lv : level) (who : option proxy) (old early content : bool) (By : resp -> Prop) (q : request) : act -> Prop :=
| HA_final r : By r -> HeadAct lv who old early content By q (Final r)
| HA_continue : 1 <= snd (req_version q) -> (forall px, who = Some px -> old = true) -> HeadAct lv who old early content By q Continue
| HA_read : who = None -> ~ Owed q content \/ early = true -> HeadAct lv who old early content By q ReadOn
| HA_forward px q' : who = Some px -> FwdReq lv px q q' -> HeadAct lv who old early content By q (Forward q').
(** An origin server does not wait for content it owes a word about. *)
Theorem head_not_waiting lv who old content By q a : HeadAct lv who old false content By q a -> Owed q content -> a <> ReadOn.
Proof. intros H O ->. inversion H as [| |_ [N|N]|]; [exact (N O)|discriminate N]. Qed.
(** An expectation from HTTP/1.0 changes nothing, and gets no 100. *)
Theorem head_old lv old early content By q a : snd (req_version q) = 0 -> HeadAct lv None old early content By q a -> a = ReadOn \/ exists r, a = Final r /\ By r.
Proof. intros V H. inversion H; subst; [eauto|lia|auto|discriminate]. Qed.
(** There is always something it may do. *)
Theorem head_exists lv old early content By q : exists a, HeadAct lv None old early content By q a.
Proof.
  destruct (Nat.eq_dec (snd (req_version q)) 0) as [V|V]; [exists ReadOn; apply HA_read; [reflexivity|left; intros (_ & H & _); lia]|exists Continue; apply HA_continue; [lia|discriminate]].
Qed.
(** A 100 is a legal prelude: the final answer is still to come, and is
    as legal after it as it was alone (§15.2). *)
Definition continue_resp : response := mkResponse (1, 1) 100 [] [] [] [].
Theorem continue_then q w : 1 <= snd (req_version q) -> server_ok q [w] = true -> server_ok q [continue_resp; w] = true /\ server_ok q [continue_resp] = false.
Proof.
  intros V H. split; [|reflexivity]. unfold server_ok in *. cbn [shape_ok forallb existsb] in *. rewrite !andb_true_r in H. rewrite !andb_true_iff in H. destruct H as [[H1 H2] _].
  assert (C : one_ok q continue_resp = true). { unfold one_ok. apply Nat.leb_le in V. rewrite V. unfold rser_ok, rframe_ok, bodiless, no_cl, tunnel, no_body. destruct (bytes_eqb (req_method q) s_CONNECT), (bytes_eqb (req_method q) s_HEAD); vm_compute; reflexivity. }
  rewrite C, H1, H2. cbn. rewrite orb_true_r. reflexivity.
Qed.

(** *** The client

    A 100-continue only with content, and a 417 is met by asking again
    without it: [ClientReq.client_ok], [HFAgent.retry_417].  Whoever will
    wait must say so, and SHOULD NOT wait for ever. *)
Record waiting := mkWaiting { wt_waits : bool; wt_forever : bool }.
Definition WaitOk (lv : level) (q : request) (w : waiting) : Prop :=
  (wt_waits w = true -> expects q = true) /\ (lv = Should -> wt_forever w = false).
Theorem expect_has_content lv c q w : HFClient.ClientReq lv c q -> WaitOk lv q w -> wt_waits w = true -> req_body q <> [].
Proof.
  intros (O & _) [W _] E N. specialize (W E). unfold client_ok in O. cbv zeta in O. rewrite !andb_true_iff in O. destruct O as [[_ O] _]. unfold expects in W. rewrite W, N in O. discriminate O.
Qed.
(** An expectation of another kind MAY be answered with 417. *)
Theorem unknown_refused es q f : ExpectField es (field_values s_expect (req_fields q)) -> (exists e, In e es /\ is_continue e = false) -> f_sit f SExpectation -> Holds f q (situation_of 417).
Proof.
  intros F (e & I & _) S. cbn. split; [exact S|]. unfold present. intros E. apply expect_read in F. rewrite E in F. cbn in F. subst es. destruct I.
Qed.

(** ** From (HF72, §10.1.2) *)
Section From.
Variable Mailbox : bytes -> Prop.        (* the "mailbox" of RFC 5322 *)
Definition s_from : bytes := B "from".
(** [fr_mail]: the address its user configured, or the one of whoever
    runs the robot. *)
Record sender := mkSender { fr_robot : bool; fr_mail : option bytes }.
Definition FromOk (lv : level) (u : sender) (q : request) : Prop :=
  (field_values s_from (req_fields q) = [] \/ exists w, field_values s_from (req_fields q) = [w] /\ Mailbox w) /\
  (lv = Should -> fr_mail u = None -> field_values s_from (req_fields q) = []) /\
  (lv = Should -> fr_robot u = true -> forall w, fr_mail u = Some w -> field_values s_from (req_fields q) = [w]).
Theorem from_exists u q : field_values s_from (req_fields q) = [] -> (forall w, fr_mail u = Some w -> Mailbox w) ->
  exists q', Differs [s_from] q q' /\ FromOk Should u q'.
Proof.
  intros N M. destruct (fr_mail u) as [w|] eqn:E.
  - exists (with_field (B "From") w q). split; [exact (with_field_differs (B "From") w q)|]. assert (V : field_values s_from (req_fields (with_field (B "From") w q)) = [w]) by (rewrite with_field_values; reflexivity).
    unfold FromOk. rewrite V, E. split; [right; exists w; auto|]. split; [discriminate|]. intros _ _ x X. injection X as ->. reflexivity.
  - exists q. split; [repeat split|]. unfold FromOk. rewrite E. split; [left; exact N|]. split; [auto|discriminate].
Qed.
End From.
(** A server SHOULD NOT use it to decide on access: its verdict is the
    same whatever stands there. *)
Definition Blind (g : guard) (n : bytes) : Prop := forall q q', Differs [n] q q' -> gd_judge g q = gd_judge g q'.
Theorem blind_access lv pl g n q q' r : Blind g n -> (forall c, gd_fits g q c -> gd_fits g q' c) -> Differs [n] q q' -> Challenged lv pl g q r -> Challenged lv pl g q' r.
Proof.
  intros BL FT D [(l & C & F) O A R]. pose proof (BL q q' D) as E. constructor; rewrite <- ?E; auto.
  exists l. split; [exact C|]. intros S. destruct (F S) as (c & I & G). eauto.
Qed.
Example door_blind : Blind door s_from.
Proof. intros q q' (_ & _ & _ & H). cbn [door gd_judge]. rewrite H; [reflexivity|]. intros [E|[]]. discriminate E. Qed.

(** ** Referer (HF72, §10.1.3)

      Referer = absolute-URI / partial-URI *)
Definition s_referer : bytes := B "referer".
Definition partial_URI : rule := RSeq relative_part opt_query.
Definition about_blank : bytes := B "about:blank".
(** Where the user agent got the target URI from.  [sr_secure]: it was
    accessed with a secure protocol; [sr_allows]: it explicitly allows
    Referer to be sent. *)
Inductive source := NoUri | From (u : uref) (secure allows : bool).
Definition path_query (u : uref) : bytes := u_path u ++ pre [x3f] (u_qry u).
(** The reference [w], read against the target [t], is [u] or [u] with its
    end cut off; without its fragment and its userinfo. *)
Definition Refers (t u : uref) (w : bytes) : Prop :=
  let v := resolve t (parse_ref w) in
  (matches absolute_URI w \/ matches partial_URI w) /\ u_frag (parse_ref w) = None /\ (forall a, u_auth (parse_ref w) = Some a -> a_user (parse_auth a) = None) /\
  SameOrigin v u /\ exists z, path_query u = path_query v ++ z.
Definition is_https (u : uref) : bool := match u_sch u with Some s => match scheme_of s with Some Https => true | _ => false end | None => false end.
Record RefererOk (lv : level) (src : source) (t : uref) (vs : list bytes) : Prop := mkRefererOk {
  rf_value : vs = [] \/ exists w, vs = [w] /\ match src with NoUri => w = about_blank | From u _ _ => Refers t u w end;
  rf_secret : forall u a, src = From u true a -> is_https t = false -> vs = [];
  rf_other : lv = Should -> forall u, src = From u true false -> ~ SameOrigin u t -> vs = []
}.
Theorem referer_obeys a b src t vs : obeys a b -> RefererOk a src t vs -> RefererOk b src t vs.
Proof. intros O []. destruct (obeys_facts a b O) as (_ & _ & F). constructor; eauto. Qed.
(** Nothing of a page read over a secure connection goes out in the
    clear, not even its origin. *)
Theorem secure_stays lv u a t vs : RefererOk lv (From u true a) t vs -> vs <> [] -> is_https t = true.
Proof. intros [_ H _] N. destruct (is_https t) eqn:E; [reflexivity|]. destruct (N (H u a eq_refl eq_refl)). Qed.
(** Leaving it out is always allowed; so a user agent can always be
    right. *)
Theorem referer_silent lv src t : RefererOk lv src t [].
Proof. constructor; [left|intros _ _ _ _|intros _ _ _ _]; reflexivity. Qed.
Definition same_origin (u v : uref) : bool := match origin_of u, origin_of v with Some a, Some b => if origin_eq_dec a b then true else false | _, _ => false end.
Lemma same_origin_iff u v : same_origin u v = true <-> SameOrigin u v.
Proof.
  unfold same_origin, SameOrigin. destruct (origin_of u) as [a|]; [|split; [discriminate|intros (o & E & _); discriminate E]]. destruct (origin_of v) as [b|]; [|split; [discriminate|intros (o & _ & E); discriminate E]].
  destruct (origin_eq_dec a b) as [->|N]; [split; eauto|split; [discriminate|intros (o & E1 & E2); congruence]].
Qed.
(** One that sends all it may. *)
Definition bare_uri (u : uref) : uref :=
  mkRef (u_sch u) (match u_auth u with Some a => Some (print_hp (a_host (parse_auth a)) (a_port (parse_auth a))) | None => None end) (u_path u) (u_qry u) None.
Definition referer_made (src : source) (t : uref) : list bytes :=
  match src with
  | NoUri => []
  | From u sec al => if sec && (negb (is_https t) || (negb al && negb (same_origin u t))) then [] else [print_ref (bare_uri u)]
  end.
Lemma bare_http ui u : HttpUri ui u -> HttpUri false (bare_uri u) /\ SameOrigin (bare_uri u) u.
Proof.
  intros [(s & sc & S1 & S2) (a & A1 & A2 & A3 & _) P Q]. unfold bare_uri. rewrite A1.
  assert (O : AuthOk (mkAuth None (a_host (parse_auth a)) (a_port (parse_auth a)))) by (destruct A2 as [X Y Z]; constructor; [exact I|exact Y|exact Z]).
  pose proof (parse_print_auth _ O) as PP. unfold print_auth in PP. cbn [a_user a_host a_port List.app] in PP.
  split.
  - constructor; cbn [u_sch u_auth u_path u_qry]; [exists s, sc; auto| |exact P|exact Q]. eexists. split; [reflexivity|]. rewrite PP. split; [exact O|]. split; [exact A3|reflexivity].
  - unfold SameOrigin, origin_of. cbn [u_sch u_auth]. rewrite S1, S2, A1, PP. cbn [a_host a_port]. eexists. split; reflexivity.
Qed.
Lemma scheme_text s sc : scheme_of s = Some sc -> matches scheme_r s.
Proof.
  intros H. apply scheme_of_iff in H. assert (N : s <> []) by (intros ->; destruct sc; discriminate H).
  assert (F : Forall (fun b => matchb ALPHA [b] = true) s).
  { apply Forall_forall. intros b I. assert (J : In (lower_byte b) (lower s)) by (apply in_map; exact I). rewrite H in J.
    assert (K : In (lower_byte b) [x68; x74; x70; x73]) by (destruct sc; cbn in J; cbn; tauto). clear -K. destruct b; vm_compute in K; try reflexivity; exfalso; repeat (destruct K as [K|K]; [discriminate K|]); exact K. }
  destruct F as [|b s B F]; [congruence|]. change (b :: s) with ([b] ++ s). apply MSeq; [apply matchb_spec; exact B|]. clear -F. induction F as [|c s C _ IH]; [constructor|]. change (c :: s) with ([c] ++ s). apply MStarCons; [|exact IH].
  apply MAltL. apply matchb_spec. exact C.
Qed.
Lemma http_absolute ui v : HttpUri ui v -> u_frag v = None -> matches absolute_URI (print_ref v).
Proof.
  intros [(s & sc & S1 & S2) (a & A & AO & _) P Q] F. unfold print_ref. rewrite S1, A, F. cbn [pre]. rewrite app_nil_r, <- app_assoc. apply MSeq; [exact (scheme_text s sc S2)|]. apply MSeq; [apply char_matches; reflexivity|].
  rewrite app_assoc. apply MSeq; [|apply query_part; eauto]. apply MAltL. rewrite <- app_assoc. apply MSeq; [apply matchb_spec; reflexivity|]. apply MSeq; [apply authority_iff; exact AO|exact P].
Qed.
(** Wherever the page was read and whatever it allows, this obeys; for a
    page whose URI has no dot segments left, as it is after resolution. *)
Theorem referer_made_ok ui u sec al t : HttpUri ui u -> remove_dots (u_path u) = u_path u -> RefererOk Should (From u sec al) t (referer_made (From u sec al) t).
Proof.
  intros H D. destruct (bare_http ui u H) as [HB SO]. unfold referer_made. destruct (sec && _) eqn:E; [apply referer_silent|]. constructor.
  - right. exists (print_ref (bare_uri u)). split; [reflexivity|]. unfold Refers. rewrite (parse_print _ (http_uwf false _ HB)).
    destruct H as [(s & sc & S1 & S2) _ _ _]. assert (R : resolve t (bare_uri u) = bare_uri u) by (apply (absolute_unchanged t _ s); [exact S1|exact D]). rewrite R.
    split; [left; exact (http_absolute false _ HB eq_refl)|]. split; [reflexivity|]. split; [|split; [exact SO|exists []; symmetry; apply app_nil_r]].
    destruct HB as [_ (a & A & _ & _ & UN) _ _]. intros b X. rewrite A in X. injection X as <-. exact (UN eq_refl).
  - intros x a X T. injection X as <- -> <-. rewrite T in E. discriminate E.
  - intros _ x X N. injection X as <- -> ->. destruct (same_origin u t) eqn:Y; [apply same_origin_iff in Y; destruct (N Y)|]. cbn in E. rewrite orb_true_r in E. discriminate E.
Qed.
(** The user's password and the fragment never show, whichever way it is
    written. *)
Theorem referer_clean lv u sec al t vs w : RefererOk lv (From u sec al) t vs -> In w vs -> u_frag (parse_ref w) = None /\ (forall a, u_auth (parse_ref w) = Some a -> a_user (parse_auth a) = None) /\ SameOrigin (resolve t (parse_ref w)) u.
Proof. intros [[->|(x & -> & R)] _ _] I; [destruct I|]. destruct I as [<-|[]]. destruct R as (_ & F & A & S & _). auto. Qed.
(** The scheme and the host, whatever the port. *)
Definition SameSchemeHost (u v : uref) : Prop := exists a b, origin_of u = Some a /\ origin_of v = Some b /\ o_scheme a = o_scheme b /\ o_host a = o_host b.
Theorem same_origin_weaker u v : SameOrigin u v -> SameSchemeHost u v.
Proof. intros (o & U & V). exists o, o. auto. Qed.
Theorem other_port : let u := parse_ref (B "http://h.example:8080/") in let v := parse_ref (B "http://H.example/") in SameSchemeHost u v /\ ~ SameOrigin u v.
Proof.
  cbv zeta. split; [eexists; eexists; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; reflexivity|].
  intros S. apply same_origin_iff in S. vm_compute in S. discriminate S.
Qed.
(** An intermediary SHOULD leave it alone where it shares the scheme and
    host of the target URI, which it finds in the request; a relative
    reference always does.  There it protects against forged requests. *)
Definition RefererKept (lv : level) (cx : inbound) (q q' : request) : Prop :=
  lv = Should -> forall t w, target_of cx q = Some t -> field_values s_referer (req_fields q) = [w] -> SameSchemeHost (resolve t (parse_ref w)) t -> field_values s_referer (req_fields q') = [w].
Theorem referer_forwarded lv px cx q q' : FwdReq lv px q q' -> px_blocks px s_referer = false -> ~ In s_referer (conn_options (req_fields q)) -> RefererKept lv cx q q'.
Proof.
  intros F N C _ t w _ V _. rewrite <- V. apply (fq_fields _ _ _ _ F). split; [exact C|]. split; [|split; [|exact N]]; intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I.
Qed.
Example referer_examples : let u := parse_ref (B "https://me:pw@h.example/a/b?q#f") in
  referer_made (From u true true) (parse_ref (B "https://other/")) = [B "https://h.example/a/b?q"] /\ referer_made (From u true false) (parse_ref (B "https://other/")) = [] /\
  referer_made (From u true true) (parse_ref (B "http://h.example/")) = [] /\ referer_made (From u true false) (parse_ref (B "https://H.example:443/c")) = [B "https://h.example/a/b?q"].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** User-Agent and Server (HF72, HF75, §10.1.5, §10.2.4)

      product *( RWS ( product / comment ) ),  product = token [ "/" product-version ] *)
Inductive part := Product (name : bytes) (version : option bytes) | Note (c : bytes).
Definition PartText (p : part) (w : bytes) : Prop :=
  match p with
  | Product n None => matches token n /\ w = n
  | Product n (Some v) => matches token n /\ matches token v /\ w = n ++ SLASH :: v
  | Note c => Comment c /\ w = c
  end.
Inductive Parts : list part -> bytes -> Prop :=
| Pt_nil : Parts [] []
| Pt_cons o p x l u : matches RWS o -> PartText p x -> Parts l u -> Parts (p :: l) (o ++ x ++ u).
Definition Software (l : list part) (w : bytes) : Prop :=
  match l with Product n v :: l => exists x u, PartText (Product n v) x /\ Parts l u /\ w = x ++ u | _ => False end.
(** White space separates, but not inside a comment. *)
Fixpoint ssplit (d : nat) (e : bool) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: r =>
      match d with
      | 0 => if is_sp_htab b then [] :: ssplit 0 false r else cons_hd b (ssplit (if byte_eqb b OPEN then 1 else 0) false r)
      | S d' => cons_hd b (if e then ssplit d false r else if byte_eqb b BSL then ssplit d true r else if byte_eqb b OPEN then ssplit (S d) false r
                           else if byte_eqb b CLOSE then ssplit d' false r else ssplit d false r)
      end
  end.
Definition read_part (w : bytes) : part :=
  match w with
  | b :: _ => if byte_eqb b OPEN then Note w else match split_first SLASH w with Some (n, v) => Product n (Some v) | None => Product w None end
  | [] => Product [] None end.
Definition read_software (w : bytes) : list part := map read_part (filter (fun u => negb (is_nil u)) (ssplit 0 false w)).
Lemma inner_ssplit v : Inner v -> forall d u, ssplit (S d) false (v ++ u) = onto v (ssplit (S d) false u).
Proof.
  induction 1 as [|b v M _ IH|b v M _ IH|v w _ IH1 _ IH2]; intros d u; [reflexivity|..].
  - destruct (ctext_plain b M) as (A & C & D). cbn [List.app ssplit]. rewrite A, C, D, IH. reflexivity.
  - cbn [List.app ssplit]. change (byte_eqb BSL BSL) with true. cbv iota. rewrite IH. reflexivity.
  - rewrite <- !app_comm_cons, <- app_assoc. cbn [ssplit]. change (byte_eqb OPEN BSL) with false. change (byte_eqb OPEN OPEN) with true. cbv iota. rewrite IH1.
    change ((CLOSE :: w) ++ u) with (CLOSE :: w ++ u). cbn [ssplit]. change (byte_eqb CLOSE BSL) with false. change (byte_eqb CLOSE OPEN) with false. change (byte_eqb CLOSE CLOSE) with true. cbv iota.
    rewrite IH2. cbn [onto fold_right]. fold (onto (v ++ CLOSE :: w) (ssplit (S d) false u)). rewrite onto_app. reflexivity.
Qed.
Lemma part_ssplit p x u : PartText p x -> ssplit 0 false (x ++ u) = onto x (ssplit 0 false u) /\ x <> [] /\ read_part x = p.
Proof.
  assert (K : forall x, Forall (fun b => negb (is_sp_htab b) && negb (byte_eqb b OPEN) = true) x -> ssplit 0 false (x ++ u) = onto x (ssplit 0 false u)).
  { induction 1 as [|b y H _ IH]; [reflexivity|]. cbn [List.app ssplit]. apply andb_true_iff in H as [A C]. apply negb_true_iff in A, C. rewrite A, C, IH. reflexivity. }
  assert (T : forall t, matches token t -> Forall (fun b => negb (is_sp_htab b) && negb (byte_eqb b OPEN) = true) t) by (intros t; apply alpha_ok_sound; vm_compute; reflexivity).
  assert (R : forall t r, matches token t -> read_part (t ++ r) = match split_first SLASH (t ++ r) with Some (n, v) => Product n (Some v) | None => Product (t ++ r) None end).
  { intros t r M. pose proof (T t M) as F. destruct F as [|b t H _]; [apply matchb_spec in M; discriminate M|]. cbn [List.app read_part]. apply andb_true_iff in H as [_ H]. apply negb_true_iff in H. rewrite H. reflexivity. }
  assert (NE : forall t, matches token t -> t <> []) by (intros t M ->; apply matchb_spec in M; discriminate M).
  destruct p as [n [v|]|c]; cbn [PartText].
  - intros (N & V & ->). split; [apply K, Forall_app; split; [exact (T n N)|constructor; [reflexivity|exact (T v V)]]|]. split; [intros X; apply (NE n N); destruct n; [reflexivity|discriminate X]|].
    rewrite (R n _ N), split_first_app; [reflexivity|]. apply (no_char SLASH token); [vm_compute; reflexivity|exact N].
  - intros [N ->]. split; [exact (K n (T n N))|]. split; [exact (NE n N)|]. rewrite <- (app_nil_r n) at 1. rewrite (R n [] N), app_nil_r. destruct (split_first SLASH n) as [[a r]|] eqn:E; [|reflexivity].
    exfalso. apply split_first_spec in E. apply (no_char SLASH token n); [vm_compute; reflexivity|exact N|]. rewrite E. apply in_or_app. right. left. reflexivity.
  - intros [(v & V & ->) ->]. split; [|split; [discriminate|reflexivity]]. rewrite <- app_comm_cons, <- app_assoc. cbn [ssplit]. change (is_sp_htab OPEN) with false. change (byte_eqb OPEN OPEN) with true. cbv iota.
    rewrite (inner_ssplit v V). cbn [List.app ssplit]. change (byte_eqb CLOSE BSL) with false. change (byte_eqb CLOSE OPEN) with false. change (byte_eqb CLOSE CLOSE) with true. cbv iota.
    cbn [onto fold_right]. fold (onto (v ++ [CLOSE]) (ssplit 0 false u)). rewrite onto_app. reflexivity.
Qed.
Lemma blank_ssplit o u : Blank o -> filter (fun u => negb (is_nil u)) (ssplit 0 false (o ++ u)) = filter (fun u => negb (is_nil u)) (ssplit 0 false u).
Proof. induction 1 as [|b o H _ IH]; [reflexivity|]. cbn [List.app ssplit]. rewrite H. cbn [filter is_nil negb]. exact IH. Qed.
Lemma parts_ssplit l u : Parts l u -> exists t, ssplit 0 false u = [] :: t /\ map read_part (filter (fun u => negb (is_nil u)) t) = l.
Proof.
  induction 1 as [|o p x l u O P _ (t & E & R)]; [exists []; auto|]. apply rws_blank in O as [NO BO]. destruct BO as [|b o H BO]; [congruence|]. cbn [List.app ssplit]. rewrite H. eexists. split; [reflexivity|].
  rewrite (blank_ssplit o _ BO). destruct (part_ssplit p x u P) as (S1 & N & RP). rewrite S1, E, onto_cons, app_nil_r. cbn [filter]. destruct x; [congruence|]. cbn [is_nil negb map]. rewrite RP, R. reflexivity.
Qed.
Theorem software_read l w : Software l w -> read_software w = l.
Proof.
  destruct l as [|[n v|c] l]; [intros []| |intros []]. intros (x & u & P & T & ->). unfold read_software. destruct (part_ssplit _ x u P) as (S1 & N & RP). destruct (parts_ssplit l u T) as (t & E & R).
  rewrite S1, E, onto_cons, app_nil_r. cbn [filter]. destruct x; [congruence|]. cbn [is_nil negb map]. rewrite RP, R. reflexivity.
Qed.
Corollary software_one l l' w : Software l w -> Software l' w -> l = l'.
Proof. intros A C. apply software_read in A, C. congruence. Qed.
Definition part_text (p : part) : bytes := match p with Product n (Some v) => n ++ SLASH :: v | Product n None => n | Note c => c end.
Definition software_text (l : list part) : bytes := match l with p :: l => part_text p ++ flat_map (fun p => SP :: part_text p) l | [] => [] end.
Definition part_ok (p : part) : Prop := match p with Product n v => matches token n /\ match v with Some v => matches token v | None => True end | Note c => Comment c end.
Theorem software_written n v l : Forall part_ok (Product n v :: l) -> Software (Product n v :: l) (software_text (Product n v :: l)).
Proof.
  assert (P : forall p, part_ok p -> PartText p (part_text p)) by (intros [m [y|]|c]; cbn; tauto).
  intros F. inversion F as [|? ? F1 F2]; subst. exists (part_text (Product n v)), (flat_map (fun p => SP :: part_text p) l). split; [exact (P _ F1)|]. split; [|reflexivity].
  clear F F1. induction F2 as [|p l H _ IH]; [constructor|]. cbn [flat_map]. change (SP :: part_text p) with ([SP] ++ part_text p). rewrite <- app_assoc. constructor; [apply matchb_spec; reflexivity|exact (P p H)|exact IH].
Qed.
Example software_example : read_software (B "CERN-LineMode/2.15 (a b (c) \) d)	libwww/2.17b3") = [Product (B "CERN-LineMode") (Some (B "2.15")); Note (B "(a b (c) \) d)"); Product (B "libwww") (Some (B "2.17b3"))].
Proof. vm_compute. reflexivity. Qed.
(** Sent with each request unless the user agent is configured not to.
    What a part is for is for its maker to say: [ad], it is advertising
    or other nonessential information, never allowed; [need], it is as
    fine as identifying the software takes. *)
Definition Identifies (lv : level) (ad need : part -> Prop) (l : list part) : Prop := Forall (fun p => ~ ad p) l /\ (lv = Should -> Forall need l).
Definition s_user_agent : bytes := B "user-agent".
Definition UserAgentOk (lv : level) (silent : bool) (ad need : part -> Prop) (q : request) : Prop :=
  (field_values s_user_agent (req_fields q) = [] \/ exists w l, field_values s_user_agent (req_fields q) = [w] /\ Software l w /\ Identifies lv ad need l) /\
  (lv = Should -> silent = false -> field_values s_user_agent (req_fields q) <> []).

(** ** TE (HF73, §10.1.4)

      t-codings = "trailers" / ( transfer-coding [ weight ] )
      weight = OWS ";" OWS "q=" qvalue

    [tc_weight]: in thousandths; none stands for 1.  Nothing here forbids
    a parameter named "q": RFC 9112 §7.3 only says that no transfer coding
    SHOULD be registered with one, because of the weight.  So a text may
    have two readings ([q_ambiguous]); it has one if the codings in it
    have no such parameter ([NoQ], [tcoding_read]), as those of a registry
    that follows that rule ([registered_no_q]). *)
Record tcoding := mkTc { tc_name : bytes; tc_params : list (bytes * bytes); tc_weight : option nat }.
Definition digits3 : rule := RSeq (ROpt DIGIT) (RSeq (ROpt DIGIT) (ROpt DIGIT)).
Definition qvalue : rule :=
  RAlt (RSeq (RChar x30) (ROpt (RSeq (RChar x2e) digits3)))
       (RSeq (RChar x31) (ROpt (RSeq (RChar x2e) (RSeq (ROpt (RChar x30)) (RSeq (ROpt (RChar x30)) (ROpt (RChar x30))))))).
Definition read_q (v : bytes) : nat :=
  match v with
  | b :: r => if byte_eqb b x31 then 1000 else match r with _ :: ds => decimal_value (firstn 3 (ds ++ [x30; x30; x30])) | [] => 0 end
  | [] => 0 end.
Definition is_q (n : bytes) : bool := bytes_eqb (lower n) (B "q").
Inductive TCoding : tcoding -> bytes -> Prop :=
| TC_plain n ps qs u : matches token n -> Forall2 (fun nv p => BadParam (fst nv) (snd nv) p) ps qs -> More SEMI (fun p => exists n v, BadParam n v p) qs u ->
    TCoding (mkTc n ps None) (n ++ u)
| TC_weight n ps qs k v u : matches token n -> Forall2 (fun nv p => BadParam (fst nv) (snd nv) p) ps qs -> is_q k = true -> matches qvalue v ->
    More SEMI (fun p => exists n v, BadParam n v p) (qs ++ [k ++ EQ :: v]) u -> TCoding (mkTc n ps (Some (read_q v))) (n ++ u).
Definition NoQ (t : tcoding) : Prop := Forall (fun nv => is_q (fst nv) = false) (tc_params t).
(** The reader takes a last parameter "q" for the weight. *)
Definition split_weight (l : list (bytes * bytes)) : list (bytes * bytes) * option nat :=
  match rev l with nv :: r => if is_q (fst nv) then (rev r, Some (read_q (snd nv))) else (l, None) | [] => (l, None) end.
Definition read_tcoding (w : bytes) : tcoding :=
  match pieces (qsplit SEMI false false w) with n :: ps => let (l, q) := split_weight (map read_bad_param ps) in mkTc n l q | [] => mkTc [] [] None end.
Lemma qvalue_token v : matches qvalue v -> matches token v.
Proof.
  intros M. apply token_of_all; [intros ->; apply matchb_spec in M; discriminate M|]. exact (alpha_ok_sound (fun b => matchb tchar [b]) qvalue v ltac:(vm_compute; reflexivity) M).
Qed.
Lemma weight_param k v : is_q k = true -> matches qvalue v -> BadParam k v (k ++ EQ :: v).
Proof.
  intros K V. apply param_bad. split; [|exists v; split; [left; split; [exact (qvalue_token v V)|reflexivity]|reflexivity]].
  apply bytes_eqb_eq in K. destruct k as [|c [|d k]]; try discriminate K. apply matchb_spec. injection K as K. destruct c; vm_compute in K; first [discriminate K|vm_compute; reflexivity].
Qed.
Theorem tcoding_read t w : TCoding t w -> NoQ t -> read_tcoding w = t.
Proof.
  assert (R : forall n qs u, matches token n -> More SEMI (fun p => exists n v, BadParam n v p) qs u -> pieces (qsplit SEMI false false (n ++ u)) = n :: qs).
  { intros n qs u N M. apply (recv_reads SEMI (fun p => matches token p \/ exists n v, BadParam n v p)); [intros p [T|(a & b & H)]; [exact (proj2 (solid_token p T))|exact (param_solid_semi a b p H)]|reflexivity|reflexivity|].
    apply R_first; [left; exact N|]. eapply tail_mono; [|exact (more_tail _ _ _ _ M)]. auto. }
  assert (G : forall ps qs, Forall2 (fun nv p => BadParam (fst nv) (snd nv) p) ps qs -> map read_bad_param qs = ps).
  { induction 1 as [|[a b] p ps qs H _ IH]; [reflexivity|]. cbn [map]. rewrite (proj1 (bad_white_space _ _ _ H)), IH. reflexivity. }
  intros [n ps qs u N F M|n ps qs k v u N F K V M] Q; unfold read_tcoding, NoQ in *; cbn [tc_params] in Q; rewrite (R _ _ _ N M); pose proof (G ps qs F) as G1.
  - rewrite G1. unfold split_weight. destruct (rev ps) as [|nv r] eqn:E; [reflexivity|]. assert (I : In nv ps) by (apply in_rev; rewrite E; left; reflexivity).
    rewrite Forall_forall in Q. rewrite (Q nv I). reflexivity.
  - rewrite map_app, G1. cbn [map]. rewrite (proj1 (bad_white_space _ _ _ (weight_param k v K V))). unfold split_weight. rewrite rev_app_distr. cbn [rev List.app fst snd]. rewrite K, rev_involutive. reflexivity.
Qed.
Corollary tcoding_one t t' w : TCoding t w -> TCoding t' w -> NoQ t -> NoQ t' -> t = t'.
Proof. intros A C N N'. apply tcoding_read in A, C; congruence. Qed.
(** [reg c n]: the coding named [c] is registered with a parameter named
    [n].  What the codings are is an external contract. *)
Definition RegistryOk (lv : level) (reg : bytes -> bytes -> Prop) : Prop := lv = Should -> forall c n, reg c n -> is_q n = false.
Definition Registered (reg : bytes -> bytes -> Prop) (t : tcoding) : Prop := Forall (fun nv => reg (lower (tc_name t)) (fst nv)) (tc_params t).
Theorem registered_no_q reg t : RegistryOk Should reg -> Registered reg t -> NoQ t.
Proof. intros O R. eapply Forall_impl; [|exact R]. intros nv H. exact (O eq_refl _ _ H). Qed.
(** Without that, "x;q=1" is a coding with a parameter, or one with a
    weight. *)
Theorem q_ambiguous : let w := B "x;q=1" in TCoding (mkTc (B "x") [(B "q", B "1")] None) w /\ TCoding (mkTc (B "x") [] (Some 1000)) w /\ read_tcoding w = mkTc (B "x") [] (Some 1000).
Proof.
  cbv zeta. assert (N : matches token (B "x")) by (apply matchb_spec; vm_compute; reflexivity). assert (V : matches qvalue (B "1")) by (apply matchb_spec; vm_compute; reflexivity).
  assert (P : BadParam (B "q") (B "1") (B "q=1")) by exact (weight_param (B "q") (B "1") eq_refl V).
  assert (M : More SEMI (fun p => exists n v, BadParam n v p) [B "q=1"] (B ";q=1")) by (apply (M_elem SEMI _ [] [] (B "q=1") [] []); [constructor|constructor|exists (B "q"), (B "1"); exact P|constructor]).
  split; [exact (TC_plain (B "x") [(B "q", B "1")] [B "q=1"] (B ";q=1") N ltac:(constructor; [exact P|constructor]) M)|]. split; [exact (TC_weight (B "x") [] [] (B "q") (B "1") (B ";q=1") N (Forall2_nil _) eq_refl V M)|vm_compute; reflexivity].
Qed.
Theorem weight_bound v : matches qvalue v -> read_q v <= 1000.
Proof.
  intros M. apply alt_inv in M as [M|M]; apply seq_inv in M as (a & r & -> & A & M); apply char_is in A; subst a; [|cbn; lia]. cbn [List.app read_q]. change (byte_eqb x30 x31) with false. cbv iota.
  destruct r as [|c ds]; [lia|]. assert (D : Forall (fun b => bnat b - 48 <= 9) ds).
  { apply opt_matches in M as [M|M]; [discriminate M|]. apply seq_inv in M as (x & y & E & X & Y). apply char_is in X. subst x. injection E as -> ->.
    pose proof (alpha_ok_sound (fun b => bnat b - 48 <=? 9) digits3 y ltac:(vm_compute; reflexivity) Y) as F. eapply Forall_impl; [|exact F]. intros b H. apply Nat.leb_le. exact H. }
  assert (F : Forall (fun b => bnat b - 48 <= 9) (ds ++ [x30; x30; x30])) by (apply Forall_app; split; [exact D|repeat constructor; vm_compute; lia]).
  destruct (ds ++ [x30; x30; x30]) as [|x [|y [|z k]]] eqn:E; try (apply (f_equal (@length byte)) in E; rewrite length_app in E; cbn in E; lia).
  inversion F as [|? ? F1 F']; subst. inversion F' as [|? ? F2 F'']; subst. inversion F'' as [|? ? F3 _]; subst. cbn [firstn]. unfold decimal_value. cbn [fold_left]. lia.
Qed.
Lemma tcoding_solid w : (exists t, TCoding t w) -> trim w = w -> Solid COMMA w.
Proof.
  intros (t & H) T. destruct H as [n ps qs u N _ M|n ps qs k v u N _ _ _ M]; (apply solid_member; [exact N| |exact T]); exact (tail_whole _ _ u param_whole (more_tail _ _ _ _ M)).
Qed.
Definition TeMember (w : bytes) : Prop := (exists t, TCoding t w) /\ trim w = w.
Definition TeField (ts : list tcoding) (vs : list bytes) : Prop :=
  exists ls, concat ls = ts /\ Forall2 (fun l w => exists ws, Forall2 (fun t x => TCoding t x /\ trim x = x) l ws /\ Recv COMMA TeMember ws w) ls vs.
(** A sender writes no bad white space either. *)
Definition TeStrict (w : bytes) : Prop := TeMember w /\ exists n qs u, matches token n /\ More SEMI (fun p => exists a b, Param a b p) qs u /\ w = n ++ u.
Definition TeSent (ts : list tcoding) (vs : list bytes) : Prop := TeField ts vs /\ SentLines TeStrict vs.
Definition read_te (vs : list bytes) : list tcoding := map read_tcoding (list_elems vs).
Lemma te_elems ts vs : TeField ts vs -> Forall2 TCoding ts (list_elems vs).
Proof.
  intros (ls & <- & F). induction F as [|l w ls vs (ws & G & R) _ IH]; [constructor|]. change (w :: vs) with ([w] ++ vs). rewrite HFField.elems_app. cbn [concat]. apply Forall2_app; [|exact IH].
  rewrite (proj2 (proj2 (respaced _ ws w (fun x H => tcoding_solid x (proj1 H) (proj2 H)) R))). clear R. induction G as [|t x l ws [H _] _ IG]; constructor; assumption.
Qed.
Theorem te_read ts vs : TeField ts vs -> Forall NoQ ts -> read_te vs = ts.
Proof.
  intros H N. apply te_elems in H. unfold read_te. induction H as [|t w ts ws T _ IH]; [reflexivity|]. inversion N as [|? ? N1 N2]; subst. cbn [map]. rewrite (tcoding_read t w T N1), (IH N2). reflexivity.
Qed.
(** What the client declares: that trailer fields will be kept, and which
    transfer codings it can take.  "chunked" needs no saying; weight 0 is
    a refusal (RFC 9112 §7.4). *)
Definition says_trailers (t : tcoding) : bool := bytes_eqb (lower (tc_name t)) s_trailers && is_nil_list (tc_params t) && match tc_weight t with None => true | Some _ => false end.
Definition te_takes (ts : list tcoding) (c : bytes) : Prop :=
  lower c = s_chunked \/ exists t, In t ts /\ says_trailers t = false /\ lower (tc_name t) = lower c /\ tc_weight t <> Some 0.
(** "q=0": not acceptable (RFC 9110 §12.4.2). *)
Theorem te_refused ts c : (forall t, In t ts -> says_trailers t = false -> lower (tc_name t) = lower c -> tc_weight t = Some 0) -> lower c <> s_chunked -> ~ te_takes ts c.
Proof. intros Z N [C|(t & I & S & E & W)]; [exact (N C)|exact (W (Z t I S E))]. Qed.
Lemma trailers_text t w : TCoding t w -> bytes_eqb (lower w) s_trailers = says_trailers t.
Proof.
  assert (S1 : forall u, ~ In SEMI u \/ bytes_eqb (lower u) s_trailers = false).
  { intros u. destruct (bytes_eqb (lower u) s_trailers) eqn:E; [left|right; reflexivity]. apply bytes_eqb_eq in E. intros I. apply (in_map lower_byte) in I. fold (lower u) in I. rewrite E in I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I. }
  assert (M1 : forall qs u, More SEMI (fun p => exists n v, BadParam n v p) qs u -> qs <> [] -> In SEMI u) by (intros qs u [|o1 o2 e l y _ _ _ _] N; [congruence|apply in_or_app; right; left; reflexivity]).
  intros [n ps qs u N F M|n ps qs k v u N F K V M]; unfold says_trailers; cbn [tc_name tc_params tc_weight].
  - destruct F as [|nv q ps qs X F]; [inversion M; subst; rewrite app_nil_r, !andb_true_r; reflexivity|]. rewrite andb_false_r. destruct (S1 (n ++ u)) as [S|S]; [exfalso; apply S; apply in_or_app; right; apply (M1 _ _ M); discriminate|exact S].
  - rewrite andb_false_r. destruct (S1 (n ++ u)) as [S|S]; [exfalso; apply S; apply in_or_app; right; apply (M1 _ _ M); destruct qs; discriminate|exact S].
Qed.
Theorem te_wants ts q : TeField ts (field_values s_te_n (req_fields q)) -> (wants_trailers (req_fields q) = true <-> exists t, In t ts /\ says_trailers t = true).
Proof.
  intros H. apply te_elems in H. unfold wants_trailers, elems_lower. rewrite mem_In. induction H as [|t w ts ws T _ IH]; [split; [intros []|intros (t & [] & _)]|]. cbn [map]. pose proof (trailers_text t w T) as X. split.
  - intros [E|I]; [exists t; split; [left; reflexivity|]; rewrite <- X, E; reflexivity|]. apply IH in I as (t' & I & S). exists t'. split; [right; exact I|exact S].
  - intros (t' & [<-|I] & S); [left; rewrite S in X; apply bytes_eqb_eq; exact X|right; apply IH; exists t'; auto].
Qed.
(** Sent, it is named in Connection, so nobody forwards it unaware
    ([HFTrailer.own_te] is the proxy's side); "chunked" is not in it. *)
Theorem te_for_one_hop lv c q : HFClient.ClientReq lv c q -> field_values s_te_n (req_fields q) <> [] -> In s_te_n (conn_options (req_fields q)).
Proof.
  intros (O & _) N. unfold client_ok in O. cbv zeta in O. rewrite !andb_true_iff in O. destruct O as [[[[[_ O] _] _] _] _]. apply orb_true_iff in O as [O|O]; [destruct (field_values s_te_n (req_fields q)); [congruence|discriminate O]|apply mem_In; exact O].
Qed.
Example te_examples : read_te [B "trailers, deflate;q=0.5"] = [mkTc (B "trailers") [] None; mkTc (B "deflate") [] (Some 500)] /\
  read_te [B "x ; a = ""1,2"" ;Q=0.05,,trailers"] = [mkTc (B "x") [(B "a", B "1,2")] (Some 50); mkTc (B "trailers") [] None].
Proof. split; vm_compute; reflexivity. Qed.

(** ** All of it in one request

    What a client that says something of its context has to keep, in one
    place: each field is legal as it is sent, and is true of the client
    [u]. *)
Record about_client := mkAboutClient {
  ac_mailbox : bytes -> Prop; ac_sender : sender;
  ac_source : source;
  ac_dest : dest; ac_wide : bool; ac_target : uref;   (* where the request goes, and the URI it is for *)
  ac_conn : inbound;                                   (* what the connection says of the scheme *)
  ac_silent : bool; ac_ad : part -> Prop; ac_need : part -> Prop;
  ac_waiting : waiting
}.
(** The URI [u] speaks of is the one in the request: [HFTargetUri.Sends].
    Straight to the origin server, the scheme is that of the connection;
    a CONNECT has no URI but the one made of the connection. *)
Definition TargetSaid (u : about_client) (q : request) : Prop :=
  if bytes_eqb (req_method q) s_CONNECT then target_of (ac_conn u) q = Some (ac_target u)
  else Sends (ac_dest u) (ac_wide u) (ac_target u) q /\ (ac_dest u = ToOrigin -> forall s, u_sch (ac_target u) = Some s -> scheme_of s = Some (in_scheme (ac_conn u))).
Record RequestContext (lv : level) (c : HFClient.client) (u : about_client) (q : request) : Prop := mkRequestContext {
  rc_client : HFClient.ClientReq lv c q;
  rc_target : TargetSaid u q;
  rc_expect : exists es, ExpectSent es (field_values s_expect (req_fields q));
  rc_wait : WaitOk lv q (ac_waiting u);
  rc_from : FromOk (ac_mailbox u) lv (ac_sender u) q;
  rc_referer : RefererOk lv (ac_source u) (ac_target u) (field_values s_referer (req_fields q));
  rc_te : exists ts, TeSent ts (field_values s_te_n (req_fields q));
  rc_agent : UserAgentOk lv (ac_silent u) (ac_ad u) (ac_need u) q;
  rc_auth : forall pl, pl = at_origin \/ pl = at_proxy -> field_values (pl_gives pl) (req_fields q) = [] \/ exists k w, field_values (pl_gives pl) (req_fields q) = [w] /\ Creds true k w
}.
Lemma https_same u v : Equivalent u v -> is_https u = is_https v.
Proof.
  intros (i & U & V). unfold ident_of, origin_of, is_https in *. destruct (u_sch u) as [s|], (u_auth u) as [x|]; try discriminate U. destruct (u_sch v) as [t|], (u_auth v) as [y|]; try discriminate V.
  destruct (scheme_of s) as [a|], (scheme_of t) as [b|]; try discriminate. assert (H : a = b) by congruence. rewrite H. reflexivity.
Qed.
(** [secure_stays] for the target in the request itself: whoever reads a
    Referer of a page that was read securely finds an https target. *)
Theorem context_secure lv c u q r a : RequestContext lv c u q -> ac_source u = From r true a -> field_values s_referer (req_fields q) <> [] ->
  exists v, target_of (ac_conn u) q = Some v /\ is_https v = true.
Proof.
  intros X E N. pose proof (rc_referer _ _ _ _ X) as R. rewrite E in R. pose proof (secure_stays _ _ _ _ _ R N) as H. pose proof (rc_target _ _ _ _ X) as T. unfold TargetSaid in T.
  destruct (bytes_eqb (req_method q) s_CONNECT); [exists (ac_target u); auto|]. destruct T as [S C]. destruct (target_kept _ _ _ _ (ac_conn u) S C) as (v & V & [Q _] & _). exists v. split; [exact V|].
  rewrite <- (https_same _ _ Q). unfold meant. destruct (ac_wide u && server_wide (req_method q) (ac_target u)); exact H.
Qed.
(** An upload that expects 100-continue, says who sends it and with what,
    names the page it comes from, declares what it can take, and carries
    credentials: every rule at once. *)
Definition context_q : request := mkRequest (B "POST") (B "/a") (1, 1)
  [(B "Host", B "h.example"); (B "Expect", B "100-Continue"); (B "From", B "a@b.example"); (B "Referer", B "https://h.example/p?q"); (B "User-Agent", B "x/1.0 (y)");
   (B "TE", B "trailers, gzip;q=0.5"); (B "Connection", B "TE"); (B "Content-Length", B "2"); (B "Authorization", chal_text [key_c])] (B "hi") [].
Definition context_u (Mailbox : bytes -> Prop) : about_client :=
  mkAboutClient Mailbox (mkSender true (Some (B "a@b.example"))) (From (parse_ref (B "https://me:pw@h.example/p?q#f")) true false) ToOrigin false (parse_ref (B "https://h.example/a"))
    (mkIn None true None) false (fun _ => False) (fun _ => True) (mkWaiting true false).
Theorem context_request (Mailbox : bytes -> Prop) : Mailbox (B "a@b.example") ->
  RequestContext Should door_c (context_u Mailbox) context_q /\ expects context_q = true /\ wants_trailers (req_fields context_q) = true /\ gd_judge door context_q = Accepted.
Proof.
  intros M. split; [|split; [vm_compute; reflexivity|split; vm_compute; reflexivity]]. constructor.
  - split; [vm_compute; reflexivity|]. split; [intros _ I; exfalso; repeat (destruct I as [I|I]; [discriminate I|]); exact I|]. split; [discriminate|]. split; [discriminate|]. left. reflexivity.
  - split; [|intros _ s E; injection E as <-; vm_compute; reflexivity]. constructor; [exists false; apply http_uri_ok_iff; vm_compute; reflexivity| |discriminate].
    exists (B "https"), (B "h.example"). repeat split; vm_compute; reflexivity.
  - assert (E : Expectation (mkExpect (B "100-Continue") None []) (B "100-Continue")) by (split; [apply matchb_spec; vm_compute; reflexivity|split; [reflexivity|split; reflexivity]]).
    pose proof (S_some COMMA (fun w => exists e, Expectation e w) (B "100-Continue") [] [] (ex_intro _ (mkExpect (B "100-Continue") None []) E) (M_nil _ _)) as R. rewrite app_nil_r in R.
    exists [mkExpect (B "100-Continue") None []]. split; [exists [[mkExpect (B "100-Continue") None []]]; split; [reflexivity|]|split; [|left; eexists; reflexivity]]; (constructor; [|constructor]); exists [B "100-Continue"]; [|exact R].
    split; [constructor; [exact E|constructor]|exact (send_recv _ _ _ _ R)].
  - split; [intros _; vm_compute; reflexivity|reflexivity].
  - split; [right; exists (B "a@b.example"); split; [reflexivity|exact M]|]. split; [discriminate|]. intros _ _ w E. injection E as <-. reflexivity.
  - change (field_values s_referer (req_fields context_q)) with (referer_made (From (parse_ref (B "https://me:pw@h.example/p?q#f")) true false) (parse_ref (B "https://h.example/a"))).
    apply (referer_made_ok true); [|vm_compute; reflexivity]. apply http_uri_ok_iff. vm_compute. reflexivity.
  - set (t1 := mkTc (B "trailers") [] None). set (t2 := mkTc (B "gzip") [] (Some (read_q (B "0.5")))).
    assert (N1 : matches token (B "trailers")) by (apply matchb_spec; vm_compute; reflexivity). assert (N2 : matches token (B "gzip")) by (apply matchb_spec; vm_compute; reflexivity).
    assert (V : matches qvalue (B "0.5")) by (apply matchb_spec; vm_compute; reflexivity).
    assert (P : Param (B "q") (B "0.5") (B "q=0.5")) by (split; [apply matchb_spec; vm_compute; reflexivity|exists (B "0.5"); split; [left; split; [exact (qvalue_token _ V)|reflexivity]|reflexivity]]).
    assert (T1 : TCoding t1 (B "trailers")) by (pose proof (TC_plain (B "trailers") [] [] [] N1 (Forall2_nil _) (M_nil _ _)) as X; rewrite app_nil_r in X; exact X).
    assert (T2 : TCoding t2 (B "gzip;q=0.5")).
    { refine (TC_weight (B "gzip") [] [] (B "q") (B "0.5") (B ";q=0.5") N2 (Forall2_nil _) eq_refl V _). apply (M_elem SEMI _ [] [] (B "q=0.5") [] []); [constructor|constructor|exists (B "q"), (B "0.5"); exact (param_bad _ _ _ P)|constructor]. }
    assert (E1 : TeStrict (B "trailers")) by (split; [split; [exists t1; exact T1|reflexivity]|exists (B "trailers"), [], []; split; [exact N1|split; [constructor|reflexivity]]]).
    assert (E2 : TeStrict (B "gzip;q=0.5")).
    { split; [split; [exists t2; exact T2|reflexivity]|]. exists (B "gzip"), [B "q=0.5"], (B ";q=0.5"). split; [exact N2|]. split; [|reflexivity]. apply (M_elem SEMI _ [] [] (B "q=0.5") [] []); [constructor|constructor|exists (B "q"), (B "0.5"); exact P|constructor]. }
    assert (L : forall E : bytes -> Prop, E (B "trailers") -> E (B "gzip;q=0.5") -> Send COMMA E [B "trailers"; B "gzip;q=0.5"] (B "trailers, gzip;q=0.5")).
    { intros E X Y. apply (S_some COMMA E (B "trailers") [B "gzip;q=0.5"] (B ", gzip;q=0.5") X). apply (M_elem COMMA E [] [SP] (B "gzip;q=0.5") [] []); [constructor|repeat constructor|exact Y|constructor]. }
    exists [t1; t2]. split; [exists [[t1; t2]]; split; [reflexivity|]|split; [|left; eexists; reflexivity]]; (constructor; [|constructor]); exists [B "trailers"; B "gzip;q=0.5"]; [|exact (L _ E1 E2)].
    split; [constructor; [split; [exact T1|reflexivity]|constructor; [split; [exact T2|reflexivity]|constructor]]|exact (send_recv _ _ _ _ (L TeMember (proj1 E1) (proj1 E2)))].
  - split; [|intros _ _ X; vm_compute in X; discriminate X]. right. exists (B "x/1.0 (y)"), [Product (B "x") (Some (B "1.0")); Note (B "(y)")]. split; [reflexivity|]. split; [|split; [repeat constructor; intros []|intros _; repeat constructor]].
    assert (C : Comment (B "(y)")) by (exists [x79]; split; [apply (In_text x79 []); [apply matchb_spec; reflexivity|constructor]|reflexivity]).
    refine (software_written (B "x") (Some (B "1.0")) [Note (B "(y)")] _). constructor; [split; apply matchb_spec; reflexivity|constructor; [exact C|constructor]].
  - intros pl [->| ->]; [right|left; reflexivity]. exists key_c, (chal_text [key_c]). split; [reflexivity|exact (proj1 (creds_written key_c key_ok))].
Qed.
