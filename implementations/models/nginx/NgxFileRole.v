(** * DELTA-O94-A, DELTA-O96 (file NgxFileRole): the origin that serves files, as a role

    [NgxFileRun] has the executions of nginx 1.31.10 with the configuration
    that comes with it.  There a response of the handler has some request,
    some answers of the file system and some text; which, is not in the state.
    Here it is: beside the state of [NgxFileRun] each response has an entry in
    a record, with what it was made from ([why]).  The whole is a server in the
    terms of [DMCommon.Service]: it asks of the other end only that octets are
    brought, so nothing here names or supposes a proxy.

    - [role_st]: the connection, the mode, and the record;
    - [whole_step], [whole_role]: each response is given at once.
      [whole_file]: each execution is one of [NgxFileRun], with the same states;
      [whole_all]: each step of [NgxFileRun] is one of these, if the text that
      the handler gave and the text that is well formed are the same one
      ([Tied]).  [NgxFileRun] names the two apart;
    - [role_step], [file_role]: beside these, the steps of [NgxHand], by which
      a response is handed on in pieces while the earlier ones are written.
      [whole_is_role]: nothing is lost.  [planned_whole]: the executions in
      which the pieces of each response are its text are those of
      [whole_role], with what is still to be handed on filled in;
    - [file_service], [file_fits]: the server, and that it is fit for
      [DMCommon.Service]: then each execution of any system that hosts it is,
      on each connection, one of these.

    What it tells ([tells]) is the facts of [NgxFacts], and four more: which
    response was made for which request and from what ([Made]), that no more
    requests are taken ([Done]), that no more octets are written ([Silent]),
    and how far a request was read ([Stage]).  All are for ever ([tells_on]).

    Three records of a request, each with its own steps:
    - how far it was read: [reads_up]; [answers_apart]: a response does not
      change it;
    - what was chosen for it: [made_why]: from the fields of the request with
      this number, as the handler found them ([head_of]).  What was handed on
      begins with the head of that response ([Begun_of]); that it is its whole
      text is known only of [whole_role] ([record_whole]).  [one_answer]: one
      final response for a request;
    - what was written: [wire_front]: a front part of the texts, in the order
      of the record; [done_stays], [silent_stays].
    [no_page_old]: if no entry of an execution of [whole_role] is [ByPage], it
    is one of [NgxServe.run_in Files] (DELTA-D2-C1).

    What is proved is about the executions of the model (docs/delta-o84.md,
    docs/delta-o94-a.md, docs/delta-o96.md).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range.
From FvNgxBridge Require Import IVNgxSemCall IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Service.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies NgxServe NgxFile NgxFileRun NgxHand.
From DMNginx Require NgxBytes NgxOctets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The record *)
(** What a response was made from.  [ByReply]: [NgxFile.reply], for what the
    handler saw of the request and what the file system answered.  [ByBody]: an
    error of the body, or of nginx itself.  [ByPage]: an error page that was
    chosen before the body turned out to be malformed.  [ByCaller]: refused
    before a handler had it, or a request in the form of HTTP/0.9.
    [Hundred]: the interim response. *)
Inductive why :=
| ByReply (a : ask) (w : world) (media mark : bytes) (r : resp)
| ByBody (r : resp)
| ByPage (r : resp)
| ByCaller
| Hundred.
Definition role_st : Type := role_of why.
Abbreviation Role := NgxHand.Role. Abbreviation f_st := NgxHand.f_st. Abbreviation f_mode := NgxHand.f_mode. Abbreviation f_log := NgxHand.f_log.
Definition pair_of (x : role_st) : st * mode := (f_st x, f_mode x).
Definition role0 : role_st := Role s0 Live [].

(** ** The request with a number *)
(** As it was when its handler got it; nothing before that. *)
Definition head_of (s : st) (n : nat) : option cst := match nth_error (s_lives s) n with
  | Some l => Some (l_at l)
  | None => if n =? length (s_lives s) then match s_cur s with Some o => if o_hand o && o_left o then o_at o else None | None => None end else None end.
Lemma head_old s n c x : head_of s n = Some c -> n < length (s_lives s) -> forall s', s_lives s' = s_lives s ++ x -> head_of s' n = Some c.
Proof. unfold head_of. intros H L s' ->. rewrite nth_error_app1 by exact L. destruct (nth_error (s_lives s) n) eqn:E; [exact H|]. apply nth_error_None in E. lia. Qed.
Lemma head_cur s n c : head_of s n = Some c -> n < length (s_lives s) \/ (n = length (s_lives s) /\ exists o, s_cur s = Some o /\ o_hand o = true /\ o_left o = true /\ o_at o = Some c).
Proof.
  unfold head_of. destruct (nth_error (s_lives s) n) eqn:E; [intros _; left; apply nth_error_Some; congruence|]. destruct (Nat.eqb_spec n (length (s_lives s))) as [->|]; [|discriminate]. destruct (s_cur s) as [o|]; [|discriminate].
  destruct (o_hand o) eqn:H, (o_left o) eqn:L; cbn; try discriminate. intros A. right. split; [reflexivity|]. exists o. auto.
Qed.
Lemma head_here s o c : s_cur s = Some o -> o_hand o = true -> o_left o = true -> o_at o = Some c -> head_of s (length (s_lives s)) = Some c.
Proof. intros E H L A. unfold head_of. rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl, E, H, L. exact A. Qed.
Lemma head_client cd s s' n c : client cd s s' -> head_of s n = Some c -> head_of s' n = Some c.
Proof.
  intros S H. destruct (proj1 (proj2 (client_onward _ _ _ S))) as (x & Ls). destruct (head_cur _ _ _ H) as [L|(-> & o & E & Hh & Lf & A)]; [exact (head_old _ _ _ _ H L _ Ls)|]. clear H.
  destruct S as [S|S|[(o1 & o2 & E1 & E2 & (_ & Q2 & Q3 & _ & Q5 & _)) _ _ _ _ Li _]|S|a b _ _ _ _ _ ->|s1 v kp bg at0 tb nx out g w t ls E0 F P -> ->].
  - destruct S; cbn [s_cur s_lives] in *; try discriminate E; first [injection E as <-|subst cur]; cbn [o_hand o_left o_at] in *; try discriminate Hh; try discriminate Lf;
      try (eapply head_here; [reflexivity|assumption|assumption|assumption]); try (eapply head_here; [reflexivity|reflexivity|reflexivity|assumption]).
    unfold head_of. cbn [s_lives]. rewrite nth_error_app2, Nat.sub_diag by lia. exact A.
  - destruct S; cbn [s_cur s_lives] in *; try discriminate E; injection E as <-; cbn [o_hand o_left o_at] in *; try discriminate Hh; try discriminate Lf;
      try (eapply head_here; [reflexivity|assumption|assumption|assumption]); try (eapply head_here; [reflexivity|reflexivity|reflexivity|assumption]).
  - rewrite E in E1. injection E1 as <-. rewrite <- Li. apply (head_here _ o2); congruence.
  - destruct S; cbn [s_cur] in E; injection E as <-; discriminate Hh.
  - exact (head_here (N _ _ _ _ _ _ _ _ _ _ _) o c E Hh Lf A).
  - cbn [s_cur] in E. injection E as <-. discriminate Hh.
Qed.
(** The request that an answer is for. *)
Lemma head_now cd s o : client_run cd s -> s_cur s = Some o -> o_hand o = true -> exists c, head_of s (now s) = Some c /\ SameAsk c (o_c o).
Proof.
  intros R E H. destruct (he_cur _ (heads_run _ _ R) _ E H) as (c & A & Sa). exists c. split; [|exact Sa]. unfold now. rewrite E. destruct (o_left o) eqn:L; [exact (head_here _ _ _ E H L A)|].
  destruct (bo_late _ (body_forms _ _ R) _ E H) as (c1 & A1 & _ & Q). destruct (Q L) as (ls & l & Li & _ & Al). unfold head_of. rewrite Li, length_app. cbn [length]. replace (pred (length ls + 1)) with (length ls) by lia. rewrite nth_error_app2, Nat.sub_diag by lia. cbn. congruence.
Qed.
Lemma asked_same c0 c m a : SameAsk c0 c -> Asked c m a -> Asked c0 m a.
Proof.
  intros (Rq & Ls) [((l & L & ->) & M) A1 A2 A3 A4 A5 A6]. rewrite Ls in *. split; auto. split; [|exact M]. exists l. split; [|reflexivity]. destruct Rq as [<-|(r & E)]; [exact L|]. rewrite E in L. exact L.
Qed.
Lemma meth_same c0 c m : SameAsk c0 c -> Meth c m -> Meth c0 m.
Proof. intros (Rq & _) (l & L & ->). exists l. split; [|reflexivity]. destruct Rq as [<-|(r & E)]; [exact L|]. rewrite E in L. exact L. Qed.

(** ** The steps *)
Section ROLE.
Variable cd : code.
Variables (date : bytes -> Z) (page : nat -> bytes) (etag : stat -> bytes).
Local Abbreviation made_by media mark a w := (replies_to date page etag media mark a w).
Local Abbreviation fstep_ := (fstep cd date page etag).
Local Abbreviation frun_ := (frun cd date page etag).
Definition mode_by (b : bool) : mode := if b then Last else Live.
(** A text that nginx writes for a request with this method. *)
Definition Text_of (r : resp) (m : bytes) (x : out_ev) : Prop := e_text x = resp_text m r /\ resp_ok r /\ counted r.
Inductive Because (s s' : st) (x : out_ev) : why -> mode -> Prop :=
| BcReply o m r a w media mark : s_cur s = Some o -> o_hand o = true -> e_final x = true -> Text_of r m x -> r_keep r = o_keep o -> Asked (o_c o) m a -> sized (w_file w) -> length mark = 20 ->
    Renders (made_by media mark a w) r -> Because s s' x (ByReply a w media mark r) (mode_by (m_cut (made_by media mark a w)))
| BcBody o m r : s_cur s = Some o -> o_hand o = true -> e_final x = true -> Text_of r m x -> r_keep r = o_keep o -> Meth (o_c o) m -> In (r_code r) body_codes -> Because s s' x (ByBody r) Live
| BcCaller : last cd s s' -> e_final x = true -> Because s s' x ByCaller Live
| BcHundred : e_final x = false -> e_text x = s100 -> Because s s' x Hundred Live.
Inductive whole_step : role_st -> role_st -> Prop :=
| RsQuiet s m s' m' L : fstep_ (s, m) (s', m') -> s_resp s' = s_resp s -> whole_step (Role s m L) (Role s' m' L)
| RsGives s s' m' L x y : fstep_ (s, Live) (s', m') -> serves cd files s s' -> s_resp s' = s_resp s ++ [x] -> Because s s' x y m' -> whole_step (Role s Live L) (Role s' m' (L ++ [y]))
| RsPage s s' L x o m r : fstep_ (s, Live) (s', Live) -> Page s s' -> s_resp s' = s_resp s ++ [x] -> s_cur s = Some o -> malformed (o_c o) -> Meth (o_c o) m -> Text_of r m x -> r_keep r = false -> In (r_code r) error_codes ->
    whole_step (Role s Live L) (Role s' Live (L ++ [ByPage r])).
(** A response that is handed on piece by piece: what may be chosen for a
    request.  The conditions are those of [Because] and of [RsPage]; of the
    text there is the head, and no more. *)
Definition Begun_of (r : resp) (_ : bytes) (x : out_ev) : Prop := starts (resp_head r) (e_text x) /\ resp_ok r /\ counted r.
Inductive file_picks (o : obj) (m : bytes) (r : resp) : why -> mode -> Prop :=
| PkReply a w media mark : r_keep r = o_keep o -> Fits_error (o_c o) r -> Asked (o_c o) m a -> sized (w_file w) -> length mark = 20 -> Renders (made_by media mark a w) r ->
    file_picks o m r (ByReply a w media mark r) (mode_by (m_cut (made_by media mark a w)))
| PkBody : r_keep r = o_keep o -> Fits_error (o_c o) r -> In (r_code r) body_codes -> file_picks o m r (ByBody r) Live
| PkPage : malformed (o_c o) -> o_keep o = false -> r_keep r = false -> In (r_code r) error_codes -> file_picks o m r (ByPage r) Live.
Definition role_step : role_st -> role_st -> Prop := handed cd why whole_step file_picks Hundred.
Definition port_of : port role_st := Port (fun x => covers_down (f_st x)) (fun x => s_wire (f_st x)).
Definition file_role : origin := Origin role_st (fun x => x = role0) role_step port_of.
(** Each response given at once: the role before DELTA-O96. *)
Definition whole_role : origin := Origin role_st (fun x => x = role0) whole_step port_of.
Local Abbreviation rrun := (or_run file_role).
Local Abbreviation wrun := (or_run whole_role).

(** ** Given at once: the executions are those of [NgxFileRun] *)
Lemma whole_fstep x y : whole_step x y -> fstep_ (pair_of x) (pair_of y).
Proof. intros S. destruct S; assumption. Qed.
Theorem whole_file x : wrun x -> frun_ (pair_of x).
Proof. induction 1 as [o ->|o o' _ IH S]; [constructor|exact (FrS _ _ _ _ _ _ IH (whole_fstep _ _ S))]. Qed.
(** The text of a handler, if there is one in this step, is well formed as
    the one that it was chosen as. *)
Definition Tied (s s' : st) (m' : mode) : Prop := forall o x, s_cur s = Some o -> o_hand o = true -> s_resp s' = s_resp s ++ [x] -> e_final x = true -> (exists y, Because s s' x y m') \/ (Page s s' /\ m' = Live).
Lemma interim_text s s' x : body_step cd s s' -> s_resp s' = s_resp s ++ [x] -> e_final x = false -> e_text x = s100.
Proof.
  intros S E F. destruct S as [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S].
  - destruct S; cbn [s_resp] in E; try (destruct (no_add _ _ E)). apply app_inv_head in E. injection E as <-. reflexivity.
  - destruct A. subst a. cbn [s_resp] in E. apply app_inv_head in E. injection E as <-. discriminate F.
  - destruct L; cbn [s_resp] in E; apply app_inv_head in E; injection E as <-; discriminate F.
  - destruct (no_add _ _ E).
  - rewrite (proj1 (proj2 (proj2 (chunk_still _ _ _ S)))) in E. destruct (no_add _ _ E).
Qed.
Lemma page_gives s s' : Page s s' -> exists x o m r, s_resp s' = s_resp s ++ [x] /\ e_final x = true /\ e_no x = now s /\ s_cur s = Some o /\ malformed (o_c o) /\ Meth (o_c o) m /\ Text_of r m x /\ r_keep r = false /\ In (r_code r) error_codes.
Proof.
  intros (o & h & b & m & r & A & Eo & Ma & _ & _ & M & _ & T & Ok & C & K & I). destruct A. subst a. do 4 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Eo|]. split; [exact Ma|]. split; [exact M|]. split; [split; [exact T|auto]|auto].
Qed.
Lemma page_step s s' L : fstep_ (s, Live) (s', Live) -> Page s s' -> exists L', whole_step (Role s Live L) (Role s' Live L').
Proof. intros S P. destruct (page_gives _ _ P) as (x & o & m & r & E & _ & _ & Eo & Ma & M & T & K & I). eexists. exact (RsPage _ _ L x o m r S P E Eo Ma M T K I). Qed.
Lemma serves_step s s' m' L : fstep_ (s, Live) (s', m') -> serves cd files s s' -> Tied s s' m' -> (m' = Live \/ exists o x, s_cur s = Some o /\ o_hand o = true /\ s_resp s' = s_resp s ++ [x] /\ e_final x = true) ->
  exists L', whole_step (Role s Live L) (Role s' m' L').
Proof.
  intros S V T Lv. destruct (made_at _ _ _ (proj1 V)) as [E|(x & E & _ & W)]; [exists L; exact (RsQuiet _ _ _ _ _ S E)|]. destruct (e_final x) eqn:F.
  - destruct W as [(o & Eo & H)|La]; [destruct (T o x Eo H E F) as [(y & G)|(P & ->)]; [eexists; exact (RsGives _ _ _ L x y S V E G)|exact (page_step _ _ L S P)]|].
    destruct Lv as [->|(o & _ & Eo & H & _)]; [eexists; exact (RsGives _ _ _ L x _ S V E (BcCaller _ _ _ La F))|]. destruct La; cbn [s_cur] in Eo; injection Eo as <-; discriminate H.
  - assert (m' = Live) as -> by (destruct Lv as [Q|(o & x1 & _ & _ & E1 & F1)]; [exact Q|]; rewrite E in E1; apply app_inv_head in E1; congruence).
    eexists. exact (RsGives _ _ _ L x _ S V E (BcHundred _ _ _ F (interim_text _ _ _ (proj1 V) E F))).
Qed.
Theorem whole_all s m s' m' L : fstep_ (s, m) (s', m') -> Tied s s' m' -> exists L', whole_step (Role s m L) (Role s' m' L').
Proof.
  intros S T. inversion S; subst.
  - apply serves_step; auto.
  - apply serves_step; eauto 10.
  - apply (page_step _ _ L S). do 5 eexists. eauto 15.
  - exists L. apply (RsQuiet _ _ _ _ _ S). match goal with W : Outward _ _ |- _ => exact (ow_resp _ _ W) end.
  - exists L. exact (RsQuiet _ _ _ _ _ S eq_refl).
  - exists L. exact (RsQuiet _ _ _ _ _ S eq_refl).
Qed.
(** A step without a response needs nothing. *)
Lemma quiet_tied s s' m' : s_resp s' = s_resp s -> Tied s s' m'.
Proof. intros E o x _ _ E1. rewrite E in E1. destruct (no_add _ _ E1). Qed.

(** ** It is fit for a connection, and for many *)
Lemma whole_cases x y : whole_step x y -> f_st y = f_st x \/ client cd (f_st x) (f_st y).
Proof.
  intros S. destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ S)) as [E|[(B & _)|(o & h & b & m & r & A & _)]]; [left; exact E|right; exact (NgxChunk.body_client _ _ _ B)|right; exact (KSame _ _ _ (answer_same _ _ _ _ _ A))].
Qed.
Lemma role_cases x y : role_step x y -> whole_step x y \/ hand cd (f_st x) (f_st y). Proof. apply handed_cases. Qed.
Lemma fstep_cases x y : role_step x y -> f_st y = f_st x \/ client cd (f_st x) (f_st y).
Proof. intros S. destruct (role_cases _ _ S) as [O|H]; [exact (whole_cases _ _ O)|right; exact (hand_client _ _ _ H)]. Qed.
Lemma whole_onward x y : whole_step x y -> Onward (f_st x) (f_st y).
Proof.
  intros S. destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ S)) as [E|[(B & _)|(o & h & b & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; split; auto using more_refl; apply resp_more, more_refl|exact (body_onward _ _ _ B)|exact (answer_onward _ _ _ _ _ A)].
Qed.
Lemma role_onward x y : role_step x y -> Onward (f_st x) (f_st y).
Proof. intros S. destruct (role_cases _ _ S) as [O|H]; [exact (whole_onward _ _ O)|exact (hand_onward _ _ _ H)]. Qed.
Lemma whole_text x y : whole_step x y -> Text (f_st x) -> Text (f_st y).
Proof.
  intros S IH. destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ S)) as [E|[(B & _)|(o & h & b & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; exact IH| |exact (answer_text _ _ _ _ _ A IH)].
  destruct B as [[So|La|x0 y0 _ _ _ _ _ ->] _|C]; [|exact (last_text _ _ _ La IH)|exact IH|exact (chunk_text _ _ _ C IH)]. destruct (origin_base _ _ _ So) as [Sd|(h & b0 & u & A)]; [exact (side_text _ _ _ Sd IH)|exact (answer_text _ _ _ _ _ A IH)].
Qed.
(** The octets written are a front part of what was handed on, in order. *)
Theorem role_text x : rrun x -> texts (s_resp (f_st x)) = s_wire (f_st x) ++ waits (f_st x).
Proof.
  intros R. enough (Text (f_st x)) by apply H. induction R as [o ->|a b _ IH S]; [exact text0|]. destruct (role_cases _ _ S) as [O|H]; [exact (whole_text _ _ O IH)|exact (hand_text _ _ _ H IH)].
Qed.
Lemma client_back s s' x : client cd s s' -> covers_down s' x -> covers_down s x.
Proof.
  intros S ((z & E) & L). destruct (proj1 (proj2 (proj2 (client_onward _ _ _ S)))) as (g & G). split; [exists (g ++ z); rewrite E, G; symmetry; apply app_assoc|]. unfold read_to in *. rewrite G, length_app in L.
  destruct (NgxBytes.client_octs _ _ _ S) as [(F & -> & Q)|(a & b & Lt & _ & -> & _)] in L; rewrite NgxOctets.lost_app in L; [rewrite (NgxOctets.quiet_lost _ Q) in L|cbn in L]; lia.
Qed.
Theorem file_fed : Fed file_role.
Proof.
  split; [split|].
  - intros x y S. exact (on_wire _ _ (role_onward _ _ S)).
  - intros x c d ((z & E) & L). split; [exists (z ++ octz d); unfold octz in *; rewrite map_app, E; symmetry; apply app_assoc|rewrite length_app; lia].
  - intros x ->. split; [exists []; reflexivity|cbn; lia].
  - intros x y c S. destruct (fstep_cases _ _ S) as [E|C]; cbn [file_role or_down port_of covers]; [rewrite E; auto|exact (client_back _ _ _ C)].
Qed.

(** ** What a response was made from *)
Lemma whole_more x y : whole_step x y -> (exists l, s_resp (f_st y) = s_resp (f_st x) ++ l) /\ exists l, f_log y = f_log x ++ l.
Proof. intros S. destruct S; cbn [f_st f_log]; split; eauto; exists []; rewrite app_nil_r; auto. Qed.
Lemma log_more x y : role_step x y -> exists l, f_log y = f_log x ++ l.
Proof. intros S. destruct S; cbn [f_log]; eauto; [apply whole_more; assumption|exists []; symmetry; apply app_nil_r]. Qed.
(** [T]: what is said of the octets of a response of a handler; [I]: of a 100. *)
Definition Explains (T : resp -> bytes -> out_ev -> Prop) (I : out_ev -> Prop) (s : st) (x : out_ev) (y : why) : Prop := match y with
  | ByReply a w media mark r => e_final x = true /\ sized (w_file w) /\ length mark = 20 /\ Renders (made_by media mark a w) r /\ exists c m, head_of s (e_no x) = Some c /\ Asked c m a /\ T r m x
  | ByBody r => e_final x = true /\ In (r_code r) body_codes /\ exists c m, head_of s (e_no x) = Some c /\ Meth c m /\ T r m x
  | ByPage r => e_final x = true /\ In (r_code r) error_codes /\ r_keep r = false /\ exists c m, head_of s (e_no x) = Some c /\ Meth c m /\ T r m x
  | ByCaller => e_final x = true
  | Hundred => e_final x = false /\ I x end.
(** The head is that of the chosen response; a 100 may be cut. *)
Definition Explained : st -> out_ev -> why -> Prop := Explains Begun_of (fun x => e_text x = s100 \/ (e_upto x = Cut /\ exists z, s100 = e_text x ++ z)).
(** Given at once: the text is that of the chosen response. *)
Definition Explained_whole : st -> out_ev -> why -> Prop := Explains Text_of (fun x => e_text x = s100).
Lemma text_begun r m x : Text_of r m x -> Begun_of r m x.
Proof. intros (T & O). split; [|exact O]. rewrite T, resp_parts. eexists. reflexivity. Qed.
Lemma explains_on T I s s' x y : (forall n c, head_of s n = Some c -> head_of s' n = Some c) -> Explains T I s x y -> Explains T I s' x y.
Proof.
  intros H. destruct y; cbn; auto; [intros (A & B & C & D & c & m & E & F)|intros (A & B & c & m & E & F)|intros (A & B & C & c & m & E & F)]; repeat (split; [assumption|]); exists c, m; (split; [exact (H _ _ E)|exact F]).
Qed.
Lemma role_client x : rrun x -> client_run cd (f_st x).
Proof. induction 1 as [o ->|a b _ IH S]; [constructor|]. destruct (fstep_cases _ _ S) as [E|C]; [rewrite E; exact IH|exact (KRS _ _ _ IH C)]. Qed.
Lemma role_head x y n c : role_step x y -> head_of (f_st x) n = Some c -> head_of (f_st y) n = Some c.
Proof. intros S. destruct (fstep_cases _ _ S) as [E|C]; [rewrite E; auto|exact (head_client _ _ _ _ _ C)]. Qed.
Lemma whole_is_role x : wrun x -> rrun x.
Proof. induction 1 as [o E|a b _ IH S]; [exact (OrInit file_role _ E)|exact (OrNext file_role _ _ IH (HsOld _ _ _ _ _ _ _ S))]. Qed.
Lemma whole_entry (T : resp -> bytes -> out_ev -> Prop) (I : out_ev -> Prop) a b : (forall r m x, Text_of r m x -> T r m x) -> (forall x, e_text x = s100 -> I x) -> client_run cd (f_st a) -> whole_step a b ->
  Forall2 (Explains T I (f_st a)) (s_resp (f_st a)) (f_log a) -> Forall2 (Explains T I (f_st b)) (s_resp (f_st b)) (f_log b).
Proof.
  intros TT II Rc S IH. pose proof (fun n c => role_head a b n c (HsOld _ _ _ _ _ _ _ S)) as Hd.
  assert (Old : Forall2 (Explains T I (f_st b)) (s_resp (f_st a)) (f_log a)) by (eapply Forall2_impl; [|exact IH]; intros u v; exact (explains_on _ _ _ _ u v Hd)).
  destruct S as [s m s' m' L _ E|s s' m' L x y _ V E B|s s' L x o m r _ P E Eo Ma M Tx K In_]; cbn [f_st f_log] in *; rewrite E; [exact Old| |]; (apply Forall2_app; [exact Old|]; constructor; [|constructor]).
  - assert (No : e_no x = now s) by (destruct (made_at _ _ _ (proj1 V)) as [Q|(x1 & Q & N & _)]; [rewrite Q in E; destruct (no_add _ _ E)|rewrite Q in E; apply app_inv_head in E; injection E as <-; exact N]).
    destruct B as [o m r a w media mark Eo Ho F Tx K A Sz Lm Re|o m r Eo Ho F Tx K Me In_|La F|F Tx]; cbn; auto.
    + destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). repeat (split; [assumption|]). exists c, m. rewrite No. split; [exact (Hd _ _ H)|]. split; [exact (asked_same _ _ _ _ Sa A)|auto].
    + destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). repeat (split; [assumption|]). exists c, m. rewrite No. split; [exact (Hd _ _ H)|]. split; [exact (meth_same _ _ _ Sa Me)|auto].
  - destruct (page_gives _ _ P) as (x1 & o1 & m1 & r1 & E1 & F & No & _). rewrite E in E1. apply app_inv_head in E1. injection E1 as <-. destruct P as (o2 & h & b0 & m2 & r2 & An & Eo2 & _).
    assert (Ho : o_hand o = true) by (destruct An as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? a0]; subst a0; cbn [s_cur] in Eo; injection Eo as <-; reflexivity).
    destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). cbn. repeat (split; [assumption|]). exists c, m. rewrite No. split; [exact (Hd _ _ H)|]. split; [exact (meth_same _ _ _ Sa M)|auto].
Qed.
Theorem record_whole x : wrun x -> Forall2 (Explained_whole (f_st x)) (s_resp (f_st x)) (f_log x).
Proof.
  induction 1 as [o ->|a b R IH S]; [constructor|]. exact (whole_entry _ _ _ _ (fun _ _ _ H => H) (fun _ H => H) (role_client _ (whole_is_role _ R)) S IH).
Qed.
Theorem record_right x : rrun x -> Forall2 (Explained (f_st x)) (s_resp (f_st x)) (f_log x).
Proof.
  induction 1 as [o ->|a b R IH S]; [constructor|]. pose proof (fun n c => role_head a b n c S) as Hd. pose proof (role_client _ R) as Rc.
  assert (Old : Forall2 (Explained (f_st b)) (s_resp (f_st a)) (f_log a)) by (eapply Forall2_impl; [|exact IH]; intros u v; exact (explains_on _ _ _ _ u v Hd)).
  destruct S as [a b S|s s' L h b o m r w md A [Eo Kc Mt Wh Ok Co] P St|s s' md L x u M Nm|s s' L P Kc]; cbn [f_st f_log] in *.
  - exact (whole_entry _ _ _ _ text_begun (fun _ H => or_introl H) Rc S IH).
  - assert (Ho : o_hand o = true) by (destruct A; subst a; cbn [s_cur] in Eo; injection Eo as <-; reflexivity). destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). apply Hd in H.
    assert (Q : s_resp s' = s_resp s ++ [OutEv (now s) true (h ++ b) Open]) by (destruct A; reflexivity). rewrite Q. apply Forall2_app; [exact Old|]. constructor; [|constructor].
    destruct P as [a w media mark K Fe As Sz Lm Re|K Fe I|Ma Ko K I]; cbn; repeat (split; [first [assumption|reflexivity]|]); exists c, m; (split; [exact H|]); (split; [first [exact (asked_same _ _ _ _ Sa As)|exact (meth_same _ _ _ Sa Mt)]|]); (split; [exact St|auto]).
  - destruct M as [c lf b kp bg at0 tb nx out g w t k ls E F n y _]. cbn [s_resp] in *. apply Forall2_app_inv_l in Old as (l1 & l2 & O1 & O2 & ->). apply Forall2_app; [exact O1|]. inversion O2 as [|e w1 l l' X Nil]; subst. inversion Nil; subst. constructor; [|constructor].
    assert (More_of : forall r m, Begun_of r m (OutEv n true y Open) -> Begun_of r m (OutEv n true (y ++ x) (if u then Open else Whole))) by (intros r m (B & O); split; [exact (starts_app _ _ _ B)|exact O]).
    destruct w1; cbn in X |- *; [destruct X as (A1 & A2 & A3 & A4 & c0 & m & A5 & A6 & A7)|destruct X as (A1 & A2 & c0 & m & A5 & A6 & A7)|destruct X as (A1 & A2 & A3 & c0 & m & A5 & A6 & A7)|reflexivity|destruct X; discriminate]; repeat (split; [first [assumption|reflexivity]|]); exists c0, m; auto.
  - destruct P as [o nx out g w k ls E F x y Ho So _ Sp _ _]. cbn [s_resp] in *. apply Forall2_app; [exact Old|]. constructor; [|constructor]. split; [reflexivity|]. right. split; [reflexivity|]. exists y. exact Sp.
Qed.
(** If each response was given at once, and no page was chosen before a malformed
    body, D2-C1 has the execution. *)
Theorem no_page_old x : wrun x -> (forall r, ~ In (ByPage r) (f_log x)) -> run_in Files cd (f_st x).
Proof.
  induction 1 as [o ->|a b _ IH S]; [constructor|]. intros N. assert (Na : forall r, ~ In (ByPage r) (f_log a)) by (intros r I; destruct (proj2 (whole_more _ _ S)) as (l & E); apply (N r); rewrite E; apply in_or_app; auto). specialize (IH Na).
  destruct S as [s m s' m' L T E|s s' m' L x y _ V E B|s s' L x o m r _ P E Eo Ma M T K I]; cbn [f_st f_log] in *.
  - destruct (file_steps _ _ _ _ _ _ T) as [Q|[V|P]]; cbn [fst] in *; [rewrite Q; exact IH|exact (SvRS _ _ _ _ IH V)|]. destruct (page_gives _ _ P) as (x & _ & _ & _ & E1 & _). rewrite E in E1. destruct (no_add _ _ E1).
  - exact (SvRS _ _ _ _ IH V).
  - destruct (N r). apply in_or_app. right. left. reflexivity.
Qed.

(** ** One final response for a request *)
Lemma role_once x : rrun x -> Once (f_st x).
Proof.
  induction 1 as [o ->|a b _ IH S]; [split; [constructor|intros n []|discriminate]|]. destruct (role_cases _ _ S) as [O|H]; [|exact (hand_once _ _ _ H IH)].
  destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ O)) as [E|[(B & _)|(o & h & b0 & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; exact IH|exact (once_step _ _ _ B IH)|exact (once_opens _ _ _ _ _ A IH)].
Qed.
Lemma once_same s i j e f : NoDup (finals s) -> nth_error (s_resp s) i = Some e -> nth_error (s_resp s) j = Some f -> e_final e = true -> e_final f = true -> e_no e = e_no f -> i = j.
Proof.
  unfold finals. revert i j. induction (s_resp s) as [|a l IH]; intros i j Nd Ei Ej Fe Ff No; [destruct i; discriminate Ei|].
  assert (Hd : forall b n, e_final a = true -> nth_error l n = Some b -> e_final b = true -> e_no a = e_no b -> False).
  { intros b n Fa Eb Fb Q. cbn in Nd. rewrite Fa in Nd. cbn in Nd. apply NoDup_cons_iff in Nd as (Nd & _). apply Nd. rewrite Q. apply in_map, filter_In. split; [exact (nth_error_In _ _ Eb)|exact Fb]. }
  destruct i as [|i], j as [|j]; cbn in Ei, Ej; [reflexivity| | |].
  - injection Ei as ->. destruct (Hd _ _ Fe Ej Ff No).
  - injection Ej as ->. destruct (Hd _ _ Ff Ei Fe (eq_sym No)).
  - f_equal. apply IH; auto. cbn in Nd. destruct (e_final a); [cbn in Nd; apply NoDup_cons_iff in Nd as (_ & Nd)|]; exact Nd.
Qed.

(** ** How far a request was read *)
Lemma answer_reading h b s s' i : answer h b false s s' -> reading_of s' i = reading_of s i /\ s_got s' = s_got s /\ s_octs s' = s_octs s.
Proof. intros A. destruct A as [s lf kp bg at0 tb nx out g w t k ls E F _]. split; [|auto]. reflexivity. Qed.
Theorem reads_up x y i : role_step x y -> rank (reading_of (f_st x) i) <= rank (reading_of (f_st y) i).
Proof.
  intros S. destruct (role_cases _ _ S) as [O|H]; [|rewrite (proj1 (hand_reading _ _ _ i H)); lia].
  destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ O)) as [E|[(B & _)|(o & h & b0 & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; lia|exact (reading_up _ _ _ i B)|rewrite (proj1 (answer_reading _ _ _ _ i A)); lia].
Qed.
(** No octet of a body is given to a handler. *)
Theorem role_discards x n h a b : rrun x -> In (Took n h a b) (s_octs (f_st x)) -> h = Discarded.
Proof.
  intros R. enough (D : Dflt (f_st x)) by exact (de_took _ D n h a b). induction R as [o ->|u v _ IH S]; [exact dflt0|]. destruct (role_cases _ _ S) as [O|H]; [|exact (hand_dflt _ _ _ H IH)].
  destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ O)) as [E|[V|P]]; cbn [pair_of fst] in *; [rewrite E; exact IH|exact (dflt_step _ _ _ _ V IH)|exact (dflt_page _ _ P IH)].
Qed.
Theorem answers_apart x y e : role_step x y -> s_resp (f_st y) = s_resp (f_st x) ++ [e] -> e_final e = true -> (forall i, reading_of (f_st y) i = reading_of (f_st x) i) /\ s_got (f_st y) = s_got (f_st x) /\ s_octs (f_st y) = s_octs (f_st x).
Proof.
  intros S E F. destruct (role_cases _ _ S) as [O|H]; [|split; [intros i; exact (proj1 (hand_reading _ _ _ i H))|split; [exact (proj1 (proj2 (hand_reading _ _ _ 0 H)))|exact (proj1 (proj2 (proj2 (hand_reading _ _ _ 0 H))))]]].
  destruct (file_steps _ _ _ _ _ _ (whole_fstep _ _ O)) as [Q|[(B & _)|(o & h & b0 & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite Q in E; destruct (no_add _ _ E)|exact (apart _ _ _ B (ex_intro _ e (conj E F)))|].
  split; [intros i; exact (proj1 (answer_reading _ _ _ _ i A))|exact (proj2 (answer_reading _ _ _ _ 0 A))].
Qed.

(** ** Behind the last response, and behind a failed write *)
Theorem role_still x y : role_step x y -> f_mode x <> Live -> f_mode y <> Live /\ map e_no (s_resp (f_st y)) = map e_no (s_resp (f_st x)) /\ f_log y = f_log x /\ s_got (f_st y) = s_got (f_st x) /\ s_lives (f_st y) = s_lives (f_st x) /\ begun (f_st y) = begun (f_st x) /\
  (f_mode x = Mute -> f_mode y = Mute /\ s_wire (f_st y) = s_wire (f_st x) /\ s_resp (f_st y) = s_resp (f_st x)).
Proof.
  intros S N. destruct S as [a b S|s s' L h b o m r w md A _ _ _|s s' md L x u M Nm|s s' L P _]; cbn [f_st f_mode f_log] in *; try (destruct (N eq_refl)).
  - destruct (mode_still _ _ _ _ _ _ (whole_fstep _ _ S) N) as (Nb & R & G & Lv & B & Mu). cbn [pair_of fst snd] in *.
    assert (Lg : f_log b = f_log a) by (destruct S as [? ? ? ? ? ? ?|? ? ? ? ? ? ? ? E ?|? ? ? ? ? ? ? ? ? E]; cbn [f_st f_log] in *; [reflexivity|rewrite E in R; destruct (no_add _ _ (eq_sym R))..]).
    split; [exact Nb|]. split; [now rewrite R|]. do 4 (split; [assumption|]). intros Q. destruct (Mu Q) as (Q1 & Q2 & _). auto.
  - split; [exact N|]. destruct M. split; [cbn [s_resp]; rewrite !map_app; reflexivity|]. repeat split; auto; contradiction.
Qed.
(** Something that was to be written is not: it waits for ever, or it was cut. *)
Definition Missing (s : st) : Prop := waits s <> [] \/ exists e, In e (s_resp s) /\ e_upto e = Cut.
Lemma mute_missing x : rrun x -> f_mode x = Mute -> Missing (f_st x).
Proof.
  induction 1 as [o ->|a b _ IH S]; [discriminate|]. intros Q. destruct S as [a b S|s s' L h b o m r w md A _ P _|s s' md L x u M Nm|s s' L P _]; cbn [f_st f_mode] in *.
  - apply whole_fstep in S. unfold pair_of in S. rewrite Q in S. inversion S as [| | | |s m Nm Sh Se Wa E1 E2|s m Nm Sh E1 E2]; subst; [left; assumption|]. destruct (IH ltac:(assumption)) as [Wa|C]; [left; exact Wa|right; exact C].
  - destruct P; try discriminate Q. unfold mode_by in Q. destruct (m_cut _); discriminate Q.
  - contradiction.
  - right. destruct P. eexists. split; [apply in_or_app; right; left; reflexivity|reflexivity].
Qed.

(** ** What it tells *)
Inductive ffact := Plain (f : fact) | Made (i n : nat) (y : why) | Done | Silent | Stage (n : nat) (r : reading).
Inductive tells (x : role_st) : ffact -> Prop :=
| TlPlain f : ngx_says (cd_mem cd) (f_st x) f -> tells x (Plain f)
| TlMade i y e : nth_error (f_log x) i = Some y -> nth_error (s_resp (f_st x)) i = Some e -> tells x (Made i (e_no e) y)
| TlDone : f_mode x <> Live -> tells x Done
| TlSilent : f_mode x = Mute -> tells x Silent
| TlStage n r : rank r <= rank (reading_of (f_st x) n) -> tells x (Stage n r).
Definition file_service : service := Service file_role ffact tells.
Lemma nth_more {T : Type} (l k : list T) i a : nth_error l i = Some a -> nth_error (l ++ k) i = Some a.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Theorem tells_on x y f : role_step x y -> tells x f -> tells y f.
Proof.
  intros S T. destruct T as [f H|i w e H1 H2|H|H|n r H].
  - apply TlPlain. exact (onward_grows _ _ _ _ (role_onward _ _ S) H).
  - destruct (log_more _ _ S) as (k & E2). destruct (on_resp _ _ (role_onward _ _ S) _ _ H2) as (_ & e' & H3 & <- & _). apply TlMade; [rewrite E2; apply nth_more; exact H1|exact H3].
  - apply TlDone. exact (proj1 (role_still _ _ S H)).
  - apply TlSilent. destruct (role_still _ _ S) as (_ & _ & _ & _ & _ & _ & Q); [congruence|exact (proj1 (Q H))].
  - apply TlStage. pose proof (reads_up _ _ n S). lia.
Qed.
Theorem file_fits : Fit_service file_service.
Proof. split; [exact file_fed|intros x y f S; exact (tells_on _ _ f S)]. Qed.

(** ** Reading the facts *)
Theorem made_why x i n y : rrun x -> tells x (Made i n y) -> exists e, nth_error (s_resp (f_st x)) i = Some e /\ e_no e = n /\ Explained (f_st x) e y /\
  tells x (Plain (Answers (rs i) (rq n))) /\ tells x (Plain (IsKind (rs i) (if e_final e then Final else Interim))).
Proof.
  intros R T. inversion T as [|i0 y0 e H1 H2| | |]; subst. exists e. split; [exact H2|]. split; [reflexivity|]. split; [|split; apply TlPlain; [exact (SayAnswers _ _ _ _ H2)|exact (SayKind _ _ _ _ H2)]].
  pose proof (record_right _ R) as Fo. clear - Fo H1 H2. revert i H1 H2. induction Fo as [|a b l k Q _ IH]; intros [|i] H1 H2; try discriminate H1; cbn in *; [congruence|exact (IH _ H1 H2)].
Qed.
(** Each response has its entry. *)
Theorem all_made x i e : rrun x -> nth_error (s_resp (f_st x)) i = Some e -> exists y, tells x (Made i (e_no e) y).
Proof.
  intros R E. pose proof (Forall2_length (record_right _ R)) as L. destruct (nth_error (f_log x) i) as [y|] eqn:Y; [exists y; exact (TlMade _ _ _ _ Y E)|]. apply nth_error_None in Y. assert (i < length (s_resp (f_st x))) by (apply nth_error_Some; congruence). lia.
Qed.
Theorem one_answer x i j n y z : rrun x -> tells x (Made i n y) -> tells x (Made j n z) -> y <> Hundred -> z <> Hundred -> i = j.
Proof.
  intros R A B Ny Nz. destruct (made_why _ _ _ _ R A) as (e & Ee & Ne & Xe & _), (made_why _ _ _ _ R B) as (f & Ef & Nf & Xf & _). assert (Fi : forall u v, Explained (f_st x) u v -> v <> Hundred -> e_final u = true) by (intros u [] X N; cbn in X; try tauto; destruct (N eq_refl)).
  exact (once_same _ _ _ _ _ (on_nd _ (role_once _ R)) Ee Ef (Fi _ _ Xe Ny) (Fi _ _ Xf Nz) ltac:(congruence)).
Qed.
(** Its text lies in what was written and what waits, at the place where the
    facts say that it begins. *)
Theorem wire_front x i n y : rrun x -> tells x (Made i n y) -> exists e u v, nth_error (s_resp (f_st x)) i = Some e /\ s_wire (f_st x) ++ waits (f_st x) = u ++ e_text e ++ v /\ tells x (Plain (Begins (rs i) (length u))).
Proof.
  intros R T. destruct (made_why _ _ _ _ R T) as (e & E & _). destruct (nth_error_split _ _ E) as (l & k & Q & L). exists e, (texts l), (texts k). split; [exact E|]. pose proof (role_text _ R) as Tx. rewrite <- Tx, Q.
  split; [unfold texts; rewrite map_app, concat_app; reflexivity|]. apply TlPlain. pose proof (SayResp (cd_mem cd) _ _ _ E) as Sy. rewrite Q, firstn_app, L, Nat.sub_diag, <- L, firstn_all, app_nil_r in Sy. rewrite L in Sy at 1. exact Sy.
Qed.

(** ** On each connection of any system *)
Section MANY.
Variables (I W : Type) (view : W -> svc file_role I) (start : W -> Prop) (step : W -> W -> Prop) (h : nat -> W) (M : nat).
Hypotheses (Ho : Hosted file_role I view start step) (H : Hist.Hist start step h M).
Local Abbreviation at_ n c := (v_or (view (h n)) c).
Theorem hosted_record n c : n <= M -> rrun (at_ n c) /\ covers_down (f_st (at_ n c)) (v_in (view (h n)) c) /\ Forall2 (Explained (f_st (at_ n c))) (s_resp (f_st (at_ n c))) (f_log (at_ n c)).
Proof. intros L. destruct (hosted_runs _ _ _ _ _ _ _ _ _ c (fb_fit _ file_fed) Ho H L) as (R & C). split; [exact R|]. split; [exact C|exact (record_right _ R)]. Qed.
Theorem hosted_tells n m c f : n <= m -> m <= M -> tells (at_ n c) f -> tells (at_ m c) f.
Proof. intros L K T. exact (told_on file_service _ _ _ _ _ _ _ _ _ (c, f) file_fits Ho H L K T). Qed.
(** Behind a 412 of the filter or a failed write: whatever still comes on the
    connection, and whatever happens on the others. *)
Theorem done_stays n m c : n <= m -> m <= M -> tells (at_ n c) Done ->
  map e_no (s_resp (f_st (at_ m c))) = map e_no (s_resp (f_st (at_ n c))) /\ f_log (at_ m c) = f_log (at_ n c) /\ s_got (f_st (at_ m c)) = s_got (f_st (at_ n c)) /\ s_lives (f_st (at_ m c)) = s_lives (f_st (at_ n c)).
Proof.
  intros L K T. induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (A & B & C & D). pose proof (hosted_tells n m c Done L ltac:(lia) T) as Tm. inversion Tm as [| |Nl| |].
  destruct (each_maybe _ _ _ _ c (ho_step _ _ _ _ _ Ho _ _ (Hist.hi_step _ _ _ _ H m K))) as [->|S]; [auto|]. destruct (role_still _ _ S Nl) as (_ & R & Lg & G & Lv & _). repeat split; congruence.
Qed.
Theorem silent_stays n m c : n <= m -> m <= M -> tells (at_ n c) Silent -> s_wire (f_st (at_ m c)) = s_wire (f_st (at_ n c)) /\ s_resp (f_st (at_ m c)) = s_resp (f_st (at_ n c)) /\ Missing (f_st (at_ m c)).
Proof.
  intros L K T. assert (E : s_wire (f_st (at_ m c)) = s_wire (f_st (at_ n c)) /\ s_resp (f_st (at_ m c)) = s_resp (f_st (at_ n c))).
  { induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (<- & <-). pose proof (hosted_tells n m c Silent L ltac:(lia) T) as Tm. inversion Tm as [| | |Mu|].
    destruct (each_maybe _ _ _ _ c (ho_step _ _ _ _ _ Ho _ _ (Hist.hi_step _ _ _ _ H m K))) as [->|S]; [auto|]. destruct (role_still _ _ S) as (_ & _ & _ & _ & _ & _ & Q); [congruence|exact (proj2 (Q Mu))]. }
  destruct E as (E1 & E2). split; [exact E1|]. split; [exact E2|]. pose proof (hosted_tells n m c Silent L K T) as Tm. inversion Tm as [| | |Mu|]. destruct (hosted_record m c K) as (R & _). exact (mute_missing _ R Mu).
Qed.
End MANY.
(** With any proxy at all in front of one connection of it. *)
Theorem beside_any P Cl B h M n : Hist.jo_hist P file_role Cl B h M -> n <= M -> let x := jo_or (h n) in
  rrun x /\ covers_down (f_st x) (jo_net (h n)) /\ Forall2 (Explained (f_st x)) (s_resp (f_st x)) (f_log x).
Proof. intros H L x. exact (hosted_record unit _ _ _ _ _ _ (joint_hosts P file_role Cl B) H n tt L). Qed.

(** ** When the pieces are the text of the response *)
Lemma filled_shut z s v : s_shut s = false -> Filled z s v -> Filled z (shut_of s) (shut_of v).
Proof. intros _ F. destruct F as [s N|c lf b kp bg at0 tb nx out sh g w t k ls E F n y]; [apply FlNone; exact N|]. exact (FlOpen z c lf b kp bg at0 tb nx out true g w t k ls E (F ++ [Closed]) n y). Qed.
Lemma whole_steps s md L y z v : whole_step (Role s md L) y -> Filled z s v -> exists v', whole_step (Role v md L) (Role v' (f_mode y) (f_log y)) /\ Filled z (f_st y) v'.
Proof.
  intros S F. inversion S as [s1 m s' m' L1 T E|s1 s' m' L1 x w T V E B|s1 s' L1 x o m r T P E Eo Ma M Tx K I]; subst; cbn [NgxHand.f_st NgxHand.f_mode NgxHand.f_log].
  - destruct (filled_same _ _ _ F) as (Fw & Fg & _ & Fs & Fc & Fl & Fo & _ & Fb & _). inversion T as [s1 s2 V G|s1 s2 o x V Eo Ho Q Fi G|s1 s2 o h b m0 r A|s1 s2 Sd Ou Kc|s1 m0 Nm Sh Se Wa|s1 m0 Nm Sh]; subst.
    + destruct (serves_filled _ _ _ _ _ _ V F) as (v' & V' & F' & R & _). specialize (R E). exists v'. split; [|exact F']. apply RsQuiet; [|exact R]. apply FGo; [exact V'|]. intros o x _ _ Q. rewrite R in Q. destruct (no_add _ _ Q).
    + rewrite Q in E. destruct (no_add _ _ (eq_sym E)).
    + destruct A. subst a. cbn [s_resp] in E. destruct (no_add _ _ (eq_sym E)).
    + destruct (side_filled _ _ _ _ _ Sd F) as (v' & Sd' & F' & R). specialize (R E). destruct (filled_same _ _ _ F') as (_ & Fg' & _ & _ & Fc' & Fl' & Fo' & _ & Fb' & _). exists v'. split; [|exact F']. apply RsQuiet; [|exact R]. destruct Ou as [O1 O2 O3 O4 O5].
      apply FWrite; [exact Sd'|split; congruence|congruence].
    + exists v. split; [|exact F]. apply RsQuiet; [|reflexivity]. apply FFail; [exact Nm|congruence|exact (filled_sent _ _ _ F Se)|]. destruct (filled_waits _ _ _ F) as (x & ->). intros Q. apply app_eq_nil in Q as (Q & _). exact (Wa Q).
    + exists (shut_of v). split; [|exact (filled_shut _ _ _ Sh F)]. apply RsQuiet; [|reflexivity]. apply FShut; [exact Nm|congruence].
  - destruct (serves_filled _ _ _ _ _ _ V F) as (v' & V' & F' & _ & [Q|(-> & ->)]); [rewrite Q in E; destruct (no_add _ _ E)|]. exists s'. split; [exact S|exact F'].
  - pose proof P as (o1 & h & b & m1 & r1 & A & _). assert (v = s /\ shutting s') as (-> & N).
    { destruct A. subst a. split; [eapply filled_fresh; [exact F|reflexivity|left; reflexivity]|intros o2 [= <-]; reflexivity]. }
    exists s'. split; [exact S|exact (FlNone _ _ N)].
Qed.
Lemma whole_gives s s' L h b o m r w md : answer h b false s s' -> Ready s o m r -> file_picks o m r w md -> h ++ b = resp_text m r -> whole_step (Role s Live L) (Role s' md (L ++ [w])).
Proof.
  intros A R P T. pose proof R as [Eo Kc Mt Wh Ok Co]. assert (Ho : o_hand o = true) by (destruct A; subst a; cbn [s_cur] in Eo; injection Eo as <-; reflexivity).
  assert (Q : exists x, s_resp s' = s_resp s ++ [x] /\ e_final x = true /\ e_text x = resp_text m r) by (destruct A; subst a; eexists; split; [reflexivity|]; split; [reflexivity|exact T]). destruct Q as (x & Ex & Fi & Tx).
  assert (One : forall o1 x1, s_cur s = Some o1 -> s_resp s' = s_resp s ++ [x1] -> o1 = o /\ x1 = x) by (intros o1 x1 E1 E2; rewrite Ex in E2; apply app_inv_head in E2; split; congruence).
  destruct P as [a w media mark K Fe As Sz Lm Re|K Fe I|Ma Ko K I].
  - assert (V : serves cd files s s') by (refine (gives_serves _ _ _ _ _ _ _ _ _ A R K Fe _ T); rewrite (re_code _ _ Re); exact (reply_in _ _ _ _ _ _ _ Sz)).
    pose proof (FromReply date page etag o x m r a w media mark Tx K As Sz Lm Re) as G. apply (RsGives _ _ _ _ x); [|exact V|exact Ex|exact (BcReply _ _ _ o m r a w media mark Eo Ho Fi (conj Tx (conj Ok Co)) K As Sz Lm Re)].
    destruct (m_cut (made_by media mark a w)) eqn:C; [exact (FCut _ _ _ _ _ _ o x V Eo Ho Ex Fi G)|]. apply FGo; [exact V|]. intros o1 x1 E1 _ E2 _. destruct (One _ _ E1 E2) as (-> & ->). exact G.
  - assert (V : serves cd files s s') by (refine (gives_serves _ _ _ _ _ _ _ _ _ A R K Fe _ T); unfold files; cbn in I |- *; intuition (subst; auto 20)).
    apply (RsGives _ _ _ _ x); [|exact V|exact Ex|exact (BcBody _ _ _ o m r Eo Ho Fi (conj Tx (conj Ok Co)) K Mt I)]. apply FGo; [exact V|]. intros o1 x1 E1 _ E2 _. destruct (One _ _ E1 E2) as (-> & ->). exact (FromBody _ _ _ _ _ m r Tx K Mt I).
  - apply (RsPage _ _ _ x o m r); auto; [|do 5 eexists; eauto 15|exact (conj Tx (conj Ok Co))]. eapply FPage; eassumption.
Qed.
(** Each of these executions is one in which every response was given at once;
    only what is still to be handed on is filled in. *)
Theorem planned_whole x z : planned why whole_step file_picks x z -> rrun x /\ exists v, Filled z (f_st x) v /\ wrun (Role v (f_mode x) (f_log x)).
Proof.
  intros P. assert (Ro : forall step y, run_of why step y -> or_run (Origin role_st (fun x => x = role0) step port_of) y) by (intros step y; induction 1 as [|a b _ IH S]; [exact (OrInit (Origin role_st (fun x => x = role0) step port_of) _ eq_refl)|exact (OrNext (Origin role_st (fun x => x = role0) step port_of) _ _ IH S)]).
  split; [exact (Ro _ _ (planned_handed cd _ _ _ Hundred _ _ P))|]. destruct (planned_old _ _ _ whole_steps whole_gives _ _ P) as (v & F & R). exists v. split; [exact F|exact (Ro _ _ R)].
Qed.
Theorem whole_planned x : wrun x -> exists z, planned why whole_step file_picks x z.
Proof. intros R. apply old_planned. induction R as [o ->|a b _ IH S]; [constructor|exact (RoS _ _ _ _ IH S)]. Qed.
End ROLE.
