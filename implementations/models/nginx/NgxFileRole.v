(** * DELTA-O94-A (file NgxFileRole): the origin that serves files, as a role

    [NgxFileRun] has the executions of nginx 1.31.10 with the configuration
    that comes with it.  There a response of the handler has some request,
    some answers of the file system and some text; which, is not in the state.
    Here it is: beside the state of [NgxFileRun] each response has an entry in
    a record, with what it was made from ([why]).  The whole is a server in the
    terms of [DMCommon.Service]: it asks of the other end only that octets are
    brought, so nothing here names or supposes a proxy.

    - [role_st]: the connection, the mode, and the record; [role_step];
    - [role_file]: each execution is one of [NgxFileRun], with the same states;
      [role_all]: each step of [NgxFileRun] is one of these, if the text that
      the handler gave and the text that is well formed are the same one
      ([Tied]).  [NgxFileRun] names the two apart;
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
      this number, as the handler found them ([head_of]); [one_answer]: one
      final response for a request;
    - what was written: [wire_front]: a front part of the texts, in the order
      of the record; [done_stays], [silent_stays].
    [no_page_old]: if no entry is [ByPage], the execution is one of
    [NgxServe.run_in Files] (DELTA-D2-C1).

    The model does not have all interactions of making a response and writing
    a part of it; what is proved here is about the executions of the model and
    not about all that the program can do (docs/delta-o84.md,
    docs/delta-o94-a.md).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range.
From FvNgxBridge Require Import IVNgxSemCall IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Service.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies NgxServe NgxFile NgxFileRun.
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
Record role_st := Role { f_st : st; f_mode : mode; f_log : list why }.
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
Inductive role_step : role_st -> role_st -> Prop :=
| RsQuiet s m s' m' L : fstep_ (s, m) (s', m') -> s_resp s' = s_resp s -> role_step (Role s m L) (Role s' m' L)
| RsGives s s' m' L x y : fstep_ (s, Live) (s', m') -> serves cd files s s' -> s_resp s' = s_resp s ++ [x] -> Because s s' x y m' -> role_step (Role s Live L) (Role s' m' (L ++ [y]))
| RsPage s s' L x o m r : fstep_ (s, Live) (s', Live) -> Page s s' -> s_resp s' = s_resp s ++ [x] -> s_cur s = Some o -> malformed (o_c o) -> Meth (o_c o) m -> Text_of r m x -> r_keep r = false -> In (r_code r) error_codes ->
    role_step (Role s Live L) (Role s' Live (L ++ [ByPage r])).
Definition file_role : origin := Origin role_st (fun x => x = role0) role_step (Port (fun x => covers_down (f_st x)) (fun x => s_wire (f_st x))).
Local Abbreviation rrun := (or_run file_role).

(** ** The executions are those of [NgxFileRun] *)
Lemma role_fstep x y : role_step x y -> fstep_ (pair_of x) (pair_of y).
Proof. intros S. destruct S; assumption. Qed.
Theorem role_file x : rrun x -> frun_ (pair_of x).
Proof. induction 1 as [o ->|o o' _ IH S]; [constructor|exact (FrS _ _ _ _ _ _ IH (role_fstep _ _ S))]. Qed.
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
Lemma page_step s s' L : fstep_ (s, Live) (s', Live) -> Page s s' -> exists L', role_step (Role s Live L) (Role s' Live L').
Proof. intros S P. destruct (page_gives _ _ P) as (x & o & m & r & E & _ & _ & Eo & Ma & M & T & K & I). eexists. exact (RsPage _ _ L x o m r S P E Eo Ma M T K I). Qed.
Lemma serves_step s s' m' L : fstep_ (s, Live) (s', m') -> serves cd files s s' -> Tied s s' m' -> (m' = Live \/ exists o x, s_cur s = Some o /\ o_hand o = true /\ s_resp s' = s_resp s ++ [x] /\ e_final x = true) ->
  exists L', role_step (Role s Live L) (Role s' m' L').
Proof.
  intros S V T Lv. destruct (made_at _ _ _ (proj1 V)) as [E|(x & E & _ & W)]; [exists L; exact (RsQuiet _ _ _ _ _ S E)|]. destruct (e_final x) eqn:F.
  - destruct W as [(o & Eo & H)|La]; [destruct (T o x Eo H E F) as [(y & G)|(P & ->)]; [eexists; exact (RsGives _ _ _ L x y S V E G)|exact (page_step _ _ L S P)]|].
    destruct Lv as [->|(o & _ & Eo & H & _)]; [eexists; exact (RsGives _ _ _ L x _ S V E (BcCaller _ _ _ La F))|]. destruct La; cbn [s_cur] in Eo; injection Eo as <-; discriminate H.
  - assert (m' = Live) as -> by (destruct Lv as [Q|(o & x1 & _ & _ & E1 & F1)]; [exact Q|]; rewrite E in E1; apply app_inv_head in E1; congruence).
    eexists. exact (RsGives _ _ _ L x _ S V E (BcHundred _ _ _ F (interim_text _ _ _ (proj1 V) E F))).
Qed.
Theorem role_all s m s' m' L : fstep_ (s, m) (s', m') -> Tied s s' m' -> exists L', role_step (Role s m L) (Role s' m' L').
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
Lemma fstep_cases x y : role_step x y -> f_st y = f_st x \/ client cd (f_st x) (f_st y).
Proof.
  intros S. destruct (file_steps _ _ _ _ _ _ (role_fstep _ _ S)) as [E|[(B & _)|(o & h & b & m & r & A & _)]]; [left; exact E|right; exact (NgxChunk.body_client _ _ _ B)|right; exact (KSame _ _ _ (answer_same _ _ _ _ _ A))].
Qed.
Lemma role_onward x y : role_step x y -> Onward (f_st x) (f_st y).
Proof.
  intros S. destruct (file_steps _ _ _ _ _ _ (role_fstep _ _ S)) as [E|[(B & _)|(o & h & b & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; split; auto using more_refl; apply resp_more, more_refl|exact (body_onward _ _ _ B)|exact (answer_onward _ _ _ _ _ A)].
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
  - intros x y c S. destruct (fstep_cases _ _ S) as [E|C]; cbn [file_role or_down covers]; [rewrite E; auto|exact (client_back _ _ _ C)].
Qed.

(** ** What a response was made from *)
Lemma answers_more x y : role_step x y -> (exists l, s_resp (f_st y) = s_resp (f_st x) ++ l) /\ exists l, f_log y = f_log x ++ l.
Proof. intros S. destruct S; cbn [f_st f_log]; split; eauto; exists []; rewrite app_nil_r; auto. Qed.
Definition Explained (s : st) (x : out_ev) (y : why) : Prop := match y with
  | ByReply a w media mark r => e_final x = true /\ sized (w_file w) /\ length mark = 20 /\ Renders (made_by media mark a w) r /\ exists c m, head_of s (e_no x) = Some c /\ Asked c m a /\ Text_of r m x
  | ByBody r => e_final x = true /\ In (r_code r) body_codes /\ exists c m, head_of s (e_no x) = Some c /\ Meth c m /\ Text_of r m x
  | ByPage r => e_final x = true /\ In (r_code r) error_codes /\ r_keep r = false /\ exists c m, head_of s (e_no x) = Some c /\ Meth c m /\ Text_of r m x
  | ByCaller => e_final x = true
  | Hundred => e_final x = false /\ e_text x = s100 end.
Lemma explained_on s s' x y : (forall n c, head_of s n = Some c -> head_of s' n = Some c) -> Explained s x y -> Explained s' x y.
Proof.
  intros H. destruct y; cbn; auto; [intros (A & B & C & D & c & m & E & F)|intros (A & B & c & m & E & F)|intros (A & B & C & c & m & E & F)]; repeat (split; [assumption|]); exists c, m; (split; [exact (H _ _ E)|exact F]).
Qed.
Lemma role_client x : rrun x -> client_run cd (f_st x).
Proof. intros R. exact (file_client _ _ _ _ _ (role_file _ R)). Qed.
Lemma role_head x y n c : role_step x y -> head_of (f_st x) n = Some c -> head_of (f_st y) n = Some c.
Proof. intros S. destruct (fstep_cases _ _ S) as [->|C]; [auto|exact (head_client _ _ _ _ _ C)]. Qed.
Theorem record_right x : rrun x -> Forall2 (Explained (f_st x)) (s_resp (f_st x)) (f_log x).
Proof.
  induction 1 as [o ->|a b R IH S]; [constructor|]. pose proof (fun n c => role_head a b n c S) as Hd. pose proof (role_client _ R) as Rc.
  assert (Old : Forall2 (Explained (f_st b)) (s_resp (f_st a)) (f_log a)) by (eapply Forall2_impl; [|exact IH]; intros u v; exact (explained_on _ _ u v Hd)).
  destruct S as [s m s' m' L _ E|s s' m' L x y _ V E B|s s' L x o m r _ P E Eo Ma M T K I]; cbn [f_st f_log] in *; rewrite E; [exact Old| |]; (apply Forall2_app; [exact Old|]; constructor; [|constructor]).
  - assert (No : e_no x = now s) by (destruct (made_at _ _ _ (proj1 V)) as [Q|(x1 & Q & N & _)]; [rewrite Q in E; destruct (no_add _ _ E)|rewrite Q in E; apply app_inv_head in E; injection E as <-; exact N]).
    destruct B as [o m r a w media mark Eo Ho F T K A Sz Lm Re|o m r Eo Ho F T K Me I|La F|F T]; cbn; auto.
    + destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). repeat (split; [assumption|]). exists c, m. rewrite No. split; [exact (Hd _ _ H)|]. split; [exact (asked_same _ _ _ _ Sa A)|exact T].
    + destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). repeat (split; [assumption|]). exists c, m. rewrite No. split; [exact (Hd _ _ H)|]. split; [exact (meth_same _ _ _ Sa Me)|exact T].
  - destruct (page_gives _ _ P) as (x1 & o1 & m1 & r1 & E1 & F & No & _). rewrite E in E1. apply app_inv_head in E1. injection E1 as <-. destruct P as (o2 & h & b0 & m2 & r2 & An & Eo2 & _).
    assert (Ho : o_hand o = true) by (destruct An as [? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? a0]; subst a0; cbn [s_cur] in Eo; injection Eo as <-; reflexivity).
    destruct (head_now _ _ _ Rc Eo Ho) as (c & H & Sa). cbn. repeat (split; [assumption|]). exists c, m. rewrite No. split; [exact (Hd _ _ H)|]. split; [exact (meth_same _ _ _ Sa M)|exact T].
Qed.
(** If no page was chosen before a malformed body, D2-C1 has the execution. *)
Theorem no_page_old x : rrun x -> (forall r, ~ In (ByPage r) (f_log x)) -> run_in Files cd (f_st x).
Proof.
  induction 1 as [o ->|a b _ IH S]; [constructor|]. intros N. assert (Na : forall r, ~ In (ByPage r) (f_log a)) by (intros r I; destruct (proj2 (answers_more _ _ S)) as (l & E); apply (N r); rewrite E; apply in_or_app; auto). specialize (IH Na).
  destruct S as [s m s' m' L T E|s s' m' L x y _ V E B|s s' L x o m r _ P E Eo Ma M T K I]; cbn [f_st f_log] in *.
  - destruct (file_steps _ _ _ _ _ _ T) as [Q|[V|P]]; cbn [fst] in *; [rewrite Q; exact IH|exact (SvRS _ _ _ _ IH V)|]. destruct (page_gives _ _ P) as (x & _ & _ & _ & E1 & _). rewrite E in E1. destruct (no_add _ _ E1).
  - exact (SvRS _ _ _ _ IH V).
  - destruct (N r). apply in_or_app. right. left. reflexivity.
Qed.

(** ** One final response for a request *)
Lemma once_answer h b s s' : answer h b false s s' -> Once s -> Once s'.
Proof.
  intros A [Nd B D]. destruct A as [s lf kp bg at0 tb nx out g w t k ls E F _]. subst a. set (a := N _ _ _ _ _ _ _ _ _ _ _) in *. assert (Fs : forall u, finals (N (Some (Obj s true lf true b false kp bg at0 tb)) nx u false g w t k ls (E ++ [OutEv (now a) true (h ++ b) Whole]) F) = finals a ++ [now a]) by (intros u; unfold finals; cbn [s_resp]; rewrite filter_app, map_app; reflexivity).
  split; cbn [s_cur s_lives].
  - rewrite Fs. apply NoDup_app; [exact Nd|repeat constructor; intros []|]. intros n I [<-|[]]. destruct (B _ I) as [Q|(_ & o1 & Q1 & Q2)]; [lia|]. cbn [a s_cur] in Q1. injection Q1 as <-. discriminate Q2.
  - intros n I. rewrite Fs in I. change (now (N (Some (Obj s true lf true b false kp bg at0 tb)) nx (out ++ h) false g w t k ls (E ++ [OutEv (now a) true (h ++ b) Whole]) F)) with (now a).
    apply in_app_or in I as [I|[<-|[]]]; [destruct (B _ I) as [Q|(Q & _)]; [auto|]|]; (right; split; [auto|eexists; split; reflexivity]).
  - intros o1 [= <-] L1. exact (D _ eq_refl L1).
Qed.
Lemma role_once x : rrun x -> Once (f_st x).
Proof.
  induction 1 as [o ->|a b _ IH S]; [split; [constructor|intros n []|discriminate]|]. destruct (file_steps _ _ _ _ _ _ (role_fstep _ _ S)) as [E|[(B & _)|(o & h & b0 & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; exact IH|exact (once_step _ _ _ B IH)|exact (once_answer _ _ _ _ A IH)].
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
  intros S. destruct (file_steps _ _ _ _ _ _ (role_fstep _ _ S)) as [E|[(B & _)|(o & h & b0 & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite E; lia|exact (reading_up _ _ _ i B)|rewrite (proj1 (answer_reading _ _ _ _ i A)); lia].
Qed.
Theorem answers_apart x y e : role_step x y -> s_resp (f_st y) = s_resp (f_st x) ++ [e] -> e_final e = true -> (forall i, reading_of (f_st y) i = reading_of (f_st x) i) /\ s_got (f_st y) = s_got (f_st x) /\ s_octs (f_st y) = s_octs (f_st x).
Proof.
  intros S E F. destruct (file_steps _ _ _ _ _ _ (role_fstep _ _ S)) as [Q|[(B & _)|(o & h & b0 & m & r & A & _)]]; cbn [pair_of fst] in *; [rewrite Q in E; destruct (no_add _ _ E)|exact (apart _ _ _ B (ex_intro _ e (conj E F)))|].
  split; [intros i; exact (proj1 (answer_reading _ _ _ _ i A))|exact (proj2 (answer_reading _ _ _ _ 0 A))].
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
  - destruct (answers_more _ _ S) as ((l & E1) & k & E2). apply TlMade; [rewrite E2|rewrite E1]; apply nth_more; assumption.
  - apply TlDone. exact (proj1 (mode_still _ _ _ _ _ _ (role_fstep _ _ S) H)).
  - apply TlSilent. destruct (mode_still _ _ _ _ _ _ (role_fstep _ _ S)) as (_ & _ & _ & _ & _ & Q); [cbn; congruence|exact (proj1 (Q H))].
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
  intros R T. destruct (made_why _ _ _ _ R T) as (e & E & _). destruct (nth_error_split _ _ E) as (l & k & Q & L). exists e, (texts l), (texts k). split; [exact E|]. pose proof (file_text _ _ _ _ _ (role_file _ R)) as Tx. cbn [pair_of fst] in Tx. rewrite <- Tx, Q.
  split; [unfold texts; rewrite map_app, concat_app; reflexivity|]. apply TlPlain. pose proof (SayResp (cd_mem cd) _ _ _ E) as Sy. rewrite Q, firstn_app, L, Nat.sub_diag, <- L, firstn_all, app_nil_r in Sy. rewrite L in Sy at 1. exact Sy.
Qed.

(** ** On each connection of any system *)
Section MANY.
Variables (I W : Type) (view : W -> svc file_role I) (start : W -> Prop) (step : W -> W -> Prop) (h : nat -> W) (M : nat).
Hypotheses (Ho : Hosted file_role I view start step) (H : Hist.Hist start step h M).
Local Abbreviation at_ n c := (v_or (view (h n)) c).
Theorem hosted_record n c : n <= M -> rrun (at_ n c) /\ frun_ (pair_of (at_ n c)) /\ covers_down (f_st (at_ n c)) (v_in (view (h n)) c) /\ Forall2 (Explained (f_st (at_ n c))) (s_resp (f_st (at_ n c))) (f_log (at_ n c)).
Proof. intros L. destruct (hosted_runs _ _ _ _ _ _ _ _ _ c (fb_fit _ file_fed) Ho H L) as (R & C). split; [exact R|]. split; [exact (role_file _ R)|]. split; [exact C|exact (record_right _ R)]. Qed.
Theorem hosted_tells n m c f : n <= m -> m <= M -> tells (at_ n c) f -> tells (at_ m c) f.
Proof. intros L K T. exact (told_on file_service _ _ _ _ _ _ _ _ _ (c, f) file_fits Ho H L K T). Qed.
(** Behind a 412 of the filter or a failed write: whatever still comes on the
    connection, and whatever happens on the others. *)
Theorem done_stays n m c : n <= m -> m <= M -> tells (at_ n c) Done -> s_resp (f_st (at_ m c)) = s_resp (f_st (at_ n c)) /\ f_log (at_ m c) = f_log (at_ n c) /\ s_got (f_st (at_ m c)) = s_got (f_st (at_ n c)) /\ s_lives (f_st (at_ m c)) = s_lives (f_st (at_ n c)).
Proof.
  intros L K T. induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (A & B & C & D). pose proof (hosted_tells n m c Done L ltac:(lia) T) as Tm. inversion Tm as [| |Nl| |].
  destruct (each_maybe _ _ _ _ c (ho_step _ _ _ _ _ Ho _ _ (Hist.hi_step _ _ _ _ H m K))) as [->|S]; [auto|]. destruct (mode_still _ _ _ _ _ _ (role_fstep _ _ S) Nl) as (_ & R & G & Lv & _). cbn [pair_of fst] in *.
  assert (Lg : f_log (at_ (Datatypes.S m) c) = f_log (at_ m c)) by (destruct S as [? ? ? ? ? ? ?|? ? ? ? ? ? ? ? E ?|? ? ? ? ? ? ? ? ? E]; cbn [f_st f_log] in *; [reflexivity|rewrite E in R; destruct (no_add _ _ (eq_sym R))..]).
  repeat split; congruence.
Qed.
Theorem silent_stays n m c : n <= m -> m <= M -> tells (at_ n c) Silent -> s_wire (f_st (at_ m c)) = s_wire (f_st (at_ n c)) /\ length (s_wire (f_st (at_ m c))) < length (texts (s_resp (f_st (at_ m c)))).
Proof.
  intros L K T. assert (E : s_wire (f_st (at_ m c)) = s_wire (f_st (at_ n c))).
  { induction L as [|m L IH]; [reflexivity|]. rewrite <- IH by lia. pose proof (hosted_tells n m c Silent L ltac:(lia) T) as Tm. inversion Tm as [| | |Mu|].
    destruct (each_maybe _ _ _ _ c (ho_step _ _ _ _ _ Ho _ _ (Hist.hi_step _ _ _ _ H m K))) as [->|S]; [reflexivity|]. destruct (mode_still _ _ _ _ _ _ (role_fstep _ _ S)) as (_ & _ & _ & _ & _ & Q); [cbn; congruence|exact (proj1 (proj2 (Q Mu)))]. }
  split; [exact E|]. pose proof (hosted_tells n m c Silent L K T) as Tm. inversion Tm as [| | |Mu|]. destruct (hosted_record m c K) as (_ & R & _). exact (proj2 (proj2 (mute_short _ _ _ _ _ _ R Mu (Fg0 _ _ _ _ _)))).
Qed.
End MANY.
(** With any proxy at all in front of one connection of it. *)
Theorem beside_any P Cl B h M n : Hist.jo_hist P file_role Cl B h M -> n <= M -> let x := jo_or (h n) in
  rrun x /\ covers_down (f_st x) (jo_net (h n)) /\ Forall2 (Explained (f_st x)) (s_resp (f_st x)) (f_log x).
Proof. intros H L x. destruct (hosted_record unit _ _ _ _ _ _ (joint_hosts P file_role Cl B) H n tt L) as (R & _ & C & E). auto. Qed.
End ROLE.
