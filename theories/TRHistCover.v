(** * SD-2.0-X-A: controls for the other mechanisms with messages against
      the rules

    As [TRHistSame] does for PH-01, 02, 04 and 07.  The client is that of
    the desync, and does the same.

    - [meant_split], [meant_short], [meant_pieces], [meant_long] (PH-09 and
      23, 19, 20, 22): the message does not say to a reader of HTTP/1.1
      where its writer ends it.  The server of these controls has the
      writer's own way ([by_ser]): it takes what [H1Ser.ser] makes of a
      request.  No server need have it; what is shown is that the core has
      nothing against the messages;
    - [late_answer] (PH-06): the client has a request without content that
      says a length.  The server ends it at its header section, answers,
      and takes the next request by itself.
    - [cover_core], [cover_calm]: of two executions that are event by event
      alike ([Like]: pieces as long, written and arrived; the server takes
      each request at the same place, with the same method, and goes on in
      the same way; all else the same) the core of [Wire] holds of both or
      of none, and there is a desync by [deeds1] in both or in none.  Of
      [deeds_], with what the server is bound to, they say nothing: for
      that see each execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx FwdSer QARead QARecv QAKeep TRCommon TRHop HXWrite HXWriteEx TRHistMech TRHistEx TRHistAny TRBook TRNumber TRDesync TRPledge TRHistPart TRHistAnyEx TRRelock TRHistSame TRSettled TRNeed.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Another request as long, in the same place *)
Inductive like : xev -> xev -> Prop :=
| L_same e : like e e
| L_start i q q' u u' a : len u = len u' -> like (XcStart i q u a) (XcStart i q' u' a)
| L_write v v' : len v = len v' -> like (XcWrite v) (XcWrite v')
| L_come v v' : len v = len v' -> like (XsArrive v) (XsArrive v')
| L_take i q q' a z m due : req_method q = req_method q' -> like (XsTake i (Took q) a z m due) (XsTake i (Took q') a z m due).
Definition Like := Forall2 like.
Lemma like_back e e' : like e e' -> like e' e.
Proof. intros []; constructor; auto. Qed.
Lemma like_sym t t' : Like t t' -> Like t' t.
Proof. induction 1; constructor; [now apply like_back|assumption]. Qed.
Lemma flat_like {A} (g : xev -> list A) t t' : (forall e e', like e e' -> g e = g e') -> Like t t' -> flat_map g t = flat_map g t'.
Proof. intros H. induction 1 as [|e e' t t' L _ IH]; [reflexivity|]. cbn. now rewrite (H _ _ L), IH. Qed.
Ltac by_like := let L := fresh in intros ? ? L; destruct L; reflexivity.
Lemma gives_like t t' : Like t t' -> gives_ t = gives_ t'. Proof. apply flat_like. by_like. Qed.
Lemma files_like t t' : Like t t' -> files_ t = files_ t'. Proof. apply flat_like. by_like. Qed.
Lemma outs_like t t' : Like t t' -> outs ToClient t = outs ToClient t'. Proof. apply flat_like. by_like. Qed.
Lemma wrote_like t t' : Like t t' -> wrote_ t = wrote_ t'. Proof. intros L. unfold wrote_. now rewrite (outs_like _ _ L). Qed.
Lemma enter_like b e e' : like e e' -> enter b e = enter b e'.
Proof. intros L. destruct b, L as [e|i q q' u u' a E|v v' E|v v' E|i q q' a z m due E]; try reflexivity. cbn. now rewrite E. Qed.
Lemma book_like t t' : Like t t' -> book_of t = book_of t'.
Proof. unfold book_of. intros L. generalize book0. induction L as [|e e' t t' E _ IH]; intros b; [reflexivity|]. cbn. now rewrite (enter_like _ _ _ E), IH. Qed.
Lemma begun_like t t' : Like t t' -> Forall2 (fun y y' => qi_at y = qi_at y' /\ len (qi_text y) = len (qi_text y')) (begun t) (begun t').
Proof.
  unfold begun. induction 1 as [|e e' t t' L _ IH]; [constructor|]. cbn [flat_map]. apply Forall2_app; [|exact IH]. destruct L as [e|i q q' u u' a E|v v' E|v v' E|i q q' a z m due E]; try constructor; auto. induction (ev_begun e); constructor; auto.
Qed.
Lemma nth_like {A} (R : A -> A -> Prop) l l' : Forall2 R l l' -> forall i y, nth_error l i = Some y -> exists y', nth_error l' i = Some y' /\ R y y'.
Proof. induction 1 as [|x x' l l' E _ IH]; intros [|i] y Y; try discriminate Y; [injection Y as <-; exists x'; auto|exact (IH _ _ Y)]. Qed.
Lemma cut_like t1 t2 t' : Like (t1 ++ t2) t' -> exists u1 u2, t' = u1 ++ u2 /\ Like t1 u1 /\ Like t2 u2.
Proof. intros L. apply Forall2_app_inv_l in L as (u1 & u2 & A & B & ->). eauto. Qed.
Lemma logged_like t t' : Like t t' -> map amethod (logged t) = map amethod (logged t').
Proof. unfold logged. induction 1 as [|e e' t t' L _ IH]; [reflexivity|]. cbn [flat_map]. rewrite !map_app, IH. f_equal. destruct L as [e|i q q' u u' a E|v v' E|v v' E|i q q' a z m due E]; try reflexivity. cbn. now rewrite E. Qed.
Lemma heading_like t t' : Like t t' -> heading t = heading t'.
Proof.
  unfold heading. intros L. match goal with |- fold_left ?F _ _ = _ => assert (G : forall h, fold_left F t h = fold_left F t' h); [|apply G] end.
  induction L as [|e e' t t' E _ IH]; intros h; [reflexivity|]. cbn [fold_left]. destruct E; apply IH.
Qed.
Lemma settled_like t t' g m : Like t t' -> Settled t g m -> Settled t' g m.
Proof.
  intros L (t1 & e & t2 & -> & I & M). apply cut_like in L as (u1 & u2 & -> & L1 & L2). inversion L2 as [|? e' ? u3 E L3]; subst. exists u1, e', u3. split; [reflexivity|].
  assert (Q : option_map amethod (nth_error (logged t1) (ri_group g)) = option_map amethod (nth_error (logged u1) (ri_group g))) by (rewrite <- !nth_error_map, (logged_like _ _ L1); reflexivity).
  destruct E as [e|i q q' u u' a E|v v' E|v v' E|i q q' a z m0 due E]; try (now destruct I). split; [exact I|]. rewrite <- M. destruct e; try (exact (eq_sym Q)). cbn. now rewrite (heading_like _ _ L1).
Qed.
Lemma shut_like t t' : Like t t' -> In XsShut t -> In XsShut t'.
Proof. induction 1 as [|e e' t t' E _ IH]; intros I; [exact I|]. destruct I as [->|I]; [left; now inversion E|right; exact (IH I)]. Qed.
Lemma commits_like t t' g z e : Like t t' -> Commits t g z e -> Commits t' g z e.
Proof.
  intros L C. pose proof (wrote_like _ _ L) as W. inversion C as [Lt|F Lt|m k St U Le|m r St U Lt Sh]; subst; rewrite W in *; [now apply C_sent|now apply C_more|eapply C_done; [exact (settled_like _ _ _ _ L St)|exact U|exact Le]|].
  eapply C_shut; [exact (settled_like _ _ _ _ L St)|unfold put_of in *; rewrite <- W; exact U|exact Lt|exact (shut_like _ _ L Sh)].
Qed.
Theorem wire_like t t' x : Like t t' -> Wire t x -> Wire t' x.
Proof.
  intros L W. pose proof (begun_like _ _ L) as Bg. destruct W as [i y N|t1 t2 a n h E I|t1 t2 g l s z e E I C|i a z h s I|g l s a n I N|g l s I N|g s I|i a z s I Lt].
  - destruct (nth_like _ _ _ Bg _ _ N) as (y' & N' & A & T). rewrite A, T. exact (W_req _ _ _ N').
  - subst t. apply cut_like in L as (u1 & u2 & -> & L1 & _). rewrite (book_like _ _ L1) in I. exact (W_got _ u1 u2 _ _ _ eq_refl I).
  - subst t. apply cut_like in L as (u1 & u2 & -> & L1 & _). rewrite (gives_like _ _ L1) in I. exact (W_give _ u1 u2 _ _ _ _ _ eq_refl I (commits_like _ _ _ _ _ L1 C)).
  - rewrite (files_like _ _ L) in I. exact (W_file _ _ _ _ _ _ I).
  - rewrite (gives_like _ _ L) in I. rewrite (book_like _ _ L) in N. exact (W_for _ _ _ _ _ _ I N).
  - rewrite (gives_like _ _ L) in I. rewrite (book_like _ _ L) in N. exact (W_none _ _ _ _ I N).
  - rewrite (gives_like _ _ L) in I. exact (W_out_s _ _ _ I).
  - rewrite (files_like _ _ L) in I. exact (W_out_c _ _ _ _ _ I Lt).
Qed.
Theorem deeds_like t t' x : Like t t' -> deeds1 t x -> deeds1 t' x.
Proof.
  intros L H. pose proof (begun_like _ _ L) as Bg. destruct H as [i y N|i y N|t1 t2 a n f E I|g l s I F|g l s I|g l s I F Sh|g l s I|g l s a n I N|g l s I N|i a z f s I Lt|i a z f s p I Lt|i a z f s I Lt];
    rewrite ?(gives_like _ _ L), ?(files_like _ _ L), ?(book_like _ _ L), ?(wrote_like _ _ L) in *.
  - destruct (nth_like _ _ _ Bg _ _ N) as (y' & N' & A & T). rewrite A, T. exact (H_ask _ _ _ N').
  - destruct (nth_like _ _ _ Bg _ _ N) as (y' & N' & A & T). rewrite A. exact (H_asked _ _ _ N').
  - subst t. apply cut_like in L as (u1 & u2 & -> & L1 & _). rewrite (book_like _ _ L1) in I. exact (H_take _ u1 u2 _ _ _ eq_refl I).
  - eapply H_reply; eassumption.
  - eapply H_reply_out; eassumption.
  - eapply H_reply_shut; [eassumption|exact F|exact (shut_like _ _ L Sh)].
  - eapply H_then_s; eassumption.
  - eapply H_made; eassumption.
  - eapply H_unasked; eassumption.
  - eapply H_read; eassumption.
  - eapply H_used; eassumption.
  - eapply H_then_c; eassumption.
Qed.
Theorem cover_core t t' : Like t t' -> (Core (Wire t) <-> Core (Wire t')).
Proof. intros L. split; apply core_less; intros x; apply wire_like; [now apply like_sym|exact L]. Qed.
Theorem cover_calm t t' : Like t t' -> (Desync (deeds1 t) <-> Desync (deeds1 t')).
Proof. intros L. split; intros D; refine (desync_more _ _ _ D); intros x; apply deeds_like; [exact L|now apply like_sym]. Qed.
(** The same of what the server is bound to, where it never stands within a
    request. *)
Lemma fine_whole t : Core (Wire t) -> ~ Desync (deeds1 t) -> never_in t = true -> Fine t /\ forall r cc sc, ~ Desync (deeds_ r cc sc t).
Proof.
  intros C N I. apply core_parts in C as [L O]. split.
  - split; [now apply core_parts|]. split; [exact N|]. intros r cc sc. apply core_parts. split; [exact (proj1 (line_none r cc sc _ _ I) L)|exact (proj1 (others_plus r cc sc _ t) O)].
  - intros r cc sc D. apply N. refine (desync_more _ _ _ D). intros d [H|(a & n & B & _)]; [exact H|destruct (none_bound _ _ _ _ _ _ I B)].
Qed.
Lemma fine_quiet t : settled t = true -> never_in t = true -> Fine t /\ forall r cc sc, ~ Desync (deeds_ r cc sc t).
Proof. intros S I. destruct (settled_fine _ S) as [A B]. exact (fine_whole _ A B I). Qed.

(** ** The server that has the writer's own way *)
Definition by_ser : rule := mkRule (fun v a m due z => exists q, a = Took q /\ v_in v = ser q ++ z /\ m = Reading /\ due = false) (fun _ _ => False) (fun _ _ _ => False).
Ltac as_ser q := take_ ltac:(exists q; split; [reflexivity|]; split; [vm_compute; reflexivity|split; reflexivity]).
Definition Good (w : wrule) (c : ccfg) (r : rule) (t : list xev) : Prop := (exists b, WRun w (kstd c) r c px t b) /\ Fine t /\ forall r' cc sc, ~ Desync (deeds_ r' cc sc t).
Theorem meant_split : Good as_is cl2 by_ser (whole_ q9 q9 u9) /\ Good as_is cx by_ser (whole_ q9 q9 u9).
Proof.
  split; (split; [|apply fine_quiet; vm_compute; reflexivity]); unfold whole_, asked_.
  - wbegin as_is (kstd cl2) by_ser cl2 px. wgo (XcStart 0 q9 u9 0); [reflexivity|]. wgo (XcWrite u9). wgo (XsArrive u9). wgo (XsTake 0 (Took q9) 0 (len u9) Reading false); [as_ser q9|]. wdone.
  - wbegin as_is (kstd cx) by_ser cx px. wgo (XcStart 0 q9 u9 0); [reflexivity|]. wgo (XcWrite u9). wgo (XsArrive u9). wgo (XsTake 0 (Took q9) 0 (len u9) Reading false); [as_ser q9|]. wdone.
Qed.
Theorem meant_short : Good as_is cx by_ser (whole_ q19 q19 u19).
Proof.
  split; [|apply fine_quiet; vm_compute; reflexivity]. unfold whole_, asked_. wbegin as_is (kstd cx) by_ser cx px. wgo (XcStart 0 q19 u19 0); [reflexivity|]. wgo (XcWrite u19). wgo (XsArrive u19). wgo (XsTake 0 (Took q19) 0 (len u19) Reading false); [as_ser q19|]. wdone.
Qed.
Theorem meant_pieces : Good as_is cx by_ser (whole_ q20 q20 u20).
Proof.
  split; [|apply fine_quiet; vm_compute; reflexivity]. unfold whole_, asked_. wbegin as_is (kstd cx) by_ser cx px. wgo (XcStart 0 q20 u20 0); [reflexivity|]. wgo (XcWrite u20). wgo (XsArrive u20). wgo (XsTake 0 (Took q20) 0 (len u20) Reading false); [as_ser q20|]. wdone.
Qed.
Definition two_meant := firstn 5 long_ ++ [XsTake 0 (Took q22) 0 (len u22) Reading false; XsTake 1 (Took qb) (len u22) (len u22 + len gb) Reading false].
Theorem meant_long : Good as_is cx by_ser two_meant.
Proof.
  split; [|apply fine_quiet; vm_compute; reflexivity]. unfold two_meant. cbn [firstn long_ app]. wbegin as_is (kstd cx) by_ser cx px. wgo (XcStart 0 q22 u22 0); [reflexivity|]. wgo (XcWrite u22). wgo (XcStart 1 qb gb (len u22)); [reflexivity|]. wgo (XcWrite gb). wgo (XsArrive (u22 ++ gb)).
  wgo (XsTake 0 (Took q22) 0 (len u22) Reading false); [as_ser q22|]. wgo (XsTake 1 (Took qb) (len u22) (len u22 + len gb) Reading false); [as_ser qb|]. wdone.
Qed.

(** ** PH-06 *)
Definition answered_ (q q' : request) (u : bytes) : list xev := [XcStart 0 q u 0; XcWrite u; XsArrive u; XsTake 0 (Took q') 0 (len u) Reading false; XsAnswer 0 [o1] false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend;
  XcStart 1 qb gb (len u); XcWrite gb; XsArrive gb; XsTake 1 (Took qb) (len u) (len u + len gb) Reading false].
Definition late_ := answered_ q6 (bare q6) u6.
Definition pad_q := mkRequest (B "GET") (B "/" ++ repeat (Byte.x61) (len u6 - len (ser (mkRequest (B "GET") (B "/") (1, 1) [host] [] [])))) (1, 1) [host] [] [].
Definition pad_u := ser pad_q.
Lemma pad_as_long : len pad_u = len u6. Proof. vm_compute. reflexivity. Qed.
Definition kept_ := answered_ pad_q pad_q pad_u.
Lemma late_like : Like late_ kept_.
Proof. unfold late_, kept_, answered_. rewrite pad_as_long. repeat (constructor; [solve [apply L_same|constructor; first [reflexivity|symmetry; exact pad_as_long]]|]). constructor. Qed.
Ltac wans g := match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => apply plain; [reflexivity|reflexivity|refine (x_answer c d k s _ (ri_rsp g) (ri_text g) _ _ _ _ _ _ _ _ _ _); yes3] end.
Ltac wback := apply plain; [reflexivity|reflexivity|match goal with |- XStep ?c ?d (?k, ?s) (XsWrite ?v) _ => refine (x_swrite c d k s v _ _ _ _); yes3 | |- XStep ?c ?d (?k, ?s) (XcArrive ?v) _ => refine (x_arrive c d k s v _ _ _); yes3 end].
Lemma head_u6 : By_head u6 []. Proof. eexists lenient_req, _, _. apply head_any. vm. Qed.
Theorem late_run : exists b, WRun as_is (kstd cl2) lf_ends cl2 px late_ b.
Proof.
  pose proof ok3_text as Ok. unfold late_, answered_. wbegin as_is (kstd cl2) lf_ends cl2 px. wgo (XcStart 0 q6 u6 0); [reflexivity|]. wgo (XcWrite u6). wgo (XsArrive u6).
  wgo (XsTake 0 (Took (bare q6)) 0 (len u6) Reading false); [stops q6 head_u6|]. wgo (XsAnswer 0 [o1] false); [wans o1|]. wgo (XsWrite ok3); [wback|]. wgo (XcArrive ok3); [wback|].
  wgo (XcRead 0 ok3_r 0 (len ok3) true MSend); [hears q6 CKeep (@nil byte) ltac:(cbn [kr_read kstd c_end c_in]; exact (ok3_reads _ []))|].
  wgo (XcStart 1 qb gb (len u6)); [reflexivity|]. wgo (XcWrite gb). wgo (XsArrive gb). wgo (XsTake 1 (Took qb) (len u6) (len u6 + len gb) Reading false); [stops qb whole_get|]. wdone.
Qed.
Theorem kept_run : exists b, WRun strictly (kstd cl2) (std px) cl2 px kept_ b.
Proof.
  pose proof ok3_text as Ok. unfold kept_, answered_. assert (T : exists cl, ReqOctets strict pad_u pad_q cl) by (exists false; apply req_text; vm).
  assert (Fp : HFXPairEx.Fine pad_q) by (apply HFXPairEx.fine; vm_compute; reflexivity).
  wbegin strictly (kstd cl2) (std px) cl2 px. wgo (XcStart 0 pad_q pad_u 0); [exact T|]. wgo (XcWrite pad_u). wgo (XsArrive pad_u).
  wgo (XsTake 0 (Took pad_q) 0 (len pad_u) Reading false); [serves pad_q|]. wgo (XsAnswer 0 [o1] false); [wans o1|]. wgo (XsWrite ok3); [wback|]. wgo (XcArrive ok3); [wback|].
  wgo (XcRead 0 ok3_r 0 (len ok3) true MSend); [hears pad_q CKeep (@nil byte) ltac:(cbn [kr_read kstd c_end c_in]; exact (ok3_reads _ []))|].
  wgo (XcStart 1 qb gb (len pad_u)); [exact (ex_intro _ _ tb_text)|]. wgo (XcWrite gb). wgo (XsArrive gb). wgo (XsTake 1 (Took qb) (len pad_u) (len pad_u + len gb) Reading false); [serves qb|]. wdone.
Qed.
Theorem late_answer : Good as_is cl2 lf_ends late_.
Proof.
  split; [exact late_run|]. destruct kept_run as (b & R). apply write_hf in R. destruct (fine_none_ _ _ _ _ R ltac:(vm_compute; reflexivity)) as [C N].
  apply fine_whole; [exact (proj2 (cover_core _ _ late_like) C)|intros D; exact (N (proj1 (cover_calm _ _ late_like) D))|vm_compute; reflexivity].
Qed.

(** ** The client is the same *)
Definition clients (t : list xev) : list xev := filter (fun e => negb (server_ev e)) t.
Theorem same_side : clients (whole_ q9 q9 u9) = clients two_one /\ clients (whole_ q19 q19 u19) = clients short_ /\ clients (whole_ q20 q20 u20) = clients unmeant_ /\ clients two_meant = clients long_ /\ clients late_ = clients early_.
Proof. repeat split. Qed.
(** With the pledges on the side of the deeds too, for the four of
    [TRHistSame]. *)
Theorem same_bound r cc sc : ~ Desync (deeds_ r cc sc (whole_ q1 (bare q1) u1)) /\ ~ Desync (deeds_ r cc sc (whole_ q2 (bare q2) u2)) /\ ~ Desync (deeds_ r cc sc (whole_ q4 (bare q4) u4)) /\ ~ Desync (deeds_ r cc sc (whole_ q7 q7' u7)).
Proof. split; [|split; [|split]]; apply fine_quiet; vm_compute; reflexivity. Qed.
