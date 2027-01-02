(** * DELTA-O96 (file NgxHand): making a response and writing it, apart

    In [NgxOrigin], [NgxServe] and [NgxFileRun] a handler gives a response at
    once: its whole text is there, and then it is written, part by part.  In
    the program the text is handed on in pieces, and what was handed on
    before may be written, or wait, or fail, between two of them.  Here are
    the steps for that, for any origin.

    Three parts are kept apart:
    - what was chosen: a response [r], with its fields and its length;
    - what was handed on for it ([e_text]), piece by piece.  The head comes
      first and whole (ngx_http_header_filter); of the octets behind it
      nothing is supposed, neither what they are nor how many;
    - what was written ([s_wire]): always a front part of what was handed on.

    Read by hand in nginx 1.31.10:
    - ngx_http_write_filter adds what it is given to the end of [r->out], and
      sends from the front; it gives back NGX_OK, or NGX_AGAIN if something
      waits; once [c->error] is set it takes nothing and sends nothing;
    - ngx_http_finalize_request does not finish a request while something
      waits, and ngx_http_writer sends it later; so a connection is kept only
      if nothing waits and nothing is to come ([NgxSide.NFinResp]);
    - ngx_http_test_expect sends the 100 by itself.  If only a part of it was
      taken, it sets [c->error]: nothing is written any more.

    The steps ([handed]), beside those of an older origin [old]:
    - [HsOpen]: a handler hands on the first piece, with the head, and is not
      done; [HsMore]: another piece, perhaps the last;
    - [HsPart]: a part of the 100 is written, and then no more.

    The rule is wider than the program: it does not say which of these
    executions are executions of the program.

    - [hand_client], [hand_onward], [hand_text], [hand_once], [hand_reading]:
      what is known of the other steps holds of these;
    - [planned]: the executions in which the pieces of each response, one
      behind the other, are its text.  [planned_old]: with the rest of the
      open response filled in, each of them is an execution of [old], with the
      same octets read and written.  So what is proved of [old] holds of
      them, and of no others without a new proof.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxContent NgxChunk NgxBodies NgxServe NgxFileRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The steps, on the state of the connection *)
(** The open response gets another piece; [u]: and there is more to come. *)
Inductive more (x : bytes) (u : bool) : st -> st -> Prop :=
| MoreGives s lf b kp bg at0 tb nx out g w t k ls E F n y : x <> [] \/ u = false ->
    more x u (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k ls (E ++ [OutEv n true y Open]) F)
      (N (Some (Obj s true lf true (b ++ x) u kp bg at0 tb)) nx out false g w t k ls (E ++ [OutEv n true (y ++ x) (if u then Open else Whole)]) F).
Inductive part100 (cd : code) : st -> st -> Prop :=
| PartGives o nx out g w k ls E F x y : o_hand o = true -> o_sent o = false -> cd_expect cd (o_c o) -> s100 = x ++ y -> x <> [] -> y <> [] ->
    part100 cd (N (Some o) nx out false g w false k ls E F)
      (N (Some o) nx out false g (w ++ x) true k ls (E ++ [OutEv (now (N (Some o) nx out false g w false k ls E F)) false x Cut]) F).
Inductive hand (cd : code) (s s' : st) : Prop :=
| HdOpen h b : answer h b true s s' -> hand cd s s'
| HdMore x u : more x u s s' -> hand cd s s'
| HdPart : part100 cd s s' -> hand cd s s'.

(** ** What is known of the other steps *)
Lemma hand_same cd s s' : hand cd s s' -> Same s s'.
Proof.
  intros [h b A|x u M|P]; [exact (answer_same _ _ _ _ _ A)|destruct M|destruct P]; (split; try reflexivity); do 2 eexists; (split; [reflexivity|]); (split; [reflexivity|]); repeat split; auto.
Qed.
Lemma hand_client cd s s' : hand cd s s' -> client cd s s'. Proof. intros H. exact (KSame _ _ _ (hand_same _ _ _ H)). Qed.
Lemma hand_open cd s s' : hand cd s s' -> s_shut s = false. Proof. intros [h b A|x u M|P]; [destruct A|destruct M|destruct P]; reflexivity. Qed.
Lemma more_onward x u s s' : more x u s s' -> Onward s s'.
Proof.
  intros M. destruct M as [s lf b kp bg at0 tb nx out g w t k ls E F n y _]. split; unfold begun; cbn [s_cur s_lives s_got s_wire s_octs s_resp o_left o_beg o_tb]; auto using more_refl.
  intros m e Q. destruct (Nat.lt_ge_cases m (length E)) as [L|L].
  - rewrite nth_error_app1 in Q by exact L. split; [rewrite !firstn_app; replace (m - length E) with 0 by lia; reflexivity|]. exists e. rewrite nth_error_app1 by exact L. auto.
  - rewrite nth_error_app2 in Q by exact L. destruct (m - length E) as [|i] eqn:D; [|destruct i; discriminate Q]. cbn in Q. injection Q as <-. split; [rewrite !firstn_app, D; reflexivity|].
    eexists. rewrite nth_error_app2, D by exact L. split; [reflexivity|]. repeat split; auto. discriminate.
Qed.
Lemma hand_onward cd s s' : hand cd s s' -> Onward s s'.
Proof.
  intros [h b A|x u M|P]; [exact (answer_onward _ _ _ _ _ A)|exact (more_onward _ _ _ _ M)|]. destruct P. split; [unfold begun|..|apply resp_more]; cbn [s_cur s_lives s_got s_wire s_octs s_resp]; auto using more_refl, more_app.
Qed.
Lemma hand_text cd s s' : hand cd s s' -> Text s -> Text s'.
Proof.
  intros [h b A|x u M|P]; [exact (answer_text _ _ _ _ _ A)| |]; intros (T & W); unfold Text, waits in *.
  - destruct M. cbn [s_cur s_out s_wire s_resp o_rest o_sent] in *. split; [|discriminate]. rewrite texts_app in *. unfold texts at 2 in T. unfold texts at 2. cbn in *. rewrite app_nil_r in *. rewrite !app_assoc in *. congruence.
  - destruct P as [o nx out g w k ls E F x y Ho So _ _ _ _]. cbn [s_cur s_out s_wire s_resp] in *. specialize (W So). split; [|auto]. rewrite texts_app, T, W, !app_nil_r. unfold texts. cbn. rewrite app_nil_r. reflexivity.
Qed.
Lemma hand_dflt cd s s' : hand cd s s' -> Dflt s -> Dflt s'.
Proof.
  intros H [C T W U]. destruct H as [h b A|x u M|P]; [destruct A; subst a|destruct M|destruct P]; split; cbn [s_ctl s_octs s_cur] in *; auto; intros o1 [= <-] _; try exact (U _ eq_refl eq_refl); intros Lf Kb; exact (W _ eq_refl eq_refl Lf Kb).
Qed.
Lemma hand_reading cd s s' i : hand cd s s' -> reading_of s' i = reading_of s i /\ s_got s' = s_got s /\ s_octs s' = s_octs s /\ s_lives s' = s_lives s /\ begun s' = begun s.
Proof. intros [h b A|x u M|P]; [destruct A|destruct M|destruct P]; repeat split; reflexivity. Qed.
Lemma once_opens h b u s s' : answer h b u s s' -> Once s -> Once s'.
Proof.
  intros A [Nd B D]. destruct A as [s lf kp bg at0 tb nx out g w t k ls E F _]. subst a. set (a := N _ _ _ _ _ _ _ _ _ _ _) in *. set (v := if u then Open else Whole).
  assert (Fs : finals (N (Some (Obj s true lf true b u kp bg at0 tb)) nx (out ++ h) false g w t k ls (E ++ [OutEv (now a) true (h ++ b) v]) F) = finals a ++ [now a]) by (unfold finals; cbn [s_resp]; rewrite filter_app, map_app; reflexivity).
  split; cbn [s_cur s_lives].
  - rewrite Fs. apply NoDup_app; [exact Nd|repeat constructor; intros []|]. intros n I [<-|[]]. destruct (B _ I) as [Q|(_ & o1 & Q1 & Q2)]; [lia|]. cbn [a s_cur] in Q1. injection Q1 as <-. discriminate Q2.
  - intros n I. rewrite Fs in I. change (now (N (Some (Obj s true lf true b u kp bg at0 tb)) nx (out ++ h) false g w t k ls (E ++ [OutEv (now a) true (h ++ b) v]) F)) with (now a).
    apply in_app_or in I as [I|[<-|[]]]; [destruct (B _ I) as [Q|(Q & _)]; [auto|]|]; (right; split; [auto|eexists; split; reflexivity]).
  - intros o1 [= <-] L1. exact (D _ eq_refl L1).
Qed.
Lemma hand_once cd s s' : hand cd s s' -> Once s -> Once s'.
Proof.
  intros [h b A|x u M|P] O; [exact (once_opens _ _ _ _ _ A O)|destruct M|destruct P]; refine (once_move _ _ _ _ _ _ O).
  all: try (unfold finals; cbn [s_resp]; rewrite !filter_app, !map_app; cbn; rewrite ?app_nil_r; reflexivity).
  all: try reflexivity.
  - intros _. eexists. split; reflexivity.
  - intros o1 [= <-] L1. exact (on_full _ O _ eq_refl L1).
  - auto.
  - intros o1 [= <-] L1. exact (on_full _ O _ eq_refl L1).
Qed.

(** ** The origin with a mode and a record *)
Record role_of (W : Type) := Role { f_st : st; f_mode : mode; f_log : list W }.
Arguments Role {W}. Arguments f_st {W}. Arguments f_mode {W}. Arguments f_log {W}.
Definition resp_head (r : resp) : bytes := head_text (r_code r) (r_why r) (resp_fields r).
Lemma resp_parts m r : resp_text m r = resp_head r ++ resp_body m r. Proof. apply text_head. Qed.
(** A body that was refused is answered with its error ([NgxChunk.Answers_error]). *)
Definition Fits_error (c : cst) (r : resp) : Prop := match c_ph c with PEnd e => match e with EBody _ | EEarly _ _ => body_error e (r_code r) /\ r_keep r = false | _ => True end | _ => True end.

Section HANDED.
Variables (cd : code) (W : Type).
Variable old : role_of W -> role_of W -> Prop.
(** Which response may be chosen for this request and this method, the entry for
    it, and the mode behind it. *)
Variable picks : obj -> bytes -> resp -> W -> mode -> Prop.
Variable w100 : W.
(** A handler is at its answer: where [NgxServe.Serving] has it. *)
Record Ready (s : st) (o : obj) (m : bytes) (r : resp) : Prop := mkReady {
  rd_cur : s_cur s = Some o; rd_call : k_call (s_ctl s) = Back Discarded; rd_meth : Meth (o_c o) m; rd_whole : o_left o = false -> whole (o_c o); rd_ok : resp_ok r; rd_count : counted r }.
Inductive handed : role_of W -> role_of W -> Prop :=
| HsOld x y : old x y -> handed x y
| HsOpen s s' L h b o m r w md : answer h b true s s' -> Ready s o m r -> picks o m r w md -> starts (resp_head r) (h ++ b) -> handed (Role s Live L) (Role s' md (L ++ [w]))
| HsMore s s' md L x u : more x u s s' -> md <> Mute -> handed (Role s md L) (Role s' md L)
| HsPart s s' L : part100 cd s s' -> k_call (s_ctl s) = Inside Discarded -> handed (Role s Live L) (Role s' Mute (L ++ [w100])).
Theorem handed_cases x y : handed x y -> old x y \/ hand cd (f_st x) (f_st y).
Proof. intros [a b S|s s' L h b o m r w md A _ _ _|s s' md L a u M _|s s' L P _]; [auto|right; exact (HdOpen _ _ _ _ _ A)|right; exact (HdMore _ _ _ _ _ M)|right; exact (HdPart _ _ _ P)]. Qed.

(** ** When the pieces are the text *)
Inductive run_of (step : role_of W -> role_of W -> Prop) : role_of W -> Prop := Ro0 : run_of step (Role s0 Live []) | RoS x y : run_of step x -> step x y -> run_of step y.
(** [z]: what is still to be handed on for the open response. *)
Inductive planned : role_of W -> bytes -> Prop :=
| Pl0 : planned (Role s0 Live []) []
| PlOld x y z : planned x z -> old x y -> planned y z
| PlOpen s s' L h b o m r w md z z0 : planned (Role s Live L) z0 -> answer h b true s s' -> Ready s o m r -> picks o m r w md -> starts (resp_head r) (h ++ b) -> (h ++ b) ++ z = resp_text m r -> planned (Role s' md (L ++ [w])) z
| PlMore s s' md L x u z : planned (Role s md L) (x ++ z) -> more x u s s' -> md <> Mute -> (u = false -> z = []) -> planned (Role s' md L) z.
Theorem planned_handed x z : planned x z -> run_of handed x.
Proof.
  induction 1 as [|x y z _ IH S|s s' L h b o m r w md z z0 _ IH A R P St _|s s' md L x u z _ IH M N _]; [constructor|..]; refine (RoS _ _ _ IH _); [exact (HsOld _ _ S)|exact (HsOpen _ _ _ _ _ _ _ _ _ _ A R P St)|exact (HsMore _ _ _ _ _ _ M N)].
Qed.
Theorem old_planned x : run_of old x -> exists z, planned x z.
Proof. induction 1 as [|x y _ (z & IH) S]; [exists []; constructor|exists z; exact (PlOld _ _ _ IH S)]. Qed.
End HANDED.

(** ** The open response, filled in *)
Definition shutting (s : st) : Prop := forall o, s_cur s = Some o -> o_more o = false.
Inductive Filled (z : bytes) : st -> st -> Prop :=
| FlNone s : shutting s -> Filled z s s
| FlOpen c lf b kp bg at0 tb nx out sh g w t k ls E F n y :
    Filled z (N (Some (Obj c true lf true b true kp bg at0 tb)) nx out sh g w t k ls (E ++ [OutEv n true y Open]) F)
      (N (Some (Obj c true lf true (b ++ z) false kp bg at0 tb)) nx out sh g w t k ls (E ++ [OutEv n true (y ++ z) Whole]) F).
(** It differs in the response alone, and in what waits. *)
Theorem filled_same z s v : Filled z s v -> s_wire v = s_wire s /\ s_got v = s_got s /\ s_out v = s_out s /\ s_shut v = s_shut s /\ s_ctl v = s_ctl s /\ s_lives v = s_lives s /\ s_octs v = s_octs s /\ s_next v = s_next s /\ begun v = begun s /\ length (s_resp v) = length (s_resp s).
Proof. intros F. destruct F; repeat split; auto. cbn. rewrite !length_app. reflexivity. Qed.
Lemma filled_waits z s v : Filled z s v -> exists x, waits v = waits s ++ x.
Proof. intros F. destruct F; unfold waits; cbn; [exists []; now rewrite app_nil_r|exists z; now rewrite app_assoc]. Qed.
Lemma filled_sent z s v : Filled z s v -> sent s -> sent v.
Proof. intros F (o & E & S). destruct F; [exists o; auto|]. eexists. split; reflexivity. Qed.
Lemma filled_fresh z s v o : Filled z s v -> s_cur s = Some o -> o_sent o = false \/ o_hand o = false -> v = s /\ shutting s.
Proof. intros F E S. destruct F; [auto|]. cbn in E. injection E as <-. cbn in S. destruct S; discriminate. Qed.
Local Ltac keeps_shut := intros o1 Eo1; cbn [s_cur] in *; try discriminate Eo1; try (injection Eo1 as <-); cbn [o_more] in *; auto.
Lemma side_shutting cd s s' : side cd s s' -> shutting s -> shutting s'.
Proof. intros S H. unfold shutting in *. destruct S; keeps_shut; try (exact (H _ eq_refl)); exact (H _ Eo1). Qed.
Lemma chunk_shutting cd s s' : chunk cd s s' -> shutting s -> shutting s'.
Proof. intros S H. unfold shutting in *. destruct S; keeps_shut; exact (H _ eq_refl). Qed.
Lemma side_filled cd z s s' v : side cd s s' -> Filled z s v -> exists v', side cd v v' /\ Filled z s' v' /\ (s_resp s' = s_resp s -> s_resp v' = s_resp v).
Proof.
  intros S F. destruct F as [s N|c lf b kp bg at0 tb nx out sh g w t k ls E F n y]; [exists s'; split; [exact S|split; [exact (FlNone _ _ (side_shutting _ _ _ S N))|auto]]|].
  remember (N _ _ _ _ _ _ _ _ _ _ _) as a eqn:Ea. destruct S; try discriminate Ea; injection Ea; intros; subst; try discriminate; cbn [o_hand o_sent o_c] in *; try discriminate.
  all: try (rewrite <- app_assoc).
  all: try (eexists; split; [|split; [apply FlOpen|intros _; reflexivity]]; first [apply NNoKeep|apply NPass; assumption|apply NCall; assumption|apply NSend; assumption|eapply NBody; eassumption|eapply NBodyEnd; eassumption|eapply NAgain; eassumption|apply NGone; assumption|apply NFinDrop; assumption|apply NLinger; assumption|eapply NLost; eauto; fail|apply NShut]).
Qed.
Lemma chunk_filled cd z s s' v : chunk cd s s' -> Filled z s v -> exists v', chunk cd v v' /\ Filled z s' v' /\ (s_resp s' = s_resp s -> s_resp v' = s_resp v).
Proof.
  intros S F. destruct F as [s N|c lf b kp bg at0 tb nx out sh g w t k ls E F n y]; [exists s'; split; [exact S|split; [exact (FlNone _ _ (chunk_shutting _ _ _ S N))|auto]]|].
  remember (N _ _ _ _ _ _ _ _ _ _ _) as a eqn:Ea. destruct S; try discriminate Ea; injection Ea; intros; subst; try discriminate.
  all: eexists; split; [|split; [apply FlOpen|intros _; reflexivity]]; first [eapply CBody; eassumption|eapply CWait; eassumption|eapply CRefuse; eassumption].
Qed.
(** While a response is open no step gives another. *)
Lemma side_quiet cd s s' o : side cd s s' -> s_cur s = Some o -> o_sent o = true -> s_resp s' = s_resp s.
Proof. intros S E So. destruct S; cbn [s_cur s_resp] in *; try reflexivity. injection E as ->. congruence. Qed.
Theorem serves_filled cd P z s s' v : serves cd P s s' -> Filled z s v -> exists v', serves cd P v v' /\ Filled z s' v' /\ (s_resp s' = s_resp s -> s_resp v' = s_resp v) /\ (s_resp s' = s_resp s \/ (v = s /\ v' = s')).
Proof.
  intros (B & V) F. inversion F as [s1 N|c lf b kp bg at0 tb nx out sh g w t k ls E F0 n y]; subst.
  - exists s'. split; [exact (conj B V)|]. split; [|auto]. apply FlNone. destruct B as [[[S|h b m r A _ _ _ _]|L|a b C _ _ _ _ ->] _|S]; [exact (side_shutting _ _ _ S N)|destruct A; subst a|destruct L|exact N|exact (chunk_shutting _ _ _ S N)]; intros o1 [= <-]; reflexivity.
  - assert (Done : forall v', Filled z s' v' -> (s_resp s' = s_resp (N (Some (Obj c true lf true b true kp bg at0 tb)) nx out sh g w t k ls (E ++ [OutEv n true y Open]) F0)) -> forall u, Filled z (N (Some (Obj c true lf true b true kp bg at0 tb)) nx out sh g w t k ls (E ++ [OutEv n true y Open]) F0) u ->
      s_resp v' = s_resp u -> Serving P u v').
    { intros v' F' _ u Fu Rv. destruct (filled_same _ _ _ F') as (_ & _ & _ & _ & C1 & _), (filled_same _ _ _ Fu) as (_ & _ & _ & _ & C2 & _). split; [intros h; rewrite C1, C2; exact (sv_call _ _ _ V h)|intros o x _ _ Q|intros x Q]; rewrite Rv in Q; destruct (no_add _ _ Q). }
    destruct B as [[[S|h b0 m r A _ _ _ _]|L|a b0 (o & Eo & Ho & _) _ _ _ _ _] _|S].
    + pose proof (side_quiet _ _ _ _ S eq_refl eq_refl) as Q. destruct (side_filled _ _ _ _ _ S F) as (v' & S' & F' & R). specialize (R Q). exists v'. split; [|auto]. split; [|exact (Done _ F' Q _ F R)].
      refine (BOld _ _ _ (WBase _ _ _ _ (OSide _ _ _ S')) _). intros o e x _ _ _ Ex. rewrite R in Ex. destruct (no_add _ _ Ex).
    + exfalso. inversion A.
    + exfalso. inversion L.
    + exfalso. cbn in Eo. injection Eo as <-. discriminate Ho.
    + pose proof (proj1 (proj2 (proj2 (chunk_still _ _ _ S)))) as Q. destruct (chunk_filled _ _ _ _ _ S F) as (v' & S' & F' & R). specialize (R Q). exists v'. split; [|auto]. split; [exact (BChunk _ _ _ S')|exact (Done _ F' Q _ F R)].
Qed.
Lemma more_filled x u z s s' v : more x u s s' -> (u = false -> z = []) -> Filled (x ++ z) s v -> Filled z s' v.
Proof.
  intros M Z F. destruct M as [c lf b kp bg at0 tb nx out g w t k ls E F0 n y _]. remember (N _ _ _ _ _ _ _ _ _ _ _) as a eqn:Ea in F. destruct F as [s1 N|c1 lf1 b1 kp1 bg1 at1 tb1 nx1 out1 sh1 g1 w1 t1 k1 ls1 E1 F1 n1 y1]; [subst s1; discriminate (N _ eq_refl)|].
  injection Ea; intros; subst. match goal with Q : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in Q as (? & Q); injection Q; intros; subst end. rewrite !app_assoc. destruct u; [apply FlOpen|]. rewrite (Z eq_refl), !app_nil_r. apply FlNone. intros o [= <-]. reflexivity.
Qed.
Lemma open_filled h b z s s' : answer h b true s s' -> exists v, answer h (b ++ z) false s v /\ Filled z s' v.
Proof.
  intros A. destruct A as [s lf kp bg at0 tb nx out g w t k ls E F Nh]. eexists. split; [exact (NAnswer h (b ++ z) false s lf kp bg at0 tb nx out g w t k ls E F Nh)|]. rewrite app_assoc. apply FlOpen.
Qed.

Section PLANNED.
Variables (cd : code) (W : Type) (old : role_of W -> role_of W -> Prop) (picks : obj -> bytes -> resp -> W -> mode -> Prop).
(** An older origin takes its steps with the response filled in, and can give at
    once what it can choose. *)
Hypothesis Steps : forall s md L y z v, old (Role s md L) y -> Filled z s v -> exists v', old (Role v md L) (Role v' (f_mode y) (f_log y)) /\ Filled z (f_st y) v'.
Hypothesis Gives : forall s s' L h b o m r w md, answer h b false s s' -> Ready s o m r -> picks o m r w md -> h ++ b = resp_text m r -> old (Role s Live L) (Role s' md (L ++ [w])).
Theorem planned_old x z : planned W old picks x z -> exists v, Filled z (f_st x) v /\ run_of W old (Role v (f_mode x) (f_log x)).
Proof.
  induction 1 as [|x y z _ (v & F & R) S|s s' L h b o m r w md z z0 _ (v & F & R) A Rd P _ T|s s' md L x u z _ (v & F & R) M _ Z]; cbn [f_st f_mode f_log] in *.
  - exists s0. split; [apply FlNone; discriminate|constructor].
  - destruct x as [s md L]. cbn [f_st f_mode f_log] in *. destruct (Steps _ _ _ _ _ _ S F) as (v' & S' & F'). exists v'. split; [exact F'|exact (RoS _ _ _ _ R S')].
  - assert (v = s) as -> by (destruct A; subst a; eapply filled_fresh; [exact F|reflexivity|left; reflexivity]). destruct (open_filled _ _ z _ _ A) as (v' & A' & F'). exists v'. split; [exact F'|]. refine (RoS _ _ _ _ R (Gives _ _ _ _ _ _ _ _ _ _ A' Rd P _)). rewrite app_assoc. exact T.
  - exists v. split; [exact (more_filled _ _ _ _ _ _ M Z F)|exact R].
Qed.
End PLANNED.

(** ** A whole answer is a step of [NgxServe] *)
Theorem gives_serves cd (P : nat -> Prop) h b s s' o m r : answer h b false s s' -> Ready s o m r -> r_keep r = o_keep o -> Fits_error (o_c o) r -> P (r_code r) -> h ++ b = resp_text m r -> serves cd P s s'.
Proof.
  intros A [Eo Kc Mt Wh Ok Co] Kp Fe Pc T. split.
  - refine (BOld _ _ _ (WBase _ _ _ _ (OAnswer cd _ _ _ _ m r A Ok T _ Co)) _); [exists o; auto|].
    intros o1 e x E1 _ Pe Ex _. assert (o1 = o) as -> by congruence. destruct A. subst a. cbn [s_resp] in Ex. apply app_inv_head in Ex. injection Ex as <-. unfold Fits_error in Fe. rewrite Pe in Fe. destruct e; try exact Logic.I; destruct Fe as (Fe & K); exists m, r; auto.
  - split.
    + intros x N. congruence.
    + intros o1 x _ _ Ex _. split; [exact Kc|]. destruct A. subst a. cbn [s_resp] in Ex. apply app_inv_head in Ex. injection Ex as <-. eauto.
    + intros x Ex F. destruct A. subst a. cbn [s_resp] in Ex. apply app_inv_head in Ex. injection Ex as <-. discriminate F.
Qed.
(** What one of these steps does to the responses. *)
Theorem hand_gives cd s s' : hand cd s s' -> (exists x, s_resp s' = s_resp s ++ [x] /\ e_no x = now s /\ ((exists h b, answer h b true s s' /\ e_text x = h ++ b /\ e_final x = true /\ e_upto x = Open) \/ (part100 cd s s' /\ e_final x = false /\ e_upto x = Cut /\ exists y, s100 = e_text x ++ y))) \/
  exists l e x u, more x u s s' /\ s_resp s = l ++ [e] /\ s_resp s' = l ++ [OutEv (e_no e) true (e_text e ++ x) (if u then Open else Whole)] /\ e_final e = true /\ e_upto e = Open.
Proof.
  intros [h b A|x u M|P].
  - left. pose proof A as A'. destruct A. subst a. eexists. split; [reflexivity|]. split; [reflexivity|]. left. exists h, b. auto.
  - right. pose proof M as M'. destruct M. do 4 eexists. split; [exact M'|]. repeat split.
  - left. pose proof P as P'. destruct P. eexists. split; [reflexivity|]. split; [reflexivity|]. right. split; [exact P'|]. cbn. eauto.
Qed.
