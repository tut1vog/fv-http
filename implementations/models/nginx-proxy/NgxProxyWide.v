(** * DELTA53, DELTA54, DELTA55, DELTA59: nginx as a proxy that also refuses

    [NgxProxy] with what its client side lacked:

    - [WRefuse]: a request of the client that nginx refuses gets an error page
      ([NgxRefuse.last]).  No transaction is made for it, and its source is
      nginx itself: [None] in [p_src];
    - [WDrain]: what comes behind that is read and not looked at;
    - [WNine]: a request in the form of HTTP/0.9 goes to its handler as soon as
      its line was read.  It is a transaction like others: the request to the
      server is made by the same writer, and says HTTP/1.1.  But
      ngx_http_header_filter writes nothing to such a client: [WHead9], and
      for nginx's own page [WOwn9], [WFail9], [WNone9]: a body and no head;
    - [WBase]: all that [NgxProxy.pstep] does.  A head to a client of HTTP/0.9
      is not among it.

    Every execution of [NgxProxy] is one of these ([old_is_wide]).  Of all:
    - [wide_good]: what [NgxProxyFacts] and [NgxProxyLife] say of requests,
      connections, attempts and sources goes on to hold ([Good]);
    - [local_source]: an answer without a source at a server is whole, and it
      answers a request that nginx refused before it was read whole, or one
      that was read whole and that no server answered;
    - [refusal_local]: a refusal adds one answer, for the request behind those
      that were read whole; it writes to no server and starts no attempt;
    - [refused_tail]: behind it no request is read, no attempt is made, no
      answer is given; what was sent and received stays in the records, and
      server connections can only be closed.
    That a page is really given is not said: the client can be gone.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxInst.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The client side *)
(** The request has no version; its handler runs. *)
Definition ServesNine (n : st) : Prop := exists o v, s_cur n = Some o /\ o_hand o = true /\ c_ph (o_c o) = PEnd (E09 v).
Definition Headed (n n' : st) : Prop := exists h b u, answer h b u n n'.
(** [NgxSide.answer] where ngx_http_header_filter writes nothing. *)
Inductive answer9 (b : bytes) (u : bool) : st -> st -> Prop :=
| NAnswer9 s lf kp bg at0 tb nx out g w t k ls E F :
    let a := N (Some (Obj s true lf false [] false kp bg at0 tb)) nx out false g w t k ls E F in
    answer9 b u a (N (Some (Obj s true lf true b u false bg at0 tb)) nx out false g w t k ls (E ++ [OutEv (now a) true b (if u then Open else Whole)]) F).
Inductive nines (cd : code) : st -> st -> Prop :=
| NNine s v kp bg at0 tb nx out g w t ls E F : c_ph s = PEnd (E09 v) ->
    nines cd (N (Some (Obj s false true false [] false kp bg at0 tb)) nx out false g w t c0 ls E F)
      (N (Some (Obj s true false false [] false false bg (Some s) tb)) nx out false g w t (ended (with_call c1 (Inside Processed))) (ls ++ [Life bg s s tb (cd_mem cd ++ g)]) E F).
Definition drained (n : st) (a b : Z) : st := N (s_cur n) (s_next n) (s_out n) false (s_got n) (s_wire n) (s_test n) (s_ctl n) (s_lives n) (s_resp n) (s_octs n ++ [Lost a b]).
Definition own9 (n n' : st) : Prop := exists m r, answer9 (r_body r) false n n' /\ resp_ok r /\ 400 <= r_code r /\ holds n (fun o => Meth (o_c o) m /\ r_keep r = o_keep o).

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Prun := (prun cd host).
Inductive pwide : pst -> pst -> Prop :=
| WBase s s' : Pstep s s' -> (ServesNine (p_n s) -> ~ Headed (p_n s) (p_n s')) -> pwide s s'
| WRefuse n n' cs sr : last cd n n' -> ~ Nine n -> pwide (P n cs None sr) (P n' cs None (sr ++ [(length (s_resp n), None)]))
| WDrain n cs sr a b : Closing n -> s_shut n = false -> k_gone (s_ctl n) = false -> (a < b)%Z -> a = read_to n -> pwide (P n cs None sr) (P (drained n a b) cs None sr)
| WNine n n' cs sr : nines cd n n' -> pwide (P n cs None sr) (P n' cs None sr)
| WHead9 n n' cs sr no x p k ca u h d m o l c fr mk : ServesNine n -> nth_error cs k = Some u -> read_head (there u) = Some h -> uh_code h <> 103%Z -> uh_code h <> 101%Z -> decide_head h = Some d ->
    s_cur n = Some o -> Meth (o_c o) m -> LineShown (c_rq (o_c o)) l -> down_code (is_head m) (uh_code h) (lo_version l) d = (c, fr, mk) -> (mk = true -> o_keep o = false) ->
    let f := up_frame (is_head m) (uh_code h) d in answer9 [] (negb (over f)) n n' ->
    pwide (P n cs (Some (Tx no x p (THead k ca))) sr)
      (P n' (setn k (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))])) cs)
        (Some (Tx no x p (if over f then TDone k (de_close d) else TBody k f c (de_close d)))) (sr ++ [(length (s_resp n), Some (k, length (u_rd u)))]))
| WOwn9 n n' cs sr : ServesNine n -> own9 n n' -> pwide (P n cs None sr) (P n' cs None (sr ++ [(length (s_resp n), None)]))
| WFail9 n n' cs sr no x p k ca u : ServesNine n -> nth_error cs k = Some u -> own9 n n' ->
    pwide (P n cs (Some (Tx no x p (THead k ca))) sr) (P n' (setn k (closed u) cs) None (sr ++ [(length (s_resp n), None)]))
| WNone9 n n' cs sr no x p : ServesNine n -> own9 n n' -> pwide (P n cs (Some (Tx no x p TWait)) sr) (P n' cs None (sr ++ [(length (s_resp n), None)])).
Inductive pwide_run : pst -> Prop := PW0 : pwide_run p0 | PWS s s' : pwide_run s -> pwide s s' -> pwide_run s'.

(** ** The old executions *)
(** Before the handler of a request without a version there is no way in
    [NgxProxy]. *)
Definition Versioned (n : st) : Prop := forall o v, s_cur n = Some o -> o_hand o = true -> c_ph (o_c o) <> PEnd (E09 v).
Lemma nine_step c c' v : CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd) c c' -> by_length c -> c_ph c' <> PEnd (E09 v).
Proof. intros S B E. unfold by_length in B. destruct S; cbn in *; try contradiction; discriminate E. Qed.
Lemma versioned_moves n n' : moves cd n n' -> Versioned n -> Versioned n'.
Proof.
  intros [S|h b u A|x u Pc] V o v E Ha P.
  - destruct S; cbn [s_cur] in *; try discriminate E; try exact (V _ v E Ha P); try (injection E as <-); cbn [o_hand o_c] in *; try discriminate Ha; try exact (V _ v eq_refl Ha P); try exact (V _ v eq_refl eq_refl P).
    + unfold by_length in *. rewrite P in *. contradiction.
    + match goal with H : CStep _ _ _ _ _ _ _ _, B : by_length _ |- _ => exact (nine_step _ _ _ H B P) end.
  - destruct A. subst a. cbn [s_cur] in E. injection E as <-. exact (V _ v eq_refl eq_refl P).
  - destruct Pc. cbn [s_cur] in E. injection E as <-. exact (V _ v eq_refl eq_refl P).
Qed.
Lemma run_versioned s : Prun s -> Versioned (p_n s).
Proof. induction 1 as [|s s' R IH S]; [intros o v E; discriminate E|]. destruct (pstep_moves _ _ _ _ S) as [->|M]; [exact IH|exact (versioned_moves _ _ M IH)]. Qed.
Theorem old_is_wide s : Prun s -> pwide_run s.
Proof.
  induction 1 as [|s s' R IH S]; [constructor|]. refine (PWS _ _ IH (WBase _ _ S _)). intros (o & v & E & Ha & P). destruct (run_versioned _ R _ v E Ha P).
Qed.

(** ** What holds of all *)
(** Two client sides that differ only in the text of the answers. *)
Definition same_ev (e e' : out_ev) : Prop := e_no e' = e_no e /\ e_final e' = e_final e /\ e_upto e' = e_upto e.
Definition same_obj (o o' : obj) : Prop := o_c o' = o_c o /\ o_hand o' = o_hand o /\ o_left o' = o_left o /\ o_sent o' = o_sent o /\ o_more o' = o_more o /\ (o_keep o = false -> o_keep o' = false) /\ o_at o' = o_at o.
Record Alike (n n' : st) : Prop := mkAlike {
  al_lives : s_lives n' = s_lives n; al_shut : s_shut n' = s_shut n; al_resp : Forall2 same_ev (s_resp n) (s_resp n');
  al_cur : exists o o', s_cur n = Some o /\ s_cur n' = Some o' /\ same_obj o o' }.
Lemma same_evs E : Forall2 same_ev E E. Proof. induction E; constructor; [repeat split|assumption]. Qed.
Lemma ev_at E E' i e' : Forall2 same_ev E E' -> nth_error E' i = Some e' -> exists e, nth_error E i = Some e /\ same_ev e e'.
Proof. intros F. revert i. induction F as [|x y E E' H F IH]; intros [|i] Q; try discriminate Q; [injection Q as <-; eexists; split; [reflexivity|exact H]|exact (IH _ Q)]. Qed.
Lemma ev_back E E' i e : Forall2 same_ev E E' -> nth_error E i = Some e -> exists e', nth_error E' i = Some e' /\ same_ev e e'.
Proof. intros F. revert i. induction F as [|x y E E' H F IH]; intros [|i] Q; try discriminate Q; [injection Q as <-; eexists; split; [reflexivity|exact H]|exact (IH _ Q)]. Qed.
Lemma ev_len E E' : Forall2 same_ev E E' -> length E' = length E. Proof. induction 1; cbn; congruence. Qed.
Lemma alike_now n n' : Alike n n' -> now n' = now n.
Proof. intros [L _ _ (o & o' & E & E' & (_ & _ & Q & _))]. unfold now. rewrite E, E', Q, L. reflexivity. Qed.
Lemma alike_held n n' : Alike n n' -> Held n -> Held n'.
Proof. intros [L _ _ (o & o' & E & E' & (Q1 & Q2 & Q3 & _ & _ & _ & Q4))] H x Ex. rewrite E' in Ex. injection Ex as <-. rewrite Q1, Q2, Q3, Q4, L. exact (H _ E). Qed.
Lemma alike_awaits n n' no : Alike n n' -> Awaits n no -> Awaits n' no.
Proof. intros A (o & E & X1 & X2 & X3 & X4). rewrite <- (alike_now _ _ A) in X4. destruct A as [_ _ _ (o1 & o' & E1 & E' & (_ & Q2 & Q3 & Q4 & _))]. rewrite E in E1. injection E1 as <-. exists o'. rewrite Q2, Q3, Q4. auto. Qed.
Lemma alike_asked n n' no x : Alike n n' -> Asked host n no x -> Asked host n' no x.
Proof. intros A (l & o & E & X). exists l, o. rewrite (al_lives _ _ A). auto. Qed.
Lemma alike_fe n n' i e' : Alike n n' -> FE n' i e' -> exists e, FE n i e /\ same_ev e e'.
Proof. intros A (E & F). destruct (ev_at _ _ _ _ (al_resp _ _ A) E) as (e & Q & S). exists e. split; [split; [exact Q|destruct S as (_ & S & _); congruence]|exact S]. Qed.
Lemma alike_ef n n' i e : Alike n n' -> FE n i e -> exists e', FE n' i e' /\ same_ev e e'.
Proof. intros A (E & F). destruct (ev_back _ _ _ _ (al_resp _ _ A) E) as (e' & Q & S). exists e'. split; [split; [exact Q|destruct S as (_ & S & _); congruence]|exact S]. Qed.
Lemma alike_finals n n' : Alike n n' -> Forall2 same_ev (finals n) (finals n').
Proof.
  intros A. unfold finals. induction (al_resp _ _ A) as [|x y E E' S F IH]; [constructor|]. cbn [filter]. pose proof S as (_ & S2 & _). rewrite S2. destruct (e_final x); [constructor; [exact S|exact IH]|exact IH].
Qed.
Lemma alike_turns n n' : Alike n n' -> Turns n -> Turns n'.
Proof.
  intros A [T1 T2 T3 T4 T5]. pose proof (alike_finals _ _ A) as F. pose proof (alike_now _ _ A) as Nw. pose proof (alike_held _ _ A T4) as Hd. destruct A as [L Sh _ (o & o' & E & E' & (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7))].
  assert (Bk : forall e', In e' (finals n') -> exists e, In e (finals n) /\ same_ev e e') by (intros e' I; apply In_nth_error in I as (i & I); destruct (ev_at _ _ _ _ F I) as (e & X & Y); exists e; split; [exact (nth_error_In _ _ X)|exact Y]).
  split; [| | |exact Hd|].
  - transitivity (map e_no (finals n)); [|rewrite T1; unfold given; rewrite E, E', Q4, Nw; reflexivity]. clear - F. induction F as [|x y a b (S & _) _ IH]; [reflexivity|]. cbn. congruence.
  - intros e' I. destruct (Bk _ I) as (e & J & (S1 & S2 & S3)). unfold Fits in *. destruct (T2 _ J) as [W|(o1 & E1 & X1 & X2 & X3)]; [left; congruence|right]. rewrite E in E1. injection E1 as <-. exists o'. rewrite S1, S3, Nw, Q4, Q5. do 3 (split; [assumption|]).
    destruct (e_upto e); auto. destruct X3; auto.
  - intros x Ex. rewrite E' in Ex. injection Ex as <-. rewrite Q2, Q3, Q4, Q5. exact (T3 _ E).
  - intros x Ex M. rewrite E' in Ex. injection Ex as <-. rewrite Q5 in M. destruct (T5 _ E M) as (e & J & U). apply In_nth_error in J as (i & J). destruct (ev_back _ _ _ _ F J) as (e' & X & (_ & _ & Y)). exists e'. split; [exact (nth_error_In _ _ X)|congruence].
Qed.
(** Behind a refusal: one answer for each request that was read whole, and
    one for the next. *)
Definition Refusal (s : pst) : Prop := Closing (p_n s) /\ p_tx s = None /\ map e_no (finals (p_n s)) = seq 0 (S (length (s_lives (p_n s)))).
(** Everything that was proved step by step in [NgxProxyFacts] and
    [NgxProxyLife], in one. *)
Record Good (s : pst) : Prop := mkGood {
  go_inv : Inv host s; go_runs : Runs s; go_src : Src (p_n s) (p_cs s) (p_src s); go_flows : Flows (p_n s) (p_cs s) (p_tx s) (p_src s);
  go_turns : Turns (p_n s) \/ Refusal s }.
Lemma alike_good s s' : Alike (p_n s) (p_n s') -> p_cs s' = p_cs s -> p_tx s' = p_tx s -> p_src s' = p_src s -> Turns (p_n s) -> Good s -> Good s'.
Proof.
  intros A C T R Tu [I Ru S F _]. split.
  - destruct I as [I1 I2 I3 I4]. split; rewrite ?C, ?T, ?R.
    + exact (alike_held _ _ A I1).
    + intros k u E. destruct (I2 _ _ E) as (X & Y). split; [exact X|]. intros m a Q. destruct (Y _ _ Q) as (Y1 & Y2). split; [exact (alike_asked _ _ _ _ A Y1)|exact Y2].
    + intros x E. destruct (I3 _ E) as (X1 & X2 & X3 & X4). split; [exact (alike_asked _ _ _ _ A X1)|]. split; [exact X2|]. split; [exact X3|]. destruct (t_ph x); auto; exact (alike_awaits _ _ _ A X4).
    + intros i k m J. destruct (I4 _ _ _ J) as (e & u & r & a & E1 & E2 & E3 & E4 & E5). destruct (ev_back _ _ _ _ (al_resp _ _ A) E1) as (e' & X & (Y & _)). exists e', u, r, a. repeat (split; [assumption|]). congruence.
  - intros k u E. rewrite C in E. destruct (Ru _ _ E) as [X Y]. split; rewrite ?T, ?(al_shut _ _ A); assumption.
  - rewrite C, R. destruct S as [S1 S2 S3 S4 S5 S6]. split; auto.
    + intros i e J. destruct (alike_fe _ _ _ _ A J) as (e0 & X & _). eauto.
    + intros i J. destruct (S3 _ J) as (e & X & Y). destruct (alike_ef _ _ _ _ A X) as (e' & X' & (_ & _ & Z)). exists e'. split; [exact X'|congruence].
    + intros i k m J. destruct (S4 _ _ _ J) as (e & r & X & Y & Z). destruct (alike_ef _ _ _ _ A X) as (e' & X' & (_ & _ & W)). exists e', r. rewrite W. auto.
  - intros x k f c cl E P. rewrite T in E. rewrite C, R. destruct (F _ _ _ _ _ E P) as (i & m & e & r & X1 & X2 & X3 & X4). destruct (alike_ef _ _ _ _ A X2) as (e' & X' & (_ & _ & W)). exists i, m, e', r. split; [exact X1|]. split; [exact X'|]. split; [congruence|exact X4].
  - left. exact (alike_turns _ _ A Tu).
Qed.

Lemma good_base s s' : Pstep s s' -> Turns (p_n s) -> Good s -> Good s'.
Proof.
  intros S T [I Ru Sr F _]. destruct (src_step _ _ _ _ T Ru S Sr F) as (Sr' & F'). split; [exact (inv_step _ _ _ _ S I)|exact (runs_step _ _ _ _ S Ru)|exact Sr'|exact F'|]. left. destruct (pstep_moves _ _ _ _ S) as [->|M]; [exact T|exact (turns_moves _ _ _ M T)].
Qed.
(** With an answer that has a head, a step without one is a step of
    [NgxProxy], up to the text. *)
Lemma answer9_head b u n n' h b' : answer9 b u n n' -> h <> [] -> exists n1, answer h b' u n n1 /\ Alike n1 n'.
Proof.
  intros A N. destruct A as [s lf kp bg at0 tb nx out g w t k ls E F]. eexists. split; [exact (NAnswer h b' u s lf kp bg at0 tb nx out g w t k ls E F N)|]. split; cbn [s_lives s_shut s_resp s_cur]; [reflexivity|reflexivity| |].
  - apply Forall2_app; [apply same_evs|]. repeat constructor.
  - do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. repeat split.
Qed.
Lemma own9_own n n' : own9 n n' -> exists n1, own n n1 /\ Alike n1 n'.
Proof.
  intros (m & r & A & Ok & C & H). assert (N : resp_text m r <> []) by (unfold resp_text, msg_text; discriminate). destruct (answer9_head _ _ _ _ (resp_text m r) [] A N) as (n1 & A1 & Al).
  exists n1. split; [|exact Al]. exists (resp_text m r), [], m, r. rewrite app_nil_r. auto.
Qed.
Lemma headless_shadow s s' : pwide s s' -> Pstep s s' \/ (exists n n' cs sr, last cd n n' /\ ~ Nine n /\ s = P n cs None sr /\ s' = P n' cs None (sr ++ [(length (s_resp n), None)])) \/
  (exists n cs sr a b, Closing n /\ s_shut n = false /\ s = P n cs None sr /\ s' = P (drained n a b) cs None sr) \/ (exists n n' cs sr, nines cd n n' /\ s = P n cs None sr /\ s' = P n' cs None sr) \/
  exists s1, Pstep s s1 /\ ServesNine (p_n s) /\ Alike (p_n s1) (p_n s') /\ p_cs s' = p_cs s1 /\ p_tx s' = p_tx s1 /\ p_src s' = p_src s1.
Proof.
  intros W. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh _ _ _|n n' cs sr S|n n' cs sr no x p k ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O].
  - auto.
  - right. left. exists n, n', cs, sr. auto.
  - right. right. left. exists n, cs, sr, a, b. auto.
  - right. right. right. left. exists n, n', cs, sr. auto.
  - do 4 right. destruct (answer9_head _ _ _ _ (down_head h [] fr [] [] (o_keep o)) [] A) as (n1 & A1 & Al); [discriminate|]. eexists. split; [eapply (PHead cd host n n1 cs sr no x p k ca u h d m o l c fr mk [] [] []); try eassumption; constructor|]. split; [exact N|]. split; [exact Al|auto].
  - do 4 right. destruct (own9_own _ _ O) as (n1 & O1 & Al). eexists. split; [apply POwn; exact O1|]. split; [exact N|]. split; [exact Al|auto].
  - do 4 right. destruct (own9_own _ _ O) as (n1 & O1 & Al). eexists. split; [eapply PFail; eassumption|]. split; [exact N|]. split; [exact Al|auto].
  - do 4 right. destruct (own9_own _ _ O) as (n1 & O1 & Al). eexists. split; [apply PNone; exact O1|]. split; [exact N|]. split; [exact Al|auto].
Qed.

Lemma last_fe n n' : last cd n n' -> exists x, s_resp n' = s_resp n ++ [OutEv (length (s_lives n)) true x Whole] /\ s_lives n' = s_lives n /\ s_shut n' = false /\ Held n'.
Proof. intros L. destruct L; eexists; (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); intros o [= <-]; split; [reflexivity|discriminate|reflexivity|discriminate]. Qed.
Lemma good_refuse n n' cs sr : last cd n n' -> Good (P n cs None sr) -> Good (P n' cs None (sr ++ [(length (s_resp n), None)])).
Proof.
  intros L [I Ru S F T]. destruct (last_fe _ _ L) as (x & Er & El & Es & Hd). pose proof (last_closing _ _ _ L) as C. cbn [p_n p_cs p_src p_tx] in *. split; cbn [p_n p_cs p_src p_tx].
  - destruct I as [I1 I2 I3 I4]. cbn [p_n p_cs p_src p_tx] in *. split; cbn [p_n p_cs p_src p_tx]; [exact Hd| |discriminate|].
    + intros k u E. destruct (I2 _ _ E) as (X & Y). split; [exact X|]. apply (attok_more _ n); [rewrite El; apply more_refl|exact Y].
    + intros i k m J. apply in_app_or in J as [J|[J|[]]]; [|discriminate J]. destruct (I4 _ _ _ J) as (e & u & r & a & E1 & E2). exists e, u, r, a. split; [|exact E2]. rewrite Er. exact (more_nth _ _ _ _ (more_app _ _) E1).
  - intros k u E. destruct (Ru _ _ E) as [_ Y]. split; [discriminate|exact Y].
  - refine (src_own _ _ _ _ _ _ Er eq_refl eq_refl _ S). tauto.
  - discriminate.
  - right. split; [exact C|]. split; [reflexivity|]. cbn [p_n]. unfold finals. rewrite Er, El, filter_app, map_app. cbn [filter e_final map e_no]. rewrite seq_snoc. f_equal.
    destruct T as [T|((o & Eo & _ & _ & So & _) & _)].
    + pose proof (tu_no _ T) as Q. unfold finals in Q. rewrite Q. f_equal. destruct L; reflexivity.
    + exfalso. destruct L; cbn in Eo; injection Eo as <-; discriminate So.
Qed.
Lemma good_drain n cs sr a b : Closing n -> Good (P n cs None sr) -> Good (P (drained n a b) cs None sr).
Proof.
  intros C [I Ru S F T]. split; cbn [p_n p_cs p_src p_tx] in *; [| |refine (src_quiet _ _ _ _ _ _ _ S); [intros; reflexivity|tauto]|discriminate|].
  3: { destruct T as [T|T]; [|right; exact T]. exfalso. destruct C as (o & E & Ha & _ & So & _). destruct (tu_hand _ T _ E) as (X & _). rewrite (X Ha) in So. discriminate So. }
  2: { intros k u E. destruct (Ru _ _ E) as [_ Y]. split; [discriminate|exact Y]. }
  destruct I as [I1 I2 I3 I4]. split; cbn [p_n p_cs p_src p_tx] in *; [exact I1|exact I2|discriminate|exact I4].
Qed.
Lemma nines_facts n n' : nines cd n n' -> exists o o' l, s_cur n = Some o /\ s_cur n' = Some o' /\ s_lives n' = s_lives n ++ [l] /\ s_resp n' = s_resp n /\ s_shut n' = s_shut n /\ s_shut n = false /\
  o_hand o = false /\ o_left o = true /\ o_sent o = false /\ o_more o = false /\ o_hand o' = true /\ o_left o' = false /\ o_sent o' = false /\ o_more o' = false /\ o_c o' = o_c o /\ l_end l = o_c o /\ l_at l = o_c o /\ o_at o' = Some (l_at l) /\ s_ctl n = c0 /\ exists v, c_ph (o_c o) = PEnd (E09 v).
Proof. intros S. destruct S as [s v kp bg at0 tb nx out g w t ls E F P]. do 3 eexists. do 2 (split; [reflexivity|]). repeat (split; [reflexivity|]). exists v. exact P. Qed.
Lemma good_nine n n' cs sr : nines cd n n' -> Good (P n cs None sr) -> Good (P n' cs None sr).
Proof.
  intros N [I Ru S F T]. destruct (nines_facts _ _ N) as (o & o' & l & E & E' & L & R & Sh & Sh0 & B1 & B2 & B3 & B4 & C1 & C2 & C3 & C4 & D1 & D2 & D3 & D4 & K & _). cbn [p_n p_cs p_src p_tx] in *.
  assert (Hd : Held n') by (intros x Ex; rewrite E' in Ex; injection Ex as <-; split; [congruence|]; intros _ _; exists (s_lives n), l; repeat split; congruence).
  assert (Tu : Turns n) by (destruct T as [T|((x & Ex & _ & _ & X & _) & _)]; [exact T|cbn [p_n] in Ex; congruence]).
  split; cbn [p_n p_cs p_src p_tx].
  - destruct I as [I1 I2 I3 I4]. split; cbn [p_n p_cs p_src p_tx] in *; [exact Hd| |discriminate|rewrite R; exact I4]. intros k u Eu. destruct (I2 _ _ Eu) as (X & Y). split; [exact X|]. apply (attok_more _ n); [rewrite L; apply more_app|exact Y].
  - intros k u Eu. destruct (Ru _ _ Eu) as [_ Y]. split; [discriminate|exact Y].
  - refine (src_quiet _ _ _ _ _ _ _ S); [unfold FE; rewrite R; tauto|tauto].
  - discriminate.
  - left. destruct Tu as [T1 T2 T3 T4 T5]. split; [| | |exact Hd|].
    + unfold finals in *. rewrite R, T1. f_equal. unfold given, now. rewrite E, E', B2, B3, C2, C3, L, length_app. cbn. lia.
    + unfold finals in *. rewrite R. intros e J. destruct (T2 _ J) as [W|(x & Ex & X & _)]; [left; exact W|congruence].
    + intros x Ex. rewrite E' in Ex. injection Ex as <-. rewrite C1, C2, C3, C4. repeat split; congruence.
    + intros x Ex M. congruence.
Qed.
(** Behind a refusal only a server connection can be closed, and the client
    side can write, drain and close. *)
Lemma closing_only s s' : Pstep s s' -> Closing (p_n s) -> p_tx s = None -> p_tx s' = None /\ p_src s' = p_src s /\ (p_n s' = p_n s \/ side cd (p_n s) (p_n s')) /\
  (p_cs s' = p_cs s \/ exists k u, nth_error (p_cs s) k = Some u /\ p_cs s' = setn k (closed u) (p_cs s)).
Proof.
  intros S (x & Ex & Ha & _ & Se & _) T. destruct S; cbn [p_n p_cs p_tx p_src] in *; try discriminate T; subst; try discriminate; auto 8.
  - exfalso. destruct H as (h & b & m & r & A & _). destruct A. subst a. cbn in Ex. injection Ex as <-. discriminate Ha.
  - exfalso. congruence.
  - split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. right. eauto.
Qed.
Lemma good_closing s s' : Pstep s s' -> Refusal s -> Good s -> Good s'.
Proof.
  intros S (C & T & Nm) [I Ru Sr F _]. destruct (closing_only _ _ S C T) as (T' & R' & N' & Cs).
  assert (FeS : forall i e, FE (p_n s') i e <-> FE (p_n s) i e) by (destruct N' as [->|N']; [tauto|exact (side_fe _ _ _ N')]).
  assert (FrS : forall k m r, FR (p_cs s') k m r <-> FR (p_cs s) k m r) by (destruct Cs as [->|(k & u & E & ->)]; [tauto|exact (fr_same _ _ _ (closed u) E eq_refl)]).
  split; [exact (inv_step _ _ _ _ S I)|exact (runs_step _ _ _ _ S Ru)|rewrite R'; exact (src_quiet _ _ _ _ _ FeS FrS Sr)|rewrite T'; discriminate|].
  right. unfold Refusal. destruct N' as [->|N']; [split; [exact C|split; [exact T'|exact Nm]]|]. destruct (side_closing _ _ _ N' C) as (C' & Fm). split; [exact C'|]. split; [exact T'|]. rewrite (fr_lives _ _ Fm), <- Nm. unfold finals. rewrite (fr_resp _ _ Fm). reflexivity.
Qed.
Theorem wide_step_good s s' : pwide s s' -> Good s -> Good s'.
Proof.
  intros W G. pose proof (go_turns _ G) as T. destruct (headless_shadow _ _ W) as [S|[(n & n' & cs & sr & L & _ & -> & ->)|[(n & cs & sr & a & b & C & _ & -> & ->)|[(n & n' & cs & sr & N & -> & ->)|(s1 & S & (y & v & Ey & Hy & _) & A & X1 & X2 & X3)]]]].
  - destruct T as [T|T]; [exact (good_base _ _ S T G)|exact (good_closing _ _ S T G)].
  - exact (good_refuse _ _ _ _ L G).
  - exact (good_drain _ _ _ _ _ C G).
  - exact (good_nine _ _ _ _ N G).
  - assert (Tu : Turns (p_n s)) by (destruct T as [T|((x & Ex & Ha & _) & _)]; [exact T|congruence]).
    destruct (good_base _ _ S Tu G) as [I Ru Sr F T1]. refine (alike_good s1 s' A X1 X2 X3 _ (mkGood _ I Ru Sr F T1)). destruct (pstep_moves _ _ _ _ S) as [->|M]; [exact Tu|exact (turns_moves _ _ _ M Tu)].
Qed.
Theorem wide_good s : pwide_run s -> Good s.
Proof.
  induction 1 as [|s s' _ IH S]; [|exact (wide_step_good _ _ S IH)]. pose proof (PR0 cd host) as R. destruct (px_src _ _ _ R) as (A & B). split; [exact (px_inv _ _ _ R)|exact (px_runs _ _ _ R)|exact A|exact B|left; exact (px_turns _ _ _ R)].
Qed.

(** ** What follows *)
(** Behind a refusal. *)
Theorem refusal_stays s s' : pwide s s' -> Refusal s -> Refusal s' /\ p_src s' = p_src s /\ Frame (p_n s) (p_n s') /\
  (p_cs s' = p_cs s \/ exists k u, nth_error (p_cs s) k = Some u /\ p_cs s' = setn k (closed u) (p_cs s)).
Proof.
  intros W (C & T & Nm). assert (No9 : ~ ServesNine (p_n s)) by (intros (y & v & Ey & Hy & _); destruct C as (x & Ex & Ha & _); congruence).
  assert (Fin : forall n, Frame (p_n s) n -> Closing n -> map e_no (finals n) = seq 0 (S (length (s_lives n)))) by (intros n F _; unfold finals; rewrite (fr_resp _ _ F), (fr_lives _ _ F); exact Nm).
  destruct W as [s s' S _|n n' cs sr L N|n cs sr a b _ _ _ _ _|n n' cs sr N|n n' cs sr no x p k ca u h d m o l c fr mk N|n n' cs sr N O|n n' cs sr no x p k ca u N E O|n n' cs sr no x p N O]; try contradiction; cbn [p_n p_cs p_tx p_src] in *.
  - destruct (closing_only _ _ S C T) as (T' & R' & N' & Cs). assert (X : Closing (p_n s') /\ Frame (p_n s) (p_n s')) by (destruct N' as [->|N']; [split; [exact C|apply frame_refl]|exact (side_closing _ _ _ N' C)]).
    destruct X as (X & F). split; [split; [exact X|split; [exact T'|exact (Fin _ F X)]]|]. auto.
  - exfalso. destruct C as (x & Ex & _ & _ & So & _). destruct L; cbn in Ex; injection Ex as <-; discriminate So.
  - assert (F : Frame n (drained n a b)) by (split; cbn; auto using more_app; intros x Ex; exists x; auto). split; [split; [exact C|split; [reflexivity|exact (Fin _ F C)]]|]. auto.
  - exfalso. destruct (nines_facts _ _ N) as (o & o' & l & E & _ & _ & _ & _ & _ & _ & _ & So & _). destruct C as (x & Ex & _ & _ & So' & _). congruence.
Qed.
Inductive ptail (s : pst) : pst -> Prop := PT0 : ptail s s | PTS s1 s2 : ptail s s1 -> pwide s1 s2 -> ptail s s2.
(** What was sent to servers and what came stays, connection by connection. *)
Definition Rests (cs cs' : list uconn) : Prop := length cs' = length cs /\ forall k u, nth_error cs k = Some u -> exists u', nth_error cs' k = Some u' /\ u_att u' = u_att u /\ u_wire u' = u_wire u /\ u_got u' = u_got u /\ u_used u' = u_used u /\ u_rd u' = u_rd u /\ (u_open u = false -> u_open u' = false).
Lemma rests_set cs k u : nth_error cs k = Some u -> Rests cs (setn k (closed u) cs).
Proof.
  intros E. split; [apply setn_len|]. intros j v F. destruct (setn_nth k j u v (closed u) _ E F) as [(_ & G)|(_ & <- & G)]; [exists v; auto 9|exists (closed u); repeat split; exact G].
Qed.
Lemma rests_refl cs : Rests cs cs. Proof. split; [reflexivity|]. intros k u E. exists u. auto 9. Qed.
Lemma rests_trans a b c : Rests a b -> Rests b c -> Rests a c.
Proof.
  intros (L1 & A) (L2 & B). split; [congruence|]. intros k u E. destruct (A _ _ E) as (v & F & X1 & X2 & X3 & X4 & X5 & X6). destruct (B _ _ F) as (w & G & Y1 & Y2 & Y3 & Y4 & Y5 & Y6). exists w. repeat (split; [congruence|]). auto.
Qed.
Theorem refused_tail s s' : Refusal s -> ptail s s' -> Refusal s' /\ p_src s' = p_src s /\ Frame (p_n s) (p_n s') /\ Rests (p_cs s) (p_cs s').
Proof.
  intros R T. induction T as [|s1 s2 _ IH W]; [split; [exact R|split; [reflexivity|split; [apply frame_refl|apply rests_refl]]]|]. destruct IH as (R1 & S1 & F1 & C1). destruct (refusal_stays _ _ W R1) as (R2 & S2 & F2 & C2).
  split; [exact R2|]. split; [congruence|]. split; [exact (frame_trans _ _ _ F1 F2)|]. refine (rests_trans _ _ _ C1 _). destruct C2 as [->|(k & u & E & ->)]; [apply rests_refl|exact (rests_set _ _ _ E)].
Qed.
(** The refusal itself: one answer, whole, for the request behind those that
    were read whole, with nginx as its source; the servers see nothing. *)
Theorem refusal_local n n' cs sr : pwide_run (P n cs None sr) -> last cd n n' -> ~ Nine n -> let s' := P n' cs None (sr ++ [(length (s_resp n), None)]) in
  pwide_run s' /\ Refusal s' /\ RequestAbandoned n' (length (s_lives n)) /\
  exists e s2 z hd nine r o, s_resp n' = s_resp n ++ [e] /\ e_no e = length (s_lives n) /\ e_final e = true /\ e_upto e = Whole /\ s_lives n' = s_lives n /\
    s_cur n = Some o /\ refuses cd (o_c o) s2 z hd nine /\ resp_ok r /\ r_code r = z /\ 400 <= z /\ r_keep r = false /\ e_text e = refusal hd nine r.
Proof.
  intros R L N s'. pose proof (WRefuse n n' cs sr L N) as W. pose proof (PWS _ _ R W) as R'. split; [exact R'|]. pose proof (last_closing _ _ _ L) as C. split.
  - destruct (go_turns _ (wide_good _ R')) as [T|T]; [|exact T]. exfalso. destruct C as (o & E & Ha & _ & So & _). destruct (tu_hand _ T _ E) as (X & _). rewrite (X Ha) in So. discriminate So.
  - destruct (last_ends _ _ _ (length (s_lives n)) L (le_n _)) as [A|(_ & X & _)]; [|contradiction]. destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H1 H2 H3 H4 H5 H6 H7|s v kp bg at0 tb nx out g w t ls E F h b H]; [|exfalso; apply N; do 2 eexists; split; [reflexivity|]; split; [reflexivity|exact H]].
    split; [split; [|exact A]|]; cbn [s_lives s_resp s_cur] in *; [apply started_iff; right; split; [reflexivity|]; eexists; split; reflexivity|]. eexists. exists s2, z, hd, nine, r. eexists. repeat (split; [first [reflexivity|eassumption]|]). exact H6.
Qed.
(** Where an answer without a server comes from. *)
Theorem local_source s i : pwide_run s -> In (i, None) (p_src s) -> exists e, nth_error (s_resp (p_n s)) i = Some e /\ e_final e = true /\ e_upto e = Whole /\
  ((e_no e < length (s_lives (p_n s)) /\ RequestCompleted (p_n s) (e_no e)) \/
   (e_no e = length (s_lives (p_n s)) /\ (Refusal s \/ exists o, s_cur (p_n s) = Some o /\ o_left o = true /\ o_hand o = true))).
Proof.
  intros R I. pose proof (wide_good _ R) as G. destruct (so_own _ _ _ (go_src _ G) _ I) as (e & (E & F) & W). exists e. do 3 (split; [assumption|]). assert (J : In (e_no e) (map e_no (finals (p_n s)))) by (apply in_map, filter_In; split; [exact (nth_error_In _ _ E)|exact F]).
  assert (Lt : e_no e < length (s_lives (p_n s)) -> RequestCompleted (p_n s) (e_no e)) by (intros L; split; [apply started_iff; auto|left; exact L]).
  destruct (go_turns _ G) as [T|T].
  - rewrite (tu_no _ T) in J. apply in_seq in J. unfold given, now in J. destruct (s_cur (p_n s)) as [o|] eqn:Eo; [|left; split; [lia|apply Lt; lia]]. destruct (tu_hand _ T _ Eo) as (T1 & T2 & _). destruct (o_left o) eqn:L; destruct (o_sent o) eqn:So.
    + destruct (Nat.eq_dec (e_no e) (length (s_lives (p_n s)))) as [Q|Q]; [right; split; [exact Q|right]|left; split; [lia|apply Lt; lia]]. exists o. split; [reflexivity|]. split; [exact L|]. destruct (o_hand o); [reflexivity|discriminate (T1 eq_refl)].
    + left. split; [lia|apply Lt; lia].
    + left. assert (s_lives (p_n s) <> []) by (destruct (tu_held _ T _ Eo) as (_ & X); destruct (X (T2 eq_refl) L) as (a & b & -> & _); destruct a; discriminate). destruct (s_lives (p_n s)); [congruence|]. cbn in *. split; [lia|apply Lt; lia].
    + left. split; [lia|apply Lt; lia].
  - destruct T as (C & T & Nm). rewrite Nm in J. apply in_seq in J. destruct (Nat.eq_dec (e_no e) (length (s_lives (p_n s)))) as [Q|Q]; [right; split; [exact Q|left; split; auto]|left; split; [lia|apply Lt; lia]].
Qed.
(** Each final answer has one source; each response of a server is the source
    of one answer. *)
Theorem wide_source s i e : pwide_run s -> nth_error (s_resp (p_n s)) i = Some e -> e_final e = true -> exists o, In (i, o) (p_src s) /\ forall o', In (i, o') (p_src s) -> o' = o.
Proof.
  intros R E F. destruct (go_src _ (wide_good _ R)) as [S1 S2 _ _ _ _]. pose proof (S2 i e (conj E F)) as I. apply in_map_iff in I as ([j o] & <- & I). exists o. split; [exact I|]. intros o' I'. exact (fst_unique _ _ _ _ S1 I' I).
Qed.
Theorem wide_request s k u m a : pwide_run s -> nth_error (p_cs s) k = Some u -> nth_error (u_att u) m = Some a -> Asked host (p_n s) (a_no a) (a_text a) /\ a_beg a = length (whole_of (firstn m (u_att u))).
Proof. intros R E Q. exact (proj2 (iv_conn _ _ (go_inv _ (wide_good _ R)) _ _ E) _ _ Q). Qed.
End PROXY.
