(** * DELTA-D1-A (file PoolRefuse): one pool of server connections, many
      clients, and a proxy that refuses requests

    [PoolView] has many clients on one list of server connections, with the
    steps of [NgxProxy.pstep], which refuses nothing.  Here the steps of one
    client are those of [NgxProxyWide.pwide]: an error page that nginx makes
    itself for a request that it refuses, what is read and dropped behind it,
    and the responses without a head.

    - [wrun]: the executions; [run_wide] (D1-09): each one of [PoolView] is one
      of these;
    - [view_wide]: each client still sees an execution of a proxy that it has
      for itself ([xwrun]), refusals in it, and [wide_all]: for all of them;
    - [wide_from] (D1-06): a client is answered from a response that was read
      for its own request, on a connection that it had for that very request;
      [wide_asked], [wide_once]: whose each request on a connection is, and
      that no response is given twice;
    - [pwide_deal], [wide_book], [wide_loans] (D1-04, D1-05): the loans of the
      connections are in order and say whom each request was sent for;
    - [refusal_apart] (D1-02): a refusal by the proxy gives one answer, for the
      request behind those that were read whole, and its source is no server;
      it borrows no connection, and changes none and no other client;
    - [refused_for_good] (D1-05): after it that client is given no connection
      and no answer, whatever the others do;
    - [unrefused] (D1-09): take the refusals out of an execution, and what is
      left is an execution of [PoolView] with the same connections, the same
      requests on them, sent for the same clients.

    No step looks at whether a response goes to the right client, and no
    execution is left out because it does not.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From IVPair Require Import PoolView PoolLoans.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Pwide := (pwide cd host).
Local Abbreviation mrun := (PoolView.mrun cd host).

(** ** The connections in one step *)
Lemma setn_same {T : Type} k (x : T) l : nth_error l k = Some x -> setn k x l = l.
Proof. revert k. induction l as [|y l IH]; intros [|k] E; try discriminate E; cbn in *; [congruence|]. f_equal. exact (IH k E). Qed.
Lemma wide_cs s s' : Pwide s s' -> p_cs s' = p_cs s \/ exists s1, Pstep s s1 /\ p_cs s' = p_cs s1.
Proof.
  intros W. destruct (headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & _ & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & _ & -> & ->)|(s1 & S & _ & _ & E & _)]]]]; eauto.
Qed.
Lemma wide_con s s' : Pwide s s' -> COn (p_cs s) (p_cs s').
Proof.
  intros W. destruct (wide_cs _ _ W) as [->|(s1 & S & ->)]; [intros c u E; exists u; split; [exact E|apply uon_refl]|exact (proj1 (proj2 (pstep_onward _ _ _ _ S)))].
Qed.
Lemma wide_fits s s' : Pwide s s' -> Fits_ (p_cs s) -> Fits_ (p_cs s').
Proof. intros W F. destruct (wide_cs _ _ W) as [->|(s1 & S & ->)]; [exact F|exact (fits_step _ _ _ _ S F)]. Qed.

(** ** A client that has the proxy for itself *)
Inductive xwstep : pst -> pst -> Prop :=
| XwOne s s' : Pwide s s' -> xwstep s s'
| XwCached n cs sr no x : xwstep (P n cs (Some (Tx no x 0 TWait)) sr) (P n (cs ++ [asks uc0 no x]) (Some (Tx no x 0 (THead (length cs) true))) sr).
Inductive xwrun : pst -> Prop := XW0 : xwrun p0 | XWS s s' : xwrun s -> xwstep s s' -> xwrun s'.
Lemma xstep_wide s s' : xstep cd host s s' -> (ServesNine (p_n s) -> ~ Headed (p_n s) (p_n s')) -> xwstep s s'.
Proof. intros [s0 s1 S|n cs sr no x] N; [exact (XwOne _ _ (WBase _ _ _ _ S N))|apply XwCached]. Qed.
Lemma unmoved n : ~ Headed n n.
Proof. intros (h & b & u & A). inversion A. Qed.
Lemma xw_good s : xwrun s -> Good host s.
Proof.
  induction 1 as [|s s' _ IH S]; [exact (wide_good cd host _ (PW0 cd host))|]. destruct S as [s s' W|n cs sr no x]; [exact (wide_step_good _ _ _ _ W IH)|].
  apply (good_flag host _ _ _ _ _ _ false). refine (wide_step_good _ _ _ _ (WBase _ _ _ _ (PConnect cd host n cs sr no x) _) IH). intros _. apply unmoved.
Qed.

(** ** Many clients *)
Inductive wrun : mst -> Prop :=
| WR0 : wrun m0
| WRS s k p' : wrun s -> Pwide (as_one s k) p' -> Alone s k p' -> wrun (after s k p').
(** D1-09: the executions without refusals are among them. *)
Lemma after_at s k p' : m_cl (after s k p') k = Cl (p_n p') (p_tx p') (p_src p'). Proof. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma after_off s k p' j : j <> k -> m_cl (after s k p') j = m_cl s j. Proof. intros N. cbn. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. Qed.
Lemma all_versioned s : mrun s -> forall k, Versioned (q_n (m_cl s k)).
Proof.
  induction 1 as [|s k p' _ IH S _]; intros j; [intros o v E; discriminate E|]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at; cbn [q_n]|rewrite after_off by exact N; apply IH].
  destruct (pstep_moves _ _ _ _ S) as [->|M]; [exact (IH k)|exact (versioned_moves _ _ _ M (IH k))].
Qed.
Lemma step_wide s k p' : mrun s -> Pstep (as_one s k) p' -> Pwide (as_one s k) p'.
Proof. intros R S. apply WBase; [exact S|]. intros (o & v & E & Ha & P) _. exact (all_versioned _ R k o v E Ha P). Qed.
Theorem run_wide s : mrun s -> wrun s.
Proof. induction 1 as [|s k p' R IH S A]; [constructor|]. exact (WRS _ _ _ IH (step_wide _ _ _ R S) A). Qed.

(** ** What one client sees of a step *)
(** [Xr]: the executions that the client can see, as in [PoolView]; they are
    [xwrun] here, and with chunked bodies ([PoolChunk]) there are more. *)
Lemma sight_wide (Xr : pst -> Prop) (Xg : forall s, Xr s -> Good host s) cz who k q vs vt vr pl p' : SeenBy Xr cz who k q vs vt vr pl -> Fits_ cz -> (forall c, length (who c) = asked_on cz c) -> Pwide (P (q_n q) cz (q_tx q) (q_src q)) p' ->
  exists vs' vt' vr' pl', (P (p_n p') vs' vt' vr' = P (q_n q) vs vt vr \/ xwstep (P (q_n q) vs vt vr) (P (p_n p') vs' vt' vr')) /\
    (Xr (P (p_n p') vs' vt' vr') -> SeenBy Xr (p_cs p') (who_next who k cz (p_cs p')) k (Cl (p_n p') (p_tx p') (p_src p')) vs' vt' vr' pl').
Proof.
  intros A Fi Lw W. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as R0. pose proof (se_tx _ _ _ _ _ _ _ _ _ A) as Ht.
  assert (Aside : forall n' t' sr' vt' vr', Pwide (P (q_n q) vs vt vr) (P n' vs vt' vr') -> tx_on t' = None -> vt' = t' ->
    (exists x, sr' = q_src q ++ map (src_at pl) x /\ vr' = vr ++ x /\ forall i w m, In (i, Some (w, m)) x -> w < length pl) ->
    exists vs' vt' vr' pl', (P n' vs' vt' vr' = P (q_n q) vs vt vr \/ xwstep (P (q_n q) vs vt vr) (P n' vs' vt' vr')) /\ (Xr (P n' vs' vt' vr') -> SeenBy Xr cz (who_next who k cz cz) k (Cl n' t' sr') vs' vt' vr' pl')).
  { intros n' t' sr' vt' vr' St T E X. exists vs, vt', vr', pl. split; [right; exact (XwOne _ _ St)|]. intros R.
    destruct A as [A1 A2 A3 A4 A5 A6 A7 A8]. destruct X as (x & -> & -> & Rx). assert (Wh : forall j, who_next who k cz cz j = who j) by (intros j; now apply who_same).
    split; cbn [q_n q_tx q_src]; auto.
    - now rewrite T.
    - now rewrite A5, map_app.
    - intros i w m I. apply in_app_or in I as [I|I]; [exact (A6 _ _ _ I)|exact (Rx _ _ _ I)].
    - intros. rewrite Wh. eauto.
    - intros c0 j. rewrite Wh. apply A8. }
  destruct q as [qn qt qs]. cbn [q_n q_tx q_src] in *. remember (P qn cz qt qs) as p eqn:Ep.
  destruct W as [s s' S N9|n n' cs sr L N|n cs sr a b C Sh Go Lt Ea|n n' cs sr N|n n' cs sr no x p0 k0 ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f Aw|n n' cs sr N O|n n' cs sr no x p0 k0 ca u N E O|n n' cs sr no x p0 N O];
    [subst s|injection Ep as <- <- <- <-; cbn [p_n p_cs p_tx p_src tx_on] in *..].
  - destruct (view_step cd host Xr Xg _ _ _ _ _ _ _ _ _ A Fi Lw S) as (vs' & vt' & vr' & pl' & M & B). exists vs', vt', vr', pl'. split; [|exact B]. destruct M as [->|M]; [left; reflexivity|right; exact (xstep_wide _ _ M N9)].
  - subst vt. refine (Aside _ None _ None (vr ++ [(length (s_resp n), None)]) (WRefuse _ _ _ _ _ _ L N) eq_refl eq_refl (own_src _ _ _ _)).
  - subst vt. exact (Aside _ None _ None vr (WDrain _ _ n vs vr a b C Sh Go Lt Ea) eq_refl eq_refl (no_src _ _ _)).
  - subst vt. exact (Aside _ None _ None vr (WNine _ _ _ _ vs vr N) eq_refl eq_refl (no_src _ _ _)).
  - destruct Ht as (v & b & w & Pv & Vv & Cc & ->). assert (u = sh b w) as -> by congruence. destruct (good_on host Xr Xg _ _ _ _ _ _ _ R0 Vv eq_refl eq_refl) as (_ & Na). rewrite sh_there in *. rewrite (sh_pred _ _ Na).
    pose proof (WHead9 cd host n n' vs vr no x p0 v ca w h d m o l c fr mk N Vv E2 E3 E4 E5 E6 E7 E8 E9 E10 Aw) as W. cbv zeta in W. fold f in W.
    replace (Rd (u_used (sh b w)) (if over f then Some (u_used (sh b w) + uh_len h) else None) true (length (u_att b) + pred (length (u_att w)))) with (sh_rd b (Rd (u_used w) (if over f then Some (u_used w + uh_len h) else None) true (pred (length (u_att w))))) by (unfold sh_rd; cbn; destruct (over f); cbn; now rewrite ?Nat.add_assoc).
    rewrite sh_more, sh_reads. do 3 eexists. exists pl. pose proof (wide_con _ _ W _ _ Vv) as (w' & Ew & On). cbn [p_cs] in Ew. rewrite (setn_at _ _ _ _ Vv) in Ew. injection Ew as <-.
    split; [right; exact (XwOne _ _ W)|]. intros Rn. refine (goes_on Xr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc On eq_refl Rn _ _).
    + destruct (over f); cbn; auto.
    + exists [(length (s_resp n), Some (v, length (u_rd w)))]. split; [|split; [reflexivity|]]. { cbn. rewrite Pv, length_app, length_map. reflexivity. } intros i j r [[= <- <- <-]|[]]. exact (nth_error_Some_lt _ _ _ Pv).
  - subst vt. refine (Aside _ None _ None (vr ++ [(length (s_resp n), None)]) (WOwn9 _ _ _ _ _ _ N O) eq_refl eq_refl (own_src _ _ _ _)).
  - destruct Ht as (v & b & w & Pv & Vv & Cc & ->). assert (u = sh b w) as -> by congruence. rewrite sh_closed. pose proof (WFail9 cd host n n' vs vr no x p0 v ca w N Vv O) as W.
    do 3 eexists. exists pl. pose proof (wide_con _ _ W _ _ Vv) as (w' & Ew & On). cbn [p_cs] in Ew. rewrite (setn_at _ _ _ _ Vv) in Ew. injection Ew as <-.
    split; [right; exact (XwOne _ _ W)|]. intros Rn. refine (goes_on Xr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A Pv Vv Cc On eq_refl Rn _ (own_src _ _ _ _)). reflexivity.
  - cbn in Ht. subst vt. refine (Aside _ None _ None (vr ++ [(length (s_resp n), None)]) (WNone9 _ _ _ _ _ _ _ _ _ N O) eq_refl eq_refl (own_src _ _ _ _)).
Qed.
Lemma view_wide cz who k q vs vt vr pl p' : SeenBy xwrun cz who k q vs vt vr pl -> Fits_ cz -> (forall c, length (who c) = asked_on cz c) -> Pwide (P (q_n q) cz (q_tx q) (q_src q)) p' ->
  exists vs' vt' vr' pl', SeenBy xwrun (p_cs p') (who_next who k cz (p_cs p')) k (Cl (p_n p') (p_tx p') (p_src p')) vs' vt' vr' pl'.
Proof.
  intros A Fi Lw W. destruct (sight_wide xwrun xw_good _ _ _ _ _ _ _ _ _ A Fi Lw W) as (vs' & vt' & vr' & pl' & M & B). exists vs', vt', vr', pl'. apply B. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as R. destruct M as [->|M]; [exact R|exact (XWS _ _ R M)].
Qed.
Lemma wide_step s k p' : PooledBy xwrun s -> Pwide (as_one s k) p' -> Alone s k p' -> PooledBy xwrun (after s k p').
Proof.
  intros Po W Al. pose proof Po as [F Lw _ _]. apply by_step; [exact Po|exact (wide_con _ _ W)|exact (wide_fits _ _ W F)|exact Al|]. intros vs vt vr pl A. exact (view_wide _ _ _ _ _ _ _ _ _ A F Lw W).
Qed.
Theorem wide_all s : wrun s -> PooledBy xwrun s.
Proof. induction 1 as [|s k p' _ IH S A]; [exact (by_start _ XW0)|exact (wide_step _ _ _ IH S A)]. Qed.
(** What holds of a proxy with one client holds of what each client has here:
    its answers have one source each, in the order of its requests. *)
Theorem wide_client s k : wrun s -> exists vs vt vr, xwrun (P (q_n (m_cl s k)) vs vt vr) /\ Good host (P (q_n (m_cl s k)) vs vt vr).
Proof. intros R. destruct (po_seen _ _ (wide_all _ R) k) as (vs & vt & vr & pl & A). exists vs, vt, vr. pose proof (se_run _ _ _ _ _ _ _ _ _ A) as X. split; [exact X|exact (xw_good _ X)]. Qed.

(** ** Whose request, whose response (D1-04, D1-06) *)
Theorem wide_from s k i c m : wrun s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> exists w r a e,
  nth_error (m_cs s) c = Some w /\ nth_error (u_rd w) m = Some r /\ r_fin r = true /\ nth_error (u_att w) (r_for r) = Some a /\
  nth_error (m_who s c) (r_for r) = Some k /\ nth_error (s_resp (q_n (m_cl s k))) i = Some e /\ a_no a = e_no e /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof. intros R. exact (by_source host _ xw_good _ _ _ _ _ (wide_all _ R)). Qed.
Theorem wide_asked s c w j a : wrun s -> nth_error (m_cs s) c = Some w -> nth_error (u_att w) j = Some a -> exists k, nth_error (m_who s c) j = Some k /\ Asked host (q_n (m_cl s k)) (a_no a) (a_text a).
Proof. intros R. exact (by_request host _ xw_good _ _ _ _ _ (wide_all _ R)). Qed.
Theorem wide_once s k i k' i' c m : wrun s -> In (i, Some (c, m)) (q_src (m_cl s k)) -> In (i', Some (c, m)) (q_src (m_cl s k')) -> k = k' /\ i = i'.
Proof. intros R. exact (by_once host _ xw_good _ _ _ _ _ _ _ (wide_all _ R)). Qed.
(** Each final answer has one entry, and no other. *)
Lemma src_place pl x : fst (src_at pl x) = fst x. Proof. destruct x as [i [[v m]|]]; [|reflexivity]. cbn. now destruct (nth_error pl v) as [[? ?]|]. Qed.
Theorem wide_entry s k i e : wrun s -> nth_error (s_resp (q_n (m_cl s k))) i = Some e -> e_final e = true -> exists o, In (i, o) (q_src (m_cl s k)) /\ forall o', In (i, o') (q_src (m_cl s k)) -> o' = o.
Proof.
  intros R E F. destruct (po_seen _ _ (wide_all _ R) k) as (vs & vt & vr & pl & A). pose proof (xw_good _ (se_run _ _ _ _ _ _ _ _ _ A)) as G. destruct (go_src _ _ G) as [S1 S2 _ _ _ _]. cbn [p_src p_n] in *.
  assert (Q : map fst (q_src (m_cl s k)) = map fst vr) by (rewrite (se_src _ _ _ _ _ _ _ _ _ A), map_map; apply map_ext; apply src_place).
  pose proof (S2 i e (conj E F)) as I. rewrite <- Q in I, S1. apply in_map_iff in I as ([j o] & <- & I). exists o. split; [exact I|]. intros o' I'. exact (fst_unique _ _ _ _ S1 I' I).
Qed.

(** ** The loans (D1-04, D1-05) *)
Theorem pwide_deal p p' : Pwide p p' -> Dealt p p'.
Proof.
  assert (St : forall n n' cs t sr sr', Dealt (P n cs t sr) (P n' cs t sr')) by (intros; left; split; [reflexivity|]; split; [reflexivity|left; reflexivity]).
  intros W. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh Go Lt Ea|n n' cs sr N|n n' cs sr no x p0 k0 ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f Aw|n n' cs sr N O|n n' cs sr no x p0 k0 ca u N E O|n n' cs sr no x p0 N O]; try apply St.
  - exact (pstep_deal _ _ _ _ S).
  - left. split; [cbn; now destruct (over f)|]. split; [reflexivity|]. right. eexists _, _, _. split; [reflexivity|]. apply goes_set; [exact E1|reflexivity].
  - right. right. left. eexists _, _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply goes_set; [exact E|reflexivity]|left; reflexivity].
  - left. split; [reflexivity|]. split; [intros X; destruct (X eq_refl)|left; reflexivity].
Qed.
Inductive wlrun : mst -> list deal -> Prop :=
| WL0 : wlrun m0 []
| WLS s L k p' : wlrun s L -> Pwide (as_one s k) p' -> Alone s k p' -> wlrun (after s k p') (L ++ deals k (as_one s k) p').
Lemma wlrun_run s L : wlrun s L -> wrun s. Proof. induction 1; [constructor|now constructor]. Qed.
Theorem run_wlrun s : wrun s -> exists L, wlrun s L.
Proof. induction 1 as [|s k p' _ (L & IH) S A]; [exists []; constructor|]. eexists. exact (WLS _ _ _ _ IH S A). Qed.
Lemma wide_single s : wrun s -> Single s. Proof. intros R. exact (po_one _ _ (wide_all _ R)). Qed.
Theorem wide_book s L c : wlrun s L -> exists a, book c New L = Some a /\ Stands s c a.
Proof.
  intros R. induction R as [|s L k p' R (a & B & A) S Al]; [exists New; split; [reflexivity|]; destruct c; reflexivity|].
  destruct (book_deal _ _ _ _ _ (wide_single _ (wlrun_run _ _ R)) (pwide_deal _ _ S) Al A) as (b & B' & A'). exists b. split; [|exact A']. now rewrite book_app, B.
Qed.
Theorem wide_loans s L c : wlrun s L -> loans c L = combine (m_who s c) (nos (m_cs s) c).
Proof.
  intros R. induction R as [|s L k p' R IH S Al]; [destruct c; reflexivity|]. destruct (deal_loans k _ _ c (pwide_deal _ _ S)) as (N & F & Le). cbn [as_one p_cs] in N. rewrite loans_app, IH. cbn [after m_who m_cs]. rewrite !asked_nos, N.
  pose proof (po_who _ _ (wide_all _ (wlrun_run _ _ R)) c) as Lw. rewrite asked_nos in Lw. destruct (loans c (deals k (as_one s k) p')) as [|[k0 i] [|? ?]]; cbn in F, Le |- *; [|injection F as ->|lia].
  - rewrite !app_nil_r, Nat.sub_diag. cbn. now rewrite app_nil_r.
  - rewrite length_app. cbn. replace (length (nos (m_cs s) c) + 1 - length (nos (m_cs s) c)) with 1 by lia. cbn. symmetry. now apply combine_snoc.
Qed.
Corollary wide_loan s L c j k i : wlrun s L -> nth_error (loans c L) j = Some (k, i) <-> nth_error (m_who s c) j = Some k /\ exists w a, nth_error (m_cs s) c = Some w /\ nth_error (u_att w) j = Some a /\ a_no a = i.
Proof.
  intros R. rewrite (wide_loans _ _ _ R), combine_nth. unfold nos. split.
  - destruct (nth_error (m_who s c) j) as [k'|]; [|discriminate]. destruct (nth_error (m_cs s) c) as [w|]; [|destruct j; discriminate]. rewrite nth_error_map. destruct (nth_error (u_att w) j) as [a|] eqn:E; [|discriminate]. intros [= <- <-]. eauto 7.
  - intros (-> & w & a & -> & E & <-). now rewrite nth_error_map, E.
Qed.

(** ** A request that the proxy refuses (D1-02) *)
(** Client [k] has sent something that nginx refuses; [s'] is the state with
    the error page. *)
Definition Refuses (s : mst) (k : nat) (s' : mst) : Prop := exists n', last cd (q_n (m_cl s k)) n' /\ ~ Nine (q_n (m_cl s k)) /\ q_tx (m_cl s k) = None /\
  s' = after s k (P n' (m_cs s) None (q_src (m_cl s k) ++ [(length (s_resp (q_n (m_cl s k))), None)])).
(** The client has had its last answer. *)
Definition Refused_client (s : mst) (k : nat) : Prop := Closing (q_n (m_cl s k)) /\ q_tx (m_cl s k) = None.
Theorem refusal_runs s k s' : wrun s -> Refuses s k s' -> wrun s'.
Proof.
  intros R (n' & L & N & T & ->). refine (WRS _ _ _ R _ _).
  - unfold as_one. rewrite T. exact (WRefuse _ _ _ _ _ _ L N).
  - intros j c Nj Tj. split; [reflexivity|discriminate].
Qed.
Theorem refusal_apart s k s' : Refuses s k s' -> let n := q_n (m_cl s k) in let i := length (s_resp n) in
  (* one answer, whole, for the request behind those that were read whole *)
  (exists e s2 z hd nine r o, s_resp (q_n (m_cl s' k)) = s_resp n ++ [e] /\ e_no e = length (s_lives n) /\ e_final e = true /\ e_upto e = Whole /\ s_lives (q_n (m_cl s' k)) = s_lives n /\
    s_cur n = Some o /\ refuses cd (o_c o) s2 z hd nine /\ resp_ok r /\ r_code r = z /\ 400 <= z /\ r_keep r = false /\ e_text e = refusal hd nine r) /\
  (* nginx made it *)
  q_src (m_cl s' k) = q_src (m_cl s k) ++ [(i, None)] /\ Refused_client s' k /\
  (* no connection, no request and no other client has changed *)
  m_cs s' = m_cs s /\ (forall c, m_who s' c = m_who s c) /\ (forall j, j <> k -> m_cl s' j = m_cl s j) /\ deals k (as_one s k) (as_one s' k) = [].
Proof.
  intros (n' & L & N & T & ->). cbv zeta. rewrite after_at. cbn [q_n q_src q_tx]. split; [|split; [reflexivity|split; [|split; [reflexivity|split; [|split]]]]].
  - destruct L as [s0 s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H1 H2 H3 H4 H5 H6 H7|s0 v kp bg at0 tb nx out g w t ls E F h b H]; [|exfalso; apply N; do 2 eexists; split; [reflexivity|]; split; [reflexivity|exact H]].
    cbn [s_resp s_lives s_cur]. exists (OutEv (length ls) true (h ++ b) Whole), s2, z, hd, nine, r. eexists. repeat (split; [first [reflexivity|eassumption]|]). exact H6.
  - unfold Refused_client. rewrite after_at. split; [exact (last_closing _ _ _ L)|reflexivity].
  - intros c. cbn. now rewrite Nat.sub_diag, app_nil_r.
  - intros j Nj. now apply after_off.
  - set (p' := P n' _ _ _). assert (Q : as_one (after s k p') k = p') by (unfold as_one; rewrite after_at; reflexivity). rewrite Q. unfold deals, lent. cbn [as_one p' p_tx p_cs]. rewrite T. cbn [tx_on app].
    rewrite (filter_ext_in _ (fun _ => false)); [|intros c _; apply idled_same; reflexivity]. match goal with |- context [filter _ ?y] => induction y as [|x l IH]; [reflexivity|exact IH] end.
Qed.
(** Behind it (D1-05). *)
Record Left_at (s s' : mst) (k : nat) : Prop := mkLeftAt {
  la_end : Refused_client s' k; la_src : q_src (m_cl s' k) = q_src (m_cl s k); la_side : Frame (q_n (m_cl s k)) (q_n (m_cl s' k)) }.
Lemma closed_step s k p' : Pwide (as_one s k) p' -> Refused_client s k -> Closing (p_n p') /\ p_tx p' = None /\ p_src p' = q_src (m_cl s k) /\ Frame (q_n (m_cl s k)) (p_n p') /\
  (p_cs p' = m_cs s \/ exists c u, nth_error (m_cs s) c = Some u /\ p_cs p' = setn c (closed u) (m_cs s)).
Proof.
  intros W (C & T). remember (as_one s k) as p eqn:Ep. assert (Cp : Closing (p_n p)) by (subst p; exact C). assert (Tp : p_tx p = None) by (subst p; exact T).
  assert (No9 : ~ ServesNine (p_n p)) by (intros (y & v & Ey & Hy & _); destruct Cp as (x & Ex & Ha & _); congruence).
  assert (G : Closing (p_n p') /\ p_tx p' = None /\ p_src p' = p_src p /\ Frame (p_n p) (p_n p') /\ (p_cs p' = p_cs p \/ exists c u, nth_error (p_cs p) c = Some u /\ p_cs p' = setn c (closed u) (p_cs p))); [|subst p; exact G]. clear Ep C T s k.
  destruct W as [s s' S _|n n' cs sr L N|n cs sr a b _ _ _ _ _|n n' cs sr N|n n' cs sr no x p0 k ca u h d m o l c fr mk N|n n' cs sr N O|n n' cs sr no x p0 k ca u N E O|n n' cs sr no x p0 N O]; try contradiction; cbn [p_n p_cs p_tx p_src] in *.
  - destruct (closing_only _ _ _ _ S Cp Tp) as (T' & R' & N' & Cs). assert (X : Closing (p_n s') /\ Frame (p_n s) (p_n s')) by (destruct N' as [->|N']; [split; [exact Cp|apply frame_refl]|exact (side_closing _ _ _ N' Cp)]). tauto.
  - exfalso. destruct Cp as (x & Ex & _ & _ & So & _). destruct L; cbn in Ex; injection Ex as <-; discriminate So.
  - split; [exact Cp|]. split; [reflexivity|]. split; [reflexivity|]. split; [|auto]. split; cbn; auto using more_app. intros x Ex. exists x. auto.
  - exfalso. destruct (nines_facts _ _ _ N) as (o & o' & l & E & _ & _ & _ & _ & _ & _ & _ & So & _). destruct Cp as (x & Ex & _ & _ & So' & _). congruence.
Qed.
Inductive goes_w (s : mst) : mst -> Prop := GW0 : goes_w s s | GWS s1 k p' : goes_w s s1 -> Pwide (as_one s1 k) p' -> Alone s1 k p' -> goes_w s (after s1 k p').
Theorem refused_for_good s s' k : Refused_client s k -> goes_w s s' -> Left_at s s' k.
Proof.
  intros C G. induction G as [|s1 j p' _ IH W _]; [split; [exact C|reflexivity|apply frame_refl]|]. destruct IH as [I1 I2 I3]. destruct (Nat.eq_dec k j) as [<-|N].
  - destruct (closed_step _ _ _ W I1) as (A1 & A2 & A3 & A4 & _). split; unfold Refused_client; rewrite ?after_at; cbn [q_n q_tx q_src]; [auto|congruence|exact (frame_trans _ _ _ I3 A4)].
  - split; unfold Refused_client; rewrite ?after_off by exact N; assumption.
Qed.

(** ** An execution without its refusals (D1-09) *)
(** No request in the form of HTTP/0.9 was read whole. *)
Definition No_nine (s : mst) : Prop := forall k l v, In l (s_lives (q_n (m_cl s k))) -> c_ph (l_end l) <> PEnd (E09 v).
Record Same_pool (s r : mst) : Prop := mkSamePool {
  sp_cs : m_cs r = m_cs s; sp_who : forall c, m_who r c = m_who s c;
  sp_cl : forall k, m_cl r k = m_cl s k \/ (Refused_client s k /\ q_tx (m_cl r k) = None /\ s_lives (q_n (m_cl r k)) = s_lives (q_n (m_cl s k))) }.
Lemma wide_lives s s' : Pwide s s' -> More (s_lives (p_n s)) (s_lives (p_n s')).
Proof.
  intros W. destruct (headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & L & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & N & -> & ->)|(s1 & S & _ & A & _)]]]].
  - exact (on_lives _ _ (proj1 (pstep_onward _ _ _ _ S))).
  - destruct (last_fe _ _ _ L) as (x & _ & E & _). cbn [p_n]. rewrite E. apply more_refl.
  - apply more_refl.
  - destruct (nines_facts _ _ _ N) as (o & o' & l & _ & _ & E & _). cbn [p_n]. rewrite E. apply more_app.
  - rewrite (al_lives _ _ A). exact (on_lives _ _ (proj1 (pstep_onward _ _ _ _ S))).
Qed.
Lemma no_nine_less s k p' : Pwide (as_one s k) p' -> No_nine (after s k p') -> No_nine s.
Proof.
  intros W H j l v I. apply (H j). destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at|rewrite after_off by exact N; exact I]. cbn [q_n]. destruct (wide_lives _ _ W) as (z & E). cbn [as_one p_n] in E. rewrite E. apply in_or_app. auto.
Qed.
(** Then no handler runs for one. *)
Lemma none_versioned s : wrun s -> No_nine s -> forall k, Versioned (q_n (m_cl s k)).
Proof.
  induction 1 as [|s k p' R IH W _]; intros Nn j; [intros o v E; discriminate E|]. pose proof (IH (no_nine_less _ _ _ W Nn)) as V.
  destruct (Nat.eq_dec j k) as [->|N]; [rewrite after_at; cbn [q_n]|rewrite after_off by exact N; apply V].
  destruct (headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & L & _ & _ & ->)|[(n & cs & sr & a & b & C & _ & _ & ->)|[(n & n' & cs & sr & N & _ & ->)|(s1 & _ & (x & v & Ex & Hx & Px) & _)]]]]; cbn [p_n].
  - destruct (pstep_moves _ _ _ _ S) as [->|M]; [exact (V k)|exact (versioned_moves _ _ _ M (V k))].
  - intros o v E Ha. destruct (last_closing _ _ _ L) as (x & Ex & Hx & _). congruence.
  - intros o v E Ha. destruct C as (x & Ex & Hx & _). cbn [drained s_cur] in E. congruence.
  - exfalso. destruct (nines_facts _ _ _ N) as (o & o' & l & _ & _ & El & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q & Ql & _ & _ & _ & v & P). apply (Nn k l v); [rewrite after_at; cbn [q_n p_n]; rewrite El; apply in_or_app; right; left; reflexivity|congruence].
  - destruct (V k _ _ Ex Hx Px).
Qed.
Theorem unrefused s : wrun s -> No_nine s -> exists r, mrun r /\ Same_pool s r.
Proof.
  induction 1 as [|s k p' R IH W Al]; intros Nn.
  - exists m0. split; [constructor|]. split; auto.
  - destruct (IH (no_nine_less _ _ _ W Nn)) as (r & Rr & [E1 E2 E3]). pose proof (no_nine_less _ _ _ W Nn) as Nn0.
    assert (No9 : ~ ServesNine (q_n (m_cl s k))) by (intros (o & v & Eo & Ho & P); exact (none_versioned _ R Nn0 k _ _ Eo Ho P)).
    assert (Tx : forall j, q_tx (m_cl r j) = q_tx (m_cl s j)) by (intros j; destruct (E3 j) as [->|((_ & T) & T' & _)]; congruence).
    assert (Same : p_cs p' = m_cs s -> (forall c, who_next (m_who s) k (m_cs s) (p_cs p') c = m_who s c)) by (intros E c; apply who_same; now rewrite E).
    destruct (E3 k) as [Ek|(C & T & Lv)].
    + (* not refused so far *) assert (Ea : as_one r k = as_one s k) by (unfold as_one; now rewrite Ek, E1).
      assert (Base : Pstep (as_one s k) p' -> exists r', mrun r' /\ Same_pool (after s k p') r').
      { intros S. exists (after r k p'). split; [|split].
        - refine (MRS _ _ _ _ _ Rr _ _); [rewrite Ea; exact S|]. intros j c N O. rewrite Tx in O. rewrite E1. exact (Al j c N O).
        - reflexivity.
        - intros c. cbn. now rewrite E1, E2.
        - intros j. unfold Refused_client. destruct (Nat.eq_dec j k) as [->|N]; [rewrite !after_at; auto|rewrite !after_off by exact N; exact (E3 j)]. }
      remember (as_one s k) as p eqn:Ep. destruct W as [p p' S _|n n' cs sr L N|n cs sr a b Cn _ _ _ _|n n' cs sr N|n n' cs sr no x p0 k0 ca u h d m o l c fr mk N|n n' cs sr N O|n n' cs sr no x p0 k0 ca u N E O|n n' cs sr no x p0 N O].
      * exact (Base S).
      * (* the refusal *) clear Base. injection Ep as -> -> Et ->. exists r. split; [exact Rr|]. split; [exact E1|intros c; rewrite E2; symmetry; exact (Same eq_refl c)|]. intros j. unfold Refused_client. destruct (Nat.eq_dec j k) as [->|Nj]; [right|rewrite !after_off by exact Nj; exact (E3 j)].
        rewrite after_at. cbn [q_n q_tx]. split; [split; [exact (last_closing _ _ _ L)|reflexivity]|]. rewrite Ek. split; [now rewrite <- Et|]. destruct (last_fe _ _ _ L) as (x & _ & El & _). exact (eq_sym El).
      * (* dropped *) clear Base. injection Ep as -> -> Et ->. exists r. split; [exact Rr|]. split; [exact E1|intros c; rewrite E2; symmetry; exact (Same eq_refl c)|]. intros j. unfold Refused_client. destruct (Nat.eq_dec j k) as [->|Nj]; [right|rewrite !after_off by exact Nj; exact (E3 j)].
        rewrite after_at. cbn [q_n q_tx]. split; [split; [exact Cn|reflexivity]|]. rewrite Ek. split; [now rewrite <- Et|reflexivity].
      * (* HTTP/0.9 *) exfalso. destruct (nines_facts _ _ _ N) as (o & o' & l & _ & _ & El & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q & Ql & _ & _ & _ & v & P). apply (Nn k l v); [rewrite after_at; cbn [q_n p_n]; rewrite El; apply in_or_app; right; left; reflexivity|congruence].
      * injection Ep as -> _ _ _. contradiction.
      * injection Ep as -> _ _ _. contradiction.
      * injection Ep as -> _ _ _. contradiction.
      * injection Ep as -> _ _ _. contradiction.
    + (* refused before: only a connection that no one has can be closed *)
      destruct (closed_step _ _ _ W C) as (A1 & A2 & A3 & A4 & A5). destruct C as (C & Ts).
      assert (Cl' : forall r', (forall j, m_cl r' j = m_cl r j) -> forall j, m_cl r' j = m_cl (after s k p') j \/ (Refused_client (after s k p') j /\ q_tx (m_cl r' j) = None /\ s_lives (q_n (m_cl r' j)) = s_lives (q_n (m_cl (after s k p') j)))).
      { intros r' Q j. rewrite Q. unfold Refused_client. destruct (Nat.eq_dec j k) as [->|Nj]; [right|rewrite !after_off by exact Nj; exact (E3 j)]. rewrite after_at. cbn [q_n q_tx]. split; [auto|]. split; [exact T|]. rewrite (fr_lives _ _ A4). exact Lv. }
      destruct A5 as [A5|(c & u & Eu & A5)].
      * exists r. split; [exact Rr|]. split; [cbn; congruence|intros c; rewrite E2; symmetry; exact (Same A5 c)|exact (Cl' r (fun _ => eq_refl))].
      * destruct (u_open u) eqn:Ou.
        -- assert (Nob : forall j, tx_on (q_tx (m_cl r j)) <> Some c).
           { intros j X. rewrite Tx in X. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite Ts in X; discriminate X|]. destruct (Al _ _ Nj X) as (Q & _). rewrite A5, (setn_at _ _ _ _ Eu), Eu in Q. injection Q as Q. apply (f_equal u_open) in Q. cbn in Q. congruence. }
           destruct (idle_apart cd host r k c u Rr ltac:(rewrite E1; exact Eu) Nob) as (R' & _ & Q). eexists. split; [exact R'|]. split; [cbn; congruence| |exact (Cl' _ Q)]. intros c0. cbn. now rewrite E1, E2, A5.
        -- assert (Q : closed u = u) by (destruct u; cbn in *; now subst). assert (A6 : p_cs p' = m_cs s) by (rewrite A5, Q; exact (setn_same _ _ _ Eu)).
           exists r. split; [exact Rr|]. split; [cbn; congruence|intros c0; rewrite E2; symmetry; exact (Same A6 c0)|exact (Cl' r (fun _ => eq_refl))].
Qed.
End PROXY.
