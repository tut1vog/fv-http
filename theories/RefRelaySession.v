(** REF-X01 at the proxy: the requests that came on the downstream
    connection, as the exchanges of [HFIngressTransaction] in the role of
    a gateway.

    [Story ph a x l g ups]: the octets [a] that came make up a session of
    HF's exchanges, of which [x] is not used yet.  The exchanges have the
    very requests of the log [l]; in each, the head sent upstream, the 100s
    relayed and the final response are the ones that the connection of its
    number carried and that the group of its number holds ([bound]).

    A request whose content the proxy never waits for, because the header
    section alone is refused, is no completed exchange; the state in which
    the connection then ends is described by [Closing]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RSer SpRun Mono HFContext HFOctets HFStatus HFServerRead HFClientRead HFProxy HFSeq HFPersist
  HFH1Detail HFIngress HFIngressRun HFIngressDecisionRun HFIngressLines HFRequestFields HFRequestPolicyFields HFIngressExpect HFIngressTransaction HFServerConn HFClientConn.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefVerdict RefIngress RefTrace RefProxy.
From FvHttp Require HFIngress.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.

(** ** The parameters of a session *)
(** The proxy hands the content on and does not decode it. *)
Definition untouched (fs : list field) (x y : bytes) := y = x.
Definition forwardable q := negb (expects_continue q) && RefProxy.eligible q && match relay_req gateway q with Some _ => true | None => false end.
Definition turned_down q := forwardable q = false.
(** What the header section alone decides. *)
Definition told_off q r := expects_continue q = true /\ r = to_resp (reject_response (req_method q) 417) \/
  req_method q = s_CONNECT /\ r = to_resp (reject_response (req_method q) 403).
Definition relay_complete := complete untouched turned_down (fun _ => False) no_limits Should (Some gateway) false told_off.
Definition relay_session := session untouched remains turned_down (fun _ => False) no_limits Should (Some gateway) false told_off.
Local Abbreviation story := (history Should (Some gateway) false told_off).
Local Abbreviation paid' := (paid (Some gateway)).

(** No read was asked for once a complete header section called for an
    answer. *)
Definition waiting b ps := forall pre y post, ps = pre ++ y :: post ->
  proxy_in EOpen (b ++ concat pre) = MoreDown /\ proxy_early (b ++ concat pre) = None.

(** The exchange number [i], on the connections. *)
Definition bound (g : list (list response)) (ups : list (nat * cconn)) i a :=
  exists ws, nth_error g i = Some ws /\ ws <> [] /\ (exists p n, In (SendFinal (to_resp (last ws none_yet)) p n) (ticks a)) /\
  (forall p w, In (SendHead p w) (ticks a) -> exists k z, nth_error ups i = Some (i,k) /\ c_sent k = [p] /\ c_out k = w ++ z) /\
  (forall u v, In (Relay100 u v) (ticks a) -> In v ws /\ exists k, nth_error ups i = Some (i,k) /\ In (0,u) (c_got k)) /\
  match treatment a with
  | Accepted _ => exists k p, nth_error ups i = Some (i,k) /\ c_sent k = [p] /\ FwdReq Should gateway (asked a) p
  | Declined => nth_error ups i = None end.
Definition Story ph a x (l : list entry) g ups := exists xs st ps, relay_session fresh xs st /\ phase st = ph /\
  a = HFIngressRun.input st ++ concat ps /\ x = buffer st ++ concat ps /\ waiting (buffer st) ps /\ (ph = Ended -> ps = []) /\
  l = map Took (map asked xs) /\ length g = length xs /\ forall i e, nth_error xs i = Some e -> bound g ups i e.

Lemma story_open : Story Open [] [] [] [] [].
Proof.
  exists [],fresh,[]. split; [constructor|]. do 3 (split; [reflexivity|]). split; [intros [|? ?] ? ?; discriminate|]. split; [reflexivity|].
  do 2 (split; [reflexivity|]). intros [|i]; discriminate.
Qed.
Lemma story_read a x l g ups y : Story Open a x l g ups -> proxy_in EOpen x = MoreDown -> proxy_early x = None -> Story Open (a ++ y) (x ++ y) l g ups.
Proof.
  intros (xs & st & ps & S & P & A & X & W & _ & R) M N. exists xs,st,(ps ++ [y]). split; [exact S|]. split; [exact P|].
  split; [now rewrite A, concat_app, app_assoc; cbn; rewrite app_nil_r|]. split; [now rewrite X, concat_app, app_assoc; cbn; rewrite app_nil_r|].
  split; [|split; [discriminate|exact R]]. intros pre z post E. destruct post as [|w post _] using rev_ind.
  - apply app_inj_tail in E as [<- _]. rewrite <- X. auto.
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. exact (W _ _ _ E).
Qed.
Lemma story_logs ph a x l g ups : Story ph a x l g ups -> length g = length l.
Proof. intros (xs & st & ps & _ & _ & _ & _ & _ & _ & -> & L & _). now rewrite !length_map. Qed.

(** ** One exchange more *)
Lemma bound_more g ups i a ws up : bound g ups i a -> (length ups = length g \/ up = []) -> bound (g ++ [ws]) (ups ++ up) i a.
Proof.
  intros (w & N & Ne & F & H & I & T) L. assert (Li : i < length g) by (apply nth_error_Some; congruence).
  assert (K : forall r, nth_error ups i = Some r -> nth_error (ups ++ up) i = Some r) by (intros r E; rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]).
  exists w. split; [now rewrite nth_error_app1|]. split; [exact Ne|]. split; [exact F|]. split; [|split].
  - intros p v J. destruct (H _ _ J) as (k & z & A & B). eauto 6.
  - intros u v J. destruct (I _ _ J) as (A & k & B & C). eauto 6.
  - destruct (treatment a).
    + destruct T as (k & p & A & B). eauto 6.
    + destruct L as [L| ->]; [apply nth_error_None in T; lia|now rewrite app_nil_r].
Qed.
Lemma story_more ph a x l g ups q z cl up ws : Story Open a x l g ups -> length ups = length l ->
  (forall b ps, x = b ++ concat ps -> waiting b ps -> exists e, relay_complete b e /\ b ++ arrived e = x /\ asked e = q /\ remainder e = z /\ must_close e = cl /\
    (ph = Ended \/ ph = Open /\ MayGoOn true q cl /\ remains (length l) e) /\ bound (g ++ [ws]) (ups ++ up) (length l) e) ->
  Story ph a z (l ++ [Took q]) (g ++ [ws]) (ups ++ up).
Proof.
  intros St Lu C. pose proof (story_logs _ _ _ _ _ _ St) as Lg. destruct St as (xs & st & ps & S & P & A & X & W & _ & L & Lx & Bd).
  destruct (C _ _ X W) as (e & C1 & C2 & Q & Z & Cl & Ph & B). assert (Ls : length (log st) = length l).
  { pose proof (logged _ _ _ _ _ _ _ _ _ _ _ _ S) as E. cbn in E. rewrite E, L, !length_map. reflexivity. }
  exists (xs ++ [e]),(advance st e ph),[]. split.
  { assert (Cm : commits untouched remains turned_down (fun _ => False) no_limits Should (Some gateway) false told_off st e (advance st e ph)).
    { apply commit; [exact P|exact C1|]. destruct Ph as [->|(-> & M & R)]; [now left|right]. split; [reflexivity|]. rewrite Q, Cl. split; [exact M|]. now rewrite Ls. }
    clear - S Cm. unfold relay_session in *. induction S as [s|s b t rest v B S IH]; cbn [app]; [econstructor; [exact Cm|constructor]|econstructor; [exact B|exact (IH Cm)]]. }
  split; [reflexivity|]. split.
  { cbn [concat]. rewrite app_nil_r. change (HFIngressRun.input (advance st e ph)) with (HFIngressRun.input st ++ arrived e). rewrite A. f_equal. rewrite X in C2. apply app_inv_head in C2. congruence. }
  split; [cbn [advance buffer concat]; rewrite app_nil_r; congruence|]. split; [intros [|? ?] ? ?; discriminate|]. split; [reflexivity|].
  split; [rewrite !map_app, <- L; cbn; now rewrite Q|]. split; [rewrite !length_app, Lx; reflexivity|].
  intros i e' N. destruct (Nat.lt_ge_cases i (length xs)) as [Li|Li].
  - rewrite nth_error_app1 in N by exact Li. apply bound_more; [exact (Bd _ _ N)|left; congruence].
  - rewrite nth_error_app2 in N by exact Li. destruct (i - length xs) as [|[|?]] eqn:D; try discriminate. injection N as <-.
    replace i with (length l) by (rewrite L, !length_map; lia). exact B.
Qed.

(** ** The ticks of an exchange *)
Section Ticks.
Variables (x : bytes) (q : request).
Hypothesis Free : ~ Owed q (indicates (req_fields q)).
Lemma free_paid h : paid' x q h.
Proof. right. intros O. destruct (Free O). Qed.
Lemma arriving_free post : forall h, story x q h -> ~ In Interrupted h -> story x q (arriving post h).
Proof.
  induction post as [|y r IH]; intros h S N; cbn [arriving]; [exact S|].
  assert (S1 : story x q (AwaitContent :: h)) by (constructor; [exact S|split; [exact N|apply free_paid]]).
  apply IH; [constructor; [exact S1|]; split; [intros [E|I]; [discriminate|auto]|apply free_paid]|].
  intros [E|[E|I]]; try discriminate; auto.
Qed.
End Ticks.

(** The 100s relayed; the other interim responses have no tick. *)
Fixpoint hundreds (gs : list (nat * response)) (ps : list (response * bytes)) : list tick :=
  match gs, ps with
  | (_,u) :: gs, (v,_) :: ps => (if rsp_status u =? 100 then [Relay100 u v] else []) ++ hundreds gs ps
  | _, _ => [] end.
Definition passed q gs (ps : list (response * bytes)) :=
  Forall (fun e : nat * response => fst e = 0 /\ interim (rsp_status (snd e)) = true) gs /\
  (snd (req_version q) = 0 /\ ps = [] \/
   1 <= snd (req_version q) /\ Forall2 (fun (e : nat * response) (p : response * bytes) => FwdResp Should gateway (req_method q) (snd e) (fst p)) gs ps).
Lemma hundreds_in q gs ps t : passed q gs ps -> In t (hundreds gs ps) -> exists u v, t = Relay100 u v /\ In (0,u) gs /\ In v (map fst ps) /\
  rsp_status u = 100 /\ FwdResp Should gateway (req_method q) u v /\ 1 <= snd (req_version q).
Proof.
  intros [Z [[_ ->]|[V F]]]; [destruct gs as [|[? ?] ?]; intros []|]. revert Z. induction F as [|[n u] [v w] gs ps H _ IH]; intros Z I; [destruct I|].
  inversion Z as [|? ? [Z1 _] Z2]; subst. cbn in Z1, H. subst n. cbn [hundreds] in I. apply in_app_iff in I as [I|I].
  - destruct (Nat.eqb_spec (rsp_status u) 100) as [E|]; [|destruct I]. destruct I as [<-|[]]. exists u,v. cbn. auto 8.
  - destruct (IH Z2 I) as (u' & v' & A & B & C & D). exists u',v'. cbn. auto.
Qed.
Lemma hundreds_story x q gs ps h : passed q gs ps -> story x q h -> ~ In Interrupted h -> ~ answered h -> (gs <> [] -> sent_head h) ->
  story x q (rev (hundreds gs ps) ++ h).
Proof.
  intros P S N A H. assert (G : forall t, In t (rev (hundreds gs ps)) -> In t (hundreds gs ps)) by (intros t; apply in_rev).
  induction (rev (hundreds gs ps)) as [|t l IH]; [exact S|]. cbn [app]. constructor; [apply IH; intros; apply G; now right|].
  destruct (hundreds_in _ _ _ _ P (G t (or_introl eq_refl))) as (u & v & -> & I & _ & U & F & V).
  assert (Q : forall t, In t l -> exists u v, t = Relay100 u v) by (intros t J; destruct (hundreds_in _ _ _ _ P (G t (or_intror J))) as (u1 & v1 & -> & _); eauto).
  split; [intros J; apply in_app_iff in J as [J|J]; [destruct (Q _ J) as (? & ? & ?); discriminate|auto]|].
  split; [intros (r & i & n & J); apply in_app_iff in J as [J|J]; [destruct (Q _ J) as (? & ? & ?); discriminate|apply A; do 3 eexists; exact J]|].
  split; [|split; [exact V|split; [exact U|eauto]]]. destruct H as (p & w & J); [intros ->; destruct I|]. exists p,w. apply in_app_iff. auto.
Qed.

Lemma not_expecting q : expects_continue q = false -> ~ Owed q (indicates (req_fields q)).
Proof. intros E (X & _). change (expects_continue q = true) in X. congruence. Qed.
Lemma forward_parts e x q u z cl : proxy_in e x = Forward q u z cl -> exists c, server_says reader e x = SRead q z c /\ cl = px_close q c /\ forwardable q = true.
Proof.
  unfold proxy_in, forwardable. destruct (server_says _ _ _) as [b y k|[s|]| |]; try discriminate.
  destruct (expects_continue b) eqn:X; [discriminate|]. destruct (RefProxy.eligible b) eqn:L; [|discriminate].
  destruct (relay_req _ b) eqn:F; [|discriminate]. intros [= <- _ <- <-]. exists k. rewrite X, L, F. auto.
Qed.
Lemma forwardable_parts q : forwardable q = true -> expects_continue q = false /\ req_method q <> s_CONNECT.
Proof.
  unfold forwardable. rewrite !andb_true_iff. intros [[X L] _]. split; [now apply negb_true_iff|]. intros M.
  unfold RefProxy.eligible in L. rewrite M in L. destruct (destination q); discriminate.
Qed.

Lemma head_wire u b c : ReqOctets strict u b c -> exists h t, u = h ++ t /\ Head strict h (req_method b,req_target b,req_version b) (req_fields b) [].
Proof.
  intros [_ R]. specialize (R []). inversion R as [? m t j v fs x1 bo tr ? f ? H _ _ _ _ B K]; subst. rewrite app_nil_r in *.
  destruct (head_cut _ _ _ _ _ H) as (h & -> & _ & U). exists h,x1. split; [reflexivity|]. specialize (U []). rewrite app_nil_r in U. exact U.
Qed.
Lemma part_dec (h v : bytes) : {exists z, v = h ++ z} + {~ exists z, v = h ++ z}.
Proof.
  destruct (list_eq_dec Byte.byte_eq_dec (firstn (length h) v) h) as [E|N].
  - left. exists (skipn (length h) v). rewrite <- E at 1. symmetry. apply firstn_skipn.
  - right. intros [z ->]. apply N. rewrite firstn_app, Nat.sub_diag, firstn_all. apply app_nil_r.
Qed.

(** ** The exchanges of the program *)
Definition acted (h : bytes) (b : request) v gs ps post cl r :=
  SendFinal (to_resp r) (plan cl) (Some (plan cl)) :: rev (hundreds gs ps) ++ (if part_dec h v then [SendHead b h] else []) ++ Processed :: arriving post [].
Lemma plain_in post t : In t (arriving post []) -> t = AwaitContent \/ exists y, t = Receive y.
Proof. intros I. destruct (arriving_in _ _ _ I) as [[]|J]; exact J. Qed.

(** A request that was sent upstream, and its final response, relayed or
    of the proxy's own. *)
Theorem story_forwarded e a x l g ups q z c b u cu v left gs ps r cl k :
  Story Open a x l g ups -> length ups = length l -> server_says reader e x = SRead q z c -> forwardable q = true ->
  FwdReq Should gateway q b -> ReqOctets strict u b cu -> v ++ left = u -> (gs <> [] -> left = []) -> passed q gs ps ->
  c_sent k = [b] -> c_out k = v -> incl gs (c_got k) -> 200 <= rsp_status r < 600 -> says_close (rsp_fields r) = cl -> (cl = false -> MayGoOn true q c) ->
  Story (if cl then Ended else Open) a z (l ++ [Took q]) (g ++ [map fst ps ++ [r]]) (ups ++ [(length l,k)]).
Proof.
  intros S Lu E Fo F U Uv Lf P Ks Ko Kg St Sc Go. destruct (forwardable_parts _ Fo) as [X M].
  pose proof (not_expecting _ X) as Fr. pose proof (story_logs _ _ _ _ _ _ S) as Lg.
  assert (C : HFIngress.compatible q) by (apply payload_compatible; unfold connect_payload; destruct (bytes_eqb (req_method q) s_CONNECT) eqn:B; [apply bytes_eqb_eq in B; contradiction|reflexivity]).
  destruct (read_header _ _ _ _ _ E C) as (d & H). destruct (head_wire _ _ _ U) as (h & t & Eh & Hd).
  apply (story_more _ _ x _ _ _ _ _ c); [exact S|exact Lu|]. intros b0 qs Xe W.
  destruct (first_head q qs b0) as (pre & post & Fq & Rec); [rewrite <- Xe; eauto|].
  set (x0 := b0 ++ concat pre) in *.
  set (tk := acted h b v gs ps post cl r).
  set (en := HFIngressTransaction.Exchange pre x0 tk q (Accepted (req_body q)) z c).
  assert (Hs : gs <> [] -> exists w, v = h ++ w) by (intros N; rewrite (Lf N), app_nil_r in Uv; subst v; eauto).
  assert (Pm : forall t0, In t0 tk -> t0 = SendFinal (to_resp r) (plan cl) (Some (plan cl)) \/ (exists u1 v1, t0 = Relay100 u1 v1 /\ In (0,u1) gs /\ In v1 (map fst ps)) \/
      (t0 = SendHead b h /\ exists w, v = h ++ w) \/ t0 = Processed \/ t0 = AwaitContent \/ exists y, t0 = Receive y).
  { intros t0 [<-|I]; [now left|right]. apply in_app_iff in I as [I|I].
    - apply in_rev in I. destruct (hundreds_in _ _ _ _ P I) as (u1 & v1 & -> & I1 & I2 & _). left. eauto 6.
    - right. apply in_app_iff in I as [I|[<-|I]]; [|auto|right; right; exact (plain_in _ _ I)]. destruct (part_dec h v) as [Y|]; [|destruct I]. destruct I as [<-|[]]. auto. }
  assert (Inp : forall l0 h0, (forall t0, In t0 l0 -> forall y, t0 <> Receive y) -> HFIngressExpect.input x0 (l0 ++ h0) = HFIngressExpect.input x0 h0).
  { induction l0 as [|t0 l0 IH]; intros h0 N; [reflexivity|]. cbn [app]. rewrite <- (IH h0) by (intros; apply N; now right).
    pose proof (N t0 (or_introl eq_refl)) as N0. destruct t0; try reflexivity. destruct (N0 part eq_refl). }
  assert (X0 : HFIngressExpect.input x0 (Processed :: arriving post []) = x).
  { cbn [HFIngressExpect.input]. rewrite arriving_input. cbn [HFIngressExpect.input]. unfold x0. rewrite <- app_assoc, <- concat_app, <- Fq. auto. }
  assert (Xt : HFIngressExpect.input x0 tk = x).
  { unfold tk, acted. cbn [HFIngressExpect.input]. rewrite app_assoc, Inp; [exact X0|]. intros t0 I y ->. apply in_app_iff in I as [I|I].
    - apply in_rev in I. destruct (hundreds_in _ _ _ _ P I) as (? & ? & ? & _). discriminate.
    - destruct (part_dec h v); [destruct I as [I|[]]; discriminate|destruct I]. }
  assert (Rq : Req lenient_req x q z c) by exact (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)).
  assert (Fl : full x q) by (exists z, c; now apply (common _ _ _ _ _ C)).
  assert (H1 : story x0 q (Processed :: arriving post [])).
  { destruct (recognition_header _ _ _ _ Rec) as (d1 & H1).
    constructor; [apply arriving_free; [exact Fr|econstructor; exact H1|tauto]|]. split; [intros I; destruct (plain_in _ _ I) as [Z|[? Z]]; discriminate|].
    split; [now apply free_paid|]. split; [intros I; destruct (plain_in _ _ I) as [Z|[? Z]]; discriminate|]. now rewrite <- X0 in Fl. }
  set (h2 := (if part_dec h v then [SendHead b h] else []) ++ Processed :: arriving post []).
  assert (No : ~ In Interrupted h2 /\ ~ answered h2).
  { assert (Q : forall t0, In t0 h2 -> t0 = SendHead b h \/ t0 = Processed \/ t0 = AwaitContent \/ exists y, t0 = Receive y).
    { intros t0 I. apply in_app_iff in I as [I|[<-|I]]; [|auto|right; right; exact (plain_in _ _ I)]. destruct (part_dec h v); [destruct I as [<-|[]]; auto|destruct I]. }
    split; [intros I|intros (? & ? & ? & I)]; destruct (Q _ I) as [Z|[Z|[Z|[? Z]]]]; discriminate. }
  assert (H2 : story x0 q h2).
  { unfold h2 in *. destruct (part_dec h v); [|exact H1]. constructor; [exact H1|].
    split; [intros I; apply (proj1 No); now right|]. split; [intros (? & ? & ? & I); apply (proj2 No); do 3 eexists; right; exact I|].
    split; [intros (? & ? & [I|I]); [discriminate|destruct (plain_in _ _ I) as [Z|[? Z]]; discriminate]|]. split; [eauto|exact Hd]. }
  assert (H3 : story x0 q (rev (hundreds gs ps) ++ h2)).
  { apply hundreds_story; [exact P|exact H2|exact (proj1 No)|exact (proj2 No)|]. intros N. unfold h2. destruct (part_dec h v) as [|Nn]; [|destruct (Nn (Hs N))]. exists b,h. now left. }
  assert (Hr : forall t0, In t0 (rev (hundreds gs ps)) -> exists u1 v1, t0 = Relay100 u1 v1) by (intros t0 I; apply in_rev in I; destruct (hundreds_in _ _ _ _ P I) as (? & ? & ? & _); eauto).
  assert (H4 : story x0 q tk).
  { constructor; [exact H3|]. split; [intros I; apply in_app_iff in I as [I|I]; [destruct (Hr _ I) as (? & ? & ?); discriminate|exact (proj1 No I)]|].
    split; [intros (r1 & i & n & I); apply in_app_iff in I as [I|I]; [destruct (Hr _ I) as (? & ? & ?); discriminate|apply (proj2 No); do 3 eexists; exact I]|].
    split; [exact St|]. split; [intros Z; contradiction|]. split; [left; now apply free_paid|]. intros _ _. reflexivity. }
  assert (Co : relay_complete b0 en).
  { repeat split; cbn [en before_head recognized_at ticks HFIngressTransaction.message treatment remainder must_close].
    - exact Rec.
    - exact H4.
    - right. split; [now apply free_paid|]. intros _ _. do 3 eexists. now left.
    - right. apply in_app_iff. right. apply in_app_iff. right. now left.
    - intros I. destruct (Pm _ I) as [Z|[(? & ? & Z & _)|[[Z _]|[Z|[Z|[? Z]]]]]]; discriminate.
    - do 3 eexists. now left.
    - change (lines_checked lenient_req (fun _ => False) no_limits Should EOpen (HFIngressExpect.input x0 tk) (SRead q z c)).
      rewrite Xt. apply read_checked_lines; [exact (read_open _ _ _ _ _ E)|exact C].
    - intros Z. contradiction. }
  assert (Ar : b0 ++ arrived en = x).
  { unfold arrived. cbn [en before_head ticks]. rewrite app_assoc. fold x0. now rewrite <- collected. }
  exists en. split; [exact Co|]. split; [exact Ar|]. do 3 (split; [reflexivity|]). split.
  - destruct cl; [now left|right]. split; [reflexivity|]. split; [now apply Go|]. exists (to_resp r). split; [do 3 eexists; reflexivity|exact Sc].
  - exists (map fst ps ++ [r]). rewrite <- Lg at 1. split; [now rewrite nth_error_app2, Nat.sub_diag by reflexivity|]. split; [now destruct ps|].
    assert (Nu : nth_error (ups ++ [(length l,k)]) (length l) = Some (length l,k)) by (rewrite <- Lu, nth_error_app2, Nat.sub_diag by reflexivity; reflexivity).
    rewrite last_last. cbn [en ticks treatment]. split; [do 2 eexists; now left|]. split; [|split].
    + intros p w I. destruct (Pm _ I) as [Z|[(? & ? & Z & _)|[[Z (w1 & Z1)]|[Z|[Z|[? Z]]]]]]; try discriminate. injection Z as -> ->. exists k,w1. split; [exact Nu|]. split; [exact Ks|congruence].
    + intros u1 v1 I. destruct (Pm _ I) as [Z|[(u2 & v2 & Z & I1 & I2)|[[Z _]|[Z|[Z|[? Z]]]]]]; try discriminate. injection Z as -> ->. split; [apply in_app_iff; auto|]. exists k. split; [exact Nu|apply Kg, I1].
    + exists k,b. auto.
Qed.

(** A request that the proxy answers itself. *)
Lemma early_told x q : proxy_early x = None -> preview x = Some (bare q) -> expects_continue q = false.
Proof. unfold proxy_early. intros E P. rewrite P in E. change (expects_continue (bare q)) with (expects_continue q) in E. now destruct (expects_continue q). Qed.
Theorem story_local e a x l g ups q z c st : Story Open a x l g ups -> length ups = length l -> server_says reader e x = SRead q z c -> HFIngress.compatible q ->
  forwardable q = false -> In st [403;417;501;502] -> (expects_continue q = true -> st = 417) ->
  Story Ended a z (l ++ [Took q]) (g ++ [[reject_response (req_method q) st]]) ups.
Proof.
  intros S Lu E C Fo I St. set (r := reject_response (req_method q) st). pose proof (story_logs _ _ _ _ _ _ S) as Lg.
  destruct (read_header _ _ _ _ _ E C) as (d & H). rewrite <- (app_nil_r ups).
  apply (story_more _ _ x _ _ _ _ _ c); [exact S|exact Lu|]. intros b0 qs Xe W.
  destruct (first_head q qs b0) as (pre & post & Fq & Rec); [rewrite <- Xe; eauto|].
  set (x0 := b0 ++ concat pre) in *. set (fin := SendFinal (to_resp r) Close (Some Close)).
  assert (Fl : full x q).
  { exists z, c. apply (common _ _ _ _ _ C). exact (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)). }
  destruct (recognition_header _ _ _ _ Rec) as (d1 & H1).
  assert (Rg : 200 <= status (to_resp r) < 600 /\ (req_method q = s_CONNECT -> 300 <= status (to_resp r))) by (destruct I as [<-|[<-|[<-|[<-|[]]]]]; cbn; lia).
  assert (Go : exists tk, story x0 q tk /\ HFIngressExpect.input x0 tk = x /\ In fin tk /\ In Processed tk /\
    forall t, In t tk -> t = fin \/ t = Processed \/ t = AwaitContent \/ exists y, t = Receive y).
  { destruct (expects_continue q && (1 <=? snd (req_version q))) eqn:X.
    - apply andb_true_iff in X as [X V]. apply Nat.leb_le in V. assert (Np : post = []).
      { destruct post as [|y post]; [reflexivity|exfalso]. destruct (W _ _ _ Fq) as [_ N].
        pose proof (read_reads _ _ _ _ _ E) as Rd. rewrite Xe, Fq, <- (app_nil_r (concat (pre ++ _))), split_more in Rd.
        rewrite (early_told _ _ N (header_preview _ _ _ _ H1 V Rd)) in X. discriminate. }
      subst post. rewrite app_nil_r in Fq. subst qs. exists [Processed;fin]. split; [|split; [exact (eq_sym Xe)|split; [right; now left|split; [now left|]]]].
      + assert (B : story x0 q [fin]).
        { constructor; [econstructor; exact H1|]. split; [tauto|]. split; [intros (? & ? & ? & [])|]. split; [apply Rg|]. split; [apply Rg|].
          split; [right; split; [left; split; [exact X|]; unfold r; now rewrite (St X)|exact Rg]|]. intros _ _. reflexivity. }
        constructor; [exact B|]. split; [intros [Z|[]]; discriminate|]. split; [left; do 3 eexists; now left|]. split; [intros [Z|[]]; discriminate|].
        change (HFIngressExpect.input x0 [fin]) with x0. unfold x0. now rewrite <- Xe.
      + intros t [<-|[<-|[]]]; auto.
    - assert (Fr : ~ Owed q (indicates (req_fields q))).
      { intros (X1 & V & _). change (expects_continue q = true) in X1. apply Nat.leb_le in V. rewrite X1, V in X. discriminate. }
      assert (X0 : HFIngressExpect.input x0 (arriving post []) = x).
      { rewrite arriving_input. cbn [HFIngressExpect.input]. unfold x0. now rewrite <- app_assoc, <- concat_app, <- Fq. }
      assert (Q : forall t, In t (arriving post []) -> t = AwaitContent \/ exists y, t = Receive y) by apply plain_in.
      exists (fin :: Processed :: arriving post []). split; [|split; [exact X0|split; [now left|split; [right; now left|]]]].
      + constructor.
        * constructor; [apply arriving_free; [exact Fr|econstructor; exact H1|tauto]|]. split; [intros J; destruct (Q _ J) as [Z|[? Z]]; discriminate|].
          split; [now apply free_paid|]. split; [intros J; destruct (Q _ J) as [Z|[? Z]]; discriminate|]. now rewrite X0.
        * split; [intros [Z|J]; [discriminate|destruct (Q _ J) as [Z|[? Z]]; discriminate]|].
          split; [intros (? & ? & ? & [Z|J]); [discriminate|destruct (Q _ J) as [Z|[? Z]]; discriminate]|].
          split; [apply Rg|]. split; [apply Rg|]. split; [left; now apply free_paid|]. intros _ _. reflexivity.
      + intros t [<-|[<-|J]]; auto. }
  destruct Go as (tk & S1 & X1 & J1 & J2 & Q).
  exists (HFIngressTransaction.Exchange pre x0 tk q Declined z c). split; [|split; [|do 3 (split; [reflexivity|])]].
  - repeat split; cbn [before_head recognized_at ticks HFIngressTransaction.message treatment remainder must_close].
    + exact Rec.
    + exact S1.
    + right. split; [left; do 3 eexists; exact J1|]. intros _ _. do 3 eexists. exact J1.
    + exact J2.
    + intros J. destruct (Q _ J) as [Z|[Z|[Z|[? Z]]]]; discriminate.
    + do 3 eexists. exact J1.
    + change (lines_checked lenient_req (fun _ => False) no_limits Should EOpen (HFIngressExpect.input x0 tk) (SRead q z c)).
      rewrite X1. apply read_checked_lines; [exact (read_open _ _ _ _ _ E)|exact C].
    + exact Fo.
  - unfold arrived. cbn [before_head ticks]. rewrite app_assoc. fold x0. now rewrite <- collected.
  - split; [now left|]. exists [r]. rewrite <- Lg at 1. split; [now rewrite nth_error_app2, Nat.sub_diag by reflexivity|]. split; [discriminate|].
    cbn [ticks treatment last]. split; [do 2 eexists; exact J1|]. split; [|split].
    + intros p w J. destruct (Q _ J) as [Z|[Z|[Z|[? Z]]]]; discriminate.
    + intros u v J. destruct (Q _ J) as [Z|[Z|[Z|[? Z]]]]; discriminate.
    + rewrite app_nil_r. apply nth_error_None. lia.
Qed.

(** ** How a connection ends *)
Inductive Closing : bytes -> bytes -> list entry -> list (list response) -> list (response * bytes) -> list (nat * cconn) -> Prop :=
(** nothing more came, and nothing is owed; *)
| CL_end a x l g ups : Story Open a x l g ups -> Closing a x l g [] ups
(** the last request was read whole and answered; *)
| CL_whole a x l g ups : Story Ended a x l g ups -> Closing a x l g [] ups
(** its header section alone was answered, and its content never read; *)
| CL_early a x l g ups q r w : Story Open a x l g ups -> HeadOf x q -> told_off q (to_resp r) -> Closing a x l g [(r,w)] ups
(** a CONNECT with content was refused: HF gives it no reading; *)
| CL_connect a x z l g ups q c : Story Open a x l g ups -> Req lenient_req x q z c -> ~ HFIngress.compatible q ->
    Closing a z (l ++ [Took q]) (g ++ [[reject_response (req_method q) (if expects_continue q then 417 else 403)]]) [] ups
(** or what came is no request. *)
| CL_refused a x l g ups st m : Story Open a x l g ups -> (exists e, server_says reader e x = SRefuse (Some st)) ->
    Closing a x (l ++ [Refused st m]) (g ++ [[bare_answer st]]) [] ups.
