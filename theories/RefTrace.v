(** Executions of the HTTP/1.1 server loop with their events kept, and the
    exchanges they consist of.

    [Run] repeats the loop of [ref/main.ml] one read or write at a time.
    [traced] reads every such run as a sequence of the exchanges of
    [HFIngressTransaction], each with the fragments that came before its
    head was complete and the events since then. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Sound Complete Prefix Response SpRun Mono HFExact
  HFContext HFOctets HFStatus HFServerRead HFSeq HFGiven HFH1Detail HFIngress HFIngressRun HFIngressDecision
  HFRequestPolicyFields HFIngressDecisionRun HFIngressReview HFIngressChecked HFIngressLines HFIngressExpect HFIngressTransaction.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefSwitch RefIngress RefVerdict.
Import ListNotations.

Lemma preview_head x h : preview x = Some h ->
  exists d, head_of x (line_of h) (req_fields h) d /\ h = bare h.
Proof.
  unfold preview, head_of. destruct (head_loop lenient_req _ x) as [[[[m t] [j v]] fs] d| | |]; try discriminate.
  destruct j as [|[|j]]; try discriminate. destruct (_ && _); [|discriminate].
  intros [= <-]. exists d. split; reflexivity.
Qed.

(** A complete head is read the same whatever follows it. *)
Lemma preview_same x y h e q z c : preview x = Some h ->
  server_says reader e (x ++ y) = SRead q z c -> h = bare q.
Proof.
  intros P E. destruct (preview_head _ _ P) as (d & H & ->).
  destruct (read_head _ _ _ _ _ E) as (d' & G).
  apply (head_more _ y) in H. unfold head_of in H,G. rewrite H in G.
  injection G as A B C F _. unfold bare. cbn. congruence.
Qed.

Lemma read_header e x q z c : server_says reader e x = SRead q z c ->
  HFIngress.compatible q -> exists d, header x q d.
Proof.
  intros E C. apply read_req, (Req_mono _ _ (profile_le_lenient_req reader eq_refl)) in E.
  apply (common _ _ _ _ _ C) in E. eapply head_input. exact E.
Qed.
Lemma earlier_header x y q d rl fs d' : header (x ++ y) q d ->
  Head lenient_req x rl fs d' -> header x q d'.
Proof.
  intros [H A] G.
  destruct (head_cut _ _ _ _ _ G) as (u & -> & _ & U).
  rewrite <- app_assoc in H.
  destruct (head_one _ _ _ _ _ _ _ _ (U (d' ++ y)) H) as (_ & _ & <-).
  destruct (head_cut _ _ _ _ _ H) as (v & E & _ & V).
  rewrite app_assoc, app_assoc in E. apply app_inv_tail, app_inv_tail in E. subst v.
  split; [apply V|exact A].
Qed.

(** ** Nothing is owed where the program goes on reading *)

Definition reads x q := exists d, head_of x (line_of q) (req_fields q) d.
Lemma read_reads e x q z c : server_says reader e x = SRead q z c -> reads x q.
Proof. apply read_head. Qed.

Lemma header_preview x y q d : header x q d -> 1 <= snd (req_version q) ->
  reads (x ++ y) q -> preview x = Some (bare q).
Proof.
  intros (H & J & T & O & C & _) V (d' & K).
  destruct (head_found _ _ _ _ H) as (fs & G).
  pose proof (head_more _ y _ _ _ G) as M. unfold head_of in M,K. rewrite M in K.
  injection K as E1 _. subst fs. unfold preview, head_of in *. rewrite G.
  destruct (req_version q) as [j v] eqn:W. cbn [fst snd] in *. subst j.
  rewrite T,O,C. apply Nat.leb_le in V. rewrite V. unfold bare. now rewrite W.
Qed.

Lemma pull_silent x q : drive EOpen x None = Pull -> preview x = Some (bare q) ->
  expects_continue q = false.
Proof.
  unfold drive. destruct (server EOpen x) as [| |[a|] r w n]; try discriminate.
  - intros D P. unfold on_wait,early_reply in D. rewrite P in D.
    destruct (_ && _) in D; [discriminate|].
    change (expects_continue (bare q)) with (expects_continue q) in D.
    destruct (expects_continue q); [discriminate|reflexivity].
  - destruct (owes_100 a None); [discriminate|]. destruct n; discriminate.
Qed.

Lemma quiet_free x y q : drive EOpen x None = Pull -> reads (x ++ y) q -> ~ due x q.
Proof.
  intros D E (d & H & (X & V & _) & _).
  pose proof (pull_silent _ q D (header_preview _ _ _ _ H V E)) as F.
  change (expects_continue q = true) in X. congruence.
Qed.

(** Content that is there when the head is recognized. *)
Lemma whole_free x q e z c : server_says reader e x = SRead q z c ->
  connect_payload q = false -> owes_100 q None = false -> ~ due x q.
Proof.
  intros E K O (d & H & (X & V & I) & N).
  change (expects_continue q = true) in X. unfold owes_100 in O. apply Nat.leb_le in V.
  rewrite X,K,V,I in O. cbn [negb andb] in O. apply N.
  pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as R.
  destruct (req_part_whole _ _ _ _ R) as (u & f & G & _ & _ & _ & _ & W).
  destruct H as [H _]. destruct (head_one _ _ _ _ _ _ _ _ G H) as (_ & _ & <-).
  exists (req_body q). split; [intros Z; rewrite Z in O; discriminate|].
  unfold req_kind in W. destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M; [|exact W].
  cbn in W. rewrite W in O. discriminate.
Qed.

Lemma connect_body x q z c : Req lenient_req x q z c -> req_method q = s_CONNECT -> req_body q = [].
Proof.
  intros R M. destruct (req_part_whole _ _ _ _ R) as (u & f & _ & _ & _ & _ & _ & W).
  unfold req_kind in W. rewrite M in W. exact W.
Qed.

(** ** Finding the fragment that completed the head *)

Lemma first_head q : forall ps b, (exists d, header (b ++ concat ps) q d) ->
  exists pre post, ps = pre ++ post /\ recognition q b pre (b ++ concat pre).
Proof.
  induction ps as [|p ps IH]; intros b (d & H).
  - exists [],[]. split; [reflexivity|]. cbn [concat] in *. rewrite app_nil_r in *. econstructor. exact H.
  - assert (D : (exists d, header b q d) \/ forall d, ~ header b q d).
    { destruct (head_loop lenient_req (S (length b)) b) as [[rl fs] d'| | |] eqn:G.
      - left. exists d'. eapply earlier_header; [exact H|]. eapply head_loop_sound. exact G.
      - right. intros d' [K _]. destruct (head_found _ _ _ _ K) as (? & F). unfold head_of in F. congruence.
      - right. intros d' [K _]. destruct (head_found _ _ _ _ K) as (? & F). unfold head_of in F. congruence.
      - right. intros d' [K _]. destruct (head_found _ _ _ _ K) as (? & F). unfold head_of in F. congruence. }
    destruct D as [(d' & K)|N].
    + exists [],(p::ps). split; [reflexivity|]. cbn. rewrite app_nil_r. econstructor. exact K.
    + cbn [concat] in H. rewrite app_assoc in H.
      destruct (IH (b ++ p) (ex_intro _ d H)) as (pre & post & -> & R).
      exists (p::pre),post. split; [reflexivity|]. cbn [concat]. rewrite app_assoc.
      constructor; assumption.
Qed.

Lemma recognition_header q a parts x : recognition q a parts x -> exists d, header x q d.
Proof. induction 1; eauto. Qed.
Lemma split_more b pre y (post : list bytes) qs : b ++ concat (pre ++ y :: post) ++ qs =
  (b ++ concat pre) ++ concat (y :: post) ++ qs.
Proof. now rewrite concat_app, <- !app_assoc. Qed.

(** ** The ticks of one exchange, newest first *)

Fixpoint arriving (post : list bytes) (h : list tick) :=
  match post with [] => h | y :: r => arriving r (Receive y :: AwaitContent :: h) end.

Lemma arriving_input post : forall x h, HFIngressExpect.input x (arriving post h) =
  HFIngressExpect.input x h ++ concat post.
Proof.
  induction post as [|y r IH]; intros x h; cbn [arriving concat]; [now rewrite app_nil_r|].
  rewrite IH. cbn [HFIngressExpect.input]. now rewrite app_assoc.
Qed.
Lemma arriving_in post e : forall h, In e (arriving post h) ->
  In e h \/ e = AwaitContent \/ exists y, e = Receive y.
Proof.
  induction post as [|y r IH]; intros h; cbn [arriving]; [auto|].
  intros I. destruct (IH _ I) as [[<-|[<-|J]]|J]; eauto.
Qed.
Lemma arriving_keeps post e : forall h, In e h -> In e (arriving post h).
Proof. induction post; intros h I; cbn; [exact I|]. apply IHpost. now right; right. Qed.

Section Ticks.
Variable by_head : request -> resp -> Prop.
Variables (x : bytes) (q : request).
Local Abbreviation story := (history Should None false by_head x q).
Local Abbreviation settledness := (paid None x q).

Lemma paid_more e h : settledness h -> settledness (e :: h).
Proof.
  intros [(r & i & n & A)|D]; [left; exists r,i,n; now right|]. right. intros X.
  destruct (D X) as [L|(u & v & L)]; [left; now right|right; exists u,v; now right].
Qed.
Lemma arriving_story post : forall h, story h -> ~ In Interrupted h ->
  (post <> [] -> settledness h) -> story (arriving post h).
Proof.
  induction post as [|y r IH]; intros h S N P; cbn [arriving]; [exact S|].
  specialize (P ltac:(discriminate)).
  assert (S1 : story (AwaitContent :: h)) by (constructor; [exact S|split; [exact N|exact P]]).
  apply IH.
  - constructor; [exact S1|]. split; [intros [E|I]; [discriminate|auto]|now apply paid_more].
  - intros [E|[E|I]]; try discriminate; auto.
  - intros _. now do 2 apply paid_more.
Qed.
Lemma arriving_paid post : forall h, settledness h -> settledness (arriving post h).
Proof. induction post; intros h P; cbn; [exact P|]. apply IHpost. now do 2 apply paid_more. Qed.
End Ticks.

(** ** The exchange in hand *)

(** Every read that did not complete a request left nothing owed. With a
    100 sent, [ps] ends exactly where the head became complete. *)
Definition quiet b ps := forall pre y post, ps = pre ++ y :: post ->
  drive EOpen (b ++ concat pre) None = Pull.
Definition expecting x h := expects_continue h = true /\ 1 <= snd (req_version h) /\
  (req_method h <> s_CONNECT /\ HeadOf x h) /\ reads x h.
Definition pending b x (p : option request) ps qs :=
  quiet b ps /\ x = b ++ concat ps ++ concat qs /\
  match p with
  | None => qs = []
  | Some h => expecting (b ++ concat ps) h
  end.

Definition plan (cl : bool) := if cl then Close else ReadRest.
Definition sent (p : option request) := match p with Some _ => [Local100] | None => [] end.
Definition told p := match p : option request with Some _ => rser interim100 | None => [] end.

Definition identity (fs : list field) (x y : bytes) := content_ok fs = true /\ y = x.
Definition refuses q := policy q <> None.
Definition treat q := match policy q with None => Accepted (req_body q) | Some _ => Declined end.
Definition last_words (a : exchange) r := exists i n h, ticks a = SendFinal r i n :: h.
Definition remains (_ : nat) (a : exchange) :=
  exists r, last_words a r /\ says_close (rfields r) = false.
(** What the head alone decides: a CONNECT with content is refused, an
    upload to [/early] is too large. *)
Definition on_head q r := exists f,
  (connect_payload q = true /\ exists p u, policy q = Some p /\
     reply q true = (problem_reply (req_method q) true p,u,CClose) /\
     r = to_resp (RefRender.message f (problem_reply (req_method q) true p))) \/
  (early_upload q = true /\ r = to_resp (RefRender.message f early413)).

Definition ref_complete := complete identity refuses (fun _ => False) no_limits Should None false on_head.
Definition ref_session := session identity remains refuses (fun _ => False) no_limits Should None false on_head.
Local Abbreviation asked := HFIngressTransaction.message.
Local Abbreviation story := (history Should None false on_head).

Lemma treat_ok q : HFIngress.compatible q -> (req_method q = s_CONNECT -> req_body q = []) ->
  eligible identity refuses q (treat q).
Proof.
  intros C B. unfold treat. destruct (policy q) eqn:P; cbn [eligible].
  - unfold refuses. congruence.
  - split; [|exact B]. split; [|reflexivity]. revert P. unfold policy.
    destruct (destination q); try discriminate.
    repeat match goal with |- context [if ?b then Some _ else _] => destruct b eqn:?; try discriminate end.
    intros _. now apply negb_false_iff.
Qed.

Lemma same_head x y q h : reads x h -> reads (x ++ y) q -> bare q = bare h.
Proof.
  intros (d & G) (d' & J). pose proof (head_more _ y _ _ _ G) as M.
  unfold head_of in M,J. rewrite M in J. injection J as J1 J2 J3 J4 _. unfold bare. congruence.
Qed.
Lemma pending_reads b x ps qs p : pending b x p ps qs -> forall q h, p = Some h -> reads x q -> bare q = bare h.
Proof.
  intros (_ & X & P) q h -> R. destruct P as (_ & _ & _ & G). rewrite X, app_assoc in R.
  exact (same_head _ _ _ _ G R).
Qed.

Lemma recognized b ps qs p x q d : pending b x p ps qs -> reads x q -> header x q d ->
  exists pre post, ps ++ qs = pre ++ post /\ recognition q b pre (b ++ concat pre) /\
    (p <> None -> post = qs) /\
    story (b ++ concat pre) q (arriving post (sent p)) /\
    ((p = None -> ~ due x q) -> paid None (b ++ concat pre) q (arriving post (sent p))).
Proof.
  intros (Q & X & P) E H. rewrite app_assoc in X. destruct p as [h|].
  - destruct P as (A & V & _ & G). rewrite X in E. pose proof (same_head _ _ _ _ G E) as B.
    destruct G as (d0 & G).
    assert (H0 : header (b ++ concat ps) q d0).
    { rewrite X in H. exact (earlier_header _ _ _ _ _ _ _ H (head_real _ _ _ _ G)). }
    destruct (first_head q ps b (ex_intro _ _ H0)) as (pre & post & F & R).
    assert (A' : expects_continue q = true) by (change (expects_continue (bare q) = true); now rewrite B).
    assert (V' : 1 <= snd (req_version q)) by (change (1 <= snd (req_version (bare q))); now rewrite B).
    destruct post as [|y post].
    + rewrite app_nil_r in F. subst pre. exists ps,qs. split; [reflexivity|]. split; [exact R|].
      split; [reflexivity|].
      assert (S : story (b ++ concat ps) q [Local100]).
      { constructor; [econstructor; exact H0|]. split; [tauto|]. split; [intros (? & ? & ? & [])|].
        split; [intros [[]|(? & ? & [])]|]. split; [|constructor].
        exists d0. split; [exact H0|]. split; [discriminate|]. constructor; [exact V'|discriminate]. }
      assert (Y : paid None (b ++ concat ps) q [Local100]) by (right; intros _; left; now left).
      split; [apply arriving_story; [exact S|intros [N|[]]; discriminate|auto]|intros _; now apply arriving_paid].
    + exfalso. destruct (recognition_header _ _ _ _ R) as (d1 & H1).
      rewrite F, <- app_assoc, split_more in E.
      pose proof (pull_silent _ _ (Q _ _ _ F) (header_preview _ _ _ _ H1 V' E)). congruence.
  - subst qs. cbn [concat] in X. rewrite app_nil_r in X |- *.
    destruct (first_head q ps b) as (pre & post & F & R); [rewrite <- X; eauto|].
    exists pre,post. split; [exact F|]. split; [exact R|]. split; [congruence|].
    destruct (recognition_header _ _ _ _ R) as (d1 & H1).
    assert (N : post <> [] -> paid None (b ++ concat pre) q []).
    { destruct post as [|y post]; [congruence|]. intros _. right. intros U. exfalso. revert U.
      rewrite X, F in E. rewrite <- (app_nil_r (concat (pre ++ _))), split_more in E.
      exact (quiet_free _ _ _ (Q _ _ _ F) E). }
    split; [apply arriving_story; [econstructor; exact H1|tauto|exact N]|].
    intros K. apply arriving_paid. destruct post as [|y post]; [|apply N; discriminate].
    rewrite app_nil_r in F. subst pre. rewrite <- X. right. intros U. destruct (K eq_refl U).
Qed.

Lemma reply_range q cl r u : reply q cl = (r,u,keep cl) ->
  200 <= rsp_status r < 600 /\ (req_method q = s_CONNECT -> 300 <= rsp_status r).
Proof.
  unfold reply. destruct (policy q) as [f|].
  - cbv zeta. intros E. injection E; intros; subst. cbn [problem_reply rsp_status]. destruct f; cbn [code]; lia.
  - destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M; [destruct cl; discriminate|].
    assert (N : req_method q <> s_CONNECT) by (intros E; apply bytes_eqb_eq in E; congruence).
    destruct (can_upgrade q); [destruct cl; discriminate|].
    destruct (bytes_eqb (req_method q) s_HEAD); [|destruct (_ && _)]; unfold plain; cbv zeta; intros E; injection E; intros; subst; cbn [empty_ok chunk_message echo rsp_status];
      split; [lia|contradiction|lia|contradiction|lia|contradiction].
Qed.

(** A turn: one exchange with the octets the program wrote for it. *)
Definition turn f p (a : exchange) w := exists r u cl post,
  reply (asked a) cl = (r,u,keep cl) /\ says_close (rsp_fields r) = cl /\ cl = must_close a /\
  ticks a = SendFinal (to_resp (RefRender.message f r)) (plan cl) (Some (plan cl)) ::
    Processed :: arriving post (sent p) /\
  treatment a = treat (asked a) /\ w = told p ++ wire f r u.

Lemma sent_only p e : In e (sent p) -> e = Local100.
Proof. destruct p; [intros [<-|[]]; reflexivity|intros []]. Qed.

Theorem served b x p ps qs q z e c f r u : pending b x p ps qs ->
  server_says reader e x = SRead q z c -> connect_payload q = false -> owes_100 q p = false ->
  reply q c = (r,u,keep c) ->
  exists a, ref_complete b a /\ turn f p a (told p ++ wire f r u) /\ asked a = q /\
    remainder a = z /\ must_close a = c /\ b ++ arrived a = x.
Proof.
  intros P E K O A. pose proof (proj1 (payload_compatible q) K) as C.
  destruct (read_header _ _ _ _ _ E C) as (d & H).
  destruct (recognized _ _ _ _ _ _ _ P (read_reads _ _ _ _ _ E) H) as (pre & post & F & R & _ & S & Y).
  specialize (Y ltac:(intros ->; exact (whole_free _ _ _ _ _ E K O))).
  pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Q.
  destruct (reply_range _ _ _ _ A) as [B1 B2].
  assert (L : says_close (rsp_fields r) = c).
  { destruct (reply_good _ _ _ _ _ A) as [_ [[_ L]|[L _]]]; [exact L|destruct c; discriminate]. }
  set (x0 := b ++ concat pre) in *. set (h := arriving post (sent p)) in *.
  assert (X : HFIngressExpect.input x0 h = x).
  { unfold h. rewrite arriving_input. replace (HFIngressExpect.input x0 (sent p)) with x0 by (destruct p; reflexivity).
    destruct P as (_ & -> & _). unfold x0. rewrite <- app_assoc, <- !concat_app. now rewrite F. }
  assert (I : forall t, In t h -> t = Local100 \/ t = AwaitContent \/ exists y, t = Receive y).
  { intros t T. destruct (arriving_in _ _ _ T) as [J|J]; [left; now apply (sent_only p)|auto]. }
  assert (NI : ~ In Interrupted h) by (intros T; destruct (I _ T) as [J|[J|[? J]]]; discriminate).
  assert (NP : ~ In Processed h) by (intros T; destruct (I _ T) as [J|[J|[? J]]]; discriminate).
  assert (NA : ~ answered h) by (intros (? & ? & ? & T); destruct (I _ T) as [J|[J|[? J]]]; discriminate).
  assert (U : full x q) by (exists z, c; now apply (common _ _ _ _ _ C)).
  set (fin := SendFinal (to_resp (RefRender.message f r)) (plan c) (Some (plan c))).
  assert (S1 : story x0 q (Processed :: h)).
  { constructor; [exact S|]. split; [exact NI|]. split; [exact Y|]. split; [exact NP|]. now rewrite X. }
  assert (S2 : story x0 q (fin :: Processed :: h)).
  { constructor; [exact S1|]. split; [intros [T|T]; [discriminate|auto]|].
    split; [intros (? & ? & ? & [T|T]); [discriminate|apply NA; do 3 eexists; exact T]|].
    cbn [to_resp status]. rewrite same_status. split; [exact B1|]. split; [exact B2|].
    split; [left; now apply paid_more|]. intros _ _. reflexivity. }
  exists (HFIngressTransaction.Exchange pre x0 (fin :: Processed :: h) q (treat q) z c).
  split; [|split].
  - repeat split; cbn [before_head recognized_at ticks HFIngressTransaction.message treatment remainder must_close].
    + exact R.
    + exact S2.
    + right. split; [now do 2 apply paid_more|]. intros _ _. do 3 eexists. now left.
    + right; now left.
    + intros [T|[T|T]]; try discriminate; auto.
    + do 3 eexists. now left.
    + change (lines_checked lenient_req (fun _ => False) no_limits Should EOpen (HFIngressExpect.input x0 h) (SRead q z c)).
      rewrite X. apply read_checked_lines; [exact (read_open _ _ _ _ _ E)|exact C].
    + apply treat_ok; [exact C|]. intros M. exact (connect_body _ _ _ _ Q M).
  - exists r,u,c,post. repeat split; auto.
  - repeat split; cbn [remainder must_close]; auto. unfold arrived. cbn [before_head ticks later].
    rewrite app_assoc. fold x0. now rewrite <- collected.
Qed.

Lemma waits_open e x : server_says reader e x = SWait -> server_says reader EOpen x = SWait.
Proof.
  unfold server_says. destruct (spec reader x); try discriminate. reflexivity.
Qed.

(** ** What the program does next *)

Inductive does f e x p : bytes -> cont -> Prop :=
| Do_continue q : p = None -> expecting x q -> does f e x p (rser interim100) (Again x (Some q))
| Do_early q : p = None -> server_says reader e x = SWait -> preview x = Some q -> early_upload q = true ->
    does f e x p (wire f early413 (rser early413)) Last
| Do_answer q z c r u : server_says reader e x = SRead q z c -> owes_100 q p = false ->
    let cl := connection_close q c in reply q cl = (r,u,keep cl) ->
    does f e x p (wire f r u) (if cl then Last else Again z None)
| Do_switch q z c r u : p = None -> server_says reader e x = SRead q z c -> owes_100 q p = false ->
    reply q (connection_close q c) = (r,u,CTunnel) -> does f e x p (wire f r u) (Handoff z)
| Do_refuse st : server_says reader e x = SRefuse (Some st) ->
    does f e x p (wire f (bare_answer st) (rser (bare_answer st))) Last.

Lemma hundred_same f : wire f interim100 (rser interim100) = rser interim100.
Proof. exact (proj2 (same_information f interim100 (rser interim100) ltac:(cbn [interim100 rsp_status]; lia))). Qed.

Theorem push_does f e x p w n : drive_with f e x p = Output w n -> does f e x p w n.
Proof.
  unfold drive_with, server.
  destruct (server_says reader e x) as [q z c|[st|]| |] eqn:E; try discriminate.
  - unfold dispatch. destruct (reply q (connection_close q c)) as [[r u] k] eqn:D.
    destruct (owes_100 q p) eqn:O.
    + destruct p; [discriminate|]. unfold hundred_with. rewrite hundred_same. intros [= <- <-].
      unfold owes_100 in O. rewrite !andb_true_iff in O. destruct O as [[[[X N] V] I] _].
      apply Do_continue; [reflexivity|]. split; [exact X|]. split; [now apply Nat.leb_le|].
      split; [split|exact (read_head _ _ _ _ _ E)].
      * intros M. apply negb_true_iff in N. rewrite (connect_indicates _ M N) in I. discriminate.
      * pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Q. inversion Q; subst. eexists. repeat split; eassumption.
    + destruct (reply_good _ _ _ _ _ D) as [_ [[-> _]|[-> _]]].
      * pose proof (Do_answer f e x p q z c r u E O D) as X. cbv zeta in X.
        destruct (connection_close q c); intros [= <- <-]; exact X.
      * destruct p; [discriminate|]. intros [= <- <-]. eapply Do_switch; eauto.
  - intros [= <- <-]. now apply Do_refuse.
  - unfold wait_with. destruct p; [discriminate|]. destruct (preview x) as [q|] eqn:P; [|discriminate].
    destruct (early_reply x) as [[r cl]|] eqn:A; [|discriminate].
    unfold early_reply in A. rewrite P in A. destruct (_ && _) eqn:U.
    + injection A as <- <-. intros [= <- <-]. eapply Do_early; eauto.
    + destruct (expects_continue q) eqn:X; [|discriminate]. injection A as <- <-.
      rewrite hundred_same. intros [= <- <-]. apply Do_continue; [reflexivity|].
      split; [exact X|]. split; [exact (proj2 (preview_sound _ _ P))|].
      destruct (preview_head _ _ P) as (d & H & _). split; [split; [|exact (proj1 (preview_sound _ _ P))]|exists d; exact H].
      destruct (waiting_header_of _ _ _ _ (waits_open _ _ E) H) as (q' & L & _ & _ & M). injection L as L _ _. congruence.
Qed.

(** ** Runs of the loop *)

Inductive event := Got (y : bytes) | Eof (e : ending) | Put (w : bytes).
Definition got evs := concat (map (fun ev => match ev with Got y => y | _ => [] end) evs).
Definition put evs := concat (map (fun ev => match ev with Put w => w | _ => [] end) evs).
Lemma got_app a b : got (a ++ b) = got a ++ got b.
Proof. unfold got. now rewrite map_app, concat_app. Qed.
Lemma put_app a b : put (a ++ b) = put a ++ put b.
Proof. unfold put. now rewrite map_app, concat_app. Qed.
Lemma got_one ev : got [ev] = match ev with Got y => y | _ => [] end.
Proof. destruct ev; apply app_nil_r. Qed.
Lemma put_one ev : put [ev] = match ev with Put w => w | _ => [] end.
Proof. destruct ev; apply app_nil_r. Qed.

Section Loop.
(** The renderers in use, such as those that add the time of one reading
    of the clock. *)
Variable R : renderer -> Prop.

Inductive Run : list event -> ending -> bytes -> option request -> Prop :=
| Go : Run [] EOpen [] None
| Go_read evs x p y : Run evs EOpen x p -> drive EOpen x p = Pull -> Run (evs ++ [Got y]) EOpen (x ++ y) p
| Go_end evs x p e : Run evs EOpen x p -> drive EOpen x p = Pull -> e <> EOpen -> Run (evs ++ [Eof e]) e x p
| Go_put f evs e x p w z h : R f -> Run evs e x p -> drive_with f e x p = Output w (Again z h) ->
    Run (evs ++ [Put w]) e z h.

Theorem run_running evs e x p : Run evs e x p -> Running (got evs) e x (put evs) p.
Proof.
  induction 1 as [|evs x p y _ IH D|evs x p e _ IH D _|f evs e x p w z h _ _ IH D];
    rewrite ?got_app, ?put_app, ?got_one, ?put_one, ?app_nil_r; try (constructor; assumption).
  eapply FlushWith; eassumption.
Qed.

Definition Turn a w := exists f p, R f /\ turn f p a w.

Record traced evs x p xs ws t ps qs : Prop := {
  tr_session : ref_session fresh xs t;
  tr_open : phase t = Open;
  tr_pending : pending (buffer t) x p ps qs;
  tr_got : got evs = HFIngressRun.input t ++ concat ps ++ concat qs;
  tr_turns : Forall2 Turn xs ws;
  tr_put : put evs = concat ws ++ told p;
  tr_on : Forall (fun a => ReqPersists false (asked a) /\ must_close a = false) xs;
  tr_log : Sequence false no_limits Should (HFIngressRun.input t) (map Took (map asked xs)) Reading (buffer t) }.

Lemma session_end s xs t a u : ref_session s xs t ->
  commits identity remains refuses (fun _ => False) no_limits Should None false on_head t a u ->
  ref_session s (xs ++ [a]) u.
Proof.
  intros S C. induction S as [s|s b t rest v B S IH]; cbn [app].
  - econstructor; [exact C|constructor].
  - econstructor; [exact B|exact (IH C)].
Qed.

Lemma quiet_more b ps y x : quiet b ps -> x = b ++ concat ps -> drive EOpen x None = Pull ->
  quiet b (ps ++ [y]).
Proof.
  intros Q -> D pre z post E. destruct (list_eq_dec (list_eq_dec Byte.byte_eq_dec) pre ps) as [->|N]; [exact D|].
  destruct (exists_last (l:=z::post) ltac:(discriminate)) as (l & a & L).
  rewrite L, app_assoc in E. apply app_inj_tail in E as [-> _].
  destruct l as [|z' l]; [rewrite app_nil_r in N; congruence|]. exact (Q pre z' l eq_refl).
Qed.
Lemma quiet_none b : quiet b [].
Proof. intros [|? ?] y post; discriminate. Qed.

(** Anything that the steps of the loop keep, given what is known of each,
    holds of the very requests of [traced]. *)
Section Along.
Variable J : list event -> ending -> bytes -> option request -> list exchange -> Prop.
Hypothesis J_go : J [] EOpen [] None [].
Hypothesis J_read : forall evs x p y l, J evs EOpen x p l -> drive EOpen x p = Pull -> J (evs ++ [Got y]) EOpen (x ++ y) p l.
Hypothesis J_end : forall evs x p e l, J evs EOpen x p l -> e <> EOpen -> J (evs ++ [Eof e]) e x p l.
Hypothesis J_continue : forall evs e x q l, J evs e x None l -> expecting x q -> J (evs ++ [Put (rser interim100)]) e x (Some q) l.
Hypothesis J_answer : forall f evs e x p q z c r u l, R f -> J evs e x p l -> server_says reader e x = SRead q z c ->
  connection_close q c = false -> reply q false = (r,u,keep false) ->
  forall a, asked a = q -> last_words a (to_resp (RefRender.message f r)) -> J (evs ++ [Put (wire f r u)]) e z None (l ++ [a]).

Theorem run_traced_with evs e x p : Run evs e x p -> exists xs ws t ps qs, traced evs x p xs ws t ps qs /\ J evs e x p xs.
Proof.
  induction 1 as [|evs x p y _ (xs & ws & t & ps & qs & T & Jx) D|evs x p e _ (xs & ws & t & ps & qs & T & Jx) D Ne|
      f evs e x p w z h Rf _ (xs & ws & t & ps & qs & T & Jx) D].
  - exists [],[],fresh,[],[]. split; [|exact J_go]. split; try reflexivity; try constructor.
    + apply quiet_none.
    + split; reflexivity.
  - destruct T as [S O (Q & X & P) G F W Pe L]. destruct p as [h|].
    + exists xs,ws,t,ps,(qs ++ [y]). split; [|now apply J_read]. split; auto.
      * split; [exact Q|]. split; [|exact P]. rewrite concat_app. cbn [concat]. rewrite app_nil_r, X. now rewrite !app_assoc.
      * rewrite got_app, G, concat_app, got_one. cbn [concat]. now rewrite app_nil_r, !app_assoc.
      * rewrite put_app, W, put_one. now rewrite app_nil_r.
    + subst qs. cbn [concat] in X. rewrite app_nil_r in X.
      exists xs,ws,t,(ps ++ [y]),[]. split; [|now apply J_read]. split; auto.
      * split; [eapply quiet_more; eassumption|]. split; [|reflexivity].
        rewrite concat_app. cbn [concat]. rewrite !app_nil_r, X. now rewrite !app_assoc.
      * rewrite got_app, G, concat_app, got_one. cbn [concat]. now rewrite !app_nil_r, !app_assoc.
      * rewrite put_app, W, put_one. now rewrite app_nil_r.
  - destruct T as [S O P G F W Pe Lg]. exists xs,ws,t,ps,qs. split; [|now apply J_end]. split; auto.
    + rewrite got_app, G, got_one. now rewrite app_nil_r.
    + rewrite put_app, W, put_one. now rewrite app_nil_r.
  - destruct T as [S O P G F W Pe Lg]. pose proof (push_does _ _ _ _ _ _ D) as A.
    remember (Again z h) as n eqn:N. destruct A as [q -> X| |q z' c r u E Ow cl A| |]; try discriminate.
    + injection N as <- <-. destruct P as (Q & Y & ->). cbn [concat] in Y. rewrite app_nil_r in Y.
      exists xs,ws,t,ps,[]. split; [|now apply J_continue]. split; auto.
      * split; [exact Q|]. cbn [concat]. rewrite app_nil_r. split; [exact Y|]. now rewrite <- Y.
      * rewrite got_app, G, got_one. now rewrite app_nil_r.
      * rewrite put_app, W, put_one. cbn [told]. now rewrite !app_nil_r.
    + destruct cl eqn:Cl; [discriminate|]. injection N as <- <-. subst cl.
      unfold connection_close in Cl. apply orb_false_iff in Cl as [K ->].
      change (reply q false = (r,u,keep false)) in A.
      destruct (served _ _ _ _ _ _ _ _ _ f _ _ P E K Ow A) as (a & C & U & M & Re & Mc & Ar).
      set (t' := advance t a Open).
      exists (xs ++ [a]),(ws ++ [told p ++ wire f r u]),t',[],[]. split; [|eapply J_answer; eauto; [unfold connection_close; now rewrite K|]; destruct U as (r1 & u1 & cl1 & post & A1 & _ & C1 & Tk & _);
        rewrite C1, Mc, M in A1; rewrite A in A1; injection A1 as <- <-; do 3 eexists; exact Tk]. split.
      * eapply session_end; [exact S|]. apply commit; [exact O|exact C|]. right. split; [reflexivity|].
        split; [rewrite M, Mc; split; [reflexivity|]|].
        -- exact (kept_req _ _ _ (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E))).
        -- destruct U as (r1 & u1 & cl1 & post & _ & L & C1 & Tk & _). exists (to_resp (RefRender.message f r1)).
           split; [do 3 eexists; exact Tk|]. cbn [to_resp rfields]. rewrite same_close. congruence.
      * reflexivity.
      * split; [apply quiet_none|]. split; [cbn; now rewrite app_nil_r|reflexivity].
      * rewrite got_app, G, got_one. cbn [concat]. rewrite !app_nil_r.
        destruct P as (_ & X & _). rewrite <- Ar in X. apply app_inv_head in X.
        change (HFIngressRun.input t') with (HFIngressRun.input t ++ arrived a). now rewrite X.
      * apply Forall2_app; [exact F|]. constructor; [|constructor]. exists f,p. auto.
      * rewrite put_app, W, concat_app, put_one. cbn [concat told]. now rewrite !app_nil_r, !app_assoc.
      * apply Forall_app. split; [exact Pe|]. constructor; [|constructor]. rewrite M. split; [|exact Mc].
        exact (kept_req _ _ _ (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E))).
      * change (HFIngressRun.input t') with (HFIngressRun.input t ++ arrived a). rewrite !map_app.
        pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Rq.
        eapply (sequence_step _ _ _ _ _ _ _ (Some (Took (asked a))));
          [exact (sequence_more _ _ _ _ _ _ _ (arrived a) Lg)|].
        rewrite Ar, M. cbn [t' advance buffer]. rewrite Re. apply R1_take with (c:=false); [exact Rq|].
        right. split; [reflexivity|]. split; [reflexivity|exact (kept_req _ _ _ Rq)].
Qed.
End Along.
Theorem run_traced evs e x p : Run evs e x p -> exists xs ws t ps qs, traced evs x p xs ws t ps qs.
Proof.
  intros H. destruct (run_traced_with (fun _ _ _ _ _ => True) I ltac:(auto) ltac:(auto) ltac:(auto) ltac:(auto) _ _ _ _ H) as (xs & ws & t & ps & qs & T & _). eauto 6.
Qed.
End Loop.
