(** * RT-II: the HTTP/2 hop under a right gateway

    [Trio jobs S wc ws P Q] is [RefH2Duo.Duo] for a server that is not a
    program: the client is REF's, what it hears are the answers that stand
    in the table [S], and that table is filled by the gateway in any order
    and at any time.  All that is asked of an answer in it is that it can
    be sent in reply to the client's request ([Fit]).

    The client's part follows [RefH2Duo] step by step; that part of the
    proof there never looks at how the server came to its answer.  What
    the gateway says and hears is what [RTSys.step] lets it say and hear.

    [exec_way]: every execution of a right gateway is in this relation, so
    neither side of the HTTP/2 connection ever finds a fault with the
    other. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import RefServer HFClientConn HFServerConn HFConn RTObs RTGen.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Notes RefH2Way RefH2Duo RefH2Rest RefH2Pair RTSys RTProxy.
From FvHttp Require HFH2ControlSync HFH2DebtHistory HFHpack HFH2Compression RefH2 SenderRules RefEntries HFH2Envelope XOneView HFSeq RSer XRun RefH2App RTConv.
Import ListNotations String.StringSyntax.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation length := List.length.
Local Abbreviation mth := (HFUri.B ":method").

Definition table := nat -> option (list field * bytes).
Record Trio jobs (S : table) wc ws P Q : Prop := {
  tr_jobs : jobs_fine jobs;
  tr_client : well Client jobs wc;
  tr_plain_c : Plain wc; tr_plain_s : Plain ws;
  tr_up : Way Client wc ws P Q; tr_down : Way Server ws wc Q P;
  tr_order : orderly jobs (half Local (w_seen wc));
  tr_ask : forall i j, In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) (request_of Client i (w_seen wc));
  tr_fit : forall i j fs b m, S i = Some (fs,b) -> In (i,j) (asks jobs) -> field_values mth (ask_fields j) = [m] -> Fit m fs b;
  tr_reply : forall i, reply_of Server i (w_seen ws) <> [] -> exists j fs b, In (i,j) (asks jobs) /\ S i = Some (fs,b) /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\
    Script fs b (reply_of Server i (w_seen ws));
  tr_bye_s : forall l n, ~ In (Bye l n) Q;
  tr_open : received (w_snap wc) = None }.

(** ** The client *)
Lemma fit_skim m fs b f l : Fit m fs b -> skim (Head f fs :: l) = Head f fs :: l.
Proof. intros (r & -> & _ & F & _). destruct (ft_status _ _ F) as [V1 V2]. destruct (ft_code _ _ F) as [V3 _]. apply (skim_final _ _ _ _ V1). now rewrite V2. Qed.
Lemma fit_replied m fs b es : Fit m fs b -> full fs b es -> skim es = es /\ replied m es = true.
Proof.
  intros F0 F. split; [destruct F as [[_ ->]|(cs & d & -> & _)]; eapply fit_skim; exact F0|]. destruct F0 as (r & -> & -> & Ft & Tn & _).
  assert (N : no_body m (rsp_status r) = false \/ rsp_body r = []).
  { destruct (no_body m (rsp_status r)) eqn:NB; [|now left]. right. exact (ft_none _ _ Ft NB). }
  destruct F as [[A ->]|(cs & d & -> & A & _)].
  - apply (answered m _ [] [] Ft Tn A); auto.
  - apply (answered m _ cs d Ft Tn A); auto.
Qed.

Lemma asked_job jobs S wc ws P Q i j : Trio jobs S wc ws P Q -> In (i,j) (asks jobs) -> job_ok j = true /\ stream i /\ owner i = Client.
Proof.
  intros D I. destruct (numbered_in _ _ _ _ I) as (Ij & I1 & I2 & I3). destruct (tr_jobs _ _ _ _ _ _ D) as [J L]. rewrite forallb_forall in J. split; [auto|]. split; [unfold stream; unfold job in *; lia|]. unfold owner, Nat.odd. now rewrite I3.
Qed.
Lemma answer_state jobs S wc ws P Q i : Trio jobs S wc ws P Q -> reply_of Server i (w_seen ws) <> [] -> exists j fs b, In (i,j) (asks jobs) /\ job_ok j = true /\
  full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\ request_of Server i (w_seen ws) = request_of Client i (w_seen wc) /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\
  S i = Some (fs,b) /\ Script fs b (reply_of Server i (w_seen ws)).
Proof.
  intros D N. destruct (tr_reply _ _ _ _ _ _ D _ N) as (j & fs & b & I & Sl & F & Sc). exists j,fs,b. split; [exact I|]. split.
  { pose proof (proj1 (tr_jobs _ _ _ _ _ _ D)) as J. rewrite forallb_forall in J. apply J. exact (proj1 (numbered_in _ _ _ _ I)). }
  destruct (behind _ _ _ _ _ i (tr_up _ _ _ _ _ _ D)) as (y & Y). pose proof (tr_ask _ _ _ _ _ _ D _ _ I) as K. unfold request_of in *. cbn [asking] in *. rewrite Y in K.
  pose proof (full_stops _ _ _ _ F K) as ->. rewrite app_nil_r in Y. rewrite Y. auto.
Qed.
Lemma reply_unit jobs S wc ws P Q i e l : Trio jobs S wc ws P Q -> half Local (w_seen ws) = half Remote (w_seen wc) ++ (i,e) :: l -> event_of e <> [] ->
  exists j fs b, In (i,j) (asks jobs) /\ job_ok j = true /\ full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\
    S i = Some (fs,b) /\ Script fs b (reply_of Client i (w_seen wc) ++ event_of e ++ project i l) /\ (ended (reply_of Client i (w_seen wc)) = false -> view (streams_of wc) i = HalfLocal).
Proof.
  intros D X N. assert (R : reply_of Server i (w_seen ws) = reply_of Client i (w_seen wc) ++ event_of e ++ project i l) by (unfold reply_of; cbn [replying]; now rewrite X, project_next).
  destruct (answer_state _ _ _ _ _ _ i D) as (j & fs & b & I & J & F & _ & _ & Sl & Sc); [rewrite R; intros Y; apply app_eq_nil in Y as [_ Y]; apply app_eq_nil in Y as [Y _]; contradiction|].
  exists j,fs,b. split; [exact I|]. split; [exact J|]. split; [exact F|]. rewrite <- R. split; [exact Sl|]. split; [exact Sc|]. intros En. rewrite (pl_view _ (tr_plain_c _ _ _ _ _ _ D)).
  change (project i (half Local (w_seen wc))) with (request_of Client i (w_seen wc)). change (project i (half Remote (w_seen wc))) with (reply_of Client i (w_seen wc)).
  pose proof (full_ended _ _ _ F) as Er. unfold st_of. rewrite Er, En. destruct (request_of Client i (w_seen wc)); [discriminate|reflexivity].
Qed.
Theorem client_accepts jobs S wc ws y P Q : Trio jobs S wc ws P (y :: Q) -> exists wc', observe Client (judge Client) Remote (top_of (put Server y)) (load_of (put Server y)) wc = Some wc'.
Proof.
  intros D. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V. pose proof (next_unit _ _ _ _ _ _ V) as X. pose proof (wy_fine _ _ _ _ _ V) as F. inversion F as [|? ? Fx _]; subst.
  destruct (wy_free _ _ _ _ _ U) as [P1 P2]. pose proof (tr_plain_c _ _ _ _ _ _ D) as Pl.
  assert (Own : forall i, owned Client (w_snap wc) i = (Z.of_nat i <=? 2147483647)%Z) by (intros i; unfold owned; now rewrite (tr_open _ _ _ _ _ _ D)).
  assert (End : forall i j fs b u, job_ok j = true -> (forall m, field_values mth (ask_fields j) = [m] -> Fit m fs b) -> full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) ->
      full fs b (reply_of Client i (w_seen wc) ++ event_of u) ->
      RefH2Watch.sound Client i (w_seen wc ++ [Frame Remote i u]) = true /\ judged Client (judge Client) i (w_seen wc ++ [Frame Remote i u]) = true).
  { intros i j fs b u J Ft Rq Rp. destruct (job_facts _ J) as (m & M & _). destruct (fit_replied _ _ _ _ (Ft _ M) Rp) as [Sk Re].
    unfold RefH2Watch.sound, judged, answer_of, request_of, reply_of in *. cbn [asking replying] in *. rewrite !project_snoc, Nat.eqb_refl. cbn [same_way andb]. rewrite app_nil_r, Sk.
    rewrite (proj1 (full_says _ _ _ Rq)), M. cbn [only]. rewrite Re. unfold taken. rewrite (full_requested _ _ _ J M Rq). auto. }
  destruct y as [| |i n|i f pl|i f d|l n].
  1,2,3: exact (control_heard Server (judge Client) _ _ _ _ _ V U Pl I).
  - destruct X as (c & fs & e & Dc & X). destruct (reply_unit _ _ _ _ _ _ _ _ _ D X ltac:(discriminate)) as (j & fs1 & b1 & I & J & Rq & Sl & Sc & Vi). destruct (asked_job _ _ _ _ _ _ _ _ D I) as (_ & St & _).
    cbn [event_of Datatypes.app] in Sc. apply script_next in Sc as [(R0 & f' & [= <- ->] & A & B)|(_ & _ & f' & d & [=] & _)]. rewrite R0 in Vi. specialize (Vi eq_refl).
    destruct (job_facts _ J) as (m & M & _). destruct (tr_fit _ _ _ _ _ _ D _ _ _ _ _ Sl I M) as (r1 & -> & -> & Ft & _). destruct (ft_status _ _ Ft) as [V1 V2].
    eapply (top_taken Client (judge Client) wc i f pl c (section_of r1) (Headers f) (if f then HFH2Push.Closed else HalfLocal)); try assumption.
    + eapply started_heard; [exact V|discriminate].
    + rewrite Vi. discriminate.
    + assert (K : f = true -> RefH2Watch.sound Client i (w_seen wc ++ [Frame Remote i (Fields (HFH2Frames.Headers f) (section_of r1))]) = true /\ judged Client (judge Client) i (w_seen wc ++ [Frame Remote i (Fields (HFH2Frames.Headers f) (section_of r1))]) = true).
      { intros ->. apply (End i j _ _ _ J (fun m' => tr_fit _ _ _ _ _ _ D _ _ _ _ m' Sl I)); [exact Rq|]. rewrite R0. exact (proj2 (A eq_refl)). }
      constructor; try reflexivity.
      * rewrite Vi. destruct f; reflexivity.
      * rewrite Vi. discriminate.
      * intros T. assert (f = true) as Hf by (destruct f; [reflexivity|destruct T; discriminate]). split; [exact (proj1 (K Hf))|]. rewrite Own. destruct St. apply Z.leb_le. lia.
      * intros T. apply K. destruct f; [reflexivity|discriminate].
  - destruct X as (e & X). destruct (reply_unit _ _ _ _ _ _ _ _ _ D X ltac:(discriminate)) as (j & fs1 & b1 & I & J & Rq & Sl & Sc & Vi). destruct (asked_job _ _ _ _ _ _ _ _ D I) as (_ & St & _).
    cbn [event_of Datatypes.app] in Sc. apply script_next in Sc as [(_ & f' & [=] & _)|(R0 & Bg & f' & d' & [= <- <-] & A & B)]. specialize (Vi (begun_open _ _ _ Bg)).
    eapply (bulk_taken Client (judge Client) wc i f d (Data f) (if f then HFH2Push.Closed else HalfLocal)); try assumption.
    + eapply started_heard; [exact V|discriminate].
    + assert (K : f = true -> RefH2Watch.sound Client i (w_seen wc ++ [Frame Remote i (Payload f d (length d))]) = true /\ judged Client (judge Client) i (w_seen wc ++ [Frame Remote i (Payload f d (length d))]) = true).
      { intros ->. apply (End i j _ _ _ J (fun m' => tr_fit _ _ _ _ _ _ D _ _ _ _ m' Sl I)); [exact Rq|]. exact (proj2 (A eq_refl)). }
      constructor; try reflexivity.
      * rewrite Vi. destruct f; reflexivity.
      * rewrite Vi. discriminate.
      * intros T. assert (f = true) as Hf by (destruct f; [reflexivity|destruct T; discriminate]). split; [exact (proj1 (K Hf))|]. rewrite Own. destruct St. apply Z.leb_le. lia.
      * intros T. apply K. destruct f; [reflexivity|discriminate].
  - destruct (tr_bye_s _ _ _ _ _ _ D _ _ (or_introl eq_refl)).
Qed.
Theorem client_reads jobs S wc wc' ws y P Q : Trio jobs S wc ws P (y :: Q) -> w_due wc = [] -> observe Client (judge Client) Remote (top_of (put Server y)) (load_of (put Server y)) wc = Some wc' ->
  effect Client Remote y wc wc' /\ Trio jobs S wc' ws P Q.
Proof.
  intros D Du O. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V. pose proof (hear_effect Server _ _ _ _ _ _ _ V U O) as E. split; [exact E|].
  pose proof (wy_fine _ _ _ _ _ V) as F. destruct (grown _ _ _ _ _ E) as (ev & Gr & Gl). cbn [flip] in Gl.
  constructor; try exact (tr_jobs _ _ _ _ _ _ D); try exact (tr_plain_s _ _ _ _ _ _ D); try exact (tr_fit _ _ _ _ _ _ D); try exact (tr_reply _ _ _ _ _ _ D).
  - exact (heard_well _ _ _ _ _ _ _ (tr_client _ _ _ _ _ _ D) Du O).
  - apply (plain_step _ _ _ _ _ E (tr_plain_c _ _ _ _ _ _ D)). intros i f pl -> Vi. exfalso. destruct (next_unit _ _ _ _ _ _ V) as (c & fs & e & _ & X).
    destruct (reply_unit _ _ _ _ _ _ _ _ _ D X ltac:(discriminate)) as (j & ? & ? & _ & _ & Rq & _). rewrite (pl_view _ (tr_plain_c _ _ _ _ _ _ D)) in Vi. apply st_idle in Vi as [Vi _].
    change (request_of Client i (w_seen wc) = []) in Vi. rewrite Vi in Rq. destruct Rq as [[_ Rq]|(? & ? & Rq & _)]; discriminate.
  - now apply (a_hears Client _ _ _ _ _ _ U E).
  - exact (b_hears _ _ _ _ _ _ _ V E).
  - rewrite Gl. exact (tr_order _ _ _ _ _ _ D).
  - unfold request_of. cbn [asking]. rewrite Gl. exact (tr_ask _ _ _ _ _ _ D).
  - intros l n I. apply (tr_bye_s _ _ _ _ _ _ D l n). now right.
  - rewrite (ef_received _ _ _ _ _ E); [exact (tr_open _ _ _ _ _ _ D)|]. intros l n ->. exact (tr_bye_s _ _ _ _ _ _ D _ _ (or_introl eq_refl)).
Qed.
Lemma client_next jobs S wc wc' ws x P Q : Trio jobs S wc ws P Q -> spoken x -> fine x -> effect Client Local x wc wc' -> well Client jobs wc' ->
  orderly jobs (half Local (w_seen wc')) -> (forall i j, In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) (request_of Client i (w_seen wc'))) ->
  match x with Bulk i _ _ => view (streams_of wc) i <> Idle | _ => True end -> Trio jobs S wc' ws (P ++ [x]) Q.
Proof.
  intros D [NH NB] Fx E W Or As Nb. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V.
  constructor; try exact (tr_jobs _ _ _ _ _ _ D); try exact (tr_plain_s _ _ _ _ _ _ D); try exact (tr_fit _ _ _ _ _ _ D); try exact (tr_reply _ _ _ _ _ _ D); try exact (tr_bye_s _ _ _ _ _ _ D); auto.
  - apply (plain_step _ _ _ _ _ E (tr_plain_c _ _ _ _ _ _ D)). intros i f pl -> Vi k L Ow. pose proof (units _ _ _ _ _ E) as (fs & c & _ & X). cbn [half] in X.
    destruct (Or _ _ _ _ X) as [(j & I) Ord]. rewrite (pl_view _ (tr_plain_c _ _ _ _ _ _ D)) in Vi |- *. apply st_idle in Vi as [Vi _]. rewrite st_idle. intros [Z0 _].
    destruct (asked_job _ _ _ _ _ _ _ _ D I) as (_ & _ & Oi). destruct (numbered_in _ _ _ _ I) as (_ & I1 & _ & I3). rewrite Oi in Ow. unfold owner in Ow. destruct (Nat.odd k) eqn:Ok; [|discriminate]. unfold Nat.odd in Ok. apply negb_true_iff in Ok.
    destruct (asks_all jobs 1 i j k I) as (l & Il); [destruct k; [discriminate|lia]|exact L|exact Ok|]. now apply (proj1 (Ord Vi k l Il)) in L.
  - now apply (a_says Client _ _ _ _ _ _ U E Fx NH).
  - exact (b_says Server _ _ _ _ _ _ V (wy_due _ _ _ _ _ U) E NH).
  - now rewrite (ef_received _ _ _ _ _ E NB), (tr_open _ _ _ _ _ _ D).
Qed.
Lemma client_part jobs S wc ws P Q f : Trio jobs S wc ws P Q -> first_of (client_piece wc) (asks jobs) = Some f -> exists i j, In (i,j) (asks jobs) /\ job_ok j = true /\ stream i /\
  ((view (streams_of wc) i = Idle /\ request_of Client i (w_seen wc) = [] /\ (forall k l, In (k,l) (asks jobs) -> k < i -> view (streams_of wc) k <> Idle) /\ f = heading (w_out wc) (is_nil (content_of j)) i (ask_fields j)) \/
   (view (streams_of wc) i <> Idle /\ begun (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\ chunk wc i (skipn (length (body (request_of Client i (w_seen wc)))) (content_of j)) = Some f)).
Proof.
  intros D E. apply first_some in E as (a0 & [i j] & b0 & Sp & E & Before). assert (I : In (i,j) (asks jobs)) by (rewrite Sp; apply in_or_app; right; now left).
  pose proof (numbered_split _ _ _ _ _ _ Sp) as Ord. destruct (asked_job _ _ _ _ _ _ _ _ D I) as (J & St & _). exists i,j. split; [exact I|]. split; [exact J|]. split; [exact St|].
  pose proof (we_shape _ _ _ (tr_client _ _ _ _ _ _ D)) as Sh. cbn iota in Sh. pose proof (cs_part _ _ Sh i j I) as Pt. destruct j as [[[m a] p] b]. unfold client_piece in E. cbn [content_of snd] in *.
  assert (More : live_out (view (streams_of wc) i) -> (if disowned wc i then None else chunk wc i (skipn (length (body (request_of Client i (w_seen wc)))) b)) = Some f ->
    view (streams_of wc) i <> Idle /\ begun (ask_fields (m,a,p,b)) b (request_of Client i (w_seen wc)) /\ chunk wc i (skipn (length (body (request_of Client i (w_seen wc)))) b) = Some f).
  { intros L C. destruct (disowned wc i); [discriminate|]. split; [destruct L as [-> | ->]; discriminate|]. auto. }
  destruct (view (streams_of wc) i) eqn:Vi; try discriminate; try (right; apply More; [unfold live_out; tauto|exact E]).
  left. destruct (may_open wc) eqn:Mo; [|discriminate]. injection E as <-. split; [reflexivity|]. split; [exact (we_silent _ _ _ (tr_client _ _ _ _ _ _ D) i Local Vi)|]. split; [|reflexivity].
  intros k l Ik L X. specialize (Before _ (Ord _ _ Ik L)). unfold client_piece in Before. destruct l as [[[? ?] ?] ?]. rewrite X, Mo in Before. discriminate.
Qed.
Theorem client_speaks jobs S wc ws P Q f : Trio jobs S wc ws P Q -> next_out Client jobs wc = Some f -> exists x wc', f = put Client x /\ spoken x /\ fine x /\
  say_frames (length (octets_of f)) Client (judge Client) (octets_of f) wc = Some wc' /\ effect Client Local x wc wc' /\ Trio jobs S wc' ws (P ++ [x]) Q.
Proof.
  intros D N. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V. pose proof (tr_client _ _ _ _ _ _ D) as W.
  destruct (said_well Client jobs wc f (fun _ => tr_jobs _ _ _ _ _ _ D) W N) as (wc' & Say & W').
  assert (Go : forall x, f = put Client x -> spoken x -> fine x -> (effect Client Local x wc wc' -> orderly jobs (half Local (w_seen wc')) /\
     (forall i j, In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) (request_of Client i (w_seen wc'))) /\ match x with Bulk i _ _ => view (streams_of wc) i <> Idle | _ => True end) ->
     exists x wc', f = put Client x /\ spoken x /\ fine x /\ say_frames (length (octets_of f)) Client (judge Client) (octets_of f) wc = Some wc' /\ effect Client Local x wc wc' /\ Trio jobs S wc' ws (P ++ [x]) Q).
  { intros x -> Sp Fx K. pose proof (say_effect _ _ _ _ _ _ _ _ U V Fx (proj1 Sp) Say) as E. destruct (K E) as (K1 & K2 & K3). exists x,wc'. repeat (split; [solve [auto]|]). now apply (client_next jobs S wc). }
  unfold next_out in N. destruct (w_due wc) as [|y l] eqn:Du.
  - destruct (client_part _ _ _ _ _ _ _ D N) as (i & j & I & J & St & [(Vi & R0 & Bf & ->)|(Vi & Bg & C)]).
    + destruct (job_facts _ J) as (m & _ & _ & _ & Fb & _). destruct (block_fine Client (w_out wc) i (is_nil (content_of j)) _ St Fb) as (x & c & E1 & Ex & Fx & Dc).
      apply (Go x E1); [subst x; split; discriminate|exact Fx|]. subst x. intros E. pose proof (units _ _ _ _ _ E) as (fs & c' & Dc' & Un). cbn [ctx] in Dc'. rewrite Dc in Dc'. injection Dc' as <- <-.
      assert (Rq : forall k, request_of Client k (w_seen wc') = request_of Client k (w_seen wc) ++ if k =? i then [Head (is_nil (content_of j)) (ask_fields j)] else []) by (intros k; unfold request_of; cbn [asking]; now rewrite Un, project_app, project_one).
      split; [|split; [|exact Logic.I]].
      * rewrite Un. apply orderly_app; [exact (tr_order _ _ _ _ _ _ D)|eauto|]. intros _ k l Ik. pose proof (we_shape _ _ _ W) as Sh. cbn iota in Sh. split.
        -- intros L. exact (cs_said _ _ Sh _ _ Ik (Bf _ _ Ik L)).
        -- intros Nk. assert (Vk : view (streams_of wc) k <> Idle) by (rewrite (pl_view _ (tr_plain_c _ _ _ _ _ _ D)), st_idle; intros [X _]; contradiction).
           destruct (Nat.lt_trichotomy k i) as [L|[->|L]]; [exact L|contradiction|]. destruct (cs_order _ _ Sh _ _ _ _ I Ik L Vk Vi).
      * intros k l Ik. rewrite Rq. destruct (Nat.eqb_spec k i) as [->|Nk]; [|rewrite app_nil_r; exact (tr_ask _ _ _ _ _ _ D _ _ Ik)]. rewrite (numbered_one _ _ _ _ _ Ik I), R0. apply script_top.
    + destruct (chunk_is _ _ _ _ C) as (_ & Rm & Rl & Ef). destruct (script_chunk _ _ _ _ Bg Rm) as (Sc & Nd & Ln & _).
      apply (Go (Bulk _ _ _) Ef); [split; discriminate|split; [exact St|split; [lia|exact Nd]]|]. intros E. pose proof (units _ _ _ _ _ E) as Un. cbn [half] in Un.
      split; [|split; [|exact Vi]].
      * rewrite Un. apply orderly_app; [exact (tr_order _ _ _ _ _ _ D)|eauto|]. intros X. now apply begun_skip in Bg.
      * intros k l Ik. unfold request_of. cbn [asking]. rewrite Un, project_app, project_one. destruct (Nat.eqb_spec k i) as [->|Nk]; [|rewrite app_nil_r; exact (tr_ask _ _ _ _ _ _ D _ _ Ik)]. rewrite (numbered_one _ _ _ _ _ Ik I). exact Sc.
  - injection N as <-. destruct (due_says Client wc y l Du (wy_due _ _ _ _ _ U)) as (x & E1 & Fx & Kx). apply (Go x E1); [destruct Kx as [->|(i & n & ->)]; split; discriminate|exact Fx|].
    intros E. pose proof (due_same _ _ _ _ _ E Kx) as Sm. split; [rewrite Sm; exact (tr_order _ _ _ _ _ _ D)|]. split; [|destruct Kx as [->|(i & n & ->)]; exact Logic.I].
    unfold request_of. cbn [asking]. rewrite Sm. exact (tr_ask _ _ _ _ _ _ D).
Qed.
Theorem client_parts jobs S wc ws P Q : Trio jobs S wc ws P Q -> farewell Client 0 wc = put Client (Bye 0 0) /\
  say_frames (length (octets_of (farewell Client 0 wc))) Client (judge Client) (octets_of (farewell Client 0 wc)) wc = Some wc /\ Trio jobs S wc ws (P ++ [Bye 0 0]) Q.
Proof.
  intros D. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V. pose proof (tr_client _ _ _ _ _ _ D) as W.
  assert (L : last_seen Client (streams_of wc) = 0%Z).
  { unfold last_seen. replace (filter _ _) with (@nil nat); [reflexivity|]. symmetry. pose proof (cs_seen _ _ (we_shape _ _ _ W)) as Cs. induction (seen (streams_of wc)) as [|i l IH]; [reflexivity|]. cbn [filter].
    destruct (Cs i (or_introl eq_refl)) as (j & I). rewrite (proj2 (proj2 (asked_job _ _ _ _ _ _ _ _ D I))). cbn [same_end negb]. apply IH. intros k K. apply Cs. now right. }
  assert (E : farewell Client 0 wc = put Client (Bye 0 0)) by (unfold farewell; now rewrite L). split; [exact E|].
  destruct (farewell_said Client jobs wc 0 W ltac:(lia)) as (w' & Say & _). assert (Fb : fine (Bye 0 0)) by (cbn; lia).
  assert (S' := Say). rewrite E in S'. destruct (put_reads Client _ [] Fb) as (_ & _ & _ & R). rewrite R in S'. pose proof (bye_same _ _ _ _ _ _ S' (proj2 (wy_free _ _ _ _ _ U))) as ->.
  split; [exact Say|]. rewrite E in Say. pose proof (say_effect _ _ _ _ _ _ _ _ U V Fb ltac:(discriminate) Say) as Ef.
  destruct D. constructor; auto.
  - exact (a_says Client _ _ _ _ _ _ U Ef Fb ltac:(discriminate) Logic.I).
  - exact (b_says Server _ _ _ _ _ _ V (wy_due _ _ _ _ _ U) Ef ltac:(discriminate)).
Qed.
Theorem toll_client_speaks jobs S wc wc' ws x P Q : effect Client Local x wc wc' -> spoken x -> fine x -> Trio jobs S wc' ws (P ++ [x]) Q -> toll jobs wc' ws (P ++ [x]) Q < toll jobs wc ws P Q.
Proof.
  intros E [NH NB] Fx D. unfold toll. rewrite total_app. cbn [total fold_right]. pose proof (units _ _ _ _ _ E) as U. pose proof (ef_due _ _ _ _ _ E) as Du.
  assert (K : forall i e u, half Local (w_seen wc') = half Local (w_seen wc) ++ [(i,u)] -> event_of u = [e] -> (forall g d, e = Chunk g d -> d <> []) -> asks_left jobs wc' < asks_left jobs wc).
  { intros i e u H Ee N. apply (part_less (fun os i => request_of Client i os) ask_fields content_of jobs (w_seen wc) (w_seen wc') i e); [|intros k; unfold request_of; cbn [asking]; now rewrite H, project_app, project_one, Ee|exact (tr_ask _ _ _ _ _ _ D)|exact N].
    apply (cs_mine _ _ (we_shape _ _ _ (tr_client _ _ _ _ _ _ D)) i u). rewrite H. apply in_or_app. right. now left. }
  destruct x as [| |i n|i f pl|i f d|l n]; [now destruct NH| | | | |now destruct (NB l n)]; cbn [weight half] in *.
  - destruct Du as [k ->]. assert (asks_left jobs wc' = asks_left jobs wc) as -> by (unfold asks_left, request_of; cbn [asking]; now rewrite U). cbn [length]. lia.
  - rewrite Du. assert (asks_left jobs wc' = asks_left jobs wc) as -> by (unfold asks_left, request_of; cbn [asking]; now rewrite U). cbn [length]. lia.
  - destruct U as (fs & c & _ & U). specialize (K i _ _ U eq_refl ltac:(discriminate)). rewrite Du. lia.
  - specialize (K i _ _ U eq_refl ltac:(intros g d' [= _ <-]; apply Fx)). rewrite Du. lia.
Qed.
(** ** The gateway *)
Definition settled (g : gate) : table := fun i => option_map snd (slot g i).
Theorem gate_reads jobs S wc ws ws' x P Q : Trio jobs S wc ws (x :: P) Q -> observe Server any Remote (top_of (put Client x)) (load_of (put Client x)) ws = Some ws' -> Trio jobs S wc ws' P Q.
Proof.
  intros D O. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V. pose proof (hear_effect Client any _ _ _ _ _ _ U V O) as E.
  pose proof (wy_fine _ _ _ _ _ U) as F. pose proof (b_hears _ _ _ _ _ _ _ U E) as U'. destruct (grown _ _ _ _ _ E) as (ev & Gr & Gl). cbn [flip] in Gl.
  constructor; try exact U'; try (now apply (a_hears Server _ _ _ _ _ _ V E)); try exact (tr_jobs _ _ _ _ _ _ D); try exact (tr_client _ _ _ _ _ _ D); try exact (tr_plain_c _ _ _ _ _ _ D);
    try exact (tr_order _ _ _ _ _ _ D); try exact (tr_ask _ _ _ _ _ _ D); try exact (tr_fit _ _ _ _ _ _ D); try exact (tr_bye_s _ _ _ _ _ _ D); try exact (tr_open _ _ _ _ _ _ D).
  - apply (plain_step _ _ _ _ _ E (tr_plain_s _ _ _ _ _ _ D)). intros i f pl -> Vi k L Ow. destruct (next_unit _ _ _ _ _ _ U) as (c & fs & e & _ & X).
    destruct (tr_order _ _ _ _ _ _ D _ _ _ _ X) as [(j & I) Ord]. rewrite (pl_view _ (tr_plain_s _ _ _ _ _ _ D)) in Vi |- *. apply st_idle in Vi as [_ Vi]. rewrite st_idle. intros [_ Z0].
    destruct (asked_job _ _ _ _ _ _ _ _ D I) as (_ & _ & Oi). destruct (numbered_in _ _ _ _ I) as (_ & I1 & _ & I3). rewrite Oi in Ow. unfold owner in Ow. destruct (Nat.odd k) eqn:Ok; [|discriminate]. unfold Nat.odd in Ok. apply negb_true_iff in Ok.
    destruct (asks_all jobs 1 i j k I) as (l & Il); [destruct k; [discriminate|lia]|exact L|exact Ok|]. now apply (proj1 (Ord Vi k l Il)) in L.
  - intros i N. unfold reply_of, request_of in *. cbn [replying asking] in *. rewrite Gl in *. destruct (tr_reply _ _ _ _ _ _ D i N) as (j & fs & b & I & Sl & Fu & Sc). exists j,fs,b. split; [exact I|]. split; [exact Sl|]. split; [|exact Sc].
    unfold request_of in Fu. cbn [asking] in Fu. destruct (behind _ _ _ _ _ i U') as (y & Y). pose proof (tr_ask _ _ _ _ _ _ D _ _ I) as K. unfold request_of in K. cbn [asking] in K. rewrite Y, Gr, project_app, <- app_assoc in K.
    pose proof (full_stops _ _ _ _ Fu K) as Z0. apply app_eq_nil in Z0 as [Z0 _]. now rewrite Gr, project_app, Z0, app_nil_r.
Qed.

(** What the gateway has read on a stream is of the job of that stream. *)
Lemma asked_of jobs S wc ws P Q i : Trio jobs S wc ws P Q -> request_of Server i (w_seen ws) <> [] -> exists j, In (i,j) (asks jobs) /\ job_ok j = true /\ stream i /\ Script (ask_fields j) (content_of j) (request_of Server i (w_seen ws)).
Proof.
  intros D N. destruct (request_of Server i (w_seen ws)) as [|v z] eqn:Rq; [now destruct N|]. destruct (project_in _ _ _ _ Rq) as (u' & Iu).
  destruct (cs_mine _ _ (we_shape _ _ _ (tr_client _ _ _ _ _ _ D)) i u') as (j & I). { destruct (wy_read _ _ _ _ _ (tr_up _ _ _ _ _ _ D)) as (ev & _ & S0). rewrite S0. apply in_or_app. now left. }
  destruct (asked_job _ _ _ _ _ _ _ _ D I) as (J & St & _). exists j. split; [exact I|]. split; [exact J|]. split; [exact St|].
  destruct (behind _ _ _ _ _ i (tr_up _ _ _ _ _ _ D)) as (y & Y). pose proof (tr_ask _ _ _ _ _ _ D _ _ I) as K. unfold request_of in *. cbn [asking] in *. rewrite Y, Rq in K. exact (script_prefix _ _ _ _ K).
Qed.
Lemma gate_part jobs g wc P Q f : Trio jobs (settled g) wc (watch_of g) P Q -> first_of (piece g) (rev (seen (streams_of (watch_of g)))) = Some f -> exists i j fs b, In (i,j) (asks jobs) /\ job_ok j = true /\ stream i /\
  settled g i = Some (fs,b) /\ view (streams_of (watch_of g)) i = HalfRemote /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen (watch_of g))) /\
  ((reply_of Server i (w_seen (watch_of g)) = [] /\ f = heading (w_out (watch_of g)) (is_nil b) i fs) \/
   (begun fs b (reply_of Server i (w_seen (watch_of g))) /\ chunk (watch_of g) i (skipn (length (body (reply_of Server i (w_seen (watch_of g))))) b) = Some f)).
Proof.
  intros D E. apply first_some in E as (a0 & i & b0 & Sp & E & _). pose proof (tr_plain_s _ _ _ _ _ _ D) as Pl. pose proof (pl_view _ Pl i) as Ve.
  change (project i (half Local (w_seen (watch_of g)))) with (reply_of Server i (w_seen (watch_of g))) in Ve. change (project i (half Remote (w_seen (watch_of g)))) with (request_of Server i (w_seen (watch_of g))) in Ve.
  unfold piece in E. cbv zeta in E. destruct (view (streams_of (watch_of g)) i) eqn:Vv; try discriminate. destruct (slot g i) as [[i' [fs b]]|] eqn:Sl; [|discriminate].
  assert (Sl' : settled g i = Some (fs,b)) by (unfold settled; now rewrite Sl).
  assert (En : ended (request_of Server i (w_seen (watch_of g))) = true).
  { unfold st_of in Ve. destruct (reply_of _ _ _), (request_of _ _ _); try discriminate; destruct (ended _), (ended _); try discriminate; reflexivity. }
  assert (Nq : request_of Server i (w_seen (watch_of g)) <> []) by (intros X; rewrite X in En; discriminate).
  destruct (asked_of _ _ _ _ _ _ i D Nq) as (j & I & J & St & Sq). pose proof (script_ended _ _ _ Sq En) as Fq.
  exists i,j,fs,b. repeat (split; [assumption|]).
  assert (Ep : ended (reply_of Server i (w_seen (watch_of g))) = false).
  { unfold st_of in Ve. destruct (reply_of _ _ _) eqn:X; [reflexivity|]. rewrite En in Ve. destruct (ended (_ :: _)); [discriminate|reflexivity]. }
  destruct (reply_of Server i (w_seen (watch_of g))) as [|u z] eqn:Rp.
  - left. cbn [skim] in E. injection E as <-. auto.
  - right. destruct (tr_reply _ _ _ _ _ _ D i) as (j' & fs' & b' & I' & S' & _ & Sc); [now rewrite Rp|]. rewrite Sl' in S'. injection S' as <- <-. rewrite Rp in Sc.
    destruct Sc as [X|[X|X]]; [discriminate X| |rewrite (full_ended _ _ _ X) in Ep; discriminate]. split; [exact X|].
    destruct (job_facts _ J) as (m & M & _). pose proof (tr_fit _ _ _ _ _ _ D _ _ _ _ _ Sl' I M) as Ft. destruct X as (cs & mo & X & _). rewrite X in E. rewrite (fit_skim _ _ _ _ _ Ft) in E. rewrite <- X in E. exact E.
Qed.
Theorem gate_says jobs g wc ws' P Q f : Trio jobs (settled g) wc (watch_of g) P Q -> g_out g = Some f -> say_frames (length (octets_of f)) Server any (octets_of f) (watch_of g) = Some ws' ->
  exists x, f = put Server x /\ Trio jobs (settled g) wc ws' P (Q ++ [x]).
Proof.
  set (ws := watch_of g). intros D N Say. pose proof (tr_up _ _ _ _ _ _ D) as U. pose proof (tr_down _ _ _ _ _ _ D) as V.
  assert (Go : forall x, f = put Server x -> spoken x -> fine x -> (effect Server Local x ws ws' -> (forall i f pl, x = Top i f pl -> view (streams_of ws) i <> Idle) /\ 
     (forall i, reply_of Server i (w_seen ws') = reply_of Server i (w_seen ws) \/ exists j fs b, In (i,j) (asks jobs) /\ settled g i = Some (fs,b) /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\ Script fs b (reply_of Server i (w_seen ws'))) /\
     match x with Bulk i _ _ => view (streams_of ws) i <> Idle | _ => True end) ->
     exists x, f = put Server x /\ Trio jobs (settled g) wc ws' P (Q ++ [x])).
  { intros x -> Sp Fx K. pose proof (say_effect _ _ _ _ _ _ _ _ V U Fx (proj1 Sp) Say) as E. destruct (K E) as (K1 & K2 & K3). exists x. split; [reflexivity|].
    destruct Sp as [NH NB]. destruct (grown _ _ _ _ _ E) as (ev & _ & Gl). cbn [flip] in Gl.
    constructor; try exact (tr_jobs _ _ _ _ _ _ D); try exact (tr_client _ _ _ _ _ _ D); try exact (tr_plain_c _ _ _ _ _ _ D); try exact (tr_order _ _ _ _ _ _ D); try exact (tr_ask _ _ _ _ _ _ D); try exact (tr_fit _ _ _ _ _ _ D); try exact (tr_open _ _ _ _ _ _ D); auto.
    - apply (plain_step _ _ _ _ _ E (tr_plain_s _ _ _ _ _ _ D)). intros i f pl X Vi. destruct (K1 _ _ _ X Vi).
    - exact (b_says Client _ _ _ _ _ _ U (wy_due _ _ _ _ _ V) E NH).
    - now apply (a_says Server _ _ _ _ _ _ V E Fx NH).
    - intros i Ni. assert (Rq : request_of Server i (w_seen ws') = request_of Server i (w_seen ws)) by (unfold request_of; cbn [asking]; now rewrite Gl). rewrite Rq.
      destruct (K2 i) as [X|X]; [|exact X]. rewrite X in Ni |- *. exact (tr_reply _ _ _ _ _ _ D i Ni).
    - intros l n I. apply other_in in I as [I|I]; [exact (tr_bye_s _ _ _ _ _ _ D _ _ I)|now destruct (NB l n)]. }
  unfold g_out in N. fold ws in N. destruct (w_due ws) as [|y l] eqn:Du.
  - destruct (gate_part _ _ _ _ _ _ D N) as (i & j & h & b & I & J & St & Sl & Vi & Fq & [(R0 & ->)|(Bg & C)]); fold ws in Vi, Fq.
    + fold ws in R0. destruct (job_facts _ J) as (m & M & _). destruct (tr_fit _ _ _ _ _ _ D _ _ _ _ _ Sl I M) as (r1 & E1 & _ & Ft & _). destruct (ft_brief _ _ Ft) as [F1 F2]. rewrite <- E1 in F1, F2.
      destruct (block_fine Server (w_out ws) i (is_nil b) h St ltac:(split; [exact F1|lia])) as (x & c & E2 & Ex & Fx & Dc).
      apply (Go x E2); [subst x; split; discriminate|exact Fx|]. subst x. intros E. pose proof (units _ _ _ _ _ E) as (fs & c' & Dc' & Un). cbn [ctx] in Dc'. rewrite Dc in Dc'. injection Dc' as <- <-.
      assert (Rs : forall k, reply_of Server k (w_seen ws') = reply_of Server k (w_seen ws) ++ if k =? i then [Head (is_nil b) h] else []) by (intros k; unfold reply_of; cbn [replying]; now rewrite Un, project_app, project_one).
      split; [intros k f pl [= <- _ _]; rewrite Vi; discriminate|]. split; [|exact Logic.I]. intros k. rewrite (Rs k). destruct (Nat.eqb_spec k i) as [->|Nk]; [|left; apply app_nil_r].
      right. exists j,h,b. split; [exact I|]. split; [exact Sl|]. split; [exact Fq|]. rewrite R0. apply script_top.
    + fold ws in Bg, C. destruct (chunk_is _ _ _ _ C) as (_ & Rm & Rl & Ef). destruct (script_chunk _ _ _ _ Bg Rm) as (Sc & Nd & Ln & _).
      apply (Go (Bulk _ _ _) Ef); [split; discriminate|split; [exact St|split; [lia|exact Nd]]|]. intros E. pose proof (units _ _ _ _ _ E) as Un. cbn [half] in Un.
      split; [discriminate|]. split; [|rewrite Vi; discriminate]. intros k. unfold reply_of. cbn [replying]. rewrite Un, project_app, project_one. destruct (Nat.eqb_spec k i) as [->|Nk]; [|left; apply app_nil_r].
      right. exists j,h,b. split; [exact I|]. split; [exact Sl|]. split; [exact Fq|]. exact Sc.
  - injection N as <-. destruct (due_says Server ws y l Du (wy_due _ _ _ _ _ V)) as (x & E1 & Fx & Kx). apply (Go x E1); [destruct Kx as [->|(i & n & ->)]; split; discriminate|exact Fx|].
    intros E. pose proof (due_same _ _ _ _ _ E Kx) as Sm. split; [destruct Kx as [->|(i & n & ->)]; discriminate|]. split; [|destruct Kx as [->|(i & n & ->)]; exact Logic.I].
    intros i. left. unfold reply_of. cbn [replying]. now rewrite Sm.
Qed.
Lemma more_settled jobs S S' wc ws P Q : Trio jobs S wc ws P Q -> (forall i a, S i = Some a -> S' i = Some a) ->
  (forall i j fs b m, S' i = Some (fs,b) -> In (i,j) (asks jobs) -> field_values mth (ask_fields j) = [m] -> Fit m fs b) -> Trio jobs S' wc ws P Q.
Proof. intros D M F. destruct D. constructor; auto. intros i N. destruct (tr_reply0 i N) as (j & fs & b & I & Sl & R). exists j,fs,b. auto. Qed.

(** ** What is settled can be sent on its stream *)
Lemma st_text m st m0 st0 : own_of m st = own_of m0 st0 -> own_of m st = own_of m st0.
Proof.
  intros E. assert (H : st_bytes st = st_bytes st0) by exact (f_equal (fun a => match fst a with f :: _ => snd f | [] => [] end) E). clear E.
  unfold own_of, section_of. cbv zeta. cbn [rsp_status rsp_body rsp_fields]. change RSer.st_bytes with st_bytes. now rewrite H.
Qed.
Lemma the_one n fs v : field_values n fs = [v] -> the n fs = v.
Proof. unfold the. now intros ->. Qed.
Lemma lookup_one n fs v w : field_values n fs = [v] -> XRun.lookup n fs = Some w -> Bytes.lower n = n -> w = v.
Proof.
  intros F L N. unfold XRun.lookup in L. unfold field_values in F. induction fs as [|f fs IH]; [discriminate L|]. cbn [find filter] in *.
  destruct (bytes_eqb (fst f) n) eqn:E.
  - apply bytes_eqb_eq in E. injection L as <-. assert (E' : bytes_eqb (Bytes.lower (fst f)) n = true) by (apply bytes_eqb_eq; now rewrite E). rewrite E' in F. now injection F.
  - destruct (bytes_eqb (Bytes.lower (fst f)) n); [|auto]. exfalso. cbn [map] in F. injection F as _ F. clear IH. induction fs as [|g fs IH]; [discriminate L|]. cbn [find filter map] in *.
    destruct (bytes_eqb (fst g) n) eqn:E2; [|destruct (bytes_eqb (Bytes.lower (fst g)) n); [discriminate F|auto]]. apply bytes_eqb_eq in E2. rewrite E2, N in F. rewrite (proj2 (bytes_eqb_eq n n) eq_refl) in F. discriminate F.
Qed.
Lemma said_reply jobs t y n q r0 : Reach jobs t y -> nth_error (c_sent (g_up (y_g y))) n = Some q -> nth_error (s_said (y_o y)) n = Some [r0] ->
  exists q0 w, req_sim q q0 /\ nth_error (s_log (y_o y)) n = Some (HFSeq.Took q0) /\ reply q0 false = (r0, w, CKeep).
Proof.
  intros X N Sd. destruct (exec_facts _ _ _ X) as [F _]. pose proof (reach_h1 _ _ _ X) as J.
  assert (I : In n (map fst (saids t))) by (rewrite (proj1 (fa_saids _ _ F)); apply in_seq; split; [lia|apply nth_error_Some; congruence]).
  apply in_map_iff in I as ([n' s] & En & I). cbn in En. subst n'. unfold saids in I. apply in_flat_map in I as (e & Ie & I). destruct e; try (now destruct I). destruct I as [[= -> <-]|[]].
  destruct (fa_true _ _ F _ Ie) as (_ & q0 & r1 & A & B & R). rewrite Sd in B. injection B as <-. destruct (conn_requests _ _ _ _ _ _ J A) as (q' & B & V & _). rewrite N in B. injection B as <-. eauto 6.
Qed.
Theorem settled_fit jobs t y i fs b : Reach jobs t y -> CorrectProxy t y -> settled (y_g y) i = Some (fs,b) ->
  exists fs0 b0, whole (y_g y) i = Some (fs0,b0) /\ forall m, field_values mth fs0 = [m] -> bytes_eqb m s_CONNECT = false -> Fit m fs b.
Proof.
  intros X C Sl. unfold settled in Sl. destruct (slot (y_g y) i) as [[i' a]|] eqn:S; [|discriminate]. injection Sl as ->. destruct (exec_facts _ _ _ X) as [F _].
  assert (Fw : forall n, In (i,n) (fwd_pairs t) -> exists fs0 b0 u q, whole (y_g y) i = Some (fs0,b0) /\ up_of fs0 b0 = Some (u,q) /\ nth_error (c_sent (g_up (y_g y))) n = Some q).
  { intros n I. apply in_flat_map in I as (e & Ie & I). destruct e; try (now destruct I). destruct I as [[= <- <-]|[]]. destruct (fa_true _ _ F _ Ie) as (_ & fs9 & b9 & q & A & B & D). eauto 8. }
  assert (Qm : forall fs0 b0 u q m, up_of fs0 b0 = Some (u,q) -> field_values mth fs0 = [m] -> req_method q = m).
  { intros fs0 b0 u q m U M. destruct (RTConv.up_is _ _ _ _ U) as (m' & a & tt & -> & L & _). exact (lookup_one _ _ _ _ M L eq_refl). }
  assert (Is : In i (settles t)).
  { rewrite (fa_settles _ _ F). unfold slot in S. apply find_some in S as [I E]. apply Nat.eqb_eq in E. cbn in E. subst i'. exact (in_map fst _ _ I). }
  unfold settles in Is. apply in_flat_map in Is as (e & Ie & Is). pose proof (fa_true _ _ F _ Ie) as T.
  destruct e as [| | | |k n|k|k n]; try (now destruct Is); destruct Is as [->|[]]; cbn [true_of] in T.
  - destruct T as (q & r & a & A & B & D). rewrite S in D. injection D as _ <-. destruct (Fw _ (cp_relay _ _ C _ _ Ie)) as (fs0 & b0 & u & q' & W & U & N).
    destruct (got_sent _ _ _ _ _ X A) as (_ & r' & G & Q & -> & _). cbn [fst snd] in *. rewrite N in Q. injection Q as ->. exists fs0,b0. split; [exact W|]. intros m M _. rewrite <- (Qm _ _ _ _ _ U M).
    destruct (source_found _ _ _ _ _ _ X G) as (_ & _ & r0 & Sd & Sm). pose proof (same_places _ _ _ X) as Lv.
    destruct (said_reply _ _ _ _ _ _ X N Sd) as (q0 & w & [Mq _] & _ & Rp). rewrite Mq in B |- *. exact (proj1 (relay_fit _ _ _ _ _ _ Rp Sm B)).
  - destruct T as (fs0 & b0 & st & A & _ & D). rewrite S in D. pose proof (f_equal (fun o => match o with Some x => fst x | None => i' end) D) as Ei. pose proof (f_equal (fun o => match o with Some x => snd x | None => (fs,b) end) D) as D2. cbv beta iota delta [fst snd] in Ei, D2. clear D. rename D2 into D. subst i'. destruct (cp_own _ _ C i _ (or_introl Ie) S) as (m0 & st0 & L & E).
    exists fs0,b0. split; [exact A|]. intros m M Nc. rewrite (the_one _ _ _ M) in D. rewrite D in E. apply st_text in E. rewrite E in D. pose proof (own_fit m st0 Nc L) as Ft. rewrite <- D in Ft. exact Ft.
  - destruct T as (q & r & st & A & _ & D). rewrite S in D. pose proof (f_equal (fun o => match o with Some x => fst x | None => i' end) D) as Ei. pose proof (f_equal (fun o => match o with Some x => snd x | None => (fs,b) end) D) as D2. cbv beta iota delta [fst snd] in Ei, D2. clear D. rename D2 into D. subst i'. destruct (cp_own _ _ C i _ (or_intror (ex_intro _ n Ie)) S) as (m0 & st0 & L & E).
    destruct (Fw _ (cp_replace _ _ C _ _ Ie)) as (fs0 & b0 & u & q' & W & U & N). destruct (got_sent _ _ _ _ _ X A) as (_ & r' & G & Q & -> & _). cbn [fst snd] in *. rewrite N in Q. injection Q as ->.
    exists fs0,b0. split; [exact W|]. intros m M Nc. rewrite (Qm _ _ _ _ _ U M) in D. rewrite D in E. apply st_text in E. rewrite E in D. pose proof (own_fit m st0 Nc L) as Ft. rewrite <- D in Ft. exact Ft.
Qed.

(** What the gateway converts is the client's job. *)
Lemma whole_job jobs S g wc P Q i j fs b : Trio jobs S wc (watch_of g) P Q -> whole g i = Some (fs,b) -> In (i,j) (asks jobs) -> fs = ask_fields j /\ b = content_of j /\ full (ask_fields j) (content_of j) (asked g i).
Proof.
  intros D W I. unfold whole in W. destruct (ended (asked g i)) eqn:En; [|discriminate]. assert (N : asked g i <> []) by (intros X; rewrite X in En; discriminate).
  destruct (asked_of _ _ _ _ _ _ i D N) as (j' & I' & _ & _ & Sc). rewrite (numbered_one _ _ _ _ _ I' I) in Sc. pose proof (script_ended _ _ _ Sc En) as F. change (request_of Server i (w_seen (watch_of g))) with (asked g i) in F.
  destruct (full_says _ _ _ F) as [_ B]. rewrite B in W. split; [|split; [|exact F]]; (destruct F as [[_ F]|(cs & d & F & _)]; rewrite F in W; cbn [XOneView.h2heads flat_map Datatypes.app] in W; [now injection W as <- <-|]);
    (replace (flat_map _ (map (Chunk false) cs ++ [Chunk true d])) with (@nil (list field)) in W by (clear; induction cs; [reflexivity|assumption])); now injection W as <- <-.
Qed.

(** ** Every execution of a right gateway *)
Definition still jobs (S : table) (a b : watch) P Q := Trio jobs S a b P Q.
Definition to_come (c : link) (s : link) := skipn (length (k_heard c)) (k_said s).
Record Hop jobs (y : core) (P Q : list note) : Prop := {
  ho_client : placed_side Client jobs (still jobs (settled (y_g y))) (watch_of (y_g y)) P Q (to_come (m_link (y_c y)) (g_dn (y_g y))) (y_c y);
  ho_waits : awaited Server (g_dn (y_g y)) (to_come (g_dn (y_g y)) (m_link (y_c y))) P;
  ho_done : m_phase (y_c y) = Done -> through Client jobs (k_watch (m_link (y_c y))) = true }.
Section Client.
Variable jobs : list job.
Variable S : table.
Let D := still jobs S.
Let T := toll jobs.
Lemma w_fits : jobs_fine jobs -> fit_jobs Client jobs. Proof. intros J _. exact J. Qed.
Lemma w_well a b P Q : D a b P Q -> well Client jobs a. Proof. apply tr_client. Qed.
Lemma w_says a b P Q f : D a b P Q -> next_out Client jobs a = Some f -> exists x a', f = put Client x /\ fine x /\
  say_frames (length (octets_of f)) Client (judge Client) (octets_of f) a = Some a' /\ D a' b (P ++ [x]) Q /\ T a' b (P ++ [x]) Q < T a b P Q.
Proof. intros A N. destruct (client_speaks _ _ _ _ _ _ _ A N) as (x & a' & E & Sp & Fx & Sy & Ef & A'). exists x,a'. repeat (split; [assumption|]). exact (toll_client_speaks _ _ _ _ _ _ _ _ Ef Sp Fx A'). Qed.
Lemma w_hears a b P y Q : D a b P (y :: Q) -> w_due a = [] -> fine y /\ exists a',
  observe Client (judge Client) Remote (top_of (put (other Client) y)) (load_of (put (other Client) y)) a = Some a' /\ D a' b P Q /\ T a' b P Q < T a b P (y :: Q).
Proof.
  intros A Du. split; [exact (Forall_inv (wy_fine _ _ _ _ _ (tr_down _ _ _ _ _ _ A)))|]. destruct (client_accepts _ _ _ _ _ _ _ A) as (a' & O). exists a'. split; [exact O|].
  destruct (client_reads _ _ _ _ _ _ _ _ A Du O) as [Ef A']. split; [exact A'|]. exact (toll_client_hears _ _ _ _ _ _ _ Ef Du).
Qed.
Lemma w_leaves a b P Q : D a b P Q -> through Client jobs a = true -> exists x, farewell Client 0 a = put Client x /\
  say_frames (length (octets_of (farewell Client 0 a))) Client (judge Client) (octets_of (farewell Client 0 a)) a = Some a /\ D a b (P ++ [x]) Q /\ T a b (P ++ [x]) Q = Datatypes.S (T a b P Q).
Proof. intros A _. destruct (client_parts _ _ _ _ _ _ A) as (E & Sy & A'). exists (Bye 0 0). repeat (split; [assumption|]). apply toll_bye. Qed.
Definition client_moves (J : jobs_fine jobs) := side_steps Client jobs D T (w_fits J) w_well w_says w_hears w_leaves.
End Client.

(** What the gateway hears is the next frame of the client. *)
Lemma gate_hears jobs S wc k k' u P Q : Trio jobs S wc (k_watch k) P Q -> awaited Server k u P -> hear Server any k = Took k' ->
  exists P', Trio jobs S wc (k_watch k') P' Q /\ awaited Server k' u P'.
Proof.
  intros A W H. unfold hear, awaited, early in *. destruct (k_magic k) eqn:M.
  - pose proof (expect_start _ _ _ _ W) as X. destruct (expect false magic (k_rest k)) as [|e|b0 r]; try discriminate H. injection H as <-. destruct X as [_ X]. cbn [k_watch k_magic k_rest]. exists P. auto.
  - cbn [Datatypes.app] in W. destruct P as [|y P].
    + cbn [octets flat_map] in W. apply app_eq_nil in W as [W1 W2]. rewrite W1 in H. cbn [HFH2Envelope.extract] in H. discriminate H.
    + pose proof (Forall_inv (wy_fine _ _ _ _ _ (tr_up _ _ _ _ _ _ A))) as Fy. destruct (put_reads Client y (octets Client P) Fy) as (X & _). change (octets_of (put Client y) ++ octets Client P) with (octets (other Server) (y :: P)) in X.
      rewrite <- W in X. destruct (HFH2Envelope.extract 16384 (k_rest k)) as [|f|h pl rest] eqn:Ex; try discriminate H.
      rewrite (extract_more _ u _ _ _ Ex) in X. injection X as -> -> R. destruct (observe _ _ _ _ _ _) as [w'|] eqn:O; [|discriminate H]. injection H as <-. cbn [k_watch k_magic k_rest]. exists P. split; [exact (gate_reads _ _ _ _ _ _ _ _ A O)|exact R].
Qed.
Lemma skip_more {A} (a b c : list A) : Datatypes.length a <= Datatypes.length b -> skipn (Datatypes.length a) (b ++ c) = skipn (Datatypes.length a) b ++ c.
Proof. intros L. rewrite skipn_app. replace (Datatypes.length a - Datatypes.length b) with 0 by lia. reflexivity. Qed.
Lemma put_back n (z l : bytes) : firstn n z ++ skipn (length (firstn n z)) (z ++ l) = z ++ l.
Proof. rewrite <- (firstn_skipn n z) at 3 4. rewrite <- !app_assoc. f_equal. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.
Lemma heard_said jobs t y : Exec jobs t y -> let c := m_link (y_c y) in let g := g_dn (y_g y) in
  (exists v, k_said g = v ++ k_left g /\ wr g = v /\ Begins (k_heard c) v) /\ (exists v, k_said c = v ++ k_left c /\ wr c = v /\ Begins (k_heard g) v).
Proof.
  intros X. destruct (exec_h2 _ _ _ X) as [(m0 & a & M & R) _ (v & V) U D]. cbv zeta. split.
  - exists v. split; [exact V|]. pose proof (wr_eq _ _ V) as W. split; [exact W|]. now rewrite <- W.
  - assert (O : opened m0) by (right; eauto). pose proof (he_out _ _ (runs_held _ _ _ O R)) as H. exists (wrote a). split; [now symmetry|]. pose proof (proj1 (runs_wr _ _ _ O R)) as W. split; [exact W|]. now rewrite <- W.
Qed.
Lemma begins_le (a b : bytes) : Begins a b -> length a <= length b.
Proof. intros (z & ->). rewrite length_app. lia. Qed.

Lemma opens_way jobs y : start jobs = Some y -> Hop jobs y [Hello] [Hello].
Proof.
  intros St. unfold start in St. destruct (mux_client jobs) as [c|] eqn:Mc; [|discriminate]. destruct gate_link as [k|] eqn:K; [|discriminate]. injection St as <-.
  unfold mux_client in Mc. destruct (_ && _) eqn:J; [|discriminate]. assert (Jf : jobs_fine jobs) by (apply andb_true_iff in J as [J1 J2]; split; [exact J1|apply Z.ltb_lt in J2; exact J2]).
  destruct (start_duo jobs Jf) as (kc & ks & Sc & Ss & Du & A1 & A2 & A3 & A4 & A5 & A6). unfold mux_open in Mc. cbn iota in Mc. rewrite Sc in Mc. injection Mc as Mc.
  assert (E : gate_link = say Server (judge Server) (octets_of (settings_frame Server)) (blank_link Server true)) by (vm_compute; reflexivity). rewrite K, Ss in E. injection E as E. subst ks.
  assert (Ws : w_seen (k_watch k) = []) by (destruct (opening Server) as (k1 & S1 & W1 & _); rewrite S1 in Ss; injection Ss as ->; exact W1).
  destruct (say_fields _ _ _ _ _ Sc) as (_ & Zc & _). destruct (say_fields _ _ _ _ _ Ss) as (_ & Zs & _).
  rewrite <- Mc. constructor; cbn [y_c y_g g_dn m_link m_phase watch_of]; [|unfold awaited, early, to_come; rewrite A2, A4, A6, Zc; reflexivity|discriminate].
  constructor; cbn [m_link m_phase m_show]; [split; reflexivity| |unfold awaited, early, to_come; rewrite A1, A3, A5, Zs; reflexivity|discriminate|reflexivity].
  destruct Du. constructor; auto; [intros i j fs b m X; discriminate X|]. intros i N. destruct N. unfold reply_of, watch_of. cbn [g_dn]. now rewrite Ws.
Qed.
Lemma jobs_ok jobs y P Q : Hop jobs y P Q -> jobs_fine jobs.
Proof. intros [[_ A _ _ _] _ _]. exact (tr_jobs _ _ _ _ _ _ A). Qed.
Lemma client_way jobs t y a c' P Q : Exec jobs t y -> Hop jobs y P Q -> does False (skipn (length (k_heard (m_link (y_c y)))) (wr (g_dn (y_g y)))) (y_c y) a c' ->
  k_heard (m_link c') = k_heard (m_link (y_c y)) ++ came [a] -> exists P' Q', Hop jobs (set_c y c') P' Q'.
Proof.
  intros X H Ds Hc. pose proof (jobs_ok _ _ _ _ H) as J. destruct H as [A W Dn]. destruct (heard_said _ _ _ X) as [(v & V1 & V2 & V3) (w & W1 & W2 & W3)].
  assert (E : to_come (m_link (y_c y)) (g_dn (y_g y)) = skipn (length (k_heard (m_link (y_c y)))) (wr (g_dn (y_g y))) ++ k_left (g_dn (y_g y))).
  { unfold to_come. rewrite V1, V2. apply skip_more. now apply begins_le. }
  destruct (client_moves jobs _ J _ _ _ _ _ _ _ _ _ _ A E Ds) as (P1 & Q' & u' & [Sp Sa Sr Sd _]). exists (P ++ P1), Q'.
  assert (Eu : u' = to_come (m_link c') (g_dn (y_g y))).
  { unfold to_come in *. rewrite Hc, length_app. rewrite Nat.add_comm, <- skipn_skipn. rewrite Sr, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  constructor; cbn [set_c y_c y_g].
  - rewrite <- Eu. exact Sp.
  - unfold to_come. rewrite Sa, skip_more; [exact (awaited_more Server _ _ _ _ W)|]. rewrite W1, length_app. apply begins_le in W3. lia.
  - intros Y. destruct (Sd Y) as [[Y1 Y2]|[->|Y1]]; [rewrite Y2; auto| |exact Y1]. exfalso. inversion Ds; contradiction.
Qed.

Lemma same_way jobs y y' P Q : Hop jobs y P Q -> y_c y' = y_c y -> g_dn (y_g y') = g_dn (y_g y) -> g_ans (y_g y') = g_ans (y_g y) -> Hop jobs y' P Q.
Proof.
  intros [A W Dn] E1 E2 E3. assert (E : settled (y_g y') = settled (y_g y)) by (unfold settled, slot; now rewrite E3). constructor; unfold watch_of; rewrite ?E1, ?E2, ?E; assumption.
Qed.
Theorem exec_way jobs t y : Exec jobs t y -> CorrectProxy t y -> exists P Q, Hop jobs y P Q.
Proof.
  induction 1 as [y St|t y m y' es X IH St]; intros C; [exists [Hello], [Hello]; exact (opens_way _ _ St)|].
  destruct (IH (right_before _ _ _ _ _ _ X St C)) as (P & Q & H). pose proof (X_step _ _ _ _ _ _ X St) as X'.
  destruct (heard_said _ _ _ X) as [(v & V1 & V2 & V3) (w & W1 & W2 & W3)]. destruct (exec_h2 _ _ _ X) as [(m0 & a0 & M & R) _ _ _ _]. assert (O : opened m0) by (right; eauto).
  assert (Hr : forall a c', runs m0 (a0 ++ [a]) c' -> k_heard (m_link c') = k_heard (m_link (y_c y)) ++ came [a]).
  { intros a c' R'. rewrite (proj2 (runs_wr _ _ _ O R')), (proj2 (runs_wr _ _ _ O R)). apply came_app. }
  (* settling a stream *)
  assert (Se : forall i a, y' = settle_with y i a -> slot (y_g y) i = None -> exists P Q, Hop jobs y' P Q).
  { intros i a -> Sl. exists P, Q. destruct H as [[A1 A2 A3 A4 A5] W Dn]. constructor; cbn [settle_with y_c y_g]; [|exact W|exact Dn]. constructor; auto. unfold still in *. cbn [watch_of g_dn] in *. eapply more_settled; [exact A2| |].
    - intros k x E. unfold settled in *. destruct (slot (y_g y) k) as [[k' z]|] eqn:Ek; [|discriminate]. cbn in E. injection E as ->. exact (f_equal (option_map snd) (slot_grows _ _ _ _ (step_grows _ _ _ _ (fun i x => whole_stays _ _ _ _ _ _ _ _ X St) St) Ek)).
    - intros k j fs b mm E I Mm. destruct (settled_fit _ _ _ _ _ _ X' C E) as (fs0 & b0 & Wh & Ft).
      assert (Wh' : whole (y_g y) k = Some (fs0,b0)) by exact Wh. destruct (whole_job _ _ _ _ _ _ _ _ _ _ A2 Wh' I) as (-> & _). apply (Ft _ Mm).
      destruct (asked_job _ _ _ _ _ _ _ _ A2 I) as (J & _). destruct (job_facts _ J) as (m' & M' & _ & Nc & _). congruence. }
  destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n];
    try (exists P, Q; stepped St; eapply same_way; [exact H|reflexivity..]).
  - stepped St. match goal with E : mux_next _ = H2Write ?z, F : some_of _ ?z = true |- _ => apply some_ok in F as [F1 F2]; pose proof (Hr _ _ (R_write _ _ _ _ n R E F2)) as Hc; exact (client_way _ _ _ _ _ _ _ X H (D_write _ _ _ _ n E F1 F2) Hc) end.
  - stepped St. match goal with E : mux_next _ = H2Read, F : part _ _ _ = Some ?x |- _ => destruct (part_ok _ _ _ _ F ltac:(rewrite V2; exact V3)) as [_ Nx]; pose proof (Hr _ _ (R_read _ _ _ x R E)) as Hc end.
    eapply (client_way _ _ _ _ _ _ _ X H); [|exact Hc]. match goal with F : part _ _ _ = Some _ |- _ => unfold part in F; destruct (_ && _); [|discriminate]; injection F as <- end.
    eapply D_read; [assumption|exact Nx|]. symmetry. apply firstn_skipn.
  - stepped St. match goal with E : mux_next _ = H2Report _ |- _ => pose proof (Hr _ _ (R_show _ _ _ _ R E)) as Hc; exact (client_way _ _ _ _ _ _ _ X H (D_show _ _ _ _ E) Hc) end.
  - exists P, Q. stepped St. destruct H as [[A1 A2 A3 A4 A5] W Dn]. constructor; auto. constructor; auto.
  - exists P, Q. stepped St. match goal with F : part _ _ _ = Some ?x |- _ => pose proof (part_ok _ _ _ _ F ltac:(rewrite W2; exact W3)) as [Bx _]; unfold part in F; destruct (_ && _); [|discriminate]; injection F as Ex end.
    destruct H as [[A1 A2 A3 A4 A5] W Dn]. constructor; [constructor; auto| |exact Dn].
    unfold awaited, early, to_come in *. cbn [set_dn y_c y_g g_dn came_in k_rest k_heard k_magic]. rewrite <- W, <- app_assoc. f_equal. rewrite W1, W2 in *.
    rewrite length_app, Nat.add_comm, <- skipn_skipn. rewrite (skip_more _ w) by (now apply begins_le). rewrite <- Ex.
    apply put_back.
  - stepped St. match goal with F : say _ _ _ _ = Some ?k |- _ => rename F into Sy; rename k into kk end. match goal with F : g_out _ = Some ?f |- _ => rename F into Go; rename f into ff end.
    destruct H as [[A1 A2 A3 A4 A5] W Dn]. destruct (say_fields _ _ _ _ _ Sy) as (H1 & H2 & H3 & H4 & H5). unfold say in Sy. destruct (say_frames _ _ _ _ _) as [w'|] eqn:Sf; [|discriminate Sy].
    destruct (gate_says _ _ _ _ _ _ _ A2 Go Sf) as (x & -> & T). exists P, (Q ++ [x]). assert (Ew : k_watch kk = w') by (injection Sy as <-; reflexivity).
    constructor; cbn [set_dn y_c y_g]; [|unfold awaited, early, to_come in *; cbn [g_dn]; rewrite H1, H4, H5; exact W|exact Dn].
    constructor; auto; [unfold still, watch_of; cbn [g_dn]; rewrite Ew; exact T|].
    unfold to_come in *. cbn [g_dn]. rewrite H2, skip_more by (rewrite V1, length_app; apply begins_le in V3; lia).
    pose proof (awaited_more Client _ _ _ [x] A3) as Z. cbn [other] in Z. unfold octets in Z at 1. cbn [flat_map] in Z. rewrite app_nil_r in Z. exact Z.
  - stepped St. match goal with F : hear _ _ _ = Took ?k |- _ => rename F into Hy; rename k into kk end. destruct H as [[A1 A2 A3 A4 A5] W Dn].
    destruct (hear_linked _ _ _ _ (h2_gate _ _ (exec_h2 _ _ _ X)) Hy) as (_ & H1 & H2 & H3). destruct (gate_hears _ _ _ _ _ _ _ _ A2 W Hy) as (P' & T & W').
    exists P', Q. constructor; cbn [set_dn y_c y_g]; [|unfold awaited, early, to_come in *; cbn [g_dn]; rewrite H1; exact W'|exact Dn].
    constructor; auto. unfold to_come in *. cbn [g_dn]. rewrite H2. exact A3.
  - stepped St; first [eapply Se; [reflexivity|assumption]|exists P, Q; eapply same_way; [exact H|reflexivity..]].
  - stepped St; first [eapply Se; [reflexivity|assumption]|exists P, Q; eapply same_way; [exact H|reflexivity..]].
  - stepped St; first [eapply Se; [reflexivity|assumption]|exists P, Q; eapply same_way; [exact H|reflexivity..]].
  - stepped St; first [eapply Se; [reflexivity|assumption]|exists P, Q; eapply same_way; [exact H|reflexivity..]].
  - stepped St; first [eapply Se; [reflexivity|assumption]|exists P, Q; eapply same_way; [exact H|reflexivity..]].
Qed.
