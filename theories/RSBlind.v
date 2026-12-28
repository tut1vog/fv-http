(** * RS-V: whether the user and the proxy can tell that a history is OK (RS41 to RS48, RS50)

    The executions are those of [RSApart.Real], origin servers free to
    answer early; the observation is [RSApart.near_run], what the user and
    the proxy have; [ok] is SD-TR's [TRMach.OK], first round, as it is.

    - [blind_pair], [near_not_enough], [near_no_judge]: they cannot.  Two
      executions, both reached, both settled, with the same [near_run]: in
      one the origin server read nothing, in the other it read ten octets
      of the request, lost the connection and refused it.  The proxy has
      read nothing of either and says 502.  The first is [ok], the second
      is not.  [blind_verdict]: so SD-TR's verdict is a gap, and not one
      that waits for something, where among patient origin servers it was
      safe.
    - [heard_tells]: where the proxy has read a response, it can tell.  An
      origin server that has not read the request whole says 413 or refuses
      with an empty content, and one that has says neither
      ([whole_answer], [attends_word]).  That is how the REF server words
      its answers, and nothing that HTTP asks for.
    - [ok_exactly]: so [ok] is a matter of the responses read, and of what
      the origin servers did on the connections where none was.
      [near_viol], [near_safe]: what the near side settles by itself.
      [bits_enough]: with one bit for each connection of the other kind,
      it settles everything.
    - [same_but_origins]: with one record at the proxy, two executions have
      the same commits but for what origin servers took and said.
      [early_called]: a response that went to the right exchange, and the
      verdict on it is a violation.
    - [near_not_near_run]: the observation of RS-II is of the programs, this
      one of a history, and the first does not give the second. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import TRMach.
From FvHttp Require TRObs.
From FvHttp Require Import Bytes Spec SpRun Response RSer HFOctets HFAssoc HFClientRead HFServerRead HFSeq HFServerConn HFClientConn HFConn HFProxy.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed RefClosedEx.
From FvHttp Require Import RefCore RefPolicy RefServer RefRender RefLife RefTimed RefTrace.
From FvHttp Require Prefix HFGiven H1Ser Conditional HFDuplex HFUri RefUser RefRelayConform RTSys RSStatusEx RSTwoWays.
From FvHttp Require Import XTwo RSTwo RSWhole RSReads RSRelay RSFate RSSeat RSFacts RSCommit RSApart.
Import ListNotations.
Set Default Goal Selector "!".
Import Stdlib.Strings.String.StringSyntax.

Lemma near_st e f : near_run e = near_run f -> st e -> st f.
Proof. unfold near_run, st. intros Q [A B]. injection Q as Q1 Q2 Q3. constructor; [rewrite <- Q1, <- Q2; exact A|rewrite <- Q3; exact B]. Qed.

(** ** One pair of executions *)
(** The origin server of [lost_unread] reads ten octets, loses the
    connection, says 400 to it and is done.  Nobody hears of it. *)
Definition behind_back := fold_left (fun y b => desk_bid b y) [Decide; Take 10; Decide; Lose; Decide; Give; Decide] RSStatusEx.lost_unread.
Lemma behind_back_facts : y_desks RSStatusEx.lost_unread = [([], desk_open)] /\
  exists h, y_desks behind_back = [(h, Over)] /\ length (in_of h) = 10 /\ RSStatusEx.status_at (out_of h) = 400 /\ no_request (in_of h) = true /\ nilb (text_of h Over) = false.
Proof. split; [vm_compute; reflexivity|]. eexists. split; [vm_compute; reflexivity|]. repeat split; vm_compute; reflexivity. Qed.
Lemma left_hasty y s w p k h : Real (Run y s w p) -> w_ups w = [(0, k)] -> y_desks y = [(h, Over)] -> no_request (in_of h) = true -> nilb (text_of h Over) = false -> ~ ok (Run y s w p).
Proof.
  intros R U D Nr T. apply (hasty_not_ok _ 0 h Over R); cbn [r_sys r_world]; [rewrite U; cbn; lia|now rewrite D|intros E; now rewrite E in T|].
  intros q (_ & z & cl & E). unfold no_request in Nr. now rewrite E in Nr.
Qed.
Theorem blind_pair : exists w s1 p1 s2 p2, let e1 := Run RSStatusEx.lost_unread s1 w p1 in let e2 := Run behind_back s2 w p2 in
  Real e1 /\ Real e2 /\ near_run e1 = near_run e2 /\ st e1 /\ st e2 /\ ok e1 /\ ~ ok e2.
Proof.
  destruct RSStatusEx.near_same as (U & C1 & _). destruct (unseen_runs _ _ behind_back U C1 (bids_unseen _ _)) as (w & s1 & p1 & s2 & p2 & _ & R1 & R2 & N).
  exists w, s1, p1, s2, p2. cbv zeta. destruct (lost_same_verdict _ R1 (or_introl eq_refl)) as (K1 & T1 & _).
  split; [exact R1|]. split; [exact R2|]. split; [exact N|]. split; [exact T1|]. split; [exact (near_st _ _ N T1)|].
  split; [exact K1|]. destruct behind_back_facts as (_ & h & D & _ & _ & Nr & T).
  assert (V : exists v, d_ups (ledger (y_trace RSStatusEx.lost_unread)) = [(0, v)]) by (eexists; vm_compute; reflexivity). destruct V as (v & V).
  destruct (RSStatusEx.one_upstream _ _ _ _ (proj1 (proj2 R1) : stands RSStatusEx.lost_unread s1 w) ltac:(vm_compute; reflexivity) V) as (k & Uk & _).
  exact (left_hasty _ _ _ _ _ _ R2 Uk D Nr T).
Qed.
Theorem near_not_enough : ~ TRObs.Enough Real ok st near_run.
Proof. destruct blind_pair as (w & s1 & p1 & s2 & p2 & R1 & R2 & N & _ & _ & K1 & K2). intros H. exact (K2 (proj1 (proj1 (H _ _ R1 R2 N)) K1)). Qed.
Theorem near_no_judge : ~ exists J : _ -> Prop, forall e, Real e -> (J (near_run e) <-> ok e).
Proof. destruct blind_pair as (w & s1 & p1 & s2 & p2 & R1 & R2 & N & _ & _ & K1 & K2). exact (TRObs.blind_no_judge _ _ _ _ _ R1 R2 N K1 K2). Qed.
Theorem blind_verdict : exists e, Real e /\ ok e /\ st e /\ TRObs.Gap Real ok st near_run (near_run e) /\ ~ TRObs.Pending Real ok st near_run (near_run e) /\ TRObs.Safe Patient ok st near_run (near_run e).
Proof.
  destruct blind_pair as (w & s1 & p1 & s2 & p2 & R1 & R2 & N & T1 & T2 & K1 & K2). eexists. split; [exact R1|]. split; [exact K1|]. split; [exact T1|].
  split; [exact (TRObs.blind_pair _ _ _ _ _ _ R1 R2 N K1 T1 K2)|]. split; [intros [_ P]; exact (proj2 (P _ (TRObs.actual _ _ _ R1)) T1)|exact (proj2 (proj2 (lost_same_verdict _ R1 (or_introl eq_refl))))].
Qed.

(** ** What an answer that arrived says *)
(** An origin server answers in one of two ways.  It has read the request
    whole, and says what its policy or its application has for it; or it has
    not, and says 413 or refuses with no content.  The two never look the
    same. *)
Definition hasty_answer (r : response) : bool := (rsp_status r =? 413) || match map sq (field_values s_content_length (rsp_fields r)) with [v] => bytes_eqb v (dec 0) | _ => false end.
Lemma hasty_answer_sim r r' : rsp_status r = rsp_status r' -> fs_sim (rsp_fields r) (rsp_fields r') -> hasty_answer r = hasty_answer r'.
Proof. intros S F. unfold hasty_answer. now rewrite S, (field_values_sim s_content_length _ _ F). Qed.
Lemma hasty_answer_message f r : hasty_answer (message f r) = hasty_answer r.
Proof. unfold hasty_answer. now rewrite same_status, (proj1 (same_lengths f r)). Qed.
Lemma dec_pos n : 0 < n -> bytes_eqb (sq (dec n)) (dec 0) = false.
Proof.
  intros L. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. assert (T : sq (dec n) = dec n) by (apply sq_tight; rewrite E; vm_compute; repeat constructor).
  rewrite T in E. apply (f_equal decimal_value) in E. rewrite (proj2 (H1Ser.dec_ok n)), (proj2 (H1Ser.dec_ok 0)) in E. lia.
Qed.
Lemma whole_answer q cl r u k : reply q cl = (r, u, k) -> hasty_answer r = false.
Proof.
  unfold reply. cbv zeta. destruct (policy q) as [p|]; [intros [= <- _ _]; destruct p, cl; vm_compute; reflexivity|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [intros [= <- _ _]; vm_compute; reflexivity|]. destruct (can_upgrade q); [intros [= <- _ _]; vm_compute; reflexivity|].
  destruct (bytes_eqb (req_method q) s_HEAD); [intros [= <- _ _]; destruct cl; vm_compute; reflexivity|].
  destruct (_ && _); intros [= <- _ _]; [destruct cl; vm_compute; reflexivity|].
  assert (L : 0 < length (echo_body q)) by (unfold echo_body; destruct (bytes_eqb _ _); [vm_compute; lia|destruct (req_body q); vm_compute; lia]).
  unfold hasty_answer, echo. cbn [rsp_status rsp_fields Nat.eqb orb].
  assert (E : field_values s_content_length ((s_Content_Length, dec (length (echo_body q))) :: close_fields cl) = [dec (length (echo_body q))]) by (destruct cl; reflexivity).
  rewrite E. cbn [map]. now apply dec_pos.
Qed.

(** What has been said so far, and what was read before it. *)
Inductive word h d : Prop :=
| WD_none : text_of h d = [] -> match d with Look _ x None | Await x None => x = in_of h | Over => True | _ => False end -> word h d
| WD_whole f q z c r u cl k more : server_says reader EOpen (in_of h) = SRead q z c -> reply q cl = (r, u, k) -> text_of h d = wire f r u ++ more -> word h d
| WD_hasty f r : hasty_answer r = true -> (forall m, (forall q, HeadOf (in_of h) q -> early_upload q = true -> req_method q = m) -> exists k, RspOctets rstrict m (rser r) r k) -> (forall q z c, server_says reader EOpen (in_of h) <> SRead q z c) ->
    text_of h d = wire f r (rser r) -> match d with Putting _ Leave | Over => True | _ => False end -> word h d
| WD_hundred more : text_of h d = rser interim100 ++ more -> word h d.
Lemma read_on x y q z c : server_says reader EOpen x = SRead q z c -> exists z' c', server_says reader EOpen (x ++ y) = SRead q z' c'.
Proof.
  unfold server_says. destruct (spec reader x) as [q0 z0 c0|st|] eqn:E; intros H; [injection H as -> -> ->|discriminate H|discriminate H].
  rewrite (Prefix.spec_prefix_accept _ _ y _ _ _ E). eauto.
Qed.
Lemma decide_grows h d k : exists more, text_of h (desk_decide d k) = text_of h k ++ more.
Proof.
  unfold text_of. destruct k as [e x p|x p|[|b w] a| |]; cbn [desk_decide]; try (exists []; now rewrite !app_nil_r).
  - destruct (run_server d e x p); [exists []; now rewrite !app_nil_r|exists (whole e x n w); now rewrite app_nil_r|exists []; now rewrite !app_nil_r].
  - exists []. rewrite !app_nil_r. destruct a; cbn [settle]; now rewrite ?app_nil_r.
Qed.
Definition post := HFUri.B "POST".
Lemma upload_post q : early_upload q = true -> req_method q = post.
Proof. unfold early_upload. intros E. apply andb_true_iff in E as [_ E]. now apply bytes_eqb_eq in E. Qed.
Lemma early_octets : exists k, RspOctets rstrict post (rser early413) early413 k.
Proof. eexists. apply octets_of. vm_compute. reflexivity. Qed.
Lemma bare_octets m st : In st [400; 501; 505] -> exists k, RspOctets rstrict m (rser (bare_answer st)) (bare_answer st) k.
Proof. intros I. eexists. apply octets_of. exact (proj1 (HFAssoc.bare_ok m st I)). Qed.
Lemma attends_word h d : attends h d -> word h d.
Proof.
  assert (Sp : forall h d h' d' more y, word h d -> text_of h' d' = text_of h d ++ more -> in_of h' = in_of h ++ y -> text_of h d <> [] ->
    (forall w, d <> Putting w Leave) -> d <> Over -> word h' d').
  { intros h0 d0 h' d' more y W T I N P O. destruct W as [E _|f q z c r u cl k m E R X|f r _ _ _ _ X|m X]; [contradiction| | |].
    - destruct (read_on _ y _ _ _ E) as (z' & c' & E'). rewrite <- I in E'. eapply WD_whole; [exact E'|exact R|]. rewrite T, X, <- app_assoc. reflexivity.
    - exfalso. destruct d0 as [| |w [| |]| |]; try contradiction. exact (P w eq_refl).
    - eapply WD_hundred. rewrite T, X, <- app_assoc. reflexivity. }
  induction 1 as [|t k d A IH|t k w n A IH D L|t k y A IH D|t k e A IH D N].
  - apply WD_none; reflexivity.
  - destruct (decide_grows t d k) as (more & G). destruct IH as [E U|f q z c r u cl k0 m E R X|f r Ha Oc Nr X P|m X].
    + destruct k as [e x [p|]|x p|w a| |]; try contradiction; cbn [desk_decide] in *; try (apply WD_none; [exact E|exact U]).
      destruct (run_server d e x None) as [|w n|] eqn:R; [apply WD_none; [exact E|exact U]| |apply WD_none; [exact E|exact I]].
      assert (O : out_of t = []) by (unfold text_of in E; cbn beta iota in E; rewrite app_nil_r in E; exact E). subst x.
      assert (Tx : forall a, text_of t (Putting (whole e (in_of t) n w) a) = whole e (in_of t) n w) by (intros a; unfold text_of; now rewrite O). 
      destruct (push_does _ _ _ _ _ _ R) as [q _ X|q _ E1 Pr Eu|q z c r u E1 Ow cl Ra|q z c r u _ E1 Ow Ra|st E1]; cbn [whole then_] in *.
      * eapply WD_hundred. rewrite Tx, app_nil_r. reflexivity.
      * eapply WD_hasty; [|intros m Hm; rewrite <- (Hm q (proj1 (preview_sound _ _ Pr)) Eu), (upload_post _ Eu); exact early_octets| |apply Tx|exact I]; [vm_compute; reflexivity|].
        intros q0 z c F. apply (reads_anyway _ _ e) in F. congruence.
      * eapply WD_whole; [exact (reads_anyway _ _ EOpen _ _ _ _ E1)|exact Ra|]. rewrite app_nil_r. destruct cl; apply Tx.
      * eapply WD_whole; [exact (reads_anyway _ _ EOpen _ _ _ _ E1)|exact Ra|]. apply Tx.
      * destruct (HFDuplex.says_status _ _ _ _ E1) as (j & J & Ij). injection J as <-.
        eapply WD_hasty; [| | |apply Tx|exact I].
        -- destruct Ij as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
        -- intros m _. exact (bare_octets m _ Ij).
        -- intros q0 z c F. apply (reads_anyway _ _ e) in F. congruence.
    + eapply WD_whole; [exact E|exact R|]. rewrite G, X, <- app_assoc. reflexivity.
    + destruct k as [| |[|b w] [| |]| |]; try contradiction; cbn [desk_decide settle] in *; eapply WD_hasty; eauto; exact I.
    + eapply WD_hundred. rewrite G, X, <- app_assoc. reflexivity.
  - assert (T : text_of (t ++ [EvOut (firstn n w)]) (desk_did k (DWrote n)) = text_of t k).
    { destruct k as [| |[|b u] a| |]; try discriminate D. injection D as <-. unfold text_of. cbn [desk_did]. rewrite out_snoc, <- app_assoc. now rewrite firstn_skipn. }
    assert (Ii : in_of (t ++ [EvOut (firstn n w)]) = in_of t) by (rewrite in_snoc; apply app_nil_r).
    destruct k as [| |[|b u] a| |]; try discriminate D. destruct IH as [E U|f q z c r u0 cl k0 m E R X|f r Ha Oc Nr X P|m X]; [destruct U| | |].
    + eapply WD_whole; [rewrite Ii; exact E|exact R|rewrite T; exact X].
    + eapply WD_hasty; [exact Ha|rewrite Ii; exact Oc|rewrite Ii; exact Nr|rewrite T; exact X|]. cbn [desk_did]. exact P.
    + eapply WD_hundred. rewrite T. exact X.
  - assert (Ii : in_of (t ++ [EvIn y]) = in_of t ++ y) by apply in_snoc.
    destruct IH as [E U|f q z c r u0 cl k0 m E R X|f r Ha Oc Nr X P|m X].
    + destruct k as [| x [p|] |[|b u] a| |]; try discriminate D; try contradiction. apply WD_none; [unfold text_of in *; cbn [desk_did]; rewrite out_snoc; now rewrite !app_nil_r in *|]. cbn [desk_did]. now rewrite Ii, U.
    + destruct (read_on _ y _ _ _ E) as (z' & c' & E'). rewrite <- Ii in E'.
      assert (G : exists more, text_of (t ++ [EvIn y]) (desk_did k (DCame y)) = text_of t k ++ more) by (unfold text_of; destruct k as [| x p |[|b u] a| |]; try discriminate D; cbn [desk_did]; rewrite out_snoc, !app_nil_r; [exists []; now rewrite app_nil_r|eauto]).
      destruct G as (more & G). eapply WD_whole; [exact E'|exact R|]. rewrite G, X, <- app_assoc. reflexivity.
    + destruct k as [| |[|b w] [| |]| |]; try contradiction; discriminate D.
    + assert (G : exists more, text_of (t ++ [EvIn y]) (desk_did k (DCame y)) = text_of t k ++ more) by (unfold text_of; destruct k as [| x p |[|b u] a| |]; try discriminate D; cbn [desk_did]; rewrite out_snoc, !app_nil_r; [exists []; now rewrite app_nil_r|eauto]).
      destruct G as (more & G). eapply WD_hundred. rewrite G, X, <- app_assoc. reflexivity.
  - assert (Ii : in_of (t ++ [EvEnd e]) = in_of t) by (rewrite in_snoc; apply app_nil_r).
    assert (G : text_of (t ++ [EvEnd e]) (desk_did k (DGone e)) = text_of t k) by (unfold text_of; destruct k as [| x p |[|b u] a| |]; try discriminate D; cbn [desk_did]; rewrite out_snoc, !app_nil_r; [now destruct e; rewrite app_nil_r|reflexivity]).
    destruct IH as [E U|f q z c r u0 cl k0 m E R X|f r Ha Oc Nr X P|m X].
    + destruct k as [| x [p|] |[|b u] a| |]; try discriminate D; try contradiction. apply WD_none; [now rewrite G|]. cbn [desk_did]. destruct e; [contradiction|..]; now rewrite Ii.
    + eapply WD_whole; [rewrite Ii; exact E|exact R|rewrite G; exact X].
    + destruct k as [| |[|b w] [| |]| |]; try contradiction; discriminate D.
    + eapply WD_hundred. rewrite G. exact X.
Qed.
(** The head of the first response on a connection is that of the first one
    sent, whatever request either end takes it to answer. *)
Lemma first_sim ro e mq m o r0 k0 tl x y r z k : RspOctets rstrict m o r0 k0 -> x ++ y = o ++ tl -> ClientSays ro e mq x (CRead r z k) ->
  rsp_status r0 = rsp_status r /\ fs_sim (rsp_fields r0) (rsp_fields r).
Proof.
  intros O E C. inversion C as [r1 x' c H| | | | |]; subst. inversion H as [x0 maj mi st rs fs x1 bd tr x2 c0 c1 Hh Mj _ _]; subst.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & Nu & Hz).
  pose proof (proj2 (O false) tl) as R1. cbv beta in R1. rewrite <- E in R1. apply (Resp_mono rstrict rlenient (rprofile_le_strict rlenient)) in R1.
  inversion R1 as [x3 maj3 mi3 st3 rs3 fs3 x4 bd3 tr3 x5 c3 c4 Hh3 Mj3 _ _]; subst.
  specialize (Hz (x1 ++ y)). rewrite app_assoc in Hz. destruct (HFGiven.rhead_one _ _ _ _ _ _ _ _ _ _ _ Hh3 Hz) as (_ & Es & _ & Sm & _). split; [exact Es|exact Sm].
Qed.
Lemma desk_attends y svs w c h d i k : stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> attends h d /\ exists z, out_of h = c_all k ++ z.
Proof.
  intros (B & _ & _ & Up & Ds) N D. destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
  destruct (Ds _ _ _ _ _ D N2) as (A & _ & _ & Ao). split; [exact A|]. destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
  destruct (conn_ends _ _ _ _ Ju) as (_ & _ & _ & (z & Z)). exists z. now rewrite <- Ao.
Qed.
(** A response that the proxy has read tells it whether the origin server
    had read the request whole. *)
Theorem heard_tells y svs w c i k h d n r : stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> In (n, r) (c_got k) ->
  hasty_answer r = false <-> exists q, read_there h d q.
Proof.
  intros S N D I. destruct (desk_attends _ _ _ _ _ _ _ _ S N D) as (A & z0 & Z). destruct (read_whole _ _ _ _ _ _ _ _ S N I) as (qs & cl0 & _ & _ & If & Rs).
  assert (Ne : c_all k <> []) by (intros X; rewrite X in Rs; exact (RSFacts.nothing_read _ _ _ _ _ Rs)).
  assert (Out : out_of h <> []) by (rewrite Z; intros X; apply app_eq_nil in X as [X _]; contradiction).
  assert (T : exists z, text_of h d = c_all k ++ z) by (unfold text_of; rewrite Z, <- app_assoc; eauto). destruct T as (z & T).
  destruct (attends_word _ _ A) as [E _|f q z1 c1 r1 u cl k1 more E R X|f r1 Ha Oc Nr X _|more X].
  - exfalso. rewrite T in E. now apply app_eq_nil in E as [E _].
  - rewrite T in X. destruct (reply_good _ _ _ _ _ R) as [Wr _]. inversion Wr; subst; [|match goal with W : Wrote _ _ [] _ _ _ |- _ => destruct (wrote_some _ _ _ _ _ _ W eq_refl) end].
    match goal with O : RspOctets _ _ _ _ _ |- _ => destruct (first_sim _ _ _ _ _ _ _ _ _ _ _ _ _ (wire_ok f _ _ _ _ O) X Rs) as [Q1 Q2] end.
    rewrite <- (hasty_answer_sim _ _ Q1 Q2), hasty_answer_message, (whole_answer _ _ _ _ _ R). split; [|reflexivity]. intros _. exists q. split; [now left|eauto].
  - destruct (Oc post) as (k1 & Oc1); [intros q0 _ E; exact (upload_post _ E)|]. rewrite T in X. rewrite <- (app_nil_r (wire f r1 _)) in X. destruct (first_sim _ _ _ _ _ _ _ _ _ _ _ _ _ (wire_ok f _ _ _ _ Oc1) X Rs) as [Q1 Q2].
    rewrite <- (hasty_answer_sim _ _ Q1 Q2), hasty_answer_message, Ha. split; [discriminate|]. intros (q & _ & z2 & c2 & E). destruct (Nr _ _ _ E).
  - exfalso. rewrite T in X. destruct (first_sim _ _ _ _ _ _ _ _ _ _ _ _ _ (hundred Conditional.s_GET) X Rs) as [Q1 _]. rewrite <- Q1 in If. discriminate If.
Qed.

(** ** What settles it *)
Definition hurried (p : list desk_event * desk) := negb (nilb (text_of (fst p) (snd p))) && no_request (in_of (fst p)).
Lemma hurried_not h d : hurried (h, d) = false -> text_of h d <> [] -> exists q, read_there h d q.
Proof.
  unfold hurried. cbn [fst snd]. intros H T. assert (N : no_request (in_of h) = false) by (destruct (text_of h d); [contradiction|exact H]).
  unfold no_request in N. destruct (server_says _ _ _) as [q z c| | |] eqn:E; try discriminate N. exists q. split; [|eauto].
  unfold has_spoken. unfold text_of in T. destruct (out_of h); [|left; discriminate]. right. destruct d; first [exact I|now destruct T].
Qed.
Lemma hurried_only h d q : read_there h d q -> hurried (h, d) = false.
Proof. intros (_ & z & c & E). unfold hurried, no_request. cbn [fst snd]. rewrite E. apply andb_false_r. Qed.
(** [ok] in two parts: of the connections on which the proxy has read a
    response, by the response; of the others, by what the origin server
    did, which only it knows. *)
Theorem ok_exactly e : Real e -> (ok e <->
  (forall c i k n r, nth_error (w_ups (r_world e)) c = Some (i, k) -> In (n, r) (c_got k) -> hasty_answer r = false) /\
  (forall c i k p, nth_error (w_ups (r_world e)) c = Some (i, k) -> nth_error (y_desks (r_sys e)) c = Some p -> c_got k = [] -> hurried p = false)).
Proof.
  intros Re. pose proof Re as ((u0 & U & C) & S & O & A). split.
  - intros K. assert (W : forall c i k h d, nth_error (w_ups (r_world e)) c = Some (i, k) -> nth_error (y_desks (r_sys e)) c = Some (h, d) -> text_of h d <> [] -> exists q, read_there h d q).
    { intros c i k h d N D T. destruct (hurried (h, d)) eqn:Hu; [|now apply hurried_not]. exfalso.
      apply (hasty_not_ok e c h d Re (nth_lt _ _ _ N) D T); [|exact K]. intros q Rd. rewrite (hurried_only _ _ _ Rd) in Hu. discriminate Hu. }
    split.
    + intros c i k n r N I. destruct S as (B & S'). pose proof (conj B S' : stands _ _ _) as S.
      destruct (nth_error (y_desks (r_sys e)) c) as [[h d]|] eqn:D.
      * apply (heard_tells _ _ _ _ _ _ _ _ _ _ S N D I). apply (W _ _ _ _ _ N D). destruct (desk_attends _ _ _ _ _ _ _ _ S N D) as (_ & z & Z). destruct (read_whole _ _ _ _ _ _ _ _ S N I) as (? & ? & _ & _ & _ & Rs).
        unfold text_of. rewrite Z. intros X. apply app_eq_nil in X as [X _]. apply app_eq_nil in X as [X _]. rewrite X in Rs. exact (RSFacts.nothing_read _ _ _ _ _ Rs).
      * exfalso. pose proof (H_got (r_sys e) _ _ _ _ _ _ N I) as G. destruct (got_said _ _ _ S _ _ _ G) as (? & ? & G2 & _). congruence.
    + intros c i k [h d] N D _. destruct (hurried (h, d)) eqn:Hu; [|reflexivity]. exfalso. assert (T : text_of h d <> []) by (intros X; unfold hurried in Hu; cbn [fst snd] in Hu; rewrite X in Hu; discriminate Hu).
      destruct (W _ _ _ _ _ N D T) as (q & Rd). rewrite (hurried_only _ _ _ Rd) in Hu. discriminate Hu.
  - intros [Hd Un]. apply (proj2 (follows_iff _ _ _ _ _ U C S O)). intros c s e0 I. pose proof (or_true _ _ _ O _ I) as H. inversion H; subst; [|discriminate].
    match goal with N : nth_error (w_ups _) c = Some (?i, ?k), D : nth_error (y_desks _) c = Some (?h, ?d), T : text_of _ _ <> [] |- _ =>
      assert (X : exists q, read_there h d q) by (destruct (c_got k) as [|[n r] l] eqn:G; [exact (hurried_not _ _ (Un _ _ _ _ N D G) T)|apply (heard_tells _ _ _ _ _ _ _ _ n r S N D); [rewrite G; now left|apply (Hd _ _ _ n r N); rewrite G; now left]]);
      destruct X as (q & Rd); exists h, d, q; auto end.
Qed.
(** *** What the near side settles by itself *)
Theorem near_viol e c i k n r : Real e -> nth_error (w_ups (r_world e)) c = Some (i, k) -> In (n, r) (c_got k) -> hasty_answer r = true -> TRObs.Viol Real ok near_run (near_run e).
Proof.
  intros R N I H. split; [exists e; exact (TRObs.actual _ _ e R)|]. intros f [Rf Q] K. apply (ok_exactly _ Rf) in K as [K _].
  assert (E : w_ups (r_world f) = w_ups (r_world e)) by (unfold near_run in Q; congruence). rewrite <- E in N. rewrite (K _ _ _ _ _ N I) in H. discriminate H.
Qed.
Theorem near_safe e : Real e -> st e -> (forall c i k, nth_error (w_ups (r_world e)) c = Some (i, k) -> exists n r, In (n, r) (c_got k)) -> ok e -> TRObs.Safe Real ok st near_run (near_run e).
Proof.
  intros R T All K. split; [exists e; exact (TRObs.actual _ _ e R)|]. intros f [Rf Q]. split; [|exact (near_st _ _ (eq_sym Q) T)].
  assert (E : w_ups (r_world f) = w_ups (r_world e)) by (unfold near_run in Q; congruence). apply (ok_exactly _ R) in K as [K _]. apply (ok_exactly _ Rf). rewrite E. split; [exact K|].
  intros c i k p N _ G. destruct (All _ _ _ N) as (n & r & I). rewrite G in I. destruct I.
Qed.

(** *** What has to be added *)
(** For each connection on which the proxy has read nothing, one bit of the
    origin server's: whether it has answered a request that it has not read
    whole. *)
Definition unheard_bits e := map (fun x => match c_got (snd (fst x)) with [] => hurried (snd x) | _ => false end) (combine (w_ups (r_world e)) (y_desks (r_sys e))).
Lemma nth_combine {A B} (l : list A) : forall (m : list B) c, nth_error (combine l m) c = match nth_error l c, nth_error m c with Some a, Some b => Some (a, b) | _, _ => None end.
Proof. induction l as [|a l IH]; intros [|b m] [|c]; cbn; try reflexivity; [now destruct (nth_error l c)|apply IH]. Qed.
Lemma ok_bits e : Real e -> (ok e <-> (forall c i k n r, nth_error (w_ups (r_world e)) c = Some (i, k) -> In (n, r) (c_got k) -> hasty_answer r = false) /\ ~ In true (unheard_bits e)).
Proof.
  intros R. rewrite (ok_exactly _ R). apply and_iff_compat_l. unfold unheard_bits. split.
  - intros H I. apply in_map_iff in I as ([[i k] p] & E & I). cbn [fst snd] in E. apply In_nth_error in I as (c & N). rewrite nth_combine in N.
    destruct (nth_error (w_ups _) c) as [a|] eqn:Na; [|discriminate N]. destruct (nth_error (y_desks _) c) as [b|] eqn:Nb; [|discriminate N]. injection N as -> ->.
    destruct (c_got k) eqn:G; [|discriminate E]. rewrite (H _ _ _ _ Na Nb G) in E. discriminate E.
  - intros H c i k p N D G. destruct (hurried p) eqn:Hu; [|reflexivity]. destruct H. apply in_map_iff. exists ((i, k), p). cbn [fst snd]. rewrite G. split; [exact Hu|].
    apply (nth_error_In _ c). now rewrite nth_combine, N, D.
Qed.
Theorem bits_enough : TRObs.Enough Real ok st (fun e => (near_run e, unheard_bits e)).
Proof.
  intros e f De Df Q. injection Q as Q1 Q2 Q3 B. assert (N : near_run e = near_run f) by (unfold near_run; congruence).
  split; [|split; [exact (near_st _ _ N)|exact (near_st _ _ (eq_sym N))]]. rewrite (ok_bits _ De), (ok_bits _ Df), Q3, B. reflexivity.
Qed.

(** ** Where the shortage comes from *)
(** With one record at the proxy, two executions differ in nothing but what
    origin servers took and said. *)
Theorem same_but_origins y y' w x : happened y w x -> match x with Ev (RTSys.ETake _ _ _) | Ev (RTSys.ESaid _ _ _) => True | _ => happened y' w x end.
Proof. intros H. destruct H; try exact I; try (econstructor; eassumption). destruct x as [[]| | | | |]; try exact I; try discriminate; now apply H_stop. Qed.
(** The 413 of RS-IV: with the origin servers free to answer early, SD-TR's
    first round calls it a violation from what the user and the proxy know,
    although the response went to the exchange whose request it answers. *)
Theorem early_called : exists e, Real e /\ r_sys e = early_413 /\ st e /\ TRObs.Viol Real ok near_run (near_run e) /\ In (Ev (RTSys.ERelay 0 0)) (r_hist e) /\
  exists s b, In (Ev (RTSys.EFwd 0 0 s b)) (r_hist e).
Proof.
  destruct (hasty_reached early_413 (or_introl eq_refl)) as (Ha & (svs & w & p & Fa & R) & H). destruct (H _ _ _ Fa R) as (_ & K & D & Rl & Fw).
  exists (Run early_413 svs w p). split; [exact R|]. split; [reflexivity|]. split; [exact D|]. split; [|split; [exact Rl|exact Fw]].
  pose proof (or_true _ _ _ (proj1 (proj2 (proj2 R))) _ Rl) as Hr. destruct (relay_got _ _ _ (proj1 (proj2 R)) _ _ Hr) as (k & [n r] & N & I).
  destruct (ha_desk _ Ha) as (h & d & Dk & T & Nr).
  apply (near_viol _ 0 0 k n r R N I). destruct (hasty_answer r) eqn:E; [reflexivity|]. exfalso. apply (heard_tells _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 R)) N Dk I) in E as (q & _ & z & cl & E). exact (Nr _ _ _ E).
Qed.

(** ** The two notions of the near side *)
(** [RSStatusEx.near] is of the programs' states, [near_run] of a history.
    One execution can have two histories, so the first does not give the
    second. *)
Lemma through_near y w1 w2 svs : w_srv w1 = w_srv w2 -> w_ups w1 = w_ups w2 -> Through y svs w1 -> Through y svs w2.
Proof. unfold Through. intros -> ->. auto. Qed.
Lemma verdicts_part u0 y s1 w1 s2 w2 : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> y_desks y = [] -> stands y s1 w1 -> RSFate.Kept w1 -> TSafe J11 (both_hops (side y) w1 s1) ->
  stands y s2 w2 -> RSFate.Kept w2 -> TGap J11 (both_hops (side y) w2 s2) ->
  exists e f, Real e /\ Real f /\ RSStatusEx.near (r_sys e) = RSStatusEx.near (r_sys f) /\ near_run e <> near_run f.
Proof.
  intros U C D S1 K1 V1 S2 K2 V2. destruct (real_exists _ _ _ _ U C S1) as (p1 & R1). destruct (real_exists _ _ _ _ U C S2) as (p2 & R2).
  exists (Run y s1 w1 p1), (Run y s2 w2 p2). split; [exact R1|]. split; [exact R2|]. split; [reflexivity|]. unfold near_run. cbn [r_sys r_world]. intros Q.
  assert (N : s1 = [] /\ s2 = []) by (split; [pose proof (be_count _ _ (proj1 S1)) as L|pose proof (be_count _ _ (proj1 S2)) as L]; rewrite D in L; [now destruct s1|now destruct s2]). destruct N as [-> ->].
  apply (stands_exact _ _ _ S1 K1) in V1. apply (stands_gap _ _ _ S2 K2) in V2. apply V2. exact (through_near _ w1 w2 _ ltac:(congruence) ltac:(congruence) V1).
Qed.
Theorem near_not_near_run : exists e f, Real e /\ Real f /\ RSStatusEx.near (r_sys e) = RSStatusEx.near (r_sys f) /\ near_run e <> near_run f.
Proof.
  destruct RSTwoWays.two_ways as (U & C & (s1 & w1 & S1 & K1 & V1) & (s2 & w2 & S2 & K2 & V2)). destruct told_facts as (_ & _ & _ & _ & _ & D).
  exact (verdicts_part _ _ _ _ _ _ U C D S1 K1 V1 S2 K2 V2).
Qed.
