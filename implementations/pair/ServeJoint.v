(** * DELTA-D2-C1 (file ServeJoint): what an origin does with an attempt, in the
      joint executions

    [NgxServe] in [ChunkWorld.phist_any], the executions of D2-B: clients that
    send any octets, refusals, bodies in chunks, many attempts.  So nothing
    here is about one configuration of the origin.

    The origin by itself (D2-25):
    - [one_moves]: a step is of one origin, or it changes none;
    - [may_wait]: what an origin can do at one moment it can do at each later
      one, if it did nothing in between, whatever the clients and nginx did.
      So it can stand still at any place, for any number of steps of the
      others, and go on from there;
    - [may_hang]: and it need not go on: each execution has longer ones in
      which nothing more happens.  Nothing here says that a request is ever
      read to its end or answered;
    - [goes_on_alone]: so too when nginx has given the attempt up and closed
      the connection.  The connection stays as it was left, and the origin
      reads, answers or ends by its own steps;
    - [reads_on]: what the origin read of an attempt only grows.

    Who is who (D2-26):
    - [handled]: the request that a handler of the origin has is an attempt of
      nginx on this connection, with the same number, and octets of it have
      come: known from the head on, not only when the body was read;
    - [refused]: the same of a request that is refused.

    What a front part of an execution says for SD 2.2 (D2-28):
    - [made_once]: each response of an origin was made in one step;
    - [made_for]: in that step the request that it is for was an attempt on
      this connection, for one request of one client, and had begun to arrive;
    - [never_before]: so, at each moment, no origin has a response to a request
      that nginx had not begun to write.  [FSTake.Soon_at] asks about the
      moment when nginx writes an octet to the client, and from what it took
      it: this is one of the facts for that, and not the judgement;
    - [late_unused]: a response to an attempt that was given up, made at any
      time, is the source of no answer: no [made_by] with [Passed] has it.
      This is what the model registers as passed on.  That each octet of an
      answer was taken from where the registers say is DELTA-O70.

    That the response which nginx took is the one that the origin made for the
    same number is not proved here: it is [UpOuter.responses_same] in
    implementations/whole/ (DELTA-O73-A).
    No conclusion on desynchronisation.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyChunk.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree.
From DMJoint Require RefusedReads PartRead.
From IVPair Require Import ClientRun PoolView PoolLoans PoolWorld PoolLinked PoolMade RefuseWorld PoolChunk ChunkWorld ChunkFacts TryConn TryBook TryFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Module NV := DMNginx.NgxServe.

Section WORLD.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation Open_ := (Basic_o cd1 cd2 hostv).
Local Abbreviation hist := (phist_any cd1 cd2 hostv).
Local Abbreviation Step := (pstep_any cd1 cd2 hostv).
Local Abbreviation Trun := (trun cd1 (zs hostv)).

(** ** The origin by itself (D2-25) *)
Theorem one_moves w w' : Step w w' -> w_or w' = w_or w \/
  (w_px w' = w_px w /\ w_ev w' = w_ev w /\ w_cl w' = w_cl w /\ exists c, NB.body_step cd2 (w_or w c) (w_or w' c) /\ forall d, d <> c -> w_or w' d = w_or w d).
Proof.
  intros [ev cl _|k p' _ _ _ _|c u o' _ S _]; cbn [w_or w_px w_ev w_cl]; auto. right. do 3 (split; [reflexivity|]). exists c. rewrite put_at. split; [exact S|]. intros d N. now apply put_off.
Qed.
Lemma or_moves w w' c : Step w w' -> w_or w' c = w_or w c \/ NB.body_step cd2 (w_or w c) (w_or w' c).
Proof. intros S. destruct (one_moves _ _ S) as [->|(_ & _ & _ & d & B & O)]; [auto|]. destruct (Nat.eq_dec c d) as [->|N]; [auto|left; exact (O _ N)]. Qed.
Lemma con_later h M n m c u : hist h M -> n <= m -> m <= M -> con (h n) c = Some u -> exists u', con (h m) c = Some u' /\ XF.UOn u u'.
Proof.
  intros H Le Lm E. induction Le as [|m Le IH]; [exists u; split; [exact E|apply XF.uon_refl]|]. destruct (IH ltac:(lia)) as (v & Ev & On).
  destruct (Hist.hi_step _ _ _ _ H m ltac:(lia)) as [ev cl _|k p' S _ _ _|d x o' _ _ _]; cbn [w_px]; try (exists v; auto; fail).
  pose proof (con_goes_c cd1 hostv (h m) k p' c S) as Q. rewrite Ev in Q. destruct Q as (v' & E' & On'). exists v'. split; [exact E'|exact (uon_trans _ _ _ On On')].
Qed.
(** An origin can take a step: the octets that it asks for are written. *)
Definition Can_step (w : world) (c : nat) (o' : D.st) : Prop := exists u, con w c = Some u /\ NB.body_step cd2 (w_or w c) o' /\ exists r, starts r (X.u_wire u) /\ D.covers_down o' r.
Lemma can_step w c o' : Can_step w c o' -> Step w (World (w_ev w) (w_cl w) (w_px w) (put c o' (w_or w))).
Proof. intros (u & E & S & C). exact (CaOrigin _ _ _ w c u o' E S C). Qed.
Theorem may_wait h M n m c o' : hist h M -> n <= m -> m <= M -> w_or (h m) c = w_or (h n) c -> Can_step (h n) c o' -> Can_step (h m) c o'.
Proof.
  intros H Le Lm E (u & U & S & r & (z & Ez) & Cv). destruct (con_later _ _ _ _ _ _ H Le Lm U) as (u' & U' & On). destruct (XF.uo_wire _ _ On) as (x & Ex). exists u'. split; [exact U'|]. split; [rewrite E; exact S|]. exists r. split; [|exact Cv]. exists (z ++ x). rewrite Ex, Ez. symmetry; apply app_assoc.
Qed.
Theorem may_hang h M N : hist h M -> M <= N -> exists h', hist h' N /\ (forall n, n <= M -> h' n = h n) /\ forall n, M <= n -> h' n = h M.
Proof.
  intros [I St] L. exists (fun n => h (Nat.min n M)). split; [split; [rewrite Nat.min_0_l; exact I|]|split; [intros n Ln; f_equal; lia|intros n Ln; f_equal; lia]].
  intros n _. destruct (Nat.lt_ge_cases n M) as [Q|Q]; [rewrite !Nat.min_l by lia; exact (St n Q)|]. rewrite !Nat.min_r by lia. destruct (h M) as [ev cl px or]. apply (CaClient cd1 cd2 hostv (World ev cl px or) ev cl). intros k. exists []. symmetry. apply app_nil_r.
Qed.
(** The proxy gave the attempt up and closed the connection; the origin did not
    move since. What it could do before, it still can. *)
Theorem goes_on_alone h M n m L T c j k i f o' : hist h M -> n <= m -> m <= M -> Trun (w_px (h n)) L T -> In (End c j k i f) T -> f <> FDone -> w_or (h m) c = w_or (h n) c -> Can_step (h n) c o' ->
  con (h m) c = con (h n) c /\ (exists u, con (h m) c = Some u /\ X.u_open u = false) /\ Can_step (h m) c o'.
Proof.
  intros H Le Lm R I Nf E C. pose proof (lost_still cd1 cd2 hostv h M n m L T c j k i f H Le Lm R I Nf) as Q. split; [exact Q|]. split; [|exact (may_wait _ _ _ _ _ _ H Le Lm E C)].
  destruct (end_says _ _ _ _ _ R _ _ _ _ _ I) as (_ & u & U & Z). exists u. rewrite Q. split; [exact U|]. destruct f; [contradiction|..]; apply Z.
Qed.
Theorem reads_on h M n m c j : hist h M -> n <= m -> m <= M -> NV.rank (NV.reading_of (w_or (h n) c) j) <= NV.rank (NV.reading_of (w_or (h m) c) j).
Proof.
  intros H Le Lm. induction Le as [|m Le IH]; [lia|]. specialize (IH ltac:(lia)). destruct (or_moves _ _ c (Hist.hi_step _ _ _ _ H m ltac:(lia))) as [->|S]; [exact IH|]. pose proof (NV.reading_up _ _ _ j S). lia.
Qed.
(** nginx and the clients change nothing of what an origin has read or made. *)
Corollary not_by_others w w' c : Step w w' -> w_px w' <> w_px w \/ w_cl w' <> w_cl w -> forall j, NV.reading_of (w_or w' c) j = NV.reading_of (w_or w c) j /\ D.s_resp (w_or w' c) = D.s_resp (w_or w c).
Proof. intros S Ne j. destruct (one_moves _ _ S) as [->|(P & _ & C & _)]; [auto|destruct Ne; contradiction]. Qed.

(** ** Who is who (D2-26) *)
Lemma text_some w c j a k : Open_ w -> Attempt w c j a k -> 0 < length (X.a_text a).
Proof. intros B (u & U & A & _). destruct (body_asked _ _ _ _ _ _ _ (bo_px _ _ _ _ B) U A) as (k1 & _ & As). exact (text_nonempty _ _ _ _ As). Qed.
Lemma arrived_some o (a : X.att) : 0 < length (X.a_text a) -> X.a_beg a < length (D.s_got o) -> at_origin o a <> [].
Proof. intros L G E. apply (f_equal (@length Z)) in E. unfold at_origin in E. rewrite length_firstn, length_skipn in E. cbn in E. lia. Qed.
(** From the requests as one connection has them, to the attempts. *)
Lemma twin_attempt w c j b : Open_ w -> nth_error (asked (twin (w_px w) c)) j = Some b -> exists a k, Attempt w c j a k /\ X.a_beg b = X.a_beg a /\ X.a_text b = X.a_text a.
Proof.
  intros B E. destruct (con w c) as [u|] eqn:U; [|unfold asked, twin in E; cbn [X.p_cs] in E; rewrite U in E; destruct j; discriminate E]. rewrite (twin_asked _ _ _ U), renum_nth in E. destruct (nth_error (X.u_att u) j) as [a|] eqn:A; [|discriminate E]. injection E as <-.
  destruct (attempt_known _ _ _ w c u j a B U A) as (k & At). exists a, k. auto.
Qed.
Theorem handled w c o : Open_ w -> Sendable hostv (w_px w) -> NR.wide_run cd2 (sized_step cd2) (w_or w c) -> D.s_cur (w_or w c) = Some o -> D.o_hand o = true ->
  exists a k, Attempt w c (D.now (w_or w c)) a k /\ at_origin (w_or w c) a <> [].
Proof.
  intros B Do W Eo Hh. set (s := w_or w c) in *. assert (Nc : ~ NR.Closing s) by (intros (o1 & E1 & H1 & _); congruence). pose proof (open_run _ _ W Nc) as R. destruct (D.o_left o) eqn:Lf.
  - destruct (PartRead.sent_handed hostv cd2 _ _ _ Ct2 (body_sends _ _ _ Ct1 Nh w c B Do) R Eo Lf Hh) as (b & q & x & y & Eb & _ & _ & [Q1 (Q2 & Q3) (Q4 & _) _]). destruct (twin_attempt _ _ _ _ B Eb) as (a & k & At & Be & Te). unfold D.now. rewrite Eo, Lf. exists a, k. split; [exact At|]. apply arrived_some; [exact (text_some _ _ _ _ _ B At)|unfold s; lia].
  - unfold D.now. rewrite Eo, Lf. destruct (NC.bo_late _ (NC.body_forms _ _ (NB.body_client_run _ _ (bo_or _ _ _ _ B c))) _ Eo Hh) as (at0 & _ & _ & H). destruct (H Lf) as (ls & l & El & _). fold s in El. rewrite El, length_app. cbn [length]. replace (pred (length ls + 1)) with (length ls) by lia.
    assert (En : nth_error (D.s_lives (w_or w c)) (length ls) = Some l) by (fold s; rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct (read_arrived cd1 cd2 hostv Ct1 Ct2 Nh w c _ l B Do En) as (a & k & u & At & _ & Ar & _). exists a, k. split; [exact At|]. fold s in Ar. rewrite Ar. pose proof (text_some _ _ _ _ _ B At) as Lt. intros E. apply (f_equal (@length Z)) in E. unfold D.octz in E. rewrite length_map in E. cbn in E. lia.
Qed.
(** A request that the origin refuses in the step to [s2]. *)
Theorem refused w c s2 : Open_ w -> Sendable hostv (w_px w) -> NR.wide_run cd2 (sized_step cd2) (w_or w c) -> NR.last cd2 (w_or w c) s2 -> exists a k, Attempt w c (D.now (w_or w c)) a k /\ at_origin (w_or w c) a <> [].
Proof.
  intros B Do W La. destruct (NR.last_at _ _ _ La) as (_ & o & Eo & Lf & _ & Sn & _ & _ & _ & _ & _ & Nw & _). set (s := w_or w c) in *. assert (Nc : ~ NR.Closing s) by (intros (o1 & E1 & _ & _ & S1 & _); congruence). pose proof (open_run _ _ W Nc) as R.
  pose proof (body_sends _ _ _ Ct1 Nh w c B Do) as [(qs & Fq) Bg (z & Ew) _]. fold s in Ew. pose proof (texts_read _ _ _ Fq) as Os. set (os := map X.a_text (asked (twin (w_px w) c))) in *. rewrite Nw. set (i := length (D.s_lives s)) in *.
  assert (Op : exists g, zs (concat (skipn i os)) = g ++ z /\ g <> []).
  { destruct Ct2 as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. destruct (RefusedReads.origin_open on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os qs Os s z o R Ew Eo Lf) as (K & R0 & q & t0 & Fr & Er & St & Rl).
    exists (got (c_ph t0)). split; [exact Er|]. intros G. inversion La as [s0 s3 cz hd nine kp bg at0 tb nx out g w0 t ls E F h b r Rf _ _ _ _ _ _ _ Es|s0 v kp bg at0 tb nx out g w0 t ls E F h b Ph Es]; rewrite <- Es in Eo; cbn [D.s_cur] in Eo; injection Eo as <-; cbn [D.o_c] in Rl.
    - exact (RefusedReads.empty_no V Call Disp PCall KR IR BR CR K0 Expects K R0 q s0 s3 t0 cz hd nine Fr St Rl G Rf).
    - pose proof (IVLife.NgxEntry.sr_ph _ _ _ Rl) as Pr. rewrite Ph in Pr. destruct (c_ph t0) as [| | | | | | |et] eqn:Et; cbn [IVLife.NgxEntry.prel] in Pr; try contradiction Pr. destruct et as [| |w1| | | | | |]; try discriminate Pr. cbn [got] in G. subst w1.
      destruct (RefusedReads.nine_star V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ R0 q Fr) [] Et) as [Q|(c0 & k & ver & L & _ & Ec)]; [discriminate Q|]. destruct (line_continuity c0 k ver [] L) as (_ & V1 & _). rewrite Ec in V1. vm_compute in V1. discriminate V1. }
  destruct Op as (g & Er & Ng). assert (Sg : D.s_got s = zs (concat (firstn i os)) ++ g).
  { rewrite <- (firstn_skipn i os), concat_app in Ew. unfold ReqLineStep.zs in Ew, Er. rewrite map_app, Er, app_assoc in Ew. apply app_inv_tail in Ew. symmetry. exact Ew. }
  destruct (nth_error (asked (twin (w_px w) c)) i) as [b|] eqn:Eb.
  - destruct (twin_attempt _ _ _ _ B Eb) as (a & k & At & Be & _). exists a, k. split; [exact At|]. apply arrived_some; [exact (text_some _ _ _ _ _ B At)|]. fold s. rewrite <- Be, (Bg _ _ Eb), Sg. fold os. unfold HapFwdObs.place. cbn [fst]. rewrite xlen_concat, length_app. unfold ReqLineStep.zs. rewrite length_map. destruct g; [contradiction|cbn; lia].
  - exfalso. apply nth_error_None in Eb. assert (Lo : length os = length (asked (twin (w_px w) c))) by apply length_map. rewrite skipn_all2 in Er by lia. symmetry in Er. apply app_eq_nil in Er as (Q & _). contradiction.
Qed.

(** ** What is there for SD 2.2 at each moment (D2-28) *)
Lemma attempt_stays h M n m c j a k : hist h M -> n <= m -> m <= M -> Attempt (h n) c j a k -> Attempt (h m) c j a k.
Proof.
  intros H Le Lm At. induction Le as [|m Le IH]; [exact At|]. destruct (IH ltac:(lia)) as (u & U & A & W). destruct (Hist.hi_step _ _ _ _ H m ltac:(lia)) as [ev cl _|p p' S _ _ _|d x o' _ _ _]; try (exists u; auto; fail).
  pose proof (con_goes_c cd1 hostv (h m) p p' c S) as Q. rewrite U in Q. destruct Q as (v & V & On). exists v. cbn [w_px after m_cs m_who]. split; [exact V|]. split; [exact (more_nth _ _ _ _ (XF.uo_att _ _ On) A)|]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact W.
Qed.
Lemma arrived_stays s s' (a : X.att) : NgxFacts.Onward s s' -> at_origin s a <> [] -> at_origin s' a <> [].
Proof.
  intros O N E. apply N. destruct (NgxFacts.on_got _ _ O) as (x & G). unfold at_origin in *. rewrite G, skipn_app, firstn_app in E. apply app_eq_nil in E. apply E.
Qed.
Lemma more_resp h M n m c : hist h M -> n <= m -> m <= M -> exists x, D.s_resp (w_or (h m) c) = D.s_resp (w_or (h n) c) ++ x.
Proof.
  intros H Le Lm. induction Le as [|m Le IH]; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (or_moves _ _ c (Hist.hi_step _ _ _ _ H m ltac:(lia))) as [->|S]; [eauto|]. destruct (NV.made_at _ _ _ S) as [->|(y & -> & _)]; [eauto|]. exists (x ++ [y]). rewrite E. symmetry; apply app_assoc.
Qed.
(** One step made it, and no other. *)
Theorem made_once h M c i e : hist h M -> nth_error (D.s_resp (w_or (h M) c)) i = Some e -> exists n, n < M /\ length (D.s_resp (w_or (h n) c)) = i /\ D.s_resp (w_or (h (S n)) c) = D.s_resp (w_or (h n) c) ++ [e] /\
  NB.body_step cd2 (w_or (h n) c) (w_or (h (S n)) c) /\ forall m, m <= M -> ((exists f, nth_error (D.s_resp (w_or (h m) c)) i = Some f) <-> n < m).
Proof.
  intros H. assert (Go : forall N, N <= M -> nth_error (D.s_resp (w_or (h N) c)) i = Some e -> exists n, n < N /\ length (D.s_resp (w_or (h n) c)) = i /\ D.s_resp (w_or (h (S n)) c) = D.s_resp (w_or (h n) c) ++ [e] /\ NB.body_step cd2 (w_or (h n) c) (w_or (h (S n)) c)).
  { induction N as [|N IH]; intros L E; [rewrite (proj2 (Hist.hi_start _ _ _ _ H)) in E; destruct i; discriminate E|]. destruct (nth_error (D.s_resp (w_or (h N) c)) i) as [f|] eqn:Ef.
    - destruct (more_resp h M N (S N) c H ltac:(lia) L) as (x & Ex). rewrite Ex, nth_error_app1 in E by (apply nth_error_Some; congruence). destruct (IH ltac:(lia) ltac:(congruence)) as (n & Ln & Z). exists n. split; [lia|exact Z].
    - apply nth_error_None in Ef. destruct (or_moves _ _ c (Hist.hi_step _ _ _ _ H N ltac:(lia))) as [Q|S]; [rewrite Q in E; apply nth_error_None in Ef; congruence|]. destruct (NV.made_at _ _ _ S) as [Q|(y & Q & _)]; [rewrite Q in E; apply nth_error_None in Ef; congruence|].
      pose proof E as E0. rewrite Q, nth_error_app2 in E0 by exact Ef. destruct (i - length (D.s_resp (w_or (h N) c))) as [|z] eqn:Z; [|destruct z; discriminate E0]. injection E0 as ->. exists N. split; [lia|]. split; [lia|auto]. }
  intros E. destruct (Go M (le_n _) E) as (n & Ln & Le & Sn & S). exists n. do 4 (split; [assumption|]). intros m Lm. split.
  - intros (f & F). destruct (Nat.lt_ge_cases n m) as [Q|Q]; [exact Q|exfalso]. destruct (more_resp h M m n c H Q ltac:(lia)) as (x & Ex). assert (i < length (D.s_resp (w_or (h m) c))) by (apply nth_error_Some; congruence). rewrite Ex, length_app in Le. lia.
  - intros Q. exists e. destruct (more_resp h M (Datatypes.S n) m c H Q Lm) as (x & Ex). rewrite Ex, Sn, <- app_assoc, nth_error_app2, <- Le, Nat.sub_diag by lia. reflexivity.
Qed.
(** It is for an attempt on this connection that had begun to arrive. *)
Theorem made_for h M n c x : hist h M -> n < M -> Sendable hostv (w_px (h n)) -> D.s_resp (w_or (h (S n)) c) = D.s_resp (w_or (h n) c) ++ [x] ->
  exists a k u, Attempt (h n) c (D.e_no x) a k /\ con (h n) c = Some u /\ at_origin (w_or (h n) c) a <> [] /\ on_wire u a <> [] /\ X.a_no a < length (D.s_lives (side (h n) k)).
Proof.
  intros H L Do E. pose proof (basic_any _ _ _ _ _ n H (Nat.lt_le_incl _ _ L)) as B. destruct (or_moves _ _ c (Hist.hi_step _ _ _ _ H n L)) as [Q|S]; [rewrite Q in E; destruct (NV.no_add _ _ E)|]. destruct (NV.made_at _ _ _ S) as [Q|(y & Q & No & Who)]; [rewrite Q in E; destruct (NV.no_add _ _ E)|].
  rewrite Q in E. apply app_inv_head in E. injection E as ->. pose proof (origin_old_any _ _ _ Ct1 Ct2 Nh _ _ _ c H (Nat.lt_le_incl _ _ L) Do) as W.
  assert (G : exists a k, Attempt (h n) c (D.now (w_or (h n) c)) a k /\ at_origin (w_or (h n) c) a <> []) by (destruct Who as [(o & Eo & Hh)|La]; [exact (handled _ _ _ B Do W Eo Hh)|exact (refused _ _ _ B Do W La)]).
  destruct G as (a & k & At & Ar). rewrite No. pose proof At as (u & U & A & Wk). exists a, k, u. do 3 (split; [assumption|]). split; [|exact (lent_read _ _ _ _ _ _ _ _ (bo_px _ _ _ _ B) U A Wk)].
  destruct (attempt_lines cd1 cd2 hostv _ _ _ _ _ u B At U) as (_ & (z & Z) & _). intros O. rewrite O in Z. cbn in Z. symmetry in Z. apply app_eq_nil in Z as (Z & _). contradiction.
Qed.
Theorem never_before h M n c e : hist h M -> n <= M -> Sendable hostv (w_px (h n)) -> In e (D.s_resp (w_or (h n) c)) ->
  exists a k u, Attempt (h n) c (D.e_no e) a k /\ con (h n) c = Some u /\ at_origin (w_or (h n) c) a <> [] /\ on_wire u a <> [].
Proof.
  intros H L Do I. apply In_nth_error in I as (i & I). assert (Hn : hist h n) by (destruct H as [I0 St]; split; [exact I0|intros j Lj; apply St; lia]). destruct (made_once _ _ _ _ _ Hn I) as (g & Lg & _ & E & _ & _).
  pose proof (sendable_front_any _ _ _ _ _ _ _ H (Nat.lt_le_incl _ _ Lg) L Do) as Dg. destruct (made_for _ _ _ _ _ Hn Lg Dg E) as (a & k & _ & At & _ & Ar & _). pose proof (attempt_stays _ _ _ _ _ _ _ _ Hn (Nat.lt_le_incl _ _ Lg) (le_n _) At) as At'.
  assert (Ar' : forall m, g <= m -> m <= n -> at_origin (w_or (h m) c) a <> []).
  { intros m Le. induction Le as [|m Le IH]; intros Lm; [exact Ar|]. destruct (or_moves _ _ c (Hist.hi_step _ _ _ _ Hn m ltac:(lia))) as [->|S]; [apply IH; lia|]. exact (arrived_stays _ _ _ (NB.body_onward _ _ _ S) (IH ltac:(lia))). }
  specialize (Ar' n ltac:(lia) (le_n _)). pose proof At' as (u & U & _). exists a, k, u. do 3 (split; [assumption|]). destruct (attempt_lines cd1 cd2 hostv _ _ _ _ _ u (basic_any _ _ _ _ _ n H L) At' U) as (_ & (z & Z) & _). intros O. rewrite O in Z. cbn in Z. symmetry in Z. apply app_eq_nil in Z as (Z & _). contradiction.
Qed.
Theorem late_unused h M n m L T c j k i f : hist h M -> n <= m -> m <= M -> Trun (w_px (h n)) L T -> In (End c j k i f) T -> f = FAgain \/ f = FOwn -> forall k' i' x, ~ made_by (h m) k' i' (Passed c x j).
Proof.
  intros H Le Lm R I F. destruct (book_grows cd1 cd2 hostv _ _ _ _ _ _ H Le Lm R) as (L' & T' & R'). exact (given_up_no_source cd1 cd2 hostv _ _ _ _ _ _ _ _ (basic_any _ _ _ _ _ m H Lm) R' (in_or_app _ _ _ (or_introl I)) F).
Qed.
(** Nothing else is needed for the next request of a connection: the origin
    looks at it only when it has read the one before to its end. *)
Theorem later_waits h M n c i j : hist h M -> n <= M -> i < j -> NV.reading_of (w_or (h n) c) j <> NV.RNot -> NE.OriginRequestCompleted (w_or (h n) c) i.
Proof. intros _ _ L N. apply NV.whole_is. exact (NV.next_needs_whole _ _ _ L N). Qed.
End WORLD.
