(** What the origin server's program has read, on the record of the machine
    behind it (RS23, RS24).

    [RefSeat] puts a run of HF's machine behind each origin server of the
    closed system, with the same octets.  It does not say that a request
    which the program read whole is on the machine's record as read.  Here
    the same run is followed with that: [recorded].  The condition is about
    the program alone: it has begun to answer, and its own reader finds a
    whole request in the octets that it had ([read_there]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RSer H1Ser SpRun HFContext HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFLimits HFExpectConn HFInterleave HFProxy HFClientRead HFClientConn HFConn HFPipe.
From FvHttp Require Import RefClient RefOutbound RefTransport RefPolicy RefServer RefRender RefLife RefTimed RefVerdict RefTrace RefWalk RefOriginRun RefDesk RefSeat.
From FvHttp Require Import RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require RefUser XOneH13 RSH1 Limits.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The reading of the program *)
(** Whether a request is read whole does not depend on how the connection
    stands. *)
Lemma reads_anyway p e e' x q z c : server_says p e x = SRead q z c -> server_says p e' x = SRead q z c.
Proof. unfold server_says. destruct (spec p x); [auto|discriminate|]. destruct e; try discriminate; destruct (blank x); discriminate. Qed.
Definition has_spoken h k := out_of h <> [] \/ match k with Putting _ _ | Over => True | _ => False end.
(** The program has read [q] whole and has begun to answer. *)
Definition read_there h k q := has_spoken h k /\ exists z c, server_says reader EOpen (in_of h) = SRead q z c.
Theorem read_one h k q q' : read_there h k q -> read_there h k q' -> q = q'.
Proof. intros (_ & z & c & E) (_ & z' & c' & E'). congruence. Qed.
Record recorded h k s : Prop := {
  rc_fresh : ~ has_spoken h k -> s_log s = [] /\ match k with Look _ x _ | Await x _ => x = in_of h | _ => True end;
  rc_took : forall q, nth_error (s_log s) 0 = Some (Took q) -> read_there h k q;
  rc_read : forall q, read_there h k q -> nth_error (s_log s) 0 = Some (Took q) /\ RSH1.has_final (nth 0 (s_said s) []) = true;
  rc_text : match k with Putting w _ => out_of h ++ w <> [] | _ => True end }.
Lemma recorded_open : recorded [] desk_open sfresh.
Proof.
  constructor; [now split| |intros q ([N|[]] & _); now destruct N|exact I]. intros q N. discriminate N.
Qed.
(** Nothing new on the record, and the program has spoken before and after. *)
Lemma recorded_same h k s h' k' s' : recorded h k s -> has_spoken h k -> has_spoken h' k' -> in_of h' = in_of h -> s_log s' = s_log s -> s_said s' = s_said s ->
  match k' with Putting w _ => out_of h' ++ w <> [] | _ => True end -> recorded h' k' s'.
Proof.
  intros [_ T R _] S S' I L Sd X. constructor; [contradiction| | |exact X]; intros q; unfold read_there; rewrite I, L, ?Sd.
  - intros N. exact (conj S' (proj2 (T _ N))).
  - intros [_ E]. exact (R _ (conj S E)).
Qed.
Lemma spoken_dec h k : has_spoken h k \/ ~ has_spoken h k.
Proof. unfold has_spoken. destruct (out_of h); [|left; left; discriminate]. destruct k; first [left; right; exact I|right; intros [N|N]; [now destruct N|exact N]]. Qed.
Lemma spoken_out h k : (forall w a, k <> Putting w a) -> k <> Over -> has_spoken h k -> out_of h <> [].
Proof. intros A B [N|N]; [exact N|]. destruct k; try destruct N; [destruct (A _ _ eq_refl)|now destruct B]. Qed.

(** ** The answer of the program, on the record *)
Lemma reply_high q cl r w k : reply q cl = (r,w,k) -> k <> CTunnel -> 200 <= rsp_status r.
Proof.
  unfold reply. cbv zeta. destruct (policy q) as [p|]; [intros [= <- _ _] _; destruct p, cl; cbn; lia|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [intros E X; apply (f_equal snd) in E; cbn [snd] in E; congruence|].
  destruct (can_upgrade q); [intros E X; apply (f_equal snd) in E; cbn [snd] in E; congruence|].
  destruct (bytes_eqb (req_method q) s_HEAD); [intros [= <- _ _] _; destruct cl; cbn; lia|].
  destruct (_ && _); intros [= <- _ _] _; destruct cl; cbn; lia.
Qed.
Lemma replies_length l rs u k : Replies l rs u k -> length l = length rs.
Proof. induction 1 as [|l rs v a ws w k _ IH _]; [reflexivity|]. rewrite !length_app, IH. reflexivity. Qed.
Lemma said_length s ss : tended (s :: ss) -> length (s_said s) = s_done s.
Proof.
  intros [W _]. destruct (walk_inv _ _ _ _ W) as [_ D (k & u & _ & P & _) _ _]. apply replies_length in P. rewrite length_firstn in P. lia.
Qed.
(** The exchange that the step finishes is in the group that it writes. *)
Lemma finish_group a z e g o q cl s m : g = [] -> finished (taken a z e [] g o None q cl) s = [(q,m)] -> 200 <= rsp_status m -> RSH1.has_final (nth 0 (s_said s) []) = true.
Proof.
  intros -> F H. unfold finished in F. cbn [taken s_said s_pre pre s_log s_done s_mode length skipn app nth_error] in F. destruct (s_said s) as [|ws rs].
  - destruct (_ && _) in F; [|discriminate F]. destruct cl; discriminate F.
  - cbn in F. injection F as F. cbn [nth]. apply existsb_exists. exists m. split; [|now apply Nat.leb_le].
    destruct ws as [|r ws] using rev_ind; [cbn in F; subst m; cbn in H; lia|]. rewrite last_last in F. subst r. apply in_elt.
Qed.
Lemma disconnect_unread d e x q z c : run_server d e x None = Disconnect -> server_says reader e x <> SRead q z c.
Proof.
  unfold run_server, drive_with, server. intros D E. rewrite E in D. unfold dispatch in D. destruct (reply q (connection_close q c)) as [[r u] k]. destruct k; cbn in D; match type of D with (if ?b then _ else _) = _ => destruct b end; try discriminate D; destruct (connection_close q c); discriminate D.
Qed.
Lemma some_text m u r k : RspOctets rstrict m u r k -> u <> [].
Proof.
  intros O ->. pose proof (proj2 (O false) []) as R. cbn [app] in R. inversion R as [? ? ? ? ? ? ? ? ? ? ? ? H _ _ _]; subst. destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & E & N & _). symmetry in E. apply app_eq_nil in E as [E _]. contradiction.
Qed.

(** ** The steps of a seat *)
Definition further full h k s past s' past' := seated full h k s' past' /\ onward s past s' past' /\ recorded h k s'.
Theorem decides_recorded full t k s past d : seated full t k s past -> recorded t k s -> exists s' past', further full t (desk_decide d k) s past s' past'.
Proof.
  intros H Rc. unfold further. destruct H as [x e l g past rest At T I Ta On|x l g past rest At T I Ta On D|w x e l g past rest At T I Ta On|w s past T A O L W On|s past T A O W On]; cbn [desk_decide].
  - unfold run_server. destruct (drive_with (timestamp d) e x None) as [|w n|] eqn:D.
    + pose proof (timed_end _ _ _ _ D). subst e. exists (cursor (in_of t) x EOpen l g (out_of t) None),past. split; [|split; [apply onward_refl|]]; [econstructor; eauto; now apply (pull_independent (timestamp d))|].
      destruct Rc as [Fr Tk Rd _]. constructor; [exact Fr|exact Tk|exact Rd|exact Logic.I].
    + assert (Mu : out_of t = []) by (destruct On as [E|(E & _)]; [exact E|subst x; destruct (nothing_said _ _ _ _ D)]).
      assert (Nw : ~ has_spoken t (Look e x None)) by (intros [N|[]]; now apply N).
      destruct (rc_fresh _ _ _ Rc Nw) as [El Ex]. cbn [cursor s_log] in El. subst l.
      assert (Lg : g = []) by (pose proof (said_length _ _ T) as X; cbn [cursor s_said s_done length] in X; now destruct g). subst g.
      (* what is on record when the program has read no whole request *)
      assert (Un : forall k' s', (forall q z c, server_says reader e x <> SRead q z c) -> (forall q, nth_error (s_log s') 0 <> Some (Took q)) -> has_spoken t k' ->
        match k' with Putting w0 _ => out_of t ++ w0 <> [] | _ => True end -> recorded t k' s').
      { intros k' s' Nr Nl Sp Tx. constructor; [contradiction| | |exact Tx].
        - intros q N. destruct (Nl _ N).
        - intros q (_ & z & c & E). rewrite <- Ex in E. destruct (Nr _ _ _ (reads_anyway _ _ e _ _ _ _ E)). }
      destruct (push_does _ _ _ _ _ _ D) as [q _ X|q _ E Pr U|q z c r u E Ow cl A|q z c r u _ E Ow A|st E]; cbn [whole then_].
      * exfalso. apply (still_quiet x q); [|exact X]. exact (tame_head _ _ _ Ta (proj2 (proj1 (proj2 (proj2 X))))).
      * destruct (preview_sound _ _ Pr) as [Hd _].
        destruct (tend_head _ _ _ _ _ _ _ _ At T q eq_refl Hd) as [T1 _].
        assert (O : rser_ok (req_method q) early413 = true).
        { unfold early_upload in U. apply andb_true_iff in U as [_ M]. apply bytes_eqb_eq in M. rewrite M. reflexivity. }
        assert (O' : RspOctets rstrict (req_method q) (rser early413) early413 CClose).
        { pose proof (octets_of _ _ O) as Z. unfold tunnel in Z. destruct (bytes_eqb _ s_CONNECT); exact Z. }
        destruct (early_final (timestamp d) _ _ q early413 (rser early413) T1 eq_refl eq_refl eq_refl eq_refl eq_refl O' eq_refl eq_refl) as (s & T2 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & _).
        { left. exists q,(timestamp d). auto. }
        eexists _,_. split; [exact (ST_last full t _ _ _ T2 S1 S4 S5 S6 ltac:(rewrite Mu; exact (spoken_wire d _ _ _ _ O' ltac:(split; [reflexivity|discriminate]) ltac:(fine))))|]. split; [split; [eexists [s;_]; reflexivity|split; [exact S1|exact S3]]|].
        apply Un; [intros ? ? ? N; congruence|intros q0 N; rewrite S7 in N; discriminate N|right; exact Logic.I|]. rewrite Mu. cbn [app]. exact (some_text _ _ _ _ (wire_ok (timestamp d) _ _ _ _ O')).
      * destruct (emit_answer (timestamp d) _ _ _ _ _ _ _ _ q z c r u At T (or_introl eq_refl) E A) as (s & ss' & g' & T1 & Sh & Fi & P). fold cl in Sh, P. subst ss'.
        destruct (tend_take _ _ _ _ _ _ _ _ _ _ _ At T (or_introl eq_refl) E) as (_ & _ & F1). fold cl in F1.
        assert (Fn : finished (taken (in_of t) z e [] [] (out_of t) None q cl) s = [(q,message (timestamp d) r)]).
        { unfold finished_in in Fi. rewrite !along_step, F1, app_nil_r in Fi. exact (app_inv_head _ _ _ Fi). }
        pose proof (finish_group _ _ _ _ _ _ _ _ _ eq_refl Fn ltac:(rewrite same_status; exact (reply_high _ _ _ _ _ A ltac:(destruct cl; discriminate)))) as Hf.
        destruct (tame_read _ _ _ _ _ _ Ta E) as [_ Z].
        assert (Wt : wire (timestamp d) r u <> []).
        { destruct (reply_good _ _ _ _ _ A) as [Wr _]. inversion Wr; subst; [match goal with Oc : RspOctets _ _ _ _ _ |- _ => exact (some_text _ _ _ _ (wire_ok (timestamp d) _ _ _ _ Oc)) end|match goal with T : Wrote _ _ [] _ _ _ |- _ => destruct (wrote_some _ _ _ _ _ _ T eq_refl) end]. }
        assert (Sp : spoken (out_of t ++ wire (timestamp d) r u)).
        { rewrite Mu. destruct (reply_plain _ _ _ _ _ A ltac:(destruct cl; discriminate)) as [If Kf]. destruct (reply_good _ _ _ _ _ A) as [Wr _]. inversion Wr; subst.
          - match goal with Oc : RspOctets _ _ _ _ _ |- _ => exact (spoken_wire d _ _ _ _ Oc If Kf) end.
          - match goal with T : Wrote _ _ [] _ _ _ |- _ => destruct (wrote_some _ _ _ _ _ _ T eq_refl) end. }
        assert (Yes : forall k' s', s_log s' = [Took q] -> s_said s' = s_said s -> has_spoken t k' -> match k' with Putting w0 _ => out_of t ++ w0 <> [] | _ => True end -> recorded t k' s').
        { intros k' s' L1 L2 Sk Tx. constructor; [contradiction| | |exact Tx]; rewrite L1.
          - intros q0 [= <-]. split; [exact Sk|]. exists z, c. rewrite <- Ex. exact (reads_anyway _ _ _ _ _ _ _ E).
          - intros q0 (_ & z0 & c0 & E0). rewrite <- Ex in E0. apply (reads_anyway _ _ e) in E0. rewrite E in E0. injection E0 as <- _ _. rewrite L2. split; [reflexivity|exact Hf]. }
        destruct cl.
        { destruct Sh as (S1 & S2 & S3 & S4 & S5 & S6 & S7). eexists _,_. split; [exact (ST_last full t _ _ _ T1 S1 S4 S5 S6 Sp)|]. split; [split; [eexists [s;_]; reflexivity|split; [exact S1|exact S3]]|].
          apply Yes; [exact S7|reflexivity|right; exact Logic.I|now rewrite Mu]. }
        apply app_eq_nil in Z as [-> ->].
        subst s. eexists _,_. split; [eapply ST_back; [|exact T1|exact I|now left|auto]|].
        { apply Forall_app. split; [exact At|]. repeat constructor. eauto. }
        split; [split; [eexists [_;_]; reflexivity|split; reflexivity]|]. apply Yes; [reflexivity|reflexivity|right; exact Logic.I|now rewrite Mu].
      * exfalso. exact (still_stays _ _ _ _ (proj1 (tame_read _ _ _ _ _ _ Ta E)) A).
      * destruct (emit_refusal (timestamp d) _ _ _ _ _ _ _ st At T E) as (s & ss' & m & T1 & (S1 & S2 & S3 & S4 & S5 & S6 & S7) & _ & t0 & ->).
        assert (Oc : exists j, RspOctets rstrict Conditional.s_GET (rser (bare_answer st)) (bare_answer st) j /\ spoken (out_of t ++ wire (timestamp d) (bare_answer st) (rser (bare_answer st)))).
        { rewrite Mu. destruct (says_status _ _ _ _ E) as (j & J & Ij). injection J as <-. exists CClose. assert (Oc : RspOctets rstrict Conditional.s_GET (rser (bare_answer st)) (bare_answer st) CClose).
          { destruct Ij as [<-|[<-|[<-|[]]]]; match goal with |- RspOctets _ _ _ ?r _ => exact (octets_of Conditional.s_GET r eq_refl) end. }
          split; [exact Oc|]. apply (spoken_wire d _ _ _ _ Oc); destruct Ij as [<-|[<-|[<-|[]]]]; first [split; [reflexivity|discriminate]|fine]. }
        destruct Oc as (j & Oc & Sp).
        eexists _,_. split; [exact (ST_last full t _ _ _ T1 S1 S4 S5 S6 Sp)|]. split; [split; [exists [s;t0]; reflexivity|split; [exact S1|exact S3]]|].
        apply Un; [intros ? ? ? N; congruence|intros q0 N; rewrite S7 in N; discriminate N|right; exact Logic.I|]. rewrite Mu. cbn [app]. exact (some_text _ _ _ _ (wire_ok (timestamp d) _ _ _ _ Oc)).
    + destruct (close_now _ _ T ltac:(discriminate)) as [T1 _]. eexists _,_. split; [exact (ST_over full t _ _ T1 eq_refl eq_refl eq_refl ltac:(destruct On as [->|(_ & _ & X)]; [now left|exact X]))|split; [split; [eexists [_]; reflexivity|split; reflexivity]|]].
      destruct (spoken_dec t (Look e x None)) as [Sp|Nw]; [now apply (recorded_same _ _ _ _ _ _ Rc Sp); [right|..]|].
      destruct (rc_fresh _ _ _ Rc Nw) as [El Ex]. cbn [cursor s_log] in El. subst l. constructor; [intros N; destruct N; now right|intros q N; discriminate N| |exact Logic.I].
      intros q (_ & z & c & E). rewrite <- Ex in E. destruct (disconnect_unread _ _ _ q z c D (reads_anyway _ _ _ _ _ _ _ E)).
  - eexists _,_. split; [econstructor; eauto|split; [apply onward_refl|exact Rc]].
  - destruct w as [|b w]; cbn [settle]; (eexists _,_; split; [|split; [apply onward_refl|]]); [eapply ST_look; eauto; right; now rewrite app_nil_r in On| |eapply ST_back; eauto|exact Rc].
    pose proof (rc_text _ _ _ Rc) as X. cbn beta iota in X. rewrite app_nil_r in X. now apply (recorded_same _ _ _ _ _ _ Rc); [right|left|..].
  - destruct w as [|b w]; cbn [settle]; [|eexists _,_; split; [econstructor; eauto|split; [apply onward_refl|exact Rc]]].
    destruct (close_now _ _ T ltac:(congruence)) as [T1 _]. eexists _,_. split; [exact (ST_over full t _ _ T1 A O eq_refl ltac:(now rewrite app_nil_r in On))|split; [split; [eexists [_]; reflexivity|split; reflexivity]|]].
    now apply (recorded_same _ _ _ _ _ _ Rc); [right|right|..].
  - eexists _,_. split; [econstructor; eauto|split; [apply onward_refl|exact Rc]].
Qed.
Theorem writes_recorded full t k s past w n : seated full t k s past -> recorded t k s -> desk_next k = DWrite w ->
  exists s' past', further full (t ++ [EvOut (firstn n w)]) (desk_did k (DWrote n)) s past s' past'.
Proof.
  intros H Rc N. unfold further. destruct (in_out t (firstn n w)) as [Ei Eo].
  assert (Nxt : forall k' s', has_spoken t k -> (exists v a, k' = Putting v a /\ firstn n w ++ v = w) -> k = Putting w (match k with Putting _ a => a | _ => Leave end) -> s_log s' = s_log s -> s_said s' = s_said s -> recorded (t ++ [EvOut (firstn n w)]) k' s').
  { intros k' s' Sp (v & a & -> & V) K L1 L2. apply (recorded_same _ _ _ _ _ _ Rc Sp); [right; exact Logic.I|exact Ei|exact L1|exact L2|]. rewrite Eo, <- app_assoc, V. pose proof (rc_text _ _ _ Rc) as X. now rewrite K in X. }
  destruct H as [x e l g past rest At T I Ta On|x l g past rest At T I Ta On D|v x e l g past rest At T I Ta On|v s past T A O L W On|s past T A O W On]; try discriminate; destruct v as [|b v]; try discriminate; injection N as <-; cbn [desk_did].
  - destruct (write_part _ _ (firstn n (b :: v)) (skipn n (b :: v)) T (eq_sym (firstn_skipn _ _)) (or_introl eq_refl)) as [T1 _].
    eexists _,_. split.
    { pose proof (ST_back full (t ++ [EvOut (firstn n (b :: v))]) (skipn n (b :: v)) x e l g) as X. rewrite Ei, Eo in X. eapply X; [exact At|exact T1|exact I|exact Ta|]. rewrite <- app_assoc, firstn_skipn. exact On. }
    split; [split; [eexists [_]; reflexivity|split; reflexivity]|]. apply Nxt; try reflexivity; [right; exact Logic.I|]. eexists _,_. split; [reflexivity|apply firstn_skipn].
  - destruct (write_part _ _ (firstn n (b :: v)) (skipn n (b :: v)) T (eq_trans L (eq_sym (firstn_skipn _ _))) (or_intror (or_introl W))) as [T1 _].
    eexists _,_. split.
    { apply ST_last; [exact T1|rewrite Ei; exact A|rewrite Eo, <- O; reflexivity|reflexivity|exact W|rewrite Eo, <- app_assoc, firstn_skipn; exact On]. }
    split; [split; [eexists [_]; reflexivity|split; reflexivity]|]. apply Nxt; try reflexivity; [right; exact Logic.I|]. eexists _,_. split; [reflexivity|apply firstn_skipn].
Qed.
(** While the program waits, either it has said nothing, and the record is
    empty; or it has answered, and no more comes. *)
Lemma waits_recorded t x k' s h' s' : recorded t (Await x None) s -> out_of h' = out_of t -> s_log s' = s_log s -> s_said s' = s_said s -> (out_of t <> [] -> in_of h' = in_of t) ->
  (exists e x', k' = Look e x' None /\ (x = in_of t -> x' = in_of h')) -> recorded h' k' s'.
Proof.
  intros Rc O L Sd I (e & x' & -> & X). destruct (spoken_dec t (Await x None)) as [Sp|Nw].
  - assert (Z : out_of t <> []) by (destruct Sp as [Z|[]]; exact Z). apply (recorded_same _ _ _ _ _ _ Rc Sp); auto. left. congruence.
  - destruct (rc_fresh _ _ _ Rc Nw) as [El Ex]. assert (Nw' : ~ has_spoken h' (Look e x' None)) by (intros [N|[]]; apply Nw; left; congruence).
    constructor; [intros _; split; [congruence|exact (X Ex)]| | |exact Logic.I].
    + intros q N. rewrite L, El in N. discriminate N.
    + intros q [Y _]. contradiction.
Qed.
Theorem reads_recorded full t k s past y : seated full t k s past -> recorded t k s -> desk_next k = DRead -> (exists rest, full = (in_of t ++ y) ++ rest) ->
  exists s' past', seated full (t ++ [EvIn y]) (desk_did k (DCame y)) s' past' /\ (exists new, s' :: past' = new ++ s :: past) /\ s_end s' = s_end s /\ recorded (t ++ [EvIn y]) (desk_did k (DCame y)) s'.
Proof.
  intros H Rc N (z & Z). destruct H as [x e l g past rest At T I Ta On|x l g past rest At T I Ta On D|v x e l g past rest At T I Ta On|v s past T A O L W On|s past T A O W On]; try discriminate; try (destruct v; discriminate).
  cbn [desk_did]. rewrite <- I, <- app_assoc in Z. apply app_inv_head in Z. subst rest.
  pose proof (tend_read _ _ _ _ _ _ _ _ T y eq_refl D) as T1.
  eexists _,_. split.
  { pose proof (ST_look full (t ++ [EvIn y]) (x ++ y) EOpen l g) as X. rewrite in_snoc, out_snoc, app_nil_r in X.
    eapply X; [exact At|exact T1|rewrite <- app_assoc; exact I|rewrite <- app_assoc; exact Ta|].
    unfold once in *. rewrite out_snoc, app_nil_r. destruct On as [On|(-> & Z & On)]; [now left|right]. apply app_eq_nil in Z as [-> ->]. auto. }
  split; [eexists [_]; reflexivity|]. split; [reflexivity|]. apply (waits_recorded _ _ _ _ _ _ Rc); [now rewrite out_snoc, app_nil_r|reflexivity|reflexivity| |].
  - intros Ne. destruct On as [On|(_ & Z & _)]; [contradiction|]. apply app_eq_nil in Z as [-> _]. now rewrite in_snoc, app_nil_r.
  - eexists _,_. split; [reflexivity|]. intros ->. now rewrite in_snoc.
Qed.
Theorem ends_recorded full t k s past e : seated full t k s past -> recorded t k s -> desk_next k = DRead -> e <> EOpen ->
  exists s' past', seated full (t ++ [EvEnd e]) (desk_did k (DGone e)) s' past' /\ (exists new, s' :: past' = new ++ s :: past) /\ (s_all s' = s_all s /\ s_end s' = e) /\ recorded (t ++ [EvEnd e]) (desk_did k (DGone e)) s'.
Proof.
  intros H Rc N Ne. destruct H as [x e0 l g past rest At T I Ta On|x l g past rest At T I Ta On D|v x e0 l g past rest At T I Ta On|v s past T A O L W On|s past T A O W On]; try discriminate; try (destruct v; discriminate).
  pose proof (tend_end _ _ _ _ _ _ _ _ T e eq_refl Ne) as T1.
  replace (desk_did (Await x None) (DGone e)) with (Look e x None) by (destruct e; [congruence|reflexivity|reflexivity]).
  eexists _,_. split.
  { pose proof (ST_look full (t ++ [EvEnd e]) x e l g) as X. rewrite in_snoc, out_snoc, !app_nil_r in X.
    eapply X; [exact At|exact T1|exact I|exact Ta|]. unfold once in *. now rewrite out_snoc, app_nil_r. }
  split; [eexists [_]; reflexivity|]. split; [split; reflexivity|]. apply (waits_recorded _ _ _ _ _ _ Rc); [now rewrite out_snoc, app_nil_r|reflexivity|reflexivity|intros _; now rewrite in_snoc, app_nil_r|].
  eexists _,_. split; [reflexivity|]. intros ->. now rewrite in_snoc, app_nil_r.
Qed.

(** ** The machines behind the system
    The induction of [RefClosed.closed_behind], with the record of what each
    origin server has read. *)
Local Abbreviation conn := RefUser.u_conn.
Local Abbreviation user_next := RefUser.user_next.
Local Abbreviation user_did := RefUser.user_did.
Definition all_recorded y (svs : list (sconn * list sconn)) := forall c h k s past, nth_error (y_desks y) c = Some (h,k) -> nth_error svs c = Some (s,past) -> recorded h k s.
Lemma desk_goes u g t r l h k m h' k' svs : behind (Sys u g t r (l ++ (h,k) :: m)) svs -> all_recorded (Sys u g t r (l ++ (h,k) :: m)) svs ->
  (forall i v, nth_error (d_ups (ledger t)) (length l) = Some (i,v) -> Begins (in_of h) (u_sent v) -> forall full s past, seated full h k s past -> recorded h k s -> carries r (ledger t) (length l) full ->
    Begins (in_of h') (u_sent v) /\ exists s' past' new, seated full h' k' s' past' /\ s' :: past' = new ++ s :: past /\
      FinFrom (s_end s) (s_end s') (released r (ledger t) (length l)) (s_all s') (u_sent v) /\ recorded h' k' s') ->
  exists svs', behind (Sys u g t r (l ++ (h',k') :: m)) svs' /\ all_recorded (Sys u g t r (l ++ (h',k') :: m)) svs'.
Proof.
  intros B Ar X. pose proof (behind_length _ _ B) as Len. destruct B as [A Ct Pd St]. cbn [y_trace y_relay y_desks] in *.
  destruct (nth_error svs (length l)) as [[s past]|] eqn:N; [|apply nth_error_None in N; rewrite <- Ct, length_app in N; cbn in N; lia].
  destruct (nth_error (d_ups (ledger t)) (length l)) as [[i v]|] eqn:M; [|apply nth_error_None in M; rewrite Len, <- Ct, length_app in M; cbn in M; lia].
  destruct (St (length l) h k s past) as [Rc (full & Sd & Cr)]; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact N|].
  assert (Rk : recorded h k s) by (refine (Ar (length l) _ _ _ _ _ N); cbn [y_desks]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (X _ _ eq_refl (Rc _ _ M) _ _ _ Sd Rk Cr) as (Bg & s' & past' & new & Sd' & E & F & Rk').
  destruct (nth_error_split _ _ N) as (l' & m' & -> & Ll). exists (l' ++ (s',past') :: m').
  destruct (seated_facts _ _ _ _ _ Sd') as ([W _] & Al & _).
  split.
  2:{ intros c h0 k0 s0 past0 N1 N2. cbn [y_desks] in N1. destruct (nth_swap _ _ (h,k) _ _ _ N1) as [[-> D]|[Ne N1']].
    - injection D as -> ->. rewrite <- Ll, nth_error_app2, Nat.sub_diag in N2 by lia. injection N2 as <- <-. exact Rk'.
    - destruct (nth_swap _ _ (s,past) _ _ _ N2) as [[-> _]|[_ N2']]; [congruence|]. exact (Ar _ _ _ _ _ N1' N2'). }
  constructor; cbn [y_trace y_relay y_desks].
  - eapply joint_servers; [exact A|rewrite Ll; exact M|exact W|exact E|rewrite Al; exact Bg|rewrite Ll; exact F].
  - rewrite !length_app in *. exact Ct.
  - exact Pd.
  - intros c h0 k0 s0 past0 N1 N2. destruct (nth_swap _ _ (h,k) _ _ _ N1) as [[-> D]|[Ne N1']].
    + injection D as -> ->. rewrite <- Ll, nth_error_app2, Nat.sub_diag in N2 by lia. injection N2 as <- <-. split; [|now exists full].
      intros i0 v0 M0. rewrite M in M0. injection M0 as <- <-. exact Bg.
    + destruct (nth_swap _ _ (s,past) _ _ _ N2) as [[-> _]|[_ N2']]; [congruence|]. exact (St _ _ _ _ _ N1' N2').
Qed.

Theorem closed_recorded u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs, behind y svs /\ all_recorded y svs.
Proof.
  intros U0. induction 1 as [|y y' _ (svs & B & Ar) M].
  { exists []. split; [|intros [|c]; discriminate]. constructor; [unfold side; cbn [y_gone y_user system_open]; rewrite U0; constructor|reflexivity|exact I|intros [|c]; discriminate]. }
  assert (Go : forall u c u', user_next u = (c,u') -> KRun ua (conn u) (conn u') /\ kept (conn u) (conn u')).
  { intros u c u' E. replace u' with (snd (user_next u)) by now rewrite E. split; [|apply kept_next]. eapply prun_krun. apply RefUser.step_paced. constructor. }
  assert (Do : forall u o, KRun ua (conn u) (conn (user_did u o))) by (intros u o; eapply prun_krun; apply RefUser.step_paced; constructor).
  assert (Tr : forall a b c, KRun ua a b -> KRun ua b c -> KRun ua a c) by (intros a b c H; induction 1; [exact H|econstructor; eassumption]).
  destruct M as [u u' w n t r ds E L|u u' b y t r ds E L|u u' b e t r ds E Ne L|u u' t r ds E|u u' i p b t r ds E|u u' c t r ds E L|u g t r ds L|u g t r ds o ev T L
    |u g t r l h k m d N|u g t r l h k m w n N L|u g t r l h k m y i v N Nv L|u g t r l h k m e i v N Nv Ne L].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. split; [|exact Ar]. cbn [side y_gone y_user y_trace] in *.
    assert (K : kept (conn u') (conn (user_did u' (RefUser.Wrote n)))) by (apply quiet_event; discriminate). destruct K as [K3 K4].
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact (Tr _ _ _ G (Do _ _))|rewrite K3, K1; exact Rs|rewrite K4, K2; apply fin_same].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. split; [|exact Ar]. cbn [side y_gone y_user y_trace] in *.
    assert (K : (c_all (conn (user_did u' (RefUser.Came y))) = c_all (conn u') ++ y \/ c_all (conn (user_did u' (RefUser.Came y))) = c_all (conn u')) /\ c_end (conn (user_did u' (RefUser.Came y))) = c_end (conn u')).
    { cbn. unfold client. destruct (c_mode (conn u')), (c_end (conn u')) eqn:Ec; cbn; auto. }
    destruct K as [K3 K4]. eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact (Tr _ _ _ G (Do _ _))| |rewrite K4, K2; apply fin_same].
    destruct K3 as [-> | ->]; rewrite K1; [exact L|exact Rs].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. split; [|exact Ar]. cbn [side y_gone y_user y_trace] in *.
    assert (K : c_all (conn (user_did u' (RefUser.Gone e))) = c_all (conn u') /\ (c_end (conn (user_did u' (RefUser.Gone e))) = c_end (conn u') \/ c_end (conn (user_did u' (RefUser.Gone e))) = e)).
    { cbn. unfold client. destruct (c_mode (conn u')), (c_end (conn u')) eqn:Ec, e; cbn; auto. }
    destruct K as [K3 K4]. eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact (Tr _ _ _ G (Do _ _))|rewrite K3, K1; exact Rs|].
    rewrite K3, K1. destruct K4 as [-> | ->]; [rewrite K2; apply fin_same|]. intros _ X. exact (L X).
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. split; [|exact Ar]. cbn [side y_gone y_user y_trace] in *.
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user user_did conn]; [exact G|rewrite K1; exact Rs|rewrite K2; apply fin_same].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. split; [|exact Ar]. cbn [side y_gone y_user y_trace] in *.
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact G|rewrite K1; exact Rs|rewrite K2; apply fin_same].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. split; [|exact Ar]. cbn [side y_gone y_user y_trace] in *.
    destruct (quiet_event (conn u') Abort ltac:(discriminate) ltac:(discriminate)) as [K3 K4].
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [|rewrite K3, K1; exact Rs|rewrite K4, K2; apply fin_same].
    refine (Tr _ _ _ G _). eapply prun_krun. apply RefUser.pace_one.
  - exists svs. split; [|exact Ar]. destruct B as [A Ct Pd St]. cbn [y_trace y_relay y_desks] in *. constructor; cbn [y_trace y_relay y_desks]; [exact (JT_next _ _ _ _ _ _ _ _ A)|exact Ct|exact (pending_next _ Pd)|].
    intros c h k s past N1 N2. destruct (St _ _ _ _ _ N1 N2) as [R (full & S & C)]. split; [exact R|]. exists full. split; [exact S|now apply carries_next].
  - pose proof (behind_fed _ _ B) as Fd. pose proof (behind_length _ _ B) as Len. destruct B as [A Ct Pd St]. cbn [y_trace y_relay y_desks] in *.
    assert (Lg : ledger (t ++ [ev]) = log1 (ledger t) ev) by (unfold ledger; now rewrite fold_left_app).
    assert (Near : forall v h k, nearest (ledger t) ds v h k -> forall ups i v0, d_ups (ledger t) = ups ++ [(i,v0)] -> v0 = v /\ s_out (fst (server_at svs (length ups))) = out_of h /\ (desk_next k = DStop -> s_write (fst (server_at svs (length ups))) = WShut)).
    { intros v h k (ups1 & i1 & ds0 & E1 & E2) ups i v0 E0. rewrite E1 in E0. apply app_inj_tail in E0 as [-> [= -> ->]]. split; [reflexivity|].
      assert (Ld : length ds0 = length ups) by (rewrite E1, E2 in *; rewrite !length_app in *; cbn in *; lia).
      destruct (nth_error svs (length ups)) as [[s past]|] eqn:N; [|apply nth_error_None in N; rewrite <- Len, E1, length_app in N; cbn in N; lia].
      unfold server_at. rewrite (nth_error_nth _ _ _ N). cbn [fst].
      destruct (St (length ups) h k s past) as [_ (full & S & _)]; [rewrite E2, <- Ld, nth_error_app2, Nat.sub_diag by lia; reflexivity|exact N|].
      destruct (seated_facts _ _ _ _ _ S) as (_ & _ & O & _ & Ov). split; [exact O|]. intros D. apply Ov. destruct k as [| |[|b w0]| |]; try discriminate D; reflexivity. }
    assert (Bk : backed (side (Sys u g t r ds)) svs (ledger t) ev).
    { assert (Ot : c_out (side (Sys u g t r ds)) = c_out (conn u)) by (unfold side; cbn [y_gone y_user]; destruct g; [apply abort_closes|reflexivity]).
      destruct ev as [y|e|w| | |w|y|e]; cbn [backed arrives] in *; try exact I; [rewrite Ot; exact L| | |]; try destruct e; try exact I.
      - destruct L as [-> L]. split; [left; apply abort_closes|rewrite Ot; exact L].
      - destruct L as (v & h & k & Nr & Bg). intros ups i v0 E0. destruct (Near _ _ _ Nr _ _ _ E0) as (-> & -> & _). exact Bg.
      - destruct L as (v & h & k & Nr & Ds & Eq). intros ups i v0 E0. destruct (Near _ _ _ Nr _ _ _ E0) as (-> & O & Sh). split; [left; exact (Sh Ds)|]. now rewrite O. }
    exists (joined ev svs). split.
    2:{ assert (Ne : forall c h k s past, nth_error (ds ++ [([],desk_open)]) c = Some (h,k) -> nth_error (svs ++ [fresh_server]) c = Some (s,past) -> recorded h k s).
      { intros c h k s past N1 N2. destruct (Nat.lt_ge_cases c (length ds)) as [Lc|Lc]; [rewrite nth_error_app1 in N1, N2 by lia; exact (Ar _ _ _ _ _ N1 N2)|].
        rewrite nth_error_app2 in N1, N2 by lia. rewrite Ct in N1. destruct (c - length svs) as [|[|?]] eqn:Ec; try discriminate. injection N1 as <- <-. injection N2 as <- <-. exact recorded_open. }
      destruct ev; first [exact Ne|exact Ar]. }
    constructor; cbn [y_trace y_relay y_desks].
    + refine (JT_did _ _ _ _ _ _ _ _ _ ev A T _). rewrite Lg. exact (fed_event _ _ _ _ _ _ T Fd Bk).
    + destruct ev; cbn [joins joined]; rewrite ?length_app; cbn [length]; congruence.
    + exact (pending_did _ _ _ T Pd).
    + rewrite Lg. assert (Oldc : forall c h k s past, nth_error ds c = Some (h,k) -> nth_error svs c = Some (s,past) -> reached (log1 (ledger t) ev) c h /\ exists full, seated full h k s past /\ carries (relay_did r o) (log1 (ledger t) ev) c full).
      { intros c h k s past N1 N2. assert (Lc : c < length (d_ups (ledger t))) by (rewrite Len; eapply nth_lt; exact N2). destruct (St _ _ _ _ _ N1 N2) as [R (full & S & C)].
        split; [now apply reached_grows|]. exists full. split; [exact S|now apply carries_did]. }
      assert (Newc : ev = Opened \/ ev = NotOpened -> forall c h k s past, nth_error (ds ++ [([],desk_open)]) c = Some (h,k) -> nth_error (svs ++ [fresh_server]) c = Some (s,past) ->
        reached (log1 (ledger t) ev) c h /\ exists full, seated full h k s past /\ carries (relay_did r o) (log1 (ledger t) ev) c full).
      { intros Ev c h k s past N1 N2. destruct (Nat.lt_ge_cases c (length ds)) as [Lc|Lc]; [rewrite nth_error_app1 in N1, N2 by lia; eauto|].
        rewrite nth_error_app2 in N1, N2 by lia. rewrite Ct in N1. destruct (c - length svs) as [|[|?]] eqn:Ec; try discriminate. injection N1 as <- <-. injection N2 as <- <-.
        assert (Ez : c = length (d_ups (ledger t))) by lia. subst c. split; [intros ? ? _; apply begins_nil|].
        destruct (carries_new _ _ _ (ledger t) T Ev Pd) as (full & Ta & C). exists full. split; [now apply seated_open|exact C]. }
      destruct ev; cbn [joins joined]; auto.
  - eapply desk_goes; [exact B|exact Ar|]. intros i v Nv Bg full s past S Rk _. split; [exact Bg|]. destruct (decides_recorded _ _ _ _ _ d S Rk) as (s' & past' & S' & ((new & E) & _ & En) & Rk'). exists s',past',new. split; [exact S'|]. split; [exact E|]. split; [rewrite En; apply fin_same|exact Rk'].
  - eapply desk_goes; [exact B|exact Ar|]. intros i v Nv Bg full s past S Rk _. rewrite (proj1 (in_out _ _)). split; [exact Bg|]. destruct (writes_recorded _ _ _ _ _ _ n S Rk N) as (s' & past' & S' & ((new & E) & _ & En) & Rk'). exists s',past',new. split; [exact S'|]. split; [exact E|]. split; [rewrite En; apply fin_same|exact Rk'].
  - eapply desk_goes; [exact B|exact Ar|]. intros i0 v0 Nv0 Bg full s past S Rk C. rewrite Nv in Nv0. injection Nv0 as <- <-. rewrite in_snoc. split; [exact L|].
    assert (Rs : exists rest, full = (in_of h ++ y) ++ rest) by exact (begins_trans _ _ _ L (proj1 (C _ _ Nv))).
    destruct (reads_recorded _ _ _ _ _ y S Rk N Rs) as (s' & past' & S' & (new & E) & En & Rk'). exists s',past',new. split; [exact S'|]. split; [exact E|]. split; [rewrite En; apply fin_same|exact Rk'].
  - eapply desk_goes; [exact B|exact Ar|]. intros i0 v0 Nv0 Bg full s past S Rk C. rewrite Nv in Nv0. injection Nv0 as <- <-. rewrite in_snoc, app_nil_r. split; [exact Bg|].
    destruct (ends_recorded _ _ _ _ _ e S Rk N Ne) as (s' & past' & S' & (new & E) & (Al & En) & Rk'). exists s',past',new. split; [exact S'|]. split; [exact E|].
    split; [|exact Rk']. intros _ X. rewrite En in X. destruct (L X) as [L1 L2]. split; [exact L1|]. rewrite Al. destruct (seated_facts _ _ _ _ _ S) as (_ & Ai & _). congruence.
Qed.

