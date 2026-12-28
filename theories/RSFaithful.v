(** A history that says what the programs did settles the verdict (RS23 to
    RS28, RS30).

    [RSTwoWays] has one execution with two histories that satisfy [stands]
    and [RSFate.Kept] and are judged differently.  What they differ in is
    whether the proxy had read a request whole when it answered it.  The
    program knows that.  [Faithful] adds what the programs' own readers
    gave: how many whole requests the proxy has read
    ([RSFate.taken_by]), and which request each origin server has read
    ([RSSeat.read_there]).  Neither speaks of HCC-X, nor of a verdict.

    [faithful_exists]: every execution of the closed system has such a
    history.  [faithful_exact]: HCC-X calls it safe exactly if [Settled]
    holds, which is a condition on the execution alone.  So any two such
    histories of one execution are judged alike ([verdict_stable]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require Server RefCore RefUser RefRelayConform RefRefusals RefWalk RefSeat RefOriginRun RefLife RefClient HFLimits.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSHops RSTwo RSVerdict RSWhole.
From FvHttp Require RSFate RSSeat RSStatusEx SNTarget RCore5.
Import ListNotations.
Set Default Goal Selector "!".
Import RSFate RSSeat.

(** ** The count is the execution's *)
(** The program's own steps, with the count. *)
Definition onto (p : relay * nat) := (snd (relay_next (fst p)), snd p + reads_now (fst p)).
Fixpoint after j p := match j with 0 => p | S j => after j (onto p) end.
Lemma after_end j p : after (S j) p = onto (after j p).
Proof. revert p. induction j as [|j IH]; intros p; [reflexivity|]. exact (IH (onto p)). Qed.
(** Where the program waits for a report it takes no step of its own. *)
Lemma waits_here r o ev n : tells (fst (relay_next r)) o ev -> onto (r, n) = (r, n).
Proof.
  unfold onto, relay_next, reads_now. destruct r as [x d [|b w] ph]; cbn [fst snd r_out r_phase r_down r_dend]; [|intros _; now rewrite Nat.add_0_r].
  destruct ph as [|q u t l|q u t l|q t l e y|]; cbn [fst snd].
  - destruct (proxy_in d x) eqn:E; try (intros T; inversion T; fail). destruct (proxy_early x); [intros T; inversion T|]. intros _. rewrite (more_reads _ _ E). cbn [snd]. now rewrite Nat.add_0_r.
  - intros _. now rewrite Nat.add_0_r.
  - destruct u; [intros T; inversion T|]. intros _. cbn [snd]. now rewrite Nat.add_0_r.
  - destruct (proxy_out q l e y) as [| |w z []]; try (intros T; inversion T; fail). intros _. cbn [snd]. now rewrite Nat.add_0_r.
  - intros T; inversion T.
Qed.
Lemma after_still j p : onto p = p -> after j p = p.
Proof. intros E. induction j as [|j IH]; [reflexivity|]. cbn [after]. now rewrite E. Qed.
Lemma tells_one o r r' ev : tells o r ev -> tells o r' ev -> r = r'.
Proof.
  intros A B. destruct A; inversion B; subst; try reflexivity; try congruence.
  all: match goal with E : firstn _ _ = firstn _ _ |- _ => apply (f_equal (@length _)) in E; rewrite !length_firstn in E; f_equal; lia end.
Qed.
Lemma taken_line t r1 n1 : taken_by t r1 n1 -> forall r2 n2, taken_by t r2 n2 -> (exists j, after j (r1, n1) = (r2, n2)) \/ (exists j, after j (r2, n2) = (r1, n1)).
Proof.
  induction 1 as [|t r n _ IH|t r o ev n _ IH Tl]; intros r2 n2 H.
  - left. remember [] as t eqn:E. induction H as [|t r n H1 IH1|t r o ev n H1 _ Tl]; [now exists 0| |destruct t; discriminate E]. destruct (IH1 E) as (j & J). exists (S j). rewrite after_end, J. reflexivity.
  - destruct (IH _ _ H) as [([|j] & J)|(j & J)].
    + right. exists 1. injection J as <- <-. reflexivity.
    + left. exists j. exact J.
    + right. exists (S j). rewrite after_end, J. reflexivity.
  - left. remember (t ++ [ev]) as t' eqn:E. induction H as [|t2 r2 n2 H1 IH1|t2 r2 o2 ev2 n2 H1 _ Tl2]; [destruct t; discriminate E| |].
    + destruct (IH1 E) as (j & J). exists (S j). rewrite after_end, J. reflexivity.
    + apply app_inj_tail in E as [-> ->]. exists 0. cbn [after].
      assert (X : (r, n) = (r2, n2)). { destruct (IH _ _ H1) as [(j & J)|(j & J)]; [rewrite (after_still _ _ (waits_here _ _ _ _ Tl)) in J|rewrite (after_still _ _ (waits_here _ _ _ _ Tl2)) in J]; congruence. }
      injection X as <- <-. now rewrite (tells_one _ _ _ _ Tl Tl2).
Qed.
Definition resting r := match r_phase r with Calling _ _ _ _ | Finishing => True | _ => False end.
Lemma resting_still r n : resting r -> onto (r, n) = (r, n).
Proof. unfold resting, onto, relay_next, reads_now. destruct r as [x d [|b w] []]; cbn [fst snd r_out r_phase]; try contradiction; intros _; now rewrite Nat.add_0_r. Qed.
(** Once it has read a request whole the program does not wait for one
    again before something has happened. *)
Lemma after_reads j r n : snd (after j (r, n)) = n \/ resting (fst (after j (r, n))).
Proof.
  revert r n. induction j as [|j IH]; intros r n; [now left|]. cbn [after]. destruct (reads_now r) as [|m] eqn:E.
  - unfold onto. cbn [fst snd]. rewrite E, Nat.add_0_r. apply IH.
  - right. assert (R : resting (snd (relay_next r))).
    { revert E. unfold reads_now, relay_next, resting, proxy_in. destruct r as [x d [|b w] []]; cbn [r_out r_phase r_down r_dend]; try discriminate.
      destruct (server_says _ _ _) as [q z k|[st|]| |]; try discriminate. intros _. destruct (Server.expects_continue q); [exact I|]. destruct (eligible q); [|exact I]. destruct (relay_req _ _); exact I. }
    unfold onto at 1. cbn [fst snd]. rewrite after_still; [exact R|]. now apply resting_still.
Qed.
Theorem taken_one t r n m : taken_by t r n -> taken_by t r m -> n = m.
Proof.
  intros A B. assert (X : forall a b j, after j (r, a) = (r, b) -> a = b).
  { intros a b j J. destruct (after_reads j r a) as [E|E]; rewrite J in E; cbn [fst snd] in E; [congruence|]. rewrite after_still in J by now apply resting_still. congruence. }
  destruct (taken_line _ _ _ A _ _ B) as [(j & J)|(j & J)]; [exact (X _ _ _ J)|symmetry; exact (X _ _ _ J)].
Qed.
Theorem taken_some t r : RelayExec t r -> exists n, taken_by t r n.
Proof. induction 1 as [|t r _ (n & IH)|t r o ev _ (n & IH) T]; [exists 0; exact TB_open|exists (n + reads_now r); exact (TB_next _ _ _ IH)|exists n; exact (TB_did _ _ _ _ _ IH T)]. Qed.

(** ** The faithful histories (RS23) *)
(** Of the requests that the program has read whole, the one that it is
    still busy with has no entry yet: HF's record has the request together
    with its answer. *)
Definition settled r n := match r_phase r with Calling _ _ _ _ | Asking _ _ _ _ | Hearing _ _ _ _ _ => pred n | _ => n end.
Record reads_right y (svs : list (sconn * list sconn)) w : Prop := {
  rr_front : forall n, taken_by (y_trace y) (y_relay y) n -> forall i, (exists q, nth_error (s_log (w_srv w)) i = Some (Took q)) <-> i < settled (y_relay y) n;
  rr_origin : forall c h k s past, nth_error (y_desks y) c = Some (h, k) -> nth_error svs c = Some (s, past) -> forall q,
    (nth_error (s_log s) 0 = Some (Took q) <-> read_there h k q) /\ (read_there h k q -> exists r, In r (nth 0 (vgroups s) []) /\ 200 <= rsp_status r) }.
Definition Faithful y svs w := stands y svs w /\ Kept w /\ reads_right y svs w.

(** ** Every execution has one (RS24) *)
Lemma counted_settled r w n : tracks r w -> counted r w n -> forall i, (exists q, nth_error (s_log (w_srv w)) i = Some (Took q)) <-> i < settled r n.
Proof.
  intros T C. unfold counted, settled in *. destruct T as [x e w0 a l g o past ups org Lg P [[Le At] B] Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P [[Le At] B] Rq El Gp Fw Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl]; cbn [r_phase w_ups w_srv] in *.
  - rewrite <- C, Le. exact (count_all l (Refused 400 []) At ltac:(discriminate)).
  - assert (E : pred n = length l) by (destruct Fi as [([->| ->] & _)|[-> _]]; rewrite length_app in C; cbn [length] in C; lia).
    destruct Fi as [([->| ->] & _)|[-> _]]; rewrite E; exact (count_all l (Refused 400 []) At ltac:(discriminate)).
  - rewrite Hp in *. exact C.
Qed.
Theorem faithful_exists u0 y : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> exists svs w, Faithful y svs w.
Proof.
  intros U C. destruct (closed_recorded _ _ U C) as (svs & B & Ar). destruct (joint_counted _ _ _ _ _ _ _ _ (be_joint _ _ B)) as (w & n & T & K & Tb & Ct).
  exists svs, w. split; [exact (together_stands _ _ _ _ C B T)|]. split; [exact K|]. constructor.
  - intros m Tm. rewrite (taken_one _ _ _ _ Tm Tb). exact (counted_settled _ _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) Ct).
  - intros c h k s past N1 N2 q. destruct (Ar _ _ _ _ _ N1 N2) as [_ Tk Rd _]. split; [split; [apply Tk|intros R; exact (proj1 (Rd _ R))]|].
    intros R. destruct (Rd _ R) as [_ F]. apply existsb_exists in F as (r & I & L). exists r. apply Nat.leb_le in L. split; [|exact L].
    unfold vgroups. destruct (s_said s) as [|g gs]; [destruct I|exact I].
Qed.

(** ** The verdict, from the execution alone (RS30) *)
(** The proxy is between two requests, or has finished. *)
Definition at_rest r := match r_phase r with Listening | Finishing => True | _ => False end.
(** Each request of the user was read whole by the proxy's program, and the
    user has its final response or has closed; the proxy is not busy with
    one; and each origin server that the proxy called has read a request
    whole and has begun to answer it.  The targets are ones that HCC-X
    knows. *)
Definition Settled y :=
  (exists n, taken_by (y_trace y) (y_relay y) n /\ forall i q, nth_error (c_sent (side y)) i = Some q ->
     i < n /\ target_known q /\ (has_final (got_of i (c_got (side y))) = true \/ closed_down (side y) = true)) /\
  at_rest (y_relay y) /\
  forall c h k, nth_error (y_desks y) c = Some (h, k) -> exists q, read_there h k q /\ target_known q.

Lemma busy_open r w : tracks r w -> ~ at_rest r -> exists c i k q, nth_error (w_ups w) c = Some (i, k) /\ c_sent k = [q] /\ closed_down k = false /\ has_final (got_of 0 (c_got k)) = false.
Proof.
  intros T N. destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp Fw Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl].
  - destruct N. exact I.
  - exists (length ups), (length l). eexists. exists b. split; [cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|]. split; [reflexivity|]. split; [unfold closed_down; cbn [c_mode]; now destruct Md as [->| ->]|]. cbn [c_got].
    destruct (has_final (got_of 0 got)) eqn:F; [|reflexivity]. exfalso. apply existsb_exists in F as (r & J & L). apply in_got_of in J. destruct (proj1 (Forall_forall _ _) (proj1 Ps) _ J) as [_ X]. cbn [snd] in X.
    apply Nat.leb_le in L. unfold interim in X. destruct (Nat.ltb_spec (rsp_status r) 200); [lia|]. rewrite andb_false_r in X. discriminate X.
  - destruct N. unfold at_rest. now rewrite Hp.
Qed.
Lemma rest_dec r : at_rest r \/ ~ at_rest r.
Proof. unfold at_rest. destruct (r_phase r); tauto. Qed.
(** At rest, every connection upstream is closed and has carried one request. *)
Lemma rest_closed y svs w c i k : Faithful y svs w -> at_rest (y_relay y) -> nth_error (w_ups w) c = Some (i, k) -> closed_down k = true /\ exists q, c_sent k = [q].
Proof.
  intros (St0 & Kp & _) A N. pose proof St0 as (_ & R & _). pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as T. pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  assert (M : c_mode k = MClosed).
  { destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp Fw Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl].
    - exact (proj2 (proj2 B _ _ (nth_error_In _ _ N))).
    - destruct Fi as [([->| ->] & _)|[-> _]]; destruct A.
    - exact (proj2 (B _ _ (nth_error_In _ _ N))). }
  split; [unfold closed_down; now rewrite M|]. destruct (Kp _ _ _ N M) as [pre u h r _ _ Sd O|pre u q' Sk _ _ _ _|q' e Sk _ _ _ _]; [|eauto..].
  pose proof (lk_replies _ Lk _ _ _ Sd) as Y. rewrite O in Y. destruct Y as (k1 & _ & q' & _ & N1 & _ & Sk & _). rewrite N in N1. injection N1 as <-. eauto.
Qed.
(** The connections of the history are those of the execution. *)
Lemma ups_desks y svs w : stands y svs w -> at_rest (y_relay y) -> length (w_ups w) = length (y_desks y) /\ length svs = length (y_desks y).
Proof.
  intros (B & R & _) A. pose proof (tracks_count _ _ _ (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R))) as E. pose proof (behind_length _ _ B) as Ls. pose proof (be_count _ _ B) as Ct.
  assert (S : shown (r_phase (y_relay y)) (ledger (y_trace y)) = ledger (y_trace y)) by (unfold at_rest in A; now destruct (r_phase (y_relay y))). rewrite S in E. lia.
Qed.
Lemma settled_rest r n : at_rest r -> settled r n = n.
Proof. unfold at_rest, settled. destruct (r_phase r); tauto. Qed.
Theorem through_settled y svs w : Faithful y svs w -> (Through y svs w <-> Settled y).
Proof.
  intros Fa. pose proof Fa as (St0 & Kp & [Fr Og]). pose proof St0 as (B & R & _). destruct (stands_joined _ _ _ St0) as (Jr & Jd & Up).
  pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as T. destruct (taken_some _ _ (RefRelayConform.rr_exec _ _ _ R)) as (n & Tb). split.
  - intros [Sa Sb].
    assert (A : at_rest (y_relay y)).
    { destruct (rest_dec (y_relay y)) as [A|A]; [exact A|exfalso]. destruct (busy_open _ _ T A) as (c & i & k & q & N & Sk & Cd & Hf). destruct (Sb _ _ _ N 0 ltac:(rewrite Sk; cbn; lia)) as (_ & _ & _ & [X|X]); congruence. }
    split; [|split; [exact A|]].
    + exists n. split; [exact Tb|]. intros i q Q. destruct (Sa i (nth_lt _ _ _ Q)) as ((q0 & Tk & Kn) & _ & _ & Cl). pose proof (taken_exact _ _ _ _ _ _ Jr Tk) as Q0. rewrite Q in Q0. injection Q0 as <-.
      split; [|split; [exact Kn|exact Cl]]. rewrite <- (settled_rest _ n A). apply (Fr _ Tb). eauto.
    + intros c h k N. destruct (ups_desks _ _ _ St0 A) as [Lu Ls]. pose proof (nth_lt _ _ _ N) as L.
      destruct (nth_error (w_ups w) c) as [[i k0]|] eqn:N0; [|apply nth_error_None in N0; lia]. destruct (nth_error svs c) as [[s past]|] eqn:N1; [|apply nth_error_None in N1; lia].
      destruct (rest_closed _ _ _ _ _ _ Fa A N0) as (_ & q' & Sk). destruct (Sb _ _ _ N0 0 ltac:(rewrite Sk; cbn; lia)) as ((q & Tk & Kn) & _).
      assert (E : server_at svs c = (s, past)) by exact (nth_error_nth _ _ _ N1). rewrite E in Tk. cbn [fst] in Tk. exists q. split; [|exact Kn]. apply (Og _ _ _ _ _ N N1 q). exact Tk.
  - intros ((n0 & Tn & Fs) & A & Ds). split.
    + intros i L. destruct (nth_error (c_sent (side y)) i) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (Fs _ _ Q) as (Li & Kn & Cl).
      destruct (proj2 (Fr _ Tn i) ltac:(now rewrite settled_rest)) as (q0 & Tk). pose proof (taken_exact _ _ _ _ _ _ Jr Tk) as Q0. rewrite Q in Q0. injection Q0 as <-.
      pose proof (taken_answered _ _ _ i St0 (nth_lt _ _ _ Tk)) as Hf. split; [eauto|]. split; [|split; [now left|exact Cl]].
      destruct (Nat.lt_ge_cases i (length (vgroups (w_srv w)))) as [X|X]; [exact X|]. rewrite nth_overflow in Hf by exact X. discriminate Hf.
    + intros c i k0 N0 j L. destruct (ups_desks _ _ _ St0 A) as [Lu Ls]. pose proof (nth_lt _ _ _ N0) as Lc. destruct (rest_closed _ _ _ _ _ _ Fa A N0) as (Cd & q' & Sk). rewrite Sk in L. cbn in L. assert (j = 0) as -> by lia.
      destruct (nth_error (y_desks y) c) as [[h k]|] eqn:N; [|apply nth_error_None in N; lia]. destruct (nth_error svs c) as [[s past]|] eqn:N1; [|apply nth_error_None in N1; lia].
      destruct (Ds _ _ _ N) as (q & Rt & Kn). destruct (Og _ _ _ _ _ N N1 q) as [Tk Fi]. apply Tk in Rt as Tq. destruct (Fi Rt) as (r & I & F).
      assert (E : server_at svs c = (s, past)) by exact (nth_error_nth _ _ _ N1). rewrite E. cbn [fst]. split; [eauto|].
      assert (Hf : has_final (nth 0 (vgroups s) []) = true) by (apply existsb_exists; exists r; split; [exact I|now apply Nat.leb_le]).
      split; [|split; [now left|now right]]. destruct (vgroups s); [destruct I|cbn; lia].
Qed.
Theorem faithful_exact y svs w : Faithful y svs w -> (TSafe J11 (both_hops (side y) w svs) <-> Settled y) /\ (TGap J11 (both_hops (side y) w svs) <-> ~ Settled y).
Proof.
  intros F. pose proof (through_settled _ _ _ F) as E. destruct F as (S & K & _). split; [rewrite (stands_exact _ _ _ S K); exact E|]. rewrite (stands_gap _ _ _ S K). split; intros N X; apply N, E, X.
Qed.

Corollary settled_safe y svs w : Settled y -> Faithful y svs w -> TSafe J11 (both_hops (side y) w svs).
Proof. intros S F. now apply (faithful_exact _ _ _ F). Qed.
(** A history that is judged open where the execution is settled is not
    faithful. *)
Corollary settled_only y svs w : Settled y -> TGap J11 (both_hops (side y) w svs) -> ~ Faithful y svs w.
Proof. intros S G F. exact (proj1 (proj2 (faithful_exact _ _ _ F)) G S). Qed.
(** The condition can be decided, and so every execution is either safe or
    open, whichever faithful history is taken. *)
Lemma known_dec q : target_known q \/ ~ target_known q.
Proof.
  unfold target_known, vfull1. destruct (req_view q) as [ro m t f c tr]; cbn [vrole vm vt vf vc vtr].
  assert (T : (ro = QReq -> exists t0 x, t = Some t0 /\ RCore5.tcls t0 = SNTarget.TIdent /\ RCore5.tid t0 = Some x) \/ ~ (ro = QReq -> exists t0 x, t = Some t0 /\ RCore5.tcls t0 = SNTarget.TIdent /\ RCore5.tid t0 = Some x)).
  { destruct ro; try (left; discriminate). destruct t as [t|]; [|right; intros X; destruct (X eq_refl) as (? & ? & Y & _); discriminate Y].
    destruct (RCore5.tid t) as [x|] eqn:I; [|right; intros X; destruct (X eq_refl) as (? & ? & [= <-] & _ & Y); congruence].
    destruct (RCore5.tcls t) eqn:E; try (right; intros X; destruct (X eq_refl) as (? & ? & [= <-] & Y & _); congruence). left. intros _. eauto. }
  destruct T as [T|T]; [|right; tauto]. destruct m; [|right; intros [X _]; now apply X]. destruct f; [|right; intros (_ & _ & X & _); now apply X]. destruct c; [|right; intros (_ & _ & _ & X & _); now apply X].
  destruct tr; [|right; intros (_ & _ & _ & _ & X); now apply X]. left. repeat split; try discriminate. exact T.
Qed.
Lemma list_dec {A} (P : nat -> A -> Prop) l : (forall i a, P i a \/ ~ P i a) -> (forall i a, nth_error l i = Some a -> P i a) \/ ~ (forall i a, nth_error l i = Some a -> P i a).
Proof.
  intros D. induction l as [|a l IH] using rev_ind; [left; intros [|i] a N; discriminate N|]. destruct IH as [IH|IH].
  - destruct (D (length l) a) as [Y|Y].
    + left. intros i b N. destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [rewrite nth_error_app1 in N by exact L; exact (IH _ _ N)|].
      rewrite nth_error_app2 in N by exact L. destruct (i - length l) as [|[|?]] eqn:E; try discriminate N. injection N as <-. replace i with (length l) by lia. exact Y.
    + right. intros X. apply Y, X. rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
  - right. intros X. apply IH. intros i b N. apply X. rewrite nth_error_app1; [exact N|exact (nth_lt _ _ _ N)].
Qed.
Theorem settled_dec u0 y : RefClosed.Closed u0 y -> Settled y \/ ~ Settled y.
Proof.
  intros C. destruct (closed_runs _ _ C) as (_ & Ex & _). destruct (taken_some _ _ Ex) as (n & Tb).
  destruct (rest_dec (y_relay y)) as [A|A]; [|right; intros (_ & X & _); contradiction].
  destruct (list_dec (fun i q => i < n /\ target_known q /\ (has_final (got_of i (c_got (side y))) = true \/ closed_down (side y) = true)) (c_sent (side y))) as [B|B].
  { intros i q. destruct (known_dec q); [|tauto]. destruct (Nat.lt_ge_cases i n); [|right; lia]. destruct (has_final _), (closed_down _); intuition congruence. }
  2: { right. intros ((m & Tm & X) & _). rewrite (taken_one _ _ _ _ Tm Tb) in X. exact (B X). }
  destruct (list_dec (fun _ (p : list desk_event * desk) => exists q, read_there (fst p) (snd p) q /\ target_known q) (y_desks y)) as [D|D].
  { intros _ [h k]. cbn [fst snd]. destruct (spoken_dec h k) as [Sp|Sp]; [|right; intros (q & [X _] & _); contradiction].
    destruct (server_says RefCore.reader EOpen (in_of h)) as [q z c| | |] eqn:E; [|right; intros (q & (_ & z & c & X) & _); congruence..].
    assert (R : read_there h k q) by (split; [exact Sp|eauto]). destruct (known_dec q) as [K|K]; [left; eauto|]. right. intros (q' & R' & K'). rewrite (read_one _ _ _ _ R' R) in K'. contradiction. }
  - left. split; [exists n; auto|]. split; [exact A|]. intros c h k N. exact (D _ _ N).
  - right. intros (_ & _ & X). apply D. intros c [h k] N. exact (X _ _ _ N).
Qed.
Theorem always_decided u0 y : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y ->
  (exists svs w, Faithful y svs w) /\ ((forall svs w, Faithful y svs w -> TSafe J11 (both_hops (side y) w svs)) \/ (forall svs w, Faithful y svs w -> TGap J11 (both_hops (side y) w svs))).
Proof.
  intros U C. split; [exact (faithful_exists _ _ U C)|]. destruct (settled_dec _ _ C) as [S|S]; [left|right]; intros svs w F; now apply (faithful_exact _ _ _ F).
Qed.

(** ** One execution, one verdict (RS28) *)
Theorem verdict_stable y s1 w1 s2 w2 v : Faithful y s1 w1 -> Faithful y s2 w2 -> RSStatusEx.gives v (both_hops (side y) w1 s1) -> RSStatusEx.gives v (both_hops (side y) w2 s2).
Proof.
  intros F1 F2 G. pose proof F1 as (S1 & K1 & _). destruct (faithful_exact _ _ _ F1) as [Sa1 Ga1], (faithful_exact _ _ _ F2) as [Sa2 Ga2]. destruct v; cbn [RSStatusEx.gives] in *.
  - apply Sa2, Sa1, G.
  - apply Ga2, Ga1, G.
  - exfalso. destruct (stands_two _ _ _ S1) as [_ Nc]. unfold TViol in G. tauto.
  - exfalso. destruct (stands_two _ _ _ S1) as [Wf _]. unfold TIll in G. tauto.
Qed.
