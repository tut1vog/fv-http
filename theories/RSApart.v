(** * RS-IV: what HCC-X and SD-TR say of the same executions (RS33 to RS36, RS38, RS39)

    The SD-TR meant is that of its first round (TR01 to TR10, PR 879 at
    e468f383).  Nothing of it is changed here.  [OK] and the verdicts are
    its own ([TRMach], [TRObs]); its [Settled] speaks of the streams of
    another system, and [Done] is this line's reading of it for HTTP/1.1:
    each end by its own record, a closed connection for a stream reset.

    An execution [run] is a state of the REF closed system, the machines
    behind it, and a history that leaves no commit out ([Real]).

    - [hcc_exactly]: for a faithful history, safe for HCC-X is [Done] and
      two things more: each request of the user was read whole and has a
      target that HCC-X knows, and so has each origin server read one.
      SD-TR asks for neither.
    - [patient_ok]: where every origin server answers only what it has read
      whole ([Patient]), the history is one of SD-TR's machine.  There the
      user and the proxy know enough for its verdict ([patient_enough],
      [patient_verdict]), which HCC-X's needs more for
      ([RSStatusEx.no_near_verdict]).  [hcc_safe_sound]: what HCC-X calls
      safe, SD-TR calls safe.
    - [hasty_not_ok], [hasty_reached]: an origin server that answers before
      it has read the request whole makes an execution that SD-TR's machine
      cannot follow.  Two such are reached: a 413 to a request of which
      three octets are still to come ([early_413], RFC 9110 15.5.14), and
      the 400 to a HEAD that broke off ([RefClosedEx.cut_head]).  In both
      the response went to the exchange whose request went out on that
      connection ([own_exchange]), and to no other.  HCC-X leaves both
      open.  They are no execution of the system for which SD-TR proves
      its machine right ([RTSys]: there an origin reads a request whole
      and answers in one step).
    - [told_compared], [lost_compared]: the 417 of RS-III with its two
      histories, and the two executions of RS-II with the same 502.  Where
      HCC-X's verdicts differ, SD-TR's is one, and safe. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import TRMach.
From FvHttp Require TRObs.
From FvHttp Require Import Bytes Spec SpRun Response HFClientRead HFServerRead HFSeq HFServerConn HFClientConn HFConn HFProxy.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed RefClosedEx.
From FvHttp Require HFUri RefUser RefCore RefRelayConform.
From FvHttp Require Import XOne XTwo RSLedger RSReads RSH1 RSRelay RSHops RSTwo RSVerdict RSWhole RSFate RSSeat RSFaithful RSFacts RSCommit.
From FvHttp Require Import HFExpectConn HFMulti.
From FvHttp Require RTSys RSStatusEx RSTwoWays RSEx.
Import ListNotations.
Set Default Goal Selector "!".

(** ** When nothing is owed any more *)
Record Done (y : system) (w : world) : Prop := {
  dn_user : forall i, i < length (c_sent (side y)) -> has_final (nth i (vgroups (w_srv w)) []) = true /\ (has_final (got_of i (c_got (side y))) = true \/ closed_down (side y) = true);
  dn_upstream : forall c i k, nth_error (w_ups w) c = Some (i, k) -> closed_down k = true \/ has_final (got_of 0 (c_got k)) = true }.
Lemma done_rest y svs w : stands y svs w -> Done y w -> at_rest (y_relay y).
Proof.
  intros (_ & R & _) [_ U]. pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as T. destruct (rest_dec (y_relay y)) as [A|A]; [exact A|exfalso].
  destruct (busy_open _ _ T A) as (c & i & k & q & N & _ & Cd & Hf). destruct (U _ _ _ N); congruence.
Qed.
Lemma rest_shut y svs w c i k : stands y svs w -> at_rest (y_relay y) -> nth_error (w_ups w) c = Some (i, k) -> c_mode k = MClosed.
Proof.
  intros (_ & R & _) A N. pose proof (RefRelayConform.rr_same _ _ _ R) as Co. pose proof (tracks_count _ _ _ (co_wires _ _ _ Co)) as Lu.
  refine (released_closed _ _ _ _ _ _ (co_tracks _ _ _ Co) (co_wires _ _ _ Co) _ N). pose proof (nth_lt _ _ _ N) as L. unfold released, at_rest in *. destruct (r_phase (y_relay y)); try contradiction; cbn [shown] in Lu; lia.
Qed.
(** The user has its answers and the proxy is at rest. *)
Definition answered y := forallb (fun i => has_final (got_of i (c_got (side y)))) (seq 0 (length (c_sent (side y)))) = true.
Theorem answered_done y svs w : stands y svs w -> at_rest (y_relay y) -> answered y -> Done y w.
Proof.
  intros S A F. destruct (stands_joined _ _ _ S) as (_ & J & _). constructor.
  - intros i L. unfold answered in F. rewrite forallb_forall in F. specialize (F i ltac:(apply in_seq; lia)). split; [|now left]. now rewrite (nth_error_nth _ _ _ (jo_whole _ _ J _ F)).
  - intros c i k N. left. unfold closed_down. now rewrite (rest_shut _ _ _ _ _ _ S A N).
Qed.

(** What the proxy has read upstream by then it has passed on, or has
    answered in its place; nothing is left over. *)
Theorem disposed y svs w c i k p : stands y svs w -> RSFate.Kept w -> Done y w -> nth_error (w_ups w) c = Some (i, k) -> In p (c_got k) ->
  happened y w (Ev (RTSys.ERelay i c)) \/ happened y w (Ev (RTSys.EReplace i c)).
Proof.
  intros S Kp D N I. pose proof (rest_shut _ _ _ _ _ _ S (done_rest _ _ _ S D) N) as M. pose proof S as (_ & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  assert (F : exists h r, said_at (w_srv w) i h r /\ interim (rsp_status r) = false).
  { destruct (Kp _ _ _ N M) as [pre u h r Gk Fu Sd O|pre u q' _ _ _ _ (h & q & Sd & _)|q' e _ _ _ _ (h & q & Sd & _)]; [|exists h; eexists; split; [exact Sd|reflexivity]..].
    exists h, r. split; [exact Sd|]. pose proof (lk_replies _ Lk _ _ _ Sd) as Y. rewrite O in Y. destruct Y as (k1 & q & q' & u1 & N1 & _ & _ & G1 & _ & _ & Pa & _). rewrite N in N1. injection N1 as <-.
    rewrite Gk, nth_error_app2, Nat.sub_diag in G1 by lia. injection G1 as <-. now rewrite (RSFate.passed_same _ _ _ Pa). }
  destruct F as (h0 & r0 & Sd & F). destruct (final_first _ _ _ _ Sd F) as (h & r & Fa). destruct (w_org w i h) as [[c' n]|] eqn:O.
  - left. assert (H : happened y w (Ev (RTSys.ERelay i c'))) by (eapply H_relay; eassumption). destruct (relay_got _ _ _ S _ _ H) as (k' & p' & N' & _). now destruct (upstream_one _ _ _ S _ _ _ _ _ N N') as (<- & _).
  - right. eapply H_replace; eassumption.
Qed.

(** ** What HCC-X asks for beyond that *)
Definition all_read y w := forall i q, nth_error (c_sent (side y)) i = Some q -> nth_error (s_log (w_srv w)) i = Some (Took q) /\ target_known q.
Definition origins_read y := forall c h d, nth_error (y_desks y) c = Some (h, d) -> exists q, read_there h d q /\ target_known q.
Theorem hcc_exactly y svs w : Faithful y svs w -> (TSafe J11 (both_hops (side y) w svs) <-> Done y w /\ all_read y w /\ origins_read y).
Proof.
  intros Fa. pose proof Fa as (S & _ & [Fr _]). destruct (stands_joined _ _ _ S) as (Jr & _). pose proof S as (_ & R & _). rewrite (proj1 (faithful_exact _ _ _ Fa)). destruct (taken_some _ _ (RefRelayConform.rr_exec _ _ _ R)) as (n & Tb). split.
  - intros ((n0 & Tn & Fs) & A & Ds).
    assert (Al : all_read y w).
    { intros i q Q. destruct (Fs _ _ Q) as (Li & Kn & _). split; [|exact Kn]. destruct (proj2 (Fr _ Tn i) ltac:(now rewrite settled_rest)) as (q0 & Tk). pose proof (taken_exact _ _ _ _ _ _ Jr Tk) as Q0. congruence. }
    split; [|split; [exact Al|exact Ds]]. constructor.
    + intros i L. destruct (nth_error (c_sent (side y)) i) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (Fs _ _ Q) as (_ & _ & Cl). split; [|exact Cl]. exact (taken_answered _ _ _ i S (nth_lt _ _ _ (proj1 (Al _ _ Q)))).
    + intros c i k N. left. exact (proj1 (rest_closed _ _ _ _ _ _ Fa A N)).
  - intros (D & Al & Or). pose proof (done_rest _ _ _ S D) as A. split; [|split; [exact A|exact Or]]. exists n. split; [exact Tb|]. intros i q Q. destruct (Al _ _ Q) as [Tk Kn].
    split; [rewrite <- (settled_rest _ n A); apply (Fr _ Tb); eauto|]. split; [exact Kn|]. exact (proj2 (dn_user _ _ D i (nth_lt _ _ _ Q))).
Qed.

(** ** Runs, and what the user and the proxy know of them *)
Record run := Run { r_sys : system; r_svs : list (sconn * list sconn); r_world : world; r_hist : list commit }.
Definition whole_hist y w p := Order y w p /\ forall x, happened y w x -> stops x = false -> In x p.
Definition Real e := (exists u0, RefUser.u_conn u0 = cfresh /\ RefClosed.Closed u0 (r_sys e)) /\ stands (r_sys e) (r_svs e) (r_world e) /\ whole_hist (r_sys e) (r_world e) (r_hist e).
(** Every origin server answers only what it has read whole. *)
Definition patient y := forall c h d, nth_error (y_desks y) c = Some (h, d) -> text_of h d <> [] -> exists q, read_there h d q.
Definition Patient e := Real e /\ patient (r_sys e).
Definition ok e := OK (r_hist e).
Definition st e := Done (r_sys e) (r_world e).
Definition near_run e := (side (r_sys e), w_srv (r_world e), w_ups (r_world e)).
Theorem real_exists u0 y svs w : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> stands y svs w -> exists p, Real (Run y svs w p).
Proof. intros U C S. destruct (every_order _ _ _ _ U C S) as (p & O & A). exists p. split; [eauto|]. split; [exact S|split; assumption]. Qed.
Theorem patient_ok e : Patient e -> ok e.
Proof.
  intros [((u0 & U & C) & S & O & _) P]. apply (proj2 (follows_iff _ _ _ _ _ U C S O)). intros c s e0 I. pose proof (or_true _ _ _ O _ I) as H. inversion H; subst; [|discriminate].
  match goal with D : nth_error (y_desks _) c = Some (?h, ?d), T : text_of _ _ <> [] |- _ => destruct (P _ _ _ D T) as (q & Rd); exists h, d, q; auto end.
Qed.
(** One hasty origin server, on a connection that the proxy has, is enough. *)
Theorem hasty_not_ok e c h d : Real e -> c < length (w_ups (r_world e)) -> nth_error (y_desks (r_sys e)) c = Some (h, d) -> text_of h d <> [] -> (forall q, ~ read_there h d q) -> ~ ok e.
Proof.
  intros ((u0 & U & C) & S & O & A) L D T N K. destruct (nth_error (w_ups (r_world e)) c) as [[i k]|] eqn:E; [|apply nth_error_None in E; lia].
  destruct (proj1 (follows_iff _ _ _ _ _ U C S O) K c _ _ (A _ (H_said _ _ _ _ _ _ _ E D T) eq_refl)) as (h' & d' & q & D' & Rd). rewrite D in D'. injection D' as <- <-. exact (N _ Rd).
Qed.
Theorem patient_enough : TRObs.Enough Patient ok st near_run.
Proof.
  intros e f De Df Q. split; [split; intros _; now apply patient_ok|]. unfold near_run in Q. injection Q as Q1 Q2 Q3. unfold st. split; intros [A B]; constructor; first [rewrite <- Q1, <- Q2; exact A|rewrite <- Q3; exact B|rewrite Q1, Q2; exact A|rewrite Q3; exact B].
Qed.
Theorem patient_verdict e : Patient e -> (TRObs.Safe Patient ok st near_run (near_run e) <-> st e) /\ ~ TRObs.Viol Patient ok near_run (near_run e) /\ (TRObs.Pending Patient ok st near_run (near_run e) <-> ~ st e).
Proof.
  intros D. pose proof (patient_ok _ D) as K. destruct (TRObs.enough _ _ _ _ e patient_enough D) as (A & B & C). rewrite A, B, C. tauto.
Qed.
(** Safe for HCC-X is safe for SD-TR. *)
Theorem hcc_safe_sound e : Real e -> Faithful (r_sys e) (r_svs e) (r_world e) -> TSafe J11 (both_hops (side (r_sys e)) (r_world e) (r_svs e)) -> Patient e /\ ok e /\ st e /\ TRObs.Safe Patient ok st near_run (near_run e).
Proof.
  intros Re Fa T. apply (proj1 (hcc_exactly _ _ _ Fa)) in T as (D & _ & Or). assert (P : Patient e) by (split; [exact Re|intros c h d N _; destruct (Or _ _ _ N) as (q & Rd & _); eauto]).
  split; [exact P|]. split; [exact (patient_ok _ P)|]. split; [exact D|]. now apply patient_verdict.
Qed.

(** ** A response that the user has comes from its own request *)
Theorem own_exchange e i c : Real e -> In (Ev (RTSys.ERelay i c)) (r_hist e) -> exists s b, In (Ev (RTSys.EFwd i c s b)) (r_hist e) /\ forall i' s' b', In (Ev (RTSys.EFwd i' c s' b')) (r_hist e) -> i' = i.
Proof.
  intros (_ & S & O & A) I. destruct (relay_got _ _ _ S _ _ (or_true _ _ _ O _ I)) as (k & p & N & G). destruct p as [n r]. destruct (read_whole _ _ _ _ _ _ _ _ S N G) as (q & cl & Sq & _).
  pose proof (H_sent (r_sys e) _ _ _ _ _ N Sq) as H. eexists. eexists. split; [exact (A _ H eq_refl)|]. intros i' s' b' J. apply (or_true _ _ _ O) in J. inversion J; subst; [|discriminate]. congruence.
Qed.
Lemma final_filter (g : list response) r r' : length (filter (fun r => 200 <=? rsp_status r) g) <= 1 -> In r g -> In r' g -> 200 <= rsp_status r -> 200 <= rsp_status r' -> r = r'.
Proof.
  intros L I I' F F'. assert (J : In r (filter (fun r => 200 <=? rsp_status r) g)) by (apply filter_In; split; [exact I|now apply Nat.leb_le]). assert (J' : In r' (filter (fun r => 200 <=? rsp_status r) g)) by (apply filter_In; split; [exact I'|now apply Nat.leb_le]).
  destruct (filter _ g) as [|a [|b l]]; [destruct J|destruct J as [<-|[]], J' as [<-|[]]; reflexivity|cbn in L; lia].
Qed.
Theorem passed_on y svs w c i k r : stands y svs w -> RSFate.Kept w -> nth_error (w_ups w) c = Some (i, k) -> c_mode k = MClosed -> In (i, r) (c_got (side y)) -> 200 <= rsp_status r -> rsp_status r <> 502 -> happened y w (Ev (RTSys.ERelay i c)).
Proof.
  intros S Kp N M I F Ne. destruct (stands_joined _ _ _ S) as (_ & J & _). pose proof S as (_ & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  assert (Ig : In r (got_of i (c_got (side y)))) by now apply in_got_of. assert (Hf : has_final (got_of i (c_got (side y))) = true) by (apply existsb_exists; exists r; split; [exact Ig|now apply Nat.leb_le]).
  pose proof (jo_whole _ _ J _ Hf) as G. pose proof (jo_final _ _ J i) as Lf.
  assert (Not : ~ RSFate.stood_in w i).
  { intros (h & q & (g & G' & H) & _). rewrite G in G'. injection G' as <-. apply nth_error_In in H. pose proof (final_filter _ _ _ Lf Ig H F ltac:(cbn; lia)) as X. apply Ne. now rewrite X. }
  destruct (Kp _ _ _ N M) as [pre u h r1 Gk Fu Sd O|pre u q' _ _ _ _ X|q' e _ _ _ _ X]; [|contradiction|contradiction].
  pose proof (lk_replies _ Lk _ _ _ Sd) as Y. rewrite O in Y. destruct Y as (k1 & q & q' & u1 & N1 & _ & _ & G1 & _ & _ & Pa & _). rewrite N in N1. injection N1 as <-. rewrite Gk, nth_error_app2, Nat.sub_diag in G1 by lia. injection G1 as <-.
  assert (F1 : interim (rsp_status r1) = false) by now rewrite (RSFate.passed_same _ _ _ Pa). pose proof (given_final _ _ _ _ Lk Sd F1) as Hi.
  destruct Sd as (g & G' & H1). rewrite G in G'. injection G' as <-. assert (Fa : final_answer w i h r1).
  { split; [eexists; eauto|]. split; [exact F1|]. intros h' r' L (g & G' & H'). rewrite G in G'. injection G' as <-. destruct (interim (rsp_status r')) eqn:X; [reflexivity|exfalso].
    pose proof (given_final _ _ _ _ Lk (ex_intro _ _ (conj G H')) X) as Hr. rewrite <- (firstn_skipn h (got_of i (c_got (side y)))), filter_app, length_app in Lf.
    assert (A1 : 1 <= length (filter (fun r => 200 <=? rsp_status r) (firstn h (got_of i (c_got (side y)))))).
    { assert (Z : In r' (filter (fun r => 200 <=? rsp_status r) (firstn h (got_of i (c_got (side y)))))); [|destruct (filter _ _); [destruct Z|cbn; lia]]. apply filter_In. split; [|now apply Nat.leb_le]. apply (nth_error_In _ h'). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L). exact H'. }
    destruct (skipn_nth _ _ _ H1) as (t & Sk). rewrite Sk in Lf. cbn [filter] in Lf. rewrite (proj2 (Nat.leb_le _ _) Hi) in Lf. cbn [length] in Lf. lia. }
  eapply H_relay; [exact Fa|exact O].
Qed.

(** ** The witnesses *)
Local Abbreviation B := HFUri.B.
Import Stdlib.Strings.String.StringSyntax.
Definition one_post := match RefUser.user_session (B "POST") (B "/early") (B "a") (B "xyz") false false false 1 true with Some u => u | None => RefUser.mkUser cfresh [] true None true end.
Definition posted := without_desk 12 (system_open one_post).
(** The origin server reads 63 of the 66 octets of the request, answers and
    closes; then everybody goes on. *)
Definition early_413 := rounds 30 (fold_left (fun y b => desk_bid b y) [Decide; Take 63; Decide; Give; Decide] posted).
Theorem early_real : RefUser.u_conn one_post = cfresh /\ RefClosed.Closed one_post early_413 /\
  map (fun p => (fst p, rsp_status (snd p))) (c_got (side early_413)) = [(0, 413)] /\ map (fun p => length (in_of (fst p))) (y_desks early_413) = [63] /\ map (fun p => length (u_sent (snd p))) (d_ups (ledger (y_trace early_413))) = [66].
Proof.
  split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; reflexivity|split; vm_compute; reflexivity]].
  apply rounds_closed. cbn [fold_left]. do 5 apply bid_closed. apply without_closed. constructor.
Qed.

(** An execution of one exchange, given an answer other than 502 by a
    server that has not read the request whole. *)
Record hasty (y : system) : Prop := {
  ha_user : exists r, In (0, r) (c_got (side y)) /\ 200 <= rsp_status r /\ rsp_status r <> 502;
  ha_desk : exists h d, nth_error (y_desks y) 0 = Some (h, d) /\ text_of h d <> [] /\ forall q z cl, server_says RefCore.reader EOpen (in_of h) <> SRead q z cl;
  ha_wire : exists v, d_ups (ledger (y_trace y)) = [(0, v)];
  ha_rest : r_phase (y_relay y) = Finishing \/ r_phase (y_relay y) = Listening;
  ha_answered : answered y }.
Lemma hasty_at_rest y : hasty y -> at_rest (y_relay y).
Proof. intros [_ _ _ [E|E] _]; unfold at_rest; rewrite E; exact I. Qed.
Lemma hasty_conn y svs w : hasty y -> stands y svs w -> exists k, nth_error (w_ups w) 0 = Some (0, k).
Proof.
  intros H S. pose proof (hasty_at_rest _ H) as A. destruct (ha_wire _ H) as (v & V). destruct S as (_ & R & _). pose proof (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R)) as E.
  assert (X : shown (r_phase (y_relay y)) (ledger (y_trace y)) = ledger (y_trace y)) by (unfold at_rest in A; now destruct (r_phase (y_relay y))). rewrite X in E. apply (f_equal d_ups) in E. rewrite V in E. unfold wires_of in E. cbn [d_ups] in E.
  destruct (w_ups w) as [|[i k] l]; [discriminate E|]. cbn in E. injection E as -> _ _. exists k. reflexivity.
Qed.
Theorem hasty_verdicts y svs w p : hasty y -> Faithful y svs w -> Real (Run y svs w p) ->
  TGap J11 (both_hops (side y) w svs) /\ ~ OK p /\ Done y w /\ In (Ev (RTSys.ERelay 0 0)) p /\ exists s b, In (Ev (RTSys.EFwd 0 0 s b)) p.
Proof.
  intros H Fa Re. pose proof Fa as (S & Kp & _). pose proof (hasty_at_rest _ H) as A. destruct (hasty_conn _ _ _ H S) as (k & N). destruct (ha_desk _ H) as (h & d & D & T & Nr).
  assert (No : forall q, ~ read_there h d q) by (intros q (_ & z & cl & E); exact (Nr _ _ _ E)).
  split; [apply (faithful_exact _ _ _ Fa); intros (_ & _ & Ds); destruct (Ds _ _ _ D) as (q & Rd & _); exact (No _ Rd)|].
  split; [exact (hasty_not_ok (Run y svs w p) 0 h d Re (nth_lt _ _ _ N) D T No)|]. split; [exact (answered_done _ _ _ S A (ha_answered _ H))|].
  destruct (ha_user _ H) as (r & I & L & Ne). pose proof (passed_on _ _ _ _ _ _ _ S Kp N (rest_shut _ _ _ _ _ _ S A N) I L Ne) as P.
  assert (Q : In (Ev (RTSys.ERelay 0 0)) p) by (apply Re; [exact P|reflexivity]). split; [exact Q|].
  destruct (own_exchange (Run y svs w p) 0 0 Re Q) as (s & b & F & _). eauto.
Qed.
Definition nilb {A} (l : list A) := match l with [] => true | _ => false end.
Definition no_request x := match server_says RefCore.reader EOpen x with SRead _ _ _ => false | _ => true end.
Lemma hasty_from y : (exists r, c_got (side y) = [(0, r)] /\ (200 <=? rsp_status r) && negb (rsp_status r =? 502) = true) ->
  (exists h d, y_desks y = [(h, d)] /\ negb (nilb (text_of h d)) && no_request (in_of h) = true) -> (exists v, d_ups (ledger (y_trace y)) = [(0, v)]) -> r_phase (y_relay y) = Finishing -> answered y -> hasty y.
Proof.
  intros (r & G & F) (h & d & D & T) W Ph A. apply andb_true_iff in F as [F Ne], T as [T Nr]. constructor; auto.
  - exists r. rewrite G. split; [now left|]. split; [now apply Nat.leb_le|]. now apply Nat.eqb_neq, negb_true_iff.
  - exists h, d. rewrite D. split; [reflexivity|]. split; [intros E; now rewrite E in T|]. intros q z cl E. unfold no_request in Nr. now rewrite E in Nr.
Qed.
Lemma early_hasty : hasty early_413.
Proof.
  apply hasty_from.
  - eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity].
  - eexists. eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity].
  - eexists. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Lemma cut_hasty : hasty cut_head.
Proof.
  apply hasty_from.
  - eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity].
  - eexists. eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity].
  - eexists. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
Theorem hasty_reached y : y = early_413 \/ y = cut_head -> hasty y /\ (exists svs w p, Faithful y svs w /\ Real (Run y svs w p)) /\
  forall svs w p, Faithful y svs w -> Real (Run y svs w p) -> TGap J11 (both_hops (side y) w svs) /\ ~ OK p /\ Done y w /\ In (Ev (RTSys.ERelay 0 0)) p /\ exists s b, In (Ev (RTSys.EFwd 0 0 s b)) p.
Proof.
  intros E. assert (H : hasty y) by (destruct E as [->| ->]; [exact early_hasty|exact cut_hasty]). split; [exact H|]. split; [|intros svs w p; now apply hasty_verdicts].
  assert (C : exists u0, RefUser.u_conn u0 = cfresh /\ RefClosed.Closed u0 y).
  { destruct E as [->| ->]; [destruct early_real as (U & C & _)|destruct head_cut_short as (U & C & _)]; eauto. }
  destruct C as (u0 & U & C). destruct (faithful_exists _ _ U C) as (svs & w & Fa). destruct (real_exists _ _ _ _ U C (proj1 Fa)) as (p & R). exists svs, w, p. auto.
Qed.

(** The executions of RS-II and RS-III where HCC-X hesitates, or takes one
    verdict here and another there: SD-TR has one, and it is safe. *)
Lemma calm_verdict e : Patient e -> at_rest (y_relay (r_sys e)) -> answered (r_sys e) -> ok e /\ st e /\ TRObs.Safe Patient ok st near_run (near_run e).
Proof. intros P A F. pose proof (answered_done _ _ _ (proj1 (proj2 (proj1 P))) A F) as D. split; [exact (patient_ok _ P)|]. split; [exact D|]. now apply patient_verdict. Qed.
Lemma lost_facts y : y = RSStatusEx.lost_unread \/ y = RSStatusEx.lost_answered -> patient y /\ at_rest (y_relay y) /\ answered y.
Proof.
  intros E. split; [|split; [unfold at_rest|]; destruct E as [-> | ->]; vm_compute; first [exact I|reflexivity]].
  destruct E as [-> | ->].
  - assert (D : exists h d, y_desks RSStatusEx.lost_unread = [(h, d)] /\ text_of h d = []) by (eexists; eexists; split; [vm_compute; reflexivity|reflexivity]). destruct D as (h0 & d0 & D & T0).
    intros c h d N T. rewrite D in N. destruct c as [|[|c]]; try discriminate N. injection N as <- <-. contradiction.
  - assert (D : exists h d, y_desks RSStatusEx.lost_answered = [(h, d)] /\ out_of h <> [] /\ exists q z cl, server_says RefCore.reader EOpen (in_of h) = SRead q z cl)
      by (eexists; eexists; split; [vm_compute; reflexivity|split; [discriminate|eexists; eexists; eexists; vm_compute; reflexivity]]). destruct D as (h0 & d0 & D & O & q & z & cl & Rd).
    intros c h d N T. rewrite D in N. destruct c as [|[|c]]; try discriminate N. injection N as <- <-. exists q. split; [now left|eauto].
Qed.
Theorem lost_same_verdict e : Real e -> r_sys e = RSStatusEx.lost_unread \/ r_sys e = RSStatusEx.lost_answered -> ok e /\ st e /\ TRObs.Safe Patient ok st near_run (near_run e).
Proof. intros R E. destruct (lost_facts _ E) as (P & A & F). apply calm_verdict; [split; assumption|exact A|exact F]. Qed.
(** The proxy has made up its answer and written none of it; the user has
    gone.  Any history of this says that the exchange has its answer. *)
Lemma made_up y svs w st0 : stands y svs w -> r_phase (y_relay y) = Finishing -> r_out (y_relay y) <> [] ->
  (let t := d_sent (ledger (y_trace y)) ++ r_out (y_relay y) in 12 <= length t /\ RSStatusEx.status_at t = st0) -> 200 <= st0 -> has_final (nth 0 (vgroups (w_srv w)) []) = true.
Proof.
  intros S Ph Ne [L E] Hi. destruct (stands_joined _ _ _ S) as (Jr & _). destruct (conn_ends _ _ _ _ Jr) as (_ & Sr & _). destruct S as (_ & R & _).
  pose proof (RefRelayConform.rr_same _ _ _ R) as Co. pose proof (f_equal d_sent (co_wires _ _ _ Co)) as Wo. rewrite Ph in Wo. cbn [shown wires_of d_sent] in Wo.
  assert (X : s_left (w_srv w) = r_out (y_relay y) /\ (s_write (w_srv w) = WLast \/ r_out (y_relay y) = [] /\ s_write (w_srv w) = WShut)).
  { pose proof (co_tracks _ _ _ Co) as T. remember (y_relay y) as r eqn:Er. destruct T; cbn [r_phase] in Ph; [discriminate Ph| |auto].
    exfalso. subst ph. match goal with F : fits _ _ _ _ _ _ _ _ |- _ => destruct F as [([X|X] & _)|[X _]]; discriminate X end. }
  destruct X as [Hl Hw].
  assert (Wl : s_write (w_srv w) = WLast) by (destruct Hw as [X|[X _]]; [exact X|contradiction]).
  pose proof (SR_step _ _ _ _ Sr (W_write _ _ (s_left (w_srv w)) [] ltac:(now rewrite app_nil_r) (or_intror (or_introl Wl)))) as Sr'.
  destruct (RSStatusEx.first_status _ _ Sr') as (r0 & g & G & Es); [cbn [s_out]; now rewrite Wo, Hl|]. cbn [s_out] in Es. rewrite Wo, Hl, E in Es.
  change (nth_error (vgroups (w_srv w)) 0 = Some (r0 :: g)) in G. rewrite (nth_error_nth _ _ _ G). apply existsb_exists. exists r0. split; [now left|]. apply Nat.leb_le. lia.
Qed.
Lemma told_facts : r_phase (y_relay RSTwoWays.told_whole) = Finishing /\ r_out (y_relay RSTwoWays.told_whole) <> [] /\
  (let t := d_sent (ledger (y_trace RSTwoWays.told_whole)) ++ r_out (y_relay RSTwoWays.told_whole) in 12 <= length t /\ RSStatusEx.status_at t = 417) /\
  length (c_sent (side RSTwoWays.told_whole)) = 1 /\ closed_down (side RSTwoWays.told_whole) = true /\ y_desks RSTwoWays.told_whole = [].
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [split; [apply Nat.leb_le; vm_compute; reflexivity|vm_compute; reflexivity]|].
  split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.
Lemma told_done y svs w : stands y svs w -> r_phase (y_relay y) = Finishing -> r_out (y_relay y) <> [] -> (let t := d_sent (ledger (y_trace y)) ++ r_out (y_relay y) in 12 <= length t /\ RSStatusEx.status_at t = 417) ->
  length (c_sent (side y)) = 1 -> closed_down (side y) = true -> Done y w.
Proof.
  intros S Ph Ne T L Cd. constructor.
  - intros i Li. assert (i = 0) as -> by lia. split; [|now right]. apply (made_up _ _ _ 417 S Ph Ne T). apply Nat.leb_le. reflexivity.
  - intros c i k N. left. assert (A : at_rest (y_relay y)) by (unfold at_rest; now rewrite Ph). unfold closed_down. now rewrite (rest_shut _ _ _ _ _ _ S A N).
Qed.
Theorem told_same_verdict e : Real e -> r_sys e = RSTwoWays.told_whole -> ok e /\ st e /\ TRObs.Safe Patient ok st near_run (near_run e).
Proof.
  destruct e as [y svs w p]. cbn [r_sys]. generalize told_facts. generalize RSTwoWays.told_whole. intros y0 (Ph & Ne & T & L & Cd & D) R <-.
  assert (P : Patient (Run y svs w p)) by (split; [exact R|]; intros c h d N; cbn [r_sys] in N; rewrite D in N; destruct c; discriminate N).
  assert (X : st (Run y svs w p)) by exact (told_done _ _ _ (proj1 (proj2 R)) Ph Ne T L Cd).
  split; [exact (patient_ok _ P)|]. split; [exact X|]. now apply patient_verdict.
Qed.

(** ** Side by side *)
Lemma safe_at y s w p : (forall e, Real e -> r_sys e = y -> ok e /\ st e /\ TRObs.Safe Patient ok st near_run (near_run e)) -> Real (Run y s w p) -> TRObs.Safe Patient ok st near_run (near_run (Run y s w p)).
Proof. intros H R. exact (proj2 (proj2 (H _ R eq_refl))). Qed.
(** 417 (RS33): one execution with two histories; HCC-X says safe of the
    one and open of the other, SD-TR says safe of both. *)
Theorem told_compared : exists s1 w1 p1 s2 w2 p2, let e1 := Run RSTwoWays.told_whole s1 w1 p1 in let e2 := Run RSTwoWays.told_whole s2 w2 p2 in Real e1 /\ Real e2 /\
  TSafe J11 (both_hops (side RSTwoWays.told_whole) w1 s1) /\ TGap J11 (both_hops (side RSTwoWays.told_whole) w2 s2) /\
  TRObs.Safe Patient ok st near_run (near_run e1) /\ TRObs.Safe Patient ok st near_run (near_run e2).
Proof.
  destruct RSTwoWays.two_ways as (U & C & (s1 & w1 & S1 & _ & V1) & (s2 & w2 & S2 & _ & V2)). destruct (real_exists _ _ _ _ U C S1) as (p1 & R1). destruct (real_exists _ _ _ _ U C S2) as (p2 & R2).
  exists s1, w1, p1, s2, w2, p2. cbv zeta. split; [exact R1|]. split; [exact R2|]. split; [exact V1|]. split; [exact V2|]. split; [exact (safe_at _ _ _ _ told_same_verdict R1)|exact (safe_at _ _ _ _ told_same_verdict R2)].
Qed.
(** 502 (RS34): two executions that are one for the user and the proxy;
    HCC-X says open of the one and safe of the other, SD-TR says safe of
    both, and may: it settles every execution whose origin servers are
    patient from what the user and the proxy know ([patient_enough]). *)
Theorem lost_compared : RSStatusEx.near RSStatusEx.lost_unread = RSStatusEx.near RSStatusEx.lost_answered /\
  exists s1 w1 p1 s2 w2 p2, let e1 := Run RSStatusEx.lost_unread s1 w1 p1 in let e2 := Run RSStatusEx.lost_answered s2 w2 p2 in Real e1 /\ Real e2 /\
  TGap J11 (both_hops (side RSStatusEx.lost_unread) w1 s1) /\ TSafe J11 (both_hops (side RSStatusEx.lost_answered) w2 s2) /\
  TRObs.Safe Patient ok st near_run (near_run e1) /\ TRObs.Safe Patient ok st near_run (near_run e2).
Proof.
  destruct RSStatusEx.near_same as (U & C1 & C2 & E & (s1 & w1 & S1 & K1) & V1 & (s2 & w2 & S2 & K2) & V2). split; [exact E|].
  destruct (real_exists _ _ _ _ U C1 S1) as (p1 & R1). destruct (real_exists _ _ _ _ U C2 S2) as (p2 & R2).
  exists s1, w1, p1, s2, w2, p2. cbv zeta. split; [exact R1|]. split; [exact R2|]. split; [exact (V1 _ _ S1 K1)|]. split; [exact (V2 _ _ S2 K2)|]. split; [exact (safe_at _ _ _ _ (fun e R Q => lost_same_verdict e R (or_introl Q)) R1)|exact (safe_at _ _ _ _ (fun e R Q => lost_same_verdict e R (or_intror Q)) R2)].
Qed.
