(** * SD-TR's [Judge] and [BoundaryOK] on the executions of REF (TR33, TR34)

    RS-V had [TREarly.EOK] on these executions.  [Judge] asks for more, so
    it is proved anew.

    - [ground_all]: every reachable execution, with what each origin had read
      when it answered and what went out of each answer left open, has a
      state with a true record, and it is [Judge], [Right], [BoundaryOK].
    - [decided_count]: there is such a count, and what it is.
    - [one_begun]: an origin has at most one request on a connection, whole
      or begun; so nothing that is left of a request is taken for another.
    - [on_stream]: for what the user has got, an answer passed on carries the
      request of that stream alone and one of the proxy's own carries none.
    - [judge_again], [unread_again]: the early answers, the requests cut
      short and the 502s of RS-II to RS-V.
    - [told_whole_again]: the 417 that was settled on and never written.  It
      is selected and not emitted, and [Judge] goes by what is emitted.

    All executions here are right, so this is no evidence that [Judge]
    finds what is wrong ([RSBit.yes_as_good]); that is [TRGround] and
    [TRBound]. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require TRObs RTSys TRPlace.
From FvHttp Require Import Bytes Response HFClientConn HFServerConn HFServerRead HFConn HFProxy RefDesk RefRelay RefClosed.
From FvHttp Require RefRelayJoint RefUser RefCore RefTimed RefLife RefClosedEx RSOrigin RSStatusEx RSTwoWays RefSeat RefRelayConform.
From FvHttp Require Import RSReads RSH1 RSRelay RSFate RSFacts RSFaithful RSCommit RSApart RSBlind.
From FvHttp Require Import TRMach TREarly TRGround TRConsume TRBound RSEarly RSRight RSRegress RSGround.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation side := RefClosed.side.

(** ** [Place] where octets went out *)
(** [n i]: how many octets of answer [i] went out.  A history has [Place i]
    when the proxy has settled on the answer; SD-TR has it when the first
    octet goes out.  So [Place] is kept only for the answers of which some
    octet did. *)
Definition emitted (n : nat -> nat) (p : list fact) : list fact := filter (fun x => match x with Place i => 0 <? n i | _ => true end) p.
Lemma emitted_in n p x : In x (emitted n p) <-> In x p /\ forall i, x = Place i -> 0 < n i.
Proof.
  unfold emitted. rewrite filter_In. split; intros [I H]; (split; [exact I|]).
  - intros i ->. now apply Nat.ltb_lt.
  - destruct x; try reflexivity. apply Nat.ltb_lt. now apply H.
Qed.
Lemma filter_cut {A} (f : A -> bool) l : forall a x b, filter f l = a ++ x :: b -> exists a' b', l = a' ++ x :: b' /\ a = filter f a' /\ f x = true.
Proof.
  induction l as [|z l IH]; intros a x b E; [destruct a; discriminate E|]. cbn [filter] in E. destruct (f z) eqn:F.
  - destruct a as [|z' a]; injection E as -> E.
    + exists [], l. auto.
    + destruct (IH _ _ _ E) as (a' & b' & -> & -> & Fx). exists (z' :: a'), b'. cbn [filter]. rewrite F. auto.
  - destruct (IH _ _ _ E) as (a' & b' & -> & -> & Fx). exists (z :: a'), b'. cbn [filter]. rewrite F. auto.
Qed.
Lemma emitted_early y w n p : Early y w p -> Early y w (emitted n p).
Proof.
  intros [H1 H2 H3]. constructor.
  - intros x I. apply H1. now apply emitted_in in I.
  - intros a x b E H I. apply filter_cut in E as (a' & b' & E & -> & _). apply (H2 _ _ _ E H). now apply filter_In in I.
  - intros a x b z E T B. apply filter_cut in E as (a' & b' & E & -> & _). apply filter_In. split; [exact (H3 _ _ _ _ E T B)|]. now destruct B.
Qed.

(** ** Every execution *)
(** A state of SD-TR's system that says of [e] what is so. *)
Definition Shows e (p : list fact) (s : state) : Prop := Early (r_sys e) (r_world e) p /\ Run true s /\ st_log s = p /\ Reads_as (r_sys e) s.
Theorem shows_judge e p s : Real e -> Shows e p s -> Judge s /\ Right s /\ BoundaryOK s.
Proof.
  intros ((u0 & U & C) & S & _) (O & R & <- & A). destruct (ground_judge _ _ _ _ U C S _ R O A) as (J & Ri & _ & Wi). split; [exact J|]. split; [exact Ri|]. exact (proj2 (eok_bound _ _ R (proj1 J)) Wi).
Qed.
Definition counts y (cnt : nat -> nat) := forall c, 0 < came_to y c -> 0 < cnt c <= came_to y c.
Theorem ground_all e : Real e -> forall p cnt n, Early (r_sys e) (r_world e) p -> counts (r_sys e) cnt ->
  exists s, Mirror (r_sys e) cnt n (emitted n p) s /\ Shows e (emitted n p) s /\ Judge s /\ Right s /\ BoundaryOK s.
Proof.
  intros Re p cnt n O Cn. pose proof Re as ((u0 & U & C) & S & _). pose proof (emitted_early _ _ n _ O) as O'.
  destruct (ground_run _ _ _ _ U C S cnt n Cn _ O') as (s & M); [intros i I; apply emitted_in in I as [_ I]; now apply I|]. exists s. split; [exact M|].
  assert (Sh : Shows e (emitted n p) s) by (split; [exact O'|]; split; [exact (mi_run _ _ _ _ _ M)|]; split; [exact (mi_log _ _ _ _ _ M)|exact (mirror_reads _ _ _ S _ _ Cn _ _ O' M)]). split; [exact Sh|exact (shows_judge _ _ _ Re Sh)].
Qed.
(** The count that is so: what the program had before it when it settled on
    its first answer there. *)
Theorem decided_count e c j a b : Real e -> told (r_sys e) (r_world e) (Answered c j a b) -> exists h d x z clock en ww nx, nth_error (y_desks (r_sys e)) c = Some (h, d) /\
  in_of h = x ++ z /\ 0 < length x <= came_to (r_sys e) c /\ RefTimed.run_server clock en x None = RefLife.Output ww nx.
Proof.
  intros (_ & S & _) H. inversion H as [| | |c0 i k h d N D T| | | | | |]; subst. destruct (desk_attends _ _ _ _ _ _ _ _ S N D) as [At _].
  destruct (RSOrigin.desk_first _ _ At) as [[O Un]|(clock & en & x & ww & nx & tl & R & (z & B) & _)].
  - exfalso. apply T. unfold text_of. rewrite O. destruct d; try reflexivity. destruct Un.
  - exists h, d, x, z, clock, en, ww, nx. split; [exact D|]. split; [exact B|]. split; [|exact R]. unfold came_to. rewrite D, B, length_app. destruct x; [exfalso; exact (RefSeat.nothing_said _ _ _ _ R)|cbn; lia].
Qed.

(** ** The rest of a request is not taken for another *)
(** [told] has one [Began] for a connection because the HF history of the
    origin server there has one request: taken, refused, or begun and
    never ended.  This holds of every execution, so of each that goes on
    from here. *)
Theorem one_begun e c i k : Real e -> nth_error (w_ups (r_world e)) c = Some (i, k) -> let s := fst (RefRelayJoint.server_at (r_svs e) c) in length (s_log s) + (if begun s then 1 else 0) <= 1.
Proof.
  intros (_ & S & _) N s. destruct (stands_joined _ _ _ S) as (_ & _ & J). destruct (J _ _ _ N) as (_ & Jo & _). fold s in Jo.
  assert (L : length (c_sent k) <= 1) by (destruct (one_sent _ _ _ _ _ _ S N) as [->|(q & ->)]; cbn; lia). pose proof (jo_logged _ _ Jo). pose proof (jo_early _ _ Jo). destruct (begun s); [specialize (H0 eq_refl)|]; lia.
Qed.

(** ** What is on a stream *)
(** For what the user has received: an answer passed on is put down to the
    request of that stream alone, octet for octet; one of the proxy's own
    to no request. *)
Theorem on_stream e : Real e -> forall p cnt n s, whole_early (r_sys e) (r_world e) p -> counts (r_sys e) cnt -> Mirror (r_sys e) cnt n (emitted n p) s ->
  forall i r, In (i, r) (c_got (side (r_sys e))) -> interim (rsp_status r) = false -> length (filter (fun q => fst q =? i) (st_out s)) = n i /\
  forall z, In (i, z) (st_out s) -> match z with Some A => via r <> [] /\ exists m, 0 < m /\ A = repeat i m | None => via r = [] end.
Proof.
  intros Re p cnt n s [O Al] Cn M i r I F. pose proof Re as ((u0 & U & C) & S & _). destruct (got_placed _ _ _ S _ _ I F) as (T & h & Fa). pose proof (Al _ T eq_refl) as P. destruct (mi_out _ _ _ _ _ M) as [H1 H2]. split.
  - destruct (n i) as [|m] eqn:E; [|rewrite <- E; apply H2, emitted_in; split; [exact P|]; intros j [= <-]; lia].
    destruct (filter _ _) as [|[j z] l] eqn:Fi; [reflexivity|exfalso]. assert (J : In (j, z) (filter (fun q => fst q =? i) (st_out s))) by (rewrite Fi; now left). apply filter_In in J as [J Q]. apply Nat.eqb_eq in Q. cbn in Q. subst j.
    destruct (H1 _ _ J) as [K _]. apply emitted_in in K as [_ K]. specialize (K _ eq_refl). lia.
  - intros z J. destruct (H1 _ _ J) as [_ Z]. pose proof (ea_true _ _ _ O) as Tr. destruct z as [A|].
    + destruct Z as (c & b & m & Us & _ & -> & L). apply emitted_in in Us as [Us _]. split; [exact (proj1 (source_seen _ _ _ S _ _ _ _ Fa (Tr _ Us) eq_refl) Logic.I)|]. exists m. split; [lia|reflexivity].
    + destruct Z as [(c & Us)|Us]; apply emitted_in in Us as [Us _]; pose proof (proj2 (source_seen _ _ _ S _ _ _ _ Fa (Tr _ Us) eq_refl)) as X; cbn in X; destruct (via r); try reflexivity; destruct X; discriminate.
Qed.

(** ** The verdict (TR34) *)
(** [judged e]: [e] can be told so, and whatever tells it is judged right,
    with every request read as it was written. *)
Definition judged e := (exists p s, whole_early (r_sys e) (r_world e) p /\ Shows e p s) /\ forall p s, Shows e p s -> Judge s /\ Right s /\ BoundaryOK s.
Theorem judged_real e : Real e -> judged e.
Proof.
  intros Re. split; [|intros p s; exact (shows_judge e p s Re)]. pose proof Re as ((u0 & U & C) & S & _). destruct (early_exists _ _ _ _ U C S) as (p & W).
  destruct (ground_all e Re p (came_to (r_sys e)) (fun _ => 1) (proj1 W)) as (s & _ & Sh & _); [intros c L; lia|]. exists p, s. split; [exact W|].
  assert (E : emitted (fun _ => 1) p = p) by (unfold emitted; clear; induction p as [|x p IH]; [reflexivity|]; cbn [filter]; rewrite IH; now destruct x). now rewrite E in Sh.
Qed.
Theorem judge_verdict e : Real e -> (TRObs.Safe Real judged st near_run (near_run e) <-> st e) /\ ~ TRObs.Viol Real judged near_run (near_run e) /\ (TRObs.Pending Real judged st near_run (near_run e) <-> ~ st e).
Proof.
  intros D. pose proof (judged_real _ D) as K.
  assert (En : TRObs.Enough Real judged st near_run) by (intros a b Da Db Q; split; [split; intros _; now apply judged_real|split; apply near_st; congruence]).
  destruct (TRObs.enough _ _ _ _ e En D) as (A & B & C). rewrite A, B, C. tauto.
Qed.

(** ** The executions of RS-II to RS-V, again *)
Definition user_has y := map (fun p => (fst p, rsp_status (snd p), match via (snd p) with [] => false | _ => true end)) (c_got (side y)).
Lemma has_get y i st0 v : user_has y = [(i, st0, v)] -> 200 <= st0 -> exists r, In (i, r) (c_got (side y)) /\ interim (rsp_status r) = false /\ (if v then via r <> [] else via r = []).
Proof.
  unfold user_has. destruct (c_got (side y)) as [|[j r] [|? ?]]; try discriminate. intros [= -> <- <-] L. exists r. split; [now left|]. split.
  - unfold interim. destruct (Nat.ltb_spec (rsp_status r) 200); [lia|]. now rewrite ?andb_false_r.
  - now destruct (via r).
Qed.
(** What is on stream 0 once [n 0] octets of its answer went out: all are
    put down to request 0, or all are the proxy's own. *)
Definition Stream e (passed : bool) := forall p cnt n s, whole_early (r_sys e) (r_world e) p -> counts (r_sys e) cnt -> Mirror (r_sys e) cnt n (emitted n p) s ->
  length (filter (fun q => fst q =? 0) (st_out s)) = n 0 /\ forall z, In (0, z) (st_out s) -> if passed then exists m, 0 < m /\ z = Some (repeat 0 m) else z = None.
Lemma stream_of e st0 v : Real e -> user_has (r_sys e) = [(0, st0, v)] -> 200 <= st0 -> Stream e v.
Proof.
  intros Re Sh L p cnt n s W Cn M. destruct (has_get _ _ _ _ Sh L) as (r & I & F & V). destruct (on_stream e Re p cnt n s W Cn M _ _ I F) as [Z H]. split; [exact Z|].
  intros z J. specialize (H _ J). destruct v, z as [A|]; try contradiction; try reflexivity.
  - destruct H as (_ & m & Lm & ->). eauto.
  - destruct H as (H & _). contradiction.
Qed.
Lemma some_run y : (exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y) -> exists e, Real e /\ r_sys e = y.
Proof. intros (u0 & U & C). destruct (closed_stands _ _ U C) as (svs & w & S). destruct (real_exists _ _ _ _ U C S) as (p & R). exists (RSApart.Run y svs w p). auto. Qed.
(** The system, the status that the user got, whether the answer was passed
    on, and how much of the request the origin server read. *)
Definition cases : list (system * nat * bool * nat) :=
  [(early_413, 413, true, 63); (RefClosedEx.cut_head, 400, true, 1); (behind_back, 502, false, 10); (RSStatusEx.lost_unread, 502, false, 0); (RSStatusEx.lost_answered, 502, false, 39)].
Lemma cases_are y st0 v m : In (y, st0, v, m) cases -> user_has y = [(0, st0, v)] /\ came_to y 0 = m /\ 200 <= st0 /\ RSFaithful.at_rest (y_relay y) /\ answered y /\ exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y.
Proof.
  assert (P : forall y0 st1 v0 m0, user_has y0 = [(0, st1, v0)] -> came_to y0 0 = m0 -> (200 <=? st1) = true -> RSFaithful.at_rest (y_relay y0) -> answered y0 -> (exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y0) -> (y0, st1, v0, m0) = (y, st0, v, m) ->
    user_has y = [(0, st0, v)] /\ came_to y 0 = m /\ 200 <= st0 /\ RSFaithful.at_rest (y_relay y) /\ answered y /\ exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y).
  { intros y0 st1 v0 m0 H1 H2 H3 H4 H5 H6 [= <- <- <- <-]. apply Nat.leb_le in H3. auto 7. }
  unfold cases. intros [I|[I|[I|[I|[I|[]]]]]]; refine (P _ _ _ _ _ _ _ _ _ _ I); try (vm_compute; reflexivity); try (unfold RSFaithful.at_rest; vm_compute; exact Logic.I).
  - destruct early_real as (U & C & _). exists one_post. split; assumption.
  - destruct RefClosedEx.head_cut_short as (U & C & _). exists RefClosedEx.one_head. split; assumption.
  - destruct RSStatusEx.lost_same as (U & C & _). exists RSStatusEx.one_get. split; [exact U|]. unfold behind_back. cbn [fold_left]. do 7 apply RefClosedEx.bid_closed. exact C.
  - destruct RSStatusEx.lost_same as (U & C & _ & _). exists RSStatusEx.one_get. split; assumption.
  - destruct RSStatusEx.lost_same as (U & _ & C & _). exists RSStatusEx.one_get. split; assumption.
Qed.
Theorem judge_again y st0 v m : In (y, st0, v, m) cases -> user_has y = [(0, st0, v)] /\ came_to y 0 = m /\ (exists e, Real e /\ r_sys e = y) /\
  forall e, Real e -> r_sys e = y -> judged e /\ st e /\ TRObs.Safe Real judged st near_run (near_run e) /\ Stream e v.
Proof.
  intros I. destruct (cases_are _ _ _ _ I) as (Sh & Ca & L & Ar & An & C). split; [exact Sh|]. split; [exact Ca|]. split; [exact (some_run _ C)|]. intros e Re E. subst y.
  assert (D : st e) by exact (answered_done _ _ _ (proj1 (proj2 Re)) Ar An). split; [exact (judged_real _ Re)|]. split; [exact D|]. split; [exact (proj2 (proj1 (judge_verdict _ Re)) D)|exact (stream_of _ _ _ Re Sh L)].
Qed.
(** In two of them the origin server never had the request whole, and its
    answer was passed on.  The first machine refuses both. *)
Theorem unread_again y e : y = early_413 \/ y = RefClosedEx.cut_head -> Real e -> r_sys e = y ->
  told (r_sys e) (r_world e) (Use 0 0 0) /\ (forall j b, ~ told (r_sys e) (r_world e) (Consumed 0 j b)) /\ judged e.
Proof.
  intros E Re Q. split; [|split; [|exact (judged_real _ Re)]].
  - pose proof Re as ((u0 & U & C) & S & _).
    assert (Sh : exists st0, user_has y = [(0, st0, true)] /\ 200 <= st0) by (destruct E as [->| ->]; [exists 413|exists 400]; (split; [vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity])).
    destruct Sh as (st0 & Sh & L). rewrite <- Q in Sh. destruct (has_get _ _ _ _ Sh L) as (r & I & F & V). destruct (got_placed _ _ _ S _ _ I F) as (T & h & Fa).
    destruct (place_settled _ _ _ T) as (x & Hx & Sx & _). pose proof (proj2 (source_seen _ _ _ S _ _ _ _ Fa Hx Sx) V) as X. destruct x as [| | | | |j c k| | | |]; try contradiction. cbn in Sx. subst j. assert (k = 0) as -> by (inversion Hx; reflexivity).
    destruct (use_done _ _ _ S _ _ Hx) as (h1 & r1 & m1 & k1 & u1 & _ & N & _). pose proof (proj1 (hasty_reached _ E)) as Hy. pose proof (ha_wire _ Hy) as (v & W). assert (Ph : r_phase (y_relay y) = Finishing) by (destruct E as [->| ->]; vm_compute; reflexivity). rewrite <- Q in W, Ph.
    destruct (RSStatusEx.one_upstream _ _ _ _ S Ph W) as (k2 & Uk & _). rewrite Uk in N. destruct c as [|[|c]]; try discriminate N. exact Hx.
  - intros j b H. destruct (proj1 (hasty_reached _ E)) as [_ (h & d & D & _ & No) _ _ _]. rewrite <- Q in D. inversion H; subst. match goal with X : nth_error (y_desks _) 0 = Some (?h', _) |- _ => rewrite D in X; injection X as <- <- end. exact (No _ _ _ ltac:(eassumption)).
Qed.
(** The 417 of RS-III: the answer is settled, none of it went out, and the
    user has gone.  With [Place] where octets go out there is none. *)
Theorem none_out e : Real e -> forall p cnt s, Mirror (r_sys e) cnt (fun _ => 0) (emitted (fun _ => 0) p) s -> st_out s = [] /\ forall i, ~ In (Place i) (st_log s).
Proof.
  intros _ p cnt s M. assert (N : forall i, ~ In (Place i) (emitted (fun _ => 0) p)) by (intros i I; apply emitted_in in I as [_ I]; specialize (I _ eq_refl); lia).
  split; [|rewrite (mi_log _ _ _ _ _ M); exact N]. destruct (st_out s) as [|[i z] o] eqn:E; [reflexivity|]. destruct (N i). apply (ou_put _ _ _ _ (mi_out _ _ _ _ _ M) i z). rewrite E. now left.
Qed.
Lemma nat_there {A} i (v : A) l : In (i, v) l -> is_in (by_nat i l) = true.
Proof.
  intros I. unfold by_nat. destruct (find _ l) eqn:F; [reflexivity|]. pose proof (find_none _ _ F _ I) as X. cbn in X. rewrite Nat.eqb_refl in X. discriminate X.
Qed.
(** What a history has settled, its state has selected. *)
Lemma settled_selected s i x : In x (st_log s) -> settling i x -> TRPlace.Selected s i.
Proof.
  intros I Se. unfold TRPlace.Selected. destruct x as [| | | | |j c k|j c k|j| |]; try contradiction; cbn in Se; subst j.
  - apply in_used in I. exact (nat_there _ _ _ I).
  - exact (nat_there _ _ _ (mine_in _ _ (or_intror (ex_intro _ c (ex_intro _ k I))))).
  - exact (nat_there _ _ _ (mine_in _ _ (or_introl I))).
Qed.
(** The same execution, whatever its history: the proxy has settled on the
    417, has written no octet, and the user has nothing.  Told by what was
    written, the answer is selected, is not emitted, has no [Place]; and
    the execution is judged right. *)
Lemma quiet_again y e : r_sys e = y -> Real e -> r_phase (y_relay y) = Finishing -> r_out (y_relay y) <> [] ->
  (let t := d_sent (ledger (y_trace y)) ++ r_out (y_relay y) in 12 <= length t /\ RSStatusEx.status_at t = 417) -> c_got (side y) = [] /\ d_sent (ledger (y_trace y)) = [] ->
  RSStatusEx.status_at (r_out (y_relay y)) = 417 /\ told y (r_world e) (Place 0) /\ s_out (w_srv (r_world e)) = [] /\ c_got (side y) = [] /\
  forall p, whole_early y (r_world e) p -> forall cnt, counts y cnt -> exists s, Mirror y cnt (fun _ => 0) (emitted (fun _ => 0) p) s /\ Shows e (emitted (fun _ => 0) p) s /\
    TRPlace.Selected s 0 /\ ~ TRPlace.Emitted s 0 /\ st_out s = [] /\ (forall i, ~ In (Place i) (st_log s)) /\ Judge s /\ Right s /\ BoundaryOK s.
Proof.
  intros <- Re Ph Ne T [G O]. pose proof Re as (_ & S & _). destruct (settled_unsent _ _ _ S Ph Ne T O) as [Pl So].
  split; [cbv zeta in T; rewrite O in T; exact (proj2 T)|]. split; [exact Pl|]. split; [exact So|]. split; [exact G|]. intros p [Ea Al] cnt Cn.
  destruct (ground_all e Re p cnt (fun _ => 0) Ea Cn) as (s & M & Sh & J). exists s. destruct (none_out e Re _ _ _ M) as [E N]. split; [exact M|]. split; [exact Sh|].
  split; [|split; [intros (z & Z); rewrite E in Z; destruct Z|split; [exact E|split; [exact N|exact J]]]].
  destruct (place_settled _ _ _ Pl) as (x & Hx & Sx & _). apply (settled_selected s 0 x); [|exact Sx]. rewrite (mi_log _ _ _ _ _ M). apply emitted_in. split; [apply Al; [exact Hx|now destruct x]|]. intros i ->. destruct Sx.
Qed.
Theorem told_whole_again : (exists e, Real e /\ r_sys e = RSTwoWays.told_whole) /\ forall e, Real e -> r_sys e = RSTwoWays.told_whole ->
  RSStatusEx.status_at (r_out (y_relay (r_sys e))) = 417 /\ told (r_sys e) (r_world e) (Place 0) /\ s_out (w_srv (r_world e)) = [] /\ c_got (side (r_sys e)) = [] /\
  (forall p, whole_early (r_sys e) (r_world e) p -> forall cnt, counts (r_sys e) cnt -> exists s, Mirror (r_sys e) cnt (fun _ => 0) (emitted (fun _ => 0) p) s /\ Shows e (emitted (fun _ => 0) p) s /\
    TRPlace.Selected s 0 /\ ~ TRPlace.Emitted s 0 /\ st_out s = [] /\ (forall i, ~ In (Place i) (st_log s)) /\ Judge s /\ Right s /\ BoundaryOK s) /\
  judged e /\ st e /\ TRObs.Safe Real judged st near_run (near_run e).
Proof.
  split.
  - apply some_run. destruct RSTwoWays.two_ways as (U & C & _). eexists. split; [exact U|exact C].
  - intros e Re E. destruct told_facts as (Ph & Ne & T & _). rewrite <- E in Ph, Ne, T. pose proof told_quiet as Q. rewrite <- E in Q.
    destruct (quiet_again _ _ eq_refl Re Ph Ne T Q) as (H1 & H2 & H3 & H4 & H5). destruct (told_same_verdict _ Re E) as (_ & D & _). do 5 (split; [assumption|]). split; [exact (judged_real _ Re)|]. split; [exact D|exact (proj2 (proj1 (judge_verdict _ Re)) D)].
Qed.
