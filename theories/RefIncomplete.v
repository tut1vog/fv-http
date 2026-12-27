(** REF-X04.  Messages that stop short: a connection that ends, is lost or
    runs out of time after the header section of a message and before its
    end.

    HF states what the recipient owes as actions: the message is recorded
    as incomplete, and the connection is closed where a length was
    announced ([HFH1Receive.record_end]).  Here the programs' own commands
    are read as those actions, and every interruption is shown to lead to
    them:

    - the client says that the response is incomplete and gives the
      connection up, after at most the rest of what it was writing
      ([user_cut]); the response is not reported;
    - the proxy closes the upstream connection and answers with 502
      ([relay_cut]); nothing of the partial response is passed on;
    - the origin server and the downstream side of the proxy take no
      request out of what came and close after at most an error response
      ([desk_cut], [relay_down_cut], [relay_down_course]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RRole Mono HFContext HFOctets HFGiven HFH1Detail HFH1CoverageTransfer HFServerRead HFClientRead HFClientConn HFServerConn.
From FvHttp Require RefStream.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefVerdict RefClient RefOutbound RefTransport RefEndpoint RefUser RefProxy RefRelay RefTimed RefDesk.
From FvHttp Require Import HFH1Receive.
Import ListNotations.

(** ** What cannot be read *)
Lemma ended_reason reason : ending_of reason <> EOpen.
Proof. unfold ending_of. destruct reason; intros E; discriminate E. Qed.

Lemma response_unread ro m x minor st rs fs data reason : RHead rlenient x (1,minor) st rs fs data ->
  interrupted (rp_base rlenient) (rsp_kind m st fs) fs data reason ->
  forall r z c, client_says ro (ending_of reason) m x <> CRead r z c.
Proof.
  intros H I r z c E. pose proof (client_says_ok ro (ending_of reason) m x) as V. rewrite E in V. inversion V as [? ? ? R| | | | |]; subst.
  inversion R as [? ? minor' st' rs' fs' x1 b tr ? c0 ? H' V1 B _]; subst.
  destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ H H') as (Ve & -> & _ & S & ->). injection Ve as ->.
  destruct (rsp_kind_reads _ _ _ _ _ _ _ _ _ _ _ B) as (A & Eo & _).
  assert (K : rsp_kind m st' fs' = rsp_kind m st' fs) by (unfold rsp_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity).
  rewrite K in A, Eo. unfold interrupted in I. destruct (rsp_kind m st' fs) eqn:Kd.
  4: { rewrite I in Eo. specialize (Eo eq_refl). cbn in Eo. discriminate Eo. }
  all: try (inversion I as [? [? _]|? _|? ? _]; discriminate).
  - refine (unfinished _ _ _ _ _ _ _ I _). exact A.
  - refine (unfinished _ _ _ _ _ _ _ I _). cbn [ReadsAs] in A |- *. destruct A as (A1 & A2 & A3 & A4). split; [exact A1|]. split; [exact A2|].
    inversion I as [? [_ (n & An & L)]|? _|? ? _]; [|discriminate|discriminate]. pose proof (announces_sim _ _ _ S An) as Cl. now rewrite <- Cl.
Qed.
Lemma response_cut ro m x minor st rs fs data reason : RHead rlenient x (1,minor) st rs fs data ->
  interrupted (rp_base rlenient) (rsp_kind m st fs) fs data reason ->
  client_says ro (ending_of reason) m x = CRefuse \/ client_says ro (ending_of reason) m x = CIncomplete.
Proof.
  intros H I. pose proof (response_unread ro _ _ _ _ _ _ _ _ H I) as N. pose proof (client_says_ok ro (ending_of reason) m x) as V.
  destruct (client_says ro (ending_of reason) m x) as [r z c| | | |]; auto.
  - destruct (N _ _ _ eq_refl).
  - inversion V as [| | | |E|]. destruct (ended_reason _ E).
  - inversion V as [| | | | |_ E]. subst x. destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & X & Ne & _). symmetry in X. apply app_eq_nil in X as [-> _]. contradiction.
Qed.

(** The same for a request; its content never ends with the connection. *)
Lemma request_unread e x m t minor fs data q z c : Head lenient_req x (m,t,(1,minor)) fs data ->
  partial lenient_req (request_kind fs) fs data -> m <> s_CONNECT -> server_says reader e x <> SRead q z c.
Proof.
  intros H I M E. apply read_req in E. apply (Req_mono _ _ (profile_le_lenient_req reader eq_refl)) in E.
  inversion E as [? m' t' maj minor' fs' x1 b tr ? f ? H' _ _ _ _ B _]; subst.
  destruct (head_one _ _ _ _ _ _ _ _ H H') as (Ve & S & ->). injection Ve as <- <- <- <-.
  assert (B' : Body lenient_req minor fs' x1 b tr z f).
  { unfold ReqBody in B. destruct (bytes_eqb m s_CONNECT) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|exact B]. }
  apply method_independent in B'. unfold request_kind in *. rewrite <- (coded_kind_sim _ _ _ _ S) in B'.
  refine (unfinished _ _ _ _ _ _ _ I _). destruct (coded_kind fs KFault KEmpty) eqn:K; try exact B'.
  cbn [ReadsAs] in B' |- *. destruct B' as (A1 & A2 & A3 & A4). split; [exact A1|]. split; [exact A2|].
  inversion I as [? [_ (n & An & L)]|? _|? ? _]; [|discriminate|discriminate]. now rewrite <- (announces_sim _ _ _ S An).
Qed.

Lemma not_blank x rl fs data : Head lenient_req x rl fs data -> blank x = false.
Proof.
  intros H. destruct (blank x) eqn:B; [exfalso|reflexivity]. revert B. induction H as [x x1 rl fs x' _ E _ IH|x c x1 rl fs x' E L _]; intros B.
  - exact (IH (proj2 (blank_pline _ _ _ _ _ B E))).
  - rewrite (proj1 (blank_pline _ _ _ _ _ B E)) in L. exact (reqline_nonempty _ _ _ L eq_refl).
Qed.
Lemma request_cut reason x m t minor fs data : Head lenient_req x (m,t,(1,minor)) fs data ->
  partial lenient_req (request_kind fs) fs data -> m <> s_CONNECT -> exists st, server_says reader (ending_of reason) x = SRefuse (Some st).
Proof.
  intros H I M. assert (N : forall q r c, server_says reader (ending_of reason) x <> SRead q r c) by (intros; eapply request_unread; eassumption).
  unfold server_says in *. destruct (spec reader x) as [q r c|st|]; [|eauto|].
  - destruct (N q r c eq_refl).
  - rewrite (not_blank _ _ _ _ H). destruct reason; cbn [ending_of]; eauto.
Qed.

(** ** The client *)
Definition user_does (c : command) : list HFH1CoverageTransfer.action :=
  match c with
  | Broken => [MarkIncomplete; ClosePeer]
  | Report _ _ complete => if complete then [] else [MarkIncomplete]
  | Finished false => [ClosePeer]
  | _ => [] end.
(** The response that is due broke off. *)
Definition user_cut_off u st minor rs fs data reason := exists q os, reads (u_conn u) /\ c_wait (u_conn u) = q :: os /\ c_end (u_conn u) = ending_of reason /\
  RHead rlenient (c_in (u_conn u)) (1,minor) st rs fs data /\ interrupted (rp_base rlenient) (rsp_kind (req_method q) st fs) fs data reason.
Theorem user_cut u st minor rs fs data reason : user_cut_off u st minor rs fs data reason ->
  let (c,v) := user_next u in
  writable u = [] /\ c = Broken /\ c_mode (u_conn v) = MClosed /\ c_got (u_conn v) = c_got (u_conn u) \/
  writable u <> [] /\ c = Write (writable u) /\ v = u /\ forall n, user_cut_off (user_did v (Wrote n)) st minor rs fs data reason.
Proof.
  intros (q & os & Rd & W & E & H & I).
  assert (Ab : forall k, c_mode k = MSend \/ c_mode k = MQuiet \/ c_mode k = MClosed -> c_mode (paced_client k Abort) = MClosed /\ c_got (paced_client k Abort) = c_got k).
  { intros k. unfold paced_client, client. intros [M|[M|M]]; rewrite M; auto. }
  assert (Mo : c_mode (u_conn u) = MSend \/ c_mode (u_conn u) = MQuiet \/ c_mode (u_conn u) = MClosed) by (destruct Rd; auto).
  assert (Po : paced_client (u_conn u) Poll = shut (u_conn u)).
  { cbn [paced_client]. unfold client, poll. rewrite W, E. destruct (response_cut RoleUA _ _ _ _ _ _ _ _ H I) as [X|X]; rewrite X; destruct Rd as [->| ->]; reflexivity. }
  assert (Re : user_receive u = over (with_conn u (shut (u_conn u))) Broken \/ user_receive u = over u Broken).
  { unfold user_receive. destruct (u_fault u); [now right|]. rewrite W. unfold guarded_poll. rewrite Po. cbn [shut c_got].
    rewrite (proj2 (nth_error_None _ _) (Nat.le_refl _)). now left. }
  assert (Go : let (c,v) := user_receive u in c = Broken /\ c_mode (u_conn v) = MClosed /\ c_got (u_conn v) = c_got (u_conn u)).
  { destruct Re as [-> | ->]; unfold over; (split; [reflexivity|]); cbn [with_conn u_conn].
    - exact (Ab (shut (u_conn u)) (or_intror (or_intror eq_refl))).
    - exact (Ab _ Mo). }
  unfold user_next. destruct (writable u) as [|b w] eqn:Wr.
  2: { right. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. intros n. exists q,os. cbn [user_did u_conn paced_client]. unfold client.
    destruct Rd as [M|M]; rewrite M; cbn; rewrite ?M; (split; [unfold reads; cbn; auto|]); auto. }
  destruct (u_todo u) as [|x rest]; [destruct (user_receive u); left; split; [reflexivity|exact Go]|].
  destruct (_ || _) eqn:St; [|destruct (user_receive u); left; split; [reflexivity|exact Go]]. cbv zeta.
  assert (Same : paced_client (u_conn u) (RefClient.Start x) = u_conn u).
  { cbn [paced_client]. destruct (may_start _); [|reflexivity]. unfold client. replace (ready (u_conn u)) with false; [destruct (c_mode (u_conn u)); reflexivity|].
    unfold ready. rewrite E. destruct (c_mode (u_conn u)), (c_left (u_conn u)), reason; reflexivity. }
  rewrite Same. replace (writable _) with (writable u) by reflexivity. rewrite Wr. unfold over. cbn [with_conn u_conn]. left. split; [reflexivity|]. split; [reflexivity|]. apply Ab. exact Mo.
Qed.
Corollary user_records u st minor rs fs data reason q os : user_cut_off u st minor rs fs data reason -> c_wait (u_conn u) = q :: os -> writable u = [] ->
  recorded (req_method q) (c_in (u_conn u)) st minor rs fs data reason (user_does (fst (user_next u))).
Proof.
  intros C W Wr. pose proof (user_cut _ _ _ _ _ _ _ C) as X. destruct C as (q' & os' & _ & W' & _ & H & _). rewrite W in W'. injection W' as <- <-.
  split; [exact H|]. intros _. destruct (user_next u) as [c v]. destruct X as [(_ & -> & _)|(Ne & _)]; [cbn; auto|contradiction].
Qed.

(** ** The proxy, reading upstream *)
(** Its own 502 in the place of the response is the record. *)
Definition relay_does q (next : order * relay) : list HFH1CoverageTransfer.action :=
  (if bytes_eqb (r_out (snd next)) (unavailable q) then [MarkIncomplete; HFH1CoverageTransfer.Reply 502] else []) ++
  match fst next with Release => [ClosePeer] | _ => [] end.
Theorem relay_cut r q tail last x st minor rs fs data reason : r_phase r = Hearing q tail last (ending_of reason) x -> r_out r = [] ->
  RHead rlenient x (1,minor) st rs fs data -> interrupted (rp_base rlenient) (rsp_kind (req_method q) st fs) fs data reason ->
  relay_next r = (Release, mkRelay (r_down r) (r_dend r) (unavailable q) Finishing) /\
  recorded (req_method q) x st minor rs fs data reason (relay_does q (relay_next r)).
Proof.
  intros P O H I. assert (N : relay_next r = (Release, mkRelay (r_down r) (r_dend r) (unavailable q) Finishing)).
  { unfold relay_next. rewrite O, P. unfold proxy_out. destruct (response_cut RoleProxy _ _ _ _ _ _ _ _ H I) as [X|X]; rewrite X; reflexivity. }
  split; [exact N|]. split; [exact H|]. intros _. rewrite N. unfold relay_does. cbn [fst snd r_out]. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl). cbn. auto 6.
Qed.

(** ** Requests, at the origin server and at the proxy *)
(** What came is recorded as incomplete by taking no request out of it. *)
Definition desk_does (s : decision) : list HFH1CoverageTransfer.action :=
  match s with
  | Send got r _ n => match got with None => [MarkIncomplete; HFH1CoverageTransfer.Reply (rsp_status r)] | _ => [] end ++ match n with Stop => [ClosePeer] | _ => [] end
  | Finish => [ClosePeer]
  | _ => [] end.
Theorem desk_cut d x p m t minor fs data reason : Head lenient_req x (m,t,(1,minor)) fs data -> m <> s_CONNECT ->
  partial lenient_req (request_kind fs) fs data ->
  record_end lenient_req (request_kind fs) fs data reason (desk_does (server (ending_of reason) x)) /\
  exists w, desk_decide d (Look (ending_of reason) x p) = Putting w Leave.
Proof.
  intros H M I. destruct (request_cut reason _ _ _ _ _ _ H I M) as (st & E).
  assert (S : server (ending_of reason) x = Send None (bare_answer st) (rser (bare_answer st)) Stop) by (unfold server; now rewrite E).
  split; [intros _; rewrite S; cbn; auto|]. unfold desk_decide, run_server, drive_with. rewrite S. eexists. reflexivity.
Qed.
Theorem relay_down_cut r m t minor fs data reason : r_phase r = Listening -> r_out r = [] -> r_dend r = ending_of reason ->
  Head lenient_req (r_down r) (m,t,(1,minor)) fs data -> m <> s_CONNECT -> partial lenient_req (request_kind fs) fs data ->
  exists st, relay_next r = (Proceed, mkRelay (r_down r) (r_dend r) (proxy_error st) Finishing).
Proof.
  intros P O E H M I. destruct (request_cut reason _ _ _ _ _ _ H I M) as (st & V). exists st.
  unfold relay_next. rewrite O, P, E. unfold proxy_in. now rewrite V.
Qed.

(** The downstream side of the proxy, order by order. The request it takes
    out of what came is the one that [proxy_in] reads; when there is none, the
    error answer is the record. The connection is closed by [Quit]. *)
Definition down_does r : list HFH1CoverageTransfer.action :=
  match r_out r, r_phase r with
  | [], Listening => match server_says reader (r_dend r) (r_down r) with
      | SRefuse (Some st) => if bytes_eqb (r_out (snd (relay_next r))) (proxy_error st) then [MarkIncomplete; HFH1CoverageTransfer.Reply st] else []
      | _ => [] end
  | _, _ => match fst (relay_next r) with Quit => [ClosePeer] | _ => [] end end.
(** The controller from [r] on: its own steps, and writes of any length,
    with what it did, up to and without the state it stands in. *)
Inductive Course (r : relay) : list HFH1CoverageTransfer.action -> relay -> Prop :=
| CR_here : Course r [] r
| CR_next acts v : Course r acts v -> Course r (acts ++ down_does v) (snd (relay_next v))
| CR_wrote acts v w n : Course r acts v -> fst (relay_next v) = WriteDown w -> n <= length w -> Course r (acts ++ down_does v) (relay_did v (SentDown n)).
Definition down_cut_off r m t minor fs data reason := r_phase r = Listening /\ r_out r = [] /\ r_dend r = ending_of reason /\
  Head lenient_req (r_down r) (m,t,(1,minor)) fs data /\ m <> s_CONNECT /\ partial lenient_req (request_kind fs) fs data.
(** Every course writes the error answer and nothing else, reads and dials
    nothing, and has recorded the request; where it quits, [record_end] is
    met by what it did. *)
Lemma eqb_same x : bytes_eqb x x = true.
Proof. now apply bytes_eqb_eq. Qed.
Theorem relay_down_course r m t minor fs data reason : down_cut_off r m t minor fs data reason -> exists st, server_says reader (r_dend r) (r_down r) = SRefuse (Some st) /\
  forall acts v, Course r acts v ->
    (v = r /\ acts = [] \/ r_phase v = Finishing /\ (exists done, proxy_error st = done ++ r_out v) /\ In MarkIncomplete acts) /\
    (fst (relay_next v) = Quit -> record_end lenient_req (request_kind fs) fs data reason (acts ++ down_does v)).
Proof.
  intros (P & O & E & H & M & I). destruct (request_cut reason _ _ _ _ _ _ H I M) as (st & V). rewrite <- E in V. exists st. split; [exact V|].
  destruct (relay_down_cut r m t minor fs data reason P O E H M I) as (st' & N).
  assert (Es : proxy_error st' = proxy_error st).
  { unfold relay_next in N. rewrite O, P in N. unfold proxy_in in N. rewrite V in N. symmetry. exact (f_equal (fun p => r_out (snd p)) N). }
  rewrite Es in N. clear st' Es.
  assert (D : down_does r = [MarkIncomplete; HFH1CoverageTransfer.Reply st]) by (unfold down_does; rewrite O, P, V, N; cbn [snd r_out]; now rewrite eqb_same).
  assert (G : forall acts v, Course r acts v -> v = r /\ acts = [] \/ r_phase v = Finishing /\ (exists done, proxy_error st = done ++ r_out v) /\ In MarkIncomplete acts).
  { induction 1 as [|acts v C IH|acts v w n C IH W L]; [now left| |].
    - right. destruct IH as [[-> ->]|(F & (done & X) & Y)].
      + rewrite N, D. cbn. split; [reflexivity|]. split; [now exists []|now left].
      + assert (S : snd (relay_next v) = v) by (unfold relay_next; rewrite F; now destruct (r_out v)). rewrite S.
        split; [exact F|]. split; [eauto|]. apply in_app_iff. now left.
    - right. destruct IH as [[-> ->]|(F & (done & X) & Y)]; [rewrite N in W; discriminate|]. split; [exact F|]. split; [|apply in_app_iff; now left].
      cbn [relay_did r_out]. exists (done ++ firstn n (r_out v)). now rewrite <- app_assoc, firstn_skipn. }
  intros acts v C. split; [now apply G|]. intros Q _. destruct (G _ _ C) as [[-> ->]|(F & _ & Y)]; [rewrite N in Q; discriminate|].
  split; [apply in_app_iff; now left|]. intros _. apply in_app_iff. right.
  unfold down_does. rewrite F, Q. destruct (r_out v); now left.
Qed.
(** And there is such a course to the end. *)
Theorem relay_down_quits r m t minor fs data reason : down_cut_off r m t minor fs data reason -> exists acts v, Course r acts v /\ fst (relay_next v) = Quit.
Proof.
  intros (P & O & E & H & M & I). destruct (relay_down_cut r m t minor fs data reason P O E H M I) as (st & N).
  pose proof (CR_next r _ _ (CR_here r)) as C. rewrite N in C. cbn [snd] in C. set (v := mkRelay _ _ _ _) in C.
  destruct (r_out v) as [|b w] eqn:W; [exists ([] ++ down_does r), v; split; [exact C|]; unfold relay_next; now rewrite W|].
  assert (X : fst (relay_next v) = WriteDown (r_out v)) by (unfold relay_next; rewrite W; reflexivity).
  eexists. eexists. split; [exact (CR_wrote r _ _ _ (length (r_out v)) C X (Nat.le_refl _))|]. unfold relay_next. cbn [relay_did r_out r_phase]. rewrite skipn_all. reflexivity.
Qed.
