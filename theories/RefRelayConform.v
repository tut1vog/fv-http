(** REF-X09 at the proxy: one statement for an execution, at any moment.

    There is one execution of the program, one state of HF's connections
    ([RefRelay.world]) with the same octets on every connection, and
    everything else is about these: the downstream connection is one
    careful run of HF's server ([RefWalk.Walk]) with what follows from it;
    the requests that it took are one session of HF's exchanges, each with
    the upstream connection of its own number
    ([RefRelaySession.relay_session]); and every upstream connection is a
    run of HF's client with its life.

    With any client and any upstream servers that are runs of HF's
    machines, the same state of the connections is also the joint one
    ([joint_holds]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFServerRead HFClientRead HFServerConn HFClientConn HFLimits HFSeq HFProxy HFIngressRun HFIngressExpect HFIngressTransaction.
From FvHttp Require HFH1Lifetime.
From FvHttp Require Import RefPolicy RefServer RefLife RefProxy RefWalk RefRelaySession RefRelay.
From FvHttp Require Import HFConn HFExpectConn HFInterleave RefRelayJoint.
From FvHttp Require RefUserLife.
Import ListNotations.

(** The requests, as exchanges: up to here, or up to the last thing that
    the connection was used for. [cur]: the connection upstream of the
    request that is under way. *)
Inductive exchanged (w : world) : Prop :=
| EX_under_way ups cur : Story HFIngressRun.Open (s_all (w_srv w)) (s_in (w_srv w)) (s_log (w_srv w)) (s_said (w_srv w)) ups -> w_ups w = ups ++ cur ->
    (cur = [] /\ s_mode (w_srv w) = Reading \/
     exists q k, cur = [(length (s_log (w_srv w)),k)] /\ s_mode (w_srv w) = Bodying q /\ exists b, c_sent k = [b] /\ FwdReq Should gateway q b) -> exchanged w
| EX_over : Closing (s_all (w_srv w)) (s_in (w_srv w)) (s_log (w_srv w)) (s_said (w_srv w)) (s_pre (w_srv w)) (w_ups w) -> exchanged w.
Lemma tracked_exchanges r w : tracks r w -> exchanged w.
Proof.
  destruct 1 as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb Lg P B Rq El Gp F Md Fi Sy|r w Hp B Hl Hw Cl].
  - apply EX_under_way with (ups := ups) (cur := []); [exact Sy|symmetry; apply app_nil_r|now left].
  - eapply EX_under_way; [exact Sy|reflexivity|]. right. exists q. eexists. split; [reflexivity|]. split; [reflexivity|]. exists b. split; [reflexivity|exact (proj1 F)].
  - now apply EX_over.
Qed.

(** An upstream connection: its run, and its life from the first request
    to its closing. *)
Definition upstream_life k := exists evs, RefUserLife.Trace upc k evs /\
  HFH1Lifetime.client_lifetime (evs ++ [HFH1Lifetime.Closed]) /\ (c_mode k = MClosed -> HFH1Lifetime.client_lifetime evs).
Lemma run_life k : KRun upc cfresh k -> upstream_life k.
Proof.
  intros R. destruct (RefUserLife.run_trace _ _ _ _ (RefUserLife.T_new upc) R) as (evs & T). cbn [app] in T.
  exists evs. split; [exact T|]. split; [exact (RefUserLife.trace_life _ _ _ T)|exact (RefUserLife.trace_closed _ _ _ T)].
Qed.
(** All but the one in use are closed. *)
Lemma tracked_retired r w : tracks r w -> forall i k, In (i,k) (w_ups w) -> c_mode k = MClosed \/ exists q, s_mode (w_srv w) = Bodying q /\ i = length (s_log (w_srv w)).
Proof.
  destruct 1 as [x e w0 a l g o past ups org Lg P [_ B] Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb Lg P [_ B] Rq El Gp F Md Fi Sy|r w Hp B Hl Hw Cl]; intros i k I; cbn [w_ups w_srv busy s_mode s_log] in *.
  - left. exact (proj2 (B _ _ I)).
  - apply in_app_iff in I as [I|[I|[]]]; [left; exact (proj2 (B _ _ I))|]. injection I as <- <-. right. eauto.
  - left. exact (proj2 (B _ _ I)).
Qed.

(** When the program is about to read, no request is waiting for a word
    about its content (RFC 9110 §10.1.1). *)
Lemma early_none x : proxy_early x = None -> forall q, preview x = Some q -> expects_continue q = false /\ req_method q <> s_CONNECT.
Proof.
  unfold proxy_early. intros E q P. rewrite P in E. destruct (expects_continue q); [discriminate|]. split; [reflexivity|].
  intros M. destruct (bytes_eqb (req_method q) s_CONNECT) eqn:B; [discriminate|]. rewrite M in B. discriminate.
Qed.
Lemma prompt r : fst (relay_next r) = ReadDown -> forall q, preview (r_down r) = Some q -> expects_continue q = false /\ req_method q <> s_CONNECT.
Proof.
  unfold relay_next. destruct (r_out r); [|discriminate]. destruct (r_phase r) as [|q u t l|q u t l|q t l e x|]; try discriminate.
  - destruct (proxy_in _ _); try discriminate. destruct (proxy_early _) eqn:E; [discriminate|]. intros _. now apply early_none.
  - destruct u; discriminate.
  - destruct (proxy_out _ _ _ _) as [| |? ? []]; discriminate.
Qed.

(** While the program listens for a request, every request before has its
    final response. *)
Lemma tracked_settled r w : tracks r w -> r_phase r = Listening -> Walk hop relay_dec (w_srv w :: w_past w) ->
  length (finished_in (w_srv w :: w_past w)) = length (begun_in (w_srv w :: w_past w)).
Proof.
  destruct 1 as [x e w0 a l g o past ups org Lg P [[_ A] B] Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb Lg P B Rq El Gp F Md Fi Sy|r w Hp B Hl Hw Cl]; intros L W.
  - now apply (between_done _ _ _ _ W).
  - cbn in L. destruct Fi as [([->| ->] & _)|[-> _]]; discriminate.
  - congruence.
Qed.

(** What was done for every request forwarded and every response passed on
    in the execution, however far back, also once the program is through:
    the target is known and may be served, the field sections are cleaned,
    trailers are dropped and a 206 stays readable ([RefEntries]). *)
Definition decided w :=
  (forall c i k, nth_error (w_ups w) c = Some (i,k) -> c_sent k = [] \/ exists q a, c_sent k = [a] /\ seen w i q /\ relay_req gateway q = Some a /\ RefEntries.request_duties q a) /\
  forall i h r, said_at (w_srv w) i h r ->
    match w_org w i h with
    | None => own_answer r
    | Some (c,n) => exists k q a u, nth_error (w_ups w) c = Some (i,k) /\ c_sent k = [a] /\ nth_error (c_got k) n = Some (0,u) /\ seen w i q /\ whole_for (w_srv w) i q r /\
        relay_req gateway q = Some a /\ passed_as (req_method q) u r /\ RefEntries.request_duties q a /\ RefEntries.response_duties a u r end.
Lemma all_decided w : relays w -> decided w.
Proof.
  intros R. destruct (relays_linked _ R) as [A B _ _]. split.
  - intros c i k N. destruct (A _ _ _ N) as [Z|(q & a & Z & O & _ & F & T)]; [now left|right]. exists q,a. do 3 (split; [assumption|]). now apply RefEntries.request_done.
  - intros i h r S. specialize (B _ _ _ S). destruct (w_org w i h) as [[c n]|]; [|exact B].
    destruct B as (k & q & a & u & N & O & Z & G & _ & (_ & F & T) & P & W). exists k,q,a,u. do 7 (split; [assumption|]). split; [now apply RefEntries.request_done|].
    destruct P as (b & last & Rb & U & ->). exact (RefEntries.response_done _ _ _ _ _ last F Rb U).
Qed.

Record relay_run (t : list event) (r : relay) (w : world) : Prop := {
  rr_exec : RelayExec t r;
  rr_world : relays w;
  rr_same : Corresponds t r w;
  (** downstream: the machine, and all that follows from its states; *)
  rr_machine : Walk hop relay_dec (w_srv w :: w_past w);
  rr_duties : duties hop relay_dec (w_srv w) (w_past w);
  rr_settled : r_phase r = Listening -> length (finished_in (w_srv w :: w_past w)) = length (begun_in (w_srv w :: w_past w));
  rr_prompt : fst (relay_next r) = ReadDown -> forall q, preview (r_down r) = Some q -> expects_continue q = false /\ req_method q <> s_CONNECT;
  (** the requests and responses as exchanges, with their connections; *)
  rr_exchanges : exchanged w;
  (** what was decided for each of them; *)
  rr_decided : decided w;
  (** every connection upstream. *)
  rr_upstream : forall c i k, nth_error (w_ups w) c = Some (i,k) -> KRun upc cfresh k /\ upstream_life k /\
    (c_mode k = MClosed \/ exists q, s_mode (w_srv w) = Bodying q /\ i = length (s_log (w_srv w))) }.
(** Every state of the connections that goes with the execution has all this, *)
Theorem relay_any t r w : RelayExec t r -> relays w -> Corresponds t r w -> relay_run t r w.
Proof.
  intros E R C. pose proof (relays_walk _ R) as W. constructor; auto.
  - exact (walk_gives hop relay_dec _ _ no_limits_ok W).
  - intros L. exact (tracked_settled _ _ (co_tracks _ _ _ C) L W).
  - exact (prompt r).
  - exact (tracked_exchanges _ _ (co_tracks _ _ _ C)).
  - now apply all_decided.
  - intros c i k N. pose proof (relays_up _ R _ _ _ N) as K. split; [exact K|]. split; [exact (run_life _ K)|].
    exact (tracked_retired _ _ (co_tracks _ _ _ C) _ _ (nth_error_In _ _ N)).
Qed.
(** and there is one, in which the server has closed when the program is
    through: then nothing has to be added to its life. *)
Theorem relay_holds t r : RelayExec t r -> exists w, relay_run t r w /\
  (fst (relay_next r) = Quit -> s_write (w_srv w) = WShut /\ HFH1Lifetime.server_lifetime Should (events (w_srv w :: w_past w))).
Proof.
  intros E. destruct (relay_history _ _ E) as (w0 & R0 & C0).
  assert (D : fst (relay_next r) = Quit \/ fst (relay_next r) <> Quit) by (destruct (fst (relay_next r)); auto; right; discriminate).
  destruct D as [Q|N]; [|exists w0; split; [now apply relay_any|contradiction]].
  destruct (quit_closed _ _ (co_tracks _ _ _ C0) (relays_linked _ R0) Q) as (w & P & T & W & S). pose proof (reaches_trans _ _ _ R0 P) as R.
  exists w. split; [apply relay_any; [exact E|exact R|constructor; [exact T|rewrite W; exact (co_wires _ _ _ C0)|exact (tracks_left _ _ T)]]|].
  intros _. split; [exact S|]. apply (walk_closed _ _ _ _ (relays_walk _ R)). now rewrite S.
Qed.

(** ** Among its peers *)
Theorem joint_holds cd sd dd lv t r kd svs : Joint cd sd dd lv t r kd svs -> length svs = length (d_ups (ledger t)) /\ exists w, relay_run t r w /\
  EJPath cd hop relay_dec BySent (kd,w_srv w) (w_srv w :: w_past w) /\
  forall c i k, nth_error (w_ups w) c = Some (i,k) -> exists s past, (nth_error svs c = Some (s,past) \/ c = length svs /\ s = sfresh /\ past = []) /\
    HFInterleave.run (link_to (line_down cd) (line_up sd dd lv) w c i) (Pt kd (w_srv w) (w_past w)) (Pt k s past).
Proof.
  intros J. destruct (joint_runs _ _ _ _ _ _ _ _ J) as (E & L & w & R & C & D & U). split; [exact L|]. exists w. split; [now apply relay_any|]. split; [exact D|exact U].
Qed.
