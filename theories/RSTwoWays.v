(** One execution, two histories, two verdicts (RS21, RS22, RS28).

    [stands] and [RSFate.Kept] say of the machines behind an execution that
    they are runs of HF's relation, that they have the octets of the
    execution, and what became of each connection upstream.  They do not say
    at which moment the proxy made up its mind.  In [told_whole] the user
    sends the whole of a request that asks for a 100, the proxy has all of
    it when it looks, and answers 417.  One history says so.  Another says
    that the proxy answered the header section alone, before it looked at
    the content.  HF allows both, on the same octets.  By the first the
    exchange has come to its end and is safe; by the second the request was
    never read whole, and the verdict is open.

    So these conditions do not settle the verdict.  What settles it is what
    the program did: [RSFaithful] takes that from the program, and by it
    this execution is safe ([told_safe]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RSer HFContext HFOctets HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed RefClosedEx.
From FvHttp Require Server HFUri RefUser RefRelayConform RefOriginRun RefLife RefWalk RefSeat HFLimits RSFate RefCore RefOutbound RefVerdict Mono RefPolicy HFIngress RSEx.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSHops RSTwo RSVerdict RSWhole RSStatusEx RSFaithful.
From FvHttp Require RSSeat.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The execution *)
(** The user waits for a 100 as long as it cares to, sends the content, and
    then loses its connection.  All that it sent reaches the proxy. *)
Definition tire y := match RefUser.user_next (y_user y) with (RefUser.Listen true,u) => Sys (RefUser.user_did u RefUser.TimedOut) false (y_trace y) (y_relay y) (y_desks y) | _ => y end.
Definition cut_off y := match RefUser.user_next (y_user y) with (RefUser.Listen _,u) => Sys (RefUser.user_did u (RefUser.Gone ELost)) false (y_trace y) (y_relay y) (y_desks y) | _ => y end.
Definition all_in := relay_turn (user_turn (cut_off (user_turn (tire (user_turn (system_open one_put)))))).
Definition told_whole := relay_turn all_in.
Lemma tire_closed u0 y : RefClosed.Closed u0 y -> y_gone y = false -> RefClosed.Closed u0 (tire y).
Proof.
  intros C G. destruct y as [u g t r ds]. cbn [y_gone] in G. subst g. unfold tire. cbn [y_user]. destruct (RefUser.user_next u) as [[| [|]| | |] v] eqn:N; try exact C. eapply CL_move; [exact C|]. now apply MV_user_tires.
Qed.
Lemma cut_closed u0 y : RefClosed.Closed u0 y -> y_gone y = false -> RefClosed.Closed u0 (cut_off y).
Proof.
  intros C G. destruct y as [u g t r ds]. cbn [y_gone] in G. subst g. unfold cut_off. cbn [y_user]. destruct (RefUser.user_next u) as [[| b| | |] v] eqn:N; try exact C. eapply CL_move; [exact C|]. eapply MV_user_ends; [exact N|discriminate|discriminate].
Qed.
Lemma whole_closed : RefClosed.Closed one_put all_in /\ RefClosed.Closed one_put told_whole.
Proof.
  assert (C : RefClosed.Closed one_put all_in).
  { apply relay_turns, user_turns, cut_closed; [|vm_compute; reflexivity]. apply user_turns, tire_closed; [|vm_compute; reflexivity]. apply user_turns. constructor. }
  split; [exact C|]. now apply relay_turns.
Qed.

(** ** The two histories *)
Lemma idle_shape r w : tracks r w -> r_phase r = Listening -> exists a l g o past ups org, w = mkWorld (idle a (r_down r) (r_dend r) l g o (r_out r)) past ups org /\
  length g = length l /\ past_ok (fun _ => False) (length l) past /\ numbered l ups /\ Story HFIngressRun.Open a (r_down r) l g ups.
Proof.
  destruct 1 as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb _ _ _ _ _ _ _ _ Fi|r w Hp _ _ _ _]; cbn [r_phase]; intros E.
  - exists a, l, g, o, past, ups, org. auto.
  - subst ph. destruct Fi as [([X|X] & _)|[X _]]; discriminate X.
  - congruence.
Qed.
(** The proxy, at the first request on its connection, has all of it. *)
Section Choice.
Variables (u0 : RefUser.user) (y : system) (q : request) (z : bytes) (c : bool).
Hypothesis (Fr : RefUser.u_conn u0 = cfresh) (C : RefClosed.Closed u0 y).
Hypothesis (Ph : r_phase (y_relay y) = Listening) (Ou : r_out (y_relay y) = []) (Nd : y_desks y = []) (Nu : d_ups (ledger (y_trace y)) = []).
Hypothesis (Rd : server_says RefCore.reader (r_dend (y_relay y)) (r_down (y_relay y)) = SRead q z c) (Ex : Server.expects_continue q = true) (Cm : HFIngress.compatible q).
Local Abbreviation x := (r_down (y_relay y)).
Local Abbreviation no := (reject_response (req_method q) 417).
Local Abbreviation y' := (Sys (y_user y) (y_gone y) (y_trace y) (snd (relay_next (y_relay y))) (y_desks y)).
Lemma chose : snd (relay_next (y_relay y)) = mkRelay x (r_dend (y_relay y)) (rser no) Finishing.
Proof. destruct (y_relay y) as [x0 e0 o0 p0]. cbn [r_out r_phase r_down r_dend] in *. subst o0 p0. unfold relay_next. cbn [r_out r_phase r_down r_dend]. unfold proxy_in. now rewrite Rd, Ex. Qed.
Lemma chose_now : fst (relay_next (y_relay y)) = Proceed.
Proof. destruct (y_relay y) as [x0 e0 o0 p0]. cbn [r_out r_phase r_down r_dend] in *. subst o0 p0. unfold relay_next. cbn [r_out r_phase r_down r_dend]. unfold proxy_in. now rewrite Rd, Ex. Qed.
Lemma from_here : exists svs w a o past org, behind y' svs /\ together RefClient.ua RefLife.origin RefOriginRun.early_decision BySent (y_trace y) (y_relay y) (side y) svs w /\
  w = mkWorld (idle a x (r_dend (y_relay y)) [] [] o []) past [] org /\ past_ok (fun _ => False) 0 past /\ Story HFIngressRun.Open a x [] [] [] /\
  forall w', reaches w w' -> tracks (snd (relay_next (y_relay y))) w' -> wires_of w' = wires_of w -> stands y' svs w'.
Proof.
  destruct (closed_behind _ _ Fr C) as (svs & B). destruct (RSFate.joint_kept _ _ _ _ _ _ _ _ (be_joint _ _ B)) as (w & T & _). pose proof (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) as Tr.
  destruct (idle_shape _ _ Tr Ph) as (a & l & g & o & past & ups & org & E & Lg & P & Nb & Sy). rewrite Ou in E.
  pose proof (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) as Wr. rewrite Ph in Wr. cbn [shown] in Wr.
  assert (U : ups = []) by (pose proof (f_equal d_ups Wr) as X; rewrite E, Nu in X; cbn [wires_of d_ups w_ups] in X; now destruct ups). subst ups.
  assert (L : l = []) by (destruct Nb as [[X _] _]; now destruct l). subst l. destruct g; [|discriminate Lg].
  assert (Ns : svs = []) by (pose proof (be_count _ _ B) as X; rewrite Nd in X; now destruct svs).
  assert (B' : behind y' svs).
  { constructor; cbn [y_trace y_relay y_desks].
    - change (side y') with (side y). apply JT_next. exact (be_joint _ _ B).
    - exact (be_count _ _ B).
    - rewrite chose. exact I.
    - intros c0 h k s past0 N. rewrite Nd in N. destruct c0; discriminate N. }
  exists svs, w, a, o, past, org. split; [exact B'|]. split; [exact T|]. split; [exact E|]. split; [exact P|]. split; [exact Sy|]. intros w' R T' W'.
  assert (C' : RefClosed.Closed u0 y').
  { eapply CL_move; [exact C|]. pose proof chose_now as Pr. destruct y as [yu yg yt yr yds]. apply MV_relay. now left. }
  apply (RSFate.together_stands u0); [exact C'|exact B'|].
  - cbn [y_trace y_relay]. change (side y') with (side y). destruct (joint_exec _ _ _ _ _ _ _ _ (be_joint _ _ B)) as [_ Len].
    eapply went_on; [exact T|exact Len|exact R|exact T'| |eapply quiet_fed; [exact T|reflexivity]|reflexivity]. rewrite W', Wr, chose. reflexivity.
Qed.
(** It says that it read the request; *)
Theorem way_whole : exists svs w, stands y' svs w /\ RSFate.Kept w /\ w_ups w = [] /\ s_log (w_srv w) = [Took q] /\ s_said (w_srv w) = [[no]].
Proof.
  destruct from_here as (svs & w & a & o & past & org & B & T & -> & P & Sy & Go).
  assert (Rq : Req lenient_req x q z c) by (exact (Mono.Req_mono _ _ (Mono.profile_le_lenient_req RefCore.reader eq_refl) _ _ _ _ (RefVerdict.read_req _ _ _ _ _ Rd))).
  destruct (answer_taken _ (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) a x (r_dend (y_relay y)) [] [] o past [] org eq_refl (Forall_nil _) (idle a x (r_dend (y_relay y)) [] [] o []) q z c [] no (rser no) true None RL_start)
    as (past' & org' & R' & _); try reflexivity; try discriminate; try exact Rq.
  - left. auto.
  - constructor.
  - exact (proj1 (proxy_error_wire _ 417 ltac:(cbn; auto))).
  - intros s' past' _ _ _. left. exists (req_method q), 417. split; [cbn; auto|reflexivity].
  - eexists svs, _. split; [|split; [|split; [|split]]]; [refine (Go _ R' _ _)| | | |]; cbn [w_ups w_srv s_log s_said map app]; try reflexivity.
    + rewrite chose. apply TK_over; cbn; auto; [intros ? ? []|]. apply CL_whole. apply (story_local (r_dend (y_relay y)) a x [] [] [] q z c 417 Sy eq_refl Rd Cm); [unfold forwardable; now rewrite Ex|cbn; auto|reflexivity].
    + intros [|c0] ? ? N; discriminate N.
Qed.
(** or it says that it answered the header section. *)
Theorem way_early : exists svs w, stands y' svs w /\ RSFate.Kept w /\ w_ups w = [] /\ s_log (w_srv w) = [].
Proof.
  destruct from_here as (svs & w & a & o & past & org & B & T & -> & P & Sy & Go).
  assert (Rq : Req lenient_req x q z c) by (exact (Mono.Req_mono _ _ (Mono.profile_le_lenient_req RefCore.reader eq_refl) _ _ _ _ (RefVerdict.read_req _ _ _ _ _ Rd))).
  assert (H : HeadOf x q) by (inversion Rq; subst; eexists; repeat split; eassumption).
  destruct (answer_early _ (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) a x (r_dend (y_relay y)) [] [] o past [] org eq_refl (Forall_nil _) q 417 RL_start P H ltac:(cbn; auto) ltac:(exists q; auto))
    as (w' & R' & L & W & Wi & Eu & Ea' & Ei & El & Eg & Ep).
  exists svs, w'. split; [|split; [|split; [exact Eu|exact El]]].
  - refine (Go _ R' _ Wi). rewrite chose. apply TK_over; cbn; auto; [rewrite Eu; intros ? ? []|]. rewrite Ea', Ei, El, Eg, Ep, Eu. apply CL_early with (q := q); [exact Sy|exact H|left; auto].
  - intros c0 ? ? N. rewrite Eu in N. destruct c0; discriminate N.
Qed.
End Choice.

(** ** The verdicts *)
Theorem two_ways : RefUser.u_conn one_put = cfresh /\ RefClosed.Closed one_put told_whole /\
  (exists svs w, stands told_whole svs w /\ RSFate.Kept w /\ TSafe J11 (both_hops (side told_whole) w svs)) /\
  (exists svs w, stands told_whole svs w /\ RSFate.Kept w /\ TGap J11 (both_hops (side told_whole) w svs)).
Proof.
  assert (U : RefUser.u_conn one_put = cfresh) by (vm_compute; reflexivity). destruct whole_closed as [C1 C2]. split; [exact U|]. split; [exact C2|].
  assert (Rd : exists q z c, server_says RefCore.reader (r_dend (y_relay all_in)) (r_down (y_relay all_in)) = SRead q z c /\ Server.expects_continue q = true /\ RefPolicy.connect_payload q = false /\
    c_sent (side all_in) = [q] /\ RSEx.plainb q = true).
  { do 3 eexists. split; [vm_compute; reflexivity|]. repeat split; vm_compute; reflexivity. }
  destruct Rd as (q & z & c & Rd & Ex & Cp & Sq & Pq). apply RSEx.plainb_ok in Pq. apply RefPolicy.payload_compatible in Cp.
  assert (Ph : r_phase (y_relay all_in) = Listening) by (vm_compute; reflexivity). assert (Ou : r_out (y_relay all_in) = []) by (vm_compute; reflexivity).
  assert (Nd : y_desks all_in = []) by (vm_compute; reflexivity). assert (Nu : d_ups (ledger (y_trace all_in)) = []) by (vm_compute; reflexivity).
  assert (E : told_whole = Sys (y_user all_in) (y_gone all_in) (y_trace all_in) (snd (relay_next (y_relay all_in))) (y_desks all_in)) by (vm_compute; reflexivity).
  assert (Cd : closed_down (side told_whole) = true) by (vm_compute; reflexivity). assert (Sd : side told_whole = side all_in) by (vm_compute; reflexivity). split.
  - destruct (way_whole _ _ _ _ _ U C1 Ph Ou Nd Nu Rd Ex Cp) as (svs & w & S0 & K & Eu & El & Eg). rewrite <- E in S0. exists svs, w. split; [exact S0|]. split; [exact K|]. apply (stands_exact _ _ _ S0 K). split.
    + intros i L. rewrite Sd, Sq in L. cbn in L. assert (i = 0) as -> by lia. rewrite El. split; [exists q; split; [reflexivity|exact (proj1 Pq)]|]. unfold vgroups. rewrite Eg. split; [cbn; lia|]. split; [left; reflexivity|right; exact Cd].
    + intros c0 i k N. rewrite Eu in N. destruct c0; discriminate N.
  - destruct (way_early _ _ _ _ _ U C1 Ph Ou Nd Nu Rd Ex Cp) as (svs & w & S0 & K & Eu & El). rewrite <- E in S0. exists svs, w. split; [exact S0|]. split; [exact K|]. apply (stands_gap _ _ _ S0 K). intros [T _].
    destruct (T 0 ltac:(rewrite Sd, Sq; cbn; lia)) as ((q0 & X & _) & _). rewrite El in X. discriminate X.
Qed.

(** ** What the program did settles it
    The proxy's program had read the request whole.  So every faithful
    history is safe, and the one that answers the header section alone is
    not faithful. *)
Lemma one_more t r n t' r' : RSFate.taken_by t r n -> t' = t -> r' = snd (relay_next r) -> RSFate.reads_now r = 1 -> RSFate.taken_by t' r' (n + 1).
Proof. intros T -> -> <-. exact (RSFate.TB_next _ _ _ T). Qed.
(** The same, of any execution without a connection upstream. *)
Lemma settled_alone y n q : RSFate.taken_by (y_trace y) (y_relay y) n -> 1 <= n -> c_sent (side y) = [q] -> target_known q -> closed_down (side y) = true -> at_rest (y_relay y) -> y_desks y = [] -> Settled y.
Proof.
  intros Tb L Sq K Cd A Nd. split; [exists n; split; [exact Tb|]|split; [exact A|]].
  - intros i q0 N. rewrite Sq in N. destruct i as [|[|i]]; try discriminate N. injection N as <-. split; [lia|]. split; [exact K|now right].
  - intros c h k N. rewrite Nd in N. destruct c; discriminate N.
Qed.
Theorem told_settled : Settled told_whole.
Proof.
  assert (T : exists n, RSFate.taken_by (y_trace told_whole) (y_relay told_whole) n /\ 1 <= n).
  { destruct (taken_some _ _ (proj1 (proj2 (closed_runs _ _ (proj1 whole_closed))))) as (n & Tb). exists (n + 1). split; [|clear; lia].
    refine (one_more _ _ _ _ _ Tb _ _ _); vm_compute; reflexivity. }
  destruct T as (n & Tb & L).
  assert (Q : exists q, c_sent (side told_whole) = [q] /\ RSEx.plainb q = true) by (eexists; split; [vm_compute; reflexivity|vm_compute; reflexivity]). destruct Q as (q & Sq & Pq). apply RSEx.plainb_ok in Pq.
  refine (settled_alone _ _ _ Tb L Sq (proj1 Pq) _ _ _); [vm_compute; reflexivity|vm_compute; exact I|vm_compute; reflexivity].
Qed.
Theorem told_safe svs w : Faithful told_whole svs w -> TSafe J11 (both_hops (side told_whole) w svs).
Proof. exact (settled_safe _ _ _ told_settled). Qed.
Theorem one_unfaithful : exists svs w, stands told_whole svs w /\ RSFate.Kept w /\ ~ Faithful told_whole svs w.
Proof.
  destruct two_ways as (_ & _ & _ & (svs & w & S & K & G)). exists svs, w. exact (conj S (conj K (settled_only _ _ _ told_settled G))).
Qed.
