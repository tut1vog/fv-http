(** The REF closed system over HTTP/1.1, seen by HCC-X one connection at a
    time.

    A client, the REF proxy and REF origin servers ([RefClosed]).  In every
    execution, and at every moment of it, each connection is [Joined]: the
    one between the client and the proxy, and each one between the proxy
    and an origin server ([closed_joined]).  So HCC-X finds no conflict on
    any of them ([closed_agrees]), and tells safe from open by what is
    still missing ([RSH1.h1_verdict]).  There is no other premise than the
    client's connection being fresh; nothing is assumed about what is safe.

    What had to be shown first is that the length of each response read can
    be told from its head ([down_measured], [up_measured]): the proxy
    writes no other, and neither does the origin server ([RSOrigin]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RSer HFContext HFOctets HFServerRead HFClientRead HFAssoc HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFPipe HFSeq HFProxy.
From FvHttp Require Import RefServer RefLife RefTrace RefClient RefOutbound RefTransport RefDesk RefWalk RefOriginRun RefProxy RefRelay RefRelayJoint RefSeat RefClosed.
From FvHttp Require RefUser RefRelayConform RefRefusals.
From FvHttp Require Import RSLedger RSRows RSReads RSOrigin RSH1.
Import ListNotations.
Set Default Goal Selector "!".

Local Abbreviation conn := RefUser.u_conn.

(** ** The proxy's own messages *)
Lemma own_framed m r : own_answer r -> framed m r.
Proof. intros [(m0 & st & _ & ->)|(st & _ & ->)]; right; right; left; discriminate. Qed.
Lemma passed_framed m u r : passed_as m u r -> framed m r.
Proof.
  intros (a & last & R & _ & ->). unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _ && _ && _); [|discriminate R]. injection R as <-.
  match goal with |- framed m (relayed_as last ?a) => assert (F : framed m a) end.
  { unfold framed, rfwd. cbn [rsp_status rsp_fields]. unfold rfwd_fields, bodiless.
    destruct (tunnel m (rsp_status u)); [auto|]. destruct (no_body m (rsp_status u)); [auto|]. right. right. left. cbn [orb].
    rewrite !field_values_app. intros X. apply app_eq_nil in X as [_ X]. apply app_eq_nil in X as [_ X]. discriminate X. }
  unfold relayed_as. destruct (last && _); [|exact F]. unfold framed in *. rewrite !closing_values by discriminate. exact F.
Qed.

Theorem down_measured w k : relays w -> EJPath ua hop relay_dec BySent (k, w_srv w) (w_srv w :: w_past w) -> RefRefusals.plainly (w_srv w) -> measured k.
Proof.
  intros R D P i r q I Q. destruct (read_written ua hop _ _ _ _ (fun _ X => X) (ejpath_jrun _ _ _ _ _ _ D) P I) as (g & h & d & G & Hh & Sd).
  assert (F : framed (req_method q) d).
  { pose proof (lk_replies _ (relays_linked _ R) i h d (ex_intro _ g (conj G Hh))) as Y. destruct (w_org w i h) as [[c n]|]; [|now apply own_framed].
    destruct Y as (up & q1 & q' & u & N & Sn & _ & _ & _ & _ & Ps & _). destruct (seen_sent _ _ _ _ _ _ _ _ _ _ D eq_refl eq_refl Sn) as (q0 & Q0 & Ss).
    rewrite Q in Q0. injection Q0 as <-. rewrite (proj1 Ss). exact (passed_framed _ _ _ Ps). }
  destruct Sd as (_ & St & _ & Fs & _). exact (framed_sim _ _ _ St Fs F).
Qed.

(** ** The origin server's *)
Lemma up_alone k q' y : KRun upc cfresh k -> spoke k -> c_sent k = [q'] -> spoken (c_all k ++ y) ->
  c_got k = [] \/ exists r z kk, c_got k = [(0, r)] /\ ClientSays RoleProxy (c_end k) (req_method q') (c_all k) (CRead r z kk) /\ interim (rsp_status r) = false.
Proof.
  intros R Sk Sq Sp. pose proof (krun_inv _ _ _ (cfresh_inv upc) R) as V. destruct (c_got k) as [|[i0 r0] t] eqn:G; [auto|right].
  assert (Z : forall j r', In (j, r') (c_got k) -> j = 0).
  { intros j r' I. destruct (ki_owns _ _ V _ _ I) as [(q1 & ? & ? & ? & ? & Q1 & _) _]. apply RSH1.nth_lt in Q1. rewrite Sq in Q1. cbn in Q1. lia. }
  rewrite G in Z. pose proof (Z i0 r0 (or_introl eq_refl)) as ->.
  specialize (Sk q' Sq). rewrite G in Sk. cbn [map snd] in Sk. destruct (heard_first _ _ _ _ _ Sk _ _ eq_refl) as (z & kk & C).
  destruct (first_read _ _ _ _ _ _ _ Sp C) as [[If N1] _]. exists r0, z, kk. split; [|auto].
  destruct t as [|[j r] t]; [reflexivity|]. exfalso. pose proof (Z j r (or_intror (or_introl eq_refl))) as ->.
  pose proof (after_final_none _ _ R [] 0 r0 ((0, r) :: t) q' G ltac:(now rewrite Sq) (final_interim _ _ If (fun X => False_ind _ (N1 X))) 0 r (or_introl eq_refl)). lia.
Qed.
Theorem up_measured k q' s h dk y1 : JRun upc origin jfresh (k, s) -> spoke k -> c_sent k = [q'] -> attends h dk -> s_all s = in_of h -> s_out s = out_of h ->
  spoken (out_of h ++ y1) -> measured k.
Proof.
  intros J Sk Sq A Ai Ao Sp i r q I Q. destruct (conn_ends _ _ _ _ J) as (R1 & _ & (b & Bo) & (y0 & Bg)). pose proof (krun_inv _ _ _ (cfresh_inv upc) R1) as V.
  assert (Sp' : spoken (c_all k ++ (y0 ++ y1))) by (rewrite app_assoc, <- Bg, Ao; exact Sp).
  destruct (up_alone _ _ _ R1 Sk Sq Sp') as [G|(r0 & z & kk & G & C & _)]; [rewrite G in I; destruct I|]. rewrite G in I. destruct I as [I|[]]. injection I as <- <-. rewrite Sq in Q. injection Q as <-.
  destruct (desk_first _ _ A) as [[O _]|(d & e & x & w & n & tl & Rn & Bx & E)].
  - exfalso. rewrite <- Ao, Bg in O. apply app_eq_nil in O as [O _]. specialize (Sk q' Sq). rewrite O, G in Sk. destruct (heard_nothing _ _ _ _ Sk) as [X _]. discriminate X.
  - pose proof (ki_texts _ _ V) as T. rewrite Sq in T. inversion T as [|q0 u c0 qs v Ru Tn]; subst. inversion Tn; subst. rewrite app_nil_r in *.
    destruct (first_answer _ _ _ _ _ _ _ _ Rn Ru) as (m & r1 & k1 & Oc & F).
    { destruct Bx as (z1 & Bx). exists (z1 ++ b ++ c_left k). match goal with H : u = _ |- _ => rewrite H | H : _ = u |- _ => rewrite <- H end. rewrite Bo, Ai, Bx, <- !app_assoc. reflexivity. }
    refine (first_framed _ _ _ _ _ _ _ tl _ (y0 ++ match dk with Putting u0 _ => u0 | _ => [] end) _ _ _ Oc F _ C). rewrite app_assoc, <- Bg, Ao. exact E.
Qed.

(** ** The system *)
(** The machines behind a state of the closed system ([RefClosed.closed_joint]). *)
Definition stands y svs w := behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  EJPath ua hop relay_dec BySent (side y,w_srv w) (w_srv w :: w_past w) /\
  (forall c i k, nth_error (w_ups w) c = Some (i,k) -> let s := server_at svs c in
    JRun upc origin jfresh (k,fst s) /\
    HFInterleave.run (link_to (line_down ua) (line_up origin early_decision BySent) w c i) (Pt (side y) (w_srv w) (w_past w)) (Pt k (fst s) (snd s))) /\
  (forall c h k s past, nth_error (y_desks y) c = Some (h,k) -> nth_error svs c = Some (s,past) ->
    attends h k /\ duties origin early_decision s past /\ s_all s = in_of h /\ s_out s = out_of h).
Theorem closed_stands u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, stands y svs w.
Proof. exact (closed_joint u0 y). Qed.
Theorem stands_joined y svs w : stands y svs w ->
  JRun ua hop jfresh (side y, w_srv w) /\ Joined (side y) (w_srv w) /\
  forall c i k, nth_error (w_ups w) c = Some (i, k) -> JRun upc origin jfresh (k, fst (server_at svs c)) /\ Joined k (fst (server_at svs c)) /\
    (c_got k = [] \/ exists r, c_got k = [(0, r)] /\ interim (rsp_status r) = false).
Proof.
  intros (B & R & D & Up & Ds).
  pose proof (RefRefusals.walk_plainly _ _ _ _ (RefRelayConform.rr_machine _ _ _ R)) as Pd. pose proof (RefRelayConform.rr_world _ _ _ R) as Rw.
  split; [exact (ejpath_jrun _ _ _ _ _ _ D)|]. split; [exact (connection_joined ua hop _ _ (fun _ X => X) (ejpath_jrun _ _ _ _ _ _ D) Pd (down_measured _ _ Rw D Pd))|].
  intros c i k N. destruct (Up _ _ _ N) as [Ju _]. split; [exact Ju|].
  enough (H : measured k /\ (c_got k = [] \/ exists r, c_got k = [(0, r)] /\ interim (rsp_status r) = false)).
  { split; [exact (connection_joined upc origin _ _ (fun _ X => X) Ju (desks_plainly _ _ c B) (proj1 H))|exact (proj2 H)]. }
  destruct (conn_ends _ _ _ _ Ju) as (Kr & _ & _ & (y0 & Bg)). pose proof (krun_inv _ _ _ (cfresh_inv upc) Kr) as V.
  assert (None_ : c_got k = [] -> measured k /\ (c_got k = [] \/ exists r, c_got k = [(0, r)] /\ interim (rsp_status r) = false)) by (intros E; split; [intros j r a I; rewrite E in I; destruct I|now left]).
  destruct (lk_requests _ (relays_linked _ Rw) _ _ _ N) as [E|(q & q' & E & _)].
  { apply None_. destruct (c_got k) as [|[j r] t] eqn:G; [reflexivity|]. exfalso. destruct (ki_owns _ _ V j r) as [(q1 & ? & ? & ? & ? & Q1 & _) _]; [rewrite G; now left|]. rewrite E in Q1. destruct j; discriminate Q1. }
  pose proof (lk_heard _ (relays_linked _ Rw) _ _ _ N) as Hd.
  destruct (nth_error svs c) as [[s past]|] eqn:N2.
  - destruct (nth_error (y_desks y) c) as [[ev k1]|] eqn:N1; [|apply nth_error_None in N1; rewrite (be_count _ _ B) in N1; pose proof (RSH1.nth_lt _ _ _ N2); lia].
    destruct (Ds _ _ _ _ _ N1 N2) as (A & _ & Ai & Ao). destruct (be_seats _ _ B _ _ _ _ _ N1 N2) as [_ (full & St & _)]. destruct (seated_spoken _ _ _ _ _ St) as (y1 & Sp).
    unfold server_at in Ju, Bg. rewrite (nth_error_nth _ _ _ N2) in Ju, Bg. cbn [fst] in Bg. split; [exact (up_measured _ _ _ _ _ _ Ju Hd E A Ai Ao Sp)|].
    destruct (up_alone k q' (y0 ++ y1) Kr Hd E) as [G|(r & ? & ? & G & _ & F)]; [rewrite app_assoc, <- Bg, Ao; exact Sp|now left|right; eauto].
  - (* the server is not there yet: nothing has been read *)
    apply None_. unfold server_at in Bg. rewrite nth_overflow in Bg by now apply nth_error_None. cbn in Bg. symmetry in Bg. apply app_eq_nil in Bg as [Bg _].
    specialize (Hd q' E). rewrite Bg in Hd. destruct (heard_nothing _ _ _ _ Hd) as [X _]. now apply map_eq_nil in X.
Qed.

(** HCC-X finds nothing wrong on any connection, at any moment. *)
Theorem closed_agrees u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  Agrees (h1_seen (side y) (w_srv w)) /\ (Fulfils (h1_seen (side y) (w_srv w)) <-> Served (side y) (w_srv w)) /\
  forall c i k, nth_error (w_ups w) c = Some (i, k) -> let s := fst (server_at svs c) in
    Agrees (h1_seen k s) /\ (Fulfils (h1_seen k s) <-> Served k s).
Proof.
  intros U C. destruct (closed_stands _ _ U C) as (svs & w & S0). destruct (stands_joined _ _ _ S0) as (_ & D & Up). destruct S0 as (B & R & _). exists svs, w. do 2 (split; [assumption|]). split; [exact (h1_agrees _ _ D)|]. split; [exact (h1_verdict _ _ D)|].
  intros c i k N s. destruct (Up _ _ _ N) as (_ & J & _). split; [exact (h1_agrees _ _ J)|exact (h1_verdict _ _ J)].
Qed.
