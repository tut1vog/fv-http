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
Lemma heard_head e m x l z : heard e m x l z -> forall r l', l = r :: l' -> exists z' k, ClientSays RoleProxy e m x (CRead r z' k).
Proof. exact (heard_first e m x l z). Qed.
Theorem up_measured k q' s h dk y1 : JRun upc origin jfresh (k, s) -> spoke k -> c_sent k = [q'] -> attends h dk -> s_all s = in_of h -> s_out s = out_of h ->
  spoken (out_of h ++ y1) -> measured k.
Proof.
  intros J Sk Sq A Ai Ao Sp i r q I Q. destruct (conn_ends _ _ _ _ J) as (R1 & _ & (b & Bo) & (y0 & Bg)). pose proof (krun_inv _ _ _ (cfresh_inv upc) R1) as V.
  assert (Z : forall j r', In (j, r') (c_got k) -> j = 0) by (intros j r' I0; pose proof (proj2 (nth_error_Some _ _) (ltac:(destruct (ki_owns _ _ V _ _ I0) as [(q1 & ? & ? & ? & ? & Q1 & _) _]; exact (RSH1.nth_lt _ _ _ Q1)) : j < length (c_sent k))) as X; rewrite Sq in X; destruct j as [|[|j]]; [reflexivity|destruct (X eq_refl)|destruct (X eq_refl)]).
  pose proof (Z _ _ I) as ->. rewrite Sq in Q. injection Q as <-. destruct (c_got k) as [|[i0 r0] t] eqn:G; [destruct I|].
  specialize (Sk q' Sq). rewrite G in Sk. cbn [map snd] in Sk. destruct (heard_head _ _ _ _ _ Sk _ _ eq_refl) as (z & kk & C).
  pose proof (Z i0 r0 (or_introl eq_refl)) as ->.
  assert (Sp' : spoken (c_all k ++ (y0 ++ y1))) by (rewrite app_assoc, <- Bg, Ao; exact Sp).
  destruct (first_read _ _ _ _ _ _ _ Sp' C) as [[If N1] _].
  assert (Er : r = r0).
  { destruct I as [I|I]; [congruence|]. exfalso. pose proof (after_final_none _ _ R1 [] 0 r0 t q' G ltac:(now rewrite Sq) (final_interim _ _ If (fun X => False_ind _ (N1 X))) 0 r I). lia. }
  subst r. destruct (desk_first _ _ A) as [[O _]|(d & e & x & w & n & tl & Rn & Bx & E)].
  - exfalso. rewrite <- Ao, Bg in O. apply app_eq_nil in O as [O _]. rewrite O in Sk. destruct (heard_nothing _ _ _ _ Sk) as [X _]. discriminate X.
  - pose proof (ki_texts _ _ V) as T. rewrite Sq in T. inversion T as [|q0 u c0 qs v Ru Tn]; subst. inversion Tn; subst. rewrite app_nil_r in *.
    destruct (first_answer _ _ _ _ _ _ _ _ Rn Ru) as (m & r1 & k1 & Oc & F).
    { destruct Bx as (z1 & Bx). exists (z1 ++ b ++ c_left k). match goal with H : u = _ |- _ => rewrite H | H : _ = u |- _ => rewrite <- H end. rewrite Bo, Ai, Bx, <- !app_assoc. reflexivity. }
    refine (first_framed _ _ _ _ _ _ _ tl _ (y0 ++ match dk with Putting u0 _ => u0 | _ => [] end) _ _ _ Oc F _ C). rewrite app_assoc, <- Bg, Ao. exact E.
Qed.

(** ** The system *)
Theorem closed_joined u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  Joined (side y) (w_srv w) /\ forall c i k, nth_error (w_ups w) c = Some (i, k) -> Joined k (fst (server_at svs c)).
Proof.
  intros U C. destruct (closed_joint _ _ U C) as (svs & w & B & R & D & Up & Ds). exists svs, w. split; [exact B|]. split; [exact R|].
  pose proof (RefRefusals.walk_plainly _ _ _ _ (RefRelayConform.rr_machine _ _ _ R)) as Pd. pose proof (RefRelayConform.rr_world _ _ _ R) as Rw. split.
  - exact (connection_joined ua hop _ _ (fun _ X => X) (ejpath_jrun _ _ _ _ _ _ D) Pd (down_measured _ _ Rw D Pd)).
  - intros c i k N. destruct (Up _ _ _ N) as [Ju _]. refine (connection_joined upc origin _ _ (fun _ X => X) Ju (desks_plainly _ _ c B) _).
    destruct (lk_requests _ (relays_linked _ Rw) _ _ _ N) as [E|(q & q' & E & _)]; [intros j r a _ X; rewrite E in X; destruct j; discriminate X|].
    pose proof (lk_heard _ (relays_linked _ Rw) _ _ _ N) as Hd.
    destruct (nth_error svs c) as [[s past]|] eqn:N2.
    + destruct (nth_error (y_desks y) c) as [[ev k1]|] eqn:N1; [|apply nth_error_None in N1; rewrite (be_count _ _ B) in N1; pose proof (RSH1.nth_lt _ _ _ N2); lia].
      destruct (Ds _ _ _ _ _ N1 N2) as (A & _ & Ai & Ao). destruct (be_seats _ _ B _ _ _ _ _ N1 N2) as [_ (full & St & _)]. destruct (seated_spoken _ _ _ _ _ St) as (y1 & Sp).
      unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. exact (up_measured _ _ _ _ _ _ Ju Hd E A Ai Ao Sp).
    + (* the server is not there yet: nothing has been read *)
      intros j r a I _. exfalso. unfold server_at in Ju. rewrite nth_overflow in Ju by now apply nth_error_None. cbn [fst fresh_server] in Ju.
      destruct (read_written upc origin _ _ _ _ (fun _ X => X) Ju ltac:(intros ? ? ? ? X; destruct i0; discriminate X) I) as (g & h & v & G & _). destruct j; discriminate G.
Qed.

(** HCC-X finds nothing wrong on any connection, at any moment. *)
Theorem closed_agrees u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  Agrees (h1_seen (side y) (w_srv w)) /\ (Fulfils (h1_seen (side y) (w_srv w)) <-> Served (side y) (w_srv w)) /\
  forall c i k, nth_error (w_ups w) c = Some (i, k) -> let s := fst (server_at svs c) in
    Agrees (h1_seen k s) /\ (Fulfils (h1_seen k s) <-> Served k s).
Proof.
  intros U C. destruct (closed_joined _ _ U C) as (svs & w & B & R & D & Up). exists svs, w. do 2 (split; [assumption|]). split; [exact (h1_agrees _ _ D)|]. split; [exact (h1_verdict _ _ D)|].
  intros c i k N s. specialize (Up _ _ _ N). split; [exact (h1_agrees _ _ Up)|exact (h1_verdict _ _ Up)].
Qed.
