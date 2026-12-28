(** * RS-IV: what the programs of a REF execution did, octet by octet (RS31, RS32)

    Facts of the closed system over HTTP/1.1 that no statement here ties to
    HCC-X or to any other notion of safety: what an origin server's program
    has read and answered, what the proxy has read of it, and that the two
    are the same octets.

    [text_of h d]: all that the origin's program has written or is about to
    write; [queued k]: all that the proxy sends on a connection upstream.

    - [took_whole]: an origin server that has read a request whole and
      begun to answer has read the octets that the proxy sent on that
      connection, all of them, and they are that request;
    - [answered_whole]: what it has to say then is one group of responses
      to that request, by its method;
    - [read_whole]: what the proxy has read on a connection is at most one
      final response, to the one request sent there;
    - [same_octets]: if the origin server had read the request, what the
      proxy read is all that the server had to say, to the last octet.
      Without that premise it need not be: a server that refuses the
      beginning of a request does not know its method;
    - [answers_after_reading]: no origin server answers a request of which
      it has read nothing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFOctets HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require Ambiguity RefUser RefCore RefRelayConform RefRefusals RefWalk RefOriginRun RefLife RefClient.
From FvHttp Require RSOrigin RSExact RefServer Server.
From FvHttp Require Import RefSeat.
From FvHttp Require Import RSReads RSH1 RSRelay RSFate RSSeat RSFaithful.
Import ListNotations.
Set Default Goal Selector "!".

Definition text_of h k := out_of h ++ match k with Putting w _ => w | _ => [] end.
Definition queued k := c_out k ++ c_left k.
Lemma sent_text k : KRun upc cfresh k -> forall q, c_sent k = [q] -> exists cl, ReqOctets strict (queued k) q cl.
Proof.
  intros R q E. pose proof (client_texts _ _ R) as T. rewrite E in T. inversion T as [|? u c qs v U T' A B]; subst. inversion T'; subst. rewrite app_nil_r in *.
  exists c. unfold queued. match goal with H : u = _ |- _ => rewrite <- H | H : _ = u |- _ => rewrite H end. exact U.
Qed.
Lemma one_sent y svs w c i k : stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> c_sent k = [] \/ exists q, c_sent k = [q].
Proof. intros (_ & R & _) N. destruct (lk_requests _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ N) as [E|(q & q' & E & _)]; eauto. Qed.
Theorem took_whole y svs w c i k h d q : stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> read_there h d q ->
  c_sent k = [q] /\ in_of h = queued k /\ forall z cl, server_says RefCore.reader EOpen (in_of h) = SRead q z cl -> z = [].
Proof.
  intros S0 N D (_ & z & cl & E). pose proof (one_sent _ _ _ _ _ _ S0 N) as One. destruct S0 as (B & R & _ & Up & Ds).
  destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
  destruct (Ds _ _ _ _ _ D N2) as (_ & _ & Ai & _). destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
  destruct (conn_ends _ _ _ _ Ju) as (Kr & _ & (b & Bo) & _). rewrite Ai in Bo.
  assert (Rd : exists u, in_of h = u ++ z /\ ReqOctets lenient_req u q cl) by (eapply server_reads; pose proof (server_says_ok no_limits RefCore.reader EOpen (in_of h) eq_refl eq_refl) as V; rewrite E in V; exact V).
  destruct Rd as (u & Iu & Ru).
  destruct One as [E0|(q' & E1)].
  { exfalso. pose proof (client_texts _ _ Kr) as T. rewrite E0 in T. assert (X : c_out k ++ c_left k = []) by (inversion T; congruence). rewrite Bo in X.
    apply app_eq_nil in X as [X _]. apply app_eq_nil in X as [X _]. rewrite X in Iu. symmetry in Iu. apply app_eq_nil in Iu as [-> _]. now destruct Ru. }
  destruct (sent_text _ Kr _ E1) as (cl' & V). pose proof (proj2 V []) as V0. pose proof (proj2 Ru (z ++ b ++ c_left k)) as R0. cbv beta in V0, R0.
  assert (Q : u ++ z ++ b ++ c_left k = queued k ++ []) by (unfold queued; rewrite Bo, Iu, app_nil_r, <- !app_assoc; reflexivity). rewrite Q in R0.
  destruct (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ V0 R0) as [_ Z]. symmetry in Z. apply app_eq_nil in Z as [-> Z].
  pose proof (RSExact.request_exact _ _ _ _ V0 _ _ _ _ R0) as ->. split; [exact E1|]. split; [unfold queued; now rewrite Bo, <- app_assoc, Z, app_nil_r|].
  intros z' cl2 E'. congruence.
Qed.

Lemma seated_text full h d s past : seated full h d s past -> exists more, s_out s ++ s_left s = text_of h d ++ more.
Proof.
  unfold text_of. destruct 1 as [| |w x e l g past rest _ _ _ _ _|w s past _ _ O L _ _|s past _ _ O _ _]; cbn [RefLife.cursor RefOriginRun.putting s_out s_left].
  - exists []. now rewrite !app_nil_r.
  - exists []. now rewrite !app_nil_r.
  - exists []. now rewrite !app_nil_r.
  - rewrite O, L. exists []. now rewrite app_nil_r.
  - rewrite O, app_nil_r. eauto.
Qed.
Lemma same_places y s1 w1 s2 w2 c i k : stands y s1 w1 -> stands y s2 w2 -> nth_error (w_ups w1) c = Some (i, k) ->
  exists k', nth_error (w_ups w2) c = Some (i, k') /\ c_out k' = c_out k /\ c_all k' = c_all k /\ c_end k' = c_end k.
Proof.
  intros (_ & R1 & _) (_ & R2 & _) N. assert (E : wires_of w1 = wires_of w2) by now rewrite (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R1)), (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R2)).
  apply (f_equal d_ups) in E. unfold wires_of in E. cbn [d_ups] in E. apply (f_equal (fun l => nth_error l c)) in E. rewrite !nth_error_map, N in E.
  destruct (nth_error (w_ups w2) c) as [[j k']|]; [|discriminate E]. cbn in E. injection E as <- A B C. exists k'. auto.
Qed.
(** The program's answer to a request that it has read. *)
Theorem answered_whole u0 y c h d q : RefUser.u_conn u0 = cfresh -> Closed u0 y -> nth_error (y_desks y) c = Some (h, d) -> read_there h d q ->
  (exists svs w i k, stands y svs w /\ nth_error (w_ups w) c = Some (i, k)) ->
  exists g u up e cl more, Wrote (req_method q) up g u e cl /\ u = text_of h d ++ more.
Proof.
  intros U C D Rd (svs0 & w0 & i & k0 & S1 & N0). destruct (closed_recorded _ _ U C) as (svs & B & Ar). destruct (joint_counted _ _ _ _ _ _ _ _ (be_joint _ _ B)) as (w & n & T & _).
  pose proof (together_stands _ _ _ _ C B T) as S0. destruct (same_places _ _ _ _ _ _ _ _ S1 S0 N0) as (k & N & _). pose proof (one_sent _ _ _ _ _ _ S0 N) as One.
  destruct (stands_joined _ _ _ S0) as (_ & _ & Up). destruct (Up _ _ _ N) as (Ju & J & _).
  destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
  assert (Es : server_at svs c = (s, past)) by exact (nth_error_nth _ _ _ N2). rewrite Es in Ju, J. cbn [fst] in Ju, J. destruct (conn_ends _ _ _ _ Ju) as (_ & Sr & _).
  destruct (Ar _ _ _ _ _ D N2) as [_ _ Re _]. destruct (Re _ Rd) as [Lg F]. destruct (be_seats _ _ B _ _ _ _ _ D N2) as [_ (full & Se & _)]. destruct (seated_text _ _ _ _ _ Se) as (more & Tx).
  assert (Lk : length (c_sent k) <= 1) by (destruct One as [->|(q0 & ->)]; cbn; lia). pose proof (jo_logged _ _ J) as Ll. destruct (jo_done _ _ J) as [Ld Dl].
  destruct (s_log s) as [|a [|b l]] eqn:El; [discriminate Lg| |cbn in Ll; lia]. injection Lg as ->. cbn [length] in *.
  destruct (s_said s) as [|g [|g2 gs]] eqn:Sd; [discriminate F| |cbn in Ld; lia]. cbn [length] in Ld.
  assert (P : s_pre s = []).
  { destruct (s_pre s) as [|p l] eqn:Ep; [reflexivity|]. exfalso. assert (Bg : begun s = true) by (unfold begun; rewrite Ep, El, <- Ld; apply orb_true_r). pose proof (jo_early _ _ J Bg) as H. rewrite El in H. cbn [length] in H. lia. }
  destruct (si_said _ _ (run_inv _ _ _ (fresh_inv _) Sr)) as (cl & u & E & Rp & _). rewrite P, <- Ld, El, Sd in *. cbn [pre_text map concat firstn] in *. rewrite app_nil_r in E.
  assert (Rq : exists k1, Replied (Took q) g u k1).
  { inversion Rp as [|l rs v a ws w1 k1 R0 R1 X1 X2]; subst. destruct l as [|? [|? ?]]; destruct rs as [|? [|? ?]]; try discriminate; cbn [app] in *; injection X1 as ->; injection X2 as ->.
    inversion R0 as [|l0 rs0 ? ? ? ? ? ? ? Y1 Y2]; subst; [|destruct l0; discriminate Y1]. exists cl. exact R1. }
  destruct Rq as (k1 & e & W). exists g, u, (Server.offers_upgrade q), e, k1, more. split; [exact W|]. now rewrite <- E.
Qed.

(** ** The proxy's reading *)
Lemma heard_one e m x r z : heard e m x [r] z -> exists k, ClientSays RoleProxy e m x (CRead r z k).
Proof.
  intros H. remember [r] as l eqn:L. destruct H as [|l y r1 z k H C]; [discriminate L|]. destruct l as [|? [|? ?]]; try discriminate L. injection L as ->.
  remember [] as l0 eqn:L0. destruct H as [|? ? ? ? ? ? ?]; [eauto|]. exfalso. now apply app_eq_nil in L0 as [_ L0].
Qed.
Theorem read_whole y svs w c i k n r : stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> In (n, r) (c_got k) -> exists q cl, c_sent k = [q] /\ c_got k = [(0, r)] /\ interim (rsp_status r) = false /\
  ClientSays RoleProxy (c_end k) (req_method q) (c_all k) (CRead r (c_in k) cl).
Proof.
  intros S0 N I. pose proof (one_sent _ _ _ _ _ _ S0 N) as One. destruct (stands_joined _ _ _ S0) as (_ & _ & Up). destruct (Up _ _ _ N) as (Ju & J & G).
  destruct G as [G|(r0 & G & F)]; rewrite G in I; [destruct I|destruct I as [I|[]]]. injection I as <- <-.
  destruct One as [E|(q & E)]. { pose proof (jo_below _ _ J 0 r0) as L. rewrite E, G in L. specialize (L (or_introl eq_refl)). cbn in L. lia. }
  destruct S0 as (_ & R & _). pose proof (lk_heard _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ N q E) as H. rewrite G in H. cbn [map snd] in H.
  destruct (heard_one _ _ _ _ _ H) as (kk & C).
  exists q, kk. auto.
Qed.
Lemma up_framed y svs w c i k h d q r : stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> c_sent k = [q] -> c_got k = [(0, r)] -> framed (req_method q) r.
Proof.
  intros S0 N D E G. destruct S0 as (B & R & _ & Up & Ds). destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
  destruct (Ds _ _ _ _ _ D N2) as (A & _ & Ai & Ao). destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
  destruct (be_seats _ _ B _ _ _ _ _ D N2) as [_ (full & Se & _)]. destruct (seated_spoken _ _ _ _ _ Se) as (y1 & Sp).
  refine (up_measured _ _ _ _ _ _ Ju (lk_heard _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ N) E A Ai Ao Sp 0 r q _ _); [rewrite G; now left|now rewrite E].
Qed.
(** What the proxy read as the response is all that the origin's program
    had to say, when that program had read the request. *)
Theorem same_octets u0 y svs w c i k h d q n r : RefUser.u_conn u0 = cfresh -> Closed u0 y -> stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) ->
  read_there h d q -> In (n, r) (c_got k) -> c_in k = [] /\ c_all k = text_of h d.
Proof.
  intros U C S0 N D Rd I. destruct (took_whole _ _ _ _ _ _ _ _ _ S0 N D Rd) as (E & _). destruct (read_whole _ _ _ _ _ _ _ _ S0 N I) as (q1 & cl & E1 & G & F & Rs). rewrite E in E1. injection E1 as <-.
  destruct (answered_whole _ _ _ _ _ _ U C D Rd) as (g & u & up & e & k1 & more & W & Eu); [eauto 8|]. pose proof (up_framed _ _ _ _ _ _ _ _ _ _ S0 N D E G) as Fr.
  assert (Pre : exists z, text_of h d = c_all k ++ z).
  { destruct S0 as (B & R & _ & Up & Ds). destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
    destruct (Ds _ _ _ _ _ D N2) as (_ & _ & _ & Ao). destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
    destruct (conn_ends _ _ _ _ Ju) as (_ & _ & _ & (z & Z)). rewrite Ao in Z. unfold text_of. rewrite Z, <- app_assoc. eauto. }
  destruct Pre as (z & Z). assert (Eu' : u = c_all k ++ (z ++ more)) by (rewrite Eu, Z, <- app_assoc; reflexivity).
  inversion W as [r0 u1 k2 O I0 Sw|r0 u1 O|r0 u1 k2 ws w1 e1 k3 O I0 Cl W1]; subst g.
  - subst u1. destruct (client_reads _ _ _ _ _ _ _ Rs) as [(u' & X & O2)|(_ & X & _)].
    + pose proof (proj2 (O false) []) as A1. pose proof (proj2 (O2 false) (c_in k ++ z ++ more)) as A2. cbv beta in A1, A2. rewrite app_nil_r, Eu', X, <- app_assoc in A1.
      destruct (Response.resp_unique _ _ _ _ _ _ _ _ _ _ _ A1 A2) as [_ Q]. symmetry in Q. apply app_eq_nil in Q as [Q1 Q]. apply app_eq_nil in Q as [Q2 _]. split; [exact Q1|]. now rewrite Z, Q2, app_nil_r.
    + exfalso. destruct (byclose_more _ _ _ _ (z ++ more) X) as (r2 & X2). rewrite <- Eu' in X2.
      pose proof (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) O false) []) as A1. cbv beta in A1. rewrite app_nil_r in A1. exact (byclose_only _ _ _ _ _ _ X2 A1).
  - exfalso. subst u1. rewrite Eu' in O. destruct (cut_read _ _ _ _ _ _ _ _ _ O Rs) as ((_ & St & _ & Fs & _) & _). apply (framed_not_close (req_method q) (c_all k ++ z ++ more) r0); [|exact O].
    exact (framed_sim _ _ _ (eq_sym St) (fs_sim_sym _ _ Fs) Fr).
  - exfalso. rewrite Eu' in *. pose proof (front_exact _ _ _ _ _ _ _ _ _ _ _ _ O ltac:(eassumption) Rs) as ->. congruence.
Qed.
Lemma nothing_read e m r z k : ~ ClientSays RoleProxy e m [] (CRead r z k).
Proof.
  intros H. inversion H as [r0 x' c Rs| | | | |]; subst. inversion Rs as [x0 maj mi st rs fs x1 bd tr x2 c0 c1 Hh Mj _ _]; subst. destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & Nu & _).
  symmetry in Eu. now apply app_eq_nil in Eu as [Eu _].
Qed.
(** An origin server that answers has read something: which request it
    began to read is known, though it may not have read it whole. *)
Theorem answers_after_reading h d : attends h d -> text_of h d <> [] -> in_of h <> [].
Proof.
  intros A T E. destruct (RSOrigin.desk_first _ _ A) as [[O U]|(d0 & e & x & w & n & tl & R & (z & B) & _)].
  - apply T. unfold text_of. rewrite O. destruct d; try reflexivity. destruct U.
  - rewrite E in B. symmetry in B. apply app_eq_nil in B as [-> _]. exact (nothing_said _ _ _ _ R).
Qed.
