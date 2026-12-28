(** What a status code has to do with the verdict (RS11-RS14, RS16-RS18).

    [closed_exact] ([RSWhole]) names no status.  Here is what a status does
    say.  An answer may come from a server that has not read the request
    whole, and then nothing makes the exchange safe; but only with certain
    status codes ([untold]).  Any other tells that the request was read
    whole, on every hop that it went, and is enough ([told_safe]).  With
    one of [untold] it can be either way ([RSStatusEx]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RSer HFContext HFOctets HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefCore RefPolicy RefServer RefRender RefTimed RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require XOneH13 RefUser RefRelayConform RefRefusals RefWalk RefSeat RefOriginRun RefLife RefClient HFGiven Conditional.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSOrigin RSH1 RSRelay RSConv RSHops RSTwo RSVerdict RSWhole.
From FvHttp Require RSFate.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Answers to what was not read whole *)
(** The first eleven: what HF allows as a refusal ([Spec.Allowed]) and what
    the REF programs answer from a header section alone.  The last: the
    proxy's word that it has no answer from upstream, which does not say
    what the origin server has read. *)
Definition unread := [301;400;403;408;411;413;414;417;431;501;505].
Definition untold := 502 :: unread.
Definition telling st := 200 <= st /\ ~ In st untold.
Lemma fine_telling st : fine_status st -> telling st.
Proof. intros [A B]. split; [exact A|]. cbn [untold unread In]. lia. Qed.
Lemma refused_unread c s st a : SRun c sfresh s -> In (Refused st a) (s_log s) -> In st unread.
Proof.
  intros R I. destruct (log_refused _ _ _ _ R I) as (e & x & S & _). inversion S as [|st0 [Al _]| |a0 _ _ _ D _|]; subst; [|destruct D as [D|[D|D]]; try discriminate D; injection D as ->; cbn; tauto].
  cbn [Allowed] in Al. cbn [unread In]. repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end; subst; tauto.
Qed.
Lemma relay_unread h r : relay_dec h r -> In (rsp_status r) unread.
Proof. intros (q & _ & [[_ ->]|[_ ->]]); cbn; tauto. Qed.
Lemma origin_unread h r : RefOriginRun.early_decision h r -> In (rsp_status r) unread.
Proof. intros [(q & f & _ & _ & ->)|I]; [rewrite RefRender.same_status; cbn; tauto|]. cbn [In unread] in *. intuition congruence. Qed.
(** What the origin server says to a request that it has read (RS11). *)
Theorem reply_status q cl r u k : reply q cl = (r, u, k) -> In (rsp_status r) [101;200;304;400;403;405;412;415;417;421;501].
Proof.
  unfold reply. destruct (policy q) as [p|]; [intros [= <- _ _]; destruct p; cbn; tauto|]. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; intros E; injection E as <- _ _; cbn; tauto.
Qed.
(** One response of a server, and what became of the request (RS17): read
    whole; refused, and this is the only answer; or answered on its header
    section, or on less, while it was still coming. *)
Theorem answered_how c dec lv s l i g r : (forall x, ~ k_late c x) -> EPath c dec lv (s :: l) -> nth_error (vgroups s) i = Some g -> In r g -> interim (rsp_status r) = false ->
  (exists q, nth_error (s_log s) i = Some (Took q)) \/
  (exists st a, nth_error (s_log s) i = Some (Refused st a) /\ g = [r] /\ rsp_status r = st /\ In st unread) \/
  (i = length (s_said s) /\ s_pre s <> [] /\ exists h, dec h r).
Proof.
  intros La P G I F. pose proof (epath_srun _ _ _ _ _ P) as R. unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L].
  - rewrite nth_error_app1 in G by exact L. destruct (server_reply _ _ _ _ R G) as (a & w0 & k & N & Rp & _). destruct a as [q|st m|m]; [eauto| |].
    + destruct Rp as (r0 & d & -> & <- & _). destruct I as [<-|[]]. right. left. exists (rsp_status r0), m. split; [exact N|]. split; [reflexivity|]. split; [reflexivity|exact (refused_unread _ _ _ _ R (nth_error_In _ _ N))].
    + destruct (never_idle _ _ La R _ _ N).
  - rewrite nth_error_app2 in G by exact L. destruct (s_pre s) as [|e t] eqn:E; [destruct (i - _); discriminate G|]. destruct (i - _) as [|[|?]] eqn:X; try discriminate G. injection G as <-.
    change (fst e :: map fst t) with (map fst (e :: t)) in I. rewrite <- E in I. apply in_map_iff in I as ([r0 t0] & <- & I). right. right. split; [lia|]. split; [discriminate|]. exact (pre_decided _ _ _ _ P _ _ eq_refl _ _ I F).
Qed.
Theorem told_taken c dec lv s l i g r : (forall x, ~ k_late c x) -> (forall h r, dec h r -> In (rsp_status r) unread) -> EPath c dec lv (s :: l) ->
  nth_error (vgroups s) i = Some g -> In r g -> telling (rsp_status r) -> interim (rsp_status r) = false -> exists q, nth_error (s_log s) i = Some (Took q).
Proof.
  intros La Nd P G I [_ T] F. destruct (answered_how _ _ _ _ _ _ _ _ La P G I F) as [X|[(st & a & _ & _ & E & U)|(_ & _ & h & D)]]; [exact X|destruct T; right; congruence|destruct T; right; exact (Nd _ _ D)].
Qed.
Lemma telling_final st : telling st -> interim st = false.
Proof. intros [A _]. unfold interim. destruct (Nat.ltb_spec st 200); [lia|]. now rewrite andb_false_r. Qed.
Lemma own_untold r : own_answer r -> ~ telling (rsp_status r).
Proof. intros O [_ T]. apply T. apply own_status in O. cbn [untold unread In] in *. tauto. Qed.

(** ** Enough, with any status that tells (RS13, RS19) *)
(** The user has a final answer to every request that it made, and a
    status that tells; and HCC-X has a name for every target. *)
Definition Told y := forall i q, nth_error (c_sent (side y)) i = Some q -> plain q /\ exists r, In (i, r) (c_got (side y)) /\ telling (rsp_status r).
Lemma answered_told y : Answered y -> Told y.
Proof. intros A i q N. destruct (A _ _ N) as (P & r & I & F). split; [exact P|]. exists r. split; [exact I|now apply fine_telling]. Qed.
Theorem told_through y svs w : stands y svs w -> Told y -> Through y svs w.
Proof.
  intros St0 An. pose proof St0 as St1. destruct (stands_joined _ _ _ St0) as (Jr & Jd & Up). destruct St0 as (B & R & _ & _ & Ds).
  pose proof (RefRelayConform.rr_world _ _ _ R) as Rw. pose proof (relays_linked _ Rw) as Lk.
  pose proof (RefWalk.walk_expects _ _ _ (RefRelayConform.rr_machine _ _ _ R)) as Ep. pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as Tr.
  assert (A : forall i, i < length (c_sent (side y)) -> exists q r, nth_error (c_sent (side y)) i = Some q /\ plain q /\ nth_error (s_log (w_srv w)) i = Some (Took q) /\
    nth_error (vgroups (w_srv w)) i = Some (got_of i (c_got (side y))) /\ In r (got_of i (c_got (side y))) /\ telling (rsp_status r) /\ has_final (got_of i (c_got (side y))) = true).
  { intros i L. destruct (nth_error (c_sent (side y)) i) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (An _ _ Q) as (Pq & r & I & F).
    pose proof (final_has _ _ _ I (proj1 F)) as Hf. pose proof (jo_whole _ _ Jd _ Hf) as G. apply in_got_of in I. exists q, r. do 2 (split; [assumption || reflexivity|]). split; [|auto].
    destruct (told_taken hop relay_dec BySent _ _ _ _ _ (fun _ X => X) relay_unread Ep G I F (telling_final _ F)) as (q1 & T). pose proof (jo_taken _ _ Jd _ _ T) as Q1. rewrite Q in Q1. now injection Q1 as <-. }
  split.
  - intros i L. destruct (A _ L) as (q & r & _ & Pq & T & G & _ & _ & Hf). split; [exists q; split; [exact T|exact (proj1 Pq)]|]. split; [exact (nth_lt _ _ _ G)|]. split; left; [now rewrite (nth_error_nth _ _ _ G)|exact Hf].
  - intros c i k N j L.
    assert (Li : i < length (c_sent (side y))).
    { destruct (placed_at _ _ _ _ Tr (nth_error_In _ _ N)) as [X|(-> & q0 & M)]; [pose proof (jo_logged _ _ Jd); lia|]. apply (jo_early _ _ Jd). unfold begun. now rewrite M. }
    destruct (A _ Li) as (q & r & Q & Pq & T & G & I & F & _). apply In_nth_error in I as (h & H).
    pose proof (lk_replies _ Lk i h r (ex_intro _ _ (conj G H))) as Y. destruct (w_org w i h) as [[c1 n]|]; [|destruct (own_untold _ Y F)].
    destruct Y as (k1 & q0 & q' & u & N1 & Sn & Sk & Gu & _ & Fw & Pa & _). pose proof (seen_taken _ _ _ Sn (nth_lt _ _ _ T)) as T0. rewrite T in T0. injection T0 as <-.
    assert (c1 = c) as ->. { apply (proj1 (NoDup_nth_error _) (lk_once _ Lk)); [rewrite length_map; exact (nth_lt _ _ _ N1)|now rewrite !nth_error_map, N, N1]. }
    rewrite N in N1. injection N1 as <-. rewrite Sk in L. cbn in L. assert (j = 0) as -> by lia.
    destruct (Up _ _ _ N) as (_ & J & [Z|(r0 & Z & _)]); [rewrite Z in Gu; destruct n; discriminate Gu|]. rewrite Z in Gu. destruct n as [|[|?]]; try discriminate Gu. injection Gu as ->.
    rewrite (passed_status _ _ _ Pa) in F. assert (Iu : In u (got_of 0 (c_got k))) by (rewrite Z; now left).
    assert (Hf : has_final (got_of 0 (c_got k)) = true) by (apply (final_has _ _ u); [rewrite Z; now left|exact (proj1 F)]). pose proof (jo_whole _ _ J _ Hf) as Gs.
    destruct (nth_error svs c) as [[s past]|] eqn:N2; [|unfold server_at in Gs; rewrite nth_overflow in Gs by (now apply nth_error_None); discriminate Gs].
    destruct (nth_error (y_desks y) c) as [[ev k1]|] eqn:N3; [|apply nth_error_None in N3; rewrite (be_count _ _ B) in N3; pose proof (nth_lt _ _ _ N2); lia].
    destruct (Ds _ _ _ _ _ N3 N2) as (_ & Du & _). assert (E : server_at svs c = (s, past)) by exact (nth_error_nth _ _ _ N2). rewrite E in *. cbn [fst] in *.
    destruct (told_taken RefLife.origin RefOriginRun.early_decision BySent _ _ _ _ _ (fun _ X => X) origin_unread (RefWalk.du_expects _ _ _ _ Du) Gs Iu F (telling_final _ F)) as (q2 & T2).
    pose proof (jo_taken _ _ J _ _ T2) as Q2. rewrite Sk in Q2. injection Q2 as <-.
    destruct (conn_request_text _ _ _ _ _ _ _ Jr T (taken_exact _ _ _ _ _ _ Jr T)) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Rq & _).
    split; [exists q'; split; [exact T2|exact (plain_passed _ _ _ _ _ _ Rq Fw Pq)]|]. split; [exact (nth_lt _ _ _ Gs)|]. split; left; [now rewrite (nth_error_nth _ _ _ Gs)|exact Hf].
Qed.
Theorem told_safe u0 y : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> Told y ->
  exists svs w, stands y svs w /\ RSFate.Kept w /\ TSafe J11 (both_hops (side y) w svs).
Proof.
  intros U C A. destruct (closed_exact _ _ U C) as (svs & w & S & K & E & _). exists svs, w. split; [exact S|]. split; [exact K|]. apply E. now apply told_through.
Qed.

(** ** One final response, and no other (RS16) *)
(** Over HTTP/1.1 no interim response goes through the closed system: the
    origin server gives a 100 only to a request that asks for one, and the
    proxy sends none such.  (The outcome of responses with interim ones
    before them is in [RSFate.joint_kept], of any servers.) *)
Theorem single_answers y svs w : stands y svs w ->
  (forall i g, nth_error (vgroups (w_srv w)) i = Some g -> exists r, g = [r] /\ 200 <= rsp_status r) /\
  (forall c i k, nth_error (w_ups w) c = Some (i, k) -> c_got k = [] \/ exists u, c_got k = [(0, u)] /\ interim (rsp_status u) = false).
Proof.
  intros St0. destruct (stands_joined _ _ _ St0) as (Jr & _ & Up). destruct St0 as (_ & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  split; [|intros c i k N; exact (proj2 (proj2 (Up _ _ _ N)))].
  assert (F : forall i h r, said_at (w_srv w) i h r -> interim (rsp_status r) = false).
  { intros i h r S. pose proof (lk_replies _ Lk _ _ _ S) as Y. destruct (w_org w i h) as [[c n]|].
    - destruct Y as (k & q & q' & u & N & _ & _ & G & _ & _ & Pa & _). rewrite (passed_status _ _ _ Pa). destruct (Up _ _ _ N) as (_ & _ & [Z|(r0 & Z & I)]); rewrite Z in G; [destruct n; discriminate G|]. destruct n as [|[|?]]; try discriminate G. now injection G as <-.
    - pose proof (own_status _ Y) as X. cbn [In] in X. repeat (destruct X as [<-|X]; [reflexivity|]). destruct X. }
  intros i g G. assert (Ne : g <> []).
  { destruct (conn_ends _ _ _ _ Jr) as (_ & Sr & _). unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said (w_srv w)))) as [L|L].
    - rewrite nth_error_app1 in G by exact L. destruct (server_reply _ _ _ _ Sr G) as (a & t & k & _ & Rp & _). destruct a as [q|st m|m]; [destruct Rp as (d & W); exact (wrote_some _ _ _ _ _ _ W)|destruct Rp as (r & d & -> & _); discriminate..].
    - rewrite nth_error_app2 in G by exact L. destruct (s_pre (w_srv w)); [destruct (i - _); discriminate G|]. destruct (i - _) as [|[|?]]; try discriminate G. injection G as <-. discriminate. }
  destruct g as [|r [|r2 g]]; [congruence|exists r; split; [reflexivity|]; exact (given_final _ i 0 r Lk (ex_intro _ _ (conj G eq_refl)) (F i 0 r (ex_intro _ _ (conj G eq_refl))))|exfalso].
  pose proof (one_final_given RefClient.ua hop _ _ (fun _ X => X) Jr (RefRefusals.walk_plainly _ _ _ _ (RefRelayConform.rr_machine _ _ _ R)) i _ 0 1 r r2 G eq_refl eq_refl (F i 0 r (ex_intro _ _ (conj G eq_refl))) (F i 1 r2 (ex_intro _ _ (conj G eq_refl)))) as X. discriminate X.
Qed.

(** ** Every answer has its request (RS14, RS18) *)
(** In every connection of the closed system: a response written stands on
    the record of a request that the server had read, whole or in part, or
    refused; and so does a response read.  An answer to nothing, as in
    [RSEx.idle_unread], does not occur. *)
Theorem answers_asked k s : Joined k s -> 
  (forall v, In v (w (rsp (h1_seen k s))) -> exists x, In x (r (rqs (h1_seen k s))) /\ rk x = wk v) /\
  (forall v, In v (r (rsp (h1_seen k s))) -> exists x, In x (r (rqs (h1_seen k s))) /\ rk x = rk v).
Proof.
  intros J. pose proof (joined_links _ _ J) as Ln.
  assert (Kr : forall i, i < length (vgroups s) -> exists x, In x (reads (into (server_book s))) /\ rk x = Some i).
  { intros i L. pose proof (jo_done _ _ J) as [Sd Dn]. assert (T : i < length (s_log s) \/ (i = length (s_log s) /\ begun s = true)).
    { unfold vgroups in L. rewrite length_app, Sd in L. destruct (s_pre s) as [|e t] eqn:P; cbn [length] in L; [left; lia|]. destruct (Nat.eq_dec (s_done s) (length (s_log s))) as [E|E]; [|left; lia].
      destruct (Nat.eq_dec i (length (s_log s))) as [->|]; [|left; lia]. right. split; [reflexivity|]. unfold begun. rewrite P, (proj2 (Nat.eqb_eq _ _) E). apply orb_true_r. }
    destruct T as [T|[-> Bg]].
    - destruct (nth_error (s_log s) i) as [a|] eqn:A; [|apply nth_error_None in A; lia]. assert (Z : exists m, In m (msgs (taken_line (i, a)))) by (destruct a as [q|st m|m]; [eexists; now left..|destruct (jo_awake _ _ J _ _ A)]).
      destruct Z as (m & Z). destruct (reads_in (into (server_book s)) (taken_line (i, a)) m) as (x & X & K & _); [apply taken_in; left; eauto|exact Z|]. exists x. split; [exact X|]. rewrite K. now destruct a.
    - destruct (reads_in (into (server_book s)) (Line (length (s_log s)) [((0, length (s_log s)), blank)] (match s_mode s with Halted => Aborted | _ => Going end)) ((0, length (s_log s)), blank)) as (x & X & K & _); [apply taken_in; right; unfold begun_line; rewrite Bg; now left|now left|].
      exists x. auto. }
  split; intros v V.
  - change (In v (writes (out (server_book s)))) in V. apply in_writes in V as (z & m & Z & _ & ->). cbn [out server_book] in Z. apply in_map_iff in Z as (i & <- & Z). apply in_seq in Z. exact (Kr i ltac:(lia)).
  - change (In v (reads (into (client_book k)))) in V. apply in_reads in V as (z & m & Z & M & K & _). cbn [into client_book] in Z. apply in_map_iff in Z as (i & <- & Z). rewrite K. cbn [key heard_line]. apply Kr.
    destruct (exchange_in _ _ _ _ M) as (d & r0 & N & _). destruct (jo_read _ _ J) as (rest & E). assert (I : nth_error (tag 0 (vgroups s)) d = Some (i, r0)) by (rewrite E, nth_error_app1; [exact N|exact (nth_lt _ _ _ N)]).
    destruct (tag_place _ _ _ _ _ I) as (h & g & _ & _ & G & _). rewrite Nat.sub_0_r in G. exact (nth_lt _ _ _ G).
Qed.
(** The proxy's own answers: to which request, and what they are.  They are
    told from those passed on by what they say ([RSFate.own_or_passed]). *)
Theorem own_answers y svs w i h r : stands y svs w -> said_at (w_srv w) i h r -> w_org w i h = None ->
  own_answer r /\ In (rsp_status r) [400;403;417;501;502;505] /\ (forall m u, ~ passed_as m u r) /\
  ((exists a, nth_error (s_log (w_srv w)) i = Some a) \/ i = length (s_log (w_srv w)) /\ begun (w_srv w) = true).
Proof.
  intros St0 S O. destruct (stands_joined _ _ _ St0) as (_ & J & _). destruct St0 as (_ & R & _). pose proof (lk_replies _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ S) as Y. rewrite O in Y.
  split; [exact Y|]. split; [exact (own_status _ Y)|]. split; [intros m u; now apply RSFate.own_or_passed|]. destruct S as (g & G & _). apply nth_lt in G.
  pose proof (jo_done _ _ J) as [Sd Dn]. unfold vgroups in G. rewrite length_app, Sd in G. destruct (Nat.lt_ge_cases i (length (s_log (w_srv w)))) as [L|L].
  - left. destruct (nth_error (s_log (w_srv w)) i) eqn:A; [eauto|]. apply nth_error_None in A. lia.
  - right. unfold begun. destruct (s_pre (w_srv w)); cbn [length] in G; [lia|]. split; [lia|]. rewrite (proj2 (Nat.eqb_eq _ _)) by lia. apply orb_true_r.
Qed.

(** ** What will never be read (RS17) *)
Lemma halted_step c s s' : SStep c s s' -> s_mode s = Halted -> s_mode s' = Halted /\ s_log s' = s_log s.
Proof.
  intros H M. destruct H; cbn [s_mode s_log]; auto; try (destruct cl; auto; fail).
  all: match goal with R : Reads1 _ _ _ _ _ _ _ _ |- _ => rewrite M in R; inversion R; subst end; auto.
Qed.
Lemma log_step c s s' : SStep c s s' -> exists l, s_log s' = s_log s ++ l.
Proof. intros H. destruct H; cbn [s_log]; try (exists []; now rewrite app_nil_r). now exists [a]. Qed.
Theorem log_stays c s s' : SRun c s s' -> exists l, s_log s' = s_log s ++ l.
Proof. induction 1 as [|s1 s2 _ (l & E) H]; [exists []; now rewrite app_nil_r|]. destruct (log_step _ _ _ H) as (l2 & E2). exists (l ++ l2). now rewrite E2, E, app_assoc. Qed.
Theorem refused_stays c s s' i st a : SRun c s s' -> nth_error (s_log s) i = Some (Refused st a) -> nth_error (s_log s') i = Some (Refused st a).
Proof. intros H N. destruct (log_stays _ _ _ H) as (l & ->). now rewrite nth_error_app1 by exact (nth_lt _ _ _ N). Qed.
Theorem halted_stays c s s' : SRun c s s' -> s_mode s = Halted -> s_mode s' = Halted /\ s_log s' = s_log s.
Proof. induction 1 as [|s1 s2 _ IH H]; intros M; [auto|]. destruct (IH M) as [M1 E]. destruct (halted_step _ _ _ H M1) as [M2 E2]. split; [exact M2|congruence]. Qed.
