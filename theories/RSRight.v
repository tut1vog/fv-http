(** * RS-VI: whose a response is, said without a machine (RS54 to RS58) *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRObs RTSys.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFProxy HFConn HFDuplex HFExpectConn HFMulti.
From FvHttp Require Import RefCore RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed RefClosedEx.
From FvHttp Require RefUser RefRelayConform RSStatusEx RSTwoWays.
From FvHttp Require Import RSReads RSH1 RSRelay RSFate RSSeat RSFacts RSCommit RSApart RSBlind.
From FvHttp Require Import TREarly RSEarly.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Whose it is, in the octets *)
(** [Rightful y w i r]: [r], given to the user as an answer to its [i]-th
    request, is one of that request's.  Either it was passed on: the
    request read from the user was turned into the one request that some
    upstream connection carried, the program at the far end read nothing on
    that connection but octets of that request, all that the proxy read
    there is what that program wrote, it is one response, and [r] is that
    response passed on.  Or the proxy wrote it itself: it is one of the
    proxy's own answers.  No commit, no fact and no verdict of a candidate is
    in this. *)
Inductive Rightful (y : system) (w : world) (i : nat) (r : response) : Prop :=
| RF_passed c q q' k h d u cl cl' :
    nth_error (c_sent (side y)) i = Some q -> forwarded_as q q' -> c_sent k = [q'] -> ReqOctets strict (queued k) q' cl ->
    nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> Begins (in_of h) (queued k) -> in_of h <> [] ->
    c_all k = text_of h d -> c_got k = [(0, u)] -> ClientSays RoleProxy (c_end k) (req_method q') (text_of h d) (CRead u [] cl') ->
    passed_as (req_method q) u r -> Rightful y w i r
| RF_made q : nth_error (c_sent (side y)) i = Some q -> own_answer r -> Rightful y w i r.
Lemma tag_in (gs : list (list response)) : forall n i r, In (i, r) (tag n gs) -> exists g, n <= i /\ nth_error gs (i - n) = Some g /\ In r g.
Proof.
  induction gs as [|g gs IH]; intros n i r I; [destruct I|]. cbn [tag] in I. apply in_app_or in I as [I|I].
  - apply in_map_iff in I as (r0 & [= <- <-] & I). exists g. rewrite Nat.sub_diag. auto.
  - destruct (IH _ _ _ I) as (g0 & L & N & J). exists g0. split; [lia|]. split; [|exact J]. replace (i - n) with (S (i - S n)) by lia. exact N.
Qed.
Lemma got_said_at y svs w i r : stands y svs w -> In (i, r) (c_got (side y)) -> exists h, said_at (w_srv w) i h r.
Proof.
  intros S I. destruct (stands_joined _ _ _ S) as (_ & J & _). destruct (jo_read _ _ J) as (rest & E). assert (T : In (i, r) (tag 0 (vgroups (w_srv w)))) by (rewrite E; apply in_or_app; now left).
  apply tag_in in T as (g & _ & N & Ig). rewrite Nat.sub_0_r in N. apply In_nth_error in Ig as (h & H). exists h, g. auto.
Qed.
Lemma came_begins y svs w c i k h d : RSRelay.stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> Begins (in_of h) (queued k).
Proof.
  intros S N D. destruct S as (B & _ & _ & Up & Ds).
  destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
  destruct (Ds _ _ _ _ _ D N2) as (_ & _ & Ai & _). destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
  destruct (conn_ends _ _ _ _ Ju) as (_ & _ & (b & Bo) & _). exists (b ++ c_left k). unfold queued. now rewrite Bo, Ai, <- app_assoc.
Qed.
Lemma said_rightful u0 y svs w i h r : RefUser.u_conn u0 = cfresh -> Closed u0 y -> RSRelay.stands y svs w -> said_at (w_srv w) i h r -> interim (rsp_status r) = false ->
  (exists q, nth_error (c_sent (side y)) i = Some q) -> Rightful y w i r.
Proof.
  intros U C S H F (q0 & Q0). pose proof S as (_ & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk. pose proof (lk_replies _ Lk _ _ _ H) as Y.
  destruct (w_org w i h) as [[c n]|]; [|exact (RF_made _ _ _ _ _ Q0 Y)]. destruct Y as (k & q & q' & u & N & _ & Sq & Gn & _ & Fw & Pa & Wh).
  destruct (stands_joined _ _ _ S) as (_ & J & _). pose proof (jo_taken _ _ J _ _ (Wh F)) as Qi. pose proof (nth_error_In _ _ Gn) as Ig.
  destruct (read_whole _ _ _ _ _ _ _ _ S N Ig) as (q1 & cl & Sq1 & G & _ & Rs). rewrite Sq in Sq1. injection Sq1 as <-.
  destruct (got_said _ _ _ S _ _ _ (H_got _ _ _ _ _ _ _ N Ig)) as (hd & d & D & T & _). destruct (all_octets _ _ _ _ _ _ _ _ _ _ _ U C S N D Ig) as [Z A]. rewrite Z, A in Rs.
  destruct (desk_attends _ _ _ _ _ _ _ _ S N D) as [At _]. destruct S as (B & R' & P & Up & Ds). destruct (Up _ _ _ N) as (Ju & _). destruct (conn_ends _ _ _ _ Ju) as (Kr & _). destruct (sent_text _ Kr _ Sq) as (cl0 & O).
  eapply RF_passed; try eassumption; [exact (came_begins y svs w _ _ _ _ _ (conj B (conj R' (conj P (conj Up Ds)))) N D)|exact (answers_after_reading _ _ At T)].
Qed.
(** Every final response that the user has got in REF, however early the
    origin servers answered. *)
Theorem rightful_all u0 y svs w i r : RefUser.u_conn u0 = cfresh -> Closed u0 y -> RSRelay.stands y svs w -> In (i, r) (c_got (side y)) -> interim (rsp_status r) = false -> Rightful y w i r.
Proof.
  intros U C S I F. destruct (got_said_at _ _ _ _ _ S I) as (h & H). destruct (stands_joined _ _ _ S) as (_ & J & _). pose proof (jo_below _ _ J _ _ I) as L.
  assert (Q : exists q, nth_error (c_sent (side y)) i = Some q) by (destruct (nth_error (c_sent (side y)) i) eqn:E; [eauto|apply nth_error_None in E; lia]).
  eapply said_rightful; eassumption.
Qed.
(** The two ways exclude each other, and one look at the response tells
    which it was. *)
Theorem made_or_passed m u r : own_answer r -> ~ passed_as m u r.
Proof. exact (own_or_passed m u r). Qed.
(** A connection upstream serves one exchange, and an exchange has one. *)
Theorem rightful_one y svs w c c' i i' k k' : RSRelay.stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (w_ups w) c' = Some (i', k') -> c = c' <-> i = i'.
Proof. intros S N N'. split; [intros <-; congruence|intros <-; now destruct (upstream_one _ _ _ S _ _ _ _ _ N N')]. Qed.

(** ** The facts against what was done *)
(** A server gives one final response to a request, and it is the last. *)
Lemma wrote_only m up ws v d k : Wrote m up ws v d k -> forall h r, nth_error ws h = Some r -> interim (rsp_status r) = false -> S h = length ws.
Proof.
  induction 1 as [r u k _ _ _|r u _|r u k0 ws v d k _ I _ _ IH]; intros [|h] r0 N F; try reflexivity; try (destruct h; discriminate N); cbn [nth_error length] in *; [congruence|now rewrite (IH _ _ N F)].
Qed.
Lemma pre_only c s : SRun c sfresh s -> forall h e, nth_error (s_pre s) h = Some e -> interim (rsp_status (fst e)) = false -> S h = length (s_pre s).
Proof.
  induction 1 as [|s s' _ IH H]; intros h e0 N F; [destruct h; discriminate N|]. destruct H; cbn [s_pre] in *; try exact (IH _ _ N F); try (destruct h; discriminate N).
  match goal with P : pre_final _ = false |- _ => rename P into Pf end. rewrite length_app. cbn [length]. destruct (Nat.lt_ge_cases h (length (s_pre s))) as [L|L].
  - exfalso. rewrite nth_error_app1 in N by exact L. apply not_true_iff_false in Pf. apply Pf, existsb_exists. exists e0. split; [exact (nth_error_In _ _ N)|now rewrite F].
  - assert (h < length (s_pre s ++ [(r, t)])) as X by (apply nth_error_Some; congruence). rewrite length_app in X. cbn in X. lia.
Qed.
Lemma final_only c s i h h' r r' : SRun c sfresh s -> said_at s i h r -> said_at s i h' r' -> interim (rsp_status r) = false -> interim (rsp_status r') = false -> h = h' /\ r = r'.
Proof.
  intros R (g & G & H) (g' & G' & H') F F'. rewrite G in G'. injection G' as <-. assert (E : S h = length g /\ S h' = length g); [|destruct E; assert (h = h') as <- by lia; split; congruence].
  unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L].
  - rewrite nth_error_app1 in G by exact L. destruct (server_reply _ _ _ _ R G) as (a & v & k & _ & Rp & _).
    assert (W : exists m up d, Wrote m up g v d k) by (destruct a as [q|st0 m|m]; [destruct Rp as (d & W)|destruct Rp as (r0 & d & -> & _ & W)..]; eauto). destruct W as (m & up & d & W). split; eapply wrote_only; eassumption.
  - rewrite nth_error_app2 in G by exact L. destruct (s_pre s) as [|e l] eqn:P; [destruct (i - length (s_said s)); discriminate G|]. destruct (i - length (s_said s)) as [|n]; [|destruct n; discriminate G].
    assert (Eg : g = map fst (s_pre s)) by (rewrite P; now injection G). subst g. rewrite length_map. split; [rewrite nth_error_map in H; destruct (nth_error (s_pre s) h) as [e1|] eqn:N; [|discriminate H]; injection H as <-; exact (pre_only _ _ R _ _ N F)|].
    rewrite nth_error_map in H'. destruct (nth_error (s_pre s) h') as [e1|] eqn:N; [|discriminate H']. injection H' as <-. exact (pre_only _ _ R _ _ N F').
Qed.
Section Told.
Variables (u0 : RefUser.user) (y : system) (svs : list (sconn * list sconn)) (w : world).
Hypothesis (Fresh : RefUser.u_conn u0 = cfresh) (Cl : Closed u0 y) (St : RSRelay.stands y svs w).
Local Abbreviation fact_ := (told y w).

(** *** Own, Swap and Use (RS56) *)
Lemma org_none i h r : said_at (w_srv w) i h r -> w_org w i h = None -> own_answer r.
Proof. intros S O. destruct St as (_ & R & _). pose proof (lk_replies _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ S) as Y. now rewrite O in Y. Qed.
Theorem use_done i c : fact_ (Use i c 0) -> exists h r m k u, final_answer w i h r /\ nth_error (w_ups w) c = Some (i, k) /\ c_got k = [(0, u)] /\ passed_as m u r.
Proof.
  intros H. inversion H as [| | | | |i0 c0 X| | | |]; subst. inversion X as [| | | |i0 h r c0 n Fa O| | | | |]; subst; [|discriminate]. pose proof Fa as (S & _). destruct St as (B & R & P). pose proof (lk_replies _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ S) as Y.
  rewrite O in Y. destruct Y as (k & q & q' & u & N & _ & _ & G & _ & _ & Pa & _). destruct (read_whole _ _ _ _ _ _ _ _ (conj B (conj R P)) N (nth_error_In _ _ G)) as (_ & _ & _ & G' & _). exists h, r, (req_method q), k, u. auto.
Qed.
(** An answer in place of a response: the response was read whole, and the
    answer is the proxy's own.  Once the proxy is through with the
    connection, its rule had declined the response, and the answer is 502. *)
Theorem swap_done i c : fact_ (Swap i c 0) -> exists h r k u, final_answer w i h r /\ own_answer r /\ nth_error (w_ups w) c = Some (i, k) /\ c_got k = [(0, u)] /\
  (Kept w -> c_mode k = MClosed -> rsp_status r = 502 /\ exists q', c_sent k = [q'] /\ RSTwo.declined (req_method q') u = true).
Proof.
  intros H. inversion H as [| | | | | |i0 c0 X| | |]; subst. inversion X as [| | | | |i0 h r c0 k p Fa O N I| | | |]; subst; [|discriminate]. destruct p as [n u].
  destruct (read_whole _ _ _ _ _ _ _ _ St N I) as (_ & _ & _ & G & _). exists h, r, k, u. split; [exact Fa|]. split; [exact (org_none _ _ _ (proj1 Fa) O)|]. split; [exact N|]. split; [exact G|].
  intros Kp M. assert (Last : forall h' r', said_at (w_srv w) i h' r' -> interim (rsp_status r') = false -> h' = h /\ r' = r).
  { intros h' r' S' F'. destruct (stands_joined _ _ _ St) as (Jr & _). destruct (conn_ends _ _ _ _ Jr) as (_ & Sr & _).
    exact (final_only _ _ _ _ _ _ _ Sr S' (proj1 Fa) F' (proj1 (proj2 Fa))). }
  destruct (Kp _ _ _ N M) as [pre u1 h1 r1 Gk Fu Sd Og|pre u1 q' Sq Gk Fu De (h1 & q1 & Sd & _)|q' e Sq _ Fo _ _].
  - exfalso. pose proof (lk_replies _ (relays_linked _ (RefRelayConform.rr_world _ _ _ (proj1 (proj2 St)))) _ _ _ Sd) as Y. rewrite Og in Y. destruct Y as (k1 & q & q' & u2 & N1 & _ & _ & G1 & _ & _ & Pa & _).
    rewrite N in N1. injection N1 as <-. rewrite Gk, nth_error_app2, Nat.sub_diag in G1 by lia. injection G1 as <-. destruct (Last _ _ Sd ltac:(now rewrite (passed_same _ _ _ Pa))) as [-> ->]. congruence.
  - destruct (Last _ _ Sd eq_refl) as [_ <-]. split; [reflexivity|]. exists q'. split; [exact Sq|]. rewrite G in Gk. destruct pre as [|? [|? ?]]; [injection Gk as <-; exact De|discriminate Gk|discriminate Gk].
  - exfalso. destruct (read_whole _ _ _ _ _ _ _ _ St N I) as (_ & _ & _ & _ & Fi & _). rewrite G in Fo. inversion Fo as [|? ? [_ F1]]; subst. cbn in F1. congruence.
Qed.
Theorem own_done i : fact_ (Own i) -> exists h r, final_answer w i h r /\ own_answer r /\ forall c k, nth_error (w_ups w) c = Some (i, k) -> c_got k = [].
Proof.
  intros H. inversion H as [| | | | | | |i0 [X|X]| |]; subst.
  - inversion X as [| | | | | | |i0 h r Fa O N| |]; subst; [|discriminate]. exists h, r. split; [exact Fa|]. split; [exact (org_none _ _ _ (proj1 Fa) O)|]. intros c k Nc. destruct (N (listed _ _ _ _ Nc)).
  - inversion X as [| | | | | |i0 h r c k Fa O N G| | |]; subst; [|discriminate]. exists h, r. split; [exact Fa|]. split; [exact (org_none _ _ _ (proj1 Fa) O)|]. intros c' k' Nc. destruct (upstream_one _ _ _ St _ _ _ _ _ N Nc) as [_ <-]. exact G.
Qed.
(** The proxy's own answers are eleven, the same in every execution: of
    what an origin server wrote there is nothing in them. *)
Definition all_made := flat_map (fun st0 => [reject_response s_HEAD st0; reject_response [] st0]) [403; 417; 501; 502] ++ map bare_answer [400; 501; 505].
Theorem made_fixed r : own_answer r -> In r all_made.
Proof.
  intros [(m & st0 & I & ->)|(st0 & I & ->)]; unfold all_made; apply in_or_app; [left|right; now apply in_map]. apply in_flat_map. exists st0. split; [exact I|].
  unfold reject_response. destruct (bytes_eqb m s_HEAD); [left|right; left]; reflexivity.
Qed.
(** The final answer itself tells [Use] from the other two: a response that
    is passed on has a Via of the proxy's, and an answer of the proxy's own
    has none.  It is not said that it tells [Own] from [Swap]: for that one
    has to know whether the proxy read a response on the connection
    ([swap_done], [own_done]). *)
Definition via r := field_values s_via_n (rsp_fields r).
Theorem source_seen i h r x : final_answer w i h r -> fact_ x -> settling i x -> (match x with Use _ _ _ => True | _ => False end <-> via r <> []).
Proof.
  intros Fa H Se. destruct x as [| | | | |j c n|j c n|j| |]; try contradiction; cbn in Se; subst j.
  - inversion H; subst. destruct (use_done _ _ H) as (h' & r' & m & k & u & Fa' & _ & _ & Pa). destruct (final_one _ _ _ _ _ _ Fa Fa') as [_ <-]. split; [intros _; exact (passed_via _ _ _ Pa)|auto].
  - inversion H; subst. destruct (swap_done _ _ H) as (h' & r' & k & u & Fa' & Ow & _). destruct (final_one _ _ _ _ _ _ Fa Fa') as [_ <-]. split; [intros []|intros V; exact (V (own_via _ Ow))].
  - destruct (own_done _ H) as (h' & r' & Fa' & Ow & _). destruct (final_one _ _ _ _ _ _ Fa Fa') as [_ <-]. split; [intros []|intros V; exact (V (own_via _ Ow))].
Qed.

(** *** Began and Consumed (RS57) *)
(** What the origin's program has read on a connection is, from the first
    octet on, a beginning of the octets of the one request there. *)
Theorem began_read c j a : fact_ (Began c j a) -> exists i k q cl h d, nth_error (w_ups w) c = Some (i, k) /\ nth_error (y_desks y) c = Some (h, d) /\ c_sent k = [q] /\ ReqOctets strict (queued k) q cl /\
  a = 0 /\ in_of h <> [] /\ in_of h = firstn (length (in_of h)) (skipn a (queued k)).
Proof.
  intros H. inversion H as [|c0 i k h d N D I| | | | | | | |]; subst. destruct (came_sent _ _ _ St _ _ _ _ _ N D I) as (q & Q). destruct (came_begins _ _ _ _ _ _ _ _ St N D) as (z & Z).
  pose proof St as (_ & _ & _ & Up & _). destruct (Up _ _ _ N) as (Ju & _). destruct (conn_ends _ _ _ _ Ju) as (Kr & _). destruct (sent_text _ Kr _ Q) as (cl & O).
  exists i, k, q, cl, h, d. do 5 (split; [first [assumption|reflexivity]|]). split; [exact I|]. cbn [skipn]. now rewrite Z, firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
Qed.
(** It has consumed the request if it has read these octets all, no fewer
    and no more, and has taken them for that request. *)
Theorem consumed_read c j b : fact_ (Consumed c j b) -> exists i k q cl h d, nth_error (w_ups w) c = Some (i, k) /\ nth_error (y_desks y) c = Some (h, d) /\ c_sent k = [q] /\ ReqOctets strict (queued k) q cl /\
  read_there h d q /\ in_of h = queued k /\ b = length (queued k).
Proof.
  intros H. inversion H as [| |c0 i k h d q z cl N D Rd Rs| | | | | | |]; subst. destruct (took_whole _ _ _ _ _ _ _ _ _ St N D Rd) as (Q & Ei & Z).
  pose proof St as (_ & _ & _ & Up & _). destruct (Up _ _ _ N) as (Ju & _). destruct (conn_ends _ _ _ _ Ju) as (Kr & _). destruct (sent_text _ Kr _ Q) as (cl' & O).
  exists i, k, q, cl', h, d. do 6 (split; [assumption|]). rewrite (Z _ _ Rs), Nat.sub_0_r. now rewrite Ei.
Qed.
Corollary part_not_consumed c i k h d : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> in_of h <> queued k -> forall j b, ~ fact_ (Consumed c j b).
Proof. intros N D Ne j b H. destruct (consumed_read _ _ _ H) as (i' & k' & q & cl & h' & d' & N' & D' & _ & _ & _ & E & _). congruence. Qed.

(** Whatever an origin's program had read by the time that it wrote, was of
    the one request on that connection: it read past the end of none. *)
Theorem answered_within c j s e : fact_ (Answered c j s e) -> exists i k q h d, nth_error (w_ups w) c = Some (i, k) /\ nth_error (y_desks y) c = Some (h, d) /\ c_sent k = [q] /\ s = 0 /\ e = length (text_of h d) /\
  forall h1 h2, h = h1 ++ h2 -> length (in_of h1) <= length (queued k) /\ in_of h1 = firstn (length (in_of h1)) (queued k).
Proof.
  intros H. inversion H as [| | |c0 i k h d N D T| | | | | |]; subst. destruct (desk_attends _ _ _ _ _ _ _ _ St N D) as [At _].
  destruct (came_sent _ _ _ St _ _ _ _ _ N D (answers_after_reading _ _ At T)) as (q & Q). destruct (came_begins _ _ _ _ _ _ _ _ St N D) as (z & Z).
  exists i, k, q, h, d. do 5 (split; [first [assumption|reflexivity]|]). intros h1 h2 ->. assert (E : in_of (h1 ++ h2) = in_of h1 ++ in_of h2) by (unfold in_of; now rewrite map_app, concat_app). rewrite E, <- app_assoc in Z.
  split; [rewrite Z, length_app; lia|]. now rewrite Z, firstn_app, Nat.sub_diag, firstn_all, app_nil_r.
Qed.

(** *** Place (RS58) *)
(** [told] has [Place i] as soon as the proxy has settled on the answer: it
    is early.  [got_placed] goes from what was received to the fact, and
    [placed_unsent] says that there is no way back, not even to one octet
    written.  A candidate that needs to know what was sent or received has
    to have facts for that; there is none here.
    What the user has, was placed; *)
Theorem got_placed i r : In (i, r) (c_got (side y)) -> interim (rsp_status r) = false -> fact_ (Place i) /\ exists h, final_answer w i h r.
Proof.
  intros I F. destruct (got_said_at _ _ _ _ _ St I) as (h & H). destruct (final_first _ _ _ _ H F) as (h1 & r1 & Fa).
  destruct (stands_joined _ _ _ St) as (Jr & _). destruct (conn_ends _ _ _ _ Jr) as (_ & Sr & _). destruct (final_only _ _ _ _ _ _ _ Sr H (proj1 Fa) F (proj1 (proj2 Fa))) as [<- <-].
  split; [|eauto]. constructor. exact (H_put _ _ _ _ _ Fa).
Qed.
(** and what was placed reaches the user or meets a closed connection, once
    nothing is owed any more. *)
Theorem placed_got i : Done y w -> fact_ (Place i) -> i < length (c_sent (side y)) -> has_final (got_of i (c_got (side y))) = true \/ closed_down (side y) = true.
Proof. intros D _ L. exact (proj2 (dn_user _ _ D i L)). Qed.
End Told.
(** But [Place] is of the time when the proxy settles on its answer, not of
    that when its first octet goes out: here the proxy has written nothing,
    the user has gone, and the answer counts as placed. *)
Lemma settled_unsent y svs w1 : RSRelay.stands y svs w1 -> r_phase (y_relay y) = Finishing -> r_out (y_relay y) <> [] ->
  (let t := d_sent (ledger (y_trace y)) ++ r_out (y_relay y) in 12 <= length t /\ RSStatusEx.status_at t = 417) -> d_sent (ledger (y_trace y)) = [] -> told y w1 (Place 0) /\ s_out (w_srv w1) = [].
Proof.
  intros S Ph Ne T O. pose proof (made_up _ _ _ 417 S Ph Ne T ltac:(apply Nat.leb_le; reflexivity)) as F. split.
  - apply existsb_exists in F as (r & I & Hr). apply In_nth_error in I as (h & H). destruct (nth_error (vgroups (w_srv w1)) 0) as [g|] eqn:Eg; [|rewrite nth_overflow in H by (now apply nth_error_None); destruct h; discriminate H].
    rewrite (nth_error_nth _ _ _ Eg) in H. assert (Sd : said_at (w_srv w1) 0 h r) by (exists g; auto). destruct (final_first _ _ _ _ Sd) as (h1 & r1 & Fa); [apply Nat.leb_le in Hr; unfold interim; rewrite (proj2 (Nat.ltb_ge _ _) Hr); now rewrite andb_false_r|]. constructor. exact (H_put _ _ _ _ _ Fa).
  - destruct S as (_ & R & _). pose proof (f_equal d_sent (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R))) as Wo. rewrite Ph in Wo. cbn [shown wires_of d_sent] in Wo. now rewrite Wo.
Qed.
Lemma told_quiet : c_got (side RSTwoWays.told_whole) = [] /\ d_sent (ledger (y_trace RSTwoWays.told_whole)) = [].
Proof. split; vm_compute; reflexivity. Qed.
Lemma placed_at y : (exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y) -> (exists svs w, RSRelay.stands y svs w) -> r_phase (y_relay y) = Finishing -> r_out (y_relay y) <> [] ->
  (let t := d_sent (ledger (y_trace y)) ++ r_out (y_relay y) in 12 <= length t /\ RSStatusEx.status_at t = 417) -> c_got (side y) = [] /\ d_sent (ledger (y_trace y)) = [] ->
  exists y svs w, (exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y) /\ RSRelay.stands y svs w /\ told y w (Place 0) /\ c_got (side y) = [] /\ s_out (w_srv w) = [].
Proof. intros U (svs & w & S) Ph Ne T [G O]. destruct (settled_unsent _ _ _ S Ph Ne T O) as [P Q]. exists y, svs, w. auto 6. Qed.
Theorem placed_unsent : exists y svs w, (exists u0, RefUser.u_conn u0 = cfresh /\ Closed u0 y) /\ RSRelay.stands y svs w /\ told y w (Place 0) /\ c_got (side y) = [] /\ s_out (w_srv w) = [].
Proof.
  destruct RSTwoWays.two_ways as (U & C & (s1 & w1 & S1 & _) & _). destruct told_facts as (Ph & Ne & T & _).
  exact (placed_at _ (ex_intro _ _ (conj U C)) (ex_intro _ s1 (ex_intro _ w1 S1)) Ph Ne T told_quiet).
Qed.
