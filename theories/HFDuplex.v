(** * HF-III-A, one exchange in both directions (HF96, HF100; RFC 9112 §2.1, §6.3, §8, §9)

    A connection carries two streams of octets.  [Trip] is one exchange on
    it, the whole of it on octets:

    - the client writes [u], some text of its request [q] in the strict
      grammar; [y] is what it sends after it;
    - [xq] is what of [u ++ y] has reached the server, [es] how that
      direction stands: a connection may break at any octet;
    - the server makes of [xq] what [HFServerRead.ServerSays] allows and
      writes ([ServerActs]) the texts of its responses;
    - [xs] is what of them, and of what follows, has reached the client,
      [ec] how that direction stands;
    - the client reads [xs] as [HFAssoc.Answers] allows.

    Neither side knows more than its octets.  The theorems say what they
    then know of each other: [trip_request], [trip_cut_request],
    [trip_response], [cut_by_close]; [trip_exists]: whatever the
    client sends and whatever arrives, the exchange goes on in some way;
    [direct_trip]: the round trips of HF-I-D are such exchanges. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Early Response H1Ser RSer Server Proxy Conditional Range Cache Origin
  ClientReq HFContext HFStatus HFExchange HFTarget HFClient HFTurn HFReceive HFExact HFOctets HFServerRead HFClientRead HFAssoc.
Import ListNotations.

(** ** Texts of responses *)

(** [Wrote m up ws w d k]: [w] is some text of the interim responses and
    the final one in [ws], for a request of method [m] that offered an
    upgrade or not; [d]: the last one ends with the connection. *)
Inductive Wrote (m : bytes) (up : bool) : list response -> bytes -> bool -> conn -> Prop :=
| W_final r u k : RspOctets rstrict m u r k -> interim (rsp_status r) = false -> (rsp_status r = 101 -> up = true) -> Wrote m up [r] u false k
| W_close r u : ByClose rstrict m u r -> Wrote m up [r] u true CClose
| W_interim r u k0 ws w d k : RspOctets rstrict m u r k0 -> interim (rsp_status r) = true -> Wrote m up ws w d k -> Wrote m up (r :: ws) (u ++ w) d k.

(** ** The server's side *)
(** What the server knows of the method when it refuses: the request-line,
    if that could be read. *)
Definition AnswersFor (x m : bytes) : Prop := forall m' t v x1, ReqStart lenient_req x (m', t, v) x1 -> m = m'.

Inductive ServerActs (lv : level) (e : ending) (x : bytes) : option request -> list response -> bytes -> bool -> next -> Prop :=
| SA_serve q r c ws w d k n : ServerSays lv e x (SRead q r c) -> Wrote (req_method q) (offers_upgrade q) ws w d k ->
    (* §9.6: having to close, it SHOULD say so *)
    (obeys lv Should -> c = true -> k <> CKeep) ->
    n = match k with CTunnel => Switched r | CClose => Stop | CKeep => if c then Stop else Next r end ->
    ServerActs lv e x (Some q) ws w d n
| SA_refuse st m r w d k n : ServerSays lv e x (SRefuse (Some st)) -> AnswersFor x m -> rsp_status r = st -> Wrote m false [r] w d k ->
    ServerThen lv x (SRefuse (Some st)) n -> (k <> CKeep -> n = Stop) -> ServerActs lv e x None [r] w d n
| SA_silent v : v = SRefuse None \/ v = SEnd -> ServerSays lv e x v -> ServerActs lv e x None [] [] false Stop
| SA_wait : ServerSays lv e x SWait -> ServerActs lv e x None [] [] false (Next x).

(** ** The exchange *)
Record Trip (lv : level) (ro : rrole) (q : request) (u y : bytes) (es : ending) (xq : bytes) (got : option request) (ws : list response) (w : bytes) (d : bool)
  (sn : next) (z : bytes) (ec : ending) (xs : bytes) (seen : list (nat * response)) (left : list request * cnext) : Prop := {
  t_sent : exists c, ReqOctets strict u q c;
  t_up : exists b, u ++ y = xq ++ b;
  t_acts : ServerActs lv es xq got ws w d sn;
  t_down : exists b, w ++ z = xs ++ b;
  t_over : d = true -> z = [];        (* a response that ends with the connection is the last thing on it *)
  t_reads : Answers ro ec 0 [q] xs seen left
}.

(** ** Every reader takes the strict grammar *)
Lemma octets_strict p u q c : ReqOctets strict u q c -> ReqOctets p u q c.
Proof. intros [N H]. split; [exact N|]. intros z. exact (Req_mono strict p (profile_le_strict p) _ _ _ _ (H z)). Qed.
Lemma rsp_octets_mono rp rq m u r c : rprofile_le rp rq -> RspOctets rp m u r c -> RspOctets rq m u r c.
Proof. intros L H e. destruct (H e) as [N K]. split; [exact N|]. intros z. exact (Resp_mono rp rq L _ _ _ _ _ _ (K z)). Qed.
Lemma byclose_mono m x r : ByClose rstrict m x r -> ByClose rlenient m x r.
Proof.
  intros (minor & st & rs & fs & h & H & E & N & F & T & B & D). exists minor, st, rs, fs, h.
  split; [exact (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ H)|]. do 5 (split; [assumption|]). destruct D as [D|D]; [left|right; exact D].
  destruct D as (D1 & D2 & D3 & D4 & _ & _). repeat (split; [assumption|]). split; reflexivity.
Qed.

(** ** What the server knows of the request *)

(** It has all of it: the request it reads is the one that was sent, up
    to runs of spaces, and what it has not read is what came after. *)
Theorem trip_request lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c :
  Trip lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = u ++ b -> ServerSays lv es xq (SRead q' r c) -> r = b /\ req_sim q q'.
Proof.
  intros [(c0 & [_ T]) _ _ _ _ _] -> H. inversion H as [? ? ? R| | | |]; subst. destruct (req_one_cut _ _ _ _ _ _ _ _ _ (T b) R). auto.
Qed.

(** It has not: then it reads no request, and does not take the part it
    has for one. *)
Theorem trip_cut_request lv ro q u y es xq got ws w d sn z ec xs seen left b :
  Trip lv ro q u y es xq got ws w d sn z ec xs seen left -> u = xq ++ b -> b <> [] -> got = None /\ forall q' r c, ~ ServerSays lv es xq (SRead q' r c).
Proof.
  intros [(c0 & T) _ A _ _ _] -> N. assert (K : forall q' r c, ~ ServerSays lv es xq (SRead q' r c)).
  { intros q' r c H. destruct (server_reads _ _ _ _ _ _ H) as (v & -> & V). rewrite <- app_assoc in T.
    pose proof (req_not_early _ _ _ _ _ _ _ _ V (octets_strict lenient_req _ _ _ T)) as E. apply app_eq_nil in E as [_ E]. contradiction. }
  split; [|exact K]. inversion A as [q' r c ws' w' d' k n H| | |]; subst; auto. destruct (K _ _ _ H).
Qed.

(** ** What the client knows of the responses *)
Lemma final_interim q r : interim (rsp_status r) = false -> (rsp_status r = 101 -> offers_upgrade q = true) -> is_final q r = true.
Proof.
  intros F U. unfold is_final, interim_up. rewrite F. destruct (Nat.eqb_spec (rsp_status r) 101) as [E|E]; [rewrite (U E); reflexivity|rewrite andb_false_r; reflexivity].
Qed.
Lemma is_final_sim q r r' : rsp_sim r r' -> is_final q r = is_final q r'.
Proof. intros (_ & E & _). unfold is_final. rewrite E. reflexivity. Qed.
Lemma interim_not_final q r : interim (rsp_status r) = true -> is_final q r = false.
Proof. intros F. unfold is_final, interim_up. rewrite F. reflexivity. Qed.
Lemma byclose_final m x r : ByClose rstrict m x r -> interim (rsp_status r) = false /\ rsp_status r <> 101.
Proof.
  intros (minor & st & rs & fs & h & _ & _ & _ & E & T & B & _). rewrite E. cbn [rsp_status]. unfold tunnel in T. unfold no_body in B.
  apply orb_false_iff in T as [_ T]. apply orb_false_iff in B as [B _]. apply orb_false_iff in B as [B _]. apply orb_false_iff in B as [_ B]. apply Nat.eqb_neq in T. split; [|exact T]. unfold interim. rewrite B. reflexivity.
Qed.

Lemma skipn_skipn_app {A} (u v x : list A) : skipn (length v) (skipn (length u) (u ++ x)) = skipn (length u + length v) (u ++ x).
Proof. rewrite skipn_skipn. f_equal. lia. Qed.

(** What ends with the connection would go on, had more come. *)
Lemma byclose_more rp m x r y : ByClose rp m x r -> exists r', ByClose rp m (x ++ y) r'.
Proof.
  intros (minor & st & rs & fs & h & H & E & N & F & T & B & D). exists (mkResponse (1, minor) st rs fs (rsp_body r ++ y) []).
  exists minor, st, rs, fs, h. cbn [rsp_body]. split.
  { destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc. apply G. } split; [rewrite E, <- app_assoc; reflexivity|]. auto 10.
Qed.

(** One response at the front of the stream: what a client reads there,
    in whatever way the connection ended, is that response. *)
Lemma front_read ro e m u r k v xs b r' x' k' : RspOctets rstrict m u r k -> u ++ v = xs ++ b -> ClientSays ro e m xs (CRead r' x' k') ->
  rsp_sim r r' /\ v = x' ++ b /\ exists u', xs = u' ++ x'.
Proof.
  intros U E H. pose proof (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U) as U'.
  destruct (client_reads _ _ _ _ _ _ _ H) as [(u' & -> & W)|(_ & B & _ & _)].
  - rewrite <- app_assoc in E. pose proof (proj2 (W false) (x' ++ b)) as R. pose proof (proj2 (U' false) v) as R0. cbv beta in R, R0. rewrite E in R0.
    destruct (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R0 R) as [-> S0]. eauto.
  - exfalso. destruct (byclose_more _ _ _ _ b B) as (r2 & B2). rewrite <- E in B2. exact (byclose_only _ _ _ _ _ _ B2 (proj2 (U' false) v)).
Qed.

(** Whatever part has arrived, the client reads the first of the
    responses that were written, up to runs of spaces, and no other; and
    if it has a final one, it has them all, and what is left is what came
    after them.  Only a response that ends with the
    connection, on one that ended normally, is left out: see
    [cut_by_close]. *)
Theorem answers_wrote ro e k q ws w d c z xs b seen n : Wrote (req_method q) (offers_upgrade q) ws w d c -> w ++ z = xs ++ b -> (d = true -> z = [] /\ e <> EFin) ->
  Answers ro e k [q] xs seen n ->
  Forall2 rsp_sim (firstn (length seen) ws) (map snd seen) /\ length seen <= length ws /\
  (fst n = [] -> length seen = length ws /\ d = false /\ exists u', xs = u' ++ skipn (length u') xs /\ z = skipn (length u') xs ++ b).
Proof.
  intros W. revert z xs b seen n. induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 W IH]; intros z xs b seen n E D A.
  - inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F A'|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C T]; subst.
    + cbn. split; [constructor|]. split; [lia|discriminate].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (final_interim q r I0 J) in F. discriminate F.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). destruct (no_owner _ _ _ _ _ _ A') as [-> ->]. cbn. split; [constructor; [exact V|constructor]|]. split; [lia|]. intros _.
      split; [reflexivity|]. split; [reflexivity|]. rewrite Ev. exists v.
      rewrite skipn_app, Nat.sub_diag, skipn_all. cbn. auto.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). cbn. split; [constructor; [exact V|constructor]|]. split; [lia|]. intros _.
      split; [reflexivity|]. split; [reflexivity|]. rewrite Ev. exists v.
      rewrite skipn_app, Nat.sub_diag, skipn_all. cbn. auto.
  - assert (K : forall r' x1 c', ~ ClientSays ro e (req_method q) xs (CRead r' x1 c')).
    { intros r' x1 c' R. destruct (D eq_refl) as [-> N]. apply (client_keeps _ _ EOpen _ _ _ _ _ b) in R; [|exact N]. rewrite <- E, app_nil_r in R. inversion R as [? ? ? R'| | | | |]; subst.
      exact (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ C) R'). }
    inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F A'|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst; try (destruct (K _ _ _ R)).
    cbn. split; [constructor|]. split; [lia|discriminate].
  - rewrite <- app_assoc in E.
    inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F A'|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst.
    + cbn. split; [constructor|]. split; [lia|discriminate].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). destruct (IH _ _ _ _ _ Z D A') as (G1 & G2 & G3). cbn [length firstn map snd].
      split; [constructor; [exact V|exact G1]|]. split; [lia|]. intros X. destruct (G3 X) as (G4 & G5 & u' & G6 & G7). split; [lia|]. split; [exact G5|].
      rewrite Ev. exists (v ++ u').
      rewrite length_app, <- skipn_skipn_app, skipn_app, Nat.sub_diag, skipn_all. cbn [List.app skipn]. rewrite <- app_assoc, <- G6. auto.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in F. discriminate F.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in F. discriminate F.
Qed.

(** All of it has arrived: the client can read every response, and stands
    where they end. *)
Definition after (z : bytes) (c : conn) : cnext := match c with CKeep => CNext z | CClose => CStop | CTunnel => CSwitched z end.
Theorem wrote_all ro e k q ws w d c z : Wrote (req_method q) (offers_upgrade q) ws w d c -> (d = true -> z = [] /\ e = EFin) ->
  Answers ro e k [q] (w ++ z) (map (pair k) ws) ([], after z c).
Proof.
  intros W D. induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 W IH]; cbn [map].
  - pose proof (CS_read ro e _ _ _ _ _ (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U (finished e)) z)) as R.
    pose proof (final_interim q r I0 J) as F. destruct c; [eapply A_final; [exact R|exact F|apply A_here]|eapply A_last; [exact R|exact F|discriminate|constructor]..].
  - destruct (D eq_refl) as [-> ->]. rewrite app_nil_r. destruct (byclose_final _ _ _ C) as [I1 N].
    eapply A_last; [apply CS_read, rsp_octets_or_close; right; split; [exact (byclose_mono _ _ _ C)|split; reflexivity]| |discriminate|constructor].
    apply final_interim; [exact I1|contradiction].
  - rewrite <- app_assoc. eapply A_interim; [apply CS_read; exact (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U (finished e)) (w ++ z))|exact (interim_not_final q r I0)|exact (IH D)].
Qed.

(** *** The exchange, as the client sees it *)
Theorem trip_response lv ro q u y es xq q' ws w d sn z ec xs seen left :
  Trip lv ro q u y es xq (Some q') ws w d sn z ec xs seen left -> (d = true -> ec <> EFin) ->
  (exists b, xq = u ++ b) -> req_sim q q' /\ Forall2 rsp_sim (firstn (length seen) ws) (map snd seen) /\
  (fst left = [] -> length seen = length ws).
Proof.
  intros T D (b & E). assert (G : exists r c, ServerSays lv es xq (SRead q' r c) /\ exists k, Wrote (req_method q') (offers_upgrade q') ws w d k).
  { pose proof (t_acts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as A. inversion A; subst. eauto 6. }
  destruct G as (r & c & H & k & W). destruct (trip_request _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T E H) as [_ X]. split; [exact X|].
  destruct T as [_ _ _ (b' & Dn) Ov A]. rewrite <- (offers_sim _ _ X), <- (proj1 X) in W.
  destruct (answers_wrote _ _ _ _ _ _ _ _ _ _ _ _ _ W Dn (fun K => conj (Ov K) (D K)) A) as (G1 & _ & G2). split; [exact G1|]. intros F. exact (proj1 (G2 F)).
Qed.

(** The one way to be misled that RFC 9112 knows and accepts (§6.3): the
    content ends with the connection, the connection is cut and ends
    normally; what has come is read as the whole. *)
Theorem cut_by_close ro m x r b1 b2 : ByClose rlenient m x r -> rsp_body r = b1 ++ b2 ->
  exists xs r', x = xs ++ b2 /\ ClientSays ro EFin m xs (CRead r' [] CClose) /\ rsp_status r' = rsp_status r /\ rsp_fields r' = rsp_fields r /\ rsp_body r' = b1.
Proof.
  intros (minor & st & rs & fs & h & H & _ & _ & Er & T & B & D) Eb. destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & E & N & G).
  exists (u ++ b1), (mkResponse (1, minor) st rs fs b1 []). split; [rewrite E, Eb, app_assoc; reflexivity|]. rewrite Er. cbn [rsp_status rsp_fields rsp_body].
  split; [|auto]. apply CS_read, rsp_octets_or_close. right. split; [|auto]. exists minor, st, rs, fs, u. cbn [rsp_body]. auto 10.
Qed.

(** ** After the exchange *)

(** §9.6: a client that sent "close" reads the final response and no more. *)
Definition client_after (q : request) (n : cnext) : cnext :=
  match n with CNext x => if existsb (bytes_eqb s_close) (conn_options (req_fields q)) then CStop else CNext x | _ => n end.

Lemma persistent_close minor fs : persistent minor fs = true -> existsb (bytes_eqb s_close) (conn_options fs) = false.
Proof. unfold persistent. intros H. apply andb_true_iff in H as [H _]. apply negb_true_iff in H. exact H. Qed.

(** A request that arrived whole and was served, answered as §9.6 says:
    both ends use the connection again or neither does; if they do, each
    goes on where the other's next message begins. *)
Theorem trip_reuse es b q' r c ws w d k n z :
  ServerSays Should es b (SRead q' r c) -> Wrote (req_method q') (offers_upgrade q') ws w d k -> (c = true -> k <> CKeep) ->
  n = match k with CTunnel => Switched r | CClose => Stop | CKeep => if c then Stop else Next r end ->
  (n = Next r <-> client_after q' (after z k) = CNext z) /\ (n = Switched r <-> after z k = CSwitched z) /\ (n = Stop <-> client_after q' (after z k) = CStop).
Proof.
  intros H W K ->. destruct k; cbn [after client_after].
  - destruct c; [destruct (K eq_refl eq_refl)|]. inversion H as [? ? ? R| | | |]; subst. inversion R as [? m t maj minor fs x1 body tr ? forced ? _ _ _ _ _ _ P]; subst.
    destruct (P eq_refl) as [_ P']. cbn [req_fields]. rewrite (persistent_close _ _ P'). repeat split; intros; congruence.
  - repeat split; intros; congruence.
  - repeat split; intros; congruence.
Qed.

(** ** It goes on, whatever arrives *)

(** An answer of any final status without content, and the end of the
    connection with it. *)
Definition bare_answer (st : nat) : response := mkResponse (1, 1) st [] [(s_Content_Length, dec 0); (s_connection, s_close)] [] [].

Lemma octets_of m r : rser_ok m r = true ->
  RspOctets rstrict m (rser r) r (if tunnel m (rsp_status r) then CTunnel else if persistent 1 (rsp_fields r) then CKeep else CClose).
Proof. intros H e. split; [|intros z; exact (rser_roundtrip m r e z H)]. unfold rser. discriminate. Qed.

Lemma bare_ok m st : In st [400; 501; 505] -> rser_ok m (bare_answer st) = true /\ tunnel m st = false.
Proof.
  intros H. unfold rser_ok, rframe_ok, bodiless, no_cl, tunnel, no_body, bare_answer. cbn [rsp_status rsp_body rsp_version rsp_reason rsp_fields rsp_trailers].
  cbn [In] in H. repeat (destruct H as [<-|H]; [destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT); vm_compute; auto|]). destruct H.
Qed.
Lemma bare_wrote m up st : In st [400; 501; 505] -> Wrote m up [bare_answer st] (rser (bare_answer st)) false CClose.
Proof.
  intros H. destruct (bare_ok m st H) as [O T]. pose proof (octets_of m _ O) as U. cbn [bare_answer rsp_status rsp_fields] in U. rewrite T in U.
  change (persistent 1 [(s_Content_Length, dec 0); (s_connection, s_close)]) with false in U. cbn iota in U.
  apply W_final; [exact U| |]; cbn [bare_answer rsp_status]; cbn [In] in H; repeat (destruct H as [<-|H]; [reflexivity || discriminate|]); destruct H.
Qed.

Lemma answers_for x : exists m, AnswersFor x m.
Proof.
  destruct (head_pre lenient_req (S (length x)) x) as [[[[m t] v] fs]|] eqn:E.
  - exists m. intros m' t' v' x1 R. destruct (head_pre_complete _ _ _ _ R (S (length x)) ltac:(lia)) as (f & E' & _). congruence.
  - exists []. intros m' t' v' x1 R. destruct (head_pre_complete _ _ _ _ R (S (length x)) ltac:(lia)) as (f & E' & _). congruence.
Qed.

Lemma says_status p e x a : server_says p e x = SRefuse a -> exists st, a = Some st /\ In st [400; 501; 505].
Proof.
  unfold server_says. destruct (spec p x) as [q r c|st|] eqn:E; intros H; [discriminate| |].
  - injection H as <-. exists st. split; [reflexivity|]. unfold spec in E. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|s| |] eqn:F; try discriminate E. injection E as ->.
    destruct (exec_fuel_err _ _ _ _ F) as [->|[[-> _]|[-> _]]]; cbn; tauto.
  - destruct e; [discriminate|destruct (blank x); [discriminate|]..]; injection H as <-; exists 400; cbn; tauto.
Qed.

(** Whatever part of the request arrives and however the connection
    stands, the server has a course that obeys every SHOULD; and whatever
    part of what it writes arrives, the client reads on until it has its
    response or has to stop. *)
Theorem trip_exists ro q u y c es xq ec : ReqOctets strict u q c -> (exists b, u ++ y = xq ++ b) ->
  exists got ws w sn, forall z xs, (exists b, w ++ z = xs ++ b) ->
    exists seen left, Trip Should ro q u y es xq got ws w false sn z ec xs seen left /\ Halted ro ec left.
Proof.
  intros U P. assert (G : exists got ws w sn, ServerActs Should es xq got ws w false sn).
  { pose proof (server_says_ok lenient_req es xq eq_refl eq_refl) as H. destruct (server_says lenient_req es xq) as [q' r c'|a| |] eqn:E.
    - exists (Some q'), [bare_answer 501], (rser (bare_answer 501)), Stop. eapply SA_serve; [exact H|apply bare_wrote; cbn; tauto|discriminate|reflexivity].
    - destruct (says_status _ _ _ _ E) as (st & -> & I0). destruct (answers_for xq) as (m & M). exists None, [bare_answer st], (rser (bare_answer st)), Stop.
      eapply SA_refuse; [exact H|exact M|reflexivity|apply bare_wrote; exact I0|apply ST_close|reflexivity].
    - exists None, [], [], (Next xq). apply SA_wait. exact H.
    - exists None, [], [], Stop. apply (SA_silent _ _ _ SEnd); [right; reflexivity|exact H]. }
  destruct G as (got & ws & w & sn & A). exists got, ws, w, sn. intros z xs D. destruct (answers_go_on ro ec [q] 0 xs) as (seen & left & R & H0).
  exists seen, left. split; [|exact H0]. constructor; [eauto|exact P|exact A|exact D|discriminate|exact R].
Qed.

(** And any answer to it, interim responses first, arrives as it was
    written: the exchange is not only possible with an error. *)
Theorem trip_completes lv ro q u y c0 es q' c ws w d k ec z : ReqOctets strict u q c0 -> ServerSays lv es (u ++ y) (SRead q' y c) ->
  Wrote (req_method q') (offers_upgrade q') ws w d k -> (obeys lv Should -> c = true -> k <> CKeep) -> (d = true -> z = [] /\ ec = EFin) ->
  Trip lv ro q u y es (u ++ y) (Some q') ws w d (match k with CTunnel => Switched y | CClose => Stop | CKeep => if c then Stop else Next y end)
    z ec (w ++ z) (map (pair 0) ws) ([], after z k).
Proof.
  intros U H W K D. inversion H as [? ? ? R| | | |]; subst. destruct (req_one_cut _ _ _ _ _ _ _ _ _ (proj2 U y) R) as [_ X].
  constructor; [eauto|exists []; symmetry; apply app_nil_r|eapply SA_serve; eauto|exists []; symmetry; apply app_nil_r|intros E; exact (proj1 (D E))|].
  refine (wrote_all ro ec 0 q ws w d k z _ D). rewrite (offers_sim _ _ X), (proj1 X). exact W.
Qed.

(** ** The exchanges of HF-I-D *)
Lemma server_wrote q ws : server_ok q ws = true -> exists k, Wrote (req_method q) (offers_upgrade q) ws (concat (map rser ws)) false k.
Proof.
  unfold server_ok. intros K. rewrite !andb_true_iff in K. destruct K as [[Hs Hall] _].
  induction ws as [|r ws IH]; [discriminate Hs|]. cbn [forallb] in Hall. apply andb_true_iff in Hall as [Hr Hall]. pose proof (octets_of _ _ (one_ok_rser _ _ Hr)) as U.
  destruct ws as [|r2 ws].
  - cbn [shape_ok] in Hs. apply negb_true_iff in Hs. cbn [map concat]. rewrite app_nil_r. eexists. apply W_final; [exact U|exact Hs|].
    intros E. unfold one_ok in Hr. rewrite !andb_true_iff in Hr. destruct Hr as [[[[[_ _] H101] _] _] _]. rewrite E in H101. cbn [Nat.eqb negb orb] in H101.
    rewrite !andb_true_iff in H101. destruct H101 as [[H1 _] _]. exact H1.
  - change (shape_ok (r :: r2 :: ws)) with (interim (rsp_status r) && shape_ok (r2 :: ws)) in Hs. apply andb_true_iff in Hs as [Hi Hs].
    destruct (IH Hs Hall) as (k & W). exists k. exact (W_interim _ _ _ _ _ _ _ _ _ U Hi W).
Qed.

Theorem direct_trip {St : Type} (A : HFMethod.app St) L lv c p rp ro s q q' ls s' r seen es ec y z : DirectVia A L lv c p rp s q q' ls s' r seen ->
  exists sn n, Trip Must ro q (ser q) y es (ser q ++ y) (Some q) seen (concat (map rser seen)) false sn z ec (concat (map rser seen) ++ z) (map (pair 0) seen) ([], n).
Proof.
  intros [w C R S0 _ _ K V]. pose proof (client_ok_ser _ (proj1 C)) as O. pose proof (read_exact _ _ _ O R) as ->.
  rewrite (sees_exact _ _ _ _ _ S0 K V). destruct (server_wrote _ _ K) as (k & W).
  assert (U : ReqOctets strict (ser q) q (negb (persistent 1 (req_fields q)))).
  { split; [|intros y0; exact (ser_roundtrip q y0 O)]. unfold ser. intros E. apply app_eq_nil in E as [_ E]. discriminate E. }
  do 2 eexists. eapply trip_completes; [exact U| |exact W|intros X; destruct X|discriminate].
  apply SS_read. exact (proj2 (octets_strict lenient_req _ _ _ U) y).
Qed.
