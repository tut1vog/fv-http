(** * HF-III-A, one exchange in both directions (HF96, HF100; RFC 9112 §2.1, §6.3, §8, §9)

    A connection carries two streams of octets.  [Trip] is one exchange on
    it, or as much of it as has been executed, on octets:

    - the client writes [u], some text of its request [q] in the strict
      grammar; [y] is what it sends after it;
    - [xq] is what of [u ++ y] has reached the server, [es] how that
      direction stands: a connection may break at any octet;
    - the server makes of [xq] what [HFServerRead.ServerSays] allows and
      writes ([ServerActs]) the texts of its responses;
    - [z] is what the server sends after them, for later requests: nothing,
      if it has not answered or has closed;
    - [xs] is what of [w ++ z] has reached the client, [ec] how that
      direction stands;
    - the client reads [xs] as [HFAssoc.Answers] allows.

    [Trip] holds of every prefix of an execution; [Completed] says that the
    final response has been read.  Neither side knows more than its octets.
    The theorems say what they then know of each other:

    - of the request: [trip_request], [trip_cut_request];
    - of the responses: [trip_source], what the client reads is what the
      server sent for this request, in each of its four courses;
      [completed_source]; [trip_response]; [cut_by_close];
    - of the connection: [trip_reuse], [trip_must_close],
      [trip_close_said], [trip_permission].

    Two kinds of existence are kept apart: [trip_exists] and [trip_full]
    say that octets can always be exchanged as RFC 9112 asks, with an error
    response if need be; [Compliant] is an exchange that is one of HTTP as
    a whole, client, application and wire, and [direct_compliant] gives
    it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Early Response H1Ser RSer Server Proxy Conditional Range Cache Origin
  ClientReq HFContext HFStatus HFExchange HFTarget HFClient HFTurn HFReceive HFRelay HFExact HFOctets HFServerRead HFClientRead HFAssoc.
Import ListNotations.

(** ** Texts of responses *)

(** [Wrote m up ws w d k]: [w] is some text of the interim responses and
    the final one in [ws], for a request of method [m] that offered an
    upgrade or not; [d]: the last one ends with the connection; [k]: what
    the server does with the connection after it.  An interim response has
    no "close": the server would have to close after it (§9.6), and the
    request would be left without a final response. *)
Inductive Wrote (m : bytes) (up : bool) : list response -> bytes -> bool -> conn -> Prop :=
| W_final r u k : RspOctets rstrict m u r k -> interim (rsp_status r) = false -> (rsp_status r = 101 -> up = true) -> Wrote m up [r] u false k
| W_close r u : ByClose rstrict m u r -> Wrote m up [r] u true CClose
| W_interim r u k0 ws w d k : RspOctets rstrict m u r k0 -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false -> Wrote m up ws w d k -> Wrote m up (r :: ws) (u ++ w) d k.

(** ** The server's side *)
(** HF-O51 (O51e): the method is fixed by what has come.  A request-line
    can still come, and every request-line that [x] can still become has
    the method [m]: the method and what ends it are in, though the rest of
    the line (a long target, RFC 9112 §3) may not be. *)
Definition MethodFixed (x m : bytes) : Prop :=
  (exists y t v x1, ReqStart lenient_req (x ++ y) (m, t, v) x1) /\
  (forall y m' t v x1, ReqStart lenient_req (x ++ y) (m', t, v) x1 -> m' = m).

(** What the server knows of the method when it refuses: the request-line,
    if that could be read; if not, it has no reason to frame its response
    for a HEAD or a CONNECT, but it may frame it for the method that is
    fixed by what has come (HF-O51, O51e: before, such a response could
    only be framed for another method, even when the octets in were
    "HEAD " and part of a long target). *)
Definition AnswersFor (x m : bytes) : Prop :=
  (forall m' t v x1, ReqStart lenient_req x (m', t, v) x1 -> m = m') /\
  ((forall m' t v x1, ~ ReqStart lenient_req x (m', t, v) x1) -> (m <> s_HEAD /\ m <> s_CONNECT) \/ (blank x = false /\ MethodFixed x m)).

(** §9.6: "A server that ... intends to close": it SHOULD say so in its
    last response. *)
Definition Told (lv : level) (ws : list response) (n : next) : Prop := obeys lv Should -> n = Stop -> says_close (rsp_fields (last ws none_yet)) = true.

(** HF-III-G: a response group that switches the connection away from
    HTTP/1.1.  Its last response is a 101 or a 2xx to CONNECT
    ([Response.tunnel]).
    - Every response of the group, the 1xx ones and the last, has no
      Content-Length and no Transfer-Encoding: a server MUST NOT send them
      in a 1xx (RFC 9110 §8.6, RFC 9112 §6.1) or in a 2xx to CONNECT
      (RFC 9110 §9.3.6, RFC 9112 §6.1, §6.2).  The client's tunnel framing
      ([Response.RB_tunnel]) is the receiver's side and does not replace
      this.
    - A 101 (RFC 9110 §7.8, §15.2.2): the request is HTTP/1.1 or later (a
      server MUST ignore Upgrade in HTTP/1.0, and sends it no 1xx,
      §15.2); the 101 names the new protocols, each [protocol-name
      ["/" protocol-version]] in the syntax of §7.8 ([ProtoOk]) and each
      one the client offered: the name compared case-insensitively, the
      version exactly ([SameProto]); it sends the "upgrade" connection
      option with Upgrade; and if the request expected 100-continue, a 100
      came first.
    The order of the 101's protocols is free with respect to the client's
    preference (§7.8: "MAY choose to ignore the order of preference"); the
    order of layers it MUST follow is relative to an external layering, so
    it is a condition of the joint execution ([HFSwitch.Layered]), not
    here.  Whether the new protocol can honour the request (§7.8) is the
    application's, and not here. *)
Fixpoint proto_split (x : bytes) : bytes * option bytes :=
  match x with
  | [] => ([], None)
  | b :: r => if Byte.eqb b Byte.x2f then ([], Some r) else let (n, v) := proto_split r in (b :: n, v)
  end.
Definition token_ok (t : bytes) : Prop := t <> [] /\ forallb is_tchar t = true.
Definition ProtoOk (a : bytes) : Prop :=
  token_ok (fst (proto_split a)) /\ match snd (proto_split a) with None => True | Some v => token_ok v end.
Definition SameProto (a b : bytes) : Prop :=
  lower (fst (proto_split a)) = lower (fst (proto_split b)) /\ snd (proto_split a) = snd (proto_split b).
Definition protos (fs : list field) : list bytes := list_elems (field_values s_upgrade fs).

Definition SwitchOk (q : request) (ws : list response) : Prop :=
  (forall r, In r ws -> field_values s_content_length (rsp_fields r) = [] /\ field_values s_transfer_encoding (rsp_fields r) = []) /\
  (rsp_status (last ws none_yet) = 101 ->
     1 <= snd (req_version q) /\
     protos (rsp_fields (last ws none_yet)) <> [] /\
     (forall u, In u (protos (rsp_fields (last ws none_yet))) -> ProtoOk u /\ exists u', In u' (protos (req_fields q)) /\ SameProto u u') /\
     In s_upgrade (conn_options (rsp_fields (last ws none_yet))) /\
     (expects_continue q = true -> exists r0, In r0 ws /\ rsp_status r0 = 100)).

Inductive ServerActs (lim : limits) (lv : level) (e : ending) (x : bytes) : option request -> list response -> bytes -> bool -> next -> Prop :=
| SA_serve q r c ws w d k n : ServerSays lim lv e x (SRead q r c) -> Wrote (req_method q) (offers_upgrade q) ws w d k ->
    n = match k with CTunnel => Switched r | CClose => Stop | CKeep => if c then Stop else Next r end -> Told lv ws n ->
    ServerActs lim lv e x (Some q) ws w d n
| SA_refuse st m r w d k n : ServerSays lim lv e x (SRefuse (Some st)) -> AnswersFor x m -> rsp_status r = st -> Wrote m false [r] w d k ->
    ServerThen lv x (SRefuse (Some st)) n -> (k <> CKeep -> n = Stop) -> Told lv [r] n -> ServerActs lim lv e x None [r] w d n
| SA_silent v : v = SRefuse None \/ v = SEnd -> ServerSays lim lv e x v -> ServerActs lim lv e x None [] [] false Stop
| SA_wait : ServerSays lim lv e x SWait -> ServerActs lim lv e x None [] [] false (Next x).

(** ** The exchange *)
Record Trip (lim : limits) (lv : level) (ro : rrole) (q : request) (u y : bytes) (es : ending) (xq : bytes) (got : option request) (ws : list response) (w : bytes) (d : bool)
  (sn : next) (z : bytes) (ec : ending) (xs : bytes) (seen : list (nat * response)) (left : list request * cnext) : Prop := {
  t_sent : exists c, ReqOctets strict u q c;
  t_up : exists b, u ++ y = xq ++ b;
  t_acts : ServerActs lim lv es xq got ws w d sn;
  t_down : exists b, w ++ z = xs ++ b;
  t_over : ws = [] \/ sn = Stop -> z = [];   (* nothing before its answer to this request, nothing once it has closed *)
  t_reads : Answers ro ec 0 [q] xs seen left
}.

(** The exchange is over: the client has read a final response to [q].
    A [Trip] that is not completed is a prefix; where it cannot go on
    ([HFAssoc.Halted]) the client waits, or what it has is incomplete. *)
Definition Completed (left : list request * cnext) : Prop := fst left = [].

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
Theorem trip_request lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = u ++ b -> ServerSays lim lv es xq (SRead q' r c) -> r = b /\ req_sim q q'.
Proof.
  intros [(c0 & [_ T]) _ _ _ _ _] -> H. inversion H as [? ? ? R| | | |]; subst. destruct (req_one_cut _ _ _ _ _ _ _ _ _ (T b) R). auto.
Qed.

(** It has not: then it reads no request, and does not take the part it
    has for one. *)
Theorem trip_cut_request lim lv ro q u y es xq got ws w d sn z ec xs seen left b :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> u = xq ++ b -> b <> [] -> got = None /\ forall q' r c, ~ ServerSays lim lv es xq (SRead q' r c).
Proof.
  intros [(c0 & T) _ A _ _ _] -> N. assert (K : forall q' r c, ~ ServerSays lim lv es xq (SRead q' r c)).
  { intros q' r c H. destruct (server_reads _ _ _ _ _ _ _ H) as (v & -> & V). rewrite <- app_assoc in T.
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

(** What ends with the connection would go on, had more come. *)
Lemma byclose_more rp m x r y : ByClose rp m x r -> exists r', ByClose rp m (x ++ y) r'.
Proof.
  intros (minor & st & rs & fs & h & H & E & N & F & T & B & D). exists (mkResponse (1, minor) st rs fs (rsp_body r ++ y) []).
  exists minor, st, rs, fs, h. cbn [rsp_body]. split.
  { destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc. apply G. } split; [rewrite E, <- app_assoc; reflexivity|]. auto 10.
Qed.

Lemma says_close_sim fs fs' : fs_sim fs fs' -> says_close fs = says_close fs'.
Proof.
  intros V. assert (N : ~ In SP s_close) by (intros H; repeat (destruct H as [H|H]; [discriminate H|]); destruct H). unfold says_close.
  destruct (existsb (bytes_eqb s_close) (conn_options fs)) eqn:E1, (existsb (bytes_eqb s_close) (conn_options fs')) eqn:E2; try reflexivity; exfalso.
  - apply existsb_exists in E1 as (o & I0 & E). apply bytes_eqb_eq in E as <-. apply (options_sim s_close _ _ N V) in I0.
    assert (X : existsb (bytes_eqb s_close) (conn_options fs') = true) by (apply existsb_exists; exists s_close; split; [exact I0|apply bytes_eqb_eq; reflexivity]). congruence.
  - apply existsb_exists in E2 as (o & I0 & E). apply bytes_eqb_eq in E as <-. apply (options_sim s_close _ _ N (fs_sim_sym _ _ V)) in I0.
    assert (X : existsb (bytes_eqb s_close) (conn_options fs) = true) by (apply existsb_exists; exists s_close; split; [exact I0|apply bytes_eqb_eq; reflexivity]). congruence.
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
  (fst n = [] -> length seen = length ws /\ d = false /\ forall x', snd n = CNext x' \/ snd n = CSwitched x' -> z = x' ++ b).
Proof.
  intros W. revert z xs b seen n. induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W IH]; intros z xs b seen n E D A.
  - inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C T]; subst.
    + cbn. split; [constructor|]. split; [lia|discriminate].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (final_interim q r I0 J) in F. discriminate F.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (final_interim q r I0 J) in F. discriminate F.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). destruct (no_owner _ _ _ _ _ _ A') as [-> ->]. cbn. split; [constructor; [exact V|constructor]|]. split; [lia|]. intros _.
      split; [reflexivity|]. split; [reflexivity|]. intros x' [X|X]; [injection X as <-; exact Z|discriminate X].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). cbn. split; [constructor; [exact V|constructor]|]. split; [lia|]. intros _.
      split; [reflexivity|]. split; [reflexivity|]. intros x' [X|X]; cbn [snd] in X; subst n'; inversion T; subst; first [congruence|contradiction|reflexivity].
  - assert (K : forall r' x1 c', ~ ClientSays ro e (req_method q) xs (CRead r' x1 c')).
    { intros r' x1 c' R. destruct (D eq_refl) as [-> N]. apply (client_keeps _ _ EOpen _ _ _ _ _ b) in R; [|exact N]. rewrite <- E, app_nil_r in R. inversion R as [? ? ? R'| | | | |]; subst.
      exact (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ C) R'). }
    inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst; try (destruct (K _ _ _ R)).
    cbn. split; [constructor|]. split; [lia|discriminate].
  - rewrite <- app_assoc in E.
    inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F C'|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst.
    + cbn. split; [constructor|]. split; [lia|discriminate].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & _). destruct (IH _ _ _ _ _ Z D A') as (G1 & G2 & G3). cbn [length firstn map snd].
      split; [constructor; [exact V|exact G1]|]. split; [lia|]. intros X. destruct (G3 X) as (G4 & G5). split; [lia|exact G5].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))) in C'. congruence.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in F. discriminate F.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in F. discriminate F.
Qed.

(** All of it has arrived: the client can read every response, and stands
    where they end. *)
Definition after (z : bytes) (c : conn) : cnext := match c with CKeep => CNext z | CClose => CStop | CTunnel => CSwitched z end.
Theorem wrote_all ro e k q ws w d c z : Wrote (req_method q) (offers_upgrade q) ws w d c -> (d = true -> z = [] /\ e = EFin) ->
  Answers ro e k [q] (w ++ z) (map (pair k) ws) ([], after z c).
Proof.
  intros W D. induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W IH]; cbn [map].
  - pose proof (CS_read ro e _ _ _ _ _ (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U (finished e)) z)) as R.
    pose proof (final_interim q r I0 J) as F. destruct c; [eapply A_final; [exact R|exact F|apply A_here]|eapply A_last; [exact R|exact F|discriminate|constructor]..].
  - destruct (D eq_refl) as [-> ->]. rewrite app_nil_r. destruct (byclose_final _ _ _ C) as [I1 N].
    eapply A_last; [apply CS_read, rsp_octets_or_close; right; split; [exact (byclose_mono _ _ _ C)|split; reflexivity]| |discriminate|constructor].
    apply final_interim; [exact I1|contradiction].
  - rewrite <- app_assoc. eapply A_interim; [apply CS_read; exact (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U (finished e)) (w ++ z))|exact (interim_not_final q r I0)|exact NC|exact (IH D)].
Qed.

(** *** Every response has its sender

    [SentAs r r']: the client reads [r'] where the server sent [r]: the
    same version, status, reason and fields, up to runs of spaces.  The
    content is that of [r], or its beginning, and the latter only
    where the client cannot tell: the content ends with the connection, which was cut
    ([cut_by_close]), or the request was a HEAD and the server did not get
    to see that. *)
Definition SentAs (r r' : response) : Prop :=
  rsp_version r = rsp_version r' /\ rsp_status r = rsp_status r' /\ rsp_reason r = rsp_reason r' /\ fs_sim (rsp_fields r) (rsp_fields r') /\
  exists b, rsp_body r = rsp_body r' ++ b.
Lemma sim_sent r r' : rsp_sim r r' -> SentAs r r'.
Proof. intros (A & B & C & D & E & _). do 4 (split; [assumption|]). exists []. rewrite app_nil_r. exact E. Qed.
Lemma is_final_sent q r r' : SentAs r r' -> is_final q r = is_final q r'.
Proof. intros (_ & E & _). unfold is_final. rewrite E. reflexivity. Qed.

(** The permission to use the connection again is the same at both ends. *)
Lemma may_keep_sent m r r' : SentAs r r' -> MayKeep m r <-> MayKeep m r'.
Proof.
  intros (E1 & E2 & _ & V & _). unfold MayKeep, Suspect. rewrite E1, E2.
  assert (P : persistent (snd (rsp_version r')) (rsp_fields r) = persistent (snd (rsp_version r')) (rsp_fields r')).
  { unfold persistent. pose proof (says_close_sim _ _ V) as C. unfold says_close in C. rewrite C. f_equal. f_equal.
    assert (N : ~ In SP s_keep_alive) by (intros H; repeat (destruct H as [H|H]; [discriminate H|]); destruct H).
    apply eq_true_iff_eq. rewrite !existsb_exists. split; intros (o & I0 & E); apply bytes_eqb_eq in E as <-; exists s_keep_alive; (split; [|apply bytes_eqb_eq; reflexivity]).
    - exact (options_sim s_keep_alive _ _ N V I0).
    - exact (options_sim s_keep_alive _ _ N (fs_sim_sym _ _ V) I0). }
  rewrite P, (none_sim s_transfer_encoding _ _ V), (none_sim s_content_length _ _ V). reflexivity.
Qed.

(** The header section is read before the method matters. *)
Lemma same_head rp x1 b1 x2 b2 v1 st1 rs1 fs1 y1 v2 st2 rs2 fs2 y2 : rprofile_le rp rlenient -> RHead rp x1 v1 st1 rs1 fs1 y1 -> RHead rlenient x2 v2 st2 rs2 fs2 y2 ->
  x1 ++ b1 = x2 ++ b2 -> v1 = v2 /\ st1 = st2 /\ rs1 = rs2 /\ fs_sim fs1 fs2 /\ y1 ++ b1 = y2 ++ b2.
Proof.
  intros L H1 H2 E. apply (RHead_mono _ _ L) in H1. destruct (rhead_cut _ _ _ _ _ _ _ H1) as (u1 & -> & _ & G1). destruct (rhead_cut _ _ _ _ _ _ _ H2) as (u2 & -> & _ & G2).
  rewrite <- !app_assoc in E. pose proof (G1 (y1 ++ b1)) as K1. pose proof (G2 (y2 ++ b2)) as K2. rewrite <- E in K2.
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ K1 (S (length (u1 ++ y1 ++ b1)))) as (f1 & E1 & V1); [lia|].
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ K2 (S (length (u1 ++ y1 ++ b1)))) as (f2 & E2 & V2); [lia|].
  rewrite E1 in E2. injection E2 as <- <- <- <- <-. repeat (split; [reflexivity|]). split; [exact (fs_sim_trans _ _ _ V1 (fs_sim_sym _ _ V2))|reflexivity].
Qed.

(** Where the content ends with the connection. *)
Lemma cut_read ro e m xs b r r' x' c : ByClose rstrict m (xs ++ b) r -> ClientSays ro e m xs (CRead r' x' c) -> SentAs r r' /\ x' = [] /\ c = CClose.
Proof.
  intros B H. destruct (client_reads _ _ _ _ _ _ _ H) as [(u & -> & W)|(_ & B' & -> & ->)].
  - destruct (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ B) (eq_ind _ (fun z => Resp rlenient false m z _ _ _) (proj2 (W false) (x' ++ b)) _ (app_assoc _ _ _))).
  - split; [|auto]. destruct B as (mi & st & rs & fs & h & Hh & _ & _ & E & _). destruct B' as (mi' & st' & rs' & fs' & h' & Hh' & _ & _ & E' & _).
    destruct (same_head rstrict _ [] _ b _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) Hh Hh' (app_nil_r _)) as (V1 & V2 & V3 & V4 & V5). rewrite app_nil_r in V5.
    injection V1 as ->. subst st' rs'. rewrite E, E'. unfold SentAs. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body]. repeat (split; [auto|]). exists b. exact V5.
Qed.

(** What the client has read for one request are the first of the responses
    that were written for it, however the connection ended; and once it
    has a final one, it has all of them. *)
Theorem answers_sent ro e k q ws w d c z xs b seen n : Wrote (req_method q) (offers_upgrade q) ws w d c -> w ++ z = xs ++ b -> (d = true -> z = []) ->
  Answers ro e k [q] xs seen n ->
  Forall2 SentAs (firstn (length seen) ws) (map snd seen) /\ length seen <= length ws /\ (fst n = [] -> length seen = length ws).
Proof.
  intros W E D A.
  assert (G : d = false \/ e <> EFin \/ (d = true /\ e = EFin)) by (destruct d; [destruct e; auto; right; left; discriminate|auto]).
  assert (K : (d = true -> z = [] /\ e <> EFin) -> Forall2 SentAs (firstn (length seen) ws) (map snd seen) /\ length seen <= length ws /\ (fst n = [] -> length seen = length ws)).
  { intros D'. destruct (answers_wrote _ _ _ _ _ _ _ _ _ _ _ _ _ W E D' A) as (G1 & G2 & G3). split; [|split; [exact G2|intros X; exact (proj1 (G3 X))]].
    clear - G1. induction G1; constructor; auto using sim_sent. }
  destruct G as [->|[N|[-> ->]]]; [apply K; discriminate|apply K; auto|]. clear K. rewrite (D eq_refl), app_nil_r in E. clear D.
  remember true as d0 eqn:Ed. revert xs b seen n E A.
  induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W IH]; intros xs b seen n E A; [discriminate Ed|..].
  - destruct (byclose_final _ _ _ C) as [I1 N]. pose proof (final_interim q r I1 (fun X => False_ind _ (N X))) as FR. rewrite E in C.
    inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst.
    + cbn. split; [constructor|]. split; [lia|discriminate].
    + destruct (cut_read _ _ _ _ _ _ _ _ _ C R) as (V & _). rewrite <- (is_final_sent q _ _ V) in F. congruence.
    + destruct (cut_read _ _ _ _ _ _ _ _ _ C R) as (V & _). rewrite <- (is_final_sent q _ _ V) in F. congruence.
    + destruct (cut_read _ _ _ _ _ _ _ _ _ C R) as (_ & _ & X). discriminate X.
    + destruct (cut_read _ _ _ _ _ _ _ _ _ C R) as (V & _). cbn. split; [constructor; [exact V|constructor]|]. auto.
  - inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F C'|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst.
    + cbn. split; [constructor|]. split; [lia|discriminate].
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & _). destruct (IH eq_refl _ _ _ _ Z A') as (G1 & G2 & G3). cbn [length firstn map snd].
      split; [constructor; [exact (sim_sent _ _ V)|exact G1]|]. split; [lia|]. intros X. rewrite (G3 X). reflexivity.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))) in C'. congruence.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in F. discriminate F.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in F. discriminate F.
Qed.

(** *** The refusal *)
Lemma refused_status lim lv e x st : ServerSays lim lv e x (SRefuse (Some st)) -> In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505].
Proof.
  intros H. inversion H as [|st' [A _]| |a' _ _ _ B _|]; subst; [cbn [Spec.Allowed] in A; cbn [In]; clear - A; intuition (subst; auto 12)|].
  destruct B as [B|[B|B]]; [discriminate B|injection B as ->; cbn [In]; auto 6..].
Qed.
Lemma refused_framing m st : In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505] -> tunnel m st = false /\ no_body m st = bytes_eqb m s_HEAD.
Proof. intros H. unfold tunnel, no_body. cbn [In] in H. repeat (destruct H as [<-|H]; [cbn; rewrite ?andb_false_r, ?orb_false_r; auto|]). destruct H. Qed.

(** Two methods under which such a response has the same framing. *)
Lemma rbody_method p eof m m' st minor fs x b tr x' c : tunnel m st = tunnel m' st -> no_body m st = no_body m' st -> RBody p eof m st minor fs x b tr x' c -> RBody p eof m' st minor fs x b tr x' c.
Proof. intros T N H. destruct H; try rewrite T in *; try rewrite N in *; [apply RB_tunnel|apply RB_nobody|apply RB_te_close|apply RB_eof|apply RB_framed]; assumption. Qed.
Lemma wrote_method m m' up up' r w d k : tunnel m (rsp_status r) = tunnel m' (rsp_status r) -> no_body m (rsp_status r) = no_body m' (rsp_status r) -> rsp_status r <> 101 ->
  Wrote m up [r] w d k -> Wrote m' up' [r] w d k.
Proof.
  intros T N J W. inversion W as [? ? ? U I0 _|? ? C|? ? ? ? ? ? ? _ _ _ W']; subst; [| |inversion W'].
  - apply W_final; [|exact I0|contradiction]. intros e. destruct (U e) as [U1 U2]. split; [exact U1|]. intros z. specialize (U2 z). cbv beta in *.
    inversion U2 as [? maj minor st rs fs x1 b tr ? c0 ? H M B K]; subst. cbn [rsp_status] in T, N. exact (Rs_intro _ _ _ _ 1 minor st rs fs x1 b tr z c0 k H eq_refl (rbody_method _ _ _ _ _ _ _ _ _ _ _ _ T N B) K).
  - apply W_close. destruct C as (mi & st & rs & fs & h & H & E & Nh & Er & T1 & B1 & D). exists mi, st, rs, fs, h. rewrite Er in T, N. cbn [rsp_status] in T, N. rewrite <- T, <- N. auto 10.
Qed.

Lemma reqstart_more p x rl x1 y : ReqStart p x rl x1 -> ReqStart p (x ++ y) rl (x1 ++ y).
Proof.
  induction 1 as [x x1 rl x' K E _ IH|x c x1 rl E L]; destruct (pline_cut _ _ _ _ _ E) as (u & -> & _ & H).
  - apply (RS_skip p _ (x1 ++ y)); [exact K|rewrite <- app_assoc; apply H|exact IH].
  - apply (RS_line p _ c); [rewrite <- app_assoc; apply H|exact L].
Qed.
Lemma reqstart_one p x m t v x1 m' t' v' x1' : ReqStart p x (m, t, v) x1 -> ReqStart p x (m', t', v') x1' -> m = m'.
Proof.
  intros R R'. destruct (head_pre_complete _ _ _ _ R (S (length x)) ltac:(lia)) as (f & E & _). destruct (head_pre_complete _ _ _ _ R' (S (length x)) ltac:(lia)) as (f' & E' & _). congruence.
Qed.

(** The method is that of the request, as far as the server can know. *)
Lemma refused_method u q c y xq b m : ReqOctets strict u q c -> u ++ y = xq ++ b -> AnswersFor xq m -> m = req_method q \/ (m <> s_HEAD /\ m <> s_CONNECT).
Proof.
  intros U E [K1 K2]. pose proof (proj2 (octets_strict lenient_req _ _ _ U) y) as R. cbv beta in R. inversion R as [? m0 t maj minor fs x1 b0 tr ? forced ? H _ _ _ _ _ _]; subst. cbn [req_method].
  destruct (Head_start _ _ _ _ _ H) as (x2 & S0). rewrite E in S0. destruct (bytes_eqb m m0) eqn:Em; [left; apply bytes_eqb_eq; exact Em|].
  assert (N : forall m' t' v' x3, ~ ReqStart lenient_req xq (m', t', v') x3).
  { intros m' t' v' x3 S1. pose proof (reqstart_one _ _ _ _ _ _ _ _ _ _ (reqstart_more _ _ _ _ b S1) S0) as X.
    rewrite (K1 _ _ _ _ S1), X in Em. rewrite (proj2 (bytes_eqb_eq m0 m0) eq_refl) in Em. discriminate Em. }
  destruct (K2 N) as [X|(_ & _ & F)]; [right; exact X|].
  rewrite (F _ _ _ _ _ S0) in Em. rewrite (proj2 (bytes_eqb_eq m m) eq_refl) in Em. discriminate Em.
Qed.

(** A HEAD that the server did not see: the client takes the header
    section and nothing else. *)
Lemma head_unseen ro e k q r m up w d c z xs b seen n : Wrote m up [r] w d c -> tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = false ->
  req_method q = s_HEAD -> tunnel s_HEAD (rsp_status r) = false -> interim (rsp_status r) = false ->
  w ++ z = xs ++ b -> Answers ro e k [q] xs seen n ->
  Forall2 SentAs (firstn (length seen) [r]) (map snd seen) /\ length seen <= 1 /\ (fst n = [] -> length seen = 1).
Proof.
  intros W T N M TH I0 E A.
  assert (HD : exists minor rs fs y1, RHead rstrict w (1, minor) (rsp_status r) rs fs y1 /\ rsp_version r = (1, minor) /\ rsp_reason r = rs /\ rsp_fields r = fs).
  { inversion W as [? ? ? U _ _|? ? C|? ? ? ? ? ? ? _ _ _ W']; subst; [| |inversion W'].
    - pose proof (proj2 (U false) []) as R. cbv beta in R. rewrite app_nil_r in R. inversion R as [? maj minor st rs fs x1 b0 tr ? c0 ? H M0 _ _]; subst. exists minor, rs, fs, x1. cbn [rsp_status rsp_version rsp_reason rsp_fields]. split; [exact H|auto].
    - destruct C as (mi & st & rs & fs & h & H & _ & _ & Er & _). exists mi, rs, fs, (rsp_body r). rewrite Er. cbn [rsp_status rsp_version rsp_reason rsp_fields]. split; [rewrite Er in H; exact H|auto]. }
  destruct HD as (minor & rs & fs & y1 & H & E1 & E2 & E3).
  assert (V : forall r' x1 c', ClientSays ro e (req_method q) xs (CRead r' x1 c') -> SentAs r r').
  { intros r' x1 c' R. rewrite M in R. inversion R as [? ? ? R'| | | | |]; subst. inversion R' as [? maj minor' st' rs' fs' x2 b0 tr ? c0 ? H' M0 B _]; subst.
    destruct (same_head rstrict _ z _ b _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) H H' E) as (V1 & V2 & V3 & V4 & _). injection V1 as <-. subst st'.
    assert (Eb : b0 = []) by (inversion B; subst; try reflexivity; match goal with X : no_body s_HEAD _ = false |- _ => discriminate X end). subst b0.
    unfold SentAs. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body]. repeat (split; [auto|]). exists (rsp_body r). reflexivity. }
  assert (FR : is_final q r = true). { apply final_interim; [exact I0|]. intros X. exfalso. rewrite X in TH. discriminate TH. }
  inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T']; subst.
  - cbn. split; [constructor|]. split; [lia|discriminate].
  - rewrite <- (is_final_sent q _ _ (V _ _ _ R)) in F. congruence.
  - rewrite <- (is_final_sent q _ _ (V _ _ _ R)) in F. congruence.
  - destruct (no_owner _ _ _ _ _ _ A') as [-> ->]. cbn. split; [constructor; [exact (V _ _ _ R)|constructor]|]. auto.
  - cbn. split; [constructor; [exact (V _ _ _ R)|constructor]|]. auto.
Qed.

Lemma answers_nil ro e k os l n : Answers ro e k os [] l n -> l = [] /\ n = (os, CNext []).
Proof.
  assert (K : forall m r x1 c, ~ ClientSays ro e m [] (CRead r x1 c)) by (intros m r x1 c H; inversion H as [? ? ? R| | | | |]; subst; exact (resp_nonempty _ _ _ _ _ _ R)).
  intros H. inversion H; subst; auto; match goal with X : ClientSays _ _ _ [] (CRead _ _ _) |- _ => destruct (K _ _ _ _ X) end.
Qed.

Lemma wrote_close m up ws w k : Wrote m up ws w true k -> k = CClose.
Proof. intros W. remember true as d eqn:E. induction W; [discriminate E|reflexivity|auto]. Qed.
Lemma wrote_some m up ws w d k : Wrote m up ws w d k -> ws <> [].
Proof. destruct 1; discriminate. Qed.

(** *** The exchange, as the client sees it

    In each of the four courses the server can take, the responses the
    client reads for its request are the first of those the server sent
    for it; when the server waits or closes in silence, there is none. *)
Theorem trip_source lim lv ro q u y es xq got ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left ->
  Forall2 SentAs (firstn (length seen) ws) (map snd seen) /\ length seen <= length ws /\ (Completed left -> length seen = length ws /\ ws <> []).
Proof.
  intros [(c0 & U) (b0 & Up) A (b & Dn) Ov R].
  assert (NIL : ws = [] -> w = [] -> Forall2 SentAs (firstn (length seen) ws) (map snd seen) /\ length seen <= length ws /\ (Completed left -> length seen = length ws /\ ws <> [])).
  { intros -> ->. rewrite (Ov (or_introl eq_refl)) in Dn. symmetry in Dn. apply app_eq_nil in Dn as [-> _]. destruct (answers_nil _ _ _ _ _ _ R) as [-> ->]. cbn. split; [constructor|]. split; [lia|discriminate]. }
  inversion A as [q' r c ws' w' d' k n H W Hn _|st m r w' d' k n H M St W Tn Kn _| |]; subst; auto.
  - assert (X : req_sim q q').
    { destruct (server_reads _ _ _ _ _ _ _ H) as (v & -> & V). rewrite <- app_assoc in Up. pose proof (proj2 (octets_strict lenient_req _ _ _ U) y) as R1. pose proof (proj2 V (r ++ b0)) as R2. cbv beta in R1, R2.
      rewrite Up in R1. exact (proj2 (req_one_cut _ _ _ _ _ _ _ _ _ R1 R2)). }
    pose proof W as W'. rewrite <- (offers_sim _ _ X), <- (proj1 X) in W'. assert (Dz : d = true -> z = []) by (intros ->; apply Ov; right; rewrite (wrote_close _ _ _ _ _ W); reflexivity).
    destruct (answers_sent _ _ _ _ _ _ _ _ _ _ _ _ _ W' Dn Dz R) as (G1 & G2 & G3).
    split; [exact G1|]. split; [exact G2|]. intros F. split; [exact (G3 F)|exact (wrote_some _ _ _ _ _ _ W)].
  - pose proof (refused_status _ _ _ _ _ H) as St. destruct (refused_framing m _ St) as [T1 N1]. destruct (refused_framing (req_method q) _ St) as [T2 N2].
    assert (J : rsp_status r <> 101) by (intros E; rewrite E in St; cbn [In] in St; repeat (destruct St as [St|St]; [discriminate St|]); exact St).
    assert (I0 : interim (rsp_status r) = false) by (inversion W as [? ? ? _ I0 _|? ? C|? ? ? ? ? ? ? _ _ _ W']; subst; [exact I0|exact (proj1 (byclose_final _ _ _ C))|inversion W']).
    assert (S0 : no_body m (rsp_status r) = no_body (req_method q) (rsp_status r) -> Forall2 SentAs (firstn (length seen) [r]) (map snd seen) /\ length seen <= length [r] /\ (Completed left -> length seen = length [r] /\ [r] <> [])).
    { intros N. pose proof (wrote_method m (req_method q) false (offers_upgrade q) r w d k ltac:(congruence) N J W) as W'. assert (Dz : d = true -> z = []) by (intros ->; apply Ov; right; apply Kn; rewrite (wrote_close _ _ _ _ _ W); discriminate).
      destruct (answers_sent _ _ _ _ _ _ _ _ _ _ _ _ _ W' Dn Dz R) as (G1 & G2 & G3).
      split; [exact G1|]. split; [exact G2|]. intros F. split; [exact (G3 F)|discriminate]. }
    destruct (refused_method _ _ _ _ _ _ _ U Up M) as [->|[NH _]]; [apply S0; reflexivity|].
    assert (Hm : bytes_eqb m s_HEAD = false) by (destruct (bytes_eqb m s_HEAD) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]).
    destruct (bytes_eqb (req_method q) s_HEAD) eqn:HQ; [|apply S0; congruence]. apply bytes_eqb_eq in HQ.
    destruct (head_unseen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W T1 ltac:(congruence) HQ ltac:(rewrite <- HQ; exact T2) I0 Dn R) as (G1 & G2 & G3).
    split; [exact G1|]. split; [exact G2|]. intros F. split; [exact (G3 F)|discriminate].
Qed.

(** Each response the client has read was sent, for this request. *)
Corollary seen_was_sent lim lv ro q u y es xq got ws w d sn z ec xs seen left i r' :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> In (i, r') seen -> exists r, In r ws /\ SentAs r r'.
Proof.
  intros T I0. destruct (trip_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (G & _). apply (in_map snd) in I0. cbn [snd] in I0.
  assert (P : exists r, In r (firstn (length seen) ws) /\ SentAs r r').
  { induction G as [|a a' l l' H G IH]; [destruct I0|]. destruct I0 as [<-|I0]; [exists a; split; [left; reflexivity|exact H]|]. destruct (IH I0) as (r & J & K). exists r. split; [right; exact J|exact K]. }
  destruct P as (r & J & K). exists r. split; [|exact K]. rewrite <- (firstn_skipn (length seen) ws). apply in_or_app. left. exact J.
Qed.

(** A request that is served has arrived whole, and as it was sent. *)
Lemma trip_served lim lv ro q u y es xq q' ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen left ->
  req_sim q q' /\ exists r c k, xq = u ++ r /\ ServerSays lim lv es xq (SRead q' r c) /\ Wrote (req_method q') (offers_upgrade q') ws w d k /\
    sn = match k with CTunnel => Switched r | CClose => Stop | CKeep => if c then Stop else Next r end.
Proof.
  intros [(c0 & U) (b0 & Up) A _ _ _]. inversion A as [? r c ? ? ? k ? H W Hn _| | |]; subst.
  destruct (server_reads _ _ _ _ _ _ _ H) as (v & -> & V). rewrite <- app_assoc in Up. pose proof (proj2 (octets_strict lenient_req _ _ _ U) y) as R1. pose proof (proj2 V (r ++ b0)) as R2. cbv beta in R1, R2.
  rewrite Up in R1. destruct (req_one_cut _ _ _ _ _ _ _ _ _ R1 R2) as [Y X]. split; [exact X|]. exists r, c, k. rewrite Y in Up. apply app_inv_tail in Up as ->. auto.
Qed.

(** With the content told apart from its end, up to runs of spaces and no
    more. *)
Theorem trip_response lim lv ro q u y es xq q' ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen left -> (d = true -> ec <> EFin) ->
  req_sim q q' /\ Forall2 rsp_sim (firstn (length seen) ws) (map snd seen) /\ (Completed left -> length seen = length ws).
Proof.
  intros T D. destruct (trip_served _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (X & r & c & k & _ & _ & W & Hn). split; [exact X|].
  destruct T as [_ _ _ (b' & Dn) Ov A]. rewrite <- (offers_sim _ _ X), <- (proj1 X) in W.
  assert (Dz : d = true -> z = [] /\ ec <> EFin). { intros E. split; [|exact (D E)]. apply Ov. right. subst d. rewrite (wrote_close _ _ _ _ _ W) in Hn. exact Hn. }
  destruct (answers_wrote _ _ _ _ _ _ _ _ _ _ _ _ _ W Dn Dz A) as (G1 & _ & G2). split; [exact G1|]. intros F. exact (proj1 (G2 F)).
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

(** *** The exchange that is completed *)
Lemma answers_completed ro e k q x l n : Answers ro e k [q] x l n -> fst n = [] ->
  exists l0 f, map snd l = l0 ++ [f] /\ is_final q f = true /\ Forall (fun r => is_final q r = false) l0 /\ (forall x', snd n = CNext x' -> MayKeep (req_method q) f).
Proof.
  intros A. remember [q] as os eqn:O. induction A as [k os x|k q0 os x r x1 c l n R F _ _ IH|k q0 os x r x1 c R F _|k q0 os x r x1 l n R F A' _|k q0 os x r x1 c n R F C T]; intros N.
  - subst os. discriminate N.
  - destruct (IH O N) as (l0 & f & E & Ff & L & K). injection O as -> ->. exists (r :: l0), f. cbn [map snd]. rewrite E. auto.
  - discriminate N.
  - injection O as -> ->. destruct (no_owner _ _ _ _ _ _ A') as [-> ->]. exists [], r. do 2 (split; [auto|]). split; [constructor|]. intros _ _. inversion R as [? ? ? R'| | | | |]; subst. exact (kept_may _ _ _ _ _ R').
  - injection O as -> ->. exists [], r. do 2 (split; [auto|]). split; [constructor|]. intros x' E. cbn [snd] in E. subst n. inversion T; subst; congruence.
Qed.

Lemma wrote_last m up ws w d k : Wrote m up ws w d k -> exists l0 f, ws = l0 ++ [f] /\ last ws none_yet = f /\ (k = CKeep -> MayKeep m f).
Proof.
  induction 1 as [r u k U _ _|r u _|r u k0 ws w d k _ _ _ W (l0 & f & E & L & K)].
  - exists [], r. do 2 (split; [reflexivity|]). intros ->. exact (kept_may _ _ _ _ _ (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) []))).
  - exists [], r. do 2 (split; [reflexivity|]). discriminate.
  - exists (r :: l0), f. rewrite E. split; [reflexivity|]. split; [|exact K]. change (r :: l0 ++ [f]) with ((r :: l0) ++ [f]). apply last_last.
Qed.

(** The client has read all the server sent for this request, and the
    last of it, and only that, is a final response. *)
Theorem completed_source lim lv ro q u y es xq got ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> Completed left ->
  exists ls f js f', ws = ls ++ [f] /\ map snd seen = js ++ [f'] /\ Forall2 SentAs ls js /\ SentAs f f' /\ is_final q f' = true /\ Forall (fun r => is_final q r = false) js.
Proof.
  intros T C. destruct (trip_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (G & _ & L). destruct (L C) as [L1 L2]. rewrite L1, firstn_all in G.
  destruct (answers_completed _ _ _ _ _ _ _ (t_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) C) as (l0 & f' & E & F & N & _).
  rewrite E in G. apply Forall2_app_inv_r in G as (ls & lf & G1 & G2 & ->). inversion G2 as [|f ? lf' ? S1 S2]; subst. inversion S2; subst. exists ls, f, l0, f'. auto 8.
Qed.

(** A server that waits, or closes in silence, has not completed it. *)
Corollary not_answered lim lv ro q u y es xq got w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq got [] w d sn z ec xs seen left -> seen = [] /\ ~ Completed left.
Proof.
  intros T. destruct (trip_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (_ & L & C). split; [destruct seen; [reflexivity|cbn in L; lia]|]. intros X. exact (proj2 (C X) eq_refl).
Qed.

(** ** After the exchange (§9.3, §9.6)

    Three things are kept apart at each end.  Whether the connection may
    be used again: [MayKeep], for the server also what the request asks.
    Whether the end must close it: when that fails, or when either side
    said "close".  And whether it does close, which it always may: [sn] for
    the server, [client_after] for the client, from the responses that
    the client itself has read. *)

(** §9.6: a client that sent "close" "MUST NOT send any further requests"
    and closes after the final response to that request. *)
Definition client_after (q : request) (left : list request * cnext) : cnext :=
  match left with
  | ([], CNext x) => if says_close (req_fields q) then CStop else CNext x
  | (_, n) => n
  end.
Lemma client_after_next q left x : client_after q left = CNext x -> snd left = CNext x.
Proof. destruct left as [[|? ?] n]; cbn; [|auto]. destruct n; auto. destruct (says_close (req_fields q)); [discriminate|auto]. Qed.

Lemma persistent_close minor fs : persistent minor fs = true -> says_close fs = false.
Proof. unfold persistent. intros H. apply andb_true_iff in H as [H _]. apply negb_true_iff in H. exact H. Qed.
Lemma read_close lim lv e x q r : ServerSays lim lv e x (SRead q r false) -> says_close (req_fields q) = false.
Proof. intros H. inversion H as [? ? ? R| | | |]; subst. inversion R as [? m t maj minor fs x1 b tr ? forced ? _ _ _ _ _ _ P]; subst. exact (persistent_close _ _ (proj2 (P eq_refl))). Qed.
Lemma wrote_says_close m up ws w d k r : Wrote m up ws w d k -> In r ws -> says_close (rsp_fields r) = true -> k <> CKeep.
Proof.
  induction 1 as [r0 u k U _ _|r0 u _|r0 u k0 ws w d k _ _ NC _ IH]; intros I0 C.
  - destruct I0 as [->|[]]. intros ->. pose proof (kept_may _ _ _ _ _ (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) []))) as K. apply may_keep_close in K. congruence.
  - discriminate.
  - destruct I0 as [->|I0]; [congruence|exact (IH I0 C)].
Qed.

(** Both ends go on: then nobody has said "close", in the request or in a
    response the client has read, and each goes on where the other's next
    message begins. *)
Theorem trip_reuse lim lv ro q u y es xq q' ws w d sn z ec xs seen left r x' :
  Trip lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen left -> Completed left -> sn = Next r -> client_after q left = CNext x' ->
  xq = u ++ r /\ (exists b, z = x' ++ b) /\ says_close (req_fields q) = false /\ Forall (fun p => says_close (rsp_fields (snd p)) = false) seen.
Proof.
  intros T C E A. pose proof (client_after_next _ _ _ A) as A'. destruct (trip_served _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (X & r0 & c & k & Ex & H & W & Hn).
  rewrite E in Hn. destruct k; [destruct c; [discriminate Hn|]|discriminate Hn..]. injection Hn as <-. split; [exact Ex|].
  assert (Dd : d = false) by (destruct d; [discriminate (wrote_close _ _ _ _ _ W)|reflexivity]). subst d.
  pose proof T as [_ _ _ (b & Dn) _ R]. pose proof W as W'. rewrite <- (offers_sim _ _ X), <- (proj1 X) in W'.
  destruct (answers_wrote _ _ _ _ _ _ _ _ _ _ _ _ _ W' Dn ltac:(discriminate) R) as (_ & _ & G). destruct (G C) as (_ & _ & G'). split; [exists b; exact (G' _ (or_introl A'))|].
  split; [rewrite (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 X))))); exact (read_close _ _ _ _ _ _ H)|].
  apply Forall_forall. intros [i r'] I0. destruct (seen_was_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T I0) as (s & J & V). cbn [snd].
  rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))). destruct (says_close (rsp_fields s)) eqn:Cs; [|reflexivity]. destruct (wrote_says_close _ _ _ _ _ _ _ W J Cs eq_refl).
Qed.

(** One of them has said "close": neither goes on (§9.6). *)
Theorem trip_must_close lim lv ro q u y es xq q' ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen left -> Completed left ->
  says_close (req_fields q) = true \/ (exists i r, In (i, r) seen /\ says_close (rsp_fields r) = true) ->
  (forall r, sn <> Next r) /\ (forall x, client_after q left <> CNext x).
Proof.
  intros T C D. destruct (trip_served _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (X & r0 & c & k & _ & H & W & Hn). destruct D as [D|(i & r' & I0 & D)].
  - split.
    + intros r E. rewrite E in Hn. destruct k; [destruct c; [discriminate Hn|]|discriminate Hn..]. pose proof (read_close _ _ _ _ _ _ H) as K. rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 X))))) in K. congruence.
    + intros x. destruct left as [os n]. unfold Completed in C. cbn in C. subst os. cbn. rewrite D. destruct n; discriminate.
  - split.
    + intros r E. destruct (seen_was_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T I0) as (s & J & V). rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))) in D.
      pose proof (wrote_says_close _ _ _ _ _ _ _ W J D) as K. rewrite E in Hn. destruct k; [contradiction|discriminate Hn..].
    + intros x E. apply client_after_next in E. apply In_nth_error in I0 as (j & N). exact (proj2 (close_is_last _ _ _ _ _ _ _ _ _ _ (t_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) N D) _ E).
Qed.

(** A server that closes and says so, as it SHOULD, is not sent another
    request: the client has read it.  Without the SHOULD the client may
    go on and find the connection closed. *)
Theorem trip_close_said lim lv ro q u y es xq got ws w d z ec xs seen left :
  Trip lim lv ro q u y es xq got ws w d Stop z ec xs seen left -> obeys lv Should -> Completed left -> forall x, client_after q left <> CNext x.
Proof.
  intros T O C x E. destruct (completed_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T C) as (ls & f & js & f' & E1 & E2 & _ & V & _).
  assert (K : says_close (rsp_fields (last ws none_yet)) = true).
  { pose proof (t_acts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as A. inversion A as [? ? ? ? ? ? ? ? _ _ _ To|? ? ? ? ? ? ? _ _ _ _ _ _ To|? _ _ |]; subst; [exact (To O ltac:(auto))|exact (To O ltac:(auto))|destruct ls; discriminate]. }
  rewrite E1, last_last, (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))) in K. apply client_after_next in E.
  assert (I0 : In f' (map snd seen)) by (rewrite E2; apply in_or_app; right; left; reflexivity). apply in_map_iff in I0 as ([i r'] & Er & I0). cbn [snd] in Er. subst r'.
  apply In_nth_error in I0 as (j & N). exact (proj2 (close_is_last _ _ _ _ _ _ _ _ _ _ (t_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) N K) _ E).
Qed.

(** The two ends judge alike whether it may be used again, and neither
    goes on without the permission. *)
Theorem trip_permission lim lv ro q u y es xq q' ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen left -> Completed left ->
  exists ls f js f', ws = ls ++ [f] /\ map snd seen = js ++ [f'] /\ (MayKeep (req_method q) f <-> MayKeep (req_method q) f') /\
    (forall r, sn = Next r -> MayKeep (req_method q) f) /\ (forall x, client_after q left = CNext x -> MayKeep (req_method q) f').
Proof.
  intros T C. destruct (completed_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T C) as (ls & f & js & f' & E1 & E2 & _ & V & _). exists ls, f, js, f'.
  split; [exact E1|]. split; [exact E2|]. split; [exact (may_keep_sent _ _ _ V)|]. split.
  - intros r E. destruct (trip_served _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (X & r0 & c & k & _ & _ & W & Hn). rewrite E in Hn.
    destruct (wrote_last _ _ _ _ _ _ W) as (l0 & g & E3 & _ & K). rewrite E1 in E3. apply app_inj_tail in E3 as [_ <-]. rewrite (proj1 X). apply K. destruct k; [reflexivity|discriminate Hn..].
  - intros x E. apply client_after_next in E. destruct (answers_completed _ _ _ _ _ _ _ (t_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) C) as (l0 & g & E3 & _ & _ & K).
    rewrite E2 in E3. apply app_inj_tail in E3 as [_ <-]. exact (K _ E).
Qed.

(** ** That there are such exchanges *)

Lemma bare_wrote m up st : In st [400; 501; 505] -> Wrote m up [bare_answer st] (rser (bare_answer st)) false CClose.
Proof.
  intros H. destruct (bare_ok m st H) as [O T]. pose proof (octets_of m _ O) as U. cbn [bare_answer rsp_status rsp_fields] in U. rewrite T in U.
  change (persistent 1 [(s_Content_Length, dec 0); (s_connection, s_close)]) with false in U. cbn iota in U.
  apply W_final; [exact U| |]; cbn [bare_answer rsp_status]; cbn [In] in H; repeat (destruct H as [<-|H]; [reflexivity || discriminate|]); destruct H.
Qed.

Lemma answers_for x : exists m, AnswersFor x m.
Proof.
  destruct (head_pre lenient_req (S (length x)) x) as [[[[m t] v] fs]|] eqn:E.
  - assert (K : forall m' t' v' x1, ReqStart lenient_req x (m', t', v') x1 -> m = m') by (intros m' t' v' x1 R; destruct (head_pre_complete _ _ _ _ R (S (length x)) ltac:(lia)) as (f & E' & _); congruence).
    exists m. split; [exact K|]. intros N. destruct (head_pre_sound _ _ _ _ _ E) as (x1 & R). destruct (N _ _ _ _ R).
  - exists []. split; [|intros _; left; split; discriminate]. intros m' t' v' x1 R. destruct (head_pre_complete _ _ _ _ R (S (length x)) ltac:(lia)) as (f & E' & _). congruence.
Qed.

Lemma says_status p e x a : server_says p e x = SRefuse a -> exists st, a = Some st /\ In st [400; 501; 505].
Proof.
  unfold server_says. destruct (spec p x) as [q r c|st|] eqn:E; intros H; [discriminate| |].
  - injection H as <-. exists st. split; [reflexivity|]. unfold spec in E. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|s| |] eqn:F; try discriminate E. injection E as ->.
    destruct (exec_fuel_err _ _ _ _ F) as [->|[[-> _]|[-> _]]]; cbn; tauto.
  - destruct e; [discriminate|destruct (blank x); [discriminate|]..]; injection H as <-; exists 400; cbn; tauto.
Qed.

(** *** Octets can always be exchanged

    Whatever part of the request arrives and however the connection
    stands, the server has a course that obeys every SHOULD; and whatever
    part of what it writes arrives, the client reads on until it has its
    response or has to stop.  This is about octets only: the answer used
    is an error or 501, which RFC 9110 may well not allow for this
    request.  For that see [Compliant]. *)
Theorem trip_exists lim ro q u y c es xq ec : ReqOctets strict u q c -> (exists b, u ++ y = xq ++ b) ->
  exists got ws w sn, forall xs, (exists b, w = xs ++ b) ->
    exists seen left, Trip lim Should ro q u y es xq got ws w false sn [] ec xs seen left /\ Halted ro ec left.
Proof.
  intros U P. assert (G : exists got ws w sn, ServerActs lim Should es xq got ws w false sn).
  { pose proof (server_says_ok lim lenient_req es xq eq_refl eq_refl) as H. destruct (server_says lenient_req es xq) as [q' r c'|a| |] eqn:E.
    - exists (Some q'), [bare_answer 501], (rser (bare_answer 501)), Stop. eapply SA_serve; [exact H|apply bare_wrote; cbn; tauto|reflexivity|intros _ _; reflexivity].
    - destruct (says_status _ _ _ _ E) as (st & -> & I0). destruct (answers_for xq) as (m & M). exists None, [bare_answer st], (rser (bare_answer st)), Stop.
      eapply SA_refuse; [exact H|exact M|reflexivity|apply bare_wrote; exact I0|apply ST_close|reflexivity|intros _ _; reflexivity].
    - exists None, [], [], (Next xq). apply SA_wait. exact H.
    - exists None, [], [], Stop. apply (SA_silent _ _ _ _ SEnd); [right; reflexivity|exact H]. }
  destruct G as (got & ws & w & sn & A). exists got, ws, w, sn. intros xs D. destruct (answers_go_on ro ec [q] 0 xs) as (seen & left & R & H0).
  exists seen, left. split; [|exact H0]. constructor; [eauto|exact P|exact A|rewrite app_nil_r; exact D|reflexivity|exact R].
Qed.

(** And if all of it arrives the exchange is completed. *)
Theorem trip_full lim ro q u y c es ec : ReqOctets strict u q c ->
  exists got ws w sn left, Trip lim Should ro q u y es (u ++ y) got ws w false sn [] ec w (map (pair 0) ws) left /\ Completed left.
Proof.
  intros U. pose proof (server_says_ok lim lenient_req es (u ++ y) eq_refl eq_refl) as H.
  assert (B : forall st, In st [400; 501; 505] -> Answers ro ec 0 [q] (rser (bare_answer st)) (map (pair 0) [bare_answer st]) ([], CStop)).
  { intros st I0. pose proof (wrote_all ro ec 0 q _ _ false CClose [] (bare_wrote (req_method q) (offers_upgrade q) st I0) ltac:(discriminate)) as A. rewrite app_nil_r in A. exact A. }
  assert (E0 : forall w : bytes, exists b, w ++ [] = w ++ b) by (intros w; exists []; reflexivity).
  destruct (strict_settled _ _ _ _ _ _ _ _ (proj2 U y) H) as [(q' & c' & E & X)|(st & E & _)]; rewrite E in H.
  - exists (Some q'), [bare_answer 501], (rser (bare_answer 501)), Stop, ([], CStop). split; [|reflexivity]. constructor; [eauto|exists []; symmetry; apply app_nil_r| |apply E0|reflexivity|apply B; cbn; tauto].
    eapply SA_serve; [exact H|apply bare_wrote; cbn; tauto|reflexivity|intros _ _; reflexivity].
  - destruct (says_status _ _ _ _ E) as (st' & X & I0). injection X as <-.
    exists None, [bare_answer st], (rser (bare_answer st)), Stop, ([], CStop). split; [|reflexivity]. constructor; [eauto|exists []; symmetry; apply app_nil_r| |apply E0|reflexivity|exact (B st I0)].
    eapply (SA_refuse _ _ _ _ st (req_method q)); [exact H| |reflexivity|apply bare_wrote; exact I0|apply ST_close|reflexivity|intros _ _; reflexivity].
    pose proof (proj2 (octets_strict lenient_req _ _ _ U) y) as R. cbv beta in R. inversion R as [? m0 t maj minor fs x1 b0 tr ? forced ? Hd _ _ _ _ _ _]; subst. cbn [req_method].
    destruct (Head_start _ _ _ _ _ Hd) as (x2 & S0). split; [intros m' t' v' x3 S1; exact (reqstart_one _ _ _ _ _ _ _ _ _ _ S0 S1)|intros N; destruct (N _ _ _ _ S0)].
Qed.

(** Any responses to it, interim ones first, arrive as they were written:
    the exchange is not only possible with an error. *)
Theorem trip_completes lim lv ro q u y c0 es q' c ws w d k n ec z : ReqOctets strict u q c0 -> ServerSays lim lv es (u ++ y) (SRead q' y c) ->
  Wrote (req_method q') (offers_upgrade q') ws w d k -> n = match k with CTunnel => Switched y | CClose => Stop | CKeep => if c then Stop else Next y end ->
  Told lv ws n -> (n = Stop -> z = []) -> (d = true -> ec = EFin) ->
  Trip lim lv ro q u y es (u ++ y) (Some q') ws w d n z ec (w ++ z) (map (pair 0) ws) ([], after z k).
Proof.
  intros U H W Hn To Z D. inversion H as [? ? ? R| | | |]; subst. destruct (req_one_cut _ _ _ _ _ _ _ _ _ (proj2 U y) R) as [_ X].
  constructor; [eauto|exists []; symmetry; apply app_nil_r|eapply SA_serve; eauto|exists []; symmetry; apply app_nil_r| |].
  - intros [E|E]; [destruct (wrote_some _ _ _ _ _ _ W E)|exact (Z E)].
  - refine (wrote_all ro ec 0 q ws w d k z _ _); [rewrite (offers_sim _ _ X), (proj1 X); exact W|]. intros ->. split; [|exact (D eq_refl)]. apply Z. rewrite (wrote_close _ _ _ _ _ W). reflexivity.
Qed.

(** *** Exchanges of HTTP as a whole

    [Trip] looks at octets: the request is any that has a text, the
    responses any that can be framed.  An exchange that conforms to HTTP
    is one whose request is one a client may send ([HFClient.ClientReq]),
    whose final response is one the resource may give
    ([HFExchange.Exchange]), whose responses are ones a server may send
    ([Server.server_ok]), and whose octets are a completed [Trip].  All
    four are the relations of HF-I and HF-II; nothing is defined anew.
    [lv]: the level of the first two; [lb]: that of the connection. *)
Section Compliant.
  Context {St : Type}.
  Variables (A : HFMethod.app St) (L : local) (lv lb : level) (lim : limits).

  Record Compliant (c : client) (ro : rrole) (s : St) (q : request) (u y : bytes) (es : ending) (xq : bytes) (q' : request) (ls : list response) (f : response)
    (w : bytes) (d : bool) (sn : next) (z : bytes) (ec : ending) (xs : bytes) (seen : list (nat * response)) (left : list request * cnext) (s' : St) (r : resp) : Prop := {
    cp_client : ClientReq lv c q;
    cp_app : HFExchange.Exchange A L lv s q' s' r;
    cp_final : Writes r f;
    cp_server : server_ok q' (ls ++ [f]) = true;
    cp_trip : Trip lim lb ro q u y es xq (Some q') (ls ++ [f]) w d sn z ec xs seen left;
    cp_done : Completed left
  }.

  (** What the client then has is the answer the resource gave: its status
      and fields, and its content, or the beginning of it if that ended with a
      connection that was cut. *)
  Theorem compliant_sees c ro s q u y es xq q' ls f w d sn z ec xs seen left s' r :
    Compliant c ro s q u y es xq q' ls f w d sn z ec xs seen left s' r ->
    req_sim q q' /\ exists js f', map snd seen = js ++ [f'] /\ is_final q f' = true /\ Forall (fun i => is_final q i = false) js /\
      rsp_status f' = status r /\ (exists b, rbody r = rsp_body f' ++ b) /\
      (forall n, n <> s_content_length -> n <> s_date -> map sq (field_values n (rsp_fields f')) = map sq (values n r)) /\
      ((d = true -> ec <> EFin) -> rsp_body f' = rbody r).
  Proof.
    intros [_ _ (_ & W1 & W2 & W3 & _) _ T C]. split; [exact (proj1 (trip_served _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T))|].
    destruct (completed_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T C) as (ls0 & f0 & js & f' & E1 & E2 & F & V & Fi & Ni). apply app_inj_tail in E1 as [<- <-].
    exists js, f'. do 3 (split; [assumption|]). pose proof V as (_ & V2 & _ & V4 & b & V5). split; [congruence|]. split; [exists b; congruence|]. split.
    - intros n N1 N2. transitivity (map sq (field_values n (rsp_fields f))); [symmetry; exact (field_values_sim n _ _ V4)|f_equal; exact (W3 n N1 N2)].
    - intros D. destruct (trip_response _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T D) as (_ & G & K). rewrite (K C), firstn_all, E2 in G. apply Forall2_app_inv_r in G as (a & bb & _ & G2 & Eq).
      inversion G2 as [|x ? l ? S1 S2]; subst. inversion S2; subst. apply app_inj_tail in Eq as [_ <-]. destruct S1 as (_ & _ & _ & _ & S1 & _). congruence.
  Qed.

  Lemma server_wrote q ws : server_ok q ws = true -> Forall (fun r => interim (rsp_status r) = true -> says_close (rsp_fields r) = false) ws ->
    exists k, Wrote (req_method q) (offers_upgrade q) ws (concat (map rser ws)) false k /\ (k = CClose -> says_close (rsp_fields (last ws none_yet)) = true).
  Proof.
    unfold server_ok. intros K. rewrite !andb_true_iff in K. destruct K as [[Hs Hall] _]. intros NC.
    induction ws as [|r ws IH]; [discriminate Hs|]. cbn [forallb] in Hall. apply andb_true_iff in Hall as [Hr Hall]. pose proof (octets_of _ _ (one_ok_rser _ _ Hr)) as U.
    destruct ws as [|r2 ws].
    - cbn [shape_ok] in Hs. apply negb_true_iff in Hs. cbn [map concat last]. rewrite app_nil_r. eexists. split; [apply W_final; [exact U|exact Hs|]|].
      + intros E. unfold one_ok in Hr. rewrite !andb_true_iff in Hr. destruct Hr as [[[[[_ _] H101] _] _] _]. rewrite E in H101. cbn [Nat.eqb negb orb] in H101.
        rewrite !andb_true_iff in H101. destruct H101 as [[H1 _] _]. exact H1.
      + destruct (tunnel (req_method q) (rsp_status r)); [discriminate|]. unfold persistent, says_close. destruct (existsb (bytes_eqb s_close) (conn_options (rsp_fields r))); [reflexivity|discriminate].
    - change (shape_ok (r :: r2 :: ws)) with (interim (rsp_status r) && shape_ok (r2 :: ws)) in Hs. apply andb_true_iff in Hs as [Hi Hs].
      destruct (IH Hs Hall (Forall_inv_tail NC)) as (k & W & Kc). exists k. split; [exact (W_interim _ _ _ _ _ _ _ _ _ U Hi (Forall_inv NC Hi) W)|exact Kc].
  Qed.

  (** The round trips of HF-I-D are such exchanges, on octets, where no
      interim response says "close"; and where a request with "close" is
      answered with "close", if the SHOULDs of §9.6 are to be met. *)
  Theorem direct_compliant c p rp ro s q q' ls s' r seen es ec y : DirectVia A L lv c p rp s q q' ls s' r seen ->
    Forall (fun i => says_close (rsp_fields i) = false) ls ->
    (obeys lb Should -> says_close (req_fields q) = true -> says_close (rsp_fields (last seen none_yet)) = true) ->
    exists f sn, seen = ls ++ [f] /\ forall z, (sn = Stop -> z = []) ->
      exists n, Compliant c ro s q (ser q) y es (ser q ++ y) q ls f (concat (map rser seen)) false sn z ec (concat (map rser seen) ++ z) (map (pair 0) seen) ([], n) s' r.
  Proof.
    intros [w C R S0 X Wr K V] NC Cl. pose proof (client_ok_ser _ (proj1 C)) as O. pose proof (read_exact _ _ _ O R) as ->.
    rewrite (sees_exact _ _ _ _ _ S0 K V) in *. rewrite last_last in Cl.
    assert (I0 : interim (rsp_status w) = false).
    { unfold server_ok in K. rewrite !andb_true_iff in K. destruct K as [[Hs _] _]. clear - Hs. induction ls as [|i ls IH]; [apply negb_true_iff in Hs; exact Hs|].
      destruct ls as [|j ls]; cbn [List.app shape_ok] in *; apply andb_true_iff in Hs as [_ Hs]; [exact (IH Hs)|exact (IH Hs)]. }
    destruct (server_wrote _ _ K) as (k & W & Kc).
    { apply Forall_app. split; [eapply Forall_impl; [|exact NC]; auto|constructor; [congruence|constructor]]. }
    rewrite last_last in Kc.
    assert (U : ReqOctets strict (ser q) q (negb (persistent 1 (req_fields q)))).
    { split; [|intros y0; exact (ser_roundtrip q y0 O)]. unfold ser. intros E. apply app_eq_nil in E as [_ E]. discriminate E. }
    set (cl := negb (persistent 1 (req_fields q))) in *. set (sn := match k with CTunnel => Switched y | CClose => Stop | CKeep => if cl then Stop else Next y end).
    exists w, sn. split; [reflexivity|]. intros z Z. eexists. constructor; [exact C|exact X|exact Wr|exact K| |reflexivity].
    eapply trip_completes; [exact U|apply SS_read; exact (proj2 (octets_strict lenient_req _ _ _ U) y)|exact W|reflexivity| |exact Z|discriminate].
    intros Sh E. rewrite last_last. destruct k; [|exact (Kc eq_refl)|discriminate E]. destruct cl eqn:Ec; [|discriminate E]. apply Cl; [exact Sh|].
    unfold cl, persistent, says_close in *. destruct (existsb (bytes_eqb s_close) (conn_options (req_fields q))); [reflexivity|discriminate Ec].
  Qed.
End Compliant.
