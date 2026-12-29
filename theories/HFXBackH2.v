(** * HF-X-IX, HFX85 (file HFXBackH2): an HTTP/2 connection upstream

    [h2_back] is a connection of [HFXH2Wire], by frames and octets, on which
    the intermediary is the client, as a [HFXBack.back].

    - A request begins with the first unit of a message that the client says
      on a stream ([asks2]); its place is that stream, from its beginning.
      What follows on the stream belongs to it, and begins nothing.
    - What may be taken in hand is a response as far as the intermediary has
      read it and kept it ([shows2]): from its header section on, whether or
      not its end has come ([se_whole]).  Its place is the stream, and the
      number of units of the stream before it: interim responses come before
      the final one, each a unit.

    Nothing says which response is taken, or for whom.  A RST_STREAM of
    either end, a GOAWAY and the end of the connection are events of the
    connection as any other: what was taken in hand before stays there, and
    the record of it stays.

    - [conn_h2]: an execution of [h2_back] is one of [HFXH2Wire];
    - [h2_once]: no two requests of a connection begin on one stream;
    - [h2_headed]: a request begins with its header section;
    - [h2_all_asked]: whatever the client has said of messages on a stream is
      of a request with a record;
    - [shown2_said]: what may be taken in hand is a beginning of the message
      that the server said at that place; if it is whole, all of it;
    - [shown2_asked]: and a request had begun on that stream. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFXProxy HFXBack HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front.
From FvHttp Require HFH2Frames HFH2Message HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

(** ** Requests and responses, by streams *)
(** The stream; the header section, if the unit that begins it is one. *)
Record request2 := Request2 { q2_stream : nat; q2_head : option (list field) }.
(** What an end has seen of a response: the header section, the content so
    far, the trailer section, and whether that is all of it. *)
Record seen := Seen { se_fields : list field; se_body : bytes; se_trailer : list field; se_whole : bool }.
(** The stream, where on it the response begins, and what was seen. *)
Record response2 := Response2 { p2_stream : nat; p2_start : nat; p2_seen : seen }.

Definition talks (i : nat) (l : list (nat * item)) : bool := existsb (fun x => (fst x =? i) && is_msg (snd x)) l.
Definition head_of (u : HFH2Frames.unit_event) : option (list field) := match u with HFH2Frames.Fields _ fs => Some fs | _ => None end.
Definition asks2 (past : list wev) (e : wev) : option request2 :=
  match e with
  | WSay Client _ _ _ (Some (i, Msg u)) => if talks i (carried (said_ Client past)) then None else Some (Request2 i (head_of u))
  | _ => None end.
Definition Sees (v : seen) (m : list uinst) : Prop :=
  exists fin l, events_of m = HFH2Frames.Head fin (se_fields v) :: l /\ HFH2Message.body (events_of m) = se_body v /\ flat_map fields_of l = se_trailer v /\ (se_whole v = true <-> Whole_ m).
Definition shows2 (past : list wev) (r : response2) : Prop :=
  exists m, nth_error (parts (kept_units Client (p2_stream r) past)) (p2_start r) = Some m /\ Sees (p2_seen r) m.

Lemma talks_in i l : talks i l = true <-> exists u, In (i, Msg u) l.
Proof.
  unfold talks. rewrite existsb_exists. split.
  - intros ([j x] & I & E). cbn in E. apply andb_true_iff in E as [E M]. apply Nat.eqb_eq in E as ->. destruct x as [u| |]; try discriminate M. eauto.
  - intros (u & I). exists (i, Msg u). split; [exact I|]. cbn. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** Places that are streams from their beginning. *)
Lemma streams_apart l : NoDup l -> NoDup (map (fun i : nat => (i, 0)) l).
Proof. induction 1 as [|i l N _ IH]; constructor; [|exact IH]. intros I. apply in_map_iff in I as (j & [= ->] & I). exact (N I). Qed.

(** ** Who speaks first on a stream *)
Definition Asks (i : nat) (t : list uev) : Prop := exists u, In (i, Msg u) (says Client t).
Lemma asks_more i t t' : Asks i t -> Asks i (t ++ t').
Proof. intros (u & I). exists u. rewrite says_app. apply in_or_app. auto. Qed.
Lemma op_msg x op : op_of x = Some op -> x = Rst /\ op = Reset \/ exists u, x = Msg u /\ (exists f, op = Headers f \/ op = Data f).
Proof. destruct x as [[[f|id] fs|f c z|]| |]; intros [= <-]; eauto 8. Qed.
Theorem client_first t s : URun t s -> forall i, (forall who, sv s who i = Idle \/ sv s who i = Closed \/ Asks i t) /\ ((exists u, In (i, Msg u) (says Server t)) -> Asks i t).
Proof.
  induction 1 as [|t s e s' R IH S]; intros i; [split; [left; reflexivity|intros (u & [])]|]. destruct (IH i) as [A B].
  assert (Op : forall who d op, advance who (sv s who i) d op = Some (sv s' who i) -> (exists f, op = Headers f \/ op = Data f) -> Asks i t \/ sv s who i = Idle /\ initiator who d = Client).
  { intros who d op H (f & O). destruct (A who) as [E|[E|E]]; [right|exfalso|left; exact E]; rewrite E in H; destruct O as [-> | ->]; cbn in H; try discriminate H; (split; [exact E|]); destruct (initiator who d); [reflexivity|discriminate H]. }
  split.
  - intros who. pose proof (turns _ _ _ who i S) as H. destruct (A who) as [E|[E|E]]; [|right; left; exact (closed_step _ _ _ _ _ S E)|right; right; exact (asks_more _ _ _ E)].
    destruct H as [H|H1 H2|n x op -> O H|n x op -> O H]; [left; congruence|auto|..]; (destruct (op_msg _ _ O) as [[-> ->]|(u & -> & Q)]; [rewrite E in H; discriminate H|]); (destruct (Op _ _ _ H Q) as [Y|[_ Y]]; [right; right; exact (asks_more _ _ _ Y)|]); destruct who; try discriminate Y; right; right.
    + exists u. rewrite says_app. apply in_or_app. right. left. reflexivity.
    + apply asks_more. exists u. rewrite (proj1 (read_said _ _ Client R)). inversion S; subst; cbn [other] in *; eapply nth_error_In; eassumption.
  - intros (u & I). rewrite says_app in I. apply in_app_or in I as [I|I]; [apply asks_more, B; eauto|]. destruct e as [w n j x| | |]; try destruct I. cbn in I. destruct w; [destruct I|]. destruct I as [I|[]]. injection I as -> ->. apply asks_more.
    inversion S as [w j x t0 P (op & O & Ad & _) _ E| | | | | |]; subst. destruct (op_msg _ _ O) as [[X _]|(u' & _ & (f & Q))]; [discriminate X|]. destruct (A Server) as [E|[E|E]]; [exfalso|exfalso|exact E]; unfold sv in E; rewrite E in Ad; destruct Q as [-> | ->]; discriminate Ad.
Qed.

Section H2.
Variables (pol : HFHpack.policy) (limit : Z).
Definition h2_back : back := mkBack wst wev request2 response2 (nat * nat) wst0 (WStep pol limit) asks2 (fun q => (q2_stream q, 0)) (fun past _ => shows2 past) (fun r => (p2_stream r, p2_start r)).
Local Abbreviation B := h2_back.
Lemma conn_h2 l s : BConn B l s -> WRun pol limit l s.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (WR_step _ _ _ _ _ _ IH S)]. Qed.

(** ** Requests *)
Lemma asks2_some past e a : asks2 past e = Some a -> exists n p k u, e = WSay Client n p k (Some (q2_stream a, Msg u)) /\ q2_head a = head_of u /\ talks (q2_stream a) (carried (said_ Client past)) = false.
Proof.
  unfold asks2. destruct e as [w n p k [[i [u| |]]|]| | | | | |]; try discriminate; destruct w; try discriminate. destruct (talks i _) eqn:T; [discriminate|]. intros [= <-]. cbn. eauto 9.
Qed.
Lemma asked_talks l a : In a (asks_of B l) -> talks (q2_stream a) (carried (said_ Client l)) = true.
Proof.
  induction l as [|e l IH] using rev_ind; [intros []|]. rewrite asks_snoc, said_app, carried_app, talks_in. intros I. apply in_app_or in I as [I|I].
  - apply IH, talks_in in I as (u & I). exists u. apply in_or_app. auto.
  - cbn [b_asks B] in I. destruct (asks2 l e) as [b|] eqn:E; [|destruct I]. destruct I as [->|[]]. destruct (asks2_some _ _ _ E) as (n & p & k & u & -> & _). exists u. apply in_or_app. right. left. reflexivity.
Qed.
Lemma asks2_once l : NoDup (map q2_stream (asks_of B l)).
Proof.
  induction l as [|e l IH] using rev_ind; [constructor|]. rewrite asks_snoc, map_app. cbn [b_asks B]. destruct (asks2 l e) as [a|] eqn:E; [|cbn; rewrite app_nil_r; exact IH]. cbn [opt map].
  destruct (asks2_some _ _ _ E) as (n & p & k & u & _ & _ & T). apply NoDup_app; [exact IH|repeat constructor; intros []|]. intros i I [<-|[]]. apply in_map_iff in I as (b & Eb & I). apply asked_talks in I. congruence.
Qed.
Theorem h2_once : Once B.
Proof.
  intros l s _. cbn [b_at B]. rewrite <- (map_map q2_stream (fun i => (i, 0))). apply streams_apart, asks2_once.
Qed.
Theorem h2_all_asked l i u : In (i, Msg u) (carried (said_ Client l)) -> exists a, In a (asks_of B l) /\ q2_stream a = i.
Proof.
  induction l as [|e l IH] using rev_ind; [intros []|]. rewrite asks_snoc, said_app, carried_app. intros I.
  destruct (talks i (carried (said_ Client l))) eqn:T.
  { apply talks_in in T as (v & J). assert (H : exists a, In a (asks_of B l) /\ q2_stream a = i).
    { clear - J. revert v J. induction l as [|e l IH] using rev_ind; [intros v []|]. intros v J. rewrite said_app, carried_app in J. rewrite asks_snoc. destruct (talks i (carried (said_ Client l))) eqn:T.
      - apply talks_in in T as (w & T). destruct (IH _ T) as (a & I & E). exists a. split; [apply in_or_app; auto|exact E].
      - apply in_app_or in J as [J|J]; [rewrite (proj2 (talks_in _ _)) in T by eauto; discriminate T|]. destruct e as [w n p k [[j x]|]| | | | | |]; try destruct J; try (cbn in J; destruct (is_end w Client); destruct J; fail). destruct w; [|destruct J]. destruct J as [J|[]]. cbn in J. injection J as -> ->.
        exists (Request2 i (head_of v)). split; [|reflexivity]. apply in_or_app. right. cbn [b_asks B asks2]. rewrite T. left. reflexivity. }
    destruct H as (a & H & E). exists a. split; [apply in_or_app; auto|exact E]. }
  apply in_app_or in I as [I|I]; [rewrite (proj2 (talks_in _ _)) in T by eauto; discriminate T|]. destruct e as [w n p k [[j x]|]| | | | | |]; try destruct I; try (cbn in I; destruct (is_end w Client); destruct I; fail). destruct w; [|destruct I]. destruct I as [I|[]]. cbn in I. injection I as -> ->.
  exists (Request2 i (head_of u)). split; [|reflexivity]. apply in_or_app. right. cbn [b_asks B asks2]. rewrite T. left. reflexivity.
Qed.
Theorem h2_headed l s a : BConn B l s -> In a (asks_of B l) -> exists fs, q2_head a = Some fs.
Proof.
  induction 1 as [|l s e s' R IH S]; [intros []|]. rewrite asks_snoc. intros I. apply in_app_or in I as [I|I]; [auto|]. cbn [b_asks B] in I. destruct (asks2 l e) as [b|] eqn:E; [|destruct I]. destruct I as [->|[]]. destruct (asks2_some _ _ _ E) as (n & p & k & u & -> & -> & T).
  apply conn_h2 in R. cbn [b_step B] in S. inversion S as [w p' k' x c u' Fr U [P Sy]| | | | | |]; subst. destruct u as [op fs|f d z|]; [eexists; reflexivity| |inversion Sy as [? ? ? ? ? (op & O & _)| | | | | |]; discriminate O].
  exfalso. inversion Sy as [w j x t0 P' (op & O & Ad & _) _ Ex| | | | | |]; subst. injection O as <-. destruct (client_first _ _ (wire_units _ _ _ _ R) (q2_stream a)) as [A _]. destruct (A Client) as [V|[V|(v & V)]]; unfold sv in *; [rewrite V in Ad; discriminate Ad|rewrite V in Ad; discriminate Ad|].
  rewrite (proj1 (carried_units _ _ _ _ R Client)) in V. rewrite (proj2 (talks_in _ _)) in T by eauto. discriminate T.
Qed.

(** ** Responses *)
Theorem shown2_said l s r : BConn B l s -> shows2 l r -> exists m m', nth_error (parts (kept_units Client (p2_stream r) l)) (p2_start r) = Some m /\ Sees (p2_seen r) m /\
  nth_error (parts (said_units Server (p2_stream r) l)) (p2_start r) = Some m' /\ (exists x, m' = m ++ x) /\ (se_whole (p2_seen r) = true -> m' = m).
Proof.
  intros R (m & N & V). apply conn_h2 in R. destruct (kept_said _ _ _ _ Client (p2_stream r) R) as (x & X). cbn [other] in X. destruct (parts_more _ x _ _ N) as (y & N' & _). rewrite <- X in N'. exists m, (m ++ y). split; [exact N|]. split; [exact V|]. split; [exact N'|]. split; [eauto|].
  intros W. destruct V as (_ & _ & _ & _ & _ & V). destruct (delivered_said _ _ _ _ Client (p2_stream r) (p2_start r) m R (conj N (proj1 V W))) as [G _]. cbn [other] in G. congruence.
Qed.
Theorem shown2_asked l s r : BConn B l s -> shows2 l r -> exists a, In a (asks_of B l) /\ q2_stream a = p2_stream r.
Proof.
  intros R V. destruct (shown2_said _ _ _ R V) as (m & m' & _ & (fin & q & E & _) & N & (x & ->) & _). apply conn_h2 in R.
  assert (I : exists u, In u (said_units Server (p2_stream r) l)).
  { destruct m as [|u m]; [discriminate E|]. exists u. rewrite <- (parts_all (said_units Server (p2_stream r) l)). apply in_concat. exists ((u :: m) ++ x). split; [exact (nth_error_In _ _ N)|left; reflexivity]. }
  destruct I as (u & I). unfold said_units, stream_units in I. apply filter_In in I as [I T]. apply andb_true_iff in T as [T M]. apply Nat.eqb_eq in T.
  destruct (client_first _ _ (wire_units _ _ _ _ R) (p2_stream r)) as [_ A]. destruct A as (v & A).
  - destruct (u_item u) as [y| |] eqn:Y; try discriminate M. exists y. rewrite (proj1 (carried_units _ _ _ _ R Server)), <- uinsts_carried. rewrite <- T, <- Y. exact (in_map (fun u => (u_sid u, u_item u)) _ _ I).
  - rewrite (proj1 (carried_units _ _ _ _ R Client)) in A. exact (h2_all_asked _ _ _ A).
Qed.
End H2.
