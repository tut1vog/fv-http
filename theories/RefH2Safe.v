(** The HTTP/2 programs never stop over a frame of their own.

    [well] is what holds of the watch between two frames.  Every frame that
    [next_out] chooses passes [observe] and leaves [well] true ([said_well]);
    so does every frame of the peer that [observe] takes ([heard_well]).
    So no run ends in [Stuck] ([never_stuck]), and when a program reads, it
    has nothing left to say ([reads_when_quiet]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run.
From FvHttp Require HFH2StateErrors HFH2Envelope HFH2ControlSync HFH2DebtHistory HFH2StateFlow HFH2FlowHistory HFHpack SenderRules RefH2 RefServer.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Module D := HFH2DebtHistory.
Module E := HFH2Envelope.

(** ** One frame through the reader of its own octets *)
Lemma said_one who app ty fl i pl w : (0 <= ty < 256)%Z -> (0 <= fl < 256)%Z -> (0 <= i < 2147483648)%Z -> (Z.of_nat (length pl) <= 16384)%Z ->
  Z.land fl (E.mask ty) = fl -> E.check 16384 (head_of ty fl i pl) = None ->
  say_frames (length (frame_octets ty fl i pl)) who app (frame_octets ty fl i pl) w = observe who app Local (head_of ty fl i pl) pl w.
Proof.
  intros A B C L M K. destruct (frame_read ty fl i pl [] A B C L M K) as [R T]. rewrite app_nil_r in R, T.
  rewrite frame_long. cbn [Nat.add]. destruct (frame_octets ty fl i pl) as [|b x] eqn:F; [now destruct (frame_more ty fl i pl)|].
  cbn [say_frames]. rewrite R, T. destruct (observe _ _ _ _ _ _); reflexivity.
Qed.
Lemma observe_says who app h pl w f ctx item c ci co due os u s :
  E.check 16384 h = None -> E.size h = Z.of_nat (length pl) -> E.to_block true h pl = inr f ->
  HFH2Frames.step (HFHpack.decode lim) true (w_out w) (w_part_out w) f = Advanced ctx None item ->
  settle who Local h pl (w_ctl w) (w_in w) ctx (w_due w) = Some (c,ci,co,due) ->
  seen_as who Local h pl item (streams_of w) = Some os ->
  D.run (w_flow w) (opens h (streams_of w) ++ [D.Frame D.Out h pl]) = D.Fine u ->
  goes who (w_snap w) os = Some s -> judges who app s (w_seen w ++ os) os = true -> forallb (speaks who) os = true ->
  observe who app Local h pl w = Some (Watch s (w_seen w ++ os) u c ci co (w_part_in w) None due).
Proof.
  intros A B C S T O F G J K. unfold observe. rewrite A, B, Z.eqb_refl, C, S, T, O. cbn [way andb]. rewrite F, G. cbv zeta. rewrite J, K. reflexivity.
Qed.

(** ** Projections *)
Definition event_of (e : unit_event) : list HFH2Frames.event :=
  match e with Fields (HFH2Frames.Headers f) fs => [Head f fs] | Payload f d _ => [Chunk f d] | _ => [] end.
Definition same_way (a b : direction) := match a,b with Local,Local | Remote,Remote => true | _,_ => false end.
Lemma project_snoc d j os d' i e : project j (half d (os ++ [Frame d' i e])) = project j (half d os) ++ if same_way d d' && (j =? i) then event_of e else [].
Proof.
  unfold half, project. rewrite !flat_map_app. f_equal. cbn [flat_map]. destruct d, d'; cbn [same_way andb Datatypes.app]; try reflexivity;
    cbn [flat_map]; rewrite app_nil_r; unfold for_stream; cbn [fst snd]; destruct (j =? i); reflexivity.
Qed.
Lemma project_other d j os o : (forall i e, o <> Frame d i e) -> project j (half d (os ++ [o])) = project j (half d os).
Proof.
  intros N. unfold half, project. rewrite !flat_map_app. rewrite <- app_nil_r. f_equal. cbn [flat_map].
  destruct d, o as [[] i e| | |]; cbn; try reflexivity; destruct (N i e eq_refl).
Qed.
Lemma body_chunks f cs : body (map (Chunk f) cs) = List.concat cs.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn. now rewrite <- IH. Qed.
Lemma body_app a b : body (a ++ b) = body a ++ body b.
Proof. apply flat_map_app. Qed.
Lemma finishes_chunks k cs d : finishes k (map (Chunk false) cs ++ [Chunk true d]) = true.
Proof. induction cs as [|c cs IH]; [reflexivity|]. cbn [map Datatypes.app finishes]. destruct (map _ cs ++ _); exact IH || discriminate. Qed.

(** ** Flow control of what is sent *)
Lemma flow_quiet s ty fl i pl : (ty =? 0)%Z = false -> (ty =? 3)%Z = false -> (ty =? 1)%Z = false -> D.run s [D.Frame D.Out (head_of ty fl i pl) pl] = D.Fine s.
Proof.
  intros A B C. cbn [D.run D.one_item]. unfold D.closes, D.observed, head_of. cbn [E.kind]. rewrite A, B, C. cbn [andb orb HFH2DebtHistory.audit]. now destruct s.
Qed.
Lemma live_true i l : existsb (Nat.eqb i) l = true <-> In i l.
Proof. rewrite existsb_exists. split; [intros (x & I & Q); apply Nat.eqb_eq in Q; now subst|intros I; exists i; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma without_in i j l : In j (D.without i l) <-> In j l /\ j <> i.
Proof. unfold D.without. rewrite filter_In, negb_true_iff, Nat.eqb_neq. tauto. Qed.
Lemma flow_open s i (fin : bool) pl : i <> 0 -> ~ In i (D.used s) -> exists u,
  D.run s [D.Opens i; D.Frame D.Out (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) pl] = D.Fine u /\
  D.used u = i :: D.used s /\ (forall j, j <> i -> In j (D.sending s) -> In j (D.sending u)) /\ (fin = false -> In i (D.sending u)).
Proof.
  intros N U. cbn [D.run D.one_item]. rewrite (proj2 (Nat.eqb_neq _ _) N). destruct (existsb (Nat.eqb i) (D.used s)) eqn:Q; [now apply live_true in Q|]. cbn [orb].
  destruct fin; cbn [D.closes head_of E.kind E.flag E.bits]; unfold D.closes, head_of; cbn [E.kind E.sid].
  - change (E.flag _ 0) with true. cbn [Z.eqb Pos.eqb andb orb]. rewrite Nat2Z.id. eexists. split; [reflexivity|]. cbn [D.used D.sending].
    split; [reflexivity|]. split; [|discriminate]. intros j J I. apply without_in. split; [now right|exact J].
  - change (E.flag _ 0) with false. cbn [Z.eqb Pos.eqb andb orb]. unfold D.observed. cbn [E.kind Z.eqb D.audit]. eexists. split; [reflexivity|]. cbn [D.used D.sending].
    split; [reflexivity|]. split; [intros j _ I; now right|intros _; now left].
Qed.
Lemma flow_head s i (fin : bool) pl : exists u,
  D.run s [D.Frame D.Out (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) pl] = D.Fine u /\ D.used u = D.used s /\ (forall j, j <> i \/ fin = false -> In j (D.sending s) -> In j (D.sending u)).
Proof.
  cbn [D.run D.one_item]. unfold D.closes, head_of. cbn [E.kind E.sid]. destruct fin.
  - change (E.flag _ 0) with true. cbn [Z.eqb Pos.eqb andb orb]. rewrite Nat2Z.id. eexists. split; [reflexivity|]. split; [reflexivity|].
    intros j J I. cbn [D.sending]. apply without_in. split; [exact I|]. destruct J as [J|J]; [exact J|discriminate].
  - change (E.flag _ 0) with false. cbn [Z.eqb Pos.eqb andb orb]. unfold D.observed. cbn [E.kind Z.eqb D.audit]. eexists. split; [reflexivity|]. split; [reflexivity|]. auto.
Qed.
Lemma flow_data s i (fin : bool) pl : i <> 0 -> In i (D.sending s) -> D.mark s i = false -> pl <> [] ->
  (Z.of_nat (length pl) <= HFH2StateFlow.total (D.window s))%Z -> (Z.of_nat (length pl) <= HFH2StateFlow.credit (D.window s) i)%Z -> exists u,
  D.run s [D.Frame D.Out (head_of 0 (if fin then 1 else 0) (Z.of_nat i) pl) pl] = D.Fine u /\ D.used u = D.used s /\ (forall j, j <> i \/ fin = false -> In j (D.sending s) -> In j (D.sending u)).
Proof.
  intros N I M P T C. cbn [D.run D.one_item]. unfold D.closes, head_of. cbn [E.kind E.sid Z.eqb andb orb]. unfold D.observed. cbn [E.kind E.sid Z.eqb]. rewrite Nat2Z.id.
  assert (F : E.flag (E.Header (Z.of_nat (length pl)) 0 (if fin then 1 else 0) (Z.of_nat i)) 0 = fin) by (now destruct fin). rewrite F.
  cbn [D.audit]. rewrite M. cbn [negb andb]. unfold D.stepb. rewrite (proj2 (Nat.eqb_neq _ _) N), (proj2 (live_true _ _) I), (proj2 (Z.leb_le _ _) T), (proj2 (Z.leb_le _ _) C).
  cbn [negb andb]. rewrite orb_true_r. cbn [D.after]. eexists. split; [reflexivity|]. cbn [D.used D.sending D.finishes]. split; [reflexivity|].
  intros j J K. destruct fin; [|exact K]. apply without_in. split; [exact K|]. destruct J as [J|J]; [exact J|discriminate].
Qed.

(** ** One message frame of this side *)
Definition in_order who b i := owner i = initiator who Local /\ forall j, In j (seen b) -> owner j = initiator who Local -> j < i.
Lemma write_view b i t j : j <> i -> view (write b i t) j = view b j \/ view b j = Idle /\ view (write b i t) j = HFH2Push.Closed /\ allocate (view b i) t = true /\ j < i /\ owner j = owner i.
Proof.
  intros N. cbn [view write]. rewrite (proj2 (Nat.eqb_neq _ _) N). destruct (allocate _ _) eqn:A; [|now left]. destruct (j <? i) eqn:L; [|now left]. cbn [andb].
  destruct (Bool.eqb _ _) eqn:O; [|now left]. destruct (view b j) eqn:V; auto. right. apply Nat.ltb_lt in L. apply eqb_prop in O. unfold owner. rewrite O. auto.
Qed.
Lemma write_same b i t j : view b i <> Idle -> j <> i -> view (write b i t) j = view b j.
Proof. intros V N. destruct (write_view b i t j N) as [E|(_ & _ & A & _)]; [exact E|]. destruct (view b i); [now destruct V|discriminate A..]. Qed.
Lemma write_seen b i t : seen (write b i t) = if allocate (view b i) t then i :: seen b else seen b.
Proof. reflexivity. Qed.
Lemma book_ok who b i op t : 0 < i -> (Z.of_nat i < 2147483648)%Z -> advance who (view b i) Local op = Some t -> (view b i = Idle -> in_order who b i) ->
  book_move who Local i op b = Some (write b i t).
Proof.
  intros P L A O. unfold book_move. rewrite A. rewrite (proj2 (Z.ltb_lt _ _)), (proj2 (Z.leb_le _ _)) by lia. cbn [andb].
  destruct (allocate (view b i) t) eqn:K; [|reflexivity]. assert (I : view b i = Idle) by (destruct (view b i); (reflexivity || discriminate)). destruct (O I) as [O1 O2]. cbn [negb orb].
  rewrite (proj2 (same_end_eq _ _) O1). cbn [andb].
  assert (F : forallb (fun j => negb (same_end (owner j) (initiator who Local)) || (j <? i)) (seen b) = true).
  { apply forallb_forall. intros j J. destruct (same_end _ _) eqn:S; [|reflexivity]. apply same_end_eq in S. cbn. apply Nat.ltb_lt. auto. }
  now rewrite F.
Qed.
Lemma speak who app w ty fl i pl f ctx e op t u :
  HFH2ControlSync.started (w_ctl w) = true -> w_part_out w = None -> (ty = 0 \/ ty = 1)%Z -> (0 <= fl < 256)%Z -> Z.land fl (E.mask ty) = fl ->
  0 < i -> (Z.of_nat i < 2147483648)%Z -> (Z.of_nat (length pl) <= 16384)%Z -> E.check 16384 (head_of ty fl (Z.of_nat i) pl) = None ->
  E.to_block true (head_of ty fl (Z.of_nat i) pl) pl = inr f -> HFH2Frames.step (HFHpack.decode lim) true (w_out w) None f = Advanced ctx None (Some (i,e)) ->
  message_op e = Some op -> advance who (view (streams_of w) i) Local op = Some t ->
  (view (streams_of w) i = Idle -> in_order who (streams_of w) i /\ received (w_snap w) = None) ->
  D.run (w_flow w) (opens (head_of ty fl (Z.of_nat i) pl) (streams_of w) ++ [D.Frame D.Out (head_of ty fl (Z.of_nat i) pl) pl]) = D.Fine u ->
  let s := advance_book (w_snap w) (write (streams_of w) i t) in let os := w_seen w ++ [Frame Local i e] in
  judges who app s os [Frame Local i e] = true -> speaks who (Frame Local i e) = true ->
  say_frames (length (frame_octets ty fl (Z.of_nat i) pl)) who app (frame_octets ty fl (Z.of_nat i) pl) w =
    Some (Watch s os u (w_ctl w) (w_in w) ctx (w_part_in w) None (w_due w)).
Proof.
  intros S P Ty F M I0 I1 L C B St O A Id Fl s os J K.
  rewrite said_one by (trivial; try lia). eapply observe_says with (item := Some (i,e)).
  - exact C.
  - reflexivity.
  - exact B.
  - rewrite P. exact St.
  - unfold settle, head_of. cbn [E.kind remote]. rewrite S. destruct Ty as [-> | ->]; reflexivity.
  - unfold seen_as. destruct e as [[fin|id] fs|fin x n|]; try discriminate; reflexivity.
  - exact Fl.
  - cbn [goes go]. rewrite O. cbn [remote negb andb]. fold (streams_of w). rewrite (book_ok who _ _ _ _ I0 I1 A (fun V => proj1 (Id V))). cbn [option_map].
    destruct (idle (streams_of w) i) eqn:V; [|reflexivity]. unfold idle in V. destruct (view (streams_of w) i) eqn:V'; try discriminate. now rewrite (proj2 (Id eq_refl)).
  - exact J.
  - cbn [forallb]. now rewrite K.
Qed.

(** ** What holds between two frames *)
Definition debt_ok b (x : debt) :=
  match x with
  | AckSettings _ => True | Pong p => length p = 8
  | Refill i n => (0 < n <= 16384)%Z /\ (Z.of_nat i < 2147483648)%Z /\ (i = 0 \/ view b i = Open \/ view b i = HalfLocal) end.
Definition live_out s := s = Open \/ s = HalfRemote.
(** Before the answer there is at most the 100. *)
Definition interim_only (es : list HFH2Frames.event) := es = [] \/ es = [Head false go_ahead].
(** Part of a message with content [all] is out, and some is left. *)
Definition begun (head : list field) (all : bytes) (es : list HFH2Frames.event) :=
  exists cs more, es = Head false head :: map (Chunk false) cs /\ all = List.concat cs ++ more /\ more <> [].
(** The message is all out. *)
Definition whole (head : list field) (all : bytes) (es : list HFH2Frames.event) :=
  all = [] /\ es = [Head true head] \/ exists cs d, es = Head false head :: map (Chunk false) cs ++ [Chunk true d] /\ all = List.concat cs ++ d.
Definition answer_at w i := decide (head_fields (request_of Server i (w_seen w))) (body (request_of Server i (w_seen w))).
(** The answer may have begun: the request is whole, or a CONNECT. *)
Definition ripe w i := view (streams_of w) i = HalfRemote \/ is_connect (head_fields (request_of Server i (w_seen w))) = true.
Definition server_shape w := forall i, live_out (view (streams_of w) i) ->
  (view (streams_of w) i = HalfRemote -> RefH2Watch.sound Server i (w_seen w) = true) /\
  exists infos tail, reply_of Server i (w_seen w) = infos ++ tail /\ interim_only infos /\
     (tail = [] \/ ripe w i /\ begun (section_of (answer_at w i)) (rsp_body (answer_at w i)) tail).
Definition content_of (j : job) : bytes := snd j.
Record client_shape (jobs : list job) w : Prop := {
  cs_part : forall i j, In (i,j) (RefH2.numbered 1 jobs) -> live_out (view (streams_of w) i) -> begun (ask_fields j) (content_of j) (request_of Client i (w_seen w));
  cs_mine : forall i e, In (i,e) (half Local (w_seen w)) -> exists j, In (i,j) (RefH2.numbered 1 jobs);
  cs_head : forall i j, In (i,j) (RefH2.numbered 1 jobs) -> request_of Client i (w_seen w) = [] \/ exists f l, request_of Client i (w_seen w) = Head f (ask_fields j) :: l;
  cs_heard : forall i, view (streams_of w) i = HalfRemote -> RefH2Watch.sound Client i (w_seen w) = true /\ owned Client (w_snap w) i = true;
  cs_seen : forall i, In i (seen (streams_of w)) -> exists j, In (i,j) (RefH2.numbered 1 jobs);
  cs_open : forall i, In i (seen (streams_of w)) -> view (streams_of w) i <> Idle;
  cs_order : forall i j k l, In (i,j) (RefH2.numbered 1 jobs) -> In (k,l) (RefH2.numbered 1 jobs) -> i < k -> view (streams_of w) k <> Idle -> view (streams_of w) i <> Idle;
  cs_used : forall i, In i (D.used (w_flow w)) -> view (streams_of w) i <> Idle;
  cs_said : forall i j, In (i,j) (RefH2.numbered 1 jobs) -> view (streams_of w) i <> Idle -> request_of Client i (w_seen w) <> [];
  cs_script : forall i j, In (i,j) (RefH2.numbered 1 jobs) -> request_of Client i (w_seen w) = [] \/ begun (ask_fields j) (content_of j) (request_of Client i (w_seen w)) \/ whole (ask_fields j) (content_of j) (request_of Client i (w_seen w)) }.
Record well who jobs w : Prop := {
  we_started : HFH2ControlSync.started (w_ctl w) = true;
  we_free : w_part_out w = None;
  we_range : forall i, view (streams_of w) i <> Idle -> view (streams_of w) i <> HFH2Push.Closed -> 0 < i /\ (Z.of_nat i < 2147483648)%Z;
  we_sends : forall i, live_out (view (streams_of w) i) -> In i (D.sending (w_flow w));
  we_pending : forall q, w_part_in w = Some q -> (exists fin, HFH2Frames.opened q = HFH2Frames.Headers fin) -> view (streams_of w) (HFH2Frames.owner q) = Idle -> In (HFH2Frames.owner q) (D.sending (w_flow w));
  we_debts : Forall (debt_ok (streams_of w)) (w_due w);
  we_silent : forall i d, view (streams_of w) i = Idle -> project i (half d (w_seen w)) = [];
  we_seen : forall i, view (streams_of w) i <> Idle -> view (streams_of w) i <> HFH2Push.Closed -> In i (seen (streams_of w));
  we_low : forall i, In i (seen (streams_of w)) -> 0 < i /\ (Z.of_nat i < 2147483648)%Z;
  we_heard : forall i d, project i (half d (w_seen w)) <> [] -> In i (seen (streams_of w));
  we_shape : match who with Server => server_shape w | Client => client_shape jobs w end }.

Definition alike (a b : list observation) := forall d i, project i (half d a) = project i (half d b).
Lemma alike_request who a b : alike a b -> forall i, request_of who i a = request_of who i b.
Proof. intros H i. apply H. Qed.
Lemma alike_answer who a b : alike a b -> forall i, answer_of who i a = answer_of who i b.
Proof. intros H i. unfold answer_of, reply_of. now rewrite H. Qed.
Lemma alike_sound who a b : alike a b -> forall i, RefH2Watch.sound who i a = RefH2Watch.sound who i b.
Proof. intros H i. unfold RefH2Watch.sound. now rewrite (alike_request _ _ _ H), (alike_answer _ _ _ H). Qed.
(** Nothing that [well] speaks of has moved. *)
Lemma well_same who jobs w w' : well who jobs w ->
  HFH2ControlSync.started (w_ctl w') = true -> w_part_out w' = None ->
  (forall i, view (streams_of w') i = view (streams_of w) i) -> seen (streams_of w') = seen (streams_of w) ->
  (forall i, In i (D.sending (w_flow w)) -> live_out (view (streams_of w) i) -> In i (D.sending (w_flow w'))) ->
  (forall i, In i (D.used (w_flow w')) -> In i (D.used (w_flow w)) \/ who = Server) ->
  (forall q, w_part_in w' = Some q -> (exists fin, HFH2Frames.opened q = HFH2Frames.Headers fin) -> view (streams_of w) (HFH2Frames.owner q) = Idle -> In (HFH2Frames.owner q) (D.sending (w_flow w'))) ->
  Forall (debt_ok (streams_of w)) (w_due w') -> alike (w_seen w') (w_seen w) -> half Local (w_seen w') = half Local (w_seen w) ->
  (forall i, view (streams_of w) i = HalfRemote -> owned who (w_snap w) i = true -> owned who (w_snap w') i = true) ->
  well who jobs w'.
Proof.
  intros [A B C D G H I J Lo He K] S P V E F U Q Db L Hl O. constructor; auto.
  - intros i. rewrite V. auto.
  - intros i. rewrite V. auto.
  - intros q. rewrite V. auto.
  - eapply Forall_impl; [|exact Db]. intros [|p|i n]; cbn [debt_ok]; auto. now rewrite V.
  - intros i d. rewrite V, L. auto.
  - intros i. rewrite V, E. auto.
  - intros i. rewrite E. auto.
  - intros i d. rewrite L, E. apply He.
  - destruct who.
    + destruct K as [K1 K2 K3 K4 K5 K0 K6 K7 K8 K9]. constructor.
      * intros i j. rewrite V, (alike_request _ _ _ L). auto.
      * intros i e. rewrite Hl. apply K2.
      * intros i j. rewrite (alike_request _ _ _ L). auto.
      * intros i. rewrite V, (alike_sound _ _ _ L). intros X. destruct (K4 _ X). auto.
      * intros i. rewrite E. auto.
      * intros i. rewrite E, V. auto.
      * intros i j k l. rewrite !V. eauto.
      * intros i X. rewrite V. destruct (U _ X) as [Y|Y]; [auto|discriminate].
      * intros i j. rewrite V, (alike_request _ _ _ L). exact (K8 i j).
      * intros i j. rewrite (alike_request _ _ _ L). exact (K9 i j).
    + intros i. unfold ripe, answer_at. rewrite V, (alike_sound _ _ _ L), (alike_request _ _ _ L). unfold reply_of. rewrite L. exact (K i).
Qed.

(** ** The answers that are due *)
Lemma due_well who jobs app w x rest : well who jobs w -> w_due w = x :: rest -> exists w',
  say_frames (length (octets_of (due_frame x))) who app (octets_of (due_frame x)) w = Some w' /\ well who jobs w'.
Proof.
  intros W E. pose proof (we_debts _ _ _ W) as DD. rewrite E in DD. inversion DD as [|? ? D0 D1]; subst.
  assert (Q : forall s os u co, streams s = streams_of w \/ (exists i, view (streams_of w) i <> Idle /\ streams s = write (streams_of w) i (view (streams_of w) i)) ->
     received s = received (w_snap w) -> os = [] \/ (exists i, os = [Control Local i Update]) -> u = w_flow w ->
     well who jobs (Watch s (w_seen w ++ os) u (w_ctl w) (w_in w) co (w_part_in w) None rest)).
  { intros s os u co Hs Hr Ho ->. apply (well_same who jobs w); unfold streams_of; cbn [w_ctl w_part_out w_snap w_flow w_part_in w_due w_seen]; auto.
    - exact (we_started _ _ _ W).
    - destruct Hs as [->|(i & N & ->)]; [reflexivity|]. intros j. destruct (Nat.eq_dec j i) as [->|Z0]; [apply write_here|now apply write_same].
    - destruct Hs as [->|(i & N & ->)]; [reflexivity|]. rewrite write_seen. now destruct (view (streams_of w) i).
    - exact (we_pending _ _ _ W).
    - intros d j. destruct Ho as [->|(i & ->)]; [now rewrite app_nil_r|]. apply project_other. discriminate.
    - unfold half. rewrite flat_map_app. destruct Ho as [->|(i & ->)]; cbn; apply app_nil_r.
    - intros i _. unfold owned. now rewrite Hr. }
  destruct x as [k|p|i n]; cbn [due_frame octets_of]; cbn [debt_ok] in D0.
  - eexists. split.
    + rewrite said_one by (try reflexivity; cbn; lia). eapply observe_says with (item := Some (0,Management)) (due := rest) (f := Other 0) (u := w_flow w); try reflexivity.
      * rewrite (we_free _ _ _ W). reflexivity.
      * unfold settle. cbn. rewrite E, (we_started _ _ _ W). reflexivity.
      * apply flow_quiet; reflexivity.
    + apply Q; auto.
  - assert (C : E.check 16384 (head_of 6 1 0 p) = None) by (unfold head_of; rewrite D0; reflexivity).
    eexists. split.
    + rewrite said_one by (trivial; try reflexivity; lia). eapply observe_says with (item := Some (0,Management)) (due := rest) (f := Other 0) (u := w_flow w); try reflexivity; try exact C.
      * rewrite (we_free _ _ _ W). reflexivity.
      * unfold settle. cbn [head_of E.kind Z.eqb Pos.eqb]. rewrite E, (we_started _ _ _ W), (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity.
      * apply flow_quiet; reflexivity.
    + apply Q; auto.
  - destruct D0 as (N & R & V). assert (C : E.check 16384 (head_of 8 0 (Z.of_nat i) (put32 n)) = None) by reflexivity.
    assert (X : exists os s, seen_as who Local (head_of 8 0 (Z.of_nat i) (put32 n)) (put32 n) (Some (i,Management)) (streams_of w) = Some os /\ goes who (w_snap w) os = Some s /\
      (streams s = streams_of w \/ (exists i, view (streams_of w) i <> Idle /\ streams s = write (streams_of w) i (view (streams_of w) i))) /\ received s = received (w_snap w) /\
      (os = [] \/ (exists i, os = [Control Local i Update]))).
    { unfold seen_as. cbn [head_of E.kind Z.eqb Pos.eqb remote andb orb]. rewrite ?orb_false_r. destruct (Nat.eqb_spec i 0) as [->|I0]; [exists [], (w_snap w); auto 6|].
      destruct V as [V|V]; [contradiction|]. assert (V' : view (streams_of w) i <> Idle) by (destruct V as [-> | ->]; discriminate).
      exists [Control Local i Update]. cbn [goes go]. fold (streams_of w). rewrite (book_ok who _ i Update (view (streams_of w) i)); [|lia|exact R|cbn [advance]; destruct V as [-> | ->]; reflexivity|contradiction].
      eexists. split; [reflexivity|]. split; [reflexivity|]. eauto 8. }
    destruct X as (os & s & X1 & X2 & X3 & X4 & X5).
    eexists. split.
    + rewrite said_one by (trivial; try reflexivity; try (cbn; lia)).
      eapply observe_says with (item := Some (i,Management)) (due := rest) (f := Other i) (os := os) (s := s) (u := w_flow w); try reflexivity; try exact X1; try exact X2.
      * cbn [head_of E.to_block E.kind E.sid]. now rewrite Nat2Z.id.
      * rewrite (we_free _ _ _ W). reflexivity.
      * unfold settle. cbn [head_of E.kind E.sid Z.eqb Pos.eqb remote negb andb]. rewrite E, (we_started _ _ _ W), Z.eqb_refl, put32_read, Z.eqb_refl by lia. reflexivity.
      * apply flow_quiet; reflexivity.
      * destruct X5 as [->|(k & ->)]; reflexivity.
      * destruct X5 as [->|(k & ->)]; reflexivity.
    + now apply Q.
Qed.

(** ** One more frame of a message *)
Lemma advance_live who s op t : advance who s Local op = Some t -> op <> Priority -> s <> HFH2Push.Closed.
Proof. intros A N ->. destruct op; try discriminate. now destruct N. Qed.
Section Post.
Variables (who : endpoint) (jobs : list job) (w : watch) (i : nat) (e : unit_event) (op : operation) (t : state) (u : D.sender) (ctx : HFHpack.context).
Hypothesis W : well who jobs w.
Hypothesis O : message_op e = Some op.
Hypothesis A : advance who (view (streams_of w) i) Local op = Some t.
Hypothesis R : 0 < i /\ (Z.of_nat i < 2147483648)%Z.
Hypothesis U1 : live_out t -> In i (D.sending u).
Hypothesis U2 : forall j, j <> i -> In j (D.sending (w_flow w)) -> In j (D.sending u).
Definition posted := Watch (advance_book (w_snap w) (write (streams_of w) i t)) (w_seen w ++ [Frame Local i e]) u (w_ctl w) (w_in w) ctx (w_part_in w) None [].
Lemma posted_here : view (streams_of posted) i = t.
Proof. apply write_here. Qed.
Lemma posted_view j : j <> i -> view (streams_of posted) j = view (streams_of w) j \/
  view (streams_of w) j = Idle /\ view (streams_of posted) j = HFH2Push.Closed /\ view (streams_of w) i = Idle /\ j < i.
Proof using Type. clear O A R U1 U2 W.
  intros N. destruct (write_view (streams_of w) i t j N) as [E|(E & F & G & H & _)]; [left; exact E|right].
  split; [exact E|]. split; [exact F|]. split; [|exact H]. now destruct (view (streams_of w) i).
Qed.
Lemma posted_live j : j <> i -> live_out (view (streams_of posted) j) -> view (streams_of posted) j = view (streams_of w) j.
Proof using Type. clear O A R U1 U2 W. intros N L. destruct (posted_view j N) as [E|(_ & E & _)]; [exact E|]. rewrite E in L. destruct L; discriminate. Qed.
Lemma posted_new : t <> Idle.
Proof using O A. clear R U1 U2 W. eapply never_idle; [exact O|exact A]. Qed.
Lemma posted_keeps j : view (streams_of w) j <> Idle -> view (streams_of posted) j <> Idle.
Proof using O A. clear R U1 U2 W.
  intros N. destruct (Nat.eq_dec j i) as [->|M]; [rewrite posted_here; exact posted_new|]. destruct (posted_view j M) as [-> |(_ & -> & _)]; [exact N|discriminate].
Qed.
Lemma posted_other d j : j <> i -> project j (half d (w_seen posted)) = project j (half d (w_seen w)).
Proof. intros N. cbn [posted w_seen]. rewrite project_snoc, (proj2 (Nat.eqb_neq _ _) N), andb_false_r. apply app_nil_r. Qed.
Lemma posted_remote j : project j (half Remote (w_seen posted)) = project j (half Remote (w_seen w)).
Proof. cbn [posted w_seen]. rewrite project_snoc. apply app_nil_r. Qed.
Lemma posted_local : project i (half Local (w_seen posted)) = project i (half Local (w_seen w)) ++ event_of e.
Proof. cbn [posted w_seen]. rewrite project_snoc, Nat.eqb_refl. reflexivity. Qed.
Lemma posted_seen j : In j (seen (streams_of posted)) <-> (In j (seen (streams_of w)) \/ j = i /\ view (streams_of w) i = Idle).
Proof using O A. clear R U1 U2 W.
  change (seen (streams_of posted)) with (if allocate (view (streams_of w) i) t then i :: seen (streams_of w) else seen (streams_of w)).
  assert (E : allocate (view (streams_of w) i) t = true <-> view (streams_of w) i = Idle).
  { pose proof posted_new. destruct (view (streams_of w) i); cbn; split; try discriminate; try reflexivity. destruct t; congruence. }
  destruct (allocate _ _); cbn [In]; split.
  - intros [<-|I]; [right; split; [reflexivity|now apply E]|now left].
  - intros [I|[-> _]]; auto.
  - auto.
  - intros [I|[_ I]]; [exact I|]. apply E in I. discriminate.
Qed.
Theorem posted_well : match who with Server => server_shape posted | Client => client_shape jobs posted end -> well who jobs posted.
Proof.
  intros K. pose proof posted_new as NI. constructor; [exact (we_started _ _ _ W)|reflexivity|..|exact K].
  - intros j V1 V2. destruct (Nat.eq_dec j i) as [->|N]; [exact R|]. destruct (posted_view j N) as [E|(_ & E & _)]; [|contradiction]. rewrite E in *. exact (we_range _ _ _ W _ V1 V2).
  - intros j L. destruct (Nat.eq_dec j i) as [->|N]; [apply U1; now rewrite posted_here in L|]. rewrite posted_live in L by assumption. apply U2; [exact N|]. exact (we_sends _ _ _ W _ L).
  - intros q Q Hq V. change (w_part_in w = Some q) in Q. assert (V' : view (streams_of w) (HFH2Frames.owner q) = Idle).
    { destruct (view (streams_of w) (HFH2Frames.owner q)) eqn:X; try reflexivity; exfalso; revert V; apply posted_keeps; rewrite X; discriminate. }
    apply U2; [|exact (we_pending _ _ _ W _ Q Hq V')]. intros X. rewrite X, posted_here in V. contradiction.
  - constructor.
  - intros j d V. assert (N : j <> i) by (intros ->; rewrite posted_here in V; contradiction). rewrite posted_other by exact N. apply (we_silent _ _ _ W).
    destruct (posted_view j N) as [E|(E & _)]; [now rewrite <- E|exact E].
  - intros j V1 V2. apply posted_seen. destruct (Nat.eq_dec j i) as [->|N].
    + destruct (view (streams_of w) i) eqn:X; try (now right); left; apply (we_seen _ _ _ W); rewrite X; try discriminate.
      revert A. cbn [advance]. destruct e as [[fin|id] fs|fin x n|]; try discriminate; injection O as <-; discriminate.
    + left. destruct (posted_view j N) as [E|(_ & E & _)]; [|contradiction]. rewrite E in *. exact (we_seen _ _ _ W _ V1 V2).
  - intros j X. apply posted_seen in X as [X|[-> _]]; [exact (we_low _ _ _ W _ X)|exact R].
  - intros j d X. apply posted_seen. destruct (Nat.eq_dec j i) as [->|N]; [|left; rewrite posted_other in X by exact N; exact (we_heard _ _ _ W _ _ X)].
    destruct (view (streams_of w) i) eqn:Y; try (now right); left; apply (we_seen _ _ _ W); rewrite Y; try discriminate.
    revert A. cbn [advance]. destruct e as [[fin|id] fs|fin x n|]; try discriminate; injection O as <-; discriminate.
Qed.
End Post.

(** ** The two kinds of frame *)
Definition fits_block (fs : list field) := forallb brief fs = true /\ length fs <= 63.
Lemma frame_fine ty fl i pl : 0 < i -> (Z.of_nat (length pl) <= 16384)%Z -> In (ty,fl) [(0,0);(0,1);(1,4);(1,5)]%Z -> E.check 16384 (head_of ty fl (Z.of_nat i) pl) = None.
Proof.
  intros I L K. unfold E.check. assert (S : E.stream_ok (head_of ty fl (Z.of_nat i) pl) = true /\ E.width (head_of ty fl (Z.of_nat i) pl) = true).
  { assert (Z1 : (Z.of_nat i =? 0)%Z = false) by (apply Z.eqb_neq; lia). unfold E.stream_ok, E.width, head_of. cbn [E.kind E.sid E.size].
    repeat (destruct K as [K|K]; [injection K as <- <-; cbn [Z.eqb]; rewrite Z1; split; [reflexivity|]; apply Z.leb_le; cbn; lia|]). destruct K. }
  destruct S as [-> ->]. cbn [negb orb]. cbn [head_of E.size]. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity.
Qed.
Lemma head_sent who app w i (fin : bool) fs op t : HFH2ControlSync.started (w_ctl w) = true -> w_part_out w = None ->
  0 < i /\ (Z.of_nat i < 2147483648)%Z -> fits_block fs -> op = Headers fin -> advance who (view (streams_of w) i) Local op = Some t ->
  (view (streams_of w) i = Idle -> in_order who (streams_of w) i /\ received (w_snap w) = None /\ ~ In i (D.used (w_flow w))) ->
  (view (streams_of w) i <> Idle -> In i (D.sending (w_flow w))) -> w_due w = [] ->
  sent_section who fs = true ->
  (forall u ctx, judges who app (w_snap (posted w i (Fields (HFH2Frames.Headers fin) fs) t u ctx)) (w_seen (posted w i (Fields (HFH2Frames.Headers fin) fs) t u ctx)) [Frame Local i (Fields (HFH2Frames.Headers fin) fs)] = true) ->
  exists u ctx, say_frames (length (octets_of (heading (w_out w) fin i fs))) who app (octets_of (heading (w_out w) fin i fs)) w = Some (posted w i (Fields (HFH2Frames.Headers fin) fs) t u ctx) /\
    (fin = false -> In i (D.sending u)) /\ (forall j, j <> i -> In j (D.sending (w_flow w)) -> In j (D.sending u)) /\
    D.used u = (if idle (streams_of w) i then [i] else []) ++ D.used (w_flow w).
Proof.
  intros S P [R0 R1] [B L] -> A Id Sn Du K J. set (pl := put_fields (w_out w) fs).
  destruct (block_read (w_out w) fs B) as (ctx & Rd & _).
  assert (Z0 : (Z.of_nat (length pl) <= 16384)%Z) by (pose proof (put_fields_size (w_out w) fs 63 B L) as X; fold pl in X; lia).
  assert (F : exists u, D.run (w_flow w) (opens (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) (streams_of w) ++ [D.Frame D.Out (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) pl]) = D.Fine u /\
    (fin = false -> In i (D.sending u)) /\ (forall j, j <> i -> In j (D.sending (w_flow w)) -> In j (D.sending u)) /\ D.used u = (if idle (streams_of w) i then [i] else []) ++ D.used (w_flow w)).
  { unfold opens. cbn [head_of E.kind E.sid Z.eqb Pos.eqb andb]. rewrite Nat2Z.id. destruct (idle (streams_of w) i) eqn:V.
    - assert (V' : view (streams_of w) i = Idle) by (unfold idle in V; now destruct (view (streams_of w) i)). destruct (Id V') as (_ & _ & N).
      destruct (flow_open (w_flow w) i fin pl ltac:(lia) N) as (u & A1 & A2 & A3 & A4). exists u. auto.
    - assert (V' : view (streams_of w) i <> Idle) by (intros X; unfold idle in V; now rewrite X in V).
      destruct (flow_head (w_flow w) i fin pl) as (u & A1 & A2 & A3). exists u. split; [exact A1|]. split; [intros Q; apply A3; auto|]. split; [intros j N; apply A3; auto|exact A2]. }
  destruct F as (u & F & F1 & F2 & F3). exists u, ctx. split; [|auto].
  cbn [heading octets_of]. fold pl. unfold posted. rewrite <- Du.
  assert (Ck : E.check 16384 (head_of 1 (if fin then 5 else 4) (Z.of_nat i) pl) = None).
  { apply frame_fine; [lia..|]. destruct fin; cbn; auto. }
  eapply speak with (t := t) (op := Headers fin) (f := HFH2Frames.First i (HFH2Frames.Headers fin) true pl); try eassumption.
  - now right.
  - destruct fin; lia.
  - destruct fin; reflexivity.
  - cbn [head_of E.to_block E.kind E.sid Z.eqb Pos.eqb]. rewrite Nat2Z.id. destruct fin; reflexivity.
  - cbn [HFH2Frames.step]. destruct i as [|i]; [lia|]. unfold HFH2Frames.block. fold pl in Rd. rewrite Rd. reflexivity.
  - reflexivity.
  - intros V. destruct (Id V) as (X & Y & _). auto.
  - exact (J u ctx).
Qed.
Lemma data_sent who app w i (fin : bool) d t : HFH2ControlSync.started (w_ctl w) = true -> w_part_out w = None ->
  0 < i /\ (Z.of_nat i < 2147483648)%Z -> d <> [] -> length d <= room w i -> D.mark (w_flow w) i = false ->
  advance who (view (streams_of w) i) Local (Data fin) = Some t -> view (streams_of w) i <> Idle -> In i (D.sending (w_flow w)) -> w_due w = [] ->
  (forall u ctx, judges who app (w_snap (posted w i (Payload fin d (length d)) t u ctx)) (w_seen (posted w i (Payload fin d (length d)) t u ctx)) [Frame Local i (Payload fin d (length d))] = true) ->
  exists u ctx, say_frames (length (octets_of (0, if fin then 1 else 0, Z.of_nat i, d)%Z)) who app (octets_of (0, if fin then 1 else 0, Z.of_nat i, d)%Z) w = Some (posted w i (Payload fin d (length d)) t u ctx) /\
    (fin = false -> In i (D.sending u)) /\ (forall j, j <> i -> In j (D.sending (w_flow w)) -> In j (D.sending u)) /\ D.used u = D.used (w_flow w).
Proof.
  intros S P [R0 R1] N L M A V Sn Du J. unfold room in L. assert (L0 : 0 < length d) by (destruct d; [now destruct N|cbn; lia]).
  assert (Z0 : (Z.of_nat (length d) <= 16384)%Z) by lia.
  destruct (flow_data (w_flow w) i fin d ltac:(lia) Sn M N ltac:(lia) ltac:(lia)) as (u & F & F1 & F2). exists u, (w_out w).
  split; [|split; [intros Q; apply F2; auto|split; [intros j K; apply F2; auto|exact F1]]].
  cbn [octets_of]. unfold posted. rewrite <- Du.
  eapply speak with (t := t) (op := Data fin) (f := HFH2Frames.Data i fin false d); try eassumption.
  - now left.
  - destruct fin; lia.
  - destruct fin; reflexivity.
  - apply frame_fine; [lia..|]. destruct fin; cbn; auto.
  - cbn [head_of E.to_block E.kind E.sid Z.eqb Pos.eqb]. rewrite Nat2Z.id. destruct fin; reflexivity.
  - cbn [HFH2Frames.step]. destruct i as [|i]; [lia|]. destruct fin; reflexivity.
  - destruct fin; reflexivity.
  - contradiction.
  - exact (J u (w_out w)).
  - reflexivity.
Qed.

(** ** The next piece of the server *)
Lemma first_some {A} (f : A -> option out) l y : first_of f l = Some y -> exists a x b, l = a ++ x :: b /\ f x = Some y /\ forall z, In z a -> f z = None.
Proof.
  induction l as [|x l IH]; [discriminate|]. cbn [first_of]. destruct (f x) as [z|] eqn:F.
  - intros [= <-]. exists [], x, l. split; [reflexivity|]. split; [exact F|intros z' []].
  - intros H. destruct (IH H) as (a & x' & b & -> & E & N). exists (x :: a), x', b. split; [reflexivity|]. split; [exact E|]. intros z [<-|I]; auto.
Qed.
Lemma skim_interim infos tail : interim_only infos -> skim (infos ++ tail) = skim tail.
Proof. intros [-> | ->]; reflexivity. Qed.
Lemma body_interim infos : interim_only infos -> body infos = [].
Proof. intros [-> | ->]; reflexivity. Qed.
Lemma skim_final (fin : bool) fs c l : field_values (HFUri.B ":status") fs = [c] -> 200 <= decimal_value c -> skim (Head fin fs :: l) = Head fin fs :: l.
Proof.
  intros V C. cbn [skim]. destruct fin; [reflexivity|]. rewrite V. cbn [only]. rewrite (proj2 (Nat.ltb_ge _ _)) by exact C. rewrite andb_false_r. cbn [andb]. reflexivity.
Qed.
(** The whole answer. *)
Lemma answered m r (cs : list bytes) d : fitting m r -> tunnel m (rsp_status r) = false -> rsp_body r = List.concat cs ++ d ->
  forall es, (es = Head false (section_of r) :: map (Chunk false) cs ++ [Chunk true d] \/ rsp_body r = [] /\ es = [Head true (section_of r)]) ->
  no_body m (rsp_status r) = false \/ rsp_body r = [] -> replied m es = true /\ body es = rsp_body r /\ head_fields es = section_of r.
Proof.
  intros [S [V1 V2] _ [C1 C2] N F] T B es Es K.
  assert (Bd : body es = rsp_body r).
  { destruct Es as [->|[E ->]]; [|now rewrite E]. change (body (map (Chunk false) cs ++ [Chunk true d]) = rsp_body r). rewrite body_app, body_chunks, B. cbn. now rewrite app_nil_r. }
  assert (Hd : head_fields es = section_of r) by (destruct Es as [->|[_ ->]]; reflexivity). split; [|auto].
  unfold replied. rewrite Hd, V1. cbn [only]. rewrite V2.
  assert (Q : forall l, (l = map (Chunk false) cs ++ [Chunk true d] \/ rsp_body r = [] /\ l = []) -> headless l = true).
  { intros l [->|[_ ->]]; [|reflexivity]. unfold headless. rewrite forallb_app. apply andb_true_iff. split; [apply forallb_forall; intros x X; apply in_map_iff in X as (? & <- & _); reflexivity|reflexivity]. }
  assert (G : exists fin l, es = Head fin (section_of r) :: l /\ closes ResponseTrailer fin l = true /\ headless l = true /\ body l = rsp_body r).
  { destruct Es as [->|[E ->]]; do 2 eexists; (split; [reflexivity|]).
    - split; [apply finishes_chunks|]. split; [apply Q; auto|exact Bd].
    - split; [reflexivity|]. split; [reflexivity|now rewrite E]. }
  destruct G as (fin & l & -> & G1 & G2 & G3). cbn [responded]. rewrite S, (proj2 (Nat.leb_le _ _) C1), T, G1, G2, G3. cbn [andb negb]. rewrite orb_true_r. cbn [andb].
  destruct (no_body m (rsp_status r)) eqn:NB; [now rewrite (N eq_refl)|]. apply F; [reflexivity|now rewrite G3].
Qed.

Lemma judged_frame who app s os i e :
  (half_heard (streams s) i = true \/ shut (streams s) i = true -> RefH2Watch.sound who i os = true /\ owned who s i = true) ->
  (shut (streams s) i = true -> judged who app i os = true) -> judges who app s os [Frame Local i e] = true.
Proof.
  intros A B. cbn [judges forallb]. rewrite andb_true_r. apply andb_true_iff. split.
  - destruct (half_heard _ _ || shut _ _) eqn:Q; [|reflexivity]. apply orb_true_iff in Q. destruct (A Q) as [-> ->]. reflexivity.
  - destruct (shut _ _) eqn:Q; [|reflexivity]. now rewrite B.
Qed.
Lemma server_posted w i e t u ctx : server_shape w -> view (streams_of w) i <> Idle ->
  (live_out t -> (t = HalfRemote -> RefH2Watch.sound Server i (w_seen w) = true) /\ exists infos tail, reply_of Server i (w_seen w) ++ event_of e = infos ++ tail /\ interim_only infos /\
     (tail = [] \/ (t = HalfRemote \/ is_connect (head_fields (request_of Server i (w_seen w))) = true) /\ begun (section_of (answer_at w i)) (rsp_body (answer_at w i)) tail)) -> server_shape (posted w i e t u ctx).
Proof.
  intros S V A j. unfold ripe. destruct (Nat.eq_dec j i) as [->|N].
  - rewrite posted_here. unfold RefH2Watch.sound, answer_at, request_of, reply_of. cbn [asking replying]. rewrite !posted_remote, !posted_local. exact A.
  - destruct (posted_view w i e t u ctx j N) as [E|(_ & _ & E & _)]; [|contradiction]. rewrite E.
    unfold RefH2Watch.sound, answer_at, request_of, reply_of. cbn [asking replying]. rewrite !posted_remote, !posted_other by exact N. exact (S j).
Qed.
Lemma sound_method w i : RefH2Watch.sound Server i (w_seen w) = true -> exists m, field_values (HFUri.B ":method") (head_fields (request_of Server i (w_seen w))) = [m] /\
  taken Server m (request_of Server i (w_seen w)) = true.
Proof.
  unfold RefH2Watch.sound. destruct (field_values _ _) as [|m [|]]; cbn [only]; try discriminate. intros R. exists m. auto.
Qed.
Lemma connect_method fs : is_connect fs = true -> field_values (HFUri.B ":method") fs = [s_CONNECT].
Proof. unfold is_connect, the. destruct (field_values _ _) as [|m [|]]; intros H; try discriminate H. apply bytes_eqb_eq in H. now subst. Qed.
Lemma origin_fits fs b es : body es = rsp_body (decide fs b) -> head_fields es = section_of (decide fs b) -> origin fs b (head_fields es) (body es) = true.
Proof. intros -> ->. unfold origin. cbv zeta. now rewrite (proj2 (fields_eqb_eq _ _) eq_refl), (proj2 (bytes_eqb_eq _ _) eq_refl). Qed.
(** Where the server's side of the stream goes with a frame. *)
Definition onward s (fin : bool) := match s with Open => if fin then HalfLocal else Open | _ => if fin then HFH2Push.Closed else HalfRemote end.
Lemma answer_said jobs w i f : well Server jobs w -> w_due w = [] -> live_out (view (streams_of w) i) -> ripe w i -> answer_piece w i = Some f ->
  exists w', say_frames (length (octets_of f)) Server origin (octets_of f) w = Some w' /\ well Server jobs w'.
Proof.
  intros W Du Lo Rd E. unfold answer_piece in E. destruct (we_shape _ _ _ W i Lo) as (Sd & infos & tail & Rp & In & Tl).
  assert (M : exists m, field_values (HFUri.B ":method") (head_fields (request_of Server i (w_seen w))) = [m]).
  { destruct Rd as [X|X]; [destruct (sound_method _ _ (Sd X)) as (m & M & _); eauto|eexists; exact (connect_method _ X)]. }
  destruct M as (m & M1).
  set (r := answer_at w i) in *. destruct (decided _ (body (request_of Server i (w_seen w))) _ M1) as (Ft & Tn & _). change (decide _ _) with r in Ft, Tn.
  assert (Ni : view (streams_of w) i <> Idle) by (destruct Lo as [-> | ->]; discriminate).
  assert (R : 0 < i /\ (Z.of_nat i < 2147483648)%Z) by (apply (we_range _ _ _ W); destruct Lo as [-> | ->]; discriminate).
  assert (Sn : List.In i (D.sending (w_flow w))) by (apply (we_sends _ _ _ W); exact Lo).
  rewrite Rp, (skim_interim _ _ In) in E. change (decide (head_fields (request_of Server i (w_seen w))) (body (request_of Server i (w_seen w)))) with r in E.
  destruct (ft_status _ _ Ft) as [V1 V2]. destruct (ft_code _ _ Ft) as [V3 V4].
  assert (Adv : forall fin op, op = Headers fin \/ op = Data fin -> advance Server (view (streams_of w) i) Local op = Some (onward (view (streams_of w) i) fin)).
  { intros fin op X. destruct Lo as [-> | ->], X as [-> | ->], fin; reflexivity. }
  assert (On : forall fin, onward (view (streams_of w) i) fin = HalfRemote \/ onward (view (streams_of w) i) fin = HFH2Push.Closed -> view (streams_of w) i = HalfRemote).
  { intros fin X. destruct Lo as [V|V]; rewrite V in *; [|reflexivity]. destruct fin, X; discriminate. }
  assert (Lv : forall fin, live_out (onward (view (streams_of w) i) fin) -> fin = false) by (intros fin X; destruct Lo as [V|V]; rewrite V in X; destruct fin; [destruct X; discriminate|reflexivity|destruct X; discriminate|reflexivity]).
  assert (Ok : forall e fin u ctx, (fin = true -> skim (tail ++ event_of e) = tail ++ event_of e /\ 
      replied m (tail ++ event_of e) = true /\ body (tail ++ event_of e) = rsp_body r /\ head_fields (tail ++ event_of e) = section_of r) ->
      let t := onward (view (streams_of w) i) fin in judges Server origin (w_snap (posted w i e t u ctx)) (w_seen (posted w i e t u ctx)) [Frame Local i e] = true).
  { intros e fin u ctx K t. apply judged_frame; unfold half_heard, shut; fold (streams_of (posted w i e t u ctx)); rewrite posted_here.
    - intros X. assert (V : view (streams_of w) i = HalfRemote) by (apply (On fin); fold t; destruct t, X; try discriminate; auto).
      split; [|reflexivity]. unfold RefH2Watch.sound, request_of. cbn [asking]. rewrite posted_remote. exact (Sd V).
    - intros X. assert (T : t = HFH2Push.Closed) by (now destruct t). pose proof (On fin (or_intror T)) as V. assert (fin = true) as -> by (unfold t in T; rewrite V in T; destruct fin; [reflexivity|discriminate]).
      destruct (K eq_refl) as (K0 & K1 & K2 & K3). destruct (sound_method _ _ (Sd V)) as (m' & M' & M2). assert (m' = m) as -> by congruence.
      unfold judged, answer_of, request_of, reply_of. cbn [asking replying]. rewrite posted_remote, posted_local.
      change (project i (half Local (w_seen w))) with (reply_of Server i (w_seen w)). rewrite Rp, <- app_assoc, (skim_interim _ _ In), K0.
      change (project i (half Remote (w_seen w))) with (request_of Server i (w_seen w)). rewrite M1. cbn [only]. rewrite M2, K1. cbn [andb]. now apply origin_fits. }
  assert (Rd' : forall fin, live_out (onward (view (streams_of w) i) fin) -> onward (view (streams_of w) i) fin = HalfRemote \/ is_connect (head_fields (request_of Server i (w_seen w))) = true).
  { intros fin X. rewrite (Lv _ X). destruct Rd as [Y|Y]; [left; now rewrite Y|now right]. }
  destruct Tl as [->|(_ & cs & more & -> & Bd & Mo)].
  - cbn [skim] in E. injection E as <-. set (fin := is_nil (rsp_body r)).
    destruct (head_sent Server origin w i fin (section_of r) (Headers fin) (onward (view (streams_of w) i) fin)) as (u & ctx & A & B & C & _);
      [exact (we_started _ _ _ W)|exact (we_free _ _ _ W)|exact R|split; [exact (proj1 (ft_brief _ _ Ft))|pose proof (proj2 (ft_brief _ _ Ft)); lia]|reflexivity|auto|contradiction|auto|exact Du| | |].
    { unfold sent_section. rewrite V1. cbn [only]. rewrite V2. exact (ft_section _ _ Ft). }
    { intros u ctx. apply Ok. intros Fn. assert (N : rsp_body r = []) by (unfold fin in Fn; now destruct (rsp_body r)). rewrite Fn.
      split; [apply (skim_final _ _ _ _ V1); now rewrite V2|]. apply (answered m r [] []); auto. }
    eexists. split; [exact A|]. eapply posted_well with (op := Headers fin); try eassumption; try reflexivity; auto.
    apply server_posted; [exact (we_shape _ _ _ W)|exact Ni|]. intros L. split; [intros X; apply Sd, (On fin); auto|]. pose proof (Lv _ L) as Fn.
    exists infos, [Head false (section_of r)]. rewrite Rp, app_nil_r. split; [now rewrite Fn|]. split; [exact In|]. right. split; [exact (Rd' _ L)|].
    exists [], (rsp_body r). split; [reflexivity|]. split; [reflexivity|]. intros X. unfold fin in Fn. now rewrite X in Fn.
  - rewrite (skim_final false _ _ _ V1) in E by now rewrite V2. unfold chunk in E. destruct (_ || _) eqn:Q; [discriminate|]. apply orb_false_iff in Q as [Mk Rm]. apply Nat.eqb_neq in Rm.
    assert (Sk : skipn (length (body (infos ++ Head false (section_of r) :: map (Chunk false) cs))) (rsp_body r) = more).
    { rewrite body_app, (body_interim _ In). change (body (Head false (section_of r) :: map (Chunk false) cs)) with (body (map (Chunk false) cs)). rewrite body_chunks, Bd. cbn [Datatypes.app].
      rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite Sk in E. set (d := firstn (room w i) more) in E. set (fin := length more <=? room w i) in E.
    assert (Ld : length d <= room w i) by (unfold d; rewrite length_firstn; lia).
    assert (Nd : d <> []) by (unfold d; destruct more; [now destruct Mo|]; destruct (room w i); [now destruct Rm|discriminate]).
    injection E as <-.
    destruct (data_sent Server origin w i fin d (onward (view (streams_of w) i) fin)) as (u & ctx & A & B & C & _);
      [exact (we_started _ _ _ W)|exact (we_free _ _ _ W)|exact R|exact Nd|exact Ld|exact Mk|auto|exact Ni|exact Sn|exact Du| |].
    { intros u ctx. apply Ok. intros Fn. rewrite Fn. assert (N : d = more) by (unfold d; apply firstn_all2; now apply Nat.leb_le).
      split; [apply (skim_final _ _ _ _ V1); now rewrite V2|]. apply (answered m r cs d); auto; [now rewrite N|].
      destruct (no_body m (rsp_status r)) eqn:NB; [|now left]. right. exact (ft_none _ _ Ft NB). }
    eexists. split; [exact A|]. eapply posted_well with (op := Data fin); try eassumption; try reflexivity; auto.
    apply server_posted; [exact (we_shape _ _ _ W)|exact Ni|]. intros L. split; [intros X; apply Sd, (On fin); auto|]. pose proof (Lv _ L) as Fn.
    exists infos, (Head false (section_of r) :: map (Chunk false) (cs ++ [d])). rewrite Rp. split; [rewrite <- app_assoc, map_app, Fn; reflexivity|]. split; [exact In|]. right. split; [exact (Rd' _ L)|].
    exists (cs ++ [d]), (skipn (room w i) more). split; [reflexivity|]. split; [rewrite concat_app; cbn [List.concat]; rewrite app_nil_r, <- app_assoc; unfold d; now rewrite firstn_skipn|].
    intros X. apply (f_equal (@length _)) in X. rewrite length_skipn in X. apply Nat.leb_gt in Fn. cbn in X. lia.
Qed.
Theorem server_said jobs w i f : well Server jobs w -> w_due w = [] -> server_piece w i = Some f ->
  exists w', say_frames (length (octets_of f)) Server origin (octets_of f) w = Some w' /\ well Server jobs w'.
Proof.
  intros W Du E. unfold server_piece in E. pose proof (we_shape _ _ _ W i) as S1.
  destruct (view (streams_of w) i) eqn:V; try discriminate.
  - destruct (is_connect _) eqn:Cn; [apply (answer_said _ _ i f W Du); [left; exact V|right; exact Cn|exact E]|].
    destruct (awaits _ && is_nil_list _) eqn:Q; [|discriminate]. injection E as <-. apply andb_true_iff in Q as [_ Q].
    destruct (reply_of Server i (w_seen w)) eqn:Rp; [|discriminate].
    assert (R : 0 < i /\ (Z.of_nat i < 2147483648)%Z) by (apply (we_range _ _ _ W); rewrite V; discriminate).
    assert (Sn : In i (D.sending (w_flow w))) by (apply (we_sends _ _ _ W); left; exact V).
    destruct (head_sent Server origin w i false go_ahead (Headers false) Open) as (u & ctx & A & B & C & _);
      [exact (we_started _ _ _ W)|exact (we_free _ _ _ W)|exact R|split; [reflexivity|cbn; lia]|reflexivity|rewrite V; reflexivity|rewrite V; discriminate|auto|exact Du|reflexivity| |].
    { intros u ctx. apply judged_frame; unfold half_heard, shut; fold (streams_of (posted w i (Fields (HFH2Frames.Headers false) go_ahead) Open u ctx)); rewrite posted_here; [intros [X|X]; discriminate|discriminate]. }
    eexists. split; [exact A|]. eapply posted_well with (op := Headers false); try eassumption; try reflexivity; auto.
    + rewrite V. reflexivity.
    + apply server_posted; [exact (we_shape _ _ _ W)|rewrite V; discriminate|]. intros _. split; [discriminate|]. exists [Head false go_ahead], []. rewrite Rp. split; [reflexivity|]. split; [now right|now left].
  - apply (answer_said _ _ i f W Du); [right; exact V|left; exact V|exact E].
Qed.

(** ** The next piece of the client *)
Lemma numbered_in jobs : forall s i j, In (i,j) (RefH2.numbered s jobs) -> In j jobs /\ s <= i /\ i < s + 2 * length jobs /\ Nat.even i = Nat.even s.
Proof.
  induction jobs as [|x jobs IH]; intros s i j I; [destruct I|]. cbn [RefH2.numbered In length] in *. destruct I as [[= <- <-]|I]; [repeat split; auto; lia|].
  destruct (IH _ _ _ I) as (A & B & C & D0). repeat split; auto; try lia. rewrite D0, Nat.even_add. now destruct (Nat.even s).
Qed.
Lemma numbered_one jobs : forall s i j k, In (i,j) (RefH2.numbered s jobs) -> In (i,k) (RefH2.numbered s jobs) -> j = k.
Proof.
  induction jobs as [|x jobs IH]; intros s i j k I J; [destruct I|]. cbn [RefH2.numbered In] in *. destruct I as [[= <- <-]|I], J as [[= A]|J]; try congruence.
  - apply numbered_in in J. lia.
  - subst. apply numbered_in in I. lia.
  - eauto.
Qed.
Lemma numbered_split jobs : forall s a i j b, RefH2.numbered s jobs = a ++ (i,j) :: b -> forall k l, In (k,l) (RefH2.numbered s jobs) -> k < i -> In (k,l) a.
Proof.
  induction jobs as [|x jobs IH]; intros s a i j b E k l I L; [destruct I|]. cbn [RefH2.numbered] in *. destruct a as [|y a].
  - injection E as -> -> _. destruct I as [[= <- <-]|I]; [lia|]. apply numbered_in in I. lia.
  - injection E as E1 E2. subst y. destruct I as [<-|I]; [now left|]. right. eapply IH; eauto.
Qed.
Lemma asked_method j : field_values (HFUri.B ":method") (ask_fields j) = [let '(m,_,_,_) := j in m] /\ length (ask_fields j) <= 5.
Proof. destruct j as [[[m a] p] b]. unfold ask_fields. destruct (_ || _); split; (reflexivity || cbn; lia). Qed.
Lemma client_posted jobs w i j e op t u ctx : client_shape jobs w -> In (i,j) (RefH2.numbered 1 jobs) ->
  message_op e = Some op -> advance Client (view (streams_of w) i) Local op = Some t ->
  (live_out t -> begun (ask_fields j) (content_of j) (request_of Client i (w_seen w) ++ event_of e)) ->
  (exists f l, request_of Client i (w_seen w) ++ event_of e = Head f (ask_fields j) :: l) ->
  (begun (ask_fields j) (content_of j) (request_of Client i (w_seen w) ++ event_of e) \/ whole (ask_fields j) (content_of j) (request_of Client i (w_seen w) ++ event_of e)) ->
  (t = HalfRemote -> view (streams_of w) i = HalfRemote /\ request_of Client i (w_seen w) <> []) ->
  (view (streams_of w) i = Idle -> forall k l, In (k,l) (RefH2.numbered 1 jobs) -> k < i -> view (streams_of w) k <> Idle) ->
  (forall k, In k (D.used u) -> k = i \/ In k (D.used (w_flow w))) -> client_shape jobs (posted w i e t u ctx).
Proof.
  intros [K1 K2 K3 K4 K5 K0 K6 K7 K8 K9] I O A B H Sc R F U. pose proof (posted_keeps _ w i e _ t u ctx O A) as Kp.
  pose proof (posted_new _ w i e _ t O A) as NI.
  constructor.
  - intros k l Ik L. destruct (Nat.eq_dec k i) as [->|N].
    + rewrite posted_here in L. rewrite (numbered_one _ _ _ _ _ Ik I). unfold request_of. cbn [asking]. rewrite posted_local. auto.
    + rewrite posted_live in L by assumption. unfold request_of. cbn [asking]. rewrite posted_other by assumption. exact (K1 _ _ Ik L).
  - intros k x X. cbn [posted w_seen] in X. unfold half in X. rewrite flat_map_app in X. apply in_app_or in X as [X|[X|[]]]; [exact (K2 _ _ X)|]. injection X as <- _. eauto.
  - intros k l Ik. unfold request_of. cbn [asking]. destruct (Nat.eq_dec k i) as [->|N].
    + rewrite (numbered_one _ _ _ _ _ Ik I), posted_local. auto.
    + rewrite posted_other by assumption. exact (K3 _ _ Ik).
  - intros k V. unfold RefH2Watch.sound, answer_of, request_of, reply_of, owned. cbn [asking replying]. rewrite posted_remote. destruct (Nat.eq_dec k i) as [->|N].
    + rewrite posted_here in V. destruct (R V) as [V' Q]. rewrite posted_local. specialize (K4 _ V'). unfold RefH2Watch.sound, answer_of, request_of, reply_of, owned in K4, Q. cbn [asking replying] in K4, Q.
      replace (head_fields (project i (half Local (w_seen w)) ++ event_of e)) with (head_fields (project i (half Local (w_seen w)))); [exact K4|].
      destruct (project i (half Local (w_seen w))) as [|[] ?]; [now destruct Q|reflexivity..].
    + rewrite posted_live in V by (try assumption; right; assumption). rewrite posted_other by assumption. exact (K4 _ V).
  - intros k X. apply (posted_seen _ w i e _ t u ctx O A) in X as [X|[-> _]]; eauto.
  - intros k X. apply (posted_seen _ w i e _ t u ctx O A) in X as [X|[-> _]]; [auto|]. now rewrite posted_here.
  - intros k l k' l' Ik Ik' L V. destruct (Nat.eq_dec k' i) as [->|N].
    + destruct (view (streams_of w) i) eqn:X; try (apply Kp; eapply (K6 k l i j); eauto; rewrite X; discriminate). apply Kp. exact (F eq_refl _ _ Ik L).
    + destruct (posted_view w i e t u ctx k' N) as [E|(E1 & _ & E2 & E3)].
      * rewrite E in V. apply Kp. eauto.
      * destruct (F E2 _ _ Ik' E3 E1).
  - intros k X. destruct (U _ X) as [->|Y]; [now rewrite posted_here|]. apply Kp. auto.
  - intros k l Ik V. unfold request_of. cbn [asking]. destruct (Nat.eq_dec k i) as [->|N].
    + rewrite posted_local. destruct H as (f & l' & H). unfold request_of in H. cbn [asking] in H. rewrite H. discriminate.
    + rewrite posted_other by exact N. destruct (posted_view w i e t u ctx k N) as [E|(E1 & _ & E2 & E3)]; [rewrite E in V; exact (K8 _ _ Ik V)|destruct (F E2 _ _ Ik E3 E1)].
  - intros k l Ik. unfold request_of. cbn [asking]. destruct (Nat.eq_dec k i) as [->|N].
    + rewrite posted_local, (numbered_one _ _ _ _ _ Ik I). right. exact Sc.
    + rewrite posted_other by exact N. exact (K9 _ _ Ik).
Qed.
Theorem client_said app jobs w f : forallb job_ok jobs = true -> (Z.of_nat (length jobs) < 1073741824)%Z -> (forall a b c d, app a b c d = true) ->
  well Client jobs w -> w_due w = [] -> first_of (client_piece w) (RefH2.numbered 1 jobs) = Some f ->
  exists w', say_frames (length (octets_of f)) Client app (octets_of f) w = Some w' /\ well Client jobs w'.
Proof.
  intros Jo Sz Ap W Du E. apply first_some in E as (a0 & [i j] & b0 & Sp & E & Before). assert (I : In (i,j) (RefH2.numbered 1 jobs)) by (rewrite Sp; apply in_or_app; right; now left).
  pose proof (numbered_split _ _ _ _ _ _ Sp) as Ord. destruct (numbered_in _ _ _ _ I) as (Ij & I1 & I2 & I3).
  assert (R : 0 < i /\ (Z.of_nat i < 2147483648)%Z). { clear - I1 I2 Sz. unfold job in *. lia. }
  rewrite forallb_forall in Jo. specialize (Jo _ Ij). pose proof (we_shape _ _ _ W) as Sh. cbn iota in Sh. destruct (asked_method j) as [Am Al].
  destruct j as [[[m a] p] b]. cbn iota in Am. unfold job_ok in Jo. cbv zeta in Jo. rewrite !andb_true_iff in Jo. destruct Jo as [[[[_ Js] Jc] Jb] _]. apply negb_true_iff in Jc.
  unfold client_piece in E. set (fs := ask_fields (m,a,p,b)) in *.
  assert (M : forall e t u ctx, (view (streams_of (posted w i e t u ctx)) i = Open \/ view (streams_of (posted w i e t u ctx)) i = HalfLocal) ->
     judges Client app (w_snap (posted w i e t u ctx)) (w_seen (posted w i e t u ctx)) [Frame Local i e] = true).
  { intros e t u ctx V. apply judged_frame; unfold half_heard, shut; fold (streams_of (posted w i e t u ctx)); destruct V as [-> | ->]; (intros [X|X]; discriminate X) || (intros X; discriminate X). }
  assert (More : live_out (view (streams_of w) i) -> (if disowned w i then None else chunk w i (skipn (length (body (request_of Client i (w_seen w)))) b)) = Some f ->
    exists w', say_frames (length (octets_of f)) Client app (octets_of f) w = Some w' /\ well Client jobs w').
  { clear E. intros L E. destruct (disowned w i) eqn:Ds; [discriminate|]. unfold disowned in Ds. apply negb_false_iff in Ds.
    assert (Vi : view (streams_of w) i <> Idle /\ view (streams_of w) i <> HFH2Push.Closed) by (destruct L as [-> | ->]; split; discriminate). destruct Vi as [Vi Vc].
    pose proof (we_sends _ _ _ W _ L) as Sn. destruct (cs_part _ _ Sh _ _ I L) as (cs & more & Rq & Bd & Mm). fold fs in Rq. cbn [content_of snd] in Bd.
    unfold chunk in E. destruct (_ || _) eqn:Q; [discriminate|]. apply orb_false_iff in Q as [Mk Rm]. apply Nat.eqb_neq in Rm.
    assert (Sk : skipn (length (body (request_of Client i (w_seen w)))) b = more).
    { rewrite Rq. change (body (Head false fs :: map (Chunk false) cs)) with (body (map (Chunk false) cs)). rewrite body_chunks, Bd, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    rewrite Sk in E. set (d := firstn (room w i) more) in E. set (fin := length more <=? room w i) in E.
    assert (Ld : length d <= room w i) by (unfold d; rewrite length_firstn; lia).
    assert (Nd : d <> []) by (unfold d; destruct more; [now destruct Mm|]; destruct (room w i); [now destruct Rm|discriminate]).
    injection E as <-. set (t := if fin then match view (streams_of w) i with Open => HalfLocal | _ => HFH2Push.Closed end else view (streams_of w) i).
    assert (At : advance Client (view (streams_of w) i) Local (Data fin) = Some t) by (unfold t; destruct L as [-> | ->]; destruct fin; reflexivity).
    assert (Hd : forall e, exists l, request_of Client i (w_seen w) ++ event_of e = Head false fs :: l) by (intros e; rewrite Rq; eexists; reflexivity).
    assert (Hr : view (streams_of w) i = HalfRemote -> RefH2Watch.sound Client i (w_seen w) = true) by (intros X; apply (cs_heard _ _ Sh _ X)).
    destruct (data_sent Client app w i fin d t) as (u & ctx & A & B & C & U);
      [exact (we_started _ _ _ W)|exact (we_free _ _ _ W)|exact R|exact Nd|exact Ld|exact Mk|exact At|exact Vi|exact Sn|exact Du| |].
    { intros u ctx. set (e := Payload fin d (length d)). destruct L as [L|L].
      - apply M. rewrite posted_here. unfold t. rewrite L. destruct fin; auto.
      - assert (S' : forall t, RefH2Watch.sound Client i (w_seen (posted w i e t u ctx)) = true).
        { intros t'. specialize (Hr L). unfold RefH2Watch.sound, answer_of, request_of, reply_of in *. cbn [asking replying] in *. rewrite posted_local, posted_remote.
          rewrite Rq in *. exact Hr. }
        apply judged_frame; [intros _; split; [apply S'|exact Ds]|]. unfold shut. fold (streams_of (posted w i e t u ctx)). rewrite posted_here. unfold t. rewrite L. destruct fin eqn:Fn; [intros _|discriminate].
        assert (Rq' : forall t, request_of Client i (w_seen (posted w i e t u ctx)) = Head false fs :: (map (Chunk false) cs ++ [Chunk true d])).
        { intros t'. unfold request_of. cbn [asking]. rewrite posted_local. change (project i (half Local (w_seen w))) with (request_of Client i (w_seen w)). now rewrite Rq. }
        unfold judged. cbv zeta. specialize (S' HFH2Push.Closed). unfold RefH2Watch.sound in S'. rewrite Rq' in S' |- *. cbn [head_fields] in S' |- *. rewrite Am in S' |- *. cbn [only] in S' |- *.
        rewrite S', Ap, !andb_true_r. unfold taken. rewrite orb_false_r. cbn [requested]. rewrite Js, Jc. cbn [negb andb closes]. rewrite finishes_chunks. cbn [andb].
        assert (N : d = more) by (unfold d; apply firstn_all2; now apply Nat.leb_le).
        unfold length_fits. rewrite <- HFH2Message.data_sum, body_app, body_chunks. cbn [body flat_map content]. rewrite app_nil_r, N, <- Bd.
        unfold fs, ask_fields. destruct (negb (is_nil b) || _); [|reflexivity]. change (field_values s_content_length _) with [H1Ser.dec (length b)].
        rewrite H1Ser.cl_elems_single by apply H1Ser.dec_ok. cbn [forallb]. rewrite (proj2 (proj2 (dec_plain _))), Nat.eqb_refl. reflexivity. }
    eexists. split; [exact A|]. eapply posted_well with (op := Data fin); try eassumption; try reflexivity; auto.
    - intros K. destruct fin eqn:Fn; [|auto]. exfalso. unfold t in K. destruct L as [X|X]; rewrite X in K; destruct K; discriminate.
    - apply client_posted with (j := (m,a,p,b)) (op := Data fin); try eassumption; try reflexivity.
      + intros K. destruct fin eqn:Fn; [exfalso; unfold t in K; destruct L as [X|X]; rewrite X in K; destruct K; discriminate|].
        exists (cs ++ [d]), (skipn (room w i) more). split; [rewrite Rq, map_app; reflexivity|]. split; [cbn [content_of snd]; rewrite Bd, concat_app; cbn [List.concat]; rewrite app_nil_r, <- app_assoc; unfold d; now rewrite firstn_skipn|].
        intros X. apply (f_equal (@length _)) in X. rewrite length_skipn in X. apply Nat.leb_gt in Fn. cbn in X. lia.
      + eexists. apply Hd.
      + destruct fin eqn:Fn.
        * right. right. exists cs, d. split; [now rewrite Rq|]. cbn [content_of snd]. rewrite Bd. unfold d. rewrite firstn_all2 by now apply Nat.leb_le. reflexivity.
        * left. exists (cs ++ [d]), (skipn (room w i) more). split; [rewrite Rq, map_app; reflexivity|]. split; [cbn [content_of snd]; rewrite Bd, concat_app; cbn [List.concat]; rewrite app_nil_r, <- app_assoc; unfold d; now rewrite firstn_skipn|].
          intros X. apply (f_equal (@length _)) in X. rewrite length_skipn in X. apply Nat.leb_gt in Fn. cbn in X. lia.
      + intros X. split; [unfold t in X; destruct L as [Y|Y]; rewrite Y in *; destruct fin; (reflexivity || discriminate)|]. rewrite Rq. discriminate.
      + intros X. contradiction.
      + intros k X. rewrite U in X. auto. }
  destruct (view (streams_of w) i) eqn:V; try discriminate.
  - destruct (may_open w) eqn:Mo; [|discriminate]. injection E as <-. set (fin := is_nil b).
    assert (Rc : received (w_snap w) = None) by (unfold may_open in Mo; now destruct (received _)).
    assert (Mt : request_of Client i (w_seen w) = []) by exact (we_silent _ _ _ W i Local V).
    assert (Fst : forall k l, In (k,l) (RefH2.numbered 1 jobs) -> k < i -> view (streams_of w) k <> Idle).
    { intros k l Ik L X. specialize (Before _ (Ord _ _ Ik L)). unfold client_piece in Before. destruct l as [[[? ?] ?] ?]. rewrite X, Mo in Before. discriminate. }
    destruct (head_sent Client app w i fin fs (Headers fin) (if fin then HalfLocal else Open)) as (u & ctx & A & B & C & U);
      [exact (we_started _ _ _ W)|exact (we_free _ _ _ W)|exact R|split; [exact Jb|lia]|reflexivity|rewrite V; destruct fin; reflexivity| |contradiction|exact Du| | |].
    { intros _. split; [|split; [exact Rc|intros X; exact (cs_used _ _ Sh _ X V)]]. split; [unfold owner, Nat.odd; rewrite I3; reflexivity|].
      intros k K _. destruct (cs_seen _ _ Sh _ K) as [l Ik]. pose proof (cs_open _ _ Sh _ K) as Vk. destruct (Nat.lt_trichotomy k i) as [L|[->|L]]; [exact L|contradiction|].
      destruct (cs_order _ _ Sh _ _ _ _ I Ik L Vk V). }
    { unfold sent_section. rewrite Am. exact Js. }
    { intros u ctx. apply M. rewrite posted_here. destruct fin; auto. }
    eexists. split; [exact A|]. eapply posted_well with (op := Headers fin); try eassumption; try reflexivity; auto.
    + rewrite V. destruct fin; reflexivity.
    + intros L. apply B. destruct fin; [destruct L; discriminate|reflexivity].
    + apply client_posted with (j := (m,a,p,b)) (op := Headers fin); try eassumption; try reflexivity.
      * rewrite V. destruct fin; reflexivity.
      * intros L. rewrite Mt. unfold fin in *. destruct b as [|x b]; [destruct L; discriminate|]. exists [], (x :: b). split; [reflexivity|]. split; [reflexivity|discriminate].
      * rewrite Mt. exists fin, []. reflexivity.
      * rewrite Mt. unfold fin. destruct b as [|x b]; [right; left; auto|left]. exists [], (x :: b). split; [reflexivity|]. split; [reflexivity|discriminate].
      * destruct fin; discriminate.
      * intros _. exact Fst.
      * intros k X. rewrite U in X. apply in_app_or in X as [X|X]; [|auto]. destruct (idle _ _); [|destruct X]. destruct X as [<-|[]]. auto.
  - apply More; [now left|exact E].
  - apply More; [now right|exact E].
Qed.

(** ** What the peer sends *)
Lemma wrote_view b i t j : j <> i -> view (write b i t) j = view b j \/
  view b j = Idle /\ view (write b i t) j = HFH2Push.Closed /\ view b i = Idle /\ j < i.
Proof.
  intros N. destruct (write_view b i t j N) as [E|(E & F & G & H & _)]; [left; exact E|right].
  split; [exact E|]. split; [exact F|]. split; [|exact H]. now destruct (view b i).
Qed.
Lemma wrote_seen b i t j : t <> Idle -> (In j (seen (write b i t)) <-> (In j (seen b) \/ j = i /\ view b i = Idle)).
Proof.
  intros NI. rewrite write_seen. assert (E : allocate (view b i) t = true <-> view b i = Idle).
  { destruct (view b i); cbn; split; try discriminate; try reflexivity. destruct t; congruence. }
  destruct (allocate _ _); cbn [In]; split.
  - intros [<-|I]; [right; split; [reflexivity|now apply E]|now left].
  - intros [I|[-> _]]; auto.
  - auto.
  - intros [I|[_ I]]; [exact I|]. apply E in I. discriminate.
Qed.
Lemma wrote_keeps b i t j : t <> Idle -> view b j <> Idle -> view (write b i t) j <> Idle.
Proof.
  intros T N. destruct (Nat.eq_dec j i) as [->|M]; [now rewrite write_here|]. destruct (wrote_view b i t j M) as [-> |(_ & -> & _)]; [exact N|discriminate].
Qed.
Lemma flow_in s h pl u : D.run s [D.Frame D.In_ h pl] = D.Fine u -> D.used u = D.used s /\
  forall j, In j (D.sending s) -> (E.kind h <> 3%Z /\ keeps Remote h s u = true) \/ j <> Z.to_nat (E.sid h) -> In j (D.sending u).
Proof.
  cbn [D.run]. destruct (D.one_item _ _) as [u0| | |] eqn:O; try discriminate. intros [= ->]. cbn [D.one_item] in O. unfold D.closes in O. rewrite orb_false_r in O.
  destruct (E.kind h =? 3)%Z eqn:K3.
  { injection O as <-. split; [reflexivity|]. intros j I [[N _]|N]; [apply Z.eqb_eq in K3; contradiction|]. cbn [D.sending]. now apply without_in. }
  assert (Q : D.sending u = D.sending s /\ D.used u = D.used s \/ E.kind h = 8%Z /\ D.sending u = D.without (Z.to_nat (E.sid h)) (D.sending s) /\ D.used u = D.used s).
  { unfold D.observed in O. destruct (E.kind h =? 8)%Z eqn:K8.
    - apply Z.eqb_eq in K8. destruct pl as [|a [|b [|c [|d [|x pl]]]]]; try (cbn in O; injection O as <-; now left).
      destruct (D.spoils _ _ _); [injection O as <-; now right|]. destruct (D.audit _ _ _ _ _) as [[[? ?] ?]|]; [|discriminate]. injection O as <-. now left.
    - left. set (es := if (E.kind h =? 4)%Z && negb (E.ack h) then _ else _) in O.
      assert (H : forall e, In e es -> exists n, e = HFH2FlowHistory.Resize n).
      { unfold es. destruct (_ && _); [|intros e []]. destruct (parameters pl) as [ps|]; [|intros e []]. intros e I. apply in_flat_map in I as (p & _ & I). destruct (fst p =? 4)%Z; [destruct I as [<-|[]]; eauto|destruct I]. }
      clearbody es. destruct es as [|e es]; [cbn in O; injection O as <-; auto|]. destruct (H e (or_introl eq_refl)) as [n ->].
      destruct es as [|e' es]; cbn iota beta zeta in O; cbn [D.finishes] in O; match type of O with context [D.audit ?a ?b ?c ?d ?e] => destruct (D.audit a b c d e) as [[[? ?] ?]|] end; try discriminate O; injection O as <-; auto. }
  destruct Q as [[-> ->]|(K8 & S & ->)]; [auto|]. split; [reflexivity|]. intros j I D0. destruct (Nat.eq_dec j (Z.to_nat (E.sid h))) as [->|N].
  - destruct D0 as [[_ K]|N]; [|contradiction]. unfold keeps in K. rewrite K8 in K. cbn [remote andb negb Z.eqb Pos.eqb orb] in K.
    rewrite (proj2 (live_true _ _) I) in K. cbn [negb orb] in K. now apply live_true in K.
  - rewrite S. now apply without_in.
Qed.
Lemma opened_flow s i h pl u : D.run s [D.Opens i; D.Frame D.In_ h pl] = D.Fine u -> E.kind h = 1%Z -> i = Z.to_nat (E.sid h) ->
  In i (D.sending u) /\ (forall j, In j (D.sending s) -> In j (D.sending u)) /\ ~ In i (D.used s).
Proof.
  intros R K ->. cbn [D.run] in R. destruct (D.one_item s (D.Opens _)) as [v| | |] eqn:O; try discriminate. cbn [D.one_item] in O. destruct (_ || existsb _ _) eqn:X; [discriminate|]. injection O as <-.
  apply orb_false_iff in X as [_ X]. apply flow_in in R as [_ R].
  assert (Q : E.kind h <> 3%Z /\ keeps Remote h (D.Sender (Z.to_nat (E.sid h) :: D.sending s) (Z.to_nat (E.sid h) :: D.used s) (HFH2StateFlow.put (D.window s) (Z.to_nat (E.sid h)) (D.setting s)) (D.setting s)
     (fun j => if Nat.eqb j (Z.to_nat (E.sid h)) then false else D.mark s j)) u = true) by (unfold keeps; rewrite K; split; [discriminate|reflexivity]).
  split; [apply R; [now left|now left]|]. split; [intros j I; apply R; [now right|now left]|]. intros I. apply live_true in I. congruence.
Qed.

(** The state after a part of a message of the peer. *)
Lemma frame_well who app jobs w w' i e op t : well who jobs w ->
  streams_of w' = write (streams_of w) i t -> received (w_snap w') = received (w_snap w) -> w_seen w' = w_seen w ++ [Frame Remote i e] ->
  message_op e = Some op -> advance who (view (streams_of w) i) Remote op = Some t -> 0 < i /\ (Z.of_nat i < 2147483648)%Z ->
  judges who app (w_snap w') (w_seen w') [Frame Remote i e] = true ->
  HFH2ControlSync.started (w_ctl w') = true -> w_part_out w' = None -> w_part_in w' = None -> Forall (debt_ok (streams_of w')) (w_due w') ->
  (forall j, In j (D.sending (w_flow w)) -> In j (D.sending (w_flow w'))) -> (view (streams_of w) i = Idle -> In i (D.sending (w_flow w'))) ->
  (who = Client -> D.used (w_flow w') = D.used (w_flow w)) -> well who jobs w'.
Proof.
  intros W St Rc Se O A R J C1 C2 C3 Db F1 F2 F3.
  assert (NI : t <> Idle) by (eapply never_idle; eauto).
  assert (Pr : forall j, project j (half Remote (w_seen w')) = project j (half Remote (w_seen w)) ++ if j =? i then event_of e else []) by (intros j; rewrite Se, project_snoc; reflexivity).
  assert (Pl : forall j, project j (half Local (w_seen w')) = project j (half Local (w_seen w))) by (intros j; rewrite Se, project_snoc; apply app_nil_r).
  assert (Lv : forall j, j <> i -> live_out (view (streams_of w') j) -> view (streams_of w') j = view (streams_of w) j).
  { intros j N L. rewrite St in *. destruct (wrote_view (streams_of w) i t j N) as [X|(_ & X & _)]; [exact X|]. rewrite X in L. destruct L; discriminate. }
  assert (Hr : view (streams_of w') i = t) by (rewrite St; apply write_here).
  assert (Bf : live_out t -> view (streams_of w) i = Open \/ view (streams_of w) i = Idle /\ who = Server).
  { intros L. revert A. clear - O L. destruct e as [[fin|?] ?|fin ? ?|]; try discriminate; injection O as <-; cbn [advance]; destruct (view (streams_of w) i), who, fin; cbn; intros [= <-]; destruct L; try discriminate; auto. }
  assert (Sd : t = HalfRemote -> RefH2Watch.sound who i (w_seen w') = true /\ owned who (w_snap w') i = true).
  { intros ->. cbn [judges forallb] in J. rewrite andb_true_r in J. apply andb_true_iff in J as [J _]. unfold half_heard in J. fold (streams_of w') in J. rewrite Hr in J. cbn [orb negb] in J. now apply andb_true_iff in J. }
  assert (Kp : forall j, view (streams_of w) j <> Idle -> view (streams_of w') j <> Idle) by (intros j; rewrite St; now apply wrote_keeps).
  constructor; auto.
  - intros j V1 V2. destruct (Nat.eq_dec j i) as [->|N]; [exact R|]. rewrite St in V1, V2. destruct (wrote_view (streams_of w) i t j N) as [X|(_ & X & _)]; [|contradiction]. rewrite X in *. exact (we_range _ _ _ W _ V1 V2).
  - intros j L. destruct (Nat.eq_dec j i) as [->|N].
    + rewrite Hr in L. destruct (Bf L) as [X|[X _]]; [|auto]. apply F1. apply (we_sends _ _ _ W). now left.
    + rewrite Lv in L by assumption. apply F1. exact (we_sends _ _ _ W _ L).
  - intros q Q. rewrite C3 in Q. discriminate.
  - intros j d V. assert (N : j <> i) by (intros ->; rewrite Hr in V; contradiction).
    assert (V' : view (streams_of w) j = Idle) by (rewrite St in V; destruct (wrote_view (streams_of w) i t j N) as [X|(X & _)]; [now rewrite <- X|exact X]).
    pose proof (we_silent _ _ _ W j d V') as Q. destruct d; rewrite ?Pl, ?Pr, ?(proj2 (Nat.eqb_neq _ _) N), ?app_nil_r; exact Q.
  - intros j V1 V2. rewrite St. apply wrote_seen; [exact NI|]. destruct (Nat.eq_dec j i) as [->|N].
    + destruct (view (streams_of w) i) eqn:X; try (now right); left; apply (we_seen _ _ _ W); rewrite X; try discriminate.
      revert A. cbn [advance]. destruct e as [[fin|id] fs|fin x n|]; try discriminate; injection O as <-; discriminate.
    + left. rewrite St in V1, V2. destruct (wrote_view (streams_of w) i t j N) as [X|(_ & X & _)]; [|contradiction]. rewrite X in *. exact (we_seen _ _ _ W _ V1 V2).
  - intros j X. rewrite St in X. apply wrote_seen in X as [X|[-> _]]; [exact (we_low _ _ _ W _ X)|exact R|exact NI].
  - intros j d X. rewrite St. apply wrote_seen; [exact NI|]. destruct (Nat.eq_dec j i) as [->|N].
    + destruct (view (streams_of w) i) eqn:Y; try (now right); left; apply (we_seen _ _ _ W); rewrite Y; try discriminate.
      revert A. cbn [advance]. destruct e as [[fin|id] fs|fin x n|]; try discriminate; injection O as <-; discriminate.
    + left. apply (we_heard _ _ _ W j d). destruct d; rewrite ?Pl, ?Pr, ?(proj2 (Nat.eqb_neq _ _) N), ?app_nil_r in X; exact X.
  - pose proof (we_shape _ _ _ W) as K. destruct who.
    + destruct K as [K1 K2 K3 K4 K5 K0 K6 K7 K8 K9].
      assert (Ni : view (streams_of w) i <> Idle).
      { intros X. rewrite X in A. destruct e as [[fin|?] ?|fin ? ?|]; try discriminate; injection O as <-; discriminate. }
      assert (Se' : forall j, In j (seen (streams_of w')) <-> In j (seen (streams_of w))) by (intros j; rewrite St, wrote_seen by exact NI; tauto).
      constructor.
      * intros j l Ij L. unfold request_of. cbn [asking]. rewrite Pl. apply (K1 _ _ Ij). destruct (Nat.eq_dec j i) as [->|N]; [|now rewrite <- Lv].
        rewrite Hr in L. destruct (Bf L) as [X|[X _]]; [now left|contradiction].
      * intros j x X. apply (K2 j x). rewrite Se in X. unfold half in *. rewrite flat_map_app in X. cbn [flat_map] in X. now rewrite app_nil_r in X.
      * intros j l Ij. unfold request_of. cbn [asking]. rewrite Pl. exact (K3 _ _ Ij).
      * intros j V. destruct (Nat.eq_dec j i) as [->|N]; [rewrite Hr in V; auto|]. rewrite Lv in V by (try assumption; now right). specialize (K4 _ V).
        unfold RefH2Watch.sound, answer_of, request_of, reply_of, owned in *. cbn [asking replying] in *. rewrite Pl, Pr, (proj2 (Nat.eqb_neq _ _) N), app_nil_r, Rc. exact K4.
      * intros j X. apply Se' in X. auto.
      * intros j X. apply Se' in X. auto.
      * intros j l j' l' I1 I2 L V. apply Kp. apply (K6 _ _ _ _ I1 I2 L). destruct (Nat.eq_dec j' i) as [->|N]; [exact Ni|].
        rewrite St in V. destruct (wrote_view (streams_of w) i t j' N) as [X|(_ & _ & X & _)]; [now rewrite <- X|contradiction].
      * intros j X. rewrite F3 in X by reflexivity. auto.
      * intros j l Ij V. unfold request_of. cbn [asking]. rewrite Pl. apply (K8 _ _ Ij). destruct (Nat.eq_dec j i) as [->|N]; [exact Ni|].
        rewrite St in V. destruct (wrote_view (streams_of w) i t j N) as [X|(_ & _ & X & _)]; [now rewrite <- X|contradiction].
      * intros j l Ij. unfold request_of. cbn [asking]. rewrite Pl. exact (K9 _ _ Ij).
    + intros j. destruct (Nat.eq_dec j i) as [->|N].
      * rewrite Hr. unfold reply_of. cbn [replying]. rewrite Pl.
        set (rq := request_of Server i (w_seen w)). assert (Rq : request_of Server i (w_seen w') = rq ++ event_of e) by (unfold rq, request_of; cbn [asking]; rewrite Pr, Nat.eqb_refl; reflexivity).
        intros L. split; [intros Ht; exact (proj1 (Sd Ht))|]. unfold ripe, answer_at. rewrite Hr, Rq.
        destruct (Bf L) as [X|[X _]].
        2: { exists [], []. rewrite (we_silent _ _ _ W i Local X). split; [reflexivity|]. split; [now left|now left]. }
        destruct (K i (or_introl X)) as (_ & infos & tail & Rp & In & Tl). exists infos, tail. split; [exact Rp|]. split; [exact In|]. destruct Tl as [Tl|[[Y|Y] Bg]]; [now left|congruence|right].
        fold rq in Y. assert (Hd : head_fields (rq ++ event_of e) = head_fields rq) by (destruct rq as [|[] ?]; [discriminate Y|reflexivity..]). rewrite Hd. split; [now right|].
        rewrite (same_refusal _ _ (body rq) Y). exact Bg.
      * assert (X : live_out (view (streams_of w') j) -> view (streams_of w') j = view (streams_of w) j) by auto.
        intros V. pose proof (X V) as V'. rewrite V' in V. specialize (K j V). unfold RefH2Watch.sound, ripe, answer_at, request_of, reply_of in *. cbn [asking replying] in *.
        rewrite Pl, Pr, (proj2 (Nat.eqb_neq _ _) N), app_nil_r, V'. exact K.
Qed.

Lemma dues_ok who h pl c inn out c' ci co due b : settle who Remote h pl c inn out [] = Some (c',ci,co,due) ->
  E.check 16384 h = None -> E.size h = Z.of_nat (length pl) ->
  (E.kind h = 0%Z -> (Z.of_nat (Z.to_nat (E.sid h)) < 2147483648)%Z /\ (E.flag h 0 = false -> view b (Z.to_nat (E.sid h)) = Open \/ view b (Z.to_nat (E.sid h)) = HalfLocal)) ->
  HFH2ControlSync.started c = true -> HFH2ControlSync.started c' = true /\ Forall (debt_ok b) due.
Proof.
  intros S C Z0 K0 St. unfold settle in S.
  assert (Cs : (E.size h <= 16384)%Z /\ E.width h = true).
  { unfold E.check in C. destruct (negb (E.stream_ok h)); [discriminate|]. destruct (_ || _) eqn:X; [discriminate|]. apply orb_false_iff in X as [X1 X2]. apply Z.ltb_ge in X1. apply negb_false_iff in X2. auto. }
  destruct Cs as [Sz Wd]. destruct (E.kind h =? 4)%Z.
  { destruct (E.ack h).
    - destruct (HFH2ControlSync.awaiting c); [discriminate|]. destruct (_ && _); [|discriminate]. injection S as <- _ _ <-. split; [exact St|constructor].
    - destruct (parameters pl); [|discriminate]. destruct (apply_all _ _ _); try discriminate. rewrite St in S. injection S as <- _ _ <-. split; [exact St|]. repeat constructor. }
  destruct (HFH2ControlSync.received c); [|discriminate]. destruct (E.kind h =? 6)%Z eqn:K6.
  { injection S as <- _ _ <-. split; [exact St|]. destruct (E.ack h); [constructor|]. repeat constructor. cbn [debt_ok]. apply Z.eqb_eq in K6.
    unfold E.width in Wd. rewrite K6 in Wd. apply Z.eqb_eq in Wd. lia. }
  cbn [remote negb andb] in S. rewrite andb_false_r in S. injection S as <- _ _ <-. split; [exact St|]. cbn [Datatypes.app]. unfold refills.
  destruct (_ && _) eqn:X; [|constructor]. apply andb_true_iff in X as [X1 X2]. apply Z.eqb_eq in X1. apply Z.ltb_lt in X2. destruct (K0 X1) as [R V].
  constructor; [cbn; repeat split; try lia; now left|]. destruct (E.flag h 0) eqn:Fl; [constructor|]. constructor; [|constructor]. cbn. repeat split; try lia. right. auto.
Qed.
Lemma block_kind h pl f : E.to_block true h pl = inr f -> let i := Z.to_nat (E.sid h) in
  E.kind h = 1%Z /\ (exists last x, f = HFH2Frames.First i (HFH2Frames.Headers (E.flag h 0)) last x) \/
  E.kind h = 5%Z /\ (exists p last x, f = HFH2Frames.First i (Promise p) last x) \/
  E.kind h = 9%Z /\ (exists last x, f = HFH2Frames.More i last x) \/
  E.kind h = 0%Z /\ f = HFH2Frames.Data i (E.flag h 0) (E.padded h) pl \/
  E.kind h <> 1%Z /\ E.kind h <> 0%Z /\ f = HFH2Frames.Other i.
Proof.
  unfold E.to_block. cbv zeta. intros B.
  assert (O : inr (HFH2Frames.Other (Z.to_nat (E.sid h))) = inr (A := HFH2StateErrors.fault) f -> E.kind h <> 1%Z -> E.kind h <> 0%Z -> E.kind h <> 1%Z /\ E.kind h <> 0%Z /\ f = HFH2Frames.Other (Z.to_nat (E.sid h))) by (intros [= <-]; auto).
  destruct (E.kind h) as [|p|p] eqn:K; [injection B as <-; auto 8| |right; right; right; right; apply O; [exact B|discriminate..]].
  repeat (destruct p as [p|p|]; try (right; right; right; right; apply O; [exact B|discriminate..])).
  - (* 9 *) injection B as <-. right. right. left. eauto.
  - (* 5 *) destruct (unpad _ _ _) as [[|a [|b [|c [|d x]]]]|]; try discriminate. injection B as <-. right. left. eauto 6.
  - (* 1 *) destruct (unpad _ _ _); [|discriminate]. destruct (E.strip_priority _ _); [|discriminate]. injection B as <-. left. eauto.
Qed.
Lemma book_range who d i op b n : book_move who d i op b = Some n -> 0 < i /\ (Z.of_nat i < 2147483648)%Z /\ exists t, advance who (view b i) d op = Some t /\ n = write b i t.
Proof.
  unfold book_move. destruct (advance _ _ _ _) as [t|]; [|discriminate]. destruct (_ && _) eqn:C; [|discriminate]. intros [= <-].
  apply andb_true_iff in C as [R _]. apply andb_true_iff in R as [R0 R1]. apply Z.ltb_lt in R0. apply Z.leb_le in R1. split; [lia|]. split; [lia|]. eauto.
Qed.
Lemma reset_well who jobs w w' i : well who jobs w -> streams_of w' = write (streams_of w) i HFH2Push.Closed -> view (streams_of w) i <> Idle ->
  received (w_snap w') = received (w_snap w) -> alike (w_seen w') (w_seen w) -> half Local (w_seen w') = half Local (w_seen w) ->
  HFH2ControlSync.started (w_ctl w') = true -> w_part_out w' = None -> w_part_in w' = None -> Forall (debt_ok (streams_of w')) (w_due w') ->
  (forall j, j <> i -> In j (D.sending (w_flow w)) -> In j (D.sending (w_flow w'))) -> D.used (w_flow w') = D.used (w_flow w) -> well who jobs w'.
Proof.
  intros W St Ni Rc L Hl C1 C2 C3 Db F1 F3.
  assert (Vi : view (streams_of w') i = HFH2Push.Closed) by (rewrite St; apply write_here).
  assert (Vj : forall j, j <> i -> view (streams_of w') j = view (streams_of w) j) by (intros j N; rewrite St; now apply write_same).
  assert (Id : forall j, view (streams_of w') j <> Idle <-> view (streams_of w) j <> Idle).
  { intros j. destruct (Nat.eq_dec j i) as [->|N]; [rewrite Vi; split; [auto|discriminate]|rewrite Vj by exact N; reflexivity]. }
  assert (Se : seen (streams_of w') = seen (streams_of w)) by (rewrite St, write_seen; revert Ni; destruct (view (streams_of w) i); (reflexivity || intros X; now destruct X)).
  assert (Dead : forall j, live_out (view (streams_of w') j) -> j <> i) by (intros j K ->; rewrite Vi in K; destruct K; discriminate).
  constructor; auto.
  - intros j V1 V2. destruct (Nat.eq_dec j i) as [->|N]; [contradiction|]. rewrite Vj in * by exact N. exact (we_range _ _ _ W _ V1 V2).
  - intros j K. pose proof (Dead _ K) as N. rewrite Vj in K by exact N. apply F1; [exact N|]. exact (we_sends _ _ _ W _ K).
  - intros q Q. rewrite C3 in Q. discriminate.
  - intros j d V. rewrite L. apply (we_silent _ _ _ W). destruct (Nat.eq_dec j i) as [->|N]; [rewrite Vi in V; discriminate|now rewrite Vj in V].
  - intros j V1 V2. rewrite Se. destruct (Nat.eq_dec j i) as [->|N]; [contradiction|]. rewrite Vj in * by exact N. exact (we_seen _ _ _ W _ V1 V2).
  - intros j. rewrite Se. apply (we_low _ _ _ W).
  - intros j d. rewrite L, Se. apply (we_heard _ _ _ W).
  - pose proof (we_shape _ _ _ W) as K. destruct who.
    + destruct K as [K1 K2 K3 K4 K5 K0 K6 K7 K8 K9]. constructor.
      * intros j l Ij V. rewrite (alike_request _ _ _ L). apply (K1 _ _ Ij). now rewrite <- Vj by exact (Dead _ V).
      * intros j e. rewrite Hl. apply K2.
      * intros j l. rewrite (alike_request _ _ _ L). auto.
      * intros j V. rewrite (alike_sound _ _ _ L). unfold owned. rewrite Rc. apply K4. rewrite <- Vj; [exact V|]. apply Dead. now right.
      * intros j. rewrite Se. auto.
      * intros j. rewrite Se, Id. auto.
      * intros j k l m. rewrite !Id. eauto.
      * intros j X. apply Id. rewrite F3 in X. auto.
      * intros j l. rewrite Id, (alike_request _ _ _ L). exact (K8 j l).
      * intros j l. rewrite (alike_request _ _ _ L). exact (K9 j l).
    + intros j. assert (X : live_out (view (streams_of w') j) -> view (streams_of w') j = view (streams_of w) j) by (intros V; apply Vj; auto).
      intros V. pose proof (X V) as V'. rewrite V' in V. unfold ripe, answer_at. rewrite (alike_sound _ _ _ L), (alike_request _ _ _ L), V'. unfold reply_of. rewrite L. exact (K j V).
Qed.
Theorem heard_well who app jobs w h pl w' : well who jobs w -> w_due w = [] -> observe who app Remote h pl w = Some w' -> well who jobs w'.
Proof.
  intros W Du Ob. apply observed in Ob. destruct Ob as [[Ck Sz] (f & ctx & item & os & B & S & T & O & Se & G & J & _) Po Fl Ke].
  cbn [remote] in *. rewrite Du in T. pose proof (we_started _ _ _ W) as St. pose proof (we_free _ _ _ W) as Fr. rewrite <- Po in Fr.
  set (i := Z.to_nat (E.sid h)) in *. fold (streams_of w) in *.
  (* flow control *)
  assert (F1 : forall j, In j (D.sending (w_flow w)) -> E.kind h <> 3%Z \/ j <> i -> In j (D.sending (w_flow w'))).
  { intros j I N. unfold opens in Fl. fold i in Fl. destruct (_ && _) eqn:Op; cbn [Datatypes.app way] in Fl.
    - apply andb_true_iff in Op as [Op _]. apply Z.eqb_eq in Op. apply (proj1 (proj2 (opened_flow _ _ _ _ _ Fl Op eq_refl))). exact I.
    - apply flow_in in Fl as [_ Fl]. apply Fl; [exact I|]. destruct N as [N|N]; auto. }
  assert (F2 : E.kind h = 1%Z -> view (streams_of w) i = Idle -> In i (D.sending (w_flow w'))).
  { intros K V. unfold opens, idle in Fl. fold i in Fl. rewrite K, V in Fl. exact (proj1 (opened_flow _ _ _ _ _ Fl K eq_refl)). }
  assert (F3 : (E.kind h <> 1%Z \/ view (streams_of w) i <> Idle) -> D.used (w_flow w') = D.used (w_flow w)).
  { intros N. unfold opens in Fl. fold i in Fl. destruct (_ && _) eqn:Op; cbn [Datatypes.app way] in Fl; [|now apply flow_in in Fl as [Fl _]].
    exfalso. apply andb_true_iff in Op as [K V]. apply Z.eqb_eq in K. unfold idle in V. destruct N as [N|N]; [contradiction|]. now destruct (view (streams_of w) i). }
  (* the frames of a message *)
  assert (Msg : forall k e op, item = Some (k,e) -> k = i -> message_op e = Some op -> w_part_in w' = None ->
     (E.kind h = 0%Z -> op = Data (E.flag h 0)) -> E.kind h <> 3%Z -> (view (streams_of w) i = Idle -> In i (D.sending (w_flow w'))) -> well who jobs w').
  { intros k e op -> -> Oe Pn K0 K3 Id. assert (Os : os = [Frame Remote i e]).
    { unfold seen_as in O. destruct e as [[?|?] ?|? ? ?|]; try discriminate; now injection O as <-. }
    subst os. cbn [goes go remote negb andb] in G. rewrite Oe in G. change (streams (w_snap w)) with (streams_of w) in G. destruct (book_move _ _ _ _ _) as [n|] eqn:Bm; [|discriminate]. injection G as G. destruct (book_range _ _ _ _ _ _ Bm) as (R1 & R2 & t & A & ->).
    assert (Vw : streams_of w' = write (streams_of w) i t) by (unfold streams_of; now rewrite <- G).
    destruct (dues_ok _ _ _ _ _ _ _ _ _ _ (streams_of w') T Ck Sz) as [C1 C2]; [|exact St|].
    { intros K. fold i. split; [exact R2|]. intros Fg. rewrite Vw, write_here. rewrite (K0 K), Fg in A. revert A. cbn [advance]. destruct (view (streams_of w) i), who; cbn; intros X; try discriminate X; injection X as X; rewrite <- X; auto. }
    eapply frame_well with (app := app) (e := e); try eassumption; auto; [now rewrite <- G|].
    intros ->. apply F3. right. intros V. rewrite V in A. destruct e as [[?|?] ?|? ? ?|]; try discriminate; injection Oe as <-; discriminate. }
  (* nothing changes on a stream *)
  assert (Same : w_snap w' = w_snap w -> os = [] -> E.kind h <> 3%Z -> E.kind h <> 0%Z -> (who = Client -> E.kind h <> 1%Z \/ view (streams_of w) i <> Idle) ->
     (forall q, w_part_in w' = Some q -> (exists fin, HFH2Frames.opened q = HFH2Frames.Headers fin) -> view (streams_of w) (HFH2Frames.owner q) = Idle -> In (HFH2Frames.owner q) (D.sending (w_flow w'))) -> well who jobs w').
  { intros Sn -> K3 K0 Cl Pq. rewrite app_nil_r in Se. destruct (dues_ok _ _ _ _ _ _ _ _ _ _ (streams_of w) T Ck Sz) as [C1 C2]; [contradiction|exact St|].
    apply (well_same who jobs w); unfold streams_of; rewrite ?Sn, ?Se; auto; [|intros ? ?; reflexivity].
    intros j X. destruct who; [left; rewrite <- F3; auto|now right]. }
  destruct (block_kind _ _ _ B) as [(K & last & x & ->)|[(K & p & last & x & ->)|[(K & last & x & ->)|[(K & ->)|(K1 & K0 & ->)]]]]; fold i in S.
  - (* HEADERS *) destruct (w_part_in w) as [q|] eqn:Pq; [destruct i; discriminate|]. cbn [HFH2Frames.step] in S. destruct i as [|n] eqn:Ei; [discriminate|]. rewrite <- Ei in *. unfold HFH2Frames.block in S.
    destruct last.
    + destruct (HFHpack.decode _ _ _) as [[t fs]|]; [|discriminate]. injection S as <- Pn <-. eapply (Msg i); try reflexivity; try (rewrite K; discriminate); auto.
    + injection S as <- Pn <-. cbn [seen_as] in O. rewrite K in O. cbn [remote Z.eqb Pos.eqb andb] in O. fold i in O.
      assert (Cl : who = Client -> view (streams_of w) i <> Idle).
      { intros -> V. unfold idle in O. rewrite V in O. discriminate. }
      assert (Os : os = []) by (destruct (match who with Client => _ | Server => _ end); [discriminate|now injection O as <-]). subst os. cbn [goes] in G. injection G as G.
      apply Same; try (rewrite K; discriminate); auto. intros q Q _ V. rewrite <- Pn in Q. injection Q as <-. cbn [HFH2Frames.owner] in *. auto.
  - (* PUSH_PROMISE *) destruct (w_part_in w) as [q|] eqn:Pq; [destruct i; discriminate|]. cbn [HFH2Frames.step] in S. destruct i as [|n] eqn:Ei; [discriminate|]. rewrite <- Ei in *. unfold HFH2Frames.block in S.
    destruct last.
    + destruct (HFHpack.decode _ _ _) as [[t fs]|]; [|discriminate]. injection S as <- Pn <-. discriminate O.
    + injection S as <- Pn <-. cbn [seen_as] in O. rewrite K in O. cbn [remote Z.eqb Pos.eqb andb] in O.
      assert (Os : os = []) by (destruct who; now injection O as <-). subst os. cbn [goes] in G. injection G as G.
      apply Same; try (rewrite K; discriminate); auto; [intros _; left; rewrite K; discriminate|]. intros q Q [fin Hq]. rewrite <- Pn in Q. injection Q as <-. discriminate Hq.
  - (* CONTINUATION *) destruct (w_part_in w) as [q|] eqn:Pq; [|discriminate]. cbn [HFH2Frames.step] in S. destruct i as [|n] eqn:Ei; [discriminate|].
    destruct (Nat.eqb_spec (HFH2Frames.owner q) (Datatypes.S n)) as [Ow|]; [|discriminate]. rewrite <- Ei in *. unfold HFH2Frames.block in S.
    assert (Kn : E.kind h <> 3%Z) by (rewrite K; discriminate).
    destruct last.
    + destruct (HFHpack.decode _ _ _) as [[t fs]|]; [|discriminate]. injection S as <- Pn <-.
      destruct (HFH2Frames.opened q) as [fin|p] eqn:Hq; [|discriminate O]. eapply (Msg i); try reflexivity; try (rewrite K; discriminate); auto.
      intros V. apply F1; [|now left]. rewrite <- Ow. apply (we_pending _ _ _ W _ Pq); [eauto|now rewrite Ow].
    + injection S as <- Pn <-. cbn [seen_as] in O. rewrite K in O. cbn [remote Z.eqb Pos.eqb andb] in O.
      assert (Os : os = []) by (destruct who; now injection O as <-). subst os. cbn [goes] in G. injection G as G.
      apply Same; try (rewrite K; discriminate); auto; [intros _; left; rewrite K; discriminate|]. intros q' Q [fin Hq] V. rewrite <- Pn in Q. injection Q as <-. cbn [HFH2Frames.owner HFH2Frames.opened] in *.
      apply F1; [|now left]. rewrite <- Ow in V |- *. apply (we_pending _ _ _ W _ Pq); eauto.
  - (* DATA *) destruct (w_part_in w) as [q|] eqn:Pq; [destruct i; discriminate|]. cbn [HFH2Frames.step] in S. destruct i as [|n] eqn:Ei; [discriminate|]. rewrite <- Ei in *.
    destruct (unpad _ _ _) as [d|]; [|discriminate]. injection S as <- Pn <-. eapply (Msg i); try reflexivity; try (rewrite K; discriminate); auto.
    intros V. exfalso. cbn [seen_as] in O. injection O as <-. cbn [goes go remote negb andb message_op] in G. change (streams (w_snap w)) with (streams_of w) in G. destruct (book_move _ _ _ _ _) as [n'|] eqn:Bm; [|discriminate].
    destruct (book_range _ _ _ _ _ _ Bm) as (_ & _ & t & A & _). rewrite V in A. discriminate A.
  - (* the rest *)
    destruct (w_part_in w) as [q|] eqn:Pq; [destruct i; discriminate|]. cbn [HFH2Frames.step] in S. injection S as <- Pn <-.
    assert (Pn' : w_part_in w' = None) by auto.
    assert (NoP : forall q, w_part_in w' = Some q -> (exists fin, HFH2Frames.opened q = HFH2Frames.Headers fin) -> view (streams_of w) (HFH2Frames.owner q) = Idle -> In (HFH2Frames.owner q) (D.sending (w_flow w'))) by (intros q Q; rewrite Pn' in Q; discriminate).
    assert (Pt : forall op k, os = [Control Remote k op] -> op = Priority \/ op = Update -> E.kind h <> 3%Z -> well who jobs w').
    { intros op k -> Op K3. cbn [goes go remote] in G. assert (G' : option_map (advance_book (w_snap w)) (book_move who Remote k op (streams_of w)) = Some (w_snap w')) by (destruct Op as [-> | ->]; destruct (option_map _ _); (exact G || discriminate)).
      destruct (book_move _ _ _ _ _) as [n|] eqn:Bm; [|discriminate]. injection G' as G'. destruct (book_range _ _ _ _ _ _ Bm) as (_ & _ & t & A & ->). pose proof (quiet_move _ _ _ _ _ A Op) as ->.
      assert (V : forall j, view (streams_of w') j = view (streams_of w) j).
      { intros j. unfold streams_of. rewrite <- G'. cbn [advance_book streams]. fold (streams_of w). destruct (Nat.eq_dec j k) as [->|N]; [apply write_here|].
        destruct (write_view (streams_of w) k (view (streams_of w) k) j N) as [X|(_ & _ & X & _)]; [exact X|]. now destruct (view (streams_of w) k). }
      destruct (dues_ok _ _ _ _ _ _ _ _ _ _ (streams_of w) T Ck Sz) as [C1 C2]; [contradiction|exact St|].
      apply (well_same who jobs w); auto.
      - unfold streams_of at 1. rewrite <- G'. cbn [advance_book streams]. rewrite write_seen. unfold streams_of. now destruct (view (streams (w_snap w)) k).
      - intros j X. left. rewrite <- F3; auto.
      - intros d j. rewrite Se. apply project_other. discriminate.
      - rewrite Se. unfold half. rewrite flat_map_app. apply app_nil_r.
      - intros j _. unfold owned. now rewrite <- G'. }
    unfold seen_as in O. cbn [remote andb] in O.
    destruct (E.kind h =? 2)%Z eqn:Q2; [injection O as <-; eapply Pt; try reflexivity; [now left|apply Z.eqb_eq in Q2; rewrite Q2; discriminate]|].
    destruct (E.kind h =? 8)%Z eqn:Q8.
    { apply Z.eqb_eq in Q8. assert (K3 : E.kind h <> 3%Z) by (rewrite Q8; discriminate). destruct (_ || _); injection O as <-; [|eapply Pt; try reflexivity; auto].
      cbn [goes] in G. injection G as G. apply Same; auto. }
    destruct (E.kind h =? 7)%Z eqn:Q7.
    { apply Z.eqb_eq in Q7. assert (K3 : E.kind h <> 3%Z) by (rewrite Q7; discriminate). destruct (parse_notice pl) as [g|]; [|discriminate]. injection O as <-. cbn [goes go] in G.
      destruct (_ && _) eqn:X; [|discriminate]. injection G as G. apply andb_true_iff in X as [_ X].
      destruct (dues_ok _ _ _ _ _ _ _ _ _ _ (streams_of w) T Ck Sz) as [C1 C2]; [contradiction|exact St|].
      assert (V : streams_of w' = streams_of w) by (unfold streams_of; now rewrite <- G).
      apply (well_same who jobs w); rewrite ?V; auto.
      - intros j Y. left. rewrite <- F3; auto.
      - intros d j. rewrite Se. apply project_other. discriminate.
      - rewrite Se. unfold half. rewrite flat_map_app. apply app_nil_r.
      - intros j Vj _. unfold owned. destruct who eqn:Wh; [|reflexivity]. rewrite <- G. cbn [received limit_of]. unfold spared in X. rewrite forallb_forall in X.
        assert (Ij : In j (seen (streams_of w))) by (apply (we_seen _ _ _ W); rewrite Vj; discriminate).
        destruct (cs_seen _ _ (we_shape _ _ _ W) _ Ij) as [l Il]. destruct (numbered_in _ _ _ _ Il) as (_ & _ & _ & Ev).
        specialize (X _ Ij). unfold half_heard in X. fold (streams_of w) in X. rewrite Vj in X. unfold owner, Nat.odd in X. rewrite Ev in X. exact X. }
    destruct (E.kind h =? 3)%Z eqn:Q3.
    { apply Z.eqb_eq in Q3. destruct (dues_ok _ _ _ _ _ _ _ _ _ _ (streams_of w') T Ck Sz) as [C1 C2]; [contradiction|exact St|]. fold i in O. unfold shut in O. assert (K1' : E.kind h <> 1%Z) by exact K1.
      destruct (match view (streams_of w) i with HFH2Push.Closed => true | _ => false end) eqn:Sh; injection O as <-; cbn [goes] in G.
      - injection G as G. assert (Vi : view (streams_of w) i = HFH2Push.Closed) by (now destruct (view (streams_of w) i)). rewrite app_nil_r in Se.
        assert (V : streams_of w' = streams_of w) by (unfold streams_of; now rewrite <- G). rewrite V in C2.
        apply (well_same who jobs w); rewrite ?V, ?Se, <- ?G; auto; [|intros j X; left; rewrite <- F3; auto|intros ? ?; reflexivity].
        intros j X Lj. apply F1; [exact X|]. right. intros ->. rewrite Vi in Lj. destruct Lj; discriminate.
      - cbn [go remote] in G. change (streams (w_snap w)) with (streams_of w) in G. destruct (book_move _ _ _ _ _) as [n|] eqn:Bm; [|discriminate]. injection G as G. destruct (book_range _ _ _ _ _ _ Bm) as (_ & _ & t & A & ->).
        assert (At : t = HFH2Push.Closed /\ view (streams_of w) i <> Idle) by (revert A; cbn [advance]; destruct (view (streams_of w) i); intros X; try discriminate X; injection X as X; split; congruence).
        destruct At as [-> Vi]. eapply reset_well with (i := i); try eassumption; rewrite <- ?G; auto.
        all: try (intros d j; rewrite Se; apply project_other; discriminate). all: try (rewrite Se; unfold half; rewrite flat_map_app; apply app_nil_r). unfold streams_of; now rewrite <- G. }
    destruct (E.kind h =? 5)%Z; [discriminate|]. injection O as <-. cbn [goes] in G. injection G as G. apply Same; auto. apply Z.eqb_neq in Q3. exact Q3.
Qed.

(** ** The controller *)
Lemma judge_client a b c d : judge Client a b c d = true.
Proof. reflexivity. Qed.
Definition fit_jobs who jobs := who = Client -> forallb job_ok jobs = true /\ (Z.of_nat (length jobs) < 1073741824)%Z.
Theorem said_well who jobs w f : fit_jobs who jobs -> well who jobs w -> next_out who jobs w = Some f ->
  exists w', say_frames (length (octets_of f)) who (judge who) (octets_of f) w = Some w' /\ well who jobs w'.
Proof.
  intros Fj W N. unfold next_out in N. destruct (w_due w) as [|x rest] eqn:Du; [|injection N as <-; eapply due_well; eauto].
  destruct who.
  - destruct (Fj eq_refl). eapply client_said; eauto.
  - apply first_some in N as (_ & i & _ & _ & E & _). eapply server_said; eauto.
Qed.
Lemma quiet_due who jobs w : next_out who jobs w = None -> w_due w = [].
Proof. unfold next_out. now destruct (w_due w). Qed.
(** The GOAWAY can always be said. *)
Theorem farewell_said who jobs w n : well who jobs w -> (0 <= n < 2147483648)%Z ->
  exists w', say_frames (length (octets_of (farewell who n w))) who (judge who) (octets_of (farewell who n w)) w = Some w' /\ w_seen w' = w_seen w /\ w_snap w' = w_snap w.
Proof.
  intros W Rn. set (l := last_seen who (streams_of w)).
  assert (Rl : (0 <= l < 2147483648)%Z /\ forallb (fun j => same_end (owner j) who || (Z.of_nat j <=? l)%Z) (seen (streams_of w)) = true).
  { unfold l, last_seen. set (js := filter _ _). split.
    - assert (H : forall js, (forall j, In j js -> In j (seen (streams_of w))) -> (Z.of_nat (list_max js) < 2147483648)%Z).
      { induction js0 as [|j js0 IH]; intros H; [cbn; lia|]. cbn [list_max fold_right]. change (fold_right Nat.max 0 js0) with (list_max js0). pose proof (IH (fun x X => H x (or_intror X))). destruct (we_low _ _ _ W j (H j (or_introl eq_refl))). lia. }
      split; [lia|]. apply H. intros j X. now apply filter_In in X.
    - apply forallb_forall. intros j I. destruct (same_end (owner j) who) eqn:S; [reflexivity|]. cbn [orb]. apply Z.leb_le. apply inj_le.
      pose proof (proj1 (list_max_le js _) (le_n _)) as F. rewrite Forall_forall in F. apply F. apply filter_In. split; [exact I|]. now rewrite S. }
  destruct Rl as [Rl Cd]. unfold farewell. fold l. cbn [octets_of]. set (pl := put32 l ++ put32 n).
  assert (Pn : exists g, parse_notice pl = Some g /\ last g = l).
  { assert (Q : credit_of (put32 l) = l) by (apply put32_read; lia). unfold pl. cbn [put32 Datatypes.app parse_notice]. eexists. split; [reflexivity|]. exact Q. }
  destruct Pn as (g & Pn & Pl).
  eexists. split.
  - rewrite said_one by (try reflexivity; try lia; cbn; lia). eapply observe_says with (item := Some (0,Management)) (due := w_due w) (f := Other 0) (u := w_flow w) (os := []); try reflexivity.
    + rewrite (we_free _ _ _ W). reflexivity.
    + unfold settle. cbn [head_of E.kind Z.eqb Pos.eqb remote andb]. rewrite (we_started _ _ _ W). reflexivity.
    + unfold seen_as. cbn [head_of E.kind Z.eqb Pos.eqb remote]. unfold candid. rewrite Pn, Pl, Cd, (proj2 (Z.leb_le _ _)) by lia. reflexivity.
    + apply flow_quiet; reflexivity.
  - cbn [w_seen w_snap]. split; [apply app_nil_r|reflexivity].
Qed.

(** *** From the first frame on *)
Lemma opening who : exists k, say who (judge who) (octets_of (settings_frame who)) (blank_link who (match who with Server => true | Client => false end)) = Some k /\
  w_seen (k_watch k) = [] /\ w_snap (k_watch k) = HFH2AuditSession.start /\ w_flow (k_watch k) = D.fresh /\ HFH2ControlSync.started (w_ctl (k_watch k)) = true /\
  w_part_in (k_watch k) = None /\ w_part_out (k_watch k) = None /\ w_due (k_watch k) = [] /\ k_left k <> [].
Proof. destruct who; (eexists; split; [vm_compute; reflexivity|]; cbn; repeat split; discriminate). Qed.
Lemma blank_well who jobs w : w_seen w = [] -> w_snap w = HFH2AuditSession.start -> w_flow w = D.fresh -> HFH2ControlSync.started (w_ctl w) = true ->
  w_part_in w = None -> w_part_out w = None -> w_due w = [] -> well who jobs w.
Proof.
  intros Se Sn Fl C Pi Po Du. assert (V : forall i, view (streams_of w) i = Idle) by (intros i; unfold streams_of; now rewrite Sn).
  assert (Sn' : seen (streams_of w) = []) by (unfold streams_of; now rewrite Sn).
  constructor; auto.
  - intros i N. now rewrite V in N.
  - intros i [L|L]; rewrite V in L; discriminate.
  - rewrite Pi. discriminate.
  - rewrite Du. constructor.
  - intros i d _. rewrite Se. now destruct d.
  - intros i N. now rewrite V in N.
  - intros i I. rewrite Sn' in I. destruct I.
  - intros i d N. rewrite Se in N. destruct N. now destruct d.
  - destruct who.
    + constructor.
      * intros i j _ [L|L]; rewrite V in L; discriminate.
      * rewrite Se. intros i e [].
      * intros i j _. left. now rewrite Se.
      * intros i L. rewrite V in L. discriminate.
      * rewrite Sn'. intros i [].
      * rewrite Sn'. intros i [].
      * intros i j k l _ _ _ N. now rewrite V in N.
      * rewrite Fl. intros i [].
      * intros i j _ N. now rewrite V in N.
      * intros i j _. left. now rewrite Se.
    + intros i [L|L]; rewrite V in L; discriminate.
Qed.
Lemma say_watch who app y k k' : say who app y k = Some k' -> say_frames (length y) who app y (k_watch k) = Some (k_watch k') /\ k_left k' = k_left k ++ y.
Proof. unfold say. destruct (say_frames _ _ _ _ _); [|discriminate]. intros [= <-]. auto. Qed.
Lemma say_does who app y k w : say_frames (length y) who app y (k_watch k) = Some w -> exists k', say who app y k = Some k' /\ k_watch k' = w /\ k_left k' = k_left k ++ y.
Proof. unfold say. intros ->. eauto. Qed.
Definition size_of k := (if k_magic k then 1 else 0) + length (k_rest k).
Lemma hear_well who jobs k k' : well who jobs (k_watch k) -> next_out who jobs (k_watch k) = None -> hear who (judge who) k = Took k' ->
  well who jobs (k_watch k') /\ size_of k' < size_of k.
Proof.
  intros W N H. unfold hear in H. unfold size_of. destruct (k_magic k) eqn:M.
  - destruct (expect _ _ _) as [|e|b z] eqn:X; try discriminate. injection H as <-. split; [exact W|]. cbn [k_magic k_rest].
    destruct b. apply expect_exact in X. rewrite X, length_app. lia.
  - destruct (E.extract _ _) as [| |h pl rest] eqn:X; try discriminate. destruct (observe _ _ _ _ _ _) as [v|] eqn:O; [|discriminate]. injection H as <-.
    split; [eapply heard_well; eauto using quiet_due|]. cbn [k_magic k_rest].
    destruct (E.extracted _ _ _ _ _ X) as (_ & _ & p & Lp & ->). rewrite !length_app. lia.
Qed.
Lemma refusal_not_stuck who h pl w : refusal who h pl w <> Stuck.
Proof. discriminate. Qed.
Lemma hear_stops who app k r : hear who app k = Stop r -> r <> Stuck.
Proof.
  unfold hear. destruct (k_magic k).
  - destruct (expect _ _ _); try discriminate. intros [= <-]. discriminate.
  - destruct (E.extract _ _); try discriminate; [intros [= <-]; discriminate|]. destruct (observe _ _ _ _ _ _); [discriminate|]. intros [= <-]. apply refusal_not_stuck.
Qed.
Definition quiet who jobs k := next_out who jobs (k_watch k) = None /\ through who jobs (k_watch k) = false /\ hear who (judge who) k = Waiting.
Theorem pump_well fuel who jobs : fit_jobs who jobs -> forall k k' ph, well who jobs (k_watch k) -> size_of k < fuel -> pump fuel who jobs k = (k',ph) ->
  ph <> Failed Stuck /\ (ph = Live -> well who jobs (k_watch k') /\ (k_left k' = [] -> quiet who jobs k')).
Proof.
  intros Fj. induction fuel as [|n IH]; intros k k' ph W Z0 P; [lia|]. cbn [pump] in P. destruct (next_out who jobs (k_watch k)) as [f|] eqn:N.
  - destruct (said_well _ _ _ _ Fj W N) as (w & Sw & Ww). destruct (say_does _ _ _ _ _ Sw) as (k2 & S & E & L). rewrite S in P. injection P as <- <-.
    split; [discriminate|]. intros _. rewrite E. split; [exact Ww|]. rewrite L. intros X. apply app_eq_nil in X as [_ X]. destruct f as [[[? ?] ?] ?]. discriminate X.
  - destruct (through _ _ _) eqn:Th; [injection P as _ <-; split; discriminate|]. destruct (hear _ _ _) as [|r|k2] eqn:H.
    + injection P as <- <-. split; [discriminate|]. intros _. split; [exact W|]. intros _. repeat split; assumption.
    + injection P as _ <-. split; [|discriminate]. intros [= ->]. now apply hear_stops in H.
    + destruct (hear_well _ _ _ _ W N H) as [W2 L]. apply (IH k2 k' ph W2); [lia|exact P].
Qed.

(** *** Whole runs *)
Record fit m : Prop := {
  fi_jobs : fit_jobs (m_who m) (m_jobs m);
  fi_never : m_phase m <> Failed Stuck;
  fi_well : m_phase m = Live -> well (m_who m) (m_jobs m) (k_watch (m_link m)) /\ (k_left (m_link m) = [] -> quiet (m_who m) (m_jobs m) (m_link m)) }.
Lemma forward_fit m k : fit_jobs (m_who m) (m_jobs m) -> well (m_who m) (m_jobs m) (k_watch k) -> fit (go_forward m k).
Proof.
  intros Fj W. unfold go_forward. destruct (pump _ _ _ _) as [k' ph] eqn:P. apply pump_well in P as [A B]; [|exact Fj|exact W|unfold fuel_for, size_of; destruct (k_magic k); lia].
  constructor; auto.
Qed.
Theorem runs_fit m0 t m : RefH2Run.opened m0 -> runs m0 t m -> fit m.
Proof.
  intros O. induction 1 as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N].
  - destruct (opened_as _ O) as [E Fj]. unfold mux_open in E. destruct (opening (m_who m0)) as (k & S & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8). rewrite S in E. injection E as E.
    constructor; [exact Fj|rewrite <- E; discriminate|]. intros _. rewrite <- E. cbn [m_who m_jobs m_link]. split; [now apply blank_well|]. intros X. now destruct A8.
  - destruct IH as [Fj Nv Wl]. unfold mux_did. destruct (m_phase m) eqn:Ph; try (constructor; [exact Fj|exact Nv|discriminate]).
    destruct (Wl eq_refl) as [W _]. destruct (k_left (written n (m_link m))) eqn:Lf; [now apply forward_fit|].
    constructor; [exact Fj|discriminate|]. intros _. split; [exact W|]. cbn [m_link]. rewrite Lf. discriminate.
  - destruct IH as [Fj Nv Wl]. unfold mux_did. destruct (m_phase m) eqn:Ph; try (constructor; rewrite ?Ph; auto; discriminate).
    destruct (Wl eq_refl) as [W Q]. destruct (k_left (m_link m)) eqn:Lf; [now apply forward_fit|]. constructor; rewrite ?Ph, ?Lf; auto.
  - destruct IH as [Fj Nv Wl]. unfold mux_did. destruct (m_phase m) eqn:Ph; try (constructor; rewrite ?Ph; auto; discriminate).
    destruct (k_left (m_link m)) eqn:Lf; [constructor; [exact Fj|discriminate..]|]. constructor; rewrite ?Ph, ?Lf; auto.
  - destruct IH as [Fj Nv Wl]. constructor; assumption.
Qed.
(** No run ends over a frame of its own. *)
Theorem never_stuck m0 t m : RefH2Run.opened m0 -> runs m0 t m -> mux_next m <> H2Broken Stuck.
Proof.
  intros O R. pose proof (fi_never _ (runs_fit _ _ _ O R)) as N. unfold mux_next. destruct (k_left (m_link m)); [|discriminate].
  destruct (m_phase m) as [| |r]; [discriminate|destruct (m_show m); discriminate|destruct (m_show m); [|discriminate]]. intros [= ->]. now destruct N.
Qed.
(** The program asks for more input only when nothing is due, every piece
    of a message that may be sent has gone out, and no whole frame of the
    peer is left. *)
Theorem reads_when_quiet m0 t m : RefH2Run.opened m0 -> runs m0 t m -> mux_next m = H2Read -> quiet (m_who m) (m_jobs m) (m_link m).
Proof.
  intros O R N. pose proof (fi_well _ (runs_fit _ _ _ O R)) as W. unfold mux_next in N. destruct (k_left (m_link m)) eqn:L; [|discriminate].
  destruct (m_phase m) as [| |r]; [|destruct (m_show m); discriminate|destruct (m_show m); discriminate]. exact (proj2 (W eq_refl) eq_refl).
Qed.
