(** * RT-III-B: how far each message has got, from the execution itself

    [RTObs.wholes] keeps whole messages only.  This file says what is true
    of a message that is not whole, in five stages, each read off the
    state of [RTAbort]'s system and of no observation:

    - [Generated]: what its writer has settled to write, all of it;
    - [written]: what the writer has put out;
    - [arrived]: what has come out of the connection at the reader;
    - [read]: what the reader has made use of.  What comes after the
      reader has itself reset the stream arrives and is not read;
    - whether it can go on: [stopped], and the evidence for it.

    The first four are HF-X's stages for the octets of an HTTP/1.1
    connection ([HFXOctets]: generated, written, arrived, read), here for
    the frames of an HTTP/2 stream.

    Main results, of every run:

    - [stages]: each stage is a beginning of the one before, and what is
      written is what has arrived and what is under way, exactly;
    - [stopped_stays]: a stopped message never grows, at either end;
    - [can_go_on]: one that is begun, not ended and not stopped can be
      continued by one more act.  So [cut_exactly]: a message begun and not
      ended is final if and only if its writer has seen the stream reset.
      Not ended is not over: the two have to be told apart, and the
      execution can;
    - [origin_stays], [never_taken]: on the HTTP/1.1 connection, a closed
      origin takes nothing more, so that a request was never taken is a
      fact of the origin's state;
    - [gateway_stays]: after the gateway has read the end it writes
      nothing more there. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2Push HFH2Control HFH2AuditSession HFSeq HFConn HFClientConn HFServerConn RefH2Watch RefH2Run RTSys RTObs RTGen RTHops RTAbort.
From FvHttp Require HFH2StateErrors RefH2 RefH2Duo RefH2Safe.
Import ListNotations.
Local Abbreviation content_of := RefH2Safe.content_of.
Local Abbreviation event_of := RefH2Safe.event_of.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation ended := RefH2Duo.ended.
Local Abbreviation st_of := RefH2Duo.st_of.
Local Abbreviation length := List.length.

(** ** The stages on the HTTP/2 connection *)
Inductive way := Asking | Answering.
Definition writer_log (x : cut) (w : way) := match w with Asking => w_seen (c_watch (x_core x)) | Answering => w_seen (g_watch (x_core x)) end.
Definition reader_log (x : cut) (w : way) := match w with Asking => w_seen (g_watch (x_core x)) | Answering => w_seen (c_watch (x_core x)) end.
Definition Generated (jobs : list job) (x : cut) (w : way) (i : nat) (h : list field) (b : bytes) : Prop :=
  match w with
  | Asking => exists j, In (i, j) (asks jobs) /\ job_ok j = true /\ h = ask_fields j /\ b = content_of j
  | Answering => answer_of x i = Some (h, b) end.
Definition written (x : cut) (w : way) (i : nat) := project i (half Local (writer_log x w)).
Definition come (os : list observation) := flat_map (fun o => match o with Frame Remote i e | InFlight i e _ => [(i, e)] | _ => [] end) os.
Definition arrived (x : cut) (w : way) (i : nat) := project i (come (reader_log x w)).
Definition read (x : cut) (w : way) (i : nat) := project i (half Remote (reader_log x w)).
Definition transit (x : cut) (w : way) (i : nat) := under_way (match w with Asking => x_up x | Answering => x_down x end) i.

Lemma come_app j a b : project j (come (a ++ b)) = project j (come a) ++ project j (come b).
Proof. unfold come, project. now rewrite !flat_map_app. Qed.
Lemma come_sends j i u : project j (come (sends i u)) = [].
Proof. now destruct u. Qed.
Lemma come_reads j s i u : project j (come (reads_ s i u)) = if j =? i then of_unit u else [].
Proof.
  destruct u; cbn [reads_]; [destruct (member _ _)|destruct (shut _ _)]; cbn; unfold for_stream; cbn; destruct (Nat.eqb_spec j i); cbn; rewrite ?app_nil_r; reflexivity.
Qed.
Lemma read_short os j : length (project j (half Remote os)) <= length (project j (come os)).
Proof.
  induction os as [|o os IH]; [reflexivity|]. change (o :: os) with ([o] ++ os). rewrite project_log, come_app, !length_app.
  assert (length (project j (half Remote [o])) <= length (project j (come [o]))) by (destruct o as [[] i e|[] i op|g|i e a]; cbn; lia). lia.
Qed.
Lemma before_both {A} (a b z z' : list A) : a ++ z = b ++ z' -> length a <= length b -> exists v, b = a ++ v.
Proof. intros E L. exists (skipn (length a) b). rewrite <- (firstn_skipn (length a) b) at 1. f_equal. apply (f_equal (firstn (length a))) in E. rewrite !firstn_app in E. replace (length a - length a) with 0 in E by lia. replace (length a - length b) with 0 in E by lia. rewrite !firstn_O, !app_nil_r, firstn_all in E. now symmetry. Qed.

(** What comes out of the wire is what went in, whether or not it is used. *)
Definition passed (x : cut) := forall w i, written x w i = arrived x w i ++ transit x w i.
Lemma run_passed jobs t u x : Run jobs t u x -> passed x.
Proof.
  induction 1 as [x B|t u x a x' es ns R IH A].
  - unfold begin, start in B. destruct (mux_client jobs) as [c|] eqn:M; [|discriminate]. destruct gate_link as [k|] eqn:G; [|discriminate]. injection B as <-. vm_compute in G. injection G as <-. unfold mux_client in M. destruct (_ && _); [|discriminate]. vm_compute in M. injection M as <-. intros [] i; reflexivity.
  - assert (Same : forall y' x2, c_watch (x_core x2) = c_watch (x_core x) -> g_watch (x_core x2) = g_watch (x_core x) -> x_up x2 = x_up x -> x_down x2 = x_down x -> y' = x_core x2 -> passed x2).
    { intros y' x2 E1 E2 E3 E4 _ w i. pose proof (IH w i) as P. unfold written, arrived, transit, writer_log, reader_log in *. rewrite E1, E2, E3, E4. exact P. }
    assert (Cs : forall i u' , c_does x (sends i u') (x_up x ++ [(i, u')]) (x_down x) = Some (x', es, ns) -> passed x').
    { intros i u' D. unfold c_does in D. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection D as <- _ _. apply noted_on in N as [N _]. intros [] j; pose proof (IH Asking j) as P; pose proof (IH Answering j) as P'; unfold written, arrived, transit, writer_log, reader_log in *; cbn [x_core x_up x_down]; rewrite ?(proj2 (put_c_same _ _)); change (g_watch (put_c (x_core x) w)) with (g_watch (x_core x)).
      - rewrite N, project_log, (proj1 (project_sends j i u')), way_app, way_one, P. now rewrite <- app_assoc.
      - rewrite N, come_app, come_sends, app_nil_r. exact P'. }
    assert (Gs : forall i u' , g_does x (sends i u') (x_up x) (x_down x ++ [(i, u')]) = Some (x', es, ns) -> passed x').
    { intros i u' D. unfold g_does in D. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection D as <- _ _. apply noted_on in N as [N _]. intros [] j; pose proof (IH Asking j) as P; pose proof (IH Answering j) as P'; unfold written, arrived, transit, writer_log, reader_log in *; cbn [x_core x_up x_down]; change (g_watch (put_g (x_core x) w)) with w; change (c_watch (put_g (x_core x) w)) with (c_watch (x_core x)).
      - rewrite N, come_app, come_sends, app_nil_r. exact P.
      - rewrite N, project_log, (proj1 (project_sends j i u')), way_app, way_one, P'. now rewrite <- app_assoc. }
    destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A.
    + destruct (allowed x m) eqn:U; [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- _ _. destruct (upward_h2 _ _ _ _ (allowed_up _ _ U) S) as [Ec Eg]. apply (Same y'); try reflexivity; cbn [on_core x_core]; unfold c_watch, g_watch, watch_of; now rewrite ?Ec, ?Eg.
    + destruct (job_of _ _); [|discriminate]. destruct (job_ok _); [|discriminate]. destruct (next_unit _ _ _ _); [|discriminate]. exact (Cs _ _ A).
    + exact (Cs _ _ A).
    + destruct (x_down x) as [|[i u'] l] eqn:D; [discriminate|]. unfold c_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- _ _. apply noted_on in N as [N _]. intros [] j; pose proof (IH Asking j) as P; pose proof (IH Answering j) as P'; unfold written, arrived, transit, writer_log, reader_log in *; cbn [x_core x_up x_down]; rewrite ?(proj2 (put_c_same _ _)); change (g_watch (put_c (x_core x) w)) with (g_watch (x_core x)).
      * rewrite N, project_log, (proj1 (project_reads j _ i u')), app_nil_r. exact P.
      * rewrite N, come_app, come_reads, P', D, way_cons. now rewrite app_assoc.
    + destruct (whole _ _); [|discriminate]. destruct (answer_of _ _) as [[? ?]|]; [|discriminate]. destruct (next_unit _ _ _ _); [|discriminate]. exact (Gs _ _ A).
    + exact (Gs _ _ A).
    + destruct (x_up x) as [|[i u'] l] eqn:D; [discriminate|]. unfold g_does in A. destruct (noted _ _ _) as [w|] eqn:N; [|discriminate]. injection A as <- _ _. apply noted_on in N as [N _]. intros [] j; pose proof (IH Asking j) as P; pose proof (IH Answering j) as P'; unfold written, arrived, transit, writer_log, reader_log in *; cbn [x_core x_up x_down]; change (g_watch (put_g (x_core x) w)) with w; change (c_watch (put_g (x_core x) w)) with (c_watch (x_core x)).
      * rewrite N, come_app, come_reads, P, D, way_cons. now rewrite app_assoc.
      * rewrite N, project_log, (proj1 (project_reads j _ i u')), app_nil_r. exact P'.
    + destruct (x_shut x); [discriminate|]. injection A as <- _ _. now apply (Same (x_core x)).
    + destruct (_ && _); [|discriminate]. injection A as <- _ _. now apply (Same (x_core x)).
    + destruct (whole _ _) as [[? ?]|]; [|discriminate]. destruct (answer_of _ _); [discriminate|]. destruct (_ && _); [|discriminate]. injection A as <- _ _. now apply (Same (x_core x)).
    + destruct (answer_of _ _); [discriminate|]. destruct (fetched _ _); [|discriminate]. now injection A as <- _ _.
Qed.

(** What the writer of a direction has itself reset, and its reader. *)
Definition reader_reset (x : cut) (w : way) (i : nat) := member i (resets (w_snap (match w with Asking => g_watch (x_core x) | Answering => c_watch (x_core x) end))).
Theorem stages jobs t u x w i : Run jobs t u x ->
  written x w i = arrived x w i ++ transit x w i /\
  (exists z, arrived x w i = read x w i ++ z) /\
  (reader_reset x w i = false -> arrived x w i = read x w i) /\
  (written x w i = [] \/ exists h b, Generated jobs x w i h b /\ RefH2Duo.Script h b (written x w i)).
Proof.
  intros R. pose proof (run_passed _ _ _ _ R w i) as P. pose proof (run_held _ _ _ _ R) as H. split; [exact P|].
  assert (J : joined (written x w i) (read x w i) (transit x w i) (reader_reset x w i)) by (destruct w; [exact (hd_asks _ _ _ H i)|exact (hd_answers _ _ _ H i)]).
  destruct J as [Ja (z & Jz)]. split; [|split].
  - apply (before_both _ _ z (transit x w i)); [now rewrite <- Jz, <- P|apply read_short].
  - intros N. rewrite (Ja N) in P. symmetry. exact (app_inv_tail _ _ _ P).
  - destruct w; [destruct (hd_job _ _ _ H i) as [E|(j & I & J & S)]|destruct (hd_answer _ _ _ H i) as [E|(h & b & A & _ & S)]]; [now left| |now left|]; right.
    + exists (ask_fields j), (content_of j). split; [exists j; auto|exact S].
    + exists h, b. auto.
Qed.

(** ** Whether it goes on *)
(** The run goes on from [x]. *)
Lemma after_run jobs t u x x' : Run jobs t u x -> After jobs x x' -> exists t' u', Run jobs (t ++ t') (u ++ u') x'.
Proof.
  intros R. induction 1 as [|a x' x'' es ns _ (t' & u' & IH) A]; [exists [], []; now rewrite !app_nil_r|]. exists (t' ++ es), (u' ++ ns). rewrite !app_assoc. exact (R_act _ _ _ _ _ _ _ _ IH A).
Qed.
Lemma ended_stops h b es z : ended es = true -> RefH2Duo.Script h b (es ++ z) -> z = [].
Proof. intros E S. exact (RefH2Duo.full_stops _ _ _ _ (RefH2Duo.script_ended _ _ _ (RefH2Duo.script_prefix _ _ _ _ S) E) S). Qed.
Lemma after_written jobs x x' w i : After jobs x x' -> (exists z, written x' w i = written x w i ++ z) /\ exists z, read x' w i = read x w i ++ z.
Proof.
  intros A. destruct (after_logs _ _ _ A) as (o1 & o2 & A1 & _ & A3 & _). destruct w; unfold written, read, writer_log, reader_log; rewrite A1, A3, !project_log; eauto.
Qed.
(** A message is over at an end that has it to the end, or has written or
    read the reset of its stream. *)
Definition stopped (os : list observation) (d : direction) (i : nat) := ended (project i (half d os)) || given_up os i.
Theorem stopped_stays jobs t u x x' w i : Run jobs t u x -> After jobs x x' ->
  (stopped (writer_log x w) Local i = true -> written x' w i = written x w i) /\ (stopped (reader_log x w) Remote i = true -> read x' w i = read x w i).
Proof.
  intros R A. destruct (after_run _ _ _ _ _ R A) as (t' & u' & R'). destruct (after_written _ _ _ w i A) as [[z Z] [z' Z']]. destruct (stages _ _ _ _ w i R') as (P & (v & V) & _ & G).
  destruct (cut_stays _ _ _ _ _ i Local R A) as [Cl Gl]. destruct (cut_stays _ _ _ _ _ i Remote R A) as [Cr Gr].
  assert (V' : written x' w i = (read x w i ++ z') ++ (v ++ transit x' w i)) by (rewrite P, V, Z'; now rewrite app_assoc).
  assert (K : forall e r, written x' w i = (e ++ r) ++ match r with _ => skipn (length (e ++ r)) (written x' w i) end -> ended e = true -> r = []).
  { intros e r Q E. destruct G as [G|(h & b & _ & S)].
    - rewrite G in Q. symmetry in Q. apply app_eq_nil in Q as [Q _]. now apply app_eq_nil in Q.
    - rewrite Q in S. apply RefH2Duo.script_prefix in S. exact (ended_stops _ _ _ _ E S). }
  unfold stopped. split; intros S; apply orb_true_iff in S as [S|S].
  - change (ended (written x w i) = true) in S. rewrite (K (written x w i) z) in Z; [now rewrite app_nil_r in Z| |exact S]. rewrite <- Z, skipn_all. now rewrite app_nil_r.
  - destruct w; [exact (Cl S)|exact (Gl S)].
  - change (ended (read x w i) = true) in S. rewrite (K (read x w i) z') in Z'; [now rewrite app_nil_r in Z'| |exact S]. rewrite V' at 2. rewrite skipn_app, skipn_all, Nat.sub_diag. exact V'.
  - destruct w; [exact (Gr S)|exact (Cr S)].
Qed.

(** *** One that is not stopped can go on
    The state of a stream that was not reset is what its frames say. *)
Definition by_frames (os : list observation) (b : book) := forall i, given_up os i = false ->
  let l := project i (half Local os) in let r := project i (half Remote os) in view b i = st_of l r \/ l = [] /\ r = [] /\ view b i = Closed.
Lemma given_app a b i : given_up (a ++ b) i = given_up a i || given_up b i.
Proof. apply existsb_app. Qed.
Lemma took_state who s o t os : by_frames os (streams s) -> take who s o = Some t -> by_frames (os ++ [o]) (streams t).
Proof.
  intros B T i. rewrite given_app, !project_log. intros N. apply orb_false_iff in N as [N No]. specialize (B i N). cbv zeta in *.
  assert (Fr : forall d j e op, o = Frame d j e -> message_op e = Some op -> forall n, book_move who d j op (streams s) = Some n -> streams t = n ->
    view (streams t) i = st_of (project i (half Local os) ++ project i (half Local [o])) (project i (half Remote os) ++ project i (half Remote [o])) \/
    project i (half Local os) ++ project i (half Local [o]) = [] /\ project i (half Remote os) ++ project i (half Remote [o]) = [] /\ view (streams t) i = Closed).
  { intros d j e op -> Oe n M ->. unfold book_move in M. destruct (HFH2State.advance _ _ _ _) as [v|] eqn:Ad; [|discriminate]. destruct (_ && _); [|discriminate]. injection M as <-.
    assert (Pj : project i (half d [Frame d j e]) = (if i =? j then event_of e else []) /\ project i (half (match d with Local => Remote | Remote => Local end) [Frame d j e]) = []) by (destruct d; split; cbn; unfold for_stream; cbn; destruct (i =? j); rewrite ?app_nil_r; reflexivity).
    destruct (Nat.eqb_spec i j) as [->|Nj].
    - rewrite HFH2State.write_here. left. destruct B as [B|(E1 & E2 & B)]; [|rewrite B in Ad; destruct e as [[f|]| |]; try discriminate Oe; injection Oe as <-; destruct d; discriminate Ad]. rewrite B in Ad.
      assert (Sh : op = Headers (ended (event_of e)) \/ op = Data (ended (event_of e))) by (destruct e as [[f|]| |]; try discriminate Oe; injection Oe as <-; cbn; rewrite ?orb_false_r; auto). assert (Ne : event_of e <> []) by (destruct e as [[f|]| |]; try discriminate Oe; discriminate).
      pose proof (RefH2Duo.st_moves _ _ _ _ _ _ _ Sh Ad _ eq_refl (event_of e)) as Q. rewrite Q; [|destruct Sh as [-> | ->]; cbn; now rewrite orb_false_r|exact Ne]. destruct Pj as [P1 P2]. destruct d; rewrite P1, P2, app_nil_r; reflexivity.
    - destruct Pj as [P1 P2]. assert (P : project i (half Local [Frame d j e]) = [] /\ project i (half Remote [Frame d j e]) = []) by (destruct d; auto). destruct P as [-> ->]. rewrite !app_nil_r.
      destruct (RefH2Safe.write_view (streams s) j v i Nj) as [-> |(E1 & E2 & _)]; [exact B|]. destruct B as [B|(_ & _ & B)]; [|congruence]. rewrite E1 in B. symmetry in B. apply RefH2Duo.st_idle in B as [B1 B2]. auto. }
  assert (Ct : forall d j op, o = Control d j op -> forall n, book_move who d j op (streams s) = Some n -> streams t = n -> (op = Priority \/ op = Update \/ op = Reset) ->
    view (streams t) i = st_of (project i (half Local os) ++ project i (half Local [o])) (project i (half Remote os) ++ project i (half Remote [o])) \/
    project i (half Local os) ++ project i (half Local [o]) = [] /\ project i (half Remote os) ++ project i (half Remote [o]) = [] /\ view (streams t) i = Closed).
  { intros d j op -> n M -> O. cbn [half flat_map]. change (project i []) with (@nil HFH2Frames.event). rewrite !app_nil_r. unfold book_move in M. destruct (HFH2State.advance _ _ _ _) as [v|] eqn:Ad; [|discriminate]. destruct (_ && _); [|discriminate]. injection M as <-.
    destruct (Nat.eq_dec i j) as [->|Nj].
    - rewrite HFH2State.write_here. destruct O as [-> |[-> | ->]].
      + destruct (view (streams s) j) eqn:Q; cbn in Ad; try discriminate Ad; injection Ad as <-; exact B.
      + destruct (view (streams s) j) eqn:Q; cbn in Ad; try (destruct d; discriminate Ad); try discriminate Ad; try (injection Ad as <-; exact B); destruct d; try discriminate Ad; injection Ad as <-; exact B.
      + cbn in No. rewrite Nat.eqb_refl in No. discriminate No.
    - destruct (RefH2Safe.write_view (streams s) j v i Nj) as [-> |(E1 & E2 & _)]; [exact B|]. destruct B as [B|(_ & _ & B)]; [|congruence]. rewrite E1 in B. symmetry in B. apply RefH2Duo.st_idle in B as [B1 B2]. auto. }
  destruct o as [d j e|d j op|g|j e a].
  - cbn [take go] in T. destruct (message_op e) as [op|] eqn:Oe; [|discriminate]. destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate]. injection T as <-. exact (Fr _ _ _ _ eq_refl Oe _ M eq_refl).
  - destruct d, op; cbn [take go remote] in T; try discriminate T; destruct (book_move _ _ _ _ _) as [n|] eqn:M; try discriminate T; injection T as <-; exact (Ct _ _ _ eq_refl _ M eq_refl ltac:(auto)).
  - cbn [take go] in T. destruct (_ && _); [|discriminate T]. injection T as <-. cbn. rewrite !app_nil_r. exact B.
  - cbn [half flat_map]. change (project i []) with (@nil HFH2Frames.event). rewrite !app_nil_r. cbn [take] in T. destruct e as [[]| |]; try discriminate T; (destruct (_ && _); [|discriminate T]; injection T as <-; exact B).
Qed.
Lemma takes_state who : forall os s l t, by_frames l (streams s) -> takes_ who s os = Some t -> by_frames (l ++ os) (streams t).
Proof.
  induction os as [|o os IH]; intros s l t B T; cbn [takes_] in T; [injection T as <-; now rewrite app_nil_r|]. destruct (take _ _ _) as [v|] eqn:E; [|discriminate].
  replace (l ++ o :: os) with ((l ++ [o]) ++ os) by (now rewrite <- app_assoc). exact (IH _ _ _ (took_state _ _ _ _ _ B E) T).
Qed.
Lemma ran_state who w : ran who w -> by_frames (w_seen w) (streams (w_snap w)).
Proof. intros R. apply (takes_state who (w_seen w) HFH2AuditSession.start [] (w_snap w)); [|exact R]. intros i _. left. reflexivity. Qed.
(** The next piece of a message begun is one that its writer may send. *)
Lemma piece_goes who s os i e (l := project i (half Local os)) (r := project i (half Remote os)) :
  view (streams s) i = st_of l r -> l <> [] -> ended l = false -> (0 < Z.of_nat i <= 2147483647)%Z ->
  (match e with Payload _ _ _ => True | _ => False end) -> exists t, take who s (Frame Local i e) = Some t.
Proof.
  clearbody l r. intros V N E B Pe. destruct e as [| f c n|]; try destruct Pe. cbn [take go message_op remote negb andb]. unfold book_move. rewrite V.
  assert (S : st_of l r = Open \/ st_of l r = HalfRemote) by (destruct l as [|a l0]; [now destruct N|]; unfold RefH2Duo.st_of; rewrite E; destruct r as [|a' r0]; [now left|]; idtac; destruct (ended (a' :: r0)); [right|left]; reflexivity).
  assert (Ib : ((0 <? Z.of_nat i) && (Z.of_nat i <=? 2147483647))%Z = true) by (apply andb_true_iff; split; [apply Z.ltb_lt|apply Z.leb_le]; lia).
  assert (Id : idle (streams s) i = false) by (unfold idle; rewrite V; destruct S as [-> | ->]; reflexivity). rewrite Id.
  destruct S as [-> | ->]; cbn [HFH2State.advance]; rewrite Ib; destruct f; cbn; eauto.
Qed.
Lemma begun_unit h b es : RefH2Duo.Script h b es -> es <> [] -> ended es = false -> exists e, next_unit h b es 1 = Some e /\ (match e with Payload _ _ _ => True | _ => False end) /\ event_of e <> [].
Proof.
  intros _ N E. unfold next_unit. destruct es as [|a l] eqn:Q; [now destruct N|]. rewrite <- Q in *. rewrite E. cbn [Nat.eqb orb]. eexists. split; [reflexivity|]. split; [exact I|discriminate].
Qed.
(** A stream with a frame has a number that a stream can have. *)
Lemma takes_number who : forall os s t i, takes_ who s os = Some t -> project i (half Local os) <> [] -> (0 < Z.of_nat i <= 2147483647)%Z.
Proof.
  induction os as [|o os IH]; intros s t i T N; [now destruct N|]. cbn [takes_] in T. destruct (take who s o) as [v|] eqn:E; [|discriminate]. change (o :: os) with ([o] ++ os) in N. rewrite project_log in N.
  destruct (project i (half Local [o])) as [|a l] eqn:Q.
  2: { destruct o as [[] j e|d j op|g|j e a']; cbn in Q; try discriminate Q. unfold for_stream in Q. cbn in Q. destruct (Nat.eqb_spec i j) as [->|]; [|discriminate Q]. cbn [take go] in E. destruct (message_op e); [|discriminate]. destruct (_ && _); [discriminate|].
    unfold book_move in E. destruct (HFH2State.advance _ _ _ _); [|discriminate E]. destruct ((_ && _) && _) eqn:G; [|discriminate E]. rewrite !andb_true_iff in G. destruct G as [[G1 G2] _]. apply Z.ltb_lt in G1. apply Z.leb_le in G2. lia. }
  cbn [Datatypes.app] in N. exact (IH _ _ _ T N).
Qed.
Definition more (w : way) (i : nat) : act := match w with Asking => AAsk i 1 | Answering => AAnswer i 1 end.
Lemma job_of_there jobs i j : In (i, j) (asks jobs) -> job_of jobs i = Some j.
Proof.
  intros I. unfold job_of. destruct (find _ _) as [[k j']|] eqn:F; [|exfalso; pose proof (find_none _ _ F _ I) as N; cbn in N; now rewrite Nat.eqb_refl in N].
  apply find_some in F as [I' E]. apply Nat.eqb_eq in E. cbn in E. subst k. cbn. f_equal. exact (RefH2Safe.numbered_one _ _ _ _ _ I' I).
Qed.
Theorem can_go_on jobs t u x w i : Run jobs t u x -> written x w i <> [] -> stopped (writer_log x w) Local i = false ->
  exists x', acts jobs (more w i) x = Some (x', [], []) /\ exists e, e <> [] /\ written x' w i = written x w i ++ e.
Proof.
  intros R N S. unfold stopped in S. apply orb_false_iff in S as [E G]. change (ended (written x w i) = false) in E. pose proof (run_held _ _ _ _ R) as H.
  destruct w; cbn [more acts].
  - pose proof (client_ran _ _ _ _ R) as Rn. destruct (ran_state _ _ Rn i G) as [V|(L & _)]; [|now destruct N]. destruct (hd_job _ _ _ H i) as [Z|(j & I & J & Sc)]; [now destruct N|].
    rewrite (job_of_there _ _ _ I), J. destruct (begun_unit _ _ _ Sc N E) as (e & Nx & Pe & Ne). rewrite Nx.
    destruct (piece_goes Client _ _ _ e V N E (takes_number _ _ _ _ _ Rn N) Pe) as (s & T). unfold c_does, noted. cbn [sends takes_]. rewrite T. eexists. split; [reflexivity|]. exists (event_of e). split; [exact Ne|].
    unfold written, writer_log. cbn [x_core]. rewrite (proj2 (put_c_same _ _)). cbn [w_seen]. change [Frame Local i e] with (sends i (Piece e)). rewrite project_log, (proj1 (project_sends i i (Piece e))), Nat.eqb_refl. reflexivity.
  - pose proof (hd_gate _ _ _ H) as Rn. destruct (ran_state _ _ Rn i G) as [V|(L & _)]; [|now destruct N]. destruct (hd_answer _ _ _ H i) as [Z|(h & b & A & D & Sc)]; [now destruct N|]. rewrite A.
    assert (W : exists v, whole (y_g (x_core x)) i = Some v).
    { destruct (read_full _ _ _ _ H D) as (j & _ & _ & Fu & _). unfold whole. change (asked (y_g (x_core x)) i) with (g_read (x_core x) i). rewrite D. destruct (RTHops.full_heads _ _ _ Fu) as [-> _]. eauto. }
    destruct W as (v & ->). destruct (begun_unit _ _ _ Sc N E) as (e & Nx & Pe & Ne). rewrite Nx.
    destruct (piece_goes Server _ _ _ e V N E (takes_number _ _ _ _ _ Rn N) Pe) as (s & T). unfold g_does, noted. cbn [sends takes_]. rewrite T. eexists. split; [reflexivity|]. exists (event_of e). split; [exact Ne|].
    unfold written, writer_log. cbn [x_core]. change (g_watch (put_g (x_core x) ?w)) with w. cbn [w_seen]. change [Frame Local i e] with (sends i (Piece e)). rewrite project_log, (proj1 (project_sends i i (Piece e))), Nat.eqb_refl. reflexivity.
Qed.
(** A message begun and not ended is final exactly when its writer has
    written or read the reset of its stream. *)
Theorem cut_exactly jobs t u x w i : Run jobs t u x -> written x w i <> [] -> ended (written x w i) = false ->
  (given_up (writer_log x w) i = true <-> forall x', After jobs x x' -> written x' w i = written x w i).
Proof.
  intros R N E. split.
  - intros G x' A. apply (stopped_stays _ _ _ _ _ w i R A). unfold stopped. rewrite G. apply orb_true_r.
  - intros K. destruct (given_up _ i) eqn:G; [reflexivity|exfalso]. destruct (can_go_on _ _ _ _ w i R N) as (x' & A & e & Ne & W); [unfold stopped; now rewrite G, orb_false_r|].
    rewrite (K _ (Af_act _ _ _ _ _ _ _ (Af_here _ _) A)) in W. rewrite <- (app_nil_r (written x w i)) in W at 1. apply app_inv_head in W. now apply Ne.
Qed.

(** ** The HTTP/1.1 connection *)
Local Abbreviation upstream x := (g_up (y_g (x_core x))).
Local Abbreviation origin x := (y_o (x_core x)).
(** What the gateway has written there begins with what has arrived at the
    origin, and the other way round. *)
Theorem octet_stages jobs t u x : Run jobs t u x -> (exists v, c_out (upstream x) = s_all (origin x) ++ v) /\ (exists v, s_out (origin x) = c_all (upstream x) ++ v) /\ length (s_log (origin x)) <= length (c_sent (upstream x)).
Proof.
  intros R. pose proof (run_reach _ _ _ _ R) as X. destruct (conn_ends _ _ _ _ (reach_h1 _ _ _ X)) as (_ & _ & Q & A). split; [exact Q|]. split; [exact A|]. exact (proj1 (RTHops.log_le _ _ _ X)).
Qed.
Lemma act_fixed jobs a x x' es ns : acts jobs a x = Some (x', es, ns) ->
  (x_shut x = true -> x_shut x' = true /\ origin x' = origin x) /\
  (x_end x = true -> x_end x' = true /\ c_sent (upstream x') = c_sent (upstream x) /\ c_out (upstream x') = c_out (upstream x) /\ c_left (upstream x') = c_left (upstream x) /\ c_all (upstream x') = c_all (upstream x)).
Proof.
  assert (Cd : forall os up dn, c_does x os up dn = Some (x', es, ns) -> x_shut x' = x_shut x /\ x_end x' = x_end x /\ origin x' = origin x /\ upstream x' = upstream x) by (intros os up dn D; unfold c_does in D; destruct (noted _ _ _); [|discriminate]; now injection D as <- _ _).
  assert (Gd : forall os up dn, g_does x os up dn = Some (x', es, ns) -> x_shut x' = x_shut x /\ x_end x' = x_end x /\ origin x' = origin x /\ upstream x' = upstream x) by (intros os up dn D; unfold g_does in D; destruct (noted _ _ _); [|discriminate]; now injection D as <- _ _).
  assert (Z : x_shut x' = x_shut x /\ x_end x' = x_end x /\ origin x' = origin x /\ upstream x' = upstream x -> (x_shut x = true -> x_shut x' = true /\ origin x' = origin x) /\ (x_end x = true -> x_end x' = true /\ c_sent (upstream x') = c_sent (upstream x) /\ c_out (upstream x') = c_out (upstream x) /\ c_left (upstream x') = c_left (upstream x) /\ c_all (upstream x') = c_all (upstream x))) by (intros (-> & -> & -> & ->); auto 8).
  intros A. destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A.
  - destruct (allowed x m) eqn:U; [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- _ _. cbn [on_core x_core x_shut x_end].
    split; intros Q; (split; [exact Q|]); destruct m; try discriminate U; cbn [allowed] in U; try (rewrite Q in U; discriminate U); stepped S; cbn; auto. now destruct (up_poll_step _ _ ltac:(eassumption)) as (_ & r & _ & -> & -> & -> & ->).
  - destruct (job_of _ _); [|discriminate]. destruct (job_ok _); [|discriminate]. destruct (next_unit _ _ _ _); [|discriminate]. exact (Z (Cd _ _ _ A)).
  - exact (Z (Cd _ _ _ A)).
  - destruct (x_down x) as [|[? ?] l]; [discriminate|]. exact (Z (Cd _ _ _ A)).
  - destruct (whole _ _); [|discriminate]. destruct (answer_of _ _) as [[? ?]|]; [|discriminate]. destruct (next_unit _ _ _ _); [|discriminate]. exact (Z (Gd _ _ _ A)).
  - exact (Z (Gd _ _ _ A)).
  - destruct (x_up x) as [|[? ?] l]; [discriminate|]. exact (Z (Gd _ _ _ A)).
  - destruct (x_shut x) eqn:Q; [discriminate|]. injection A as <- _ _. split; [discriminate|]. cbn. auto 8.
  - destruct (_ && _) eqn:Q; [|discriminate]. injection A as <- _ _. rewrite !andb_true_iff, negb_true_iff in Q. split; [cbn; auto|]. destruct Q as [[_ Q] _]. now rewrite Q.
  - destruct (whole _ _) as [[? ?]|]; [|discriminate]. destruct (answer_of _ _); [discriminate|]. destruct (_ && _); [|discriminate]. injection A as <- _ _. cbn. auto 8.
  - destruct (answer_of _ _); [discriminate|]. destruct (fetched _ _); [|discriminate]. injection A as <- _ _. apply Z. auto.
Qed.
Theorem origin_stays jobs x x' : After jobs x x' -> x_shut x = true -> x_shut x' = true /\ origin x' = origin x.
Proof. induction 1 as [|a x' x'' es ns _ IH A]; [auto|]. intros S. destruct (IH S) as [S1 S2]. destruct (proj1 (act_fixed _ _ _ _ _ _ A) S1) as [T1 T2]. now rewrite T2. Qed.
Theorem gateway_stays jobs x x' : After jobs x x' -> x_end x = true ->
  x_end x' = true /\ c_sent (upstream x') = c_sent (upstream x) /\ c_out (upstream x') = c_out (upstream x) /\ c_left (upstream x') = c_left (upstream x) /\ c_all (upstream x') = c_all (upstream x).
Proof.
  induction 1 as [|a x' x'' es ns _ IH A]; [auto 8|]. intros S. destruct (IH S) as (S1 & S2 & S3 & S4 & S5). destruct (proj2 (act_fixed _ _ _ _ _ _ A) S1) as (T1 & T2 & T3 & T4 & T5). rewrite T2, T3, T4, T5. auto 8.
Qed.
(** That a request was never taken, and never will be, is a fact of the
    origin's state once it has closed. *)
Corollary never_taken jobs x x' n : After jobs x x' -> x_shut x = true -> length (s_log (origin x)) <= n -> length (s_log (origin x')) <= n.
Proof. intros A S L. now rewrite (proj2 (origin_stays _ _ _ A S)). Qed.
