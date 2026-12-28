(** Runs of the HTTP/3 programs, computed. They show that the general
    theorems speak of something: requests are answered between the two
    programs, a section that refers to the peer's dynamic table waits for
    it, and each of the three causes for giving up is met. [vm_compute]
    would evaluate the constant 256^7 of [RefH3Wire.top] first. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes HFUri HFH3Session HFH3SessionPolicy RefH3 RefH3App RefH3Run RefH3Safe RefH3Fault RefH3Origin RefH3Pair RefH3Closed RefH3Side RefH3Wide RefH3Through.
From FvHttp Require RefH2Fault.
Import ListNotations String.StringSyntax.

Fixpoint feed (t : trace3) c (es : list event3) : trace3 * conn3 :=
  match es with [] => (t,c) | e :: es => feed (t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e)) es end.
Lemma feed_runs c0 es : forall t c, runs3 c0 t c -> runs3 c0 (fst (feed t c es)) (snd (feed t c es)).
Proof. induction es as [|e es IH]; intros t c R; cbn [feed]; [exact R|]. apply IH. now apply R3_step. Qed.
(** What one side writes, as it comes to the other. *)
Definition carried (acts : list action3) := flat_map (fun a => match a with H3Send i x f => [H3Came (mkDelivery i x f)] | _ => [] end) acts.
Definition name := B "a.example".
Definition run_server es := feed [] (conn3_server name) es.
Definition run_client jobs es := match conn3_client name jobs with Some c => feed [] c es | None => ([],conn3_server name) end.

(** ** The two programs, one with the other *)
(** Two equal requests and a POST. The answers come in the reverse order. *)
Definition jobs : list job3 := [(B "GET",B "/",[]);(B "GET",B "/",[]);(B "POST",B "/",B "hello")].
Definition asked := acts3 (fst (run_client jobs [H3Begin alpn_h3])).
Definition served := run_server (H3Begin alpn_h3 :: carried asked).
Definition finished := run_client jobs (H3Begin alpn_h3 :: rev (carried (acts3 (fst served)))).
Theorem all_served : exists c0, conn3_client name jobs = Some c0 /\ runs3 c0 (fst finished) (snd finished) /\ runs3 (conn3_server name) (fst served) (snd served) /\
  c_life (snd finished) = Finished3 /\ c_life (snd served) = Running3 /\
  In (H3Give [(0,Answered3 200 (B "REF"));(4,Answered3 200 (B "REF"));(8,Answered3 200 (B "hello"))]) (acts3 (fst finished)) /\
  (** The client is the peer that the server heard: the octets on every
      stream are those it has written, and the other way round. *)
  (forall id, In id [0;4;8;2;6] -> heard (events3 (fst served)) id = sent (acts3 (fst finished)) id) /\
  forall id, In id [0;4;8;3;7] -> heard (events3 (fst finished)) id = sent (acts3 (fst served)) id.
Proof.
  destruct (conn3_client name jobs) as [c0|] eqn:C; [|lazy in C; discriminate]. exists c0. split; [reflexivity|].
  split; [unfold finished, run_client; rewrite C; apply feed_runs; constructor|]. split; [apply feed_runs; constructor|]. clear.
  split; [lazy; reflexivity|]. split; [lazy; reflexivity|]. split; [lazy; tauto|].
  split; intros id I; repeat (destruct I as [<-|I]; [lazy; reflexivity|]); destruct I.
Qed.
(** The two GETs have the same octets for a request and for an answer. The
    instances are apart all the same, by their streams. *)
Theorem equal_answers : let x id := sent (acts3 (fst served)) id in x 0 = x 4 /\ x 0 <> [] /\ map named (instances 0 (x 0)) = [(0,0)] /\ map named (instances 4 (x 4)) = [(4,0)].
Proof. cbv zeta. split; [lazy; reflexivity|]. split; [lazy; discriminate|]. split; lazy; reflexivity. Qed.

(** In the closed system the same jobs end with the same report, whatever
    overtakes what; and there is such a run. *)
Theorem closed_served c0 : conn3_client name jobs = Some c0 -> (exists t c s, closed3 false c0 (conn3_server name) t c s /\ finished3 name name jobs t c s) /\
  forall t c s, closed3 false c0 (conn3_server name) t c s -> c_life c = Finished3 -> In (H3Give [(0,Answered3 200 (B "REF"));(4,Answered3 200 (B "REF"));(8,Answered3 200 (B "hello"))]) (acts3 (of3 false t)).
Proof.
  intros O. split; [exact (closed3_completes name _ _ _ O _ _ _ (K_open false c0 _))|]. intros t c s C F. destruct (client3_through _ _ _ _ O _ _ _ C F) as (_ & I & _).
  assert (E : all_right name name jobs = [(0,Answered3 200 (B "REF"));(4,Answered3 200 (B "REF"));(8,Answered3 200 (B "hello"))]) by (lazy; reflexivity). rewrite <- E. exact I.
Qed.

(** ** Refusals, cancellation and GOAWAY *)
(** The wide system, computed: a list of moves, each for one side.
    [Take id n] brings the next octets of a stream, at most [n], and its
    end with the last of them. *)
Inductive move3 := Does (e : event3) | Begins | Take (id n : nat) | Broken (id : nat) | Unread (id : nat) | Over.
Definition ended_with (acts : list action3) id := existsb (fun a => match a with H3Send i _ true => i =? id | _ => false end) acts.
Definition dropped_with (acts : list action3) id := flat_map (fun a => match a with H3Drop i code => if i =? id then [code] else [] | _ => [] end) acts.
Definition quit_with (acts : list action3) id := flat_map (fun a => match a with H3Quit i code => if i =? id then [code] else [] | _ => [] end) acts.
Definition closed_by (acts : list action3) := existsb (fun a => match a with H3Close _ => true | _ => false end) acts.
Definition openb q := begunb (events3 q) && negb (over (events3 q)).
Definition event_of (p q : trace3) m : option event3 :=
  match m with
  | Does e => if idleb e then Some e else None
  | Begins => if forallb idleb (events3 q) then Some (H3Begin alpn_h3) else None
  | Take id n => let rest := skipn (length (heard (events3 q) id)) (sent (acts3 p) id) in let d := mkDelivery id (firstn n rest) (ended_with (acts3 p) id && (length rest <=? n)) in
      if openb q && negb (finnedb (events3 q) id) && negb (resetb (events3 q) id) && (negb (length (r3_data d) =? 0) || r3_fin d) then Some (H3Came d) else None
  | Broken id => match dropped_with (acts3 p) id with code :: _ => if openb q && negb (finnedb (events3 q) id) && negb (resetb (events3 q) id) then Some (H3Reset id code) else None | [] => None end
  | Unread id => match quit_with (acts3 p) id with code :: _ => if openb q && negb (stoppedb (events3 q) id) then Some (H3Stopped id code) else None | [] => None end
  | Over => if negb (over (events3 q)) && (closed_by (acts3 p) || closed_by (acts3 q)) then Some H3Ends else None end.
Fixpoint walk (ms : list (bool * move3)) (x : history * conn3 * conn3) : option (history * conn3 * conn3) :=
  match ms with
  | [] => Some x
  | (who,m) :: ms => let '(t,c,s) := x in
      match event_of (of3 (negb who) t) (of3 who t) m with
      | None => None
      | Some e => walk ms (if who then (t ++ [(true,(e,snd (conn3_did s e)))],c,fst (conn3_did s e)) else (t ++ [(false,(e,snd (conn3_did c e)))],fst (conn3_did c e),s)) end end.
Lemma openb_ok q : (forall p, In (H3Begin p) (events3 q) -> p = alpn_h3) -> openb q = true -> open_for q.
Proof.
  intros A. unfold openb, begunb. rewrite andb_true_iff, negb_true_iff. intros [B O]. split; [|intros I; apply over_ok in I; congruence]. apply existsb_exists in B as (e & I & B). destruct e as [p| | | | | |]; try discriminate. unfold begun. now rewrite <- (A _ I).
Qed.
Lemma closed_ok acts : closed_by acts = true -> closes acts.
Proof. intros H. apply existsb_exists in H as (a & I & H). destruct a; try discriminate. eexists. exact I. Qed.
(** What comes is the start of what was written. *)
Definition in_order (p q : trace3) := forall id, exists z, heard (events3 q) id ++ z = sent (acts3 p) id.
Lemma event_right p q m e : in_order p q -> (forall x, In (H3Begin x) (events3 q) -> x = alpn_h3) -> event_of p q m = Some e -> idle3 e \/ carries false p q e.
Proof.
  intros F Bg E. destruct m as [e'| |id n|id|id|]; cbn [event_of] in E.
  - destruct (idleb e') eqn:I; [|discriminate]. injection E as <-. left. now apply idleb_ok.
  - destruct (forallb _ _) eqn:I; [|discriminate]. injection E as <-. right. apply C_begin. apply Forall_forall. rewrite forallb_forall in I. intros e X. apply idleb_ok. auto.
  - cbv zeta in E. destruct (_ && _) eqn:C; [|discriminate]. injection E as <-. right. rewrite !andb_true_iff, !negb_true_iff in C. destruct C as [[[C1 C2] C3] C4]. cbn [r3_data r3_fin] in C4.
    destruct (F id) as (z & Z). apply (C_came _ _ _ _ (skipn n (skipn (length (heard (events3 q) id)) (sent (acts3 p) id)))); cbn [r3_sid r3_data r3_fin].
    + now apply openb_ok.
    + rewrite <- finnedb_ok. congruence.
    + rewrite <- resetb_ok. congruence.
    + rewrite firstn_skipn, <- Z, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
    + apply orb_true_iff in C4 as [C4|C4]; [left; intros X; rewrite X in C4; discriminate|now right].
    + intros X. apply andb_true_iff in X as [X Y]. apply Nat.leb_le in Y. split; [now apply skipn_all2|]. unfold ended_with in X. apply existsb_exists in X as (a & I & X). destruct a as [i b [|]| | | |]; try discriminate. apply Nat.eqb_eq in X as ->. now exists b.
  - destruct (dropped_with _ _) as [|code l] eqn:D; [discriminate|]. destruct (_ && _) eqn:C; [|discriminate]. injection E as <-. right. rewrite !andb_true_iff, !negb_true_iff in C. destruct C as [[C1 C2] C3].
    apply C_reset; [now apply openb_ok|rewrite <- finnedb_ok; congruence|rewrite <- resetb_ok; congruence|left]. assert (I : In code (dropped_with (acts3 p) id)) by (rewrite D; now left).
    apply in_flat_map in I as (a & I & X). destruct a as [|i k| | |]; try destruct X. destruct (Nat.eqb_spec i id) as [->|]; [|destruct X]. destruct X as [->|[]]. exact I.
  - destruct (quit_with _ _) as [|code l] eqn:D; [discriminate|]. destruct (_ && _) eqn:C; [|discriminate]. injection E as <-. right. rewrite !andb_true_iff, !negb_true_iff in C. destruct C as [C1 C2].
    apply C_stopped; [now apply openb_ok|rewrite <- stoppedb_ok; congruence|]. assert (I : In code (quit_with (acts3 p) id)) by (rewrite D; now left).
    apply in_flat_map in I as (a & I & X). destruct a as [| |i k| |]; try destruct X. destruct (Nat.eqb_spec i id) as [->|]; [|destruct X]. destruct X as [->|[]]. exact I.
  - destruct (_ && _) eqn:C; [|discriminate]. injection E as <-. right. rewrite andb_true_iff, negb_true_iff, orb_true_iff in C. destruct C as [C1 C2]. apply C_ends; [intros I; apply over_ok in I; congruence|]. right. destruct C2 as [C2|C2]; [left|right]; now apply closed_ok.
Qed.
Theorem walk_wide here there js c0 : conn3_client there js = Some c0 -> forall ms t c s t' c' s', wide3 false c0 (conn3_server here) t c s -> (forall who x, In (H3Begin x) (events3 (of3 who t)) -> x = alpn_h3) ->
  walk ms (t,c,s) = Some (t',c',s') -> wide3 false c0 (conn3_server here) t' c' s'.
Proof.
  intros O. induction ms as [|[who m] ms IH]; intros t c s t' c' s' C Bg E; cbn [walk] in E; [injection E as <- <- <-; exact C|]. destruct (event_of _ _ m) as [e|] eqn:V; [|discriminate].
  destruct (wide3_joined here _ _ _ O _ _ _ _ C) as [_ _ _ F1 F2 _ _]. assert (X : idle3 e \/ carries false (of3 (negb who) t) (of3 who t) e) by (refine (event_right _ _ _ _ _ (Bg who) V); destruct who; intros id; [exact (proj1 (F1 id))|exact (proj1 (F2 id))]).
  assert (B : forall x, e = H3Begin x -> x = alpn_h3) by (intros x ->; destruct X as [[X|(j & X)]|X]; try discriminate; now inversion X).
  destruct who; (eapply IH; [| |exact E]; [now constructor|]); intros who x I; rewrite of3_snoc, events3_app in I; apply in_app_or in I as [I|I]; try exact (Bg _ _ I); destruct who; cbn in I; destruct I as [I|[]] || destruct I; auto.
Qed.
(** Four equal requests. The first is answered. The user takes the second
    back before the server has seen it. Of the third the server has some
    octets when its operator declines it. Then the operator wants no more:
    the GOAWAY has the number of the fourth, which is still on its way.
    The four outcomes are all different, and all true. *)
Definition four : list job3 := repeat (B "GET",B "/",[]) 4.
Definition moves4 : list (bool * move3) :=
  [(false,Begins); (false,Does (H3Cancel 4)); (true,Begins); (true,Take 0 100); (true,Take 8 3); (true,Does (H3Cancel 8)); (true,Does H3Leave); (true,Unread 4);
   (false,Take 3 100); (false,Take 0 100); (false,Broken 8); (true,Over); (false,Over)].
Theorem wide_fates : exists c0 t c s, conn3_client name four = Some c0 /\ wide3 false c0 (conn3_server name) t c s /\ c_life c = Finished3 /\ c_life s = Finished3 /\ c_cut s = Some 12 /\
  In (H3Give [(0,Answered3 200 (B "REF"));(4,Cancelled3);(8,WasReset3 rejected_code);(12,Unprocessed3)]) (acts3 (of3 false t)).
Proof.
  destruct (conn3_client name four) as [c0|] eqn:O; [|lazy in O; discriminate]. exists c0. destruct (walk moves4 ([],c0,conn3_server name)) as [[[t c] s]|] eqn:E.
  - exists t,c,s. split; [reflexivity|]. split; [apply (walk_wide name _ _ _ O _ _ _ _ _ _ _ (W_open false c0 _)) in E; [exact E|intros [] ? []]|].
    lazy in O. injection O as <-. lazy in E. injection E as <- <- <-. repeat split; try (lazy; reflexivity). lazy. tauto.
  - lazy in O. injection O as <-. lazy in E. discriminate.
Qed.

(** ** The peer's dynamic table *)
(** The request on stream 0 refers to an entry that has not come: it
    waits, and the one on stream 4 is answered. Then the table is filled,
    and the first is answered too, after its acknowledgment. *)
Definition came i x f := H3Came (mkDelivery i x f).
Definition get_plain := put_message (ask3 name (B "GET",B "/",[])) [].
Definition get_table : bytes := [x01;x06;x02;x00;xd1;xd7;x80;xc1].       (* :authority is the newest entry *)
Definition fills : bytes := [x02;x3f;xe1;x1f;xc0;x09] ++ name.            (* capacity 4096, :authority with a value *)
Definition waits := run_server [H3Begin alpn_h3; came 0 get_table true; came 4 get_plain true; came 6 fills false].
Theorem table_awaited : runs3 (conn3_server name) (fst waits) (snd waits) /\ c_life (snd waits) = Running3 /\
  exists hello answer, map snd (fst waits) = [hello;[];[H3Send 4 answer true];[H3Send 7 [x80] false;H3Send 0 answer true]].
Proof. split; [apply feed_runs; constructor|]. split; [lazy; reflexivity|]. do 2 eexists. lazy. reflexivity. Qed.

(** ** Giving up *)
(** A second SETTINGS frame, which HF forbids; an integer of twelve
    octets in an instruction, which HF allows and the bounds of this
    program do not; and a connection that is not for HTTP/3. *)
Definition ends_for es w := let '(t,c) := run_server es in runs3 (conn3_server name) t c /\ c_life c = Failed3 w.
Theorem three_causes :
  (exists w, ends_for [H3Begin alpn_h3; came 2 [x00;x04;x00;x04;x00] false] w /\ blame3 w = OfPeer RefH2Fault.Violation) /\
  (exists w, ends_for [H3Begin alpn_h3; came 2 ([x02;x3f] ++ repeat xff 11 ++ [x01]) false] w /\ blame3 w = OfPeer RefH2Fault.LocalLimit) /\
  exists w, ends_for [H3Begin (B "h2")] w /\ blame3 w = OfTransport.
Proof.
  assert (G : forall es w, c_life (snd (run_server es)) = Failed3 w -> ends_for es w).
  { intros es w E. unfold ends_for, run_server in *. pose proof (feed_runs (conn3_server name) es [] _ (R3_open _)) as R. destruct (feed _ _ es) as [t c]. auto. }
  repeat split; eexists; (split; [apply G; lazy; reflexivity|reflexivity]).
Qed.

(** ** CONNECT *)
(** The first is lawful, and it is answered with 403 on its head. The
    second has a path and the third a name that was not agreed on: both
    are malformed, and their streams are reset with H3_MESSAGE_ERROR. The
    connection goes on. *)
Definition tunnel more := put_message ([(B ":method",B "CONNECT");(B ":authority",B "a:80")] ++ more) [].
Definition three_tunnels := run_server [H3Begin alpn_h3; came 0 (tunnel []) false; came 4 (tunnel [(B ":path",B "/")]) true; came 8 (tunnel [(B ":scheme",B "https");(B ":path",B "/");(B ":protocol",B "websocket")]) true; came 12 get_plain true].
Theorem connects_apart : runs3 (conn3_server name) (fst three_tunnels) (snd three_tunnels) /\ c_life (snd three_tunnels) = Running3 /\
  exists hello refusal answer, map snd (fst three_tunnels) = [hello;[H3Send 7 [x40] false;H3Send 0 refusal true;H3Quit 0 finished_code];[H3Drop 4 malformed_code];[H3Drop 8 malformed_code];[H3Send 12 answer true]].
Proof. split; [apply feed_runs; constructor|]. split; [lazy; reflexivity|]. do 3 eexists. lazy. reflexivity. Qed.
