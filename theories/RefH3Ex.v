(** Runs of the HTTP/3 programs, computed. They show that the general
    theorems speak of something: requests are answered between the two
    programs, a section that refers to the peer's dynamic table waits for
    it, and each of the three causes for giving up is met. [vm_compute]
    would evaluate the constant 256^7 of [RefH3Wire.top] first. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes HFUri HFH3Session HFH3SessionPolicy RefH3 RefH3App RefH3Run RefH3Safe RefH3Fault RefH3Origin RefH3Pair RefH3Closed.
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
