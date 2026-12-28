(** The reference programs as others may use them.

    [execution] of [RefHFConforms] is one program by itself, against any
    peer. An [assembly] here is several of them that talk to each other and
    to nobody else: over HTTP/1.1 a client, a proxy and its origin servers;
    over HTTP/2 and HTTP/3 a client and a server, over HTTP/3 with the
    static table of field lines alone or with the dynamic one.

    - [assembly_conforms]: whatever the transport does, each program in it
      has done one of its own executions, has not given up, and meets the
      entries of HF.
    - [flows_kept]: on every HTTP/3 stream, what an end has read is the start of
      what the other has written.
    - [tables_meet]: over HTTP/3 with the dynamic table, the encoder of one
      end and the decoder of the other stand to each other as
      [RefH3Joint.joined] says, at every moment and in both directions,
      each direction with the capacity that its reader has announced. This
      is a statement on whole executions; [joined] alone is one on states.
    - [reference_conforms]: the one statement for everything that has been
      proved of a single program.

    An assembly says nothing of a peer that is not one of these programs.
    With the dynamic table, the execution that conforms is that of the
    controller inside ([t]); [RefH3Finish.Deep3] and [RefH3Any.Dynamic3] bind it to
    the octets that were really exchanged. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import RefHFConforms.
From FvHttp Require Import Bytes HFAuthority.
From FvHttp Require HFOrigin RefH3 HFH2Control HFH3Control HFH3Transport RefUser RefRelay RefClosed RefH2Run RefH2Pair RefH2Closed RefH2Conform RefH3App RefH3Wire RefH3Run RefH3Safe RefH3Fault RefH3Mind RefH3Pair RefH3Closed
  RefH3Wide RefH3Life RefH3Joint RefH3Link RefH3Follow RefH3Dynamic RefH3Inlet RefH3Twin RefH3Deep RefH3Finish RefH3Lone RefH3Tried RefH3Any.
Import ListNotations.

Inductive assembly :=
| Chain1 (m t h b : bytes) (chunk expect up : bool) (count : nat) (serial : bool) (u0 : RefUser.user) (y : RefClosed.system)
| Pair2 (cuts : bool) (jobs : list RefH2Run.job) (c0 s0 : RefH2Run.mux) (z : list (HFH2Control.endpoint * RefH2Run.act)) (c s : RefH2Run.mux)
| Pair3 (cuts : bool) (here there : bytes) (jobs : list RefH3App.job3) (c0 : RefH3Run.conn3) (z : RefH3Pair.history) (c s : RefH3Run.conn3)
| Tables3 (cuts : bool) (here there : bytes) (jobs : list RefH3App.job3) (c0 : RefH3Run.conn3) (room wait : bool -> nat) (T : RefH3Pair.history) (c s : RefH3Dynamic.dyn3) (t : RefH3Pair.history).

(** [cuts]: the connection may break. *)
Definition Assembled a := match a with
  | Chain1 m t h b chunk expect up count serial u0 y => RefUser.user_session m t h b chunk expect up count serial = Some u0 /\ RefClosed.Closed u0 y
  | Pair2 cuts jobs c0 s0 z c s => RefH2Run.mux_client jobs = Some c0 /\ RefH2Run.mux_server = Some s0 /\ RefH2Pair.closed cuts c0 s0 z c s
  | Pair3 cuts here there jobs c0 z c s => RefH3Run.conn3_client there jobs = Some c0 /\ RefH3Wide.wide3 cuts c0 (RefH3Run.conn3_server here) z c s
  | Tables3 cuts here there jobs c0 room wait T c s t => RefH3Run.conn3_client there jobs = Some c0 /\ (forall w, room w < RefH3Wire.vlimit /\ wait w < RefH3Wire.vlimit) /\
      RefH3Twin.deep3 cuts (RefH3Dynamic.dyn3_open c0 (room false) (wait false)) (RefH3Dynamic.dyn3_open (RefH3Run.conn3_server here) (room true) (wait true)) T c s /\
      RefH3Finish.Deep3 here there jobs c0 room wait cuts T c s t end.

(** What each of the programs has done. *)
Definition parties a := match a with
  | Chain1 m t h b chunk expect up count serial _ y => Client1 m t h b chunk expect up count serial (RefClosed.y_user y) :: Proxy1 (RefClosed.y_trace y) (RefClosed.y_relay y) :: map (fun p => Server1 (fst p) (snd p)) (RefClosed.y_desks y)
  | Pair2 _ _ c0 s0 z c s => [Mux2 c0 (RefH2Pair.by_side HFH2Control.Client z) c;Mux2 s0 (RefH2Pair.by_side HFH2Control.Server z) s]
  | Pair3 _ here _ _ c0 z c s => [Quic3 c0 (RefH3Pair.of3 false z) c;Quic3 (RefH3Run.conn3_server here) (RefH3Pair.of3 true z) s]
  | Tables3 _ here _ _ c0 _ _ _ c s t => [Quic3 c0 (RefH3Pair.of3 false t) (RefH3Dynamic.y_base c);Quic3 (RefH3Run.conn3_server here) (RefH3Pair.of3 true t) (RefH3Dynamic.y_base s)] end.

(** Every run of the two programs with the dynamic table is one. *)
Theorem tables_assembled cuts here there jobs c0 room wait T c s : RefH3Run.conn3_client there jobs = Some c0 -> (forall w, room w < RefH3Wire.vlimit /\ wait w < RefH3Wire.vlimit) ->
  RefH3Twin.deep3 cuts (RefH3Dynamic.dyn3_open c0 (room false) (wait false)) (RefH3Dynamic.dyn3_open (RefH3Run.conn3_server here) (room true) (wait true)) T c s ->
  exists t, Assembled (Tables3 cuts here there jobs c0 room wait T c s t).
Proof. intros Oc Sm D. destruct (RefH3Finish.deep3_holds here there jobs c0 room wait Oc Sm _ _ _ _ D) as (t & H). exists t. exact (conj Oc (conj Sm (conj D H))). Qed.

Section Conform.
Context {Addr Cert : Type} (W : world Addr Cert) (ch : channel Addr Cert) (o : HFOrigin.origin) (h2c : HFOrigin.origin -> Prop).
Lemma wide_parties cuts here there jobs c0 z c s : RefH3Run.conn3_client there jobs = Some c0 -> RefH3Wide.wide3 cuts c0 (RefH3Run.conn3_server here) z c s ->
  Forall (fun e => RefExec e /\ ~ Aborted e /\ (EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e)) [Quic3 c0 (RefH3Pair.of3 false z) c;Quic3 (RefH3Run.conn3_server here) (RefH3Pair.of3 true z) s].
Proof.
  intros Oc C. destruct (RefH3Wide.wide3_runs _ _ _ _ _ _ C) as [Rc Rs]. destruct (proj1 (http3_wide W ch o h2c here there jobs c0 Oc) _ _ _ _ C) as (A & B & Nc & Ns & _).
  constructor; [|constructor; [|constructor]]; (split; [split; [|assumption]|auto]); [right; eauto|left; eexists; reflexivity].
Qed.
Theorem assembly_conforms a : Assembled a -> Forall (fun e => RefExec e /\ ~ Aborted e /\ (EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e)) (parties a).
Proof.
  destruct a as [m t h b chunk expect up count serial u0 y|cuts jobs c0 s0 z c s|cuts here there jobs c0 z c s|cuts here there jobs c0 room wait T c s t]; cbn [Assembled parties].
  - intros [O C]. destruct (closed_conforms W ch o h2c _ _ _ _ _ _ _ _ _ _ _ O C) as (_ & A & B & D). destruct (RefClosed.closed_runs _ _ C) as (R1 & R2 & R3).
    constructor; [split; [exists u0; auto|split; [exact (fun X => X)|exact A]]|]. constructor; [split; [exact R2|split; [exact (fun X => X)|auto]]|].
    apply Forall_map, Forall_forall. intros [d k] I. rewrite Forall_forall in R3. split; [exact (R3 _ I)|split; [exact (fun X => X)|]]. intros _. exact (D _ _ I).
  - intros (Oc & Os & C). destruct (RefH2Pair.closed_runs _ _ _ _ _ _ C) as [Rc Rs]. destruct (proj1 (http2_closed W ch o h2c jobs c0 s0 Oc Os) _ _ _ _ C) as (A & B & Nc & Ns & _).
    constructor; [|constructor; [|constructor]]; (split; [split; [|assumption]|auto]); [right; eauto|left; exact Os].
  - intros [Oc C]. now apply (wide_parties cuts here there jobs).
  - intros (Oc & _ & _ & H). apply (wide_parties cuts here there jobs); [exact Oc|exact (RefH3Finish.d3_wide _ _ _ _ _ _ _ _ _ _ _ H)].
Qed.
End Conform.

(** ** Everything at once *)
(** The first part is one program with any peer, over HTTP/1.1, HTTP/2 and
    HTTP/3; the second adds the dynamic table to HTTP/3, again with any
    peer; the third is the programs among themselves. *)
Theorem reference_conforms {Addr Cert : Type} (W : world Addr Cert) ch o h2c :
  (forall e, RefExec e -> (EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e) /\ (Aborted e -> PermittedAbort e)) /\
  (forall c0 room wait T y, RefH3Run.opened3 c0 -> RefH3Lone.lone (RefH3Dynamic.dyn3_open c0 room wait) T y -> exists t c, RefH3Any.Dynamic3 c0 room wait T y t c /\ RefExec (Quic3 c0 t c) /\
    forall w, RefH3Run.c_life (RefH3Dynamic.y_base y) = RefH3Run.Failed3 w -> RefH3Fault.blame3 w <> RefH3Fault.OfThisSide /\ (RefH3Tried.modest (RefH3Dynamic.y_in y) -> RefH3Any.Given_up c0 room wait T y w)) /\
  forall a, Assembled a -> Forall (fun e => RefExec e /\ ~ Aborted e /\ (EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e)) (parties a).
Proof.
  split; [|split].
  - intros e R. split; [|exact (ref_aborts e R)]. intros E. destruct e as [t k|m t h b chunk expect up count serial u|t r|m0 t m|c0 t c].
    + exact (proj1 (http1_conforms W ch o h2c _ R I I)).
    + exact (proj1 (http1_conforms W ch o h2c _ R I E)).
    + exact (proj1 (http1_conforms W ch o h2c _ R I I)).
    + exact (proj1 (http2_conforms W ch o h2c _ _ _ R E)).
    + exact (proj1 (http3_conforms W ch o h2c _ _ _ R E)).
  - intros c0 room wait T y Op Lo. destruct (http3_dynamic_conforms W ch o h2c _ _ _ _ _ Op Lo) as (t & c & D & R & _ & _ & _ & F). exists t,c. auto.
  - exact (assembly_conforms W ch o h2c).
Qed.

(** ** What the two ends of HTTP/3 have to do with each other *)
(** [w]: the end that writes; [true] is the server. *)
Definition follows (z : RefH3Pair.history) := forall w id, exists more, RefH3Safe.heard (RefH3Safe.events3 (RefH3Pair.of3 (negb w) z)) id ++ more = RefH3Safe.sent (RefH3Safe.acts3 (RefH3Pair.of3 w z)) id.
Lemma follows_step cuts z who e a : follows z -> RefH3Safe.idle3 e \/ RefH3Wide.carries cuts (RefH3Pair.of3 (negb who) z) (RefH3Pair.of3 who z) e -> follows (z ++ [(who,(e,a))]).
Proof.
  intros F B w id. rewrite !RefH3Pair.of3_snoc. destruct (F w id) as (more & M). destruct (Bool.eqb w who) eqn:Q.
  - apply Bool.eqb_prop in Q as ->. replace (Bool.eqb (negb who) who) with false by now destruct who. rewrite app_nil_r, RefH3Safe.acts3_snoc, RefH3Safe.sent_app. eexists. rewrite app_assoc, M. reflexivity.
  - assert (E : negb w = who) by (destruct w, who; auto; discriminate). rewrite E, Bool.eqb_reflx, app_nil_r in *. rewrite <- E, Bool.negb_involutive in B. rewrite RefH3Safe.events3_snoc, RefH3Safe.heard_snoc.
    assert (Calm : RefH3Safe.heard1 id e = [] -> exists more', (RefH3Safe.heard (RefH3Safe.events3 (RefH3Pair.of3 who z)) id ++ RefH3Safe.heard1 id e) ++ more' = RefH3Safe.sent (RefH3Safe.acts3 (RefH3Pair.of3 w z)) id).
    { intros N. exists more. rewrite N. now rewrite app_nil_r. }
    destruct B as [[->|(j & ->)]|B]; [now apply Calm|now apply Calm|]. destruct B as [|d rest _ _ _ Eq _ _| | |]; try now apply Calm. rewrite E in Eq.
    destruct (RefH3.r3_sid d =? id) eqn:I; [|apply Calm; cbn; now rewrite I]. apply Nat.eqb_eq in I as <-. exists rest. cbn. rewrite Nat.eqb_refl, <- app_assoc. exact Eq.
Qed.
Lemma follows_open : follows [].
Proof. intros w id. exists []. now destruct w. Qed.
(** On every stream of either kind of HTTP/3 assembly. *)
Theorem flows_kept a : Assembled a -> match a with Pair3 _ _ _ _ _ z _ _ | Tables3 _ _ _ _ _ _ _ z _ _ _ => follows z | _ => True end.
Proof.
  destruct a as [| |cuts here there jobs c0 z c s|cuts here there jobs c0 room wait T c s t]; cbn [Assembled]; try exact (fun _ => I).
  - intros [_ C]. induction C as [|z c s e _ F B|z c s e _ F B]; [exact follows_open|exact (follows_step _ _ false _ _ F B)|exact (follows_step _ _ true _ _ F B)].
  - intros (_ & _ & C & _). induction C as [|z c s e _ F B|z c s e _ F B]; [exact follows_open|exact (follows_step _ _ false _ _ F B)|exact (follows_step _ _ true _ _ F B)].
Qed.

(** One direction of the dynamic table. [e] is the encoder of the writer,
    or a fresh one as long as it has none; [x] are the instructions, [fb]
    the acknowledgments and [due] the field sections that are still on
    their way or waiting. *)
Theorem tables_meet cuts here there jobs c0 room wait T c s t w : Assembled (Tables3 cuts here there jobs c0 room wait T c s t) ->
  exists e x fb due, RefH3Joint.joined (room (negb w)) (wait (negb w)) e x fb (RefH3Mind.m_dec (RefH3Dynamic.y_in (if w then c else s))) due /\ RefH3Link.stands (room (negb w)) (wait (negb w)) (RefH3Dynamic.y_enc (if w then s else c)) e.
Proof.
  intros (Oc & Sm & D & _). destruct (RefH3Deep.deep3_twin here there jobs c0 cuts room wait Oc Sm _ _ _ D) as (t' & l & d & M).
  destruct (RefH3Inlet.wo_link _ _ _ _ _ _ _ _ _ _ _ _ _ (RefH3Twin.tw_over _ _ _ _ _ _ _ _ _ _ (RefH3Deep.mi_twin _ _ _ _ _ _ _ _ _ _ _ _ M) w)) as (e & x & W & z & past & fb & due & [A _ En _ _ _]).
  exists e,x,fb,due. pose proof (RefH3Follow.go_joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (RefH3Link.rw_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A)) as J. destruct w; exact (conj J En).
Qed.
