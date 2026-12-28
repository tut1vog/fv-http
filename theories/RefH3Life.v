(** What becomes of every request in the closed system with refusals,
    cancellation and GOAWAY.

    [wide3_holds] is for every run of [RefH3Wide], at any moment.  Above
    all, a request ends in one of a few ways, and each can be told from the
    others by both sides ([fate]): it has the right and whole answer; or
    the user has taken it back; or the server has done nothing with it, has
    written nothing for it, and will not; or it is still open. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Origin RefH3Verdict RefH3Speak RefH3Pair RefH3Closed RefH3Offer RefH3Talk RefH3Side RefH3Wide.
From FvHttp Require RefH2App.
Import ListNotations.

Lemma finned_app a b id : finned a id -> finned (a ++ b) id.
Proof. intros (d & I & A). exists d. split; [apply in_or_app; now left|exact A]. Qed.
Lemma ended_app a b id : ended_by a id -> ended_by (a ++ b) id.
Proof. intros (x & I). exists x. apply in_or_app. now left. Qed.
Section Lifecycle.
Variables (here there : bytes) (jobs : list job3).
(** *** The statement *)
(** How the job [j] on stream [id] stands with the client. *)
Definition fate (t : history) c s id j (x : outcome3) :=
  x = Lost3 \/ x = right3 here there j \/
  (x = Cancelled3 /\ In (H3Cancel id) (events3 (of3 false t))) \/
  (sent (acts3 (of3 true t)) id = [] /\
    ((x = WasReset3 rejected_code /\ In (H3Drop id rejected_code) (acts3 (of3 true t))) \/ (x = Unprocessed3 /\ exists n, peer_cut c = Some n /\ c_cut s = Some n /\ n <= id))).
Record Wide3 (c0 s0 : conn3) (t : history) c s : Prop := {
  (** Each side alone keeps what the HF entries ask of it. *)
  w3_client : Http3 c0 (of3 false t) c;
  w3_server : Http3 s0 (of3 true t) s;
  (** Neither gives up the connection; it is closed by the client alone,
      and in order. *)
  w3_never : forall w, c_life c <> Failed3 w /\ c_life s <> Failed3 w;
  w3_closes : (forall code, In (H3Close code) (acts3 (of3 false t)) -> code = finished_code) /\ ~ closes (acts3 (of3 true t));
  (** On every stream, what was read is the start of what was written, and
      a stream whose end was read was read whole; and every message head
      that was read is the instance that was written. *)
  w3_up : flows (of3 false t) (of3 true t);
  w3_down : flows (of3 true t) (of3 false t);
  w3_requests : matched jobs s (of3 true t) c (of3 false t);
  w3_replies : matched jobs c (of3 false t) s (of3 true t);
  (** An answer is written for the request on its stream, once that has
      been read whole; it is the origin server's answer to it, and it is
      written to its end. So none is ever cut short by the server. *)
  w3_cause : forall id, identifiers AtClient Bidi id -> sent (acts3 (of3 true t)) id <> [] -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\
    heard (events3 (of3 true t)) id = put_message (ask3 there j) (job_body j) /\ sent (acts3 (of3 false t)) id = put_message (ask3 there j) (job_body j) /\ finned (events3 (of3 true t)) id /\
    (let r := decide3 here (ask3 there j) (job_body j) in sent (acts3 (of3 true t)) id = put_message (RefH2App.section_of r) (rsp_body r)) /\ ended_by (acts3 (of3 true t)) id /\ forall code, ~ In (H3Drop id code) (acts3 (of3 true t));
  (** The server refuses a request with one code, writes nothing for it, and
      only because the user or the operator wants it so. The client resets
      nothing: its requests are handed over whole. *)
  w3_refused : forall id code, In (H3Drop id code) (acts3 (of3 true t)) -> code = rejected_code /\ sent (acts3 (of3 true t)) id = [] /\ cause t s id;
  w3_kept : forall id code, ~ In (H3Drop id code) (acts3 (of3 false t));
  (** STOP_SENDING goes with a refusal, or with an outcome that ends the
      interest of the client. *)
  w3_quits : (forall id code, In (H3Quit id code) (acts3 (of3 true t)) -> code = rejected_code /\ In (H3Drop id rejected_code) (acts3 (of3 true t))) /\
    forall id code, In (H3Quit id code) (acts3 (of3 false t)) -> code = cancelled_code /\ (In (id,Unprocessed3) (c_got c) \/ In (id,Cancelled3) (c_got c)) /\ cause t s id;
  (** The client has the number of the GOAWAY as the server wrote it, and
      nothing from that number on is ever answered. *)
  w3_goaway : (forall n, peer_cut c = Some n -> c_cut s = Some n) /\ forall n id, c_cut s = Some n -> n <= id -> identifiers AtClient Bidi id -> sent (acts3 (of3 true t)) id = [];
  (** What the client makes of each job, at any time. *)
  w3_results : length (outcomes c) = length jobs /\ forall k j, nth_error jobs k = Some j -> exists x, nth_error (outcomes c) k = Some (stream_of k,x) /\ fate t c s (stream_of k) j x;
  w3_report : forall rs, In (H3Give rs) (acts3 (of3 false t)) -> rs = outcomes c /\ c_life c = Finished3 }.

Variables c0 : conn3.
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Let J := jobs_good _ _ _ Oc.
Let Pc : player c0 (down here there jobs) (up there jobs) := client_player here there jobs J c0 Oc.
Let Ps : player s0 (up there jobs) (down here there jobs) := server_player here there jobs J.
Let Cs : c_server c0 = false := client_side _ _ _ Oc.
Local Abbreviation up_ := (up there jobs).
Local Abbreviation down_ := (down here there jobs).

Lemma stays_closes x0 ins t x : stays x0 ins t x -> (c_server x0 = true -> ~ closes (acts3 t)) /\ (forall code, In (H3Close code) (acts3 t) -> code = finished_code) /\
  (forall rs, In (H3Give rs) (acts3 t) -> rs = outcomes x /\ c_life x = Finished3) /\ (c_life x = Waiting3 \/ c_life x = Running3 -> forall rs, ~ In (H3Give rs) (acts3 t)).
Proof.
  induction 1 as [t _ E|t x _ _ F|t t2 x _ Sv (Lx & a0 & Q & F) E|t t2 x _ (I1 & I2 & I3 & I4) L E].
  - rewrite E. split; [intros _ (k & [])|]. split; [intros ? []|]. split; [intros ? []|intros _ ? []].
  - destruct (no_close _ F) as [N1 N2]. split; [auto|]. split; [intros code I; destruct N1; now exists code|]. split; [intros rs I; destruct (N2 _ I)|auto].
  - split; [congruence|]. rewrite acts3_app, E, app_nil_r, Q. destruct (no_close _ F) as [N1 N2]. split; [|split].
    + intros code I. apply in_app_or in I as [I|[I|[I|[]]]]; [destruct N1; now exists code|discriminate|now injection I].
    + intros rs I. apply in_app_or in I as [I|[I|[I|[]]]]; [destruct (N2 _ I)|injection I as <-; auto|discriminate].
    + rewrite Lx. intros [X|X]; discriminate.
  - specialize (I4 L). rewrite acts3_app. change (acts3 ((H3Ends,lost x) :: t2)) with (lost x ++ acts3 t2). rewrite E, app_nil_r. split; [|split; [|split]].
    + intros Sv. rewrite closes_app. intros [X|X]; [exact (I1 Sv X)|exact (lost_open _ X)].
    + intros code I. apply in_app_or in I as [I|I]; [exact (I2 _ I)|destruct (lost_open x); now exists code].
    + intros rs I. apply in_app_or in I as [I|I]; [destruct (I4 _ I)|]. unfold lost in I. destruct (c_server x); [destruct I|]. destruct I as [I|[]]. injection I as <-. split; reflexivity.
    + intros [X|X]; discriminate X.
Qed.
Lemma ending_there es acts x id : sound es acts x -> replied x id = true -> (forall code, ~ In (H3Drop id code) acts) -> ended_by acts id.
Proof.
  intros So R N. assert (X : shut acts id = true) by (rewrite (co_shut _ _ _ (proj1 (so_core _ _ _ So))); apply over_in; now right).
  unfold shut in X. apply existsb_exists in X as (a & I & E). destruct a as [i b [|]|i code|i code|rs|code]; cbn [shut1] in E; try discriminate; apply Nat.eqb_eq in E; subst i; [exists b; exact I|destruct (N code I)].
Qed.
(** The client asks for everything as soon as it begins. *)
Lemma client_asking t x k j : within c0 down_ t x -> nth_error jobs k = Some j -> identifiers AtClient Bidi (stream_of k) /\ sent (acts3 t) (stream_of k) = written (ask_parts there j) /\ ended_by (acts3 t) (stream_of k).
Proof.
  intros U N. destruct (client_within here _ _ _ Oc _ _ U) as (A & B & C). pose proof (wi_sound _ _ _ _ U) as So. destruct (c_lanes there jobs _ _ _ So A B C _ _ N) as (l & o & _ & _ & O & F & _ & Sn). pose proof (proj1 (so_core _ _ _ So)) as K.
  destruct (out_lane _ _ _ _ _ K O) as (Nu & _). destruct (control_apart false _ Nu) as [N1 N2]. split; [exact Nu|]. split; [rewrite (co_said _ _ _ K) by (rewrite A; assumption); now rewrite O|]. apply (ending_there _ _ _ _ So); [unfold replied; now rewrite O|].
  intros code I. pose proof (wi_acts _ _ _ _ U) as Ac. rewrite Forall_forall in Ac. specialize (Ac _ I). cbn [act_fine] in Ac. rewrite Cs in Ac. destruct Ac. discriminate.
Qed.
Lemma matching3 x0 ins outs x tx x1 t1 t2 y0 ins' outs' y ty y1 u1 u2 (f : job3 -> list part) : went x0 ins tx x t1 t2 x1 -> went y0 ins' ty y u1 u2 y1 -> player x0 ins outs -> player y0 ins' outs' ->
  flows ty tx -> ins = map f jobs -> matched jobs x tx y ty.
Proof.
  intros [E1 U1 S1 A1] [E2 U2 S2 A2] P1 P2 Fl Ei id l L Ne. rewrite S1 in L. change (c_in (with_life x1 (c_life x))) with (c_in x1) in L. pose proof (so_core _ _ _ (wi_sound _ _ _ _ U1)) as K1. pose proof (so_core _ _ _ (wi_sound _ _ _ _ U2)) as K2.
  destruct (in_lane _ _ _ _ _ (proj1 K1) L) as (Nu & _ & Lo). destruct (Fl id) as [(z & Z) _]. rewrite E1, E2, events3_app, acts3_app, heard_app in Z. rewrite (proj1 (sent_still _ _ id A2)), <- app_assoc in Z.
  destruct (crossed _ _ _ _ _ _ _ _ _ K1 K2 Nu Z L Ne) as (o & more & O & Ev & Pl).
  assert (Job : exists k j, id = stream_of k /\ nth_error jobs k = Some j).
  { pose proof (wi_lanes _ _ _ _ U1 _ _ L) as X. destruct (script ins id) as [ps|] eqn:P; [|now destruct X]. rewrite Ei in P. apply script_map in P as (k & j & Ek & _ & N & _). eauto. }
  destruct Job as (k & j & Ek & N). exists k,j,o,more. rewrite S2, S1. change (c_out (with_life y1 (c_life y))) with (c_out y1). change (c_in (with_life x1 (c_life x))) with (c_in x1). repeat (split; [assumption|]).
  intros a h b E. destruct (Pl _ _ _ E) as (i & s & s' & Q & Q'). exists i,s,s'. rewrite E1, E2, events3_app, acts3_app, heard_app, (proj1 (sent_still _ _ id A2)). split; [now apply placed_grow|exact Q'].
Qed.
Lemma unwritten3 x0 ins x tx y ty : opened3 x0 -> stays x0 ins tx x -> Forall (fun a => ~ stream_act a) (acts3 ty) -> flows ty tx -> matched jobs x tx y ty.
Proof.
  intros Op St A Fl. destruct (stays_went _ _ _ _ St) as [[E _]|(t1 & t2 & x1 & [E1 U1 S1 _])]; [now apply unmatched with x0|]. intros id l L Ne. exfalso. apply Ne. rewrite S1 in L. change (c_in (with_life x1 (c_life x))) with (c_in x1) in L. pose proof (proj1 (so_core _ _ _ (wi_sound _ _ _ _ U1))) as K1.
  destruct (in_lane _ _ _ _ _ K1 L) as (Nu & _ & Lo). destruct (Fl id) as [(z & Z) _]. rewrite (proj1 (sent_still [] _ id A) : sent (acts3 ty) id = []) in Z. apply app_eq_nil in Z as [Z _]. rewrite E1, events3_app, heard_app in Z. apply app_eq_nil in Z as [Z _].
  destruct (co_heard _ _ _ K1 _ _ L) as (w & W & _). rewrite Z in W. symmetry in W. destruct (lane_meant _ _ _ _ _ _ [] w Lo (he_trace _ _ _ _ _ _ (co_in _ _ _ K1)) eq_refl W) as (a & b & Y & Ev'). destruct a; [exact Ev'|discriminate].
Qed.
(** The state of a server that has begun, behind what was written. *)
Lemma server_side t s : stays s0 up_ t s -> (Forall (fun a => ~ stream_act a) (acts3 t) /\ c_cut s = None) \/ exists t1 t2 y, t = t1 ++ t2 /\ within s0 up_ t1 y /\ c_server y = true /\ c_name y = here /\ c_cut s = c_cut y /\ Forall (fun a => ~ stream_act a) (acts3 t2) /\
  (forall id, sent (acts3 t) id = sent (acts3 t1) id) /\ forall id code, In (H3Drop id code) (acts3 t) \/ In (H3Quit id code) (acts3 t) -> In (H3Drop id code) (acts3 t1) \/ In (H3Quit id code) (acts3 t1).
Proof.
  intros St. destruct (stays_went _ _ _ _ St) as [[E A]|(t1 & t2 & y & [-> U E A])]; [left; split; [exact A|rewrite E; reflexivity]|right]. destruct (server_within here _ _ _ _ U) as [Sv Nm].
  exists t1,t2,y. do 4 (split; [first [reflexivity|assumption]|]). split; [now rewrite E|]. split; [exact A|]. split; [intros id; rewrite acts3_app; exact (proj1 (sent_still _ _ _ A))|].
  intros id code I. rewrite !acts3_app, !in_app_iff in I. destruct (still_out _ id code A) as [N1 N2]. tauto.
Qed.
Lemma server_silent t s id : stays s0 up_ t s -> In id (c_gone s) -> sent (acts3 t) id = [].
Proof.
  intros St G. destruct (stays_went _ _ _ _ St) as [[E A]|(t1 & t2 & y & [-> U E A])]; [exact (proj1 (sent_still [] _ id A))|]. destruct (server_within here _ _ _ _ U) as [Sv Nm]. rewrite acts3_app, (proj1 (sent_still _ _ _ A)).
  rewrite E in G. exact (t_unserved here there jobs J _ _ _ (wi_sound _ _ _ _ U) Sv Nm (wi_family _ _ _ _ U) (wi_tidy _ _ _ _ U) _ G).
Qed.
Lemma server_drops t s id code : stays s0 up_ t s -> In (H3Drop id code) (acts3 t) \/ In (H3Quit id code) (acts3 t) -> code = rejected_code /\ In id (c_gone s) /\ In (H3Drop id rejected_code) (acts3 t).
Proof.
  intros St I. destruct (stays_went _ _ _ _ St) as [[E A]|(t1 & t2 & y & [-> U E A])]; [destruct (still_out _ id code A); tauto|]. rewrite !acts3_app, !in_app_iff in I. destruct (still_out _ id code A) as [N1 N2].
  pose proof (wi_acts _ _ _ _ U) as Ac. rewrite Forall_forall in Ac. assert (X : code = rejected_code /\ In id (c_gone y)) by (destruct I as [[I|I]|[I|I]]; try contradiction; specialize (Ac _ I); cbn [act_fine] in Ac; change (c_server s0) with true in Ac; cbv iota in Ac; tauto).
  destruct X as [-> G]. split; [reflexivity|]. split; [rewrite E; exact G|]. destruct (wi_gone _ _ _ _ U _ G) as (k & D). pose proof (Ac _ D) as Y. cbn [act_fine] in Y. destruct Y as (_ & -> & _). rewrite acts3_app. apply in_or_app. now left.
Qed.
Lemma server_cut t s n id : stays s0 up_ t s -> c_cut s = Some n -> n <= id -> identifiers AtClient Bidi id -> sent (acts3 t) id = [].
Proof.
  intros St Ct L Nu. destruct (stays_went _ _ _ _ St) as [[E A]|(t1 & t2 & y & [-> U E A])]; [exact (proj1 (sent_still [] _ id A))|]. destruct (server_within here _ _ _ _ U) as [Sv Nm]. pose proof (wi_sound _ _ _ _ U) as So.
  pose proof (proj1 (so_core _ _ _ So)) as K. pose proof (t_serving _ _ _ So Sv) as Sd. rewrite E in Ct. destruct (se_cut _ Sd _ Ct) as (_ & _ & X). destruct (lane_of (m_lanes (c_in y)) id) as [l|] eqn:Ln.
  - destruct (X _ _ L Ln) as [G _]. apply (server_silent _ _ _ St). rewrite E. exact G.
  - rewrite acts3_app, (proj1 (sent_still _ _ _ A)). destruct (control_apart true _ Nu) as [N1 N2]. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). destruct (lane_of (m_lanes (c_out y)) id) as [o|] eqn:O; [|reflexivity].
    destruct (se_said _ Sd _ _ O) as (l & h & X' & _). congruence.
Qed.
Lemma once {A} (l : list (nat * A)) id x y : NoDup (map fst l) -> In (id,x) l -> In (id,y) l -> x = y.
Proof.
  induction l as [|[i z] l IH]; [intros _ []|]. cbn [map fst]. intros N. inversion N as [|? ? N1 N2]; subst. intros [E|I] [E'|I']; [congruence|..|auto].
  - injection E as -> ->. destruct N1. exact (in_map fst _ _ I').
  - injection E' as -> ->. destruct N1. exact (in_map fst _ _ I).
Qed.
Theorem wide3_holds cuts t c s : wide3 cuts c0 s0 t c s -> Wide3 c0 s0 t c s.
Proof.
  intros C. destruct (wide3_joined here _ _ _ Oc _ _ _ _ C) as [[Rc Rs] A1 A2 F1 F2 [T1 T2] Ca].
  pose proof (client_utters here _ _ _ Oc _ _ A1) as Uc. pose proof (server_utters here _ _ _ Oc _ _ A2) as Us. pose proof (pl_opened _ _ _ Pc) as Opc. pose proof (pl_opened _ _ _ Ps) as Ops.
  pose proof (stays_went _ _ _ _ A1) as R1. pose proof (stays_went _ _ _ _ A2) as R2.
  assert (Jx : c_jobs c = jobs).
  { destruct R1 as [[E _]|(t1 & t2 & x1 & [_ U E _])]; rewrite E; [destruct (client_open _ _ _ Oc) as [X _]; now rewrite X|exact (proj2 (proj2 (client_within here _ _ _ Oc _ _ U)))]. }
  assert (Kept : forall id code, ~ In (H3Drop id code) (acts3 (of3 false t))).
  { intros id code I. destruct R1 as [[_ A]|(t1 & t2 & x1 & [E U _ A])]; [exact (proj1 (still_out _ id code A) I)|]. rewrite E, acts3_app in I. apply in_app_or in I as [I|I]; [|exact (proj1 (still_out _ id code A) I)].
    pose proof (wi_acts _ _ _ _ U) as Ac. rewrite Forall_forall in Ac. specialize (Ac _ I). cbn [act_fine] in Ac. rewrite Cs in Ac. destruct Ac. discriminate. }
  assert (Quits : forall id code, In (H3Quit id code) (acts3 (of3 false t)) -> code = cancelled_code /\ (In (id,Unprocessed3) (c_got c) \/ In (id,Cancelled3) (c_got c))).
  { intros id code I. destruct R1 as [[_ A]|(t1 & t2 & x1 & [E U X A])]; [destruct (proj2 (still_out _ id code A) I)|]. rewrite E, acts3_app in I. apply in_app_or in I as [I|I]; [|destruct (proj2 (still_out _ id code A) I)].
    pose proof (wi_acts _ _ _ _ U) as Ac. rewrite Forall_forall in Ac. specialize (Ac _ I). cbn [act_fine] in Ac. rewrite Cs in Ac. destruct Ac as (_ & -> & x & G & D). split; [reflexivity|]. rewrite X. change (c_got (with_life x1 (c_life c))) with (c_got x1). destruct D as [->| ->]; auto. }
  assert (Goaway : forall n, peer_cut c = Some n -> c_cut s = Some n).
  { intros n P. destruct R1 as [[E _]|(t1 & t2 & x1 & [E U X _])].
    - exfalso. rewrite E in P. destruct Opc as [(name & Y)|(name & js & Y)]; [rewrite Y in Cs; discriminate|]. destruct (client_open _ _ _ Y) as [-> _]. discriminate P.
    - apply (cut_known here _ _ _ Oc t1 t2 x1 (of3 true t)); auto; [now rewrite <- E|]. rewrite X in P. exact P. }
  destruct (stays_closes _ _ _ _ A1) as (_ & Cl1 & Gi1 & _). destruct (stays_closes _ _ _ _ A2) as (Cl2 & _).
  constructor; auto.
  - exact (http3_holds _ _ _ Opc Rc).
  - exact (http3_holds _ _ _ Ops Rs).
  - intros w. split; [exact (stays_never _ _ _ _ Opc A1 w)|exact (stays_never _ _ _ _ Ops A2 w)].
  - destruct R1 as [[E1 Q1]|(t1 & t2 & x1 & R1)]; [exact (unwritten3 _ _ _ _ _ _ Ops A2 Q1 F1)|]. destruct R2 as [[E2 _]|(u1 & u2 & y1 & R2)]; [exact (unmatched _ _ _ _ _ _ E2 Ops)|]. exact (matching3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ask_parts there) R2 R1 Ps Pc F1 eq_refl).
  - destruct R2 as [[E1 Q1]|(t1 & t2 & x1 & R2)]; [exact (unwritten3 _ _ _ _ _ _ Opc A1 Q1 F2)|]. destruct R1 as [[E2 _]|(u1 & u2 & y1 & R1)]; [exact (unmatched _ _ _ _ _ _ E2 Opc)|]. exact (matching3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (answer_parts here there) R1 R2 Pc Ps F2 eq_refl).
  - intros id Nu Ne. assert (Nd : forall code, ~ In (H3Drop id code) (acts3 (of3 true t))) by (intros code I; apply Ne; apply (server_silent _ _ _ A2); exact (proj1 (proj2 (server_drops _ _ _ _ A2 (or_introl I))))).
    destruct R2 as [[_ Q]|(t1 & t2 & x1 & [E U _ Q])]; [destruct Ne; exact (proj1 (sent_still [] _ id Q))|].
    pose proof (proj1 (sent_still (acts3 t1) _ id Q)) as Se. assert (Ea : acts3 (of3 true t) = acts3 t1 ++ acts3 t2) by (rewrite E; apply acts3_app). rewrite Ea, Se in *. destruct (server_within here _ _ _ _ U) as [Sv Nm]. pose proof (wi_sound _ _ _ _ U) as So. pose proof (proj1 (so_core _ _ _ So)) as K.
    destruct (control_apart true _ Nu) as [N1 N2]. rewrite (co_said _ _ _ K) in Ne by (rewrite Sv; assumption). destruct (lane_of (m_lanes (c_out x1)) id) as [o|] eqn:O; [|now destruct Ne].
    destruct (t_out here there jobs J _ _ _ So Sv Nm (wi_family _ _ _ _ U) (wi_tidy _ _ _ _ U) _ _ O) as (k & j & l & -> & N & L & W & _ & Sn & Fo & _ & _ & So').
    pose proof (job_fine _ _ J _ _ N) as Jj. exists k,j. split; [reflexivity|]. split; [exact N|]. destruct (whole_flat _ W) as (_ & _ & _ & Fl). destruct (proj1 (wi_tidy _ _ _ _ U) _ _ L Fl) as (es1 & d & es2 & Ev & D1 & D2 & _).
    assert (Fi : finned (events3 (of3 true t)) (stream_of k)) by (exists d; split; [rewrite E, events3_app, Ev; apply in_or_app; left; apply in_or_app; right; now left|auto]).
    destruct (F1 (stream_of k)) as [_ X]. destruct (X Fi) as [X1 (y & X2)]. destruct (ut_ends _ _ _ Uc _ _ X2) as (ps & P & Wr). apply script_map in P as (k' & j' & Ek & _ & N' & ->). apply jobs_apart in Ek as <-. assert (j' = j) as -> by congruence.
    rewrite (sk_written _ _ (asked_so _ _ Jj)) in Wr. split; [congruence|]. split; [exact Wr|]. split; [exact Fi|]. split; [cbv zeta; rewrite (co_said _ _ _ K) by (rewrite Sv; assumption); rewrite O, So'; exact (sn_written _ _ _ (answered_so here _ _ Jj))|].
    split; [|exact Nd]. apply ended_app. apply (ending_there _ _ _ _ So); [unfold replied; now rewrite O|]. intros code I. apply (Nd code). apply in_or_app. now left.
  - intros id code I. destruct (server_drops _ _ _ _ A2 (or_introl I)) as (-> & G & _). split; [reflexivity|]. split; [exact (server_silent _ _ _ A2 G)|]. exact (Ca true id _ (or_introl I)).
  - split; [intros id code I; destruct (server_drops _ _ _ _ A2 (or_intror I)) as (-> & _ & D); auto|]. intros id code I. destruct (Quits _ _ I) as [E G]. split; [exact E|]. split; [exact G|]. exact (Ca false id _ (or_intror I)).
  - split; [exact Goaway|]. intros n id Ct L Nu. exact (server_cut _ _ _ _ A2 Ct L Nu).
  - split; [exact (outcomes_size _ _ Jx)|]. intros k j N. rewrite (outcomes_at _ _ _ _ Jx N). eexists. split; [reflexivity|]. pose proof (find_got (stream_of k) (c_got c)) as X. destruct (find _ _) as [y|]; [right|now left].
    destruct R1 as [[E _]|(t1 & t2 & x1 & [Et U E _])].
    + rewrite E in X. destruct (client_open _ _ _ Oc) as [Y _]. rewrite Y in X. destruct X.
    + pose proof X as X0. rewrite E in X. change (c_got (with_life x1 (c_life c))) with (c_got x1) in X. destruct (client_within here _ _ _ Oc _ _ U) as (B1 & B2 & B3). pose proof (wi_sound _ _ _ _ U) as So. pose proof (as_once _ _ _ (a_asking _ _ _ So B1)) as Un.
      destruct (a_outcome here there jobs J _ _ _ So B1 B2 B3 (client_offered here _ _ _ Oc _ _ U) (wi_tidy _ _ _ _ U) _ _ X) as (k' & j' & Ek & N' & R). apply jobs_apart in Ek as <-. assert (j' = j) as -> by congruence. destruct R as [->|R]; [now left|right].
      assert (Ev : forall e, In e (events3 t1) -> In e (events3 (of3 false t))) by (intros e I; rewrite Et, events3_app; apply in_or_app; now left).
      destruct (client_asking _ _ _ _ U N) as (Nu & _). destruct (snd y) as [st b|code| | | |] eqn:Y; cbn [ground3] in R; try contradiction.
      * right. destruct (proj1 T1 _ _ (Ev _ R)) as [D|Q].
        -- destruct (server_drops _ _ _ _ A2 (or_introl D)) as (-> & G & _). split; [exact (server_silent _ _ _ A2 G)|]. left. auto.
        -- exfalso. destruct (Quits _ _ Q) as [_ G]. rewrite E in G. change (c_got (with_life x1 (c_life c))) with (c_got x1) in G. destruct G as [G|G]; pose proof (once _ _ _ _ Un X G); discriminate.
      * right. destruct R as (n & P & L). assert (P' : peer_cut c = Some n) by (rewrite E; exact P). pose proof (Goaway _ P') as Ct. split; [exact (server_cut _ _ _ _ A2 Ct L Nu)|]. right. split; [reflexivity|]. exists n. auto.
      * left. split; [reflexivity|]. exact (Ev _ R).
Qed.
End Lifecycle.
