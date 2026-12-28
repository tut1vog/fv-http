(** What holds of the closed system of the two HTTP/3 programs, and that
    it comes to its end.

    [closed3_holds] is for every run of [RefH3Pair], however the octets are
    cut, whatever overtakes what, and wherever the connection breaks.
    [closed3_ends] too: a run has no more events than there are octets and
    streams.  [closed3_done] is for the runs in which the connection does
    not break: one that can go no further has answered every job.  So it is
    enough that the transport goes on while it can ([fair_finishes]); no
    order among the streams is asked for. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Origin RefH3Verdict RefH3Speak RefH3Pair.
From FvHttp Require RefH2App.
Import ListNotations.

(** ** The state behind a run *)
(** The last one with the connection open; after it nothing is written. *)
Record rests x0 ins (t : trace3) x t1 t2 x1 : Prop := {
  rs_run : t = t1 ++ t2;
  rs_under : under x0 ins t1 x1;
  rs_state : x = with_life x1 (c_life x);
  rs_acts : Forall (fun a => ~ stream_act a) (acts3 t2) }.
Lemma stands_rests x0 ins t x : stands x0 ins t x -> (x = with_life x0 (c_life x) /\ Forall (fun a => ~ stream_act a) (acts3 t)) \/ exists t1 t2 x1, rests x0 ins t x t1 t2 x1.
Proof.
  intros [|t' x' (U & _)|t1 t2 x' U _ _ E|t' x' [[-> ->]|(U & _)]].
  - left. split; [apply life_same|constructor].
  - right. exists t',[],x'. constructor; [now rewrite app_nil_r|exact U|apply life_same|constructor].
  - right. exists t1,t2,x'. constructor; [reflexivity|exact U|apply life_same|rewrite E; constructor].
  - left. split; [reflexivity|]. unfold acts3. cbn. rewrite app_nil_r. apply lost_apart.
  - right. exists t',[(H3Ends,lost x')],x'. constructor; [reflexivity|exact U|reflexivity|]. unfold acts3. cbn. rewrite app_nil_r. apply lost_apart.
Qed.
Lemma placed_grow xs id x w k h i s : placed xs id x k h i s -> placed xs id (x ++ w) k h i s.
Proof.
  intros [A B C D]. constructor; auto. destruct (instances_grow id x w) as (more & ->). rewrite nth_error_app1; [exact A|]. apply nth_error_Some. congruence.
Qed.

Lemma no_close acts : Forall stream_act acts -> ~ closes acts /\ forall rs, ~ In (H3Give rs) acts.
Proof. intros F. rewrite Forall_forall in F. split; [intros (code & I)|intros rs I]; exact (F _ I). Qed.

Lemma closes_app a b : closes (a ++ b) <-> closes a \/ closes b.
Proof. unfold closes. split; [intros (k & I); apply in_app_or in I as [I|I]; eauto|intros [(k & I)|(k & I)]; exists k; apply in_or_app; auto]. Qed.
Lemma stands_over x0 ins t x : stands x0 ins t x -> In H3Ends (events3 t) -> c_life x = Finished3.
Proof.
  intros [|t' x' (U & _)|t1 t2 x' _ _ [F _] _|t' x' _] I; [destruct I| |exact F|reflexivity]. destruct (supplied_events _ _ _ (un_family _ _ _ _ U) _ I) as [X|(d & X)]; discriminate.
Qed.
Lemma stands_ways x0 ins t x : stands x0 ins t x -> (t = [] /\ x = x0) \/ running x0 ins t x \/ (c_server x0 = false /\ c_life x = Finished3 /\ closes (acts3 t)) \/ (c_life x = Finished3 /\ In H3Ends (events3 t)).
Proof.
  intros [|t' x' On|t1 t2 x' _ Sv (F & a0 & Q & _) Q2|t' x' _]; [now left|right; now left|right; right; left|right; right; right].
  - split; [exact Sv|]. split; [exact F|]. rewrite acts3_app, Q2, app_nil_r, Q. exists finished_code. apply in_or_app. right. right. now left.
  - split; [reflexivity|]. rewrite events3_snoc. apply in_or_app. right. now left.
Qed.
Lemma lost_open x : ~ closes (lost x). Proof. unfold lost. destruct (c_server x); intros (k & I); [destruct I|destruct I as [I|[]]; discriminate]. Qed.

Lemma stands_closes x0 ins t x : stands x0 ins t x -> (c_server x0 = true -> ~ closes (acts3 t)) /\ (forall code, In (H3Close code) (acts3 t) -> code = finished_code) /\
  forall rs, In (H3Give rs) (acts3 t) -> rs = outcomes x /\ c_life x = Finished3.
Proof.
  intros [|t' x' (_ & _ & F)|t1 t2 x' _ Sv (Lx & a0 & Q & F) Q2|t' x' Z].
  - split; [intros _ (k & [])|]. split; intros ? [].
  - destruct (no_close _ F) as [N1 N2]. split; [auto|]. split; [intros code I; destruct N1; now exists code|intros rs I; destruct (N2 _ I)].
  - split; [congruence|]. rewrite acts3_app, Q2, app_nil_r, Q. destruct (no_close _ F) as [N1 N2]. split.
    + intros code I. apply in_app_or in I as [I|[I|[I|[]]]]; [destruct N1; now exists code|discriminate|now injection I].
    + intros rs I. apply in_app_or in I as [I|[I|[I|[]]]]; [destruct (N2 _ I)|injection I as <-; auto|discriminate].
  - rewrite acts3_snoc. assert (N : ~ closes (acts3 t') /\ forall rs, ~ In (H3Give rs) (acts3 t')) by (destruct Z as [[-> _]|(_ & _ & F)]; [split; [intros (k & [])|intros rs []]|exact (no_close _ F)]). destruct N as [N1 N2].
    assert (N3 : ~ closes (acts3 t' ++ lost x')) by (rewrite closes_app; intros [X|X]; [exact (N1 X)|exact (lost_open _ X)]). split; [auto|]. split; [intros code I; destruct N3; now exists code|].
    intros rs I. apply in_app_or in I as [I|I]; [destruct (N2 _ I)|]. unfold lost in I. destruct (c_server x'); [destruct I|]. destruct I as [I|[]]. injection I as <-. split; reflexivity.
Qed.

(** ** Counting events *)
Definition finnedb (es : list event3) id := existsb (fun e => match e with H3Came d => (r3_sid d =? id) && r3_fin d | _ => false end) es.
Lemma finnedb_ok es id : finnedb es id = true <-> finned es id.
Proof.
  unfold finnedb, finned. rewrite existsb_exists. split.
  - intros (e & I & E). destruct e as [|d| | | | |]; try discriminate. apply andb_true_iff in E as [A B]. apply Nat.eqb_eq in A. eauto.
  - intros (d & I & A & B). exists (H3Came d). split; [exact I|]. now rewrite (proj2 (Nat.eqb_eq _ _) A), B.
Qed.
Definition weight3 es id := length (heard es id) + if finnedb es id then 1 else 0.
Definition load ids es := list_sum (map (weight3 es) ids).
Definition over (es : list event3) := existsb (fun e => match e with H3Ends => true | _ => false end) es.
Lemma over_ok es : over es = true <-> In H3Ends es.
Proof. unfold over. rewrite existsb_exists. split; [intros (e & I & E); destruct e; try discriminate; exact I|intros I; exists H3Ends; auto]. Qed.
Lemma weight_grows es e id : weight3 es id <= weight3 (es ++ [e]) id.
Proof. unfold weight3, finnedb. rewrite heard_snoc, length_app, existsb_app. destruct (existsb _ es); cbn [orb]; lia. Qed.
Lemma load_grows ids es e : load ids es <= load ids (es ++ [e]).
Proof. unfold load. induction ids as [|id ids IH]; cbn [map list_sum fold_right]; [lia|]. pose proof (weight_grows es e id). unfold list_sum in IH. lia. Qed.
Lemma load_came ids es d : In (r3_sid d) ids -> ~ finned es (r3_sid d) -> r3_data d <> [] \/ r3_fin d = true -> load ids es < load ids (es ++ [H3Came d]).
Proof.
  intros I N Some. assert (W : weight3 es (r3_sid d) < weight3 (es ++ [H3Came d]) (r3_sid d)).
  { unfold weight3. assert (F : finnedb es (r3_sid d) = false) by (apply Bool.not_true_iff_false; now rewrite finnedb_ok). rewrite F, heard_snoc, length_app. cbn [heard1]. rewrite Nat.eqb_refl. unfold finnedb in *. rewrite existsb_app, F. cbn [existsb orb]. rewrite Nat.eqb_refl, orb_false_r. cbn [andb].
    destruct Some as [D| ->]; [destruct (r3_data d); [now destruct D|cbn [length]; lia]|lia]. }
  unfold load. induction ids as [|id ids IH]; [destruct I|]. cbn [map list_sum fold_right]. pose proof (load_grows ids es (H3Came d)) as G. unfold load in G. unfold list_sum in *. pose proof (weight_grows es (H3Came d) id). destruct I as [->|I]; [lia|]. specialize (IH I). lia.
Qed.
(** Every event but the first and the last brings an octet or an end. *)
Definition counted3 ids (es : list event3) := length es <= load ids es + match es with [] => 0 | _ => 1 end + if over es then 1 else 0.

Section Closed.
Variables (here there : bytes) (jobs : list job3).
(** *** The statement *)
(** What the reader [x] has of a request stream, with the job it is for:
    event for event the start of what the writer [y] has written there,
    and each head is the instance that was written, with its stream, its
    ordinal and its place among the octets. *)
Definition matched x tx y ty := forall id l, lane_of (m_lanes (c_in x)) id = Some l -> l_events l <> [] ->
  exists k j o more, id = stream_of k /\ nth_error jobs k = Some j /\ lane_of (m_lanes (c_out y)) id = Some o /\ l_events o = l_events l ++ more /\
    forall a h b, l_events l = a ++ Headers h :: b -> exists i s s', placed (m_log (c_in x)) id (heard (events3 tx) id) (head_count a) h i s /\ placed (m_log (c_out y)) id (sent (acts3 ty) id) (head_count a) h i s'.
(** The report when each job has its answer. *)
Definition all_right := map (fun p => (stream_of (fst p),right3 here there (snd p))) (combine (seq 0 (length jobs)) jobs).
Record Closed3 (c0 s0 : conn3) (t : history) c s : Prop := {
  (** Each side alone keeps what the HF entries ask of it. *)
  c3_client : Http3 c0 (of3 false t) c;
  c3_server : Http3 s0 (of3 true t) s;
  (** Neither gives up, or breaks off or refuses a stream; the connection
      is closed by the client alone, and in order. *)
  c3_never : forall w, c_life c <> Failed3 w /\ c_life s <> Failed3 w;
  c3_mild : mild (acts3 (of3 false t)) /\ mild (acts3 (of3 true t));
  c3_closes : (forall code, In (H3Close code) (acts3 (of3 false t)) -> code = finished_code) /\ ~ closes (acts3 (of3 true t));
  (** On every stream, what was read is the start of what was written, and
      a stream whose end was read was read whole. *)
  c3_up : flows (of3 false t) (of3 true t);
  c3_down : flows (of3 true t) (of3 false t);
  (** Which message is which. *)
  c3_requests : matched s (of3 true t) c (of3 false t);
  c3_replies : matched c (of3 false t) s (of3 true t);
  (** An answer is written for the request on its stream, once that has
      been read whole, and it is the origin server's answer to it. *)
  c3_cause : forall id, identifiers AtClient Bidi id -> sent (acts3 (of3 true t)) id <> [] -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\
    heard (events3 (of3 true t)) id = put_message (ask3 there j) (job_body j) /\ sent (acts3 (of3 false t)) id = put_message (ask3 there j) (job_body j) /\ finned (events3 (of3 true t)) id /\
    let r := decide3 here (ask3 there j) (job_body j) in sent (acts3 (of3 true t)) id = put_message (RefH2App.section_of r) (rsp_body r) /\ ended_by (acts3 (of3 true t)) id;
  (** What the client makes of each job, at any time: its answer, or that
      there is none yet.  A report says this and nothing else. *)
  c3_results : length (outcomes c) = length jobs /\ forall k j, nth_error jobs k = Some j -> exists x, nth_error (outcomes c) k = Some (stream_of k,x) /\ (x = right3 here there j \/ x = Lost3);
  c3_report : forall rs, In (H3Give rs) (acts3 (of3 false t)) -> rs = outcomes c /\ c_life c = Finished3 }.

Variables c0 : conn3.
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Let J := jobs_good _ _ _ Oc.
Let Pc := party_c here _ _ _ Oc.
Let Ps := party_s here _ _ _ Oc.
Let Cs := client_side _ _ _ Oc.
Local Abbreviation up_ := (up there jobs).
Local Abbreviation down_ := (down here there jobs).

(** *** A client and a server that have begun *)
Lemma client_names t x : under c0 down_ t x -> c_server x = false /\ c_name x = there /\ c_jobs x = jobs.
Proof. intros U. destruct (un_forth _ _ _ _ U) as (A & B & C & _). destruct (client_open _ _ _ Oc) as [E _]. rewrite E in A, B, C. auto. Qed.
Lemma server_names t x : under s0 up_ t x -> c_server x = true /\ c_name x = here.
Proof. intros U. destruct (un_forth _ _ _ _ U) as (A & B & _). auto. Qed.
Lemma client_family t x : under c0 down_ t x -> supplied false down_ (events3 t).
Proof. intros U. rewrite <- Cs. exact (un_family _ _ _ _ U). Qed.
Lemma ended_there t x0 ins x id : under x0 ins t x -> replied x id = true -> ended_by (acts3 t) id.
Proof.
  intros U R. assert (X : shut (acts3 t) id = true) by (rewrite (co_shut _ _ _ (proj1 (so_core _ _ _ (un_sound _ _ _ _ U)))); apply over_in; now right).
  unfold shut in X. apply existsb_exists in X as (a & I & E). destruct a as [i b [|]|i code|i code|rs|code]; cbn [shut1] in E; try discriminate; apply Nat.eqb_eq in E; subst i; [exists b; exact I|destruct (proj1 (un_mild _ _ _ _ U id code) I)].
Qed.
(** The client asks for everything as soon as it begins. *)
Lemma client_asked t x k j : under c0 down_ t x -> nth_error jobs k = Some j -> identifiers AtClient Bidi (stream_of k) /\ sent (acts3 t) (stream_of k) = written (ask_parts there j) /\ ended_by (acts3 t) (stream_of k).
Proof.
  intros U N. destruct (client_names _ _ U) as (A & B & C). pose proof (un_sound _ _ _ _ U) as So. destruct (c_lanes there jobs _ _ _ So A B C _ _ N) as (l & o & _ & _ & O & F & _ & Sn). pose proof (proj1 (so_core _ _ _ So)) as K.
  destruct (out_lane _ _ _ _ _ K O) as (Nu & _). destruct (control_apart false _ Nu) as [N1 N2]. split; [exact Nu|]. split; [rewrite (co_said _ _ _ K) by (rewrite A; assumption); now rewrite O|]. apply (ended_there _ _ _ _ _ U). unfold replied. now rewrite O.
Qed.
Lemma got_right t x k j : under c0 down_ t x -> all_got x = true -> nth_error jobs k = Some j -> In (stream_of k,right3 here there j) (c_got x).
Proof.
  intros U G N. destruct (client_names _ _ U) as (A & B & C). pose proof (un_sound _ _ _ _ U) as So. destruct (c_lanes there jobs _ _ _ So A B C _ _ N) as (l & _ & L & _). unfold all_got in G. rewrite forallb_forall in G.
  assert (I : In (stream_of k) (lane_ids (c_in x))) by (unfold lane_ids; destruct (lane_in _ _ _ L) as [I <-]; now apply in_map). specialize (G _ I). unfold got in G. apply existsb_exists in G as ((a & y) & G & E). cbn [fst] in E. apply Nat.eqb_eq in E. subst a.
  destruct (c_right here there jobs J _ _ _ So A B C (client_family _ _ U) (un_tidy _ _ _ _ U) _ _ G) as (k' & j' & Ek & N' & ->). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). congruence.
Qed.
Lemma outcomes_life x l : outcomes (with_life x l) = outcomes x. Proof. reflexivity. Qed.
Lemma nth_seq {A} (l : list A) : forall n k, nth_error (combine (seq n (length l)) l) k = option_map (pair (n + k)) (nth_error l k).
Proof. induction l as [|x l IH]; intros n [|k]; cbn [length seq combine nth_error option_map]; try reflexivity; [now rewrite Nat.add_0_r|]. rewrite IH. now rewrite Nat.add_succ_r. Qed.
Lemma outcomes_at x k j : c_jobs x = jobs -> nth_error jobs k = Some j ->
  nth_error (outcomes x) k = Some (stream_of k,match find (fun y => fst y =? stream_of k) (c_got x) with Some y => snd y | None => Lost3 end).
Proof. intros C N. unfold outcomes. rewrite C, !nth_error_map, nth_seq, N. reflexivity. Qed.
Lemma outcomes_size x : c_jobs x = jobs -> length (outcomes x) = length jobs.
Proof. intros C. unfold outcomes. rewrite C, !length_map, length_combine, length_seq. apply Nat.min_id. Qed.
Lemma find_got id (l : list (nat * outcome3)) : match find (fun y => fst y =? id) l with Some y => In (id,snd y) l | None => forall y, ~ In (id,y) l end.
Proof.
  destruct (find _ l) as [[a y]|] eqn:F.
  - apply find_some in F as [F E]. cbn [fst] in E. apply Nat.eqb_eq in E. subst a. exact F.
  - intros y I. pose proof (find_none _ _ F _ I) as X. cbn in X. rewrite Nat.eqb_refl in X. discriminate.
Qed.
Lemma done_right t x : under c0 down_ t x -> c_life x = Finished3 -> outcomes x = all_right.
Proof.
  intros U F. destruct (client_names _ _ U) as (A & B & C). pose proof (un_sound _ _ _ _ U) as So. pose proof (so_life _ _ _ So) as Lf. unfold lifeful in Lf. rewrite A, F in Lf. destruct (all_got x) eqn:G; [|discriminate].
  apply nth_error_ext. intros k. unfold all_right. rewrite nth_error_map, nth_seq. destruct (nth_error jobs k) as [j|] eqn:N.
  - rewrite (outcomes_at _ _ _ C N). cbn [option_map fst snd]. pose proof (got_right _ _ _ _ U G N) as I. pose proof (find_got (stream_of k) (c_got x)) as X. destruct (find _ _) as [y|]; [|destruct (X _ I)].
    destruct (c_right here there jobs J _ _ _ So A B C (client_family _ _ U) (un_tidy _ _ _ _ U) _ _ X) as (k' & j' & Ek & N' & ->). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). replace j' with j by congruence. reflexivity.
  - cbn [option_map]. apply nth_error_None. rewrite (outcomes_size _ C). now apply nth_error_None.
Qed.
Lemma matching x0 ins outs x tx x1 t1 t2 y0 ins' outs' y ty y1 u1 u2 (f : job3 -> list part) : rests x0 ins tx x t1 t2 x1 -> rests y0 ins' ty y u1 u2 y1 -> party x0 ins outs -> party y0 ins' outs' ->
  flows ty tx -> ins = map f jobs -> matched x tx y ty.
Proof.
  intros [E1 U1 S1 A1] [E2 U2 S2 A2] P1 P2 Fl Ei id l L Ne. rewrite S1 in L. change (c_in (with_life x1 (c_life x))) with (c_in x1) in L. pose proof (so_core _ _ _ (un_sound _ _ _ _ U1)) as K1. pose proof (so_core _ _ _ (un_sound _ _ _ _ U2)) as K2.
  destruct (in_lane _ _ _ _ _ (proj1 K1) L) as (Nu & _ & Lo). destruct (Fl id) as [(z & Z) _]. rewrite E1, E2, events3_app, acts3_app, heard_app in Z. rewrite (proj1 (sent_still _ _ id A2)), <- app_assoc in Z.
  destruct (crossed _ _ _ _ _ _ _ _ _ K1 K2 Nu Z L Ne) as (o & more & O & Ev & Pl).
  assert (Job : exists k j, id = stream_of k /\ nth_error jobs k = Some j).
  { destruct (co_heard _ _ _ (proj1 K1) _ _ L) as (w & W & _). destruct (supplied_heard _ _ _ (un_family _ _ _ _ U1) id) as [X|[(ps & X & _)|(y' & X & _)]].
    - exfalso. rewrite X in W. symmetry in W. pose proof W as W'. destruct (lane_meant _ _ _ _ _ _ [] w Lo (he_trace _ _ _ _ _ _ (co_in _ _ _ (proj1 K1))) eq_refl W') as (a & b & Y & Ev'). destruct a; [|discriminate]. exact (Ne Ev').
    - rewrite Ei in X. apply script_map in X as (k & j & Ek & _ & N & _). eauto.
    - destruct (uni_request _ _ (greeting_uni _ _ _ X) Nu). }
  destruct Job as (k & j & Ek & N). exists k,j,o,more. rewrite S2, S1. change (c_out (with_life y1 (c_life y))) with (c_out y1). change (c_in (with_life x1 (c_life x))) with (c_in x1). repeat (split; [assumption|]).
  intros a h b E. destruct (Pl _ _ _ E) as (i & s & s' & Q & Q'). exists i,s,s'. rewrite E1, E2, events3_app, acts3_app, heard_app, (proj1 (sent_still _ _ id A2)). split; [now apply placed_grow|exact Q'].
Qed.
Lemma unmatched x0 x tx y ty : x = with_life x0 (c_life x) -> opened3 x0 -> matched x tx y ty.
Proof. intros E Op id l L. rewrite E in L. change (c_in (with_life x0 (c_life x))) with (c_in x0) in L. rewrite (proj1 (proj2 (opened_fresh _ Op))) in L. discriminate. Qed.
Lemma unwritten x0 x tx y y0 ty : y = with_life y0 (c_life y) -> Forall (fun a => ~ stream_act a) (acts3 ty) -> flows ty tx -> (x = with_life x0 (c_life x) /\ opened3 x0 \/ exists ins t1 t2 x1, rests x0 ins tx x t1 t2 x1) -> matched x tx y ty.
Proof.
  intros _ A Fl [[E Op]|(ins & t1 & t2 & x1 & [E1 U1 S1 _])]; [now apply unmatched with x0|]. intros id l L Ne. exfalso. apply Ne. rewrite S1 in L. change (c_in (with_life x1 (c_life x))) with (c_in x1) in L. pose proof (proj1 (so_core _ _ _ (un_sound _ _ _ _ U1))) as K1.
  destruct (in_lane _ _ _ _ _ K1 L) as (Nu & _ & Lo). destruct (Fl id) as [(z & Z) _]. rewrite (proj1 (sent_still [] _ id A) : sent (acts3 ty) id = []) in Z. apply app_eq_nil in Z as [Z _]. rewrite E1, events3_app, heard_app in Z. apply app_eq_nil in Z as [Z _].
  destruct (co_heard _ _ _ K1 _ _ L) as (w & W & _). rewrite Z in W. symmetry in W. destruct (lane_meant _ _ _ _ _ _ [] w Lo (he_trace _ _ _ _ _ _ (co_in _ _ _ K1)) eq_refl W) as (a & b & Y & Ev'). destruct a; [exact Ev'|discriminate].
Qed.
Theorem closed3_holds cuts t c s : closed3 cuts c0 s0 t c s -> Closed3 c0 s0 t c s.
Proof.
  intros C. pose proof (closed3_joined here _ _ _ Oc _ _ _ _ C) as Jo. pose proof (joined_says _ _ _ _ Oc _ _ _ Jo) as [Sc Ss]. destruct Jo as [[Rc Rs] A1 A2 F1 F2]. pose proof (stands_rests _ _ _ _ A1) as R1. pose proof (stands_rests _ _ _ _ A2) as R2.
  assert (Jx : c_jobs c = jobs).
  { destruct R1 as [[E _]|(t1 & t2 & x1 & [_ U E _])]; rewrite E; [destruct (client_open _ _ _ Oc) as [X _]; now rewrite X|exact (proj2 (proj2 (client_names _ _ U)))]. }
  constructor; auto.
  - exact (http3_holds _ _ _ (pa_opened _ _ _ Pc) Rc).
  - exact (http3_holds _ _ _ (pa_opened _ _ _ Ps) Rs).
  - intros w. split; [exact (stands_never _ _ _ _ (pa_opened _ _ _ Pc) A1 w)|exact (stands_never _ _ _ _ (pa_opened _ _ _ Ps) A2 w)].
  - split; [exact (sp_never _ _ _ Sc)|exact (sp_never _ _ _ Ss)].
  - split; [exact (proj1 (proj2 (stands_closes _ _ _ _ A1)))|exact (proj1 (stands_closes _ _ _ _ A2) eq_refl)].
  - destruct R1 as [[E1 Q1]|(t1 & t2 & x1 & R1)].
    + apply (unwritten s0) with (y0 := c0); auto. destruct R2 as [[E2 _]|R2]; [left; split; [exact E2|exact (pa_opened _ _ _ Ps)]|right; exists up_; exact R2].
    + destruct R2 as [[E2 _]|(u1 & u2 & y1 & R2)]; [exact (unmatched _ _ _ _ _ E2 (pa_opened _ _ _ Ps))|]. exact (matching _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ask_parts there) R2 R1 Ps Pc F1 eq_refl).
  - destruct R2 as [[E1 Q1]|(t1 & t2 & x1 & R2)].
    + apply (unwritten c0) with (y0 := s0); auto. destruct R1 as [[E2 _]|R1]; [left; split; [exact E2|exact (pa_opened _ _ _ Pc)]|right; exists down_; exact R1].
    + destruct R1 as [[E2 _]|(u1 & u2 & y1 & R1)]; [exact (unmatched _ _ _ _ _ E2 (pa_opened _ _ _ Pc))|]. exact (matching _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (answer_parts here there) R1 R2 Pc Ps F2 eq_refl).
  - intros id Nu Ne. destruct R2 as [[_ Q]|(t1 & t2 & x1 & [E U _ Q])]; [destruct Ne; exact (proj1 (sent_still [] _ id Q))|].
    pose proof (proj1 (sent_still (acts3 t1) _ id Q)) as Se. assert (Ea : acts3 (of3 true t) = acts3 t1 ++ acts3 t2) by (rewrite E; apply acts3_app). rewrite Ea, Se in *. destruct (server_names _ _ U) as [Sv Nm]. pose proof (un_sound _ _ _ _ U) as So. pose proof (proj1 (so_core _ _ _ So)) as K.
    destruct (control_apart true _ Nu) as [N1 N2]. rewrite (co_said _ _ _ K) in Ne by (rewrite Sv; assumption). destruct (lane_of (m_lanes (c_out x1)) id) as [o|] eqn:O; [|now destruct Ne].
    destruct (s_out here there jobs J _ _ _ So Sv Nm (un_family _ _ _ _ U) (un_tidy _ _ _ _ U) _ _ O) as (k & j & l & -> & N & L & W & _ & Sn & Fo & _ & _ & So').
    pose proof (job_fine _ _ J _ _ N) as Jj. exists k,j. split; [reflexivity|]. split; [exact N|]. destruct (whole_flat _ W) as (_ & _ & _ & Fl). destruct (proj1 (un_tidy _ _ _ _ U) _ _ L Fl) as (es1 & d & es2 & Ev & D1 & D2 & _).
    assert (Fi : finned (events3 (of3 true t)) (stream_of k)) by (exists d; split; [rewrite E, events3_app, Ev; apply in_or_app; left; apply in_or_app; right; now left|auto]).
    destruct (F1 (stream_of k)) as [_ X]. destruct (X Fi) as [X1 (y & X2)]. destruct (sp_ends _ _ _ Sc _ _ X2) as (ps & P & Wr). apply script_map in P as (k' & j' & Ek & _ & N' & ->). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). assert (j' = j) as -> by congruence.
    rewrite (sk_written _ _ (asked_so _ _ Jj)) in Wr. split; [congruence|]. split; [exact Wr|]. split; [exact Fi|]. cbv zeta. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). rewrite O, So'. split; [exact (sn_written _ _ _ (answered_so here _ _ Jj))|].
    assert (Rp : replied x1 (stream_of k) = true) by (unfold replied; now rewrite O). destruct (ended_there _ _ _ _ _ U Rp) as (b & I). exists b. apply in_or_app. now left.
  - split; [exact (outcomes_size _ Jx)|]. intros k j N. rewrite (outcomes_at _ _ _ Jx N). eexists. split; [reflexivity|]. pose proof (find_got (stream_of k) (c_got c)) as X. destruct (find _ _) as [y|]; [left|now right].
    destruct R1 as [[E _]|(t1 & t2 & x1 & [_ U E _])].
    + rewrite E in X. destruct (client_open _ _ _ Oc) as [Y _]. rewrite Y in X. destruct X.
    + rewrite E in X. change (c_got (with_life x1 (c_life c))) with (c_got x1) in X. destruct (client_names _ _ U) as (B1 & B2 & B3).
      destruct (c_right here there jobs J _ _ _ (un_sound _ _ _ _ U) B1 B2 B3 (client_family _ _ U) (un_tidy _ _ _ _ U) _ _ X) as (k' & j' & Ek & N' & ->). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). congruence.
  - exact (proj2 (proj2 (stands_closes _ _ _ _ A1))).
Qed.

(** ** It ends *)
Inductive onward3 (cuts : bool) : history * conn3 * conn3 -> history * conn3 * conn3 -> Prop :=
| N_client t c s e : brings cuts (of3 true t) (of3 false t) e -> onward3 cuts (t,c,s) (t ++ [(false,(e,snd (conn3_did c e)))],fst (conn3_did c e),s)
| N_server t c s e : brings cuts (of3 false t) (of3 true t) e -> onward3 cuts (t,c,s) (t ++ [(true,(e,snd (conn3_did s e)))],c,fst (conn3_did s e)).
Lemma onward3_closed cuts t c s t' c' s' : closed3 cuts c0 s0 t c s -> onward3 cuts (t,c,s) (t',c',s') -> closed3 cuts c0 s0 t' c' s'.
Proof. intros C O. inversion O; subst; now constructor. Qed.
Lemma onward3_longer cuts t c s t' c' s' : onward3 cuts (t,c,s) (t',c',s') -> length t' = S (length t).
Proof. intros O. inversion O; subst; rewrite length_app; cbn; lia. Qed.
Definition all_ids server := my_control server :: my_decoder server :: map stream_of (seq 0 (length jobs)).
Lemma script_ids {A} (f : job3 -> list part) (x : A) server id ps : script (map f jobs) id = Some ps -> In id (all_ids server).
Proof. intros P. apply script_map in P as (k & j & -> & _ & N & _). right. right. apply in_map, in_seq. split; [lia|]. apply nth_error_Some. congruence. Qed.
Lemma counted_step cuts server (f : job3 -> list part) p q e a : speaks server (map f jobs) (acts3 p) -> brings cuts p q e -> counted3 (all_ids server) (events3 q) -> counted3 (all_ids server) (events3 (q ++ [(e,a)])).
Proof.
  intros Sp B C. rewrite events3_snoc. unfold counted3 in *. rewrite length_app. cbn [length]. pose proof (load_grows (all_ids server) (events3 q) e) as G.
  assert (Ne : forall X, match events3 q ++ [e] with [] => 0 | _ => X end = X) by (intros X; destruct (events3 q); reflexivity). rewrite Ne. unfold over in *. rewrite existsb_app.
  destruct B as [->|d z Nq N Nf E Some Fin|id code _ _ I|id code _ _ I|N _]; cbn [existsb orb] in *; rewrite ?orb_false_r.
  - cbn [events3 map length existsb]. lia.
  - assert (I : In (r3_sid d) (all_ids server)).
    { destruct (r3_fin d) eqn:F.
      - destruct (Fin eq_refl) as [_ (x & I)]. destruct (sp_ends _ _ _ Sp _ _ I) as (ps & P & _). exact (script_ids f tt _ _ _ P).
      - destruct Some as [D|]; [|discriminate]. destruct (sp_streams _ _ _ Sp (r3_sid d)) as [X|[(ps & P & _)|[[-> _]|[-> _]]]]; [|exact (script_ids f tt _ _ _ P)|now left|right; now left].
        exfalso. rewrite X in E. apply app_eq_nil in E as [_ E]. apply app_eq_nil in E as [E _]. contradiction. }
    pose proof (load_came _ _ _ I Nf Some) as L. destruct (events3 q) eqn:Q; [destruct q; [now destruct Nq|discriminate]|]. lia.
  - destruct (proj1 (sp_never _ _ _ Sp id code) I).
  - destruct (proj2 (sp_never _ _ _ Sp id code) I).
  - assert (O : existsb (fun e => match e with H3Ends => true | _ => false end) (events3 q) = false) by (apply Bool.not_true_iff_false; intros X; apply N; now apply over_ok). rewrite O in *. cbn [orb]. destruct (events3 q); lia.
Qed.
(** No more octets can come than are written, and those are known. *)
Definition room server (outs : list (list part)) := list_sum (map (fun id => S (length (match script outs id with Some ps => written ps | None => [] end) + length my_hello + length (vint 3))) (all_ids server)).
Lemma load_bounded server outs p q : speaks server outs (acts3 p) -> flows p q -> load (all_ids server) (events3 q) <= room server outs.
Proof.
  intros Sp F. unfold load, room. induction (all_ids server) as [|id ids IH]; [cbn; lia|]. cbn [map list_sum fold_right]. unfold list_sum in IH. enough (weight3 (events3 q) id <= S (length (match script outs id with Some ps => written ps | None => [] end) + length my_hello + length (vint 3))) by lia.
  destruct (F id) as [(z & Z) _]. assert (L : length (heard (events3 q) id) <= length (sent (acts3 p) id)) by (rewrite <- Z, length_app; lia). unfold weight3.
  assert (B : (if finnedb (events3 q) id then 1 else 0) <= 1) by (destruct (finnedb _ _); lia). destruct (sp_streams _ _ _ Sp id) as [X|[(ps & P & X)|[[_ X]|[_ X]]]]; rewrite X in L; [cbn [length] in L; lia|rewrite P; lia|lia|lia].
Qed.
Lemma of3_length t : length t = length (of3 false t) + length (of3 true t).
Proof. induction t as [|[who a] t IH] using rev_ind; [reflexivity|]. rewrite !of3_snoc, !length_app. destruct who; cbn [Bool.eqb length]; lia. Qed.
Theorem closed3_bounded cuts t c s : closed3 cuts c0 s0 t c s -> length t <= room true down_ + room false up_ + 4.
Proof.
  intros C. assert (X : counted3 (all_ids true) (events3 (of3 false t)) /\ counted3 (all_ids false) (events3 (of3 true t))).
  { induction C as [|t c s e C [A B] Br|t c s e C [A B] Br]; [split; unfold counted3; cbn; lia|..]; pose proof (joined_says _ _ _ _ Oc _ _ _ (closed3_joined here _ _ _ Oc _ _ _ _ C)) as [Sc Ss]; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite app_nil_r; split; auto; eapply counted_step; eauto. }
  pose proof (closed3_joined here _ _ _ Oc _ _ _ _ C) as Jo. pose proof (joined_says _ _ _ _ Oc _ _ _ Jo) as [Sc Ss]. pose proof (load_bounded _ _ _ _ Ss (jo_down _ _ _ _ _ _ _ Jo)) as L1. pose proof (load_bounded _ _ _ _ Sc (jo_up _ _ _ _ _ _ _ Jo)) as L2.
  destruct X as [X1 X2]. unfold counted3 in *. rewrite of3_length. unfold events3 in X1 at 1, X2 at 1. rewrite length_map in X1, X2.
  assert (Two : forall es : list event3, match es with [] => 0 | _ => 1 end <= 1 /\ (if over es then 1 else 0) <= 1) by (intros es; split; [destruct es|destruct (over es)]; auto).
  pose proof (Two (events3 (of3 false t))). pose proof (Two (events3 (of3 true t))). lia.
Qed.
(** No run goes on for ever. *)
Theorem closed3_ends cuts t c s : closed3 cuts c0 s0 t c s -> Acc (fun y x => onward3 cuts x y) (t,c,s).
Proof.
  intros C. remember (room true down_ + room false up_ + 5 - length t) as n eqn:E. revert t c s C E. induction n as [n IH] using lt_wf_ind. intros t c s C ->. constructor. intros [[t' c'] s'] O.
  pose proof (onward3_closed _ _ _ _ _ _ _ C O) as C'. pose proof (closed3_bounded _ _ _ _ C') as B. pose proof (onward3_longer _ _ _ _ _ _ _ O) as L. eapply IH; [|exact C'|reflexivity]. lia.
Qed.

(** ** It ends well *)
Definition finished3 (t : history) c s := c_life c = Finished3 /\ c_life s = Finished3 /\ In (H3Give all_right) (acts3 (of3 false t)) /\ closes (acts3 (of3 false t)).
Lemma ends_known t c s : closed3 false c0 s0 t c s -> forall who, In H3Ends (events3 (of3 who t)) -> closes (acts3 (of3 false t)).
Proof.
  induction 1 as [|t c s e C IH B|t c s e C IH B]; intros who; [destruct who; intros []|..]; rewrite !of3_snoc; destruct who; cbn [Bool.eqb]; rewrite ?app_nil_r, ?events3_snoc, ?acts3_snoc, ?closes_app; intros I.
  - left. exact (IH true I).
  - left. apply in_app_or in I as [I|[->|[]]]; [exact (IH false I)|]. inversion B as [| | | |_ X]; subst. destruct X as [X|[X|X]]; [discriminate|destruct (proj2 (c3_closes _ _ _ _ _ (closed3_holds _ _ _ _ C)) X)|exact X].
  - apply in_app_or in I as [I|[->|[]]]; [exact (IH true I)|]. inversion B as [| | | |_ X]; subst. destruct X as [X|[X|X]]; [discriminate|exact X|destruct (proj2 (c3_closes _ _ _ _ _ (closed3_holds _ _ _ _ C)) X)].
  - exact (IH false I).
Qed.
(** Whenever the client has finished it has reported, for every job, the
    status and the content of its answer. *)
Theorem client3_through t c s : closed3 false c0 s0 t c s -> c_life c = Finished3 -> outcomes c = all_right /\ In (H3Give all_right) (acts3 (of3 false t)) /\ closes (acts3 (of3 false t)).
Proof.
  intros C F. pose proof (ends_known _ _ _ C false) as K. destruct (closed3_joined here _ _ _ Oc _ _ _ _ C) as [_ A _ _ _]. inversion A as [E Y|t' x' (_ & L & _) E Y|t1 t2 x' U _ (Lx & a0 & Q & Fs) Q2 E Y|t' x' Z E Y]; subst.
  - rewrite (proj1 (opened_fresh _ (pa_opened _ _ _ Pc))) in F. discriminate.
  - congruence.
  - rewrite <- E in *. pose proof (done_right _ _ U Lx) as O. split; [exact O|]. rewrite acts3_app, Q2, app_nil_r, Q, <- O. split; [|exists finished_code]; apply in_or_app; right; [now left|right; now left].
  - exfalso. rewrite <- E in K. rewrite events3_snoc, acts3_snoc, closes_app in K. destruct (K ltac:(apply in_or_app; right; now left)) as [X|X]; [|exact (lost_open _ X)]. destruct Z as [[-> _]|(_ & _ & Fs)]; [destruct X as (k & [])|exact (proj1 (no_close _ Fs) X)].
Qed.
(** Something of the stream is still on its way. *)
Lemma more_comes cuts p q id : flows p q -> ended_by (acts3 p) id -> q <> [] -> ~ In H3Ends (events3 q) -> ~ finned (events3 q) id -> exists e, brings cuts p q e.
Proof.
  intros F En Ne N Nf. destruct (F id) as [(z & Z) _]. exists (H3Came (mkDelivery id z true)). apply B_came with (z := []); cbn [r3_sid r3_data r3_fin]; auto. now rewrite app_nil_r.
Qed.
(** A run that can go no further is through: the client has reported, for
    every job, the status and the content of its answer and has closed the
    connection, and the server knows it. *)
Theorem closed3_done t c s : closed3 false c0 s0 t c s -> (exists y, onward3 false (t,c,s) y) \/ finished3 t c s.
Proof.
  intros C. pose proof (closed3_joined here _ _ _ Oc _ _ _ _ C) as Jo. pose proof (ends_known _ _ _ C) as K. pose proof (c3_closes _ _ _ _ _ (closed3_holds _ _ _ _ C)) as [_ Nc]. destruct Jo as [[Rc Rs] A1 A2 F1 F2].
  assert (Go : (exists e, brings false (of3 true t) (of3 false t) e) \/ (exists e, brings false (of3 false t) (of3 true t) e) -> exists y, onward3 false (t,c,s) y) by (intros [(e & B)|(e & B)]; eexists; econstructor; exact B).
  assert (Cl : closes (acts3 (of3 false t)) -> c_life c = Finished3 -> (exists y, onward3 false (t,c,s) y) \/ finished3 t c s).
  { intros Y F. destruct (over (events3 (of3 true t))) eqn:O.
    - right. destruct (client3_through _ _ _ C F) as (_ & G & _). split; [exact F|]. split; [|auto]. apply over_ok in O. exact (stands_over _ _ _ _ A2 O).
    - left. apply Go. right. exists H3Ends. apply B_ends; [intros I; apply over_ok in I; congruence|auto]. }
  destruct (stands_ways _ _ _ _ A1) as [(E & _)|[(Uc & Lc & Fc)|[(_ & F & X)|(F & X)]]].
  - left. apply Go. left. exists (H3Begin alpn_h3). now apply B_begin.
  - assert (Nf : forall who, ~ In H3Ends (events3 (of3 who t))) by (intros who I; exact (proj1 (no_close _ Fc) (K who I))).
    destruct (stands_ways _ _ _ _ A2) as [(E & _)|[(Us & Ls & Fs')|[(X' & _)|(_ & X')]]]; [left; apply Go; right; exists (H3Begin alpn_h3); now apply B_begin| |discriminate X'|destruct (Nf true X')].
    left. apply Go. destruct (forallb (fun k => finnedb (events3 (of3 true t)) (stream_of k)) (seq 0 (length jobs))) eqn:G.
    + destruct (forallb (fun k => finnedb (events3 (of3 false t)) (stream_of k)) (seq 0 (length jobs))) eqn:G'.
      * exfalso. rewrite forallb_forall in G'. pose proof (client_family _ _ Uc) as Fa. destruct (client_done _ _ _ _ (pa_opened _ _ _ Pc) Cs (pa_script _ _ _ Pc) Rc Fa (un_some _ _ _ _ Uc)) as [X _]; [|congruence].
        intros k L. unfold down in L. rewrite length_map in L. apply finnedb_ok, G', in_seq. lia.
      * left. apply Bool.not_true_iff_false in G'. rewrite forallb_forall in G'. assert (X : exists k, k < length jobs /\ finnedb (events3 (of3 false t)) (stream_of k) = false).
        { destruct (existsb (fun k => negb (finnedb (events3 (of3 false t)) (stream_of k))) (seq 0 (length jobs))) eqn:Y; [apply existsb_exists in Y as (k & I & Y); apply in_seq in I; apply negb_true_iff in Y; exists k; split; [lia|exact Y]|].
          destruct G'. intros k I. destruct (finnedb _ _) eqn:Z; [reflexivity|]. assert (W : existsb (fun k => negb (finnedb (events3 (of3 false t)) (stream_of k))) (seq 0 (length jobs)) = true) by (apply existsb_exists; exists k; split; [exact I|now rewrite Z]). congruence. }
        destruct X as (k & L & X). apply nth_error_Some in L. destruct (nth_error jobs k) as [j|] eqn:N; [|contradiction].
        apply (more_comes _ _ _ (stream_of k)); auto; [|exact (un_some _ _ _ _ Uc)|rewrite <- finnedb_ok; congruence].
        rewrite forallb_forall in G. assert (Fk : finned (events3 (of3 true t)) (stream_of k)) by (apply finnedb_ok, G, in_seq; split; [lia|]; apply nth_error_Some; congruence). destruct Fk as (d & I & D1 & D2).
        assert (Nk : nth_error up_ k = Some (ask_parts there j)) by (unfold up; now rewrite nth_error_map, N).
        destruct (server_serves _ _ _ _ _ _ _ (pa_opened _ _ _ Ps) eq_refl (pa_script _ _ _ Ps) Rs (un_family _ _ _ _ Us) Nk I D1 D2) as (_ & i & _ & _ & Sh).
        unfold shut in Sh. apply existsb_exists in Sh as (a & Ia & Y). destruct a as [i0 b [|]|i0 code|i0 code|rs|code]; cbn [shut1] in Y; try discriminate; apply Nat.eqb_eq in Y; subst i0; [exists b; exact Ia|destruct (proj1 (un_mild _ _ _ _ Us _ code) Ia)].
    + right. apply Bool.not_true_iff_false in G. rewrite forallb_forall in G. assert (X : exists k, k < length jobs /\ finnedb (events3 (of3 true t)) (stream_of k) = false).
      { destruct (existsb (fun k => negb (finnedb (events3 (of3 true t)) (stream_of k))) (seq 0 (length jobs))) eqn:Y; [apply existsb_exists in Y as (k & I & Y); apply in_seq in I; apply negb_true_iff in Y; exists k; split; [lia|exact Y]|].
        destruct G. intros k I. destruct (finnedb _ _) eqn:Z; [reflexivity|]. assert (W : existsb (fun k => negb (finnedb (events3 (of3 true t)) (stream_of k))) (seq 0 (length jobs)) = true) by (apply existsb_exists; exists k; split; [exact I|now rewrite Z]). congruence. }
      destruct X as (k & L & X). apply nth_error_Some in L. destruct (nth_error jobs k) as [j|] eqn:N; [|contradiction]. destruct (client_asked _ _ _ _ Uc N) as (_ & _ & En).
      apply (more_comes _ _ _ (stream_of k)); auto; [exact (un_some _ _ _ _ Us)|rewrite <- finnedb_ok; congruence].
  - exact (Cl X F).
  - exact (Cl (K false X) F).
Qed.
Theorem closed3_completes t c s : closed3 false c0 s0 t c s -> exists t' c' s', closed3 false c0 s0 (t ++ t') c' s' /\ finished3 (t ++ t') c' s'.
Proof.
  intros C. pose proof (closed3_ends _ _ _ _ C) as A. remember (t,c,s) as x eqn:E. revert t c s C E. induction A as [x _ IH]. intros t c s C ->.
  destruct (closed3_done _ _ _ C) as [([[t1 c1] s1] & O)|F]; [|exists [],c,s; rewrite app_nil_r; auto].
  destruct (IH _ O _ _ _ (onward3_closed _ _ _ _ _ _ _ C O) eq_refl) as (t' & c' & s' & C' & F). assert (T : exists z, t1 = t ++ z) by (inversion O; subst; eauto). destruct T as (z & ->).
  exists (z ++ t'),c',s'. rewrite app_assoc. auto.
Qed.
(** The same for a schedule without end that is fair in the weakest sense:
    it does not stand still for ever while something can come. *)
Definition fair_schedule (f : nat -> history * conn3 * conn3) := f 0 = ([],c0,s0) /\ (forall n, f (S n) = f n \/ onward3 false (f n) (f (S n))) /\
  forall n, (exists y, onward3 false (f n) y) -> exists m, n <= m /\ onward3 false (f m) (f (S m)).
Theorem fair_finishes f : fair_schedule f -> exists n, let '(t,c,s) := f n in closed3 false c0 s0 t c s /\ finished3 t c s.
Proof.
  intros (F0 & Fs & Ff). assert (C : forall n, let '(t,c,s) := f n in closed3 false c0 s0 t c s).
  { induction n as [|n IH]; [rewrite F0; constructor|]. destruct (Fs n) as [->|O]; [exact IH|]. destruct (f n) as [[t c] s], (f (S n)) as [[t' c'] s']. exact (onward3_closed _ _ _ _ _ _ _ IH O). }
  assert (A : Acc (fun y x => onward3 false x y) (f 0)) by (rewrite F0; apply closed3_ends; constructor). remember (f 0) as x eqn:E. clear F0. revert E. generalize 0. induction A as [x _ IH]. intros n ->. pose proof (C n) as Cn. destruct (f n) as [[t c] s] eqn:En.
  destruct (closed3_done _ _ _ Cn) as [Y|D]; [|exists n; rewrite En; auto]. rewrite <- En in Y. destruct (Ff n Y) as (m & Le & O).
  assert (M : exists m, f m = f n /\ onward3 false (f m) (f (S m))).
  { clear -Fs Le O. remember (m - n) as d eqn:Ed. revert n Le Ed. induction d as [|d IHd]; intros n Le Ed; [replace n with m by lia; eauto|]. destruct (Fs n) as [Z|Z]; [|eauto]. destruct (IHd (S n) ltac:(lia) ltac:(lia)) as (k & K1 & K2). exists k. split; [congruence|exact K2]. }
  destruct M as (k & K1 & K2). rewrite K1, En in K2. exact (IH _ K2 (S k) eq_refl).
Qed.
End Closed.
