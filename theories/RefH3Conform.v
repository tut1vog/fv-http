(** The final HTTP/3 entries, for every run of the connection controller. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec HFUri HFOrigin HFTranslateTarget H3Stream2 HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Frames
  HFH3Transport HFH3Audit HFH3Session RefH2 RefH3 RefH3Message RefH3Audit RefAim RefH3Door RefH3Run.
From FvHttp Require HFH3RequestPath HFH3BaseResume.
Import ListNotations String.StringSyntax.

(** ** What one event does *)
Definition concerns id (e : event3) := match e with H3Came d => r3_sid d = id | H3Reset i _ | H3Stopped i _ => i = id | _ => False end.
Definition hello c := H3Send (my_control (c_server c)) ref3_control false.
Definition begun c own := Conn3 (c_server c) (c_name c) (c_jobs c) true (c_door c) (c_in c) own (c_rows c) (c_gone c) (c_dead c).
Definition handed c := if length (c_rows c) =? length (c_own c) then
  match answers3 (c_own c) (c_rows c) with Some bs => [H3Give bs; H3Close finished_code] | None => [] end else [].
Inductive moves c e : conn3 -> list action3 -> Prop :=
| MV_begin own : c_started c = false -> e = H3Begin alpn_h3 -> (if c_server c then own = [] else own <> [] /\ prepare (c_name c) 0 (c_jobs c) = Some own) ->
    moves c e (begun c own) (hello c :: sends own)
| MV_door d dr : c_started c = true -> e = H3Came d -> peer_uni (c_server c) (r3_sid d) = true ->
    uni_step (side3 (c_server c)) (c_door c) (r3_sid d) (r3_data d) (r3_fin d) = inl dr -> disowns (with_door c dr) = false -> moves c e (with_door c dr) []
| MV_still : c_started c = true -> (forall d, e = H3Came d -> client_bidi (r3_sid d) = true /\ over3 c (r3_sid d) = true) -> moves c e c []
| MV_in d : c_started c = true -> e = H3Came d -> client_bidi (r3_sid d) = true -> over3 c (r3_sid d) = false -> r3_fin d = false ->
    moves c e (with_in c (r3_sid d) (part_of (c_in c) (r3_sid d) ++ r3_data d)) []
| MV_gone id a : c_started c = true -> c_server c = true -> client_bidi id = true -> over3 c id = false -> concerns id e ->
    (a = [] /\ (exists k, e = H3Stopped id k) \/ exists k, a = [H3Drop id k]) -> moves c e (with_gone c id) a
| MV_row d r a : c_started c = true -> e = H3Came d -> client_bidi (r3_sid d) = true -> over3 c (r3_sid d) = false -> r3_fin d = true -> r_id r = r3_sid d ->
    (if c_server c then a = [H3Send (r_id r) (r_answered r) true] /\ r_asked r = part_of (c_in c) (r3_sid d) ++ r3_data d
     else (exists o, In o (c_own c) /\ r_id r = o_id o) /\ a = handed (with_row c r)) -> moves c e (with_row c r) a.
Theorem moved c e c' a : conn3_step c e = Goes c' a -> moves c e c' a.
Proof.
  unfold conn3_step. cbv zeta. destruct (c_started c) eqn:S; cbn [negb].
  - destruct e as [p|d|id k|id k|]; try discriminate.
    + destruct (peer_uni _ _) eqn:U.
      * destruct (uni_step _ _ _ _ _) as [dr|b] eqn:E; [|discriminate]. destruct (disowns _) eqn:D; [discriminate|]. intros [= <- <-]. eapply MV_door; eauto.
      * destruct (client_bidi _) eqn:CB; [|destruct (_ && _); discriminate]. unfold request_step. cbv zeta. destruct (over3 _ _) eqn:O.
        { intros [= <- <-]. apply MV_still; [exact S|]. now intros ? [= <-]. }
        destruct (c_server c) eqn:V.
        -- destruct (r3_fin d) eqn:F; [|intros [= <- <-]; now apply MV_in]. unfold serve_step. destruct (heard _ _) as [[[fs q] ps]|]; [|discriminate].
           assert (No : forall k, Goes (with_gone c (r3_sid d)) [H3Drop (r3_sid d) k] = Goes c' a -> moves c (H3Came d) c' a) by (intros k [= <- <-]; apply MV_gone; cbn; eauto).
           destruct (part3 _ q) as [[|]|]; [|exact (No _)|discriminate]. cbv zeta. destruct (_ && _); [|exact (No _)]. destruct (answer3 _ _) as [w|]; [|exact (No _)].
           destruct (row_ok _ _); [|exact (No _)]. intros [= <- <-]. eapply MV_row; eauto. rewrite V. auto.
        -- destruct (find _ _) as [o|] eqn:Q; [|discriminate]. apply find_some in Q as [Io Q]. apply Nat.eqb_eq in Q.
           destruct (r3_fin d) eqn:F; [|intros [= <- <-]; now apply MV_in]. unfold take_step. cbv zeta. destruct (heard _ _) as [[[fs q] ps]|]; [|discriminate].
           destruct (part3 _ q); [|discriminate]. destruct (reply_ok _ _); [|discriminate]. destruct (_ && _); [|discriminate]. intros [= <- <-]. eapply MV_row; eauto. rewrite V. split; [exists o; auto|reflexivity].
    + destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|]; intros [= <- <-]; apply MV_still; [exact S|discriminate]|].
      destruct (client_bidi _) eqn:CB; [|destruct (_ && _); discriminate]. destruct (over3 _ _) eqn:O; [intros [= <- <-]; apply MV_still; [exact S|discriminate]|].
      destruct (c_server c) eqn:V; [|discriminate]. intros [= <- <-]. apply MV_gone; cbn; eauto.
    + destruct (_ =? _); [discriminate|]. destruct (_ && _) eqn:Q; intros [= <- <-]; [|apply MV_still; [exact S|discriminate]].
      rewrite !andb_true_iff in Q. destruct Q as [[V CB] O]. apply negb_true_iff in O. apply MV_gone; cbn; eauto.
  - destruct e as [p|d|id k|id k|]; try discriminate. destruct (bytes_eqb _ _) eqn:P; [|discriminate]. apply bytes_eqb_eq in P. subst p.
    unfold begin3. cbv zeta. destruct (c_server c) eqn:V.
    + intros [= <- <-]. assert (X : moves c (H3Begin alpn_h3) (begun c []) (hello c :: sends [])) by (apply MV_begin; auto; now rewrite V).
      unfold begun, hello in X. rewrite V in X. exact X.
    + destruct (prepare _ _ _) as [[|o l]|] eqn:E; try discriminate. intros [= <- <-].
      assert (X : moves c (H3Begin alpn_h3) (begun c (o :: l)) (hello c :: sends (o :: l))) by (apply MV_begin; auto; rewrite V; split; [discriminate|exact E]).
      unfold begun, hello in X. rewrite V in X. exact X.
Qed.
Lemma dead_forever c0 t c : runs3 c0 t c -> c_dead c = true -> forall e, conn3_did c e = (c,[]).
Proof. intros _ D e. unfold conn3_did. now rewrite D. Qed.

(** Each step of a run, as one of three cases. *)
Inductive did3 c e : conn3 -> list action3 -> Prop :=
| D3_dead : c_dead c = true -> did3 c e c []
| D3_goes c' a : c_dead c = false -> moves c e c' a -> conn3_step c e = Goes c' a -> did3 c e c' a
| D3_stops w : c_dead c = false -> conn3_step c e = Stops w -> did3 c e (kill c) (closing w).
Lemma did3_ok c e : did3 c e (fst (conn3_did c e)) (snd (conn3_did c e)).
Proof.
  unfold conn3_did. destruct (c_dead c) eqn:D; [now constructor|]. destruct (conn3_step c e) as [c' a|w] eqn:E; [|now constructor].
  constructor; [exact D|now apply moved|exact E].
Qed.
Lemma runs3_ind' c0 (P : trace3 -> conn3 -> Prop) : P [] c0 -> (forall t c e c' a, runs3 c0 t c -> P t c -> did3 c e c' a -> P (t ++ [(e,a)]) c') -> forall t c, runs3 c0 t c -> P t c.
Proof. intros H0 H1 t c R. induction R as [|t c e R IH]; [exact H0|]. eapply H1; [exact R|exact IH|apply did3_ok]. Qed.

(** ** Every finished exchange ended with FIN in both directions *)
Definition ended id (t : trace3) := exists d a, In (H3Came d,a) t /\ r3_sid d = id /\ r3_fin d = true.
Definition closed id (t : trace3) := exists e a b, In (e,a) t /\ In (H3Send id b true) a.
Lemma ended_more id t x : ended id t -> ended id (t ++ x).
Proof. intros (d & a & I & J). exists d,a. split; [apply in_or_app; auto|exact J]. Qed.
Lemma closed_more id t x : closed id t -> closed id (t ++ x).
Proof. intros (e & a & b & I & J). exists e,a,b. split; [apply in_or_app; auto|exact J]. Qed.
Lemma last_in (p : event3 * list action3) t : In p (t ++ [p]). Proof. apply in_or_app. right. now left. Qed.
Lemma sends_put own o : In o own -> exists b, In (H3Send (o_id o) b true) (sends own).
Proof.
  intros I. exists (skipn (half o) (o_wire o)). unfold sends. apply in_or_app. right. apply -> in_rev.
  exact (in_map (fun o => H3Send (o_id o) (skipn (half o) (o_wire o)) true) _ _ I).
Qed.
Theorem run3_ends server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  (forall r, In r (c_rows c) -> ended (r_id r) t /\ closed (r_id r) t) /\ (c_server c = false -> forall o, In o (c_own c) -> closed (o_id o) t).
Proof.
  revert t c. apply runs3_ind'; [split; [intros r []|intros _ o []]|]. intros t c e c' a R [A B] D.
  assert (M : forall x, (forall r, In r (c_rows c) -> ended (r_id r) (t ++ x) /\ closed (r_id r) (t ++ x)) /\ (c_server c = false -> forall o, In o (c_own c) -> closed (o_id o) (t ++ x))).
  { intros x. split; [intros r I; destruct (A _ I); split; [now apply ended_more|now apply closed_more]|intros V o I; apply closed_more; auto]. }
  destruct D as [D|c' a D H|w D _]; [apply M| |apply M]. destruct H as [own S -> V|d dr _ _ _ _ _| | | |d r a S -> CB O F I H]; try apply M.
  - split; [exact (proj1 (M _))|]. cbn [begun c_server c_own]. intros V' o Io. destruct (sends_put _ _ Io) as [b Hb]. exists (H3Begin alpn_h3), (hello c :: sends own), b. split; [apply last_in|now right].
  - split; [|exact (proj2 (M _))]. cbn [with_row c_rows]. intros q J. apply in_app_or in J as [J|[<-|[]]]; [exact (proj1 (M _) _ J)|]. split.
    + exists d,a. split; [apply last_in|]. auto.
    + destruct (c_server c).
      * destruct H as [-> _]. eexists _,_,_. split; [apply last_in|now left].
      * destruct H as [(o & Io & E) _]. rewrite E. now apply (proj2 (M _)).
Qed.

(** ** Control streams *)
Definition plain_context who := Ctx who (fun _ => False) default_value None [] (fun fs p => HFH3BaseResume.base_ok default_value p fs).
Lemma defaults_applied : process_settings (fun _ => False) default_value [] (Applied default_value).
Proof. constructor; [intros i v []|]. intros i. split; reflexivity. Qed.
Lemma defaults_ok : HFH3BaseResume.base_ok default_value default_value [].
Proof.
  split; [exact defaults_applied|]. split; [split|].
  - apply HFH3BaseResume.all_limits. repeat split; auto.
  - intros i K N. now destruct N.
  - intros N. now destruct N.
Qed.
(** One control stream: its type, then an empty SETTINGS frame, and
    nothing after it. *)
Record control_begun who id (octets : bytes) : Prop := {
  cb_type : exists tail, first_uni who (fun _ => false) [] id Open octets [(id,Control)] tail /\
    ingest (plain_context who) NeedSettings [] tail Open (Advance [] (Active default_value None None));
  cb_sent : forall reason : Prop, reason -> sender_start [id] (FSettings []) True reason }.
Lemma control_right server : control_begun (opposite (side3 server)) (my_control server) ref3_control.
Proof.
  constructor.
  - exists [x04;x00]. split.
    + constructor; [|intros []|reflexivity|constructor; intros _ []].
      unfold my_control. split; [destruct server; vm_compute; reflexivity|destruct server; apply classified].
    + unfold ingest. cbn [app]. replace (read_one Open [x04;x00]) with (Next (FSettings []) []) by reflexivity.
      left. eexists. split; [|reflexivity]. left. exists default_value. split; [|reflexivity]. split; [exact defaults_applied|exact defaults_ok].
  - intros reason W. split; [eauto|]. split; [exact I|]. exists []. split; [reflexivity|]. split; [constructor|]. split; [intros i v []|now right].
Qed.

(** ** The record *)
(** A request of the client: one of its jobs, for the origin that the
    user named, as HF projects that target. *)
Record asks3 name (jobs : list job3) id (x : bytes) : Prop := {
  a3_job : exists j fs q ps, In j jobs /\ ref3_request (fst j) name (snd j) = Some x /\ heard id x = Some (fs,q,ps) /\
    request_ok (ref3_method (fst j)) q = true /\ contents q = snd j /\
    projected HFTranslateTarget.H3 (ref3_method (fst j)) (web_ref (HFUri.B "https") name (HFUri.B "/")) (head3 q) /\
    request_origin (head3 q) = site (HFUri.B "https") name }.
Record H3Conforms (t : trace3) (c : conn3) : Prop := {
  (** Nothing is sent before ALPN has selected HTTP/3 and this side's
      control stream has begun. *)
  h3_first : t = [] \/ (forall id, sent id t = []) \/ (exists l t', t = (H3Begin alpn_h3, H3Send (my_control (c_server c)) ref3_control false :: l) :: t');
  h3_mine : (forall id, sent id t = []) \/
    sent (my_control (c_server c)) t = ref3_control /\ control_begun (opposite (side3 (c_server c))) (my_control (c_server c)) (sent (my_control (c_server c)) t);
  (** The peer's unidirectional streams, each by the type it begins with,
      and its control stream frame by frame, as far as they were read. *)
  h3_peer : exists read, (forall id, exists z, arrived id t = read id ++ z) /\ doored (side3 (c_server c)) read (c_door c);
  (** The finished exchanges, by the octets of their streams. *)
  h3_wire : forall r, In r (c_rows c) ->
    (if c_server c then sent (r_id r) t = r_answered r /\ exists z, arrived (r_id r) t = r_asked r ++ z
     else sent (r_id r) t = r_asked r /\ exists z, arrived (r_id r) t = r_answered r ++ z) /\
    ended (r_id r) t /\ closed (r_id r) t /\
    HFH3RequestPath.finished_message unextended nohop noweb Request (asked_events r) HFH3RequestPath.NormalFin /\
    HFH3RequestPath.finished_message unextended nohop noweb (Reply (r_method r)) (answered_events r) HFH3RequestPath.NormalFin /\
    serve3 (c_server c) (r_method r) (contents (asked_events r)) (contents (answered_events r)) = true;
  (** A server writes on request streams only what these say, and a client
      only the requests of its jobs. *)
  h3_only : forall id, client_bidi id = true -> sent id t <> [] ->
    if c_server c then exists r, In r (c_rows c) /\ r_id r = id else asks3 (c_name c) (c_jobs c) id (sent id t);
  h3_audit : exists (s : endpoint AtServer) (k : endpoint AtClient),
    (if c_server c then registered s = d_kinds (c_door c) /\ registered k = [(my_control true,Control)]
     else registered k = d_kinds (c_door c) /\ registered s = [(my_control false,Control)]) /\
    journal s = journal_of asked_parts (c_rows c) /\ journal k = journal_of answered_parts (c_rows c) /\
    completed_set s k unextended nohop noweb nopush (transactions (c_rows c)) }.

Lemma run_first server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  (t = [] \/ (forall id, sent id t = []) \/ (exists l t', t = (H3Begin alpn_h3, H3Send (my_control server) ref3_control false :: l) :: t')) /\
  (c_dead c = false -> c_started c = false -> t = []) /\ (c_started c = false -> forall id, sent id t = []).
Proof.
  revert t c. apply runs3_ind'; [repeat split; auto|]. intros t c e c' a R (A & B & C) D. destruct (run3_state _ _ _ _ _ R) as (_ & V & _).
  assert (Q : (forall id, sent_by id a = []) ->
    t ++ [(e,a)] = [] \/ (forall id, sent id (t ++ [(e,a)]) = []) \/ (exists l t', t ++ [(e,a)] = (H3Begin alpn_h3, H3Send (my_control server) ref3_control false :: l) :: t')).
  { intros Q. right. destruct A as [->|[A|(l & t' & ->)]]; [left; intros id; now rewrite sent_snoc, Q|left; intros id; now rewrite sent_snoc, A, Q|right; eexists _,_; reflexivity]. }
  destruct D as [D|c' a D H|w D _].
  - split; [now apply Q|]. split; [congruence|]. intros S id. now rewrite sent_snoc, (C S).
  - destruct (c_started c) eqn:S.
    + assert (S' : c_started c' = true) by (destruct H; auto; congruence). split; [|split; congruence].
      right. destruct A as [->|[A|(l & t' & ->)]]; [|left|right; eexists _,_; reflexivity].
      * exfalso. destruct (run3_state _ _ _ _ _ R) as ([_ _ _ _ _ K _ _ _] & _). specialize (K S). discriminate.
      * exfalso. destruct (run3_state _ _ _ _ _ R) as ([_ _ _ _ _ K _ _ _] & _). specialize (K S). cbn beta in K. rewrite A in K. discriminate.
    + destruct H as [own _ -> _| | | | |]; try congruence. rewrite (B D eq_refl). split; [|split; discriminate]. right. right. unfold hello. rewrite V. eexists _,_. reflexivity.
  - split; [apply Q; intros; apply sent_closing|]. split; [discriminate|]. cbn [kill c_started]. intros S id. now rewrite sent_snoc, (C S), sent_closing.
Qed.
Lemma run_door server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  exists read, (forall id, exists z, arrived id t = read id ++ z) /\ doored (side3 server) read (c_door c).
Proof.
  intros R. assert (H : (exists read, (forall id, exists z, arrived id t = read id ++ z) /\ doored (side3 server) read (c_door c))).
  { revert t c R. apply (runs3_ind' _ (fun t c => exists read, (forall id, exists z, arrived id t = read id ++ z) /\ doored (side3 server) read (c_door c))).
    - exists (fun _ => []). split; [intros id; now exists []|]. exact (g_door _ _ _ (open_good server name jobs)).
    - intros t c e c' a R (read & P & G) D.
      assert (K : c_door c' = c_door c -> exists read, (forall id, exists z, arrived id (t ++ [(e,a)]) = read id ++ z) /\ doored (side3 server) read (c_door c')).
      { intros ->. exists read. split; [|exact G]. intros id. destruct (P id) as [z Z]. exists (z ++ came_in id e). now rewrite arrived_snoc, Z, app_assoc. }
      destruct D as [D|c' a D H|w D _]; try (now apply K).
      pose proof (R3_step _ _ _ e R) as R'. destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L).
      destruct H; try (now apply K). subst e.
      exists (fun id => arrived id (t ++ [(H3Came d,[])])). split; [intros id; exists []; now rewrite app_nil_r|].
      match goal with H : uni_step _ _ _ _ _ = inl dr, U : peer_uni _ _ = true |- _ => apply peer_uni_ok in U; pose proof (uni_right _ _ _ _ (r3_data d) (r3_fin d) (g_door _ _ _ (L D)) U) as X; rewrite H in X end.
      destruct X as [X _]. rewrite V in X. cbn [with_door c_door]. eapply doored_same; [|exact X]. intros id _. cbn beta. rewrite arrived_snoc. reflexivity. }
  exact H.
Qed.
Lemma same_own own o o' : NoDup (map o_id own) -> In o own -> In o' own -> o_id o = o_id o' -> o = o'.
Proof.
  induction own as [|x own IH]; intros N I J E; [destruct I|]. cbn [map] in N. inversion N as [|? ? A B]; subst.
  destruct I as [->|I], J as [->|J]; auto; exfalso; apply A; [rewrite E|rewrite <- E]; now apply in_map.
Qed.
Lemma own_asks name jobs own o : prepare name 0 jobs = Some own -> In o own -> asks3 name jobs (o_id o) (o_wire o).
Proof.
  intros P I. destruct (prepared _ _ _ _ P) as (F & _). constructor. clear P. revert I. induction F as [|j o' js own' (E & Rq & Rs & fs & q & ps & H & K & C & A) F IH]; [intros []|].
  intros [->|I].
  - destruct (aimed_ok HFTranslateTarget.H3 _ _ _ _ _ A) as (A1 & A2 & _). exists j,fs,q,ps. repeat (split; [first [now left|assumption]|]). exact A2.
  - destruct (IH I) as (j' & fs' & q' & ps' & J & X). exists j',fs',q',ps'. split; [now right|exact X].
Qed.
Theorem h3_conforms server name jobs t c : runs3 (conn3_open server name jobs) t c -> H3Conforms t c.
Proof.
  intros R. destruct (run3_state _ _ _ _ _ R) as (K & V & N & J & _). destruct K as [k1 k2 k3 k4 k5 k6 k7 k8 k9].
  destruct (run3_ends _ _ _ _ _ R) as [F _]. destruct (run_first _ _ _ _ _ R) as (F1 & _ & F3). destruct (run_door _ _ _ _ _ R) as (read & D1 & D2).
  pose proof (dr_streams _ _ _ D2) as St.
  assert (Me : streams (opposite (side3 (c_server c))) [(my_control (c_server c),Control)]) by apply one_stream.
  constructor.
  - rewrite V. exact F1.
  - destruct (c_started c) eqn:S; [right|left; now apply F3]. specialize (k6 eq_refl). cbn beta in k6. split; [exact k6|]. rewrite k6. apply control_right.
  - rewrite V. eauto.
  - intros r I. destruct (F _ I) as [E1 E2]. split; [exact (k3 _ I)|]. split; [exact E1|]. split; [exact E2|].
    destruct (row_facts _ _ (proj1 (Forall_forall _ _) k1 _ I)) as (_ & _ & _ & X & _ & _ & _ & _ & _ & _ & S & C).
    rewrite C. split; [split; [reflexivity|exact (proj1 (HFH3Lifecycle.exchange_request _ _ _ _ _ _ _ _ X))]|]. split; [split; [reflexivity|]|exact S].
    destruct X as (_ & _ & _ & X). exact X.
  - intros id CB Ne. destruct (c_server c) eqn:V'.
    + destruct (in_dec Nat.eq_dec id (ids c)) as [I|I]; [|destruct Ne; exact (k5 eq_refl _ CB I)]. apply in_map_iff in I as (r & E & I). eauto.
    + destruct (c_started c) eqn:S; [|destruct Ne; now apply F3]. destruct (k7 eq_refl eq_refl) as [P W].
      destruct (in_dec Nat.eq_dec id (map o_id (c_own c))) as [I|I]; [|destruct Ne; exact (k8 eq_refl _ CB I)].
      apply in_map_iff in I as (o & <- & I). rewrite (W _ I). now apply own_asks with (own := c_own c).
  - rewrite <- V in St. destruct (c_server c); cbn [side3 opposite] in *.
    + destruct (rows_audited _ _ _ _ St Me k1 k2) as (s & k & A & B & X). exists s,k. auto.
    + destruct (rows_audited _ _ _ _ Me St k1 k2) as (s & k & A & B & X). exists s,k. auto.
Qed.

(** The server answers for its own https authority only. *)
Theorem h3_addressed name jobs t c : runs3 (conn3_open true name jobs) t c -> Forall (fun r => addressed name (asked_events r) = true) (c_rows c).
Proof. intros R. destruct (run3_state _ _ _ _ _ R) as ([_ _ _ K _ _ _ _ _] & V & N & _). now rewrite V, N in K. Qed.

(** ** What the client hands over *)
Lemma closing_gives w bs : ~ In (H3Give bs) (closing w).
Proof. destruct w; intros I; try (destruct I; fail); destruct I as [I|[]]; discriminate. Qed.
Lemma give_moves c e c' a bs : moves c e c' a -> In (H3Give bs) a -> answers3 (c_own c') (c_rows c') = Some bs /\ In (H3Close finished_code) a /\ c_started c' = true.
Proof.
  intros H I. destruct H as [own S E V| | | |id a S V CB O Co [[-> _]|[k ->]]|d r a S E CB O F Ri H]; try (destruct I; fail).
  - destruct I as [I|I]; [discriminate|]. unfold sends in I. rewrite in_app_iff, <- in_rev, !in_map_iff in I. destruct I as [(x & I & _)|(x & I & _)]; discriminate.
  - destruct I as [I|[]]; discriminate.
  - destruct (c_server c).
    + destruct H as [-> _]. destruct I as [I|[]]; discriminate.
    + destruct H as [_ ->]. unfold handed in *. destruct (_ =? _); [|destruct I]. destruct (answers3 _ _) as [bs'|] eqn:N; [|destruct I].
      destruct I as [I|[I|[]]]; [|discriminate]. injection I as ->. split; [reflexivity|]. split; [right; now left|exact S].
Qed.
(** The answers are handed over once all have finished, in the order of
    the jobs, each being the content of the response to its own request. *)
Theorem h3_reports name jobs t c e bs : runs3 (conn3_open false name jobs) t c -> In (H3Give bs) (snd (conn3_did c e)) ->
  Forall2 (fun (j : job3) b => exists r, In r (c_rows (fst (conn3_did c e))) /\ r_method r = ref3_method (fst j) /\
    contents (asked_events r) = snd j /\ contents (answered_events r) = b) jobs bs.
Proof.
  intros R I. pose proof (R3_step _ _ _ e R) as R'. destruct (did3_ok c e) as [D|c' a D H|w D _]; [destruct I| |destruct (closing_gives _ _ I)].
  destruct (give_moves _ _ _ _ _ H I) as (T & _ & Rd). clear H I.
  destruct (run3_state _ _ _ _ _ R') as (K & V & N & J & _). cbn beta in *. destruct K as [K _ _ P _ _ Pr _ _]. rewrite V in *. destruct (Pr eq_refl Rd) as [Pr' _]. clear Pr. rename Pr' into Pr.
  rewrite N, J in Pr. destruct (prepared _ _ _ _ Pr) as (F & U & _).
  assert (G : forall own bs, h2_map (fun o => option_map r_content (find (fun r => r_id r =? o_id o) (c_rows c'))) own = Some bs -> incl own (c_own c') ->
    Forall2 (fun o b => exists r, In r (c_rows c') /\ r_id r = o_id o /\ r_method r = ref3_method (fst (o_job o)) /\ r_asked r = o_wire o /\ r_content r = b) own bs).
  { clear -P U. induction own as [|o own IH]; intros bs H S; cbn [h2_map] in H; [injection H as <-; constructor|].
    destruct (find _ _) as [r|] eqn:Q; [|discriminate]. cbn [option_map] in H. destruct (h2_map _ own) as [bs'|] eqn:H'; [|discriminate]. injection H as <-.
    apply find_some in Q as [Ir Q]. apply Nat.eqb_eq in Q. constructor; [|apply IH; [reflexivity|intros x X; apply S; now right]].
    destruct (P _ Ir) as (o' & Io & E1 & E2 & E3). assert (o' = o) by (apply (same_own (c_own c')); auto; [apply S; now left|congruence]). subst o'.
    exists r. auto. }
  specialize (G _ _ T (incl_refl _)). clear -F G K. revert bs G. induction F as [|j o js own (F1 & F2 & F3 & fs & q & ps & H & _ & C & _) _ IH]; intros bs G; inversion G as [|? b ? bs' X Y]; subst; constructor; [|auto].
  destruct X as (r & Ir & E1 & E2 & E3 & E4). exists r. split; [exact Ir|]. split; [now rewrite E2|].
  split; [unfold asked_events; rewrite E1, E3, H; exact C|]. destruct (row_facts _ _ (proj1 (Forall_forall _ _) K _ Ir)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Z). now rewrite Z.
Qed.
(** With the answers it says that it closes, with H3_NO_ERROR, and all
    the requests have been answered. *)
Theorem h3_closes name jobs t c e bs : runs3 (conn3_open false name jobs) t c -> In (H3Give bs) (snd (conn3_did c e)) ->
  length bs = length jobs /\ In (H3Close finished_code) (snd (conn3_did c e)) /\ graceful (length bs = length jobs) (CloseNow finished_code) False.
Proof.
  intros R I. assert (L : length bs = length jobs) by (symmetry; exact (Forall2_length (h3_reports _ _ _ _ _ _ R I))). split; [exact L|].
  split; [|split; [exact L|now left]]. destruct (did3_ok c e) as [D|c' a D H|w D _]; [destruct I|exact (proj1 (proj2 (give_moves _ _ _ _ _ H I)))|destruct (closing_gives _ _ I)].
Qed.

(** ** No finished request is left waiting *)
(** Once a request stream has ended, there is its row, or the server has
    said that it will not answer it. *)
Theorem h3_prompt server name jobs t c : runs3 (conn3_open server name jobs) t c -> c_dead c = false -> forall d a, In (H3Came d,a) t ->
  client_bidi (r3_sid d) = true -> r3_fin d = true -> In (r3_sid d) (ids c) \/ In (r3_sid d) (c_gone c).
Proof.
  assert (O : forall c id, over3 c id = true -> In id (ids c) \/ In id (c_gone c)).
  { intros c0 id H. unfold over3, taken in H. apply orb_true_iff in H as [H|H]; apply existsb_exists in H as (x & I & E); apply Nat.eqb_eq in E; subst; [left; now apply in_map|now right]. }
  revert t c. refine (runs3_ind' _ _ _ _); [intros _ d a []|]. intros t c e c' a R IH D Al d a' I CB F.
  destruct D as [D|c' a D H|w D _]; [congruence| |discriminate]. specialize (IH D). 
  assert (H' : (In (H3Came d,a') t \/ e = H3Came d)) by (apply in_app_or in I as [I|[I|[]]]; [now left|injection I as -> _; now right]). clear I.
  destruct H' as [I| ->].
  - specialize (IH _ _ I CB F). destruct H; cbn [begun with_door with_in with_gone ids c_rows c_gone]; auto.
    + destruct IH; [now left|right; now right].
    + unfold ids. cbn [with_row c_rows]. rewrite map_app. destruct IH; [left; apply in_or_app; now left|now right].
  - destruct H as [|d0 dr S E U| |d0 S E CB' O' F'|id a S V CB' O' Co|d0 r a S E CB' O' F' Ri]; try discriminate.
    + injection E as <-. apply peer_uni_ok in U. destruct (bidi_not_uni _ _ CB U).
    + apply O. now apply (proj2 (H1 _ eq_refl)).
    + injection E as <-. congruence.
    + cbn [concerns] in Co. subst id. right. now left.
    + injection E as <-. left. unfold ids. cbn [with_row c_rows]. rewrite map_app, <- Ri. apply in_or_app. right. now left.
Qed.
