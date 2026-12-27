(** The final HTTP/3 entries, for every run of the connection controller. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec HFUri H3Stream2 HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Frames
  HFH3Transport HFH3Audit HFH3Session RefH2 RefH3 RefMuxPolicy RefH3Message RefH3Audit RefH3Run.
From FvHttp Require HFH3RequestPath HFH3BaseResume.
Import ListNotations String.StringSyntax.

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
Lemma control_right server : control_begun (side3 server) (peer_control server) ref3_control.
Proof.
  constructor.
  - exists [x04;x00]. split.
    + constructor; [|intros []|reflexivity|constructor; intros _ []].
      unfold peer_control. split; [destruct server; vm_compute; reflexivity|apply classified].
    + unfold ingest. cbn [app]. replace (read_one Open [x04;x00]) with (Next (FSettings []) []) by reflexivity.
      left. eexists. split; [|reflexivity]. left. exists default_value. split; [|reflexivity]. split; [exact defaults_applied|exact defaults_ok].
  - intros reason W. split; [eauto|]. split; [exact I|]. exists []. split; [reflexivity|]. split; [constructor|]. split; [intros i v []|now right].
Qed.
Lemma mine_is_theirs server : my_control server = peer_control (negb server).
Proof. now destruct server. Qed.

(** ** The record *)
Record H3Conforms (server : bool) (t : trace3) (rows : list row) : Prop := {
  (** Nothing is sent before ALPN has selected HTTP/3 and this side's
      control stream has begun. *)
  h3_first : t = [] \/ (forall id, sent id t = []) \/
    (exists p t', t = (H3Begin p, [H3Send (my_control server) ref3_control false]) :: t' /\ negotiated [alpn_h3] p);
  h3_mine : (forall id, sent id t = []) \/ sent (my_control server) t = ref3_control /\ control_begun (side3 (negb server)) (my_control server) (sent (my_control server) t);
  (** No request is looked at, and none is sent, before the peer's. *)
  h3_peer : (rows = [] /\ forall id, client_bidi id = true -> sent id t = []) \/
    exists b z, arrived (peer_control server) t = b ++ z /\ control_begun (side3 server) (peer_control server) b;
  (** The finished exchanges, by the octets of their streams. *)
  h3_wire : forall r, In r rows ->
    (if server then sent (r_id r) t = r_answered r /\ exists z, arrived (r_id r) t = r_asked r ++ z
     else sent (r_id r) t = r_asked r /\ exists z, arrived (r_id r) t = r_answered r ++ z) /\
    ended (r_id r) t /\ closed (r_id r) t /\
    HFH3RequestPath.finished_message unextended nohop noweb Request (asked_events r) HFH3RequestPath.NormalFin /\
    HFH3RequestPath.finished_message unextended nohop noweb (Reply (r_method r)) (answered_events r) HFH3RequestPath.NormalFin /\
    serve3 server (r_method r) (contents (asked_events r)) (contents (answered_events r)) = true;
  h3_audit : exists (s : endpoint AtServer) (k : endpoint AtClient),
    registered s = server_streams /\ registered k = client_streams /\
    journal s = journal_of asked_parts rows /\ journal k = journal_of answered_parts rows /\
    completed_set s k unextended nohop noweb nopush (transactions rows) }.

Lemma dead_forever c0 t c : runs3 c0 t c -> c_dead c = true -> forall e, conn3_did c e = (c,[]).
Proof. intros _ D e. unfold conn3_did. now rewrite D. Qed.
Lemma step_begins c e c' a : conn3_step c e = Some (c',a) -> c_started c = false ->
  exists p, e = H3Begin p /\ negotiated [alpn_h3] p /\ a = [H3Send (my_control (c_server c)) ref3_control false].
Proof.
  destruct e as [p|d|]; cbn [conn3_step]; [| |discriminate]; intros E S; rewrite S in E.
  - rewrite andb_true_r in E. destruct (bytes_eqb p alpn_h3) eqn:P; [|discriminate]. apply bytes_eqb_eq in P. subst p.
    injection E as <- <-. exists alpn_h3. split; [reflexivity|]. split; [|reflexivity]. split; [now left|reflexivity].
  - discriminate.
Qed.
Lemma run_first server name jobs t c : runs3 (conn3_open server name jobs) t c ->
  (c_started c = false -> forall id, sent id t = []) /\
  (t = [] \/ (forall id, sent id t = []) \/
    (exists p t', t = (H3Begin p, [H3Send (my_control server) ref3_control false]) :: t' /\ negotiated [alpn_h3] p)) /\
  (c_dead c = false -> c_started c = false -> t = []).
Proof.
  intros R. induction R as [|t c e R (A & B & C)]; [split; [reflexivity|split; [now left|reflexivity]]|].
  destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L).
  unfold conn3_did. destruct (c_dead c) eqn:D; cbn [fst snd].
  - split; [|split; [|congruence]].
    + intros S id. rewrite sent_snoc, (A S). reflexivity.
    + right. destruct B as [->|[B|(p & t' & -> & N)]].
      * left. reflexivity.
      * left. intros id. now rewrite sent_snoc, B.
      * right. exists p. eexists. split; [reflexivity|exact N].
  - destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd].
    + destruct (c_started c) eqn:S.
      * assert (S' : c_started c' = true).
        { destruct (live_step _ _ _ _ _ _ (L eq_refl) D E) as (L' & _ & V' & _). destruct (c_started c') eqn:S'; [reflexivity|].
          exfalso. destruct (l_fresh _ _ _ L' S') as (_ & _ & _ & Z). specialize (Z (my_control (c_server c))). cbn beta in Z.
          rewrite (l_mine _ _ _ (L eq_refl) S) in Z. discriminate. }
        split; [congruence|]. split; [|congruence]. right. destruct B as [->|[B|(p & t' & -> & N)]].
        -- pose proof (l_mine _ _ _ (L eq_refl) S). discriminate.
        -- pose proof (l_mine _ _ _ (L eq_refl) S) as M. cbn beta in M. rewrite B in M. discriminate.
        -- right. exists p. eexists. split; [reflexivity|exact N].
      * destruct (step_begins _ _ _ _ E S) as (p & -> & N & ->). rewrite (C eq_refl eq_refl), V.
        cbn [conn3_step] in E. rewrite S in E. destruct (bytes_eqb _ _ && _); [|discriminate]. injection E as <-.
        split; [discriminate|]. split; [|discriminate]. right. right. exists p, []. split; [reflexivity|exact N].
    + split; [|split; [|discriminate]].
      * cbn [kill c_started]. intros S id. rewrite sent_snoc, (A S). reflexivity.
      * right. destruct B as [->|[B|(p & t' & -> & N)]].
        -- left. reflexivity.
        -- left. intros id. now rewrite sent_snoc, B.
        -- right. exists p. eexists. split; [reflexivity|exact N].
Qed.

(** The own control stream and the peer's, also after a failure. *)
Definition controls server t c :=
  ((forall id, sent id t = []) \/ sent (my_control server) t = ref3_control) /\
  ((c_rows c = [] /\ forall id, client_bidi id = true -> sent id t = []) \/ exists z, arrived (peer_control server) t = ref3_control ++ z).
Lemma run_controls server name jobs t c : runs3 (conn3_open server name jobs) t c -> controls server t c.
Proof.
  intros R. induction R as [|t c e R [IA IB]]; [split; left; [reflexivity|split; reflexivity]|].
  destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L).
  assert (Quiet : forall c1, c_rows c1 = c_rows c -> forall a, (forall id, sent_by id a = []) -> controls server (t ++ [(e,a)]) c1).
  { intros c1 Rw a Q. split.
    - destruct IA as [IA|IA]; [left; intros id; now rewrite sent_snoc, IA, Q|right; now rewrite sent_snoc, IA, Q].
    - destruct IB as [[I1 I2]|[z IB]]; [left; split; [congruence|]; intros id C; now rewrite sent_snoc, (I2 _ C), Q|].
      right. rewrite arrived_snoc, IB, <- app_assoc. eauto. }
  unfold conn3_did. destruct (c_dead c) eqn:D; cbn [fst snd]; [now apply Quiet|].
  destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd]; [|now apply Quiet].
  destruct (live_step _ _ _ _ _ _ (L eq_refl) D E) as (L' & D' & V' & _). rewrite V in V'.
  destruct L' as [_ _ F' W' [P1 P2] M' _]. rewrite V' in *. split.
  - destruct (c_started c') eqn:S'; [right|left; intros id]; rewrite sent_snoc; [apply M'; reflexivity|]. now apply F'.
  - destruct (c_ready c') eqn:R'; [right|left].
    + exists []. rewrite app_nil_r, arrived_snoc. cbn beta in P1. rewrite P1. now apply bytes_eqb_eq, P2.
    + destruct (W' eq_refl) as (W1 & _ & W3). split; [exact W1|]. intros id C. rewrite sent_snoc. now apply W3.
Qed.

Theorem h3_conforms server name jobs t c : runs3 (conn3_open server name jobs) t c -> H3Conforms server t (c_rows c).
Proof.
  intros R. destruct (run3_state _ _ _ _ _ R) as ((K1 & K2 & K3) & V & _ & _ & _). destruct (run_controls _ _ _ _ _ R) as [A B].
  pose proof (run3_ends _ _ _ _ _ R) as F. rewrite V in *. constructor.
  - apply (run_first _ _ _ _ _ R).
  - destruct A as [A|A]; [now left|]. right. split; [exact A|]. rewrite A, mine_is_theirs. apply control_right.
  - destruct B as [B|[z B]]; [now left|]. right. exists ref3_control, z. split; [exact B|apply control_right].
  - intros r I. destruct (F _ I) as [F1 F2]. split; [exact (K3 _ I)|]. split; [exact F1|]. split; [exact F2|].
    destruct (row_facts _ _ (proj1 (Forall_forall _ _) K1 _ I)) as (_ & _ & _ & X & _ & _ & _ & _ & _ & _ & S & C).
    rewrite C. split; [split; [reflexivity|exact (proj1 (HFH3Lifecycle.exchange_request _ _ _ _ _ _ _ _ X))]|]. split; [split; [reflexivity|]|exact S].
    destruct X as (_ & _ & _ & X). exact X.
  - eapply rows_audited; eauto.
Qed.

(** After a failure the controller asks the transport for one thing only,
    to end the connection. *)
Theorem h3_aborts c e : conn3_step c e = None -> c_dead c = false -> snd (conn3_did c e) = [H3Close fault_code] /\
  forall e', conn3_did (fst (conn3_did c e)) e' = (fst (conn3_did c e),[]).
Proof.
  intros N D. assert (E : conn3_did c e = (kill c,[H3Close fault_code])) by (unfold conn3_did; now rewrite D, N).
  rewrite E. split; reflexivity.
Qed.

(** The server answers for its own https authority only. *)
Theorem h3_addressed name jobs t c : runs3 (conn3_open true name jobs) t c -> Forall (fun r => addressed name (asked_events r) = true) (c_rows c).
Proof.
  revert t c. assert (Q : forall c d c' a, c_server c = true -> request_step c d = Some (c',a) ->
    Forall (fun r => addressed (c_name c) (asked_events r) = true) (c_rows c) -> c_server c' = true /\ c_name c' = c_name c /\ Forall (fun r => addressed (c_name c) (asked_events r) = true) (c_rows c')).
  { clear. intros c d c' a V E F. unfold request_step in E. destruct (scoped_step _ _ _ _ _ _) as [m act]. destruct (taken _ _); [discriminate|]. rewrite V in E.
    destruct act as [|w|b|]; try discriminate; [injection E as <- <-; auto|].
    destruct (heard _ (seen_by c d)) as [[[f1 q] p1]|] eqn:H; [|discriminate]. destruct (heard _ w) as [[[f2 x] p2]|]; [|discriminate].
    destruct (named _ q) eqn:N; [|discriminate]. cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-.
    split; [exact V|]. split; [reflexivity|]. cbn [with_row c_rows]. apply Forall_app. split; [exact F|]. constructor; [|constructor].
    unfold asked_events. cbn [r_id r_asked]. rewrite H. unfold named in N. destruct (addressed _ q); [reflexivity|discriminate]. }
  assert (K : forall ds c c' a, c_server c = true -> catch_up c ds = Some (c',a) ->
    Forall (fun r => addressed (c_name c) (asked_events r) = true) (c_rows c) -> Forall (fun r => addressed (c_name c) (asked_events r) = true) (c_rows c')).
  { induction ds as [|d ds IH]; intros c c' a V E F; cbn [catch_up] in E; [injection E as <- <-; exact F|].
    destruct (request_step c d) as [[c1 x]|] eqn:R; [|discriminate]. destruct (catch_up c1 ds) as [[c2 b]|] eqn:Z; [|discriminate]. injection E as <- _. cbn [fst].
    destruct (Q _ _ _ _ V R F) as (V1 & N1 & F1). rewrite <- N1 in F1 |- *. exact (IH _ _ _ V1 Z F1). }
  intros t c R. induction R as [|t c e R IH]; [constructor|]. destruct (run3_state _ _ _ _ _ R) as (_ & V & N & _ & _).
  unfold conn3_did. destruct (c_dead c); [exact IH|]. destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst]; [|exact IH]. rewrite <- N in IH |- *.
  destruct e as [p|d|]; cbn [conn3_step] in E; [| |discriminate].
  - destruct (_ && _); [|discriminate]. injection E as <- <-. exact IH.
  - destruct (negb _); [discriminate|]. destruct (_ =? _).
    + cbv zeta in E. destruct (r3_fin d); [discriminate|]. destruct (ref3_control_ok _).
      * destruct (c_ready c); [injection E as <- <-; exact IH|]. unfold greeted in E. cbv zeta in E. rewrite V in E. refine (K _ _ _ _ _ E IH). reflexivity.
      * destruct (_ && _); [|discriminate]. injection E as <- <-. exact IH.
    + destruct (client_bidi _); [|discriminate]. destruct (c_ready c); [exact (proj2 (proj2 (Q _ _ _ _ V E IH)))|]. injection E as <- <-. exact IH.
Qed.

(** ** What the client hands over *)
Definition paired c := forall r, In r (c_rows c) -> exists o, In o (c_own c) /\ r_id r = o_id o /\ r_method r = ref3_method (fst (o_job o)) /\ r_asked r = o_wire o.
Definition told c (a : list action3) := forall bs, In (H3Give bs) a -> answers3 (c_own c) (c_rows c) = Some bs /\ c_ready c = true.
Lemma give_paired c d c' a : c_ready c = true -> c_server c = false -> request_step c d = Some (c',a) -> paired c -> paired c' /\ told c' a.
Proof.
  intros Rd V E P. unfold request_step in E. destruct (scoped_step _ _ _ _ _ _) as [m act]. destruct (taken _ _); [discriminate|]. rewrite V in E.
  destruct (find _ _) as [o|] eqn:Q; [|discriminate]. apply find_some in Q as [Io Q]. apply Nat.eqb_eq in Q.
  destruct act as [|w|b|]; try discriminate; [injection E as <- <-; split; [exact P|intros bs []]|].
  cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-. split.
  - intros r I. cbn [with_row c_rows c_own] in *. apply in_app_or in I as [I|[<-|[]]]; [exact (P _ I)|]. exists o. cbn. auto.
  - intros bs I. destruct (_ =? _); [|destruct I]. destruct (answers3 _ _) as [bs'|] eqn:N; [destruct I as [I|[I|[]]]; [|discriminate]|destruct I as [I|[]]; discriminate]. injection I as <-. split; [first [exact N|reflexivity]|exact Rd].
Qed.
Lemma run_paired name jobs t c : runs3 (conn3_open false name jobs) t c -> paired c /\ forall e, told (fst (conn3_did c e)) (snd (conn3_did c e)).
Proof.
  intros R. assert (P : paired c).
  { induction R as [|t c e R IH]; [intros r []|]. destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L).
    unfold conn3_did. destruct (c_dead c) eqn:D; [exact IH|]. destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd]; [|exact IH].
    destruct e as [p|d|]; cbn [conn3_step] in E; [| |discriminate].
    - destruct (_ && _); [|discriminate]. injection E as <- <-. exact IH.
    - destruct (negb _); [discriminate|]. rewrite V in E. destruct (_ =? _).
      + cbv zeta in E. destruct (r3_fin d); [discriminate|]. destruct (ref3_control_ok _).
        * destruct (c_ready c) eqn:Rd; [injection E as <- <-; exact IH|]. unfold greeted in E. cbv zeta in E. rewrite V in E.
          destruct (c_early c); [|discriminate]. destruct (prepare _ _ _) as [[|o l]|]; try discriminate. injection E as <- <-.
          destruct (l_wait _ _ _ (L eq_refl) Rd) as (Z & _). intros r I. cbn [c_rows] in I. rewrite Z in I. destruct I.
        * destruct (_ && _); [|discriminate]. injection E as <- <-. exact IH.
      + destruct (client_bidi _); [|discriminate]. destruct (c_ready c) eqn:Rd; [exact (proj1 (give_paired _ _ _ _ Rd V E IH))|]. injection E as <- <-. exact IH. }
  split; [exact P|]. intros e. destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L).
  unfold conn3_did. destruct (c_dead c) eqn:D; [intros bs []|]. destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd]; [|intros bs [I|[]]; discriminate].
  destruct e as [p|d|]; cbn [conn3_step] in E; [| |discriminate].
  - destruct (_ && _); [|discriminate]. injection E as <- <-. intros bs [I|[]]; discriminate.
  - destruct (negb _); [discriminate|]. rewrite V in E. destruct (_ =? _).
    + cbv zeta in E. destruct (r3_fin d); [discriminate|]. destruct (ref3_control_ok _).
      * destruct (c_ready c) eqn:Rd; [injection E as <- <-; intros bs []|]. unfold greeted in E. cbv zeta in E. rewrite V in E.
        destruct (c_early c); [|discriminate]. destruct (prepare _ _ _) as [[|o l]|]; try discriminate. injection E as <- <-.
        intros bs I. unfold sends in I. rewrite in_app_iff, <- in_rev, !in_map_iff in I. destruct I as [(x & I & _)|(x & I & _)]; discriminate.
      * destruct (_ && _); [|discriminate]. injection E as <- <-. intros bs [].
    + destruct (client_bidi _); [|discriminate]. destruct (c_ready c) eqn:Rd; [exact (proj2 (give_paired _ _ _ _ Rd V E P))|]. injection E as <- <-. intros bs [].
Qed.
Lemma same_own own o o' : NoDup (map o_id own) -> In o own -> In o' own -> o_id o = o_id o' -> o = o'.
Proof.
  induction own as [|x own IH]; intros N I J E; [destruct I|]. cbn [map] in N. inversion N as [|? ? A B]; subst.
  destruct I as [->|I], J as [->|J]; auto; exfalso; apply A; [rewrite E|rewrite <- E]; now apply in_map.
Qed.
(** The answers are handed over once all have finished, in the order of
    the jobs, each being the content of the response to its own request. *)
Theorem h3_reports name jobs t c e bs : runs3 (conn3_open false name jobs) t c -> In (H3Give bs) (snd (conn3_did c e)) ->
  Forall2 (fun (j : job3) b => exists r, In r (c_rows (fst (conn3_did c e))) /\ r_method r = ref3_method (fst j) /\
    contents (asked_events r) = snd j /\ contents (answered_events r) = b) jobs bs.
Proof.
  intros R I. destruct (run_paired _ _ _ _ R) as [_ T]. destruct (T e bs I) as [T1 Rd]. clear T. rename T1 into T. pose proof (R3_step _ _ _ e R) as R'.
  destruct (run_paired _ _ _ _ R') as [P _]. destruct (run3_state _ _ _ _ _ R') as ((K & _ & _) & V & N & J & L).
  set (c' := fst (conn3_did c e)) in *.
  assert (D : c_dead c' = false).
  { unfold c'. unfold conn3_did in *. destruct (c_dead c) eqn:D; [destruct I|]. destruct (conn3_step c e) as [[c1 a]|] eqn:E; [|destruct I as [I|[]]; discriminate].
    destruct (run3_state _ _ _ _ _ R) as (_ & _ & _ & _ & L0). destruct (live_step _ _ _ _ _ _ (L0 D) D E) as (_ & X & _). exact X. }
  specialize (L D). fold c' in Rd.
  pose proof (l_open _ _ _ L Rd V) as Pr. rewrite N, J in Pr. destruct (prepared _ _ _ _ Pr) as (F & U & _).
    assert (G : forall own bs, h2_map (fun o => option_map r_content (find (fun r => r_id r =? o_id o) (c_rows c'))) own = Some bs -> incl own (c_own c') ->
      Forall2 (fun o b => exists r, In r (c_rows c') /\ r_id r = o_id o /\ r_method r = ref3_method (fst (o_job o)) /\ r_asked r = o_wire o /\ r_content r = b) own bs).
    { clear -P U. induction own as [|o own IH]; intros bs H S; cbn [h2_map] in H; [injection H as <-; constructor|].
      destruct (find _ _) as [r|] eqn:Q; [|discriminate]. cbn [option_map] in H. destruct (h2_map _ own) as [bs'|] eqn:H'; [|discriminate]. injection H as <-.
      apply find_some in Q as [Ir Q]. apply Nat.eqb_eq in Q. constructor; [|apply IH; [reflexivity|intros x X; apply S; now right]].
      destruct (P _ Ir) as (o' & Io & E1 & E2 & E3). assert (o' = o) by (apply (same_own (c_own c')); auto; [apply S; now left|congruence]). subst o'.
      exists r. auto. }
    specialize (G _ _ T (incl_refl _)). clear -F G K. revert bs G. induction F as [|j o js own (F1 & F2 & F3 & fs & q & ps & H & _ & C) _ IH]; intros bs G; inversion G as [|? b ? bs' X Y]; subst; constructor; [|auto].
    destruct X as (r & Ir & E1 & E2 & E3 & E4). exists r. split; [exact Ir|]. split; [now rewrite E2|].
    split; [unfold asked_events; rewrite E1, E3, H; exact C|]. destruct (row_facts _ _ (proj1 (Forall_forall _ _) K _ Ir)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Z). now rewrite Z.
Qed.

(** The client closes with H3_NO_ERROR only when it hands over the answers. *)
Lemma close_given name jobs t c e : runs3 (conn3_open false name jobs) t c -> In (H3Close finished_code) (snd (conn3_did c e)) ->
  exists bs, In (H3Give bs) (snd (conn3_did c e)).
Proof.
  intros R. destruct (run3_state _ _ _ _ _ R) as (_ & V & _). unfold conn3_did. destruct (c_dead c); [intros []|].
  destruct (conn3_step c e) as [[c' a]|] eqn:E; cbn [fst snd]; [|intros [I|[]]; discriminate].
  destruct e as [p|d|]; cbn [conn3_step] in E; [| |discriminate].
  - destruct (_ && _); [|discriminate]. injection E as <- <-. intros [I|[]]; discriminate.
  - destruct (negb _); [discriminate|]. rewrite V in E. destruct (_ =? _).
    + cbv zeta in E. destruct (r3_fin d); [discriminate|]. destruct (ref3_control_ok _).
      * destruct (c_ready c); [injection E as <- <-; intros []|]. unfold greeted in E. cbv zeta in E. rewrite V in E.
        destruct (c_early c); [|discriminate]. destruct (prepare _ _ _) as [[|o l]|]; try discriminate. injection E as <- <-.
        intros I. unfold sends in I. rewrite in_app_iff, <- in_rev, !in_map_iff in I. destruct I as [(x & I & _)|(x & I & _)]; discriminate.
      * destruct (_ && _); [|discriminate]. injection E as <- <-. intros [].
    + destruct (client_bidi _); [|discriminate]. destruct (c_ready c); [|injection E as <- <-; intros []].
      unfold request_step in E. destruct (scoped_step _ _ _ _ _ _) as [m act]. destruct (taken _ _); [discriminate|]. rewrite V in E.
      destruct (find _ _); [|discriminate]. destruct act; try discriminate; [injection E as <- <-; intros []|].
      cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-. destruct (_ =? _); [|intros []].
      destruct (answers3 _ _) as [bs|]; [intros _; exists bs; now left|intros [I|[]]; discriminate].
Qed.
Theorem h3_closes name jobs t c e : runs3 (conn3_open false name jobs) t c -> In (H3Close finished_code) (snd (conn3_did c e)) ->
  graceful (exists bs, In (H3Give bs) (snd (conn3_did c e)) /\ length bs = length jobs) (CloseNow finished_code) False.
Proof.
  intros R I. split; [|now left]. destruct (close_given _ _ _ _ _ R I) as [bs B]. exists bs. split; [exact B|].
  symmetry. exact (Forall2_length (h3_reports _ _ _ _ _ _ R B)).
Qed.

(** ** No finished request is left waiting *)
Definition ids c := map r_id (c_rows c).
Lemma scoped_fin a b st i data m act : scoped_step a b st i data true = (m,act) -> act <> H3Wait.
Proof.
  unfold scoped_step, ref3_step. destruct (client_bidi i); [|now intros [= _ <-]]. destruct (ref3_buffer st i) as [pre|]; [|now intros [= _ <-]].
  unfold ref3_finish. destruct a.
  - destruct (ref3_read _) as [q|]; [destruct (ref3_answer q)|]; try (now intros [= _ <-]); destruct (destination_ok _ _ _ _); now intros [= _ <-].
  - destruct (ref3_result _); now intros [= _ <-].
Qed.
Lemma request_done c d c' a : request_step c d = Some (c',a) -> incl (ids c) (ids c') /\ (r3_fin d = true -> In (r3_sid d) (ids c')).
Proof.
  unfold request_step. destruct (scoped_step _ _ _ _ _ _) as [m act] eqn:S. destruct (taken _ _); [discriminate|].
  assert (W : act = H3Wait -> incl (ids c) (ids (with_mux c m)) /\ (r3_fin d = true -> In (r3_sid d) (ids (with_mux c m)))).
  { intros ->. split; [apply incl_refl|]. intros F. rewrite F in S. now apply scoped_fin in S. }
  assert (R : forall r, r_id r = r3_sid d -> incl (ids c) (ids (with_row c m r)) /\ (r3_fin d = true -> In (r3_sid d) (ids (with_row c m r)))).
  { intros r I. unfold ids. cbn [with_row c_rows]. rewrite map_app. split; [now apply incl_appl, incl_refl|]. intros _. apply in_or_app. right. now left. }
  intros E. destruct (c_server c).
  - destruct act as [|w|b|]; try discriminate; [injection E as <- <-; exact (W eq_refl)|].
    destruct (heard _ (seen_by c d)) as [[[f1 q] p1]|]; [|discriminate]. destruct (heard _ w) as [[[f2 x] p2]|]; [|discriminate].
    destruct (named _ q); [|discriminate]. cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-. now apply R.
  - destruct (find _ _); [|discriminate]. destruct act as [|w|b|]; try discriminate; [injection E as <- <-; exact (W eq_refl)|].
    cbv zeta in E. destruct (row_ok _ _); [|discriminate]. injection E as <- <-. now apply R.
Qed.
Lemma catch_done ds : forall c c' a, catch_up c ds = Some (c',a) -> incl (ids c) (ids c') /\ forall d, In d ds -> r3_fin d = true -> In (r3_sid d) (ids c').
Proof.
  induction ds as [|d ds IH]; intros c c' a E; cbn [catch_up] in E.
  - injection E as <- <-. split; [apply incl_refl|intros d []].
  - destruct (request_step c d) as [[c1 x]|] eqn:R; [|discriminate]. destruct (catch_up c1 ds) as [[c2 b]|] eqn:K; [|discriminate]. injection E as <- _. cbn [fst].
    destruct (request_done _ _ _ _ R) as [A B]. destruct (IH _ _ _ K) as [C D]. split; [eapply incl_tran; eauto|]. intros q [<-|I] F; auto.
Qed.
Theorem h3_prompt server name jobs t c : runs3 (conn3_open server name jobs) t c -> c_dead c = false -> forall d a, In (H3Came d,a) t ->
  client_bidi (r3_sid d) = true -> r3_fin d = true -> In (r3_sid d) (ids c) \/ (c_ready c = false /\ In d (c_early c)).
Proof.
  intros R. induction R as [|t c e R IH]; [intros _ d a []|]. destruct (run3_state _ _ _ _ _ R) as (_ & _ & _ & _ & L).
  unfold conn3_did. destruct (c_dead c) eqn:D; cbn [fst snd]; [congruence|]. destruct (conn3_step c e) as [[c' a']|] eqn:E; cbn [fst snd]; [|discriminate].
  specialize (IH eq_refl). specialize (L eq_refl). intros _ d a I B F. apply in_app_or in I.
  assert (H : (In (H3Came d,a) t \/ e = H3Came d)) by (destruct I as [I|[I|[]]]; [now left|injection I as -> _; now right]). clear I.
  destruct e as [p|d0|]; cbn [conn3_step] in E; [| |discriminate].
  - destruct (_ && _) eqn:Z; [|discriminate]. apply andb_true_iff in Z as [_ Z]. apply negb_true_iff in Z. injection E as <- <-.
    destruct H as [H|H]; [|discriminate]. destruct (IH _ _ H B F) as [X|[_ X]]; [now left|]. destruct (l_fresh _ _ _ L Z) as (_ & Y & _). rewrite Y in X. destruct X.
  - destruct (negb _); [discriminate|]. destruct (r3_sid d0 =? peer_control _) eqn:K.
    + assert (H' : In (H3Came d,a) t).
      { destruct H as [H|H]; [exact H|]. injection H as ->. apply Nat.eqb_eq in K. rewrite K in B. destruct (controls_apart (c_server c)) as (_ & Q & _). congruence. }
      specialize (IH _ _ H' B F). cbv zeta in E. destruct (r3_fin d0); [discriminate|]. destruct (ref3_control_ok _).
      * destruct (c_ready c) eqn:Rd; [injection E as <- <-; destruct IH as [X|[X _]]; [now left|congruence]|].
        unfold greeted in E. cbv zeta in E. destruct (c_server c).
        -- destruct (catch_done _ _ _ _ E) as [X Y]. left. destruct IH as [Z|[_ Z]]; [exact (X _ Z)|exact (Y _ Z F)].
        -- destruct (c_early c); [|discriminate]. destruct (prepare _ _ _) as [[|o l]|]; try discriminate. injection E as <- <-. destruct IH as [X|[_ []]]. now left.
      * destruct (c_ready c); [discriminate|]. destruct (_ && _); [|discriminate]. injection E as <- <-. exact IH.
    + destruct (client_bidi _); [|discriminate]. destruct (c_ready c) eqn:Rd.
      * destruct (request_done _ _ _ _ E) as [X Y]. left. destruct H as [H|H]; [|injection H as ->; auto].
        destruct (IH _ _ H B F) as [Z|[Z _]]; [auto|discriminate].
      * injection E as <- <-. cbn [c_ready c_early ids c_rows]. destruct H as [H|H].
        -- destruct (IH _ _ H B F) as [Z|[_ Z]]; [now left|]. right. split; [reflexivity|apply in_or_app; now left].
        -- injection H as ->. right. split; [reflexivity|]. apply in_or_app. right. now left.
Qed.
