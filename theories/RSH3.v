(** The closed system of the two HTTP/3 programs, seen by HCC-X v0.1.

    [client_book] and [server_book] are read off one program's own state
    each: the messages on its lanes, by stream and ordinal, and how far
    each exchange got.  [h3_tabled] says that these books are those of one
    table of exchanges.  So in every run, cut off or not, nothing is in
    conflict ([h3_agrees]), the verdict depends on [Through] alone
    ([h3_verdict]), a finished run fulfils the candidate ([h3_fulfils]),
    and a run that does not is a gap ([h3_open]).

    The instance under which a reader has a message is its own count on
    its own stream.  That this is the message the writer has under the same
    name is not in the books: [h3_grounded] shows it from the octets. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFH3Message HFH3Frames HFH3Transport RefH3Message RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe
  RefH3Wire RefH3Conform RefH3Acts RefH3Support RefH3Origin RefH3Speak RefH3Pair RefH3Closed XOne XOneView RSLedger RSRows.
From FvHttp Require RefH2App XRun HFUri.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Set Default Goal Selector "!".

(** ** The books *)
Definition gone x := match c_life x with Finished3 | Failed3 _ => true | _ => false end.
Definition spoken l := match h3heads (l_events l) with [] => false | _ => true end.
Definition asked_line x fin l := Line (l_id l) (asked_msgs (l_id l) (h3heads (l_events l)) (XRun.h3body (l_events l)) (ended_ (far (gone x) (fin l)))) (far (gone x) (fin l)).
Definition answered_line x id es fin := Line id (answered_msgs id (h3heads es) (XRun.h3body es) (ended_ (far (gone x) fin))) (far (gone x) fin).
Definition client_book x := Book (map (asked_line x l_fin) (filter spoken (m_lanes (c_out x)))) (map (fun l => answered_line x (l_id l) (l_events l) (whole l)) (m_lanes (c_in x))).
Definition server_book x := Book (map (fun l => answered_line x (l_id l) (events_of (c_out x) (l_id l)) (replied x (l_id l))) (filter spoken (m_lanes (c_in x)))) (map (asked_line x whole) (filter spoken (m_lanes (c_in x)))).
Definition h3_seen c s := observed (client_book c) (server_book s).

Lemma says_heads h b : h3heads (says h b) = [h] /\ XRun.h3body (says h b) = b.
Proof.
  assert (G : forall l, h3heads (map Data l) = [] /\ XRun.h3body (map Data l) = concat l) by (induction l as [|x l [H1 H2]]; [split; reflexivity|split; [exact H1|cbn; now rewrite <- H2]]).
  unfold says. destruct (G (pieces b)) as [G1 G2]. split; [change (h :: h3heads (map Data (pieces b)) = [h]); now rewrite G1|].
  change (XRun.h3body (map Data (pieces b)) = b). rewrite G2. apply pieces_whole.
Qed.
(** The first part of a message has its head, or nothing. *)
Lemma part_heads es more h b : es ++ more = says h b -> h3heads es = [] \/ h3heads es = [h].
Proof.
  intros E. pose proof (proj1 (says_heads h b)) as H. rewrite <- E in H. unfold h3heads in *. rewrite flat_map_app in H. destruct (flat_map _ es) as [|x l]; [now left|right]. cbn in H. injection H as -> H. now apply app_eq_nil in H as [-> _].
Qed.
Lemma part_empty es more h b : es ++ more = says h b -> h3heads es = [] -> es = [].
Proof. intros E H. destruct es as [|e es]; [reflexivity|]. unfold says in E. injection E as -> _. discriminate H. Qed.

Lemma lane_there ls l : NoDup (map l_id ls) -> In l ls -> lane_of ls (l_id l) = Some l.
Proof.
  unfold lane_of. induction ls as [|a ls IH]; [intros _ []|]. cbn. intros N I. inversion N as [|? ? A B]; subst. destruct I as [->|I]; [now rewrite Nat.eqb_refl|].
  destruct (l_id a =? l_id l) eqn:E; [|auto]. apply Nat.eqb_eq in E. destruct A. rewrite E. now apply in_map.
Qed.
Lemma nodup_filter {A B} (f : A -> B) p l : NoDup (map f l) -> NoDup (map f (filter p l)).
Proof.
  induction l as [|a l IH]; cbn; [auto|]. intros N. inversion N as [|? ? X Y]; subst. destruct (p a); [cbn; constructor; auto|auto].
  intros I. apply X. apply in_map_iff in I as (b & <- & I). apply filter_In in I as [I _]. now apply in_map.
Qed.

Section Closed.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3).
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Let J := jobs_good _ _ _ Oc.
Definition row_of (p : nat * job3) := let r := answer_to here there (snd p) in Row (stream_of (fst p)) (ask3 there (snd p),job_body (snd p)) (RefH2App.section_of r,rsp_body r).
Definition h3_rows := map row_of (indexed jobs).
Lemma row_in k j : nth_error jobs k = Some j -> In (row_of (k,j)) h3_rows.
Proof. intros N. apply in_map. exact (index_of _ _ _ N). Qed.
Lemma rows_apart : NoDup (map r_id h3_rows).
Proof.
  unfold h3_rows. rewrite map_map. cbn [row_of r_id]. unfold indexed. generalize 0. generalize jobs. clear. intros l. induction l as [|j l IH]; intros n; cbn [length seq combine map fst]; constructor; [|apply IH].
  intros I. apply in_map_iff in I as ([k x] & E & I). cbn [fst] in E. apply combine_seq_nth in I as [L _]. assert (k = n) by (now rewrite <- (stream_div k), E, stream_div). lia.
Qed.

(** *** What is on the lanes *)
Record laned c s : Prop := {
  ld_once : NoDup (map l_id (m_lanes (c_in c))) /\ NoDup (map l_id (m_lanes (c_out c))) /\ NoDup (map l_id (m_lanes (c_in s))) /\ NoDup (map l_id (m_lanes (c_out s)));
  ld_asked : forall o, In o (m_lanes (c_out c)) -> exists k j, l_id o = stream_of k /\ nth_error jobs k = Some j /\ l_events o = says (ask3 there j) (job_body j) /\ l_fin o = true;
  ld_awaited : forall l, In l (m_lanes (c_in c)) -> exists k j o, l_id l = stream_of k /\ nth_error jobs k = Some j /\ In o (m_lanes (c_out c)) /\ l_id o = l_id l /\
    (whole l = true -> let r := answer_to here there j in l_events l = says (RefH2App.section_of r) (rsp_body r));
  ld_heard : forall l, In l (m_lanes (c_in s)) -> whole l = true -> exists k j, l_id l = stream_of k /\ nth_error jobs k = Some j /\ l_events l = says (ask3 there j) (job_body j);
  ld_answered : forall o, In o (m_lanes (c_out s)) -> exists k j l, l_id o = stream_of k /\ nth_error jobs k = Some j /\ l_fin o = true /\ In l (m_lanes (c_in s)) /\ l_id l = l_id o /\ whole l = true /\
    let r := answer_to here there j in l_events o = says (RefH2App.section_of r) (rsp_body r) }.
Lemma bare x : opened3 x -> m_lanes (c_in x) = [] /\ m_lanes (c_out x) = [].
Proof. intros [(name & ->)|(name & js & O)]; [split; reflexivity|]. destruct (client_open _ _ _ O) as [-> _]. split; reflexivity. Qed.
Lemma same_stream k k' : stream_of k = stream_of k' -> k = k'.
Proof. intros E. now rewrite <- (stream_div k), E, stream_div. Qed.
Lemma closed3_laned cuts t c s : closed3 cuts c0 s0 t c s -> laned c s.
Proof.
  intros C. destruct (closed3_joined here _ _ _ Oc _ _ _ _ C) as [_ A1 A2 _ _].
  assert (Pc := party_c here _ _ _ Oc). assert (Ps := party_s here _ _ _ Oc).
  assert (Cl : NoDup (map l_id (m_lanes (c_in c))) /\ NoDup (map l_id (m_lanes (c_out c))) /\
    (forall o, In o (m_lanes (c_out c)) -> exists k j, l_id o = stream_of k /\ nth_error jobs k = Some j /\ l_events o = says (ask3 there j) (job_body j) /\ l_fin o = true) /\
    forall l, In l (m_lanes (c_in c)) -> exists k j o, l_id l = stream_of k /\ nth_error jobs k = Some j /\ In o (m_lanes (c_out c)) /\ l_id o = l_id l /\
    (whole l = true -> let r := answer_to here there j in l_events l = says (RefH2App.section_of r) (rsp_body r))).
  { destruct (stands_rests _ _ _ _ A1) as [[E _]|(t1 & t2 & x & [_ U E _])]; rewrite E; cbn [with_life c_in c_out].
    - destruct (bare _ (pa_opened _ _ _ Pc)) as [-> ->]. split; [constructor|]. split; [constructor|]. split; intros ? [].
    - destruct (client_names _ _ _ _ Oc _ _ U) as (B1 & B2 & B3). pose proof (un_sound _ _ _ _ U) as So. pose proof (proj1 (so_core _ _ _ So)) as K.
      pose proof (he_apart _ _ _ _ _ _ (co_in _ _ _ K)) as N1. pose proof (he_apart _ _ _ _ _ _ (co_out _ _ _ K)) as N2. split; [exact N1|]. split; [exact N2|]. split.
      + intros o I. pose proof (lane_there _ _ N2 I) as L. destruct (c_lane jobs _ _ _ So B1 B3 _ _ (or_intror L)) as (k & j & Ek & N). destruct (c_lanes there jobs _ _ _ So B1 B2 B3 _ _ N) as (l & o' & _ & _ & O & F & Ev & _).
        rewrite Ek in L. assert (o' = o) as -> by congruence. exists k,j. unfold ask_parts in Ev. rewrite (proj2 (message_written _ _)) in Ev. auto.
      + intros l I. pose proof (lane_there _ _ N1 I) as L. destruct (c_lane jobs _ _ _ So B1 B3 _ _ (or_introl L)) as (k & j & Ek & N). destruct (c_lanes there jobs _ _ _ So B1 B2 B3 _ _ N) as (l' & o & L' & D & O & _).
        rewrite <- Ek, L in L'. injection L' as <-. exists k,j,o. destruct (lane_in _ _ _ O) as [Io Eo]. split; [exact Ek|]. split; [exact N|]. split; [exact Io|]. split; [congruence|]. intros W.
        destruct (whole_flat _ W) as (_ & _ & Q & F). pose proof (answered_so here _ _ (job_fine _ _ J _ _ N)) as A. destruct (whole_lane _ _ _ _ _ _ _ So (client_family _ _ _ _ Oc _ _ U) (un_tidy _ _ _ _ U) (down_parts here _ _ J) L F Q) as (ps & P & _ & X).
        apply script_map in P as (k' & j' & Ek' & _ & N' & ->). assert (k' = k) as -> by (apply same_stream; congruence). assert (j' = j) as -> by congruence.
        rewrite D in X. destruct (X _ (sn_scan _ _ _ A)) as (_ & Ev & _). unfold answer_parts in Ev. now rewrite (proj2 (message_written _ _)) in Ev. }
  assert (Sl : NoDup (map l_id (m_lanes (c_in s))) /\ NoDup (map l_id (m_lanes (c_out s))) /\
    (forall l, In l (m_lanes (c_in s)) -> whole l = true -> exists k j, l_id l = stream_of k /\ nth_error jobs k = Some j /\ l_events l = says (ask3 there j) (job_body j)) /\
    forall o, In o (m_lanes (c_out s)) -> exists k j l, l_id o = stream_of k /\ nth_error jobs k = Some j /\ l_fin o = true /\ In l (m_lanes (c_in s)) /\ l_id l = l_id o /\ whole l = true /\
    let r := answer_to here there j in l_events o = says (RefH2App.section_of r) (rsp_body r)).
  { destruct (stands_rests _ _ _ _ A2) as [[E _]|(t1 & t2 & x & [_ U E _])]; rewrite E; cbn [with_life c_in c_out].
    - split; [constructor|]. split; [constructor|]. split; intros ? [].
    - destruct (server_names _ _ _ _ _ U) as [B1 B2]. pose proof (un_sound _ _ _ _ U) as So. pose proof (proj1 (so_core _ _ _ So)) as K.
      pose proof (he_apart _ _ _ _ _ _ (co_in _ _ _ K)) as N1. pose proof (he_apart _ _ _ _ _ _ (co_out _ _ _ K)) as N2. split; [exact N1|]. split; [exact N2|]. split.
      + intros l I W. destruct (whole_flat _ W) as (_ & _ & Q & F). destruct (s_whole there jobs J _ _ _ So B1 (un_family _ _ _ _ U) (un_tidy _ _ _ _ U) _ _ (lane_there _ _ N1 I) F Q) as (k & j & Ek & N & _ & Ev & _).
        exists k,j. unfold ask_parts in Ev. rewrite (proj2 (message_written _ _)) in Ev. auto.
      + intros o I. destruct (s_out here there jobs J _ _ _ So B1 B2 (un_family _ _ _ _ U) (un_tidy _ _ _ _ U) _ _ (lane_there _ _ N2 I)) as (k & j & l & Ek & N & L & W & _ & _ & F & _ & Ev & _).
        exists k,j,l. unfold answer_parts in Ev. rewrite (proj2 (message_written _ _)) in Ev. destruct (lane_in _ _ _ L) as [Il El]. auto 9. }
  destruct Cl as (? & ? & ? & ?), Sl as (? & ? & ? & ?). constructor; auto.
Qed.

(** *** The table *)
Lemma section_final j : job3_ok there j = true -> XRun.interim_fs (RefH2App.section_of (answer_to here there j)) = false /\ XRun.lookup (HFUri.B ":status") (RefH2App.section_of (answer_to here there j)) <> None.
Proof.
  intros _. destruct (decided3 here (ask3 there j) (job_body j) _ (proj1 (ask_method there j))) as [F _]. fold (answer_to here there j) in F.
  pose proof (f3_status _ _ F) as S. unfold replies in S. destruct (field_values _ _) as [|v [|]]; try discriminate. destruct (_ && _) eqn:C; [|discriminate]. injection S as S. rewrite !andb_true_iff in C. destruct C as [[_ L] H].
  apply Nat.leb_le in L. apply Nat.ltb_lt in H. rewrite S in L, H. split; [apply final_section; assumption|discriminate].
Qed.
Lemma spoken_heads l : spoken l = true <-> h3heads (l_events l) <> [].
Proof. unfold spoken. destruct (h3heads _); split; congruence. Qed.
Lemma says_spoken l h b : l_events l = says h b -> spoken l = true.
Proof. intros E. apply spoken_heads. rewrite E, (proj1 (says_heads h b)). discriminate. Qed.
Theorem h3_tabled cuts t c s : closed3 cuts c0 s0 t c s -> Tabled h3_rows (client_book c) (server_book s).
Proof.
  intros C. destruct (closed3_laned _ _ _ _ C) as [(N1 & N2 & N3 & N4) Ask Wait Hear Ans]. pose proof (closed3_holds here _ _ _ Oc _ _ _ _ C) as H. pose proof (c3_requests _ _ _ _ _ _ _ _ H) as Up. pose proof (c3_replies _ _ _ _ _ _ _ _ H) as Dn. clear H.
  assert (Kin : forall x fin ls, map key (map (asked_line x fin) ls) = map l_id ls) by (intros; rewrite map_map; reflexivity).
  assert (Asked : forall x fin l k j more, l_id l = stream_of k -> nth_error jobs k = Some j -> spoken l = true -> says (ask3 there j) (job_body j) = l_events l ++ more -> (fin l = true -> l_events l = says (ask3 there j) (job_body j)) ->
    Rowed h3_rows ask_view (asked_line x fin l) /\ msgs (asked_line x fin l) <> []).
  { intros x fin l k j more K N S P F. apply spoken_heads in S. destruct (part_heads _ _ _ _ (eq_sym P)) as [E|E]; [contradiction|]. split; [|unfold asked_line; cbn [msgs]; rewrite E; discriminate].
    exists (row_of (k,j)). split; [exact (row_in _ _ N)|]. split; [exact K|]. unfold ask_view, row_of, asked_line. cbn [r_id r_ask fst snd msgs stage]. rewrite <- K. apply asked_holds. right. split; [exact E|].
    intros En. rewrite (F (far_ended _ _ En)). apply says_heads. }
  assert (Told : forall x id es fin k j more, id = stream_of k -> nth_error jobs k = Some j -> (es <> [] -> let r := answer_to here there j in says (RefH2App.section_of r) (rsp_body r) = es ++ more) ->
    (fin = true -> let r := answer_to here there j in es = says (RefH2App.section_of r) (rsp_body r)) -> Rowed h3_rows answer_view (answered_line x id es fin)).
  { intros x id es fin k j more K N P F. exists (row_of (k,j)). split; [exact (row_in _ _ N)|]. split; [exact K|]. unfold answer_view, row_of, answered_line. cbn [r_id r_answer fst snd msgs stage]. rewrite <- K.
    apply answered_holds; [exact (proj1 (section_final _ (job_fine _ _ J _ _ N)))|]. destruct es as [|e es].
    - left. split; [reflexivity|]. intros En. discriminate (F (far_ended _ _ En)).
    - destruct (part_heads _ _ _ _ (eq_sym (P ltac:(discriminate)))) as [E|E].
      + discriminate (part_empty _ _ _ _ (eq_sym (P ltac:(discriminate))) E).
      + right. split; [exact E|]. intros En. rewrite (F (far_ended _ _ En)). apply says_heads. }
  assert (Heard : forall l, In l (m_lanes (c_in s)) -> spoken l = true -> exists k j o more, l_id l = stream_of k /\ nth_error jobs k = Some j /\ In o (m_lanes (c_out c)) /\ l_id o = l_id l /\ says (ask3 there j) (job_body j) = l_events l ++ more /\ (whole l = true -> l_events l = says (ask3 there j) (job_body j))).
  { intros l I S. destruct (Up (l_id l) l (lane_there _ _ N3 I)) as (k & j & o & more & K & N & O & E & _). { intros E. apply spoken_heads in S. now rewrite E in S. }
    destruct (lane_in _ _ _ O) as [Io Ko]. destruct (Ask o Io) as (k' & j' & K' & N' & Eo & _). assert (k' = k) as -> by (apply same_stream; congruence). assert (j' = j) as -> by congruence.
    exists k,j,o,more. split; [exact K|]. split; [exact N|]. split; [exact Io|]. split; [exact Ko|]. split; [congruence|]. intros W. destruct (Hear l I W) as (k' & j' & K1 & N1' & E1). assert (k' = k) as -> by (apply same_stream; congruence). now assert (j' = j) as -> by congruence. }
  constructor; cbn [out into client_book server_book].
  - rewrite !Kin, !map_map. cbn [answered_line key]. repeat split; [now apply nodup_filter|exact N1|now apply nodup_filter|now apply nodup_filter].
  - intros x X. apply in_map_iff in X as (o & <- & X). apply filter_In in X as [X S]. destruct (Ask o X) as (k & j & K & N & E & _). apply (Asked c l_fin o k j [] K N S); [rewrite app_nil_r; congruence|auto].
  - intros x X. apply in_map_iff in X as (l & <- & X). apply filter_In in X as [X S]. destruct (Heard l X S) as (k & j & o & more & K & N & O & Ko & P & W). destruct (Asked s whole l k j more K N S P W) as [R1 R2]. split; [exact R1|]. split; [exact R2|].
    destruct (Ask o O) as (k' & j' & _ & _ & Eo & Fo). exists (asked_line c l_fin o). split; [split; [|exact Ko]|]. { apply in_map, filter_In. split; [exact O|exact (says_spoken _ _ _ Eo)]. } intros _. cbn. now rewrite Fo.
  - intros x X. apply in_map_iff in X as (l & <- & X). apply filter_In in X as [X S]. destruct (Heard l X S) as (k & j & o & more & K & N & O & Ko & P & W). split; [|exists (asked_line s whole l); split; [apply in_map, filter_In; auto|reflexivity]].
    apply (Told s _ _ _ k j [] K N); unfold events_of, replied; destruct (lane_of (m_lanes (c_out s)) (l_id l)) as [a|] eqn:A; try congruence; destruct (lane_in _ _ _ A) as [Ia Ka]; destruct (Ans a Ia) as (k' & j' & _ & K' & N' & _ & _ & _ & _ & Ea);
        (assert (k' = k) as -> by (apply same_stream; congruence)); (assert (j' = j) as -> by congruence); cbn zeta in *; intros _; [rewrite app_nil_r; congruence|exact Ea].
  - intros x X. apply in_map_iff in X as (l & <- & X). destruct (Wait l X) as (k & j & o & K & N & O & Ko & W). destruct (Ask o O) as (k0 & j0 & _ & _ & Eo & Fo).
    assert (G : l_events l <> [] -> exists a l' more, In a (m_lanes (c_out s)) /\ l_id a = l_id l /\ l_events a = l_events l ++ more /\ l_fin a = true /\ In l' (m_lanes (c_in s)) /\ l_id l' = l_id l /\ whole l' = true /\
      let r := answer_to here there j in l_events a = says (RefH2App.section_of r) (rsp_body r)).
    { intros E. destruct (Dn _ _ (lane_there _ _ N1 X) E) as (k1 & j1 & a & more & K1 & N1' & A & P & _). destruct (lane_in _ _ _ A) as [Ia Ka]. destruct (Ans a Ia) as (k2 & j2 & l' & K2 & N2' & F & I' & Kl & W' & Ea).
      assert (k2 = k) as -> by (apply same_stream; congruence). assert (j2 = j) as -> by congruence. exists a,l',more. split; [exact Ia|]. split; [exact Ka|]. split; [exact P|]. split; [exact F|]. split; [exact I'|]. split; [congruence|]. split; [exact W'|exact Ea]. }
    split; [|split].
    + destruct (l_events l) as [|e es] eqn:El.
      * apply (Told c _ _ _ k j [] K N); [congruence|]. intros Wl. now apply W.
      * destruct (G ltac:(discriminate)) as (a & _ & more & _ & _ & P & _ & _ & _ & _ & Ea). apply (Told c _ _ _ k j more K N); [intros _; cbn zeta in *; congruence|exact W].
    + exists (asked_line c l_fin o). split; [|exact Ko]. apply in_map, filter_In. split; [exact O|exact (says_spoken _ _ _ Eo)].
    + intros M. destruct (G ltac:(intros E; apply M; cbn [answered_line msgs]; now rewrite E)) as (a & l' & more & Ia & Ka & P & F & I' & Kl & W' & Ea).
      destruct (Hear l' I' W') as (_ & j' & _ & _ & E'). exists (answered_line s (l_id l') (events_of (c_out s) (l_id l')) (replied s (l_id l'))).
      split; [split; [|exact Kl]|]. { apply in_map_iff. exists l'. split; [reflexivity|]. apply filter_In. split; [exact I'|exact (says_spoken _ _ _ E')]. }
      unfold events_of, replied. rewrite Kl, <- Ka, (lane_there _ _ N4 Ia), F. split; [|reflexivity]. cbn [answered_line msgs]. rewrite Ea, (proj1 (says_heads _ _)). unfold answered_msgs. cbn [rinst]. rewrite (proj1 (section_final _ (job_fine _ _ J _ _ N))). discriminate.
Qed.

(** *** The verdicts *)
Lemma asks_have r : In r h3_rows -> XRun.lookup (HFUri.B ":method") (fst (r_ask r)) <> None.
Proof. unfold h3_rows. rewrite in_map_iff. intros ([k [[m p] b]] & <- & _). discriminate. Qed.
Lemma answers_have r : In r h3_rows -> XRun.lookup (HFUri.B ":status") (fst (r_answer r)) <> None.
Proof. unfold h3_rows. rewrite in_map_iff. intros ([k j] & <- & _). discriminate. Qed.
(** Whatever was cut off, and wherever, nothing is in conflict. *)
Theorem h3_agrees cuts t c s : closed3 cuts c0 s0 t c s -> Agrees (h3_seen c s).
Proof. intros C. exact (linked_agrees _ _ (tabled_links _ rows_apart _ _ (h3_tabled _ _ _ _ C))). Qed.
Theorem h3_verdict cuts t c s : closed3 cuts c0 s0 t c s -> (Fulfils (h3_seen c s) <-> Through h3_rows (client_book c) (server_book s)).
Proof. intros C. exact (tabled_verdict _ rows_apart asks_have answers_have _ _ (h3_tabled _ _ _ _ C)). Qed.
Theorem h3_open cuts t c s : closed3 cuts c0 s0 t c s -> ~ Through h3_rows (client_book c) (server_book s) -> Open_ (h3_seen c s).
Proof.
  intros C N. pose proof (tabled_links _ rows_apart _ _ (h3_tabled _ _ _ _ C)) as L. apply (unsettled_open _ _ L). intros S. apply N, (h3_verdict _ _ _ _ C), (fulfils_settled _ _ L), S.
Qed.
(** The candidate names the resource of every job but one that [wide_target] is about. *)
Definition narrow_jobs := forall j, In j jobs -> wide_target (job_method j) (job_path j) = false.
Lemma job_named k j : nth_error jobs k = Some j -> (named (row_of (k,j)) <-> wide_target (job_method j) (job_path j) = false).
Proof.
  intros N. pose proof (job_fine _ _ J _ _ N) as F. destruct j as [[m p] b]. unfold job3_ok in F. rewrite !andb_true_iff in F. destruct F as [[[A _] _] _].
  destruct (aimed_target _ _ _ _ _ A (or_introl eq_refl)) as (u & x & T & I & K); try reflexivity. unfold named, row_of. cbn [r_ask fst snd job_method job_path]. split.
  - intros (u' & x' & T' & K' & _). rewrite T in T'. injection T' as <-. rewrite K in K'. now destruct (wide_target m p).
  - intros W. rewrite W in K. eauto.
Qed.
Lemma got_whole cuts t c s k j : closed3 cuts c0 s0 t c s -> outcomes c = all_right here there jobs -> nth_error jobs k = Some j -> exists l, In l (m_lanes (c_in c)) /\ l_id l = stream_of k /\ whole l = true.
Proof.
  intros C O N. destruct (closed3_joined here _ _ _ Oc _ _ _ _ C) as [_ A1 _ _ _].
  assert (G : In (stream_of k,right3 here there j) (c_got c)).
  { assert (I : In (stream_of k,right3 here there j) (outcomes c)).
    { rewrite O. unfold all_right. apply in_map_iff. exists (k,j). split; [reflexivity|exact (index_of _ _ _ N)]. }
    unfold outcomes in I. apply in_map_iff in I as (id & E & _). injection E as -> E. destruct (find _ _) as [y|] eqn:F; [|discriminate]. apply find_some in F as [F Q]. apply Nat.eqb_eq in Q. rewrite <- E, <- Q. now destruct y. }
  destruct (stands_rests _ _ _ _ A1) as [[E _]|(t1 & t2 & x & [_ U E _])]; rewrite E in *; cbn [with_life c_in c_got] in *.
  - exfalso. destruct (client_open _ _ _ Oc) as [Eo _]. rewrite Eo in G. destruct G.
  - destruct (client_names _ _ _ _ Oc _ _ U) as (B1 & B2 & B3). destruct (c_outcome here there jobs _ _ _ (un_sound _ _ _ _ U) B1 B2 B3 (client_family _ _ _ _ Oc _ _ U) _ _ G) as (k' & j' & l & E' & _ & L & W & _). destruct (lane_in _ _ _ L). eauto.
Qed.
(** Once the client has an answer to each of its requests, whether the
    connection was closed in order or cut off after that, HCC-X calls the
    run safe. *)
Theorem h3_fulfils cuts t c s : closed3 cuts c0 s0 t c s -> outcomes c = all_right here there jobs -> narrow_jobs -> Fulfils (h3_seen c s).
Proof.
  intros C O Na. apply (h3_verdict _ _ _ _ C). destruct (closed3_laned _ _ _ _ C) as [(N1 & N2 & N3 & N4) Ask _ Hear Ans]. pose proof (c3_replies _ _ _ _ _ _ _ _ (closed3_holds here _ _ _ Oc _ _ _ _ C)) as Dn.
  intros x r X R Kr. cbn [out client_book] in X. apply in_map_iff in X as (o & <- & X). apply filter_In in X as [X _]. destruct (Ask o X) as (k & j & K & N & _ & F). cbn [asked_line key stage] in *. rewrite F. split; [reflexivity|].
  assert (r = row_of (k,j)) as -> by (apply (same_row _ rows_apart); [exact R|exact (row_in _ _ N)|change (r_id r = stream_of k); congruence]). split; [apply (job_named _ _ N), Na; exact (nth_error_In _ _ N)|].
  destruct (got_whole _ _ _ _ _ _ C O N) as (l & Il & Kl & W).
  assert (E : l_events l <> []). { destruct (closed3_laned _ _ _ _ C) as [_ _ Wait _ _]. destruct (Wait l Il) as (_ & j' & _ & _ & _ & _ & _ & E). rewrite (E W). discriminate. }
  destruct (Dn _ _ (lane_there _ _ N1 Il) E) as (_ & _ & a & _ & _ & _ & A & _). destruct (lane_in _ _ _ A) as [Ia Ka]. destruct (Ans a Ia) as (_ & _ & l' & _ & _ & Fa & I' & K' & W' & _). destruct (Hear l' I' W') as (_ & j' & _ & _ & E').
  assert (S' : spoken l' = true) by exact (says_spoken _ _ _ E').
  exists (asked_line s whole l'),(answered_line s (l_id l') (events_of (c_out s) (l_id l')) (replied s (l_id l'))),(answered_line c (l_id l) (l_events l) (whole l)). cbn [into out server_book client_book].
  split; [split; [apply in_map, filter_In; auto|cbn; congruence]|]. split; [cbn; now rewrite W'|].
  split; [split; [apply in_map_iff; exists l'; split; [reflexivity|apply filter_In; auto]|cbn; congruence]|]. split; [left; cbn; unfold replied; now rewrite K', (lane_there _ _ N4 Ia), Fa|].
  split; [split; [apply in_map_iff; exists l; auto|cbn; congruence]|]. left. cbn. now rewrite W.
Qed.
Corollary h3_finished t c s : closed3 false c0 s0 t c s -> c_life c = Finished3 -> narrow_jobs -> Fulfils (h3_seen c s).
Proof. intros C F Na. apply (h3_fulfils _ _ _ _ C); [|exact Na]. exact (proj1 (client3_through here _ _ _ Oc _ _ _ C F)). Qed.
(** And without that proviso it does not, though the run is the same: once
    the request that the candidate cannot place is written, the run stays
    a gap to the end. *)
Theorem h3_wide_gap cuts t c s o k j : closed3 cuts c0 s0 t c s -> In o (m_lanes (c_out c)) -> l_id o = stream_of k -> nth_error jobs k = Some j -> wide_target (job_method j) (job_path j) = true -> Open_ (h3_seen c s).
Proof.
  intros C I K N W. apply (h3_open _ _ _ _ C). intros T. destruct (closed3_laned _ _ _ _ C) as [_ Ask _ _ _]. destruct (Ask o I) as (_ & j' & _ & _ & E & _).
  destruct (T (asked_line c l_fin o) (row_of (k,j))) as (_ & M & _); [apply in_map, filter_In; split; [exact I|exact (says_spoken _ _ _ E)]|exact (row_in _ _ N)|exact K|]. apply (job_named _ _ N) in M. congruence.
Qed.

(** *** Which message it is *)
(** The instance in the reader's books is a message that the writer put on
    the wire: the field section with that ordinal on that stream, for the
    octets that the one has read and for those that the other has
    written. *)
Definition Grounded x tx y ty (l : list line) := forall z m, In z l -> In m (msgs z) -> exists h i u v,
  placed (m_log (c_in x)) (key z) (heard (events3 tx) (key z)) (snd (fst m)) h i u /\ placed (m_log (c_out y)) (key z) (sent (acts3 ty) (key z)) (snd (fst m)) h i v /\
  RefH3Origin.named i = fst m /\ vf (snd m) = Some (regular h).
Lemma grounded_line x tx y ty l h es v : lane_of (m_lanes (c_in x)) (l_id l) = Some l -> matched jobs x tx y ty -> l_events l = Headers h :: es -> vf v = Some (regular h) ->
  exists h0 i u w, placed (m_log (c_in x)) (l_id l) (heard (events3 tx) (l_id l)) 0 h0 i u /\ placed (m_log (c_out y)) (l_id l) (sent (acts3 ty) (l_id l)) 0 h0 i w /\ RefH3Origin.named i = (l_id l,0) /\ vf v = Some (regular h0).
Proof.
  intros L M E V. destruct (M _ _ L ltac:(rewrite E; discriminate)) as (_ & _ & _ & _ & _ & _ & _ & _ & P). destruct (P [] h es E) as (i & u & w & P1 & P2). exists h,i,u,w. split; [exact P1|]. split; [exact P2|]. split; [|exact V].
  destruct (pl_name _ _ _ _ _ _ _ P1) as [A B]. unfold RefH3Origin.named. rewrite A, B. reflexivity.
Qed.
Lemma veiled_fields t v : vf (veil t v) = vf v. Proof. unfold veil. destruct t; [reflexivity|]. now destruct (vrole v). Qed.
Theorem h3_grounded cuts t c s : closed3 cuts c0 s0 t c s -> Grounded s (of3 true t) c (of3 false t) (into (server_book s)) /\ Grounded c (of3 false t) s (of3 true t) (into (client_book c)).
Proof.
  intros C. destruct (closed3_laned _ _ _ _ C) as [(N1 & N2 & N3 & N4) Ask _ _ Ans]. pose proof (closed3_holds here _ _ _ Oc _ _ _ _ C) as H. pose proof (c3_requests _ _ _ _ _ _ _ _ H) as Up. pose proof (c3_replies _ _ _ _ _ _ _ _ H) as Dn. clear H.
  assert (Step : forall x tx y ty l m v h es, NoDup (map l_id (m_lanes (c_in x))) -> matched jobs x tx y ty -> In l (m_lanes (c_in x)) -> l_events l = Headers h :: es -> m = ((l_id l,0),v) -> vf v = Some (regular h) ->
    exists h i u w, placed (m_log (c_in x)) (l_id l) (heard (events3 tx) (l_id l)) (snd (fst m)) h i u /\ placed (m_log (c_out y)) (l_id l) (sent (acts3 ty) (l_id l)) (snd (fst m)) h i w /\ RefH3Origin.named i = fst m /\ vf (snd m) = Some (regular h)).
  { intros x tx y ty l m v h es Nd Mt Il E -> V. exact (grounded_line _ _ _ _ _ _ _ _ (lane_there _ _ Nd Il) Mt E V). }
  assert (Fst : forall x tx y ty l h b, matched jobs x tx y ty -> NoDup (map l_id (m_lanes (c_in x))) -> In l (m_lanes (c_in x)) -> l_events l <> [] ->
    (forall o, lane_of (m_lanes (c_out y)) (l_id l) = Some o -> l_events o = says h b) -> exists es, l_events l = Headers h :: es).
  { intros x tx y ty l h b Mt Nd Il E Wo. destruct (Mt _ _ (lane_there _ _ Nd Il) E) as (_ & _ & o & more & _ & _ & O & P & _). rewrite (Wo _ O) in P. destruct (l_events l) as [|e es]; [contradiction|]. unfold says in P. injection P as <- _. eauto. }
  split; intros z m Z M.
  - cbn [into server_book] in Z. apply in_map_iff in Z as (l & <- & Z). apply filter_In in Z as [Z S]. cbn [asked_line key msgs] in *.
    destruct (Up _ _ (lane_there _ _ N3 Z)) as (_ & _ & o & more & _ & _ & O & _). { intros E. apply spoken_heads in S. now rewrite E in S. }
    destruct (Ask o (proj1 (lane_in _ _ _ O))) as (_ & j & _ & _ & Eo & _).
    destruct (Fst _ _ _ _ l (ask3 there j) (job_body j) Up N3 Z) as (es & E). { intros E. apply spoken_heads in S. now rewrite E in S. } { intros o' O'. congruence. }
    unfold asked_msgs in M. rewrite E in M. cbn [h3heads flat_map Datatypes.app] in M. destruct M as [<-|[]]. eapply (Step _ _ _ _ l _ _ _ _ N3 Up Z E eq_refl). now rewrite veiled_fields.
  - cbn [into client_book] in Z. apply in_map_iff in Z as (l & <- & Z). cbn [answered_line key msgs] in *.
    assert (Ne : l_events l <> []) by (intros E; rewrite E in M; destruct M).
    destruct (Dn _ _ (lane_there _ _ N1 Z) Ne) as (_ & _ & o & more & _ & _ & O & P & _). destruct (Ans o (proj1 (lane_in _ _ _ O))) as (k & j & _ & _ & N & _ & _ & _ & _ & Eo). cbn zeta in Eo.
    destruct (Fst _ _ _ _ l (RefH2App.section_of (answer_to here there j)) (rsp_body (answer_to here there j)) Dn N1 Z Ne) as (es & E). { intros o' O'. replace o' with o by congruence. exact Eo. }
    destruct (part_heads (l_events l) more _ _ (eq_trans (eq_sym P) Eo)) as [H|H]; [rewrite E in H; discriminate H|].
    unfold answered_msgs in M. rewrite H in M. cbn [rinst] in M. rewrite (proj1 (section_final _ (job_fine _ _ J _ _ N))) in M. destruct M as [<-|[]]. eapply (Step _ _ _ _ l _ _ _ _ N1 Dn Z E eq_refl). now rewrite veiled_fields.
Qed.
End Closed.
