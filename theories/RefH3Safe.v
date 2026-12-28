(** What holds of an HTTP/3 connection all along.

    [core] ties the state of [RefH3Run] to the octets that have come and
    gone.  The peer's part of the streams is read as HF's audit reads it,
    and so is this side's own part; every response stands for one request
    of the state, and every outcome of a client for one response.  One
    consequence is that the program never fails to read what it has written
    itself: the reason [Stuck] does not occur ([never_stuck]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Response HFUri H3Stream2 HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run.
From FvHttp Require Server RefH2App HFH3Fields.
Import ListNotations String.StringSyntax.

(** ** Lanes by number *)
Lemma lane_in ls id l : lane_of ls id = Some l -> In l ls /\ l_id l = id.
Proof. intros H. apply find_some in H as [I E]. now apply Nat.eqb_eq in E. Qed.
Lemma lane_out ls id : lane_of ls id = None <-> ~ In id (map l_id ls).
Proof.
  split.
  - intros H I. apply in_map_iff in I as (l & <- & I). pose proof (find_none _ _ H _ I) as X. cbn in X. now rewrite Nat.eqb_refl in X.
  - intros N. destruct (lane_of ls id) as [l|] eqn:E; [|reflexivity]. apply lane_in in E as [I <-]. destruct N. now apply in_map.
Qed.
Lemma lane_split ls id l : lane_of ls id = Some l -> exists a b, ls = a ++ l :: b /\ ~ In id (map l_id a).
Proof.
  induction ls as [|x ls IH]; [discriminate|]. unfold lane_of. cbn [find]. destruct (Nat.eqb_spec (l_id x) id) as [E|E].
  - intros [= ->]. exists [], ls. split; [reflexivity|intros []].
  - intros H. destruct (IH H) as (a & b & -> & N). exists (x :: a), b. split; [reflexivity|]. intros [X|X]; [exact (E X)|exact (N X)].
Qed.
Lemma lane_app a b id : lane_of (a ++ b) id = match lane_of a id with Some l => Some l | None => lane_of b id end.
Proof. unfold lane_of. induction a as [|x a IH]; [reflexivity|]. cbn [app find]. destruct (_ =? _); [reflexivity|exact IH]. Qed.
Lemma lane_here a l b : ~ In (l_id l) (map l_id a) -> lane_of (a ++ l :: b) (l_id l) = Some l.
Proof. intros N. rewrite lane_app, (proj2 (lane_out _ _) N). unfold lane_of. cbn [find]. now rewrite Nat.eqb_refl. Qed.
Lemma lane_else a l l' b id : l_id l' = l_id l -> id <> l_id l -> lane_of (a ++ l' :: b) id = lane_of (a ++ l :: b) id.
Proof. intros E N. rewrite !lane_app. unfold lane_of at 2 4. cbn [find]. rewrite E, (proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity. Qed.
Lemma change_split a l b g : ~ In (l_id l) (map l_id a) -> ~ In (l_id l) (map l_id b) -> change (a ++ l :: b) (l_id l) g = a ++ g l :: b.
Proof.
  intros A B. unfold change. rewrite map_app. cbn [map]. rewrite Nat.eqb_refl.
  assert (K : forall x, ~ In (l_id l) (map l_id x) -> map (fun q => if l_id q =? l_id l then g q else q) x = x).
  { induction x as [|y x IH]; [reflexivity|]. cbn [map]. intros N. rewrite IH by (intros I; apply N; now right). destruct (Nat.eqb_spec (l_id y) (l_id l)) as [E|]; [destruct N; now left|reflexivity]. }
  now rewrite !K.
Qed.
Lemma change_lookup ls id g j : (forall l, l_id (g l) = l_id l) -> lane_of (change ls id g) j = if j =? id then option_map g (lane_of ls j) else lane_of ls j.
Proof.
  intros G. unfold lane_of, change. induction ls as [|x ls IH]; [now destruct (j =? id)|]. cbn [map find].
  destruct (Nat.eqb_spec (l_id x) id) as [E|E]; rewrite ?G; destruct (Nat.eqb_spec (l_id x) j) as [E'|E']; try exact IH.
  - assert (j = id) as -> by congruence. now rewrite Nat.eqb_refl.
  - rewrite (proj2 (Nat.eqb_neq j id)) by congruence. reflexivity.
Qed.

(** ** How a lane goes on *)
Definition frozen l := l_quit l || whole l.
Lemma frozen_still who d l : frozen l = true -> chew1 who d l = Still.
Proof.
  unfold frozen, whole, chew1. destruct (l_quit l); [reflexivity|]. cbn [orb negb]. destruct (l_fin l); [|discriminate]. cbn [andb].
  destruct (l_halt l); [discriminate|]. destruct (l_rest l); [reflexivity|discriminate].
Qed.
Lemma frozen_poured data fin l : frozen l = true -> poured data fin l = l.
Proof. unfold frozen, whole, poured. destruct (l_quit l), (l_fin l); cbn; try reflexivity; discriminate. Qed.
Record evolves l l' : Prop := {
  ev_id : l_id l' = l_id l;
  ev_dir : l_dir l' = l_dir l;
  ev_head : forall h, head_of l = Some h -> head_of l' = Some h;
  ev_frozen : frozen l = true -> l' = l }.
Lemma evolves_refl l : evolves l l. Proof. constructor; auto. Qed.
Lemma evolves_trans a b c : evolves a b -> evolves b c -> evolves a c.
Proof. intros [A1 A2 A3 A4] [B1 B2 B3 B4]. constructor; try congruence; auto. intros F. pose proof (A4 F) as ->. auto. Qed.
Lemma step_head d p e p' : step d p e = Some p' -> forall h, (match p with Content _ h _ | Ended _ h _ _ => Some h | Await _ => None end) = Some h ->
  (match p' with Content _ h _ | Ended _ h _ _ => Some h | Await _ => None end) = Some h.
Proof.
  destruct p as [i|i h bs|i h bs t], e; cbn [step]; intros S h0 E; try discriminate; injection E as <-;
    repeat match type of S with (if ?b then _ else _) = _ => destruct b | (match ?b with _ => _ end) = _ => destruct b end; try discriminate; injection S as <-; reflexivity.
Qed.
Lemma chew1_evolves who d l d' ys l' : chew1 who d l = Ate d' ys l' -> evolves l l' /\ same_stream l l'.
Proof.
  intros C. assert (N : frozen l = false) by (destruct (frozen l) eqn:F; [now rewrite (frozen_still _ _ _ F) in C|reflexivity]).
  assert (T : forall e rest f, tell d l e rest f = Ate d' ys l' -> evolves l l' /\ same_stream l l').
  { intros e rest f. unfold tell. destruct (step _ _ _) as [p|] eqn:S; [|discriminate]. intros [= _ _ <-]. split; [|repeat split].
    constructor; try reflexivity; [exact (step_head _ _ _ _ S)|congruence]. }
  unfold chew1 in C. destruct (l_quit l); [discriminate|]. destruct (l_halt l) as [s|].
  - destruct (decode_section _ _ _); try discriminate. destruct (step _ _ _) as [p|] eqn:S; [|discriminate]. injection C as _ _ <-. split; [|repeat split].
    constructor; try reflexivity; [exact (step_head _ _ _ _ S)|congruence].
  - destruct (read_one _ _) as [| | | |f rest]; try discriminate. destruct (placement _ _ _); [|discriminate]. destruct f; try discriminate; try exact (T _ _ _ C).
    destruct (parse_section _ _ _ _); [|discriminate]. destruct (enqueue _ _); [|discriminate]. injection C as _ _ <-. split; [|repeat split].
    constructor; try reflexivity; [auto|congruence].
Qed.
Lemma chew_evolves who : forall fuel d xs l d' xs' l', chew fuel who d xs l = inl (d',xs',l') -> evolves l l' /\ same_stream l l'.
Proof.
  induction fuel as [|n IH]; intros d xs l d' xs' l'; cbn [chew]; [intros [= _ _ <-]; split; [apply evolves_refl|repeat split]|].
  destruct (chew1 who d l) as [| |d1 ys l1] eqn:C; [|discriminate|]; [intros [= _ _ <-]; split; [apply evolves_refl|repeat split]|].
  intros H. destruct (chew1_evolves _ _ _ _ _ _ C) as [E1 (A1 & A2 & A3 & A4 & A5)], (IH _ _ _ _ _ _ H) as [E2 (B1 & B2 & B3 & B4 & B5)]. split; [eapply evolves_trans; eauto|]. repeat split; congruence.
Qed.
Lemma sweep_evolves who : forall todo d xs past d' xs' ls, sweep who d xs past todo = inl (d',xs',ls) -> exists new, ls = past ++ new /\ Forall2 (fun l l' => evolves l l' /\ same_stream l l') todo new.
Proof.
  induction todo as [|l todo IH]; intros d xs past d' xs' ls; cbn [sweep]; [intros [= _ _ <-]; exists []; rewrite app_nil_r; auto|].
  destruct (chew _ _ _ _ _) as [[[d1 xs1] l1]|] eqn:C; [|discriminate]. intros H. destruct (IH _ _ _ _ _ _ H) as (new & -> & F). exists (l1 :: new).
  split; [now rewrite <- app_assoc|]. constructor; [exact (chew_evolves _ _ _ _ _ _ _ _ C)|exact F].
Qed.
(** The lanes of a later state. *)
Definition later ls ls' := forall id l, lane_of ls id = Some l -> exists l', lane_of ls' id = Some l' /\ evolves l l'.
Lemma later_refl ls : later ls ls. Proof. intros id l H. exists l. split; [exact H|apply evolves_refl]. Qed.
Lemma later_trans a b c : later a b -> later b c -> later a c.
Proof. intros A B id l H. destruct (A _ _ H) as (l1 & H1 & E1), (B _ _ H1) as (l2 & H2 & E2). exists l2. split; [exact H2|eapply evolves_trans; eauto]. Qed.
Lemma swept_lookup who m m' : swept who m = inl m' -> forall id,
  match lane_of (m_lanes m) id with
  | Some l => exists l', lane_of (m_lanes m') id = Some l' /\ evolves l l' /\ same_stream l l'
  | None => lane_of (m_lanes m') id = None end.
Proof.
  unfold swept. destruct (sweep _ _ _ _ _) as [[[d xs] ls]|] eqn:S; [|discriminate]. intros [= <-] id. cbn [m_lanes].
  destruct (sweep_evolves _ _ _ _ _ _ _ _ S) as (new & -> & F). cbn [app]. clear S. induction F as [|l l' a b [E Q] F IH]; [reflexivity|].
  unfold lane_of in *. cbn [find]. rewrite (ev_id _ _ E). destruct (_ =? _); [eauto|exact IH].
Qed.
Lemma swept_later who m m' : swept who m = inl m' -> later (m_lanes m) (m_lanes m').
Proof. intros S id l H. pose proof (swept_lookup _ _ _ S id) as X. rewrite H in X. destruct X as (l' & A & B & _). eauto. Qed.
Lemma pour_later m id data fin : later (m_lanes m) (m_lanes (pour m id data fin)).
Proof.
  intros j l H. cbn [pour m_lanes]. rewrite change_lookup by (intros x; unfold poured; now destruct (_ || _)). rewrite H. destruct (j =? id); [|exists l; split; [reflexivity|apply evolves_refl]].
  eexists. split; [reflexivity|]. constructor; try (unfold poured; destruct (_ || _); reflexivity); [|now apply frozen_poured].
  intros h. unfold poured. destruct (_ || _); auto.
Qed.
Lemma enroll_later m id dir : later (m_lanes m) (m_lanes (enroll m id dir)).
Proof. intros j l H. exists l. split; [|apply evolves_refl]. cbn [enroll m_lanes]. now rewrite lane_app, H. Qed.
Lemma cease_later m id : (forall l, lane_of (m_lanes m) id = Some l -> frozen l = false) -> later (m_lanes m) (m_lanes (cease m id)).
Proof.
  intros N j l H. cbn [cease m_lanes]. rewrite change_lookup by reflexivity. rewrite H. destruct (Nat.eqb_spec j id) as [->|]; [|exists l; split; [reflexivity|apply evolves_refl]].
  eexists. split; [reflexivity|]. constructor; try reflexivity; [auto|]. intros F. rewrite (N _ H) in F. discriminate.
Qed.

(** ** One message on a stream of this side *)
Lemma chew_still who d xs l n : chew1 who d l = Still -> chew (S n) who d xs l = inl (d,xs,l).
Proof. intros S. cbn [chew]. now rewrite S. Qed.
Lemma sweep_still who d : forall ls xs past, Forall (fun l => chew1 who d l = Still) ls -> sweep who d xs past ls = inl (d,xs,past ++ ls).
Proof.
  induction ls as [|l ls IH]; intros xs past F; cbn [sweep]; [now rewrite app_nil_r|]. inversion F as [|? ? S F']; subst.
  rewrite (chew_still _ _ _ _ _ S), (IH _ _ F'), <- app_assoc. reflexivity.
Qed.
Lemma sweep_one who d a l b xs ys l' : Forall (fun l => chew1 who d l = Still) a -> Forall (fun l => chew1 who d l = Still) b ->
  chew (S (weight l)) who d xs l = inl (d,xs ++ ys,l') -> sweep who d xs [] (a ++ l :: b) = inl (d,xs ++ ys,a ++ l' :: b).
Proof.
  intros A B C. assert (G : forall past, sweep who d xs past (a ++ l :: b) = inl (d,xs ++ ys,past ++ a ++ l' :: b)); [|exact (G [])].
  induction A as [|x a S _ IH]; intros past; cbn [app sweep].
  - now rewrite C, (sweep_still _ _ _ _ _ B), <- app_assoc.
  - rewrite (chew_still _ _ _ _ _ S), IH, <- app_assoc. reflexivity.
Qed.
Definition calm who m := m_dec m = m_dec fresh_out /\ Forall (fun o => chew1 who (m_dec fresh_out) o = Still) (m_lanes m).
Theorem say_right c seen id dir data fin o ys o' : minded (peer c) seen (m_dec fresh_out) (c_out c) -> calm (peer c) (c_out c) ->
  match lane_of (m_lanes (c_out c)) id with Some x => o = x | None => o = new_lane id dir /\ identifiers AtClient Bidi id end ->
  chew (S (weight (poured data fin o))) (peer c) (m_dec fresh_out) (m_log (c_out c)) (poured data fin o) = inl (m_dec fresh_out,m_log (c_out c) ++ ys,o') ->
  chew1 (peer c) (m_dec fresh_out) o' = Still ->
  exists m', say c id dir data fin = Goes (with_out c m') [H3Send id data fin] /\ minded (peer c) seen (m_dec fresh_out) m' /\ calm (peer c) m' /\
    forall j, lane_of (m_lanes m') j = if j =? id then Some o' else lane_of (m_lanes (c_out c)) j.
Proof.
  intros H [Id Ca] L C St. unfold say.
  set (m0 := match lane_of (m_lanes (c_out c)) id with Some _ => c_out c | None => enroll (c_out c) id dir end).
  assert (M0 : minded (peer c) seen (m_dec fresh_out) m0 /\ calm (peer c) m0 /\ m_log m0 = m_log (c_out c) /\ lane_of (m_lanes m0) id = Some o /\ forall j, j <> id -> lane_of (m_lanes m0) j = lane_of (m_lanes (c_out c)) j).
  { unfold m0. destruct (lane_of _ id) as [x|] eqn:E; [subst x; split; [exact H|]; split; [split; assumption|]; auto|]. destruct L as [-> Nu]. pose proof (proj1 (lane_out _ _) E) as N.
    split; [now apply enroll_held|]. split; [split; [exact Id|apply Forall_app; split; [exact Ca|repeat constructor]]|]. split; [reflexivity|]. cbn [enroll m_lanes]. split.
    - rewrite lane_app, E. unfold lane_of. cbn. now rewrite Nat.eqb_refl.
    - intros j J. rewrite lane_app. destruct (lane_of _ j); [reflexivity|]. unfold lane_of. cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. }
  clearbody m0. destruct M0 as (M1 & [M2 M2'] & M3 & M4 & M5). destruct (lane_split _ _ _ M4) as (a & b & Sp & Na). destruct (lane_in _ _ _ M4) as [_ Io].
  pose proof (he_apart _ _ _ _ _ _ M1) as Ap. rewrite Sp, map_app in Ap. cbn [map] in Ap. pose proof (NoDup_remove_2 _ _ _ Ap) as Nb. rewrite in_app_iff in Nb.
  rewrite Sp in M2'. apply Forall_app in M2' as [Fa Fb]. inversion Fb as [|? ? _ Fb']; subst x l.
  pose proof (chew_evolves _ _ _ _ _ _ _ _ C) as [Ev _]. assert (Io' : l_id o' = l_id o) by (rewrite (ev_id _ _ Ev); unfold poured; now destruct (_ || _)).
  assert (P : swept (peer c) (pour m0 id data fin) = inl (Mind (m_dec fresh_out) (m_log (c_out c) ++ ys) (a ++ o' :: b))).
  { unfold swept. cbn [pour m_dec m_log m_lanes]. rewrite Sp. subst id. rewrite change_split by tauto. rewrite M2, M3, (sweep_one _ _ _ _ _ _ ys o' Fa Fb'); [reflexivity|exact C]. }
  rewrite P. eexists. split; [reflexivity|]. split; [exact (proj1 (swept_held _ _ _ _ _ (pour_held _ _ _ _ id data fin M1) P))|].
  split; [split; [reflexivity|apply Forall_app; split; [exact Fa|constructor; assumption]]|]. cbn [m_lanes]. intros j. destruct (Nat.eqb_spec j id) as [->|J].
  - rewrite <- Io, <- Io'. apply lane_here. rewrite Io', Io. exact Na.
  - rewrite <- (M5 _ J), Sp. apply lane_else; congruence.
Qed.

(** ** The octets that have come and gone *)
Definition heard1 id e := match e with H3Came d => if r3_sid d =? id then r3_data d else [] | _ => [] end.
Definition heard (es : list event3) id := flat_map (heard1 id) es.
Definition sent1 id a := match a with H3Send i b _ => if i =? id then b else [] | _ => [] end.
Definition sent (acts : list action3) id := flat_map (sent1 id) acts.
(** This side has ended its part of the stream, one way or the other. *)
Definition shut1 id a := match a with H3Send i _ true | H3Drop i _ => i =? id | _ => false end.
Definition shut (acts : list action3) id := existsb (shut1 id) acts.
(** After that nothing goes there. *)
Definition uses id a := match a with H3Send i _ _ | H3Drop i _ => i =? id | _ => false end.
Definition orderly (acts : list action3) := forall x a y id, acts = x ++ a :: y -> uses id a = true -> shut x id = false.
Lemma heard_app a b id : heard (a ++ b) id = heard a id ++ heard b id. Proof. apply flat_map_app. Qed.
Lemma sent_app a b id : sent (a ++ b) id = sent a id ++ sent b id. Proof. apply flat_map_app. Qed.
Lemma shut_app a b id : shut (a ++ b) id = shut a id || shut b id. Proof. apply existsb_app. Qed.
Lemma orderly_none : orderly []. Proof. intros [|? ?] ? ? ? E; discriminate. Qed.
Lemma orderly_snoc acts a : orderly acts -> (forall id, uses id a = true -> shut acts id = false) -> orderly (acts ++ [a]).
Proof.
  intros O N x b y id E U. destruct y as [|z y _] using rev_ind.
  - apply app_inj_tail in E as [-> ->]. auto.
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. eapply O; eauto.
Qed.
Lemma orderly_idle acts a : orderly acts -> (forall id, uses id a = false) -> orderly (acts ++ [a]).
Proof. intros O N. apply orderly_snoc; [exact O|]. intros id U. rewrite N in U. discriminate. Qed.

(** ** What a stream of this side holds *)
(** The interim responses so far, and a message after them. *)
Definition put_notes (i : list (list field)) := flat_map (fun fs => put_frame 1 (block_of fs)) i.
Record opened o dir i : Prop := {
  op_dir : l_dir o = dir; op_events : l_events o = map Headers i; op_seen : l_seen o = put_notes i;
  op_phase : l_phase o = Await i; op_fin : l_fin o = false; op_eager : eager o; op_rest : l_rest o = [] }.
Record closed_with o dir i fs b : Prop := {
  cl_dir : l_dir o = dir; cl_events : l_events o = map Headers i ++ says fs b; cl_seen : l_seen o = put_notes i ++ put_message fs b;
  cl_fin : l_fin o = true; cl_whole : whole o = true; cl_quit : l_quit o = false; cl_fits : fits fs = true }.
Lemma new_opened id dir : opened (new_lane id dir) dir []. Proof. constructor; try reflexivity. split; reflexivity. Qed.
Lemma opened_still who d o dir i : opened o dir i -> chew1 who d o = Still.
Proof. intros [_ _ _ _ F [Q H] R]. unfold chew1. now rewrite Q, H, F, R. Qed.
Definition ready c id dir i := match lane_of (m_lanes (c_out c)) id with Some x => opened x dir i | None => i = [] /\ identifiers AtClient Bidi id end.
Theorem say_message c seen id dir i fs b : minded (peer c) seen (m_dec fresh_out) (c_out c) -> calm (peer c) (c_out c) -> ready c id dir i ->
  fits fs = true -> next_is_interim dir fs = false ->
  exists m' o', say c id dir (put_message fs b) true = Goes (with_out c m') [H3Send id (put_message fs b) true] /\ minded (peer c) seen (m_dec fresh_out) m' /\ calm (peer c) m' /\
    closed_with o' dir i fs b /\ forall j, lane_of (m_lanes m') j = if j =? id then Some o' else lane_of (m_lanes (c_out c)) j.
Proof.
  intros H Ca L F N. set (o := match lane_of (m_lanes (c_out c)) id with Some x => x | None => new_lane id dir end).
  assert (O : opened o dir i /\ l_id o = id) by (unfold o, ready in *; destruct (lane_of _ id) eqn:E; [split; [exact L|exact (proj2 (lane_in _ _ _ E))]|destruct L as [-> _]; split; [apply new_opened|reflexivity]]).
  destruct O as [[O1 O2 O3 O4 O5 [O6 O7] O8] Io].
  set (o1 := poured (put_message fs b) true o).
  assert (P1 : l_id o1 = l_id o /\ l_dir o1 = dir /\ l_seen o1 = l_seen o ++ put_message fs b /\ l_rest o1 = put_message fs b /\ l_fin o1 = true /\ eager o1 /\ l_phase o1 = Await i /\ l_events o1 = l_events o).
  { unfold o1, poured. rewrite O5, O6. cbn [orb]. cbn. rewrite O8. repeat split; auto. }
  destruct P1 as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7).
  pose proof (read_message (peer c) (m_dec fresh_out) (m_log (c_out c)) o1 fs b i P5 eq_refl P3 F P6 ltac:(now rewrite P1)) as R.
  set (o' := ending o1 fs b) in *.
  assert (W : whole o' = true) by (unfold o', ending, after, whole; cbn; now rewrite P4).
  destruct (say_right c seen id dir (put_message fs b) true o (plain_log (l_id o1) fs) o' H Ca) as (m' & A & B & C & D); [|exact R|apply frozen_still; unfold frozen; rewrite W; apply orb_true_r|].
  { unfold o, ready in *. destruct (lane_of _ id); [reflexivity|]. split; [reflexivity|tauto]. }
  exists m',o'. repeat (split; [assumption|]). split; [|exact D]. constructor; auto; unfold o', ending, after; cbn; auto; [now rewrite P7, O2|now rewrite P2, O3].
Qed.
Theorem say_notice c seen id dir i fs : minded (peer c) seen (m_dec fresh_out) (c_out c) -> calm (peer c) (c_out c) -> ready c id dir i ->
  fits fs = true -> next_is_interim dir fs = true ->
  exists m' o', say c id dir (put_frame 1 (block_of fs)) false = Goes (with_out c m') [H3Send id (put_frame 1 (block_of fs)) false] /\ minded (peer c) seen (m_dec fresh_out) m' /\ calm (peer c) m' /\
    opened o' dir (i ++ [fs]) /\ forall j, lane_of (m_lanes m') j = if j =? id then Some o' else lane_of (m_lanes (c_out c)) j.
Proof.
  intros H Ca L F N. set (o := match lane_of (m_lanes (c_out c)) id with Some x => x | None => new_lane id dir end).
  assert (O : opened o dir i /\ l_id o = id) by (unfold o, ready in *; destruct (lane_of _ id) eqn:E; [split; [exact L|exact (proj2 (lane_in _ _ _ E))]|destruct L as [-> _]; split; [apply new_opened|reflexivity]]).
  destruct O as [[O1 O2 O3 O4 O5 [O6 O7] O8] Io].
  set (o1 := poured (put_frame 1 (block_of fs)) false o).
  assert (P1 : l_id o1 = l_id o /\ l_dir o1 = dir /\ l_seen o1 = l_seen o ++ put_frame 1 (block_of fs) /\ l_rest o1 = put_frame 1 (block_of fs) /\ l_fin o1 = false /\ eager o1 /\ l_phase o1 = Await i /\ l_events o1 = l_events o).
  { unfold o1, poured. rewrite O5, O6. cbn [orb]. cbn. rewrite O8. repeat split; auto. }
  destruct P1 as (P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7).
  pose proof (read_notice (peer c) (m_dec fresh_out) (m_log (c_out c)) o1 fs i P5 eq_refl P3 F P6 ltac:(now rewrite P1)) as R.
  set (o' := noted o1 fs) in *.
  assert (W : opened o' dir (i ++ [fs])).
  { constructor; unfold o', noted, after; cbn; auto; [now rewrite P7, O2, map_app|rewrite P2, O3; unfold put_notes; rewrite flat_map_app; cbn; now rewrite app_nil_r|now rewrite P6|split; reflexivity]. }
  destruct (say_right c seen id dir (put_frame 1 (block_of fs)) false o (plain_log (l_id o1) fs) o' H Ca) as (m' & A & B & C & D); [|exact R|exact (opened_still _ _ _ _ _ W)|].
  { unfold o, ready in *. destruct (lane_of _ id); [reflexivity|]. split; [reflexivity|tauto]. }
  exists m',o'. auto.
Qed.
Lemma final_next m fs st : replies fs = Some st -> next_is_interim (Reply m) fs = false.
Proof.
  intros B. cbn [next_is_interim]. unfold informational. unfold replies in B.
  destruct (field_values HFH3Fields.status_name _) as [|v [|]]; try discriminate. destruct (_ && _) eqn:Q in B; [|discriminate]. rewrite !andb_true_iff, Nat.leb_le in Q.
  apply andb_false_iff. right. apply Nat.ltb_ge. lia.
Qed.

(** ** The invariant *)
(** An answer that waits for content, or a whole one, as [decide3] gives
    it for the head and the content that the peer's part stands for. *)
Record answered name l h o : Prop := {
  an_begun : exists i, (i = [] \/ i = [RefH2App.go_ahead] /\ well_begun h = true /\ Server.expects_continue (as3 [] h []) = true) /\
    if l_fin o then exists b, frozen l = true /\ field_values (HFUri.B ":method") h = [method3 h] /\
        ((RefH2App.is_connect h = true /\ tunnel_ok h = true /\ b = []) \/ (RefH2App.is_connect h = false /\ whole l = true /\ request_ok (method3 h) (l_events l) = true /\ willing h = true /\ b = content_of l)) /\
        let r := decide3 name h b in closed_with o (Reply (method3 h)) i (RefH2App.section_of r) (rsp_body r)
    else i <> [] /\ opened o (Reply (method3 h)) i }.
Record serving c : Prop := {
  se_jobs : c_jobs c = [] /\ c_got c = [];
  se_lanes : forall id l, lane_of (m_lanes (c_in c)) id = Some l -> l_dir l = Request /\ (l_quit l = true -> over3 c id = true);
  se_said : forall id o, lane_of (m_lanes (c_out c)) id = Some o -> exists l h, lane_of (m_lanes (c_in c)) id = Some l /\ head_of l = Some h /\ answered (c_name c) l h o;
  se_gone : forall id, In id (c_gone c) -> replied c id = false /\ exists l, lane_of (m_lanes (c_in c)) id = Some l /\ frozen l = true;
  (** After a GOAWAY: the streams from its number on are refused. *)
  se_cut : forall n, c_cut c = Some n -> n mod 4 = 0 /\ in_range n /\ forall id l, n <= id -> lane_of (m_lanes (c_in c)) id = Some l -> In id (c_gone c) /\ l_quit l = true }.
Definition stream_of k := HFH3Transport.number AtClient Bidi k.
Definition outcome_right es c l (x : outcome3) :=
  match x with
  | Answered3 _ _ | Malformed3 => whole l = true /\ exists m, l_dir l = Reply m /\ x = outcome_of m l
  | WasReset3 code => l_quit l = true /\ In (H3Reset (l_id l) code) es
  | Unprocessed3 => l_quit l = true /\ exists n, peer_cut c = Some n /\ n <= l_id l
  | Lost3 => False
  | Cancelled3 => l_quit l = true /\ In (H3Cancel (l_id l)) es end.
Record asking es n c : Prop := {
  as_plain : c_gone c = [] /\ c_cut c = None;
  as_jobs : forall k j, k < n -> nth_error (c_jobs c) k = Some j -> exists l o, lane_of (m_lanes (c_in c)) (stream_of k) = Some l /\ l_dir l = Reply (job_method j) /\
    lane_of (m_lanes (c_out c)) (stream_of k) = Some o /\ closed_with o Request [] (ask3 (c_name c) j) (job_body j);
  as_only : forall id l, lane_of (m_lanes (c_in c)) id = Some l \/ lane_of (m_lanes (c_out c)) id = Some l -> exists k, k < n /\ k < length (c_jobs c) /\ id = stream_of k;
  as_got : forall id x, In (id,x) (c_got c) -> exists l, lane_of (m_lanes (c_in c)) id = Some l /\ outcome_right es c l x;
  as_once : NoDup (map fst (c_got c));
  as_quit : forall id l, lane_of (m_lanes (c_in c)) id = Some l -> l_quit l = true -> got c id = true }.
Record base (es : list event3) (acts : list action3) c : Prop := {
  co_door : doored (me c) (heard es) (c_door c);
  co_in : minded (me c) (d_kinds (c_door c)) (m_dec fresh_in) (c_in c);
  co_out : minded (peer c) (my_streams (c_server c)) (m_dec fresh_out) (c_out c);
  co_calm : calm (peer c) (c_out c);
  co_heard : forall id l, lane_of (m_lanes (c_in c)) id = Some l -> exists z, heard es id = l_seen l ++ z /\ (l_quit l = false -> l_fin l = false -> z = []);
  co_new : forall id, identifiers AtClient Bidi id -> lane_of (m_lanes (c_in c)) id = None -> heard es id = [];
  co_control : sent acts (my_control (c_server c)) = my_hello ++ match c_cut c with Some n => put_frame 7 (vint62 n) | None => [] end;
  co_said : forall id, id <> my_control (c_server c) -> id <> my_decoder (c_server c) -> sent acts id = match lane_of (m_lanes (c_out c)) id with Some o => l_seen o | None => [] end;
  co_shut : forall id, shut acts id = over3 c id;
  co_orderly : orderly acts }.
Definition side es n c := if c_server c then serving c else asking es n c.

(** ** Numbers *)
Lemma control_apart server id : identifiers AtClient Bidi id -> id <> my_control server /\ id <> my_decoder server.
Proof. intros [_ M]. destruct server; split; intros ->; vm_compute in M; discriminate. Qed.
Lemma request_right id : request_id id = true <-> identifiers AtClient Bidi id.
Proof. unfold request_id, client_bidi, identifiers, in_range. rewrite andb_true_iff, Z.ltb_lt, Nat.eqb_eq. reflexivity. Qed.
Lemma peer_uni_right c id : peer_uni (c_server c) id = true <-> identifiers (opposite (me c)) Uni id.
Proof. unfold peer_uni, identifiers, in_range, me. rewrite andb_true_iff, Z.ltb_lt, Nat.eqb_eq. reflexivity. Qed.
Lemma in_lane es acts c id l : base es acts c -> lane_of (m_lanes (c_in c)) id = Some l -> identifiers AtClient Bidi id /\ l_id l = id /\ lane_ok (m_dec (c_in c)) (m_log (c_in c)) l.
Proof. intros C L. apply lane_in in L as [I <-]. pose proof (he_lanes _ _ _ _ _ _ (co_in _ _ _ C)) as F. rewrite Forall_forall in F. specialize (F _ I). split; [exact (lo_id _ _ _ F)|auto]. Qed.
Lemma out_lane es acts c id l : base es acts c -> lane_of (m_lanes (c_out c)) id = Some l -> identifiers AtClient Bidi id /\ l_id l = id /\ lane_ok (m_dec (c_out c)) (m_log (c_out c)) l.
Proof. intros C L. apply lane_in in L as [I <-]. pose proof (he_lanes _ _ _ _ _ _ (co_out _ _ _ C)) as F. rewrite Forall_forall in F. specialize (F _ I). split; [exact (lo_id _ _ _ F)|auto]. Qed.
Lemma over_in c id : over3 c id = true <-> In id (c_gone c) \/ replied c id = true.
Proof. unfold over3. rewrite orb_true_iff, mem_nat. reflexivity. Qed.

Lemma over3_split c id : over3 c id = false -> ~ In id (c_gone c) /\ replied c id = false.
Proof. unfold over3. rewrite orb_false_iff. intros [A B]. split; [|exact B]. rewrite <- mem_nat. congruence. Qed.

(** ** Parts of a step *)
Record kin c c' : Prop := {
  ki_same : c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ c_door c' = c_door c /\ c_ins c' = c_ins c /\ c_ack c' = c_ack c /\ c_cut c' = c_cut c;
  ki_log : exists ys, m_log (c_in c') = m_log (c_in c) ++ ys;
  ki_table : resident_table (m_dec (c_in c')) = resident_table (m_dec (c_in c)) }.
Lemma kin_refl c : kin c c. Proof. constructor; [repeat split|exists []; now rewrite app_nil_r|reflexivity]. Qed.
Lemma kin_trans a b c : kin a b -> kin b c -> kin a c.
Proof. intros [(A1&A2&A3&A4&A5&A6&A7) (x & X) A8] [(B1&B2&B3&B4&B5&B6&B7) (y & Y) B8]. constructor; [repeat split; congruence|exists (x ++ y); now rewrite Y, X, app_assoc|congruence]. Qed.
(** Nothing but stream [id] is touched. *)
Definition aside id c c' := map l_id (m_lanes (c_in c')) = map l_id (m_lanes (c_in c)) /\ forall j, j <> id ->
  lane_of (m_lanes (c_in c')) j = lane_of (m_lanes (c_in c)) j /\ lane_of (m_lanes (c_out c')) j = lane_of (m_lanes (c_out c)) j /\
  existsb (Nat.eqb j) (c_gone c') = existsb (Nat.eqb j) (c_gone c) /\ got c' j = got c j.
Lemma aside_refl id c : aside id c c. Proof. split; auto. Qed.
Definition stillness c := Forall (fun l => chew1 (me c) (m_dec (c_in c)) l = Still) (m_lanes (c_in c)).
Definition quiet server a := sent a (my_decoder server) = [].
Lemma still_ceased c id m : m = cease (c_in c) id -> stillness c -> Forall (fun l => chew1 (me c) (m_dec m) l = Still) (m_lanes m).
Proof.
  intros -> S. cbn [cease m_lanes m_dec]. unfold change. apply Forall_map. eapply Forall_impl; [|exact S]. intros l L.
  destruct (_ =? _); [apply frozen_still; reflexivity|]. apply still_table with (m_dec (c_in c)); [reflexivity|exact L].
Qed.
Lemma answered_later name l l' h o : evolves l l' -> answered name l h o -> answered name l' h o.
Proof.
  intros E [(i & I & A)]. constructor. exists i. split; [exact I|]. destruct (l_fin o); [|exact A]. destruct A as (b & F & A). exists b. now rewrite (ev_frozen _ _ E F).
Qed.
Lemma asked_method m h es : request_ok m es = true -> opening es = h -> field_values (HFUri.B ":method") h = [m].
Proof.
  unfold request_ok. destruct (RefH3Message.settled _) as [[[[i h'] bs] tr]|] eqn:S; [|discriminate]. destruct i; [|discriminate]. rewrite !andb_true_iff. intros [[[_ A] _] _] <-.
  rewrite (opening_ok _ _ _ _ _ _ S eq_refl). unfold asks in A. rewrite !andb_true_iff in A. destruct A as [[_ A] _].
  change (HFUri.B ":method") with HFH3Fields.method_name. destruct (field_values _ _) as [|x [|]]; try discriminate. destruct (field_values _ _) as [|? [|]]; try discriminate. destruct (field_values _ _) as [|? [|]]; try discriminate.
  rewrite !andb_true_iff in A. destruct A as [[[A _] _] _]. apply bytes_eqb_eq in A. congruence.
Qed.
Lemma request_head l h m : l_dir l = Request -> scan (l_dir l) (l_events l) = Some (l_phase l) -> head_of l = Some h -> request_ok m (l_events l) = true -> field_values (HFUri.B ":method") h = [m].
Proof.
  intros D Sc H R. pose proof R as R'. unfold request_ok in R'. rewrite <- D, Sc in R'. unfold head_of in H.
  apply asked_method with (l_events l); [exact R|]. rewrite D in Sc.
  destruct (l_phase l) as [|i x bs|i x bs t]; [discriminate| |]; injection H as ->; cbn [RefH3Message.settled] in R'; destruct i; try discriminate; eapply opening_ok; [now rewrite Sc|reflexivity|now rewrite Sc|reflexivity].
Qed.
Lemma method_same h m : field_values (HFUri.B ":method") h = [m] -> method3 h = m.
Proof. unfold method3, RefH2App.the. now intros ->. Qed.
Lemma connect_method h : RefH2App.is_connect h = true -> field_values (HFUri.B ":method") h = [method3 h].
Proof.
  unfold RefH2App.is_connect, method3, RefH2App.the. destruct (field_values _ _) as [|x [|]]; intros E; apply bytes_eqb_eq in E; [discriminate|reflexivity|discriminate].
Qed.
Lemma asked_plain m es h : request_ok m es = true -> field_values (HFUri.B ":method") h = [m] -> RefH2App.is_connect h = false.
Proof.
  intros R M. unfold RefH2App.is_connect, RefH2App.the. rewrite M. cbn [hd]. destruct (bytes_eqb m s_CONNECT) eqn:E; [|reflexivity]. exfalso. apply bytes_eqb_eq in E. subst m.
  unfold request_ok in R. destruct (RefH3Message.settled _) as [[[[i x] bs] tr]|]; [|discriminate]. destruct i; [|discriminate]. rewrite !andb_true_iff in R. destruct R as [[[_ A] _] _]. unfold asks in A. discriminate A.
Qed.
Lemma due_answer c l h b stop : l_dir l = Request -> scan (l_dir l) (l_events l) = Some (l_phase l) -> due c l = Answer h b stop ->
  l_quit l = false /\ over3 c (l_id l) = false /\ head_of l = Some h /\ field_values (HFUri.B ":method") h = [method3 h] /\
  ((RefH2App.is_connect h = true /\ tunnel_ok h = true /\ b = [] /\ stop = (if whole l then None else Some finished_code)) \/
   (RefH2App.is_connect h = false /\ whole l = true /\ request_ok (method3 h) (l_events l) = true /\ willing h = true /\ b = content_of l /\ stop = None)).
Proof.
  intros D Sc. unfold due. destruct (_ || _) eqn:Q; [discriminate|]. apply orb_false_iff in Q as [Q O]. destruct (head_of l) as [x|] eqn:H; [|destruct (whole l); discriminate].
  destruct (RefH2App.is_connect x && tunnel_ok x) eqn:C.
  - apply andb_true_iff in C as [C T]. intros [= -> <- <-]. do 3 (split; [auto|]). split; [now apply connect_method|]. left. auto.
  - destruct (whole l) eqn:W; [|destruct (well_begun x && _ && _); discriminate]. destruct (request_ok _ _) eqn:R; cbn [andb orb]; [|destruct (strange x && _); discriminate].
    destruct (willing x) eqn:Wi; [|discriminate]. intros [= -> <- <-]. pose proof (request_head _ _ _ D Sc H R) as M. do 4 (split; [auto|]). right. split; [exact (asked_plain _ _ _ R M)|]. auto 7.
Qed.
Lemma tells_apart server : my_control server <> my_decoder server. Proof. destruct server; discriminate. Qed.
Ltac parts := cbn [with_door with_ins with_ack with_in with_out with_gone with_got with_cut with_life c_server c_name c_jobs c_door c_ins c_ack c_in c_out c_gone c_got c_cut c_life] in *.
Lemma sent_none acts a id : sent [a] id = [] -> sent (acts ++ [a]) id = sent acts id. Proof. intros E. now rewrite sent_app, E, app_nil_r. Qed.
Lemma sent_else acts i b fin id : id <> i -> sent (acts ++ [H3Send i b fin]) id = sent acts id.
Proof. intros N. apply sent_none. cbn [sent sent1 flat_map]. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. Qed.
Lemma base_say es acts c id b fin m' o' : base es acts c -> over3 c id = false -> identifiers AtClient Bidi id ->
  minded (peer c) (my_streams (c_server c)) (m_dec fresh_out) m' -> calm (peer c) m' -> (forall j, lane_of (m_lanes m') j = if j =? id then Some o' else lane_of (m_lanes (c_out c)) j) ->
  l_seen o' = match lane_of (m_lanes (c_out c)) id with Some o => l_seen o | None => [] end ++ b -> l_fin o' = fin -> base es (acts ++ [H3Send id b fin]) (with_out c m').
Proof.
  intros [A B C D E F G H I J] O Nu M Ca Lk Se Fi. destruct (control_apart (c_server c) id Nu) as [Nc Nd]. constructor; auto.
  - change (sent (acts ++ [H3Send id b fin]) (my_control (c_server c)) = my_hello ++ match c_cut c with Some n => put_frame 7 (vint62 n) | None => [] end). rewrite sent_else by congruence. exact G.
  - intros j Jc Jd. change (lane_of (m_lanes (c_out (with_out c m'))) j) with (lane_of (m_lanes m') j). rewrite Lk. destruct (Nat.eqb_spec j id) as [->|N].
    + rewrite sent_app, (H _ Nc Nd), Se. cbn [sent sent1 flat_map]. now rewrite Nat.eqb_refl, app_nil_r.
    + rewrite sent_else by exact N. now apply H.
  - intros j. rewrite shut_app, I. unfold over3, replied. change (c_out (with_out c m')) with m'. change (c_gone (with_out c m')) with (c_gone c). rewrite Lk. cbn [shut existsb shut1]. rewrite orb_false_r.
    destruct (Nat.eqb_spec j id) as [->|N].
    + unfold over3, replied in O. rewrite O. rewrite Nat.eqb_refl, Fi. apply orb_false_iff in O as [-> _]. now destruct fin.
    + rewrite (proj2 (Nat.eqb_neq id j)) by congruence. destruct fin; now rewrite orb_false_r.
  - apply orderly_snoc; [exact J|]. intros j U. cbn [uses] in U. apply Nat.eqb_eq in U. subst j. now rewrite I.
Qed.
Lemma base_drop es acts c id code : base es acts c -> over3 c id = false -> base es (acts ++ [H3Drop id code]) (with_gone c id).
Proof.
  intros [A B C D E F G H I J] O. constructor; auto.
  - rewrite sent_none by reflexivity. exact G.
  - intros j Jc Jd. rewrite sent_none by reflexivity. now apply H.
  - intros j. rewrite shut_app, I. unfold over3. change (c_gone (with_gone c id)) with (id :: c_gone c). cbn [shut existsb shut1]. rewrite orb_false_r, (Nat.eqb_sym id j).
    change (replied (with_gone c id) j) with (replied c j). now destruct (j =? id), (existsb _ _), (replied c j).
  - apply orderly_snoc; [exact J|]. intros j U. cbn [uses] in U. apply Nat.eqb_eq in U. subst j. now rewrite I.
Qed.
Lemma base_act es acts c a : base es acts c -> (forall id, sent1 id a = [] /\ shut1 id a = false /\ uses id a = false) -> base es (acts ++ [a]) c.
Proof.
  intros [A B C D E F G H I J] O. assert (S : forall id, sent [a] id = []) by (intros id; cbn; destruct (O id) as (-> & _); reflexivity). constructor; auto.
  - rewrite sent_none by apply S. exact G.
  - intros j Jc Jd. rewrite sent_none by apply S. now apply H.
  - intros j. rewrite shut_app, I. cbn. destruct (O j) as (_ & -> & _). now rewrite !orb_false_r.
  - apply orderly_idle; [exact J|]. intros j. apply O.
Qed.
Lemma base_quit es acts c id code : base es acts c -> base es (acts ++ [H3Quit id code]) c.
Proof. intros B. apply base_act; [exact B|]. intros j. repeat split. Qed.
Lemma base_got es acts c x : base es acts c -> base es acts (with_got c x).
Proof. intros [A B C D E F G H I J]. constructor; auto. Qed.
Lemma base_cease es acts c id l : base es acts c -> lane_of (m_lanes (c_in c)) id = Some l -> l_quit l = false -> base es acts (with_in c (cease (c_in c) id)).
Proof.
  intros K L Q. destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & _). destruct K as [A B C D E F G H I J]. constructor; auto.
  - apply cease_held; auto; [apply lane_in in L as [L <-]; now apply in_map|]. intros x Ix Ex. pose proof (he_apart _ _ _ _ _ _ B) as Ap.
    apply lane_in in L as [L _]. assert (x = l) as ->; [|exact Q]. clear -Ap Ix L Ex Il. rewrite <- Il in Ex. revert Ap Ix L Ex. generalize (m_lanes (c_in c)). induction l0 as [|y l0 IH]; [intros _ []|].
    cbn [map]. intros N [->|X] [->|Y] E; auto; inversion N as [|? ? N1 N2]; subst; [destruct N1; rewrite E; now apply in_map|destruct N1; rewrite <- E; now apply in_map|auto].
  - intros j x. change (m_lanes (c_in (with_in c (cease (c_in c) id)))) with (change (m_lanes (c_in c)) id left). rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec j id) as [->|N]; [|apply E].
    rewrite L. intros [= <-]. destruct (E _ _ L) as (z & Z & _). exists z. split; [exact Z|discriminate].
  - intros j Nj. change (m_lanes (c_in (with_in c (cease (c_in c) id)))) with (change (m_lanes (c_in c)) id left). rewrite change_lookup by reflexivity. intros X. apply F; [exact Nj|]. destruct (j =? id); [|exact X]. now destruct (lane_of _ j).
Qed.
Lemma base_enroll es acts c id dir : base es acts c -> identifiers AtClient Bidi id -> lane_of (m_lanes (c_in c)) id = None -> base es acts (with_in c (enroll (c_in c) id dir)).
Proof.
  intros [A B C D E F G H I J] Nu L. constructor; auto.
  - apply enroll_held; auto. now apply lane_out.
  - intros j x. change (m_lanes (c_in (with_in c (enroll (c_in c) id dir)))) with (m_lanes (c_in c) ++ [new_lane id dir]). rewrite lane_app. destruct (lane_of _ j) eqn:X; [intros [= <-]; auto|].
    unfold lane_of. cbn [find new_lane l_id]. destruct (Nat.eqb_spec id j) as [<-|]; [|discriminate]. intros [= <-]. exists []. rewrite (F _ Nu L). auto.
  - intros j Nj. change (m_lanes (c_in (with_in c (enroll (c_in c) id dir)))) with (m_lanes (c_in c) ++ [new_lane id dir]). rewrite lane_app. destruct (lane_of _ j) eqn:X; [discriminate|]. auto.
Qed.
Lemma replied_same c c' j : lane_of (m_lanes (c_out c')) j = lane_of (m_lanes (c_out c)) j -> replied c' j = replied c j.
Proof. unfold replied. now intros ->. Qed.
Lemma serving_moves c c' id l' : serving c -> c_jobs c' = c_jobs c -> c_got c' = c_got c -> c_name c' = c_name c -> c_cut c' = c_cut c ->
  (forall j, lane_of (m_lanes (c_in c')) j = if j =? id then Some l' else lane_of (m_lanes (c_in c)) j) ->
  (forall j, j <> id -> lane_of (m_lanes (c_out c')) j = lane_of (m_lanes (c_out c)) j) ->
  (forall j, j <> id -> (In j (c_gone c') <-> In j (c_gone c))) ->
  l_dir l' = Request -> (l_quit l' = true -> over3 c' id = true) ->
  (forall o, lane_of (m_lanes (c_out c')) id = Some o -> exists h, head_of l' = Some h /\ answered (c_name c) l' h o) ->
  (In id (c_gone c') -> replied c' id = false /\ frozen l' = true) ->
  (forall n, c_cut c = Some n -> n <= id -> In id (c_gone c') /\ l_quit l' = true) -> serving c'.
Proof.
  intros [[J G] L S Go Cu] Ej Eg En Ec Li Lo Lg Di Qu An Gn Ct. constructor.
  - split; congruence.
  - intros j l. rewrite Li. destruct (Nat.eqb_spec j id) as [->|N]; [intros [= <-]; auto|]. intros H. destruct (L _ _ H) as [L1 L2]. split; [exact L1|]. intros Q. specialize (L2 Q).
    apply over_in in L2. apply over_in. rewrite (Lg _ N), (replied_same c c' j (Lo _ N)). exact L2.
  - intros j o. rewrite En, Li. destruct (Nat.eqb_spec j id) as [->|N].
    + intros H. destruct (An _ H) as (h & H1 & H2). exists l',h. auto.
    + rewrite (Lo _ N). apply S.
  - intros j I. destruct (Nat.eq_dec j id) as [->|N].
    + destruct (Gn I) as [H1 H2]. split; [exact H1|]. exists l'. rewrite Li, Nat.eqb_refl. auto.
    + rewrite (Lg _ N) in I. destruct (Go _ I) as (H1 & H2). rewrite (replied_same c c' j (Lo _ N)), Li, (proj2 (Nat.eqb_neq _ _) N). auto.
  - intros n. rewrite Ec. intros C. destruct (Cu _ C) as (C1 & C2 & C3). split; [exact C1|]. split; [exact C2|]. intros j l Lj. rewrite Li.
    destruct (Nat.eqb_spec j id) as [->|N]; [intros [= <-]; eauto|]. rewrite (Lg _ N). now apply C3.
Qed.
Definition core es acts n c := base es acts c /\ side es n c.
Lemma ready_reply c id l h : serving c -> lane_of (m_lanes (c_in c)) id = Some l -> head_of l = Some h -> replied c id = false -> identifiers AtClient Bidi id ->
  exists i, (i = [] \/ i = [RefH2App.go_ahead] /\ well_begun h = true /\ Server.expects_continue (as3 [] h []) = true) /\ ready c id (Reply (method3 h)) i.
Proof.
  intros Se L H R Nu. unfold ready. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|exists []; split; [now left|auto]].
  destruct (se_said _ Se _ _ O) as (l0 & h0 & L0 & H0 & [(i & I & A)]). assert (l0 = l) as -> by congruence. assert (h0 = h) as -> by congruence.
  unfold replied in R. rewrite O in R. rewrite R in A. exists i. tauto.
Qed.
Lemma due_here c' l id : l_id l = id -> lane_of (m_lanes (c_in c')) id = Some l -> ((l_quit l || over3 c' id) = true) -> forall x, lane_of (m_lanes (c_in c')) id = Some x -> due c' x = Nothing.
Proof. intros I L O x X. assert (x = l) as -> by congruence. unfold due. now rewrite I, O. Qed.
Lemma quiet_send server id b fin a : id <> my_decoder server -> quiet server a -> quiet server (H3Send id b fin :: a).
Proof. unfold quiet, sent. intros N Q. cbn [flat_map sent1]. now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
Theorem serve3_right es acts n c id : core es acts n c -> c_server c = true -> stillness c ->
  exists c' a, serve3 c id = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ aside id c c' /\
    forall l, lane_of (m_lanes (c_in c')) id = Some l -> due c' l = Nothing.
Proof.
  intros [K Se] Sv St. unfold side in Se. rewrite Sv in Se. unfold serve3. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L.
  2: { exists c,[]. rewrite app_nil_r. split; [reflexivity|]. split; [split; [exact K|unfold side; now rewrite Sv]|]. split; [apply kin_refl|]. split; [exact St|]. split; [reflexivity|]. split; [apply aside_refl|]. intros l X. congruence. }
  destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & Ok). pose proof (control_apart (c_server c) id Nu) as [Nc Nd].
  destruct (se_lanes _ Se _ _ L) as [Dl Ql]. pose proof (lo_scan _ _ _ Ok) as Sc.
  assert (Same : forall j, lane_of (m_lanes (c_in c)) j = if j =? id then Some l else lane_of (m_lanes (c_in c)) j) by (intros j; destruct (Nat.eqb_spec j id) as [->|]; auto).
  assert (Cut : over3 c id = false -> forall k (P : Prop), c_cut c = Some k -> k <= id -> P).
  { intros O k P E Le. destruct (se_cut _ Se _ E) as (_ & _ & X). destruct (X _ _ Le L) as [X1 _]. assert (over3 c id = true) by (apply over_in; now left). congruence. }
  destruct (due c l) as [|m|h b stop|code] eqn:Du.
  - exists c,[]. rewrite app_nil_r. split; [reflexivity|]. split; [split; [exact K|unfold side; now rewrite Sv]|]. split; [apply kin_refl|]. split; [exact St|]. split; [reflexivity|]. split; [apply aside_refl|]. intros x X. congruence.
  - (* the go-ahead *)
    pose proof Du as Du'. unfold due in Du'. destruct (_ || _) eqn:Q in Du'; [discriminate|]. apply orb_false_iff in Q as [Q O]. rewrite Il in O. destruct (head_of l) as [h|] eqn:H; [|destruct (whole l); discriminate].
    destruct (RefH2App.is_connect h && tunnel_ok h) eqn:Co; [discriminate|]. destruct (whole l) eqn:W; [destruct (request_ok _ _ && _); discriminate|]. destruct (well_begun h && _ && _) eqn:E in Du'; [|discriminate]. injection Du' as <-.
    rewrite !andb_true_iff, negb_true_iff in E. destruct E as [[E1 E2] E3]. rewrite Il in E3. unfold noted3 in E3. destruct (lane_of (m_lanes (c_out c)) id) as [|] eqn:Lo; [discriminate|].
    destruct (say_notice c (my_streams (c_server c)) id (Reply (method3 h)) [] RefH2App.go_ahead (co_out _ _ _ K) (co_calm _ _ _ K)) as (m' & o' & S1 & S2 & S3 & S4 & S5).
    { unfold ready. now rewrite Lo. } { vm_compute. reflexivity. } { vm_compute. reflexivity. }
    rewrite S1. eexists _,_. split; [reflexivity|]. cbn [app] in S4.
    assert (Lk : lane_of (m_lanes (c_out (with_out c m'))) id = Some o') by (change (c_out (with_out c m')) with m'; now rewrite S5, Nat.eqb_refl).
    split; [split|].
    + eapply base_say; eauto; [rewrite Lo, (op_seen _ _ _ S4); unfold put_notes; cbn [flat_map]; now rewrite app_nil_r|exact (op_fin _ _ _ S4)].
    + unfold side. change (c_server (with_out c m')) with (c_server c). rewrite Sv. apply serving_moves with (c := c) (id := id) (l' := l); auto.
      * intros j N. change (c_out (with_out c m')) with m'. now rewrite S5, (proj2 (Nat.eqb_neq _ _) N).
      * reflexivity.
      * congruence.
      * intros o X. assert (o = o') as -> by congruence. exists h. split; [exact H|]. constructor. exists [RefH2App.go_ahead]. split; [right; auto|]. rewrite (op_fin _ _ _ S4). split; [discriminate|exact S4].
      * intros I. assert (over3 c id = true) by (apply over_in; now left). congruence.
      * intros k X Y. exact (Cut O _ _ X Y).
    + split; [constructor; [repeat split|exists []; now rewrite app_nil_r|reflexivity]|]. split; [exact St|]. split; [now apply quiet_send|].
      split; [split; [reflexivity|]; intros j N; split; [reflexivity|]; split; [change (c_out (with_out c m')) with m'; now rewrite S5, (proj2 (Nat.eqb_neq _ _) N)|split; reflexivity]|].
      intros x X. assert (x = l) as -> by (change (lane_of (m_lanes (c_in c)) id = Some x) in X; congruence).
      unfold due. destruct (_ || _); [reflexivity|]. rewrite H, Co, W, E1, E2, Il. unfold noted3. now rewrite Lk.
  - (* the answer *)
    destruct (due_answer _ _ _ _ _ Dl Sc Du) as (Q & O & H & M & Cs). rewrite Il in O.
    assert (R : replied c id = false) by (unfold over3 in O; now apply orb_false_iff in O).
    destruct (ready_reply _ _ _ _ Se L H R Nu) as (i & I & Rd). destruct (decided3 (c_name c) h b _ M) as [Fi _]. set (r := decide3 (c_name c) h b) in *.
    destruct (say_message c (my_streams (c_server c)) id (Reply (method3 h)) i (RefH2App.section_of r) (rsp_body r) (co_out _ _ _ K) (co_calm _ _ _ K) Rd) as (m' & o' & S1 & S2 & S3 & S4 & S5).
    { exact (answer_fits _ _ _ _ M). } { exact (final_next _ _ _ (f3_status _ _ Fi)). }
    rewrite S1. cbn [and_then].
    assert (Lk : lane_of (m_lanes m') id = Some o') by (now rewrite S5, Nat.eqb_refl).
    assert (B1 : base es (acts ++ [H3Send id (put_message (RefH2App.section_of r) (rsp_body r)) true]) (with_out c m')).
    { eapply base_say; eauto; [|exact (cl_fin _ _ _ _ _ S4)]. rewrite (cl_seen _ _ _ _ _ S4). unfold ready in Rd. destruct (lane_of (m_lanes (c_out c)) id) as [o|]; [now rewrite (op_seen _ _ _ Rd)|destruct Rd as [-> _]; reflexivity]. }
    assert (Ov : forall c2, m_lanes (c_out c2) = m_lanes m' -> over3 c2 id = true) by (intros c2 X; apply over_in; right; unfold replied; rewrite X, Lk; exact (cl_fin _ _ _ _ _ S4)).
    assert (Ng : ~ In id (c_gone c)) by (intros X; assert (over3 c id = true) by (apply over_in; now left); congruence).
    assert (An : forall l', frozen l' = true -> (whole l = true -> l' = l) -> answered (c_name c) l' h o').
    { intros l' Fz Wl. constructor. exists i. split; [exact I|]. rewrite (cl_fin _ _ _ _ _ S4). exists b. split; [exact Fz|]. split; [exact M|]. split; [|exact S4].
      destruct Cs as [(C1 & Ct & C2 & _)|(C1 & C2 & C3 & C4 & C5 & _)]; [left; auto|right]. rewrite (Wl C2). auto. }
    assert (Out : forall j, j <> id -> lane_of (m_lanes m') j = lane_of (m_lanes (c_out c)) j) by (intros j N; now rewrite S5, (proj2 (Nat.eqb_neq _ _) N)).
    destruct (match stop with Some _ => true | None => false end) eqn:Sp.
    + destruct stop as [code|]; [|discriminate]. eexists _,_. split; [reflexivity|]. assert (W : whole l = false) by (destruct Cs as [(_ & _ & C)|(_ & _ & _ & _ & _ & C)]; [now destruct (whole l)|discriminate]).
      set (c2 := with_in (with_out c m') (cease (c_in (with_out c m')) id)).
      assert (Li : forall j, lane_of (m_lanes (c_in c2)) j = if j =? id then Some (RefH3Mind.left l) else lane_of (m_lanes (c_in c)) j).
      { intros j. change (m_lanes (c_in c2)) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec j id) as [->|]; [now rewrite L|reflexivity]. }
      split; [split|].
      * rewrite app_assoc. apply base_quit. apply (base_cease _ _ _ _ l B1 L Q).
      * unfold side. change (c_server c2) with (c_server c). rewrite Sv. apply serving_moves with (c := c) (id := id) (l' := RefH3Mind.left l); auto.
        -- reflexivity.
        -- intros o X. change (lane_of (m_lanes m') id = Some o) in X. assert (o = o') as -> by congruence. exists h. split; [exact H|]. apply An; [reflexivity|congruence].
        -- contradiction.
        -- intros k X Y. exact (Cut O _ _ X Y).
      * split; [constructor; [repeat split|exists [(Local,Abandon id (Some (Cancel id)))]; reflexivity|reflexivity]|]. split; [exact (still_ceased c id _ eq_refl St)|].
        split; [now apply quiet_send|].
        split; [split; [exact (change_ids (m_lanes (c_in c)) id RefH3Mind.left ltac:(reflexivity))|]; intros j N; split; [now rewrite Li, (proj2 (Nat.eqb_neq _ _) N)|]; split; [exact (Out _ N)|split; reflexivity]|].
        apply due_here with (l := RefH3Mind.left l); [exact Il|now rewrite Li, Nat.eqb_refl|reflexivity].
    + destruct stop as [code|]; [discriminate|]. eexists _,_. split; [reflexivity|]. cbn [app]. assert (W : whole l = true) by (destruct Cs as [(_ & _ & C)|(_ & C & _)]; [now destruct (whole l)|exact C]).
      split; [split; [exact B1|]|].
      * unfold side. change (c_server (with_out c m')) with (c_server c). rewrite Sv. apply serving_moves with (c := c) (id := id) (l' := l); auto.
        -- reflexivity.
        -- intros o X. change (lane_of (m_lanes m') id = Some o) in X. assert (o = o') as -> by congruence. exists h. split; [exact H|]. apply An; [unfold frozen; rewrite W; apply orb_true_r|auto].
        -- contradiction.
        -- intros k X Y. exact (Cut O _ _ X Y).
      * split; [constructor; [repeat split|exists []; now rewrite app_nil_r|reflexivity]|]. split; [exact St|]. split; [now apply quiet_send|].
        split; [split; [reflexivity|]; intros j N; split; [reflexivity|]; split; [exact (Out _ N)|split; reflexivity]|].
        apply due_here with (l := l); [exact Il|exact L|]. rewrite Ov by reflexivity. apply orb_true_r.
  - (* given up *)
    assert (Q : l_quit l = false /\ over3 c id = false /\ whole l = true).
    { unfold due in Du. destruct (_ || _) eqn:Q; [discriminate|]. apply orb_false_iff in Q as [Q O]. rewrite Il in O. split; [exact Q|]. split; [exact O|].
      destruct (whole l); [reflexivity|]. destruct (head_of l) as [h|]; [|discriminate]. destruct (RefH2App.is_connect h && _); [discriminate|]. destruct (_ && _); discriminate. }
    destruct Q as (Q & O & W). eexists _,_. split; [reflexivity|]. assert (R : replied c id = false) by (unfold over3 in O; now apply orb_false_iff in O).
    split; [split; [now apply base_drop|]|].
    + unfold side. change (c_server (with_gone c id)) with (c_server c). rewrite Sv. apply serving_moves with (c := c) (id := id) (l' := l); auto.
      * intros j N. cbn [with_gone c_gone In]. split; [intros [X|X]; [congruence|exact X]|now right].
      * congruence.
      * intros o X. destruct (se_said _ Se _ _ X) as (l0 & h0 & L0 & H0 & A). assert (l0 = l) as -> by congruence. eauto.
      * intros _. split; [exact R|]. unfold frozen. rewrite W. apply orb_true_r.
      * intros k X Y. exact (Cut O _ _ X Y).
    + split; [constructor; [repeat split|exists []; now rewrite app_nil_r|reflexivity]|]. split; [exact St|]. split; [reflexivity|].
      split; [split; [reflexivity|]; intros j N; split; [reflexivity|]; split; [reflexivity|]; split; [|reflexivity]; cbn [with_gone c_gone existsb]; now rewrite (proj2 (Nat.eqb_neq _ _) N)|].
      apply due_here with (l := l); [exact Il|exact L|]. unfold over3. cbn [with_gone c_gone existsb]. rewrite Nat.eqb_refl. apply orb_true_r.
Qed.

(** ** What a client makes of a response *)
Lemma got_in c id : got c id = true <-> In id (map fst (c_got c)).
Proof.
  unfold got. rewrite existsb_exists, in_map_iff. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. eauto.
  - intros (x & E & I). exists x. split; [exact I|now apply Nat.eqb_eq].
Qed.
Lemma got_more c x j : got (with_got c x) j = got c j || (fst x =? j).
Proof. unfold got. parts. rewrite existsb_app. cbn [existsb]. now rewrite orb_false_r. Qed.
Lemma asking_got es n c c' id l l' x : asking es n c -> c_gone c' = c_gone c -> c_cut c' = c_cut c -> c_jobs c' = c_jobs c -> c_name c' = c_name c -> c_out c' = c_out c -> c_door c' = c_door c ->
  c_got c' = c_got c ++ [(id,x)] -> got c id = false -> lane_of (m_lanes (c_in c)) id = Some l ->
  (forall j, lane_of (m_lanes (c_in c')) j = if j =? id then Some l' else lane_of (m_lanes (c_in c)) j) ->
  l_dir l' = l_dir l -> outcome_right es c l' x -> asking es n c'.
Proof.
  intros [P J O G N Q] Eg Ec Ej En Eo Ed Et Ng L Li Di Or.
  assert (Pc : forall l0 y, outcome_right es c l0 y -> outcome_right es c' l0 y) by (intros l0 y; unfold outcome_right, peer_cut; now rewrite Ed).
  constructor.
  - now rewrite Eg, Ec.
  - intros k j K. rewrite Ej, En, Eo, Li. intros X. destruct (J _ _ K X) as (l0 & o & L0 & D0 & O0 & C0). destruct (Nat.eqb_spec (stream_of k) id) as [E|]; [|eauto 6].
    exists l',o. split; [reflexivity|]. split; [|auto]. rewrite E in L0. rewrite Di. congruence.
  - intros j l0. rewrite Ej, Eo, Li. intros [X|X]; [|eauto]. destruct (Nat.eqb_spec j id) as [->|]; eauto.
  - intros j y. rewrite Et, Li. intros I. apply in_app_or in I as [I|[I|[]]].
    + destruct (G _ _ I) as (l0 & L0 & R0). destruct (Nat.eqb_spec j id) as [->|]; [|eauto]. assert (got c id = true) by (apply got_in; exact (in_map fst _ _ I)). congruence.
    + injection I as <- <-. exists l'. rewrite Nat.eqb_refl. auto.
  - rewrite Et, map_app. apply NoDup_app; [exact N|repeat constructor; intros []|]. intros y Y [<-|[]]. apply got_in in Y. cbn in Y. congruence.
  - intros j l0. rewrite Li. unfold got. rewrite Et, existsb_app. cbn [existsb fst]. destruct (Nat.eqb_spec j id) as [->|D]; [rewrite Nat.eqb_refl; intros _ _; apply orb_true_r|].
    intros X Y. fold (got c j). now rewrite (Q _ _ X Y).
Qed.
Lemma asking_dir es n c id l : asking es n c -> lane_of (m_lanes (c_in c)) id = Some l -> exists k j, k < n /\ id = stream_of k /\ nth_error (c_jobs c) k = Some j /\ l_dir l = Reply (job_method j).
Proof.
  intros A L. destruct (as_only _ _ _ A _ _ (or_introl L)) as (k & K & K' & ->). destruct (nth_error (c_jobs c) k) as [j|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (as_jobs _ _ _ A _ _ K N) as (l0 & o & L0 & D & _). exists k,j. split; [exact K|]. split; [reflexivity|]. split; [exact N|]. congruence.
Qed.
(** Nothing is left to be done for a stream. *)
Definition content1 c id := forall l, lane_of (m_lanes (c_in c)) id = Some l ->
  if c_server c then due c l = Nothing else got c id = true \/ whole l = false /\ forall k, peer_cut c = Some k -> id < k.
Theorem collect3_right es acts n c id : core es acts n c -> c_server c = false -> stillness c ->
  exists c' a, collect3 c id = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ aside id c c' /\ content1 c' id.
Proof.
  intros [K Se] Sv St. pose proof Se as Se'. unfold side in Se'. rewrite Sv in Se'. unfold collect3, content1.
  assert (Stay : (forall l, lane_of (m_lanes (c_in c)) id = Some l -> got c id = true \/ whole l = false /\ forall k, peer_cut c = Some k -> id < k) ->
    exists c' a, Goes c [] = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ aside id c c' /\
      forall l, lane_of (m_lanes (c_in c')) id = Some l -> if c_server c' then due c' l = Nothing else got c' id = true \/ whole l = false /\ forall k, peer_cut c' = Some k -> id < k).
  { intros X. exists c,[]. rewrite app_nil_r. split; [reflexivity|]. split; [split; assumption|]. split; [apply kin_refl|]. split; [exact St|]. split; [reflexivity|]. split; [apply aside_refl|]. now rewrite Sv. }
  destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|apply Stay; intros l X; congruence].
  destruct (got c id) eqn:G; [apply Stay; auto|]. destruct (asking_dir _ _ _ _ _ Se' L) as (kj & j & Kj & Ej & Nj & Dj). destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & Ok).
  assert (Same : forall j, lane_of (m_lanes (c_in c)) j = if j =? id then Some l else lane_of (m_lanes (c_in c)) j) by (intros i; destruct (Nat.eqb_spec i id) as [->|]; auto).
  assert (Asd : forall c' x, map l_id (m_lanes (c_in c')) = map l_id (m_lanes (c_in c)) -> (forall j, j <> id -> lane_of (m_lanes (c_in c')) j = lane_of (m_lanes (c_in c)) j) -> c_out c' = c_out c -> c_gone c' = c_gone c -> c_got c' = c_got c ++ [(id,x)] -> aside id c c').
  { intros c' x A1 A2 A3 A4 A5. split; [exact A1|]. intros i N. rewrite A3, A4. split; [auto|]. split; [reflexivity|]. split; [reflexivity|]. unfold got. rewrite A5, existsb_app. cbn [existsb fst]. rewrite (proj2 (Nat.eqb_neq id i)) by congruence. now rewrite !orb_false_r. }
  destruct (whole l) eqn:W.
  - rewrite Dj. set (x := outcome_of (job_method j) l). exists (with_got c (id,x)),[]. rewrite app_nil_r. split; [reflexivity|]. split; [split; [now apply base_got|]|].
    + unfold side. change (c_server (with_got c (id,x))) with (c_server c). rewrite Sv. eapply asking_got with (c := c) (id := id) (l := l) (l' := l) (x := x); eauto.
      assert (R : whole l = true /\ exists m, l_dir l = Reply m /\ x = outcome_of m l) by eauto. unfold outcome_right. unfold x, outcome_of in *. destruct (reply_ok _ _); [|exact R]. destruct (head_of l) as [h|]; [|exact R]. destruct (replies h); exact R.
    + split; [constructor; [repeat split|exists []; now rewrite app_nil_r|reflexivity]|]. split; [exact St|]. split; [reflexivity|]. split; [eapply Asd; reflexivity|].
      intros y _. change (c_server (with_got c (id,x))) with (c_server c). rewrite Sv. left. rewrite got_more. cbn [fst]. rewrite Nat.eqb_refl. apply orb_true_r.
  - destruct (peer_cut c) as [m|] eqn:Pc; [|apply Stay; intros y Y; right; split; [congruence|discriminate]]. destruct (m <=? id) eqn:Le.
    2: { apply Nat.leb_gt in Le. apply Stay. intros y Y. right. split; [congruence|]. intros k [= <-]. exact Le. }
    apply Nat.leb_le in Le. assert (Q : l_quit l = false) by (destruct (l_quit l) eqn:Q; [rewrite (as_quit _ _ _ Se' _ _ L Q) in G; discriminate|reflexivity]).
    set (c2 := with_in (with_got c (id,Unprocessed3)) (cease (c_in (with_got c (id,Unprocessed3))) id)).
    assert (Li : forall j, lane_of (m_lanes (c_in c2)) j = if j =? id then Some (RefH3Mind.left l) else lane_of (m_lanes (c_in c)) j).
    { intros i. change (m_lanes (c_in c2)) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec i id) as [->|]; [now rewrite L|reflexivity]. }
    exists c2,[H3Quit id cancelled_code]. split; [reflexivity|]. split; [split|].
    + apply base_quit. exact (base_cease _ _ (with_got c (id,Unprocessed3)) id l (base_got _ _ _ _ K) L Q).
    + unfold side. change (c_server c2) with (c_server c). rewrite Sv. eapply asking_got with (c := c) (id := id) (l := l) (l' := RefH3Mind.left l) (x := Unprocessed3); eauto; try reflexivity.
      split; [reflexivity|]. exists m. split; [exact Pc|]. change (m <= l_id l). now rewrite Il.
    + split; [constructor; [repeat split|exists [(Local,Abandon id (Some (Cancel id)))]; reflexivity|reflexivity]|]. split; [exact (still_ceased c id _ eq_refl St)|].
      split; [reflexivity|]. split; [eapply Asd; try reflexivity; [exact (change_ids (m_lanes (c_in c)) id RefH3Mind.left ltac:(reflexivity))|intros i N; now rewrite Li, (proj2 (Nat.eqb_neq _ _) N)]|].
      intros y _. change (c_server c2) with (c_server c). rewrite Sv. left. change (got c2 id) with (got (with_got c (id,Unprocessed3)) id). rewrite got_more. cbn [fst]. rewrite Nat.eqb_refl. apply orb_true_r.
Qed.

(** ** All streams *)
Lemma content_aside c c' id j : (forall j, j <> id ->
    lane_of (m_lanes (c_in c')) j = lane_of (m_lanes (c_in c)) j /\ lane_of (m_lanes (c_out c')) j = lane_of (m_lanes (c_out c)) j /\
    existsb (Nat.eqb j) (c_gone c') = existsb (Nat.eqb j) (c_gone c) /\ got c' j = got c j) -> c_server c' = c_server c -> peer_cut c' = peer_cut c -> j <> id -> content1 c j -> content1 c' j.
Proof.
  intros A K1 K4 N C l L. destruct (A _ N) as (A1 & A2 & A3 & A4). rewrite A1 in L. specialize (C _ L). pose proof (proj2 (lane_in _ _ _ L)) as Il. rewrite K1, A4, K4.
  destruct (c_server c); [|exact C]. assert (O : over3 c' j = over3 c j) by (unfold over3, replied; now rewrite A2, A3). assert (T : noted3 c' j = noted3 c j) by (unfold noted3; now rewrite A2).
  unfold due in *. rewrite Il in *. now rewrite O, T.
Qed.
Theorem each_right es n server k : (forall acts c id, core es acts n c -> c_server c = server -> stillness c ->
    exists c' a, k c id = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ aside id c c' /\ content1 c' id) ->
  forall ids acts c, NoDup ids -> core es acts n c -> c_server c = server -> stillness c ->
  exists c' a, each k ids c = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ map l_id (m_lanes (c_in c')) = map l_id (m_lanes (c_in c)) /\
    (forall id, In id ids -> content1 c' id) /\ forall id, ~ In id ids -> content1 c id -> content1 c' id.
Proof.
  intros H. induction ids as [|id ids IH]; intros acts c N K Sv St; cbn [each].
  - exists c,[]. rewrite app_nil_r. split; [reflexivity|]. split; [exact K|]. split; [apply kin_refl|]. split; [exact St|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros ? []|auto].
  - inversion N as [|? ? N1 N2]; subst. destruct (H _ _ id K eq_refl St) as (c1 & a1 & -> & K1 & Ki1 & St1 & Q1 & A1 & C1). cbn [and_then].
    assert (Sv1 : c_server c1 = c_server c) by apply Ki1.
    destruct (IH _ _ N2 K1 Sv1 St1) as (c2 & a2 & -> & K2 & Ki2 & St2 & Q2 & A2 & C2 & C3). exists c2,(a1 ++ a2). split; [reflexivity|]. rewrite app_assoc. split; [exact K2|]. split; [eapply kin_trans; eauto|].
    split; [exact St2|]. split; [unfold quiet in *; rewrite sent_app, Q1; rewrite <- Sv1; exact Q2|]. split; [rewrite A2; apply A1|]. split.
    + intros j [<-|I]; [apply C3; assumption|auto].
    + intros j Nj Cj. apply C3; [intros X; apply Nj; now right|]. apply content_aside with (c := c) (id := id); auto; [apply A1|unfold peer_cut; destruct Ki1 as [(_&_&_&->&_) _ _]; reflexivity|]. intros ->. apply Nj. now left.
Qed.
Theorem all_lanes es n server k acts c : (forall acts c id, core es acts n c -> c_server c = server -> stillness c ->
    exists c' a, k c id = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ aside id c c' /\ content1 c' id) ->
  core es acts n c -> c_server c = server -> stillness c ->
  exists c' a, each k (lane_ids (c_in c)) c = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ forall id, content1 c' id.
Proof.
  intros H K Sv St. destruct (each_right es n server k H (lane_ids (c_in c)) acts c (he_apart _ _ _ _ _ _ (co_in _ _ _ (proj1 K))) K Sv St) as (c' & a & A & B & C & D & E & F & G & _).
  exists c',a. repeat (split; [assumption|]). intros id l L. apply (G id); [|exact L]. unfold lane_ids. rewrite <- F. apply lane_in in L as [L <-]. now apply in_map.
Qed.

(** ** What comes *)
Lemma doored_ext who arr arr' dr : (forall id, identifiers (opposite who) Uni id -> arr' id = arr id) -> doored who arr dr -> doored who arr' dr.
Proof.
  intros E [A B C D F]. constructor; auto.
  - intros id K I. rewrite (E _ I). auto.
  - intros id k I. rewrite (E _ (B _ _ I)). auto.
Qed.
Lemma heard_snoc es e id : heard (es ++ [e]) id = heard es id ++ heard1 id e.
Proof. rewrite heard_app. unfold heard at 2. cbn [flat_map]. now rewrite app_nil_r. Qed.
Lemma uni_request who id : identifiers who Uni id -> identifiers AtClient Bidi id -> False.
Proof. intros [_ A] [_ B]. rewrite A in B. destruct who; discriminate. Qed.
Lemma base_silent es e acts c : (forall id, heard1 id e = []) -> base es acts c -> base (es ++ [e]) acts c.
Proof.
  intros S [A B C D E F G H I J]. assert (X : forall id, heard (es ++ [e]) id = heard es id) by (intros id; now rewrite heard_snoc, S, app_nil_r). constructor; auto.
  - apply doored_ext with (heard es); auto.
  - intros id l L. rewrite X. auto.
  - intros id N L. rewrite X. auto.
Qed.
Lemma asking_more es e n c : asking es n c -> asking (es ++ [e]) n c.
Proof.
  intros [P J O G N Q]. constructor; auto. intros id x I. destruct (G _ _ I) as (l & L & R). exists l. split; [exact L|]. destruct x; auto; destruct R as [R1 R2]; (split; [exact R1|]); apply in_or_app; now left.
Qed.
Lemma side_more es e n c : side es n c -> side (es ++ [e]) n c.
Proof. unfold side. destruct (c_server c); [auto|apply asking_more]. Qed.
Lemma core_silent es e acts n c : (forall id, heard1 id e = []) -> core es acts n c -> core (es ++ [e]) acts n c.
Proof. intros S [A B]. split; [now apply base_silent|now apply side_more]. Qed.
Lemma heard1_else id d : r3_sid d <> id -> heard1 id (H3Came d) = [].
Proof. intros N. cbn [heard1]. now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
Lemma heard1_here d : heard1 (r3_sid d) (H3Came d) = r3_data d.
Proof. cbn [heard1]. now rewrite Nat.eqb_refl. Qed.
(** Octets on a stream that is no longer read. *)
Lemma base_deaf es acts c d l : base es acts c -> lane_of (m_lanes (c_in c)) (r3_sid d) = Some l -> l_quit l = true -> base (es ++ [H3Came d]) acts c.
Proof.
  intros K L Q. pose proof (proj1 (in_lane _ _ _ _ _ K L)) as Nu. destruct K as [A B C D E F G H I J]. constructor; auto.
  - apply doored_ext with (heard es); [|exact A]. intros id U. rewrite heard_snoc, heard1_else, app_nil_r; [reflexivity|]. intros <-. exact (uni_request _ _ U Nu).
  - intros id x X. rewrite heard_snoc. destruct (Nat.eq_dec (r3_sid d) id) as [<-|N].
    + assert (x = l) as -> by congruence. destruct (E _ _ L) as (z & Z & _). rewrite Z, <- app_assoc. eexists. split; [reflexivity|congruence].
    + rewrite (heard1_else _ _ N), app_nil_r. auto.
  - intros id Ni X. rewrite heard_snoc, (F _ Ni X). apply heard1_else. intros <-. congruence.
Qed.
Lemma base_pour es acts c d l : base es acts c -> lane_of (m_lanes (c_in c)) (r3_sid d) = Some l -> base (es ++ [H3Came d]) acts (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))).
Proof.
  intros K L. pose proof (proj1 (in_lane _ _ _ _ _ K L)) as Nu. destruct K as [A B C D E F G H I J].
  assert (Lk : forall j, lane_of (m_lanes (c_in (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))))) j = if j =? r3_sid d then option_map (poured (r3_data d) (r3_fin d)) (lane_of (m_lanes (c_in c)) j) else lane_of (m_lanes (c_in c)) j)
    by (intros j; apply (change_lookup (m_lanes (c_in c)) (r3_sid d) (poured (r3_data d) (r3_fin d)) j); intros x; unfold poured; now destruct (_ || _)).
  constructor; auto.
  - apply doored_ext with (heard es); [|exact A]. intros id U. rewrite heard_snoc, heard1_else, app_nil_r; [reflexivity|]. intros <-. exact (uni_request _ _ U Nu).
  - now apply pour_held.
  - intros id x. rewrite Lk, heard_snoc. destruct (Nat.eqb_spec id (r3_sid d)) as [->|N].
    + rewrite L. intros [= <-]. destruct (E _ _ L) as (z & Z & Z0). rewrite Z, heard1_here. unfold poured. destruct (l_fin l || l_quit l) eqn:Q.
      * exists (z ++ r3_data d). rewrite app_assoc. split; [reflexivity|]. intros Q1 Q2. rewrite Q1, Q2 in Q. discriminate.
      * apply orb_false_iff in Q as [Q1 Q2]. rewrite (Z0 Q2 Q1), app_nil_r. exists []. cbn [l_seen]. now rewrite app_nil_r.
    + intros X. rewrite heard1_else, app_nil_r by congruence. auto.
  - intros id Ni. rewrite Lk, heard_snoc. destruct (Nat.eqb_spec id (r3_sid d)) as [->|N]; [rewrite L; discriminate|]. intros X. rewrite (F _ Ni X). apply heard1_else. congruence.
Qed.
(** The lanes of the peer go on, and nothing else of the state changes. *)
Definition onward c c' := forall id, match lane_of (m_lanes (c_in c)) id with
  | Some l => exists l', lane_of (m_lanes (c_in c')) id = Some l' /\ evolves l l' /\ l_quit l' = l_quit l
  | None => lane_of (m_lanes (c_in c')) id = None end.
Definition cut_down c c' := forall k, peer_cut c = Some k -> exists k', peer_cut c' = Some k' /\ k' <= k.
Definition apart_in c c' := c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ c_out c' = c_out c /\ c_gone c' = c_gone c /\ c_got c' = c_got c /\ c_cut c' = c_cut c.
Lemma serving_onward c c' : serving c -> apart_in c c' -> onward c c' -> serving c'.
Proof.
  intros [J L S G C] (E1 & E2 & E3 & E4 & E5 & E6 & E7) O.
  assert (Bk : forall id l', lane_of (m_lanes (c_in c')) id = Some l' -> exists l, lane_of (m_lanes (c_in c)) id = Some l /\ evolves l l' /\ l_quit l' = l_quit l).
  { intros id l' X. specialize (O id). destruct (lane_of (m_lanes (c_in c)) id) as [l|]; [|congruence]. destruct O as (l1 & X1 & X2 & X3). exists l. split; [reflexivity|]. assert (l' = l1) as -> by congruence. auto. }
  assert (Fw : forall id l, lane_of (m_lanes (c_in c)) id = Some l -> exists l', lane_of (m_lanes (c_in c')) id = Some l' /\ evolves l l') by (intros id l X; specialize (O id); rewrite X in O; destruct O as (l1 & X1 & X2 & _); eauto).
  assert (R : forall id, replied c' id = replied c id) by (intros id; unfold replied; now rewrite E4). constructor.
  - now rewrite E3, E6.
  - intros id l' X. destruct (Bk _ _ X) as (l & X1 & X2 & X3). destruct (L _ _ X1) as [L1 L2]. rewrite (ev_dir _ _ X2). split; [exact L1|]. unfold over3. rewrite E5, R, X3. exact L2.
  - intros id o. rewrite E2, E4. intros X. destruct (S _ _ X) as (l & h & X1 & X2 & X3). destruct (Fw _ _ X1) as (l' & Y1 & Y2). exists l',h. split; [exact Y1|]. split; [exact (ev_head _ _ Y2 _ X2)|now apply answered_later with l].
  - intros id. rewrite E5, R. intros X. destruct (G _ X) as (G1 & l & G2 & G3). split; [exact G1|]. destruct (Fw _ _ G2) as (l' & Y1 & Y2). exists l'. split; [exact Y1|]. now rewrite (ev_frozen _ _ Y2 G3).
  - intros n. rewrite E7, E5. intros X. destruct (C _ X) as (C1 & C2 & C3). split; [exact C1|]. split; [exact C2|]. intros id l' Le Y. destruct (Bk _ _ Y) as (l & X1 & X2 & X3). rewrite X3. eauto.
Qed.
Lemma asking_onward es n c c' : asking es n c -> apart_in c c' -> onward c c' -> cut_down c c' -> asking es n c'.
Proof.
  intros [P J O G N Q] (E1 & E2 & E3 & E4 & E5 & E6 & E7) On Cd.
  assert (Bk : forall id l', lane_of (m_lanes (c_in c')) id = Some l' -> exists l, lane_of (m_lanes (c_in c)) id = Some l /\ evolves l l' /\ l_quit l' = l_quit l).
  { intros id l' X. specialize (On id). destruct (lane_of (m_lanes (c_in c)) id) as [l|]; [|congruence]. destruct On as (l1 & X1 & X2 & X3). exists l. split; [reflexivity|]. assert (l' = l1) as -> by congruence. auto. }
  assert (Fw : forall id l, lane_of (m_lanes (c_in c)) id = Some l -> exists l', lane_of (m_lanes (c_in c')) id = Some l' /\ evolves l l') by (intros id l X; specialize (On id); rewrite X in On; destruct On as (l1 & X1 & X2 & _); eauto).
  constructor.
  - now rewrite E5, E7.
  - intros k j K. rewrite E2, E3, E4. intros X. destruct (J _ _ K X) as (l & o & X1 & X2 & X3). destruct (Fw _ _ X1) as (l' & Y1 & Y2). exists l',o. split; [exact Y1|]. split; [now rewrite (ev_dir _ _ Y2)|exact X3].
  - intros id l. rewrite E3, E4. intros [X|X]; [|eauto]. destruct (Bk _ _ X) as (l0 & X1 & _). eauto.
  - intros id x. rewrite E6. intros X. destruct (G _ _ X) as (l & X1 & X2). destruct (Fw _ _ X1) as (l' & Y1 & Y2). exists l'. split; [exact Y1|].
    destruct x; cbn [outcome_right] in *; try contradiction.
    1,4: destruct X2 as [X2 X3]; rewrite (ev_frozen _ _ Y2) by (unfold frozen; rewrite X2; apply orb_true_r); auto.
    1,2,3: destruct X2 as [X2 X3]; rewrite (ev_frozen _ _ Y2) by (unfold frozen; now rewrite X2); split; [exact X2|]; auto.
    destruct X3 as (k & X3 & X4). destruct (Cd _ X3) as (k' & X5 & X6). exists k'. split; [exact X5|lia].
  - now rewrite E6.
  - intros id l' X Y. destruct (Bk _ _ X) as (l & X1 & X2 & X3). unfold got. rewrite E6. apply (Q _ _ X1). congruence.
Qed.
Lemma side_onward es n c c' : side es n c -> apart_in c c' -> onward c c' -> cut_down c c' -> side es n c'.
Proof. intros S A O C. unfold side in *. replace (c_server c') with (c_server c) by (symmetry; apply A). destruct (c_server c); [now apply serving_onward with c|now apply asking_onward with c]. Qed.
Lemma cut_same c c' : c_door c' = c_door c -> cut_down c c'.
Proof. intros E k. unfold peer_cut. rewrite E. eauto. Qed.

(** ** Reading on, and what follows from it *)
Lemma counted_facts m : m_lanes (counted m) = m_lanes m /\ resident_table (m_dec (counted m)) = resident_table (m_dec m) /\ exists ys, m_log (counted m) = m_log m ++ ys.
Proof. unfold counted. destruct (owes_count _); cbn; eauto 6. split; [reflexivity|]. split; [reflexivity|]. exists []. now rewrite app_nil_r. Qed.
Lemma base_life es acts c l : base es acts c -> base es acts (with_life c l). Proof. intros [A B C D E F G H I J]. constructor; auto. Qed.
Lemma side_life es n c l : side es n c -> side es n (with_life c l).
Proof. unfold side. change (c_server (with_life c l)) with (c_server c). destruct (c_server c); intros []; constructor; auto. Qed.
Definition all_got c := forallb (got c) (lane_ids (c_in c)).
(** A client goes on until every request has its outcome. *)
Definition lively c := c_server c = false -> c_life c = if all_got c then Finished3 else Running3.
Lemma finish_right es acts n c : core es acts n c -> c_life c = Running3 -> stillness c -> (forall id, content1 c id) ->
  exists c' a, finish c = Goes c' a /\ core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ (forall id, content1 c' id) /\ (c_life c' = if all_got c' then Finished3 else Running3).
Proof.
  intros [K S] R St Co. unfold finish. fold (all_got c). destruct (all_got c) eqn:G.
  - eexists _,_. split; [reflexivity|]. split; [split; [|now apply side_life]|].
    + change [H3Give (outcomes c); H3Close finished_code] with ([H3Give (outcomes c)] ++ [H3Close finished_code]). rewrite app_assoc. apply base_act; [apply base_act; [now apply base_life|]|]; repeat split.
    + split; [constructor; [repeat split|exists []; now rewrite app_nil_r|reflexivity]|]. split; [exact St|]. split; [reflexivity|]. split; [exact Co|]. change (all_got (with_life c Finished3)) with (all_got c). now rewrite G.
  - exists c,[]. rewrite app_nil_r, G. repeat (split; [auto; try reflexivity; try apply kin_refl; now split|]). exact R.
Qed.
Theorem settle_right es acts n c : core es acts n c -> c_life c = Running3 ->
  match settle c with
  | Stops w => exists id f, w = Flawed id f /\ swept (me c) (c_in c) = inr (id,f)
  | Goes c' a => core es (acts ++ a) n c' /\ kin c c' /\ stillness c' /\ quiet (c_server c) a /\ (forall id, content1 c' id) /\ (if c_server c then c_life c' = Running3 else c_life c' = if all_got c' then Finished3 else Running3) end.
Proof.
  intros [K S] R. unfold settle. destruct (swept _ _) as [m|[id f]] eqn:E; [|eauto].
  set (c1 := with_in c (counted m)). destruct (counted_facts m) as (F1 & F2 & ys & F3). destruct (swept_held _ _ _ _ _ (co_in _ _ _ K) E) as (H1 & H2 & (zs & H3) & _ & H5).
  assert (Ki : kin c c1) by (constructor; [repeat split|exists (zs ++ ys); change (m_log (c_in c1)) with (m_log (counted m)); now rewrite F3, H3, app_assoc|change (c_in c1) with (counted m); congruence]).
  assert (On : onward c c1).
  { intros id. change (c_in c1) with (counted m). rewrite F1. pose proof (swept_lookup _ _ _ E id) as X. destruct (lane_of (m_lanes (c_in c)) id) as [l|]; [|exact X]. destruct X as (l' & X1 & X2 & (_ & _ & _ & X3 & _)). eauto. }
  assert (K1 : core es acts n c1).
  { split; [|apply side_onward with c; [exact S|repeat split|exact On|now apply cut_same]]. destruct K as [A B C D E0 F G H I J]. constructor; auto.
    - now apply counted_held.
    - intros id l' X. change (c_in c1) with (counted m) in X. rewrite F1 in X. pose proof (swept_lookup _ _ _ E id) as Y. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|congruence].
      destruct Y as (l1 & Y1 & _ & (_ & _ & Y2 & Y3 & Y4)). assert (l' = l1) as -> by congruence. rewrite Y2, Y3, Y4. auto.
    - intros id N X. apply F; [exact N|]. specialize (On id). destruct (lane_of (m_lanes (c_in c)) id); [|reflexivity]. destruct On as (l' & Y & _). congruence. }
  assert (S1 : stillness c1).
  { unfold stillness. change (c_in c1) with (counted m). change (me c1) with (me c). rewrite F1. eapply Forall_impl; [|exact H5]. intros l. now apply still_table. }
  change (c_server c1) with (c_server c). destruct (c_server c) eqn:Sv.
  - destruct (all_lanes es n true serve3 acts c1) as (c' & a & A1 & A2 & A3 & A4 & A5 & A6); auto.
    { intros acts0 c0 id X1 X2 X3. destruct (serve3_right _ _ _ _ id X1 X2 X3) as (c' & a & B1 & B2 & B3 & B4 & B5 & B6 & B7). exists c',a. repeat (split; [assumption|]). intros l L. assert (Q : c_server c' = true) by (rewrite <- X2; apply B3). rewrite Q. auto. }
    rewrite A1. split; [exact A2|]. split; [eapply kin_trans; eauto|]. split; [exact A4|]. change (c_server c1) with (c_server c) in A5. rewrite Sv in A5. split; [exact A5|]. split; [exact A6|].
    assert (Lf : forall c0 id c' a, serve3 c0 id = Goes c' a -> c_life c' = c_life c0).
    { clear. intros c0 id c' a. unfold serve3. destruct (lane_of _ _); [|now intros [= <- _]].
      assert (Sy : forall id dir d f c' a, say c0 id dir d f = Goes c' a -> c_life c' = c_life c0) by (intros ? ? ? ? ? ?; unfold say; destruct (swept _ _); [now intros [= <- _]|discriminate]).
      destruct (due c0 l) as [|m|h b s|code]; [now intros [= <- _]|apply Sy| |now intros [= <- _]].
      destruct (say _ _ _ _ _) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. apply Sy in E. destruct s; [unfold leave; intros [= <- _]; exact E|intros [= <- _]; exact E]. }
    assert (Le : forall ids c0 c' a, each serve3 ids c0 = Goes c' a -> c_life c' = c_life c0).
    { induction ids as [|id ids IH]; intros c0 c2 a0; cbn [each]; [now intros [= <- _]|]. destruct (serve3 c0 id) as [c3 a3|] eqn:X; [|discriminate]. cbn [and_then]. destruct (each serve3 ids c3) as [c4 a4|] eqn:Y; [|discriminate]. intros [= <- _]. rewrite (IH _ _ _ Y). exact (Lf _ _ _ _ X). }
    rewrite (Le _ _ _ _ A1). exact R.
  - destruct (all_lanes es n false collect3 acts c1) as (c2 & a & A1 & A2 & A3 & A4 & A5 & A6); auto.
    { intros. now apply collect3_right. }
    rewrite A1. cbn [and_then].
    assert (Lf : forall c0 id c' a, collect3 c0 id = Goes c' a -> c_life c' = c_life c0).
    { clear. intros c0 id c' a. unfold collect3. destruct (lane_of _ _); [|now intros [= <- _]]. destruct (got c0 id); [now intros [= <- _]|]. destruct (whole l); [now intros [= <- _]|]. destruct (peer_cut c0); [|now intros [= <- _]]. destruct (_ <=? _); now intros [= <- _]. }
    assert (Le : forall ids c0 c' a, each collect3 ids c0 = Goes c' a -> c_life c' = c_life c0).
    { induction ids as [|id ids IH]; intros c0 c3 a0; cbn [each]; [now intros [= <- _]|]. destruct (collect3 c0 id) as [c4 a3|] eqn:X; [|discriminate]. cbn [and_then]. destruct (each collect3 ids c4) as [c5 a4|] eqn:Y; [|discriminate]. intros [= <- _]. rewrite (IH _ _ _ Y). exact (Lf _ _ _ _ X). }
    destruct (finish_right _ _ _ _ A2 (eq_trans (Le _ _ _ _ A1) R) A4 A6) as (c3 & a3 & B1 & B2 & B3 & B4 & B5 & B6 & B7). rewrite B1.
    assert (Q2 : c_server c2 = false) by (rewrite <- Sv; apply A3).
    rewrite app_assoc. split; [exact B2|]. split; [eapply kin_trans; [exact Ki|eapply kin_trans; eauto]|]. split; [exact B4|].
    change (c_server c1) with (c_server c) in A5. rewrite Sv in A5. rewrite Q2 in B5. split; [unfold quiet in *; now rewrite sent_app, A5, B5|]. auto.
Qed.

(** ** The QPACK streams *)
(** [x] is read instruction by instruction, from table [t] to [u]; what is
    left, [y], is no whole instruction. *)
Inductive drained t x : table -> bytes -> Prop :=
| DN_here : drained t x t x
| DN_next u y v z : drained t x u y -> HFQpackWire.encoder_input lim u y = Some (v,z) -> drained t x v z.
Lemma drained_more t x u y w : drained t x u y -> drained t (x ++ w) u (y ++ w).
Proof. induction 1 as [|u y v z _ IH E]; [constructor|]. eapply DN_next; [exact IH|]. exact (HFQpackInput.encoder_input_stable _ _ _ _ _ E w). Qed.
Lemma drained_trans t x u y v z : drained t x u y -> drained u y v z -> drained t x v z.
Proof. intros H. induction 1; [exact H|]. eapply DN_next; eauto. Qed.
(** Decoder instructions; only cancellations are ever accepted. *)
Inductive heeded x : bytes -> Prop :=
| HD_here : heeded x x
| HD_next y id z : heeded x y -> read_feedback HFHpackWire.unlimited y = Some (Cancel id,z) -> heeded x z.
Lemma heeded_more x y w : heeded x y -> heeded (x ++ w) (y ++ w).
Proof. induction 1 as [|y id z _ IH E]; [constructor|]. eapply HD_next; [exact IH|]. exact (HFQpackInput.feedback_stable _ _ _ _ E w). Qed.
Lemma heeded_trans x y z : heeded x y -> heeded y z -> heeded x z.
Proof. intros H. induction 1; [exact H|]. eapply HD_next; eauto. Qed.

Lemma instruction_shorter p x cmd y : read_instruction p x = Some (cmd,y) -> length y < length x.
Proof.
  destruct x as [|b x]; [discriminate|]. unfold read_instruction. destruct (HFHpackWire.flag b 7).
  - destruct (HFQpackWire.number p 6 (b :: x)) as [[i r]|] eqn:E; [|discriminate]. apply HFQpackWire.number_shorter in E. destruct (HFHpackWire.literal p 7 r) as [[v z]|] eqn:V; [|discriminate]. apply HFHpackWire.literal_shorter in V. intros [= _ <-]. lia.
  - destruct (HFHpackWire.flag b 6).
    + destruct (HFHpackWire.literal p 5 (b :: x)) as [[n r]|] eqn:E; [|discriminate]. apply HFHpackWire.literal_shorter in E. destruct (HFHpackWire.literal p 7 r) as [[v z]|] eqn:V; [|discriminate]. apply HFHpackWire.literal_shorter in V. intros [= _ <-]. lia.
    + destruct (HFQpackWire.number p 5 (b :: x)) as [[n r]|] eqn:E; [|discriminate]. apply HFQpackWire.number_shorter in E. cbn [option_map]. intros H. injection H as _ <-. exact E.
Qed.
Theorem instruct_right who seen d0 sid : HFH3Audit.typed who seen sid HFH3Control.Encoder -> forall fuel m x, minded who seen d0 m ->
  match instruct fuel m sid x with
  | inl (m',y) => minded who seen d0 m' /\ m_lanes m' = m_lanes m /\ (exists ys, m_log m' = m_log m ++ ys /\ reports ys = []) /\ drained (resident_table (m_dec m)) x (resident_table (m_dec m')) y /\
      (length x < fuel -> read_instruction lim y = None /\ short y = true)
  | inr w => exists u y, drained (resident_table (m_dec m)) x u y /\
      ((w = BadInstruction /\ exists cmd z, read_instruction lim y = Some (cmd,z) /\ apply_instruction u cmd = None) \/
       (w = BadInstruction /\ read_instruction HFHpackWire.unlimited y = None /\ short y = false) \/
       (w = LongInstruction /\ read_instruction lim y = None /\ exists cz, read_instruction HFHpackWire.unlimited y = Some cz)) end.
Proof.
  intros Ty. induction fuel as [|n IH]; intros m x H; cbn [instruct].
  - split; [exact H|]. split; [reflexivity|]. split; [exists []; now rewrite app_nil_r|]. split; [constructor|lia].
  - destruct (read_instruction lim x) as [[cmd rest]|] eqn:R.
    + destruct (apply_instruction _ _) as [t|] eqn:Ap; [|exists (resident_table (m_dec m)),x; split; [constructor|left; eauto]].
      pose proof (instructed_held _ _ _ _ _ _ _ _ _ H Ty R Ap) as H1. specialize (IH _ rest H1).
      assert (D : drained (resident_table (m_dec m)) x t rest) by (eapply DN_next; [constructor|]; unfold HFQpackWire.encoder_input; now rewrite R, Ap).
      assert (Sh : length rest < length x).
      { exact (instruction_shorter _ _ _ _ R). }
      destruct (instruct n _ _ _) as [[m' y]|w].
      * destruct IH as (A & B & (ys & C & C') & D' & E). split; [exact A|]. split; [exact B|]. split; [eexists; split; [rewrite C; cbn [instructed m_log]; now rewrite <- app_assoc|cbn; exact C']|]. split; [eapply drained_trans; [exact D|exact D']|]. intros L. apply E. lia.
      * destruct IH as (u & y & A & B). exists u,y. split; [eapply drained_trans; [exact D|exact A]|exact B].
    + destruct (short x) eqn:Sh.
      * split; [exact H|]. split; [reflexivity|]. split; [exists []; now rewrite app_nil_r|]. split; [constructor|auto].
      * exists (resident_table (m_dec m)),x. split; [constructor|]. destruct (read_instruction HFHpackWire.unlimited x) as [cz|] eqn:U; [right; right|right; left]; eauto.
Qed.
Theorem attend_right : forall fuel x, match attend fuel x with
  | Some y => heeded x y
  | None => exists y f z, heeded x y /\ read_feedback HFHpackWire.unlimited y = Some (f,z) /\ forall id, f <> Cancel id end.
Proof.
  induction fuel as [|n IH]; intros x; cbn [attend]; [constructor|]. destruct (read_feedback _ x) as [[[id|id|k] z]|] eqn:R; [| | |constructor].
  - exists x,(Ack id),z. split; [constructor|]. split; [exact R|discriminate].
  - assert (D : heeded x z) by (eapply HD_next; [constructor|exact R]). specialize (IH z). destruct (attend n z) as [y|]; [eapply heeded_trans; eauto|].
    destruct IH as (y & f & w & A & B). exists y,f,w. split; [eapply heeded_trans; eauto|exact B].
  - exists x,(Increment k),z. split; [constructor|]. split; [exact R|discriminate].
Qed.
(** What the state holds of the two QPACK streams of the peer. *)
Record channels es c : Prop := {
  ch_ins : forall id, In (id,HFH3Control.Encoder) (d_kinds (c_door c)) -> exists rest, RefH3Door.typed (heard es id) HFH3Control.Encoder rest /\
    drained (resident_table (m_dec fresh_in)) rest (resident_table (m_dec (c_in c))) (c_ins c);
  ch_none : ~ occupied HFH3Control.Encoder (d_kinds (c_door c)) -> resident_table (m_dec (c_in c)) = resident_table (m_dec fresh_in) /\ c_ins c = [];
  ch_ack : forall id, In (id,HFH3Control.Decoder) (d_kinds (c_door c)) -> exists rest, RefH3Door.typed (heard es id) HFH3Control.Decoder rest /\ heeded rest (c_ack c);
  ch_quiet : ~ occupied HFH3Control.Decoder (d_kinds (c_door c)) -> c_ack c = [] }.
Lemma channels_same es es' c c' : (forall id k, In (id,k) (d_kinds (c_door c)) -> heard es' id = heard es id) -> c_door c' = c_door c -> c_ins c' = c_ins c -> c_ack c' = c_ack c -> resident_table (m_dec (c_in c')) = resident_table (m_dec (c_in c)) ->
  channels es c -> channels es' c'.
Proof.
  intros H E1 E2 E3 E4 [A B C D]. constructor; rewrite ?E1, ?E2, ?E3, ?E4; auto.
  - intros id I. rewrite (H _ _ I). auto.
  - intros id I. rewrite (H _ _ I). auto.
Qed.

(** ** The peer's unidirectional streams *)
Definition cut_of st := match st with Active _ (Some n) _ => Some n | _ => None end.
Lemma kind_step_facts who dr k data dr' : kind_step who dr k data = inl dr' -> d_kinds dr' = d_kinds dr /\ (k <> Control -> d_st dr' = d_st dr) /\ forall n, cut_of (d_st dr) = Some n -> exists n', cut_of (d_st dr') = Some n' /\ n' <= n.
Proof.
  destruct k; cbn [kind_step]; try discriminate; try (intros [= <-]; split; [reflexivity|]; split; [reflexivity|eauto]).
  cbv zeta. pose proof (drink_right (S (length (d_rest dr ++ data))) who (d_st dr) (d_rest dr ++ data)) as R. destruct (drink _ _ _ _) as [[st y]|]; [|discriminate]. intros [= <-]. cbn [d_kinds d_st].
  split; [reflexivity|]. split; [congruence|]. induction R as [|st1 y f z st2 _ IH _ T]; [eauto|]. intros n E. destruct (IH _ E) as (n1 & E1 & L1). destruct st1 as [|p [g|] m]; [discriminate| |discriminate]. injection E1 as ->.
  unfold transition in T. destruct (placement _ _ _); [|discriminate]. destruct f; try discriminate; try (injection T as ->; exists n1; auto; fail).
  - destruct T as [[_ T]|[_ T]]; [|discriminate]. injection T as ->. exists n1. auto.
  - unfold goaway_update, HFGoaway.receive in T. destruct (_ && _) eqn:D; [|discriminate]. injection T as ->. apply andb_true_iff in D as [_ D]. cbn in D. apply Nat.leb_le in D. exists id. split; [reflexivity|lia].
  - unfold increase in T. destruct (max_update _ _); [|discriminate]. injection T as ->. exists n1. auto.
Qed.
Lemma kind_here l id k : kind_of ((id,k) :: l) id = Some k. Proof. unfold kind_of. cbn. now rewrite Nat.eqb_refl. Qed.
Theorem uni_facts who arr dr id data fin dr' : doored who arr dr -> identifiers (opposite who) Uni id -> uni_step who dr id data fin = inl dr' ->
  (forall n, cut_of (d_st dr) = Some n -> exists n', cut_of (d_st dr') = Some n' /\ n' <= n) /\
  match kind_of (d_kinds dr') id with
  | Some k => (k <> Control -> d_st dr' = d_st dr) /\ ((kind_of (d_kinds dr) id = Some k /\ payload dr id data = data /\ d_kinds dr' = d_kinds dr) \/
      (kind_of (d_kinds dr) id = None /\ RefH3Door.typed (arr id ++ data) k (payload dr id data) /\ d_kinds dr' = (id,k) :: d_kinds dr))
  | None => d_kinds dr' = d_kinds dr end.
Proof.
  intros G Nu. unfold uni_step, payload. destruct (kind_of (d_kinds dr) id) as [k|] eqn:K.
  - intros H. assert (E : kind_step who dr k data = inl dr') by (destruct fin; [destruct (kind_step _ _ _ _); [cbn [ends_kind] in H; destruct (critical k); [discriminate|exact H]|discriminate]|exact H]).
    destruct (kind_step_facts _ _ _ _ _ E) as (A & B & C). split; [exact C|]. rewrite A, K. split; [exact B|left; auto].
  - cbv zeta. pose proof (proj1 (dr_part _ _ _ G _ K Nu)) as P. rewrite <- P. destruct (read_type _ Open _) as [p| |k rest] eqn:R.
    + intros [= <-]. cbn [d_st d_kinds]. rewrite K. split; [eauto|reflexivity].
    + intros [= <-]. cbn [d_st d_kinds]. rewrite K. split; [eauto|reflexivity].
    + destruct (admits _ _ _); [|discriminate]. intros H. set (d0 := Door _ _ _ _) in H.
      assert (E : kind_step who d0 k rest = inl dr') by (destruct fin; [destruct (kind_step _ _ _ _); [cbn [ends_kind] in H; destruct (critical k); [discriminate|exact H]|discriminate]|exact H]).
      destruct (kind_step_facts _ _ _ _ _ E) as (A & B & C). split; [exact C|]. rewrite A. unfold d0 at 1. cbn [d_kinds]. rewrite kind_here. split; [exact B|right]. split; [reflexivity|]. split; [exact R|reflexivity].
Qed.
Lemma typed_grows es d k rest : RefH3Door.typed (heard es (r3_sid d)) k rest -> RefH3Door.typed (heard (es ++ [H3Came d]) (r3_sid d)) k (rest ++ r3_data d).
Proof. intros T. rewrite heard_snoc, heard1_here. now apply typed_more. Qed.
Section Uni.
  Variables (es : list event3) (acts : list action3) (n : nat) (c : conn3) (d : ref3_delivery) (dr' : door).
  Hypothesis C : core es acts n c.
  Hypothesis Ch : channels es c.
  Hypothesis Nu : identifiers (opposite (me c)) Uni (r3_sid d).
  Hypothesis U : uni_step (me c) (c_door c) (r3_sid d) (r3_data d) (r3_fin d) = inl dr'.
  Local Abbreviation id := (r3_sid d).
  Local Abbreviation es' := (es ++ [H3Came d]).
  Lemma uni_door : doored (me c) (heard es') dr' /\ exists more, d_kinds dr' = more ++ d_kinds (c_door c).
  Proof.
    pose proof (uni_right _ _ _ _ (r3_data d) (r3_fin d) (co_door _ _ _ (proj1 C)) Nu) as X. rewrite U in X. destruct X as [X Y]. split; [|exact Y].
    eapply doored_ext; [|exact X]. intros j _. rewrite heard_snoc. reflexivity.
  Qed.
  Lemma uni_core : core es' acts n (with_door c dr').
  Proof.
    destruct uni_door as [D (more & M)]. destruct C as [K S]. split.
    - assert (Rq : forall j, identifiers AtClient Bidi j -> heard es' j = heard es j) by (intros j J; rewrite heard_snoc, heard1_else, app_nil_r; [reflexivity|]; intros <-; exact (uni_request _ _ Nu J)).
      constructor; try exact D; try apply K.
      + change (minded (me c) (d_kinds dr') (m_dec fresh_in) (c_in c)). rewrite M. apply held_more. exact (co_in _ _ _ K).
      + intros j l L. rewrite (Rq _ (proj1 (in_lane _ _ _ _ _ K L))). exact (co_heard _ _ _ K _ _ L).
      + intros j J L. rewrite (Rq _ J). exact (co_new _ _ _ K _ J L).
    - apply side_more. apply side_onward with c; [exact S|repeat split| |].
      + intros j. change (c_in (with_door c dr')) with (c_in c). destruct (lane_of _ j); [|reflexivity]. eexists. split; [reflexivity|]. split; [apply evolves_refl|reflexivity].
      + exact (proj1 (uni_facts _ _ _ _ _ _ _ (co_door _ _ _ K) Nu U)).
  Qed.
  Lemma other_stream j k : In (j,k) (d_kinds dr') -> j <> id -> In (j,k) (d_kinds (c_door c)) /\ heard es' j = heard es j.
  Proof.
    intros I N. split; [|rewrite heard_snoc, heard1_else, app_nil_r; congruence]. pose proof (proj2 (uni_facts _ _ _ _ _ _ _ (co_door _ _ _ (proj1 C)) Nu U)) as F.
    destruct (kind_of (d_kinds dr') id) as [q|]; [|now rewrite F in I]. destruct F as [_ [(_ & _ & F)|(_ & _ & F)]]; rewrite F in I; [exact I|]. destruct I as [I|I]; [congruence|exact I].
  Qed.
  Lemma this_kind k q : In (id,k) (d_kinds dr') -> kind_of (d_kinds dr') id = q -> q = Some k.
  Proof.
    intros I <-. destruct (kind_of (d_kinds dr') id) as [j|] eqn:K; [|destruct (kind_none _ _ K); exact (in_map fst _ _ I)]. f_equal.
    exact (kind_unique _ _ _ _ _ (dr_streams _ _ _ (proj1 uni_door)) (kind_in _ _ _ K) I).
  Qed.
  Lemma still_none k : ~ occupied k (d_kinds dr') -> ~ occupied k (d_kinds (c_door c)).
  Proof. destruct uni_door as [_ (more & ->)]. unfold occupied. rewrite map_app. intros N I. apply N, in_or_app. now right. Qed.
  Lemma channels_other : kind_of (d_kinds dr') id <> Some HFH3Control.Encoder -> kind_of (d_kinds dr') id <> Some HFH3Control.Decoder -> channels es' (with_door c dr').
  Proof.
    intros N1 N2. destruct Ch as [A B E F]. constructor; [intros j H|intros H|intros j H|intros H].
    - assert (N : j <> id) by (intros ->; exact (N1 (this_kind _ _ H eq_refl))). destruct (other_stream _ _ H N) as [I ->]. exact (A _ I).
    - apply B. now apply still_none.
    - assert (N : j <> id) by (intros ->; exact (N2 (this_kind _ _ H eq_refl))). destruct (other_stream _ _ H N) as [I ->]. exact (E _ I).
    - apply F. now apply still_none.
  Qed.
  Lemma encoder_reads : kind_of (d_kinds dr') id = Some HFH3Control.Encoder ->
    exists rest, RefH3Door.typed (heard es' id) HFH3Control.Encoder rest /\ drained (resident_table (m_dec fresh_in)) rest (resident_table (m_dec (c_in c))) (c_ins c ++ payload (c_door c) id (r3_data d)).
  Proof.
    intros K. pose proof (proj2 (uni_facts _ _ _ _ _ _ _ (co_door _ _ _ (proj1 C)) Nu U)) as F. rewrite K in F. destruct F as [_ [(F1 & F2 & F3)|(F1 & F2 & F3)]].
    - rewrite F2. destruct (ch_ins _ _ Ch _ (kind_in _ _ _ F1)) as (rest & T & D). exists (rest ++ r3_data d). split; [now apply typed_grows|now apply drained_more].
    - assert (N : ~ occupied HFH3Control.Encoder (d_kinds (c_door c))).
      { pose proof (dr_streams _ _ _ (proj1 uni_door)) as S. intros O. apply in_map_iff in O as ((j & q) & E & O). cbn in E. subst q.
        assert (j = id) as ->; [|destruct (kind_none _ _ F1); exact (in_map fst _ _ O)]. apply (unique_critical _ _ HFH3Control.Encoder _ _ S); [reflexivity| |rewrite F3; now left]. rewrite F3. now right. }
      destruct (ch_none _ _ Ch N) as [-> ->]. eexists. split; [rewrite heard_snoc, heard1_here; exact F2|constructor].
  Qed.
  Lemma decoder_reads : kind_of (d_kinds dr') id = Some HFH3Control.Decoder ->
    exists rest, RefH3Door.typed (heard es' id) HFH3Control.Decoder rest /\ heeded rest (c_ack c ++ payload (c_door c) id (r3_data d)).
  Proof.
    intros K. pose proof (proj2 (uni_facts _ _ _ _ _ _ _ (co_door _ _ _ (proj1 C)) Nu U)) as F. rewrite K in F. destruct F as [_ [(F1 & F2 & F3)|(F1 & F2 & F3)]].
    - rewrite F2. destruct (ch_ack _ _ Ch _ (kind_in _ _ _ F1)) as (rest & T & D). exists (rest ++ r3_data d). split; [now apply typed_grows|now apply heeded_more].
    - assert (N : ~ occupied HFH3Control.Decoder (d_kinds (c_door c))).
      { pose proof (dr_streams _ _ _ (proj1 uni_door)) as S. intros O. apply in_map_iff in O as ((j & q) & E & O). cbn in E. subst q.
        assert (j = id) as ->; [|destruct (kind_none _ _ F1); exact (in_map fst _ _ O)]. apply (unique_critical _ _ HFH3Control.Decoder _ _ S); [reflexivity| |rewrite F3; now left]. rewrite F3. now right. }
      rewrite (ch_quiet _ _ Ch N). eexists. split; [rewrite heard_snoc, heard1_here; exact F2|constructor].
  Qed.
End Uni.

(** ** One event *)
Definition lifeful c := c_life c = if c_server c then Running3 else if all_got c then Finished3 else Running3.
Definition forth c c' := c_server c' = c_server c /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ exists ys, m_log (c_in c') = m_log (c_in c) ++ ys.
Definition count c := length (c_jobs c).
(** A step whose reports have not been written yet. *)
Record middle es acts c a c' : Prop := {
  mi_core : core es (acts ++ a) (count c') c';
  mi_forth : forth c c';
  mi_still : stillness c';
  mi_content : forall id, content1 c' id;
  mi_quiet : quiet (c_server c) a;
  mi_channels : channels es c';
  mi_life : lifeful c' }.
Definition fair es acts c r := match r with Stops w => w <> Stuck | Goes c' a => middle es acts c a c' end.
Record sound es acts c : Prop := {
  so_core : core es acts (count c) c;
  so_still : stillness c;
  so_content : forall id, content1 c id;
  so_channels : channels es c;
  so_life : lifeful c;
  (** The decoder stream says what the reading of the sections has to tell. *)
  so_told : sent acts (my_decoder (c_server c)) = vint 3 ++ flat_map write_feedback (reports (m_log (c_in c))) }.
Lemma forth_refl c : forth c c. Proof. repeat split. exists []. now rewrite app_nil_r. Qed.
Lemma forth_trans a b c : forth a b -> forth b c -> forth a c.
Proof. intros (A1 & A2 & A3 & x & X) (B1 & B2 & B3 & y & Y). repeat split; try congruence. exists (x ++ y). now rewrite Y, X, app_assoc. Qed.
Lemma kin_forth c c' : kin c c' -> forth c c'.
Proof. intros [(A&B&C&_) L _]. repeat split; auto. Qed.
Lemma settle_fair es acts c c1 : core es acts (count c1) c1 -> c_life c1 = Running3 -> forth c c1 -> channels es c1 -> fair es acts c (settle c1).
Proof.
  intros K R F Ch. pose proof (settle_right _ _ _ _ K R) as S. destruct (settle c1) as [c' a|w]; cbn [fair]; [|destruct S as (id & f & -> & _); discriminate].
  destruct S as (S1 & S2 & S3 & S4 & S5 & S6). pose proof S2 as [(E1 & E2 & E3 & E4 & E5 & E6 & E7) _ T]. assert (Sv : c_server c = c_server c1) by (symmetry; apply F). constructor; auto.
  - unfold count. rewrite E3. exact S1.
  - eapply forth_trans; [exact F|now apply kin_forth].
  - now rewrite Sv.
  - eapply channels_same; [|exact E4|exact E5|exact E6|exact T|exact Ch]. auto.
  - unfold lifeful. rewrite E1. destruct (c_server c1); exact S6.
Qed.
Lemma no_goaway_content c c' : c_server c' = c_server c -> c_in c' = c_in c -> c_out c' = c_out c -> c_gone c' = c_gone c -> c_got c' = c_got c -> peer_cut c' = peer_cut c -> forall id, content1 c id -> content1 c' id.
Proof.
  intros E1 E2 E3 E4 E5 E6 id X. apply content_aside with (c := c) (id := S id); auto. intros j _. unfold got. now rewrite E2, E3, E4, E5.
Qed.
Lemma sound_middle es acts c e : sound es acts c -> (forall id, heard1 id e = []) -> middle (es ++ [e]) acts c [] c.
Proof.
  intros [A B C D E F] H. constructor; auto.
  - rewrite app_nil_r. now apply core_silent.
  - apply forth_refl.
  - reflexivity.
  - eapply channels_same; [| | | | |exact D]; auto. intros id k _. now rewrite heard_snoc, H, app_nil_r.
Qed.
Lemma request_quiet es c d : identifiers AtClient Bidi (r3_sid d) -> doored (me c) (heard es) (c_door c) -> channels es c -> channels (es ++ [H3Came d]) c.
Proof.
  intros N G Ch. eapply channels_same; [| | | | |exact Ch]; auto. intros id k I. rewrite heard_snoc, heard1_else, app_nil_r; [reflexivity|]. intros <-. exact (uni_request _ _ (dr_numbers _ _ _ G _ _ I) N).
Qed.
Lemma over_request es acts n c id : core es acts n c -> over3 c id = true -> identifiers AtClient Bidi id.
Proof.
  intros [K S] O. apply over_in in O as [O|O].
  - unfold side in S. destruct (c_server c).
    + destruct (se_gone _ S _ O) as (_ & l & L & _). exact (proj1 (in_lane _ _ _ _ _ K L)).
    + destruct (as_plain _ _ _ S) as [E _]. rewrite E in O. destruct O.
  - unfold replied in O. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:L; [|discriminate]. exact (proj1 (out_lane _ _ _ _ _ K L)).
Qed.
(** A request that the server refuses, or that the client has taken back. *)
Lemma refuse3_right es acts n c id stop : core es acts n c -> c_server c = true -> stillness c -> identifiers AtClient Bidi id -> over3 c id = false ->
  exists c' a, refuse3 c id stop = Goes c' a /\ core es (acts ++ a) n c' /\ forth c c' /\ stillness c' /\ quiet (c_server c) a /\ c_door c' = c_door c /\ c_ins c' = c_ins c /\ c_ack c' = c_ack c /\
    resident_table (m_dec (c_in c')) = resident_table (m_dec (c_in c)) /\ c_life c' = c_life c /\ ((forall j, content1 c j) -> forall j, content1 c' j) /\
    exists l, lane_of (m_lanes (c_in c')) id = Some l /\ l_quit l = true.
Proof.
  intros [K Se] Sv St Nu O. unfold side in Se. rewrite Sv in Se. unfold refuse3.
  set (l := match lane_of (m_lanes (c_in c)) id with Some l => l | None => new_lane id Request end).
  set (c0 := match lane_of (m_lanes (c_in c)) id with Some _ => c | None => with_in c (enroll (c_in c) id Request) end).
  assert (X : base es acts c0 /\ lane_of (m_lanes (c_in c0)) id = Some l /\ l_quit l = false /\ l_dir l = Request /\ (forall j, j <> id -> lane_of (m_lanes (c_in c0)) j = lane_of (m_lanes (c_in c)) j) /\ stillness c0 /\ (c0 = c \/ c0 = with_in c (enroll (c_in c) id Request))).
  { unfold c0, l. destruct (lane_of (m_lanes (c_in c)) id) as [x|] eqn:L.
    - destruct (se_lanes _ Se _ _ L) as [D Q]. split; [exact K|]. split; [exact L|]. split; [destruct (l_quit x); [rewrite Q in O by reflexivity; discriminate|reflexivity]|]. auto.
    - split; [now apply base_enroll|]. change (c_in (with_in c (enroll (c_in c) id Request))) with (enroll (c_in c) id Request). cbn [enroll m_lanes]. split; [rewrite lane_app, L; unfold lane_of; cbn; now rewrite Nat.eqb_refl|].
      split; [reflexivity|]. split; [reflexivity|]. split; [|split; [|now right]].
      + intros j N. rewrite lane_app. destruct (lane_of _ j); [reflexivity|]. unfold lane_of. cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence.
      + unfold stillness. change (c_in (with_in c (enroll (c_in c) id Request))) with (enroll (c_in c) id Request). cbn [enroll m_lanes m_dec]. apply Forall_app. split; [exact St|]. constructor; [reflexivity|constructor]. }
  destruct X as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  set (c1 := with_gone (with_in c0 (cease (c_in c0) id)) id).
  assert (F : c_server c0 = c_server c /\ c_name c0 = c_name c /\ c_jobs c0 = c_jobs c /\ c_out c0 = c_out c /\ c_gone c0 = c_gone c /\ c_got c0 = c_got c /\ c_cut c0 = c_cut c /\ c_door c0 = c_door c /\ c_ins c0 = c_ins c /\ c_ack c0 = c_ack c /\ m_log (c_in c0) = m_log (c_in c) /\ m_dec (c_in c0) = m_dec (c_in c) /\ c_life c0 = c_life c) by (destruct X7 as [-> | ->]; repeat split).
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13).
  assert (Li : forall j, lane_of (m_lanes (c_in c1)) j = if j =? id then Some (RefH3Mind.left l) else lane_of (m_lanes (c_in c)) j).
  { intros j. change (m_lanes (c_in c1)) with (change (m_lanes (c_in c0)) id RefH3Mind.left). rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec j id) as [->|N]; [now rewrite X2|auto]. }
  assert (B1 : base es (acts ++ [H3Drop id rejected_code]) c1) by (apply base_drop; [now apply base_cease with l|unfold over3, replied in *; change (c_gone (with_in c0 (cease (c_in c0) id))) with (c_gone c0); change (c_out (with_in c0 (cease (c_in c0) id))) with (c_out c0); now rewrite F4, F5]).
  eexists _,_. split; [reflexivity|]. fold c1. split; [split|].
  - destruct stop; [|exact B1]. change (acts ++ [H3Drop id rejected_code; H3Quit id rejected_code]) with (acts ++ [H3Drop id rejected_code] ++ [H3Quit id rejected_code]). rewrite app_assoc. now apply base_quit.
  - unfold side. change (c_server c1) with (c_server c0). rewrite F1, Sv. apply serving_moves with (c := c) (id := id) (l' := RefH3Mind.left l); auto.
    + intros j N. change (lane_of (m_lanes (c_out c0)) j = lane_of (m_lanes (c_out c)) j). now rewrite F4.
    + intros j N. change (c_gone c1) with (id :: c_gone c0). rewrite F5. cbn [In]. split; [intros [E|E]; [congruence|exact E]|now right].
    + intros _. apply over_in. left. now left.
    + intros o Lo. change (lane_of (m_lanes (c_out c0)) id = Some o) in Lo. rewrite F4 in Lo. destruct (se_said _ Se _ _ Lo) as (l0 & h & Y1 & Y2 & [(i & I & A)]).
      assert (Fi : l_fin o = false) by (apply over3_split in O as [_ O]; unfold replied in O; now rewrite Lo in O). rewrite Fi in A.
      exists h. assert (El : l = l0) by (unfold l; now rewrite Y1). split; [rewrite El; exact Y2|]. constructor. exists i. rewrite Fi. auto.
    + intros _. split; [|reflexivity]. change (replied c0 id = false). unfold replied. rewrite F4. apply over3_split in O as [_ O]. exact O.
    + intros _ _ _. split; [now left|reflexivity].
  - split; [repeat split; auto; exists [(Local,Abandon id (Some (Cancel id)))]; change (m_log (c_in c1)) with (m_log (c_in c0) ++ [(Local,Abandon id (Some (Cancel id)))]); now rewrite F11|].
    split; [exact (still_ceased c0 id _ eq_refl X6)|]. split; [destruct stop; reflexivity|]. repeat (split; [first [exact F8|exact F9|exact F10|exact F13|change (resident_table (m_dec (c_in c0)) = resident_table (m_dec (c_in c))); now rewrite F12]|]).
    split; [|exists (RefH3Mind.left l); rewrite Li, Nat.eqb_refl; auto].
    intros Co j. destruct (Nat.eq_dec j id) as [->|N].
    + intros y Ly. rewrite Li, Nat.eqb_refl in Ly. injection Ly as <-. change (c_server c1) with (c_server c0). rewrite F1, Sv. reflexivity.
    + apply content_aside with (c := c) (id := id); auto; [|unfold peer_cut; now change (c_door c1) with (c_door c0); rewrite F8].
      intros i Ni. rewrite Li, (proj2 (Nat.eqb_neq _ _) Ni). split; [reflexivity|]. split; [change (c_out c1) with (c_out c0); now rewrite F4|]. split; [change (c_gone c1) with (id :: c_gone c0); cbn [existsb]; now rewrite (proj2 (Nat.eqb_neq _ _) Ni), F5|].
      unfold got. change (c_got c1) with (c_got c0). now rewrite F6.
Qed.
Lemma refused_middle es acts c e id stop : sound es acts c -> c_server c = true -> identifiers AtClient Bidi id -> over3 c id = false ->
  (forall j, heard1 j e = [] \/ exists d, e = H3Came d /\ r3_sid d = id) -> fair (es ++ [e]) acts c (refuse3 c id stop).
Proof.
  intros [A B C D E F] Sv Nu O H. destruct (refuse3_right _ _ _ _ _ stop A Sv B Nu O) as (c' & a & R0 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & l & R11 & R12). rewrite R0.
  assert (Sv' : c_server c' = c_server c) by apply R2. assert (Jb : count c' = count c) by (unfold count; f_equal; apply R2). constructor; auto.
  - rewrite Jb. destruct (H 0) as [_|(d & -> & Ed)].
    + destruct R1 as [K S]. split; [|now apply side_more]. destruct e; try (apply base_silent; [reflexivity|exact K]). destruct (Nat.eq_dec (r3_sid d) id) as [Ed|N].
      * subst id. now apply base_deaf with l.
      * destruct (H (r3_sid d)) as [X|(d' & X & X')]; [|injection X as <-; contradiction]. apply base_silent; [|exact K]. intros j. destruct (Nat.eq_dec (r3_sid d) j) as [<-|Nj]; [exact X|now apply heard1_else].
    + destruct R1 as [K S]. split; [|now apply side_more]. subst id. now apply base_deaf with l.
  - apply channels_same with (es := es) (c := c); auto. intros j k I. rewrite heard_snoc. destruct (H j) as [->|(d & -> & Ed)]; [apply app_nil_r|]. rewrite heard1_else, app_nil_r; [reflexivity|].
    intros X. rewrite <- X, Ed in I. exact (uni_request _ _ (dr_numbers _ _ _ (co_door _ _ _ (proj1 A)) _ _ I) Nu).
  - unfold lifeful in *. now rewrite R9, Sv', E, Sv.
Qed.
Lemma number_top n : (Z.of_nat n <? 2 ^ 62)%Z = true -> in_range n.
Proof. intros H. now apply Z.ltb_lt. Qed.
Lemma last_above c id l : lane_of (m_lanes (c_in c)) id = Some l -> id < last_id c.
Proof.
  intros L. apply lane_in in L as [I <-]. unfold last_id, lane_ids. induction (m_lanes (c_in c)) as [|x ls IH]; [destruct I|]. cbn [map fold_right]. destruct I as [->|I]; [lia|specialize (IH I); lia].
Qed.
Lemma last_round es acts c : base es acts c -> last_id c mod 4 = 0.
Proof.
  intros K. pose proof (he_lanes _ _ _ _ _ _ (co_in _ _ _ K)) as F. unfold last_id, lane_ids. induction (m_lanes (c_in c)) as [|x ls IH]; [reflexivity|]. inversion F as [|? ? [[_ M] _ _ _ _ _ _ _] F']; subst. cbn [map fold_right].
  destruct (Nat.max_spec (l_id x + 4) (fold_right Nat.max 0 (map (fun id => id + 4) (map l_id ls)))) as [[_ ->]|[_ ->]]; [auto|]. rewrite Nat.Div0.add_mod, M. reflexivity.
Qed.
Lemma late_cut c id : late c id = false -> forall k, c_cut c = Some k -> id < k.
Proof. unfold late. intros L k E. rewrite E in L. now apply Nat.leb_gt in L. Qed.
Lemma poured_onward c d : onward c (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))).
Proof.
  intros j. change (m_lanes (c_in (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d))))) with (change (m_lanes (c_in c)) (r3_sid d) (poured (r3_data d) (r3_fin d))).
  rewrite change_lookup by (intros x; unfold poured; now destruct (_ || _)). destruct (lane_of (m_lanes (c_in c)) j) as [x|] eqn:X; [|now destruct (j =? _)].
  pose proof (pour_later (c_in c) (r3_sid d) (r3_data d) (r3_fin d) _ _ X) as (y & Y1 & Y2). cbn [pour m_lanes] in Y1. rewrite change_lookup in Y1 by (intros z; unfold poured; now destruct (_ || _)). rewrite X in Y1.
  exists y. split; [exact Y1|]. split; [exact Y2|]. destruct (j =? _); cbn in Y1; injection Y1 as <-; [unfold poured; now destruct (_ || _)|reflexivity].
Qed.
Lemma unknown_open es acts n c id : core es acts n c -> c_server c = true -> lane_of (m_lanes (c_in c)) id = None -> over3 c id = false.
Proof.
  intros [K S] Sv L. unfold side in S. rewrite Sv in S. destruct (over3 c id) eqn:O; [|reflexivity]. exfalso. apply over_in in O as [O|O]; [destruct (se_gone _ S _ O) as (_ & l & X & _); congruence|].
  unfold replied in O. destruct (lane_of (m_lanes (c_out c)) _) as [o|] eqn:X; [|discriminate]. destruct (se_said _ S _ _ X) as (l & h & Y & _). congruence.
Qed.
(** The first octets of a request. *)
Lemma enrolled_core es acts n c d : core es acts n c -> c_server c = true -> identifiers AtClient Bidi (r3_sid d) -> lane_of (m_lanes (c_in c)) (r3_sid d) = None -> late c (r3_sid d) = false ->
  core (es ++ [H3Came d]) acts n (with_in c (pour (enroll (c_in c) (r3_sid d) Request) (r3_sid d) (r3_data d) (r3_fin d))).
Proof.
  intros [K S] Sv Nu L La. pose proof (unknown_open _ _ _ _ _ (conj K S) Sv L) as O. unfold side in S. rewrite Sv in S.
  set (c0 := with_in c (enroll (c_in c) (r3_sid d) Request)).
  assert (K0 : base es acts c0) by now apply base_enroll.
  assert (Li : forall j, lane_of (m_lanes (c_in c0)) j = if j =? r3_sid d then Some (new_lane (r3_sid d) Request) else lane_of (m_lanes (c_in c)) j).
  { intros j. change (m_lanes (c_in c0)) with (m_lanes (c_in c) ++ [new_lane (r3_sid d) Request]). rewrite lane_app. destruct (Nat.eqb_spec j (r3_sid d)) as [->|N]; [rewrite L; unfold lane_of; cbn; now rewrite Nat.eqb_refl|].
    destruct (lane_of _ j); [reflexivity|]. unfold lane_of. cbn. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. }
  assert (S0 : serving c0).
  { apply over3_split in O as [O1 O2]. apply serving_moves with (c := c) (id := r3_sid d) (l' := new_lane (r3_sid d) Request); auto; try reflexivity.
    - discriminate.
    - intros o X. change (lane_of (m_lanes (c_out c)) (r3_sid d) = Some o) in X. destruct (se_said _ S _ _ X) as (l & h & Y & _). congruence.
    - intros k X Y. pose proof (late_cut _ _ La _ X). lia. }
  assert (L0 : lane_of (m_lanes (c_in c0)) (r3_sid d) = Some (new_lane (r3_sid d) Request)) by (now rewrite Li, Nat.eqb_refl).
  change (core (es ++ [H3Came d]) acts n (with_in c0 (pour (c_in c0) (r3_sid d) (r3_data d) (r3_fin d)))). split.
  - now apply base_pour with (new_lane (r3_sid d) Request).
  - apply side_more. apply side_onward with c0; [unfold side; change (c_server c0) with (c_server c); now rewrite Sv|repeat split|apply poured_onward|now apply cut_same].
Qed.
Theorem request_fair es acts c d : sound es acts c -> c_life c = Running3 -> identifiers AtClient Bidi (r3_sid d) -> fair (es ++ [H3Came d]) acts c (request_step c d).
Proof.
  intros So R Nu. pose proof So as [[K S] B C D E F]. unfold request_step. cbv zeta. unfold known. destruct (lane_of (m_lanes (c_in c)) (r3_sid d)) as [l|] eqn:L.
  - apply settle_fair; [split|exact R| |].
    + now apply base_pour with l.
    + apply side_more. apply side_onward with c; [exact S|repeat split|apply poured_onward|now apply cut_same].
    + repeat split. exists []. now rewrite app_nil_r.
    + change (channels (es ++ [H3Came d]) (with_in c (pour (c_in c) (r3_sid d) (r3_data d) (r3_fin d)))). eapply channels_same; [reflexivity| | | | |exact (request_quiet _ _ _ Nu (co_door _ _ _ K) D)]; reflexivity.
  - destruct (c_server c) eqn:Sv; [|discriminate]. cbn [negb].
    pose proof (unknown_open _ _ _ _ _ (conj K S) Sv L) as O.
    destruct (late c (r3_sid d)) eqn:La.
    { apply refused_middle; auto. intros j. right. eauto. }
    apply settle_fair; [exact (enrolled_core _ _ _ _ _ (conj K S) Sv Nu L La)|exact R| |].
    + repeat split. exists []. now rewrite app_nil_r.
    + eapply channels_same; [reflexivity| | | | |exact (request_quiet _ _ _ Nu (co_door _ _ _ K) D)]; reflexivity.
Qed.
Theorem uni_fair es acts c d : sound es acts c -> c_life c = Running3 -> identifiers (opposite (me c)) Uni (r3_sid d) -> fair (es ++ [H3Came d]) acts c (uni_came c d).
Proof.
  intros So R Nu. pose proof So as [K B C D E F]. unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr'|b] eqn:U; [|discriminate].
  pose proof (uni_core _ _ _ _ _ _ K Nu U) as K1. set (c1 := with_door c dr') in *. destruct (kind_of (d_kinds dr') (r3_sid d)) as [k|] eqn:Kd.
  2: { apply settle_fair; [exact K1|exact R|repeat split; exists []; now rewrite app_nil_r|]. eapply channels_other; eauto; congruence. }
  assert (Oth : k <> HFH3Control.Encoder -> k <> HFH3Control.Decoder -> fair (es ++ [H3Came d]) acts c (settle c1)).
  { intros N1 N2. apply settle_fair; [exact K1|exact R|repeat split; exists []; now rewrite app_nil_r|]. eapply channels_other; eauto; congruence. }
  assert (Ty : HFH3Audit.typed (me c) (d_kinds dr') (r3_sid d) k) by (split; [exact Nu|now apply kind_in]).
  destruct k; try (apply Oth; discriminate).
  - destruct (encoder_reads _ _ _ _ _ _ K D Nu U Kd) as (rest & Tr & Dr). set (y := c_ins c ++ payload (c_door c) (r3_sid d) (r3_data d)) in *.
    change (c_ins c1) with (c_ins c). fold y. change (c_in c1) with (c_in c).
    pose proof (instruct_right (me c) (d_kinds dr') (m_dec fresh_in) (r3_sid d) Ty (S (length y)) (c_in c) y (co_in _ _ _ (proj1 K1))) as I.
    destruct (instruct _ _ _ _) as [[m z]|w].
    + destruct I as (I1 & I2 & (ys & I3 & _) & I4 & _). set (c2 := with_ins (with_in c1 m) z). apply settle_fair; [|exact R|repeat split; exists ys; exact I3|].
      * destruct K1 as [K1 S1]. split.
        -- destruct K1 as [X1 X2 X3 X4 X5 X6 X7 X8 X9 X10]. constructor; auto; change (c_in c2) with m; rewrite I2; auto.
        -- apply side_onward with c1; [exact S1|repeat split| |now apply cut_same]. intros j. change (c_in c2) with m. rewrite I2. change (c_in c1) with (c_in c). destruct (lane_of _ j) as [x|]; [|reflexivity]. exists x. split; [reflexivity|]. split; [apply evolves_refl|reflexivity].
      * destruct (uni_door _ _ _ _ _ _ K Nu U) as [Do _]. pose proof (dr_streams _ _ _ Do) as Ss. constructor.
        -- intros j J. change (d_kinds (c_door c2)) with (d_kinds dr') in J. assert (j = r3_sid d) as -> by exact (unique_critical _ _ HFH3Control.Encoder _ _ Ss eq_refl J (proj2 Ty)).
           exists rest. split; [exact Tr|]. eapply drained_trans; [exact Dr|exact I4].
        -- intros N. destruct N. exact (in_map snd _ _ (proj2 Ty)).
        -- intros j J. change (d_kinds (c_door c2)) with (d_kinds dr') in J. assert (N : j <> r3_sid d) by (intros ->; pose proof (this_kind _ _ _ _ _ _ K Nu U _ _ J Kd); discriminate).
           destruct (other_stream _ _ _ _ _ _ K Nu U _ _ J N) as [J1 ->]. exact (ch_ack _ _ D _ J1).
        -- intros N. apply (ch_quiet _ _ D). exact (still_none _ _ _ _ _ _ K Nu U _ N).
    + destruct I as (u & v & _ & [(-> & _)|[(-> & _)|(-> & _)]]); discriminate.
  - destruct (decoder_reads _ _ _ _ _ _ K D Nu U Kd) as (rest & Tr & Dr). set (y := c_ack c ++ payload (c_door c) (r3_sid d) (r3_data d)) in *.
    change (c_ack c1) with (c_ack c). fold y. pose proof (attend_right (S (length y)) y) as I. destruct (attend _ _) as [z|]; [|discriminate].
    destruct (uni_door _ _ _ _ _ _ K Nu U) as [Do _]. pose proof (dr_streams _ _ _ Do) as Ss. cbn [fair]. set (c2 := with_ack c1 z). constructor.
    + rewrite app_nil_r. destruct K1 as [[X1 X2 X3 X4 X5 X6 X7 X8 X9 X10] S1]. split; [constructor; auto|]. unfold side in *. change (c_server c2) with (c_server c1). destruct (c_server c1); destruct S1; constructor; auto.
    + repeat split. exists []. now rewrite app_nil_r.
    + exact B.
    + intros j. apply (no_goaway_content c c2); auto. unfold peer_cut. change (c_door c2) with dr'.
      pose proof (proj2 (uni_facts _ _ _ _ _ _ _ (co_door _ _ _ (proj1 K)) Nu U)) as X. rewrite Kd in X. destruct X as [X _]. now rewrite X by discriminate.
    + reflexivity.
    + constructor.
      * intros j J. change (d_kinds (c_door c2)) with (d_kinds dr') in J. assert (N : j <> r3_sid d) by (intros ->; pose proof (this_kind _ _ _ _ _ _ K Nu U _ _ J Kd); discriminate).
        destruct (other_stream _ _ _ _ _ _ K Nu U _ _ J N) as [J1 ->]. exact (ch_ins _ _ D _ J1).
      * intros N. apply (ch_none _ _ D). exact (still_none _ _ _ _ _ _ K Nu U _ N).
      * intros j J. change (d_kinds (c_door c2)) with (d_kinds dr') in J. assert (j = r3_sid d) as -> by exact (unique_critical _ _ HFH3Control.Decoder _ _ Ss eq_refl J (proj2 Ty)).
        exists rest. split; [exact Tr|]. eapply heeded_trans; [exact Dr|exact I].
      * intros N. destruct N. exact (in_map snd _ _ (proj2 Ty)).
    + exact E.
Qed.
Lemma leave_fair es acts c : sound es acts c -> c_life c = Running3 -> fair (es ++ [H3Leave]) acts c (leave3 c).
Proof.
  intros So R. pose proof (sound_middle _ _ _ H3Leave So (fun _ => eq_refl)) as Idle. unfold leave3. destruct (c_server c) eqn:Sv; [|exact Idle]. destruct (c_cut c) as [k|] eqn:Ct; [exact Idle|].
  destruct (_ <? _)%Z eqn:Rg; [|exact Idle]. apply number_top in Rg. clear Idle. destruct So as [[K S] B C D E F]. set (n := last_id c) in *. cbn [fair].
  assert (Nr : over3 c (my_control true) = false).
  { destruct (over3 c (my_control true)) eqn:O; [|reflexivity]. pose proof (over_request _ _ _ _ _ (conj K S) O) as [_ M]. vm_compute in M. discriminate. }
  constructor.
  - split.
    + apply base_silent; [reflexivity|]. destruct K as [X1 X2 X3 X4 X5 X6 X7 X8 X9 X10]. rewrite Ct, Sv, app_nil_r in X7. constructor; auto.
      * change (c_server (with_cut c n)) with (c_server c). change (c_cut (with_cut c n)) with (Some n). rewrite Sv. rewrite sent_app, X7. unfold sent. cbn [flat_map sent1]. now rewrite Nat.eqb_refl, app_nil_r.
      * intros id Nc Nd. change (c_server (with_cut c n)) with (c_server c) in Nc. rewrite Sv in Nc. rewrite sent_else by congruence. apply X8; [now rewrite Sv|exact Nd].
      * intros id. rewrite shut_app, X9. cbn [shut existsb shut1]. now rewrite !orb_false_r.
      * apply orderly_snoc; [exact X10|]. intros id U. cbn [uses] in U. apply Nat.eqb_eq in U. subst id. now rewrite X9.
    + unfold side in *. change (c_server (with_cut c n)) with (c_server c). rewrite Sv in *. destruct S as [S1 S2 S3 S4 S5]. constructor; auto.
      intros m [= <-]. split; [exact (last_round _ _ _ K)|]. split; [exact Rg|]. intros id l Le L. pose proof (last_above c _ _ L). unfold n in Le. lia.
  - repeat split. exists []. now rewrite app_nil_r.
  - exact B.
  - intros j. now apply (no_goaway_content c (with_cut c n)).
  - rewrite Sv. now apply quiet_send.
  - eapply channels_same; [| | | | |exact D]; auto. intros id k _. rewrite heard_snoc. apply app_nil_r.
  - exact E.
Qed.
Lemma code_not_stuck es acts c w : w <> Stuck -> fair es acts c (Stops w). Proof. auto. Qed.
(** The client stops reading a response, for a reason that goes into its report. *)
Lemma given_up_fair es acts c e id l x a0 : sound es acts c -> c_life c = Running3 -> c_server c = false -> lane_of (m_lanes (c_in c)) id = Some l -> got c id = false ->
  (forall j, heard1 j e = []) -> (forall c' l', l_quit l' = true -> l_id l' = id -> outcome_right (es ++ [e]) c' l' x) -> (a0 = [] \/ exists code, a0 = [H3Quit id code]) ->
  fair (es ++ [e]) acts c (and_then (Goes (with_got (with_in c (cease (c_in c) id)) (id,x)) a0) finish).
Proof.
  intros So R Sv L G He Ox A0. pose proof So as [[K S] B C D E F].
  set (c0 := with_in c (cease (c_in c) id)). set (c1 := with_got c0 (id,x)).
  unfold side in S. rewrite Sv in S. assert (Q' : l_quit l = false) by (destruct (l_quit l) eqn:X; [rewrite (as_quit _ _ _ S _ _ L X) in G; discriminate|reflexivity]). destruct (in_lane _ _ _ _ _ K L) as (_ & Il & _).
  assert (Li : forall j, lane_of (m_lanes (c_in c1)) j = if j =? id then Some (RefH3Mind.left l) else lane_of (m_lanes (c_in c)) j).
  { intros j. change (m_lanes (c_in c1)) with (change (m_lanes (c_in c)) id RefH3Mind.left). rewrite change_lookup by reflexivity. destruct (Nat.eqb_spec j id) as [->|]; [now rewrite L|reflexivity]. }
  assert (K1 : core (es ++ [e]) (acts ++ a0) (count c1) c1).
  { split; [assert (Kb : base (es ++ [e]) acts c1) by (apply base_got; apply base_silent; [exact He|now apply base_cease with l]); destruct A0 as [->|(code & ->)]; [now rewrite app_nil_r|now apply base_quit]|]. unfold side. change (c_server c1) with (c_server c). rewrite Sv.
    eapply asking_got with (c := c) (id := id) (l := l) (l' := RefH3Mind.left l) (x := x); eauto; try reflexivity; now apply asking_more. }
  assert (St : stillness c1) by exact (still_ceased c id _ eq_refl B).
  assert (Co : forall j, content1 c1 j).
  { intros j. destruct (Nat.eq_dec j id) as [->|N].
    - intros y _. change (c_server c1) with (c_server c). rewrite Sv. left. unfold c1. rewrite got_more. cbn [fst]. rewrite Nat.eqb_refl. apply orb_true_r.
    - apply content_aside with (c := c) (id := id); auto. intros i Ni. rewrite Li, (proj2 (Nat.eqb_neq _ _) Ni). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      unfold c1. rewrite got_more. cbn [fst]. rewrite (proj2 (Nat.eqb_neq id i)) by congruence. apply orb_false_r. }
  destruct (finish_right _ _ _ _ K1 R St Co) as (c' & a & Ef & A1 & A2 & A3 & A4 & A5 & A6). pose proof A2 as [(E1 & E2 & E3 & E4 & E5 & E6 & E7) _ T]. cbn [and_then]. rewrite Ef. cbn [fair]. constructor; auto.
  * replace (count c') with (count c1) by (unfold count; now rewrite E3). rewrite app_assoc. exact A1.
  * eapply forth_trans; [|exact (kin_forth _ _ A2)]. repeat split. exists [(Local,Abandon id (Some (Cancel id)))]. reflexivity.
  * destruct A0 as [->|(code & ->)]; exact A4.
  * eapply channels_same; [|exact E4|exact E5|exact E6|exact T|]; [reflexivity|]. eapply channels_same; [| | | | |exact D]; auto. intros j k _. rewrite heard_snoc, He. apply app_nil_r.
  * unfold lifeful. change (c_server c1) with (c_server c) in E1. now rewrite E1, Sv.
Qed.
Theorem running_fair es acts c e : sound es acts c -> c_life c = Running3 -> fair (es ++ [e]) acts c (running_step c e).
Proof.
  intros So R. pose proof So as [[K S] B C D E F]. destruct e as [p|d|id code|id code| | |id]; cbn [running_step]; try discriminate.
  - cbv zeta. destruct (peer_uni _ _) eqn:U; [apply uni_fair; auto; now apply peer_uni_right|]. destruct (request_id _) eqn:Q; [apply request_fair; auto; now apply request_right|]. destruct (_ && _); discriminate.
  - destruct (peer_uni _ _) eqn:U; [destruct (uni_reset _ _); [discriminate|]; apply sound_middle; auto|]. destruct (request_id _) eqn:Q; [|destruct (_ && _); discriminate]. apply request_right in Q.
    destruct (c_server c) eqn:Sv.
    + destruct (over3 c id) eqn:O; [apply sound_middle; auto|]. apply refused_middle; auto.
    + unfold known. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|discriminate]. destruct (got c id) eqn:G; [apply sound_middle; auto|].
      assert (Z : fair (es ++ [H3Reset id code]) acts c (and_then (Goes (with_got (with_in c (cease (c_in c) id)) (id,WasReset3 code)) []) finish)); [|cbn [and_then] in Z; destruct (finish _); exact Z].
      apply given_up_fair with l; auto. intros c' l' Q' I'. split; [exact Q'|]. rewrite I'. apply in_or_app. right. now left.
  - destruct (my_critical c id); [discriminate|]. destruct (_ && _) eqn:Q; [|apply sound_middle; auto]. rewrite !andb_true_iff, negb_true_iff in Q. destruct Q as [[Q1 Q2] Q3].
    apply refused_middle; auto. now apply request_right.
  - now apply leave_fair.
  - unfold cancel3, known. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; cbn [negb]; [|apply sound_middle; auto]. destruct (in_lane _ _ _ _ _ K L) as (Nu & _ & _). destruct (c_server c) eqn:Sv.
    + destruct (over3 c id) eqn:O; [apply sound_middle; auto|]. apply refused_middle; auto.
    + destruct (got c id) eqn:G; [apply sound_middle; auto|]. apply (given_up_fair es acts c (H3Cancel id) id l Cancelled3 [H3Quit id cancelled_code]); eauto.
      intros c' l' Q' I'. split; [exact Q'|]. rewrite I'. apply in_or_app. right. now left.
Qed.

(** ** With what the reading tells the peer *)
Lemma orderly_insert a b s : orderly (a ++ b) -> (forall id, shut1 id s = false) -> (forall id, uses id s = true -> shut (a ++ b) id = false) -> orderly (a ++ s :: b).
Proof.
  intros O N U x q y id E V. assert (Sh : forall p j, shut (p ++ [s]) j = shut p j) by (intros p j; rewrite shut_app; cbn; now rewrite N, !orb_false_r).
  revert x E. enough (G : forall x, a ++ s :: b = x ++ q :: y -> (exists z, a = x ++ q :: z) \/ (x = a /\ q = s) \/ exists z, x = a ++ s :: z /\ b = z ++ q :: y).
  { intros x E. destruct (G _ E) as [(z & ->)|[[-> ->]|(z & -> & ->)]].
    - eapply O; [rewrite <- app_assoc; reflexivity|exact V].
    - specialize (U _ V). rewrite shut_app in U. now apply orb_false_iff in U.
    - change (a ++ s :: z) with (a ++ [s] ++ z). rewrite app_assoc, shut_app, Sh, <- shut_app. eapply O; [rewrite <- app_assoc; reflexivity|exact V]. }
  clear. induction a as [|p a IH]; intros [|w x] E; cbn [app] in E.
  - injection E as -> _. right. left. auto.
  - injection E as -> ->. right. right. exists x. auto.
  - injection E as -> _. left. exists a. reflexivity.
  - injection E as -> E. destruct (IH _ E) as [(z & ->)|[[-> ->]|(z & -> & ->)]]; [left; exists z|right; left|right; right; exists z]; auto.
Qed.
Lemma base_insert es acts a c x : base es (acts ++ a) c -> over3 c (my_decoder (c_server c)) = false -> base es (acts ++ H3Send (my_decoder (c_server c)) x false :: a) c.
Proof.
  intros [A B C D E F G H I J] O. pose proof (tells_apart (c_server c)) as Ap.
  assert (S : forall id, id <> my_decoder (c_server c) -> sent (acts ++ H3Send (my_decoder (c_server c)) x false :: a) id = sent (acts ++ a) id).
  { intros id N. rewrite !sent_app. f_equal. unfold sent. cbn [flat_map sent1]. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. }
  constructor; auto.
  - now rewrite S.
  - intros id Nc Nd. rewrite S by exact Nd. auto.
  - intros id. rewrite <- I, !shut_app. reflexivity.
  - apply orderly_insert; [exact J|reflexivity|]. intros id U. cbn [uses] in U. apply Nat.eqb_eq in U. subst id. now rewrite I.
Qed.
Theorem live_right es acts c e : sound es acts c -> c_life c = Running3 ->
  match live_step c e with Stops w => w <> Stuck | Goes c' a => sound (es ++ [e]) (acts ++ a) c' /\ forth c c' end.
Proof.
  intros So R. pose proof (running_fair _ _ _ e So R) as M. unfold live_step. destruct (running_step c e) as [c' a|w]; [|exact M]. cbn [fair] in M. destruct M as [M1 M2 M3 M4 M5 M6 M7].
  split; [|exact M2]. destruct M2 as (Sv & _ & _ & ys & L). pose proof (so_told _ _ _ So) as T. unfold quiet in M5.
  assert (Ov : over3 c' (my_decoder (c_server c')) = false).
  { destruct (over3 c' (my_decoder (c_server c'))) eqn:O; [|reflexivity]. pose proof (over_request _ _ _ _ _ M1 O) as [_ X]. destruct (c_server c'); vm_compute in X; discriminate. }
  assert (Tb : tell_back c c' = match flat_map write_feedback (reports ys) with [] => [] | x => [H3Send (my_decoder (c_server c)) x false] end) by (unfold tell_back; now rewrite L, skipn_app, skipn_all, Nat.sub_diag).
  constructor; auto.
  - split; [|exact (proj2 M1)]. rewrite Tb. destruct (flat_map write_feedback (reports ys)) as [|x xs]; [exact (proj1 M1)|]. rewrite <- Sv. apply base_insert; [exact (proj1 M1)|exact Ov].
  - rewrite Sv, sent_app, T. unfold sent. rewrite flat_map_app. fold (sent a (my_decoder (c_server c))). rewrite M5, app_nil_r, L. unfold reports. rewrite !flat_map_app, <- app_assoc. f_equal. f_equal.
    rewrite Tb. unfold reports. destruct (flat_map write_feedback (flat_map report1 ys)); [reflexivity|]. cbn [flat_map sent1]. now rewrite Nat.eqb_refl, app_nil_r.
Qed.

(** ** The first event *)
Definition greeting server := [H3Send (my_control server) my_hello false; H3Send (my_decoder server) (vint 3) false].
Lemma opened_streams server : streams (peer (conn3_open server [] [])) (my_streams server).
Proof.
  destruct server; (constructor; [constructor; [constructor|intros []|]|intros [E|[]]; discriminate|]); constructor; try (intros _ [E|[]]; discriminate); intros _ [].
Qed.
Lemma greeted es server name jobs : (forall id, heard es id = []) -> base es (greeting server) (with_life (conn3_open server name jobs) Running3).
Proof.
  intros H. constructor.
  - constructor; cbn; try (intros ? ? []); try constructor; try reflexivity. apply H.
    unfold part_of. cbn. intros k rest X. rewrite H in X. discriminate.
  - apply mind_begins. reflexivity.
  - apply mind_begins. reflexivity.
  - split; [reflexivity|constructor].
  - discriminate.
  - intros id _ _. apply H.
  - destruct server; reflexivity.
  - intros id Nc Nd. parts. unfold conn3_open in *. cbn [c_server] in *. unfold greeting, sent. cbn [flat_map sent1]. now rewrite !(proj2 (Nat.eqb_neq _ id)) by congruence.
  - intros id. reflexivity.
  - apply (orderly_snoc [H3Send (my_control server) my_hello false]); [apply (orderly_snoc []); [exact orderly_none|reflexivity]|reflexivity].
Qed.
Lemma stream_right k : (Z.of_nat k < 2 ^ 32)%Z -> identifiers AtClient Bidi (stream_of k).
Proof.
  intros L. split; [|exact (classified AtClient Bidi k)]. unfold in_range, stream_of, HFH3Transport.number. cbn [residue]. rewrite Nat.add_0_r, Nat2Z.inj_mul. change (Z.of_nat 4) with 4%Z.
  change (2 ^ 62)%Z with (2 ^ 32 * 2 ^ 30)%Z. assert (4 < 2 ^ 30)%Z by reflexivity. nia.
Qed.
Lemma stream_inj a b : stream_of a = stream_of b -> a = b. Proof. unfold stream_of, HFH3Transport.number. lia. Qed.
(** Before anything of the peer has come. *)
Definition untouched c := c_door c = shut_door /\ c_ins c = [] /\ c_ack c = [] /\ m_log (c_in c) = [] /\ m_dec (c_in c) = m_dec fresh_in /\ c_got c = [] /\ c_life c = Running3 /\ Forall (fun l => l_fin l = false) (m_lanes (c_in c)).
Lemma ask_right es acts k c j : core es acts k c -> c_server c = false -> stillness c -> untouched c -> nth_error (c_jobs c) k = Some j -> job3_ok (c_name c) j = true -> (Z.of_nat k < 2 ^ 32)%Z ->
  exists c' a, ask_one c (k,j) = Goes c' a /\ core es (acts ++ a) (S k) c' /\ stillness c' /\ untouched c' /\ c_server c' = false /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ quiet false a.
Proof.
  intros [K S] Sv St Un Nj Jk Rg. unfold side in S. rewrite Sv in S. pose proof (stream_right _ Rg) as Nu. unfold ask_one. fold (stream_of k).
  assert (New : forall l, ~ (lane_of (m_lanes (c_in c)) (stream_of k) = Some l \/ lane_of (m_lanes (c_out c)) (stream_of k) = Some l)).
  { intros l X. destruct (as_only _ _ _ S _ _ X) as (i & Li & _ & E). apply stream_inj in E. lia. }
  assert (N1 : lane_of (m_lanes (c_in c)) (stream_of k) = None) by (destruct (lane_of (m_lanes (c_in c)) (stream_of k)) as [l|]; [destruct (New l); now left|reflexivity]).
  assert (N2 : lane_of (m_lanes (c_out c)) (stream_of k) = None) by (destruct (lane_of (m_lanes (c_out c)) (stream_of k)) as [l|]; [destruct (New l); now right|reflexivity]). clear New.
  set (c0 := with_in c (enroll (c_in c) (stream_of k) (Reply (job_method j)))).
  assert (K0 : base es acts c0) by now apply base_enroll.
  destruct (job_sent _ _ Jk) as (Fi & _).
  destruct (say_message c0 (my_streams (c_server c0)) (stream_of k) Request [] (ask3 (c_name c) j) (job_body j) (co_out _ _ _ K0) (co_calm _ _ _ K0)) as (m' & o' & S1 & S2 & S3 & S4 & S5).
  { unfold ready. change (c_out c0) with (c_out c). now rewrite N2. } { exact Fi. } { reflexivity. }
  change (c_name c0) with (c_name c). rewrite S1. eexists _,_. split; [reflexivity|].
  assert (Li : forall i, lane_of (m_lanes (c_in c0)) i = if i =? stream_of k then Some (new_lane (stream_of k) (Reply (job_method j))) else lane_of (m_lanes (c_in c)) i).
  { intros i. change (m_lanes (c_in c0)) with (m_lanes (c_in c) ++ [new_lane (stream_of k) (Reply (job_method j))]). rewrite lane_app. destruct (Nat.eqb_spec i (stream_of k)) as [->|N]; [rewrite N1; unfold lane_of; cbn [find new_lane l_id]; now rewrite Nat.eqb_refl|].
    destruct (lane_of _ i); [reflexivity|]. unfold lane_of. cbn [find new_lane l_id]. now rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. }
  assert (O0 : over3 c0 (stream_of k) = false).
  { unfold over3, replied. change (c_out c0) with (c_out c). change (c_gone c0) with (c_gone c). rewrite N2. destruct (as_plain _ _ _ S) as [-> _]. reflexivity. }
  split; [split|].
  - eapply base_say; eauto; [change (c_out c0) with (c_out c); rewrite N2, (cl_seen _ _ _ _ _ S4); reflexivity|exact (cl_fin _ _ _ _ _ S4)].
  - unfold side. change (c_server (with_out c0 m')) with (c_server c). rewrite Sv. destruct S as [P J O G N Q]. constructor; auto.
    + intros i q Le X. change (c_jobs (with_out c0 m')) with (c_jobs c) in X. change (c_in (with_out c0 m')) with (c_in c0). change (c_out (with_out c0 m')) with m'. change (c_name (with_out c0 m')) with (c_name c). change (c_out c0) with (c_out c) in S5. rewrite Li, S5.
      destruct (Nat.eqb_spec (stream_of i) (stream_of k)) as [E|E].
      * apply stream_inj in E. subst i. assert (q = j) as -> by congruence. eexists _,_. repeat (split; [reflexivity|]). exact S4.
      * assert (i <> k) by (intros ->; now apply E). apply J; [lia|exact X].
    + intros i l. change (c_jobs (with_out c0 m')) with (c_jobs c). change (c_in (with_out c0 m')) with (c_in c0). change (c_out (with_out c0 m')) with m'. change (c_out c0) with (c_out c) in S5. rewrite Li, S5.
      destruct (Nat.eqb_spec i (stream_of k)) as [->|E].
      * intros _. exists k. split; [lia|]. split; [|reflexivity]. apply nth_error_Some. congruence.
      * intros X. destruct (O _ _ X) as (q & Q1 & Q2). exists q. split; [lia|exact Q2].
    + intros i x X. change (c_got (with_out c0 m')) with (c_got c) in X. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Un)))))) in X. destruct X.
    + intros i l. change (c_in (with_out c0 m')) with (c_in c0). rewrite Li. destruct (i =? stream_of k); [intros [= <-]; discriminate|apply Q].
  - split; [|split; [destruct Un as (U1&U2&U3&U4&U5&U6&U7&U8); repeat (split; [assumption|]); apply Forall_app; split; [exact U8|repeat constructor]|repeat (split; [first [exact Sv|reflexivity]|])]].
    + unfold stillness. change (c_in (with_out c0 m')) with (enroll (c_in c) (stream_of k) (Reply (job_method j))). cbn [enroll m_lanes m_dec]. apply Forall_app. split; [exact St|]. constructor; [reflexivity|constructor].
    + apply quiet_send; [|reflexivity]. exact (proj2 (control_apart false _ Nu)).
Qed.
Lemma asks_right es : forall js k acts c, core es acts k c -> c_server c = false -> stillness c -> untouched c -> (forall i, nth_error (c_jobs c) (k + i) = nth_error js i) ->
  Forall (fun j => job3_ok (c_name c) j = true) js -> (Z.of_nat (k + length js) < 2 ^ 32)%Z ->
  exists c' a, each ask_one (combine (seq k (length js)) js) c = Goes c' a /\ core es (acts ++ a) (k + length js) c' /\ stillness c' /\ untouched c' /\ c_server c' = false /\ c_name c' = c_name c /\ c_jobs c' = c_jobs c /\ quiet false a.
Proof.
  induction js as [|j js IH]; intros k acts c K Sv St Un Nj Jk Rg; cbn [length seq combine each].
  - exists c,[]. rewrite app_nil_r, Nat.add_0_r. split; [reflexivity|]. split; [exact K|]. split; [exact St|]. split; [exact Un|]. repeat (split; [first [exact Sv|reflexivity]|]). reflexivity.
  - pose proof (Nj 0) as N0. rewrite Nat.add_0_r in N0. inversion Jk as [|? ? J1 J2]; subst. cbn [length] in Rg.
    destruct (ask_right _ _ _ _ _ K Sv St Un N0 J1 ltac:(lia)) as (c1 & a1 & E1 & K1 & S1 & U1 & V1 & M1 & B1 & Q1). rewrite E1. cbn [and_then].
    destruct (IH (S k) _ _ K1 V1 S1 U1) as (c2 & a2 & E2 & K2 & S2 & U2 & V2 & M2 & B2 & Q2).
    + intros i. rewrite B1. replace (S k + i) with (k + S i) by lia. apply Nj.
    + now rewrite M1.
    + lia.
    + rewrite E2. exists c2,(a1 ++ a2). split; [reflexivity|]. rewrite app_assoc. replace (k + S (length js)) with (S k + length js) by lia. split; [exact K2|]. split; [exact S2|]. split; [exact U2|].
      split; [exact V2|]. split; [congruence|]. split; [congruence|]. unfold quiet in *. now rewrite sent_app, Q1, Q2.
Qed.
Lemma untouched_channels es c : untouched c -> channels es c.
Proof.
  intros (U1 & U2 & U3 & U4 & U5 & _). constructor; rewrite ?U1, ?U2, ?U3, ?U5; auto; intros id [].
Qed.
Lemma finish_in c c' a : finish c = Goes c' a -> c_in c' = c_in c.
Proof. unfold finish. destruct (forallb _ _); now intros [= <- _]. Qed.
Theorem begin_right es c0 p : opened3 c0 -> (forall id, heard es id = []) -> exists c' a, begin3 c0 = Goes c' a /\ sound (es ++ [H3Begin p]) a c' /\ forth c0 c'.
Proof.
  intros Op H. assert (H' : forall id, heard (es ++ [H3Begin p]) id = []) by (intros id; now rewrite heard_snoc, H).
  assert (X : exists server name jobs, c0 = conn3_open server name jobs /\ (server = true /\ jobs = [] \/ server = false /\ Forall (fun j => job3_ok name j = true) jobs /\ (Z.of_nat (length jobs) < 2 ^ 32)%Z)).
  { destruct Op as [(name & ->)|(name & jobs & E)]; [exists true,name,[]; auto|]. unfold conn3_client in E. destruct (_ && _) eqn:J; [|discriminate]. injection E as <-. apply andb_true_iff in J as [J1 J2].
    exists false,name,jobs. split; [reflexivity|]. right. split; [reflexivity|]. split; [apply Forall_forall; intros j I; rewrite forallb_forall in J1; auto|now apply Z.ltb_lt]. }
  destruct X as (server & name & jobs & -> & Js). unfold begin3. cbn [and_then c_server conn3_open with_life c_jobs].
  set (c := with_life (conn3_open server name jobs) Running3). pose proof (greeted (es ++ [H3Begin p]) server name jobs H') as K. fold c in K.
  assert (Un : untouched c) by (repeat split; constructor). assert (St : stillness c) by constructor.
  destruct Js as [(-> & ->)|(-> & Jk & Rg)].
  - eexists _,_. split; [reflexivity|]. rewrite app_nil_r. split; [|repeat split; exists []; reflexivity]. fold c. constructor; auto.
    + split; [exact K|]. unfold side. cbn. constructor; try (now intros ? ? ?); [split; reflexivity|intros ? []|discriminate].
    + intros id l L. discriminate.
    + now apply untouched_channels.
    + reflexivity.
  - destruct (asks_right (es ++ [H3Begin p]) jobs 0 (greeting false) c) as (c1 & a1 & E1 & K1 & S1 & U1 & V1 & M1 & B1 & Q1); auto.
    { split; [exact K|]. unfold side. cbn. constructor; [split; reflexivity|intros; lia|intros ? ? [X|X]; discriminate|intros ? ? []|constructor|intros; discriminate]. }
    rewrite E1. cbn [and_then]. assert (R1 : c_life c1 = Running3) by apply U1.
    assert (Co : forall id, content1 c1 id).
    { intros id l L. rewrite V1. right. pose proof (proj2 K1) as S. unfold side in S. rewrite V1 in S. split.
      - unfold whole. destruct U1 as (_&_&_&_&_&_&_&U8). rewrite Forall_forall in U8. now rewrite (U8 _ (proj1 (lane_in _ _ _ L))).
      - unfold peer_cut. now rewrite (proj1 U1). }
    destruct (finish_right _ _ _ _ K1 R1 S1 Co) as (c2 & a2 & Fi & A1 & A2 & A3 & A4 & A5 & A6). pose proof A2 as [(E2 & E3 & E4 & E5 & E6 & E7 & E8) _ T]. rewrite Fi.
    assert (Lg : m_log (c_in c2) = []) by (rewrite (finish_in _ _ _ Fi); apply U1).
    eexists _,_. split; [reflexivity|]. change (H3Send (my_control false) my_hello false :: H3Send (my_decoder false) (vint 3) false :: a1 ++ a2) with (greeting false ++ a1 ++ a2). rewrite app_assoc.
    split; [|repeat split; [rewrite E2; exact V1|rewrite E3; exact M1|rewrite E4; exact B1|exists (m_log (c_in c2)); reflexivity]]. constructor; auto.
    + unfold count. rewrite E4, B1. exact A1.
    + eapply channels_same; [reflexivity|exact E5|exact E6|exact E7|exact T|]. now apply untouched_channels.
    + unfold lifeful. now rewrite E2, V1.
    + rewrite E2, V1, Lg in *. unfold quiet in *. now rewrite !sent_app, Q1, A4.
Qed.

(** ** Runs *)
Definition events3 (t : trace3) := map fst t.
Definition acts3 (t : trace3) := flat_map snd t.
Definition idle3 e := e = H3Leave \/ exists id, e = H3Cancel id.
Definition waiting (t : trace3) := acts3 t = [] /\ Forall idle3 (events3 t).
Definition alive c0 t c := (waiting t /\ c = c0) \/ (sound (events3 t) (acts3 t) c /\ c_life c = Running3 /\ forth c0 c).
(** Why a connection in state [c] stops on the event [e]. *)
Definition stopped c e w := match c_life c with
  | Waiting3 => w = Misused /\ (forall p, e = H3Begin p -> bytes_eqb p alpn_h3 = false) /\ ~ idle3 e /\ e <> H3Ends
  | _ => live_step c e = Stops w /\ e <> H3Ends end.
(** The four ways a run can look: under way, with a client that has every
    outcome, ended from outside, or given up.  After an end nothing is
    done any more. *)
Inductive course c0 : trace3 -> conn3 -> Prop :=
| CO_alive t c : alive c0 t c -> course c0 t c
| CO_done t c : sound (events3 t) (acts3 t) c -> c_life c = Finished3 -> forth c0 c -> course c0 t c
| CO_ended t c : alive c0 t c -> course c0 (t ++ [(H3Ends,lost c)]) (with_life c Finished3)
| CO_failed t c e w : alive c0 t c -> stopped c e w -> w <> Stuck -> course c0 (t ++ [(e,lost c ++ [H3Close (code3 w)])]) (with_life c (Failed3 w))
| CO_after t c e : course c0 t c -> (c_life c = Finished3 \/ exists w, c_life c = Failed3 w) -> course c0 (t ++ [(e,[])]) c.
Lemma events3_snoc t e a : events3 (t ++ [(e,a)]) = events3 t ++ [e]. Proof. unfold events3. now rewrite map_app. Qed.
Lemma acts3_snoc t e a : acts3 (t ++ [(e,a)]) = acts3 t ++ a. Proof. unfold acts3. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma waiting_quiet t id : waiting t -> heard (events3 t) id = [].
Proof. intros [_ F]. induction F as [|e es E _ IH]; [reflexivity|]. destruct E as [->|(j & ->)]; exact IH. Qed.
Theorem coursed c0 t c : opened3 c0 -> runs3 c0 t c -> course c0 t c.
Proof.
  intros Op R. assert (W0 : c_life c0 = Waiting3).
  { destruct Op as [(name & ->)|(name & jobs & E)]; [reflexivity|]. unfold conn3_client in E. destruct (_ && _); [|discriminate]. now injection E as <-. }
  induction R as [|t c e R IH]; [apply CO_alive; left; repeat split; constructor|].
  assert (Step : alive c0 t c -> course c0 (t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e))).
  { intros A. pose proof A as [[Wt ->]|(So & Rn & Fo)]; unfold conn3_did.
    - rewrite W0. destruct e as [p|d|id code|id code| | |id].
      + destruct (bytes_eqb p alpn_h3) eqn:P.
        * destruct (begin_right (events3 t) c0 p Op (fun id => waiting_quiet t id Wt)) as (c' & a & -> & S & F). cbn [fst snd].
          assert (S' : sound (events3 (t ++ [(H3Begin p,a)])) (acts3 (t ++ [(H3Begin p,a)])) c') by (rewrite events3_snoc, acts3_snoc, (proj1 Wt); exact S).
          pose proof (so_life _ _ _ S) as L. unfold lifeful in L. destruct (c_server c'); [apply CO_alive; right; auto|]. destruct (all_got c'); [now apply CO_done|apply CO_alive; right; auto].
        * apply (CO_failed c0 t c0 _ Misused A); [|discriminate]. unfold stopped. rewrite W0. split; [reflexivity|]. split; [intros q [= <-]; exact P|split; [now intros [|(? & ?)]|discriminate]].
      + apply (CO_failed c0 t c0 _ Misused A); [|discriminate]. unfold stopped. rewrite W0. repeat split; try discriminate; now intros [|(? & ?)].
      + apply (CO_failed c0 t c0 _ Misused A); [|discriminate]. unfold stopped. rewrite W0. repeat split; try discriminate; now intros [|(? & ?)].
      + apply (CO_failed c0 t c0 _ Misused A); [|discriminate]. unfold stopped. rewrite W0. repeat split; try discriminate; now intros [|(? & ?)].
      + apply CO_alive. left. split; [|reflexivity]. destruct Wt as [W1 W2]. split; [now rewrite acts3_snoc, W1|rewrite events3_snoc; apply Forall_app; split; [exact W2|repeat constructor]].
      + exact (CO_ended c0 t c0 A).
      + apply CO_alive. left. split; [|reflexivity]. destruct Wt as [W1 W2]. split; [now rewrite acts3_snoc, W1|rewrite events3_snoc; apply Forall_app; split; [exact W2|constructor; [right; eauto|constructor]]].
    - rewrite Rn. pose proof (live_right _ _ _ e So Rn) as L. assert (E : e = H3Ends \/ e <> H3Ends) by (destruct e; auto; right; discriminate). destruct E as [->|E]; [exact (CO_ended c0 t c A)|].
      replace (match e with H3Ends => (with_life c Finished3,lost c) | _ => match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end end)
        with (match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) by (destruct e; try reflexivity; contradiction).
      destruct (live_step c e) as [c' a|w] eqn:St; cbn [fst snd].
      + destruct L as [S F]. assert (S' : sound (events3 (t ++ [(e,a)])) (acts3 (t ++ [(e,a)])) c') by (rewrite events3_snoc, acts3_snoc; exact S). pose proof (forth_trans _ _ _ Fo F) as Fo'.
        pose proof (so_life _ _ _ S) as Lf. unfold lifeful in Lf. destruct (c_server c'); [apply CO_alive; right; auto|]. destruct (all_got c'); [now apply CO_done|apply CO_alive; right; auto].
      + apply (CO_failed c0 t c e w A); [|exact L]. unfold stopped. now rewrite Rn. }
  assert (Late : forall c1, course c0 t c1 -> (c_life c1 = Finished3 \/ exists w, c_life c1 = Failed3 w) -> c = c1 -> course c0 (t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e))).
  { intros c1 A B ->. unfold conn3_did. destruct B as [B|(w & B)]; rewrite B; apply CO_after; eauto. }
  inversion IH as [t1 c1 A E1 E2|t1 c1 A B D E1 E2|t1 c1 A E1 E2|t1 c1 e1 w A B D E1 E2|t1 c1 e1 A B E1 E2]; subst.
  - auto.
  - eapply Late; [exact IH|now left|reflexivity].
  - eapply Late; [exact IH|now left|reflexivity].
  - eapply Late; [exact IH|right; eexists; reflexivity|reflexivity].
  - eapply Late; [exact IH|exact B|reflexivity].
Qed.
(** This side never fails to read what it has written itself. *)
Theorem never_stuck c0 t c : opened3 c0 -> runs3 c0 t c -> c_life c <> Failed3 Stuck.
Proof.
  intros Op R. pose proof (coursed _ _ _ Op R) as H. clear R. induction H as [t c A|t c _ E _|t c A|t c e w A S N|t c e _ IH _].
  - destruct A as [[_ ->]|(_ & E & _)]; [|congruence]. destruct Op as [(name & ->)|(name & jobs & E)]; [discriminate|]. unfold conn3_client in E. destruct (_ && _); [|discriminate]. now injection E as <-.
  - congruence.
  - discriminate.
  - intros [= E]. now apply N.
  - exact IH.
Qed.
