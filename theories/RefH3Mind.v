(** Reading the request streams of one direction of an HTTP/3 connection.

    Both directions are read by the same functions: what the peer sends,
    and what this side sends as a prompt peer would take it.  The state is
    a QPACK decoder of HF ([HFQpackDecode.decoder]), the log of what it did
    ([HFH3Audit.log]) and one [lane] for each request stream.  A lane reads
    on as soon as octets come; a field section that refers to insertions
    that are not there yet halts its lane and no other (RFC 9204 §2.1.2).

    [held] is the invariant.  It ties each lane to its octets, its frames,
    its events and its entries in the log, so that the entries of HF about
    whole connections ([completed], [receiver_log]) can be read off. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Frames HFH3Transport HFH3Audit RefH3Message
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode.
From FvHttp Require HFInterimSeries.
Import ListNotations.

(** ** One request stream *)
Record lane := Lane {
  l_id : nat;
  l_dir : HFH3Frames.direction;
  l_seen : bytes;               (* the octets so far *)
  l_rest : bytes;               (* those that are not yet read *)
  l_fin : bool;                 (* the stream has ended *)
  l_quit : bool;                (* it is no longer read *)
  l_halt : option section;      (* a field section that has not been decoded *)
  l_frames : list frame;
  l_events : list event;
  l_items : list item;
  l_phase : phase }.
Definition new_lane id dir := Lane id dir [] [] false false None [] [] [] (Await []).

(** What is wrong with a request stream. *)
Inductive flaw3 :=
| Torn                  (* no frame, or one that the stream breaks off *)
| Misplaced             (* a frame that has no place on a request stream *)
| Promised              (* a promise, where no push was allowed *)
| Unreadable (b : bytes)(* no field section *)
| Overlong (b : bytes)  (* a field section, but with an integer or a string past the bounds [lim] *)
| Crowded               (* more blocked streams than were announced *)
| Undecodable           (* a field section that says what nothing stands for *)
| Disordered.           (* HEADERS and DATA in an order without a meaning *)

Definition taken_out d s := Decoder (resident_table d) (Nat.max (reported d) (ric s)) (match take_first (stream s) (pending d) with Some (_,r) => r | None => [] end) (allowance d).
Definition told_event l e p rest f := Lane (l_id l) (l_dir l) (l_seen l) rest (l_fin l) (l_quit l) (l_halt l) (l_frames l ++ [f]) (l_events l ++ [e]) (l_items l) p.
Definition halted l b s rest := Lane (l_id l) (l_dir l) (l_seen l) rest (l_fin l) (l_quit l) (Some s) (l_frames l ++ [FHeaders b]) (l_events l) (l_items l) (l_phase l).
Definition resumed l s fs p := Lane (l_id l) (l_dir l) (l_seen l) (l_rest l) (l_fin l) (l_quit l) None (l_frames l) (l_events l ++ [Headers fs]) (l_items l ++ [Item None s fs (acknowledge s)]) p.
Inductive bite := Still | Foul (f : flaw3) | Ate (d : decoder) (xs : log) (l : lane).
Definition tell d l e rest f := match step (l_dir l) (l_phase l) e with None => Foul Disordered | Some p => Ate d [] (told_event l e p rest f) end.
Definition chew1 who d l : bite :=
  if l_quit l then Still else
  match l_halt l with
  | Some s =>
      match decode_section (resident_table d) false s with
      | Wait => Still
      | Failed => Foul Undecodable
      | Decoded fs =>
          match step (l_dir l) (l_phase l) (Headers fs) with
          | None => Foul Disordered
          | Some p => Ate (taken_out d s) [(Local, Deliver s fs (acknowledge s))] (resumed l s fs p) end end
  | None =>
      match read_one (if l_fin l then Fin else Open) (l_rest l) with
      | FrameError => Foul Torn
      | Next f rest =>
          if placement who Requested f then
            match f with
            | FData b => tell d l (Data b) rest f
            | FUnknown _ _ => tell d l Unknown rest f
            | FHeaders b =>
                match parse_section lim (resident_table d) (l_id l) b with
                | None => Foul (match parse_section HFHpackWire.unlimited (resident_table d) (l_id l) b with None => Unreadable b | Some _ => Overlong b end)
                | Some s => match enqueue d s with None => Foul Crowded | Some d' => Ate d' [(Block (l_id l) None b, Begin s)] (halted l b s rest) end end
            | _ => Foul Promised end
          else Foul Misplaced
      | _ => Still end end.
Fixpoint chew fuel who d (xs : log) l : (decoder * log * lane) + flaw3 :=
  match fuel with
  | 0 => inl (d,xs,l)
  | S n => match chew1 who d l with Still => inl (d,xs,l) | Foul f => inr f | Ate d' ys l' => chew n who d' (xs ++ ys) l' end end.
Definition weight l := 2 * length (l_rest l) + match l_halt l with Some _ => 1 | None => 0 end.
(** Every lane as far as it goes. *)
Fixpoint sweep who d (xs : log) (past todo : list lane) : (decoder * log * list lane) + (nat * flaw3) :=
  match todo with
  | [] => inl (d,xs,past)
  | l :: t => match chew (S (weight l)) who d xs l with inl (d',xs',l') => sweep who d' xs' (past ++ [l']) t | inr f => inr (l_id l,f) end end.

Record mind := Mind { m_dec : decoder; m_log : log; m_lanes : list lane }.
Definition lane_of (ls : list lane) id := find (fun l => l_id l =? id) ls.
Definition change (ls : list lane) id (g : lane -> lane) := map (fun l => if l_id l =? id then g l else l) ls.
Definition poured data fin l := if l_fin l || l_quit l then l else Lane (l_id l) (l_dir l) (l_seen l ++ data) (l_rest l ++ data) fin (l_quit l) (l_halt l) (l_frames l) (l_events l) (l_items l) (l_phase l).
Definition left l := Lane (l_id l) (l_dir l) (l_seen l) (l_rest l) (l_fin l) true (l_halt l) (l_frames l) (l_events l) (l_items l) (l_phase l).
Definition swept who m := match sweep who (m_dec m) (m_log m) [] (m_lanes m) with inl (d,xs,ls) => inl (Mind d xs ls) | inr f => inr f end.
(** A new stream. *)
Definition enroll m id dir := Mind (m_dec m) (m_log m) (m_lanes m ++ [new_lane id dir]).
Definition pour m id data fin := Mind (m_dec m) (m_log m) (change (m_lanes m) id (poured data fin)).
(** Reading stops for good (RFC 9204 §2.2.2.2). *)
Definition cease m id := Mind (drop_stream (m_dec m) id) (m_log m ++ [(Local, Abandon id (Some (Cancel id)))]) (change (m_lanes m) id left).
(** One instruction of the peer's encoder. *)
Definition instructed m sid (wire rest : bytes) cmd t := Mind (Decoder t (reported (m_dec m)) (pending (m_dec m)) (allowance (m_dec m))) (m_log m ++ [(Update sid wire rest, Instruction cmd)]) (m_lanes m).
(** The insertions that no acknowledgment has told of (§4.4.3). *)
Definition owes_count d := reported d <? actual d.
Definition counted m := if owes_count (m_dec m) then
  Mind (Decoder (resident_table (m_dec m)) (actual (m_dec m)) (pending (m_dec m)) (allowance (m_dec m))) (m_log m ++ [(Local, Notify (catch_up (m_dec m)))]) (m_lanes m) else m.
(** What the log has to tell the peer's encoder. *)
Definition report1 (x : source * operation) : list feedback :=
  match snd x with Deliver _ _ (Some f) | Abandon _ (Some f) => [f] | Notify n => [Increment n] | _ => [] end.
Definition reports (xs : log) := flat_map report1 xs.

(** A stream that has ended and has been read to its end. *)
Definition whole l := l_fin l && negb (l_quit l) && match l_halt l, l_rest l with None, [] => true | _,_ => false end.

(** ** The invariant *)
Inductive framed : bytes -> list frame -> bytes -> Prop :=
| F_none x : framed x [] x
| F_next x f y fs z : read_one Open x = Next f y -> framed y fs z -> framed x (f :: fs) z.
(** The frames, their events, and for each HEADERS its entry in the log. *)
Inductive tells id (xs : log) : list frame -> list event -> list item -> Prop :=
| Te_none : tells id xs [] [] []
| Te_data b fs es its : tells id xs fs es its -> tells id xs (fs ++ [FData b]) (es ++ [Data b]) its
| Te_other ty pl fs es its : tells id xs fs es its -> tells id xs (fs ++ [FUnknown ty pl]) (es ++ [Unknown]) its
| Te_fields b s h fs es its : tells id xs fs es its -> In (Block id None b, Begin s) xs -> tells id xs (fs ++ [FHeaders b]) (es ++ [Headers h]) (its ++ [Item None s h (acknowledge s)]).
Definition mine id (l : list section) := filter (fun s => stream s =? id) l.
Definition waits l := match l_halt l with Some s => [s] | None => [] end.
Record lane_ok d (xs : log) l : Prop := {
  lo_id : identifiers AtClient Bidi (l_id l);
  lo_framed : framed (l_seen l) (l_frames l) (l_rest l);
  lo_tells : exists fs, tells (l_id l) xs fs (l_events l) (l_items l) /\
    match l_halt l with None => l_frames l = fs | Some s => stream s = l_id l /\ exists b, l_frames l = fs ++ [FHeaders b] /\ In (Block (l_id l) None b, Begin s) xs end;
  lo_scan : scan (l_dir l) (l_events l) = Some (l_phase l);
  lo_came : arrivals (l_id l) xs = map (fun x => (promise x,compressed x)) (l_items l) ++ map (pair None) (waits l);
  lo_gave : deliveries (l_id l) xs = map (fun x => (compressed x,decoded x,notice x)) (l_items l);
  lo_pending : mine (l_id l) (pending d) = if l_quit l then [] else waits l;
  lo_quit : l_quit l = false -> forall f, ~ In (Local, Abandon (l_id l) f) xs }.
Record held who seen d0 d xs ls : Prop := {
  he_trace : trace lim who seen d0 xs d;
  he_lanes : Forall (lane_ok d xs) ls;
  he_apart : NoDup (map l_id ls);
  he_known : forall s, In s (pending d) -> In (stream s) (map l_id ls);
  he_only : forall id, ~ In id (map l_id ls) -> arrivals id xs = [] /\ deliveries id xs = [] /\ forall f, ~ In (Local, Abandon id f) xs }.
Definition minded who seen d0 m := held who seen d0 (m_dec m) (m_log m) (m_lanes m).

(** ** The log grows at its end *)
Lemma trace_snoc who seen d0 xs d src op d' : trace lim who seen d0 xs d -> observed lim who seen d src op d' ->
  (forall id f src, In (src, Abandon id f) xs -> ~ on_id id op) -> trace lim who seen d0 (xs ++ [(src,op)]) d'.
Proof.
  intros T O. induction T as [d|d s o n tail final H F T IH]; intros A.
  - cbn [app]. eapply more; [exact O|intros; constructor|constructor].
  - cbn [app]. eapply more; [exact H| |apply IH; [exact O|intros id f src0 I; apply (A id f src0); now right]].
    intros id f ->. apply Forall_app. split; [exact (F _ _ eq_refl)|]. constructor; [|constructor]. cbn [snd]. apply (A id f s). now left.
Qed.
Lemma trace_more who seen more_ d0 xs d : trace lim who seen d0 xs d -> trace lim who (more_ ++ seen) d0 xs d.
Proof.
  induction 1 as [|d s o n tail final [H1 H2] F T IH]; [constructor|]. eapply more; [split; [exact H1|]|exact F|exact IH].
  assert (Ty : forall id k, typed who seen id k -> typed who (more_ ++ seen) id k) by (intros id k [A B]; split; [exact A|apply in_or_app; now right]).
  assert (Ca : forall id, carrier who seen id -> carrier who (more_ ++ seen) id) by (intros id [A|[A B]]; [now left|right; auto]).
  destruct s as [id p w|id w r|], o; auto; try (destruct H2 as (A & B & C); split; [auto|split; [exact B|exact C]]). destruct H2 as [A B]. auto.
Qed.
Lemma held_more who seen more_ d0 d xs ls : held who seen d0 d xs ls -> held who (more_ ++ seen) d0 d xs ls.
Proof. intros [A B C D E]. constructor; auto. now apply trace_more. Qed.

Lemma arrivals_app id a b : arrivals id (a ++ b) = arrivals id a ++ arrivals id b. Proof. apply flat_map_app. Qed.
Lemma deliveries_app id a b : deliveries id (a ++ b) = deliveries id a ++ deliveries id b. Proof. apply flat_map_app. Qed.
Lemma tells_more id xs ys fs es its : tells id xs fs es its -> tells id (xs ++ ys) fs es its.
Proof. induction 1; [constructor|now constructor|now constructor|constructor; [exact IHtells|apply in_or_app; now left]]. Qed.
Lemma framed_snoc x fs y f z : framed x fs y -> read_one Open y = Next f z -> framed x (fs ++ [f]) z.
Proof. induction 1; intros R; cbn [app]; [econstructor; [exact R|constructor]|econstructor; eauto]. Qed.
Lemma next_open e x f y : read_one e x = Next f y -> read_one Open x = Next f y.
Proof. unfold read_one. destruct (envelope x) as [[r z]|]; [auto|]. destruct e; [auto|destruct x; discriminate|discriminate]. Qed.
Lemma framed_more x fs y w : framed x fs y -> framed (x ++ w) fs (y ++ w).
Proof.
  induction 1 as [|x f y fs z R F IH]; [constructor|]. econstructor; [|exact IH].
  unfold read_one in *. destruct (envelope x) as [[r y']|] eqn:E; [|discriminate]. rewrite (HFInterimSeries.suffix3 _ _ _ w E). destruct (decode r); [|discriminate]. now injection R as -> ->.
Qed.
Lemma scan_snoc d es p e q : scan d es = Some p -> step d p e = Some q -> scan d (es ++ [e]) = Some q.
Proof. unfold scan. intros A B. rewrite resume, A. cbn [consume]. now rewrite B. Qed.
Lemma tells_assembly id xs fs es its : tells id xs fs es its -> assembly nopush its es.
Proof.
  assert (G : forall its es x tail, assembly nopush its es -> assembly nopush x tail -> assembly nopush (its ++ x) (es ++ tail)).
  { induction 1; intros H2; cbn [app]; try (now constructor); auto. all: econstructor; eauto. }
  induction 1; [constructor| | |]; [rewrite <- (app_nil_r its); apply G; [assumption|repeat constructor]..|]. apply G; [assumption|]. constructor; [reflexivity|constructor].
Qed.
Lemma mine_app id a b : mine id (a ++ b) = mine id a ++ mine id b. Proof. apply filter_app. Qed.
Lemma mine_take id : forall l s r, take_first id l = Some (s,r) -> mine id l = s :: mine id r /\ (forall j, j <> id -> mine j r = mine j l) /\ incl r l /\ In s l /\ stream s = id.
Proof.
  induction l as [|x l IH]; intros s r; cbn [take_first]; [discriminate|]. destruct (stream x =? id) eqn:E.
  - intros [= <- <-]. pose proof E as E'. apply Nat.eqb_eq in E'. unfold mine. cbn [filter]. rewrite E. repeat split; [|intros z I; now right|now left|exact E'].
    intros j N. destruct (Nat.eqb_spec (stream x) j); [congruence|reflexivity].
  - destruct (take_first id l) as [[t u]|]; [|discriminate]. cbn [option_map fst snd]. intros [= -> <-]. destruct (IH _ _ eq_refl) as (A & B & C & D & F).
    unfold mine in *. cbn [filter]. rewrite E. split; [exact A|]. split; [|split; [|split; [now right|exact F]]].
    + intros j N. destruct (stream x =? j); [f_equal|]; now apply B.
    + intros z [->|I]; [now left|right; auto].
Qed.
Lemma mine_first id l s : mine id l = [s] -> exists r, take_first id l = Some (s,r).
Proof.
  induction l as [|x l IH]; [discriminate|]. unfold mine in *. cbn [filter take_first]. destruct (stream x =? id); [intros [= -> _]; eauto|].
  intros H. destruct (IH H) as [r ->]. cbn. eauto.
Qed.
Lemma mine_in id l s : In s l -> stream s = id -> In s (mine id l).
Proof. intros I E. apply filter_In. split; [exact I|now apply Nat.eqb_eq]. Qed.
Lemma parsed_stream t id b s : parse_section lim t id b = Some s -> stream s = id.
Proof.
  intros P. unfold parse_section in P. destruct (number lim 8 b) as [[n [|c xs]]|]; try discriminate. destruct (reconstruct _ _ _); [|discriminate].
  destruct (number lim 7 (c :: xs)) as [[delta rest]|]; [|discriminate]. destruct (section_base _ _ _); [|discriminate]. destruct (read_lines _ _ _); [|discriminate]. now injection P as <-.
Qed.

(** Another lane sees nothing of an operation on this one. *)
Lemma lane_apart d d' xs ys l : lane_ok d xs l -> arrivals (l_id l) ys = [] -> deliveries (l_id l) ys = [] -> mine (l_id l) (pending d') = mine (l_id l) (pending d) ->
  (forall f, ~ In (Local, Abandon (l_id l) f) ys) -> lane_ok d' (xs ++ ys) l.
Proof.
  intros [A B (fs & C1 & C2) D E F G H] Y1 Y2 P N. constructor; auto.
  - exists fs. split; [now apply tells_more|]. destruct (l_halt l) as [s|]; [|exact C2]. destruct C2 as (S & b & C2 & C3). split; [exact S|]. exists b. split; [exact C2|]. apply in_or_app. now left.
  - now rewrite arrivals_app, Y1, app_nil_r.
  - now rewrite deliveries_app, Y2, app_nil_r.
  - now rewrite P.
  - intros Q f I. apply in_app_or in I as [I|I]; [exact (H Q f I)|exact (N f I)].
Qed.
Lemma others who seen d0 d xs a l b l' d' ys :
  held who seen d0 d xs (a ++ l :: b) -> l_id l' = l_id l -> lane_ok d' (xs ++ ys) l' ->
  trace lim who seen d0 (xs ++ ys) d' ->
  (forall j, j <> l_id l -> arrivals j ys = [] /\ deliveries j ys = [] /\ mine j (pending d') = mine j (pending d) /\ forall f, ~ In (Local, Abandon j f) ys) ->
  (forall s, In s (pending d') -> In s (pending d) \/ stream s = l_id l) ->
  held who seen d0 d' (xs ++ ys) (a ++ l' :: b).
Proof.
  intros [H1 H2 H3 H4 H5] I L T O K. assert (M : map l_id (a ++ l' :: b) = map l_id (a ++ l :: b)) by (rewrite !map_app; cbn [map]; now rewrite I).
  assert (Q : forall x, In x (a ++ b) -> l_id x <> l_id l).
  { intros x Ix E. rewrite map_app in H3. cbn [map] in H3. apply NoDup_remove_2 in H3. apply H3. rewrite <- E, <- map_app. now apply in_map. }
  assert (G : forall x, In x (a ++ b) -> lane_ok d xs x -> lane_ok d' (xs ++ ys) x) by (intros x Ix Lx; destruct (O _ (Q _ Ix)) as (O1 & O2 & O3 & O4); now apply lane_apart with d).
  apply Forall_app in H2 as [Fa Fb]. inversion Fb as [|? ? _ Fb']; subst. rewrite Forall_forall in Fa, Fb'.
  constructor; rewrite ?M; auto.
  - apply Forall_app. split; [|constructor; [exact L|]]; apply Forall_forall; intros x Ix; apply G; auto; apply in_or_app; auto.
  - intros s Is. destruct (K _ Is) as [J|J]; [auto|]. rewrite J, map_app. apply in_or_app. right. now left.
  - intros id N. destruct (H5 _ N) as (N1 & N2 & N3). assert (D : id <> l_id l) by (intros ->; apply N; rewrite map_app; apply in_or_app; right; now left).
    destruct (O _ D) as (O1 & O2 & _ & O4). rewrite arrivals_app, deliveries_app, N1, N2, O1, O2. repeat split. intros f J. apply in_app_or in J as [J|J]; [exact (N3 f J)|exact (O4 f J)].
Qed.

(** ** Each step keeps it *)
Theorem chew1_held who seen d0 d xs a l b d' ys l' : held who seen d0 d xs (a ++ l :: b) -> chew1 who d l = Ate d' ys l' ->
  held who seen d0 d' (xs ++ ys) (a ++ l' :: b) /\ l_id l' = l_id l /\ l_dir l' = l_dir l /\ l_fin l' = l_fin l /\ l_quit l' = l_quit l /\ l_seen l' = l_seen l /\ weight l' < weight l /\ resident_table d' = resident_table d.
Proof.
  intros H. pose proof (he_lanes _ _ _ _ _ _ H) as Fl. apply Forall_app in Fl as [_ Fl]. pose proof (Forall_inv Fl) as [A B (fs & C1 & C2) D E F G Q]. clear Fl.
  unfold chew1. destruct (l_quit l) eqn:Qu; [discriminate|]. specialize (Q eq_refl).
  assert (NoAb : forall op, (forall id, id <> l_id l -> ~ on_id id op) -> forall id f src0, In (src0, Abandon id f) xs -> ~ on_id id op).
  { intros op X id f src0 I O. destruct (Nat.eq_dec id (l_id l)) as [->|N]; [|exact (X _ N O)].
    assert (Ls : src0 = Local).
    { pose proof (he_trace _ _ _ _ _ _ H) as T. clear -T I. induction T as [|? ? ? ? ? ? O _ T IH]; [destruct I|]. destruct I as [E|I]; [|auto]. injection E as -> ->. destruct O as [_ O]. destruct src0; auto; contradiction. }
    subst src0. exact (Q f I). }
  destruct (l_halt l) as [s|] eqn:Hl.
  - destruct C2 as (S & b0 & C2 & C3). destruct (decode_section _ _ _) as [| |h] eqn:De; try discriminate. destruct (step _ _ _) as [p|] eqn:St; [|discriminate]. intros [= <- <- <-].
    unfold waits in *. rewrite Hl in E, G. destruct (mine_first _ _ _ G) as [r Tk]. destruct (mine_take _ _ _ _ Tk) as (M1 & M2 & M3 & M4 & _).
    assert (D' : taken_out d s = Decoder (resident_table d) (Nat.max (reported d) (ric s)) r (allowance d)) by (unfold taken_out; now rewrite S, Tk).
    assert (Mr : mine (l_id l) r = []) by (rewrite G in M1; now injection M1 as <-).
    split; [|do 5 (split; [first [reflexivity|exact Qu]|]); split; [unfold weight; rewrite Hl; cbn [resumed l_rest l_halt]; lia|reflexivity]].
    apply others with (l := l) (d := d); auto; rewrite ?D'.
    + constructor; cbn [l_id l_dir l_seen l_frames l_rest l_fin l_quit l_halt l_events l_items l_phase resumed waits]; auto.
      * exists (l_frames l). split; [|reflexivity]. rewrite C2. constructor; [now apply tells_more|apply in_or_app; now left].
      * now apply scan_snoc with (l_phase l).
      * rewrite arrivals_app, E, !app_nil_r, map_app. reflexivity.
      * rewrite deliveries_app, F, map_app. unfold deliveries. cbn [flat_map snd]. now rewrite S, Nat.eqb_refl.
      * unfold waits. cbn [l_halt]. now rewrite Qu.
      * intros _ f I. apply in_app_or in I as [I|[I|[]]]; [exact (Q f I)|discriminate].
    + apply trace_snoc with d; [exact (he_trace _ _ _ _ _ _ H)| |].
      * split; [|exact I]. apply deliver with false; [now rewrite S|exact De].
      * apply NoAb. cbn [on_id]. intros id N1 E1. congruence.
    + intros j N. unfold arrivals, deliveries. cbn [flat_map snd app pending]. rewrite S, (proj2 (Nat.eqb_neq _ _)) by congruence. repeat split; [now apply M2|]. intros f [I|[]]; discriminate.
    + cbn [pending]. intros x I. left. now apply M3.
  - destruct (read_one _ _) as [| | | |f rest] eqn:R; try discriminate. apply next_open in R.
    pose proof (exact_next _ _ _ _ R) as (_ & _ & _ & Sh). subst fs.
    destruct (placement _ _ _) eqn:Pl; [|discriminate].
    assert (Keep : forall e, (tells (l_id l) xs (l_frames l ++ [f]) (l_events l ++ [e]) (l_items l)) -> tell d l e rest f = Ate d' ys l' ->
      held who seen d0 d' (xs ++ ys) (a ++ l' :: b) /\ l_id l' = l_id l /\ l_dir l' = l_dir l /\ l_fin l' = l_fin l /\ l_quit l' = false /\ l_seen l' = l_seen l /\ weight l' < weight l /\ resident_table d' = resident_table d).
    { intros e Te. unfold tell. destruct (step _ _ _) as [p|] eqn:St; [|discriminate]. intros [= <- <- <-].
      split; [|do 5 (split; [first [reflexivity|exact Qu]|]); split; [unfold weight; rewrite Hl; cbn [told_event l_rest l_halt]; rewrite Hl; lia|reflexivity]]. apply others with (l := l) (d := d); [exact H|reflexivity| |rewrite app_nil_r; exact (he_trace _ _ _ _ _ _ H)|intros j _; repeat split; intros ? []|auto].
      rewrite app_nil_r. constructor; cbn [l_id l_dir l_seen l_frames l_rest l_fin l_quit l_halt l_events l_items l_phase told_event]; auto.
      - now apply framed_snoc with (l_rest l).
      - exists (l_frames l ++ [f]). rewrite Hl. auto.
      - now apply scan_snoc with (l_phase l). 
      - unfold waits in *. now rewrite Qu. }
    destruct f; try discriminate; [apply (Keep (Data data)); now apply Te_data| |apply (Keep Unknown); now apply Te_other].
    destruct (parse_section _ _ _ _) as [s|] eqn:P; [|discriminate]. destruct (enqueue d s) as [d1|] eqn:En; [|discriminate]. intros [= <- <- <-].
    pose proof (parsed_stream _ _ _ _ P) as S. pose proof En as En'. unfold enqueue in En'. destruct (_ <=? _) in En'; [|discriminate]. injection En' as En'.
    split; [|do 5 (split; [first [reflexivity|exact Qu]|]); split; [unfold weight; rewrite Hl; cbn [halted l_rest l_halt]; lia|now subst d1]]. unfold waits in E, G. rewrite Hl in E, G.
    apply others with (l := l) (d := d); auto.
    + constructor; cbn [l_id l_dir l_seen l_frames l_rest l_fin l_quit l_halt l_events l_items l_phase halted]; auto.
      * now apply framed_snoc with (l_rest l).
      * exists (l_frames l). split; [now apply tells_more|]. split; [exact S|]. exists block. split; [reflexivity|]. apply in_or_app. right. now left.
      * rewrite arrivals_app, E. unfold arrivals, waits. cbn [flat_map l_halt halted map app]. rewrite Nat.eqb_refl. now rewrite app_nil_r.
      * rewrite deliveries_app, F. unfold deliveries. cbn [flat_map snd]. now rewrite app_nil_r.
      * rewrite Qu. subst d1. cbn [pending]. rewrite mine_app, G. unfold mine, waits. cbn [filter l_halt halted app]. now rewrite S, Nat.eqb_refl.
      * intros _ f I. apply in_app_or in I as [I|[I|[]]]; [exact (Q f I)|discriminate].
    + apply trace_snoc with d; [exact (he_trace _ _ _ _ _ _ H)| |].
      * split; [now constructor|]. split; [now left|]. split; [discriminate|]. split; [exact P|now constructor].
      * apply NoAb. cbn [on_id]. intros id N1 E1. congruence.
    + intros j N. unfold arrivals, deliveries. cbn [flat_map snd app]. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. subst d1. cbn [pending]. rewrite mine_app. unfold mine at 2. cbn [filter].
      rewrite S, (proj2 (Nat.eqb_neq _ _)), !app_nil_r by congruence. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros f [I|[]]; discriminate.
    + subst d1. cbn [pending]. intros x I. apply in_app_or in I as [I|[<-|[]]]; auto.
Qed.

Lemma chew_held who seen d0 a b : forall fuel d xs l d' xs' l', held who seen d0 d xs (a ++ l :: b) -> chew fuel who d xs l = inl (d',xs',l') ->
  held who seen d0 d' xs' (a ++ l' :: b) /\ l_id l' = l_id l /\ l_dir l' = l_dir l /\ l_fin l' = l_fin l /\ l_quit l' = l_quit l /\ l_seen l' = l_seen l /\ resident_table d' = resident_table d /\
  (exists ys, xs' = xs ++ ys) /\ (weight l < fuel -> chew1 who d' l' = Still).
Proof.
  induction fuel as [|n IH]; intros d xs l d' xs' l' H; cbn [chew].
  - intros [= <- <- <-]. split; [exact H|]. do 6 (split; [reflexivity|]). split; [exists []; now rewrite app_nil_r|lia].
  - destruct (chew1 who d l) as [|f|d1 ys l1] eqn:C; [|discriminate|].
    + intros [= <- <- <-]. split; [exact H|]. do 6 (split; [reflexivity|]). split; [exists []; now rewrite app_nil_r|auto].
    + destruct (chew1_held _ _ _ _ _ _ _ _ _ _ _ H C) as (H1 & A1 & A2 & A3 & A4 & A5 & A6 & A7). intros E.
      destruct (IH _ _ _ _ _ _ H1 E) as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & (zs & B7) & B8).
      split; [exact B0|]. do 6 (split; [congruence|]). split; [exists (ys ++ zs); now rewrite B7, app_assoc|]. intros L. apply B8. lia.
Qed.
(** [Still] is a matter of the lane and of the table. *)
Lemma still_table who d d' l : resident_table d' = resident_table d -> chew1 who d l = Still -> chew1 who d' l = Still.
Proof.
  intros T. unfold chew1. rewrite T. destruct (l_quit l); [auto|]. destruct (l_halt l) as [s|]; [destruct (decode_section _ _ _); try discriminate; [auto|]; destruct (step _ _ _); discriminate|].
  destruct (read_one _ _) as [| | | |f rest]; auto; try discriminate. destruct (placement _ _ _); [|discriminate]. destruct f; try discriminate; try (unfold tell; destruct (step _ _ _); discriminate).
  destruct (parse_section _ _ _ _) as [s|]; [|discriminate]. destruct (enqueue d s); discriminate.
Qed.
Definition same_stream l l' := l_id l' = l_id l /\ l_dir l' = l_dir l /\ l_fin l' = l_fin l /\ l_quit l' = l_quit l /\ l_seen l' = l_seen l.
Lemma sweep_held who seen d0 : forall todo d xs past d' xs' ls, held who seen d0 d xs (past ++ todo) -> sweep who d xs past todo = inl (d',xs',ls) ->
  held who seen d0 d' xs' ls /\ resident_table d' = resident_table d /\ (exists ys, xs' = xs ++ ys) /\
  (exists new, ls = past ++ new /\ Forall2 same_stream todo new /\ Forall (fun l => chew1 who d' l = Still) new).
Proof.
  induction todo as [|l todo IH]; intros d xs past d' xs' ls H; cbn [sweep].
  - intros [= <- <- <-]. rewrite app_nil_r in H. split; [exact H|]. split; [reflexivity|]. split; [exists []; now rewrite app_nil_r|]. exists []. now rewrite app_nil_r.
  - destruct (chew _ _ _ _ _) as [[[d1 xs1] l1]|] eqn:C; [|discriminate]. intros E.
    destruct (chew_held _ _ _ _ _ _ _ _ _ _ _ _ H C) as (H1 & A1 & A2 & A3 & A4 & A5 & A6 & (ys & A7) & A8).
    change (l1 :: todo) with ([l1] ++ todo) in H1. rewrite app_assoc in H1.
    destruct (IH _ _ _ _ _ _ H1 E) as (B0 & B1 & (zs & B2) & new & B3 & B4 & B5).
    split; [exact B0|]. split; [congruence|]. split; [exists (ys ++ zs); now rewrite B2, A7, app_assoc|]. exists (l1 :: new).
    split; [now rewrite B3, <- app_assoc|]. split; [constructor; [repeat split; assumption|exact B4]|]. constructor; [|exact B5].
    apply still_table with d1; [exact B1|apply A8; lia].
Qed.

(** ** The other operations *)
Lemma change_ids ls id g : (forall l, l_id (g l) = l_id l) -> map l_id (change ls id g) = map l_id ls.
Proof. intros G. unfold change. rewrite map_map. apply map_ext. intros l. destruct (_ =? _); [apply G|reflexivity]. Qed.
Theorem enroll_held who seen d0 m id dir : minded who seen d0 m -> identifiers AtClient Bidi id -> ~ In id (map l_id (m_lanes m)) -> minded who seen d0 (enroll m id dir).
Proof.
  intros [A B C D E] I N. destruct (E _ N) as (E1 & E2 & E3).
  constructor; cbn [enroll m_dec m_log m_lanes]; auto.
  - apply Forall_app. split; [exact B|]. constructor; [|constructor]. constructor; cbn; auto.
    + constructor.
    + exists []. split; [constructor|reflexivity].
    + destruct (mine id (pending (m_dec m))) as [|s r] eqn:M; [reflexivity|]. assert (Is : In s (mine id (pending (m_dec m)))) by (rewrite M; now left).
      apply filter_In in Is as [Is Es]. apply Nat.eqb_eq in Es. destruct N. rewrite <- Es. now apply D.
  - rewrite map_app. apply NoDup_app; [exact C|repeat constructor; intros []|]. intros x X [<-|[]]. exact (N X).
  - intros s Is. rewrite map_app. apply in_or_app. left. auto.
  - intros j J. rewrite map_app in J. apply E. intros X. apply J, in_or_app. now left.
Qed.
Lemma poured_ok d xs data fin l : lane_ok d xs l -> lane_ok d xs (poured data fin l).
Proof.
  unfold poured. destruct (l_fin l || l_quit l); [auto|]. intros [A B C D E F G Q]. constructor; auto. cbn [l_seen l_frames l_rest]. now apply framed_more.
Qed.
Theorem pour_held who seen d0 m id data fin : minded who seen d0 m -> minded who seen d0 (pour m id data fin).
Proof.
  intros [A B C D E]. assert (M : map l_id (change (m_lanes m) id (poured data fin)) = map l_id (m_lanes m)) by (apply change_ids; intros l; unfold poured; now destruct (_ || _)).
  constructor; cbn [pour m_dec m_log m_lanes]; rewrite ?M; auto. unfold change. apply Forall_map. eapply Forall_impl; [|exact B].
  intros l L. destruct (_ =? _); [now apply poured_ok|exact L].
Qed.
Lemma dropped_mine id j l : mine j (remove_stream id l) = if j =? id then [] else mine j l.
Proof.
  unfold mine, remove_stream. induction l as [|s l IH]; cbn [filter]; [now destruct (j =? id)|].
  destruct (Nat.eqb_spec (stream s) id) as [E|N]; cbn [negb filter].
  - rewrite IH. destruct (Nat.eqb_spec j id) as [->|N]; [reflexivity|]. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity.
  - rewrite IH. destruct (Nat.eqb_spec j id) as [->|N']; [now rewrite (proj2 (Nat.eqb_neq _ _) N)|reflexivity].
Qed.
Theorem cease_held who seen d0 m id : minded who seen d0 m -> In id (map l_id (m_lanes m)) -> identifiers AtClient Bidi id ->
  (forall l, In l (m_lanes m) -> l_id l = id -> l_quit l = false) -> minded who seen d0 (cease m id).
Proof.
  intros [A B C D E] I Nu Q. assert (M : map l_id (change (m_lanes m) id left) = map l_id (m_lanes m)) by (now apply change_ids).
  assert (Q' : forall f, ~ In (Local, Abandon id f) (m_log m)).
  { apply in_map_iff in I as (l & El & I). rewrite Forall_forall in B. specialize (B _ I). subst id. apply (lo_quit _ _ _ B). exact (Q _ I eq_refl). }
  constructor; cbn [cease m_dec m_log m_lanes]; rewrite ?M; auto.
  - apply trace_snoc with (m_dec m); [exact A| |].
    + split; [|now left]. apply (abandon (m_dec m) id (Some (Cancel id))). now left.
    + intros j f src J O. cbn [on_id] in O. subst j. assert (src = Local) as ->; [|exact (Q' f J)].
      clear -A J. induction A as [|? ? ? ? ? ? O _ T IH]; [destruct J|]. destruct J as [X|J]; [|auto]. injection X as -> ->. destruct O as [_ O]. destruct src; auto; contradiction.
  - unfold change. apply Forall_map. eapply Forall_impl; [|exact B]. intros l L. destruct (Nat.eqb_spec (l_id l) id) as [El|N].
    + destruct L as [L1 L2 (fs & L3 & L3') L4 L5 L6 L7 L8]. constructor; cbn [l_id l_dir l_seen l_frames l_rest l_fin l_quit l_halt l_events l_items l_phase left]; auto; try discriminate.
      * exists fs. split; [now apply tells_more|]. destruct (l_halt l); [|exact L3']. destruct L3' as (S & b & L3' & L3''). split; [exact S|]. exists b. split; [exact L3'|]. apply in_or_app. now left.
      * rewrite arrivals_app, L5. unfold arrivals. cbn [flat_map]. rewrite app_nil_r. reflexivity.
      * rewrite deliveries_app, L6. unfold deliveries. cbn [flat_map snd]. now rewrite app_nil_r.
      * cbn [pending drop_stream]. now rewrite dropped_mine, El, Nat.eqb_refl.
    + apply lane_apart with (m_dec m); auto.
      * cbn [pending drop_stream]. now rewrite dropped_mine, (proj2 (Nat.eqb_neq _ _) N).
      * intros f [X|[]]. injection X as X _. congruence.
  - intros s Is. apply D. exact (proj1 (proj1 (remove_spec _ _ _) Is)).
  - intros j J. destruct (E _ J) as (E1 & E2 & E3). rewrite arrivals_app, deliveries_app, E1, E2. repeat split. intros f X. apply in_app_or in X as [X|[X|[]]]; [exact (E3 f X)|]. injection X as X _. subst j. contradiction.
Qed.
Lemma apart_held who seen d0 m src op d' : minded who seen d0 m -> observed lim who seen (m_dec m) src op d' -> pending d' = pending (m_dec m) ->
  match op with Instruction _ | Notify _ => True | _ => False end -> minded who seen d0 (Mind d' (m_log m ++ [(src,op)]) (m_lanes m)).
Proof.
  intros [A B C D E] O P K. assert (Z : forall id, arrivals id [(src,op)] = [] /\ deliveries id [(src,op)] = [] /\ forall f, ~ In (Local, Abandon id f) [(src,op)]).
  { intros id. destruct op; try contradiction; repeat split; try (intros f [X|[]]; discriminate); destruct src; reflexivity. }
  constructor; cbn [m_dec m_log m_lanes]; rewrite ?P; auto.
  - apply trace_snoc with (m_dec m); [exact A|exact O|]. intros id f s _ X. destruct op; contradiction.
  - eapply Forall_impl; [|exact B]. intros l L. destruct (Z (l_id l)) as (Z1 & Z2 & Z3). apply lane_apart with (m_dec m); auto. now rewrite P.
  - intros id N. destruct (E _ N) as (E1 & E2 & E3), (Z id) as (Z1 & Z2 & Z3). rewrite arrivals_app, deliveries_app, E1, E2, Z1, Z2. repeat split.
    intros f X. apply in_app_or in X as [X|X]; [exact (E3 f X)|exact (Z3 f X)].
Qed.
Theorem instructed_held who seen d0 m sid wire rest cmd t : minded who seen d0 m -> typed who seen sid HFH3Control.Encoder ->
  read_instruction lim wire = Some (cmd,rest) -> apply_instruction (resident_table (m_dec m)) cmd = Some t -> minded who seen d0 (instructed m sid wire rest cmd t).
Proof. intros H T R Ap. apply apart_held; [exact H| |reflexivity|exact I]. split; [now constructor|auto]. Qed.
Theorem counted_held who seen d0 m : minded who seen d0 m -> minded who seen d0 (counted m).
Proof.
  unfold counted, owes_count. destruct (_ <? _) eqn:L; [|auto]. apply Nat.ltb_lt in L. intros H. apply apart_held; [exact H| |reflexivity|exact I].
  split; [exact (proj1 (increment_generated _ [] L))|exact I].
Qed.
Theorem swept_held who seen d0 m m' : minded who seen d0 m -> swept who m = inl m' -> minded who seen d0 m' /\ resident_table (m_dec m') = resident_table (m_dec m) /\
  (exists ys, m_log m' = m_log m ++ ys) /\ Forall2 same_stream (m_lanes m) (m_lanes m') /\ Forall (fun l => chew1 who (m_dec m') l = Still) (m_lanes m').
Proof.
  unfold swept. intros H. destruct (sweep _ _ _ _ _) as [[[d xs] ls]|] eqn:E; [|discriminate]. intros [= <-].
  destruct (sweep_held who seen d0 _ _ _ [] _ _ _ H E) as (A & B & C & new & D1 & D2 & D3). cbn [Datatypes.app] in D1. subst ls. split; [exact A|]. auto.
Qed.
Theorem mind_begins who seen d0 : pending d0 = [] -> minded who seen d0 (Mind d0 [] []).
Proof. intros P. constructor; cbn [m_dec m_log m_lanes map]; [constructor|constructor|constructor|rewrite P; intros s []|].
  intros id _. split; [reflexivity|]. split; [reflexivity|]. intros f []. Qed.

(** ** A stream that has been read to its end *)
Theorem whole_completed who seen d0 m l : minded who seen d0 m -> In l (m_lanes m) -> whole l = true ->
  completed (l_id l) (m_log m) (m_dec m) nopush (l_events l) /\ framed (l_seen l) (l_frames l) [] /\ scan (l_dir l) (l_events l) = Some (l_phase l).
Proof.
  intros [_ B _ _ _] I W. rewrite Forall_forall in B. destruct (B _ I) as [_ L2 (fs & L3 & L3') L4 L5 L6 L7 L8].
  unfold whole in W. rewrite !andb_true_iff, negb_true_iff in W. destruct W as [[_ Q] W]. rewrite Q in L7. unfold waits in *. destruct (l_halt l); [discriminate|]. destruct (l_rest l); [|discriminate]. subst fs.
  split; [|auto]. split; [|split; [exact (L8 Q)|]].
  - intros s Is Es. pose proof (mine_in _ _ _ Is Es) as X. now rewrite L7 in X.
  - exists (l_items l). split; [split; [now rewrite L5, app_nil_r|exact L6]|]. exact (tells_assembly _ _ _ _ _ L3).
Qed.
