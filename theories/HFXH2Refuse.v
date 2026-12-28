(** * HF-X-V, HFX-F11 to HFX-F14 (file HFXH2Refuse): what conformance
      looks at, and refusals that have their reason

    - [conforms_own], [behaves_own]: whether an end conforms, or behaves,
      is settled by its own events.  What the other end did, or meant,
      does not come into it;
    - [into_prefix], [refused_quiet]: the execution of HF-X-IV that comes
      from an independent one has the same beginnings; and after an end
      has refused it reads nothing more, and nothing more arrives there.
      Nothing is asked of GOAWAY for that;
    - [Justified]: a refusal with the reason that it gives.  [IRun] lets an
      end write down any reason; [honest] is an execution in which every
      refusal has it.  Of what stands next in the input there are four
      cases, and no two at once ([one_reason]);
    - [refused_for_limits]: when both ends conform, with the sizes of
      their own SETTINGS and GOAWAYs that do not go up, a refusal with its
      reason is of one kind: the reader's own limits;
    - [agreed_to_the_end]: whatever was refused, what was read before is
      what was said. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Tables HFXH2Accept HFXH2Into.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".
Local Abbreviation Free := HFHpack.arbitrary.

(** ** Conformance is of one end *)
Lemma own_said who t : isaid who (filter (by_ who) t) = isaid who t.
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [filter by_]; try exact IH; destruct (is_end who0 who) eqn:E; cbn; rewrite ?E; cbn; try (f_equal; exact IH); exact IH. Qed.
Lemma own_read who t : iread who (filter (by_ who) t) = iread who t.
Proof. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [filter by_]; try exact IH; destruct (is_end who0 who) eqn:E; cbn; rewrite ?E; cbn; try (f_equal; exact IH); exact IH. Qed.
Theorem conforms_own who t t' : filter (by_ who) t = filter (by_ who) t' -> (SenderConforms who t <-> SenderConforms who t') /\ (ReceiverConforms who t <-> ReceiverConforms who t').
Proof. intros E. unfold SenderConforms, ReceiverConforms. rewrite <- (own_said who t), <- (own_said who t'), <- (own_read who t), <- (own_read who t'), E. tauto. Qed.
Theorem behaves_own pol limit who t l : Behaves pol limit who t l <-> Behaves pol limit who (filter (by_ who) t) l.
Proof.
  revert l. induction t as [|e t IH] using rev_ind; intros l; [reflexivity|]. rewrite filter_app. cbn [filter]. destruct (by_ who e) eqn:E.
  - split; intros B; apply behaves_last in B as (l0 & B & D); apply IH in B; destruct e; try discriminate E; cbn [by_] in E; cbn [Did] in D; rewrite E in D; apply is_end_eq in E as ->;
      try (destruct D as (pc & k & c & q & -> & F & Sz & U & S & ->); econstructor; eassumption); subst l; constructor; exact B.
  - rewrite app_nil_r. split; intros B.
    + apply behaves_last in B as (l0 & B & D). apply IH in B. destruct e; cbn [by_] in E; cbn [Did] in D; try rewrite E in D; subst l; exact B.
    + apply Be_else; [apply IH; exact B|exact E].
Qed.

(** ** Before and after a refusal *)
Lemma refused_step s e s' who : IStep s e s' -> i_hears s who = false -> i_hears s' who = false /\ (forall b x k, e <> IRead who b x k) /\ (forall m, e <> IArrive (other who) m).
Proof.
  intros S H. destruct S as [w tx x P|w m P M L|w m P N M L|w tx x k P L F|w y P|w P|w c P N Q|w P]; cbn [i_hears]; (split; [unfold at_end; destruct (is_end who w); auto|]); split; intros; intros E; try discriminate E.
  - injection E as -> _. rewrite other_other in P. congruence.
  - injection E as -> _ _ _. congruence.
Qed.
Theorem refused_quiet t1 who y t2 s : IRun (t1 ++ IRefuse who y :: t2) s -> i_hears s who = false /\ iread who (t1 ++ IRefuse who y :: t2) = iread who t1 /\ forall m, ~ In (IArrive (other who) m) t2.
Proof.
  revert s. induction t2 as [|e t2 IH] using rev_ind; intros s R.
  - apply irun_last in R as (s0 & R & S). inversion S; subst. cbn [i_hears]. split; [apply at_here|]. split; [rewrite iread_app; cbn; apply app_nil_r|intros m []].
  - change (t1 ++ IRefuse who y :: t2 ++ [e]) with (t1 ++ (IRefuse who y :: t2) ++ [e]) in *. rewrite app_assoc in *. apply irun_last in R as (s0 & R & S). destruct (IH _ R) as (H & E & N). destruct (refused_step _ _ _ who S H) as (H' & N1 & N2).
    split; [exact H'|]. split.
    + rewrite iread_app, E. destruct e; cbn; rewrite ?app_nil_r; try reflexivity. destruct (is_end who0 who) eqn:W; [apply is_end_eq in W as ->; destruct (N1 _ _ _ eq_refl)|apply app_nil_r].
    + intros m I. apply in_app_or in I as [I|[->|[]]]; [exact (N m I)|exact (N2 m eq_refl)].
Qed.
(** The refusals left out, what is before is before, on both sides. *)
Theorem into_prefix pol limit big t1 t2 s L : (forall e, (limit e <= big)%Z) -> IRun (t1 ++ t2) s -> (forall e, Behaves (pol e) (limit e) e (t1 ++ t2) (L e)) ->
  exists h1 h2 w1 w, WRun Free big h1 w1 /\ WRun Free big (h1 ++ h2) w /\ map shape h1 = filter no_refusal t1 /\ map shape h2 = filter no_refusal t2.
Proof.
  intros W R B. destruct (into_run pol limit big W _ _ _ R B) as (h & w & Rh & E). rewrite filter_app in E. apply map_eq_app in E as (h1 & h2 & -> & E1 & E2). destruct (wrun_prefix _ _ _ _ _ Rh) as (w1 & R1). exists h1, h2, w1, w. auto.
Qed.

(** ** The reason of a refusal *)
(** What has arrived at an end and is not read. *)
Definition waiting (s : ist) who : bytes := skipn (i_took s who) (firstn (i_come s (other who)) (i_txt s (other who))).
(** At [l], with [x] in front of it; [K] is the size it applies at each
    frame that may be next. *)
Inductive Justified pol limit who (l : loc) (K : piece -> option N) (x : bytes) : refusal -> Prop :=
| Ju_frame : (forall b, exists f, HFH2Envelope.extract b x = HFH2Envelope.Error f) -> Justified pol limit who l K x NoFrame          (* no frame, however large one may be *)
| Ju_long b f : (forall g, HFH2Envelope.extract b x <> HFH2Envelope.Error g) -> HFH2Envelope.extract limit x = HFH2Envelope.Error f ->
    Justified pol limit who l K x TooMuch                                                                                            (* larger than this end takes *)
| Ju_fields pc r : HFH2Envelope.extract limit x = HFH2Envelope.Packet (pc_head pc) (pc_load pc) r -> understand Free pc (K pc) (l_in l) = None ->
    Justified pol limit who l K x NoFields                                                                                           (* no content or block, for a decoder without limits *)
| Ju_limits pc r : HFH2Envelope.extract limit x = HFH2Envelope.Packet (pc_head pc) (pc_load pc) r -> only_limits pol pc (K pc) (l_in l) -> Justified pol limit who l K x TooMuch
| Ju_stream pc r c m : HFH2Envelope.extract limit x = HFH2Envelope.Packet (pc_head pc) (pc_load pc) r -> understand pol pc (K pc) (l_in l) = Some (c, m) -> (forall kept q, ~ LearnsM who (l_peer l) m kept q) ->
    Justified pol limit who l K x NoStream.
(** The size depends on what kind of frame it is, not on how the piece is
    written. *)
Definition ByHead (K : piece -> option N) : Prop := forall p q, pc_head p = pc_head q -> K p = K q.
Lemma understand_same pol p q k c : pc_head p = pc_head q -> pc_load p = pc_load q -> understand pol p k c = understand pol q k c.
Proof. intros H L. unfold understand. rewrite H, L. reflexivity. Qed.
Theorem one_reason pol limit who l K x y y' : ByHead K -> Justified pol limit who l K x y -> Justified pol limit who l K x y' -> y = y'.
Proof.
  intros B J J'. destruct J as [F|b f N F|pc r E U|pc r E U|pc r c m E U S], J' as [F'|b' f' N' F'|pc' r' E' U'|pc' r' E' U'|pc' r' c' m' E' U' S']; try reflexivity; exfalso.
  all: try (destruct (F b') as (g & G); exact (N' _ G)); try (destruct (F' b) as (g & G); exact (N _ G)); try (destruct (F limit) as (g & G); congruence); try (destruct (F' limit) as (g & G); congruence); try congruence.
  all: rewrite E in E'; injection E' as H1 H2 _; assert (Q : forall p0, understand p0 pc (K pc) (l_in l) = understand p0 pc' (K pc') (l_in l)) by (intros p0; rewrite (B _ _ H1); apply understand_same; assumption).
  all: pose proof (understand_free pol pc' (K pc') (l_in l)) as Fr; unfold only_limits in *; rewrite !Q in U.
  - destruct U' as [_ U']. congruence.
  - apply Fr in U'. congruence.
  - destruct U as [_ U]. congruence.
  - destruct U as [U _]. congruence.
  - apply Fr in U. congruence.
  - destruct U' as [U' _]. congruence.
Qed.

(** ** Both ends conform, and keep the sizes *)
(** The size that [who] applies at the next frame it reads: that of the
    SETTINGS it has said, at the acknowledgement. *)
Definition due who (ro ri : list frame_rec) (pc : piece) : option N :=
  if is_ack pc then Some (size_after who (firstn (S (acks_in (map piece_of ri))) (settings_in (map piece_of ro)))) else None.
Record Punctual pol limit who (t : list iev) (l : loc) (ro ri : list frame_rec) : Prop := {
  pu_behaves : Behaves pol limit who t l;
  pu_out : Follows_ pol limit ro (isaid who t) (l_out l);
  pu_in : Follows_ pol limit ri (iread who t) (l_in l);
  pu_said : Sized (other who) (settings_in (map piece_of ri)) ro;     (* of what it writes: by what it has read *)
  pu_read : Sized who (settings_in (map piece_of ro)) ri;             (* of what it reads: by what it has written *)
  pu_top : Forall (fun r => sized (snd (fst r))) ro }.
Lemma due_head who ro ri : ByHead (due who ro ri).
Proof. intros p q H. unfold due, is_ack, is_settings. rewrite H. reflexivity. Qed.
Lemma extract_part b x y h pl r : HFH2Envelope.extract b (x ++ y) = HFH2Envelope.Packet h pl r -> forall g, HFH2Envelope.extract b x <> HFH2Envelope.Error g.
Proof.
  intros E g. destruct x as [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 [|x9 x]]]]]]]]]; try discriminate. cbn [app] in E. unfold HFH2Envelope.extract in *. destruct (HFH2Envelope.check _ _); [discriminate|]. destruct (length x <? _); discriminate.
Qed.
Lemma framed_here a b p y h pl r : framed a p -> HFH2Envelope.extract b (pc_text p ++ y) = HFH2Envelope.Packet h pl r -> h = pc_head p /\ pl = pc_load p /\ framed b p.
Proof.
  intros F E. assert (F' := F). unfold framed in F'. apply (extract_more _ _ y) in F'. cbn [app] in F'.
  assert (Q : h = pc_head p /\ pl = pc_load p) by (apply (extract_wide _ (Z.max a b)) in F'; [|lia]; apply (extract_wide _ (Z.max a b)) in E; [|lia]; rewrite F' in E; injection E; auto).
  destruct Q as [-> ->]. split; [reflexivity|]. split; [reflexivity|]. unfold framed in *. destruct (pc_text p) as [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 [|x9 x]]]]]]]]]; try discriminate.
  cbn [app] in E. unfold HFH2Envelope.extract in *. destruct (HFH2Envelope.check a _); [discriminate|]. destruct (HFH2Envelope.check b _); [discriminate|]. exact F.
Qed.
(** What waits is the beginning of what was said and not read. *)
Lemma waiting_next t s who : IRun t s -> exists z n, octets (isaid (other who) t) = octets (iread who t) ++ z /\ waiting s who = firstn n z /\ skipn (i_took s who) (i_txt s (other who)) = z.
Proof.
  intros R. pose proof (carried_there _ _ R) as C. destruct (ca_read _ _ _ (C who)) as (z & E). exists z, (i_come s (other who) - i_took s who). split; [exact E|].
  assert (S : skipn (i_took s who) (i_txt s (other who)) = z) by (rewrite (ca_txt _ _ _ (C (other who))), (ca_took _ _ _ (C who)), E, app_assoc, <- length_app, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  split; [|exact S]. unfold waiting. rewrite skipn_firstn_comm, S. reflexivity.
Qed.
Lemma skipn_at {A : Type} (l : list A) n x : nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
Proof. revert n. induction l as [|a l IH]; intros [|n] N; try discriminate; [injection N as ->; reflexivity|exact (IH _ N)]. Qed.
Theorem refused_for_limits pol limit big t s L ro ri who y : (forall e, (limit e <= big)%Z) -> IRun t s -> (forall e, Punctual (pol e) (limit e) e t (L e) (ro e) (ri e)) ->
  Descends (items_of (isaid (other who) t)) -> i_hears s who = true -> Justified (pol who) (limit who) who (L who) (due who (ro who) (ri who)) (waiting s who) y -> y = TooMuch.
Proof.
  intros W R P D H J. destruct (waiting_next _ _ who R) as (z & n & Ez & Ew & Es). rewrite Ew in J.
  pose proof (P who) as [_ Co Ci So Si _]. pose proof (P (other who)) as [_ Co' Ci' So' Si' To']. rewrite other_other in So'.
  destruct (same_cuts _ _ _ _ _ _ _ _ _ _ _ Ci Co' Ez) as [Cut _].
  assert (Fz : z = flat_map pc_text (skipn (length (ri who)) (map piece_of (ro (other who))))).
  { rewrite (follows_octets _ _ _ _ _ Co'), (follows_octets _ _ _ _ _ Ci) in Ez. rewrite <- (firstn_skipn (length (ri who)) (map piece_of (ro (other who)))), <- Cut, flat_map_app in Ez. apply app_inv_head in Ez. auto. }
  (* the frame that is next, if there is one *)
  assert (Nx : z = [] \/ exists pc k x r, nth_error (ro (other who)) (length (ri who)) = Some (pc, k, x) /\ z = pc_text pc ++ r /\ framed (limit (other who)) pc).
  { rewrite Fz. destruct (nth_error (ro (other who)) (length (ri who))) as [[[pc k] x]|] eqn:N.
    - right. exists pc, k, x. eexists. split; [reflexivity|]. split.
      + rewrite skipn_map, (skipn_at _ _ _ N). reflexivity.
      + apply (proj1 (Forall_forall _ _) (fo_framed _ _ _ _ _ Co')). apply (in_map piece_of _ (pc, k, x)). exact (nth_error_In _ _ N).
    - left. apply nth_error_None in N. rewrite skipn_all2 by (rewrite length_map; exact N). reflexivity. }
  assert (Pk : forall h pl r, HFH2Envelope.extract (limit who) (firstn n z) = HFH2Envelope.Packet h pl r -> exists pc k x, nth_error (ro (other who)) (length (ri who)) = Some (pc, k, x) /\ h = pc_head pc /\ pl = pc_load pc /\ framed (limit who) pc /\ firstn (length (pc_text pc)) z = pc_text pc).
  { intros h pl r E. apply (extract_more _ _ (skipn n z)) in E. rewrite firstn_skipn in E. destruct Nx as [->|(pc & k & x & r' & N & -> & F)]; [discriminate E|]. destruct (framed_here _ _ _ _ _ _ _ F E) as (-> & -> & F'). exists pc, k, x. repeat split; auto. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
  (* the size it applies is the writer's *)
  assert (Du : forall pc k x, nth_error (ro (other who)) (length (ri who)) = Some (pc, k, x) -> due who (ro who) (ri who) pc = k /\ sized k).
  { intros pc k x N. split; [|exact (proj1 (Forall_forall _ _) To' _ (nth_error_In _ _ N))].
    pose proof (same_sizes _ _ who _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Co' Ci Co Ci' So' Si) as [Q _]. specialize (So' _ _ _ _ N). rewrite <- Q in So'. unfold due. destruct (is_ack pc); [|auto]. destruct So' as [Lt ->]. do 2 f_equal.
    destruct (read_octets _ _ (other who) R) as (z' & E'). rewrite other_other in E'. destruct (same_cuts _ _ _ _ _ _ _ _ _ _ _ Ci' Co E') as [Cut' _].
    rewrite <- (firstn_skipn (length (ri (other who))) (map piece_of (ro who))), <- Cut', settings_app, firstn_app. replace (S _ - length (settings_in (map piece_of (ri (other who))))) with 0 by lia. cbn [firstn]. apply app_nil_r. }
  destruct J as [F|b f N F|pc r E U|pc r E U|pc r c m E U S]; try reflexivity; exfalso.
  - destruct Nx as [->|(pc & k & x & r' & _ & Ez' & F')]; [rewrite firstn_nil in F; destruct (F 0%Z) as (g & G); discriminate G|]. destruct (F (limit (other who))) as (g & G). unfold framed in F'. apply (extract_more _ _ r') in F'. rewrite <- Ez', <- (firstn_skipn n z) in F'. exact (extract_part _ _ _ _ _ _ F' _ G).
  - destruct (Pk _ _ _ E) as (pc' & k & x & N & H1 & H2 & _). destruct (Du _ _ _ N) as [Dk _]. rewrite (understand_same _ _ _ _ _ H1 H2), (due_head _ _ _ _ _ H1), Dk in U.
    destruct (next_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Co' Ci Co Ci' So' Si N) as [(d & V)|[_ V]]; [apply understand_free in V|]; congruence.
  - destruct (Pk _ _ _ E) as (pc' & k & x & N & H1 & H2 & F' & T). destruct (Du _ _ _ N) as [Dk Zk]. rewrite (understand_same _ _ _ _ _ H1 H2), (due_head _ _ _ _ _ H1), Dk in U.
    rewrite <- Es in T. destruct (no_stream_error pol limit big W _ _ L who pc' k c m R (fun e => pu_behaves _ _ _ _ _ _ _ (P e)) D H F' Zk T U) as (kept & q & Le). exact (S _ _ Le).
Qed.
(** ** What was read before is what was said *)
Theorem agreed_to_the_end t1 who y t2 s : IRun (t1 ++ IRefuse who y :: t2) s -> SenderConforms (other who) (t1 ++ IRefuse who y :: t2) -> ReceiverConforms who t1 ->
  let t := t1 ++ IRefuse who y :: t2 in iread who t = iread who t1 /\ iread who t = firstn (length (iread who t1)) (isaid (other who) t).
Proof.
  intros R S C t. destruct (refused_quiet _ _ _ _ _ R) as (_ & E & _). split; [exact E|]. rewrite <- E. apply (consistent _ _ _ R S). unfold ReceiverConforms in *. subst t. rewrite E. exact C.
Qed.
