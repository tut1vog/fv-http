(** * IV983 to IV985, the part of the protocol (file DeltaGrow): one
      connection with a response that is still being generated

    [DeltaDuo] and [DeltaShut] let an execution of HF-X go on along the
    counts of a connection.  There a response is generated at once.  Here
    the execution is one of [HXGrow.IRun], where a response is begun
    ([IStart]), grows ([IAppend]) and is finished or given up.

    A state of [IRun] with a response under way is compared with the state
    that the same connection would have if the rest of the response were
    some [u] ([Tr]).  [u] is no event and is chosen in the proof only; it
    can be chosen again at each step ([gr_choose]).

    No implementation is mentioned.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Mono Server SpRun Response RRole HFContext HFClientRead HFOctets HFServerRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QAFrame QARead QABound QAPace.
From FvHttp Require Import QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXGrow HXGrowStd HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaDuo DeltaShut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** From the state with the rest to the state without it *)
Lemma app_front {A : Type} (a b v w : list A) : a ++ b = v ++ w -> len v <= len a -> exists x, a = v ++ x /\ w = x ++ b.
Proof.
  revert a. induction v as [|y v IH]; intros a E L; [exists a; split; [reflexivity|symmetry; exact E]|]. destruct a as [|z a]; [cbn in L; lia|]. injection E as -> E. destruct (IH a E ltac:(cbn in L; lia)) as (x & -> & ->). exists x. auto.
Qed.
Section Step.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Lemma unfill_step op u k s e b' : gives e = false -> (forall v, e = HX (XsWrite v) -> len v <= len (s_left s)) -> HStep hd g c d (k, fill op u s) e b' -> exists k' s', b' = (k', fill op u s') /\ HStep hd g c d (k, s) e (k', s').
Proof.
  intros G Lv S. destruct e as [e|x cl f|i h a]; [|discriminate G|].
  - destruct S as (E & S). pose proof (gstep_facts _ _ _ _ _ _ S) as (-> & _). unfold GStep, ruled in *. unfold fill in *.
    destruct (op_place op) as [en|q0 l] eqn:P; destruct e; try discriminate G; try discriminate E; cbn [fst snd] in *.
    all: try (match type of S with context [xapply ?e _] => exists (fst (xapply e (k, s))), (snd (xapply e (k, s))) end; split; [reflexivity|]; split; [reflexivity|]; destruct S as (S & S1 & _); split; [exact S|split; [exact S1|reflexivity]]; fail).
    all: try (match type of S with context [xapply ?e _] => exists (fst (xapply e (k, s))), (snd (xapply e (k, s))) end; split; [reflexivity|]; split; [reflexivity|]; destruct S as ((S & S1 & S2) & _ & S3); split; [split; [exact S|split; [exact S1|exact S2]]|split; [reflexivity|exact S3]]; fail).
    all: destruct S as ((S1 & B & F) & _ & (u0 & L)); cbn in B, F, L; destruct (app_front _ _ _ _ L (Lv _ eq_refl)) as (u1 & L1 & ->).
    all: match type of G with gives (HX ?e) = _ => exists k, (sapply e s) end; split; [unfold xapply; cbn; rewrite L1, <- app_assoc, !(skipn_cut _ _ _ eq_refl); reflexivity|].
    all: split; [reflexivity|]; split; [split; [|split; [exact B|exact F]]|split; [reflexivity|exists u1; exact L1]].
    all: cbn in S1 |- *; split; [exists u1; exact L1|exact (proj2 S1)].
  - destruct S as (-> & S). exists k, s. split; [reflexivity|]. split; [reflexivity|]. exact S.
Qed.
Inductive HPath : cconn * sconn -> list hev -> cconn * sconn -> Prop :=
| HP_here b : HPath b [] b
| HP_step b e b1 l b' : HStep hd g c d b e b1 -> HPath b1 l b' -> HPath b (e :: l) b'.
Lemma path_snoc b l b1 e b' : HPath b l b1 -> HStep hd g c d b1 e b' -> HPath b (l ++ [e]) b'.
Proof. induction 1 as [b|b e0 b2 l b1 S _ IH]; intros S'; [econstructor; [exact S'|constructor]|]. cbn. econstructor; [exact S|exact (IH S')]. Qed.
Lemma path_out b l b' : HPath b l b' -> len (s_out (snd b)) <= len (s_out (snd b')).
Proof. induction 1 as [b|b e b1 l b' S _ IH]; [lia|]. destruct (step_text _ _ _ _ _ _ _ S) as (E & _). rewrite E, length_app in IH. lia. Qed.
Lemma carry_idle t b l b' : HPath b l b' -> IRun hd g c d t (mkIst b Idle) -> IRun hd g c d (t ++ map IEv l) (mkIst b' Idle).
Proof.
  intros P. revert t. induction P as [b|b e b1 l b' S _ IH]; intros t R; [cbn; rewrite app_nil_r; exact R|]. cbn [map]. change (IEv e :: map IEv l) with ([IEv e] ++ map IEv l). rewrite app_assoc. apply IH. econstructor; [exact R|]. constructor; [exact I|exact S].
Qed.
Definition quiet (x : gen) (e : hev) : Prop := gives e = false /\ (forall op, x = Open op -> closes e = false).
Lemma quiet_goes x e : x <> Idle -> quiet x e -> Goes x e.
Proof. intros N (A & B). destruct x; cbn; [contradiction|split; [exact A|exact (B _ eq_refl)]|exact A]. Qed.
Lemma no_made e : gives e = false -> mades ToClient (strip [e]) = [].
Proof. destruct e as [e| |]; [destruct e|..]; intros G; try discriminate G; reflexivity. Qed.
Lemma carry_under x op u k l b' : x = Open op \/ x = Stopped op -> forall t s, HPath (k, fill op u s) l b' -> Forall (quiet x) l -> len (s_out (snd b')) <= len (s_out s) + len (s_left s) ->
  IRun hd g c d t (mkIst (k, s) x) -> exists k' s', b' = (k', fill op u s') /\ IRun hd g c d (t ++ map IEv l) (mkIst (k', s') x).
Proof.
  intros X. revert k. induction l as [|e l IH]; intros k t s P Q L R.
  - inversion P; subst. exists k, s. cbn. rewrite app_nil_r. auto.
  - inversion P as [|b0 e0 b1 l0 b0' S P']; subst. inversion Q as [|e0 l0 Q1 Q2]; subst.
    assert (Lw : forall v, e = HX (XsWrite v) -> len v <= len (s_left s)).
    { intros v ->. pose proof (path_out _ _ _ P') as Lo. destruct (step_text _ _ _ _ _ _ _ S) as (E & _). rewrite E, length_app in Lo. replace (s_out (snd (k, fill op u s))) with (s_out s) in Lo by (unfold fill; destruct (op_place op); reflexivity). cbn in Lo. rewrite app_nil_r in Lo. lia. }
    destruct (unfill_step _ _ _ _ _ _ (proj1 Q1) Lw S) as (k1 & s1 & -> & S1). destruct (step_text _ _ _ _ _ _ _ S1) as (_ & E2). cbn [snd] in E2. rewrite (no_made _ (proj1 Q1)) in E2. cbn in E2. rewrite app_nil_r in E2. apply (f_equal (@len _)) in E2. rewrite !length_app in E2.
    cbn [map]. change (IEv e :: map IEv l) with ([IEv e] ++ map IEv l). rewrite app_assoc. apply (IH k1 _ s1 P' Q2); [lia|]. econstructor; [exact R|]. constructor; [|exact S1]. apply quiet_goes; [|exact Q1]. destruct X as [->| ->]; discriminate.
Qed.
End Step.

Section Conn.
Variables (hr : hrule) (cd : ccfg) (sd : scfg).
Local Abbreviation IR := (IRun hr (ghf cd sd) cd sd).
Local Abbreviation HS := (HStep hr (ghf cd sd) cd sd).
Local Abbreviation Path := (HPath hr (ghf cd sd) cd sd).
Lemma path_there l b : XRun cd sd l b -> forall l' b', XRun cd sd (l ++ l') b' -> exists h, Path b h b' /\ strip h = l'.
Proof.
  intros R. induction l' as [|e l' IH] using rev_ind; intros b' R'.
  - rewrite app_nil_r in R'. pose proof (xrun_state _ _ _ _ R) as E1. pose proof (xrun_state _ _ _ _ R') as E2. exists []. split; [replace b' with b by congruence; constructor|reflexivity].
  - rewrite app_assoc in R'. inversion R' as [E|t0 b0 e0 b1 R0 S E]; [destruct (l ++ l'); discriminate E|]. apply app_inj_tail in E as [-> ->]. destruct (IH _ R0) as (h & P & Eh).
    assert (G : GStep (ghf cd sd) cd sd b0 e b').
    { apply gstep_std, rstep_write, rstep_std, step_std; [|exact S]. exact (run_kept _ _ _ _ _ (proj2 (run_std _ _ _ _) R0)). }
    destruct (is_early e) eqn:Ee.
    + destruct e; try discriminate Ee. pose proof G as ((_ & _ & q & M & _) & _). exists (h ++ [HEarly g cl (negb (interim (rsp_status (ri_rsp g))))]). rewrite strip_app, Eh. split; [|reflexivity]. eapply path_snoc; [exact P|]. split; [exact G|]. exists q. split; [exact M|]. reflexivity.
    + exists (h ++ [HX e]). rewrite strip_app, Eh. split; [|reflexivity]. eapply path_snoc; [exact P|]. split; assumption.
Qed.

(** ** The state that it comes to with [u] for the rest *)
Definition Tr (x : gen) (u : bytes) (t : list iev) (B : cconn * sconn) : Prop := exists b, IR t (mkIst b x) /\ Left (ghf cd sd) x u /\ filled (mkIst b x) u = B.
Lemma tr_run x u t B : Tr x u t B -> exists l, HRun hr (ghf cd sd) cd sd l B /\ Like t (under x) u l.
Proof. intros (b & R & L & <-). exact (grow_back _ _ _ _ _ _ _ R L). Qed.
Lemma tr_on x u t B l h B' : Tr x u t B -> XRun cd sd l B -> Path B h B' -> x = Idle \/ Forall (quiet x) h /\ len (s_out (snd B')) + len u <= len (s_out (snd B)) + len (s_left (snd B)) -> Tr x u (t ++ map IEv h) B'.
Proof.
  intros (b & R & L & E) _ P D. destruct x as [|op|op].
  - cbn in E. subst b. exists B'. split; [eapply carry_idle; eassumption|auto].
  - destruct D as [D|(Q & Lo)]; [discriminate D|]. destruct b as [k s]. cbn in E. subst B. destruct (carry_under hr _ _ _ (Open op) op u k h B' (or_introl eq_refl) t s P Q) as (k' & s' & -> & R'); [|exact R|exists (k', s'); auto].
    unfold fill in Lo at 1 2. destruct (op_place op); cbn [snd s_out s_left] in Lo; rewrite length_app in Lo; lia.
  - destruct D as [D|(Q & Lo)]; [discriminate D|]. destruct b as [k s]. cbn in E. subst B. destruct (carry_under hr _ _ _ (Stopped op) op u k h B' (or_intror eq_refl) t s P Q) as (k' & s' & -> & R'); [|exact R|exists (k', s'); auto].
    unfold fill in Lo at 1 2. destruct (op_place op); cbn [snd s_out s_left] in Lo; rewrite length_app in Lo; lia.
Qed.
End Conn.

(** ** What was begun, taken, generated and read *)
Section Lists.
Variables (qs : list (request * bytes)) (es : list itm).
Record Notes (x : gen) (u : bytes) (t : list iev) (m k g r : nat) : Prop := mkNotes {
  nt_begun : begun (strip (iothers t)) = map (qi_ qs) (num (firstn m qs));
  nt_takes : takes (strip (iothers t)) = map (tk_ qs) (num (firstn k qs));
  nt_gens : igens t ++ map (fun op => op_inst op u) (under x) = map (ri_ es) (num (firstn g es));
  nt_reads : reads_in (strip (iothers t)) = map (rd_ es) (num (firstn r es)) }.
End Lists.
Lemma others_same {A : Type} (f : xev -> list A) l : (forall e, gives (HX e) = true -> f e = []) -> flat_map f (strip (others l)) = flat_map f (strip l).
Proof.
  intros H. induction l as [|e l IH]; [reflexivity|]. change (e :: l) with ([e] ++ l). rewrite others_app, !strip_app, !flat_map_app, IH. f_equal. unfold others. cbn [filter]. destruct (gives e) eqn:G; [|reflexivity].
  cbn. destruct e as [e|y cl b|i h a]; [cbn; rewrite (H e G); reflexivity|cbn; rewrite (H (XsEarly y cl) eq_refl); reflexivity|discriminate G].
Qed.
Lemma ob l : begun (strip (others l)) = begun (strip l). Proof. apply others_same. intros e G. destruct e; try discriminate G; reflexivity. Qed.
Lemma ot l : takes (strip (others l)) = takes (strip l). Proof. apply others_same. intros e G. destruct e; try discriminate G; reflexivity. Qed.
Lemma ord l : reads_in (strip (others l)) = reads_in (strip l). Proof. apply others_same. intros e G. destruct e; try discriminate G; reflexivity. Qed.
Lemma tells_from qs es x u t l m k g r : Like t (under x) u l -> Notes qs es x u t m k g r -> Tells qs es (strip l) m k g r.
Proof. intros [A B _] [N1 N2 N3 N4]. rewrite <- A in *. rewrite ob in N1. rewrite ot in N2. rewrite ord in N4. rewrite <- B in N3. repeat split; assumption. Qed.
Lemma ievs_others h : flat_map ev_h (map IEv h) = h.
Proof. induction h as [|e h IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma igens_evs h : igens (map IEv h) = gens (strip h).
Proof. induction h as [|e h IH]; [reflexivity|]. change (e :: h) with ([e] ++ h). rewrite map_app, strip_app. unfold igens, gens in *. rewrite !flat_map_app, IH. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma notes_on qs es x u t l h m k g r m' k' g' r' : Like t (under x) u l -> Notes qs es x u t m k g r -> x = Idle \/ gens (strip h) = [] -> Tells qs es (strip l ++ strip h) m' k' g' r' -> Notes qs es x u (t ++ map IEv h) m' k' g' r'.
Proof.
  intros [A B _] [N1 N2 N3 N4] G (T1 & T2 & T3 & T4). unfold begun, takes, gens, reads_in in *. rewrite !flat_map_app in *.
  assert (E : iothers (t ++ map IEv h) = others l ++ others h) by (rewrite iothers_app, <- A; f_equal; unfold iothers; now rewrite ievs_others).
  split; unfold begun, takes, reads_in; rewrite ?E, ?strip_app, ?flat_map_app.
  - change (begun (strip (others l)) ++ begun (strip (others h)) = map (qi_ qs) (num (firstn m' qs))). rewrite !ob. exact T1.
  - change (takes (strip (others l)) ++ takes (strip (others h)) = map (tk_ qs) (num (firstn k' qs))). rewrite !ot. exact T2.
  - rewrite <- T3, B. unfold igens at 1. rewrite flat_map_app. change (flat_map ev_igens (map IEv h)) with (igens (map IEv h)). rewrite igens_evs. unfold gens. destruct G as [->|G]; [cbn; now rewrite !app_nil_r|rewrite G, !app_nil_r; reflexivity].
  - change (reads_in (strip (others l)) ++ reads_in (strip (others h)) = map (rd_ es) (num (firstn r' es))). rewrite !ord. exact T4.
Qed.
(** No other kinds of event. *)
Definition Mild (t : list iev) : Prop := Forall mild (strip (iothers t)).
Lemma mild_from hr g c d t x u l b : Like t (under x) u l -> Mild t -> HRun hr g c d l b -> s_write (snd b) = WOpen \/ s_write (snd b) = WLast -> Forall mild (strip l).
Proof.
  intros [A _ _] M R W. unfold Mild in M. rewrite <- A in M. clear A.
  assert (N : forall i gs, In (HX (XsSwitch i gs)) l -> False).
  { intros i gs I. enough (X : s_write (snd b) = WSwitched \/ s_write (snd b) = WShut \/ s_write (snd b) = WGone) by (destruct W as [W|W]; rewrite W in X; destruct X as [X|[X|X]]; discriminate X).
    clear W M. induction R as [|l b e b' R IH S]; [destruct I|]. apply in_app_or in I as [I|[->|[]]].
    - specialize (IH I). destruct e as [e|y cl f|j h a].
      + destruct S as (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). unfold GStep, ruled in S. destruct e; try discriminate E; cbn in S |- *; auto.
        destruct S as ((_ & X & _) & _). rewrite X in IH. destruct IH as [Q|[Q|Q]]; discriminate Q.
      + destruct S as (S & _). unfold GStep, ruled in S. destruct S as ((_ & X & _) & _). rewrite X in IH. destruct IH as [Q|[Q|Q]]; discriminate Q.
      + destruct S as (-> & _). exact IH.
    - destruct S as (_ & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). left. reflexivity. }
  clear R W. induction l as [|e l IH]; [constructor|]. change (e :: l) with ([e] ++ l) in *. rewrite others_app, strip_app in M. rewrite strip_app. apply Forall_app in M as (M1 & M2). apply Forall_app. split; [|apply IH; [exact M2|intros i gs I; exact (N i gs (in_or_app _ _ _ (or_intror I)))]].
  unfold others in M1. cbn [filter] in M1. destruct (gives e) eqn:G; [|exact M1]. destruct e as [e|y cl f|i h a]; [|repeat constructor|discriminate G]. destruct e as [| | | | | | | | | | | | | | |i gs cl|i gs| | | |]; try discriminate G; try (repeat constructor; fail). exfalso. exact (N i gs (or_introl eq_refl)).
Qed.
Lemma mild_on t h : Mild t -> Forall mild (strip h) -> Mild (t ++ map IEv h).
Proof.
  unfold Mild. intros M H. rewrite iothers_app, strip_app. apply Forall_app. split; [exact M|]. unfold iothers. rewrite ievs_others. clear M. induction h as [|e h IH]; [constructor|]. change (e :: h) with ([e] ++ h) in *. rewrite strip_app in H. apply Forall_app in H as (H1 & H2). rewrite others_app, strip_app. apply Forall_app. split; [|exact (IH H2)].
  unfold others. cbn [filter]. destruct (gives e); [constructor|exact H1].
Qed.
(** Nothing is given and nothing closes, when the counts say so. *)
Lemma path_quiet hr g c d b h b' x : HPath hr g c d b h b' -> gens (strip h) = [] -> s_done (snd b') <= s_done (snd b) -> Forall mild (strip h) -> Forall (quiet x) h.
Proof.
  assert (Up : forall b h b', HPath hr g c d b h b' -> s_done (snd b) <= s_done (snd b')).
  { induction 1 as [|b0 e b1 l b2 S _ IH]; [lia|]. refine (Nat.le_trans _ _ _ _ IH). destruct e as [e|y cl f|i a z]; [destruct S as (_ & S)|destruct S as (S & _)|destruct S as (-> & _); lia]; destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _); [destruct e|]; cbn; lia. }
  induction 1 as [|b0 e b1 l b2 S P IH]; intros G D M; [constructor|]. change (e :: l) with ([e] ++ l) in G, M. rewrite strip_app in G, M. unfold gens in *. rewrite flat_map_app in G. apply app_eq_nil in G as (G1 & G2). apply Forall_app in M as (M1 & M2). pose proof (Up _ _ _ P) as U1.
  destruct e as [e|y cl f|i a z].
  - destruct S as (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). inversion M1 as [|? ? Me _]; subst. constructor.
    + destruct e; try discriminate E; try (destruct Me; fail); split; try reflexivity. exfalso. cbn in U1. lia.
    + apply IH; [exact G2| |exact M2]. destruct e; try (cbn in U1 |- *; lia).
  - discriminate G1.
  - destruct S as (-> & _). constructor; [split; reflexivity|]. apply IH; assumption.
Qed.
Lemma path_shut hr g c d b h b' op : HPath hr g c d b h b' -> s_write (snd b) = WShut \/ s_write (snd b) = WGone -> Forall (quiet (Stopped op)) h.
Proof.
  induction 1 as [|b0 e b1 l b2 S P IH]; intros W; [constructor|].
  assert (X : gives e = false /\ (s_write (snd b1) = WShut \/ s_write (snd b1) = WGone)).
  { destruct e as [e|y cl f|i a z].
    - destruct S as (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). unfold GStep, ruled in S. destruct e; try discriminate E; cbn in S |- *; auto; exfalso; destruct S as ((_ & X & _) & _); rewrite X in W; destruct W as [Q|Q]; discriminate Q.
    - exfalso. destruct S as (S & _). unfold GStep, ruled in S. destruct S as ((_ & X & _) & _). rewrite X in W. destruct W as [Q|Q]; discriminate Q.
    - destruct S as (-> & _). auto. }
  destruct X as (X1 & X2). constructor; [split; [exact X1|discriminate]|exact (IH X2)].
Qed.
Lemma path_done hr g c d b h b' x : HPath hr g c d b h b' -> Forall (quiet x) h -> s_done (snd b') = s_done (snd b).
Proof.
  induction 1 as [|b0 e b1 l b2 S P IH]; intros Q; [reflexivity|]. inversion Q as [|? ? (Q1 & _) Q2]; subst. rewrite (IH Q2). destruct e as [e|y cl f|i a z]; [|discriminate Q1|destruct S as (-> & _); reflexivity].
  destruct S as (_ & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). destruct e; try discriminate Q1; reflexivity.
Qed.

Lemma right_evs t h : Forall Right (flat_map starts t) -> Forall Right (flat_map starts (t ++ map IEv h)).
Proof. intros R. rewrite flat_map_app. apply Forall_app. split; [exact R|]. induction h; [constructor|assumption]. Qed.
(** ** One connection, along its counts *)
Section Duo.
Variables (hr : hrule) (cd : ccfg) (sd : scfg) (qs : list (request * bytes)) (hd : request * bytes -> nat).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (Lv : k_lv sd = Must) (Hq : Asks sd qs hd).
Local Abbreviation TR := (Tr hr cd sd).
Local Abbreviation GR0 := (ghf cd sd).
(** The state of the count [n], when the server has closed ([sh]) and the
    client has seen that ([ce]). *)
Definition Stt (es : list itm) (sh ce : bool) (m d : nat) (n : duo) : cconn * sconn :=
  let k := kst qs es m (u_sent n) (u_ar n) (u_rd n) in let s := sst qs es (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n) in if sh then (kend ce k, shs s) else (k, s).
(** [GrowAt es x u t sh ce n m d]: the execution [t], with [x] under way,
    would with [u] for the rest have the state of the count [n] for the
    responses [es], and these requests and responses are in it. *)
Record GrowAt (es : list itm) (x : gen) (u : bytes) (t : list iev) (sh ce : bool) (n : duo) (m d : nat) : Prop := mkGrowAt {
  ga_state : TR x u t (Stt es sh ce m d n);
  ga_inv : Inv qs es hd m (u_sent n) (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n) (u_ar n) (u_rd n);
  ga_notes : Notes qs es x u t m (u_done n) (u_gen n) (u_rd n);
  ga_mild : sh = false -> Mild t;
  ga_right : Forall Right (flat_map starts t) }.
Definition Grow (es : list itm) (x : gen) (u : bytes) (t : list iev) (sh ce : bool) (n : duo) : Prop := exists m d, GrowAt es x u t sh ce n m d.

Theorem grow_start es ce : Grow es Idle [] [] false ce none.
Proof.
  exists 0, 0. destruct (lead_start cd sd qs hd es) as (m & d & E & V & _ & _). split.
  - exists jfresh. split; [constructor|]. split; [reflexivity|]. cbn. unfold jfresh, kst, sst, md, shut, pre, grp, said. cbn. destruct qs; reflexivity.
  - split; cbn; try lia; try discriminate. intros j it Lj. lia.
  - split; reflexivity.
  - constructor.
  - constructor.
Qed.

(** The execution with [u] in it, as [DeltaDuo] has it. *)
Lemma grown_run es x u t ce n m d : GrowAt es x u t false ce n m d -> exists g l, HRun hr GR0 cd sd l (Stt es false ce m d n) /\ Like t (under x) u l /\ erase g = strip l /\
  Grown cd sd qs es g (Stt es false ce m d n) (U qs (u_done n)) (U qs (u_done n)) m (u_done n) (u_gen n) (u_rd n).
Proof.
  intros [T V N M _]. destruct (tr_run _ _ _ _ _ _ _ T) as (l & R & K). pose proof (hrun_hf _ _ _ _ _ R) as X. pose proof (tells_from _ _ _ _ _ _ _ _ _ _ K N) as (T1 & T2 & T3 & T4).
  assert (Mi : Forall mild (strip l)) by (apply (mild_from _ _ _ _ _ _ _ _ _ K (M eq_refl) R); cbn; destruct (shut es (u_gen n)); auto).
  assert (P : forall l b, XRun cd sd l b -> exists g, erase g = l /\ Paced (QARead.std sd) by_text cd sd g b (spos (snd b)) (spos (snd b))) by (intros l0 b0 X0; exists (map inl l0); split; [apply erase_lift|apply pace_lift, QARead.run_std, X0]).
  destruct (P _ _ X) as (g & Eg & Pg). exists g, l. split; [exact R|]. split; [exact K|]. split; [exact Eg|].
  assert (Sp : spos (snd (Stt es false ce m d n)) = U qs (u_done n)).
  { unfold Stt. cbn [snd]. pose proof V as [A1 A2 A3 A4 _ _ _ _ _ _ _ _ _]. apply sp. pose proof (u_top qs m). lia. }
  rewrite Sp in Pg. split; [exact Pg|]. rewrite Eg. split; assumption.
Qed.
(** An execution of [HRun] going on is one of [IRun] going on. *)
Lemma grow_by es x u t ce n m d g l g' b' m' d' n' x1 y1 : GrowAt es x u t false ce n m d -> HRun hr GR0 cd sd l (Stt es false ce m d n) -> Like t (under x) u l -> erase g = strip l ->
  b' = Stt es false ce m' d' n' -> Grown cd sd qs es (g ++ g') b' x1 y1 m' (u_done n') (u_gen n') (u_rd n') ->
  Inv qs es hd m' (u_sent n') (u_in n') (u_done n') (u_body n') d' (u_gen n') (u_wr n') (u_ar n') (u_rd n') ->
  x = Idle \/ u_gen n' = u_gen n /\ d' = d /\ u_wr n' + len u <= W es (u_gen n) -> exists h, GrowAt es x u (t ++ map IEv h) false ce n' m' d'.
Proof.
  intros [T V N M Rt] R K Eg Eb (P' & To) V' D. pose proof (hrun_hf _ _ _ _ _ R) as X. apply pace_erase, QARead.run_std in P'. rewrite erase_app, Eg in P', To. subst b'.
  destruct (path_there hr _ _ _ _ X _ _ P') as (h & Ph & Eh). exists h. destruct To as [T1 T2 T3 T4 T5]. rewrite <- Eh in *.
  pose proof (tells_from _ _ _ _ _ _ _ _ _ _ K N) as (_ & _ & T3' & _). apply Forall_app in T5 as (_ & T5).
  assert (G : x = Idle \/ gens (strip h) = [] /\ Forall (quiet x) h).
  { destruct D as [D|(D1 & D2 & _)]; [auto|right]. assert (G : gens (strip h) = []) by (unfold gens in *; rewrite flat_map_app, T3', D1 in T3; apply (f_equal (@len _)) in T3; rewrite length_app in T3; destruct (flat_map ev_gens (strip h)); [reflexivity|cbn in T3; lia]).
    split; [exact G|]. apply (path_quiet _ _ _ _ _ _ _ _ Ph G); [cbn; subst d'; lia|exact T5]. }
  split.
  - eapply tr_on; [exact T|exact X|exact Ph|]. destruct G as [G|(_ & G)]; [auto|]. destruct D as [D|(D1 & D2 & D3)]; [auto|]. right. split; [exact G|]. cbn [Stt snd]. unfold sst. cbn [s_out s_left].
    pose proof (w_top es (u_gen n)) as Wt. pose proof V as [_ _ _ _ _ Vw _ _ _ _ _ _ _]. rewrite length_skipn, !length_firstn. unfold DeltaDuo.W in *. lia.
  - exact V'.
  - eapply notes_on; [exact K|exact N| |repeat split; assumption]. destruct G as [G|(G & _)]; auto.
  - intros _. apply mild_on; [exact (M eq_refl)|exact T5].
  - apply right_evs, Rt.
Qed.

(** Nothing is under way: as [DeltaDuo.lead]. *)
Theorem grow_idle es t ce n n' : Says qs es -> Grow es Idle [] t false ce n -> Fits qs hd es n -> Fits qs hd es n' -> Before es n n' -> exists h, Grow es Idle [] (t ++ map IEv h) false ce n'.
Proof.
  intros He (m & d & A) F F' B. destruct (grown_run _ _ _ _ _ _ _ _ A) as (g & l & R & K & Eg & G). pose proof (ga_inv _ _ _ _ _ _ _ _ _ A) as V.
  assert (H : exists g1 x1 y1, At cd sd qs hd es (g ++ g1) (Stt es false ce m d n) x1 y1 n).
  { pose proof (at_mono (map (@snd request bytes) qs) (u_done n) (S (u_done n)) ltac:(lia)) as Mk. change (U qs (u_done n) <= U qs (S (u_done n))) in Mk. destruct F as [F1 (F2 & F3) F4 F5 _ _ _]. destruct (shut es (u_gen n)) eqn:Sh.
    - exists [], (U qs (u_done n)), (U qs (u_done n)). rewrite app_nil_r. exists m, d. split; [reflexivity|]. split; [exact V|]. split; [exact G|]. unfold Looks. rewrite Sh. discriminate.
    - destruct (go_req cd sd qs hd es Hq He g (U qs (u_done n)) (U qs (u_done n)) m (u_sent n) (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n) (u_ar n) (u_rd n) (U qs (u_done n)) (u_done n) (u_body n) (u_at n) G V Sh) as (g1 & x1 & y1 & G1 & _ & L1 & L2 & L3); auto.
      + destruct (u_body n); reflexivity.
      + right. split; [reflexivity|]. left. split; [reflexivity|lia].
      + exists g1, x1, y1, m, d. split; [reflexivity|]. split; [exact V|]. split; [exact G1|]. intros _. auto. }
  destruct H as (g1 & x1 & y1 & A1). destruct (lead cd sd qs hd es P1 P2 Lv Hq He _ _ _ _ _ _ A1 F F' B) as (g2 & b' & x2 & y2 & (m' & d' & Eb & V' & G' & _)).
  rewrite <- app_assoc in G'. destruct (grow_by _ _ _ _ _ _ _ _ _ _ (g1 ++ g2) b' m' d' n' x2 y2 A R K Eg Eb G' V' (or_introl eq_refl)) as (h & A'). exists h, m', d'. exact A'.
Qed.

(** A response is under way: everything else goes on, and more of it is
    written, no more than there is. *)
Theorem grow_under es x u t ce n n' m d : Says qs es -> GrowAt es x u t false ce n m d -> Fits qs hd es n -> Fits qs hd es n' -> Before es n n' -> u_gen n' = u_gen n -> u_wr n' + len u <= W es (u_gen n) -> exists h m', GrowAt es x u (t ++ map IEv h) false ce n' m' d.
Proof.
  intros He A F F' B Eg' Lu. destruct (grown_run _ _ _ _ _ _ _ _ A) as (g & l & R & K & Eg & G). pose proof (ga_inv _ _ _ _ _ _ _ _ _ A) as V.
  destruct F as [_ (F2 & F3) F4 _ _ _ _]. destruct F' as [B1 B2 B3 B4 B5 B6 (B7 & B8)]. destruct B as [(C1 & C2) (C3 & C4) (C5 & C6) C7 C8 C9 _].
  destruct n as [s i k bd z gn w ar r], n' as [s' i' k' bd' z' gn' w' ar' r']. unfold Stt in *. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *. subst gn'.
  assert (Q0 : s' = s \/ shut es r = false) by (destruct (shut es r); auto).
  destruct (mv_sent cd sd qs hd es P1 Hq He s' i k bd d gn w ar r _ _ (proj2 B1) _ g m s G V C1 Q0 (le_n _)) as (g1 & m' & G1 & V1).
  destruct (mv_arrive cd sd qs hd es Hq He _ _ _ _ _ _ _ _ _ _ _ _ _ i' G1 V1 ltac:(lia)) as (g2 & G2 & V2).
  pose proof (at_mono (map (@snd request bytes) qs) k (S k) ltac:(lia)) as Mk. change (U qs k <= U qs (S k)) in Mk.
  assert (H : exists g3 x3 y3, Grown cd sd qs es (((g ++ g1) ++ g2) ++ g3) (kst qs es m' s' ar r, sst qs es i' k' bd' d gn w) x3 y3 m' k' gn r /\ Inv qs es hd m' s' i' k' bd' d gn w ar r).
  { destruct (shut es gn) eqn:Sh; [destruct (C8 eq_refl) as (-> & ->); eexists [], _, _; rewrite app_nil_r; split; [exact G2|exact V2]|].
    assert (On : Onward k bd (U qs k) k' bd' z') by (destruct C7 as [C7|(<- & [(<- & C7)|C7])]; [left; exact C7|right; split; [reflexivity|left; split; [reflexivity|lia]]|right; auto]).
    destruct (go_req cd sd qs hd es Hq He _ _ _ _ _ _ _ _ _ _ _ _ _ (U qs k) k' bd' z' G2 V2 Sh ltac:(destruct bd; reflexivity) Mk (fun _ => le_n _) On (proj1 B2) (proj2 B2) B3 B4) as (g3 & x3 & y3 & G3 & V3 & _). eauto. }
  destruct H as (g3 & x3 & y3 & G3 & V3). destruct (mv_put cd sd qs hd es Hq He _ _ _ _ _ _ _ _ _ _ _ _ _ w' G3 V3 ltac:(lia)) as (g4 & G4 & V4).
  assert (H : exists g5, Grown cd sd qs es ((((g ++ g1) ++ g2) ++ g3) ++ g4 ++ g5) (kst qs es m' s' ar' r, sst qs es i' k' bd' d gn w') x3 y3 m' k' gn r /\ Inv qs es hd m' s' i' k' bd' d gn w' ar' r).
  { destruct (shut es r) eqn:Sr.
    - pose proof (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ V4). pose proof (v_r _ _ _ _ _ _ _ _ _ _ _ _ _ V4). pose proof (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ V4). pose proof (shut_end qs es He r ltac:(lia) Sr). assert (gn = r) as En by lia. rewrite En in *. assert (ar' = ar) as -> by lia. exists []. rewrite app_nil_r. auto.
    - rewrite <- app_assoc in G4. destruct (mv_come cd sd qs hd es Hq He _ _ _ _ _ _ _ _ _ _ _ _ _ ar' G4 V4 ltac:(lia) Sr) as (g5 & G5 & V5). exists g5. rewrite !app_assoc in *. auto. }
  destruct H as (g5 & G5 & V5). destruct (go_read cd sd qs hd es Hq He _ _ _ _ _ _ _ _ _ _ _ (r' - r) _ _ G5 V5 ltac:(lia) ltac:(replace (r + (r' - r)) with r' by lia; lia)) as (g6 & G6 & V6). replace (r + (r' - r)) with r' in * by lia.
  repeat rewrite <- app_assoc in G6. destruct (grow_by es x u t ce _ m d g l (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6) _ m' d (Duo s' i' k' bd' z' gn w' ar' r') x3 y3 A R K Eg eq_refl G6 V6 ltac:(right; auto)) as (h & A'). exists h, m'. exact A'.
Qed.

(** ** The end of the connection *)
Theorem grow_shuts es x u t n m d : (forall op, x <> Open op) -> GrowAt es x u t false false n m d -> GrowAt es x u (t ++ [IEv (HX XsShut)]) true false n m d.
Proof.
  intros Xo A. destruct (grown_run _ _ _ _ _ _ _ _ A) as (g & l & R & K & _ & _). destruct A as [T V N _ Rt].
  pose proof (hrun_hf _ _ _ _ _ R) as X. assert (X' : XRun cd sd (strip l ++ [XsShut]) (Stt es true false m d n)).
  { eapply XR_step; [exact X|]. pose proof (HFXOctets.ins_outs ToServer _ _ _ _ X) as Q. rewrite <- (ins_state ToServer _ _ _ _ X), <- (outs_state ToServer _ _ _ _ X) in Q. split; [|split; [reflexivity|exact I]].
    unfold Occurs. cbn [server_ev]. split; [cbn; destruct (shut es (u_gen n)); discriminate|]. split; [exact Q|]. intros _ Y. discriminate Y. }
  assert (P : HPath hr GR0 cd sd (Stt es false false m d n) [HX XsShut] (Stt es true false m d n)).
  { destruct (path_there hr _ _ _ _ X _ _ X') as (h & Ph & Eh). inversion X' as [|t0 b0 e0 b1 R0 S E]. apply app_inj_tail in E as [-> ->].
    pose proof (xrun_state _ _ _ _ X) as E1. pose proof (xrun_state _ _ _ _ R0) as E2. rewrite <- E1 in E2. subst b0. econstructor; [|constructor]. split; [reflexivity|]. apply gstep_std, rstep_write, rstep_std, step_std; [|exact S]. exact (run_kept _ _ _ _ _ (proj2 (run_std _ _ _ _) X)). }
  split; [|exact V| |discriminate|exact (right_evs t [HX XsShut] Rt)].
  - change [IEv (HX XsShut)] with (map IEv [HX XsShut]). eapply tr_on; [exact T|exact X|exact P|]. destruct x as [|op|op]; [auto|destruct (Xo op eq_refl)|right]. split; [repeat constructor; discriminate|].
    destruct T as (b & _ & _ & E). destruct b as [k s]. assert (Ef : snd (Stt es false false m d n) = fill op u s) by (symmetry; exact (f_equal snd E)).
    assert (Eo : s_out (snd (Stt es true false m d n)) = s_out s) by (transitivity (s_out (snd (Stt es false false m d n))); [reflexivity|rewrite Ef; unfold fill; destruct (op_place op); reflexivity]). rewrite Eo, Ef. unfold fill. destruct (op_place op); cbn [s_out s_left]; rewrite length_app; lia.
  - change [IEv (HX XsShut)] with (map IEv [HX XsShut]). eapply notes_on; [exact K|exact N|right; reflexivity|]. apply tells_quiet; try reflexivity. exact (tells_from _ _ _ _ _ _ _ _ _ _ K N).
Qed.
(** The state of a run after the close. *)
Lemma shut_run es x u t ce n m d : GrowAt es x u t true ce n m d -> exists l, HRun hr GR0 cd sd l (Stt es true ce m d n) /\ Like t (under x) u l /\ Grows cd sd qs es (strip l) ce (kst qs es m (u_sent n) (u_ar n) (u_rd n), sst qs es (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n)) m (u_done n) (u_gen n) (u_rd n).
Proof. intros [T V N _ _]. destruct (tr_run _ _ _ _ _ _ _ T) as (l & R & K). exists l. split; [exact R|]. split; [exact K|]. split; [exact (hrun_hf _ _ _ _ _ R)|]. exact (tells_from _ _ _ _ _ _ _ _ _ _ K N). Qed.
Lemma shut_by es x u t ce ce' n m d l l' n' m' d' : (forall op, x <> Open op) -> GrowAt es x u t true ce n m d -> HRun hr GR0 cd sd l (Stt es true ce m d n) -> Like t (under x) u l ->
  XRun cd sd (strip l ++ l') (Stt es true ce' m' d' n') -> Tells qs es (strip l ++ l') m' (u_done n') (u_gen n') (u_rd n') -> u_gen n' = u_gen n -> u_wr n' = u_wr n ->
  Inv qs es hd m' (u_sent n') (u_in n') (u_done n') (u_body n') d' (u_gen n') (u_wr n') (u_ar n') (u_rd n') -> exists h, GrowAt es x u (t ++ map IEv h) true ce' n' m' d' /\ (x <> Idle -> d' = d).
Proof.
  intros Xo [T V N _ Rt] R K X' To Eg Ew V'. pose proof (hrun_hf _ _ _ _ _ R) as X. destruct (path_there hr _ _ _ _ X _ _ X') as (h & Ph & Eh). exists h. subst l'.
  assert (G : gens (strip h) = []).
  { pose proof (tells_from _ _ _ _ _ _ _ _ _ _ K N) as (_ & _ & T3' & _). destruct To as (_ & _ & T3 & _). unfold gens in *. rewrite flat_map_app, T3', Eg in T3. apply (f_equal (@len _)) in T3. rewrite length_app in T3. destruct (flat_map ev_gens (strip h)); [reflexivity|cbn in T3; lia]. }
  assert (Qt : forall op, Forall (quiet (Stopped op)) h) by (intros op; apply (path_shut _ _ _ _ _ _ _ op Ph); left; reflexivity).
  split; [|intros Xi; destruct x as [|op|op]; [now destruct Xi|destruct (Xo op eq_refl)|exact (path_done _ _ _ _ _ _ _ _ Ph (Qt op))]].
  split; [|exact V'| |discriminate|apply right_evs, Rt].
  - eapply tr_on; [exact T|exact X|exact Ph|]. destruct x as [|op|op]; [auto|destruct (Xo op eq_refl)|right]. split; [apply Qt|].
    destruct T as (b & _ & _ & E). destruct b as [k s]. assert (Ef : snd (Stt es true ce m d n) = fill op u s) by (symmetry; exact (f_equal snd E)). assert (Eo : s_out (snd (Stt es true ce' m' d' n')) = s_out (snd (Stt es true ce m d n))) by (cbn; rewrite Ew; reflexivity). rewrite Eo, Ef. unfold fill. destruct (op_place op); cbn [s_out s_left]; rewrite length_app; lia.
  - eapply notes_on; [exact K|exact N|right; exact G|exact To].
Qed.
Theorem grow_ends es x u t n m d : (forall op, x <> Open op) -> GrowAt es x u t true false n m d -> u_ar n = u_wr n -> exists h, GrowAt es x u (t ++ map IEv h) true true n m d.
Proof.
  intros Xo A E. destruct (shut_run _ _ _ _ _ _ _ _ A) as (l & R & K & G). pose proof (ga_inv _ _ _ _ _ _ _ _ _ A) as V. destruct G as (P & To).
  assert (P' : XRun cd sd (strip l ++ [XcEnd EFin]) (Stt es true true m d n)).
  { eapply XR_step; [exact P|]. split; [|split; [reflexivity|exact I]]. unfold Occurs. cbn. rewrite E. split; [split; [reflexivity|discriminate]|]. split; [exists []; rewrite app_nil_r; reflexivity|]. intros _ _. split; [left; reflexivity|reflexivity]. }
  destruct (shut_by _ _ _ _ _ _ _ _ _ _ [XcEnd EFin] n m d Xo A R K P') as (h & A' & _); try reflexivity; [apply tells_quiet; try reflexivity; exact To|exact V|]. exists h. exact A'.
Qed.
Theorem grow_shut es x u t ce n n' m d : Says qs es -> (forall op, x <> Open op) -> GrowAt es x u t true ce n m d -> u_in n' <= u_sent n' <= len (TT qs) -> W es (u_rd n') <= u_ar n' <= u_wr n' /\ u_rd n' <= u_gen n' -> Quiet qs es ce n n' -> exists h m' d', GrowAt es x u (t ++ map IEv h) true ce n' m' d' /\ (x <> Idle -> d' = d).
Proof.
  intros He Xo A B1 B7 Q. destruct (shut_run _ _ _ _ _ _ _ _ A) as (l & R & K & G). pose proof (ga_inv _ _ _ _ _ _ _ _ _ A) as V.
  destruct (shut_on cd sd qs hd es P1 Hq He (strip l) ce n n') as (l' & m' & d' & V' & P' & To); [exists m, d; split; [exact V|exact G]|exact B1|exact B7|exact Q|]. destruct Q as [_ _ (_ & _ & E3 & E4) _ _ _].
  destruct (shut_by _ _ _ _ _ ce _ _ _ _ l' n' m' d' Xo A R K P' To E3 E4 V') as (h & A'). exists h, m', d'. exact A'.
Qed.

(** ** The response under way *)
Record resp := Resp { rs_rsp : response; rs_head : bytes; rs_len : nat; rs_cl : bool }.
Variable es : list itm.
Local Abbreviation n0 := (len es).
Local Abbreviation no0 := (fins es (len es)).
Definition item (R : resp) (c : bytes) : itm := Itm no0 true (with_body (rs_rsp R) c) (rs_head R ++ c) (rs_cl R).
(** [op] is the response [R] begun, and [no0] is what it answers. *)
Record Opens (R : resp) (op : opening) : Prop := mkOpens {
  op_no : op_num op = no0; op_o : op_ord op = len (grp es no0 n0); op_a : op_at op = len (RR es);
  op_r : op_rsp op = with_body (rs_rsp R) []; op_h : op_head op = rs_head R; op_f : op_frame op = FLen (rs_len R) \/ op_frame op = FNone /\ rs_len R = 0; op_c : op_cl op = rs_cl R }.
Lemma es_len R c : len (es ++ [item R c]) = S n0. Proof. rewrite length_app. cbn. lia. Qed.
Lemma opens_grown R op v : Opens R op -> Opens R (grown op v). Proof. intros [A B C D E F G]. split; assumption. Qed.
Lemma w_all R c : W (es ++ [item R c]) (S n0) = W es n0 + len (rs_head R) + len c.
Proof. rewrite (w_next (es ++ [item R c]) n0 (item R c)) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite w_app by lia. cbn [item i_txt]. rewrite length_app. lia. Qed.
Lemma ri_is R op c u : Opens R op -> c = op_body op ++ u -> op_inst op u = ri_ (es ++ [item R c]) (n0, item R c).
Proof.
  intros [A B C D E F G] ->. unfold op_inst, ri_, op_text. cbn [fst snd item i_no i_rsp i_txt]. rewrite A, B, C, D, E, grp_app, w_app, <- app_assoc by lia. f_equal. unfold W, RR. rewrite <- (length_map i_txt es). symmetry. apply at_all.
Qed.
(** Its content is some [c] of the right length; which one is open but for
    the octets that are there. *)
Definition Under (R : resp) (op : opening) (x : gen) (t : list iev) (sh ce : bool) (c : bytes) (n : duo) : Prop :=
  (x = Open op \/ x = Stopped op) /\ Opens R op /\ len c = rs_len R /\ field_values s_transfer_encoding (rsp_fields (rs_rsp R)) = [] /\ u_gen n = S n0 /\ u_rd n <= n0 /\ u_wr n <= W es n0 + len (rs_head R) + len (op_body op) /\
  exists u m, c = op_body op ++ u /\ GrowAt (es ++ [item R c]) x u t sh ce n m (match op_place op with HXGrow.At _ => S no0 | HXGrow.Before _ _ => no0 end).
Lemma nth_item R c : nth_error (es ++ [item R c]) n0 = Some (item R c). Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma fins_item R c : fins (es ++ [item R c]) (S n0) = S no0.
Proof. rewrite (fins_next (es ++ [item R c]) _ _ (nth_item R c)), fins_app by lia. cbn. lia. Qed.
Lemma grp_item R c e : grp (es ++ [item R c]) e (S n0) = grp es e n0 ++ (if no0 =? e then [item R c] else []).
Proof. rewrite (grp_next (es ++ [item R c]) _ _ _ (nth_item R c)), grp_app by lia. reflexivity. Qed.
Lemma shut_item R c : DeltaDuo.shut (es ++ [item R c]) (S n0) = DeltaDuo.shut es n0 || rs_cl R.
Proof. rewrite (shut_next (es ++ [item R c]) _ _ (nth_item R c)), shut_app by lia. reflexivity. Qed.
Lemma rr_item R c : RR (es ++ [item R c]) = RR es ++ rs_head R ++ c.
Proof. unfold RR. rewrite map_app, concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma rr_len_es : len (RR es) = W es n0. Proof. unfold W, RR. rewrite <- (length_map i_txt es). symmetry. apply at_all. Qed.
Lemma said_item R c d : d <= no0 -> said (es ++ [item R c]) d (S n0) = said es d n0.
Proof. intros L. unfold said. apply map_ext_in. intros j I. apply in_seq in I. rewrite grp_item, (proj2 (Nat.eqb_neq _ _)) by lia. now rewrite app_nil_r. Qed.
Lemma front_same (a b b' : bytes) w : w <= len a -> firstn w (a ++ b) = firstn w (a ++ b').
Proof. intros L. rewrite !firstn_app, (proj2 (Nat.sub_0_le w (len a)) L). reflexivity. Qed.
Lemma kst_item R c c' b v v' m s ar r : c = b ++ v -> c' = b ++ v' -> r <= n0 -> ar <= W es n0 + len (rs_head R) + len b -> kst qs (es ++ [item R c]) m s ar r = kst qs (es ++ [item R c']) m s ar r.
Proof.
  intros -> -> Lr La. unfold kst. rewrite !w_app, !fins_app, !shut_app, !fst_app by exact Lr. rewrite !rr_item.
  assert (E : firstn ar (RR es ++ rs_head R ++ b ++ v) = firstn ar (RR es ++ rs_head R ++ b ++ v')) by (rewrite !app_assoc; apply front_same; rewrite !length_app, rr_len_es; lia). rewrite E. reflexivity.
Qed.
Lemma skip_front (a b : bytes) w : w <= len a -> skipn w (a ++ b) = skipn w a ++ b.
Proof. intros L. rewrite skipn_app, (proj2 (Nat.sub_0_le w (len a)) L). reflexivity. Qed.
Lemma inv_item R c c' m s i k bd d w ar r : len c = len c' -> r <= n0 -> Inv qs (es ++ [item R c]) hd m s i k bd d (S n0) w ar r -> Inv qs (es ++ [item R c']) hd m s i k bd d (S n0) w ar r.
Proof.
  intros Lc Lr [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]. rewrite w_all in A6. rewrite w_app in A7 by exact Lr. rewrite fins_item in A9, A13. constructor; auto.
  - rewrite es_len. lia.
  - rewrite w_all. lia.
  - rewrite w_app by exact Lr. exact A7.
  - rewrite fins_item. exact A9.
  - intros j it Lj E. destruct (Nat.eq_dec j n0) as [->|Nj]; [rewrite nth_item in E; injection E as <-; exact (A11 _ _ Lj (nth_item R c))|]. rewrite nth_error_app1 in E by lia. apply (A11 j it Lj). rewrite nth_error_app1 by lia. exact E.
  - intros L. rewrite fins_item in L. specialize (A13 L). rewrite grp_item in A13 |- *. apply app_eq_nil in A13 as (E1 & E2). rewrite E1. destruct (no0 =? S d); [discriminate E2|reflexivity].
Qed.
Lemma gens_item R c : map (ri_ (es ++ [item R c])) (num (firstn (S n0) (es ++ [item R c]))) = map (ri_ es) (num es) ++ [ri_ (es ++ [item R c]) (n0, item R c)].
Proof.
  rewrite firstn_all2 by (rewrite es_len; lia). rewrite num_snoc, map_app. f_equal. apply map_ext_in. intros p I. rewrite <- (firstn_all es) in I. apply num_front in I as (I1 & I2). unfold ri_. rewrite grp_app, w_app by lia. reflexivity.
Qed.
Lemma reads_item R c c' r : r <= n0 -> map (rd_ (es ++ [item R c])) (num (firstn r (es ++ [item R c]))) = map (rd_ (es ++ [item R c'])) (num (firstn r (es ++ [item R c']))).
Proof. intros L. rewrite !fst_app by exact L. apply map_ext_in. intros p I. apply num_front in I as (I1 & I2). unfold rd_. rewrite !w_app by lia. reflexivity. Qed.

Hypothesis He : Says qs es.
Lemma grp_none : grp es (S no0) n0 = [].
Proof.
  unfold grp. rewrite firstn_all. assert (H : forall it, In it es -> i_no it <= no0).
  { intros it I. apply In_nth_error in I as (j & E). destruct (He _ _ E) as (-> & _). apply fins_mono. apply Nat.lt_le_incl, nth_error_Some. congruence. }
  assert (G : forall l z, (forall it, In it l -> i_no it <= z) -> filter (fun it => i_no it =? S z) l = []).
  { clear H. induction l as [|it l IH]; intros z H; [reflexivity|]. cbn [filter]. pose proof (H it (or_introl eq_refl)). rewrite (proj2 (Nat.eqb_neq _ _)) by lia. apply IH. intros i I. apply H. now right. }
  exact (G _ _ H).
Qed.
Lemma fill_swap op u v s B B' : fill op u s = B -> s_all B' = s_all B -> s_in B' = s_in B -> s_end B' = s_end B -> s_log B' = s_log B -> s_mode B' = s_mode B -> s_due B' = s_due B -> s_done B' = s_done B -> s_out B' = s_out B -> s_write B' = s_write B ->
  (exists l, s_left B = l ++ u /\ s_left B' = l ++ v) ->
  match op_place op with HXGrow.At _ => s_pre B' = [] /\ exists p q, s_said B = p ++ [q ++ [ri_rsp (op_inst op u)]] /\ s_said B' = p ++ [q ++ [ri_rsp (op_inst op v)]]
  | HXGrow.Before _ _ => s_said B' = s_said B /\ exists p, s_pre B = p ++ [(ri_rsp (op_inst op u), ri_text (op_inst op u))] /\ s_pre B' = p ++ [(ri_rsp (op_inst op v), ri_text (op_inst op v))] end -> fill op v s = B'.
Proof.
  intros <- E1 E2 E3 E4 E5 E6 E7 E8 E9 (l & L1 & L2). destruct B' as [a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12]. unfold fill in *. destruct (op_place op); cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre] in *; subst; apply app_inv_tail in L1; subst l.
  - intros (-> & p & q & S1 & ->). apply app_inj_tail in S1 as (-> & S1). apply app_inj_tail in S1 as (-> & _). reflexivity.
  - intros (-> & p & P1' & ->). apply app_inj_tail in P1' as (-> & _). reflexivity.
Qed.
(** The state of the counts, for one content and for another. *)
Lemma sst_choose R op c c' u v sh ce m n s k : Opens R op -> c = op_body op ++ u -> c' = op_body op ++ v -> len v = len u -> u_gen n = S n0 -> u_rd n <= n0 -> u_ar n <= u_wr n -> u_wr n <= W es n0 + len (rs_head R) + len (op_body op) ->
  let d := match op_place op with HXGrow.At _ => S no0 | HXGrow.Before _ _ => no0 end in
  (k, fill op u s) = Stt (es ++ [item R c]) sh ce m d n -> (k, fill op v s) = Stt (es ++ [item R c']) sh ce m d n.
Proof.
  intros O Ec Ev Lu Eg Lr La Lw d F. destruct n as [us i kk bd z gn w ar r]. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *. subst gn.
  assert (Ek : kst qs (es ++ [item R c']) m us ar r = kst qs (es ++ [item R c]) m us ar r) by (symmetry; apply (kst_item R c c' (op_body op) u v m us ar r Ec Ev Lr); lia).
  assert (Lc : len c' = len c) by (rewrite Ec, Ev, !length_app; lia).
  assert (Wl : forall y, len y = len c -> firstn (W (es ++ [item R y]) (S n0)) (RR (es ++ [item R y])) = RR es ++ rs_head R ++ y) by (intros y Ly; rewrite w_all, rr_item; apply firstn_all2; rewrite !length_app, rr_len_es; lia).
  assert (Fw : firstn w (RR (es ++ [item R c'])) = firstn w (RR (es ++ [item R c]))) by (rewrite !rr_item, Ec, Ev, !app_assoc; apply front_same; rewrite !length_app, rr_len_es; lia).
  assert (Sw : forall z, skipn w (RR es ++ rs_head R ++ op_body op ++ z) = skipn w (RR es ++ rs_head R ++ op_body op) ++ z) by (intros z0; rewrite !app_assoc; apply skip_front; rewrite !length_app, rr_len_es; lia).
  assert (Md : md qs (es ++ [item R c']) kk bd (S n0) = md qs (es ++ [item R c]) kk bd (S n0)) by (unfold md; rewrite !shut_item; reflexivity).
  assert (Le : exists l, skipn w (firstn (W (es ++ [item R c]) (S n0)) (RR (es ++ [item R c]))) = l ++ u /\ skipn w (firstn (W (es ++ [item R c']) (S n0)) (RR (es ++ [item R c']))) = l ++ v) by (eexists; rewrite !Wl by lia; rewrite Ec, Ev, !Sw; split; reflexivity).
  assert (Pl : match op_place op with HXGrow.At _ => pre (es ++ [item R c']) d (S n0) = [] /\ exists p q, said (es ++ [item R c]) d (S n0) = p ++ [q ++ [ri_rsp (op_inst op u)]] /\ said (es ++ [item R c']) d (S n0) = p ++ [q ++ [ri_rsp (op_inst op v)]]
    | HXGrow.Before _ _ => said (es ++ [item R c']) d (S n0) = said (es ++ [item R c]) d (S n0) /\ exists p, pre (es ++ [item R c]) d (S n0) = p ++ [(ri_rsp (op_inst op u), ri_text (op_inst op u))] /\ pre (es ++ [item R c']) d (S n0) = p ++ [(ri_rsp (op_inst op v), ri_text (op_inst op v))] end).
  { rewrite (ri_is R op c u O Ec), (ri_is R op c' v O Ev). subst d. destruct (op_place op).
    - split; [|exists (said es no0 n0), (map i_rsp (grp es no0 n0)); rewrite !said_next, !said_item, !grp_item, Nat.eqb_refl, !map_app by lia; split; reflexivity]. unfold pre. rewrite grp_item, (proj2 (Nat.eqb_neq _ _)) by lia. rewrite grp_none. reflexivity.
    - split; [rewrite !said_item by lia; reflexivity|]. exists (pre es no0 n0). unfold pre. rewrite !grp_item, Nat.eqb_refl, !map_app. split; reflexivity. }
  assert (Es : fill op v s = snd (Stt (es ++ [item R c']) sh ce m d (Duo us i kk bd z (S n0) w ar r))).
  { apply (fill_swap op u v s _ _ (f_equal snd F)).
    all: unfold Stt; cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd].
    all: destruct sh; cbn [snd shs sapply sst s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]; try reflexivity.
    all: try exact Fw; try exact Le; try exact Pl; try exact Md.
    rewrite !shut_item. reflexivity. }
  unfold Stt in *. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd snd] in *. apply (f_equal fst) in F. rewrite Ek. destruct sh; cbn [fst snd] in *; subst k; rewrite Es; reflexivity.
Qed.
(** The rest can be chosen again: any octets of the same number. *)
Theorem under_choose R op x t sh ce c c' n : Under R op x t sh ce c n -> len c' = len c -> (exists v, c' = op_body op ++ v) -> Under R op x t sh ce c' n.
Proof.
  intros (X & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & [T V N M Rt]) L' (v & Ev). split; [exact X|]. split; [exact O|]. split; [congruence|]. do 4 (split; [assumption|]). exists v, m. split; [exact Ev|].
  assert (Lu : len v = len u) by (rewrite Ec, Ev, !length_app in L'; lia). assert (Lv0 : u_ar n <= u_wr n) by exact (proj2 (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ V)). split.
  - destruct T as ((k & s) & Rn & Le & E). exists (k, s). split; [exact Rn|].
    assert (C : Completes GR0 op v).
    { destruct (op_f _ _ O) as [Fr|(Fr & Z)]; [|assert (u = [] /\ v = []) as (-> & ->) by (rewrite Z in Lc; rewrite Ec, length_app in Lc; split; apply length_zero_iff_nil; lia); destruct X as [-> | ->]; exact Le].
      apply (any_length GR0 sd eq_refl eq_refl op (rs_len R) u v Fr); [rewrite (op_r _ _ O); exact Te|exact Lu|]. destruct X as [-> | ->]; exact Le. }
    split; [destruct X as [-> | ->]; exact C|].
    assert (F : (k, fill op v s) = Stt (es ++ [item R c']) sh ce m (match op_place op with HXGrow.At _ => S no0 | HXGrow.Before _ _ => no0 end) n) by (apply (sst_choose R op c c' u v sh ce m n s k O Ec Ev Lu Eg Lr Lv0 Lw); destruct X as [-> | ->]; exact E).
    destruct X as [-> | ->]; exact F.
  - rewrite Eg in V |- *. apply (inv_item R c c'); [congruence|exact Lr|exact V].
  - destruct N as [N1 N2 N3 N4]. split; [exact N1|exact N2| |rewrite <- (reads_item R c c' _ Lr); exact N4]. rewrite Eg in N3 |- *. rewrite gens_item in N3 |- *.
    destruct X as [-> | ->]; cbn [under map] in N3 |- *; rewrite (ri_is R op c u O Ec) in N3; rewrite (ri_is R op c' v O Ev); apply app_inj_tail in N3 as (-> & _); reflexivity.
  - exact M.
  - exact Rt.
Qed.

(** ** A response is begun *)
Definition gup (n : duo) : duo := Duo (u_sent n) (u_in n) (u_done n) (u_body n) (u_at n) (S (u_gen n)) (u_wr n) (u_ar n) (u_rd n).
(** The entry that it answers is there: it was taken, or its content is
    still coming. *)
Definition There (n : duo) : Prop := no0 < u_done n \/ no0 = u_done n /\ u_body n = true.
Lemma left_empty : skipn (W es n0) (firstn (W es n0) (RR es)) = []. Proof. rewrite skipn_all2; [reflexivity|]. rewrite length_firstn. lia. Qed.
(** The state just before: the entries before [no0] are closed. *)
Lemma grow_flush t ce n : Grow es Idle [] t false ce n -> u_gen n = n0 -> u_wr n = W es n0 -> shut es n0 = false -> There n -> exists h m, GrowAt es Idle [] (t ++ map IEv h) false ce n m no0.
Proof.
  intros (m & d & A) Eg Ew Sh Th. pose proof (ga_inv _ _ _ _ _ _ _ _ _ A) as V. pose proof (v_d _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Vd. rewrite Eg in Vd.
  destruct (Nat.eq_dec d no0) as [->|N]; [exists [], m; cbn [map]; rewrite app_nil_r; exact A|]. destruct (grown_run _ _ _ _ _ _ _ _ A) as (g & l & R & K & Eq & G).
  unfold Stt in G. rewrite Ew, Eg in G. rewrite Ew, Eg in V. assert (Lk : d < u_done n) by (unfold There in Th; lia).
  assert (X : exists g', Grown cd sd qs es (g ++ g') (kst qs es m (u_sent n) (u_ar n) (u_rd n), sst qs es (u_in n) (u_done n) (u_body n) (S d) n0 (W es n0)) (U qs (u_done n)) (U qs (u_done n)) m (u_done n) n0 (u_rd n) /\
    Inv qs es hd m (u_sent n) (u_in n) (u_done n) (u_body n) (S d) n0 (W es n0) (u_ar n) (u_rd n)) by (eapply mv_flush; try eassumption; lia). destruct X as (g' & G' & V'). replace (S d) with no0 in * by lia.
  assert (Es : (kst qs es m (u_sent n) (u_ar n) (u_rd n), sst qs es (u_in n) (u_done n) (u_body n) no0 n0 (W es n0)) = Stt es false ce m no0 n) by (unfold Stt; rewrite Ew, Eg; reflexivity). rewrite Es in G'.
  assert (V2 : Inv qs es hd m (u_sent n) (u_in n) (u_done n) (u_body n) no0 (u_gen n) (u_wr n) (u_ar n) (u_rd n)) by (rewrite Ew, Eg; exact V').
  assert (G2 : Grown cd sd qs es (g ++ g') (Stt es false ce m no0 n) (U qs (u_done n)) (U qs (u_done n)) m (u_done n) (u_gen n) (u_rd n)) by (rewrite Eg; exact G').
  destruct (grow_by _ _ _ _ _ _ _ _ _ _ g' _ m no0 n _ _ A R K Eq eq_refl G2 V2 (or_introl eq_refl)) as (h & A'). exists h, m. exact A'.
Qed.
Lemma kind_not_chunks m r : field_values s_transfer_encoding (rsp_fields r) = [] -> kind_of m r <> KChunks.
Proof. intros E. unfold kind_of, rsp_kind, coded_kind. rewrite E. destruct (tunnel _ _); [discriminate|]. destruct (no_body _ _); [discriminate|]. destruct (field_values s_content_length _); discriminate. Qed.
(** What the rule for responses asks holds of the item. *)
Lemma item_at R c : Says qs (es ++ [item R c]) -> exists q, nth_error qs no0 = Some q /\ RspOctets rstrict (req_method (fst q)) (rs_head R ++ c) (with_body (rs_rsp R) c) (go (rs_cl R)) /\ 200 <= rsp_status (rs_rsp R).
Proof. intros H. destruct (H n0 _ (nth_item R c)) as (_ & (q & Q & Ro) & St & _). exists q. auto. Qed.
Lemma item_allowed R c q pl f nw : Says qs (es ++ [item R c]) -> nth_error qs no0 = Some q -> pl = HXGrow.At (Took (fst q)) \/ pl = HXGrow.Before (fst q) true ->
  Allowed GR0 (mkOpening no0 (len (grp es no0 n0)) (len (RR es)) pl (mkSgiven (pre es no0 n0) false nw) (with_body (rs_rsp R) []) (rs_head R) f (rs_cl R) []) c.
Proof.
  intros H Q Pl. destruct (item_at R c H) as (q0 & Q0 & Ro & St). rewrite Q in Q0. injection Q0 as <-. destruct (go_ok (rs_cl R)) as (Nt & Gc).
  assert (Cu : Cut (req_method (fst q)) [with_body (rs_rsp R) c] [rs_head R ++ c]) by exact (Cut_cons _ _ _ _ _ _ Ro (Cut_nil _)).
  assert (Pf : pre_final (pre es no0 n0) = false) by (eapply pre_fin; [eassumption|apply le_n|apply le_n]).
  unfold Allowed. destruct Pl as [-> | ->]; cbn [op_place op_view op_cl op_inst op_rsp op_head op_body op_text ri_rsp ri_text ghf R_reply R_last sstd sr_answer sr_early lstd lr_early app]; unfold op_text; cbn [op_head op_body app]; rewrite ?app_nil_r.
  - cbn [map fst snd amethod g_pre g_due g_newest]. split; [exact Cu|]. exists (go (rs_cl R)). rewrite pre_fst, pre_snd. split; [|split; [exact Nt|split; [exact Gc|split; [discriminate|split; [intros X; rewrite Lv in X; destruct X|split; [intros X; rewrite P2 in X; discriminate X|rewrite Pf; discriminate]]]]]].
    assert (Wr : exists l f0, grp (es ++ [item R c]) no0 (S n0) = l ++ [f0] /\ i_fin f0 = true /\ (forall it, In it l -> i_fin it = false) /\ (i_cl f0 = true -> shut (es ++ [item R c]) (S n0) = true) /\
      Wrote (req_method (fst q)) (Server.offers_upgrade (fst q)) (map i_rsp (grp (es ++ [item R c]) no0 (S n0))) (concat (map i_txt (grp (es ++ [item R c]) no0 (S n0)))) false (go (i_cl f0))).
    { eapply grp_wrote; [exact H|rewrite es_len; apply le_n|apply fins_item|exact Q]. }
    destruct Wr as (l & f0 & G & _ & _ & _ & Wr). rewrite grp_item, Nat.eqb_refl in G. apply app_inj_tail in G as (_ & <-). rewrite grp_item, Nat.eqb_refl, !map_app, concat_app in Wr. cbn [map concat item i_rsp i_txt i_cl] in Wr. rewrite ?app_nil_r in Wr. exists false. cbn [map concat app]. rewrite ?app_nil_r. exact Wr.
  - cbn [fst snd g_pre]. assert (In0 : interim (rsp_status (rs_rsp R)) = false) by (unfold interim; rewrite (proj2 (Nat.ltb_ge _ _) St), andb_false_r; reflexivity). split; [|cbn [with_body rsp_status]; rewrite In0; reflexivity]. split; [exact Cu|]. split; [exact Pf|]. exists (go (rs_cl R)). split; [exact Ro|]. split; [exact Nt|]. split; [cbn [with_body rsp_status]; rewrite In0; discriminate|]. split; [exact Gc|]. intros _. split; [intros X; rewrite Lv in X; destruct X|intros X; rewrite P2 in X; discriminate X].
Qed.
(** The frame that its fields say, and it is one with a length. *)
Lemma item_frame R c op : Says qs (es ++ [item R c]) -> len c = rs_len R -> field_values s_transfer_encoding (rsp_fields (rs_rsp R)) = [] -> Allowed GR0 op c -> (exists q, nth_error qs no0 = Some q /\ op_method op = req_method (fst q)) -> op_rsp op = with_body (rs_rsp R) [] -> op_body op = [] ->
  exists f, FrameAgrees (op_method op) (op_rsp op) f /\ HXGrow.Fits f (op_cl op) c /\ (f = FLen (rs_len R) \/ f = FNone /\ rs_len R = 0).
Proof.
  intros H Lc Te A (q & Q & M) Er Eb. destruct (label_fits GR0 sd eq_refl op c A) as (f & Ag & F); [rewrite Er; apply kind_not_chunks; exact Te|]. rewrite Eb in F. cbn [app] in F. exists f. split; [exact Ag|]. split; [exact F|].
  destruct f as [|n|]; cbn in F.
  - right. subst c. split; [reflexivity|]. rewrite <- Lc. reflexivity.
  - left. congruence.
  - exfalso. destruct (item_at R c H) as (q0 & Q0 & Ro & _). rewrite Q in Q0. injection Q0 as <-. destruct (octets_fit _ _ _ _ _ _ Ro) as (X & _). apply X. rewrite Er, M in Ag. exact Ag.
Qed.

Lemma kst_open R c m s ar r : r <= n0 -> ar <= W es n0 -> kst qs (es ++ [item R c]) m s ar r = kst qs es m s ar r.
Proof.
  intros Lr La. unfold kst. rewrite !w_app, !fins_app, !shut_app, !fst_app by exact Lr. rewrite !rr_item.
  assert (E : firstn ar (RR es ++ rs_head R ++ c) = firstn ar (RR es)) by (transitivity (firstn ar (RR es ++ [])); [apply front_same; rewrite rr_len_es; exact La|rewrite app_nil_r; reflexivity]). rewrite E. reflexivity.
Qed.
(** The state after the beginning, with the content [c] in it. *)
Lemma sst_open R c op s i kk bd : s = sst qs es i kk bd no0 n0 (W es n0) -> shut es n0 = false -> op_rsp op = with_body (rs_rsp R) [] -> op_head op = rs_head R -> op_cl op = rs_cl R -> op_body op = [] ->
  fill op c (begin op s) = sst qs (es ++ [item R c]) i kk bd (match op_place op with HXGrow.At _ => S no0 | HXGrow.Before _ _ => no0 end) (S n0) (W es n0).
Proof.
  intros -> Sh Er Eh Ec Eb.
  assert (El : skipn (W es n0) (firstn (W (es ++ [item R c]) (S n0)) (RR (es ++ [item R c]))) = rs_head R ++ c).
  { rewrite firstn_all2 by (rewrite w_all, rr_item, !length_app, rr_len_es; lia). rewrite rr_item, skipn_app, skipn_all2 by (rewrite rr_len_es; lia). rewrite rr_len_es, Nat.sub_diag. reflexivity. }
  assert (Eo : firstn (W es n0) (RR (es ++ [item R c])) = firstn (W es n0) (RR es)) by (rewrite rr_item; transitivity (firstn (W es n0) (RR es ++ [])); [apply front_same; rewrite rr_len_es; lia|rewrite app_nil_r; reflexivity]).
  assert (Em : (if rs_cl R then Halted else md qs es kk bd n0) = md qs (es ++ [item R c]) kk bd (S n0)) by (unfold md; rewrite shut_item, Sh; destruct (rs_cl R); reflexivity).
  assert (Ew : (if rs_cl R then WLast else WOpen) = (if DeltaDuo.shut (es ++ [item R c]) (S n0) then WLast else WOpen)) by (rewrite shut_item, Sh; destruct (rs_cl R); reflexivity).
  assert (Ex : op_text op ++ c = rs_head R ++ c) by (unfold op_text; rewrite Eh, Eb, app_nil_r; reflexivity).
  assert (Ei : ri_rsp (op_inst op c) = with_body (rs_rsp R) c) by (cbn [op_inst ri_rsp]; rewrite Er, Eb; reflexivity). assert (Et : ri_text (op_inst op c) = rs_head R ++ c) by exact Ex.
  unfold fill. cbv zeta. rewrite Ei, Et. destruct (op_place op); unfold begin, sst; cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]; rewrite Ec, Em, Ew, Ex, El, Eo; f_equal.
  - rewrite said_next, said_item, grp_item, Nat.eqb_refl, map_app, pre_fst by lia. reflexivity.
  - unfold pre. rewrite grp_item, grp_none, (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity.
  - symmetry. apply said_item. lia.
  - unfold pre. rewrite grp_item, Nat.eqb_refl, map_app. reflexivity.
Qed.
Theorem grow_open R c t ce n : Says qs (es ++ [item R c]) -> len c = rs_len R -> field_values s_transfer_encoding (rsp_fields (rs_rsp R)) = [] ->
  Grow es Idle [] t false ce n -> u_gen n = n0 -> u_wr n = W es n0 -> There n -> exists h op, op_body op = [] /\ Under R op (Open op) ((t ++ map IEv h) ++ [IStart op]) false ce c (gup n).
Proof.
  intros H Lc Te G Eg Ew Th. assert (Sh : shut es n0 = false) by (rewrite <- (shut_app es [item R c] n0 (le_n _)); eapply shut_open; [exact H|exact (nth_item R c)]).
  destruct (grow_flush t ce n G Eg Ew Sh Th) as (h & m & A). exists h. destruct A as [T V N M Rt]. destruct (item_at R c H) as (q & Q & _).
  destruct n as [us i kk bd z gn w ar r]. unfold There in Th. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *. subst gn w. destruct T as (b & Rn & _ & Eb). cbn [filled i_gen i_two] in Eb. subst b.
  set (t0 := t ++ map IEv h) in *. set (s := sst qs es i kk bd no0 n0 (W es n0)). set (k := kst qs es m us ar r).
  set (pl := if no0 <? kk then HXGrow.At (Took (fst q)) else HXGrow.Before (fst q) true). assert (Pl : pl = HXGrow.At (Took (fst q)) \/ pl = HXGrow.Before (fst q) true) by (unfold pl; destruct (_ <? _); auto).
  set (o := fun f => mkOpening no0 (len (grp es no0 n0)) (len (RR es)) pl (sview s) (with_body (rs_rsp R) []) (rs_head R) f (rs_cl R) []).
  assert (Al : forall f, Allowed GR0 (o f) c) by (intros f; exact (item_allowed R c q pl f _ H Q Pl)).
  assert (Me : forall f, op_method (o f) = req_method (fst q)) by (intros f; unfold op_method, o; cbn [op_place]; destruct Pl as [-> | ->]; reflexivity).
  destruct (item_frame R c (o FNone) H Lc Te (Al FNone) (ex_intro _ q (conj Q (Me FNone))) eq_refl eq_refl) as (f & Ag & F & Fl). rewrite (Me FNone) in Ag. set (op := o f). exists op. split; [reflexivity|].
  assert (Co : Completes GR0 op c) by (apply completes_allowed; split; [exact F|apply Al]).
  assert (Ri : Right op) by (unfold Right; change (op_method op) with (op_method (o f)); rewrite Me; exact Ag).
  pose proof V as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13].
  assert (Bg : Begun op s).
  { split; try reflexivity.
    - exact left_empty.
    - unfold s, sst. cbn [s_write]. rewrite Sh. reflexivity.
    - cbn [op o op_ord]. unfold s, sst, pre. cbn [s_pre]. rewrite length_map. reflexivity.
    - cbn [op o op_at]. unfold s, sst. cbn [s_out]. rewrite length_firstn, rr_len_es. lia.
    - unfold op, o. cbn [op_place]. unfold pl. destruct (Nat.ltb_spec no0 kk) as [L|L].
      + unfold s, sst. cbn [s_log s_done]. apply log_at; [exact L|exact Q].
      + destruct Th as [Th|(Ek & Bd)]; [lia|]. subst bd. unfold s, sst. cbn [s_mode s_done s_log]. split; [rewrite (md_open qs es kk true n0 q Sh ltac:(congruence)); reflexivity|]. rewrite !length_map, length_firstn. lia. }
  assert (Op : Opens R op).
  { split; try reflexivity. exact Fl. }
  split; [left; reflexivity|]. split; [exact Op|]. split; [exact Lc|]. split; [exact Te|]. cbn [gup u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd]. split; [reflexivity|]. split; [exact A8|]. split; [lia|].
  exists c, m. split; [reflexivity|]. split.
  - exists (k, begin op s). split; [|split; [exact Co|]].
    + econstructor; [exact Rn|]. apply (IS_start _ _ _ _ k s op c Bg Co).
    + cbn [filled i_gen i_two fst snd]. unfold Stt. cbn [gup u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd]. rewrite (sst_open R c op s i kk bd eq_refl Sh eq_refl eq_refl eq_refl eq_refl), kst_open by lia. reflexivity.
  - cbn [gup u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd]. assert (Fi := fins_item R c). assert (Lk : no0 <= kk) by lia. constructor; auto.
    + rewrite es_len. apply le_n.
    + rewrite w_all. lia.
    + rewrite w_app by exact A8. exact A7.
    + rewrite Fi. destruct (op_place op); lia.
    + unfold op, o. cbn [op_place]. unfold pl. destruct (Nat.ltb_spec no0 kk); lia.
    + intros j it Lj E. destruct (Nat.eq_dec j n0) as [->|Nj]; [rewrite nth_item in E; injection E as <-; cbn [item i_no]; exact Th|]. rewrite nth_error_app1 in E by lia. apply (A11 j it ltac:(lia) E).
    + intros L. rewrite Fi in L. destruct (op_place op); [lia|]. rewrite grp_item, grp_none, (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity.
  - cbn [gup u_done u_gen u_rd]. destruct N as [N1 N2 N3 N4]. assert (Eo : iothers (t0 ++ [IStart op]) = iothers t0) by (rewrite iothers_app; apply app_nil_r). split; rewrite ?Eo; auto.
    + rewrite gens_item, <- (ri_is R op c c Op eq_refl). unfold igens in *. rewrite flat_map_app. cbn [flat_map ev_igens under map] in *. rewrite !app_nil_r in *. rewrite N3, firstn_all. reflexivity.
    + rewrite N4. rewrite fst_app by exact A8. apply map_ext_in. intros p I. apply num_front in I as (I1 & I2). unfold rd_. rewrite !w_app by lia. reflexivity.
  - intros _. unfold Mild. rewrite iothers_app. cbn [iothers others flat_map ev_h filter]. rewrite app_nil_r. exact (M eq_refl).
  - rewrite flat_map_app. apply Forall_app. split; [exact Rt|]. repeat constructor. exact Ri.
Qed.

(** ** It grows, is finished, or is given up *)
Theorem grow_append R op t ce v w n : Under R op (Open op) t false ce (op_body op ++ v ++ w) n -> Under R (grown op v) (Open (grown op v)) (t ++ [IAppend (op_key op) v]) false ce (op_body op ++ v ++ w) n.
Proof.
  intros (_ & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & [T V N M Rt]). apply app_inv_head in Ec. subst u.
  assert (Ei : op_inst (grown op v) w = op_inst op (v ++ w)) by (unfold op_inst, op_text, grown; cbn; rewrite <- !app_assoc; reflexivity).
  split; [left; reflexivity|]. split; [apply opens_grown, O|]. do 4 (split; [assumption|]). split; [cbn [grown op_body]; rewrite length_app; lia|]. exists w, m. split; [cbn [grown op_body]; now rewrite app_assoc|]. cbn [grown op_place]. split.
  - destruct T as ((k & s) & Rn & Le & E). cbn [Left] in Le. assert (Co : Completes GR0 (grown op v) w).
    { apply completes_allowed. apply completes_allowed in Le as (F & A). split; [cbn [grown op_frame op_cl op_body]; rewrite <- app_assoc; exact F|]. unfold Allowed in *. rewrite Ei. exact A. }
    exists (k, more v s). split; [|split; [exact Co|]].
    + econstructor; [exact Rn|]. exact (IS_append _ _ _ _ k s op v w Co).
    + cbn [filled i_gen i_two fst snd] in *. rewrite <- fill_more. exact E.
  - exact V.
  - assert (Eo : iothers (t ++ [IAppend (op_key op) v]) = iothers t) by (rewrite iothers_app; apply app_nil_r). destruct N as [N1 N2 N3 N4]. split; rewrite ?Eo; auto.
    cbn [under map] in *. change (mkOpening _ _ _ _ _ _ _ _ _ _) with (grown op v). rewrite Ei, <- N3. unfold igens. rewrite flat_map_app. cbn [flat_map ev_igens]. now rewrite app_nil_r.
  - intros Q. unfold Mild. rewrite iothers_app. change (iothers [IAppend (op_key op) v]) with (@nil hev). rewrite app_nil_r. exact (M Q).
  - rewrite flat_map_app. apply Forall_app. split; [exact Rt|constructor].
Qed.
Theorem grow_finish R op t ce n : Under R op (Open op) t false ce (op_body op) n -> Grow (es ++ [item R (op_body op)]) Idle [] (t ++ [IFinish op]) false ce n.
Proof.
  intros (_ & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & [T V N M Rt]). assert (u = []) as -> by (apply (f_equal (@len _)) in Ec; rewrite length_app in Ec; destruct u; [reflexivity|cbn in Ec; lia]).
  exists m. eexists. split.
  - destruct T as ((k & s) & Rn & Le & E). exists (k, fill op [] s). split; [|split; [reflexivity|exact E]]. econstructor; [exact Rn|]. apply IS_finish. exact Le.
  - exact V.
  - assert (Eo : iothers (t ++ [IFinish op]) = iothers t) by (rewrite iothers_app; apply app_nil_r). destruct N as [N1 N2 N3 N4]. split; rewrite ?Eo; auto.
    rewrite <- N3. unfold igens. rewrite flat_map_app. cbn [flat_map ev_igens under map]. now rewrite !app_nil_r.
  - intros Q. unfold Mild. rewrite iothers_app. change (iothers [IFinish op]) with (@nil hev). rewrite app_nil_r. exact (M Q).
  - rewrite flat_map_app. apply Forall_app. split; [exact Rt|constructor].
Qed.
Theorem grow_abort R op t ce c n : Under R op (Open op) t false ce c n -> len (op_body op) < rs_len R -> Under R op (Stopped op) (t ++ [IAbort op]) false ce c n.
Proof.
  intros (_ & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & [T V N M Rt]) Sh.
  split; [right; reflexivity|]. split; [exact O|]. do 5 (split; [assumption|]). exists u, m. split; [exact Ec|]. split.
  - destruct T as (b & Rn & Le & E). exists b. split; [|split; [exact Le|exact E]]. econstructor; [exact Rn|]. apply IS_abort. destruct (op_f _ _ O) as [->|(_ & Z)]; [exact Sh|lia].
  - exact V.
  - assert (Eo : iothers (t ++ [IAbort op]) = iothers t) by (rewrite iothers_app; apply app_nil_r). destruct N as [N1 N2 N3 N4]. split; rewrite ?Eo; auto.
    rewrite <- N3. unfold igens. rewrite flat_map_app. cbn [flat_map ev_igens under map]. now rewrite !app_nil_r.
  - intros Q. unfold Mild. rewrite iothers_app. change (iothers [IAbort op]) with (@nil hev). rewrite app_nil_r. exact (M Q).
  - rewrite flat_map_app. apply Forall_app. split; [exact Rt|constructor].
Qed.

(** ** Everything else goes on meanwhile *)
Theorem under_on R op x t ce c n n' : Says qs (es ++ [item R c]) -> Under R op x t false ce c n -> Fits qs hd (es ++ [item R c]) n -> Fits qs hd (es ++ [item R c]) n' -> Before (es ++ [item R c]) n n' ->
  u_gen n' = S n0 -> u_rd n' <= n0 -> u_wr n' <= W es n0 + len (rs_head R) + len (op_body op) -> exists h, Under R op x (t ++ map IEv h) false ce c n'.
Proof.
  intros H (X & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & A) F F' B Eg' Lr' Lw'.
  assert (Lx : u_wr n' + len u <= W (es ++ [item R c]) (u_gen n)) by (rewrite Eg, w_all, Ec, length_app; lia).
  destruct (grow_under _ _ _ _ _ _ _ _ _ H A F F' B ltac:(congruence) Lx) as (h & m' & A'). exists h. split; [exact X|]. split; [exact O|]. do 5 (split; [assumption|]). exists u, m'. auto.
Qed.
Lemma stopped_open op x : x = Stopped op -> forall o, x <> Open o. Proof. intros -> o. discriminate. Qed.
Theorem under_shuts R op t c n : Under R op (Stopped op) t false false c n -> Under R op (Stopped op) (t ++ [IEv (HX XsShut)]) true false c n.
Proof.
  intros (X & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & A). split; [exact X|]. split; [exact O|]. do 5 (split; [assumption|]). exists u, m. split; [exact Ec|]. apply grow_shuts; [apply (stopped_open op _ eq_refl)|exact A].
Qed.
Theorem under_ends R op t c n : Under R op (Stopped op) t true false c n -> u_ar n = u_wr n -> exists h, Under R op (Stopped op) (t ++ map IEv h) true true c n.
Proof.
  intros (X & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & A) E. destruct (grow_ends _ _ _ _ _ _ _ (stopped_open op _ eq_refl) A E) as (h & A'). exists h. split; [exact X|]. split; [exact O|]. do 5 (split; [assumption|]). exists u, m. auto.
Qed.
Theorem under_shut R op t ce c n n' : Says qs (es ++ [item R c]) -> Under R op (Stopped op) t true ce c n -> Fits qs hd (es ++ [item R c]) n' -> Quiet qs (es ++ [item R c]) ce n n' -> u_rd n' <= n0 -> exists h, Under R op (Stopped op) (t ++ map IEv h) true ce c n'.
Proof.
  intros H (X & O & Lc & Te & Eg & Lr & Lw & u & m & Ec & A) [F1 _ _ _ _ _ F7] Q Lr'. pose proof (qu_s _ _ _ _ _ Q) as (_ & _ & Eg' & Ew').
  destruct (grow_shut _ _ _ _ _ _ _ _ _ H (stopped_open op _ eq_refl) A F1 F7 Q) as (h & m' & d' & A' & Ed). rewrite (Ed ltac:(discriminate)) in A'. exists h.
  split; [exact X|]. split; [exact O|]. split; [exact Lc|]. split; [exact Te|]. split; [congruence|]. split; [exact Lr'|]. split; [lia|]. exists u, m'. auto.
Qed.

(** ** Nothing is under way: after the close too, and with more to come *)
Lemma idle_open x : x = Idle -> forall o, x <> Open o. Proof. intros -> o. discriminate. Qed.
Theorem idle_shuts t n : Grow es Idle [] t false false n -> Grow es Idle [] (t ++ [IEv (HX XsShut)]) true false n.
Proof. intros (m & d & A). exists m, d. apply grow_shuts; [apply idle_open; reflexivity|exact A]. Qed.
Theorem idle_ends t n : Grow es Idle [] t true false n -> u_ar n = u_wr n -> exists h, Grow es Idle [] (t ++ map IEv h) true true n.
Proof. intros (m & d & A) E. destruct (grow_ends _ _ _ _ _ _ _ (idle_open _ eq_refl) A E) as (h & A'). exists h, m, d. exact A'. Qed.
Theorem idle_on sh ce t n n' : Grow es Idle [] t sh ce n -> Fits qs hd es n -> Fits qs hd es n' -> (if sh then Quiet qs es ce n n' else Before es n n') -> exists h, Grow es Idle [] (t ++ map IEv h) sh ce n'.
Proof.
  intros G F F' Q. destruct sh; [|exact (grow_idle es t ce n n' He G F F' Q)]. destruct G as (m & d & A). destruct F' as [F1 _ _ _ _ _ F7].
  destruct (grow_shut _ _ _ _ _ _ _ _ _ He (idle_open _ eq_refl) A F1 F7 Q) as (h & m' & d' & A' & _). exists h, m', d'. exact A'.
Qed.
End Duo.
(** Responses that were not begun are not in it. *)
Theorem grow_more hr cd sd qs hd es e2 t sh ce n : Grow hr cd sd qs hd es Idle [] t sh ce n -> Grow hr cd sd qs hd (es ++ e2) Idle [] t sh ce n.
Proof.
  intros (m & d & [T V N M Rt]). exists m, d. pose proof V as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]. pose proof (u_top qs m) as Um. pose proof (w_top es (u_gen n)) as Wt. pose proof (inv_more hd qs [] es e2 _ _ _ _ _ _ _ _ _ _ V) as V'. rewrite app_nil_r in V'.
  assert (Ek : kst qs (es ++ e2) m (u_sent n) (u_ar n) (u_rd n) = kst qs es m (u_sent n) (u_ar n) (u_rd n)) by (pose proof (kst_app qs [] es e2 m (u_sent n) (u_ar n) (u_rd n)) as X; rewrite app_nil_r in X; apply X; lia).
  assert (Es : sst qs (es ++ e2) (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n) = sst qs es (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n)).
  { pose proof (sst_app qs [] es e2 (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n)) as X. rewrite app_nil_r in X. apply X; try lia. intros B. destruct (A12 B) as (q & Eq & _). apply nth_error_Some. congruence. }
  split; auto.
  - unfold Stt in *. rewrite Ek, Es. exact T.
  - destruct N as [N1 N2 N3 N4]. split; [exact N1|exact N2|rewrite N3|rewrite N4]; rewrite fst_app by lia; apply map_ext_in; intros p I; apply num_front in I as (I1 & I2).
    + unfold ri_. rewrite grp_app, w_app by lia. reflexivity.
    + unfold rd_. rewrite !w_app by lia. reflexivity.
Qed.

(** ** What such an execution shows *)
Lemma like_wire {A : Type} (f : xev -> list A) t ops u l : Like t ops u l -> (forall e, gives (HX e) = true -> f e = []) -> flat_map f (wire t) = flat_map f (strip l).
Proof. intros [A1 _ _] H. unfold wire. rewrite <- (others_same f l H), A1. unfold iothers. symmetry. apply others_same. exact H. Qed.
Record Shows (cd : ccfg) (sd : scfg) (hr : hrule) (qs : list (request * bytes)) (es : list itm) (x : gen) (u : bytes) (t : list iev) (sh ce : bool) (n : duo) : Prop := mkShows {
  sw_run : exists b, SRun hr (ghf cd sd) cd sd t (mkIst b x) /\ (s_write (snd b) = WShut <-> sh = true) /\ (c_end (fst b) = EFin <-> sh = true /\ ce = true);
  sw_req : outs ToServer (wire t) = firstn (u_sent n) (TT qs) /\ ins ToServer (wire t) = firstn (u_in n) (TT qs);
  sw_rsp : outs ToClient (wire t) = firstn (u_wr n) (RR es) /\ ins ToClient (wire t) = firstn (u_ar n) (RR es);
  sw_takes : takes (wire t) = map (tk_ qs) (num (firstn (u_done n) qs));
  sw_gens : igens t ++ map (fun op => op_inst op u) (under x) = map (ri_ es) (num (firstn (u_gen n) es));
  sw_reads : reads_in (wire t) = map (rd_ es) (num (firstn (u_rd n) es)) }.
Theorem grow_shows hr cd sd qs hd es x u t sh ce n m d : GrowAt hr cd sd qs hd es x u t sh ce n m d -> Shows cd sd hr qs es x u t sh ce n.
Proof.
  intros [T V N M Rt]. destruct (tr_run _ _ _ _ _ _ _ T) as (l & R & K). pose proof (hrun_hf _ _ _ _ _ R) as X. pose proof (tells_from _ _ _ _ _ _ _ _ _ _ K N) as (_ & T2 & _ & T4).
  assert (G : forall f, (forall e, gives (HX e) = true -> f e = @nil Byte.byte) -> flat_map f (wire t) = flat_map f (strip l)) by (intros f; exact (like_wire f t _ u l K)).
  assert (O : forall w, outs w (wire t) = outs w (strip l) /\ ins w (wire t) = ins w (strip l)) by (intros w; split; apply G; intros e Q; destruct e, w; try discriminate Q; reflexivity).
  split.
  - destruct T as (b & Rn & _ & E). exists b. split; [split; assumption|]. assert (Eb : fst b = fst (Stt qs es sh ce m d n) /\ s_write (snd b) = s_write (snd (Stt qs es sh ce m d n))) by (rewrite <- E; destruct b as [k s], x; cbn; unfold fill; try destruct (op_place op); auto).
    destruct Eb as (-> & ->). unfold Stt. destruct sh; cbn; [|split; [destruct (DeltaDuo.shut es (u_gen n)); split; discriminate|split; [discriminate|intros (Q & _); discriminate Q]]]. split; [tauto|]. destruct ce; cbn; split; auto; try discriminate. intros (_ & Q). discriminate Q.
  - destruct (O ToServer) as (-> & ->). rewrite <- (outs_state ToServer _ _ _ _ X), <- (ins_state ToServer _ _ _ _ X). unfold Stt. destruct sh; [destruct ce|]; split; reflexivity.
  - destruct (O ToClient) as (-> & ->). rewrite <- (outs_state ToClient _ _ _ _ X), <- (ins_state ToClient _ _ _ _ X). unfold Stt. destruct sh; [destruct ce|]; split; reflexivity.
  - rewrite <- T2. apply (like_wire ev_takes t _ u l K). intros e Q; destruct e; try discriminate Q; reflexivity.
  - exact (nt_gens _ _ _ _ _ _ _ _ _ N).
  - rewrite <- T4. apply (like_wire ev_reads t _ u l K). intros e Q; destruct e; try discriminate Q; reflexivity.
Qed.
(** All that was generated, with the rest [u] after it, is what the count
    has as generated. *)
Theorem grow_text hr cd sd qs hd es x u t sh ce n m d : GrowAt hr cd sd qs hd es x u t sh ce n m d -> generated t ++ u = firstn (W es (u_gen n)) (RR es).
Proof.
  intros [T V _ _ _]. destruct T as (b & R & L & E). destruct (grow_written _ _ _ _ _ _ R) as (G & O). cbn [i_two] in G, O.
  assert (X : generated t ++ u = s_out (snd (Stt qs es sh ce m d n)) ++ s_left (snd (Stt qs es sh ce m d n))).
  { rewrite <- E, G, <- O. clear - L. destruct b as [k s], x as [|op|op]; cbn in *; [subst u; now rewrite !app_nil_r| |]; unfold fill; destruct (op_place op); cbn; now rewrite <- app_assoc. }
  rewrite X. assert (Lw : u_wr n <= W es (u_gen n)) by exact (v_w _ _ _ _ _ _ _ _ _ _ _ _ _ V).
  assert (Q : firstn (u_wr n) (RR es) ++ skipn (u_wr n) (firstn (W es (u_gen n)) (RR es)) = firstn (W es (u_gen n)) (RR es)) by (transitivity (firstn (u_wr n) (firstn (W es (u_gen n)) (RR es)) ++ skipn (u_wr n) (firstn (W es (u_gen n)) (RR es))); [rewrite firstn_firstn, Nat.min_l by exact Lw; reflexivity|apply firstn_skipn]).
  unfold Stt. destruct sh; exact Q.
Qed.
