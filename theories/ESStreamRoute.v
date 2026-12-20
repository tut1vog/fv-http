(** * ES-VI-E3-A: early responses routed back to their stream (ES306, INV196, INV197)

    ES300's streaming model ([ESStreamResp]) identifies a request by the
    front end's own number [i].  Here the front end also records, when it
    starts request [i], the HTTP/2 stream [x] it came from ([SStart]); the
    record is the only routing information.  Responses the front end has
    taken ([Deliv]) are forwarded to their stream: final responses in
    order ([SFwd]), the early response once ([SFwdE]).

    - Ownership: the owner of a forwarded response is the request at its
      position, by [ESStreamResp.deliv_owner]; its stream is that
      request's record.
    - Eligibility: the request was not aborted (the client's reset).
    - Delivery: [sfw] records the stream, the response, whether it was the
      early one, and whether it was delivered.

    An early response is routed without any back-end commit or front-end
    validation of its request: its position has no commit
    ([early_route]); nothing is added to make it look like a final one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes CompStream ESStream ESStreamLife ESStreamResp.
Import ListNotations.

Section SRoute.
Variables (X H R T B P K : Type).
Variable hv : X -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable fin : H -> bytes -> T -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable lim : H -> nat.
Variable bp : mreader B byte.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.
Variable ef : bytes -> option P.
(** Equality on stream identities. *)
Variable keqb : K -> K -> bool.
Hypothesis Hk : forall a b, keqb a b = true <-> a = b.
Hypotheses (Mo : Mono H Tp) (Pc : PrefixC H R hd bd Tf Tp) (Fc : FinC H R T hd bd fin).
Hypotheses (Iv : IVSound H R T fin iv) (Lc : LimC H R T fin Tf lim) (Fa : Faith H R T B fin Tf bp Obs) (St : Stab B bp).
Hypothesis EfC : ef [] = None.

Local Abbreviation ls := (ls H R B).
Local Abbreviation lr := (lr H R).
Local Abbreviation s_r := (s_r H R B).
Local Abbreviation s_ids := (s_ids H R B).
Local Abbreviation s_bc := (s_bc H R B).
Local Abbreviation l_ab := (l_ab H R).
Local Abbreviation l_c := (l_c H R).
Local Abbreviation l_wr := (l_wr H R).
Local Abbreviation l_q := (l_q H R).
Local Abbreviation rst := (rst H R B P).
Local Abbreviation r_l := (r_l H R B P).
Local Abbreviation r_rs := (r_rs H R B P).
Local Abbreviation r_er := (r_er H R B P).
Local Abbreviation r_dv := (r_dv H R B P).
Local Abbreviation r_ed := (r_ed H R B P).
Local Abbreviation r_stop := (r_stop H R B P).
Local Abbreviation rev := (rev X T).
Local Abbreviation rstep := (rstep X H R T B P hv fin Tf Tp iv lim bp rf ef).
Local Abbreviation rrun := (rrun X H R T B P hv fin Tf Tp iv lim bp rf ef).
Local Abbreviation rs0 := (rs0 H R B P).
Local Abbreviation RInv := (RInv H R T B P fin Tf Tp lim Obs rf).
Local Abbreviation Deliv := (Deliv H R B P).
Local Abbreviation RSTEP := (rinv_step X H R T B P hv hd bd fin Tf Tp iv lim bp Obs rf ef Mo Pc Fc Iv Lc Fa St EfC).
Local Abbreviation DSTEP := (deliv_step X H R T B P hv fin Tf Tp iv lim bp Obs rf ef Lc).
Local Abbreviation EFROZ := (early_frozen X H R T B P hv hd bd fin Tf Tp iv lim bp Obs rf ef Mo Pc Fc Iv Lc Fa St EfC).
Local Abbreviation AFROZ := (abort_frozen X H R T B hv fin Tf Tp iv lim bp Obs true true true).
Local Abbreviation DOWN := (deliv_owner H R T B P fin Tf Tp lim Obs rf).

(** ** The front end's stream record *)
Definition look (m : list (nat * K)) (i : nat) : option K := option_map snd (find (fun a => Nat.eqb (fst a) i) m).

Lemma look_app_some m m' i x : look m i = Some x -> look (m ++ m') i = Some x.
Proof.
  unfold look. induction m as [|(j, y) m IH]; cbn; [discriminate|]. destruct (Nat.eqb j i); [auto|exact IH].
Qed.

Lemma look_app_none m i j x : look m j = None -> look (m ++ [(i, x)]) j = if Nat.eqb i j then Some x else None.
Proof.
  unfold look. induction m as [|(k, y) m IH]; cbn; [destruct (Nat.eqb i j); reflexivity|]. destruct (Nat.eqb k j); [discriminate|exact IH].
Qed.

Lemma look_in m i x : look m i = Some x -> In (i, x) m.
Proof.
  unfold look. induction m as [|(j, y) m IH]; cbn; [discriminate|]. destruct (Nat.eqb j i) eqn:E.
  - apply Nat.eqb_eq in E as ->. intros F. injection F as ->. left. reflexivity.
  - intros F. right. exact (IH F).
Qed.

Lemma look_none m i : look m i = None -> ~ In i (map fst m).
Proof.
  unfold look. induction m as [|(j, y) m IH]; cbn; [intros _ []|]. destruct (Nat.eqb j i) eqn:E; [discriminate|].
  intros N [Ej|Ii]; [apply Nat.eqb_neq in E; exact (E Ej)|exact (IH N Ii)].
Qed.

Lemma nodup_snd_inj (m : list (nat * K)) i j x : NoDup (map fst m) -> NoDup (map snd m) -> In (i, x) m -> In (j, x) m -> i = j.
Proof.
  induction m as [|(k, y) m IH]; intros Nf Ns Ii Ij; [destruct Ii|]. inversion Nf as [|a b Nf1 Nf2]; inversion Ns as [|c d Ns1 Ns2]; subst.
  cbn in Ii, Ij. destruct Ii as [Ei|Ii], Ij as [Ej|Ij].
  - injection Ei as -> ->. injection Ej as ->. reflexivity.
  - injection Ei as -> ->. exfalso. apply Ns1. exact (in_map snd m (j, x) Ij).
  - injection Ej as -> ->. exfalso. apply Ns1. exact (in_map snd m (i, x) Ii).
  - exact (IH Nf2 Ns2 Ii Ij).
Qed.

(** ** The routing state and its events *)
Record srs := SRS { sr : rst; sm : list (nat * K); sfc : nat -> nat -> nat; sfe : nat -> nat -> bool; sfw : list (K * P * bool * bool) }.

Inductive sev := SStart (i : nat) (x : K) | SR (e : rev) | SFwd (b g : nat) | SFwdE (b g : nat).

Definition is_start (e : rev) : bool := match e with RL _ _ (ESStreamLife.LStart _ _ _) => true | _ => false end.

(** Eligibility: the request was not aborted by its client. *)
Definition selig (l : ls) j : bool := match s_r l j with Some r => negb (l_ab r) | None => false end.

Definition sstep (W : srs) (e : sev) : option srs :=
  let s := sr W in
  match e with
  | SStart i x =>
      if (match look (sm W) i with None => true | Some _ => false end) && negb (existsb (fun a => keqb (snd a) x) (sm W)) then
        match rstep s (RL X T (ESStreamLife.LStart X T i)) with
        | Some s' => Some (SRS s' (sm W ++ [(i, x)]) (sfc W) (sfe W) (sfw W))
        | None => None
        end
      else None
  | SR e => if is_start e then None else match rstep s e with Some s' => Some (SRS s' (sm W) (sfc W) (sfe W) (sfw W)) | None => None end
  | SFwd b g =>
      let n := sfc W b g in
      if Nat.ltb n (r_dv s b g) then
        match nth_error (r_rs s b g) n, nth_error (s_ids (r_l s) b g) n with
        | Some p, Some j =>
            match look (sm W) j with
            | Some x => Some (SRS s (sm W) (upd2 (sfc W) b g (S n)) (sfe W) (sfw W ++ [(x, p, false, selig (r_l s) j)]))
            | None => None
            end
        | _, _ => None
        end
      else None
  | SFwdE b g =>
      if r_ed s b g && negb (sfe W b g) then
        match r_er s b g, nth_error (s_ids (r_l s) b g) (length (s_bc (r_l s) b g)) with
        | Some p, Some j =>
            match look (sm W) j with
            | Some x => Some (SRS s (sm W) (sfc W) (upd2 (sfe W) b g true) (sfw W ++ [(x, p, true, selig (r_l s) j)]))
            | None => None
            end
        | _, _ => None
        end
      else None
  end.

Fixpoint srun (W : srs) (es : list sev) : option srs :=
  match es with [] => Some W | e :: es' => match sstep W e with Some W' => srun W' es' | None => None end end.

Definition sr0 : srs := SRS rs0 [] (fun _ _ => 0) (fun _ _ => false) [].

(** ** Frame facts *)
Ltac sbreak Se :=
  repeat (match type of Se with
          | context [match ?t with _ => _ end] => let E := fresh "E" in destruct t eqn:E
          | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
          end; try discriminate Se).

Lemma resp_mono s e s' : rstep s e = Some s' ->
  (forall b g, r_dv s b g <= r_dv s' b g) /\ (forall b g, r_ed s b g = true -> r_ed s' b g = true).
Proof.
  intros Se. destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; cbn [ESStreamResp.rstep] in Se; sbreak Se; injection Se as <-; cbn;
    split; intros bb gg; unfold upd2; try (destruct (Nat.eqb bb b0 && Nat.eqb gg g0) eqn:Eq; [apply andb_true_iff in Eq as (E1 & E2); apply Nat.eqb_eq in E1, E2; subst|]); try lia; auto.
Qed.

Lemma rstep_run s e s' : rstep s e = Some s' -> rrun s [e] = Some s'.
Proof. intros Se. cbn. rewrite Se. reflexivity. Qed.

(** A step of the streaming model keeps every routed entry's facts. *)
Definition EntryOK (s : rst) (m : list (nat * K)) (x : K) (p : P) (e : bool) : Prop :=
  exists b g n j, Deliv s b g n p /\ nth_error (s_ids (r_l s) b g) n = Some j /\ look m j = Some x /\
    (e = true -> n = length (s_bc (r_l s) b g) /\ r_er s b g = Some p /\ r_ed s b g = true) /\
    (e = false -> n < r_dv s b g /\ nth_error (r_rs s b g) n = Some p).

Lemma rs_mono s e s' b g n p : rstep s e = Some s' -> nth_error (r_rs s b g) n = Some p -> nth_error (r_rs s' b g) n = Some p.
Proof.
  intros Se En. destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; cbn [ESStreamResp.rstep] in Se; sbreak Se; injection Se as <-; cbn; try exact En.
  unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eq; [|exact En].
  apply andb_true_iff in Eq as (Q1 & Q2). apply Nat.eqb_eq in Q1, Q2. subst. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact En.
Qed.

Lemma entry_rstep s e s' m m' x p f : RInv s -> rstep s e = Some s' -> (forall j y, look m j = Some y -> look m' j = Some y) ->
  EntryOK s m x p f -> EntryOK s' m' x p f.
Proof.
  intros Ri Se Lm (b & g & n & j & D & Ej & Lj & Ef & Eg). destruct (DSTEP s e s' b g n p Ri D Se) as (D' & Ej').
  exists b, g, n, j. split; [exact D'|]. split; [rewrite Ej'; exact Ej|]. split; [exact (Lm j x Lj)|].
  split; [|intros F; destruct (Eg F) as (Ln & Er); split; [pose proof (proj1 (resp_mono s e s' Se) b g); lia|exact (rs_mono s e s' b g n p Se Er)]].
  intros F. destruct (Ef F) as (En & Er & Ed). destruct (EFROZ s [e] s' b g p Ri Er (rstep_run s e s' Se)) as (Er' & _ & Eb & _).
  rewrite Eb. split; [exact En|]. split; [exact Er'|exact (proj2 (resp_mono s e s' Se) b g Ed)].
Qed.

Lemma nth_snoc {A} (l : list A) a k y : nth_error (l ++ [a]) k = Some y -> nth_error l k = Some y \/ (k = length l /\ y = a).
Proof.
  intros E. destruct (Nat.lt_ge_cases k (length l)) as [Lt|Ge].
  - left. rewrite nth_error_app1 in E by exact Lt. exact E.
  - right. rewrite nth_error_app2 in E by exact Ge. destruct (k - length l) as [|d] eqn:Ed; [|destruct d; discriminate E].
    cbn in E. injection E as <-. split; [lia|reflexivity].
Qed.

(** ** INV196, INV199: the routing invariant *)
Definition SRInv (W : srs) : Prop :=
  RInv (sr W) /\ NoDup (map fst (sm W)) /\ NoDup (map snd (sm W)) /\
  (forall b g, sfc W b g <= r_dv (sr W) b g) /\ (forall b g, sfe W b g = true -> r_ed (sr W) b g = true) /\
  forall k x p e el, nth_error (sfw W) k = Some (x, p, e, el) -> EntryOK (sr W) (sm W) x p e.

Lemma srinv_init : SRInv sr0.
Proof.
  split; [exact (rinv_init H R T B P fin Tf Tp lim Obs rf)|]. cbn. split; [constructor|]. split; [constructor|].
  split; [intros; lia|]. split; [discriminate|]. intros k x p e el Ek. destruct k; discriminate Ek.
Qed.


Theorem srinv_step W e W' : SRInv W -> sstep W e = Some W' -> SRInv W'.
Proof.
  intros (Ri & Nf & Ns & Fc' & Fe & Ent) Se. unfold SRInv. destruct W as [s m fc fe fw]; cbn [sr sm sfc sfe sfw] in *.
  destruct e as [i x|e|b g|b g]; cbn [sstep sr sm sfc sfe sfw] in Se.
  - destruct (look m i) as [y|] eqn:Li; [discriminate Se|]. destruct (existsb (fun a => keqb (snd a) x) m) eqn:Ex; [discriminate Se|].
    cbn [andb negb] in Se. destruct (rstep s _) as [s'|] eqn:Rs; [|discriminate Se]. injection Se as <-. cbn [sr sm sfc sfe sfw].
    pose proof (resp_mono s _ s' Rs) as (Dm & Em).
    split; [exact (RSTEP s _ s' Ri Rs)|]. split.
    { rewrite map_app. apply NoDup_app; [exact Nf|constructor; [intros []|constructor]|].
      intros z Iz Ez. destruct Ez as [Ez|[]]. cbn in Ez. subst z. exact (look_none m i Li Iz). }
    split.
    { rewrite map_app. apply NoDup_app; [exact Ns|constructor; [intros []|constructor]|].
      intros z Iz Ez. destruct Ez as [Ez|[]]. cbn in Ez. subst z. apply in_map_iff in Iz as ((j, y) & Ey & Iy). cbn in Ey. subst y.
      assert (Tx : existsb (fun a => keqb (snd a) x) m = true) by (apply existsb_exists; exists (j, x); split; [exact Iy|apply Hk; reflexivity]).
      congruence. }
    split; [intros b g; specialize (Fc' b g); specialize (Dm b g); lia|]. split; [intros b g F; exact (Em b g (Fe b g F))|].
    intros k y p f el Ek. exact (entry_rstep s _ s' m _ y p f Ri Rs (fun j z L => look_app_some m _ j z L) (Ent k y p f el Ek)).
  - destruct (is_start e); [discriminate Se|]. destruct (rstep s e) as [s'|] eqn:Rs; [|discriminate Se]. injection Se as <-. cbn [sr sm sfc sfe sfw].
    pose proof (resp_mono s e s' Rs) as (Dm & Em).
    split; [exact (RSTEP s e s' Ri Rs)|]. split; [exact Nf|]. split; [exact Ns|].
    split; [intros b g; specialize (Fc' b g); specialize (Dm b g); lia|]. split; [intros b g F; exact (Em b g (Fe b g F))|].
    intros k y p f el Ek. exact (entry_rstep s e s' m m y p f Ri Rs (fun j z L => L) (Ent k y p f el Ek)).
  - destruct (Nat.ltb (fc b g) (r_dv s b g)) eqn:Lt; [|discriminate Se]. apply Nat.ltb_lt in Lt.
    destruct (nth_error (r_rs s b g) (fc b g)) as [p|] eqn:Ep; [|discriminate Se].
    destruct (nth_error (s_ids (r_l s) b g) (fc b g)) as [j|] eqn:Ej; [|discriminate Se].
    destruct (look m j) as [x|] eqn:Lj; [|discriminate Se]. injection Se as <-. cbn [sr sm sfc sfe sfw].
    split; [exact Ri|]. split; [exact Nf|]. split; [exact Ns|].
    split; [intros b0 g0; unfold upd2; destruct (Nat.eqb b0 b && Nat.eqb g0 g) eqn:Eb;
            [apply andb_true_iff in Eb as (E1 & E2); apply Nat.eqb_eq in E1, E2; subst; lia|exact (Fc' b0 g0)]|].
    split; [exact Fe|]. intros k y p' f el Ek. apply nth_snoc in Ek as [Ek|(_ & Ey)]; [exact (Ent k y p' f el Ek)|].
    injection Ey as -> -> -> _. exists b, g, (fc b g), j. split; [left; split; [exact Lt|exact Ep]|]. split; [exact Ej|]. split; [exact Lj|].
    split; [intros F; discriminate F|intros _; auto].
  - destruct (r_ed s b g) eqn:Ed; [|discriminate Se]. destruct (fe b g) eqn:Fb; [discriminate Se|]. cbn [andb negb] in Se.
    destruct (r_er s b g) as [p|] eqn:Er; [|discriminate Se].
    destruct (nth_error (s_ids (r_l s) b g) (length (s_bc (r_l s) b g))) as [j|] eqn:Ej; [|discriminate Se].
    destruct (look m j) as [x|] eqn:Lj; [|discriminate Se]. injection Se as <-. cbn [sr sm sfc sfe sfw].
    split; [exact Ri|]. split; [exact Nf|]. split; [exact Ns|]. split; [exact Fc'|].
    split; [intros b0 g0; unfold upd2; destruct (Nat.eqb b0 b && Nat.eqb g0 g) eqn:Eb;
            [apply andb_true_iff in Eb as (E1 & E2); apply Nat.eqb_eq in E1, E2; subst; intros _; exact Ed|exact (Fe b0 g0)]|].
    intros k y p' f el Ek. apply nth_snoc in Ek as [Ek|(_ & Ey)]; [exact (Ent k y p' f el Ek)|].
    injection Ey as -> -> -> _. exists b, g, (length (s_bc (r_l s) b g)), j. split; [right; split; [exact Ed|split; [reflexivity|exact Er]]|].
    split; [exact Ej|]. split; [exact Lj|]. split; [intros _; auto|intros F; discriminate F].
Qed.

Theorem srinv_run W es W' : SRInv W -> srun W es = Some W' -> SRInv W'.
Proof.
  revert W. induction es as [|e es IH]; intros W I Rn; cbn in Rn; [injection Rn as <-; exact I|].
  destruct (sstep W e) as [W1|] eqn:S1; [|discriminate Rn]. exact (IH W1 (srinv_step W e W1 I S1) Rn).
Qed.

Corollary srinv_reach es W : srun sr0 es = Some W -> SRInv W.
Proof. exact (srinv_run sr0 es W srinv_init). Qed.

(** ** ES306: routing an early response *)

(** An early response forwarded to stream [x] belongs to the request the
    back end was reading when it answered: it sits at the first
    uncommitted position of its generation, wrote bytes, and has no
    back-end commit; [x] is that request's stream and no other request's. *)
Theorem early_route W k x p el : SRInv W -> nth_error (sfw W) k = Some (x, p, true, el) ->
  exists b g j r, nth_error (s_ids (r_l (sr W)) b g) (length (s_bc (r_l (sr W)) b g)) = Some j /\ s_r (r_l (sr W)) j = Some r /\
    l_c r = Some (b, g) /\ r_stop (sr W) b g = true /\ l_wr r <> [] /\
    nth_error (s_bc (r_l (sr W)) b g) (length (s_bc (r_l (sr W)) b g)) = None /\
    r_er (sr W) b g = Some p /\ r_ed (sr W) b g = true /\
    look (sm W) j = Some x /\ (forall j', look (sm W) j' = Some x -> j' = j).
Proof.
  intros (Ri & Nf & Ns & _ & _ & Ent) Ek. destruct (Ent k x p true el Ek) as (b & g & n & j & D & Ej & Lj & Ef & _).
  destruct (Ef eq_refl) as (-> & Er & Ed).
  destruct (DOWN (sr W) b g _ p Ri D) as (j' & r & Ej' & Er' & Ec & Bo). rewrite Ej in Ej'. injection Ej' as <-.
  assert (Nb : nth_error (s_bc (r_l (sr W)) b g) (length (s_bc (r_l (sr W)) b g)) = None) by (apply nth_error_None; lia).
  destruct Bo as [(q & m & a & e & Eb & _)|(_ & Sp & Nw)]; [rewrite Nb in Eb; discriminate Eb|].
  exists b, g, j, r. repeat (split; [assumption|]).
  intros j' Lj'. exact (nodup_snd_inj (sm W) j' j x Nf Ns (look_in _ _ _ Lj') (look_in _ _ _ Lj)).
Qed.

(** A final response forwarded to stream [x] answers the back end's n-th
    commit, a validated, completely written request; [x] is its stream. *)
Theorem final_route W k x p el : SRInv W -> nth_error (sfw W) k = Some (x, p, false, el) ->
  exists b g n j r q m a e, nth_error (s_ids (r_l (sr W)) b g) n = Some j /\ s_r (r_l (sr W)) j = Some r /\
    nth_error (s_bc (r_l (sr W)) b g) n = Some (m, a, e) /\ l_q r = Some q /\ l_wr r = Tf q /\ Obs q m /\ p = rf m /\
    n < r_dv (sr W) b g /\ look (sm W) j = Some x /\ (forall j', look (sm W) j' = Some x -> j' = j).
Proof.
  intros (Ri & Nf & Ns & _ & _ & Ent) Ek. destruct (Ent k x p false el Ek) as (b & g & n & j & _ & Ej & Lj & _ & Eg).
  destruct (Eg eq_refl) as (Ln & Er).
  destruct (resp_needs_commit H R T B P fin Tf Tp lim Obs rf (sr W) b g n p Ri Er) as (j' & r & q & m & a & e & Ej' & Ejr & Eb & Eq & Ew & Ob & Ep).
  rewrite Ej in Ej'. injection Ej' as <-.
  exists b, g, n, j, r, q, m, a, e. repeat (split; [assumption|]).
  intros j' Lj'. exact (nodup_snd_inj (sm W) j' j x Nf Ns (look_in _ _ _ Lj') (look_in _ _ _ Lj)).
Qed.

(** INV196: forwarding changes nothing on the request side or in the
    stream record: no commit, no validation, no new request appears. *)
Theorem fwd_keeps W e W' : (exists b g, e = SFwd b g \/ e = SFwdE b g) -> sstep W e = Some W' -> sr W' = sr W /\ sm W' = sm W.
Proof.
  intros (b & g & [->| ->]) Se; cbn [sstep] in Se; sbreak Se; injection Se as <-; split; reflexivity.
Qed.

(** ** INV197 (streaming): an aborted request's stream takes nothing more *)
Lemma r_keep_abort s e s' j r : RInv s -> rstep s e = Some s' -> s_r (r_l s) j = Some r -> l_ab r = true -> s_r (r_l s') j = Some r.
Proof.
  intros (I & _) Se Ej Ab. destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; cbn [ESStreamResp.rstep] in Se.
  - destruct (rguard X H R T B P s e); [|discriminate Se].
    destruct (ESStreamLife.lstep _ _ _ _ _ hv fin Tf Tp iv lim bp true true true (r_l s) e) as [l'|] eqn:Ls; [|discriminate Se].
    injection Se as <-. exact (AFROZ _ e l' j r I Ej Ab Ls).
  - sbreak Se; injection Se as <-; exact Ej.
  - sbreak Se; injection Se as <-; exact Ej.
  - sbreak Se; injection Se as <-; exact Ej.
  - sbreak Se; injection Se as <-; exact Ej.
Qed.

Theorem abort_drop W es W' j r x : SRInv W -> srun W es = Some W' -> s_r (r_l (sr W)) j = Some r -> l_ab r = true -> look (sm W) j = Some x ->
  exists l, sfw W' = sfw W ++ l /\ forall p f el, In (x, p, f, el) l -> el = false.
Proof.
  revert W. induction es as [|e es IH]; intros W I Rn Ej Ab Lj; cbn in Rn.
  { injection Rn as <-. exists []. split; [rewrite app_nil_r; reflexivity|intros pp ff ee []]. }
  destruct (sstep W e) as [W1|] eqn:S1; [|discriminate Rn]. pose proof (srinv_step W e W1 I S1) as I1.
  pose proof I as (Ri & Nf & Ns & _).
  assert (Kk : s_r (r_l (sr W1)) j = Some r /\ look (sm W1) j = Some x /\
              exists l, sfw W1 = sfw W ++ l /\ forall p f el, In (x, p, f, el) l -> el = false).
  { destruct W as [s m fc fe fw]; cbn [sr sm sfw] in *. destruct e as [i y|e|b g|b g]; cbn [sstep sr sm sfc sfe sfw] in S1.
    - destruct (look m i) eqn:Li; [discriminate S1|]. destruct (existsb _ m); [discriminate S1|]. cbn [andb negb] in S1.
      destruct (rstep s _) as [s'|] eqn:Rs; [|discriminate S1]. injection S1 as <-. cbn [sr sm sfw].
      split; [exact (r_keep_abort s _ s' j r Ri Rs Ej Ab)|]. split; [exact (look_app_some _ _ _ _ Lj)|].
      exists []. split; [rewrite app_nil_r; reflexivity|intros pp ff ee []].
    - destruct (is_start e); [discriminate S1|]. destruct (rstep s e) as [s'|] eqn:Rs; [|discriminate S1]. injection S1 as <-. cbn [sr sm sfw].
      split; [exact (r_keep_abort s e s' j r Ri Rs Ej Ab)|]. split; [exact Lj|].
      exists []. split; [rewrite app_nil_r; reflexivity|intros pp ff ee []].
    - sbreak S1. injection S1 as <-. cbn [sr sm sfw]. split; [exact Ej|]. split; [exact Lj|]. eexists. split; [reflexivity|].
      intros pp ff ee [Ee|[]]. injection Ee as Ex _ _ <-.
      match goal with |- selig _ ?jj = false => match goal with Lk : look m jj = Some _ |- _ =>
        assert (jj = j) by (subst; exact (nodup_snd_inj m _ j x Nf Ns (look_in _ _ _ Lk) (look_in _ _ _ Lj))) end end.
      subst. unfold selig. rewrite Ej, Ab. reflexivity.
    - sbreak S1. injection S1 as <-. cbn [sr sm sfw]. split; [exact Ej|]. split; [exact Lj|]. eexists. split; [reflexivity|].
      intros pp ff ee [Ee|[]]. injection Ee as Ex _ _ <-.
      match goal with |- selig _ ?jj = false => match goal with Lk : look m jj = Some _ |- _ =>
        assert (jj = j) by (subst; exact (nodup_snd_inj m _ j x Nf Ns (look_in _ _ _ Lk) (look_in _ _ _ Lj))) end end.
      subst. unfold selig. rewrite Ej, Ab. reflexivity. }
  destruct Kk as (Ej1 & Lj1 & l1 & E1 & B1). destruct (IH W1 I1 Rn Ej1 Ab Lj1) as (l2 & E2 & B2).
  exists (l1 ++ l2). rewrite E2, E1, app_assoc. split; [reflexivity|]. intros pp ff ee Ii. apply in_app_or in Ii as [Ii|Ii]; eauto.
Qed.

End SRoute.
