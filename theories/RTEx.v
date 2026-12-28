(** * RT-I: executions, and what HCC-X v0.1 says of them

    Each run is computed by [RTSys.step] from a start state, and each
    verdict is about [RTObs.observed_as] of that run: no proxy record is
    written by hand.

    | run | verdict |
    | two equal GETs, each answered with its own response ([right_way]) | safe |
    | the same in pieces of at most 7 octets ([in_pieces]) | safe |
    | the two answers exchanged ([crossed]) | violation, [Assoc] alone; both hops safe |
    | both streams answered with the first response ([doubled]) | violation, [Assoc] and [DupRelay] |
    | a response with no HTTP/2 form here, replaced by a 502 ([replaced]) | safe |
    | a request with no HTTP/1.1 form here, answered 501 ([own_answer]) | safe |
    | the responses read, no stream answered yet ([undecided]) | gap |

    [same_octets]: the first and the third run put the same octets on both
    connections and give the same observation of each hop.  Only the
    dataflow inside the gateway tells them apart.

    The same runs against the definitions of a right gateway and of a
    finished execution: [RTRightEx]. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Response HFUri HFSeq HFServerConn HFClientConn RefH2Watch RefH2Run XOne XOneView XOneH1B XOneH1Ex XOneH2 XOneDec XTwo XTwoHF RTSys RTObs.
From FvHttp Require RField5 SNField SFinal.
Import ListNotations String.StringSyntax.

(** ** Schedules
    Transport moves of at most [d] octets, whichever can be made. *)
Definition flows (d : nat) (y : core) : list move :=
  let c := y_c y in let dn := g_dn (y_g y) in let k := g_up (y_g y) in let s := y_o y in
  let left (a b : bytes) := Nat.min d (length b - length a) in
  [CliWrite (Nat.min d (match mux_next c with H2Write w => length w | _ => 0 end)); CliRead (left (k_heard (m_link c)) (wr dn)); CliShow;
   GWrite (Nat.min d (length (k_left dn))); GRead (left (k_heard dn) (wr (m_link c))); GHear; GSay;
   GUpWrite (Nat.min d (length (c_left k))); GUpRead (left (c_all k) (s_out s)); GPoll;
   OServe; OWrite (Nat.min d (length (s_left s))); ORead (left (s_all s) (c_out k))].
Fixpoint first_step (l : list move) (y : core) : option (core * list event) :=
  match l with [] => None | m :: l => match step m y with Some x => Some x | None => first_step l y end end.
(** Transport until nothing moves, then the next decision. *)
Fixpoint drive (fuel d : nat) (ds : list move) (t : list event) (y : core) : option (list event * core) :=
  match fuel with
  | 0 => None
  | S f => match first_step (flows d y) y with
           | Some (y', es) => drive f d ds (t ++ es) y'
           | None => match ds with
                     | [] => Some (t, y)
                     | m :: ds => match step m y with Some (y', es) => drive f d ds (t ++ es) y' | None => None end end end end.
Lemma first_step_ok l y y' es : first_step l y = Some (y', es) -> exists m, step m y = Some (y', es).
Proof. induction l as [|m l IH]; cbn [first_step]; [discriminate|]. destruct (step m y) eqn:E; [|exact IH]. intros [= ->]. eauto. Qed.
Theorem drive_exec jobs d : forall fuel ds t y t' y', Exec jobs t y -> drive fuel d ds t y = Some (t', y') -> Exec jobs t' y'.
Proof.
  induction fuel as [|f IH]; intros ds t y t' y' X E; cbn [drive] in E; [discriminate|].
  destruct (first_step _ _) as [[z es]|] eqn:F.
  - apply first_step_ok in F as [m F]. exact (IH _ _ _ _ _ (X_step _ _ _ _ _ _ X F) E).
  - destruct ds as [|m ds]; [injection E as <- <-; exact X|]. destruct (step m y) as [[z es]|] eqn:S; [|discriminate]. exact (IH _ _ _ _ _ (X_step _ _ _ _ _ _ X S) E).
Qed.
Definition go_on (jobs : list job) (fuel d : nat) (ds : list move) := match start jobs with Some y => drive fuel d ds [] y | None => None end.
Theorem go_on_exec jobs fuel d ds t y : go_on jobs fuel d ds = Some (t, y) -> Exec jobs t y.
Proof. unfold go_on. destruct (start jobs) as [z|] eqn:S; [|discriminate]. exact (drive_exec _ _ _ _ _ _ _ _ (X_start _ _ S)). Qed.


(** ** A test for the conversion *)
Definition fields_kept (fs gs : list field) : bool :=
  forallb (fun n => negb (SNField.e2e (RField5.opts_of fs) n) || (if list_eq_dec (list_eq_dec Byte.byte_eq_dec) (field_values n gs) (field_values n fs) then true else false)) (map (fun f => lower (fst f)) (fs ++ gs)).
Lemma fields_kept_ok fs gs : fields_kept fs gs = true -> RField5.fkept (RField5.opts_of fs) fs gs.
Proof.
  unfold fields_kept. intros H. rewrite forallb_forall in H. apply (RField5.fkept_by (map (fun f => lower (fst f)) (fs ++ gs))); [intros f I; now apply (in_map (fun f => lower (fst f)))|].
  apply Forall_forall. intros n I E. specialize (H n I). rewrite E in H. cbn [negb orb] in H. apply SNField.fkeep_eq. destruct (list_eq_dec _ _ _); [assumption|discriminate].
Qed.
Lemma fwd1_by a b : vrole a = vrole b -> vm a = vm b -> vt a = vt b -> vc a = vc b -> vtr b = Some [] ->
  match vf a, vf b with Some f, Some g => fields_kept f g | _, _ => false end = true -> fwd1 a b.
Proof.
  intros R M T C Tr F. split; [exact R|]. split; [intros x y E E'; congruence|]. split.
  { intros x y E E'. apply SFinal.tok_u_of_eq. congruence. }
  split; [intros x y E E'; rewrite E, E' in F; exact (fields_kept_ok _ _ F)|]. split; [intros x y E E'; congruence|]. intros x y _ E'. left. congruence.
Qed.

(** ** Proofs of verdicts *)
Ltac inl2 := repeat match goal with H : _ \/ _ |- _ => destruct H as [H|H] | H : False |- _ => destruct H end.
Ltac clean := repeat match goal with
  | H : (_, _) = (_, _) |- _ => injection H as; subst
  | H : Some _ = Some _ |- _ => injection H as; subst
  | H : _ = _ |- _ => progress subst
  end; try discriminate.
Ltac cbr := cbn [rk wk rs wi rv wv fst snd] in *.
Ltac turn_ok := cbn [fwdq fwdqx fwdr jd J21]; eexists; eexists; split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|apply fwd1_by; vm_compute; reflexivity]].
Ltac no_convq := let F := fresh in let X := fresh in let Y := fresh in let N := fresh in
  intros (? & ? & ? & ? & F & X & ? & Y & ? & N & _); cbn in F; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; turn_ok.
Ltac no_convr := let Y := fresh in let I := fresh in let X := fresh in let N := fresh in
  intros (? & ? & ? & Y & I & X & ? & N); cbn in I; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; turn_ok.
Ltac no_assoc := let Y := fresh in let I := fresh in let X := fresh in let N := fresh in
  intros (_ & ? & ? & ? & ? & ? & Y & ? & I & X & ? & ? & N); cbn in I; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; cbn; tauto.
Ltac here := first [eexists; split; [vm_compute; left; reflexivity|reflexivity] | eexists; split; [vm_compute; right; left; reflexivity|reflexivity]].
Ltac no_unrel := let Y := fresh in let I := fresh in let N := fresh in
  intros (_ & ? & ? & Y & I & N); cbn in I; vm_compute in Y; inl2; clean; apply N; here.
Ltac no_dangling := let F := fresh in let N := fresh in intros (? & ? & F & [(_ & N)|(_ & N)]); cbn in F; inl2; clean; apply N; vm_compute; tauto.
Ltac no_orphan := let K := fresh in let N := fresh in intros (_ & _ & ? & K & N & _); vm_compute in K; inl2; clean; apply N; cbn; tauto.
Ltac no_dup := let Y := fresh in let Y' := fresh in let N := fresh in let I := fresh in let I' := fresh in
  intros (? & ? & ? & Y & Y' & N & I & I'); vm_compute in Y, Y'; inl2; clean; cbn in I, I'; inl2; clean; apply N; reflexivity.
Ltac no_open := let F := fresh in let X := fresh in let Y := fresh in let N := fresh in
  intros (? & ? & ? & ? & F & X & ? & Y & ? & N & _ & _); cbn in F; vm_compute in X, Y; inl2; clean; cbr; clean; apply N; turn_ok.
Ltac hop_two := apply hsafe_of_safe;
  [apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity|meth|reflexivity|reflexivity|excl|excl|nobound|nobound|nocomp].
Ltac hop_one := apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity.
Ltac relayed_wit := first [eexists; split; [vm_compute; left; reflexivity|cbn; tauto] | eexists; split; [vm_compute; right; left; reflexivity|cbn; tauto]].
Ltac disposed := let X := fresh in let Fx := fresh in let S := fresh in
  intros ? X Fx ? S; vm_compute in X; inl2; clean; cbr; clean; first [left; relayed_wit | right; left; cbn; tauto].
Ltac fate_of := let K := fresh in intros ? K; vm_compute in K; inl2; clean;
  first [left; eexists; cbn; tauto | right; eexists; split; [vm_compute; left; reflexivity|split; [reflexivity|split; [cbn; tauto|reflexivity]]]].
Ltac sourced := let Y := fresh in intros ? Y; vm_compute in Y; inl2; clean; eexists; cbn; tauto.
Ltac well A B := split; [exact (proj1 A)|split; [exact (proj1 B)|split; apply inodup_ok; vm_compute; reflexivity]].
Ltac hops_ok A B := let H := fresh in intros [H|H]; [exact (proj1 (proj2 A) H)|exact (proj1 (proj2 B) H)].
Ltac safe_two A B := apply tsafe_of; [well A B|hops_ok A B|no_convq|no_convr|no_assoc|no_unrel|no_dangling|no_orphan|no_dup|
  split; [exact (proj2 (proj2 A))|split; [exact (proj2 (proj2 B))|split; [reflexivity|split; [reflexivity|split; [sourced|split; [fate_of|split; [no_open|disposed]]]]]]]].

(** ** The runs *)
Definition get (p : bytes) : job := (B "GET", B "a", p, []).
Definition twice := [get (B "/"); get (B "/")].
Definition both := [GFwd 1; GFwd 3].
Definition right_way := go_on twice 200 65536 (both ++ [GRelay 1 0; GRelay 3 1]).
Definition in_pieces := go_on twice 400 7 (both ++ [GRelay 1 0; GRelay 3 1]).
Definition crossed := go_on twice 200 65536 (both ++ [GRelay 1 1; GRelay 3 0]).
Definition doubled := go_on twice 200 65536 (both ++ [GRelay 1 0; GRelay 3 0]).
Definition replaced := go_on [get (B "/chunk")] 200 65536 [GFwd 1; GReplace 1 0 502].
Definition own_answer := go_on [(B "PUT", B "a", B "/", B "x")] 200 65536 [GOwn 1 501].
Definition undecided := go_on twice 200 65536 both.

Definition none_two : two (@obs view1) hobs := Two (Obs (Dir [] [] true true) (Dir [] [] true true) [] [] [] [] External External) (HObs (BDir [] [] None true true) (BDir [] [] None true true) [] [] [] [] [] External External false) [] true [] [] true [] [].
Definition seen_as (r : option (list event * core)) := match r with Some (t, y) => observed_as t y | None => none_two end.
Definition ends_as (r : option (list event * core)) := match r with Some (_, y) => mux_next (y_c y) | None => H2Read end.
Definition o_right := Eval vm_compute in seen_as right_way.
Definition o_crossed := Eval vm_compute in seen_as crossed.
Definition o_doubled := Eval vm_compute in seen_as doubled.
Definition o_replaced := Eval vm_compute in seen_as replaced.
Definition o_own := Eval vm_compute in seen_as own_answer.
Definition o_undecided := Eval vm_compute in seen_as undecided.

(** A verdict on a run: the run exists, its client is through, and the
    observation of it has the property. *)
Definition verdict (jobs : list job) (P : two (@obs view1) hobs -> Prop) : Prop :=
  exists t y, Exec jobs t y /\ mux_next (y_c y) = H2Finished /\ P (observed_as t y).
Lemma verdict_of jobs fuel d ds o (P : two (@obs view1) hobs -> Prop) : seen_as (go_on jobs fuel d ds) = o -> ends_as (go_on jobs fuel d ds) = H2Finished -> P o -> verdict jobs P.
Proof.
  intros E F H. destruct (go_on jobs fuel d ds) as [[t y]|] eqn:G; [|discriminate F]. exists t, y. split; [exact (go_on_exec _ _ _ _ _ _ G)|]. split; [exact F|]. cbn [seen_as] in E. rewrite E. exact H.
Qed.

Lemma right_hops : JSafe x1p (ta o_right) /\ JSafe h1p (tb o_right).
Proof. split; [hop_one|hop_two]. Qed.
Lemma right_safe : TSafe J21 o_right.
Proof. destruct right_hops as [A B]. safe_two A B. Qed.
Lemma replaced_hops : JSafe x1p (ta o_replaced) /\ JSafe h1p (tb o_replaced).
Proof. split; [hop_one|hop_two]. Qed.
Lemma replaced_safe : TSafe J21 o_replaced.
Proof. destruct replaced_hops as [A B]. safe_two A B. Qed.
Lemma own_hops : JSafe x1p (ta o_own) /\ JSafe h1p (tb o_own).
Proof. split; [hop_one|hop_two]. Qed.
Lemma own_safe : TSafe J21 o_own.
Proof. destruct own_hops as [A B]. safe_two A B. Qed.

Theorem right_way_safe : verdict twice (TSafe J21).
Proof. apply (verdict_of twice 200 65536 (both ++ [GRelay 1 0; GRelay 3 1]) o_right); [vm_compute; reflexivity|vm_compute; reflexivity|exact right_safe]. Qed.
Theorem in_pieces_safe : seen_as in_pieces = seen_as right_way.
Proof. vm_compute. reflexivity. Qed.
Theorem replaced_verdict : verdict [get (B "/chunk")] (fun t => TSafe J21 t /\ fr t = [((1, 0), Local)] /\ fd t = [((0, 0), Replaced)]).
Proof. apply (verdict_of [get (B "/chunk")] 200 65536 [GFwd 1; GReplace 1 0 502] o_replaced); [vm_compute; reflexivity|vm_compute; reflexivity|exact (conj replaced_safe (conj eq_refl eq_refl))]. Qed.
Theorem own_verdict : verdict [(B "PUT", B "a", B "/", B "x")] (fun t => TSafe J21 t /\ fr t = [((1, 0), Local)] /\ fq t = []).
Proof. apply (verdict_of [(B "PUT", B "a", B "/", B "x")] 200 65536 [GOwn 1 501] o_own); [vm_compute; reflexivity|vm_compute; reflexivity|exact (conj own_safe (conj eq_refl eq_refl))]. Qed.

(** ** Wrong pairings *)
Lemma crossed_hops : JSafe x1p (ta o_crossed) /\ JSafe h1p (tb o_crossed).
Proof. exact right_hops. Qed.
Lemma crossed_assoc : Assoc J21 o_crossed.
Proof.
  split; [reflexivity|]. eexists; exists (0, 1); eexists; exists 1, 1.
  split; [vm_compute; left; reflexivity|split; [reflexivity|split; [vm_compute; left; reflexivity|split; [vm_compute; right; left; reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
  cbn. intros H. inl2; clean.
Qed.
(** The one conflict is the association: every other kind is absent. *)
Lemma crossed_alone : TWF J21 o_crossed /\ ~ KDesync J21 o_crossed /\ ~ KConv J21 o_crossed /\ ~ Unrelayed J21 o_crossed /\ ~ Dangling J21 o_crossed /\ ~ Orphan J21 o_crossed /\ ~ DupRelay J21 o_crossed.
Proof.
  destruct crossed_hops as [A B]. split; [well A B|]. split; [hops_ok A B|]. split; [intros [H|H]; revert H; [no_convq|no_convr]|].
  split; [no_unrel|split; [no_dangling|split; [no_orphan|no_dup]]].
Qed.
Theorem crossed_viol : verdict twice (fun t => TViol J21 t /\ JSafe x1p (ta t) /\ JSafe h1p (tb t) /\ Assoc J21 t /\ ~ KDesync J21 t /\ ~ KConv J21 t).
Proof.
  apply (verdict_of twice 200 65536 (both ++ [GRelay 1 1; GRelay 3 0]) o_crossed); [vm_compute; reflexivity|vm_compute; reflexivity|].
  destruct crossed_hops as [A B]. destruct crossed_alone as (W & D & C & _). split; [split; [exact W|right; right; right; left; exact crossed_assoc]|]. exact (conj A (conj B (conj crossed_assoc (conj D C)))).
Qed.

Lemma doubled_hops : JSafe x1p (ta o_doubled) /\ JSafe h1p (tb o_doubled).
Proof. exact right_hops. Qed.
Theorem doubled_viol : verdict twice (fun t => TViol J21 t /\ JSafe x1p (ta t) /\ JSafe h1p (tb t) /\ Assoc J21 t /\ DupRelay J21 t).
Proof.
  apply (verdict_of twice 200 65536 (both ++ [GRelay 1 0; GRelay 3 0]) o_doubled); [vm_compute; reflexivity|vm_compute; reflexivity|].
  destruct doubled_hops as [A B].
  assert (S : Assoc J21 o_doubled).
  { split; [reflexivity|]. eexists; exists (0, 0); eexists; exists 3, 0.
    split; [vm_compute; right; left; reflexivity|split; [reflexivity|split; [vm_compute; right; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|split; [reflexivity|]]]]]].
    cbn. intros H. inl2; clean. }
  assert (D : DupRelay J21 o_doubled).
  { eexists; eexists; exists (0, 0). split; [vm_compute; left; reflexivity|split; [vm_compute; right; left; reflexivity|split; [cbn; discriminate|split; vm_compute; tauto]]]. }
  split; [split; [well A B|right; right; right; left; exact S]|]. exact (conj A (conj B (conj S D))).
Qed.

(** *** The octets do not tell *)
Definition logs (r : option (list event * core)) := match r with Some (t, y) => Some (y_c y, g_dn (y_g y), g_up (y_g y), y_o y) | None => None end.
Definition Same jobs (P Q : two (@obs view1) hobs -> Prop) := exists t y t' y', Exec jobs t y /\ Exec jobs t' y' /\
  y_c y = y_c y' /\ g_dn (y_g y) = g_dn (y_g y') /\ g_up (y_g y) = g_up (y_g y') /\ y_o y = y_o y' /\
  ta (observed_as t y) = ta (observed_as t' y') /\ tb (observed_as t y) = tb (observed_as t' y') /\ P (observed_as t y) /\ Q (observed_as t' y').
Lemma same_of jobs r r' o o' (P Q : two (@obs view1) hobs -> Prop) : (forall t y, r = Some (t, y) -> Exec jobs t y) -> (forall t y, r' = Some (t, y) -> Exec jobs t y) ->
  logs r = logs r' -> logs r <> None -> seen_as r = o -> seen_as r' = o' -> ta o = ta o' -> tb o = tb o' -> P o -> Q o' -> Same jobs P Q.
Proof.
  intros X X' L N E E' A B HP HQ. destruct r as [[t y]|]; [|now destruct N]. destruct r' as [[t' y']|]; [|discriminate L]. cbn [logs seen_as] in *. subst o o'.
  injection L as L1 L2 L3 L4. exists t, y, t', y'. auto 12.
Qed.
Theorem same_octets : Same twice (TSafe J21) (TViol J21).
Proof.
  apply (same_of twice (go_on twice 200 65536 (both ++ [GRelay 1 0; GRelay 3 1])) (go_on twice 200 65536 (both ++ [GRelay 1 1; GRelay 3 0])) o_right o_crossed);
    [exact (go_on_exec _ _ _ _)|exact (go_on_exec _ _ _ _)|vm_compute; reflexivity|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|reflexivity|reflexivity|exact right_safe|].
  destruct crossed_alone as (W & _). split; [exact W|right; right; right; left; exact crossed_assoc].
Qed.

(** ** A prefix *)
Lemma undecided_shape : TGap J21 o_undecided.
Proof.
  assert (B : JSafe h1p (tb o_undecided)) by hop_two.
  assert (Wa : WF (ta o_undecided)) by (apply wfb_ok; vm_compute; reflexivity).
  assert (Ca : ~ Conflict vok1 final1 (ta o_undecided)) by x1noconf.
  split; [split; [exact Wa|split; [exact (proj1 B)|split; apply inodup_ok; vm_compute; reflexivity]]|]. split.
  - intros [[H|H]|[H|[H|[H|[H|[H|[H|H]]]]]]]; [exact (Ca H)|exact (proj1 (proj2 B) H)|revert H; no_convq|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
  - intros (_ & _ & _ & _ & _ & _ & _ & D). destruct (D _ ltac:(vm_compute; left; reflexivity) ltac:(reflexivity) (0, 0) ltac:(reflexivity)) as [(y & Y & _)|[I|(I & _)]]; [destruct Y|destruct I|destruct I].
Qed.
Theorem undecided_gap : exists t y, Exec twice t y /\ mux_next (y_c y) = H2Read /\ TGap J21 (observed_as t y).
Proof.
  assert (G : forall r, (forall t y, r = Some (t, y) -> Exec twice t y) -> seen_as r = o_undecided -> ends_as r = H2Read -> r <> None -> exists t y, Exec twice t y /\ mux_next (y_c y) = H2Read /\ TGap J21 (observed_as t y)).
  { intros [[t y]|] X E F N; [|now destruct N]. exists t, y. split; [now apply X|]. split; [exact F|]. cbn [seen_as] in E. rewrite E. exact undecided_shape. }
  apply (G (go_on twice 200 65536 both)); [exact (go_on_exec _ _ _ _)|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
Qed.
