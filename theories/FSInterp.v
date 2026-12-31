(** * FS-I-B, FS11 to FS16: HTTP/1.1 conformance with the reading of the
      RFC as a parameter

    The readings and their standing are the user's rulings of 2026-12-31
    (docs/fs-i-a.md, sections 8 and 10).  Here each becomes a value, and
    each end has a conformance of its own.

    - [idle], [headr] (the server's), [creading] (the client's), [standing]
      and [idle_standing], [head_standing], [client_standing]: what may be
      chosen and how it was ruled.  [Formal]: every choice is Required or
      Admissible; [Open_]: none is a policy and one at least is Unresolved;
      [Policied]: one is a policy ([three_kinds]);
    - [ServerConf L i d l]: FS12.  [l] is the server's own events.  The
      rule on the idle 408 is looked at where the server decides, makes or
      sends it;
    - [ClientConf L i c l]: FS13.  [l] is the client's own events.
      [files_kept]: every client of HF files a response under its first
      unanswered request, and reads none when it has none (RFC 9112 section
      9.2), so [CFiles] adds nothing; [CRefuses] is the policy on top;
    - [HeadJoint]: what RFC 9110 section 9.3.2 asks of a response to a
      request that is a HEAD, which the server may not know.  It is about
      the run of both ends and is not a part of [ServerConf];
    - [Conf Ls Lc si ci c d t]: FS14.  Each end at its own level and with
      its own reading, the octets carried ([FSLocal.Net]), and
      [HeadJoint];
    - [old_cells], [old_h1], [old_late], [old_standing] (FS16): the 12 cells
      of HSD-III, their H₁ versions and the answer-time S₂ are instances,
      with the same runs.

    Which reading is inside which is [FSOrder]; that they differ is
    [FSApart].  None of [Desync], [Astray], [Made_in_turn] and
    [Used_as_filed] is used.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSRefuse TRStandard HSDInterp HSDZero HSDLate HSDH1 HSDWireSem FSHead FSLocal.
Import ListNotations. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** FS11: the choices and their standing *)
Inductive standing := Required | Admissible | Unresolved | Policy.
(** A 408 for a wait on which no octet has come: at any time (S₀); at the
    first entry only (S₁); not if none had come when the server decided,
    made, or began to send it (S₂). *)
Inductive idle := WAny | WFirst | WDecide | WMake | WSend.
(** Content in a response to a HEAD: none where the server knew the
    method (H₀); none sent (H₁, what is sent); none made (H₁, the text);
    none in any response made before the method was fixed (H₂). *)
Inductive headr := HKnown | HSent | HMade | HBare.
Record sreading := mkS { idle_of : idle; head_of : headr }.
(** The client files a 408 as any other response, or refuses one when it
    has a single request outstanding. *)
Inductive creading := CFiles | CRefuses.
Definition idle_standing (z : idle) : standing := match z with WAny | WMake | WSend => Admissible | WDecide => Unresolved | WFirst => Policy end.
Definition head_standing (h : headr) : standing := match h with HSent => Admissible | HKnown | HMade => Unresolved | HBare => Policy end.
Definition client_standing (x : creading) : standing := match x with CFiles => Required | CRefuses => Policy end.
Definition ruled (x : standing) : Prop := x = Required \/ x = Admissible.
Definition choices (si : sreading) (ci : creading) : list standing := [idle_standing (idle_of si); head_standing (head_of si); client_standing ci].
Definition Formal si ci : Prop := Forall ruled (choices si ci).
Definition Open_ si ci : Prop := ~ In Policy (choices si ci) /\ In Unresolved (choices si ci).
Definition Policied si ci : Prop := In Policy (choices si ci).
Theorem three_kinds si ci : (Formal si ci /\ ~ Open_ si ci /\ ~ Policied si ci) \/ (~ Formal si ci /\ Open_ si ci /\ ~ Policied si ci) \/ (~ Formal si ci /\ ~ Open_ si ci /\ Policied si ci).
Proof.
  assert (F : Formal si ci <-> ~ In Policy (choices si ci) /\ ~ In Unresolved (choices si ci)).
  { unfold Formal. rewrite Forall_forall. split; [intros H; split; intros I; destruct (H _ I) as [E|E]; discriminate E|]. intros (P & U) x I. destruct x; [now left|now right|destruct (U I)|destruct (P I)]. }
  unfold Open_, Policied. rewrite F. destruct (in_dec (fun a b : standing => ltac:(decide equality)) Policy (choices si ci)), (in_dec (fun a b : standing => ltac:(decide equality)) Unresolved (choices si ci)); tauto.
Qed.
(** The formal readings, all of them. *)
Theorem formal_is si ci : Formal si ci <-> (idle_of si = WAny \/ idle_of si = WMake \/ idle_of si = WSend) /\ head_of si = HSent /\ ci = CFiles.
Proof.
  destruct si as [z h]. cbn [idle_of head_of]. split.
  - intros F. unfold Formal, choices in F. cbn [idle_of head_of] in F. inversion F as [|? ? A F1]; subst. inversion F1 as [|? ? B F2]; subst. inversion F2 as [|? ? C _]; subst.
    destruct z, h, ci; cbn in A, B, C; try (destruct A as [A|A]; discriminate A); try (destruct B as [B|B]; discriminate B); try (destruct C as [C|C]; discriminate C); auto.
  - intros (Z & -> & ->). unfold Formal, choices. cbn [idle_of head_of]. apply Forall_cons; [destruct Z as [-> |[-> | ->]]; now right|]. apply Forall_cons; [now right|]. apply Forall_cons; [now left|apply Forall_nil].
Qed.

(** ** FS12: the server, by its own events *)
(** No octet had come at the decision that made entry [j] ([ZeroWait]). *)
Definition Zero (h : list xev) (j : nat) : Prop :=
  exists h1 m a z md b h2, h = h1 ++ XsTake j (Idled m) a z md b :: h2 /\ s_in (sreplay h1) = [].
(** Entry [j] is such a wait and still no octet has come. *)
Definition Unheard (h : list xev) (j : nat) : Prop := (exists m, nth_error (s_log (sreplay h)) j = Some (Idled m)) /\ s_in (sreplay h) = [].
(** The write [v] after [h] has the first octet of [g]. *)
Definition Starts (h : list xev) (v : bytes) (g : rinst) : Prop := In g (gens h) /\ len (s_out (sreplay h)) <= ri_at g < len (s_out (sreplay h)) + len v.
Definition IdleStep (z : idle) (h : list xev) (e : xev) : Prop :=
  match z with
  | WAny => True
  | WFirst => forall j gs w, e = XsAnswer j gs w -> Zero h j -> j = 0
  | WDecide => forall j gs w, e = XsAnswer j gs w -> ~ Zero h j
  | WMake => forall j gs w, e = XsAnswer j gs w -> ~ Unheard h j
  | WSend => forall v g, e = XsWrite v -> Starts h v g -> ~ Unheard h (ri_group g)
  end.
(** H₂: a response for an entry that was taken before the method was fixed
    ends with its header section. *)
Definition Bare (l : list xev) : Prop :=
  forall g h1 en a z md b h2, In g (gens l) -> l = h1 ++ XsTake (ri_group g) en a z md b :: h2 ->
    match en with Took _ => True | Refused _ m => MethodFixed (s_in (sreplay h1)) m \/ WireHead g | Idled _ => WireHead g end.
Definition HeadLocal (h : headr) (l : list xev) : Prop := match h with HBare => Bare l | _ => True end.
Definition ServerConf (L : lvl) (i : sreading) (d : scfg) (l : list xev) : Prop :=
  LimitsOk (k_lim d) /\ (L = LShould -> obeys (k_lv d) Should) /\ SLocal d l /\
  Every (fun h e => RefusalStep d (sreplay h) (sreplay (h ++ [e]))) l /\ Every (IdleStep (idle_of i)) l /\ HeadLocal (head_of i) l.

(** ** FS13: the client, by its own events *)
Definition ClientStep (x : creading) (h : list xev) (e : xev) : Prop := match x with CFiles => True | CRefuses => ~ UseFinal408 (kreplay h) e end.
Definition ClientConf (L : lvl) (x : creading) (c : ccfg) (l : list xev) : Prop :=
  (L = LShould -> obeys (c_lv c) Should) /\ KLocal c l /\ Every (ClientStep x) l.

(** RFC 9112 section 9.2, counted from the events alone: the requests
    begun, and those that have their final response. *)
Definition begun_ (h : list xev) : nat := len (filter (fun e => match e with XcStart _ _ _ _ => true | _ => false end) h).
Definition answered_ (h : list xev) : nat := len (filter (fun e => match e with XcRead _ _ _ _ fin _ | XcSkip _ _ _ _ fin _ => fin | _ => false end) h).
Definition Files (h : list xev) (e : xev) : Prop :=
  match e with XcRead i _ _ _ _ _ | XcSkip i _ _ _ _ _ => i = answered_ h /\ answered_ h < begun_ h | XcExtra _ _ => answered_ h = begun_ h | _ => True end.
Lemma client_counts c l : KLocal c l -> len (c_sent (kreplay l)) = begun_ l /\ len (c_wait (kreplay l)) + answered_ l = begun_ l.
Proof.
  unfold KLocal. induction l as [|e l IH] using rev_ind; [split; reflexivity|]. rewrite every_snoc. intros (K & _ & O & F). destruct (IH K) as (A & B).
  rewrite kreplay_snoc. unfold begun_, answered_ in *. rewrite !filter_app, !length_app. unfold kfacts in F. cbn [fst] in F.
  destruct e; cbn [kapply with_mode c_sent c_wait filter xfacts fst] in *; rewrite ?length_app; cbn [List.length] in *; try lia.
  - destruct F as (_ & _ & _ & q & os & W & _). rewrite W in B; try rewrite W. destruct fin; cbn [tl List.length] in *; lia.
  - destruct F as (_ & _ & _ & q & os & W & _). rewrite W in B; try rewrite W. destruct fin; cbn [tl List.length] in *; lia.
Qed.
Theorem files_kept c l : KLocal c l -> Every Files l.
Proof.
  unfold KLocal. induction l as [|e l IH] using rev_ind; [intros _; apply every_nil|]. rewrite !every_snoc. intros (K & _ & O & F). split; [exact (IH K)|].
  destruct (client_counts _ _ K) as (A & B). unfold kfacts in F. cbn [fst] in F. destruct e; try exact I; cbn [xfacts fst] in F; cbn [Files].
  - destruct F as (-> & _ & _ & q & os & W & _). unfold c_owner. rewrite W in B; try rewrite W. cbn [List.length] in *. lia.
  - destruct F as (-> & _ & _ & q & os & W & _). unfold c_owner. rewrite W in B; try rewrite W. cbn [List.length] in *. lia.
  - destruct F as (_ & _ & W). rewrite W in B; try rewrite W. cbn [List.length] in *. lia.
Qed.

(** ** The two roles under one name *)
Inductive role := Client | Server.
Definition reading_of (r : role) : Type := match r with Client => creading | Server => sreading end.
Definition cfg_of (r : role) : Type := match r with Client => ccfg | Server => scfg end.
Definition Conforms (r : role) : lvl -> reading_of r -> cfg_of r -> list xev -> Prop := match r with Client => ClientConf | Server => ServerConf end.

(** ** FS14: both on one connection *)
Definition HeadJoint (h : headr) (t : list xev) : Prop := match h with HSent => H1sent t | HMade => H1wire t | HKnown | HBare => True end.
Definition Conf (Ls Lc : lvl) (si : sreading) (ci : creading) (c : ccfg) (d : scfg) (t : list xev) : Prop :=
  Conforms Client Lc ci c (kevs t) /\ Conforms Server Ls si d (sevs t) /\ Net t /\ HeadJoint (head_of si) t.
Theorem conf_run Ls Lc si ci c d t : Conf Ls Lc si ci c d t -> XRun c d t (replay t).
Proof. intros ((_ & K & _) & (_ & _ & S & _) & N & _). apply run_ends. auto. Qed.
(** The readings of the two ends do not touch each other. *)
Theorem conf_mix Ls Lc si ci Ls' Lc' si' ci' c d t : Conf Ls Lc si ci c d t -> Conf Ls' Lc' si' ci' c d t -> Conf Ls Lc' si ci' c d t.
Proof. intros (_ & S & N & H) (K & _). exact (conj K (conj S (conj N H))). Qed.

(** ** FS16: what was there before *)
Definition of_z (z : zchoice) : idle := match z with ZAny => WAny | ZFirst => WFirst | ZNone => WDecide end.
Definition of_c (x : choice) : creading := match x with Lax => CFiles | Strict => CRefuses end.
Lemma refusal_part d t : StepOk RefusalStep d t <-> Every (fun h e => RefusalStep d (sreplay h) (sreplay (h ++ [e]))) (sevs t).
Proof.
  unfold StepOk. change (Every (fun h e => RefusalStep d (snd (replay h)) (snd (replay (h ++ [e])))) t <-> Every (fun h e => RefusalStep d (sreplay h) (sreplay (h ++ [e]))) (sevs t)).
  apply every_server; intros h e E.
  - rewrite !replay_server, sevs_app, sevs_one, E, app_nil_r. apply refusal_same.
  - rewrite !replay_server, sevs_app, sevs_one, E. reflexivity.
Qed.
Lemma zero_part h j : ZeroWait h j <-> Zero (sevs h) j.
Proof.
  split.
  - intros (k & m & a & e & md & b & N & E). apply nth_error_split in N as (h1 & h2 & -> & L). rewrite firstn_app, <- L, Nat.sub_diag, firstn_all in E. cbn in E. rewrite app_nil_r in E.
    exists (sevs h1), m, a, e, md, b, (sevs h2). split; [rewrite sevs_app; reflexivity|]. rewrite <- replay_server. exact E.
  - intros (h1 & m & a & e & md & b & h2 & E & Z). destruct (part_split _ _ _ _ _ E) as (t1 & t2 & -> & E1 & _). exists (len t1), m, a, e, md, b.
    split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r, replay_server. unfold sevs. rewrite E1. exact Z.
Qed.
Lemma answer_only e j gs w : e = XsAnswer j gs w -> server_ev e = true. Proof. intros ->. reflexivity. Qed.
Lemma zrule_part z t : ZRule z t <-> Every (IdleStep (of_z z)) (sevs t).
Proof.
  assert (S0 : ZRule z t <-> Every (fun h e => forall j, AnswersZero h e j -> ZOk z j) t) by (split; [intros H n e N j A; exact (H n e j N A)|intros H n e j N A; exact (H n e N j A)]).
  rewrite S0. apply every_server; intros h e E.
  - intros j ((gs & w & ->) & _). discriminate E.
  - assert (Q : forall j, AnswersZero h e j <-> (exists gs w, e = XsAnswer j gs w) /\ Zero (sevs h) j) by (intros j; unfold AnswersZero; rewrite zero_part; reflexivity).
    destruct z; cbn [of_z IdleStep ZOk]; split; try (intros _; exact I); try (intros _ j _; exact I).
    + intros H j gs w Ee Z. apply H. apply Q. split; [eauto|exact Z].
    + intros H j A. apply Q in A as ((gs & w & Ee) & Z). exact (H _ _ _ Ee Z).
    + intros H j gs w Ee Z. apply (H j). apply Q. split; [eauto|exact Z].
    + intros H j A. apply Q in A as ((gs & w & Ee) & Z). exact (H _ _ _ Ee Z).
Qed.
Lemma late_part t : ZRuleAt ZNone t <-> Every (IdleStep WMake) (sevs t).
Proof.
  assert (S0 : ZRuleAt ZNone t <-> Every (fun h e => forall j, AnswersZeroAt h e j -> False) t) by (split; [intros H n e N j A; exact (H n e j N A)|intros H n e j N A; exact (H n e N j A)]).
  rewrite S0. apply every_server; intros h e E.
  - intros j ((gs & w & ->) & _). discriminate E.
  - unfold AnswersZeroAt. cbn [IdleStep]. unfold Unheard. rewrite <- replay_server. split.
    + intros H j gs w Ee (M & Z). apply (H j). split; [eauto|auto].
    + intros H j ((gs & w & Ee) & M & Z). exact (H _ _ _ Ee (conj M Z)).
Qed.
Lemma cview_part (Q : cconn -> xev -> Prop) t : Forall (fun p => Q (fst p) (snd p)) (cview t) <-> Every (fun h e => Q (kreplay h) e) (kevs t).
Proof.
  rewrite <- (every_client _ (fun h e => server_ev e = false -> Q (kreplay (kevs h)) e)).
  2: { intros h e E X. congruence. }
  2: { intros h e E. tauto. }
  assert (V : forall t e, cview (t ++ [e]) = cview t ++ (if server_ev e then [] else [(fst (replay t), e)])).
  { intros t0 e. unfold cview, replay. generalize jfresh. induction t0 as [|x t0 IH]; intros b; cbn [app cview_from fold_left]; [rewrite app_nil_r; reflexivity|]. rewrite IH, app_assoc. reflexivity. }
  induction t as [|e t IH] using rev_ind; [split; [intros _; apply every_nil|constructor]|]. rewrite V, Forall_app, every_snoc, IH. destruct (server_ev e) eqn:E.
  - split; [intros (A & _); split; [exact A|congruence]|intros (A & _); split; [exact A|constructor]].
  - rewrite replay_client. split; [intros (A & B); split; [exact A|]; inversion B; auto|intros (A & B); split; [exact A|]; constructor; [exact (B eq_refl)|constructor]].
Qed.
Lemma crule_part x t : CRule x t <-> Every (ClientStep (of_c x)) (kevs t).
Proof. destruct x; cbn [CRule of_c]; [split; [intros _ n e _; exact I|intros _; exact I]|]. unfold ClientStrict. rewrite (cview_part (fun k e => ~ UseFinal408 k e)). reflexivity. Qed.
Lemma base_part L c d t : Base L c d t <-> XRun c d t (replay t) /\ LimitsOk (k_lim d) /\ StepOk RefusalStep d t /\ (L = LShould -> obeys (c_lv c) Should) /\ (L = LShould -> obeys (k_lv d) Should).
Proof. destruct L; cbn [Base]; unfold TraceBoth, TraceRfc; split; [intros (A & B & C); refine (conj B (conj A (conj C (conj _ _)))); intros X; discriminate X|tauto|tauto|intros (A & B & C & D & E); auto 6]. Qed.
(** Any domain that is [Base] with an idle rule, a rule of the client and
    a duty on HEAD. *)
Lemma conf_base L z h ci c d t : Conf L L (mkS z h) ci c d t <-> Base L c d t /\ Every (IdleStep z) (sevs t) /\ Every (ClientStep ci) (kevs t) /\ HeadLocal h (sevs t) /\ HeadJoint h t.
Proof. unfold Conf. cbn [Conforms idle_of head_of]. unfold ClientConf, ServerConf. cbn [idle_of head_of]. rewrite base_part, run_ends, <- refusal_part. tauto. Qed.

(** The 12 cells of HSD-III: two levels, three readings of the idle 408
    and two clients, all with H₀. *)
Theorem old_cells L z x c d t : AdmitZ L z x c d t <-> Conf L L (mkS (of_z z) HKnown) (of_c x) c d t.
Proof. rewrite conf_base. unfold AdmitZ. rewrite zrule_part, crule_part. cbn [HeadLocal HeadJoint]. tauto. Qed.
(** The same 12 with H₁ on the text made. *)
Theorem old_h1 L z x c d t : AdmitH1 L z x c d t <-> Conf L L (mkS (of_z z) HMade) (of_c x) c d t.
Proof.
  rewrite conf_base. unfold AdmitH1, AdmitZ. rewrite zrule_part, crule_part. cbn [HeadLocal HeadJoint]. split.
  - intros ((B & Z & C) & (_ & W)). auto 6.
  - intros (B & Z & C & _ & W). split; [auto|]. apply (h1_is_wire c d t (replay t)); [|exact W]. apply base_part in B. tauto.
Qed.
(** S₂ judged at the answer. *)
Theorem old_late L x c d t : AdmitAt L ZNone x c d t <-> Conf L L (mkS WMake HKnown) (of_c x) c d t.
Proof. rewrite conf_base. unfold AdmitAt. rewrite late_part, crule_part. cbn [HeadLocal HeadJoint]. tauto. Qed.
(** Not one of the 24 old cells has a formal reading: H₀ and H₁ on the
    text are Unresolved.  And which kind each is. *)
Theorem old_standing z x h : h = HKnown \/ h = HMade -> ~ Formal (mkS (of_z z) h) (of_c x) /\ (Policied (mkS (of_z z) h) (of_c x) <-> z = ZFirst \/ x = Strict).
Proof.
  intros Hh. split.
  - intros F. apply formal_is in F as (_ & E & _). cbn in E. destruct Hh as [-> | ->]; discriminate E.
  - unfold Policied, choices. cbn [idle_of head_of]. destruct Hh as [-> | ->], z, x; cbn; intuition discriminate.
Qed.
