(** How an HTTP/2 connection ends.

    A controller leaves [Live] in one of three ways ([runs_end]): the
    client has nothing more to learn ([Done] by [pump]), the other side has
    closed, or a frame of the peer does not pass HF's audit ([Failed]).
    There is no fourth: a program never stops over a frame of its own
    ([RefH2Safe.never_stuck]). At the end everything due had been said, and
    the last thing said is a GOAWAY with the error of the reason and the
    highest stream of the peer that was seen (RFC 9113 §§5.4.1, 6.8).

    [ground] says what each reason stands for, on the octets received, and
    in which class it falls. The audit is sound and not proved complete, so
    a refusal alone does not prove a fault of the peer:

    - with [Violation] HF shows a broken rule without the audit
      ([blame_shown]), and only then does the GOAWAY name an error of the
      peer ([no_false_blame]);
    - with [LocalLimit] HF admits what came and a bound of this endpoint
      stands against it;
    - with [AuditOnly] the audit has refused it, and no more is claimed.

    RFC 9113 §5.4.1 lets an endpoint treat a stream error as one of the
    connection, and end a connection at any time. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFH2State HFH2Push HFH2EnvelopeSignals HFH2AuditSession HFH2ControlSettings RefH2Message RefH2Watch RefH2Fault RefH2Wire RefH2Run RefH2Safe.
From FvHttp Require HFH2StateErrors HFH2Envelope HFH2Frames HFH2DebtHistory HFHpack RefH2.
Import ListNotations.

(** ** Grounds *)
Definition blocked h pl w := match HFH2Envelope.to_block true h pl with inl _ => True
  | inr f => exists e, HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = HFH2Frames.ConnectionError e end.
(** The first check of the audit that does not pass. *)
Definition stage who app c (h : HFH2Envelope.header) pl w : Prop :=
  match c with
  | Block => blocked h pl w
  | _ => exists f ctx part item, HFH2Envelope.to_block true h pl = inr f /\ HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = HFH2Frames.Advanced ctx part item /\
      match c with
      | Block => False
      | Settings => settle who Remote h pl (w_ctl w) ctx (w_out w) (w_due w) = None
      | Unhandled => seen_as who Remote h pl item (streams_of w) = None
      | Credit => forall u, HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame HFH2DebtHistory.In_ h pl]) = HFH2DebtHistory.Fine u -> keeps Remote h (w_flow w) u = false
      | State => exists os, seen_as who Remote h pl item (streams_of w) = Some os /\ goes who (w_snap w) os = None
      | Meaning => exists os s, seen_as who Remote h pl item (streams_of w) = Some os /\ goes who (w_snap w) os = Some s /\
          judges who app s (w_seen w ++ os) os && forallb (speaks who) os = false end end.
Definition ground who k r : Prop :=
  match r with
  | NotHttp2 => k_magic k = true /\ (forall z, k_rest k <> magic ++ z) /\ forall z, k_rest k ++ z <> magic
  | BadFrame f => HFH2Envelope.extract 16384 (k_rest k) = HFH2Envelope.Error f
  | Refused c e v => exists h pl rest, HFH2Envelope.extract 16384 (k_rest k) = HFH2Envelope.Packet h pl rest /\
      observe who (judge who) Remote h pl (k_watch k) = None /\ stage who (judge who) c h pl (k_watch k) /\
      match v with
      | Violation => breach who h pl (k_watch k)
      | LocalLimit => limited who h pl (k_watch k) /\ e = HFH2StateErrors.InternalError
      | AuditOnly => e = HFH2StateErrors.InternalError end
  | Stuck => False end.
Lemma expect_other p : forall x e, expect false p x = HFH2Control.Failed e -> (forall z, x <> p ++ z) /\ forall z, x ++ z <> p.
Proof.
  induction p as [|a p IH]; intros x e; cbn [expect]; [discriminate|]. destruct x as [|b x]; [discriminate|]. destruct (byte_eqb a b) eqn:E.
  - intros H. destruct (IH _ _ H) as [A B]. split; intros z Z; cbn [app] in Z; injection Z as _ Z; [exact (A _ Z)|exact (B _ Z)].
  - intros _. split; intros z Z; cbn [app] in Z; injection Z as Z _; subst b; rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E; discriminate.
Qed.
Lemma refused_at who app h pl w c : HFH2Envelope.check 16384 h = None -> HFH2Envelope.size h = Z.of_nat (length pl) ->
  observe who app Remote h pl w = None -> fst (stopped who h pl w) = c -> stage who app c h pl w.
Proof.
  intros C Z0 O R. unfold observe in O. rewrite C, Z0, Z.eqb_refl in O. cbn [andb way] in O. unfold stopped in R. cbn [way] in R.
  destruct (HFH2Envelope.to_block true h pl) as [f|f] eqn:B; [cbn [fst] in R; subst c; cbn; unfold blocked; now rewrite B|].
  destruct (HFH2Frames.step _ _ _ _ _) as [ctx part item|er] eqn:S.
  2: { assert (c = Block) as -> by (destruct er; now rewrite <- R). cbn. unfold blocked. rewrite B, S. eauto. }
  destruct (settle _ _ _ _ _ _ _ _) as [[[[a b] d] g]|] eqn:T; [|cbn [fst] in R; subst c; exists f,ctx,part,item; auto].
  destruct (seen_as _ _ _ _ _ _) as [os|] eqn:N; [|cbn [fst] in R; subst c; exists f,ctx,part,item; auto].
  destruct (HFH2DebtHistory.run _ _) as [u| | |] eqn:F.
  2,3,4: cbn [fst] in R; subst c; exists f,ctx,part,item; split; [exact B|]; split; [exact S|]; intros u X; rewrite F in X; discriminate X.
  destruct (keeps _ _ _ _) eqn:K.
  2: { cbn [fst] in R. subst c. exists f,ctx,part,item. split; [exact B|]. split; [exact S|]. intros v X. rewrite F in X. injection X as <-. exact K. }
  destruct (goes _ _ _) as [s|] eqn:G; cbn [fst] in R; subst c; exists f,ctx,part,item; (split; [exact B|]; split; [exact S|]).
  - exists os,s. split; [exact N|]. split; [exact G|]. cbv zeta in O. rewrite andb_true_r in O. now destruct (_ && _).
  - eauto.
Qed.
Theorem stops_grounded who k r : hear who (judge who) k = Stop r -> ground who k r.
Proof.
  unfold hear. destruct (k_magic k) eqn:M.
  - destruct (expect _ _ _) as [|e|? ?] eqn:X; try discriminate. intros [= <-]. split; [exact M|exact (expect_other _ _ _ X)].
  - destruct (HFH2Envelope.extract _ _) as [|f|h pl rest] eqn:X; try discriminate; [now intros [= <-]|].
    destruct (observe _ _ _ _ _ _) eqn:O; [discriminate|]. intros [= <-]. unfold refusal.
    exists h,pl,rest. split; [exact X|]. split; [exact O|]. split.
    2: { destruct (verdict_of who h pl (k_watch k)) eqn:V; [now apply verdict_breach|split; [now apply verdict_limited|reflexivity]|reflexivity]. } destruct (HFH2Envelope.extracted _ _ _ _ _ X) as (C & L & _). eapply refused_at; [exact C| |exact O|reflexivity].
    rewrite L. assert (P : (0 <= HFH2Envelope.size h)%Z).
    { clear - X. destruct (k_rest k) as [|a [|b [|c [|t [|f [|i [|j [|q [|l x]]]]]]]]]; try discriminate. cbn [HFH2Envelope.extract] in X.
      destruct (HFH2Envelope.check _ _); [discriminate|]. cbv zeta in X. destruct (Nat.ltb _ _); [discriminate|]. injection X as <- _ _.
      cbn. unfold HFH2Control.u24, HFH2Control.u16, HFH2Control.u8. lia. }
    lia.
Qed.
(** A step names one reason, and none if the audit takes what came. *)
Theorem one_ground who k r r' : hear who (judge who) k = Stop r -> hear who (judge who) k = Stop r' -> r = r'.
Proof. congruence. Qed.

(** A fault of the peer that HF shows without the audit of [RefH2Watch]:
    octets that begin no HTTP/2 connection, a frame that HF's envelope
    does not admit, or one of the rules in [breach]. *)
Definition broken who k : Prop :=
  k_magic k = true /\ (forall z, k_rest k <> magic ++ z) /\ (forall z, k_rest k ++ z <> magic) \/
  (exists f, HFH2Envelope.extract 16384 (k_rest k) = HFH2Envelope.Error f) \/
  exists h pl rest, HFH2Envelope.extract 16384 (k_rest k) = HFH2Envelope.Packet h pl rest /\ breach who h pl (k_watch k).
Theorem blame_shown who k r : ground who k r -> blame r = Violation -> broken who k.
Proof.
  destruct r as [|f|c e v|]; cbn [ground blame]; intros G B; [left; exact G|right; left; eauto| |discriminate].
  destruct G as (h & pl & rest & X & _ & _ & G). rewrite B in G. right. right. eauto.
Qed.
(** Without such a fault the GOAWAY says INTERNAL_ERROR. *)
Theorem no_false_blame who k r : ground who k r -> blame r <> Violation -> reason_number r = 2%Z.
Proof.
  destruct r as [|f|c e v|]; cbn [ground blame]; intros G B; try now destruct B.
  destruct G as (h & pl & rest & _ & _ & _ & G). destruct v; [now destruct B|destruct G as [_ ->]|subst e]; reflexivity.
Qed.

(** The three classes together. *)
Definition classed who k r := match blame r with
  | Violation => broken who k
  | LocalLimit => (exists h pl, limited who h pl (k_watch k)) /\ reason_number r = 2%Z
  | AuditOnly => reason_number r = 2%Z end.
Theorem ground_classed who k r : ground who k r -> classed who k r.
Proof.
  intros G. unfold classed. destruct (blame r) eqn:B; [exact (blame_shown _ _ _ G B)| |apply (no_false_blame _ _ _ G); congruence].
  split; [|apply (no_false_blame _ _ _ G); congruence]. destruct r as [|f|c e v|]; try discriminate B. cbn [blame] in B. subst v. destruct G as (h & pl & rest & _ & _ & _ & L & _). eauto.
Qed.

(** ** The end of a run *)
(** The last word, and that it changes nothing in what was exchanged. *)
Record parted who n k0 k : Prop := {
  pt_said : k_said k = k_said k0 ++ octets_of (farewell who n (k_watch k0));
  pt_heard : k_heard k = k_heard k0;
  pt_seen : w_seen (k_watch k) = w_seen (k_watch k0) /\ w_snap (k_watch k) = w_snap (k_watch k0) }.
(** [k0]: the connection when it was decided. *)
Record last_step who jobs k0 k ph : Prop := {
  ls_well : well who jobs (k_watch k0);
  ls_quiet : next_out who jobs (k_watch k0) = None;
  ls_how : match ph with
    | Live => False
    | Done => through who jobs (k_watch k0) = true /\ parted who 0 k0 k
    | Failed r => through who jobs (k_watch k0) = false /\ hear who (judge who) k0 = Stop r /\ ground who k0 r /\
        (r = NotHttp2 /\ k_said k = k_said k0 /\ k_heard k = k_heard k0 /\ k_watch k = k_watch k0 \/ r <> NotHttp2 /\ parted who (reason_number r) k0 k) end }.
Lemma leave_parts who jobs n k : well who jobs (k_watch k) -> (0 <= n < 2147483648)%Z -> parted who n k (leave who n k).
Proof.
  intros W N. destruct (farewell_said who jobs _ n W N) as (w & S & A & B). destruct (say_does _ _ _ _ _ S) as (k' & S' & E & _).
  unfold leave. rewrite S'. apply say_fields in S' as (H & D & _). constructor; rewrite ?E; auto.
Qed.
Lemma code_range c : (0 <= code_number c < 2147483648)%Z.
Proof. destruct c; cbn; lia. Qed.
Theorem pump_ends fuel who jobs : fit_jobs who jobs -> forall k k' ph, well who jobs (k_watch k) -> size_of k < fuel -> pump fuel who jobs k = (k',ph) ->
  ph <> Live -> exists k0, last_step who jobs k0 k' ph.
Proof.
  intros Fj. induction fuel as [|n IH]; intros k k' ph W Z0 P L; [lia|]. cbn [pump] in P. destruct (next_out who jobs (k_watch k)) as [f|] eqn:N.
  - destruct (said_well _ _ _ _ Fj W N) as (w & Sw & Ww). destruct (say_does _ _ _ _ _ Sw) as (k2 & S & E & _). rewrite S in P. injection P as <- <-. now destruct L.
  - destruct (through _ _ _) eqn:Th.
    + injection P as <- <-. exists k. constructor; auto. split; [exact Th|]. apply (leave_parts _ jobs); [exact W|lia].
    + destruct (hear _ _ _) as [|r|k2] eqn:H.
      * injection P as _ <-. now destruct L.
      * injection P as <- <-. exists k. constructor; auto. split; [exact Th|]. split; [exact H|]. pose proof (stops_grounded _ _ _ H) as G. split; [exact G|].
        destruct r as [|f|c e v|]; cbn [give_up]; [left; auto|right..]; (split; [discriminate|]); apply (leave_parts _ jobs); try exact W; try apply code_range. cbn. lia.
      * destruct (hear_well _ _ _ _ W N H) as [W2 L2]. apply (IH k2 k' ph W2); [lia|exact P|exact L].
Qed.
(** The ways to leave [Live]. *)
Definition ended t m := (exists k0, last_step (m_who m) (m_jobs m) k0 (m_link m) (m_phase m)) \/
  In End t /\ m_phase m = Done /\ k_left (m_link m) = [] /\ well (m_who m) (m_jobs m) (k_watch (m_link m)) /\ quiet (m_who m) (m_jobs m) (m_link m).
Lemma forward_ends t m k : fit_jobs (m_who m) (m_jobs m) -> well (m_who m) (m_jobs m) (k_watch k) -> m_phase (go_forward m k) <> Live -> ended t (go_forward m k).
Proof.
  intros Fj W. unfold go_forward. destruct (pump _ _ _ _) as [k' ph] eqn:P. cbn [m_phase]. intros L. left. cbn [m_who m_jobs m_link m_phase].
  eapply pump_ends; [exact Fj|exact W| |exact P|exact L]. unfold fuel_for, size_of. destruct (k_magic k); lia.
Qed.
Theorem runs_end m0 t m : opened m0 -> runs m0 t m -> m_phase m <> Live -> ended t m.
Proof.
  intros O. induction 1 as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N]; intros Lv.
  - destruct (opened_as _ O) as [E _]. unfold mux_open in E. destruct (say _ _ _ _); [|discriminate]. injection E as E. rewrite <- E in Lv. now destruct Lv.
  - destruct (runs_fit _ _ _ O R) as [Fj _ Wl]. unfold mux_did in *. destruct (m_phase m) eqn:Ph.
    + destruct (Wl eq_refl) as [W _]. destruct (k_left (written n (m_link m))) eqn:Lf; [now apply forward_ends|now destruct Lv].
    + destruct (IH ltac:(discriminate)) as [(k0 & [A B C])|(I & _ & Lf & W & Q)].
      * left. exists k0. cbn [m_who m_jobs m_link m_phase]. constructor; auto. rewrite Ph in C. destruct C as [C [P1 P2 P3]]. split; [exact C|]. constructor; auto.
      * unfold mux_next in N. rewrite Lf, Ph in N. destruct (m_show m); discriminate.
    + destruct (IH ltac:(discriminate)) as [(k0 & [A B C])|(_ & X & _)]; [|congruence].
      left. exists k0. cbn [m_who m_jobs m_link m_phase]. constructor; auto. rewrite Ph in C. destruct C as (C1 & C2 & C3 & C4). do 3 (split; [assumption|]).
      destruct C4 as [C4|[C4 [P1 P2 P3]]]; [left; exact C4|right]. split; [exact C4|]. constructor; auto.
  - assert (E : m_phase m = Live /\ k_left (m_link m) = []) by (unfold mux_next in N; destruct (k_left (m_link m)), (m_phase m); try discriminate; auto; destruct (m_show m); discriminate).
    destruct E as [Ph Lf]. destruct (runs_fit _ _ _ O R) as [Fj _ Wl]. destruct (Wl Ph) as [W _]. unfold mux_did in *. rewrite Ph, Lf in *. now apply forward_ends.
  - assert (E : m_phase m = Live /\ k_left (m_link m) = []) by (unfold mux_next in N; destruct (k_left (m_link m)), (m_phase m); try discriminate; auto; destruct (m_show m); discriminate).
    destruct E as [Ph Lf]. destruct (runs_fit _ _ _ O R) as [Fj _ Wl]. destruct (Wl Ph) as [W Q]. unfold mux_did in *. rewrite Ph, Lf in *.
    right. cbn [m_who m_jobs m_link m_phase]. split; [apply in_or_app; right; now left|]. auto.
  - cbn [mux_shown m_phase] in Lv. destruct (IH Lv) as [X|(I & X)]; [left; exact X|right]. split; [apply in_or_app; now left|exact X].
Qed.
(** Once decided, nothing more is read and nothing more is said: only
    what was released before is written. *)
Theorem ended_stays m o : m_phase m <> Live -> mux_next m <> H2Read /\ m_phase (mux_did m o) = m_phase m /\ k_said (m_link (mux_did m o)) = k_said (m_link m) /\ k_heard (m_link (mux_did m o)) = k_heard (m_link m).
Proof.
  intros L. split.
  - unfold mux_next. destruct (k_left _); [|discriminate]. destruct (m_phase m); [now destruct L|destruct (m_show m); discriminate..].
  - unfold mux_did. destruct o; destruct (m_phase m) eqn:Ph; try (now destruct L); auto; rewrite ?Ph; auto.
Qed.

(** ** GOAWAY *)
(** The number in the GOAWAY tells the truth: no stream of the peer above
    it was taken up (RFC 9113 §6.8, HF's [truthful]). *)
Definition taken_up who os i := owner i <> who /\ exists d, HFH2Frames.project i (half d os) <> [].
Theorem farewell_truthful who jobs w : well who jobs w ->
  announce (taken_up who (w_seen w)) (taken_up who (w_seen w)) None (Notice (last_seen who (streams_of w)) 0 []) /\ (0 <= last_seen who (streams_of w))%Z.
Proof.
  intros W. set (js := filter (fun j => negb (same_end (owner j) who)) (seen (streams_of w))).
  assert (R : (0 <= last_seen who (streams_of w) <= 2147483647)%Z).
  { unfold last_seen. fold js. split; [lia|]. assert (H : forall l, (forall j, In j l -> In j (seen (streams_of w))) -> (Z.of_nat (list_max l) < 2147483648)%Z).
    { induction l as [|j l IH]; intros H; [cbn; lia|]. cbn [list_max fold_right]. change (fold_right Nat.max 0 l) with (list_max l). pose proof (IH (fun x X => H x (or_intror X))). destruct (we_low _ _ _ W j (H j (or_introl eq_refl))). lia. }
    assert (X : (Z.of_nat (list_max js) < 2147483648)%Z) by (apply H; intros j I; now apply filter_In in I). lia. }
  split; [|lia]. split; [exact R|]. cbn [last]. intros i G. cbn [guarantees] in G.
  assert (N : ~ taken_up who (w_seen w) i); [|auto]. intros [O (d & P)]. pose proof (we_heard _ _ _ W _ _ P) as I.
  assert (J : In i js). { apply filter_In. split; [exact I|]. destruct (same_end (owner i) who) eqn:S; [apply same_end_eq in S; contradiction|reflexivity]. }
  pose proof (proj1 (list_max_le js _) (le_n _)) as F. rewrite Forall_forall in F. specialize (F _ J). unfold last_seen in G. fold js in G. lia.
Qed.

(** ** The code *)
(** What a stream does not allow is answered with the error that HF
    prescribes for it, unless the stream was closed already. *)
Theorem state_code who h pl w e i ev op : stopped who h pl w = (State,e) ->
  (exists f ctx part, HFH2Envelope.to_block true h pl = inr f /\ HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f = HFH2Frames.Advanced ctx part (Some (i,ev))) ->
  message_op ev = Some op -> i = Z.to_nat (HFH2Envelope.sid h) ->
  view (streams_of w) i <> Closed -> advance who (view (streams_of w) i) Remote op = None ->
  exists s, HFH2StateErrors.unexpected who defaults (streams_of w) i op (s,e).
Proof.
  intros R (f & ctx & part & B & S) M -> V A. unfold stopped in R. rewrite B, S in R.
  destruct (settle _ _ _ _ _ _ _ _); [|discriminate]. destruct (seen_as _ _ _ _ _ _); [|discriminate]. destruct (HFH2DebtHistory.run _ _); try discriminate.
  destruct (keeps _ _ _ _); [|discriminate]. destruct (goes _ _ _); [discriminate|]. injection R as <-.
  exists (fst (HFH2StateErrors.disallowed (view (streams_of w) (Z.to_nat (HFH2Envelope.sid h))))).
  assert (E : HFH2StateErrors.disallowed (view (streams_of w) (Z.to_nat (HFH2Envelope.sid h))) = (fst (HFH2StateErrors.disallowed (view (streams_of w) (Z.to_nat (HFH2Envelope.sid h)))),
    match view (streams_of w) (Z.to_nat (HFH2Envelope.sid h)) with HalfRemote | Closed => HFH2StateErrors.StreamClosed | _ => HFH2StateErrors.ProtocolError end))
    by (destruct (view (streams_of w) _); try reflexivity; now destruct V).
  rewrite <- E. now apply HFH2StateErrors.WrongState.
Qed.
