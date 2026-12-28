(** * SD-TR: what is out of step, and what is only wrong (TR65, TR66, TR67, TR68, TR73)

    A candidate for the core of semantic desynchronization.  [TRJoint.Good]
    asks four things of one history.  One of them, [Transformation], mixes
    two kinds of duty: that the gateway and its peers agree on what the
    messages are and whose, and that what is told in them is right.  Here
    they are taken apart.

    - [Sync]: boundaries, attribution, the state of the protocol
      ([ProtocolState]), the link between the exchanges of the two hops
      ([TransactionLink]), and grounds for every end.  All of one history.
    - [Integrity]: what is described is what is there ([Representation]);
      status, content and fields are told as they were read
      ([FieldSemantics]); what was made may be made of what was read
      ([AuthorizedTransform], with the relation given from outside).
    - [Desync], [CommunicationIntegrity]: of an execution [e], over the
      histories that are its own ([R e h]).  One history has to be in step
      and right at once.

    - [faithful_split]: the duties of [TRJoint.Faithful], sorted: the kind
      of the response (interim or final) goes to [Sync], all else to
      [Integrity].  [good_split], [sync_good]: so [Good], with the two
      conditions that it did not have ([TransactionLink], and the rest of
      [ProtocolState]), is [Sync] and [Integrity] but for authorization.
    - [sync_prefix], [desync_stays]: a history out of step has no
      continuation in step.
    - [substitution]: [Sync] does not see operation, status, fields,
      content or trailers of what was converted: histories that differ in
      nothing else are both in step or neither is.  Its conditions are
      those of [SameDeal]: the same octets, the same events on the
      connections to the origins, and for each conversion the same
      exchange, the same response and the same kinds.  Where other content
      changes one of these, a length that moves an end for example, the
      theorem says nothing, and must not.
    - [content_free]: the same of executions. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFClientConn HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The duties of one conversion, sorted (TR66) *)
Definition SameKind (v : conv) : Prop := vrole (cv_in v) = vrole (cv_out v).
Definition Told (v : conv) (q : ask) : Prop := forall x y, his (cv_in v) q -> reply (cv_in v) q = Some x -> reply (cv_out v) q = Some y -> x <> y -> excused (cv_out v) q \/ replaced (cv_op v) q.
(** Status, content that is relayed, fields and trailers. *)
Definition KeepsSense (v : conv) : Prop := forall q, q <> Kind -> Told v q.
Definition DescribesIt (v : conv) : Prop := (forall f g, vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Describes f (cv_op v) g) /\ content_of v.
Theorem faithful_split v : Faithful v <-> SameKind v /\ KeepsSense v /\ DescribesIt v.
Proof.
  split.
  - intros [T D C]. split; [|split; [|split; assumption]].
    + unfold SameKind. assert (K : {vrole (cv_in v) = vrole (cv_out v)} + {vrole (cv_in v) <> vrole (cv_out v)}) by decide equality. destruct K as [K|K]; [exact K|].
      destruct (T Kind (Is (vrole (cv_in v))) (Is (vrole (cv_out v)))) as [X|X]; try exact I; try reflexivity; [congruence|destruct X|]. destruct (cv_op v); destruct X.
    + intros q _ x y. exact (T q x y).
  - intros (K & S & D & C). constructor; [|exact D|exact C]. intros q x y H Ex Ey N. assert (Dk : {q = Kind} + {q <> Kind}) by (destruct q; auto; right; discriminate). destruct Dk as [->|Nk]; [|exact (S q Nk x y H Ex Ey N)].
    cbn in Ex, Ey. unfold SameKind in K. congruence.
Qed.

(** ** The state of the protocol, and the link of two hops (TR67) *)
(** Informational stays informational, and final stays final. *)
Definition PhaseKept (h : hist) : Prop := forall v, In v (convs h) -> SameKind v.
(** After the final response of an exchange nothing else is its response. *)
Definition final_ (v : view1) : Prop := vrole v = QFinal.
Definition Closes (h : hist) : Prop := forall l1 v l2 v', convs h = l1 ++ v :: l2 -> In v' l2 -> cv_to v' = cv_to v -> final_ (cv_out v) -> cv_key v' = cv_key v /\ final_ (cv_out v').
(** The two ends of a connection leave HTTP together: when the client has
    the final response to request [i], it takes the connection for
    switched exactly if the server did, answering that request. *)
Definition Left (t : list xev) (i : nat) : Prop := exists gs, In (XsSwitch i gs) t.
Definition Takes (e : xev) (i : nat) (m : cmode) : Prop := (exists r a z, e = XcRead i r a z true m) \/ (exists st a z, e = XcSkip i st a z true m).
Definition BadSwitch (t : list xev) : Prop := exists t1 e t2 i m, t = t1 ++ e :: t2 /\ Takes e i m /\ ~ (m = MSwitched <-> Left t1 i).
Record ProtocolState (h : hist) : Prop := { ps_phase : PhaseKept h; ps_closes : Closes h; ps_switch : forall c, ~ BadSwitch (wire c h) }.
(** The exchanges whose requests were written on connection [c], in order. *)
Definition sent_ids (c : nat) (l : list fact) : list nat := flat_map (fun x => match x with Sent i c' _ _ => if c' =? c then [i] else [] | _ => [] end) l.
(** Whatever is sent to exchange [cv_to v] is made of a response that was
    read as the answer to the request written for that exchange.  Asked
    once an octet of it was sent ([Place]): a choice that has come to
    nothing yet is not communication. *)
Definition Linked (l : list fact) (h : hist) (v : conv) : Prop := let (c, k) := cv_key v in In (Place (cv_to v)) l ->
  exists y, nth_error (reads_in (wire c h)) k = Some y /\ nth_error (sent_ids c l) (rd_owner y) = Some (cv_to v).
Definition TransactionLink (h : hist) : Prop := exists s, account h = Some s /\ forall v, In v (convs h) -> Linked (st_log s) h v.

Record Sync (h : hist) : Prop := {
  sy_boundary : Boundary h; sy_attribution : Attribution h; sy_state : ProtocolState h; sy_link : TransactionLink h; sy_ends : EndGrounded h }.

(** ** What is told is right *)
Definition Representation (h : hist) : Prop := forall v, In v (convs h) -> DescribesIt v.
Definition FieldSemantics (h : hist) : Prop := forall v, In v (convs h) -> KeepsSense v.
Section Allowed.
Variable May : conv -> Prop.
Definition AuthorizedTransform (h : hist) : Prop := forall v, In v (convs h) -> May v.
Record Integrity (h : hist) : Prop := { in_rep : Representation h; in_sense : FieldSemantics h; in_may : AuthorizedTransform h }.
Theorem integrity_prefix h h' : Integrity (h ++ h') -> Integrity h.
Proof. intros [A B C]. split; intros v I; [apply A|apply B|apply C]; rewrite convs_app; apply in_or_app; now left. Qed.
Theorem transformation_split h : Transformation h <-> PhaseKept h /\ Representation h /\ FieldSemantics h.
Proof.
  unfold Transformation. split; [intros T; assert (Q : forall v, In v (convs h) -> SameKind v /\ KeepsSense v /\ DescribesIt v) by (intros v I; exact (proj1 (faithful_split v) (T v I))); split; [|split]; intros v I; apply (Q v I)|].
  intros (A & B & C) v I. apply faithful_split. split; [exact (A v I)|]. split; [exact (C v I)|exact (B v I)].
Qed.
(** The joint reference of before, against the two (TR73). *)
Theorem sync_good h : Sync h /\ Integrity h <-> Good h /\ Closes h /\ (forall c, ~ BadSwitch (wire c h)) /\ TransactionLink h /\ AuthorizedTransform h.
Proof.
  unfold Good. rewrite transformation_split. split.
  - intros ([B A [P C S] L E] & [R F M]). auto 10.
  - intros ((B & A & (P & R & F) & E) & C & S & L & M). split; constructor; try assumption. now constructor.
Qed.
End Allowed.

(** ** Executions *)
Section Executions.
Context {X : Type} (R : X -> hist -> Prop) (May : conv -> Prop).
Definition InStep (e : X) : Prop := exists h, R e h /\ Sync h.
Definition Desync (e : X) : Prop := ~ exists h, R e h /\ Sync h.
Definition CommunicationIntegrity (e : X) : Prop := exists h, R e h /\ Sync h /\ Integrity May h.
Theorem integrity_in_step e : CommunicationIntegrity e -> ~ Desync e.
Proof. intros (h & H & S & _) N. apply N. now exists h. Qed.
End Executions.

(** ** What is out of step stays so *)
Lemma sent_ids_len c l : len (sent_ids c l) = len (sent_at c l).
Proof. unfold sent_ids, sent_at. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map]. rewrite !length_app, IH. destruct x; try reflexivity. now destruct (_ =? c). Qed.
Lemma ids_begun h s c : Actual h s -> len (sent_ids c (st_log s)) = len (begun (wire c h)).
Proof. intros A. rewrite sent_ids_len, (proj1 (actual_tied _ _ A c)). apply length_map. Qed.
Lemma left_more t t' i : Left t i -> Left (t ++ t') i.
Proof. intros (gs & I). exists gs. apply in_or_app. now left. Qed.
Theorem bad_switch_stays t t' : BadSwitch t -> BadSwitch (t ++ t').
Proof. intros (t1 & e & t2 & i & m & -> & H). exists t1, e, (t2 ++ t'), i, m. split; [now rewrite <- app_assoc|exact H]. Qed.
Theorem state_prefix h h' : ProtocolState (h ++ h') -> ProtocolState h.
Proof.
  intros [P C S]. split.
  - intros v I. apply P. rewrite convs_app. apply in_or_app. now left.
  - intros l1 v l2 v' E I. apply (C l1 v (l2 ++ convs h')); [rewrite convs_app, E, <- app_assoc; reflexivity|apply in_or_app; now left].
  - intros c B. apply (S c). rewrite wire_app. now apply bad_switch_stays.
Qed.
Theorem link_prefix h h' s' : Actual (h ++ h') s' -> TransactionLink (h ++ h') -> TransactionLink h.
Proof.
  intros A' (s1 & E1 & L). rewrite (actual_account _ _ A') in E1. injection E1 as <-. destruct (actual_prefix _ _ _ A') as (s & A & P). exists s. split; [exact (actual_account _ _ A)|]. intros v I.
  specialize (L v). rewrite convs_app in L. specialize (L (in_or_app _ _ _ (or_introl I))). pose proof (conversions_real _ _ _ A I) as Sv. unfold Linked, Source in *. destruct (cv_key v) as [c k]. destruct Sv as (_ & y & q & N & Q & _). intros Pl. destruct (play_grows _ _ _ _ P) as ((z & Z) & _).
  destruct L as (y' & N' & O); [rewrite Z; apply in_or_app; now left|].
  rewrite wire_app in N'. unfold reads_in in *. rewrite flat_map_app, nth_error_app1 in N' by (apply nth_error_Some; now rewrite N). rewrite N in N'. injection N' as <-. exists y. split; [exact N|].
  assert (Lt : rd_owner y < len (sent_ids c (st_log s))). { rewrite (ids_begun _ _ _ A). unfold request_at in Q. rewrite nth_error_map in Q. apply nth_error_Some. intros X. rewrite X in Q. discriminate Q. }
  rewrite Z in O. unfold sent_ids in *. rewrite flat_map_app, nth_error_app1 in O by exact Lt. exact O.
Qed.
Theorem sync_prefix h h' : Real (h ++ h') -> Sync (h ++ h') -> Sync h.
Proof.
  intros (s & A) [B J P L E]. split; [exact (boundary_prefix _ _ _ A B)|exact (attribution_prefix _ _ _ A J)|exact (state_prefix _ _ P)|exact (link_prefix _ _ _ A L)|exact (grounded_prefix _ _ E)].
Qed.
Theorem desync_stays h h' : Real (h ++ h') -> ~ Sync h -> ~ Sync (h ++ h').
Proof. intros R N S. exact (N (sync_prefix _ _ R S)). Qed.
Lemma sync_start : Sync [].
Proof.
  destruct start_good as (B & J & _ & E). split; [exact B|exact J| |exists start; split; [reflexivity|intros v []]|exact E].
  split; [intros v []|intros l1 v l2 v' X; destruct l1; discriminate X|intros c (t1 & e & t2 & i & m & X & _); destruct t1; discriminate X].
Qed.

(** ** Other content, the same verdict (TR68) *)
(** The two conversions are for the same exchange, of the same response,
    and of the same kinds; operation, status, fields, content and trailers
    may differ. *)
Record Alike (v v' : conv) : Prop := {
  al_to : cv_to v = cv_to v'; al_key : cv_key v = cv_key v'; al_in : vrole (cv_in v) = vrole (cv_in v'); al_out : vrole (cv_out v) = vrole (cv_out v') }.
Record SameDeal (h h' : hist) : Prop := { sd_deeds : deeds h = deeds h'; sd_wire : forall c, wire c h = wire c h'; sd_convs : Forall2 Alike (convs h) (convs h') }.
Lemma alike_sym v v' : Alike v v' -> Alike v' v.
Proof. intros [A B C D]. now constructor. Qed.
Lemma deal_sym h h' : SameDeal h h' -> SameDeal h' h.
Proof. intros [A B C]. constructor; [now symmetry|intros c; now symmetry|]. clear -C. induction C; constructor; [now apply alike_sym|assumption]. Qed.
Lemma alike_in l l' : Forall2 Alike l l' -> forall v', In v' l' -> exists v, In v l /\ Alike v v'.
Proof. induction 1 as [|v v' l l' H _ IH]; intros w I; [destruct I|]. destruct I as [<-|I]; [exists v; split; [now left|exact H]|]. destruct (IH _ I) as (u & U & K). exists u. split; [now right|exact K]. Qed.
Lemma alike_split l l' : Forall2 Alike l l' -> forall l1' v' l2', l' = l1' ++ v' :: l2' -> exists l1 v l2, l = l1 ++ v :: l2 /\ Alike v v' /\ Forall2 Alike l2 l2'.
Proof. intros F l1' v' l2' ->. apply Forall2_app_inv_r in F as (l1 & l2 & _ & F & ->). inversion F as [|v ? l ? K F' E1 E2]; subst. exists l1, v, l. auto. Qed.
Lemma one_way h h' : SameDeal h h' -> Sync h -> Sync h'.
Proof.
  intros [D W C] [(s & Es & B) (s1 & E1 & J) [P Cl S] (s2 & E2 & L) E]. assert (Q : account h' = account h) by (unfold account; now rewrite D). split.
  - exists s. split; [now rewrite Q|exact B].
  - exists s1. split; [now rewrite Q|exact J].
  - split.
    + intros v' I. destruct (alike_in _ _ C _ I) as (v & I' & K). unfold SameKind. rewrite <- (al_in _ _ K), <- (al_out _ _ K). exact (P _ I').
    + intros l1' v' l2' w' X I T F. destruct (alike_split _ _ C _ _ _ X) as (l1 & v & l2 & X' & K & C2). destruct (alike_in _ _ C2 _ I) as (w & Iw & Kw). unfold final_ in *. rewrite <- (al_out _ _ K) in F. rewrite <- (al_to _ _ K), <- (al_to _ _ Kw) in T.
      destruct (Cl _ _ _ _ X' Iw T F) as [G1 G2]. rewrite <- (al_key _ _ K), <- (al_key _ _ Kw), <- (al_out _ _ Kw). auto.
    + intros c. rewrite <- W. apply S.
  - exists s2. split; [now rewrite Q|]. intros v' I. destruct (alike_in _ _ C _ I) as (v & I' & K). specialize (L _ I'). unfold Linked in *. rewrite <- (al_key _ _ K), <- (al_to _ _ K). destruct (cv_key v) as [c k]. now rewrite <- W.
  - intros c. rewrite <- W. apply E.
Qed.
Theorem substitution h h' : SameDeal h h' -> (Sync h <-> Sync h').
Proof. intros H. split; [exact (one_way _ _ H)|exact (one_way _ _ (deal_sym _ _ H))]. Qed.
(** Two executions whose histories go in pairs: Desync of one is Desync of
    the other. *)
Theorem content_free {X Y : Type} (R : X -> hist -> Prop) (R' : Y -> hist -> Prop) e e' :
  (forall h, R e h -> exists h', R' e' h' /\ SameDeal h h') -> (forall h', R' e' h' -> exists h, R e h /\ SameDeal h h') -> (Desync R e <-> Desync R' e').
Proof.
  intros A B. split; intros N (h & H & S); apply N.
  - destruct (B _ H) as (h0 & H0 & D). exists h0. split; [exact H0|now apply (substitution _ _ D)].
  - destruct (A _ H) as (h0 & H0 & D). exists h0. split; [exact H0|now apply (substitution _ _ D)].
Qed.
