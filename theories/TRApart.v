(** * SD-TR: the five parts of the core, one by one (TR76, TR81, TR82)

    [TRSync.Sync] asks five things of a history.  In the two domains of
    executions only two of them can fail, for the others hold by the way
    the systems are built.  Here the histories are any that the parties
    can have ([TRJoint.Real]): an origin may read past the end of a
    request or answer out of order, a gateway may do what it likes with
    what it has read, and a connection may leave HTTP at one end.

    - [boundary_alone], [attribution_alone], [link_alone], [state_alone],
      [switch_alone], [end_alone]: a history with one part wrong and the
      four others right.  So none follows from the others.
    - [one_source]: the answers of one exchange are made of one response.
      [closes_free]: hence [Closes], the second clause of
      [ProtocolState], follows from the first. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets HFXOctetsEx
  XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRSync TRSyncMake.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation n5 := (len ta).
Local Abbreviation g := (len ga).

(** ** To compute *)
Lemma link_by h : match log_of h with Some l => Forall (Linked l h) (convs h) | None => False end -> TransactionLink h.
Proof.
  unfold log_of. destruct (account h) as [s|] eqn:E; [|intros []]. cbn. intros F. exists s. split; [exact E|]. intros v I. rewrite Forall_forall in F. exact (F _ I).
Qed.
Ltac link := apply link_by; match goal with |- match log_of ?h with _ => _ end => let v := eval vm_compute in (log_of h) in replace (log_of h) with v by (vm_compute; reflexivity) end; cbv beta iota; repeat constructor; intros _; vm_compute; eexists; split; reflexivity.
Ltac no_switch := apply stay_no; repeat constructor; try discriminate; intros ? [(? & ? & ? & I_)|(? & ? & ? & I_)]; discriminate I_.
Lemma state_by h : PhaseKept h -> Closes h -> forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) h = true -> ~ BadSwitch (wire 0 h) -> ProtocolState h.
Proof. intros P C W S. split; [exact P|exact C|]. intros c. destruct (Nat.eq_dec c 0) as [->|N]; [exact S|]. rewrite (off_wire _ _ W N). apply stay_no. constructor. Qed.

(** ** What is actual already settles *)
(** An exchange settles once: whatever is sent to it is made of the same
    response. *)
Theorem one_source h s v v' : Actual h s -> In v (convs h) -> In v' (convs h) -> cv_to v = cv_to v' -> cv_key v = cv_key v' /\ cv_in v = cv_in v'.
Proof.
  intros A I I' T. pose proof (conversions_real _ _ _ A I) as S. pose proof (conversions_real _ _ _ A I') as S'. unfold Source in *. destruct (cv_key v) as [c k], (cv_key v') as [c' k'].
  destruct S as (E & y & q & N & _ & Ei & _). destruct S' as (E' & y' & q' & N' & _ & Ei' & _). rewrite T, E' in E. injection E as -> ->. split; [reflexivity|]. rewrite N in N'. injection N' as ->. congruence.
Qed.
(** So of the state of the protocol one part is implied by another. *)
Theorem closes_free h : Real h -> PhaseKept h -> Closes h.
Proof.
  intros (s & A) K l1 v l2 v' E I T F. assert (Iv : In v (convs h)) by (rewrite E; apply in_elt). assert (Iv' : In v' (convs h)) by (rewrite E; apply in_or_app; right; now right).
  destruct (one_source _ _ _ _ A Iv' Iv T) as [Ek Ei]. split; [exact Ek|]. pose proof (K _ Iv) as K1. pose proof (K _ Iv') as K2. unfold SameKind, final_ in *. congruence.
Qed.

(** ** Each of the five, wrong alone (TR76, TR81, TR82) *)
Definition All_but (h : hist) (b a p l e : bool) : Prop := Real h /\
  (if b then ~ Boundary h else Boundary h) /\ (if a then ~ Attribution h else Attribution h) /\ (if p then ~ ProtocolState h else ProtocolState h) /\
  (if l then ~ TransactionLink h else TransactionLink h) /\ (if e then ~ EndGrounded h else EndGrounded h).
(** The origin has answered the first request and reads on into the
    second as if it were content of the first. *)
Definition one_read : hist :=
  [Turn [Write 0 0 g] [(0, XcStart 0 qa ga 0)] []; Turn [Write 1 0 (len gb)] [(0, XcStart 1 qb gb g)] []; Turn [] [(0, XcWrite (ga ++ gb)); (0, XsArrive (ga ++ gb))] [];
   Turn [Begin 0 g] [(0, XsTake 0 (Took qa) 0 g Reading false)] []; Turn [Say 0 0 n5] [(0, XsAnswer 0 [ia] false); (0, XsWrite ta); (0, XcArrive ta)] []; Turn [Hear 0 n5] [(0, got_a)] []].
Definition read_on : hist := one_read ++ [onto 0 0 ra ra; Turn [More 0 3] [] []].
Definition one_front : list xev := [XcStart 0 qa ga 0; XcStart 1 qb gb g; XcWrite (ga ++ gb); XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 g Reading false; XsAnswer 0 [ia] false; XsWrite ta; XcArrive ta].
Lemma one_end : ~ BadEnd (one_front ++ [got_a]).
Proof.
  apply no_bad_snoc; [on_facts|]. intros i a z fin D. inversion D; subst. apply end_by; [exact (start_stays [] _ 0 0 St_first)|]. exists qa, ra, CKeep. split; [is_fit ra CKeep|vm_compute; reflexivity].
Qed.
Lemma grounded_by h : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) h = true -> ~ BadEnd (wire 0 h) -> EndGrounded h.
Proof. intros W N c. destruct (Nat.eq_dec c 0) as [->|D]; [exact N|]. rewrite (off_wire _ _ W D). on_facts. Qed.
Ltac kinds := intros v I_; cbn in I_; repeat destruct I_ as [<-|I_]; try destruct I_; reflexivity.
Ltac in_state R := apply state_by; [kinds|apply closes_free; [exact R|kinds]|reflexivity|no_switch].
Lemma not_boundary h : match account h with Some s => misreadb (deeds h) | None => false end = true -> ~ Boundary h.
Proof. intros H (s & E & B). rewrite E in H. apply misreadb_ok in H. exact (proj1 (bound_exactly _ _ (play_free _ _ _ _ E)) B H). Qed.
Lemma not_judged h : match account h with Some s => judgeb s | None => true end = false -> ~ Attribution h.
Proof. intros H (s & E & J). rewrite E in H. apply judgeb_ok in J. congruence. Qed.
Lemma ok_boundary h : match account h with Some s => negb (misreadb (deeds h)) | None => false end = true -> Boundary h.
Proof. destruct (account h) as [s|] eqn:E; [|discriminate]. intros H. exists s. split; [exact E|]. apply (bound_exactly _ _ (play_free _ _ _ _ E)). intros M. apply misreadb_ok in M. rewrite M in H. discriminate H. Qed.
Lemma ok_judged h : match account h with Some s => judgeb s | None => false end = true -> Attribution h.
Proof. destruct (account h) as [s|] eqn:E; [|discriminate]. intros H. exists s. split; [exact E|now apply judgeb_ok]. Qed.
Theorem boundary_alone : All_but read_on true false false false false.
Proof.
  assert (R : Real read_on) by (apply real_all; unfold read_on, one_read, onto; cbn [app]; fit; apply src_a; vm_compute; reflexivity).
  split; [exact R|]. split; [apply not_boundary; vm_compute; reflexivity|]. split; [apply ok_judged; vm_compute; reflexivity|]. split; [in_state R|]. split; [link|]. apply grounded_by; [reflexivity|exact one_end].
Qed.
(** The origin answers its second request first; the gateway hands the
    responses on in the order of its requests. *)
Definition by_order : hist := two_asked 1 0 ++ [onto 0 0 ra ra].
Theorem attribution_alone : All_but by_order false true false false false.
Proof.
  assert (R : Real by_order) by (apply real_all; unfold by_order, two_asked, onto; cbn [app]; fit; apply src_a; vm_compute; reflexivity).
  split; [exact R|]. split; [apply ok_boundary; vm_compute; reflexivity|]. split; [apply not_judged; vm_compute; reflexivity|]. split; [in_state R|]. split; [link|now apply two_grounded].
Qed.
(** The same, handed on by what they answer. *)
Theorem link_alone : All_but swapped false false false true false.
Proof.
  destruct out_of_order as (R & (B & A & _ & E) & _). split; [exact R|]. split; [exact B|]. split; [exact A|]. split; [in_state R|]. split; [|exact E].
  intros (s & Es & L). specialize (L (Conv 1 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)) (or_introl eq_refl)). unfold Linked in L. cbn [cv_key cv_to] in L.
  assert (Lg : st_log s = match log_of swapped with Some l => l | None => [] end) by (unfold log_of; now rewrite Es). rewrite Lg in L. destruct L as (y & N & O); [vm_compute; tauto|]. vm_compute in N. injection N as <-. vm_compute in O. discriminate O.
Qed.
(** The final response is told as an interim one. *)
Definition go_on_r : response := mkResponse (1, 1) 100 [] [] [] [].
Definition told_interim : hist := two_asked 0 1 ++ [onto 0 0 ra go_on_r].
Theorem state_alone : All_but told_interim false false true false false.
Proof.
  assert (R : Real told_interim) by (apply real_all; unfold told_interim, two_asked, onto; cbn [app]; fit; apply src_a; vm_compute; reflexivity).
  split; [exact R|]. split; [apply ok_boundary; vm_compute; reflexivity|]. split; [apply ok_judged; vm_compute; reflexivity|]. split; [|split; [link|now apply two_grounded]].
  intros [K _ _]. specialize (K _ (or_introl eq_refl)). vm_compute in K. discriminate K.
Qed.
(** The client takes the connection for a tunnel, the origin does not. *)
Definition gone_b : xev := XcRead 1 rb n5 (n5 + n5) true MSwitched.
Definition tunnel_one : hist := removelast (two_asked 0 1) ++ [Turn [Hear 0 n5] [(0, gone_b)] []; onto 0 0 ra ra].
Lemma gone_ends : ~ BadEnd ((both_read ++ [got_a]) ++ [gone_b]).
Proof.
  apply no_bad_snoc; [intros B; exact (two_ends (bad_stays _ _ B))|]. intros i a z fin D. inversion D; subst. apply end_by.
  - apply (St_next _ 0 0 n5 true); [exact (start_stays [] _ 0 0 St_first)|]. exists qa, ra, CKeep. split; [is_fit ra CKeep|]. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; reflexivity].
  - exists qb, rb, CKeep. split; [is_fit rb CKeep|vm_compute; reflexivity].
Qed.
Theorem switch_alone : All_but tunnel_one false false true false false /\ PhaseKept tunnel_one.
Proof.
  assert (R : Real tunnel_one) by (apply real_all; unfold tunnel_one, two_asked, onto; cbn [removelast app]; fit; apply src_a; vm_compute; reflexivity).
  split; [|kinds]. split; [exact R|]. split; [apply ok_boundary; vm_compute; reflexivity|]. split; [apply ok_judged; vm_compute; reflexivity|]. split; [|split; [link|apply grounded_by; [reflexivity|exact gone_ends]]].
  intros [_ _ S]. apply (S 0). exists (both_read ++ [got_a]), gone_b, [], 1, MSwitched. split; [reflexivity|]. split; [left; do 3 eexists; reflexivity|]. intros [L _]. destruct (L eq_refl) as (gs & I). cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
Qed.
(** The response is said to be whole before the connection has ended. *)
Theorem end_alone : All_but too_soon false false false false true.
Proof.
  destruct same_hop as (_ & _ & _ & _ & R & _ & _). split; [exact R|]. split; [apply ok_boundary; vm_compute; reflexivity|]. split; [apply ok_judged; vm_compute; reflexivity|]. split; [in_state R|]. split; [link|].
  intros G. apply (G 0). rewrite too_soon_wire, <- (app_nil_r early). apply early_bad.
Qed.
