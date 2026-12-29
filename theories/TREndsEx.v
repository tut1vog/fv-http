(** * SD-2.0-VI: the ends of the responses are one condition more

    A client asks with HEAD; the server takes the request whole and at its
    place, and reads GET.  Its response has three octets of content, which
    the client, who expects none, leaves where they are.

    - [head_run]: an execution, with a rule for reading requests that is
      [Solid];
    - [three_hold]: the request boundary, the response's request, and the
      connection's state are all in order;
    - [ends_differ], [core_sees]: the two ends disagree on where the
      response ends, so the common core does not hold.  What
      [TRSafe.SafeE] asks is not broken yet; the octets left over have
      still to be read. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFUri Spec Response RRole H1Ser HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx XOneView TRSync QADiffer QARead QAKeep QABound TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRNumber.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition ask_h : request := mkRequest (B "HEAD") (B "/a") (1, 1) (req_fields qa) [] [].
Definition txt_h : bytes := ser ask_h.
Definition got_h : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] [] [].
Definition front_h : bytes := firstn (len ok3 - 3) ok3.
Definition hears_get : rule := mkRule (fun v a m due z => a = Took qa /\ m = Reading /\ due = false /\ z = [] /\ v_in v <> []) (fun _ _ => False) (fun _ _ _ => False).
Lemma hears_solid : Solid hears_get.
Proof. constructor; [|intros v q []]. intros v q m due z (_ & _ & _ & -> & N). destruct (v_in v); [now destruct N|cbn; lia]. Qed.
Definition give_h := mkRinst 0 0 ok3_r ok3 0.
Definition head_get : list xev := [XcStart 0 ask_h txt_h 0; XcWrite txt_h; XsArrive txt_h; XsTake 0 (Took qa) 0 (len txt_h) Reading false; XsAnswer 0 [give_h] false; XsWrite ok3; XcArrive ok3; XcRead 0 got_h 0 (len front_h) true MSend].
Lemma fine_h : Fine ask_h. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma front_text : RspOctets rstrict (B "HEAD") front_h got_h CKeep.
Proof.
  assert (E : resp_exec rstrict false 200 (B "HEAD") front_h = Exec.Ok (got_h, CKeep) []) by (vm_compute; reflexivity). pose proof (resp_exec_sound rstrict false 200 (B "HEAD") front_h got_h [] CKeep E) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E' & W). rewrite app_nil_r in E'. subst u. exact W.
Qed.
Lemma front_reads z : ClientSays RoleUA EOpen (B "HEAD") (front_h ++ z) (CRead got_h z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (front_text false) z)). Qed.
Local Abbreviation R_ := (QARead.Run hears_get cl2 origin2).
Theorem head_run : exists b, R_ head_get b.
Proof.
  assert (More : forall t b e, R_ t b -> XStep cl2 origin2 b e (xapply e b) -> asks e = false -> R_ (t ++ [e]) (xapply e b)) by (intros t [k s] e; apply QADiffer.more).
  pose proof (Run_here hears_get cl2 origin2) as R0.
  pose proof (More _ _ _ R0 (x_start cl2 origin2 cfresh sfresh ask_h eq_refl eq_refl eq_refl fine_h eq_refl (fun _ => eq_refl) (begins_same _)) eq_refl) as R1.
  match type of R1 with QARead.Run _ _ _ _ ?b => set (b1 := b) in * end.
  pose proof (More _ _ _ R1 (x_write cl2 origin2 (fst b1) (snd b1) txt_h [] ltac:(left; reflexivity) ltac:(vm_compute; reflexivity) (begins_same _)) eq_refl) as R2.
  match type of R2 with QARead.Run _ _ _ _ ?b => set (b2 := b) in * end.
  pose proof (More _ _ _ R2 (x_sarrive cl2 origin2 (fst b2) (snd b2) txt_h eq_refl ltac:(discriminate) (begins_same _)) eq_refl) as R3.
  match type of R3 with QARead.Run _ _ _ _ ?b => set (b3 := b) in * end.
  assert (S4 : QARead.Step hears_get cl2 origin2 b3 (XsTake 0 (Took qa) 0 (len txt_h) Reading false) (xapply (XsTake 0 (Took qa) 0 (len txt_h) Reading false) b3)).
  { split; [|split; [reflexivity|]].
    - split; [|split; [apply begins_same|exact (fin_same _ _ _ _)]]. split; [reflexivity|]. split; [discriminate|]. do 3 (split; [reflexivity|]). split; [vm_compute; reflexivity|vm_compute; discriminate].
    - vm_compute. repeat split; lia. }
  pose proof (Run_step _ _ _ _ _ _ _ R3 S4) as R4. match type of R4 with QARead.Run _ _ _ _ ?b => set (b4 := b) in * end.
  pose proof (More _ _ _ R4 (x_answer cl2 origin2 (fst b4) (snd b4) qa ok3_r ok3 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl ok3_text eq_refl ltac:(discriminate) (begins_same _)) eq_refl) as R5.
  match type of R5 with QARead.Run _ _ _ _ ?b => set (b5 := b) in * end.
  pose proof (More _ _ _ R5 (x_swrite cl2 origin2 (fst b5) (snd b5) ok3 [] ltac:(vm_compute; reflexivity) eq_refl (begins_same _)) eq_refl) as R6.
  match type of R6 with QARead.Run _ _ _ _ ?b => set (b6 := b) in * end.
  pose proof (More _ _ _ R6 (x_arrive cl2 origin2 (fst b6) (snd b6) ok3 eq_refl ltac:(discriminate) (begins_same _)) eq_refl) as R7.
  match type of R7 with QARead.Run _ _ _ _ ?b => set (b7 := b) in * end.
  pose proof (More _ _ _ R7 (x_read cl2 origin2 (fst b7) (snd b7) ask_h [] got_h front_h (B "abc") ltac:(left; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; discriminate) ltac:(vm_compute; lia) eq_refl front_reads (begins_same _)) eq_refl) as R8.
  eexists. exact R8.
Qed.
Lemma head_level : Level head_get.
Proof.
  destruct head_run as (b & R). apply (level_exact _ _ _ _ _ R). intros (t1 & e & t2 & i & m & E & T & N). apply N.
  assert (Nl : ~ TRSync.Left t1 i) by (intros (gs & I); assert (J : In (XsSwitch i gs) head_get) by (rewrite E; apply in_or_app; now left); cbn in J; intuition discriminate).
  assert (I : In e head_get) by (rewrite E; apply in_elt). split; [|intros L; destruct (Nl L)]. intros ->. exfalso. cbn in I. destruct T as [(r & a & z & ->)|(st & a & z & ->)]; intuition discriminate.
Qed.
Theorem three_hold : BoundaryB head_get /\ HopB head_get /\ Level head_get /\ Straight_ head_get.
Proof. split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|]. split; [exact head_level|reflexivity]. Qed.
Theorem ends_differ : ~ Ends_ head_get.
Proof.
  intros H. destruct (H give_h true false 0 0 (len front_h) true false) as (_ & _ & E & _); [now left|now left|vm_compute; lia|]. specialize (E ltac:(exists (B "GET"), CKeep; exact ok3_text)). vm_compute in E. discriminate E.
Qed.
Theorem core_sees : ~ Core (Wire head_get).
Proof. destruct head_run as (b & R). intros C. exact (ends_differ (proj1 (proj2 (proj2 (core_hop _ _ _ hears_solid _ _ R C))))). Qed.
