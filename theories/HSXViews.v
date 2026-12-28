(** * HS-VI-A, HS616 to HS620 (file HSXViews): the views HCC-X asks for,
      and what HCC v1's views cannot give

    HS611-HS615 ([HSXObs]) built the H1 observation of an HF execution
    with the views HCC v1 uses ([RResp5.rview] through [XOneH1B.HR]).
    The first thing to check on the way to a verdict is whether those
    views can satisfy the candidate's own completeness clause.  They
    cannot, and not by accident:

    - [hr_not_full]: [XOneH1B.HR v] has no fields, no content and no
      trailer fields, whatever [v] is, because [RResp5.rview] does not
      carry them (HCC v1 judges a response by status, method, role,
      delimitation and close);
    - [v1_views_not_safe]: so **any** observation one of whose response
      takes is such a view is not [XOneH1B.HSafe], whatever the
      execution did.  A migration from HCC v1 to HCC-X has to build
      richer response views; it cannot reuse HCC v1's.

    HF's own records do carry them: [Response.response] has its fields,
    its body and its trailer fields.  [rsp_hv_known] and [rsp_hv_conn]
    are the views built from the response itself, for a group whose
    request the server read and for a connection-level group; both are
    [XOneH1B.hfull] ([rsp_hv_known_full], [rsp_hv_conn_full]).

    [xobs_wf_crit] is the general criterion for [XOne.WF] of an
    assembled observation: it needs nothing of the response direction
    but that there is no partial take, which is why the richer views
    change no well-formedness result.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Local Notation span := (nat * nat)%type.
Local Notation hv := XOneH1B.hv.
Local Notation xrow := (span * option nat * XOneH1B.hv)%type.

(** ** HS616: HCC v1's response views cannot be complete for HCC-X *)

Theorem hr_not_full (v : rview) : ~ XOneH1B.hfull (XOneH1B.HR v).
Proof. intros (_ & _ & F & _). exact (F eq_refl). Qed.

(** The same for the content and the trailer fields, so the gap is three
    components wide, not a missing field of one record. *)
Theorem hr_unknown (v : rview) :
  XOneH1B.h1f (XOneH1B.HR v) = None /\ XOneH1B.h1c (XOneH1B.HR v) = None /\
  XOneH1B.h1tr (XOneH1B.HR v) = None.
Proof. repeat split. Qed.

(** So no observation whose response takes are HCC v1's views is safe.
    This is a statement about the two candidates, not about any
    execution: the migration must build the views again from the
    protocol's own records. *)
Theorem v1_views_not_safe (o : XOneH1B.hobs) (x : xrow) (v : rview) :
  In x (XOneH1B.br (XOneH1B.hr o)) -> XOneH1B.bval x = XOneH1B.HR v ->
  ~ XOneH1B.HSafe o.
Proof.
  intros Ix Ev (_ & _ & (E & _ & _)). destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & (_ & Fr)).
  apply In_nth_error in Ix as (n & Nn).
  assert (Ir : In (XOne.Rd n (XOneH1B.bkey x) (XOneH1B.srcof (XOneH1B.bw (XOneH1B.hr o)) (XOneH1B.bsp x)) (XOneH1B.bval x))
                 (XOne.r (XOneH1B.xdir (XOneH1B.hr o)))).
  { cbn [XOneH1B.xdir XOne.r]. apply in_or_app. left. apply in_map_iff.
    exists (n, x). split; [reflexivity|exact (in_indexed _ n x Nn)]. }
  pose proof (Fr _ Ir) as Hf. cbn [XOne.rv] in Hf. rewrite Ev in Hf.
  exact (hr_not_full v Hf).
Qed.

(** ** HS617: the views HF's own records do give *)

(** A response of a group whose request the server read: the method is
    known, the delimitation is the one the method and the status fix. *)
Definition rsp_hv_known (m : bytes) (r : response) (cl : bool) : hv :=
  XOneH1B.HV (Some (if interim (rsp_status r) then XOneView.QInterim else XOneView.QFinal))
    (Some (H1Ser.dec (rsp_status r))) None (Some (rsp_fields r)) (Some (rsp_body r))
    (Some (rsp_trailers r)) None (Some m) (bnd_of m r) (Some cl).

(** A connection-level response: no method, and the delimitation is the
    one the writer's own bytes carry. *)
(** The boundary the writer of a connection-level response itself
    formed: it has no request method to go by, so its own header fields
    and its own closing decide.  Chunked, a Content-Length, or neither,
    in which case the response ends when it closes the connection (SD-II
    V-C8). *)
Definition bnd_srv (r : response) : bnd :=
  match coded_kind (rsp_fields r) KClosing KClosing with
  | KChunks => Chunked
  | KCount => Len (length (rsp_body r))
  | _ => ToClose
  end.

Definition rsp_hv_conn (r : response) (cl : bool) : hv :=
  XOneH1B.HV (Some (if interim (rsp_status r) then XOneView.QInterim else XOneView.QFinal))
    (Some (H1Ser.dec (rsp_status r))) None (Some (rsp_fields r)) (Some (rsp_body r))
    (Some (rsp_trailers r)) None None (Some (bnd_srv r)) (Some cl).

Theorem rsp_hv_known_full m r cl : bnd_of m r <> None -> XOneH1B.hfull (rsp_hv_known m r cl).
Proof.
  intros Nb. unfold XOneH1B.hfull, rsp_hv_known. cbn [XOneH1B.h1k XOneH1B.h1m XOneH1B.h1f XOneH1B.h1c XOneH1B.h1tr XOneH1B.h1st XOneH1B.h1me XOneH1B.h1bd XOneH1B.h1cl].
  split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
  split; [discriminate|]. split; [discriminate|].
  split; [destruct (interim (rsp_status r)); discriminate 1|].
  intros _. split; [exact Nb|discriminate].
Qed.

Theorem rsp_hv_conn_full r cl : XOneH1B.hfull (rsp_hv_conn r cl).
Proof.
  unfold XOneH1B.hfull, rsp_hv_conn. cbn [XOneH1B.h1k XOneH1B.h1m XOneH1B.h1f XOneH1B.h1c XOneH1B.h1tr XOneH1B.h1st XOneH1B.h1me XOneH1B.h1bd XOneH1B.h1cl].
  split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
  split; [discriminate|]. split; [discriminate|].
  split; [destruct (interim (rsp_status r)); discriminate 1|].
  intros _. split; [discriminate|discriminate].
Qed.

(** [XOneH1B.MethFull] asks for the method where the row has an
    exchange; a connection-level row has none, and that is the only
    place [rsp_hv_conn] leaves it out. *)
Theorem rsp_hv_known_meth m r cl : XOneH1B.hmeth (rsp_hv_known m r cl).
Proof. intros _. cbn [rsp_hv_known XOneH1B.h1me]. discriminate. Qed.

(** The role the candidate reads off the view is the one the status
    fixes, so [XOneH1B.hfinal] agrees with HF's own notion. *)
Theorem rsp_hv_known_final m r cl :
  XOneH1B.hfinal (rsp_hv_known m r cl) = negb (interim (rsp_status r)).
Proof. cbn [XOneH1B.hfinal rsp_hv_known XOneH1B.h1k]. destruct (interim (rsp_status r)); reflexivity. Qed.

Theorem rsp_hv_conn_final r cl :
  XOneH1B.hfinal (rsp_hv_conn r cl) = negb (interim (rsp_status r)).
Proof. cbn [XOneH1B.hfinal rsp_hv_conn XOneH1B.h1k]. destruct (interim (rsp_status r)); reflexivity. Qed.

(** Two views of the same response agree when the methods the two sides
    know agree and the close flags agree; a side that knows no method
    agrees with any ([agree] compares what both know). *)
Theorem rsp_hv_known_ok m r cl : XOneH1B.hok (rsp_hv_known m r cl) (rsp_hv_known m r cl).
Proof. exact (XOneH1B.hok_refl _). Qed.

Theorem rsp_hv_conn_known_ok m r cl :
  bnd_of m r = Some (bnd_srv r) ->
  XOneH1B.hok (rsp_hv_conn r cl) (rsp_hv_known m r cl).
Proof.
  intros Eb. unfold XOneH1B.hok, rsp_hv_conn, rsp_hv_known.
  cbn [XOneH1B.h1k XOneH1B.h1m XOneH1B.h1t XOneH1B.h1f XOneH1B.h1c XOneH1B.h1tr XOneH1B.h1st XOneH1B.h1me XOneH1B.h1bd XOneH1B.h1cl].
  split; [intros a b Ea Eb'; congruence|].
  split; [intros a b Ea Eb'; congruence|].
  split; [intros a b Ea Eb'; discriminate Ea|].
  split; [intros a b Ea Eb'; injection Ea as <-; injection Eb' as <-; apply XOneView.fsame_refl|].
  split; [intros a b Ea Eb'; congruence|].
  split; [intros a b Ea Eb'; injection Ea as <-; injection Eb' as <-; apply XOneView.fsame_refl|].
  split; [intros a b Ea Eb'; discriminate Ea|].
  split; [intros a b Ea Eb'; discriminate Ea|].
  split; [intros a b Ea Eb'; rewrite Eb in Eb'; congruence|].
  intros a b Ea Eb'; congruence.
Qed.

(** ** The rows with those views *)

Definition takes_of (vf : nat -> response -> hv) (k : cconn) (l : list jev) : list xrow :=
  map (fun p => (snd (fst p), Some (fst (fst p)), vf (fst (fst p)) (snd p)))
      (combine (ic_ev l) (map snd (c_got k))).

Definition writes_of (vf : nat -> response -> hv) (s : sconn) (ts : list bytes) : list xrow :=
  map (fun p => (fst p, tag_at (s_log s) (fst (snd p)), vf (fst (snd p)) (snd (snd p))))
      (combine (HSLayout.spans_of ts) (grouped 0 (s_said s))).

(** The records of HS611-HS615 are these with HCC v1's views. *)
Lemma cl_takes_as_takes_of k l :
  cl_takes k l = takes_of (fun i r => XOneH1B.HR (rv_of (cmeth k i) (says_close (rsp_fields r)) true r)) k l.
Proof. reflexivity. Qed.

Lemma srv_writes_as_writes_of s ts :
  srv_writes s ts = writes_of (srv_view s) s ts.
Proof. reflexivity. Qed.

(** The records with the views HF's own responses give. *)
Definition cl_takes_full (k : cconn) (l : list jev) : list xrow :=
  takes_of (fun i r => rsp_hv_known (cmeth k i) r (says_close (rsp_fields r))) k l.

Definition srv_view_full (s : sconn) (j : nat) (r : response) : hv :=
  match nth_error (s_log s) j with
  | Some (Took q) => rsp_hv_known (req_method q) r (says_close (rsp_fields r))
  | _ => rsp_hv_conn r (says_close (rsp_fields r))
  end.

Definition srv_writes_full (s : sconn) (ts : list bytes) : list xrow :=
  writes_of (srv_view_full s) s ts.

(** Keys and intervals do not depend on the views, so the records of
    HS611-HS615 and these have the same shape. *)
Lemma takes_of_shape vf vf' k l :
  map XOneH1B.bsp (takes_of vf k l) = map XOneH1B.bsp (takes_of vf' k l) /\
  map XOneH1B.bkey (takes_of vf k l) = map XOneH1B.bkey (takes_of vf' k l).
Proof.
  unfold takes_of. rewrite !map_map. cbn [XOneH1B.bsp XOneH1B.bkey fst snd]. split; reflexivity.
Qed.

Lemma writes_of_shape vf vf' s ts :
  map XOneH1B.bsp (writes_of vf s ts) = map XOneH1B.bsp (writes_of vf' s ts) /\
  map XOneH1B.bkey (writes_of vf s ts) = map XOneH1B.bkey (writes_of vf' s ts).
Proof.
  unfold writes_of. rewrite !map_map. cbn [XOneH1B.bsp XOneH1B.bkey fst snd]. split; reflexivity.
Qed.

(** ** HS618: a general criterion for well-formedness

    Nothing of the response direction enters it but the absence of a
    partial take: the candidate's [XOne.WF] asks for exchanges on the
    request direction only.  So changing the response views changes no
    well-formedness result. *)
Theorem xobs_wf_crit (o : XOneH1B.hobs) (n1 n2 : nat) :
  XOneH1B.bp (XOneH1B.hq o) = None -> XOneH1B.bp (XOneH1B.hr o) = None ->
  map XOneH1B.bkey (XOneH1B.bw (XOneH1B.hq o)) = map Some (List.seq 0 n1) ->
  map XOneH1B.bkey (XOneH1B.br (XOneH1B.hq o)) = map Some (List.seq 0 n2) ->
  map fst (XOneH1B.hcq o) = List.seq 0 n1 -> map fst (XOneH1B.hcr o) = List.seq 0 n1 ->
  map fst (XOneH1B.hsq o) = List.seq 0 n2 -> map fst (XOneH1B.hsr o) = List.seq 0 n2 ->
  XOne.WF (XOneH1B.xone o).
Proof.
  intros Pq Pr Ew Er E1 E2 E3 E4.
  assert (Dw : forall b : XOneH1B.bdir, NoDup (map XOne.wi (XOne.w (XOneH1B.xdir b)))).
  { intros b. rewrite wi_xdir. exact (nodup_pair0 _ (List.seq_NoDup _ _)). }
  assert (Kw : xwkeys (XOneH1B.hq o) = List.seq 0 n1) by exact (xwkeys_of _ _ Ew).
  assert (Kr : xrkeys (XOneH1B.hq o) = List.seq 0 n2) by exact (xrkeys_of _ _ Pq Er).
  unfold xwkeys, xrkeys in Kw, Kr.
  assert (St : forall (l : list (nat * XOne.st)) m p, map fst l = List.seq 0 m -> m <= p ->
            XOne.StWF l (List.seq 0 p)).
  { intros l m p El Lm. split; [rewrite El; exact (List.seq_NoDup _ _)|].
    intros k0 Ik. rewrite El in Ik. apply in_seq in Ik. apply in_seq. lia. }
  unfold XOne.WF. cbn [XOneH1B.xone XOne.rqs XOne.rsp XOne.cq XOne.cr XOne.sq XOne.sr].
  split; [split; [apply Dw|rewrite (rp_xdir _ Pq); apply List.seq_NoDup]|].
  split; [split; [apply Dw|rewrite (rp_xdir _ Pr); apply List.seq_NoDup]|].
  split.
  { split.
    - intros y Iy. cbn [XOneH1B.xdir XOne.w] in Iy. apply in_map_iff in Iy as (q & <- & Iq).
      destruct q as (jq, xq). cbn [XOne.wk].
      exact (keys_of_map _ _ Ew _ (XOne.indexed_in _ _ _ Iq)).
    - intros x Ix. cbn [XOneH1B.xdir XOne.r] in Ix. rewrite Pq, app_nil_r in Ix.
      apply in_map_iff in Ix as (q & <- & Iq). destruct q as (jq, xq). cbn [XOne.rk].
      exact (keys_of_map _ _ Er _ (XOne.indexed_in _ _ _ Iq)). }
  rewrite Kw, Kr.
  split; [exact (St _ _ _ E1 (le_n _))|].
  split; [exact (St _ _ _ E2 (le_n _))|].
  split; [exact (St _ _ _ E3 (le_n _))|exact (St _ _ _ E4 (le_n _))].
Qed.

Lemma qrows_spans f l vf : forall i, map XOneH1B.bsp (qrows f i l vf) = map f (List.seq i (length l)).
Proof.
  induction l as [|q t IH]; intros i; [reflexivity|].
  cbn [qrows length List.seq map]. cbn [XOneH1B.bsp fst snd]. rewrite IH. reflexivity.
Qed.

(** ** HS619: the first HCC-X observation of a real HF execution

    The run of HS516: one exchange answered with a 200, then the
    connection's own 408, which the client files under request 1 and
    then closes.  Both records complete, no component division, no
    partial take, both sides [FromHF]. *)

Definition after_qrd (cx : HFTargetUri.inbound) (g : request -> nat) : list xrow :=
  qrows (qspan ak8) 0 (took_prefix (s_log (as7 []))) (fun q => XOneH1B.HQ (qvf cx g q)).

Definition after_xf (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g ak8) (after_qrd cx g) None true true)
    (XOneH1B.BDir (srv_writes_full (as7 []) [ok3; HFMultiEx.t408]) (cl_takes_full ak8 l_after) None true true)
    [] (cl_cq ak8) (cl_cr ak8) (srv_sq (as7 [])) (srv_sr (as7 [])) XOne.FromHF XOne.FromHF true.

(** ** HS-F260: what ties this observation to the run

    [HSAfter.after_run] is now one concrete run, not an existential over
    the idle marker, and [ak8] with [as7 []] is its final state.  Every
    row of either direction is computed from that state by the functions
    of [HSXObs]; the only data written in by hand is the list of
    response texts the span layout needs, and the lemmas here say that
    list is what the run's own records hold:

    - [after_said]: the responses in the record are the server's own
      [s_said], group by group;
    - [after_out] with [after_ok3_octets] and [after_t408_octets]: the
      two hand-given texts concatenate to the bytes the server wrote,
      and each is the octet form of the response recorded for it;
    - [after_buffers]: at the end of the run nothing is left unread or
      unwritten on either side, which is the execution fact behind the
      [None] partial read and the two complete flags of each direction.

    What is still not proved is that [XOneH1B.hobs]'s flags are forced
    by the run: they are fields the observation declares, and these
    lemmas show the run agrees with the values declared, not that no
    other value could be declared.  So this is a reachable execution
    together with an observation assembled by hand over its final state,
    not yet a uniform projection of executions.

    On SD-II's V-15: the coordinates here are the raw wire bytes of this
    run, not a re-serialized form.  Request spans come from
    [HSProjReq.qspan], which cuts [c_out] (the bytes the client actually
    wrote); response spans come from [HSLayout.spans_of] of the texts
    [after_out] shows to be the bytes the server actually wrote. *)
Lemma after_said : s_said (as7 []) = [[ok3_r]; [HFMultiEx.r408]].
Proof. reflexivity. Qed.

Lemma after_out : s_out (as7 []) = concat [ok3; HFMultiEx.t408].
Proof. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.

Lemma after_ok3_octets : RspOctets rstrict (B "GET") ok3 ok3_r CKeep.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.

Lemma after_t408_octets : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W.
Qed.

Lemma after_buffers :
  s_in (as7 []) = [] /\ s_left (as7 []) = [] /\ c_in ak8 = [] /\ c_left ak8 = [] /\ s_done (as7 []) = length (s_said (as7 [])).
Proof. repeat split. Qed.

(** The same observation with HCC v1's response views, for the
    comparison: only the two response records differ. *)
Definition after_x1 (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g ak8) (after_qrd cx g) None true true)
    (XOneH1B.BDir (srv_writes (as7 []) [ok3; HFMultiEx.t408]) (cl_takes ak8 l_after) None true true)
    [] (cl_cq ak8) (cl_cr ak8) (srv_sq (as7 [])) (srv_sr (as7 [])) XOne.FromHF XOne.FromHF true.

Lemma after_sent : length (c_sent ak8) = 2.
Proof. vm_compute. reflexivity. Qed.

Lemma after_sread : length (took_prefix (s_log (as7 []))) = 1.
Proof. vm_compute. reflexivity. Qed.

(** Both observations are well-formed, and by the same proof: the
    criterion reads nothing of the response views. *)
Theorem after_xf_wf cx g : XOneH1B.HWF (after_xf cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 2 1); reflexivity.
  - split; [|split].
    + cbn [XOneH1B.hq XOneH1B.bw after_xf]. unfold cl_writes.
      rewrite (qrows_spans (qspan ak8) (c_sent ak8) (fun q => XOneH1B.HQ (qvf cx g q)) 0), after_sent.
      replace (map (qspan ak8) (List.seq 0 2)) with [sq0; sq1] by (vm_compute; reflexivity).
      apply seq_two; vm_compute; lia.
    + cbn [XOneH1B.hq XOneH1B.br after_xf]. unfold after_qrd.
      rewrite (qrows_spans (qspan ak8) (took_prefix (s_log (as7 []))) (fun q => XOneH1B.HQ (qvf cx g q)) 0), after_sread.
      replace (map (qspan ak8) (List.seq 0 1)) with [sq0] by (vm_compute; reflexivity).
      apply seq_one. vm_compute. lia.
    + intros p E. discriminate E.
  - split; [|split].
    + replace (map XOneH1B.bsp (XOneH1B.bw (XOneH1B.hr (after_xf cx g)))) with [sp200; sp408]
        by (vm_compute; reflexivity).
      apply seq_two; vm_compute; lia.
    + replace (map XOneH1B.bsp (XOneH1B.br (XOneH1B.hr (after_xf cx g)))) with [sp200; sp408]
        by (vm_compute; reflexivity).
      apply seq_two; vm_compute; lia.
    + intros p E. discriminate E.
Qed.

Theorem after_x1_wf cx g : XOneH1B.HWF (after_x1 cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 2 1); reflexivity.
  - split; [|split].
    + cbn [XOneH1B.hq XOneH1B.bw after_x1]. unfold cl_writes.
      rewrite (qrows_spans (qspan ak8) (c_sent ak8) (fun q => XOneH1B.HQ (qvf cx g q)) 0), after_sent.
      replace (map (qspan ak8) (List.seq 0 2)) with [sq0; sq1] by (vm_compute; reflexivity).
      apply seq_two; vm_compute; lia.
    + cbn [XOneH1B.hq XOneH1B.br after_x1]. unfold after_qrd.
      rewrite (qrows_spans (qspan ak8) (took_prefix (s_log (as7 []))) (fun q => XOneH1B.HQ (qvf cx g q)) 0), after_sread.
      replace (map (qspan ak8) (List.seq 0 1)) with [sq0] by (vm_compute; reflexivity).
      apply seq_one. vm_compute. lia.
    + intros p E. discriminate E.
  - split; [|split].
    + replace (map XOneH1B.bsp (XOneH1B.bw (XOneH1B.hr (after_x1 cx g)))) with [sp200; sp408]
        by (vm_compute; reflexivity).
      apply seq_two; vm_compute; lia.
    + replace (map XOneH1B.bsp (XOneH1B.br (XOneH1B.hr (after_x1 cx g)))) with [sp200; sp408]
        by (vm_compute; reflexivity).
      apply seq_two; vm_compute; lia.
    + intros p E. discriminate E.
Qed.

(** The verdict on the HCC v1 views: whatever the execution did, this
    observation is not safe, because the client's take of the 200 has no
    fields, content or trailer fields in its view. *)
Theorem after_x1_not_safe cx g : ~ XOneH1B.HSafe (after_x1 cx g).
Proof.
  apply (v1_views_not_safe _ (sp200, Some 0, XOneH1B.HR (rv_of (cmeth ak8 0) (says_close (rsp_fields ok3_r)) true ok3_r))
           (rv_of (cmeth ak8 0) (says_close (rsp_fields ok3_r)) true ok3_r)).
  - vm_compute. left. reflexivity.
  - reflexivity.
Qed.

(** ** HS620: the 408 exception's own condition, under the H1 clause

    HCC v1 needed [RResolve.Resolves0] for this run (HS521); HCC-X's H1
    instance has its own clause, [XOneH1B.Res408], with its own
    requirements - among them that the two sides' views of the 408
    agree, that the take is the client's last, that its interval is no
    earlier take's, and that every earlier exchange has its final
    response.  All of them hold here. *)

Lemma after_xf_br cx g :
  XOneH1B.br (XOneH1B.hr (after_xf cx g)) =
  [(sp200, Some 0, rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false);
   (sp408, Some 1, rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true)].
Proof. vm_compute. reflexivity. Qed.

Lemma after_xf_bw cx g :
  XOneH1B.bw (XOneH1B.hr (after_xf cx g)) =
  [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false);
   (sp408, None, rsp_hv_conn HFMultiEx.r408 true)].
Proof. vm_compute. reflexivity. Qed.

Lemma after_cmeth : cmeth ak8 0 = req_method gq /\ cmeth ak8 1 = req_method gq.
Proof. vm_compute. split; reflexivity. Qed.

Theorem after_xf_res408 cx g : XOneH1B.Res408 (after_xf cx g) 1.
Proof.
  exists [(sp200, Some 0, rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false)],
         (sp408, Some 1, rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true),
         [(sp200, Some 0, rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false)],
         (sp408, None, rsp_hv_conn HFMultiEx.r408 true).
  split; [exact (after_xf_br cx g)|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [exact (after_xf_bw cx g)|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [right; vm_compute; reflexivity|].
  split; [reflexivity|].
  split.
  { cbn [XOneH1B.bval snd]. rewrite (proj2 after_cmeth).
    apply rsp_hv_conn_known_ok. vm_compute. reflexivity. }
  split; [intros x [<-|[]]; vm_compute; discriminate|].
  split.
  { exists (sq1, Some 1, XOneH1B.HQ (qvf cx g gq)). split; [|reflexivity].
    cbn [XOneH1B.hq XOneH1B.bw after_xf]. unfold cl_writes.
    replace (qrows (qspan ak8) 0 (c_sent ak8) (fun q => XOneH1B.HQ (qvf cx g q)))
      with [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (sq1, Some 1, XOneH1B.HQ (qvf cx g gq))]
      by (vm_compute; reflexivity).
    right. left. reflexivity. }
  split; [reflexivity|].
  split; [reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [vm_compute; lia|].
  split; [intros x [<-|[]]; cbn [XOneH1B.bkey fst snd]; discriminate|].
  intros j Lj. assert (j = 0) as -> by lia.
  exists (sp200, Some 0, rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false).
  split; [left; reflexivity|].
  split; [reflexivity|].
  vm_compute. reflexivity.
Qed.

(** So on this execution the candidate's verdict is not [HViol] by the
    misattribution of the 408 alone: it turns on whether the
    observation without that take is consistent
    ([XOneH1B.res408_consistent]).  What the client did file is a
    misattribution in the candidate's sense - the 408 was written for no
    exchange and taken for request 1 - and that is exactly the take the
    clause excuses. *)
Theorem after_xf_misattr cx g : XOne.Misattr (XOne.rsp (XOneH1B.xone (after_xf cx g))).
Proof.
  exists (XOne.Rd 1 (Some 1) (XOneH1B.srcof (XOneH1B.bw (XOneH1B.hr (after_xf cx g))) sp408)
            (rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true)),
         (XOne.Wr (0, 1) None (rsp_hv_conn HFMultiEx.r408 true)).
  split.
  { cbn [XOneH1B.xone XOne.rsp XOneH1B.xdir XOne.r]. rewrite app_nil_r.
    apply in_map_iff. exists (1, (sp408, Some 1, rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true)).
    split; [reflexivity|]. apply in_indexed. rewrite (after_xf_br cx g). reflexivity. }
  split.
  { cbn [XOneH1B.xone XOne.rsp XOneH1B.xdir XOne.w].
    apply in_map_iff. exists (1, (sp408, None, rsp_hv_conn HFMultiEx.r408 true)).
    split; [reflexivity|]. apply in_indexed. rewrite (after_xf_bw cx g). reflexivity. }
  split; [cbn [XOne.rs]; rewrite (after_xf_bw cx g); vm_compute; reflexivity|].
  cbn [XOne.rk XOne.wk]. discriminate.
Qed.

(** ** HS621: the observation without the excused take is consistent

    [XOneH1B.res408_consistent] turns the verdict on the observation
    [XOneH1B.strip] leaves: the client's last take removed, everything
    else kept.  On this run that observation has one take in each
    direction, each of a written instance of its own exchange. *)

Lemma after_xf_hq_bw cx g :
  XOneH1B.bw (XOneH1B.hq (after_xf cx g)) =
  [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (sq1, Some 1, XOneH1B.HQ (qvf cx g gq))].
Proof. cbn [XOneH1B.hq XOneH1B.bw after_xf]. unfold cl_writes. vm_compute. reflexivity. Qed.

Lemma after_xf_hq_br cx g :
  XOneH1B.br (XOneH1B.hq (after_xf cx g)) = [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq))].
Proof. cbn [XOneH1B.hq XOneH1B.br after_xf]. unfold after_qrd. vm_compute. reflexivity. Qed.

Lemma after_xf_states cx g :
  XOneH1B.hcq (after_xf cx g) = [(0, XOne.Ended); (1, XOne.Ended)] /\
  XOneH1B.hcr (after_xf cx g) = [(0, XOne.Ended); (1, XOne.Ended)] /\
  XOneH1B.hsq (after_xf cx g) = [(0, XOne.Ended)] /\
  XOneH1B.hsr (after_xf cx g) = [(0, XOne.Ended)].
Proof. cbn [XOneH1B.hcq XOneH1B.hcr XOneH1B.hsq XOneH1B.hsr after_xf]. vm_compute. repeat split. Qed.

(** The rows of the stripped observation, as the candidate reads them. *)
Lemma strip_after_rsp cx g :
  XOne.r (XOneH1B.xdir (XOneH1B.hr (XOneH1B.strip (after_xf cx g)))) =
  [XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false)].
Proof.
  cbn [XOneH1B.strip XOneH1B.hr XOneH1B.br XOneH1B.bw XOneH1B.bp].
  rewrite (after_xf_br cx g), (after_xf_bw cx g). vm_compute. reflexivity.
Qed.

Lemma strip_after_rsp_w cx g :
  XOne.w (XOneH1B.xdir (XOneH1B.hr (XOneH1B.strip (after_xf cx g)))) =
  [XOne.Wr (0, 0) (Some 0) (rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false);
   XOne.Wr (0, 1) None (rsp_hv_conn HFMultiEx.r408 true)].
Proof.
  cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bw]. rewrite (after_xf_bw cx g). vm_compute. reflexivity.
Qed.

Lemma after_xf_rqs_r cx g :
  XOne.r (XOneH1B.xdir (XOneH1B.hq (after_xf cx g))) =
  [XOne.Rd 0 (Some 0) (Some (0, 0)) (XOneH1B.HQ (qvf cx g gq))].
Proof.
  cbn [XOneH1B.xdir XOne.r]. rewrite (after_xf_hq_br cx g), (after_xf_hq_bw cx g).
  cbn [XOne.indexed List.seq length combine map XOneH1B.bkey XOneH1B.bval XOneH1B.bsp fst snd XOneH1B.bp].
  replace (XOneH1B.srcof [(sq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (sq1, Some 1, XOneH1B.HQ (qvf cx g gq))] sq0)
    with (Some ((0, 0) : XOne.iid)) by (vm_compute; reflexivity).
  destruct (XOneH1B.bp (XOneH1B.hq (after_xf cx g))) eqn:E; [discriminate E|reflexivity].
Qed.

Lemma after_xf_rqs_w cx g :
  XOne.w (XOneH1B.xdir (XOneH1B.hq (after_xf cx g))) =
  [XOne.Wr (0, 0) (Some 0) (XOneH1B.HQ (qvf cx g gq)); XOne.Wr (0, 1) (Some 1) (XOneH1B.HQ (qvf cx g gq))].
Proof.
  cbn [XOneH1B.xdir XOne.w]. rewrite (after_xf_hq_bw cx g).
  cbn [XOne.indexed List.seq length combine map XOneH1B.bkey XOneH1B.bval fst snd]. reflexivity.
Qed.

Lemma lookup_all_ended (l : list (nat * XOne.st)) k s :
  (forall p, In p l -> snd p = XOne.Ended) -> XOne.lookup l k = Some s -> s = XOne.Ended.
Proof. intros Ha L. exact (Ha (k, s) (XOne.lookup_in l k s L)). Qed.

Lemma strip_after_br cx g :
  XOneH1B.br (XOneH1B.hr (XOneH1B.strip (after_xf cx g))) =
  [(sp200, Some 0, rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false)].
Proof.
  cbn [XOneH1B.strip XOneH1B.hr XOneH1B.br]. rewrite (after_xf_br cx g). reflexivity.
Qed.

Theorem after_xf_noconflict cx g : ~ XOneH1B.HConflict0 (XOneH1B.strip (after_xf cx g)).
Proof.
  pose proof (after_xf_states cx g) as (Ecq & Ecr & Esq & Esr).
  intros [C | [Bq | [Br | [Oq | [Or | Cc]]]]].
  - destruct C as [Dq | [Dr | [Orp | [Ef | [Ec | Ec]]]]].
    + cbn [XOneH1B.xone XOne.rqs] in Dq. rewrite XOneH1B.strip_hq in Dq.
      unfold XOne.DirConflict, XOne.Misattr, XOne.Changed, XOne.Dup, XOne.Unwritten, XOne.Unmatched in Dq.
      rewrite (after_xf_rqs_r cx g), (after_xf_rqs_w cx g) in Dq.
      destruct Dq as [(x & y & Ix & Iy & Es & Ek) | [(x & y & Ix & Iy & Es & Ek & Nk) | [(x & y & i & Ix & Iy & Ep & _ & _) | [(_ & x & i & Ix & Es & Ni) | (_ & x & Ix & Es & _)]]]].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk] in Es, Ek.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk] in Es, Ek; [exact (Ek eq_refl)|discriminate Es].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk XOne.rv] in Es, Ek, Nk.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk XOne.wv] in Es, Ek, Nk; [|discriminate Es].
        exact (Nk (XOneH1B.hok_refl _)).
      * destruct Ix as [<-|[]]. destruct Iy as [<-|[]]. cbn [XOne.rp] in Ep. exact (Ep eq_refl).
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. injection Es as <-.
        apply Ni. cbn [map XOne.wi]. left. reflexivity.
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. discriminate Es.
    + cbn [XOneH1B.xone XOne.rsp] in Dr. unfold XOne.DirConflict, XOne.Misattr, XOne.Changed, XOne.Dup, XOne.Unwritten, XOne.Unmatched in Dr.
      rewrite (strip_after_rsp cx g), (strip_after_rsp_w cx g) in Dr.
      destruct Dr as [(x & y & Ix & Iy & Es & Ek) | [(x & y & Ix & Iy & Es & Ek & Nk) | [(x & y & i & Ix & Iy & Ep & _ & _) | [(_ & x & i & Ix & Es & Ni) | (_ & x & Ix & Es & _)]]]].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk] in Es, Ek.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk] in Es, Ek; [exact (Ek eq_refl)|discriminate Es].
      * destruct Ix as [<-|[]]. cbn [XOne.rs XOne.rk XOne.rv] in Es, Ek, Nk.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wi XOne.wk XOne.wv] in Es, Ek, Nk; [|discriminate Es].
        rewrite (proj1 after_cmeth) in Nk. exact (Nk (XOneH1B.hok_refl _)).
      * destruct Ix as [<-|[]]. destruct Iy as [<-|[]]. cbn [XOne.rp] in Ep. exact (Ep eq_refl).
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. injection Es as <-.
        apply Ni. cbn [map XOne.wi]. left. reflexivity.
      * destruct Ix as [<-|[]]. cbn [XOne.rs] in Es. discriminate Es.
    + unfold XOne.Orphan in Orp. destruct Orp as [(_ & k & Ik & Nk) | (_ & k & Ik & Nk)].
      * apply Nk. cbn [XOneH1B.xone XOne.rsp XOne.rqs] in Ik |- *.
        unfold XOne.wkeys in Ik. unfold XOne.rkeys.
        rewrite (strip_after_rsp_w cx g) in Ik. cbn [map XOne.wk XOne.somes] in Ik.
        rewrite XOneH1B.strip_hq, (after_xf_rqs_r cx g). cbn [map XOne.rk XOne.somes].
        destruct Ik as [<-|[]]. left. reflexivity.
      * apply Nk. cbn [XOneH1B.xone XOne.rsp XOne.rqs] in Ik |- *.
        unfold XOne.rkeys in Ik. unfold XOne.wkeys.
        rewrite (strip_after_rsp cx g) in Ik. cbn [map XOne.rk XOne.somes] in Ik.
        rewrite XOneH1B.strip_hq, (after_xf_rqs_w cx g). cbn [map XOne.wk XOne.somes].
        destruct Ik as [<-|[]]. left. reflexivity.
    + unfold XOne.ExtraFinal in Ef. destruct Ef as (x & y & k & Ix & Iy & Ep & _).
      cbn [XOneH1B.xone XOne.rsp] in Ix, Iy. rewrite (strip_after_rsp cx g) in Ix, Iy.
      destruct Ix as [<-|[]]. destruct Iy as [<-|[]]. cbn [XOne.rp] in Ep. exact (Ep eq_refl).
    + unfold XOne.EndConflict in Ec. destruct Ec as (k & s & _ & Lw & Ns).
      cbn [XOneH1B.xone XOne.cq XOneH1B.strip XOneH1B.hcq] in Lw.
      rewrite Ecq in Lw. apply Ns.
      refine (lookup_all_ended _ k s _ Lw). intros p [<-|[<-|[]]]; reflexivity.
    + unfold XOne.EndConflict in Ec. destruct Ec as (k & s & _ & Lw & Ns).
      cbn [XOneH1B.xone XOne.sr XOneH1B.strip XOneH1B.hsr] in Lw.
      rewrite Esr in Lw. apply Ns.
      refine (lookup_all_ended _ k s _ Lw). intros p [<-|[]]; reflexivity.
  - unfold XOneH1B.Boundary in Bq. destruct Bq as (_ & [(x & Ix & Nx) | (p & Ep & _)]).
    + rewrite XOneH1B.strip_hq, (after_xf_hq_br cx g) in Ix.
      destruct Ix as [<-|[]]. apply Nx. rewrite XOneH1B.strip_hq, (after_xf_hq_bw cx g).
      cbn [map XOneH1B.bsp fst snd]. left. reflexivity.
    + rewrite XOneH1B.strip_hq in Ep. discriminate Ep.
  - unfold XOneH1B.Boundary in Br. destruct Br as (_ & [(x & Ix & Nx) | (p & Ep & _)]).
    + rewrite (strip_after_br cx g) in Ix.
      destruct Ix as [<-|[]]. apply Nx.
      cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bw]. rewrite (after_xf_bw cx g).
      cbn [map XOneH1B.bsp fst snd]. left. reflexivity.
    + cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bp] in Ep. discriminate Ep.
  - unfold XOneH1B.Overlap in Oq. destruct Oq as (p & x & Ep & _). rewrite XOneH1B.strip_hq in Ep. discriminate Ep.
  - unfold XOneH1B.Overlap in Or. destruct Or as (p & x & Ep & _). cbn [XOneH1B.strip XOneH1B.hr XOneH1B.bp] in Ep. discriminate Ep.
  - unfold XOneH1B.CompConflict in Cc. destruct Cc as (c & Ic & _). cbn [XOneH1B.strip XOneH1B.hcomp] in Ic. destruct Ic.
Qed.

(** So the candidate does not judge this execution a violation: the only
    misattribution is the one the 408 clause excuses. *)
Theorem after_xf_consistent cx g : ~ XOneH1B.HConflict (after_xf cx g).
Proof. exact (XOneH1B.res408_consistent _ 1 (after_xf_res408 cx g) (after_xf_noconflict cx g)). Qed.

(** ** HS622: the records are complete

    [XOneH1B.HComplete] asks for the nine items of evidence, the method
    of every keyed response record, and that the connection be finished.
    The one condition the execution does not settle by itself is the
    request views being full, which by HS474 is the target identity
    being determined - the same condition HCC v1 carries. *)

Lemma hq_full v : RField5.qfull v -> XOneH1B.hfull (XOneH1B.HQ v).
Proof.
  intros (M & (t & i & Et & Ec & Ei) & F & C & T & S).
  cbn [XOneH1B.HQ]. unfold XOneH1B.hfull.
  cbn [XOneH1B.h1k XOneH1B.h1m XOneH1B.h1f XOneH1B.h1c XOneH1B.h1tr XOneH1B.h1t XOneH1B.h1st].
  split; [discriminate|]. split; [exact M|]. split; [exact F|]. split; [exact C|]. split; [exact T|].
  split.
  - intros _. split; [exists t, i; split; [exact Et|split; [exact Ec|exact Ei]]|exact S].
  - intros N. exfalso. exact (N eq_refl).
Qed.

Lemma after_xf_rsp_r cx g :
  XOne.r (XOneH1B.xdir (XOneH1B.hr (after_xf cx g))) =
  [XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false);
   XOne.Rd 1 (Some 1) (Some (0, 1)) (rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true)].
Proof.
  cbn [XOneH1B.xdir XOne.r]. rewrite (after_xf_br cx g), (after_xf_bw cx g). vm_compute. reflexivity.
Qed.

Lemma after_xf_rsp_w cx g :
  XOne.w (XOneH1B.xdir (XOneH1B.hr (after_xf cx g))) =
  [XOne.Wr (0, 0) (Some 0) (rsp_hv_known (req_method gq) HFDuplexEx.ok3_r false);
   XOne.Wr (0, 1) None (rsp_hv_conn HFMultiEx.r408 true)].
Proof. cbn [XOneH1B.xdir XOne.w]. rewrite (after_xf_bw cx g). vm_compute. reflexivity. Qed.

Lemma after_xf_rqs cx g : XOne.rqs (XOneH1B.xone (after_xf cx g)) = XOneH1B.xdir (XOneH1B.hq (after_xf cx g)).
Proof. reflexivity. Qed.

Lemma after_xf_rsp cx g : XOne.rsp (XOneH1B.xone (after_xf cx g)) = XOneH1B.xdir (XOneH1B.hr (after_xf cx g)).
Proof. reflexivity. Qed.

Lemma after_xf_keys cx g :
  XOne.wkeys (XOne.rqs (XOneH1B.xone (after_xf cx g))) = [0; 1] /\
  XOne.rkeys (XOne.rqs (XOneH1B.xone (after_xf cx g))) = [0].
Proof.
  rewrite (after_xf_rqs cx g). unfold XOne.wkeys, XOne.rkeys.
  rewrite (after_xf_rqs_w cx g), (after_xf_rqs_r cx g).
  cbn [map XOne.wk XOne.rk XOne.somes]. split; reflexivity.
Qed.

Theorem after_xf_complete cx g : HSOne.TargetDet cx gq -> XOneH1B.HComplete (after_xf cx g).
Proof.
  intros TD.
  assert (Qf : XOneH1B.hfull (XOneH1B.HQ (qvf cx g gq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD. }
  pose proof (after_xf_states cx g) as (Ecq & Ecr & Esq & Esr).
  pose proof (after_xf_keys cx g) as (Eks & Erd).
  split; [|split].
  - unfold XOne.Evidence. rewrite (after_xf_rqs cx g), (after_xf_rsp cx g).
    split; [cbn [XOneH1B.xone XOne.pc XOne.ps after_xf]; split; discriminate|].
    split; [split; reflexivity|].
    split; [split; reflexivity|].
    split.
    { intros x Ix. rewrite (after_xf_rqs_r cx g) in Ix. destruct Ix as [<-|[]]. discriminate. }
    split.
    { intros x Ix. rewrite (after_xf_rsp_r cx g) in Ix. destruct Ix as [<-|[<-|[]]]; discriminate. }
    split.
    { intros x i Ix Es. rewrite (after_xf_rqs_r cx g) in Ix. destruct Ix as [<-|[]].
      cbn [XOne.rs] in Es. injection Es as <-.
      rewrite (after_xf_rqs_w cx g). cbn [map XOne.wi]. left. reflexivity. }
    split.
    { intros x i Ix Es. rewrite (after_xf_rsp_r cx g) in Ix. rewrite (after_xf_rsp_w cx g).
      cbn [map XOne.wi]. destruct Ix as [<-|[<-|[]]]; cbn [XOne.rs] in Es; injection Es as <-;
        [left; reflexivity|right; left; reflexivity]. }
    split.
    { split.
      - intros y Iy. rewrite (after_xf_rqs_w cx g) in Iy.
        destruct Iy as [<-|[<-|[]]]; cbn [XOne.wv]; exact Qf.
      - intros x Ix. rewrite (after_xf_rqs_r cx g) in Ix.
        destruct Ix as [<-|[]]; cbn [XOne.rv]; exact Qf. }
    split.
    + intros y Iy. rewrite (after_xf_rsp_w cx g) in Iy. destruct Iy as [<-|[<-|[]]]; cbn [XOne.wv].
      * apply rsp_hv_known_full. vm_compute. discriminate.
      * apply rsp_hv_conn_full.
    + intros x Ix. rewrite (after_xf_rsp_r cx g) in Ix. destruct Ix as [<-|[<-|[]]]; cbn [XOne.rv];
        apply rsp_hv_known_full; vm_compute; discriminate.
  - unfold XOneH1B.MethFull. rewrite (after_xf_rsp cx g). split.
    + intros y Iy Nk. rewrite (after_xf_rsp_w cx g) in Iy. destruct Iy as [<-|[<-|[]]]; cbn [XOne.wv XOne.wk] in *.
      * apply rsp_hv_known_meth.
      * exfalso. exact (Nk eq_refl).
    + intros x Ix _. rewrite (after_xf_rsp_r cx g) in Ix.
      destruct Ix as [<-|[<-|[]]]; cbn [XOne.rv]; apply rsp_hv_known_meth.
  - unfold XOneH1B.HFinished. cbv zeta. rewrite Eks, Erd.
    split.
    { intros k Ik. cbn [XOneH1B.xone XOne.cq]. rewrite Ecq.
      exists XOne.Ended. destruct Ik as [<-|[<-|[]]]; split; reflexivity. }
    split.
    { intros k Ik. cbn [XOneH1B.xone XOne.cr]. rewrite Ecr.
      exists XOne.Ended. destruct Ik as [<-|[<-|[]]]; split; reflexivity. }
    split.
    { intros k Ik. destruct Ik as [<-|[<-|[]]].
      - left. split; [left; reflexivity|]. split.
        + intros j Ij. cbn [XOneH1B.xone XOne.sq]. rewrite Esq.
          exists XOne.Ended. destruct Ij as [<-|[]]; split; reflexivity.
        + intros j Ij. cbn [XOneH1B.xone XOne.sr]. rewrite Esr.
          exists XOne.Ended. destruct Ij as [<-|[]]; split; reflexivity.
      - right. split; [intros [E|[]]; discriminate E|]. right. exact (after_xf_res408 cx g). }
    split.
    { unfold XOneH1B.TakenQ. cbv zeta. intros y Iy. rewrite (after_xf_rqs_w cx g) in Iy.
      destruct Iy as [<-|[<-|[]]].
      - left. exists (XOne.Rd 0 (Some 0) (Some (0, 0)) (XOneH1B.HQ (qvf cx g gq))).
        split; [rewrite (after_xf_rqs_r cx g); left; reflexivity|reflexivity].
      - right. exists 1. split; [reflexivity|]. right. right. exact (after_xf_res408 cx g). }
    split.
    { unfold XOneH1B.TakenR. cbv zeta. intros y Iy. rewrite (after_xf_rsp_w cx g) in Iy.
      destruct Iy as [<-|[<-|[]]]; left.
      - exists (XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false)).
        split; [rewrite (after_xf_rsp_r cx g); left; reflexivity|reflexivity].
      - exists (XOne.Rd 1 (Some 1) (Some (0, 1)) (rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true)).
        split; [rewrite (after_xf_rsp_r cx g); right; left; reflexivity|reflexivity]. }
    split.
    { intros k Lk. cbn [XOneH1B.xone XOne.cr] in Lk. rewrite Ecr in Lk.
      pose proof (XOne.lookup_in _ _ _ Lk) as Ik. rewrite (after_xf_rsp cx g), (after_xf_rsp_r cx g).
      destruct Ik as [E|[E|[]]]; injection E as <-.
      - exists (XOne.Rd 0 (Some 0) (Some (0, 0)) (rsp_hv_known (cmeth ak8 0) HFDuplexEx.ok3_r false)).
        split; [left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity].
      - exists (XOne.Rd 1 (Some 1) (Some (0, 1)) (rsp_hv_known (cmeth ak8 1) HFMultiEx.r408 true)).
        split; [right; left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. }
    split; reflexivity.
Qed.

(** ** HS623: the verdict on this execution

    Well-formed, consistent, complete: the candidate judges the run of
    HS516 safe, and it is the 408 clause that carries the one
    misattribution the client's own records contain. *)
Theorem after_xf_safe cx g : HSOne.TargetDet cx gq -> XOneH1B.HSafe (after_xf cx g).
Proof.
  intros TD. split; [exact (after_xf_wf cx g)|].
  split; [exact (after_xf_consistent cx g)|exact (after_xf_complete cx g TD)].
Qed.

Theorem after_xf_not_viol cx g : ~ XOneH1B.HViol (after_xf cx g).
Proof. intros (_ & C). exact (after_xf_consistent cx g C). Qed.

Theorem after_xf_not_gap cx g : HSOne.TargetDet cx gq -> ~ XOneH1B.HGap (after_xf cx g).
Proof. intros TD (_ & _ & Nc). exact (Nc (after_xf_complete cx g TD)). Qed.
