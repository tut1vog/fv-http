(** * HS-VI-A, HS611 to HS615 (file HSXObs): a real HTTP/1.1 observation
      for HCC-X v0.1

    HS-V-C judged HF's executions against HCC v1.  HS-VI judges them
    against the frozen HCC-X v0.1 research candidate
    ([docs/sd-ii-t-final.md]).  This file is the first step: the
    single-hop H1 interface of that candidate, and the observation that
    an HF execution itself gives.

    - HS611 fixes the interface.  The single-hop core is [XOne] (with
      [XOneView], [XOneDec]) and the H1 instance is [XOneH1B]; the entry
      points this line uses are [XOneH1B.hobs], [XOneH1B.HWF],
      [XOneH1B.HConflict], [XOneH1B.HComplete] and the four verdicts
      [XOneH1B.HSafe], [XOneH1B.HViol], [XOneH1B.HGap], [XOneH1B.HIll].
      The candidate's files are frozen by SHA-256
      ([evidence/sd-ii-t/hccx-v01.json], [scripts/check-sd-ii-tfinal.py]);
      nothing here changes them.  [x1_verdicts] and [x1_safe_parts]
      restate what the verdicts are, so a change to them breaks this file.

    - HS612 reads the client's own records off [HFClientConn.cconn]:
      [cl_writes] (the requests it sent, with its own intervals
      [HSProjReq.qspan] and the view [HSOne.qvf] of each), [cl_takes]
      (the responses it filed, in the order of the run's own labels
      [HSProjRead.ic_ev], each with the method the client knows because
      it wrote the request), and the two lifecycle lists [cl_cq],
      [cl_cr].

    - HS613 reads the server's own records off [HFServerConn.sconn]:
      [srv_writes] (the responses it finished, with the intervals of its
      own output and the method it knows only where it read the request)
      and [srv_sq], [srv_sr].  The server's request reads are not taken
      from the client: [SrvReadRows] says what a row of them must be,
      each justified by the server's own [HSJoint.ReadSpan], and
      [srv_reads_of_run] proves the client's intervals are a valid such
      record **because** [HSJoint.conn_read_at] says the server's reads
      land there - the agreement is a theorem of HF, not a premise of
      the projection.

    - HS614 is the byte-interval evidence of instance identity:
      [XOneH1B.srcof] gives a take the written instance whose interval
      is its own, and [src_of_in], [src_of_none] say exactly when.

    - HS615 is the audit.  [hobs_of] assembles the observation; what HF
      does not give is what [hobs_of] takes as arguments: the relevant
      components' divisions, the four record-completeness flags, the
      client's view of the close, and the server's read rows.
      [hobs_of_wf] proves the rest of well-formedness from the
      construction alone.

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
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Local Notation span := (nat * nat)%type.
Local Notation hv := XOneH1B.hv.
Local Notation xrow := (span * option nat * XOneH1B.hv)%type.

(** ** HS611: the interface this line judges against *)

Theorem x1_verdicts (o : XOneH1B.hobs) :
  ~ (XOneH1B.HSafe o /\ XOneH1B.HViol o) /\ ~ (XOneH1B.HSafe o /\ XOneH1B.HGap o) /\
  ~ (XOneH1B.HSafe o /\ XOneH1B.HIll o) /\ ~ (XOneH1B.HViol o /\ XOneH1B.HGap o) /\
  ~ (XOneH1B.HViol o /\ XOneH1B.HIll o) /\ ~ (XOneH1B.HGap o /\ XOneH1B.HIll o).
Proof. exact (XOneH1B.hverdicts_disjoint o). Qed.

Theorem x1_safe_parts (o : XOneH1B.hobs) :
  XOneH1B.HSafe o <-> XOneH1B.HWF o /\ ~ XOneH1B.HConflict o /\ XOneH1B.HComplete o.
Proof. unfold XOneH1B.HSafe. tauto. Qed.

Theorem x1_gap_parts (o : XOneH1B.hobs) :
  XOneH1B.HGap o <-> XOneH1B.HWF o /\ ~ XOneH1B.HConflict o /\ ~ XOneH1B.HComplete o.
Proof. unfold XOneH1B.HGap. tauto. Qed.

(** A partial take is never safe, whatever else holds: HS616 and after
    must therefore say which HF state leaves one. *)
Theorem x1_partial_not_safe (o : XOneH1B.hobs) :
  XOneH1B.bp (XOneH1B.hq o) <> None \/ XOneH1B.bp (XOneH1B.hr o) <> None -> ~ XOneH1B.HSafe o.
Proof. exact (XOneH1B.partial_not_safe o). Qed.

(** ** Rows with their keys *)

Fixpoint qrows (f : nat -> span) (i : nat) (l : list request) (vf : request -> hv) : list xrow :=
  match l with [] => [] | q :: t => (f i, Some i, vf q) :: qrows f (S i) t vf end.

Lemma qrows_length f i l vf : length (qrows f i l vf) = length l.
Proof. revert i. induction l as [|q t IH]; intros i; [reflexivity|cbn [qrows length]; rewrite IH; reflexivity]. Qed.

Lemma qrows_nth f l vf : forall i j,
  nth_error (qrows f i l vf) j = option_map (fun q => (f (i + j), Some (i + j), vf q)) (nth_error l j).
Proof.
  induction l as [|q t IH]; intros i j; [destruct j; reflexivity|].
  destruct j as [|j]; cbn [qrows nth_error option_map].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH (S i) j). rewrite Nat.add_succ_comm. reflexivity.
Qed.

Lemma qrows_in f l vf : forall i x, In x (qrows f i l vf) ->
  exists j q, nth_error l j = Some q /\ x = (f (i + j), Some (i + j), vf q).
Proof.
  intros i x I. apply In_nth_error in I as (j & N). rewrite (qrows_nth f l vf i j) in N.
  destruct (nth_error l j) as [q|] eqn:Nq; [|discriminate]. cbn [option_map] in N.
  injection N as <-. exists j, q. split; [exact Nq|reflexivity].
Qed.

Lemma qrows_keys f l vf : forall i, map XOneH1B.bkey (qrows f i l vf) = map Some (List.seq i (length l)).
Proof.
  induction l as [|q t IH]; intros i; [reflexivity|].
  cbn [qrows length List.seq map]. cbn [XOneH1B.bkey fst snd]. rewrite IH. reflexivity.
Qed.

Lemma qrows_keyed f l vf i x : In x (qrows f i l vf) -> XOneH1B.bkey x <> None.
Proof.
  intros I. destruct (qrows_in f l vf i x I) as (j & q & _ & ->). cbn [XOneH1B.bkey fst snd]. discriminate.
Qed.

(** ** HS612: the client's own records *)

(** The method the client knows for exchange [i]: it wrote the request. *)
Definition cmeth (k : cconn) (i : nat) : bytes :=
  match nth_error (c_sent k) i with Some q => req_method q | None => [] end.

Definition cl_writes (cx : HFTargetUri.inbound) (g : request -> nat) (k : cconn) : list xrow :=
  qrows (qspan k) 0 (c_sent k) (fun q => XOneH1B.HQ (qvf cx g q)).

(** Each take of the run's own label list, with the response the client
    filed at that point and the exchange it filed it under. *)
Definition cl_takes (k : cconn) (l : list jev) : list xrow :=
  map (fun p => (snd (fst p), Some (fst (fst p)),
                 XOneH1B.HR (rv_of (cmeth k (fst (fst p))) (says_close (rsp_fields (snd p))) true (snd p))))
      (combine (ic_ev l) (map snd (c_got k))).

Definition states (f : nat -> XOne.st) (n : nat) : list (nat * XOne.st) :=
  map (fun i => (i, f i)) (List.seq 0 n).

Lemma states_keys f n : map fst (states f n) = List.seq 0 n.
Proof. unfold states. rewrite map_map. cbn [fst]. apply map_id. Qed.

Lemma states_nodup f n : NoDup (map fst (states f n)).
Proof. rewrite states_keys. apply List.seq_NoDup. Qed.

(** The client's send side: the exchange is over once the request's own
    interval is inside what it has already written out. *)
Definition cq_st (k : cconn) (i : nat) : XOne.st :=
  if Nat.leb (snd (qspan k i)) (length (c_out k)) then XOne.Ended else XOne.Going.

(** The client's receive side: over once it filed a final response for
    the exchange; given up once it closed without one. *)
Definition cr_st (k : cconn) (i : nat) : XOne.st :=
  if existsb (fun p => Nat.eqb (fst p) i && negb (interim (rsp_status (snd p)))) (c_got k)
  then XOne.Ended
  else match c_mode k with MClosed => XOne.Aborted | _ => XOne.Going end.

Definition cl_cq (k : cconn) : list (nat * XOne.st) := states (cq_st k) (length (c_sent k)).
Definition cl_cr (k : cconn) : list (nat * XOne.st) := states (cr_st k) (length (c_sent k)).

(** ** HS613: the server's own records *)

Definition sread_n (s : sconn) : nat := length (took_prefix (s_log s)).

(** The server's read side: over once it is no longer reading that
    request's body; the entries that are not takes are not exchanges. *)
Definition sq_st (s : sconn) (j : nat) : XOne.st :=
  match nth_error (s_log s) j with
  | Some (Took q) => match s_mode s with Bodying q' => if Nat.eqb (S j) (length (s_log s)) then XOne.Going else XOne.Ended | _ => XOne.Ended end
  | _ => XOne.Going
  end.

(** The server's write side: over once the group is finished. *)
Definition sr_st (s : sconn) (j : nat) : XOne.st :=
  if Nat.ltb j (s_done s) then XOne.Ended else XOne.Going.

Definition srv_sq (s : sconn) : list (nat * XOne.st) := states (sq_st s) (sread_n s).
Definition srv_sr (s : sconn) : list (nat * XOne.st) := states (sr_st s) (sread_n s).

(** The responses the server finished, group by group, each with the
    group it belongs to. *)
Fixpoint grouped (j : nat) (gs : list (list response)) : list (nat * response) :=
  match gs with [] => [] | ws :: t => map (fun r => (j, r)) ws ++ grouped (S j) t end.

Lemma grouped_in j gs x : In x (grouped j gs) -> exists ws, nth_error gs (fst x - j) = Some ws /\ In (snd x) ws /\ j <= fst x.
Proof.
  revert j. induction gs as [|ws t IH]; intros j I; [destruct I|].
  cbn [grouped] in I. apply in_app_or in I as [I|I].
  - apply in_map_iff in I as (r & <- & Ir). cbn [fst snd]. rewrite Nat.sub_diag.
    exists ws. cbn [nth_error]. split; [reflexivity|split; [exact Ir|lia]].
  - destruct (IH (S j) I) as (ws' & N & Ir & Lj). exists ws'.
    replace (fst x - j) with (S (fst x - S j)) by lia. cbn [nth_error].
    split; [exact N|split; [exact Ir|lia]].
Qed.

(** The server knows the method only where it read the request. *)
Definition srv_view (s : sconn) (j : nat) (r : response) : hv :=
  match nth_error (s_log s) j with
  | Some (Took q) => XOneH1B.HR (rv_of (req_method q) (says_close (rsp_fields r)) true r)
  | _ => XOneH1B.HR (rv_conn (says_close (rsp_fields r)) true r)
  end.

Definition srv_writes (s : sconn) (ts : list bytes) : list xrow :=
  map (fun p => (fst p, tag_at (s_log s) (fst (snd p)), srv_view s (fst (snd p)) (snd (snd p))))
      (combine (HSLayout.spans_of ts) (grouped 0 (s_said s))).

(** What a record of the server's request reads must be: one row for
    each take, keyed by the exchange, valued by the request the server
    read, and placed where the server's own reader put it.  Nothing here
    mentions the client. *)
Definition SrvReadRows (d : scfg) (s : sconn) (vf : request -> hv) (rows : list xrow) : Prop :=
  map XOneH1B.bkey rows = map Some (List.seq 0 (sread_n s)) /\
  forall j x, nth_error rows j = Some x ->
    exists q, nth_error (s_log s) j = Some (Took q) /\ XOneH1B.bval x = vf q /\
      ReadSpan d s j (fst (XOneH1B.bsp x)) (snd (XOneH1B.bsp x)).

Lemma srv_read_rows_length d s vf rows : SrvReadRows d s vf rows -> length rows = sread_n s.
Proof.
  intros (E & _). pose proof (f_equal (@length (option nat)) E) as L.
  rewrite !length_map, List.length_seq in L. exact L.
Qed.

(** The client's intervals are such a record - because HF says the
    server's reads land on them ([HSJoint.conn_read_at]), not because
    the projection assumed the two ends agree. *)
Theorem srv_reads_of_run (cx : HFTargetUri.inbound) (g : request -> nat) c d k s :
  JRun c d jfresh (k, s) ->
  SrvReadRows d s (fun q => XOneH1B.HQ (qvf cx g q))
    (qrows (qspan k) 0 (took_prefix (s_log s)) (fun q => XOneH1B.HQ (qvf cx g q))).
Proof.
  intros R. split; [exact (qrows_keys _ _ _ 0)|].
  intros j x N. rewrite (qrows_nth (qspan k) (took_prefix (s_log s)) _ 0 j) in N.
  destruct (nth_error (took_prefix (s_log s)) j) as [q|] eqn:Nq; [|discriminate].
  cbn [option_map] in N. injection N as <-. cbn [XOneH1B.bval XOneH1B.bsp fst snd].
  exists q. split; [exact (took_prefix_nth _ _ _ Nq)|].
  split; [reflexivity|].
  exact (conn_read_at c d k s j q R (took_prefix_nth _ _ _ Nq)).
Qed.

(** ** HS614: the byte intervals as the evidence of instance identity *)

Lemma in_combine_seq {A} (l : list A) : forall b n (a : A),
  nth_error l n = Some a -> In (b + n, a) (combine (List.seq b (length l)) l).
Proof.
  induction l as [|c l IH]; intros b n a N; [destruct n; discriminate|].
  destruct n as [|n]; cbn [nth_error] in N.
  - injection N as <-. cbn [length List.seq combine]. rewrite Nat.add_0_r. left. reflexivity.
  - cbn [length List.seq combine]. right. replace (b + S n) with (S b + n) by lia.
    exact (IH (S b) n a N).
Qed.

Lemma in_indexed {A} (l : list A) n (a : A) : nth_error l n = Some a -> In (n, a) (XOne.indexed l).
Proof. intros N. unfold XOne.indexed. exact (in_combine_seq l 0 n a N). Qed.

(** A take whose interval is a written interval has delivery evidence,
    and it points at a written instance with that interval. *)
Theorem src_of_in (rows : list xrow) (sp : span) :
  In sp (map XOneH1B.bsp rows) ->
  exists j x, XOneH1B.srcof rows sp = Some (0, j) /\ nth_error rows j = Some x /\ XOneH1B.bsp x = sp.
Proof.
  intros I. unfold XOneH1B.srcof.
  destruct (find (fun p => XOneH1B.span_eqb (XOneH1B.bsp (snd p)) sp) (XOne.indexed rows)) as [p|] eqn:F.
  - destruct p as (jp, xp). apply find_some in F as (Ip & Ep). cbn [snd] in Ep.
    apply XOneH1B.span_eqb_ok in Ep. exists jp, xp. cbn [fst].
    split; [reflexivity|split; [exact (XOne.indexed_nth rows jp xp Ip)|exact Ep]].
  - exfalso. apply in_map_iff in I as (x & Ex & Ix).
    apply In_nth_error in Ix as (j & Nj).
    pose proof (find_none _ _ F (j, x) (in_indexed rows j x Nj)) as Ef.
    cbn [snd] in Ef. rewrite Ex in Ef.
    rewrite (proj2 (XOneH1B.span_eqb_ok sp sp) eq_refl) in Ef. discriminate Ef.
Qed.

(** And a take with no such evidence has no written interval of its own. *)
Theorem src_of_none (rows : list xrow) (sp : span) :
  XOneH1B.srcof rows sp = None -> forall x, In x rows -> XOneH1B.bsp x <> sp.
Proof.
  intros F x Ix E. unfold XOneH1B.srcof in F.
  destruct (find (fun p => XOneH1B.span_eqb (XOneH1B.bsp (snd p)) sp) (XOne.indexed rows)) as [p|] eqn:Ff;
    [discriminate F|clear F].
  apply In_nth_error in Ix as (j & Nj).
  pose proof (find_none _ _ Ff (j, x) (in_indexed rows j x Nj)) as Ef.
  cbn [snd] in Ef. rewrite E in Ef.
  rewrite (proj2 (XOneH1B.span_eqb_ok sp sp) eq_refl) in Ef. discriminate Ef.
Qed.

(** The identity a take is given is the position of a written instance:
    whatever the candidate concludes, it concludes it about the message
    the bytes point at. *)
Theorem src_of_written (rows : list xrow) (sp : span) j :
  XOneH1B.srcof rows sp = Some (0, j) -> exists x, nth_error rows j = Some x /\ XOneH1B.bsp x = sp.
Proof.
  unfold XOneH1B.srcof.
  destruct (find (fun p => XOneH1B.span_eqb (XOneH1B.bsp (snd p)) sp) (XOne.indexed rows)) as [p|] eqn:F;
    [|discriminate].
  destruct p as (jp, xp). apply find_some in F as (Ip & Ep). cbn [snd] in Ep. cbn [fst].
  intros E. injection E as <-. apply XOneH1B.span_eqb_ok in Ep.
  exists xp. split; [exact (XOne.indexed_nth rows jp xp Ip)|exact Ep].
Qed.

(** ** HS615: assembling the observation, and what HF does not give *)

Lemma map_fst_combine_seq {A} (l : list A) : forall b,
  map fst (combine (List.seq b (length l)) l) = List.seq b (length l).
Proof. induction l as [|a l IH]; intros b; [reflexivity|cbn [length List.seq combine map fst]; rewrite IH; reflexivity]. Qed.

Lemma map_snd_combine_seq {A} (l : list A) : forall b,
  map snd (combine (List.seq b (length l)) l) = l.
Proof. induction l as [|a l IH]; intros b; [reflexivity|cbn [length List.seq combine map snd]; rewrite IH; reflexivity]. Qed.

Lemma indexed_fst {A} (l : list A) : map fst (XOne.indexed l) = List.seq 0 (length l).
Proof. unfold XOne.indexed. exact (map_fst_combine_seq l 0). Qed.

Lemma indexed_snd {A} (l : list A) : map snd (XOne.indexed l) = l.
Proof. unfold XOne.indexed. exact (map_snd_combine_seq l 0). Qed.

Lemma somes_map_some (l : list nat) : XOne.somes (map Some l) = l.
Proof. induction l as [|a l IH]; [reflexivity|cbn [map XOne.somes]; rewrite IH; reflexivity]. Qed.

Lemma nodup_pair0 (l : list nat) : NoDup l -> NoDup (map (fun n => ((0, n) : XOne.iid)) l).
Proof.
  induction 1 as [|a l Ha Hl IH]; cbn [map]; [constructor|].
  constructor; [|exact IH]. intros I. apply in_map_iff in I as (b & E & Ib).
  injection E as E. subst b. exact (Ha Ib).
Qed.

(** The two record fields of a direction, read off the rows. *)
Lemma wk_xdir (b : XOneH1B.bdir) : map XOne.wk (XOne.w (XOneH1B.xdir b)) = map XOneH1B.bkey (XOneH1B.bw b).
Proof.
  cbn [XOneH1B.xdir XOne.w]. rewrite map_map. cbn [XOne.wk].
  rewrite <- (map_map snd XOneH1B.bkey). rewrite indexed_snd. reflexivity.
Qed.

Lemma wi_xdir (b : XOneH1B.bdir) :
  map XOne.wi (XOne.w (XOneH1B.xdir b)) = map (fun n => ((0, n) : XOne.iid)) (List.seq 0 (length (XOneH1B.bw b))).
Proof.
  cbn [XOneH1B.xdir XOne.w]. rewrite map_map. cbn [XOne.wi].
  rewrite <- (map_map fst (fun n => ((0, n) : XOne.iid))). rewrite indexed_fst. reflexivity.
Qed.

Lemma rp_xdir (b : XOneH1B.bdir) : XOneH1B.bp b = None ->
  map XOne.rp (XOne.r (XOneH1B.xdir b)) = List.seq 0 (length (XOneH1B.br b)).
Proof.
  intros Ep. cbn [XOneH1B.xdir XOne.r]. rewrite Ep, app_nil_r, map_map. cbn [XOne.rp].
  rewrite <- (map_map fst (fun n : nat => n)), indexed_fst, map_id. reflexivity.
Qed.

Lemma rk_xdir (b : XOneH1B.bdir) : XOneH1B.bp b = None ->
  map XOne.rk (XOne.r (XOneH1B.xdir b)) = map XOneH1B.bkey (XOneH1B.br b).
Proof.
  intros Ep. cbn [XOneH1B.xdir XOne.r]. rewrite Ep, app_nil_r, map_map. cbn [XOne.rk].
  rewrite <- (map_map snd XOneH1B.bkey). rewrite indexed_snd. reflexivity.
Qed.

(** Keys from a key record: every row has one, and they are exactly the
    numbers the record lists. *)
Lemma keys_of_map (rows : list xrow) (l : list nat) :
  map XOneH1B.bkey rows = map Some l -> forall x, In x rows -> XOneH1B.bkey x <> None.
Proof.
  intros E x Ix En. assert (I : In (XOneH1B.bkey x) (map XOneH1B.bkey rows)) by exact (in_map _ _ _ Ix).
  rewrite E, En in I. apply in_map_iff in I as (n & En' & _). discriminate En'.
Qed.

Definition xwkeys (b : XOneH1B.bdir) : list nat := XOne.wkeys (XOneH1B.xdir b).
Definition xrkeys (b : XOneH1B.bdir) : list nat := XOne.rkeys (XOneH1B.xdir b).

Lemma xwkeys_of (b : XOneH1B.bdir) (l : list nat) :
  map XOneH1B.bkey (XOneH1B.bw b) = map Some l -> xwkeys b = l.
Proof. intros E. unfold xwkeys, XOne.wkeys. rewrite wk_xdir, E. exact (somes_map_some l). Qed.

Lemma xrkeys_of (b : XOneH1B.bdir) (l : list nat) : XOneH1B.bp b = None ->
  map XOneH1B.bkey (XOneH1B.br b) = map Some l -> xrkeys b = l.
Proof. intros Ep E. unfold xrkeys, XOne.rkeys. rewrite (rk_xdir b Ep), E. exact (somes_map_some l). Qed.

(** The observation of an HF execution.  Every argument after the two
    states is something the states do not give: the per-response texts
    of the server's output ([ts], HS616 gets them from
    [HSSides.ServerLayout]), the server's own read record ([qrd],
    [SrvReadRows]), the relevant components' divisions ([comp]), the
    four record-completeness flags and the client's evidence of the
    close.  Both sides are [XOne.FromHF]: no external or ideal record. *)
Definition hobs_of (cx : HFTargetUri.inbound) (g : request -> nat) (k : cconn) (s : sconn)
    (l : list jev) (ts : list bytes) (qrd : list xrow) (comp : list (list span))
    (qwc qrc rwc rrc cl : bool) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g k) qrd None qwc qrc)
    (XOneH1B.BDir (srv_writes s ts) (cl_takes k l) None rwc rrc)
    comp (cl_cq k) (cl_cr k) (srv_sq s) (srv_sr s) XOne.FromHF XOne.FromHF cl.

Lemma hobs_of_hq cx g k s l ts qrd comp qwc qrc rwc rrc cl :
  XOneH1B.hq (hobs_of cx g k s l ts qrd comp qwc qrc rwc rrc cl) = XOneH1B.BDir (cl_writes cx g k) qrd None qwc qrc.
Proof. reflexivity. Qed.

Lemma hobs_of_hr cx g k s l ts qrd comp qwc qrc rwc rrc cl :
  XOneH1B.hr (hobs_of cx g k s l ts qrd comp qwc qrc rwc rrc cl) = XOneH1B.BDir (srv_writes s ts) (cl_takes k l) None rwc rrc.
Proof. reflexivity. Qed.

(** The request direction's exchanges: the client's are its sent
    requests, the server's are its takes. *)
Theorem hobs_of_keys cx g (d : scfg) k s l ts qrd comp qwc qrc rwc rrc cl :
  SrvReadRows d s (fun q => XOneH1B.HQ (qvf cx g q)) qrd ->
  xwkeys (XOneH1B.hq (hobs_of cx g k s l ts qrd comp qwc qrc rwc rrc cl)) = List.seq 0 (length (c_sent k)) /\
  xrkeys (XOneH1B.hq (hobs_of cx g k s l ts qrd comp qwc qrc rwc rrc cl)) = List.seq 0 (sread_n s).
Proof.
  intros (Ek & _). split.
  - apply xwkeys_of. cbn [XOneH1B.bw XOneH1B.hq hobs_of]. unfold cl_writes.
    exact (qrows_keys _ _ _ 0).
  - apply xrkeys_of; [reflexivity|]. cbn [XOneH1B.br XOneH1B.hq hobs_of]. exact Ek.
Qed.

(** Well-formedness, from the construction alone: the writer identities
    are the positions in each record, a reader position is one take,
    every request row carries its exchange, and the four lifecycle lists
    carry exactly the exchanges their side has.  [XOneH1B.HWF] needs on
    top of this only [XOneH1B.BSeq], the intervals' exclusivity, which
    HS616 takes from the layout. *)
Theorem hobs_of_wf cx g (d : scfg) k s l ts qrd comp qwc qrc rwc rrc cl :
  SrvReadRows d s (fun q => XOneH1B.HQ (qvf cx g q)) qrd ->
  sread_n s <= length (c_sent k) ->
  XOne.WF (XOneH1B.xone (hobs_of cx g k s l ts qrd comp qwc qrc rwc rrc cl)).
Proof.
  intros Hr Ln. pose proof Hr as (Ek & _).
  assert (Dw : forall b : XOneH1B.bdir, NoDup (map XOne.wi (XOne.w (XOneH1B.xdir b)))).
  { intros b. rewrite wi_xdir. exact (nodup_pair0 _ (List.seq_NoDup _ _)). }
  assert (Dr : forall b : XOneH1B.bdir, XOneH1B.bp b = None -> NoDup (map XOne.rp (XOne.r (XOneH1B.xdir b)))).
  { intros b Ep. rewrite (rp_xdir b Ep). exact (List.seq_NoDup _ _). }
  assert (Ew : xwkeys (XOneH1B.BDir (cl_writes cx g k) qrd None qwc qrc) = List.seq 0 (length (c_sent k))).
  { apply xwkeys_of. cbn [XOneH1B.bw]. unfold cl_writes. exact (qrows_keys _ _ _ 0). }
  assert (Er : xrkeys (XOneH1B.BDir (cl_writes cx g k) qrd None qwc qrc) = List.seq 0 (sread_n s)).
  { apply xrkeys_of; [reflexivity|]. cbn [XOneH1B.br]. exact Ek. }
  unfold XOne.WF. cbn [XOneH1B.xone XOne.rqs XOne.rsp XOne.cq XOne.cr XOne.sq XOne.sr hobs_of XOneH1B.hq XOneH1B.hr].
  split; [split; [apply Dw|apply Dr; reflexivity]|].
  split; [split; [apply Dw|apply Dr; reflexivity]|].
  split.
  { split.
    - intros y Iy. cbn [XOneH1B.xdir XOne.w] in Iy. apply in_map_iff in Iy as (q & <- & Iq). destruct q as (jq, xq).
      cbn [XOne.wk]. apply (qrows_keyed (qspan k) (c_sent k) (fun q0 => XOneH1B.HQ (qvf cx g q0)) 0).
      exact (XOne.indexed_in _ _ _ Iq).
    - intros x Ix. cbn [XOneH1B.xdir XOne.r] in Ix. rewrite app_nil_r in Ix.
      apply in_map_iff in Ix as (q & <- & Iq). destruct q as (jq, xq). cbn [XOne.rk].
      exact (keys_of_map qrd _ Ek _ (XOne.indexed_in _ _ _ Iq)). }
  assert (Sub : forall (f : nat -> XOne.st) n m, n <= m ->
            XOne.StWF (states f n) (List.seq 0 m)).
  { intros f n m Lm. split; [exact (states_nodup f n)|].
    intros k0 Ik. rewrite states_keys in Ik. apply in_seq in Ik. apply in_seq. lia. }
  unfold cl_cq, cl_cr, srv_sq, srv_sr. unfold xwkeys, xrkeys in Ew, Er.
  rewrite Ew, Er.
  split; [exact (Sub _ _ _ (le_n _))|].
  split; [exact (Sub _ _ _ (le_n _))|].
  split; [exact (Sub _ _ _ (le_n _))|exact (Sub _ _ _ (le_n _))].
Qed.

(** ** The audit of the sources (HS615)

    Each row of each record, and where in the two HF states it comes
    from.  Nothing in this section reads one side's record off the
    other's state. *)

(** The client's request rows: its own sent requests, its own
    intervals. *)
Theorem cl_writes_faithful (cx : HFTargetUri.inbound) (g : request -> nat) c d k s j x :
  JRun c d jfresh (k, s) -> nth_error (cl_writes cx g k) j = Some x ->
  exists q, nth_error (c_sent k) j = Some q /\
    XOneH1B.bkey x = Some j /\ XOneH1B.bval x = XOneH1B.HQ (qvf cx g q) /\
    WriteSpan k j (fst (XOneH1B.bsp x)) (snd (XOneH1B.bsp x)).
Proof.
  intros R N. unfold cl_writes in N. rewrite (qrows_nth (qspan k) (c_sent k) _ 0 j) in N.
  destruct (nth_error (c_sent k) j) as [q|] eqn:Nq; [|discriminate].
  cbn [option_map] in N. injection N as <-. cbn [XOneH1B.bkey XOneH1B.bval XOneH1B.bsp fst snd].
  exists q. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (conn_write_at c d k s j q R Nq).
Qed.

Lemma nth_error_pair {A B} (l : list (A * B)) n a b :
  nth_error (map fst l) n = Some a -> nth_error (map snd l) n = Some b -> nth_error l n = Some (a, b).
Proof.
  rewrite !nth_error_map. destruct (nth_error l n) as [p|] eqn:E; cbn; [|discriminate].
  intros Ea Eb. injection Ea as <-. injection Eb as <-. destruct p. reflexivity.
Qed.

(** The client's response rows: the responses it filed, in the order of
    the run's own labels, each under the exchange it filed it under and
    with the method it knows because it wrote the request. *)
Theorem cl_takes_faithful c d l k s n x :
  STRun c d l (k, s) -> nth_error (cl_takes k l) n = Some x ->
  exists i sp r, nth_error (ic_ev l) n = Some (i, sp) /\ nth_error (c_got k) n = Some (i, r) /\
    XOneH1B.bsp x = sp /\ XOneH1B.bkey x = Some i /\
    XOneH1B.bval x = XOneH1B.HR (rv_of (cmeth k i) (says_close (rsp_fields r)) true r).
Proof.
  intros T N. unfold cl_takes in N. rewrite nth_error_map in N.
  destruct (nth_error (combine (ic_ev l) (map snd (c_got k))) n) as [p|] eqn:Ep; [|discriminate].
  cbn [option_map] in N. injection N as <-. destruct p as (pa, pb).
  destruct (HSLayout.nth_error_combine _ _ _ _ _ Ep) as (E1 & E2).
  destruct pa as (i, sp). exists i, sp, pb.
  cbn [XOneH1B.bsp XOneH1B.bkey XOneH1B.bval fst snd].
  split; [exact E1|].
  split; [|split; [reflexivity|split; [reflexivity|reflexivity]]].
  apply nth_error_pair; [|exact E2].
  rewrite <- (ic_ev_labels c d l k s T). rewrite nth_error_map, E1. reflexivity.
Qed.

(** The server's response rows: the responses it finished, with the
    intervals of its own output and the exchange its own log gives. *)
Theorem srv_writes_faithful s ts n x :
  nth_error (srv_writes s ts) n = Some x ->
  exists sp j r, nth_error (HSLayout.spans_of ts) n = Some sp /\
    nth_error (grouped 0 (s_said s)) n = Some (j, r) /\
    XOneH1B.bsp x = sp /\ XOneH1B.bkey x = tag_at (s_log s) j /\ XOneH1B.bval x = srv_view s j r.
Proof.
  intros N. unfold srv_writes in N. rewrite nth_error_map in N.
  destruct (nth_error (combine (HSLayout.spans_of ts) (grouped 0 (s_said s))) n) as [p|] eqn:Ep; [|discriminate].
  cbn [option_map] in N. injection N as <-. destruct p as (pa, pb).
  destruct (HSLayout.nth_error_combine _ _ _ _ _ Ep) as (E1 & E2).
  destruct pb as (j, r). exists pa, j, r.
  cbn [XOneH1B.bsp XOneH1B.bkey XOneH1B.bval fst snd].
  split; [exact E1|]. split; [exact E2|].
  split; [reflexivity|split; [reflexivity|reflexivity]].
Qed.

(** A response the server wrote for no exchange of its own log is keyed
    by no exchange: the connection's own response is a connection-level
    instance in the candidate's sense, not a response of request [j]. *)
Theorem srv_writes_conn_key s ts n x j r :
  nth_error (srv_writes s ts) n = Some x ->
  nth_error (grouped 0 (s_said s)) n = Some (j, r) ->
  (forall q, nth_error (s_log s) j <> Some (Took q)) -> XOneH1B.bkey x = None.
Proof.
  intros N Ng Nt. destruct (srv_writes_faithful s ts n x N) as (sp & j' & r' & _ & Ng' & _ & Ek & _).
  rewrite Ng in Ng'. injection Ng' as <- <-. rewrite Ek. unfold tag_at.
  destruct (nth_error (s_log s) j) as [[q|st m|m]|] eqn:E; [|reflexivity|reflexivity|reflexivity].
  exfalso. exact (Nt q eq_refl).
Qed.

(** The server's own view of a group it read carries the method
    ([XOneH1B.h1me]); of a group it did not read, none - so a
    connection-level response never claims a method the server does not
    have.  [XOneH1B.MethFull] asks for the method only where the row has
    an exchange, and [srv_writes_conn_key] says such a row has none. *)
Theorem srv_view_meth s j r :
  (forall q, nth_error (s_log s) j <> Some (Took q)) ->
  XOneH1B.h1me (srv_view s j r) = None.
Proof.
  intros Nt. unfold srv_view.
  destruct (nth_error (s_log s) j) as [[q|st m|m]|] eqn:E; [exfalso; exact (Nt q eq_refl)|reflexivity|reflexivity|reflexivity].
Qed.
