(** * HS-V-C, HS596 to HS600 (file HSSides): the projection's seams, side
      by side

    The review of HS571-HS590 left four corrections about where a
    projection condition comes from.  This file closes them.

    - HS-F247: the negative result on [HSFinal.DomRange] has to keep the
      relation between the execution and the observation it is about.
      [dom_range_no_safe_faithful] is [HSBoth.dom_both_no_safe_universal]
      with the domain strengthened to [HSFinal.DomRange] and its condition
      on the writer's own requests kept.
    - HS-F249: [HSSeam.layout_statok] asks [HSLayout.LayoutOk], which
      speaks about the client as well, and the proof never uses that part.
      [ServerLayout] is the server's own share of it; [server_statok] and
      [server_funr] follow from that alone.
    - HS-F248: [HSLayout.LayoutOk] is not a definition of a faithful
      projection.  [layout_split] says exactly what it is: the server's
      layout and two conditions on the client ([ClientSeen]) that are
      facts of this line's two runs and nothing more.  [ServerLayoutQ]
      drops the one method shared by every response, for pipelines whose
      requests do not all use the same method.
    - HS-F250: the second half of F242.  Adding the connection's own
      response grows the client's archive at that index and leaves the
      server's table there empty, because the server's tag for it is
      [None]; [seam_tables] states both, and [after_seam_sides] shows the
      two sides of the seam on the 200-then-408 run.

    Also the ledger the review asked for: [after_sources] and
    [low42_sources] collect, for the positive and the negative witness,
    every component of the observation that is now read off the two sides'
    own states.  No file of this line or of HF is changed.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS-F247: the negative result, with the observation tied to the run

    [HSRegress.dom_range_no_safe_universal] quantifies over observations
    with nothing linking them to the execution.  The form below is the one
    the review asked for: the writer's own requests, as the run has them,
    decide which observations the statement is about. *)

Theorem dom_range_no_safe_faithful (g : request -> nat) : exists m,
  DomRange cl2 origin_idle (ok4, os3 m) [os3 m; os2 m; os1 m; sfresh] /\
  (forall (o : @RHccI.iobs qview) xs b sts wv rv,
     RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) ->
     ~ HCCv1.Safe (one o xs b sts wv rv)).
Proof.
  destruct (dom_range_safe_no g) as (m & _ & _ & _ & Dr & _).
  destruct (dom_both_no_safe_universal g) as (_ & _ & Nu).
  exists m. split; [exact Dr|exact Nu].
Qed.

(** ** HS-F249: the server's own share of a layout

    [HSLayout.LayoutOk] has five clauses; two of them speak about the
    client.  These three are the server's. *)

Definition ServerLayout (meth : bytes) (s : sconn)
                        (ts : list bytes) (sts : list ((nat * nat) * nat)) : Prop :=
  concat ts = s_out s
  /\ Forall2 (fun t r => exists en, RspOctets rstrict meth t r en) ts (concat (s_said s))
  /\ sts = table_of ts (concat (s_said s)).

(** The client's share, named so that it is visible as an assumption and
    not as part of what a projection means. *)
Definition ClientSeen (k : cconn) (s : sconn) : Prop :=
  c_all k = s_out s /\ map snd (c_got k) = concat (s_said s).

Theorem layout_split meth k s ts sts :
  LayoutOk meth k s ts sts <-> ServerLayout meth s ts sts /\ ClientSeen k s.
Proof.
  split.
  - intros (Ec & Ek & Eg & Fa & Es).
    split; [split; [exact Ec|split; [exact Fa|exact Es]]|split; [exact Ek|exact Eg]].
  - intros ((Ec & Fa & Es) & (Ek & Eg)).
    split; [exact Ec|]. split; [exact Ek|]. split; [exact Eg|]. split; [exact Fa|exact Es].
Qed.

Corollary layout_server meth k s ts sts : LayoutOk meth k s ts sts -> ServerLayout meth s ts sts.
Proof. intros L. exact (proj1 (proj1 (layout_split meth k s ts sts) L)). Qed.

(** Every row is one response of the server's own writing, at a span of
    the server's own stream.  No clause about the client is used. *)
Theorem server_layout_sound meth s ts sts (L : ServerLayout meth s ts sts) :
  forall n a e st, nth_error sts n = Some ((a, e), st) ->
  exists t r, nth_error ts n = Some t
           /\ nth_error (concat (s_said s)) n = Some r
           /\ seg a e (s_out s) = t
           /\ (exists en, RspOctets rstrict meth t r en)
           /\ st = rsp_status r.
Proof.
  destruct L as (Ec & Fa & Es).
  intros n a e st E. rewrite Es in E.
  destruct (nth_error_combine _ _ n (a, e) st E) as (Esp & Est).
  destruct (spans_cover ts n a e Esp) as (t & Nt & Eseg).
  destruct (nth_error_map_some _ _ n st Est) as (r & Nr & Er).
  exists t, r. split; [exact Nt|]. split; [exact Nr|].
  split; [rewrite <- Ec; exact Eseg|].
  split; [exact (forall2_nth _ ts _ Fa n t r Nt Nr)|exact Er].
Qed.

(** The function of the table, and with it [RResolve.StatOK] and
    [RHop5.FunR], come from the server's share alone: non-empty spans
    start at distinct offsets, and the status at a span is the status of
    the response written there.  Whether the client has received all of it
    or filed all of it plays no part. *)

Theorem table_span_status (s : sconn) (ts : list bytes) (sts : list ((nat * nat) * nat)) :
  sts = table_of ts (concat (s_said s)) ->
  Forall (fun t => t <> []) ts ->
  forall n sp st0, nth_error sts n = Some (sp, st0) ->
  forall st, In (sp, st) sts -> st = st0.
Proof.
  intros Es Ne n sp st0 En st Hin.
  destruct (In_nth_error _ _ Hin) as (m & Em).
  rewrite Es in En, Em.
  destruct sp as (a, e).
  destruct (nth_error_combine _ _ n (a, e) st0 En) as (Esn & Estn).
  destruct (nth_error_combine _ _ m (a, e) st Em) as (Esm & Estm).
  assert (Enm : n = m)
    by exact (spans_from_start_inj ts Ne 0 n m a e a e Esn Esm eq_refl).
  subst m. rewrite Estn in Estm. injection Estm as <-. reflexivity.
Qed.

Corollary server_span_status meth s ts sts (L : ServerLayout meth s ts sts) :
  Forall (fun t => t <> []) ts ->
  forall n sp st0, nth_error sts n = Some (sp, st0) ->
  forall st, In (sp, st) sts -> st = st0.
Proof. exact (table_span_status s ts sts (proj2 (proj2 L))). Qed.

Corollary server_statok meth s ts sts (L : ServerLayout meth s ts sts) :
  Forall (fun t => t <> []) ts ->
  forall n sp, nth_error sts n = Some (sp, 408) -> StatOK sts sp.
Proof.
  intros Ne n sp En st Hin. exact (server_span_status meth s ts sts L Ne n sp 408 En st Hin).
Qed.

Corollary server_funr meth s ts sts (L : ServerLayout meth s ts sts) :
  Forall (fun t => t <> []) ts -> FunR sts.
Proof.
  intros Ne x s1 s2 H1 H2.
  destruct (In_nth_error _ _ H1) as (n & En).
  exact (eq_sym (server_span_status meth s ts sts L Ne n x s1 En s2 H2)).
Qed.

(** The two runs' tables are server layouts, so the two corollaries above
    have instances. *)
Corollary after_server_layout (m : bytes) :
  ServerLayout (B "GET") (as7 m) [ok3; HFMultiEx.t408] sts_after.
Proof. exact (layout_server _ ak8 _ _ _ (after_layout m)). Qed.

Corollary low42_server_layout (m : bytes) :
  ServerLayout (B "GET") (bs7 T42 R42 m) [T42; HFMultiEx.t408] (sts_low T42 R42).
Proof. exact (layout_server _ (bk8 T42 R42) _ _ _ (low42_layout m)). Qed.

Corollary after_statok_server (m : bytes) : StatOK sts_after sp408.
Proof.
  exact (server_statok (B "GET") (as7 m) [ok3; HFMultiEx.t408] sts_after
           (after_server_layout m) ltac:(repeat constructor; vm_compute; discriminate)
           1 sp408 ltac:(vm_compute; reflexivity)).
Qed.

Corollary low42_statok_server (m : bytes) : StatOK (sts_low T42 R42) (spB T42).
Proof.
  exact (server_statok (B "GET") (bs7 T42 R42 m) [T42; HFMultiEx.t408] (sts_low T42 R42)
           (low42_server_layout m) ltac:(repeat constructor; vm_compute; discriminate)
           1 (spB T42) ltac:(vm_compute; reflexivity)).
Qed.

(** ** HS-F248: a layout with one method for each response

    [ServerLayout] shares one method between every response of the
    connection, which a pipeline of different methods does not.  The
    general form takes the method per position; the shared one is the
    constant case.  Nothing above about the table's function uses the
    method at all, so the statuses still behave. *)

Definition ServerLayoutQ (fm : nat -> bytes) (s : sconn)
                         (ts : list bytes) (sts : list ((nat * nat) * nat)) : Prop :=
  concat ts = s_out s
  /\ (forall n t r, nth_error ts n = Some t -> nth_error (concat (s_said s)) n = Some r ->
        exists en, RspOctets rstrict (fm n) t r en)
  /\ sts = table_of ts (concat (s_said s)).

Theorem server_layout_q meth s ts sts :
  ServerLayout meth s ts sts -> ServerLayoutQ (fun _ => meth) s ts sts.
Proof.
  intros (Ec & Fa & Es). split; [exact Ec|].
  split; [|exact Es].
  intros n t r Nt Nr. exact (forall2_nth _ ts _ Fa n t r Nt Nr).
Qed.

Theorem server_q_sound fm s ts sts (L : ServerLayoutQ fm s ts sts) :
  forall n a e st, nth_error sts n = Some ((a, e), st) ->
  exists t r, nth_error ts n = Some t
           /\ nth_error (concat (s_said s)) n = Some r
           /\ seg a e (s_out s) = t
           /\ (exists en, RspOctets rstrict (fm n) t r en)
           /\ st = rsp_status r.
Proof.
  destruct L as (Ec & Fa & Es).
  intros n a e st E. rewrite Es in E.
  destruct (nth_error_combine _ _ n (a, e) st E) as (Esp & Est).
  destruct (spans_cover ts n a e Esp) as (t & Nt & Eseg).
  destruct (nth_error_map_some _ _ n st Est) as (r & Nr & Er).
  exists t, r. split; [exact Nt|]. split; [exact Nr|].
  split; [rewrite <- Ec; exact Eseg|].
  split; [exact (Fa n t r Nt Nr)|exact Er].
Qed.

Corollary server_q_statok fm s ts sts (L : ServerLayoutQ fm s ts sts) :
  Forall (fun t => t <> []) ts ->
  forall n sp, nth_error sts n = Some (sp, 408) -> StatOK sts sp.
Proof.
  intros Ne n sp En st Hin.
  exact (table_span_status s ts sts (proj2 (proj2 L)) Ne n sp 408 En st Hin).
Qed.

(** ** HS-F250: the two sides of the seam

    Adding the connection's own response to the observation grows the
    client's archive at the index the client filed it under, and leaves
    the server's table at that index empty.  The first is arithmetic on
    the run's labels; the second is the server's own tag. *)

Theorem seam_tables (g0 : list (span * option nat)) (ce0 : list (nat * span))
                    (i : nat) (sp : span) :
  (forall j, RHccI.inst_at (g0 ++ [(sp, None)]) j = RHccI.inst_at g0 j)
  /\ RHccI.recs_at (ce0 ++ [(i, sp)]) i = RHccI.recs_at ce0 i ++ [sp]
  /\ (forall j, j <> i -> RHccI.recs_at (ce0 ++ [(i, sp)]) j = RHccI.recs_at ce0 j).
Proof.
  split; [intros j; exact (inst_at_none g0 sp j)|].
  split.
  - rewrite recs_at_snoc, Nat.eqb_refl. reflexivity.
  - intros j Ne. rewrite recs_at_snoc.
    destruct (Nat.eqb_spec i j) as [E|_]; [exact (match Ne (eq_sym E) with end)|].
    apply app_nil_r.
Qed.

(** The client's archive does grow, record for record, from the run's own
    labels. *)
Theorem recs_grow_at (l : list jev) (i a e : nat) :
  RHccI.recs_at (ic_ev (l ++ [JRec i a e])) i = RHccI.recs_at (ic_ev l) i ++ [(a, e)].
Proof.
  rewrite ic_ev_snoc_rec, recs_at_snoc, Nat.eqb_refl. reflexivity.
Qed.

(** And the server's table cannot grow there, for any run at all: a table
    carrying the server's own tags ([HSDomRun.tags_srv]) has no instance
    at the index of an entry that is not a request the server read. *)
Theorem idled_no_inst (s : sconn) (g : list (span * option nat)) (j : nat) (mm : bytes) :
  map snd g = tags_srv s -> nth_error (s_log s) j = Some (Idled mm) ->
  RHccI.inst_at g j = [].
Proof.
  intros Em Nj.
  destruct (RHccI.inst_at g j) as [|sp rest] eqn:E; [reflexivity|exfalso].
  assert (I : In sp (RHccI.inst_at g j)) by (rewrite E; left; reflexivity).
  unfold RHccI.inst_at in I. apply in_map_iff in I as ((sp0, tg) & Esp & If).
  cbn [fst] in Esp. subst sp0.
  apply filter_In in If as (Ig & Et). cbn [snd] in Et.
  destruct tg as [j0|]; [|discriminate Et].
  apply Nat.eqb_eq in Et. subst j0.
  assert (It : In (Some j) (tags_srv s)).
  { rewrite <- Em. apply in_map_iff. exists (sp, Some j). split; [reflexivity|exact Ig]. }
  apply in_map_iff in It as (p & Etag & _).
  unfold tag_at in Etag.
  destruct (nth_error (s_log s) p) as [[q|st f|m0]|] eqn:Np; try discriminate Etag.
  injection Etag as <-. rewrite Nj in Np. discriminate Np.
Qed.

(** On the 200-then-408 run both sides of the seam are visible at index 1:
    the server's log has [HFServerConn.Idled] there, so its table has no
    instance; the client filed its record there. *)
Theorem after_seam_sides (m : bytes) (v : qview) :
  nth_error (s_log (as7 m)) 1 = Some (Idled m) /\
  RHccI.inst_at (RHccI.ig (oafter v)) 1 = [] /\
  RHccI.recs_at (ic_ev l_after) 1 = [sp408] /\
  RHccI.recs_at (ic_ev l_pre) 1 = [].
Proof.
  split; [reflexivity|].
  split; [exact (idled_no_inst (as7 m) (RHccI.ig (oafter v)) 1 m (after_ig_tags m v) eq_refl)|].
  split; [vm_compute; reflexivity|vm_compute; reflexivity].
Qed.

(** ** The ledger: what each witness's observation is read off, and what is
       still assumed

    [ClientSeen] is the assumption, and it is a fact of each of the two
    runs, not a theorem about executions in general. *)

Theorem after_client_seen (m : bytes) : ClientSeen ak8 (as7 m).
Proof. split; reflexivity. Qed.

Theorem low42_client_seen (m : bytes) : ClientSeen (bk8 T42 R42) (bs7 T42 R42 m).
Proof. split; reflexivity. Qed.

(** The positive witness: every component of its observation comes from
    one side's own state or from the run's own labels. *)
Theorem after_sources (m : bytes) (v : qview) :
  (* the writer's tags are the server's own log *)
  map snd (RHccI.ig (oafter v)) = tags_srv (as7 m) /\
  (* the statuses are the server's own responses, and the reader's are the
     ones the client archived *)
  concat (s_said (as7 m)) = [ok3_r; HFMultiEx.r408] /\
  map snd (c_got ak8) = [ok3_r; HFMultiEx.r408] /\
  map snd sts_after = map rsp_status (concat (s_said (as7 m))) /\
  (* each side's end decision is its own *)
  wv_after = [(sp200, rv_of (req_method gq) (said_rclose (as7 m) 0 false) false ok3_r);
              (sp408, rv_conn (said_rclose (as7 m) 1 true) true HFMultiEx.r408)] /\
  rv_after = [(sp200, rv_of (req_method gq) (got_rclose ak8 0 false) false ok3_r);
              (sp408, rv_of (req_method gq) (got_rclose ak8 1 true) true HFMultiEx.r408)] /\
  (* the methods are the client's own requests *)
  nth_error (c_sent ak8) 0 = Some gq /\ nth_error (c_sent ak8) 1 = Some gq /\
  (* the records are the run's own labels, and the table of origins for the
     request that was answered comes from the run as well *)
  ic_ev l_after = [(0, sp200); (1, sp408)] /\
  (exists gtab, RHccI.recs_at (ic_ev l_pre) 0 = RHccI.inst_at gtab 0 /\ gtab = [(sp200, Some 0)]) /\
  (* and the client's share of the layout is a fact of this run *)
  ClientSeen ak8 (as7 m).
Proof.
  split; [exact (after_ig_tags m v)|].
  destruct (after_responses_from_sides m) as (E1 & E2 & E3).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  destruct (after_views_from_sides m) as (E4 & E5).
  split; [exact E4|]. split; [exact E5|].
  split; [exact (proj1 after_methods_from_client)|].
  split; [exact (proj2 after_methods_from_client)|].
  split; [exact after_ic|].
  split; [destruct after_gtab as (gtab & _ & Hr & Eg); exists gtab; split; [exact Hr|exact Eg]|].
  exact (after_client_seen m).
Qed.

(** The negative witness, the same way: the 042 response's observation is
    read off the two sides as well, which is what keeps HS-F243's
    classification of that run honest -- its [HCCv1.Viol] is not an
    artefact of a hand-written projection. *)
Theorem low42_sources (m : bytes) (v : qview) :
  map snd (RHccI.ig (olow T42 v)) = tags_srv (bs7 T42 R42 m) /\
  concat (s_said (bs7 T42 R42 m)) = [R42; HFMultiEx.r408] /\
  map snd (c_got (bk8 T42 R42)) = [R42; HFMultiEx.r408] /\
  map snd (sts_low T42 R42) = map rsp_status (concat (s_said (bs7 T42 R42 m))) /\
  wv_low T42 R42 = [(spA T42, rv_of (req_method gq) (said_rclose (bs7 T42 R42 m) 0 false) false R42);
                    (spB T42, rv_conn (said_rclose (bs7 T42 R42 m) 1 true) true HFMultiEx.r408)] /\
  rv_low T42 R42 = [(spA T42, rv_of (req_method gq) (got_rclose (bk8 T42 R42) 0 false) false R42);
                    (spB T42, rv_of (req_method gq) (got_rclose (bk8 T42 R42) 1 true) true HFMultiEx.r408)] /\
  nth_error (c_sent (bk8 T42 R42)) 0 = Some gq /\
  nth_error (c_sent (bk8 T42 R42)) 1 = Some gq /\
  ic_ev (l_low T42) = [(0, spA T42); (1, spB T42)] /\
  ClientSeen (bk8 T42 R42) (bs7 T42 R42 m).
Proof.
  split; [exact (low_ig_tags T42 R42 m v)|].
  destruct (low_responses_from_sides T42 R42 m) as (E1 & E2 & E3).
  split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  destruct (low_views_from_sides T42 R42 m) as (E4 & E5).
  split; [exact E4|]. split; [exact E5|].
  split; [exact (proj1 (low_methods_from_client T42 R42))|].
  split; [exact (proj2 (low_methods_from_client T42 R42))|].
  split; [exact (low_ic T42)|].
  exact (low42_client_seen m).
Qed.
