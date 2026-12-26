(** * SD-II-RC: the normal and the violation witness of DCore v0.3

    RC15: a unified execution of HF -- the client pipelines two GETs, the
    server reads both and answers each with a 200, the client reads both --
    on which every clause is judged and holds ([rc_normal]).

    RC16: a unified execution of HF -- the run of HS274: the server's own
    408 for an idle connection, a client at the [Must] level that throws
    away the head of that 408, registers a GET and reads the rest as a 200
    -- on which every clause is judged, the request and semantic clauses
    hold and the response clause fails ([rc_violation]).  The client of
    that run does not obey [Should]: DCore v0.3 judges runs whose ends
    deviate from what HF prescribes for a compliant end, as long as the run
    is in the domain. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HFDuplexEx HFMultiEx
  HFMethod HFClient HFPipe HSIdle SORead SOResp SONs SOFour RCCore.
From FvHttp Require SOEvent SOWrite SOCtl TwoHop HIHttp HISem HIAdmit HFTargetUri SNTarget SNField SMCore.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The context: a direct connection, nothing granted *)
Definition P0 : pol :=
  @HISem.Policy TwoHop.fview HIHttp.ha (list bytes) unit 1 HIHttp.hnf
    (fun _ => @HISem.Step TwoHop.fview HIHttp.ha (fun v => v) (fun _ => False))
    (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False).
Definition cx0 : nat -> HFTargetUri.inbound := fun _ => SNTarget.cxh.

(** Where both ends see the same message, [R3h] holds and judges. *)
Lemma r3h_same c0 (P : pol) (e : @HISem.exec TwoHop.fview unit) : HISem.p_last P = 1 -> SNTarget.SourceExists P e ->
  (forall j i, HISem.src e 0 j i -> HISem.view e 1 j = HISem.view e 0 i) ->
  (forall j i, HISem.src e 0 j i -> SNTarget.IdentT c0 (HISem.view e 0 i)) ->
  SNField.R3h (fun _ => c0) wire P e /\ SNTarget.TargetJudged (fun _ => c0) P e.
Proof.
  intros L Se V Id. assert (K0 : forall k, k < HISem.p_last P -> k = 0) by (intros k; rewrite L; lia).
  split; [split; [exact Se|]|].
  - split; [intros k j i Lk _ S _; pose proof (K0 k Lk); subst k; rewrite (V j i S); reflexivity|].
    split.
    { intros k j i Lk _ S I. pose proof (K0 k Lk); subst k. rewrite (V j i S). split; [exact I|].
      intros a b A Bq dd _. rewrite A in Bq. injection Bq as <-. apply SNTarget.compeq_refl. }
    split.
    { intros k j i n Lk _ S _ _ _. pose proof (K0 k Lk); subst k. rewrite (V j i S). unfold SNField.FKeep.
      match goal with |- context [if ?b then _ else _] => destruct b end; [split; [reflexivity|intros _; reflexivity]|reflexivity]. }
    intros k j i Lk _ S _. pose proof (K0 k Lk); subst k. rewrite (V j i S). reflexivity.
  - intros k j i Lk _ S. pose proof (K0 k Lk); subst k. exact (Id j i S).
Qed.

(** ** RC15: the pipeline *)
Definition pk1 : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Definition pk2 : cconn := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend.
Definition pk3 : cconn := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] gu gu MSend.
Definition pk4 : cconn := mkCconn [] [] EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend.
Definition pk5 : cconn := mkCconn (ok3 ++ ok3) (ok3 ++ ok3) EOpen [gq; gq] [gq; gq] [] (gu ++ gu) [] MSend.
Definition pk6 : cconn := mkCconn (ok3 ++ ok3) ok3 EOpen [gq; gq] [gq] [(0, ok3_r)] (gu ++ gu) [] MSend.
Definition ps1 : sconn := mkSconn (gu ++ gu) (gu ++ gu) EOpen [] Reading false 0 [] [] [] WOpen [].
Definition ps2 : sconn := mkSconn (gu ++ gu) gu EOpen [Took gq] Reading false 0 [] [] [] WOpen [].
Definition ps3 : sconn := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 0 [] [] [] WOpen [].
Definition ps4 : sconn := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] [] ok3 WOpen [].
Definition ps5 : sconn := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 1 [[ok3_r]] ok3 [] WOpen [].
Definition ps6 : sconn := mkSconn (gu ++ gu) [] EOpen [Took gq; Took gq] Reading false 2 [[ok3_r]; [ok3_r]] ok3 ok3 WOpen [].

Definition pipe_u : list ustep :=
  [(SCli, ((cfresh, sfresh), (pk1, sfresh))); (SCli, ((pk1, sfresh), (pk2, sfresh)));
   (SCli, ((pk2, sfresh), (pk3, sfresh))); (SCli, ((pk3, sfresh), (pk4, sfresh)));
   (SSrv, ((pk4, sfresh), (pk4, ps1))); (SSrv, ((pk4, ps1), (pk4, ps2))); (SSrv, ((pk4, ps2), (pk4, ps3)));
   (SSrv, ((pk4, ps3), (pk4, ps4))); (SSrv, ((pk4, ps4), (pk4, ps5))); (SSrv, ((pk4, ps5), (pk4, ps6)));
   (SSrv, ((pk4, ps6), (pk4, two_s)));
   (SCli, ((pk4, two_s), (pk5, two_s))); (SCli, ((pk5, two_s), (pk6, two_s))); (SCli, ((pk6, two_s), (two_k, two_s)))].

Theorem pipe_utr : UTr cl2 origin2 pipe_u (two_k, two_s).
Proof.
  assert (V : ReqOctets strict gu gq false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep) by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  pose proof (U_cli cl2 origin2 [] cfresh sfresh pk1 (U_here _ _) (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)) (C0 _) (fin_same _ _ _ _)) as U1.
  pose proof (U_cli _ _ _ _ _ pk2 U1 (K_write cl2 pk1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) as U2.
  pose proof (U_cli _ _ _ _ _ pk3 U2 (K_start cl2 pk2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)) (C0 _) (fin_same _ _ _ _)) as U3.
  pose proof (U_cli _ _ _ _ _ pk4 U3 (K_write cl2 pk3 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))) (C0 _) (fin_same _ _ _ _)) as U4.
  pose proof (U_srv _ _ _ _ _ ps1 U4 (W_arrive origin2 sfresh (gu ++ gu) eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) as U5.
  assert (H2 : SStep origin2 ps1 ps2).
  { apply (W_take origin2 ps1 (Took gq) Reading gu false eq_refl (R1_take _ _ _ _ _ _ _ _ (Rq gu) (or_intror (conj eq_refl G)))).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (H3 : SStep origin2 ps2 ps3).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    apply (W_take origin2 ps2 (Took gq) Reading [] false eq_refl (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G)))).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (H4 : SStep origin2 ps3 ps4).
  { apply (W_answer origin2 ps3 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)); [|intros E; discriminate E|intros D; discriminate D].
    intros _ E. discriminate E. }
  assert (H5 : SStep origin2 ps4 ps5) by exact (W_write origin2 ps4 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  assert (H6 : SStep origin2 ps5 ps6).
  { apply (W_answer origin2 ps5 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)); [|intros E; discriminate E|intros D; discriminate D].
    intros _ E. discriminate E. }
  assert (H7 : SStep origin2 ps6 two_s) by exact (W_write origin2 ps6 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
  pose proof (U_srv _ _ _ _ _ _ U5 H2 (Cr _) (fin_same _ _ _ _)) as U6.
  pose proof (U_srv _ _ _ _ _ _ U6 H3 (Cr _) (fin_same _ _ _ _)) as U7.
  pose proof (U_srv _ _ _ _ _ _ U7 H4 (Cr _) (fin_same _ _ _ _)) as U8.
  pose proof (U_srv _ _ _ _ _ _ U8 H5 (Cr _) (fin_same _ _ _ _)) as U9.
  pose proof (U_srv _ _ _ _ _ _ U9 H6 (Cr _) (fin_same _ _ _ _)) as U10.
  pose proof (U_srv _ _ _ _ _ _ U10 H7 (Cr _) (fin_same _ _ _ _)) as U11.
  pose proof (U_cli _ _ _ _ _ pk5 U11 (K_arrive cl2 pk4 (ok3 ++ ok3) eq_refl ltac:(discriminate)) (Cr _) (fin_same _ _ _ _)) as U12.
  pose proof (U_cli _ _ _ _ _ pk6 U12 (K_final cl2 pk5 gq [gq] ok3_r ok3 CKeep (or_introl eq_refl) eq_refl (Cs ok3) eq_refl) (Cr _) (fin_same _ _ _ _)) as U13.
  pose proof (Cs []) as C1. rewrite app_nil_r in C1.
  exact (U_cli _ _ _ _ _ two_k U13 (K_final cl2 pk6 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl) (Cr _) (fin_same _ _ _ _)).
Qed.

Lemma pipe_fin : ufin pipe_u = (two_k, two_s).
Proof. reflexivity. Qed.
Lemma pipe_tooks : tooks (uls pipe_u) = [(gq, 0); (gq, length gu)].
Proof. vm_compute. reflexivity. Qed.
Lemma pipe_msgs : SOEvent.msgs (uls pipe_u) = SOCtl.w2.
Proof. vm_compute. reflexivity. Qed.

Theorem rc_normal : UTr cl2 origin2 pipe_u (two_k, two_s) /\ Safe03 cx0 P0 pipe_u.
Proof.
  split; [exact pipe_utr|].
  assert (Ws := SOWrite.pipeline_wspans).
  assert (Is : SNTarget.IdentT SNTarget.cxh (SNField.fview_of gq)) by (vm_compute; reflexivity).
  assert (Sv : forall j i, HISem.src (alpha pipe_u) 0 j i -> HISem.view (alpha pipe_u) 1 j = SNField.fview_of gq /\ HISem.view (alpha pipe_u) 0 i = SNField.fview_of gq).
  { intros j i (_ & Li & w & q & p & _ & N & _). cbn [alpha aexec HISem.view aview] in *. rewrite pipe_fin in *. cbn [fst c_sent two_k length] in *.
    rewrite pipe_tooks in *. split.
    - destruct j as [|[|j]]; cbn in N; [injection N as <- <-; reflexivity|injection N as <- <-; reflexivity|destruct j; discriminate N].
    - destruct i as [|[|i]]; [reflexivity|reflexivity|lia]. }
  assert (Se : SNTarget.SourceExists P0 (alpha pipe_u)).
  { intros k j Lk Lj. cbn in Lk. assert (k = 0) as -> by lia. cbn [alpha aexec HISem.msgs amsgs] in Lj. rewrite pipe_tooks in Lj.
    exists j. cbn [alpha aexec HISem.msgs HISem.src amsgs asrc]. rewrite pipe_fin. cbn [fst c_sent two_k length]. split; [cbn in Lj |- *; lia|].
    split; [reflexivity|]. split; [cbn in Lj |- *; lia|]. exists SOCtl.w2.
    destruct j as [|[|j]]; [exists gq, 0|exists gq, (length gu)|cbn in Lj; lia]; rewrite pipe_tooks; (split; [exact Ws|split; reflexivity]). }
  assert (Vq : forall j i, HISem.src (alpha pipe_u) 0 j i -> HISem.view (alpha pipe_u) 1 j = HISem.view (alpha pipe_u) 0 i).
  { intros j i S. destruct (Sv j i S) as (-> & ->). reflexivity. }
  assert (Iq : forall j i, HISem.src (alpha pipe_u) 0 j i -> SNTarget.IdentT SNTarget.cxh (HISem.view (alpha pipe_u) 0 i)).
  { intros j i S. destruct (Sv j i S) as (_ & ->). exact Is. }
  destruct (r3h_same SNTarget.cxh P0 (alpha pipe_u) eq_refl Se Vq Iq) as (R3 & Tj).
  split; [split; [|split]|split].
  - unfold CReq. rewrite pipe_fin. cbn [fst].
    apply (proj2 (SOWrite.jr1e_iff _ _ _ _ (proj1 (utr_runs _ _ _ _ _ pipe_utr)) Ws)).
    unfold SOEvent.R1e. rewrite pipe_msgs. apply SOCtl.r1p_self.
    + unfold SOCtl.w2. constructor; [intros [E|[]]; vm_compute in E; discriminate E|constructor; [intros []|constructor]].
    + intros [|[|i]] [|[|j]] L1 L2; vm_compute in L2 |- *; lia.
  - exact R3.
  - unfold CResp. rewrite pipe_fin. cbn [fst snd]. destruct two_done as (_ & F & _).
    assert (Fa : Forall (fun y : ustep => s_done (snd (snd (snd y))) <= length (c_sent (fst (snd (snd y))))) pipe_u).
    { apply Forall_forall. intros y Hy. apply Nat.leb_le. revert y Hy.
      apply (proj1 (forallb_forall (fun y : ustep => Nat.leb (s_done (snd (snd (snd y)))) (length (c_sent (fst (snd (snd y)))))) pipe_u)).
      vm_compute. reflexivity. }
    exact (inst_attrib_rv _ _ _ _ _ (utr_strun _ _ _ _ pipe_utr Fa) F (or_introl eq_refl)).
  - exact Tj.
  - unfold JudgedA. rewrite pipe_fin. left. reflexivity.
Qed.

(** ** RC16: the run of HS274 *)
Definition lax_u (m : bytes) : list ustep :=
  [(SSrv, ((cfresh, sfresh), (cfresh, ref_s2 m))); (SSrv, ((cfresh, ref_s2 m), (cfresh, sm2 m)));
   (SSrv, ((cfresh, sm2 m), (cfresh, sm3 m)));
   (SCli, ((cfresh, sm3 m), (km1, sm3 m))); (SCli, ((km1, sm3 m), (km2, sm3 m))); (SCli, ((km2, sm3 m), (km3, sm3 m)));
   (SSrv, ((km3, sm3 m), (km3, sm4 m)));
   (SCli, ((km3, sm4 m), (km4, sm4 m))); (SCli, ((km4, sm4 m), (km5, sm4 m)))].

Theorem lax_utr : exists m, UTr cl_lax origin_late (lax_u m) (km5, sm4 m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  destruct (idle_framed [] m eq_refl Am) as (NH & NC).
  pose proof (r408b_wrote m NH NC) as Wr.
  assert (Rp : Replied (Idled m) [r408b] t408b CClose) by (exists r408b, false; split; [reflexivity|split; [reflexivity|exact Wr]]).
  assert (B0 : forall s : sconn, s_all s = [] -> Begins (s_all s) (c_out cfresh)) by (intros s E; rewrite E; exists []; reflexivity).
  assert (H1 : SStep origin_late sfresh (ref_s2 m)).
  { refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
    - apply R1_idle. reflexivity.
    - apply E_idle; [reflexivity|exact I|exact Am]. }
  assert (H2 : SStep origin_late (ref_s2 m) (sm2 m)).
  { refine (W_answer origin_late (ref_s2 m) (Idled m) [r408b] t408b CClose true eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
    - exact Rp.
    - discriminate.
    - intros _. reflexivity.
    - intros _ _. reflexivity.
    - intros _ _. vm_compute. reflexivity.
    - intros D. discriminate D.
    - intros X. discriminate X. }
  assert (H3 : SStep origin_late (sm2 m) (sm3 m)).
  { refine (W_write origin_late (sm2 m) head408 smug_t _ _); [exact split408|right; left; reflexivity]. }
  pose proof (U_srv cl_lax origin_late [] cfresh sfresh _ (U_here _ _) H1 (B0 (ref_s2 m) eq_refl) (fin_same _ _ _ _)) as U1.
  pose proof (U_srv _ _ _ _ _ _ U1 H2 (B0 (sm2 m) eq_refl) (fin_same _ _ _ _)) as U2.
  pose proof (U_srv _ _ _ _ _ _ U2 H3 (B0 (sm3 m) eq_refl) (fin_same _ _ _ _)) as U3.
  assert (Cn : forall a, Begins a (a ++ [])) by (intros a; exists []; reflexivity).
  pose proof (U_cli _ _ _ _ _ km1 U3 (K_arrive cl_lax cfresh head408 eq_refl ltac:(discriminate)) ltac:(exists []; rewrite app_nil_r; reflexivity) (fin_same _ _ _ _)) as U4.
  assert (Kx : KStep cl_lax km1 km2).
  { apply (K_extra cl_lax km1 CAdrift); [left; reflexivity|reflexivity| |discriminate]. apply U_adrift. exact lax_adrift. }
  pose proof (U_cli _ _ _ _ _ km2 U4 Kx ltac:(exists []; rewrite app_nil_r; reflexivity) (fin_same _ _ _ _)) as U5.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  pose proof (U_cli _ _ _ _ _ km3 U5 (K_start cl_lax km2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)) ltac:(exists []; rewrite app_nil_r; reflexivity) (fin_same _ _ _ _)) as U6.
  assert (H4 : SStep origin_late (sm3 m) (sm4 m)).
  { refine (W_write origin_late (sm3 m) smug_t [] _ _); [symmetry; apply app_nil_r|right; left; reflexivity]. }
  pose proof (U_srv _ _ _ _ _ _ U6 H4 ltac:(exists []; reflexivity) (fin_same _ _ _ _)) as U7.
  pose proof (U_cli _ _ _ _ _ km4 U7 (K_arrive cl_lax km3 smug_t eq_refl ltac:(discriminate)) ltac:(exists []; rewrite app_nil_r; reflexivity) (fin_same _ _ _ _)) as U8.
  assert (Cs : ClientSays (c_role cl_lax) (c_end km4) (req_method gq) (c_in km4) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax km4]. apply CS_read. rewrite <- (app_nil_r smug_t).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (smug_octets false) [])). }
  exists m.
  exact (U_cli _ _ _ _ _ km5 U8 (K_final cl_lax km4 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)) ltac:(exists []; rewrite app_nil_r; reflexivity) (fin_same _ _ _ _)).
Qed.

Lemma lax_fin m : ufin (lax_u m) = (km5, sm4 m).
Proof. reflexivity. Qed.
Lemma lax_tooks m : tooks (uls (lax_u m)) = [].
Proof. vm_compute. reflexivity. Qed.
Lemma lax_msgs m : SOEvent.msgs (uls (lax_u m)) = [].
Proof. vm_compute. reflexivity. Qed.
Lemma lax_recs m : recs (ulj (lax_u m)) = recs l_lax.
Proof. vm_compute. reflexivity. Qed.

(** The server took no request: the semantic clause has nothing to
    compare and judges the whole run, whatever the context. *)
Lemma lax_alpha_empty m k j : j < HISem.msgs (alpha (lax_u m)) (S k) -> False.
Proof. cbn [alpha aexec HISem.msgs amsgs]. destruct k; [rewrite lax_tooks; cbn; lia|cbn; lia]. Qed.

Theorem rc_violation : exists m, UTr cl_lax origin_late (lax_u m) (km5, sm4 m) /\ forall cx (P : pol),
  Viol03 cx P (lax_u m) /\ Judged cx P (lax_u m) /\
  CReq (lax_u m) /\ CSem cx P (lax_u m) /\ ~ CResp (lax_u m).
Proof.
  destruct lax_utr as (m & U). exists m. split; [exact U|]. intros cx P.
  assert (Nr : ~ CResp (lax_u m)).
  { unfold CResp. rewrite lax_fin. cbn [fst snd]. intros RV. exact (lax_not_rv m (rv_recs _ _ _ _ (lax_recs m) RV)). }
  assert (Ja : JudgedA (lax_u m)) by (unfold JudgedA; rewrite lax_fin; left; reflexivity).
  assert (Jt : JudgedT cx P (lax_u m)) by (intros k j i _ Lj _; destruct (lax_alpha_empty m k j Lj)).
  split; [right; right; right; split; assumption|]. split; [split; assumption|].
  split.
  { unfold CReq. rewrite lax_fin. cbn [fst].
    assert (W : SOWrite.WSpans 0 (c_sent km5) (SOWrite.ctext km5) [(0, length gu)]) by exact (SOWrite.ws_one _ _ _ SOWrite.gq_octets).
    apply (proj2 (SOWrite.jr1e_iff _ _ _ _ (proj1 (utr_runs _ _ _ _ _ U)) W)).
    unfold SOEvent.R1e. rewrite lax_msgs. split; [constructor; [intros []|constructor]|].
    split; [intros [|i] [|j] L1 L2; cbn in *; lia|]. split; [cbn; lia|]. intros j L. cbn in L. lia. }
  split; [|exact Nr].
  split; [intros k j Lk Lj; destruct (lax_alpha_empty m k j Lj)|].
  split; [intros k j i Lk Lj; destruct (lax_alpha_empty m k j Lj)|].
  split; [intros k j i Lk Lj; destruct (lax_alpha_empty m k j Lj)|].
  split; [intros k j i n Lk Lj; destruct (lax_alpha_empty m k j Lj)|].
  intros k j i Lk Lj; destruct (lax_alpha_empty m k j Lj).
Qed.
