(** * HS633: a heterogeneous pipeline, and what identity rests on

    HS-F267: in HS632 both requests are the same GET and both responses
    are the same 200, so that round could not tell apart two different
    contents being attributed to the wrong exchange - only two equal ones
    being placed at the wrong interval.  This file answers it with a run
    whose two exchanges differ on both sides: the client asks for "/"
    and then for "/b", and the server answers 200 to the first and 404
    to the second.

    The projection is the same as HS632's, so the comparison is exact:
    the rows now carry four different values, and the two ends still
    compute the same table ([mixed_dirq_same], [mixed_dirr_same]).  The
    reference case REF-T3 is what this round guards against - a
    predicate that holds for the wrong reason because every instance of
    it happens to look alike.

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
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSResolve HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress HSLayout HSSeam HSCond HSPre HSSides HSNoViol HSConverge HSXObs HSXViews HSXHead HSXLife HSXNormal HSXFirst HSXPipe HSXTile.
From FvHttp Require RHccI XOne XOneView XOneDec XOneH1B.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Local Notation xrow := (span * option nat * XOneH1B.hv)%type.
Local Notation ok3 := HFDuplexEx.ok3.
Local Notation ok3_r := HFDuplexEx.ok3_r.


(** ** The second exchange's request and response

    A different target, a different status, a different body - and all
    four texts have different lengths, so the intervals cannot be
    confused with one another either. *)

Definition bq : request := mkRequest (B "GET") (B "/b") (1, 1) [(B "Host", B "a")] [] [].
Definition bu : bytes := ser bq.
Definition nf : bytes := lines [B "HTTP/1.1 404 Not Found"; B "Content-Length: 4"; []] ++ B "none".
Definition nf_r : response := mkResponse (1, 1) 404 (B "Not Found") [(B "Content-Length", B "4")] (B "none") [].

Lemma nf_octets : RspOctets rstrict (B "GET") nf nf_r CKeep.
Proof.
  pose proof (resp_exec_sound rstrict false 404 (B "GET") nf nf_r [] CKeep
                ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W).
  rewrite app_nil_r in E. subst u. exact W.
Qed.

Definition mix_k : cconn :=
  mkCconn (ok3 ++ nf) [] EOpen [gq; bq] [] [(0, ok3_r); (1, nf_r)] (gu ++ bu) [] MSend.
Definition mix_s : sconn :=
  mkSconn (gu ++ bu) [] EOpen [Took gq; Took bq] Reading false 2 [[ok3_r]; [nf_r]] (ok3 ++ nf) [] WOpen [].

Definition l_mix : list jev :=
  HSXPipe.jn 12 ++ [JRec 0 0 (length ok3); JRec 1 (length ok3) (length ok3 + length nf)].

Theorem mix_run : STRun cl2 origin2 l_mix (mix_k, mix_s).
Proof.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (V2 : ReqOctets strict bu bq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip bq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (Rq2 : forall z, Req lenient_req (bu ++ z) bq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V2) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (G2 : MayGoOn false bq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq2 []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep) by exact HSXViews.after_ok3_octets.
  assert (U2 : RspOctets rstrict (B "GET") nf nf_r CKeep) by exact nf_octets.
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (Wr2 : Replied (Took bq) [nf_r] nf CKeep)
    by (exists false; apply W_final; [exact U2|reflexivity|discriminate]).
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (Cs2 : forall z, ClientSays RoleUA EOpen (B "GET") (nf ++ z) (CRead nf_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U2 false) z)). }
  assert (C0 : forall a : bytes, Begins [] a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  set (k1 := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend).
  set (k2 := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend).
  set (k3 := mkCconn [] [] EOpen [gq; bq] [gq; bq] [] gu bu MSend).
  set (k4 := mkCconn [] [] EOpen [gq; bq] [gq; bq] [] (gu ++ bu) [] MSend).
  set (s1 := mkSconn (gu ++ bu) (gu ++ bu) EOpen [] Reading false 0 [] [] [] WOpen []).
  set (s2 := mkSconn (gu ++ bu) bu EOpen [Took gq] Reading false 0 [] [] [] WOpen []).
  set (s3 := mkSconn (gu ++ bu) [] EOpen [Took gq; Took bq] Reading false 0 [] [] [] WOpen []).
  set (s4 := mkSconn (gu ++ bu) [] EOpen [Took gq; Took bq] Reading false 1 [[ok3_r]] [] ok3 WOpen []).
  set (s5 := mkSconn (gu ++ bu) [] EOpen [Took gq; Took bq] Reading false 1 [[ok3_r]] ok3 [] WOpen []).
  set (s6 := mkSconn (gu ++ bu) [] EOpen [Took gq; Took bq] Reading false 2 [[ok3_r]; [nf_r]] ok3 nf WOpen []).
  set (k5 := mkCconn (ok3 ++ nf) (ok3 ++ nf) EOpen [gq; bq] [gq; bq] [] (gu ++ bu) [] MSend).
  set (k6 := mkCconn (ok3 ++ nf) nf EOpen [gq; bq] [bq] [(0, ok3_r)] (gu ++ bu) [] MSend).
  assert (T1 : STRun cl2 origin2 (HSXPipe.jn 1) (k1, sfresh)).
  { exact (ST_step cl2 origin2 [] (cfresh, sfresh) (k1, sfresh) (ST_here _ _)
             (J_client cl2 origin2 cfresh k1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin2 (HSXPipe.jn 2) (k2, sfresh)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 1) (k1, sfresh) (k2, sfresh) T1
             (J_client cl2 origin2 k1 k2 sfresh
                (K_write cl2 k1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin2 (HSXPipe.jn 3) (k3, sfresh)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 2) (k2, sfresh) (k3, sfresh) T2
             (J_client cl2 origin2 k2 k3 sfresh
                (K_start cl2 k2 bq bu false eq_refl eq_refl eq_refl V2 ltac:(discriminate) ltac:(discriminate))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin2 (HSXPipe.jn 4) (k4, sfresh)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 3) (k3, sfresh) (k4, sfresh) T3
             (J_client cl2 origin2 k3 k4 sfresh
                (K_write cl2 k3 bu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T5 : STRun cl2 origin2 (HSXPipe.jn 5) (k4, s1)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 4) (k4, sfresh) (k4, s1) T4
             (J_server cl2 origin2 k4 sfresh s1
                (W_arrive origin2 sfresh (gu ++ bu) eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T6 : STRun cl2 origin2 (HSXPipe.jn 6) (k4, s2)).
  { refine (ST_step cl2 origin2 (HSXPipe.jn 5) (k4, s1) (k4, s2) T5
             (J_server cl2 origin2 k4 s1 s2
                (W_take origin2 s1 (Took gq) Reading bu false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ (Rq bu) (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T7 : STRun cl2 origin2 (HSXPipe.jn 7) (k4, s3)).
  { pose proof (Rq2 []) as R0. rewrite app_nil_r in R0.
    refine (ST_step cl2 origin2 (HSXPipe.jn 6) (k4, s2) (k4, s3) T6
             (J_server cl2 origin2 k4 s2 s3
                (W_take origin2 s2 (Took bq) Reading [] false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G2))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G2))|discriminate]. }
  assert (T8 : STRun cl2 origin2 (HSXPipe.jn 8) (k4, s4)).
  { refine (ST_step cl2 origin2 (HSXPipe.jn 7) (k4, s3) (k4, s4) T7
             (J_server cl2 origin2 k4 s3 s4
                (W_answer origin2 s3 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T9 : STRun cl2 origin2 (HSXPipe.jn 9) (k4, s5)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 8) (k4, s4) (k4, s5) T8
             (J_server cl2 origin2 k4 s4 s5
                (W_write origin2 s4 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T10 : STRun cl2 origin2 (HSXPipe.jn 10) (k4, s6)).
  { refine (ST_step cl2 origin2 (HSXPipe.jn 9) (k4, s5) (k4, s6) T9
             (J_server cl2 origin2 k4 s5 s6
                (W_answer origin2 s5 (Took bq) [nf_r] nf CKeep false eq_refl eq_refl eq_refl Wr2
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T11 : STRun cl2 origin2 (HSXPipe.jn 11) (k4, mix_s)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 10) (k4, s6) (k4, mix_s) T10
             (J_server cl2 origin2 k4 s6 mix_s
                (W_write origin2 s6 nf [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T12 : STRun cl2 origin2 (HSXPipe.jn 12) (k5, mix_s)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 11) (k4, mix_s) (k5, mix_s) T11
             (J_client cl2 origin2 k4 k5 mix_s
                (K_arrive cl2 k4 (ok3 ++ nf) eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T13 : STRun cl2 origin2 (HSXPipe.jn 12 ++ [JRec 0 0 (length ok3)]) (k6, mix_s)).
  { exact (ST_step cl2 origin2 (HSXPipe.jn 12) (k5, mix_s) (k6, mix_s) T12
             (J_client cl2 origin2 k5 k6 mix_s
                (K_final cl2 k5 gq [bq] ok3_r nf CKeep (or_introl eq_refl) eq_refl (Cs nf) eq_refl)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  pose proof (Cs2 []) as C1. rewrite app_nil_r in C1.
  exact (ST_step cl2 origin2 (HSXPipe.jn 12 ++ [JRec 0 0 (length ok3)]) (k6, mix_s) (mix_k, mix_s) T13
           (J_client cl2 origin2 k6 mix_k mix_s
              (K_final cl2 k6 bq [] nf_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** ** The observation, read off the two ends separately *)

Definition mq0 : span := (0, length gu).
Definition mq1 : span := (length gu, length gu + length bu).
Definition mp0 : span := (0, length ok3).
Definition mp1 : span := (length ok3, length ok3 + length nf).

Definition mix_qrd (cx : HFTargetUri.inbound) (g : request -> nat) : list xrow :=
  qrows (qspan mix_k) 0 (took_prefix (s_log mix_s)) (fun q => XOneH1B.HQ (qvf cx g q)).

Definition mix_xf (cx : HFTargetUri.inbound) (g : request -> nat) : XOneH1B.hobs :=
  XOneH1B.HObs
    (XOneH1B.BDir (cl_writes cx g mix_k) (mix_qrd cx g) None true true)
    (XOneH1B.BDir (srv_writes_full mix_s [ok3; nf]) (cl_takes_full mix_k l_mix) None true true)
    [] (cl_cq mix_k) (cl_cr mix_k) (srv_sq mix_s) (srv_sr mix_s) XOne.FromHF XOne.FromHF false.

Lemma mix_out : s_out mix_s = concat [ok3; nf].
Proof. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.

Lemma mix_said : s_said mix_s = [[ok3_r]; [nf_r]].
Proof. reflexivity. Qed.

Lemma mix_cmeth : cmeth mix_k 0 = req_method gq /\ cmeth mix_k 1 = req_method bq.
Proof. split; vm_compute; reflexivity. Qed.

(** All four texts have different lengths, so no row's interval is
    another's. *)
Lemma mix_lengths :
  length gu <> length bu /\ length ok3 <> length nf /\ mq0 <> mq1 /\ mp0 <> mp1.
Proof. repeat split; vm_compute; discriminate. Qed.

Lemma mix_dirq_same cx g : mix_qrd cx g = cl_writes cx g mix_k.
Proof. reflexivity. Qed.

Lemma mix_dirr_same : cl_takes_full mix_k l_mix = srv_writes_full mix_s [ok3; nf].
Proof. vm_compute. reflexivity. Qed.

Lemma mix_hq_bw cx g :
  XOneH1B.bw (XOneH1B.hq (mix_xf cx g)) =
    [(mq0, Some 0, XOneH1B.HQ (qvf cx g gq)); (mq1, Some 1, XOneH1B.HQ (qvf cx g bq))].
Proof. cbn [XOneH1B.hq XOneH1B.bw mix_xf]. unfold cl_writes. vm_compute. reflexivity. Qed.

Lemma mix_hr_bw cx g :
  XOneH1B.bw (XOneH1B.hr (mix_xf cx g)) =
    [(mp0, Some 0, rsp_hv_known (req_method gq) ok3_r false);
     (mp1, Some 1, rsp_hv_known (req_method bq) nf_r false)].
Proof. cbn [XOneH1B.hr XOneH1B.bw mix_xf]. vm_compute. reflexivity. Qed.

Lemma mix_tabs :
  cl_cq mix_k = [(0, XOne.Ended); (1, XOne.Ended)] /\ cl_cr mix_k = [(0, XOne.Ended); (1, XOne.Ended)] /\
  srv_sq mix_s = [(0, XOne.Ended); (1, XOne.Ended)] /\ srv_sr mix_s = [(0, XOne.Ended); (1, XOne.Ended)].
Proof. repeat split. Qed.

Lemma mix_keys cx g : XOne.wkeys (XOne.rqs (XOneH1B.xone (mix_xf cx g))) = [0; 1].
Proof. cbn [XOneH1B.xone XOne.rqs]. vm_compute. reflexivity. Qed.

Lemma mix_keys_r cx g : XOne.wkeys (XOne.rsp (XOneH1B.xone (mix_xf cx g))) = [0; 1].
Proof. cbn [XOneH1B.xone XOne.rsp]. vm_compute. reflexivity. Qed.

Lemma mix_dirq_normal cx g : HSXNormal.NormalDir (XOneH1B.hq (mix_xf cx g)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [XOneH1B.hq mix_xf XOneH1B.br XOneH1B.bw]; exact (mix_dirq_same cx g)|].
  rewrite (mix_hq_bw cx g). cbn [map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros [E|[]]; vm_compute in E; discriminate E|].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Lemma mix_dirr_normal cx g : HSXNormal.NormalDir (XOneH1B.hr (mix_xf cx g)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [XOneH1B.hr mix_xf XOneH1B.br XOneH1B.bw]; exact mix_dirr_same|].
  rewrite (mix_hr_bw cx g). cbn [map XOneH1B.bsp fst snd].
  apply NoDup_cons; [intros [E|[]]; vm_compute in E; discriminate E|].
  apply NoDup_cons; [intros []|apply NoDup_nil].
Qed.

Local Ltac seqgo :=
  match goal with
  | |- XOneH1B.Seq ?l => let v := eval vm_compute in l in change (XOneH1B.Seq v)
  | |- RHccI.Seq ?l => let v := eval vm_compute in l in change (RHccI.Seq v)
  end; apply HSAfter.seq_two; vm_compute; lia.

Theorem mix_xf_wf cx g : XOneH1B.HWF (mix_xf cx g).
Proof.
  split; [|split].
  - apply (xobs_wf_crit _ 2 2); vm_compute; reflexivity.
  - split; [|split].
    + seqgo.
    + seqgo.
    + intros p E. vm_compute in E. discriminate E.
  - split; [|split].
    + seqgo.
    + seqgo.
    + intros p E. vm_compute in E. discriminate E.
Qed.

(** ** HS633: the heterogeneous run's records satisfy [NormalObs]

    Two premises now, one for each target.  Everything else is read off
    [mix_k] and [mix_s]. *)
Theorem mix_xf_normal cx g :
  HSOne.TargetDet cx gq -> HSOne.TargetDet cx bq -> HSXNormal.NormalObs (mix_xf cx g).
Proof.
  intros TD TD2.
  assert (Qf : XOneH1B.hfull (XOneH1B.HQ (qvf cx g gq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD. }
  assert (Qf2 : XOneH1B.hfull (XOneH1B.HQ (qvf cx g bq))).
  { apply hq_full. unfold qvf. apply HSQview.qv_full. exact TD2. }
  assert (Rf : XOneH1B.hfull (rsp_hv_known (req_method gq) ok3_r false)).
  { apply rsp_hv_known_full. vm_compute. discriminate. }
  assert (Rf2 : XOneH1B.hfull (rsp_hv_known (req_method bq) nf_r false)).
  { apply rsp_hv_known_full. vm_compute. discriminate. }
  destruct mix_tabs as (Tcq & Tcr & Tsq & Tsr).
  unfold HSXNormal.NormalObs. cbv zeta. rewrite (mix_keys cx g).
  split; [exact (mix_dirq_normal cx g)|].
  split; [exact (mix_dirr_normal cx g)|].
  split; [reflexivity|]. split; [discriminate|]. split; [discriminate|].
  split; [rewrite (mix_keys_r cx g); intros k Ik; exact Ik|].
  split.
  { intros j1 j2 x1 x2 k E1 E2 K1 K2. rewrite (mix_hr_bw cx g) in E1, E2.
    destruct j1 as [|[|j1]]; [| |cbn [nth_error] in E1; destruct j1; discriminate E1].
    - destruct j2 as [|[|j2]]; [reflexivity| |cbn [nth_error] in E2; destruct j2; discriminate E2].
      cbn [nth_error] in E1, E2. injection E1 as <-. injection E2 as <-.
      cbn [XOneH1B.bkey fst snd] in K1, K2. rewrite <- K1 in K2. discriminate K2.
    - destruct j2 as [|[|j2]]; [|reflexivity|cbn [nth_error] in E2; destruct j2; discriminate E2].
      cbn [nth_error] in E1, E2. injection E1 as <-. injection E2 as <-.
      cbn [XOneH1B.bkey fst snd] in K1, K2. rewrite <- K1 in K2. discriminate K2. }
  cbn [XOneH1B.hcq XOneH1B.hcr XOneH1B.hsq XOneH1B.hsr mix_xf].
  rewrite Tcq, Tcr, Tsq, Tsr.
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros p [<-|[<-|[]]]; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split; [intros k [<-|[<-|[]]]; exists XOne.Ended; reflexivity|].
  split.
  { intros k s E. destruct k as [|[|k]]; [left; reflexivity|right; left; reflexivity|].
    cbn [XOne.lookup] in E. destruct k; discriminate E. }
  split.
  { intros k [<-|[<-|[]]]; rewrite (mix_hr_bw cx g).
    - exists (mp0, Some 0, rsp_hv_known (req_method gq) ok3_r false).
      split; [left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity].
    - exists (mp1, Some 1, rsp_hv_known (req_method bq) nf_r false).
      split; [right; left; reflexivity|]. split; [reflexivity|vm_compute; reflexivity]. }
  split; [rewrite (mix_hq_bw cx g); intros x [<-|[<-|[]]]; first [exact Qf|exact Qf2]|].
  split; [rewrite (mix_hr_bw cx g); intros x [<-|[<-|[]]]; first [exact Rf|exact Rf2]|].
  rewrite (mix_hr_bw cx g). intros x [<-|[<-|[]]]; apply rsp_hv_known_meth.
Qed.

Theorem mix_xf_safe cx g :
  HSOne.TargetDet cx gq -> HSOne.TargetDet cx bq -> XOneH1B.HSafe (mix_xf cx g).
Proof.
  intros TD TD2.
  exact (HSXNormal.normal_safe _ (mix_xf_wf cx g) (mix_xf_normal cx g TD TD2)).
Qed.

Theorem mix_xf_not_viol cx g :
  HSOne.TargetDet cx gq -> HSOne.TargetDet cx bq -> ~ XOneH1B.HViol (mix_xf cx g).
Proof.
  intros TD TD2. exact (HSXNormal.normal_not_viol _ (mix_xf_normal cx g TD TD2)).
Qed.

(** ** The attribution, with the contents distinguishable

    What HS-F267 asked for: the two responses differ in status and in
    body, the two requests differ in target, and the rows still match
    one for one.  [mix_rows] states the correspondence as a table. *)
Theorem mix_rows cx g :
  nth_error (XOneH1B.bw (XOneH1B.hr (mix_xf cx g))) 0
    = Some (mp0, Some 0, rsp_hv_known (req_method gq) ok3_r false) /\
  nth_error (XOneH1B.bw (XOneH1B.hr (mix_xf cx g))) 1
    = Some (mp1, Some 1, rsp_hv_known (req_method bq) nf_r false) /\
  nth_error (XOneH1B.br (XOneH1B.hr (mix_xf cx g))) 0
    = Some (mp0, Some 0, rsp_hv_known (req_method gq) ok3_r false) /\
  nth_error (XOneH1B.br (XOneH1B.hr (mix_xf cx g))) 1
    = Some (mp1, Some 1, rsp_hv_known (req_method bq) nf_r false) /\
  rsp_status ok3_r <> rsp_status nf_r /\ rsp_body ok3_r <> rsp_body nf_r /\
  req_target gq <> req_target bq.
Proof.
  split; [rewrite (mix_hr_bw cx g); reflexivity|].
  split; [rewrite (mix_hr_bw cx g); reflexivity|].
  split; [cbn [XOneH1B.hr mix_xf XOneH1B.br]; rewrite mix_dirr_same; vm_compute; reflexivity|].
  split; [cbn [XOneH1B.hr mix_xf XOneH1B.br]; rewrite mix_dirr_same; vm_compute; reflexivity|].
  split; [vm_compute; discriminate|].
  split; [vm_compute; discriminate|vm_compute; discriminate].
Qed.

(** The run's own facts, as in HS631 and HS632. *)
Theorem mix_jrun : JRun cl2 origin2 jfresh (mix_k, mix_s).
Proof. exact (steady_run _ _ _ (strun_steady _ _ _ _ mix_run)). Qed.

Theorem mix_srv_reads cx g :
  SrvReadRows origin2 mix_s (fun q => XOneH1B.HQ (qvf cx g q)) (mix_qrd cx g).
Proof. exact (srv_reads_of_run cx g cl2 origin2 mix_k mix_s mix_jrun). Qed.

Theorem mix_buffers :
  c_in mix_k = [] /\ c_left mix_k = [] /\ s_in mix_s = [] /\ s_left mix_s = [] /\
  s_done mix_s = length (s_said mix_s) /\ c_all mix_k = s_out mix_s /\ s_all mix_s = c_out mix_k /\
  c_wait mix_k = [] /\ length (c_got mix_k) = length (c_sent mix_k).
Proof. repeat split. Qed.

(** The client's reads tile what it consumed here too (HS634), so the
    second response's octets begin exactly where the first's end. *)
Theorem mix_tiles : Tiles 0 (recs l_mix) /\ rend 0 (recs l_mix) = cpos mix_k.
Proof.
  apply (recs_tiles cl2 origin2 _ mix_k mix_s); [exact mix_run|vm_compute; reflexivity].
Qed.
