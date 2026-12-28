(** * HS516: a connection-level 408 after a completed exchange

    Every run HS-V has judged so far carries at most one request: the
    idle 408 of HS478, the gap run of HS500 and the crossing run of HS274
    all have [c_sent] of length one.  The shape HS506-HS520 asks about is
    the general one - a connection-level 408 after a finite prefix of
    normal exchanges - and [RResolve.Resolves0], the 408 exception of
    HCC v1, was written for exactly that: its conditions (F172) ask that
    every earlier request be answered and its responses all taken.  Until
    now those conditions have only ever been met vacuously, at [i = 0].

    This file builds the first run that meets them with something to
    check: one GET answered with a 200, then a second request the server
    never reads, and the connection's own 408 filed by the client at
    index one.  [after_run] is the run, as a [SORead.STRun] so that its
    records come from its own labels (F219), and [after_resolves] is the
    exception's own condition on that run's projection, with [i = 1]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The states *)

Definition ak1 : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Definition ak2 : cconn := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend.
Definition ak3 : cconn := mkCconn ok3 ok3 EOpen [gq] [gq] [] gu [] MSend.
Definition ak4 : cconn := mkCconn ok3 [] EOpen [gq] [] [(0, ok3_r)] gu [] MSend.
Definition ak5 : cconn := mkCconn ok3 [] EOpen [gq; gq] [gq] [(0, ok3_r)] gu gu MSend.
Definition ak6 : cconn := mkCconn ok3 [] EOpen [gq; gq] [gq] [(0, ok3_r)] (gu ++ gu) [] MSend.
Definition ak7 : cconn :=
  mkCconn (ok3 ++ HFMultiEx.t408) HFMultiEx.t408 EOpen [gq; gq] [gq] [(0, ok3_r)] (gu ++ gu) [] MSend.
Definition ak8 : cconn :=
  mkCconn (ok3 ++ HFMultiEx.t408) [] EOpen [gq; gq] [] [(0, ok3_r); (1, HFMultiEx.r408)] (gu ++ gu) [] MClosed.

Definition as1 : sconn := mkSconn gu gu EOpen [] Reading false 0 [] [] [] WOpen [].
Definition as2 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 0 [] [] [] WOpen [].
Definition as3 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 1 [[ok3_r]] [] ok3 WOpen [].
Definition as4 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 1 [[ok3_r]] ok3 [] WOpen [].
Definition as5 (m : bytes) : sconn :=
  mkSconn gu [] EOpen [Took gq; Idled m] Halted true 1 [[ok3_r]] ok3 [] WOpen [].
Definition as6 (m : bytes) : sconn :=
  mkSconn gu [] EOpen [Took gq; Idled m] Halted true 2 [[ok3_r]; [HFMultiEx.r408]] ok3 HFMultiEx.t408 WLast [].
Definition as7 (m : bytes) : sconn :=
  mkSconn gu [] EOpen [Took gq; Idled m] Halted true 2 [[ok3_r]; [HFMultiEx.r408]] (ok3 ++ HFMultiEx.t408) [] WLast [].

Definition l_after : list jev :=
  [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length ok3);
   JNone; JNone; JNone; JNone; JNone; JNone;
   JRec 1 (length ok3) (length ok3 + length HFMultiEx.t408)].

(** ** The run *)

(** With nothing received, the marker the idle clause carries can be
    taken to be the empty method ([HFDuplex.AnswersFor] of no bytes),
    so the run is a concrete one rather than an existential over the
    marker (HS-F260). *)
Lemma answers_nil : AnswersFor [] [].
Proof.
  split.
  - intros m' t' v' x1 R.
    destruct (head_pre_complete _ _ _ _ R (S (length ([] : bytes))) ltac:(cbn; lia)) as (f & E & _).
    vm_compute in E. discriminate E.
  - intros _. left. split; discriminate.
Qed.

Theorem after_run : STRun cl2 origin_idle l_after (ak8, as7 []).
Proof.
  pose proof answers_nil as Am. pose ([] : bytes) as m.
  assert (V : ReqOctets strict gu gq false)
    by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : forall z, Req lenient_req (gu ++ z) gq z false)
    by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ V) z)).
  assert (G : MayGoOn false gq false) by (split; [reflexivity|exact (kept_req _ _ _ (Rq []))]).
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr : Replied (Took gq) [ok3_r] ok3 CKeep)
    by (exists false; apply W_final; [exact U|reflexivity|discriminate]).
  assert (U8 : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose).
  { pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. }
  assert (Wr8 : Replied (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose).
  { exists HFMultiEx.r408, false. split; [reflexivity|]. split; [reflexivity|].
    apply bare_refusal. cbn [In]. tauto. }
  assert (Cs : forall z, ClientSays RoleUA EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep)).
  { intros z. apply CS_read.
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U false) z)). }
  assert (Cs8 : ClientSays RoleUA EOpen (B "GET") HFMultiEx.t408 (CRead HFMultiEx.r408 [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r HFMultiEx.t408).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (U8 false) [])). }
  assert (C0 : forall a, Begins ([] : bytes) a) by (intros a; exists a; reflexivity).
  assert (Cr : forall a : bytes, Begins a a) by (intros a; exists []; symmetry; apply app_nil_r).
  assert (Cg : Begins gu (gu ++ gu)) by (exists gu; reflexivity).
  (* the first exchange *)
  assert (T1 : STRun cl2 origin_idle [JNone] (ak1, sfresh)).
  { exact (ST_step cl2 origin_idle [] (cfresh, sfresh) (ak1, sfresh) (ST_here _ _)
             (J_client cl2 origin_idle cfresh ak1 sfresh
                (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T2 : STRun cl2 origin_idle [JNone; JNone] (ak2, sfresh)).
  { exact (ST_step cl2 origin_idle [JNone] (ak1, sfresh) (ak2, sfresh) T1
             (J_client cl2 origin_idle ak1 ak2 sfresh
                (K_write cl2 ak1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (C0 _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T3 : STRun cl2 origin_idle [JNone; JNone; JNone] (ak2, as1)).
  { exact (ST_step cl2 origin_idle [JNone; JNone] (ak2, sfresh) (ak2, as1) T2
             (J_server cl2 origin_idle ak2 sfresh as1
                (W_arrive origin_idle sfresh gu eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T4 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone] (ak2, as2)).
  { pose proof (Rq []) as R0. rewrite app_nil_r in R0.
    refine (ST_step cl2 origin_idle [JNone; JNone; JNone] (ak2, as1) (ak2, as2) T3
             (J_server cl2 origin_idle ak2 as1 as2
                (W_take origin_idle as1 (Took gq) Reading [] false eq_refl
                   (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))) _)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    apply E_took; [intros N; destruct (N (proj2 G))|discriminate]. }
  assert (T5 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3)).
  { refine (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone] (ak2, as2) (ak2, as3) T4
             (J_server cl2 origin_idle ak2 as2 as3
                (W_answer origin_idle as2 (Took gq) [ok3_r] ok3 CKeep false eq_refl eq_refl eq_refl Wr
                   ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ E. discriminate E. }
  assert (T6 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone] (ak2, as3) (ak2, as4) T5
             (J_server cl2 origin_idle ak2 as3 as4
                (W_write origin_idle as3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T7 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4)).
  { exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone] (ak2, as4) (ak3, as4) T6
             (J_client cl2 origin_idle ak2 ak3 as4
                (K_arrive cl2 ak2 ok3 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T8 : STRun cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone; JRec 0 0 (length ok3)] (ak4, as4)).
  { pose proof (Cs []) as C1. rewrite app_nil_r in C1.
    exact (ST_step cl2 origin_idle [JNone; JNone; JNone; JNone; JNone; JNone; JNone] (ak3, as4) (ak4, as4) T7
             (J_client cl2 origin_idle ak3 ak4 as4
                (K_final cl2 ak3 gq [] ok3_r [] CKeep (or_introl eq_refl) eq_refl C1 eq_refl)
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  (* the second request, which the server never reads *)
  assert (T9 : STRun cl2 origin_idle (firstn 8 l_after ++ [JNone]) (ak5, as4)).
  { exact (ST_step cl2 origin_idle (firstn 8 l_after) (ak4, as4) (ak5, as4) T8
             (J_client cl2 origin_idle ak4 ak5 as4
                (K_start cl2 ak4 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T10 : STRun cl2 origin_idle (firstn 9 l_after ++ [JNone]) (ak6, as4)).
  { exact (ST_step cl2 origin_idle (firstn 9 l_after) (ak5, as4) (ak6, as4) T9
             (J_client cl2 origin_idle ak5 ak6 as4
                (K_write cl2 ak5 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _)))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  (* the connection's own 408 *)
  assert (T11 : STRun cl2 origin_idle (firstn 10 l_after ++ [JNone]) (ak6, as5 m)).
  { exact (ST_step cl2 origin_idle (firstn 10 l_after) (ak6, as4) (ak6, as5 m) T10
             (J_server cl2 origin_idle ak6 as4 (as5 m)
                (W_take origin_idle as4 (Idled m) Halted [] true eq_refl (R1_idle _ _ _ [] m eq_refl)
                   (E_idle origin_idle EOpen [] m eq_refl I Am))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T12 : STRun cl2 origin_idle (firstn 11 l_after ++ [JNone]) (ak6, as6 m)).
  { refine (ST_step cl2 origin_idle (firstn 11 l_after) (ak6, as5 m) (ak6, as6 m) T11
             (J_server cl2 origin_idle ak6 (as5 m) (as6 m)
                (W_answer origin_idle (as5 m) (Idled m) [HFMultiEx.r408] HFMultiEx.t408 CClose true eq_refl eq_refl eq_refl Wr8
                   ltac:(discriminate) ltac:(auto) ltac:(auto) _ ltac:(discriminate)
                   (fun X => ltac:(discriminate X)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
    intros _ _. vm_compute. reflexivity. }
  assert (T13 : STRun cl2 origin_idle (firstn 12 l_after ++ [JNone]) (ak6, as7 m)).
  { exact (ST_step cl2 origin_idle (firstn 12 l_after) (ak6, as6 m) (ak6, as7 m) T12
             (J_server cl2 origin_idle ak6 (as6 m) (as7 m)
                (W_write origin_idle (as6 m) HFMultiEx.t408 [] (eq_sym (app_nil_r _)) (or_intror (or_introl eq_refl)))
                Cg (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  assert (T14 : STRun cl2 origin_idle (firstn 13 l_after ++ [JNone]) (ak7, as7 m)).
  { exact (ST_step cl2 origin_idle (firstn 13 l_after) (ak6, as7 m) (ak7, as7 m) T13
             (J_client cl2 origin_idle ak6 ak7 (as7 m)
                (K_arrive cl2 ak6 HFMultiEx.t408 eq_refl ltac:(discriminate))
                (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)). }
  exact (ST_step cl2 origin_idle (firstn 14 l_after) (ak7, as7 m) (ak8, as7 m) T14
           (J_client cl2 origin_idle ak7 ak8 (as7 m)
              (K_final cl2 ak7 gq [] HFMultiEx.r408 [] CClose (or_introl eq_refl) eq_refl Cs8 eq_refl)
              (Cr _) (fin_same _ _ _ _)) ltac:(vm_compute; lia)).
Qed.

(** ** The observation of that run

    Two requests written, the first read, two responses: the 200 the
    server wrote for request 0, and the 408 it wrote for no request at
    all.  The client filed both, the second under index 1. *)

Definition sq0 : nat * nat := (0, length gu).
Definition sq1 : nat * nat := (length gu, length gu + length gu).
Definition sp200 : nat * nat := (0, length ok3).
Definition sp408 : nat * nat := (length ok3, length ok3 + length HFMultiEx.t408).

Definition oafter (v : qview) : @RHccI.iobs qview :=
  RHccI.IObs (Some [(sq0, v); (sq1, v)]) [(sq0, v)] None
             [(sp200, Some 0); (sp408, None)] [(0, sp200); (1, sp408)].

Lemma after_iw : iw_of ak8 = [(sq0, gq); (sq1, gq)].
Proof. vm_compute. reflexivity. Qed.

Lemma after_ir m : ir_of ak8 (as7 m) = [(sq0, gq)].
Proof. vm_compute. reflexivity. Qed.

Lemma after_ic : ic_ev l_after = [(0, sp200); (1, sp408)].
Proof. vm_compute. reflexivity. Qed.

Lemma sp_neq : sp200 <> sp408.
Proof. vm_compute. discriminate. Qed.

Lemma sq_neq : sq0 <> sq1.
Proof. vm_compute. discriminate. Qed.

Lemma seq_two (a b : nat * nat) : fst a < snd a -> fst b < snd b -> snd a <= fst b ->
  RHccI.Seq [a; b].
Proof.
  intros La Lb Lab. split.
  - intros i j L1 L2. cbn [length] in L2.
    destruct i as [|[|i]], j as [|[|j]]; cbn [nth]; try lia.
  - intros [|[|j]] Lj; cbn [length] in Lj; cbn [nth]; [exact La|exact Lb|lia].
Qed.

Lemma after_obswf v : RHccI.XObsWF (oafter v) [].
Proof.
  split; [|constructor].
  unfold RHccI.ObsWF, oafter; cbn [RHccI.iw RHccI.ir RHccI.ig RHccI.ic].
  split; [intros w E; injection E as <-; cbn [map fst];
          apply seq_two; vm_compute; lia|].
  split; [cbn [map fst]; apply seq_one; vm_compute; lia|].
  split; [cbn [map fst]; apply seq_two; vm_compute; lia
         |cbn [map snd]; apply seq_two; vm_compute; lia].
Qed.

(** ** HS521: the 408 exception's own condition, met with something to check

    [RResolve.Resolves0] at [i = 1]: the client's last record resolves
    request 1 by a response the server generated for no request, request
    0 is answered, and every response the server wrote for it the client
    took. *)
Theorem after_resolves v : Resolves0 (oafter v) true [(0, sp200)] 1 sp408.
Proof.
  unfold Resolves0, oafter; cbn [RHccI.iw RHccI.ir RHccI.ip RHccI.ig RHccI.ic].
  split; [reflexivity|]. split; [exists [(sp200, Some 0)]; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros w E; injection E as <-; cbn [length]; lia|].
  split; [reflexivity|].
  intros j L. assert (j = 0) as -> by lia. cbn [RHccI.inst_at RHccI.recs_at map filter Nat.eqb snd fst].
  split; [discriminate|reflexivity].
Qed.

(** Once that record is taken away the candidate holds, with a history
    that has something in it: one request answered by one response, and a
    second request with no response at all. *)
Theorem after_strip v : RHccI.HCCIx qok (strip (oafter v) [(0, sp200)]) [].
Proof.
  apply RHccI.hccix_nil. exists [(sq0, v, [sp200]); (sq1, v, [])].
  split; [cbn [map RHccI.isp fst snd]; apply seq_two; vm_compute; lia|].
  split.
  - split; [intros w E; cbn [strip oafter RHccI.iw] in E; injection E as <-;
            split; reflexivity|].
    split.
    + intros [|i] Ne; cbn [strip RHccI.ic RHccI.recs_at map filter fst snd Nat.eqb] in Ne |- *;
        [|destruct (Ne eq_refl)].
      split; [cbn [length]; lia|unfold RHccI.Prefix; reflexivity].
    + intros i k s I0 Lk. destruct I0 as [E|[]]. injection E as <- _. lia.
  - split; [intros [|j] sp v0 N; cbn in N;
            [injection N as <- <-; exists v, [sp200]; split; [reflexivity|apply qok_refl]
            |destruct j; cbn in N; discriminate N]|].
    split; [intros sp E; discriminate E|].
    intros [|[|j]]; [reflexivity|reflexivity|destruct j; reflexivity].
Qed.

Theorem after_hccixr v : HCCIxR qok (oafter v) [] true [(sp200, 200); (sp408, 408)].
Proof.
  right. exists [(0, sp200)], 1, sp408.
  split; [exact (after_resolves v)|]. split; [exact (after_strip v)|].
  split.
  - intros st I0. cbn [In] in I0. destruct I0 as [E|[E|[]]]; vm_compute in E; congruence.
  - intros j s st L El I0. assert (j = 0) as -> by lia.
    cbn [RHccI.recs_at map filter fst snd Nat.eqb lastr rev app] in El.
    injection El as <-. cbn [In] in I0. destruct I0 as [E|[E|[]]]; vm_compute in E.
    + assert (st = 200) by congruence. lia.
    + exfalso. congruence.
Qed.

(** ** HS522: HCC v1's verdict on that observation

    The statuses and the two components' views of the two responses: the
    server knows the method of the 200 (it read the request), and knows
    no method for the 408 (it read none); the client knows the method of
    both, because it wrote both requests. *)

Definition sts_after : list ((nat * nat) * nat) := [(sp200, 200); (sp408, 408)].
Definition wv_after : list ((nat * nat) * rview) :=
  [(sp200, rv_of (req_method gq) true false ok3_r); (sp408, rv_conn true true HFMultiEx.r408)].
Definition rv_after : list ((nat * nat) * rview) :=
  [(sp200, rv_of (req_method gq) true false ok3_r);
   (sp408, rv_of (req_method gq) true true HFMultiEx.r408)].

Lemma neq_200_408 {A} (a b : A) : (sp200, a) = (sp408, b) -> False.
Proof. intros E. exact (sp_neq (f_equal fst E)). Qed.

Lemma neq_408_200 {A} (a b : A) : (sp408, a) = (sp200, b) -> False.
Proof. intros E. exact (sp_neq (eq_sym (f_equal fst E))). Qed.

Lemma fun_two {A} (a b : A) s (x y : A) :
  In (s, x) [(sp200, a); (sp408, b)] -> In (s, y) [(sp200, a); (sp408, b)] -> x = y.
Proof.
  intros I1 I2. cbn [In] in I1, I2.
  destruct I1 as [E1|[E1|[]]], I2 as [E2|[E2|[]]].
  - exact (eq_trans (eq_sym (f_equal snd E1)) (f_equal snd E2)).
  - destruct (sp_neq (eq_trans (f_equal fst E1) (eq_sym (f_equal fst E2)))).
  - destruct (sp_neq (eq_trans (f_equal fst E2) (eq_sym (f_equal fst E1)))).
  - exact (eq_trans (eq_sym (f_equal snd E1)) (f_equal snd E2)).
Qed.

Lemma ok3_r_bnd : bnd_of (req_method gq) ok3_r = Some (Len (length (rsp_body ok3_r))).
Proof. vm_compute. reflexivity. Qed.

Lemma ok3_r_status : rsp_status ok3_r = 200.
Proof. vm_compute. reflexivity. Qed.

Lemma r408_status : rsp_status HFMultiEx.r408 = 408.
Proof. vm_compute. reflexivity. Qed.

Lemma after_wf g :
  HCCv1.WF (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  apply (proj2 (one_wf _ _ _ _ _ _)).
  split; [exact (after_obswf _)|].
  split; [intros x s1 s2 I1 I2; exact (fun_two 200 408 x s1 s2 I1 I2)|].
  split.
  - (* ConnWF *)
    split; [intros s a b I1 I2; exact (fun_two _ _ s a b I1 I2)|].
    split; [intros s a b I1 I2; exact (fun_two _ _ s a b I1 I2)|].
    split.
    { intros s r I0. cbn [In] in I0. destruct I0 as [E|[E|[]]];
        pose proof (f_equal fst E) as Es; cbn [fst] in Es; subst s;
        [exists (Some 0); left; reflexivity|exists None; right; left; reflexivity]. }
    split.
    { intros s r I0. cbn [In] in I0. destruct I0 as [E|[E|[]]];
        pose proof (f_equal fst E) as Es; cbn [fst] in Es; subst s;
        [exists 0; left; reflexivity|exists 1; right; left; reflexivity]. }
    split.
    + (* the server's view of a response it wrote for a request it read *)
      intros s j r sp v I0 N I1. cbn [oafter RHccI.ig In] in I0.
      destruct I0 as [E|[E|[]]]; [|discriminate (f_equal snd E)].
      pose proof (f_equal snd E) as Ej. cbn [snd] in Ej. injection Ej as <-.
      pose proof (f_equal fst E) as Es. cbn [fst] in Es. subst s.
      cbn [oafter RHccI.ir nth_error] in N. injection N as _ <-.
      cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
        [|destruct (sp_neq (eq_sym (f_equal fst E1)))].
      pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rmeth].
      unfold qvf. rewrite (proj1 (qv_faithful cxh (g gq) gq)).
      cbn [rv_of rmeth]. intros a b Ea Eb. injection Ea as <-. injection Eb as <-. reflexivity.
    + (* the client's view of a response it filed under a request it wrote *)
      intros i s r w sp v I0 Ew N I1.
      cbn [oafter RHccI.iw] in Ew. injection Ew as <-.
      cbn [oafter RHccI.ic In] in I0. destruct I0 as [E|[E|[]]].
      * injection E as <- <-. cbn [nth_error] in N. injection N as _ <-.
        cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [|destruct (sp_neq (eq_sym (f_equal fst E1)))].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rmeth].
        unfold qvf. rewrite (proj1 (qv_faithful cxh (g gq) gq)).
        cbn [rv_of rmeth]. intros a b Ea Eb. injection Ea as <-. injection Eb as <-. reflexivity.
      * injection E as <- <-. cbn [nth_error] in N. injection N as _ <-.
        cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [destruct (sp_neq (f_equal fst E1))|].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rmeth].
        unfold qvf. rewrite (proj1 (qv_faithful cxh (g gq) gq)).
        cbn [rv_of rmeth]. intros a b Ea Eb. injection Ea as <-. injection Eb as <-. reflexivity.
  - split.
    + (* EndWF: the end decision falls on the 408 and on nothing else *)
      intros s a r b I0 I1 Ec. cbn [oafter RHccI.ig In] in I0.
      destruct I0 as [E|[E|[]]]; pose proof (f_equal fst E) as Es; cbn [fst] in Es; subst s.
      * cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [|destruct (sp_neq (eq_sym (f_equal fst E1)))].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r.
        cbn [rv_of rclose] in Ec.
        rewrite Bool.andb_false_r in Ec. injection Ec as <-.
        split; [discriminate|intros (_ & El); cbn [RResp5.last_resp oafter RHccI.ig rev app] in El;
                injection El as El; discriminate El].
      * cbn [In] in I1. destruct I1 as [E1|[E1|[]]];
          [destruct (sp_neq (f_equal fst E1))|].
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r.
        cbn [rv_conn rclose] in Ec.
        injection Ec as <-. split; [intros _; split; [reflexivity|reflexivity]|intros _; reflexivity].
    + split; [intros sp E; discriminate E|].
      (* StatOne *)
      intros s st r I0 I1. cbn [In] in I0, I1.
      destruct I0 as [E|[E|[]]], I1 as [E1|[E1|[]]].
      * pose proof (f_equal snd E) as Est. cbn [snd] in Est. subst st.
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rs].
        intros st' E'. injection E' as <-. exact ok3_r_status.
      * destruct (sp_neq (eq_trans (f_equal fst E) (eq_sym (f_equal fst E1)))).
      * destruct (sp_neq (eq_trans (f_equal fst E1) (eq_sym (f_equal fst E)))).
      * pose proof (f_equal snd E) as Est. cbn [snd] in Est. subst st.
        pose proof (f_equal snd E1) as Er. cbn [snd] in Er. subst r. cbn [rv_of rs].
        intros st' E'. injection E' as <-. exact r408_status.
Qed.

Lemma after_complete g :
  HCCv1.Complete (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  apply (proj2 (one_complete _ _ _ _ _ _)).
  split; [exists [(sq0, qvf cxh g gq); (sq1, qvf cxh g gq)]; reflexivity|].
  split.
  - (* every request view is determined *)
    split.
    + intros x I0. unfold RHop3.wof, oafter in I0; cbn [RHccI.iw] in I0.
      destruct I0 as [E|[E|[]]]; subst x; cbn [snd]; apply qv_full; exact gq_target_ident.
    + intros x I0. cbn [oafter RHccI.ir In] in I0.
      destruct I0 as [E|[]]; subst x; cbn [snd]; apply qv_full; exact gq_target_ident.
  - split.
    { intros s I0. cbn [oafter RHccI.ig In] in I0.
      destruct I0 as [E|[E|[]]]; [discriminate (f_equal snd E)|].
      pose proof (f_equal fst E) as Es. cbn [fst] in Es. subst s.
      exists 408. right. left. reflexivity. }
    split.
    { (* the exception's earlier statuses are known: request 0's 200 *)
      intros c' i s R j L.
      destruct R as (_ & _ & Ec & Ei & _).
      cbn [oafter RHccI.ir length] in Ei. subst i.
      assert (Ec' : c' ++ [(1, s)] = [(0, sp200)] ++ [(1, sp408)])
        by (rewrite <- Ec; reflexivity).
      apply app_inj_tail in Ec' as (-> & _).
      assert (j = 0) as -> by lia.
      exists sp200, 200. split; [reflexivity|left; reflexivity]. }
    split.
    + (* ConnFull *)
      split.
      { intros s j I0. cbn [oafter RHccI.ig In] in I0.
        destruct I0 as [E|[E|[]]]; [|discriminate (f_equal snd E)].
        pose proof (f_equal fst E) as Es. cbn [fst] in Es. subst s.
        exists (rv_of (req_method gq) true false ok3_r). split; [left; reflexivity|].
        apply rv_full. rewrite ok3_r_bnd. discriminate. }
      split.
      { intros s I0. cbn [oafter RHccI.ig In] in I0.
        destruct I0 as [E|[E|[]]]; [discriminate (f_equal snd E)|].
        pose proof (f_equal fst E) as Es. cbn [fst] in Es. subst s.
        exists (rv_conn true true HFMultiEx.r408). right. left. reflexivity. }
      intros i s I0. cbn [oafter RHccI.ic In] in I0.
      destruct I0 as [E|[E|[]]]; injection E as <- <-.
      * exists (rv_of (req_method gq) true false ok3_r). split; [left; reflexivity|].
        apply rv_full. rewrite ok3_r_bnd. discriminate.
      * exists (rv_of (req_method gq) true true HFMultiEx.r408).
        split; [right; left; reflexivity|].
        apply rv_full. rewrite r408_bnd. discriminate.
    + (* the connection-level response's writer view is full but for the method *)
      intros s I0. cbn [oafter RHccI.ig In] in I0.
      destruct I0 as [E|[E|[]]]; [discriminate (f_equal snd E)|].
      pose proof (f_equal fst E) as Es. cbn [fst] in Es. subst s.
      exists (rv_conn true true HFMultiEx.r408).
      split; [right; left; reflexivity|exact (rv_conn_lfull true true HFMultiEx.r408)].
Qed.

Lemma after_cons g :
  HCCv1.Consistent (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  assert (Ni : interim (rsp_status HFMultiEx.r408) = false)
    by (rewrite r408_status; vm_compute; reflexivity).
  apply (proj2 (one_cons _ _ _ _ _ _)).
  split; [exact (after_hccixr _)|].
  intros s a b I1 I2. cbn [In] in I1, I2.
  destruct I1 as [E1|[E1|[]]], I2 as [E2|[E2|[]]].
  - pose proof (f_equal snd E1) as Ea. cbn [snd] in Ea. subst a.
    pose proof (f_equal snd E2) as Eb. cbn [snd] in Eb. subst b.
    apply rokc_refl.
  - destruct (sp_neq (eq_trans (f_equal fst E1) (eq_sym (f_equal fst E2)))).
  - destruct (sp_neq (eq_trans (f_equal fst E2) (eq_sym (f_equal fst E1)))).
  - pose proof (f_equal snd E1) as Ea. cbn [snd] in Ea. subst a.
    pose proof (f_equal snd E2) as Eb. cbn [snd] in Eb. subst b.
    unfold rokc. cbn [rv_conn rv_of rs rmeth rrole rbnd rclose]. rewrite Ni, r408_bnd.
    split; [intros x y E E'; injection E as <-; injection E' as <-; reflexivity|].
    split; [intros x y E E'; discriminate E|].
    split; [intros x y E E'; injection E as <-; injection E' as <-; reflexivity|].
    split; [intros x y E E'; injection E as <-; injection E' as <-; reflexivity|].
    intros x y E E'; injection E as <-; injection E' as <-; reflexivity.
Qed.

(** ** HS522: so HCC v1 judges this connection safe

    The first judgement of a connection-level 408 that follows a request
    the server did answer: the exception's conditions are met with
    something to check at [i = 1], and the verdict is [HCCv1.Safe]. *)
Theorem after_safe g :
  HCCv1.Safe (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  split; [exact (after_wf g)|].
  split; [exact (after_complete g)|exact (after_cons g)].
Qed.

(** ** HS523: the run and the verdict, together

    Everything in the observation comes from the run: the two requests
    from [HFClientConn.c_sent], the read request from the server's log,
    the client's two records from the run's own labels through
    [HSProjRead.ic_ev]. *)
Theorem after_hcc1_safe g : exists m,
  STRun cl2 origin_idle l_after (ak8, as7 m) /\
  JRun cl2 origin_idle jfresh (ak8, as7 m) /\
  c_sent ak8 = [gq; gq] /\ s_log (as7 m) = [Took gq; Idled m] /\
  c_got ak8 = [(0, ok3_r); (1, HFMultiEx.r408)] /\
  RHccI.iw (oafter (qvf cxh g gq)) = Some (map (vrow (qvf cxh g)) (iw_of ak8)) /\
  RHccI.ir (oafter (qvf cxh g gq)) = map (vrow (qvf cxh g)) (ir_of ak8 (as7 m)) /\
  RHccI.ip (oafter (qvf cxh g gq)) = None /\
  RHccI.ic (oafter (qvf cxh g gq)) = ic_ev l_after /\
  Resolves0 (oafter (qvf cxh g gq)) true [(0, sp200)] 1 sp408 /\
  HCCv1.Safe (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  pose proof after_run as T. pose ([] : bytes) as m. exists m.
  split; [exact T|].
  split; [exact (steady_run _ _ _ (strun_steady _ _ _ _ T))|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn [oafter RHccI.iw]; rewrite after_iw; reflexivity|].
  split; [cbn [oafter RHccI.ir]; rewrite (after_ir m); reflexivity|].
  split; [reflexivity|].
  split; [cbn [oafter RHccI.ic]; rewrite after_ic; reflexivity|].
  split; [exact (after_resolves _)|exact (after_safe g)].
Qed.

(** The run is in the base execution domain, so the judgement above is a
    judgement about HF's own executions, not about a hand-made
    observation. *)
Corollary after_exec_base : exists m, ExecBase cl2 origin_idle ak8 (as7 m).
Proof.
  destruct (after_hcc1_safe (fun _ => 0)) as (m & _ & R & _). exists m. exact R.
Qed.
