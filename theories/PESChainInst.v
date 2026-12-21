(** * PES-IV-B (PES136, PES139): the RFC back end, and a non-empty joint
    instance

    - PES136 [view_rfc], [compat_sp], [sysc_rfc], [racc_rfc]: for the
      RFC back end of [InstH1.spec_full_mr] ([Rb = req_sim]) and the
      PES reader [of_parser (spec strict)], every premise of
      [PESChain.pes138] except the acceptance condition is a theorem:
      [ViewAgree] (from [req_sim]), the system contract [SysC] with the
      writer language [ReqFwdSp.qw_ok_sp] (nginx's forwards on the
      "name: value" bytes; [compat_sp] from [ReqFwdSp.qser_sp_all_profiles]),
      and [RAcc] once the acceptance condition [KA_s] holds.  [KA_s w]:
      the strict reader accepts the whole forward [w] and keeps the
      connection open.  [ReqFwdSp.qser_sp_all_profiles] gives the
      acceptance and the empty remainder for every well-formed forward;
      the keep-open flag is what is not proved in general.
    - PES-F13 [ka_b_iff], [ka_model]: [KA_s] is decided by [ka_b], and
      on the chain's model back end [spec_full_mr strict] it is the
      statement that the back end reads the forward alone, whole, and
      keeps the connection open.  Neither is a fact about a real back
      end.
    - PES139 [pes139_rfc]: the chain with the RFC back end satisfies the
      PES guarantees on [DKA KA_s].  [pes139]: on the run of
      [ChainRun.chain_run_witness] (two requests forwarded by nginx with
      Host rewritten and both committed by the RFC back end) [KA_s]
      holds for both forwards (computed), and its PES observation has two
      inputs and two outputs and satisfies [GuarE] and [CausalE].

    Nothing here runs a real server: the run is a term of the model,
    evaluated by [vm_compute].  Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp InstH1 SpFull ChainTrace
  ChainRun RelayClose INVCore INVEvent PCCore PCChain.
From FvHttp Require Import Exec H1Infer Coverage FwdSer CompSpec CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter P3Core P3Embed PESState PESJoint PESJointInstance PESObs.
From FvHttp Require Import P3Compose P3System P3Joint P3Async P3ADec P3Ord P3PC PESSys PESSysEntry PESCorr PESCorrEntry PESChain.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

(** ** PES136 *)
Definition KA_s (w : qwrite) : Prop := exists rq, spec strict (qw_bytes (sp_w w)) = OAccept rq [] false.

Definition ka_b (w : qwrite) : bool :=
  match spec strict (qw_bytes (sp_w w)) with OAccept _ [] false => true | _ => false end.

Lemma ka_b_ok w : ka_b w = true -> KA_s w.
Proof.
  unfold ka_b, KA_s. destruct (spec strict (qw_bytes (sp_w w))) as [rq [|b rest] [|]| |]; intros E; try discriminate E.
  exists rq. reflexivity.
Qed.

(** PES-F13: [KA_s] is a property of the reference parser [spec strict]
    on one write, decided by [ka_b]; on the model back end
    [spec_full_mr strict] of the chain it says exactly that the back end,
    reading the forward alone, takes all of it and keeps the connection
    open.  It says nothing about a real back end. *)
Theorem ka_b_iff w : ka_b w = true <-> KA_s w.
Proof.
  split; [apply ka_b_ok|]. intros (rq & E). unfold ka_b. rewrite E. reflexivity.
Qed.

Theorem ka_model w : KA_s w <-> exists r, spec_full_mr strict (qw_bytes_sp w) = MAcc r [] false.
Proof.
  unfold KA_s, spec_full_mr. rewrite <- qw_bytes_sp_w. split.
  - intros (rq & E). rewrite E. exists rq. reflexivity.
  - intros (r & E). destruct (spec strict (qw_bytes (sp_w w))) as [rq rest c| |]; try discriminate E.
    injection E as -> -> ->. exists r. reflexivity.
Qed.

Definition B_s : HP3 := of_parser (spec strict).

Theorem view_rfc : ViewAgree req_sim.
Proof. intros r w (Hm & Ht & _ & _ & Hb & _). unfold vw. rewrite Hm, Ht, Hb. reflexivity. Qed.

Theorem compat_sp : CompatB strict qw_ok_sp.
Proof.
  split.
  - intros q _ w' y r rest c (w & -> & Hx & Hok & Hfr) E. rewrite qw_bytes_sp_w in E.
    destruct w as [hx m t fs fr body]. unfold qw_bytes_sp in E. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    destruct (qser_sp_all_profiles q hx m t fs fr body y Hx Hok Hfr) as (r' & c' & E' & Hm & Ht & Hb).
    rewrite E' in E. injection E as <- <- _. split; [cbn; rewrite Hm, Ht, Hb; reflexivity|reflexivity].
  - intros w' (w & -> & _) E. rewrite qw_bytes_sp_w in E. unfold qw_bytes_sp, qser_sp in E.
    apply (f_equal (@length _)) in E. rewrite length_app in E. cbn in E. lia.
Qed.

Theorem sysc_rfc hostv buffering part : (forall b, concat (part b) = b) ->
  SysC (Wc hostv buffering part) B_s qw_ok_sp (fun _ => strict) strict.
Proof.
  intros Hp. split; [|split].
  - apply wscontract_of_rel. intros q w (-> & Ok). exists (mu hostv buffering part q). split; [|apply oeq_refl].
    exists (fwdf hostv buffering part q). split; [reflexivity|exact (fwd_of_ok _ _ _ _ Hp Ok)].
  - exact (proj1 (pes29 _ _) (pcontract_spec strict)).
  - exact compat_sp.
Qed.

Theorem racc_rfc hostv buffering part :
  RAcc B_s (P2c hostv buffering part KA_s) (mu hostv buffering part) (fun _ _ => True).
Proof.
  split.
  - intros t2 _. exists tt. split; exact Logic.I.
  - intros t2 r m o t2' _ _ (_ & rq & E). exists rq, tt. split; [exact E|exact Logic.I].
Qed.

(** ** PES139: the RFC chain *)
Theorem pes139_rfc lim early hostv buffering part q : (forall b, concat (part b) = b) ->
  OObsLeOn (CSys lim early hostv buffering part (spec_full_mr q)) (JSys (Wc hostv buffering part) B_s)
    (DKA KA_s) /\
  forall h, OObsOn (CSys lim early hostv buffering part (spec_full_mr q)) (DKA KA_s) h ->
    GuarE (Wc hostv buffering part) h /\ CausalE h.
Proof.
  intros Hp.
  exact (pes138 lim early hostv buffering part (spec_full_mr q) KA_s req_sim (spec_full_tr_sp q) (spec_full_stable q)
           view_rfc B_s (fun _ _ => True) qw_ok_sp (fun _ => strict) strict (racc_rfc _ _ _) (sysc_rfc _ _ _ Hp)).
Qed.

Lemma jreach_hreach lim early hostv buffering part mr2 S :
  ChainTrace.JReach lim early hostv buffering part mr2 S ->
  exists hh, HReach ChainTrace.jst PCChain.obs PCChain.JInit (PCChain.JStepL lim early hostv buffering part mr2) hh S.
Proof.
  induction 1 as [|S S' _ (hh & H) St].
  - exists []. apply HInit. reflexivity.
  - destruct (jstep_jstepl _ _ _ _ _ _ _ _ St) as (o & L). exists (hh ++ [(S, o, S')]). exact (HNext _ _ _ _ _ _ _ _ H L).
Qed.

Lemma ka_run : exists S, ChainTrace.JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\
  forallb ka_b (f2 S) = true /\ length (f2 S) = 2 /\ length (g2 S) = 2.
Proof.
  destruct run_ex_some as [S HS]. exists S. split.
  - exact (jrun_sound 1000 never hostv_ex true part_ex (spec_full_mr strict) (fun b => app_nil_r b) ev_ex jinit S ev_ex_ok (JRInit _ _ _ _ _ _) HS).
  - unfold run_ex in HS. vm_compute in HS. injection HS as <-. vm_compute. repeat split; reflexivity.
Qed.

(** The joint instance: a PES observation of the chain with two
    forwards and two back-end commits, on the acceptance domain, with
    the PES guarantees. *)
Theorem pes139 : exists h,
  OObsOn (CSys 1000 never hostv_ex true part_ex (spec_full_mr strict)) (DKA KA_s) h /\
  length (ins h) = 2 /\ length (outs h) = 2 /\
  GuarE (Wc hostv_ex true part_ex) h /\ CausalE h.
Proof.
  destruct ka_run as (S & R & Kb & Lf & Lg).
  destruct (jreach_hreach _ _ _ _ _ _ _ R) as (hh & H).
  destruct (hreach_crun _ _ _ _ _ _ hh S H) as (xs & ys & T & _ & _).
  pose proof (runto_len _ _ _ _ _ T) as L.
  destruct (crun_counts _ _ _ _ _ _ _ _ _ _ T) as (Ef & G & Eg & Em).
  assert (O : OObsOn (CSys 1000 never hostv_ex true part_ex (spec_full_mr strict)) (DKA KA_s)
                (oev (combine xs ys))).
  { exists ChainTrace.jinit, xs, ys, S. split; [reflexivity|]. split; [exact T|]. split; [|reflexivity].
    unfold DKA. rewrite forallb_forall in Kb. apply Forall_forall. intros w Hw. exact (ka_b_ok w (Kb w Hw)). }
  exists (oev (combine xs ys)). split; [exact O|].
  rewrite (ins_oev xs ys L), (outs_oev xs ys L).
  split; [cbn in Ef; rewrite Ef, length_map in Lf; exact Lf|].
  split; [cbn in Eg; rewrite <- Em, length_map, <- Eg; exact Lg|].
  exact (proj2 (pes139_rfc 1000 never hostv_ex true part_ex strict (fun b => app_nil_r b)) _ O).
Qed.
