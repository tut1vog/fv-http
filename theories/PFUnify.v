(* PF75, PF76, PF80 (PF-VIII): the unified assurance theorem, the partial
   assurance theorem, and the five-dimension trusted base.

   - PF75.  [certified_model_guarantee].  [sys_claim]: a claim whose objects are the traces of a
     PFTrace system and whose goal is a trace property; its Holds is
     PFTrace.Safe ([sys_claim_holds]).  [TransferIds]: what two
     assumption ids mean (PFTransfer.Covers and PFTransfer.Preserves).
     [extend], [conc_cert]: the concrete certificate is built from the
     model certificate by one more history step (the model claim) and
     two more External base entries (the transfer ids), so the transfer
     conditions are assumptions of the concrete claim, listed by its
     report ([unified_assurance], [unified_lists]), and not hidden in a
     definition.  [unified_status] reads the list through the PF71
     statuses; [unified_instance] satisfies every premise;
     [unified_needs_covers], [unified_needs_preserves] (PFTransfer):
     neither transfer id can be dropped; [unified_violation]: the
     violation direction (PFTransfer.violation_transfer).
   - PF76.  [cert_partial_sound], [cert_open_sound]: an unfinished
     certificate gives its claim under exactly its residual assumptions
     and its traced External ids ([cert_ext_trace]); [partial_mono]:
     more discharge, fewer residual assumptions.  [route_claim]: a PF-II
     route (PFOblig) read as a claim; [route_residual_iff],
     [route_checked_ok], [route_claim_partial]: PFRoute.pf15_partial_valid
     is PFAssure.residual_holds on that claim.  Caveats:
     [partial_refuted_vacuous] (PFCons), [partial_unknown_not_unsafe]
     (PFVerdict).
   - PF80.  [Dim] (DLogic, DAdequacy, DRefine, DEvidence, DDeploy),
     [dim_of_kind], [open_ids], [DimClosed], [RefineStrong], [AdeqClosed],
     [Closed5]; [five_closed_intended]: all five closed ⇒ the intended
     property on the claim's scope; [five_separation]: each dimension can
     fail alone, with the intended property false; [five_separation_reuse]
     collects the earlier separations (PFAssure.level_separation,
     PFCert.holds_not_intended, PF71's [supported_not_established]).

   Only Stdlib and PF files; nothing classical. *)

From Stdlib Require Import List Arith Bool.
From FvHttp Require Import PFTrace PFTransfer PFAssure PFCert PFEvidence.
From FvHttp Require PFOblig PFRoute PFCons PFVerdict.
Import ListNotations.

(* ================================================================== *)
(* History lemmas.                                                      *)

Lemma run_hist_app {den} d (H1 H2 : list (Step den)) : run d (H1 ++ H2) = run (run d H1) H2.
Proof. revert d. induction H1 as [|s H1 IH]; intros d; [reflexivity|]. simpl. apply IH. Qed.

Lemma vh_hist_app {den} d (H1 H2 : list (Step den)) : VH d H1 -> VH (run d H1) H2 -> VH d (H1 ++ H2).
Proof.
  revert d. induction H1 as [|s H1 IH]; intros d; simpl; [intros _ H; exact H|].
  intros [Hr Hv] H. split; [exact Hr|]. apply IH; assumption.
Qed.

Lemma ext_used_app_disch d e hs : (forall h, In h hs -> Disch d h) -> ext_used (d ++ e) hs = ext_used d hs.
Proof.
  unfold ext_used. induction hs as [|h hs IH]; intros H; [reflexivity|]. simpl.
  rewrite IH by (intros x Hx; apply H; right; exact Hx). rewrite lookup_app.
  specialize (H h (or_introl eq_refl)). unfold Disch in H. destruct (lookup d h); [reflexivity|congruence].
Qed.

Lemma residual_app_nil d e hs : residual d hs = [] -> residual (d ++ e) hs = [].
Proof. apply mono_report, ext_app. Qed.

Lemma run_base_app {den} d e (H : list (Step den)) : VH d H -> run (d ++ e) H = run d H ++ e /\ VH (d ++ e) H.
Proof.
  revert d. induction H as [|s H IH]; intros d; simpl; [auto|]. intros [Hr Hv].
  assert (E : derive_entry (d ++ e) (st_claim s) = derive_entry d (st_claim s)).
  { unfold derive_entry. rewrite ext_used_app_disch; [reflexivity|]. apply residual_nil_iff, Hr. }
  rewrite E. destruct (IH (derive_entry d (st_claim s) :: d) Hv) as [IH1 IH2].
  split; [exact IH1|]. split; [apply residual_app_nil, Hr|exact IH2].
Qed.

Definition ext_entries (l : list nat) : DState := map (fun h => (h, External)) l.

Lemma lookup_ext_entries l t : In t l -> lookup (ext_entries l) t = Some External.
Proof.
  induction l as [|h l IH]; simpl; [intros []|]. intros Ht.
  destruct (Nat.eqb_spec h t); [reflexivity|]. apply IH. destruct Ht; [contradiction|exact H].
Qed.

Lemma lookup_ext_entries_cases l t : lookup (ext_entries l) t = None \/ lookup (ext_entries l) t = Some External.
Proof.
  induction l as [|h l IH]; simpl; [auto|]. destruct (Nat.eqb h t); auto.
Qed.

Lemma basic_ext d l : Basic d -> Basic (d ++ ext_entries l).
Proof.
  intros B h m. rewrite lookup_app. destruct (lookup d h) eqn:E; [rewrite <- E; apply B|].
  destruct (lookup_ext_entries_cases l h) as [X|X]; rewrite X; discriminate.
Qed.

Lemma checked_ext den d l : CheckedOK den d -> CheckedOK den (d ++ ext_entries l).
Proof.
  intros Hc h. rewrite lookup_app. destruct (lookup d h) eqn:E; [rewrite <- E; apply Hc|].
  destruct (lookup_ext_entries_cases l h) as [X|X]; rewrite X; discriminate.
Qed.

Lemma ext_used_all_external d l : (forall t, In t l -> lookup d t = Some External) -> ext_used d l = l.
Proof.
  induction l as [|t l IH]; intros H; [reflexivity|]. unfold ext_used. simpl.
  rewrite (H t (or_introl eq_refl)). simpl. f_equal. apply IH. intros u Hu. apply H. right. exact Hu.
Qed.

(* ================================================================== *)
(* PF75. Extending a certificate by its own conclusion.                 *)

Section Extend.
  Context {den : Den} (c : Cert den) (Hcoh : Coherent den (ce_claim c))
    (Hr : residual (cert_state c) (hyps (ce_claim c)) = []).

  Definition ext_step : Step den := mkStep den (ce_claim c) (ce_valid c) Hcoh.

  Lemma ext_vh tids : VH (ce_base c ++ ext_entries tids) (ce_hist c ++ [ext_step]).
  Proof.
    destruct (run_base_app (ce_base c) (ext_entries tids) (ce_hist c) (ce_vh c)) as [E V].
    apply vh_hist_app; [exact V|]. rewrite E. simpl. split; [|exact Logic.I].
    apply residual_app_nil, Hr.
  Qed.

  (* The certificate of a claim [cc] built on [c]: the history of [c],
     then [c]'s claim as a step; the base of [c], then [tids] as External
     entries. *)
  Definition extend (cc : Claim) (tids : list nat) (Hv : Valid den cc) (ws : list (cobj cc))
      (Hws : Forall (InScope (cscope cc)) ws) : Cert den :=
    mkCert den cc (ce_base c ++ ext_entries tids) (ce_hist c ++ [ext_step]) Hv
      (basic_ext (ce_base c) tids (ce_basic c)) (ext_vh tids) ws Hws.

  Lemma extend_state cc tids Hv ws Hws :
    cert_state (extend cc tids Hv ws Hws) =
    derive_entry (cert_state c) (ce_claim c) :: (cert_state c ++ ext_entries tids).
  Proof.
    unfold cert_state, extend. simpl. rewrite run_hist_app.
    rewrite (proj1 (run_base_app (ce_base c) (ext_entries tids) (ce_hist c) (ce_vh c))). simpl.
    unfold derive_entry. rewrite ext_used_app_disch; [reflexivity|]. apply residual_nil_iff, Hr.
  Qed.

  (* PF75: the extended certificate rests on the External ids of [c] and
     on [tids], nothing else; nothing is left open. *)
  Theorem extend_lists cc tids Hv ws Hws :
    hyps cc = cid (ce_claim c) :: tids ->
    (forall t, In t tids -> t <> cid (ce_claim c) /\ lookup (cert_state c) t = None) ->
    residual (cert_state (extend cc tids Hv ws Hws)) (hyps cc) = [] /\
    cert_ext (extend cc tids Hv ws Hws) = cert_ext c ++ tids.
  Proof.
    intros Eh Fr. unfold cert_ext at 1. simpl ce_claim. rewrite extend_state, Eh.
    assert (L : forall t, In t tids ->
      lookup (derive_entry (cert_state c) (ce_claim c) :: cert_state c ++ ext_entries tids) t = Some External).
    { intros t Ht. destruct (Fr t Ht) as [Nk Nl]. simpl.
      destruct (Nat.eqb_spec (cid (ce_claim c)) t) as [X|_]; [congruence|].
      rewrite lookup_app, Nl. apply lookup_ext_entries, Ht. }
    split.
    - apply residual_nil_iff. intros h [<-|Hh].
      + unfold Disch. simpl. rewrite Nat.eqb_refl. discriminate.
      + unfold Disch. rewrite (L h Hh). discriminate.
    - pose proof (ext_used_all_external _ tids L) as X.
      change (ext_used (derive_entry (cert_state c) (ce_claim c) :: cert_state c ++ ext_entries tids)
                (cid (ce_claim c) :: tids))
        with ((match lookup (derive_entry (cert_state c) (ce_claim c) :: cert_state c ++ ext_entries tids)
                       (cid (ce_claim c)) with Some m => ext_of (cid (ce_claim c)) m | None => [] end) ++
              ext_used (derive_entry (cert_state c) (ce_claim c) :: cert_state c ++ ext_entries tids) tids).
      rewrite X. f_equal. simpl. rewrite Nat.eqb_refl. reflexivity.
  Qed.
End Extend.

(* ================================================================== *)
(* PF75. The unified assurance theorem.                                 *)

(* A claim about a system: every allowed trace satisfies the property. *)
Definition sys_claim (M : Sys) (PM : Prop_on M) (hs : list nat) (k : nat) : Claim :=
  mkClaim (Tr M) (mkScope (Allows M) (fun _ => True) (fun _ => True)) PM hs k.

Theorem sys_claim_holds M PM hs k : Holds (sys_claim M PM hs k) <-> Safe M PM.
Proof.
  split.
  - intros H t Ht. apply H. split; [exact Ht|split; exact Logic.I].
  - intros H t (Ht & _). exact (H t Ht).
Qed.

Theorem sys_claim_nonvac M PM hs k : NonVac (sys_claim M PM hs k) <-> exists t, Allows M t.
Proof.
  split; intros (t & Ht); exists t; [exact (proj1 Ht)|split; [exact Ht|split; exact Logic.I]].
Qed.

(* The meaning of the two transfer ids: model–reality correspondence as
   assumptions (kind KRefine in a report), not as definitions. *)
Definition TransferIds (den : Den) {R M : Sys} (alpha : Tr R -> Tr M) (PR : Prop_on R) (PM : Prop_on M)
    (hc hp : nat) : Prop :=
  (den hc -> Covers alpha) /\ (den hp -> Preserves alpha PR PM).

Lemma transfer_valid {den} (c : Cert den) (M R : Sys) (alpha : Tr R -> Tr M) PM PR hs km hc hp kr :
  ce_claim c = sys_claim M PM hs km -> Coherent den (ce_claim c) -> TransferIds den alpha PR PM hc hp ->
  Valid den (sys_claim R PR [km; hc; hp] kr).
Proof.
  intros Ec Hco [Tc Tp] H. apply sys_claim_holds.
  apply (safe_transfer R M alpha PR PM).
  - apply Tc, H. right. left. reflexivity.
  - apply Tp, H. right. right. left. reflexivity.
  - apply (sys_claim_holds M PM hs km). rewrite <- Ec. apply Hco.
    rewrite Ec. apply H. left. reflexivity.
Qed.

Lemma cid_sys {den} (c : Cert den) M PM hs km : ce_claim c = sys_claim M PM hs km -> cid (ce_claim c) = km.
Proof. intros E. rewrite E. reflexivity. Qed.

(* The concrete certificate. *)
Definition conc_cert {den} (c : Cert den) (M R : Sys) (alpha : Tr R -> Tr M) PM PR hs km hc hp kr
    (Ec : ce_claim c = sys_claim M PM hs km) (Hco : Coherent den (ce_claim c))
    (Hr : residual (cert_state c) (hyps (ce_claim c)) = []) (Htr : TransferIds den alpha PR PM hc hp)
    (ws : list (Tr R)) (Hws : Forall (InScope (cscope (sys_claim R PR [km; hc; hp] kr))) ws) : Cert den :=
  extend c Hco Hr (sys_claim R PR [km; hc; hp] kr) [hc; hp]
    (transfer_valid c M R alpha PM PR hs km hc hp kr Ec Hco Htr) ws Hws.

(* PF75: the concrete claim's certificate lists the transfer ids. *)
Theorem unified_lists {den} (c : Cert den) (M R : Sys) (alpha : Tr R -> Tr M) PM PR hs km hc hp kr Ec Hco Hr Htr ws Hws :
  hc <> km -> hp <> km -> lookup (cert_state c) hc = None -> lookup (cert_state c) hp = None ->
  let cc := conc_cert c M R alpha PM PR hs km hc hp kr Ec Hco Hr Htr ws Hws in
  ce_claim cc = sys_claim R PR [km; hc; hp] kr /\
  residual (cert_state cc) (hyps (ce_claim cc)) = [] /\
  cert_ext cc = cert_ext c ++ [hc; hp] /\
  cert_final cc = final_of [] (cert_ext c ++ [hc; hp]).
Proof.
  intros N1 N2 F1 F2 cc. pose proof (cid_sys c M PM hs km Ec) as Ek.
  destruct (extend_lists c Hco Hr (sys_claim R PR [km; hc; hp] kr) [hc; hp]
              (transfer_valid c M R alpha PM PR hs km hc hp kr Ec Hco Htr) ws Hws) as [A B].
  - rewrite Ek. reflexivity.
  - intros t [<-|[<-|[]]]; rewrite Ek; auto.
  - split; [reflexivity|split; [exact A|split; [exact B|]]].
    unfold cert_final. change (ext_used (cert_state cc) (hyps (ce_claim cc))) with (cert_ext cc).
    change (residual (cert_state cc) (hyps (ce_claim cc)) = []) in A. rewrite A.
    change (cert_ext cc = cert_ext c ++ [hc; hp]) in B. rewrite B. reflexivity.
Qed.

(* PF75, first half: a valid formal claim (the certificate's validity),
   sound base evidence (CheckedOK and the External ids), a valid
   derivation history (the certificate's, with nothing left open) and a
   non-empty scope (Witnessed) give the certified model guarantee: the
   claim holds and says something. *)
Theorem certified_model_guarantee {den} (c : Cert den) e :
  CheckedOK den (ce_base c) -> residual (cert_state c) (hyps (ce_claim c)) = [] ->
  HypsHold den (cert_ext c) -> nv_of c e = Witnessed ->
  Holds (ce_claim c) /\ exists x, InScope (cscope (ce_claim c)) x /\ goal (ce_claim c) x.
Proof.
  intros Hb Hr He Hn. pose proof (cert_hold c Hb Hr He) as H. split; [exact H|].
  apply nonvac_witness; [apply (nv_witnessed_sound c e Hn)|exact H].
Qed.

(* PF75: the unified assurance theorem.
   A valid formal claim (the certificate's validity), sound base evidence
   (CheckedOK; External ids in the list), a valid derivation history (the
   certificate's history, residual empty), a non-empty scope (Witnessed)
   give the certified model guarantee: Safe M PM with a witness.  With
   the transfer ids (coverage and preservation, their meaning stated by
   [TransferIds]) in the external assumption list, they give the safety
   of the concrete system, and the concrete certificate rests on exactly
   that list. *)
Theorem unified_assurance {den} (c : Cert den) e (M R : Sys) (alpha : Tr R -> Tr M) PM PR hs km hc hp kr Ec Hco Hr Htr ws Hws :
  hc <> km -> hp <> km -> lookup (cert_state c) hc = None -> lookup (cert_state c) hp = None ->
  let cc := conc_cert c M R alpha PM PR hs km hc hp kr Ec Hco Hr Htr ws Hws in
  cert_final cc = final_of [] (cert_ext c ++ [hc; hp]) /\
  (CheckedOK den (ce_base c) -> nv_of c e = Witnessed -> HypsHold den (cert_ext c ++ [hc; hp]) ->
   (Safe M PM /\ exists u, Allows M u /\ PM u) /\ Safe R PR /\ Holds (ce_claim cc)).
Proof.
  intros N1 N2 F1 F2 cc.
  destruct (unified_lists c M R alpha PM PR hs km hc hp kr Ec Hco Hr Htr ws Hws N1 N2 F1 F2) as (Ecc & Rc & Xc & Fc).
  split; [exact Fc|]. intros Hb Hn Hh.
  assert (Hm : Holds (ce_claim c)).
  { apply (cert_hold c Hb Hr). intros h Hin. apply Hh, in_or_app. left. exact Hin. }
  assert (Hcc : Holds (ce_claim cc)).
  { apply (cert_hold cc).
    - apply checked_ext, Hb.
    - exact Rc.
    - intros h Hin. apply Hh. rewrite <- Xc. exact Hin. }
  pose proof Hm as Hm'. rewrite Ec in Hm'. apply sys_claim_holds in Hm'.
  assert (Hc' : Safe R PR) by (apply (sys_claim_holds R PR [km; hc; hp] kr); exact Hcc).
  split; [split; [exact Hm'|]|split; [exact Hc'|exact Hcc]].
  pose proof (nv_witnessed_sound c e Hn) as NV. rewrite Ec in NV.
  apply sys_claim_nonvac in NV as (u & Hu). exists u. split; [exact Hu|]. apply Hm'. exact Hu.
Qed.

(* PF75 with the PF71 statuses: the Established ids of the list are
   discharged by their evidence; the Assumed and Supported ones are
   assumed. *)
Corollary unified_status {den} (c : Cert den) e (M R : Sys) (alpha : Tr R -> Tr M) (PM : Prop_on M)
    (PR : Prop_on R) (hs : list nat) (km hc hp kr : nat) (Ec : ce_claim c = sys_claim M PM hs km)
    (Hco : Coherent den (ce_claim c)) (Hr : residual (cert_state c) (hyps (ce_claim c)) = [])
    (Htr : TransferIds den alpha PR PM hc hp) (ws : list (Tr R))
    (Hws : Forall (InScope (cscope (sys_claim R PR [km; hc; hp] kr))) ws) (est : Statuses) (evp : nat -> Prop) :
  hc <> km -> hp <> km -> lookup (cert_state c) hc = None -> lookup (cert_state c) hp = None ->
  CheckedOK den (ce_base c) -> nv_of c e = Witnessed ->
  EvAdequate den est evp -> EvHolds est evp (cert_ext c ++ [hc; hp]) ->
  HypsHold den (trusted est (cert_ext c ++ [hc; hp])) ->
  Safe M PM /\ (exists u, Allows M u /\ PM u) /\ Safe R PR.
Proof.
  intros N1 N2 F1 F2 Hb Hn Ha He Ht.
  destruct (unified_assurance c e M R alpha PM PR hs km hc hp kr Ec Hco Hr Htr ws Hws N1 N2 F1 F2) as [_ H].
  destruct (H Hb Hn (status_hold den est evp _ Ha He Ht)) as ([A B] & C & _). auto.
Qed.

(* PF75: neither transfer id can be dropped (PFTransfer). *)
Theorem unified_needs_covers :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Preserves alpha PR PM /\ Safe M PM /\ ~ Covers alpha /\ ~ Safe R PR.
Proof. exact safe_transfer_needs_covers. Qed.

Theorem unified_needs_preserves :
  exists (R M : Sys) (alpha : Tr R -> Tr M) PR PM,
    Covers alpha /\ Safe M PM /\ ~ Preserves alpha PR PM /\ ~ Safe R PR.
Proof.
  destruct safe_transfer_needs_preserves as (R & M & a & PR & PM & H1 & H2 & H3 & _ & H5).
  exists R, M, a, PR, PM. auto.
Qed.

(* PF75: the violation direction: reflection ids (PFTransfer.Reflects,
   ReflectsP) carry a model violation to the concrete system. *)
Theorem unified_violation (den : Den) {R M : Sys} (alpha : Tr R -> Tr M) PR PM hr hq :
  (den hr -> Reflects alpha) -> (den hq -> ReflectsP alpha PR PM) -> HypsHold den [hr; hq] ->
  Violation M PM -> Violation R PR.
Proof.
  intros Tr' Tq H. apply (violation_transfer R M alpha PR PM); [apply Tr', H; left; reflexivity|apply Tq, H; right; left; reflexivity].
Qed.

(* A non-vacuous instance: the model allows 0 and is safe for "= 0"; the
   real system allows true; the observation sends true to 0. *)
Definition ui_M : Sys := sys_of nat (fun n => n = 0).
Definition ui_R : Sys := sys_of bool (fun b => b = true).
Definition ui_alpha : Tr ui_R -> Tr ui_M := fun b : bool => if b then 0 else 1.
Definition ui_PM : Prop_on ui_M := fun n : nat => n = 0.
Definition ui_PR : Prop_on ui_R := fun b : bool => b = true.

Definition ui_den : Den := fun h =>
  if Nat.eqb h 0 then Safe ui_M ui_PM
  else if Nat.eqb h 1 then Covers ui_alpha
  else if Nat.eqb h 2 then Preserves ui_alpha ui_PR ui_PM
  else True.

Lemma ui_safe : Safe ui_M ui_PM.
Proof. intros t Ht. exact Ht. Qed.
Lemma ui_covers : Covers ui_alpha.
Proof. intros t Ht. simpl in *. subst t. reflexivity. Qed.
Lemma ui_preserves : Preserves ui_alpha ui_PR ui_PM.
Proof. intros t Ht _. exact Ht. Qed.

Definition ui_model : Claim := sys_claim ui_M ui_PM [] 0.
Lemma ui_model_valid : Valid ui_den ui_model.
Proof. intros _. apply sys_claim_holds, ui_safe. Qed.
Lemma ui_model_coh : Coherent ui_den ui_model.
Proof. unfold Coherent, ui_model. rewrite sys_claim_holds. apply iff_refl. Qed.
Lemma ui_in0 : InScope (cscope ui_model) 0.
Proof. split; [reflexivity|split; exact Logic.I]. Qed.

Definition ui_cert : Cert ui_den :=
  mkCert ui_den ui_model [] [] ui_model_valid (basicb_spec [] eq_refl) Logic.I [0]
    (Forall_cons _ ui_in0 (Forall_nil _)).

Lemma ui_tr : TransferIds ui_den ui_alpha ui_PR ui_PM 1 2.
Proof. split; intros _; [exact ui_covers|exact ui_preserves]. Qed.
Lemma ui_inR : InScope (cscope (sys_claim ui_R ui_PR [0; 1; 2] 3)) true.
Proof. split; [reflexivity|split; exact Logic.I]. Qed.

Definition ui_conc : Cert ui_den :=
  conc_cert ui_cert ui_M ui_R ui_alpha ui_PM ui_PR [] 0 1 2 3 eq_refl ui_model_coh eq_refl ui_tr
    [true] (Forall_cons _ ui_inR (Forall_nil _)).

(* PF75: every premise of [unified_assurance] holds on the instance, and
   the conclusion is not vacuous on either side. *)
Theorem unified_instance :
  cert_final ui_conc = ConditionalOn [1; 2] /\
  CheckedOK ui_den (ce_base ui_cert) /\ nv_of ui_cert None = Witnessed /\
  HypsHold ui_den (cert_ext ui_cert ++ [1; 2]) /\
  Safe ui_M ui_PM /\ Safe ui_R ui_PR /\ (exists t, Allows ui_R t /\ ui_PR t) /\
  cert_nonvac ui_conc = true.
Proof.
  assert (Hh : HypsHold ui_den (cert_ext ui_cert ++ [1; 2])).
  { intros h [<-|[<-|[]]]; [exact ui_covers|exact ui_preserves]. }
  assert (Hb : CheckedOK ui_den (ce_base ui_cert)) by (intros h E; discriminate).
  destruct (unified_assurance ui_cert None ui_M ui_R ui_alpha ui_PM ui_PR [] 0 1 2 3 eq_refl ui_model_coh
              eq_refl ui_tr [true] (Forall_cons _ ui_inR (Forall_nil _))
              ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl) as [F H].
  destruct (H Hb eq_refl Hh) as ([Sm _] & Sr & _).
  split; [exact F|split; [exact Hb|split; [reflexivity|split; [exact Hh|split; [exact Sm|split; [exact Sr|split]]]]]].
  - exists true. split; reflexivity.
  - reflexivity.
Qed.

(* ================================================================== *)
(* PF76. Partial assurance.                                             *)

(* PF76: whatever its final, a certificate gives its claim once the
   Checked base, its residual assumptions and its External ids hold. *)
Theorem cert_partial_sound {den} (c : Cert den) :
  CheckedOK den (ce_base c) -> HypsHold den (residual (cert_state c) (hyps (ce_claim c))) ->
  HypsHold den (cert_ext c) -> Holds (ce_claim c).
Proof.
  intros Hb Hres Hext. apply (ce_valid c). intros h Hh.
  pose proof (ce_basic c) as B. pose proof (ce_vh c) as V.
  destruct (lookup (cert_state c) h) as [m|] eqn:E.
  - apply (disch_hold den (ce_base c) (ce_hist c) (cert_state c) [h]).
    + exact (history_shape den _ _ B V).
    + exact (history_cond_ok den _ _ B Hb V).
    + exact Hb.
    + intros x Hx. apply Hext. unfold ext_used in Hx. simpl in Hx. rewrite E, app_nil_r in Hx.
      exact (ext_used_in (cert_state c) (hyps (ce_claim c)) h m Hh E x Hx).
    + intros x [<-|[]]. unfold Disch. rewrite E. discriminate.
    + left. reflexivity.
  - apply Hres, residual_spec. split; [exact Hh|]. unfold Disch. rewrite E. congruence.
Qed.

(* PF76: an Open certificate holds under exactly its listed residual
   assumptions and its External ids, each traced to an assumption of the
   claim (PFEvidence.cert_ext_trace). *)
Theorem cert_open_sound {den} (c : Cert den) l :
  cert_final c = Open l -> CheckedOK den (ce_base c) -> HypsHold den l -> HypsHold den (cert_ext c) ->
  Holds (ce_claim c).
Proof.
  intros Hf Hb Hl He. destruct (cert_open_exact c l Hf) as [El _].
  apply cert_partial_sound; [exact Hb| |exact He]. rewrite <- El. exact Hl.
Qed.

(* PF76: monotone in further discharge: a certificate of the same claim
   whose state extends the first has fewer residual assumptions, so its
   conditional guarantee needs less. *)
Theorem partial_mono {den} (c1 c2 : Cert den) :
  ce_claim c1 = ce_claim c2 -> Ext (cert_state c1) (cert_state c2) ->
  incl (residual (cert_state c2) (hyps (ce_claim c2))) (residual (cert_state c1) (hyps (ce_claim c1))) /\
  (forall den', HypsHold den' (residual (cert_state c1) (hyps (ce_claim c1))) ->
                HypsHold den' (residual (cert_state c2) (hyps (ce_claim c2)))).
Proof.
  intros Ec He. rewrite <- Ec. pose proof (mono_residual _ _ (hyps (ce_claim c1)) He) as I.
  split; [exact I|]. intros den' H h Hh. apply H, I, Hh.
Qed.

(* PF76: the PF-II reading.  A route of a frame, fixed at the actual
   world w0, with its obligations numbered by [nm] over [ids]. *)
Section RouteClaim.
  Variables (F : PFOblig.Frame) (Rt : PFOblig.Route F) (w0 : PFOblig.W F)
            (nm : nat -> PFOblig.I Rt) (ids : list nat).
  Hypothesis Henum : forall i, In i (PFOblig.idx Rt) <-> exists h, In h ids /\ nm h = i.

  (* Id h stands for obligation nm h at the actual world. *)
  Definition route_den : Den := fun h => PFOblig.ob Rt (nm h) w0.

  Definition route_claim (k : nat) : Claim :=
    mkClaim unit (full_scope unit) (fun _ => PFOblig.Goal F w0) ids k.

  Theorem route_claim_valid k : Valid route_den (route_claim k).
  Proof.
    intros H x _. apply (PFOblig.rsound Rt). intros i Hi.
    destruct (proj1 (Henum i) Hi) as (h & Hh & <-). exact (H h Hh).
  Qed.

  Definition provedb (s : PFOblig.Status) : bool := match s with PFOblig.Proved => true | _ => false end.

  (* The proved obligations of a state, as Checked entries. *)
  Definition route_state (st : PFOblig.PState Rt) : DState :=
    map (fun h => (h, Checked)) (filter (fun h => provedb (st (nm h))) ids).

  Lemma lookup_route_state st h :
    lookup (route_state st) h = if existsb (Nat.eqb h) (filter (fun h => provedb (st (nm h))) ids) then Some Checked else None.
  Proof.
    unfold route_state. induction (filter (fun h => provedb (st (nm h))) ids) as [|k l IH]; [reflexivity|].
    simpl. rewrite Nat.eqb_sym. destruct (Nat.eqb h k); [reflexivity|exact IH].
  Qed.

  Lemma route_disch st h : Disch (route_state st) h <-> In h ids /\ st (nm h) = PFOblig.Proved.
  Proof.
    unfold Disch. rewrite lookup_route_state.
    destruct (existsb (Nat.eqb h) (filter (fun h => provedb (st (nm h))) ids)) eqn:E.
    - apply existsb_exists in E as (k & Hk & Ek). apply Nat.eqb_eq in Ek. subst k.
      apply filter_In in Hk as [Hk P]. split; [intros _; split; [exact Hk|]|discriminate].
      destruct (st (nm h)); [reflexivity|discriminate|discriminate].
    - split; [congruence|]. intros [Hh P]. exfalso.
      assert (existsb (Nat.eqb h) (filter (fun h => provedb (st (nm h))) ids) = true) as X.
      { apply existsb_exists. exists h. split; [apply filter_In; rewrite P; auto|apply Nat.eqb_refl]. }
      congruence.
  Qed.

  (* PF76: the residual of the claim is the list of ids whose obligation
     is not proved. *)
  Theorem route_residual_spec st h :
    In h (residual (route_state st) ids) <-> In h ids /\ st (nm h) <> PFOblig.Proved.
  Proof. rewrite residual_spec, route_disch. tauto. Qed.

  (* PF76: a PF-II state correct for the actual world gives a sound
     discharge state: proved obligations are true at w0. *)
  Theorem route_checked_ok st : PFOblig.Valid Rt st w0 -> Sound route_den (route_state st).
  Proof.
    intros Hv h Hd. apply route_disch in Hd as [Hh P].
    assert (Hi : In (nm h) (PFOblig.idx Rt)) by (apply Henum; eauto).
    exact (proj1 (Hv (nm h) Hi) P).
  Qed.

  (* PF76: the residual assumptions of the claim hold exactly when the
     PF-II residual obligations hold at w0. *)
  Theorem route_residual_iff st :
    HypsHold route_den (residual (route_state st) ids) <-> PFOblig.Residual Rt st w0.
  Proof.
    split.
    - intros H i Hi Hn. destruct (proj1 (Henum i) Hi) as (h & Hh & <-).
      apply (H h), route_residual_spec. auto.
    - intros H h Hh. apply route_residual_spec in Hh as [Hh Hn].
      apply (H (nm h)); [apply Henum; eauto|exact Hn].
  Qed.

  (* PF76: PFRoute.pf15_partial_valid is PFAssure.residual_holds on the
     route's claim: both give the goal at w0 from a correct state and
     its residual. *)
  Theorem route_claim_partial st k :
    PFOblig.Valid Rt st w0 -> PFOblig.Residual Rt st w0 ->
    Holds (route_claim k) /\ PFOblig.Goal F w0.
  Proof.
    intros Hv Hr. split.
    - apply (residual_holds route_den (route_claim k) (route_state st)).
      + apply route_claim_valid.
      + apply route_checked_ok, Hv.
      + apply route_residual_iff, Hr.
    - exact (PFRoute.pf15_partial_valid F Rt st w0 Hv Hr).
  Qed.
End RouteClaim.

(* PF76: caveat 1: after a refutation the residual guarantee is vacuous
   (PFCons.refuted_residual_vacuous). *)
Theorem partial_refuted_vacuous : forall F (R : PFOblig.Route F) st,
  PFOblig.SomeRefuted R st -> ~ exists w, PFOblig.Facts R st w /\ PFOblig.Residual R st w.
Proof. exact PFCons.refuted_residual_vacuous. Qed.

(* PF76: caveat 2: an Unknown verdict is not "unsafe": a sound verifier
   answers Unknown on a safe and on a violating member alike. *)
Theorem partial_unknown_not_unsafe :
  exists (F : PFDecide.Fam) (ver : PFDecide.Idx F -> PFVerdict.Verdict) (i j : PFDecide.Idx F),
    PFVerdict.VSound F ver /\ ver i = PFVerdict.VUnknown /\ ver j = PFVerdict.VUnknown /\
    PFDecide.FSafe F i /\ PFDecide.FViol F j.
Proof. exact PFVerdict.unknown_on_both. Qed.

(* ================================================================== *)
(* PF80. The five-dimension trusted base.                               *)

(* (1) logic system and proof kernel; (2) conceptual adequacy of the
   specification and the safety property; (3) semantic relation between
   model and implementation; (4) scope and reliability of external
   evidence; (5) deployment configuration, platform and environment. *)
Inductive Dim := DLogic | DAdequacy | DRefine | DEvidence | DDeploy.

Definition Dim_eq_dec (a b : Dim) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition dim_eqb (a b : Dim) : bool :=
  match a, b with
  | DLogic, DLogic | DAdequacy, DAdequacy | DRefine, DRefine | DEvidence, DEvidence | DDeploy, DDeploy => true
  | _, _ => false
  end.

Lemma dim_eqb_spec a b : dim_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.

(* Assumption kinds go to dimensions; explicit premises are external
   evidence.  No assumption id is of the adequacy dimension: adequacy is
   a separate certificate (PFCert.Adequate). *)
Definition dim_of_kind (k : Kind) : Dim :=
  match k with KLogic => DLogic | KPremise => DEvidence | KRefine => DRefine | KEnv => DDeploy end.

Theorem dim_of_kind_not_adequacy k : dim_of_kind k <> DAdequacy.
Proof. destruct k; discriminate. Qed.

(* The ids of a certificate that are not established: the residual and
   the trusted (Assumed, Supported) External ids. *)
Definition open_ids {den} (est : Statuses) (c : Cert den) : list nat :=
  residual (cert_state c) (hyps (ce_claim c)) ++ trusted est (cert_ext c).

Definition DimClosed {den} (kind : Kinds) (est : Statuses) (c : Cert den) (d : Dim) : Prop :=
  forall h, In h (open_ids est c) -> dim_of_kind (kind h) <> d.

Definition dim_closedb {den} (kind : Kinds) (est : Statuses) (c : Cert den) (d : Dim) : bool :=
  forallb (fun h => negb (dim_eqb (dim_of_kind (kind h)) d)) (open_ids est c).

Theorem dim_closedb_spec {den} kind est (c : Cert den) d : dim_closedb kind est c d = true <-> DimClosed kind est c d.
Proof.
  unfold dim_closedb, DimClosed. rewrite forallb_forall. split.
  - intros H h Hh E. specialize (H h Hh). rewrite E in H. destruct d; discriminate.
  - intros H h Hh. specialize (H h Hh). destruct (dim_eqb (dim_of_kind (kind h)) d) eqn:E; [|reflexivity].
    apply dim_eqb_spec in E. contradiction.
Qed.

(* The registered strength of each KRefine External id is at least the
   strength the claim needs. *)
Definition RefineStrong {den} (kind : Kinds) (str need : Strengths) (c : Cert den) : Prop :=
  forall h, In h (cert_ext c) -> kind h = KRefine -> str_le (need h) (str h) = true.

Definition refine_strongb {den} (kind : Kinds) (str need : Strengths) (c : Cert den) : bool :=
  forallb (fun h => negb (kind_eqb (kind h) KRefine) || str_le (need h) (str h)) (cert_ext c).

Theorem refine_strongb_spec {den} kind str need (c : Cert den) :
  refine_strongb kind str need c = true <-> RefineStrong kind str need c.
Proof.
  unfold refine_strongb, RefineStrong. rewrite forallb_forall. split.
  - intros H h Hh K. specialize (H h Hh). rewrite K in H. exact H.
  - intros H h Hh. destruct (kind_eqb (kind h) KRefine) eqn:K; [|reflexivity].
    apply kind_eqb_spec in K. simpl. apply H; assumption.
Qed.

(* Adequacy: a certificate [a] of the adequacy claim of [c] for [I] with
   nothing left open. *)
Definition AdeqClosed {den} (est : Statuses) (c a : Cert den) (I : cobj (ce_claim c) -> Prop) : Prop :=
  (exists ids k, ce_claim a = adeq_claim (ce_claim c) I ids k) /\ open_ids est a = [].

Definition Closed5 {den} (kind : Kinds) (est : Statuses) (str need : Strengths) (c a : Cert den)
    (I : cobj (ce_claim c) -> Prop) (d : Dim) : Prop :=
  match d with
  | DAdequacy => AdeqClosed est c a I
  | DRefine => DimClosed kind est c DRefine /\ RefineStrong kind str need c
  | _ => DimClosed kind est c d
  end.

Lemma open_nil_holds {den} est evp (c : Cert den) :
  EvAdequate den est evp -> EvHolds est evp (cert_ext c) -> CheckedOK den (ce_base c) ->
  open_ids est c = [] -> Holds (ce_claim c).
Proof.
  intros Ha He Hb E. apply app_eq_nil in E as [R T].
  apply (cert_hold c Hb R). apply (status_hold den est evp _ Ha He). rewrite T. intros h [].
Qed.

Lemma four_closed_open_nil {den} kind est str need (c a : Cert den) I :
  (forall d, d <> DAdequacy -> Closed5 kind est str need c a I d) -> open_ids est c = [].
Proof.
  intros H. destruct (open_ids est c) as [|h r] eqn:E; [reflexivity|exfalso].
  assert (Hh : In h (open_ids est c)) by (rewrite E; left; reflexivity).
  destruct (dim_of_kind (kind h)) eqn:D.
  - exact (H DLogic ltac:(discriminate) h Hh D).
  - exact (dim_of_kind_not_adequacy _ D).
  - exact (proj1 (H DRefine ltac:(discriminate)) h Hh D).
  - exact (H DEvidence ltac:(discriminate) h Hh D).
  - exact (H DDeploy ltac:(discriminate) h Hh D).
Qed.

(* PF80: all five dimensions closed give the intended property on the
   claim's scope.  The premises left are the kernel's (CheckedOK: the
   Checked entries are Rocq proofs) and the honesty of the registry
   (EvAdequate, EvHolds: Established evidence proves its id). *)
Theorem five_closed_intended {den} kind est evp str need (c a : Cert den) (I : cobj (ce_claim c) -> Prop) :
  EvAdequate den est evp -> EvHolds est evp (cert_ext c) -> EvHolds est evp (cert_ext a) ->
  CheckedOK den (ce_base c) -> CheckedOK den (ce_base a) ->
  (forall d, Closed5 kind est str need c a I d) ->
  forall x, InScope (cscope (ce_claim c)) x -> I x.
Proof.
  intros Ha He1 He2 Hb1 Hb2 H.
  pose proof (open_nil_holds est evp c Ha He1 Hb1 (four_closed_open_nil kind est str need c a I (fun d _ => H d))) as Hc.
  destruct (H DAdequacy) as ((ids & k & Ea) & Oa).
  pose proof (open_nil_holds est evp a Ha He2 Hb2 Oa) as Hadq. rewrite Ea in Hadq.
  apply (intended_holds _ I Hc), (proj1 (adeq_claim_holds _ I ids k)), Hadq.
Qed.

(* The separating instances. *)
Definition dim_kind (d : Dim) : Kind :=
  match d with DLogic => KLogic | DRefine => KRefine | DDeploy => KEnv | _ => KPremise end.
Definition dim_status (d : Dim) : EStatus := match d with DEvidence => Supported | _ => Assumed end.

Definition s5_den : Den := fun h => if Nat.eqb h 0 then False else True.
Definition s5_kind (d : Dim) : Kinds := fun h => if Nat.eqb h 0 then dim_kind d else KPremise.
Definition s5_est (d : Dim) : Statuses := fun h => if Nat.eqb h 0 then dim_status d else Established.
Definition s5_evp : nat -> Prop := fun _ => True.
Definition s5_str : Strengths := fun _ => SFull.

(* For a dimension of assumption ids: one External id of that dimension,
   not established, false; the goal is False. *)
Definition s5_claim : Claim := mkClaim unit (full_scope unit) (fun _ => False) [0] 1.
Lemma s5_valid : Valid s5_den s5_claim.
Proof. intros H. exfalso. exact (H 0 (or_introl eq_refl)). Qed.
Lemma s5_in : InScope (cscope s5_claim) tt.
Proof. split; [exact Logic.I|split; exact Logic.I]. Qed.
Definition s5_cert : Cert s5_den :=
  mkCert s5_den s5_claim [(0, External)] [] s5_valid (basicb_spec [(0, External)] eq_refl) Logic.I
    [tt] (Forall_cons _ s5_in (Forall_nil _)).

Definition s5_adq : Claim := adeq_claim s5_claim (fun _ => False) [] 2.
Lemma s5_adq_valid : Valid s5_den s5_adq.
Proof. intros _ x _ H. exact H. Qed.
Definition s5_adq_cert : Cert s5_den :=
  mkCert s5_den s5_adq [] [] s5_adq_valid (basicb_spec [] eq_refl) Logic.I [] (Forall_nil _).

(* For adequacy: a closed claim with goal True; its adequacy for False
   rests on an open id. *)
Definition a5_claim : Claim := mkClaim unit (full_scope unit) (fun _ => True) [] 1.
Lemma a5_valid : Valid s5_den a5_claim.
Proof. intros _ x _. exact Logic.I. Qed.
Definition a5_cert : Cert s5_den :=
  mkCert s5_den a5_claim [] [] a5_valid (basicb_spec [] eq_refl) Logic.I [tt]
    (Forall_cons _ (conj Logic.I (conj Logic.I Logic.I)) (Forall_nil _)).
Definition a5_adq : Claim := adeq_claim a5_claim (fun _ => False) [0] 2.
Lemma a5_adq_valid : Valid s5_den a5_adq.
Proof. intros H. exfalso. exact (H 0 (or_introl eq_refl)). Qed.
Definition a5_adq_cert : Cert s5_den :=
  mkCert s5_den a5_adq [] [] a5_adq_valid (basicb_spec [] eq_refl) Logic.I [] (Forall_nil _).

Ltac closed5_yes :=
  cbv [Closed5];
  first [ apply dim_closedb_spec; vm_compute; reflexivity
        | split; [apply dim_closedb_spec; vm_compute; reflexivity|apply refine_strongb_spec; vm_compute; reflexivity]
        | split; [eexists; eexists; reflexivity|vm_compute; reflexivity] ].

Lemma s5_checked (c : Cert s5_den) : ce_base c = [] \/ ce_base c = [(0, External)] -> CheckedOK s5_den (ce_base c).
Proof. intros [E|E] h; rewrite E; simpl; [intros X; discriminate X|]. destruct h; simpl; intros X; discriminate X. Qed.

Lemma s5_sep d : d <> DAdequacy ->
  EvAdequate s5_den (s5_est d) s5_evp /\ EvHolds (s5_est d) s5_evp (cert_ext s5_cert) /\
  EvHolds (s5_est d) s5_evp (cert_ext s5_adq_cert) /\
  CheckedOK s5_den (ce_base s5_cert) /\ CheckedOK s5_den (ce_base s5_adq_cert) /\
  (forall d', d' <> d -> Closed5 (s5_kind d) (s5_est d) s5_str s5_str s5_cert s5_adq_cert (fun _ => False) d') /\
  ~ Closed5 (s5_kind d) (s5_est d) s5_str s5_str s5_cert s5_adq_cert (fun _ => False) d /\
  NonVac (ce_claim s5_cert) /\ ~ (forall x, InScope (cscope (ce_claim s5_cert)) x -> False).
Proof.
  intros Hd. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - intros h E _. unfold s5_est in E. unfold s5_den. destruct (Nat.eqb h 0); [destruct d; discriminate|exact Logic.I].
  - intros h _ _. exact Logic.I.
  - intros h _ _. exact Logic.I.
  - apply s5_checked. right. reflexivity.
  - apply s5_checked. left. reflexivity.
  - intros d' Hne. destruct d, d'; try congruence; closed5_yes.
  - destruct d; try congruence; cbv [Closed5]; [intros X|intros [X _]|intros X|intros X];
      apply dim_closedb_spec in X; vm_compute in X; discriminate X.
  - exists tt. exact s5_in.
  - intros H. exact (H tt s5_in).
Qed.

Lemma a5_sep :
  EvAdequate s5_den (s5_est DLogic) s5_evp /\ EvHolds (s5_est DLogic) s5_evp (cert_ext a5_cert) /\
  EvHolds (s5_est DLogic) s5_evp (cert_ext a5_adq_cert) /\
  CheckedOK s5_den (ce_base a5_cert) /\ CheckedOK s5_den (ce_base a5_adq_cert) /\
  (forall d', d' <> DAdequacy ->
     Closed5 (s5_kind DLogic) (s5_est DLogic) s5_str s5_str a5_cert a5_adq_cert (fun _ => False) d') /\
  ~ Closed5 (s5_kind DLogic) (s5_est DLogic) s5_str s5_str a5_cert a5_adq_cert (fun _ => False) DAdequacy /\
  NonVac (ce_claim a5_cert) /\ ~ (forall x, InScope (cscope (ce_claim a5_cert)) x -> False).
Proof.
  assert (S : InScope (cscope (ce_claim a5_cert)) tt) by exact (conj Logic.I (conj Logic.I Logic.I)).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - intros h E _. unfold s5_est in E. unfold s5_den. destruct (Nat.eqb h 0); [discriminate|exact Logic.I].
  - intros h _ _. exact Logic.I.
  - intros h _ _. exact Logic.I.
  - apply s5_checked. left. reflexivity.
  - apply s5_checked. left. reflexivity.
  - intros d' Hne. destruct d'; try congruence; closed5_yes.
  - intros [_ X]. vm_compute in X. discriminate X.
  - exists tt. exact S.
  - intros H. exact (H tt S).
Qed.

(* PF80: each dimension can fail alone: the registry is adequate and its
   evidence holds, the Checked bases are true, the other four
   dimensions are closed, this one is not, the scope is not empty, and
   the intended property is false on it. *)
Theorem five_separation d :
  exists den kind est evp (c a : Cert den) (I : cobj (ce_claim c) -> Prop),
    EvAdequate den est evp /\ EvHolds est evp (cert_ext c) /\ EvHolds est evp (cert_ext a) /\
    CheckedOK den (ce_base c) /\ CheckedOK den (ce_base a) /\
    (forall d', d' <> d -> Closed5 kind est s5_str s5_str c a I d') /\
    ~ Closed5 kind est s5_str s5_str c a I d /\
    NonVac (ce_claim c) /\ ~ (forall x, InScope (cscope (ce_claim c)) x -> I x).
Proof.
  destruct (Dim_eq_dec d DAdequacy) as [->|Hd].
  - exists s5_den, (s5_kind DLogic), (s5_est DLogic), s5_evp, a5_cert, a5_adq_cert, (fun _ => False).
    exact a5_sep.
  - exists s5_den, (s5_kind d), (s5_est d), s5_evp, s5_cert, s5_adq_cert, (fun _ => False).
    exact (s5_sep d Hd).
Qed.

(* PF80: the same separations as already proved: the three kinds of
   PFAssure (logic, refinement, environment; level_separation), adequacy
   (PFCert.holds_not_intended), external evidence (PF71). *)
Theorem five_separation_reuse :
  (forall k, k = KLogic \/ k = KRefine \/ k = KEnv ->
     exists kind den c d, Valid den c /\ Sound den d /\ ~ closed_at kind d (hyps c) k /\
       (forall k', k' <> k -> closed_at kind d (hyps c) k') /\ ~ Holds c) /\
  (exists c (I : cobj c -> Prop),
     hyps c = [] /\ NonVac c /\ Holds c /\ ~ Adequate c I /\ ~ (forall x, InScope (cscope c) x -> I x)) /\
  (EvAdequate sne_den sne_est sne_evp /\ sne_evp 0 /\ sne_est 0 = Supported /\ ~ Holds (ce_claim sne_cert)).
Proof.
  split; [intros k _; apply level_separation|split; [exact holds_not_intended|]].
  destruct supported_not_established as (_ & E & Hv & Ha & _ & _ & _ & Hn). auto.
Qed.
