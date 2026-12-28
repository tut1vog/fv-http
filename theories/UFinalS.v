(** * SD-II-VI, F312 second part (file UFinalS): SD-TR's Safe controls on
      the final interface

    [UFinalR.dsafe_fsafe] reduces a final Safe to [UObsD.DSafe] and the
    other obligations.  Here those obligations are decided on a finite
    observation ([restb], [restb_ok]) and checked on SD-TR's runs.

    - [final_of s]: the final observation of an RT desk: [UObsD.obsD_of s],
      an empty length log (RT's proxy keeps every response field it does
      not drop, so no length is computed), and the termination flag of
      [TRConsumeHcc.rt_sealed]: the origin has shut ([x_shut]).
    - [clokb]: every relayed response kept or removed Content-Length and
      has its context (method of hop A's request, status) in the record;
      then no length conflict, no Unknown, and coverage ([clokb_ok]).
    - [norestb]: everything written on hop B was taken whole; with it, or
      with the termination flag, the rest is not a Gap ([norest_ok]).
    - [final_safe_by]: SD-TR's [Final ... VSafe] together with [restb]
      gives the final Safe.

    [safe_runs]: every Safe run of [TRVerdict.final_runs] is a final Safe.
    The termination flag is not needed by any of them ([norestb] holds);
    [UBoundOK.HBoundOK] holds on each by computation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn XOne XOneView XOneH1B XTwo XTwoHF
  RefH2Watch RefH2Run RTSys RTObs RTGen RTConv RTHops RTRight RTProxy RTAbort RTAbortObs RTAbortEx RTSettled RTCutEx RTOver RTOverEx SpRun TRObs TRMach TRRun TRSettle TRSource TREx TRHcc TRBegun TRVerdict XOneDec.
From FvHttp Require RTEx RTRightEx TREx H1Ser UCand2 UConvR3 UObsC UObsD UV02T UTargetRT UBoundOK UConsume UFinalI UFinalR.
Import ListNotations.

Set Default Goal Selector "!".

Local Notation cut c := (UObsD.od_cut (UObsC.oc_obs c)).

Definition relays (c : UObsC.obsC) :=
  flat_map (fun y => flat_map (fun p => match p with
     | (j, Relayed i) => if iid_dec j (wi y) then
         map (fun x => (y, x)) (filter (fun x => match rs x with Some i' => if iid_dec i' i then true else false | None => false end) (r (rsp (ob UV02T.J21q (cut c)))))
       else []
     | _ => [] end) (fr (cut c))) (w (rsp (oa UV02T.J21q (cut c)))).

Lemma relays_in c y x : UObsC.RelayAt c y x -> In (y, x) (relays c).
Proof.
  intros (Iy & i & If & Ix & Rs). apply in_flat_map. exists y. split; [exact Iy|]. apply in_flat_map. exists (wi y, Relayed i). split; [exact If|].
  cbn. destruct (iid_dec (wi y) (wi y)) as [_|N]; [|contradiction]. apply in_map. apply filter_In. split; [exact Ix|]. rewrite Rs. destruct (iid_dec i i); [reflexivity|contradiction].
Qed.

Definition list_nil {A} (l : list A) : bool := match l with [] => true | _ => false end.

(** Content-Length kept or removed: COK whatever the context. *)
Definition clfix (y : @wrec view1) (x : @rrec hv) : bool :=
  match v1of (rv x), vf (wv y), vc (wv y) with
  | Some v, Some fs', Some _ =>
      match vf v with
      | Some fs => UConvR3.list_eqb (field_values UObsC.cl_name fs') (field_values UObsC.cl_name fs) || list_nil (field_values UObsC.cl_name fs')
      | None => false
      end
  | _, _, _ => false
  end.

Lemma clfix_ok c y x m st : clfix y x = true -> UObsC.judge_at c y x m st = UConvR3.COK.
Proof.
  unfold clfix, UObsC.judge_at. destruct (v1of (rv x)) as [v|]; [|discriminate]. destruct (vf (wv y)) as [fs'|]; [|discriminate]. destruct (vc (wv y)) as [b|]; [|discriminate].
  destruct (vf v) as [fs|]; [|discriminate]. unfold UConvR3.cl_judge. intros H. apply orb_true_iff in H as [H|H]; [rewrite H; reflexivity|].
  destruct (UConvR3.list_eqb _ _); [reflexivity|]. destruct (field_values UObsC.cl_name fs'); [reflexivity|discriminate].
Qed.

Definition find_st (b : bytes) : option nat := find (fun n => bytes_eqb (H1Ser.dec n) b) (seq 0 1000).

Definition ctx_of (c : UObsC.obsC) (y : @wrec view1) : option (bytes * nat) :=
  match wk y with
  | Some kA =>
      match find (fun q => match rk q, vm (rv q) with Some k, Some _ => Nat.eqb k kA | _, _ => false end) (r (rqs (oa UV02T.J21q (cut c)))) with
      | Some q => match vm (rv q), vm (wv y) with
                  | Some m, Some sb => match find_st sb with Some st => Some (m, st) | None => None end
                  | _, _ => None end
      | None => None
      end
  | None => None
  end.

Lemma ctx_ok c y x m st : ctx_of c y = Some (m, st) -> UObsC.RelayAt c y x -> UObsC.CLAt c y x m st.
Proof.
  unfold ctx_of. intros E (Iy & R). split; [exact Iy|]. split; [exact R|].
  destruct (wk y) as [kA|]; [|discriminate]. destruct (find _ _) as [q|] eqn:F; [|discriminate]. apply find_some in F as (Iq & Fq).
  destruct (vm (rv q)) as [m'|] eqn:Mq; [|discriminate]. destruct (vm (wv y)) as [sb|] eqn:Sy; [|discriminate]. destruct (find_st sb) as [st'|] eqn:Fs; [|discriminate].
  injection E as <- <-. destruct (rk q) as [k|] eqn:Kq; [|discriminate]. apply Nat.eqb_eq in Fq. subst k.
  split; [exists kA, q; repeat split; assumption|]. unfold find_st in Fs. apply find_some in Fs as (_ & B). apply bytes_eqb_eq in B. now subst sb.
Qed.

Definition clokb c : bool := forallb (fun p => clfix (fst p) (snd p) && match ctx_of c (fst p) with Some _ => true | None => false end) (relays c).

Theorem clokb_ok c : clokb c = true -> ~ UObsC.CLConf c /\ ~ UObsC.CLUnk c /\ UObsC.CLCover c.
Proof.
  unfold clokb. rewrite forallb_forall. intros H.
  assert (K : forall y x, UObsC.RelayAt c y x -> clfix y x = true /\ exists m st, ctx_of c y = Some (m, st)).
  { intros y x R. apply relays_in in R. apply H in R. cbn in R. apply andb_true_iff in R as [A B]. split; [exact A|].
    destruct (ctx_of c y) as [[m st]|]; [exists m, st; reflexivity|discriminate]. }
  split; [|split].
  - intros (y & x & m & st & (Iy & R & _) & J). destruct (K y x (conj Iy R)) as [F _]. rewrite (clfix_ok c y x m st F) in J. discriminate.
  - intros (y & x & m & st & (Iy & R & _) & J). destruct (K y x (conj Iy R)) as [F _]. rewrite (clfix_ok c y x m st F) in J. discriminate.
  - intros y x R. destruct (K y x R) as [_ (m & st & E)]. exists m, st. exact (ctx_ok c y x m st E R).
Qed.

Definition norestb (o : hobs) : bool :=
  forallb (fun y => existsb (fun x => Nat.eqb (fst (bsp x)) (fst (bsp y)) && Nat.eqb (snd (bsp x)) (snd (bsp y))) (br (hq o))) (bw (hq o)).

Lemma norest_ok o s : norestb o || s = true -> ~ UConsume.HRestGap (UConsume.Sealed o s).
Proof.
  intros H (_ & (y & Iy & N) & Ns). apply orb_true_iff in H as [H|H]; [|exact (Ns H)].
  unfold norestb in H. rewrite forallb_forall in H. apply H in Iy. apply existsb_exists in Iy as (x & Ix & E). apply andb_true_iff in E as [E1 E2].
  apply Nat.eqb_eq in E1, E2. apply N. exists x. split; [exact Ix|]. destruct (bsp x), (bsp y). cbn in *. congruence.
Qed.

Lemma evbound_nil o : UObsC.EvBound (UObsC.ObsC o []).
Proof. split; [constructor|intros i n []]. Qed.

Definition final_of (s : desk) : UFinalI.obsF := UFinalI.ObsF (UObsC.ObsC (UObsD.obsD_of s) []) (x_shut (k_x s)) false.

Definition restb (s : desk) : bool :=
  let c := UObsC.ObsC (UObsD.obsD_of s) [] in
  clokb c && fullsb UTargetRT.fullb2 (rqs (ta (cut c))) && fullsb UTargetRT.fullb2 (rsp (ta (cut c))) && UBoundOK.hboundb (tb (cut c)) && (norestb (tb (cut c)) || x_shut (k_x s)).

Theorem restb_safe s : UObsD.DSafe (UObsD.obsD_of s) -> restb s = true -> UFinalI.FSafe (final_of s).
Proof.
  unfold restb. intros D H. apply andb_true_iff in H as [H R]. apply andb_true_iff in H as [H B]. apply andb_true_iff in H as [H Tr]. apply andb_true_iff in H as [C Tq].
  destruct (clokb_ok _ C) as (Nc & Nu & Cv). apply UFinalR.dsafe_fsafe; try assumption.
  - apply evbound_nil.
  - exact (fullsb_ok UTargetRT.vfull2 UTargetRT.fullb2 UTargetRT.fullb2_ok _ Tq).
  - exact (fullsb_ok UTargetRT.vfull2 UTargetRT.fullb2 UTargetRT.fullb2_ok _ Tr).
  - now apply UBoundOK.hboundb_ok.
  - now apply norest_ok.
Qed.

Definition rest_run jobs ps ls : bool := match end_of jobs ps ls with Some s => restb s | None => false end.

Theorem final_safe_by jobs ps ls : Final jobs ps ls VSafe -> rest_run jobs ps ls = true ->
  exists s, end_of jobs ps ls = Some s /\ UFinalI.FSafe (final_of s).
Proof.
  intros (_ & s & E & D) R. unfold rest_run in R. rewrite E in R. exists s. split; [exact E|exact (restb_safe s D R)].
Qed.

Local Abbreviation one := RTRightEx.one.
Local Abbreviation post := RTRightEx.post.

Local Notation FS jobs ps ls := (exists s, end_of jobs ps ls = Some s /\ UFinalI.FSafe (final_of s)).

(** Every Safe run of [TRVerdict.final_runs] is a final Safe. *)
Theorem safe_runs :
  FS RTEx.twice half_right [] /\ FS RTEx.twice crossed_unsent [] /\ FS post cancel_half [] /\ FS one cancel_unsent [1] /\
  FS one cancel_reading [] /\ FS one closed_untaken [] /\ FS RTEx.twice right_two [] /\
  FS one cancel_sent [] /\ FS one cancel_settled [] /\ FS one cancel_late [] /\
  FS one closed_early [] /\ FS one closed_reset [] /\ FS one closed_half [].
Proof.
  destruct final_runs as ((A1 & _ & _ & _ & A5 & A6 & _ & A8 & _ & A10 & A11) & B1 & _ & _ & _ & B5 & B6 & B7 & B8 & B9 & B10).
  repeat match goal with |- _ /\ _ => split end; (apply final_safe_by; [assumption|vm_compute; reflexivity]).
Qed.

(** Two of them leave a request written on hop B untaken and rely on the
    origin's shut as termination evidence: the rest is not a Gap because
    the flag is set. *)
Theorem sealed_rest : (exists s, end_of one closed_untaken [] = Some s /\ norestb (tb (UObsD.od_cut (UObsD.obsD_of s))) = false /\ x_shut (k_x s) = true) /\
  (exists s, end_of one closed_half [] = Some s /\ norestb (tb (UObsD.od_cut (UObsD.obsD_of s))) = false /\ x_shut (k_x s) = true).
Proof. split; eexists; (split; [vm_compute; reflexivity|split; vm_compute; reflexivity]). Qed.

(** What the earlier [fd_targets] (one-hop [Complete] on hop A) did: a
    run where the client reset its streams before any response was
    written has no complete hop-A response record, so it was a Gap
    although SD-TR judges it Safe and [DDone] holds. *)
Theorem abandoned_incomplete : exists s, end_of RTEx.twice half_right [] = Some s /\
  UFinalI.FSafe (final_of s) /\ ~ Complete UTargetRT.vfull2 final1 (ta (UObsD.od_cut (UObsD.obsD_of s))).
Proof.
  destruct safe_runs as ((s & E & F) & _). exists s. split; [exact E|]. split; [exact F|].
  assert (K : match end_of RTEx.twice half_right [] with Some s => wc (rsp (ta (UObsD.od_cut (UObsD.obsD_of s)))) | None => true end = false) by (vm_compute; reflexivity).
  rewrite E in K. intros ((_ & _ & (W & _) & _) & _). congruence.
Qed.

(** ** SD-TR's Viol runs: misdelivery, the attribution kind *)
Theorem final_viol_by jobs ps ls : Final jobs ps ls VViol -> names_run jobs ps ls = true ->
  exists s, end_of jobs ps ls = Some s /\ UFinalI.FViol (final_of s) /\ UFinalI.FConfA (final_of s).
Proof.
  intros ((e & E & D & _ & _) & s & E' & Dv) Na. exists s. split; [exact E'|].
  rewrite E in E'. injection E' as Es. subst s.
  unfold names_run in Na. rewrite E in Na. apply namesb_ok in Na.
  pose proof (proj1 (dviol_iff _ _ D Na) Dv) as M. exact (UFinalR.dmis_fviol _ _ _ (proj1 Dv) M).
Qed.

Local Notation FV jobs ps ls := (exists s, end_of jobs ps ls = Some s /\ UFinalI.FViol (final_of s) /\ UFinalI.FConfA (final_of s)).
Theorem viol_runs : FV RTEx.twice half_wrong [] /\ FV RTEx.twice begun_wrong [] /\ FV RTEx.twice crossed_two [] /\ FV RTEx.twice doubled_two [] /\ FV RTEx.twice misrouted [].
Proof.
  destruct final_runs as ((_ & A2 & A3 & _) & _ & B2 & B3 & B4 & _).
  repeat match goal with |- _ /\ _ => split end; (apply final_viol_by; [assumption|vm_compute; reflexivity]).
Qed.

(** ** SD-TR's Gap runs stay Gap: no conflict is added, the settling is
    still missing. *)
Definition gap_run jobs ps ls : bool := match end_of jobs ps ls with
  | Some s => clokb (UObsC.ObsC (UObsD.obsD_of s) []) && UBoundOK.hboundb (tb (UObsD.od_cut (UObsD.obsD_of s))) | None => false end.

Theorem final_gap_by jobs ps ls : Final jobs ps ls VGap -> gap_run jobs ps ls = true -> exists s, end_of jobs ps ls = Some s /\ UFinalI.FGap (final_of s).
Proof.
  intros (_ & s & E & (V & N & Nd)) G. exists s. split; [exact E|]. unfold gap_run in G. rewrite E in G. apply andb_true_iff in G as [C B].
  destruct (clokb_ok _ C) as (Nc & _ & _). apply UBoundOK.hboundb_ok in B.
  split; [split; [exact V|apply evbound_nil]|split].
  - pose proof (UFinalI.convr_q (UObsD.od_cut (UObsD.obsD_of s))) as Q. assert (Lf : false = true -> False) by discriminate.
    revert N Nc B Q Lf. unfold UFinalI.FConf, UFinalI.FConfA, UFinalI.FConfT, UFinalI.FConfH, UFinalI.FConfB, UObsD.DConf, UCand2.TConflictV. cbn. tauto.
  - intros Dn. exact (Nd (UFinalI.fd_settled _ Dn)).
Qed.

Local Notation FG jobs ps ls := (exists s, end_of jobs ps ls = Some s /\ UFinalI.FGap (final_of s)).
Theorem gap_runs : FG RTEx.twice right_begun [] /\ FG post (firstn 5 cancel_half) [] /\ FG one cancel_unsent [].
Proof.
  destruct final_runs as ((_ & _ & _ & A4 & _ & _ & A7 & _ & A9 & _) & _).
  repeat match goal with |- _ /\ _ => split end; (apply final_gap_by; [assumption|vm_compute; reflexivity]).
Qed.
