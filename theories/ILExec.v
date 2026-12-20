(** * IL161–IL170 (file ILExec): interoperability languages and the ES execution semantics

    The IL results are about one write and every suffix, read by a
    back end [ReqFwd.backend] (bytes to an optional method, target,
    content and remainder).  The ES results are about runs: a front end
    writes, bytes are delivered, a back end [CompStream.mreader] reads
    what has arrived, waits, refuses, or commits a request and maybe
    closes; attempts, logical requests and retries sit on top
    ([CompTrace], [ESRetryConc], [ESObs], [ESObsDec]).  This file
    connects the two without a second execution semantics: everything
    on the ES side is an existing definition or theorem, instantiated at
    [A := byte], [W := qwrite], [wb := qw_bytes], [view := qw_view],
    [R := eq] and a write class [P] that is an IL language.

    - IL161 audit.  An ES reader answers [MAcc q r c], [MRej] or
      [MMore]; an IL back end answers [Some (m, t, b, r)] or [None].
      The existing embedding [ReqFwd.be_mr] sends [None] to [MRej] and
      sets [c := false]: on the empty input [be_mr (be_spec q)] refuses
      where [CompInst.spec_view_mr q] waits ([be_mr_audit]).
    - IL162 two projections from ES readers to IL back ends: [pkeep]
      keeps the remainder and forgets the close flag; [pclose] reads a
      close as "nothing remains" (the IL's [r = []]).  Both send [MRej]
      and [MMore] to [None].  [pkeep (spec_view_mr q)] is [be_spec q]
      pointwise ([keep_spec]); [be_mr (pkeep mr)] is [mr] with the close
      flag cleared and waiting turned into refusal ([be_mr_keep]).  What
      is forgotten matters for execution: [proj_exec_split] gives two
      readers with the same projection whose first read on an empty
      connection closes it in one case and waits in the other.
    - IL163 writes and observation.  The carrier of a list of writes is
      [ReqFwd.qstream] ([carrier_qstream]); the full-request readers of
      [InstH1] ([R := req_sim]) project to the IL observation
      ([vmap], [faithful_vmap]); the converse fails ([vmap_not_lift]:
      a reader that gets the version wrong is faithful on the
      observation and on no [qw_ok] write in full).
    - IL164 acceptance.  [ILs] (hence [ILp]) under [pkeep] or [pclose]
      gives [ESObsDec.AccAll] ([strong_accall], [strong_accall_close],
      [fam_accall]).  [AccAll] is strictly weaker: it is about the bare
      write only ([accall_not_strong]: a faithful reader that accepts
      the bare write and refuses it followed by anything).
    - IL165–IL166 the exact bridge.  The ES contract of [ESObsDec]'s
      [Contract3] ([faithful_tr], [accept_stable], [AccAll]) is
      equivalent to IL persistence under [pkeep] plus stability
      ([es_contract_iff], family form [fam_es_contract]); so [ILp] is the
      greatest write class on which the ES contract holds
      ([es_contract_greatest]).  At the weak layer, [faithful_tr] is
      equivalent to [WF], [ILw] under [pclose] and [CloseOK], an honest
      close flag ([faithful_iff_weak]); [CloseOK] is needed even for
      [ILs] ([drain_strong_not_faithful]).  From the contract back:
      [es_contract_strong_close].
    - IL167 execution.  Under IL persistence and stability every
      reachable trace state has the prefix and boundary invariants
      ([il_trace_safe]; weak form [il_trace_safe_w]), the ES observation
      level [O2] has an exact executable retry policy ([il_exec_o2]),
      and AMO-sound policies stay inside [SafeRetry] ([il_amo_safe]).
      Instance: the RFC profiles on [qw_ok], re-derived from
      [ILCore.ok_pers_spec] ([spec_il_trace]).
    - IL168 closing.  [pclose]-persistence is [pkeep]-persistence plus
      no close before more bytes ([pers_close_iff]).  [mr_cl q] is the
      RFC reader that always closes: it satisfies the ES contract on
      [qw_ok] and the IL [ILp] under [pkeep], yet in every run it
      commits at most one request ([cl_at_most_one]), while
      [ILCore.ilp_exact] says every forwarded request is read; no
      [qw_ok] write is [pclose]-persistent for it ([cl_not_pers_close]).
    - IL169 assumption audit ([assumption_audit]): stability is not
      implied by IL persistence ([unstable_pers]); [CloseOK] is needed
      ([drain_strong_not_faithful]); [AccAll] does not give [ILs]
      ([accall_not_strong]); a faithful stable reader can satisfy no
      acceptance at all ([rej_faithful_stable]); [pkeep] persistence
      does not give continued reading ([cl_at_most_one]).
    - IL170 [exec_closure] collects the bridge.

    Language compatibility (the IL languages) and execution integrity
    (the ES invariants and retry safety) are kept apart: the second
    follows from the first only with [accept_stable] and, at the weak
    layer, [CloseOK]; continued reading needs in addition no close.

    Model only: nothing is run against an implementation. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun ReqFwd CompSpec CompStream CompRefine CompTrace CompInst InstH1.
From FvHttp Require Import ESObs ESObsDec.
From FvHttp Require Import ILCore ILProfile.
Import ListNotations.

Abbreviation V := (bytes * bytes * bytes)%type.
Definition mrd := mreader V byte.

(** ** IL162: projections *)

Definition pkeep (mr : mrd) : backend := fun x =>
  match mr x with MAcc (m, t, b) r _ => Some (m, t, b, r) | _ => None end.

Definition pclose (mr : mrd) : backend := fun x =>
  match mr x with MAcc (m, t, b) r c => Some (m, t, b, if c then [] else r) | _ => None end.

Definition fkeep {I : Type} (mrs : I -> mrd) : family := mkFam I (fun i => pkeep (mrs i)).
Definition fclose {I : Type} (mrs : I -> mrd) : family := mkFam I (fun i => pclose (mrs i)).

(** What [be_mr] keeps of a reader: no close, no wait. *)
Definition norm (mr : mrd) : mrd := fun x =>
  match mr x with MAcc q r _ => MAcc q r false | _ => MRej end.

Theorem keep_spec q x : pkeep (spec_view_mr q) x = be_spec q x.
Proof. unfold pkeep, spec_view_mr, be_spec. destruct (spec q x); reflexivity. Qed.

Theorem keep_be be x : pkeep (be_mr be) x = be x.
Proof. unfold pkeep, be_mr. destruct (be x) as [[[[m t] b] r]|]; reflexivity. Qed.

Theorem be_mr_keep mr x : be_mr (pkeep mr) x = norm mr x.
Proof. unfold be_mr, pkeep, norm. destruct (mr x) as [[[m t] b] r c| |]; reflexivity. Qed.

Theorem keep_norm mr x : pkeep (norm mr) x = pkeep mr x.
Proof. unfold pkeep, norm. destruct (mr x) as [[[m t] b] r c| |]; reflexivity. Qed.

Lemma keep_none mr x : pkeep mr x = None <-> forall q r c, mr x <> MAcc q r c.
Proof.
  unfold pkeep. destruct (mr x) as [[[m t] b] r c| |]; split; try discriminate; try (intros; discriminate).
  - intros H. exfalso. exact (H _ _ _ eq_refl).
  - reflexivity.
  - reflexivity.
Qed.

Lemma close_none mr x : pclose mr x = None <-> pkeep mr x = None.
Proof. unfold pclose, pkeep. destruct (mr x) as [[[m t] b] r c| |]; split; intros H; try discriminate; reflexivity. Qed.

(** ** IL161: the existing embedding refuses where the parser waits *)

Lemma avail_init : CompTrace.avail byte qwrite V qw_bytes (CompTrace.init byte qwrite V) = [].
Proof. reflexivity. Qed.

Theorem be_mr_audit q :
  be_spec q [] = None /\ be_mr (be_spec q) [] = MRej /\ spec_view_mr q [] = MMore /\
  pkeep (be_mr (be_spec q)) [] = pkeep (spec_view_mr q) [].
Proof.
  unfold be_mr, be_spec, spec_view_mr, pkeep. rewrite spec_nil. repeat split; reflexivity.
Qed.

(** Same projection, different runs: on an empty connection the first
    read closes it under [be_mr (be_spec q)] and changes nothing under
    [spec_view_mr q]. *)
Theorem proj_exec_split q P :
  (forall x, pkeep (be_mr (be_spec q)) x = pkeep (norm (spec_view_mr q)) x) /\
  (forall s, CompTrace.Step byte qwrite V qw_bytes P (be_mr (be_spec q)) (CompTrace.init _ _ _) (ERead qwrite) s ->
     s_bclosed _ _ _ s = true) /\
  (forall s, CompTrace.Step byte qwrite V qw_bytes P (spec_view_mr q) (CompTrace.init _ _ _) (ERead qwrite) s ->
     s = CompTrace.init _ _ _).
Proof.
  destruct (be_mr_audit q) as (_ & Hr & Hm & _). split; [|split].
  - intros x. rewrite keep_be, keep_norm, keep_spec. reflexivity.
  - intros s St. inversion St as [| |s0 d| s0 q0 r0 c0 B E| s0 B E| s0| s0 B E]; subst.
    + rewrite avail_init, Hr in E. discriminate E.
    + reflexivity.
    + rewrite avail_init, Hr in E. discriminate E.
  - intros s St. inversion St as [| |s0 d| s0 q0 r0 c0 B E| s0 B E| s0| s0 B E]; subst.
    + rewrite avail_init, Hm in E. discriminate E.
    + rewrite avail_init, Hm in E. discriminate E.
    + reflexivity.
Qed.

(** ** IL163: writes and observation *)

Theorem carrier_qstream ws : carrier qw_bytes ws = qstream ws.
Proof. reflexivity. Qed.

Definition rview (r : request) : V := (req_method r, req_target r, req_body r).

Theorem full_view w : rview (qw_full w) = qw_view w.
Proof. reflexivity. Qed.

Definition vmap (mr : mreader request byte) : mrd := fun x =>
  match mr x with MAcc r rest c => MAcc (rview r) rest c | MRej => MRej | MMore => MMore end.

Theorem vmap_spec q x : vmap (spec_full_mr q) x = spec_view_mr q x.
Proof. unfold vmap, spec_full_mr, spec_view_mr. destruct (spec q x); reflexivity. Qed.

Lemma req_sim_view r r' : req_sim r r' -> rview r = rview r'.
Proof. intros (Hm & Ht & _ & _ & Hb & _). unfold rview. rewrite Hm, Ht, Hb. reflexivity. Qed.

Theorem faithful_vmap P mr :
  faithful_tr qw_bytes qw_full req_sim P mr -> faithful_tr qw_bytes qw_view eq P (vmap mr).
Proof.
  intros [Hn Hf]. split.
  - intros v r c E. unfold vmap in E. destruct (mr []) as [r0 rest c0| |] eqn:E0; try discriminate E.
    exact (Hn _ _ _ eq_refl).
  - intros w y v r c Hw E. unfold vmap in E. destruct (mr (qw_bytes w ++ y)) as [r0 rest c0| |] eqn:E0; try discriminate E.
    injection E as <- <- <-. destruct (Hf w y r0 rest c0 Hw E0) as [S Hr]. split; [|exact Hr].
    rewrite (req_sim_view _ _ S). reflexivity.
Qed.

(** The converse fails: a reader that reports version 0.9 is faithful
    on the observation and on no [qw_ok] write in full. *)
Definition bad_full (q : Profile) : mreader request byte := fun x =>
  match spec_full_mr q x with
  | MAcc r rest c => MAcc (mkRequest (req_method r) (req_target r) (0, 9) (req_fields r) (req_body r) (req_trailers r)) rest c
  | o => o
  end.

Theorem vmap_not_lift q :
  faithful_tr qw_bytes qw_view eq qw_ok (vmap (bad_full q)) /\
  forall w, qw_ok w -> ~ faithful_tr qw_bytes qw_full req_sim (fun w' => w' = w) (bad_full q).
Proof.
  split.
  - assert (E : forall x, vmap (bad_full q) x = vmap (spec_full_mr q) x).
    { intros x. unfold vmap, bad_full. destruct (spec_full_mr q x); reflexivity. }
    destruct (faithful_vmap _ _ (spec_full_tr q)) as [Hn Hf]. split.
    + intros v r c. rewrite E. apply Hn.
    + intros w y v r c Hw. rewrite E. apply Hf, Hw.
  - intros [hx m t fs fr body] (Hx & Hok & Hfr) [_ Hf].
    destruct (qser_all_profiles q hx m t fs fr body [] Hx Hok Hfr) as (r' & c' & E & _).
    assert (B : bad_full q (qw_bytes (mkQw hx m t fs fr body) ++ [])
               = MAcc (mkRequest (req_method r') (req_target r') (0, 9) (req_fields r') (req_body r') (req_trailers r')) [] c').
    { unfold bad_full, spec_full_mr, qw_bytes. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body]. rewrite E. reflexivity. }
    destruct (Hf _ [] _ _ _ eq_refl B) as ((_ & _ & Hv & _) & _). discriminate Hv.
Qed.

(** ** IL164: acceptance *)

Definition AccA (L : lang) (mr : mrd) : Prop := AccAll byte qwrite V qw_bytes L mr.

Lemma acc_of_keep mr x : pkeep mr x <> None -> exists q r c, mr x = MAcc q r c.
Proof. unfold pkeep. destruct (mr x) as [q r c| |]; [eauto|intros H; contradiction H; reflexivity..]. Qed.

Theorem strong_accall L mr : sub L (ILs (fone (pkeep mr))) -> AccA L mr.
Proof.
  intros H w Lw. destruct (H w Lw tt) as [_ Ha]. specialize (Ha []). rewrite app_nil_r in Ha.
  exact (acc_of_keep mr _ Ha).
Qed.

Theorem strong_accall_close L mr : sub L (ILs (fone (pclose mr))) -> AccA L mr.
Proof.
  intros H w Lw. destruct (H w Lw tt) as [_ Ha]. specialize (Ha []). rewrite app_nil_r in Ha.
  apply acc_of_keep. intros E. apply Ha. apply close_none, E.
Qed.

Theorem fam_accall {I : Type} (mrs : I -> mrd) L : sub L (ILs (fkeep mrs)) -> forall i, AccA L (mrs i).
Proof. intros H i. apply strong_accall. intros w Lw []. exact (H w Lw i). Qed.

Theorem pers_accall L mr : sub L (ILp (fone (pkeep mr))) -> AccA L mr.
Proof. intros H. apply strong_accall. intros w Lw. apply ILp_ILs, H, Lw. Qed.

(** A write to test the witnesses on. *)
Definition w0 : qwrite := w_empty.

Lemma w0_len : 2 <= length (qw_bytes w0).
Proof. vm_compute. lia. Qed.

Lemma w0_ne : qw_bytes w0 <> [].
Proof. intros E. pose proof w0_len as L. rewrite E in L. cbn in L. lia. Qed.

Definition L0 : lang := fun w => w = w0.

Lemma bytes_eqb_refl u : bytes_eqb u u = true.
Proof. apply bytes_eqb_eq. reflexivity. Qed.

(** Accept the bare write, refuse anything else. *)
Definition mr_bare : mrd := fun x => if bytes_eqb x (qw_bytes w0) then MAcc (qw_view w0) [] false else MRej.

Lemma bare_eq x q r c : mr_bare x = MAcc q r c -> x = qw_bytes w0 /\ q = qw_view w0 /\ r = [] /\ c = false.
Proof.
  unfold mr_bare. destruct (bytes_eqb x (qw_bytes w0)) eqn:E; [|discriminate].
  apply bytes_eqb_eq in E. intros H. injection H as <- <- <-. auto.
Qed.

Lemma app_eq_self (u y : bytes) : u ++ y = u -> y = [].
Proof. intros E. apply (f_equal (@length byte)) in E. rewrite length_app in E. destruct y; [reflexivity|cbn in E; lia]. Qed.

Theorem accall_not_strong :
  faithful_tr qw_bytes qw_view eq L0 mr_bare /\ AccA L0 mr_bare /\
  ~ sub L0 (ILs (fone (pkeep mr_bare))) /\ ~ accept_stable mr_bare.
Proof.
  assert (A0 : mr_bare (qw_bytes w0) = MAcc (qw_view w0) [] false) by (unfold mr_bare; rewrite bytes_eqb_refl; reflexivity).
  assert (R1 : mr_bare (qw_bytes w0 ++ [x00]) = MRej).
  { unfold mr_bare. destruct (bytes_eqb (qw_bytes w0 ++ [x00]) (qw_bytes w0)) eqn:E; [|reflexivity].
    apply bytes_eqb_eq, app_eq_self in E. discriminate E. }
  split; [split|split; [|split]].
  - intros q r c E. destruct (bare_eq _ _ _ _ E) as (Ex & _). exact (w0_ne (eq_sym Ex)).
  - intros w y q r c -> E. destruct (bare_eq _ _ _ _ E) as (Ex & -> & -> & _).
    apply app_eq_self in Ex. subst y. auto.
  - intros w ->. exists (qw_view w0), [], false. exact A0.
  - intros H. destruct (H w0 eq_refl tt) as [_ Ha]. apply (Ha [x00]). change (pkeep mr_bare (qw_bytes w0 ++ [x00]) = None). unfold pkeep. rewrite R1. reflexivity.
  - intros H. specialize (H _ [x00] _ _ _ A0). rewrite R1 in H. discriminate H.
Qed.

(** ** IL165–IL166: the exact bridge *)

Definition ESContract (L : lang) (mr : mrd) : Prop :=
  faithful_tr qw_bytes qw_view eq L mr /\ accept_stable mr /\ AccA L mr.

Lemma keep_some mr x m t b r : pkeep mr x = Some (m, t, b, r) -> exists c, mr x = MAcc (m, t, b) r c.
Proof.
  unfold pkeep. destruct (mr x) as [[[m' t'] b'] r' c| |]; try discriminate.
  intros H. injection H as <- <- <- <-. eauto.
Qed.

Theorem es_contract_iff L mr :
  ESContract L mr <-> CompatP L (fone (pkeep mr)) /\ accept_stable mr.
Proof.
  split.
  - intros ([Hn Hf] & Hs & Ha). split; [split|exact Hs].
    + intros []. apply keep_none. exact Hn.
    + intros [] w y Lw. change (rcv (fone (pkeep mr)) tt) with (pkeep mr).
      destruct (Ha w Lw) as (q & r0 & c & E).
      assert (E' : mr (qw_bytes w ++ []) = MAcc q r0 c) by (rewrite app_nil_r; exact E).
      destruct (Hf w [] q r0 c Lw E') as [-> Hr].
      assert (R0 : r0 = []) by (destruct Hr as [->|(_ & y1 & Ey)]; [reflexivity|symmetry in Ey; apply app_eq_nil in Ey; apply Ey]).
      subst r0. pose proof (Hs _ y _ _ _ E) as Ey. cbn [app] in Ey.
      unfold pkeep. rewrite Ey. reflexivity.
  - intros ([Hn Hp] & Hs). split; [split|split; [exact Hs|]].
    + apply keep_none, (Hn tt).
    + intros w y q r c Lw E. specialize (Hp tt w y Lw). change (rcv (fone (pkeep mr)) tt) with (pkeep mr) in Hp.
      unfold pkeep in Hp. rewrite E in Hp. destruct q as [[m t] b]. injection Hp as -> -> -> ->. auto.
    + intros w Lw. specialize (Hp tt w [] Lw). change (rcv (fone (pkeep mr)) tt) with (pkeep mr) in Hp.
      rewrite app_nil_r in Hp. destruct (keep_some _ _ _ _ _ _ Hp) as (c & E). eauto.
Qed.

Theorem es_contract_greatest L mr :
  ESContract L mr <-> WF (fone (pkeep mr)) /\ accept_stable mr /\ sub L (ILp (fone (pkeep mr))).
Proof.
  rewrite es_contract_iff, compatP_iff. tauto.
Qed.

Theorem fam_es_contract {I : Type} (mrs : I -> mrd) L :
  (forall i, ESContract L (mrs i)) <-> CompatP L (fkeep mrs) /\ forall i, accept_stable (mrs i).
Proof.
  split.
  - intros H. split; [split|intros i; exact (proj1 (proj2 (H i)))].
    + intros i. destruct (proj1 (es_contract_iff L (mrs i)) (H i)) as ([Hn _] & _). exact (Hn tt).
    + intros i w y Lw. destruct (proj1 (es_contract_iff L (mrs i)) (H i)) as ([_ Hp] & _). exact (Hp tt w y Lw).
  - intros ([Hn Hp] & Hs) i. apply es_contract_iff. split; [split|exact (Hs i)].
    + intros []. exact (Hn i).
    + intros [] w y Lw. exact (Hp i w y Lw).
Qed.

(** The weak layer: an honest close flag. *)
Definition CloseOK (L : lang) (mr : mrd) : Prop :=
  forall w y q r c, L w -> mr (qw_bytes w ++ y) = MAcc q r c ->
    (c = false -> r = [] -> y = []) /\ (c = true -> exists y1, y = y1 ++ r).

Lemma weak_close_unfold mr w :
  weak_at (pclose mr) w <->
  forall y m t b r c, mr (qw_bytes w ++ y) = MAcc (m, t, b) r c ->
    m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ ((if c then [] else r) = y \/ (if c then [] else r) = []).
Proof.
  unfold weak_at, pclose. split.
  - intros H y m t b r c E. specialize (H y). rewrite E in H. exact H.
  - intros H y. destruct (mr (qw_bytes w ++ y)) as [[[m t] b] r c| |] eqn:E; [|exact I|exact I].
    exact (H y m t b r c E).
Qed.

Theorem faithful_iff_weak L mr :
  faithful_tr qw_bytes qw_view eq L mr <->
  WF (fone (pclose mr)) /\ sub L (ILw (fone (pclose mr))) /\ CloseOK L mr.
Proof.
  split.
  - intros [Hn Hf]. split; [|split].
    + intros []. apply close_none, keep_none, Hn.
    + intros w Lw []. apply weak_close_unfold. intros y m t b r c E.
      destruct (Hf w y _ r c Lw E) as [Hv Hr]. injection Hv as -> -> ->. repeat split.
      destruct c; [right; reflexivity|left]. destruct Hr as [->|(D & _)]; [reflexivity|discriminate D].
    + intros w y q r c Lw E. destruct (Hf w y q r c Lw E) as [_ Hr]. split.
      * intros -> ->. destruct Hr as [->|(D & _)]; [reflexivity|discriminate D].
      * intros ->. destruct Hr as [->|(_ & H)]; [exists []; reflexivity|exact H].
  - intros (Hn & Hw & Hc). split.
    + apply keep_none, close_none, (Hn tt).
    + intros w y [[m t] b] r c Lw E. pose proof (proj1 (weak_close_unfold mr w) (Hw w Lw tt) y m t b r c E) as (-> & -> & -> & Hr).
      destruct (Hc w y _ r c Lw E) as [H0 H1]. split; [reflexivity|].
      destruct c.
      * right. split; [reflexivity|exact (H1 eq_refl)].
      * left. destruct Hr as [Hr|Hr]; [exact Hr|]. rewrite Hr. symmetry. exact (H0 eq_refl Hr).
Qed.

(** A reader that eats everything after the write and keeps the
    connection open: [ILs] under both projections, [WF], not faithful. *)
Definition pre (p x : bytes) : bool := bytes_eqb (firstn (length p) x) p.

Lemma pre_app p y : pre p (p ++ y) = true.
Proof. unfold pre. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. apply bytes_eqb_refl. Qed.

Definition mr_drain : mrd := fun x => if pre (qw_bytes w0) x then MAcc (qw_view w0) [] false else MMore.

Lemma pre_nil p : p <> [] -> pre p [] = false.
Proof.
  intros H. unfold pre. rewrite firstn_nil. destruct (bytes_eqb [] p) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. exfalso. exact (H (eq_sym E)).
Qed.

Theorem drain_strong_not_faithful :
  WF (fone (pclose mr_drain)) /\ WF (fone (pkeep mr_drain)) /\
  sub L0 (ILs (fone (pclose mr_drain))) /\ sub L0 (ILs (fone (pkeep mr_drain))) /\
  ~ CloseOK L0 mr_drain /\ ~ faithful_tr qw_bytes qw_view eq L0 mr_drain.
Proof.
  assert (Nil : mr_drain [] = MMore) by (unfold mr_drain; rewrite (pre_nil _ w0_ne); reflexivity).
  assert (Ap : forall y, mr_drain (qw_bytes w0 ++ y) = MAcc (qw_view w0) [] false) by (intros y; unfold mr_drain; rewrite pre_app; reflexivity).
  assert (NC : ~ CloseOK L0 mr_drain).
  { intros H. destruct (H w0 [x00] _ _ _ eq_refl (Ap [x00])) as [H0 _]. discriminate (H0 eq_refl eq_refl). }
  split; [|split; [|split; [|split; [|split]]]].
  - intros []. change (pclose mr_drain [] = None). unfold pclose. rewrite Nil. reflexivity.
  - intros []. change (pkeep mr_drain [] = None). unfold pkeep. rewrite Nil. reflexivity.
  - intros w -> []. split.
    + change (weak_at (pclose mr_drain) w0). intros y. unfold weak_at, pclose. rewrite Ap. cbn. auto.
    + change (forall y, pclose mr_drain (qw_bytes w0 ++ y) <> None). intros y. unfold pclose. rewrite Ap. discriminate.
  - intros w -> []. split.
    + change (weak_at (pkeep mr_drain) w0). intros y. unfold weak_at, pkeep. rewrite Ap. cbn. auto.
    + change (forall y, pkeep mr_drain (qw_bytes w0 ++ y) <> None). intros y. unfold pkeep. rewrite Ap. discriminate.
  - exact NC.
  - intros H. apply NC. exact (proj2 (proj2 (proj1 (faithful_iff_weak L0 mr_drain) H))).
Qed.

(** From the ES contract back to the IL layers under [pclose]. *)
Theorem es_contract_strong_close L mr : ESContract L mr -> sub L (ILs (fone (pclose mr))).
Proof.
  intros H. apply es_contract_iff in H as ([_ Hp] & _). intros w Lw [].
  change (rcv (fone (pclose mr)) tt) with (pclose mr). specialize (Hp tt w). change (rcv (fone (pkeep mr)) tt) with (pkeep mr) in Hp.
  split.
  - apply weak_close_unfold. intros y m t b r c E. specialize (Hp y Lw). unfold pkeep in Hp. rewrite E in Hp.
    injection Hp as -> -> -> ->. repeat split. destruct c; auto.
  - intros y E. apply close_none in E. rewrite (Hp y Lw) in E. discriminate E.
Qed.

(** ** IL167: execution *)

Theorem il_trace_safe L mr s :
  CompatP L (fone (pkeep mr)) -> accept_stable mr ->
  CompTrace.Reach byte qwrite V qw_bytes L mr s ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  (s_bclosed _ _ _ s = false ->
   s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
Proof.
  intros Hc Hs H. destruct (proj2 (es_contract_iff L mr) (conj Hc Hs)) as (F & _ & _).
  split; [exact (trace_prefix _ _ _ _ _ _ _ _ _ F Hs s H)|exact (trace_boundary _ _ _ _ _ _ _ _ _ F Hs s H)].
Qed.

Theorem il_trace_safe_w L mr s :
  WF (fone (pclose mr)) -> sub L (ILw (fone (pclose mr))) -> CloseOK L mr -> accept_stable mr ->
  CompTrace.Reach byte qwrite V qw_bytes L mr s ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  (s_bclosed _ _ _ s = false ->
   s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
Proof.
  intros Hn Hw Hc Hs H. pose proof (proj2 (faithful_iff_weak L mr) (conj Hn (conj Hw Hc))) as F.
  split; [exact (trace_prefix _ _ _ _ _ _ _ _ _ F Hs s H)|exact (trace_boundary _ _ _ _ _ _ _ _ _ F Hs s H)].
Qed.

Theorem il_exec_o2 {G : Type} L mr (fwd : G -> qwrite) :
  CompatP L (fone (pkeep mr)) -> accept_stable mr ->
  ExecOn byte qwrite V G qw_bytes L mr fwd O2 KDb2 (KS byte qwrite V G qw_bytes L mr fwd O2).
Proof.
  intros Hc Hs. destruct (proj2 (es_contract_iff L mr) (conj Hc Hs)) as (F & _ & A).
  exact (es_exec_o2 byte qwrite V V G qw_bytes qw_view eq L mr fwd F Hs A).
Qed.

Theorem il_amo_safe {G : Type} L mr (fwd : G -> qwrite) :
  CompatP L (fone (pkeep mr)) -> accept_stable mr -> (forall r, L (fwd r)) ->
  forall lv Pol, AMOSound byte qwrite V G qw_bytes L mr fwd lv Pol -> SoundOn byte qwrite V G qw_bytes L mr fwd lv Pol.
Proof.
  intros Hc Hs HP. destruct (proj2 (es_contract_iff L mr) (conj Hc Hs)) as (F & _ & A).
  exact (es_amo_safe byte qwrite V V G qw_bytes qw_view eq L mr fwd F Hs A HP).
Qed.

(** The RFC profiles on the writer's own writes, from [ok_pers_spec]. *)
Lemma spec_compatP q : CompatP qw_ok (fone (pkeep (spec_view_mr q))).
Proof.
  split.
  - intros []. change (pkeep (spec_view_mr q) [] = None). rewrite keep_spec. exact (proj1 (faithful_spec q)).
  - intros [] w y Hw. change (pkeep (spec_view_mr q) (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y)).
    rewrite keep_spec. exact (ok_pers_spec w Hw q y).
Qed.

Theorem spec_il_trace q s :
  CompTrace.Reach byte qwrite V qw_bytes qw_ok (spec_view_mr q) s ->
  prefix_by eq (s_got _ _ _ s) (map qw_view (s_fwd _ _ _ s)) /\
  (s_bclosed _ _ _ s = false ->
   s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
Proof. exact (il_trace_safe qw_ok (spec_view_mr q) s (spec_compatP q) (spec_view_stable q)). Qed.

Theorem spec_il_exec_o2 {G : Type} q (fwd : G -> qwrite) :
  ExecOn byte qwrite V G qw_bytes qw_ok (spec_view_mr q) fwd O2 KDb2 (KS byte qwrite V G qw_bytes qw_ok (spec_view_mr q) fwd O2).
Proof. exact (il_exec_o2 qw_ok (spec_view_mr q) fwd (spec_compatP q) (spec_view_stable q)). Qed.

(** ** IL168: closing *)

Theorem pers_close_noclose mr w : pers_at (pclose mr) w ->
  forall y q r c, y <> [] -> mr (qw_bytes w ++ y) = MAcc q r c -> c = false /\ q = qw_view w /\ r = y.
Proof.
  intros H y [[m t] b] r c Ny E. specialize (H y). unfold pclose in H. rewrite E in H.
  injection H as -> -> -> Er. destruct c; [exfalso; exact (Ny (eq_sym Er))|]. subst r. auto.
Qed.

Theorem pers_close_iff_stable mr w : accept_stable mr ->
  (pers_at (pclose mr) w <-> pers_at (pkeep mr) w /\ forall y q r, mr (qw_bytes w ++ y) <> MAcc q r true).
Proof.
  intros Hs. split.
  - intros H.
    assert (Nc : forall y q r c, mr (qw_bytes w ++ y) = MAcc q r c -> c = false /\ q = qw_view w /\ r = y).
    { intros y q r c E. destruct y as [|b y].
      - pose proof (Hs _ [x00] _ _ _ E) as E1. rewrite app_nil_r in E1.
        destruct (pers_close_noclose mr w H [x00] q (r ++ [x00]) c ltac:(discriminate) E1) as (C & Q & R).
        split; [exact C|split; [exact Q|]]. destruct r; [reflexivity|cbn in R; injection R as _ R; destruct r; discriminate R].
      - exact (pers_close_noclose mr w H (b :: y) q r c ltac:(discriminate) E). }
    split.
    + intros y. specialize (H y). unfold pclose in H. unfold pkeep.
      destruct (mr (qw_bytes w ++ y)) as [[[m t] b] r c| |] eqn:E; try discriminate H.
      destruct (Nc y _ _ _ E) as (_ & Q & ->). injection Q as -> -> ->. reflexivity.
    + intros y q r E. destruct (Nc y _ _ _ E) as (D & _). discriminate D.
  - intros [Hk Hn] y. specialize (Hk y). unfold pkeep in Hk. unfold pclose.
    destruct (mr (qw_bytes w ++ y)) as [[[m t] b] r c| |] eqn:E; try discriminate Hk.
    destruct c; [exfalso; exact (Hn y _ _ E)|exact Hk].
Qed.

(** The RFC reader with the close flag always set. *)
Definition mr_cl (q : Profile) : mrd := fun x =>
  match spec_view_mr q x with MAcc v r _ => MAcc v r true | o => o end.

Lemma cl_keep q x : pkeep (mr_cl q) x = be_spec q x.
Proof. rewrite <- keep_spec. unfold pkeep, mr_cl. destruct (spec_view_mr q x) as [[[m t] b] r c| |]; reflexivity. Qed.

Lemma cl_true q x v r c : mr_cl q x = MAcc v r c -> c = true.
Proof. unfold mr_cl. destruct (spec_view_mr q x); try discriminate. intros H. injection H as _ _ <-. reflexivity. Qed.

Lemma cl_stable q : accept_stable (mr_cl q).
Proof.
  intros x z v r c E. unfold mr_cl in *. destruct (spec_view_mr q x) as [v0 r0 c0| |] eqn:S; try discriminate E.
  rewrite (spec_view_stable q _ z _ _ _ S). injection E as <- <- <-. reflexivity.
Qed.

Lemma cl_compatP q : CompatP qw_ok (fone (pkeep (mr_cl q))).
Proof.
  split.
  - intros []. change (pkeep (mr_cl q) [] = None). rewrite cl_keep. exact (proj1 (faithful_spec q)).
  - intros [] w y Hw. change (pkeep (mr_cl q) (qw_bytes w ++ y) = Some (qw_m w, qw_t w, qw_body w, y)).
    rewrite cl_keep. exact (ok_pers_spec w Hw q y).
Qed.

Lemma cl_inv q P s : CompTrace.Reach byte qwrite V qw_bytes P (mr_cl q) s ->
  length (s_got _ _ _ s) <= 1 /\ (length (s_got _ _ _ s) = 1 -> s_bclosed _ _ _ s = true).
Proof.
  induction 1 as [|s e s' R IH St].
  - cbn. split; [lia|discriminate].
  - destruct IH as [L1 C1]. inversion St; subst; cbn [CompTrace.s_got CompTrace.s_bclosed];
      try exact (conj L1 C1); try (split; [exact L1|intros _; reflexivity]).
    match goal with B : s_bclosed _ _ _ s = false, E : mr_cl q _ = MAcc _ _ ?c |- _ =>
      rewrite (cl_true _ _ _ _ _ E); assert (L0' : length (s_got _ _ _ s) = 0) by (destruct (length (s_got _ _ _ s)) as [|[|n]]; [reflexivity|rewrite (C1 eq_refl) in B; discriminate B|lia]) end.
    rewrite length_app, L0'. cbn. split; [lia|reflexivity].
Qed.

Theorem cl_at_most_one q P s : CompTrace.Reach byte qwrite V qw_bytes P (mr_cl q) s -> length (s_got _ _ _ s) <= 1.
Proof. intros H. exact (proj1 (cl_inv q P s H)). Qed.

Theorem cl_not_pers_close q w : qw_ok w -> ~ pers_at (pclose (mr_cl q)) w.
Proof.
  intros Hw H. pose proof (proj2 (cl_compatP q) tt w [x00] Hw) as K.
  change (pkeep (mr_cl q) (qw_bytes w ++ [x00]) = Some (qw_m w, qw_t w, qw_body w, [x00])) in K.
  destruct (keep_some _ _ _ _ _ _ K) as (c & E). destruct (pers_close_noclose _ _ H [x00] _ _ _ ltac:(discriminate) E) as (C & _).
  rewrite (cl_true _ _ _ _ _ E) in C. discriminate C.
Qed.

Theorem cl_contrast q :
  ESContract qw_ok (mr_cl q) /\ sub qw_ok (ILp (fone (pkeep (mr_cl q)))) /\
  (forall P s, CompTrace.Reach byte qwrite V qw_bytes P (mr_cl q) s -> length (s_got _ _ _ s) <= 1) /\
  (forall w, qw_ok w -> ~ pers_at (pclose (mr_cl q)) w).
Proof.
  split; [apply es_contract_iff; exact (conj (cl_compatP q) (cl_stable q))|split; [|split]].
  - apply ILp_greatest, cl_compatP.
  - intros P s. apply cl_at_most_one.
  - apply cl_not_pers_close.
Qed.

(** ** IL169: assumption audit *)

Definition mr_unst : mrd := fun x =>
  if bytes_eqb x [x00] then MAcc (qw_view w0) [] false
  else if pre (qw_bytes w0) x then MAcc (qw_view w0) (skipn (length (qw_bytes w0)) x) false else MMore.

Lemma skipn_len_app' (p y : bytes) : skipn (length p) (p ++ y) = y.
Proof. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Theorem unstable_pers : CompatP L0 (fone (pkeep mr_unst)) /\ ~ accept_stable mr_unst.
Proof.
  assert (Ne : forall y, bytes_eqb (qw_bytes w0 ++ y) [x00] = false).
  { intros y. destruct (bytes_eqb (qw_bytes w0 ++ y) [x00]) eqn:E; [|reflexivity].
    apply bytes_eqb_eq in E. apply (f_equal (@length byte)) in E. rewrite length_app in E. pose proof w0_len. cbn in E. lia. }
  split; [split|].
  - intros []. change (pkeep mr_unst [] = None). unfold pkeep, mr_unst. cbn [bytes_eqb]. rewrite (pre_nil _ w0_ne). reflexivity.
  - intros [] w y ->. change (pkeep mr_unst (qw_bytes w0 ++ y) = Some (qw_m w0, qw_t w0, qw_body w0, y)).
    unfold pkeep, mr_unst. rewrite Ne, pre_app, skipn_len_app'. reflexivity.
  - intros H. assert (E0 : mr_unst [x00] = MAcc (qw_view w0) [] false) by reflexivity.
    specialize (H _ [x00] _ _ _ E0). assert (E1 : mr_unst [x00; x00] = MMore) by (vm_compute; reflexivity).
    cbn [app] in H. rewrite E1 in H. discriminate H.
Qed.

Definition mr_rej : mrd := fun _ => MRej.

Theorem rej_faithful_stable :
  faithful_tr qw_bytes qw_view eq lall mr_rej /\ accept_stable mr_rej /\
  sub lall (ILw (fone (pkeep mr_rej))) /\ ~ AccA L0 mr_rej /\ ~ sub L0 (ILs (fone (pkeep mr_rej))).
Proof.
  split; [split; [intros q r c E; discriminate E|intros w y q r c _ E; discriminate E]|].
  split; [intros x z q r c E; discriminate E|]. split; [|split].
  - intros w _ [] y. exact I.
  - intros H. destruct (H w0 eq_refl) as (q & r & c & E). discriminate E.
  - intros H. destruct (H w0 eq_refl tt) as [_ Ha]. exact (Ha [] eq_refl).
Qed.

Theorem assumption_audit :
  (CompatP L0 (fone (pkeep mr_unst)) /\ ~ accept_stable mr_unst) /\
  (sub L0 (ILs (fone (pclose mr_drain))) /\ WF (fone (pclose mr_drain)) /\ ~ CloseOK L0 mr_drain /\
   ~ faithful_tr qw_bytes qw_view eq L0 mr_drain) /\
  (faithful_tr qw_bytes qw_view eq L0 mr_bare /\ AccA L0 mr_bare /\ ~ sub L0 (ILs (fone (pkeep mr_bare)))) /\
  (faithful_tr qw_bytes qw_view eq lall mr_rej /\ accept_stable mr_rej /\ ~ AccA L0 mr_rej) /\
  (forall q, ESContract qw_ok (mr_cl q) /\
     forall P s, CompTrace.Reach byte qwrite V qw_bytes P (mr_cl q) s -> length (s_got _ _ _ s) <= 1).
Proof.
  destruct drain_strong_not_faithful as (Dn & _ & Ds & _ & Dc & Df).
  destruct accall_not_strong as (Bf & Ba & Bs & _).
  destruct rej_faithful_stable as (Rf & Rs & _ & Ra & _).
  split; [exact unstable_pers|split; [tauto|split; [tauto|split; [tauto|]]]].
  intros q. destruct (cl_contrast q) as (C & _ & A & _). split; [exact C|exact A].
Qed.

(** ** IL170: the bridge in one statement *)

Theorem exec_closure :
  (forall L mr, ESContract L mr <-> CompatP L (fone (pkeep mr)) /\ accept_stable mr) /\
  (forall L mr, faithful_tr qw_bytes qw_view eq L mr <->
     WF (fone (pclose mr)) /\ sub L (ILw (fone (pclose mr))) /\ CloseOK L mr) /\
  (forall L mr, sub L (ILs (fone (pkeep mr))) -> AccA L mr) /\
  (forall L mr, ESContract L mr -> sub L (ILs (fone (pclose mr)))) /\
  (forall mr w, accept_stable mr ->
     (pers_at (pclose mr) w <-> pers_at (pkeep mr) w /\ forall y q r, mr (qw_bytes w ++ y) <> MAcc q r true)) /\
  (forall q x, pkeep (spec_view_mr q) x = be_spec q x) /\
  (forall q, CompatP qw_ok (fone (pkeep (spec_view_mr q)))) /\
  (forall q P, pkeep (be_mr (be_spec q)) [] = pkeep (spec_view_mr q) [] /\
     (forall s, CompTrace.Step byte qwrite V qw_bytes P (be_mr (be_spec q)) (CompTrace.init _ _ _) (ERead qwrite) s ->
        s_bclosed _ _ _ s = true) /\
     (forall s, CompTrace.Step byte qwrite V qw_bytes P (spec_view_mr q) (CompTrace.init _ _ _) (ERead qwrite) s ->
        s = CompTrace.init _ _ _)).
Proof.
  split; [exact es_contract_iff|split; [exact faithful_iff_weak|split; [exact strong_accall|split; [exact es_contract_strong_close|]]]].
  split; [exact pers_close_iff_stable|split; [exact keep_spec|split; [exact spec_compatP|]]].
  intros q P. destruct (proj_exec_split q P) as (_ & A & B). split; [exact (proj2 (proj2 (proj2 (be_mr_audit q))))|split; [exact A|exact B]].
Qed.
