(** * IV126, IV127, IV128: a header call that resumes, on the label machine

    c/hap_h1.c, [h1_headers_to_hdr_list], when [h1m->state] is not
    [H1_MSG_RQBEFORE] at the call: [restarting] and [skip_update] are set,
    the [switch] goes to the label of the saved state with [ptr] at the
    saved position, and from there the code runs through the same labels
    without recording anything (the silent scan, [sstep]).  At the end of
    the request line, or of the section when the scan began in it, it jumps
    to [restart]: [h1m->flags &= H1_MF_RESTART_MASK], [next = 0], and the
    section is parsed again from [start], this time as in a first call.
    When [h1m->state] is still [H1_MSG_RQBEFORE] (only empty lines so far)
    the call is a first call that begins at the saved position.

    [mcall] is that call.  The first call and the parse after [restart] are
    the machine that H8e is about; the silent scan and the jump into it are
    read from the C code (H8k5).

    What the scan does not do: record the version, fill the table, rewrite
    Connection and Upgrade, look for an underscore, and check
    Transfer-Encoding, Content-Length, Connection, Upgrade and Host.  What
    it still does: every check of a character class, the folding rule, the
    empty name.  Its error and its wait leave [h1m->flags] as saved.

    [mach_inc_ok]: these calls meet [HapInc.IncOk].  The point that needs a
    proof is that the parse after [restart] is a parse of the whole buffer:
    [start] may have moved past empty lines during the scan, so the parse
    begins there ([rqs]) and not at the start of the buffer
    ([begins_same], [mpass_iff]). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Ist Callee Mach RqBase RqRun MachH MachC HdBase HdCBase HdC UriM MachL HdRunM HdRun H1Run H1Main MachExt MachRun MachSim MachStage.
From HapFV Require HapOct HapState HapInc.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The silent scan *)
Inductive slab := SQ (L : lbl) | SH (L : hlbl) | SEnd | SOod | SBad.
Record ss := mkSs { s_st : Z; s_pi : Z; s_sk : Z; s_sol : Z }.

Section SCAN.
Variable x : list byte.
Local Notation nb := (nb x).
Local Notation sgn := (sgn x).
Local Notation cls := (cls x).

Definition sadv (s : ss) : ss := mkSs (s_st s) (s_pi s + 1) (s_sk s) (s_sol s).
Definition sset (s : ss) (k : Z) : ss := mkSs k (s_pi s) (s_sk s) (s_sol s).
Definition ssol (s : ss) (z : Z) : ss := mkSs (s_st s) (s_pi s) (s_sk s) z.
Definition seat (L : slab) (w : Z) (s : ss) : slab * ss :=
  if s_pi s + 1 <? nb then (L, sadv s) else (SOod, sset (sadv s) w).
(** [http_harden(k)] *)
Definition srej (k : Z) : bool := negb (Int.eq (Int.and RULES (Int.repr k)) Int.zero).

Definition seol (s : ss) : slab * ss :=
  if sgn (s_pi s) =? 13 then seat (SQ RqLineEnd) 7 s else (SQ RqLineEnd, s).
Definition suri2 (s : ss) : slab * ss :=
  let i := s_pi s in
  if (sgn i - 33) mod 256 <=? 93 then (if sgn i =? 35 then (SQ InvalidChar, s) else seat (SQ RqUri2) 4 s)
  else if cls i 8 then seat (SQ RqUriSp) 5 s
  else if 128 <=? Byte.unsigned (bat x i) then (SQ InvalidChar, s)
  else if cls i 16 then (SQ Req09UriE, s)
  else (SBad, sset s 4).
Definition sval2 (s : ss) : slab * ss :=
  let i := s_pi s in
  if (Byte.unsigned (bat x i) <? 32) || (sgn i =? 127) then
    if sgn i =? 0 then (SBad, sset s 22)
    else if cls i 16 then (if sgn i =? 13 then seat (SH HdrL2Lf) 23 s else (SH HdrL2Lf, s))
    else if negb (sgn i =? 9) && srej 1024 then (SBad, sset s 22)
    else seat (SH HdrVal2) 22 s
  else seat (SH HdrVal2) 22 s.

Definition sstep (L : slab) (s : ss) : slab * ss :=
  let i := s_pi s in
  match L with
  | SQ RqBefore =>
      if cls i 32 then (SQ RqMeth, mkSs 2 i i 0)
      else if negb (cls i 16) then (SBad, sset s 0)
      else if sgn i =? 10 then seat (SQ RqBefore) 0 s else seat (SQ RqBeforeCr) 1 s
  | SQ RqBeforeCr => if negb (sgn i =? 10) then (SBad, sset s 1) else seat (SQ RqBefore) 0 s
  | SQ RqMeth =>
      if cls i 32 then (if islower_z (Byte.unsigned (bat x i)) && srej 2 then (SBad, sset s 2) else seat (SQ RqMeth) 2 s)
      else if cls i 8 then seat (SQ RqMethSp) 3 s
      else if cls i 16 then (SQ RqLineEol, s) else (SBad, sset s 2)
  | SQ RqMethSp => if negb (cls i 4) then (SQ RqUri, s) else if cls i 8 then seat (SQ RqMethSp) 3 s else (SQ Req09Uri, s)
  | SQ Req09Uri | SQ Req09UriE | SQ Req09Ver => (SQ RqLineEol, s)
  | SQ RqUri => if nb <=? i then (SOod, sset s 4) else suri2 s
  | SQ RqUri2 => suri2 s
  | SQ InvalidChar => (SBad, sset s 4)
  | SQ RqUriSp => if negb (cls i 4) then (SQ RqVer, s) else if cls i 8 then seat (SQ RqUriSp) 5 s else (SQ Req09Ver, s)
  | SQ RqVer => if cls i 64 then seat (SQ RqVer) 6 s else if cls i 16 then seol s else (SBad, sset s 6)
  | SQ RqLineEol => seol s
  | SQ RqLineEnd => (SEnd, s)                         (* if (restarting) goto restart *)
  | SH HdrFirst' =>
      let s1 := ssol s (i - s_sk s) in
      if negb (cls i 16) then (SH HdrName, s1) else if sgn i =? 13 then seat (SH LastLf') 25 s1 else (SH LastLf', s1)
  | SH HdrName =>
      if cls i 32 then seat (SH HdrName) 17 s
      else if sgn i =? 58 then (if i - s_sk s <=? s_sol s then (SBad, sset s 17) else seat (SH HdrL1Sp) 19 s)
      else (SBad, sset s 17)
  | SH HdrL1Sp =>
      if cls i 8 then seat (SH HdrL1Sp) 19 s
      else if negb (cls i 16) then (SH HdrVal, s) else if sgn i =? 13 then seat (SH HdrL1Lf) 20 s else (SH HdrL1Lf, s)
  | SH HdrL1Lf => if negb (sgn i =? 10) then (SBad, sset s 20) else seat (SH HdrL1Lws) 21 s
  | SH HdrL1Lws => if cls i 8 then (if srej 512 then (SBad, sset s 21) else (SH HdrL1Sp, s)) else (SH Complete, s)
  | SH HdrVal => if nb <=? i then (SOod, sset s 22) else sval2 s
  | SH HdrVal2 => sval2 s
  | SH HdrL2Lf => if negb (sgn i =? 10) then (SBad, sset s 23) else seat (SH HdrL2Lws) 24 s
  | SH HdrL2Lws => if cls i 8 then (if srej 512 then (SBad, sset s 24) else (SH HdrVal, s)) else (SH Complete, s)
  | SH Complete =>                                    (* the block is skipped *)
      let s1 := ssol s (i - s_sk s) in
      if negb (cls i 16) then (SH HdrName, s1) else if sgn i =? 13 then seat (SH LastLf') 25 s1 else (SH LastLf', s1)
  | SH LastLf' => if negb (sgn i =? 10) then (SBad, sset s 25) else (SEnd, s)
  | _ => (SBad, s)
  end.

Definition sterm (L : slab) : bool := match L with SEnd | SOod | SBad => true | _ => false end.
Fixpoint srun (n : nat) (L : slab) (s : ss) : slab * ss :=
  match n with
  | O => (L, s)
  | S n' => if sterm L then (L, s) else let (L', s') := sstep L s in srun n' L' s'
  end.

Lemma srun_term n L s : sterm L = true -> srun n L s = (L, s).
Proof. intros H. destruct n; cbn [srun]; [|rewrite H]; reflexivity. Qed.
Lemma srun_more n k L s : sterm (fst (srun n L s)) = true -> srun (n + k) L s = srun n L s.
Proof.
  revert L s. induction n as [|n IH]; intros L s H; cbn [srun plus] in *; [apply srun_term; exact H|].
  destruct (sterm L); [reflexivity|]. destruct (sstep L s). apply IH. exact H.
Qed.
Lemma srun_det n m L s : sterm (fst (srun n L s)) = true -> sterm (fst (srun m L s)) = true -> srun n L s = srun m L s.
Proof. intros H K. rewrite <- (srun_more n m L s H), <- (srun_more m n L s K). f_equal. lia. Qed.
End SCAN.

(** [switch (state)] with [skip_update] set. *)
Definition slabel (k : nat) : slab :=
  match k with
  | 1 => SQ RqBeforeCr | 2 => SQ RqMeth | 3 => SQ RqMethSp | 4 => SQ RqUri | 5 => SQ RqUriSp | 6 => SQ RqVer | 7 => SQ RqLineEnd
  | 16 => SH HdrFirst' | 17 => SH HdrName | 19 => SH HdrL1Sp | 20 => SH HdrL1Lf | 21 => SH HdrL1Lws | 22 => SH HdrVal
  | 23 => SH HdrL2Lf | 24 => SH HdrL2Lws | 25 => SH LastLf'
  | _ => SBad
  end%nat.
Definition sstart (k p : nat) : ss := mkSs (Z.of_nat k) (Z.of_nat p) 0 0.

(** ** The parse after [restart] *)

(** [start] and [ptr] at [p]; [sl.rq.m = sl.rq.u = sl.rq.v = ist2(start, 0)]. *)
Definition rqs (p : Z) (fl fo fx : int) : rq := mkRq 0 p p 0 0 (mkSl p 0 p 0 p 0 None) fl fo fx.
Lemma rqs0 fl fo fx : rqs 0 fl fo fx = rq0 fl fo fx.
Proof. reflexivity. Qed.

Definition set_fl (g : mcfg) (fl : int) : mcfg := MCfg (m_hnum g) (m_cc g) fl (m_fo g) (m_fx g).
Lemma set_fl_ok g fl : mcfg_ok g -> fl_ok fl -> mcfg_ok (set_fl g fl).
Proof. intros [A B C D] F. constructor; assumption. Qed.

Section CALL.
Variables (g : mcfg) (P : mpost).
Local Notation Z0' := Int64.zero.

(** A run of the machine from [S] at [http_msg_rqbefore]. *)
Definition HWS (x : list byte) (n1 n2 : nat) (S : rq) : fres := WRES x (m_hnum g) Int.zero Z0' Z0' RULES (m_cc g) n1 n2 RqBefore S.
Definition WBS (x : list byte) (n1 n2 : nat) (S : rq) : list byte := WX x (m_hnum g) Int.zero Z0' Z0' RULES (m_cc g) n1 n2 RqBefore S.

Import HapFV.HapState HapFV.HapInc.
Local Notation octs := HapFV.HapOct.octs.
Local Notation isave := (isave int).
Local Notation incret := (incret int).

(** What the caller has after it: a wait saves [h1m->state], [next] and
    [flags]. *)
Definition to_in (X : list byte) (f : fres) : option incret :=
  match f with
  | FErr _ st p fl _ _ false _ => Some (InWait _ (ISave _ (Z.to_nat st) (Z.to_nat p) fl) (map b2o X))
  | _ => match proj_head P X f with
         | Some (HrDone n st fl len l hs) => Some (InDone _ n st fl len l hs (map b2o X))
         | Some (HrErr k q) => Some (InErr _ k q)
         | _ => None
         end
  end.
Definition mpass (x : octs) (S : rq) (r : incret) : Prop :=
  exists n1 n2, to_in (WBS (map o2b x) n1 n2 S) (HWS (map o2b x) n1 n2 S) = Some r.

(** One call. *)
Inductive mcall (s : isave) (x : octs) : incret -> Prop :=
| CNone : (length x <= sv_next _ s)%nat -> mcall s x (InWait _ s x)
| CFirst r : (sv_next _ s < length x)%nat -> sv_st _ s = O ->
    mpass x (set_pi (rq0 (sv_keep _ s) (m_fo g) (m_fx g)) (Z.of_nat (sv_next _ s))) r -> mcall s x r
| CScanWait n t : (sv_next _ s < length x)%nat -> sv_st _ s <> O ->
    srun (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) = (SOod, t) ->
    mcall s x (InWait _ (ISave _ (Z.to_nat (s_st t)) (Z.to_nat (s_pi t)) (sv_keep _ s)) x)
| CScanErr n t : (sv_next _ s < length x)%nat -> sv_st _ s <> O ->
    srun (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) = (SBad, t) ->
    mcall s x (InErr _ (Z.to_nat (s_st t)) (Z.to_nat (s_pi t)))
| CAgain n t r : (sv_next _ s < length x)%nat -> sv_st _ s <> O ->
    srun (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) = (SEnd, t) ->
    mpass x (rqs (s_sk t) (Int.and (sv_keep _ s) RMASK) (m_fo g) (m_fx g)) r -> mcall s x r.

(** A whole parse, begun with the flags [fl]. *)
Definition mparse (fl : int) (x : octs) (r : headret) (b : octs) : Prop :=
  match x with
  | [] => r = HrWait 0 0 /\ b = []
  | _ => exists n1 n2, proj_head P (WBUF (set_fl g fl) (map o2b x) n1 n2) (HW (set_fl g fl) (map o2b x) n1 n2) = Some r /\
           b = map b2o (WBUF (set_fl g fl) (map o2b x) n1 n2)
  end.

(** *** Between two calls *)

(** The labels before the request line. *)
Definition leadl (cr : bool) : lbl := if cr then RqBeforeCr else RqBefore.
(** A parse of [b], or of more than [b], is at [p] and has seen only empty
    lines ([cr]: and a CR). *)
Definition lead (fl : int) (b : list byte) (p : Z) (cr : bool) : Prop :=
  0 <= p <= nb b /\ exists n, forall a, p < nb (b ++ a) ->
    mrun (b ++ a) (m_hnum g) RULES n RqBefore (rq0 fl (m_fo g) (m_fx g)) = (leadl cr, set_pi (rq0 fl (m_fo g) (m_fx g)) p).

Definition minvar (s : isave) (b : octs) : Prop :=
  keep 31756 (sv_keep _ s) FL0 /\ (sv_next _ s <= length b)%nat /\
  (sv_st _ s = O -> fl_ok (sv_keep _ s) /\ lead (sv_keep _ s) (map o2b b) (Z.of_nat (sv_next _ s)) false) /\
  (sv_st _ s = 1%nat -> fl_ok (sv_keep _ s) /\ lead (sv_keep _ s) (map o2b b) (Z.of_nat (sv_next _ s)) true).

Definition mach_inc : istages int := IStages int (ISave _ 0 0 FL0) mcall mparse (mach_tlr g P) minvar.

Hypothesis OK : mcfg_ok g.
Local Notation hnum := (m_hnum g).
Local Notation cc := (m_cc g).
Local Notation S0 fl := (rq0 fl (m_fo g) (m_fx g)).

(** ** Where a wait stops *)
Lemma mrun_app x n k L s : mrun x hnum RULES (n + k) L s = mrun x hnum RULES k (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)).
Proof.
  revert L s. induction n as [|n IH]; intros L s; [reflexivity|]. cbn [mrun Nat.add]. destruct (term L) eqn:T; [cbn [fst snd]; rewrite mrun_term by exact T; reflexivity|].
  destruct (rstep x hnum RULES L s). apply IH.
Qed.

Lemma lead_step fl b p cr n0 cr' : lead fl b p cr -> p < nb b ->
  (forall a, rstep (b ++ a) hnum RULES (leadl cr) (set_pi (S0 fl) p) = eat (b ++ a) (leadl cr') n0 (set_pi (S0 fl) p)) -> lead fl b (p + 1) cr'.
Proof.
  intros (Hp & n & H) Hlt E. split; [lia|]. exists (n + 1)%nat. intros a Ha. rewrite mrun_app, H by lia. cbn [fst snd mrun].
  replace (term (leadl cr)) with false by (destruct cr; reflexivity). rewrite E. unfold eat. cbn [pi set_pi].
  rewrite (proj2 (Z.ltb_lt _ _)) by exact Ha. reflexivity.
Qed.

(** The labels before the request line, on the bytes. *)
Lemma lead_lf fl b p : lead fl b p false -> p < nb b -> cls b p 32 = false -> cls b p 16 = true -> sgn b p =? 10 = true -> lead fl b (p + 1) false.
Proof.
  intros H Hlt C1 C2 C3. eapply (lead_step fl b p false 0 false H Hlt). intros a. cbn [leadl rstep pi set_pi].
  pose proof (proj1 (proj1 H)). rewrite !cls_app, sgn_app, C1, C2, C3 by lia. reflexivity.
Qed.
Lemma lead_cr fl b p : lead fl b p false -> p < nb b -> cls b p 32 = false -> cls b p 16 = true -> sgn b p =? 10 = false -> lead fl b (p + 1) true.
Proof.
  intros H Hlt C1 C2 C3. eapply (lead_step fl b p false 1 true H Hlt). intros a. cbn [leadl rstep pi set_pi].
  pose proof (proj1 (proj1 H)). rewrite !cls_app, sgn_app, C1, C2, C3 by lia. reflexivity.
Qed.
Lemma lead_crlf fl b p : lead fl b p true -> p < nb b -> sgn b p =? 10 = true -> lead fl b (p + 1) false.
Proof.
  intros H Hlt C3. eapply (lead_step fl b p true 0 false H Hlt). intros a. cbn [leadl rstep pi set_pi].
  pose proof (proj1 (proj1 H)). rewrite sgn_app, C3 by lia. reflexivity.
Qed.
Lemma lead0 fl b : lead fl b 0 false.
Proof. split; [pose proof (nb_pos b); lia|]. exists O. intros a _. reflexivity. Qed.
Lemma lead_app fl b d p cr : lead fl b p cr -> lead fl (b ++ d) p cr.
Proof. intros (Hp & n & H). split; [rewrite nb_app; pose proof (nb_pos d); lia|]. exists n. intros a. rewrite <- app_assoc. apply H. Qed.
Lemma lead_at fl b p cr : lead fl b p cr -> p < nb b -> exists n, mrun b hnum RULES n RqBefore (S0 fl) = (leadl cr, set_pi (S0 fl) p).
Proof. intros (Hp & n & H) Hlt. exists n. specialize (H []). rewrite app_nil_r in H. exact (H Hlt). Qed.

(** What the machine knows at each label of the request line. *)
Definition wq (fl : int) (x : list byte) (L : lbl) (s : rq) : Prop :=
  match L with
  | RqBefore => s = set_pi (S0 fl) (pi s) /\ lead fl x (pi s) false
  | RqBeforeCr => s = set_pi (S0 fl) (pi s) /\ lead fl x (pi s) true
  | Ood => pi s = nb x /\ (st s = 0 -> flags s = fl /\ lead fl x (pi s) false) /\ (st s = 1 -> flags s = fl /\ lead fl x (pi s) true)
  | _ => True
  end.
Lemma wq_step fl x L s : term L = false -> INV x L s -> wq fl x L s -> wq fl x (fst (rstep x hnum RULES L s)) (snd (rstep x hnum RULES L s)).
Proof.
  intros T [W _] H. unfold WF in W. assert (Hp : 0 <= pi s < nb x) by lia. clear W.
  destruct L; try discriminate T; cbn [wq] in H.
  1: { destruct H as [E H]. cbn [rstep]. destruct (cls x (pi s) 32) eqn:C1; [exact I|]. destruct (cls x (pi s) 16) eqn:C2; cbn [negb]; [|exact I].
       destruct (sgn x (pi s) =? 10) eqn:C3; unfold eat; destruct (_ <? _) eqn:C4; cbn [fst snd wq pi st flags set_pi set_st].
       - pose proof (lead_lf _ _ _ H (proj2 Hp) C1 C2 C3). split; [rewrite E; reflexivity|assumption].
       - apply Z.ltb_ge in C4. split; [lia|]. split; [|discriminate]. intros _. split; [rewrite E; reflexivity|exact (lead_lf _ _ _ H (proj2 Hp) C1 C2 C3)].
       - pose proof (lead_cr _ _ _ H (proj2 Hp) C1 C2 C3). split; [rewrite E; reflexivity|assumption].
       - apply Z.ltb_ge in C4. split; [lia|]. split; [discriminate|]. intros _. split; [rewrite E; reflexivity|exact (lead_cr _ _ _ H (proj2 Hp) C1 C2 C3)]. }
  1: { destruct H as [E H]. cbn [rstep]. destruct (sgn x (pi s) =? 10) eqn:C3; cbn [negb]; [|exact I].
       unfold eat; destruct (_ <? _) eqn:C4; cbn [fst snd wq pi st flags set_pi set_st].
       - pose proof (lead_crlf _ _ _ H (proj2 Hp) C3). split; [rewrite E; reflexivity|assumption].
       - apply Z.ltb_ge in C4. split; [lia|]. split; [|discriminate]. intros _. split; [rewrite E; reflexivity|exact (lead_crlf _ _ _ H (proj2 Hp) C3)]. }
  all: clear H; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cases_if; cbn [fst snd wq]; try exact I; cbn [pi st set_pi set_st set_sl set_sol set_flags set_hd] in *;
    repeat match goal with K : (_ <? _) = false |- _ => apply Z.ltb_ge in K | K : (_ <=? _) = true |- _ => apply Z.leb_le in K end; (split; [lia|split; discriminate]).
Qed.
Lemma wq_run fl x n : forall L s, INV x L s -> INV2 x L s -> wq fl x L s -> wq fl x (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)).
Proof.
  induction n as [|n IH]; intros L s I1 I2 H; [exact H|]. cbn [mrun]. destruct (term L) eqn:T; [exact H|].
  pose proof (inv_step x hnum RULES L s T I1) as J1. cbv zeta in J1. pose proof (wq_step fl x L s T I1 H) as H'.
  pose proof (inv2_step x hnum RULES L s T I1 I2) as J2. cbv zeta in J2.
  destruct (rstep x hnum RULES L s) as [L' s']. cbn [fst snd] in *. destruct (term L') eqn:T'; [rewrite mrun_term by exact T'; exact H'|].
  apply IH; [exact (J1 eq_refl)|exact J2|exact H'].
Qed.

Lemma mrun_st x n : forall L s, 0 <= st s -> 0 <= st (snd (mrun x hnum RULES n L s)).
Proof.
  induction n as [|n IH]; intros L s H; [exact H|]. cbn [mrun]. destruct (term L); [exact H|].
  assert (H' : 0 <= st (snd (rstep x hnum RULES L s))).
  { destruct L; cbv [rstep rqline_eol rquri2 eat]; cbv zeta; cases_if; cbn [fst snd st set_pi set_st set_sl set_sol set_flags set_hd]; try exact H; discriminate. }
  destruct (rstep x hnum RULES L s). apply IH. exact H'.
Qed.

(** The header section: a wait is at the end of the buffer. *)
Definition wh (X : list byte) (L : hlbl) (s : hs) : Prop := match L with HOod => hpi s = nb X /\ 2 <= hst s | _ => True end.
Lemma wh_htail sk0 X s : hpi s < nb X -> wh X (fst (htail sk0 X s)) (snd (htail sk0 X s)).
Proof.
  intros Hp. unfold htail. cbv zeta. cases_if; cbn [fst snd wh]; try exact I. cbn [hpi hst hset_pi hset_st hset_sol] in *.
  lia.
Qed.
Lemma wh_step sk0 X L s : hlab L = true -> HINV sk0 hnum L X s -> wh X (fst (hstep X sk0 RULES Int.zero L s)) (snd (hstep X sk0 RULES Int.zero L s)).
Proof.
  intros HL H. assert (Hs : hstop L = false) by (destruct L; try discriminate HL; reflexivity). pose proof (hinv_pos hnum sk0 _ _ _ Hs H) as Hp.
  destruct L; try discriminate HL; cbv [hstep hval2 heat hharden]; cbv zeta; cases_if; cbn [fst snd wh]; try exact I;
    cbn [hpi hst hset_pi hset_st hset_sol hset_col hset_sov hset_eol hset_hd] in *;
    repeat match goal with K : (_ <? _) = false |- _ => apply Z.ltb_ge in K | K : (_ <=? _) = true |- _ => apply Z.leb_le in K end; lia.
Qed.
Lemma wh_cmp sk0 X s : HINV sk0 hnum Complete X s ->
  wh (snd (hcomplete cc sk0 RULES Int.zero hnum X s)) (fst (fst (hcomplete cc sk0 RULES Int.zero hnum X s))) (snd (fst (hcomplete cc sk0 RULES Int.zero hnum X s))).
Proof.
  intros H. pose proof (hcomplete_len sk0 RULES Int.zero hnum cc (mo_len g OK) X s H) as Hl. revert Hl.
  destruct H as (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). destruct HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete. cbv zeta.
  pose proof (trim1_range sk0 X (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov.
  set (sov := trim1 sk0 X _ (hsov s) (heol s)) in *.
  pose proof (trim2_range sk0 X (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol.
  set (eol := trim2 sk0 X _ (heol s) sov) in *.
  cbn [hhc hsol hcol hset_sov hset_eol]. destruct (_ <=? _); [intros _; exact I|]. set (s0 := hset_sov (hset_eol s eol) sov).
  pose proof (hbody_dinv RULES Int.zero cc (mo_wf g OK) X s0 (sk0 + hsol s) (hcol s - hsol s) (sk0 + sov) (eol - sov) ltac:(lia) ltac:(lia) ltac:(unfold nb in *; lia)) as D.
  destruct (hbody cc RULES Int.zero X s0 (sk0 + hsol s) (hcol s - hsol s) (sk0 + sov) (eol - sov)) as [s' X'|s' X' [vp vl]|L s' X']; cbn [dinv] in D.
  - destruct D as (D & _). change (hpi s0) with (hpi s) in D. intros Hl. pose proof (wh_htail sk0 X' s') as Q. destruct (htail sk0 X' s'). cbn [fst snd] in *. apply Q. unfold nb in *. lia.
  - destruct D as (D & _). change (hpi s0) with (hpi s) in D. intros Hl. match goal with |- context [htail sk0 X' ?s3] => pose proof (wh_htail sk0 X' s3) as Q; destruct (htail sk0 X' s3) end.
    cbn [fst snd hpi hadd] in *. apply Q. unfold nb in *. lia.
  - destruct D as ([-> | ->] & _); intros _; exact I.
Qed.
Lemma wh_run sk0 n : forall L X s, HINV sk0 hnum L X s -> wh X L s ->
  wh (snd (hrun hnum Int.zero RULES sk0 cc n L X s)) (fst (fst (hrun hnum Int.zero RULES sk0 cc n L X s))) (snd (fst (hrun hnum Int.zero RULES sk0 cc n L X s))).
Proof.
  induction n as [|n IH]; intros L X s H W; [exact W|].
  destruct (hstop L) eqn:Es; [rewrite hrun_stop by exact Es; exact W|]. destruct (hstop_cases _ Es) as [E|E].
  - rewrite hrun_S by exact E. apply IH; [exact (hinv_step sk0 RULES Int.zero hnum L X s E H)|exact (wh_step sk0 X L s E H)].
  - subst L. rewrite hrun_C. apply IH; [exact (hinv_cmp sk0 RULES Int.zero hnum cc (mo_wf g OK) (mo_len g OK) X s H)|exact (wh_cmp sk0 X s H)].
Qed.

(** A parse that waits: at the end of the buffer, with the flags that no
    parser writes as they were; and if it is before the request line,
    nothing else has happened. *)
Lemma loud_wait fl x n1 n2 rv w p fl' cl bl l : fl_ok fl -> 0 < nb x -> HW (set_fl g fl) x n1 n2 = FErr rv w p fl' cl bl false l ->
  p = nb x /\ keep 31756 fl' FL0 /\ (w <= 0 -> fl' = fl /\ lead fl x p false) /\ (w = 1 -> fl' = fl /\ lead fl x p true) /\
  (w <= 1 -> WBUF (set_fl g fl) x n1 n2 = x).
Proof.
  intros F Hx. pose proof (set_fl_ok g fl OK F) as OK'. unfold HW, WRES, WBUF, WX. cbn [set_fl m_hnum m_cc m_fl m_fo m_fx].
  destruct (inv0 (set_fl g fl) x Hx) as [I1 I2]. cbn [set_fl m_fl m_fo m_fx] in I1, I2.
  pose proof (mrun_inv x hnum RULES n1 _ _ I1 I2) as J. cbv zeta in J. pose proof (mrun_bits (set_fl g fl) x n1 RqBefore (S0 fl)) as B. cbn [set_fl m_hnum rq0 flags] in B.
  pose proof (wq_run fl x n1 RqBefore (S0 fl) I1 I2 (conj eq_refl (lead0 fl x))) as Q.
  assert (St : 0 <= st (snd (mrun x hnum RULES n1 RqBefore (S0 fl)))) by (apply mrun_st; cbn; lia).
  destruct (mrun x hnum RULES n1 RqBefore (S0 fl)) as [L1 s1]. cbn [fst snd] in *.
  assert (KB : keep 31756 (flags s1) FL0) by (eapply keep_trans; [exact (keep_sub _ 31756 _ _ B eq_refl)|exact (proj2 F)]).
  destruct L1; try discriminate.
  - pose proof (hsof_inv (set_fl g fl) x s1 J) as Hh.
    pose proof (wh_run (sk s1) n2 _ _ _ Hh I) as W. pose proof (hrun_keep hnum Int.zero RULES (sk s1) cc (mo_wf g OK) (mo_len g OK) n2 _ _ _ Hh) as (_ & Kl).
    pose proof (hrun_bits hnum Int.zero RULES (sk s1) cc (mo_bits g OK) n2 HdrFirst' x (hs_of Z0' Z0' s1)) as (_ & B2).
    destruct (hrun _ _ _ _ _ n2 _ x _) as [[L2 s2] X2]. cbn [fst snd] in *. destruct L2; try discriminate.
    + destruct (lstep cc RULES hnum (sl s1) X2 s2) as [L3 s3| |st3 s3 tbl3] eqn:E3; [|discriminate|discriminate].
      destruct (lstep_out _ _ _ _ _ _ _ _ E3) as [-> | ->]; discriminate.
    + intros E. injection E as _ <- <- <- _ _ _. cbn [wh] in W. destruct W as (W1 & W2). split; [unfold nb in *; lia|].
      split; [exact (keep_trans _ _ _ _ B2 KB)|]. repeat split; intros; lia.
  - destruct (lstep cc RULES hnum (sl s1) x _) as [L3 s3| |st3 s3 tbl3] eqn:E3; [|discriminate|discriminate].
    destruct (lstep_out _ _ _ _ _ _ _ _ E3) as [-> | ->]; discriminate.
  - intros E. injection E as _ <- <- <- _ _ _. cbn [wq] in Q. destruct Q as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [exact KB|].
    split; [intros Hs; apply Q2; lia|]. split; [exact Q3|reflexivity].
Qed.

(** ** A parse that begins past the empty lines *)

(** The pointers of the start line that a label still has to set differ. *)
Definition dl (L : lbl) (s t : rq) : Prop :=
  st s = st t /\ pi s = pi t /\ sk s = sk t /\ sol s = sol t /\ hc s = hc t /\ flags s = flags t /\ found s = found t /\ fixed s = fixed t /\
  match L with
  | RqBefore | RqBeforeCr => False
  | RqMeth | RqMethSp | Req09Uri => mp (sl s) = mp (sl t) /\ ml (sl s) = ml (sl t) /\ ul (sl s) = ul (sl t) /\ vl (sl s) = vl (sl t) /\ meth (sl s) = meth (sl t)
  | RqUri | RqUri2 | RqUriSp | Req09UriE | Req09Ver => mp (sl s) = mp (sl t) /\ ml (sl s) = ml (sl t) /\ ul (sl s) = ul (sl t) /\ vl (sl s) = vl (sl t) /\ meth (sl s) = meth (sl t) /\ up (sl s) = up (sl t)
  | InvalidChar | Ood | Invalid | Full | Unsup => True
  | _ => sl s = sl t
  end.
Lemma dl_step x L s t : term L = false -> dl L s t ->
  fst (rstep x hnum RULES L s) = fst (rstep x hnum RULES L t) /\ dl (fst (rstep x hnum RULES L s)) (snd (rstep x hnum RULES L s)) (snd (rstep x hnum RULES L t)).
Proof.
  intros T (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9).
  destruct s as [a1 a2 a3 a4 a5 [b1 b2 b3 b4 b5 b6 b7] a6 a7 a8], t as [c1 c2 c3 c4 c5 [d1 d2 d3 d4 d5 d6 d7] c6 c7 c8].
  cbn [st pi sk sol hc sl flags found fixed] in *. subst c1 c2 c3 c4 c5 c6 c7 c8.
  destruct L; try discriminate T; try contradiction; cbn [mp ml up ul vp vl meth] in E9;
    repeat match goal with K : _ /\ _ |- _ => destruct K end; try (injection E9 as <- <- <- <- <- <- <-); subst;
    cbv [rstep rqline_eol rquri2 eat]; cbv zeta;
    cbn [st pi sk sol hc sl flags found fixed set_pi set_st set_sl set_sol set_flags set_hd sl_m sl_u sl_v sl_meth mp ml up ul vp vl meth];
    cases_if; cbn [fst snd dl st pi sk sol hc sl flags found fixed mp ml up ul vp vl meth]; auto 20; (split; [reflexivity|]); repeat split; auto.
Qed.
Lemma dl_run x n : forall L s t, (term L = false -> dl L s t) -> dl L s t ->
  fst (mrun x hnum RULES n L s) = fst (mrun x hnum RULES n L t) /\ dl (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L t)).
Proof.
  induction n as [|n IH]; intros L s t _ H; [auto|]. cbn [mrun]. destruct (term L) eqn:T; [auto|].
  destruct (dl_step x L s t T H) as (E & D). destruct (rstep x hnum RULES L s) as [L1 s1], (rstep x hnum RULES L t) as [L2 s2]. cbn [fst snd] in *. subst L2. apply IH; auto.
Qed.

(** Results that differ only in the start line of a parse that did not
    finish. *)
Definition fsame (f f' : fres) : Prop :=
  match f, f' with
  | FErr rv st p fl cl bl e _, FErr rv' st' p' fl' cl' bl' e' _ => rv = rv' /\ st = st' /\ p = p' /\ fl = fl' /\ cl = cl' /\ bl = bl' /\ e = e'
  | _, _ => f = f'
  end.
Lemma fsame_in X f f' : fsame f f' -> to_in X f = to_in X f'.
Proof.
  destruct f as [rv st p fl cl bl e l|st p fl cl bl k tbl l|], f' as [rv' st' p' fl' cl' bl' e' l'|st' p' fl' cl' bl' k' tbl' l'|]; cbn [fsame]; intros H;
    try discriminate H; try reflexivity; try (rewrite H; reflexivity).
  destruct H as (-> & -> & -> & -> & -> & -> & ->). reflexivity.
Qed.

Lemma eq_hsof s t : pi s = pi t -> sk s = sk t -> sol s = sol t -> hc s = hc t -> st s = st t -> flags s = flags t -> found s = found t -> fixed s = fixed t ->
  hs_of Z0' Z0' s = hs_of Z0' Z0' t.
Proof. unfold hs_of. intros. congruence. Qed.

Lemma WRES_dl x n1 n2 L s t : dl L s t -> term L = false ->
  fsame (WRES x hnum Int.zero Z0' Z0' RULES cc n1 n2 L s) (WRES x hnum Int.zero Z0' Z0' RULES cc n1 n2 L t) /\
  WX x hnum Int.zero Z0' Z0' RULES cc n1 n2 L s = WX x hnum Int.zero Z0' Z0' RULES cc n1 n2 L t.
Proof.
  intros D T. destruct (dl_run x n1 L s t (fun _ => D) D) as (E & D'). unfold WRES, WX.
  destruct (mrun x hnum RULES n1 L s) as [L1 s1], (mrun x hnum RULES n1 L t) as [L2 t1]. cbn [fst snd] in *. subst L2.
  assert (R : forall f, fsame f f) by (intros [? ? ? ? ? ? ? ?|? ? ? ? ? ? ? ?|]; cbn; auto 10).
  assert (RL : forall l1 l2 r, l1 = l2 -> fsame (hres_f l1 r) (hres_f l2 r)) by (intros l1 l2 r ->; apply R).
  unfold dl in D'. destruct D' as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9). pose proof (eq_hsof s1 t1 E2 E3 E4 E5 E1 E6 E7 E8) as Eh.
  destruct L1; try contradiction; try (split; [exact I|reflexivity]); try (split; [cbn [rq_res fsame]; rewrite ?E1, ?E2, ?E6; auto 10|reflexivity]);
    rewrite Eh, E9, E3; try split; try reflexivity; apply R.
Qed.

Lemma WRES_app x n k n2 L s : WRES x hnum Int.zero Z0' Z0' RULES cc (n + k) n2 L s =
    WRES x hnum Int.zero Z0' Z0' RULES cc k n2 (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)) /\
  WX x hnum Int.zero Z0' Z0' RULES cc (n + k) n2 L s =
    WX x hnum Int.zero Z0' Z0' RULES cc k n2 (fst (mrun x hnum RULES n L s)) (snd (mrun x hnum RULES n L s)).
Proof. unfold WRES, WX. rewrite mrun_app. auto. Qed.

(** [S] begins a parse of [x]: at the start, or past the empty lines. *)
Definition begins (fl : int) (x : list byte) (S : rq) : Prop :=
  (exists p, S = set_pi (S0 fl) p /\ p < nb x /\ lead fl x p false) \/
  (exists p, S = rqs p fl (m_fo g) (m_fx g) /\ p < nb x /\ cls x p 32 = true /\ lead fl x p false).

(** Whatever such a parse gives, a parse from the start gives. *)
Lemma begins_same fl x S : begins fl x S -> exists n, forall n1 n2,
  fsame (HWS x (n1 + 1) n2 S) (HW (set_fl g fl) x (n + (n1 + 1)) n2) /\ WBS x (n1 + 1) n2 S = WBUF (set_fl g fl) x (n + (n1 + 1)) n2.
Proof.
  assert (R : forall f, fsame f f) by (intros [? ? ? ? ? ? ? ?|? ? ? ? ? ? ? ?|]; cbn; auto 10).
  intros [(p & -> & Hp & Hl)|(p & -> & Hp & Hc & Hl)]; destruct (lead_at _ _ _ _ Hl Hp) as (n & E); exists n; intros n1 n2;
    unfold HWS, WBS, HW, WBUF; cbn [set_fl m_hnum m_cc m_fl m_fo m_fx]; destruct (WRES_app x n (n1 + 1) n2 RqBefore (S0 fl)) as (-> & ->); rewrite E; cbn [fst snd leadl].
  - split; [apply R|reflexivity].
  - rewrite (Nat.add_comm n1 1). destruct (WRES_app x 1 n1 n2 RqBefore (rqs p fl (m_fo g) (m_fx g))) as (-> & ->).
    destruct (WRES_app x 1 n1 n2 RqBefore (set_pi (S0 fl) p)) as (-> & ->). cbn [mrun term rstep pi set_pi rqs rq0]. rewrite Hc. cbn [fst snd].
    apply WRES_dl; [|reflexivity]. unfold dl. cbn. auto 20.
Qed.

(** More transitions do not change a result. *)
Lemma WRES_more x n k n2 L s : WRES x hnum Int.zero Z0' Z0' RULES cc n n2 L s <> FNone ->
  WRES x hnum Int.zero Z0' Z0' RULES cc (n + k) n2 L s = WRES x hnum Int.zero Z0' Z0' RULES cc n n2 L s /\
  WX x hnum Int.zero Z0' Z0' RULES cc (n + k) n2 L s = WX x hnum Int.zero Z0' Z0' RULES cc n n2 L s.
Proof.
  intros H. assert (T : term (fst (mrun x hnum RULES n L s)) = true).
  { unfold WRES in H. destruct (mrun x hnum RULES n L s) as [L1 s1]. destruct L1; try reflexivity; exfalso; apply H; reflexivity. }
  unfold WRES, WX. rewrite (mrun_more hnum RULES x n k L s T). auto.
Qed.

Lemma fsame_none f f' : fsame f f' -> f = FNone <-> f' = FNone.
Proof. destruct f, f'; cbn; split; intros; try discriminate; congruence. Qed.
Lemma to_in_none X f r : to_in X f = Some r -> f <> FNone.
Proof. destruct f; discriminate. Qed.

(** The calls that parse are whole parses. *)
Lemma mpass_iff fl x S r : begins fl (map o2b x) S ->
  mpass x S r <-> exists n1 n2, to_in (WBUF (set_fl g fl) (map o2b x) n1 n2) (HW (set_fl g fl) (map o2b x) n1 n2) = Some r.
Proof.
  intros B. destruct (begins_same _ _ _ B) as (n & E). split; intros (n1 & n2 & H).
  - pose proof (to_in_none _ _ _ H) as N. unfold HWS, WBS in *.
    destruct (WRES_more _ n1 1 n2 RqBefore S N) as (M1 & M2). destruct (E n1 n2) as (E1 & E2). unfold HWS, WBS in E1, E2. rewrite M1, M2 in *.
    exists (n + (n1 + 1))%nat, n2. rewrite <- E2, <- (fsame_in _ _ _ E1). exact H.
  - pose proof (to_in_none _ _ _ H) as N. unfold HW, WBUF in *. cbn [set_fl m_hnum m_cc m_fl m_fo m_fx] in *.
    destruct (WRES_more _ n1 (n + 1) n2 RqBefore (S0 fl) N) as (M1 & M2). destruct (E n1 n2) as (E1 & E2). unfold HW, WBUF in E1, E2. cbn [set_fl m_hnum m_cc m_fl m_fo m_fx] in E1, E2.
    replace (n + (n1 + 1))%nat with (n1 + (n + 1))%nat in * by lia. rewrite M1, M2 in *.
    exists (n1 + 1)%nat, n2. rewrite E2, (fsame_in _ _ _ E1). exact H.
Qed.

(** ** The silent scan before the request line *)
Definition si (fl : int) (x : list byte) (L : slab) (t : ss) : Prop :=
  0 <= s_pi t <= nb x /\ 0 <= s_st t /\
  match L with
  | SQ RqBefore => s_sk t = 0 /\ lead fl x (s_pi t) false
  | SQ RqBeforeCr => s_sk t = 0 /\ lead fl x (s_pi t) true
  | SOod => s_pi t = nb x /\ (s_st t = 0 -> lead fl x (s_pi t) false) /\ (s_st t = 1 -> lead fl x (s_pi t) true)
  | SBad => True
  | _ => s_pi t < nb x /\ (s_sk t = 0 \/ (0 <= s_sk t < nb x /\ cls x (s_sk t) 32 = true /\ lead fl x (s_sk t) false))
  end.
Local Ltac ands := repeat match goal with |- _ /\ _ => split end.
Lemma si_step fl x L t : sterm L = false -> s_pi t < nb x -> si fl x L t -> si fl x (fst (sstep x L t)) (snd (sstep x L t)) /\
  (sterm (fst (sstep x L t)) = false -> s_pi (snd (sstep x L t)) < nb x).
Proof.
  intros T Hp (H1 & H2 & H3). destruct L as [L|L| | |]; try discriminate T.
  - destruct L; cbn [sstep].
    1: { destruct H3 as (Hk & H). destruct (cls x (s_pi t) 32) eqn:C1; [unfold si; cbn; ands; try lia; try (intros; exact Hp); try solve [right; ands; auto; lia]|].
         destruct (cls x (s_pi t) 16) eqn:C2; cbn [negb]; [|unfold si; cbn; ands; try lia; try discriminate; exact I].
         destruct (sgn x (s_pi t) =? 10) eqn:C3; unfold seat; destruct (_ <? _) eqn:C4; [apply Z.ltb_lt in C4|apply Z.ltb_ge in C4|apply Z.ltb_lt in C4|apply Z.ltb_ge in C4];
           [pose proof (lead_lf _ _ _ H Hp C1 C2 C3)|pose proof (lead_lf _ _ _ H Hp C1 C2 C3)|pose proof (lead_cr _ _ _ H Hp C1 C2 C3)|pose proof (lead_cr _ _ _ H Hp C1 C2 C3)];
           unfold si; cbn; ands; try lia; try assumption; try discriminate; intros; lia || assumption. }
    1: { destruct H3 as (Hk & H). destruct (sgn x (s_pi t) =? 10) eqn:C3; cbn [negb]; [|unfold si; cbn; ands; try lia; try discriminate; exact I].
         unfold seat; destruct (_ <? _) eqn:C4; [apply Z.ltb_lt in C4|apply Z.ltb_ge in C4]; pose proof (lead_crlf _ _ _ H Hp C3);
           unfold si; cbn; ands; try lia; try assumption; try discriminate; intros; lia || assumption. }
    all: cbv [seol suri2 seat]; cbv zeta; cases_if; unfold si; cbn [fst snd sterm s_pi s_st s_sk s_sol sadv sset ssol] in *;
      repeat match goal with K : (_ <? _) = false |- _ => apply Z.ltb_ge in K | K : (_ <? _) = true |- _ => apply Z.ltb_lt in K | K : (_ <=? _) = true |- _ => apply Z.leb_le in K end;
      ands; try lia; try discriminate; try tauto; intros; lia.
  -  destruct L; cbv [sstep sval2 seat]; cbv zeta; cases_if; unfold si; cbn [fst snd sterm s_pi s_st s_sk s_sol sadv sset ssol] in *;
      repeat match goal with K : (_ <? _) = false |- _ => apply Z.ltb_ge in K | K : (_ <? _) = true |- _ => apply Z.ltb_lt in K | K : (_ <=? _) = true |- _ => apply Z.leb_le in K end;
      ands; try lia; try discriminate; try tauto; intros; lia.
Qed.
Lemma si_run fl x n : forall L t, s_pi t < nb x -> si fl x L t -> si fl x (fst (srun x n L t)) (snd (srun x n L t)).
Proof.
  induction n as [|n IH]; intros L t Hp H; [exact H|]. cbn [srun]. destruct (sterm L) eqn:T; [exact H|].
  destruct (si_step fl x L t T Hp H) as (A & B). destruct (sstep x L t) as [L' t']. cbn [fst snd] in *.
  destruct (sterm L') eqn:T'; [rewrite srun_term by exact T'; exact A|]. apply IH; [exact (B eq_refl)|exact A].
Qed.

(** *** What holds between two calls is kept *)
Definition fl2 (s : isave) : int := Int.and (sv_keep _ s) RMASK.
Lemma minv_fl s b : minvar s b -> fl_ok (fl2 s).
Proof. intros (H & _). exact (fl_restart _ FL0 fl_ok0 H). Qed.
Lemma fl_ok_mask f : fl_ok f -> Int.and f RMASK = f.
Proof. intros [H _]. exact H. Qed.

Lemma si_start s x : minvar s x -> (sv_next _ s < length x)%nat -> sv_st _ s <> O ->
  si (fl2 s) (map o2b x) (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)).
Proof.
  intros (_ & _ & _ & H1) Hn Hs. unfold si. cbn [sstart s_pi s_st s_sk]. rewrite nb_map. split; [lia|]. split; [lia|].
  destruct (sv_st _ s) as [|[|k]] eqn:E; [congruence| |].
  - cbn [slabel]. split; [reflexivity|]. destruct (H1 eq_refl) as (F & L). unfold fl2. rewrite (fl_ok_mask _ F). exact L.
  - do 25 (destruct k as [|k]; [cbn [slabel]; solve [exact I|split; [lia|left; reflexivity]]|]). exact I.
Qed.

Lemma scan_begins s x n t : minvar s x -> (sv_next _ s < length x)%nat -> sv_st _ s <> O ->
  srun (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) = (SEnd, t) ->
  begins (fl2 s) (map o2b x) (rqs (s_sk t) (fl2 s) (m_fo g) (m_fx g)).
Proof.
  intros I Hn Hs E. pose proof (si_run (fl2 s) (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) ltac:(cbn [sstart s_pi]; rewrite nb_map; lia) (si_start s x I Hn Hs)) as R.
  rewrite E in R. cbn [fst snd si] in R. destruct R as (_ & _ & Hp & [Hk|(Hk & C & L)]).
  - rewrite Hk, rqs0. left. exists 0. split; [reflexivity|]. split; [rewrite nb_map; lia|apply lead0].
  - right. exists (s_sk t). split; [reflexivity|]. split; [lia|auto].
Qed.
Lemma first_begins s x : minvar s x -> (sv_next _ s < length x)%nat -> sv_st _ s = O ->
  begins (sv_keep _ s) (map o2b x) (set_pi (S0 (sv_keep _ s)) (Z.of_nat (sv_next _ s))) /\ fl_ok (sv_keep _ s).
Proof.
  intros (_ & _ & H & _) Hn Hs. destruct (H Hs) as (F & L). split; [|exact F]. left. exists (Z.of_nat (sv_next _ s)). split; [reflexivity|]. split; [rewrite nb_map; lia|exact L].
Qed.

(** A scan that began on the request line or after it stays there. *)
Definition latel (L : slab) (t : ss) : Prop := match L with SQ RqBefore | SQ RqBeforeCr => False | SOod => 2 <= s_st t | _ => True end.
Lemma late_step x L t : latel L t -> latel (fst (sstep x L t)) (snd (sstep x L t)).
Proof.
  intros H. destruct L as [L|L| | |]; [destruct L|destruct L| | |]; try contradiction; cbv [sstep seol suri2 sval2 seat]; cbv zeta; cases_if; cbn; auto; lia.
Qed.
Lemma late_run x n : forall L t, latel L t -> latel (fst (srun x n L t)) (snd (srun x n L t)).
Proof.
  induction n as [|n IH]; intros L t H; [exact H|]. cbn [srun]. destruct (sterm L); [exact H|].
  pose proof (late_step x L t H). destruct (sstep x L t). apply IH. assumption.
Qed.
Lemma scan_st (s : isave) (x : octs) n t : sv_st _ s <> O -> sv_st _ s <> 1%nat ->
  srun (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) = (SOod, t) -> s_st t <> 0 /\ s_st t <> 1.
Proof.
  intros N0 N1 E. assert (L : latel (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s))).
  { destruct (sv_st _ s) as [|[|k]]; [congruence|congruence|]. do 25 (destruct k as [|k]; [exact I|]). exact I. }
  pose proof (late_run (map o2b x) n _ _ L) as R. rewrite E in R. cbn [fst snd latel] in R. lia.
Qed.

(** A call: nothing to read, a scan that waits or refuses, or a whole parse
    of what the buffer holds. *)
Theorem mcall_cases s x r : minvar s x -> mcall s x r ->
  (length x <= sv_next _ s)%nat /\ r = InWait _ s x \/
  (exists k p, r = InWait _ (ISave _ k p (sv_keep _ s)) x /\ p = length x /\
     (k = O -> fl_ok (sv_keep _ s) /\ lead (sv_keep _ s) (map o2b x) (Z.of_nat p) false) /\ (k = 1%nat -> fl_ok (sv_keep _ s) /\ lead (sv_keep _ s) (map o2b x) (Z.of_nat p) true)) \/
  (exists k p, r = InErr _ k p) \/
  (exists fl n1 n2, x <> [] /\ fl_ok fl /\ (fl = sv_keep _ s \/ fl = fl2 s) /\ to_in (WBUF (set_fl g fl) (map o2b x) n1 n2) (HW (set_fl g fl) (map o2b x) n1 n2) = Some r).
Proof.
  intros I H. destruct H as [H|r H Hs Hp|n t H Hs E|n t H Hs E|n t r H Hs E Hp].
  - left. auto.
  - right. right. right. destruct (first_begins s x I H Hs) as (B & F). apply (mpass_iff _ _ _ _ B) in Hp. destruct Hp as (n1 & n2 & Hp).
    exists (sv_keep _ s), n1, n2. split; [intros ->; cbn in H; lia|]. auto.
  - right. left. pose proof (si_run (fl2 s) (map o2b x) n (slabel (sv_st _ s)) (sstart (sv_st _ s) (sv_next _ s)) ltac:(cbn [sstart s_pi]; rewrite nb_map; lia) (si_start s x I H Hs)) as R.
    rewrite E in R. cbn [fst snd si] in R. destruct R as (_ & St & Pe & L0 & L1). rewrite nb_map in Pe.
    assert (Fk : (sv_st _ s = 1%nat -> fl_ok (sv_keep _ s)) /\ (sv_st _ s <> 1%nat -> s_st t <> 0 /\ s_st t <> 1)).
    { split; [intros E1; exact (proj1 (proj2 (proj2 (proj2 I)) E1))|]. intros N. apply (scan_st s x n t Hs N E). }
    do 2 eexists. split; [reflexivity|]. rewrite Pe, Nat2Z.id. split; [reflexivity|]. rewrite Pe in L0, L1.
    destruct (Nat.eq_dec (sv_st _ s) 1) as [E1|N].
    + pose proof (proj1 Fk E1) as F. unfold fl2 in L0, L1. rewrite (fl_ok_mask _ F) in L0, L1. split; intros K; (split; [exact F|]); [apply L0|apply L1]; lia.
    + destruct (proj2 Fk N) as (N0 & N1). split; intros K; lia.
  - right. right. left. eauto.
  - right. right. right. apply (mpass_iff _ _ _ _ (scan_begins s x n t I H Hs E)) in Hp. destruct Hp as (n1 & n2 & Hp).
    exists (fl2 s), n1, n2. split; [intros ->; cbn in H; lia|]. split; [exact (minv_fl _ _ I)|]. auto.
Qed.

(** ** [mach_inc] is an incremental stage in the sense of [HapInc] *)
Lemma stages_sub (C C' : hstages) : (forall x r, st_head C x r -> st_head C' x r) -> (forall x r, st_tlr C x r -> st_tlr C' x r) -> StagesOk C' -> StagesOk C.
Proof.
  intros H T [A1 A2 A3 A4 A5]. constructor.
  - intros x n st fl len l hs K. exact (A1 _ _ _ _ _ _ _ (H _ _ K)).
  - intros x n st fl len l hs K. exact (A2 _ _ _ _ _ _ _ (H _ _ K)).
  - intros c x y st fl len l hs r K L. exact (A3 _ _ _ _ _ _ _ _ _ (H _ _ K) (H _ _ L)).
  - intros x n ts K. exact (A4 _ _ _ (T _ _ K)).
  - intros c x y ts r K L. exact (A5 _ _ _ _ _ (T _ _ K) (T _ _ L)).
Qed.

Lemma to_in_wait X f s b : to_in X f = Some (InWait _ s b) -> exists rv w p fl cl bl l, f = FErr rv w p fl cl bl false l /\
  s = ISave _ (Z.to_nat w) (Z.to_nat p) fl /\ b = map b2o X.
Proof.
  destruct f as [rv w p fl cl bl [|] l|w p fl cl bl k tbl l|]; cbn [to_in proj_head]; try discriminate.
  - intros H. injection H as <- <-. do 7 eexists. split; [reflexivity|]. auto.
  - destruct (p_head P _ _ _ _); discriminate.
Qed.
Lemma to_in_done X f n st fl len l hs b : to_in X f = Some (InDone _ n st fl len l hs b) -> proj_head P X f = Some (HrDone n st fl len l hs) /\ b = map b2o X.
Proof.
  destruct f as [rv w p fl' cl bl [|] l'|w p fl' cl bl k tbl l'|]; cbn [to_in]; try discriminate;
    destruct (proj_head P X _) as [[| |]|]; try discriminate; intros H; injection H; intros; subst; auto.
Qed.

Lemma ne_nb (x : octs) : x <> [] -> 0 < nb (map o2b x).
Proof. intros H. rewrite nb_map. destruct x; [congruence|cbn [length]; lia]. Qed.

Theorem mach_inc_ok : IncOk _ fl_ok mach_inc.
Proof.
  constructor; cbn [mach_inc is_first is_call is_parse is_tlr is_inv].
  - intros fl F. apply stages_sub with (C' := mach_stages (set_fl g fl) P); [| |exact (mach_ok _ P (set_fl_ok g fl OK F))].
    + intros x r (b & H). cbn [st_head mach_stages is_parse mach_inc] in *. destruct x as [|a x]; [exact (proj1 H)|]. destruct H as (n1 & n2 & H & _). exists n1, n2. exact H.
    + intros x r H. exact H.
  - intros fl x n st fl' len l hs b F H. destruct x as [|a x]; [destruct H; discriminate|]. set (y := a :: x) in *.
    destruct H as (n1 & n2 & H & ->). pose proof (ne_nb y ltac:(discriminate)) as Hx. pose proof (set_fl_ok g fl OK F) as OK'.
    rewrite length_map, (WBUF_len _ OK' _ _ _ Hx), length_map. split; [reflexivity|].
    destruct (HW (set_fl g fl) (map o2b y) n1 n2) as [? ? ? ? ? ? [|] ?|w p f cl bl k tbl l0|] eqn:E; cbn [proj_head] in H; try discriminate.
    assert (En : n = Z.to_nat p) by (destruct (p_head P _ _ _ _); injection H; congruence). clear H.
    pose proof (HW_good _ OK' (map o2b y) n1 n2 Hx) as G. rewrite E in G. destruct G as (Gp & _).
    rewrite <- (firstn_skipn n (map o2b y)) in E |- *. set (c := firstn n (map o2b y)) in *. set (d := skipn n (map o2b y)) in *.
    assert (Nc : nb c = p) by (unfold nb, c in *; rewrite length_firstn; lia). rewrite <- Nc in E.
    assert (Hc : 0 < nb c) by lia. destruct (HW_own _ OK' _ _ _ _ _ _ _ _ _ _ _ Hc E) as (Xc & Lx & Q). destruct (Q d) as (_ & ->).
    assert (Ln : length c = n) by (unfold nb in Nc; lia). rewrite map_app, skipn_app, length_map, Lx, Ln, Nat.sub_diag, skipn_all2 by (rewrite length_map; lia).
    cbn [app skipn]. unfold d. rewrite skipn_map, map_map. rewrite (map_ext _ (fun z => z)) by (intros; apply b2o_o2b). apply map_id.
  - intros b. split; [apply keep_refl|]. split; [cbn; lia|]. split; intros H; [|discriminate H]. split; [exact fl_ok0|apply lead0].
  - intros s b d (I1 & I2 & I3 & I4). split; [exact I1|]. split; [rewrite length_app; lia|].
    split; intros H; [destruct (I3 H) as (F & L)|destruct (I4 H) as (F & L)]; (split; [exact F|]); rewrite map_app; apply lead_app; exact L.
  - intros s b s' b' I H. destruct (mcall_cases s b _ I H) as [(Hn & E)|[(k & p & E & Hp & K0 & K1)|[(k & p & E)|(fl & n1 & n2 & Hx & F & _ & E)]]].
    + injection E as <- <-. split; [exact I|]. split; [reflexivity|]. destruct I as (_ & I2 & _). lia.
    + injection E as -> ->. split; [|auto]. split; [exact (proj1 I)|]. cbn [sv_next sv_st sv_keep]. split; [lia|]. auto.
    + discriminate E.
    + destruct (to_in_wait _ _ _ _ E) as (rv & w & p & fl' & cl & bl & l & E1 & -> & ->). pose proof (ne_nb b Hx) as Hb.
      destruct (loud_wait fl _ n1 n2 _ _ _ _ _ _ _ F Hb E1) as (P1 & P2 & P3 & P4 & P5). rewrite nb_map in P1.
      assert (Lb : length (WBUF (set_fl g fl) (map o2b b) n1 n2) = length b) by (rewrite (WBUF_len _ (set_fl_ok g fl OK F) _ _ _ Hb), length_map; reflexivity).
      cbn [sv_next]. rewrite length_map, Lb, P1, Nat2Z.id. split; [|auto]. split; [exact P2|]. cbn [sv_next sv_st sv_keep]. rewrite length_map, Lb. split; [lia|]. rewrite o2b_b2o_map.
      split; intros Hw.
      * destruct (P3 ltac:(lia)) as (-> & L). rewrite (P5 ltac:(lia)), <- P1. auto.
      * destruct (P4 ltac:(lia)) as (-> & L). rewrite (P5 ltac:(lia)), <- P1. auto.
  - intros s b n st fl len l hs b' I H. destruct (mcall_cases s b _ I H) as [(_ & E)|[(k & p & E & _)|[(k & p & E)|(fl0 & n1 & n2 & Hx & F & _ & E)]]]; try discriminate E.
    destruct (to_in_done _ _ _ _ _ _ _ _ _ E) as (E1 & ->). exists fl0. split; [exact F|]. destruct b as [|a b]; [congruence|]. exists n1, n2. auto.
Qed.
End CALL.
