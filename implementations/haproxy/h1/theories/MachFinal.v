(** * IV145 to IV147, IV149: the interface on the label machine

    [HapFinal]'s relations over the header parser's machine: [mach_reports]
    is what a user of the semantics gets for any configuration that meets
    [mcfg_ok].  Then the audit of what is reached (IV145), all with the
    simple field parsers of [MachWit] and with callers that rewrote and
    undid nothing, so that the hypotheses of [quiet_same] are met too:
    - a request that was reported by a run whose call then returned
      without a stream ([reported_not_returned]);
    - complete requests: chunked with a trailer, in one piece and in three
      ([in_one], [in_pieces]); counted; without a body;
    - refusals in the body and in the trailer, and a size line that fills
      the buffer.  Those in the header section, and the other ends, are in
      [MachDemux]. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Callee Mach MachH MachC HdC HdRunM MachExt MachSim MachStage MachWit MachObs MachInc MachCatch MachDemux.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem HapFinal.
Import ListNotations.
Local Open Scope Z_scope.

Section DEM.
Variables (g : mcfg) (P : mpost) (cap : nat).
Hypothesis OK : mcfg_ok g.
Local Notation I := (mach_inc g P).
Local Notation QR := (QuietReports int Kq0 I cap).

Theorem mach_reports w r rest : Reports int I mrk cap w r rest -> exists k y m c wb,
  fl_ok k /\ length y = length w /\ (m <= length w)%nat /\ skipn m y = skipn m w /\ y = c ++ wb ++ rest /\ Reads (whole int I k) c wb r.
Proof. exact (reports_buffer int fl_ok I mrk cap (mach_inc_ok g P OK) (inc_undo g P) w r rest). Qed.

Theorem mach_history w r rest : Reports int I mrk cap w r rest -> exists k h0 b1 sv m more c wb,
  fl_ok k /\ w = h0 ++ more /\ HPoint int I mrk h0 b1 sv m /\ b1 ++ more = c ++ wb ++ rest /\ Reads (whole int I k) c wb r.
Proof. exact (reports_history int fl_ok I mrk cap (mach_inc_ok g P OK) (inc_undo g P) w r rest). Qed.

Theorem mach_returned w r rest : Reports int I mrk cap w r rest <-> Returned int I mrk cap w r rest.
Proof. exact (reports_returned int fl_ok I mrk cap (mach_inc_ok g P OK) (inc_undo g P) w r rest). Qed.

Theorem mach_quiet_exact w r rest : QR w r rest -> exists c wb, w = c ++ wb ++ rest /\ Reads (whole0 int I) c wb r.
Proof. exact (quiet_exact int fl_ok Kq0 I cap (mach_inc_ok g P OK) (mach_quiet_ok g P) w r rest). Qed.

Theorem mach_quiet_same w1 r1 rest1 w2 r2 rest2 z1 z2 : QR w1 r1 rest1 -> QR w2 r2 rest2 -> w1 ++ z1 = w2 ++ z2 ->
  r1 = r2 /\ rest1 ++ z1 = rest2 ++ z2.
Proof. exact (quiet_same int fl_ok Kq0 I cap (mach_inc_ok g P OK) (mach_quiet_ok g P) w1 r1 rest1 w2 r2 rest2 z1 z2). Qed.
End DEM.

(** ** Runs *)
Local Notation I0 := (mach_inc g_wit P_wit).
Local Notation Q0 := (quiet_stages int Kq0 I0).
Local Notation QRun := (DRun int Q0 (no_undo int)).
Local Notation QStep := (DStep int Q0 (no_undo int)).
Local Notation T0 := (whole int Q0 (sv_keep int (is_first int Q0))).
Local Notation l_req := (HLine (obs [80;79;83;84]%N) (obs [47;97]%N) (obs [72;84;84;80;47;49;46;49]%N)).
Local Notation x_tlr := [(obs [88]%N, obs [121]%N)].

(** A body call that touches nothing but what it reads. *)
Definition body_to (w : dst int) (ev : list hapev) (q : hapreq) : dst int :=
  set_body int w (q_state q) (q_curr q) (q_body q) (d_data int w ++ b_pay ev) (d_buf int w).
Lemma body_any cap w t rb ev q : BodyRun T0 (d_view int w t) ev q ->
  match rb with
  | RdOk u => q_err q = None /\ u = length (b_used ev) /\ BStop T0 q /\ (u <> O \/ t <> O)
  | RdErr s p => q_err q = Some (s, p)
  | RdLimit => q_err q = None /\ t = O /\ isfull cap (d_buf int w) /\ b_used ev = [] /\ q_state q = MSize /\ BWait T0 q
  end -> BodyCall int Q0 cap w t rb ev (body_to w ev q).
Proof.
  intros R X. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [body_to d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data int w ++ b_pay ev); split; reflexivity|].
  destruct rb; [|exact X|exact X]. destruct X as (E & U & S & N). split; [exact E|]. split; [exact U|]. split; [left; exact S|]. intros (Z & Z' & _). destruct N as [N|N]; contradiction.
Qed.

Ltac pass := exists 300%nat, 300%nat; vm_compute; reflexivity.
Ltac le_c := apply Nat.leb_le; vm_compute; reflexivity.
Ltac first_done := split; [apply CFirst; [vm_compute; lia|reflexivity|]; pass|exact Logic.I].
(** One step more; the state is computed. *)
Ltac step_with R s := let R' := fresh in pose proof (DRunS _ _ _ _ _ _ _ _ _ R s) as R'; clear R; rename R' into R;
  match type of R with DRun ?K ?C ?rk ?cap ?b ?tr (?o, ?w) =>
    let o1 := eval vm_compute in o in let w1 := eval vm_compute in w in
    let E := fresh in assert (E : (o, w) = (o1, w1)) by (vm_compute; reflexivity); let R2 := fresh in pose proof (eq_ind (o, w) (fun x => DRun K C rk cap b tr x) R (o1, w1) E) as R2; clear R E; rename R2 into R; cbv beta in R end.
Ltac enter R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XEnter int Q0 (no_undo int) cap w eq_refl) as S; step_with R S; clear S end.
Ltac leave R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLeave ?t ?c, ?w) => pose proof (XLeave int Q0 (no_undo int) cap w t c ltac:(discriminate)) as S; step_with R S; clear S end.
Ltac recv R d := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XRecv int Q0 (no_undo int) cap w d (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_c)) as S; step_with R S; clear S end.
Ltac head R H := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    match type of H with is_call _ _ ?sv _ (InDone _ ?n ?st ?fl ?len ?l ?hs ?b) =>
      let k := eval vm_compute in (HapInc.sv_st _ sv) in
      pose proof (XHead int Q0 (no_undo int) cap w t k n st fl len l hs b eq_refl ltac:(discriminate) H) as S; step_with R S; clear S end end.
Ltac fin R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => pose proof (XDone int Q0 (no_undo int) cap w t eq_refl) as S; step_with R S; clear S end; leave R.
Ltac report R := do 4 eexists; split; [exact R|]; repeat split; vm_compute; reflexivity.

(** *** One request, two ways to arrive *)
Definition r_chk : hreq := HReqd l_req t_fields 71186 [x61; x62; x63] x_tlr.
Lemma quiet_1 : is_call int Q0 (ISave _ 0 0 FL0) p1 (InWait _ s1 p1).
Proof. split; [exact call_1|]. split; [reflexivity|vm_compute; reflexivity]. Qed.
Lemma quiet_2 : is_call int Q0 s1 (p1 ++ p2) (InDone _ (length t_req) MSize 71186 0 l_req t_fields (p1 ++ p2)).
Proof. split; [exact call_2|exact Logic.I]. Qed.

Ltac size_ r0 n0 := eapply br_size with (r := r0) (n := n0); [reflexivity|reflexivity|vm_compute; auto|reflexivity].
Ltac data_ k0 := eapply br_data with (k := k0); [reflexivity|reflexivity|le_c|le_c|vm_compute; discriminate].
Ltac crlf_ := eapply br_crlf with (r := 2); [reflexivity|reflexivity|reflexivity|vm_compute; auto|reflexivity].
Ltac body R tac := let S := fresh in let Q := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    eassert (Q : BodyRun T0 (d_view int w t) _ _) by tac;
    match type of Q with BodyRun _ _ ?ev ?q =>
      assert (S : BodyCall int Q0 cap w t (RdOk (length (b_used ev))) ev (body_to w ev q))
        by (apply (body_any cap w t (RdOk (length (b_used ev))) ev q Q); split; [reflexivity|]; split; [reflexivity|]; split;
            [first [apply wait_data; [reflexivity|reflexivity|discriminate] | right; right; first [left; reflexivity | right; reflexivity]] | left; vm_compute; discriminate]) end;
    apply (XBody int Q0 (no_undo int) cap w t) in S; [|unfold inbody; cbn; auto; fail]; step_with R S; clear S Q end.
Ltac trailer R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    pose proof (XTlr int Q0 (no_undo int) cap w t (length t_tlr) x_tlr eq_refl ltac:(discriminate) mach_tlr_ex) as S; step_with R S; clear S end.

Theorem in_pieces : QuietReports int Kq0 I0 1024 (p1 ++ p2 ++ p3) r_chk [x21].
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 [] ltac:(cbn; lia)) as R. recv R p1. enter R.
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) =>
    pose proof (XHeadWait int Q0 (no_undo int) cap w 0 0 s1 p1 eq_refl ltac:(discriminate) quiet_1 ltac:(intros (_ & H); apply Nat.leb_le in H; vm_compute in H; discriminate H)) as S; step_with R S; clear S end.
  leave R. recv R p2. enter R. head R quiet_2. body R ltac:(eapply br_app; [size_ 3 3%N|data_ 2%nat]). leave R.
  recv R p3. enter R. body R ltac:(eapply br_app; [data_ 1%nat|eapply br_app; [crlf_|size_ 3 0%N]]). trailer R. fin R. report R.
Qed.

Lemma quiet_all : is_call int Q0 (ISave _ 0 0 FL0) (p1 ++ p2 ++ p3) (InDone _ (length t_req) MSize 71186 0 l_req t_fields (p1 ++ p2 ++ p3)).
Proof. first_done. Qed.
Theorem in_one : QuietReports int Kq0 I0 1024 (p1 ++ p2 ++ p3) r_chk [x21].
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 (p1 ++ p2 ++ p3) ltac:(le_c)) as R. enter R. head R quiet_all.
  body R ltac:(eapply br_app; [size_ 3 3%N|eapply br_app; [data_ 3%nat|eapply br_app; [crlf_|size_ 3 0%N]]]). trailer R. fin R. report R.
Qed.

(** *** The other body kinds *)
Definition t_cnt : octs := t_line ++ t_host ++ obs [67;111;110;116;101;110;116;45;76;101;110;103;116;104;58;32;50]%N ++ crlf ++ crlf.
Definition f_cnt : list hfield := [(obs [72;111;115;116]%N, obs [98]%N); (obs [67;111;110;116;101;110;116;45;76;101;110;103;116;104]%N, obs [50]%N)].
Lemma quiet_cnt : is_call int Q0 (ISave _ 0 0 FL0) (t_cnt ++ [x68; x69; x21]) (InDone _ (length t_cnt) MData 5137 2 l_req f_cnt (t_cnt ++ [x68; x69; x21])).
Proof. first_done. Qed.
(** "Content-Length: 2", "hi", and one octet more. *)
Theorem counted : QuietReports int Kq0 I0 1024 (t_cnt ++ [x68; x69; x21]) (HReqd l_req f_cnt 5137 [x68; x69] []) [x21].
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 (t_cnt ++ [x68; x69; x21]) ltac:(le_c)) as R. enter R. head R quiet_cnt.
  body R ltac:(data_ 2%nat). fin R. report R.
Qed.

Definition t_get : octs := obs [71;69;84;32;47;32;72;84;84;80;47;49;46;49]%N ++ crlf ++ t_host ++ crlf.
Local Notation l_get := (HLine (obs [71;69;84]%N) (obs [47]%N) (obs [72;84;84;80;47;49;46;49]%N)).
Lemma quiet_get : is_call int Q0 (ISave _ 0 0 FL0) (t_get ++ [x47]) (InDone _ (length t_get) MDone 5136 0 l_get [(obs [72;111;115;116]%N, obs [98]%N)] (t_get ++ [x47])).
Proof. first_done. Qed.
(** "GET /", no body, and the first octet of what follows. *)
Theorem no_body : QuietReports int Kq0 I0 1024 (t_get ++ [x47]) (HReqd l_get [(obs [72;111;115;116]%N, obs [98]%N)] 5136 [] []) [x47].
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 (t_get ++ [x47]) ltac:(le_c)) as R. enter R. head R quiet_get. fin R. report R.
Qed.

(** The same input: parsing completed, so the request is reported, and yet
    this run's call returns without a stream. *)
Theorem reported_not_returned : exists tr t c w w', QRun 1024 (t_get ++ [x47]) tr (LLeave t c, w) /\ d_stat int w = DBlk /\
  QStep 1024 (LLeave t c, w) (DNoStream int) (LOut, w') /\ d_stat int w' = DOther.
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 (t_get ++ [x47]) ltac:(le_c)) as R. enter R. head R quiet_get.
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => pose proof (XDone int Q0 (no_undo int) cap w t eq_refl) as S; step_with R S; clear S end.
  do 5 eexists. split; [exact R|]. split; [reflexivity|]. split; [apply XNoStream; [intros k; discriminate|reflexivity]|reflexivity].
Qed.

(** *** Refusals after the header section, and a limit *)
Lemma quiet_g : is_call int Q0 (ISave _ 0 0 FL0) (t_req ++ [x67]) (InDone _ (length t_req) MSize 71186 0 l_req t_fields (t_req ++ [x67])).
Proof. first_done. Qed.
(** "g" is no chunk size. *)
Theorem body_refused : exists tr w p, QRun 1024 (t_req ++ [x67]) tr (LOut, w) /\ d_stat int w = DRefuse MSize p.
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 (t_req ++ [x67]) ltac:(le_c)) as R. enter R. head R quiet_g.
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    pose proof (br_size_err0 T0 (d_view int w t) (-1) 0 eq_refl eq_refl eq_refl ltac:(vm_compute; auto) eq_refl) as Q;
    match type of Q with BodyRun _ _ ?ev ?q =>
      pose proof (XBodyErr int Q0 (no_undo int) cap w t MSize 0 ev _ (or_introl eq_refl) (body_any cap w t (RdErr MSize 0) ev q Q eq_refl)) as S end end.
  do 3 eexists. split; [eapply DRunS; [exact R|exact S]|reflexivity].
Qed.

Definition c_bad : octs := t_req ++ [x30] ++ crlf ++ [x3a].
Lemma quiet_c : is_call int Q0 (ISave _ 0 0 FL0) c_bad (InDone _ (length t_req) MSize 71186 0 l_req t_fields c_bad).
Proof. first_done. Qed.
(** A trailer line that begins with a colon. *)
Theorem trailer_refused : exists tr w, QRun 1024 c_bad tr (LOut, w) /\ d_stat int w = DRefuse MTlr 0.
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 1024 c_bad ltac:(le_c)) as R. enter R. head R quiet_c. body R ltac:(size_ 3 0%N).
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    pose proof (XTlrErr int Q0 (no_undo int) cap w t 0 eq_refl ltac:(discriminate) ltac:(exists 300%nat; vm_compute; reflexivity)) as S end.
  do 2 eexists. split; [eapply DRunS; [exact R|exact S]|reflexivity].
Qed.

(** "3;aa...", as long as the buffer, does not end: a limit, not a refusal. *)
Definition c_ext : octs := [x33; x3b] ++ repeat x61 55.
Lemma quiet_h : is_call int Q0 (ISave _ 0 0 FL0) t_req (InDone _ (length t_req) MSize 71186 0 l_req t_fields t_req).
Proof. first_done. Qed.
Theorem body_limited : exists tr w, QRun 57 t_req tr (LOut, w) /\ d_stat int w = DLimit.
Proof.
  pose proof (DRun0 int Q0 (no_undo int) 57 t_req ltac:(le_c)) as R. enter R. head R quiet_h.
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    pose proof (br_nil T0 (d_view int w t) eq_refl) as Q;
    match type of Q with BodyRun _ _ ?ev ?q =>
      assert (B : BodyCall int Q0 cap w t (RdOk 0) ev (body_to w ev q)) by
        (apply (body_any cap w t (RdOk 0) ev q Q); split; [reflexivity|]; split; [reflexivity|]; split; [left; apply wait_empty; [reflexivity|reflexivity|left; reflexivity]|right; discriminate]) end;
    pose proof (XBody int Q0 (no_undo int) cap w t _ _ _ (or_introl eq_refl) B) as S; step_with R S; clear S Q B end.
  leave R. recv R c_ext. enter R.
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    pose proof (br_nil T0 (d_view int w t) eq_refl) as Q;
    match type of Q with BodyRun _ _ ?ev ?q =>
      assert (W : BWait T0 q) by exact (SSizeWait T0 q 0 0 eq_refl eq_refl ltac:(vm_compute; auto) eq_refl);
      assert (B : BodyCall int Q0 cap w t RdLimit ev (body_to w ev q)) by
        (apply (body_any cap w t RdLimit ev q Q); split; [reflexivity|]; split; [reflexivity|]; split; [le_c|]; split; [reflexivity|]; split; [reflexivity|exact W]) end;
    pose proof (XBodyLimit int Q0 (no_undo int) cap w t _ _ (or_introl eq_refl) B) as S end.
  do 2 eexists. split; [eapply DRunS; [exact R|exact S]|reflexivity].
Qed.
