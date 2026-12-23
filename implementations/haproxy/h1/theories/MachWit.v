(** * IV108: the premises of [MachStage] hold together, and runs exist

    [cc_wit]: simple parsers of field values, written for this file, that
    meet [ccs_wf], [ccs_len] and [ccs_bits].  They are not the C
    functions: Transfer-Encoding knows only "chunked", Connection and
    Upgrade change nothing, no authority is refused.  With them the header
    and trailer stages of the label machine finish on real HTTP text
    ([mach_live]), refuse, and wait, and a chunked request that arrives in
    pieces has a finished run ([mach_run]).

    [P_wit] accepts every header section and keeps the trailers as they
    are.  So these are witnesses for an instance of the semantics: they
    show that the premises are not empty, not that this instance is
    HAProxy's own (the parsers are H8k1, the checks H8f). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Callee Mach MachH MachC HdRunM MachExt MachSim MachStage.
From HapFV Require HapOct HapChunk HapState HapObs HapWit.
Import ListNotations.
Local Open Scope Z_scope.

Definition dec (v : list byte) : option Z :=
  fold_left (fun o b => match o with
    | Some n => let d := Byte.unsigned b - 48 in if (0 <=? d) && (d <=? 9) && (n <? 2 ^ 59) then Some (10 * n + d) else None
    | None => None end) v (Some 0).

Definition cc_wit : ccs := mkCcs
  (fun v f => if ieqb v (s2bytes [99;104;117;110;107;101;100]) then (1, Int.or f (Int.repr 66050)) else (-1, Int.or f (Int.repr 512)))
  (fun v bl nf r fo fx =>
     match dec v with
     | Some n => if (nf =? 0) && negb (Z.of_nat (length v) =? 0) then (1, Int64.repr n, 0, Z.of_nat (length v), fo, fx) else (-1, bl, 0, 0, fo, fx)
     | None => (-1, bl, 0, 0, fo, fx) end)
  (fun v f => (f, Z.of_nat (length v), v))
  (fun v f r fo fx => (f, Z.of_nat (length v), v, fo, fx))
  (fun _ => false).

Definition g_wit : mcfg := MCfg (Int.repr 101) cc_wit FL0 Int.zero Int.zero.
Definition P_wit : mpost := MPost (fun _ _ _ _ => VGo) (fun ts => inl ts).

Theorem wit_cfg : mcfg_ok g_wit.
Proof.
  constructor; cbn [m_cc m_fl g_wit]; [| | |exact fl_ok0].
  - split; [|split].
    + intros v bl nf r fo fx. cbn [cl_c cc_wit]. destruct (dec v) as [n|]; [destruct (_ && _)|]; split; intros; try lia; try discriminate.
    + intros v f. cbn. lia.
    + intros v f r fo fx. cbn. lia.
  - split; intros; reflexivity.
  - split; [|split]; [|intros; reflexivity..]. intros v f. cbn [te_c cc_wit].
    destruct (ieqb _ _); cbn [snd]; (split; [apply keep_or; reflexivity|]); unfold te_link; intros H K.
    + change 66050 with (Z.lor 512 65538). unfold iand. rewrite Int.and_or_distrib_l. change (Int.and (Int.repr (Z.lor 512 65538)) (Int.repr 512)) with (Int.repr 512).
      apply negb_true_iff, Int.eq_false. intros E. apply (f_equal (fun z => Int.testbit z 9)) in E.
      rewrite Int.bits_or, Int.bits_zero in E by (vm_compute; split; congruence). change (Int.testbit (Int.repr 512) 9) with true in E. rewrite orb_true_r in E. discriminate.
    + rewrite iand_or_ne in K by reflexivity. unfold iand. rewrite Int.and_or_distrib_l, Int.and_idem.
      apply negb_true_iff, Int.eq_false. intros E. apply (f_equal (fun z => Int.testbit z 9)) in E.
      rewrite Int.bits_or, Int.bits_zero in E by (vm_compute; split; congruence). change (Int.testbit (Int.repr 512) 9) with true in E. rewrite orb_true_r in E. discriminate.
Qed.

Import Strings.Byte HapFV.HapOct HapFV.HapChunk HapFV.HapState HapFV.HapObs HapFV.HapWit.

Definition obs (l : list N) : octs := map (fun n => match Strings.Byte.of_N n with Some b => b | None => x00 end) l.
Definition crlf : octs := [oCR; oLF].
(** "POST /a HTTP/1.1", "Host: b", "Transfer-Encoding: chunked" *)
Definition t_line : octs := obs [80;79;83;84;32;47;97;32;72;84;84;80;47;49;46;49]%N ++ crlf.
Definition t_host : octs := obs [72;111;115;116;58;32;98]%N ++ crlf.
Definition t_te : octs := obs [84;114;97;110;115;102;101;114;45;69;110;99;111;100;105;110;103;58;32;99;104;117;110;107;101;100]%N ++ crlf.
Definition t_req : octs := t_line ++ t_host ++ t_te ++ crlf.
Definition t_tlr : octs := obs [88;58;32;121]%N ++ crlf ++ crlf.       (* "X: y" *)
Definition t_fields : list hfield :=
  [(obs [72;111;115;116]%N, obs [98]%N);
   (obs [84;114;97;110;115;102;101;114;45;69;110;99;111;100;105;110;103]%N, obs [99;104;117;110;107;101;100]%N)].

Local Notation MS := (mach_stages g_wit P_wit).
Local Notation l_req := (HLine (obs [80;79;83;84]%N) (obs [47;97]%N) (obs [72;84;84;80;47;49;46;49]%N)).

Ltac run_mach := cbn [st_head st_tlr mach_stages]; apply mach_head_ne; [discriminate|]; exists 200%nat, 200%nat; vm_compute; reflexivity.
Ltac run_tlr := cbn [st_head st_tlr mach_stages]; apply mach_tlr_ne; [discriminate|]; exists 200%nat; vm_compute; reflexivity.

(** A finished header section (the flags are [NO_PHDR], [CLEAN_CONN_HDR],
    [VER_11], [XFER_ENC], [CHNK] and [TE_CHUNKED]), a wait, and an error
    (a header line that starts with a colon). *)
Theorem mach_head_ex : st_head MS (t_req ++ [x33]) (HrDone (length t_req) MSize 71186 0 l_req t_fields).
Proof. run_mach. Qed.
Theorem mach_wait_ex : exists k p, st_head MS (t_line ++ t_host) (HrWait k p).
Proof. do 2 eexists. run_mach. Qed.
Theorem mach_err_ex : exists k p, st_head MS (t_line ++ [x3a]) (HrErr k p).
Proof. do 2 eexists. run_mach. Qed.
Theorem mach_tlr_ex : st_tlr MS (t_tlr ++ [x21]) (TrDone (length t_tlr) [(obs [88]%N, obs [121]%N)]).
Proof. run_tlr. Qed.

Theorem mach_live : StageLive MS.
Proof. split; [do 7 eexists; exact mach_head_ex|do 3 eexists; exact mach_tlr_ex]. Qed.

(** The request in three pieces: the header section is cut, and so is the
    data. *)
Definition p1 : octs := t_line ++ t_host.
Definition p2 : octs := t_te ++ crlf ++ [x33] ++ crlf ++ [x61; x62].                (* 3 CRLF ab *)
Definition p3 : octs := [x63] ++ crlf ++ [x30] ++ crlf ++ t_tlr ++ [x21].

Definition d2 : octs := [x33] ++ crlf ++ [x61; x62].

(** The run, on any stages that answer so. *)
Lemma run_of C k p : st_head C p1 (HrWait k p) -> st_head C (p1 ++ p2) (HrDone (length t_req) MSize 71186 0 l_req t_fields) ->
  st_tlr C (t_tlr ++ [x21]) (TrDone (length t_tlr) [(obs [88]%N, obs [121]%N)]) ->
  exists h q, HapRun C (hapreq0 p1) h q /\ q_state q = MDone /\ h_recvd h = p2 ++ p3 /\
  q_line q = Some l_req /\ q_hdrs q = t_fields /\ q_data q = [x61; x62; x63] /\ q_tlrs q = [(obs [88]%N, obs [121]%N)] /\ q_buf q = [x21].
Proof.
  intros W D T. assert (E1 : skipn (length t_req) (p1 ++ p2) = d2) by reflexivity.
  eexists _, _. split.
  - eapply hrun_step; [eapply SHeadWait; [reflexivity|reflexivity|exact W]|]. cbn [hapreq0 q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs].
    eapply hrun_step; [apply SRecv with (d := p2); reflexivity|]. cbn [q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs].
    eapply hrun_step; [eapply SHead; [reflexivity|reflexivity|exact D]|]. cbn [q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs]. rewrite E1.
    eapply hrun_step; [apply SSize with (r := 3) (n := 3%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|].
    cbn [N.eqb q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs]. change (skipn (Z.to_nat 3) d2) with [x61; x62].
    eapply hrun_step; [apply SData with (k := 2%nat); [reflexivity|reflexivity|le_c|le_c|le_c]|].
    cbn [q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs]. change (skipn 2 [x61; x62]) with (@nil byte). change (3 - N.of_nat 2)%N with 1%N. cbn [N.eqb Pos.eqb].
    eapply hrun_step; [apply SRecv with (d := p3); reflexivity|]. cbn [q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs].
    eapply hrun_step; [apply SData with (k := 1%nat); [reflexivity|reflexivity|le_c|le_c|le_c]|].
    cbn [q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs]. change (1 - N.of_nat 1)%N with 0%N. cbn [N.eqb]. change (hflag F_CHNK 71186) with true. cbn iota.
    eapply hrun_step; [apply SCrlf with (r := 2); [reflexivity|reflexivity|reflexivity|reflexivity]|]. unfold q_eat. cbn [q_buf q_state q_flags q_curr q_body q_next q_err q_line q_hdrs q_data q_tlrs].
    eapply hrun_step; [apply SSize with (r := 3) (n := 0%N); [reflexivity|reflexivity|vm_compute; auto|reflexivity]|].
    cbn [N.eqb q_buf q_state q_flags q_curr q_body q_next q_line q_hdrs q_data q_tlrs].
    eapply hrun_step; [eapply STlr; [reflexivity|reflexivity|exact T]|]. apply HRun0.
  - repeat split; reflexivity.
Qed.

Theorem mach_run : exists h q, HapRun MS (hapreq0 p1) h q /\ q_state q = MDone /\ h_recvd h = p2 ++ p3 /\
  q_line q = Some l_req /\ q_hdrs q = t_fields /\ q_data q = [x61; x62; x63] /\ q_tlrs q = [(obs [88]%N, obs [121]%N)] /\ q_buf q = [x21].
Proof.
  destruct mach_wait_ex as (k & p & W). apply (run_of MS k p W); [|exact mach_tlr_ex]. run_mach.
Qed.
