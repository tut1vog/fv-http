(** * IV130: runs of the incremental stage, and what does not hold

    With the simple field parsers of [MachWit]:
    - [resumed]: a header section that arrives in two pieces, cut between
      two lines, finishes in the second call; the run is quiet;
    - [cut_in_line]: the same, cut inside a field value;
    - [delayed]: a resumed call can wait where one call on the same octets
      refuses.  So [HapInc.Prompt] is false, and that a run waits does not
      say that its input is still acceptable.

    With [conn_tr], a transcription of [h1_parse_connection_header]
    (haproxy/src/h1.c, 230-285) that no proof connects to the C code:
    - [conn_twice]: applied to what it has left in the buffer it gives
      another value than the first time ("foo " and then "foo"; "," and
      then nothing);
    - [rewritten]: a run whose fields are not those of one call on the same
      octets.  The run is not quiet: the waiting call rewrote the value.
    So the hypothesis of [HapIncObs.quiet_result] is used, and equality with
    one call on the input cannot be asked of every run.  The values differ
    in blanks and empty list members only; nothing is said here about
    another reader of the same octets. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Callee Mach MachH MachC HdC HdRunM MachExt MachSim MachStage MachWit MachCnt MachInc MachCatch.
From HapFV Require HapOct HapState HapInc.
Import ListNotations.
Local Open Scope Z_scope.

(** ** [h1_parse_connection_header] *)

(** [http_find_hdr_value_end(s, e)]: the next comma that is not in a quoted
    string, or the end. *)
Fixpoint vend (f : nat) (b : list byte) (i e : Z) (quoted qd : bool) : Z :=
  match f with
  | O => e
  | S f' =>
      if e <=? i then e
      else let c := sgn b i in
      if qd then vend f' b (i + 1) e quoted false
      else if quoted then (if c =? 92 then vend f' b (i + 1) e true true else vend f' b (i + 1) e (negb (c =? 34)) false)
      else if c =? 34 then vend f' b (i + 1) e true false
      else if c =? 44 then i else vend f' b (i + 1) e false false
  end.
Fixpoint wtrim (f : nat) (b : list byte) (a l : Z) : Z :=
  match f with O => l | S f' => if (0 <? l) && cls b (a + l - 1) 4 then wtrim f' b a (l - 1) else l end.

Definition s_ka : list byte := s2bytes [107;101;101;112;45;97;108;105;118;101].
Definition s_clo : list byte := s2bytes [99;108;111;115;101].
Definition s_up : list byte := s2bytes [117;112;103;114;97;100;101].

(** The loop: [b] the octets of the value, [len] is [value->len], [p] and
    [w] are [p] and [word.ptr] after [++word.ptr]; [c]: CLEAN_CONN_HDR. *)
Fixpoint cloop (f : nat) (c : bool) (e : Z) (b : list byte) (fl : int) (len p w : Z) : int * Z * list byte :=
  match f with
  | O => (fl, len, b)
  | S f' =>
      if e <=? w then (fl, len, b)
      else if cls b w 4 then cloop f' c e b fl len p (w + 1)
      else
        let n := vend (length b) b w e false false in
        let wl := wtrim (length b) b w (n - w) in
        let word := MachC.sub b w wl in
        let fl1 := if ieqb word s_ka then Int.or fl (Int.repr 64) else if ieqb word s_clo then Int.or fl (Int.repr 32)
                   else if ieqb word s_up then Int.or fl (Int.repr 128) else fl in
        if c && negb (ieqb word s_ka || ieqb word s_clo) then
          if len =? p then cloop f' c e b fl1 n n (n + 1)
          else
            let len1 := if len =? 0 then 0 else len + 1 in
            let b1 := if len =? 0 then b else rplc b len [Byte.repr 44] in
            let k := Z.min wl (e - len1) in
            cloop f' c e (rplc b1 len1 (firstn (Z.to_nat k) word)) fl1 (len1 + k) n (n + 1)
        else cloop f' c e b fl1 len n (n + 1)
  end.
Definition conn_tr (v : list byte) (fl : int) : int * Z * list byte :=
  let e := Z.of_nat (length v) in
  let c := negb (Int.eq (Int.and fl (Int.repr 4096)) Int.zero) in
  let '(fl1, len, b) := cloop (length v) c e v fl (if c then 0 else e) 0 0 in
  (fl1, len, if c then rplc b len (repeat (Byte.repr 32) (Z.to_nat (e - len))) else b).

(** *** It meets the premises on the parser *)
Lemma vend_range f b e : forall i q d, i <= e -> i <= vend f b i e q d <= e.
Proof.
  induction f as [|f IH]; intros i q d H; cbn [vend]; [lia|]. destruct (e <=? i) eqn:E; [lia|]. apply Z.leb_gt in E. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; try lia;
    match goal with |- _ <= vend f b _ _ ?q ?d <= _ => pose proof (IH (i + 1) q d ltac:(lia)); lia end.
Qed.
Lemma wtrim_range f b a : forall l, 0 <= l -> 0 <= wtrim f b a l <= l.
Proof.
  induction f as [|f IH]; intros l H; cbn [wtrim]; [lia|]. destruct (0 <? l) eqn:E; cbn [andb]; [|lia]. apply Z.ltb_lt in E.
  destruct (cls _ _ _); [pose proof (IH (l - 1) ltac:(lia)); lia|lia].
Qed.

Lemma cloop_ok c e f : forall b fl len p w, Z.of_nat (length b) = e -> (c = true -> 0 <= len <= p) -> (c = false -> len = e) -> 0 <= p <= w -> (0 < p -> p < w) -> (w <= e \/ p <= e) -> 0 <= p <= e ->
  let '(fl1, len1, b1) := cloop f c e b fl len p w in Z.of_nat (length b1) = e /\ 0 <= len1 <= e /\ keep 32271 fl1 fl.
Proof.
  induction f as [|f IH]; intros b fl len p w Lb Hc Hf Hp Hp1 _ Hpe; cbn [cloop].
  { split; [exact Lb|]. split; [destruct c; [specialize (Hc eq_refl)|specialize (Hf eq_refl)]; lia|apply keep_refl]. }
  destruct (e <=? w) eqn:Ew.
  { split; [exact Lb|]. split; [destruct c; [specialize (Hc eq_refl)|specialize (Hf eq_refl)]; lia|apply keep_refl]. }
  apply Z.leb_gt in Ew. destruct (cls b w 4); [apply IH; try assumption; lia|]. cbv zeta.
  pose proof (vend_range (length b) b e w false false ltac:(lia)) as Rn. set (n := vend _ _ _ _ _ _) in *.
  pose proof (wtrim_range (length b) b w (n - w) ltac:(lia)) as Rw. set (wl := wtrim _ _ _ _) in *.
  assert (Lw : Z.of_nat (length (MachC.sub b w wl)) = wl) by (apply sub_len; lia). set (word := MachC.sub b w wl) in *.
  set (fl1 := if ieqb word s_ka then _ else _).
  assert (K1 : keep 32271 fl1 fl) by (unfold fl1; repeat match goal with |- context [if ?q then _ else _] => destruct q end; try apply keep_refl; apply keep_or; reflexivity).
  assert (Go : forall b' len' , Z.of_nat (length b') = e -> (c = true -> 0 <= len' <= n) -> (c = false -> len' = e) ->
    let '(fl2, len2, b2) := cloop f c e b' fl1 len' n (n + 1) in Z.of_nat (length b2) = e /\ 0 <= len2 <= e /\ keep 32271 fl2 fl).
  { intros b' len' L' C' F'. pose proof (IH b' fl1 len' n (n + 1) L' C' F' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Q.
    destruct (cloop f c e b' fl1 len' n (n + 1)) as [[fl2 len2] b2]. destruct Q as (Q1 & Q2 & Q3). split; [exact Q1|]. split; [exact Q2|]. exact (keep_trans _ _ _ _ Q3 K1). }
  destruct c; cbn [andb]; [|apply Go; auto; discriminate]. specialize (Hc eq_refl).
  destruct (negb _); [|apply Go; [exact Lb|lia|discriminate]].
  destruct (len =? p) eqn:Ep; [apply Go; [exact Lb|lia|discriminate]|]. apply Z.eqb_neq in Ep.
  set (len1 := if len =? 0 then 0 else len + 1). assert (R1 : 0 <= len1 <= p) by (unfold len1; destruct (len =? 0); lia).
  set (b1 := if len =? 0 then b else rplc b len [Byte.repr 44]).
  assert (L1 : Z.of_nat (length b1) = e) by (unfold b1; destruct (len =? 0); [exact Lb|]; rewrite rplc_len; [exact Lb|lia|unfold nb; cbn [length]; lia]).
  set (k := Z.min wl (e - len1)). assert (Rk : 0 <= k <= wl /\ len1 + k <= e) by (unfold k; lia).
  assert (Lk : Z.of_nat (length (firstn (Z.to_nat k) word)) = k) by (rewrite length_firstn; lia).
  apply Go; [rewrite rplc_len; [exact L1|lia|unfold nb; lia]|lia|discriminate].
Qed.

Lemma conn_tr_ok v fl : let '(fl1, len, b) := conn_tr v fl in length b = length v /\ 0 <= len <= Z.of_nat (length v) /\ keep 32271 fl1 fl.
Proof.
  unfold conn_tr. cbv zeta. set (c := negb _). set (e := Z.of_nat (length v)).
  pose proof (cloop_ok c e (length v) v fl (if c then 0 else e) 0 0 eq_refl ltac:(intros ->; lia) ltac:(intros ->; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Q.
  destruct (cloop _ _ _ _ _ _ _ _) as [[fl1 len] b]. destruct Q as (Q1 & Q2 & Q3). split; [|auto]. destruct c; [|unfold e in *; lia].
  rewrite rplc_len; [unfold e in *; lia|lia|unfold nb; rewrite repeat_length; lia].
Qed.

Definition cc_conn : ccs := mkCcs (te_c cc_wit) (cl_c cc_wit) conn_tr (upg_c cc_wit) (auth_c cc_wit).
Definition g_conn : mcfg := MCfg (Int.repr 101) cc_conn FL0 Int.zero Int.zero.
Theorem conn_cfg : mcfg_ok g_conn.
Proof.
  destruct wit_cfg as [W L B F]. constructor; cbn [m_cc m_fl g_conn]; [| | |exact fl_ok0].
  - destruct W as (W1 & _ & W3). split; [exact W1|]. split; [|exact W3]. intros v fl. cbn [conn_c cc_conn]. pose proof (conn_tr_ok v fl) as Q. destruct (conn_tr v fl) as [[? ?] ?]. tauto.
  - destruct L as (_ & L2). split; [|exact L2]. intros v fl. cbn [conn_c cc_conn]. pose proof (conn_tr_ok v fl) as Q. destruct (conn_tr v fl) as [[? ?] ?]. tauto.
  - destruct B as (B1 & _ & B3). split; [exact B1|]. split; [|exact B3]. intros v fl. cbn [conn_c cc_conn]. pose proof (conn_tr_ok v fl) as Q. destruct (conn_tr v fl) as [[? ?] ?]. cbn [fst]. tauto.
Qed.

(** *** Twice is not once *)
Definition trimr (v : list byte) : list byte := MachC.sub v 0 (wtrim (length v) v 0 (Z.of_nat (length v))).
Definition cval (v : list byte) (fl : int) : list byte := let '(_, len, b) := conn_tr v fl in MachC.sub b 0 len.
Definition cbuf (v : list byte) (fl : int) : list byte := trimr (snd (conn_tr v fl)).
Definition v_foo : list byte := s2bytes [102;111;111;32;44;32;99;108;111;115;101].   (* "foo , close" *)
Definition v_com : list byte := s2bytes [44;44;99;108;111;115;101].                  (* ",,close" *)
Theorem conn_twice :
  cval v_foo FL0 = s2bytes [102;111;111;32] /\ cval (cbuf v_foo FL0) FL0 = s2bytes [102;111;111] /\
  cval v_com FL0 = s2bytes [44] /\ cval (cbuf v_com FL0) FL0 = [].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Runs *)
Import Strings.Byte HapFV.HapOct HapFV.HapState HapFV.HapInc.

Ltac pass := exists 300%nat, 300%nat; vm_compute; reflexivity.
Ltac first_call := apply CFirst; [vm_compute; lia|reflexivity|]; pass.
Ltac again k := eapply CAgain with (n := k); [vm_compute; lia|discriminate|vm_compute; reflexivity|]; pass.

Local Notation I0 := (mach_inc g_wit P_wit).
Local Notation l_req := (HLine (obs [80;79;83;84]%N) (obs [47;97]%N) (obs [72;84;84;80;47;49;46;49]%N)).

(** "POST /a HTTP/1.1", "Host: b" | "Transfer-Encoding: chunked", empty *)
Theorem resumed : exists s b', Quiet _ I0 Kq0 (p1 ++ t_te ++ crlf) s /\ sv_st _ s <> O /\
  is_call _ I0 s (p1 ++ t_te ++ crlf) (InDone _ (length t_req) MSize 71186 0 l_req t_fields b').
Proof.
  eexists _, _. split; [|split].
  - apply QRecv. eapply QWait; [apply QBegin| |].
    + cbn [mach_inc is_call is_first]. first_call.
    + vm_compute. reflexivity.
  - discriminate.
  - cbn [mach_inc is_call]. again 300%nat.
Qed.

(** The cut inside "chunked". *)
Definition t_te1 : octs := firstn 22 t_te.
Definition t_te2 : octs := skipn 22 t_te.
Theorem cut_in_line : exists s b', Quiet _ I0 Kq0 ((p1 ++ t_te1) ++ t_te2 ++ crlf) s /\ sv_st _ s = 22%nat /\
  is_call _ I0 s ((p1 ++ t_te1) ++ t_te2 ++ crlf) (InDone _ (length t_req) MSize 71186 0 l_req t_fields b').
Proof.
  eexists _, _. split; [|split].
  - apply QRecv. eapply QWait; [apply QBegin| |].
    + cbn [mach_inc is_call is_first]. first_call.
    + vm_compute. reflexivity.
  - reflexivity.
  - cbn [mach_inc is_call]. again 300%nat.
Qed.

(** "Host: b" | "Host: c", "X": one call refuses the second Host, the
    resumed call waits. *)
Definition t_host2 : octs := obs [72;111;115;116;58;32;99]%N ++ crlf ++ [x58].
Theorem delayed : exists s, Quiet _ I0 Kq0 (p1 ++ t_host2) s /\
  (exists k p, st_head (whole0 _ I0) (p1 ++ t_host2) (HrErr k p)) /\ exists s', is_call _ I0 s (p1 ++ t_host2) (InWait _ s' (p1 ++ t_host2)).
Proof.
  eexists. split; [|split].
  - apply QRecv. eapply QWait; [apply QBegin| |].
    + cbn [mach_inc is_call is_first]. first_call.
    + vm_compute. reflexivity.
  - do 2 eexists. cbn [whole0 whole st_head]. eexists. cbn [mach_inc is_parse]. exists 300%nat, 300%nat. split; [vm_compute; reflexivity|reflexivity].
  - eexists. cbn [mach_inc is_call]. eapply CScanWait with (n := 300%nat); [vm_compute; lia|discriminate|vm_compute; reflexivity].
Qed.

Corollary not_prompt : ~ Prompt _ I0 Kq0.
Proof.
  intros Pr. destruct delayed as (s & Q & (k & p & E) & s' & W). destruct (Pr _ _ _ _ Q E) as (k' & p' & R).
  discriminate (mcall_fun g_wit P_wit _ _ _ _ (proj1 (quiet_sync g_wit P_wit wit_cfg eq_refl _ _ Q)) W R).
Qed.

(** The premise on the counters is met. *)
Theorem wit_cnt : ccs_cnt cc_wit /\ ccs_cnt cc_conn.
Proof.
  assert (H : ccs_cnt cc_wit).
  { split; [|reflexivity]. intros v bl nf r fo fx fo' fx'. cbn [cl_c cc_wit]. destruct (dec v); [destruct (_ && _)|]; reflexivity. }
  split; [exact H|]. destruct H as (A & B). split; assumption.
Qed.

(** ** A run that rewrote a value *)
Local Notation I1 := (mach_inc g_conn P_wit).
(** "POST /a HTTP/1.1", "Connection: foo , close", | empty *)
Definition t_conn : octs := obs [67;111;110;110;101;99;116;105;111;110;58;32;102;111;111;32;44;32;99;108;111;115;101]%N ++ crlf ++ [x0d].
Definition n_conn : octs := obs [67;111;110;110;101;99;116;105;111;110]%N.
Theorem rewritten : exists b s n st fl len l b' st1 fl1 len1 l1,
  IncRun _ I1 (IPoint _ (t_line ++ t_conn ++ [oLF]) b s) /\
  is_call _ I1 s b (InDone _ n st fl len l [(n_conn, obs [102;111;111]%N)] b') /\
  st_head (whole0 _ I1) (t_line ++ t_conn ++ [oLF]) (HrDone n st1 fl1 len1 l1 [(n_conn, obs [102;111;111;32]%N)]).
Proof.
  do 12 eexists. split; [|split].
  - rewrite app_assoc. eapply IRecv. eapply IWait; [apply IBegin|]. cbn [mach_inc is_call is_first]. first_call.
  - cbn [mach_inc is_call]. again 300%nat.
  - cbn [whole0 whole st_head]. eexists. cbn [mach_inc is_parse]. exists 300%nat, 300%nat. split; [vm_compute; reflexivity|reflexivity].
Qed.
