(** * The premises of [HeadMain] hold together

    [cc_ref]: parsers of field values, written for this file from the
    reference's own functions, that meet [ccs_wf], [ccs_len], [ccs_bits]
    and [CcRead].  They are not the C functions (H8k1): Transfer-Encoding
    knows only "chunked", Content-Length one number.  [P_ref]: checks after
    the parser that meet [PostRead]; they accept "HTTP/1.1" only, and
    refuse a foreign transfer coding or an upgrade.  So [mach_reads]
    applies to this instance ([ref_reads]), and a request with a counted
    body has a finished call ([ref_done]). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach MachH MachC HdRunM MachExt MachSim MachStage.
From HapFV Require Import HapOct HapState.
From FvHapBridge Require Import HeadSpec.
From FvH1B Require Import HeadBase HeadRq HeadHd HeadUri HeadLast HeadMain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** A rewritten list is not longer than the old one *)
Lemma fve_len x : forall q e, (length (fst (fve q e x)) + length (snd (fve q e x)) = length x)%nat.
Proof.
  induction x as [|b x IH]; intros q e; [reflexivity|]. cbn [fve]. unfold cons1.
  destruct e; [cbn [fst snd length]; rewrite <- (IH q false); lia|]. destruct q.
  - destruct (byte_eqb b _); [cbn [fst snd length]; rewrite <- (IH true true); lia|]. destruct (byte_eqb b _); cbn [fst snd length]; [rewrite <- (IH false false)|rewrite <- (IH true false)]; lia.
  - destruct (byte_eqb b _); [cbn [fst snd length]; rewrite <- (IH true false); lia|]. destruct (byte_eqb b _); cbn [fst snd length]; [lia|rewrite <- (IH false false); lia].
Qed.
Lemma lskip_len u : (length (lskip u) <= length u)%nat.
Proof. induction u as [|b u IH]; [auto|]. cbn [lskip]. destruct (hap_lws b); cbn [length]; lia. Qed.
Lemma rtrim_len u : (length (rtrim_lws u) <= length u)%nat.
Proof. unfold rtrim_lws. rewrite length_rev. pose proof (lskip_len (rev u)) as H. rewrite length_rev in H. exact H. Qed.
Lemma list_rw_len keep orig : forall f off p out x, (out = [] /\ (p <= off)%nat \/ (length out <= p)%nat /\ (p < off)%nat) ->
  (length out <= length orig)%nat -> (x = [] \/ (off + length x <= length orig)%nat) -> (length (list_rw keep orig f off p out x) <= length orig)%nat.
Proof.
  induction f as [|f IH]; intros off p out x H Ho Hx; cbn [list_rw]; [exact Ho|]. destruct x as [|c x']; [exact Ho|].
  destruct Hx as [Hx|Hx]; [discriminate Hx|].
  destruct (hap_lws c); [apply IH; [destruct H as [[-> H]|H]; [left; split; [reflexivity|lia]|right; lia]|exact Ho|right; cbn [length] in Hx; lia]|].
  pose proof (fve_len (c :: x') false false) as L. destruct (fve false false (c :: x')) as [w0 r]. cbn [fst snd] in L. pose proof (rtrim_len w0) as Lw. set (w := rtrim_lws w0) in *. cbv zeta.
  set (n := (off + length w0)%nat). set (out' := if keep w then _ else out).
  assert (On : (length out' <= n)%nat).
  { unfold out'. destruct (keep w); [|destruct H as [[-> _]|H]; cbn [length]; unfold n; lia]. destruct (length out =? p)%nat; [rewrite length_firstn; lia|].
    rewrite !length_app. destruct H as [[-> _]|H]; [cbn [is_nil length]; unfold n; lia|]. destruct (is_nil out); cbn [length]; unfold n; lia. }
  apply IH; [right; lia|unfold n in On; lia|]. destruct r as [|b r]; [left; reflexivity|right]. cbn [tl length] in *. unfold n. lia.
Qed.

Definition pad (v out : bytes) : list Integers.byte := firstn (length v) (o2bs (out ++ v)).
Lemma pad_len v out : length (pad v out) = length v.
Proof. unfold pad. rewrite length_firstn, o2bs_len, length_app. lia. Qed.
Lemma pad_out v out : (length out <= length v)%nat -> firstn (length out) (pad v out) = o2bs out.
Proof. intros H. unfold pad. rewrite firstn_firstn, Nat.min_l, o2bs_app by exact H. rewrite firstn_app, o2bs_len, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- (o2bs_len out) at 1. apply firstn_all. Qed.

(** ** The parsers *)
Definition un (v : list Integers.byte) : bytes := map b2o v.
Lemma un_o2bs v : un (o2bs v) = v.
Proof. unfold un, o2bs. rewrite map_map, (map_ext _ (fun b => b) b2o_o2b). apply map_id. Qed.
Definition bif (b : bool) (k : Z) (f : int) : int := if b then Int.or f (Int.repr k) else f.
Definition has_word (w v : bytes) : bool := existsb (fun u => ieq u w) (list_words (S (length v)) v).
Definition conn_out (v : bytes) : bytes := list_rw (conn_keep true) v (S (length v)) 0 0 [] v.
Definition upg_out (v : bytes) : bytes := list_rw (upg_keep true) v (S (length v)) 0 0 [] v.
Lemma conn_out_len v : (length (conn_out v) <= length v)%nat.
Proof. apply list_rw_len; [left; auto|cbn; lia|right; lia]. Qed.
Lemma upg_out_len v : (length (upg_out v) <= length v)%nat.
Proof. apply list_rw_len; [left; auto|cbn; lia|right; lia]. Qed.
Definition te_ref (v : list Integers.byte) (f : int) : Z * int :=
  if bytes_eqb (un v) (s2b "chunked") && negb (iand f 65536) then (1, Int.or f (Int.repr 66050)) else (-1, f).
Definition cl_ref (v : list Integers.byte) (bl : int64) (nf : Z) (r fo fx : int) : Z * int64 * Z * Z * int * int :=
  match cl_parse None (un v) with
  | Some (n, w, _) => if (nf =? 0) && bytes_eqb w (un v) && (n <? 18446744073709551616)%N then (1, Int64.repr (Z.of_N n), 0, Z.of_nat (length v), fo, fx) else (-1, bl, 0, 0, fo, fx)
  | None => (-1, bl, 0, 0, fo, fx)
  end.
Definition conn_ref (v : list Integers.byte) (f : int) : int * Z * list Integers.byte :=
  let u := un v in (bif (has_word s_close u) 32 (bif (has_word s_keep_alive u) 64 (bif (has_word HapHeaders.s_upgrade u) 128 f)), Z.of_nat (length (conn_out u)), pad u (conn_out u)).
Definition upg_ref (v : list Integers.byte) (f r fo fx : int) : int * Z * list Integers.byte * int * int :=
  let u := un v in (bif (negb (is_nil (upg_out u))) 262144 (bif (has_word s_websocket u) 32768 f), Z.of_nat (length (upg_out u)), pad u (upg_out u), fo, fx).
Definition cc_ref : ccs := mkCcs te_ref cl_ref conn_ref upg_ref (fun v => auth_forbidden (un v)).
Definition g_ref : mcfg := MCfg (Int.repr 101) cc_ref FL0 Int.zero Int.zero.

Lemma un_len v : length (un v) = length v. Proof. apply length_map. Qed.
Lemma bif_ne b k f j : Int.and (Int.repr k) (Int.repr j) = Int.zero -> iand (bif b k f) j = iand f j.
Proof. intros H. destruct b; [apply iand_or_ne; exact H|reflexivity]. Qed.
Lemma iand_or_eq f b : 0 <= b < 32 -> iand (Int.or f (Int.repr (2 ^ b))) (2 ^ b) = true.
Proof. intros H. rewrite iand_bit, Int.bits_or, Int.testbit_repr, Z.pow2_bits_true by (exact H || (change Int.zwordsize with 32; lia) || lia). apply orb_true_r. Qed.
Lemma bif_eq c b f : 0 <= b < 32 -> iand (bif c (2 ^ b) f) (2 ^ b) = iand f (2 ^ b) || c.
Proof. intros H. destruct c; cbn [bif]; [rewrite iand_or_eq by exact H; symmetry; apply orb_true_r|symmetry; apply orb_false_r]. Qed.
Lemma keep_bif m c k f : Int.and (Int.repr k) (Int.repr m) = Int.zero -> keep m (bif c k f) f.
Proof. intros H. destruct c; [apply keep_or; exact H|reflexivity]. Qed.

Theorem ref_cfg : mcfg_ok g_ref.
Proof.
  constructor; cbn [m_cc m_fl g_ref]; [| | |exact fl_ok0].
  - split; [|split].
    + intros v bl nf r fo fx. cbn [cl_c cc_ref]. unfold cl_ref. destruct (cl_parse None (un v)) as [[[n w] b]|]; [destruct (_ && _)|]; split; intros; try lia; try discriminate.
    + intros v f. cbn [conn_c cc_ref]. unfold conn_ref. cbv zeta. pose proof (conn_out_len (un v)) as H. rewrite un_len in H. lia.
    + intros v f r fo fx. cbn [upg_c cc_ref]. unfold upg_ref. cbv zeta. pose proof (upg_out_len (un v)) as H. rewrite un_len in H. lia.
  - split; intros; cbn [conn_c upg_c cc_ref]; unfold conn_ref, upg_ref; cbv zeta; rewrite pad_len; apply un_len.
  - split; [|split]; intros v f; cbn [te_c conn_c upg_c cc_ref].
    + unfold te_ref. destruct (_ && _); cbn [snd]; [|split; [reflexivity|auto]]. split; [apply keep_or; reflexivity|]. unfold te_link. intros _ _.
      change 66050 with (Z.lor 65538 512). replace (Int.repr (Z.lor 65538 512)) with (Int.or (Int.repr 65538) (Int.repr 512)) by reflexivity. rewrite <- Int.or_assoc. exact (iand_or_eq _ 9 ltac:(lia)).
    + unfold conn_ref. cbv zeta. eapply keep_trans; [apply keep_bif; reflexivity|]. eapply keep_trans; [apply keep_bif; reflexivity|]. apply keep_bif; reflexivity.
    + intros r fo fx. unfold upg_ref. cbv zeta. eapply keep_trans; [apply keep_bif; reflexivity|]. apply keep_bif; reflexivity.
Qed.

Lemma n_len_repr n : (n < 18446744073709551616)%N -> n_len (Int64.repr (Z.of_N n)) = n.
Proof. intros H. unfold n_len. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). apply N2Z.id. Qed.

Theorem ref_read : CcRead cc_ref.
Proof.
  constructor; cbn [te_c cl_c conn_c upg_c auth_c cc_ref].
  - (* Transfer-Encoding *) intros cb v f l s _ F. unfold te_ref. rewrite un_o2bs. destruct (bytes_eqb v _) eqn:E; cbn [andb fst]; [|intros O; discriminate O].
    apply bytes_eqb_eq in E. subst v. rewrite (fx_tec _ _ _ _ F). destruct (ix_tec s) eqn:T; cbn [negb fst snd]; [intros O; discriminate O|]. intros _. split; [reflexivity|].
    exists (set_te s true true true (ix_teo s)). split; [destruct s; cbn in T; subst; reflexivity|].
    replace (Int.repr 66050) with (Int.or (Int.repr 65538) (Int.repr 512)) by reflexivity.
    destruct F as [[A A'] B C D E0 G H I J K L Oc Ok]. constructor; cbn [set_te ix_te ix_tec ix_chnk ix_teo ix_clen ix_upg ix_upghdr ix_ws ix_resp]; auto; rewrite <- Int.or_assoc.
    + split; [|exact A']. rewrite !iand_or_ne by reflexivity. exact A.
    + rewrite !iand_or_ne by reflexivity. exact B.
    + exact (iand_or_eq _ 9 ltac:(lia)).
    + rewrite iand_or_ne by reflexivity. replace (Int.repr 65538) with (Int.or (Int.repr 65536) (Int.repr 2)) by reflexivity. rewrite <- Int.or_assoc. exact (iand_or_eq _ 1 ltac:(lia)).
    + rewrite iand_or_ne by reflexivity. replace (Int.repr 65538) with (Int.or (Int.repr 2) (Int.repr 65536)) by reflexivity. rewrite <- Int.or_assoc. exact (iand_or_eq _ 16 ltac:(lia)).
    + rewrite !iand_or_ne by reflexivity. exact G.
    + rewrite !iand_or_ne by reflexivity. exact H.
    + rewrite !iand_or_ne by reflexivity. exact J.
    + rewrite !iand_or_ne by reflexivity. exact K.
    + rewrite !iand_or_ne by reflexivity. exact L.
    + rewrite !iand_or_ne by reflexivity. exact Oc.
    + rewrite !iand_or_ne by reflexivity. exact Ok.
  - (* Content-Length *) intros cb v f l bl s fo fx _ F. rewrite (fx_cl _ _ _ _ F). unfold cl_ref. rewrite un_o2bs, o2bs_len. destruct (ix_clen s) as [n0|].
    + destruct (cl_parse None v) as [[[n w] b]|]; intros O; discriminate O.
    + destruct (cl_parse None v) as [[[n w] b]|] eqn:E; [|intros O; discriminate O]. change (0 =? 0) with true. cbn [andb].
      destruct (bytes_eqb w v) eqn:Ew; cbn [andb]; [|intros O; discriminate O]. destruct (n <? _)%N eqn:En; [|intros O; discriminate O]. intros _.
      apply bytes_eqb_eq in Ew. subst w. apply N.ltb_lt in En. rewrite (n_len_repr n En), Nat2Z.id. cbn [Z.to_nat skipn]. rewrite firstn_all.
      assert (b = true) as -> by (revert E; unfold cl_parse; destruct (cl_loop _ _ _) as [[? ?]|]; [|discriminate]; intros H; injection H as _ _ <-; reflexivity). reflexivity.
  - (* Connection *) intros cb v f l s Sh F. unfold conn_ref. cbv zeta. rewrite un_o2bs. unfold conn_parse. cbn [fst snd]. fold (conn_out v). split; [|split].
    + destruct F as [[A A'] B C D E0 G H I J K L Oc Ok]. constructor; cbn [set_conn ix_te ix_tec ix_chnk ix_teo ix_clen ix_upg ix_upghdr ix_ws ix_resp ix_clo ix_kal]; auto; rewrite ?bif_ne by reflexivity; auto.
      * change 128 with (2 ^ 7). rewrite (bif_eq _ 7) by lia. change (2 ^ 7) with 128. rewrite J. reflexivity.
      * change 32 with (2 ^ 5). rewrite (bif_eq _ 5) by lia. change (2 ^ 5) with 32. rewrite !bif_ne by reflexivity. rewrite Oc, orb_assoc. reflexivity.
      * change 64 with (2 ^ 6). rewrite (bif_eq _ 6) by lia. change (2 ^ 6) with 64. rewrite bif_ne by reflexivity. rewrite Ok, orb_assoc. reflexivity.
    + rewrite Nat2Z.id. apply pad_out, conn_out_len.
    + pose proof (conn_out_len v) as L. unfold short in Sh. change Int.max_signed with 2147483647 in Sh. destruct (conn_out v) as [|c w] eqn:E; [reflexivity|]. cbn [is_nil].
      apply Int64.eq_false. intros Q. apply (f_equal Int64.unsigned) in Q. rewrite Int64.unsigned_repr in Q by (change Int64.max_unsigned with 18446744073709551615; lia). cbn [length] in Q. change (Int64.unsigned Int64.zero) with 0 in Q. lia.
  - (* Upgrade *) intros cb v f l s fo fx Sh F. unfold upg_ref. cbv zeta. rewrite un_o2bs. unfold upg_parse. cbv zeta. cbn [fst snd]. fold (upg_out v). split; [|split].
    + destruct F as [[A A'] B C D E0 G H I J K L Oc Ok]. constructor; cbn [set_upghdr ix_te ix_tec ix_chnk ix_teo ix_clen ix_upg ix_upghdr ix_ws ix_resp]; auto; rewrite ?bif_ne by reflexivity; auto.
      * change 262144 with (2 ^ 18). rewrite (bif_eq _ 18) by lia. change (2 ^ 18) with 262144. rewrite bif_ne by reflexivity. rewrite K. reflexivity.
      * change 32768 with (2 ^ 15). rewrite (bif_eq _ 15) by lia. change (2 ^ 15) with 32768. rewrite L. reflexivity.
    + rewrite Nat2Z.id. apply pad_out, upg_out_len.
    + pose proof (upg_out_len v) as L. unfold short in Sh. change Int.max_signed with 2147483647 in Sh. destruct (upg_out v) as [|c w] eqn:E; [reflexivity|]. cbn [is_nil].
      apply Int64.eq_false. intros Q. apply (f_equal Int64.unsigned) in Q. rewrite Int64.unsigned_repr in Q by (change Int64.max_unsigned with 18446744073709551615; lia). cbn [length] in Q. change (Int64.unsigned Int64.zero) with 0 in Q. lia.
  - (* the version bit *) intros v f. unfold te_ref, conn_ref, upg_ref. cbv zeta. split; [destruct (_ && _); [apply iand_or_ne; reflexivity|reflexivity]|]. split; [|intros _ _]; rewrite ?bif_ne by reflexivity; reflexivity.
  - (* Host *) intros v _. rewrite un_o2bs. auto.
Qed.

(** ** The checks after the parser *)
Definition nbit (f : N) (b : N) : bool := N.testbit f b.
Lemma nbit_iand f b : (b < 32)%N -> nbit (n_fl f) b = iand f (2 ^ Z.of_N b).
Proof. exact (nfl_bit f b). Qed.
Definition v11 : bytes := s2b "HTTP/1.1".
Definition P_ref : mpost := MPost (fun l _ f _ => if bytes_eqb (hl_v l) v11 && negb (nbit f 17) && negb (nbit f 7) then VGo else VErr 0 0) (fun ts => inl ts).
Theorem ref_post : PostRead P_ref.
Proof.
  constructor; intros cb m u v fs f l s F _; cbn [p_head P_ref hl_v]; rewrite !nbit_iand by lia; change (2 ^ Z.of_N 17) with 131072; change (2 ^ Z.of_N 7) with 128; rewrite (fx_teo _ _ _ _ F), (fx_upg _ _ _ _ F);
    destruct (bytes_eqb v v11) eqn:E; cbn [andb]; try (intros [|]; fail); try (intros H; try intros H1; contradiction).
  - intros _. apply bytes_eqb_eq in E. subst v. reflexivity.
  - intros _. apply bytes_eqb_eq in E. subst v. destruct (ix_teo s) eqn:E1; cbn [andb negb]; [intros []|]. destruct (ix_upg s) eqn:E2; cbn [negb]; [intros []|]. intros _. split; [reflexivity|].
    unfold mux_ok, payload_forbidden, ws_key_missing. rewrite E1, E2. reflexivity.
Qed.

Theorem ref_reads : HeadReads (mach_stages g_ref P_ref).
Proof. exact (mach_reads g_ref P_ref ref_cfg ref_read ref_post). Qed.
Theorem ref_flags : HeadFlags (mach_stages g_ref P_ref).
Proof. apply (mach_flags g_ref P_ref ref_cfg ref_read ref_post); reflexivity. Qed.

(** ** A finished call *)
Definition crlf : bytes := [CR; LF].
Definition w_post : bytes := s2b "POST /a HTTP/1.1" ++ crlf ++ s2b "Host: b" ++ crlf ++ s2b "Content-Length: 5" ++ crlf ++ crlf.
Definition l_post : hline := HLine (s2b "POST") (s2b "/a") v11.
Definition f_post : list hfield := [(s2b "Host", s2b "b"); (s2b "Content-Length", s2b "5")].
Theorem ref_done a : exists fl, st_head (mach_stages g_ref P_ref) (w_post ++ s2b "hello" ++ a) (HrDone (length w_post) MData fl 5 l_post f_post).
Proof.
  assert (H : exists fl, st_head (mach_stages g_ref P_ref) (w_post ++ s2b "hello") (HrDone (length w_post) MData fl 5 l_post f_post)).
  { eexists. cbn [st_head mach_stages]. apply mach_head_ne; [discriminate|]. exists 200%nat, 200%nat. vm_compute. reflexivity. }
  destruct H as (fl & H). exists fl. destruct (mach_total g_ref P_ref ref_cfg) as [Ht _]. destruct (Ht (w_post ++ s2b "hello" ++ a)) as (r & Hr).
  pose proof (head_own _ (mach_ok g_ref P_ref ref_cfg) _ _ _ _ _ _ _ _ _ H Hr) as ->. exact Hr.
Qed.
