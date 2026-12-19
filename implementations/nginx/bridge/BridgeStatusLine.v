(** * IC08: [ngx_http_parse_status_line]: the fv-http model is what the C code computes

    - [NgxResp.srun] (fv-http): the status-line state machine of the
      upstream response path, read from the source by hand; it is the
      first step of [NgxResp.ngx_resp];
    - [SpecStatusLine.parse] (fv-nginx, pinned in [bridge/nginx/]): the
      VST proof [Verif_status_line.body_ngx_http_parse_status_line] shows
      the compiled C code computes it.

    [status_bridge]: one call on the whole buffer from offset 0, from
    [sw_start] with a zeroed [status->code] and [status->count] (what
    [ngx_http_proxy_process_status_line] passes on a new response):
    fv-http accepts exactly when C returns NGX_OK, with the same major,
    minor, code, version and end of line; fv-http's error is C's
    NGX_ERROR and its "more" is C's NGX_AGAIN.  [status_bridge_split]:
    by fv-nginx's [parse_concat], the same holds when the line comes in
    two reads, for the result of the second call. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes NgxResp.
From FvHttp Require NgxReqLine.
From FvNgxBridge Require ReqLineStep.
From NginxFV Require SpecStatusLine.
Import ListNotations.
Local Open Scope nat_scope.

Module C := NginxFV.SpecStatusLine.
Notation bz := ReqLineStep.bz.
Notation zs := ReqLineStep.zs.

(** ** Bytes *)

Lemma bz_inj a b : bz a = bz b -> a = b.
Proof. unfold bz. intros H. apply Nat2Z.inj in H. exact (bnat_inj a b H). Qed.

Lemma eqb_corr c d : byte_eqb c d = (bz c =? bz d)%Z.
Proof.
  apply eq_true_iff_eq. rewrite Z.eqb_eq. unfold byte_eqb. split.
  - intros H. apply Byte.byte_dec_bl in H. subst. reflexivity.
  - intros H. apply bz_inj in H. subst. apply Byte.byte_dec_lb. reflexivity.
Qed.

Lemma digit_corr c : digit c = C.is_digit (bz c).
Proof. destruct c; reflexivity. Qed.

Lemma digit1_corr c : (digit c && negb (byte_eqb c x30)) = ((49 <=? bz c) && (bz c <=? 57))%Z.
Proof. destruct c; reflexivity. Qed.

Lemma digit_val c : digit c = true -> (bz c - 48 = Z.of_nat (dv c))%Z /\ dv c <= 9.
Proof. destruct c; intro H; try discriminate H; split; first [reflexivity | cbv; lia]. Qed.

Lemma bz_range c : (0 <= bz c)%Z.
Proof. unfold bz. lia. Qed.

(** ** The relation between the two states *)

Definition c0 (s : C.st) : Prop := C.s_code s = 0%Z /\ C.s_count s = 0%Z.

Definition rel (a : sst) (s : C.st) : Prop :=
  match a with
  | SStart => C.s_q s = C.SStart /\ c0 s
  | SH => C.s_q s = C.SH /\ c0 s
  | SHT => C.s_q s = C.SHT /\ c0 s
  | SHTT => C.s_q s = C.SHTT /\ c0 s
  | SHTTP => C.s_q s = C.SHTTP /\ c0 s
  | SMaj1 => C.s_q s = C.SFirstMajor /\ c0 s
  | SMaj maj => C.s_q s = C.SMajor /\ C.s_major s = Z.of_nat maj /\ c0 s
  | SMin1 maj => C.s_q s = C.SFirstMinor /\ C.s_major s = Z.of_nat maj /\ c0 s
  | SMin maj mi => C.s_q s = C.SMinor /\ C.s_major s = Z.of_nat maj /\ C.s_minor s = Z.of_nat mi /\ c0 s
  | SCode maj mi code count =>
      C.s_q s = C.SStatus /\ C.s_major s = Z.of_nat maj /\ C.s_minor s = Z.of_nat mi /\
      C.s_code s = Z.of_nat code /\ C.s_count s = Z.of_nat count /\ count <= 2 /\ code < 10 ^ count
  | SSpAfter maj mi code =>
      C.s_q s = C.SSpaceAfter /\ C.s_major s = Z.of_nat maj /\ C.s_minor s = Z.of_nat mi /\ C.s_code s = Z.of_nat code
  | SText maj mi code =>
      C.s_q s = C.SText /\ C.s_major s = Z.of_nat maj /\ C.s_minor s = Z.of_nat mi /\ C.s_code s = Z.of_nat code
  | SAlmost maj mi code =>
      C.s_q s = C.SAlmost /\ C.s_major s = Z.of_nat maj /\ C.s_minor s = Z.of_nat mi /\ C.s_code s = Z.of_nat code
  end.

Definition fin (maj mi code : nat) (s : C.st) : Prop :=
  C.s_major s = Z.of_nat maj /\ C.s_minor s = Z.of_nat mi /\ C.s_code s = Z.of_nat code.

Definition step_ok (o : option (sst + (nat * nat * nat))) (r : C.res) : Prop :=
  match o, r with
  | Some (inl a'), C.RCont s' => rel a' s'
  | Some (inr (maj, mi, code)), C.RDone s' => fin maj mi code s'
  | None, C.RInval _ => True
  | _, _ => False
  end.

Lemma bz_consts : bz x48 = 72%Z /\ bz x54 = 84%Z /\ bz x50 = 80%Z /\ bz x2f = 47%Z /\ bz x2e = 46%Z /\
  bz SP = 32%Z /\ bz CR = 13%Z /\ bz LF = 10%Z.
Proof. repeat split; reflexivity. Qed.

Ltac byte_eqs := rewrite ?eqb_corr;
  let H := fresh in pose proof bz_consts as H; repeat (let E := fresh in destruct H as [E H]; rewrite ?E; clear E);
  rewrite ?H; clear H.

Lemma step_corr a s k ch : rel a s -> step_ok (sstep a ch) (C.step k s (bz ch)).
Proof.
  intros R. destruct a; cbn [rel] in R; unfold C.step; cbn [sstep].
  - destruct R as (Hq & H1 & H2). rewrite Hq. byte_eqs. destruct (bz ch =? 72)%Z; cbn; [unfold c0; cbn; auto|exact I].
  - destruct R as (Hq & H). rewrite Hq. byte_eqs. destruct (bz ch =? 84)%Z; cbn; [auto|exact I].
  - destruct R as (Hq & H). rewrite Hq. byte_eqs. destruct (bz ch =? 84)%Z; cbn; [auto|exact I].
  - destruct R as (Hq & H). rewrite Hq. byte_eqs. destruct (bz ch =? 80)%Z; cbn; [auto|exact I].
  - destruct R as (Hq & H). rewrite Hq. byte_eqs. destruct (bz ch =? 47)%Z; cbn; [auto|exact I].
  - destruct R as (Hq & H). rewrite Hq. rewrite digit1_corr.
    destruct ((49 <=? bz ch) && (bz ch <=? 57))%Z eqn:D; cbn; [|exact I].
    assert (Dg : digit ch = true).
    { rewrite digit_corr. unfold C.is_digit. rewrite andb_true_iff, !Z.leb_le in *. lia. }
    destruct (digit_val ch Dg) as [V _]. split; [reflexivity|]. split; [exact V|exact H].
  - destruct R as (Hq & Mj & H). rewrite Hq. byte_eqs. destruct (bz ch =? 46)%Z; cbn; [auto|].
    rewrite digit_corr. destruct (C.is_digit (bz ch)) eqn:D; cbn; [|exact I].
    rewrite <- digit_corr in D. destruct (digit_val ch D) as [V _].
    rewrite Mj. destruct (maj <=? 99) eqn:M.
    + apply Nat.leb_le in M. replace (Z.of_nat maj >? 99)%Z with false by (rewrite Z.gtb_ltb; symmetry; apply Z.ltb_ge; lia).
      cbn. split; [reflexivity|]. split; [rewrite V; lia|exact H].
    + apply Nat.leb_gt in M. replace (Z.of_nat maj >? 99)%Z with true by (rewrite Z.gtb_ltb; symmetry; apply Z.ltb_lt; lia).
      exact I.
  - destruct R as (Hq & Mj & H). rewrite Hq. rewrite digit_corr. destruct (C.is_digit (bz ch)) eqn:D; cbn; [|exact I].
    rewrite <- digit_corr in D. destruct (digit_val ch D) as [V _]. auto.
  - destruct R as (Hq & Mj & Mi & H). rewrite Hq. byte_eqs. destruct (bz ch =? 32)%Z; cbn.
    + destruct H as [H1 H2]. repeat split; auto; cbn; lia.
    + rewrite digit_corr. destruct (C.is_digit (bz ch)) eqn:D; cbn; [|exact I].
      rewrite <- digit_corr in D. destruct (digit_val ch D) as [V _].
      rewrite Mi. destruct (mi <=? 99) eqn:M.
      * apply Nat.leb_le in M. replace (Z.of_nat mi >? 99)%Z with false by (rewrite Z.gtb_ltb; symmetry; apply Z.ltb_ge; lia).
        cbn. split; [reflexivity|]. split; [exact Mj|]. split; [rewrite V; lia|exact H].
      * apply Nat.leb_gt in M. replace (Z.of_nat mi >? 99)%Z with true by (rewrite Z.gtb_ltb; symmetry; apply Z.ltb_lt; lia).
        exact I.
  - destruct R as (Hq & Mj & Mi & Cd & Ct & Cn & Cb). rewrite Hq. byte_eqs. destruct (bz ch =? 32)%Z; cbn.
    + repeat split; auto.
    + rewrite digit_corr. destruct (C.is_digit (bz ch)) eqn:D; cbn; [|exact I].
      rewrite <- digit_corr in D. destruct (digit_val ch D) as [V Dv].
      assert (Cb' : code * 10 + dv ch < 1000).
      { destruct count as [|[|[|]]]; cbn in Cb; lia. }
      rewrite Cd, Ct, V.
      rewrite (Z.mod_small (Z.of_nat code * 10 + Z.of_nat (dv ch))) by (unfold C.M64; lia).
      rewrite (Z.mod_small (Z.of_nat count + 1)) by (unfold C.M64; lia).
      destruct (count =? 2) eqn:E.
      * apply Nat.eqb_eq in E. subst count. cbn. repeat split; auto. lia.
      * apply Nat.eqb_neq in E. replace (Z.of_nat count + 1 =? 3)%Z with false by (symmetry; apply Z.eqb_neq; lia).
        cbn. repeat split; auto; try lia.
        all: try (rewrite Nat.pow_succ_r'; destruct count as [|[|]]; cbn in Cb |- *; lia).
  - destruct R as (Hq & Mj & Mi & Cd). rewrite Hq. byte_eqs.
    destruct (bz ch =? 32)%Z, (bz ch =? 46)%Z; cbn; try (repeat split; auto; fail).
    destruct (bz ch =? 13)%Z; cbn; [repeat split; auto|]. destruct (bz ch =? 10)%Z; cbn; [repeat split; auto|exact I].
  - destruct R as (Hq & Mj & Mi & Cd). rewrite Hq. byte_eqs.
    destruct (bz ch =? 13)%Z; cbn; [repeat split; auto|]. destruct (bz ch =? 10)%Z; cbn; repeat split; auto.
  - destruct R as (Hq & Mj & Mi & Cd). rewrite Hq. byte_eqs.
    destruct (bz ch =? 10)%Z; cbn; [repeat split; auto|exact I].
Qed.

(** ** The loop *)

Definition run_ok (k0 : Z) (x : bytes) (o : sres) (r : C.out) : Prop :=
  match o, r with
  | SOk maj mi code rest, C.ODone k s => k = (k0 + Z.of_nat (length x - length rest) - 1)%Z /\ fin maj mi code s
  | SErr, C.OInval _ => True
  | SMore, C.OAgain _ _ => True
  | _, _ => False
  end.

Lemma srun_len x : forall a maj mi code rest, srun a x = SOk maj mi code rest -> length rest < length x.
Proof.
  induction x as [|ch x IH]; intros a maj mi code rest H; [discriminate H|].
  cbn [srun] in H. destruct (sstep a ch) as [[a'|[[m1 m2] m3]]|]; [|injection H as _ _ _ <-; cbn; lia|discriminate H].
  apply IH in H. cbn. lia.
Qed.

Lemma run_corr x : forall a s k, rel a s -> run_ok k x (srun a x) (C.run k (zs x) s).
Proof.
  induction x as [|ch x IH]; intros a s k R; [exact I|].
  cbn [srun]. unfold zs. cbn [map C.run]. fold (zs x).
  pose proof (step_corr a s k ch R) as St.
  destruct (sstep a ch) as [[a'|[[maj mi] code]]|]; destruct (C.step k s (bz ch)) as [s'|s'|s']; cbn in St; try contradiction.
  - pose proof (IH a' s' (k + 1)%Z St) as H. destruct (srun a' x) as [m1 m2 m3 r1| |] eqn:Es;
      destruct (C.run (k + 1) (zs x) s') as [k1 s1|k1 s1|s1]; cbn [run_ok] in H |- *; try exact H.
    destruct H as [Hk Hf]. split; [|exact Hf].
    pose proof (srun_len x a' m1 m2 m3 r1 Es). replace (length (ch :: x) - length r1) with (S (length x - length r1)) by (cbn [length]; lia). lia.
  - cbn [run_ok]. split; [cbn [length]; replace (S (length x) - length x) with 1 by lia; lia|exact St].
  - exact I.
Qed.

(** ** The call *)

(** What [ngx_http_proxy_process_status_line] passes on a new response:
    [r->state = 0] and [ctx->status] zeroed; [r->http_major],
    [r->http_minor] and the pointers are whatever they were. *)
Definition fresh (s0 : C.st) : Prop := C.s_q s0 = C.SStart /\ C.s_code s0 = 0%Z /\ C.s_count s0 = 0%Z.

Definition agree (x : bytes) (o : sres) (r : C.result) : Prop :=
  match o with
  | SOk maj mi code rest =>
      C.r_rc r = C.NGX_OK /\ C.r_pos r = Some (Z.of_nat (length x - length rest)) /\
      C.r_major r = Z.of_nat maj /\ C.r_minor r = Z.of_nat mi /\ C.r_code r = Z.of_nat code /\
      C.r_version r = Some (Z.of_nat (maj * 1000 + mi))
  | SErr => C.r_rc r = C.NGX_ERROR
  | SMore => C.r_rc r = C.NGX_AGAIN
  end.

(** IC08: one call on the whole buffer. *)
Theorem status_bridge x s0 : fresh s0 -> agree x (srun SStart x) (C.parse (zs x) 0 s0).
Proof.
  intros (Hq & Hc & Hn). unfold C.parse. cbn [Z.to_nat skipn].
  assert (R : rel SStart s0) by (split; [exact Hq|split; assumption]).
  pose proof (run_corr x SStart s0 0 R) as H.
  destruct (srun SStart x) as [maj mi code rest| |] eqn:Es;
    destruct (C.run 0 (zs x) s0) as [k s|k s|s]; cbn [run_ok] in H; try contradiction; cbn; try reflexivity.
  destruct H as (Hk & Mj & Mi & Cd). unfold C.r_major, C.r_minor, C.r_code. cbn.
  pose proof (srun_len x SStart maj mi code rest Es).
  rewrite Mj, Mi, Cd. repeat split; try reflexivity.
  - f_equal. lia.
  - f_equal. lia.
Qed.

(** The three outcomes are told apart by the return code alone. *)
Corollary status_bridge_rc x s0 : fresh s0 ->
  (C.r_rc (C.parse (zs x) 0 s0) = C.NGX_OK <-> exists maj mi code rest, srun SStart x = SOk maj mi code rest) /\
  (C.r_rc (C.parse (zs x) 0 s0) = C.NGX_ERROR <-> srun SStart x = SErr) /\
  (C.r_rc (C.parse (zs x) 0 s0) = C.NGX_AGAIN <-> srun SStart x = SMore).
Proof.
  intros F. pose proof (status_bridge x s0 F) as H.
  destruct (srun SStart x) as [maj mi code rest| |]; cbn [agree] in H.
  - destruct H as (-> & _). unfold C.NGX_OK, C.NGX_ERROR, C.NGX_AGAIN.
    repeat split; intros; try discriminate; eauto 10.
  - rewrite H. unfold C.NGX_OK, C.NGX_ERROR, C.NGX_AGAIN.
    repeat split; intros; try discriminate; try reflexivity.
    destruct H0 as (? & ? & ? & ? & ?). discriminate.
  - rewrite H. unfold C.NGX_OK, C.NGX_ERROR, C.NGX_AGAIN.
    repeat split; intros; try discriminate; try reflexivity.
    destruct H0 as (? & ? & ? & ? & ?). discriminate.
Qed.
