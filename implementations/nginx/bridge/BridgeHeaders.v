(** * nginx header lines: the fv-http model is what the C code computes.

    - [NgxHeaders.ngx_headers] (fv-http): [ngx_http_parse_header_line]
      read from the source by hand, with the loop of its caller
      [ngx_http_process_request_headers] folded in;
      [ngx_headers_refines] and the profile theorems are stated about it;
    - [SpecHeader.parse] (fv-nginx, pinned in [bridge/nginx/]): one call of
      the C function, which the VST proof
      [Verif_header.body_ngx_http_parse_header_line] shows the compiled C
      code computes.

    [hcaller] is the loop of [ngx_http_process_request_headers] (request
    path: underscores_in_headers off, ignore_invalid_headers on, no
    upstream) on one buffer that holds the whole input: call the parser
    from a fresh state; on [NGX_OK] take the name
    [header_name_start .. header_name_end) and the value
    [header_start .. header_end), or drop the line if [invalid_header] is
    set, and call again past the LF; [NGX_HTTP_PARSE_HEADER_DONE] ends the
    section, [NGX_AGAIN] asks for more, anything else is a 400.

    [headers_bridge]: [hcaller] and [NgxHeaders.ngx_headers] agree on every
    input: the same fields (name and value bytes), the same remainder, the
    same errors, the same "need more". *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec Deviation NgxHeaders.
From FvNgxBridge Require Import ReqLineStep.
From NginxFV Require SpecHeader.
Import ListNotations.
Local Open Scope nat_scope.

Module C := NginxFV.SpecHeader.

(** ** The caller *)

Inductive hcres := HCDone (fs : list (list Z * list Z)) (rest : list Z) | HCErr | HCMore.

Fixpoint hcaller (fuel : nat) (s : list Z) (pos : Z) : hcres :=
  match fuel with
  | 0 => HCMore
  | S f =>
      match C.parse false false s pos C.fresh with
      | C.ODone k m =>
          match C.hns m, C.hne m, C.hvs m, C.hve m, C.inv m with
          | Some a, Some b, Some c, Some d, Some z =>
              if (z =? 0)%Z then
                match hcaller f s (k + 1) with
                | HCDone fs r => HCDone ((C.slice s a (b - a), C.slice s c (d - c)) :: fs) r
                | o => o
                end
              else hcaller f s (k + 1)
          | _, _, _, _, _ => HCErr
          end
      | C.OHDone k _ => HCDone [] (skipn (Z.to_nat (k + 1)) s)
      | C.OAgain _ => HCMore
      | C.OInval _ => HCErr
      end
  end.

(** What [hcaller (S g)] does with the parser's answer. *)
Definition handle (g : nat) (s : list Z) (o : C.out) : hcres :=
  match o with
  | C.ODone k m =>
      match C.hns m, C.hne m, C.hvs m, C.hve m, C.inv m with
      | Some a, Some b, Some c, Some d, Some z =>
          if (z =? 0)%Z then
            match hcaller g s (k + 1) with
            | HCDone fs r => HCDone ((C.slice s a (b - a), C.slice s c (d - c)) :: fs) r
            | o => o
            end
          else hcaller g s (k + 1)
      | _, _, _, _, _ => HCErr
      end
  | C.OHDone k _ => HCDone [] (skipn (Z.to_nat (k + 1)) s)
  | C.OAgain _ => HCMore
  | C.OInval _ => HCErr
  end.

Lemma hcaller_S g s pos : hcaller (S g) s pos = handle g s (C.parse false false s pos C.fresh).
Proof. reflexivity. Qed.

Definition lift (o : hres) : hcres :=
  match o with
  | HDone fs r => HCDone (map (fun f => (zs (fst f), zs (snd f))) fs) (zs r)
  | HErr => HCErr
  | HMore => HCMore
  end.

(** ** Bytes *)

Lemma b13 c : (bz c =? 13)%Z = byte_eqb c CR.  Proof. destruct c; reflexivity. Qed.
Lemma b10 c : (bz c =? 10)%Z = byte_eqb c LF.  Proof. destruct c; reflexivity. Qed.
Lemma b32 c : (bz c =? 32)%Z = byte_eqb c SP.  Proof. destruct c; reflexivity. Qed.
Lemma b0 c : (bz c =? 0)%Z = byte_eqb c x00.   Proof. destruct c; reflexivity. Qed.
Lemma b95 c : (bz c =? 95)%Z = byte_eqb c x5f. Proof. destruct c; reflexivity. Qed.
Lemma b58 c : (bz c =? 58)%Z = byte_eqb c COLON. Proof. destruct c; reflexivity. Qed.
Lemma blow c : negb (C.lowc (bz c) =? 0)%Z = alnum_dash c. Proof. destruct c; reflexivity. Qed.
Lemma bctl c : ((bz c <=? 32) || (bz c =? 127))%Z = ctl_or_sp c. Proof. destruct c; reflexivity. Qed.
Lemma bctl3 c : ((bz c <=? 32) || (bz c =? 127) || (bz c =? 58))%Z = ctl_or_sp c || byte_eqb c COLON.
Proof. destruct c; reflexivity. Qed.

(** ** The relation *)

Definition bi (b : bool) : Z := if b then 1%Z else 0%Z.

Section Sim.
Variable x : bytes.

Definition NameOK (n : bytes) (iv : bool) (m : C.pm) : Prop :=
  exists p0, C.hns m = Some (Z.of_nat p0) /\ C.hne m = Some (Z.of_nat (p0 + length n)) /\
             sl x p0 (p0 + length n) = rev n /\ C.inv m = Some (bi iv).

Definition ValOK (v : bytes) (m : C.pm) : Prop :=
  exists q0, C.hvs m = Some (Z.of_nat q0) /\ C.hve m = Some (Z.of_nat (q0 + length v)) /\
             sl x q0 (q0 + length v) = rev v.

Definition R (k : nat) (st : hst) (m : C.pm) : Prop :=
  match st with
  | HStart => C.st m = C.SStart
  | HName n iv =>
      C.st m = C.SName /\
      exists p0, C.hns m = Some (Z.of_nat p0) /\ p0 + length n = k /\ sl x p0 k = rev n /\
                 C.inv m = Some (bi iv)
  | HSpBefore n iv => C.st m = C.SSpBefore /\ NameOK n iv m
  | HValue n iv v =>
      C.st m = C.SValue /\ NameOK n iv m /\
      exists q0, C.hvs m = Some (Z.of_nat q0) /\ q0 + length v = k /\ sl x q0 k = rev v
  | HSpAfter n iv v j =>
      C.st m = C.SSpAfter /\ NameOK n iv m /\ ValOK v m /\
      exists q0, C.hvs m = Some (Z.of_nat q0) /\ q0 + length v + j = k /\
                 sl x (q0 + length v) k = repeat SP j
  | HAlmost n iv v => C.st m = C.SAlmost /\ NameOK n iv m /\ ValOK v m
  | HHdrAlmost => C.st m = C.SHAlmost
  end.

Definition step_rel (k : nat) (st : hst) (m : C.pm) : Prop :=
  let c := nth k x x00 in
  match hstep st c with
  | HNext st' => exists m', C.step false false (zs x) (Z.of_nat k) (bz c) m = C.RCont m' /\ R (S k) st' m'
  | HLine n iv v => exists m', C.step false false (zs x) (Z.of_nat k) (bz c) m = C.RDone m' /\
                               NameOK n iv m' /\ ValOK v m'
  | HEnd => exists m', C.step false false (zs x) (Z.of_nat k) (bz c) m = C.RHDone m'
  | HInvalid => exists m', C.step false false (zs x) (Z.of_nat k) (bz c) m = C.RInval m'
  end.

Ltac fields := cbn [C.st C.hns C.hne C.hvs C.hve C.inv C.set_st C.set_inv C.set_hns C.set_hne
                    C.set_hvs C.set_hve C.first C.push C.reset] in *.

Lemma step_ok k st m : k < length x -> R k st m -> step_rel k st m.
Proof.
  intros Hk HR. unfold step_rel. cbv zeta.
  set (c := nth k x x00).
  assert (Hc : sl x k (S k) = [c]) by (apply sl_one; exact Hk).
  destruct st as [|n iv|n iv|n iv v|n iv v j|n iv v|]; cbn [R] in HR; cbn [hstep];
    unfold C.step.
  - (* start *)
    rewrite HR. rewrite b13, b10, blow, b95, bctl3.
    destruct (byte_eqb c CR); [eexists; split; [first [reflexivity|assumption]|]; cbn [R]; fields; reflexivity|].
    destruct (byte_eqb c LF); [eexists; reflexivity|].
    destruct (alnum_dash c);
      [eexists; split; [first [reflexivity|assumption]|]; cbn [R]; fields; split; [first [reflexivity|assumption]|];
       exists k; rewrite Hc; repeat split; try reflexivity; cbn [length]; lia|].
    destruct (byte_eqb c x5f);
      [eexists; split; [first [reflexivity|assumption]|]; cbn [R]; fields; split; [first [reflexivity|assumption]|];
       exists k; rewrite Hc; repeat split; try reflexivity; cbn [length]; lia|].
    destruct (ctl_or_sp c || byte_eqb c COLON); [eexists; reflexivity|].
    eexists; split; [first [reflexivity|assumption]|]; cbn [R]; fields; split; [first [reflexivity|assumption]|].
    exists k; rewrite Hc; repeat split; try reflexivity; cbn [length]; lia.
  - (* name *)
    destruct HR as (Hs & p0 & Hp & Hl & Hsl & Hi). rewrite Hs.
    rewrite blow, b95, b58, bctl, andb_false_r. cbn [andb].
    assert (Hsl' : sl x p0 (S k) = rev (c :: n)) by (rewrite sl_snoc, Hsl by lia; reflexivity).
    destruct (alnum_dash c).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; fields. split; [first [reflexivity|assumption]|].
      exists p0; repeat split; try assumption; cbn [length]; lia. }
    destruct (byte_eqb c x5f).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; fields. split; [first [reflexivity|assumption]|].
      exists p0; repeat split; try assumption; cbn [length]; lia. }
    destruct (byte_eqb c COLON).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK; fields. split; [first [reflexivity|assumption]|].
      exists p0; rewrite Hl; repeat split; assumption. }
    destruct (ctl_or_sp c); [eexists; reflexivity|].
    eexists; split; [first [reflexivity|assumption]|]. cbn [R]; fields. split; [first [reflexivity|assumption]|].
    exists p0; repeat split; try assumption; cbn [length]; lia.
  - (* spaces before the value *)
    destruct HR as (Hs & HN). rewrite Hs. rewrite b32, b13, b10, b0.
    unfold NameOK in *.
    destruct (byte_eqb c SP) eqn:E1.
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; split; assumption. }
    destruct (byte_eqb c CR).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK, ValOK; fields.
      split; [first [reflexivity|assumption]|]. split; [exact HN|].
      exists k. rewrite Nat.add_0_r, sl_nil. repeat split; reflexivity. }
    destruct (byte_eqb c LF).
    { eexists; split; [first [reflexivity|assumption]|]. unfold ValOK; fields. split; [exact HN|].
      exists k. rewrite Nat.add_0_r, sl_nil. repeat split; reflexivity. }
    destruct (byte_eqb c x00); [eexists; reflexivity|].
    eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK; fields. split; [first [reflexivity|assumption]|].
    split; [exact HN|]. exists k. rewrite Hc. repeat split; cbn [length]; lia.
  - (* value *)
    destruct HR as (Hs & HN & q0 & Hq & Hl & Hsl). rewrite Hs. rewrite b32, b13, b10, b0.
    unfold NameOK in *.
    destruct (byte_eqb c SP) eqn:E1.
    { apply byte_eqb_eq in E1.
      eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK, ValOK; fields.
      split; [first [reflexivity|assumption]|]. split; [exact HN|]. split.
      - exists q0. rewrite Hl. repeat split; assumption.
      - exists q0. rewrite Hl, Hc, E1. repeat split; [assumption|lia]. }
    destruct (byte_eqb c CR).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK, ValOK; fields.
      split; [first [reflexivity|assumption]|]. split; [exact HN|]. exists q0. rewrite Hl. repeat split; assumption. }
    destruct (byte_eqb c LF).
    { eexists; split; [first [reflexivity|assumption]|]. unfold ValOK; fields. split; [exact HN|].
      exists q0. rewrite Hl. repeat split; assumption. }
    destruct (byte_eqb c x00); [eexists; reflexivity|].
    eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK; fields. split; [first [reflexivity|assumption]|].
    split; [exact HN|]. exists q0. repeat split; [assumption|cbn [length]; lia|].
    rewrite sl_snoc, Hsl by lia. reflexivity.
  - (* spaces after the value *)
    destruct HR as (Hs & HN & HV & q0 & Hq & Hl & Hsp). rewrite Hs. rewrite b32, b13, b10, b0.
    destruct (byte_eqb c SP) eqn:E1.
    { apply byte_eqb_eq in E1.
      eexists; split; [first [reflexivity|assumption]|]. cbn [R]. split; [assumption|]. split; [exact HN|].
      split; [exact HV|]. exists q0. repeat split; [assumption|lia|].
      rewrite sl_snoc, Hsp by lia. fold c. rewrite E1.
      change [SP] with (repeat SP 1). rewrite <- repeat_app. f_equal. lia. }
    destruct (byte_eqb c CR).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]; fields. split; [first [reflexivity|assumption]|]. split; assumption. }
    destruct (byte_eqb c LF).
    { eexists; split; [first [reflexivity|assumption]|]. split; assumption. }
    destruct (byte_eqb c x00); [eexists; reflexivity|].
    eexists; split; [first [reflexivity|assumption]|]. cbn [R]; unfold NameOK in *; fields. split; [first [reflexivity|assumption]|].
    split; [exact HN|]. destruct HV as (q1 & Hq1 & _ & Hsv). rewrite Hq in Hq1.
    injection Hq1 as Hq1. apply Nat2Z.inj in Hq1. subst q1.
    exists q0. repeat split; [assumption| cbn [length]; rewrite length_app, repeat_length; lia|].
    rewrite sl_snoc by lia. rewrite (sl_app x q0 (q0 + length v) k) by lia.
    rewrite Hsv, Hsp. cbn [rev]. rewrite rev_app_distr, rev_repeat. reflexivity.
  - (* CR seen *)
    destruct HR as (Hs & HN & HV). rewrite Hs. rewrite b13, b10. cbn [hstep].
    destruct (byte_eqb c LF).
    { eexists; split; [first [reflexivity|assumption]|]. split; assumption. }
    destruct (byte_eqb c CR).
    { eexists; split; [first [reflexivity|assumption]|]. cbn [R]. repeat split; assumption. }
    eexists; reflexivity.
  - (* CR of the empty line seen *)
    rewrite HR, b10. destruct (byte_eqb c LF); eexists; reflexivity.
Qed.

Lemma skipn_zs k : skipn k (zs x) = zs (skipn k x).
Proof. apply skipn_map. Qed.

Lemma slice_zs i j : i <= j -> C.slice (zs x) (Z.of_nat i) (Z.of_nat j - Z.of_nat i) = zs (sl x i j).
Proof.
  intros H. unfold C.slice, sl, zs. rewrite Nat2Z.id.
  replace (Z.to_nat (Z.of_nat j - Z.of_nat i)) with (j - i) by lia.
  rewrite skipn_map, firstn_map. reflexivity.
Qed.

Lemma sim : forall f k st m g, R k st m -> k <= length x -> length x - k < f -> length x - k < g ->
  handle g (zs x) (C.run false false (zs x) (Z.of_nat k) (zs (skipn k x)) m) =
  lift (hrun f st (skipn k x)).
Proof.
  induction f as [|f IH]; intros k st m g HR Hk Hf Hg; [lia|].
  destruct (Nat.eq_dec k (length x)) as [->|Hlt].
  - rewrite skipn_all. change (zs []) with (@nil Z). reflexivity.
  - assert (Hk' : k < length x) by lia.
    pose proof (step_ok k st m Hk' HR) as Hs. unfold step_rel in Hs.
    rewrite (skipn_cons_nth x k Hk').
    change (zs (nth k x x00 :: skipn (S k) x)) with (bz (nth k x x00) :: zs (skipn (S k) x)).
    cbn [C.run hrun].
    destruct (hstep st (nth k x x00)) as [st'|n iv v| |] eqn:E;
      [destruct Hs as (m' & Hst & HR')|destruct Hs as (m' & Hst & HR')|destruct Hs as (m' & Hst)
      |destruct Hs as (m' & Hst)]; rewrite Hst; cbv iota beta.
    + replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia.
      apply IH; [exact HR'|lia|lia|lia].
    + destruct HR' as [(p0 & Hns & Hne & Hn & Hi) (q0 & Hvs & Hve & Hv)].
      cbn [handle]. rewrite Hns, Hne, Hvs, Hve, Hi.
      destruct g as [|g]; [lia|]. rewrite hcaller_S.
      replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia.
      unfold C.parse. rewrite Nat2Z.id, skipn_zs.
      rewrite (IH (S k) HStart C.fresh g) by (reflexivity || lia).
      unfold emit. destruct iv; cbn [bi Z.eqb]; [reflexivity|].
      rewrite !slice_zs by lia. rewrite Hn, Hv.
      destruct (hrun f HStart (skipn (S k) x)); reflexivity.
    + cbn [handle lift map]. replace (Z.to_nat (Z.of_nat k + 1)) with (S k) by lia.
      rewrite skipn_zs. reflexivity.
    + reflexivity.
Qed.

End Sim.

(** ** The theorem *)

Theorem headers_bridge x : hcaller (S (S (length x))) (zs x) 0 = lift (ngx_headers x).
Proof.
  rewrite hcaller_S.
  exact (sim x (S (length x)) 0 HStart C.fresh (S (length x)) eq_refl ltac:(lia) ltac:(lia) ltac:(lia)).
Qed.

Print Assumptions headers_bridge.
