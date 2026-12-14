(** * [ngx_http_validate_host]: the fv-http model is what the C code computes.

    - [NgxReq.validate_host] (fv-http): read from the source by hand; used
      for the Host header and the request-line host in [NgxReq.ngx_req];
    - [SpecHost.host_model] (fv-nginx, pinned in [bridge/nginx/]): the VST
      proof [Verif_host.body_ngx_http_validate_host] shows the compiled C
      code computes it.

    [validate_host_bridge]: on every byte string, fv-http accepts exactly
    when the C code returns NGX_OK. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes NgxReq.
From FvHttp Require NgxReqLine.
From FvNgxBridge Require ReqLineStep.
From NginxFV Require SpecHost.
Import ListNotations.
Local Open Scope nat_scope.

Module C := NginxFV.SpecHost.
Notation bz := ReqLineStep.bz.
Notation zs := ReqLineStep.zs.

(** ** Bytes *)

Lemma name_corr i c a :
  C.name_step i (bz c) a =
  if byte_eqb c x3a then Some (C.set_hl C.HPort i a)
  else if byte_eqb c x2e then C.dot_step i a
  else if host_char c then Some (if C.is_upper (bz c) then C.set_up a else a)
  else None.
Proof. destruct c; reflexivity. Qed.

Lemma lit_corr i c a :
  C.lit_step i (bz c) a =
  if byte_eqb c x5d then Some (C.set_hl C.HEnd (i + 1) a)
  else if byte_eqb c x2e then C.dot_step i a
  else if ip_lit_char c then Some (if C.is_upper (bz c) then C.set_up a else a)
  else None.
Proof. destruct c; reflexivity. Qed.

Lemma eq91 c : (bz c =? 91)%Z = byte_eqb c x5b.
Proof. destruct c; reflexivity. Qed.

Lemma eq58 c : (bz c =? 58)%Z = byte_eqb c x3a.
Proof. destruct c; reflexivity. Qed.

Lemma digit_corr c : C.is_digit (bz c) = NgxReqLine.is_digit c.
Proof. destruct c; reflexivity. Qed.

Lemma digit_val c : NgxReqLine.is_digit c = true ->
  (bz c - 48 = Z.of_nat (bnat c - 48))%Z /\ bnat c - 48 <= 9.
Proof. destruct c; intro H; try discriminate H; split; first [reflexivity | cbv; lia]. Qed.

Lemma port_ovf p d : d <= 9 ->
  ((6553 <=? p) && ((6553 <? p) || (5 <? d))) = (65535 <? Z.of_nat p * 10 + Z.of_nat d)%Z.
Proof.
  intros Hd. apply eq_true_iff_eq.
  replace 6553 with (Z.to_nat 6553) by reflexivity.
  rewrite andb_true_iff, orb_true_iff, Nat.leb_le, !Nat.ltb_lt, Z.ltb_lt. lia.
Qed.

(** ** The simulation *)

Definition hm (s : vh) : C.hst :=
  match s with VStart => C.HStart | VHost => C.HName | VIp => C.HLit | VEnd => C.HEnd | VPort _ => C.HPort end.

Section Host.
Variable u : bytes.
Let n := length u.

Definition oz (o : option nat) : Z := match o with Some d => Z.of_nat d | None => Z.of_nat n end.

Definition Rel (i : nat) (s : vh) (dot hl : option nat) (a : C.acc) : Prop :=
  C.st a = hm s /\
  C.port a = Z.of_nat (match s with VPort p => p | _ => 0 end) /\
  C.dot a = oz dot /\ C.hl a = oz hl /\
  (forall d, dot = Some d -> d < i) /\ (forall k, hl = Some k -> k <= i).

Lemma dot_corr i dot a :
  C.dot a = oz dot -> (forall d, dot = Some d -> d < i) -> i < n ->
  C.dot_step (Z.of_nat i) a =
  if (match dot with Some d => negb (S d =? i) | None => true end)
  then Some (C.set_dot (Z.of_nat i) a) else None.
Proof.
  intros Hd Hl Hi. unfold C.dot_step. rewrite Hd. unfold oz.
  destruct dot as [d|].
  - specialize (Hl d eq_refl).
    destruct (Nat.eqb_spec (S d) i); cbn [negb].
    + rewrite (proj2 (Z.eqb_eq _ _)) by lia. reflexivity.
    + rewrite (proj2 (Z.eqb_neq _ _)) by lia. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _)) by lia. reflexivity.
Qed.

Ltac rel :=
  unfold Rel in *;
  cbn [C.st C.dot C.hl C.port C.up C.set_st C.set_hl C.set_dot C.set_up C.set_port hm oz] in *;
  repeat split; try assumption; try congruence;
  try (intros ? E; injection E as <-; lia);
  try (intros ? E; match goal with H : forall _, _ = Some _ -> _ |- _ => apply H in E; lia end);
  try (unfold oz; lia).

Lemma run_corr : forall v i s dot hl a,
  Rel i s dot hl a -> i + length v = n ->
  match vh_run s i dot hl v, C.run (Z.of_nat i) (zs v) a with
  | None, None => True
  | Some (s', dot', hl'), Some a' => Rel n s' dot' hl' a'
  | _, _ => False
  end.
Proof.
  induction v as [|c v IH]; intros i s dot hl a HR Hn.
  - cbn in Hn. rewrite Nat.add_0_r in Hn. subst i. exact HR.
  - change (zs (c :: v)) with (bz c :: zs v). cbn [vh_run C.run length] in *.
    assert (Hi : i < n) by lia.
    assert (Hsi : (Z.of_nat i + 1)%Z = Z.of_nat (S i)) by lia. rewrite Hsi.
    assert (HR' := HR). destruct HR' as (Hs & Hp & Hd & Hh & Hdl & Hhl).
    unfold C.step. rewrite Hs.
    destruct s as [| | | |p]; cbn [hm].
    + (* start *)
      rewrite eq91. destruct (byte_eqb c x5b).
      { apply IH; [rel|lia]. }
      rewrite name_corr. cbn [C.set_st].
      destruct (byte_eqb c x3a); [apply IH; [rel|lia]|].
      destruct (byte_eqb c x2e).
      { erewrite dot_corr by (cbn; eassumption || lia).
        destruct (match dot with Some d => negb (S d =? i) | None => true end); [|exact I].
        apply IH; [rel|lia]. }
      destruct (host_char c); [|exact I].
      destruct (C.is_upper (bz c)); (apply IH; [rel|lia]).
    + (* host *)
      rewrite name_corr.
      destruct (byte_eqb c x3a); [apply IH; [rel|lia]|].
      destruct (byte_eqb c x2e).
      { erewrite dot_corr by eassumption.
        destruct (match dot with Some d => negb (S d =? i) | None => true end); [|exact I].
        apply IH; [rel|lia]. }
      destruct (host_char c); [|exact I].
      destruct (C.is_upper (bz c)); (apply IH; [rel|lia]).
    + (* IP literal *)
      rewrite lit_corr.
      destruct (byte_eqb c x5d).
      { rewrite Hsi. apply IH; [rel|lia]. }
      destruct (byte_eqb c x2e).
      { erewrite dot_corr by eassumption.
        destruct (match dot with Some d => negb (S d =? i) | None => true end); [|exact I].
        apply IH; [rel|lia]. }
      destruct (ip_lit_char c); [|exact I].
      destruct (C.is_upper (bz c)); (apply IH; [rel|lia]).
    + (* after "]" *)
      rewrite eq58. destruct (byte_eqb c x3a); [|exact I].
      apply IH; [rel|lia].
    + (* port *)
      rewrite digit_corr. destruct (NgxReqLine.is_digit c) eqn:E; [|exact I].
      destruct (digit_val c E) as [Ev Hle]. cbv zeta.
      rewrite Ev, Hp, (port_ovf p _ Hle).
      destruct (65535 <? Z.of_nat p * 10 + Z.of_nat (bnat c - 48))%Z; [exact I|].
      apply IH; [|lia].
      unfold Rel in *. destruct HR as (Hs' & Hp' & Hd' & Hh' & Hdl' & Hhl').
      cbn [C.st C.dot C.hl C.port C.set_port] in *.
      repeat split; try assumption; try (intros; lia).
      all: intros ? E'; first [apply Hdl' in E' | apply Hhl' in E']; lia.
Qed.

End Host.

(** ** The theorem *)

Theorem validate_host_bridge u :
  validate_host u = match C.host_model (zs u) with Some _ => true | None => false end.
Proof.
  unfold validate_host, C.host_model.
  assert (HR : Rel u 0 VStart None None (C.init (Z.of_nat (length (zs u))))).
  { unfold ReqLineStep.zs. rewrite length_map.
    unfold Rel, C.init, oz. cbn. repeat split; intros; discriminate. }
  pose proof (run_corr u u 0 VStart None None _ HR eq_refl) as H.
  change (Z.of_nat 0) with 0%Z in H.
  destruct (vh_run VStart 0 None None u) as [[[s dot] hl]|];
    destruct (C.run 0 (zs u) _) as [a|]; try contradiction; [|reflexivity].
  destruct H as (Hs & _ & Hd & Hh & Hdl & Hhl).
  unfold C.finish. rewrite Hs, Hd, Hh.
  destruct s; cbn [hm]; try reflexivity;
  unfold oz;
  (destruct hl as [k|]; [assert (Hk : k <= length u) by (apply Hhl; reflexivity)|]);
  (destruct dot as [d|]; [assert (Hd' : d < length u) by (apply Hdl; reflexivity)|]);
  repeat match goal with
  | |- context [(?x =? ?y)%Z] => destruct (Z.eqb_spec x y)
  | |- context [(?x =? ?y)] => destruct (Nat.eqb_spec x y)
  end; cbn [negb]; try reflexivity;
  repeat match goal with
  | H : context [if (?x =? ?y)%Z then _ else _] |- _ => destruct (Z.eqb_spec x y)
  | H : context [if (?x =? ?y) then _ else _] |- _ => destruct (Nat.eqb_spec x y)
  end; lia.
Qed.

Print Assumptions validate_host_bridge.


