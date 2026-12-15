(** * SP runs (RFC 9112 §5.2).

    A server that unfolds obs-fold MAY replace it with "one or more SP"
    octets.  The number is the recipient's choice, so field values are
    determined only up to the length of SP runs.  [sq u] collapses every
    run of SP in [u] to one SP; two values are equivalent when they have
    the same [sq].  This file proves that everything the semantics reads
    from a field value is invariant under that equivalence: trimming, NUL
    replacement, the field-value grammar, list splitting, the grammars of
    Transfer-Encoding, Content-Length and Host, coding names and
    lower-casing. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Mono.
Import ListNotations.

Definition isSP (b : byte) : bool := byte_eqb b SP.

Fixpoint sq (u : bytes) : bytes :=
  match u with
  | [] => []
  | b :: r =>
      if isSP b then
        match r with
        | c :: _ => if isSP c then sq r else b :: sq r
        | [] => [b]
        end
      else b :: sq r
  end.

Fixpoint drop_sp (u : bytes) : bytes :=
  match u with b :: r => if isSP b then drop_sp r else u | [] => [] end.

Lemma isSP_true b : isSP b = true -> b = SP.
Proof. unfold isSP. intros H. apply byte_eqb_eq in H. exact H. Qed.

Lemma isSP_SP : isSP SP = true.
Proof. reflexivity. Qed.

Lemma sq_nsp b r : isSP b = false -> sq (b :: r) = b :: sq r.
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma sq_sp_sp r : sq (SP :: SP :: r) = sq (SP :: r).
Proof. reflexivity. Qed.

Lemma sq_sp r : sq (SP :: r) = SP :: sq (drop_sp r).
Proof.
  induction r as [|c r IH]; [reflexivity|].
  destruct (isSP c) eqn:Ec.
  - apply isSP_true in Ec. subst c. rewrite sq_sp_sp, IH. reflexivity.
  - change (sq (SP :: c :: r)) with (if isSP c then sq (c :: r) else SP :: sq (c :: r)).
    rewrite Ec. cbn [drop_sp]. rewrite Ec. reflexivity.
Qed.

Lemma drop_sp_len r : length (drop_sp r) <= length r.
Proof. induction r as [|c r IH]; simpl; [lia|]. destruct (isSP c); simpl; lia. Qed.

(** The first byte is kept. *)
Lemma sq_hd b r : exists t, sq (b :: r) = b :: t.
Proof.
  destruct (isSP b) eqn:E.
  - apply isSP_true in E. subst. rewrite sq_sp. eauto.
  - rewrite sq_nsp by exact E. eauto.
Qed.

Lemma sq_nil u : sq u = [] <-> u = [].
Proof.
  split; [|intros ->; reflexivity]. destruct u as [|b r]; [auto|].
  destruct (sq_hd b r) as [t ->]. discriminate.
Qed.

Lemma sq_ind (P : bytes -> Prop) :
  P [] ->
  (forall r, P (drop_sp r) -> P (SP :: r)) ->
  (forall b r, isSP b = false -> P r -> P (b :: r)) ->
  forall u, P u.
Proof.
  intros H0 Hs Hb u. remember (length u) as n eqn:En. revert u En.
  induction n as [n IH] using lt_wf_ind. intros [|b r] En; [exact H0|].
  destruct (isSP b) eqn:E.
  - apply isSP_true in E. subst b. apply Hs. apply (IH (length (drop_sp r))); [|reflexivity].
    pose proof (drop_sp_len r). simpl in En. lia.
  - apply Hb; [exact E|]. apply (IH (length r)); [simpl in En; lia|reflexivity].
Qed.

Lemma Forall_drop_sp P r : Forall P r -> Forall P (drop_sp r).
Proof. induction 1 as [|c r Hc Hr IH]; simpl; [constructor|]. destruct (isSP c); auto. Qed.

(** Removing SPs keeps a byte property that holds of SP. *)
Lemma Forall_sq (P : byte -> Prop) u : P SP -> Forall P u <-> Forall P (sq u).
Proof.
  intros HS. revert u; apply sq_ind; [|intros r IH|intros b r Hb IH].
  - simpl. tauto.
  - rewrite sq_sp. split.
    + intros H. inversion H as [|? ? _ H']; subst. constructor; [exact HS|].
      apply IH. apply Forall_drop_sp. exact H'.
    + intros H. inversion H as [|? ? _ H']; subst. constructor; [exact HS|].
      apply IH in H'. clear IH H. induction r as [|c r IHr]; [constructor|].
      simpl in H'. destruct (isSP c) eqn:Ec.
      * apply isSP_true in Ec. subst. constructor; auto.
      * exact H'.
  - rewrite sq_nsp by exact Hb. split; intros H; inversion H; subst; constructor; auto; apply IH; auto.
Qed.

Lemma drop_sp_idem r : drop_sp (drop_sp r) = drop_sp r.
Proof. induction r as [|c r IH]; [reflexivity|]. simpl. destruct (isSP c) eqn:E; [exact IH|]. simpl. rewrite E. reflexivity. Qed.

Lemma drop_sp_nsp c d : isSP c = false -> drop_sp (c :: d) = c :: d.
Proof. intros E. simpl. rewrite E. reflexivity. Qed.

Lemma drop_sp_sq r : drop_sp (sq r) = sq (drop_sp r).
Proof.
  revert r; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp. change (drop_sp (SP :: sq (drop_sp r))) with (drop_sp (sq (drop_sp r))).
    change (drop_sp (SP :: r)) with (drop_sp r). rewrite IH, drop_sp_idem. reflexivity.
  - rewrite sq_nsp by exact Hb. rewrite !drop_sp_nsp by exact Hb. rewrite sq_nsp by exact Hb. reflexivity.
Qed.

Lemma sq_drop_sp_hd r : match sq (drop_sp r) with b :: _ => isSP b = false | [] => True end.
Proof.
  induction r as [|c r IH]; [exact I|]. simpl. destruct (isSP c) eqn:E; [exact IH|].
  rewrite sq_nsp by exact E. exact E.
Qed.

Lemma sq_idem u : sq (sq u) = sq u.
Proof.
  revert u; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp. pose proof (sq_drop_sp_hd r) as Hh.
    destruct (sq (drop_sp r)) as [|c t] eqn:E; [reflexivity|].
    change (sq (SP :: c :: t)) with (if isSP c then sq (c :: t) else SP :: sq (c :: t)).
    rewrite Hh. f_equal. exact IH.
  - rewrite !sq_nsp by exact Hb. rewrite IH. reflexivity.
Qed.

(** ** Concatenation *)

Lemma drop_sp_app r w : drop_sp (r ++ w) = drop_sp (drop_sp r ++ w).
Proof. induction r as [|c r IH]; [reflexivity|]. simpl. destruct (isSP c) eqn:E; [exact IH|]. simpl. rewrite E. reflexivity. Qed.

Lemma drop_sp_shape r : drop_sp r = [] \/ exists c d, drop_sp r = c :: d /\ isSP c = false.
Proof.
  induction r as [|c r IH]; [left; reflexivity|]. simpl. destruct (isSP c) eqn:E; [exact IH|].
  right. eauto.
Qed.

Lemma sq_app_l a w : sq (a ++ w) = sq (sq a ++ w).
Proof.
  revert a; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - change ((SP :: r) ++ w) with (SP :: (r ++ w)). rewrite sq_sp, (sq_sp r).
    change ((SP :: sq (drop_sp r)) ++ w) with (SP :: (sq (drop_sp r) ++ w)). rewrite sq_sp. f_equal.
    rewrite drop_sp_app. destruct (drop_sp_shape r) as [E | (c & d & E & Hc)]; rewrite E in *; [reflexivity|].
    rewrite sq_nsp by exact Hc. rewrite sq_nsp in IH by exact Hc.
    change ((c :: d) ++ w) with (c :: (d ++ w)). change ((c :: sq d) ++ w) with (c :: (sq d ++ w)).
    rewrite !drop_sp_nsp by exact Hc. exact IH.
  - change ((b :: r) ++ w) with (b :: (r ++ w)). rewrite !sq_nsp by exact Hb.
    change ((b :: sq r) ++ w) with (b :: (sq r ++ w)). rewrite sq_nsp by exact Hb. rewrite IH. reflexivity.
Qed.

(** Two SPs in a row are one. *)
Lemma sq_dup a v : sq (a ++ SP :: SP :: v) = sq (a ++ SP :: v).
Proof.
  revert a; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - change ((SP :: r) ++ SP :: SP :: v) with (SP :: (r ++ SP :: SP :: v)).
    change ((SP :: r) ++ SP :: v) with (SP :: (r ++ SP :: v)). rewrite !sq_sp. f_equal.
    rewrite (drop_sp_app r), (drop_sp_app r (SP :: v)).
    destruct (drop_sp_shape r) as [E | (c & d & E & Hc)]; rewrite E in *; [reflexivity|].
    change ((c :: d) ++ SP :: SP :: v) with (c :: (d ++ SP :: SP :: v)) in *.
    change ((c :: d) ++ SP :: v) with (c :: (d ++ SP :: v)) in *.
    rewrite !drop_sp_nsp by exact Hc. exact IH.
  - change ((b :: r) ++ SP :: SP :: v) with (b :: (r ++ SP :: SP :: v)).
    change ((b :: r) ++ SP :: v) with (b :: (r ++ SP :: v)). rewrite !sq_nsp by exact Hb. rewrite IH. reflexivity.
Qed.

Lemma sq_repeat a k v : sq (a ++ repeat SP (S k) ++ v) = sq (a ++ SP :: v).
Proof.
  induction k as [|k IH]; [reflexivity|]. change (repeat SP (S (S k)) ++ v) with (SP :: SP :: repeat SP k ++ v).
  rewrite sq_dup. exact IH.
Qed.

(** [sq] is a congruence for consing. *)
Lemma sq_cons_cong b x y : sq x = sq y -> sq (b :: x) = sq (b :: y).
Proof.
  intros H. destruct (isSP b) eqn:E.
  - apply isSP_true in E. subst. rewrite !sq_sp, <- !drop_sp_sq, H. reflexivity.
  - rewrite !sq_nsp by exact E. rewrite H. reflexivity.
Qed.

Lemma sq_app_cong a x y : sq x = sq y -> sq (a ++ x) = sq (a ++ y).
Proof. intros H. induction a as [|b a IH]; [exact H|]. apply sq_cons_cong. exact IH. Qed.

Lemma sq_app_cong_l a b w : sq a = sq b -> sq (a ++ w) = sq (b ++ w).
Proof. intros H. rewrite (sq_app_l a), (sq_app_l b), H. reflexivity. Qed.

(** ** Trimming *)

Lemma ltrim_drop_sp r : ltrim (drop_sp r) = ltrim r.
Proof. induction r as [|c r IH]; [reflexivity|]. simpl. destruct (isSP c) eqn:E.
  - apply isSP_true in E. subst. exact IH.
  - simpl. reflexivity.
Qed.

Lemma sq_ltrim u : sq (ltrim u) = ltrim (sq u).
Proof.
  revert u; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp. change (ltrim (SP :: r)) with (ltrim r).
    change (ltrim (SP :: sq (drop_sp r))) with (ltrim (sq (drop_sp r))).
    rewrite <- IH, ltrim_drop_sp. reflexivity.
  - rewrite sq_nsp by exact Hb. simpl. destruct (is_sp_htab b); [exact IH|].
    rewrite sq_nsp by exact Hb. reflexivity.
Qed.

Lemma ltrim_app_ws w y : Forall (fun b => is_sp_htab b = true) w -> ltrim (w ++ y) = ltrim y.
Proof. induction 1 as [|b w Hb _ IH]; [reflexivity|]. simpl. rewrite Hb. exact IH. Qed.

Lemma rtrim_app_ws x w : Forall (fun b => is_sp_htab b = true) w -> rtrim (x ++ w) = rtrim x.
Proof.
  intros H. unfold rtrim. rewrite rev_app_distr, ltrim_app_ws; [reflexivity|].
  apply Forall_rev. exact H.
Qed.

Lemma rtrim_last y c : is_sp_htab c = false -> rtrim (y ++ [c]) = y ++ [c].
Proof. intros H. unfold rtrim. rewrite rev_app_distr. simpl. rewrite H. simpl. rewrite rev_involutive. reflexivity. Qed.

Lemma rtrim_shape u : rtrim u = [] \/ exists y c, rtrim u = y ++ [c] /\ is_sp_htab c = false.
Proof.
  unfold rtrim. remember (rev u) as v eqn:Ev. clear Ev u.
  induction v as [|b v IH]; [left; reflexivity|]. simpl. destruct (is_sp_htab b) eqn:E; [exact IH|].
  right. exists (rev v), b. split; [reflexivity|exact E].
Qed.

Lemma drop_sp_app_nsp y c w : isSP c = false -> drop_sp (y ++ c :: w) = drop_sp y ++ c :: w.
Proof.
  intros Hc. induction y as [|b y IH]; [apply drop_sp_nsp; exact Hc|]. simpl. destruct (isSP b) eqn:E; [exact IH|].
  reflexivity.
Qed.

Lemma sq_app_last c : isSP c = false -> forall y w, sq (y ++ c :: w) = sq (y ++ [c]) ++ sq w.
Proof.
  intros Hc. apply (sq_ind (fun y => forall w, sq (y ++ c :: w) = sq (y ++ [c]) ++ sq w));
    [|intros r IH|intros b r Hb IH]; intros w.
  - cbn [app]. rewrite !sq_nsp by exact Hc. reflexivity.
  - change ((SP :: r) ++ c :: w) with (SP :: (r ++ c :: w)). change ((SP :: r) ++ [c]) with (SP :: (r ++ [c])).
    rewrite !sq_sp, !drop_sp_app_nsp by exact Hc. rewrite IH. reflexivity.
  - change ((b :: r) ++ c :: w) with (b :: (r ++ c :: w)). change ((b :: r) ++ [c]) with (b :: (r ++ [c])).
    rewrite !sq_nsp by exact Hb. rewrite IH. reflexivity.
Qed.

Lemma sq_last c : isSP c = false -> forall y, exists y', sq (y ++ [c]) = y' ++ [c].
Proof.
  intros Hc. apply (sq_ind (fun y => exists y', sq (y ++ [c]) = y' ++ [c]));
    [|intros r [y' IH]|intros b r Hb [y' IH]].
  - exists []. cbn [app]. rewrite sq_nsp by exact Hc. reflexivity.
  - change ((SP :: r) ++ [c]) with (SP :: (r ++ [c])). rewrite sq_sp.
    rewrite (drop_sp_app_nsp r c []) by exact Hc. rewrite IH. exists (SP :: y'). reflexivity.
  - change ((b :: r) ++ [c]) with (b :: (r ++ [c])). rewrite sq_nsp by exact Hb. rewrite IH.
    exists (b :: y'). reflexivity.
Qed.

Lemma ws_isSP_false c : is_sp_htab c = false -> isSP c = false.
Proof. unfold is_sp_htab, isSP. intros H. apply orb_false_iff in H. apply H. Qed.

Lemma ws_SP : is_sp_htab SP = true.
Proof. reflexivity. Qed.

Lemma sq_rtrim u : sq (rtrim u) = rtrim (sq u).
Proof.
  destruct (rtrim_split u) as (w & Hu & Hw).
  assert (Hw' : Forall (fun b => is_sp_htab b = true) (sq w)) by exact (proj1 (Forall_sq _ w ws_SP) Hw).
  destruct (rtrim_shape u) as [E | (y & c & E & Hc)]; rewrite E in Hu; rewrite E, Hu.
  - simpl. rewrite <- (app_nil_l (sq w)), rtrim_app_ws by exact Hw'. reflexivity.
  - pose proof (ws_isSP_false _ Hc) as Hc'. rewrite <- app_assoc. simpl.
    rewrite (sq_app_last c Hc' y w). destruct (sq_last c Hc' y) as [y' Hy]. rewrite Hy.
    rewrite rtrim_app_ws by exact Hw'. rewrite rtrim_last by exact Hc. reflexivity.
Qed.

Lemma sq_trim u : sq (trim u) = trim (sq u).
Proof. unfold trim. rewrite sq_rtrim, sq_ltrim. reflexivity. Qed.

(** ** Mapping bytes that fix SP *)

Lemma drop_sp_map g r : g SP = SP -> drop_sp (map g r) = drop_sp (map g (drop_sp r)).
Proof.
  intros Hg. induction r as [|c r IH]; [reflexivity|]. simpl. destruct (isSP c) eqn:E.
  - apply isSP_true in E. subst. rewrite Hg. simpl. exact IH.
  - simpl. reflexivity.
Qed.

Lemma sq_map g u : g SP = SP -> sq (map g u) = sq (map g (sq u)).
Proof.
  intros Hg. revert u; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp. simpl map. rewrite Hg, !sq_sp. f_equal.
    rewrite drop_sp_map by exact Hg.
    rewrite <- (drop_sp_sq (map g (drop_sp r))), <- (drop_sp_sq (map g (sq (drop_sp r)))), IH. reflexivity.
  - rewrite sq_nsp by exact Hb. simpl map. apply sq_cons_cong. exact IH.
Qed.

Lemma sq_map_cong g u v : g SP = SP -> sq u = sq v -> sq (map g u) = sq (map g v).
Proof. intros Hg H. rewrite (sq_map g u Hg), (sq_map g v Hg), H. reflexivity. Qed.

Lemma sq_fvalue p pos u v : sq u = sq v -> sq (fvalue p pos u) = sq (fvalue p pos v).
Proof. intros H. unfold fvalue. destruct (nul_sp p pos); [|exact H]. apply sq_map_cong; [reflexivity|exact H]. Qed.

Lemma sq_lower u : sq (lower u) = lower (sq u).
Proof.
  unfold lower. revert u; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp. simpl map. change (lower_byte SP) with SP. rewrite sq_sp. f_equal.
    rewrite <- IH. f_equal. clear IH. induction r as [|c r IHr]; [reflexivity|]. simpl.
    destruct (isSP c) eqn:E.
    + apply isSP_true in E. subst. exact IHr.
    + assert (E' : isSP (lower_byte c) = false) by (destruct c; vm_compute in E |- *; first [reflexivity|discriminate E]).
      simpl. rewrite E'. reflexivity.
  - rewrite sq_nsp by exact Hb. simpl map.
    assert (E' : isSP (lower_byte b) = false) by (destruct b; vm_compute in Hb |- *; first [reflexivity|discriminate Hb]).
    rewrite sq_nsp by exact E'. rewrite IH. reflexivity.
Qed.

(** ** List splitting *)

Lemma map_sq_cons_hd b l : isSP b = false -> map sq (cons_hd b l) = cons_hd b (map sq l).
Proof. intros H. destruct l as [|w ws]; cbn [map cons_hd]; rewrite sq_nsp by exact H; reflexivity. Qed.

Lemma map_sq_cons_hd_sp2 l : map sq (cons_hd SP (cons_hd SP l)) = map sq (cons_hd SP l).
Proof. destruct l; reflexivity. Qed.

(** A head piece that does not start with SP. *)
Definition hd_nsp (l : list bytes) : Prop :=
  match l with (c :: _) :: _ => isSP c = false | _ => True end.

Lemma map_sq_cons_hd_sp l : hd_nsp l -> map sq (cons_hd SP l) = cons_hd SP (map sq l).
Proof.
  destruct l as [|[|c w] ws]; intros H; try reflexivity. simpl in H. simpl.
  change (sq (SP :: c :: w)) with (if isSP c then sq (c :: w) else SP :: sq (c :: w)). rewrite H. reflexivity.
Qed.

Lemma split_list_aux_sp q e x : split_list_aux q e (SP :: x) = cons_hd SP (split_list_aux q false x).
Proof. destruct q, e; reflexivity. Qed.

Lemma split_list_aux_hd q x : (match x with c :: _ => isSP c = false | [] => True end) ->
  hd_nsp (split_list_aux q false x).
Proof.
  destruct x as [|c x]; intros H; [exact I|]. simpl.
  destruct q; repeat (destruct (byte_eqb _ _)); destruct (split_list_aux _ _ x) as [|[|] ];
    simpl; auto.
Qed.

Lemma split_list_aux_drop q r :
  map sq (cons_hd SP (split_list_aux q false r)) = map sq (cons_hd SP (split_list_aux q false (drop_sp r))).
Proof.
  induction r as [|c r IH]; [reflexivity|]. simpl drop_sp. destruct (isSP c) eqn:E; [|reflexivity].
  apply isSP_true in E. subst. rewrite split_list_aux_sp, map_sq_cons_hd_sp2. exact IH.
Qed.

Lemma split_list_aux_sq u : forall q e, split_list_aux q e (sq u) = map sq (split_list_aux q e u).
Proof.
  revert u; apply (sq_ind (fun u => forall q e, split_list_aux q e (sq u) = map sq (split_list_aux q e u)));
    [intros q e; reflexivity|intros r IH|intros b r Hb IH]; intros q e.
  - rewrite sq_sp, !split_list_aux_sp, IH, split_list_aux_drop.
    rewrite map_sq_cons_hd_sp; [reflexivity|]. apply split_list_aux_hd.
    destruct (drop_sp_shape r) as [-> | (c & d & -> & Hc)]; [exact I|exact Hc].
  - rewrite sq_nsp by exact Hb. simpl.
    destruct q, e; repeat (destruct (byte_eqb _ _)); rewrite ?IH, ?map_sq_cons_hd by exact Hb; reflexivity.
Qed.

Lemma split_list_sq u : split_list (sq u) = map sq (split_list u).
Proof. apply split_list_aux_sq. Qed.

Lemma split_on_cons sep b u : byte_eqb b sep = false -> split_on sep (b :: u) = cons_hd b (split_on sep u).
Proof. intros H. simpl. rewrite H. destruct (split_on sep u); reflexivity. Qed.

Lemma split_on_hd sep x : isSP sep = false -> (match x with c :: _ => isSP c = false | [] => True end) ->
  hd_nsp (split_on sep x).
Proof.
  intros Hs. destruct x as [|c x]; intros H; [exact I|]. simpl.
  destruct (byte_eqb c sep); [exact I|]. destruct (split_on sep x); exact H.
Qed.

Lemma split_on_sp sep x : isSP sep = false -> split_on sep (SP :: x) = cons_hd SP (split_on sep x).
Proof.
  intros Hs. apply split_on_cons. destruct (byte_eqb SP sep) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. subst. discriminate Hs.
Qed.

Lemma split_on_sq sep u : isSP sep = false -> split_on sep (sq u) = map sq (split_on sep u).
Proof.
  intros Hs. revert u; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp, !split_on_sp by exact Hs. rewrite IH.
    assert (Hd : map sq (cons_hd SP (split_on sep r)) = map sq (cons_hd SP (split_on sep (drop_sp r)))).
    { clear IH. induction r as [|c r IHr]; [reflexivity|]. simpl drop_sp. destruct (isSP c) eqn:E; [|reflexivity].
      apply isSP_true in E. subst. rewrite split_on_sp, map_sq_cons_hd_sp2 by exact Hs. exact IHr. }
    rewrite Hd, map_sq_cons_hd_sp; [reflexivity|]. apply split_on_hd; [exact Hs|].
    destruct (drop_sp_shape r) as [-> | (c & d & -> & Hc)]; [exact I|exact Hc].
  - rewrite sq_nsp by exact Hb. simpl. destruct (byte_eqb b sep).
    + rewrite IH. reflexivity.
    + rewrite IH. destruct (split_on sep r) as [|w ws]; cbn [map]; rewrite ?sq_nsp by exact Hb; simpl; rewrite ?Hb; reflexivity.
Qed.

Lemma is_nil_sq u : is_nil (sq u) = is_nil u.
Proof. destruct u as [|b r]; [reflexivity|]. destruct (sq_hd b r) as [t ->]. reflexivity. Qed.

Lemma filter_map_sq l : filter (fun u => negb (is_nil u)) (map sq l) = map sq (filter (fun u => negb (is_nil u)) l).
Proof. induction l as [|u l IH]; [reflexivity|]. simpl. rewrite is_nil_sq. destruct (is_nil u); simpl; rewrite IH; reflexivity. Qed.

Lemma flat_map_sq f l : (forall u, f (sq u) = map sq (f u)) -> flat_map f (map sq l) = map sq (flat_map f l).
Proof. intros H. induction l as [|u l IH]; [reflexivity|]. simpl. rewrite H, IH, map_app. reflexivity. Qed.

Lemma map_trim_sq l : map trim (map sq l) = map sq (map trim l).
Proof. rewrite !map_map. apply map_ext. intros u. symmetry. apply sq_trim. Qed.

Lemma list_elems_sq vals : list_elems (map sq vals) = map sq (list_elems vals).
Proof.
  unfold list_elems. rewrite (flat_map_sq split_list) by exact split_list_sq.
  rewrite map_trim_sq, filter_map_sq. reflexivity.
Qed.

Lemma cl_pieces_sq vals : cl_pieces (map sq vals) = map sq (cl_pieces vals).
Proof.
  unfold cl_pieces. rewrite (flat_map_sq (split_on COMMA)) by (intros u; apply split_on_sq; reflexivity).
  apply map_trim_sq.
Qed.

Lemma cl_elems_sq vals : cl_elems (map sq vals) = map sq (cl_elems vals).
Proof. unfold cl_elems. rewrite cl_pieces_sq. apply filter_map_sq. Qed.

(** ** SP-free strings *)

Lemma In_SP_sq u : In SP u -> In SP (sq u).
Proof.
  revert u; apply (sq_ind (fun u => In SP u -> In SP (sq u))); [intros []|intros r IH|intros b r Hb IH]; intros H.
  - rewrite sq_sp. left. reflexivity.
  - rewrite sq_nsp by exact Hb. destruct H as [H|H]; [subst; discriminate Hb|right; auto].
Qed.

Lemma sq_nosp u : ~ In SP u -> sq u = u.
Proof.
  revert u; apply (sq_ind (fun u => ~ In SP u -> sq u = u)); [reflexivity|intros r IH|intros b r Hb IH]; intros H.
  - exfalso. apply H. left. reflexivity.
  - rewrite sq_nsp by exact Hb. rewrite IH; [reflexivity|]. intros Hi. apply H. right. exact Hi.
Qed.

Lemma sq_eq_nosp s u v : ~ In SP s -> sq u = sq v -> u = s -> v = s.
Proof.
  intros Hs H ->. rewrite (sq_nosp s Hs) in H.
  assert (Hv : ~ In SP v) by (intros Hi; apply Hs; rewrite H; apply In_SP_sq; exact Hi).
  rewrite (sq_nosp v Hv) in H. auto.
Qed.

Lemma bytes_eqb_sq s u v : ~ In SP s -> sq u = sq v -> bytes_eqb s u = bytes_eqb s v.
Proof.
  intros Hs H. destruct (bytes_eqb s u) eqn:E1, (bytes_eqb s v) eqn:E2; auto.
  - apply bytes_eqb_eq in E1. symmetry in E1. rewrite (sq_eq_nosp s u v Hs H E1) in E2.
    rewrite (proj2 (bytes_eqb_eq s s) eq_refl) in E2. discriminate.
  - apply bytes_eqb_eq in E2. symmetry in E2. rewrite (sq_eq_nosp s v u Hs (eq_sym H) E2) in E1.
    rewrite (proj2 (bytes_eqb_eq s s) eq_refl) in E1. discriminate.
Qed.

Definition nsp (b : byte) : bool := negb (isSP b).

Lemma nsp_not_In u : Forall (fun b => nsp b = true) u -> ~ In SP u.
Proof. intros H Hi. apply (proj1 (Forall_forall _ _) H) in Hi. discriminate Hi. Qed.

(** ** Splitting through [sq] *)

Lemma sp_prefix r : exists j, r = repeat SP j ++ drop_sp r.
Proof.
  induction r as [|c r [j IH]]; [exists 0; reflexivity|]. simpl. destruct (isSP c) eqn:E.
  - apply isSP_true in E. subst. exists (S j). simpl. f_equal. exact IH.
  - exists 0. reflexivity.
Qed.

Lemma drop_sp_repeat j x : drop_sp (repeat SP j ++ x) = drop_sp x.
Proof. induction j as [|j IH]; [reflexivity|]. exact IH. Qed.

Lemma sq_split u : forall w1 w2, sq u = w1 ++ w2 ->
  exists u1 u2, u = u1 ++ u2 /\ sq u1 = w1 /\ sq u2 = w2.
Proof.
  revert u; apply (sq_ind (fun u => forall w1 w2, sq u = w1 ++ w2 ->
    exists u1 u2, u = u1 ++ u2 /\ sq u1 = w1 /\ sq u2 = w2)); [|intros r IH|intros b r Hb IH]; intros w1 w2 H.
  - exists [], []. destruct w1; [|discriminate]. destruct w2; [|discriminate]. auto.
  - destruct w1 as [|c w1].
    + exists [], (SP :: r). auto.
    + rewrite sq_sp in H. injection H as <- H.
      destruct (IH _ _ H) as (d1 & d2 & Hd & H1 & H2).
      destruct (sp_prefix r) as [j Hj].
      exists (SP :: repeat SP j ++ d1), d2. split; [|split; [|exact H2]].
      * rewrite Hj at 1. rewrite Hd. rewrite app_assoc. reflexivity.
      * rewrite sq_sp, drop_sp_repeat. f_equal.
        destruct (drop_sp_shape r) as [E | (c & d & E & Hc)]; rewrite E in Hd.
        -- destruct d1; [exact H1|discriminate].
        -- destruct d1 as [|c1 d1']; [exact H1|]. injection Hd as <- _.
           rewrite drop_sp_nsp by exact Hc. exact H1.
  - destruct w1 as [|c w1].
    + exists [], (b :: r). auto.
    + rewrite sq_nsp in H by exact Hb. injection H as <- H.
      destruct (IH _ _ H) as (u1 & u2 & -> & H1 & H2).
      exists (b :: u1), u2. split; [reflexivity|]. rewrite sq_nsp by exact Hb. rewrite H1. auto.
Qed.

Lemma drop_sp_app_ok r u2 : (forall t, u2 <> SP :: t) -> drop_sp (drop_sp r ++ u2) = drop_sp r ++ u2.
Proof.
  intros H. destruct (drop_sp_shape r) as [E | (c & d & E & Hc)]; rewrite E.
  - destruct u2 as [|b t]; [reflexivity|]. simpl. destruct (isSP b) eqn:Eb; [|reflexivity].
    apply isSP_true in Eb. subst. exfalso. exact (H t eq_refl).
  - apply drop_sp_nsp. exact Hc.
Qed.

Lemma sq_app_ok u1 u2 : (forall t, u1 <> t ++ [SP]) \/ (forall t, u2 <> SP :: t) ->
  sq (u1 ++ u2) = sq u1 ++ sq u2.
Proof.
  intros [H|H].
  - destruct (rev u1) as [|c r] eqn:E.
    + apply (f_equal (@rev byte)) in E. rewrite rev_involutive in E. subst. reflexivity.
    + assert (Hu : u1 = rev r ++ [c]) by (rewrite <- (rev_involutive u1), E; reflexivity).
      assert (Hc : isSP c = false).
      { destruct (isSP c) eqn:Ec; [|reflexivity]. apply isSP_true in Ec. subst. exfalso. exact (H _ eq_refl). }
      rewrite Hu, <- app_assoc. simpl. apply sq_app_last. exact Hc.
  - revert u1; apply (sq_ind (fun u1 => sq (u1 ++ u2) = sq u1 ++ sq u2)); [reflexivity|intros r IH|intros b r Hb IH].
    + change ((SP :: r) ++ u2) with (SP :: (r ++ u2)). rewrite !sq_sp, drop_sp_app, drop_sp_app_ok by exact H.
      rewrite IH. reflexivity.
    + change ((b :: r) ++ u2) with (b :: (r ++ u2)). rewrite !sq_nsp by exact Hb. rewrite IH. reflexivity.
Qed.

(** ** Grammars closed under SP runs *)

Definition Cl (r : rule) : Prop := forall u, matches r u <-> matches r (sq u).
Definition NE (r : rule) : Prop := forall u t, matches r u -> u <> t ++ [SP].
Definition NS (r : rule) : Prop := forall t, ~ matches r (SP :: t).

Lemma Cl_spfree r : alpha_ok nsp r = true -> Cl r.
Proof.
  intros Ha u. split; intros H.
  - rewrite sq_nosp; [exact H|]. apply nsp_not_In. exact (alpha_ok_sound _ _ _ Ha H).
  - assert (Hn : ~ In SP u).
    { intros Hi. apply In_SP_sq in Hi. revert Hi. apply nsp_not_In. exact (alpha_ok_sound _ _ _ Ha H). }
    rewrite (sq_nosp u Hn) in H. exact H.
Qed.

Lemma NE_spfree r : alpha_ok nsp r = true -> NE r.
Proof.
  intros Ha u t H ->. apply (nsp_not_In _ (alpha_ok_sound _ _ _ Ha H)). apply in_or_app. right. left. reflexivity.
Qed.

Lemma NS_first r : first_ok nsp r = true -> NS r.
Proof. intros Ha t H. pose proof (first_ok_sound _ _ _ _ Ha H). discriminate. Qed.

Lemma NE_seq a b : NE b -> nullable b = false -> NE (RSeq a b).
Proof.
  intros Hb Hn u t H. inversion H as [| |? ? u1 u2 H1 H2| | | |]; subst. intros E.
  pose proof (not_nullable_nonempty _ _ Hn H2) as Hne.
  destruct (rev u2) as [|c r] eqn:R; [apply (f_equal (@rev byte)) in R; rewrite rev_involutive in R; simpl in R; congruence|].
  assert (Hu2 : u2 = rev r ++ [c]) by (rewrite <- (rev_involutive u2), R; reflexivity).
  rewrite Hu2, app_assoc in E. apply app_inj_tail in E as [_ ->]. exact (Hb _ _ H2 Hu2).
Qed.

Lemma NE_alt a b : NE a -> NE b -> NE (RAlt a b).
Proof. intros Ha Hb u t H. inversion H; subst; eauto. Qed.

Lemma Cl_alt a b : Cl a -> Cl b -> Cl (RAlt a b).
Proof.
  intros Ha Hb u. split; intros H; inversion H; subst.
  - apply MAltL. apply (proj1 (Ha u)). assumption.
  - apply MAltR. apply (proj1 (Hb u)). assumption.
  - apply MAltL. apply (proj2 (Ha u)). assumption.
  - apply MAltR. apply (proj2 (Hb u)). assumption.
Qed.

Lemma Cl_seq a b : Cl a -> Cl b -> NE a \/ NS b -> Cl (RSeq a b).
Proof.
  intros Ha Hb Hab u. split; intros H.
  - inversion H as [| |? ? u1 u2 H1 H2| | | |]; subst. rewrite sq_app_ok.
    + constructor; [apply (proj1 (Ha u1))|apply (proj1 (Hb u2))]; assumption.
    + destruct Hab as [N|N]; [left; intros t; exact (N _ t H1)|right; intros t E; subst; exact (N t H2)].
  - remember (sq u) as w eqn:Ew. inversion H as [| |? ? w1 w2 H1 H2| | | |]; subst.
    destruct (sq_split u w1 w2 ltac:(congruence)) as (u1 & u2 & -> & <- & <-).
    constructor; [apply (proj2 (Ha u1))|apply (proj2 (Hb u2))]; assumption.
Qed.

Lemma star_back a : Cl a -> forall w, matches (RStar a) w -> forall x, sq x = w -> matches (RStar a) x.
Proof.
  intros Ha w H. remember (RStar a) as s eqn:Es.
  induction H as [| | | | |a0|a0 w1 w2 H1 H2 _ IH2]; intros x Ew; try discriminate Es.
  - apply (proj1 (sq_nil x)) in Ew. subst. constructor.
  - injection Es as ->. destruct (sq_split x w1 w2 Ew) as (u1 & u2 & -> & E1 & E2).
    constructor; [apply (proj2 (Ha u1)); rewrite E1; exact H1|exact (IH2 eq_refl u2 E2)].
Qed.

Lemma Cl_star a : Cl a -> NE a -> Cl (RStar a).
Proof.
  intros Ha Hn u. split; intros H.
  - apply star_ne_of in H. induction H as [|u1 v Hne H1 _ IH].
    + constructor.
    + rewrite sq_app_ok by (left; intros t; exact (Hn _ t H1)).
      constructor; [apply (proj1 (Ha u1)); exact H1|exact IH].
  - exact (star_back a Ha _ H u eq_refl).
Qed.

Lemma Cl_charstar c : charclass c = true -> matchb c [SP] = true -> Cl (RStar c).
Proof.
  intros Hc Hs u. split; intros H.
  - apply charclass_star_of. apply (proj1 (Forall_sq (fun b => matchb c [b] = true) u Hs)).
    exact (star_charclass _ _ Hc H).
  - apply charclass_star_of. apply (proj2 (Forall_sq (fun b => matchb c [b] = true) u Hs)).
    exact (star_charclass _ _ Hc H).
Qed.

(** *** Inside quoted strings
    [*( qdtext / quoted-pair )] is not a concatenation of pieces that end
    or start away from SP ("\" SP is a quoted-pair), so it gets a direct
    characterisation. *)

Definition qsi : rule := RStar (RAlt qdtext quoted_pair).
Definition qp_rule : rule := RAlts [HTAB_r; SP_r; VCHAR; obs_text].

Fixpoint qs_ok (u : bytes) : bool :=
  match u with
  | [] => true
  | b :: r =>
      if byte_eqb b x5c then
        match r with c :: r' => matchb qp_rule [c] && qs_ok r' | [] => false end
      else matchb qdtext [b] && qs_ok r
  end.

Lemma qdtext_not_bs b : matchb qdtext [b] = true -> byte_eqb b x5c = false.
Proof. destruct b; vm_compute; intros H; first [reflexivity|discriminate H]. Qed.

Lemma qdtext_cc : charclass qdtext = true.
Proof. reflexivity. Qed.
Lemma qp_cc : charclass qp_rule = true.
Proof. reflexivity. Qed.

Lemma qsi_qs_ok u : matches qsi u -> qs_ok u = true.
Proof.
  intros H. apply star_ne_of in H. induction H as [|u1 v Hne H1 _ IH]; [reflexivity|].
  inversion H1 as [| | |? ? ? Hq|? ? ? Hp| |]; subst.
  - destruct (charclass_single _ _ qdtext_cc Hq) as [b ->]. apply matchb_spec in Hq.
    change ([b] ++ v) with (b :: v). unfold qs_ok; fold qs_ok. rewrite (qdtext_not_bs b Hq), Hq. exact IH.
  - inversion Hp as [| |? ? w1 w2 Hw1 Hw2| | | |]; subst.
    inversion Hw1 as [|lo hi c Hr| | | | |]; subst.
    assert (Hc : matchb (RChar x5c) [c] = true) by (apply matchb_spec; constructor; exact Hr).
    destruct c; vm_compute in Hc; try discriminate Hc.
    destruct (charclass_single _ _ qp_cc Hw2) as [c ->]. apply matchb_spec in Hw2.
    assert (Hq : matchb qp_rule [c] = true) by exact Hw2.
    change (matchb qp_rule [c] && qs_ok v = true). rewrite Hq. exact IH.
Qed.

Lemma qs_ok_qsi : forall n u, length u <= n -> qs_ok u = true -> matches qsi u.
Proof.
  induction n as [|n IH]; intros u Hl H.
  - destruct u; [constructor|simpl in Hl; lia].
  - destruct u as [|b r]; [constructor|]. simpl in H.
    destruct (byte_eqb b x5c) eqn:E.
    + apply byte_eqb_eq in E. subst. destruct r as [|c r']; [discriminate|].
      apply andb_true_iff in H as [Hc Hr].
      change (x5c :: c :: r') with ([x5c; c] ++ r'). constructor.
      * apply MAltR. change [x5c; c] with ([x5c] ++ [c]). constructor.
        -- constructor. simpl. lia.
        -- apply matchb_spec. exact Hc.
      * apply IH; [simpl in Hl; lia|exact Hr].
    + apply andb_true_iff in H as [Hb Hr].
      change (b :: r) with ([b] ++ r). constructor.
      * apply MAltL. apply matchb_spec. exact Hb.
      * apply IH; [simpl in Hl; lia|exact Hr].
Qed.

Lemma qs_ok_sp x : qs_ok (SP :: x) = qs_ok x.
Proof. reflexivity. Qed.

Lemma qs_ok_drop_sp r : qs_ok (drop_sp r) = qs_ok r.
Proof.
  induction r as [|c r IH]; [reflexivity|]. simpl drop_sp. destruct (isSP c) eqn:E; [|reflexivity].
  apply isSP_true in E. subst. rewrite IH. reflexivity.
Qed.

Lemma qs_ok_sq : forall n u, length u <= n -> qs_ok (sq u) = qs_ok u.
Proof.
  induction n as [|n IH]; intros u Hl.
  - destruct u; [reflexivity|simpl in Hl; lia].
  - destruct u as [|b r]; [reflexivity|]. destruct (isSP b) eqn:Eb.
    + apply isSP_true in Eb. subst. rewrite sq_sp, !qs_ok_sp, IH, qs_ok_drop_sp; [reflexivity|].
      pose proof (drop_sp_len r). simpl in Hl. lia.
    + rewrite sq_nsp by exact Eb. simpl. destruct (byte_eqb b x5c) eqn:E.
      * destruct r as [|c r']; [reflexivity|]. destruct (isSP c) eqn:Ec.
        -- apply isSP_true in Ec. subst. rewrite sq_sp. f_equal.
           rewrite IH, qs_ok_drop_sp; [reflexivity|]. pose proof (drop_sp_len r'). simpl in Hl. lia.
        -- rewrite sq_nsp by exact Ec. f_equal. apply IH. simpl in Hl. lia.
      * f_equal. apply IH. simpl in Hl. lia.
Qed.

Lemma Cl_qsi : Cl qsi.
Proof.
  intros u. split; intros H.
  - apply (qs_ok_qsi (length (sq u))); [lia|]. rewrite (qs_ok_sq (length u)) by lia. apply qsi_qs_ok. exact H.
  - apply (qs_ok_qsi (length u)); [lia|]. rewrite <- (qs_ok_sq (length u)) by lia. apply qsi_qs_ok. exact H.
Qed.

(** *** Transfer-Encoding, Content-Length, Host *)

Lemma nsp_dquote : alpha_ok nsp DQUOTE = true. Proof. reflexivity. Qed.

Lemma Cl_quoted_string : Cl quoted_string.
Proof.
  unfold quoted_string. apply Cl_seq; [apply Cl_spfree; reflexivity| |left; apply NE_spfree; reflexivity].
  apply Cl_seq; [exact Cl_qsi|apply Cl_spfree; reflexivity|right; apply NS_first; reflexivity].
Qed.

Lemma NE_quoted_string : NE quoted_string.
Proof. unfold quoted_string. apply NE_seq; [|reflexivity]. apply NE_seq; [apply NE_spfree; reflexivity|reflexivity]. Qed.

Lemma Cl_token : Cl token. Proof. apply Cl_spfree. vm_compute. reflexivity. Qed.
Lemma NE_token : NE token. Proof. apply NE_spfree. vm_compute. reflexivity. Qed.
Lemma Cl_ows : Cl OWS. Proof. apply Cl_charstar; reflexivity. Qed.

Lemma Cl_transfer_parameter : Cl transfer_parameter.
Proof.
  unfold transfer_parameter. apply Cl_seq; [exact Cl_token| |left; exact NE_token].
  apply Cl_seq; [exact Cl_ows| |right; apply NS_first; reflexivity].
  apply Cl_seq; [apply Cl_spfree; reflexivity| |left; apply NE_spfree; reflexivity].
  apply Cl_seq; [exact Cl_ows| |right; apply NS_first; vm_compute; reflexivity].
  apply Cl_alt; [exact Cl_token|exact Cl_quoted_string].
Qed.

Lemma NE_transfer_parameter : NE transfer_parameter.
Proof.
  unfold transfer_parameter.
  apply NE_seq; [|vm_compute; reflexivity]. apply NE_seq; [|vm_compute; reflexivity].
  apply NE_seq; [|vm_compute; reflexivity]. apply NE_seq; [|vm_compute; reflexivity].
  apply NE_alt; [exact NE_token|exact NE_quoted_string].
Qed.

Lemma Cl_transfer_coding : Cl transfer_coding.
Proof.
  unfold transfer_coding. apply Cl_seq; [exact Cl_token| |left; exact NE_token].
  apply Cl_star.
  - apply Cl_seq; [exact Cl_ows| |right; apply NS_first; reflexivity].
    apply Cl_seq; [apply Cl_spfree; reflexivity| |left; apply NE_spfree; reflexivity].
    apply Cl_seq; [exact Cl_ows|exact Cl_transfer_parameter|right; apply NS_first; vm_compute; reflexivity].
  - apply NE_seq; [|vm_compute; reflexivity]. apply NE_seq; [|vm_compute; reflexivity].
    apply NE_seq; [exact NE_transfer_parameter|vm_compute; reflexivity].
Qed.

Lemma nsp_content_length : alpha_ok nsp content_length = true. Proof. vm_compute. reflexivity. Qed.
Lemma nsp_host_value : alpha_ok nsp host_value = true. Proof. vm_compute. reflexivity. Qed.

Lemma matchb_Cl r u : Cl r -> matchb r (sq u) = matchb r u.
Proof.
  intros H. destruct (matchb r u) eqn:E.
  - apply matchb_spec. apply (proj1 (H u)). apply matchb_spec. exact E.
  - destruct (matchb r (sq u)) eqn:E'; [|reflexivity]. apply matchb_spec in E'.
    apply (proj2 (H u)) in E'. apply matchb_spec in E'. congruence.
Qed.

Lemma coding_name_sq u : coding_name (sq u) = coding_name u.
Proof.
  unfold coding_name. f_equal.
  revert u; apply sq_ind; [reflexivity|intros r IH|intros b r Hb IH].
  - rewrite sq_sp. reflexivity.
  - rewrite sq_nsp by exact Hb. simpl. destruct (is_tchar b); [|reflexivity].
    destruct (span is_tchar (sq r)) as [l1 r1] eqn:E1, (span is_tchar r) as [l2 r2] eqn:E2.
    simpl in IH |- *. rewrite IH. reflexivity.
Qed.

(** *** Field values *)

Definition vbyte_g (vc : rule) (b : byte) : bool := is_sp_htab b || matchb vc [b].

Lemma flr_g_all vc r :
  (forall b, matchb vc [b] = true -> is_sp_htab b = false) ->
  Forall (fun b => vbyte_g vc b = true) r -> matches (field_line_rest_g vc) r.
Proof.
  intros Hvc Hr. unfold field_line_rest_g.
  assert (Hws : forall w, Forall (fun b => is_sp_htab b = true) w -> matches OWS w).
  { intros w Hw. apply charclass_star_of. eapply Forall_impl; [|exact Hw]. intros b Hb.
    unfold is_sp_htab in Hb. apply orb_true_iff in Hb as [Hb|Hb]; apply byte_eqb_eq in Hb; subst; reflexivity. }
  assert (Hvc1 : forall b, vbyte_g vc b = true -> is_sp_htab b = false -> matches vc [b]).
  { intros b H1 H2. unfold vbyte_g in H1. rewrite H2 in H1. apply matchb_spec. exact H1. }
  assert (Hin : forall b, vbyte_g vc b = true -> matchb (RAlts [SP_r; HTAB_r; vc]) [b] = true).
  { intros b H1. apply matchb_spec. unfold vbyte_g in H1. apply orb_true_iff in H1 as [H1|H1].
    - unfold is_sp_htab in H1. apply orb_true_iff in H1 as [H1|H1]; apply byte_eqb_eq in H1; subst.
      + apply MAltL. constructor. simpl. lia.
      + apply MAltR. apply MAltL. constructor. simpl. lia.
    - apply MAltR. apply MAltR. apply matchb_spec. exact H1. }
  assert (Hone : forall b, vbyte_g vc b = true -> is_sp_htab b = false -> matches (field_content_g vc) [b]).
  { intros b H1 H2. change [b] with ([b] ++ []). constructor; [apply Hvc1; assumption|]. apply MAltR. constructor. }
  destruct (ltrim_split r) as (w1 & Hr1 & Hw1).
  destruct (ltrim (r)) as [|b m] eqn:El.
  - rewrite Hr1, app_nil_r. rewrite <- (app_nil_r w1). constructor; [apply Hws; exact Hw1|].
    change (@nil byte) with (@nil byte ++ []). constructor; constructor.
  - assert (Hb : is_sp_htab b = false).
    { clear -El. induction r as [|c r IH]; [discriminate|]. simpl in El. destruct (is_sp_htab c) eqn:E; [auto|].
      injection El as <- _. exact E. }
    rewrite Hr1 in Hr. apply Forall_app in Hr as [_ Hbm]. rewrite Hr1. constructor; [apply Hws; exact Hw1|].
    destruct (rtrim_split (b :: m)) as (w2 & Hr2 & Hw2).
    destruct (rtrim_shape (b :: m)) as [E | (y & e & E & He)].
    + exfalso. rewrite E in Hr2. simpl in Hr2. subst w2. inversion Hw2; congruence.
    + rewrite E in Hr2. rewrite Hr2 in Hbm |- *. constructor; [|apply Hws; exact Hw2].
      apply Forall_app in Hbm as [Hye _]. apply Forall_app in Hye as [Hy He'].
      inversion He' as [|? ? He1 _]; subst.
      destruct y as [|b0 mm].
      * change ([] ++ [e]) with ([e] ++ []). constructor; [apply Hone; assumption|constructor].
      * injection Hr2 as Eb _. subst b0. inversion Hy as [|? ? Hb0 Hmm]; subst.
        destruct mm as [|c mm'].
        -- change ([b] ++ [e]) with ([b] ++ [e] ++ []).
           constructor; [apply Hone; assumption|]. constructor; [apply Hone; assumption|constructor].
        -- replace ((b :: c :: mm') ++ [e]) with (((b :: c :: mm') ++ [e]) ++ []) by apply app_nil_r.
           constructor; [|constructor].
           change ((b :: c :: mm') ++ [e]) with ([b] ++ ((c :: mm') ++ [e])).
           constructor; [apply Hvc1; assumption|].
           apply MAltL. constructor; [|apply Hvc1; assumption].
           apply plus_of; [discriminate|]. eapply Forall_impl; [|exact Hmm]. exact Hin.
Qed.

Lemma flr_vbyte : alpha_ok (vbyte_g field_vchar) field_line_rest = true. Proof. vm_compute. reflexivity. Qed.
Lemma flr_ctl_vbyte : alpha_ok (vbyte_g field_vchar_ctl) field_line_rest_ctl = true. Proof. vm_compute. reflexivity. Qed.
Lemma vchar_not_ws b : matchb field_vchar [b] = true -> is_sp_htab b = false.
Proof. destruct b; vm_compute; intros H; first [reflexivity|discriminate H]. Qed.
Lemma vchar_ctl_not_ws b : matchb field_vchar_ctl [b] = true -> is_sp_htab b = false.
Proof. destruct b; vm_compute; intros H; first [reflexivity|discriminate H]. Qed.

Lemma frule_iff p pos : exists P, P SP = true /\
  forall r, matches (frule p pos) r <-> Forall (fun b => P b = true) r.
Proof.
  unfold frule. destruct (ctl_ok p pos).
  - exists (vbyte_g field_vchar_ctl). split; [reflexivity|]. intros r. split.
    + apply alpha_ok_sound. exact flr_ctl_vbyte.
    + apply flr_g_all. exact vchar_ctl_not_ws.
  - exists (vbyte_g field_vchar). split; [reflexivity|]. intros r. split.
    + apply alpha_ok_sound. exact flr_vbyte.
    + apply flr_g_all. exact vchar_not_ws.
Qed.

Lemma Cl_frule p pos : Cl (frule p pos).
Proof.
  destruct (frule_iff p pos) as (P & HP & Hiff). intros w. rewrite !Hiff. apply Forall_sq. exact HP.
Qed.

Lemma frule_sq p pos u v : sq u = sq v -> matchb (frule p pos) u = matchb (frule p pos) v.
Proof.
  intros H. rewrite <- (matchb_Cl _ u (Cl_frule p pos)), <- (matchb_Cl _ v (Cl_frule p pos)), H. reflexivity.
Qed.

(** ** Fields and requests up to SP runs *)

Definition fsim (f g : field) : Prop := fst f = fst g /\ sq (snd f) = sq (snd g).
Definition fs_sim : list field -> list field -> Prop := Forall2 fsim.

Definition req_sim (r r' : request) : Prop :=
  req_method r = req_method r' /\ req_target r = req_target r' /\ req_version r = req_version r' /\
  fs_sim (req_fields r) (req_fields r') /\ req_body r = req_body r' /\
  fs_sim (req_trailers r) (req_trailers r').

Lemma fs_sim_refl fs : fs_sim fs fs.
Proof. induction fs; constructor; [split; reflexivity|assumption]. Qed.

Lemma fs_sim_sym fs fs' : fs_sim fs fs' -> fs_sim fs' fs.
Proof. induction 1 as [|f g l l' [H1 H2] _ IH]; constructor; [split; auto|exact IH]. Qed.

Lemma fs_sim_trans fs1 fs2 fs3 : fs_sim fs1 fs2 -> fs_sim fs2 fs3 -> fs_sim fs1 fs3.
Proof.
  intros H. revert fs3. induction H as [|f g l l' [H1 H2] _ IH]; intros fs3 H'; inversion H' as [|? h ? l'' [H3 H4] H5]; subst;
    constructor; [split; congruence|exact (IH _ H5)].
Qed.

Lemma req_sim_refl r : req_sim r r.
Proof. repeat split; apply fs_sim_refl. Qed.

Lemma req_sim_sym r r' : req_sim r r' -> req_sim r' r.
Proof. intros (A & B & C & D & E & F). repeat split; auto using fs_sim_sym. Qed.

Lemma req_sim_trans r1 r2 r3 : req_sim r1 r2 -> req_sim r2 r3 -> req_sim r1 r3.
Proof. intros (A & B & C & D & E & F) (A' & B' & C' & D' & E' & F'). repeat split; try congruence; eauto using fs_sim_trans. Qed.

Lemma fs_sim_app a a' b b' : fs_sim a a' -> fs_sim b b' -> fs_sim (a ++ b) (a' ++ b').
Proof. apply Forall2_app. Qed.

Lemma field_values_sim nm fs fs' : fs_sim fs fs' -> map sq (field_values nm fs) = map sq (field_values nm fs').
Proof.
  unfold field_values. induction 1 as [|f g l l' [H1 H2] _ IH]; [reflexivity|]. simpl. rewrite H1.
  destruct (bytes_eqb (lower (fst g)) nm); simpl; [rewrite H2, IH|]; auto.
Qed.

Lemma map_sq_nil l l' : map sq l = map sq l' -> (l = [] <-> l' = []).
Proof. intros H. destruct l, l'; simpl in H; split; congruence. Qed.

Lemma map_sq_Forall r l l' : Cl r -> map sq l = map sq l' -> Forall (matches r) l -> Forall (matches r) l'.
Proof.
  intros Hc. revert l'. induction l as [|u l IH]; intros [|u' l'] H Hf; try discriminate; [constructor|].
  injection H as H1 H2. inversion Hf; subst. constructor; [|exact (IH _ H2 ltac:(assumption))].
  apply (proj2 (Hc u')). rewrite <- H1. apply (proj1 (Hc u)). assumption.
Qed.

Lemma map_sq_forallb r l l' : Cl r -> map sq l = map sq l' -> forallb (matchb r) l = forallb (matchb r) l'.
Proof.
  intros Hc. revert l'. induction l as [|u l IH]; intros [|u' l'] H; try discriminate; [reflexivity|].
  injection H as H1 H2. simpl. rewrite <- (matchb_Cl r u Hc), <- (matchb_Cl r u' Hc), H1, (IH _ H2). reflexivity.
Qed.

Lemma map_sq_coding l l' : map sq l = map sq l' -> map coding_name l = map coding_name l'.
Proof.
  revert l'. induction l as [|u l IH]; intros [|u' l'] H; try discriminate; [reflexivity|].
  injection H as H1 H2. simpl. rewrite <- (coding_name_sq u), <- (coding_name_sq u'), H1, (IH _ H2). reflexivity.
Qed.

Lemma map_sq_nosp l l' : map sq l = map sq l' -> Forall (fun e => ~ In SP e) l -> l' = l.
Proof.
  revert l'. induction l as [|u l IH]; intros [|u' l'] H Hf; try discriminate; [reflexivity|].
  injection H as H1 H2. inversion Hf as [|? ? Hu Hl]; subst. f_equal; [|exact (IH _ H2 Hl)].
  exact (sq_eq_nosp u u u' Hu H1 eq_refl).
Qed.

Lemma map_sq_length l l' : map sq l = map sq l' -> length l = length l'.
Proof. intros H. rewrite <- (length_map sq l), <- (length_map sq l'), H. reflexivity. Qed.

Definition cur_sim (c c' : option (bytes * bytes)) : Prop :=
  match c, c' with
  | None, None => True
  | Some (n, r), Some (n', r') => n = n' /\ sq r = sq r'
  | _, _ => False
  end.

Lemma flush_sim p pos cur cur' o : cur_sim cur cur' -> flush p pos cur = Some o ->
  exists o', flush p pos cur' = Some o' /\ fs_sim o o'.
Proof.
  destruct cur as [[n r]|], cur' as [[n' r']|]; simpl; try tauto.
  - intros [<- H] E. pose proof (sq_fvalue p pos _ _ H) as Hv.
    rewrite <- (frule_sq p pos _ _ Hv). destruct (matchb (frule p pos) (fvalue p pos r)); [|discriminate].
    injection E as <-. eexists. split; [reflexivity|]. constructor; [|constructor].
    split; [reflexivity|]. simpl. rewrite !sq_trim, Hv. reflexivity.
  - intros _ E. injection E as <-. exists []. split; [reflexivity|constructor].
Qed.

Lemma fold_sim r r' b c k : sq r = sq r' ->
  sq (rtrim r ++ repeat SP (S k) ++ ltrim (b :: c)) = sq (rtrim r' ++ [SP] ++ ltrim (b :: c)).
Proof.
  intros H. rewrite sq_repeat. apply sq_app_cong_l. rewrite !sq_rtrim, H. reflexivity.
Qed.
