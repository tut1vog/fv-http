(** * ngx_http_parse_header_line: what a parsed line gives its callers

    [Verif_header.v] proves the C code computes exactly the model [phl]
    ([SpecHeader.parse]).  Here: what the model gives the callers, which
    build a header from it (nginx-1.31.10, src/http/ngx_http_request.c:1518-1541;
    proxy_module.c:1905, 2641 and the fastcgi, scgi, uwsgi modules):
      h->key   = [header_name_start, header_name_end)
      h->value = [header_start, header_end)
      h->hash  = header_hash
      h->lowcase_key = lowcase_header[0 .. key.len)  if key.len == lowcase_index
                     = ngx_strlow(h->key)             otherwise
    and look h->hash / h->lowcase_key up with ngx_hash_find in tables whose
    keys are ngx_hash_key_lc of the configured names.

    - [phl_ok_fresh], [phl_ok_resumed]: on NGX_OK the four pointers are
      ordered inside the line, the name is not empty and ends at a ':'
      (1.31.9+), the value starts after it, and [namefacts] holds of the
      name ([final_name_colon]);
    - [phl_name_crlf_invalid]: a name followed by CR or LF, without a ':',
      gives NGX_HTTP_PARSE_INVALID_HEADER, header_end at the CR or LF;
    - [phl_hdone_fresh], [phl_hdone_resumed]: on NGX_HTTP_PARSE_HEADER_DONE;
    - [namefacts]: [header_hash] is the hash of the lowercased name with
      every byte outside [A-Za-z0-9-] (and [_] unless allowed) left out;
      [lowcase_index] is the number of kept bytes mod 32; [lowcase_header]
      starts with them while fewer than 32; [invalid_header] says whether a
      byte was left out;
    - [phl_lowcase_copy]: what the caller copies when key.len == lowcase_index
      is the lowercased key ([ngx_strlow]);
    - [phl_hash_valid]: for a name of kept bytes only, [header_hash] is
      [ngx_hash_key_lc] of the key;
    - [phl_hash_not_key_lc]: otherwise it is not, in general
      (a witness, also reproduced on the C by scripts/parse_header_hash_cex.sh);
    - [phl_lowcase_bound]: lowcase_header stays 32 bytes and lowcase_index
      in [0, 32). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Verif_header.
Open Scope Z_scope.

(** ** The name, as the parser sees it *)

(** A name byte the parser lowercases into [lowcase_header] and the hash. *)
Definition kept (au : bool) (c : Z) : bool := (negb (lowc c =? 0) || (au && (c =? 95)))%bool.

(** The bytes of the name [s[a .. b)] that are kept, lowercased. *)
Definition keys (au : bool) (s : list Z) (a b : Z) : list Z :=
  lower (filter (kept au) (sublist a b s)).

(** Every byte of the name is kept. *)
Definition valid (au : bool) (s : list Z) (a b : Z) : bool :=
  forallb (kept au) (sublist a b s).

(** What [header_hash], [lowcase_index], [lowcase_header] and
    [invalid_header] say about the name [s[a .. b)]. *)
Definition namefacts (au : bool) (s : list Z) (a b : Z) (m : pm) : Prop :=
  hsh m = hash (keys au s a b) /\
  idx m = Zlength (keys au s a b) mod 32 /\
  (Zlength (keys au s a b) < 32 ->
     sublist 0 (Zlength (keys au s a b)) (lc m) = keys au s a b) /\
  inv m = Some (if valid au s a b then 0 else 1).

(** The state the parser keeps while it is inside a line, with all bytes
    before offset [k] read; [lo]: no pointer of the line is before it. *)
Definition good (au : bool) (s : list Z) (lo k : Z) (m : pm) : Prop :=
  Zlength (lc m) = 32 /\
  match st m with
  | SStart | SIgnore => True
  | SName => exists a, hns m = Some a /\ lo <= a < k /\ namefacts au s a k m
  | SSpBefore => exists a b, hns m = Some a /\ hne m = Some b /\
      lo <= a < b /\ b < k /\ Znth b s = 58 /\ namefacts au s a b m
  | SValue => exists a b c, hns m = Some a /\ hne m = Some b /\ hvs m = Some c /\
      lo <= a < b /\ b < c < k /\ Znth b s = 58 /\ namefacts au s a b m
  | SSpAfter => exists a b c d, hns m = Some a /\ hne m = Some b /\ hvs m = Some c /\
      hve m = Some d /\ lo <= a < b /\ b < c < d /\ d < k /\ Znth b s = 58 /\
      namefacts au s a b m
  | SAlmost => exists a b c d, hns m = Some a /\ hne m = Some b /\ hvs m = Some c /\
      hve m = Some d /\ lo <= a < b /\ b < c <= d /\ d < k /\
      Znth b s = 58 /\ namefacts au s a b m
  | SHAlmost => exists a, hns m = Some a /\ hve m = Some a /\ lo <= a /\ a + 1 = k /\
      Znth a s = 13
  end.

(** A header line that ends with the LF at offset [k]:
    lo <= header_name_start < header_name_end < header_start <= header_end <= k;
    the name ends at the ':' at header_name_end, and the value starts after
    it (RFC 9112 5: field-line = field-name ":" OWS field-value OWS). *)
Definition final (au : bool) (s : list Z) (lo k : Z) (m : pm) : Prop :=
  exists a b c d, hns m = Some a /\ hne m = Some b /\ hvs m = Some c /\ hve m = Some d /\
    lo <= a < b /\ (b < c /\ c <= d <= k) /\
    Znth b s = 58 /\ Znth k s = 10 /\ namefacts au s a b m.

(** The empty line that ends the header, LF at offset [k]:
    header_name_start = header_end = the line's first byte. *)
Definition finalH (s : list Z) (lo k : Z) (m : pm) : Prop :=
  exists a, hns m = Some a /\ hve m = Some a /\ lo <= a <= k /\ Znth k s = 10 /\
    (a = k \/ (a + 1 = k /\ Znth a s = 13)).

(** ** Pure lemmas *)

Lemma lowc_tolower c : lowc c <> 0 -> lowc c = tolower c.
Proof.
  unfold lowc, tolower, is_upper. intro H.
  destruct (Z.leb_spec 65 c), (Z.leb_spec c 90); simpl in *; auto;
  destruct (Z.leb_spec 97 c), (Z.leb_spec c 122), (Z.leb_spec 48 c), (Z.leb_spec c 57),
           (Z.eqb_spec c 45); simpl in *; lia.
Qed.

Lemma keys_nil au s k : keys au s k k = [].
Proof. unfold keys. rewrite sublist_nil. reflexivity. Qed.

Lemma valid_nil au s k : valid au s k k = true.
Proof. unfold valid. rewrite sublist_nil. reflexivity. Qed.

Lemma keys_snoc au s a k :
  0 <= a <= k -> k < Zlength s ->
  keys au s a (k + 1) =
  keys au s a k ++ (if kept au (Znth k s) then [tolower (Znth k s)] else []).
Proof.
  intros. unfold keys, lower. rewrite (sublist_split a k (k + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite filter_app, map_app. simpl.
  destruct (kept au (Znth k s)); reflexivity.
Qed.

Lemma valid_snoc au s a k :
  0 <= a <= k -> k < Zlength s ->
  valid au s a (k + 1) = (valid au s a k && kept au (Znth k s))%bool.
Proof.
  intros. unfold valid. rewrite (sublist_split a k (k + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite forallb_app. simpl.
  rewrite andb_true_r. reflexivity.
Qed.

Lemma keys_one au s k :
  0 <= k < Zlength s ->
  keys au s k (k + 1) = if kept au (Znth k s) then [tolower (Znth k s)] else [].
Proof. intros. rewrite keys_snoc, keys_nil by lia. reflexivity. Qed.

Lemma valid_one au s k :
  0 <= k < Zlength s -> valid au s k (k + 1) = kept au (Znth k s).
Proof. intros. rewrite valid_snoc, valid_nil by lia. reflexivity. Qed.

(** The kept byte, as the C stores it. *)
Definition lowk (au : bool) (c : Z) : Z := if lowc c =? 0 then c else lowc c.

Lemma lowk_tolower au c : kept au c = true -> lowk au c = tolower c.
Proof.
  unfold kept, lowk. intro H. destruct (Z.eqb_spec (lowc c) 0) as [E|E].
  - simpl in H. apply andb_prop in H as [_ H]. apply Z.eqb_eq in H. subst. reflexivity.
  - apply lowc_tolower; auto.
Qed.

(** ** One byte of a name *)

Lemma nf_push au s a k m x :
  namefacts au s a k m -> 0 <= a <= k -> k < Zlength s -> Zlength (lc m) = 32 ->
  kept au (Znth k s) = true -> x = tolower (Znth k s) ->
  namefacts au s a (k + 1) (push x m) /\ Zlength (lc (push x m)) = 32.
Proof.
  intros (Hh & Hi & Hp & Hv) Ha Hk Hl Hc ->.
  assert (Hr : 0 <= idx m < 32) by (rewrite Hi; apply Z.mod_pos_bound; lia).
  unfold namefacts, push; simpl.
  rewrite keys_snoc, valid_snoc, Hc by lia. simpl. rewrite andb_true_r.
  set (K := keys au s a k) in *.
  split; [|rewrite Zlength_upd; lia].
  split; [rewrite hash_snoc, Hh; reflexivity|].
  split; [rewrite Hi, Zlength_app, Zlength_cons, Zlength_nil, Zplus_mod_idemp_l; f_equal|].
  split; [|exact Hv].
  rewrite Zlength_app, Zlength_cons, Zlength_nil. intro Hlt.
  assert (HK : 0 <= Zlength K) by apply Zlength_nonneg.
  rewrite Zmod_small in Hi by lia. rewrite Hi. rewrite upd_upd_Znth by lia.
  assert (E : sublist 0 (Zlength K + 1) (upd_Znth (Zlength K) (lc m) (tolower (Znth k s))) =
              sublist 0 (Zlength K) (lc m) ++ [tolower (Znth k s)]) by list_solve.
  change (Z.succ 0) with 1. rewrite E, Hp by lia. reflexivity.
Qed.

Lemma nf_skip au s a k m :
  namefacts au s a k m -> 0 <= a <= k -> k < Zlength s ->
  kept au (Znth k s) = false ->
  namefacts au s a (k + 1) (set_inv 1 m).
Proof.
  intros (Hh & Hi & Hp & Hv) Ha Hk Hc.
  unfold namefacts, set_inv; simpl.
  rewrite keys_snoc, valid_snoc, Hc by lia. rewrite app_nil_r, andb_false_r.
  auto.
Qed.

Lemma nf_first au s k m x :
  0 <= k < Zlength s -> Zlength (lc m) = 32 -> inv m = Some 0 ->
  kept au (Znth k s) = true -> x = tolower (Znth k s) ->
  namefacts au s k (k + 1) (first x m) /\ Zlength (lc (first x m)) = 32.
Proof.
  intros Hk Hl Hinv Hc ->. unfold namefacts, first; simpl.
  rewrite keys_one, valid_one, Hc by lia.
  split; [|rewrite Zlength_upd; lia].
  split; [reflexivity|]. split; [reflexivity|]. split; [|exact Hinv].
  intros _. rewrite upd_upd_Znth by lia.
  rewrite sublist_len_1 by (rewrite upd_Znth_Zlength; lia).
  rewrite upd_Znth_same by lia. reflexivity.
Qed.

Lemma nf_reset au s k m :
  0 <= k < Zlength s -> kept au (Znth k s) = false ->
  namefacts au s k (k + 1) (reset m).
Proof.
  intros Hk Hc. unfold namefacts, reset; simpl.
  rewrite keys_one, valid_one, Hc by lia. simpl.
  split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
  intros _. apply sublist_nil.
Qed.

(** Name facts do not depend on the fields the value states write. *)
Lemma nf_fields au s a b m q k :
  namefacts au s a b m ->
  namefacts au s a b (set_st q m) /\ namefacts au s a b (set_hne k m) /\
  namefacts au s a b (set_hvs k m) /\ namefacts au s a b (set_hve k m).
Proof. intros H. unfold namefacts, set_st, set_hne, set_hvs, set_hve in *; simpl. tauto. Qed.

(** ** One step *)

Ltac bdestr :=
  repeat match goal with
  | |- context [if ?b then _ else _] =>
      let E := fresh "E" in destruct b eqn:E
  end.

Ltac zfacts :=
  repeat match goal with
  | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E
  | E : (_ =? _) = false |- _ => apply Z.eqb_neq in E
  | E : negb _ = true |- _ => apply negb_true_iff in E
  | E : negb _ = false |- _ => apply negb_false_iff in E
  | E : (_ || _)%bool = true |- _ => apply orb_true_iff in E
  | E : (_ || _)%bool = false |- _ => apply orb_false_iff in E as [? ?]
  | E : (_ && _)%bool = true |- _ => apply andb_prop in E as [? ?]
  end.

Lemma kept_true au c : negb (lowc c =? 0) = true -> kept au c = true.
Proof. unfold kept. intros ->. reflexivity. Qed.

Lemma kept_us c au : lowc c = 0 -> c = 95 -> kept au c = au.
Proof. unfold kept. intros -> ->. simpl. destruct au; reflexivity. Qed.

Lemma kept_false au c : lowc c = 0 -> c <> 95 -> kept au c = false.
Proof.
  unfold kept. intros -> H. simpl. apply Z.eqb_neq in H. rewrite H, andb_false_r. reflexivity.
Qed.

Lemma lowc_95 : lowc 95 = 0.  Proof. reflexivity. Qed.

Definition outcome (au : bool) (s : list Z) (lo k : Z) (r : res) : Prop :=
  match r with
  | RCont m' => good au s lo (k + 1) m'
  | RDone m' => final au s lo k m'
  | RHDone m' => finalH s lo k m'
  | RInval _ => True
  end.

Lemma kept_true' au c : lowc c <> 0 -> kept au c = true.
Proof. intro H. apply kept_true. apply negb_true_iff, Z.eqb_neq. exact H. Qed.

Ltac R := cbv [good outcome final finalH st hsh idx lc inv hns hne hvs hve
               first push reset set_st set_inv set_hns set_hne set_hvs set_hve].
Ltac Rin H := cbv [good outcome final finalH st hsh idx lc inv hns hne hvs hve
               first push reset set_st set_inv set_hns set_hne set_hvs set_hve] in H.

(** Case on the outermost [if] of the goal. *)
Ltac dif := match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.

Lemma step_good au up s lo k m :
  good au s lo k m -> 0 <= lo <= k -> k < Zlength s ->
  outcome au s lo k (step au up s k (Znth k s) m).
Proof.
  intros [Hl G] Hlo Hk.
  destruct m as [q hh ii ll iv a1 a2 a3 a4]; Rin Hl; Rin G.
  destruct q; unfold step; R.
  - (* sw_start *)
    destruct (Z.eqb_spec (Znth k s) 13) as [E13|N13]; R.
    { split; [exact Hl|]. exists k. repeat split; auto; lia. }
    destruct (Z.eqb_spec (Znth k s) 10) as [E10|N10]; R.
    { exists k. repeat split; auto; lia. }
    destruct (Z.eqb_spec (lowc (Znth k s)) 0) as [L0|L0]; simpl negb; R.
    2: { pose proof (nf_first au s k (set_st SName (set_inv 0 (set_hns k (PM SStart hh ii ll iv a1 a2 a3 a4))))
                       (lowc (Znth k s)) ltac:(lia) Hl eq_refl (kept_true' au _ L0) (lowc_tolower _ L0)) as [N L].
         split; [exact L|]. exists k. split; [reflexivity|]. split; [lia|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 95) as [E95|N95]; R.
    { destruct au; R.
      - pose proof (nf_first true s k (set_st SName (set_inv 0 (set_hns k (PM SStart hh ii ll iv a1 a2 a3 a4))))
                       (Znth k s) ltac:(lia) Hl eq_refl ltac:(rewrite kept_us; auto) ltac:(rewrite E95; reflexivity)) as [N L].
        split; [exact L|]. exists k. split; [reflexivity|]. split; [lia|exact N].
      - split; [exact Hl|]. exists k. split; [reflexivity|]. split; [lia|].
        exact (nf_reset false s k (set_st SName (set_inv 0 (set_hns k (PM SStart hh ii ll iv a1 a2 a3 a4)))) ltac:(lia) ltac:(rewrite kept_us; auto)). }
    dif; R; [exact I|].
    split; [exact Hl|]. exists k. split; [reflexivity|]. split; [lia|].
    exact (nf_reset au s k (set_st SName (set_inv 0 (set_hns k (PM SStart hh ii ll iv a1 a2 a3 a4)))) ltac:(lia) ltac:(apply kept_false; auto)).
  - (* sw_name *)
    destruct G as (a & Ea & Ha & N).
    destruct (Z.eqb_spec (lowc (Znth k s)) 0) as [L0|L0]; simpl negb; R.
    2: { pose proof (nf_push au s a k (PM SName hh ii ll iv a1 a2 a3 a4) (lowc (Znth k s)) N
                       ltac:(lia) ltac:(lia) Hl (kept_true' au _ L0) (lowc_tolower _ L0)) as [N' L'].
         split; [exact L'|]. exists a. split; [exact Ea|]. split; [lia|exact N']. }
    destruct (Z.eqb_spec (Znth k s) 95) as [E95|N95]; R.
    { destruct au; R.
      - pose proof (nf_push true s a k (PM SName hh ii ll iv a1 a2 a3 a4) (Znth k s) N
                       ltac:(lia) ltac:(lia) Hl ltac:(rewrite kept_us; auto) ltac:(rewrite E95; reflexivity)) as [N' L'].
        split; [exact L'|]. exists a. split; [exact Ea|]. split; [lia|exact N'].
      - split; [exact Hl|]. exists a. split; [exact Ea|]. split; [lia|].
        exact (nf_skip false s a k (PM SName hh ii ll iv a1 a2 a3 a4) N ltac:(lia) ltac:(lia) ltac:(rewrite kept_us; auto)). }
    destruct (Z.eqb_spec (Znth k s) 58) as [E58|N58]; R.
    { split; [exact Hl|]. exists a, k. split; [exact Ea|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. split; [exact E58|exact N]. }
    dif; R.
    { split; [exact Hl|exact I]. }
    dif; R; [exact I|].
    split; [exact Hl|]. exists a. split; [exact Ea|]. split; [lia|].
    exact (nf_skip au s a k (PM SName hh ii ll iv a1 a2 a3 a4) N ltac:(lia) ltac:(lia) ltac:(apply kept_false; auto)).
  - (* sw_space_before_value *)
    destruct G as (a & b & Ea & Eb & Hab & Hb & Hc & N).
    destruct (Z.eqb_spec (Znth k s) 32) as [E32|N32]; R.
    { split; [exact Hl|]. exists a, b. split; [exact Ea|]. split; [exact Eb|].
      split; [lia|]. split; [lia|]. split; [exact Hc|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 13) as [E13|N13]; R.
    { split; [exact Hl|]. exists a, b, k, k. split; [exact Ea|]. split; [exact Eb|].
      do 2 (split; [reflexivity|]). split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact Hc|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 10) as [E10|N10]; R.
    { exists a, b, k, k. split; [exact Ea|]. split; [exact Eb|].
      do 2 (split; [reflexivity|]). split; [lia|]. split; [lia|].
      split; [exact Hc|]. split; [exact E10|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 0) as [E0|N0]; R; [exact I|].
    split; [exact Hl|]. exists a, b, k. split; [exact Ea|]. split; [exact Eb|].
    split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact Hc|exact N].
  - (* sw_value *)
    destruct G as (a & b & c' & Ea & Eb & Ec & Hab & Hbc & Hc & N).
    destruct (Z.eqb_spec (Znth k s) 32) as [E32|N32]; R.
    { split; [exact Hl|]. exists a, b, c', k. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact Hc|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 13) as [E13|N13]; R.
    { split; [exact Hl|]. exists a, b, c', k. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact Hc|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 10) as [E10|N10]; R.
    { exists a, b, c', k. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [exact Hc|]. split; [exact E10|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 0) as [E0|N0]; R; [exact I|].
    split; [exact Hl|]. exists a, b, c'. split; [exact Ea|]. split; [exact Eb|].
    split; [exact Ec|]. split; [lia|]. split; [lia|]. split; [exact Hc|exact N].
  - (* sw_space_after_value *)
    destruct G as (a & b & c' & d & Ea & Eb & Ec & Ed & Hab & Hbc & Hd & Hc & N).
    destruct (Z.eqb_spec (Znth k s) 32) as [E32|N32]; R.
    { split; [exact Hl|]. exists a, b, c', d. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [exact Ed|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact Hc|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 13) as [E13|N13]; R.
    { split; [exact Hl|]. exists a, b, c', d. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [exact Ed|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact Hc|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 10) as [E10|N10]; R.
    { exists a, b, c', d. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [exact Ed|]. split; [lia|]. split; [lia|].
      split; [exact Hc|]. split; [exact E10|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 0) as [E0|N0]; R; [exact I|].
    split; [exact Hl|]. exists a, b, c'. split; [exact Ea|]. split; [exact Eb|].
    split; [exact Ec|]. split; [lia|]. split; [lia|]. split; [exact Hc|exact N].
  - (* sw_ignore_line *)
    dif; R; split; auto.
  - (* sw_almost_done *)
    destruct G as (a & b & c' & d & Ea & Eb & Ec & Ed & Hab & Hbc & Hd & Hor & N).
    destruct (Z.eqb_spec (Znth k s) 10) as [E10|N10]; R.
    { exists a, b, c', d. split; [exact Ea|]. split; [exact Eb|].
      split; [exact Ec|]. split; [exact Ed|]. split; [lia|]. split; [lia|].
      split; [exact Hor|]. split; [exact E10|exact N]. }
    destruct (Z.eqb_spec (Znth k s) 13) as [E13|N13]; R; [|exact I].
    split; [exact Hl|]. exists a, b, c', d. split; [exact Ea|]. split; [exact Eb|].
    split; [exact Ec|]. split; [exact Ed|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [exact Hor|exact N].
  - (* sw_header_almost_done *)
    destruct G as (a & Ea & Eh & Ha & Hk1 & Hcr).
    destruct (Z.eqb_spec (Znth k s) 10) as [E10|N10]; R; [|exact I].
    exists a. split; [exact Ea|]. split; [exact Eh|]. split; [lia|]. split; [exact E10|].
    right. split; [lia|exact Hcr].
Qed.

(** ** A whole call *)

Lemma nth_skipn' {A} n (l : list A) d : nth 0 (skipn n l) d = nth n l d.
Proof. revert l. induction n; intros [|x l]; simpl; auto. Qed.

Lemma skipn_cons_Znth (s : list Z) k c l :
  0 <= k -> skipn (Z.to_nat k) s = c :: l ->
  k < Zlength s /\ Znth k s = c /\ skipn (Z.to_nat (k + 1)) s = l.
Proof.
  intros Hk H.
  assert (Hlt : k < Zlength s).
  { destruct (Z_lt_le_dec k (Zlength s)) as [|Hge]; auto.
    rewrite skipn_all2 in H by (rewrite Zlength_correct in Hge; lia). discriminate. }
  split; auto. split.
  - unfold Znth. destruct (Z_lt_dec k 0); [lia|].
    rewrite <- nth_skipn', H. reflexivity.
  - replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    clear Hlt. revert s H. generalize (Z.to_nat k). intros n s.
    revert s. induction n; intros [|x s] E; simpl in *; try discriminate.
    + injection E as -> ->. reflexivity.
    + apply IHn. exact E.
Qed.

(** What [run] ends with, from a [good] state. *)
Definition result (au : bool) (s : list Z) (lo : Z) (o : out) : Prop :=
  match o with
  | OAgain m => good au s lo (Zlength s) m
  | ODone k m => 0 <= k < Zlength s /\ final au s lo k m
  | OHDone k m => 0 <= k < Zlength s /\ finalH s lo k m
  | OInval _ => True
  end.

Lemma run_good au up s lo :
  forall l k m, 0 <= k <= Zlength s -> 0 <= lo <= k -> skipn (Z.to_nat k) s = l ->
  good au s lo k m -> result au s lo (run au up s k l m).
Proof.
  induction l as [|c l IH]; intros k m Hk Hlo Hs G; simpl.
  - destruct (Z_lt_le_dec k (Zlength s)) as [Hlt|Hge].
    + exfalso. assert (length (skipn (Z.to_nat k) s) > 0)%nat.
      { rewrite length_skipn. rewrite Zlength_correct in Hlt. lia. }
      rewrite Hs in H. simpl in H. lia.
    + replace k with (Zlength s) in G by lia. exact G.
  - destruct (skipn_cons_Znth s k c l ltac:(lia) Hs) as (Hlt & Hc & Hs').
    pose proof (step_good au up s lo k m G ltac:(lia) ltac:(lia)) as O. rewrite Hc in O.
    destruct (step au up s k c m) as [m'|m'|m'|m']; simpl in *.
    + apply IH; auto; lia.
    + split; [lia | exact O].
    + split; [lia | exact O].
    + exact I.
Qed.

(** ** The call as the contract states it

    [phl] starts from [init], which leaves [invalid_header] and the pointers
    the call does not read as [None] ("still the value before the call").
    [fill m0 m]: the fields of [m], with the [None] ones taken from [m0], the
    state the previous calls left; [req_rep] maps them the same way. *)

Definition eff (o o0 : option Z) : option Z :=
  match o with Some _ => o | None => o0 end.

Definition fill (m0 m : pm) : pm :=
  PM (st m) (hsh m) (idx m) (lc m) (eff (inv m) (inv m0)) (eff (hns m) (hns m0))
     (eff (hne m) (hne m0)) (eff (hvs m) (hvs m0)) (eff (hve m) (hve m0)).

Definition res_map (f : pm -> pm) (r : res) : res :=
  match r with
  | RCont m => RCont (f m) | RDone m => RDone (f m) | RHDone m => RHDone (f m)
  | RInval m => RInval (f m)
  end.

Definition out_map (f : pm -> pm) (o : out) : out :=
  match o with
  | OAgain m => OAgain (f m) | ODone k m => ODone k (f m) | OHDone k m => OHDone k (f m)
  | OInval m => OInval (f m)
  end.

Lemma step_fill au up s k c m0 m :
  (st m = SName -> exists h, hns m = Some h) ->
  step au up s k c (fill m0 m) = res_map (fill m0) (step au up s k c m).
Proof.
  intro Hn. destruct m as [q hh ii ll iv a1 a2 a3 a4].
  destruct q; unfold step, fill; simpl; try (bdestr; reflexivity).
  destruct (Hn eq_refl) as [h Eh]. simpl in Eh. subst a1.
  unfold http_line; simpl. bdestr; reflexivity.
Qed.

Lemma run_fill au up s m0 :
  forall l k m, 0 <= k -> ok k m ->
  run au up s k l (fill m0 m) = out_map (fill m0) (run au up s k l m).
Proof.
  induction l as [|c l IH]; intros k m Hk Hok; simpl; [reflexivity|].
  rewrite step_fill.
  2: { intro E. destruct Hok as [_ Hn]. destruct (Hn E) as (_ & h & Eh & _). eauto. }
  destruct (step au up s k c m) eqn:Es; simpl; auto.
  apply IH; [lia|]. eapply step_ok; eauto.
Qed.

Lemma fill_init m0 st0 h0 i0 L hs0 :
  st m0 = st0 -> hsh m0 = h0 -> idx m0 = i0 -> lc m0 = L ->
  (st0 = SName -> hns m0 = Some hs0) ->
  fill m0 (init st0 h0 i0 L hs0) = m0.
Proof.
  destruct m0 as [q hh ii ll iv a1 a2 a3 a4]; simpl. intros -> -> -> -> Hn.
  unfold fill, init; simpl. destruct st0; simpl; try reflexivity.
  rewrite Hn by reflexivity. reflexivity.
Qed.

Lemma fill_none st0 h0 i0 L m :
  fill (PM st0 h0 i0 L None None None None None) m = m.
Proof.
  destruct m as [q hh ii ll iv a1 a2 a3 a4]. unfold fill; simpl.
  destruct iv, a1, a2, a3, a4; reflexivity.
Qed.

Lemma Zlength_bytes s : Zlength (bytes s) = Zlength s.
Proof. unfold bytes. apply Zlength_map. Qed.

(** The run from the saved state [m0] is the contract's run, filled. *)
Lemma phl_fill s pos au fx st0 h0 i0 lc0 hs0 m0 :
  0 <= pos <= Zlength s -> Zlength lc0 = 32 ->
  (st0 = SName -> 0 <= i0 < 32 /\ 0 <= hs0 <= pos) ->
  st m0 = st0 -> hsh m0 = h0 -> idx m0 = i0 -> lc m0 = bytes lc0 ->
  (st0 = SName -> hns m0 = Some hs0) ->
  parse (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos m0 =
  out_map (fill m0) (phl s pos au fx st0 h0 i0 lc0 hs0).
Proof.
  intros Hp Hl Hn E1 E2 E3 E4 E5. unfold phl, parse.
  rewrite <- (fill_init m0 st0 h0 i0 (bytes lc0) hs0) at 1 by auto.
  apply run_fill; [lia|]. apply init_ok; [rewrite Zlength_bytes; auto | auto].
Qed.

(** *** NGX_OK and NGX_HTTP_PARSE_HEADER_DONE *)

(** Resumed: [m0] is the state the previous calls left in [*r] (its
    pointers into the same buffer [s]); if it is [good] (as it is after a
    call that returned NGX_AGAIN on a prefix of [s], [run_good]), the line
    returned with NGX_OK is [final], with [*r]'s pointers [fill m0 m]. *)
Theorem phl_ok_resumed s pos au fx st0 h0 i0 lc0 hs0 m0 lo k m :
  0 <= pos <= Zlength s -> Zlength lc0 = 32 ->
  (st0 = SName -> 0 <= i0 < 32 /\ 0 <= hs0 <= pos) ->
  st m0 = st0 -> hsh m0 = h0 -> idx m0 = i0 -> lc m0 = bytes lc0 ->
  (st0 = SName -> hns m0 = Some hs0) ->
  0 <= lo <= pos -> good (negb (au =? 0)) (bytes s) lo pos m0 ->
  phl s pos au fx st0 h0 i0 lc0 hs0 = ODone k m ->
  0 <= k < Zlength s /\ final (negb (au =? 0)) (bytes s) lo k (fill m0 m).
Proof.
  intros Hp Hl Hn E1 E2 E3 E4 E5 Hlo G Hphl.
  pose proof (run_good (negb (au =? 0)) (is_up (f_up fx)) (bytes s) lo
                (skipn (Z.to_nat pos) (bytes s)) pos m0) as R.
  rewrite Zlength_bytes in R. specialize (R ltac:(lia) ltac:(lia) eq_refl G).
  fold (parse (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos m0) in R.
  rewrite (phl_fill s pos au fx st0 h0 i0 lc0 hs0 m0) in R by auto.
  rewrite Hphl in R. simpl in R. rewrite Zlength_bytes in R. exact R.
Qed.

Theorem phl_hdone_resumed s pos au fx st0 h0 i0 lc0 hs0 m0 lo k m :
  0 <= pos <= Zlength s -> Zlength lc0 = 32 ->
  (st0 = SName -> 0 <= i0 < 32 /\ 0 <= hs0 <= pos) ->
  st m0 = st0 -> hsh m0 = h0 -> idx m0 = i0 -> lc m0 = bytes lc0 ->
  (st0 = SName -> hns m0 = Some hs0) ->
  0 <= lo <= pos -> good (negb (au =? 0)) (bytes s) lo pos m0 ->
  phl s pos au fx st0 h0 i0 lc0 hs0 = OHDone k m ->
  0 <= k < Zlength s /\ finalH (bytes s) lo k (fill m0 m).
Proof.
  intros Hp Hl Hn E1 E2 E3 E4 E5 Hlo G Hphl.
  pose proof (run_good (negb (au =? 0)) (is_up (f_up fx)) (bytes s) lo
                (skipn (Z.to_nat pos) (bytes s)) pos m0) as R.
  rewrite Zlength_bytes in R. specialize (R ltac:(lia) ltac:(lia) eq_refl G).
  fold (parse (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos m0) in R.
  rewrite (phl_fill s pos au fx st0 h0 i0 lc0 hs0 m0) in R by auto.
  rewrite Hphl in R. simpl in R. rewrite Zlength_bytes in R. exact R.
Qed.

(** After NGX_AGAIN the saved state is [good] for the next call on the
    same buffer, grown or not ([good] reads only bytes before the end). *)
Theorem phl_again_resumed s pos au fx st0 h0 i0 lc0 hs0 m0 lo m :
  0 <= pos <= Zlength s -> Zlength lc0 = 32 ->
  (st0 = SName -> 0 <= i0 < 32 /\ 0 <= hs0 <= pos) ->
  st m0 = st0 -> hsh m0 = h0 -> idx m0 = i0 -> lc m0 = bytes lc0 ->
  (st0 = SName -> hns m0 = Some hs0) ->
  0 <= lo <= pos -> good (negb (au =? 0)) (bytes s) lo pos m0 ->
  phl s pos au fx st0 h0 i0 lc0 hs0 = OAgain m ->
  good (negb (au =? 0)) (bytes s) lo (Zlength s) (fill m0 m).
Proof.
  intros Hp Hl Hn E1 E2 E3 E4 E5 Hlo G Hphl.
  pose proof (run_good (negb (au =? 0)) (is_up (f_up fx)) (bytes s) lo
                (skipn (Z.to_nat pos) (bytes s)) pos m0) as R.
  rewrite Zlength_bytes in R. specialize (R ltac:(lia) ltac:(lia) eq_refl G).
  fold (parse (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos m0) in R.
  rewrite (phl_fill s pos au fx st0 h0 i0 lc0 hs0 m0) in R by auto.
  rewrite Hphl in R. simpl in R. rewrite Zlength_bytes in R. exact R.
Qed.

(** A fresh line ([r->state] = sw_start): every pointer is set by this
    call, at or after [b->pos]. *)
Theorem phl_ok_fresh s pos au fx h0 i0 lc0 hs0 k m :
  0 <= pos <= Zlength s -> Zlength lc0 = 32 ->
  phl s pos au fx SStart h0 i0 lc0 hs0 = ODone k m ->
  pos <= k < Zlength s /\ final (negb (au =? 0)) (bytes s) pos k m.
Proof.
  intros Hp Hl Hphl.
  destruct (phl_ok_resumed s pos au fx SStart h0 i0 lc0 hs0
              (PM SStart h0 i0 (bytes lc0) None None None None None) pos k m)
    as [Hk F]; try (intro; discriminate); try reflexivity; try lia; auto.
  { split; [cbv [lc]; rewrite Zlength_bytes; auto | exact I]. }
  rewrite fill_none in F. split; auto.
  destruct F as (a & b & c & d & _ & _ & _ & _ & H1 & H2 & _). lia.
Qed.

Theorem phl_hdone_fresh s pos au fx h0 i0 lc0 hs0 k m :
  0 <= pos <= Zlength s -> Zlength lc0 = 32 ->
  phl s pos au fx SStart h0 i0 lc0 hs0 = OHDone k m ->
  pos <= k < Zlength s /\ finalH (bytes s) pos k m.
Proof.
  intros Hp Hl Hphl.
  destruct (phl_hdone_resumed s pos au fx SStart h0 i0 lc0 hs0
              (PM SStart h0 i0 (bytes lc0) None None None None None) pos k m)
    as [Hk F]; try (intro; discriminate); try reflexivity; try lia; auto.
  { split; [cbv [lc]; rewrite Zlength_bytes; auto | exact I]. }
  rewrite fill_none in F. split; auto.
  destruct F as (a & _ & _ & H1 & _). lia.
Qed.

(** *** The name ends at a ':' (1.31.9+)

    On NGX_OK [header_name_end] is the ':' and [header_start] is after it:
    a line whose name is not followed by ':' never returns NGX_OK. *)
Theorem final_name_colon au s lo k m b :
  final au s lo k m -> hne m = Some b ->
  Znth b s = 58 /\ exists c, hvs m = Some c /\ b < c.
Proof.
  intros (a' & b' & c & d & _ & Eb & Ec & _ & _ & Hbc & H58 & _) E.
  rewrite Eb in E. injection E as <-. split; [exact H58|]. exists c. split; [exact Ec|lia].
Qed.

(** A byte the name state reads and stays in [sw_name]: above 0x20, not
    DEL, not ':', and not the '/' of the IIS check when [r->upstream] is set. *)
Definition namec (up : bool) (c : Z) : bool :=
  ((32 <? c) && negb (c =? 127) && negb (c =? 58) && (negb up || negb (c =? 47)))%bool.

Lemma namec_spec up c :
  namec up c = true -> 32 < c /\ c <> 127 /\ c <> 58 /\ (up = true -> c <> 47).
Proof.
  unfold namec. intro H.
  apply andb_prop in H as [H H47]. apply andb_prop in H as [H H58].
  apply andb_prop in H as [H H127].
  apply Z.ltb_lt in H. apply negb_true_iff, Z.eqb_neq in H127.
  apply negb_true_iff, Z.eqb_neq in H58.
  split; [exact H|]. split; [exact H127|]. split; [exact H58|].
  intros ->. simpl in H47. apply negb_true_iff, Z.eqb_neq in H47. exact H47.
Qed.

Lemma step_name_stay au up s k c m :
  st m = SName -> namec up c = true ->
  exists m', step au up s k c m = RCont m' /\ st m' = SName.
Proof.
  intros Hs Hc. apply namec_spec in Hc as (H32 & H127 & H58 & H47).
  destruct m as [q hh ii ll iv a1 a2 a3 a4]; simpl in Hs; subst q.
  unfold step.
  destruct (lowc c =? 0) eqn:L; simpl negb; cbv iota; [|eexists; split; reflexivity].
  destruct (c =? 95); [destruct au; eexists; split; reflexivity|].
  destruct (Z.eqb_spec c 58); [lia|].
  destruct ((c =? 47) && up && http_line s k _)%bool eqn:E.
  { apply andb_prop in E as [E _]. apply andb_prop in E as [E1 E2].
    apply Z.eqb_eq in E1. specialize (H47 E2). lia. }
  destruct (Z.leb_spec c 32); [lia|]. destruct (Z.eqb_spec c 127); [lia|].
  simpl. eexists; split; reflexivity.
Qed.

Lemma step_start_name au up s k c m :
  st m = SStart -> namec up c = true ->
  exists m', step au up s k c m = RCont m' /\ st m' = SName.
Proof.
  intros Hs Hc. apply namec_spec in Hc as (H32 & H127 & H58 & _).
  destruct m as [q hh ii ll iv a1 a2 a3 a4]; simpl in Hs; subst q.
  unfold step.
  destruct (Z.eqb_spec c 13); [lia|]. destruct (Z.eqb_spec c 10); [lia|].
  destruct (lowc c =? 0) eqn:L; simpl negb; cbv iota; [|eexists; split; reflexivity].
  destruct (c =? 95); [destruct au; eexists; split; reflexivity|].
  destruct (Z.leb_spec c 32); [lia|]. destruct (Z.eqb_spec c 127); [lia|].
  destruct (Z.eqb_spec c 58); [lia|].
  simpl. eexists; split; reflexivity.
Qed.

(** In [sw_name], CR or LF is invalid: no colon-less line ends there. *)
Lemma step_name_crlf au up s k c m :
  st m = SName -> c = 13 \/ c = 10 -> step au up s k c m = RInval (set_hve k m).
Proof.
  intros Hs Hc. destruct m as [q hh ii ll iv a1 a2 a3 a4]; simpl in Hs; subst q.
  destruct Hc as [-> | ->]; reflexivity.
Qed.

Lemma skipn_Znth (s : list Z) k :
  0 <= k < Zlength s -> skipn (Z.to_nat k) s = Znth k s :: skipn (Z.to_nat (k + 1)) s.
Proof.
  intro Hk. destruct (skipn (Z.to_nat k) s) as [|c l] eqn:E.
  - exfalso. assert (length (skipn (Z.to_nat k) s) > 0)%nat.
    { rewrite length_skipn. rewrite Zlength_correct in Hk. lia. }
    rewrite E in H. simpl in H. lia.
  - destruct (skipn_cons_Znth s k c l ltac:(lia) E) as (_ & -> & ->). reflexivity.
Qed.

Lemma run_name_crlf au up s :
  forall n k m, st m = SName -> 0 <= k -> k + Z.of_nat n < Zlength s ->
  (forall i, k <= i < k + Z.of_nat n -> namec up (Znth i s) = true) ->
  (Znth (k + Z.of_nat n) s = 13 \/ Znth (k + Z.of_nat n) s = 10) ->
  exists m', run au up s k (skipn (Z.to_nat k) s) m = OInval m' /\
             hve m' = Some (k + Z.of_nat n).
Proof.
  induction n as [|n IH]; intros k m Hs Hk Hn Hc Hcr.
  - rewrite Z.add_0_r in *. rewrite skipn_Znth by lia. simpl.
    rewrite step_name_crlf by auto. eexists; split; reflexivity.
  - rewrite skipn_Znth by lia. simpl.
    destruct (step_name_stay au up s k (Znth k s) m Hs (Hc k ltac:(lia))) as (m' & E & Hs').
    rewrite E.
    destruct (IH (k + 1) m' Hs' ltac:(lia) ltac:(lia)
                (fun i Hi => Hc i ltac:(lia))) as (m'' & R & Hv).
    { replace (k + 1 + Z.of_nat n) with (k + Z.of_nat (S n)) by lia. exact Hcr. }
    exists m''. split; [exact R|]. rewrite Hv. f_equal. lia.
Qed.

(** A fresh line whose name, [s[pos .. j)] with [j > pos], is followed by
    CR or LF with no ':' returns NGX_HTTP_PARSE_INVALID_HEADER with
    [header_end] at the CR or LF.  (Name bytes as in [namec]; a byte
    outside it ends the name some other way: ':' starts the value, a control
    byte, space or DEL is invalid, and "HTTP/" from an upstream starts the
    IIS skip.) *)
Theorem phl_name_crlf_invalid s pos au fx h0 i0 lc0 hs0 j :
  0 <= pos < j -> j < Zlength s ->
  (forall i, pos <= i < j -> namec (is_up (f_up fx)) (Znth i (bytes s)) = true) ->
  Znth j (bytes s) = 13 \/ Znth j (bytes s) = 10 ->
  exists m, phl s pos au fx SStart h0 i0 lc0 hs0 = OInval m /\ hve m = Some j.
Proof.
  intros Hp Hj Hc Hcr. unfold phl, parse.
  assert (Hl : Zlength (bytes s) = Zlength s) by apply Zlength_bytes.
  rewrite skipn_Znth by lia. simpl.
  destruct (step_start_name (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos (Znth pos (bytes s))
              (init SStart h0 i0 (bytes lc0) hs0) eq_refl (Hc pos ltac:(lia))) as (m' & E & Hs').
  rewrite E.
  destruct (run_name_crlf (negb (au =? 0)) (is_up (f_up fx)) (bytes s) (Z.to_nat (j - (pos + 1)))
              (pos + 1) m' Hs' ltac:(lia) ltac:(lia) (fun i Hi => Hc i ltac:(lia))) as (m & R & Hv).
  { replace (pos + 1 + Z.of_nat (Z.to_nat (j - (pos + 1)))) with j by lia. exact Hcr. }
  exists m. split; [exact R|]. rewrite Hv. f_equal. lia.
Qed.

(** ** What the callers build from a [final] line *)

Lemma filter_length_le' {A} (f : A -> bool) l : (length (filter f l) <= length l)%nat.
Proof. induction l as [|x l IH]; simpl; [lia|]. destruct (f x); simpl; lia. Qed.

Lemma filter_full {A} (f : A -> bool) l : length (filter f l) = length l -> filter f l = l.
Proof.
  induction l as [|x l IH]; simpl; auto. destruct (f x); simpl; intro H.
  - rewrite IH; auto.
  - pose proof (filter_length_le' f l). lia.
Qed.

Lemma filter_forallb {A} (f : A -> bool) l : forallb f l = true -> filter f l = l.
Proof.
  induction l as [|x l IH]; simpl; auto. intro H. apply andb_prop in H as [-> H].
  rewrite IH; auto.
Qed.

Lemma forallb_filter_full {A} (f : A -> bool) l : filter f l = l -> forallb f l = true.
Proof.
  intro H. apply forallb_forall. intros x Hx. rewrite <- H in Hx.
  apply filter_In in Hx. tauto.
Qed.

Lemma Zlength_keys au s a b :
  0 <= a <= b -> b <= Zlength s -> Zlength (keys au s a b) <= b - a.
Proof.
  intros Hab Hb. unfold keys, lower. rewrite Zlength_map, Zlength_correct.
  pose proof (filter_length_le' (kept au) (sublist a b s)) as F.
  pose proof (Zlength_sublist a b s ltac:(lia) ltac:(lia)) as E. rewrite Zlength_correct in E. lia.
Qed.

(** The caller's [memcpy] branch: when key.len == lowcase_index, the first
    key.len bytes of lowcase_header are the lowercased key, the bytes
    [ngx_strlow] would give. *)
Theorem final_lowcase_copy au s lo k m a b :
  0 <= lo -> b <= Zlength s -> final au s lo k m -> hns m = Some a -> hne m = Some b ->
  b - a = idx m -> sublist 0 (b - a) (lc m) = lower (sublist a b s).
Proof.
  intros Hlo Hb (a' & b' & c & d & Ea & Eb & _ & _ & Hab & _ & _ & _ & N) E1 E2 Hi.
  rewrite Ea in E1. rewrite Eb in E2. injection E1 as <-. injection E2 as <-.
  destruct N as (_ & Hidx & Hp & _).
  pose proof (Zlength_keys au s a' b' ltac:(lia) ltac:(lia)) as Hle.
  pose proof (Zlength_nonneg (keys au s a' b')).
  assert (Hlt : b' - a' < 32) by (rewrite Hi, Hidx; apply Z.mod_pos_bound; lia).
  rewrite Zmod_small in Hidx by lia.
  assert (HK : Zlength (keys au s a' b') = b' - a') by lia.
  rewrite <- HK, Hp by lia. unfold keys. f_equal. apply filter_full.
  unfold keys, lower in HK. rewrite Zlength_map, Zlength_correct in HK.
  pose proof (Zlength_sublist a' b' s ltac:(lia) ltac:(lia)) as E. rewrite Zlength_correct in E. lia.
Qed.

(** [header_hash] for a name of letters, digits, [-] (and [_] when
    allowed): the hash of the lowercased key, which [ngx_hash_key_lc]
    computes and [ngx_hash_init] stores. *)
Theorem final_hash_valid au s lo k m a b :
  final au s lo k m -> hns m = Some a -> hne m = Some b ->
  valid au s a b = true -> hsh m = hash (lower (sublist a b s)).
Proof.
  intros (a' & b' & c & d & Ea & Eb & _ & _ & _ & _ & _ & _ & N) E1 E2 Hv.
  rewrite Ea in E1. rewrite Eb in E2. injection E1 as <-. injection E2 as <-.
  destruct N as (Hh & _). rewrite Hh. unfold keys. rewrite filter_forallb; auto.
Qed.

(** [invalid_header] is 0 exactly for such names. *)
Theorem final_invalid au s lo k m a b :
  final au s lo k m -> hns m = Some a -> hne m = Some b ->
  inv m = Some (if valid au s a b then 0 else 1).
Proof.
  intros (a' & b' & c & d & Ea & Eb & _ & _ & _ & _ & _ & _ & N) E1 E2.
  rewrite Ea in E1. rewrite Eb in E2. injection E1 as <-. injection E2 as <-.
  apply N.
Qed.

(** Otherwise [header_hash] is not that hash in general: "X.Secret", a token
    (RFC 9110 5.6.2) whose '.' is not in the lowcase table, from an upstream
    with underscores allowed (as proxy_module.c:1869 calls it). *)
Definition xsecret : list Z := map (fun c => Z.of_N (Ascii.N_of_ascii c))
  (String.list_ascii_of_string "X.Secret: v") ++ [13; 10].

Example hash_not_key_lc :
  match parse true true xsecret 0 fresh with
  | ODone k m => k = 12 /\ hns m = Some 0 /\ hne m = Some 8 /\ inv m = Some 1 /\
      hsh m = hash (lower [120; 115; 101; 99; 114; 101; 116]) (* "xsecret" *) /\
      ngx_hash_val (lower (sublist 0 8 xsecret)) = 3345727552742 /\
      hsh m mod 2 ^ 64 = 109889131816
  | _ => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

(** ** lowcase_header stays in bounds *)

Lemma step_bound au up s k c m :
  Zlength (lc m) = 32 -> 0 <= idx m < 32 ->
  match step au up s k c m with
  | RCont m' | RDone m' | RHDone m' | RInval m' => Zlength (lc m') = 32 /\ 0 <= idx m' < 32
  end.
Proof.
  intros Hl Hi. destruct m as [q hh ii ll iv a1 a2 a3 a4]; Rin Hl; Rin Hi.
  destruct q; unfold step; R; repeat (dif; R); split;
  first [assumption | lia | (rewrite Zlength_upd; lia) | (apply Z.mod_pos_bound; lia)].
Qed.

Lemma run_bound au up s :
  forall l k m, Zlength (lc m) = 32 -> 0 <= idx m < 32 ->
  Zlength (lc (out_m (run au up s k l m))) = 32 /\ 0 <= idx (out_m (run au up s k l m)) < 32.
Proof.
  induction l as [|c l IH]; intros k m Hl Hi; simpl; auto.
  pose proof (step_bound au up s k c m Hl Hi) as B.
  destruct (step au up s k c m); simpl; try tauto. apply IH; tauto.
Qed.

(** The 32 bytes of [lowcase_header] are all the call writes it with, and
    the [lowcase_index] it stores is below 32 ([i &= 31]), on every
    return.  (The VST proof shows every access is inside the array.) *)
Theorem phl_lowcase_bound s pos au fx st0 h0 i0 lc0 hs0 :
  Zlength lc0 = 32 -> 0 <= i0 < 32 ->
  Zlength (lc (out_m (phl s pos au fx st0 h0 i0 lc0 hs0))) = 32 /\
  0 <= out_idx (phl s pos au fx st0 h0 i0 lc0 hs0) i0 < 32.
Proof.
  intros Hl Hi. unfold phl, parse.
  pose proof (run_bound (negb (au =? 0)) (is_up (f_up fx)) (bytes s) (skipn (Z.to_nat pos) (bytes s))
                pos (init st0 h0 i0 (bytes lc0) hs0)) as B.
  destruct st0; simpl in B; specialize (B ltac:(rewrite Zlength_bytes; auto) Hi);
  destruct (run _ _ _ _ _ _); simpl in *; tauto.
Qed.
