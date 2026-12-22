(** * IV96: [http_parse_cont_len_header] (src/http.c), as the C code reads

    One call gets the value of a Content-Length field, [not_first] (an
    earlier Content-Length was seen) and [*body_len].  It returns -1
    (reject), 0 (drop this field) or 1 (index it), writes [*body_len], and
    cuts the value down to one run of digits.

    [clen_scan] reads the value in the order of the C code, for the
    hardening rules this line fixes ([HTTP_HRD_REJ_CL_LEAD_ZERO] and
    [HTTP_HRD_REJ_CL_DUP] on, both in [HTTP_HRD_UNTRUSTED_DEFAULT]):
    blanks, a word of digits, blanks, the end.  A comma leads the C code to
    a second word, which the second rule refuses whatever it is, so the
    model stops there with [None].

    [ClenRet] is the interface: what a call returns and writes.
    [Verif_clen.body_clen] proves it of the C function for a value of at
    least one octet.  The empty value is not covered by that proof
    ([ClenCall] says so in its premise; H8h1 in docs/pc-evidence.tsv).

    The facts below use only [ClenRet]'s definition. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct.
Import ListNotations.

Definition ull_max : N := 18446744073709551615.

(** The digit loop.  [first]: [n == word.ptr]; [w]: the digits so far, reversed. *)
Fixpoint clen_word (first : bool) (cl : N) (w x : octs) : option (N * octs * octs) :=
  match x with
  | c :: x' =>
      if hc_dig c then
        if (cl =? 0)%N && negb first then None                       (* HTTP_HRD_REJ_CL_LEAD_ZERO *)
        else if (ull_max / 10 <? cl)%N then None
        else if (ull_max <? cl * 10 + hc_dval c)%N then None
        else clen_word false (cl * 10 + hc_dval c)%N (c :: w) x'
      else if first then None else Some (cl, rev w, x)
  | [] => if first then None else Some (cl, rev w, [])
  end.

(** Blanks up to a comma ([Some true]) or the end ([Some false]). *)
Fixpoint clen_tail (x : octs) : option (bool * octs) :=
  match x with
  | [] => Some (false, [])
  | c :: x' => if hc_lws c then clen_tail x' else if oct_eqb c oCOMMA then Some (true, x') else None
  end.

Fixpoint clen_scan (x : octs) : option (N * octs) :=
  match x with
  | [] => None
  | c :: x' =>
      if hc_lws c then clen_scan x'
      else match clen_word true 0 [] x with
           | None => None
           | Some (cl, w, r) => match clen_tail r with Some (false, _) => Some (cl, w) | _ => None end
           end
  end.

(** With an earlier Content-Length the second word, or the first, is refused. *)
Definition clen_call (not_first : bool) (x : octs) : option (N * octs) := if not_first then None else clen_scan x.

(** ** The interface *)

(** What a call leaves: the return value, [*body_len], and the word as a
    part of the old value ([value->ptr] moved by [cr_off], [value->len]). *)
Record clenret := ClenR { cr_ret : Z; cr_len : N; cr_off : nat; cr_n : nat }.

Definition ClenRet (not_first : bool) (v : octs) (r : clenret) : Prop :=
  if not_first then cr_ret r = (-1)%Z
  else match clen_scan v with
       | None => cr_ret r = (-1)%Z
       | Some (cl, w) => cr_ret r = 1%Z /\ cr_len r = cl /\ cr_off r + cr_n r <= length v /\ oslice (cr_off r) (cr_n r) v = w
       end.

(** The calls the C proof covers. *)
Definition ClenCall (not_first : bool) (v : octs) (r : clenret) : Prop := v <> [] /\ ClenRet not_first v r.

(** ** What the interface gives *)

Definition clen_add (a : N) (c : byte) : N := (a * 10 + hc_dval c)%N.
Definition clen_num (w : octs) : N := fold_left clen_add w 0%N.

Lemma clen_scan_lws c x : hc_lws c = true -> clen_scan (c :: x) = clen_scan x.
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Lemma clen_scan_word c x : hc_lws c = false ->
  clen_scan (c :: x) = match clen_word true 0 [] (c :: x) with
                       | None => None
                       | Some (cl, w, r) => match clen_tail r with Some (false, _) => Some (cl, w) | _ => None end
                       end.
Proof. intros H. cbn [clen_scan]. rewrite H. reflexivity. Qed.

Lemma clen_tail_lws c x : hc_lws c = true -> clen_tail (c :: x) = clen_tail x.
Proof. intros H. cbn. rewrite H. reflexivity. Qed.

Lemma clen_tail_end x r : clen_tail x = Some (false, r) -> forallb hc_lws x = true.
Proof.
  induction x as [|c x IH]; [reflexivity|]. cbn. destruct (hc_lws c); [exact IH|].
  destruct (oct_eqb c oCOMMA); discriminate.
Qed.

Lemma clen_word_inv x : forall first cl w cl' w' r,
  clen_word first cl w x = Some (cl', w', r) -> (cl <= ull_max)%N ->
  exists u, x = u ++ r /\ w' = rev w ++ u /\ forallb hc_dig u = true /\ (first = true -> u <> []) /\
    cl' = fold_left clen_add u cl /\ (cl' <= ull_max)%N /\
    (first = false -> cl = 0%N -> u = []) /\
    match r with [] => True | c :: _ => hc_dig c = false end.
Proof.
  induction x as [|c x IH]; intros first cl w cl' w' r H Hc; cbn [clen_word] in H.
  - destruct first; [discriminate|]. injection H as <- <- <-. exists []. rewrite (app_nil_r (rev w)). repeat split; auto; discriminate.
  - destruct (hc_dig c) eqn:Ed.
    + destruct ((cl =? 0)%N && negb first) eqn:E0; [discriminate|].
      destruct (ull_max / 10 <? cl)%N; [discriminate|]. destruct (ull_max <? cl * 10 + hc_dval c)%N eqn:E2; [discriminate|].
      apply N.ltb_ge in E2. destruct (IH _ _ _ _ _ _ H E2) as (u & -> & -> & Hu & _ & Hv & Hm & _ & Hr).
      exists (c :: u). cbn [rev]. rewrite <- app_assoc. cbn [app forallb fold_left]. rewrite Ed, Hu.
      repeat split; auto; try discriminate.
      intros -> ->. cbn in E0. discriminate.
    + destruct first; [discriminate|]. injection H as <- <- <-. exists []. rewrite (app_nil_r (rev w)). repeat split; auto; discriminate.
Qed.

(** An accepted value is blanks, a decimal number, blanks: the number is in
    64 bits, has no leading zero, and is what [*body_len] gets. *)
Theorem clen_scan_shape v cl w : clen_scan v = Some (cl, w) ->
  exists p q, v = p ++ w ++ q /\ forallb hc_lws p = true /\ forallb hc_lws q = true /\
    w <> [] /\ forallb hc_dig w = true /\ cl = clen_num w /\ (cl <= ull_max)%N /\
    (length w = 1 \/ hd x00 w <> x30).
Proof.
  induction v as [|c v IH]; [discriminate|]. intros H. destruct (hc_lws c) eqn:El.
  - rewrite clen_scan_lws in H by exact El. destruct (IH H) as (p & q & -> & Hp & K).
    exists (c :: p), q. cbn [app forallb]. rewrite El. exact (conj eq_refl (conj Hp K)).
  - rewrite clen_scan_word in H by exact El.
    destruct (clen_word true 0 [] (c :: v)) as [[[cl0 w0] r]|] eqn:Ew; [|discriminate].
    destruct (clen_tail r) as [[[|] r']|] eqn:Et; try discriminate. injection H as -> ->.
    assert (Z0 : (0 <= ull_max)%N) by (unfold ull_max; lia).
    destruct (clen_word_inv _ _ _ _ _ _ _ Ew Z0) as (u & E & -> & Hu & Hne & Hv & Hm & _ & _).
    cbn [rev app] in *. exists [], r. repeat split; auto; [exact (clen_tail_end _ _ Et)|].
    cbn [clen_word] in Ew. destruct (hc_dig c) eqn:Ed; [|discriminate]. cbn [N.eqb negb andb] in Ew.
    destruct (ull_max / 10 <? 0)%N; [discriminate|]. destruct (ull_max <? _)%N eqn:E2; [discriminate|]. apply N.ltb_ge in E2.
    destruct (clen_word_inv _ _ _ _ _ _ _ Ew E2) as (u1 & E1 & Eu & _ & _ & _ & _ & Hz & _).
    cbn [rev app] in Eu. subst u. destruct u1 as [|d u1]; [left; reflexivity|right].
    cbn [hd]. intros ->. discriminate (Hz eq_refl eq_refl).
Qed.

Lemma clen_word_fwd u : forall first cl w r,
  forallb hc_dig u = true -> (first = false -> cl = 0%N -> u = []) -> (length u <= 1 \/ hd x00 u <> x30 \/ first = false) ->
  (first = true -> u <> [] /\ cl = 0%N) ->
  (fold_left clen_add u cl <= ull_max)%N ->
  match r with [] => True | c :: _ => hc_dig c = false end ->
  clen_word first cl w (u ++ r) = Some (fold_left clen_add u cl, rev w ++ u, r).
Proof.
  assert (Ge : forall y a, (a <= fold_left clen_add y a)%N).
  { intros y. induction y as [|c y IH]; intros a; [apply N.le_refl|]. cbn [fold_left]. specialize (IH (clen_add a c)). unfold clen_add in *. lia. }

  induction u as [|c u IH]; intros first cl w r Hd H0 Hz Hf Hm Hr.
  - destruct first; [destruct (Hf eq_refl); congruence|]. cbn [app fold_left]. rewrite app_nil_r.
    destruct r as [|c r]; [reflexivity|]. cbn. rewrite Hr. reflexivity.
  - cbn [forallb] in Hd. apply andb_prop in Hd as [Hc Hd]. cbn [app clen_word fold_left] in *. rewrite Hc.
    change (clen_add cl c) with (cl * 10 + hc_dval c)%N in *.
    pose proof (Ge u (cl * 10 + hc_dval c)%N) as G.
    assert (E1 : ((cl =? 0)%N && negb first) = false).
    { destruct first; [apply andb_false_r|]. destruct (cl =? 0)%N eqn:E; [|reflexivity].
      apply N.eqb_eq in E. discriminate (H0 eq_refl E). }
    rewrite E1. clear E1.
    replace (ull_max / 10 <? cl)%N with false.
    2:{ symmetry. apply N.ltb_ge. apply N.div_le_lower_bound; lia. }
    replace (ull_max <? cl * 10 + hc_dval c)%N with false by (symmetry; apply N.ltb_ge; lia).
    rewrite (IH false (cl * 10 + hc_dval c)%N (c :: w) r Hd); try assumption; try discriminate; [|..].
    + cbn [rev]. rewrite <- app_assoc. reflexivity.
    + intros _ Z. destruct first.
      * destruct (Hf eq_refl) as [_ ->]. destruct Hz as [Hz | [Hz | Hz]]; [|exfalso; apply Hz|discriminate].
        -- destruct u; [reflexivity|cbn in Hz; lia].
        -- cbn [hd]. revert Hc Z. clear. destruct c; vm_compute; congruence.
      * assert (cl = 0%N) by lia. discriminate (H0 eq_refl H).
    + right. right. reflexivity.
Qed.

(** And every such value is accepted, with that number. *)
Theorem clen_scan_accepts p w q :
  forallb hc_lws p = true -> forallb hc_lws q = true -> w <> [] -> forallb hc_dig w = true ->
  (length w = 1 \/ hd x00 w <> x30) -> (clen_num w <= ull_max)%N ->
  clen_scan (p ++ w ++ q) = Some (clen_num w, w).
Proof.
  intros Hp Hq Hw Hd Hz Hm. induction p as [|c p IH].
  - cbn [app]. destruct w as [|d w]; [congruence|].
    assert (Hl : hc_lws d = false) by (cbn in Hd; apply andb_prop in Hd as [Hd _]; exact (hc_dig_lws _ Hd)).
    cbn [app]. rewrite clen_scan_word by exact Hl. change (d :: w ++ q) with ((d :: w) ++ q).
    rewrite (clen_word_fwd (d :: w) true 0 [] q); auto; try discriminate.
    + cbn [rev app]. assert (T : clen_tail q = Some (false, [])).
      { clear -Hq. induction q as [|c q IH]; [reflexivity|]. cbn in *. apply andb_prop in Hq as [-> Hq]. exact (IH Hq). }
      rewrite T. reflexivity.
    + destruct Hz as [Hz|Hz]; [left; rewrite Hz; lia|right; left; exact Hz].
    + destruct q as [|c q]; [exact I|]. cbn in Hq. apply andb_prop in Hq as [Hq _].
      destruct (hc_dig c) eqn:E; [|reflexivity]. rewrite (hc_dig_lws _ E) in Hq. discriminate.
  - cbn [app forallb] in *. apply andb_prop in Hp as [Hc Hp]. rewrite clen_scan_lws by exact Hc. exact (IH Hp).
Qed.

(** The interface as facts about a call: the three things the header
    section keeps from it. *)
Theorem clen_ret_ok nf v r : ClenRet nf v r -> (0 <= cr_ret r)%Z ->
  nf = false /\ cr_ret r = 1%Z /\ exists p q, v = p ++ oslice (cr_off r) (cr_n r) v ++ q /\
    cr_len r = clen_num (oslice (cr_off r) (cr_n r) v) /\ (cr_len r <= ull_max)%N /\
    forallb hc_dig (oslice (cr_off r) (cr_n r) v) = true.
Proof.
  unfold ClenRet. destruct nf; [intros ->; lia|]. destruct (clen_scan v) as [[cl w]|] eqn:E; [|intros ->; lia].
  intros (Hr & Hl & _ & Hs) _. split; [reflexivity|]. split; [exact Hr|]. rewrite Hs, Hl.
  destruct (clen_scan_shape _ _ _ E) as (p & q & Ev & _ & _ & _ & Hd & Hn & Hm & _). exists p, q. auto.
Qed.

(** A second Content-Length is always rejected, so the return value 0 does
    not occur under these rules. *)
Theorem clen_ret_cases nf v r : ClenRet nf v r -> cr_ret r = (-1)%Z \/ (cr_ret r = 1%Z /\ nf = false).
Proof. unfold ClenRet. destruct nf; [auto|]. destruct (clen_scan v) as [[? ?]|]; [intros (H & _); auto|auto]. Qed.

(** What it accepts, it accepts with one meaning. *)
Theorem clen_ret_det nf v r1 r2 : ClenRet nf v r1 -> ClenRet nf v r2 -> cr_ret r1 = cr_ret r2 /\
  (cr_ret r1 = 1%Z -> cr_len r1 = cr_len r2 /\ oslice (cr_off r1) (cr_n r1) v = oslice (cr_off r2) (cr_n r2) v).
Proof.
  unfold ClenRet. destruct nf; [intros -> ->; split; [reflexivity|discriminate]|].
  destruct (clen_scan v) as [[cl w]|]; [|intros -> ->; split; [reflexivity|discriminate]].
  intros (A1 & A2 & _ & A3) (B1 & B2 & _ & B3). split; [congruence|]. intros _. split; congruence.
Qed.

(** ** A function that satisfies it, so that the interface is not empty *)
Lemma clen_ret_ex nf v : exists r, ClenRet nf v r.
Proof.
  unfold ClenRet. destruct nf; [exists (ClenR (-1) 0 0 0); reflexivity|].
  destruct (clen_scan v) as [[cl w]|] eqn:E; [|exists (ClenR (-1) 0 0 0); reflexivity].
  destruct (clen_scan_shape _ _ _ E) as (p & q & -> & _). exists (ClenR 1 cl (length p) (length w)). cbn.
  repeat split; [rewrite !length_app; lia|apply oslice_mid].
Qed.

Example clen_ex1 : clen_scan [x20; x31; x32; x20] = Some (12%N, [x31; x32]). Proof. reflexivity. Qed.
Example clen_ex2 : clen_scan [x30; x31] = None. Proof. reflexivity. Qed.
Example clen_ex3 : clen_scan [x31; x2c; x31] = None. Proof. reflexivity. Qed.
