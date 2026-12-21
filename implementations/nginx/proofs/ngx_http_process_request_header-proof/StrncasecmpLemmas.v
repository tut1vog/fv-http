(** * Lemmas for the proof of ngx_strncasecmp *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn StrnLemmas.

Lemma sublist_cons_Znth {A} {d : Inhabitant A} (l : list A) i :
  0 <= i < Zlength l -> sublist i (Zlength l) l = Znth i l :: sublist (i + 1) (Zlength l) l.
Proof.
  intros H. rewrite (sublist_split i (i + 1) (Zlength l)) by lia.
  rewrite sublist_len_1 by lia. reflexivity.
Qed.

(** One step of [ncase] on the rest of both strings at [i]. *)
Lemma ncase_step k l1 l2 i :
  0 <= i < Zlength l1 -> 0 <= i < Zlength l2 ->
  ncase (S k) (sublist i (Zlength l1) l1) (sublist i (Zlength l2) l2) =
  if lc (ub (Znth i l1)) =? lc (ub (Znth i l2))
  then (if ub (Znth i l1) =? 0 then true
        else ncase k (sublist (i + 1) (Zlength l1) l1) (sublist (i + 1) (Zlength l2) l2))
  else false.
Proof.
  intros H1 H2. rewrite (sublist_cons_Znth l1), (sublist_cons_Znth l2) by lia. reflexivity.
Qed.

Lemma In_zero_before l i :
  In Byte.zero l -> (forall j, 0 <= j < i -> Znth j l <> Byte.zero) -> 0 <= i -> i < Zlength l.
Proof.
  intros Hz Hb Hi. destruct (zlt i (Zlength l)); auto. exfalso.
  apply In_Znth in Hz. destruct Hz as (j & Hj & E).
  apply (Hb j); [lia | exact E].
Qed.
