(** * DELTA-O92 (file Near): what the old instances say besides

    The instances of D1 and D2 are older than the lines and the timers.  For
    the latest model one wants to know of their last state: has nginx found a
    client gone, and how many requests did it read on each connection
    ([OldTwo] uses both).  No axiom. *)
From Stdlib Require Import List Lia.
From DMNginx Require Import NgxSide.
Import ListNotations.
(** Between two requests nothing was found, by [OldKept.tight_all]. *)
Definition Near (n : st) : Prop := (s_cur n = None \/ k_gone (s_ctl n) = false) /\ length (s_lives n) <= 2.
Lemma near0 : Near s0. Proof. split; [left; reflexivity|cbn; lia]. Qed.
Ltac near := split; [first [left; reflexivity|right; reflexivity]|cbn; lia].
(** nginx closes its side: [NShut]. *)
Definition closes (o : st) : st := match o with N cur nx out _ g w t k ls E F => N cur nx out true g w t k ls E (F ++ [Closed]) end.
Lemma closes_side cd o : s_shut o = false -> side cd o (closes o).
Proof. destruct o. cbn. intros ->. constructor. Qed.
Lemma closes_read o : read_to (closes o) = read_to o /\ s_got (closes o) = s_got o.
Proof. destruct o as [cur nx out sh g w t k ls E F]. split; [|reflexivity]. unfold read_to. cbn [closes s_got s_octs]. f_equal. unfold lost. rewrite fold_right_app. reflexivity. Qed.
