(** * The elements of [r->headers_in.headers] taken apart along one list

    For the adapters (nginx/ngx_http_header_handler_pt-ideal): the list
    [js] of one field of [r->headers_in], in the elements [els0] stored
    before the current one [E]; what a handler that appends [E] to it
    takes ([hash] and [next] of the list, [next] of [E]) and gives back. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs HdlList HdlLib.
From NginxFV Require HdrDefs ngx_http_header_handlers.
Local Open Scope logic.

Section Els.
Variables (els0 : list el) (E : el) (js : list Z).
Local Notation L := (els0 ++ [E]).
Local Notation n := (Zlength els0).
Hypothesis Njs : NoDup js.
Hypothesis Rjs : forall j, In j js -> 0 <= j < n.

Let Rjs' : forall j, In j js -> 0 <= j < Zlength L.
Proof. intros j Hj. specialize (Rjs j Hj). rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. Qed.

Let Nn : ~ In n js.
Proof. intro C. specialize (Rjs n C). lia. Qed.

Let ZnthL j : 0 <= j < n -> Znth j L = Znth j els0.
Proof. intro. apply app_Znth1. lia. Qed.

Let ZnthLn : Znth n L = E.
Proof. rewrite app_Znth2 by lia. rewrite Z.sub_diag. reflexivity. Qed.

Definition els_rest : mpred :=
  iter_sepcon (fun j => el_rep (Znth j L)) (HdlList.rest (js ++ [n]) L).

Lemma els_take :
  iter_sepcon el_rep L =
  iter_sepcon (fun j => el_core (Znth j L)) js * iter_sepcon (fun j => hashf (Znth j L)) js *
  iter_sepcon (fun j => nextf (Znth j L)) js * els_rest * (el_core E * hashf E * nextf E).
Proof.
  rewrite (els_split L js Njs Rjs'), iter_el_split3.
  unfold els_rest. rewrite (HdlList.rest_snoc js els0 E Nn).
  rewrite iter_sepcon_app. simpl iter_sepcon. rewrite sepcon_emp.
  rewrite ZnthLn, el_rep_split. apply pred_ext; cancel.
Qed.

Variable h : val.
Local Notation L' := (HdlList.link els0 js h ++ [set_next nullval E]).

Let ZL' : Zlength L' = Zlength L.
Proof. rewrite !Zlength_app, HdlList.Zlength_link. reflexivity. Qed.

Let unnext_L' : map (set_next nullval) L' = map (set_next nullval) L.
Proof.
  rewrite !map_app, HdlList.map_unnext_link. simpl. rewrite set_next_twice. reflexivity.
Qed.

Let Znth_unnext j : 0 <= j < Zlength L -> set_next nullval (Znth j L') = set_next nullval (Znth j L).
Proof.
  intro Hj. rewrite <- (Znth_map j (set_next nullval) L') by lia.
  rewrite <- (Znth_map j (set_next nullval) L) by lia. rewrite unnext_L'. reflexivity.
Qed.

Lemma core_L' j : 0 <= j < Zlength L -> el_core (Znth j L') = el_core (Znth j L).
Proof.
  intro Hj. rewrite <- (el_core_next nullval (Znth j L')), <- (el_core_next nullval (Znth j L)).
  rewrite Znth_unnext by auto. reflexivity.
Qed.

Lemma hashf_L' j : 0 <= j < Zlength L -> hashf (Znth j L') = hashf (Znth j L).
Proof.
  intro Hj. rewrite <- (hashf_next nullval (Znth j L')), <- (hashf_next nullval (Znth j L)).
  rewrite Znth_unnext by auto. reflexivity.
Qed.

Lemma ep_L' j : 0 <= j < Zlength L -> e_p (Znth j L') = e_p (Znth j L).
Proof.
  intro Hj. pose proof (f_equal e_p (Znth_unnext j Hj)) as X. destruct (Znth j L'), (Znth j L); exact X.
Qed.

Lemma L'_rest j : In j (HdlList.rest (js ++ [n]) L) -> Znth j L' = Znth j L.
Proof.
  intro Hj. apply HdlList.In_rest in Hj. destruct Hj as [Hr Hn].
  assert (j <> n) by (intro; subst; apply Hn, in_or_app; simpl; auto).
  assert (Hjn : 0 <= j < n) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hr; lia).
  rewrite app_Znth1 by (rewrite HdlList.Zlength_link; lia). rewrite ZnthL by lia.
  apply HdlList.Znth_link_other; [intros; specialize (Rjs _ H0); lia|].
  intros [Hne C]. subst j. apply Hn, in_or_app. left. apply HdlList.last_In. exact Hne.
Qed.

Lemma els_put :
  iter_sepcon el_rep L' =
  iter_sepcon (fun j => el_core (Znth j L)) js * iter_sepcon (fun j => hashf (Znth j L)) js *
  iter_sepcon (fun j => nextf (Znth j L')) (js ++ [n]) * els_rest * (el_core E * hashf E).
Proof.
  assert (N' : NoDup (js ++ [n])).
  { apply HdlList.NoDup_app_intro; auto. repeat constructor; auto. intros x Hx [<- | []]. contradiction. }
  assert (R' : forall j, In j (js ++ [n]) -> 0 <= j < Zlength L').
  { intros j Hj. rewrite ZL'. apply in_app_or in Hj. destruct Hj as [Hj | [<- | []]]; [auto|].
    rewrite Zlength_app, Zlength_cons, Zlength_nil. pose proof (Zlength_nonneg els0). lia. }
  rewrite (els_split L' _ N' R'), iter_el_split3.
  rewrite (HdlList.rest_same _ L L' ZL').
  unfold els_rest.
  rewrite (iter_sepcon_func_strong _ (fun j => el_rep (Znth j L')) (fun j => el_rep (Znth j L)))
    by (intros j Hj; rewrite L'_rest by exact Hj; reflexivity).
  rewrite !iter_sepcon_app. simpl iter_sepcon. rewrite !sepcon_emp.
  assert (EL' : Znth n L' = set_next nullval E).
  { rewrite app_Znth2 by (rewrite HdlList.Zlength_link; lia).
    rewrite HdlList.Zlength_link, Z.sub_diag. reflexivity. }
  rewrite EL', el_core_next, hashf_next.
  rewrite (iter_sepcon_func_strong _ (fun j => el_core (Znth j L')) (fun j => el_core (Znth j L)))
    by (intros j Hj; apply core_L'; auto).
  rewrite (iter_sepcon_func_strong _ (fun j => hashf (Znth j L')) (fun j => hashf (Znth j L)))
    by (intros j Hj; apply hashf_L'; auto).
  apply pred_ext; cancel.
Qed.

End Els.
