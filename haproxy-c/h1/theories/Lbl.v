(** * Gotos and labels of [h1_headers_to_hdr_list]

    A label lemma is stated on the statement that follows the label
    ([lbody L]), for any continuation whose [call_cont] is the caller's:
    a goto to [L] and the [switch] entry both reach that statement. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob.
Import ListNotations.
Local Open Scope Z_scope.

Notation fmain := f_h1_headers_to_hdr_list.

Lemma call_cont_idem k : call_cont (call_cont k) = call_cont k.
Proof. induction k; simpl; auto. Qed.

Scheme stmt_ind2 := Induction for statement Sort Prop
  with lstmt_ind2 := Induction for labeled_statements Sort Prop.
Combined Scheme stmt_lstmt_ind from stmt_ind2, lstmt_ind2.

Lemma find_label_cc lbl :
  (forall s k s' k', find_label lbl s k = Some (s', k') -> call_cont k' = call_cont k) /\
  (forall sl k s' k', find_label_ls lbl sl k = Some (s', k') -> call_cont k' = call_cont k).
Proof.
  apply (stmt_lstmt_ind
           (fun s => forall k s' k', find_label lbl s k = Some (s', k') -> call_cont k' = call_cont k)
           (fun sl => forall k s' k', find_label_ls lbl sl k = Some (s', k') -> call_cont k' = call_cont k));
    simpl; intros; try discriminate;
  repeat match goal with
  | H : (match find_label ?l ?s ?k with Some _ => _ | None => _ end) = Some _ |- _ =>
      let E := fresh "E" in destruct (find_label l s k) eqn:E; [inversion H; subst; clear H|]
  | H : (if ident_eq ?a ?b then _ else _) = Some _ |- _ => destruct (ident_eq a b); [inversion H; subst; reflexivity|]
  end;
  repeat match goal with
  | IH : forall k s' k', find_label ?l ?s k = Some (s', k') -> _, E : find_label ?l ?s ?kk = Some _ |- _ =>
      apply IH in E; simpl in E; rewrite E; clear E; try reflexivity
  | IH : forall k s' k', find_label_ls ?l ?s k = Some (s', k') -> _, E : find_label_ls ?l ?s ?kk = Some _ |- _ =>
      apply IH in E; simpl in E; rewrite E; clear E; try reflexivity
  end; simpl; auto.
Qed.

Section GOTO.
Variable P : state -> Prop.

Lemma r_goto f L k e le m :
  (exists r, find_label L (fn_body f) (call_cont k) = Some r) ->
  (forall s k', find_label L (fn_body f) (call_cont k) = Some (s, k') -> reaches (State f s k' e le m) P) ->
  reaches (State f (Sgoto L) k e le m) P.
Proof.
  intros [[s k'] E] H. apply reaches_step with (State f s k' e le m); [constructor; exact E|]. apply H. exact E.
Qed.

End GOTO.

(** The local environment, from the blocks of the variables. *)
Definition env_of (bf : ident -> block) : env :=
  fold_left (fun e '(id, ty) => PTree.set id (bf id, ty) e) (fn_vars fmain) (PTree.empty _).

(** A label lemma is stated for the state a goto reaches:
    [forall s k', find_label L (fn_body fmain) kc = Some (s, k') -> reaches (State fmain s k' ...) P].
    [goto_tac lem] closes a goto to that label with [lem]. *)
Ltac goto_tac lem :=
  eapply r_goto;
  [ cbn [call_cont];
    lazymatch goal with Hk : call_cont ?k = _ |- context [call_cont ?k] => rewrite Hk end;
    eexists; vm_compute; reflexivity
  | cbn [call_cont];
    lazymatch goal with Hk : call_cont ?k = _ |- context [call_cont ?k] => rewrite Hk end;
    apply lem ].

(** [find_label] by syntax, so that the statement reached keeps its
    constants ([vm_compute] would normalize them). *)
Ltac fl L s k :=
  lazymatch s with
  | Ssequence ?s1 ?s2 =>
      let r := fl L s1 (Kseq s2 k) in
      lazymatch r with Some _ => r | None => fl L s2 k end
  | Sifthenelse _ ?s1 ?s2 =>
      let r := fl L s1 k in
      lazymatch r with Some _ => r | None => fl L s2 k end
  | Sloop ?s1 ?s2 =>
      let r := fl L s1 (Kloop1 s1 s2 k) in
      lazymatch r with Some _ => r | None => fl L s2 (Kloop2 s1 s2 k) end
  | Sswitch _ ?sl => fls L sl (Kswitch k)
  | Slabel ?l ?s' =>
      let c := eval vm_compute in (Pos.eqb l L) in
      lazymatch c with true => constr:(Some (s', k)) | false => fl L s' k end
  | _ => constr:(@None (statement * cont))
  end
with fls L sl k :=
  lazymatch sl with
  | LSnil => constr:(@None (statement * cont))
  | LScons _ ?s ?sl' =>
      let r := fl L s (Kseq (seq_of_labeled_statement sl') k) in
      lazymatch r with Some _ => r | None => fls L sl' k end
  end.

Ltac find_label_syn L kc :=
  let b := eval cbv [fmain f_h1_headers_to_hdr_list fn_body] in (fn_body fmain) in
  fl L b kc.

(** Entering a label lemma. *)
Ltac at_label :=
  let s := fresh "s" in let k' := fresh "k" in let E := fresh "E" in
  intros s k' E;
  lazymatch type of E with
  | find_label ?L _ ?kc = _ =>
      let r := find_label_syn L kc in
      let E2 := fresh in
      assert (E2 : find_label L (fn_body fmain) kc = r) by (vm_compute; reflexivity);
      rewrite E2 in E; injection E; clear E E2; intros; subst s k'
  end.

Goal forall kc s k', find_label _http_msg_rqmeth (fn_body fmain) kc = Some (s, k') -> s = s.
Proof. intros kc. Time at_label. reflexivity. Qed.
