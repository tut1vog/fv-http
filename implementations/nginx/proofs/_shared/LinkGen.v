Require Import VST.floyd.proofauto.

(** Two lists of specs for the same identifiers, the second pointwise
    stronger: the second context contains the first. *)
Lemma subVG_pw (V : varspecs) : forall G G' : funspecs,
  map fst G = map fst G' ->
  Forall2 (fun a b => funspec_sub (snd b) (snd a)) G G' ->
  tycontext_subVG V G V G'.
Proof.
  induction G as [|[i f] G IH]; intros G' Hf HF; inversion HF as [|a b G1 G1' Hab HR]; subst.
  - split; intros id; [destruct (Maps.PTree.get id (make_tycontext_g V [])); simpl; auto | unfold make_tycontext_s; simpl; auto].
  - destruct b as [i' f']. simpl in Hf. inversion Hf as [[Hi Hm]]. subst i'.
    specialize (IH G1' Hm HR). destruct IH as [IH1 IH2]. simpl in Hab.
    assert (Ht : type_of_funspec f = type_of_funspec f').
    { destruct f, f'; simpl in Hab. destruct Hab as [[Hs Hc] _]. subst. reflexivity. }
    split; intros id.
    + unfold make_tycontext_g in *. simpl. rewrite !Maps.PTree.gsspec.
      destruct (peq id i); [subst; rewrite Ht; simpl; auto | apply IH1].
    + unfold make_tycontext_s in *. simpl. rewrite !Maps.PTree.gsspec.
      destruct (peq id i); [|apply IH2].
      simpl. exists f'. split; [reflexivity|]. apply funspec_sub_sub_si. exact Hab.
Qed.

(** A body proved for a family of contexts and contracts, each below a
    witness of the target contract, proves the target. *)
Lemma semax_body_witnesswise {cs : compspecs} (V : varspecs) (Gl : funspecs) (f : function)
  (i : ident) (sig : compcert_rmaps.typesig) (cc : calling_convention) (W : Type)
  (P : W -> argsassert) (Q : W -> assert)
  (Gc : W -> funspecs) (phi : W -> funspec) :
  fst sig = map snd (fst (fn_funsig f)) -> snd sig = snd (fn_funsig f) ->
  (forall w, semax_body V (Gc w) f (i, phi w)) ->
  (forall w, tycontext_subVG V (Gc w) V Gl) ->
  (forall w, funspec_sub (phi w) (NDmk_funspec sig cc unit (fun _ => P w) (fun _ => Q w))) ->
  list_norepet (map fst (fn_params f) ++ map fst (fn_temps f)) ->
  semax_body V Gl f (i, NDmk_funspec sig cc W P Q).
Proof.
  intros S1 S2 Hb Hsub Hfs LNR.
  assert (H : forall w, semax_body V Gl f (i, NDmk_funspec sig cc unit (fun _ => P w) (fun _ => Q w))).
  { intros w. eapply semax_body_subsumption; [|apply tycontext_sub_i99, Hsub].
    eapply semax_body_funspec_sub; [apply Hb | apply Hfs | exact LNR]. }
  split3; [exact S1 | exact S2 |].
  intros Espec ts x. destruct (H x) as [_ [_ Hx]]. exact (Hx Espec ts tt).
Qed.
