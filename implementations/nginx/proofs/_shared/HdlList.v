(** * The lists of [r->headers_in] in the caller's model: pure lemmas

    For the adapters of the handlers to [ngx_http_header_handler_pt]
    (nginx/ngx_http_header_handler_pt-ideal): an element appended to the
    list of one field, the others untouched, keeps [chains_ok]; the
    indices of the elements, split into one list and the rest. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
Local Open Scope Z_scope.

(** ** Indices *)

Definition idx (L : list el) : list Z := upto (Z.to_nat (Zlength L)).

Lemma map_Znth_idx L : map (fun j => Znth j L) (idx L) = L.
Proof.
  unfold idx. apply Znth_eq_ext.
  - rewrite Zlength_map, Zlength_upto. rewrite Z2Nat.id by (apply Zlength_nonneg). reflexivity.
  - intros i Hi. rewrite Zlength_map, Zlength_upto, Z2Nat.id in Hi by (apply Zlength_nonneg).
    rewrite Znth_map by (rewrite Zlength_upto, Z2Nat.id by apply Zlength_nonneg; lia).
    rewrite Znth_upto by (rewrite Z2Nat.id by apply Zlength_nonneg; lia). reflexivity.
Qed.

Lemma In_idx L j : In j (idx L) <-> 0 <= j < Zlength L.
Proof. unfold idx. rewrite In_upto, Z2Nat.id by apply Zlength_nonneg. tauto. Qed.

Lemma NoDup_idx L : NoDup (idx L).
Proof. apply NoDup_upto. Qed.

Definition notin (js : list Z) (j : Z) : bool := if in_dec Z.eq_dec j js then false else true.

(** The indices of [L] not in [js], in order. *)
Definition rest (js : list Z) (L : list el) : list Z := filter (notin js) (idx L).

Lemma In_rest js L j : In j (rest js L) <-> 0 <= j < Zlength L /\ ~ In j js.
Proof.
  unfold rest. rewrite filter_In, In_idx. unfold notin.
  destruct (in_dec Z.eq_dec j js); intuition discriminate.
Qed.

Lemma NoDup_app_disj {A} (l1 l2 : list A) x : NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a l1 IH]; simpl; intros H H1 H2; [contradiction|].
  inversion H as [|? ? Hn Hd]; subst. destruct H1 as [<- | H1].
  - apply Hn. apply in_or_app. auto.
  - eauto.
Qed.

Lemma NoDup_app_l' {A} (l1 l2 : list A) : NoDup (l1 ++ l2) -> NoDup l1.
Proof.
  induction l1 as [|a l1 IH]; simpl; intro H; [constructor|].
  inversion H as [|? ? Hn Hd]. constructor; auto. intro C. apply Hn, in_or_app; auto.
Qed.

Lemma NoDup_app_r' {A} (l1 l2 : list A) : NoDup (l1 ++ l2) -> NoDup l2.
Proof.
  induction l1 as [|a l1 IH]; simpl; intro H; auto. inversion H; auto.
Qed.

Lemma NoDup_app_intro {A} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; simpl; intros H1 H2 D; [exact H2|].
  inversion H1 as [|? ? Hn Hd]; subst. constructor.
  - intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [contradiction|].
    exact (D a (or_introl eq_refl) Hin).
  - apply IH; auto.
Qed.

Lemma perm_rest js L :
  NoDup js -> (forall j, In j js -> 0 <= j < Zlength L) -> Permutation (idx L) (js ++ rest js L).
Proof.
  intros N R. apply NoDup_Permutation.
  - apply NoDup_idx.
  - apply NoDup_app_intro; auto.
    + unfold rest. apply NoDup_filter, NoDup_idx.
    + intros x Hx Hr. apply In_rest in Hr. tauto.
  - intro x. rewrite in_app_iff, In_idx, In_rest. split.
    + intro H. destruct (in_dec Z.eq_dec x js); auto.
    + intros [H | H]; auto. tauto.
Qed.

Lemma idx_snoc (L : list el) E : idx (L ++ [E]) = idx L ++ [Zlength L].
Proof.
  unfold idx. rewrite Zlength_app, Zlength_cons, Zlength_nil.
  rewrite Z2Nat.inj_add by (try apply Zlength_nonneg; lia).
  rewrite upto_app. simpl. rewrite Z2Nat.id by apply Zlength_nonneg. f_equal. f_equal. lia.
Qed.

Lemma rest_snoc js (L : list el) E :
  ~ In (Zlength L) js ->
  rest js (L ++ [E]) = rest (js ++ [Zlength L]) (L ++ [E]) ++ [Zlength L].
Proof.
  intro Hn. unfold rest. rewrite idx_snoc, !filter_app. simpl.
  unfold notin at 2 4.
  destruct (in_dec Z.eq_dec (Zlength L) js); [contradiction|].
  destruct (in_dec Z.eq_dec (Zlength L) (js ++ [Zlength L])) as [_|C];
    [| exfalso; apply C, in_or_app; simpl; auto].
  rewrite app_nil_r. f_equal. apply filter_ext_in. intros j Hj.
  apply In_idx in Hj. unfold notin.
  destruct (in_dec Z.eq_dec j js), (in_dec Z.eq_dec j (js ++ [Zlength L])); auto.
  - exfalso. apply n0, in_or_app; auto.
  - apply in_app_or in i. destruct i as [i|[i|[]]]; [contradiction | lia].
Qed.

Lemma rest_same js (L L' : list el) : Zlength L' = Zlength L -> rest js L' = rest js L.
Proof. intro E. unfold rest, idx. rewrite E. reflexivity. Qed.

(** ** Lists along [next] *)

Lemma chain_at_range L v js : chain_at L v js -> forall j, In j js -> 0 <= j < Zlength L.
Proof.
  revert v; induction js as [|j js IH]; simpl; intros v H j' Hj; [contradiction|].
  destruct H as (R & _ & H). destruct Hj as [<- | Hj]; eauto.
Qed.

Lemma chain_at_same L L' v js :
  Zlength L <= Zlength L' -> (forall j, In j js -> Znth j L' = Znth j L) ->
  chain_at L v js -> chain_at L' v js.
Proof.
  revert v; induction js as [|j js IH]; simpl; intros v Hl He H; [exact H|].
  destruct H as (R & P & H). rewrite (He j (or_introl eq_refl)).
  split; [lia|]. split; [exact P|]. apply IH; auto.
Qed.

Lemma chain_at_app L L2 v js : chain_at L v js -> chain_at (L ++ L2) v js.
Proof.
  intro H. eapply chain_at_same; [| | exact H].
  - rewrite Zlength_app. pose proof (Zlength_nonneg L2). lia.
  - intros j Hj. pose proof (chain_at_range _ _ _ H j Hj). apply app_Znth1; lia.
Qed.

(** Append [n] (the element at [h]) to the list [js]: the last one's
    [next] becomes [h] ([link]), the new one's NULL. *)
Definition link (L : list el) (js : list Z) (h : val) : list el :=
  match js with
  | [] => L
  | _ => upd_Znth (last js 0) L (set_next h (Znth (last js 0) L))
  end.

Lemma last_In (js : list Z) : js <> [] -> In (last js 0) js.
Proof.
  induction js as [|a js IH]; intro H; [congruence|].
  destruct js as [|b js]; simpl; auto.
  right. apply IH. discriminate.
Qed.

Lemma Zlength_link L js h : Zlength (link L js h) = Zlength L.
Proof.
  destruct js as [|a js]; [reflexivity|]. unfold link.
  set (j := last (a :: js) 0).
  destruct (zlt j 0); [rewrite upd_Znth_out_of_range by lia; reflexivity|].
  destruct (zlt j (Zlength L)); [|rewrite upd_Znth_out_of_range by lia; reflexivity].
  apply upd_Znth_Zlength. lia.
Qed.

Lemma Znth_link_other L js h j :
  (forall j, In j js -> 0 <= j < Zlength L) -> ~ (js <> [] /\ j = last js 0) ->
  Znth j (link L js h) = Znth j L.
Proof.
  intros R Hn. destruct js as [|a js']; [reflexivity|]. unfold link.
  apply upd_Znth_diff'.
  - apply R, last_In. discriminate.
  - intro E. apply Hn. split; [discriminate | exact E].
Qed.

Lemma Znth_link_last L js h :
  js <> [] -> (forall j, In j js -> 0 <= j < Zlength L) ->
  Znth (last js 0) (link L js h) = set_next h (Znth (last js 0) L).
Proof.
  intros Hne R. destruct js as [|a js']; [congruence|]. unfold link.
  apply upd_Znth_same. apply R, last_In. discriminate.
Qed.

Lemma chain_at_snoc_aux L' n E h :
  forall js v (L : list el),
  js <> [] -> NoDup js -> chain_at L v js -> Zlength L < Zlength L' -> 0 <= n < Zlength L' ->
  (forall j, In j js -> j <> last js 0 -> Znth j L' = Znth j L) ->
  Znth (last js 0) L' = set_next h (Znth (last js 0) L) ->
  Znth n L' = set_next nullval E -> e_p E = h ->
  chain_at L' v (js ++ [n]).
Proof.
  induction js as [|j js IH]; intros v L Hne N H Hl Hn Ho Hlast HnE Hp; [congruence|].
  destruct H as (R & P & H).
  destruct js as [|j2 js].
  - simpl in *. rewrite Hlast. simpl. split; [lia|]. split; [exact P|].
    split; [lia|]. rewrite HnE. simpl. split; [exact Hp | reflexivity].
  - inversion N as [|? ? Nj N'].
    assert (Ej : j <> last (j2 :: js) 0).
    { intro Eq. apply Nj. rewrite Eq. apply last_In. discriminate. }
    simpl app. cbn [chain_at].
    rewrite (Ho j (or_introl eq_refl) Ej).
    split; [lia|]. split; [exact P|].
    apply (IH _ L); auto.
    + discriminate.
    + intros j' Hj' Ej'. apply Ho; [right; exact Hj' | exact Ej'].
Qed.

Lemma chain_at_snoc els0 E h v js :
  NoDup js -> chain_at els0 v js -> e_p E = h ->
  chain_at (link els0 js h ++ [set_next nullval E])
           (match js with [] => h | _ => v end) (js ++ [Zlength els0]).
Proof.
  intros N H Hp.
  pose proof (chain_at_range _ _ _ H) as R.
  set (L' := link els0 js h ++ [set_next nullval E]).
  assert (ZL : Zlength L' = Zlength els0 + 1)
    by (unfold L'; rewrite Zlength_app, Zlength_link, Zlength_cons, Zlength_nil; lia).
  assert (Hn : Znth (Zlength els0) L' = set_next nullval E).
  { unfold L'. rewrite app_Znth2 by (rewrite Zlength_link; lia).
    rewrite Zlength_link, Z.sub_diag. reflexivity. }
  destruct js as [|j js'].
  - simpl in H |- *. subst v. split; [pose proof (Zlength_nonneg els0); lia|].
    rewrite Hn. simpl. split; [exact Hp|]. reflexivity.
  - apply (chain_at_snoc_aux L' (Zlength els0) E h (j :: js') v els0); auto.
    + discriminate.
    + lia.
    + pose proof (Zlength_nonneg els0); lia.
    + intros j0 Hj0 E0. unfold L'. rewrite app_Znth1 by (rewrite Zlength_link; apply R; exact Hj0).
      apply Znth_link_other; auto. intros [_ C]. contradiction.
    + unfold L'. rewrite app_Znth1 by (rewrite Zlength_link; apply R, last_In; discriminate).
      apply Znth_link_last; auto. discriminate.
Qed.

(** ** [chains_ok] *)

Lemma NoDup_concat_disj (jss : list (list Z)) i i2 j :
  NoDup (concat jss) -> 0 <= i < Zlength jss -> 0 <= i2 < Zlength jss -> i <> i2 ->
  In j (Znth i jss) -> In j (Znth i2 jss) -> False.
Proof.
  revert i i2. induction jss as [|a jss IH]; intros i i2 N Hi Hi2 Ne H1 H2.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi, Hi2. simpl concat in N.
    pose proof (NoDup_app_r' _ _ N) as N'.
    destruct (Z.eq_dec i 0) as [->|Hi0]; destruct (Z.eq_dec i2 0) as [->|Hi20]; try congruence.
    + rewrite Znth_0_cons in H1. rewrite Znth_pos_cons in H2 by lia.
      apply (NoDup_app_disj _ _ j N H1). apply in_concat. exists (Znth (i2 - 1) jss).
      split; [exact H2 | apply Znth_In; lia].
    + rewrite Znth_0_cons in H2. rewrite Znth_pos_cons in H1 by lia.
      apply (NoDup_app_disj _ _ j N H2). apply in_concat. exists (Znth (i - 1) jss).
      split; [exact H1 | apply Znth_In; lia].
    + rewrite Znth_pos_cons in H1, H2 by lia. apply (IH (i - 1) (i2 - 1)); auto; lia.
Qed.

Lemma concat_upd (jss : list (list Z)) i x :
  0 <= i < Zlength jss ->
  concat (upd_Znth i jss x) =
  concat (sublist 0 i jss) ++ x ++ concat (sublist (i + 1) (Zlength jss) jss).
Proof.
  intro Hi. rewrite upd_Znth_unfold by lia. rewrite !concat_app. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma concat_split (jss : list (list Z)) i :
  0 <= i < Zlength jss ->
  concat jss = concat (sublist 0 i jss) ++ Znth i jss ++ concat (sublist (i + 1) (Zlength jss) jss).
Proof.
  intro Hi. rewrite <- (upd_Znth_triv i jss (Znth i jss)) at 1 by (auto; lia).
  apply concat_upd. exact Hi.
Qed.

Lemma NoDup_concat_snoc (jss : list (list Z)) i n :
  NoDup (concat jss) -> 0 <= i < Zlength jss -> ~ In n (concat jss) ->
  NoDup (concat (upd_Znth i jss (Znth i jss ++ [n]))).
Proof.
  intros N Hi Hn.
  assert (P : Permutation (concat (upd_Znth i jss (Znth i jss ++ [n]))) (concat jss ++ [n])).
  { rewrite concat_upd by exact Hi. rewrite (concat_split jss i Hi).
    rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
    apply Permutation_app_comm. }
  eapply Permutation_NoDup; [symmetry; exact P|].
  apply NoDup_app_intro; auto. { repeat constructor. auto. }
  intros x Hx [<- | []]. contradiction.
Qed.

Lemma chains_ok_app els sl L2 : chains_ok els sl -> chains_ok (els ++ L2) sl.
Proof.
  intros (Hl & jss & Hj & Hc & N). split; [exact Hl|]. exists jss. split; [exact Hj|].
  split; [| exact N]. intros i Hi. apply chain_at_app. auto.
Qed.

(** The list of field [i] gets the element [E] (at [h]) appended: the
    field becomes [h] if the list was empty, the last element's [next]
    [h], [E]'s [next] NULL. *)
Lemma chains_ok_snoc els0 sl E h i :
  chains_ok els0 sl -> 0 <= i < 31 -> e_p E = h ->
  exists js, chain_at els0 (Znth i sl) js /\ NoDup js /\
    chains_ok (link els0 js h ++ [set_next nullval E])
              (upd_Znth i sl (match js with [] => h | _ => Znth i sl end)).
Proof.
  intros (Hl & jss & Hj & Hc & N) Hi Hp.
  set (js := Znth i jss). exists js.
  assert (Hcj : chain_at els0 (Znth i sl) js) by (apply Hc; exact Hi).
  assert (Nj : NoDup js).
  { rewrite (concat_split jss i ltac:(lia)) in N. apply NoDup_app_r', NoDup_app_l' in N. exact N. }
  split; [exact Hcj|]. split; [exact Nj|].
  assert (R : forall i2 j, 0 <= i2 < 31 -> In j (Znth i2 jss) -> 0 <= j < Zlength els0)
    by (intros i2 j Hi2 Hin; exact (chain_at_range _ _ _ (Hc i2 Hi2) j Hin)).
  split; [rewrite upd_Znth_Zlength by lia; exact Hl|].
  exists (upd_Znth i jss (js ++ [Zlength els0])).
  split; [rewrite upd_Znth_Zlength by lia; exact Hj|]. split.
  - intros i2 Hi2. destruct (Z.eq_dec i2 i) as [->|Ne].
    + rewrite !upd_Znth_same by lia. apply chain_at_snoc; auto.
    + rewrite !upd_Znth_diff' by lia.
      eapply chain_at_same; [| | exact (Hc i2 Hi2)].
      * rewrite Zlength_app, Zlength_link, Zlength_cons, Zlength_nil. lia.
      * intros j Hj2. pose proof (R i2 j Hi2 Hj2) as Rj.
        rewrite app_Znth1 by (rewrite Zlength_link; lia).
        apply Znth_link_other.
        { intros j0 Hj0. exact (R i j0 Hi Hj0). }
        intros [Hne Ej]. subst j.
        apply (NoDup_concat_disj jss i2 i (last js 0) N); try lia; auto.
        apply last_In. exact Hne.
  - apply NoDup_concat_snoc; auto; [lia|].
    intro Hin. apply in_concat in Hin. destruct Hin as (x & Hn & Hx).
    apply In_Znth in Hx. destruct Hx as (i2 & Hi2 & <-).
    rewrite Hj in Hi2. pose proof (R i2 _ Hi2 Hn). lia.
Qed.

(** ** Where the keys and values are *)

Lemma nul_in_buf B p n : nul_after B p n -> in_buf B p n.
Proof. intros (a & Ha & Hn & Hl & Hp & _). exists a. repeat split; auto; lia. Qed.

Lemma loc_ok_same Bs els els' :
  map (set_next nullval) els' = map (set_next nullval) els -> loc_ok Bs els -> loc_ok Bs els'.
Proof.
  revert els; induction els' as [|E' els' IH]; intros els Em H; [constructor|].
  destruct els as [|E els]; [discriminate|].
  change (set_next nullval E' :: map (set_next nullval) els' =
          set_next nullval E :: map (set_next nullval) els) in Em.
  assert (E1 : set_next nullval E' = set_next nullval E) by congruence.
  assert (E2 : map (set_next nullval) els' = map (set_next nullval) els) by congruence.
  inversion H as [|? ? HE Hr]; subst. constructor; [| eapply IH; eauto].
  assert (K1 : e_kp E' = e_kp E) by exact (f_equal e_kp E1).
  assert (K2 : e_klen E' = e_klen E) by exact (f_equal e_klen E1).
  assert (K3 : e_vp E' = e_vp E) by exact (f_equal e_vp E1).
  assert (K4 : e_vlen E' = e_vlen E) by exact (f_equal e_vlen E1).
  rewrite K1, K2, K3, K4. exact HE.
Qed.

Lemma map_unnext_link els js h :
  map (set_next nullval) (link els js h) = map (set_next nullval) els.
Proof.
  destruct js as [|a js]; [reflexivity|]. unfold link.
  set (j := last (a :: js) 0).
  destruct (zlt j 0); [rewrite upd_Znth_out_of_range by lia; reflexivity|].
  destruct (zlt j (Zlength els)); [|rewrite upd_Znth_out_of_range by lia; reflexivity].
  rewrite <- upd_Znth_map. apply upd_Znth_triv; [rewrite Zlength_map; lia|].
  rewrite Znth_map by lia. destruct (Znth j els); reflexivity.
Qed.

Lemma hinv_snoc S els0 E :
  hinv_els S els0 -> nul_after (s_buf S) (e_kp E) (e_klen E) ->
  nul_after (s_buf S) (e_vp E) (e_vlen E) -> hinv_els S (els0 ++ [E]).
Proof.
  intros (Hc & Hl & R) Hk Hv. split; [apply chains_ok_app; exact Hc|]. split; [|exact R].
  apply Forall_app. split; [exact Hl|]. constructor; [|constructor].
  exists (s_buf S). split; [left; reflexivity|]. split; apply nul_in_buf; auto.
Qed.

Lemma set_next_id E : set_next (e_next E) E = E.
Proof. destruct E; reflexivity. Qed.

Lemma set_next_twice x y E : set_next x (set_next y E) = set_next x E.
Proof. destruct E; reflexivity. Qed.

(** A handler that changes nothing takes an [h_step]. *)
Lemma h_step_id off S els0 E :
  s_els S = els0 ++ [E] -> hinv_els S els0 ->
  nul_after (s_buf S) (e_kp E) (e_klen E) -> nul_after (s_buf S) (e_vp E) (e_vlen E) ->
  h_step off S els0 E S.
Proof.
  intros Hels Hinv Hk Hv.
  pose proof Hinv as ((Hl & _) & _ & Hfl & _).
  exists els0, (e_next E), (s_h S), (s_cf S). split.
  { rewrite set_next_id, <- Hels. destruct S; reflexivity. }
  split; [reflexivity|]. split.
  - split; [exact Hl|]. split; [exact Hfl|]. split; [auto|]. split; [reflexivity|].
    exists []. rewrite app_nil_r. reflexivity.
  - unfold hinv. rewrite Hels. apply hinv_snoc; auto.
Qed.
