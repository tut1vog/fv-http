(** * ngx_http_process_request_headers: facts about the iterations, for
    [PrhProps.v] *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhLemmas.

(** Each iteration of a chain is one the model allows. *)
Lemma chain_iter G : forall its S a fin it, chain G S a its fin -> In it its -> iter_ok G it.
Proof.
  induction its as [|it0 its IH]; simpl; intros S a fin it H Hin; [contradiction|].
  destruct H as (E1 & E2 & Hok & Hr). destruct Hin as [<- | Hin]; auto.
  destruct (i_r it0) eqn:Er; try (destruct Hr as [-> _]; contradiction).
  eapply IH; eauto.
Qed.

(** Phase A that hands a state to the parser: only the read. *)
Lemma pa_inr G S e S2 : pa G S e (inr S2) ->
  exists S1 n nb e0,
    ((~ full S /\ e0 = [] /\ S1 = S) \/
     (full S /\ alloc_ok S S1 /\ e0 = [EvAlloc NGX_OK (b_ptr (s_buf S1))])) /\
    read_ok S1 n nb S2 /\ n <> NGX_AGAIN /\ n <> NGX_ERROR /\ e = e0 ++ [EvRead n nb].
Proof.
  intro H. inversion H as [| |S' S1 e0 n nb S2' Hpre Hrd Heq]; subst.
  match goal with Heq : (if _ then _ else _) = inr _ |- _ =>
  destruct (n =? NGX_AGAIN) eqn:E1; [discriminate|];
  destruct (n =? NGX_ERROR) eqn:E2; [discriminate|];
  injection Heq as <- end.
  exists S1, n, nb, e0. split; [auto|]. split; [auto|]. split; [apply Z.eqb_neq; auto|]. split; [apply Z.eqb_neq; auto|]. reflexivity.
Qed.

(** Phase A that ends the iteration does not go on to another. *)
Lemma pa_inl G S e r : pa G S e (inl r) -> forall a S', r <> RNext a S'.
Proof.
  intros H a S' ->. inversion H; subst.
  destruct (n =? NGX_AGAIN); [discriminate|]. destruct (n =? NGX_ERROR); discriminate.
Qed.

Lemma mid_eq (G : gl) (S : rs) (a : bool) (e1 : list ev) (S2 : rs) :
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  s_cnt S2 = s_cnt S /\ s_rl S2 = s_rl S.
Proof.
  destruct a; [| intros [_ ->]; auto].
  intro H. destruct (pa_inr _ _ _ _ H) as (S1 & n & nb & e0 & Hpre & Hr & _ & _ & _).
  destruct Hr as (_ & _ & _ & _ & _ & _ & _ & R1 & R2 & _).
  destruct Hpre as [(_ & _ & ->) | (_ & A & _)]; [rewrite R1, R2; auto|].
  destruct A as (_ & _ & _ & _ & A1 & A2 & _). rewrite R1, R2; auto.
Qed.

Definition elc (o : option el) : Z := match o with Some _ => 1 | None => 0 end.

Lemma pb_cnt G S e el r : pb G S e el r -> forall a S', r = RNext a S' ->
  s_cnt S' = s_cnt S + elc el.
Proof.
  intro H; inversion H; subst; intros a0 S' Er; try discriminate.
  - injection Er as _ <-. simpl. lia.
  - match goal with Hm : context [find_val G ?x ?y] |- _ => revert Hm end.
    match goal with |- context [find_val G ?x ?y] => destruct (find_val G x y) end; intro Hm.
    all: try (rewrite Hm in Er; injection Er as _ <-; simpl; lia).
    destruct Hm as (off & f & _ & [-> | (S1 & (els0' & nx & H' & C & -> & _) & ->)]); [discriminate|].
    injection Er as _ <-. simpl. lia.
  - injection Er as _ <-. simpl. lia.
Qed.

Lemma iter_cnt G it a S' : iter_ok G it -> i_r it = RNext a S' ->
  s_cnt S' = s_cnt (i_S it) + elc (i_el it).
Proof.
  destruct it as [S b e1 [S2|] e2 el r]; unfold iter_ok; simpl.
  - intros [Ha Hb] ->. destruct (mid_eq _ _ _ _ _ Ha) as [E _].
    rewrite (pb_cnt _ _ _ _ _ Hb a S' eq_refl). lia.
  - intros (_ & Hp & _) ->. exfalso. exact (pa_inl _ _ _ _ Hp a S' eq_refl).
Qed.

(** The invariant with the count set to 0: [sinv] bounds the count only
    by its C type, which the chain does not track. *)
Lemma sinv_cnt0 S : sinv S -> sinv (set_cnt 0 S).
Proof.
  intros (H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15).
  unfold sinv. cbn [set_cnt s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els].
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9
    (conj H10 (conj H11 (conj H12 (conj _ (conj H14 H15)))))))))))))).
  rep_lia.
Qed.

Lemma alloc_ok_cnt0 S S' : alloc_ok S S' -> alloc_ok (set_cnt 0 S) (set_cnt 0 S').
Proof.
  intros (Q1&Q2&Q3&Q4&E1&E2&E3&E4&E5&E6&E7&Erc&A).
  exact (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj E1 (conj eq_refl (conj E3 (conj E4 (conj E5
    (conj E6 (conj E7 (conj Erc A)))))))))))).
Qed.

Lemma read_ok_cnt0 S n nb S' : read_ok S n nb S' -> read_ok (set_cnt 0 S) n nb (set_cnt 0 S').
Proof.
  intros (R1&R2&R3&R4&R5&R6&R7&R8&R9&R10&R11&R12&R13&R14&R).
  refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj eq_refl
    (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 _)))))))))))))).
  cbn [set_cnt s_buf]. destruct (b_pos (s_buf S) <? b_last (s_buf S)); auto.
  destruct R as (? & ? & ->). auto.
Qed.

Definition J (S : rs) (a : bool) : Prop := sinv (set_cnt 0 S) /\ (a = false -> 0 < b_last (s_buf S)).

Lemma mid_J (G : gl) (S : rs) (a : bool) (e1 : list ev) (S2 : rs) : J S a ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  sinv (set_cnt 0 S2) /\ 0 < b_last (s_buf S2).
Proof.
  intros [Hs Hl]. destruct a; [| intros [_ ->]; auto].
  intro H. destruct (pa_inr _ _ _ _ H) as (S1 & n & nb & e0 & Hpre & Hr & Hn1 & Hn2 & _).
  assert (Hs1 : sinv (set_cnt 0 S1)).
  { destruct Hpre as [(_ & _ & ->) | (Hf & A & _)]; auto.
    apply (sinv_alloc (set_cnt 0 S) (set_cnt 0 S1) Hs Hf (alloc_ok_cnt0 _ _ A)). }
  exact (sinv_read _ _ _ _ Hs1 (read_ok_cnt0 _ _ _ _ Hr) Hn1 Hn2).
Qed.

Lemma po_cnt0 S : parse_of (set_cnt 0 S) = parse_of S.
Proof. reflexivity. Qed.

Lemma pb_J G S e el r : sinv (set_cnt 0 S) -> 0 < b_last (s_buf S) -> pb G S e el r ->
  forall a S', r = RNext a S' -> J S' a.
Proof.
  intros Hs Hl H; inversion H; subst; intros a0 S' Er; try discriminate.
  - (* skip *)
    injection Er as <- <-.
    destruct (sinv_done (set_cnt 0 S) k m1 Hs Hl H0) as [D1 D2].
    split; [exact D1 | intros _; exact D2].
  - (* stored *)
    destruct (sinv_done (set_cnt 0 S) k m1 Hs Hl H0) as [D1 D2].
    destruct (done_facts (set_cnt 0 S) k m1 Hs H0) as (a & b & c & d & Ea & Eb & Ec & Ed & Hab & Hbc & Hdk & Hk & _).
    cbn [set_cnt s_buf] in Hk.
    assert (ST : forall lv E', 0 <= e_klen E' <= Int64.max_unsigned ->
              sinv (set_cnt 0 (stored_state (done_state S k m1) m1 lv E')) /\
              0 < b_last (s_buf (stored_state (done_state S k m1) m1 lv E'))).
    { intros lv' E' HE.
      destruct (sinv_stored (done_state (set_cnt 0 S) k m1) m1 lv' E' D1 eq_refl ltac:(simpl; rep_lia)
                  ltac:(rewrite Eb; simpl; unfold b_last in *; simpl; lia)
                  ltac:(rewrite Ed; simpl; unfold b_last in *; simpl; lia) HE) as [T1 T2].
      split.
      - apply sinv_cnt0 in T1. exact T1.
      - change (0 < b_last (s_buf (stored_state (done_state (set_cnt 0 S) k m1) m1 lv' E'))). rewrite T2. exact D2. }
    assert (HK : forall nx, 0 <= e_klen (elt_of S m1 p q nx) <= Int64.max_unsigned).
    { intro. unfold elt_of. simpl. rewrite Ea, Eb. simpl.
      pose proof (proj1 (proj2 (proj2 (proj2 (proj2 Hs))))) as Hcap. simpl in Hcap.
      pose proof (proj1 (proj2 (proj2 (proj2 Hs)))) as Hlc. simpl in Hlc. unfold b_last in *. rep_lia. }
    match goal with Hm : context [find_val G ?x ?y] |- _ => revert Hm end.
    match goal with |- context [find_val G ?x ?y] => destruct (find_val G x y) end; intro Hm.
    all: try (rewrite Hm in Er; injection Er as <- <-; destruct (ST lv _ (HK Vundef)); split; auto; fail).
    destruct Hm as (off & f & _ & [-> | (S1 & Hst & ->)]); [discriminate|]. injection Er as <- <-.
    destruct (ST lv _ (HK Vundef)) as [T1 T2].
    pose proof Hst as (els0' & nx & H' & C & ES1 & _).
    split; [| intros _; rewrite ES1; exact T2].
    eapply sinv_hstep; [exact T1 | reflexivity | reflexivity | apply h_step_cnt0; exact Hst].
  - (* again *)
    injection Er as <- <-.
    destruct (sinv_again (set_cnt 0 S) m1 Hs Hl H0) as [A1 A2].
    split; [exact A1 | discriminate].
Qed.

(** Every state the parser runs on satisfies [sinv] (but the count bound)
    and has bytes. *)
Lemma chain_mid G : forall its S a fin, chain G S a its fin -> J S a ->
  forall it S2, In it its -> i_mid it = Some S2 -> sinv (set_cnt 0 S2) /\ 0 < b_last (s_buf S2).
Proof.
  induction its as [|it0 its IH]; simpl; intros S a fin H HJ it S2 Hin Hm; [contradiction|].
  destruct H as (E1 & E2 & Hok & Hr).
  destruct it0 as [Si ai e1 [S2'|] e2 el r]; simpl in *; subst Si ai;
    unfold iter_ok in Hok; simpl in Hok.
  - destruct Hok as [Ha Hb]. pose proof (mid_J _ _ _ _ _ HJ Ha) as [M1 M2].
    destruct Hin as [<- | Hin]; [simpl in Hm; injection Hm as <-; auto|].
    destruct r as [a' S' | | ]; try (destruct Hr as [-> _]; contradiction).
    exact (IH S' a' fin Hr (pb_J _ _ _ _ _ M1 M2 Hb a' S' eq_refl) it S2 Hin Hm).
  - destruct Hok as (_ & Hp & _).
    destruct Hin as [<- | Hin]; [discriminate|].
    destruct r as [a' S' | | ]; try (destruct Hr as [-> _]; contradiction).
    exfalso. exact (pa_inl _ _ _ _ Hp a' S' eq_refl).
Qed.

(** A stored element: only [PB_stored]. *)
Lemma pb_some G S e E r : pb G S e (Some E) r ->
  exists k m1 p q lv,
    parse_of S = ODone k m1 /\ skip S m1 = false /\ s_cnt S < c_mx (s_cf S) /\
    p <> nullval /\ q <> nullval /\ E = elt_of S m1 p q Vundef /\
    (match find_val G (e_hash E) (e_lkb E) with
     | Vptr _ _ as hh =>
         exists off f, hh_info (g_hh G) hh = Some (off, f) /\
           (r = RGone \/
            exists S', h_step off (stored_state (done_state S k m1) m1 lv E)
                         (s_els (done_state S k m1)) E S' /\ r = RNext false S')
     | _ => r = RNext false (stored_state (done_state S k m1) m1 lv E)
     end) /\
    e = [EvPush p; EvPnalloc q].
Proof.
  intro H. inversion H; subst.
  match goal with Hk : parse_of _ = ODone ?k ?m1,
                  Hb : pb _ _ ([EvPush ?p; EvPnalloc ?q] ++ _) _ _,
                  Hm : context [stored_state _ _ ?lv _] |- _ =>
    exists k, m1, p, q, lv end.
  repeat (split; [eassumption|]). split; [reflexivity|]. split; [eassumption|].
  rewrite app_nil_r. reflexivity.
Qed.

(** Two results of the parser on one state are one. *)
Ltac po := match goal with
  | H1 : parse_of ?S = _, H2 : parse_of ?S = _ |- _ =>
      rewrite H1 in H2; first [discriminate H2 | injection H2; intros; subst; clear H2] end.

(** No event of the list prints anything ([log_ok] is [True] on it). *)
Ltac noLog He := simpl in He; repeat (destruct He as [<- | He]; [exact I | ]); contradiction.


