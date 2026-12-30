(** * DELTA46: what became of a request at the origin

    A proxy that has the whole response to a request may take the connection
    for the next one.  It does not know whether the origin has read the
    request to its end: nginx may answer before that.  So the end of a
    request at the origin is a thing of its own, and has two forms.

    - [OriginRequestCompleted]: it was read to its end.  A request in the
      form of HTTP/0.9 is at its end with its line, and has no number in
      [s_lives], because no head was read ([Nine]);
    - [OriginRequestAbandoned]: it was not, and it never will be: the
      connection is closed or lingers, the reading failed, or the request was
      refused or cut ([Over]);
    - [OriginRequestOpen]: neither yet.

    [one_end]: of these exactly one holds.  [completed_stays],
    [over_stays], [abandoned_stays]: the first two are for ever.
    [earlier_completed]: whatever the origin does for a request, it has read
    each earlier one to its end.  That an open request comes to one of the
    two ends is not said: it may wait as long as nothing arrives.
    [broken_side]: a request that ends short takes no octet in that step.
    All of [nginx_wide], refusals included.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The caller ended, and not with a request that was read whole. *)
Definition ended_short (c : cst) : Prop := exists e, c_ph c = PEnd e /\ forall w p o, e <> EAcc w p o.
Definition Over (s : st) : Prop := s_shut s = true \/ k_ling (s_ctl s) = true \/ exists o, s_cur s = Some o /\ o_left o = true /\ (k_gone (s_ctl s) = true \/ ended_short (o_c o)).
Definition Nine (s : st) : Prop := exists o v, s_cur s = Some o /\ o_left o = true /\ c_ph (o_c o) = PEnd (E09 v).
Definition OriginRequestCompleted (s : st) (i : nat) : Prop := i < length (s_lives s) \/ i = length (s_lives s) /\ Nine s.
Definition OriginRequestAbandoned (s : st) (i : nat) : Prop := ~ OriginRequestCompleted s i /\ Over s.
Definition OriginRequestOpen (s : st) (i : nat) : Prop := ~ OriginRequestCompleted s i /\ ~ Over s.

Lemma short_dec c : ended_short c \/ ~ ended_short c.
Proof.
  unfold ended_short. destruct (c_ph c) as [| | | | | | |e]; try (right; intros (e & Q & _); discriminate Q). destruct e; try (left; eexists; split; [reflexivity|]; discriminate). right. intros (e & [= <-] & N). exact (N _ _ _ eq_refl).
Qed.
Lemma over_dec s : Over s \/ ~ Over s.
Proof.
  unfold Over. destruct (s_shut s); [auto|]. destruct (k_ling (s_ctl s)); [auto|]. destruct (s_cur s) as [o|]; [|right; intros [X|[X|(o & X & _)]]; discriminate X].
  destruct (o_left o) eqn:L; [|right; intros [X|[X|(o1 & [= <-] & X & _)]]; try discriminate X; congruence]. destruct (k_gone (s_ctl s)) eqn:G; [left; right; right; eauto|].
  destruct (short_dec (o_c o)) as [H|H]; [left; right; right; eauto|right; intros [X|[X|(o1 & [= <-] & _ & [X|X])]]; try discriminate X; auto].
Qed.
Lemma nine_dec s : Nine s \/ ~ Nine s.
Proof.
  unfold Nine. destruct (s_cur s) as [o|]; [|right; intros (o & v & X & _); discriminate X]. destruct (o_left o) eqn:L; [|right; intros (o1 & v & [= <-] & X & _); congruence].
  destruct (c_ph (o_c o)) as [| | | | | | |e] eqn:P; try (right; intros (o1 & v & [= <-] & _ & X); congruence). destruct e; try (right; intros (o1 & v & [= <-] & _ & X); congruence). left. eauto.
Qed.
Lemma completed_dec s i : OriginRequestCompleted s i \/ ~ OriginRequestCompleted s i.
Proof. unfold OriginRequestCompleted. destruct (Nat.lt_trichotomy i (length (s_lives s))) as [L|[L|L]]; [auto|destruct (nine_dec s); [auto|right; intros [X|(_ & X)]; [lia|auto]]|right; intros [X|(X & _)]; lia]. Qed.
(** Exactly one of three. *)
Theorem one_end s i : (OriginRequestCompleted s i /\ ~ OriginRequestAbandoned s i /\ ~ OriginRequestOpen s i) \/ (~ OriginRequestCompleted s i /\ OriginRequestAbandoned s i /\ ~ OriginRequestOpen s i) \/
  (~ OriginRequestCompleted s i /\ ~ OriginRequestAbandoned s i /\ OriginRequestOpen s i).
Proof. unfold OriginRequestAbandoned, OriginRequestOpen. destruct (completed_dec s i), (over_dec s); tauto. Qed.
Lemma nine_over s : Nine s -> Over s.
Proof. intros (o & v & E & L & P). right. right. exists o. do 2 (split; [assumption|]). right. exists (E09 v). split; [exact P|discriminate]. Qed.

Lemma short_stuck cd c c' : ended_short c -> ~ CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd) c c'.
Proof. intros (e & E & _). destruct c as [p q ls tr]. cbn in E. subst p. apply end_stuck. Qed.
Lemma short_whole c : ended_short c -> ~ whole c.
Proof. intros (e & E1 & N) (w & p & o & E2). rewrite E1 in E2. injection E2 as ->. exact (N _ _ _ eq_refl). Qed.
Lemma over_side cd s s' : side cd s s' -> Over s -> Over s' /\ s_lives s' = s_lives s.
Proof.
  intros S O. assert (F : forall k a b, k_ling (final k a b) = k_ling k /\ k_gone (final k a b) = k_gone k) by (intros k a b; unfold final; destruct (k_cnt k =? 1); auto).
  unfold Over in *. destruct S; cbn [s_shut s_ctl s_cur s_lives] in *; destruct O as [O|[O|(o1 & Eo & Lo & O)]]; try discriminate O; try discriminate Eo; try (first [injection Eo as <-|subst cur]; cbn [o_left o_c] in *); try discriminate Lo; subst; try discriminate O;
    try (split; [auto|reflexivity]; fail).
  all: try (match goal with W : at_work _ |- _ => destruct W as ((W1 & W2) & _) end; try congruence).
  all: try (exfalso; congruence).
  all: try (split; [|reflexivity]; right; first [left; rewrite ?(proj1 (F _ _ _)); cbn; exact O|right; eexists; split; [reflexivity|]; cbn [o_left o_c]; split; [exact Lo|]; rewrite ?(proj2 (F _ _ _)); cbn; tauto]; fail).
  all: try (destruct O as [O|O]; [first [discriminate O|congruence]|]; exfalso; first [eapply short_stuck; eassumption|eapply short_whole; eassumption]).
  all: try (split; [|reflexivity]; right; first [left; destruct h; exact O|right; eexists; split; [reflexivity|]; split; [exact Lo|]; destruct h; exact O]).
  all: try (exfalso; destruct O as [O|(e & E1 & _)]; [discriminate O|cbn in E1; discriminate E1]).
  all: (split; [|reflexivity]); right; first [left; rewrite ?(proj1 (F _ _ _)); solve [exact O|destruct O as [O|O]; exact O]|right; eexists; split; [reflexivity|]; cbn [o_left o_c]; split; [reflexivity|]; rewrite ?(proj2 (F _ _ _)); solve [exact O|destruct O as [O|O]; solve [left; exact O|right; exact O]]].
Qed.
Lemma over_answer h b u s s' : answer h b u s s' -> Over s -> Over s' /\ s_lives s' = s_lives s.
Proof. intros A O. destruct A. subst a. unfold Over in *. cbn in *. split; [|reflexivity]. destruct O as [O|[O|(o & [= <-] & O)]]; auto. right. right. eexists. split; [reflexivity|exact O]. Qed.
Lemma nine_side cd s s' : side cd s s' -> Over s -> (Nine s <-> Nine s').
Proof.
  intros S O. assert (Kp : forall s1 s2 h b, s_cur s1 = Some h -> s_cur s2 = Some b -> o_left b = o_left h -> o_c b = o_c h -> (Nine s1 <-> Nine s2)).
  { intros s1 s2 h b E1 E2 L C. unfold Nine. rewrite E1, E2. split; intros (o & v & [= <-] & Lo & P); [exists b, v|exists h, v]; (split; [reflexivity|]); split; congruence. }
  destruct S; try (eapply Kp; [reflexivity|reflexivity|reflexivity|reflexivity]).
  all: try tauto.
  all: try (split; intros (o & v & E1 & L1 & P1); cbn [s_cur] in E1; try discriminate E1; injection E1 as <-; cbn [o_left o_c] in *; first [discriminate L1|discriminate P1|match goal with W : whole _ |- _ => destruct W as (? & ? & ? & W); rewrite P1 in W; discriminate W end|idtac]).
  all: exfalso; unfold Over in O; cbn [s_shut s_ctl s_cur] in O.
  all: try (match goal with W : at_work _ |- _ => destruct W as ((W1 & W2) & _) end).
  all: destruct O as [O|[O|(o1 & Eo & Lo & O)]]; [discriminate O|subst; first [discriminate O|congruence]|try discriminate Eo; injection Eo as <-; cbn [o_c] in O].
  all: destruct O as [O|O]; [subst; first [discriminate O|congruence]|first [eapply short_stuck; eassumption|destruct O as (e & O & _); discriminate O]].
Qed.
Section WIDE.
Variables (cd : code) (base : st -> st -> Prop).
Hypothesis Base : forall s s', base s s' -> side cd s s' \/ exists h b u, answer h b u s s'.
Theorem over_stays s s' : wide cd base s s' -> Over s -> Over s' /\ s_lives s' = s_lives s.
Proof.
  intros [B|L|a b _ Sh _ _ _ ->] O; [destruct (Base _ _ B) as [S|(h & b & u & A)]; [exact (over_side _ _ _ S O)|exact (over_answer _ _ _ _ _ A O)]| |split; [unfold Over in *; cbn; destruct O as [O|O]; [congruence|right; exact O]|reflexivity]].
  split; [|destruct L; reflexivity]. destruct L; unfold Over in *; cbn in *; right; right; eexists; (split; [reflexivity|]); cbn; (split; [reflexivity|]); right.
  - destruct (refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & _ & e & Q & W). exists e. split; [exact Q|]. intros w0 p o ->. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
  - eexists. split; [exact H|discriminate].
Qed.
Lemma nine_wide s s' : wide cd base s s' -> Over s -> (Nine s <-> Nine s').
Proof.
  intros [B|L|a b _ Sh _ _ _ ->] O; [destruct (Base _ _ B) as [S|(h & b & u & A)]; [exact (nine_side _ _ _ S O)|]| |unfold Nine; cbn; tauto].
  - destruct A. subst a. unfold Nine. cbn. split; intros (o & v0 & [= <-] & L & P); do 2 eexists; (split; [reflexivity|]); split; [exact L|exact P|exact L|exact P].
  - destruct L; unfold Nine; cbn; split; intros (o & v0 & [= <-] & L & P); try (do 2 eexists; (split; [reflexivity|]); split; [exact L|exact P]); exfalso; cbn in P; destruct (refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & I & e & Q & W).
    + rewrite P in I. discriminate I.
    + rewrite P in Q. injection Q as <-. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
Qed.
Theorem completed_stays s s' i : wide cd base s s' -> OriginRequestCompleted s i -> OriginRequestCompleted s' i.
Proof.
  intros S [C|(-> & C)]; [left; pose proof (more_len _ _ (on_lives _ _ (wide_onward _ _ Base _ _ S))); lia|]. right. pose proof (nine_over _ C) as O. rewrite (proj2 (over_stays _ _ S O)). split; [reflexivity|]. exact (proj1 (nine_wide _ _ S O) C).
Qed.
Theorem abandoned_stays s s' i : wide cd base s s' -> OriginRequestAbandoned s i -> OriginRequestAbandoned s' i.
Proof. intros S (N & O). destruct (over_stays _ _ S O) as (O' & Q). split; [|exact O']. unfold OriginRequestCompleted in *. rewrite Q. pose proof (nine_wide _ _ S O). tauto. Qed.
End WIDE.
(** The last response of a connection: if it refuses, the request at hand is
    abandoned; if it answers a request of HTTP/0.9, this one was read to its
    end; and of each one behind it nothing will be read. *)
Theorem last_ends cd s s' i : last cd s s' -> length (s_lives s) <= i ->
  OriginRequestAbandoned s' i \/ i = length (s_lives s) /\ Nine s /\ OriginRequestCompleted s' i.
Proof.
  intros L Li. destruct L as [s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r H H1 H2 H3 H4 H5 H6|s v kp bg at0 tb nx out g w t ls E F h b H]; cbn [s_lives] in *.
  - left. destruct (refuses_step _ _ _ _ _ _ H) as (_ & _ & _ & _ & e & Q & W). split.
    + intros [X|(_ & o & v & [= <-] & _ & P)]; [cbn in X; lia|]. cbn in P. rewrite P in Q. injection Q as <-. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
    + right. right. eexists. split; [reflexivity|]. split; [reflexivity|]. right. exists e. split; [exact Q|]. intros w0 p o ->. cbn in W. destruct W as [W|[W|(w1 & W)]]; discriminate W.
  - assert (N : forall x y k E1, Nine (N (Some (Obj s false true x y false false bg at0 tb)) nx out false g w t k ls E1 F)) by (intros; do 2 eexists; split; [reflexivity|]; split; [reflexivity|exact H]).
    destruct (Nat.eq_dec i (length ls)) as [->|Ne]; [right|left].
    + split; [reflexivity|]. split; [do 2 eexists; split; [reflexivity|]; split; [reflexivity|exact H]|]. right. split; [reflexivity|]. do 2 eexists. split; [reflexivity|]. split; [reflexivity|exact H].
    + split; [intros [X|(X & _)]; cbn in X; lia|]. apply nine_over. do 2 eexists. split; [reflexivity|]. split; [reflexivity|exact H].
Qed.
(** Whatever the origin does for a request, it has read each earlier one to
    its end. *)
Theorem earlier_completed s i : i < now s -> OriginRequestCompleted s i.
Proof. unfold now, OriginRequestCompleted. destruct (s_cur s) as [o|]; [destruct (o_left o)|]; left; lia. Qed.

(** ** Where a request that ended short had stood *)
Definition Broken (s : st) : Prop := exists o, s_cur s = Some o /\ o_left o = true /\ ended_short (o_c o).
Lemma starts_line cd nx s d : Starts cd nx s d -> exists c, c_ph s = PLine c.
Proof. intros S. destruct S; eexists; reflexivity. Qed.
Lemma short_got cd c c' : CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd) c c' -> ended_short c' -> got (c_ph c') = got (c_ph c).
Proof. intros S (e & P & N). destruct S; cbn in P; try discriminate P; try reflexivity. exfalso. unfold body_of in P. repeat (match type of P with context [match ?x with _ => _ end] => destruct x end); try discriminate P; injection P as <-; exact (N _ _ _ eq_refl). Qed.
(** The step on which a request ends short, and each step behind it, reads
    nothing for it.  So its octets are those that it had while it was read. *)
Theorem broken_side cd s s' : side cd s s' -> Broken s' -> s_got s' = s_got s /\ s_lives s' = s_lives s /\ exists o o', s_cur s = Some o /\ s_cur s' = Some o' /\ o_left o = true /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o.
Proof.
  intros S (o' & E' & L' & Sh). destruct S; cbn [s_cur s_got s_lives] in *; try discriminate E'; first [injection E' as <-|idtac]; cbn [o_left o_c] in *; subst; try discriminate.
  all: try (do 2 (split; [reflexivity|]); do 2 eexists; (split; [first [reflexivity|eassumption]|]); (split; [first [reflexivity|eassumption]|]); auto; fail).
  - destruct (starts_line _ _ _ _ H) as (c & P). destruct Sh as (e & P' & _). congruence.
  - pose proof (short_got _ _ _ H Sh) as G. rewrite H1 in G. rewrite <- app_nil_r in G. apply app_inv_head in G. subst d. rewrite app_nil_r. do 2 (split; [reflexivity|]). do 2 eexists. do 2 (split; [reflexivity|]). auto.
  - destruct Sh as (e & P & N). unfold by_length in *. rewrite P in *. destruct e; try contradiction. exfalso. exact (N _ _ _ eq_refl).
Qed.
(** The body is read behind the handler, and there by its length. *)
Lemma phase_of cd s : origin_run cd s -> forall o, s_cur s = Some o -> match c_ph (o_c o) with PChunk _ => False | PLen _ => o_hand o = true | _ => True end.
Proof.
  induction 1 as [|s s' _ IH S]; [discriminate|]. destruct S as [S|h b m r S _ _ _].
  2: { destruct S. subst a. intros o1 [= <-]. exact (IH _ eq_refl). }
  intros o1 E1. destruct S; cbn [s_cur] in *; try discriminate E1; try (injection E1 as <-); cbn [o_c o_hand] in *; try exact (IH _ eq_refl); try exact (IH _ E1).
  - destruct (starts_line _ _ _ _ H) as (c & ->). exact Logic.I.
  - specialize (IH _ eq_refl). cbn [o_c o_hand] in IH. destruct H; cbn [c_ph] in *; try exact Logic.I; try contradiction; try discriminate IH. exfalso. exact (H0 _ _ eq_refl).
  - unfold by_length in *. destruct (c_ph s') as [| | | | | | |]; auto.
  - unfold by_length in *. destruct (c_ph s') as [| | | | | | |]; auto.
Qed.
