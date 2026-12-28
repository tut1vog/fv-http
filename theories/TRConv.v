(** * SD-TR: what a changed response tells its reader (TR52)

    HCC-X has a rule for how a response may be written on
    ([UConvR4.fwd1r3], with V-C13), and calls every other way a conflict
    ([ConvR]).  A rule that is broken is not yet an error of
    communication.  Here is one that does not name the rule.

    The reader of a response can ask it questions ([ask]): what kind of
    response it is, its status, its content, what a field says, what a
    trailer field says.  A response that was written on for the reader is
    [Misinformed] if to some question that is his to ask ([his]) it gives
    an answer that the response of the origin does not give.

    What is not an error is said by three lists and nothing else:
    - fields that belong to one connection, or that every gateway writes
      for itself, are not his to ask for ([his]; RFC 9110 §7.6.1, [e2e_r]);
    - trailer fields may be left out as a whole (RFC 9110 §6.5.1);
    - V-C13: Host, Max-Forwards and Proxy-Authorization say nothing in a
      response; there may be no answer in place of one, but not another
      answer ([excused], [three_only]).

    - [misinformed_iff]: for two known responses, HCC-X's rule is broken
      if and only if the reader is misinformed.  So the rule is neither
      too strong nor too weak for this error.
    - [convr_told]: a [ConvR] of the two-hop judge is a relayed response
      whose reader is misinformed, or one whose upstream response is not
      known to be a response at all.
    - [unknown_convr]: the second case is a conflict by the rule and no
      error that the observation shows: there the unknown is taken for
      wrong. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RHop4 Bytes Spec XOne XOneView XOneH1B XTwo.
From FvHttp Require SFinal SNField HFField RField5 UConvR UConvR4 UConvR5 TRVerdict.
Import ListNotations.
Set Default Goal Selector "!".

Inductive ask := Kind | Status | Content | Field (n : bytes) | Trailer (n : bytes).
Inductive answer := Is (k : role1) | Says (b : bytes) | Lists (l : list bytes) (none : bool).
(** A list field is heard as its members, any other one as its lines. *)
Definition hears (n : bytes) (fs : list field) : answer :=
  if SNField.memb n HFField.std_lists
  then Lists (list_elems (field_values n fs)) (if SNField.memb n SNField.presence_lists then is_nil_list (field_values n fs) else false)
  else Lists (field_values n fs) false.
Definition reply (v : view1) (q : ask) : option answer :=
  match q with
  | Kind => Some (Is (vrole v)) | Status => option_map Says (vm v) | Content => option_map Says (vc v)
  | Field n => option_map (hears n) (vf v) | Trailer n => option_map (hears n) (vtr v) end.
(** [a]: the origin's response; [b]: the one that the reader gets. *)
Definition his (a : view1) (q : ask) : Prop :=
  match q with Field n => forall f, vf a = Some f -> UConvR.e2e_r (RField5.opts_of f) n = true | Trailer n => UConvR.e2e_r [] n = true | _ => True end.
Definition excused (b : view1) (q : ask) : Prop :=
  match q with
  | Field n => UConvR4.reqonly n = true /\ exists g, vf b = Some g /\ field_values n g = []
  | Trailer n => vtr b = Some [] \/ (UConvR4.reqonly n = true /\ exists g, vtr b = Some g /\ field_values n g = [])
  | _ => False end.
Definition Misinformed (a b : view1) : Prop := exists q x y, his a q /\ reply a q = Some x /\ reply b q = Some y /\ x <> y /\ ~ excused b q.

(** ** It is HCC-X's rule *)
Lemma hears_keep n f g : SNField.FKeep n f g <-> hears n f = hears n g.
Proof.
  unfold SNField.FKeep, hears. destruct (SNField.memb n HFField.std_lists); [|split; [intros ->; reflexivity|intros E; injection E; congruence]].
  destruct (SNField.memb n SNField.presence_lists); split.
  - intros [E P]. now rewrite E, (P eq_refl).
  - intros E. injection E as E1 E2. split; [congruence|intros _; congruence].
  - intros [E _]. now rewrite E.
  - intros E. injection E as E1. split; [congruence|discriminate].
Qed.
Lemma answer_dec (x y : answer) : {x = y} + {x <> y}.
Proof. decide equality; try apply Bool.bool_dec; try apply (list_eq_dec (list_eq_dec Byte.byte_eq_dec)); try apply (list_eq_dec Byte.byte_eq_dec); decide equality. Defined.
Definition names (fs : list field) : list bytes := map (fun f => lower (fst f)) fs.
Lemma unnamed n fs : ~ In n (names fs) -> field_values n fs = [].
Proof.
  intros N. unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. cbn in N. destruct (bytes_eqb (lower (fst f)) n) eqn:E; [apply bytes_eqb_eq in E; tauto|]. apply IH. tauto.
Qed.
Lemma empty_dec n g : {field_values n g = []} + {field_values n g <> []}.
Proof. destruct (field_values n g); [now left|right; discriminate]. Qed.
(** A section is kept, or there is a field to show that it is not. *)
Lemma kept_or opts f g : UConvR4.fkept_r3 opts f g \/ exists n, UConvR.e2e_r opts n = true /\ hears n f <> hears n g /\ ~ (UConvR4.reqonly n = true /\ field_values n g = []).
Proof.
  set (bad n := UConvR.e2e_r opts n = true /\ hears n f <> hears n g /\ ~ (UConvR4.reqonly n = true /\ field_values n g = [])).
  assert (Dc : forall n, bad n \/ ~ bad n).
  { intros n. unfold bad. destruct (UConvR.e2e_r opts n); [|right; intros [X _]; discriminate X]. destruct (answer_dec (hears n f) (hears n g)); [right; tauto|].
    destruct (UConvR4.reqonly n); [destruct (empty_dec n g)|]; [right; tauto|left; tauto|left; split; [reflexivity|split; [assumption|intros [X _]; discriminate X]]]. }
  assert (S : (exists n, In n (names f ++ names g) /\ bad n) \/ forall n, In n (names f ++ names g) -> ~ bad n).
  { induction (names f ++ names g) as [|n l IH]; [right; intros n []|]. destruct (Dc n) as [B|B]; [left; exists n; split; [now left|exact B]|]. destruct IH as [(m & I & M)|IH]; [left; exists m; split; [now right|exact M]|].
    right. intros m [<-|I]; auto. }
  destruct S as [(n & _ & B)|S]; [right; exists n; exact B|left]. intros n E. destruct (answer_dec (hears n f) (hears n g)) as [K|K]; [right; now apply hears_keep|].
  destruct (in_dec (list_eq_dec Byte.byte_eq_dec) n (names f ++ names g)) as [I|I].
  - destruct (UConvR4.reqonly n) eqn:R; [destruct (empty_dec n g) as [Z|Z]; [left; auto|]|]; exfalso; apply (S n I); (split; [exact E|split; [exact K|rewrite ?R]]); [tauto|intros [X _]; congruence].
  - exfalso. apply K. rewrite in_app_iff in I. unfold hears. now rewrite (unnamed n f), (unnamed n g) by tauto.
Qed.
(** By the rule, an answer that differs is an excused one. *)
Lemma kept_told a b : UConvR4.fwd1r3 a b -> forall q x y, his a q -> reply a q = Some x -> reply b q = Some y -> x <> y -> excused b q.
Proof.
  intros (K1 & K2 & _ & K4 & K5 & K6) q x y H Ex Ey D. destruct q as [| | |n|n]; cbn [his reply excused] in *.
  - congruence.
  - destruct (vm a) as [u|]; [|discriminate Ex]. destruct (vm b) as [v|]; [|discriminate Ey]. injection Ex as <-. injection Ey as <-. apply D. f_equal. exact (K2 _ _ eq_refl eq_refl).
  - destruct (vc a) as [u|]; [|discriminate Ex]. destruct (vc b) as [v|]; [|discriminate Ey]. injection Ex as <-. injection Ey as <-. apply D. f_equal. exact (K5 _ _ eq_refl eq_refl).
  - destruct (vf a) as [f|]; [|discriminate Ex]. destruct (vf b) as [g|]; [|discriminate Ey]. injection Ex as <-. injection Ey as <-. destruct (K4 _ _ eq_refl eq_refl n (H _ eq_refl)) as [[R Z]|K]; [eauto|]. destruct D. now apply hears_keep.
  - destruct (vtr a) as [f|]; [|discriminate Ex]. destruct (vtr b) as [g|]; [|discriminate Ey]. injection Ex as <-. injection Ey as <-. destruct (K6 _ _ eq_refl eq_refl) as [->|K]; [now left|]. destruct (K n H) as [[R Z]|K']; [right; eauto|]. destruct D. now apply hears_keep.
Qed.
Theorem misinformed_iff a b : vt a = None -> (~ UConvR4.fwd1r3 a b <-> Misinformed a b).
Proof.
  intros T. split.
  - intros N. destruct (answer_dec (Is (vrole a)) (Is (vrole b))) as [K|K]; [|exists Kind; do 2 eexists; repeat split; [exact K|intros []]]. injection K as K.
    assert (Ag : forall (x y : option bytes), agree eq x y \/ exists u v, x = Some u /\ y = Some v /\ Says u <> Says v).
    { intros [u|] [v|]; try (left; intros ? ? E F; discriminate). destruct (list_eq_dec Byte.byte_eq_dec u v) as [->|D]; [left; intros ? ? E F; congruence|right; exists u, v; repeat split; congruence]. }
    destruct (Ag (vm a) (vm b)) as [M|(u & v & Eu & Ev & D)]; [|exists Status, (Says u), (Says v); cbn; rewrite Eu, Ev; repeat split; [exact D|intros []]].
    destruct (Ag (vc a) (vc b)) as [C|(u & v & Eu & Ev & D)]; [|exists Content, (Says u), (Says v); cbn; rewrite Eu, Ev; repeat split; [exact D|intros []]].
    assert (F : agree (fun f g => UConvR4.fkept_r3 (RField5.opts_of f) f g) (vf a) (vf b) \/ Misinformed a b).
    { destruct (vf a) as [f|] eqn:Ef; [|left; intros ? ? X; discriminate X]. destruct (vf b) as [g|] eqn:Eg; [|left; intros ? ? _ X; discriminate X].
      destruct (kept_or (RField5.opts_of f) f g) as [Q|(n & E & D & X)]; [left; intros ? ? [= <-] [= <-]; exact Q|]. right. exists (Field n), (hears n f), (hears n g). cbn. rewrite Ef, Eg. repeat split; [intros f' [= <-]; exact E|exact D|].
      intros (R & g' & [= <-] & Z). exact (X (conj R Z)). }
    destruct F as [F|F]; [|exact F].
    assert (R : agree (fun f g => g = [] \/ UConvR4.fkept_r3 [] f g) (vtr a) (vtr b) \/ Misinformed a b).
    { destruct (vtr a) as [f|] eqn:Ef; [|left; intros ? ? X; discriminate X]. destruct (vtr b) as [g|] eqn:Eg; [|left; intros ? ? _ X; discriminate X].
      destruct g as [|g0 g]; [left; intros ? ? _ [= <-]; now left|]. destruct (kept_or [] f (g0 :: g)) as [Q|(n & E & D & X)]; [left; intros ? ? [= <-] [= <-]; now right|]. right. exists (Trailer n), (hears n f), (hears n (g0 :: g)). cbn [his reply excused]. rewrite Ef, Eg.
      repeat split; [exact E|exact D|]. intros [Y|(R & g' & [= <-] & Z)]; [discriminate Y|exact (X (conj R Z))]. }
    destruct R as [R|R]; [|exact R]. destruct N. split; [exact K|]. split; [exact M|]. split; [rewrite T; intros ? ? X; discriminate X|]. auto.
  - intros (q & x & y & H & Ex & Ey & D & X) K. exact (X (kept_told _ _ K _ _ _ H Ex Ey D)).
Qed.
(** V-C13 for one name: as it was, or not there. *)
Theorem three_only a b n f g : In n TRVerdict.three -> vf a = Some f -> vf b = Some g -> SNField.memb n (RField5.opts_of f) = false -> ~ Misinformed a b ->
  field_values n g = [] \/ field_values n g = field_values n f.
Proof.
  intros I Ef Eg Nc M. destruct (empty_dec n g) as [Z|Z]; [now left|right]. destruct (answer_dec (hears n f) (hears n g)) as [K|K].
  - cbn in I. destruct I as [<-|[<-|[<-|[]]]]; unfold hears in K; match type of K with context [SNField.memb ?n HFField.std_lists] => replace (SNField.memb n HFField.std_lists) with false in K by (vm_compute; reflexivity) end; injection K; congruence.
  - destruct M. exists (Field n), (hears n f), (hears n g). cbn. rewrite Ef, Eg. split; [|split; [reflexivity|split; [reflexivity|split; [exact K|intros (_ & g' & [= <-] & E); exact (Z E)]]]].
    intros f' [= <-]. unfold UConvR.e2e_r. rewrite Nc. cbn in I. destruct I as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
Qed.

(** ** The conflict of the two-hop judge *)
Definition Unheard (x : hv) : Prop := v1of x = None.
Theorem convr_told (t : two (@obs view1) hobs) : (forall x v, In x (r (rsp (ob UConvR5.J21r t))) -> v1of (rv x) = Some v -> vt v = None) ->
  (ConvR UConvR5.J21r t <-> exists y i x, In y (w (rsp (oa UConvR5.J21r t))) /\ In (wi y, Relayed i) (fr t) /\ In x (r (rsp (ob UConvR5.J21r t))) /\ rs x = Some i /\
    (Unheard (rv x) \/ exists a, v1of (rv x) = Some a /\ Misinformed a (wv y))).
Proof.
  intros Pl. unfold ConvR. split.
  - intros (y & i & x & Iy & Ir & Ix & Sx & N). exists y, i, x. repeat (split; [assumption|]). unfold Unheard. destruct (v1of (rv x)) as [a|] eqn:E; [right|now left]. exists a. split; [reflexivity|]. apply (misinformed_iff _ _ (Pl _ _ Ix E)).
    intros K. apply N. exists a, (wv y). auto.
  - intros (y & i & x & Iy & Ir & Ix & Sx & H). exists y, i, x. repeat (split; [assumption|]). intros (a & b & Ea & Eb & K). injection Eb as <-. destruct H as [H|(a' & Ea' & M)]; [unfold Unheard in H; congruence|].
    rewrite Ea in Ea'. injection Ea' as <-. now apply (misinformed_iff _ _ (Pl _ _ Ix Ea)) in M.
Qed.
(** Nothing is known of the upstream response, and it is a conflict. *)
Definition dark : hv := HV None None None None None None None None None None.
Definition in_the_dark : two (@obs view1) hobs :=
  Two (Obs (Dir [] [] true true) (Dir [Wr (0, 0) (Some 0) UConvR5.none_f] [] true true) [] [] [] [] External External)
      (HObs (BDir [] [] None true true) (BDir [((0, 5), Some 0, dark)] [((0, 5), Some 0, dark)] None true true) [] [] [] [] [] External External false)
      [(0, 0)] true [] [((0, 0), Relayed (0, 0))] true [] [].
Theorem unknown_convr : ConvR UConvR5.J21r in_the_dark /\ forall y i x a, In y (w (rsp (oa UConvR5.J21r in_the_dark))) -> In (wi y, Relayed i) (fr in_the_dark) ->
  In x (r (rsp (ob UConvR5.J21r in_the_dark))) -> rs x = Some i -> v1of (rv x) = Some a -> ~ Misinformed a (wv y).
Proof.
  split.
  - exists (Wr (0, 0) (Some 0) UConvR5.none_f), (0, 0), (Rd 0 (Some 0) (Some (0, 0)) dark). split; [now left|]. split; [now left|]. split; [vm_compute; now left|]. split; [reflexivity|]. intros (a & b & E & _). discriminate E.
  - intros y i x a _ _ Ix _ E. vm_compute in Ix. destruct Ix as [<-|[]]. discriminate E.
Qed.
