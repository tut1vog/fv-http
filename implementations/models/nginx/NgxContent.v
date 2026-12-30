(** * DELTA62: octets of the message, octets of the content

    With chunked coding the octets that carry a body are not the body.  Here
    the two are kept apart, from the octets alone:

    - [tick], [after], [marks]: the chunked coding as nginx reads it, one
      octet at a time.  Each octet has a mark: content, or framing;
    - [WireBytes], [ContentBytes], [ContentOrigin]: the octets of a stretch
      of a message, its content, and the place of each octet of the content.
      The content is the octets at these places ([content_at]), in order
      ([origin_sorted]), and cutting the stretch cuts all three ([content_app]);
    - [reads_star]: the reader of nginx, whatever the pieces it reads and the
      buffers it uses, has taken the content of the octets that it passed, and
      the body ends for it where it ends by [after];
    - [received_split]: at each moment the places of the content that came are
      those that were taken and those that wait; content that did not come has
      no place at all;
    - a body with a length is the other case: there each octet is content
      ([plain_content]).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Sorted.
From NginxFV Require SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module CK := NginxFV.SpecChunked.
Local Abbreviation blen := PL.blen.

(** ** One octet *)
(** Where the decoder is.  [DRun q sz] has the state as a call finds it: with
    [CData] there is content to come, [sz] octets of it. *)
Inductive dst := DRun (q : CK.cst) (sz : Z) | DFin | DBad.
Definition d0 : dst := DRun CK.CStart 0.
Definition tick (d : dst) (c : Z) : dst * bool :=
  match d with
  | DRun CK.CData sz => (DRun (CK.adjust CK.CData (sz - 1)) (sz - 1), true)
  | DRun q sz => (match CK.step false q sz c with CK.RCont q' sz' => DRun q' sz' | CK.RData => DRun q sz | CK.RDone => DFin | CK.RInval => DBad end, false)
  | _ => (d, false) end.
Fixpoint after (d : dst) (l : list Z) : dst := match l with [] => d | c :: l => after (fst (tick d c)) l end.
Fixpoint marks (d : dst) (l : list Z) : list bool := match l with [] => [] | c :: l => snd (tick d c) :: marks (fst (tick d c)) l end.
Lemma after_app a b : forall d, after d (a ++ b) = after (after d a) b. Proof. induction a as [|c a IH]; intros d; [reflexivity|apply IH]. Qed.
Lemma marks_app a b : forall d, marks d (a ++ b) = marks d a ++ marks (after d a) b. Proof. induction a as [|c a IH]; intros d; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Lemma marks_len l : forall d, length (marks d l) = length l. Proof. induction l as [|c l IH]; intros d; [reflexivity|]. cbn. f_equal. apply IH. Qed.

(** ** The marked octets and their places *)
Fixpoint picks (m : list bool) (l : list Z) : list Z := match m, l with b :: m, c :: l => if b then c :: picks m l else picks m l | _, _ => [] end.
Fixpoint spots (at_ : Z) (m : list bool) : list Z := match m with [] => [] | b :: m => if b then at_ :: spots (at_ + 1) m else spots (at_ + 1) m end.
Lemma picks_app m m' : forall l l', length m = length l -> picks (m ++ m') (l ++ l') = picks m l ++ picks m' l'.
Proof. induction m as [|b m IH]; intros [|c l] l' E; try discriminate E; [reflexivity|]. cbn. injection E as E. rewrite (IH _ _ E). destruct b; reflexivity. Qed.
Lemma spots_app m m' : forall a, spots a (m ++ m') = spots a m ++ spots (a + Z.of_nat (length m)) m'.
Proof. induction m as [|b m IH]; intros a; cbn [app spots length]; [rewrite Z.add_0_r; reflexivity|]. rewrite IH. replace (a + 1 + Z.of_nat (length m)) with (a + Z.of_nat (S (length m))) by lia. destruct b; reflexivity. Qed.
Lemma spots_in m : forall a z, In z (spots a m) -> a <= z < a + Z.of_nat (length m).
Proof. induction m as [|b m IH]; intros a z I; cbn [spots length] in *; [destruct I|]. destruct b; [destruct I as [<-|I]; [lia|]|]; specialize (IH _ _ I); lia. Qed.
Lemma spots_sorted m : forall a, StronglySorted Z.lt (spots a m).
Proof. induction m as [|b m IH]; intros a; cbn [spots]; [constructor|]. destruct b; [|apply IH]. constructor; [apply IH|]. apply Forall_forall. intros z I. apply spots_in in I. lia. Qed.
Lemma spots_picks l : forall m a (W : list Z), 0 <= a -> length m = length l -> (forall i, (i < length l)%nat -> nth (Z.to_nat a + i) W 0 = nth i l 0) -> map (fun z => nth (Z.to_nat z) W 0) (spots a m) = picks m l.
Proof.
  induction l as [|c l IH]; intros [|b m] a W A E H; try discriminate E; [reflexivity|]. injection E as E. cbn [spots picks]. assert (R : map (fun z => nth (Z.to_nat z) W 0) (spots (a + 1) m) = picks m l).
  { apply IH; [lia|exact E|]. intros i Hi. replace (Z.to_nat (a + 1) + i)%nat with (Z.to_nat a + S i)%nat by lia. rewrite (H (S i)); [reflexivity|cbn; lia]. }
  destruct b; [|exact R]. cbn [map]. rewrite R. f_equal. rewrite <- (Nat.add_0_r (Z.to_nat a)), (H 0%nat); [reflexivity|cbn; lia].
Qed.

(** Behind the end nothing is content. *)
Lemma after_end_marks l : marks DFin l = repeat false (length l). Proof. induction l as [|c l IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
Lemma picks_false n : forall l, picks (repeat false n) l = []. Proof. induction n as [|n IH]; intros [|c l]; try reflexivity. apply IH. Qed.
Lemma spots_false n : forall a z, ~ In z (spots a (repeat false n)). Proof. induction n as [|n IH]; intros a z; [exact (fun H => H)|apply IH]. Qed.

(** ** A stretch of a message *)
(** The octets from [a] to [b] of [W]. *)
Definition WireBytes (W : list Z) (a b : Z) : list Z := BSC.seg W a b.
Definition ContentBytes (d : dst) (W : list Z) (a b : Z) : list Z := picks (marks d (WireBytes W a b)) (WireBytes W a b).
Definition ContentOrigin (d : dst) (W : list Z) (a b : Z) : list Z := spots a (marks d (WireBytes W a b)).
Lemma wire_len W a b : 0 <= a <= b -> b <= blen W -> length (WireBytes W a b) = Z.to_nat (b - a).
Proof. unfold WireBytes, BSC.seg, PL.blen. intros A B. rewrite length_firstn, length_skipn. lia. Qed.
Lemma wire_app W a b c : 0 <= a <= b -> b <= c -> WireBytes W a c = WireBytes W a b ++ WireBytes W b c.
Proof.
  intros A B. unfold WireBytes, BSC.seg. replace (Z.to_nat (c - a)) with (Z.to_nat (b - a) + Z.to_nat (c - b))%nat by lia. assert (E : skipn (Z.to_nat b) W = skipn (Z.to_nat (b - a)) (skipn (Z.to_nat a) W)) by (rewrite skipn_skipn; f_equal; lia).
  rewrite E. clear E. set (l := skipn (Z.to_nat a) W). clearbody l. generalize (Z.to_nat (c - b)) (Z.to_nat (b - a)). clear. intros m n. revert n m. intros n m. revert l. induction n as [|n IH]; intros [|x l]; try reflexivity; [cbn; rewrite !firstn_nil; reflexivity|]. cbn. f_equal. apply IH.
Qed.
Lemma wire_grow W r a b : 0 <= a <= b -> b <= blen W -> WireBytes (W ++ r) a b = WireBytes W a b.
Proof. unfold WireBytes, BSC.seg, PL.blen. intros A B. rewrite skipn_app, firstn_app, length_skipn. replace (Z.to_nat (b - a) - (length W - Z.to_nat a))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.
Lemma wire_none W a : WireBytes W a a = []. Proof. unfold WireBytes, BSC.seg. rewrite Z.sub_diag. reflexivity. Qed.
Theorem content_app d W a b c : 0 <= a <= b -> b <= c -> b <= blen W ->
  let e := after d (WireBytes W a b) in after d (WireBytes W a c) = after e (WireBytes W b c) /\
  ContentBytes d W a c = ContentBytes d W a b ++ ContentBytes e W b c /\ ContentOrigin d W a c = ContentOrigin d W a b ++ ContentOrigin e W b c.
Proof.
  intros A B C e. unfold ContentBytes, ContentOrigin. rewrite (wire_app W a b c A B), marks_app, after_app. split; [reflexivity|]. split; [apply picks_app, marks_len|]. rewrite spots_app, marks_len, wire_len by assumption. do 2 f_equal. lia.
Qed.
Lemma content_grow d W r a b : 0 <= a <= b -> b <= blen W -> ContentBytes d (W ++ r) a b = ContentBytes d W a b /\ ContentOrigin d (W ++ r) a b = ContentOrigin d W a b.
Proof. intros A B. unfold ContentBytes, ContentOrigin. rewrite wire_grow by assumption. auto. Qed.
Theorem content_at d W a b : 0 <= a <= b -> b <= blen W -> ContentBytes d W a b = map (fun z => nth (Z.to_nat z) W 0) (ContentOrigin d W a b).
Proof.
  intros A B. symmetry. apply spots_picks; [lia|apply marks_len|]. rewrite (wire_len _ _ _ A B). intros i Hi. unfold WireBytes, BSC.seg. rewrite nth_firstn, nth_skipn. replace (i <? Z.to_nat (b - a))%nat with true by (symmetry; apply Nat.ltb_lt; exact Hi). reflexivity.
Qed.
Theorem origin_sorted d W a b : StronglySorted Z.lt (ContentOrigin d W a b). Proof. apply spots_sorted. Qed.
Theorem origin_in d W a b z : 0 <= a <= b -> b <= blen W -> In z (ContentOrigin d W a b) -> a <= z < b.
Proof. intros A B I. apply spots_in in I. rewrite marks_len, (wire_len _ _ _ A B) in I. lia. Qed.
Lemma origin_len d W a b : 0 <= a <= b -> b <= blen W -> length (ContentOrigin d W a b) = length (ContentBytes d W a b).
Proof. intros A B. rewrite (content_at _ _ _ _ A B), length_map. reflexivity. Qed.

(** ** The parser of nginx *)
(** A state as [ctx] has it behind a call. *)
Definition sound (q : CK.cst) (sz : Z) : Prop := 0 <= sz /\ (q = CK.CExt \/ q = CK.CExtAlmost \/ q = CK.CData -> 0 < sz).
Lemma step_sound q sz c q' sz' : sound q sz -> CK.step false q sz c = CK.RCont q' sz' -> sound q' sz'.
Proof.
  intros (H0 & H1) E. unfold sound. destruct q; cbn [CK.step] in E;
  repeat match type of E with context [if ?b then _ else _] => let B := fresh "B" in destruct b eqn:B end; try discriminate E; injection E as <- <-;
  repeat match goal with
  | B : CK.is_digit _ = true |- _ => unfold CK.is_digit in B; apply andb_true_iff in B as (? & ?)
  | B : CK.is_hexl _ = true |- _ => unfold CK.is_hexl in B; apply andb_true_iff in B as (? & ?)
  | B : (_ =? _) = true |- _ => apply Z.eqb_eq in B | B : (_ =? _) = false |- _ => apply Z.eqb_neq in B
  | B : (_ <=? _) = true |- _ => apply Z.leb_le in B end;
  (split; [lia|intros [X|[X|X]]; try discriminate X; try lia; apply H1; auto]).
Qed.
Lemma sound_adjust q sz : 0 <= sz -> (q <> CK.CData -> sound q sz) -> sound (CK.adjust q sz) sz.
Proof. intros H0 H. destruct q; cbn [CK.adjust]; try (apply H; discriminate). destruct (Z.eqb_spec sz 0); split; try lia; intros [X|[X|X]]; discriminate X. Qed.
Lemma sound_id q sz : sound q sz -> CK.adjust q sz = q.
Proof. intros (_ & H). destruct q; try reflexivity. cbn [CK.adjust]. rewrite (proj2 (Z.eqb_neq sz 0)); [reflexivity|]. specialize (H (or_intror (or_intror eq_refl))). lia. Qed.
(** A call passes framing only, and leaves off at content or at the end. *)
Lemma call_reads l : forall k q sz, sound q sz -> match CK.run false k l q sz with
  | CK.OEnd rc k1 q1 sz1 => sound q1 sz1 /\ k <= k1 <= k + blen l /\ after (DRun q sz) (firstn (Z.to_nat (k1 - k)) l) = DRun q1 sz1 /\ (forall m, picks (marks (DRun q sz) (firstn (Z.to_nat (k1 - k)) l)) m = []) /\ (rc = CK.NGX_OK -> q1 = CK.CData) /\ (rc = CK.NGX_AGAIN -> k1 = k + blen l)
  | CK.ODone k1 _ => k <= k1 < k + blen l /\ after (DRun q sz) (firstn (Z.to_nat (k1 + 1 - k)) l) = DFin /\ (forall m, picks (marks (DRun q sz) (firstn (Z.to_nat (k1 + 1 - k)) l)) m = [])
  | CK.OInval _ => after (DRun q sz) l = DBad end.
Proof.
  unfold PL.blen. induction l as [|c l IH]; intros k q sz Sd; cbn [CK.run length].
  - rewrite Z.sub_diag. cbn. split; [exact Sd|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|lia].
  - destruct (CK.step false q sz c) as [q' sz'| | |] eqn:S.
    + assert (Q : q <> CK.CData) by (intros ->; discriminate S). assert (T : tick (DRun q sz) c = (DRun q' sz', false)) by (unfold tick; destruct q; try (rewrite S; reflexivity); congruence).
      specialize (IH (k + 1) q' sz' (step_sound _ _ _ _ _ Sd S)). destruct (CK.run false (k + 1) l q' sz') as [rc k1 q1 sz1|k1 sz1|sz1].
      * destruct IH as (I1 & I2 & I3 & I4 & I5 & I6). split; [exact I1|]. split; [lia|]. replace (Z.to_nat (k1 - k)) with (Datatypes.S (Z.to_nat (k1 - (k + 1)))) by lia. cbn [firstn after marks]. rewrite T. cbn [fst snd]. split; [exact I3|]. split; [intros [|m0 m]; [reflexivity|exact (I4 m)]|]. split; [exact I5|]. intros E. specialize (I6 E). lia.
      * destruct IH as (I1 & I2 & I3). split; [lia|]. replace (Z.to_nat (k1 + 1 - k)) with (Datatypes.S (Z.to_nat (k1 + 1 - (k + 1)))) by lia. cbn [firstn after marks]. rewrite T. cbn [fst snd]. split; [exact I2|]. intros [|m0 m]; [reflexivity|exact (I3 m)].
      * cbn [after]. rewrite T. exact IH.
    + assert (Q : q = CK.CData) by (destruct q; cbn [CK.step] in S; repeat match type of S with context [if ?b then _ else _] => destruct b end; congruence).
      rewrite Z.sub_diag. cbn. split; [exact Sd|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [auto|discriminate].
    + assert (Q : q <> CK.CData) by (intros ->; discriminate S). split; [lia|]. replace (Z.to_nat (k + 1 - k)) with 1%nat by lia. cbn [firstn after marks]. assert (T : tick (DRun q sz) c = (DFin, false)) by (unfold tick; destruct q; try (rewrite S; reflexivity); congruence). rewrite T. split; [reflexivity|]. intros [|m0 m]; reflexivity.
    + cbn [after]. assert (T : tick (DRun q sz) c = (DBad, false)) by (unfold tick; destruct q; try (rewrite S; reflexivity); discriminate S). rewrite T. clear. induction l as [|x l IH]; [reflexivity|exact IH].
Qed.
(** What is taken of a chunk is content. *)
Lemma take_reads l : forall sz, blen l <= sz -> after (DRun (CK.adjust CK.CData sz) sz) l = DRun (CK.adjust CK.CData (sz - blen l)) (sz - blen l) /\ picks (marks (DRun (CK.adjust CK.CData sz) sz) l) l = l.
Proof.
  unfold PL.blen. induction l as [|c l IH]; intros sz H; cbn [length] in *; [rewrite Z.sub_0_r; split; reflexivity|].
  assert (A : CK.adjust CK.CData sz = CK.CData) by (cbn; rewrite (proj2 (Z.eqb_neq sz 0)) by lia; reflexivity). rewrite A. cbn [after marks tick fst snd picks]. destruct (IH (sz - 1)) as (I1 & I2); [lia|]. rewrite I1, I2. replace (sz - Z.of_nat (Datatypes.S (length l))) with (sz - 1 - Z.of_nat (length l)) by lia. split; reflexivity.
Qed.

(** ** The reader *)
Definition stands_k (c : BSC.kcfg) : Z := BSC.k_d c + BSC.k_p c.
(** The body starts at [o]; up to where the reader stands, the decoder is in
    the state of the reader, and the content is what was taken. *)
Record Reads (o : Z) (c : BSC.kcfg) : Prop := mkReads {
  re_in : KI c; re_from : 0 <= o <= stands_k c; re_size : 0 <= BSC.k_sz c; re_sound : sound (CK.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c);
  re_state : after d0 (WireBytes (BSC.k_w c) o (stands_k c)) = DRun (CK.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c);
  re_out : BSC.k_out c = ContentBytes d0 (BSC.k_w c) o (stands_k c) }.
Lemma reads_start W d p : 0 <= d <= blen W -> 0 <= p <= blen (skipn (Z.to_nat d) W) -> Reads (d + p) (BSC.KC W d p CK.CStart 0 []).
Proof.
  intros D P. split; unfold stands_k; cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out CK.adjust]; try lia; [split; assumption|split; [lia|intros [X|[X|X]]; discriminate X]| |]; unfold ContentBytes; rewrite wire_none; reflexivity.
Qed.
(** The octets of a call, in the stream. *)
Lemma call_wire c j : KI c -> 0 <= j -> stands_k c + j <= blen (BSC.k_w c) -> firstn (Z.to_nat j) (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) = WireBytes (BSC.k_w c) (stands_k c) (stands_k c + j).
Proof. intros (D & P) J H. unfold WireBytes, BSC.seg, stands_k, BSC.kbuf. rewrite skipn_plus by lia. f_equal. lia. Qed.
Lemma kbuf_len c : KI c -> blen (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) = blen (BSC.k_w c) - stands_k c.
Proof. intros (D & P). unfold BSC.kbuf, stands_k in *. rewrite (blen_skip _ _ P), (blen_skip _ _ D). lia. Qed.
Lemma reads_ext o c j q1 sz1 out : Reads o c -> 0 <= j -> stands_k c + j <= blen (BSC.k_w c) -> 0 <= sz1 -> sound (CK.adjust q1 sz1) sz1 ->
  after (DRun (CK.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) (WireBytes (BSC.k_w c) (stands_k c) (stands_k c + j)) = DRun (CK.adjust q1 sz1) sz1 ->
  out = BSC.k_out c ++ picks (marks (DRun (CK.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) (WireBytes (BSC.k_w c) (stands_k c) (stands_k c + j))) (WireBytes (BSC.k_w c) (stands_k c) (stands_k c + j)) ->
  Reads o (BSC.KC (BSC.k_w c) (BSC.k_d c) (BSC.k_p c + j) q1 sz1 out).
Proof.
  intros [A1 A2 A3 A4 A5 A6] J H S0 S1 E O. assert (Q : stands_k (BSC.KC (BSC.k_w c) (BSC.k_d c) (BSC.k_p c + j) q1 sz1 out) = stands_k c + j) by (unfold stands_k; cbn; lia).
  destruct (content_app d0 (BSC.k_w c) o (stands_k c) (stands_k c + j)) as (B1 & B2 & _); [lia|lia|lia|]. rewrite A5 in B1, B2.
  split; rewrite ?Q; cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out]; [|lia|exact S0|exact S1|rewrite B1; exact E|rewrite B2, <- A6; exact O].
  destruct A1 as (D & P). split; [exact D|]. unfold BSC.kbuf, stands_k in *. cbn [BSC.k_w BSC.k_d BSC.k_p]. rewrite blen_skip in * by assumption. lia.
Qed.
Theorem reads_step o c c' : Reads o c -> BSC.KStep c c' -> Reads o c'.
Proof.
  intros R S. pose proof R as [A1 A2 A3 A4 A5 A6]. pose proof (kbuf_len _ A1) as KL.
  destruct S as [c more _|c k q1 sz1 E|c k q1 sz1 E|c t Q Ht Hp|c P].
  - assert (G : stands_k c <= blen (BSC.k_w c)) by (pose proof (blen_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))); lia). destruct A1 as (D & P). split; unfold stands_k in *; cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out]; auto.
    + split; cbn [BSC.k_w BSC.k_d BSC.k_p]; unfold BSC.kbuf in *; cbn [BSC.k_w BSC.k_d]; pose proof (blen_pos more); rewrite ?blen_app; [lia|]. rewrite skipn_app_z by assumption. rewrite blen_app. lia.
    + rewrite wire_grow by lia. exact A5.
    + rewrite (proj1 (content_grow _ _ _ _ _ (conj (proj1 (conj (proj2 A2) I)) (Z.le_refl _)) ltac:(lia))) || (destruct (content_grow d0 (BSC.k_w c) more o (BSC.k_d c + BSC.k_p c)) as (-> & _); [lia|lia|exact A6]).
  - pose proof (call_reads (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) (BSC.k_p c) _ _ A4) as C. unfold BSC.kcall in E. rewrite E in C. destruct C as (C1 & C2 & C3 & C4 & _ & _). rewrite KL in C2. replace k with (BSC.k_p c + (k - BSC.k_p c)) by lia.
    rewrite (call_wire _ (k - BSC.k_p c) A1) in C3, C4 by lia. refine (reads_ext o c (k - BSC.k_p c) q1 sz1 _ R _ _ _ _ _ _); [lia|lia|exact (proj1 C1)|rewrite (sound_id _ _ C1); exact C1|rewrite (sound_id _ _ C1); exact C3|rewrite C4, app_nil_r; reflexivity].
  - pose proof (call_reads (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) (BSC.k_p c) _ _ A4) as C. unfold BSC.kcall in E. rewrite E in C. destruct C as (C1 & C2 & C3 & C4 & _ & _). rewrite KL in C2. replace k with (BSC.k_p c + (k - BSC.k_p c)) by lia.
    rewrite (call_wire _ (k - BSC.k_p c) A1) in C3, C4 by lia. refine (reads_ext o c (k - BSC.k_p c) q1 sz1 _ R _ _ _ _ _ _); [lia|lia|exact (proj1 C1)|rewrite (sound_id _ _ C1); exact C1|rewrite (sound_id _ _ C1); exact C3|rewrite C4, app_nil_r; reflexivity].
  - assert (L : stands_k c + t <= blen (BSC.k_w c)). { destruct A1 as (D & P). unfold stands_k, BSC.kbuf in *. change BSC.blen with blen in Hp. rewrite blen_skip in Hp by assumption. lia. }
    assert (W : BSC.seg (BSC.kbuf c) (BSC.k_p c) (BSC.k_p c + t) = WireBytes (BSC.k_w c) (stands_k c) (stands_k c + t)). { unfold BSC.seg. replace (BSC.k_p c + t - BSC.k_p c) with t by lia. apply call_wire; [exact A1|lia|exact L]. }
    assert (Lw : blen (WireBytes (BSC.k_w c) (stands_k c) (stands_k c + t)) = t) by (unfold PL.blen; rewrite wire_len; lia).
    destruct (take_reads (WireBytes (BSC.k_w c) (stands_k c) (stands_k c + t)) (BSC.k_sz c)) as (T1 & T2); [lia|]. rewrite Lw in T1.
    apply reads_ext; [exact R|lia|exact L|lia|apply sound_adjust; [lia|congruence]|rewrite Q; exact T1|rewrite Q, W, T2; reflexivity].
  - destruct A1 as (D & P'). change BSC.blen with blen in P. unfold stands_k, BSC.kbuf in *. rewrite blen_skip in * by assumption. split; unfold stands_k; cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out]; rewrite ?Z.add_0_r; auto.
    split; cbn [BSC.k_w BSC.k_d BSC.k_p]; unfold BSC.kbuf; cbn [BSC.k_w BSC.k_d]; [lia|]. rewrite blen_skip by lia. lia.
Qed.
Theorem reads_star o c c' : Reads o c -> BSC.KStar c c' -> Reads o c'.
Proof. intros R S. induction S as [c|c c' c'' S _ IH]; [exact R|exact (IH (reads_step _ _ _ R S))]. Qed.
(** The last call: the body ends for the reader where it ends by [after]. *)
Theorem reads_end o c kb sz : Reads o c -> BSC.kcall c = CK.ODone kb sz -> let e := BSC.k_d c + kb + 1 in stands_k c < e <= blen (BSC.k_w c) /\ after d0 (WireBytes (BSC.k_w c) o e) = DFin /\ BSC.k_out c = ContentBytes d0 (BSC.k_w c) o e /\
  ContentOrigin d0 (BSC.k_w c) o e = ContentOrigin d0 (BSC.k_w c) o (stands_k c).
Proof.
  intros R E e. pose proof R as [A1 A2 A3 A4 A5 A6]. pose proof (kbuf_len _ A1) as KL. pose proof (call_reads (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) (BSC.k_p c) _ _ A4) as C. unfold BSC.kcall in E. rewrite E in C. destruct C as (C1 & C2 & C3). rewrite KL in C1.
  assert (L : stands_k c < e <= blen (BSC.k_w c)) by (unfold e, stands_k in *; lia). split; [exact L|]. rewrite (call_wire _ (kb + 1 - BSC.k_p c) A1) in C2, C3 by lia. replace (stands_k c + (kb + 1 - BSC.k_p c)) with e in * by (unfold e, stands_k; lia).
  destruct (content_app d0 (BSC.k_w c) o (stands_k c) e) as (B1 & B2 & B3); [lia|lia|lia|]. rewrite A5 in B1, B2, B3. split; [rewrite B1; exact C2|]. rewrite B2, B3. unfold ContentBytes at 2. rewrite C3, app_nil_r. split; [exact A6|].
  assert (Z0 : ContentOrigin (DRun (CK.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) (BSC.k_w c) (stands_k c) e = []) by (apply length_zero_iff_nil; rewrite origin_len by lia; unfold ContentBytes; rewrite C3; reflexivity). rewrite Z0. apply app_nil_r.
Qed.
Theorem reads_bad o c sz : Reads o c -> BSC.kcall c = CK.OInval sz -> after d0 (WireBytes (BSC.k_w c) o (blen (BSC.k_w c))) = DBad.
Proof.
  intros R E. pose proof R as [A1 A2 A3 A4 A5 A6]. pose proof (kbuf_len _ A1) as KL. pose proof (blen_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))) as Nn. pose proof (call_reads (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c)) (BSC.k_p c) _ _ A4) as C. unfold BSC.kcall in E. rewrite E in C.
  destruct (content_app d0 (BSC.k_w c) o (stands_k c) (blen (BSC.k_w c))) as (B1 & _); [lia|lia|lia|]. rewrite B1, A5, <- C. f_equal. pose proof (call_wire c (blen (BSC.k_w c) - stands_k c) A1) as Q. assert (N : Z.to_nat (blen (BSC.k_w c) - stands_k c) = length (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))) by (rewrite <- KL; apply Nat2Z.id).
  rewrite N, firstn_all in Q. rewrite Q by lia. f_equal. lia.
Qed.
(** ** What came, what was taken, what waits *)
Definition Taken (o : Z) (c : BSC.kcfg) : list Z := ContentOrigin d0 (BSC.k_w c) o (stands_k c).
Definition Waiting (o : Z) (c : BSC.kcfg) : list Z := ContentOrigin (after d0 (WireBytes (BSC.k_w c) o (stands_k c))) (BSC.k_w c) (stands_k c) (blen (BSC.k_w c)).
Definition Received (o : Z) (c : BSC.kcfg) : list Z := ContentOrigin d0 (BSC.k_w c) o (blen (BSC.k_w c)).
Theorem received_split o c : Reads o c -> Received o c = Taken o c ++ Waiting o c /\ (forall z, In z (Taken o c) -> z < stands_k c) /\ (forall z, In z (Waiting o c) -> stands_k c <= z < blen (BSC.k_w c)).
Proof.
  intros [A1 A2 _ _ _ _]. pose proof (kbuf_len _ A1) as KL. pose proof (blen_pos (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))) as Nn. split; [apply content_app; lia|]. split; intros z I; apply origin_in in I; lia.
Qed.

(** ** A body with a length *)
Definition PlainOrigin (a b : Z) : list Z := spots a (repeat true (Z.to_nat (b - a))).
Theorem plain_content W a b : 0 <= a <= b -> b <= blen W -> map (fun z => nth (Z.to_nat z) W 0) (PlainOrigin a b) = WireBytes W a b.
Proof.
  intros A B. unfold PlainOrigin. pose proof (wire_len W a b A B) as L. rewrite (spots_picks (WireBytes W a b)); [|lia|rewrite repeat_length; congruence|].
  - rewrite <- L. generalize (WireBytes W a b). clear. intros l. induction l as [|c l IH]; [reflexivity|]. cbn. f_equal. exact IH.
  - rewrite L. intros i Hi. unfold WireBytes, BSC.seg. rewrite nth_firstn, nth_skipn. replace (i <? Z.to_nat (b - a))%nat with true by (symmetry; apply Nat.ltb_lt; exact Hi). reflexivity.
Qed.
Theorem plain_app a b c : a <= b <= c -> PlainOrigin a c = PlainOrigin a b ++ PlainOrigin b c.
Proof. intros H. unfold PlainOrigin. replace (Z.to_nat (c - a)) with (Z.to_nat (b - a) + Z.to_nat (c - b))%nat by lia. rewrite repeat_app, spots_app, repeat_length. do 2 f_equal. lia. Qed.

(** ** An example: "3;x" CR LF "hel" CR LF "2" CR LF "lo" CR LF "0" CR LF CR LF, "GET" *)
Definition ex_wire : list Z := [51; 59; 120; 13; 10; 104; 101; 108; 13; 10; 50; 13; 10; 108; 111; 13; 10; 48; 13; 10; 13; 10; 71; 69; 84].
Theorem content_example : ContentBytes d0 ex_wire 0 25 = [104; 101; 108; 108; 111] /\ ContentOrigin d0 ex_wire 0 25 = [5; 6; 7; 13; 14] /\ after d0 (WireBytes ex_wire 0 22) = DFin /\ after d0 (WireBytes ex_wire 0 21) <> DFin.
Proof. repeat split. vm_compute. discriminate. Qed.
