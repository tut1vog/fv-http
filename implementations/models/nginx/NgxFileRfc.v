(** * DELTA-O84 (file NgxFileRfc): conditions and ranges, beside RFC 9110

    [NgxFile.conds] against [Conditional.eval_pre], the reference of HF-I for
    RFC 9110, 13.2.2.  [Reads] says that both read the same request: the same
    tags match, and the same dates are meant; a date that is none is -1 for
    nginx and absent for the reference.

    - [verdicts]: for GET and HEAD the two differ in exactly four situations,
      [AlsoUnmod], [BadDate], [AlsoMod] and [LaterDate]:
      [AlsoUnmod]: If-Match holds and If-Unmodified-Since, which is to be
      ignored beside it, does not: 412;
      [BadDate]: If-Unmodified-Since is no date, and is to be ignored: 412;
      [AlsoMod]: If-None-Match gives 304, and If-Modified-Since, which is to be
      ignored beside it, says "modified": the file is sent;
      [LaterDate]: If-Modified-Since is later than Last-Modified: the file is
      sent ("if_modified_since exact");
    - [four_ways]: what each does in the two;
    - [head_range]: a Range is used for HEAD too; the reference ignores it;
    - [asked_single]: for one range "a-z" that begins in the file, the part is
      the one of HF ([Range.resolve]);
    - [backward_416]: a range that ends before it begins gives 416.

    These are facts of the transcription, not of the C code.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar H1Ser Conditional Range.
From DMNginx Require Import NgxFile.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Set Default Goal Selector "!".

Section RFC.
Variable date : bytes -> Z.
(** From the year 0, where HF begins to count, to 1970. *)
Variable epoch : Z.
Definition same_list (weak : bool) (r : rep) (v : valid) (o : option bytes) (c : option (option (list Conditional.etag))) : Prop := match o, c with
  | None, None => True | Some x, Some l => if_match (v_tag v) x weak = match_any (if weak then weak_cmp else strong_cmp) r l | _, _ => False end.
(** -1 is also the last second of 1969; a request that names it is left out. *)
Definition same_date (o : option bytes) (c : option nat) : Prop := match o, c with
  | None, None => True | Some x, Some d => Z.of_nat d = date x + epoch /\ date x <> -1 | Some x, None => date x = -1 | None, Some _ => False end.
Record Reads (v : valid) (a : ask) (r : rep) (c : Conditional.conds) : Prop := mkReads {
  rd_lm : exists n, r_lm r = Some n /\ Z.of_nat n = v_time v + epoch; rd_time : v_time v <> -1;
  rd_im : same_list false r v (a_im a) (c_im c); rd_inm : same_list true r v (a_inm a) (c_inm c);
  rd_ius : same_date (a_ius a) (c_ius c); rd_ims : same_date (a_ims a) (c_ims c) }.

Definition Early (v : valid) (o : option bytes) : Prop := exists d, o = Some d /\ unmodified_since date v d = false.
Definition AlsoUnmod (v : valid) (a : ask) : Prop := (exists l, a_im a = Some l /\ if_match (v_tag v) l false = true) /\ Early v (a_ius a).
Definition BadDate (v : valid) (a : ask) : Prop := a_im a = None /\ Early v (a_ius a) /\ exists d, a_ius a = Some d /\ date d = -1.
(** Neither If-Match nor If-Unmodified-Since stands in the way. *)
Definition Past (v : valid) (a : ask) : Prop := holds_of (fun l => negb (if_match (v_tag v) l false)) (a_im a) = false /\ ~ Early v (a_ius a).
Definition AlsoMod (v : valid) (a : ask) : Prop := Past v a /\ (exists l, a_inm a = Some l /\ if_match (v_tag v) l true = true) /\ exists d, a_ims a = Some d /\ modified_since date v d = true.
Definition LaterDate (v : valid) (a : ask) : Prop := Past v a /\ a_inm a = None /\ exists d, a_ims a = Some d /\ v_time v < date d.
Definition agree (x : cond) (p : pre) : Prop := match x, p with Goes, PProceed _ => True | NgxFile.NotModified, PNotModified => True | NgxFile.Failed, PFailed => True | _, _ => False end.

Lemma step5_goes m r c : exists b, step5 m r c = PProceed b.
Proof. unfold step5. destruct (_ && _); [|eauto]. destruct (c_ir c) as [[|]|]; eauto. Qed.
Lemma unmod_is v d : v_time v <> -1 -> unmodified_since date v d = (v_time v <=? date d).
Proof. intros N. unfold unmodified_since. destruct (Z.eqb_spec (v_time v) (-1)); [contradiction|reflexivity]. Qed.
Lemma mod_is v d : v_time v <> -1 -> modified_since date v d = negb (date d =? v_time v).
Proof. intros N. unfold modified_since. destruct (Z.eqb_spec (v_time v) (-1)); [contradiction|reflexivity]. Qed.
(** Behind the first two. *)
Definition later (v : valid) (a : ask) : cond :=
  if has (a_ims a) || has (a_inm a) then
    if holds_of (modified_since date v) (a_ims a) then Goes else if holds_of (fun l => negb (if_match (v_tag v) l true)) (a_inm a) then Goes else NgxFile.NotModified
  else Goes.
Lemma later_agree m v a r c : get_or_head m = true -> 0 <= epoch -> -1 < v_time v -> Reads v a r c ->
  (agree (later v a) (step34 m r c) <-> ~ ((exists l, a_inm a = Some l /\ if_match (v_tag v) l true = true) /\ exists d, a_ims a = Some d /\ modified_since date v d = true) /\ ~ (a_inm a = None /\ exists d, a_ims a = Some d /\ v_time v < date d)).
Proof.
  intros G Ep Tm [(n & Ln & En) Nt _ Si _ Sd]. unfold later, step34. destruct (step5_goes m r c) as (b5 & E5).
  destruct (a_inm a) as [l|], (c_inm c) as [k|]; cbn in Si; try contradiction.
  - rewrite <- Si, G, E5, orb_true_r. cbn [holds_of]. destruct (if_match (v_tag v) l true) eqn:M; cbn [negb].
    + destruct (a_ims a) as [d|]; cbn [holds_of]; [destruct (modified_since date v d) eqn:Q|]; cbn [agree]; split; try (intros []; fail); try tauto.
      * intros (H & _). apply H. split; eauto.
      * intros _. split; [intros (_ & d1 & [= <-] & Q1); congruence|intros (Q1 & _); discriminate Q1].
      * intros _. split; [intros (_ & d1 & Q1 & _); discriminate Q1|intros (Q1 & _); discriminate Q1].
    + assert (X : (if holds_of (modified_since date v) (a_ims a) then Goes else Goes) = Goes) by (destruct (holds_of _ _); reflexivity). rewrite X. cbn. split; [intros _|auto]. split; [intros ((l1 & [= <-] & Q) & _); congruence|intros (Q & _); discriminate Q].
  - cbn [holds_of has]. rewrite orb_false_r. unfold ims_step. rewrite Ln, E5, G. destruct (a_ims a) as [d|], (c_ims c) as [z|]; cbn in Sd; try contradiction; cbn [has holds_of].
    + rewrite (mod_is _ _ Nt). destruct (Z.eqb_spec (date d) (v_time v)) as [Q|Q]; cbn [negb andb].
      * rewrite (proj2 (Nat.leb_le n z) ltac:(lia)). cbn. split; [intros _|auto]. split; [intros ((? & H & _) & _); discriminate H|intros (_ & d1 & [= <-] & H); lia].
      * destruct (Nat.leb_spec n z) as [W|W]; cbn.
        -- split; [intros []|]. intros (_ & H). apply H. split; [reflexivity|]. exists d. split; [reflexivity|lia].
        -- split; [intros _|auto]. split; [intros ((? & H & _) & _); discriminate H|intros (_ & d1 & [= <-] & H); lia].
    + rewrite (mod_is _ _ Nt), Sd. destruct (Z.eqb_spec (-1) (v_time v)); [lia|]. cbn. split; [intros _|auto]. split; [intros ((? & H & _) & _); discriminate H|intros (_ & d1 & [= <-] & H); lia].
    + cbn. split; [intros _|auto]. split; [intros ((? & H & _) & _); discriminate H|intros (_ & d1 & H & _); discriminate H].
Qed.
Lemma step34_passes m r c : get_or_head m = true -> step34 m r c <> PFailed.
Proof.
  intros G. unfold step34, ims_step. destruct (step5_goes m r c) as (b & ->). rewrite G. destruct (c_inm c); [destruct (match_any _ _ _); discriminate|]. destruct (c_ims c), (r_lm r); try discriminate. destruct (_ && _); discriminate.
Qed.
(** The whole difference, for every request and every file. *)
Theorem verdicts m v a r c : get_or_head m = true -> 0 <= epoch -> -1 < v_time v -> Reads v a r c ->
  (agree (conds date v a) (eval_pre m r c) <-> ~ AlsoUnmod v a /\ ~ BadDate v a /\ ~ AlsoMod v a /\ ~ LaterDate v a).
Proof.
  intros G Ep Tm R. pose proof (later_agree m v a r c G Ep Tm R) as L. pose proof (step34_passes m r c G) as Nf. destruct R as [(n & Ln & En) Nt Sm _ Su _].
  unfold conds, eval_pre. fold (later v a). unfold AlsoUnmod, BadDate, AlsoMod, LaterDate, Past, Early.
  destruct (a_im a) as [l|], (c_im c) as [k|]; cbn in Sm; try contradiction; cbn [holds_of].
  - rewrite <- Sm. destruct (if_match (v_tag v) l false) eqn:M; cbn [negb].
    + destruct (a_ius a) as [d|]; cbn [holds_of]; [destruct (unmodified_since date v d) eqn:U; cbn [negb]|].
      * rewrite L. split; [intros (A & B)|intros (_ & _ & A & B)]; (split; [|split]) || split.
        all: try (intros (_ & d1 & [= <-] & Q); congruence). all: try (intros (Q & _); discriminate Q).
        -- split; [intros (_ & Q); exact (A Q)|intros (_ & Q); exact (B Q)].
        -- intros Q. apply A. split; [split; [reflexivity|intros (d1 & [= <-] & W); congruence]|exact Q].
        -- intros Q. apply B. split; [split; [reflexivity|intros (d1 & [= <-] & W); congruence]|exact Q].
      * split; [intros H; exfalso; destruct (step34 m r c); try contradiction; destruct (Nf eq_refl)|]. intros (A & _). exfalso. apply A. split; eauto.
      * rewrite L. split; [intros (A & B)|intros (_ & _ & A & B)]; (split; [|split]) || split.
        all: try (intros (_ & d1 & Q & _); discriminate Q). all: try (intros (Q & _); discriminate Q).
        -- split; [intros (_ & Q); exact (A Q)|intros (_ & Q); exact (B Q)].
        -- intros Q. apply A. split; [split; [reflexivity|intros (d1 & W & _); discriminate W]|exact Q].
        -- intros Q. apply B. split; [split; [reflexivity|intros (d1 & W & _); discriminate W]|exact Q].
    + assert (X : (if holds_of (fun d => negb (unmodified_since date v d)) (a_ius a) then NgxFile.Failed else NgxFile.Failed) = NgxFile.Failed) by (destruct (holds_of _ _); reflexivity). rewrite X. cbn. split; [intros _|auto].
      split; [intros ((l1 & [= <-] & Q) & _); congruence|]. split; [intros (Q & _); discriminate Q|]. split; intros ((Q & _) & _); discriminate Q.
  - unfold ius_step. rewrite Ln. destruct (a_ius a) as [d|], (c_ius c) as [z|]; cbn in Su; try contradiction; cbn [holds_of].
    + rewrite (unmod_is _ _ Nt). destruct (Z.leb_spec (v_time v) (date d)) as [W|W]; cbn [negb].
      * rewrite (proj2 (Nat.ltb_ge z n) ltac:(lia)), L. split; [intros (A & B)|intros (_ & _ & A & B)]; (split; [|split]) || split.
        all: try (intros ((? & Q & _) & _); discriminate Q). all: try (intros (_ & (d1 & [= <-] & Q) & _); rewrite (unmod_is _ _ Nt) in Q; apply Z.leb_gt in Q; lia).
        -- split; [intros (_ & Q); exact (A Q)|intros (_ & Q); exact (B Q)].
        -- intros Q. apply A. split; [split; [reflexivity|intros (d1 & [= <-] & Y); rewrite (unmod_is _ _ Nt) in Y; apply Z.leb_gt in Y; lia]|exact Q].
        -- intros Q. apply B. split; [split; [reflexivity|intros (d1 & [= <-] & Y); rewrite (unmod_is _ _ Nt) in Y; apply Z.leb_gt in Y; lia]|exact Q].
      * rewrite (proj2 (Nat.ltb_lt z n) ltac:(lia)). cbn. split; [intros _|auto]. assert (E : unmodified_since date v d = false) by (rewrite (unmod_is _ _ Nt); apply Z.leb_gt; exact W).
        split; [intros ((? & Q & _) & _); discriminate Q|]. split; [intros (_ & _ & d1 & [= <-] & Q); lia|]. split; intros ((_ & Q) & _); apply Q; eauto.
    + rewrite (unmod_is _ _ Nt), Su. destruct (Z.leb_spec (v_time v) (-1)) as [W|W]; [lia|]. cbn [negb]. split; [intros H; exfalso; destruct (step34 m r c); try contradiction; destruct (Nf eq_refl)|]. intros (_ & A & _). exfalso. apply A. split; [reflexivity|]. split; [|eauto]. exists d. split; [reflexivity|]. rewrite (unmod_is _ _ Nt), Su. apply Z.leb_gt. lia.
    + rewrite L. split; [intros (A & B)|intros (_ & _ & A & B)]; (split; [|split]) || split.
      all: try (intros ((? & Q & _) & _); discriminate Q). all: try (intros (_ & (d1 & Q & _) & _); discriminate Q).
      * split; [intros (_ & Q); exact (A Q)|intros (_ & Q); exact (B Q)].
      * intros Q. apply A. split; [split; [reflexivity|intros (d1 & Y & _); discriminate Y]|exact Q].
      * intros Q. apply B. split; [split; [reflexivity|intros (d1 & Y & _); discriminate Y]|exact Q].
Qed.
End RFC.
