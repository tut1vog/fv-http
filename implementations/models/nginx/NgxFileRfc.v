(** * DELTA-O84 (file NgxFileRfc): conditions and ranges, beside RFC 9110

    [NgxFile.conds] against [Conditional.eval_pre], the reference of HF-I for
    RFC 9110, 13.2.2.  [Reads] says that both read the same request: the same
    tags match, and the same dates are meant; a date that is none is -1 for
    nginx and absent for the reference.  It is a hypothesis on the two readers
    of tags and dates, not proved of them.

    - [verdicts]: for GET and HEAD the two agree unless one of these holds,
      and then they differ:
      [AlsoUnmod]: If-Match holds, and If-Unmodified-Since, which is to be
      ignored beside it, does not.  nginx: 412;
      [BadDate]: If-Unmodified-Since is no date, which is to be ignored.
      nginx: 412;
      [AlsoMod]: If-None-Match asks for a 304, and If-Modified-Since, which is
      to be ignored beside it, says "modified".  nginx: the file;
      [LaterDate]: If-Modified-Since is later than Last-Modified, and there is
      no If-None-Match.  nginx: the file ("if_modified_since exact");
    - [all_four]: each of them happens;
    - [head_range]: nginx uses Range for HEAD too; for the reference it has a
      meaning for GET alone;
    - [asked_single]: for one range "a-z" that begins in the file, nginx sends
      the part that HF gives ([Range.satisfiable]);
    - [backward]: "5-2" gives 416; for the reference it is no range, and is
      ignored (RFC 9110, 14.2 allows both).

    These are facts of the transcription, not of the C code.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Response H1Ser Conditional Range HFPartial.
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

(** ** The four do happen *)
Definition date0 (u : bytes) : Z := match read_pos u with Some (n, []) => Z.of_nat n | _ => -1 end.
Definition tag0 : bytes := [x22; x78; x22].                                   (* "x" *)
Definition v0 : valid := Valid (Some tag0) 5.
Definition r0 : rep := mkRep true (Some (mkEtag false [x78])) (Some 5%nat) false.
Definition list0 : option (option (list Conditional.etag)) := Some (Some [mkEtag false [x78]]).
Definition a_unmod : ask := Ask Get false (Some tag0) (Some [x34]) None None None None.
Definition a_bad : ask := Ask Get false None (Some [x61]) None None None None.
Definition a_mod : ask := Ask Get false None None (Some tag0) (Some [x34]) None None.
Definition a_later : ask := Ask Get false None None None (Some [x36]) None None.
Definition c_unmod := mkConds list0 (Some 4%nat) None None None false.
Definition c_bad := mkConds None None None None None false.
Definition c_mod := mkConds None None list0 (Some 4%nat) None false.
Definition c_later := mkConds None None None (Some 6%nat) None false.
Theorem all_four :
  (Reads date0 0 v0 a_unmod r0 c_unmod /\ conds date0 v0 a_unmod = NgxFile.Failed /\ eval_pre s_GET r0 c_unmod = PProceed false) /\
  (Reads date0 0 v0 a_bad r0 c_bad /\ conds date0 v0 a_bad = NgxFile.Failed /\ eval_pre s_GET r0 c_bad = PProceed false) /\
  (Reads date0 0 v0 a_mod r0 c_mod /\ conds date0 v0 a_mod = Goes /\ eval_pre s_GET r0 c_mod = PNotModified) /\
  (Reads date0 0 v0 a_later r0 c_later /\ conds date0 v0 a_later = Goes /\ eval_pre s_GET r0 c_later = PNotModified).
Proof. repeat split; try (exists 5%nat; split; reflexivity); try (vm_compute; reflexivity); vm_compute; discriminate. Qed.

(** ** Ranges *)
Definition digs (u : bytes) : Prop := Forall (fun b => exists d, dig b = Some d) u.
Definition no_dig (u : bytes) : Prop := match u with b :: _ => dig b = None | [] => True end.
Lemma dig_val b d : dig b = Some d -> (bnat b - 48 = d)%nat.
Proof. unfold dig. destruct (_ && _); [intros [= <-]; reflexivity|discriminate]. Qed.
Lemma fold_ge u : forall k, (k <= fold_left (fun acc b => acc * 10 + (bnat b - 48)) u k)%nat.
Proof. induction u as [|b u IH]; intros k; cbn [fold_left]; [lia|]. specialize (IH (k * 10 + (bnat b - 48))%nat). lia. Qed.
Lemma number_digs u t : digs u -> no_dig t -> forall k, Z.of_nat (fold_left (fun acc b => acc * 10 + (bnat b - 48))%nat u k) <= off_max -> number (Z.of_nat k) (u ++ t) = Some (Z.of_nat (fold_left (fun acc b => acc * 10 + (bnat b - 48))%nat u k), t).
Proof.
  intros D N. induction D as [|b u (d & E) _ IH]; intros k B; cbn [fold_left app number] in *.
  - destruct t as [|b t]; [reflexivity|]. cbn in *. rewrite N. reflexivity.
  - rewrite E, <- (dig_val _ _ E). pose proof (fold_ge u (k * 10 + (bnat b - 48))) as G. cbv zeta. replace (Z.of_nat k * 10 + Z.of_nat (bnat b - 48)) with (Z.of_nat (k * 10 + (bnat b - 48))) by lia. destruct (Z.leb_spec (Z.of_nat (k * 10 + (bnat b - 48))) off_max); [|lia]. exact (IH _ B).
Qed.
Lemma dec_digs n : digs (dec n) /\ exists b r, dec n = b :: r /\ has (dig b) = true.
Proof.
  destruct (dec_digits n) as (F & N & _). assert (D : digs (dec n)) by (eapply Forall_impl; [|exact F]; exact dig_DIGIT). split; [exact D|]. destruct D as [|b r (d & E) _]; [contradiction|]. exists b, r. rewrite E. auto.
Qed.
Lemma number_dec n t : no_dig t -> Z.of_nat n <= off_max -> number 0 (dec n ++ t) = Some (Z.of_nat n, t).
Proof. intros N B. destruct (dec_digits n) as (_ & _ & V). pose proof (number_digs (dec n) t (proj1 (dec_digs n)) N 0%nat) as Q. unfold decimal_value in V. rewrite V in Q. exact (Q B). Qed.
Lemma no_blank b r : has (dig b) = true -> blanks (b :: r) = b :: r /\ byte_eqb b x2d = false /\ byte_eqb b COMMA = false.
Proof. destruct b; cbn; try discriminate; auto. Qed.
Lemma one_closed len a z : 0 <= len -> Z.of_nat a <= off_max -> Z.of_nat z <= off_max -> one len (print_range (a, z)) = Some (Z.of_nat a, clamp len (Z.of_nat z), []).
Proof.
  intros L A Z0. unfold print_range. cbn [fst snd]. destruct (dec_digs a) as (_ & b & r & E & D), (dec_digs z) as (_ & c & q & F & G). destruct (no_blank b (r ++ x2d :: dec z) D) as (B1 & B2 & _), (no_blank c q G) as (C1 & _ & C3).
  pose proof (number_dec a (x2d :: dec z) eq_refl A) as Na. pose proof (number_dec z [] I Z0) as Nz. rewrite app_nil_r in Nz. rewrite E in *. rewrite F in *. cbn [app] in *. unfold one. rewrite B1, B2. cbn [starts_digit]. rewrite D, Na. cbn [blanks]. change (byte_eqb x2d SP) with false. cbv iota. change (byte_eqb x2d x2d) with true. cbv iota.
  unfold ends at 1. rewrite C1, C3. cbv zeta. cbn [starts_digit]. rewrite G, Nz. reflexivity.
Qed.
(** One range "bytes=a-z" that begins in the file. *)
Theorem asked_single date v (len a z : nat) q : a_range q = Some (range_value [(a, z)]) -> a_ifr q = None -> (a <= z)%nat -> (a < len)%nat -> Z.of_nat len <= off_max -> Z.of_nat z <= off_max ->
  exists p, ranges date v (Z.of_nat len) q = RParts [(Z.of_nat (fst p), Z.of_nat (snd p) + 1)] /\ range_decision true true s_GET [range_value [(a, z)]] len = RPartial [p].
Proof.
  intros R I Az Al Lm Zm. exists (a, Nat.min z (len - 1)). cbn [fst snd]. split.
  - unfold ranges. rewrite R, I. assert (Ln : (length (range_value [(a, z)]) <? 7)%nat = false).
    { apply Nat.ltb_ge. unfold range_value. cbn [print_set]. unfold print_range. cbn [fst snd]. rewrite length_app. cbn [length]. rewrite length_app. cbn [length]. change (length s_bytes) with 5%nat. lia. }
    rewrite Ln. change (firstn 6 (range_value [(a, z)])) with s_bytes_eq. change (bytes_eqb (lower s_bytes_eq) s_bytes_eq) with true. cbn [orb negb]. cbv zeta. change (skipn 6 (range_value [(a, z)])) with (print_range (a, z)). cbn [go].
    rewrite one_closed by lia. assert (C : clamp (Z.of_nat len) (Z.of_nat z) = Z.of_nat (Nat.min z (len - 1)) + 1) by (unfold clamp; destruct (Z.leb_spec (Z.of_nat len) (Z.of_nat z)); lia). rewrite C.
    destruct (Z.ltb_spec (Z.of_nat a) (Z.of_nat (Nat.min z (len - 1)) + 1)); [|lia]. destruct (Z.ltb_spec (off_max - (Z.of_nat (Nat.min z (len - 1)) + 1 - Z.of_nat a)) 0); [lia|]. reflexivity.
  - unfold range_decision. change (negb (true && true && bytes_eqb s_GET s_GET)) with false. cbv iota. rewrite range_value_read; [|discriminate|cbn; rewrite (proj2 (Nat.leb_le a z) Az); reflexivity]. destruct (Nat.eqb_spec len 0); [lia|]. cbn [map satisfiable closed fst snd]. unfold closed, resolve. cbn [fst snd]. rewrite (proj2 (Nat.ltb_lt a len) Al), (proj2 (Nat.leb_le a z) Az). reflexivity.
Qed.
(** The method is not looked at. *)
Theorem head_range date page media mark etag a f : serve date page media mark etag a f = serve date page media mark etag (Ask Head (a_dir a) (a_im a) (a_ius a) (a_inm a) (a_ims a) (a_range a) (a_ifr a)) f /\
  forall supports honor vals len, range_decision supports honor Response.s_HEAD vals len = RFull.
Proof. split; [reflexivity|]. intros s h vals len. unfold range_decision. rewrite andb_false_r. reflexivity. Qed.
Theorem backward date v q : a_range q = Some (range_value [(5, 2)]%nat) -> a_ifr q = None -> ranges date v 9 q = RNo /\ range_decision true true s_GET [range_value [(5, 2)]%nat] 9 = RFull.
Proof. intros R I. split; [unfold ranges; rewrite R, I|]; vm_compute; reflexivity. Qed.
