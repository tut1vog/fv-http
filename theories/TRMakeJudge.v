(** * SD-TR: the frozen verdicts and the joint reference where gateways make representations (TR63)

    What v0.2 refuses and is right is a recoding ([refused_good]); what it
    lets pass and is wrong, of a HEAD response, is a coding that is not the
    one written or an old length ([escapes_head]).  Where neither occurs
    the two verdicts agree ([conflicts_exact_made]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response XOneView XOne XOneH1B XTwo TREnd TRRep TRConv TRJoint TRMake TRMakeObs.
From FvHttp Require H1Ser SNField RField5 UConvR UConvR3 UConvR4 UObsC UFinalI.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma excused_dec b q : excused b q \/ ~ excused b q.
Proof.
  assert (F : forall n (o : option (list field)), (UConvR4.reqonly n = true /\ exists g, o = Some g /\ field_values n g = []) \/ ~ (UConvR4.reqonly n = true /\ exists g, o = Some g /\ field_values n g = [])).
  { intros n o. destruct (UConvR4.reqonly n); [|right; intros [X _]; discriminate X]. destruct o as [g|]; [|right; intros (_ & g & X & _); discriminate X].
    destruct (empty_dec n g) as [Z|Z]; [left; eauto|right; intros (_ & g' & [= <-] & Z'); exact (Z Z')]. }
  destruct q as [| | |n|n]; cbn [excused]; try (right; exact (fun x => x)); [apply F|]. destruct (vtr b) as [[|f l]|] eqn:E; [left; now left| |]; rewrite <- E; (destruct (F n (vtr b)) as [K|K]; [left; now right|right; intros [X|X]; [congruence|exact (K X)]]).
Qed.

(** ** One conversion *)
Section Conv.
Variables (v : conv) (f g : list field) (c : bytes).
Hypothesis Ef : vf (cv_in v) = Some f.
Hypothesis Eg : vf (cv_out v) = Some g.
Hypothesis Ec : vc (cv_out v) = Some c.
(** The content is that of what was made, and for HEAD there is none. *)
Hypothesis Wr_ : content_of v.
Definition judged m st := UConvR3.cl_judge (UConvR3.ClCtx m st) (UConvR3.ClEv (log_len (cv_op v))) (lens f) (lens g) c.

(** *** A right conversion that the rule refuses
    It is one that recodes, and the rule asks for the old coding or the
    old content. *)
Theorem refused_is : Faithful v -> Misinformed (cv_in v) (cv_out v) -> exists r q x y, cv_op v = Made r /\ (q = Content \/ q = Field ce_name) /\ his (cv_in v) q /\ reply (cv_in v) q = Some x /\ reply (cv_out v) q = Some y /\ x <> y.
Proof.
  intros [H _ _] (q & x & y & Hq & Ex & Ey & D & N). destruct (H _ _ _ Hq Ex Ey D) as [X|X]; [destruct (N X)|]. destruct (cv_op v) as [|r]; [destruct X|]. exists r, q, x, y. split; [reflexivity|]. split; [|auto]. destruct q; cbn in X; try contradiction; [now left|right; now rewrite X].
Qed.
(** A right length is never refused. *)
Theorem length_right m st : (cv_head v = true <-> m = Response.s_HEAD) -> Faithful v -> judged m st = UConvR3.COK.
Proof.
  intros Hd [_ R C]. specialize (R _ _ Ef Eg). unfold judged. unfold content_of in C. rewrite Ec in C. destruct (cv_op v) as [|r]; cbn [Describes log_len] in *; destruct R as [_ [R|R]]; rewrite R; try apply UConvR3.cl_ok_kept; try apply UConvR3.cl_ok_removed.
  unfold UConvR3.cl_judge. destruct (UConvR3.list_eqb _ _); [reflexivity|]. destruct (UConvR3.forbidden _); [reflexivity|]. destruct (UConvR3.bodiless_meaning _) eqn:B.
  - cbn [UConvR3.ev_len]. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
  - injection C as C. destruct (cv_head v) eqn:Q.
    + unfold UConvR3.bodiless_meaning in B. cbn in B. rewrite (proj1 Hd eq_refl) in B. discriminate B.
    + rewrite C. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
Qed.
(** *** A wrong conversion that the rules let pass *)
Theorem told_right : ~ Misinformed (cv_in v) (cv_out v) -> (Faithful v <-> Describes f (cv_op v) g).
Proof.
  intros N. split; [intros [_ R _]; exact (R _ _ Ef Eg)|]. intros R. constructor; [|intros f' g' E E'; congruence|exact Wr_]. intros q x y Hq Ex Ey D. destruct (excused_dec (cv_out v) q) as [X|X]; [now left|]. destruct N. exists q, x, y. auto.
Qed.
(** The coding is a matter of what the reader is told, unless the origin
    kept it for its own connection. *)
Hypothesis Own_ : SNField.memb ce_name (RField5.opts_of f) = false.
Lemma told_coding : ~ Misinformed (cv_in v) (cv_out v) -> coding g = coding f.
Proof.
  intros N. destruct (answer_dec (hears ce_name f) (hears ce_name g)) as [K|K].
  - unfold hears in K. replace (SNField.memb ce_name HFField.std_lists) with true in K by (vm_compute; reflexivity). injection K as K. symmetry. exact K.
  - destruct N. exists (Field ce_name), (hears ce_name f), (hears ce_name g). cbn [his reply]. rewrite Ef, Eg. split; [|split; [reflexivity|split; [reflexivity|split; [exact K|]]]].
    + intros f' [= <-]. unfold UConvR.e2e_r. rewrite Own_. vm_compute. reflexivity.
    + intros [X _]. vm_compute in X. discriminate X.
Qed.
Lemma judged_lens m st : judged m st = UConvR3.COK -> lens g = lens f \/ lens g = [] \/ (exists n, lens g = [n]) .
Proof.
  unfold judged, UConvR3.cl_judge. destruct (UConvR3.list_eqb _ _) eqn:Q; [apply UConvR3.list_eqb_true in Q; auto|]. destruct (lens g) as [|n [|n' l]]; [auto|eauto|discriminate].
Qed.
(** What passes and is wrong, of a HEAD response: a representation made in
    a coding other than the one written, or the length of the old one. *)
Theorem escapes_head r st : cv_op v = Made r -> UConvR3.forbidden (UConvR3.ClCtx Response.s_HEAD st) = false -> ~ Misinformed (cv_in v) (cv_out v) -> judged Response.s_HEAD st = UConvR3.COK ->
  (~ Faithful v <-> r_coding r <> coding f \/ (lens g = lens f /\ lens f <> [] /\ lens f <> [H1Ser.dec (len (r_data r))])).
Proof.
  intros O Fb N Jd. rewrite (told_right N), O. cbn [Describes]. rewrite (told_coding N).
  assert (L : lens g = lens f \/ lens g = [H1Ser.dec (len (r_data r))] \/ lens g = []).
  { unfold judged, UConvR3.cl_judge in Jd. rewrite O, Fb in Jd. destruct (UConvR3.list_eqb _ _) eqn:Q; [apply UConvR3.list_eqb_true in Q; auto|]. cbn in Jd. destruct (lens g) as [|n [|n' l]]; [auto| |discriminate Jd]. destruct (bytes_eqb n _) eqn:B; [|discriminate Jd]. apply bytes_eqb_eq in B. subst n. auto. }
  destruct (list_eq_dec (list_eq_dec Byte.byte_eq_dec) (r_coding r) (coding f)) as [C|C]; [|split; [auto|intros _ [E _]; congruence]].
  split; [|intros [K|(K1 & K2 & K3)] [E [Q|Q]]; [exact (K C)|exact (K C)|apply K3; now rewrite <- K1|apply K2; now rewrite <- K1]].
  intros K. right. assert (K' : ~ (lens g = [H1Ser.dec (len (r_data r))] \/ lens g = [])) by (intros Q; apply K; split; [now symmetry|exact Q]). destruct L as [L|L]; [|destruct (K' L)]. rewrite L in K'. tauto.
Qed.
(** *** Where the rules are exact *)
Definition Plain : Prop :=
  match cv_op v with
  | Relay_ => lens g = lens f \/ lens g = []
  | Made r => r_coding r = coding f /\ (cv_head v = true \/ vc (cv_in v) = Some (r_data r)) /\ (lens g = lens f -> lens f = [] \/ lens f = [H1Ser.dec (len (r_data r))]) end.
Theorem plain_exact m st : UConvR3.forbidden (UConvR3.ClCtx m st) = false -> (cv_head v = true <-> m = Response.s_HEAD) -> (cv_head v = true -> vc (cv_in v) = Some []) -> Plain ->
  (Faithful v <-> ~ Misinformed (cv_in v) (cv_out v) /\ judged m st <> UConvR3.CConflict).
Proof.
  intros Fb Hd He Pl. split.
  - intros F. split; [|rewrite (length_right _ st Hd F); discriminate]. intros M. destruct (refused_is F M) as (r & q & x & y & O & Q & _ & Ex & Ey & D). unfold Plain in Pl. rewrite O in Pl. destruct Pl as (Pc & Pd & _). destruct Q as [->| ->]; cbn [reply] in Ex, Ey.
    + pose proof Wr_ as W. unfold content_of in W. rewrite O in W. rewrite W in Ey. destruct (cv_head v); [rewrite (He eq_refl) in Ex|destruct Pd as [Pd|Pd]; [discriminate Pd|rewrite Pd in Ex]]; cbn in *; congruence.
    + rewrite Ef in Ex. rewrite Eg in Ey. cbn in Ex, Ey. injection Ex as <-. injection Ey as <-. apply D. pose proof (fa_rep _ F _ _ Ef Eg) as R. rewrite O in R. destruct R as [R _]. rewrite Pc in R. unfold hears. replace (SNField.memb ce_name HFField.std_lists) with true by (vm_compute; reflexivity).
      replace (SNField.memb ce_name SNField.presence_lists) with false by (vm_compute; reflexivity). cbn iota. f_equal. symmetry. exact R.
  - intros [N Jd]. rewrite (told_right N). pose proof (told_coding N) as C. unfold Plain in Pl. pose proof Wr_ as W. unfold content_of in W. rewrite Ec in W. unfold judged in Jd. destruct (cv_op v) as [|r]; cbn [Describes log_len] in *; [auto|]. destruct Pl as (Pc & _ & Pl). split; [congruence|].
    unfold UConvR3.cl_judge in Jd. rewrite Fb in Jd. destruct (UConvR3.list_eqb _ _) eqn:Q; [apply UConvR3.list_eqb_true in Q; destruct (Pl Q); rewrite Q; auto|]. destruct (lens g) as [|n [|n' l]]; [auto| |destruct (Jd eq_refl)]. left. destruct (UConvR3.bodiless_meaning _) eqn:B.
    + cbn [UConvR3.ev_len] in Jd. destruct (bytes_eqb n _) eqn:E; [|destruct (Jd eq_refl)]. apply bytes_eqb_eq in E. now subst n.
    + injection W as W. destruct (cv_head v) eqn:K; [unfold UConvR3.bodiless_meaning in B; cbn in B; rewrite (proj1 Hd eq_refl) in B; discriminate B|]. subst c. destruct (bytes_eqb n _) eqn:E; [|destruct (Jd eq_refl)]. apply bytes_eqb_eq in E. now subst n.
Qed.
End Conv.

(** ** Two responses: kept, or the reader is misinformed *)
Lemma told_or r r' : UConvR4.fwd1r3 (h1rsp r) (h1rsp r') \/ Misinformed (h1rsp r) (h1rsp r').
Proof.
  set (a := h1rsp r). set (b := h1rsp r').
  destruct (answer_dec (Is (vrole a)) (Is (vrole b))) as [K|K]; [injection K as K|right; exists Kind; do 2 eexists; repeat split; [exact K|intros []]].
  destruct (list_eq_dec Byte.byte_eq_dec (H1Ser.dec (rsp_status r)) (H1Ser.dec (rsp_status r'))) as [M|M]; [|right; exists Status; do 2 eexists; repeat split; [intros Z; injection Z as Z; exact (M Z)|intros []]].
  destruct (list_eq_dec Byte.byte_eq_dec (rsp_body r) (rsp_body r')) as [C|C]; [|right; exists Content; do 2 eexists; repeat split; [intros Z; injection Z as Z; exact (C Z)|intros []]].
  destruct (kept_or (RField5.opts_of (rsp_fields r)) (rsp_fields r) (rsp_fields r')) as [F|(n & E & D & X)].
  2: { right. exists (Field n), (hears n (rsp_fields r)), (hears n (rsp_fields r')). cbn. repeat split; [intros f [= <-]; exact E|exact D|]. intros (R & g & [= <-] & Z). exact (X (conj R Z)). }
  assert (T : rsp_trailers r' = [] \/ UConvR4.fkept_r3 [] (rsp_trailers r) (rsp_trailers r') \/ Misinformed a b).
  { destruct (rsp_trailers r') as [|t l] eqn:Et; [now left|right]. rewrite <- Et. destruct (kept_or [] (rsp_trailers r) (rsp_trailers r')) as [Q|(n & E & D & X)]; [now left|right]. exists (Trailer n), (hears n (rsp_trailers r)), (hears n (rsp_trailers r')). cbn. repeat split; [exact E|exact D|].
    intros [Y|(R & g & [= <-] & Z)]; [rewrite Et in Y; discriminate Y|exact (X (conj R Z))]. }
  assert (G : rsp_trailers r' = [] \/ UConvR4.fkept_r3 [] (rsp_trailers r) (rsp_trailers r') -> UConvR4.fwd1r3 a b).
  { intros H. split; [exact K|]. split; [intros ? ? [= <-] [= <-]; exact M|]. split; [intros ? ? X; discriminate X|]. split; [intros ? ? [= <-] [= <-]; exact F|]. split; [intros ? ? [= <-] [= <-]; exact C|]. intros ? ? [= <-] [= <-]. exact H. }
  tauto.
Qed.
Lemma mis_dec r r' : Misinformed (h1rsp r) (h1rsp r') \/ ~ Misinformed (h1rsp r) (h1rsp r').
Proof. destruct (told_or r r') as [K|M]; [right|now left]. intros M. exact (proj2 (misinformed_iff (h1rsp r) (h1rsp r') eq_refl) M K). Qed.

(** ** Executions *)
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
(** A HEAD response has no content. *)
Hypothesis He : forall q, In q jobs -> is_head q = true -> rsp_body (site q) = [].
Local Abbreviation Shape := (TRMake.Shape jobs site able).
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).
Local Abbreviation see := (TRMakeObs.see jobs site).
Local Abbreviation len_of := (TRMakeObs.len_of jobs site).
Definition up_of e g := rsp_fields (jobr jobs site (from_job e g)).
(** The gateway writes the content of what it made; the coding is not
    the origin's connection's own; and where it made a representation, it
    did so in the old coding, of the old content if there is any, and did
    not leave the old length on it. *)
Record Usual (e : ex) (g : give) : Prop := {
  us_final : UConvR3.forbidden (UConvR3.ClCtx (req_method (jobq jobs (gv_to g))) (rsp_status (gv_out g))) = false;
  us_wrote : content_of (done_conv e g);
  us_own : SNField.memb ce_name (RField5.opts_of (up_of e g)) = false;
  us_plain : Plain (done_conv e g) (up_of e g) (rsp_fields (gv_out g)) }.
Section One.
Variables (e : ex) (h : hist).
Hypothesis R : Realizes e h.
Let Sh : Shape e := shape_of _ _ _ _ _ R.
Lemma from_in g : In g (x_given e) -> In (jobq jobs (from_job e g)) jobs.
Proof.
  intros I. pose proof (sh_from _ _ _ _ Sh _ I). pose proof (sh_got _ _ _ _ Sh). pose proof (sh_served _ _ _ _ Sh). destruct (sent_nth e (gv_from g) ltac:(lia)) as (i & E & N). unfold from_job. rewrite N. apply nth_In. exact (sh_jobs _ _ _ _ Sh _ (nth_error_In _ _ E)).
Qed.
Lemma same_job g : matched e g -> from_job e g = gv_to g.
Proof. intros M. now apply nth_job. Qed.
Lemma len_judged g : len_of e g = judged (done_conv e g) (up_of e g) (rsp_fields (gv_out g)) (rsp_body (gv_out g)) (req_method (jobq jobs (gv_to g))) (rsp_status (gv_out g)).
Proof. reflexivity. Qed.
Lemma head_is g : matched e g -> cv_head (done_conv e g) = true <-> req_method (jobq jobs (gv_to g)) = Response.s_HEAD.
Proof. intros M. cbn [TRMake.done_conv cv_head]. rewrite (same_job _ M). apply bytes_eqb_eq. Qed.
Lemma usual_exact g : In g (x_given e) -> matched e g -> Usual e g -> (Faithful (done_conv e g) <-> ~ Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) /\ len_of e g <> UConvR3.CConflict).
Proof.
  intros I M [U1 U2 U3 U4]. rewrite len_judged. apply plain_exact; try assumption; try reflexivity; [exact (head_is _ M)|]. intros H. cbn in *. f_equal. exact (He _ (from_in _ I) H).
Qed.
Lemma bad_or_fits : (exists g, In g (x_given e) /\ (~ matched e g \/ Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) \/ len_of e g = UConvR3.CConflict)) \/
  forall g, In g (x_given e) -> matched e g /\ ~ Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) /\ len_of e g <> UConvR3.CConflict.
Proof.
  induction (x_given e) as [|g l IH]; [right; intros g []|]. destruct IH as [(g' & I & B)|IH]; [left; exists g'; split; [now right|exact B]|].
  assert (Q : (~ matched e g \/ Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) \/ len_of e g = UConvR3.CConflict) \/ (matched e g /\ ~ Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) /\ len_of e g <> UConvR3.CConflict)).
  { assert (M : matched e g \/ ~ matched e g) by (unfold matched; destruct (nth_error (x_sent e) (gv_from g)) as [k|]; [destruct (Nat.eq_dec k (gv_to g)) as [->|D]; [now left|right; congruence]|right; discriminate]).
    pose proof (mis_dec (jobr jobs site (from_job e g)) (gv_out g)) as D. change (cv_in (done_conv e g)) with (h1rsp (jobr jobs site (from_job e g))). change (cv_out (done_conv e g)) with (h1rsp (gv_out g)). destruct (len_of e g); destruct M as [M|M], D as [D|D]; try (left; tauto); try (left; right; right; reflexivity); right; repeat split; try assumption; discriminate. }
  destruct Q as [Q|Q]; [left; exists g; split; [now left|exact Q]|right]. intros g' [<-|I]; auto.
Qed.
(** The conflicts of v0.2 are the executions without a good history,
    neither more nor fewer. *)
Theorem conflicts_exact_made seal : (forall g, In g (x_given e) -> matched e g -> Usual e g) -> (UFinalI.FConf (see e seal) <-> ~ Good h).
Proof.
  intros U. rewrite (fconf_is _ _ _ P _ Sh), (good_is _ _ _ P _ _ R). split.
  - intros (g & I & B) H. destruct (H _ I) as [M F]. apply (usual_exact _ I M (U _ I M)) in F as [F1 F2]. destruct B as [B|[B|B]]; [exact (B M)|exact (F1 B)|exact (F2 B)].
  - intros N. destruct bad_or_fits as [B|K]; [exact B|]. exfalso. apply N. intros g I. destruct (K _ I) as (M & F). split; [exact M|]. now apply (usual_exact _ I M (U _ I M)).
Qed.
(** Of any gateway: what a Safe observation says. *)
Theorem safe_says : Named jobs e -> UFinalI.FSafe (see e false) -> TRMakeObs.Settled e /\ Boundary h /\ Attribution h /\ EndGrounded h /\
  (Good h <-> forall g, In g (x_given e) -> Faithful (done_conv e g)).
Proof.
  intros Nm F. apply (fsafe_is _ _ _ P _ Sh Nm) in F as [St F]. split; [exact St|]. split; [exact (always_bound _ _ _ P _ _ R)|]. split; [apply (attribution_is _ _ _ P _ _ R); intros g I; exact (proj1 (F _ I))|]. split; [exact (always_grounded _ _ _ P _ _ R)|].
  rewrite (good_is _ _ _ P _ _ R). split; [intros H g I; exact (proj2 (H _ I))|intros H g I; split; [exact (proj1 (F _ I))|exact (H _ I)]].
Qed.
Theorem safe_good : Named jobs e -> (forall g, In g (x_given e) -> Usual e g) -> UFinalI.FSafe (see e false) -> TRMakeObs.Settled e /\ Good h.
Proof.
  intros Nm U F. pose proof (proj1 (fsafe_is _ _ _ P _ Sh Nm) F) as [St K]. split; [exact St|]. apply (good_is _ _ _ P _ _ R). intros g I. destruct (K _ I) as (M & N & L). split; [exact M|]. apply (usual_exact _ I M (U _ I)). split; [exact N|]. rewrite L. discriminate.
Qed.
(** A conflict in an execution with a good history is a refused recoding,
    and nothing else. *)
Theorem refused_good seal : Good h -> UFinalI.FConf (see e seal) -> exists g r q x y, In g (x_given e) /\ gv_op g = Made r /\ (q = Content \/ q = Field ce_name) /\
  reply (cv_in (done_conv e g)) q = Some x /\ reply (cv_out (done_conv e g)) q = Some y /\ x <> y.
Proof.
  intros G C.  pose proof (proj1 (good_is _ _ _ P _ _ R) G) as H. apply (fconf_is _ _ _ P _ Sh) in C as (g & I & B). destruct (H _ I) as [M F]. destruct B as [B|[B|B]]; [destruct (B M)| |].
  - destruct (refused_is _ F B) as (r & q & x & y & O & Q & _ & Ex & Ey & D). exists g, r, q, x, y. auto 7.
  - assert (Q : len_of e g = UConvR3.COK) by (rewrite len_judged; apply length_right; try reflexivity; [exact (head_is _ M)|exact F]). rewrite Q in B. discriminate B.
Qed.
End One.
End System.
