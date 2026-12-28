(** * SD-TR: the content layer on executions, and HCC-X v0.2 beside it

    [TRInteg] on the domain of [TRMake].  All of this is on what is told
    and by whose leave; what is a desynchronization there is said in
    [TRSyncMake].

    - [allfit_is], [nonewrong_is]: every answer goes to its request and is
      [Fit]; none is [Wrong].
    - [conflicts_fit], [conflicts_nonewrong], [first_fit]: where v0.2
      agrees with [TRJoint.Good] it agrees with this layer, on both
      domains; for representations made for HEAD, under the premise that
      they are authorized, or up to open ones.
    - [refused_fit]: what v0.2 refuses and this layer accepts is an
      authorized conversion to another representation.
    - [fit_recoding] to [fit_no_judge]: the executions of [TRMakeEx] and
      [TRMakeRev] in this layer.
    - [head_two]: the same execution, with the same HEAD response, is right
      for one resource and wrong for another.
    - [unknown_fit]: the candidate of [TRMakeDark], with nothing on record
      of the responses, finds only true errors.
    - [enough], [get_enough]: a record of coding, length and authorization
      decides, if the content written is that of the representation; for a
      response with content the authorization need not be recorded.
      [need_coding], [need_length], [need_content], [head_two]: none of
      the four can be left out.
    - [allfit_in_step]: an execution that is right in this layer is in
      step. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response XOneView XOne XOneH1B XTwo TREnd TRRep TRConv TRJoint TRJointRun TRJointHcc TRMake TRMakeObs TRMakeJudge TRMakeEx TRMakeRev TRMakeDark TRSync TRSyncMake TRInteg.
From FvHttp Require H1Ser TRRun UFinalI UConvR3 TRHcc.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation len := List.length.

(** ** One conversion *)
Section Conv.
Variable src : sources.
Theorem fit_told v : cv_op v = Relay_ -> Fit src v -> ~ Misinformed (cv_in v) (cv_out v).
Proof. intros O [[H _ _] _] (q & x & y & Hq & Ex & Ey & D & N). destruct (H _ _ _ Hq Ex Ey D) as [X|X]; [exact (N X)|]. rewrite O in X. exact X. Qed.
(** A reader who is rightly told something else is told of an authorized
    conversion to another representation. *)
Theorem fit_recoded v : Fit src v -> Misinformed (cv_in v) (cv_out v) -> exists r b, cv_op v = Made r /\ basis src v = Some b /\ (cv_head v = false -> vf (cv_out v) <> None -> b <> r /\ src_may src (cv_in v) b r).
Proof.
  intros F M. destruct (cv_op v) as [|r] eqn:O; [destruct (fit_told v O F M)|]. pose proof (proj2 F) as Dv. unfold Derived in Dv. rewrite O in Dv. destruct Dv as (b & Eb & Dv). exists r, b. split; [reflexivity|]. split; [exact Eb|]. intros Hh Ne.
  assert (N : b <> r).
  { intros ->. unfold basis in Eb. rewrite Hh in Eb. destruct (vf (cv_in v)) as [f|] eqn:Ef; [|discriminate Eb]. destruct (vc (cv_in v)) as [c|] eqn:Ec; [|discriminate Eb]. injection Eb as Eb. subst r. destruct F as [[H1 H2 H3] _]. destruct M as (q & x & y & Hq & Ex & Ey & D & X). destruct (H1 _ _ _ Hq Ex Ey D) as [Y|Y]; [exact (X Y)|]. rewrite O in Y. destruct q as [| | |n|n]; cbn [replaced] in Y; try contradiction Y.
    - unfold content_of in H3. rewrite O, Hh in H3. cbn [reply] in Ex, Ey. rewrite Ec in Ex. rewrite H3 in Ey. cbn in Ex, Ey. congruence.
    - subst n. destruct (vf (cv_out v)) as [g|] eqn:Eg; [|now apply Ne]. destruct (H2 _ _ Ef eq_refl) as [Ds|(Z & _)]; [|congruence]. rewrite O in Ds. destruct Ds as [Cd _]. cbn [r_coding] in Cd. cbn [reply] in Ex, Ey. rewrite Ef in Ex. rewrite Eg in Ey. cbn [option_map] in Ex, Ey. pose proof (hears_ce _ _ Cd). congruence. }
  split; [exact N|]. destruct Dv as [X|X]; [destruct (N X)|exact X].
Qed.
(** Where nothing is recoded and no length is new, nothing has changed. *)
Theorem told_plain v f g : vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Plain v f g -> (Told v <-> Faithful v).
Proof.
  intros Ef Eg Pl. destruct (cv_op v) as [|r] eqn:O; [|exact (told_made _ _ O)]. split; [|apply told_describes]. unfold Plain in Pl. rewrite O in Pl. intros F. constructor; [exact (tl_told _ F)| |exact (tl_content _ F)]. intros f' g' X Y. assert (f' = f) by congruence. assert (g' = g) by congruence. subst. rewrite O. cbn [Describes]. split; [|exact Pl].
  destruct (tl_rep _ F _ _ X Y) as [D|(_ & D & _)]; [|exact D]. rewrite O in D. exact (proj1 D).
Qed.
Theorem plain_derived v f g : cv_head v = false -> vf (cv_in v) = Some f -> Plain v f g -> Derived src v /\ ~ Barred src v.
Proof.
  intros Hh Ef Pl. unfold Plain in Pl. unfold Derived, Barred, basis. rewrite Hh, Ef. destruct (cv_op v) as [|r]; [split; [exact I|exact (fun x => x)]|]. destruct Pl as (Cd & [Z|Z] & _); [congruence|]. rewrite Z.
  assert (E : Rep (coding f) (r_data r) = r) by (destruct r; cbn in *; congruence). rewrite E. split; [exists r; auto|intros (b & [= <-] & N & _); now apply N].
Qed.
End Conv.

(** ** Gateways that make representations *)
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Hypothesis He : forall q, In q jobs -> is_head q = true -> rsp_body (site q) = [].
Variable src : sources.
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).
Local Abbreviation see := (TRMakeObs.see jobs site).
Theorem allfit_is e h : Realizes e h -> (AllFit src h <-> forall g, In g (x_given e) -> matched e g /\ Fit src (done_conv e g)).
Proof.
  intros R. unfold AllFit, GoodBy, Converts. rewrite (attribution_is _ _ _ P _ _ R), (says_convs _ _ _ _ _ R). split.
  - intros (_ & A & T & _) g I. split; [exact (A _ I)|]. apply T. now apply in_map.
  - intros H. split; [exact (always_bound _ _ _ P _ _ R)|]. split; [intros g I; exact (proj1 (H _ I))|]. split; [|exact (always_grounded _ _ _ P _ _ R)]. intros v I. apply in_map_iff in I as (g & <- & I). exact (proj2 (H _ I)).
Qed.
Theorem fit_verdict e h h' : Realizes e h -> Realizes e h' -> AllFit src h -> AllFit src h'.
Proof. intros R R' G. apply (allfit_is _ _ R'). exact (proj1 (allfit_is _ _ R) G). Qed.
Theorem nonewrong_is e h : Realizes e h -> (NoneWrong src h <-> forall g, In g (x_given e) -> matched e g /\ ~ Wrong src (done_conv e g)).
Proof.
  intros R. unfold NoneWrong, GoodBy, Converts. rewrite (attribution_is _ _ _ P _ _ R), (says_convs _ _ _ _ _ R). split.
  - intros (_ & A & T & _) g I. split; [exact (A _ I)|]. apply (T (done_conv e g)). now apply in_map.
  - intros H. split; [exact (always_bound _ _ _ P _ _ R)|]. split; [intros g I; exact (proj1 (H _ I))|]. split; [|exact (always_grounded _ _ _ P _ _ R)]. intros v I. apply in_map_iff in I as (g & <- & I). exact (proj2 (H _ I)).
Qed.
Section One.
Variables (e : ex) (h : hist).
Hypothesis R : Realizes e h.
Hypothesis U : forall g, In g (x_given e) -> matched e g -> Usual jobs site e g.
(** Premise of the domain: what is made for HEAD is authorized. *)
Definition Vouched : Prop := forall g, In g (x_given e) -> matched e g -> cv_head (done_conv e g) = true -> Derived src (done_conv e g).
Theorem usual_same : Vouched -> (AllFit src h <-> Good h).
Proof.
  intros V. rewrite (allfit_is _ _ R), (good_is _ _ _ P _ _ R). split; intros H g I; destruct (H _ I) as [M F]; (split; [exact M|]); pose proof (told_plain (done_conv e g) _ _ eq_refl eq_refl (us_plain _ _ _ _ (U _ I M))) as T.
  - apply T. exact (proj1 F).
  - split; [now apply T|]. destruct (cv_head (done_conv e g)) eqn:Hd; [exact (V _ I M Hd)|]. exact (proj1 (plain_derived src _ _ _ Hd eq_refl (us_plain _ _ _ _ (U _ I M)))).
Qed.
Theorem conflicts_fit seal : Vouched -> (UFinalI.FConf (see e seal) <-> ~ AllFit src h).
Proof. intros V. rewrite (usual_same V). exact (conflicts_exact_made _ _ _ P He _ _ R seal U). Qed.
(** Without the premise, up to what is open. *)
Theorem conflicts_nonewrong seal : (forall g, In g (x_given e) -> matched e g -> cv_head (done_conv e g) = true -> ~ Barred src (done_conv e g)) -> (UFinalI.FConf (see e seal) <-> ~ NoneWrong src h).
Proof.
  intros V. rewrite (conflicts_exact_made _ _ _ P He _ _ R seal U). assert (Q : Good h <-> NoneWrong src h); [|now rewrite Q].
  rewrite (nonewrong_is _ _ R), (good_is _ _ _ P _ _ R). split; intros H g I; destruct (H _ I) as [M F]; (split; [exact M|]); pose proof (told_plain (done_conv e g) _ _ eq_refl eq_refl (us_plain _ _ _ _ (U _ I M))) as T.
  - intros [X|X]; [apply X; now apply T|]. destruct (cv_head (done_conv e g)) eqn:Hd; [exact (V _ I M Hd X)|]. exact (proj2 (plain_derived src _ _ _ Hd eq_refl (us_plain _ _ _ _ (U _ I M))) X).
  - apply (usual_exact _ _ _ He _ _ R _ I M (U _ I M)). assert (K : ~ ~ Faithful (done_conv e g)) by (intros K; apply F; left; intros K'; apply K; now apply T). rewrite (usual_exact _ _ _ He _ _ R _ I M (U _ I M)) in K. split; intros X; apply K; intros [A B]; auto.
Qed.
Theorem safe_fit : Vouched -> Named jobs e -> (forall g, In g (x_given e) -> Usual jobs site e g) -> UFinalI.FSafe (see e false) -> TRMakeObs.Settled e /\ AllFit src h.
Proof. intros V Nm U' S. destruct (safe_good _ _ _ P He _ _ R Nm U' S) as [St G]. split; [exact St|]. now apply (usual_same V). Qed.
End One.
Section Any.
Variables (e : ex) (h : hist).
Hypothesis R : Realizes e h.
Theorem refused_fit seal : AllFit src h -> UFinalI.FConf (see e seal) -> exists g r b, In g (x_given e) /\ gv_op g = Made r /\ Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) /\ basis src (done_conv e g) = Some b /\
  (cv_head (done_conv e g) = false -> b <> r /\ src_may src (cv_in (done_conv e g)) b r).
Proof.
  intros G C. pose proof (shape_of _ _ _ _ _ R) as Sh. pose proof (proj1 (allfit_is _ _ R) G) as H. apply (fconf_is _ _ _ P _ Sh) in C as (g & I & Bad). destruct (H _ I) as [M F]. destruct Bad as [X|[X|X]]; [destruct (X M)| |].
  - destruct (fit_recoded src _ F X) as (r & b & O & Eb & K). exists g, r, b. split; [exact I|]. split; [exact O|]. split; [exact X|]. split; [exact Eb|]. intros Hd. apply K; [exact Hd|discriminate].
  - exfalso. destruct (told_new _ (proj1 F)) as [Fa|(O & f & g' & c & Hd & Eg & L & _)].
    + assert (Q : len_of jobs site e g = UConvR3.COK) by (rewrite (len_judged jobs site); apply length_right; try reflexivity; [exact (head_is _ _ _ _ M)|exact Fa]). congruence.
    + pose proof (fit_told src _ O F) as Nm. destruct Hd as (Hh & Ef & Ec). cbn [TRMake.done_conv cv_in cv_out cv_op cv_head h1rsp vf vc] in *. injection Eg as <-. injection Ec as Ec.
      assert (Bd : rsp_body (gv_out g) = c).
      { destruct (list_eq_dec Byte.byte_eq_dec c (rsp_body (gv_out g))) as [Q|Q]; [now symmetry|]. destruct Nm. exists Content, (Says c), (Says (rsp_body (gv_out g))). split; [exact Logic.I|]. split; [cbn; now rewrite Ec|]. split; [reflexivity|]. split; [congruence|exact (fun x => x)]. }
      unfold len_of in X. rewrite L, Bd in X. unfold UConvR3.cl_judge in X. destruct (UConvR3.list_eqb _ _); [discriminate X|]. destruct (UConvR3.forbidden _); [discriminate X|]. rewrite O in X. cbn [log_len UConvR3.ev_len] in X. destruct (UConvR3.bodiless_meaning _); [discriminate X|].
      rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in X. discriminate X.
Qed.
(** With nothing on record of the responses that were read, whatever the
    candidate of [TRMakeDark] finds wrong is wrong, of any gateway and by
    any relation of authority. *)
Theorem unknown_fit seal : RConf (TRMakeObs.dim jobs site e seal) -> ~ NoneWrong src h.
Proof.
  intros C S. apply (dim_rconf _ _ _ P _ _ (shape_of _ _ _ _ _ R)) in C as (g & I & N). exact (N (proj1 (proj1 (nonewrong_is _ _ R) S _ I))).
Qed.
Theorem allfit_in_step : AllFit src h -> InStep Realizes e.
Proof.
  intros G. exists h. split; [exact R|]. apply (sync_is _ _ _ P _ _ R). intros g I. destruct (proj1 (allfit_is _ _ R) G _ I) as [M F]. split; [exact M|exact (fit_kind _ _ F)].
Qed.
End Any.
End System.

(** ** The first domain, where all is relayed *)
Theorem run_fit src jobs e h : TRRun.Walk jobs (fst e) (snd e) -> TRJointHcc.Realizes jobs e h -> (AllFit src h <-> Good h).
Proof.
  intros W H. destruct (run_parts _ _ _ W H) as (Bd & T & G & _). destruct H as (r & Jn). pose proof (proj2 (joined_transforms _ _ _ _ _ W Jn)) as O. split.
  - intros (_ & A & _ & _). split; [exact Bd|]. split; [exact A|]. split; [exact T|exact G].
  - apply fit_relays. exact O.
Qed.
Theorem first_fit src jobs f : forall e, TRHcc.FDom jobs e -> Shows_ e f -> (UFinalI.FConf f <-> ~ exists h, TRJointHcc.Realizes jobs e h /\ AllFit src h).
Proof.
  intros e D S. rewrite (conflicts_exact _ _ _ D S). pose proof (proj1 (proj1 D)) as W. split; intros N (h & H & G); apply N; exists h; (split; [exact H|]); now apply (run_fit src _ _ _ W H).
Qed.

(** ** The executions seen before *)
Local Abbreviation J2 := [head_q; get_q].
Local Abbreviation made i o out := (done_conv J2 shelf (ended_ i o out) (Give i 0 o out)).
(** What the contents of the examples decode to, and the representation
    that a site would have sent to GET, as evidence for HEAD. *)
Definition codec (cs : list bytes) (c : bytes) : option bytes := if list_eq_dec (list_eq_dec Byte.byte_eq_dec) cs (r_coding in_gzip) then if list_eq_dec Byte.byte_eq_dec c (r_data in_gzip) then Some (B "data") else table cs c else if list_eq_dec (list_eq_dec Byte.byte_eq_dec) cs (r_coding in_br) then if list_eq_dec Byte.byte_eq_dec c (r_data in_br) then Some (B "data") else None else None.
Definition behind (site : request -> response) (_ : nat * nat) : option rep := Some (Rep (coding (rsp_fields (site get_q))) (rsp_body (site get_q))).
Definition with_site site := recoding codec (behind site).
Definition without := recoding codec (fun _ => None).
Lemma fit_one able src i o out h : TRMake.Realizes J2 shelf able (ended_ i o out) h -> (AllFit src h <-> Fit src (made i o out)).
Proof.
  intros R. rewrite (allfit_is _ _ _ proper_shelf _ _ _ R). split; [intros H; exact (proj2 (H _ (or_introl eq_refl)))|]. intros F g [<-|[]]. split; [reflexivity|exact F].
Qed.
Lemma sound_one able src i o out h : TRMake.Realizes J2 shelf able (ended_ i o out) h -> (NoneWrong src h <-> ~ Wrong src (made i o out)).
Proof.
  intros R. rewrite (nonewrong_is _ _ _ proper_shelf _ _ _ R). split; [intros H; exact (proj2 (H _ (or_introl eq_refl)))|]. intros F g [<-|[]]. split; [reflexivity|exact F].
Qed.
(** A right recoding: good, of GET without further evidence, of HEAD with
    evidence; without evidence that of HEAD is neither good nor wrong. *)
Local Abbreviation recoded i := (ended_ i (Made in_br) (edit (jobq J2 i) (shelf (jobq J2 i)) (Made in_br) New New)).
Lemma recoded_faithful i : i < 2 -> Faithful (made i (Made in_br) (edit (jobq J2 i) (shelf (jobq J2 i)) (Made in_br) New New)).
Proof. intros L. destruct (recoding_refused i L) as (_ & (h' & R' & G) & _). exact (proj2 (proj1 (good_is _ _ _ proper_shelf _ _ R') G _ (or_introl eq_refl))). Qed.
Theorem fit_recoding i h : i < 2 -> TRMake.Realizes J2 shelf careful (recoded i) h -> AllFit (with_site shelf) h /\ UFinalI.FViol (TRMakeObs.see J2 shelf (recoded i) false).
Proof.
  intros L R. split; [|exact (proj2 (proj2 (recoding_refused i L)))]. apply (fit_one _ _ _ _ _ _ R). erewrite fit_made by reflexivity. split; [now apply recoded_faithful|].
  eexists. split; [destruct i as [|[|i]]; [reflexivity|reflexivity|lia]|]. right. exists (B "data"). split; destruct i as [|[|i]]; try lia; vm_compute; reflexivity.
Qed.
Theorem fit_recoding_get h : TRMake.Realizes J2 shelf careful (recoded asks_get) h -> AllFit without h.
Proof.
  intros R. apply (fit_one _ _ _ _ _ _ R). erewrite fit_made by reflexivity. split; [apply (recoded_faithful 1); lia|]. eexists. split; [reflexivity|]. right. exists (B "data"). split; vm_compute; reflexivity.
Qed.
Theorem fit_recoding_head h : TRMake.Realizes J2 shelf careful (recoded asks_head) h -> ~ AllFit without h /\ NoneWrong without h.
Proof.
  intros R. destruct (head_open without (made asks_head (Made in_br) (edit head_q (shelf head_q) (Made in_br) New New)) in_br eq_refl eq_refl eq_refl) as [N O]. split; [intros G; exact (N (proj1 (fit_one _ _ _ _ _ _ R) G))|].
  apply (sound_one _ _ _ _ _ _ R). apply (open_neither without). apply O. apply (recoded_faithful 0). lia.
Qed.
(** Stray content is known to be wrong. *)
Theorem fit_stray h : TRMake.Realizes J2 shelf careful (ended_ asks_get (Made stray) (edit get_q (shelf get_q) (Made stray) New New)) h -> Good h /\ ~ NoneWrong without h.
Proof.
  intros R. destruct stray_passes as (_ & (h' & R' & G) & _). split; [exact (one_verdict _ _ _ proper_shelf _ _ _ R' R G)|]. intros S. apply (sound_one _ _ _ _ _ _ R) in S. apply S. right. eexists. split; [reflexivity|]. split; [intros X; vm_compute in X; discriminate X|]. exists (B "data"), (B "else"). split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|discriminate].
Qed.
(** The length given to content sent on is accepted. *)
Theorem fit_length src : let v o := Conv 0 (0, 0) false o (h1rsp stream_) (h1rsp whole) in ~ Faithful (v Relay_) /\ Fit src (v Relay_) /\ Fit src (v (Made (Rep [B "gzip"] (B "hello")))).
Proof.
  intros v. destruct length_added as (N & F & _). split; [exact N|]. assert (F' : Fit src (v (Made (Rep [B "gzip"] (B "hello"))))).
  { erewrite fit_made by reflexivity. split; [exact F|]. eexists. split; [reflexivity|]. left. vm_compute. reflexivity. }
  split; [|exact F']. refine (proj2 (proj1 (one_name src (v Relay_) loose (rsp_fields whole) (B "hello") (B "hello") _ eq_refl eq_refl _)) _); [split; [reflexivity|]; split; reflexivity|left; vm_compute; reflexivity|exact F'].
Qed.
(** The old length is wrong by any relation, whether the coding is new or
    not; v0.2 finds the first Safe. *)
Lemma bad_describes src v r f g : cv_op v = Made r -> vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> ~ Describes f (Made r) g -> Wrong src v.
Proof. intros O Ef Eg N. left. intros T. apply (told_made _ _ O) in T. pose proof (fa_rep _ T _ _ Ef Eg) as D. rewrite O in D. exact (N D). Qed.
Theorem fit_old_length src h : TRMake.Realizes J2 shelf editor (ended_ asks_head (Made in_gzip) kept5) h -> ~ NoneWrong src h /\ UFinalI.FSafe (TRMakeObs.see J2 shelf (ended_ asks_head (Made in_gzip) kept5) false).
Proof.
  intros R. split; [|exact (proj1 (proj2 old_length_reached))]. intros S. apply (sound_one _ _ _ _ _ _ R) in S. apply S. eapply (bad_describes _ _ in_gzip); [reflexivity|reflexivity|reflexivity|]. intros [_ [E|E]]; vm_compute in E; discriminate E.
Qed.
Theorem fit_old_recoded src h : TRMake.Realizes J2 shelf editor (ended_ asks_head (Made in_br) (edit head_q (shelf head_q) (Made in_br) New Old)) h -> ~ NoneWrong src h.
Proof.
  intros R S. apply (sound_one _ _ _ _ _ _ R) in S. apply S. eapply (bad_describes _ _ in_br); [reflexivity|reflexivity|reflexivity|]. intros [_ [E|E]]; vm_compute in E; discriminate E.
Qed.
(** An answer to another request is wrong whatever it says. *)
Theorem fit_astray src h : TRMake.Realizes J2 shelf editor astray h -> ~ NoneWrong src h.
Proof. intros R S. pose proof (proj1 (proj1 (nonewrong_is _ _ _ proper_shelf _ _ _ R) S _ (or_introl eq_refl))) as M. discriminate M. Qed.
(** Two executions with one observation: with the evidence for HEAD one is
    good and the other wrong, and so no judge of the observation is right. *)
Theorem fit_seen : (exists h, TRMake.Realizes J2 shelf editor right_e h /\ AllFit (with_site shelf) h) /\ exists h, TRMake.Realizes J2 shelf editor wrong_e h /\ ~ NoneWrong (with_site shelf) h.
Proof.
  destruct same_seen as (_ & (h' & R') & _ & (h & R & G) & _). split.
  - exists h. split; [exact R|]. apply (fit_one _ _ _ _ _ _ R). erewrite fit_made by reflexivity. split; [exact (proj2 (proj1 (good_is _ _ _ proper_shelf _ _ R) G _ (or_introl eq_refl)))|]. eexists. split; [reflexivity|]. right. exists (B "data"). split; vm_compute; reflexivity.
  - exists h'. split; [exact R'|]. intros S. apply (sound_one _ _ _ _ _ _ R') in S. apply S. eapply (bad_describes _ _ in_br); [reflexivity|reflexivity|reflexivity|]. intros [E _]. vm_compute in E. discriminate E.
Qed.
Theorem fit_no_judge : ~ exists judge : UFinalI.obsF -> Prop, forall e h, TRMake.Realizes J2 shelf editor e h -> (judge (TRMakeObs.see J2 shelf e false) <-> AllFit (with_site shelf) h).
Proof.
  intros (j & H). destruct fit_seen as ((h & R & G) & h' & R' & N). apply N. apply (good_sound _ (recoding_apart _ _)). apply (H _ _ R'). rewrite <- (proj1 (proj2 (proj2 same_seen)) false). now apply (H _ _ R).
Qed.
(** The violation that v0.2 reports of a right execution of which the
    responses are not on record is a gap for the candidate. *)
Theorem fit_unknown : exists h, TRMake.Realizes J2 shelf editor right_e h /\ AllFit (with_site shelf) h /\ UFinalI.FViol (TRMakeObs.dim J2 shelf right_e false) /\ RGap (TRMakeObs.dim J2 shelf right_e false).
Proof. destruct (proj1 fit_seen) as (h & R & G). exists h. split; [exact R|]. split; [exact G|]. exact (proj2 (proj2 (proj2 false_violation))). Qed.

(** ** Where the representation for HEAD came from 
    One execution and one history; the two sites give the same response to
    HEAD, and other content to GET.  For one site the answer is right, for
    the other it is wrong. *)
Theorem head_two h : TRMake.Realizes J2 shelf careful (recoded asks_head) h -> shelf head_q = shelf2 head_q /\ AllFit (with_site shelf) h /\ ~ NoneWrong (with_site shelf2) h.
Proof.
  intros R. split; [exact (proj1 head_origin_unseen)|]. split; [exact (proj1 (fit_recoding 0 h ltac:(lia) R))|]. intros S. apply (sound_one _ _ _ _ _ _ R) in S. apply S. right. eexists. split; [reflexivity|]. split; [intros X; vm_compute in X; discriminate X|]. exists (B "else"), (B "data"). split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|discriminate].
Qed.

(** ** What evidence is enough *)
(** The rule on a response and the record of coding and length. *)
Definition RecordRule (ev : option (list bytes * nat)) (v : conv) : Prop :=
  (forall q x y, his (cv_in v) q -> reply (cv_in v) q = Some x -> reply (cv_out v) q = Some y -> x <> y -> excused (cv_out v) q \/ (ev <> None /\ (q = Content \/ q = Field ce_name))) /\
  forall f g, vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Joint f g ev \/ (ev = None /\ coding g = coding f /\ exists c, Heard v f c /\ lens g = [H1Ser.dec (len c)]).
Lemma log_none o : log_both o = None <-> o = Relay_.
Proof. destruct o; split; intros E; try discriminate E; reflexivity. Qed.
Theorem enough src v : content_of v -> (Fit src v <-> RecordRule (log_both (cv_op v)) v /\ Derived src v).
Proof.
  intros W. unfold Fit. assert (Q : forall q, replaced (cv_op v) q <-> (log_both (cv_op v) <> None /\ (q = Content \/ q = Field ce_name))).
  { intros q. destruct (cv_op v) as [|r]; cbn; [split; [intros []|intros [N _]; now apply N]|]. destruct q as [| | |n|n]; split; try (intros K; contradiction K); try (intros [_ [E|E]]; discriminate E); intros K; try exact I; try (split; [discriminate|now left]).
    - subst n. split; [discriminate|now right].
    - destruct K as [_ [E|E]]; [discriminate E|now injection E]. }
  assert (K : Told v <-> RecordRule (log_both (cv_op v)) v); [|now rewrite K]. split.
  - intros [F1 F2 _]. split; [intros q x y H Ex Ey D; destruct (F1 _ _ _ H Ex Ey D) as [X|X]; [now left|right; now apply Q]|]. intros f g Ef Eg. destruct (F2 _ _ Ef Eg) as [X|(X & Y)]; [left; now apply joint_exact|right; split; [now apply log_none|exact Y]].
  - intros [A1 A2]. constructor; [intros q x y H Ex Ey D; destruct (A1 _ _ _ H Ex Ey D) as [X|X]; [now left|right; now apply Q]| |exact W]. intros f g Ef Eg. destruct (A2 _ _ Ef Eg) as [X|(X & Y)]; [left; now apply joint_exact|right; split; [now apply log_none|exact Y]].
Qed.
(** With content, the representation made is the one that is read off the
    answer and the coding on record: nothing else need be recorded. *)
Theorem get_enough src v v' : cv_head v = false -> content_of v -> content_of v' -> cv_in v' = cv_in v -> cv_out v' = cv_out v -> cv_head v' = cv_head v -> log_both (cv_op v') = log_both (cv_op v) -> (Fit src v' <-> Fit src v).
Proof.
  intros Hh C C' Ei Eo Eh L. assert (O : cv_op v' = cv_op v).
  { unfold content_of in *. rewrite Eh, Hh, Eo in C'. rewrite Hh in C. destruct (cv_op v) as [|[a d]], (cv_op v') as [|[a' d']]; cbn in *; congruence. }
  assert (K : forall u u', cv_head u = false -> cv_in u' = cv_in u -> cv_out u' = cv_out u -> cv_head u' = cv_head u -> cv_op u' = cv_op u -> Fit src u -> Fit src u').
  { intros [t k b o i w] [t' k' b' o' i' w'] H E1 E2 E3 E4. cbn in *. subst. intros [[T1 T2 T3] D]. split; [constructor; [exact T1|exact T2|exact T3]|exact D]. }
  split; apply K; congruence.
Qed.
(** For HEAD, a relation that allows all still needs coding and length. *)
Definition all_may := Sources (fun _ _ _ => True) (fun _ _ _ => False) (behind shelf).
Local Abbreviation headed o out := (Conv 0 (0, 0) true o (h1rsp (shelf head_q)) (h1rsp out)).
Theorem need_coding : let out := edit head_q (shelf head_q) (Made in_gzip) New New in
  log_len (Made in_gzip) = log_len (Made in_br) /\ content_of (headed (Made in_br) out) /\ Fit all_may (headed (Made in_gzip) out) /\ Wrong all_may (headed (Made in_br) out).
Proof.
  intros out. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split.
  - erewrite fit_made by reflexivity. split; [|eexists; split; [reflexivity|right; exact I]]. apply (careful_faithful head_q). exists New, New. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|discriminate].
  - eapply (bad_describes _ _ in_br); [reflexivity|reflexivity|reflexivity|]. intros [E _]. vm_compute in E. discriminate E.
Qed.
Theorem need_length : let out := edit head_q (shelf head_q) (Made in_gzip) New New in let long := Rep (r_coding in_gzip) (B "hello") in
  content_of (headed (Made long) out) /\ Fit all_may (headed (Made in_gzip) out) /\ Wrong all_may (headed (Made long) out).
Proof.
  intros out long. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 need_coding)))|]. eapply (bad_describes _ _ long); [reflexivity|reflexivity|reflexivity|]. intros [_ [E|E]]; vm_compute in E; discriminate E.
Qed.
(** With content, that what was written is what was made must be known:
    coding and length do not tell. *)
Theorem need_content : let g := shelf get_q in let v := Conv 0 (0, 0) false (Made (Rep [B "gzip"] (B "hello"))) (h1rsp g) (h1rsp (edit get_q g (Made stray) New New)) in
  RecordRule (log_both (cv_op v)) v /\ Derived without v /\ ~ Fit without v.
Proof.
  intros g v. destruct allowed_blind as (_ & [A1 A2] & _). split; [split; [exact A1|intros a b Ea Eb; left; exact (A2 _ _ Ea Eb)]|]. split; [eexists; split; [reflexivity|]; left; vm_compute; reflexivity|]. intros [T _]. pose proof (tl_content _ T) as C. vm_compute in C. discriminate C.
Qed.
