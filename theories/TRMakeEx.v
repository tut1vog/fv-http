(** * SD-TR: gateways that make representations: what is reachable (TR59, TR60, TR61) *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink
  HFXPairEx XOneView XOne XTwo TREnd TRRep TRConv TRJoint TRMake TRMakeObs TRMakeJudge.
From FvHttp Require H1Ser RSer SNField HFField RField5 UConvR UConvR3 UObsC UFinalI UTargetRT.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation len := List.length.

(** ** An editor
    A gateway that relays the content, or puts that of a representation
    of its own in its place, and chooses for Content-Encoding and
    Content-Length, each by itself, whether the field stays, is written
    anew or is left out.  All else it copies. *)
Inductive pick := Old | New | Off.
Definition says (n : bytes) (f : field) : bool := bytes_eqb (lower (fst f)) n.
Definition others (fs : list field) : list field := filter (fun f => negb (says ce_name f) && negb (says UObsC.cl_name f)) fs.
Definition ce_field (c : bytes) : field := (B "Content-Encoding", c).
Definition cl_field (n : nat) : field := (H1Ser.s_Content_Length, H1Ser.dec n).
Definition ce_part (o : op) (p : pick) (fs : list field) : list field :=
  match p, o with Old, _ => filter (says ce_name) fs | New, Made r => map ce_field (r_coding r) | _, _ => [] end.
Definition cl_part (o : op) (p : pick) (fs : list field) : list field :=
  match p, o with Old, _ => filter (says UObsC.cl_name) fs | New, Made r => [cl_field (len (r_data r))] | _, _ => [] end.
Definition edited (o : op) (pc pl : pick) (fs : list field) : list field := others fs ++ ce_part o pc fs ++ cl_part o pl fs.
Definition edit (q : request) (r : response) (o : op) (pc pl : pick) : response :=
  mkResponse (rsp_version r) (rsp_status r) (rsp_reason r) (edited o pc pl (rsp_fields r))
    (match o with Relay_ => rsp_body r | Made m => if is_head q then [] else r_data m end) (rsp_trailers r).
(** Any choice. *)
Definition editor (q : request) (r : response) (o : op) (out : response) : Prop := exists pc pl, out = edit q r o pc pl.
(** The choices that go with what it did: the fields of the response it
    relays, those of the representation it made, and no length is always
    allowed.  A coding is a name: it is read back as it was written. *)
Definition clean (r : rep) : Prop := list_elems (r_coding r) = r_coding r.
Definition careful (q : request) (r : response) (o : op) (out : response) : Prop :=
  exists pc pl, out = edit q r o pc pl /\ match o with Relay_ => pc = Old /\ pl <> New | Made m => clean m /\ pc = New /\ pl <> Old end.
Lemma values_app n l l' : field_values n (l ++ l') = field_values n l ++ field_values n l'.
Proof. unfold field_values. now rewrite filter_app, map_app. Qed.
Lemma values_same n l : field_values n (filter (says n) l) = field_values n l.
Proof. unfold field_values, says. induction l as [|f l IH]; [reflexivity|]. cbn. destruct (bytes_eqb (lower (fst f)) n) eqn:E; cbn; rewrite ?E; cbn; now rewrite IH. Qed.
Lemma values_none n (g : field -> bool) l : (forall f, g f = true -> says n f = false) -> field_values n (filter g l) = [].
Proof. intros H. unfold field_values. induction l as [|f l IH]; [reflexivity|]. cbn. destruct (g f) eqn:E; [|exact IH]. cbn. pose proof (H _ E) as K. unfold says in K. now rewrite K. Qed.
Lemma values_kept n (g : field -> bool) l : (forall f, says n f = true -> g f = true) -> field_values n (filter g l) = field_values n l.
Proof. intros H. unfold field_values. induction l as [|f l IH]; [reflexivity|]. cbn. destruct (g f) eqn:E; cbn; destruct (bytes_eqb (lower (fst f)) n) eqn:K; cbn; rewrite ?IH; try reflexivity. pose proof (H f K). congruence. Qed.
Lemma says_not n n' f : n <> n' -> says n f = true -> says n' f = false.
Proof. unfold says. intros D E. apply bytes_eqb_eq in E. rewrite E. destruct (bytes_eqb n n') eqn:K; [apply bytes_eqb_eq in K; contradiction|reflexivity]. Qed.
Lemma two_names : ce_name <> UObsC.cl_name.
Proof. vm_compute. discriminate. Qed.
Lemma made_values n cs : field_values n (map ce_field cs) = if bytes_eqb ce_name n then cs else [].
Proof.
  unfold field_values. induction cs as [|c cs IH]; [now destruct (bytes_eqb _ _)|]. cbn [map filter]. change (lower (fst (ce_field c))) with ce_name. destruct (bytes_eqb ce_name n); [cbn; now f_equal|exact IH].
Qed.
Lemma edit_ce o pc pl fs : field_values ce_name (edited o pc pl fs) = match pc, o with Old, _ => field_values ce_name fs | New, Made m => r_coding m | _, _ => [] end.
Proof.
  unfold edited. rewrite !values_app. unfold others. rewrite values_none by (intros f H; apply andb_true_iff in H as [H _]; now apply negb_true_iff in H). cbn [app].
  assert (E : field_values ce_name (cl_part o pl fs) = []) by (unfold cl_part; destruct pl, o; try reflexivity; try (apply values_none; intros f H; exact (says_not _ _ _ (fun E => two_names (eq_sym E)) H))). rewrite E, app_nil_r.
  unfold ce_part. destruct pc, o; try reflexivity; try apply values_same. rewrite made_values. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
Qed.
Lemma edit_cl o pc pl fs : lens (edited o pc pl fs) = match pl, o with Old, _ => lens fs | New, Made m => [H1Ser.dec (len (r_data m))] | _, _ => [] end.
Proof.
  unfold lens. unfold edited. rewrite !values_app. unfold others. rewrite values_none by (intros f H; apply andb_true_iff in H as [_ H]; now apply negb_true_iff in H). cbn [app].
  assert (E : field_values UObsC.cl_name (ce_part o pc fs) = []) by (unfold ce_part; destruct pc, o; try reflexivity; try (apply values_none; intros f H; exact (says_not _ _ _ two_names H)); rewrite made_values; reflexivity). rewrite E. cbn [app].
  unfold cl_part. destruct pl, o; try reflexivity; apply values_same.
Qed.
Lemma edit_other o pc pl fs n : n <> ce_name -> n <> UObsC.cl_name -> field_values n (edited o pc pl fs) = field_values n fs.
Proof.
  intros N1 N2. unfold edited. rewrite !values_app. unfold others. rewrite values_kept by (intros f H; now rewrite (says_not _ _ _ N1 H), (says_not _ _ _ N2 H)).
  assert (E1 : field_values n (ce_part o pc fs) = []).
  { unfold ce_part. destruct pc, o; try reflexivity; try (apply values_none; intros f H; exact (says_not _ _ _ (fun E => N1 (eq_sym E)) H)). rewrite made_values. destruct (bytes_eqb ce_name n) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity]. }
  assert (E2 : field_values n (cl_part o pl fs) = []).
  { unfold cl_part. destruct pl, o; try reflexivity; try (apply values_none; intros f H; exact (says_not _ _ _ (fun E => N2 (eq_sym E)) H)). unfold field_values. cbn [filter]. change (lower (fst (cl_field (len (r_data r))))) with UObsC.cl_name. destruct (bytes_eqb UObsC.cl_name n) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity]. }
  now rewrite E1, E2, !app_nil_r.
Qed.
(** A careful editor converts rightly, for every site and every request:
    this is a fact of that gateway, not of what a history is. *)
Theorem careful_faithful q r o out i k : careful q r o out -> Faithful (Conv i k (is_head q) o (h1rsp r) (h1rsp out)).
Proof.
  intros (pc & pl & -> & H). constructor; cbn [cv_in cv_out cv_op cv_head].
  - intros a x y Hq Ex Ey D. destruct a as [| | |n|n]; cbn [reply h1rsp vrole vm vf vc vtr option_map] in Ex, Ey; injection Ex as <-; injection Ey as <-.
    + destruct (D eq_refl).
    + destruct (D eq_refl).
    + right. destruct o; [destruct (D eq_refl)|exact I].
    + cbn [his] in Hq. specialize (Hq _ eq_refl). destruct (list_eq_dec Byte.byte_eq_dec n ce_name) as [->|N1].
      * destruct o as [|m]; [|right; reflexivity]. destruct H as [-> _]. destruct D. unfold hears. now rewrite edit_ce.
      * destruct (list_eq_dec Byte.byte_eq_dec n UObsC.cl_name) as [->|N2]; [unfold UConvR.e2e_r in Hq; rewrite !andb_true_iff in Hq; destruct Hq as [_ Hq]; vm_compute in Hq; discriminate Hq|]. destruct D. unfold hears. now rewrite edit_other.
    + destruct (D eq_refl).
  - intros f g [= <-] [= <-]. destruct o as [|m]; cbn [Describes].
    + destruct H as [-> H]. split; [unfold coding; now rewrite edit_ce|]. rewrite edit_cl. destruct pl; [now left|congruence|now right].
    + destruct H as (C & -> & H). split; [unfold coding; rewrite edit_ce; exact C|]. rewrite edit_cl. destruct pl; [congruence|now left|now right].
  - destruct o as [|m]; [exact I|reflexivity].
Qed.
Theorem careful_right jobs site : forall e h, Realizes jobs site careful e h -> Transformation h.
Proof. apply right_maker. intros q o out _ C i k. now apply careful_faithful. Qed.
(** Every careful editor is an editor, so its executions are executions. *)
Lemma step_more jobs site (a a' : request -> response -> op -> response -> Prop) : (forall q r o out, a q r o out -> a' q r o out) -> forall e m e', Step jobs site a e m e' -> Step jobs site a' e m e'.
Proof. intros H e m e' [| | |]; constructor; auto. Qed.
Theorem more_ways jobs site (a a' : request -> response -> op -> response -> Prop) : (forall q r o out, a q r o out -> a' q r o out) -> forall e h, Realizes jobs site a e h -> Realizes jobs site a' e h.
Proof. intros H e h. induction 1 as [|e h m e' _ IH St]; [constructor|]. econstructor; [exact IH|exact (step_more _ _ _ _ H _ _ _ St)]. Qed.
Theorem careful_edits q r o out : careful q r o out -> editor q r o out.
Proof. intros (pc & pl & E & _). now exists pc, pl. Qed.

(** ** One HEAD request and one GET request, for a coded resource *)
Definition ask_of (m : String.string) : request := mkRequest (B m) (B "/a") (1, 1) [(B "Host", B "a")] [] [].
Definition head_q := ask_of "HEAD".
Definition get_q := ask_of "GET".
Definition coded (c : bytes) : response := mkResponse (1, 1) 200 (B "OK") up5 c [].
Definition shelf (q : request) : response := coded (if is_head q then [] else B "hello").
Lemma proper_shelf : Proper [head_q; get_q] shelf.
Proof.
  assert (T : forall m t r, resp_exec rstrict false 200 m t = Ok (r, CKeep) [] -> RspOctets rstrict m t r CKeep).
  { intros m t r E. pose proof (resp_exec_sound rstrict false 200 m t r [] CKeep E) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E' & W). rewrite app_nil_r in E'. subst u. exact W. }
  intros q [<-|[<-|[]]]; (split; [apply fine; vm_compute; reflexivity|]; split; [apply persists_iff; split; [vm_compute; reflexivity|left; cbn; lia]|]; split; [discriminate|]; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; apply T; vm_compute; reflexivity).
Qed.
Lemma heads_shelf q : In q [head_q; get_q] -> is_head q = true -> rsp_body (shelf q) = [].
Proof. intros _ H. unfold shelf. now rewrite H. Qed.
(** The execution, for any site: request [i] is sent, served, read and answered. *)
Definition asks_head := 0. Definition asks_get := 1.
Definition ended_ (i : nat) (o : op) (out : response) : ex := Ex [i] 1 1 [Give i 0 o out].
Section One.
Variable shop : request -> response.
Hypothesis Px : Proper [head_q; get_q] shop.
Theorem run_one able i o out : i < 2 -> able (jobq [head_q; get_q] i) (jobr [head_q; get_q] shop i) o out -> Reached [head_q; get_q] shop able (ended_ i o out).
Proof.
  intros L A. eexists. unfold ended_.
  eapply (Re_more _ _ _ (Ex [i] 1 1 []) _ (MGive (Give i 0 o out)) _); [|apply (S_give _ _ _ (Ex [i] 1 1 []) (Give i 0 o out)); [now left|intros []|cbn; lia|exact A]].
  eapply (Re_more _ _ _ (Ex [i] 1 0 []) _ MFetch _); [|apply (S_fetch _ _ _ (Ex [i] 1 0 [])); cbn; lia].
  eapply (Re_more _ _ _ (Ex [i] 0 0 []) _ MServe _); [|apply (S_serve _ _ _ (Ex [i] 0 0 [])); cbn; lia].
  eapply (Re_more _ _ _ x_start _ (MSend_ i) _); [constructor|]. apply (S_send _ _ _ x_start i); [exact L|intros []].
Qed.
Lemma named_one i o out : i < 2 -> Named [head_q; get_q] (ended_ i o out).
Proof. intros L k [<-|[]]. destruct i as [|[|i]]; [| |lia]; apply UTargetRT.fullb2_ok; vm_compute; reflexivity. Qed.
Lemma settled_one i o out : TRMakeObs.Settled (ended_ i o out).
Proof. split; [reflexivity|]. intros k I. exact I. Qed.
Local Abbreviation see := (TRMakeObs.see [head_q; get_q] shop).
Local Abbreviation made i o out := (done_conv [head_q; get_q] shop (ended_ i o out) (Give i 0 o out)).
Local Abbreviation OK_ able e := (ExOK [head_q; get_q] shop able e).
Lemma ok_one able i o out : Reached [head_q; get_q] shop able (ended_ i o out) -> (OK_ able (ended_ i o out) <-> Faithful (made i o out)).
Proof.
  intros R. rewrite (exok_is _ _ _ Px _ R). split; [intros H; exact (proj2 (H _ (or_introl eq_refl)))|]. intros F g [<-|[]]. split; [reflexivity|exact F].
Qed.
Lemma safe_one able i o out : i < 2 -> Reached [head_q; get_q] shop able (ended_ i o out) -> ~ Misinformed (cv_in (made i o out)) (h1rsp out) -> len_of [head_q; get_q] shop (ended_ i o out) (Give i 0 o out) = UConvR3.COK -> UFinalI.FSafe (see (ended_ i o out) false).
Proof.
  intros L (h & R) M Q. apply (fsafe_is _ _ _ Px _ (shape_of _ _ _ _ _ R) (named_one _ _ _ L)). split; [apply settled_one|]. intros g [<-|[]]. split; [reflexivity|]. split; [exact M|exact Q].
Qed.
Lemma viol_one able i o out : Reached [head_q; get_q] shop able (ended_ i o out) -> Misinformed (cv_in (made i o out)) (h1rsp out) -> UFinalI.FViol (see (ended_ i o out) false).
Proof.
  intros (h & R) M. pose proof (shape_of _ _ _ _ _ R) as Sh. split; [exact (valid_is _ _ _ Px _ Sh _)|]. apply (fconf_is _ _ _ Px _ Sh). exists (Give i 0 o out). split; [now left|]. right. now left.
Qed.
End One.
Local Abbreviation see := (TRMakeObs.see [head_q; get_q] shelf).
Local Abbreviation made i o out := (done_conv [head_q; get_q] shelf (ended_ i o out) (Give i 0 o out)).
Local Abbreviation OK_ able e := (ExOK [head_q; get_q] shelf able e).

(** ** The old length (TR59)
    The editor makes a representation of three octets in the coding of
    the one it read, and leaves the length of five.  v0.2 finds the
    execution Safe; no history of it is good. *)
Definition kept5 := edit head_q (shelf head_q) (Made in_gzip) New Old.
Definition fresh3 := edit head_q (shelf head_q) (Made in_gzip) New New.
Lemma ce_same o pl : field_values ce_name (edited o New pl up5) = field_values ce_name up5 -> forall n, UConvR.e2e_r (RField5.opts_of up5) n = true -> field_values n (edited o New pl up5) = field_values n up5.
Proof.
  intros E n Hn. destruct (list_eq_dec Byte.byte_eq_dec n ce_name) as [->|N1]; [exact E|]. destruct (list_eq_dec Byte.byte_eq_dec n UObsC.cl_name) as [->|N2]; [vm_compute in Hn; discriminate Hn|]. exact (edit_other _ _ _ _ _ N1 N2).
Qed.
Lemma told_same_head o pl : field_values ce_name (edited o New pl up5) = field_values ce_name up5 -> ~ Misinformed (h1rsp (shelf head_q)) (h1rsp (edit head_q (shelf head_q) o New pl)).
Proof.
  intros E (a & x & y & Hq & Ex & Ey & D & _). destruct a as [| | |n|n]; cbn [reply h1rsp vrole vm vf vc vtr option_map] in Ex, Ey; injection Ex as <-; injection Ey as <-; try (destruct (D eq_refl)).
  - destruct o; exact (D eq_refl).
  - apply D. unfold hears. cbn [shelf coded rsp_fields]. pose proof (ce_same _ _ E n (Hq _ eq_refl)) as K. cbn [shelf coded rsp_fields] in K. rewrite K. reflexivity.
Qed.
Theorem old_length_reached : let e := ended_ asks_head (Made in_gzip) kept5 in
  Reached [head_q; get_q] shelf editor e /\ UFinalI.FSafe (see e false) /\ ~ OK_ editor e /\ forall h, Realizes [head_q; get_q] shelf editor e h -> Boundary h /\ Attribution h /\ EndGrounded h /\ ~ Transformation h.
Proof.
  intros e. assert (R : Reached [head_q; get_q] shelf editor e) by (apply run_one; [apply Nat.ltb_lt; reflexivity|]; now exists New, Old). split; [exact R|].
  assert (N : ~ Faithful (made asks_head (Made in_gzip) kept5)).
  { intros F. pose proof (fa_rep _ F _ _ eq_refl eq_refl) as [_ [E|E]]; vm_compute in E; discriminate E. }
  split; [apply (safe_one _ proper_shelf editor); [apply Nat.ltb_lt; reflexivity|exact R|apply told_same_head; vm_compute; reflexivity|vm_compute; reflexivity]|]. split; [intros G; apply N; now apply (ok_one _ proper_shelf editor)|]. intros h H.
  split; [exact (always_bound _ _ _ proper_shelf _ _ H)|]. split; [apply (attribution_is _ _ _ proper_shelf _ _ H); intros g [<-|[]]; reflexivity|]. split; [exact (always_grounded _ _ _ proper_shelf _ _ H)|]. intros T. apply N. refine (proj1 (transformation_is _ _ _ _ _ H) T _ _). now left.
Qed.
(** With a new coding it does not pass, but for the coding and not for
    the length. *)
Theorem old_length_recoded : let e := ended_ asks_head (Made in_br) (edit head_q (shelf head_q) (Made in_br) New Old) in
  Reached [head_q; get_q] shelf editor e /\ UFinalI.FViol (see e false) /\ ~ OK_ editor e /\ len_of [head_q; get_q] shelf e (Give asks_head 0 (Made in_br) (edit head_q (shelf head_q) (Made in_br) New Old)) = UConvR3.COK.
Proof.
  intros e. assert (R : Reached [head_q; get_q] shelf editor e) by (apply run_one; [apply Nat.ltb_lt; reflexivity|]; now exists New, Old). split; [exact R|]. split; [|split; [|vm_compute; reflexivity]].
  - apply (viol_one _ proper_shelf editor); [exact R|]. exists (Field ce_name). do 2 eexists. split; [intros f [= <-]; vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; discriminate|]. intros [X _]. vm_compute in X. discriminate X.
  - intros G. apply (ok_one _ proper_shelf editor) in G; [|exact R]. pose proof (fa_rep _ G _ _ eq_refl eq_refl) as [_ [E|E]]; vm_compute in E; discriminate E.
Qed.

(** ** The errors come apart, and together
    The answer goes to the request that was sent second, made from the
    response to the first.  Who gets it and what is made of it are two
    choices, and each may go wrong alone or with the other. *)
Definition crossed (o : op) (out : response) : ex := Ex [0; 1] 1 1 [Give 1 0 o out].
Lemma run_crossed o out : editor head_q (shelf head_q) o out -> Reached [head_q; get_q] shelf editor (crossed o out).
Proof.
  intros A. eexists. unfold crossed.
  eapply (Re_more _ _ _ (Ex [0; 1] 1 1 []) _ (MGive (Give 1 0 o out)) _); [|apply (S_give _ _ _ (Ex [0; 1] 1 1 []) (Give 1 0 o out)); [right; now left|intros []|apply Nat.ltb_lt; reflexivity|exact A]].
  eapply (Re_more _ _ _ (Ex [0; 1] 1 0 []) _ MFetch _); [|apply (S_fetch _ _ _ (Ex [0; 1] 1 0 [])); apply Nat.ltb_lt; reflexivity].
  eapply (Re_more _ _ _ (Ex [0; 1] 0 0 []) _ MServe _); [|apply (S_serve _ _ _ (Ex [0; 1] 0 0 [])); apply Nat.ltb_lt; reflexivity].
  eapply (Re_more _ _ _ (Ex [0] 0 0 []) _ (MSend_ 1) _); [|apply (S_send _ _ _ (Ex [0] 0 0 []) 1); [apply Nat.ltb_lt; reflexivity|intros [E|[]]; discriminate E]].
  eapply (Re_more _ _ _ x_start _ (MSend_ 0) _); [constructor|]. apply (S_send _ _ _ x_start 0); [apply Nat.ltb_lt; reflexivity|intros []].
Qed.
Definition astray := crossed Relay_ (edit head_q (shelf head_q) Relay_ Old Old).
Definition astray5 := crossed (Made in_gzip) (edit head_q (shelf head_q) (Made in_gzip) New Old).
Theorem errors_apart :
  (exists h, Realizes [head_q; get_q] shelf editor (ended_ asks_head (Made in_gzip) kept5) h /\ Boundary h /\ Attribution h /\ EndGrounded h /\ ~ Transformation h) /\
  (exists h, Realizes [head_q; get_q] shelf editor astray h /\ Boundary h /\ ~ Attribution h /\ EndGrounded h /\ Transformation h) /\
  (exists h, Realizes [head_q; get_q] shelf editor astray5 h /\ Boundary h /\ ~ Attribution h /\ EndGrounded h /\ ~ Transformation h).
Proof.
  split; [|split].
  - destruct old_length_reached as ((h & R) & _ & _ & H). exists h. split; [exact R|]. exact (H _ R).
  - assert (R : Reached [head_q; get_q] shelf editor astray) by (apply run_crossed; now exists Old, Old). destruct R as (h & R). exists h. split; [exact R|]. split; [exact (always_bound _ _ _ proper_shelf _ _ R)|]. split; [|split; [exact (always_grounded _ _ _ proper_shelf _ _ R)|]].
    + intros A. pose proof (proj1 (attribution_is _ _ _ proper_shelf _ _ R) A _ (or_introl eq_refl)) as M. discriminate M.
    + apply (transformation_is _ _ _ _ _ R). intros g [<-|[]]. apply (careful_faithful head_q (shelf head_q)). exists Old, Old. split; [reflexivity|]. split; [reflexivity|discriminate].
  - assert (R : Reached [head_q; get_q] shelf editor astray5) by (apply run_crossed; now exists New, Old). destruct R as (h & R). exists h. split; [exact R|]. split; [exact (always_bound _ _ _ proper_shelf _ _ R)|]. split; [|split; [exact (always_grounded _ _ _ proper_shelf _ _ R)|]].
    + intros A. pose proof (proj1 (attribution_is _ _ _ proper_shelf _ _ R) A _ (or_introl eq_refl)) as M. discriminate M.
    + intros T. pose proof (proj1 (transformation_is _ _ _ _ _ R) T _ (or_introl eq_refl)) as F. pose proof (fa_rep _ F _ _ eq_refl eq_refl) as [_ [E|E]]; vm_compute in E; discriminate E.
Qed.

(** ** What the log does not say (TR60)
    Two executions, the same messages and the same final observation: in
    one the representation is in the coding that the response names, in
    the other it is not. *)
Definition right_e := ended_ asks_head (Made in_gzip) fresh3.
Definition wrong_e := ended_ asks_head (Made in_br) (edit head_q (shelf head_q) (Made in_br) Old New).
Theorem same_seen : Reached [head_q; get_q] shelf editor right_e /\ Reached [head_q; get_q] shelf editor wrong_e /\ (forall seal, see right_e seal = see wrong_e seal) /\
  OK_ editor right_e /\ ~ OK_ editor wrong_e /\ UFinalI.FSafe (see right_e false).
Proof.
  assert (R : Reached [head_q; get_q] shelf editor right_e) by (apply run_one; [apply Nat.ltb_lt; reflexivity|]; now exists New, New). assert (W : Reached [head_q; get_q] shelf editor wrong_e) by (apply run_one; [apply Nat.ltb_lt; reflexivity|]; now exists Old, New).
  split; [exact R|]. split; [exact W|]. split; [intros seal; vm_compute; reflexivity|]. split; [|split].
  - apply (ok_one _ proper_shelf editor); [exact R|]. apply careful_faithful. exists New, New. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|discriminate].
  - intros G. apply (ok_one _ proper_shelf editor) in G; [|exact W]. pose proof (fa_rep _ G _ _ eq_refl eq_refl) as [E _]. vm_compute in E. discriminate E.
  - apply (safe_one _ proper_shelf editor); [apply Nat.ltb_lt; reflexivity|exact R|apply told_same_head; vm_compute; reflexivity|vm_compute; reflexivity].
Qed.
(** So nothing that looks at the final observation only can decide it. *)
Theorem no_final_judge : ~ exists judge : UFinalI.obsF -> Prop, forall e, Reached [head_q; get_q] shelf editor e -> (judge (see e false) <-> OK_ editor e).
Proof. intros (j & H). destruct same_seen as (R & W & E & G & N & _). apply N. apply (H _ W). rewrite <- E. now apply (H _ R). Qed.

(** ** Right recodings that are refused (TR61) *)
Theorem recoding_refused : forall i, i < 2 -> let q := jobq [head_q; get_q] i in let e := ended_ i (Made in_br) (edit q (shelf q) (Made in_br) New New) in
  Reached [head_q; get_q] shelf careful e /\ OK_ careful e /\ UFinalI.FViol (see e false).
Proof.
  intros i L q e. assert (C : careful q (shelf q) (Made in_br) (edit q (shelf q) (Made in_br) New New)) by (exists New, New; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [reflexivity|discriminate]).
  assert (R : Reached [head_q; get_q] shelf careful e) by (apply run_one; [exact L|exact C]). split; [exact R|]. split; [apply (ok_one _ proper_shelf careful); [exact R|]; now apply careful_faithful|].
  apply (viol_one _ proper_shelf careful); [exact R|]. exists (Field ce_name). do 2 eexists. split; [destruct i as [|[|i]]; [| |lia]; intros f [= <-]; vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [destruct i as [|[|i]]; [| |lia]; vm_compute; discriminate|]. intros [X _]. vm_compute in X. discriminate X.
Qed.

(** ** What the joint reference itself lets pass
    The history says what was made, and the reference asks that the
    answer describe it.  Nothing asks that it was made from the response
    that was read. *)
Definition stray := Rep [B "gzip"] (B "other").
Theorem stray_passes : let e := ended_ asks_get (Made stray) (edit get_q (shelf get_q) (Made stray) New New) in
  Reached [head_q; get_q] shelf careful e /\ OK_ careful e /\ UFinalI.FViol (see e false).
Proof.
  intros e. assert (C : careful get_q (shelf get_q) (Made stray) (edit get_q (shelf get_q) (Made stray) New New)) by (exists New, New; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [reflexivity|discriminate]).
  assert (R : Reached [head_q; get_q] shelf careful e) by (apply run_one; [apply Nat.ltb_lt; reflexivity|exact C]). split; [exact R|]. split; [apply (ok_one _ proper_shelf careful); [exact R|]; now apply careful_faithful|].
  apply (viol_one _ proper_shelf careful); [exact R|]. exists Content. do 2 eexists. split; [exact I|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; discriminate|]. intros [].
Qed.
