(** * HF-III-B, a message that has arrived in part (HF103–HF106; RFC 9112 §6, §7, §8)

    [Gives k fs x d]: with the octets [x] after the header section [fs],
    whose content is delimited as [k] says, a recipient may already use
    [d] as the beginning of the content.

    [ReqPart x h d], [RspPart m x h d]: the same for a whole message.  The
    header section [h] has arrived and passed every check, and [d] may be
    given to the application although the message is not complete.  No rule
    asks for it: [d] may be empty at any time.

    [Course P x g]: a recipient to which [x] arrived piece by piece gave
    the pieces [g] to the application, some at each arrival or all of them
    at the end.  [req_course], [rsp_course]: what was given is the
    beginning of the content of the message that is then read, however the
    octets were split; [course_free]: every way of giving it is possible. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Dead Response HFOctets HFDecode HFServerRead HFClientRead.
Import ListNotations.

(** ** Content *)
Definition Announces (fs : list field) (n : nat) : Prop :=
  cl_elems (field_values s_content_length fs) <> [] /\ Forall (matches content_length) (cl_elems (field_values s_content_length fs)) /\
  Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)).
Definition Starts (d x : bytes) : Prop := exists z, x = d ++ z.

Definition Gives (k : kind) (fs : list field) (x d : bytes) : Prop :=
  match k with
  | KChunks => Decodes x d
  | KCount => Starts d x /\ exists n, Announces fs n /\ length d <= n
  | KClosing => Starts d x
  | KEmpty | KSwitch | KFault => d = []
  end.

Theorem gives_more k fs x d y : Gives k fs x d -> Gives k fs (x ++ y) d.
Proof.
  assert (S1 : Starts d x -> Starts d (x ++ y)) by (intros (z & ->); exists (z ++ y); symmetry; apply app_assoc).
  destruct k; cbn; auto; [apply decodes_more|]. intros [H K]. auto.
Qed.
Theorem gives_less k fs x d e : Gives k fs x (d ++ e) -> Gives k fs x d.
Proof.
  assert (S1 : Starts (d ++ e) x -> Starts d x) by (intros (z & ->); exists (e ++ z); symmetry; apply app_assoc).
  destruct k; cbn; auto; try (intros H; apply app_eq_nil in H; tauto); [apply decodes_less|].
  intros [H (n & A & L)]. rewrite length_app in L. split; [auto|]. exists n. split; [exact A|lia].
Qed.

Lemma announces_sim fs fs' n : fs_sim fs fs' -> Announces fs n -> cl_elems (field_values s_content_length fs') = cl_elems (field_values s_content_length fs).
Proof.
  intros V (_ & M & _). apply (map_sq_nosp (cl_elems (field_values s_content_length fs))); [exact (cl_elems_sim _ _ V)|].
  eapply Forall_impl; [|exact M]. intros u H. apply nsp_not_In. exact (alpha_ok_sound nsp content_length u nsp_content_length H).
Qed.
Lemma coded_kind_sim fs fs' a b : fs_sim fs fs' -> coded_kind fs a b = coded_kind fs' a b.
Proof.
  intros V. unfold coded_kind, last_coding. rewrite (te_sim _ _ V). pose proof (none_sim s_transfer_encoding _ _ V) as T. pose proof (none_sim s_content_length _ _ V) as C.
  destruct (field_values s_transfer_encoding fs), (field_values s_transfer_encoding fs'); try (destruct T as [T1 T2]; first [discriminate (T1 eq_refl)|discriminate (T2 eq_refl)]); [|reflexivity].
  destruct (field_values s_content_length fs), (field_values s_content_length fs'); try (destruct C as [C1 C2]; first [discriminate (C1 eq_refl)|discriminate (C2 eq_refl)]); reflexivity.
Qed.

(** What is used is the beginning of the content, whatever recipient
    reads it in the end. *)
Theorem gives_bound p k fs fs' x d b tr x' : fs_sim fs fs' -> Gives k fs x d -> ReadsAs p k fs' x b tr x' -> Starts d b.
Proof.
  intros V G R. destruct k; cbn in G, R; try (subst d; exists b; reflexivity).
  - destruct (decodes_bound p _ _ _ _ _ G R) as (t & E). exists t. exact E.
  - destruct G as [(z & ->) (n & A & L)]. destruct R as (E & _ & N & F). apply (app_le_prefix d b z x' E). rewrite (announces_sim _ _ _ V A) in F, N.
    destruct A as (_ & _ & An). destruct (cl_elems (field_values s_content_length fs)) as [|e l]; [contradiction|]. inversion F; inversion An; subst. lia.
  - destruct R as (-> & _). exact G.
Qed.

(** ** Requests *)
Definition qhead : Type := bytes * bytes * nat * list field.   (* method, target, minor version, fields *)
Definition ReqPart (x : bytes) (h : qhead) (d : bytes) : Prop :=
  let '(m, t, minor, fs) := h in
  exists x1 f, Head lenient_req x (m, t, (1, minor)) fs x1 /\ target_ok lenient_req m t = true /\ host_ok minor fs = true /\ conn_noctl fs = true /\
    Framing lenient_req minor fs f /\ Gives (req_kind m fs) fs x1 d.

Theorem req_part_more x h d y : ReqPart x h d -> ReqPart (x ++ y) h d.
Proof.
  destruct h as [[[m t] minor] fs]. intros (x1 & f & H & A & B & C & F & G). destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & K). exists (x1 ++ y), f.
  rewrite <- app_assoc. split; [exact (K _)|]. do 4 (split; [assumption|]). exact (gives_more _ _ _ _ _ G).
Qed.
Theorem req_part_less x h d e : ReqPart x h (d ++ e) -> ReqPart x h d.
Proof. destruct h as [[[m t] minor] fs]. intros (x1 & f & H & A & B & C & F & G). exists x1, f. do 5 (split; [assumption|]). exact (gives_less _ _ _ _ _ G). Qed.
(** Nothing at all is given as soon as the header section is good. *)
Theorem req_part_head x : HeadValid x <-> exists h, ReqPart x h [].
Proof.
  split.
  - intros (m & t & minor & fs & x1 & f & H & A & B & C & F). exists (m, t, minor, fs), x1, f. do 5 (split; [assumption|]).
    destruct (req_kind m fs) eqn:K; cbn; try reflexivity; [constructor| |exists x1; reflexivity]. split; [exists x1; reflexivity|].
    unfold req_kind in K. destruct (bytes_eqb m s_CONNECT); [discriminate|]. unfold coded_kind in K. destruct F as [N _ _ _ _ _ _ _ _|n T N M D _|T N].
    + destruct (field_values s_transfer_encoding fs); [contradiction|]. destruct (bytes_eqb _ _); discriminate.
    + exists n. split; [split; [exact N|split; assumption]|cbn; lia].
    + rewrite T, N in K. discriminate.
  - intros ([[[m t] minor] fs] & x1 & f & H & A & B & C & F & _). exists m, t, minor, fs, x1, f. auto 8.
Qed.

(** The request that is read in the end has this header section, and its
    content begins with what was given. *)
Theorem req_part_final x m t minor fs d y q r c : ReqPart x (m, t, minor, fs) d -> Req lenient_req (x ++ y) q r c ->
  req_method q = m /\ req_target q = t /\ req_version q = (1, minor) /\ fs_sim fs (req_fields q) /\ Starts d (req_body q).
Proof.
  intros P R. apply (req_part_more _ _ _ y) in P. destruct P as (x1 & f & H & _ & _ & _ & F & G).
  inversion R as [? m' t' maj' minor' fs' x1' b tr ? f' ? H' V _ _ _ B _]; subst. destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & S & ->). injection E as -> -> ->.
  cbn. do 4 (split; [auto|]). apply (gives_bound lenient_req (req_kind m' fs) fs fs' x1' d b tr r S G).
  assert (K : req_kind m' fs = req_kind m' fs') by (unfold req_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity). rewrite K. exact (req_kind_reads _ _ _ _ _ _ _ _ _ B).
Qed.
Lemma framed_gives m minor fs x b tr x' f : ReqBody lenient_req m minor fs x b tr x' f -> Gives (req_kind m fs) fs x b.
Proof.
  intros B. pose proof (req_kind_reads _ _ _ _ _ _ _ _ _ B) as R. pose proof (reqbody_framing _ _ _ _ _ _ _ _ _ B) as F. destruct (req_kind m fs) eqn:K; cbn in R |- *; try tauto.
  - exact (decodes_whole _ _ _ _ _ R).
  - destruct R as (-> & _ & N & D). split; [exists x'; reflexivity|]. exists (length b). split; [|lia]. split; [exact N|]. split; [|exact D].
    destruct F as [T _ _ _ _ _ _ _ _|n _ _ M _ _|T C]; [|exact M|rewrite C in N; destruct (N eq_refl)].
    unfold req_kind in K. destruct (bytes_eqb m s_CONNECT); [discriminate|]. unfold coded_kind in K. destruct (field_values s_transfer_encoding fs); [contradiction|]. destruct (bytes_eqb _ _); discriminate.
  - destruct R as (-> & _). exists []. symmetry. apply app_nil_r.
Qed.
Theorem req_part_whole x q r c : Req lenient_req x q r c -> ReqPart x (req_method q, req_target q, snd (req_version q), req_fields q) (req_body q).
Proof.
  destruct 1 as [x m t maj minor fs x1 b tr r f c H V T Ho C B _]. subst maj. exists x1, f. do 4 (split; [assumption|]).
  split; [exact (reqbody_framing _ _ _ _ _ _ _ _ _ B)|exact (framed_gives _ _ _ _ _ _ _ _ B)].
Qed.
Lemma host_ok_sim minor fs fs' : fs_sim fs fs' -> host_ok minor fs = host_ok minor fs'.
Proof.
  intros Hs. unfold host_ok. pose proof (field_values_sim s_host _ _ Hs) as V.
  rewrite <- (map_sq_length _ _ V), <- (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) V). reflexivity.
Qed.
(** Once content was given, no fault of the header section can come up. *)
Theorem req_part_not_400 x h d : ReqPart x h d -> ~ Only400 x.
Proof.
  destruct h as [[[m t] minor] fs]. intros (x1 & f & H & _ & B & _ & F & _) [(m' & t' & minor' & fs' & x1' & H' & _ & D)|[_ N]]; [|apply N; eauto].
  destruct (head_one _ _ _ _ _ _ _ _ (head_strict_lenient _ _ _ _ H') H) as (E & S & ->). injection E as -> -> ->.
  destruct D as [D|[_ D]]; [rewrite (host_ok_sim _ _ _ S), B in D; discriminate|exact (faulty_not_framed _ _ _ _ _ S D F)].
Qed.

(** ** Responses *)
Definition shead : Type := nat * nat * bytes * list field.   (* minor version, status, reason, fields *)
Definition RspFramed (p : Profile) (m : bytes) (st minor : nat) (fs : list field) : Prop :=
  tunnel m st = true \/ no_body m st = true \/ TeClose p minor fs \/ (field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = []) \/
  exists f, Framing p minor fs f.
Definition RspPart (m x : bytes) (h : shead) (d : bytes) : Prop :=
  let '(minor, st, rs, fs) := h in
  exists x1, RHead rlenient x (1, minor) st rs fs x1 /\ RspFramed (rp_base rlenient) m st minor fs /\ Gives (rsp_kind m st fs) fs x1 d.

Theorem rsp_part_more m x h d y : RspPart m x h d -> RspPart m (x ++ y) h d.
Proof.
  destruct h as [[[minor st] rs] fs]. intros (x1 & H & F & G). destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & -> & _ & K). exists (x1 ++ y).
  rewrite <- app_assoc. split; [exact (K _)|]. split; [exact F|]. exact (gives_more _ _ _ _ _ G).
Qed.
Theorem rsp_part_less m x h d e : RspPart m x h (d ++ e) -> RspPart m x h d.
Proof. destruct h as [[[minor st] rs] fs]. intros (x1 & H & F & G). exists x1. do 2 (split; [assumption|]). exact (gives_less _ _ _ _ _ G). Qed.

Lemma rhead_one x v1 s1 r1 f1 x1 v2 s2 r2 f2 x2 : RHead rlenient x v1 s1 r1 f1 x1 -> RHead rlenient x v2 s2 r2 f2 x2 -> v1 = v2 /\ s1 = s2 /\ r1 = r2 /\ fs_sim f1 f2 /\ x1 = x2.
Proof.
  intros H1 H2. destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H1 (S (length x))) as (g1 & E1 & S1); [lia|].
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H2 (S (length x))) as (g2 & E2 & S2); [lia|]. rewrite E1 in E2. injection E2 as <- <- <- <- <-.
  do 3 (split; [reflexivity|]). split; [exact (fs_sim_trans _ _ _ S1 (fs_sim_sym _ _ S2))|reflexivity].
Qed.

Theorem rsp_part_final eof m x minor st rs fs d y r x' c : RspPart m x (minor, st, rs, fs) d -> Resp rlenient eof m (x ++ y) r x' c ->
  rsp_version r = (1, minor) /\ rsp_status r = st /\ rsp_reason r = rs /\ fs_sim fs (rsp_fields r) /\ Starts d (rsp_body r).
Proof.
  intros P R. apply (rsp_part_more _ _ _ _ y) in P. destruct P as (x1 & H & _ & G).
  inversion R as [? maj' minor' st' rs' fs' x1' b tr ? c0 ? H' V B _]; subst. destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ H H') as (E & -> & -> & S & ->). injection E as ->.
  cbn. do 4 (split; [auto|]). apply (gives_bound (rp_base rlenient) (rsp_kind m st' fs) fs fs' x1' d b tr x' S G).
  assert (K : rsp_kind m st' fs = rsp_kind m st' fs') by (unfold rsp_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity). rewrite K. exact (proj1 (rsp_kind_reads _ _ _ _ _ _ _ _ _ _ _ B)).
Qed.
Lemma rbody_framed eof m st minor fs x b tr x' c : RBody (rp_base rlenient) eof m st minor fs x b tr x' c -> RspFramed (rp_base rlenient) m st minor fs.
Proof. unfold RspFramed. destruct 1; eauto 8 using Body_framing. Qed.
Theorem rsp_part_whole eof m x r x' c : Resp rlenient eof m x r x' c -> RspPart m x (snd (rsp_version r), rsp_status r, rsp_reason r, rsp_fields r) (rsp_body r).
Proof.
  destruct 1 as [x maj minor st rs fs x1 b tr x' c0 c H V B _]. subst maj. exists x1. split; [exact H|]. split; [exact (rbody_framed _ _ _ _ _ _ _ _ _ _ B)|].
  cbn [rsp_status rsp_fields rsp_body]. pose proof (rsp_kind_reads _ _ _ _ _ _ _ _ _ _ _ B) as (R & _). destruct (rsp_kind m st fs) eqn:K; cbn in R |- *; try tauto.
  - exact (decodes_whole _ _ _ _ _ R).
  - destruct R as (-> & _ & N & D). split; [exists x'; reflexivity|]. exists (length b). split; [|lia]. split; [exact N|]. split; [|exact D].
    unfold rsp_kind in K. destruct (tunnel m st) eqn:Tu; [discriminate|]. destruct (no_body m st) eqn:Nb; [discriminate|]. unfold coded_kind in K.
    inversion B as [|? ? Y|? ? ? (Y & _)|? ? ? _ Y|? ? ? ? f _ _ _ F]; subst; try congruence;
      [destruct (field_values s_transfer_encoding fs); [contradiction|]; destruct (bytes_eqb _ _); discriminate|rewrite Y in N; destruct (N eq_refl)|].
    apply Body_framing in F. destruct F as [T _ _ _ _ _ _ _ _|n _ _ M _ _|T C]; [|exact M|rewrite C in N; destruct (N eq_refl)].
    destruct (field_values s_transfer_encoding fs); [contradiction|]. destruct (bytes_eqb _ _); discriminate.
  - destruct R as (-> & _). exists []. symmetry. apply app_nil_r.
Qed.

(** ** Piece by piece *)
Section Course.
  Variable P : bytes -> bytes -> Prop.
  Hypothesis more : forall x d y, P x d -> P (x ++ y) d.
  Hypothesis less : forall x d e, P x (d ++ e) -> P x d.

  (** [Course x g]: [x] has arrived, and the pieces [g] were given. *)
  Inductive Course : bytes -> list bytes -> Prop :=
  | CO_start : Course [] []
  | CO_arrive x g y : Course x g -> Course (x ++ y) g
  | CO_give x g d : Course x g -> d <> [] -> P x (concat g ++ d) -> Course x (g ++ [d]).

  Theorem course_given x g : Course x g -> g = [] \/ P x (concat g).
  Proof.
    induction 1 as [|x g y _ IH|x g d _ _ N H]; [auto| |].
    - destruct IH as [->|H]; [auto|right; exact (more _ _ _ H)].
    - right. rewrite concat_app. cbn [concat]. rewrite app_nil_r. exact H.
  Qed.
  Lemma course_arrived x : Course x [].
  Proof. exact (CO_arrive [] [] x CO_start). Qed.
  (** Whatever may be given may be given in any pieces, after any number
      of arrivals: also all at once, when the message is complete. *)
  Theorem course_free x g : P x (concat g) -> Forall (fun d => d <> []) g -> Course x g.
  Proof.
    induction g as [|d g IH] using rev_ind; intros H N; [apply course_arrived|]. rewrite concat_app in H. cbn [concat] in H. rewrite app_nil_r in H.
    apply Forall_app in N as [N1 N2]. inversion N2; subst. apply CO_give; [exact (IH (less _ _ _ H) N1)|assumption|exact H].
  Qed.
End Course.

Definition ReqCourse (h : qhead) : bytes -> list bytes -> Prop := Course (fun x d => ReqPart x h d).
Definition RspCourse (m : bytes) (h : shead) : bytes -> list bytes -> Prop := Course (fun x d => RspPart m x h d).

Theorem req_course h x g y q r c : ReqCourse h x g -> Req lenient_req (x ++ y) q r c -> Starts (concat g) (req_body q).
Proof.
  intros H R. destruct (course_given _ (fun x d y => req_part_more x h d y) x g H) as [->|G]; [exists (req_body q); reflexivity|]. destruct h as [[[m t] minor] fs].
  apply (req_part_final _ _ _ _ _ _ _ _ _ _ G R).
Qed.
Theorem rsp_course m h x g y eof r x' c : RspCourse m h x g -> Resp rlenient eof m (x ++ y) r x' c -> Starts (concat g) (rsp_body r).
Proof.
  intros H R. destruct (course_given _ (fun x d y => rsp_part_more m x h d y) x g H) as [->|G]; [exists (rsp_body r); reflexivity|]. destruct h as [[[minor st] rs] fs].
  apply (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ G R).
Qed.
