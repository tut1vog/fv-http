(** * SD-TR: two revisions, as candidates (TR61, TR64)

    Neither is in force: the reference is [TRJoint.Good] and the judge is
    HCC-X v0.2 as frozen.  [Good'] adds to the reference that what is made
    is made from what was read; [Allowed] is the rule on one HEAD response
    that the record of coding and length makes exact. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink
  HFXPairEx XOneView XOne XTwo TREnd TRRep TRConv TRJoint TRMake TRMakeObs TRMakeJudge TRMakeEx.
From FvHttp Require H1Ser RSer SNField HFField UObsC UFinalI UConvR UConvR3.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation len := List.length.

(** ** The reference: made from what was read
    [plain cs c]: the data behind content [c] in codings [cs]; [None] if
    there is none.  Nothing is asked of it. *)
Section Derived.
Variable plain : list bytes -> bytes -> option bytes.
Definition Derived (v : conv) : Prop :=
  match cv_op v with
  | Relay_ => True
  | Made r => cv_head v = false -> forall f c, vf (cv_in v) = Some f -> vc (cv_in v) = Some c -> exists d, plain (coding f) c = Some d /\ plain (r_coding r) (r_data r) = Some d end.
Definition Good' (h : hist) : Prop := Good h /\ forall v, In v (convs h) -> Derived v.
Theorem good'_prefix h h' : Real (h ++ h') -> Good' (h ++ h') -> Good' h.
Proof. intros (s & A) [G D]. split; [exact (good_prefix _ _ _ A G)|]. intros v I. apply D. rewrite convs_app. apply in_or_app. now left. Qed.
Theorem error'_stays h h' : Real (h ++ h') -> ~ Good' h -> ~ Good' (h ++ h').
Proof. intros R N G. exact (N (good'_prefix _ _ R G)). Qed.
(** Where nothing is made, nothing changes. *)
Theorem good'_relays h : (forall v, In v (convs h) -> cv_op v = Relay_) -> (Good' h <-> Good h).
Proof. intros H. split; [now intros [G _]|]. intros G. split; [exact G|]. intros v I. unfold Derived. now rewrite (H _ I). Qed.
End Derived.
(** With a table of two entries: the recoding of [TRMakeEx] is accepted
    and the stray one is not. *)
Definition table (cs : list bytes) (c : bytes) : option bytes :=
  match cs with
  | [n] => if bytes_eqb n (B "gzip") then if bytes_eqb c (B "hello") then Some (B "data") else if bytes_eqb c (B "other") then Some (B "else") else None
           else if bytes_eqb n (B "br") then if bytes_eqb c (B "xyz") then Some (B "data") else None else None
  | _ => None end.
Local Abbreviation J2 := [head_q; get_q].
Lemma good'_one plain i o out h : Realizes J2 shelf careful (ended_ i o out) h -> (Good' plain h <-> Good h /\ Derived plain (done_conv J2 shelf (ended_ i o out) (Give i 0 o out))).
Proof. intros R. unfold Good'. rewrite (says_convs _ _ _ _ _ R). split; intros [G D]; (split; [exact G|]); [apply D; now left|]. intros v [<-|[]]. exact D. Qed.
Theorem revised_apart :
  (forall h, Realizes J2 shelf careful (ended_ asks_get (Made in_br) (edit get_q (shelf get_q) (Made in_br) New New)) h -> Good' table h) /\
  (forall h, Realizes J2 shelf careful (ended_ asks_get (Made stray) (edit get_q (shelf get_q) (Made stray) New New)) h -> Good h /\ ~ Good' table h).
Proof.
  split; intros h R.
  - apply (good'_one _ _ _ _ _ R). destruct (recoding_refused 1 (le_n 2)) as (_ & (h' & R' & G) & _). split; [exact (one_verdict _ _ _ proper_shelf _ _ _ R' R G)|]. intros _ f c [= <-] [= <-]. exists (B "data"). split; vm_compute; reflexivity.
  - destruct stray_passes as (_ & (h' & R' & G) & _). split; [exact (one_verdict _ _ _ proper_shelf _ _ _ R' R G)|]. intros G'. apply (good'_one _ _ _ _ _ R) in G' as [_ D]. destruct (D eq_refl _ _ eq_refl eq_refl) as (d & E1 & E2). vm_compute in E1, E2. congruence.
Qed.
(** For HEAD the content that the origin would have sent is not there: two
    resources with the same HEAD response, and the same representation
    made for both, that is made from the one and not from the other. *)
Definition shelf2 (q : request) : response := coded (if is_head q then [] else B "other").
Theorem head_origin_unseen : shelf head_q = shelf2 head_q /\ table (coding up5) (rsp_body (shelf get_q)) = table (r_coding in_br) (r_data in_br) /\
  table (coding up5) (rsp_body (shelf2 get_q)) <> table (r_coding in_br) (r_data in_br).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.

(** ** The judge: coding and length of what was made
    With both on record ([TRRep.log_both]), a rule on one response and
    the record decides every HEAD response: what may differ is what a
    made representation replaces, and coding and length are those on
    record. *)
Definition Allowed (ev : option (list bytes * nat)) (a b : view1) : Prop :=
  (forall q x y, his a q -> reply a q = Some x -> reply b q = Some y -> x <> y -> excused b q \/ (ev <> None /\ (q = Content \/ q = Field ce_name))) /\
  forall f g, vf a = Some f -> vf b = Some g -> Joint f g ev.
Theorem allowed_exact v : content_of v -> (Faithful v <-> Allowed (log_both (cv_op v)) (cv_in v) (cv_out v)).
Proof.
  intros W. assert (Q : forall q, replaced (cv_op v) q <-> (log_both (cv_op v) <> None /\ (q = Content \/ q = Field ce_name))).
  { intros q. destruct (cv_op v) as [|r]; cbn; [split; [intros []|intros [N _]; now apply N]|]. destruct q as [| | |n|n]; split; try (intros K; contradiction K); try (intros [_ [E|E]]; discriminate E); intros K; try exact I; try (split; [discriminate|now left]).
    - subst n. split; [discriminate|now right].
    - destruct K as [_ [E|E]]; [discriminate E|now injection E]. }
  split.
  - intros [F1 F2 _]. split; [intros q x y H Ex Ey D; destruct (F1 _ _ _ H Ex Ey D) as [X|X]; [now left|right; now apply Q]|]. intros f g Ef Eg. apply joint_exact. exact (F2 _ _ Ef Eg).
  - intros [A1 A2]. constructor; [intros q x y H Ex Ey D; destruct (A1 _ _ _ H Ex Ey D) as [X|X]; [now left|right; now apply Q]|intros f g Ef Eg; apply joint_exact; exact (A2 _ _ Ef Eg)|exact W].
Qed.
(** For a response with content the record says nothing of the content
    itself: another one of the same coding and length passes. *)
Theorem allowed_blind : let g := shelf get_q in let out := edit get_q g (Made stray) New New in let out' := edit get_q g (Made (Rep [B "gzip"] (B "hello"))) New New in
  log_both (Made stray) = log_both (Made (Rep [B "gzip"] (B "hello"))) /\ Allowed (log_both (Made (Rep [B "gzip"] (B "hello")))) (h1rsp g) (h1rsp out) /\ ~ Faithful (Conv 0 (0, 0) false (Made (Rep [B "gzip"] (B "hello"))) (h1rsp g) (h1rsp out)).
Proof.
  intros g out out'. split; [reflexivity|]. split.
  - refine (proj1 (allowed_exact (Conv 0 (0, 0) false (Made stray) (h1rsp g) (h1rsp out)) eq_refl) _). apply (careful_faithful get_q). exists New, New. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|discriminate].
  - intros F. pose proof (fa_content _ F) as C. vm_compute in C. discriminate C.
Qed.

(** ** What the reference refuses for the name of the operation
    The origin sends its content in chunks, with no length.  The gateway
    has read it whole and sends it on with its length.  Said to be
    relayed, the conversion is refused; said to be made, with the same
    coding and the same content, it is accepted.  The rule of v0.2 lets
    it pass.  This is one conversion and not an execution of [TRMake],
    where a response with content has a length. *)
Definition loose : list field := [(B "Transfer-Encoding", B "chunked"); (B "Content-Encoding", B "gzip")].
Definition stream_ : response := mkResponse (1, 1) 200 (B "OK") loose (B "hello") [].
Definition whole : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Encoding", B "gzip"); cl_field 5] (B "hello") [].
Theorem length_added : let as_ o := Conv 0 (0, 0) false o (h1rsp stream_) (h1rsp whole) in
  ~ Faithful (as_ Relay_) /\ Faithful (as_ (Made (Rep [B "gzip"] (B "hello")))) /\ ~ Misinformed (h1rsp stream_) (h1rsp whole) /\
  UConvR3.cl_judge (UConvR3.ClCtx (B "GET") 200) (UConvR3.ClEv None) (lens loose) (lens (rsp_fields whole)) (B "hello") = UConvR3.COK.
Proof.
  intros as_.
  assert (H : forall q x y, his (h1rsp stream_) q -> reply (h1rsp stream_) q = Some x -> reply (h1rsp whole) q = Some y -> x = y).
  { intros a x y Hq Ex Ey. destruct a as [| | |n|n]; cbn [reply h1rsp vrole vm vf vc vtr option_map stream_ whole rsp_fields rsp_status rsp_body rsp_trailers Nat.ltb] in Ex, Ey; injection Ex as <-; injection Ey as <-; try reflexivity.
    specialize (Hq _ eq_refl). cbn [stream_ rsp_fields] in Hq. destruct (list_eq_dec Byte.byte_eq_dec n ce_name) as [->|N1]; [reflexivity|]. destruct (list_eq_dec Byte.byte_eq_dec n UObsC.cl_name) as [->|N2]; [vm_compute in Hq; discriminate Hq|]. destruct (list_eq_dec Byte.byte_eq_dec n (B "transfer-encoding")) as [->|N3]; [vm_compute in Hq; discriminate Hq|].
    assert (E1 : bytes_eqb ce_name n = false) by (destruct (bytes_eqb ce_name n) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity]). assert (E2 : bytes_eqb UObsC.cl_name n = false) by (destruct (bytes_eqb UObsC.cl_name n) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity]). assert (E3 : bytes_eqb (B "transfer-encoding") n = false) by (destruct (bytes_eqb (B "transfer-encoding") n) eqn:E; [apply bytes_eqb_eq in E; congruence|reflexivity]).
    assert (F1 : field_values n (rsp_fields stream_) = []) by (unfold field_values; cbn [stream_ loose rsp_fields filter fst]; change (lower (B "Content-Encoding")) with ce_name; change (lower (B "Transfer-Encoding")) with (B "transfer-encoding"); rewrite E3, E1; reflexivity).
    assert (F2 : field_values n (rsp_fields whole) = []) by (unfold field_values; cbn [whole cl_field rsp_fields filter fst]; change (lower (B "Content-Encoding")) with ce_name; change (lower H1Ser.s_Content_Length) with UObsC.cl_name; rewrite E1, E2; reflexivity).
    unfold hears. change (rsp_fields stream_) with loose in F1. change (rsp_fields whole) with [(B "Content-Encoding", B "gzip"); cl_field 5] in F2. now rewrite F1, F2. }
  split; [|split; [|split]].
  - intros F. pose proof (fa_rep _ F _ _ eq_refl eq_refl) as [_ [E|E]]; vm_compute in E; discriminate E.
  - constructor; cbn [as_ cv_in cv_out cv_op].
    + intros q x y Hq Ex Ey D. destruct (D (H _ _ _ Hq Ex Ey)).
    + intros f g [= <-] [= <-]. split; [vm_compute; reflexivity|]. left. vm_compute. reflexivity.
    + reflexivity.
  - intros (q & x & y & Hq & Ex & Ey & D & _). exact (D (H _ _ _ Hq Ex Ey)).
  - vm_compute. reflexivity.
Qed.
