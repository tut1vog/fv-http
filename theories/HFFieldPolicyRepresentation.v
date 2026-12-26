(** RFC 9110 §8. Transfer re-encoding is outside this relation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional CacheMore Origin
  HFContext HFUri HFMedia HFRepr HFValidator HFMultipart.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition MultipartSent (boundary : bytes) (parts : list bytes) (body : bytes) :=
  MultiBody true boundary parts body /\ Apart boundary parts.
Lemma break_before_part b p ps body :
  MultipartSent b (p::ps) body -> exists tail, p = [CR;LF] ++ tail.
Proof.
  intros [[_ [_ [u [w [_ [_ E]]]]]] _]. inversion E; subst. assumption.
Qed.
Lemma encoding_required lv n ns fs :
  EncodingSent lv (n::ns) fs -> field_values s_ce fs <> [].
Proof.
  intros [_ E _] N. unfold codings in E. rewrite N in E. discriminate.
Qed.
Inductive UnsupportedCoding (accepts : bytes -> bool) (q : request) : option nat -> Prop :=
| NoCodingRefusal : UnsupportedCoding accepts q None
| Return415 : CodingRefused accepts q -> UnsupportedCoding accepts q (Some 415).
Lemma no_coding_error q :
  ~ UnsupportedCoding (fun _ => true) q (Some 415).
Proof.
  inversion 1; subst. unfold CodingRefused in *. firstorder discriminate.
Qed.
Definition AudienceFor (_ : media) (fs : list field) (language : option bytes) :=
  LanguageSent fs /\ Audience fs language.
Lemma any_media m m' fs l : AudienceFor m fs l -> AudienceFor m' fs l.
Proof. auto. Qed.

(** A source link or version history is outside representation metadata.
    Compare request meaning in the same state, with this context removed. *)
Inductive ContextUse := Disregard | Guide | SaveSource | SaveVersion | OtherAuxiliary.
Record LocationUse {A : Type} (meaning : request -> A) (q : request)
    (storedAsMetadata : bool) (purpose : ContextUse) : Prop := {
  transient : storedAsMetadata = false;
  same_semantics : meaning q = meaning (without_loc q)
}.
Lemma auxiliary_ok A (meaning : request -> A) q :
  meaning q = meaning (without_loc q) ->
  LocationUse meaning q false SaveSource /\ LocationUse meaning q false Guide.
Proof. intros. split; constructor; auto. Qed.
Lemma cannot_store A (meaning : request -> A) q use :
  ~ LocationUse meaning q true use.
Proof. intros [E _]. discriminate. Qed.
Definition TagSections (lv : level) (found : option (bytes * bool)) (hd tr : list field) :=
  TagSent lv found (hd ++ tr).
Lemma nonstrong_marked lv o hd tr v :
  TagSections lv (Some (o,false)) hd tr ->
  In v (field_values s_etag (hd ++ tr)) ->
  v = etag_render (mkEtag true o).
Proof.
  intros [H _ _] I. destruct (H v I) as [p [s [E [_ [w [V M]]]]]].
  inversion E; subst. rewrite (M eq_refl). reflexivity.
Qed.
Lemma clockless_unassigned lv org meta fs :
  LastModSent lv HFGenerate.NoClock org false meta fs ->
  field_values s_last_modified fs = [].
Proof. intros [_ _ N _ _ _]. auto. Qed.


(** §8.8.3.3 Representation bytes include the content coding. *)
Definition VariantTags (d e : bytes) (t u : etag) :=
  strong_cmp t u = true -> d = e.
Lemma encoded_variant_distinct d e t u :
  VariantTags d e t u -> d <> e -> strong_cmp t u = false.
Proof. unfold VariantTags. destruct (strong_cmp t u); intuition discriminate. Qed.
Example negotiated_variants :
  strong_cmp (mkEtag false (B "v2")) (mkEtag false (B "v2-gzip")) = false.
Proof. reflexivity. Qed.
