(** * HF-II-C, representations (HF61, HF65, HF66, HF67, HF68; RFC 9110 §8.1, §8.2, §8.4 to §8.7)

    A representation is [HFMethod.repr]: the data as it is sent, that is
    in coded form, and the fields that describe it.

    - [Applied], [decode]: representation-data := Content-Encoding(
      Content-Type( data ) ), the codings in the order they were applied;
    - [Language], [Audience]: Content-Language;
    - [located], [ContentFor], [LocationTrue], [ContextOnly]:
      Content-Location, in a response and in a request;
    - [length_says]: what a Content-Length is the length of. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Cache CacheMore Origin Server SenderRules HFContext HFStatus HFMethod HFClient HFUri HFResource HFVia HFSyntax HFOrigin HFProxy HFField HFMedia HFMultipart HFProcessing HFTurn HFReceive.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Metadata (§8.1, §8.2)

    The fields that describe the representation.  With content they say
    how to read it; in the answer to a HEAD, of the content a GET would
    have had ([HFMethod.HeadOf]). *)
Definition meta_names : list bytes :=
  [s_ctype; B "content-encoding"; B "content-language"; B "content-location"; s_etag; s_last_modified].
Definition SameMeta (a b : list field) : Prop := forall n, In n meta_names -> field_values n a = field_values n b.

(** ** Content codings (§8.4)

    What a coding does is defined elsewhere, for the names of a registry;
    here it is a relation and its inverse.  All that is asked is that no
    information is lost ([lossless], §8.4.1). *)
Record coders := mkCoders { cd_enc : bytes -> bytes -> bytes -> Prop; cd_dec : bytes -> bytes -> option bytes }.
Definition lossless (C : coders) : Prop := forall n d e, cd_enc C n d e -> cd_dec C n e = Some d.
(** Names have no case; and two old ones a recipient SHOULD take for the
    new ones (§8.4.1.1, §8.4.1.3). *)
Definition coding_name (lv : level) (n : bytes) : bytes :=
  match lv with
  | Should => if bytes_eqb (lower n) (B "x-gzip") then B "gzip" else if bytes_eqb (lower n) (B "x-compress") then B "compress" else lower n
  | _ => lower n
  end.
(** [Applied C l d e]: the codings [l], the first of them first, make [e]
    of [d]. *)
Inductive Applied (C : coders) : list bytes -> bytes -> bytes -> Prop :=
| AP_none d : Applied C [] d d
| AP_then n l d x e : cd_enc C n d x -> Applied C l x e -> Applied C (n :: l) d e.
(** So the last one applied is the first to be undone. *)
Fixpoint decode (C : coders) (l : list bytes) (e : bytes) : option bytes :=
  match l with [] => Some e | n :: l => match decode C l e with Some x => cd_dec C n x | None => None end end.
Theorem decode_applied C l d e : lossless C -> Applied C l d e -> decode C l e = Some d.
Proof. intros L. induction 1 as [d|n l d x e E _ IH]; [reflexivity|]. cbn [decode]. rewrite IH. exact (L _ _ _ E). Qed.
Theorem applied_app C a b d x e : Applied C a d x -> Applied C b x e -> Applied C (a ++ b) d e.
Proof. induction 1; intros K; [exact K|]. econstructor; eauto. Qed.

(** The field: the names the sender applied, in that order.  Codings that
    are part of the media type are not among them, nor, a SHOULD NOT, is
    "identity". *)
Definition s_ce : bytes := B "content-encoding".
Definition codings (lv : level) (fs : list field) : list bytes := map (coding_name lv) (list_elems (field_values s_ce fs)).
Record EncodingSent (lv : level) (l : list bytes) (fs : list field) : Prop := mkEncodingSent {
  es_tokens : Forall (matches token) (list_elems (field_values s_ce fs));
  es_order : codings Should fs = l;
  es_identity : lv = Should -> ~ In (B "identity") l
}.
(** What the recipient gets back is the data in the media type. *)
Theorem representation_data C lv l fs d e : lossless C -> EncodingSent lv l fs -> Applied C l d e -> decode C (codings Should fs) e = Some d.
Proof. intros L [_ -> _] A. exact (decode_applied C l d e L A). Qed.
Definition encoding_field (l : list bytes) : list field := match l with [] => [] | _ => [(B "Content-Encoding", join_list l)] end.
Theorem encoding_sent l : Forall (matches token) l -> map (coding_name Should) l = l -> ~ In (B "identity") l -> EncodingSent Should l (encoding_field l).
Proof.
  intros T N I. assert (E : list_elems (field_values s_ce (encoding_field l)) = l).
  { destruct l as [|n l]; [reflexivity|]. change (field_values s_ce (encoding_field (n :: l))) with [join_list (n :: l)].
    apply (respaced Token (n :: l) (join_list (n :: l)) (fun e H => proj1 (solid_token e H))). apply send_recv, join_sends. exact T. }
  split; [rewrite E; exact T|unfold codings; rewrite E; exact N|intros _; exact I].
Qed.
(** Another coding later on goes at the end of the list. *)
Theorem encode_again C l d x e n : Applied C l d x -> cd_enc C n x e -> Applied C (l ++ [n]) d e.
Proof. intros A E. exact (applied_app C l [n] d x e A (AP_then C n [] x e e E (AP_none C e))). Qed.
(** The order counts: a coding that puts a mark in front, and one that
    turns the data round. *)
Definition toy_coders : coders :=
  mkCoders (fun n d e => if bytes_eqb n (B "mark") then e = x2b :: d else if bytes_eqb n (B "turn") then e = List.rev d else False)
    (fun n e => if bytes_eqb n (B "mark") then Some (tl e) else if bytes_eqb n (B "turn") then Some (List.rev e) else None).
Example coding_order : lossless toy_coders /\ Applied toy_coders [B "mark"; B "turn"] (B "ab") [x62; x61; x2b] /\
  decode toy_coders [B "mark"; B "turn"] [x62; x61; x2b] = Some (B "ab") /\ decode toy_coders [B "turn"; B "mark"] [x62; x61; x2b] = Some [x2b; x61].
Proof.
  split; [|split; [|split; vm_compute; reflexivity]].
  - intros n d e. cbn. destruct (bytes_eqb n _); [intros ->; reflexivity|]. destruct (bytes_eqb n _); [intros ->; rewrite rev_involutive; reflexivity|intros []].
  - eapply AP_then; [vm_compute; reflexivity|]. eapply AP_then; [vm_compute; reflexivity|apply AP_none].
Qed.
Example old_names : map (coding_name Should) [B "x-gzip"; B "GZIP"; B "X-Compress"] = [B "gzip"; B "gzip"; B "compress"] /\ coding_name Must (B "x-gzip") = B "x-gzip".
Proof. split; vm_compute; reflexivity. Qed.
(** A request whose content has a coding the server does not take MAY get
    a 415 ([SMediaType]); [accepts] is the server's choice. *)
Definition CodingRefused (accepts : bytes -> bool) (q : request) : Prop := exists n, In n (codings Should (req_fields q)) /\ accepts n = false.

(** ** Content-Language (§8.5)

    language-tag is the Language-Tag of RFC 5646 §2.1. *)
Definition alphanum : rule := RAlt ALPHA DIGIT.
Fixpoint rep_n (n : nat) (r : rule) : rule := match n with 0 => REps | 1 => r | S k => RSeq r (rep_n k r) end.
Fixpoint upto (n : nat) (r : rule) : rule := match n with 0 => REps | S k => ROpt (RSeq r (upto k r)) end.   (* 0*n *)
Definition between (a b : nat) (r : rule) : rule := RSeq (rep_n a r) (upto (b - a) r).
Definition hy (r : rule) : rule := RSeq (RChar x2d) r.
Definition extlang : rule := RSeq (rep_n 3 ALPHA) (upto 2 (hy (rep_n 3 ALPHA))).
Definition lang : rule := RAlt (RSeq (between 2 3 ALPHA) (ROpt (hy extlang))) (RAlt (rep_n 4 ALPHA) (between 5 8 ALPHA)).
Definition region : rule := RAlt (rep_n 2 ALPHA) (rep_n 3 DIGIT).
Definition variant : rule := RAlt (between 5 8 alphanum) (RSeq DIGIT (rep_n 3 alphanum)).
Definition singleton : rule := RAlts [DIGIT; RRange x41 x57; RRange x59 x5a; RRange x61 x77; RRange x79 x7a].
Definition extension : rule := RSeq singleton (RPlus (hy (between 2 8 alphanum))).
Definition privateuse : rule := RSeq (RAlt (RChar x78) (RChar x58)) (RPlus (hy (between 1 8 alphanum))).
Definition langtag : rule :=
  RSeq lang (RSeq (ROpt (hy (rep_n 4 ALPHA))) (RSeq (ROpt (hy region)) (RSeq (RStar (hy variant)) (RSeq (RStar (hy extension)) (ROpt (hy privateuse)))))).
Definition grandfathered : list bytes :=
  [B "en-gb-oed"; B "i-ami"; B "i-bnn"; B "i-default"; B "i-enochian"; B "i-hak"; B "i-klingon"; B "i-lux"; B "i-mingo"; B "i-navajo"; B "i-pwn"; B "i-tao"; B "i-tay"; B "i-tsu";
   B "sgn-be-fr"; B "sgn-be-nl"; B "sgn-ch-de"; B "art-lojban"; B "cel-gaulish"; B "no-bok"; B "no-nyn"; B "zh-guoyu"; B "zh-hakka"; B "zh-min"; B "zh-min-nan"; B "zh-xiang"].
Definition is_language (t : bytes) : bool := matchb langtag t || matchb privateuse t || mem (lower t) grandfathered.
Example languages : forallb is_language [B "fr"; B "en-US"; B "es-419"; B "az-Arab"; B "x-pig-latin"; B "man-Nkoo-GN"; B "i-klingon"; B "de-CH-1996"; B "zh-cmn-Hans-CN"] = true /\
  existsb is_language [B "e"; B "en-"; B "en US"; B "en_US"; B ""; B "*"; B "toolongtag"] = false.
Proof. split; vm_compute; reflexivity. Qed.
(** For whom it is: no field, for everyone.  Tags have no case. *)
Definition s_cl : bytes := B "content-language".
Definition Language (t : bytes) (fs : list field) : Prop := In (lower t) (map lower (list_elems (field_values s_cl fs))).
Definition LanguageSent (fs : list field) : Prop := Forall (fun t => is_language t = true) (list_elems (field_values s_cl fs)).
Inductive Audience (fs : list field) : option bytes -> Prop :=
| AU_all : list_elems (field_values s_cl fs) = [] -> Audience fs None
| AU_some t : Language t fs -> Audience fs (Some (lower t)).
Theorem audience_some fs : exists a, Audience fs a.
Proof. destruct (list_elems (field_values s_cl fs)) as [|t l] eqn:E; [exists None; constructor; exact E|exists (Some (lower t)); constructor; unfold Language; rewrite E; left; reflexivity]. Qed.
Example treaty : Audience [(B "Content-Language", B "mi, en")] (Some (B "en")) /\ Audience [(B "Content-Language", B "mi, en")] (Some (B "mi")) /\ ~ Audience [(B "Content-Language", B "mi, en")] None.
Proof.
  split; [apply (AU_some _ (B "EN")); vm_compute; tauto|]. split; [apply (AU_some _ (B "mi")); vm_compute; tauto|]. intros H. inversion H as [E|]. vm_compute in E. discriminate E.
Qed.

(** ** Content-Location (§8.7)

      Content-Location = absolute-URI / partial-URI

    a reference without a fragment, relative to the target. *)
Definition s_cloc : bytes := B "content-location".
Definition loc_ok (v : bytes) : bool := matchb uri_reference v && match u_frag (parse_ref v) with None => true | Some _ => false end.
Definition located (t : uref) (fs : list field) : option uref :=
  match field_values s_cloc fs with [v] => if loc_ok v then Some (HFUri.resolve t (parse_ref v)) else None | _ => None end.
(** What a recipient may take the content of a 2xx for: a representation
    of [ContentFor]'s resource, at the time of the response; of a 206, a
    part of one ([Carries]).  [owner]: the
    two resources have the same owner, which HTTP cannot tell. *)
Inductive ContentFor (owner : uref -> uref -> Prop) (m : bytes) (t : uref) (r : resp) : uref -> Prop :=
| CF_get : m = s_GET -> status r = 200 -> ContentFor owner m t r t
| CF_same u : is_2xx (status r) = true -> located t (rfields r) = Some u -> Equivalent u t -> ContentFor owner m t r t
| CF_other u : is_2xx (status r) = true -> located t (rfields r) = Some u -> ~ Equivalent u t -> owner t u -> ContentFor owner m t r u.
(** An answer to a POST without the field may be about the action only. *)
Theorem no_location owner m t r u : m <> s_GET -> field_values s_cloc (rfields r) = [] -> ~ ContentFor owner m t r u.
Proof. intros M N H. unfold located in *. inversion H as [E _|v _ L _|v _ L _ _]; [congruence|unfold located in L; rewrite N in L; discriminate L..]. Qed.
Example location_ref : let t := parse_ref (B "http://h/doc") in
  option_map print_ref (located t [(B "Content-Location", B "doc.en")]) = Some (B "http://h/doc.en") /\ located t [(B "Content-Location", B "doc#x")] = None.
Proof. split; vm_compute; reflexivity. Qed.

Section Location.
Context {St : Type} (A : app St).
(** What the content of an answer has to do with the representation data
    [d] it is about: a 206 holds pieces of it, each in its place, single or
    multipart; an answer without content (to HEAD, 204, 205) none of it;
    any other all of it. *)
Definition InData (d : bytes) (p : nat * bytes) : Prop := true_piece d (mkPiece (fst p) (snd p)) /\ fst p + length (snd p) <= length d.
Definition HasContent (m : bytes) (st : nat) : Prop := bodiless m st = false /\ st <> 205.
Definition Carries (m : bytes) (r : resp) (d : bytes) : Prop :=
  HasContent m (status r) ->
  (status r <> 206 -> rbody r = d) /\
  (status r = 206 -> exists l, l <> [] /\ Holds206 r l /\ Forall (InData d) l).
(** What the server says with it: a GET on that URI would now be answered
    from the representation this content is, or is a part of. *)
Definition LocationTrue (s1 : St) (q : request) (r : resp) : Prop :=
  forall v u, values s_cloc r = [v] -> is_2xx (status r) = true -> a_resolve A (a_target A q) v = Some u ->
    exists p, a_cur A s1 u = Some p /\ Carries (req_method q) r (p_data p).
(** So the client need not ask, when it has the whole: as long as the
    resource stays as it is, a GET brings the same. *)
Theorem location_saves_get lv s1 s2 s3 q r v u g b : LocationTrue s1 q r -> values s_cloc r = [v] -> is_2xx (status r) = true -> HasContent (req_method q) (status r) -> status r <> 206 ->
  a_resolve A (a_target A q) v = Some u -> a_cur A s2 u = a_cur A s1 u ->
  req_method g = s_GET -> a_target A g = u -> Effect A lv s2 g s3 b -> status b = 200 -> rbody b = rbody r.
Proof.
  intros T V Z M N R K G U E S. destruct (T v u V Z R) as (p & P & D). destruct (get_200 A lv s2 g s3 b G E S) as (p' & P' & D' & _). rewrite U, K, P in P'. injection P' as <-.
  rewrite (proj1 (D M) N). exact D'.
Qed.
(** From a 206 it has, of what a GET would bring, the pieces that came. *)
Theorem location_part lv s1 s2 s3 q r v u g b l : LocationTrue s1 q r -> values s_cloc r = [v] -> HasContent (req_method q) (status r) -> Holds206 r l ->
  a_resolve A (a_target A q) v = Some u -> a_cur A s2 u = a_cur A s1 u ->
  req_method g = s_GET -> a_target A g = u -> Effect A lv s2 g s3 b -> status b = 200 -> l <> [] /\ Forall (InData (rbody b)) l.
Proof.
  intros T V M H R K G U E S. assert (X : status r = 206) by apply H. destruct (T v u V ltac:(rewrite X; reflexivity) R) as (p & P & D). destruct (get_200 A lv s2 g s3 b G E S) as (p' & P' & D' & _). rewrite U, K, P in P'. injection P' as <-.
  destruct (proj2 (D M) X) as (l' & N & H' & F). rewrite (holds_one _ _ _ H H'), D'. auto.
Qed.
(** §15.3.7: a 206 has the Content-Location a 200 would have.  If that one
    is true, so is this: the two duties agree. *)
Theorem location_partial lv x q l base parts multi r s1 : Gen206 lv x q l base parts multi r -> status base = 200 -> HasContent (req_method q) 200 -> rbody base = x_data x ->
  LocationTrue s1 q base -> LocationTrue s1 q r.
Proof.
  intros G S0 H0 B T v u V _ R. pose proof G as (ST & NE & P & _ & _ & K & _).
  assert (V' : values s_cloc base = [v]) by (rewrite <- V; symmetry; apply K; vm_compute; tauto).
  destruct (T v u V' ltac:(rewrite S0; reflexivity) R) as (p & C & D). exists p. split; [exact C|]. unfold Carries in D. rewrite S0 in D. destruct (D H0) as [D1 _]. rewrite <- D1, B by lia. intros _. split; [congruence|]. intros _.
  exists (map (fun p => (fst p, partial_body (x_data x) p)) parts). split; [destruct parts; [congruence|discriminate]|]. split; [exact (gen206_read _ _ _ _ _ _ _ _ G)|].
  apply Forall_forall. intros y I. apply in_map_iff in I as ([a z] & <- & I). rewrite Forall_forall in P. assert (W : a <= z < length (x_data x)) by (apply (P _ I)).
  destruct (partial_body_exact _ a z W) as [L _]. unfold InData, true_piece. cbn [fst snd CacheMore.p_first CacheMore.p_data]. rewrite L. split; [reflexivity|lia].
Qed.

(** In a request it says where the client has the content from.  It is
    context: MUST NOT be saved as metadata of the representation, nor
    change what the request asks.  What else the server does with it is
    not in [a_cur]. *)
Definition without_loc (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q) (filter (fun f => negb (bytes_eqb (lower (fst f)) s_cloc)) (req_fields q)) (req_body q) (req_trailers q).
Record ContextOnly : Prop := mkContextOnly {
  co_target : forall q, a_target A (without_loc q) = a_target A q;
  co_put : forall s q p, a_put A s q p <-> a_put A s (without_loc q) p
}.
Theorem context_not_stored s q q' p : ContextOnly -> without_loc q = without_loc q' -> a_put A s q p -> a_put A s q' p /\ a_target A q' = a_target A q.
Proof. intros [T P] E H. split; [apply P; rewrite <- E; apply (proj1 (P s q p)); exact H|]. rewrite <- (T q'), <- E. apply T. Qed.
(** A PUT is for its target, not for the resource its content came from. *)
Theorem put_not_reverse lv s q s1 r u : req_method q = s_PUT_h -> Effect A lv s q s1 r -> is_2xx (status r) = true -> status r <> 202 -> u <> a_target A q -> a_cur A s1 u = a_cur A s u.
Proof. intros M E Z N U. destruct (put_success A lv s q s1 r M E Z N) as (_ & p & _ & [_ K] & _). exact (K u U). Qed.
End Location.

(** ** Content-Length (§8.6)

    The length of the content that comes with it, or, where there is
    none, of the content a GET would have had. *)
Inductive length_of := LContent | LSelected | LNone.
Definition length_role (m : bytes) (st : nat) : length_of :=
  if no_cl m st then LNone else if bodiless m st then LSelected else LContent.
Theorem length_says {St} (A : app St) lv s q s1 r : Effect A lv s q s1 r ->
  match length_role (req_method q) (status r) with
  | LNone => values s_content_length r = []
  | LContent => values s_content_length r = [] \/ cl_ok (rfields r) (rbody r) = true
  | LSelected => req_method q = s_HEAD_c -> exists g, Effect A lv s (as_get q) s1 g /\ status g = status r /\ (values s_content_length r = [] \/ cl_ok (rfields r) (rbody g) = true)
  end.
Proof.
  intros E. pose proof (effect_framed A lv s q s1 r E) as [_ N L]. unfold length_role. destruct (no_cl _ _) eqn:C; [exact (proj1 (N eq_refl))|]. destruct (bodiless _ _) eqn:D; [|exact (L eq_refl)].
  intros M. destruct (head_like_get A lv s q s1 r M E) as (_ & g & G & ST & K). exists g. auto.
Qed.
(** The number is read whole, however large. *)
Theorem length_exact n : matches content_length (dec n) /\ decimal_value (dec n) = n.
Proof. exact (dec_ok n). Qed.

(** ** The duties HF-II-B left to the fields of a representation *)

(** The rule of [HFClient.OptionsOk] for a media type is the one of
    [HFMedia]. *)
Theorem media_type_is w : matches media_type w <-> exists m, MediaText m w.
Proof. exact (media_iff w). Qed.
(** Combining lines (§5.3) changes neither the codings nor the languages:
    both are read by their members. *)
Theorem combine_rep lv d fs fs' : Combines d fs fs' -> codings lv fs' = codings lv fs /\ (LanguageSent fs' <-> LanguageSent fs) /\ forall t, Language t fs' <-> Language t fs.
Proof.
  intros C. split; [exact (combine_reads d (fun vs => map (coding_name lv) (list_elems vs)) fs fs' (generic_ok _) C s_ce)|].
  pose proof (combine_reads d list_elems fs fs' (generic_ok (fun l => l)) C s_cl) as E. unfold LanguageSent, Language. rewrite E. split; intros; reflexivity.
Qed.
(** What a client leaves out (§5.4) is none of the metadata, so all that
    is said here stays as it was. *)
Theorem drops_meta same dr cu lm fs fs' t : DropContract same dr cu -> ClientDrops dr cu lm fs fs' ->
  SameMeta fs fs' /\ codings Should fs' = codings Should fs /\ located t fs' = located t fs /\ forall Looks data m, TypeTaken Looks fs' data m <-> TypeTaken Looks fs data m.
Proof.
  intros C D. assert (K : forall n, In n protected_names -> field_values n fs' = field_values n fs) by exact (drops_framing _ _ _ _ _ _ C D).
  assert (P : forall n, In n meta_names -> In n protected_names).
  { assert (X : forallb (fun n => mem n protected_names) meta_names = true) by (vm_compute; reflexivity). intros n I. rewrite forallb_forall in X. apply mem_In. exact (X n I). }
  split; [intros n I; symmetry; exact (K n (P n I))|]. unfold codings, located. rewrite (K s_ce), (K s_cloc) by (apply P; vm_compute; tauto).
  split; [reflexivity|]. split; [reflexivity|]. pose proof (K s_ctype ltac:(apply P; vm_compute; tauto)) as E. intros Looks data m.
  split; intros T; inversion T; subst; rewrite ?E in *; [eapply TT_field; eauto|apply TT_default; auto|apply TT_looks; auto|eapply TT_field; rewrite ?E; eauto|apply TT_default; rewrite E; auto|apply TT_looks; [rewrite E|]; auto].
Qed.
(** A connection option for no field that is for every recipient (§7.6.1):
    [wide] adds the extension fields whose definitions say so to
    [HFField.content_wide]. *)
Definition OptScopeWith (wide : bytes -> Prop) (fs : list field) : Prop := OptScope fs /\ forall o, In o (conn_options fs) -> ~ wide o.
Theorem relay_scope_with wide lv px remade fs fs' : HopOk lv px remade fs fs' -> (forall n, In n content_wide \/ wide n -> px_own px n = false) -> OptScopeWith wide fs'.
Proof.
  intros H W. split.
  - apply (relay_scope lv px remade fs fs' H). apply forallb_forall. intros n I. rewrite (W n (or_introl I)). reflexivity.
  - intros o I J. destruct H as (H & _). pose proof (H o I) as X. rewrite (W o (or_intror J)) in X. discriminate X.
Qed.
