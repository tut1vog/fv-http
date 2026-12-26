(** RFC 9112 §§6–7. Order, optional ranking, and actual delivery of
    trailers promised on this hop. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFUri HFContext
  HFSyntax HFField HFTrailer HFRequestFields HFOctets HFGiven HFSend
  HFH1CoverageTransfer HFH1DetailTransfer.
From FvHttp Require HFRepr.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition willing (ts : list tcoding) (cs : list bytes) := Forall (te_takes ts) cs.

Theorem no_transfer ts : willing ts [].
Proof. constructor. Qed.

Theorem no_offers cs :
  willing [] cs <-> Forall (fun c => lower c = s_chunked) cs.
Proof.
  unfold willing. rewrite !Forall_forall. split; intros H c I.
  - destruct (H _ I) as [A|[t [E _]]]; [exact A|contradiction].
  - left. now apply H.
Qed.

Definition score t := match tc_weight t with None => 1000 | Some n => n end.
Definition preferred a b := 0 < score b /\ score b < score a.
Theorem preference_range a b x y :
  TCoding a x -> TCoding b y -> preferred a b ->
  1 <= score b /\ score b < score a /\ score a <= 1000.
Proof.
  intros A _ [L P]. split; [exact L|]. split; [exact P|].
  inversion A; subst; cbn [score tc_weight]; [lia|apply weight_bound; assumption].
Qed.
Theorem zero_excluded a b : tc_weight b = Some 0 -> ~ preferred a b.
Proof. unfold preferred, score. intros ->. lia. Qed.

(** Each occurrence survives, either separately or via a defined merge.
    The latter must produce exactly the values specified by the field. *)
Inductive retain (d : defs) : list field -> list field -> list field -> list field -> Prop :=
| empty hd : retain d hd [] hd []
| separate hd f tr after kept :
    retain d hd tr after kept -> retain d hd (f::tr) after (f::kept)
| combine_defined hd f tr mid after kept df how :
    d (key f) = Some df -> d_merge df = Some how ->
    field_values (key f) mid = how (field_values (key f) hd) (snd f) ->
    (forall n, n <> key f -> field_values n mid = field_values n hd) ->
    retain d mid tr after kept -> retain d hd (f::tr) after kept.

Lemma compatible d hd tr after kept :
  retain d hd tr after kept -> TrailerUse d hd tr after kept.
Proof. induction 1; [constructor|apply TU_keep; auto|eapply TU_merge; eauto 9]. Qed.

Definition delivered p d req fs x out rest :=
  exists prior last_entry tr after,
    Entries fs = prior ++ [last_entry] /\ Spec.coding_name last_entry = s_chunked /\
    Chunked p x (content out) tr rest /\
    TrailerUse d fs tr after (trailers out) /\
    (wants_trailers req = true -> retain d fs tr after (trailers out)) /\
    ordinary out = without_framing after /\ codings out = prior /\
    count out = length (content out).

Theorem ordinary_decode p d req fs x out rest :
  delivered p d req fs x out rest -> dechunk p d fs x out rest.
Proof.
  intros (ns & e & tr & hd & E & C & D & U & _ & H).
  exists ns,e,tr,hd. auto 6.
Qed.

Theorem promise ts p d req fs x out rest t :
  TeField ts (field_values s_te_n (req_fields req)) ->
  In t ts -> says_trailers t = true ->
  delivered p d (req_fields req) fs x out rest ->
  exists tr after, Chunked p x (content out) tr rest /\
      retain d fs tr after (trailers out) /\ ordinary out = without_framing after.
Proof.
  intros T I S (ns & e & tr & hd & _ & _ & D & _ & H & O & _).
  exists tr,hd. split; [exact D|]. split; [|exact O].
  apply H. apply (proj2 (te_wants _ _ T)). eauto.
Qed.

(** Default standard compression algorithms use the identical content
    coding interface. The caller supplies all external codecs. *)
Definition compression (name : bytes) :=
  match lookup name with
  | Some (Current Compress) | Some (Alias Compress) => Some (B "compress")
  | Some (Current Gzip) | Some (Alias Gzip) => Some (B "gzip")
  | Some (Current DeflateZlib) => Some (B "deflate")
  | _ => None
  end.
Definition applied C entries body wire :=
  exists names, Forall2 (fun e n => compression (Spec.coding_name e) = Some n) entries names /\
    HFRepr.Applied C names body wire.
Theorem inverse C es body wire :
  HFRepr.lossless C -> applied C es body wire ->
  exists names, Forall2 (fun e n => compression (Spec.coding_name e) = Some n) es names /\
    HFRepr.decode C names wire = Some body.
Proof.
  intros L (ns & N & A). exists ns. split; [exact N|now apply HFRepr.decode_applied].
Qed.
Theorem identity C b w : applied C [] b w <-> b = w.
Proof.
  split; [|intros ->; exists []; split; constructor].
  intros (ns & N & A). inversion N; subst. inversion A. reflexivity.
Qed.

Definition has_parameters e := existsb (byte_eqb SEMI) e.
Definition standard e :=
  Spec.coding_name e = s_chunked \/ exists n, compression (Spec.coding_name e) = Some n.
Definition check_params lv e bad :=
  standard e -> ParameterError lv (has_parameters e) bad.
Theorem extra_parameters name params bad :
  standard (name ++ SEMI :: params) ->
  check_params Should (name ++ SEMI :: params) bad -> bad = true.
Proof.
  intros S H. apply (H S eq_refl). unfold has_parameters.
  apply existsb_exists. exists SEMI. split; [apply in_or_app; right; now left|reflexivity].
Qed.
