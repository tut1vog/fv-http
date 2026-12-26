(** End-to-end range completion, gap, validation and origin examples. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Range Cache CacheMore
  Origin Client206 HFContext HFStatus HFMethod HFReceive HFPartial HFUri HFResource HFOrigin
  HFCacheRangeHeaders HFCacheRange HFCacheRangeUnion HFCacheRangeInvalidation.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition clocked := mkCfg false true false false 2026 0 true true false None.
Definition ordinary q r :=
  may_store clocked (req_method q) (status r) (req_fields q) (rfields r) = true.
Definition raw := Policy true (fun _ => False) (fun _ => False)
  (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
  (fun n => n = s_content_range) (fun _ => false) (bytes_eqb s_content_range).

Lemma raw_keeps fs : storage_ok raw fs.
Proof.
  intros n _. unfold excluded. cbn [raw directive_forbids proxy_keyed omit_storage].
  intuition discriminate.
Qed.

Lemma raw_updates fs : refresh_ok raw fs.
Proof.
  split; [apply raw_keeps|]. intros n _ E. left. cbn [raw omit_refresh] in E.
  apply bytes_eqb_eq in E. symmetry. exact E.
Qed.

Definition site := mkOrigin Http (B "a") 80.
Definition root_uri := mkIdent site (B "/") None.
Definition second_uri := mkIdent site (B "/more") None.
Definition other_uri := mkIdent (mkOrigin Https (B "a") 443) (B "/") None.

Definition tag : field := (s_etag, [x22;x76;x22]).
Definition first_get := mkRequest s_GET (B "/") (1,1) [(s_host,B "a")] [] [].
Definition first_fields := [tag;(s_content_length,B "2")].
Definition first_response := mkResp 200 first_fields [x61].
Definition first_entry := Entry 200 first_fields [mkPiece 0 [x61]] true.
Definition older := Sample root_uri first_get first_response first_entry 1 false.

Definition held_tag := mkHeld (Some (mkEtag false [x76])) None.
Definition last_get := range_ask false 0 held_tag (B "/") (1,1) [].
Definition last_fields := [tag;(s_content_length,B "1");(s_content_range,B "bytes 1-1/2")].
Definition last_response := mkResp 206 last_fields [x62].
Definition last_entry := Entry 206 last_fields [mkPiece 1 [x62]] true.
Definition newer := Sample root_uri last_get last_response last_entry 2 false.

Lemma known_bytes us :
  Forall (fun u => u = s_bytes) us -> capable (byte_cache clocked) us.
Proof.
  rewrite Forall_forall. intros K. split; [reflexivity|]. split; [reflexivity|].
  intros u U. rewrite (K _ U). reflexivity.
Qed.

Lemma stored_200 : admitted ordinary (byte_cache clocked) older.
Proof.
  exists false. split.
  - split; [reflexivity|].
    split; [apply known_bytes; vm_compute; constructor|].
    split; [reflexivity|]. split; [reflexivity|left; reflexivity].
  - split; [apply interrupted_get; reflexivity|]. split; [reflexivity|].
    split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.

Lemma stored_206 : admitted ordinary (byte_cache clocked) newer.
Proof.
  exists true. split.
  - split; [reflexivity|].
    split; [apply known_bytes; vm_compute; repeat constructor|].
    split; [reflexivity|]. split; [reflexivity|right; reflexivity].
  - split.
    + apply read_parts; [|discriminate]. split; [reflexivity|].
      left. exists (1,[x62]). split; [vm_compute; reflexivity|reflexivity].
    + split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.

Example optional_storage :
  storage_choice (ordinary first_get first_response) (byte_cache clocked)
    first_get first_response true false None /\
  storage_choice (ordinary first_get first_response) (byte_cache clocked)
    first_get first_response true false (Some first_entry).
Proof.
  split; [constructor|]. constructor. destruct stored_200 as [ended E].
  assert (D : ended = false).
  { exact (proj2 (proj2 (proj2 (explicitly_incomplete _ _ _ _ _ _ _
      (store_fragment _ _ _ _ _ _ _ E)))) eq_refl). }
  subst. exact E.
Qed.

Lemma both_bytes : contiguous (pool [newer;older]) 0 [x61;x62].
Proof.
  intros i v. change (has_byte [mkPiece 1 [x62];mkPiece 0 [x61]] i v <-> has_byte [mkPiece 0 [x61;x62]] i v).
  split.
  - intros (p & j & [<-|[<-|[]]] & -> & B); destruct j as [|[|j]]; try discriminate.
    + exists (mkPiece 0 [x61;x62]),1. auto using in_eq.
    + exists (mkPiece 0 [x61;x62]),0. auto using in_eq.
  - intros (p & j & [<-|[]] & -> & B). destruct j as [|[|[|j]]]; try discriminate.
    + exists (mkPiece 0 [x61]),0. split; [right; left; reflexivity|]. split; [reflexivity|exact B].
    + exists (mkPiece 1 [x62]),0. split; [left; reflexivity|]. split; [reflexivity|exact B].
Qed.

Definition final_response := mkResp 200 (complete_fields first_fields (mkPiece 0 [x61;x62])) [x61;x62].

Theorem successful_fill :
  fill ordinary (byte_cache clocked) clocked raw newer [older] 2 final_response [first_fields].
Proof.
  split.
  - exists Should,false,false,0,held_tag,(map closed (plan false 0 (1,1) [])).
    apply range_ask_ok. reflexivity.
  - split; [reflexivity|]. constructor.
    + constructor; [exact stored_206|]. constructor; [exact stored_200|constructor].
    + split; [discriminate|]. split; [split; [apply Nat.le_succ_diag_r|exact I]|].
      exists (VTag [x76]). intros x [<-|[<-|[]]]; split; reflexivity.
    + apply raw_updates.
    + vm_compute. reflexivity.
    + change (process 2 first_fields (pool [newer;older]) (Whole final_response)).
      exact (full_result _ _ _ _ eq_refl both_bytes).
Qed.

Example one_range_only :
  byte_answer first_get 2 first_entry last_response -> False.
Proof. intros (rs & R & _). discriminate. Qed.

Example first_only_hole :
  ~ entire (pieces first_entry) 2.
Proof.
  apply (gap_not_complete _ _ 1); [lia|]. intros v H.
  apply one_piece in H as [_ E]. discriminate.
Qed.

Example separated_not_whole :
  ~ entire [mkPiece 0 [x61];mkPiece 2 [x63]] 3.
Proof.
  apply (gap_not_complete _ _ 1); [lia|]. intros v (p & j & [<-|[<-|[]]] & E & V);
    cbn [p_first] in E; [destruct j as [|[|j]]; try discriminate|]; lia.
Qed.

Definition no_extensions : registry := fun _ => None.

Example unregistered_redirect : fires no_extensions (B "XMETHOD") 303 = true.
Proof. reflexivity. Qed.
Example registered_safe :
  fires (fun _ => Some (mkProps true true false)) (B "XMETHOD") 303 = false.
Proof. reflexivity. Qed.
Example error_unchanged : fires no_extensions s_POST_h 400 = false.
Proof. reflexivity. Qed.

Definition stored_at u m := mkSt u m [] 200 first_fields 0 1.
Definition a := Slot root_uri (stored_at (B "http://a/") s_GET) false.
Definition b := Slot root_uri (stored_at (B "HTTP://A:80/") s_HEAD_c) false.
Definition c := Slot second_uri (stored_at (B "http://a/more") s_GET) false.
Definition d := Slot other_uri (stored_at (B "https://a/") s_GET) false.

Example normalized_keys : Forall coherent [a;b;c;d].
Proof. repeat constructor. Qed.

Example mark_or_evict :
  event no_extensions s_POST_h 204 root_uri [second_uri;other_uri] [a;b;c;d] [mark b;mark c;d].
Proof.
  apply remove_match; [apply always_target; reflexivity|].
  apply mark_match; [apply always_target; reflexivity|].
  apply mark_match.
  - split; [reflexivity|right; split; [left; reflexivity|reflexivity]].
  - apply unaffected; [apply never_cross_origin; discriminate|constructor].
Qed.

Example keep_related :
  event no_extensions s_POST_h 204 root_uri [] [c] [c].
Proof.
  apply unaffected; [|constructor]. intros [_ [E|[[] _]]]. discriminate.
Qed.

Example answer_one_octet :
  byte_answer last_get 2 last_entry last_response.
Proof.
  exists [(1,1)]. split; [reflexivity|].
  split; [|reflexivity]. intros _. split; [reflexivity|]. split.
  - exists 1,1. split; [left; reflexivity|]. apply span_single. reflexivity.
  - exists [mkPiece 1 [x62]]. split; [discriminate|]. split.
    + split; [reflexivity|]. left. exists (1,[x62]). split; reflexivity.
    + intros i v H. exact H.
Qed.

Example foreign_unit_rejected :
  ~ permitted True (byte_cache clocked) [B "widgets"] s_GET 206 true.
Proof.
  intros [_ [[_ [_ K]] _]].
  specialize (K (B "widgets") (or_introl eq_refl)). discriminate.
Qed.

Example no_range_support :
  ~ retain True (Cap false true (fun _ => true)) first_get first_response true false first_entry.
Proof.
  intros R. destruct (both_fields_required _ _ _ _ _ _ _ R) as [H _]. discriminate.
Qed.

Example cannot_complete_alone :
  ~ process 2 first_fields (pieces first_entry) (Whole final_response).
Proof.
  intros H. inversion H as [data L U| | |]; subst.
  apply first_only_hole. eexists; split; eassumption.
Qed.

Example hidden_clock :
  ~ strong clocked older (VDate 1).
Proof. apply uncertain_date. reflexivity. Qed.

Example prefix_stays_incomplete :
  process 2 first_fields (pieces first_entry) (Prefix first_entry).
Proof.
  apply (prefix_result _ _ _ [x61]); [apply Nat.le_refl|].
  intros i v. reflexivity.
Qed.
