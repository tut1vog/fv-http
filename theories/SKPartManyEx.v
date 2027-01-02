(** * SK-Q7-E3-C2 (file SKPartManyEx): several parts, and the connection is
      lost (T138)

    The resource is ["abcdef"] with one strong tag.  The response has the
    octets 0-1 and 4-5 as two parts.
    - [cut_mid]: it breaks off after the first octet of the second part.
      There are two pieces, ["ab"] at 0 and ["e"] at 4;
    - [past_the_part]: it breaks off in the delimiter after the second part.
      The open text has the octets of the delimiter at its end; the piece
      that is read has not, and one with all of the text would not be true;
    - [mended]: [cut_mid] and a later 206 with the octets 2-5: every
      condition of [SKPartMany.cut_whole], and the whole is the resource.

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules H1Ser HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFVia HFMedia HFMultipart HFReceive HFRepr HFCacheRange SKReuse SKCacheRun SKPart SKPartMany.
From FvHttp Require SKPartEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** A true response of several parts. *)
Lemma true_many W y t q r a v m bnd ts qs l : W t q = Some r -> Tells r a -> status a = 206 -> values s_content_range a = [] -> values s_content_type a = [v] -> MediaText m v -> ByteRanges m bnd -> MultiBody false bnd ts (rbody a) -> Apart bnd ts -> Forall2 PartOf qs ts ->
  map Some l = map (fun b => placed (b_fields b) (b_data b)) qs -> Forall (InData (sh_body r)) l -> (forall b x z n, In b qs -> client_part (b_fields b) = Some (CRSat x z n) -> n = len (sh_body r)) -> True_all W y t q a.
Proof.
  intros E T S N V M R MB A F El I Nn. assert (H : Holds206 a l) by (split; [exact S|]; right; split; [exact N|]; exists v, m, bnd, ts, qs; repeat (split; [assumption|]); assumption). split; [split; intros X; congruence|]. split.
  - intros _ _. exists r. split; [exact E|]. split; [exact T|]. split; [now exists l|]. intros l' H'. now rewrite (holds_one _ _ _ H' H).
  - intros _ r' n E' To. rewrite E in E'. injection E' as <-. inversion To as [n0 S'|x' z' n0 _ C|v' m' b' ts' ps' p x' z' n0 _ _ V' M' R' MB' A' F' Ip Cp]; subst; [congruence| |].
    + unfold client_part in C. unfold values in N. rewrite N in C. discriminate C.
    + rewrite V in V'. injection V' as <-. pose proof (media_one _ _ _ M M') as <-. destruct R as (_ & _ & R), R' as (_ & _ & R'). rewrite R in R'. injection R' as <-. rewrite (multi_one _ _ _ _ _ _ MB MB' A A') in F. rewrite <- (parts_one _ _ _ F F') in Ip. exact (Nn _ _ _ _ Ip Cp).
Qed.

(** ** The response *)
Definition bnd_ := B "x".
Definition p0 : bpart := mkPart [(B "Content-Range", B "bytes 0-1/6")] (B "ab").
Definition p1 : bpart := mkPart [(B "Content-Range", B "bytes 4-5/6")] (B "ef").
Definition text_ (b : bpart) : bytes := part_text (b_fields b) (b_data b).
Definition head_ : list field := [(B "ETag", [x22; x76; x22]); (B "Content-Type", s_multipart ++ bnd_)].
Definition to_open : bytes := [x2d; x2d] ++ bnd_ ++ text_ p0 ++ delimiter bnd_.
Definition full_ : resp := mkResp 206 head_ (to_open ++ text_ p1 ++ delimiter bnd_ ++ [x2d; x2d]).
Definition shown_ : shown := Show (mkRep true (Some (mkEtag false (B "v"))) None false) (B "abcdef").
Definition world_ : world := fun _ _ => Some shown_.
Definition ask0 : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Range", B "bytes=0-1,4-5")] [] [].
Definition ask1 : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Range", B "bytes=2-")] [] [].
Lemma bnd_ok : BoundaryOk bnd_. Proof. apply boundaryb_iff. vm_compute. reflexivity. Qed.
Lemma part_ok b : Forall (fun f => field_ok f = true) (b_fields b) -> PartOf b (text_ b).
Proof. intros K. split; [apply part_printed, fields_lines, K|exact K]. Qed.
Lemma ok0 : Forall (fun f => field_ok f = true) (b_fields p0). Proof. constructor; [vm_compute; reflexivity|constructor]. Qed.
Lemma ok1 : Forall (fun f => field_ok f = true) (b_fields p1). Proof. constructor; [vm_compute; reflexivity|constructor]. Qed.
Lemma tells_ a : rfields a = head_ -> Tells shown_ a.
Proof. intros F e. rewrite F. intros E. assert (Q : resp_etag head_ = Some (mkEtag false (B "v"))) by (vm_compute; reflexivity). rewrite Q in E. injection E as <-. reflexivity. Qed.
Lemma media_ : MediaText (multi_media bnd_) (s_multipart ++ bnd_) /\ ByteRanges (multi_media bnd_) bnd_.
Proof. apply multipart_type; [discriminate|vm_compute; reflexivity]. Qed.
Lemma full_body : MultiBody false bnd_ [text_ p0; text_ p1] (rbody full_).
Proof.
  split; [exact bnd_ok|]. split; [discriminate|]. exists [], (text_ p0 ++ delimiter bnd_ ++ text_ p1 ++ delimiter bnd_ ++ [x2d; x2d]). split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  apply (E_part false bnd_ [] (text_ p0)); [split; [constructor|discriminate]|eexists; reflexivity|]. apply (E_part false bnd_ [] (text_ p1)); [split; [constructor|discriminate]|eexists; reflexivity|]. apply (E_close false bnd_ [] []); [split; [constructor|discriminate]|now left].
Qed.
Lemma full_true t q : True_all world_ 2027 t q full_.
Proof.
  apply (true_many world_ 2027 t q shown_ full_ (s_multipart ++ bnd_) (multi_media bnd_) bnd_ [text_ p0; text_ p1] [p0; p1] [(0, B "ab"); (4, B "ef")]); [reflexivity|now apply tells_|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|apply media_|apply media_|exact full_body| | | | |].
  - constructor; [vm_compute; reflexivity|]. constructor; [vm_compute; reflexivity|constructor].
  - constructor; [exact (part_ok _ ok0)|]. constructor; [exact (part_ok _ ok1)|constructor].
  - vm_compute. reflexivity.
  - constructor; [split; [vm_compute; reflexivity|cbn; lia]|]. constructor; [split; [vm_compute; reflexivity|cbn; lia]|constructor].
  - intros b x z n [<-|[<-|[]]] C; vm_compute in C; injection C as <- <- <-; reflexivity.
Qed.

(** ** What the client has *)
(** The second part up to [d] of its data and what follows. *)
Definition seen (d : bytes) : resp := mkResp 206 head_ (to_open ++ text_ (mkPart (b_fields p1) d)).
Definition open_ (d : bytes) : bpart := mkPart (b_fields p1) d.
Lemma seen_cut d : Cut_body bnd_ [text_ p0] (Some (text_ (open_ d))) (rbody (seen d)).
Proof.
  split; [exact bnd_ok|]. exists [], (text_ p0 ++ delimiter bnd_ ++ text_ (open_ d)). split; [cbn [seen rbody]; unfold to_open, delimiter; rewrite <- !app_assoc; reflexivity|]. split; [vm_compute; reflexivity|].
  apply (O_part bnd_ [] (text_ p0)); [constructor|eexists; reflexivity|vm_compute; reflexivity|]. apply (O_open bnd_ [] (text_ (open_ d))); [constructor|eexists; reflexivity].
Qed.
Lemma seen_read d : Read_many (seen d) [p0; open_ d] [mkPiece 0 (B "ab"); mkPiece 4 (firstn 2 d)].
Proof.
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. exists (s_multipart ++ bnd_), (multi_media bnd_), bnd_, [text_ p0], (Some (text_ (open_ d))). split; [vm_compute; reflexivity|]. split; [apply media_|]. split; [apply media_|]. split; [apply seen_cut|].
  exists [p0], [(0, B "ab")], [open_ d], [mkPiece 4 (firstn 2 d)]. split; [constructor; [exact (part_ok _ ok0)|constructor]|]. split; [vm_compute; reflexivity|]. split; [|split; reflexivity].
  apply (Op_some _ (open_ d) 4 5). split; [exact (part_ok (open_ d) ok1)|]. split; [lia|]. right. exists 6. vm_compute. reflexivity.
Qed.
Lemma seen_got d z : B "ef" ++ delimiter bnd_ ++ [x2d; x2d] = d ++ z -> Received full_ (seen d) false.
Proof.
  intros E. split; [reflexivity|]. split; [reflexivity|]. exists z. split; [|discriminate]. cbn [full_ seen rbody]. rewrite <- app_assoc. f_equal. unfold text_, open_, part_text. cbn [b_fields b_data p1]. rewrite <- !app_assoc. do 3 f_equal. exact E.
Qed.
Theorem cut_mid : Received full_ (seen (B "e")) false /\ True_all world_ 2027 10 ask0 full_ /\ Read_many (seen (B "e")) [p0; open_ (B "e")] [mkPiece 0 (B "ab"); mkPiece 4 (B "e")].
Proof. split; [apply (seen_got _ (B "f" ++ delimiter bnd_ ++ [x2d; x2d])); reflexivity|]. split; [apply full_true|exact (seen_read (B "e"))]. Qed.
Theorem past_the_part : let d := B "ef" ++ crlf ++ [x2d; x2d] in Received full_ (seen d) false /\ Read_many (seen d) [p0; open_ d] [mkPiece 0 (B "ab"); mkPiece 4 (B "ef")] /\ b_data (open_ d) = d /\ ~ true_piece (sh_body shown_) (mkPiece 4 d).
Proof. cbv zeta. split; [apply (seen_got _ (bnd_ ++ [x2d; x2d])); reflexivity|]. split; [exact (seen_read (B "ef" ++ crlf ++ [x2d; x2d]))|]. split; [reflexivity|]. unfold true_piece. vm_compute. discriminate. Qed.

(** ** With the rest *)
Definition rest_ : resp := mkResp 206 [(B "ETag", [x22; x76; x22]); (B "Content-Range", B "bytes 2-5/6")] (B "cdef").
Definition s0 : source := Source ask0 10 full_ (seen (B "e")) false [mkPiece 0 (B "ab"); mkPiece 4 (B "e")].
Definition s1 : source := Source ask1 12 rest_ rest_ true [mkPiece 2 (B "cdef")].
Definition root_ : ident := match target_of ask0 with Some i => i | None => HFCacheRangeEx.root_uri end.
Lemma strong_ : Strong_res world_.
Proof. intros t t' q q' tg r r' e _ _ E E' _ _ _. unfold world_ in *. congruence. Qed.
Lemma no_gap i v : has_byte (held [s0; s1]) i v <-> has_byte [mkPiece 0 (B "abcdef")] i v.
Proof.
  split.
  - intros (p & j & I & -> & N). exists (mkPiece 0 (B "abcdef")), (p_first p + j). split; [now left|]. split; [reflexivity|]. destruct I as [<-|[<-|[<-|[]]]]; cbn [p_first p_data] in *; do 6 (destruct j as [|j]; [try discriminate N; exact N|]); destruct j; discriminate N.
  - intros (p & j & [<-|[]] & -> & N). cbn [p_first p_data] in *. destruct j as [|[|j]]; [exists (mkPiece 0 (B "ab")), 0; split; [now left|split; [reflexivity|exact N]]|exists (mkPiece 0 (B "ab")), 1; split; [now left|split; [reflexivity|exact N]]|].
    exists (mkPiece 2 (B "cdef")), j. split; [do 2 right; now left|]. split; [reflexivity|exact N].
Qed.
Theorem mended : (forall s, In s [s0; s1] -> Has world_ 2027 s /\ Part_of root_ (mkEtag false (B "v")) s) /\ Told_part s0 (len (B "abcdef")) /\ (forall i v, has_byte (held [s0; s1]) i v <-> has_byte [mkPiece 0 (B "abcdef")] i v) /\
  forall s, In s [s0; s1] -> exists r, world_ (so_at s) (so_ask s) = Some r /\ B "abcdef" = sh_body r.
Proof.
  assert (H : forall s, In s [s0; s1] -> Has world_ 2027 s /\ Part_of root_ (mkEtag false (B "v")) s).
  { intros s [<-|[<-|[]]]; (split; [|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|reflexivity]]]).
    - right. destruct cut_mid as (R & T & Rd). split; [exact T|]. split; [exact R|]. split; [eexists; exact Rd|reflexivity].
    - left. split; [|split; [split; [reflexivity|split; [reflexivity|exists []; split; [symmetry; apply app_nil_r|reflexivity]]]|split; [|split; [reflexivity|now right]]]].
      + apply (SKPartEx.true_206 _ _ _ _ shown_ _ 2 5 (CRSat 2 5 6)); [reflexivity| |reflexivity|vm_compute; reflexivity|now left|vm_compute; reflexivity|split; [vm_compute; reflexivity|cbn; lia]].
        intros e E. vm_compute in E. injection E as <-. reflexivity.
      + apply (R_cut rest_ true 2 5); [reflexivity|]. right. exists 6. vm_compute. reflexivity. }
  assert (T : Told_part s0 (len (B "abcdef"))) by (exists [p0; open_ (B "e")], p0, 0, 1; split; [exact (seen_read (B "e"))|split; [now left|vm_compute; reflexivity]]).
  split; [exact H|]. split; [exact T|]. split; [exact no_gap|]. exact (cut_whole _ _ _ _ _ s0 (B "abcdef") strong_ H (or_introl eq_refl) (or_introl T) no_gap).
Qed.
