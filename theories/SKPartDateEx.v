(** * SK-Q7-E3-C2 (file SKPartDateEx): one Last-Modified and two contents
      (T139)

    The resource is changed at 11.  Seconds are given for each example.  In
    each one two parts are true when they are made, have one Last-Modified,
    have no gap, and the whole is what the resource never had:
    - [same_second]: both changes are in one second.  The second part has a
      Date that is later, the first one has not: [Told_after] is needed for
      the one that was made first;
    - [clock_ahead]: both parts have such a Date, but that of the first is
      from a clock that is ahead: [Tells_dates] is what fails;
    - [other_variant]: nothing is changed, both Dates are late and true, and
      the two requests select two representations ([Sel]);
    - [dated_ok]: and with everything in order the parts are of one content.

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFMultipart HFReceive HFRepr HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCachePolicyEx SKReuse SKReuseEx SKCacheRun SKPart SKPartDate.
From FvHttp Require SKPartEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition early := B "Sun, 06 Nov 1994 08:49:36 GMT".
Definition late := B "Sun, 06 Nov 1994 08:49:37 GMT".
Definition dcfg := HFCachePolicyEx.cfg.
(** In [nat], and never computed. *)
Definition at_civil (n : nat) : civil := mkCivil 1994 11 6 8 49 n.
Definition l0 := to_seconds (at_civil 36).
Lemma next_second : to_seconds (at_civil 37) = S l0.
Proof. unfold l0, to_seconds, at_civil. cbn [c_year c_month c_day c_hour c_min c_sec]. generalize ((days_before_year 1994 + days_before_month 1994 11 + (6 - 1)) * 86400) (8 * 3600) (49 * 60). intros a b c. lia. Qed.
Lemma read_early : cache_date dcfg early = Some l0.
Proof. unfold cache_date, http_date, l0. assert (E : http_date_civil (k_year dcfg) (if k_date_ci dcfg then canon_case early else early) = Some (at_civil 36)) by (vm_compute; reflexivity). rewrite E. reflexivity. Qed.
Lemma read_late : cache_date dcfg late = Some (S l0).
Proof. unfold cache_date, http_date. assert (E : http_date_civil (k_year dcfg) (if k_date_ci dcfg then canon_case late else late) = Some (at_civil 37)) by (vm_compute; reflexivity). rewrite E. cbn [option_map]. now rewrite next_second. Qed.
Global Opaque l0.

(** ** The parts *)
Definition part_ (d cr b : bytes) : resp := mkResp 206 [(B "Last-Modified", early); (B "Date", d); (B "Content-Range", cr)] b.
Definition ask0 : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Range", B "bytes=0-1")] [] [].
Definition ask2 : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Range", B "bytes=2-3")] [] [].
Definition front_ (d b : bytes) : resp := part_ d (B "bytes 0-1/4") b.
Definition back_ (d b : bytes) : resp := part_ d (B "bytes 2-3/4") b.
Definition src (q : request) (t : nat) (a : resp) (x : nat) : source := Source q t a a true [mkPiece x (rbody a)].
Definition shown_ (b : bytes) : shown := Show (mkRep true None (Some l0) false) b.
Lemma lm_part d cr b : modified dcfg (rfields (part_ d cr b)) = Some l0.
Proof. unfold modified, cache_date_field. assert (E : field_values s_last_modified (rfields (part_ d cr b)) = [early]) by reflexivity. rewrite E. exact read_early. Qed.
Lemma date_part d cr b : dated dcfg (rfields (part_ d cr b)) = cache_date dcfg d.
Proof. unfold dated, cache_date_field. assert (E : field_values s_date (rfields (part_ d cr b)) = [d]) by reflexivity. now rewrite E. Qed.
Lemma fine_ W t q d cr x b c : W t q = Some (shown_ c) -> req_method q = s_GET -> len c = 4 -> client_part (rfields (part_ d cr b)) = Some (CRSat x (S x) 4) -> placed (rfields (part_ d cr b)) b = Some (x, b) -> InData c (x, b) -> Fine W 2027 (src q t (part_ d cr b) x).
Proof.
  intros E G L C P D. split.
  - apply (SKPartEx.true_206 _ _ _ _ (shown_ c) _ x (S x) (CRSat x (S x) 4)); [exact E| |reflexivity|exact C|left; cbn [shown_ sh_body]; now rewrite L|exact P|exact D]. intros e Te. discriminate Te.
  - split; [split; [reflexivity|split; [reflexivity|exists []; split; [symmetry; apply app_nil_r|reflexivity]]]|]. split; [|split; [exact G|now right]]. apply (R_cut _ _ x (S x)); [reflexivity|]. right. exists 4. exact C.
Qed.
Lemma joined_ (u v : bytes) : len u = 2 -> forall i x, has_byte [mkPiece 0 u; mkPiece 2 v] i x <-> has_byte [mkPiece 0 (u ++ v)] i x.
Proof. intros <- i x. apply SKPartEx.joins_two. Qed.
Lemma tells_date W sec t q d cr b n c : W t q = Some (shown_ c) -> cache_date dcfg d = Some n -> n <= sec t -> Tells_dates W dcfg sec t q (part_ d cr b).
Proof.
  intros E D L. split.
  - intros r l E' M. rewrite E in E'. injection E' as <-. rewrite lm_part in M. exact M.
  - intros m M. rewrite date_part, D in M. injection M as <-. exact L.
Qed.
Lemma told_late cr b : Told_after dcfg (rfields (part_ late cr b)) l0.
Proof. split; [apply lm_part|]. exists (S l0). split; [rewrite date_part; exact read_late|lia]. Qed.
(** The whole has no gap, its length was stated, and it is not [c]. *)
Definition Looks_whole (l : list source) (d : bytes) : Prop := (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 d] i v) /\ forall s, In s l -> Told s (len d).
Lemma looks_ q q' t t' d d' u v : len u = 2 -> len v = 2 -> Looks_whole [src q t (front_ d u) 0; src q' t' (back_ d' v) 2] (u ++ v).
Proof.
  intros Lu Lv. split; [exact (joined_ u v Lu)|]. rewrite length_app, Lu, Lv. intros s [<-|[<-|[]]]; left; [apply (T_one _ 0 1)|apply (T_one _ 2 3)]; reflexivity.
Qed.

(** ** A change in the second of the last change *)
Definition one_change : world := fun t _ => Some (shown_ (if t <? 11 then B "abcd" else B "efgh")).
(** The second ends at 12. *)
Definition sec_ (t : nat) : nat := if t <? 12 then l0 else S l0.
Definition all_ (q q' : request) : Prop := True.
Lemma sec_forward t t' : t <= t' -> sec_ t <= sec_ t'.
Proof. intros L. unfold sec_. destruct (Nat.ltb_spec t 12), (Nat.ltb_spec t' 12); lia. Qed.
Lemma change_dated : Dated_world one_change sec_ all_.
Proof.
  intros t q r l E M t' q' r1 r2 L Ls _ E1 E2. unfold one_change in *. injection E as <-. injection M as <-. injection E1 as <-. injection E2 as <-. cbn [shown_ sh_body]. unfold sec_ in Ls.
  destruct (Nat.ltb_spec t' 12); [lia|]. destruct (Nat.ltb_spec t' 11); [lia|]. destruct (Nat.ltb_spec t 11); [lia|reflexivity].
Qed.
Ltac fine c := apply (fine_ _ _ _ _ _ _ _ c); [reflexivity|reflexivity|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|split; [vm_compute; reflexivity|cbn; lia]].
Theorem same_second : let p := src ask0 10 (front_ early (B "ab")) 0 in let p' := src ask2 13 (back_ late (B "gh")) 2 in
  (forall t t', t <= t' -> sec_ t <= sec_ t') /\ Dated_world one_change sec_ all_ /\ (forall s, In s [p; p'] -> Fine one_change 2027 s /\ Tells_dates one_change dcfg sec_ (so_at s) (so_ask s) (so_made s) /\ modified dcfg (rfields (so_has s)) = Some l0) /\
  Told_after dcfg (rfields (so_has p')) l0 /\ Looks_whole [p; p'] (B "abgh") /\ forall t q r, one_change t q = Some r -> sh_body r <> B "abgh".
Proof.
  cbv zeta. split; [exact sec_forward|]. split; [exact change_dated|]. split; [|split; [apply told_late|split; [exact (looks_ _ _ _ _ _ _ (B "ab") (B "gh") eq_refl eq_refl)|]]].
  - intros s [<-|[<-|[]]]; (split; [|split; [|apply lm_part]]).
    + fine (B "abcd").
    + apply (tells_date _ _ _ _ _ _ _ l0 (B "abcd")); [reflexivity|exact read_early|apply Nat.le_refl].
    + fine (B "efgh").
    + apply (tells_date _ _ _ _ _ _ _ (S l0) (B "efgh")); [reflexivity|exact read_late|apply Nat.le_refl].
  - intros t q r E. unfold one_change in E. injection E as <-. cbn [shown_ sh_body]. destruct (t <? 11); discriminate.
Qed.
(** The same, with the Date of the first part a second too late. *)
Theorem clock_ahead : let p := src ask0 10 (front_ late (B "ab")) 0 in let p' := src ask2 13 (back_ late (B "gh")) 2 in
  (forall t t', t <= t' -> sec_ t <= sec_ t') /\ Dated_world one_change sec_ all_ /\ (forall s, In s [p; p'] -> Fine one_change 2027 s /\ Told_after dcfg (rfields (so_has s)) l0) /\
  ~ Tells_dates one_change dcfg sec_ 10 ask0 (so_made p) /\ Tells_dates one_change dcfg sec_ 13 ask2 (so_made p') /\ Looks_whole [p; p'] (B "abgh") /\ forall t q r, one_change t q = Some r -> sh_body r <> B "abgh".
Proof.
  cbv zeta. split; [exact sec_forward|]. split; [exact change_dated|]. split; [|split; [|split; [|split; [exact (looks_ _ _ _ _ _ _ (B "ab") (B "gh") eq_refl eq_refl)|]]]].
  - intros s [<-|[<-|[]]]; (split; [|apply told_late]); [fine (B "abcd")|fine (B "efgh")].
  - intros (_ & D). specialize (D (S l0)). unfold so_made, src, front_ in D. rewrite date_part in D. specialize (D read_late). change (S l0 <= l0) in D. lia.
  - apply (tells_date _ _ _ _ _ _ _ (S l0) (B "efgh")); [reflexivity|exact read_late|apply Nat.le_refl].
  - intros t q r E. unfold one_change in E. injection E as <-. cbn [shown_ sh_body]. destruct (t <? 11); discriminate.
Qed.

(** ** Two representations, and no change at all *)
Definition picks (q : request) : bool := match field_values (B "accept-language") (req_fields q) with [] => false | _ => true end.
Definition two_kinds : world := fun _ q => Some (shown_ (if picks q then B "efgh" else B "abcd")).
Definition same_kind (q q' : request) : Prop := picks q = picks q'.
Definition ask2' : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "Accept-Language", B "fr"); (B "Range", B "bytes=2-3")] [] [].
Theorem other_variant : let p := src ask0 13 (front_ late (B "ab")) 0 in let p' := src ask2' 14 (back_ late (B "gh")) 2 in
  (forall t t', t <= t' -> sec_ t <= sec_ t') /\ Dated_world two_kinds sec_ same_kind /\ (forall s, In s [p; p'] -> Fine two_kinds 2027 s /\ Dated_part two_kinds dcfg sec_ l0 s) /\ (exists i, target_of ask0 = Some i /\ target_of ask2' = Some i) /\ (forall t t' q, two_kinds t q = two_kinds t' q) /\
  ~ same_kind ask0 ask2' /\ Looks_whole [p; p'] (B "abgh") /\ forall t q r, two_kinds t q = Some r -> sh_body r <> B "abgh".
Proof.
  cbv zeta. split; [exact sec_forward|]. split; [|split; [|split; [eexists; split; vm_compute; reflexivity|split; [reflexivity|split; [vm_compute; discriminate|split; [exact (looks_ _ _ _ _ _ _ (B "ab") (B "gh") eq_refl eq_refl)|]]]]]].
  - intros t q r l _ _ t' q' r1 r2 _ _ S E1 E2. unfold two_kinds in *. injection E1 as <-. injection E2 as <-. unfold same_kind in S. now rewrite S.
  - intros s [<-|[<-|[]]]; (split; [|split; [|apply told_late]]).
    + fine (B "abcd").
    + apply (tells_date _ _ _ _ _ _ _ (S l0) (B "abcd")); [reflexivity|exact read_late|apply Nat.le_refl].
    + fine (B "efgh").
    + apply (tells_date _ _ _ _ _ _ _ (S l0) (B "efgh")); [reflexivity|exact read_late|apply Nat.le_refl].
  - intros t q r E. unfold two_kinds in E. injection E as <-. cbn [shown_ sh_body]. destruct (picks q); discriminate.
Qed.

(** ** In order *)
Theorem dated_ok : let p := src ask0 12 (front_ late (B "ef")) 0 in let p' := src ask2 13 (back_ late (B "gh")) 2 in
  (forall s, In s [p; p'] -> Fine one_change 2027 s /\ Dated_part one_change dcfg sec_ l0 s) /\ Looks_whole [p; p'] (B "efgh") /\ forall s, In s [p; p'] -> exists r, one_change (so_at s) (so_ask s) = Some r /\ B "efgh" = sh_body r.
Proof.
  cbv zeta. assert (H : forall s, In s [src ask0 12 (front_ late (B "ef")) 0; src ask2 13 (back_ late (B "gh")) 2] -> Fine one_change 2027 s /\ Dated_part one_change dcfg sec_ l0 s).
  { intros s [<-|[<-|[]]]; (split; [fine (B "efgh")|split; [|apply told_late]]); (apply (tells_date _ _ _ _ _ _ _ (S l0) (B "efgh")); [reflexivity|exact read_late|apply Nat.le_refl]). }
  pose proof (looks_ ask0 ask2 12 13 late late (B "ef") (B "gh") eq_refl eq_refl) as K. split; [exact H|]. split; [exact K|].
  refine (dated_whole one_change 2027 dcfg sec_ all_ change_dated l0 _ _ (B "efgh") H (fun _ _ _ _ => I) (or_introl eq_refl) (proj2 K _ (or_introl eq_refl)) _ (proj1 K)). intros X. discriminate X.
Qed.
