(** Octets that keep the strict grammar are read in one way only.

    [Ambiguity.req_unique] and [Response.resp_unique] say that two readers
    of the same octets get the same message up to runs of spaces in field
    values: a recipient that unfolds a folded line chooses how many spaces
    to put there.  A sender that keeps the grammar writes no folded line,
    so the choice does not arise.  [request_exact], [response_exact]: what
    any profile reads from octets that the strict one accepts is the same
    message, field for field and octet for octet, trailers included. *)

From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Mono SpRun Ambiguity Response.
From FvHttp Require Complete.
Import ListNotations.
Set Default Goal Selector "!".

Lemma split_at (P : byte -> bool) u u' a a' s s' : Forall (fun b => P b = true) u -> Forall (fun b => P b = true) u' -> P a = false -> P a' = false ->
  u ++ a :: s = u' ++ a' :: s' -> u = u' /\ a :: s = a' :: s'.
Proof.
  revert u'. induction u as [|b u IH]; intros [|b' u'] F F' A A' E; cbn in E.
  - auto.
  - injection E as -> _. apply Forall_inv in F'. congruence.
  - injection E as -> _. apply Forall_inv in F. congruence.
  - injection E as -> E. apply Forall_inv_tail in F, F'. destruct (IH _ F F' A A' E) as [-> X]. auto.
Qed.
Definition in_name b := not_colon b && not_sp_htab b.
Lemma name_in n : matches field_name n -> Forall (fun b => in_name b = true) n.
Proof. apply alpha_ok_sound. vm_compute. reflexivity. Qed.
Lemma ws_not_name b : is_sp_htab b = true -> in_name b = false.
Proof. unfold in_name, not_sp_htab. intros ->. now rewrite andb_false_r. Qed.
Lemma name_starts n : matches field_name n -> exists b n', n = b :: n' /\ is_sp_htab b = false.
Proof.
  intros M. destruct n as [|b n]; [exfalso; revert M; rewrite <- matchb_spec; vm_compute; discriminate|].
  exists b, n. split; [reflexivity|]. apply name_in, Forall_inv in M. destruct (is_sp_htab b) eqn:E; [|reflexivity]. rewrite (ws_not_name _ E) in M. discriminate.
Qed.

Lemma line_of_field q pos x n r x1 : pline strict pos x = LOk (n ++ COLON :: r) x1 -> matches field_name n -> crfree r -> pline q pos x = LOk (n ++ COLON :: r) x1.
Proof.
  intros E M C. rewrite (pline_mono strict q (profile_le_strict q) _ _ _ _ E). f_equal. apply qview_crfree.
  apply crfree_app. split; [exact (crfree_of _ _ crf_field_name M)|]. constructor; [reflexivity|exact C].
Qed.
Lemma flush_one q pos cur o o' : flush strict pos cur = Some o -> flush q pos cur = Some o' -> o' = o.
Proof. intros A B. rewrite (flush_mono strict q (profile_le_strict q) _ _ _ A) in B. congruence. Qed.

Theorem fields_exact pos cur first x fs x' : Fields strict pos cur first x fs x' ->
  forall q first' fs2 x2, Fields q pos cur first' x fs2 x2 -> fs2 = fs /\ x2 = x'.
Proof.
  remember strict as p eqn:Ep. induction 1 as [cur first x x' o E Hf|cur first x x1 n r o fs x' E Hn Hf H IH|cur first x x1 n w r o fs x' Hwc E Hn Hw Hwf Hf _ IH
    |x x1 b c fs x' Hc|first x x1 n r b c k fs x' Hu]; subst p; intros q first' fs2 x2 D.
  - pose proof (pline_mono strict q (profile_le_strict q) _ _ _ _ E) as E'. rewrite qview_nil in E'.
    inversion D as [? ? ? ? o' L G|? ? ? ? n r ? ? ? L N|? ? ? ? n w r ? ? ? ? L|? ? b c ? ? ? L|? ? ? ? ? b c ? ? ? ? L]; subst; rewrite E' in L; try discriminate L.
    + injection L as <-. rewrite (flush_one _ _ _ _ _ Hf G). auto.
    + injection L as L _. destruct n; discriminate L.
    + injection L as L _. destruct n; [destruct w|]; discriminate L.
  - assert (C : crfree r) by exact (proj2 (Fields_mono_cr strict strict (profile_le_strict _) _ _ _ _ _ _ H) n r eq_refl).
    pose proof (line_of_field q pos _ _ _ _ E Hn C) as E'. pose proof (name_in _ Hn) as Fn.
    destruct (name_starts _ Hn) as (b0 & n0 & En & B0).
    inversion D as [? ? ? ? o' L G|? ? ? ? n1 r1 ? ? ? L N G T|? ? ? ? n1 w r1 ? ? ? ? L N W Wf G T|? ? b c ? ? ? L B|? ? ? ? ? b c ? ? ? ? L B]; subst; rewrite E' in L; injection L as L L2.
    + discriminate L.
    + pose proof (split_at in_name _ _ COLON COLON r r1 Fn (name_in _ N) eq_refl eq_refl L) as [X Y]. rewrite <- X in *. injection Y as <-. subst.
      destruct (IH _ _ _ _ T) as [-> ->]. rewrite (flush_one _ _ _ _ _ Hf G). auto.
    + exfalso. destruct w as [|a w]; [contradiction|]. cbn in Wf. apply andb_true_iff in Wf as [Wa _]. cbn [app] in L.
      pose proof (split_at in_name _ _ COLON a r (w ++ COLON :: r1) Fn (name_in _ N) eq_refl (ws_not_name _ Wa) L) as [_ Y]. injection Y as <- _. discriminate Wa.
    + exfalso. first [congruence|injection L as <- _; congruence].
    + exfalso. first [congruence|injection L as <- _; congruence].
  - destruct pos; discriminate Hwc.
  - discriminate Hc.
  - destruct pos; discriminate Hu.
Qed.

Theorem head_exact x rl fs x' : Head strict x rl fs x' -> forall q rl2 fs2 x2, Head q x rl2 fs2 x2 -> fs2 = fs /\ x2 = x'.
Proof.
  destruct 1 as [x x1 rl fs x' S|x c x1 rl fs x' E R F]; [discriminate S|]. intros q rl2 fs2 x2 D.
  pose proof (pline_mono strict q (profile_le_strict q) _ _ _ _ E) as E'.
  destruct D as [x x3 rl2 fs2 x2 S L _|x c' x3 rl2 fs2 x2 L _ G]; rewrite E' in L.
  - exfalso. injection L as L _. assert (N : c <> []).
    { inversion R; subst; [|discriminate]. match goal with M : matches method_r ?m |- _ => destruct m; [exfalso; revert M; rewrite <- matchb_spec; vm_compute; discriminate|discriminate] end. }
    unfold qview in L. destruct (_ && _); [|contradiction]. destruct c; [contradiction|discriminate L].
  - injection L as _ <-. exact (fields_exact _ _ _ _ _ _ F _ _ _ _ G).
Qed.

Lemma hex_split h h' e e' : Forall (fun b => is_hexdig b = true) h -> Forall (fun b => is_hexdig b = true) h' -> matches chunk_ext e -> matches chunk_ext e' -> h ++ e = h' ++ e' -> h = h' /\ e = e'.
Proof.
  intros F F' E E' X.
  assert (O : forall e, matches chunk_ext e -> Complete.hd_ok is_hexdig e).
  { intros [|b u] M; [exact I|]. pose proof (first_ok_sound _ _ _ _ chunk_ext_first M) as Y. exact (proj1 (negb_true_iff _) Y). }
  pose proof (Complete.span_take is_hexdig _ _ F (O _ E)) as S. pose proof (Complete.span_take is_hexdig _ _ F' (O _ E')) as S'. rewrite X in S. rewrite S in S'. injection S' as -> ->. auto.
Qed.
Theorem chunked_exact x d tr x' : Chunked strict x d tr x' -> forall q d2 tr2 x2, Chunked q x d2 tr2 x2 -> d2 = d /\ tr2 = tr /\ x2 = x'.
Proof.
  assert (Z : forall u, matches zeros u -> Forall (fun b => is_hexdig b = true) u) by (intros u0; apply alpha_ok_sound; vm_compute; reflexivity).
  assert (K : forall u, matches chunk_size u -> Forall (fun b => is_hexdig b = true) u) by (intros u0; apply alpha_ok_sound; vm_compute; reflexivity).
  assert (V : forall u, matches zeros u -> hex_value u = 0) by (intros u M; apply hex_value_zeros; eapply Forall_impl; [|exact (alpha_ok_sound _ _ _ zeros_zero M)]; intros b Hb; apply byte_eqb_eq; exact Hb).
  assert (Li : forall q h e x x1, line false (bare_cr_chunk strict) x = LOk (h ++ e) x1 -> Forall (fun b => is_hexdig b = true) h -> matches chunk_ext e -> line false (bare_cr_chunk q) x = LOk (h ++ e) x1).
  { intros q h e y y1 E H M. apply (chunk_line_mono strict q (profile_le_strict q)); [|exact E]. apply crfree_app. split; [|exact (crfree_of _ _ crf_chunk_ext M)].
    eapply Forall_impl; [|exact H]. intros b B. destruct b; first [reflexivity|vm_compute in B; discriminate B]. }
  remember strict as p eqn:Ep. induction 1 as [x x1 zs ext tr x' E Hz He Hf|x x1 hs ext d x2 data tr x' E Hh He Hpos Hlen Ex _ IH]; subst p; intros q d2 tr2 y2 D.
  - pose proof (Li q _ _ _ _ E (Z _ Hz) He) as E'. destruct D as [x x3 zs' ext' tr2 y2 L Hz' He' G|x x3 hs' ext' d' x4 data' tr2 y2 L Hh' He' Hp' _ _ _]; rewrite E' in L; injection L as L ->.
    + destruct (fields_exact _ _ _ _ _ _ Hf _ _ _ _ G) as [-> ->]. auto.
    + exfalso. destruct (hex_split _ _ _ _ (Z _ Hz) (K _ Hh') He He' L) as [<- _]. rewrite (V _ Hz) in Hp'. lia.
  - pose proof (Li q _ _ _ _ E (K _ Hh) He) as E'. destruct D as [x x3 zs' ext' tr2 y2 L Hz' He' G|x x3 hs' ext' d' x4 data' tr2 y2 L Hh' He' Hp' Hl' Ex' G]; rewrite E' in L; injection L as L X3.
    + exfalso. destruct (hex_split _ _ _ _ (K _ Hh) (Z _ Hz') He He' L) as [-> _]. rewrite (V _ Hz') in Hpos. lia.
    + destruct (hex_split _ _ _ _ (K _ Hh) (K _ Hh') He He' L) as [<- _]. rewrite <- X3, Ex in Ex'. rewrite <- Hlen in Hl'.
      assert (A : d = d') by (apply (f_equal (firstn (length d))) in Ex'; rewrite firstn_app, Nat.sub_diag, firstn_all in Ex'; rewrite <- Hl', firstn_app, Nat.sub_diag, firstn_all in Ex'; cbn in Ex'; now rewrite !app_nil_r in Ex').
      subst d'. apply app_inv_head in Ex'. injection Ex' as <-. destruct (IH _ _ _ _ G) as (-> & -> & ->). auto.
Qed.

Lemma body_exact minor fs x b tr x' f : Body strict minor fs x b tr x' f -> forall q b2 tr2 x2 f2, Body q minor fs x b2 tr2 x2 f2 -> tr2 = tr.
Proof.
  intros B q b2 tr2 x2 f2 D. inversion B as [? ? ? ? T1 _ _ _ _ _ _ _ _ C| |]; subst; inversion D as [? ? ? ? T2 _ _ _ _ _ _ _ _ C2| |]; subst; try reflexivity; try congruence.
  exact (proj1 (proj2 (chunked_exact _ _ _ _ C _ _ _ _ C2))).
Qed.

(** ** The messages *)
Theorem request_exact x r x' c : Req strict x r x' c -> forall q r2 x2 c2, Req q x r2 x2 c2 -> r2 = r.
Proof.
  intros A q r2 x2 c2 B. destruct (req_unique _ _ _ _ _ _ _ _ _ A B) as [(M & T & V & _ & Bo & _) _].
  destruct A as [x m t maj mi fs x1 b tr x' fo c H _ _ _ _ R _]. destruct B as [x m2 t2 maj2 mi2 fs2 x3 b2 tr2 x2 fo2 c2 H2 _ _ _ _ R2 _]. cbn in *. injection V as <- <-. subst m2 t2 b2.
  destruct (head_exact _ _ _ _ H _ _ _ _ H2) as [-> ->]. f_equal. unfold ReqBody in R, R2. destruct (bytes_eqb m s_CONNECT).
  - destruct R as (_ & -> & _), R2 as (_ & -> & _). reflexivity.
  - exact (body_exact _ _ _ _ _ _ _ R _ _ _ _ _ R2).
Qed.

Lemma rhead_exact x v st rs fs x' : RHead rstrict x v st rs fs x' -> forall q v2 st2 rs2 fs2 x2, RHead q x v2 st2 rs2 fs2 x2 -> fs2 = fs /\ x2 = x'.
Proof.
  destruct 1 as [x c x1 v st rs fs x' E _ F]. intros q v2 st2 rs2 fs2 x2 D. destruct D as [x c' x3 v2 st2 rs2 fs2 x2 L _ G].
  pose proof (pline_mono strict (rp_base q) (profile_le_strict _) _ _ _ _ E) as E'. rewrite E' in L. injection L as _ <-. exact (fields_exact _ _ _ _ _ _ F _ _ _ _ G).
Qed.
Lemma rbody_exact eof m st mi fs x b tr x' c : RBody strict eof m st mi fs x b tr x' c -> forall q b2 tr2 x2 c2, RBody q eof m st mi fs x b2 tr2 x2 c2 -> tr2 = tr.
Proof.
  intros A q b2 tr2 x2 c2 B. inversion A as [y T|y T N|y T N TC EO|y T N FT FC EO|y b1 tr1 y' f1 T N O B1]; subst; inversion B as [z T'|z T' N'|z T' N' TC' EO'|z T' N' FT' FC' EO'|z b3 tr3 z' f3 T' N' O' B3]; subst;
    try reflexivity; try congruence; try exact (body_exact _ _ _ _ _ _ _ B1 _ _ _ _ _ B3).
  all: match goal with
    | X : TeClose _ _ _, Y : Body _ _ _ _ _ _ _ _ |- _ => destruct X as (NT & _ & _ & L & _); inversion Y; subst; congruence
    | X : _ <> [] \/ _ <> [] |- _ => destruct X; contradiction end.
Qed.
Theorem response_exact eof m x r x' c : Resp rstrict eof m x r x' c -> forall q r2 x2 c2, Resp q eof m x r2 x2 c2 -> r2 = r.
Proof.
  intros A q r2 x2 c2 B. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ A B) as [(V & S & Rs & _ & Bo & _) _].
  destruct A as [x maj mi st rs fs x1 b tr x' c0 c H _ R _]. destruct B as [x maj2 mi2 st2 rs2 fs2 x3 b2 tr2 x2 c1 c2 H2 _ R2 _]. cbn in *. injection V as <- <-. subst st2 rs2 b2.
  destruct (rhead_exact _ _ _ _ _ _ H _ _ _ _ _ _ H2) as [-> ->]. f_equal. exact (rbody_exact _ _ _ _ _ _ _ _ _ _ R _ _ _ _ _ R2).
Qed.
