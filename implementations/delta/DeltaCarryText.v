(** * IV1110 (file DeltaCarryText): the text of a message on the server
      connection against the client's request

    [DeltaCarryRow] says of what each message is made.  Here it is read as
    octets, by the grammar alone, so for any reader:

    - [text_whole]: if a front part of the text is a request of the strict
      grammar, it is all of the text, and the request has the client's
      method, target and content, and the values of each field name that both
      keep ([Carries]);
    - [text_part]: if every way to complete the text to a request has a
      content that begins with [k], then [k] is a front part of the client's
      content.  One case is apart: HAProxy refused the chunked body
      ([DeltaCarryRow.Bad_body]).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets HapReq HapReqLine HapHeaders HapFwd HapFull HFNegotiate Ambiguity HSSend.
From HapFV Require Import HapOct HapState HapBody HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapFeed HapFeedOut HapFeedSrc HapWire HapFwdObs.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaMixHap DeltaSeqCut DeltaClientChunk DeltaClientRow DeltaMeth DeltaMethRow DeltaCarry DeltaCarryRow.
From IVLife Require Import HapFeed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The values of a request have no blanks around them *)
Lemma fields_trimmed p pos cur b x fs y : Fields p pos cur b x fs y -> Forall (fun f : field => trim (snd f) = snd f) fs.
Proof.
  assert (Fl : forall cur o, flush p pos cur = Some o -> Forall (fun f : field => trim (snd f) = snd f) o).
  { intros [[n r]|] o H; unfold flush in H; [destruct (matchb _ _) in H; [|discriminate H]|]; injection H as <-; repeat constructor. cbn. apply trim_twice. }
  induction 1; eauto; apply Forall_app; eauto.
Qed.
Lemma head_trimmed p x rl fs y : Head p x rl fs y -> Forall (fun f : field => trim (snd f) = snd f) fs.
Proof. induction 1; [assumption|eapply fields_trimmed; eassumption]. Qed.
Lemma req_trimmed p x q y cl n : Req p x q y cl -> map trim (field_values n (req_fields q)) = field_values n (req_fields q).
Proof.
  intros R. inversion R as [x0 mq tq maj minor fsq x1q body trq x' forced close Hh _ _ _ _ _ _]; subst. cbn [req_fields].
  assert (F : Forall (fun f : field => trim (snd f) = snd f) fsq) by (eapply head_trimmed; exact Hh). clear R Hh.
  unfold field_values. rewrite map_map. induction F as [|f l E F IH]; [reflexivity|]. cbn [filter]. destruct (bytes_eqb _ n); [|exact IH]. cbn [map]. rewrite E, IH. reflexivity.
Qed.

(** ** What is written before the body does not look at the body *)
Lemma head_apart p pre : Forall head_blk pre -> forall s, exists res : option (bytes * wst), forall x, x <> [] ->
  wrest p true s (pre ++ [BEoh; BData x]) = match res with None => None | Some (o, s') => match make_data true s' x with Some (o', _) => Some (o ++ o') | None => None end end.
Proof.
  induction 1 as [|b l Hb F IH]; intros s.
  - destruct (w_ph s) eqn:Ph; try (exists None; intros x _; cbn [app wrest no_more andb]; rewrite Ph; reflexivity).
    destruct (make_eoh p false s) as [[o s']|] eqn:E; [|exists None; intros x _; cbn [app wrest no_more andb]; rewrite Ph, E; reflexivity].
    destruct (w_ph s') eqn:Ph'; try (exists None; intros x _; cbn [app wrest no_more andb]; rewrite Ph, E, Ph'; reflexivity).
    exists (Some (o, s')). intros x _. cbn [app wrest no_more andb]. rewrite Ph, E, Ph'. destruct (make_data true s' x) as [[o' s'']|]; [|reflexivity]. unfold HapEmit.pre. cbn [option_map]. rewrite app_nil_r. reflexivity.
  - cbn [app]. assert (Nm : forall x, no_more (l ++ [BEoh; BData x]) = false) by (intros x; destruct l; reflexivity).
    destruct (w_ph s) eqn:Ph; destruct b as [m u v f|n v| |y]; try destruct Hb; try (exists None; intros x _; cbn [wrest]; rewrite Ph; reflexivity).
    + destruct (make_reqline s v f) as [s'|] eqn:E; [|exists None; intros x _; cbn [wrest]; rewrite Ph, E; reflexivity]. destruct (IH s') as (res & H).
      exists (option_map (fun a => (fmt_reqline m u v f ++ fst a, snd a)) res). intros x Nx. cbn [wrest]. rewrite Ph, E, (H x Nx). destruct res as [[o s2]|]; [|reflexivity]. cbn [option_map fst snd]. destruct (make_data true s2 x) as [[o' s3]|]; [|reflexivity]. unfold HapEmit.pre. cbn [option_map]. rewrite app_assoc. reflexivity.
    + destruct (make_hdr s n v) as [v' s'|s'|] eqn:E; [| |exists None; intros x _; cbn [wrest]; rewrite Ph, E; reflexivity]; destruct (IH s') as (res & H).
      * exists (option_map (fun a => (fmt_hdr n v' ++ fst a, snd a)) res). intros x Nx. cbn [wrest]. rewrite Ph, E, (H x Nx). destruct res as [[o s2]|]; [|reflexivity]. cbn [option_map fst snd]. destruct (make_data true s2 x) as [[o' s3]|]; [|reflexivity]. unfold HapEmit.pre. cbn [option_map]. rewrite app_assoc. reflexivity.
      * exists res. intros x Nx. cbn [wrest]. rewrite Ph, E. exact (H x Nx).
Qed.
Lemma fill_two (d : bytes) N : 0 < N -> d ++ repeat x00 N <> d ++ repeat x01 N /\ d ++ repeat x00 N <> [] /\ d ++ repeat x01 N <> [].
Proof. destruct N as [|N]; [lia|]. intros _. split; [|split; destruct d; discriminate]. intros E. apply app_inv_head in E. discriminate E. Qed.
(** Two ways to say what is written before the body say the same. *)
Theorem head_once p pre d N H N' H' : Forall head_blk pre -> 0 < N -> 0 < N' ->
  (forall z, length z = N -> W p (shape pre (d ++ z) true) = Some (H ++ d ++ z)) -> (forall z, length z = N' -> W p (shape pre (d ++ z) true) = Some (H' ++ d ++ z)) -> H = H'.
Proof.
  intros F L L' A A'. destruct (head_apart p pre F w0) as (res & E).
  assert (Sh : forall x, x <> [] -> W p (shape pre x true) = match res with None => None | Some (o, s') => match make_data true s' x with Some (o', _) => Some (o ++ o') | None => None end end).
  { intros x Nx. rewrite <- (E x Nx). unfold W, shape, dat. destruct x; [congruence|]. reflexivity. }
  assert (Go : forall M G, 0 < M -> (forall z, length z = M -> W p (shape pre (d ++ z) true) = Some (G ++ d ++ z)) -> exists s', res = Some (G, s')).
  { intros M G LM AM. destruct (fill_two d M LM) as (N1 & N2 & N3). pose proof (AM _ (repeat_length x00 M)) as Z0. pose proof (AM _ (repeat_length x01 M)) as Z1. rewrite (Sh _ N2) in Z0. rewrite (Sh _ N3) in Z1.
    destruct res as [[o s']|]; [|discriminate Z0]. exists s'. unfold make_data in Z0, Z1. destruct (w_less s').
    - exfalso. rewrite app_nil_r in Z0, Z1. rewrite Z0 in Z1. injection Z1 as Z1. apply app_inv_head in Z1. exact (N1 Z1).
    - destruct (_ <=? _)%N in Z0; [|discriminate Z0]. injection Z0 as Z0. apply app_inv_tail in Z0. rewrite Z0. reflexivity. }
  destruct (Go _ _ L A) as (s1 & E1). destruct (Go _ _ L' A') as (s2 & E2). congruence.
Qed.

(** ** One text, one request *)
Lemma same_text u a a' c c' : ReqOctets strict u a c -> ReqOctets strict u a' c' ->
  req_method a = req_method a' /\ req_target a = req_target a' /\ req_body a = req_body a' /\ req_fields a = req_fields a'.
Proof.
  intros (_ & R1) (_ & R2). specialize (R1 []). specialize (R2 []). destruct (req_unique _ _ _ _ _ _ _ _ _ R1 R2) as ((M & T & _ & _ & Bo & _) & _). do 3 (split; [assumption|]).
  inversion R1; inversion R2; subst; cbn [req_fields]. symmetry. eapply HFExact.head_exact; eassumption.
Qed.
Lemma no_more_text u v a a' c c' : ReqOctets strict u a c -> ReqOctets strict (u ++ v) a' c' -> v = []. Proof. exact (req_not_early _ _ _ _ _ _ _ _). Qed.

Lemma text_some u a c : ReqOctets strict u a c -> u <> [].
Proof.
  intros (_ & O) ->. specialize (O []). inversion O; subst. match goal with X : Head _ _ _ _ _ |- _ => inversion X; subst end; match goal with X : pline _ _ _ = _ |- _ => discriminate X end.
Qed.

(** ** What reaches the reader *)
(** The names whose values nobody on the way touches. *)
Definition Copied (n : bytes) : Prop := Kept_n n /\ n <> s_transfer_encoding /\ n <> s_te.
Record Carries (q a : request) : Prop := mkCarries {
  ca_method : req_method a = req_method q; ca_target : req_target a = req_target q; ca_body : req_body a = req_body q;
  ca_fields : forall n, Copied n -> field_values n (req_fields a) = field_values n (req_fields q) }.
Lemma kept_not n : Kept_n n -> n <> s_connection /\ n <> HapHeaders.s_upgrade /\ n <> s_content_length.
Proof.
  intros [K| ->]; [|split; [discriminate|split; discriminate]]. unfold keep_hap in K. rewrite !andb_true_iff, !negb_true_iff in K. destruct K as ((((_ & K1) & K2) & K3) & _).
  split; [|split]; intros ->; [rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in K2|rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in K3|rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in K1]; discriminate.
Qed.
Lemma chunk_values p r n : Copied n -> field_values n (chunk_lines p r) = field_values n (hr_hdrs r).
Proof.
  intros (Kn & N1 & N3). destruct (kept_not n Kn) as (N2 & N4 & N5). unfold chunk_lines. rewrite !fv_app, (outs_keeps n _ N1 N2 N3 N5 (low_out r)), (d_keeps r n N2 N4).
  assert (O : field_values n (own_conn p (d_hdrs_out r)) = []) by (unfold own_conn; destruct (_ && _); [|reflexivity]; unfold field_values; cbn [filter fst]; change (lower s_connection) with s_connection; rewrite (eqb_no _ _ (not_eq_sym N2)); reflexivity).
  rewrite O. destruct (snd _); [apply app_nil_r|]. unfold field_values at 2. cbn [filter te_line fst]. change (lower s_transfer_encoding) with s_transfer_encoding. rewrite (eqb_no _ _ (not_eq_sym N1)). apply app_nil_r.
Qed.

(** ** A chunked text can always be completed *)
Definition left_of (s : xst) : nat := match s with XOct k => k | _ => 0 end.
Lemma crun_pos s o d t s' : crun s o d t s' -> (forall k, s = XOct k -> 0 < k) -> forall k, s' = XOct k -> 0 < k.
Proof.
  induction 1 as [s|s o d t s1 o1 d1 t1 s2 S R IH]; intros H; [exact H|]. apply IH. clear IH R. destruct S; intros j; try discriminate.
  - intros E. injection E as <-. assumption.
  - destruct (Nat.eqb_spec (length x) k); [discriminate|]. intros E. injection E as <-. lia.
Qed.
Lemma crun_fill s c : (forall k, s = XOct k -> 0 < k) -> s <> XDone -> exists o, crun s o (repeat c (left_of s)) [] XDone.
Proof.
  intros P N. assert (T : crun XTlr crlf [] [] XDone) by (pose proof (CRS _ _ _ _ _ _ _ _ _ C_over (CR0 _)) as X; rewrite !app_nil_r in X; exact X).
  assert (Z : exists o, crun XSize o [] [] XDone) by (eexists; exact (CRS _ _ _ _ _ _ _ _ _ C_zero T)). destruct Z as (o0 & Z).
  assert (Y : exists o, crun XCr o [] [] XDone) by (eexists; exact (CRS _ _ _ _ _ _ _ _ _ C_cr Z)). destruct Y as (o1 & Y).
  destruct s as [|k| | |]; cbn [left_of repeat]; [eauto| |eauto|eauto|congruence].
  specialize (P k eq_refl). assert (S : cstep (XOct k) (repeat c k) (repeat c k) [] XCr).
  { pose proof (C_oct (repeat c k) k) as S. rewrite repeat_length, Nat.eqb_refl in S. apply S; [destruct k; [lia|discriminate]|lia]. }
  pose proof (CRS _ _ _ _ _ _ _ _ _ S Y) as X. rewrite !app_nil_r in X. eauto.
Qed.
Lemma front_fill {A : Type} (d k : list A) (a b : A) n : a <> b -> (exists r, d ++ repeat a n = k ++ r) -> (exists r, d ++ repeat b n = k ++ r) -> exists r, d = k ++ r.
Proof.
  intros N (r & E) (r' & E'). destruct n as [|n]; [cbn in E; rewrite app_nil_r in E; eauto|]. cbn [repeat] in E, E'. exact (front_two _ _ _ _ _ _ _ _ E E' N).
Qed.

Section TEXT.
Variables (q : request) (Bad : Prop).
Hypothesis Tq : forall n, map trim (field_values n (req_fields q)) = field_values n (req_fields q).
Definition Told (v : bytes) : Prop := Tale (fun _ h => View q h) (fun _ r d t s => Cview Bad q r d t s) 0 v.
(** By length: the message in one piece, and [v] as a front part of it. *)
Lemma by_len p pre d N H v : View q (shape pre d (N =? 0)) -> HapFeed.Headed pre -> Msg p pre d N H -> (forall z, length z = N -> exists r, H ++ d ++ z = v ++ r) ->
  exists T M b, (N = 0 -> M = 0) /\ req_body q = d ++ b /\ (M = 0 -> b = []) /\ (exists r, T ++ d = v ++ r) /\
    forall z, length z = M -> exists a c, ReqOctets strict (T ++ d ++ z) a c /\ req_method a = req_method q /\ req_target a = req_target q /\ req_body a = d ++ z /\ (M = 0 -> Carries q a).
Proof.
  intros (r & M & b & (Lm & Lu) & Eb & Es & Vw & Wh) Hp Mg Pr. destruct (shape_same _ _ _ _ _ _ Hp (front_headed r) Es) as (-> & -> & Ez).
  assert (Z : N = 0 <-> M = 0) by (destruct (Nat.eqb_spec N 0), (Nat.eqb_spec M 0); try discriminate Ez; tauto).
  assert (Tx : forall z, length z = M -> W p (shape (front_of r) (hr_data r ++ z) true) = Some (HapFeedOut.head_text p r ++ hr_data r ++ z)).
  { intros z L. destruct (Vw z L) as (G & _ & Dh). exact (HapFeedOut.text_is p _ _ G Dh). }
  assert (Eh : H = HapFeedOut.head_text p r).
  { destruct (Nat.eq_dec N 0) as [N0|N0].
    - pose proof (proj1 Z N0) as M0. pose proof (proj1 (Mg [] (eq_sym N0))) as A1. pose proof (Tx [] (eq_sym M0)) as A2. rewrite A1 in A2. injection A2 as A2. apply app_inv_tail in A2. exact A2.
    - refine (head_once p (front_of r) (hr_data r) N H M (HapFeedOut.head_text p r) (proj1 Hp) ltac:(lia) ltac:(lia) _ Tx). intros z L. exact (proj1 (Mg z L)). }
  exists (HapFeedOut.head_text p r), M, b. split; [tauto|]. split; [exact Eb|]. split; [intros M0; exact (proj1 (Wh M0))|]. split.
  - rewrite <- Eh. destruct N as [|N]; [destruct (Pr [] eq_refl) as (x & E); rewrite app_nil_r in E; eauto|].
    refine (front_fill (H ++ hr_data r) v x00 x01 (S N) ltac:(discriminate) _ _); rewrite <- app_assoc; apply Pr, repeat_length.
  - intros z L. destruct (Vw z L) as (G & Sn & Dh). destruct (w_request p _ _ G Sn Dh) as (_ & o & HW & _ & Rd). pose proof (HapFeedOut.text_is p _ _ G Dh) as Ti. rewrite Ti in HW. injection HW as <-.
    exists (fwd_request p (with_more r z)). eexists. split; [exact (octets_all _ _ _ Rd)|]. split; [exact Lm|]. split; [exact Lu|]. split; [reflexivity|].
    intros M0. assert (z = []) as -> by (destruct z; [reflexivity|cbn in L; lia]). destruct (Wh M0) as (-> & Fl). split; [exact Lm|exact Lu|rewrite Eb; reflexivity|].
    intros n (Kn & N1 & N3). destruct (kept_not n Kn) as (N2 & N4 & _). change (req_fields (fwd_request p (with_more r []))) with (map trimf (fwd_fields p r)). rewrite fv_trimf, (fwd_values p r n N1 N2 N3 N4), (Fl n Kn). exact (Tq n).
Qed.
Theorem text_whole v u z a c : Told v -> ReqOctets strict u a c -> v = u ++ z -> z = [] /\ Carries q a.
Proof.
  intros T O E. pose proof (text_some _ _ _ O) as Nu.
  destruct T as [->|p pre d N H Vw Hp Mg Pr|p r w o d t s (Ck & Cr & Et & Nz) ((Lm & Lu) & Bo & Wh)].
  - symmetry in E. apply app_eq_nil in E as (E & _). destruct (Nu E).
  - destruct (by_len _ _ _ _ _ _ Vw Hp Mg Pr) as (T & M & b & _ & _ & _ & (r & Ev) & Go). destruct (Go (repeat x00 M) (repeat_length _ _)) as (a' & c' & O' & _ & _ & _ & Cr).
    rewrite app_assoc, Ev, E, <- !app_assoc in O'. pose proof (no_more_text _ _ _ _ _ _ O O') as X. apply app_eq_nil in X as (-> & X). apply app_eq_nil in X as (-> & X).
    assert (M = 0) as -> by (destruct M; [reflexivity|discriminate X]). rewrite !app_nil_r in O'. split; [reflexivity|]. destruct (Cr eq_refl) as [C1 C2 C3 C4]. destruct (same_text _ _ _ _ _ O O') as (E1 & E2 & E3 & E4). split; [congruence..|]. intros n Kn. rewrite E4. exact (C4 n Kn).
  - destruct Ck as (G1 & Sn & Nc). destruct (chunk_message p r G1 Sn Nc o d t s Cr) as (M1 & M2).
    assert (s = XDone) as -> by (destruct s; try reflexivity; exfalso; refine (M2 ltac:(discriminate) _ u (z ++ w) _ _ _ O); rewrite <- Et, E, app_assoc; reflexivity).
    assert (w = []) as -> by (destruct w; [reflexivity|destruct (Nz ltac:(discriminate)); discriminate]). rewrite app_nil_r in Et. pose proof (M1 eq_refl) as O'. rewrite <- Et, E in O'. pose proof (no_more_text _ _ _ _ _ _ O O') as ->. split; [reflexivity|].
    rewrite app_nil_r in O'. destruct (same_text _ _ _ _ _ O O') as (E1 & E2 & E3 & E4). destruct (Wh eq_refl) as (W1 & _ & W3). split; [exact (eq_trans E1 Lm)|exact (eq_trans E2 Lu)|exact (eq_trans E3 (eq_sym W1))|].
    intros n Kn. rewrite E4. cbn [req_fields]. rewrite fv_trimf, (chunk_values p r n Kn), (W3 n (proj1 Kn)). exact (Tq n).
Qed.
Theorem text_part v k : Told v -> v <> [] -> (forall y a c, ReqOctets strict (v ++ y) a c -> exists r, req_body a = k ++ r) -> Bad \/ exists r, req_body q = k ++ r.
Proof.
  intros T Nv A. destruct T as [E|p pre d N H Vw Hp Mg Pr|p r w o d t s (Ck & Cr & Et & Nz) ((Lm & Lu) & Bo & Wh)]; [destruct (Nv E)| |].
  - right. destruct (by_len _ _ _ _ _ _ Vw Hp Mg Pr) as (T & M & b & _ & Eb & _ & (r & Ev) & Go).
    assert (X : forall x, exists r0, d ++ repeat x M = k ++ r0).
    { intros x. destruct (Go (repeat x M) (repeat_length _ _)) as (a & c & O & _ & _ & Ba & _). rewrite app_assoc, Ev, <- app_assoc in O. rewrite <- Ba. exact (A _ _ _ O). }
    destruct (front_fill d k x00 x01 M ltac:(discriminate) (X _) (X _)) as (r0 & ->). rewrite Eb, <- app_assoc. eauto.
  - destruct Ck as (G1 & Sn & Nc). assert (X : exists r0, d = k ++ r0).
    { assert (D : s = XDone \/ s <> XDone) by (destruct s; auto; right; discriminate). destruct D as [->|Ns].
      - pose proof (proj1 (chunk_message p r G1 Sn Nc o d t _ Cr) eq_refl) as O. rewrite <- Et in O. exact (A _ _ _ O).
      - assert (Y : forall x, exists r0, d ++ repeat x (left_of s) = k ++ r0).
        { intros x. destruct (crun_fill s x (crun_pos _ _ _ _ _ Cr ltac:(discriminate)) Ns) as (o1 & R1). pose proof (crun_app _ _ _ _ _ Cr _ _ _ _ R1) as R2. pose proof (proj1 (chunk_message p r G1 Sn Nc _ _ _ _ R2) eq_refl) as O.
          rewrite app_assoc, <- Et, <- app_assoc in O. exact (A _ _ _ O). }
        exact (front_fill d k x00 x01 _ ltac:(discriminate) (Y _) (Y _)). }
    destruct X as (r0 & ->). destruct Bo as [Bo|(b & Eb)]; [left; exact Bo|right]. rewrite Eb, <- app_assoc. eauto.
Qed.
End TEXT.
