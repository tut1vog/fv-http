(** * IV1273 (file OverText): the responses that an nginx wrote on a
      connection, sorted into exchanges

    The states of the function model have a list of requests and a list of
    responses, each with the number of its request.  [OneConn] wants one list
    of exchanges with texts of RFC 9112.

    - [final_spells], [hundred_spells]: the text of a response of nginx, and
      that of its 100, is one of RFC 9112, with the end where nginx has it;
    - [answered_exch] (IV1273): if each request has a last response, each
      response is whole and the numbers are those that nginx counts, the list
      of exchanges is there;
    - [Keeps]: where another exchange follows, the request persists and the
      last response has a reading that keeps the connection.  Else the texts
      behind it would not be on a connection of RFC 9112.  It is a premise;
      [final_goes]: a response with which nginx says keep-alive has it.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Cache.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Mono Response RRole H1Ser RSer HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TRHop.
From DMCommon Require Import MsgText Facts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMJoint Require RespHead.
From DMJoint Require Import RespAgree.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import ClientTexts GoodText OneConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Module RH := DMJoint.RespHead.
Module D := DMNginx.NgxSide.

(** ** One response of nginx, as [Group] has it *)
Lemma message_spells m code why fs b : 100 <= code < 600 -> reason_good why = true -> forallb field_ok fs = true -> field_values s_transfer_encoding fs = [] -> tunnel m code = false ->
  (if no_body m code then b = [] else field_values s_content_length fs <> [] /\ cl_ok fs b = true) ->
  RspOctets rstrict m (msg_text code why fs b) (mkResponse (1, 1) code why fs b []) (if persistent 1 fs then CKeep else CClose).
Proof.
  intros Hc Hw Hf Hte Tn Hb eof. split; [discriminate|]. intros y. rewrite text_head, <- app_assoc. assert (HH : RHead rstrict (head_text code why fs ++ b ++ y) (1, 1) code why fs (b ++ y)) by (eapply head_strict; eassumption). destruct (no_body m code) eqn:Nb.
  - rewrite Hb in *. eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; assumption|]. cbn. destruct (persistent 1 fs); [right; auto|left; reflexivity].
  - destruct Hb as (Ne & Cl). eapply Rs_intro; [exact HH|reflexivity| |].
    + apply RB_framed; auto. exact (cl_body fs b y Hte Cl).
    + cbn. destruct (persistent 1 fs); [right; auto|left; reflexivity].
Qed.
Lemma final_spells m r : O.resp_ok r -> tunnel m (O.r_code r) = false -> exists w k, RspOctets rstrict m (O.resp_text m r) w k /\ rsp_status w = O.r_code r /\ rsp_trailers w = [] /\ k <> CTunnel.
Proof.
  intros Ok Tn. pose proof (O.ro_code _ Ok) as Bc. exists (mkResponse (1, 1) (O.r_code r) (O.r_why r) (O.resp_fields r) (O.resp_body m r) []), (if persistent 1 (O.resp_fields r) then CKeep else CClose).
  split; [|split; [reflexivity|split; [reflexivity|destruct (persistent 1 (O.resp_fields r)); discriminate]]].
  unfold O.resp_text. apply message_spells; [lia|exact (O.ro_why _ Ok)| |exact (none_of_te r Ok)|exact Tn|].
  - pose proof (RH.fields_good r Ok) as G. rewrite Forall_forall in G. apply forallb_forall. exact G.
  - rewrite (bodyless m r Ok). unfold O.resp_body. destruct (bytes_eqb m s_HEAD || O.no_body (O.r_code r)) eqn:Q; [reflexivity|]. apply orb_false_iff in Q as (_ & Q).
    unfold cl_ok. rewrite (length_said r Ok). unfold O.len_field. rewrite Q. cbn [map snd]. split; [discriminate|]. destruct (dec_ok (len (O.r_body r))) as (D1 & D2). rewrite D2, Nat.eqb_refl, andb_true_r. apply matchb_spec. exact D1.
Qed.
Lemma hundred_spells m : exists w, RspOctets rstrict m NgxSide.s100 w CKeep /\ rsp_status w = 100 /\ rsp_fields w = [] /\ rsp_trailers w = [].
Proof.
  assert (E : NgxSide.s100 = msg_text 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] [] []) by (vm_compute; reflexivity). rewrite E. exists (mkResponse (1, 1) 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] [] [] []). split; [|repeat split; reflexivity].
  assert (Nb : no_body m 100 = true) by (unfold no_body; rewrite orb_comm; destruct (bytes_eqb m s_HEAD); reflexivity).
  apply message_spells; [lia|reflexivity|reflexivity|reflexivity|unfold tunnel; cbn; rewrite !andb_false_r; reflexivity|rewrite Nb; reflexivity].
Qed.

(** ** The responses, by the exchange that each is in *)
Definition Like (x : nat * item) (e : D.out_ev) : Prop := fst x = D.e_no e /\ snd (snd x) = D.e_text e /\ (200 <=? rsp_status (fst (snd x))) = D.e_final e.
(** What is needed of a text: it is one of a response to the request, and if
    more exchanges follow, a last response that may keep the connection. *)
Definition Fit_text (N : nat) (m : bytes) (e : D.out_ev) : Prop :=
  if D.e_final e then exists w k, RspOctets rstrict m (D.e_text e) w k /\ 200 <= rsp_status w /\ rsp_trailers w = [] /\ k <> CTunnel /\ (S (D.e_no e) < N -> k = CKeep)
  else exists w, RspOctets rstrict m (D.e_text e) w CKeep /\ rsp_status w = 100 /\ rsp_fields w = [] /\ rsp_trailers w = [].
Lemma cut_rows N : forall E (ms : list bytes) j, len ms = nfin E -> (forall i e, nth_error E i = Some e -> D.e_no e = j + nfin (firstn i E)) -> (forall e, In e E -> D.e_no e < j + len ms) ->
  (forall e m, In e E -> nth_error ms (D.e_no e - j) = Some m -> Fit_text N m e) ->
  exists ll, Forall2 Like (tags j ll) E /\ len ll = len ms /\ forall i m l, nth_error ms i = Some m -> nth_error ll i = Some l -> exists k, Group m l k /\ (S (j + i) < N -> k = CKeep).
Proof.
  induction E as [|e E IH]; intros ms j Ln Ro Lt Fi.
  - destruct ms; [|discriminate Ln]. exists []. split; [constructor|]. split; [reflexivity|]. intros [|i] m l H; discriminate H.
  - pose proof (Ro 0 e eq_refl) as E0. unfold nfin in E0. cbn in E0. rewrite Nat.add_0_r in E0. pose proof (Lt e (or_introl eq_refl)) as L0. destruct ms as [|m ms]; [cbn in L0; lia|].
    pose proof (Fi e m (or_introl eq_refl) ltac:(rewrite E0, Nat.sub_diag; reflexivity)) as F0. unfold Fit_text in F0. unfold nfin in Ln, Ro. cbn [filter] in Ln. destruct (D.e_final e) eqn:Fe.
    + destruct F0 as (w & k & R & St & Tr & Nk & Kp). destruct (IH ms (S j)) as (ll & A & B & C).
      * cbn in Ln. unfold nfin. lia.
      * intros i x X. rewrite (Ro (S i) x X). cbn [firstn filter]. rewrite Fe. cbn. unfold nfin. lia.
      * intros x X. pose proof (Lt x (or_intror X)) as Q. cbn in Q. lia.
      * intros x m0 X Nm. apply (Fi x m0 (or_intror X)). apply In_nth_error in X as (i & X). pose proof (Ro (S i) x X) as Q. cbn [firstn filter] in Q. rewrite Fe in Q. cbn in Q.
        replace (D.e_no x - j) with (S (D.e_no x - S j)) by lia. exact Nm.
      * exists ([(w, D.e_text e)] :: ll). split; [|split; [cbn; lia|]].
        -- cbn [tags map app]. constructor; [|exact A]. unfold Like. cbn [fst snd]. rewrite Fe. split; [lia|]. split; [reflexivity|]. apply Nat.leb_le. exact St.
        -- intros [|i] m0 l0 X Y; cbn in X, Y.
           ++ injection X as <-. injection Y as <-. exists k. split; [apply Gr_last; auto; unfold interim; replace (rsp_status w <? 200) with false by (symmetry; apply Nat.ltb_ge; exact St); apply andb_false_iff; left; apply andb_false_iff; right; reflexivity|]. intros Q. apply Kp. lia.
           ++ destruct (C _ _ _ X Y) as (k0 & G & K). exists k0. split; [exact G|]. intros Q. apply K. lia.
    + destruct F0 as (w & R & St & Fs & Tr). destruct (IH (m :: ms) j) as (ll & A & B & C).
      * exact Ln.
      * intros i x X. rewrite (Ro (S i) x X). cbn [firstn filter]. rewrite Fe. reflexivity.
      * intros x X. exact (Lt x (or_intror X)).
      * intros x m0 X. exact (Fi x m0 (or_intror X)).
      * destruct ll as [|l ll]; [discriminate B|]. exists (((w, D.e_text e) :: l) :: ll). split; [|split; [exact B|]].
        -- cbn [tags map app] in *. constructor; [|exact A]. unfold Like. cbn [fst snd]. rewrite Fe, St. split; [lia|]. split; reflexivity.
        -- intros [|i] m0 l0 X Y; [|exact (C (S i) _ _ X Y)]. cbn in X, Y. injection X as <-. injection Y as <-. destruct (C 0 m l eq_refl eq_refl) as (k & G & K). exists k. split; [|exact K].
           apply Gr_mid; [exact R|rewrite St; reflexivity|rewrite Fs; reflexivity|exact Tr|exact G].
Qed.

(** ** The exchanges *)
Fixpoint exch (qu : list (request * bytes)) (ll : list (list item)) : list xch := match qu, ll with
  | (q, u) :: qu, l :: ll => Xch q u l (match qu with [] => true | _ => false end) :: exch qu ll | _, _ => [] end.
Lemma exch_maps : forall qu ll, len ll = len qu -> map x_qu (exch qu ll) = qu /\ map x_l (exch qu ll) = ll.
Proof. induction qu as [|[q u] qu IH]; intros [|l ll] L; try discriminate L; [split; reflexivity|]. injection L as L. destruct (IH _ L) as (A & B). cbn [exch map x_l]. unfold x_qu at 1. cbn [x_req x_u]. rewrite A, B. split; reflexivity. Qed.
Lemma exch_at : forall qu ll i x, len ll = len qu -> nth_error (exch qu ll) i = Some x -> nth_error qu i = Some (x_req x, x_u x) /\ nth_error ll i = Some (x_l x) /\ (x_e x = false <-> S i < len qu).
Proof.
  induction qu as [|[q u] qu IH]; intros [|l ll] i x L E; try discriminate L; [destruct i; discriminate E|]. injection L as L. destruct i as [|i]; cbn in E.
  - injection E as <-. cbn. split; [reflexivity|]. split; [reflexivity|]. destruct qu; cbn; split; intros; try discriminate; try reflexivity; lia.
  - destruct (IH _ _ _ L E) as (A & B & C). split; [exact A|]. split; [exact B|]. cbn. rewrite C. lia.
Qed.
Lemma talk_of px xs : (forall i x, nth_error xs i = Some x -> Spoke px (x_req x) (x_u x) (x_l x) (x_e x) /\ (S i < len xs -> x_e x = false)) -> Talk px xs.
Proof.
  induction xs as [|x xs IH] using rev_ind; intros H; [constructor|]. constructor.
  - apply IH. intros i y E. destruct (H i y) as (A & B); [rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]|]. split; [exact A|]. intros L. apply B. rewrite length_app. lia.
  - apply Forall_forall. intros y I. apply In_nth_error in I as (i & E). assert (L : i < len xs) by (apply nth_error_Some; congruence). destruct (H i y) as (_ & B); [rewrite nth_error_app1; [exact E|exact L]|]. apply B. rewrite length_app. cbn. lia.
  - destruct (H (len xs) x) as (A & _); [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact A].
Qed.
(** Where the [n]-th response is. *)
Lemma insts_nth i l : forall o a n x, nth_error l n = Some x -> exists g, nth_error (insts i o a (map fst l) (map snd l)) n = Some g /\ ri_rsp g = fst x /\ ri_text g = snd x /\ ri_group g = i /\ ri_at g = a + len (concat (map snd (firstn n l))).
Proof.
  induction l as [|[r u] l IH]; intros o a [|n] x E; try discriminate E; cbn in E.
  - injection E as <-. eexists. split; [reflexivity|]. cbn. repeat split. lia.
  - destruct (IH (S o) (a + len u) n x E) as (g & A & B & C & D0 & F). exists g. split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D0|]. rewrite F. cbn. rewrite length_app. lia.
Qed.
Lemma gins_nth ll : forall i a n x, nth_error (tags i ll) n = Some x -> exists g, nth_error (gins i a ll) n = Some g /\ ri_rsp g = fst (snd x) /\ ri_text g = snd (snd x) /\ ri_group g = fst x /\ ri_at g = a + len (concat (map (fun y => snd (snd y)) (firstn n (tags i ll)))).
Proof.
  induction ll as [|l ll IH]; intros i a n x E; [destruct n; discriminate E|]. cbn [tags gins] in *.
  assert (Lg : len (gnews i a l) = len l) by apply gnews_len. assert (Lt : len (map (pair i) l) = len l) by apply length_map.
  assert (T : forall m, map (fun y : nat * item => snd (snd y)) (map (pair i) m) = map snd m) by (intros m; rewrite map_map; reflexivity).
  destruct (Nat.lt_ge_cases n (len l)) as [B|B].
  - rewrite nth_error_app1 in E |- * by lia. rewrite nth_error_map in E. destruct (nth_error l n) as [y|] eqn:Y; [|discriminate E]. injection E as <-. destruct (insts_nth i l 0 a n y Y) as (g & A & G1 & G2 & G3 & G4). exists g. split; [exact A|]. repeat (split; [assumption|]). rewrite G4, firstn_app, Lt. replace (n - len l) with 0 by lia. cbn [firstn]. now rewrite app_nil_r, firstn_map, T.
  - rewrite nth_error_app2 in E |- * by lia. rewrite Lt in E. rewrite Lg. destruct (IH _ (a + len (gtext l)) _ _ E) as (g & A & G1 & G2 & G3 & G4). exists g. split; [exact A|]. repeat (split; [assumption|]). rewrite G4, firstn_app, Lt, (firstn_all2 (map (pair i) l)) by lia. rewrite map_app, concat_app, length_app, T. unfold gtext. rewrite Nat.add_assoc. reflexivity.
Qed.
Lemma tags_len ll i a : len (gins i a ll) = len (tags i ll).
Proof. rewrite <- (length_map (fun g => (ri_group g, ri_rsp g))), gins_tags. revert i. clear a. induction ll as [|l ll IH]; intros i; cbn; [reflexivity|]. rewrite !length_app, IH, !length_map. reflexivity. Qed.
Lemma like_texts : forall T E, Forall2 Like T E -> concat (map (fun y => snd (snd y)) T) = texts E.
Proof. intros T E H. unfold NgxFacts.texts. f_equal. induction H as [|x e T E (_ & Q & _) _ IH]; [reflexivity|]. cbn [map]. f_equal; [exact Q|exact IH]. Qed.
Lemma forall2_nth {A B} (P : A -> B -> Prop) l m : Forall2 P l m -> forall i y, nth_error m i = Some y -> exists x, nth_error l i = Some x /\ P x y.
Proof. induction 1 as [|x y l m H _ IH]; intros [|i] z E; try discriminate E; [injection E as <-; exists x; auto|exact (IH _ _ E)]. Qed.
Lemma forall2_first {A B} (P : A -> B -> Prop) l m : Forall2 P l m -> forall n, Forall2 P (firstn n l) (firstn n m).
Proof. induction 1; intros [|n]; cbn; constructor; auto. Qed.

(** The requests that were made on a connection, and the responses that a
    server gave there, all whole: they are exchanges. *)
Record Answered_all (px : bool) (qu : list (request * bytes)) (E : list D.out_ev) : Prop := {
  aa_text : forall j q u, nth_error qu j = Some (q, u) -> exists cl, ReqOctets strict u q cl /\ (S j < len qu -> cl = false /\ ReqPersists px q);
  aa_no : forall i e, nth_error E i = Some e -> D.e_no e = nfin (firstn i E);
  aa_all : nfin E = len qu;
  aa_fit : forall e, In e E -> exists q u, nth_error qu (D.e_no e) = Some (q, u) /\ Fit_text (len qu) (req_method q) e }.
(** IV1273 *)
Theorem answered_exch px qu E : Answered_all px qu E -> exists xs, Talk px xs /\ map x_qu xs = qu /\ len (says_ xs) = len E /\
  forall i e, nth_error E i = Some e -> exists g, nth_error (says_ xs) i = Some g /\ ri_group g = D.e_no e /\ ri_at g = upto E i /\ stop g = upto E (S i) /\ fin_of g = D.e_final e.
Proof.
  intros [Tx No Al Fi]. destruct (cut_rows (len qu) E (map (fun x => req_method (fst x)) qu) 0) as (ll & A & B & C).
  - now rewrite length_map.
  - exact No.
  - intros e I. destruct (Fi e I) as (q & u & N & _). rewrite length_map. apply nth_error_Some. cbn. congruence.
  - intros e m I. rewrite Nat.sub_0_r, nth_error_map. destruct (Fi e I) as (q & u & N & F). rewrite N. intros [= <-]. exact F.
  - rewrite length_map in B. destruct (exch_maps _ _ B) as (M1 & M2). exists (exch qu ll). split; [|split; [exact M1|]].
    + apply talk_of. assert (Lx : len (exch qu ll) = len qu) by (rewrite <- (length_map x_qu), M1; reflexivity). intros i x X. destruct (exch_at _ _ _ _ B X) as (X1 & X2 & X3). rewrite Lx. split; [|apply X3].
      destruct (Tx _ _ _ X1) as (cl & U & Kp). destruct (C i (req_method (x_req x)) (x_l x)) as (k & G & K); [rewrite nth_error_map, X1; reflexivity|exact X2|]. exists cl, k. split; [exact U|]. split; [exact G|]. intros Q. apply X3 in Q. destruct (Kp Q). split; [assumption|]. split; [assumption|]. apply K. exact Q.
    + unfold says_. rewrite M2. split; [rewrite tags_len; exact (Forall2_length A)|]. intros i e Ee. destruct (forall2_nth _ _ _ A _ _ Ee) as (x & X & L1 & L2 & L3). destruct (gins_nth ll 0 0 i x X) as (g & G & G1 & G2 & G3 & G4). exists g. split; [exact G|]. split; [congruence|].
      assert (At : ri_at g = upto E i) by (rewrite G4; cbn; unfold upto; now rewrite (like_texts _ _ (forall2_first _ _ _ A i))). split; [exact At|]. split; [unfold stop; rewrite At, (upto_next _ _ _ Ee), G2, L2; reflexivity|]. unfold fin_of. now rewrite G1, L3.
Qed.

(** The number of last responses is that of the requests, if each request has
    one. *)
Lemma nfin_reach : forall E n, n < nfin E -> exists i e, nth_error E i = Some e /\ D.e_final e = true /\ nfin (firstn i E) = n.
Proof.
  induction E as [|e E IH]; intros n L; [cbn in L; lia|]. unfold nfin in L. cbn in L. destruct (D.e_final e) eqn:Fe.
  - destruct n as [|n]; [exists 0, e; auto|]. cbn in L. destruct (IH n) as (i & x & A & B & C); [unfold nfin; lia|]. exists (S i), x. split; [exact A|]. split; [exact B|]. unfold nfin in *. cbn. rewrite Fe. cbn. now rewrite C.
  - destruct (IH n L) as (i & x & A & B & C). exists (S i), x. split; [exact A|]. split; [exact B|]. unfold nfin in *. cbn. rewrite Fe. exact C.
Qed.
Lemma nfin_front E : forall i, nfin (firstn i E) <= nfin E.
Proof. intros i. rewrite <- (firstn_skipn i E) at 2. rewrite nfin_app. lia. Qed.
Lemma nfin_all N E : (forall i e, nth_error E i = Some e -> D.e_no e = nfin (firstn i E)) -> (forall e, In e E -> D.e_no e < N) -> (forall j, j < N -> exists i e, nth_error E i = Some e /\ D.e_final e = true /\ D.e_no e = j) -> nfin E = N.
Proof.
  intros No Lt Al. destruct (Nat.lt_trichotomy (nfin E) N) as [Q|[Q|Q]]; [|exact Q|].
  - destruct N as [|N]; [lia|]. destruct (Al N ltac:(lia)) as (i & e & A & B & C). rewrite (No _ _ A) in C. pose proof (nfin_front E (S i)) as F. rewrite (NgxFacts.firstn_snoc _ _ _ A), nfin_app in F. unfold nfin at 2 in F. cbn in F. rewrite B in F. cbn in F. lia.
  - destruct (nfin_reach _ _ Q) as (i & e & A & _ & C). pose proof (Lt _ (nth_error_In _ _ A)). rewrite (No _ _ A) in H. lia.
Qed.
(** A strict text of a request that persists may be read so that the
    connection goes on. *)
Lemma req_goes px u q cl : ReqOctets strict u q cl -> ReqPersists px q -> ReqOctets strict u q false.
Proof.
  intros (Ne & U) P. split; [exact Ne|]. intros z. specialize (U z). apply persists_iff in P as (P & _). inversion U as [x m t maj minor fs x1 body tr x' forced close Hh Hm Ht Ho Hn Hb Hc]; subst. cbn [req_version req_fields snd] in P. refine (R_intro strict _ m t 1 minor fs x1 body tr z forced false Hh eq_refl Ht Ho Hn Hb _). intros _. split; [|exact P].
  assert (Fr : Framing strict minor fs forced) by (unfold ReqBody in Hb; destruct (bytes_eqb m s_CONNECT); [tauto|exact (Body_framing _ _ _ _ _ _ _ _ Hb)]).
  inversion Fr as [_ _ _ _ C Z _ _ _| |]; subst; try reflexivity. destruct (field_values s_content_length fs); [|discriminate C; discriminate]. destruct minor; [discriminate (Z eq_refl)|reflexivity].
Qed.
(** What both ends say of the connection when more follows: only where they
    keep it can the texts be those of one connection of RFC 9112. *)
Record Keeps (px : bool) (qu : list (request * bytes)) (E : list D.out_ev) : Prop := {
  ke_ask : forall j q u, nth_error qu j = Some (q, u) -> S j < len qu -> ReqPersists px q;
  ke_say : forall e q u, In e E -> D.e_final e = true -> nth_error qu (D.e_no e) = Some (q, u) -> S (D.e_no e) < len qu -> exists w, RspOctets rstrict (req_method q) (D.e_text e) w CKeep }.
Lemma fine_fit px qu E e : Keeps px qu E -> In e E -> Fine (map fst qu) e -> D.e_upto e = D.Whole -> exists q u, nth_error qu (D.e_no e) = Some (q, u) /\ Fit_text (len qu) (req_method q) e.
Proof.
  intros [_ Ks] I (q & Q & F) W. rewrite nth_error_map in Q. destruct (nth_error qu (D.e_no e)) as [[q0 u]|] eqn:N; [|discriminate Q]. injection Q as <-. exists q0, u. split; [reflexivity|]. unfold Fit_text. destruct (D.e_final e) eqn:Fe.
  - destruct F as (r & w & Ok & Tn & Tx & Wn & _). rewrite (Wn W), app_nil_r in Tx. destruct (final_spells _ _ Ok Tn) as (x & k & R & St & Tr & Nk). rewrite Tx in R. pose proof (proj1 (O.ro_code _ Ok)) as Bc. destruct (Nat.lt_ge_cases (S (D.e_no e)) (len qu)) as [Lt|Ge]; [|exists x, k; split; [exact R|]; rewrite St; split; [exact Bc|]; split; [exact Tr|]; split; [exact Nk|]; intros Q0; exfalso; lia].
    destruct (Ks e q0 u I Fe N Lt) as (x1 & R1). exists x1, CKeep. split; [exact R1|]. pose proof (proj2 (R false) []) as Ra. pose proof (proj2 (R1 false) []) as Rb. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Rb Ra) as (Sm & _).
    destruct Sm as (_ & S1 & _ & _ & _ & S5). split; [rewrite S1, St; exact Bc|]. rewrite Tr in S5. split; [inversion S5; reflexivity|]. split; [discriminate|auto].
  - destruct F as (Tx & _). destruct (hundred_spells (req_method q0)) as (w & R & A & B & C). rewrite Tx. exists w. auto.
Qed.
(** A response in which nginx writes that it keeps the connection. *)
Lemma conn_said r : O.resp_ok r -> persistent 1 (O.resp_fields r) = O.r_keep r.
Proof.
  intros Ok. assert (N : forall l, forallb O.other_field l = true -> field_values s_connection l = []).
  { intros l H. unfold field_values. induction l as [|f l IH]; [reflexivity|]. cbn [forallb] in H. apply andb_true_iff in H as (A & H). unfold O.other_field in A. rewrite !andb_true_iff, !negb_true_iff in A. destruct A as (_ & A). cbn [filter]. rewrite A. exact (IH H). }
  assert (V : field_values s_connection (O.resp_fields r) = [if O.r_keep r then O.v_keep else O.v_close]).
  { unfold O.resp_fields. rewrite !Cache.field_values_app, (N _ (O.ro_pre _ Ok)), (N _ (O.ro_mid _ Ok)), (N _ (O.ro_post _ Ok)). unfold O.len_field. destruct (O.no_body (O.r_code r)); cbn; reflexivity. }
  unfold persistent, conn_options. rewrite V. destruct (O.r_keep r); vm_compute; reflexivity.
Qed.
Lemma final_goes m r : O.resp_ok r -> tunnel m (O.r_code r) = false -> O.r_keep r = true -> exists w, RspOctets rstrict m (O.resp_text m r) w CKeep.
Proof.
  intros Ok Tn Kp. pose proof (O.ro_code _ Ok) as Bc. eexists. rewrite <- (conn_said _ Ok) in Kp. pose proof (message_spells m (O.r_code r) (O.r_why r) (O.resp_fields r) (O.resp_body m r)) as Q. rewrite Kp in Q. apply Q; [lia|exact (O.ro_why _ Ok)| |exact (none_of_te r Ok)|exact Tn|].
  - pose proof (RH.fields_good r Ok) as G. rewrite Forall_forall in G. apply forallb_forall. exact G.
  - rewrite (bodyless m r Ok). unfold O.resp_body. destruct (bytes_eqb m s_HEAD || O.no_body (O.r_code r)) eqn:X; [reflexivity|]. apply orb_false_iff in X as (_ & X).
    unfold cl_ok. rewrite (length_said r Ok). unfold O.len_field. rewrite X. cbn [map snd]. split; [discriminate|]. destruct (dec_ok (len (O.r_body r))) as (D1 & D2). rewrite D2, Nat.eqb_refl, andb_true_r. apply matchb_spec. exact D1.
Qed.
