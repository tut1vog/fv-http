(** * IV1319 (file PartText): the responses that an nginx has begun, as texts
      of [PartRun], also where the last of them breaks off

    [OverText] sorts responses into exchanges where all of them are whole and
    every request has its last one.  Here neither is asked.  [E] are the
    responses that were begun, in order.  The last may be not whole, or be a
    100 behind which nothing has come yet.

    - [Keeps_part]: what is asked of both ends.  It is less than
      [OverText.Keeps]: of a request only where a later one was taken, of a
      response only where one for a later request was begun;
    - [begun_texts] (IV1319): there are groups of whole texts of RFC 9112, one
      for each request up to the last that has a response, with each response
      of [E] at its place.  A response that is not whole is the beginning of
      its text there ([GoodText.Fine] says that there is one); behind a lone
      100 there is a last response that nobody has written;
    - [cut_text]: what is on the line of them.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Mono Response RRole H1Ser RSer HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TRHop.
From DMCommon Require Import MsgText Facts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMJoint Require Import RespAgree.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import ClientTexts GoodText OneConn OverText PartRun PartSeen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation reqs := (map (@fst request bytes)).
Module D := DMNginx.NgxSide.

Record Keeps_part (px : bool) (qu : list (request * bytes)) (n : nat) (E : list D.out_ev) : Prop := {
  kp_sent : forall j q u, nth_error qu j = Some (q, u) -> S j < len qu -> says_close (req_fields q) = false;
  kp_take : forall j q u, nth_error qu j = Some (q, u) -> S j < n -> ReqPersists px q;
  kp_say : forall e e' q u, In e E -> In e' E -> D.e_final e = true -> D.e_no e < D.e_no e' -> nth_error qu (D.e_no e) = Some (q, u) -> exists w, RspOctets rstrict (req_method q) (D.e_text e) w CKeep }.
Lemma persists_open px q : ReqPersists px q -> says_close (req_fields q) = false.
Proof. intros P. apply persists_iff in P as (P & _). unfold persistent in P. fold (says_close (req_fields q)) in P. apply andb_true_iff in P as (P & _). now apply negb_true_iff in P. Qed.
Lemma keeps_part px qu n E : n <= len qu -> Keeps px qu E -> (forall e, In e E -> D.e_no e < len qu) -> Keeps_part px qu n E.
Proof.
  intros Ln [A B] Lt. split.
  - intros j q u N L. exact (persists_open _ _ (A _ _ _ N L)).
  - intros j q u N L. exact (A _ _ _ N ltac:(lia)).
  - intros e e' q u I I' F L N. pose proof (Lt _ I'). exact (B e q u I F N ltac:(lia)).
Qed.

(** A last response that is on no line: 304, with no fields. *)
Definition late_text : bytes := msg_text 304 [x4e] [] [].
Lemma late_spells m : exists w, RspOctets rstrict m late_text w CKeep /\ rsp_status w = 304 /\ rsp_trailers w = [].
Proof.
  exists (mkResponse (1, 1) 304 [x4e] [] [] []). split; [|split; reflexivity]. assert (Nb : no_body m 304 = true) by (unfold no_body; rewrite orb_comm; destruct (bytes_eqb m s_HEAD); reflexivity).
  apply message_spells; [lia|reflexivity|reflexivity|reflexivity|unfold tunnel; cbn; rewrite ?andb_false_r; reflexivity|rewrite Nb; reflexivity].
Qed.

Record Grouped (qu : list (request * bytes)) (E : list D.out_ev) (ll : list (list item)) : Prop := {
  gr_len : forall e, nth_error E (pred (len E)) = Some e -> len ll = S (D.e_no e);
  gr_each : forall i q u l, nth_error qu i = Some (q, u) -> nth_error ll i = Some l -> exists k, Group (req_method q) l k /\ (S i < len ll -> k = CKeep);
  gr_at : forall i e, nth_error E i = Some e -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ upto E (S i) <= stop g /\ (D.e_upto e = D.Whole -> stop g = upto E (S i));
  gr_more : forall i g, nth_error (gins 0 0 ll) i = Some g -> len E <= i -> upto E (len E) <= ri_at g;
  gr_text : exists w, gtexts ll = texts E ++ w }.
Lemma nth_snoc {A} (l : list A) x : nth_error (l ++ [x]) (len l) = Some x.
Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma like_group ll E : Forall2 Like (tags 0 ll) E -> forall i e, nth_error E i = Some e -> exists g, nth_error (gins 0 0 ll) i = Some g /\ ri_group g = D.e_no e /\ fin_of g = D.e_final e /\ ri_at g = upto E i /\ stop g = upto E (S i).
Proof.
  intros A i e Ee. destruct (forall2_nth _ _ _ A _ _ Ee) as (x & X & L1 & L2 & L3). destruct (gins_nth ll 0 0 i x X) as (g & G & G1 & G2 & G3 & G4). exists g. split; [exact G|]. split; [congruence|]. split; [unfold fin_of; now rewrite G1, L3|].
  assert (At : ri_at g = upto E i) by (rewrite G4; cbn; unfold upto; now rewrite (like_texts _ _ (forall2_first _ _ _ A i))). split; [exact At|]. unfold stop. rewrite At, (upto_next _ _ _ Ee), G2, L2. reflexivity.
Qed.
Lemma tags_text ll : forall i, concat (map (fun y : nat * item => snd (snd y)) (tags i ll)) = gtexts ll.
Proof. induction ll as [|l ll IH]; intros i; [reflexivity|]. cbn [tags]. rewrite map_app, concat_app, IH, map_map. reflexivity. Qed.
Lemma texts_snoc E e : texts (E ++ [e]) = texts E ++ D.e_text e.
Proof. rewrite NgxFacts.texts_app. unfold NgxFacts.texts. cbn. now rewrite app_nil_r. Qed.
Section BEGUN.
Variables (px : bool) (qu : list (request * bytes)) (n : nat) (E : list D.out_ev).
Hypotheses (Ln : n <= len qu) (Ke : Keeps_part px qu n E).
Hypothesis No : forall i e, nth_error E i = Some e -> D.e_no e = nfin (firstn i E).
Hypothesis Op : forall i e, nth_error E i = Some e -> D.e_upto e <> D.Whole -> S i = len E.
Hypothesis Fi : forall e, In e E -> Fine (reqs qu) e.
Hypothesis Tk : forall e, In e E -> D.e_no e < n.
Lemma row_fit a el e : In el E -> D.e_no el = a -> In e E \/ e = el -> D.e_upto e = D.Whole -> D.e_no e <= a -> forall m q u, nth_error qu (D.e_no e) = Some (q, u) -> m = req_method q -> Fit_text (S a) m e.
Proof.
  intros Il Ea Ie W Le m q u N ->. pose proof (Tk _ Il) as La. rewrite Ea in La. set (qa := firstn (S a) qu). assert (Lq : len qa = S a) by (unfold qa; rewrite length_firstn; lia).
  assert (At : forall j, j <= a -> nth_error qa j = nth_error qu j) by (intros j Lj; unfold qa; rewrite nth_error_firstn; now rewrite (proj2 (Nat.ltb_lt _ _)) by lia).
  assert (Ie' : In e E) by (destruct Ie as [I| ->]; assumption).
  assert (K : Keeps px qa [e]).
  { split.
    - intros j q0 u0 N0 L0. rewrite At in N0 by lia. exact (kp_take _ _ _ _ Ke _ _ _ N0 ltac:(lia)).
    - intros e0 q0 u0 [<-|[]] F N0 L0. rewrite At in N0 by lia. exact (kp_say _ _ _ _ Ke e el q0 u0 Ie' Il F ltac:(lia) N0). }
  destruct (fine_fit px qa [e] e K (or_introl eq_refl)) as (q1 & u1 & N1 & F1).
  - destruct (Fi _ Ie') as (q1 & N1 & F1). exists q1. split; [|exact F1]. unfold qa. rewrite <- firstn_map, nth_error_firstn, (proj2 (Nat.ltb_lt _ _)) by lia. exact N1.
  - exact W.
  - rewrite At in N1 by lia. rewrite N in N1. injection N1 as <- <-. now rewrite Lq in F1.
Qed.
Lemma groups_of N E' : N <= len qu -> nfin E' = N -> (forall i e, nth_error E' i = Some e -> D.e_no e = nfin (firstn i E')) -> (forall e, In e E' -> D.e_no e < N) ->
  (forall e q u, In e E' -> nth_error qu (D.e_no e) = Some (q, u) -> Fit_text N (req_method q) e) ->
  exists ll, Forall2 Like (tags 0 ll) E' /\ len ll = N /\ forall i q u l, nth_error qu i = Some (q, u) -> nth_error ll i = Some l -> exists k, Group (req_method q) l k /\ (S i < len ll -> k = CKeep).
Proof.
  intros L Nf No' Lt F. set (ms := map (fun x => req_method (fst x)) (firstn N qu)). assert (Lm : len ms = N) by (unfold ms; rewrite length_map, length_firstn; lia).
  assert (At : forall j, j < N -> nth_error ms j = option_map (fun x => req_method (fst x)) (nth_error qu j)) by (intros j Lj; unfold ms; rewrite nth_error_map, nth_error_firstn; now rewrite (proj2 (Nat.ltb_lt _ _)) by lia).
  destruct (cut_rows N E' ms 0) as (ll & A & B & C).
  - lia.
  - exact No'.
  - intros e I. rewrite Lm. exact (Lt _ I).
  - intros e m I Nm. rewrite Nat.sub_0_r, At in Nm by exact (Lt _ I). destruct (nth_error qu (D.e_no e)) as [[q u]|] eqn:Q; [|discriminate Nm]. injection Nm as <-. exact (F _ _ _ I Q).
  - exists ll. split; [exact A|]. split; [lia|]. intros i q u l Q Nl. assert (Li : i < N) by (rewrite <- Lm, <- B; apply nth_error_Some; congruence). destruct (C i (req_method q) l) as (k & G & K); [rewrite At, Q by exact Li; reflexivity|exact Nl|]. exists k. split; [exact G|]. intros S0. apply K. lia.
Qed.
(** IV1319 *)
Theorem begun_texts : exists ll, len ll <= n /\ Grouped qu E ll /\ (E = [] -> ll = []).
Proof.
  assert (Cs : E = [] \/ E <> []) by (destruct E; [left; reflexivity|right; discriminate]). destruct Cs as [Z|Ne].
  { exists []. split; [cbn; lia|]. rewrite Z. split; [|reflexivity]. split; [intros e Q; discriminate Q|intros [|i] q u l _ Q; discriminate Q|intros [|i] e Q; discriminate Q|intros [|i] g Q; discriminate Q|exists []; reflexivity]. }
  destruct (exists_last Ne) as (E0 & el & EE). pose proof (nth_snoc E0 el) as Nl. rewrite <- EE in Nl. pose proof (nth_error_In _ _ Nl) as Il. pose proof (Tk _ Il) as La. pose proof (No _ _ Nl) as Ea. rewrite EE, firstn_app, firstn_all, Nat.sub_diag in Ea. cbn [firstn] in Ea. rewrite app_nil_r in Ea.
  set (a := D.e_no el) in *. assert (LE : len E = S (len E0)) by (rewrite EE, length_app; cbn; lia).
  assert (Old : forall i e, nth_error E0 i = Some e -> In e E /\ D.e_upto e = D.Whole /\ D.e_no e = nfin (firstn i E0) /\ D.e_no e <= a).
  { intros i e Q. assert (Li : i < len E0) by (apply nth_error_Some; congruence). assert (Q1 : nth_error E i = Some e) by (rewrite EE, nth_error_app1 by exact Li; exact Q). split; [exact (nth_error_In _ _ Q1)|].
    split; [destruct (D.e_upto e) eqn:U; [exfalso|reflexivity|exfalso]; (assert (S i = len E) by (apply (Op _ _ Q1); congruence); lia)|]. pose proof (No _ _ Q1) as Q2. rewrite EE, firstn_app in Q2. replace (i - len E0) with 0 in Q2 by lia. cbn [firstn] in Q2. rewrite app_nil_r in Q2. split; [exact Q2|]. rewrite Q2, Ea. apply nfin_front. }
  assert (Fo : forall i e q u, nth_error E0 i = Some e -> nth_error qu (D.e_no e) = Some (q, u) -> Fit_text (S a) (req_method q) e).
  { intros i e q u Q N. destruct (Old _ _ Q) as (I & W & _ & Le). exact (row_fit a el e Il eq_refl (or_introl I) W Le _ q u N eq_refl). }
  assert (Up : forall x i, i <= len E0 -> upto (E0 ++ x) i = upto E0 i) by (intros x i Li; apply upto_more; exact Li).
  destruct (Fi _ Il) as (q & Nq & Fq). fold a in Nq. destruct (D.e_final el) eqn:Fe.
  - destruct Fq as (r & w & Ok & Tn & Tx & Wh & _). set (e1 := D.OutEv a true (D.e_text el ++ w) D.Whole). set (E' := E0 ++ [e1]).
    destruct (groups_of (S a) E') as (ll & A & B & C).
    + lia.
    + unfold E'. rewrite nfin_app, <- Ea. unfold nfin. cbn. lia.
    + intros i e Q. unfold E' in *. destruct (Nat.lt_ge_cases i (len E0)) as [Li|Li]; [rewrite nth_error_app1 in Q by exact Li; rewrite firstn_app; replace (i - len E0) with 0 by lia; cbn [firstn]; rewrite app_nil_r; exact (proj1 (proj2 (proj2 (Old _ _ Q))))|].
      rewrite nth_error_app2 in Q by exact Li. destruct (i - len E0) as [|d] eqn:Di; [|destruct d; discriminate Q]. injection Q as <-. replace i with (len E0) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. exact Ea.
    + intros e I. apply in_app_or in I as [I|[<-|[]]]; [|cbn; lia]. apply In_nth_error in I as (i & Q). destruct (Old _ _ Q) as (_ & _ & _ & Le). lia.
    + intros e q0 u0 I N. apply in_app_or in I as [I|[<-|[]]]; [apply In_nth_error in I as (i & Q); exact (Fo _ _ _ _ Q N)|]. change (D.e_no e1) with a in N. unfold e1, Fit_text. cbn [D.e_final D.e_text D.e_no]. rewrite nth_error_map, N in Nq. injection Nq as <-. cbn [fst] in *.
      destruct (final_spells _ _ Ok Tn) as (x & k & R & St & Tr & Nk). rewrite Tx in R. exists x, k. split; [exact R|]. rewrite St. split; [exact (proj1 (O.ro_code _ Ok))|]. split; [exact Tr|]. split; [exact Nk|]. lia.
    + pose proof (like_group _ _ A) as Lk. exists ll. split; [lia|]. split; [|contradiction]. split.
      * intros e Q. rewrite LE in Q. cbn [pred] in Q. rewrite Nl in Q. injection Q as <-. exact B.
      * exact C.
      * intros i e Q. destruct (Nat.lt_ge_cases i (len E0)) as [Li|Li].
        -- assert (Q1 : nth_error E' i = Some e) by (unfold E'; rewrite nth_error_app1 by exact Li; rewrite EE, nth_error_app1 in Q by exact Li; exact Q). destruct (Lk _ _ Q1) as (g & G1 & G2 & G3 & G4 & G5). exists g. unfold E' in G4, G5. rewrite Up in G4, G5 by lia. rewrite EE, !Up by lia. split; [exact G1|]. repeat (split; [assumption|]). split; [lia|auto].
        -- assert (i = len E0) as -> by (assert (i < len E) by (apply nth_error_Some; congruence); lia). rewrite Nl in Q. injection Q as <-. assert (Q1 : nth_error E' (len E0) = Some e1) by apply nth_snoc. destruct (Lk _ _ Q1) as (g & G1 & G2 & G3 & G4 & G5). exists g.
           rewrite (upto_next _ _ _ Q1) in G5. rewrite (upto_next _ _ _ Nl). unfold E' in G4, G5. rewrite Up in G4, G5 by lia. rewrite EE, !Up by lia. change (D.e_text e1) with (D.e_text el ++ w) in G5. change (D.e_final e1) with true in G3. rewrite length_app in G5. split; [exact G1|]. split; [exact G2|]. split; [congruence|]. split; [exact G4|]. split; [lia|]. intros W. rewrite (Wh W) in G5. cbn in G5. lia.
      * intros i g Q Li. exfalso. assert (i < len (gins 0 0 ll)) by (apply nth_error_Some; congruence). rewrite tags_len, (Forall2_length A) in H. unfold E' in H. rewrite length_app in H. cbn in H. lia.
      * exists w. pose proof (like_texts _ _ A) as T. rewrite tags_text in T. rewrite T, EE. unfold E'. rewrite !texts_snoc. change (D.e_text e1) with (D.e_text el ++ w). now rewrite app_assoc.
  - destruct Fq as (Tx & W). set (e1 := D.OutEv a true late_text D.Whole). set (E' := E ++ [e1]). assert (Nf : nfin E = a) by (rewrite EE, nfin_app, <- Ea; unfold nfin; cbn; rewrite Fe; cbn; lia).
    destruct (groups_of (S a) E') as (ll & A & B & C).
    + lia.
    + unfold E'. rewrite nfin_app, Nf. unfold nfin. cbn. lia.
    + intros i e Q. unfold E' in *. destruct (Nat.lt_ge_cases i (len E)) as [Li|Li]; [rewrite nth_error_app1 in Q by exact Li; rewrite firstn_app; replace (i - len E) with 0 by lia; cbn [firstn]; rewrite app_nil_r; exact (No _ _ Q)|].
      rewrite nth_error_app2 in Q by exact Li. destruct (i - len E) as [|d] eqn:Di; [|destruct d; discriminate Q]. injection Q as <-. replace i with (len E) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. symmetry. exact Nf.
    + intros e I. apply in_app_or in I as [I|[<-|[]]]; [|cbn; lia]. apply In_nth_error in I as (i & Q). rewrite (No _ _ Q). pose proof (nfin_front E i). lia.
    + intros e q0 u0 I N. apply in_app_or in I as [I|[<-|[]]].
      * rewrite EE in I. apply in_app_or in I as [I|[<-|[]]]; [apply In_nth_error in I as (i & Q); exact (Fo _ _ _ _ Q N)|]. exact (row_fit a el el Il eq_refl (or_intror eq_refl) W (le_n _) _ q0 u0 N eq_refl).
      * unfold e1, Fit_text. cbn [D.e_final D.e_text D.e_no]. destruct (late_spells (req_method q0)) as (x & R & St & Tr). exists x, CKeep. split; [exact R|]. rewrite St. split; [lia|]. split; [exact Tr|]. split; [discriminate|reflexivity].
    + pose proof (like_group _ _ A) as Lk. exists ll. split; [lia|]. split; [|contradiction]. assert (Ux : forall i, i <= len E -> upto E' i = upto E i) by (intros i Li; apply upto_more; exact Li). split.
      * intros e Q. rewrite LE in Q. cbn [pred] in Q. rewrite Nl in Q. injection Q as <-. exact B.
      * exact C.
      * intros i e Q. assert (Li : i < len E) by (apply nth_error_Some; congruence). assert (Q1 : nth_error E' i = Some e) by (unfold E'; rewrite nth_error_app1 by exact Li; exact Q). destruct (Lk _ _ Q1) as (g & G1 & G2 & G3 & G4 & G5). exists g. rewrite Ux in G4, G5 by lia. split; [exact G1|]. repeat (split; [assumption|]). split; [lia|auto].
      * intros i g Q Li. assert (Lg : i < len (gins 0 0 ll)) by (apply nth_error_Some; congruence). rewrite tags_len, (Forall2_length A) in Lg. unfold E' in Lg. rewrite length_app in Lg. cbn in Lg. assert (i = len E) as -> by lia. destruct (Lk (len E) e1 (nth_snoc _ _)) as (g1 & G1 & _ & _ & G4 & _). rewrite Q in G1. injection G1 as <-. rewrite G4, Ux by lia. apply le_n.
      * exists late_text. pose proof (like_texts _ _ A) as T. rewrite tags_text in T. rewrite T. unfold E'. now rewrite texts_snoc.
Qed.
End BEGUN.

(** ** What is on the line of it *)
Lemma text_snoc L l v : text_ (L ++ [l]) v = gtexts L ++ v.
Proof. induction L as [|x L IH]; [reflexivity|]. change (gtexts (x :: L)) with (gtext x ++ gtexts L). rewrite <- app_assoc, <- IH. destruct L; reflexivity. Qed.
Lemma said_of qu ll v L l w : ll = L ++ [l] -> gtext l = v ++ w -> len ll <= len qu ->
  (forall i q u x, nth_error qu i = Some (q, u) -> nth_error ll i = Some x -> exists k, Group (req_method q) x k /\ (S i < len ll -> k = CKeep)) ->
  (forall i q u, nth_error qu i = Some (q, u) -> S i < len ll -> says_close (req_fields q) = false) -> Said_ok (reqs qu) ll v.
Proof.
  intros -> Ew. revert L. induction qu as [|[q u] qu IH]; intros L Ln G C; [rewrite length_app in Ln; cbn in Ln; lia|]. destruct L as [|x L].
  - destruct (G 0 q u l eq_refl eq_refl) as (k & Gk & _). exists k. split; [exact Gk|]. exists w. exact Ew.
  - destruct (G 0 q u x eq_refl eq_refl) as (k & Gk & K). assert (Lt : 1 < len ((x :: L) ++ [l])) by (rewrite length_app; cbn; lia). exists k. split; [exact Gk|]. cbn [app].
    assert (Nx : exists y r, L ++ [l] = y :: r) by (destruct L; cbn; eauto). destruct Nx as (y & r & Ey). rewrite Ey. split; [exact (K Lt)|]. split; [exact (C 0 q u eq_refl Lt)|]. rewrite <- Ey. apply IH.
    + cbn in Ln. lia.
    + intros i q0 u0 x0 N0 N1. destruct (G (S i) q0 u0 x0 N0 N1) as (k0 & A & B). exists k0. split; [exact A|]. intros L0. apply B. cbn [app List.length]. lia.
    + intros i q0 u0 N0 L0. exact (C (S i) q0 u0 N0 ltac:(cbn [app List.length]; lia)).
Qed.
(** The first [w0] octets of all, where the last response has begun. *)
Theorem cut_text px qu n E ll w0 : n <= len qu -> len ll <= n -> Keeps_part px qu n E -> Grouped qu E ll -> (E = [] -> ll = []) -> w0 <= len (texts E) -> (forall i, i < len E -> upto E i < w0) -> (E = [] -> w0 = 0) ->
  exists v, Said_ok (reqs qu) ll v /\ text_ ll v = firstn w0 (texts E).
Proof.
  intros Ln Ll K G Z Lw Bg Z0. assert (Cs : E = [] \/ E <> []) by (destruct E; [left; reflexivity|right; discriminate]). destruct Cs as [Q|Ne].
  { exists []. rewrite (Z Q), (Z0 Q). split; [destruct (reqs qu); exact Logic.I|reflexivity]. }
  destruct (exists_last Ne) as (E0 & el & EE). pose proof (nth_snoc E0 el) as Nl. rewrite <- EE in Nl. assert (LE : len E = S (len E0)) by (rewrite EE, length_app; cbn; lia).
  pose proof (gr_len _ _ _ G el ltac:(rewrite LE; exact Nl)) as Len. destruct (@exists_last _ ll) as (L & l & EL); [intros Q; rewrite Q in Len; discriminate Len|].
  destruct (gr_at _ _ _ G _ _ Nl) as (g & Ng & Gg & _ & Ag & _). assert (Gl : len L = D.e_no el) by (rewrite EL, length_app in Len; cbn in Len; lia).
  assert (Lo : len (gtexts L) <= upto E (len E0)).
  { rewrite <- Ag. pose proof (nth_error_In _ _ Ng) as I. rewrite EL, gins_app in I. apply in_app_or in I as [I|I].
    - exfalso. destruct (gins_in _ _ _ _ I) as (x & _ & N & _). assert (ri_group g - 0 < len L) by (apply nth_error_Some; congruence). lia.
    - destruct (first_in [l] (0 + len L) (0 + len (gtexts L)) (len (gins (0 + len L) (0 + len (gtexts L)) [l])) g ltac:(rewrite firstn_all; exact I)) as (_ & A & _). exact A. }
  pose proof (Bg (len E0) ltac:(lia)) as B0. destruct (gr_text _ _ _ G) as (w & Tw). set (X := firstn w0 (texts E)). assert (LX : len X = w0) by (unfold X; rewrite length_firstn; lia).
  assert (TX : gtexts ll = X ++ (skipn w0 (texts E) ++ w)) by (rewrite Tw; unfold X; now rewrite app_assoc, firstn_skipn).
  assert (TL : gtexts ll = gtexts L ++ gtext l) by (rewrite EL; unfold gtexts; rewrite map_app, concat_app; cbn; now rewrite app_nil_r).
  assert (Q1 : X = gtexts L ++ skipn (len (gtexts L)) X) by (rewrite <- (firstn_skipn (len (gtexts L)) X) at 1; f_equal; rewrite TX in TL; apply (f_equal (firstn (len (gtexts L)))) in TL; rewrite !firstn_app, firstn_all, Nat.sub_diag in TL; replace (len (gtexts L) - len X) with 0 in TL by lia; cbn [firstn] in TL; now rewrite !app_nil_r in TL).
  exists (skipn (len (gtexts L)) X). split; [|rewrite EL, text_snoc; symmetry; exact Q1].
  refine (said_of qu ll _ L l (skipn w0 (texts E) ++ w) EL _ ltac:(lia) (gr_each _ _ _ G) _).
  - rewrite TX, Q1 in TL at 1. rewrite <- app_assoc in TL. apply app_inv_head in TL. symmetry. exact TL.
  - intros i q u N L0. exact (persists_open _ _ (kp_take _ _ _ _ K _ _ _ N ltac:(lia))).
Qed.
