(** * IV862, IV863 to IV880: from a run of the two programs to the verdict,
      for any run and any number of requests

    [HccXRun.run_seen] judges the states of one run.  Here [e] is any state
    of [HccEarly.egrun] in the domain [Env], and [seen] is the observation
    that [HccXSeen] takes from it.

    - [fits]: the lists that are taken from the two programs satisfy
      [HccXLook.Fits];
    - [never_viol] (IV878): the observation is never [HViol], also while
      bodies are arriving, and after nginx closed;
    - [settled_safe] (IV879): in a [Settled] state it is [HSafe];
    - [views_there]: the views that [Views] asks for exist in each such
      state, so the two statements are not about nothing;
    - [safe_iff], [two_verdicts]: a state of the domain is safe exactly when
      it is settled, and a gap else;
    - [settled_means]: what a settled state is like;
    - [settled_whose] (IV876): and whose response each one is, there.

    The record is [seen all wc]: [all] lists the message being written, [wc]
    says that the list is complete.  [never_viol] is for [all = true] and
    either [wc]; [settled_safe], [safe_iff] and [two_verdicts] are for both
    [true] only.

    [Settled] (IV879) asks that nginx has finished as many requests as
    HAProxy has made messages, and that for each number of a message HAProxy
    has read a final response with that number.  It says nothing of places, of views, of
    agreement or of a verdict, and is made of no definition of HCC-X.  That
    no request is half read, that every message is whole and was sent, that
    each body was taken to its end, and that no response is still on its
    way, is proved from it.  By [safe_iff] it is, in the domain, what HCC-X
    asks for as completeness; that the records agree is never assumed.

    What is assumed is [Env]: the premises [Scene] of [HccWhose], none of
    which speaks of a response, and for the client's requests the domain
    [HccView.Dom] (names of letters, digits and "-", without Connection,
    Upgrade and TE; a target that HF gives an identity).  The contracts of
    the programs are those of [HccWhose].  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Lists *)
Lemma firstn_same {T : Type} (a b : list T) m : (forall j, j < m -> nth_error a j = nth_error b j) -> firstn m a = firstn m b.
Proof.
  revert a b. induction m as [|m IH]; intros a b H; [reflexivity|]. pose proof (H 0 ltac:(lia)) as H0. destruct a as [|x a], b as [|y b]; cbn in H0; try discriminate H0; [reflexivity|]. injection H0 as <-. cbn. f_equal. apply IH. intros j L. exact (H (S j) ltac:(lia)).
Qed.
Lemma put_at {A T : Type} (P : A -> T -> Prop) (l1 : list A) l2 : Forall2 P l1 l2 -> forall k x y, nth_error l1 k = Some x -> P x y -> exists l2', Forall2 P l1 l2' /\ nth_error l2' k = Some y.
Proof.
  induction 1 as [|x0 y0 l1 l2 H F IH]; intros [|k] x y E Q; try discriminate E.
  - injection E as <-. exists (y :: l2). split; [constructor; assumption|reflexivity].
  - destruct (IH k x y E Q) as (l2' & F' & E'). exists (y0 :: l2'). split; [constructor; assumption|exact E'].
Qed.
Lemma choose {A T : Type} (d : T) (P : nat -> A -> T -> Prop) (l : list A) : (forall n x, nth_error l n = Some x -> exists y, P n x y) -> exists f, forall n x, nth_error l n = Some x -> P n x (f n).
Proof.
  intros H. destruct (forall2_make P l 0 H) as (l2 & _ & Q). exists (fun n => nth n l2 d). intros n x E. destruct (Q n x E) as (y & Ey & Py). rewrite (nth_error_nth _ _ d Ey). exact Py.
Qed.
Lemma xlen_all (ts : list bytes) m : length ts <= m -> xlen m ts = length (concat ts).
Proof. intros L. unfold xlen. rewrite xs_concat, firstn_all2 by exact L. reflexivity. Qed.
Lemma xlen_mono (ts : list bytes) a b : a <= b -> xlen a ts <= xlen b ts.
Proof. intros L. unfold xlen. rewrite <- (firstn_skipn a (firstn b ts)), firstn_firstn, xs_app, length_app. replace (Nat.min a b) with a by lia. lia. Qed.
Lemma xlen_le (ts : list bytes) a : xlen a ts <= length (concat ts).
Proof. rewrite <- (xlen_all ts (Nat.max a (length ts))) by lia. apply xlen_mono. lia. Qed.

(** ** Views that are determined by the state *)
Lemma held_one s d d' : NgxJoint.Held s d -> NgxJoint.Held s d' -> d = d'.
Proof.
  intros (w & r & o & z & A & ->) (w' & r' & o' & z' & A' & ->). unfold Agrees in A, A'. destruct (c_ph s) as [| | | | | | |e]; try contradiction. destruct e; try contradiction; try discriminate A; try (destruct A as (l0 & _ & Q); discriminate Q).
  destruct A as (l1 & (f & a & e & Sp & ->) & Q), A' as (l2 & (f' & a' & e' & Sp' & ->) & Q'). destruct (ST.span_det _ _ _ _ _ _ _ Sp Sp') as (_ & <- & <-). injection Q as -> -> _. injection Q' as -> -> _. reflexivity.
Qed.
Lemma sim_names fs fs' : fs_sim fs fs' -> forallb (fun f : field => NgxHF.kept_name (fst f)) fs = forallb (fun f : field => NgxHF.kept_name (fst f)) fs'.
Proof. induction 1 as [|f f' l l' (E & _) _ IH]; [reflexivity|]. cbn. rewrite E, IH. reflexivity. Qed.
Lemma sim_nil fs : fs_sim fs [] -> fs = []. Proof. intros F. inversion F. reflexivity. Qed.
Lemma kept_all fs : forallb (fun f : field => NgxHF.kept_name (fst f)) fs = true -> NgxHF.kept fs = fs.
Proof. intros H. apply HccView.filter_all. rewrite forallb_forall in H. exact H. Qed.
(** Two requests that are read from one text, and what nginx has of it. *)
Lemma text_request o a c a' c' d : ReqOctets strict o a c -> ReqOctets strict o a' c' -> ser_ok a' = true -> forallb (fun f : field => NgxHF.kept_name (fst f)) (req_fields a') = true ->
  NgxHF.Corresponds a d -> NgxHF.Corresponds a' d ->
  (req_method d = req_method a /\ req_target d = req_target a /\ req_fields d = req_fields a /\ req_body d = req_body a /\ req_trailers d = req_trailers a) /\ req_method a = req_method a' /\ req_target a = req_target a' /\ req_fields a = req_fields a'.
Proof.
  intros (_ & R1) (_ & R2) Ok N C C'. destruct (Ambiguity.req_unique _ _ _ _ _ _ _ _ _ (R1 []) (R2 [])) as ((M & T & _ & F & _ & Tr) & _). pose proof (sim_names _ _ F) as Nm. rewrite N in Nm.
  destruct C as [C1 C2 _ C4 C5 C6], C' as [_ _ _ C4' _ _]. rewrite (kept_all _ Nm) in C4. rewrite (kept_all _ N) in C4'. rewrite (ser_trailers _ Ok) in Tr. apply sim_nil in Tr.
  split; [|split; [exact M|split; [exact T|congruence]]]. repeat split; congruence.
Qed.

Lemma plain_kept r : plain (kept_fields r) = plain (ngx_fields r).
Proof. unfold plain, kept_fields, ngx_fields. rewrite !filter_app. repeat f_equal. Qed.
Lemma fin_full m co fs b cl : hfull (fin_view m co fs b cl) /\ hmeth (fin_view m co fs b cl) /\ hfinal (fin_view m co fs b cl) = true.
Proof. repeat split; try discriminate; intros Q; try discriminate Q; discriminate. Qed.
Lemma mid_full m : hfull (mid_view m) /\ hmeth (mid_view m) /\ hfinal (mid_view m) = false.
Proof. repeat split; try discriminate; intros Q; try discriminate Q; discriminate. Qed.
Lemma full_q x : qfull x -> hfull (HQ x).
Proof. intros (A & B & D & E & F & G). split; [discriminate|]. split; [exact A|]. split; [exact D|]. split; [exact E|]. split; [exact F|]. split; [intros _; exact (conj B G)|intros N; destruct (N eq_refl)]. Qed.
Lemma q_ok a b : qok a b -> hok (HQ a) (HQ b).
Proof. intros (M & T & F & D & Tr & Q). split; [apply agree_eq|]. split; [exact M|]. split; [intros x y X Y; apply SFinal.tok_u_of_eq; exact (T x y X Y)|]. split; [exact F|]. split; [exact D|]. split; [exact Tr|]. split; [exact Q|]. repeat split; intros x y X; discriminate X. Qed.

Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).

(** ** The two sides of the theorem *)
(** What the state is like from outside: the client, and that nginx did not
    refuse the request at hand. *)
Record Env (e : est K) : Prop := mkEnv { en_scene : Scene K cap B qs us (gof K e); en_dom : Forall (Dom cx) qs }.
(** Equal numbers of requests, and a final response for each number. *)
Definition Settled (e : est K) : Prop :=
  length (j_lives (nj K e)) = length (hlog K e) /\ forall k, k < length (hlog K e) -> exists x, In x (l_R (h_l K e)) /\ ev_fin x = true /\ ev_no x = k.

Section STATE.
Variable e : est K.
Hypotheses (Rn : Run e) (En : Env e).
Local Abbreviation g := (gof K e).
Local Abbreviation log := (hlog K e).
Local Abbreviation ts := (map HC.text log).
Local Abbreviation os := (msgs K qs g).
Local Abbreviation N := (length log).
Local Abbreviation j := (nj K e).
Local Abbreviation lives := (j_lives j).
Local Abbreviation R := (l_R (h_l K e)).
Local Abbreviation E := (put 0 (x_e (h_n K e))).
Local Abbreviation sent := (length (sent_of K (h_s K e))).

(** *** What the parts give *)
Record Parts (aa : list request) (n : num) : Prop := mkParts {
  pa_log : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e) n;
  pa_os : Forall2 (fun o a => exists c, ReqOctets strict o a c) os aa;
  pa_len : length os = N;
  pa_msg : forall k x, nth_error log k = Some x -> exists a, nth_error aa k = Some a /\ meth_of (snd x) = req_method a /\ bytes_eqb (req_method a) s_CONNECT = false;
  pa_whole : forall k x, nth_error log k = Some x -> nth_error os k = Some (whole_text (body_now K qs (h_s K e)) x);
  pa_got : exists z, enc (concat os) = j_got j ++ z;
  pa_ne : Forall (fun t : bytes => t <> []) ts;
  pa_bound : length (j_got j) <= sent /\ sent <= length (concat ts);
  pa_last : forall k x, nth_error log k = Some x -> hx_eom (snd x) = true \/ S k = N /\ exists rest, rest <> [] /\ whole_text (body_now K qs (h_s K e)) x = HC.text x ++ rest;
  pa_made : forall k x, nth_error log k = Some x -> hx_eom (snd x) = true -> exists q a c, In q qs /\ ser_ok q = true /\ ReqOctets strict (HC.text x) a c /\ ser_ok a = true /\ FwdMore q a }.
Lemma parts : exists aa n, Parts aa n.
Proof.
  destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn) as (Od & _). pose proof Od as [H1 H2 H3 H4 H5 _]. destruct (proj1 (nlog_any _ _ _ _ _ _ _) H1) as (n & Nl). destruct En as [[S1 S2 S3 S4 S5 S6 S7 S8 S9] _].
  assert (Wr : exists z, had K B (g_s K g) ++ z = xs (map H1Ser.ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 S3) as (z & X); exists z; rewrite xs_app in X; symmetry; exact X). destruct Wr as (z & Wr).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 n Nl S7) as (aa & Oa & (y & Ey) & Each).
  destruct (texts_now K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 S7) as (Ne & (y' & Ey') & La).
  exists aa, n. split.
  - exact Nl.
  - exact Oa.
  - unfold msgs. apply length_map.
  - intros k x Ek. destruct (Each _ _ Ek) as (i & q & o & a & _ & _ & _ & Ea & [_ _ Me Nc]). exists a. auto.
  - intros k x Ek. exact (map_nth_error _ _ _ Ek).
  - exact (put_there K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0 qs g Od y Ey).
  - rewrite Forall_map. exact Ne.
  - cbn [gof g_r g_s g_n] in *. destruct H4 as (z1 & H4), H5 as (z2 & H5). destruct (sent_order _ _ _ _ _ _ _ H1) as (Ord & _). split.
    + rewrite H4, length_app. apply (f_equal (@length _)) in H5. rewrite len_enc, length_app in H5. unfold nj, x_j. lia.
    + change (map HC.text (hlog K e)) with (map HC.text (HB.b_log (p_back (p_of K (h_s K e))))). rewrite Ey', Ord. unfold sent_of. rewrite !length_app. lia.
  - exact La.
  - intros k x Ek Em. destruct (made_whole K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 n k x Nl Ek Em) as (i & q & a & c & _ & Eq & Ok & U & Oa' & Mo & _). exists q, a, c. split; [exact (nth_error_In _ _ Eq)|auto].
Qed.
Variables (aa : list request) (n : num).
Hypothesis Pa : Parts aa n.
Lemma ngx_run : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (h_n K e)) (x_e (h_n K e)).
Proof. exact (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn))). Qed.
Lemma going : NgxPartial.Going j. Proof. exact (sc_going _ _ _ _ _ _ (en_scene _ En)). Qed.
Lemma short : NgxHF.Short (concat os). Proof. exact (sc_short _ _ _ _ _ _ (en_scene _ En)). Qed.

(** *** The places in the texts so far are those in the whole texts *)
Lemma early_eom k x : nth_error log k = Some x -> S k < N -> hx_eom (snd x) = true.
Proof. intros Ek L. destruct (pa_last _ _ Pa k x Ek) as [Q|(Q & _)]; [exact Q|lia]. Qed.
Lemma same_text k x : nth_error log k = Some x -> hx_eom (snd x) = true -> nth_error ts k = nth_error os k.
Proof. intros Ek Em. rewrite (pa_whole _ _ Pa k x Ek), (map_nth_error HC.text _ _ Ek). unfold whole_text. rewrite Em. reflexivity. Qed.
Lemma same_xlen m : (forall k x, k < m -> nth_error log k = Some x -> hx_eom (snd x) = true) -> xlen m ts = xlen m os.
Proof.
  intros H. unfold xlen. f_equal. f_equal. apply firstn_same. intros k L. destruct (nth_error log k) as [x|] eqn:Ek; [exact (same_text k x Ek (H k x L Ek))|].
  apply nth_error_None in Ek. rewrite (proj2 (nth_error_None _ _)) by (rewrite length_map; exact Ek). symmetry. apply nth_error_None. rewrite (pa_len _ _ Pa). exact Ek.
Qed.
Lemma got_whole k x : nth_error log k = Some x -> snd (place os k) <= length (j_got j) -> hx_eom (snd x) = true.
Proof.
  intros Ek L. destruct (pa_last _ _ Pa k x Ek) as [Q|(Q & rest & Nr & Wt)]; [exact Q|]. exfalso. destruct (pa_bound _ _ Pa) as (B1 & B2).
  assert (Lk : xlen k ts = xlen k os) by (apply same_xlen; intros m y Lm Em; apply (early_eom m y Em); lia).
  unfold place in L. cbn [snd] in L. rewrite (xlen_next _ _ _ (pa_whole _ _ Pa k x Ek)), Wt, length_app in L.
  assert (Lt : length (concat ts) = xlen k ts + length (HC.text x)) by (rewrite <- (xlen_next _ _ _ (map_nth_error HC.text _ _ Ek)), Q; symmetry; apply xlen_all; rewrite length_map; lia).
  destruct rest; [congruence|]. cbn [length] in L. lia.
Qed.
Lemma lives_in : length lives <= N.
Proof. destruct (pa_got _ _ Pa) as (z & Ew). rewrite <- (pa_len _ _ Pa). exact (lives_few on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z ngx_run Ew). Qed.
Lemma life_read k l : nth_error lives k = Some l -> exists x, nth_error log k = Some x /\ hx_eom (snd x) = true /\ life_at K0 l = place ts k /\ snd (place ts k) <= length (j_got j).
Proof.
  intros El. destruct (pa_got _ _ Pa) as (z & Ew). pose proof (nth_lt _ _ _ El) as Lk. pose proof lives_in as Li. destruct (nth_some log k ltac:(lia)) as (x & Ek).
  pose proof (life_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z ngx_run Ew k l El) as Pl.
  assert (Le : snd (place os k) <= length (j_got j)) by exact (life_got on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z ngx_run Ew k l El).
  pose proof (got_whole k x Ek Le) as Em. assert (Sm : forall m, m <= S k -> xlen m ts = xlen m os).
  { intros m Lm. apply same_xlen. intros k' y L' Ey. destruct (Nat.eq_dec k' k) as [->|Ne]; [congruence|]. apply (early_eom k' y Ey). pose proof (nth_lt _ _ _ Ek). lia. }
  exists x. split; [exact Ek|]. split; [exact Em|]. rewrite Pl. unfold place in *. rewrite !Sm by lia. split; [reflexivity|exact Le].
Qed.
Lemma sent_all k x : nth_error log k = Some x -> hx_eom (snd x) = true -> snd (place ts k) <= length (j_got j) -> sent_whole log sent k = true.
Proof. intros Ek Em L. unfold sent_whole. rewrite Ek, Em. cbn [andb]. apply Nat.leb_le. pose proof (proj1 (pa_bound _ _ Pa)). lia. Qed.
Lemma part_read s : NgxPartial.ngx_ip j = Some s -> length lives < N /\ fst s = fst (place ts (length lives)) /\ fst s < snd s /\ snd s <= snd (place ts (length lives)).
Proof.
  intros Ip. destruct (pa_got _ _ Pa) as (z & Ew). assert (Q : length lives < length os /\ fst s = fst (place os (length lives)) /\ fst s < snd s /\ snd s <= snd (place os (length lives)) /\ snd s <= length (j_got j)) by exact (ip_place on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z ngx_run Ew going s Ip).
  destruct Q as (L & F & P1 & P2 & P3). rewrite (pa_len _ _ Pa) in L.
  set (k := length lives) in *. destruct (nth_some log k L) as (x & Ek).
  assert (Sk : xlen k ts = xlen k os) by (apply same_xlen; intros m y Lm Em; apply (early_eom m y Em); lia). split; [exact L|]. unfold place in *. cbn [fst snd] in *. split; [congruence|]. split; [exact P1|].
  destruct (pa_last _ _ Pa k x Ek) as [Em|(Q & _)].
  - rewrite (same_xlen (S k)); [exact P2|]. intros m y Lm Ey. destruct (Nat.eq_dec m k) as [->|]; [congruence|]. apply (early_eom m y Ey). lia.
  - rewrite xlen_all by (rewrite length_map; lia). destruct (pa_bound _ _ Pa). lia.
Qed.

(** *** The events of the two sides *)
Lemma ans_text m te x : nth_error (x_e (h_n K e)) m = Some te -> nth_error log (t_no te) = Some x -> if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd x)) r /\ bytes_eqb (meth_of (snd x)) s_CONNECT = false else t_txt te = s100.
Proof.
  intros Em Ek. destruct (pa_got _ _ Pa) as (z & Ew). destruct (pa_msg _ _ Pa _ _ Ek) as (a & Ea & Me & Nc).
  pose proof (answers_message on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z m te a ngx_run Ew going Em Ea) as A.
  destruct (t_fin te); [|exact A]. destruct A as ((r & Ok & Et) & _). exists r. rewrite Me. auto.
Qed.
Lemma mid_text m te : nth_error (x_e (h_n K e)) m = Some te -> t_fin te = false -> t_txt te = s100.
Proof. exact (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ m te ngx_run). Qed.
Lemma ev_counts : TCounted (x_e (h_n K e)). Proof. exact (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ ngx_run). Qed.
Lemma low_read r : In r R -> ev_no r < N.
Proof. intros I. destruct (read_places _ _ _ _ _ _ _ _ (pa_log _ _ Pa)) as (_ & _ & _ & _ & Low). destruct (forwarded _ _ _ _ _ _ _ _ (pa_log _ _ Pa)) as (Ln & _). change N with (length (HB.b_log (p_back (p_of K (h_s K e))))). rewrite <- Ln. exact (Low r I). Qed.
Lemma matches : R = firstn (length R) E /\ forall m r, nth_error R m = Some r -> exists te, nth_error (x_e (h_n K e)) m = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (p_of K (h_s K e))) (ev_at r) = t_txt te.
Proof.
  destruct (read_places _ _ _ _ _ _ _ _ (pa_log _ _ Pa)) as (Rr & Lp & CoR & _). destruct (early_octets _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ ngx_run) as (z3 & W3).
  pose proof (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn))) as (zw & W6). cbn [gof g_s g_n] in W6.
  assert (Wire : NgxInterim.texts (x_e (h_n K e)) = p_in (p_of K (h_s K e)) ++ (zw ++ z3)) by (rewrite W3, W6, <- app_assoc; reflexivity).
  split; [refine (matched (p_of K (h_s K e)) R (x_e (h_n K e)) _ Wire Rr Lp CoR ev_counts low_read (fun m r => read_text _ _ _ _ _ _ _ _ m r (pa_log _ _ Pa)) mid_text _)|refine (same_event (p_of K (h_s K e)) R (x_e (h_n K e)) _ Wire Rr Lp CoR ev_counts low_read (fun m r => read_text _ _ _ _ _ _ _ _ m r (pa_log _ _ Pa)) mid_text _)];
    intros m te x Em Fe Ek; pose proof (ans_text m te x Em Ek) as A; rewrite Fe in A; exact A.
Qed.
Lemma ev_nos x : In x E -> ev_no x < length lives \/ ev_no x = length lives /\ NgxPartial.ngx_ip j <> None.
Proof.
  intros I. apply In_nth_error in I as (m & I). destruct (put_back _ _ _ _ I) as (te & Em & ->). cbn [ev_no]. destruct (pa_got _ _ Pa) as (z & Ew).
  exact (answered on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z ngx_run Ew going te (nth_error_In _ _ Em)).
Qed.
Lemma ev_run : exists z, HapRelay.Run 0 (map ev_at E) z.
Proof.
  eexists. apply put_run. intros te I. apply In_nth_error in I as (m & Em). destruct (t_fin te) eqn:Fe; [|rewrite (mid_text m te Em Fe); discriminate].
  destruct (attributed _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ m te ngx_run Em Fe) as [(b & l & d & r & _ & _ & _ & Et & _)|(_ & _ & o & m0 & r & _ & _ & _ & _ & _ & _ & Et)]; rewrite Et; apply text_ne.
Qed.
(** The message with the number of an event. *)
Lemma ev_message m te : nth_error (x_e (h_n K e)) m = Some te -> exists x a, nth_error log (t_no te) = Some x /\ nth_error aa (t_no te) = Some a /\ meth_of (snd x) = req_method a /\ bytes_eqb (req_method a) s_CONNECT = false /\
  (exists m0, of_object j (t_no te) m0) /\ forall m0, of_object j (t_no te) m0 -> m0 = req_method a.
Proof.
  intros Em. pose proof (ev_nos _ (nth_error_In _ _ (put_nth _ 0 _ _ Em))) as Nn. cbn [ev_no] in Nn. assert (L : t_no te < N) by (destruct Nn as [L|(-> & Ip)]; [pose proof lives_in; lia|destruct (NgxPartial.ngx_ip j) as [s|] eqn:Q; [exact (proj1 (part_read s Q))|congruence]]).
  destruct (nth_some log _ L) as (x & Ek). destruct (pa_msg _ _ Pa _ _ Ek) as (a & Ea & Me & Nc). destruct (pa_got _ _ Pa) as (z & Ew).
  destruct (number_method on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa (pa_os _ _ Pa) short _ _ z ngx_run Ew going (t_no te) a (taken_number _ _ _ _ _ _ _ _ _ _ _ _ te ngx_run (nth_error_In _ _ Em)) Ea) as (M1 & M2).
  exists x, a. auto 8.
Qed.

(** *** The requests *)
Lemma life_view k l : nth_error lives k = Some l -> exists x a c d q, nth_error log k = Some x /\ hx_eom (snd x) = true /\ In q qs /\ FwdMore q a /\ ser_ok q = true /\ ReqOctets strict (HC.text x) a c /\ NgxJoint.Held (l_end l) d /\
  forall a' c' d', ReqOctets strict (HC.text x) a' c' -> NgxJoint.Held (l_end l) d' ->
    (req_method d' = req_method a' /\ req_target d' = req_target a' /\ req_fields d' = req_fields a' /\ req_body d' = req_body a' /\ req_trailers d' = req_trailers a') /\ req_method a' = req_method a /\ req_target a' = req_target a /\ req_fields a' = req_fields a.
Proof.
  intros El. destruct (life_read k l El) as (x & Ek & Em & _ & _). destruct (pa_made _ _ Pa k x Ek Em) as (q & a & c & Iq & Ok & U & Oa & Mo). destruct (pa_got _ _ Pa) as (z & Ew).
  assert (Eo : nth_error os k = Some (HC.text x)) by (rewrite <- (same_text k x Ek Em); exact (map_nth_error _ _ _ Ek)).
  assert (Co : forall a1 c1, ReqOctets strict (HC.text x) a1 c1 -> exists d, NgxJoint.Held (l_end l) d /\ NgxHF.Corresponds a1 d).
  { intros a1 c1 U1. destruct (put_at _ _ _ (pa_os _ _ Pa) k _ a1 Eo (ex_intro _ c1 U1)) as (aa1 & Os1 & Ea1).
    exact (life_holds on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf os aa1 Os1 short _ _ z ngx_run Ew k l a1 El Ea1). }
  destruct (Co a c U) as (d & H & Cd). exists x, a, c, d, q. do 7 (split; [assumption|]). intros a' c' d' U' H'. destruct (Co a' c' U') as (d1 & H1 & C1). rewrite (held_one _ _ _ H1 H') in C1. rewrite (held_one _ _ _ H H') in Cd.
  refine (text_request _ a' c' a c d' U' U Oa _ C1 Cd). apply forallb_forall. exact (sent_names cx q a (proj1 (Forall_forall _ _) (en_dom _ En) q Iq) Ok Oa Mo).
Qed.
Lemma ident_all q a b : In q qs -> FwdMore q a -> req_method b = req_method a -> req_target b = req_target a -> req_fields b = req_fields a -> SNTarget.IdentT cx (fview_of b).
Proof.
  intros Iq [Co _ _ _ _] M T F. apply (ident_same cx q b); [rewrite M; exact (HapForward.fc_method _ _ Co)|rewrite T; exact (HapForward.fc_target _ _ Co)| |exact (dm_target _ _ (proj1 (Forall_forall _ _) (en_dom _ En) q Iq))].
  rewrite F. apply (HapForward.corr_values _ _ _ Co), HapRules.kept_name; [reflexivity|vm_compute; intuition discriminate].
Qed.

(** *** The views of the two sides *)
Section VIEWS.
Variable v : views.
Hypothesis Vw : Views K cx K0 e v.
Lemma req_views k l : nth_error lives k = Some l -> hok (HQ (v_wr v k)) (HQ (v_rd v k)) /\ hfull (HQ (v_wr v k)) /\ hfull (HQ (v_rd v k)).
Proof.
  intros El. destruct (life_view k l El) as (x & a & c & d & q & Ek & Em & Iq & Mo & _ & _ & _ & Un). pose proof (vw_wr _ _ _ _ _ Vw k x Ek) as W. rewrite Em in W. destruct W as (a' & c' & U' & ->). destruct (vw_rd _ _ _ _ _ Vw k l El) as (d' & H' & ->).
  destruct (life_read k l El) as (x1 & _ & _ & Pl & _). rewrite Pl. destruct (Un a' c' d' U' H') as ((D1 & D2 & D3 & D4 & D5) & A1 & A2 & A3). split; [|split].
  - apply q_ok. exact (qok_same cx _ a' d' D1 D2 D3 D4 D5).
  - apply full_q, ident_view. exact (ident_all q a a' Iq Mo A1 A2 A3).
  - apply full_q, ident_view. apply (ident_all q a d' Iq Mo); congruence.
Qed.
Lemma ans_views m te : nth_error (x_e (h_n K e)) m = Some te -> hfull (v_ans v m) /\ hmeth (v_ans v m).
Proof. intros Em. destruct (vw_ans _ _ _ _ _ Vw m te Em) as (m0 & _ & A). destruct (t_fin te); [destruct A as (r & _ & _ & ->); split; apply fin_full|destruct A as (_ & ->); split; apply mid_full]. Qed.
Lemma got_views m r : nth_error R m = Some r -> hok (v_ans v m) (v_got v m) /\ hfull (v_got v m) /\ hmeth (v_got v m) /\ hfinal (v_got v m) = ev_fin r.
Proof.
  intros Er. destruct (proj2 matches m r Er) as (te & Em & Nn & Fe & Tx). destruct (vw_ans _ _ _ _ _ Vw m te Em) as (m0 & Ob & A). destruct (vw_got _ _ _ _ _ Vw m r Er) as (x & Ek & G). cbv zeta in G. rewrite Nn in Ek. rewrite Tx, Fe in G. rewrite Fe.
  destruct (ev_message m te Em) as (x1 & a & Ek1 & Ea & Me & Nc & _ & M). rewrite Ek in Ek1. injection Ek1 as <-. rewrite (M _ Ob) in A. rewrite Me in G. destruct (t_fin te).
  - destruct A as (r0 & Ok & Et & ->), G as (r1 & Rd & ->). rewrite Et in Rd. destruct (reads1_same _ _ _ _ _ _ _ _ _ Rd (ngx_reads true _ r0 [] Ok Nc) eq_refl) as (_ & _ & ->). cbn [value_of rp_code rp_fields rp_body rp_close]. rewrite plain_kept.
    split; [exact (hok_refl _)|]. destruct (fin_full (req_method a) (nr_code r0) (plain (ngx_fields r0)) (ngx_body (req_method a) r0) (negb (nr_keep r0))) as (F1 & F2 & F3). auto.
  - destruct A as (_ & ->), G as (why & _ & ->). split; [exact (hok_refl _)|]. destruct (mid_full (req_method a)) as (F1 & F2 & F3). auto.
Qed.

(** *** IV871 to IV877 *)
Theorem fits : Fits log sent R (map (life_at K0) lives) (NgxPartial.ngx_ip j) E v.
Proof.
  split.
  - exact (pa_ne _ _ Pa).
  - rewrite length_map. exact lives_in.
  - intros k s Q. rewrite nth_error_map in Q. destruct (nth_error lives k) as [l|] eqn:El; [|discriminate Q]. injection Q as <-. destruct (life_read k l El) as (x & Ek & Em & Pl & Le). split; [exact Pl|exact (sent_all k x Ek Em Le)].
  - rewrite length_map. exact part_read.
  - exact ev_run.
  - exact (put_counted _ 0 ev_counts).
  - exact (proj1 matches).
  - rewrite length_map. exact ev_nos.
  - rewrite length_map. intros k L. destruct (nth_some lives k L) as (l & El). exact (proj1 (req_views k l El)).
  - intros m L. destruct (nth_some R m L) as (r & Er). exact (proj1 (got_views m r Er)).
  - intros m r Er. exact (proj2 (proj2 (proj2 (got_views m r Er)))).
Qed.
Theorem state_quiet wc : HWF (seen K K0 true wc e v) /\ ~ HConflict0 (seen K K0 true wc e v).
Proof. split; [exact (fits_wf _ _ _ _ _ _ _ _ _ fits)|exact (fits_quiet _ _ _ _ _ _ _ _ _ fits)]. Qed.
Theorem state_safe : Settled e -> HSafe (seen K K0 true true e v).
Proof.
  intros (Ln & An). refine (fits_safe _ _ _ _ _ _ _ _ _ fits eq_refl _ _ _ _).
  - rewrite length_map. exact Ln.
  - intros k L. apply fin_is. exact (An k L).
  - intros k L. rewrite <- Ln in L. destruct (nth_some lives k L) as (l & El). exact (proj2 (req_views k l El)).
  - intros m. split; intros L.
    + rewrite put_len in L. destruct (nth_some _ m L) as (te & Em). exact (ans_views m te Em).
    + destruct (nth_some R m L) as (r & Er). destruct (got_views m r Er) as (_ & F1 & F2 & _). auto.
Qed.
Theorem state_only : HSafe (seen K K0 true true e v) -> Settled e.
Proof.
  intros S. destruct (safe_only log sent R (map (life_at K0) lives) (NgxPartial.ngx_ip j) (j_over j) E true v ltac:(rewrite length_map; exact lives_in) S) as (_ & Ln & An). rewrite length_map in Ln.
  split; [exact Ln|]. intros k L. apply fin_is. exact (An k L).
Qed.
End VIEWS.
(** *** The views exist (IV870, IV880) *)
Theorem state_views : exists v, Views K cx K0 e v.
Proof.
  destruct (choose XOneH1Hist.qnone (fun k x y => if hx_eom (snd x) then exists a c, ReqOctets strict (HC.text x) a c /\ y = qv_of cx (place ts k) a else y = XOneH1Hist.qnone) log) as (f1 & F1).
  { intros k x Ek. destruct (hx_eom (snd x)) eqn:Em; [|eauto]. destruct (pa_made _ _ Pa k x Ek Em) as (q & a & c & _ & _ & U & _). eauto. }
  destruct (choose XOneH1Hist.qnone (fun _ l y => exists d, NgxJoint.Held (l_end l) d /\ y = qv_of cx (life_at K0 l) d) lives) as (f2 & F2).
  { intros k l El. destruct (life_view k l El) as (_ & _ & _ & d & _ & _ & _ & _ & _ & _ & _ & H & _). eauto. }
  destruct (choose (mid_view []) (fun _ x y => exists m, of_object j (t_no x) m /\ if t_fin x then exists r, nresp_ok r /\ t_txt x = ngx_text m r /\ y = fin_view m (nr_code r) (plain (ngx_fields r)) (ngx_body m r) (negb (nr_keep r)) else t_txt x = s100 /\ y = mid_view m) (x_e (h_n K e))) as (f3 & F3).
  { intros m te Em. destruct (ev_message m te Em) as (x & a & Ek & _ & Me & _ & (m0 & Ob) & M). pose proof (ans_text m te x Em Ek) as A. rewrite Me, <- (M m0 Ob) in A. destruct (t_fin te).
    - destruct A as (r & Ok & Et & _). eexists. exists m0. split; [exact Ob|]. exists r. auto.
    - eexists. exists m0. split; [exact Ob|]. split; [exact A|reflexivity]. }
  destruct (choose (mid_view []) (fun _ x y => exists g0, nth_error log (ev_no x) = Some g0 /\ let m := meth_of (snd g0) in let t := at_place (p_in (p_of K (h_s K e))) (ev_at x) in
    if ev_fin x then exists r, Reads1 true m t [] r /\ y = fin_view m (rp_code r) (plain (rp_fields r)) (rp_body r) (rp_close r) else exists why, Reads100 t [] why /\ y = mid_view m) R) as (f4 & F4).
  { intros m r Er. destruct (proj2 matches m r Er) as (te & Em & Nn & Fe & Tx). destruct (ev_message m te Em) as (x & a & Ek & _). pose proof (ans_text m te x Em Ek) as A. rewrite <- Nn in Ek. cbv zeta. rewrite Fe, Tx. destruct (t_fin te).
    - destruct A as (r0 & Ok & Et & Nc). eexists. exists x. split; [exact Ek|]. exists (value_of (meth_of (snd x)) r0). split; [rewrite Et; exact (ngx_reads true _ r0 [] Ok Nc)|reflexivity].
    - eexists. exists x. split; [exact Ek|]. eexists. split; [rewrite A; exact (reads_s100 [])|reflexivity]. }
  exists (Vs f1 f2 f3 f4). split; assumption.
Qed.
(** *** What a settled state is like *)
Theorem state_settled : Settled e -> NgxPartial.ngx_ip j = None /\ R = E /\ (forall k x, nth_error log k = Some x -> hx_eom (snd x) = true /\ snd (place ts k) <= length (j_got j)) /\ sent = length (concat ts).
Proof.
  intros (Ln & An). destruct state_views as (v & Vw). pose proof (fits v Vw) as F. assert (Ln' : length (map (life_at K0) lives) = N) by (rewrite length_map; exact Ln). assert (An' : forall k, k < N -> fin_of k R = true) by (intros k L; apply fin_is; exact (An k L)).
  assert (W : forall k x, nth_error log k = Some x -> hx_eom (snd x) = true /\ snd (place ts k) <= length (j_got j)).
  { intros k x Ek. pose proof (nth_lt _ _ _ Ek) as L. rewrite <- Ln in L. destruct (nth_some lives k L) as (l & El). destruct (life_read k l El) as (x1 & Ek1 & Em & _ & Le). split; [congruence|exact Le]. }
  split; [exact (no_part _ _ _ _ _ _ _ F Ln')|]. split; [rewrite (proj1 matches), (all_read _ _ _ _ _ _ _ F Ln' An'); apply List.firstn_all|]. split; [exact W|].
  destruct (pa_bound _ _ Pa) as (B1 & B2). apply Nat.le_antisymm; [exact B2|]. destruct (Nat.eq_dec N 0) as [Z|Z].
  - destruct log; [cbn; lia|discriminate Z].
  - destruct (nth_some log (N - 1) ltac:(lia)) as (x & Ek). pose proof (proj2 (W _ _ Ek)) as Le. unfold place in Le. cbn [snd] in Le. rewrite xlen_all in Le by (rewrite length_map; lia). lia.
Qed.

End STATE.

(** ** The theorems *)
(** IV878: never a violation, whatever is on its way, and also when the list
    of messages is said to be complete. *)
Theorem never_viol e v wc : Run e -> Env e -> Views K cx K0 e v -> ~ HViol (seen K K0 true wc e v).
Proof. intros Rn En Vw (_ & Q & _). destruct (parts e Rn En) as (aa & n & Pa). exact (proj2 (state_quiet e Rn En aa n Pa v Vw wc) Q). Qed.
(** IV879 *)
Theorem settled_safe e v : Run e -> Env e -> Views K cx K0 e v -> Settled e -> HSafe (seen K K0 true true e v).
Proof. intros Rn En Vw St. destruct (parts e Rn En) as (aa & n & Pa). exact (state_safe e Rn En aa n Pa v Vw St). Qed.
(** Not only enough: a state that is not settled is not safe.  With the views
    that the state has, the verdict is that of [Settled]. *)
Theorem safe_iff e v : Run e -> Env e -> Views K cx K0 e v -> (HSafe (seen K K0 true true e v) <-> Settled e).
Proof. intros Rn En Vw. destruct (parts e Rn En) as (aa & n & Pa). split; [exact (state_only e Rn En aa n Pa v)|exact (state_safe e Rn En aa n Pa v Vw)]. Qed.
(** So in the domain an observation is safe, or it is a gap. *)
Corollary two_verdicts e v : Run e -> Env e -> Views K cx K0 e v -> (Settled e /\ HSafe (seen K K0 true true e v)) \/ (~ Settled e /\ HGap (seen K K0 true true e v)).
Proof.
  intros Rn En Vw. pose proof (safe_iff e v Rn En Vw) as I. destruct (parts e Rn En) as (aa & n & Pa). destruct (state_quiet e Rn En aa n Pa v Vw true) as (Wf & Q).
  assert (D : {Settled e} + {~ Settled e}).
  { unfold Settled. destruct (Nat.eq_dec (length (j_lives (nj K e))) (length (hlog K e))) as [Ln|Ln]; [|right; intros (X & _); exact (Ln X)].
    destruct (forallb (fun k => fin_of k (l_R (h_l K e))) (seq 0 (length (hlog K e)))) eqn:F.
    - left. split; [exact Ln|]. intros k L. rewrite forallb_forall in F. apply fin_is. apply F. apply in_seq. lia.
    - right. intros (_ & X). apply not_true_iff_false in F. apply F. apply forallb_forall. intros k Ik. apply in_seq in Ik. apply fin_is. apply X. lia. }
  assert (Nc : ~ HConflict (seen K K0 true true e v)) by (intros (X & _); exact (Q X)). destruct D as [St|Ns]; [left; tauto|right]. split; [exact Ns|]. split; [exact Wf|]. split; [exact Nc|]. intros Cm. apply Ns, I. split; [exact Wf|]. split; assumption.
Qed.
(** Nothing is half read, half sent or half answered in a settled state, and
    each body was taken to its end, by a handler or by the reader that
    discards. *)
Theorem settled_means e : Run e -> Env e -> Settled e ->
  (* no request is being read: what nginx has of the next one is no octet *)
  NgxPartial.ngx_ip (nj K e) = None /\
  (* every response of nginx was read by HAProxy *)
  l_R (h_l K e) = put 0 (x_e (h_n K e)) /\
  (* every message is whole, and nginx has all of it *)
  (forall k x, nth_error (hlog K e) k = Some x -> hx_eom (snd x) = true /\ snd (place (map HC.text (hlog K e)) k) <= length (j_got (nj K e))) /\
  length (sent_of K (h_s K e)) = length (concat (map HC.text (hlog K e))) /\
  (* every octet of a body was taken for its request, in one way *)
  (forall n l, nth_error (j_lives (nj K e)) n = Some l -> exists h, forall q, (stands (l_at l) <= q < body_end (l_at l))%Z -> Took K0 (h_n K e) h n (base K0 (l_tb l) (l_beg l) + q)%Z).
Proof.
  intros Rn En St. destruct (parts e Rn En) as (aa & n & Pa). destruct (state_settled e Rn En aa n Pa St) as (A1 & A2 & A3 & A4). do 4 (split; [assumption|]).
  destruct (taken_was K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 IRm BRm BRi CRm Xf e Rn) as (T & _). intros m l El. destruct (T m l El) as (h & H). exists h. intros q Q. exact (proj1 (H q Q)).
Qed.
(** IV876: and each response that HAProxy wrote to the client is for the
    request that its message was made from, and that nginx answered. *)
Theorem settled_whose e v : Run e -> Env e -> Views K cx K0 e v -> Settled e -> HSafe (seen K K0 true true e v) /\
  exists n, nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e) n /\
  forall p x m, nth_error (l_W (h_l K e)) p = Some (x, Some m) -> exists k, Forwarded K qs (gof K e) n (ev_no x) k /\ GeneratedFor K K0 qs (gof K e) m k /\ DeliveredFor K (gof K e) x m (ev_no x).
Proof.
  intros Rn En Vw St. split; [exact (settled_safe e v Rn En Vw St)|]. destruct (parts e Rn En) as (aa & n & Pa). exists n. split; [exact (pa_log _ _ _ Pa)|]. intros p x m Ep.
  exact (whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs us (gof K e) n p x m (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rn)) (pa_log _ _ _ Pa) (en_scene _ En) Ep).
Qed.
(** IV870, IV880 *)
Theorem views_there e : Run e -> Env e -> exists v, Views K cx K0 e v.
Proof. intros Rn En. destruct (parts e Rn En) as (aa & n & Pa). exact (state_views e Rn En aa n Pa). Qed.
End GEN.
