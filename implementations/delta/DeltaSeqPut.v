(** * IV1064, IV1065 (file DeltaSeqPut): the text on the server connection

    For any run of [DeltaSeqHap], any octets from the client and any number
    of requests, by length or chunked ([seq_inv], [seq_put]): what entered
    the output buffer of the server connection is a row of whole requests,
    one behind the other, and then a front part of one more.  If that one
    is by length, the front part is one of its whole text, whatever the
    octets are that are still to come.  If it is chunked, it is its header
    section and its body as far as they are written.

    So the message behind a chunked one begins at the octet behind the last
    one of that ([PutDone]): nothing of a request is left in the state of
    the connection when the next one takes it.  This is proved from the
    steps: [HTake] needs an idle connection, and idle it is only after
    [HapBack.keeps].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapFeed HapFeedOut HapFeedSrc HapWire.
From FvHttp Require HapReq.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap DeltaSeqMsg.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Local Abbreviation shape := HapFeed.shape.

(** A chunked request of which the header section can be written. *)
Definition Chunky (r : hrec) : Prop := forallb xfield_ok (hr_hdrs r) = true /\ Sound r /\ hl_m (hr_line r) <> s_CONNECT.
(** [part]: a chunked message as far as it is written; [z]: of its header
    section still to come. *)
Definition Part_of (p : phi) (r : hrec) (part z o d : bytes) (t : list field) (s : xst) : Prop :=
  Chunky r /\ crun XSize o d t s /\ part ++ z = chunk_head p r ++ o /\ (z <> [] -> o = [] /\ s = XSize).
Lemma chk_stuck p e h o c : is_chk h = true -> ~ wstep p e (w0, hx_blks h) o c.
Proof.
  unfold is_chk. intros F S. inversion S as [s m u v f bs s' P M E1 E2 E3| | | | | | | | |s b bs P Q E1 E2 E3]; subst; try discriminate;
    match goal with E : _ = hx_blks h |- _ => rewrite <- E in F end.
  - unfold make_reqline in M. rewrite F in M. destruct (_ || _) eqn:X; [discriminate M|]. cbn in X. destruct (sl_ver11 f); discriminate X.
  - destruct Q as [(n & v & -> & _)|(x & -> & _)]; discriminate F.
Qed.
Lemma map_snoc {A T : Type} (f : A -> T) l x : map f (l ++ [x]) = map f l ++ [f x]. Proof. apply map_app. Qed.
Lemma concat_snoc (l : list bytes) x : concat (l ++ [x]) = concat l ++ x. Proof. rewrite concat_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Section ANY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Behind := (Behind K C cap).
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Local Abbreviation Hstep := (hstep K Q kf cap).
Local Abbreviation cur c := (snd (c_at c)).
Local Abbreviation far := (HapFeed.so_far K).
Local Abbreviation len := (map (@length byte)).

(** The chunked request at hand is that of the message [h]. *)
Definition Chk_for (w : dst K) (h : htx) : Prop := Chk_at K w /\ exists l, d_line K w = Some l /\ hl_m l = HapProxy.meth_of h.
Lemma chk_for_step x v y h : Ds x v y -> Behind (snd x) -> Chk_for (snd x) h -> Chk_for (snd y) h.
Proof. intros S Bh (Ch & l & El & Em). split; [exact (chk_step K Kq C cap _ _ _ S Bh Ch)|]. exists l. split; [|exact Em]. rewrite (ke_line _ _ _ (const_step K Kq C cap _ _ _ S (proj1 Ch) Bh)). exact El. Qed.

(** [L]: the stream on the server connection is that of the client's
    request at hand; [w]: that request. *)
Inductive Put (L : Prop) (w : dst K) (b : bst) (c : option cw) (t : list bytes) : Prop :=
| PutLen sv T N H pre d : b_cur b = Some sv -> is_chk (s_h sv) = false -> Forall Okt T -> b_put b = concat T ++ s_put sv -> len t = len T ++ [length H + length d + N] ->
    HapFeed.Headed pre -> s_h sv = shape pre d (N =? 0) -> Msg (s_p sv) pre d N H -> (forall z, length z = N -> exists cs, Written (s_p sv) (shape pre (d ++ z) true) (s_put sv) cs /\ Cfg z (s_c sv) cs) ->
    (L -> far w = Some (s_h sv) /\ N = need K w) -> length (b_log b) = S (length T) -> Put L w b c t
| PutNew sv T : b_cur b = Some sv -> is_chk (s_h sv) = true -> s_c sv = (w0, hx_blks (s_h sv)) -> s_put sv = [] -> c = None -> Forall Okt T -> b_put b = concat T -> len t = len T -> (L -> Chk_for w (s_h sv)) -> length (b_log b) = S (length T) -> Put L w b c t
| PutOn sv T x : b_cur b = Some sv -> is_chk (s_h sv) = true -> s_c sv = (w0, hx_blks (s_h sv)) -> c = Some x -> cw_s x <> XDone -> Part_of (s_p sv) (cw_r x) (s_put sv) (cw_h x) (cw_o x) (cw_d x) (cw_t x) (cw_s x) ->
    Forall Okt T -> b_put b = concat T ++ s_put sv -> len t = len T -> (L -> Chk_for w (s_h sv)) -> length (b_log b) = S (length T) -> hl_m (hr_line (cw_r x)) = HapProxy.meth_of (s_h sv) -> Put L w b c t
| PutDone sv T k x : b_cur b = Some sv -> is_chk (s_h sv) = true -> s_c sv = (wdone k, []) -> c = Some x -> cw_s x = XDone -> Forall Okt (T ++ [s_put sv]) -> b_put b = concat T ++ s_put sv -> len t = len (T ++ [s_put sv]) -> (L -> Chk_for w (s_h sv)) -> length (b_log b) = S (length T) -> Okm (HapProxy.meth_of (s_h sv)) (s_put sv) -> Put L w b c t
| PutIdle T : b_cur b = None -> Forall Okt T -> b_put b = concat T -> len t = len T -> length (b_log b) = length T -> Put L w b c t
| PutOver T y : b_cur b = None -> b_ph b <> CIdle -> Forall Okt T -> concat T = b_put b ++ y -> len t = len T -> length (b_log b) = length T -> Put L w b c t
| PutCut T part : b_cur b = None -> b_ph b <> CIdle -> Forall Okt T -> b_put b = concat T ++ part -> (part = [] \/ exists p x, c = Some x /\ Part_of p (cw_r x) part (cw_h x) (cw_o x) (cw_d x) (cw_t x) (cw_s x) /\ cw_s x <> XDone) -> len t = len T -> length (b_log b) = S (length T) -> Put L w b c t.

Lemma put_less (L L' : Prop) w w' b c t : Put L w b c t -> (L' -> L) -> (L' -> forall h, far w = Some h -> far w' = Some h /\ need K w' = need K w) -> (L' -> forall h, Chk_for w h -> Chk_for w' h) -> Put L' w' b c t.
Proof.
  intros P I F G. destruct P.
  - eapply PutLen; eauto. intros X. match goal with Y : L -> _ |- _ => destruct (Y (I X)) as (E1 & E2) end. destruct (F X _ E1) as (E3 & E4). split; congruence.
  - eapply PutNew; eauto.
  - eapply PutOn; eauto.
  - eapply PutDone; eauto.
  - eapply PutIdle; eauto.
  - eapply PutOver; eauto.
  - eapply PutCut; eauto.
Qed.

(** *** The steps of the connection *)
Lemma put_back L w b c t v b' : bstep b v b' -> ~ attaches v -> Put L w b c t -> Put L w b' c t.
Proof.
  intros S N P. destruct S as [b p h Ph Cu Er|b s o k Cu Er Ph Sw|b x y Bu Nx Er Ph|b|b Er|b s Cu|b s r Cu|b Ph|b Ph Bu Er]; try (exfalso; exact (N I)).
  2,3,4,5,7,8: destruct P; [eapply PutLen|eapply PutNew|eapply PutOn|eapply PutDone|eapply PutIdle|eapply PutOver|eapply PutCut]; cbn [b_cur b_ph b_put]; eauto; try congruence; try apply closing_not; discriminate.
  - (* a piece *) destruct P as [sv T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-.
    + refine (PutLen _ _ _ _ _ (Strm (s_p s) (s_h s) k (s_put s ++ o)) T M H pre d _ E2 E3 _ E5 E6 E7 E8 _ E10 _); cbn [b_cur b_put s_h s_put s_p s_c b_log]; [reflexivity|rewrite E4, <- app_assoc; reflexivity| |exact E11].
      intros z L0. destruct (E9 z L0) as (cs & W1 & W2). rewrite E7 in Sw. cbn [shape hx_eom] in Sw. rewrite <- L0, <- nil_len in Sw. destruct (cfg_step _ _ _ _ _ _ Sw W2) as [(cs' & S1 & S2)|(-> & S2)]; [|exists cs; rewrite app_nil_r; auto].
      exists cs'. split; [|exact S2]. unfold Written in *. eapply WRS; eassumption.
    + rewrite E3 in Sw. destruct (chk_stuck _ _ _ _ _ E2 Sw).
    + rewrite E3 in Sw. destruct (chk_stuck _ _ _ _ _ E2 Sw).
    + rewrite E3 in Sw. inversion Sw.
  - (* the end of the stream *) destruct P as [sv T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-.
    + set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & Ot). destruct (E9 z Lz) as (cs & W1 & W2).
      assert (Ft : Forall Okt (T ++ [H ++ d ++ z])) by (apply Forall_app; split; [exact E3|]; constructor; [eexists; exact Ot|constructor]). assert (Lt : len t = len (T ++ [H ++ d ++ z])) by (rewrite map_snoc, !length_app, Lz, Nat.add_assoc; exact E5).
      destruct (keeps b s r) eqn:Kp.
      * unfold keeps in Kp. rewrite !andb_true_iff in Kp. destruct Kp as [[[[[_ Dn] _] _] _] _]. assert (Pd : w_ph (fst cs) = PDone) by (rewrite <- (cfg_state _ _ _ W2); destruct (w_ph (fst (s_c s))); try discriminate Dn; reflexivity).
        pose proof (run_done _ _ _ _ W1 Pd) as Bs. destruct cs as [w1 bs]. cbn [snd] in Bs. subst bs. pose proof (written_whole _ _ _ _ _ Tx W1) as Eo.
        assert (Ll : length (b_log b) = length (T ++ [H ++ d ++ z])) by (rewrite length_app, E11; cbn; lia). eapply PutIdle with (T := T ++ [H ++ d ++ z]); cbn [b_cur b_put b_log]; auto. rewrite concat_snoc, E4, Eo. reflexivity.
      * destruct (written_prefix _ _ _ _ _ Tx W1) as (r' & Er). assert (Ll : length (b_log b) = length (T ++ [H ++ d ++ z])) by (rewrite length_app, E11; cbn; lia). eapply PutOver with (T := T ++ [H ++ d ++ z]) (y := r'); cbn [b_cur b_put b_ph b_log]; auto; [apply closing_not|]. rewrite concat_snoc, E4, Er, app_assoc. reflexivity.
    + assert (Kp : keeps b s r = false) by (unfold keeps; rewrite E3; cbn; rewrite andb_false_r; reflexivity). rewrite Kp. refine (PutCut _ _ _ _ _ T [] _ _ _ _ _ _ _); cbn [b_cur b_put b_ph b_log]; auto; [apply closing_not|rewrite app_nil_r; exact E7].
    + assert (Kp : keeps b s r = false) by (unfold keeps; rewrite E3; cbn; rewrite andb_false_r; reflexivity). rewrite Kp. refine (PutCut _ _ _ _ _ T (s_put s) _ _ _ _ _ _ _); cbn [b_cur b_put b_ph b_log]; auto; [apply closing_not|]. right. exists (s_p s), x. auto.
    + eapply PutIdle with (T := T ++ [s_put s]); cbn [b_cur b_put b_log]; auto; [rewrite concat_snoc; exact E7|rewrite length_app, E10; cbn; lia].
Qed.
Lemma whole_len p pre d N H h b : HapFeed.Headed pre -> h = shape pre d (N =? 0) -> Msg p pre d N H -> (N <> 0 -> b = d ++ repeat x00 N) -> length (whole_text b (p, h)) = length H + length d + N.
Proof.
  intros F -> M Eb. unfold whole_text. cbn [snd fst]. change (hx_eom (shape pre d (N =? 0))) with (N =? 0). destruct (Nat.eqb_spec N 0) as [->|Nz].
  - destruct (M [] eq_refl) as (Tx & _). rewrite !app_nil_r in Tx. unfold text. cbn [fst snd]. rewrite Tx, length_app. lia.
  - rewrite (front_shape _ _ _ (proj1 F)), (Eb Nz). destruct (M _ (repeat_length x00 N)) as (Tx & _). unfold text. cbn [fst snd]. rewrite Tx, !length_app, repeat_length. lia.
Qed.
Lemma take_idle L w b c t p h b' : bstep b (EAttach p h) b' -> Put L w b c t -> exists T, Forall Okt T /\ b_put b = concat T /\ len t = len T /\ length (b_log b) = length T.
Proof. intros S P. inversion S; subst. destruct P; try congruence. exists T. auto. Qed.
Lemma put_take_chk L w b c t p h b' (L' : Prop) : bstep b (EAttach p h) b' -> Put L w b c t -> is_chk h = true -> (L' -> Chk_for w h) -> Put L' w b' None t.
Proof. intros S P F Lk. destruct (take_idle _ _ _ _ _ _ _ _ S P) as (T & A1 & A2 & A3 & A4). inversion S; subst. eapply PutNew; cbn [b_cur s_h s_c s_put b_put b_log]; eauto. rewrite length_app, A4. cbn. lia. Qed.
Lemma put_take_len L w b c t p h b' (L' : Prop) N u : bstep b (EAttach p h) b' -> Put L w b c t -> is_chk h = false -> Ready h N -> (forall H pre d, HapFeed.Headed pre -> h = shape pre d (N =? 0) -> Msg p pre d N H -> length u = length H + length d + N) ->
  (L' -> far w = Some h /\ N = need K w) -> Put L' w b' None (t ++ [u]).
Proof.
  intros S P F (pre & d & Hp & Eh & M) Lu Lk. destruct (take_idle _ _ _ _ _ _ _ _ S P) as (T & A1 & A2 & A3 & A4). inversion S; subst b'. destruct (M p) as (Hx & Mx). specialize (Lu Hx pre d Hp Eh Mx).
  refine (PutLen _ _ _ _ _ (Strm p h (w0, hx_blks h) []) T N Hx pre d _ F A1 _ _ Hp Eh Mx _ Lk _); cbn [b_cur b_put s_put s_p s_c b_log]; [reflexivity|rewrite app_nil_r; exact A2|rewrite map_snoc, A3, Lu; reflexivity| |rewrite length_app, A4; cbn; lia].
  intros z Lz. eexists. split; [constructor|]. rewrite Eh. exact (cfg_start z w0 pre d (proj1 Hp)).
Qed.
Lemma put_more (L : Prop) w w' b c t h h' x : Put L w b c t -> L -> far w = Some h -> far w' = Some h' -> b_cur b <> None -> x <> [] -> need K w = length x + need K w' ->
  (exists pre d, HapFeed.Headed pre /\ h = shape pre d false /\ h' = shape pre (d ++ x) (need K w' =? 0)) -> Put L w' (HapProxy.more_back h' x b) c t.
Proof.
  intros P l E E' Nc Nx Nd (pre & d & Hp & Eh & Eh'). destruct P as [sv T M H pre0 d0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv T y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv T k0 y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence.
  2,3,4: assert (Ca : Chk_at K w) by (first [exact (proj1 (E9 l))|exact (proj1 (E10 l))]); rewrite (chk_far K _ Ca) in E; discriminate E.
  destruct (E10 l) as (F1 & F2). rewrite E in F1. injection F1 as F1. rewrite <- F1, Eh in E7. destruct (shape_same _ _ _ _ _ _ Hp E6 E7) as (<- & <- & _). rewrite F2, Nd in *.
  refine (PutLen L w' (HapProxy.more_back h' x b) c t (HapProxy.more h' x sv) T (need K w') H pre (d ++ x) _ (far_len K _ _ E') E3 E4 _ Hp Eh' (msg_more _ _ _ _ _ _ E8) _ (fun _ => conj E' eq_refl) (eq_trans (HapFacts.last_len h' (b_log b)) E11)); cbn [HapProxy.more_back HapProxy.more b_cur s_p s_put s_c].
  - rewrite E1. reflexivity.
  - rewrite E5, length_app. do 2 f_equal. lia.
  - intros z Lz. destruct (E9 (x ++ z)) as (cs & W1 & W2); [rewrite length_app; lia|]. exists cs. rewrite <- app_assoc. split; [exact W1|]. destruct (s_c sv) as [ww bs]. exact (cfg_more x z ww bs cs Nx W2).
Qed.

(** *** The writer of a chunked request *)
Lemma chunky_at w l : Behind w -> Stands K w -> Chk_at K w -> d_line K w = Some l -> Chunky (HapFeed.rec_now K w l).
Proof.
  intros Bh (Ft & _) Ch El. pose proof Ch as (Ps & l' & El' & Dm). rewrite El in El'. injection El' as <-. destruct (chunk_good K C HR cap Hcap w l Bh Ps El Dm) as (G1 & _ & G3).
  split; [exact G1|]. split; [exact (chunk_sound K C HR cap Hcap w l Bh Ps El Dm (d_data K w) (Ft (or_intror Ch)))|exact G3].
Qed.
Section WRITER.
Variables (L : Prop) (w : dst K) (b : bst) (t : list bytes) (sv : strm).
Hypotheses (l : L) (Cu : b_cur b = Some sv) (Ck : is_chk (s_h sv) = true) (Ph : w_ph (fst (s_c sv)) = PReq).
Local Ltac open P := destruct P as [sv0 T M H pe0 de0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv0 T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv0 T y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv0 T ke y E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1|T y E1|T part E1]; try congruence; rewrite Cu in E1; injection E1 as <-; try congruence; try (rewrite E3 in Ph; discriminate Ph).
Lemma put_head0 r x z : Put L w b None t -> Chunky r -> (Chk_for w (s_h sv) -> hl_m (hr_line r) = HapProxy.meth_of (s_h sv)) -> chunk_head (s_p sv) r = x ++ z -> Put L w (put_in x (s_c sv) sv b) (Some (Cw r z [] [] [] XSize)) t.
Proof.
  intros P Ch Mh Eh. open P. refine (PutOn _ _ _ _ _ (Strm (s_p sv) (s_h sv) (s_c sv) (s_put sv ++ x)) T _ _ Ck E3 eq_refl _ _ E6 _ E8 E9 _ _); cbn [put_in b_cur b_put s_p s_put cw_s cw_r cw_h cw_o cw_d cw_t]; [reflexivity|discriminate| |rewrite E7, E4; reflexivity|exact E10|exact (Mh (E9 l))].
  rewrite E4. split; [exact Ch|]. split; [constructor|]. split; [rewrite app_nil_r; symmetry; exact Eh|auto].
Qed.
Lemma put_head r x z : x <> [] -> Put L w b (Some (Cw r (x ++ z) [] [] [] XSize)) t -> Put L w (put_in x (s_c sv) sv b) (Some (Cw r z [] [] [] XSize)) t.
Proof.
  intros Nx P. open P. injection E4 as <-. cbn [cw_s cw_r cw_h cw_o cw_d cw_t] in *. destruct E6 as (A1 & A2 & A3 & _).
  refine (PutOn _ _ _ _ _ (Strm (s_p sv) (s_h sv) (s_c sv) (s_put sv ++ x)) T _ _ Ck E3 eq_refl _ _ E7 _ E9 E10 _ _); cbn [put_in b_cur b_put s_p s_put cw_s cw_r cw_h cw_o cw_d cw_t]; [reflexivity|discriminate| |rewrite E8, app_assoc; reflexivity|exact E11|exact E12].
  split; [exact A1|]. split; [exact A2|]. split; [rewrite <- app_assoc; exact A3|auto].
Qed.
Lemma put_body r o0 d0 t0 q0 o d tl q : Put L w b (Some (Cw r [] o0 d0 t0 q0)) t -> cstep q0 o d tl q -> q <> XDone -> Put L w (put_in o (s_c sv) sv b) (Some (Cw r [] (o0 ++ o) (d0 ++ d) (t0 ++ tl) q)) t.
Proof.
  intros P S Nd. open P. injection E4 as <-. cbn [cw_s cw_r cw_h cw_o cw_d cw_t] in *. destruct E6 as (A1 & A2 & A3 & _). rewrite app_nil_r in A3.
  refine (PutOn _ _ _ _ _ (Strm (s_p sv) (s_h sv) (s_c sv) (s_put sv ++ o)) T _ _ Ck E3 eq_refl _ _ E7 _ E9 E10 _ _); cbn [put_in b_cur b_put s_p s_put cw_s cw_r cw_h cw_o cw_d cw_t]; [reflexivity|exact Nd| |rewrite E8, app_assoc; reflexivity|exact E11|exact E12].
  split; [exact A1|]. split; [refine (crun_app _ _ _ _ _ A2 _ _ _ _ _); pose proof (CRS _ _ _ _ _ _ _ _ _ S (CR0 q)) as X; rewrite !app_nil_r in X; exact X|]. split; [rewrite app_nil_r, A3, app_assoc; reflexivity|congruence].
Qed.
Lemma put_last r o0 d0 t0 q0 o d tl k : Put L w b (Some (Cw r [] o0 d0 t0 q0)) t -> cstep q0 o d tl XDone -> Put L w (put_in o (wdone k, []) sv b) (Some (Cw r [] (o0 ++ o) (d0 ++ d) (t0 ++ tl) XDone)) (t ++ [s_put sv ++ o]).
Proof.
  intros P S. open P. injection E4 as <-. cbn [cw_s cw_r cw_h cw_o cw_d cw_t] in *. destruct E6 as (A1 & A2 & A3 & _). rewrite app_nil_r in A3.
  assert (R : crun XSize (o0 ++ o) (d0 ++ d) (t0 ++ tl) XDone) by (refine (crun_app _ _ _ _ _ A2 _ _ _ _ _); pose proof (CRS _ _ _ _ _ _ _ _ _ S (CR0 XDone)) as X; rewrite !app_nil_r in X; exact X).
  destruct A1 as (G1 & G2 & G3). pose proof (proj1 (chunk_message (s_p sv) r G1 G2 G3 _ _ _ _ R) eq_refl) as Ot.
  refine (PutDone _ _ _ _ _ (Strm (s_p sv) (s_h sv) (wdone k, []) (s_put sv ++ o)) T k (Cw r [] (o0 ++ o) (d0 ++ d) (t0 ++ tl) XDone) _ Ck eq_refl eq_refl eq_refl _ _ _ E10 _ _); cbn [put_in b_cur b_put s_put s_h]; [reflexivity| | | |exact E11|].
  - apply Forall_app. split; [exact E7|]. constructor; [|constructor]. eexists. rewrite A3, <- app_assoc. do 2 eexists. split; [exact Ot|]. split; [reflexivity|exact G3].
  - rewrite E8, app_assoc. reflexivity.
  - rewrite !map_snoc, E9. reflexivity.
  - rewrite A3, <- E12, <- app_assoc. do 2 eexists. split; [exact Ot|]. split; [reflexivity|exact G3].
Qed.
End WRITER.

(** ** The invariant *)
Variable B : octs.
Hypothesis LB : length B <= cap.
Definition Linked (p : prog) : Prop := exists a, p_bcur p = Some a /\ p_fcur p = Some a.
Definition req_at (p : prog) (a : nat) : option (option htx) := option_map so_req (p_heap p a).
Definition At_hand (w : dst K) (h : htx) : Prop := (is_chk h = false -> far w = Some h) /\ (is_chk h = true -> Chk_for w h).
Record Inv (c : client K) (p : prog) (x : option cw) (t : list bytes) : Prop := mkInv {
  iv_log : exists g tr, HapSafe.Log K Q (no_undo K) kf cap (nothing K) cap (begin K Q false B) g tr (c_at c) /\ length g = c_n c;
  iv_got : p_got p = c_n c \/ p_got p = S (c_n c);
  iv_fcur : p_fcur p <> None -> p_got p = S (c_n c);
  iv_wait : forall a, p_wait p = Some a -> p_bcur p <> Some a /\ (forall b, p_fcur p = Some b -> a = b) /\ exists h, req_at p a = Some (Some h) /\ (p_got p = S (c_n c) /\ At_hand (cur c) h \/ p_got p = c_n c /\ (is_chk h = false -> Ready h 0));
  iv_bcur : forall a, p_bcur p = Some a -> req_at p a <> None;
  iv_put : Put (Linked p) (cur c) (p_back p) x t }.
Lemma inv_behind c p x t : Inv c p x t -> Behind (cur c).
Proof. intros [(g & tr & R & _) _ _ _ _ _]. exact (proj2 (log_behind K Kok Kq C kf OK QOK IO cap _ _ _ _ _ R false B eq_refl LB)). Qed.
Lemma inv_prog c p x t p' : Inv c p x t -> p_got p' = p_got p -> (forall a, p_wait p' = Some a -> p_wait p = Some a) -> (forall a, p_fcur p' = Some a -> p_fcur p = Some a) -> (forall a, p_bcur p' = Some a -> p_bcur p = Some a) ->
  (forall a, p_wait p' = Some a \/ p_bcur p' = Some a -> req_at p' a = req_at p a) -> Put (Linked p) (cur c) (p_back p') x t -> Inv c p' x t.
Proof.
  intros [I1 I2 I3 I4 I5 I6] G W F Bc Rq P. split; rewrite ?G; auto.
  - intros N. apply I3. destruct (p_fcur p') as [a|] eqn:E; [|congruence]. rewrite (F a eq_refl). discriminate.
  - intros a Ea. destruct (I4 a (W a Ea)) as (J1 & J2 & J3). split; [auto|]. split; [auto|]. rewrite (Rq a (or_introl Ea)). exact J3.
  - intros a Ea. rewrite (Rq a (or_intror Ea)). auto.
  - refine (put_less _ _ _ _ _ _ _ P _ _ _); [|auto|auto]. intros (a & A1 & A2). exists a. auto.
Qed.
Lemma req_upd hp a s0 s1 b : hp a = Some s0 -> so_req s1 = so_req s0 -> option_map so_req (HapProxy.upd hp a (Some s1) b) = option_map so_req (hp b).
Proof. intros E R. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [rewrite E; cbn; rewrite R; reflexivity|reflexivity]. Qed.
(** The stream is that of another request if a new one was made. *)
Lemma inv_feed c p x t v y : Inv c p x t -> Stands K (snd y) -> Ds (c_at c) v y -> p_got p = c_n c \/ far (snd y) = far (cur c) -> Inv (feed K c v y) p x t.
Proof.
  intros I St S G. pose proof (inv_behind _ _ _ _ I) as Bh. destruct I as [(g & tr & R & Lg) I2 I3 I4 I5 I6]. pose proof (log_move K Q kf cap _ _ _ _ S _ _ _ R) as R'.
  assert (B2 : Behind (snd y)) by exact (proj2 (log_behind K Kok Kq C kf OK QOK IO cap _ _ _ _ _ R' false B eq_refl LB)).
  split; cbn [feed c_at c_n]; auto.
  - exists g, (tr ++ [v]). auto.
  - intros a Ea. destruct (I4 a Ea) as (J1 & J2 & h & J3 & J4). split; [exact J1|]. split; [exact J2|]. exists h. split; [exact J3|]. destruct J4 as [(Gt & Af & Ac)|J4]; [left|right; exact J4]. split; [exact Gt|]. destruct G as [G|G]; [lia|].
    split; [intros F; rewrite G; exact (Af F)|]. intros F. exact (chk_for_step _ _ _ _ S Bh (Ac F)).
  - assert (Ga : Linked p -> far (snd y) = far (cur c)) by (intros (a & _ & Fa); destruct G as [G|G]; [rewrite I3 in G by congruence; lia|exact G]).
    refine (put_less _ _ _ _ _ _ _ I6 (fun l => l) _ _); [|intros _ h0; exact (chk_for_step _ _ _ h0 S Bh)]. intros l h E. pose proof (Ga l) as X. rewrite E in X. split; [exact X|]. exact (far_step K Kq C cap _ _ _ _ S Bh B2 E X).
Qed.
Lemma none_upd hp a s0 b : hp a = None -> hp b <> None -> HapProxy.upd hp a s0 b = hp b.
Proof. intros E N. unfold HapProxy.upd. destruct (Nat.eqb_spec b a) as [->|_]; [congruence|reflexivity]. Qed.
Lemma some_req (hp : heap) a o : option_map so_req (hp a) = Some o -> hp a <> None. Proof. destruct (hp a); [discriminate|discriminate]. Qed.
(** A stream is made. *)
Lemma inv_stream c p x t a rq kp : Inv c p x t -> p_got p = c_n c -> p_wait p = None -> p_fcur p = None -> p_heap p a = None -> (forall h, rq = Some h -> At_hand (cur c) h) -> Inv c (open_stream p a rq kp) x t.
Proof.
  intros [I1 I2 I3 I4 I5 I6] G W F N Rq.
  assert (Nb : forall b, p_bcur p = Some b -> b <> a) by (intros b Eb ->; apply (I5 a Eb); unfold req_at; rewrite N; reflexivity).
  split; unfold open_stream, req_at; cbn [p_got p_wait p_fcur p_bcur p_heap p_back]; auto.
  - intros b Eb. assert (b = a) as -> by (destruct rq; congruence). split; [intros X; exact (Nb a X eq_refl)|]. split; [congruence|]. rewrite HapFacts.upd_at. destruct rq as [h|]; [|discriminate Eb]. exists h. split; [reflexivity|]. left. split; [congruence|]. exact (Rq h eq_refl).
  - intros b Eb. rewrite HapFacts.upd_off by exact (Nb b Eb). exact (I5 b Eb).
  - refine (put_less _ _ _ _ _ _ _ I6 _ _ _); intros (b & A1 & A2); injection A2 as <-; destruct (Nb a A1 eq_refl).
Qed.
Lemma log_feed c p x t v y : Inv c p x t -> Ds (c_at c) v y -> (exists g tr, HapSafe.Log K Q (no_undo K) kf cap (nothing K) cap (begin K Q false B) g tr y /\ length g = c_n c) /\ Behind (snd y).
Proof.
  intros I S. destruct (iv_log _ _ _ _ I) as (g & tr & R & Lg). pose proof (log_move K Q kf cap _ _ _ _ S _ _ _ R) as R'. split; [exists g, (tr ++ [v]); auto|].
  exact (proj2 (log_behind K Kok Kq C kf OK QOK IO cap _ _ _ _ _ R' false B eq_refl LB)).
Qed.
Lemma at_far w h : far w = Some h -> At_hand w h.
Proof. intros E. split; [auto|]. intros F. rewrite (far_len K _ _ E) in F. discriminate F. Qed.
Lemma more_logged h x b : length (b_log (HapProxy.more_back h x b)) = length (b_log b). Proof. exact (HapFacts.last_len h (b_log b)). Qed.
Theorem inv_base s s' x t : Hstep s s' -> logged K s' = logged K s -> Stands K (cur (h_c s)) -> Stands K (cur (h_c s')) -> Inv (h_c s) (h_p s) x t -> Inv (h_c s') (h_p s') x t.
Proof.
  intros S Lg St St' I. unfold logged in Lg. destruct S; cbn [h_c h_p] in *.
  - (* the client connection *) apply inv_feed; assumption.
  - (* a stream *) apply inv_stream; auto. intros h E. exact (at_far _ _ E).
  - (* more, for one that waits *) destruct (log_feed _ _ _ _ _ _ I H0) as (Lf & _). destruct I as [I1 I2 I3 I4 I5 I6]. destruct (I4 a H5) as (J1 & J2 & _).
    assert (Rq : forall b, b <> a -> req_at (HapProxy.with_heap p (HapProxy.upd (p_heap p) a (Some (Stream (Some h') (so_int s) (so_resp s) (so_lab s) (so_fin s) (so_no s)))) (p_back p)) b = req_at p b) by (intros b Nb; unfold req_at; cbn [HapProxy.with_heap p_heap]; rewrite HapFacts.upd_off by exact Nb; reflexivity).
    split; auto.
    + intros b Eb. cbn [HapProxy.with_heap p_wait p_bcur p_fcur p_got] in *. assert (b = a) as -> by congruence. split; [exact J1|]. split; [exact J2|]. exists h'. unfold req_at. cbn [HapProxy.with_heap p_heap]. rewrite HapFacts.upd_at. split; [reflexivity|]. left. split; [exact H|exact (at_far _ _ H2)].
    + intros b Eb. cbn [HapProxy.with_heap p_bcur] in Eb. rewrite Rq by congruence. exact (I5 b Eb).
    + refine (put_less _ _ _ _ _ _ _ I6 _ _ _); intros (b & A1 & A2); cbn [HapProxy.with_heap p_bcur p_fcur] in *; congruence.
  - (* and for one that has the connection *) pose proof (inv_behind _ _ _ _ I) as Bh. destruct (log_feed _ _ _ _ _ _ I H0) as (Lf & B2). destruct I as [I1 I2 I3 I4 I5 I6].
    assert (Nw : p_wait p = None) by (destruct (p_wait p) as [b|] eqn:Eb; [|reflexivity]; exfalso; destruct (I4 b eq_refl) as (J1 & J2 & _); rewrite (J2 a H6) in J1; congruence).
    split; auto; [cbn [HapProxy.with_heap p_wait]; intros b; congruence|]. destruct (ready_more K Kq C cap _ _ _ _ _ _ H0 Bh B2 St' H1 H2 H3 H4) as (Nd & Sh).
    cbn [HapProxy.with_heap p_back feed c_at]. refine (put_more _ _ _ _ _ _ _ _ _ I6 _ H1 H2 H7 H4 Nd Sh). exists a. auto.
  - (* the next request *) pose proof (inv_behind _ _ _ _ I) as Bh. destruct I as [(g0 & tr & R & Lg0) I2 I3 I4 I5 I6]. cbn [c_at c_n snd] in *. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
    destruct (next_start K Q kf IO' cap m w d e m' w' H2 H3 H4) as (Dn & _). split; cbn [c_at c_n]; auto.
    + do 2 eexists. split; [exact (log_next K Q kf cap w [] m d e m' w' H2 H3 H4 H5 _ _ _ R)|]. rewrite length_app, Lg0. cbn. lia.
    + intros X. congruence.
    + intros a Ea. destruct (I4 a Ea) as (J1 & J2 & h & J3 & J4). split; [exact J1|]. split; [exact J2|]. exists h. split; [exact J3|]. right. split; [exact H|]. intros F. destruct J4 as [(_ & Af & _)|(X & _)]; [|lia]. specialize (Af F). destruct St as (Ft & Nz).
      pose proof (ready_now K C HR HM cap Hcap w h Bh Af (Ft ltac:(left; congruence)) (fun X => Nz X ltac:(congruence))) as Rd. unfold need in Rd. rewrite Dn in Rd. exact Rd.
    + refine (put_less _ _ _ _ _ _ _ I6 (fun l => l) _ _); intros (a & _ & A2); congruence.
  - (* taken *) exfalso. inversion H1; subst. cbn [p_back b_log] in Lg. rewrite length_app in Lg. cbn in Lg. lia.
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [discriminate|exact (iv_put _ _ _ _ I)].
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [destruct v; congruence|]. pose proof (iv_put _ _ _ _ I) as P. exact (put_back _ _ _ _ _ _ _ H H0 P).
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto. exact (iv_put _ _ _ _ I).
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [|exact (iv_put _ _ _ _ I)]. intros b _. apply (req_upd _ _ _ _ _ H). reflexivity.
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [|exact (iv_put _ _ _ _ I)]. intros b _. apply (req_upd _ _ _ _ _ H). reflexivity.
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [|exact (iv_put _ _ _ _ I)]. intros b _. apply (req_upd _ _ _ _ _ H). reflexivity.
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [|exact (iv_put _ _ _ _ I)]. intros b _. apply (req_upd _ _ _ _ _ H). reflexivity.
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto. exact (iv_put _ _ _ _ I).
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [discriminate|exact (iv_put _ _ _ _ I)].
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [discriminate|exact (iv_put _ _ _ _ I)].
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto. exact (iv_put _ _ _ _ I).
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [|exact (iv_put _ _ _ _ I)]. intros b Eb. unfold req_at. cbn. rewrite HapFacts.upd_off; [reflexivity|]. intros ->. destruct Eb; congruence.
Qed.
(** *** The connection is taken, and the pieces of a chunked request *)
Lemma step_taken s s' : Hstep s s' -> logged K s' = S (logged K s) -> exists a sr h ph b', p_wait (h_p s) = Some a /\ p_heap (h_p s) a = Some sr /\ so_req sr = Some h /\ bstep (p_back (h_p s)) (EAttach ph h) b' /\ h_c s' = h_c s /\
  p_wait (h_p s') = None /\ p_bcur (h_p s') = Some a /\ p_fcur (h_p s') = p_fcur (h_p s) /\ p_heap (h_p s') = p_heap (h_p s) /\ p_got (h_p s') = p_got (h_p s) /\ p_back (h_p s') = b'.
Proof.
  intros S Lg. unfold logged in Lg. destruct S; cbn [h_c h_p] in *; try (exfalso; cbn in Lg; lia).
  - exfalso. cbn [HapProxy.with_heap p_back] in Lg. rewrite more_logged in Lg. lia.
  - do 5 eexists. cbn. eauto 12.
  - exfalso. cbn [p_back] in Lg. destruct (HapFacts.back_onward _ _ _ H) as (_ & _ & X). rewrite (X H0) in Lg. lia.
Qed.
Lemma attach_cur b p h b' : bstep b (EAttach p h) b' -> b_cur b' = Some (Strm p h (w0, hx_blks h) []).
Proof. inversion 1; subst. reflexivity. Qed.
Lemma inv_taken s s' x t sv : Hstep s s' -> logged K s' = S (logged K s) -> b_cur (p_back (h_p s')) = Some sv -> Stands K (cur (h_c s)) -> Inv (h_c s) (h_p s) x t ->
  Inv (h_c s') (h_p s') None (if is_chk (s_h sv) then t else t ++ [whole_text (pad_of K (cur (h_c s))) (s_p sv, s_h sv)]).
Proof.
  intros S Lg Cu (Ft & Nz) I. pose proof (inv_behind _ _ _ _ I) as Bh. destruct (step_taken _ _ S Lg) as (a & sr & h & ph & b' & W & Hp & Rq & Bs & Ec & W' & Bc & Fc & Hp' & G & Eb). destruct I as [I1 I2 I3 I4 I5 I6].
  destruct (I4 a W) as (J1 & J2 & h1 & J3 & J4). unfold req_at in J3. rewrite Hp in J3. cbn in J3. rewrite Rq in J3. injection J3 as <-. rewrite Eb, (attach_cur _ _ _ _ Bs) in Cu. injection Cu as <-. cbn [s_h s_p]. rewrite Ec.
  assert (Lk : Linked (h_p s') -> At_hand (cur (h_c s)) h) by (intros (b & B1 & B2); destruct J4 as [(_ & J4)|(J4 & _)]; [exact J4|]; rewrite Fc in B2; rewrite I3 in J4 by congruence; lia).
  split; rewrite ?G, ?Fc; auto.
  - intros b Eb'. congruence.
  - intros b Eb'. unfold req_at. rewrite Hp'. rewrite Bc in Eb'. injection Eb' as <-. rewrite Hp. discriminate.
  - rewrite Eb. destruct (is_chk h) eqn:F.
    + refine (put_take_chk _ _ _ _ _ _ _ _ _ Bs I6 F _). intros l. exact (proj2 (Lk l) F).
    + assert (Rd : exists N, Ready h N /\ (Linked (h_p s') -> far (cur (h_c s)) = Some h /\ N = need K (cur (h_c s))) /\ (N <> 0 -> forall pre d, HapFeed.Headed pre -> h = shape pre d (N =? 0) -> pad_of K (cur (h_c s)) = d ++ repeat x00 N)).
      { destruct J4 as [(_ & Af & _)|(X & Rd)].
        - specialize (Af F). exists (need K (cur (h_c s))). split; [exact (ready_now K C HR HM cap Hcap _ h Bh Af (Ft ltac:(left; congruence)) (fun X => Nz X ltac:(congruence)))|]. split; [auto|].
          intros Nn pre d Hd Eh. destruct (count_need K C cap _ _ Bh Af) as (_ & pre2 & F2 & E2). rewrite E2 in Eh. destruct (shape_same _ _ _ _ _ _ F2 Hd Eh) as (_ & <- & _). unfold pad_of, need in *. destruct (d_st K (cur (h_c s))); try reflexivity. congruence.
        - exists 0. split; [exact (Rd eq_refl)|]. split; [|congruence]. intros (b & _ & B2). rewrite Fc in B2. rewrite I3 in X by congruence. lia. }
      destruct Rd as (N & R1 & R2 & R3). refine (put_take_len _ _ _ _ _ _ _ _ _ N _ Bs I6 F R1 _ R2). intros H pre d Hd Eh M. exact (whole_len _ _ _ _ _ _ _ Hd Eh M (fun Nn => R3 Nn pre d Hd Eh)).
Qed.
Lemma put_chk (L : Prop) w b c t sv : Put L w b c t -> L -> b_cur b = Some sv -> is_chk (s_h sv) = true -> Chk_for w (s_h sv).
Proof. intros P l Cu Ck. destruct P; try congruence; match goal with X : b_cur b = Some ?s |- _ => assert (s = sv) as -> by congruence end; auto. Qed.
Lemma inv_write s x t x' t' c' o sv : Writes K s sv -> Inv (h_c s) (h_p s) x t -> (Linked (h_p s) -> Put (Linked (h_p s)) (cur (h_c s)) (p_back (h_p s)) x t -> Put (Linked (h_p s)) (cur (h_c s)) (put_in o c' sv (p_back (h_p s))) x' t') ->
  Inv (h_c s) (h_p (with_back K s (put_in o c' sv (p_back (h_p s))))) x' t'.
Proof.
  intros [(a & A1 & A2) _ _ _ _ _ _] [I1 I2 I3 I4 I5 I6] F. pose proof (F (ex_intro _ a (conj A1 A2)) I6) as P. split; auto.
Qed.
(** ** Any run *)
Local Abbreviation Step := (hxstep K Q kf cap).
Local Abbreviation now x := (cur (h_c (hx_b K x))).
Theorem inv_step x x' : Step x x' -> Stands K (now x) -> Stands K (now x') -> Inv (h_c (hx_b K x)) (h_p (hx_b K x)) (hx_w K x) (hx_t K x) -> Inv (h_c (hx_b K x')) (h_p (hx_b K x')) (hx_w K x') (hx_t K x').
Proof.
  intros S St St' I. destruct S; cbn [hx_b hx_w hx_t h_c h_p] in *.
  - exact (inv_base _ _ _ _ H H0 St St' I).
  - pose proof (inv_taken _ _ _ _ _ H H0 H1 St I) as X. rewrite H2 in X. exact X.
  - pose proof (inv_taken _ _ _ _ _ H H0 H1 St I) as X. rewrite H2 in X. exact X.
  - apply inv_stream; auto. intros h [= <-]. assert (F : hflag F_CHNK (hr_flags (HapProxy.rec_now K (cur c) l)) = true) by (match goal with X : chunk_dom _ = true |- _ => unfold chunk_dom in X; rewrite !andb_true_iff in X; tauto end).
    split; [intros X; rewrite (chk_is _ F) in X; discriminate X|]. intros _. split; [split; [assumption|]; exists l; auto|]. exists l. auto.
  - pose proof (inv_behind _ _ _ _ I) as Bh. refine (inv_write _ _ _ _ _ _ _ _ H I (fun l P => _)). destruct H as [_ _ Cu _ _ Ck Ph]. pose proof (put_chk _ _ _ _ _ _ P l Cu Ck) as Cf. pose proof (chunky_at _ _ Bh St (proj1 Cf) H0) as Ch.
    eapply put_head0; try eassumption. intros (_ & l1 & El & Em). rewrite H0 in El. injection El as <-. exact Em.
  - refine (inv_write _ _ _ _ _ _ _ _ H I (fun l P => _)). destruct H as [_ _ Cu _ _ Ck Ph]. eapply put_head; eassumption.
  - refine (inv_write _ _ _ _ _ _ _ _ H I (fun l P => _)). destruct H as [_ _ Cu _ _ Ck Ph]. eapply put_body; eassumption.
  - refine (inv_write _ _ _ _ _ _ _ _ H I (fun l P => _)). destruct H as [_ _ Cu _ _ Ck Ph]. eapply put_last; eassumption.
  - refine (inv_prog _ _ _ _ _ I _ _ _ _ _ _); cbn; auto; [|exact (iv_put _ _ _ _ I)]. intros b _. apply (req_upd _ _ _ _ _ H). reflexivity.
Qed.
Lemma stands_begin e b : Stands K (begin K Q e b).
Proof.
  assert (E : d_line K (begin K Q e b) = None /\ far (begin K Q e b) = None) by (destruct e; split; reflexivity). destruct E as (E1 & E2). split; [|congruence]. intros _ l El. congruence.
Qed.
Lemma inv_first : Inv (h_c (start K Q B)) (h_p (start K Q B)) None [].
Proof.
  split; cbn; auto; try congruence.
  - exists [], []. split; [|reflexivity]. apply LLast. constructor.
  - apply PutIdle with (T := []); auto.
Qed.
(** A run in which each state is as [Stands] has it. *)
Inductive seq_run : hx K -> Prop :=
| SR0 : seq_run (HX K (start K Q B) None [])
| SRS x x' : seq_run x -> Step x x' -> Stands K (now x') -> seq_run x'.
Theorem seq_inv x : seq_run x -> Stands K (now x) /\ Inv (h_c (hx_b K x)) (h_p (hx_b K x)) (hx_w K x) (hx_t K x).
Proof. induction 1 as [|x x' _ (St & IH) S St']; [split; [exact (stands_begin false B)|exact inv_first]|]. split; [exact St'|exact (inv_step _ _ S St St' IH)]. Qed.
End ANY.
