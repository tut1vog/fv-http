(** * IV863, IV867, IV869: the texts of HAProxy's messages, as far as they
      are made, and what was put on the server connection

    [HapWire.wire_texts] speaks of whole texts, with the body that the
    client's request has.  An observation at a moment has to use what is
    there: [HC.text], the octets of a message as far as HAProxy has it.

    - [text_now]: for a message whose body is arriving, this is the head and
      the part of the body that has come;
    - [texts_now]: no text is empty; what was put on the server connection is
      a front part of these texts, one behind the other; and each message is
      whole, or is the last one and its whole text ([whole_text]) goes on
      after what is there.

    - [made_whole]: the text of a whole message is that of a request in
      [FwdMore] with the client's.

    That nothing was put that is not in the texts so far is proved with two
    ways for the body to go on, that differ at the next octet.  None of them
    is said to happen.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr RespEvents HapInterim HapPartial HapFeed HapFeedOut HapFeedSrc HapNums HapWire.
From IVLife Require HapRelay HapOptions.
From IVLife Require Import HapFwdKeeps.
From FvHttp Require HapReq.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The writer on a message that goes on *)
Lemma dat_app d z : z <> [] -> dat (d ++ z) = [BData (d ++ z)].
Proof. intros N. unfold dat. destruct (d ++ z) as [|b l] eqn:E; [apply app_eq_nil in E as (_ & E); congruence|reflexivity]. Qed.
Lemma rest_cut p l d : Forall head_blk l -> forall s z T, z <> [] -> wrest p true s (l ++ BEoh :: dat (d ++ z)) = Some T ->
  exists T0 b, wrest p false s (l ++ BEoh :: dat d) = Some T0 /\ forall z' T', z' <> [] -> wrest p true s (l ++ BEoh :: dat (d ++ z')) = Some T' -> T' = T0 ++ if b : bool then [] else z'.
Proof.
  induction 1 as [|x l H _ IH]; intros s z T Nz E.
  - cbn [app] in *. rewrite (dat_app d z Nz) in E. cbn [wrest no_more andb] in E |- *. rewrite andb_false_r. assert (Ph : w_ph s = PHdr) by (destruct (w_ph s); try discriminate E; reflexivity). rewrite Ph in *. destruct (make_eoh p false s) as [[o s1]|] eqn:Me; [|discriminate E].
    assert (P1 : w_ph s1 = PData). { unfold make_eoh in Me. destruct (eoh_len s) as [o1 s2]. destruct (eoh_conn p false s2) as [o2 s3]. destruct (needs_ws s3); [discriminate Me|]. injection Me as _ <-. reflexivity. }
    rewrite P1 in E. unfold make_data in E.
    assert (G : forall z' T', z' <> [] -> wrest p true s (BEoh :: dat (d ++ z')) = Some T' -> T' = o ++ if w_less s1 then [] else d ++ z').
    { intros z' T' N' E'. rewrite (dat_app d z' N') in E'. cbn [wrest no_more andb] in E'. rewrite Ph, Me, P1 in E'. unfold make_data in E'. destruct (w_less s1); [injection E' as <-; reflexivity|]. destruct (N.of_nat (length (d ++ z')) <=? w_curr s1)%N; cbn in E'; [|discriminate E']. injection E' as <-. rewrite app_nil_r. reflexivity. }
    destruct (w_less s1) eqn:Ls.
    + exists o, true. split; [|intros z' T' N' E'; exact (G z' T' N' ltac:(cbn [wrest]; rewrite Ph; exact E'))]. unfold dat. destruct d as [|b d]; cbn [is_nil wrest pre option_map]; [rewrite app_nil_r; reflexivity|]. rewrite P1. unfold make_data. rewrite Ls. cbn. rewrite app_nil_r. reflexivity.
    + exists (o ++ d), false. split; [|intros z' T' N' E'; rewrite <- app_assoc; exact (G z' T' N' ltac:(cbn [wrest]; rewrite Ph; exact E'))]. unfold dat. destruct d as [|b d]; cbn [is_nil wrest pre option_map]; [reflexivity|]. rewrite P1. unfold make_data. rewrite Ls.
      destruct (N.leb_spec (N.of_nat (length ((b :: d) ++ z))) (w_curr s1)) as [L|]; [|discriminate E]. rewrite length_app in L. replace (N.of_nat (length (b :: d)) <=? w_curr s1)%N with true by (symmetry; apply N.leb_le; lia). cbn [wrest pre option_map]. rewrite app_nil_r. reflexivity.
  - assert (St : forall e t, wrest p e s ((x :: l) ++ BEoh :: t) = match w_ph s, x with
      | PReq, BSl m u v f => match make_reqline s v f with Some s' => pre (fmt_reqline m u v f) (wrest p e s' (l ++ BEoh :: t)) | None => None end
      | PHdr, BHdr n v => match make_hdr s n v with HWrite v' s' => pre (fmt_hdr n v') (wrest p e s' (l ++ BEoh :: t)) | HSkip s' => wrest p e s' (l ++ BEoh :: t) | HFail => None end
      | _, _ => None end) by (intros e t; destruct x; try destruct H; cbn [app wrest]; destruct (w_ph s); reflexivity).
    rewrite St in E. rewrite St.
    assert (Go : forall o s', (forall t, wrest p true s ((x :: l) ++ BEoh :: t) = pre o (wrest p true s' (l ++ BEoh :: t))) -> pre o (wrest p true s' (l ++ BEoh :: dat (d ++ z))) = Some T ->
      exists T0 b, pre o (wrest p false s' (l ++ BEoh :: dat d)) = Some T0 /\ forall z' T', z' <> [] -> wrest p true s ((x :: l) ++ BEoh :: dat (d ++ z')) = Some T' -> T' = T0 ++ if b : bool then [] else z').
    { intros o s' Q E1. destruct (wrest p true s' _) as [T1|] eqn:E2; [|discriminate E1]. destruct (IH s' z T1 Nz E2) as (T0 & b & A & B). exists (o ++ T0), b. rewrite A. split; [reflexivity|]. intros z' T' N' E'. rewrite Q in E'. destruct (wrest p true s' (l ++ BEoh :: dat (d ++ z'))) as [T2|] eqn:E3; [|discriminate E']. injection E' as <-. rewrite (B z' T2 N' E3). apply app_assoc. }
    destruct (w_ph s) eqn:Ph, x as [m u v f|n v| |]; try discriminate E; try destruct H.
    + destruct (make_reqline s v f) as [s'|] eqn:Mr; [|discriminate E]. apply (Go _ s'); [intros t; exact (St true t)|exact E].
    + destruct (make_hdr s n v) as [v' s'|s'|] eqn:Mh; [| |discriminate E].
      * apply (Go _ s'); [intros t; exact (St true t)|exact E].
      * destruct (IH s' z T Nz E) as (T0 & b & A & B). exists T0, b. split; [exact A|]. intros z' T' N' E'. rewrite St in E'. exact (B z' T' N' E').
Qed.
Lemma head_some p r : head_text p r <> [].
Proof. unfold head_text, qw_bytes_sp, qser_sp. cbn. intros E. apply (f_equal (@length _)) in E. rewrite ?length_app in E. cbn [length] in E. rewrite ?length_app in E. cbn [length] in E. lia. Qed.

Section SRC.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : octs) (s : sst K) (l : lst) (z v : bytes).
Hypotheses (Pq : Forall Plain qs) (LB : length B <= cap) (R : slog K Q kf cap (begin K Q false B) s l).
Local Abbreviation f := (s_f K s).
Local Abbreviation w := (cur K f).
Local Abbreviation log := (b_log (p_back (p_of K s))).
Hypotheses (Wr : had K B s ++ z = xs (map ser qs) ++ v) (Lq : nreq K f < length qs).
Hypotheses (Fl : FlagsSeen K qs s) (Live : d_stat K w = DGo \/ d_stat K w = DBlk).
Local Abbreviation Body := (body_now K qs s).

(** The two ways that are used. *)
Definition flip (c : Byte.byte) : Byte.byte := if byte_eqb c Byte.x00 then Byte.x01 else Byte.x00.
Lemma flip_ne c : c <> flip c.
Proof. unfold flip. destruct (byte_eqb c Byte.x00) eqn:E; [apply byte_eqb_eq in E; subst c; discriminate|intros ->; discriminate E]. Qed.

Definition Mark (g : phi * htx) : Prop := hx_eom (snd g) = true /\ text g <> [].
Lemma whole_facts e q ls : (forall w0 lin, In w0 (ends K e) -> Read_on K w0 -> d_line K w0 = Some lin -> Good (rec_now K w0 lin)) -> qlog K e q ls ->
  Forall Mark (b_log (p_back (q_p q))) /\ exists y, concat (map text (b_log (p_back (q_p q)))) = b_put (p_back (q_p q)) ++ y.
Proof.
  intros G Q1. destruct (whole_log K e q ls G Q1) as ([_ _ _ _ (done & tl & part & E1 & E2 & Tl)] & T & ns & N1 & _). split.
  - clear -N1 G. induction N1 as [|n [p h] ns lg Hn _ IH]; constructor; [|exact IH]. destruct (decided_text K _ _ _ G Hn) as (w0 & lin & _ & _ & Dc & Tx). split; [cbn [snd] in Dc |- *; rewrite (d_shape _ _ Dc); reflexivity|]. intros X. pose proof (proj1 (Tx p)) as X1. cbn [snd] in X1. rewrite X1 in X. clear X1. apply app_eq_nil in X as (X & _). exact (head_some _ _ X).
  - rewrite E1, E2, map_app, concat_app. unfold Tail in Tl. destruct (b_cur (p_back (q_p q))) as [st|].
    + destruct Tl as (-> & -> & Wt). apply Forall_forall with (x := (s_p st, s_h st)) in T; [|rewrite E1; apply in_or_app; right; left; reflexivity]. pose proof (has_text _ T) as Tx. cbn [fst snd] in Tx. destruct (written_prefix _ _ _ _ _ Tx Wt) as (r1 & E3). exists r1. cbn [map concat]. rewrite app_nil_r, E3, app_assoc. reflexivity.
    + destruct Tl as [(-> & ->)|(_ & x & r1 & -> & E3)]; [exists []; rewrite !app_nil_r; reflexivity|]. exists r1. cbn [map concat]. rewrite app_nil_r, E3, app_assoc. reflexivity.
Qed.

(** What there is of a message whose body is arriving. *)
Lemma text_now p lin h r : Goods K s -> so_far K w = Some h -> d_line K w = Some lin -> Coming K w -> (N.of_nat (length (d_data K w ++ r)) = d_body K w)%N ->
  text (p, h) = head_text p (rec_now K w lin) ++ d_data K w /\ text (p, shape (front_of (rec_now K w lin)) (d_data K w ++ r) true) = text (p, h) ++ r.
Proof.
  intros Gd Eh El Cm Lr. assert (Nr : r <> []) by (intros ->; rewrite app_nil_r in Lr; destruct Cm as (_ & _ & X); lia).
  destruct (pad_whole K w lin h r Eh El Cm Lr) as (_ & (pre0 & d0 & _ & Eh1 & Eh2)).
  assert (Ws : forall r', length r' = length r -> W p (shape (front_of (rec_now K w lin)) (d_data K w ++ r') true) = Some ((head_text p (rec_now K w lin) ++ d_data K w) ++ r')).
  { intros r' L'. assert (Lr' : (N.of_nat (length (d_data K w ++ r')) = d_body K w)%N) by (rewrite length_app, L', <- length_app; exact Lr). destruct (pad_whole K w lin h r' Eh El Cm Lr') as (HD & _). rewrite <- app_assoc.
    refine (text_is p (rec_now K (pad K w r') lin) _ _ HD). apply (goods_ahead K s Gd Cm r' (pad K w r') lin); [apply in_or_app; right; left; reflexivity|right; reflexivity|exact El]. }
  assert (Sh : h = shape (front_of (rec_now K w lin)) (d_data K w) false).
  { pose proof (so_some K w h Eh) as (lin' & El' & [(_ & X & _)|(X & _)]); [rewrite El in El'; injection El' as <-; exact X|rewrite (proj1 Cm) in X; discriminate X]. }
  destruct r as [|c r]; [congruence|]. set (r2 := flip c :: r). pose proof (Ws (c :: r) eq_refl) as W1. pose proof (Ws r2 eq_refl) as W2. unfold W, shape in W1, W2. cbn [hx_eom hx_blks] in W1, W2.
  destruct (rest_cut p _ (d_data K w) (proj1 (front_headed (rec_now K w lin))) w0 (c :: r) _ Nr W1) as (T0 & b & A & G). pose proof (G (c :: r) _ Nr W1) as G1. pose proof (G r2 _ ltac:(discriminate) W2) as G2.
  assert (Et : T0 = head_text p (rec_now K w lin) ++ d_data K w).
  { destruct b; [|exact (eq_sym (app_inv_tail _ _ _ G1))]. rewrite app_nil_r in G1, G2. rewrite <- G2 in G1. apply app_inv_head in G1. injection G1 as G1. destruct (flip_ne c G1). }
  assert (Tn : text (p, h) = T0) by (unfold text, W; cbn [fst snd]; rewrite Sh; unfold shape; cbn [hx_eom hx_blks]; rewrite A; reflexivity).
  split; [rewrite Tn; exact Et|]. rewrite Tn, Et. unfold text. cbn [fst snd]. rewrite (Ws (c :: r) eq_refl). reflexivity.
Qed.

(** ** IV863 *)
Theorem texts_now : At_hand K s -> Forall (fun g => text g <> []) log /\ (exists y, concat (map text log) = b_put (p_back (p_of K s)) ++ y) /\
  forall k g, nth_error log k = Some g -> hx_eom (snd g) = true \/ S k = length log /\ exists rest, rest <> [] /\ whole_text Body g = text g ++ rest.
Proof.
  pose proof (goods K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Fl Live) as Gd. intros A.
  assert (Easy : forall e q ls, (forall w0 lin, In w0 (ends K e) -> Read_on K w0 -> d_line K w0 = Some lin -> Good (rec_now K w0 lin)) -> qlog K e q ls -> b_put (p_back (q_p q)) = b_put (p_back (p_of K s)) -> b_log (p_back (q_p q)) = log ->
    Forall (fun g => text g <> []) log /\ (exists y, concat (map text log) = b_put (p_back (p_of K s)) ++ y) /\ forall k g, nth_error log k = Some g -> hx_eom (snd g) = true \/ S k = length log /\ exists rest, rest <> [] /\ whole_text Body g = text g ++ rest).
  { intros e q ls G Q1 Bp Bl. destruct (whole_facts e q ls G Q1) as (M & Y). rewrite Bl, Bp in *. split; [eapply Forall_impl; [|exact M]; intros g (_ & N); exact N|]. split; [exact Y|]. intros k g E. left. rewrite Forall_forall in M. exact (proj1 (M g (nth_error_In _ _ E))). }
  assert (Pr : (p_got (p_of K s) = nreq K f \/ rec_of K w <> None) -> Forall (fun g => text g <> []) log /\ (exists y, concat (map text log) = b_put (p_back (p_of K s)) ++ y) /\ forall k g, nth_error log k = Some g -> hx_eom (snd g) = true \/ S k = length log /\ exists rest, rest <> [] /\ whole_text Body g = text g ++ rest).
  { intros P. destruct (projection K Q kf cap _ s l R P) as (q & ls & Q1 & [_ _ (_ & _ & _ & B4 & _ & _ & B7) _] & _). exact (Easy (to_exec K f) q ls Gd Q1 B4 B7). }
  destruct A as [A|[A|(Sd & Sf & Cn)]].
  - apply Pr. left. exact A.
  - apply Pr. right. destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Live (or_intror A)) as (q & lin & c & _ & H & _). unfold rec_of. rewrite A, (he_line _ _ _ _ H). discriminate.
  - destruct (got_is _ _ _ _ _ _ _ R) as [G|G]; [apply Pr; left; exact G|]. clear Pr. destruct (so_far K w) as [h|] eqn:Eh; [|congruence]. clear Sf.
    destruct (now_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Live (or_introl Sd)) as (q & lin & c & Eq & H & Es & _ & Ln & _). specialize (Ln Sd). pose proof Pq as Pq1. rewrite Forall_forall in Pq1. destruct (Pq1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT).
    assert (Fq : FlagsOf q (d_flags K w)) by (apply (Fl (nreq K f) w q); [exact (seen_last K f)|exact Eq|left; exact Sd]).
    destruct (held_good _ _ _ _ Ok H Fq (req_body q)) as (G1 & Sn & Kp). destruct (he_data _ _ _ _ H) as (rest & Er). assert (Lr : length rest = N.to_nat (d_curr K w)) by (rewrite Er, length_app in Ln; lia).
    assert (Ck : hflag F_CHNK (d_flags K w) = false) by (destruct Fq as (_ & s' & out & Hi & _ & Fk & _); rewrite Fk, (index_all_chnk _ _ _ _ Hi NT); reflexivity).
    pose proof (he_len _ _ _ _ H Ck) as Bd. assert (Cl : hflag F_CLEN (d_flags K w) = true).
    { destruct (hflag F_CLEN (d_flags K w)) eqn:Cl; [reflexivity|]. exfalso. pose proof (g_len _ G1) as Gl. cbn [hr_flags hr_hdrs] in Gl. rewrite Cl in Gl.
      destruct (ser_parts q Ok) as (_ & _ & _ & _ & Co & _). unfold cl_ok in Co. assert (Z : field_values s_content_length (req_fields q) = []); [|rewrite Z in Co; rewrite Er in Co; destruct (d_data K w), rest; try discriminate Co; cbn in Lr; lia].
      rewrite <- (kept_values s_content_length), <- Kp, kept_values; [exact Gl| |]; intros f0 E0; unfold kept; rewrite <- has_us_lower, E0; reflexivity. }
    assert (Cm : Coming K w) by (split; [exact Sd|split; [exact Cl|rewrite Bd, Er, length_app; lia]]). assert (Nr : rest <> []) by (intros ->; cbn in Lr; lia).
    assert (Lb : (N.of_nat (length (d_data K w ++ rest)) = d_body K w)%N) by (rewrite <- Er; symmetry; exact Bd). pose proof (he_line _ _ _ _ H) as El.
    (* one way to go on *)
    assert (Way : forall r', length r' = length rest -> (exists e q' ls, (forall w0 lin, In w0 (ends K e) -> Read_on K w0 -> d_line K w0 = Some lin -> Good (rec_now K w0 lin)) /\ qlog K e q' ls /\ b_put (p_back (q_p q')) = b_put (p_back (p_of K s)) /\ b_log (p_back (q_p q')) = log) \/
      exists l1 p1 y, log = l1 ++ [(p1, h)] /\ Forall Mark l1 /\ concat (map text l1) ++ text (p1, h) ++ r' = b_put (p_back (p_of K s)) ++ y).
    { intros r' L'. assert (Lr' : (N.of_nat (length (d_data K w ++ r')) = d_body K w)%N) by (rewrite length_app, L', <- length_app; exact Lb).
      destruct (whole_run _ _ _ _ _ _ _ R _ _ _ (ahead_ext K s h lin r' Eh El Cm Lr' G)) as (qw & ls & h1 & hs1 & att & Q1 & _ & Q3 & _ & Q5). destruct (Q5 G _ Eh) as (-> & ->). clear Q5.
      pose proof Q3 as [U _ _ _ [(_ & _ & _ & B4 & _) Lg _] _ _]. destruct att; [right|left; exists (ahead K f r'), qw, ls; split; [exact (goods_ahead K s Gd Cm r')|]; auto].
      destruct Lg as (l1 & p1 & L1 & L2). destruct (whole_facts _ _ _ (goods_ahead K s Gd Cm r') Q1) as (M & y & Y). rewrite L2 in M, Y. apply Forall_app in M as (M & _). exists l1, p1, y. split; [exact L1|]. split; [exact M|].
      rewrite <- B4, <- Y, map_app, concat_app. cbn [map concat]. rewrite app_nil_r. f_equal. symmetry. exact (proj2 (text_now p1 lin h r' Gd Eh El Cm Lr')). }
    destruct (Way rest eq_refl) as [(e & q' & ls & X1 & X2 & X3 & X4)|(l1 & p1 & y1 & L1 & M1 & Y1)]; [exact (Easy e q' ls X1 X2 X3 X4)|].
    destruct rest as [|c1 rest]; [congruence|]. destruct (Way (flip c1 :: rest) eq_refl) as [(e & q' & ls & X1 & X2 & X3 & X4)|(l2 & p2 & y2 & L2 & _ & Y2)]; [exact (Easy e q' ls X1 X2 X3 X4)|].
    rewrite L1 in L2. apply app_inj_tail in L2 as (<- & L2). injection L2 as <-. rewrite app_assoc in Y1, Y2. destruct (front_two _ _ _ _ _ _ _ _ Y1 Y2 (flip_ne c1)) as (t & Et). destruct (text_now p1 lin h _ Gd Eh El Cm Lb) as (T1 & T2).
    rewrite L1. split; [|split].
    + apply Forall_app. split; [eapply Forall_impl; [|exact M1]; intros g (_ & N); exact N|]. constructor; [|constructor]. rewrite T1. intros X. apply app_eq_nil in X as (X & _). exact (head_some _ _ X).
    + exists t. rewrite map_app, concat_app. cbn [map concat]. rewrite app_nil_r. exact Et.
    + intros k g E. destruct (Nat.eq_dec k (length l1)) as [->|Ne].
      2: { left. assert (L : k < length l1) by (pose proof (nth_lt _ _ _ E) as X; rewrite length_app in X; cbn in X; lia). rewrite nth_error_app1 in E by exact L. rewrite Forall_forall in M1. exact (proj1 (M1 g (nth_error_In _ _ E))). }
      rewrite nth_error_app2, Nat.sub_diag in E by lia. injection E as <-. right. split; [rewrite length_app; cbn; lia|]. exists (c1 :: rest). split; [exact Nr|]. rewrite <- T2.
      destruct (so_some K w h Eh) as (lin' & El' & [(_ & Sh & _)|(X & _)]); [|congruence]. rewrite El in El'. injection El' as <-.
      unfold whole_text. cbn [fst snd]. rewrite Sh at 1. cbn [shape hx_eom]. rewrite Sh, (front_shape _ _ _ (proj1 (front_headed _))). unfold body_now. rewrite Eq, Er. reflexivity.
Qed.
(** ** The request of a whole message (IV869)

    It is the request that is read from the text, and it is in [FwdMore]
    with the client's: more than [FwdCorr], from the record of HAProxy. *)
Theorem made_whole n k g : nlog K Q kf cap (begin K Q false B) s l n -> nth_error log k = Some g -> hx_eom (snd g) = true ->
  exists i q a c, nth_error (n_att n) k = Some i /\ nth_error qs i = Some q /\ ser_ok q = true /\ ReqOctets strict (text g) a c /\ ser_ok a = true /\ FwdMore q a /\ HapRelay.meth_of (snd g) = req_method a.
Proof.
  intros Nl E Em. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & _ & Fw). destruct (Fw k g E) as (i & Ei & _ & w0 & Ew & So). destruct (so_some K w0 _ So) as (lin & El & Cs). destruct g as [p h]. cbn [snd] in *.
  destruct Cs as [(_ & Hh & _)|(Sd & Dh)]; [rewrite Hh in Em; discriminate Em|].
  destruct (seen_held K Kok Kq C kf OK QOK IO HR cap Hcap qs B s l z v Pq LB R Wr Lq Fl Live i w0 Ew Sd) as (q & lin0 & Eq & H & Dt & Fq). rewrite (he_line _ _ _ _ H) in El. injection El as <-. unfold rec_now in Dh.
  pose proof Pq as Pq1. rewrite Forall_forall in Pq1. destruct (Pq1 q (nth_error_In _ _ Eq)) as (Ok & Nc & NT). set (c := HRec lin0 (d_hdrs K w0) (d_flags K w0) (d_body K w0) (d_data K w0)) in *.
  destruct (held_good _ _ _ _ Ok H Fq (d_data K w0)) as (G & Sn & Kp). fold c in G, Sn. destruct (w_request p _ _ G Sn Dh) as (Oa & o & HW & _ & Rd). destruct (d_message _ _ Dh) as (Dom & _).
  assert (S : HapOptions.Sent p c q (fwd_request p c)).
  { split; [exact Ok|exact (he_hdrs _ _ _ _ H)|exact Fq|exact Dom|exact (he_u _ _ _ _ H)|exact G|reflexivity|exact (corr_rec p q c Ok (he_m _ _ _ _ H) (he_u _ _ _ _ H) Dt Kp)|exact Oa]. }
  exists i, q, (fwd_request p c). eexists. split; [exact Ei|]. split; [exact Eq|]. split; [exact Ok|]. split; [unfold text; cbn [fst snd]; rewrite HW; exact (octets_all _ _ _ Rd)|]. split; [exact Oa|]. split; [exact (sent_more _ _ _ _ S)|].
  rewrite (d_shape _ _ Dh). reflexivity.
Qed.
End SRC.
