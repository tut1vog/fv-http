(** * QA-IV (file DeltaPart): a request that is there in part

    The pilot's projection ([DeltaTwo.twoV]) can show only messages that
    are whole ([DeltaFinal.part_front]).  Here the downstream connection is
    shown as it stands: a request that is still being written, as far as it
    was written, with nothing said of its content; and the one that the
    server is reading, as far as [QAPace.at_hand] says.

    - [partV], [twoP]: this projection.  It reads only events and the
      server's place;
    - [part_run]: for rounds that are over and leave both connections open
      ([DeltaSerial.open_round]), and any front part of the next request,
      as written, come in, and examined: there is an execution of the base,
      of a rule of the same program, that is seen so ([tailed]).

    No implementation is mentioned. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops.
From FvHttp Require Import HSXObs HSXNormal XOneView XOne XOneH1B XTwo XTwoEx UHfx UHfx2 QAFrame QAPace.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation span := (nat * nat)%type.

(** ** The projection *)
Section View.
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin) (vn : hv).
(** [vn]: the content of a message of which nothing is said. *)
Definition wrowP (t : list xev) (x : qinst) : span * option nat * hv :=
  ((qi_at x, Nat.min (qi_at x + length (qi_text x)) (length (outs ToServer t))), Some (qi_num x), if sent_out t x then snd (wrowV vq x) else vn).
Definition next_row (n : nat) (ip : option span) : list (nat * st) := match ip with Some _ => [(n, Going)] | None => [] end.
Definition partV (t : list xev) (ip : option span) : hobs :=
  let o := hopV vq vr org t in let n := length (takes t) in
  HObs (BDir (map (wrowP t) (begun t)) (br (hq o)) (option_map (fun a => (a, Some n, vn)) ip) true true) (hr o) (hcomp o) (hcq o) (hcr o)
    (hsq o ++ next_row n ip) (hsr o ++ next_row n ip) (hpc o) (hps o) (hclose o).

(** What the rounds show, with a front part of the next request behind. *)
Definition tailed (o : hobs) (a n w : nat) (whole : option hv) (z : nat) : hobs :=
  let ip := if 0 <? z then Some (a, a + z) else None in
  HObs (BDir (bw (hq o) ++ [((a, a + w), Some n, match whole with Some v => v | None => vn end)]) (br (hq o)) (option_map (fun s => (s, Some n, vn)) ip) true true) (hr o) (hcomp o)
    (hcq o ++ [(n, match whole with Some _ => Ended | None => Going end)]) (hcr o ++ [(n, Going)]) (hsq o ++ next_row n ip) (hsr o ++ next_row n ip) (hpc o) (hps o) (hclose o).

Lemma find_app {T : Type} (p : T -> bool) l l' : find p (l ++ l') = match find p l with Some x => Some x | None => find p l' end.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (p x); [reflexivity|exact IH]. Qed.

(** ** One connection *)
Section Side.
Variables (X : list xev) (ql : list (request * bytes)) (rl : list (list item)).
Hypotheses (Sd : Side X ql rl) (Ft : Fit ql rl).
Variables (q : request) (u wu au : bytes).
Local Abbreviation n := (length ql).
Local Abbreviation a := (length (qtext ql)).
Definition tail_ev : list xev := [XcStart n q u a; XcWrite wu; XsArrive au].
Local Abbreviation Y := (X ++ tail_ev).
Hypotheses (Wu : exists v, u = wu ++ v) (Wn : wu <> []).
Lemma tail_facts : begun Y = begun X ++ [mkQinst n q u a] /\ gens Y = gens X /\ takes Y = takes X /\ reads_in Y = reads_in X /\ outs ToServer Y = qtext ql ++ wu /\ outs ToClient Y = outs ToClient X /\ c_over Y = false /\ s_over Y = false /\ dropped Y = [] /\
  existsb (fun e => match e with XcClose => true | _ => false end) Y = false.
Proof.
  destruct (still_over _ (si_still _ _ _ Sd)) as (O1 & O2 & O3 & O4). pose proof (si_out _ _ _ Sd) as So. unfold c_over, s_over, dropped, begun, gens, takes, reads_in, outs in *. rewrite !existsb_app, !flat_map_app, O1, O2, O3, O4, So. cbn. rewrite !app_nil_r. repeat split; reflexivity.
Qed.
Lemma low_num x : In x (begun X) -> qi_num x < n /\ qi_at x + length (qi_text x) <= a.
Proof. rewrite (si_begun _ _ _ Sd). intros I. pose proof (qins_end _ _ _ _ I). apply qins_in in I as (? & _). cbn in *. lia. Qed.
Theorem side_part z : z <= length wu -> partV Y (if 0 <? z then Some (a, a + z) else None) =
  tailed (obs vq vr org ql rl) a n (length wu) (if length u <=? length wu then Some (vq (length u - length (req_body q)) q) else None) z.
Proof.
  intros Lz. destruct tail_facts as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10). destruct Wu as (v & Eu). assert (Lu : length u = length wu + length v) by (rewrite Eu; apply length_app).
  pose proof (side_obs vq vr org _ _ _ Sd Ft) as So. unfold tailed. rewrite <- So. unfold partV, hopV. cbn [hq hr hcomp hcq hcr hsq hsr hpc hps hclose bw br bp].
  destruct (still_over _ (si_still _ _ _ Sd)) as (O1 & O2 & O3 & O4). rewrite F1, F2, F3, F4, F7, F8, F9, F10, O1, O2, O3, O4, !map_app. cbn [map qi_num].
  assert (Nt : length (takes X) = n) by (rewrite (si_takes _ _ _ Sd), length_map, (si_begun _ _ _ Sd), <- (length_map qi_num), qins_nums; apply length_seq). rewrite Nt.
  assert (So1 : forall x, In x (begun X) -> sent_out Y x = true /\ sent_out X x = true).
  { intros x I. destruct (low_num x I) as (_ & L). unfold sent_out. rewrite F5, (si_out _ _ _ Sd), length_app. split; apply Nat.leb_le; lia. }
  assert (Fi : final_in Y n = false).
  { unfold final_in. rewrite F4, (si_reads _ _ _ Sd), (si_gens _ _ _ Sd). apply not_true_iff_false. intros E. apply existsb_exists in E as (y & I & E). apply in_map_iff in I as (g & <- & I). apply gins_in in I as (l & _ & Nl & _). apply andb_true_iff in E as (E & _). apply Nat.eqb_eq in E. cbn in E. rewrite E, Nat.sub_0_r in Nl.
    assert (n < length rl) by (apply nth_error_Some; congruence). pose proof (Forall2_length Ft). lia. }
  assert (Sn : sent_out Y (mkQinst n q u a) = (length u <=? length wu)).
  { unfold sent_out. cbn [qi_at qi_text]. rewrite F5, length_app. destruct (Nat.leb_spec (length u) (length wu)); [apply Nat.leb_le|apply Nat.leb_gt]; lia. }
  assert (Mt : (forall i, smeth Y i = smeth X i) /\ (forall g, In g (gens X) -> cmeth Y (ri_group g) = cmeth X (ri_group g))).
  { split; [intros i; unfold smeth; rewrite F3; reflexivity|]. intros g I. rewrite (si_gens _ _ _ Sd) in I. apply gins_in in I as (l & _ & Nl & _). rewrite Nat.sub_0_r in Nl. assert (L : ri_group g < n) by (rewrite (Forall2_length Ft); apply nth_error_Some; congruence).
    unfold cmeth. rewrite F1, find_app. destruct (find _ (begun X)) as [x|] eqn:E; [reflexivity|]. exfalso. assert (I : In (ri_group g) (map qi_num (begun X))) by (rewrite (si_begun _ _ _ Sd), qins_nums; apply in_seq; lia).
    apply in_map_iff in I as (x & Ex & I). pose proof (find_none _ _ E x I) as Q. cbn beta in Q. rewrite Ex, Nat.eqb_refl in Q. discriminate Q. }
  f_equal.
  - f_equal. f_equal.
    + apply map_ext_in. intros x I. unfold wrowP. rewrite (proj1 (So1 x I)). destruct (low_num x I) as (_ & L). rewrite F5, length_app, Nat.min_l by lia. reflexivity.
    + unfold wrowP. rewrite Sn. cbn [qi_at qi_num qi_text wrowV snd qi_req]. rewrite F5, length_app, Nat.min_r by lia. destruct (length u <=? length wu); reflexivity.
  - f_equal; apply map_ext_in.
    + intros g _. unfold growV. rewrite (proj1 Mt). reflexivity.
    + intros y I. unfold rrowV. rewrite (si_reads _ _ _ Sd) in I. apply in_map_iff in I as (g & <- & I). cbn [readof rd_owner]. rewrite (proj2 Mt g I). reflexivity.
  - rewrite Sn. f_equal; [apply map_ext_in; intros x I; destruct (So1 x I) as (-> & ->); reflexivity|]. destruct (length u <=? length wu); reflexivity.
  - rewrite Fi. f_equal. apply map_ext. intros x. unfold final_in. rewrite F4. reflexivity.
  - f_equal. f_equal. apply map_ext. intros k. unfold final_out. rewrite F2, F6. reflexivity.
Qed.
End Side.
End View.

(** ** Both hops *)
Section Two.
Variables (cd cu : ccfg) (sd su : scfg) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (P3 : k_lv sd = Must) (P4 : c_persist cu = true) (P5 : k_persist su = true) (P6 : k_lv su = Must).
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin) (vn : hv).
Local Abbreviation F := (h1_front cd sd).
Local Abbreviation G := (relay_prog cd sd Send Pass).
Local Abbreviation Run := (PRun G cu su jfresh).
Definition with_ta (o : two hobs hobs) (x : hobs) : two hobs hobs := Two x (tb o) (fq o) (fqc o) (fo o) (fr o) (frc o) (fx o) (fd o).
Definition twoP (t : list (pev F)) (ip : option span) : two hobs hobs := with_ta (twoV cd sd vq vr org t) (partV vq vr org vn (down_ev (F := F) t) ip).

(** [w] octets of the next request are written, [i] came in, [z] were
    examined. *)
Theorem part_run l q u cl w i z : Valid (k_proxy sd) (k_proxy su) Send Pass l -> Clean l -> Forall open_round l ->
  ReqOctets strict u q cl -> req_trailers q = [] -> z <= i <= w -> 0 < w <= length u ->
  exists t s g x y, Run t s /\ Ordinary (down_ev (F := F) t) /\ Ordinary (up_ev (F := F) 0 t) /\ Straight cd sd t /\
    Paced (QARead.std sd) by_text cd sd g (p_dn s) x y /\ erase g = down_ev (F := F) t /\
    twoP t (at_hand (snd (p_dn s)) x y) = with_ta (pict vq vr org l)
      (tailed vn (ta (pict vq vr org l)) (length (qtext (map dq l))) (length l) w (if length u <=? w then Some (vq (length u - length (req_body q)) q) else None) z).
Proof.
  intros V Cn Op U Tr Lz Lw. destruct (serial cd cu sd su Send Pass P1 P2 P3 P4 P5 P6 l V) as (t0 & (Sh & s0 & bu & R0 & B & W1 & W2) & At).
  destruct (At Op) as (gd & wd & gu & wu & R). destruct (valid_fit sd su Send Pass l V) as (F1 & F2).
  set (A := gtexts (map x_dit l)) in *. set (O := qtext (map dq l)) in *. set (se := map x_q l) in *.
  assert (Ln : length se = length (map dq l)) by (unfold se; rewrite !length_map; reflexivity).
  set (wt := firstn w u). set (ar := firstn i u). assert (Lwt : length wt = w) by (apply firstn_length_le; lia). assert (Lar : length ar = i) by (apply firstn_length_le; lia).
  assert (P : Path cd sd (restK A O se gd, restS A O se wd) (tail_ev (map dq l) q u wt ar)
    (mkCconn A [] EOpen (se ++ [q]) [q] gd (O ++ wt) (skipn w u) (if says_close (req_fields q) then MQuiet else MSend), mkSconn (O ++ ar) ar EOpen (map Took se) Reading false (length se) wd A [] WOpen [])).
  { unfold tail_ev. rewrite <- Ln. eapply PA_cons; [exact (start_step cd sd P1 A O se gd wd q u cl U)|]. eapply PA_cons.
    { split; [|split; [reflexivity|]].
      - unfold Occurs. cbn. split; [split; [destruct (says_close _); [right|left]; reflexivity|exists (skipn w u); symmetry; apply firstn_skipn]|]. split; [exists []; symmetry; apply app_nil_r|intros _ E; discriminate E].
      - cbn. exists (skipn w u). symmetry. apply firstn_skipn. }
    unfold xapply. cbn [kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]. eapply PA_cons.
    { split; [|split; [reflexivity|exact I]]. unfold Occurs. cbn. split; [split; [reflexivity|discriminate]|]. split; [|intros _ E; discriminate E].
      exists (firstn (w - i) (skipn i u)). rewrite <- app_assoc. f_equal. unfold wt, ar. rewrite <- (firstn_skipn i (firstn w u)), firstn_firstn, Nat.min_l by lia. f_equal. rewrite skipn_firstn_comm. reflexivity. }
    unfold xapply. cbn [kapply sapply fst snd restS s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre app]. rewrite ?Lwt. exact (PA_nil _ _ _). }
  set (tl := tail_ev (map dq l) q u wt ar) in *. assert (Ng : Forall (fun e => ev_gens e = []) tl) by (repeat constructor).
  pose proof (down_path cd cu sd su Send Pass t0 _ tl _ _ P Ng R) as R'. set (t := t0 ++ map (PDown (F := F)) tl) in *.
  match type of R' with PRun _ _ _ _ _ ?s1 => set (s := s1) in * end.
  assert (Rec : holds t = holds t0 /\ picks t = picks t0 /\ sends t = sends t0 /\ gives t = gives t0 /\ down_ev (F := F) t = @app xev (down_ev (F := F) t0) tl /\ up_ev (F := F) 0 t = up_ev (F := F) 0 t0).
  { unfold t. destruct (records_kept F t0 (map (PDown (F := F)) tl)) as (-> & -> & -> & -> & -> & X). rewrite X. destruct (of_down cd sd tl) as (-> & -> & -> & -> & -> & ->). rewrite !app_nil_r. repeat split. }
  destruct Rec as (E1 & E2 & E3 & E4 & E5 & E6).
  pose proof (h1_down _ _ _ _ _ _ _ R') as D. rewrite E5 in D. cbn [p_dn s] in D.
  destruct (tail_facts (down_ev t0) (map dq l) (map x_dit l) (sw_dn _ _ _ _ Sh) q u wt ar) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10). fold tl in T1, T2, T3, T4, T5, T6, T7, T8, T9, T10.
  assert (Sp : spos (snd (p_dn s)) = length O) by (unfold spos; cbn; rewrite length_app; lia).
  destruct (ex_ord cd sd su Send Pass l t0 V Sh) as (O1 & O2).
  exists t, s. exists (if 0 <? z then map inl (down_ev (F := F) t0 ++ tl) ++ [inr (Looked (length O + z))] else map inl (down_ev (F := F) t0 ++ tl)), (length O + z), (length O).
  split; [exact R'|]. rewrite E5, E6. split; [|split; [exact O2|split; [|split; [|split]]]].
  - destruct O1 as (C1 & (M & M1 & M2)). split; [apply Forall_app; split; [exact C1|repeat constructor; exact Tr]|]. exists M. split; [intros x I; apply M1; rewrite <- T3; exact I|intros g0 I; apply M2; rewrite <- T2; exact I].
  - pose proof (ex_straight cd cu sd su Send Pass l t0 s0 V Cn Sh R0) as [S1 S2 S3 S4]. split; rewrite ?E1, ?E2, ?E3, ?E4; auto.
    intros x s1 I. destruct (S3 x s1 I) as (k & h & n & r & X1 & X2 & X3 & X4 & X5). exists k, h, n, r. do 4 (split; [assumption|]). unfold SentFor in *. rewrite E1, E3. exact X5.
  - destruct (Nat.ltb_spec 0 z) as [Lz0|Lz0].
    + assert (Q : Paced (QARead.std sd) by_text cd sd (map inl (down_ev (F := F) t0 ++ tl) ++ [inr (Looked (length O + z))]) (p_dn s) (length O + z) (spos (snd (p_dn s)))); [|rewrite Sp in Q; exact Q].
      apply (pace_look cd sd _ _ (mkQinst (length (map dq l)) q u (length O)) _ D); rewrite ?Sp; cbn [qi_at qi_text].
      * left. reflexivity.
      * rewrite T1. apply in_or_app. right. left. reflexivity.
      * symmetry. exact Sp.
      * change (spos (snd (p_dn s)) <= length O + z <= length (ins ToServer (@app xev (down_ev (F := F) t0) tl))). rewrite Sp, <- (ins_state ToServer _ _ _ _ D). cbn. rewrite length_app. lia.
      * lia.
    + assert (z = 0) as -> by lia. rewrite Nat.add_0_r. pose proof (pace_lift (QARead.std sd) by_text cd sd _ _ (QARead.run_embeds _ _ _ _ D)) as Q. change (snd _) with (snd (p_dn s)) in Q. rewrite Sp in Q. exact Q.
  - destruct (0 <? z); unfold erase; rewrite ?flat_map_app; cbn; rewrite ?app_nil_r; exact (erase_lift _).
  - rewrite <- (shows_two cd cu sd su Send Pass vq vr org l t0 s0 bu V Sh R0 B W1 W2) at 1.
    assert (Eo : with_ta (twoV cd sd vq vr org t) (ta (twoV cd sd vq vr org t0)) = twoV cd sd vq vr org t0).
    { unfold twoV, with_ta, pairsV, relV, rel_ofV, dispV, pick_srcV, hand_srcV. cbn. rewrite E1, E2, E3, E4, E6. reflexivity. }
    unfold twoP. rewrite <- Eo. unfold with_ta. cbn [tb fq fqc fo fr frc fx fd]. f_equal.
    assert (Eh : at_hand (snd (p_dn s)) (length O + z) (length O) = if 0 <? z then Some (length O, length O + z) else None).
    { unfold at_hand. rewrite Sp. cbn [p_dn s snd s_mode]. destruct (Nat.ltb_spec 0 z), (Nat.ltb_spec (length O) (length O + z)); auto; lia. }
    rewrite Eh, E5. cbn [ta pict].
    replace (length l) with (length (map dq l)) by apply length_map. unfold O, tl.
    rewrite (side_part vq vr org vn (down_ev t0) (map dq l) (map x_dit l) (sw_dn _ _ _ _ Sh) F1 q u wt ar (ex_intro _ (skipn w u) (eq_sym (firstn_skipn w u))) z ltac:(lia)), Lwt. reflexivity.
Qed.
End Two.

(** ** Rounds that need not end the connection *)
Definition reopen (x : round) : round := Round (x_q x) (x_u x) (x_a x) (x_v x) (x_up x) (x_dn x) false false.
Definition Stays (px pu : bool) (x : round) : Prop :=
  (ReqOctets strict (x_u x) (x_q x) false /\ ReqPersists px (x_q x) /\ Forall (fun y : item => RspOctets rstrict (req_method (x_q x)) (snd y) (fst y) CKeep) (x_dit x)) /\
  (ReqOctets strict (x_v x) (x_a x) false /\ ReqPersists pu (x_a x) /\ Forall (fun y : item => RspOctets rstrict (req_method (x_a x)) (snd y) (fst y) CKeep) (x_up x)).
Lemma group_keep m l k : Group m l k -> Forall (fun y : item => RspOctets rstrict m (snd y) (fst y) CKeep) l -> Group m l CKeep.
Proof. induction 1 as [r u k R I L N T|r u l k R I S T _ IH]; intros H; inversion_clear H as [|? ? H1 H2]; [apply Gr_last; auto; discriminate|apply Gr_mid; auto]. Qed.
Lemma leg_open px q u l e : Leg px q u l e -> ReqOctets strict u q false -> ReqPersists px q -> Forall (fun y : item => RspOctets rstrict (req_method q) (snd y) (fst y) CKeep) l -> Leg px q u l false.
Proof. intros (T & cl & k & _ & G & _) U P F. split; [exact T|]. exists false, CKeep. split; [exact U|]. split; [exact (group_keep _ _ _ G F)|auto]. Qed.
Theorem reopen_valid px pu Send Pass l : Valid px pu Send Pass l -> Forall (Stays px pu) l -> Valid px pu Send Pass (map reopen l) /\ Forall open_round (map reopen l).
Proof.
  intros V. induction V as [|l x V IH Op [D U Sn Ps]]; intros H; [split; constructor|]. apply Forall_app in H as (H & Hx). destruct (Forall_inv Hx) as ((A1 & A2 & A3) & (B1 & B2 & B3)). destruct (IH H) as (IV & IO).
  rewrite map_app. cbn [map]. split; [|apply Forall_app; split; [exact IO|repeat constructor]]. apply V_snoc; [exact IV|exact IO|]. split.
  - exact (leg_open _ _ _ _ _ D A1 A2 A3).
  - exact (leg_open _ _ _ _ _ U B1 B2 B3).
  - exact Sn.
  - replace (map x_up (map reopen l ++ [reopen x])) with (map x_up (l ++ [x])) by (rewrite !map_app, map_map; reflexivity). rewrite length_map. exact Ps.
Qed.
Lemma reopen_same (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) org l : pict vq vr org (map reopen l) = pict vq vr org l /\ map dq (map reopen l) = map dq l /\ (Clean l -> Clean (map reopen l)).
Proof. unfold pict, Clean. rewrite !map_map, length_map. repeat split; tauto. Qed.
