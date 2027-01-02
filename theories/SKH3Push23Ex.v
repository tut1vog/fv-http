(** * SK-Q7-E2-C (file SKH3Push23Ex): executions for the move to SD 2.3

    - [gap_t], [gap_regression]: the connection of [FSH3Use.ahead_], that
      SKH3PushServe had no record of.  The client writes a frame of an
      unknown type, and the server answers before it reads the request.  It
      conforms, its response is used, and every beginning is [Trusted_of].
      SK calls it wrong, and only by [Only_opened];
    - [duty_strict]: the server there keeps [Comes], and neither [Hears] nor
      the duty of SK;
    - [late_h], [late_none]: with [StreamG] there is a conforming connection
      where the client opens stream 4, the server answers on stream 0, and
      then the client asks there and uses what came.  Every account of it is
      a desync, in each of the four readings.  It does not conform with
      [ByteG];
    - [full_t], [full_same], [full_formal]: the whole connection of
      [SKH3PushServeEx.fullc] is in the domain of FS, in either order, at
      each level and under each timing; its account here is that of SK; the
      response to the request and the pushed one are both used; the promise
      is decoded first; every beginning is [Trusted_of], and it is of a server
      that goes by what it sees;
    - [usual_both]: [FSH3Push23Ex.usual_], with valid messages and a client
      that looks at the promised request, and the server of it in SK's
      interface, which is one here;
    - [pairs_trusted]: two pushes side by side, a Push ID that is promised on
      two streams, a use before the promise has come, a cancelled push, one
      that is reset, GOAWAY; and, with [AnyOrder], the push stream written
      and read before the promise is.

    These are executions of the model, and say nothing of what some software
    does.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HXMade3Put HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex TRTalk FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Msg FSH3Done FSH3Entry FSH3Ident FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushServe FSH3PushCheck FSEarly FSH3Push23Ex FSH3PushMsgEx FS23Fields FS23Nine FS23Trust SKH3Push23 SKH3Push23Serve.
From FvHttp Require SKH3Push SKH3PushServe SKH3PushEx SKH3PushServeEx SKH2PushServe FSH3Use HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.
Local Abbreviation fields2 := HFXH2PairEx.fields2.

(** ** Checks *)
Definition lane1 (c : list cev) (i : nat) (n : tx) : bool := (negb (on_request i) || tx_eqb n (TReq i)) && (negb (own_uni i) || match SKH3Push.header_of (heard AtClient i (xs c)) with Some q => tx_eqb n (TPush q) | None => true end).
Definition laneb (t : list qev) : bool := forallb (fun e => match e with QTake i _ n => lane1 (conn t) i n | _ => true end) t.
Lemma laneb_ok t : laneb t = true -> By_lane t.
Proof.
  intros H i u n T. pose proof (proj1 (forallb_forall _ _) H _ T) as F. cbn in F. apply andb_true_iff in F as [A B]. split.
  - intros Q. destruct (on_request i); [apply tx_eqb_is; exact A|discriminate Q].
  - intros q [U S]. apply heads_is in S. destruct (own_uni i); [|discriminate U]. rewrite S in B. apply tx_eqb_is. exact B.
Qed.
Definition unseenb (a : list qev) (e : qev) : bool := match e with QMake (Some (TReq i)) => negb (arrived i (conn a)) | _ => false end.
Lemma comesb_ok t : some_at unseenb [] t = false -> Comes t.
Proof.
  intros N a i b E. destruct (arrived i (conn a)) eqn:A; [reflexivity|]. rewrite <- N. apply (some_is _ (fun a e => unseenb a e = true)); [reflexivity|]. exists a, (QMake (Some (TReq i))), b. split; [exact E|]. cbn. now rewrite A.
Qed.
Definition untoldb (a : list qev) (e : qev) : bool := match e with QTake _ _ (TPush q) => negb (toldb q (conn a)) | _ => false end.
Lemma waitsb_ok t : some_at untoldb [] t = false -> Waits t.
Proof.
  intros N a i u q b E. apply toldb_is. destruct (toldb q (conn a)) eqn:T; [reflexivity|]. rewrite <- N. apply (some_is _ (fun a e => untoldb a e = true)); [reflexivity|]. exists a, (QTake i u (TPush q)), b. split; [exact E|]. cbn. now rewrite T.
Qed.
Lemma serves_by P o v r cfg t : runsq t -> PushConf P o v r cfg (conn t) -> some_at (misfiled (mineq t)) [] (mineq t) = false -> some_at unseenb [] t = false -> Serves23 P o v r cfg (mineq t).
Proof. intros R C F H. split; [exact (proj1 (proj2 (conn_ends _ _ _ _ _ t R) C))|]. split; [exact (filedb_ok _ F)|apply comes_mine, comesb_ok, H]. Qed.
Theorem trusted_by P o v r cfg qr cc sc t : FSH3PushMsg.Linked P o v r cfg t -> astrayb RUse t = false -> forall x y, t = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof. intros K A. exact (safe_trusted P o v r cfg qr cc sc t K (astray_not _ _ A)). Qed.

Definition takeb (i p : nat) (n : tx) (t : list qev) : bool := existsb (fun e => match e with QTake i' p' n' => (i' =? i) && (p' =? p) && tx_eqb n' n | _ => false end) t.
Lemma takeb_ok i p n t : takeb i p n t = true -> Takes t i p n.
Proof. intros H. apply existsb_exists in H as (e & I & Q). destruct e; try discriminate Q. rewrite !andb_true_iff, !Nat.eqb_eq in Q. destruct Q as [[-> ->] Q]. apply tx_eqb_is in Q as ->. exact I. Qed.

(** ** An answer before the request was read (T96 to T98) *)
Definition gap_t : list qev := new FSH3Use.ahead_x.
Theorem gap_linked o v : FSH3PushMsg.Linked none o v ByteG plain gap_t.
Proof.
  destruct (next_ahead v) as (C & O & _). pose proof C as ((s & W) & Cc). assert (Ec : conn gap_t = TRMade3.conn FSH3Use.ahead_x) by apply new_conn. split; [apply goes_qrun; vm_compute; reflexivity|].
  rewrite Ec. split; [exact (conf_push _ _ _ _ _ Cc)|]. split; [apply labelledb_ok; vm_compute; reflexivity|exact O].
Qed.
Theorem gap_regression o v qr cc sc : conn gap_t = FSH3Use.ahead_ /\ Takes gap_t 0 7 (TReq 0) /\ (forall x y, gap_t = x ++ y -> Trusted_of qr cc sc Http3 x) /\
  (forall rd, SKH3Push.QAstray (crd rd) (cand gap_t)) /\ Only_opened gap_t /\
  (exists B, Kept (Serves23 none o v ByteG plain) B /\ One_way viewq B /\ B gap_t) /\ forall rd, ~ exists rt st, SKH3Push.qunder rt = FSH3Use.ahead_ /\ SKH3Push.QRun rt st /\ SKH3PushServe.Serves3 rd rt.
Proof.
  pose proof (gap_linked o v) as K. pose proof K as ((s & R) & C & _). split; [vm_compute; reflexivity|]. split; [vm_compute; tauto|]. split; [apply (trusted_by _ _ _ _ _ _ _ _ _ K); vm_compute; reflexivity|].
  assert (Oo : Only_opened gap_t).
  { exists 0, 7, 0, 0, (map QConn (FSH3Runs.greet ++ [FSH3Use.strange; CX (XArrive AtClient 0 2)])). split; [vm_compute; tauto|]. split; [apply owner_is; vm_compute; reflexivity|]. split; [apply made_is; vm_compute; reflexivity|].
    split; [apply openedb_is; vm_compute; reflexivity|apply unbegun; vm_compute; reflexivity]. }
  split; [intros rd; apply (astray_exact rd _ s R (joint_sound _ _ _ _ _ _ C)); now right|]. split; [exact Oo|]. split; [|exact SKH3PushServeEx.ahead_no_record].
  apply serves_served; [now exists s|]. apply serves_by; [now exists s|exact C|vm_compute; reflexivity|vm_compute; reflexivity].
Qed.
Theorem duty_strict : Comes gap_t /\ ~ Hears gap_t /\ ~ SKH3Push.TimelyReq (cand gap_t).
Proof.
  assert (N : ~ Hears gap_t).
  { intros H. apply (H (map QConn (FSH3Runs.greet ++ [FSH3Use.strange; CX (XArrive AtClient 0 2)])) 0 (skipn (len FSH3Runs.greet + 3) gap_t)); vm_compute; reflexivity. }
  split; [apply comesb_ok; vm_compute; reflexivity|]. split; [exact N|]. intros G. exact (N (heard_hears _ G)).
Qed.

(** ** An answer on a stream that the client has not yet written on (T98) *)
Definition late_c : list cev := FSH3Runs.greet ++ say_q 4 x62 qb ++ [CX (XArrive AtClient 4 13); say_h 0; say_d 0; fin_ 0] ++ say_q 0 x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0].
Definition late_h : list qev := map QConn late_c ++ [QTake 0 7 (TReq 0)].
Theorem late_conf o v : PushConf lanes_p o v StreamG plain late_c.
Proof.
  apply (push_plain _ _ _ _ (fun _ => None)); [vm_compute; reflexivity|push_play| |vm_compute; constructor|unit_lanes].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, a, b; vm_compute; reflexivity.
Qed.
Lemma late_lawful o v : Lawful_hist lanes_p o v StreamG plain late_h.
Proof.
  assert (E : conn late_h = late_c) by (vm_compute; reflexivity). split; [|split; [rewrite E; apply late_conf|split; [apply labelledb_ok; vm_compute; reflexivity|apply no_done3; vm_compute; reflexivity]]].
  assert (G : goes_q (file late_h) = true) by (vm_compute; reflexivity). apply goes_qrun in G as (s & G). apply forget_hist in G. exists s. replace late_h with (forget (file late_h)); [exact G|vm_compute; reflexivity].
Qed.
Theorem late_none o v : Lawful_hist lanes_p o v StreamG plain late_h /\ By_lane late_h /\ (forall rd t, forget t = late_h -> runsq t -> AstrayQ rd t) /\
  (forall t, forget t = late_h -> FSH3PushMsg.Linked lanes_p o v StreamG plain t -> Viol23 t) /\ forall o' v', ~ PushConf lanes_p o' v' ByteG plain late_c.
Proof.
  set (c1 := FSH3Runs.greet ++ say_q 4 x62 qb ++ [CX (XArrive AtClient 4 13)]). set (c2 := [fin_ 0] ++ say_q 0 x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0]).
  assert (A : forall rd t, forget t = late_h -> runsq t -> AstrayQ rd t).
  { intros rd t F (s & R). assert (Ec : conn t = (c1 ++ [say_h 0]) ++ say_d 0 :: c2) by (rewrite <- forget_conn, F; vm_compute; reflexivity). destruct (conn_back _ _ _ _ Ec) as (a & x & b & Et & Ea & X).
    destruct x as [src|k c|c|j op|j p n]; cbn in X; try discriminate X; injection X as X; subst c; [|rewrite Et in R; apply conn_rule in R; discriminate R].
    apply (unopened_astray rd t s a k 0 data_t (UFrame (FData (B "abc"))) None b 7 R Et).
    - rewrite Ea. vm_compute. lia.
    - rewrite Ea. intros O. apply openedb_is in O. vm_compute in O. discriminate O.
    - assert (T : Takes late_h 0 7 (TReq 0)) by (apply in_or_app; right; now left). rewrite <- F in T. apply in_flat_map in T as (e & I & J). destruct e; cbn in J; try (destruct J as [J|[]]; discriminate J); [destruct J|]. destruct J as [J|[]]. now injection J as -> -> ->. }
  split; [apply late_lawful|]. split; [apply laneb_ok; vm_compute; reflexivity|]. split; [exact A|]. split.
  - intros t F K. apply (push_verdict _ _ _ _ _ _ K). exact (A RUse t F (proj1 K)).
  - intros o' v' C. assert (X : arrived 0 c1 = true).
    { apply (byte_come lanes_p o' v' ByteG plain late_c eq_refl C). exists head_t, (UFrame (FHeaders blk_ok)), (Some (fst (fst HFXH2PairEx.ans))), (say_d 0 :: c2). split; [vm_compute; reflexivity|split; reflexivity]. }
    vm_compute in X. discriminate X.
Qed.

(** ** Whole connections with a push that is used (T100) *)
Local Abbreviation fullc := SKH3PushServeEx.fullc.
Theorem full_conf o v r : PushConf lanes_p o v r plain fullc.
Proof.
  apply (push_plain _ _ _ _ (fun _ => Some SKH3PushServeEx.pushed_fs)); [vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
(** What an end reports as complete was ended and read. *)
Definition fin_in (w : HFH3Control.side) (i : nat) (t : list xev) : bool := existsb (fun e => match e with XFin u j => same_side u w && (j =? i) | _ => false end) t.
Fixpoint out_b (p c : list cev) : bool := match c with [] => true | e :: c => match e with
  | CDone w i => fin_in (opposite w) i (xs p) && SKH3PushServeEx.prefix2 (heard w i (xs p)) (said (opposite w) i (xs p)) && (len (heard w i (xs p)) =? len (said (opposite w) i (xs p))) | _ => true end && out_b (p ++ [e]) c end.
Lemma out_ok c : out_b [] c = true -> Read_out c.
Proof.
  intros H w i c1 c2 E. assert (G : forall p c0 a b, out_b p c0 = true -> c0 = a ++ CDone w i :: b -> Out_by w i (p ++ a)); [|exact (G [] c c1 c2 H E)]. clear. intros p c0 a. revert p c0. induction a as [|x a IH]; intros p c0 b H E; subst c0; cbn [app out_b] in H; apply andb_true_iff in H as [H H'].
  - rewrite app_nil_r. rewrite !andb_true_iff in H. destruct H as [[F Pr] L]. apply Nat.eqb_eq in L. split.
    + apply existsb_exists in F as (e & I & Q). destruct e; try discriminate Q. apply andb_true_iff in Q as [Q Q']. apply same_side_iff in Q as ->. apply Nat.eqb_eq in Q' as ->. exact I.
    + apply SKH3PushServeEx.prefix2_ok in Pr as (z & Ez). rewrite Ez, length_app in L. destruct z; [now rewrite app_nil_r in Ez|cbn in L; lia].
  - replace (p ++ x :: a) with ((p ++ [x]) ++ a) by (now rewrite <- app_assoc). exact (IH _ _ b H' eq_refl).
Qed.
Lemma full_out : Read_out fullc. Proof. apply out_ok. vm_compute. reflexivity. Qed.
(** The client uses all that it has read, as in the record of SK. *)
Definition back_use (e : SKH3Push.qev) : list qev := match e with SKH3Push.QTake i p (SKH3Push.TReq j) => [QTake i p (TReq j)] | SKH3Push.QTake i p (SKH3Push.TPush q) => [QTake i p (TPush q)] | _ => [] end.
Definition full_h : list qev := lab fullc ++ flat_map back_use SKH3PushServeEx.full3.
Definition full_t : list qev := file full_h.
Theorem full_same : cand full_t = SKH3PushServeEx.full3 /\ conn full_t = fullc. Proof. split; vm_compute; reflexivity. Qed.
Theorem full_formal o v r qr cc sc : rle r ByteG = true -> FSH3PushMsg.Linked lanes_p o v r plain full_t /\ (forall x y, full_t = x ++ y -> Trusted_of qr cc sc Http3 x) /\
  (exists B, Kept (Serves23 lanes_p o v r plain) B /\ One_way viewq B /\ B full_t) /\ Takes full_t 0 21 (TReq 0) /\ Takes full_t 7 9 (TPush 0) /\ By_lane full_t /\ Waits full_t /\
  Decoded_promise (conn full_t) 0 SKH3PushServeEx.pushed_fs /\ Known3 (conn full_t) 0 /\ Fit_request base3 (knows_ AtClient) SKH3PushServeEx.pushed_fs.
Proof.
  intros L. destruct full_same as [Es Ec]. assert (R : runsq full_t) by (apply goes_qrun; vm_compute; reflexivity).
  assert (K : FSH3PushMsg.Linked lanes_p o v r plain full_t) by (split; [exact R|]; rewrite Ec; split; [apply full_conf|split; [apply labelledb_ok; vm_compute; reflexivity|exact full_out]]).
  split; [exact K|]. split; [apply (trusted_by _ _ _ _ _ _ _ _ _ K); vm_compute; reflexivity|].
  split; [apply serves_served; [exact R|apply serves_by; [exact R|rewrite Ec; apply full_conf|vm_compute; reflexivity|vm_compute; reflexivity]]|].
  split; [apply takeb_ok; vm_compute; reflexivity|]. split; [apply takeb_ok; vm_compute; reflexivity|]. split; [apply laneb_ok; vm_compute; reflexivity|]. split; [apply waitsb_ok; vm_compute; reflexivity|]. rewrite Ec.
  assert (D : Decoded_promise fullc 0 SKH3PushServeEx.pushed_fs) by (apply known_decoded; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SKH3PushServeEx.full3_all)))))))))).
  split; [exact D|]. split; [|exact promised_get]. destruct (told_fields _ _ _ _ _ _ _ _ (full_conf o v r) D) as (i & txt & blk & I). apply (conf_known3 lanes_p o v r plain); [apply full_conf|]. now exists i, txt, blk, (Some SKH3PushServeEx.pushed_fs).
Qed.
(** With valid messages: in the widest domain of FS that has them. *)
Theorem usual_both o v r qr cc sc : FullPushConf lanes_p o v r plain KnownR base3 knows_ usual_ /\ (forall x y, usual_ = x ++ y -> Trusted_of qr cc sc Http3 x) /\ Takes usual_ 0 21 (TReq 0) /\ Takes usual_ 7 9 (TPush 0) /\ Heeds3 base3 (knows_ AtClient) usual_ /\ Decoded_promise (conn usual_) 0 (fields2 qb) /\
  (forall rd, SKH3PushServe.Serves3 rd (cand usual_) /\ SKH3PushServe.Client3 rd (cand usual_)) /\ exists B, SKH3PushServe.QKept SKH3Push.RMake B /\ pulled B usual_ /\ Good viewq (fun t => Booked t /\ Hears t) (pulled B).
Proof.
  pose proof (spoken_full o v r usual_ ltac:(now left) ltac:(right; vm_compute; discriminate)) as F. pose proof (full_linked _ _ _ _ _ _ _ _ _ F) as K. pose proof K as ((s & R) & C & _).
  split; [exact F|]. split; [apply (trusted_by _ _ _ _ _ _ _ _ _ K); vm_compute; reflexivity|]. split; [apply takeb_ok; vm_compute; reflexivity|]. split; [apply takeb_ok; vm_compute; reflexivity|].
  split; [exact (proj2 (proj2 (proj2 (proj2 (proj1 F)))))|]. split.
  { assert (I : nth_error (heard AtClient 0 (xs (conn usual_))) 0 = Some (vow_t x00, UFrame (FPromise 0 blk_b))) by (vm_compute; reflexivity).
    assert (J : In (CX (XDec AtClient (Deliver (sec_ 0 blk_b) (fields2 qb) None) 0)) (conn usual_)) by (vm_compute; tauto). apply SKH3Push.in_xs in J. apply in_split in J as (a & b & J). exists a, b, (sec_ 0 blk_b), None, 0, (vow_t x00), blk_b. auto. }
  assert (V : forall rd, SKH3PushServe.Serves3 rd (cand usual_)).
  { intros rd. apply SKH3PushServe.serves3_iff.
    split; [apply SKH3PushEx.own_ok; vm_compute; reflexivity|]. split; [apply SKH3PushEx.timely_ok; vm_compute; reflexivity|]. split; intros _; [apply SKH3PushEx.made_ok|apply SKH3PushEx.sent_ok]; vm_compute; reflexivity. }
  split.
  - intros rd. split; [apply V|]. split; [apply (bytx_lane _ _ _ _ _ _ _ R C), laneb_ok; vm_compute; reflexivity|]. intros _. apply told_waits, waitsb_ok. vm_compute. reflexivity.
  - destruct (SKH3PushServe.qserved SKH3Push.RMake _ _ (cand_run _ _ R) (V _)) as (B & Kb & _ & Hb). exists B. split; [exact Kb|]. split; [split; [now exists s|exact Hb]|exact (pulled_kept _ _ Kb)].
Qed.
(** Others of FS, by the same guarantee. *)
Theorem pairs_trusted o (v : HFH3Control.side -> level) (r : timing) qr cc sc t : In t [usual_; blind_; soon_; twice_; pair_ 0; cancel_; reset_; bye_] \/ t = ahead_ /\ o = AnyOrder -> forall x y, t = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof.
  intros I. assert (K : FSH3PushMsg.Linked lanes_p o v r plain t /\ astrayb RUse t = false).
  { destruct I as [I|[-> ->]].
    - split; [apply these_linked; cbn in I |- *; intuition|]. cbn in I. repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]). destruct I.
    - split; [apply loose_linked; cbn; auto|vm_compute; reflexivity]. }
  exact (trusted_by _ _ _ _ _ _ _ _ _ (proj1 K) (proj2 K)).
Qed.
