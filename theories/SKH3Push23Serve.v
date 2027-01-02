(** * SK-Q7-E2-C (file SKH3Push23Serve): servers and records for HTTP/3, on
      SD 2.3

    [SKH3PushServe] asked a server to have read a frame of the request
    before it answers ([Heard_of]).  That is more than the verdict needs,
    and it is why some conforming connections had no record
    ([SKH3PushServe.AnswerAfter]).  The verdict of SD 2.2 and SD 2.3 asks
    that the client has written something on the stream ([Opened]).

    The duty of a server:
    - [Comes]: it makes a response to a request when some octet of the
      stream has come to it.  Nothing is asked of what that is;
    - [heard_hears], [hears_comes], [comes_timely]: from the duty of SK to
      that of FS ([Hears]), to this, to what the verdict needs;
    - [comes_weakest]: and no weaker one can be kept by a server that goes
      by what it sees: if all that it does is timely then it does [Comes].
      [hide]: for if nothing has come, all would look the same to it had the
      client written nothing there.

    Servers that keep it:
    - [servers_trusted]: with a client that goes by the lane, every beginning
      is [Trusted_of]; [serves_served]: each execution with the duty is one
      of such a server;
    - [seen_same], [pulled], [pulled_trusted]: a server of SK's interface is
      one here, with the same answers to the same sights.

    Records.  A history ([Hist]) is a connection with what the client has
    decoded and used, at the time when it did, and no account of responses.
    - [file]: the account where for each frame of a message that the server
      writes one response is made, right before it and for the lane it is
      written on.  So a response of several frames is several here, of one
      source: that is enough for the verdict, and does not say what the
      server did; [file_run], [forget_file]: it
      is an execution and nothing else of it is changed;
    - [hist_trusted]: so each history of a conforming connection where the
      client keeps its duties has an account that is [Trusted_of] at every
      beginning, if answers come after their streams were opened;
    - [byte_come], [every_conn23]: under [ByteG] and narrower that is so in
      every conforming connection, and the account is of a server that goes
      by what it sees.  No [AnswerAfter];
    - [hist_exact]: in general a history whose client goes by the lane has
      an account with no wrong source exactly if the stream was opened before
      each frame that carries a used octet of an answer, and each pushed octet
      was used after its promise was there.  [unopened_astray]: if an octet of
      the first kind was written too early, every account is a desync;
    - [SKH3Push23Ex.late_none]: under [StreamG], the widest reading of when a
      server may write, there is a conforming connection that has none.  It
      answers on a stream that is there only because one with a higher number
      was opened.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFServerConn HFClientConn HFConn HFH3ControlWire HFH3Control HFH3Transport HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXBackH3 HFXH3End HXMade3 HXMade3Put TRCommon TRConn3 TRUnits3 TRSpots TRMade3 TRTalk TRRelay TRLink FSEarly FSJoinGap FSH3Local FSH3Conf FSH3Stage FSH3Done FSH3Ident FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushServe FS23Narrow FS23Fields FS23Nine FS23Trust SKH3Push23.
From FvHttp Require SKH3Push SKH3PushServe SKH2PushServe.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.

(** ** When a server may make a response to a request *)
Definition Comes (l : list qev) : Prop := forall a i b, l = a ++ QMake (Some (TReq i)) :: b -> arrived i (conn a) = true.
Lemma arrived_more i a b : arrived i a = true -> arrived i (a ++ b) = true.
Proof. unfold arrived. rewrite existsb_app. now intros ->. Qed.
Lemma arrived_own i c : arrived i (own AtServer c) = arrived i c.
Proof. unfold arrived, own. induction c as [|e c IH]; [reflexivity|]. cbn [filter existsb]. destruct e as [[w j|[] j m|w j|w|w j|w j|w j|w|w]|w j|w j]; cbn [by_c by_x opposite same_side]; try (destruct (same_side _ _)); cbn [existsb]; rewrite ?IH; reflexivity. Qed.
Theorem comes_mine t : Comes (mineq t) <-> Comes t.
Proof.
  split.
  - intros H a i b E. specialize (H (mineq a) i (mineq b) ltac:(now rewrite E, mineq_app)). now rewrite conn_mineq, arrived_own in H.
  - intros H x i y E. apply mineq_split in E as (a & b & E & <- & _). rewrite conn_mineq, arrived_own. exact (H _ _ _ E).
Qed.
Lemma run_at a b s : QRun (a ++ b) s -> exists s0, CRun (conn a) s0 /\ QRun a s0.
Proof. intros R. apply qrun_front in R as (s0 & R). exists s0. split; [exact (qrun_c _ _ R)|exact R]. Qed.
Theorem comes_timely t : runsq t -> Comes t -> Timely_open_ t.
Proof. intros (s & R) H a i b E. rewrite E in R. destruct (run_at _ _ _ R) as (s0 & R0 & _). exact (arrived_opened _ _ _ R0 (H _ _ _ E)). Qed.
Theorem heard_hears t : SKH3Push.TimelyReq (cand t) -> Hears t.
Proof. intros G a i b E Z. destruct (G (cand a) i (cand b) ltac:(now rewrite E, cand_app)) as (x & I & _). rewrite cand_conn, Z in I. destruct I. Qed.

(** *** No weaker duty can be kept by sight *)
Definition shown (i : nat) (e : qev) : bool := match e with QConn (CX (XSay AtClient j _ _ _)) => negb (j =? i) | QDecode _ _ | QTake _ _ _ => false | _ => true end.
Definition hide (i : nat) (t : list qev) : list qev := filter (shown i) t.
Record Bare_ (i : nat) (s s' : ist) : Prop := {
  ba_txt : forall w j, x_txt s' w j = if same_side w AtClient && (j =? i) then [] else x_txt s w j; ba_come : forall w j, x_come s' w j = x_come s w j; ba_took : forall w j, x_took s' w j = x_took s w j;
  ba_fin : forall w j, x_fin s' w j = x_fin s w j; ba_reset : forall w j, x_reset s' w j = x_reset s w j; ba_stop : forall w j, x_stop s' w j = x_stop s w j; ba_live : forall w, x_live s' w = x_live s w;
  ba_none : x_come s AtClient i = 0; ba_notook : x_took s AtClient i = 0 }.
Lemma lane_cases2 w v (j i : nat) : (same_side w v && (j =? i) = true /\ w = v /\ j = i) \/ (same_side w v && (j =? i) = false /\ ~ (w = v /\ j = i)).
Proof. destruct (same_side w v) eqn:Q; cbn [andb]; [apply same_side_iff in Q as ->|right; split; [reflexivity|intros [-> _]; now rewrite same_side_refl in Q]]. destruct (Nat.eqb_spec j i) as [->|N]; [now left|right; tauto]. Qed.
Lemma hide_say i s txt u fs s1 s2 : CStep s (CX (XSay AtClient i txt u fs)) s1 -> Bare_ i s s2 -> Bare_ i s1 s2.
Proof.
  intros S [T C K F R Q L N N']. inversion S as [x s0 X E E'| |]; subst. inversion X; subst. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; try assumption. intros w j. rewrite T. unfold at_lane. now destruct (same_side w AtClient && (j =? i)).
Qed.
Lemma hide_step i s e s1 s2 : CStep s e s1 -> Bare_ i s s2 -> (forall m, e <> CX (XArrive AtClient i m)) -> (forall txt u fs, e <> CX (XSay AtClient i txt u fs)) -> exists s3, CStep s2 e s3 /\ Bare_ i s1 s3.
Proof.
  intros S [T C K F R Q L N N'] Na Ns. destruct S as [x s1 S|w j Lv St Fi Al|w j Lv].
  - destruct S as [w j txt u fs A B D|w j m A B D|w j txt u A B D G|w op k A|w j A B D|w j A B|w j A|w y A|w A];
      (eexists; split; [constructor; econstructor; rewrite ?C, ?K, ?F, ?R, ?Q, ?L; try assumption|constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; rewrite ?C, ?K; try assumption; try (intros v; unfold at_side; now rewrite ?L);
        try (intros v k0; unfold at_lane; rewrite ?C, ?K, ?F, ?R, ?Q; reflexivity)]).
    + intros v k0. unfold at_lane. destruct (lane_cases2 v w k0 j) as [(-> & -> & ->)|[-> _]]; [|apply T]. rewrite T. destruct (lane_cases2 w AtClient j i) as [(-> & -> & ->)|[-> _]]; [destruct (Ns txt u fs eq_refl)|reflexivity].
    + rewrite T. destruct (lane_cases2 w AtClient j i) as [(-> & -> & ->)|[-> _]]; [destruct (Na m eq_refl)|exact D].
    + unfold at_lane. destruct (lane_cases2 AtClient w i j) as [(-> & <- & <-)|[-> _]]; [destruct (Na m eq_refl)|exact N].
    + rewrite T. destruct (lane_cases2 (opposite w) AtClient j i) as [(-> & Ew & ->)|[-> _]]; [|exact G]. rewrite Ew, N, N' in D. destruct txt; [reflexivity|cbn in D; lia].
    + unfold at_lane. destruct (lane_cases2 AtClient (opposite w) i j) as [(-> & Ew & <-)|[-> _]]; [|exact N']. rewrite <- Ew, N, N' in *. lia.
  - exists s2. split; [constructor; rewrite ?Q, ?F, ?K, ?L; try assumption|now constructor]. rewrite T. destruct (lane_cases2 (opposite w) AtClient j i) as [(-> & -> & ->)|[-> _]]; [exact N'|exact Al].
  - exists s2. split; [constructor; now rewrite L|now constructor].
Qed.
Lemma hide_makes i t : makes (hide i t) = makes t.
Proof.
  unfold hide. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite filter_app, !makes_app, IH. f_equal. destruct e as [| |[[[] j x u fs| | | | | | | |]| |]| |]; try reflexivity. cbn. now destruct (negb (j =? i)).
Qed.
(** What the server would have seen, had the client written nothing on [i]. *)
Lemma hide_run i t s : QRun t s -> arrived i (conn t) = false -> exists s', QRun (hide i t) s' /\ Bare_ i s s' /\ seenq (hide i t) = seenq t.
Proof.
  induction 1 as [|t s src R IH Lv N|t s k e s' R IH S Q Lk|t s e s' R IH S Q|t s j op R IH Lv|t s j p n R IH Lv Q I N]; intros A.
  - exists ist0. split; [constructor|]. split; [|reflexivity]. constructor; intros; cbn; try reflexivity. now destruct (_ && _).
  - rewrite conn_app in A. cbn in A. rewrite app_nil_r in A. destruct (IH A) as (s2 & R2 & B & V). exists s2. unfold hide in *. rewrite filter_app. cbn [filter shown]. split; [constructor; [exact R2|now rewrite (ba_live _ _ _ B)|exact N]|]. split; [exact B|]. now rewrite (seenq_snoc _ _ _ R2), (seenq_snoc _ _ _ R), V.
  - assert (A0 : arrived i (conn t) = false) by (destruct (arrived i (conn t)) eqn:Z; [|reflexivity]; rewrite conn_app, (arrived_more _ _ _ Z) in A; discriminate A). destruct (IH A0) as (s2 & R2 & B & V).
    destruct e as [[[] j txt u fs| | | | | | | |]| |]; try discriminate Q. destruct (hide_step _ _ _ _ _ S B ltac:(discriminate) ltac:(discriminate)) as (s3 & S3 & B3). exists s3. unfold hide in *. rewrite filter_app. cbn [filter shown].
    split; [refine (QR_put _ _ _ _ _ R2 S3 Q _); fold (hide i t); now rewrite hide_makes|]. split; [exact B3|]. rewrite (seenq_snoc _ _ _ R2), (seenq_snoc _ _ _ R), V. reflexivity.
  - assert (A0 : arrived i (conn t) = false) by (destruct (arrived i (conn t)) eqn:Z; [|reflexivity]; rewrite conn_app, (arrived_more _ _ _ Z) in A; discriminate A). destruct (IH A0) as (s2 & R2 & B & V).
    destruct (shown i (QConn e)) eqn:Sh.
    + assert (Na : forall m, e <> CX (XArrive AtClient i m)) by (intros m ->; rewrite conn_app in A; unfold arrived in A; rewrite existsb_app in A; cbn in A; rewrite Nat.eqb_refl, orb_true_r in A; discriminate A).
      assert (Ns : forall txt u fs, e <> CX (XSay AtClient i txt u fs)) by (intros txt u fs ->; cbn in Sh; now rewrite Nat.eqb_refl in Sh).
      destruct (hide_step _ _ _ _ _ S B Na Ns) as (s3 & S3 & B3). exists s3. unfold hide in *. rewrite filter_app. cbn [filter]. rewrite Sh. split; [exact (QR_conn _ _ _ _ R2 S3 Q)|]. split; [exact B3|]. rewrite (seenq_snoc _ _ _ R2), (seenq_snoc _ _ _ R), V. f_equal.
      destruct e as [[w j txt u fs|[] j m|w j txt u|w op j|w j|w j|w j|w y|w]|w j|w j]; try reflexivity. cbn [showsq]. rewrite (ba_come _ _ _ B), (ba_txt _ _ _ B). destruct (lane_cases2 AtClient AtClient j i) as [(_ & _ & ->)|[-> _]]; [destruct (Na m eq_refl)|reflexivity].
    + destruct e as [[[] j txt u fs| | | | | | | |]| |]; try discriminate Sh. cbn in Sh. apply negb_false_iff, Nat.eqb_eq in Sh as ->. exists s2. unfold hide in *. rewrite filter_app. cbn [filter shown]. rewrite Nat.eqb_refl. cbn [negb]. rewrite app_nil_r. split; [exact R2|]. split; [exact (hide_say _ _ _ _ _ _ _ S B)|].
      rewrite (seenq_snoc _ _ _ R), V. symmetry. apply app_nil_r.
  - rewrite conn_app in A. assert (A0 : arrived i (conn t) = false) by (destruct (arrived i (conn t)) eqn:Z; [|reflexivity]; rewrite (arrived_more _ _ _ Z) in A; discriminate A). destruct (IH A0) as (s2 & R2 & B & V).
    exists s2. unfold hide in *. rewrite filter_app. cbn [filter shown]. rewrite app_nil_r. split; [exact R2|]. split; [exact B|]. rewrite (seenq_snoc _ _ _ R), V. symmetry. apply app_nil_r.
  - rewrite conn_app in A. cbn in A. rewrite app_nil_r in A. destruct (IH A) as (s2 & R2 & B & V). exists s2. unfold hide in *. rewrite filter_app. cbn [filter shown]. rewrite app_nil_r. split; [exact R2|]. split; [exact B|]. rewrite (seenq_snoc _ _ _ R), V. symmetry. apply app_nil_r.
Qed.
Lemma hide_shut i t : said AtClient i (xs (conn (hide i t))) = [] \/ exists k c, In (QPut k c) t /\ carriesq c = false.
Proof.
  unfold hide. induction t as [|e t IH]; [now left|]. cbn [filter]. destruct IH as [IH|(k & c & I & Q)]; [|right; exists k, c; split; [now right|exact Q]]. destruct (shown i e) eqn:Sh; [|now left].
  change (e :: filter (shown i) t) with ([e] ++ filter (shown i) t). rewrite conn_app, xs_app, said_app, IH, app_nil_r. destruct e as [src|k c|c|j op|j p n]; try discriminate Sh; [now left| |left].
  - destruct (carriesq c) eqn:Q; [left|right; exists k, c; split; [now left|exact Q]]. destruct c as [[[] j txt u fs| | | | | | | |]| |]; try discriminate Q. reflexivity.
  - destruct c as [[w j txt u fs| | | | | | | |]| |]; try reflexivity. cbn [conn flat_map app xs]. rewrite said_one. destruct (lane_cases2 w AtClient j i) as [(-> & -> & ->)|[-> _]]; [|reflexivity]. cbn in Sh. rewrite Nat.eqb_refl in Sh. discriminate Sh.
Qed.
(** A server that goes by what it sees keeps what the verdict needs exactly if
    it waits for the stream. *)
Theorem comes_weakest B : Serving viewq B -> Independent viewq B -> ((forall t, B t -> Timely_open_ t) <-> forall t, B t -> Comes t).
Proof.
  intros Sv Ind. split; intros H t Bt; [|exact (comes_timely t (sv_runs _ _ Sv _ Bt) (H t Bt))]. intros a i b E. destruct (arrived i (conn a)) eqn:A; [reflexivity|exfalso].
  assert (Ba : B (a ++ [QMake (Some (TReq i))])) by (apply (sv_front _ _ Sv _ b); rewrite <- app_assoc; cbn; now rewrite <- E). destruct (sv_runs _ _ Sv _ Ba) as (s & R). pose proof (qrun_last _ _ _ R) as (s0 & R0 & <-).
  destruct (hide_run i a s R0 A) as (s2 & R2 & Br & V). assert (R3 : QRun (hide i a ++ [QMake (Some (TReq i))]) s2).
  { inversion R as [X|t0 s1 src Rx Lv N X|t0 s1 k' e' s3 _ _ _ _ X|t0 s1 e' s3 _ _ _ X|t0 s1 j op _ _ X|t0 s1 i' p' n' _ _ _ _ _ X]; [destruct a; discriminate X|..]; apply app_inj_tail in X as [-> X]; try discriminate X. injection X as ->. constructor; [exact R2|now rewrite (ba_live _ _ _ Br)|exact N]. }
  assert (B3 : B (hide i a ++ [QMake (Some (TReq i))])).
  { apply (proj1 (independent_closed viewq viewq_lawful B Sv) Ind _ _ Ba (ex_intro _ _ R3)). cbn [viewq v_seen]. now rewrite (seenq_snoc _ _ _ R2), (seenq_snoc _ _ _ R0), V. }
  apply (H _ B3 (hide i a) i [] eq_refl). destruct (hide_shut i a) as [Z|(k & c & I & Q)]; [exact Z|]. apply in_split in I as (x & y & ->). rewrite (proj2 (put_known _ _ _ _ _ _ R0 eq_refl)) in Q. discriminate Q.
Qed.

(** ** Servers *)
Section Conf.
Variables (P : nat -> bool) (o : order) (v : HFH3Control.side -> level) (r : timing) (cfg : config).
Local Abbreviation PConf := (PushConf P o v r cfg).
Local Abbreviation Linked := (FSH3PushMsg.Linked P o v r cfg).
Theorem hears_comes t : runsq t -> PConf (conn t) -> Hears t -> Comes t.
Proof.
  intros (s & R) C H a i b E. pose proof (H _ _ _ E) as N. rewrite E in R. destruct (run_at _ _ _ R) as (s0 & R0 & _). rewrite E, conn_app in C. apply push_front in C. apply (read_come _ _ _ R0).
  destruct (whole_said _ _ _ _ _ _ _ (proj2 C AtServer) i) as [_ W]. destruct (heard AtServer i (xs (conn a))) as [|x l] eqn:Eh; [now destruct N|]. pose proof (lane_full _ _ _ x W (or_introl eq_refl)) as Nx. destruct x as [[|c0 x] u]; [now destruct Nx|discriminate].
Qed.
(** So the duty of SK is one of FS, and that is one here. *)
Corollary heard_comes t : runsq t -> PConf (conn t) -> SKH3Push.TimelyReq (cand t) -> Comes t.
Proof. intros R C G. exact (hears_comes t R C (heard_hears t G)). Qed.
Definition Serves23 (l : list qev) : Prop := ConnEnd P o v r cfg l /\ Filed l /\ Comes l.
Lemma serves23_front a b : runsq (a ++ b) -> Serves23 (mineq (a ++ b)) -> Serves23 (mineq a).
Proof.
  intros R (C & F & H). split; [exact (connend_front _ _ _ _ _ _ _ R C)|]. rewrite mineq_app in F, H. split; [exact (filed_front _ _ F)|]. intros x i y E. apply (H x i (y ++ mineq b)). now rewrite E, <- app_assoc.
Qed.
Theorem serves23_wider l t : l = mineq t -> runsq t -> PConf (conn t) -> ConnServes P o v r cfg l -> Serves23 l.
Proof.
  intros -> R C (M & F & H). split; [exact M|]. split; [exact F|]. apply comes_mine. apply (hears_comes t R C). intros a i b E. pose proof (H (mineq a) i (mineq b) ltac:(now rewrite E, mineq_app)) as N. now rewrite conn_mineq, own_heard_ in N.
Qed.
Theorem servers_trusted qr cc sc B : Kept Serves23 B -> forall t, B t -> Serves23 (mineq t) -> ConnClient P o v r cfg t -> Labelled t -> Read_out (conn t) -> By_lane t -> Waits t \/ o = PromiseFirst \/ Promise_sent t ->
  forall x y, t = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof.
  intros K t Bt (M & F & H) Ct L O By W. pose proof (sv_runs _ _ (proj1 K) _ Bt) as R. pose proof (proj1 (conn_ends _ _ _ _ _ t R) (conj M Ct)) as C.
  exact (conf_trusted P o v r cfg qr cc sc t (conj R (conj C (conj L O))) (filed_mine _ R F) (comes_timely t R (proj1 (comes_mine t) H)) By W).
Qed.
Theorem serves_served t : runsq t -> Serves23 (mineq t) -> exists B, Kept Serves23 B /\ One_way viewq B /\ B t.
Proof. exact (kept_served _ serves23_front t). Qed.
End Conf.

(** *** The servers of SK *)
Definition sight_of (a : sightq) : SKH3PushServe.qsight := match a with CameQ i b => SKH3PushServe.QCame i b | OverQ i => SKH3PushServe.QOver i | DidQ e => SKH3PushServe.QMine (cand1 e) end.
Lemma cand_state t s : QRun t s -> fold_left SKH3PushServe.cnext3 (conn t) ist0 = s.
Proof.
  intros R. apply qrun_c in R. induction R as [|c s e s' R IH S]; [reflexivity|]. rewrite fold_left_app, IH. cbn. rewrite (cstep_after _ _ _ S). now destruct e.
Qed.
Theorem seen_same t s : QRun t s -> SKH3PushServe.qseen (cand t) = map sight_of (seenq t).
Proof.
  intros R. revert s R. induction t as [|e t IH] using rev_ind; intros s R; [reflexivity|]. pose proof (qrun_last _ _ _ R) as (s0 & R0 & Re). rewrite cand_app. change (cand [e]) with [cand1 e]. rewrite SKH3PushServe.qseen_snoc, cand_conn, (cand_state _ _ R0), (seenq_snoc _ _ _ R0), map_app, (IH _ R0). f_equal.
  destruct e as [src|k c|c|j op|i p n]; try reflexivity.
  - destruct Re as [_ Q]. destruct c as [[[] i txt u fs| | | | | | | |]| |]; try discriminate Q. reflexivity.
  - destruct c as [[w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]|w i|w i]; destruct w; reflexivity.
Qed.
Definition pulled (B : list SKH3Push.qev -> Prop) (t : list qev) : Prop := runsq t /\ B (cand t).
(** A server of SK is one here: with the same answers to the same sights, and
    the duty of FS. *)
Theorem pulled_kept rd B : SKH3PushServe.QKept rd B -> Good viewq (fun t => Booked t /\ Hears t) (pulled B).
Proof.
  intros (Sv & Ind & G). assert (Sv' : Serving viewq (pulled B)).
  { split.
    - split; [exists ist0; constructor|exact (sv_start _ _ Sv)].
    - now intros h [R _].
    - intros a b [(s & R) H]. split; [destruct (qrun_front _ _ _ R) as (s0 & R0); now exists s0|]. rewrite cand_app in H. exact (sv_front _ _ Sv _ _ H).
    - intros h e [R H] A R'. split; [exact R'|]. rewrite cand_app. destruct R' as (s & R'). pose proof (cand_run _ _ R') as Rc. rewrite cand_app in Rc. apply (sv_open _ _ Sv _ _ H); [|now exists s].
      destruct e as [src|k c|c|j op|i p n]; try discriminate A; try reflexivity. destruct c as [[w i txt u fs|w i m|w i txt u|w op j|w i|w i|w i|w y|w]|w i|w i]; destruct w; try discriminate A; reflexivity. }
  split; [exact Sv'|]. split.
  - apply (proj2 (independent_closed viewq viewq_lawful _ Sv')). intros h h' [(s & R) H] (s' & R') E. split; [now exists s'|]. apply (proj1 (independent_closed _ SKH3PushServe.viewq_lawful B Sv) Ind _ _ H (ex_intro _ _ (cand_run _ _ R'))). cbn in E |- *. now rewrite (seen_same _ _ R), (seen_same _ _ R'), E.
  - intros t [_ H]. apply G, SKH3PushServe.serves3_iff in H as (O & T & _). split; [now apply own_booked|now apply heard_hears].
Qed.
Theorem pulled_trusted P o v r cfg qr cc sc rd B : SKH3PushServe.QKept rd B -> forall t, pulled B t -> FSH3PushMsg.Linked P o v r cfg t -> By_lane t -> Waits t \/ o = PromiseFirst \/ Promise_sent t -> forall x y, t = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof.
  intros K t Bt L By W. destruct (pulled_kept _ _ K) as (_ & _ & G). destruct (G _ Bt) as [Bk H]. pose proof L as ((s & R) & C & _).
  exact (conf_trusted P o v r cfg qr cc sc t L (proj1 (booked_filed _ _ _ _ _ _ _ R C) Bk) (comes_timely t (ex_intro _ s R) (hears_comes _ _ _ _ _ t (ex_intro _ s R) C H)) By W).
Qed.

(** ** Histories, and accounts of them *)
Inductive Hist : list qev -> ist -> Prop :=
| H_here : Hist [] ist0
| H_conn h s e s' : Hist h s -> CStep s e s' -> Hist (h ++ [QConn e]) s'
| H_decode h s j op : Hist h s -> x_live s AtClient = true -> Hist (h ++ [QDecode j op]) s
| H_take h s i p n : Hist h s -> x_live s AtClient = true -> reply_lane i = true -> In_message (heard AtClient i (xs (conn h))) p -> Nameable (conn h) n -> Hist (h ++ [QTake i p n]) s.
Definition forget1 (e : qev) : list qev := match e with QMake _ => [] | QPut _ c => [QConn c] | e => [e] end.
Definition forget (t : list qev) : list qev := flat_map forget1 t.
Lemma forget_app a b : forget (a ++ b) = forget a ++ forget b. Proof. apply flat_map_app. Qed.
Lemma forget_conn t : conn (forget t) = conn t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite forget_app, !conn_app, IH. f_equal. now destruct e. Qed.
(** Each execution is an account of one history. *)
Theorem forget_hist t s : QRun t s -> Hist (forget t) s.
Proof.
  induction 1 as [|t s src R IH Lv N|t s k e s' R IH S Q Lk|t s e s' R IH S Q|t s j op R IH Lv|t s j p n R IH Lv Q I N]; [constructor|..]; rewrite forget_app; cbn [forget flat_map forget1 app]; rewrite ?app_nil_r; [exact IH|now apply (H_conn _ s)|now apply (H_conn _ s)|now constructor|]. constructor; rewrite ?forget_conn; assumption.
Qed.
Definition src_at (t : list qev) (c : cev) : option tx := match c with CX (XSay _ i _ _ _) => lane_tx (said AtServer i (xs (conn t))) i | _ => None end.
Definition file1 (t : list qev) (e : qev) : list qev := match e with
  | QConn c | QPut _ c => if carriesq c then [QMake (src_at t c); QPut (len (makes t)) c] else [QConn c]
  | QMake _ => [] | e => [e] end.
Definition file (h : list qev) : list qev := fold_left (fun t e => t ++ file1 t e) h [].
Lemma file_snoc h e : file (h ++ [e]) = file h ++ file1 (file h) e. Proof. unfold file. now rewrite fold_left_app. Qed.
Lemma file_conn h : conn (file h) = conn h.
Proof. induction h as [|e h IH] using rev_ind; [reflexivity|]. rewrite file_snoc, !conn_app, IH. f_equal. destruct e as [src|k c|c|j op|i p n]; try reflexivity; cbn [file1]; destruct (carriesq c); reflexivity. Qed.
Theorem forget_file h s : Hist h s -> forget (file h) = h.
Proof. induction 1 as [|h s e s' R IH S|h s j op R IH Lv|h s i p n R IH Lv Q I N]; [reflexivity|..]; rewrite file_snoc, forget_app, IH; try reflexivity. cbn [file1]. destruct (carriesq e); reflexivity. Qed.
Lemma carries_lane c : carriesq c = true -> exists i txt u fs, c = CX (XSay AtServer i txt u fs) /\ message_frame u = true.
Proof. destruct c as [[[] i txt u fs| | | | | | | |]| |]; try discriminate. intros Q. change (reply_lane i && message_frame u = true) in Q. apply andb_true_iff in Q as [_ Q]. eauto 6. Qed.
Theorem file_run h s : Hist h s -> QRun (file h) s.
Proof.
  induction 1 as [|h s e s' R IH S|h s j op R IH Lv|h s i p n R IH Lv Q I N]; [constructor|..]; rewrite file_snoc; cbn [file1].
  - destruct (carriesq e) eqn:Q; [|exact (QR_conn _ _ _ _ IH S Q)]. change [QMake ?a; QPut ?b ?d] with ([QMake a] ++ [QPut b d]). rewrite app_assoc. refine (QR_put _ s _ _ _ (QR_make _ _ _ IH _ _) S Q _).
    + destruct (carries_lane _ Q) as (i & txt & u & fs & -> & _). inversion S as [x s0 X| |]; subst. now inversion X.
    + intros i E. destruct (carries_lane _ Q) as (j & txt & u & fs & -> & _). cbn [src_at] in E. unfold lane_tx in E. destruct (on_request j) eqn:Rq; [now injection E as <-|]. destruct (own_uni j); [|discriminate E]. destruct (SKH3Push.header_of _); discriminate E.
    + rewrite makes_app, length_app. cbn. lia.
  - now constructor.
  - constructor; rewrite ?file_conn; assumption.
Qed.
Lemma snoc_split {A} (h a b : list A) x e : h ++ [x] = a ++ e :: b -> (h = a /\ x = e /\ b = []) \/ exists b', b = b' ++ [x] /\ h = a ++ e :: b'.
Proof. intros E. destruct b as [|y b _] using rev_ind; [left; apply app_inj_tail in E as [-> ->]; auto|right]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> ->]. eauto. Qed.
(** Where an event of the account stands. *)
Lemma file_split h : forall a x b, file h = a ++ x :: b -> exists a' e b', h = a' ++ e :: b' /\
  ((a = file a' /\ ((exists c, x = QMake (src_at a c) /\ carriesq c = true /\ (e = QConn c \/ exists k, e = QPut k c)) \/ ((x = e \/ exists k c, e = QPut k c /\ x = QConn c) /\ (forall k c, x <> QPut k c) /\ forall src, x <> QMake src))) \/
   exists c, x = QPut (len (makes (file a'))) c /\ a = file a' ++ [QMake (src_at (file a') c)]).
Proof.
  induction h as [|e h IH] using rev_ind; intros a x b E; [destruct a; discriminate E|]. rewrite file_snoc in E.
  assert (One : forall y, file1 (file h) e = [y] -> (y = e \/ exists k c, e = QPut k c /\ y = QConn c) -> (forall k c, y <> QPut k c) -> (forall src, y <> QMake src) -> exists a' e0 b', h ++ [e] = a' ++ e0 :: b' /\
    ((a = file a' /\ ((exists c, x = QMake (src_at a c) /\ carriesq c = true /\ (e0 = QConn c \/ exists k, e0 = QPut k c)) \/ ((x = e0 \/ exists k c, e0 = QPut k c /\ x = QConn c) /\ (forall k c, x <> QPut k c) /\ forall src, x <> QMake src))) \/
     exists c, x = QPut (len (makes (file a'))) c /\ a = file a' ++ [QMake (src_at (file a') c)])).
  { intros y F Y1 Y2 Y3. rewrite F in E. apply snoc_split in E as [(<- & <- & _)|(b' & _ & E)]; [exists h, e, []; split; [reflexivity|]; left; split; [reflexivity|right; auto]|]. destruct (IH _ _ _ E) as (a' & e0 & b0 & -> & K). exists a', e0, (b0 ++ [e]). split; [now rewrite <- app_assoc|exact K]. }
  assert (Two : forall c, file1 (file h) e = [QMake (src_at (file h) c); QPut (len (makes (file h))) c] -> carriesq c = true -> (e = QConn c \/ exists k, e = QPut k c) -> exists a' e0 b', h ++ [e] = a' ++ e0 :: b' /\
    ((a = file a' /\ ((exists c, x = QMake (src_at a c) /\ carriesq c = true /\ (e0 = QConn c \/ exists k, e0 = QPut k c)) \/ ((x = e0 \/ exists k c, e0 = QPut k c /\ x = QConn c) /\ (forall k c, x <> QPut k c) /\ forall src, x <> QMake src))) \/
     exists c, x = QPut (len (makes (file a'))) c /\ a = file a' ++ [QMake (src_at (file a') c)])).
  { intros c F Q Ec. rewrite F in E. change [QMake ?a; QPut ?b ?d] with ([QMake a] ++ [QPut b d]) in E. rewrite app_assoc in E. apply snoc_split in E as [(<- & <- & _)|(b' & _ & E)]; [exists h, e, []; split; [reflexivity|]; right; now exists c|].
    apply snoc_split in E as [(<- & <- & _)|(b2 & _ & E)]; [exists h, e, []; split; [reflexivity|]; left; split; [reflexivity|left; now exists c]|]. destruct (IH _ _ _ E) as (a' & e0 & b0 & -> & K). exists a', e0, (b0 ++ [e]). split; [now rewrite <- app_assoc|exact K]. }
  destruct e as [src|k c|c|j op|i p n]; cbn [file1] in *.
  - rewrite app_nil_r in E. destruct (IH _ _ _ E) as (a' & e0 & b0 & -> & K). exists a', e0, (b0 ++ [QMake src]). split; [now rewrite <- app_assoc|exact K].
  - destruct (carriesq c) eqn:Q; [apply (Two c eq_refl Q); eauto|]. apply (One _ eq_refl); [eauto|discriminate|discriminate].
  - destruct (carriesq c) eqn:Q; [apply (Two c eq_refl Q); eauto|]. apply (One _ eq_refl); [eauto|discriminate|discriminate].
  - apply (One _ eq_refl); [eauto|discriminate|discriminate].
  - apply (One _ eq_refl); [eauto|discriminate|discriminate].
Qed.
Lemma file_take h a i p n b : file h = a ++ QTake i p n :: b -> exists a' b', h = a' ++ QTake i p n :: b' /\ a = file a'.
Proof. intros E. destruct (file_split _ _ _ _ E) as (a' & e & b' & -> & [[-> [(c & X & _)|([<-|(k & c & _ & X)] & _)]]|(c & X & _)]); try discriminate X. eauto. Qed.
Theorem file_booked h : Booked (file h).
Proof.
  intros a k i txt u fs b E. destruct (file_split _ _ _ _ E) as (a' & e & b' & -> & [[-> [(c & X & _)|(_ & N & _)]]|(c & X & ->)]); [discriminate X|destruct (N _ _ eq_refl)|]. injection X as -> <-. rewrite makes_app, conn_app, app_nil_r, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
(** The answers of a connection. *)
Definition Answers_when (J : nat -> list cev -> Prop) (c : list cev) : Prop := forall c1 i, Writes c c1 i -> J i c1.
Lemma file_makes J h : Answers_when J (conn h) -> forall a i b, file h = a ++ QMake (Some (TReq i)) :: b -> J i (conn a).
Proof.
  intros H a i b E. destruct (file_split _ _ _ _ E) as (a' & e & b' & -> & [[-> [(c & X & Q & Ec)|(_ & _ & N)]]|(c & X & _)]); [|destruct (N _ eq_refl)|discriminate X]. destruct (carries_lane _ Q) as (j & txt & u & fs & -> & M). cbn [src_at] in X. rewrite file_conn in *.
  assert (Ej : on_request j = true /\ i = j). { unfold lane_tx in X. destruct (on_request j); [split; congruence|]. destruct (own_uni j); [|discriminate X]. destruct (SKH3Push.header_of _); discriminate X. } destruct Ej as [Rq ->].
  apply H. exists txt, u, fs, (conn b'). split; [|auto]. rewrite conn_app. f_equal. destruct Ec as [->|(k & ->)]; reflexivity.
Qed.
Lemma hist_plain h s : Hist h s -> forall k c, ~ In (QPut k c) h.
Proof. induction 1 as [|h s e s' R IH S|h s j op R IH Lv|h s i p n R IH Lv Q I N]; intros k c J; [destruct J|..]; apply in_app_or in J as [J|[J|[]]]; (exact (IH _ _ J) || discriminate J). Qed.
Lemma labelled_file h s : Hist h s -> Labelled h -> Labelled (file h).
Proof.
  intros H L a x b E. destruct (file_split _ _ _ _ E) as (a' & e & b' & Eh & [[-> [(c & -> & _)|([<-|(k & c & -> & ->)] & _)]]|(c & -> & _)]); try exact I.
  - specialize (L _ _ _ Eh). destruct x as [src|k c|c|j op|i p n]; rewrite ?file_conn; exact L.
  - destruct (hist_plain _ _ H k c). rewrite Eh. apply in_elt.
Qed.
Lemma file_takes h i p n : Takes (file h) i p n -> Takes h i p n.
Proof. intros T. apply in_split in T as (a & b & E). destruct (file_take _ _ _ _ _ _ E) as (a' & b' & -> & _). apply in_elt. Qed.
Lemma takes_file h s i p n : Hist h s -> Takes h i p n -> Takes (file h) i p n.
Proof. intros H T. rewrite <- (forget_file _ _ H) in T. apply in_flat_map in T as (e & I & J). destruct e as [src|k c|c|j op|i' p' n']; cbn in J; try (destruct J as [J|[]]; discriminate J); [destruct J|]. destruct J as [J|[]]. now injection J as -> -> ->. Qed.
Lemma by_lane_file h : By_lane h -> By_lane (file h).
Proof. intros B i u n T. rewrite file_conn. exact (B _ _ _ (file_takes _ _ _ _ T)). Qed.
Lemma waits_file h : Waits h -> Waits (file h).
Proof. intros W a i u q b E. destruct (file_take _ _ _ _ _ _ E) as (a' & b' & E' & ->). rewrite file_conn. exact (W _ _ _ _ _ E'). Qed.

Lemma openedb_dec i c : Opened i c \/ ~ Opened i c. Proof. unfold Opened. destruct (said AtClient i (xs c)); [right|left]; congruence. Qed.
(** What the account of a lawful history is good for. *)
Section Accounts.
Variables (P : nat -> bool) (o : order) (v : HFH3Control.side -> level) (r : timing) (cfg : config).
Local Abbreviation PConf := (PushConf P o v r cfg).
Local Abbreviation Linked := (FSH3PushMsg.Linked P o v r cfg).
Definition Lawful_hist (h : list qev) : Prop := (exists s, Hist h s) /\ PConf (conn h) /\ Labelled h /\ Read_out (conn h).
Lemma file_linked h : Lawful_hist h -> Linked (file h).
Proof. intros ((s & H) & C & L & O). split; [exists s; now apply file_run|]. rewrite file_conn. split; [exact C|]. split; [exact (labelled_file _ _ H L)|exact O]. Qed.
Lemma file_filed h : Lawful_hist h -> Filed (file h).
Proof. intros K. destruct (file_linked _ K) as ((s & R) & C & _). exact (proj1 (booked_filed _ _ _ _ _ _ _ R C) (file_booked h)). Qed.
Theorem hist_trusted qr cc sc h : Lawful_hist h -> Answers_when Opened (conn h) -> By_lane h -> Waits h \/ o = PromiseFirst ->
  forget (file h) = h /\ runsq (file h) /\ forall x y, file h = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof.
  intros K A By W. pose proof K as ((s & H) & _). split; [exact (forget_file _ _ H)|]. split; [exists s; exact (file_run _ _ H)|]. apply (conf_trusted P o v r cfg qr cc sc _ (file_linked _ K) (file_filed _ K)).
  - exact (file_makes _ _ A).
  - exact (by_lane_file _ By).
  - destruct W as [W|W]; [left; exact (waits_file _ W)|auto].
Qed.

(** *** A server that waits for the stream *)
Theorem byte_come c : rle r ByteG = true -> PConf c -> Answers_when (fun i c1 => arrived i c1 = true) c.
Proof.
  intros L (_ & C) c1 i (txt & u & fs & c2 & E & Q & M). destruct (push_parts _ _ _ _ _ _ _ (C AtServer)) as ((m & b & _ & _ & _ & _ & S) & _). rewrite E, strip_app, own_app in S.
  assert (X : push_event P (CX (XSay AtServer i txt u fs)) = false).
  { cbn [push_event]. destruct (pushes P i) eqn:Np; [unfold pushes in Np; apply andb_true_iff in Np as [Np _]; rewrite (uni_req _ Np) in Q; discriminate Q|]. destruct u as [|f| |]; try discriminate M. destruct f; try discriminate M; reflexivity. }
  change (strip P (CX (XSay AtServer i txt u fs) :: c2)) with (filter (fun e => negb (push_event P e)) (CX (XSay AtServer i txt u fs) :: c2)) in S. cbn [filter] in S. rewrite X in S. cbn [negb own filter by_c by_x same_side] in S. apply each_at in S. cbn [step_ok_] in S. unfold say_ok in S. cbv zeta in S. rewrite Q, M, !andb_true_iff in S. destruct S as [_ [_ N]].
  apply (need_wider _ ByteG) in N; [|exact L]. cbn [need] in N. unfold arrived in *. apply existsb_exists in N as (e & I & K). apply existsb_exists. exists e. split; [|exact K]. unfold own in I. apply filter_In in I as [I _]. unfold strip in I. now apply filter_In in I as [I _].
Qed.
Lemma come_opened c s : CRun c s -> Answers_when (fun i c1 => arrived i c1 = true) c -> Answers_when Opened c.
Proof. intros R A c1 i W. pose proof (A _ _ W) as Y. destruct W as (txt & u & fs & c2 & E & _). rewrite E in R. destruct (crun_split _ _ _ R) as (s1 & R1). exact (arrived_opened _ _ _ R1 Y). Qed.
(** A history of any client, with the connection as it was: if the client
    keeps its duties then there is an account of it by a server that goes by
    what it sees, and every beginning may be relied on. *)
Theorem every_hist23 qr cc sc h : rle r ByteG = true -> Lawful_hist h -> By_lane h -> Waits h \/ o = PromiseFirst ->
  forget (file h) = h /\ (exists B, Kept (Serves23 P o v r cfg) B /\ One_way viewq B /\ B (file h)) /\ forall x y, file h = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof.
  intros L K By W. pose proof K as ((s & H) & C & _). pose proof C as ((s' & Rc) & _). pose proof (byte_come _ L C) as A. destruct (hist_trusted qr cc sc h K (come_opened _ _ Rc A) By W) as (F & R & T).
  split; [exact F|]. split; [|exact T]. apply serves_served; [exact R|]. split; [|split].
  - apply (proj2 (conn_ends P o v r cfg (file h) R)). now rewrite file_conn.
  - pose proof (file_filed _ K) as Fi. intros i u k src t0 (a & txt & x & fs & b & E & Lo) (b' & E' & Lk). destruct (mineq_split _ _ _ _ E) as (a1 & b1 & E1 & <- & _). destruct (mineq_split _ _ _ _ E') as (a2 & b2 & E2 & <- & _). destruct R as (s1 & R).
    destruct (Fi i u k src a2) as [F1 F2].
    + exists a1, txt, x, fs, b1. split; [exact E1|]. unfold at_octet in *. now rewrite conn_mineq, own_said_ in Lo.
    + exists b2. split; [exact E2|]. rewrite <- Lk. rewrite E2 in R. destruct (run_at _ _ _ R) as (s2 & _ & R2). now rewrite (makes_mineq _ _ R2).
    + split; [exact F1|]. intros q Lq. apply F2. now apply lane_mine.
  - apply comes_mine. exact (file_makes _ _ A).
Qed.

(** *** Which histories have an account at all *)
(** An octet that came in a frame written before the stream was opened: no
    account of the response makes its use right. *)
Theorem unopened_astray rd t s a k i txt u fs b p : QRun t s -> t = a ++ QPut k (CX (XSay AtServer i txt u fs)) :: b -> at_octet i (conn a) <= p < at_octet i (conn a) + len txt -> ~ Opened i (conn a) -> Takes t i p (TReq i) -> AstrayQ rd t.
Proof.
  intros R E L N T. assert (O : Octet t i p k) by (exists a, txt, u, fs, b; auto). exists i, p, (TReq i), k. split; [exact T|]. split; [exact O|]. intros (t0 & M & Op). apply N.
  destruct (made_before _ _ _ _ _ _ _ _ _ _ R E (ex_intro _ k (ex_intro _ txt (ex_intro _ u (ex_intro _ fs (conj eq_refl L))))) O M) as (c & ->). rewrite conn_app. apply opened_stays. exact Op.
Qed.
Definition Used_opened (h : list qev) : Prop := forall i p c1 txt u fs c2, Takes h i p (TReq i) -> conn h = c1 ++ CX (XSay AtServer i txt u fs) :: c2 -> message_frame u = true -> at_octet i c1 <= p < at_octet i c1 + len txt -> Opened i c1.
Definition Used_promised (h : list qev) : Prop := forall a i p q b, h = a ++ QTake i p (TPush q) :: b -> Promised q (conn a).
Lemma forget_split t : forall a x b, forget t = a ++ x :: b -> exists a' e b', t = a' ++ e :: b' /\ forget a' = a /\ forget1 e = [x].
Proof.
  induction t as [|e t IH]; intros a x b E; [destruct a; discriminate E|]. assert (D : forget1 e = [] \/ exists y, forget1 e = [y]) by (destruct e; cbn; eauto). change (e :: t) with ([e] ++ t) in E. rewrite forget_app in E. change (forget [e]) with (forget1 e ++ []) in E. rewrite app_nil_r in E.
  destruct D as [D|(y & D)]; rewrite D in E; cbn [app] in E.
  - destruct (IH _ _ _ E) as (a' & e0 & b' & -> & <- & F). exists (e :: a'), e0, b'. split; [reflexivity|]. split; [|exact F]. change (e :: a') with ([e] ++ a'). rewrite forget_app. change (forget [e]) with (forget1 e ++ []). now rewrite D.
  - destruct a as [|z a]; injection E as <- E; [now exists [], e, t|]. destruct (IH _ _ _ E) as (a' & e0 & b' & -> & <- & F). exists (e :: a'), e0, b'. split; [reflexivity|]. split; [|exact F]. change (e :: a') with ([e] ++ a'). rewrite forget_app. change (forget [e]) with (forget1 e ++ []). now rewrite D.
Qed.
(** In the domain each octet of a message that was read is of a response. *)
Lemma linked_octet t s i p : Linked t -> QRun t s -> reply_lane i = true -> In_message (heard AtClient i (xs (conn t))) p -> exists k, Octet t i p k.
Proof. intros (_ & C & L & _) R Q I. exact (heard_put t s i p R (sound_sourced _ (wc_sound _ _ _ _ _ t s R C L)) Q I). Qed.
Theorem hist_exact h : Lawful_hist h -> By_lane h -> ((exists t, forget t = h /\ runsq t /\ Labelled t /\ ~ AstrayQ RUse t) <-> Used_opened h /\ Used_promised h).
Proof.
  intros K By. split.
  - intros (t & F & (s & R) & Lt & N). assert (Ec : conn t = conn h) by now rewrite <- F, forget_conn. pose proof K as ((sh & H) & C & _ & Ro). split.
    + intros i p c1 txt u fs c2 T E M L. destruct (openedb_dec i c1) as [Op|Op]; [exact Op|]. destruct N. rewrite <- Ec in E. destruct (conn_back _ _ _ _ E) as (a & x & b & Et & <- & X).
      assert (T' : Takes t i p (TReq i)). { rewrite <- F in T. apply in_flat_map in T as (e & I & J). destruct e; cbn in J; try (destruct J as [J|[]]; discriminate J); [destruct J|]. destruct J as [J|[]]. now injection J as -> -> ->. }
      destruct (takes_at _ _ _ _ _ R T') as (_ & _ & _ & Q & _). destruct x as [src|k c|c|j op|j p' n]; cbn in X; try discriminate X; injection X as X; try discriminate X; subst c.
      * exact (unopened_astray RUse t s a k i txt u fs b p R Et L Op T').
      * rewrite Et in R. apply conn_rule in R. cbn [carriesq] in R. rewrite Q, M in R. discriminate R.
    + intros a i p q b E. rewrite <- F in E. destruct (forget_split _ _ _ _ E) as (a' & e & b' & Et & <- & X). destruct e; cbn in X; try discriminate X. injection X as -> -> ->. rewrite forget_conn. destruct (promised_dec q (conn a')) as [Pr|Pr]; [exact Pr|]. destruct N.
      pose proof R as R0. rewrite Et in R0. destruct (take_rule _ _ _ _ _ _ R0) as (Q & I & _). assert (Lk : Linked t) by (split; [now exists s|]; rewrite Ec; auto).
      destruct (linked_octet t s i p Lk R Q) as (k & O); [refine (heard_more _ _ _ _ _ _ I); rewrite Et; apply conn_app|]. exists i, p, (TPush q), k. split; [unfold FSH3Push.Takes; rewrite Et; apply in_elt|]. split; [exact O|].
      intros (t0 & _ & _ & L). apply L. exists a', (QTake i p (TPush q)), b'. eauto.
  - intros [Uo Up]. pose proof K as ((s & H) & _). pose proof (file_linked _ K) as Lk. exists (file h). split; [exact (forget_file _ _ H)|]. pose proof Lk as ((s' & R) & C & Lb & _). split; [now exists s'|]. split; [exact Lb|]. intros A.
    apply (astray_when _ _ _ _ _ _ _ R C (file_filed _ K) (by_lane_file _ By)) in A as [(i & p & k & a & T & O & M & N)|(i & p & k & q & a & b & E & O & N)].
    + destruct O as (a2 & txt & u & fs & b & E & L). destruct (put_known _ _ _ _ _ _ R E) as [_ Q]. cbn [carriesq] in Q. apply andb_true_iff in Q as [_ Mf].
      destruct (file_split _ _ _ _ E) as (a' & e & b' & Eh & [[-> [(c & X & _)|(_ & Np & _)]]|(c & X & Ea)]); [discriminate X|destruct (Np _ _ eq_refl)|]. injection X as -> <-.
      assert (M' : Made (file h) (len (makes (file a'))) (src_at (file a') (CX (XSay AtServer i txt u fs))) (file a')) by (eexists; rewrite E, Ea, <- app_assoc; split; reflexivity).
      cbn in M'. destruct (made_one _ _ _ _ _ _ M M') as [_ ->]. apply N. assert (Ea2 : conn a2 = conn (file a')) by (rewrite Ea, conn_app; apply app_nil_r). rewrite Ea2 in L. apply (Uo i p (conn (file a')) txt u fs (conn b) (file_takes _ _ _ _ T)); [|exact Mf|exact L]. rewrite <- (file_conn h), E, conn_app, Ea2. reflexivity.
    + destruct (file_take _ _ _ _ _ _ E) as (a' & b' & E' & ->). rewrite file_conn in N. exact (N (Up _ _ _ _ _ E')).
Qed.

(** *** Each connection has a history *)
Definition promised_unit (c : list cev) (h j : nat) : bool := match nth_error (heard AtClient h (xs c)) j with Some (_, UFrame (FPromise _ _)) => true | _ => false end.
Lemma promised_unit_is c h j : promised_unit c h j = true <-> Promise_unit c h j.
Proof.
  unfold promised_unit, Promise_unit. destruct (nth_error (heard AtClient h (xs c)) j) as [[txt [ty|f|y|f]]|]; try (split; [discriminate|intros (? & ? & ? & E); discriminate E]).
  destruct f; try (split; [discriminate|intros (? & ? & ? & E); discriminate E]). split; [intros _; eauto|reflexivity].
Qed.
(** The decoding of a promise is set apart, as [Labelled] has it. *)
Definition lab1 (past : list cev) (e : cev) : qev := match e with CX (XDec AtClient (Deliver s fs f) j) => if promised_unit past (stream s) j then QDecode j (Deliver s fs f) else QConn e | _ => QConn e end.
Fixpoint lab_ (past c : list cev) : list qev := match c with [] => [] | e :: c => lab1 past e :: lab_ (past ++ [e]) c end.
Definition lab (c : list cev) : list qev := lab_ [] c.
Lemma lab_app b : forall p a, lab_ p (a ++ b) = lab_ p a ++ lab_ (p ++ a) b.
Proof. intros p a. revert p. induction a as [|e a IH]; intros p; cbn [app lab_]; [now rewrite app_nil_r|]. now rewrite IH, <- app_assoc. Qed.
Lemma lab_cases p e : lab1 p e = QConn e \/ exists s fs f j, e = CX (XDec AtClient (Deliver s fs f) j) /\ lab1 p e = QDecode j (Deliver s fs f).
Proof. destruct e as [[| | |[] op j| | | | |]| |]; try (now left). destruct op as [| |s fs f| |]; try (now left). cbn [lab1]. destruct (promised_unit _ _ _); [right; eauto 8|now left]. Qed.
Lemma lab_conn c : conn (lab c) = c.
Proof. unfold lab. generalize (@nil cev). induction c as [|e c IH]; intros p; [reflexivity|]. cbn [lab_]. change (?x :: ?l) with ([x] ++ l) at 1. rewrite conn_app, IH. destruct (lab_cases p e) as [->|(s & fs & f & j & -> & ->)]; reflexivity. Qed.
Lemma lab_at c : forall p a x b, lab_ p c = a ++ x :: b -> exists c1 e c2, c = c1 ++ e :: c2 /\ x = lab1 (p ++ c1) e /\ conn a = c1.
Proof.
  induction c as [|e c IH]; intros p a x b E; [destruct a; discriminate E|]. cbn [lab_] in E. destruct a as [|y a]; injection E as <- E; [exists [], e, c; now rewrite app_nil_r|]. destruct (IH _ _ _ _ E) as (c1 & e0 & c2 & -> & -> & Ea). exists (e :: c1), e0, c2. rewrite <- app_assoc. split; [reflexivity|]. split; [reflexivity|].
  change (lab1 p e :: a) with ([lab1 p e] ++ a). rewrite conn_app, Ea. destruct (lab_cases p e) as [->|(s & fs & f & j & -> & ->)]; reflexivity.
Qed.
Lemma lab_hist c s : CRun c s -> Hist (lab c) s.
Proof.
  induction 1 as [|c s e s' R IH S]; [constructor|]. unfold lab in *. rewrite lab_app. cbn [lab_ app]. destruct (lab_cases c e) as [->|(s0 & fs & f & j & -> & ->)]; [now apply (H_conn _ s)|]. inversion S as [x s1 X| |]; subst. inversion X; subst. now constructor.
Qed.
Theorem lab_lawful c : PConf c -> Read_out c -> Lawful_hist (lab c) /\ forall i p n, ~ Takes (lab c) i p n.
Proof.
  intros C O. pose proof C as ((s & R) & _). split.
  - split; [exists s; now apply lab_hist|]. rewrite lab_conn. split; [exact C|]. split; [|exact O]. intros a x b E. rewrite lab_conn. destruct (lab_at _ _ _ _ _ E) as (c1 & e & c2 & Ec & X & Ea). cbn [app] in X. destruct (lab_cases c1 e) as [Q|(s0 & fs & f & j & -> & Q)]; rewrite Q in X; subst x.
    + destruct e as [[| | |[] op j| | | | |]| |]; try exact I. destruct op as [| |s0 fs f| |]; try exact I. intros Pu. cbn [lab1] in Q. destruct (promised_unit c1 (stream s0) j) eqn:Z; [discriminate Q|]. rewrite Ec in C, Pu.
      change (CX (XDec AtClient (Deliver s0 fs f) j) :: c2) with ([CX (XDec AtClient (Deliver s0 fs f) j)] ++ c2) in C, Pu. rewrite app_assoc in C, Pu. apply push_front in C.
      destruct (deliver_read _ _ _ _ _ _ AtClient (xs c1) [] s0 fs f j C) as (y & Ny); [rewrite xs_app; reflexivity|]. rewrite xs_app, heard_app in Ny. cbn [xs flat_map app] in Ny. change (heard AtClient (stream s0) [XDec AtClient (Deliver s0 fs f) j]) with (@nil (bytes * unit3)) in Ny. rewrite app_nil_r in Ny.
      destruct Pu as (txt & q & blk & N). rewrite !xs_app, !heard_app in N. change (heard AtClient (stream s0) (xs [CX (XDec AtClient (Deliver s0 fs f) j)])) with (@nil (bytes * unit3)) in N. rewrite app_nil_r, nth_error_app1 in N by (apply nth_error_Some; congruence).
      apply Bool.diff_true_false. rewrite <- Z. symmetry. apply promised_unit_is. exists txt, q, blk. exact N.
    + exists s0, fs, f. split; [reflexivity|]. rewrite Ea. apply promised_unit_is. cbn [lab1] in Q. destruct (promised_unit c1 (stream s0) j); [reflexivity|discriminate Q].
  - intros i p n T. apply in_split in T as (a & b & E). destruct (lab_at _ _ _ _ _ E) as (c1 & e & c2 & _ & X & _). destruct (lab_cases ([] ++ c1) e) as [Q|(s0 & fs & f & j & _ & Q)]; rewrite Q in X; discriminate X.
Qed.
(** So each conforming connection has a record of a server that goes by what
    it sees and keeps its duty.  No answer has to come after the request was
    read. *)
Theorem every_conn23 qr cc sc c : rle r ByteG = true -> PConf c -> Read_out c ->
  exists t, conn t = c /\ (exists B, Kept (Serves23 P o v r cfg) B /\ One_way viewq B /\ B t) /\ forall x y, t = x ++ y -> Trusted_of qr cc sc Http3 x.
Proof.
  intros L C O. destruct (lab_lawful c C O) as [K N]. destruct (every_hist23 qr cc sc (lab c) L K) as (_ & B & T); [intros i u n X; destruct (N _ _ _ X)|left; intros a i u q b E; destruct (N i u (TPush q)); rewrite E; apply in_elt|].
  exists (file (lab c)). split; [now rewrite file_conn, lab_conn|auto].
Qed.
End Accounts.
