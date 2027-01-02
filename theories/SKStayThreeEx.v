(** * SK-Q7-E4-A (file SKStayThreeEx): a stream of HTTP/3 that the server has
      reset, before the client is told and after (T153, T156, T159, T160)

    - [unseen_reset]: two executions that conform.  They are the same but for
      the last event, which is the server's reset.  The client has done and
      has been told the same in both, yet the verdict of [SKCut.Says] is
      [Beginning] in one and [Given_up] in the other.  So [SKCut.broke3] is
      not something a client can go by; [SKStop3.told_says] gives [Beginning]
      in both, and [told_now]: [Given_up] once the client is told;
    - [late3]: the server resets its stream when the content of its response
      has not come yet; then it comes, the client reads and uses it, and is
      told of the reset.  [late_run], [late_not_old]: it is an execution with
      late octets, and there is none of HF with the events in this order;
    - [late_put]: what the client puts down there, after all this, is put
      down in the sense of [SKTurn.Put_], and was made for its request;
    - [three_life]: the connection of [SKMendThreeEx], with one more use, of
      the end of the second response for the first request.  The whole is an
      execution and is not [SKTurn.Backed]; what the cache had put down
      before, and its answer, are good.

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex TRTalk FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Done FSH3Msg FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushCheck FSH3Push23Ex FS23Nine FS23Trust.
From FvHttp Require TRLink HFCachePolicyUse HFH3Fields HFH3Frames HFH3Message HFH3Examples HFWebTarget HFContext SKH3Push23 SKH3Push23Ex SKReuseSD.
From FvHttp Require Import SKReuse SKCacheRun SKCacheLink SKCacheGrant SKCacheRunEx SKCacheThreeEx SKPart SKPartRun SKPartLink SKPartThreeEx SKCut SKCutLink SKCutThreeEx SKTurn SKMendEx SKMendThreeEx SKStop3 SKLife SKLifeEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation fields2 := HFXH2PairEx.fields2.

(** ** A reset that is not seen *)
Definition calm3 : list qev := firstn (len reset3 - 1) reset3.
Lemma calm_reset : reset3 = calm3 ++ [QConn (CX (XReset AtServer 0))]. Proof. vm_compute. reflexivity. Qed.
Theorem calm3_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain calm3.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
Local Abbreviation c0 := (code (TReq 0)).
Local Abbreviation whole3 t := (ans3_end base3 t c0 (B "GET")).
Local Abbreviation part3 t := (cut3 t c0 (B "GET")).
Lemma same_rd : filter rd (conn reset3) = filter rd (conn calm3). Proof. vm_compute. reflexivity. Qed.
Lemma calm_cut : part3 calm3 (x_ans ex3_a). Proof. exact (cut_same _ _ _ _ _ same_rd reset_cut3). Qed.
Lemma calm_open : ~ broke3 calm3 c0.
Proof. intros [(x & i & _ & _ & [I|I])|[I|(w & I)]]; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I. Qed.
Lemma not_told t : bare t = calm3 \/ bare t = reset3 -> (forall i, ~ In (TTold i) t) -> ~ broke3_told t c0.
Proof.
  intros D N [(x & i & _ & _ & [I|I])|[I|(w & I)]]; [exact (N _ I)|..]; destruct D as [D|D]; rewrite D in I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I.
Qed.
Lemma old_told t i : ~ In (TTold i) (map TQ t). Proof. intros I. apply in_map_iff in I as (e & X & _). discriminate X. Qed.
Lemma old_bare t : bare (map TQ t) = t. Proof. induction t as [|e t IH]; [reflexivity|]. cbn [map]. change (TQ e :: map TQ t) with ([TQ e] ++ map TQ t). rewrite bare_app, IH. reflexivity. Qed.
Theorem unseen_reset o v r : FSH3PushMsg.Linked lanes_p o v r plain calm3 /\ FSH3PushMsg.Linked lanes_p o v r plain reset3 /\ view (map TQ calm3) = view (map TQ reset3) /\
  Says (whole3 calm3) (part3 calm3) (broke3 calm3 c0) (Beginning (x_ans ex3_a)) /\ Says (whole3 reset3) (part3 reset3) (broke3 reset3 c0) (Given_up (x_ans ex3_a)) /\
  told_says base3 (map TQ calm3) c0 (B "GET") (Beginning (x_ans ex3_a)) /\ told_says base3 (map TQ reset3) c0 (B "GET") (Beginning (x_ans ex3_a)).
Proof.
  split; [apply calm3_linked|]. split; [apply reset3_linked|]. split; [vm_compute; reflexivity|]. split; [apply Sy_some; [exact calm_cut|exact calm_open]|]. split; [|split].
  - apply Sy_cut; [exact reset_cut3|]. left. exists (TReq 0), 0. split; [reflexivity|]. split; [left; auto|]. left. vm_compute. tauto.
  - unfold told_says. apply Sy_some; [rewrite old_bare; exact calm_cut|]. apply not_told; [left; apply old_bare|apply old_told].
  - unfold told_says. apply Sy_some; [rewrite old_bare; exact reset_cut3|]. apply not_told; [right; apply old_bare|apply old_told].
Qed.

(** ** Whether it is an execution with late octets *)
Definition toldb (i : nat) (t : list tev) : bool := existsb (fun e => match e with TTold j => j =? i | _ => false end) t.
Lemma toldb_is i t : toldb i t = true <-> In (TTold i) t.
Proof.
  unfold toldb. rewrite existsb_exists. split; [intros ([|j m|j] & I & E); try discriminate E; apply Nat.eqb_eq in E as ->; exact I|intros I; eexists; split; [exact I|apply Nat.eqb_refl]].
Qed.
Definition reads_b (t : list tev) (e : qev) : bool := forallb (fun c => match c with CX (XRead AtClient i _ _) | CEnd AtClient i => negb (toldb i t) | _ => true end) (conn [e]).
Definition lok (t : list tev) (s : ist) (e : tev) : bool := match e with
  | TQ e => qok (bare t) s e && reads_b t e
  | TLate i m => x_reset s AtServer i && (0 <? m) && (x_come s AtServer i + m <=? len (x_txt s AtServer i))
  | TTold i => x_live s AtClient && x_reset s AtServer i && negb (endedb i (conn (bare t))) end.
Definition lnext (s : ist) (e : tev) : ist := match e with TQ e => qnext s e
  | TLate i m => Ist (x_txt s) (at_lane (x_come s) AtServer i (x_come s AtServer i + m)) (x_took s) (x_fin s) (x_reset s) (x_stop s) (x_live s) | TTold _ => s end.
Fixpoint lgo (t : list tev) (s : ist) (l : list tev) : bool := match l with [] => true | e :: r => lok t s e && lgo (t ++ [e]) (lnext s e) r end.
Lemma qok_step t s e : qok t s e = true -> QStep t s e (qnext s e).
Proof.
  intros K. destruct e as [src|k e|e|j op|i p n]; cbn [qok qnext] in *; rewrite ?andb_true_iff in K.
  - destruct K as [A C]. constructor; [exact A|]. intros i ->. exact C.
  - destruct K as [[A C] D]. exact (QS_put _ _ _ _ _ (cok_step _ _ A) C (proj1 (Nat.ltb_lt _ _) D)).
  - destruct K as [A C]. exact (QS_conn _ _ _ _ (cok_step _ _ A) (proj1 (negb_true_iff _) C)).
  - now constructor.
  - destruct K as [[[A C] D] F]. constructor; [exact A|exact C|exact (proj2 (in_message_dec _ _) D)|]. destruct n as [j|q]; [|exact I]. cbn in F. apply andb_true_iff in F as [F G]. split; [exact (proj1 (Nat.eqb_eq _ _) F)|exact (proj1 (begunb_is _ _) G)].
Qed.
Lemma lgo_run l : forall t s, LRun t s -> lgo t s l = true -> exists s', LRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s R G; [exists s; now rewrite app_nil_r|]. cbn [lgo] in G. apply andb_true_iff in G as [K G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. refine (IH _ _ _ G). destruct e as [e|i m|i]; cbn [lok lnext] in *; rewrite ?andb_true_iff in K.
  - destruct K as [A N]. apply (L_q _ _ _ _ R (qok_step _ _ _ A)). intros i Q T. apply toldb_is in T. unfold reads_b in N. rewrite forallb_forall in N. destruct Q as [(txt & u & Q)|Q]; specialize (N _ Q); cbn in N; rewrite T in N; discriminate N.
  - destruct K as [[A C] D]. apply L_late; [exact R|exact A|now apply Nat.ltb_lt|now apply Nat.leb_le].
  - destruct K as [[A C] D]. apply L_told; [exact R|exact A|exact C|]. intros I. apply endedb_in in I. rewrite I in D. discriminate D.
Qed.
Lemma lgoes l : lgo [] ist0 l = true -> exists s, LRun l s. Proof. exact (lgo_run l [] ist0 L_here). Qed.
Theorem told_now : (exists s, LRun (map TQ reset3 ++ [TTold 0]) s) /\ told_says base3 (map TQ reset3 ++ [TTold 0]) c0 (B "GET") (Given_up (x_ans ex3_a)).
Proof.
  split; [apply lgoes; vm_compute; reflexivity|]. assert (E : bare (map TQ reset3 ++ [TTold 0]) = reset3) by (rewrite bare_app, old_bare; apply app_nil_r). unfold told_says. rewrite E. apply Sy_cut; [exact reset_cut3|].
  left. exists (TReq 0), 0. split; [reflexivity|]. rewrite E. split; [left; auto|]. left. apply in_or_app. right. now left.
Qed.

(** ** Octets that come late *)
Definition before3 : list qev := wire_ greet ++ asks_ 0 (blk_ x61) (fields2 qa) ++ mk (TReq 0) ++ [QPut 0 (says_ AtServer 0 blk_200 head_200); QPut 0 (CX (XSay AtServer 0 hi_t (UFrame (FData (B "hi"))) None))] ++ wire_ (reads_ AtClient 0 blk_200 head_200).
Definition late3 : list tev := map TQ (before3 ++ [QConn (CX (XReset AtServer 0))]) ++ [TLate 0 4; TQ (QConn (CX (XRead AtClient 0 hi_t (UFrame (FData (B "hi"))))))] ++ map TQ (takes_ 0 0 14 (TReq 0)) ++ [TTold 0].
Theorem late_run : exists s, LRun late3 s. Proof. apply lgoes; vm_compute; reflexivity. Qed.
Theorem late_not_old : ~ exists s, QRun (before3 ++ [QConn (CX (XReset AtServer 0)); QConn (CX (XArrive AtServer 0 4)); QConn (CX (XRead AtClient 0 hi_t (UFrame (FData (B "hi")))))]) s.
Proof. intros (s & R). exact (old_no_late _ _ _ _ 4 _ R (or_introl eq_refl)). Qed.
Lemma late_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain (early late3).
Proof.
  let y := eval vm_compute in (early late3) in replace (early late3) with y by (vm_compute; reflexivity).
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
Lemma late_cut : part3 (bare late3) (x_ans ex3_a).
Proof. apply (cut_same reset3); [vm_compute; reflexivity|exact reset_cut3]. Qed.
Section Ends.
Variables (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation all3 := (fun _ : unit => Http3).
Local Abbreviation alone := (fun (_ : unit) (_ _ : nat) => False).
Local Abbreviation ru := (QARead.std sc).
Theorem late_put (o : order) (v : HFH3Control.side -> FSH3Local.level) (r : timing) : FSH3PushMsg.Linked lanes_p o v r plain (early late3) /\ Put_late base3 (fun _ => 6) late3 c0 ex3_a false /\ told_says base3 late3 c0 (B "GET") (Given_up (x_ans ex3_a)) /\
  Runs_ ru cc sc unit all3 (fun _ => early late3) /\ Backed cc sc Http3 (early late3) /\ Put_ cc sc base3 unit all3 (fun _ => []) (fun _ => early late3) (fun _ n => 6) alone (tt, c0) ex3_a false.
Proof.
  assert (P : Put_late base3 (fun _ => 6) late3 c0 ex3_a false).
  { split; [apply (req_first (bare late3)); vm_compute; reflexivity|]. split; [exact late_cut|]. split; [apply (message_at (bare late3) 0 0); vm_compute; reflexivity|]. split; [intros; cbn; lia|cbn; lia]. }
  pose proof (late_linked o v r) as K. split; [exact K|].
  assert (Ru : Runs_ ru cc sc unit all3 (fun _ => early late3)) by (intros c; split; [exact (proj1 K)|exact (FSH3PushMsg.push_good _ _ _ _ _ _ K)]).
  assert (Bk : Backed cc sc Http3 (early late3)) by exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) (early late3) [] (eq_sym (app_nil_r _))).
  split; [exact P|]. split.
  { unfold told_says. apply Sy_cut; [exact late_cut|]. left. exists (TReq 0), 0. split; [reflexivity|]. split; [left; auto|]. left. apply toldb_is. vm_compute. reflexivity. }
  split; [exact Ru|]. split; [exact Bk|].
  apply (seen_put cc sc base3 unit all3 (fun _ => []) (fun _ => early late3) (fun _ n => 6) alone Ru (fun _ => Bk)).
  destruct (late_front ru cc sc base3 [] (fun _ => 6) late3 late3 [] c0 ex3_a false (eq_sym (app_nil_r _)) (fun _ _ _ => Nat.le_refl _) P) as (_ & _ & L).
  exists (early late3), []. split; [symmetry; apply app_nil_r|]. split; [exact L|]. split; [|intros j []]. right. exact (all_taken (early late3) 0 14 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
Qed.

(** ** The cache of [SKMendThreeEx], and a wrong use after *)
Definition wrong3 : list qev := [QTake 4 0 (TReq 0)].
Local Abbreviation whole := (whole_ cc sc unit all3 (fun _ => three_) (fun _ => wrong3)).
Theorem three_life (o : order) (v : HFH3Control.side -> FSH3Local.level) (r : timing) Sel strict obs : Mended cc sc base3 unit all3 (fun _ => []) (fun _ => three_) (fun _ => clk_3) alone (3, 0) (tt, code (TReq 0)) (tt, code (TReq 4)) Sel strict obs /\
  Runs_ ru cc sc unit all3 whole /\ ~ Backed cc sc Http3 (whole tt) /\
  Put_ cc sc base3 unit all3 (fun _ => []) whole (fun _ => clk_3) alone (tt, code (TReq 0)) (ex_begin (3, 0)) false /\ Put_ cc sc base3 unit all3 (fun _ => []) whole (fun _ => clk_3) alone (tt, code (TReq 4)) (ex_rest (3, 0)) true /\
  exists z ez m s, In (z, ez) (exchanges (mend_group (3, 0) (tt, code (TReq 0)) (tt, code (TReq 4)) strict)) /\ m <= 17 /\ mend_world m (ask_all (3, 0)) = Some s /\ sh_body s = B "abcd".
Proof.
  destruct (three_mended cc sc o v r Sel strict obs) as (K & M & _). split; [exact M|].
  assert (Ru : Runs_ ru cc sc unit all3 whole).
  { intros c. split; [exact (goes_qrun (three_ ++ wrong3) ltac:(vm_compute; reflexivity))|]. assert (E : wc (three_ ++ wrong3) = wc three_) by (vm_compute; reflexivity). change (TRDesyncPair.Good3 (wc (three_ ++ wrong3))). rewrite E. exact (FSH3PushMsg.push_good _ _ _ _ _ _ K). }
  split; [exact Ru|]. destruct (mended_life cc sc base3 unit all3 (fun _ => []) (fun _ => three_) (fun _ => wrong3) (fun _ => clk_3) alone (3, 0) _ _ Sel strict obs _ M Ru (or_introl (fun x H => H))) as (P0 & P1 & b & _ & -> & z & ez & m & s & I & L & _ & W).
  split; [|split; [exact P0|split; [exact P1|exists z, ez, m, s; auto]]].
  intros ((Sa & _) & _). destruct (Ru tt) as [Rt Gt]. pose proof (lawful23s_of ru cc sc (QABound.solid_std sc) Http3) as La.
  refine (used_twice _ _ (whole tt) (QTake 4 0 (TReq 4)) (QTake 4 0 (TReq 0)) (code (TReq 4)) (code (TReq 0)) 4 0 (right3 base3) La Rt Gt _ _ _ _ _ Sa).
  - apply in_or_app. left. vm_compute. tauto.
  - exists (TReq 4). auto.
  - apply in_or_app. right. now left.
  - exists (TReq 0). auto.
  - discriminate.
Qed.
End Ends.
