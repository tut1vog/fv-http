(** * SK-Q7-E3-C2 (file SKCutTwoEx): a beginning over HTTP/2 (T135)

    The server says a 200 and "pa" on a stream, and then resets it ([rst_]).
    - [before_reset]: when "pa" has been read and the reset has not, a cache
      can put it down as a beginning, and not as a whole;
    - [after_reset]: when the reset has been read, what has come is given up
      ([SKCut.Given_up]).  It is the same content, and still no whole.

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFOrigin HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx.
From FvHttp Require Import TRGate TRTalk TRLink FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext HFH2Frames HFH2Fields HFH2Message FSH3Push FSH3Entry QARead HFServerConn HFClientConn.
From FvHttp Require Import SKPart SKPartRun SKPartLink SKCut SKCutLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation base := HFH2Fields.base.
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation lift := SKH2Push23.lift.

Definition rst_moves := hello_ ++ passes Client (HFXH2Ex.head_ 1 5 (HFXH2Ex.get_ ++ HFXH2Ex.auth (B "a"))) ++ passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 1 0 (B "pa")) ++ passes Server (reset_ 1 8).
Definition rst_c : list iev := Eval vm_compute in trace_ rst_moves.
Lemma rst_is : rst_c = trace_ rst_moves. Proof. vm_compute. reflexivity. Qed.
Theorem rst_conf v r : PConf v r lims tops rst_c.
Proof. rewrite rst_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
(** The uses come before the reset is read. *)
Definition rst_ : list rev2 := label (fun _ => 0) [] (firstn 20 rst_c) ++ [RMake (Some 1)] ++ label (fun _ => 0) (firstn 20 rst_c) (firstn 8 (skipn 20 rst_c)) ++ use 24 45 1 ++ label (fun _ => 0) (firstn 28 rst_c) (skipn 28 rst_c).
Definition front_ : list rev2 := firstn 50 rst_.
Lemma rst_wire : conn rst_ = rst_c. Proof. vm_compute. reflexivity. Qed.
Theorem rst_formal v r ru cc sc : HConf v r lims tops (lift rst_) /\ forall x y, lift rst_ = x ++ y -> Trusted_of ru cc sc Http2 x.
Proof.
  pose proof (goes_pconf rst_ _ v r ltac:(vm_compute; reflexivity) rst_wire (rst_conf v r)) as C. pose proof C as ((s & R) & _). pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (F : By_filing rst_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source rst_) by (apply ownb_ok; vm_compute; reflexivity).
  split; [exact Ch|]. apply (trusted23 _ _ _ _ _ Ch (lift_lane _ F)). apply serves_back. split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)].
Qed.

(** ** What the client has *)
Definition ex_pa := Exch ask_a (mkResp 200 [] (B "pa")) 5 10.
Lemma cut_pa t : FSH2Msg.heard_on Client 1 (hconn (lift t)) = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk false (B "pa")] -> cut2 (lift t) (code2 (lane 1)) (B "GET") (x_ans ex_pa).
Proof.
  intros H. exists 1, 200, (status_ (B "200")), [], [HFH2Frames.Chunk false (B "pa")]. split; [reflexivity|]. split; [exact H|]. split; [constructor|]. split; [exact (proj1 (ok_response []))|]. split; [lia|]. split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  constructor; [eexists; reflexivity|constructor].
Qed.
Lemma open_still t : FSH2Msg.heard_on Client 1 (hconn (lift t)) = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk false (B "pa")] -> forall m a, ~ ans2 (lift t) (code2 (lane 1)) m a.
Proof. intros H m a A. exact (cut2_apart _ _ _ _ _ _ A (cut_pa t H)). Qed.

Section Caches.
Variables (ru : QARead.rule) (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation all2 := (fun _ : unit => Http2).
Local Abbreviation Seen2 := (Seen_at ru cc sc FSH3Entry.base3 unit all2 (fun _ => []) (fun _ => lift rst_) (fun _ _ => 6) (fun _ _ _ => False)).
Lemma put_down t b : lift rst_ = lift t ++ b -> SKReuseSD.Asked_on (hconn (lift t)) 1 (B "GET") (get_by (B "a")) [] -> FSH2Msg.heard_on Client 1 (hconn (lift t)) = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk false (B "pa")] ->
  forallb (fun p => takenb t p 1) (octets t 1) = true -> In 24 (octets t 1) -> Seen2 (at_ 1) ex_pa false.
Proof.
  intros E A H Bk I. exists (lift t), b. split; [exact E|]. split; [|split; [|intros j []]].
  - split; [|split; [exact (cut_pa t H)|split; [|split; [intros; cbn; lia|cbn; lia]]]].
    + change (SKCacheLink.req2 (lift t) (code2 (lane 1)) (x_ask ex_pa)). exists 1, (B "GET"), (get_by (B "a")), []. split; [reflexivity|]. split; [exact A|reflexivity].
    + exists tt, 24. change (SKCacheLink.octs2 (lift t) (code2 (lane 1)) tt 24). exists 1. split; [reflexivity|now apply octets_are].
  - right. intros [] p O. change (SKCacheLink.octs2 (lift t) (code2 (lane 1)) tt p) in O. destruct O as (i & Q & O). apply code2_inj, lane_inj in Q as <-. exists (lane 1). split; [exact (booked_ok t 1 Bk p O)|reflexivity].
Qed.
Lemma never_whole ex : ~ Seen2 (at_ 1) ex true.
Proof.
  intros (a & b & E & (_ & A & _) & _). change (lift rst_ = a ++ b) in E. change (ans2 a (code2 (lane 1)) (req_method (x_ask ex)) (x_ans ex)) in A. destruct A as (i & st & gs & Q & (_ & _ & _ & infos & f & es & H & _ & Cl & _) & _). apply code2_inj, lane_inj in Q as <-.
  assert (Hh : FSH2Msg.heard_on Client 1 (hconn a) ++ FSH2Msg.heard_on Client 1 (hconn b) = [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk false (B "pa")]) by (rewrite <- heard_on_app; etransitivity; [exact (f_equal (FSH2Msg.heard_on Client 1) (eq_trans (eq_sym (hconn_app a b)) (f_equal hconn (eq_sym E))))|vm_compute; reflexivity]).
  rewrite H, <- app_assoc in Hh. destruct infos as [|x [|y infos]]; cbn in Hh; [|discriminate Hh|destruct infos; discriminate Hh]. injection Hh as -> _ Hh. cbn in Cl. destruct es as [|e0 [|e1 es]]; [inversion Cl| |destruct es; discriminate Hh]. injection Hh as -> _. inversion Cl as [| |? ? F]; subst. inversion F.
Qed.
Lemma asked_1 t : FSH2Msg.said_on Client 1 (hconn (lift t)) = [HFH2Frames.Head true (get_by (B "a"))] -> SKReuseSD.Asked_on (hconn (lift t)) 1 (B "GET") (get_by (B "a")) [].
Proof.
  intros S. change (HFH2Message.request base (B "GET") (get_by (B "a")) (FSH2Msg.said_on Client 1 (hconn (lift t))) /\ [] = HFH2Message.body (FSH2Msg.said_on Client 1 (hconn (lift t)))). rewrite S. split; [apply get_request; auto|reflexivity].
Qed.
Theorem before_reset v r : HConf v r lims tops (lift rst_) /\ Trusted_of ru cc sc Http2 (lift rst_) /\ Seen2 (at_ 1) ex_pa false /\ (forall ex, ~ Seen2 (at_ 1) ex true) /\
  Says (ans2 (lift front_) (code2 (lane 1)) (B "GET")) (cut2 (lift front_) (code2 (lane 1)) (B "GET")) (broke2 (lift front_) (code2 (lane 1))) (Beginning (x_ans ex_pa)).
Proof.
  destruct (rst_formal v r ru cc sc) as (Ch & Tr). split; [exact Ch|]. split; [exact (Tr _ [] (eq_sym (app_nil_r _)))|]. split; [|split; [exact never_whole|]].
  - apply (put_down front_ (lift (skipn 50 rst_))); [unfold lift; rewrite <- map_app; f_equal; symmetry; apply firstn_skipn|apply asked_1; vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; tauto].
  - apply Sy_some; [apply cut_pa; vm_compute; reflexivity|]. intros [(i & txt & kp & Q & I)|[(w & c0 & I)|[I|(why & I)]]]; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I.
Qed.
Theorem after_reset : hconn (lift rst_) = rst_c /\ Says (ans2 (lift rst_) (code2 (lane 1)) (B "GET")) (cut2 (lift rst_) (code2 (lane 1)) (B "GET")) (broke2 (lift rst_) (code2 (lane 1))) (Given_up (x_ans ex_pa)).
Proof.
  split; [vm_compute; reflexivity|]. apply Sy_cut; [apply cut_pa; vm_compute; reflexivity|]. left. exists 1. do 2 eexists. split; [reflexivity|]. vm_compute. do 31 right. left. reflexivity.
Qed.
End Caches.
