(** * SK-Q7-E3-C (file SKPartThreeEx): the end of a response, over HTTP/3

    - [short_as_whole]: the server says 200 and "hi" on a stream; the client
      has read the field section and not yet the content.
      [SKCacheLink.reads3], as it stands since SK-Q7-E3-B, puts down a whole
      response with no content ([SKCacheLink.Log]), on a record that is
      [Trusted_of].  [SKPartLink.reads3_end] does not;
    - [read_to_end]: when the client has seen the ends, both exchanges of
      [SKCacheThreeEx.confirmed3] are put down by [SKPartLink.reads3_end].

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex TRTalk FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Done FSH3Msg FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushCheck FSH3Push23Ex FS23Nine FS23Trust.
From FvHttp Require HFH3Fields HFH3Frames HFH3Message HFH3Examples HFContext SKH3Push23 SKH3Push23Ex SKReuseEx SKCacheLinkEx.
From FvHttp Require Import SKReuse SKCacheRun SKCacheLink SKCacheRunEx SKCacheThreeEx SKPartLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation clock_ := SKCacheLinkEx.clock_.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation the_tag := SKReuseEx.the_tag.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation R3 := (reads3 base3).
Local Abbreviation E3 := (reads3_end base3).

(** ** A beginning taken for the whole *)
Definition short3 : list qev := wire_ greet ++ asks_ 0 (blk_ x61) (fields2 qa) ++ mk (TReq 0) ++ [QPut 0 (says_ AtServer 0 blk_200 head_200); QPut 0 (CX (XSay AtServer 0 hi_t (UFrame (FData (B "hi"))) None)); QConn (fin_ 0)] ++ wire_ (reads_ AtClient 0 blk_200 head_200) ++ takes_ 0 0 10 (TReq 0).
Theorem short3_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain short3.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
Lemma no_data : accepted base3 (HFH3Frames.Reply get_) [HFH3Frames.Headers head_200].
Proof. exists [], head_200, []. left. split; [reflexivity|]. split; [constructor|]. destruct get_plain. apply (ok_final get_ [(B "etag", SKH2Reach.tag_)] [] None); auto; [exact tag_line|now left|exact I]. Qed.
Definition ex_short := Exch ask3_a (mkResp 200 the_tag []) 5 10.
Lemma ans_short : ans3 base3 short3 (code (TReq 0)) (B "GET") (x_ans ex_short).
Proof.
  exists (TReq 0), 0, [HFH3Frames.Headers head_200], 200, head_200, []. split; [reflexivity|]. split; [left; auto|]. split.
  - replace (skipn (skips 0) (heard AtClient 0 (xs (conn short3)))) with [(frame_of blk_200, UFrame (FHeaders blk_200))] by (vm_compute; reflexivity).
    eapply (G_head _ 0 0 (frame_of blk_200) blk_200 (sec_ 0 blk_200) head_200 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_end].
  - split; [split; [exact no_data|exists [], []; split; [reflexivity|left; reflexivity]]|]. split; [exact (ok_status [(B "etag", SKH2Reach.tag_)] eq_refl)|vm_compute; reflexivity].
Qed.
Lemma no_ends i : ~ In (CEnd AtClient i) (conn short3).
Proof. intros I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I. Qed.
Theorem short_as_whole ru cc sc o v r : FSH3PushMsg.Linked lanes_p o v r plain short3 /\ Trusted_of ru cc sc Http3 short3 /\ SKCacheLink.Log _ R3 short3 (fun _ => 6) (code (TReq 0)) ex_short /\
  In (QPut 0 (CX (XSay AtServer 0 hi_t (UFrame (FData (B "hi"))) None))) short3 /\ forall clk n ex, ~ SKCacheLink.Log _ E3 short3 clk n ex.
Proof.
  pose proof (short3_linked o v r) as K. split; [exact K|]. split; [exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) short3 [] (eq_sym (app_nil_r _)))|]. split; [|split; [vm_compute; tauto|]].
  - split; [apply req_first; vm_compute; reflexivity|]. split; [exact ans_short|]. split; [apply (message_at _ 0 0); vm_compute; reflexivity|]. split; [exact (all_taken short3 0 10 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|]. split; [intros; cbn; lia|intros; cbn; lia].
  - intros clk n ex (_ & (x & i & es & st & gs & d & _ & I) & _). exact (no_ends i I).
Qed.

(** ** Both, to the end *)
Definition whole3 : list qev := wire_ greet ++ first3 ++ [QConn (CEnd AtClient 0)] ++ next3 ++ [QConn (CEnd AtClient 4)].
Theorem whole3_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain whole3.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
Theorem read_to_end ru cc sc o v r : FSH3PushMsg.Linked lanes_p o v r plain whole3 /\ Trusted_of ru cc sc Http3 whole3 /\
  SKCacheLink.Log _ E3 whole3 (clock_ k3) (code (TReq 0)) ex3_a /\ SKCacheLink.Log _ E3 whole3 (clock_ k3) (code (TReq 4)) ex3_if.
Proof.
  pose proof (whole3_linked o v r) as K. split; [exact K|]. split; [exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) whole3 [] (eq_sym (app_nil_r _)))|]. split.
  - split; [apply (req_first whole3); vm_compute; reflexivity|]. split; [|split; [apply (message_at _ 0 0); vm_compute; reflexivity|split; [exact (all_taken whole3 0 14 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|]]].
    + exists (TReq 0), 0, [HFH3Frames.Headers head_200; HFH3Frames.Data (B "hi")], 200, head_200, (B "hi"). split; [|vm_compute; tauto]. split; [reflexivity|]. split; [left; auto|]. split.
      * replace (skipn (skips 0) (heard AtClient 0 (xs (conn whole3)))) with [(frame_of blk_200, UFrame (FHeaders blk_200)); (hi_t, UFrame (FData (B "hi")))] by (vm_compute; reflexivity).
        eapply (G_head _ 0 0 (frame_of blk_200) blk_200 (sec_ 0 blk_200) head_200 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
      * split; [split; [exact (right_200 _)|exists [], [B "hi"]; split; [reflexivity|left; reflexivity]]|]. split; [exact (ok_status [(B "etag", SKH2Reach.tag_)] eq_refl)|vm_compute; reflexivity].
    + split; [intros a b _ _; cbn; unfold SKCacheLinkEx.clock_; destruct (_ <? _); lia|]. intros a e b i p E (x & -> & Ex) _.
      pose proof (take_soon whole3 k3 i a b p x (code (TReq 0)) ltac:(vm_compute; reflexivity) E Ex) as L. etransitivity; [apply Nat.eq_le_incl, SKCacheLinkEx.clock_lo; exact L|cbn; lia].
  - split; [apply (req_next whole3); vm_compute; reflexivity|]. split; [|split; [apply (message_at _ 4 0); vm_compute; reflexivity|split; [exact (all_taken whole3 4 10 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|]]].
    + exists (TReq 4), 4, [HFH3Frames.Headers head_304], 304, head_304, []. split; [|vm_compute; tauto]. split; [reflexivity|]. split; [left; auto|]. split.
      * replace (skipn (skips 4) (heard AtClient 4 (xs (conn whole3)))) with [(frame_of blk_304, UFrame (FHeaders blk_304))] by (vm_compute; reflexivity).
        eapply (G_head _ 4 0 (frame_of blk_304) blk_304 (sec_ 4 blk_304) head_304 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_end].
      * split; [split; [exact right_304|exists [], []; split; [reflexivity|left; reflexivity]]|]. split; [exact status_304|vm_compute; reflexivity].
    + split; [|intros a e b i p _ _ _; cbn; unfold SKCacheLinkEx.clock_; destruct (_ <? _); lia]. intros a b E (j & Q & G). apply (code_inj (TReq 4) (TReq j)) in Q. injection Q as <-.
      pose proof (open_late whole3 k3 4 a b ltac:(vm_compute; reflexivity) E G) as L. etransitivity; [|apply Nat.eq_le_incl; symmetry; apply SKCacheLinkEx.clock_hi; exact L]. cbn. lia.
Qed.
