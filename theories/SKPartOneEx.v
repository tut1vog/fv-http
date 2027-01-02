(** * SK-Q7-E3-C2 (file SKPartOneEx): two parts from one connection (T137)

    One connection of HTTP/1.1 that is kept: a GET for the first two octets
    and its 206, then a GET for the rest and its 206, with the same strong tag
    ([parts1]).  It conforms under every reading and at any level
    ([parts_conf]), and its record is [Trusted_of] ([parts_trusted]).

    [merged1]: a cache puts down each 206 at the moment when it was read to
    its end ([SKCutLink.Seen_at]), puts the two together
    ([SKPartRun.Stores]), and answers a GET for the whole with the union.
    Every condition of [SKCutLink.cut_answers] and [SKCutLink.cut_fill] holds
    here, and the content is what the resource was when the second was made.
    Nothing in between is taken on trust: both exchanges are read off the
    octets of this connection.

    Times are not on the wire; the clock is chosen here.  This is an
    execution of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets QARead QABound TRCommon TRTalk TRMade1 TRNumber HSDInterp HSDH1 HSLimit HSRefuse HSIdle HSDZero HSDHead FSHead FSLocal FSInterp FSOrder FSApart FSCandSide FSCandState SKH1Ends SKH1Duty FS23Nine FS23Trust.
From FvHttp Require TRLinks HFContext FSH3Entry HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeUnion HFCacheRangeInvalidation HFCachePolicyEx HFMethod Conditional CacheMore HFReceive Client206 Range Cache TRLinkHist TRFound HFRepr SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx SKCacheOneEx.
From FvHttp Require Import SKCacheGrant SKPart SKPartRun SKPartLink SKPartEx SKCut SKCutOne SKCutLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import SKReuse SKCacheRun SKCacheLink SKCacheRunEx.
Local Abbreviation len := List.length.
Local Abbreviation conn := TRMade1.conn.
Local Abbreviation clock_ := SKCacheLinkEx.clock_.
Local Abbreviation mkResp := HFContext.mkResp.

(** ** The connection *)
Definition part_ask (v : bytes) : request := mkRequest (B "GET") (B "/a") (1, 1) [(B "Host", B "a"); (B "Range", v)] [] [].
Definition q0 := part_ask (B "bytes=0-1"). Definition q1 := part_ask (B "bytes=2-3").
Definition g0 : bytes := ser q0. Definition g1 : bytes := ser q1.
Definition t0_ : bytes := lines [B "HTTP/1.1 206 Partial Content"; B "ETag: ""v"""; B "Content-Range: bytes 0-1/4"; B "Content-Length: 2"; []] ++ B "ab".
Definition t1_ : bytes := lines [B "HTTP/1.1 206 Partial Content"; B "ETag: ""v"""; B "Content-Range: bytes 2-3/4"; B "Content-Length: 2"; []] ++ B "cd".
Definition part_fs (cr : bytes) : list field := [(B "ETag", B """v"""); (B "Content-Range", cr); (B "Content-Length", B "2")].
Definition r0 : response := mkResponse (1, 1) 206 (B "Partial Content") (part_fs (B "bytes 0-1/4")) (B "ab") [].
Definition r1 : response := mkResponse (1, 1) 206 (B "Partial Content") (part_fs (B "bytes 2-3/4")) (B "cd") [].
Lemma fine_0 : HFXPairEx.Fine q0. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma fine_1 : HFXPairEx.Fine q1. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma text_0 : RspOctets rstrict (B "GET") t0_ r0 CKeep. Proof. apply text_whole; vm_compute; reflexivity. Qed.
Lemma text_1 : RspOctets rstrict (B "GET") t1_ r1 CKeep. Proof. apply text_whole; vm_compute; reflexivity. Qed.
Definition one_0 := mkRinst 0 0 r0 t0_ 0.
Definition one_1 := mkRinst 1 0 r1 t1_ (len t0_).
Definition say_0 : list xev := [XcStart 0 q0 g0 0; XcWrite g0; XsArrive g0; XsTake 0 (HFSeq.Took q0) 0 (len g0) Reading false; XsAnswer 0 [one_0] false].
Definition had_0 : list xev := [XcArrive t0_; XcRead 0 r0 0 (len t0_) true MSend].
Definition say_1 : list xev := [XcStart 1 q1 g1 (len g0); XcWrite g1; XsArrive g1; XsTake 1 (HFSeq.Took q1) (len g0) (len g0 + len g1) Reading false; XsAnswer 1 [one_1] false].
Definition had_1 : list xev := [XcArrive t1_; XcRead 1 r1 (len t0_) (len t0_ + len t1_) true MSend].
Definition two1 : list xev := say_0 ++ [XsWrite t0_] ++ had_0 ++ say_1 ++ [XsWrite t1_] ++ had_1.
Ltac yes2 := first [reflexivity | discriminate | left; reflexivity | exact fine_0 | exact fine_1 | exact text_0 | exact text_1 | intros z; exact (SKCacheOneEx.reads_it _ _ _ z text_0) | intros z; exact (SKCacheOneEx.reads_it _ _ _ z text_1)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac text2 r := match r with r0 => constr:(t0_) | r1 => constr:(t1_) end.
Ltac go2 e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b) in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _)
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _)
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _)
    | XcRead _ ?r _ _ _ _ => let q := eval cbn [hd c_wait] in (hd q0 (c_wait k)) in let u := text2 r in refine (x_read c d k s q _ r u [] _ _ _ _ _ _ _ _)
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _)
    | XsTake _ (HFSeq.Took ?q) _ _ _ _ => refine (x_take c d k s q _ _ _ _ _ _ _ _)
    | XsAnswer _ [?g] _ => let g' := eval cbv delta [one_0 one_1] in g in match g' with mkRinst _ _ ?r ?u _ => refine (x_answer c d k s _ r u _ _ _ _ _ _ _ _ _ _) end
    | XsWrite ?v => refine (x_swrite c d k s v _ _ _ _)
    end end; yes2|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Lemma two_run : exists b, XRun cl2 origin2 two1 b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  unfold two1, say_0, had_0, say_1, had_1. cbn [app].
  go2 (XcStart 0 q0 g0 0). go2 (XcWrite g0). go2 (XsArrive g0). go2 (XsTake 0 (HFSeq.Took q0) 0 (len g0) Reading false). go2 (XsAnswer 0 [one_0] false). go2 (XsWrite t0_).
  go2 (XcArrive t0_). go2 (XcRead 0 r0 0 (len t0_) true MSend).
  go2 (XcStart 1 q1 g1 (len g0)). go2 (XcWrite g1). go2 (XsArrive g1). go2 (XsTake 1 (HFSeq.Took q1) (len g0) (len g0 + len g1) Reading false). go2 (XsAnswer 1 [one_1] false). go2 (XsWrite t1_).
  go2 (XcArrive t1_). go2 (XcRead 1 r1 (len t0_) (len t0_ + len t1_) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma two_base : Base LShould cl2 origin2 two1.
Proof. pose proof (closed_run _ _ _ two_run) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate. Qed.
Lemma two_client : ClientStrict two1.
Proof.
  unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z & m & E & S & _); try discriminate E.
  all: injection E as <- <- <- <- <-; vm_compute in S; discriminate S.
Qed.
Theorem parts_conf Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 two1.
Proof.
  destruct si as [z h]. pose proof (local_of _ _ _ (closed_run _ _ _ two_run)) as S. apply bare_conf; [exact two_base| | |].
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold two1, say_0, had_0, say_1, had_1, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[<-|[]]]; right.
    + exists q0, [XsArrive g0], 0, (len g0), Reading, false. eexists. reflexivity.
    + exists q1, [XsArrive g0; XsTake 0 (HFSeq.Took q0) 0 (len g0) Reading false; XsAnswer 0 [one_0] false; XsWrite t0_; XsArrive g1], (len g0), (len g0 + len g1), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. exact (proj1 (crule_part Strict two1) two_client).
Qed.

(** ** The record *)
Import SKCacheOneEx.
Definition part0 : list rev1 := map ROf say_0 ++ made_for 0 (len t0_) ++ [RWrite t0_ (seq 0 (len t0_))] ++ map ROf had_0 ++ used_for 0 0 (len t0_).
Definition part1 : list rev1 := map ROf say_1 ++ made_for 1 (len t1_) ++ [RWrite t1_ (seq (len t0_) (len t1_))] ++ map ROf had_1 ++ used_for 1 (len t0_) (len t1_).
Definition parts1 : list rev1 := part0 ++ part1.
Lemma parts1_conn : conn parts1 = two1. Proof. vm_compute. reflexivity. Qed.
Ltac le_now := apply Nat.leb_le; vm_compute; reflexivity.
Ltac lt_now := apply Nat.ltb_lt; vm_compute; reflexivity.
Theorem parts1_run : exists b, RRun (std origin2) cl2 origin2 parts1 b.
Proof.
  destruct two_run as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite parts1_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold parts1, part0, part1. rewrite !app_assoc.
  apply told_uses; [|intros p L; exists 1, (len t0_), (len t0_ + len t1_), true, false; split; [vm_compute; tauto|exact L]|lt_now].
  apply told_ofs; [|reflexivity]. apply told_write; [|le_now]. apply told_made; [|lt_now]. apply told_ofs; [|reflexivity].
  apply told_uses; [|intros p L; exists 0, 0, (len t0_), true, false; split; [vm_compute; tauto|exact L]|lt_now].
  apply told_ofs; [|reflexivity]. apply told_write; [|le_now]. apply told_made; [|lt_now]. apply (told_ofs []); [constructor|reflexivity].
Qed.
Theorem parts_trusted : Trusted_of (std origin2) cl2 origin2 Http1 parts1.
Proof.
  destruct parts1_run as (b & R). destruct (conf_fine LMust LMust (mkS WSend HSent) CFiles cl2 origin2 two1 eq_refl) as (W & _ & _); [vm_compute; reflexivity|apply parts_conf|].
  split; [|exact I]. split.
  - intros V. apply (viol_is cl2 origin2 _ _ R) in V; [|rewrite parts1_conn; exact W]. revert V. apply all_right. vm_compute. reflexivity.
  - change (~ FSCandState.Unsettled (conn parts1)). rewrite parts1_conn. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[<-|[]]]; le_now.
Qed.

(** ** The exchanges *)
Definition on_wire (q : request) : request := mkRequest (req_method q) (B "http://a/a") (1, 1) (req_fields q) [] [].
Definition ex_0 := Exch (on_wire q0) (mkResp 206 (rsp_fields r0) (B "ab")) 5 10.
Definition ex_1 := Exch (on_wire q1) (mkResp 206 (rsp_fields r1) (B "cd")) 11 12.
Definition k2 : nat := S (len part0).
Local Abbreviation all1 := (fun _ : unit => Http1).
Local Abbreviation rule_ := (std origin2).
Local Abbreviation alone := (fun (_ : unit) (_ _ : nat) => False).
Local Abbreviation Seen1 := (Seen_at rule_ cl2 origin2 FSH3Entry.base3 unit all1 (fun _ => http_) (fun _ => parts1) (fun _ => clock_ k2) alone).
Local Abbreviation begun_1 := (True_begun rule_ cl2 origin2 FSH3Entry.base3 unit all1 (fun _ => http_) (fun _ => parts1) (fun _ => clock_ k2)).
Lemma reads_only n w a z m : In (XcRead n w a z true m) two1 -> (n = 0 /\ w = r0 /\ a = 0 /\ z = len t0_) \/ (n = 1 /\ w = r1 /\ a = len t0_ /\ z = len t0_ + len t1_).
Proof. unfold two1, say_0, had_0, say_1, had_1. cbn [app In]. intros I. repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <- _; tauto|]). destruct I. Qed.
Lemma read_0 : In (XcRead 0 r0 0 (len t0_) true MSend) (conn part0). Proof. vm_compute. tauto. Qed.
Lemma read_1 : In (XcRead 1 r1 (len t0_) (len t0_ + len t1_) true MSend) (conn parts1). Proof. rewrite parts1_conn. unfold two1, say_0, had_0, say_1, had_1. cbn [app In]. tauto. Qed.
Lemma uses_are n a z t : incl (used_for n a z) t -> forall p, a <= p < a + z -> Takes t p n.
Proof. intros I p L. apply I. unfold used_for. apply in_map_iff. exists p. split; [reflexivity|apply in_seq; lia]. Qed.
Lemma second_late a b : parts1 = a ++ b -> Begun1 1 (conn a) -> k2 <= len a.
Proof.
  intros E G. destruct (le_lt_dec k2 (len a)) as [L|L]; [exact L|]. exfalso. assert (F : part0 = a ++ firstn (len part0 - len a) b).
  { transitivity (firstn (len part0) parts1); [unfold parts1; now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r|]. unfold k2 in L. now rewrite E, firstn_app, (firstn_all2 a) by lia. }
  assert (N : len (begun (conn part0)) = 1) by (vm_compute; reflexivity). rewrite F, conn_app, TRLinks.begun_app, length_app in N. unfold Begun1 in G. lia.
Qed.
Lemma seen_0 : Seen1 (tt, 0) ex_0 true.
Proof.
  exists part0, part1. split; [reflexivity|]. split; [|split; [|intros j []]].
  - split; [|split; [|split; [|split]]].
    + exists (mkQinst 0 q0 g0 0). split; vm_compute; reflexivity.
    + exists r0, 0, (len t0_), MSend. split; [exact read_0|reflexivity].
    + exists tt, 0, r0, 0, (len t0_), MSend. split; [exact read_0|]. split; [lia|lt_now].
    + intros a b _ _. cbn. unfold SKCacheLinkEx.clock_. destruct (_ <? _); lia.
    + cbn [fst snd x_got ex_0]. etransitivity; [apply Nat.eq_le_incl, SKCacheLinkEx.clock_lo; exact (Nat.lt_succ_diag_r (len part0))|lia].
  - right. intros [] p (w & a & z & m & J & L). assert (J' : In (XcRead 0 w a z true m) two1) by (rewrite <- parts1_conn; unfold parts1; rewrite conn_app; apply in_or_app; now left).
    apply reads_only in J' as [(_ & _ & -> & ->)|(X & _)]; [|discriminate X]. refine (uses_are 0 0 (len t0_) _ _ p L). intros e J'. unfold part0. rewrite !in_app_iff. tauto.
Qed.
Lemma clock_top n : clock_ k2 n <= 11. Proof. unfold SKCacheLinkEx.clock_. destruct (_ <? _); lia. Qed.
Lemma seen_1 : Seen1 (tt, 1) ex_1 true.
Proof.
  exists parts1, []. split; [symmetry; apply app_nil_r|]. split; [|split; [|intros j []]].
  - split; [|split; [|split; [|split]]].
    + exists (mkQinst 1 q1 g1 (len g0)). split; vm_compute; reflexivity.
    + exists r1, (len t0_), (len t0_ + len t1_), MSend. split; [exact read_1|reflexivity].
    + exists tt, (len t0_), r1, (len t0_), (len t0_ + len t1_), MSend. split; [exact read_1|]. split; [apply Nat.le_refl|lt_now].
    + intros a b E G. pose proof (second_late a b E G) as L. etransitivity; [|apply Nat.eq_le_incl; symmetry; exact (SKCacheLinkEx.clock_hi _ _ L)]. cbn. lia.
    + exact (Nat.le_trans _ 11 12 (clock_top _) ltac:(lia)).
  - right. intros [] p (w & a & z & m & J & L). cbn [fst snd] in J. change (In (XcRead 1 w a z true m) (conn parts1)) in J. rewrite parts1_conn in J.
    apply reads_only in J as [(X & _)|(_ & _ & -> & ->)]; [discriminate X|]. refine (uses_are 1 (len t0_) (len t1_) _ _ p L). intros e J'. unfold parts1, part1. rewrite !in_app_iff. tauto.
Qed.

(** ** What the origin made there *)
Lemma true_part g q cr x b : g < 20 -> Client206.client_part (part_fs cr) = Some (Range.CRSat x (S x) 4) -> HFReceive.placed (part_fs cr) b = Some (x, b) -> HFRepr.InData (B "abcd") (x, b) -> True_all world_ 2027 g q (mkResp 206 (part_fs cr) b).
Proof.
  intros L C P D. apply (true_206 _ _ _ _ (shown_ strong_v (B "abcd")) _ x (S x) (Range.CRSat x (S x) 4)); [unfold world_; apply Nat.ltb_lt in L; now rewrite L|apply tells_; vm_compute; reflexivity|reflexivity|exact C|now left|exact P|exact D].
Qed.
Lemma clock_small n : clock_ k2 n < 20. Proof. pose proof (clock_top n). lia. Qed.
(** No moment of it has the beginning of a response in hand. *)
Definition hand_ok (t : list rev1) : bool := let k := at_client t in match c_in k with [] => true | _ => match nth_error (c_sent k) (c_owner k) with Some q => bytes_eqb (req_method q) (B "GET") && (bytes_eqb (c_in k) t0_ || bytes_eqb (c_in k) t1_) | None => true end end.
Lemma none_cut a b i m r : parts1 = a ++ b -> ~ cut1 a i m r.
Proof.
  intros E (q & mi & st & rs & fs & d & -> & Q & P & _ & U & _). assert (F : forallb (fun n => hand_ok (firstn n parts1)) (seq 0 (S (len parts1))) = true) by (vm_compute; reflexivity).
  assert (H : hand_ok a = true). { replace a with (firstn (len a) parts1) by (rewrite E, firstn_app, firstn_all, Nat.sub_diag; apply app_nil_r). apply (proj1 (forallb_forall _ _) F), in_seq. rewrite E, length_app. lia. }
  pose proof (TRFound.part_some _ _ _ _ P) as Ne. unfold hand_ok in H. rewrite Q in H. destruct (c_in (at_client a)) as [|c0 l] eqn:C; [now destruct Ne|]. apply andb_true_iff in H as [H1 H2]. apply bytes_eqb_eq in H1. rewrite H1 in U.
  apply orb_true_iff in H2 as [H2|H2]; apply bytes_eqb_eq in H2; [refine (U t0_ [] r0 CKeep _ _)|refine (U t1_ [] r1 CKeep _ _)]; try (rewrite H2; symmetry; apply app_nil_r); [exact (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) text_0)|exact (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) text_1)].
Qed.
Lemma parts_true : begun_1 world_ 2027.
Proof.
  intros q g a' e (c & a & b & E & j & n & m & i0 & p & k & u & _ & An & _ & _ & _ & _ & -> & _). change (parts1 = a ++ b) in E. destruct e.
  - change (ans1 a n m a') in An. destruct An as (w & x & z & md & J & ->). assert (J' : In (XcRead n w x z true md) two1) by (rewrite <- parts1_conn, E, conn_app; apply in_or_app; now left).
    assert (T : True_all world_ 2027 (clock_ k2 (len u)) q (mkResp (rsp_status w) (rsp_fields w) (rsp_body w))).
    { apply reads_only in J' as [(_ & -> & _)|(_ & -> & _)]; [apply (true_part _ _ (B "bytes 0-1/4") 0)|apply (true_part _ _ (B "bytes 2-3/4") 2)]; try apply clock_small; try (vm_compute; reflexivity); split; (vm_compute; reflexivity) || (cbn; lia). }
    eexists. split; [|exact T]. split; [reflexivity|]. split; [reflexivity|]. exists []. split; [symmetry; apply app_nil_r|reflexivity].
  - destruct (none_cut a b n m a' E An).
Qed.

(** ** The cache *)
Definition tg_1 := match target_of (on_wire q0) with Some t => t | None => HFCacheRangeEx.root_uri end.
Definition bit0 : @bit (unit * nat) := Bit (tt, 0) ex_0 true [CacheMore.mkPiece 0 (B "ab")].
Definition bit1 : @bit (unit * nat) := Bit (tt, 1) ex_1 true [CacheMore.mkPiece 2 (B "cd")].
Definition alone0 : @group (unit * nat) := Group (HFCacheRangeInvalidation.Slot tg_1 (record_of ex_0) false) bit0 [] [] 0.
Local Abbreviation raw := HFCacheRangeEx.raw.
Definition union_ strict : @group (unit * nat) := joined strict (Cache.mkSt (Cache.s_uri (g_st alone0)) (B "GET") (Cache.s_req (g_st alone0)) 206 (HFCacheRangeUnion.overlay raw (Cache.s_resp (g_st alone0)) (HFContext.rfields (x_ans ex_1))) 11 12) bit1 alone0 [].
Definition notes1 : list (@pnote (unit * nat)) := [PNote 12 (SKPartRun.PTook (tt, 1) ex_1 true) [alone0]; PNote 10 (SKPartRun.PTook (tt, 0) ex_0 true) []].
Local Abbreviation cap_ := (HFCacheRange.byte_cache HFCacheRangeEx.clocked).
Section Bits.
Import HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFMedia HFMultipart HFReceive HFRepr HFCacheRange HFCacheRangeEx HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx.
Local Abbreviation rl := SKReuseEx.rl.
Lemma new_0 : New_bit rl cap_ (tt, 0) ex_0 true bit0.
Proof.
  exists client, raw, false, False, (rfields (x_ans ex_0)), (Some (HFCacheRange.Entry 206 (rfields (x_ans ex_0)) [mkPiece 0 (B "ab")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of ex_0) raw false False cap_ (x_ask ex_0) (x_ans ex_0) true (HFCacheRange.Entry 206 (rfields (x_ans ex_0)) [mkPiece 0 (B "ab")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (0, B "ab"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma new_1 : New_bit rl cap_ (tt, 1) ex_1 true bit1.
Proof.
  exists client, raw, false, False, (rfields (x_ans ex_1)), (Some (HFCacheRange.Entry 206 (rfields (x_ans ex_1)) [mkPiece 2 (B "cd")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of ex_1) raw false False cap_ (x_ask ex_1) (x_ans ex_1) true (HFCacheRange.Entry 206 (rfields (x_ans ex_1)) [mkPiece 2 (B "cd")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (2, B "cd"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma join_parts : Joins raw bit1 strong_v alone0 [].
Proof.
  constructor.
  - split; vm_compute; reflexivity.
  - split; [split; [vm_compute; reflexivity|now right]|vm_compute; reflexivity].
  - intros H [<-|[]]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. constructor; [split; [vm_compute; reflexivity|now right]|constructor].
  - intros H [].
  - apply raw_updates.
Qed.
Lemma quiet_ t ex c : HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask ex))) = true -> @Swept_g (unit * nat) no_extensions t ex c c.
Proof.
  intros Sf. unfold Swept_g. destruct (target_of _) as [tg|]; [|reflexivity]. exists []. assert (Q : forall G : @group (unit * nat), ~ chosen no_extensions (req_method (x_ask ex)) (status (x_ans ex)) tg [] (g_id G)) by (intros G (F & _); unfold fires in F; rewrite Sf in F; discriminate F).
  induction c as [|G c IH]; [constructor|]. apply GW_keep; [apply Q|exact IH].
Qed.
Definition whole_ask : request := mkRequest (B "GET") (B "http://a/a") (1, 1) [(B "Host", B "a")] [] [].
Theorem merged1 strict obs : let G := union_ strict in let w := Want whole_ask 11 in let No := (fun (_ : unit * nat) (_ : nat) => False) in
  (forall Ls Lc si ci, Conf Ls Lc si ci cl2 origin2 (conn parts1)) /\ Runs_ rule_ cl2 origin2 unit all1 (fun _ => parts1) /\ Trusted_all rule_ cl2 origin2 unit all1 (fun _ => parts1) /\ Clocks unit (fun _ => clock_ k2) /\
  (forall c : unit, Turned rule_ cl2 origin2 FSH3Entry.base3 http_ Http1 parts1) /\ begun_1 world_ 2027 /\ Strong_res world_ /\ Ranged_world world_ /\ Seen1 (tt, 0) ex_0 true /\ Seen1 (tt, 1) ex_1 true /\
  prun Seen1 rl SKReuseEx.sure no_extensions strict cap_ notes1 12 [G] /\ Strong_checks notes1 /\ PGrant No rl strict notes1 12 [G] w obs G (s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_of G (B "abcd") /\
  (forall q, exists s, world_ 11 q = Some s /\ sh_body s = B "abcd") /\ world_ 20 whole_ask = Some new_ /\ sh_body new_ <> B "abcd".
Proof.
  cbv zeta. split; [intros; rewrite parts1_conn; apply parts_conf|]. split; [intros c; split; [exact parts1_run|exact I]|]. split; [intros c; exact parts_trusted|]. split; [intros c; apply SKCacheLinkEx.clock_ok|].
  split; [intros c _ a b n m z E An; destruct (none_cut a b n m z E An)|]. split; [exact parts_true|]. split; [exact strong_|]. split; [intros t b q _; reflexivity|]. split; [exact seen_0|]. split; [exact seen_1|].
  split; [|split; [|split; [|split; [|split; [|split; [intros q; eexists; split; reflexivity|split; [reflexivity|intros X; vm_compute in X; discriminate X]]]]]]].
  - eapply PR_step with (t0 := 10); [eapply PR_step with (t0 := 0); [constructor|lia|]|lia|].
    + eapply P_took with (c0 := []); [exact seen_0|reflexivity|apply quiet_; vm_compute; reflexivity|]. apply (St_new rl strict cap_ (tt, 0) ex_0 true [] bit0 tg_1); [exact new_0|vm_compute; reflexivity].
    + eapply P_took with (c0 := [alone0]); [exact seen_1|reflexivity|apply quiet_; vm_compute; reflexivity|]. apply (St_join rl strict cap_ (tt, 1) ex_1 true [alone0] bit1 raw strong_v _ alone0 [] []); [exact new_1|exact join_parts|exact (H_over raw ex_1 alone0 [] eq_refl)|apply incl_refl|intros ? []].
  - intros t b y ey ch c [I|[I|[]]]; discriminate I.
  - split; [cbn; lia|]. split.
    + split; [apply SKReuseEx.key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [now left|]. split; [|reflexivity]. exists (tt, 1), ex_1, true, [mkPiece 2 (B "cd")], [], [alone0], [PNote 10 (SKPartRun.PTook (tt, 0) ex_0 true) []]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      intros n N _. change (field_values n [(B "Host", B "a"); (B "Range", B "bytes=2-3")] = field_values n [(B "Host", B "a")]). unfold field_values. cbn [filter map fst snd].
      assert (Z : bytes_eqb (lower (B "Range")) n = false); [|rewrite Z; reflexivity]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. symmetry. exact E.
    + intros G' o g (_ & _ & H). assert (Q : In G' [union_ strict]); [|destruct Q as [<-|[]]; apply Nat.le_refl]. destruct g; [|exact (proj1 H)..]. destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _) & _). discriminate E.
  - constructor; [split; [vm_compute; reflexivity|now right]|]. constructor; [split; [vm_compute; reflexivity|now right]|constructor].
  - split; [exact (joins_two (B "ab") (B "cd"))|]. exists bit0. split; [now left|]. left. apply (T_one _ 0 1); vm_compute; reflexivity.
Qed.
End Bits.
