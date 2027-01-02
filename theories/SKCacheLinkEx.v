(** * SK-Q7-E3-B (file SKCacheLinkEx): a cache over HTTP/2

    - [confirmed_then_written] (T114, T118): every condition of
      [SKCacheLink.history_checked] and [SKCacheLink.history_content] holds,
      a 304 confirms the content at 12, the resource is written at 13, and
      the content is used at 14.  It is what the resource was when it was
      validated, and not what it is when it is used;
    - [true_but_crossed] (T116): the origin says the truth of each response
      for the request that it made it for, strong tags are not shared, the
      cache keeps its rules, and the content is old at the time of the
      validation.  The 304 was made for one stream and came on another: only
      [Trusted_of] fails.  So truth when made does not make up for
      attribution when delivered;
    - [crossing_untrue]: the crossing of SK-Q7-E3-A ([SKReuseEx.crossed_304])
      has no origin that is true: its 304 is for a request with no condition.

    Times are not on the wire; the clock is chosen here.  These are
    executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFOrigin HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx.
From FvHttp Require Import TRGate TRTalk TRLink FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext HFMethod Conditional Cache CacheMore HFH2Frames HFH2Fields HFH2Message FSH3Push SKH2Reach HFCacheRange HFCacheRangeHeaders HFCacheRangeEx HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheReview.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import Conditional Cache CacheMore HFContext HFCacheValidate HFCacheValidateUpdate HFCacheRangeInvalidation HFCacheRangeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx.
Local Abbreviation len := List.length.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation base := HFH2Fields.base.

(** ** On a connection of HTTP/2 *)
Local Abbreviation Log := SKCacheLink.Log.
Local Abbreviation Times := SKCacheLink.Times.
Lemma log2_of t clk i ex : Saw2 (lift t) i ex -> Booked2 (lift t) i -> (exists p, Octs2 (lift t) i p) -> Times _ reads2 (lift t) clk (code2 (lane i)) ex -> Log _ reads2 (lift t) clk (code2 (lane i)) ex.
Proof.
  intros (m & fs & d & st & gs & A & R & Q & An) B (p & O) T. split; [exists i, m, fs, d; auto|]. split; [|split; [|split; [|exact T]]].
  - exists i, st, gs. split; [reflexivity|]. split; [|exact An]. rewrite Q. exact R.
  - exists tt, p, i. auto.
  - intros [] p' (i' & E & O'). apply code2_inj, lane_inj in E as <-. exists (lane i). split; [exact (B _ O')|reflexivity].
Qed.
Lemma beg_late t k i a b : begunb i (hconn (firstn k t)) = false -> t = a ++ b -> TRMade2.Begun2 i (hconn a) -> k <= len a.
Proof.
  intros N E G. destruct (le_lt_dec k (len a)) as [L|L]; [exact L|]. exfalso. rewrite E, firstn_app, (firstn_all2 a), hconn_app in N by lia. apply (begun_stays _ _ (hconn (firstn (k - len a) b))) in G. apply begunb_is in G. congruence.
Qed.
Lemma use_soon t k n a e b p : forallb (fun e => match e with HTake _ x => negb (code2 x =? n) | _ => true end) (skipn k t) = true -> t = a ++ e :: b -> (exists x, e = HTake p x /\ n = code2 x) -> len a < k.
Proof.
  intros F E (x & -> & ->). destruct (le_lt_dec k (len a)) as [L|L]; [exfalso|exact L]. rewrite E, skipn_app in F. replace (k - len a) with 0 in F by lia. rewrite forallb_app in F. apply andb_true_iff in F as [_ F]. cbn in F. rewrite Nat.eqb_refl in F. discriminate F.
Qed.
(** 6 until the event number [k], then 11. *)
Definition clock_ (k n : nat) : nat := if n <? k then 6 else 11.
Lemma clock_ok k : Clock (clock_ k). Proof. intros a b L. unfold clock_. destruct (a <? k) eqn:A, (b <? k) eqn:B'; try lia. apply Nat.ltb_ge in A. apply Nat.ltb_lt in B'. lia. Qed.
Lemma clock_lo k n : n < k -> clock_ k n = 6. Proof. intros L. apply Nat.ltb_lt in L. unfold clock_. now rewrite L. Qed.
Lemma clock_hi k n : k <= n -> clock_ k n = 11. Proof. intros L. apply Nat.ltb_ge in L. unfold clock_. now rewrite L. Qed.
Lemma times_first t k : forallb (fun e => match e with HTake _ x => negb (code2 x =? code2 (lane 1)) | _ => true end) (skipn k t) = true -> Times _ reads2 t (clock_ k) (code2 (lane 1)) ex_a.
Proof.
  intros F. split; [intros a b _ _; cbn; unfold clock_; destruct (_ <? _); lia|]. intros a e b [] p E U _. pose proof (use_soon _ _ _ _ _ _ _ F E U) as L. etransitivity; [apply Nat.eq_le_incl, clock_lo; exact L|cbn; lia].
Qed.
Lemma times_next t k : begunb 3 (hconn (firstn k t)) = false -> Times _ reads2 t (clock_ k) (code2 (lane 3)) ex_if.
Proof.
  intros F. split; [|intros a e b [] p _ _ _; cbn; unfold clock_; destruct (_ <? _); lia]. intros a b E (j & Q & G). apply (code2_inj (lane 3) (TReq j)) in Q. injection Q as <-. pose proof (beg_late _ _ _ _ _ F E G) as L. etransitivity; [|apply Nat.eq_le_incl; symmetry; apply clock_hi; exact L]. cbn. lia.
Qed.

(** The first response is taken before the second request is said. *)
Import SKH2Reach HFH2Control.
Definition weave (c : list iev) (a r b src : nat) : list rev2 := label lane3 [] (firstn a c) ++ RMake (Some 1) :: label lane3 (firstn a c) (firstn (r - a) (skipn a c)) ++ use 24 50 1 ++
  label lane3 (firstn r c) (firstn (b - r) (skipn r c)) ++ RMake (Some src) :: label lane3 (firstn b c) (skipn b c) ++ use 50 61 3.
Definition cut_a : nat := len (run_ asks_a).
Definition cut_r : nat := len (run_ (asks_a ++ pass_ Server 0 (HFXH2Ex.head_ 1 4 (HFXH2Ex.ok_ ++ map o [98; 3] ++ tag_)) ++ pass_ Server 0 (HFXH2Ex.data_ 1 1 (B "hi")))).
Definition good_ : list rev2 := weave held_c cut_a cut_r (len (run_ asks_b)) 3.
(** A request for another resource, with the same entity tag, on stream 5;
    the 304 was made for it, and is said on stream 3. *)
Definition asks_c : list HFXH2Ex.act := asks_b ++ pass_ Client 0 (HFXH2Ex.head_ 5 5 (HFXH2Ex.get_ ++ HFXH2Ex.auth (B "b") ++ [o 191])).
Definition three_c : list iev := run_ (asks_c ++ pass_ Server 0 (HFXH2Ex.head_ 3 5 (map o [139; 190])) ++ pass_ Server 0 (bye_ 5) ++ pass_ Client 0 (bye_ 0)).
Definition swap_ : list rev2 := weave three_c cut_a cut_r (len (run_ asks_c)) 5.
Definition again_b : list field := get_by (B "b") ++ [(B "if-none-match", tag_)].

Lemma owner_octet t p k i : owner p 0 t = Some (k, i) -> Octet2 (lift t) p k.
Proof. intros O. apply lift_octet. exists i. exact (owner_ok p k i t [] O). Qed.

(** What was made on such a connection, and when. *)
Fixpoint spots (n : nat) (h : list hev) : list (option FSH3Push.tx * nat) := match h with [] => [] | HMake src :: r => (src, n) :: spots (S n) r | _ :: r => spots (S n) r end.
Lemma spots_at src b : forall a n, nth_error (spots n (a ++ HMake src :: b)) (len (hmakes a)) = Some (src, n + len a).
Proof. induction a as [|e a IH]; intros n; [cbn; now rewrite Nat.add_0_r|]. replace (n + len (e :: a)) with (S n + len a) by (cbn; lia). destruct e; exact (IH (S n)). Qed.
Section Known.
Variables (t : list rev2) (js : list nat) (src n1 n3 : nat) (q3 : list field) (clk : nat -> nat).
Hypothesis H1 : heard_on Client 1 (conn t) = [HFH2Frames.Head false (tagged (B "200")); HFH2Frames.Chunk true (B "hi")].
Hypothesis H3 : heard_on Client 3 (conn t) = [HFH2Frames.Head true (tagged (B "304"))].
Hypothesis Ho : only_on [1; 3] (iread Client (conn t)) = true.
Hypothesis O1 : octets t 1 = seq 24 26.
Hypothesis O3 : octets t 3 = seq 50 11.
Hypothesis W1 : owner 24 0 t = Some (0, 1).
Hypothesis W3 : owner 50 0 t = Some (1, 3).
Hypothesis Sp : spots 0 (lift t) = [(Some (TReq 1), n1); (Some (TReq src), n3)].
Hypothesis Rq : said_on Client 1 (conn t) = [HFH2Frames.Head true (get_by (B "a"))].
Hypothesis Rs : said_on Client src (conn t) = [HFH2Frames.Head true q3].
Hypothesis Cl : lane src = TReq src /\ lane 1 = TReq 1.
Hypothesis V3 : HFH2Fields.valid base (HFH2Fields.Request (B "GET")) q3.
Lemma asked_is j x m fs d X : lane j = TReq x -> said_on Client x (conn t) = [HFH2Frames.Head true X] -> HFH2Fields.valid base (HFH2Fields.Request (B "GET")) X -> Asked_on (hconn (lift t)) j m fs d -> ask_of m fs d = ask_of (B "GET") X [].
Proof.
  intros L S V A. unfold Asked_on in A. unfold lane in L. destruct (HFH2State.owner j); [|discriminate L]. injection L as ->. rewrite lift_conn, S in A. destruct A as ((Vm & fin & rest & E & _) & ->). injection E as _ <- _.
  pose proof (proj1 (HFH2Fields.required _ _ _ Vm)) as E1. rewrite (proj1 (HFH2Fields.required _ _ _ V)) in E1. injection E1 as <-. reflexivity.
Qed.
Theorem gen2_known q time a : Gen _ reads2 (lift t) clk q time a -> (q = ask_a /\ time = clk n1 /\ a = mkResp 200 the_tag (B "hi")) \/ (q = ask_of (B "GET") q3 [] /\ time = clk n3 /\ a = mkResp 304 the_tag []).
Proof.
  intros (j & n & m & [] & p & k & t0 & (jj & mm & fs & d & -> & A & ->) & (i & st & gs & -> & R & ->) & (i' & E & O) & F & Oc & (x & Ex & M) & -> & _). apply code2_inj, lane_inj in E as <-. apply code2_inj in Ex as <-.
  apply octets_are in O. assert (F' : forall p', In p' (octets t i) -> p <= p') by (intros p' I; apply F; exists i; split; [reflexivity|now apply octets_are]). apply (proj1 (lift_octet _ _ _)) in Oc.
  destruct M as (b & Et & K). pose proof (spots_at (Some (lane jj)) b t0 0) as Q. rewrite <- Et, Sp, K in Q.
  assert (D : i = 1 \/ i = 3). { destruct (Nat.eq_dec i 1) as [|N1]; [now left|]. destruct (Nat.eq_dec i 3) as [|N3]; [now right|]. exfalso. rewrite lift_conn in R. unfold heard_on in R. rewrite (else_quiet [1; 3] _ i Ho) in R by (intros [<-|[<-|[]]]; auto). destruct R as (_ & _ & _ & pre & fin & rest & X & _). destruct pre; discriminate X. }
  rewrite lift_conn in R |- *. destruct D as [-> | ->].
  - left. rewrite O1 in O, F'. apply in_seq in O. specialize (F' 24 ltac:(apply in_seq; lia)). assert (p = 24) as -> by lia. pose proof (TRMade2.octet_one _ _ _ _ Oc (ex_intro _ 1 (owner_ok 24 0 1 t [] W1))) as ->. cbn in Q. injection Q as Lj Ln.
    split; [exact (asked_is _ _ _ _ _ _ (eq_sym Lj) Rq (get_valid _ (or_introl eq_refl)) A)|]. split; [exact (f_equal clk (eq_sym Ln))|]. rewrite H1 in R |- *. destruct R as (V & _ & _ & pre & fin & rest & X & _). destruct pre as [|z [|z' pre]]; [|discriminate X|destruct pre; discriminate X]. injection X as _ <- _.
    rewrite (HFH2Fields.status_unique _ _ _ _ V (proj1 (tagged_ok []))). reflexivity.
  - right. rewrite O3 in O, F'. apply in_seq in O. specialize (F' 50 ltac:(apply in_seq; lia)). assert (p = 50) as -> by lia. pose proof (TRMade2.octet_one _ _ _ _ Oc (ex_intro _ 3 (owner_ok 50 1 3 t [] W3))) as ->. cbn in Q. injection Q as Lj Ln.
    split; [exact (asked_is _ _ _ _ _ _ (eq_sym Lj) Rs V3 A)|]. split; [exact (f_equal clk (eq_sym Ln))|]. rewrite H3 in R |- *. destruct R as (V & _ & _ & pre & fin & rest & X & _). destruct pre as [|z pre]; [|destruct pre; discriminate X]. injection X as _ <- _.
    rewrite (HFH2Fields.status_unique _ _ _ _ V (proj1 not_modified)). reflexivity.
Qed.
End Known.
Local Abbreviation all2 := (fun _ : unit => Http2).
Definition at_ (i : nat) : unit * nat := (tt, code2 (lane i)).
Section Cache2.
Variables (ru : QARead.rule) (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg) (pl : FSH3Msg.policy).
Definition seen2 (t : list rev2) (k : nat) := Seen_ ru cc sc pl unit all2 (fun _ => []) (fun _ => lift t) (fun _ => clock_ k).
Definition made2 (t : list rev2) (k : nat) := Made_ ru cc sc pl unit all2 (fun _ => []) (fun _ => lift t) (fun _ => clock_ k).
Lemma made2_known t k q g a : made2 t k q g a -> Gen _ reads2 (lift t) (clock_ k) q g a. Proof. intros (c & G). exact G. Qed.

(** The uses of each come when it is there. *)
Definition k_ : nat := cut_r + 27.
Lemma seen_first t : Saw2 (lift t) 1 ex_a -> forallb (fun p => takenb t p 1) (octets t 1) = true -> octets t 1 = seq 24 26 -> forallb (fun e => match e with HTake _ x => negb (code2 x =? code2 (lane 1)) | _ => true end) (skipn k_ (lift t)) = true -> seen2 t k_ (at_ 1) ex_a.
Proof. intros S B O T. apply log2_of; [exact S|exact (booked_ok _ _ B)|exists 24; apply octets_are; rewrite O; now left|exact (times_first _ _ T)]. Qed.
Lemma seen_next t : Saw2 (lift t) 3 ex_if -> forallb (fun p => takenb t p 3) (octets t 3) = true -> octets t 3 = seq 50 11 -> begunb 3 (hconn (firstn k_ (lift t))) = false -> seen2 t k_ (at_ 3) ex_if.
Proof. intros S B O T. apply log2_of; [exact S|exact (booked_ok _ _ B)|exists 50; apply octets_are; rewrite O; now left|exact (times_next _ _ T)]. Qed.
Lemma the_pair : Plain_pair ex_a ex_if tg_a.
Proof.
  constructor; try (vm_compute; reflexivity).
  - repeat (split; [reflexivity|]). intros n N. change (field_values n [(B "if-none-match", SKH2Reach.tag_)] = field_values n []). unfold field_values. cbn [filter map]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. vm_compute in E |- *. subst n. tauto.
  - repeat split; vm_compute; reflexivity.
  - cbv zeta. repeat split; vm_compute; reflexivity.
Qed.

(** The whole of it: the connection, the cache with its history, and an
    origin that says the truth.  The content is used at 14.  It is what the
    resource had at 11, when the 304 was made; the resource was written at
    13, and has other content by then.  Nothing was done wrong. *)
Local Abbreviation notes_ := (two_notes (at_ 1) (at_ 3) ex_a ex_if tg_a).
Local Abbreviation item_ := (first_item (at_ 1) ex_a tg_a).
Theorem confirmed_then_written v r strict : let Saw := seen2 good_ k_ in
  HConf v r lims tops (lift good_) /\ Runs_ ru cc sc unit all2 (fun _ => lift good_) /\ Trusted_all ru cc sc unit all2 (fun _ => lift good_) /\ Clocks unit (fun _ => clock_ k_) /\
  True_made (written 13) 2027 (made2 good_ k_) /\ Plain_world (written 13) /\ Strong_world (written 13) /\
  run Saw (fun _ _ => False) rl sure no_extensions strict notes_ 12 [next_item strict (at_ 1) (at_ 3) ex_a ex_if tg_a] /\
  Leave (fun _ _ => False) rl strict notes_ 14 [next_item strict (at_ 1) (at_ 3) ex_a ex_if tg_a] ask_a item_ (s_resp (new_st ex_a ex_if)) (Checked_ 12 (at_ 3)) /\ Full_get item_ /\
  it_body item_ = B "hi" /\ written 13 11 ask_a = Some old_ /\ sh_body old_ = B "hi" /\ written 13 14 ask_a = Some new_ /\ sh_body new_ <> B "hi".
Proof.
  cbv zeta. assert (E : conn good_ = held_c) by (vm_compute; reflexivity). pose proof (held_any good_ v r ltac:(vm_compute; reflexivity) E) as C. pose proof C as ((s & R) & _). pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (F : By_filing good_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source good_) by (apply ownb_ok; vm_compute; reflexivity).
  assert (S : Serves2 (lift good_)) by (apply serves_back; split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)]).
  assert (S1 : seen2 good_ k_ (at_ 1) ex_a) by (apply seen_first; [apply saw_a; exact (eq_trans (lift_conn _) E)|vm_compute; reflexivity..]).
  assert (S3 : seen2 good_ k_ (at_ 3) ex_if) by (apply seen_next; [apply saw_if; exact (eq_trans (lift_conn _) E)|vm_compute; reflexivity..]).
  destruct (asked_again (seen2 good_ k_) (fun _ _ => False) strict (at_ 1) (at_ 3) ex_a ex_if tg_a 14 the_pair S1 S3 ltac:(cbn; lia)) as (Ru & Lv & Fu).
  split; [exact Ch|]. split; [intros c; split; [exact (proj1 Ch)|exact Logic.I]|]. split; [intros c; exact (trusted23 _ _ _ _ _ Ch (lift_lane _ F) S ru cc sc (lift good_) [] (eq_sym (app_nil_r _)))|]. split; [intros c; apply clock_ok|].
  split; [|split; [apply written_plain|split; [apply written_strong|split; [exact Ru|split; [exact Lv|split; [exact Fu|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|intros X; vm_compute in X; discriminate X]]]]]]]]]].
  intros q g a G. apply made2_known in G.
  apply (gen2_known good_ 3 (cut_a) (len (run_ asks_b) + 27) again) in G; [|rewrite ?E; vm_compute; reflexivity..|split; reflexivity|exact again_valid].
  destruct G as [(-> & -> & ->)|(-> & -> & ->)].
  - replace (clock_ k_ cut_a) with 6 by (vm_compute; reflexivity). split; [|discriminate]. intros _ _. exists old_. split; [reflexivity|]. split; [now apply tells_old|reflexivity].
  - replace (clock_ k_ (len (run_ asks_b) + 27)) with 11 by (vm_compute; reflexivity). split; [discriminate|]. intros _. exists old_. split; [reflexivity|]. split; [now apply tells_old|exact ask_if_right].
Qed.

(** ** The origin says the truth, and the 304 is for another request *)
(** It has two resources, with the same entity tag; the one is written at 11,
    the other never. *)
Definition two_sites : world := fun t q => if bytes_eqb (req_target q) (B "http://b/") then Some old_ else written 11 t q.
Lemma sites_plain : Plain_world two_sites.
Proof. intros t q q' (_ & E & _). unfold two_sites. now rewrite E. Qed.
Lemma sites_strong : Strong_world two_sites.
Proof. intros t t' q q' r r' e E. unfold two_sites. rewrite <- E. destruct (bytes_eqb _ _); [intros [= <-] [= <-]; reflexivity|]. exact (written_strong 11 t t' q q' r r' e E). Qed.
Lemma again_b_valid : HFH2Fields.valid base (HFH2Fields.Request (B "GET")) again_b.
Proof.
  HFH2Examples.valid_section (get_by (B "b")) [(B "if-none-match", tag_)].
  split; [reflexivity|]. left. split; [discriminate|]. split; [apply matchb_spec; reflexivity|]. exists (B "http"), (B "/"). split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  left. split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|]. constructor; [apply matchb_spec; reflexivity|constructor].
Qed.
Lemma three_pconf v r : PConf v r lims tops three_c.
Proof.
  assert (C : FSH2Conf.Conf v r lims tops three_c) by (apply FSH2Conf.conf_there; [vm_compute; reflexivity|intros who; destruct who; match goal with |- context [fits (?v _) (?r _) _ _] => destruct (v _), (r _) end; vm_compute; reflexivity]).
  apply pconf_old; [|exact C]. assert (Q : forallb (fun e => negb (promise_ev e) && negb (opens_promise e)) three_c = true) by (vm_compute; reflexivity).
  intros e I. apply (proj1 (forallb_forall _ _) Q) in I. apply andb_true_iff in I as [A B']. apply negb_true_iff in A, B'. exact (conj A B').
Qed.
Lemma saw_three_a h : hconn h = three_c -> Saw2 h 1 ex_a.
Proof.
  intros E. exists (B "GET"), (get_by (B "a")), [], 200, (tagged (B "200")). rewrite E. split; [|split; [|split; [reflexivity|vm_compute; reflexivity]]].
  - change (HFH2Message.request base (B "GET") (get_by (B "a")) (said_on Client 1 three_c) /\ [] = HFH2Message.body (said_on Client 1 three_c)). replace (said_on Client 1 three_c) with [HFH2Frames.Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [apply get_request; auto|reflexivity].
  - replace (heard_on Client 1 three_c) with [HFH2Frames.Head false (tagged (B "200")); HFH2Frames.Chunk true (B "hi")] by (vm_compute; reflexivity). apply tagged_ok.
Qed.
Lemma saw_three_if h : hconn h = three_c -> Saw2 h 3 ex_if.
Proof.
  intros E. exists (B "GET"), again, [], 304, (tagged (B "304")). rewrite E. split; [|split; [|split; [reflexivity|vm_compute; reflexivity]]].
  - change (HFH2Message.request base (B "GET") again (said_on Client 3 three_c) /\ [] = HFH2Message.body (said_on Client 3 three_c)). replace (said_on Client 3 three_c) with [HFH2Frames.Head true again] by (vm_compute; reflexivity). split; [|reflexivity].
    split; [exact again_valid|]. exists true, []. split; [reflexivity|]. split; [reflexivity|]. intros n [N _]. exfalso. apply N. reflexivity.
  - replace (heard_on Client 3 three_c) with [HFH2Frames.Head true (tagged (B "304"))] by (vm_compute; reflexivity). exact not_modified.
Qed.
Lemma wrong_source_out t s : Solid ru -> HRun (lift t) s -> takenb t 50 3 = true -> owner 50 0 t = Some (1, 3) -> nth_error (hmakes (lift t)) 1 <> Some (Some (TReq 3)) -> ~ Trusted_of ru cc sc Http2 (lift t).
Proof.
  intros So R T O N Tr. pose proof (use_at t 50 3 _ eq_refl T) as T3.
  pose proof (use_says ru cc sc So Http2 (lift t) tt 50 (code2 (lane 3)) (ex_intro _ s R) Logic.I (proj1 (proj1 Tr)) (ex_intro _ (lane 3) (conj T3 eq_refl))) as (l & (x & k & t0 & Oc & M & _ & Sp) & A).
  destruct (asked2_code _ _ _ A) as (y & Q & Sp'). apply code2_inj in Q as <-. rewrite <- (spot2_inj _ _ _ _ Sp' Sp) in M. apply made2_nth in M. apply (proj1 (lift_octet _ _ _)) in Oc.
  rewrite (TRMade2.octet_one _ _ _ _ Oc (ex_intro _ 3 (owner_ok 50 1 3 t [] O))) in M. exact (N M).
Qed.
(** Every rule of the cache is kept; what the origin made was true when it
    made it, of the request it made it for; its tags are strong.  The 304
    was made for the request on stream 5 and came on stream 3.  The content
    that is used is none that the resource had at any time since the
    conditional request was sent.  Only the verdict of SD 2.3 tells. *)
Theorem true_but_crossed v r strict : let Saw := seen2 swap_ k_ in
  HConf v r lims tops (lift swap_) /\ Runs_ ru cc sc unit all2 (fun _ => lift swap_) /\ Clocks unit (fun _ => clock_ k_) /\
  True_made two_sites 2027 (made2 swap_ k_) /\ Plain_world two_sites /\ Strong_world two_sites /\
  run Saw (fun _ _ => False) rl sure no_extensions strict notes_ 12 [next_item strict (at_ 1) (at_ 3) ex_a ex_if tg_a] /\
  Leave (fun _ _ => False) rl strict notes_ 14 [next_item strict (at_ 1) (at_ 3) ex_a ex_if tg_a] ask_a item_ (s_resp (new_st ex_a ex_if)) (Checked_ 12 (at_ 3)) /\ Full_get item_ /\
  (forall g, x_sent ex_if <= g -> two_sites g ask_a = Some new_) /\ it_body item_ <> sh_body new_ /\ (Solid ru -> ~ Trusted_of ru cc sc Http2 (lift swap_)).
Proof.
  cbv zeta. assert (E : conn swap_ = three_c) by (vm_compute; reflexivity). pose proof (goes_pconf swap_ _ v r ltac:(vm_compute; reflexivity) E (three_pconf v r)) as C. pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (S1 : seen2 swap_ k_ (at_ 1) ex_a) by (apply seen_first; [apply saw_three_a; exact (eq_trans (lift_conn _) E)|vm_compute; reflexivity..]).
  assert (S3 : seen2 swap_ k_ (at_ 3) ex_if) by (apply seen_next; [apply saw_three_if; exact (eq_trans (lift_conn _) E)|vm_compute; reflexivity..]).
  destruct (asked_again (seen2 swap_ k_) (fun _ _ => False) strict (at_ 1) (at_ 3) ex_a ex_if tg_a 14 the_pair S1 S3 ltac:(cbn; lia)) as (Ru & Lv & Fu).
  split; [exact Ch|]. split; [intros c; split; [exact (proj1 Ch)|exact Logic.I]|]. split; [intros c; apply clock_ok|].
  split; [|split; [apply sites_plain|split; [apply sites_strong|split; [exact Ru|split; [exact Lv|split; [exact Fu|split; [|split; [intros X; vm_compute in X; discriminate X|]]]]]]]].
  - intros q g a G. apply made2_known in G.
    apply (gen2_known swap_ 5 (cut_a) (len (run_ asks_c) + 27) again_b) in G; [|rewrite ?E; vm_compute; reflexivity..|split; reflexivity|exact again_b_valid].
    destruct G as [(-> & -> & ->)|(-> & -> & ->)].
    + replace (clock_ k_ cut_a) with 6 by (vm_compute; reflexivity). split; [|discriminate]. intros _ _. exists old_. split; [reflexivity|]. split; [now apply tells_old|reflexivity].
    + replace (clock_ k_ (len (run_ asks_c) + 27)) with 11 by (vm_compute; reflexivity). split; [discriminate|]. intros _. exists old_. split; [reflexivity|]. split; [now apply tells_old|vm_compute; reflexivity].
  - intros g L. cbn in L. unfold two_sites. replace (bytes_eqb (req_target ask_a) (B "http://b/")) with false by (vm_compute; reflexivity). unfold written. apply Nat.ltb_ge in L. now rewrite L.
  - intros So. destruct Ch as ((s & R) & _). apply (wrong_source_out swap_ s So R); [vm_compute; reflexivity|vm_compute; reflexivity|]. intros X. vm_compute in X. discriminate X.
Qed.

(** ** The crossing of [SKReuseEx] has no such origin *)
(** There the 304 was made for a request without conditions.  RFC 9110
    §15.4.5 has none for it, whatever the resource is, and whenever. *)
Lemma no_condition rp y : eval_pre (req_method ask_a) rp (parse_conds y (req_fields ask_a)) <> PNotModified.
Proof. replace (req_fields ask_a) with (@nil field) by (vm_compute; reflexivity). unfold eval_pre, parse_conds. cbn. intros X. discriminate X. Qed.
Theorem crossing_untrue W year k : ~ True_made W year (made2 cross_ k).
Proof.
  intros T. set (t0 := firstn (nth 1 (map snd (spots 0 (lift cross_))) 0) (lift cross_)).
  assert (E : conn cross_ = held_c) by (vm_compute; reflexivity). assert (O3 : octets cross_ 3 = seq 50 11) by (vm_compute; reflexivity).
  assert (Mk : Made2 (lift cross_) 1 (Some (lane 1)) t0) by (exists (skipn (S (nth 1 (map snd (spots 0 (lift cross_))) 0)) (lift cross_)); split; vm_compute; reflexivity).
  assert (Oc : forall p, In p (octets cross_ 3) -> Octet2 (lift cross_) p 1).
  { assert (Q : forallb (fun p => match owner p 0 cross_ with Some (k, i) => (k =? 1) && (i =? 3) | None => false end) (octets cross_ 3) = true) by (vm_compute; reflexivity). intros p I. apply (proj1 (forallb_forall _ _) Q) in I.
    destruct (owner p 0 cross_) as [[k' i]|] eqn:Ow; [|discriminate I]. apply andb_true_iff in I as [A B']. apply Nat.eqb_eq in A as ->. exact (owner_octet _ _ _ _ Ow). }
  clearbody t0. assert (G : made2 cross_ k ask_a (clock_ k (len t0)) (mkResp 304 the_tag [])).
  { exists tt. exists (code2 (lane 1)), (code2 (lane 3)), (B "GET"), tt, 50, 1, t0. pose proof (saw_a (lift cross_) (eq_trans (lift_conn _) E)) as (m & fs & d & _ & _ & A & _ & Q & _). pose proof (saw_if (lift cross_) (eq_trans (lift_conn _) E)) as (m3 & fs3 & d3 & st & gs & _ & R & Q3 & An).
    split; [exists 1, m, fs, d; split; [reflexivity|split; [exact A|exact Q]]|]. split; [exists 3, st, gs; split; [reflexivity|]; split; [|exact An]; replace (B "GET") with m3 by (injection Q3 as <-; reflexivity); exact R|].
    split; [exists 3; split; [reflexivity|]; apply octets_are; rewrite O3; now left|]. split; [intros p' (i & Ei & O'); apply code2_inj, lane_inj in Ei as <-; apply octets_are in O'; rewrite O3 in O'; apply in_seq in O'; lia|].
    split; [apply Oc; rewrite O3; now left|]. split; [exists (lane 1); split; [reflexivity|exact Mk]|]. split; [reflexivity|]. intros p' (i & Ei & O'). apply code2_inj, lane_inj in Ei as <-. exists 1, t0. split; [apply Oc, octets_are; exact O'|exists (lane 1); split; [reflexivity|exact Mk]]. }
  destruct (proj2 (T _ _ _ G) eq_refl) as (rp & _ & _ & X). exact (no_condition _ _ X).
Qed.
End Cache2.
