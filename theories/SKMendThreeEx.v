(** * SK-Q7-E3-C3 (file SKMendThreeEx): a response over HTTP/3 whose stream
      was reset, and a cache that goes on with it (T149)

    One connection.  On stream 0 the client asks for http://a/, and has the
    200 and "ab" of four octets.  It asks for the rest on stream 4; when the
    field section of the 206 is there, and its content not yet, the server
    resets stream 0 ([three_]).  Then the content of the 206 comes, and the
    end of stream 4.

    - [three_mended]: every condition of [SKHistLink.all_at_once] holds; what
      broke off cannot be put down as a whole, at no moment; and the cache
      answers a GET for http://a/ with what the resource is.

    When the client learns of the reset is not told: HF has the act of the
    writer ([XReset]) and no event for the reader.  Times are not on the
    wire; the clock is chosen here.  An execution of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex TRTalk FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Done FSH3Msg FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushCheck FSH3Push23Ex FS23Nine FS23Trust.
From FvHttp Require HFH3Fields HFH3Frames HFH3Message HFH3Examples HFWebTarget HFContext SKH3Push23 SKH3Push23Ex SKReuseSD.
From FvHttp Require Import SKReuse SKCacheRun SKCacheLink SKCacheGrant SKCacheRunEx SKCacheThreeEx SKPart SKPartRun SKPartLink SKPartThreeEx SKCut SKCutLink SKTurn SKMendEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation mkResp := HFContext.mkResp.

(** ** The connection *)
Definition get_root : list field := ask_ get_ (B "/").
Definition g_rest : list field := get_root ++ want_rest.
Definition s_begin : list field := ok_ ++ v_begin.
Definition s_rest : list field := (B ":status", B "206") :: v_rest.
Definition b_get : bytes := [x00; x00; xd1; xd6; xc1; x50; x01; x61].
Definition b_rest : bytes := b_get ++ [x5f; x28; x09] ++ B "bytes=2-3".
Definition b_etag : bytes := [x57; x03; x22; x76; x22].
Definition b_200 : bytes := [x00; x00; xd9; x54; x01; x34] ++ b_etag.
Definition b_206 : bytes := [x00; x00; xff; x02] ++ b_etag ++ [x27; x06] ++ B "content-range" ++ [x0b] ++ B "bytes 2-3/4".
Definition ab_t : bytes := [x00; x02] ++ B "ab".
Definition cd_t : bytes := [x00; x02] ++ B "cd".
Definition three_ : list qev := wire_ greet ++ asks_ 0 b_get get_root ++ mk (TReq 0) ++ [QPut 0 (says_ AtServer 0 b_200 s_begin); QPut 0 (CX (XSay AtServer 0 ab_t (UFrame (FData (B "ab"))) None))] ++
  wire_ (reads_ AtClient 0 b_200 s_begin ++ [come 0 4; CX (XRead AtClient 0 ab_t (UFrame (FData (B "ab"))))]) ++ takes_ 0 0 17 (TReq 0) ++
  asks_ 4 b_rest g_rest ++ mk (TReq 4) ++ [QPut 1 (says_ AtServer 4 b_206 s_rest)] ++ wire_ (reads_ AtClient 4 b_206 s_rest) ++
  [QConn (CX (XReset AtServer 0)); QPut 1 (CX (XSay AtServer 4 cd_t (UFrame (FData (B "cd"))) None)); QConn (fin_ 4)] ++
  wire_ [come 4 4; CX (XRead AtClient 4 cd_t (UFrame (FData (B "cd")))); CEnd AtClient 4] ++ takes_ 4 0 42 (TReq 4).
Theorem three_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain three_.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
(** The second request begins with event number 41. *)
Definition clk_3 (n : nat) : nat := if n <? 42 then 6 else 16.
Lemma clk_3_ok a b : a <= b -> clk_3 a <= clk_3 b.
Proof. intros L. unfold clk_3. destruct (a <? 42) eqn:A, (b <? 42) eqn:B'; try lia. apply Nat.ltb_ge in A. apply Nat.ltb_lt in B'. lia. Qed.
Lemma clk_3_in n : 6 <= clk_3 n <= 16. Proof. unfold clk_3. destruct (n <? 42); lia. Qed.

(** ** The messages *)
Ltac line_ := split; [reflexivity|]; split; [reflexivity|]; split; [apply matchb_spec; reflexivity|]; split; [apply matchb_spec; reflexivity|]; split; [unfold HFH3Fields.fixed_hop; cbn [In fst]; intuition discriminate|]; split; [intros []|discriminate].
Lemma right_ask l : l = [] \/ l = want_rest -> accepted base3 HFH3Frames.Request [HFH3Frames.Headers (get_root ++ l)].
Proof.
  intros D. exists [], (get_root ++ l), []. left. split; [reflexivity|]. split; [reflexivity|]. exists get_. split; [split|].
  - exists get_root, l. split; [reflexivity|]. split; [unfold get_root, ask_; repeat (apply Forall_cons; [split; [reflexivity|]; split; [reflexivity|]; split; [discriminate|]; left; cbn; auto 6|]); constructor|].
    destruct D as [->| ->]; [constructor|]. constructor; [line_|constructor].
  - split; [destruct D as [->| ->]; reflexivity|]. right. exists (B "http"), (B "/"), (Some (B "a")), None. split; [destruct D as [->| ->]; reflexivity|]. split; [destruct D as [->| ->]; reflexivity|]. split; [destruct D as [->| ->]; reflexivity|]. split; [destruct D as [->| ->]; reflexivity|].
    split; [discriminate|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. left.
    split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [exact I|]. unfold HFWebTarget.h3_required. cbn. intuition discriminate.
  - split; [exact I|]. split; [intros X; discriminate X|]. destruct D as [->| ->]; left; reflexivity.
Qed.
Lemma status_206 : HFH3Fields.response_control s_rest 206.
Proof. exists (B "206"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|]. lia. Qed.
Lemma right_206 b : accepted base3 (HFH3Frames.Reply get_) [HFH3Frames.Headers s_rest; HFH3Frames.Data b].
Proof.
  exists [], s_rest, [b]. left. split; [reflexivity|]. split; [constructor|]. exists 206. split; [split; [|exact status_206]|].
  - exists [(B ":status", B "206")], v_rest. split; [reflexivity|]. split; [constructor; [|constructor]; split; [reflexivity|]; split; [reflexivity|]; split; [discriminate|]; left; reflexivity|].
    constructor; [line_|]. constructor; [line_|constructor].
  - split; [lia|]. split; [exact I|]. split; [intros [X|X]; discriminate X|]. right. split; [intros [E _]; discriminate E|]. right. split; [|left; reflexivity]. unfold HFH3Message.no_content. intros [X|X]; [discriminate X|lia].
Qed.

(** ** What is there at each moment *)
Definition u_200 : bytes * unit3 := (frame_of b_200, UFrame (FHeaders b_200)).
Definition u_ab : bytes * unit3 := (ab_t, UFrame (FData (B "ab"))).
Definition u_206 : bytes * unit3 := (frame_of b_206, UFrame (FHeaders b_206)).
Definition u_cd : bytes * unit3 := (cd_t, UFrame (FData (B "cd"))).
Definition endedb (i : nat) (c : list cev) : bool := existsb (fun e => match e with CEnd AtClient j => j =? i | _ => false end) c.
Lemma endedb_in i c : In (CEnd AtClient i) c -> endedb i c = true.
Proof. intros I. apply existsb_exists. eexists. split; [exact I|]. apply Nat.eqb_refl. Qed.
Definition At_front (t : list qev) : Prop :=
  (events AtClient 0 (conn t) = [] \/ events AtClient 0 (conn t) = [HFH3Frames.Headers (get_root ++ [])]) /\ (events AtClient 4 (conn t) = [] \/ events AtClient 4 (conn t) = [HFH3Frames.Headers (get_root ++ want_rest)]) /\
  (heard AtClient 0 (xs (conn t)) = [] \/ heard AtClient 0 (xs (conn t)) = [u_200] \/ heard AtClient 0 (xs (conn t)) = [u_200; u_ab]) /\
  (heard AtClient 4 (xs (conn t)) = [] \/ heard AtClient 4 (xs (conn t)) = [u_206] \/ heard AtClient 4 (xs (conn t)) = [u_206; u_cd]) /\
  endedb 0 (conn t) = false /\ (endedb 4 (conn t) = false \/ heard AtClient 4 (xs (conn t)) = [u_206; u_cd]) /\ (openedb 4 (conn t) = false \/ (42 <=? len t) = true).
Lemma more_xs a b : three_ = a ++ b -> xs (conn three_) = xs (conn a) ++ xs (conn b).
Proof. intros ->. rewrite conn_app. apply xs_app. Qed.
Lemma cut_one {A} (l r : list A) x : l ++ r = [x] -> l = [] \/ l = [x].
Proof. destruct l as [|y [|z l]]; cbn; intros E; [now left|injection E as -> _; now right|discriminate E]. Qed.
Lemma cut_two {A} (l r : list A) x y : l ++ r = [x; y] -> l = [] \/ l = [x] \/ l = [x; y].
Proof. destruct l as [|a [|b [|c l]]]; cbn; intros E; [now left|injection E as -> _; auto|injection E as -> -> _; auto|discriminate E]. Qed.
Definition front_b (t : list qev) : bool := negb (endedb 0 (conn t)) && (negb (endedb 4 (conn t)) || (len (heard AtClient 4 (xs (conn t))) =? 2)) && (negb (openedb 4 (conn t)) || (42 <=? len t)).
Lemma fronts a b : three_ = a ++ b -> At_front a.
Proof.
  intros E. assert (F : forallb (fun n => front_b (firstn n three_)) (seq 0 (S (len three_))) = true) by (vm_compute; reflexivity).
  assert (H : front_b a = true). { replace a with (firstn (len a) three_) by (rewrite E, firstn_app, firstn_all, Nat.sub_diag; apply app_nil_r). apply (proj1 (forallb_forall _ _) F), in_seq. rewrite E, length_app. lia. }
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1.
  assert (Ev : forall i, events AtClient i (conn a) ++ events AtClient i (conn b) = events AtClient i (conn three_)) by (intros i; now rewrite <- events_app, <- conn_app, <- E).
  assert (He : forall i, heard AtClient i (xs (conn a)) ++ heard AtClient i (xs (conn b)) = heard AtClient i (xs (conn three_))) by (intros i; now rewrite <- heard_app, <- (more_xs _ _ E)).
  assert (H4 : heard AtClient 4 (xs (conn a)) = [] \/ heard AtClient 4 (xs (conn a)) = [u_206] \/ heard AtClient 4 (xs (conn a)) = [u_206; u_cd]) by (eapply cut_two; rewrite He; vm_compute; reflexivity).
  split; [eapply cut_one; rewrite Ev; vm_compute; reflexivity|]. split; [eapply cut_one; rewrite Ev; vm_compute; reflexivity|]. split; [eapply cut_two; rewrite He; vm_compute; reflexivity|]. split; [exact H4|]. split; [exact H1|]. split.
  - apply orb_true_iff in H2 as [H2|H2]; [left; now apply negb_true_iff|right]. apply Nat.eqb_eq in H2. destruct H4 as [H4|[H4|H4]]; [rewrite H4 in H2; discriminate H2..|exact H4].
  - apply orb_true_iff in H3 as [H3|H3]; [left; now apply negb_true_iff|now right].
Qed.
Lemma no_push a b i q : three_ = a ++ b -> ~ Push_seen (conn a) i q.
Proof.
  intros E (U & H). apply (heads_more _ _ (heard AtClient i (xs (conn b)))) in H. rewrite <- heard_app, <- (more_xs _ _ E) in H. apply SKH3Push23.heads_is in H.
  destruct i as [|[|[|[|[|i]]]]]; try discriminate U; try (vm_compute in H; discriminate H).
Qed.
Lemma only_two a b i l : three_ = a ++ b -> on_request i = true -> heard AtClient i (xs (conn a)) = l -> l <> [] -> i = 0 \/ i = 4.
Proof.
  intros E Rq <- N. destruct (Nat.eq_dec i 0) as [|N0]; [now left|]. destruct (Nat.eq_dec i 4) as [|N4]; [now right|]. destruct N. assert (Z : heard AtClient i (xs (conn three_)) = []) by (destruct i as [|[|[|[|[|i]]]]]; try congruence; try discriminate Rq; vm_compute; reflexivity).
  rewrite (more_xs _ _ E), heard_app in Z. now apply app_eq_nil in Z as [Z _].
Qed.
Lemma decoded_is a b s fs f n : three_ = a ++ b -> In (XDec AtClient (Deliver s fs f) n) (xs (conn a)) -> (stream s = 0 /\ fs = s_begin) \/ (stream s = 4 /\ fs = s_rest).
Proof.
  intros E I0. assert (I : In (XDec AtClient (Deliver s fs f) n) (xs (conn three_))) by (rewrite (more_xs _ _ E); apply in_or_app; now left). vm_compute in I.
  repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <-; first [left; split; reflexivity|right; split; reflexivity]|]). destruct I.
Qed.
Definition full_ (i : nat) : HFContext.resp := if i =? 0 then mkResp 200 v_begin (B "abcd") else mkResp 206 v_rest (B "cd").
Lemma came a b i x m es gs bs st : three_ = a ++ b -> on_lane (conn a) i x -> got3 (conn a) i (skips i) (skipn (skips i) (heard AtClient i (xs (conn a)))) es -> Scans (dir3 i m) es gs bs -> HFH3Fields.response_control gs st ->
  (i = 0 \/ i = 4) /\ (forall e : bool, (e = true -> In (CEnd AtClient i) (conn a)) -> Received (full_ i) (mkResp st (SKReuseSD.regular gs) (concat bs)) e).
Proof.
  intros E L G (is_ & Sc) Rc. assert (Rq : on_request i = true /\ x = TReq i) by (destruct L as [L|(q & P & _)]; [exact L|destruct (no_push _ _ _ _ E P)]). destruct Rq as (Rq & ->). unfold skips, dir3 in *. rewrite Rq in *. cbn [skipn] in G.
  assert (Ne : es <> []) by (intros ->; destruct Sc as [Sc|(tr & Sc)]; discriminate Sc). assert (D : i = 0 \/ i = 4) by (apply (only_two a b i _ E Rq eq_refl); intros Z; rewrite Z in G; inversion G; congruence). split; [exact D|]. intros e He.
  destruct (fronts _ _ E) as (_ & _ & H0 & H4 & E0 & E4 & _). destruct D as [->| ->].
  - assert (Z : gs = s_begin /\ (concat bs = [] \/ concat bs = B "ab")).
    { destruct H0 as [H|[H|H]]; rewrite H in G.
      - inversion G; congruence.
      - inversion G as [|? ? ? s fs f l es2 J S G2| | |]; subst. inversion G2; subst. destruct (decoded_is _ _ _ _ _ _ E J) as [[_ ->]|[X _]]; [|congruence]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto.
      - inversion G as [|? ? ? s fs f l es2 J S G2| | |]; subst. inversion G2 as [| |? ? ? ? es3 G3| |]; subst. inversion G3; subst. destruct (decoded_is _ _ _ _ _ _ E J) as [[_ ->]|[X _]]; [|congruence]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto. }
    destruct Z as (-> & Z). rewrite (HFH3Fields.status_unique _ _ _ Rc (ok_status v_begin eq_refl)). split; [reflexivity|]. split; [vm_compute; reflexivity|].
    assert (Ef : e = false) by (destruct e; [|reflexivity]; specialize (He eq_refl); apply endedb_in in He; congruence). subst e. destruct Z as [Z|Z]; cbn; rewrite Z; [exists (B "abcd")|exists (B "cd")]; (split; [reflexivity|discriminate]).
  - assert (Z : gs = s_rest /\ (concat bs = [] \/ concat bs = B "cd") /\ (heard AtClient 4 (xs (conn a)) = [u_206; u_cd] -> concat bs = B "cd")).
    { destruct H4 as [H|[H|H]]; rewrite H in G |- *.
      - inversion G; congruence.
      - inversion G as [|? ? ? s fs f l es2 J S G2| | |]; subst. inversion G2; subst. destruct (decoded_is _ _ _ _ _ _ E J) as [[X _]|[_ ->]]; [congruence|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. split; [reflexivity|]. split; [now left|discriminate].
      - inversion G as [|? ? ? s fs f l es2 J S G2| | |]; subst. inversion G2 as [| |? ? ? ? es3 G3| |]; subst. inversion G3; subst. destruct (decoded_is _ _ _ _ _ _ E J) as [[X _]|[_ ->]]; [congruence|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto. }
    destruct Z as (-> & Z & Fu). rewrite (HFH3Fields.status_unique _ _ _ Rc status_206). split; [reflexivity|]. split; [vm_compute; reflexivity|]. destruct e.
    + specialize (He eq_refl). apply endedb_in in He. destruct E4 as [E4|E4]; [congruence|]. exists []. cbn. rewrite (Fu E4). split; reflexivity.
    + destruct Z as [Z|Z]; cbn; rewrite Z; [exists (B "cd")|exists []]; (split; [reflexivity|discriminate]).
Qed.

Local Abbreviation all3 := (fun _ : unit => Http3).
Local Abbreviation tr3 := (fun _ : unit => three_).
Local Abbreviation alone := (fun (_ : unit) (_ _ : nat) => False).
Local Abbreviation x_begin := (tt, code (TReq 0)).
Local Abbreviation x_rest := (tt, code (TReq 4)).
Section Ends.
Variables (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation ru := (QARead.std sc).
Local Abbreviation Seen3 := (Seen_at ru cc sc base3 unit all3 (fun _ => []) tr3 (fun _ => clk_3) alone).
(** Both requests are for http://a/, and the origin has one content there all
    the time. *)
Lemma asked_root a b k x t0 q : three_ = a ++ b -> Made a k (Some x) t0 -> asked3 base3 (conn a) x q -> req_target q = uri_a.
Proof.
  intros E (b' & Ea & K) (m & fs & d & M & -> & H). pose proof (spots3_at (Some x) (b' ++ b) t0 0) as Q. assert (E' : three_ = t0 ++ QMake (Some x) :: b' ++ b) by (rewrite E, Ea, <- app_assoc; reflexivity). rewrite <- E' in Q.
  assert (Sp : spots3 0 three_ = [(Some (TReq 0), 16); (Some (TReq 4), 47)]) by (vm_compute; reflexivity). rewrite Sp in Q. destruct (fronts _ _ E) as (A0 & A4 & _).
  assert (X : x = TReq 0 \/ x = TReq 4) by (destruct (len (makes t0)) as [|[|[|j]]]; cbn in Q; try discriminate Q; injection Q as <- _; auto).
  destruct X as [->| ->]; destruct H as (_ & is_ & bs & -> & Sc); [destruct A0 as [A|A]|destruct A4 as [A|A]]; rewrite A in Sc; destruct Sc as [Sc|(tr & Sc)]; try discriminate Sc; injection Sc as _ <- <-; vm_compute; reflexivity.
Qed.
Theorem three_honest : True_begun ru cc sc base3 unit all3 (fun _ => []) tr3 (fun _ => clk_3) mend_world 2027.
Proof.
  intros q g a' e (c & a & b & E & j & n & m & i0 & p & k & t0 & Rq & An & _ & _ & _ & M & -> & _). change (three_ = a ++ b) in E.
  assert (Rq' : req3 base3 a j q) by (destruct e; exact Rq). assert (M' : exists x, j = code x /\ Made a k (Some x) t0) by (destruct e; exact M). clear Rq M. destruct Rq' as (y & -> & Rq), M' as (x & Ex & M). apply code_inj in Ex as <-. pose proof (asked_root _ _ _ _ _ _ E M Rq) as Tg.
  pose proof (clk_3_in (len t0)) as L. assert (Z : exists i, (i = 0 \/ i = 4) /\ Received (full_ i) a' e).
  { destruct e; [change (ans3_end base3 a n m a') in An|change (cut3 a n m a') in An].
    - destruct An as (z & i & es & st & gs & d & (_ & Ol & G & (Acc & is_ & bs & -> & Sc) & Rc & ->) & I). exists i. destruct (came a b i z m es gs bs st E Ol G) as (D & R); [exists is_; destruct Sc as [Sc|(tr & Sc)]; [left|right; exists tr]; unfold dir3; exact Sc|exact Rc|]. split; [exact D|]. apply R. auto.
    - destruct An as (z & i & es & st & gs & bs & _ & Ol & G & Sc & Rc & _ & _ & ->). exists i. destruct (came a b i z m es gs bs st E Ol G Sc Rc) as (D & R). split; [exact D|]. apply R. discriminate. }
  destruct Z as (i & D & R). exists (full_ i). split; [exact R|]. destruct D as [->| ->]; [apply begin_true|apply rest_true]; auto; lia.
Qed.

(** ** What the client has *)
Lemma seen_begin : Seen3 x_begin (ex_begin (3, 0)) false.
Proof.
  set (t := firstn 41 three_). exists t, (skipn 41 three_). split; [symmetry; apply firstn_skipn|]. split; [|split; [right; exact (all_taken t 0 17 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|intros j []]].
  split; [|split; [|split; [apply (message_at t 0 0); vm_compute; reflexivity|split; [|apply Nat.leb_le; vm_compute; reflexivity]]]].
  - change (req3 base3 t (code (TReq 0)) (ask_all (3, 0))). exists (TReq 0). split; [reflexivity|]. exists (B "GET"), (get_root ++ []), []. split; [reflexivity|]. split; [vm_compute; reflexivity|].
    replace (events AtClient 0 (conn t)) with [HFH3Frames.Headers (get_root ++ [])] by (vm_compute; reflexivity). split; [apply right_ask; auto|]. exists [], []. split; [reflexivity|]. left. reflexivity.
  - change (cut3 t (code (TReq 0)) (B "GET") (mkResp 200 v_begin (B "ab"))). exists (TReq 0), 0, [HFH3Frames.Headers s_begin; HFH3Frames.Data (B "ab")], 200, s_begin, [B "ab"]. split; [reflexivity|]. split; [left; auto|]. split; [|split; [|split; [|split; [|split; [|vm_compute; reflexivity]]]]].
    + replace (skipn (skips 0) (heard AtClient 0 (xs (conn t)))) with [u_200; u_ab] by (vm_compute; reflexivity).
      eapply (G_head _ 0 0 (frame_of b_200) b_200 (sec_ 0 b_200) s_begin None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
    + exists []. left. vm_compute. reflexivity.
    + exact (ok_status v_begin eq_refl).
    + vm_compute. reflexivity.
    + intros I. apply endedb_in in I. vm_compute in I. discriminate I.
  - intros a b _ _. change (5 <= clk_3 (len a)). pose proof (clk_3_in (len a)). lia.
Qed.
Lemma never_whole ex : ~ Seen3 x_begin ex true.
Proof.
  intros (a & b & E & (_ & A & _) & _). change (three_ = a ++ b) in E. change (ans3_end base3 a (code (TReq 0)) (req_method (x_ask ex)) (x_ans ex)) in A. destruct A as (x & i & es & st & gs & d & (Ex & Ol & _) & I). apply code_inj in Ex as <-.
  destruct Ol as [(_ & Q)|(q & _ & Q)]; [injection Q as <-|discriminate Q]. apply endedb_in in I. destruct (fronts _ _ E) as (_ & _ & _ & _ & E0 & _). congruence.
Qed.
Lemma seen_rest : Seen3 x_rest (ex_rest (3, 0)) true.
Proof.
  exists three_, []. split; [symmetry; apply app_nil_r|]. split; [|split; [right; exact (all_taken three_ 4 42 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|intros j []]].
  split; [|split; [|split; [apply (message_at three_ 4 0); vm_compute; reflexivity|split; [|apply Nat.leb_le; vm_compute; reflexivity]]]].
  - change (req3 base3 three_ (code (TReq 4)) (ask_rest (3, 0))). exists (TReq 4). split; [reflexivity|]. exists (B "GET"), (get_root ++ want_rest), []. split; [reflexivity|]. split; [vm_compute; reflexivity|].
    replace (events AtClient 4 (conn three_)) with [HFH3Frames.Headers (get_root ++ want_rest)] by (vm_compute; reflexivity). split; [apply right_ask; auto|]. exists [], []. split; [reflexivity|]. left. reflexivity.
  - change (ans3_end base3 three_ (code (TReq 4)) (B "GET") (mkResp 206 v_rest (B "cd"))). exists (TReq 4), 4, [HFH3Frames.Headers s_rest; HFH3Frames.Data (B "cd")], 206, s_rest, (B "cd"). split; [|vm_compute; tauto]. split; [reflexivity|]. split; [left; auto|]. split.
    + replace (skipn (skips 4) (heard AtClient 4 (xs (conn three_)))) with [u_206; u_cd] by (vm_compute; reflexivity).
      eapply (G_head _ 4 0 (frame_of b_206) b_206 (sec_ 4 b_206) s_rest None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
    + split; [split; [exact (right_206 _)|exists [], [B "cd"]; split; [reflexivity|left; reflexivity]]|]. split; [exact status_206|vm_compute; reflexivity].
  - intros a b E (j & X & O). change (three_ = a ++ b) in E. apply (code_inj (TReq 4) (TReq j)) in X. injection X as <-. apply openedb_is in O. destruct (fronts _ _ E) as (_ & _ & _ & _ & _ & _ & [N|L]); [congruence|]. apply Nat.leb_le in L.
    change (12 <= clk_3 (len a)). unfold clk_3. destruct (_ <? 42) eqn:Z; [apply Nat.ltb_lt in Z; cbn in Z, L; lia|lia].
Qed.
Theorem three_mended o v r Sel strict obs : FSH3PushMsg.Linked lanes_p o v r plain three_ /\ Mended cc sc base3 unit all3 (fun _ => []) tr3 (fun _ => clk_3) alone (3, 0) x_begin x_rest Sel strict obs /\
  exists a b c, xs (conn three_) = a ++ XRead AtClient 4 (fst u_206) (snd u_206) :: b ++ XReset AtServer 0 :: c /\ In (XRead AtClient 4 (fst u_cd) (snd u_cd)) c.
Proof.
  pose proof (three_linked o v r) as K. split; [exact K|]. split.
  - apply mended_by.
    + intros c. split; [exact (proj1 K)|exact (FSH3PushMsg.push_good _ _ _ _ _ _ K)].
    + intros c. exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) three_ [] (eq_sym (app_nil_r _))).
    + intros c a b L. exact (clk_3_ok a b L).
    + exact three_honest.
    + exact seen_begin.
    + exact never_whole.
    + exact seen_rest.
  - set (i := 29). exists (firstn i (xs (conn three_))), (firstn 1 (skipn (S i) (xs (conn three_)))), (skipn (3 + i) (xs (conn three_))). split; [vm_compute; reflexivity|vm_compute; tauto].
Qed.
End Ends.
