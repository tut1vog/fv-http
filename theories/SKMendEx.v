(** * SK-Q7-E3-C3 (file SKMendEx): a beginning and the rest of it, for a
      connection of HTTP/2 or HTTP/3 (T149)

    What the two instances [SKMendTwoEx] and [SKMendThreeEx] share, which is
    all but the connection.  A 200 for http://a/ with a strong tag breaks off
    after "ab" of four octets; a 206 with the same tag has "cd"; the cache
    puts them together and answers a GET with "abcd" ([rest_put]).  The
    origin has "abcd" at http://a/ until 20, and "next" elsewhere; each
    response is true when it is made ([begin_true], [rest_true], [next_true]).

    Times are not on the wire; they are chosen here.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules H1Ser HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFMedia HFMultipart HFReceive HFRepr HFCacheRange HFCacheRangeEx HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheAgeEx SKReuse SKReuseEx SKCacheRun SKCacheRunEx SKCacheGrant SKPart SKPartRun SKPartEx SKPartDate SKHistRun SKHistEx FSInterp FSUse HFServerConn HFClientConn QARead QABound TRLink SKReuseSD SKCacheLink SKPartLink SKCutLink SKTurn SKHistLink.
From FvHttp Require HFMethod FSH3Msg TRTalk.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation rl := SKReuseEx.rl.
Local Abbreviation cap_ := (byte_cache clocked).

(** ** The exchanges *)
Definition v_tag : list field := [(B "etag", B """v""")].
Definition v_begin : list field := (B "content-length", B "4") :: v_tag.
Definition v_rest : list field := v_tag ++ [(B "content-range", B "bytes 2-3/4")].
Definition want_rest : list field := [(B "range", B "bytes=2-3")].
Definition uri_a : bytes := B "http://a/".
Section Version.
Variable u : nat * nat.
Definition ask_all : request := mkRequest (B "GET") uri_a u [] [] [].
Definition ask_rest : request := mkRequest (B "GET") uri_a u want_rest [] [].
Definition ex_begin := Exch ask_all (mkResp 200 v_begin (B "ab")) 5 10.
Definition ex_rest := Exch ask_rest (mkResp 206 v_rest (B "cd")) 12 17.

(** ** The origin *)
Definition mend_world : world := fun t q => Some (if bytes_eqb (req_target q) uri_a then (if t <? 20 then shown_ strong_v (B "abcd") else new_) else Show (mkRep true None None false) (B "next")).
Lemma mend_strong : Strong_res mend_world.
Proof.
  intros t t' q q' tg r r' e Tq Tq' E E' T T' _. unfold mend_world in *. injection E as <-. injection E' as <-. unfold tag_is in *.
  destruct (bytes_eqb (req_target q) _), (bytes_eqb (req_target q') _); try discriminate T; try discriminate T'; destruct (t <? 20), (t' <? 20); try reflexivity; cbn in T, T'; rewrite <- T in T'; discriminate T'.
Qed.
Lemma mend_dated sec Sel : Dated_world mend_world sec Sel.
Proof. intros t q r l E L. unfold mend_world in E. injection E as <-. destruct (bytes_eqb _ _); [destruct (t <? 20)|]; discriminate L. Qed.
Lemma mend_ranged : Ranged_world mend_world.
Proof. intros t b q (_ & U & _). unfold mend_world. now rewrite U. Qed.
Lemma mend_then t q : t < 20 -> req_target q = uri_a -> mend_world t q = Some (shown_ strong_v (B "abcd")).
Proof. intros L E. apply Nat.ltb_lt in L. unfold mend_world. now rewrite E, L. Qed.
Lemma begin_true t q : t < 20 -> req_target q = uri_a -> True_all mend_world 2027 t q (mkResp 200 v_begin (B "abcd")).
Proof.
  intros L U. apply (true_200 _ _ _ _ (shown_ strong_v (B "abcd"))); [now apply mend_then|apply tells_; vm_compute; reflexivity|reflexivity|reflexivity|right; vm_compute; reflexivity|exact dec_one].
Qed.
Lemma rest_true t q : t < 20 -> req_target q = uri_a -> True_all mend_world 2027 t q (mkResp 206 v_rest (B "cd")).
Proof.
  intros L U. apply (true_206 _ _ _ _ (shown_ strong_v (B "abcd")) _ 2 3 (CRSat 2 3 4)); [now apply mend_then|apply tells_; vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|now left|vm_compute; reflexivity|split; [vm_compute; reflexivity|cbn; lia]].
Qed.
Lemma next_true t q : req_target q <> uri_a -> True_all mend_world 2027 t q (mkResp 200 [] (B "next")).
Proof.
  intros N. assert (Z : bytes_eqb (req_target q) uri_a = false) by (destruct (bytes_eqb _ _) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]).
  apply (true_200 _ _ _ _ (Show (mkRep true None None false) (B "next"))); [unfold mend_world; now rewrite Z|intros e E; vm_compute in E; discriminate E|reflexivity|reflexivity|left; vm_compute; reflexivity|exact dec_one].
Qed.

(** ** The cache *)
Section Kept.
Context {X : Type}.
Variables (x0 x1 : X) (Saw : X -> exch -> bool -> Prop) (strict : bool) (Sel : request -> request -> Prop).
Hypothesis S0 : Saw x0 ex_begin false.
Hypothesis S1 : Saw x1 ex_rest true.
Definition bit_begin : @bit X := Bit x0 ex_begin false [mkPiece 0 (B "ab")].
Definition bit_rest : @bit X := Bit x1 ex_rest true [mkPiece 2 (B "cd")].
Definition mend_past : list (@pnote X) := story x0 x1 ex_begin ex_rest false bit_begin root_uri.
Definition mend_group : @group X := both_ strict ex_begin ex_rest bit_begin bit_rest root_uri.
Lemma new_begin : New_bit rl cap_ x0 ex_begin false bit_begin.
Proof.
  exists client, raw, false, False, (rfields (x_ans ex_begin)), (Some (HFCacheRange.Entry 200 (rfields (x_ans ex_begin)) [mkPiece 0 (B "ab")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of ex_begin) raw false False cap_ (x_ask ex_begin) (x_ans ex_begin) false (HFCacheRange.Entry 200 (rfields (x_ans ex_begin)) [mkPiece 0 (B "ab")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now left].
  - split; [now apply interrupted_get|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma new_rest : New_bit rl cap_ x1 ex_rest true bit_rest.
Proof.
  exists client, raw, false, False, (rfields (x_ans ex_rest)), (Some (HFCacheRange.Entry 206 (rfields (x_ans ex_rest)) [mkPiece 2 (B "cd")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of ex_rest) raw false False cap_ (x_ask ex_rest) (x_ans ex_rest) true (HFCacheRange.Entry 206 (rfields (x_ans ex_rest)) [mkPiece 2 (B "cd")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (2, B "cd"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Definition mend_want := Want ask_all 11.
Theorem rest_put obs : let G := mend_group in
  hrun Saw rl SKReuseEx.sure no_extensions strict cap_ Sel mend_past 17 [G] /\ HGrant (fun (_ : X) (_ : nat) => False) rl SKReuseEx.sure strict Sel mend_past 17 [G] mend_want obs G (s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_by G (B "abcd").
Proof.
  cbv zeta.
  assert (Jo : Joins_by rl SKReuseEx.sure Sel raw bit_rest (alone_ ex_begin bit_begin root_uri) []).
  { constructor; [left; exists strong_v; intros H [<-|[]]; split; [vm_compute; reflexivity|split; [reflexivity|vm_compute; reflexivity]]|split; [split; [vm_compute; reflexivity|now right]|vm_compute; reflexivity]| |intros H []|apply raw_updates].
    intros H [<-|[]]. split; [reflexivity|]. constructor; [split; [vm_compute; reflexivity|now left]|constructor]. }
  destruct (two_kept x0 x1 Saw SKReuseEx.sure strict Sel ex_begin ex_rest false bit_begin bit_rest root_uri mend_want) with (obs := obs) as (R & Gr).
  1: exact S0. 1: exact S1. 1: left; exact new_begin. 1: left; exact new_rest. 1: vm_compute; reflexivity. 1: reflexivity. 1: eexists; reflexivity. 1: exact Jo. 1, 2: vm_compute; reflexivity. 1: cbn; lia.
  1: apply SKReuseEx.key_ok; vm_compute; reflexivity.
  1: { split; [reflexivity|]. split; [reflexivity|]. intros n N _. unfold field_values. cbn [x_ask ex_rest ask_rest ask_all mend_want w_ask req_fields want_rest filter map fst snd].
    assert (Z : bytes_eqb (lower (B "range")) n = false); [|rewrite Z; reflexivity]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. symmetry. exact E. }
  split; [exact R|]. split; [exact Gr|]. split; [constructor; [split; [vm_compute; reflexivity|now left]|constructor; [split; [vm_compute; reflexivity|now right]|constructor]]|].
  split; [exact (joins_two (B "ab") (B "cd"))|]. exists bit_begin. split; [now left|]. left. split; [split; [apply R_200; reflexivity|intros _ Y; discriminate Y]|]. left. apply (T_all _ 4); vm_compute; reflexivity.
Qed.
End Kept.
End Version.

(** ** Over connections *)
Section Conns.
Variables (cc : ccfg) (sc : scfg) (pl : FSH3Msg.policy) (Co : Type) (ver : Co -> TRTalk.version) (scheme : Co -> bytes).
Variable tr : forall c, list (g_ev (sided (std sc) cc sc (ver c))).
Variables (clk : Co -> nat -> nat) (par : Co -> nat -> nat -> Prop) (u : nat * nat) (x0 x1 : Co * nat).
Local Abbreviation Seen := (Seen_at (std sc) cc sc pl Co ver scheme tr clk par).
Local Abbreviation Put := (Put_ cc sc pl Co ver scheme tr clk par).
(** Every condition of [SKHistLink.all_at_once], and an answer. *)
Definition Mended (Sel : request -> request -> Prop) (strict : bool) (obs : observation) : Prop := let G := mend_group u x0 x1 strict in
  Runs_ (std sc) cc sc Co ver tr /\ (forall c, Backed cc sc (ver c) (tr c)) /\ Clocks Co clk /\ True_begun (std sc) cc sc pl Co ver scheme tr clk mend_world 2027 /\
  Strong_res mend_world /\ Ranged_world mend_world /\ (forall sec, Dated_world mend_world sec Sel) /\
  Put x0 (ex_begin u) false /\ (forall ex, ~ Put x0 ex true) /\ Put x1 (ex_rest u) true /\
  hrun Seen rl SKReuseEx.sure no_extensions strict cap_ Sel (mend_past u x0 x1) 17 [G] /\
  HGrant (fun (_ : Co * nat) (_ : nat) => False) rl SKReuseEx.sure strict Sel (mend_past u x0 x1) 17 [G] (mend_want u) obs G (s_resp (g_st G)) On_fill /\
  Body_get G /\ Whole_by G (B "abcd") /\ mend_world 17 (ask_all u) = Some (shown_ strong_v (B "abcd")).
Theorem mended_by Sel strict obs : Runs_ (std sc) cc sc Co ver tr -> (forall c, Backed cc sc (ver c) (tr c)) -> Clocks Co clk -> True_begun (std sc) cc sc pl Co ver scheme tr clk mend_world 2027 ->
  Seen x0 (ex_begin u) false -> (forall ex, ~ Seen x0 ex true) -> Seen x1 (ex_rest u) true -> Mended Sel strict obs.
Proof.
  intros Ru Ba Ck Tb S0 N0 S1. destruct (rest_put u x0 x1 Seen strict Sel S0 S1 obs) as (R & Gr & Bg & Wh). pose proof (seen_put cc sc pl Co ver scheme tr clk par Ru Ba) as P.
  split; [exact Ru|]. split; [exact Ba|]. split; [exact Ck|]. split; [exact Tb|]. split; [exact mend_strong|]. split; [exact mend_ranged|]. split; [intros sec; apply mend_dated|].
  split; [now apply P|]. split; [intros ex H; apply (N0 ex); now apply P|]. split; [now apply P|]. split; [exact R|]. split; [exact Gr|]. split; [exact Bg|]. split; [exact Wh|]. apply mend_then; [lia|reflexivity].
Qed.
(** So [SKHistLink.all_at_once] has something to say of it, and its verdict
    is the one seen here: the answer is one content that the resource had
    at a moment after the request that waited, as far as [By] counts. *)
Theorem mended_fits Sel strict obs By : Mended Sel strict obs -> Counts cc sc pl Co ver scheme tr par By ->
  exists z ez m s, In (z, ez) (exchanges (mend_group u x0 x1 strict)) /\ m <= 17 /\ (11 <= x_sent ez -> By z -> 11 <= m) /\ mend_world m (ask_all u) = Some s /\ sh_body s = B "abcd".
Proof.
  intros (Ru & Ba & Ck & Tb & St & Ra & Da & _ & _ & _ & R & Gr & Bg & Wh & _) Cb.
  destruct (all_at_once cc sc pl Co ver scheme tr clk par mend_world 2027 (fun t => t) Ru Ba Ck Tb (fun _ _ => False) rl SKReuseEx.sure no_extensions strict cap_ Sel St (Da _) (fun q t a _ S => False_ind _ (Bool.diff_false_true S)) (fun a b H => H)
    By _ 17 17 _ _ obs _ _ On_fill Cb Ra R (Nat.le_refl _) Gr Bg) as (_ & b & _ & Hw & _ & _ & W & _).
  destruct (W (or_introl eq_refl)) as (z & ez & m & I & L & T & s & E & Bo). exists z, ez, m, s. split; [exact I|]. split; [exact L|]. split; [exact T|]. split; [exact E|]. rewrite Bo. symmetry. now apply Hw.
Qed.
End Conns.
