(** The server's verdict against the final receive entry of HF-M2,
    [HFIngressDecision.decision], whose request boundary is
    [HFH1Detail.FramedRequest] for every method.

    [server_says] was proved against the older [HFServerRead.ServerSays].
    The two agree on [HFIngress.compatible] requests. The other CONNECT
    requests are not read as messages at all here: they are refused on
    their head ([RefServer.server]), so their boundary is never used. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Abnf Grammar Facts Early Mono Complete Main Prefix Wait Dead HFWaits HFH1Detail HFIngress HFIngressRun
  HFIngressDecision HFIngressReview HFIngressChecked HFIngressLines HFIngressTotal.
From FvHttp Require Import RefPolicy.
Import ListNotations.

(** ** The reader refuses what it does not unfold, and differs in nothing else *)

Lemma fields_same n : forall cur first x,
  (fields_loop reader PFields n cur first x = fields_loop lenient_req PFields n cur first x /\
   fields_pre reader PFields n cur first x = fields_pre lenient_req PFields n cur first x) \/
  fields_loop reader PFields n cur first x = Err 400.
Proof.
  induction n as [|n IH]; intros cur first x; [left; split; reflexivity|].
  cbn [fields_loop fields_pre].
  change (pline reader PFields x) with (pline lenient_req PFields x).
  change (flush reader PFields cur) with (flush lenient_req PFields cur).
  change (ws_colon_at reader PFields) with false. change (ws_colon_at lenient_req PFields) with false.
  change (unfold_obs_fold reader PFields) with false.
  change (consume_ws_lines reader) with true. change (consume_ws_lines lenient_req) with true.
  destruct (pline lenient_req PFields x) as [[|b c] x1| |]; try (left; split; reflexivity).
  destruct (is_sp_htab b).
  - destruct cur as [[m r]|]; [right; reflexivity|].
    destruct (first && true); [apply IH|left; split; reflexivity].
  - destruct (split_first COLON (b :: c)) as [[m r]|]; [|left; split; reflexivity].
    destruct (matchb field_name m); [|left; split; reflexivity].
    destruct (flush lenient_req PFields cur) as [o|]; [|left; split; reflexivity].
    destruct (IH (Some (m,r)) false x1) as [[-> ->]| ->]; [left; split; reflexivity|right; reflexivity].
Qed.

Lemma head_same n : forall x,
  (head_loop reader n x = head_loop lenient_req n x /\ head_pre reader n x = head_pre lenient_req n x) \/
  (head_loop reader n x = Err 400 /\
   exists rl f g, head_pre reader n x = Some (rl,f) /\ head_pre lenient_req n x = Some (rl,g)).
Proof.
  induction n as [|n IH]; intros x; [left; split; reflexivity|].
  cbn [head_loop head_pre].
  change (pline reader PStart x) with (pline lenient_req PStart x).
  change (reqline_exec reader) with (reqline_exec lenient_req).
  change (skip_leading_empty reader) with true. change (skip_leading_empty lenient_req) with true.
  destruct (pline lenient_req PStart x) as [[|b c] x1| |]; try (left; split; reflexivity); [apply IH|].
  destruct (reqline_exec lenient_req (b :: c)) as [rl|]; [|left; split; reflexivity].
  destruct (fields_same n None true x1) as [[-> ->]| ->]; [left; split; reflexivity|].
  right. split; [reflexivity|]. eauto.
Qed.

(** Trailer lines and everything after the head are read alike. *)
Lemma trailer_same n : forall cur first x,
  fields_loop reader PTrailer n cur first x = fields_loop lenient_req PTrailer n cur first x.
Proof.
  induction n as [|n IH]; intros cur first x; [reflexivity|].
  cbn [fields_loop].
  change (pline reader PTrailer x) with (pline lenient_req PTrailer x).
  change (flush reader PTrailer cur) with (flush lenient_req PTrailer cur).
  change (ws_colon_at reader PTrailer) with false. change (ws_colon_at lenient_req PTrailer) with false.
  change (unfold_obs_fold reader PTrailer) with true. change (unfold_obs_fold lenient_req PTrailer) with true.
  change (consume_ws_lines reader) with true. change (consume_ws_lines lenient_req) with true.
  destruct (pline lenient_req PTrailer x) as [[|b c] x1| |]; [reflexivity| |reflexivity..].
  destruct (is_sp_htab b).
  - destruct cur as [[m r]|]; [apply IH|]. destruct (first && true); [apply IH|reflexivity].
  - destruct (split_first COLON (b :: c)) as [[m r]|]; [|reflexivity].
    destruct (matchb field_name m); [|reflexivity].
    destruct (flush lenient_req PTrailer cur) as [o|]; [|reflexivity]. now rewrite IH.
Qed.
Lemma chunk_same n : forall x, chunk_loop reader n x = chunk_loop lenient_req n x.
Proof.
  induction n as [|n IH]; intros x; [reflexivity|]. cbn [chunk_loop].
  change (bare_cr_chunk reader) with (bare_cr_chunk lenient_req).
  destruct (line _ _ x) as [c x1| |]; try reflexivity.
  destruct (span is_hexdig c) as [hs ext]. rewrite trailer_same.
  destruct (negb _); [reflexivity|]. destruct (hex_value hs =? 0); [reflexivity|].
  destruct (length x1 <? hex_value hs + 2); [reflexivity|].
  destruct (skipn (hex_value hs) x1) as [|b1 [|b2 x2]]; try reflexivity. now rewrite IH.
Qed.
Lemma body_same n m v fs x : req_body_exec reader n m v fs x = req_body_exec lenient_req n m v fs x.
Proof.
  unfold req_body_exec. destruct (bytes_eqb m s_CONNECT).
  - unfold framing_exec. reflexivity.
  - unfold body_exec. rewrite chunk_same. reflexivity.
Qed.

Theorem reader_spec x :
  spec reader x = spec lenient_req x \/ spec reader x = OReject 400.
Proof.
  unfold spec, exec_fuel, early. set (n := Datatypes.S (length x)).
  destruct (head_same n x) as [[H P]|[H (((m,t),(j,v)) & f & g & P & Q)]].
  - rewrite P. unfold exec_core. rewrite H. left.
    replace (match head_loop lenient_req n x with
      | Ok ((m, t, (j, v)), fs) x1 => _ | Err s => _ | More => _ | OutOfFuel => _ end)
      with (exec_core lenient_req n x); [reflexivity|].
    unfold exec_core.
    destruct (head_loop lenient_req n x) as [[[[m t] [j v]] fs] d| | |];
      [rewrite body_same; reflexivity|reflexivity..].
  - rewrite P, Q. destruct (negb (j =? 1)); [left; reflexivity|].
    destruct (_ || _ || _); right; [reflexivity|]. unfold exec_core. rewrite H. reflexivity.
Qed.

(** ** Every verdict is a decision *)

Lemma blocked_by p x st : skip_leading_empty p = true -> spec p x = OReject st ->
  impossible x /\ forall rest, x = CR :: LF :: rest -> impossible rest.
Proof.
  intros K E.
  assert (B : forall y q r c, ~ FramedRequest p (x ++ y) q r c).
  { intros y q r c F. destruct (forget_content _ _ _ _ _ F) as (a & b & R).
    destruct (spec_complete _ _ _ _ _ R) as (? & ? & G & _).
    rewrite (spec_prefix_reject _ _ y _ E) in G. discriminate. }
  split.
  - intros (y & q & r & c & F). apply (B y q r c).
    eapply request_mono; [apply profile_le_strict|exact F].
  - intros rest -> (y & q & r & c & F). apply (B y q r c).
    apply (request_mono _ _ _ _ _ _ (profile_le_strict p)) in F.
    remember (rest ++ y) as z eqn:Z.
    destruct F as [z m t v n fs d b tr r f c H V T O C D P].
    refine (ReadRequest _ _ _ _ _ _ _ _ _ _ _ _ _ _ V T O C D P).
    apply (H_skip_empty p _ z); [exact K| |exact H]. rewrite Z.
    unfold pline, line, next_line. cbn [List.app split_lf].
    change (byte_eqb CR LF) with false. change (byte_eqb LF LF) with true.
    cbn. destruct (bare_cr_start p); reflexivity.
Qed.

Theorem refuse_decided lim lv e x st : server_says reader e x = SRefuse (Some st) ->
  decision lim lv e x (SRefuse (Some st)).
Proof.
  intros E. pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as S. rewrite E in S.
  assert (I : In st [400;501;505]).
  { destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-. exact I. }
  destruct (spec reader x) as [q r c|s|] eqn:D.
  - unfold server_says in E. rewrite D in E. discriminate.
  - unfold server_says in E. rewrite D in E. injection E as ->.
    destruct (blocked_by reader x st eq_refl D) as [B A].
    destruct (named_met _ _ _ _ _ S) as (_ & _ & U & C & _).
    assert (L : ~ limit st) by (destruct I as [<-|[<-|[<-|[]]]]; unfold limit; intuition discriminate).
    assert (M : Only400 x -> st = 400).
    { intros O. destruct (only_400 _ _ _ _ _ O S) as [Z|(z & Z & W & _)]; [congruence|].
      injection Z as <-. contradiction. }
    apply Reject. split.
    + destruct I as [<-|[<-|[<-|[]]]].
      * left. auto.
      * destruct (C eq_refl) as [K|K]; [left|right; right; right; right; left; auto].
        split; [auto|]. split; [exact B|]. intros X. apply M. now left.
      * left. split; [auto|]. split; [exact B|]. intros X. apply M. now left.
    + split; [contradiction|]. split; [auto|]. split; [intros ->; destruct I as [I|[I|[I|[]]]]; discriminate|].
      intros _ rest R. left. eauto.
  - unfold server_says in E. rewrite D in E.
    assert (N : spec lenient_req x = ONeedMore) by (destruct (reader_spec x); congruence).
    destruct (need_more x N) as [G _]. destruct e; [discriminate|..];
      destruct (blank x) eqn:Z; try discriminate; injection E as <-;
      (apply Incomplete; [discriminate|exact G|apply blank_begun; exact Z|auto|reflexivity]).
Qed.

Theorem verdict_decided lim lv e x :
  match server_says reader e x with
  | SRead q r c => HFIngress.compatible q -> decision lim lv e x (SRead q r c)
  | v => decision lim lv e x v
  end.
Proof.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as S.
  destruct (server_says reader e x) as [q r c|[st|]| |] eqn:E.
  - intros C. apply Read, (common _ _ _ _ _ C). inversion S; assumption.
  - now apply refuse_decided.
  - destruct (says_status _ _ _ _ E) as (? & ? & _). discriminate.
  - unfold server_says in E. destruct (spec reader x) eqn:D; try discriminate.
    destruct e; [|destruct (blank x); discriminate..].
    apply Wait; [reflexivity|]. apply need_more. destruct (reader_spec x); congruence.
  - inversion S; subst. now apply Idle.
Qed.

(** ** The field lines of an accepted request

    [HFIngressLines.lines_checked] asks for 400 where whitespace precedes
    a colon, and for the same unfolded values where a line was folded.
    An accepted request has neither. *)

Lemma no_fold cur first x fs d : Fields reader PFields cur first x fs d ->
  forall n, let es := scan lenient_req n (match cur with Some _ => true | None => negb first end) x in
  (first = false -> cur <> None) -> ~ In ColonGap es /\ ~ folded es.
Proof.
  intros H. induction H as [cur first x d o L _|cur first x x1 n r o fs d L M _ F IH|
      cur first x x1 n w r o fs d W|x x1 b c fs d _ L B F IH|first x x1 n r b c k fs d W];
    try discriminate; intros [|f] es Q; subst es; try (cbn; split; [tauto|intros [? []]]).
  - cbn [scan]. change (pline lenient_req PFields x) with (pline reader PFields x). rewrite L.
    cbn. split; [tauto|intros [? []]].
  - cbn [scan]. change (pline lenient_req PFields x) with (pline reader PFields x). rewrite L.
    destruct n as [|b n]; [exfalso; eapply not_nullable_nonempty; [exact token_nn|exact M|reflexivity]|].
    pose proof (alpha_ok_sound _ _ _ token_not_sp_htab M) as A.
    pose proof (alpha_ok_sound _ _ _ token_not_colon M) as C.
    inversion A as [|? ? B _]; subst. unfold not_sp_htab in B. apply negb_true_iff in B.
    cbn [app]. rewrite B. change (b :: n ++ COLON :: r) with ((b :: n) ++ COLON :: r).
    rewrite split_first_app.
    + assert (G : ws_name_ok (b :: n) = false).
      { unfold ws_name_ok. rewrite <- (app_nil_r (b :: n)) at 1 2. rewrite (rtrim_app_ws (b :: n) [] A eq_refl).
        rewrite skipn_all. cbn. now rewrite !andb_false_r. }
      rewrite G. pose proof M as M'. apply matchb_spec in M'. rewrite M'.
      destruct (IH f ltac:(discriminate)) as [X Y]. cbn in X, Y. split.
      * intros [Z|Z]; [discriminate|contradiction].
      * intros [z [Z|Z]]; [discriminate|]. apply Y. exists z. exact Z.
    + intro I. eapply Forall_forall in C; [|exact I]. unfold not_colon in C.
      rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in C. discriminate.
  - cbn [scan]. change (pline lenient_req PFields x) with (pline reader PFields x). rewrite L, B.
    cbn [negb]. change (consume_ws_lines lenient_req) with true. exact (IH f ltac:(discriminate)).
Qed.

Lemma head_scan x rl fs d : Head reader x rl fs d ->
  exists y, ReqStart reader x rl y /\ Fields reader PFields None true y fs d.
Proof.
  induction 1 as [x x1 rl fs d K L _ (y & S & F)|x c x1 rl fs d L R F].
  - exists y. split; [eapply RS_skip; eassumption|exact F].
  - exists x1. split; [eapply RS_line; eassumption|exact F].
Qed.

Theorem plain_lines x q r c : Req reader x q r c ->
  ~ In ColonGap (events lenient_req x) /\ ~ folded (events lenient_req x).
Proof.
  intros R. destruct R as [x m t j v fs d b tr r f c H V _ _ _ _ _]. subst j.
  destruct (head_scan _ _ _ _ H) as (y & S & F).
  unfold events. assert (S' : ReqStart lenient_req x (m,t,(1,v)) y).
  { eapply ReqStart_mono; [apply (profile_le_lenient_req reader eq_refl)|exact S]. }
  rewrite (proj2 (start_ok _ _ _ _ _ (Nat.lt_succ_diag_r _)) S').
  exact (no_fold _ _ _ _ _ F _ ltac:(discriminate)).
Qed.

Theorem read_checked_lines declines lim lv e x q r c :
  server_says reader e x = SRead q r c -> HFIngress.compatible q ->
  lines_checked lenient_req declines lim lv e x (SRead q r c).
Proof.
  intros E C. unfold server_says in E. destruct (spec reader x) as [a b k| |] eqn:D;
    [|discriminate|destruct e; [discriminate|destruct (blank x); discriminate..]].
  injection E as -> -> ->.
  pose proof (spec_sound reader x eq_refl) as S. rewrite D in S.
  assert (R : Req reader x q r c) by (exact (spec_accept _ _ _ _ _ D)).
  destruct (plain_lines _ _ _ _ R) as [G F].
  apply (unchanged _ _ _ _ _ _ _ G F), HFIngressChecked.read, (common _ _ _ _ _ C).
  exact (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ R).
Qed.
