(** * IV771 to IV790: a body that comes later than the header section, and
      the next request

    [NgxJoint.JKeep] hands on what [ngx_http_discard_request_body] left when
    the whole body was in the buffer at the empty line
    ([SpecBodyEnd.kept_in]); it needs that nothing is read between the end
    of the header section and the end of the request (IV-O416).  Here
    octets may come in between.

    Two places of the program are kept apart (IV772): [s0], behind the
    header processing, and [s], at the end of the body.  What the program
    has between them (ngx_http_request_body.c, nginx 1.31.10):

    - [r->header_in], from [pos] to [last]: [r_hin].  The body filter is
      given it once, before any read ([RIn]);
    - a buffer for the body, from [pos] to [last]: [r_buf].  In
      [ngx_http_read_discarded_request_body] it is on the stack, in
      [ngx_http_read_client_request_body] it is [rb->buf];
    - the number of octets of the body still to come, [r_rest];
    - reads from the connection into that buffer ([RRecv]), only after
      [RIn] and only while [r_rest] is not 0; the filter on it ([RTake]).

    At the end [ngx_http_copy_pipelined_header] is called with the two
    buffers, and then [ngx_http_set_keepalive].  For these two calls there
    is a C contract already: [SpecBodyEnd.copied_ok], proved of
    [BodyModel.CopiedRun].  That the functions before them work on the two
    buffers in steps like these is read in the source: IV-O418.

    The steps say nothing of the next request.  [r_out] is what the filter
    took, [r_rd] what was read; both are records.

    - [reader_exact] (IV774, IV775): what was in the buffer and what was
      read is the octets taken and then what is left in the two buffers;
    - [reader_tight]: with the bound that the C code puts on each read, the
      left part is empty if anything was read: a read for the body never
      takes an octet of the next request;
    - [no_lag] (IV781, IV782): the state [s] is also reached by a run that
      had read the same octets before the end of the header section.  In that
      run the body is in the buffer, and the record of the handoff is one of
      [kept_ok] and [kept_in].

    No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require SpecBodyEnd SpecJoin.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** The body reader *)
Record rst := Rst { r_hin : list Z; r_went : bool; r_buf : list Z; r_rest : Z; r_out : list Z; r_rd : list Z }.
(** At the empty line: [h0] is unread in the header's buffer, [n] is
    [content_length_n]; a negative one is no body. *)
Definition rinit (h0 : list Z) (n : Z) : rst := Rst h0 false [] (Z.max 0 n) [] [].
Definition many (n : Z) (l : list Z) : nat := Nat.min (Z.to_nat n) (length l).
(** [tight]: a read asks for no more than what is still to come of the body
    ([size] and [rest] in the C code).  Without it the model has more runs. *)
Inductive rstep (tight : bool) : rst -> rst -> Prop :=
| RIn h b n o d : rstep tight (Rst h false b n o d) (Rst (skipn (many n h) h) true b (n - Z.of_nat (many n h)) (o ++ firstn (many n h) h) d)
| RRecv h b n o d x : 0 < n -> x <> [] -> (tight = true -> Z.of_nat (length (b ++ x)) <= n) -> rstep tight (Rst h true b n o d) (Rst h true (b ++ x) n o (d ++ x))
| RTake h b n o d : rstep tight (Rst h true b n o d) (Rst h true (skipn (many n b) b) (n - Z.of_nat (many n b)) (o ++ firstn (many n b) b) d).
Inductive rrun (tight : bool) (h0 : list Z) (n0 : Z) : rst -> Prop :=
| RR0 : rrun tight h0 n0 (rinit h0 n0)
| RRS r r' : rrun tight h0 n0 r -> rstep tight r r' -> rrun tight h0 n0 r'.

Lemma rrun_wide t h0 n0 r : rrun t h0 n0 r -> rrun false h0 n0 r.
Proof. induction 1 as [|r r' _ IH S]; [constructor|]. apply (RRS _ _ _ _ _ IH). destruct S; constructor; auto. discriminate. Qed.
Lemma many_all n l : 0 < n - Z.of_nat (many n l) -> many n l = length l. Proof. unfold many. lia. Qed.

Theorem reader_exact t h0 n0 r : rrun t h0 n0 r ->
  h0 ++ r_rd r = r_out r ++ r_hin r ++ r_buf r /\ Z.of_nat (length (r_out r)) = Z.max 0 n0 - r_rest r /\ 0 <= r_rest r /\
  (r_went r = false -> r_rd r = [] /\ r_buf r = []) /\ (r_rd r <> [] -> r_hin r = []) /\ (r_went r = true -> 0 < r_rest r -> r_hin r = []).
Proof.
  induction 1 as [|r r' _ (E & L & P & W & D & G) S].
  - cbn. rewrite !app_nil_r. repeat split; try lia; congruence.
  - destruct S as [h b n o d|h b n o d x N X T|h b n o d]; cbn [r_hin r_went r_buf r_rest r_out r_rd] in *.
    + destruct (W eq_refl) as (-> & ->). rewrite !app_nil_r in *. assert (M : (many n h <= length h)%nat) by (unfold many; lia). assert (Mn : Z.of_nat (many n h) <= n) by (unfold many; lia).
      split; [rewrite <- app_assoc, firstn_skipn; exact E|]. split; [rewrite length_app, length_firstn; lia|]. split; [lia|]. split; [discriminate|]. split; [congruence|].
      intros _ Q. rewrite (many_all _ _ Q). apply skipn_all.
    + pose proof (G eq_refl N) as Hh. subst h. cbn [app] in *. split; [rewrite app_assoc, E, <- app_assoc; reflexivity|]. split; [exact L|]. split; [exact P|]. split; [discriminate|]. auto.
    + assert (M : (many n b <= length b)%nat) by (unfold many; lia). assert (Mn : Z.of_nat (many n b) <= n) by (unfold many; lia).
      split; [|split; [rewrite length_app, length_firstn; lia|]; split; [lia|]; split; [discriminate|]; split; [exact D|]; intros Q R; apply (G Q); lia].
      destruct (Z.eq_dec n 0) as [->|Nz]; [unfold many; cbn; rewrite app_nil_r; exact E|]. rewrite (G eq_refl ltac:(lia)) in *. cbn [app] in *. rewrite <- app_assoc, firstn_skipn. exact E.
Qed.
Lemma tight_buf h0 n0 r : rrun true h0 n0 r -> Z.of_nat (length (r_buf r)) <= r_rest r.
Proof.
  induction 1 as [|r r' R IH S]; [cbn; lia|]. destruct S as [h b n o d|h b n o d x N X T|h b n o d]; cbn [r_hin r_went r_buf r_rest r_out r_rd] in *.
  - destruct (reader_exact _ _ _ _ R) as (_ & _ & P & W & _). cbn [r_went r_buf r_rest] in *. destruct (W eq_refl) as (_ & ->). cbn. unfold many. lia.
  - exact (T eq_refl).
  - rewrite length_skipn. unfold many. lia.
Qed.
Theorem reader_tight h0 n0 r : rrun true h0 n0 r -> r_rest r = 0 -> r_rd r <> [] -> r_hin r = [] /\ r_buf r = [].
Proof.
  intros R E D. destruct (reader_exact _ _ _ _ R) as (_ & _ & _ & _ & H & _). split; [exact (H D)|]. pose proof (tight_buf _ _ _ R) as B. rewrite E in B. destruct (r_buf r); [reflexivity|cbn in B; lia].
Qed.
(** How the body was cut into reads does not show in what is left. *)
Theorem reader_same t t' h0 n0 r r' : rrun t h0 n0 r -> rrun t' h0 n0 r' -> r_rest r = 0 -> r_rest r' = 0 -> r_rd r = r_rd r' -> r_out r = r_out r' /\ r_hin r ++ r_buf r = r_hin r' ++ r_buf r'.
Proof.
  intros R R' E E' D. destruct (reader_exact _ _ _ _ R) as (A & L & _), (reader_exact _ _ _ _ R') as (A' & L' & _). rewrite D, A' in A.
  assert (Ln : length (r_out r') = length (r_out r)) by lia.
  pose proof (f_equal (firstn (length (r_out r))) A) as X. pose proof (f_equal (skipn (length (r_out r))) A) as Y.
  rewrite <- Ln in X at 1. rewrite <- Ln in Y at 1. rewrite !firstn_app, !firstn_all, !Nat.sub_diag, !firstn_O, !app_nil_r in X. rewrite !skipn_app, !skipn_all, !Nat.sub_diag in Y. auto.
Qed.

(** What the two calls at the end of the request leave, by the record of the
    body reader (IV776).  [x] has the buffer at the empty line, [cr] the
    call of [ngx_http_copy_pipelined_header] with what came of it. *)
Definition LateHand (CR : SE.copied -> Prop) (x : SE.kept) (d : list Z) : Prop :=
  exists cr r, CR cr /\ rrun false (skipn (SE.kp_head x) (SE.kp_parsed x)) (SE.kp_body x) r /\ r_rest r = 0 /\ r_rd r = d /\
    SE.cp_unread cr = r_hin r /\ SE.cp_extra cr = r_buf r /\ SE.cp_hand cr = SE.kp_hand x.

(** ** Octets that come earlier *)
Lemma head_more b b' : forall l k m m' z k1 m1, HSC.obs m = HSC.obs m' -> HD.run false false b k l m = HD.OHDone k1 m1 -> exists m2, HD.run false false b' k (l ++ z) m' = HD.OHDone k1 m2.
Proof.
  induction l as [|c l IH]; intros k m m' z k1 m1 O R; cbn [HD.run app] in *; [discriminate R|].
  pose proof (HSC.step_obs b b' k c m m' O) as E. change NginxFV.SpecHeader.step with HD.step in *.
  destruct (HD.step false false b k c m) as [a|a|a|a], (HD.step false false b' k c m') as [a'|a'|a'|a']; cbn [HSC.robs] in E; try discriminate E; try discriminate R.
  - apply (f_equal (fun r => match r with HD.RCont m | HD.RDone m | HD.RHDone m | HD.RInval m => m end)) in E. cbv beta iota in E. exact (IH _ _ _ z _ _ E R).
  - injection R as <- _. eexists. reflexivity.
Qed.
Lemma head_place b : forall l k m k1 m1, HD.run false false b k l m = HD.OHDone k1 m1 -> k <= k1 < k + Z.of_nat (length l).
Proof.
  induction l as [|c l IH]; intros k m k1 m1 R; cbn [HD.run length] in *; [discriminate R|]. destruct (HD.step _ _ _ _ _ _); try discriminate R; [apply IH in R; lia|injection R as <- _; lia].
Qed.
Definition with_more (h : HSC.hcfg) (z : list Z) : HSC.hcfg := HSC.HC (HSC.h_w h ++ z) (HSC.h_d h) (HSC.h_p0 h) (HSC.h_pos h) (HSC.h_m h) (HSC.h_n h) (HSC.h_fs h).
Lemma more_buf h z : 0 <= HSC.h_d h <= PL.blen (HSC.h_w h) -> HSC.hbuf (with_more h z) = HSC.hbuf h ++ z.
Proof. intros D. unfold HSC.hbuf, with_more. cbn [HSC.h_w HSC.h_d]. rewrite skipn_app. replace (_ - _)%nat with 0%nat by (unfold PL.blen in D; lia). reflexivity. Qed.
Lemma call_more h k m z : 0 <= HSC.h_d h <= PL.blen (HSC.h_w h) -> head_call h = HD.OHDone k m -> (exists m', head_call (with_more h z) = HD.OHDone k m') /\ k + 1 <= PL.blen (HSC.hbuf h).
Proof.
  intros D E. unfold head_call, HD.parse in *. pose proof (head_place _ _ _ _ _ _ E) as Pl. rewrite length_skipn in Pl.
  assert (Lp : (Z.to_nat (HSC.h_pos h) < length (HSC.hbuf h))%nat) by lia. split; [|unfold PL.blen; lia].
  rewrite (more_buf h z D). cbn [with_more HSC.h_pos HSC.h_m]. rewrite skipn_app. replace (_ - _)%nat with 0%nat by lia. cbn [skipn].
  exact (head_more _ _ _ _ _ _ _ _ _ eq_refl E).
Qed.

Section Caller.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Local Abbreviation Step := (CStep C V Call Disp PCall KR).
Local Abbreviation Star := (CStar C V Call Disp PCall KR).

Lemma star_back a b : Star a b -> a = b \/ exists m, Star a m /\ Step m b.
Proof.
  induction 1 as [s|s s1 s2 X R IH]; [auto|]. right. destruct IH as [->|(m & R1 & X1)]; [exists s; split; [constructor|exact X]|]. exists m. split; [exact (CS1 _ _ _ _ _ _ _ _ _ X R1)|exact X1].
Qed.
(** The way to the end of the header section, with [z] read before its last
    call. *)
Lemma to_exit a s0 h k z : Star a s0 -> c_ph s0 = PClose h k -> (forall h0 k0, c_ph a <> PClose h0 k0 /\ c_ph a <> PPrh h0 k0) -> 0 <= HSC.h_d h <= PL.blen (HSC.h_w h) ->
  Star a (St (PClose (with_more h z) k) (c_rq s0) (c_ls s0) (c_tr s0)) /\ k + 1 <= PL.blen (HSC.hbuf h).
Proof.
  intros R E N D. destruct (star_back _ _ R) as [->|(m & R1 & X)]; [destruct (proj1 (N h k) E)|]. destruct X; cbn [c_ph c_rq c_ls c_tr] in *; try discriminate E.
  2: { exfalso. revert E. unfold body_of. destruct (_ =? 1); [discriminate|]. destruct (_ <? 0); discriminate. }
  injection E as -> ->. destruct (star_back _ _ R1) as [->|(m1 & R2 & X)]; [destruct (proj2 (N h k) eq_refl)|]. inversion X; subst.
  2: { exfalso. match goal with Q : body_of ?a ?b ?c = _ |- _ => revert Q end. unfold body_of. destruct (_ =? 1); [discriminate|]. destruct (_ <? 0); discriminate. }
  match goal with Q : head_call _ = _ |- _ => destruct (call_more _ _ _ z D Q) as ((m' & Q') & B) end. split; [|exact B].
  refine (cstar_trans _ _ _ _ _ _ _ _ _ R2 _). eapply CS1; [apply (SHead _ _ _ _ _ _ h (with_more h z)); [exact (HSC.HRead h z)|reflexivity]|].
  eapply CS1; [eapply SEmpty; exact Q'|]. apply cstar_one. eapply SPrhOk; eassumption.
Qed.

(** A body by length, to its end. *)
Lemma len_end p0 n : 0 <= p0 -> forall a s, Star a s -> accepted s -> forall c q ls tr, a = St (PLen c) q ls tr -> LenAt [] p0 n c ->
  exists W, s = St (PEnd (EAcc W (p0 + n) (PL.seg W p0 (p0 + n)))) q ls tr /\ p0 + n <= PL.blen W.
Proof.
  intros P0. induction 1 as [s|s s1 s2 X R IH]; intros (W & pos & out & A) c q ls tr -> L; [discriminate A|]. specialize (IH (ex_intro _ W (ex_intro _ pos (ex_intro _ out A)))).
  inversion X; subst.
  - exact (IH _ _ _ _ eq_refl (len_step _ _ _ _ _ P0 L ltac:(eassumption))).
  - destruct L as ((D & Pp) & _ & _ & Er & O). assert (Ep : p0 + n = BSC.l_d c + BSC.l_p c) by lia. inversion R; subst; [|exfalso; eapply end_stuck; eassumption].
    exists (BSC.l_w c). rewrite Ep, <- O. split; [reflexivity|]. unfold BSC.lbuf in Pp. rewrite blen_skip in Pp by exact D. lia.
  - inversion R; subst; [discriminate A|]. exfalso. eapply end_stuck; eassumption.
Qed.

(** From the end of the header section to the end of a request that is
    accepted. *)
Lemma body_end s0 s h k : c_ph s0 = PClose h k -> Star s0 s -> accepted s -> Q.rq_ch (c_rq s0) <> 1 -> 0 <= HSC.h_d h <= PL.blen (HSC.h_w h) -> 0 <= k + 1 <= PL.blen (HSC.hbuf h) ->
  let p0 := HSC.h_d h + (k + 1) in let n := Z.max 0 (Q.rq_cl (c_rq s0)) in
  exists W r, KR (Q.ka_of (c_rq s0)) r /\ s = St (PEnd (EAcc W (p0 + n) (PL.seg W p0 (p0 + n)))) (with_keep (c_rq s0) r) (c_ls s0) (c_tr s0 ++ [CaClose]) /\ p0 + n <= PL.blen W.
Proof.
  intros E R A N D Ek p0 n. assert (Lb : PL.blen (HSC.hbuf h) = PL.blen (HSC.h_w h) - HSC.h_d h) by (apply blen_skip; exact D).
  destruct s0 as [p q ls tr]. cbn [c_ph c_rq c_ls c_tr] in *. subst p. inversion R as [s2 E1 E2|s2 s1 s3 X R' E1 E2]; subst; [destruct A as (? & ? & ? & A); discriminate A|]. clear R. rename R' into R.
  inversion X; subst.
  - match goal with Q : KR _ ?r0 |- _ => rename Q into Kr; rename r0 into r end. revert R. unfold body_of. destruct (Z.eqb_spec (Q.rq_ch q) 1) as [Q|_]; [contradiction|]. destruct (Z.ltb_spec (Q.rq_cl q) 0) as [L|L]; intros R.
    + inversion R; subst; [|exfalso; eapply end_stuck; eassumption]. exists (HSC.h_w h), r. split; [exact Kr|]. subst n. rewrite Z.max_l by lia. rewrite Z.add_0_r. unfold PL.seg. rewrite Z.sub_diag. cbn [Z.to_nat firstn].
      split; [reflexivity|]. subst p0. lia.
    + destruct (len_end p0 n ltac:(subst p0; lia) _ _ R A _ _ _ _ eq_refl) as (W & Es & B); [|eauto 6]. subst n p0. rewrite Z.max_r by lia.
      split; [split; [exact D|exact Ek]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out]. split; [lia|]. split; [exact L|]. split; [lia|]. unfold PL.seg. rewrite Z.sub_diag. reflexivity.
  - exfalso. inversion R; subst; [destruct A as (? & ? & ? & A); discriminate A|]. eapply end_stuck; eassumption.
Qed.

(** ** The same end without the lag *)
Variables (CR : SE.copied -> Prop).
Hypothesis CRm : forall c, CR c -> SE.copied_ok c.
Definition ok_in (x : SE.kept) : Prop := SE.kept_ok x /\ SE.kept_in x.

Theorem no_lag a s0 s x d : (forall h0 k0, c_ph a <> PClose h0 k0 /\ c_ph a <> PPrh h0 k0) -> Star a s0 -> ExitAt s0 x -> Star s0 s -> accepted s ->
  got (c_ph s) = got (c_ph s0) ++ d -> LateHand CR x d ->
  exists s0' x', Star a s0' /\ (exists h k, c_ph s0' = PClose h k) /\ Star s0' s /\ ExitAt s0' x' /\ got (c_ph s) = got (c_ph s0') /\ ok_in x' /\ SE.kp_hand x' = SE.kp_hand x /\
    (* where the body ends, and what is behind it *)
    exists W pos, c_ph s = PEnd (EAcc W pos (firstn (Z.to_nat (SE.kp_body x)) (skipn (Z.to_nat (pos - Z.max 0 (SE.kp_body x))) W))) /\ skipn (Z.to_nat pos) W = SH.hd_next (SE.kp_hand x) /\ 0 <= pos <= PL.blen W.
Proof.
  intros N R0 (h & k & E & X & Nc & Cl) R1 A G (cr & r & Hc & Rr & Z0 & Dr & U1 & U2 & Hh). pose proof X as [Dd Ln Ps Lo _].
  destruct (to_exit a s0 h k d R0 E N Dd) as (R0' & Bk). destruct (body_end s0 s h k E R1 A Nc Dd ltac:(lia)) as (W & rk & Kr & -> & Bw). rewrite E in G. cbn [c_ph got] in G. subst W.
  set (n := Z.max 0 (Q.rq_cl (c_rq s0))) in *. pose proof (more_buf h d Dd) as Mb.
  assert (Lb : PL.blen (HSC.hbuf h) = PL.blen (HSC.h_w h) - HSC.h_d h) by (apply blen_skip; exact Dd).
  assert (Bn : k + 1 + n <= PL.blen (HSC.hbuf (with_more h d))) by (rewrite Mb, blen_app; rewrite blen_app in Bw; lia).
  set (s0' := St (PClose (with_more h d) k) (c_rq s0) (c_ls s0) (c_tr s0)) in *.
  pose proof (body_inside C V Call Disp PCall KR s0' (with_more h d) k rk eq_refl Nc Bn Kr) as Rb.
  assert (Es : ended (with_more h d) k rk s0' = St (PEnd (EAcc (HSC.h_w h ++ d) (HSC.h_d h + (k + 1) + n) (PL.seg (HSC.h_w h ++ d) (HSC.h_d h + (k + 1)) (HSC.h_d h + (k + 1) + n)))) (with_keep (c_rq s0) rk) (c_ls s0) (c_tr s0 ++ [CaClose])).
  { unfold ended, s0'. cbn [c_rq c_ls c_tr with_more HSC.h_w HSC.h_d]. fold n. cbv zeta. do 3 f_equal. unfold HSC.hbuf, with_more. cbn [HSC.h_w HSC.h_d]. rewrite CL.seg_skipn by lia. f_equal; lia. }
  rewrite Es in Rb. destruct (CRm cr Hc) as (Fo & Hd). rewrite Hh in Fo, Hd. rewrite U1, U2 in Fo. destruct (reader_exact _ _ _ _ Rr) as (Ex & Lo' & _). rewrite Z0, Dr, Z.sub_0_r in *.
  rewrite (SJ.exit_rest _ _ _ _ X) in Ex. rewrite Cl in Lo'. fold n in Lo'.
  assert (Le : skipn (Z.to_nat (k + 1 + n)) (HSC.hbuf h ++ d) = r_hin r ++ r_buf r).
  { replace (Z.to_nat (k + 1 + n)) with (length (r_out r) + Z.to_nat (k + 1))%nat by lia. rewrite <- skipn_skipn. rewrite (skipn_app (Z.to_nat (k + 1)) (HSC.hbuf h)). replace (Z.to_nat (k + 1) - _)%nat with 0%nat by (unfold PL.blen in *; lia).
    cbn [skipn]. rewrite Ex, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  exists s0', (SE.mkKept (HSC.hbuf (with_more h d)) (Z.to_nat (k + 1)) (Q.rq_cl (c_rq s0)) (SE.kp_hand x)).
  split; [exact R0'|]. split; [exists (with_more h d), k; reflexivity|]. split; [exact Rb|]. split; [|split; [reflexivity|]].
  - exists (with_more h d), k. split; [reflexivity|]. split; [|split; [exact Nc|reflexivity]]. split; cbn [with_more HSC.h_w HSC.h_d HSC.h_p0 SE.kp_parsed SE.kp_head]; try reflexivity; try (rewrite blen_app; pose proof (blen_pos d)); lia.
  - split; [|split; [reflexivity|]].
    + split; [split; [|exact Hd]|]; cbn [SE.kp_hand SE.kp_head SE.kp_body SE.kp_parsed]; [|unfold SE.kept_in; cbn [SE.kp_head SE.kp_body SE.kp_parsed]; unfold PL.blen in Bn; subst n; lia].
      cbn [SE.kp_hand]. rewrite Fo, Mb, <- Le. f_equal. subst n. lia.
    + do 2 eexists. cbn [c_ph]. split; [|split].
      * do 2 f_equal. unfold PL.seg. rewrite Cl. fold n. f_equal; [subst n; lia|]. f_equal. lia.
      * rewrite (proj1 Hd). unfold SE.found in Fo. rewrite Fo, <- Le, <- Mb. unfold HSC.hbuf, with_more. cbn [HSC.h_w HSC.h_d]. rewrite skipn_skipn. f_equal. subst n. lia.
      * subst n. lia.
Qed.
End Caller.
