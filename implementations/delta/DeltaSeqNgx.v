(** * IV1063, IV1066 (file DeltaSeqNgx): nginx on the server connection, with
      any number of requests, by length or chunked

    [sq_step]: the steps of [DMNginx.NgxChunk.nginx_body], each written out:
    the reader, by length and in chunks, the body that is refused, the
    discarder, the lingering close with its reads, keepalive.  One thing
    is left out, and it is an obligation: the refusal of a head (IV-O458).
    [sq_body]: so each step is one of that role, or an answer in chunks
    ([SqChunked], IV1098).  The origin counts what it sends in an [off_t]
    ([DMNginx.NgxOrigin.counted]), so HAProxy can hold each length
    ([counted_len]).

    What is known of a run, whoever writes to it:

    - [Nums]: the responses are numbered by the final ones before them, and
      the number of the request at hand goes with it, also when the response
      was given before the body was there;
    - [Shaped]: an interim response is the bare 100; a final one is the text
      of a response, with a length or in chunks ([Wtext]), for the first word of the request with its number on the
      connection.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From NginxFV Require SpecTarget SpecRequestInit SpecHandoff.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads.
From IVDelta Require Import DeltaSeqHead DeltaRespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module O := DMNginx.NgxOrigin.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation Bs := (Forall ST.isb).

(** The largest length that HAProxy holds. *)
Definition len_max : N := 18446744073709551615.
Lemma counted_len r : O.counted r -> (N.of_nat (length (O.r_body r)) <= len_max)%N.
Proof. unfold O.counted, len_max. lia. Qed.
(** The answer to a body that was refused is the error. *)
Definition For_end (s : cst) (r : O.resp) : Prop := forall e, c_ph s = PEnd e -> match e with EBody _ | EEarly _ _ => KC.body_error e (O.r_code r) /\ O.r_keep r = false | _ => True end.
Inductive sq_step (cd : D.code) (s s' : D.st) : Prop :=
| SqSide : D.side cd s s' -> sq_step cd s s'
| SqChunk : KC.chunk cd s s' -> sq_step cd s s'
| SqAnswer h b m r o : D.answer h b false s s' -> O.resp_ok r -> O.counted r -> h ++ b = O.resp_text m r ->
    D.s_cur s = Some o -> D.Meth (D.o_c o) m -> O.r_keep r = D.o_keep o -> (D.o_left o = false -> D.whole (D.o_c o)) -> For_end (D.o_c o) r -> sq_step cd s s'
| SqDrain a b : KR.Closing s -> D.s_shut s = false -> D.k_gone (D.s_ctl s) = false -> (a < b)%Z -> a = D.read_to s ->
    s' = D.N (D.s_cur s) (D.s_next s) (D.s_out s) false (D.s_got s) (D.s_wire s) (D.s_test s) (D.s_ctl s) (D.s_lives s) (D.s_resp s) (D.s_octs s ++ [D.Lost a b]) -> sq_step cd s s'
(* the same answer in chunks: the length is not known when the head is written (IV1098) *)
| SqChunked h b m r o c : D.answer h b false s s' -> O.resp_ok r -> Chk_resp m r c -> h ++ b = ngx_chk r c ->
    D.s_cur s = Some o -> D.Meth (D.o_c o) m -> O.r_keep r = D.o_keep o -> (D.o_left o = false -> D.whole (D.o_c o)) -> For_end (D.o_c o) r -> sq_step cd s s'.
Inductive sq_run (cd : D.code) : D.st -> Prop := SqR0 : sq_run cd D.s0 | SqRS s s' : sq_run cd s -> sq_step cd s s' -> sq_run cd s'.
Definition sq_origin (cd : D.code) : origin := Origin D.st (fun s => s = D.s0) (sq_step cd) D.down_port.
(** A step is one of the role, or an answer in chunks, which that role does
    not have. *)
Theorem sq_body cd s s' : sq_step cd s s' -> KC.body_step cd s s' \/ exists h b m r c, D.answer h b false s s' /\ O.resp_ok r /\ Chk_resp m r c /\ h ++ b = ngx_chk r c.
Proof.
  intros [S|S|h b m r o A Ok Lb Tx Eo Me Ke Wh Fe|a b C Sh G Lt Ea ->|h b m r o c A Ok Ck Tx _ _ _ _ _]; [left..|right; eauto 10].
  - apply KC.BOld; [apply KR.WBase, O.OSide, S|]. intros o e x Eo Ho P E F. exfalso. destruct S; cbn [D.s_resp] in E; try (apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia). apply app_inv_head in E. injection E as <-. discriminate F.
  - apply KC.BChunk, S.
  - apply KC.BOld; [apply KR.WBase; eapply O.OAnswer; try eassumption; exists o; auto|]. intros o1 e x E1 Ho P E F. rewrite Eo in E1. injection E1 as <-. specialize (Fe e P). destruct A. subst a. cbn [D.s_resp] in E. apply app_inv_head in E. injection E as <-. cbn [D.e_text].
    destruct e; try exact Logic.I; destruct Fe as (F1 & F2); exists m, r; auto.
  - apply KC.BOld; [eapply KR.WDrain; eauto|]. intros o e x _ _ _ E _. cbn in E. apply (f_equal (@length _)) in E. rewrite length_app in E. cbn in E. lia.
Qed.
(** What the role shows of its steps holds with that answer too. *)
Theorem sq_onward cd s s' : sq_step cd s s' -> NgxFacts.Onward s s'.
Proof. intros S. destruct (sq_body _ _ _ S) as [B|(h & b & m & r & c & A & _)]; [exact (KC.body_onward _ _ _ B)|exact (NgxFacts.answer_onward _ _ _ _ _ A)]. Qed.
Theorem sq_client_step cd s s' : sq_step cd s s' -> KC.client cd s s'.
Proof. intros S. destruct (sq_body _ _ _ S) as [B|(h & b & m & r & c & A & _)]; [exact (KC.body_client _ _ _ B)|exact (KC.KSame _ _ _ (KC.answer_same _ _ _ _ _ A))]. Qed.
Lemma sq_one cd s s' : sq_step cd s s' -> NgxFacts.Text s -> NgxFacts.Text s'.
Proof.
  intros [S|S|h b m r o A _ _ _ _ _ _ _ _|a b _ _ _ _ _ ->|h b m r o c A _ _ _ _ _ _ _ _] T; [exact (NgxFacts.side_text _ _ _ S T)|exact (KC.chunk_text _ _ _ S T)|exact (NgxFacts.answer_text _ _ _ _ _ A T)|exact T|exact (NgxFacts.answer_text _ _ _ _ _ A T)].
Qed.
Theorem sq_text cd s : sq_run cd s -> NgxFacts.texts (D.s_resp s) = D.s_wire s ++ NgxFacts.waits s.
Proof. intros R. enough (NgxFacts.Text s) by apply H. induction R as [|s s' _ IH S]; [exact NgxFacts.text0|exact (sq_one _ _ _ S IH)]. Qed.

(** ** The numbers *)
Definition finals (E : list D.out_ev) : nat := length (filter D.e_final E).
Lemma finals_app a b : finals (a ++ b) = finals a + finals b. Proof. unfold finals. rewrite filter_app, length_app. reflexivity. Qed.
Record Nums (s : D.st) : Prop := mkNums {
  nu_ev : forall k x, nth_error (D.s_resp s) k = Some x -> D.e_no x = finals (firstn k (D.s_resp s));
  nu_now : finals (D.s_resp s) = D.now s + match D.s_cur s with Some o => if D.o_sent o then 1 else 0 | None => 0 end;
  nu_left : forall o, D.s_cur s = Some o -> D.o_left o = false -> 0 < length (D.s_lives s) /\ D.o_hand o = true;
  nu_whole : Forall (fun l => D.whole (D.l_end l)) (D.s_lives s) }.
Lemma nums_more E (n : nat) f t u : (forall k x, nth_error E k = Some x -> D.e_no x = finals (firstn k E)) -> n = finals E -> forall k x, nth_error (E ++ [D.OutEv n f t u]) k = Some x -> D.e_no x = finals (firstn k (E ++ [D.OutEv n f t u])).
Proof.
  intros H -> k x Ex. destruct (Nat.lt_ge_cases k (length E)) as [L|L].
  - rewrite nth_error_app1 in Ex by exact L. rewrite firstn_app, (proj2 (Nat.sub_0_le k _)) by lia. cbn [firstn]. rewrite app_nil_r. exact (H _ _ Ex).
  - rewrite nth_error_app2 in Ex by exact L. destruct (k - length E) as [|j] eqn:Q; [|destruct j; discriminate Ex]. injection Ex as <-. replace k with (length E) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn D.e_no]. rewrite app_nil_r. reflexivity.
Qed.
Theorem nums_step cd s s' : sq_step cd s s' -> Nums s -> Nums s'.
Proof.
  intros S [N1 N2 N3 N4]. destruct S as [S|S|h b m r o A _ _ _ _ _ _ _ _|a b _ _ _ _ _ ->|h b m r o c A _ _ _ _ _ _ _ _].
  - destruct S; unfold D.now in *; cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand] in *;
      (split; unfold D.now; cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand] in *; try exact N1; try exact N4; try exact N2; try (intros o1 [= <-] X; cbn [D.o_left D.o_hand] in *; try exact (N3 _ eq_refl X); try discriminate X; auto); try discriminate).
    all: try (destruct (N3 _ eq_refl X) as (Z1 & Z2); cbn [D.o_hand] in Z2; first [discriminate Z2|auto]; fail).
    all: try (match type of N3 with forall o, Some ?x = Some o -> _ => pose proof (N3 _ eq_refl) as N5; cbn [D.o_left D.o_hand] in N5 end; try specialize (N5 eq_refl)).
    all: try (rewrite ?length_app in *; cbn [length] in *; lia).
    + apply nums_more; [exact N1|]. rewrite H0 in N2. lia.
    + rewrite finals_app, N2, H0. cbn. lia.
    + apply Forall_app. split; [exact N4|]. constructor; [assumption|constructor].
    + exact N3.
  - destruct S; unfold D.now in *; cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand] in *;
      (split; unfold D.now; cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand] in *; try exact N1; try exact N4; try exact N2; try (intros o1 [= <-] X; cbn [D.o_left D.o_hand] in *; try exact (N3 _ eq_refl X); try discriminate X; auto); try discriminate).
    all: try (destruct (N3 _ eq_refl X) as (Z1 & Z2); cbn [D.o_hand] in Z2; first [discriminate Z2|auto]; fail).
    all: destruct (N3 _ eq_refl eq_refl) as (Z1 & _); lia.
  - destruct A. subst a. unfold D.now in *. cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand] in *. split; unfold D.now; cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand].
    + apply nums_more; [exact N1|]. rewrite N2. lia.
    + rewrite finals_app, N2. cbn. lia.
    + intros o1 [= <-] X. cbn [D.o_left D.o_hand] in *. destruct (N3 _ eq_refl X). auto.
    + exact N4.
  - split; assumption.
  - destruct A. subst a. unfold D.now in *. cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand] in *. split; unfold D.now; cbn [D.s_cur D.s_resp D.s_lives D.o_left D.o_sent D.o_hand].
    + apply nums_more; [exact N1|]. rewrite N2. lia.
    + rewrite finals_app, N2. cbn. lia.
    + intros o1 [= <-] X. cbn [D.o_left D.o_hand] in *. destruct (N3 _ eq_refl X). auto.
    + exact N4.
Qed.
Theorem nums_run cd s : sq_run cd s -> Nums s.
Proof. induction 1 as [|s s' _ IH S]; [|exact (nums_step _ _ _ S IH)]. split; cbn; try discriminate; try reflexivity; [intros [|k] x E; discriminate E|constructor]. Qed.


(** ** What a final response is *)
Section SHAPE.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Local Abbreviation Chained := (Chained V Call Disp PCall KA K0).
Local Abbreviation Line := (Line V Call Disp PCall KA K0).
(** The octets of request [j] begin with the word [m]. *)
Definition Word (s : D.st) (j : nat) (m : bytes) : Prop :=
  j <= length (D.s_lives s) /\ exists P r, Chained (D.s_got s) (firstn j (D.s_lives s)) P /\ D.s_got s = P ++ r /\ (Bs r -> Firm r -> (exists x, r = zs (m ++ SP :: x)) /\ ~ In SP m).
Lemma word_more s s' j m : (exists y, D.s_lives s' = D.s_lives s ++ y) -> (exists d, D.s_got s' = D.s_got s ++ d) -> Word s j m -> Word s' j m.
Proof.
  intros (y & El) (d & Eg) (L & P & r & C & E & W). split; [rewrite El, length_app; lia|]. exists P, (r ++ d). rewrite El, firstn_app, (proj2 (Nat.sub_0_le j _) L). cbn [firstn]. rewrite app_nil_r, Eg.
  split; [exact (chained_more _ _ _ _ _ _ _ _ _ d C)|]. split; [rewrite E, <- app_assoc; reflexivity|]. intros B F. apply Forall_app in B as (B1 & B2). destruct (W B1 (firm_front _ _ F)) as ((x & ->) & Nsp). split; [|exact Nsp]. exists (x ++ ImplDecide.bs d).
  rewrite <- (IVNgxTarget.zs_bs d B2) at 1. unfold ReqLineStep.zs. rewrite <- map_app, <- app_assoc. reflexivity.
Qed.
Lemma chained_last T ls l P : Chained T (ls ++ [l]) P -> exists P0 K R q d W pos out y, Chained T ls P0 /\ Q.Fresh q /\ CStar Q.conf_default V Call Disp PCall KA (start_in K R q) (D.l_end l) /\
  c_ph (D.l_end l) = PEnd (EAcc W pos out) /\ W = K ++ R ++ d /\ T = P0 ++ R ++ d ++ y.
Proof.
  intros H. remember (ls ++ [l]) as l0 eqn:E. destruct H as [|ls1 P1 l1 C K R q d W pos out e y H1 E1 F S1 E2 E3 E4 E5 E6 E7]; [symmetry in E; apply app_eq_nil in E as (_ & E); discriminate E|]. apply app_inj_tail in E as (-> & ->). exists P1, K, R, q, d, W, pos, out, y. auto 10.
Qed.
Lemma word_now s o m : Line s -> Nums s -> D.s_cur s = Some o -> D.o_hand o = true -> D.Meth (D.o_c o) m -> Word s (D.now s) m.
Proof.
  intros L Nu Eo Ho Me. unfold D.now. rewrite Eo. destruct (D.o_left o) eqn:Lf.
  - split; [apply le_n|]. unfold ChunkReads.Line in L. rewrite Eo in L. destruct (lined_reading _ _ _ _ _ _ _ _ _ _ L (or_introl Lf)) as (_ & P & C & (K & R & q & d & E1 & F & S1 & E2 & E3 & E4 & A)). destruct (A Ho) as (a & _ & X1 & (h & k & X2) & X3).
    exists P, (R ++ d). rewrite firstn_all. split; [exact C|]. split; [exact E3|]. intros B Fi. destruct (method_octets V Call Disp PCall KA K R q a _ m d F X1 ltac:(rewrite X2; reflexivity) X3 E2 B Fi Me) as (x & Ex & Nsp). split; [exists x; exact Ex|exact Nsp].
  - destruct (nu_left _ Nu o Eo Lf) as (Ln & _). split; [lia|]. unfold ChunkReads.Line in L. rewrite Eo in L.
    assert (Q : exists P l ls0, Chained (D.s_got s) (D.s_lives s) P /\ D.s_lives s = ls0 ++ [l] /\ D.o_c o = D.l_end l).
    { destruct L as [X|x P X|o1 P [= <-] Lf' C Rd|o1 P [= <-] Lf' Hd C Rd|o1 ls0 l P [= <-] Lf' Hd K E C N]; try discriminate X; try congruence.
      - destruct Rd as (ls0 & l & K & R & q & E1 & E2 & _). exists P, l, ls0. auto.
      - exfalso. refine (ChunkReads.headless_not _ _ _ _ _ _ _ _ N _). pose proof (nu_whole _ Nu) as Wh. rewrite E in Wh. apply Forall_app in Wh as (_ & Wh). inversion Wh. assumption. }
    destruct Q as (P & l & ls0 & C & E1 & E2). rewrite E1 in C |- *. rewrite length_app. cbn [length]. replace (pred (length ls0 + 1)) with (length ls0) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    destruct (chained_last _ _ _ _ C) as (P0 & K & R & q & d & W & pos & out & y & C0 & F & St & E3 & E4 & E5). exists P0, ((R ++ d) ++ y). split; [exact C0|]. split; [rewrite <- app_assoc; exact E5|]. intros B Fi. apply Forall_app in B as (B1 & B2).
    rewrite E2 in Me. destruct (method_octets V Call Disp PCall KA K R q (D.l_end l) (D.l_end l) m d F St ltac:(rewrite E3; reflexivity) (CS0 _ _ _ _ _ _ _) ltac:(rewrite E3; exact E4) B1 (firm_front _ _ Fi) Me) as (x & -> & Nsp). split; [|exact Nsp].
    exists (x ++ ImplDecide.bs y). rewrite <- (IVNgxTarget.zs_bs y B2) at 1. unfold ReqLineStep.zs. rewrite <- map_app, <- app_assoc. reflexivity.
Qed.
(** Some octet of request [j] was read. *)
Definition There (s : D.st) (j : nat) : Prop := j <= length (D.s_lives s) /\ exists P r, Chained (D.s_got s) (firstn j (D.s_lives s)) P /\ D.s_got s = P ++ r /\ r <> [].
Lemma there_more s s' j : (exists y, D.s_lives s' = D.s_lives s ++ y) -> (exists d, D.s_got s' = D.s_got s ++ d) -> There s j -> There s' j.
Proof.
  intros (y & El) (d & Eg) (L & P & r & C & E & W). split; [rewrite El, length_app; lia|]. exists P, (r ++ d). rewrite El, firstn_app, (proj2 (Nat.sub_0_le j _) L). cbn [firstn]. rewrite app_nil_r, Eg.
  split; [exact (chained_more _ _ _ _ _ _ _ _ _ d C)|]. split; [rewrite E, <- app_assoc; reflexivity|]. intros X. apply app_eq_nil in X as (X & _). exact (W X).
Qed.
Lemma there_now s o : Line s -> Nums s -> D.s_cur s = Some o -> D.o_hand o = true -> There s (D.now s).
Proof.
  intros L Nu Eo Ho. unfold D.now. rewrite Eo. destruct (D.o_left o) eqn:Lf.
  - split; [apply le_n|]. unfold ChunkReads.Line in L. rewrite Eo in L. destruct (lined_reading _ _ _ _ _ _ _ _ _ _ L (or_introl Lf)) as (_ & P & C & (K & R & q & d & E1 & F & S1 & E2 & E3 & E4 & A)). destruct (A Ho) as (a & _ & X1 & (h & k & X2) & X3).
    exists P, (R ++ d). rewrite firstn_all. split; [exact C|]. split; [exact E3|]. exact (octets_some V Call Disp PCall KA K R q a _ d F X1 ltac:(rewrite X2; reflexivity) X3 E2).
  - destruct (nu_left _ Nu o Eo Lf) as (Ln & _). split; [lia|]. unfold ChunkReads.Line in L. rewrite Eo in L.
    assert (Q : exists P l ls0, Chained (D.s_got s) (D.s_lives s) P /\ D.s_lives s = ls0 ++ [l]).
    { destruct L as [X|x P X|o1 P [= <-] Lf' C Rd|o1 P [= <-] Lf' Hd C Rd|o1 ls0 l P [= <-] Lf' Hd K E C N]; try discriminate X; try congruence.
      - destruct Rd as (ls0 & l & K & R & q & E1 & E2 & _). exists P, l, ls0. auto.
      - exfalso. refine (ChunkReads.headless_not _ _ _ _ _ _ _ _ N _). pose proof (nu_whole _ Nu) as Wh. rewrite E in Wh. apply Forall_app in Wh as (_ & Wh). inversion Wh. assumption. }
    destruct Q as (P & l & ls0 & C & E1). rewrite E1 in C |- *. rewrite length_app. cbn [length]. replace (pred (length ls0 + 1)) with (length ls0) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    destruct (chained_last _ _ _ _ C) as (P0 & K & R & q & d & W & pos & out & y & C0 & F & St & E3 & E4 & E5). exists P0, ((R ++ d) ++ y). split; [exact C0|]. split; [rewrite <- app_assoc; exact E5|]. intros X. apply app_eq_nil in X as (X & _).
    exact (octets_some V Call Disp PCall KA K R q (D.l_end l) (D.l_end l) d F St ltac:(rewrite E3; reflexivity) (CS0 _ _ _ _ _ _ _) ltac:(rewrite E3; exact E4) X).
Qed.
Definition Shape (s : D.st) (x : D.out_ev) : Prop := There s (D.e_no x) /\
  if D.e_final x then exists m r, O.resp_ok r /\ Wtext m r (D.e_text x) /\ Word s (D.e_no x) m else D.e_text x = D.s100.
Lemma shape_more s s' x : (exists y, D.s_lives s' = D.s_lives s ++ y) -> (exists d, D.s_got s' = D.s_got s ++ d) -> Shape s x -> Shape s' x.
Proof. intros A B (Th & H). split; [exact (there_more _ _ _ A B Th)|]. revert H. destruct (D.e_final x); [|auto]. intros (m & r & H1 & H2 & H4). exists m, r. split; [exact H1|]. split; [exact H2|exact (word_more _ _ _ _ A B H4)]. Qed.
Lemma sq_client s : sq_run cd s -> KC.client_run cd s. Proof. induction 1 as [|s s' _ IH S]; [constructor|exact (KC.KRS _ _ _ IH (sq_client_step _ _ _ S))]. Qed.
Lemma sq_line s : sq_run cd s -> Line s.
Proof. intros R. exact (chain_run V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ (sq_client _ R)). Qed.
Theorem shaped s : sq_run cd s -> Forall (Shape s) (D.s_resp s).
Proof.
  induction 1 as [|s s' R IH S]; [constructor|]. pose proof (sq_onward _ _ _ S) as On. pose proof (sq_line _ R) as L. pose proof (nums_run _ _ R) as Nu.
  assert (Ml : exists y, D.s_lives s' = D.s_lives s ++ y) by exact (NgxFacts.on_lives _ _ On). assert (Mg : exists y, D.s_got s' = D.s_got s ++ y) by exact (NgxFacts.on_got _ _ On).
  assert (Old : Forall (Shape s') (D.s_resp s)) by (eapply Forall_impl; [|exact IH]; intros x; exact (shape_more _ _ _ Ml Mg)).
  destruct S as [S|S|h b m r o A Ok Lb Tx Eo Me Ke Wh Fe|a b _ _ _ _ _ ->|h b m r o c A Ok Ck Tx Eo Me Ke Wh Fe]; [| |  |exact Old|].
  - destruct S; try exact Old. apply Forall_app. split; [exact Old|]. constructor; [|constructor]. split; [|reflexivity]. cbn [D.e_no]. refine (there_more _ _ _ Ml Mg _). eapply there_now; [exact L|exact Nu|reflexivity|assumption].
  - destruct S; exact Old.
  - destruct A. subst a. cbn [D.s_cur D.s_resp] in *. injection Eo as <-. apply Forall_app. split; [exact Old|]. constructor; [|constructor]. split; [cbn [D.e_no]; refine (there_more _ _ _ Ml Mg _); eapply there_now; [exact L|exact Nu|reflexivity|reflexivity]|]. exists m, r. split; [exact Ok|]. split; [exact (WLen _ _ _ (counted_len _ Lb) Tx)|]. cbn [D.e_no].
    refine (word_more _ _ _ _ Ml Mg _). eapply word_now; [exact L|exact Nu|reflexivity|reflexivity|exact Me].
  - destruct A. subst a. cbn [D.s_cur D.s_resp] in *. injection Eo as <-. apply Forall_app. split; [exact Old|]. constructor; [|constructor]. split; [cbn [D.e_no]; refine (there_more _ _ _ Ml Mg _); eapply there_now; [exact L|exact Nu|reflexivity|reflexivity]|]. exists m, r. split; [exact Ok|]. split; [exact (WChk _ _ _ _ Ck Tx)|]. cbn [D.e_no].
    refine (word_more _ _ _ _ Ml Mg _). eapply word_now; [exact L|exact Nu|reflexivity|reflexivity|exact Me].
Qed.
End SHAPE.
