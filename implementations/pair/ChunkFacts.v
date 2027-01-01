(** * DELTA-D1-B (file ChunkFacts): what a state says of a body, at each of the
      four places where it is

    A body is at four places, and each has its own record in the state of
    [ChunkWorld]:
    - the client has sent it: its events [w_ev], and the octets [c_out] that it
      has given to its kernel;
    - nginx has read and decoded it: the phase and the octets of the request
      object, or the life when the body is there whole;
    - nginx has written the request for the origin: the attempt [u_att] of a
      connection, and how much of its text is on it ([u_wire]);
    - the origin has read it: a life of its own on that connection.
    No one of them is taken from another.  That they fit together is found:

    - [client_read] (D1-11, D1-16): request [i] that nginx has read whole of
      client [k] is request [i] that this client began, at the same place on
      its connection, and the content that nginx has is the one of that
      message, whatever its framing was;
    - [sendable_told]: so the one condition of [Sendable] that is open is one
      of the clients' messages;
    - [proxy_wrote] (D1-12, D1-13, D1-14): the text that nginx writes for it
      has no Transfer-Encoding and no trailer field, and its body is that
      content;
    - [origin_read], [one_body] (D1-16): request [j] that the origin has read
      on connection [c] is attempt [j] there, and from there back to client,
      request and message;
    - [origin_has], [mid_open] (D2-04, D2-06): what of these does not rest on
      the client, for [ChunkWorld.Basic_o];
    - [mid_body] (D1-11, D1-15): while nginx reads a body in chunks, at any
      moment: what it has decoded, where the message begins on the connection,
      that no server connection was lent for it and no octet of it was
      written, and that an answer to it, if there is one, is nginx's own;
    - [each_octet_c] (D1-19): each octet that nginx gave a client was put there
      by one step, which says where it is from; a step in chunks gives none;
    - [moment_body] (D1-18, D1-19): that is read from this state alone, and it
      is there for each front part of an execution.
    The last three do not ask for [Sendable].  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyChunk.
From IVLife Require NgxJoint.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree.
From IVLife Require Import SentText.
From DMJoint Require NoChunk ChunkPass ChunkReads.
From IVPair Require TakenFrom.
From IVPair Require Import ClientRun PoolView PoolMade PoolLoans PoolWorld PoolLinked RefuseWorld RefuseFacts PoolChunk ChunkWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Module RC := DMJoint.ChunkReads.
Module NT := DMNginx.NgxContent.

(** ** Where the request at hand begins *)
Lemma reading_place cd s o os qs z : Contracts cd -> NB.client_run cd s -> Forall2 (fun o a => exists c, Text o a c) os qs -> zs (concat os) = D.s_got s ++ z -> D.s_cur s = Some o -> D.o_left o = true ->
  let i := length (D.s_lives s) in i <= length os /\ exists r, D.s_got s = zs (concat (firstn i os)) ++ r /\ (r <> [] -> exists u, nth_error os i = Some u).
Proof.
  intros Ct R Os Ew Eo Lo i. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  pose proof (RC.chain_run V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm s R) as L. unfold RC.Line in L.
  assert (Cp : exists P r, RC.Chained V Call Disp PCall KR K0 (D.s_got s) (D.s_lives s) P /\ D.s_got s = P ++ r).
  { destruct L as [X|x P X|o1 P Q Lf C (K & R0 & q & d & _ & _ & _ & _ & T & _)|o1 P Q Lf|o1 ls0 l0 P Q Lf]; try congruence. exists P, (R0 ++ d). auto. }
  destruct Cp as (P & r & C & T). destruct (RC.chained_places on V Call Disp PCall KR CS K0 os qs Os _ _ _ C z Ew) as (Le & EP & _). split; [exact Le|]. exists r. split; [rewrite T at 1; rewrite EP; reflexivity|].
  intros Nr. destruct (nth_error os i) as [u|] eqn:E; [eauto|exfalso]. apply nth_error_None in E. rewrite T, EP, firstn_all2, <- app_assoc in Ew by exact E. symmetry in Ew. rewrite <- (app_nil_r (zs (concat os))) in Ew at 2. apply app_inv_head in Ew. apply app_eq_nil in Ew as (Ew & _). contradiction.
Qed.

Section WORLD.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Local Abbreviation side w k := (q_n (m_cl (w_px w) k)).
Local Abbreviation con w c := (nth_error (m_cs (w_px w)) c).
Local Abbreviation Basic := (Basic_c cd1 cd2 hostv).
Local Abbreviation Open_ := (Basic_o cd1 cd2 hostv).
(** Request [i] that client [k] has begun, with its text and where it lies. *)
Definition Began (w : world) (k i : nat) (x : request * bytes * nat) : Prop := nth_error (starts_of (w_ev w k)) i = Some x.

(** ** What nginx has read of a client *)
Lemma its_texts w k : Basic w -> Forall2 (fun o a => exists c, Text o a c) (map text_at (starts_of (w_ev w k))) (map asked_at (starts_of (w_ev w k))).
Proof. intros B. induction (ow_text _ _ (bc_own _ _ _ _ B k)) as [|x l (cl & H) _ IH]; cbn; constructor; [exists cl; exact (IVLife.SentText.TxStrict _ _ _ H)|exact IH]. Qed.
Lemma its_line w k : Basic w -> exists z, zs (concat (map text_at (starts_of (w_ev w k)))) = D.s_got (side w k) ++ z.
Proof.
  intros B. rewrite (ow_line _ _ (bc_own _ _ _ _ B k)). destruct (bc_up _ _ _ _ B k) as (z & Ez). exists (z ++ zs (c_left (w_cl w k))). unfold ReqLineStep.zs at 1. rewrite map_app. change (octz (c_out (w_cl w k)) ++ zs (c_left (w_cl w k)) = D.s_got (side w k) ++ z ++ zs (c_left (w_cl w k))). rewrite Ez, <- app_assoc. reflexivity.
Qed.
Lemma its_place w k i x : Basic w -> Began w k i x -> snd x = length (concat (firstn i (map text_at (starts_of (w_ev w k))))).
Proof. intros B E. rewrite (ow_place _ _ (bc_own _ _ _ _ B k) _ _ E), firstn_map. reflexivity. Qed.
Theorem client_read w k i l : Basic w -> nth_error (D.s_lives (side w k)) i = Some l -> exists x, Began w k i x /\ D.whole (D.l_end l) /\
  RC.IsMessage (D.cd_mem cd1) l (snd x) (text_at x) (asked_at x) /\ snd x + length (text_at x) <= length (D.s_got (side w k)) /\ CP.body_held l = req_body (asked_at x).
Proof.
  intros B El. destruct (its_line w k B) as (z & Ew). pose proof (its_texts w k B) as Os. pose proof (all_side _ _ _ (bc_px _ _ _ _ B) k) as R.
  pose proof (CP.whole_of_texts _ _ _ _ _ Ct1 R Os Ew l (nth_error_In _ _ El)) as Wh. destruct (CP.places_of _ _ _ _ _ Ct1 R Os Ew i l El Wh) as (u & a & Eu & Ea & Im & Le).
  rewrite nth_error_map in Eu, Ea. destruct (nth_error (starts_of (w_ev w k)) i) as [x|] eqn:Ex; [|discriminate Eu]. injection Eu as <-. injection Ea as <-.
  change (RC.behind (map text_at (starts_of (w_ev w k))) i) with (length (concat (firstn i (map text_at (starts_of (w_ev w k)))))) in *. rewrite <- (its_place w k i x B Ex) in Im, Le.
  exists x. split; [exact Ex|]. split; [exact Wh|]. split; [exact Im|]. split; [exact Le|]. destruct Im as [_ _ (d & Hd & Cd)]. destruct Wh as (W & p & y & Ey).
  rewrite <- (NgxHF.co_body _ _ Cd), (CP.held_out _ _ Hd _ _ _ Ey). unfold CP.body_held. f_equal. exact (proj1 (proj2 (Y.life_content _ _ l (life_obj l) W p y R (nth_error_In _ _ El) eq_refl eq_refl Ey))).
Qed.
(** What [Sendable] asks is so, when no message of a client has a content as
    long as the limit of an [off_t] (DELTA-O41). *)
Theorem sendable_told w : DMJoint.ReqMade.HostOk hostv -> Basic w -> (forall k i x, Began w k i x -> (Z.of_nat (length (req_body (asked_at x))) < 2 ^ 63)%Z) -> Sendable hostv (w_px w).
Proof.
  intros Ho B Sm. apply (sendable_sized cd1 cd2 hostv Ct1 w Ho B). intros c u j a k l E A W L _. destruct (client_read w k _ l B L) as (x & Ex & _ & _ & _ & Bl). pose proof (Sm _ _ _ Ex) as Q. rewrite <- Bl in Q. unfold CP.body_held, zoct in Q. rewrite length_map in Q. exact Q.
Qed.

(** ** What nginx has written *)
(** Attempt [j] on connection [c] was made for request [i] of client [k]. *)
Definition Attempt (w : world) (c j : nat) (a : X.att) (k : nat) : Prop := exists u, con w c = Some u /\ nth_error (X.u_att u) j = Some a /\ nth_error (m_who (w_px w) c) j = Some k.
Theorem proxy_wrote w c j a k : Basic w -> Sendable hostv (w_px w) -> Attempt w c j a k -> exists l x q cl, nth_error (D.s_lives (side w k)) (X.a_no a) = Some l /\ Began w k (X.a_no a) x /\
  Text (X.a_text a) q cl /\ NoChunk.Unchunked q /\ req_body q = req_body (asked_at x) /\ req_trailers q = [].
Proof.
  intros B Do (u & Eu & Ea & Wh). destruct (side_made_at _ _ _ Ct1 Nh w c u j a k B Do Eu Ea Wh) as (q & l & Mq & El & Bq & Tq & _). destruct (client_read w k _ l B El) as (x & Ex & _ & _ & _ & Bl).
  destruct Mq as [Mm (cl & Tx)]. exists l, x, q, cl. do 3 (split; [assumption|]). split; [exact (NoChunk.made_plain hostv _ a q (mkMadeOf _ _ _ _ Mm (ex_intro _ cl Tx)))|]. split; [congruence|exact Tq].
Qed.
(** The pool knows each attempt, and how much of its text is written. *)
Lemma attempt_known w c u j a : Open_ w -> con w c = Some u -> nth_error (X.u_att u) j = Some a -> exists k, Attempt w c j a k.
Proof. intros B Eu Ea. destruct (body_asked _ _ _ _ _ _ _ (bo_px _ _ _ _ B) Eu Ea) as (k & Wh & _). exists k, u. auto. Qed.

(** ** What an origin has read *)
Lemma nth_pair {A B : Type} (P : A -> B -> Prop) l m n a b : Forall2 P l m -> nth_error l n = Some a -> nth_error m n = Some b -> P a b.
Proof. intros F. revert n. induction F as [|x y l m H _ IH]; intros [|n] Ea Eb; try discriminate Ea; cbn in *; [congruence|exact (IH n Ea Eb)]. Qed.
(** Of the origin and the proxy alone, whatever was sent to the proxy
    (D2-04): request [j] that the origin has read whole on a connection is
    attempt [j] there, from its first octet to its last, and its body is the
    content that the proxy has of the request that it was made for. *)
Theorem origin_has w c j lo : Open_ w -> Sendable hostv (w_px w) -> nth_error (D.s_lives (w_or w c)) j = Some lo -> exists a k l d, Attempt w c j a k /\ nth_error (D.s_lives (side w k)) (X.a_no a) = Some l /\
  D.whole (D.l_end lo) /\ first_of cd2 lo = X.a_beg a /\ end_of cd2 lo = X.a_beg a + length (X.a_text a) /\ NgxJoint.Held (D.l_end lo) d /\ req_body d = CP.body_held l /\ req_trailers d = [].
Proof.
  intros B Do El. pose proof (body_sends _ _ _ Ct1 Nh w c B Do) as [(qs & Fq) Bg (z & Ew) _]. pose proof (texts_read _ _ _ Fq) as Os. pose proof (NB.body_client_run _ _ (bo_or _ _ _ _ B c)) as R2.
  pose proof (CP.whole_of_texts _ _ _ _ _ Ct2 R2 Os Ew lo (nth_error_In _ _ El)) as Wh. destruct (CP.places_of _ _ _ _ _ Ct2 R2 Os Ew j lo El Wh) as (t & q & Et & Eq & [I1 I2 (d & Hd & Cd)] & _).
  destruct (con w c) as [u|] eqn:Eu; [|unfold asked, twin in Et; cbn [X.p_cs] in Et; rewrite Eu in Et; destruct j; discriminate Et]. pose proof (twin_asked _ _ _ Eu) as As.
  rewrite nth_error_map in Et. destruct (nth_error (asked (twin (w_px w) c)) j) as [b|] eqn:Eb; [|discriminate Et]. injection Et as <-. pose proof (Bg _ _ Eb) as Bb. pose proof Eb as Eb1. rewrite As, renum_nth in Eb1. destruct (nth_error (X.u_att u) j) as [a|] eqn:Ea; [|discriminate Eb1]. injection Eb1 as <-. cbn [X.a_beg X.a_text] in *.
  destruct (attempt_known w c u j a B Eu Ea) as (k & At). pose proof At as (u1 & Eu1 & _ & Wk). assert (u1 = u) as -> by congruence.
  destruct (side_made_at _ _ _ Ct1 Nh w c u j a k B Do Eu Ea Wk) as (q1 & l & Mq & L & Bq & _ & _).
  assert (Rq : forall c u j a, con w c = Some u -> nth_error (X.u_att u) j = Some a -> exists k, nth_error (m_who (w_px w) c) j = Some k /\ XF.Asked (zs hostv) (side w k) (X.a_no a) (X.a_text a)) by (intros c0 u0 j0 a0; exact (body_asked _ _ _ _ _ _ _ (bo_px _ _ _ _ B))).
  pose proof (proj2 (twin_made_by hostv (w_px w) Rq c u j a k q Eu Ea Wk) (nth_pair _ _ _ _ _ _ Fq Eb Eq)) as Mq'.
  assert (Bd : req_body q = CP.body_held l) by (destruct Mq' as [(k' & m1 & t1 & fs1 & lo1 & Ek' & _ & _ & _ & _ & ->) _]; cbn [as_one X.p_n] in Ek'; rewrite L in Ek'; injection Ek' as <-; reflexivity).
  exists a, k, l, d. split; [exact At|]. split; [exact L|]. split; [exact Wh|]. change (RC.behind (map X.a_text (asked (twin (w_px w) c))) j) with (length (concat (firstn j (map X.a_text (asked (twin (w_px w) c)))))) in *.
  assert (Be : X.a_beg a = length (concat (firstn j (map X.a_text (asked (twin (w_px w) c)))))) by exact Bb. rewrite <- Be in I1, I2.
  split; [unfold first_of; rewrite I1; lia|]. split; [unfold end_of; rewrite I2; lia|]. split; [exact Hd|]. split; [rewrite (NgxHF.co_body _ _ Cd); exact Bd|]. destruct Hd as (w0 & r & o & z1 & _ & ->). reflexivity.
Qed.
Theorem origin_read w c j lo : Basic w -> Sendable hostv (w_px w) -> nth_error (D.s_lives (w_or w c)) j = Some lo -> exists a k l x d, Attempt w c j a k /\ nth_error (D.s_lives (side w k)) (X.a_no a) = Some l /\ Began w k (X.a_no a) x /\
  D.whole (D.l_end lo) /\ first_of cd2 lo = X.a_beg a /\ end_of cd2 lo = X.a_beg a + length (X.a_text a) /\ NgxJoint.Held (D.l_end lo) d /\ req_body d = req_body (asked_at x) /\ req_trailers d = [].
Proof.
  intros B Do El. destruct (origin_has w c j lo B Do El) as (a & k & l & d & At & L & Wh & Be & En & Hd & Bd & Td). destruct (client_read w k _ l B L) as (x & Ex & _ & _ & _ & Bl).
  exists a, k, l, x, d. do 7 (split; [assumption|]). split; [congruence|exact Td].
Qed.
(** From the origin back to the loan: whose request it is. *)
Corollary one_body w L c j lo : Basic w -> Sendable hostv (w_px w) -> blrun cd1 (zs hostv) (w_px w) L -> nth_error (D.s_lives (w_or w c)) j = Some lo ->
  exists k i x d, nth_error (loans c L) j = Some (k, i) /\ Began w k i x /\ NgxJoint.Held (D.l_end lo) d /\ req_body d = req_body (asked_at x) /\ req_trailers d = [].
Proof.
  intros B Do RL El. destruct (origin_read w c j lo B Do El) as (a & k & l & x & d & (u & Eu & Ea & Wk) & _ & Ex & _ & _ & _ & Hd & Bd & Td). exists k, (X.a_no a), x, d.
  split; [|auto]. apply (body_loan _ _ _ _ _ _ _ _ RL). split; [exact Wk|]. eauto.
Qed.

(** ** In the middle of a body *)
(** nginx is in a chunked body of client [k]. *)
Definition In_body (w : world) (k : nat) (at0 : cst) (c : BSC.kcfg) : Prop := exists o, D.s_cur (side w k) = Some o /\ D.o_hand o = true /\ D.o_left o = true /\ D.o_at o = Some at0 /\ c_ph (D.o_c o) = PChunk c.
(** What of it does not rest on the client (D2-06). *)
Theorem mid_open w k at0 c : Open_ w -> In_body w k at0 c -> let i := length (D.s_lives (side w k)) in
  (NC.chunked at0 = true /\ (0 <= D.stands at0 <= NT.stands_k c)%Z /\ BSC.k_out c = NT.ContentBytes NT.d0 (BSC.k_w c) (D.stands at0) (NT.stands_k c)) /\
  Unlent (w_px w) k i /\
  (forall n e y, nth_error (D.s_resp (side w k)) n = Some e -> D.e_final e = true -> i <= D.e_no e -> made_by w k n y -> y = Self).
Proof.
  intros B (o & Eo & Ho & Lo & Ao & Po) i. pose proof (bo_px _ _ _ _ B) as R. destruct (body_side _ _ _ k R) as (_ & Bf & _ & _). split; [|split; [exact (reading_unlent _ _ _ _ R)|]].
  - destruct (NC.bo_late _ Bf _ Eo Ho) as (a1 & E1 & F & _). assert (a1 = at0) as -> by congruence. destruct F as [v P0 Q|c1 Ch P1 Rd|W p x _ P1|e _ P1|l _ P1|W p x _ P1]; try congruence. assert (c1 = c) as -> by congruence. split; [exact Ch|]. split; [exact (NT.re_from _ _ Rd)|exact (NT.re_out _ _ Rd)].
  - intros n e y En Fe Ne M. refine (made_one_c _ _ _ _ _ _ _ _ B M _). exact (unread_own _ _ _ _ _ _ R En Fe Ne).
Qed.
Theorem mid_body w k at0 c : Basic w -> In_body w k at0 c -> let i := length (D.s_lives (side w k)) in
  (* what is decoded, and from which places *)
  (NC.chunked at0 = true /\ (0 <= D.stands at0 <= NT.stands_k c)%Z /\ BSC.k_out c = NT.ContentBytes NT.d0 (BSC.k_w c) (D.stands at0) (NT.stands_k c)) /\
  (* which request of the client it is, and where it begins *)
  (i <= length (starts_of (w_ev w k)) /\ exists r, D.s_got (side w k) = zs (concat (firstn i (map text_at (starts_of (w_ev w k))))) ++ r /\ (r <> [] -> exists x, Began w k i x /\ snd x + length r = length (D.s_got (side w k)))) /\
  (* nothing was lent or written for it *)
  Unlent (w_px w) k i /\
  (* an answer to it can only be nginx's own *)
  (forall n e y, nth_error (D.s_resp (side w k)) n = Some e -> D.e_final e = true -> i <= D.e_no e -> made_by w k n y -> y = Self).
Proof.
  intros B I i. destruct (mid_open w k at0 c B I) as (M1 & M3 & M4). split; [exact M1|]. split; [|split; [exact M3|exact M4]]. destruct I as (o & Eo & _ & Lo & _ & _).
  pose proof (all_side _ _ _ (bc_px _ _ _ _ B) k) as Rc. destruct (its_line w k B) as (z & Ew). destruct (reading_place cd1 _ o _ _ z Ct1 Rc (its_texts w k B) Ew Eo Lo) as (Le & r & Er & Nx). rewrite length_map in Le. split; [exact Le|]. exists r. split; [exact Er|].
  intros Nr. destruct (Nx Nr) as (u & Eu). fold i in Eu. rewrite nth_error_map in Eu. destruct (nth_error (starts_of (w_ev w k)) i) as [x|] eqn:Ex; [|discriminate Eu]. exists x. split; [exact Ex|]. rewrite Er, length_app, (its_place w k i x B Ex). unfold ReqLineStep.zs. rewrite length_map. reflexivity.
Qed.
(** ** What nginx writes to a client while there are chunks (D1-19)
    The account of each octet is that of DELTA-D1-A: a step in chunks writes
    none. *)
Local Abbreviation octets w k := (NgxFacts.texts (D.s_resp (side w k))).
Lemma step_gives w w' k : pstep_any cd1 cd2 hostv w w' -> exists c b t, gives cd1 (zs hostv) (as_one (w_px w) k) (as_one (w_px w') k) c b t.
Proof.
  intros S. assert (Same : forall p p' : X.pst, NgxFacts.texts (D.s_resp (X.p_n p')) = NgxFacts.texts (D.s_resp (X.p_n p)) -> exists c b t, gives cd1 (zs hostv) p p' c b t) by (intros p p' E; exists 0, 0, []; exact (PtNone _ _ _ _ E)).
  destruct S as [ev cl _|k0 p' W _ _ _|c u o' _ _ _]; cbn [w_px]; try (apply Same; reflexivity). destruct (Nat.eq_dec k k0) as [->|Ne]; [|apply Same; unfold as_one; cbn [X.p_n]; rewrite after_off by exact Ne; reflexivity].
  replace (as_one (after (w_px w) k0 p') k0) with p' by (unfold as_one; rewrite after_at; now destruct p'). destruct W as [W _|n' C ->]; [exact (gives_all _ _ _ _ W)|]. apply Same. cbn [X.p_n as_one]. destruct (NB.chunk_still _ _ _ C) as (_ & _ & -> & _). reflexivity.
Qed.
Theorem each_octet_any h M k p : phist_any cd1 cd2 hostv h M -> p < length (octets (h M) k) -> exists n c b y f, n < M /\ Put_at cd1 hostv h n k p c b y f /\ nth_error (octets (h M) k) p = Some y.
Proof.
  intros H. assert (Go : forall m, m <= M -> p < length (octets (h m) k) -> exists n c b y f, n < m /\ Put_at cd1 hostv h n k p c b y f /\ nth_error (octets (h m) k) p = Some y); [|exact (Go M (le_n M))].
  induction m as [|m IH]; intros Lm Lp; [rewrite (proj1 (Hist.hi_start _ _ _ _ H)) in Lp; cbn in Lp; lia|]. destruct (step_gives _ _ k (Hist.hi_step _ _ _ _ H m Lm)) as (c & b & t & P0).
  pose proof (gives_text _ _ _ _ _ _ _ P0) as Tx. cbn [as_one X.p_n] in Tx. destruct (Nat.lt_ge_cases p (length (octets (h m) k))) as [Lt|Ge].
  { destruct (IH ltac:(lia) Lt) as (n & c0 & b0 & y & f & Ln & T & E). exists n, c0, b0, y, f. split; [lia|]. split; [exact T|]. rewrite Tx, nth_error_app1 by exact Lt. exact E. }
  rewrite Tx, length_app in Lp. unfold TakenFrom.plain in Lp. rewrite length_map in Lp. destruct (nth_error t (p - length (octets (h m) k))) as [(y & f)|] eqn:Et; [|apply nth_error_None in Et; lia].
  exists m, c, b, y, f. split; [lia|]. split; [exists t, (p - length (octets (h m) k)); split; [exact P0|]; split; [lia|exact Et]|]. rewrite Tx, nth_error_app2 by exact Ge. unfold TakenFrom.plain. rewrite nth_error_map, Et. reflexivity.
Qed.

Theorem each_octet_c cc h M k p : phist_c cc cd1 cd2 hostv h M -> p < length (octets (h M) k) -> exists n c b y f, n < M /\ Put_at cd1 hostv h n k p c b y f /\ nth_error (octets (h M) k) p = Some y.
Proof. intros H. exact (each_octet_any h M k p (phist_open _ _ _ _ _ _ H)). Qed.

(** At each moment of an execution, and from that moment alone. *)
Variable cc : nat -> ccfg.
Local Abbreviation hist := (phist_c cc cd1 cd2 hostv).
Theorem moment_body h M n k at0 c : hist h M -> n <= M -> In_body (h n) k at0 c -> hist h n /\ Unlent (w_px (h n)) k (length (D.s_lives (side (h n) k))) /\ BSC.k_out c = NT.ContentBytes NT.d0 (BSC.k_w c) (D.stands at0) (NT.stands_k c).
Proof. intros H L I. destruct (mid_body _ _ _ _ (basic_chunks _ _ _ _ _ _ _ H L) I) as ((_ & _ & O) & _ & U & _). split; [exact (front_c _ _ _ _ _ _ _ H L)|auto]. Qed.
End WORLD.
