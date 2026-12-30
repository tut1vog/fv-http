(** * IV1251, IV1252 (file WholeConn): nginx in front of nginx, a connection
      at a time

    The facts of the client, the proxy and the origin ([ClientRun.Upto_w])
    are taken to SD 2.1 one connection at a time, by [ConnSide] and
    [ConnRun].

    - [firm_down], [firm_up] (IV1251): what [ConnSide.Firm] asks is so of the
      connection of the client, and of every connection to a server.  In
      particular the end that the proxy, or the origin, holds for a request
      ([Decided]) is the end of a request that was made whole
      ([FrontEnd.end_in], [PairFacts.decided_right]);
    - [front], [rear], [front_lawful], [rear_lawful] (IV1252): the two kinds of
      connection.  [Goes_on]: a list of states each of which follows from the
      one before by a step of a client, of the proxy, of the network or of
      the origin ([ClientRun.wstep]), inside the domain
      ([ClientRun.Domain_w]).  Nothing is asked there of what was made for
      which request.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRRelay TRLink.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide ConnRun.
From IVPair Require PairInst PairCover FrontEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** An account can be told in two ways *)
Section SAME.
Variables F F' : nat -> cfact -> Prop.
Hypothesis E : forall k f, F k f <-> F' k f.
Lemma stands_same c j q : Stands F c j q <-> Stands F' c j q.
Proof. split; intros (k & z & g & fin & H); exists k, z, g, fin; apply E; exact H. Qed.
Lemma broke_same k l i a z g fin : Broke F k l i a z g fin <-> Broke F' k l i a z g fin.
Proof. unfold Broke. rewrite !E. tauto. Qed.
Lemma bare_same l : Bare F l -> Bare F' l.
Proof. intros B k i a z g fin P. apply E in P. exact (B _ _ _ _ _ _ P). Qed.
Lemma lined_same : Lined F' -> Lined F.
Proof.
  assert (E' : forall l, Bare F l -> Bare F' l) by exact bare_same. assert (E2 : forall l, Bare F' l -> Bare F l) by (intros l B k i a z g fin P; apply E in P; exact (B _ _ _ _ _ _ P)).
  intros L. constructor; intros *; rewrite ?broke_same, ?E.
  - apply (li_start _ L).
  - apply (li_apart _ L).
  - apply (li_some _ L).
  - apply (li_full _ L).
  - apply (li_broke _ L).
  - intros G. destruct (li_got _ L _ _ _ _ _ _ _ G) as [(A & B)|(z' & g' & P & Q & W & R)]; [left; auto|right]. exists z', g'. rewrite !E. auto.
  - intros B. exact (li_bare _ L _ _ _ _ _ _ _ _ _ _ _ _ _ (E' _ B)).
  - apply (li_from _ L).
  - apply (li_answer _ L).
  - intros P. destruct (li_gave _ L _ _ _ _ _ _ _ P) as (j & A). exists j. apply E. exact A.
  - intros P. destruct (li_took _ L _ _ _ _ _ _ _ P) as (j & A). exists j. apply E. exact A.
  - apply (li_paired _ L).
  - apply (li_chain _ L).
  - apply (li_written _ L).
  - apply (li_made _ L).
Qed.
Lemma firm_same c : Firm F' c -> Firm F c.
Proof.
  intros W. constructor; intros *; rewrite ?E.
  - apply (fm_ask _ _ W).
  - intros G. destruct (fm_read _ _ W _ _ _ _ _ _ G) as (z' & P & Q). exists z'. rewrite E. auto.
  - intros G. destruct (fm_bound _ _ W _ _ _ _ G) as (k' & P). exists k'. apply E. exact P.
  - intros A. destruct (fm_stands _ _ W _ _ _ A) as (q & S). exists q. apply stands_same. exact S.
  - intros G. destruct (fm_cover _ _ W _ _ _ G) as (i & a & z & g & fin & P & Q). exists i, a, z, g, fin. rewrite E. auto.
  - apply (fm_there _ _ W).
Qed.
End SAME.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation says := (Whole_says c cd1 cd2 hostv).

Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation hj := (fun k => w_j (h k)).
Local Abbreviation Hj := (wrun_joint c cd1 cd2 hostv h M H).
Local Abbreviation jo := (jo_k c cd1 cd2 hostv h M H).
Local Abbreviation dom := (do_k c cd1 cd2 hostv h M H Do).
Local Abbreviation whose := (put_whose c cd1 cd2 hostv h M H).
Lemma decided_whose k u i a z : G k (Decided (Line u ToServer) i a z) -> F k (Decided (Line u ToServer) i a z).
Proof. intros (K & [J|C]); [split; assumption|]. destruct u; destruct C. Qed.
Lemma up_put k u i a z g fin : G k (Put (Line (Up u) ToServer) i a z g fin) -> g = Complete /\ fin = true.
Proof.
  intros P. destruct (whose _ _ _ _ _ _ _ P) as [((_ & J) & _)|(X & _)]; [|discriminate X]. unfold PairFacts.jsays in J. cbn [PairFacts.says put] in J. unfold on_conn in J. replace (match u with 0 | _ => match nth_error (X.p_cs (jo_px (w_j (h k)))) u with Some v => att_at v i | None => None end end) with (match nth_error (X.p_cs (jo_px (w_j (h k)))) u with Some v => att_at v i | None => None end) in J by (destruct u; reflexivity). destruct (nth_error (X.p_cs (jo_px (w_j (h k)))) u) as [v|]; [|discriminate J]. unfold att_at in J. destruct (nth_error (X.u_att v) i); [|discriminate J]. injection J as _ _ <- <-. auto.
Qed.
Lemma ask_whole k u i a z g fin : G k (Put (Line u ToServer) i a z g fin) -> g = Complete /\ fin = true.
Proof. destruct u as [|u]; [|apply up_put]. intros P. destruct (whose _ _ _ _ _ _ _ P) as [(_ & N)|(_ & A & B & _)]; [destruct (N eq_refl)|auto]. Qed.
Lemma read_whole k u i a z g fin : G k (Got (Line u ToServer) i a z g fin) -> exists z', G k (Put (Line u ToServer) i a z' Complete true) /\ z <= z' /\ fin = true /\ (g = Complete -> z = z').
Proof.
  intros Go. destruct (got_was_put c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do _ _ _ _ _ _ _ Go) as (z' & g' & P & _ & Le & _ & Q). destruct (ask_whole _ _ _ _ _ _ _ P) as (-> & ->). exists z'. split; [exact P|]. split; [exact Le|]. split; [reflexivity|]. intros X. exact (proj2 (Q X)).
Qed.
Lemma stands_lift u j q : Stands F u j q -> Stands G u j q.
Proof. intros (k & z & g & fin & S). exists k, z, g, fin. exact (lift _ _ _ _ _ _ _ _ S). Qed.
Lemma answer_stands k u i j : G k (Answer u i j) -> exists q, Stands G u j q.
Proof.
  intros A. apply answer_whose in A. destruct (PairCover.put_answer cd1 cd2 hostv hj M k u i j A) as (a & z & g & fin & P).
  destruct (PairCover.answer_place cd1 cd2 hostv Free [] Ct1 Ct2 hj M Hj (proj1 Do) k u i a z g fin P) as (j' & q & A' & S). exists q. apply stands_lift.
  rewrite (li_answer _ (pl c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) _ _ _ _ _ _ A A'). exact S.
Qed.
(** Whatever was made of a line is of a message there. *)
Lemma cover k u w p : G k (Generated (Line u w) (S p)) -> exists i a z g fin, G k (Put (Line u w) i a z g fin) /\ a <= p < z.
Proof.
  intros (K & Q). assert (Cl : Line u w = from_client \/ Line u w <> from_client) by (destruct u, w; [left; reflexivity|right; discriminate..]). destruct Cl as [Cl|Nc].
  - injection Cl as -> ->. assert (L : p < len (c_out (w_k (h k)) ++ c_left (w_k (h k)))).
    { destruct Q as [Q|Q]; [|exact Q]. unfold PairFacts.jsays in Q. cbn [PairFacts.says gen] in Q. rewrite (jn_out _ _ _ _ (jo k K)) in Q. rewrite length_app. lia. }
    pose proof (jn_own _ _ _ _ (jo k K)) as Ow. rewrite <- (ow_line _ _ Ow) in L.
    assert (Cv : forall l, p < len (concat (map text_at l)) -> exists i x, nth_error l i = Some x /\ len (concat (firstn i (map text_at l))) <= p < len (concat (firstn i (map text_at l))) + len (text_at x)).
    { clear. intros l. revert p. induction l as [|y l IH]; intros p L; [cbn in L; lia|]. cbn in L. rewrite length_app in L. destruct (Nat.lt_ge_cases p (len (text_at y))) as [B|B]; [exists 0, y; cbn; split; [reflexivity|lia]|].
      destruct (IH (p - len (text_at y)) ltac:(lia)) as (i & x & E & R). exists (S i), x. split; [exact E|]. cbn. rewrite length_app. lia. }
    destruct (Cv _ L) as (i & x & Ei & R). rewrite firstn_map, <- (ow_place _ _ Ow _ _ Ei) in R. do 5 eexists. split; [exact (put_client c cd1 cd2 hostv h M k i x K Ei)|exact R].
  - destruct Q as [Q|Q]; [|destruct u as [|u], w; cbn [client_facts] in Q; try contradiction Q; destruct (Nc eq_refl)].
    destruct (PairCover.made_put cd1 cd2 hostv Free [] hj M Hj (proj1 Do) k (Line u w) p Nc K Q) as (i & a & z & g & fin & P & R). exists i, a, z, g, fin. split; [exact (lift _ _ _ _ _ _ _ _ P)|exact R].
Qed.
Lemma there_made k u i a z g fin p : G k (Put (Line u ToClient) i a z g fin) -> p < z -> G k (Generated (Line u ToClient) (S p)).
Proof.
  intros P L. destruct (whose _ _ _ _ _ _ _ P) as [((K & J) & _)|(X & _)]; [|discriminate X]. split; [exact K|left]. unfold PairFacts.jsays in *. cbn [PairFacts.says] in *.
  assert (R : forall s, resp_at s i = Some (a, z, g, fin) -> S p <= len (texts (D.s_resp s))) by (intros s Q; unfold resp_at in Q; destruct (nth_error (D.s_resp s) i); [|discriminate Q]; injection Q as _ <- _ _; unfold upto in L; pose proof (texts_le (D.s_resp s) (S i)); lia).
  destruct u as [|[|u]]; cbn [put gen] in *; [exact (R _ J)|exact (R _ J)|discriminate J].
Qed.
(** IV1251 *)
Theorem firm_down : Firm G Down.
Proof.
  constructor; [intros *; apply ask_whole|intros *; apply read_whole| |intros *; apply answer_stands|intros *; apply cover|intros *; apply there_made].
  intros k i a z D0. apply decided_whose in D0. destruct D0 as (K & J). destruct (its_octets _ _ _ _ (jo k K) (dom k K)) as (z0 & Oz). unfold PairFacts.jsays in J. cbn [PairFacts.says decided] in J.
  pose proof (jo k K) as Jo. destruct Jo as [Jc [Li _ _ Pl _]]. pose proof (jo k K) as Jo.
  destruct (FrontEnd.end_in cd1 (zs hostv) (jo_px (w_j (h k))) _ _ z0 i a z Ct1 (dom_proxy _ _ _ _ (dom k K)) (its_texts _ _ _ _ Jo) ltac:(rewrite Li; exact (proj2 (dom k K))) Oz J) as (u & Eu & Ea & Ez).
  rewrite nth_error_map in Eu. destruct (nth_error (starts_of (w_t (h k))) i) as [x|] eqn:Exx; [|discriminate Eu]. injection Eu as <-. rewrite firstn_map, <- (Pl _ _ Exx) in Ea. subst a z. exists k. exact (put_client c cd1 cd2 hostv h M k i x K Exx).
Qed.
Theorem firm_up u : Firm G (Up u).
Proof.
  constructor; [intros *; apply ask_whole|intros *; apply read_whole| |intros *; apply answer_stands|intros *; apply cover|intros *; apply there_made].
  intros k i a z D0. apply decided_whose in D0. destruct (PairCover.decided_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex hj M Hj (proj1 Do) k (Line (Up u) ToServer) i a z ltac:(discriminate) D0) as (fin & P). apply (lift c) in P. destruct (ask_whole _ _ _ _ _ _ _ P) as (_ & ->). exists k. exact P.
Qed.
End HISTORY.

(** ** The two kinds of connection *)
Local Abbreviation Goes_w := (Goes_on whole (wstart cd1 cd2 hostv) (wstep c cd1 cd2 hostv) Dom).
Local Abbreviation told_w := (told whole says).
(** A list of states is a history, and what was told is the same. *)
Lemma goes_hist s l : Goes_w (s :: l) -> let h := fun k => nth k (s :: l) s in whist c cd1 cd2 hostv h (len l) /\ Dom (h (len l)) /\ forall k f, told_w (s :: l) k f <-> Upto_w c cd1 cd2 hostv h (len l) k f.
Proof.
  intros [A B C] h. assert (N : forall k, k <= len l -> nth_error (s :: l) k = Some (h k)) by (intros k K; apply nth_error_nth'; cbn; lia). split; [|split].
  - split; [apply A; exact (N 0 ltac:(lia))|]. intros k K. exact (B k _ _ (N k ltac:(lia)) (N (S k) ltac:(lia))).
  - apply C. exact (nth_error_In _ _ (N _ (le_n _))).
  - intros k f. split.
    + intros (x & E & X). assert (K : k <= len l) by (assert (k < len (s :: l)) by (apply nth_error_Some; congruence); cbn in *; lia). split; [exact K|]. rewrite (N k K) in E. injection E as ->. exact X.
    + intros (K & X). exists (h k). split; [exact (N k K)|exact X].
Qed.
Lemma lined_none (F : nat -> cfact -> Prop) : (forall k f, ~ F k f) -> Lined F.
Proof. intros N. constructor; intros; exfalso; match goal with H : F _ _ |- _ => exact (N _ _ H) | H : Broke _ _ _ _ _ _ _ _ |- _ => exact (N _ _ (proj1 H)) end. Qed.
Lemma whole_lin l : Goes_w l -> Lined (told_w l).
Proof.
  destruct l as [|s l]; [intros _; apply lined_none; intros k f; apply told_none|]. intros R. destruct (goes_hist _ _ R) as (H & Do & E). exact (lined_same _ _ E (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex _ _ H Do)).
Qed.
Lemma whole_fir l u : Goes_w l -> Firm (told_w l) u.
Proof.
  destruct l as [|s l]; [intros _; apply firm_none|]. intros R. destruct (goes_hist _ _ R) as (H & Do & E). apply (firm_same _ _ E). destruct u as [|u]; [exact (firm_down _ _ H Do)|exact (firm_up _ _ H Do u)].
Qed.
Lemma whole_dask (s : whole) u j : (exists a z, says s (Put (Line u ToServer) j a z Complete true)) \/ ~ exists a z, says s (Put (Line u ToServer) j a z Complete true).
Proof.
  destruct u as [|u].
  - destruct (nth_error (starts_of (w_t s)) j) as [x|] eqn:E; [left; do 2 eexists; right; cbn; eauto 7|right]. intros (a & z & [X|X]); [discriminate X|]. cbn in X. destruct X as (_ & _ & x & Q & _). congruence.
  - assert (Q : forall a z, says s (Put (Line (Up u) ToServer) j a z Complete true) <-> on_conn (jo_px (w_j s)) u None (fun v => att_at v j) = Some (a, z, Complete, true)).
    { intros a z. split; [intros [X|X]; [|destruct X]; destruct u; exact X|intros X; left; destruct u; exact X]. }
    destruct (on_conn (jo_px (w_j s)) u None (fun v => att_at v j)) as [[[[a z] g] fin]|]; [|right; intros (a & z & X); apply Q in X; discriminate X].
    destruct g, fin; try (right; intros (a1 & z1 & X); apply Q in X; discriminate X). left. exists a, z. apply Q. reflexivity.
Qed.
Lemma whole_dgen (s : whole) l n : says s (Generated l n) \/ ~ says s (Generated l n).
Proof.
  destruct (says_dec cd1 cd2 (jo_client (w_j s)) (jo_px (w_j s)) (jo_net (w_j s)) (jo_or (w_j s)) (Generated l n)) as [Y|N]; [left; left; exact Y|].
  assert (D1 : client_facts c (w_t s) (w_k s) (Generated l n) \/ ~ client_facts c (w_t s) (w_k s) (Generated l n)) by (destruct l as [[|u] []]; cbn; try tauto; lia).
  destruct D1 as [Y|N1]; [left; right; exact Y|right]. intros [X|X]; [exact (N X)|exact (N1 X)].
Qed.
(** The connection of the client, and one to a server. *)
Definition is_down (u : conn) : Prop := u = Down.
Definition is_up (u : conn) : Prop := exists k, u = Up k.
Definition front : TRLink.engine := conn_engine whole says (wstart cd1 cd2 hostv) (wstep c cd1 cd2 hostv) Dom is_down.
Definition rear : TRLink.engine := conn_engine whole says (wstart cd1 cd2 hostv) (wstep c cd1 cd2 hostv) Dom is_up.
(** IV1252 *)
Theorem front_lawful : TRLink.Lawful front.
Proof. apply conn_lawful; [exact whole_lin|intros l u R _; exact (whole_fir l u R)|exact whole_dask|exact whole_dgen]. Qed.
Theorem rear_lawful : TRLink.Lawful rear.
Proof. apply conn_lawful; [exact whole_lin|intros l u R _; exact (whole_fir l u R)|exact whole_dask|exact whole_dgen]. Qed.
End WHOLE.
