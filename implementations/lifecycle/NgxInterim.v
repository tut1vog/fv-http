(** * IV724, IV727, IV728: nginx, with its "100 Continue"

    [NgxJoint.jst] is one connection of nginx 1.31.10 with its request
    object.  A handler that wants the body, or drops it, calls
    [ngx_http_read_client_request_body] or [ngx_http_discard_request_body],
    and each calls [ngx_http_test_expect] first (ngx_http_request_body.c
    51, 656, 941).  Read in the source (IV-O413):

    - it does nothing if [r->expect_tested] is set, if the request has no
      "Expect" field or is older than HTTP/1.1, and sets the bit;
    - else, if the value is "100-continue", it writes the 25 octets [s100]
      with [c->send], past the output chain, and goes on.  Whether the body
      has arrived is not looked at.  If the kernel takes less, the
      connection ends;
    - the object, its phase and [r->keepalive] stay as they are.

    The state [ist] is [jst], the bit [i_test], and what the kernel took,
    [i_wire], with both kinds of octets.  [j_wire] is the part of it that
    came through the output chain.  Steps: [IBase], a step of [jst], and
    [IHundred].  [Expects] is the test of the field, as a relation on the
    caller's state; the results hold for any.

    [ilog] puts the events beside a run: for each response its number, its
    kind and its text.  The number is that of the object, counted from the
    lives; no number is a field of the program.

    Results:
    - [projects] (IV732): without the 100s the run is one of [NgxJoint];
    - [counted] (IV728): a 100 stands before the final response of its own
      request and behind that of the one before; one final response each;
    - [once]: at most one 100 for a request;
    - [octets]: what the kernel took is a beginning of all texts, in order;
    - [answered]: the final text number [i] is made for the value of life
      [i]; and if it says "close", nothing follows it.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo.
From IVLife Require HapRelay HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint RespEvents.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** "HTTP/1.1 100 Continue", CR LF, CR LF *)
Definition s100 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x31; x20; x31; x30; x30; x20; x43; x6f; x6e; x74; x69; x6e; x75; x65; x0d; x0a; x0d; x0a].

(** An event with its text. *)
Record tev := Tev { t_no : nat; t_fin : bool; t_txt : bytes }.
Definition tfin (E : list tev) : list tev := filter t_fin E.
Definition texts (E : list tev) : bytes := concat (map t_txt E).
Definition TCounted (E : list tev) : Prop := forall m x, nth_error E m = Some x -> t_no x = length (tfin (firstn m E)).

Record ist := I { i_j : jst; i_test : bool; i_wire : bytes }.
Definition i0 : ist := I j0 false [].
(** The number of the object: how many lives were before it. *)
Definition now (j : jst) : nat := match j_cur j with Some o => if o_left o then length (j_lives j) else pred (length (j_lives j)) | None => length (j_lives j) end.
Definition pend (j : jst) : bytes := j_out j ++ match j_cur j with Some o => o_rest o | None => [] end.

Section RUN.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (K0 : list Z).
Variable Expects : cst -> Prop.
Local Abbreviation Jstep := (jstep C V Call Disp PCall KR IR BR K0).
Local Abbreviation Jrun := (jrun C V Call Disp PCall KR IR BR K0).

Inductive istep : ist -> ist -> Prop :=
| IBase j j' t w x : Jstep j j' -> j_wire j' = j_wire j ++ x -> istep (I j t w) (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x))
| IHundred j w o : j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) -> istep (I j false w) (I j true (w ++ s100)).
Inductive irun : ist -> Prop :=
| IR0 : irun i0
| IRS i i' : irun i -> istep i i' -> irun i'.

(** The response that a step of [jst] gives, with its text. *)
Definition head_of (j j' : jst) : list tev :=
  match j_cur j, j_cur j' with
  | Some o, Some o' => if negb (o_sent o) && o_sent o' then [Tev (now j) true (skipn (length (j_out j)) (j_out j') ++ o_rest o')] else []
  | _, _ => [] end.
Inductive ilog : ist -> list tev -> Prop :=
| IL0 : ilog i0 []
| ILBase j j' t w x E : ilog (I j t w) E -> Jstep j j' -> j_wire j' = j_wire j ++ x -> ilog (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (E ++ head_of j j')
| ILHundred j w o E : ilog (I j false w) E -> j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) -> ilog (I j true (w ++ s100)) (E ++ [Tev (now j) false s100]).
Theorem ilog_any i : irun i <-> exists E, ilog i E.
Proof.
  split.
  - induction 1 as [|i i' _ (E & IH) S]; [exists []; exact IL0|]. destruct S; eexists; [eapply ILBase|eapply ILHundred]; eassumption.
  - intros (E & R). induction R; [exact IR0| |]; (eapply IRS; [eassumption|]); [apply IBase|eapply IHundred]; eassumption.
Qed.
(** IV732 *)
Theorem projects i E : ilog i E -> Jrun (i_j i).
Proof. induction 1 as [|j j' t w x E _ IH S _|j w o E _ IH _ _ _ _ _]; [constructor|exact (JRS _ _ _ _ _ _ _ _ _ _ _ IH S)|exact IH]. Qed.
Lemma wire_grows j j' : Jstep j j' -> exists x, j_wire j' = j_wire j ++ x.
Proof. intros S. destruct S; cbn [j_wire]; try (exists []; symmetry; apply app_nil_r). eexists. reflexivity. Qed.
Theorem plain_run j : Jrun j -> exists t, irun (I j t (j_wire j)).
Proof.
  induction 1 as [|j j' _ (t & IH) S]; [exists false; constructor|]. destruct (wire_grows _ _ S) as (x & E). eexists. rewrite E. exact (IRS _ _ IH (IBase _ _ _ _ _ S E)).
Qed.

(** ** The invariant *)
(** The numbers that 100s may have had. *)
Definition lim (j : jst) (t : bool) : nat := match j_cur j with Some o => if o_sent o then length (j_lives j) else if t then S (now j) else now j | None => length (j_lives j) end.
Record Good (j : jst) (E : list tev) (w : bytes) (t : bool) : Prop := mkGood {
  gd_no : TCounted E;
  gd_cnt : length (tfin E) = match j_cur j with Some o => if o_sent o then length (j_lives j) else now j | None => length (j_lives j) end;
  gd_left : forall o, j_cur j = Some o -> o_sent o = true -> o_left o = false;
  gd_none : (match j_cur j with Some o => o_sent o = false | None => True end) -> pend j = [];
  gd_all : texts E = w ++ pend j;
  gd_base : texts (tfin E) = j_wire j ++ pend j;
  gd_ans : forall m x, nth_error E m = Some x -> t_fin x = true -> exists b, AnsL (j_lives j) (t_no x) b (t_txt x) /\ (b = false -> S m = length E /\ exists o, j_cur j = Some o /\ o_sent o = true /\ o_keep o = false);
  gd_100 : forall x, In x E -> t_fin x = false -> t_txt x = s100;
  gd_once : forall m m' x x', nth_error E m = Some x -> nth_error E m' = Some x' -> t_fin x = false -> t_fin x' = false -> t_no x = t_no x' -> m = m';
  gd_hand : forall o, t = true -> j_cur j = Some o -> o_hand o = true;
  gd_last : pend j = [] \/ exists E0 x, E = E0 ++ [x] /\ t_fin x = true /\ length (pend j) <= length (t_txt x);
  gd_test : forall x, In x E -> t_fin x = false -> t_no x < lim j t }.
Lemma tfin_app a b : tfin (a ++ b) = tfin a ++ tfin b. Proof. apply filter_app. Qed.
Lemma texts_app a b : texts (a ++ b) = texts a ++ texts b. Proof. unfold texts. rewrite map_app. apply concat_app. Qed.
Lemma tcounted_snoc l x : TCounted l -> t_no x = length (tfin l) -> TCounted (l ++ [x]).
Proof.
  intros H N m y E. apply nth_snoc in E as [E|(-> & ->)]; [rewrite firstn_old by (pose proof (nth_lt _ _ _ E); lia); exact (H m y E)|rewrite firstn_old, firstn_all by lia; exact N].
Qed.
Lemma tcounted_le l x : TCounted l -> In x l -> t_no x <= length (tfin l).
Proof. intros H I. apply In_nth_error in I as (m & E). rewrite (H m x E). rewrite <- (firstn_skipn m l) at 2. rewrite tfin_app, length_app. lia. Qed.
Lemma ans_grow ls l i b t : AnsL ls i b t -> AnsL (ls ++ [l]) i b t. Proof. apply ans_more. Qed.
(** A step that gives no response. *)
Lemma good_quiet j j' E w t t' x : Good j E w t -> length (tfin E) = match j_cur j' with Some o => if o_sent o then length (j_lives j') else now j' | None => length (j_lives j') end ->
  (forall o, j_cur j' = Some o -> o_sent o = true -> o_left o = false) -> (match j_cur j' with Some o => o_sent o = false | None => True end -> pend j' = []) ->
  pend j = x ++ pend j' -> j_wire j' = j_wire j ++ x -> (j_lives j' = j_lives j \/ exists l, j_lives j' = j_lives j ++ [l]) ->
  (forall o, j_cur j = Some o -> o_sent o = true -> o_keep o = false -> exists o', j_cur j' = Some o' /\ o_sent o' = true /\ o_keep o' = false) ->
  lim j t <= lim j' t' -> (forall o', t' = true -> j_cur j' = Some o' -> o_hand o' = true) -> Good j' E (w ++ x) t'.
Proof.
  intros [G1 G2 G3 G4 G5 G6 G7 G8 G9 G12 G11 G10] H1 H2 H3 H4 H5 H6 H7 H8. split; auto.
  - rewrite G5, H4, app_assoc. reflexivity.
  - rewrite G6, H4, H5, app_assoc. reflexivity.
  - intros m y Em F. destruct (G7 m y Em F) as (b & A & L). exists b. split; [destruct H6 as [->|(l & ->)]; [exact A|apply ans_grow, A]|]. intros Eb. destruct (L Eb) as (L1 & o & O1 & O2 & O3). split; [exact L1|exact (H7 o O1 O2 O3)].
  - rewrite H4 in G11. destruct G11 as [G11|(E0 & y & Q & F & L)]; [left; apply app_eq_nil in G11; tauto|right]. exists E0, y. split; [exact Q|]. split; [exact F|]. rewrite length_app in L. lia.
  - intros y I F. specialize (G10 y I F). lia.
Qed.
Lemma good_snoc_100 j o E w : Good j E w false -> j_cur j = Some o -> o_hand o = true -> o_sent o = false -> Good j (E ++ [Tev (now j) false s100]) (w ++ s100) true.
Proof.
  intros [G1 G2 G3 G4 G5 G6 G7 G8 G9 G12 G11 G10] O1 Oh O2. rewrite O1, O2 in G2, G4. specialize (G4 eq_refl). split; auto; [..|intros o' _ Q; congruence|].
  - apply tcounted_snoc; [exact G1|]. symmetry. exact G2.
  - rewrite tfin_app. cbn. rewrite app_nil_r, O1, O2. exact G2.
  - rewrite texts_app, G5, G4, !app_nil_r. cbn [texts map concat t_txt]. rewrite app_nil_r. reflexivity.
  - rewrite tfin_app. cbn. rewrite app_nil_r. exact G6.
  - intros m x Em F. apply nth_snoc in Em as [Em|(_ & ->)]; [|discriminate F]. destruct (G7 m x Em F) as (b & A & L). exists b. split; [exact A|]. intros Eb. destruct (L Eb) as (_ & o' & Q1 & Q2 & _). congruence.
  - intros x I F. apply in_app_iff in I as [I|[<-|[]]]; [exact (G8 x I F)|reflexivity].
  - intros m m' x x' Em Em' F F' N. apply nth_snoc in Em as [Em|(Em & ->)]; apply nth_snoc in Em' as [Em'|(Em' & ->)].
    + exact (G9 m m' x x' Em Em' F F' N).
    + pose proof (G10 x (nth_error_In _ _ Em) F) as Q. unfold lim in Q. rewrite O1, O2 in Q. cbn in N. lia.
    + pose proof (G10 x' (nth_error_In _ _ Em') F') as Q. unfold lim in Q. rewrite O1, O2 in Q. cbn in N. lia.
    + congruence.
  - intros x I F. unfold lim. rewrite O1, O2. apply in_app_iff in I as [I|[<-|[]]]; [|cbn; lia]. pose proof (G10 x I F) as Q. unfold lim in Q. rewrite O1, O2 in Q. lia.
Qed.
Lemma good_snoc_fin j j' o o' E w t h b0 r d l : Good j E w t -> j_cur j = Some o -> j_cur j' = Some o' -> o_sent o = false -> o_sent o' = true -> o_left o' = false -> (o_hand o = true -> o_hand o' = true) -> j_lives j' = j_lives j -> length (j_lives j) = S (now j) ->
  j_wire j' = j_wire j -> pend j' = h -> nth_error (j_lives j) (now j) = Some l -> Held (l_end l) d -> nresp_ok r -> h = ngx_text (req_method d) r -> b0 = nr_keep r -> o_keep o' = b0 -> Good j' (E ++ [Tev (now j) true h]) w t.
Proof.
  intros [G1 G2 G3 G4 G5 G6 G7 G8 G9 G12 G11 G10] O1 O1' O2 O2' O3 Oh Ls Ln Wi Pe El Hd Ok Eh Eb Ek. rewrite O1, O2 in G2, G4. specialize (G4 eq_refl). split.
  - apply tcounted_snoc; [exact G1|]. symmetry. exact G2.
  - rewrite tfin_app, length_app, G2, O1', O2', Ls, Ln. cbn. lia.
  - intros o0 Q. rewrite O1' in Q. injection Q as <-. auto.
  - rewrite O1', O2'. discriminate.
  - rewrite texts_app, G5, G4, Pe, app_nil_r. cbn [texts map concat t_txt]. rewrite app_nil_r. reflexivity.
  - rewrite tfin_app, texts_app, G6, G4, Pe, Wi, app_nil_r. cbn. rewrite app_nil_r. reflexivity.
  - intros m x Em F. rewrite Ls. apply nth_snoc in Em as [Em|(-> & ->)].
    + destruct (G7 m x Em F) as (b & A & L). exists b. split; [exact A|]. intros Q. destruct (L Q) as (_ & o0 & Q1 & Q2 & _). congruence.
    + exists b0. split; [exists l, d, r; cbn [t_no t_txt]; auto|]. intros Q. split; [rewrite length_app; cbn; lia|]. exists o'. rewrite Ek. auto.
  - intros x I F. apply in_app_iff in I as [I|[<-|[]]]; [exact (G8 x I F)|discriminate F].
  - intros m m' x x' Em Em' F F' N. apply nth_snoc in Em as [Em|(Em & ->)]; [|discriminate F]. apply nth_snoc in Em' as [Em'|(Em' & ->)]; [|discriminate F']. exact (G9 m m' x x' Em Em' F F' N).
  - intros o0 Et Q. assert (o0 = o') as -> by congruence. exact (Oh (G12 o Et O1)).
  - right. exists E, (Tev (now j) true h). split; [reflexivity|]. split; [reflexivity|rewrite Pe; apply le_n].
  - intros x I F. unfold lim. rewrite O1', O2', Ls, Ln. apply in_app_iff in I as [I|[<-|[]]]; [|discriminate F]. pose proof (G10 x I F) as Q. unfold lim in Q. rewrite O1, O2 in Q. destruct t; lia.
Qed.
Local Ltac quiet IH G3 G12 := eapply (good_quiet _ _ _ _ _ _ _ IH); cbn [j_cur j_out j_wire j_lives o_left o_sent o_rest o_keep]; auto; try (intros; discriminate); try (rewrite app_nil_r; reflexivity);
  try (intros o0 Q; injection Q as <-; first [discriminate|exact (G3 _ eq_refl)]); try (intros o0 Q Q1 Q2; injection Q as <-; first [discriminate Q1|eexists; split; [reflexivity|]; auto]); try (right; eexists; reflexivity);
  try (intros o0 Et Q; injection Q as <-; first [discriminate Et|reflexivity|exact (G12 _ Et eq_refl)]); try (intros o0 Et ->; exact (G12 _ Et eq_refl)).
Lemma same_head (cur : option obj) (f : obj -> obj -> list tev) : match cur with Some o => match cur with Some o' => if negb (o_sent o) && o_sent o' then f o o' else [] | None => [] end | None => [] end = [].
Proof. destruct cur as [o|]; [destruct (o_sent o)|]; reflexivity. Qed.
Theorem good i E : ilog i E -> Good (i_j i) E (i_wire i) (i_test i).
Proof.
  induction 1 as [|j j' t w x E R IH S Ex|j w o E R IH O1 _ Oh O2 _]; cbn [i_j i_wire i_test] in *.
  - split; try reflexivity; try discriminate; try (intros [|m]; discriminate); try (left; reflexivity); intros x [].
  - pose proof (projects _ _ R) as Rj. cbn [i_j] in Rj. pose proof (inv _ _ _ _ _ _ _ _ _ j Rj) as (_ & Iv). pose proof IH as [G1 G2 G3 G4 G5 G6 G7 G8 G9 G12 G11 G10].
    assert (X0 : forall a : bytes, a = a ++ x -> x = []) by (intros a Q; rewrite <- (app_nil_r a) in Q at 1; apply app_inv_head in Q; auto).
    destruct S; unfold head_of; cbn [j_cur j_next j_out j_over j_got j_wire j_lives o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb negb andb] in *; try rewrite (X0 _ Ex); try rewrite app_nil_r with (l := E).
    all: rewrite ?andb_negb_l, ?app_nil_r with (l := E).
    + (* new *) quiet IH G3 G12.
    + (* a step of the caller *) quiet IH G3 G12.
    + (* the handler *) destruct (ob_young _ _ _ _ _ _ _ _ _ _ _ _ Iv eq_refl) as (_ & Lf & _). cbn in Lf. subst lf. assert (sn = false) as -> by (destruct sn; [discriminate (G3 _ eq_refl eq_refl)|reflexivity]). quiet IH G3 G12.
    + (* cleared *) quiet IH G3 G12.
    + (* the body *) assert (sn = false) as -> by (destruct sn; [discriminate (G3 _ eq_refl eq_refl)|reflexivity]). quiet IH G3 G12.
      * rewrite G2. unfold now. cbn. rewrite length_app. cbn. lia.
      * unfold lim, now. cbn. rewrite length_app. cbn. destruct t; lia.
    + (* the response *) destruct (ob_done _ _ _ _ _ _ _ _ _ _ _ _ Iv eq_refl) as (_ & l0 & s0 & _ & El). cbn [o_beg o_req o_tb] in El. pose proof (G4 eq_refl) as Pn. unfold pend in Pn. cbn in Pn. rewrite app_nil_r in Pn. subst out. cbn [length skipn app]. rewrite (app_nil_r w).
      eapply (good_snoc_fin _ _ _ _ _ _ _ (h ++ b) (nr_keep r) r d (Life bg s0 s tb (K0 ++ g)) IH); cbn [j_cur j_out j_wire j_lives o_left o_sent o_rest o_keep]; try reflexivity; auto.
      * unfold now. cbn. rewrite El, length_app. cbn. lia.
      * unfold now. cbn. rewrite El, length_app, Nat.add_1_r. cbn [Nat.pred]. apply nth_new.
    + (* octets into the output chain *) assert (sn = true) as -> by (destruct sn; [reflexivity|]; pose proof (G4 eq_refl) as Pn; unfold pend in Pn; cbn in Pn; apply app_eq_nil in Pn as (_ & Pn); apply app_eq_nil in Pn as (Pn & _); congruence). quiet IH G3 G12. unfold pend. cbn. rewrite <- app_assoc. reflexivity.
    + (* to the kernel *) apply app_inv_head in Ex. subst x. rewrite same_head, app_nil_r. quiet IH G3 G12; try (unfold pend; cbn; rewrite <- ?app_assoc; reflexivity).
      * intros Q. specialize (G4 Q). unfold pend in *. cbn in *. rewrite <- app_assoc in G4. apply app_eq_nil in G4 as (Z & _). congruence.
      * intros o0 -> Q1 Q2. eauto.
      * unfold lim. cbn. destruct cur; apply le_n.
    + (* keepalive *) quiet IH G3 G12.
    + (* the end *) rewrite same_head, app_nil_r. quiet IH G3 G12.
      * intros o0 -> Q1 Q2. eauto.
      * unfold lim. cbn. destruct cur; apply le_n.
  - exact (good_snoc_100 j o E w IH O1 Oh O2).
Qed.

(** ** Results *)
Theorem counted i E : ilog i E -> TCounted E.
Proof. intros R. apply (good i E R). Qed.
Theorem once i E m m' x x' : ilog i E -> nth_error E m = Some x -> nth_error E m' = Some x' -> t_fin x = false -> t_fin x' = false -> t_no x = t_no x' -> m = m'.
Proof. intros R. apply (gd_once _ _ _ _ (good i E R)). Qed.
Theorem octets i E : ilog i E -> texts E = i_wire i ++ pend (i_j i) /\ texts (tfin E) = j_wire (i_j i) ++ pend (i_j i).
Proof. intros R. split; apply (good i E R). Qed.
Theorem answered i E m x : ilog i E -> nth_error E m = Some x -> if t_fin x then exists b, AnsL (j_lives (i_j i)) (t_no x) b (t_txt x) /\ (b = false -> S m = length E) else t_txt x = s100.
Proof.
  intros R Em. destruct (good i E R) as [_ _ _ _ _ _ G7 G8 _ _ _ _]. destruct (t_fin x) eqn:F; [|exact (G8 x (nth_error_In _ _ Em) F)]. destruct (G7 m x Em F) as (b & A & L). exists b. split; [exact A|]. intros Q. exact (proj1 (L Q)).
Qed.
(** A 100 for a request that is not read yet: its object is there, was given
    to a handler, and reads on. *)
Theorem unread i E x : ilog i E -> In x E -> t_fin x = false -> 0 < length (j_lives (i_j i)) -> t_no x <= length (j_lives (i_j i)) /\ (t_no x = length (j_lives (i_j i)) -> exists o, j_cur (i_j i) = Some o /\ o_left o = true /\ o_hand o = true).
Proof.
  intros R I F L0. destruct (good i E R) as [_ _ _ _ _ _ _ _ _ G12 _ G10]. specialize (G10 x I F). unfold lim, now in G10. destruct (j_cur (i_j i)) as [o|]; [|split; lia].
  destruct (o_sent o); [split; lia|]. destruct (o_left o) eqn:Lo; destruct (i_test i); try (split; lia). split; [lia|]. intros _. exists o. auto.
Qed.
(** What the kernel has of the finals, by what it has of all. *)
Theorem finals_sent i E m : ilog i E -> length (texts (firstn m E)) <= length (i_wire i) -> length (texts (tfin (firstn m E))) <= length (j_wire (i_j i)).
Proof.
  intros R L. destruct (good i E R) as [_ _ _ _ G5 G6 _ _ _ _ G11 _]. set (P := pend (i_j i)) in *.
  assert (Sa : length (texts (firstn m E)) + length (texts (skipn m E)) = length (i_wire i) + length P) by (rewrite <- !length_app, <- texts_app, firstn_skipn, G5; reflexivity).
  assert (Sb : length (texts (tfin (firstn m E))) + length (texts (tfin (skipn m E))) = length (j_wire (i_j i)) + length P) by (rewrite <- !length_app, <- texts_app, <- tfin_app, firstn_skipn, G6; reflexivity).
  enough (length P <= length (texts (tfin (skipn m E)))) by lia. destruct G11 as [->|(E0 & x & -> & F & Lp)]; [cbn; lia|].
  destruct (Nat.le_gt_cases m (length E0)) as [Q|Q].
  - rewrite skipn_app. replace (m - length E0) with 0 by lia. cbn [skipn]. rewrite tfin_app, texts_app, length_app. cbn [tfin filter]. rewrite F. cbn [texts map concat]. rewrite app_nil_r. lia.
  - rewrite skipn_all2 in Sa by (rewrite length_app; cbn; lia). cbn in Sa. lia.
Qed.
(** IV727: the step for a 100 touches neither the object nor the chain. *)
Theorem goes_on i i' : istep i i' -> Jstep (i_j i) (i_j i') \/ i_j i' = i_j i /\ i_wire i' = i_wire i ++ s100.
Proof. intros [j j' t w x S _|j w o _ _ _ _ _]; [left; exact S|right; split; reflexivity]. Qed.
(** ** Runs with a 100 in front of each response

    As [NgxJoint.all_lives_of], from an execution of [NgxTwo] in which both
    requests ask for it. *)
Definition quiet_log (w : bytes) (E : list tev) (j : jst) : Prop := exists t, ilog (I j t w) E /\ (j_cur j <> None -> t = false).
Lemma quiet_step w E j j' : quiet_log w E j -> Jstep j j' -> j_wire j' = j_wire j -> (exists o, j_cur j' = Some o /\ o_sent o = false) -> quiet_log w E j'.
Proof.
  intros (t & R & T) S W (o & O1 & O2). exists false. split; [|reflexivity]. pose proof (ILBase _ _ _ _ [] _ R S ltac:(rewrite app_nil_r; exact W)) as X.
  replace (match j_cur j with None => false | Some _ => t end) with false in X by (destruct (j_cur j); [symmetry; apply T; discriminate|reflexivity]).
  rewrite app_nil_r in X. replace (E ++ head_of j j') with E in X; [exact X|]. unfold head_of. rewrite O1, O2. destruct (j_cur j) as [o0|]; [rewrite andb_false_r|]; symmetry; apply app_nil_r.
Qed.
Lemma asked_then a s kp bg at0 tb nx g w ls W E d r : quiet_log W E (J (Some (Obj a s true false false [] kp bg at0 tb)) nx [] false g w ls) -> Expects s -> Held s d -> nresp_ok r -> nr_keep r = kp ->
  ilog (I (J (Some (Obj a s true false true [] kp bg at0 tb)) nx [] false g (w ++ ngx_text (req_method d) r) ls) true ((W ++ s100) ++ ngx_text (req_method d) r)) (E ++ [Tev (pred (length ls)) false s100; Tev (pred (length ls)) true (ngx_text (req_method d) r)]).
Proof.
  intros (t & R & T) X H O Kp. rewrite (T ltac:(discriminate)) in R. pose proof (ILHundred _ _ _ _ R eq_refl eq_refl eq_refl eq_refl X) as R1. unfold now in R1. cbn [j_cur j_lives o_left] in R1.
  pose proof (ILBase _ _ _ _ [] _ R1 (JHead _ _ _ _ _ _ _ _ _ a s kp bg at0 tb nx [] g w ls (ngx_text (req_method d) r) [] d r H O Kp (app_nil_r _) (text_ne _ _)) (eq_sym (app_nil_r _))) as R2.
  unfold head_of, now in R2. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app] in R2. rewrite !app_nil_r in R2.
  assert (S : Jstep (J (Some (Obj a s true false true [] kp bg at0 tb)) nx (ngx_text (req_method d) r) false g w ls) (J (Some (Obj a s true false true [] kp bg at0 tb)) nx [] false g (w ++ ngx_text (req_method d) r) ls)).
  { rewrite <- (app_nil_r (ngx_text (req_method d) r)) at 1. exact (JSend _ _ _ _ _ _ _ _ _ _ nx (ngx_text (req_method d) r) [] g w ls (text_ne _ _)). }
  pose proof (ILBase _ _ _ _ (ngx_text (req_method d) r) _ R2 S eq_refl) as R3. unfold head_of in R3. cbn [j_cur o_sent negb andb] in R3. rewrite !app_nil_r in R3. repeat rewrite <- app_assoc in R3. repeat rewrite <- app_assoc. exact R3.
Qed.
Theorem both_asked (a1 a2 : nat) w x e d1 d2 r1 r2 : TwoExec C V Call Disp PCall KR w e -> TwoRepr IR BR x e -> Continuous e -> e_k0 e = K0 -> Held (e_s1 e) d1 -> Held (e_s2 e) d2 -> nresp_ok r1 -> nresp_ok r2 ->
  nr_keep r1 = true -> nr_keep r2 = negb (Q.rq_keep (c_rq (e_s2 e)) =? 0)%Z -> (exists h k m, CStar C V Call Disp PCall KR (start_in (e_k e) (e_r e) (e_q2 e)) m /\ c_ph m = PClose h k /\ CStar C V Call Disp PCall KR m (e_s2 e)) ->
  Expects (e_s1 e) -> Expects (e_s2 e) -> let t1 := ngx_text (req_method d1) r1 in let t2 := ngx_text (req_method d2) r2 in
  exists i, ilog i [Tev 0 false s100; Tev 0 true t1; Tev 1 false s100; Tev 1 true t2] /\ length (j_lives (i_j i)) = 2 /\ j_wire (i_j i) = t1 ++ t2 /\ i_wire i = s100 ++ t1 ++ s100 ++ t2 /\ (forall o, j_cur (i_j i) = Some o -> o_left o = false) /\ exists z, w = j_got (i_j i) ++ z.
Proof.
  intros [T1 T2 T3 T4 T5 T6 T7 T8 T9] [(i & Ii & Iq) Rc Re Ru Rr Rn] Co Ek H1 H2 O1 O2 K1 K2 (h & k & m & M1 & M2 & M3) X1 X2 t1 t2.
  destruct (life_along C V Call Disp PCall KR IR BR K0 (quiet_log [] []) (quiet_step [] []) a1 None [] [] [] [] _ _ _ _ (ex_intro _ false (conj IL0 (fun _ => eq_refl))) (BFirst _ _ _ _ _ Ii Iq) ltac:(rewrite Ek in T1; exact T1) T2 T3 T4) as (e1 & G1 & J1). cbn [app] in J1.
  replace (negb (Q.rq_keep (c_rq (e_s1 e)) =? 0)%Z) with true in J1 by (symmetry; apply negb_true_iff, Z.eqb_neq; exact T5).
  pose proof (asked_then _ _ _ _ _ _ _ _ _ _ _ _ _ _ J1 X1 H1 O1 K1) as A1. cbn [app length Nat.pred] in A1. fold t1 in A1.
  pose proof (ILBase _ _ _ _ [] _ A1 (JKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x Rc Re Co) (eq_sym (app_nil_r _))) as J2. unfold head_of in J2. cbn [j_cur app] in J2. rewrite !app_nil_r in J2.
  rewrite Ru, Rr in M1. match type of J2 with ilog (I ?j ?t ?w0) ?E0 => assert (Q2 : quiet_log w0 E0 j) by (exists t; split; [exact J2|intros N; destruct (N eq_refl)]) end.
  destruct (life_along C V Call Disp PCall KR IR BR K0 _ (quiet_step _ _) a2 _ _ _ _ _ _ _ _ _ Q2 (BLater _ _ x _ Rn) M1 ltac:(eauto) M3 T7) as (e2 & G2 & J3). cbn [app] in J3.
  pose proof (asked_then _ _ _ _ _ _ _ _ _ _ _ _ _ _ J3 X2 H2 O2 K2) as J4. fold t2 in J4. cbn [app length Nat.pred] in J4. eexists. split; [exact J4|]. cbn [i_j i_wire j_cur j_lives j_wire j_got length app]. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite <- !app_assoc; reflexivity|]. split; [intros o Eo; injection Eo as <-; reflexivity|].
  destruct (T9 e2) as (z & Ez); [rewrite G2, Ru, Rr; cbn; rewrite <- app_assoc; reflexivity|]. exists z. rewrite <- Co, G1, Ek in Ez. cbn in Ez. rewrite <- !app_assoc in Ez. apply app_inv_head in Ez. rewrite Ez, <- !app_assoc. reflexivity.
Qed.
End RUN.

(** ** The events with their places on the connection *)
Fixpoint put (a : nat) (E : list tev) : list ev :=
  match E with [] => [] | x :: E' => Ev (t_no x) (t_fin x) (a, a + length (t_txt x)) :: put (a + length (t_txt x)) E' end.
Lemma put_nth E : forall a m x, nth_error E m = Some x -> nth_error (put a E) m = Some (Ev (t_no x) (t_fin x) (a + length (texts (firstn m E)), a + length (texts (firstn m E)) + length (t_txt x))).
Proof.
  induction E as [|y E IH]; intros a [|m] x Em; try discriminate Em; cbn [nth_error put firstn].
  - injection Em as ->. cbn. rewrite Nat.add_0_r. reflexivity.
  - rewrite (IH _ m x Em). cbn [texts map concat]. fold (texts (firstn m E)). rewrite length_app. do 3 f_equal; lia.
Qed.
Lemma put_len E : forall a, length (put a E) = length E. Proof. induction E as [|x E IH]; intros a; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.
Lemma put_back E a m e : nth_error (put a E) m = Some e -> exists x, nth_error E m = Some x /\ e = Ev (t_no x) (t_fin x) (a + length (texts (firstn m E)), a + length (texts (firstn m E)) + length (t_txt x)).
Proof. intros Q. destruct (nth_some E m) as (x & Ex); [rewrite <- (put_len E a); exact (nth_lt _ _ _ Q)|]. exists x. split; [exact Ex|]. rewrite (put_nth E a m x Ex) in Q. congruence. Qed.
Lemma put_firstn E : forall a m, firstn m (put a E) = put a (firstn m E).
Proof. induction E as [|x E IH]; intros a [|m]; cbn; [reflexivity..|]. rewrite IH. reflexivity. Qed.
Lemma put_finals E : forall a, map ev_no (finals (put a E)) = map t_no (tfin E).
Proof. induction E as [|x E IH]; intros a; cbn; [reflexivity|]. destruct (t_fin x); cbn; rewrite IH; reflexivity. Qed.
Lemma put_counted E a : TCounted E -> Counted (put a E).
Proof.
  intros H m e Q. destruct (put_back _ _ _ _ Q) as (x & Ex & ->). cbn [ev_no]. rewrite (H m x Ex), put_firstn, <- (length_map ev_no), put_finals, length_map. reflexivity.
Qed.
Lemma put_run E : forall a, (forall x, In x E -> t_txt x <> []) -> HapRelay.Run a (map ev_at (put a E)) (a + length (texts E)).
Proof.
  induction E as [|x E IH]; intros a N; cbn; [lia|]. split; [reflexivity|]. split.
  - pose proof (N x (or_introl eq_refl)). destruct (t_txt x); [congruence|cbn; lia].
  - replace (a + length (t_txt x ++ concat (map t_txt E))) with (a + length (t_txt x) + length (texts E)) by (rewrite length_app; unfold texts; lia). apply IH. intros y I. apply N. right. exact I.
Qed.
Lemma put_text E z m e : nth_error (put 0 E) m = Some e -> exists x, nth_error E m = Some x /\ HapFwdObs.at_place (texts E ++ z) (ev_at e) = t_txt x.
Proof.
  intros Q. destruct (put_back _ _ _ _ Q) as (x & Ex & ->). exists x. split; [exact Ex|]. cbn [ev_at Nat.add]. unfold HapFwdObs.at_place. cbn [fst snd]. replace (length (texts (firstn m E)) + length (t_txt x) - length (texts (firstn m E))) with (length (t_txt x)) by lia.
  assert (Sp : E = firstn m E ++ x :: skipn (S m) E). { rewrite <- (firstn_skipn m E) at 1. f_equal. clear - Ex. revert E Ex. induction m as [|m IH]; intros [|y l] E; try discriminate E; cbn in *; [injection E as ->; reflexivity|exact (IH l E)]. }
  rewrite Sp at 2. unfold texts. rewrite map_app, concat_app, <- app_assoc, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn map concat]. rewrite <- app_assoc, firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r.
Qed.

(** The finals, by number. *)
Lemma tfin_nth E : TCounted E -> forall n x, nth_error (tfin E) n = Some x -> exists m, nth_error E m = Some x /\ t_fin x = true /\ t_no x = n.
Proof.
  induction E as [|x E IH] using rev_ind; intros H n y Q; [destruct n; discriminate Q|]. unfold tfin in Q. rewrite filter_app in Q. fold (tfin E) in Q. cbn [filter] in Q.
  assert (HE : TCounted E). { intros m z Ez. pose proof (H m z (nth_old _ _ _ _ Ez)) as X. rewrite firstn_old in X by (pose proof (nth_lt _ _ _ Ez); lia). exact X. }
  assert (Old : nth_error (tfin E) n = Some y -> exists m, nth_error (E ++ [x]) m = Some y /\ t_fin y = true /\ t_no y = n) by (intros Q'; destruct (IH HE n y Q') as (m & A & B); exists m; split; [exact (nth_old _ _ _ _ A)|exact B]).
  destruct (t_fin x) eqn:F; [|rewrite app_nil_r in Q; exact (Old Q)]. apply nth_snoc in Q as [Q|(-> & ->)]; [exact (Old Q)|]. exists (length E). split; [apply nth_new|]. split; [exact F|]. rewrite (H _ _ (nth_new E x)), firstn_old, firstn_all by lia. reflexivity.
Qed.
(** Texts that stand one behind another, seen in what they make up. *)
Lemma put_fin_texts E : forall a pre z, length pre = a -> concat (map (HapFwdObs.at_place (pre ++ texts E ++ z)) (map ev_at (finals (put a E)))) = texts (tfin E).
Proof.
  induction E as [|x E IH]; intros a pre z L; [reflexivity|]. cbn [put]. assert (Q : pre ++ texts (x :: E) ++ z = (pre ++ t_txt x) ++ texts E ++ z) by (unfold texts; cbn [map concat]; rewrite <- !app_assoc; reflexivity).
  specialize (IH (a + length (t_txt x)) (pre ++ t_txt x) z ltac:(rewrite length_app; lia)). rewrite <- Q in IH. unfold finals, tfin in *. cbn [filter ev_fin]. destruct (t_fin x); [|exact IH].
  cbn [map concat ev_at]. rewrite IH. unfold texts at 3. cbn [map concat]. f_equal. rewrite Q, <- app_assoc. unfold HapFwdObs.at_place. cbn [fst snd]. subst a. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn].
  replace (length pre + length (t_txt x) - length pre) with (length (t_txt x)) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r.
Qed.
