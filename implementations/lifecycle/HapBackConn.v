(** * IV403 to IV409: how HAProxy's messages lie on a server connection (R)

    For every run of [HapBack.bstep] from a new connection.  A message's
    text is [HapEmit.W]; the premise [Has_text] says that each attached
    message has one, which [HapForward.forward] gives for a message that
    [D] made.

    - [order] (IV403, IV404): what entered the buffer is what was sent,
      then what was dropped, then what the buffer still holds; nothing was
      dropped while no error is noted;
    - [put_whole] (IV405): while a stream is attached, and while the
      connection can be used again, all messages before it have entered the
      buffer whole and one behind the other.  They need not have been sent;
    - [put_arranged], [sent_arranged] (IV406, IV407): what entered the
      buffer, and what the kernel accepted, is some whole texts in the
      order of attachment and then at most a beginning of the next one;
    - [hap_put], [hap_sent] (IV408): with the evidence for each message,
      each whole text is a request by the strict grammar, whatever follows,
      and corresponds to a client's request that was handed on.  One by
      one: nothing is said of the client connection the requests came on,
      of their order there, or that they are different requests (IV-F114);
    - [hap_sent_two]: once the kernel has accepted two requests whole, the
      octets it accepted (not those received, IV-F115) have the form that
      [HapNgx.hap_ngx_two] asks of its input;
    - [fin_sent], [err_stops] (IV409): after a normal end all that entered
      the buffer was sent; after an error nothing more is sent.  Neither
      says that the last request is whole.

    What the server receives is a separate premise, that it is a front part
    of what the kernel accepted (IV-O389); [received_arranged] is what
    follows from it.  No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets.
From HapFV Require HapInc HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit HapBack.
From IVHF Require HapHF.
From IVLife Require Import HapOutput.
From IVLife Require HapForward.
Import ListNotations.
Local Open Scope list_scope.

(** ** The end of a message *)

Lemma after_done bs e : after (no_more bs && e) = PDone -> bs = [].
Proof. destruct bs; [reflexivity|discriminate]. Qed.

(** The parser state "done" is reached with the last block only. *)
Lemma step_done p e c o c' : wstep p e c o c' -> (w_ph (fst c) = PDone -> snd c = []) -> w_ph (fst c') = PDone -> snd c' = [].
Proof.
  intros S I. destruct S; cbn [fst snd] in *; intros E; try congruence.
  - unfold make_reqline in H0. destruct (_ || _); [discriminate|]. injection H0 as <-. discriminate E.
  - rewrite (hdr_ph _ _ _ _ (or_introl (ex_intro _ _ H0))) in E. congruence.
  - rewrite (hdr_ph _ _ _ _ (or_intror H0)) in E. congruence.
  - exfalso. unfold eoh_len in E. rewrite H0 in E. cbn in E. congruence.
  - exfalso. cbn in E. congruence.
  - exfalso. unfold eoh_conn in E. rewrite H1 in E. cbn in E. congruence.
  - cbn in E. exact (after_done _ _ E).
  - discriminate E.
  - unfold make_data in H0. destruct (w_less s); [|destruct (_ <=? _)%N; [|discriminate]]; injection H0 as _ <-; exact (after_done _ _ E).
  - discriminate E.
Qed.
Lemma run_done p h o c : Written p h o c -> w_ph (fst c) = PDone -> snd c = [].
Proof. unfold Written. induction 1 as [|o c1 o1 c2 _ IH S]; [discriminate|]. exact (step_done _ _ _ _ _ S IH). Qed.

(** ** Whole texts and then a beginning *)

(** [m] texts are in [out] whole, one behind the other; what is left is
    empty or a beginning of the next text and not all of it. *)
Definition Arranged (ts : list bytes) (m : nat) (p : bytes) (out : bytes) : Prop :=
  m <= length ts /\ out = concat (firstn m ts) ++ p /\ (p = [] \/ exists t r, nth_error ts m = Some t /\ t = p ++ r /\ r <> []).

Lemma arranged_of_prefix ts : forall out r, concat ts = out ++ r -> exists m p, Arranged ts m p out.
Proof.
  induction ts as [|t ts IH]; intros out r E; cbn [concat] in E.
  - symmetry in E. apply app_eq_nil in E as [-> _]. exists 0, []. repeat split; [cbn; lia|left; reflexivity].
  - apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
    + destruct l as [|b l].
      * rewrite app_nil_r in E1. subst out. exists 1, []. split; [cbn; lia|]. split; [cbn; rewrite !app_nil_r; reflexivity|left; reflexivity].
      * exists 0, out. split; [cbn; lia|]. split; [reflexivity|]. right. exists t, (b :: l). split; [reflexivity|]. split; [exact E1|discriminate].
    + destruct (IH _ _ E2) as (m & p & L & Eo & T). exists (S m), p. split; [cbn; lia|]. split; [|exact T]. cbn [firstn concat]. rewrite E1, Eo, app_assoc. reflexivity.
Qed.
Lemma arranged_prefix ts m p out : Arranged ts m p out -> exists r, concat ts = out ++ r.
Proof.
  intros (L & -> & [->|(t & r & N & -> & _)]).
  - exists (concat (skipn m ts)). rewrite app_nil_r, <- concat_app, firstn_skipn. reflexivity.
  - destruct (nth_error_split _ _ N) as (l1 & l2 & E & <-). subst ts. exists (r ++ concat l2). rewrite List.firstn_app, List.firstn_all, PeanoNat.Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, concat_app. cbn [concat]. rewrite <- !app_assoc. reflexivity.
Qed.

(** ** The invariant *)

Definition text (x : phi * htx) : bytes := match W (fst x) (snd x) with Some o => o | None => [] end.
Definition Has_text (x : phi * htx) : Prop := exists o, W (fst x) (snd x) = Some o.
Lemma has_text x : Has_text x -> W (fst x) (snd x) = Some (text x).
Proof. intros (o & E). unfold text. rewrite E. reflexivity. Qed.

(** What is there of the last message. *)
Definition Tail (b : bst) (tl : list (phi * htx)) (part : bytes) : Prop :=
  match b_cur b with
  | Some s => tl = [(s_p s, s_h s)] /\ part = s_put s /\ Written (s_p s) (s_h s) part (s_c s)
  | None => (tl = [] /\ part = []) \/ (b_ph b <> CIdle /\ exists x r, tl = [x] /\ text x = part ++ r)
  end.

Record Inv (b : bst) : Prop := mkInv {
  i_order : b_put b = b_sent b ++ b_lost b ++ b_buf b;
  i_lost : b_err b = false -> b_lost b = [];
  i_fin : b_ph b = CClosed -> b_buf b = [];
  i_run : b_ph b = CIdle -> b_cur b = None;
  i_part : exists done tl part, b_log b = done ++ tl /\ b_put b = concat (map text done) ++ part /\ Tail b tl part }.

Lemma closing_not c : closing c <> CIdle.
Proof. destruct c; discriminate. Qed.

Lemma inv_step b e b' : bstep b e b' -> Forall Has_text (b_log b') -> Inv b -> Inv b'.
Proof.
  intros S T [Io Il If Ir (done & tl & part & El & Ep & It)]. unfold Tail in It.
  destruct S as [b p h Ph Cu Er|b s o c Cu Er Ph Sw|b x y Bu Nx Er Ph|b|b Er|b s Cu|b s r Cu|b Ph|b Ph Bu Er]; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log] in *.
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto; try discriminate.
    rewrite Cu in It. destruct It as [(-> & ->)|(N & _)]; [|contradiction]. rewrite !app_nil_r in *.
    exists done, [(p, h)], []. split; [rewrite El; reflexivity|]. split; [rewrite app_nil_r; exact Ep|]. unfold Tail; cbn. repeat split. constructor.
  - rewrite Cu in It. destruct It as (-> & -> & Wr). split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log].
    + rewrite Io, <- !app_assoc. reflexivity.
    + intros _. exact (Il Er).
    + intros H. contradiction.
    + intros H. rewrite (Ir H) in Cu. discriminate.
    + exists done, [(s_p s, s_h s)], (s_put s ++ o). split; [exact El|]. split; [rewrite Ep, <- app_assoc; reflexivity|]. unfold Tail; cbn. repeat split. exact (WRS _ _ _ _ _ _ _ Wr Sw).
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto.
    + rewrite Io, Bu, (Il Er). cbn [app]. rewrite app_assoc. reflexivity.
    + intros H. contradiction.
    + exists done, tl, part. auto.
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto; [discriminate|]. exists done, tl, part. auto.
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto; [rewrite app_nil_r; exact Io|discriminate|]. exists done, tl, part. auto.
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto.
    + intros H. apply If. destruct (b_ph b); try discriminate H; reflexivity.
    + intros H. destruct (closing_not _ H).
    + exists done, tl, part. split; [exact El|]. split; [exact Ep|]. unfold Tail; cbn. rewrite Cu in *. exact It.
  - rewrite Cu in It. destruct It as (-> & -> & Wr).
    assert (Hw : W (s_p s) (s_h s) = Some (text (s_p s, s_h s))).
    { rewrite El in T. apply Forall_app in T as [_ T]. exact (has_text _ (Forall_inv T)). }
    split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto.
    + destruct (keeps b s r); [discriminate|]. intros H. apply If. destruct (b_ph b); try discriminate H; reflexivity.
    + destruct (keeps b s r) eqn:Kp.
      * unfold keeps in Kp. rewrite !andb_true_iff in Kp. destruct Kp as [[[[[_ Dn] _] _] _] _].
        assert (Pd : w_ph (fst (s_c s)) = PDone) by (destruct (w_ph (fst (s_c s))); try discriminate Dn; reflexivity).
        pose proof (run_done _ _ _ _ Wr Pd) as Bs. destruct (s_c s) as [w bs]. cbn [snd] in Bs. subst bs.
        pose proof (written_whole _ _ _ _ _ Hw Wr) as Eo. exists (done ++ [(s_p s, s_h s)]), [], []. split; [rewrite app_nil_r; exact El|].
        split; [rewrite app_nil_r, map_app, concat_app; cbn [map concat]; rewrite app_nil_r, Ep, Eo; reflexivity|]. unfold Tail; cbn. left. auto.
      * destruct (written_prefix _ _ _ _ _ Hw Wr) as (r' & E'). exists done, [(s_p s, s_h s)], (s_put s). split; [exact El|]. split; [exact Ep|]. unfold Tail; cbn. right.
        split; [apply closing_not|]. exists (s_p s, s_h s), r'. auto.
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto; try discriminate. exists done, tl, part. split; [exact El|]. split; [exact Ep|]. unfold Tail; cbn. rewrite (Ir Ph) in *.
    destruct It as [It|(N & _)]; [left; exact It|contradiction].
  - split; cbn [b_ph b_cur b_buf b_err b_put b_sent b_lost b_log]; auto; try discriminate.
    + rewrite Io, Bu. reflexivity.
    + exists done, tl, part. split; [exact El|]. split; [exact Ep|]. unfold Tail; cbn. destruct (b_cur b); [exact It|]. destruct It as [It|(N & It)]; [left; exact It|right; split; [discriminate|exact It]].
Qed.

Lemma step_log b e b' : bstep b e b' -> exists l, b_log b' = b_log b ++ l.
Proof. destruct 1; cbn [b_log]; try (exists []; rewrite app_nil_r; reflexivity). eexists. reflexivity. Qed.

Lemma inv0 : Inv b0.
Proof. split; try reflexivity; try discriminate. exists [], [], []. repeat split. left. auto. Qed.

Theorem inv es b : brun b0 es b -> Forall Has_text (b_log b) -> Inv b.
Proof.
  induction 1 as [|es b1 e b2 _ IH S]; intros T; [exact inv0|]. destruct (step_log _ _ _ S) as (l & E).
  apply (inv_step _ _ _ S T), IH. rewrite E in T. apply Forall_app in T as [T _]. exact T.
Qed.

(** ** The order of the octets (IV403, IV404) *)
Theorem order es b : brun b0 es b -> Forall Has_text (b_log b) -> b_put b = b_sent b ++ b_lost b ++ b_buf b /\ (b_err b = false -> b_put b = b_sent b ++ b_buf b).
Proof. intros R T. destruct (inv _ _ R T) as [Io Il _ _ _]. split; [exact Io|]. intros E. rewrite Io, (Il E). reflexivity. Qed.

(** ** Finished requests (IV405) *)
Theorem put_whole es b : brun b0 es b -> Forall Has_text (b_log b) ->
  (b_ph b = CIdle -> b_put b = concat (map text (b_log b))) /\
  (forall s, b_cur b = Some s -> exists done, b_log b = done ++ [(s_p s, s_h s)] /\ b_put b = concat (map text done) ++ s_put s /\ exists r, text (s_p s, s_h s) = s_put s ++ r).
Proof.
  intros R T. destruct (inv _ _ R T) as [_ _ _ Ir (done & tl & part & El & Ep & It)]. unfold Tail in It. split.
  - intros H. rewrite (Ir H) in It. destruct It as [(-> & ->)|(N & _)]; [|contradiction]. rewrite app_nil_r in *. rewrite El. exact Ep.
  - intros s Cu. rewrite Cu in It. destruct It as (-> & -> & Wr). exists done. split; [exact El|]. split; [exact Ep|].
    rewrite El in T. apply Forall_app in T as [_ T]. exact (written_prefix _ _ _ _ _ (has_text _ (Forall_inv T)) Wr).
Qed.

(** ** The last one, and W1 (IV406, IV407) *)
Lemma put_prefix b : Inv b -> Forall Has_text (b_log b) -> exists r, concat (map text (b_log b)) = b_put b ++ r.
Proof.
  intros [_ _ _ _ (done & tl & part & El & Ep & It)] T. unfold Tail in It.
  assert (H : exists r, concat (map text tl) = part ++ r).
  { destruct (b_cur b) as [s|].
    - destruct It as (-> & -> & Wr). rewrite El in T. apply Forall_app in T as [_ T]. destruct (written_prefix _ _ _ _ _ (has_text _ (Forall_inv T)) Wr) as (r & E). exists r. cbn [map concat]. rewrite app_nil_r. exact E.
    - destruct It as [(-> & ->)|(_ & x & r & -> & E)]; [exists []; reflexivity|]. exists r. cbn [map concat]. rewrite app_nil_r. exact E. }
  destruct H as (r & E). exists r. rewrite El, map_app, concat_app, E, Ep, app_assoc. reflexivity.
Qed.

Theorem put_arranged es b : brun b0 es b -> Forall Has_text (b_log b) -> exists m p, Arranged (map text (b_log b)) m p (b_put b).
Proof. intros R T. destruct (put_prefix b (inv _ _ R T) T) as (r & E). exact (arranged_of_prefix _ _ _ E). Qed.

Theorem sent_arranged es b : brun b0 es b -> Forall Has_text (b_log b) -> exists m p, Arranged (map text (b_log b)) m p (b_sent b).
Proof.
  intros R T. pose proof (inv _ _ R T) as I. destruct (put_prefix b I T) as (r & E). rewrite (i_order _ I), <- !app_assoc in E. exact (arranged_of_prefix _ _ _ E).
Qed.

(** What the server has received so far, [rcv], under the premise IV-O389
    that it is a front part of what the kernel accepted. *)
Theorem received_arranged es b rcv y : brun b0 es b -> Forall Has_text (b_log b) -> b_sent b = rcv ++ y -> exists m p, Arranged (map text (b_log b)) m p rcv.
Proof.
  intros R T E. destruct (sent_arranged _ _ R T) as (m & p & A). destruct (arranged_prefix _ _ _ _ A) as (r & H). rewrite E, <- app_assoc in H. exact (arranged_of_prefix _ _ _ H).
Qed.

(** ** Ends (IV409) *)
Theorem fin_sent es b : brun b0 es b -> Forall Has_text (b_log b) -> b_ph b = CClosed -> b_err b = false -> b_sent b = b_put b.
Proof. intros R T H E. destruct (inv _ _ R T) as [Io Il If _ _]. rewrite Io, (Il E), (If H). symmetry. apply app_nil_r. Qed.

Theorem err_stops b es b' : brun b es b' -> b_err b = true -> b_err b' = true /\ b_sent b' = b_sent b /\ b_put b' = b_put b /\ b_log b' = b_log b.
Proof.
  induction 1 as [|es b1 e b2 _ IH S]; intros E; [auto|]. destruct (IH E) as (E1 & Es & Ep & El). destruct S; cbn [b_err b_sent b_put b_log]; try congruence; auto.
Qed.

(** What was sent stays sent. *)
Theorem sent_grows b es b' : brun b es b' -> exists x, b_sent b' = b_sent b ++ x.
Proof.
  induction 1 as [|es b1 e b2 _ (x & IH) S]; [exists []; rewrite app_nil_r; reflexivity|].
  destruct S; cbn [b_sent]; try (exists x; exact IH). exists (x ++ x0). rewrite IH, app_assoc. reflexivity.
Qed.

(** ** Where each request comes from (IV408) *)
Section Source.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (HR : HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.

(** The message [x] is HAProxy's decision on the client's request [q], which
    it read whole. *)
Record Source (x : phi * htx) (q a : request) : Prop := mkSource {
  so_ok : H1Ser.ser_ok q = true;
  so_method : req_method q <> m_connect;
  so_run : exists y r rest len, HapHF.Completes K Kq C cap (H1Ser.ser q ++ y) r rest /\ HapForward.FlagsOf q (HapFinal.r_flags r) /\
    D (HapForward.rec_from r len) = DFwd (snd x) /\ a = fwd_request (fst x) (HapForward.rec_from r len) }.

Theorem source_text x q a : Source x q a ->
  Has_text x /\ ReqOctets strict (text x) a (negb (persistent 1 (req_fields a))) /\ H1Ser.ser_ok a = true /\ HapForward.FwdCorr q a.
Proof.
  intros [Ok Nc (y & r & rest & len & A & F & HD & ->)]. destruct (HapForward.forward_octets K Kok Kq C cap OK QOK HR Hcap (fst x) q y r rest len (snd x) Ok Nc A F HD) as (o & HW & U & Oa & Co).
  unfold text. rewrite HW. split; [exists o; exact HW|auto].
Qed.

(** Each message of the connection with its request and what is read of it. *)
Definition Sourced (l : list (phi * htx)) (rs : list (request * request)) : Prop := Forall2 (fun x r => Source x (fst r) (snd r)) l rs.
Lemma sourced_text l rs : Sourced l rs -> Forall Has_text l.
Proof. induction 1 as [|x r l rs S _ IH]; constructor; [exact (proj1 (source_text _ _ _ S))|exact IH]. Qed.

(** What is said of the octets [out]: [m] requests lie in them whole; each
    is a request of its own, whatever follows; and then at most a beginning
    of the next. *)
Record Lies (l : list (phi * htx)) (rs : list (request * request)) (m : nat) (p out : bytes) : Prop := mkLies {
  li_arranged : Arranged (map text l) m p out;
  li_each : forall i x r, nth_error l i = Some x -> nth_error rs i = Some r ->
    text x <> [] /\ ReqOctets strict (text x) (snd r) (negb (persistent 1 (req_fields (snd r)))) /\ H1Ser.ser_ok (snd r) = true /\ HapForward.FwdCorr (fst r) (snd r) }.

Lemma sourced_each l rs : Sourced l rs -> forall i x r, nth_error l i = Some x -> nth_error rs i = Some r -> Source x (fst r) (snd r).
Proof. induction 1 as [|x r l rs S _ IH]; intros [|i] x' r' E1 E2; try discriminate; [injection E1 as <-; injection E2 as <-; exact S|exact (IH _ _ _ E1 E2)]. Qed.
Lemma lies l rs m p out : Sourced l rs -> Arranged (map text l) m p out -> Lies l rs m p out.
Proof.
  intros S A. split; [exact A|]. intros i x r E1 E2. destruct (source_text _ _ _ (sourced_each _ _ S _ _ _ E1 E2)) as (_ & U & Oa & Co). split; [exact (proj1 U)|auto].
Qed.

Theorem hap_put es b rs : brun b0 es b -> Sourced (b_log b) rs -> exists m p, Lies (b_log b) rs m p (b_put b).
Proof. intros R S. destruct (put_arranged _ _ R (sourced_text _ _ S)) as (m & p & A). exists m, p. exact (lies _ _ _ _ _ S A). Qed.

Theorem hap_sent es b rs : brun b0 es b -> Sourced (b_log b) rs -> exists m p, Lies (b_log b) rs m p (b_sent b).
Proof. intros R S. destruct (sent_arranged _ _ R (sourced_text _ _ S)) as (m & p & A). exists m, p. exact (lies _ _ _ _ _ S A). Qed.

(** The first two requests are out: the octets have the form that
    [HapNgx.hap_ngx_two] asks of its input, with these two texts in front. *)
Theorem hap_sent_two es b rs m p : brun b0 es b -> Sourced (b_log b) rs -> Lies (b_log b) rs m p (b_sent b) -> 2 <= m ->
  exists x1 x2 l r1 r2 rs' later, b_log b = x1 :: x2 :: l /\ rs = r1 :: r2 :: rs' /\ Source x1 (fst r1) (snd r1) /\ Source x2 (fst r2) (snd r2) /\
    b_sent b = text x1 ++ text x2 ++ later.
Proof.
  intros _ S [(L & E & _) _] M. destruct S as [|x1 r1 l1 rs1 S1 S]; [cbn in L; lia|]. destruct S as [|x2 r2 l2 rs2 S2 S]; [cbn in L; lia|].
  destruct m as [|[|m]]; try lia. exists x1, x2, l2, r1, r2, rs2, (concat (firstn m (map text l2)) ++ p). repeat (split; [first [reflexivity|assumption]|]).
  rewrite E. cbn [map firstn concat]. rewrite <- !app_assoc. reflexivity.
Qed.
End Source.
