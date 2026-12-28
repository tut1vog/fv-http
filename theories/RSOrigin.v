(** The first answer of the REF origin server, and how its end is known.

    Between the REF proxy and a REF origin server each connection carries
    one request.  [desk_first]: what the server writes begins with one
    message of the program's own; [first_framed]: read as an answer to the
    request that was sent, its length can be told from its head.  For that
    the program has to have read the request that was sent and no other
    (an answer to HEAD has no length), which is [RSExact.request_exact]. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Grammar Spec SpRun Response RSer HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFSeq HFServerConn HFClientConn HFConn
  RefCore RefPolicy RefServer RefRender RefLife RefTimed RefDesk RefSeat RSExact RSReads.
From FvHttp Require HFGiven RefSeat Conditional.
Import ListNotations.
Set Default Goal Selector "!".

Definition begins (a b : bytes) := exists z, b = a ++ z.
Definition undecided t k := out_of t = [] /\ match k with Look _ x None | Await x None => x = in_of t | Over => True | _ => False end.
Definition decided t k := exists d e x w n tl, run_server d e x None = Output w n /\ begins x (in_of t) /\
  out_of t ++ (match k with Putting u _ => u | _ => [] end) = w ++ tl.
Lemma out_snoc t v : out_of (t ++ [v]) = out_of t ++ match v with EvOut b => b | _ => [] end.
Proof. unfold out_of. rewrite map_app, concat_app. cbn. now rewrite app_nil_r. Qed.
Lemma in_snoc t v : in_of (t ++ [v]) = in_of t ++ match v with EvIn b => b | _ => [] end.
Proof. unfold in_of. rewrite map_app, concat_app. cbn. now rewrite app_nil_r. Qed.

Theorem desk_first t k : attends t k -> undecided t k \/ decided t k.
Proof.
  assert (More : forall t v k k' p p', (match k with Putting u _ => u | _ => [] end) = p -> (match k' with Putting u _ => u | _ => [] end) = p' ->
    (exists tl, (match v with EvOut b => b | _ => [] end) ++ p' = p ++ tl) -> decided t k -> decided (t ++ [v]) k').
  { intros t0 v k0 k' p p' <- <- (tl' & E') (d & e & x & w & n & tl & R & (z & B) & E). exists d, e, x, w, n, (tl ++ tl'). split; [exact R|]. split.
    - rewrite in_snoc, B. eexists. rewrite <- app_assoc. reflexivity.
    - rewrite out_snoc, <- app_assoc, E', app_assoc, E, <- app_assoc. reflexivity. }
  induction 1 as [|t k d _ IH|t k w n _ IH D L|t k y _ IH D|t k e _ IH D N].
  - left. split; reflexivity.
  - destruct IH as [[O U]|(d0 & e & x & w & n & tl & R & B & E)].
    + destruct k as [e x [p|]|x p|w a| |]; try contradiction; cbn [desk_decide]; try (left; split; [exact O|exact U]).
      destruct (run_server d e x None) as [|w n|] eqn:R; [left; split; auto| |left; split; [exact O|exact I]].
      right. exists d, e, x, w, n.
      assert (T : exists tl, whole e x n w = w ++ tl) by (destruct n; cbn [whole]; [exists []; now rewrite app_nil_r|exists []; now rewrite app_nil_r|eauto]).
      destruct T as (tl & T). exists tl. split; [exact R|]. split; [exists []; rewrite app_nil_r; congruence|]. now rewrite O, T.
    + right. destruct k as [e0 x0 p0|x0 p0|[|b u] a| |]; cbn [desk_decide]; try (exists d0, e, x, w, n, tl; auto; fail).
      * rewrite app_nil_r in E. destruct (run_server d e0 x0 p0) as [|w1 n1|]; [exists d0, e, x, w, n, tl; rewrite app_nil_r; auto| |exists d0, e, x, w, n, tl; rewrite app_nil_r; auto].
        exists d0, e, x, w, n, (tl ++ whole e0 x0 n1 w1). rewrite E, app_assoc. auto.
      * exists d0, e, x, w, n, tl. split; [exact R|]. split; [exact B|]. now destruct a.
  - destruct IH as [[O U]|H].
    + destruct k as [| |[|b u] a| |]; try discriminate D; destruct U.
    + right. destruct k as [| |[|b u] a| |]; try discriminate D. injection D as <-. eapply More; [reflexivity|reflexivity| |exact H]. cbn [desk_did]. exists []. now rewrite firstn_skipn, app_nil_r.
  - destruct IH as [[O U]|H].
    + left. destruct k as [| x [p|] |[|b u] a| |]; try discriminate D; try contradiction. split; [now rewrite out_snoc, app_nil_r|]. cbn in U |- *. now rewrite in_snoc, <- U.
    + right. destruct k as [| x p |[|b u] a| |]; try discriminate D; (eapply More; [reflexivity|reflexivity| |exact H]); cbn; eauto.
  - destruct IH as [[O U]|H].
    + left. destruct k as [| x [p|] |[|b u] a| |]; try discriminate D; try contradiction. destruct e; [contradiction|..]; (split; [now rewrite out_snoc, app_nil_r|cbn in U |- *; now rewrite in_snoc, app_nil_r]).
    + right. destruct k as [| x p |[|b u] a| |]; try discriminate D; (eapply More; [reflexivity|reflexivity| |exact H]); cbn; destruct e; eauto.
Qed.

(** ** The message *)
Lemma reply_framed q cl r w k : reply q cl = (r, w, k) -> framed (req_method q) r.
Proof.
  unfold reply. cbv zeta. destruct (policy q) as [p|].
  - intros [= <- _ _]. destruct p, cl; first [right; right; left; vm_compute; discriminate|right; left; unfold no_body; cbn [problem_reply rsp_status code]; now destruct (bytes_eqb _ s_HEAD)].
  - destruct (bytes_eqb (req_method q) s_CONNECT) eqn:C; [intros [= <- _ _]; left; unfold tunnel; now rewrite C|].
    destruct (can_upgrade q); [intros [= <- _ _]; left; unfold tunnel; now rewrite orb_true_r|].
    destruct (bytes_eqb (req_method q) s_HEAD) eqn:H; [intros [= <- _ _]; right; left; unfold no_body; now rewrite H|].
    destruct (_ && _); intros [= <- _ _]; destruct cl; first [right; right; left; discriminate|do 3 right; reflexivity].
Qed.
Lemma framed_message f m r : framed m r -> framed m (message f r).
Proof. unfold framed. rewrite same_status, (proj1 (same_lengths f r)), (proj2 (same_lengths f r)). auto. Qed.
Theorem first_answer d e x w n a cl0 u : run_server d e x None = Output w n -> ReqOctets strict u a cl0 -> begins x u ->
  exists m r k, RspOctets rstrict m w r k /\ framed (req_method a) r.
Proof.
  intros R U (y & B). unfold run_server, drive_with, server in R.
  assert (Hu : RspOctets rstrict (req_method a) (rser interim100) interim100 CKeep).
  { assert (O : rser_ok (req_method a) interim100 = true) by (unfold rser_ok, rframe_ok, bodiless, no_cl, no_body, tunnel; destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); reflexivity).
    pose proof (octets_of _ _ O) as A. unfold tunnel in A. destruct (bytes_eqb _ s_CONNECT); exact A. }
  assert (Hf : framed (req_method a) interim100) by (right; left; unfold no_body; now destruct (bytes_eqb _ s_HEAD)).
  destruct (server_says reader e x) as [q z c|[st|]| |] eqn:E; try discriminate R.
  - assert (q = a) as ->.
    { pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as V. rewrite E in V. inversion V as [q0 r0 c0 Rq| | | |]; subst. pose proof (proj2 U []) as Us. rewrite <- app_assoc in Us.
      exact (request_exact _ _ _ _ Us _ _ _ _ (req_more _ _ _ _ _ (y ++ []) Rq)). }
    unfold dispatch in R. destruct (reply a (connection_close a c)) as [[r v] k] eqn:Rp. cbv beta iota in R.
    destruct (owes_100 a None); [injection R as <- _; exists (req_method a), (message (timestamp d) interim100), CKeep; split; [apply (wire_ok (timestamp d)); assumption|now apply framed_message]|].
    assert (W : w = wire (timestamp d) r v) by (destruct (follow _ z k); cbn [route] in R; congruence). rewrite W.
    pose proof (reply_framed _ _ _ _ _ Rp) as Fr. destruct (reply_good _ _ _ _ _ Rp) as [Wr _]. inversion Wr; subst;
      [|match goal with T : Wrote _ _ [] _ _ _ |- _ => destruct (wrote_some _ _ _ _ _ _ T eq_refl) end].
    match goal with O : RspOctets _ _ _ _ _ |- _ => exists (req_method a), (message (timestamp d) r); eexists; split; [exact (wire_ok (timestamp d) _ _ _ _ O)|now apply framed_message] end.
  - injection R as <- _. pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as V. rewrite E in V.
    assert (O : RspOctets rstrict Conditional.s_GET (rser (bare_answer st)) (bare_answer st) CClose /\ framed (req_method a) (bare_answer st)).
    { destruct (says_status _ _ _ _ E) as (j & J & Ij). injection J as <-. destruct Ij as [<-|[<-|[<-|[]]]]; (split; [match goal with |- RspOctets _ _ _ ?r _ => exact (octets_of Conditional.s_GET r eq_refl) end|right; right; left; discriminate]). }
    destruct O as [O F]. exists Conditional.s_GET, (message (timestamp d) (bare_answer st)), CClose. split; [apply (wire_ok (timestamp d)); assumption|now apply framed_message].
  - unfold wait_with in R. destruct (preview x) as [q|]; [|discriminate R]. destruct (early_reply x) as [[r cl]|] eqn:Er; [|discriminate R].
    assert (Rr : r = early413 \/ r = interim100) by (unfold early_reply in Er; destruct (preview x) as [q1|]; [|discriminate Er]; destruct (_ && _); [injection Er as <- _; auto|]; destruct (expects_continue q1); [injection Er as <- _; auto|discriminate Er]).
    assert (W : w = wire (timestamp d) r (rser r)) by (destruct cl; congruence). rewrite W. destruct Rr as [-> | ->].
    + exists Conditional.s_GET, (message (timestamp d) early413), CClose. split; [apply (wire_ok (timestamp d)); exact (octets_of Conditional.s_GET early413 eq_refl)|]. apply framed_message. right. right. left. discriminate.
    + exists (req_method a), (message (timestamp d) interim100), CKeep. split; [apply (wire_ok (timestamp d)); assumption|now apply framed_message].
Qed.

(** ** Read by the other end *)
Theorem first_framed ro e mq m o r0 k0 tl x y r z k : RspOctets rstrict m o r0 k0 -> framed mq r0 -> x ++ y = o ++ tl ->
  ClientSays ro e mq x (CRead r z k) -> framed mq r.
Proof.
  intros O F E C. inversion C as [r1 x' c H| | | | |]; subst. inversion H as [x0 maj mi st rs fs x1 bd tr x2 c0 c1 Hh Mj _ _]; subst.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & Nu & Hz).
  pose proof (proj2 (O false) tl) as R1. cbv beta in R1. rewrite <- E in R1. apply (Resp_mono rstrict rlenient (rprofile_le_strict rlenient)) in R1.
  inversion R1 as [x3 maj3 mi3 st3 rs3 fs3 x4 bd3 tr3 x5 c3 c4 Hh3 Mj3 _ _]; subst.
  specialize (Hz (x1 ++ y)). rewrite app_assoc in Hz. destruct (HFGiven.rhead_one _ _ _ _ _ _ _ _ _ _ _ Hh3 Hz) as (_ & Es & _ & Sm & _).
  exact (framed_sim mq _ _ (Es : rsp_status (mkResponse (1, mi3) st3 rs3 fs3 bd3 tr3) = rsp_status (mkResponse (1, mi) st rs fs bd tr)) Sm F).
Qed.
