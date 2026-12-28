(** * QA-I, QA02 and QA07 (file QAFrame): on a connection of HF-X the two
      ends always divide the requests alike

    The rules of a connection ([HFClientConn.KStep], [HFServerConn.SStep])
    are closed relations: the client writes requests that conform, and the
    server takes a request as HF reads one.  Hence:

    - [cut_alike]: before each entry that lets the server read on, it
      stands where the client's request of that number begins;
    - [takes_whole]: in every execution, whatever the two configurations,
      each request that the server takes is exactly the octets of the
      client's request of that number;
    - [never_misframed]: so no execution of HF-X has a server that takes
      octets which are not one request of the client's.

    This is right for HTTP as specified, and is what a proof about the
    protocol uses.  It is also a bound on what a difference can be made
    of.  An implementation that divides the octets in another way has an
    execution that no execution of [HFXRun.XRun] corresponds to
    ([no_cover]), whatever program the intermediary is given
    ([no_program]: the upstream connections of [HFXProxy.PRun] are these
    connections).  Such a difference has to replace a rule of the
    connection; the parameters that HF-X has do not reach it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Facts Spec SpRun Response HFOctets HFServerRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The octets read, entry by entry *)
Definition Text (q : request) (u : bytes) : Prop := exists cl, ReqOctets strict u q cl.
Lemma text_reads q u v : Text q u -> exists cl, Req strict (u ++ v) q v cl.
Proof. intros (cl & U). exists cl. exact (proj2 U v). Qed.

Theorem cut_alike px lim lv l : forall x z qs us b, Sequence px lim lv x l Reading z -> Forall2 Text qs us -> x ++ b = concat us ->
  length l <= length us /\ x = concat (firstn (length l) us) ++ z.
Proof.
  induction l as [|a l IH]; intros x z qs us b H F E.
  - cbn. split; [lia|]. inversion H; subst; reflexivity.
  - apply reading_uncons in H as (r & A & K). destruct F as [|q u qs us U F].
    { exfalso. cbn in E. apply app_eq_nil in E as [-> _]. destruct a as [q|st a|a]; [| |exact A].
      - destruct A as (c & R). apply req_octets in R as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction.
      - destruct (passed_by_cut _ _ _ A) as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    cbn [concat] in E. destruct (text_reads q u (concat us) U) as (cl & R0). rewrite <- E in R0.
    assert (Er : r ++ b = concat us).
    { destruct a as [q'|st a|a]; [| |destruct A].
      - destruct A as (c & R). symmetry. exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R))).
      - exact (passed_end strict _ _ _ _ _ eq_refl R0 (passed_more _ _ b (passed_by_passed _ _ _ A))). }
    destruct (IH _ _ _ _ _ K F Er) as (L & Ex). cbn [length firstn concat]. split; [lia|].
    rewrite <- Er, app_assoc in E. apply app_inv_tail in E. rewrite E, <- app_assoc. f_equal. exact Ex.
Qed.
(** The content of a request that is awaited: the place is the same. *)
Lemma bodying_reading px lim lv x l q z : Sequence px lim lv x l (Bodying q) z -> Sequence px lim lv x l Reading z.
Proof.
  intros H. remember (Bodying q) as m eqn:M. induction H; try discriminate M.
  - eapply Q_take; eauto.
  - eapply Q_pass; eauto.
  - apply Q_here.
Qed.

(** ** On every execution *)
Definition SameSpan (y : qinst) (x : taking) : Prop := tk_from x = qi_at y /\ tk_to x = qi_at y + length (qi_text y).
Lemma qinsts_at qs : forall us i a n u, length qs = length us -> nth_error us n = Some u ->
  exists q, nth_error (qinsts i a qs us) n = Some (mkQinst (i + n) q u (a + length (concat (firstn n us)))).
Proof.
  induction qs as [|q qs IH]; intros [|u0 us] i a n u L N; try discriminate L; destruct n as [|n]; try discriminate N; cbn [nth_error qinsts firstn concat] in *.
  - injection N as ->. exists q. cbn. rewrite !Nat.add_0_r. reflexivity.
  - destruct (IH us (S i) (a + length u0) n u ltac:(cbn in L; lia) N) as (q' & E). exists q'. rewrite E, length_app. do 2 f_equal; lia.
Qed.

Lemma take_whole c d t b i q a e m due b' : XRun c d t b -> XStep c d b (XsTake i (Took q) a e m due) b' ->
  exists y, nth_error (begun t) i = Some y /\ SameSpan y (mkTaking i (Took q) a e).
Proof.
  destruct b as [k s]. intros R (O & _ & Fa). cbn [xfacts fst snd] in Fa. destruct Fa as (-> & -> & Le).
  destruct (begun_sent _ _ _ _ _ R) as (us & Lu & Eb & Ec & Fu). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & R2 & (w & Bw) & _).
  pose proof (server_log _ _ R2) as Q. cbn [Occurs SOccurs fst snd] in O. destruct O as ((_ & Rd & _) & _).
  assert (Rq : exists cl, Req lenient_req (s_in s) q (skipn (e - spos s) (s_in s)) cl /\ Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (s_log s) Reading (s_in s)).
  { inversion Rd; subst; match goal with M : _ = s_mode s |- _ => rewrite <- M in Q end; eexists; (split; [eassumption|]); [exact Q|exact (bodying_reading _ _ _ _ _ _ _ Q)]. }
  destruct Rq as (cl & Rq & Sq). assert (E : s_all s ++ (w ++ c_left k) = concat us) by (rewrite Ec, Bw, app_assoc; reflexivity).
  destruct (cut_alike _ _ _ _ _ _ _ _ _ Sq Fu E) as (_ & Al).
  assert (Es : s_in s ++ (w ++ c_left k) = concat (skipn (length (s_log s)) us)).
  { rewrite Al, <- app_assoc in E. rewrite <- (firstn_skipn (length (s_log s)) us) in E at 2. rewrite concat_app in E. exact (app_inv_head _ _ _ E). }
  assert (Fs : Forall2 Text (skipn (length (s_log s)) (c_sent k)) (skipn (length (s_log s)) us)).
  { clear - Fu. revert us Fu. generalize (c_sent k). induction (length (s_log s)) as [|n IH]; intros l us F; [exact F|]. destruct F; [constructor|exact (IH _ _ F)]. }
  destruct (skipn (length (s_log s)) us) as [|u vs] eqn:Ev.
  { exfalso. cbn in Es. apply app_eq_nil in Es as [Z _]. rewrite Z in Rq. apply req_octets in Rq as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
  inversion Fs as [|q0 ? qs ? U _]; subst. cbn [concat] in Es. destruct (text_reads _ _ (concat vs) U) as (cl0 & R0). rewrite <- Es in R0.
  pose proof (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ (w ++ c_left k) Rq))) as Er.
  assert (N : nth_error us (length (s_log s)) = Some u) by (rewrite <- (firstn_skipn (length (s_log s)) us), Ev; rewrite nth_error_app2 by (rewrite length_firstn; lia);
    assert (Z : length (s_log s) < length us) by (apply (f_equal (@length _)) in Ev; rewrite length_skipn in Ev; cbn in Ev; lia); rewrite length_firstn, Nat.min_l, Nat.sub_diag by lia; reflexivity).
  destruct (qinsts_at _ _ 0 0 _ _ Lu N) as (q1 & Ny). rewrite Eb. eexists. split; [exact Ny|]. cbn [SameSpan tk_from tk_to qi_at qi_text Nat.add].
  assert (Sp : spos s = length (concat (firstn (length (s_log s)) us))) by (unfold spos; rewrite Al at 1; rewrite length_app; lia).
  split; [exact Sp|]. apply (f_equal (@length _)) in Es. rewrite Er, !length_app in Es. unfold spos in *. rewrite length_skipn in Es.
  assert (length (s_in s) <= length (s_all s)) by (rewrite Al, length_app; lia). cbn [tk_to qi_at qi_text]. lia.
Qed.
Theorem takes_whole c d t b x q : XRun c d t b -> In x (takes t) -> tk_entry x = Took q -> exists y, nth_error (begun t) (tk_num x) = Some y /\ SameSpan y x.
Proof.
  intros R. revert x. induction R as [|t b e b' R IH S]; intros x I T; [destruct I|]. unfold takes in I. rewrite flat_snoc in I. unfold begun. rewrite flat_snoc.
  apply in_app_or in I as [I|I].
  - destruct (IH _ I T) as (y & N & A). exists y. split; [|exact A]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. unfold begun in N. congruence.
  - destruct e; cbn [ev_takes] in I; try destruct I as [<-|[]]; try destruct I. cbn [tk_entry] in T. subst en. destruct (take_whole _ _ _ _ _ _ _ _ _ _ _ R S) as (y & N & A).
    exists y. split; [|exact A]. cbn [tk_num]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. unfold begun in N. congruence.
Qed.

(** ** What no execution of HF-X shows *)
Definition Misframed (t : list xev) : Prop :=
  exists x q, In x (takes t) /\ tk_entry x = Took q /\ forall y, In y (begun t) -> ~ SameSpan y x.
Theorem never_misframed c d t b : XRun c d t b -> ~ Misframed t.
Proof. intros R (x & q & I & T & N). destruct (takes_whole _ _ _ _ _ _ R I T) as (y & Y & A). exact (N y (nth_error_In _ _ Y) A). Qed.

(** Of an execution [e] of anything else, of which [misframed] says that a
    server took octets that are not one request, no correspondence that
    keeps the fact has a history in HF-X. *)
Theorem no_cover {E : Type} (misframed : E -> Prop) (R : E -> list xev -> Prop) :
  (forall e t, R e t -> misframed e -> Misframed t) -> forall e, misframed e -> ~ exists c d t b, XRun c d t b /\ R e t.
Proof. intros K e M (c & d & t & b & X & Y). exact (never_misframed _ _ _ _ X (K _ _ Y M)). Qed.
(** The connections behind an intermediary are no exception, for any
    front and any program. *)
Theorem no_program (F : front) (G : program F) cu su d0 t s c : PRun G cu su d0 t s -> ~ Misframed (up_ev c t).
Proof.
  intros R. destruct (up_proj _ _ _ _ _ _ _ R) as (U & N). destruct (nth_error (p_up s) c) as [b|] eqn:E; [exact (never_misframed _ _ _ _ (U _ _ E))|].
  apply nth_error_None in E. rewrite (N _ E). intros (x & q & I & _). destruct I.
Qed.
