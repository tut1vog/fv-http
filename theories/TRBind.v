(** * SD-2.0-VI: what a server is bound to by what it has written
      (SD2-F28, SD2-F29)

    [TRHop.C_more] says of a response that is written in part that there is
    more of it, and it says so by looking at the whole of the text the
    server means to write.  Here the same is had from the octets that were
    written and from the method the server answers, and from nothing that
    is still to come.  And where the server is held to an end, that end is
    there by then.

    Any rule by which the server reads requests will do for these.

    - [Answer_to]: a text that a server may write for a method, whether it
      ends itself or with the connection;
    - [none_whole], [always_more]: whatever the server goes on to write,
      for it to be an answer it goes on beyond a proper part of a text
      that ends itself;
    - [settled_there], [settled_one]: every response was made for one
      method, and that is had from the server's events before it;
    - [more_run]: [C_more] never binds a server to more than it has said;
    - [whole_when]: when the server is held to an end, exactly;
      [no_end_yet]: never before it closes, if the response is to end with
      the connection; [end_then]: from then on it is; [not_all]: nor
      before all is written, if the response ends itself;
    - [unknown_alike]: where the server could not make out the method,
      which of those it may assume is taken makes no difference. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFGiven HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HXRead Server QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRStandard.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Definition Answer_to (m u : bytes) (r : response) : Prop := (exists k, RspOctets rstrict m u r k) \/ ByClose rstrict m u r.

(** ** More of it *)
Theorem none_whole m m' w y r r' k : Answer_to m (w ++ y) r -> RspOctets rstrict m' (w ++ y) r k -> y <> [] -> ~ Answer_to m w r'.
Proof.
  intros A F Ny [(k' & W)|W]; [|exact (Ny (proj2 (close_whole _ _ _ _ _ _ _ W F)))]. destruct A as [(k1 & A)|A]; [exact (Ny (rsp_not_early _ _ _ _ _ _ _ _ _ W A))|].
  refine (not_close _ _ _ _ _ _ _ _ y [] W A _ (rprofile_le_lenient _) _); [now rewrite app_nil_r|]. intros x r0. apply byclose_mono.
Qed.
Corollary always_more m m' w y r k : Answer_to m (w ++ y) r -> RspOctets rstrict m' (w ++ y) r k -> y <> [] -> forall z r', Answer_to m (w ++ z) r' -> z <> [].
Proof. intros A F Ny z r' A' ->. rewrite app_nil_r in A'. exact (none_whole _ _ _ _ _ _ _ A F Ny A'). Qed.

(** ** The method that could not be made out *)
Theorem unknown_alike m m' u r0 k : m <> s_HEAD -> m <> s_CONNECT -> m' <> s_HEAD -> m' <> s_CONNECT -> RspOctets rstrict m u r0 k -> RspOctets rstrict m' u r0 k.
Proof.
  intros A B A' B' U e. destruct (U e) as [U1 U2]. split; [exact U1|]. intros z. specialize (U2 z). cbv beta in *.
  assert (T : tunnel m (rsp_status r0) = tunnel m' (rsp_status r0) /\ no_body m (rsp_status r0) = no_body m' (rsp_status r0)).
  { unfold tunnel, no_body. assert (Q : forall x y, x <> y -> bytes_eqb x y = false) by (intros x y N; destruct (bytes_eqb x y) eqn:E; [now apply bytes_eqb_eq in E|reflexivity]). rewrite (Q _ _ A), (Q _ _ A'), (Q _ _ B), (Q _ _ B'). auto. }
  destruct T as [T N]. inversion U2 as [? maj minor st rs fs x1 b tr ? c0 ? H M Bd K]; subst. cbn [rsp_status] in T, N. exact (Rs_intro _ _ _ _ 1 minor st rs fs x1 b tr z c0 k H eq_refl (rbody_method _ _ _ _ _ _ _ _ _ _ _ _ T N Bd) K).
Qed.

(** ** In an execution *)
Section Runs.
Variables (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation Run := (QARead.Run r c d).
Lemma logged_snoc t e : logged (t ++ [e]) = logged t ++ logged [e].
Proof. unfold logged. now rewrite flat_map_app. Qed.
Lemma logs t k s : Run t (k, s) -> s_log s = logged t /\ forall q, s_mode s = Bodying q -> heading t = Some q.
Proof.
  remember (k, s) as b eqn:Eb. intros R. revert k s Eb. induction R as [|t [k0 s0] e b' R IH S]; intros k s Eb; [injection Eb as <- <-; split; [reflexivity|discriminate]|]. subst b'. destruct (IH _ _ eq_refl) as [L H].
  destruct S as (O & E & _). injection E as -> ->. rewrite logged_snoc. unfold heading in *. rewrite fold_left_app. cbn [fold_left]. unfold Asks in O. cbn [fst snd] in O.
  destruct e; cbn [sapply s_log s_mode logged flat_map app server_ev asks] in *; rewrite ?app_nil_r, ?L; (split; [reflexivity|]); try exact H; intros q0 M; unfold SAsks in O; cbn [asks Reads] in O; try discriminate M; try (destruct cl; [discriminate M|exact (H _ M)]).
  - destruct O as ((_ & N & _) & _). destruct (N _ M).
  - now injection M as ->.
  - destruct O as ((_ & N & _) & _). destruct (N _ M).
Qed.
Lemma insts_text i o a ws us g m : Cut m ws us -> In g (insts i o a ws us) -> Answer_to m (ri_text g) (ri_rsp g).
Proof. intros C I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _). exact (cut_in _ _ _ _ _ _ C N1 N2). Qed.
Lemma settled_step t e b b' g : Run t b -> Step r c d b e b' -> In g (ev_gens e) -> exists m, method_at t e g = Some m /\ Answer_to m (ri_text g) (ri_rsp g).
Proof.
  destruct b as [k s]. intros R (_ & _ & Fa) I. destruct (logs _ _ _ R) as [L H].
  assert (A : forall i gs, HFXRun.Answers s i gs -> In g gs -> exists m, option_map amethod (nth_error (logged t) (ri_group g)) = Some m /\ Answer_to m (ri_text g) (ri_rsp g)).
  { intros i gs (_ & _ & E & en & N & C) J. rewrite E in J. rewrite (insts_group _ _ _ _ _ _ J), <- L, N. exists (amethod en). split; [reflexivity|exact (insts_text _ _ _ _ _ _ _ C J)]. }
  destruct e; try contradiction I; cbn [xfacts fst snd ev_gens] in *; [exact (A _ _ Fa I)|exact (A _ _ Fa I)|].
  destruct I as [<-|[]]. destruct Fa as (_ & _ & _ & _ & _ & q & M & C). exists (req_method q). cbn. rewrite (H _ M). split; [reflexivity|exact (cut_in _ _ _ 0 _ _ C eq_refl eq_refl)].
Qed.
Theorem settled_there t b g : Run t b -> In g (gens t) -> exists m, Settled t g m /\ Answer_to m (ri_text g) (ri_rsp g).
Proof.
  intros R I. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->). destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S).
  destruct (settled_step _ _ _ _ _ R0 S Ig) as (m & M & A). exists m. split; [exists t1, e, t2; auto|exact A].
Qed.
Theorem settled_one t b g m m' : Run t b -> Settled t g m -> Settled t g m' -> m = m'.
Proof.
  intros R (t1 & e & t2 & E & I & M) (u1 & e' & u2 & E' & I' & M'). pose proof (gens_key _ _ _ _ _ (run_any _ _ _ _ _ R)) as Nd. apply NoDup_map_inv in Nd.
  assert (X : t1 = u1 /\ e = e').
  { rewrite E in E'. assert (G : forall (l : list xev) x l' y z, l ++ x :: l' ++ y :: z = t -> In g (ev_gens x) -> In g (ev_gens y) -> False).
    { intros l x l' y z Et Ix Iy. rewrite <- Et in Nd. unfold gens in Nd. rewrite flat_map_app in Nd. cbn [flat_map] in Nd. rewrite flat_map_app in Nd. cbn [flat_map] in Nd. apply NoDup_app_remove_l in Nd.
      apply in_split in Ix as (a1 & a2 & Ex). rewrite Ex in Nd. rewrite <- app_assoc in Nd. cbn [app] in Nd. apply NoDup_remove_2 in Nd. apply Nd. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. now left. }
    apply app_eq_app in E' as (z & [[A B]|[A B]]); destruct z as [|x z].
    - rewrite app_nil_r in A. injection B as -> _. auto.
    - exfalso. injection B as <- B. refine (G u1 e' z e t2 _ I' I). rewrite E, A, <- app_assoc. reflexivity.
    - rewrite app_nil_r in A. injection B as -> _. auto.
    - exfalso. injection B as <- B. refine (G t1 e z e' u2 _ I I'). rewrite E. f_equal. f_equal. symmetry. exact B. }
  destruct X as [<- <-]. congruence.
Qed.

(** ** Bound to more, and to an end *)
Theorem more_run t b g : Run t b -> In g (gens t) -> Framed g -> exists m, Settled t g m /\ Answer_to m (ri_text g) (ri_rsp g) /\
  forall w y, ri_text g = w ++ y -> y <> [] -> forall z r', Answer_to m (w ++ z) r' -> z <> [].
Proof.
  intros R I (m' & k' & F). destruct (settled_there _ _ _ R I) as (m & M & A). exists m. split; [exact M|]. split; [exact A|]. intros w y E Ny. rewrite E in A, F. exact (always_more _ _ _ _ _ _ A F Ny).
Qed.
(** Held to an end: all is written of a response that ends itself, or the
    server has closed and what it wrote is a response that ends so. *)
Theorem whole_when t g z : Commits t g z Whole <->
  (exists m k, Settled t g m /\ RspOctets rstrict m (ri_text g) (ri_rsp g) k /\ stop g <= wrote_ t /\ z = stop g) \/
  (exists m r0, Settled t g m /\ ByClose rstrict m (put_of t g) r0 /\ ri_at g < wrote_ t /\ In XsShut t /\ z = Nat.min (stop g) (wrote_ t)).
Proof.
  split.
  - intros C. inversion C as [| |m k M F L|m r0 M B L S]; subst; [left|right]; eauto 10.
  - intros [(m & k & M & F & L & ->)|(m & r0 & M & B & L & S & ->)]; [exact (C_done _ _ _ _ M F L)|exact (C_shut _ _ _ _ M B L S)].
Qed.
Theorem no_end_yet t b g m r0 z : Run t b -> Settled t g m -> ByClose rstrict m (ri_text g) r0 -> ~ In XsShut t -> ~ Commits t g z Whole.
Proof.
  intros R M B N C. apply whole_when in C as [(m' & k & M' & F & _)|(? & ? & _ & _ & _ & S & _)]; [|exact (N S)]. rewrite (settled_one _ _ _ _ _ R M' M) in F.
  refine (not_close _ _ _ _ _ _ _ _ [] [] F B eq_refl (rprofile_le_lenient _) _). intros x r1. apply byclose_mono.
Qed.
Theorem end_then t g m r0 : Settled t g m -> ByClose rstrict m (put_of t g) r0 -> ri_at g < wrote_ t -> In XsShut t -> Commits t g (Nat.min (stop g) (wrote_ t)) Whole.
Proof. exact (C_shut t g m r0). Qed.
Theorem not_all t b g m k z : Run t b -> Settled t g m -> RspOctets rstrict m (ri_text g) (ri_rsp g) k -> wrote_ t < stop g -> ~ Commits t g z Whole.
Proof.
  intros R M F L C. apply whole_when in C as [(? & ? & _ & _ & L' & _)|(m' & r0 & M' & B & L1 & _)]; [lia|]. unfold put_of in B. rewrite <- (firstn_skipn (wrote_ t - ri_at g) (ri_text g)) in F.
  destruct (close_whole _ _ _ _ _ _ _ B F) as [_ Z]. apply (f_equal (@List.length _)) in Z. rewrite length_skipn in Z. unfold stop in L. cbn in Z. lia.
Qed.
End Runs.
