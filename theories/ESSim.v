(** * ES05-ES07 (file ESSim): the asynchronous runs against [KStep]

    ES05, the simulation relation [SimR a K] between an asynchronous
    state [a] and a synchronous one [K = (y, s)] of [SDTransJoint.KStep]:
    - hop 2 is the same state: [s = ab a];
    - the synchronous front [y] lags behind: there is a path [pend] of
      front steps ([Path], each [Stp1]) from [y] to the asynchronous front
      [ax a];
    - [y]'s hop-1 commits are exactly the requests whose forwards hop 2
      has received: [got (s1 y) = firstn |W| (got (s1 (ax a)))].
    The synchronous front is held back until its commit's forward has
    been written, which is the moment [KW] needs.

    The labelled form [KL] of [KStep] ([kl_kstep], [kstep_kl]: the same
    relation) and its runs [KRun] ([krun_reachh], [reachh_krun]: the
    same runs as [ReachH k0 KStep]).

    ES06 [es_sim]: every finite asynchronous run [t] reaching [a] has a
    synchronous run [tk] reaching some [K] with [SimR a K], the same hop-2
    events ([hevs tk = hevs t]) and a front that has taken a prefix of
    the asynchronous front's steps ([fsteps tk ++ pend = fsteps t]).
    The proof builds [tk] step by step (a forward simulation): front
    steps and enqueues of the asynchronous run are stuttered, a hop-2
    reader step is copied, and a dequeue-and-write replays the pending
    front steps up to and including the one that committed the written
    request ([replay]) and ends with that step taken as [KW].
    Nothing about the simulation is assumed: it is proved from the two
    step relations and [ESAsync.es_qinv].

    [es_embed]: conversely every synchronous run is an asynchronous run
    with the same labels ([KW] = commit, enqueue, dequeue-and-write), so
    the asynchronous semantics is a conservative extension.

    ES07 [es_drained]: at a drained state ([Drained]: empty queue, every
    commit handed over) the asynchronous state itself, front and hop 2,
    is the end of a synchronous run with the same hop-2 events and the
    same front steps ([catchup]); [es_drained_reach] in [ReachH] form,
    so every theorem of [SDTransJoint] about [ReachH k0 KStep] applies to
    it verbatim. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace SDObsJoint SDTransJoint ESAsync.
Import ListNotations.

Section Sim.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (P3 : qwrite -> Prop) (mr3 : mreader request byte).
  Hypothesis X0 : s_got _ _ _ (s1 x0) = [].

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).
  Local Abbreviation KS := (KStep X StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation K0 := (k0 X x0).
  Local Abbreviation ARun := (ARun X x0 StpX s1 fwd wb3 P3 mr3).
  Local Abbreviation ast := (ast X).
  Local Abbreviation obs := (obs X).
  Local Abbreviation Stp1 := (Stp1 X StpX s1).
  Local Abbreviation fsteps := (fsteps X).
  Local Abbreviation hevs := (hevs X).

  (** ** The labelled synchronous step *)
  Inductive KL : X * St -> list obs -> X * St -> Prop :=
  | KLF x x' s : StpX x x' -> got (s1 x') = got (s1 x) -> KL (x, s) [OF x x'] (x', s)
  | KLW x x' s s' q : StpX x x' -> got (s1 x') = got (s1 x) ++ [q] -> Step3 s (EWrite qwrite (fwd q)) s' ->
      KL (x, s) [OF x x'; OH (EWrite qwrite (fwd q))] (x', s')
  | KLB x s s' e : bev e -> Step3 s e s' -> KL (x, s) [OH e] (x, s').

  Lemma kl_kstep K o K' : KL K o K' -> KS K K'.
  Proof. destruct 1; [eapply KF|eapply KW|eapply KB]; eassumption. Qed.

  Lemma kstep_kl K K' : KS K K' -> exists o, KL K o K'.
  Proof. destruct 1; eexists; [eapply KLF|eapply KLW|eapply KLB]; eassumption. Qed.

  Inductive KRun : X * St -> list obs -> Prop :=
  | KR0 : KRun K0 []
  | KRS K K' t o : KRun K t -> KL K o K' -> KRun K' (t ++ o).

  Theorem krun_reachh K t : KRun K t -> exists h, ReachH _ K0 KS K h.
  Proof.
    induction 1 as [|K K' t o _ (h & H) St]; [exists []; constructor|].
    eexists. eapply RHS; [exact H|exact (kl_kstep _ _ _ St)].
  Qed.

  Theorem reachh_krun K h : ReachH _ K0 KS K h -> exists t, KRun K t.
  Proof.
    induction 1 as [|K K' h _ (t & H) St]; [exists []; constructor|].
    destruct (kstep_kl _ _ St) as (o & L). eexists. eapply KRS; eassumption.
  Qed.

  (** ** Paths of front steps *)
  Inductive Path : X -> list (X * X) -> X -> Prop :=
  | P0 y : Path y [] y
  | PS y y' l z : Stp1 y y' -> Path y' l z -> Path y ((y, y') :: l) z.

  Lemma path_snoc y l z z' : Path y l z -> Stp1 z z' -> Path y (l ++ [(z, z')]) z'.
  Proof.
    induction 1 as [y|y y' l z S _ IH]; intros S'.
    - cbn. econstructor; [exact S'|constructor].
    - cbn. econstructor; [exact S|exact (IH S')].
  Qed.

  Lemma path_got y l z : Path y l z -> exists d, got (s1 z) = got (s1 y) ++ d.
  Proof.
    induction 1 as [y|y y' l z (_ & G) _ (d & IH)]; [exists []; rewrite app_nil_r; reflexivity|].
    destruct G as [G|(r & G)]; rewrite G in IH; [exists d; exact IH|]. exists (r :: d). rewrite IH, <- app_assoc. reflexivity.
  Qed.

  Definition ofs (l : list (X * X)) : list obs := map (fun p => OF (fst p) (snd p)) l.

  Lemma fsteps_ofs l : fsteps (ofs l) = l.
  Proof. induction l as [|[a b] l IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
  Lemma hevs_ofs l : hevs (ofs l) = [].
  Proof. induction l as [|[a b] l IH]; [reflexivity|]. exact IH. Qed.
  Lemma hevs_of x x' : hevs [OF x x'] = []. Proof. reflexivity. Qed.
  Lemma fsteps_of x x' : fsteps [OF x x'] = [(x, x')]. Proof. reflexivity. Qed.
  Lemma hevs_oh e : hevs [OH e] = [e]. Proof. reflexivity. Qed.
  Lemma fsteps_oh e : fsteps [OH e] = []. Proof. reflexivity. Qed.
  Lemma hevs_nil : hevs [] = []. Proof. reflexivity. Qed.
  Lemma fsteps_nil : fsteps [] = []. Proof. reflexivity. Qed.

  (** ** ES05: the simulation relation *)
  Definition SimR (a : ast) (K : X * St) : Prop :=
    snd K = ab X a /\ (exists pend, Path (fst K) pend (ax X a)) /\
    got (s1 (fst K)) = firstn (length (fwds (ab X a))) (got (s1 (ax X a))).

  (** Replaying the pending front steps up to the commit of [r]. *)
  Lemma replay y pend x s s' tk r rest :
    KRun (y, s) tk -> Path y pend x -> got (s1 x) = got (s1 y) ++ r :: rest ->
    Step3 s (EWrite qwrite (fwd r)) s' ->
    exists y' pre pend', pend = pre ++ pend' /\ Path y' pend' x /\ got (s1 y') = got (s1 y) ++ [r] /\
      KRun (y', s') (tk ++ ofs pre ++ [OH (EWrite qwrite (fwd r))]).
  Proof.
    intros Hk Hp. revert tk Hk. induction Hp as [y|y y1 l z (Sy & G) Hl IH]; intros tk Hk Gz W.
    - exfalso. apply (f_equal (@length _)) in Gz. rewrite length_app in Gz. cbn in Gz. lia.
    - destruct G as [G|(r' & G)].
      + assert (Hk1 : KRun (y1, s) (tk ++ [OF y y1])) by (eapply KRS; [exact Hk|apply KLF; assumption]).
        rewrite <- G in Gz. destruct (IH _ Hk1 Gz W) as (y' & pre & pend' & -> & Hp' & Gy & Hk').
        exists y', ((y, y1) :: pre), pend'. split; [reflexivity|]. split; [exact Hp'|]. split; [rewrite Gy, G; reflexivity|].
        rewrite <- app_assoc in Hk'. exact Hk'.
      + destruct (path_got _ _ _ Hl) as (d & Gd). rewrite Gd, G, <- app_assoc in Gz. cbn in Gz.
        apply app_inv_head in Gz. injection Gz as <- _.
        exists y1, [(y, y1)], l. split; [reflexivity|]. split; [exact Hl|]. split; [exact G|].
        eapply KRS; [exact Hk|]. apply KLW; assumption.
  Qed.

  (** ** ES06: every finite asynchronous run has a synchronous run behind it *)
  Theorem es_sim a t : ARun a t ->
    exists K tk pend, KRun K tk /\ SimR a K /\ Path (fst K) pend (ax X a) /\
      hevs tk = hevs t /\ fsteps tk ++ pend = fsteps t.
  Proof.
    intros H. induction H as [|a a' t o H IH St].
    - exists K0, [], []. split; [constructor|]. unfold k0, a0; cbn [fst snd ab ax].
      split; [split; [reflexivity|split; [exists []; constructor|]]|].
      + cbn. rewrite X0. reflexivity.
      + split; [constructor|auto].
    - destruct IH as ((y & s) & tk & pend & Hk & (Es & _ & Gy) & Hp & Eh & Ef). cbn [fst snd] in *. subst s.
      destruct (proj1 (es_qinv _ _ _ _ _ _ _ _ _ _ H)) as (Ws & E & F & L).
      assert (LW : length (fwds (ab X a)) = length Ws) by (rewrite F, length_map; reflexivity).
      assert (Lws : length Ws <= an X a)
        by (apply (f_equal (@length _)) in E; rewrite length_firstn, length_app in E; lia).
      rewrite hevs_app, fsteps_app.
      destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e B W];
        unfold SimR; cbn [ax aq an ab fst snd] in *.
      + exists (y, s), tk, (pend ++ [(x, x')]). split; [exact Hk|].
        assert (Hp' : Path y (pend ++ [(x, x')]) x') by (apply path_snoc; [exact Hp|split; [exact Sx|left; exact G]]).
        split; [split; [reflexivity|split; [eauto|rewrite G; exact Gy]]|]. split; [exact Hp'|].
        rewrite hevs_of, fsteps_of, app_nil_r, app_assoc, Ef. auto.
      + exists (y, s), tk, (pend ++ [(x, x')]). split; [exact Hk|].
        assert (Hp' : Path y (pend ++ [(x, x')]) x') by (apply path_snoc; [exact Hp|split; [exact Sx|right; eauto]]).
        split; [split; [reflexivity|split; [eauto|]]|].
        { rewrite G, firstn_app_grow by lia. exact Gy. }
        split; [exact Hp'|]. rewrite hevs_of, fsteps_of, app_nil_r, app_assoc, Ef. auto.
      + exists (y, s), tk, pend. split; [exact Hk|]. split; [split; [reflexivity|split; [eauto|exact Gy]]|].
        split; [exact Hp|]. rewrite hevs_nil, fsteps_nil, !app_nil_r. auto.
      + (* dequeue and write: replay the front up to the commit of [r] *)
        assert (Gy' : got (s1 y) = Ws).
        { rewrite Gy, LW. apply (f_equal (firstn (length Ws))) in E.
          rewrite firstn_firstn, Nat.min_l in E by exact Lws. rewrite E, firstn_app, Nat.sub_diag, firstn_O, app_nil_r.
          apply firstn_all. }
        assert (Gx : got (s1 x) = got (s1 y) ++ r :: (q ++ skipn n (got (s1 x)))).
        { rewrite <- (firstn_skipn n (got (s1 x))) at 1. rewrite E, Gy', <- app_assoc. reflexivity. }
        destruct (replay _ _ _ _ _ _ _ _ Hk Hp Gx W) as (y' & pre & pend' & -> & Hp' & Gy2 & Hk').
        destruct (write_fwds _ _ _ _ _ _ W) as (Fw & _).
        exists (y', s'), (tk ++ ofs pre ++ [OH (EWrite qwrite (fwd r))]), pend'. split; [exact Hk'|]. cbn [fst snd].
        split; [split; [reflexivity|split; [eauto|]]|].
        assert (Ln : length Ws + 1 <= n)
          by (pose proof (f_equal (@length _) E) as E'; rewrite length_firstn, length_app in E'; cbn in E'; lia).
        { rewrite Gy2, Gy', Fw, length_app, LW. cbn.
          assert (E2 : firstn (length Ws + 1) (firstn n (got (s1 x))) = Ws ++ [r])
            by (rewrite E, firstn_app, firstn_all2 by lia; replace (length Ws + 1 - length Ws) with 1 by lia; reflexivity).
          rewrite firstn_firstn, Nat.min_l in E2 by exact Ln. symmetry. exact E2. }
        split; [exact Hp'|]. rewrite !hevs_app, !fsteps_app, hevs_ofs, fsteps_ofs, !hevs_oh, !fsteps_oh, Eh.
        split; [reflexivity|]. rewrite !app_nil_r, <- app_assoc, Ef. reflexivity.
      + exists (y, s'), (tk ++ [OH e]), pend. split; [eapply KRS; [exact Hk|apply KLB; assumption]|].
        destruct (bev_fwds _ _ _ _ _ _ B W) as (Fw & _).
        split; [split; [reflexivity|split; [eauto|rewrite Fw; exact Gy]]|]. split; [exact Hp|].
        rewrite hevs_app, fsteps_app, hevs_oh, fsteps_oh, Eh, !app_nil_r. auto.
  Qed.

  (** The same in [ReachH] form: the hop-2 state of every reachable
      asynchronous state is the hop-2 state of a reachable synchronous
      one, whose front is an earlier state of the asynchronous front. *)
  Corollary es_sim_reach a t : ARun a t ->
    exists y h pend, ReachH _ K0 KS (y, ab X a) h /\ Path y pend (ax X a) /\
      got (s1 y) = firstn (length (fwds (ab X a))) (got (s1 (ax X a))).
  Proof.
    intros H. destruct (es_sim a t H) as ((y & s) & tk & pend & Hk & (Es & _ & Gy) & Hp & _).
    cbn [fst snd] in *. subst s. destruct (krun_reachh _ _ Hk) as (h & Hh). exists y, h, pend. auto.
  Qed.

  (** ** The converse embedding: every synchronous run is an asynchronous run *)
  Theorem es_embed K tk : KRun K tk ->
    ARun (AS (fst K) [] (length (got (s1 (fst K)))) (snd K)) tk.
  Proof.
    induction 1 as [|K K' t o H IH St].
    - cbn. rewrite X0. constructor.
    - destruct St as [x x' s Sx G|x x' s s' q Sx G W|x s s' e B W]; cbn [fst snd] in *.
      + rewrite G. eapply ARS; [exact IH|]. apply AF; assumption.
      + assert (A1 : ARun (AS x' [] (length (got (s1 x))) s) (t ++ [OF x x'])) by (eapply ARS; [exact IH|eapply AC; eassumption]).
        assert (Eq : nth_error (got (s1 x')) (length (got (s1 x))) = Some q)
          by (rewrite G, nth_error_app2, Nat.sub_diag by lia; reflexivity).
        assert (A2 : ARun (AS x' [q] (S (length (got (s1 x)))) s) ((t ++ [OF x x']) ++ []))
          by (eapply ARS; [exact A1|]; exact (AE _ _ _ _ _ _ _ x' [] _ s q Eq)).
        assert (A3 : ARun (AS x' [] (S (length (got (s1 x)))) s') (((t ++ [OF x x']) ++ []) ++ [OH (EWrite qwrite (fwd q))]))
          by (eapply ARS; [exact A2|]; apply AD; exact W).
        rewrite G, length_app. cbn. rewrite Nat.add_1_r. rewrite app_nil_r, <- !app_assoc in A3. exact A3.
      + eapply ARS; [exact IH|]. apply AB; assumption.
  Qed.

  (** ** ES07: a drained state is itself synchronously reachable *)
  Lemma catchup y pend x s tk : KRun (y, s) tk -> Path y pend x -> got (s1 x) = got (s1 y) ->
    KRun (x, s) (tk ++ ofs pend).
  Proof.
    intros Hk Hp. revert tk Hk. induction Hp as [y|y y1 l z (Sy & G) Hl IH]; intros tk Hk Gz.
    - rewrite app_nil_r. exact Hk.
    - destruct G as [G|(r & G)].
      + assert (Hk1 : KRun (y1, s) (tk ++ [OF y y1])) by (eapply KRS; [exact Hk|apply KLF; assumption]).
        rewrite <- G in Gz. pose proof (IH _ Hk1 Gz) as H. rewrite <- app_assoc in H. exact H.
      + exfalso. destruct (path_got _ _ _ Hl) as (d & Gd). rewrite G, Gz in Gd.
        apply (f_equal (@length _)) in Gd. rewrite !length_app in Gd. cbn in Gd. lia.
  Qed.

  Theorem es_drained a t : ARun a t -> Drained X s1 a ->
    exists tk, KRun (ax X a, ab X a) tk /\ hevs tk = hevs t /\ fsteps tk = fsteps t.
  Proof.
    intros H (Q & N). destruct (es_sim a t H) as ((y & s) & tk & pend & Hk & (Es & _ & Gy) & Hp & Eh & Ef).
    cbn [fst snd] in *. subst s.
    pose proof (es_drained_inv _ _ _ _ _ _ _ _ _ _ H (conj Q N)) as F.
    rewrite F, length_map, firstn_all in Gy.
    exists (tk ++ ofs pend). split; [exact (catchup _ _ _ _ _ Hk Hp (eq_sym Gy))|].
    rewrite hevs_app, fsteps_app, hevs_ofs, fsteps_ofs, app_nil_r. auto.
  Qed.

  Corollary es_drained_reach a t : ARun a t -> Drained X s1 a -> exists h, ReachH _ K0 KS (ax X a, ab X a) h.
  Proof. intros H D. destruct (es_drained a t H D) as (tk & Hk & _). exact (krun_reachh _ _ Hk). Qed.
End Sim.
