(** * HF-X-III, HFX29 (file HXRtAbortEx): RT's twelve runs, and what each
      leaves on the shared connection

    [RTAbortEx] has twelve runs in which a stream is reset or the origin
    closes, at different moments.  [twelve_histories]: each has its
    history, and the origin's connection stands at its end as the list
    says.  Then, for those in which something was left on that connection:

        closed_untaken   the request was written whole and will never be
                         taken ([untaken_unread])
        closed_half      the request will never come whole ([half_cut])
        closed_early     ten octets of the response were written and the
                         rest never will be ([early_cut]); closed_reset
                         the same with none ([reset_cut])

    In the six runs that only reset a stream the origin's connection is
    not closed, and nothing on it is over: [canceled_open].  What the
    gateway has given up there shows in its notes only, and it may still
    use it: [used_after_drop].  What this means for safety is not said
    here. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFUri HFServerConn HFClientConn HFConn RefH2Run RTSys RTObs RTEx RTRightEx RTAbort RTAbortEx HFXRun HFXInst HFXProxy HFXOctets HFXEnds HFXFate HXRtAbort.
From FvHttp Require RefRelay RefLife.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** The origin's connection: requests begun, their octets written and
    left; octets that the origin has, requests taken; octets of the
    responses written and left; octets that the gateway has, responses
    read; closed, and seen to be.  And the notes. *)
Definition stand (x : cut) := let k := g_up (y_g (x_core x)) in let s := y_o (x_core x) in
  ((length (c_sent k), length (c_out k), length (c_left k)), (length (s_all s), length (s_log s)), (length (s_out s), length (s_left s)), (length (c_all k), length (c_got k)), (x_shut x, x_end x)).
Definition twelve_runs := [(one, closed_after); (twice, closed_between); (post, cancel_half); (one, cancel_unsent); (one, cancel_sent); (one, cancel_settled);
  (one, cancel_reading); (one, cancel_late); (one, closed_early); (one, closed_reset); (one, closed_untaken); (one, closed_half)].
Definition all_done (c : bool) := ((1, 44, 0), (44, 1), (38, 0), (38, 1), (c, c)).
Definition twelve_stands := [(all_done true, []); (all_done true, [NFail 3]); (((0, 0, 0), (0, 0), (0, 0), (0, 0), (false, false)), []); (((0, 0, 0), (0, 0), (0, 0), (0, 0), (false, false)), []);
  (all_done false, [NDrop 1 0]); (all_done false, []); (all_done false, []); (all_done false, []);
  (((1, 44, 0), (44, 1), (10, 28), (10, 0), (true, true)), [NFail 1]); (((1, 44, 0), (44, 1), (0, 38), (0, 0), (true, true)), []);
  (((1, 44, 0), (0, 0), (0, 0), (0, 0), (true, true)), [NFail 1]); (((1, 20, 24), (0, 0), (0, 0), (0, 0), (true, true)), [NFail 1])].
Definition stands_as (p : list job * list plan) := match ran_as (fst p) (snd p) with Some (_, u, x) => Some (stand x, u) | None => None end.
Lemma twelve_stand : map stands_as twelve_runs = map Some twelve_stands.
Proof. vm_compute. reflexivity. Qed.
(** The run has a history that ends in its state. *)
Definition Lifted (jobs : list job) (t : list event) (u : list note) (x : cut) d0 h : Prop :=
  LRun (cut_front jobs) (cut_program jobs) RefRelay.upc RefLife.origin d0 h (hist_st jobs x) /\ evs (tell jobs [] h) = t /\ nts (tell jobs [] h) = u.
Lemma lifted jobs ps v : stands_as (jobs, ps) = Some v -> exists t x d0 h, ran_as jobs ps = Some (t, snd v, x) /\ stand x = fst v /\ Lifted jobs t (snd v) x d0 h.
Proof.
  unfold stands_as. cbn [fst snd]. destruct (ran_as jobs ps) as [[[t u] x]|] eqn:E; [|discriminate]. intros [= <-]. destruct (cut_history _ _ _ _ (ran_as_run _ _ _ _ _ E)) as (d0 & h & H). exists t, x, d0, h. auto.
Qed.
Theorem twelve_histories : Forall2 (fun p v => exists t x d0 h, ran_as (fst p) (snd p) = Some (t, snd v, x) /\ stand x = fst v /\ Lifted (fst p) t (snd v) x d0 h) twelve_runs twelve_stands.
Proof.
  assert (G : forall l m, map stands_as l = map Some m -> Forall2 (fun p v => exists t x d0 h, ran_as (fst p) (snd p) = Some (t, snd v, x) /\ stand x = fst v /\ Lifted (fst p) t (snd v) x d0 h) l m).
  { induction l as [|[j ps] l IH]; intros [|v m] E; try discriminate E; [constructor|]. cbn [map] in E. injection E as E1 E2. constructor; [exact (lifted _ _ _ E1)|exact (IH _ E2)]. }
  exact (G _ _ twelve_stand).
Qed.

(** ** What will never happen on the closed connection *)
Local Abbreviation up_of_ h := (up_ev 0 (does_ _ h)).
Local Abbreviation cu := RefRelay.upc.
Local Abbreviation su := RefLife.origin.
Ltac run_ ps v := destruct (lifted one ps v ltac:(vm_compute; reflexivity)) as (t & x & d0 & h & E & St & L); exists t, x, d0, h; split; [exact E|]; split; [exact L|]; destruct L as (R & _ & _); unfold stand in St; cbn [fst snd] in St; injection St as S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11.
Ltac some_left S := let Z := fresh in intros Z; rewrite Z in S; discriminate S.
Theorem untaken_unread : exists t x d0 h, ran_as one closed_untaken = Some (t, [NFail 1], x) /\ Lifted one t [NFail 1] x d0 h /\
  exists q, begun (up_of_ h) = [q] /\ Unread cu su (up_of_ h) q /\ Never cu su (up_of_ h) (fun u => Taken u (qi_num q)).
Proof.
  run_ closed_untaken (((1, 44, 0), (0, 0), (0, 0), (0, 0), (true, true)), [NFail 1]). pose proof (proj1 (cut_stand _ _ _ _ R)) as B. rewrite S1 in B. destruct (begun _) as [|q [|? ?]] eqn:Eb; try discriminate B.
  assert (U : Unread cu su (up_of_ h) q) by (apply (cut_untaken _ _ _ _ R S10); [apply length_zero_iff_nil; exact S3|rewrite Eb; left; reflexivity|rewrite S5; lia]).
  exists q. split; [reflexivity|]. split; [exact U|]. apply (never_taken _ _ _ _ (lrun_up _ _ _ _ R)); [apply (cut_closed x S10); cbn; auto|exact (ur_not _ _ _ _ U)].
Qed.
Theorem half_cut : exists t x d0 h, ran_as one closed_half = Some (t, [NFail 1], x) /\ Lifted one t [NFail 1] x d0 h /\
  exists q, In q (begun (up_of_ h)) /\ ~ WrittenWhole ToServer (up_of_ h) (IReq q) /\ Never cu su (up_of_ h) (fun u => ArrivedWhole ToServer u (IReq q)) /\ Never cu su (up_of_ h) (fun u => ReadThrough ToServer u (IReq q)).
Proof. run_ closed_half (((1, 20, 24), (0, 0), (0, 0), (0, 0), (true, true)), [NFail 1]). apply (cut_request _ _ _ _ R S10). some_left S3. Qed.
Definition ResponseCut (h : list (lev (cut_front one))) : Prop := exists g, In g (gens (up_of_ h)) /\ ~ WrittenWhole ToClient (up_of_ h) (IRsp g) /\
  Never cu su (up_of_ h) (fun u => WrittenWhole ToClient u (IRsp g)) /\ Never cu su (up_of_ h) (fun u => ArrivedWhole ToClient u (IRsp g)) /\ Never cu su (up_of_ h) (fun u => ReadThrough ToClient u (IRsp g)).
Theorem early_cut : exists t x d0 h, ran_as one closed_early = Some (t, [NFail 1], x) /\ Lifted one t [NFail 1] x d0 h /\ length (outs ToClient (up_of_ h)) = 10 /\ ResponseCut h.
Proof.
  run_ closed_early (((1, 44, 0), (44, 1), (10, 28), (10, 0), (true, true)), [NFail 1]). split; [|apply (cut_response _ _ _ _ R S10); some_left S7].
  destruct (cut_stand _ _ _ _ R) as (_ & _ & _ & _ & -> & _). exact S6.
Qed.
Theorem reset_cut : exists t x d0 h, ran_as one closed_reset = Some (t, [], x) /\ Lifted one t [] x d0 h /\ outs ToClient (up_of_ h) = [] /\ ResponseCut h.
Proof.
  run_ closed_reset (((1, 44, 0), (44, 1), (0, 38), (0, 0), (true, true)), @nil note). split; [|apply (cut_response _ _ _ _ R S10); some_left S7].
  destruct (cut_stand _ _ _ _ R) as (_ & _ & _ & _ & -> & _). apply length_zero_iff_nil. exact S6.
Qed.

(** ** Streams reset, and the connection not closed *)
Theorem canceled_open : Forall (fun ps => exists t u x d0 h, ran_as (fst ps) (snd ps) = Some (t, u, x) /\ Lifted (fst ps) t u x d0 h /\ x_shut x = false /\ x_end x = false)
  [(post, cancel_half); (one, cancel_unsent); (one, cancel_sent); (one, cancel_settled); (one, cancel_reading); (one, cancel_late)].
Proof.
  assert (G : forall jobs ps v, stands_as (jobs, ps) = Some v -> snd (fst v) = (false, false) -> exists t u x d0 h, ran_as jobs ps = Some (t, u, x) /\ Lifted jobs t u x d0 h /\ x_shut x = false /\ x_end x = false).
  { intros jobs ps v E V. destruct (lifted _ _ _ E) as (t & x & d0 & h & A & St & L). exists t, (snd v), x, d0, h. rewrite <- St in V. injection V as V1 V2. auto. }
  repeat constructor; cbn [fst snd]; (eapply G; [vm_compute; reflexivity|reflexivity]).
Qed.
(** A response dropped with its stream, and then an answer of the same
    stream put in its place. *)
Definition chunk_job := [get (B "/chunk")].
Definition dropped_first := ask 1 ++ forward 1 ++ cancel 1 ++ [Flow; Do (ADrop 1 0)].
Theorem used_after_drop : exists t u x x' d0 h, ran_as chunk_job dropped_first = Some (t, u, x) /\ In (NDrop 1 0) u /\ acts chunk_job (AStep (GReplace 1 0 502)) x = Some (x', [EReplace 1 0], []) /\
  Lifted chunk_job (t ++ [EReplace 1 0]) (u ++ []) x' d0 h /\ ~ Kept _ h.
Proof.
  destruct (ran_as chunk_job dropped_first) as [[[t u] x]|] eqn:E; [|vm_compute in E; discriminate E].
  assert (U : u = [NDrop 1 0] /\ exists x', acts chunk_job (AStep (GReplace 1 0 502)) x = Some (x', [EReplace 1 0], [])).
  { assert (Q : match ran_as chunk_job dropped_first with Some (_, u, x) => u = [NDrop 1 0] /\ (match acts chunk_job (AStep (GReplace 1 0 502)) x with Some (_, es, ns) => es = [EReplace 1 0] /\ ns = [] | None => False end) | None => False end)
      by (vm_compute; auto). rewrite E in Q. destruct Q as [-> Q]. split; [reflexivity|]. destruct (acts _ _ _) as [[[x' es] ns]|]; [|destruct Q]. destruct Q as [-> ->]. eauto. }
  destruct U as (-> & x' & S). destruct (not_kept _ _ _ _ _ _ 1 1 0 _ _ (ran_as_run _ _ _ _ _ E) (or_introl eq_refl) S (or_intror eq_refl)) as (d0 & h & R & A & B & K).
  exists t, [NDrop 1 0], x, x', d0, h. split; [reflexivity|]. split; [left; reflexivity|]. split; [exact S|]. split; [split; [exact R|split; [exact A|exact B]]|exact K].
Qed.
