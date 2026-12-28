(** * HF-X-III, HFX-F08 (file HXRtFaithful): for whom RT's gateway gave a
      response up

    A note [NDrop i n] says that the response read as the [n]-th was
    dropped with stream [i].  [RTAbort.acts] does not check that it had
    been read for that stream.

    - [cut_faithful]: if every note names a pair that was forwarded, the
      history has true labels ([HFXWhole.Faithful]); a gateway that is
      right in the sense of [RTAbortObs.CorrectAbort] has them
      ([correct_faithful]);
    - [cut_unfaithful]: and only then: one note with another stream, and
      no history with these notes has true labels;
    - [wrong_label]: [RTAbort] has such a run: the only response was read
      for stream 1 and is dropped "with stream 3". *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFUri HFSeq HFServerConn HFClientConn HFConn RefH2Run RTSys RTObs RTEx RTAbort RTAbortObs RTAbortEx HFXRun HFXInst HFXProxy HFXHops HFXOctets HFXEnds HFXFate HFXWhole HXRtAbort.
From FvHttp Require RefRelay RefLife.
Import ListNotations.

Set Default Goal Selector "!".

Section Labels.
Variable jobs : list job.
Local Abbreviation cu := RefRelay.upc.
Local Abbreviation su := RefLife.origin.
Local Abbreviation F := (cut_front jobs).
Local Abbreviation Runs := (LRun F (cut_program jobs) cu su).
Variables (d0 : dside) (h : list (lev F)) (x : cut) (t : list RTSys.event) (u : list note).
Hypothesis R : Runs d0 h (hist_st jobs x).
Hypothesis Et : evs (tell jobs [] h) = t.
Hypothesis Eu : nts (tell jobs [] h) = u.
Local Abbreviation T := (does_ F h).
Let P : PRun (F := F) (cut_program jobs) cu su d0 T (hist_st jobs x) := l_erase _ _ _ _ _ _ _ R.
Lemma fwd_in i j : In (i, j) (fwd_pairs t) <-> exists a b, In (EFwd i j a b) t.
Proof.
  unfold fwd_pairs. rewrite in_flat_map. split; [intros (e & I & J); destruct e; try contradiction J; destruct J as [J|[]]; injection J as -> ->; eauto|intros (a & b & I); eexists; split; [exact I|left; reflexivity]].
Qed.
Lemma send_zero z : In z (sends T) -> sd_conn z = 0.
Proof.
  intros I. destruct (sd_conn z) as [|c] eqn:C; [reflexivity|exfalso]. pose proof (sends_begun _ _ _ _ _ _ _ (S c) P) as E. rewrite (proj2 (up_proj _ _ _ _ _ _ _ P) (S c) ltac:(cbn; lia)) in E. apply map_eq_nil in E.
  assert (J : In z (filter (fun x => sd_conn x =? S c) (sends T))) by (apply filter_In; split; [exact I|apply Nat.eqb_eq; exact C]). rewrite E in J. exact J.
Qed.
(** A request that was sent on for a stream is the one that a pair says. *)
Theorem made_pair i n : In (i, n) (fwd_pairs t) <-> MadeFor F T i 0 n.
Proof.
  rewrite fwd_in, <- Et, (cut_fwd _ _ _ _ R). split.
  - intros (z & k & v & I & A & B & N). exists z, k, v. split; [exact I|]. split; [exact (send_zero _ I)|auto].
  - intros (z & k & v & I & _ & A & B & N). exists z, k, v. auto.
Qed.
Lemma drop_noted h1 k i h2 : Noted jobs [] h -> h = h1 ++ LDrop F k i :: h2 -> exists n r hd, nth_error (picks (does_ F h1)) k = Some hd /\ h_view hd = Read n r /\ In (NDrop i n) u.
Proof.
  intros N E. pose proof N as N0. rewrite E in N0. apply noted_app in N0 as [_ [N0 _]]. cbn [app note_of] in N0. destruct (nth_error (picks _) k) as [[c f a q [n r|hd]]|] eqn:Np; [|destruct N0; reflexivity|destruct N0; reflexivity].
  exists n, r, (mkHand c f a q (Read n r)). split; [reflexivity|]. split; [reflexivity|]. rewrite <- Eu. apply note_in. exists h1, (LDrop F k i), h2. split; [exact E|]. cbn [note_of]. rewrite Np. left. reflexivity.
Qed.
Theorem cut_faithful : Reach jobs t (x_core x) -> Noted jobs [] h -> (forall i n, In (NDrop i n) u -> In (i, n) (fwd_pairs t)) -> Faithful F h.
Proof.
  intros X N C h1 k i h2 E. destruct (drop_noted _ _ _ _ N E) as (n & r & hd & Np & V & I). apply C in I. apply made_pair in I.
  assert (Ed : T = does_ F h1 ++ does_ F (LDrop F k i :: h2)) by (rewrite E; apply does_app). assert (Np' : nth_error (picks T) k = Some hd) by (rewrite Ed, (proj1 (proj2 (records_kept F _ _))); apply nth_kept; exact Np).
  rewrite <- Et in X. destruct (cut_generated _ _ _ _ R _ _ _ _ X Np' V) as (Ef & _). pose proof (one_up_ _ _ _ _ R _ _ Np') as Ec.
  apply (picked_then F (cut_program jobs) cu su d0 _ (does_ F (LDrop F k i :: h2)) (hist_st jobs x) k i hd); [intros q []|rewrite <- Ed; exact P|exact Np|]. rewrite <- Ed. exists hd. split; [exact Np'|]. rewrite Ec, Ef. exact I.
Qed.
Theorem cut_unfaithful i n : Reach jobs t (x_core x) -> In (NDrop i n) u -> ~ In (i, n) (fwd_pairs t) -> ~ Faithful F h.
Proof.
  intros X I N Fa. rewrite <- Eu in I. destruct (cut_drop _ _ _ _ I) as (k & hd & r & D & Np & V). destruct (declared_true _ _ _ _ Fa D) as (hd' & Np' & M). rewrite Np in Np'. injection Np' as <-.
  rewrite <- Et in X. destruct (cut_generated _ _ _ _ R _ _ _ _ X Np V) as (Ef & _). rewrite (one_up_ _ _ _ _ R _ _ Np), Ef in M. apply N. apply made_pair. exact M.
Qed.
End Labels.

Theorem correct_faithful jobs t u x : RTAbort.Run jobs t u x -> CorrectAbort t u x -> exists d0 h, LRun (cut_front jobs) (cut_program jobs) RefRelay.upc RefLife.origin d0 h (hist_st jobs x) /\
  evs (tell jobs [] h) = t /\ nts (tell jobs [] h) = u /\ Faithful _ h.
Proof.
  intros R C. destruct (cut_noted _ _ _ _ R) as (d0 & h & L & Et & Eu & N). exists d0, h. split; [exact L|]. split; [exact Et|]. split; [exact Eu|].
  apply (cut_faithful _ _ _ _ _ _ L Et Eu (run_reach _ _ _ _ R) N). intros i n I. exact (proj1 (ca_drops _ _ _ C _ _ I)).
Qed.

(** ** A label that is not true *)
Definition mislabeled := ask 1 ++ ask 3 ++ forward 1 ++ [Flow; Do (ADrop 3 0)].
Theorem wrong_label : exists t u x, ran_as twice mislabeled = Some (t, u, x) /\ u = [NDrop 3 0] /\ fwd_pairs t = [(1, 0)] /\
  forall d0 h, LRun (cut_front twice) (cut_program twice) RefRelay.upc RefLife.origin d0 h (hist_st twice x) -> evs (tell twice [] h) = t -> nts (tell twice [] h) = u -> ~ Faithful _ h.
Proof.
  destruct (ran_as twice mislabeled) as [[[t u] x]|] eqn:E; [|vm_compute in E; discriminate E]. exists t, u, x. split; [reflexivity|].
  assert (Q : match ran_as twice mislabeled with Some (t, u, _) => u = [NDrop 3 0] /\ fwd_pairs t = [(1, 0)] | None => False end) by (vm_compute; auto). rewrite E in Q. destruct Q as [Q1 Q2]. split; [exact Q1|]. split; [exact Q2|].
  intros d0 h L Et Eu. apply (cut_unfaithful _ _ _ _ _ _ L Et Eu 3 0 (run_reach _ _ _ _ (ran_as_run _ _ _ _ _ E))); [rewrite Q1; left; reflexivity|]. rewrite Q2. intros [I|[]]. discriminate I.
Qed.
