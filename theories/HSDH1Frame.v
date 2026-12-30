(** * HSD-III-B part 2, B14: H₁ gives the framing that the ends of the responses need

    [HSDEndsH.ends_h] asks [HSDEndsH.FramingsH] of a run: at every entry
    the server answered, the method its answer is framed for agrees with
    the client's request on HEAD, or the request is a HEAD and the
    responses of the group are empty, end with their header section and
    change no protocol.  [h1_framings]: on every run of HF, H₁ gives it.

    - Where the client's request is not a HEAD, the framing agrees with no
      premise ([HSRefuse.conn_refused_method], [HFServerConn.idle_framed],
      as in [HSRefuse.conn_framings]).
    - Where it is a HEAD and the framing is not, [HSDH1.H1sem] and
      [HSDH1.H1wire] give the first two; the entry is a refusal or an idle
      408, whose one response is no change of protocol
      ([refusal_not_101]).

    No unanswered entry and no level enters: this holds of every run, S₂
    or not.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets QARead TRStandard HSRefuse HSDH1 HSDEnds HSDEndsH.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** A refusal or an idle 408 is answered by one response, which is not a
    change of protocol. *)
Lemma wrote_one_not_101 m w dd kk r : Wrote m false [r] w dd kk -> rsp_status r <> 101.
Proof.
  intros W E. inversion W as [r0 u k U I Up|r0 u B|r0 u k0 ws w0 d k U I Sc W' E1 E2]; subst.
  - discriminate (Up E).
  - destruct B as (minor & st & rs & fs & h & _ & _ & _ & Er & Tn & _). rewrite Er in E. cbn in E. subst st. unfold tunnel in Tn. rewrite Nat.eqb_refl, orb_true_r in Tn. discriminate Tn.
  - inversion W'.
Qed.
Lemma refusal_not_101 c d k s i a ws r : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a -> (forall q, a <> Took q) ->
  nth_error (vgroups s) i = Some ws -> In r ws -> rsp_status r <> 101.
Proof.
  intros J Na Nt Nw I. destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (HFMulti.said_done _ _ Rs) as Ls.
  assert (Ns : nth_error (s_said s) i = Some ws).
  { unfold vgroups in Nw. destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L]; [rewrite nth_error_app1 in Nw by exact L; exact Nw|exfalso].
    rewrite nth_error_app2 in Nw by exact L. destruct (s_pre s) as [|x p] eqn:Ep; [destruct (i - length (s_said s)); discriminate Nw|].
    assert (Ej : i = s_done s) by (destruct (i - length (s_said s)) as [|[|y]] eqn:X; try discriminate Nw; lia).
    destruct (jrun_prefrom _ _ _ J ltac:(cbn [snd]; rewrite Ep; discriminate)) as (_ & T & _). cbn [snd] in T. rewrite <- Ej in T. destruct (T _ Na) as (q0 & X). exact (Nt q0 X). }
  destruct (server_reply _ _ _ _ Rs Ns) as (a' & w & h & Na' & Rp & _). rewrite Na in Na'. injection Na' as <-.
  destruct a as [q|st m|m]; [destruct (Nt q eq_refl)|..]; destruct Rp as (r0 & dd & -> & _ & W); destruct I as [<-|[]]; exact (wrote_one_not_101 _ _ _ _ _ W).
Qed.

Theorem h1_framings c d t k s : XRun c d t (k, s) -> H1 t -> FramingsH t k s.
Proof.
  intros R (Hs & Hw) g Ig. pose proof (xrun_jrun _ _ _ _ R) as J. pose proof (xrun_state _ _ _ _ R) as Eb.
  destruct (nth_error (s_log s) (ri_group g)) as [a|] eqn:Na; [|left; intros a' m q N; congruence].
  destruct (nth_error (c_sent k) (ri_group g)) as [q|] eqn:Nq; [|left; intros a' m q' _ _ Q; congruence].
  assert (Fq : forall m, framed a = Some m -> (bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD) -> FramedAt (ri_group g) k s).
  { intros m Fm E a' m' q' N Fa Q. rewrite Na in N. injection N as <-. rewrite Nq in Q. injection Q as <-. rewrite Fm in Fa. injection Fa as <-. exact E. }
  assert (Gen : forall m, framed a = Some m -> (forall q1, a <> Took q1) -> (bytes_eqb (req_method q) s_HEAD = false -> bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD) ->
    FramedAt (ri_group g) k s \/ Alt t k (ri_group g)).
  { intros m Fm Nt Ag. destruct (bytes_eqb (req_method q) s_HEAD) eqn:Eq; [|left; apply (Fq m Fm); exact (Ag eq_refl)].
    destruct (bytes_eqb m s_HEAD) eqn:Em; [left; apply (Fq m Fm); exact Em|right].
    apply bytes_eqb_eq in Eq. split; [intros q0 Q0; rewrite Nq in Q0; injection Q0 as <-; exact Eq|].
    intros g' I' Eg. assert (Nq' : nth_error (c_sent (fst (replay t))) (ri_group g') = Some q) by (rewrite <- Eb, Eg; exact Nq).
    split; [exact (Hs g' q I' Nq' Eq)|split; [exact (Hw g' q I' Nq' Eq)|]].
    destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I') as (ws & Nw & Nr). rewrite Eg in Nw.
    exact (refusal_not_101 _ _ _ _ _ _ _ _ J Na Nt Nw (nth_error_In _ _ Nr)). }
  destruct a as [q'|st m|m].
  - left. intros a' m' q'' N Fa _. rewrite Na in N. injection N as <-. discriminate Fa.
  - apply (Gen m eq_refl); [intros q1; discriminate|]. intros Eq.
    destruct (conn_refused_method _ _ _ _ _ _ _ _ J Na Nq) as [->|(Nh & _)]; [reflexivity|].
    rewrite Eq. destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; contradiction|reflexivity].
  - apply (Gen m eq_refl); [intros q1; discriminate|]. intros Eq.
    destruct (conn_ends _ _ _ _ J) as (_ & R2 & _). destruct (log_idled _ _ _ R2 (nth_error_In _ _ Na)) as (x & Bl & _ & Af).
    rewrite Eq. destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; destruct (proj1 (idle_framed _ _ Bl Af) Em)|reflexivity].
Qed.

(** So on every run of HF, H₁ and [Straight_] give [Ends_]. *)
Theorem h1_ends c d t b : XRun c d t b -> H1 t -> TRNumber.Straight_ t -> TRHop.Ends_ t.
Proof. intros R H St. destruct b as [k s]. exact (ends_h c d t (k, s) R (h1_framings _ _ _ _ _ R H) St). Qed.
