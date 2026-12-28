(** * HS634: the client's own reads tile the octets it consumed

    The general projection theorem needs the response direction's two
    tables to agree, and HS630/HS632 proved that by computation on two
    runs.  The user's constraint on the general form is that the
    execution domain must not assume the two ends' records equal.  This
    file supplies the half that mentions one end only: on any run, the
    intervals the client's own reads carry ([SORead.recs] of the run's
    labels) are disjoint, in order, and inside the octets the client has
    consumed; and once the reads account for every octet consumed, they
    tile that prefix exactly - the first starts at 0, each next starts
    where the last ended, and the last ends at the client's position.

    Nothing here mentions [s_said], [s_log] or any server record.  The
    one condition added, [recs] summing to [SORead.cpos], is a fact
    about the client alone: it says the client consumed octets only by
    filing responses - no [HFClientConn.K_skip] and no
    [HFClientConn.K_extra] took any.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HFDuplexEx HFMultiEx SORead
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSAfter HSXObs HSXViews HSXFirst HSXPipe.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** Chains of intervals *)

Fixpoint chain (a : nat) (rs : list (nat * nat * nat)) : Prop :=
  match rs with
  | [] => True
  | x :: t => a <= snd (fst x) /\ snd (fst x) < snd x /\ chain (snd x) t
  end.

Fixpoint rend (a : nat) (rs : list (nat * nat * nat)) : nat :=
  match rs with [] => a | x :: t => rend (snd x) t end.

Fixpoint rlen (rs : list (nat * nat * nat)) : nat :=
  match rs with [] => 0 | x :: t => (snd x - snd (fst x)) + rlen t end.

(** The reads tile the prefix they consumed: no octet of it was taken by
    anything else. *)
Definition Tiles (a : nat) (rs : list (nat * nat * nat)) : Prop :=
  chain a rs /\ a + rlen rs = rend a rs.

Lemma rend_snoc a rs x : rend a (rs ++ [x]) = snd x.
Proof. revert a. induction rs as [|y t IH]; intros a; [reflexivity|exact (IH (snd y))]. Qed.

Lemma chain_snoc a rs x :
  chain a rs -> rend a rs <= snd (fst x) -> snd (fst x) < snd x -> chain a (rs ++ [x]).
Proof.
  revert a. induction rs as [|y t IH]; intros a C E L; cbn [app chain] in *.
  - split; [exact E|]. split; [exact L|exact I].
  - destruct C as (C1 & C2 & C3). split; [exact C1|]. split; [exact C2|exact (IH _ C3 E L)].
Qed.

Lemma chain_sum a rs : chain a rs -> a + rlen rs <= rend a rs.
Proof.
  revert a. induction rs as [|x t IH]; intros a C; [cbn; lia|].
  destruct C as (C1 & C2 & C3). pose proof (IH _ C3) as H.
  cbn [rlen rend] in H |- *. lia.
Qed.

(** What tiling gives: the first interval starts at [a], each next one
    starts where the one before it ended, and the last ends at
    [rend a rs]. *)
Lemma tiles_first a x t : Tiles a (x :: t) -> snd (fst x) = a.
Proof.
  intros (C & E). destruct C as (C1 & C2 & C3). pose proof (chain_sum _ _ C3) as H.
  cbn [rlen rend] in E. lia.
Qed.

Lemma tiles_cons a x t : Tiles a (x :: t) -> Tiles (snd x) t.
Proof.
  intros T. pose proof (tiles_first _ _ _ T) as Ef.
  destruct T as (C & E). destruct C as (C1 & C2 & C3). split; [exact C3|].
  cbn [rlen rend] in E |- *. lia.
Qed.

Theorem tiles_consec a rs : Tiles a rs ->
  forall j x y, nth_error rs j = Some x -> nth_error rs (S j) = Some y -> snd x = snd (fst y).
Proof.
  revert a. induction rs as [|z t IH]; intros a T j x y Ex Ey; [destruct j; discriminate Ex|].
  destruct j as [|j]; cbn [nth_error] in Ex, Ey.
  - injection Ex as <-. destruct t as [|w t]; [discriminate Ey|].
    cbn [nth_error] in Ey. injection Ey as <-.
    pose proof (tiles_first _ _ _ (tiles_cons _ _ _ T)) as E. exact (eq_sym E).
  - exact (IH _ (tiles_cons _ _ _ T) _ _ _ Ex Ey).
Qed.

(** ** HS634: every run's reads form a chain inside the consumed prefix *)

Lemma jlab_none_eq (k k' : cconn) (s s' : sconn) :
  c_got k' = c_got k -> jlab (k, s) (k', s') = JNone.
Proof. intros E. apply jlab_same. cbn [fst]. exact E. Qed.

Theorem recs_chain c d l b : STRun c d l b -> chain 0 (recs l) /\ rend 0 (recs l) <= cpos (fst b).
Proof.
  induction 1 as [|l b b' T IH H Dn].
  - cbn. split; [exact I|unfold cpos; cbn; lia].
  - destruct IH as (C & E).
    pose proof (strun_steady _ _ _ _ T) as Sy.
    pose proof (steady_run _ _ _ Sy) as R.
    destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
    destruct (conn_ends _ _ _ _ R) as (Rk0 & _).
    pose proof (krun_inv _ _ _ (cfresh_inv c) Rk0) as KI.
    inversion H as [k0 k1 s0 S1 B1 F1|k0 s0 s1 S1 B1 F1]; subst.
    + pose proof (kstep_cpos _ _ _ KI S1) as Cp.
      destruct (kstep_got _ _ _ KI S1)
        as [(Eg & _)|(r & q & os & x' & ck & Rd & Ew & Cs & Ei & Ea & Esent & Eg & _)].
      * rewrite (jlab_none_eq _ _ _ _ Eg). rewrite recs_snoc. cbn [recs].
        rewrite app_nil_r. split; [exact C|lia].
      * assert (Ej : jlab (k, s') (k', s') = JRec (c_owner k) (cpos k) (cpos k')).
        { unfold jlab. cbn [fst]. rewrite Eg, nth_error_app2, Nat.sub_diag by lia.
          reflexivity. }
        assert (Lt : cpos k < cpos k').
        { destruct (says_cut _ _ _ _ _ _ _ Cs) as (u & Eu & Nu).
          pose proof (suffix_len _ (ki_suffix _ _ KI)) as Lk.
          unfold cpos. rewrite Ea, Ei. rewrite Eu, length_app in Lk |- *.
          destruct u as [|b0 u]; [contradiction|cbn [length] in *; lia]. }
        rewrite Ej, recs_snoc. cbn [recs].
        split; [exact (chain_snoc 0 (recs l) (c_owner k, cpos k, cpos k') C E Lt)|].
        rewrite rend_snoc. cbn [snd]. lia.
    + rewrite (jlab_none_eq _ _ _ _ eq_refl). rewrite recs_snoc. cbn [recs].
      rewrite app_nil_r. split; [exact C|exact E].
Qed.

(** Once the reads account for every octet the client consumed, the
    chain has no gaps. *)
Theorem recs_tiles c d l k s : STRun c d l (k, s) -> rlen (recs l) = cpos k ->
  Tiles 0 (recs l) /\ rend 0 (recs l) = cpos k.
Proof.
  intros T E. destruct (recs_chain _ _ _ _ T) as (C & Le). cbn [fst] in Le.
  pose proof (chain_sum _ _ C) as Su. rewrite E in Su.
  assert (Er : rend 0 (recs l) = cpos k) by lia.
  split; [split; [exact C|rewrite E; lia]|exact Er].
Qed.

(** ** The two witnesses

    Both runs consumed octets only by filing responses, so their reads
    tile the prefix exactly.  On the pipelined pair this says the second
    read begins where the first ended - the client left no octet of the
    first response unread and skipped none. *)

Theorem first_tiles : Tiles 0 (recs HSXFirst.l_first) /\
  rend 0 (recs HSXFirst.l_first) = cpos HSAfter.ak4.
Proof.
  apply (recs_tiles cl2 origin_idle _ HSAfter.ak4 HSAfter.as4); [exact HSXFirst.first_run|vm_compute; reflexivity].
Qed.

Theorem two_tiles : Tiles 0 (recs HSXPipe.l_two) /\
  rend 0 (recs HSXPipe.l_two) = cpos two_k.
Proof.
  apply (recs_tiles cl2 origin2 _ two_k two_s); [exact HSXPipe.two_run|vm_compute; reflexivity].
Qed.

Corollary two_reads_consecutive :
  snd (0, 0, length HFDuplexEx.ok3) =
  snd (fst (1, length HFDuplexEx.ok3, length HFDuplexEx.ok3 + length HFDuplexEx.ok3)).
Proof.
  exact (tiles_consec 0 (recs HSXPipe.l_two) (proj1 two_tiles) 0 _ _
           ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
Qed.

(** ** What is still owed for the general response correspondence

    This file is one half.  [SORead.inst_attrib] is the other end's half:
    each of these records lies inside the interval of the group the
    server wrote for the log entry of the same index.  Put together, a
    general theorem of the form "the client's response records are the
    server's response writes" needs, beyond the two halves, that the
    server's groups tile the server's output in the same order (that is
    [HSProjResp.resp_instance_spans] over [HSAnswer.RespSpan]) and that
    the number of records equals the number of responses written.  None
    of those is an assumption that the two ends' records agree; they are
    conditions on each end's own behaviour.  HS635 and HS636 do that
    assembly. *)
