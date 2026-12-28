(** * HS636 (part): pinning the group texts of a run

    HS635 left one gap between the two tilings: [SORead.inst_attrib] and
    [SORead.RecOK] bracket a record between [length v0] and [length v1],
    where [v0] and [v1] are the texts of the groups before it and up to
    and including it, but nothing yet says that those two numbers are the
    boundaries of one tiling of the connection's output.  This file
    closes that gap, with no new assumption about either end:

    - [gtexts_texts]: a [HFMulti.GTexts] chain is the concatenation of
      one text per group, and every prefix of that list is again a chain
      for the corresponding prefix of the groups.
    - [gtexts_pin]: any [v0] a chain gives for the first [i] groups of a
      run is *the* concatenation of the first [i] of those texts, because
      two chains over the same groups that both begin the same output are
      equal ([SORead.begins_unique_gtexts]).

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HFDuplexEx HFMultiEx SORead H1Joint
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSLayout HSProjReq HSProjResp HSAfter HSXObs HSXViews HSXFirst HSXPipe HSXTile HSXMixed HSXJoin HSProjEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The texts of a chain *)

Theorem gtexts_texts qs rs v : GTexts qs rs v ->
  exists us, v = concat us /\ length us = length qs /\
    (forall j, j <= length qs -> GTexts (firstn j qs) (firstn j rs) (concat (firstn j us))) /\
    (forall j u, nth_error us j = Some u -> exists q ws h, nth_error qs j = Some q /\
       nth_error rs j = Some ws /\ Wrote (req_method q) (offers_upgrade q) ws u false h).
Proof.
  induction 1 as [|qs rs v q ws w h G IH W].
  - exists []. cbn. split; [reflexivity|]. split; [reflexivity|].
    split; [intros [|j] L; cbn; [apply GT_nil|cbn in L; lia]|].
    intros j u N. destruct j; discriminate N.
  - destruct IH as (us & Ev & Lu & Hp & Hn). pose proof (gtexts_length _ _ _ G) as Lr.
    exists (us ++ [w]).
    split; [rewrite concat_app; cbn [concat]; rewrite app_nil_r, Ev; reflexivity|].
    split; [rewrite !length_app; cbn [length]; lia|].
    split.
    + intros j L. rewrite length_app in L. cbn [length] in L.
      destruct (Nat.lt_ge_cases j (S (length qs))) as [Lj|Ge]; [|assert (Ej : j = S (length qs)) by lia; subst j].
      * assert (Lj' : j <= length qs) by lia.
        rewrite (firstn_app_le j qs [q] Lj').
        rewrite (firstn_app_le j rs [ws] ltac:(lia)).
        rewrite (firstn_app_le j us [w] ltac:(lia)).
        exact (Hp j Lj').
      * rewrite !firstn_all2 by (rewrite length_app; cbn [length]; lia).
        rewrite concat_app. cbn [concat]. rewrite app_nil_r, <- Ev.
        exact (GT_snoc _ _ _ _ _ _ _ G W).
    + intros j u N.
      destruct (Nat.lt_ge_cases j (length us)) as [Lj|Ge].
      * rewrite nth_error_app1 in N by exact Lj.
        destruct (Hn j u N) as (q0 & ws0 & h0 & Nq & Nw & W0).
        exists q0, ws0, h0. split; [rewrite nth_error_app1 by lia; exact Nq|].
        split; [rewrite nth_error_app1 by lia; exact Nw|exact W0].
      * pose proof (nth_error_lt _ _ _ N) as Lj2. rewrite length_app in Lj2. cbn [length] in Lj2.
        assert (Ej : j = length us) by lia. subst j.
        rewrite nth_error_app2, Nat.sub_diag in N by lia. cbn in N. injection N as <-.
        exists q, ws, h. split; [rewrite nth_error_app2, Lu, Nat.sub_diag by lia; reflexivity|].
        split; [rewrite nth_error_app2, Lu, <- Lr, Nat.sub_diag by lia; reflexivity|exact W].
Qed.

(** ** Pinning [v0]

    Two chains over the same groups that both begin the same output are
    the same bytes ([SORead.begins_unique_gtexts]), so the [v0] of
    [SORead.RecOK] is the concatenation of the first [i] group texts -
    not merely one chain among several. *)

Theorem gtexts_pin qs rs y us i v0 :
  Begins (concat us) y ->
  GTexts (firstn i qs) (firstn i rs) (concat (firstn i us)) ->
  GTexts (firstn i qs) (firstn i rs) v0 -> Begins v0 y ->
  v0 = concat (firstn i us).
Proof.
  intros By Hp G0 B0. destruct By as (b & Eb). pose (Ev := eq_refl (concat us)).
  apply (begins_unique_gtexts _ _ _ _ y G0 Hp B0).
  exists (concat (skipn i us) ++ b).
  assert (Ec : concat us = concat (firstn i us) ++ concat (skipn i us)).
  { rewrite <- concat_app, (firstn_skipn i us). reflexivity. }
  rewrite Eb, Ec. first [rewrite <- app_assoc | rewrite app_assoc]. reflexivity.
Qed.

(** ** HS636: the group spans of a run, pinned to one layout *)

Lemma firstn_snoc_nth {X} (l : list X) i (x : X) :
  nth_error l i = Some x -> firstn (S i) l = firstn i l ++ [x].
Proof.
  revert i. induction l as [|y l IH]; intros [|i] N; cbn [nth_error] in N; try discriminate.
  - injection N as <-. cbn [firstn]. reflexivity.
  - cbn [firstn app]. f_equal. exact (IH i N).
Qed.

Theorem run_gspans c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  exists us, c_all k = concat us ++ c_in k /\
    length us = length (firstn (c_owner k) (c_sent k)) /\
    (forall i u, nth_error us i = Some u -> exists q ws h,
       nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
       Wrote (req_method q) (offers_upgrade q) ws u false h) /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u, nth_error us i = Some u /\
         length (concat (firstn i us)) <= a /\
         e <= length (concat (firstn i us)) + length u).
Proof.
  intros T F Rk Lt.
  pose proof (strun_steady _ _ _ _ T) as Sy.
  destruct (owner_start _ _ _ _ Sy F Rk Lt) as (v1 & G & Ea).
  destruct (gtexts_texts _ _ _ G) as (us & Ev & Lu & Hp & Hn).
  assert (Bc : Begins (concat us) (c_all k)) by (exists (c_in k); rewrite Ea, Ev; reflexivity).
  assert (Hp' : forall j, j <= c_owner k -> j <= length (c_sent k) ->
    GTexts (firstn j (c_sent k)) (firstn j (vgroups s)) (concat (firstn j us))).
  { intros j Lj Lj2. specialize (Hp j ltac:(rewrite length_firstn; lia)).
    rewrite !firstn_firstn, !Nat.min_l in Hp by lia. exact Hp. }
  exists us. split; [rewrite Ea, Ev; reflexivity|]. split; [exact Lu|].
  split.
  { intros i u Nu. destruct (Hn i u Nu) as (q & ws & h & Nq & Nws & W).
    exists q, ws, h. split; [exact (nth_firstn_some _ _ _ _ Nq)|].
    split; [exact (nth_firstn_some _ _ _ _ Nws)|exact W]. }
  intros i a e I Li.
  destruct (recs_ok _ _ _ (k, s) T F Rk _ _ _ I) as (_ & Ls & _ & (v0 & G0 & B0 & L0) & _ & _ & V1).
  cbn [fst snd] in *.
  destruct (V1 Li) as (vu & Gu & Bu & Lu1).
  pose proof (gtexts_pin (c_sent k) (vgroups s) (c_all k) us i v0 Bc (Hp' i ltac:(lia) ltac:(lia)) G0 B0) as E0.
  pose proof (gtexts_pin (c_sent k) (vgroups s) (c_all k) us (S i) vu Bc (Hp' (S i) ltac:(lia) ltac:(lia)) Gu Bu) as Eu.
  assert (Lus : i < length us) by (rewrite Lu, length_firstn; lia).
  destruct (nth_error us i) as [u|] eqn:Nu; [|apply nth_error_None in Nu; lia].
  exists u. split; [reflexivity|].
  rewrite <- E0. split; [exact L0|].
  rewrite Eu, (firstn_snoc_nth us i u Nu), concat_app in Lu1. cbn [concat] in Lu1.
  rewrite app_nil_r, length_app in Lu1. rewrite <- E0 in Lu1. exact Lu1.
Qed.

(** ** HS636: the two tilings are the same intervals

    With the group texts pinned, the client's own tiling (HS634) and the
    server's layout (HS635) are two tilings of the same stretch of
    octets, so [HSXJoin.tilings_agree] turns the containment of
    [SORead.RecOK] into equality.  The conditions are stated on each end
    separately: how many records the client filed and how many octets it
    consumed, and which groups the server answered - no condition
    compares the two ends' records. *)

Lemma nth_error_det {X} (l : list X) i (x y : X) :
  nth_error l i = Some x -> nth_error l i = Some y -> x = y.
Proof. intros A B. rewrite A in B. injection B as <-. reflexivity. Qed.

Lemma spans_from_len off ts : length (spans_from off ts) = length ts.
Proof. revert off. induction ts as [|t ts IH]; intros off; [reflexivity|cbn [spans_from length]; rewrite IH; reflexivity]. Qed.

Lemma spans_from_slen off ts : slen (spans_from off ts) = length (concat ts).
Proof.
  revert off. induction ts as [|t ts IH]; intros off; [reflexivity|].
  cbn [spans_from slen concat fst snd]. rewrite IH, length_app. lia.
Qed.

Definition RecIndexed (l : list jev) : Prop :=
  forall j x, nth_error (recs l) j = Some x -> fst (fst x) = j.

Theorem recs_match c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (forall j ws, j < c_owner k -> nth_error (vgroups s) j = Some ws -> ws <> []) ->
  RecIndexed l ->
  rlen (recs l) = cpos k ->
  length (recs l) = c_owner k ->
  c_owner k <= length (c_sent k) ->
  cpos k + length (c_in k) = length (c_all k) ->
  exists us, c_all k = concat us ++ c_in k /\ length us = c_owner k /\
    (forall i u, nth_error us i = Some u -> exists q ws h,
       nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
       Wrote (req_method q) (offers_upgrade q) ws u false h) /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u, nth_error us i = Some u /\
         a = length (concat (firstn i us)) /\ e = a + length u).
Proof.
  intros T F Rk Lt Ne Ri Er Lr Lo Ec.
  destruct (run_gspans c d l k s T F Rk Lt) as (us & Ea & Lu0 & Hw & Hc).
  assert (Lu : length us = c_owner k) by (rewrite Lu0, length_firstn; lia).
  exists us. split; [exact Ea|]. split; [exact Lu|]. split; [exact Hw|].
  (* the two tilings *)
  assert (Fne : Forall (fun u : bytes => u <> []) us).
  { apply forall_from_nth. intros i u Nu.
    assert (Li : i < c_owner k) by (rewrite <- Lu; exact (nth_error_lt us i u Nu)).
    destruct (Hw i u Nu) as (q & ws & h & _ & Nws & W).
    destruct (wrote_chunks _ _ _ _ _ _ W) as (cs & Ew & Lc & Ht).
    assert (Nws' : ws <> []) by exact (Ne i ws Li Nws).
    destruct ws as [|r ws]; [contradiction|].
    destruct cs as [|cx cs]; [cbn in Lc; discriminate Lc|].
    pose proof (rsptext_nonempty _ r cx (Ht 0 r cx eq_refl eq_refl)) as Lx.
    subst u. cbn [concat]. intros Z. apply app_eq_nil in Z as (Zc & _).
    rewrite Zc in Lx. cbn [length] in Lx. lia. }
  pose proof (spans_from_stiles 0 us Fne) as Sg.
  pose proof (recs_stiles 0 (recs l) (proj1 (HSXTile.recs_tiles _ _ _ _ _ T Er))) as Sc.
  (* same count, same end *)
  assert (Lcount : length (map spanof (recs l)) = length (spans_of us)).
  { unfold spans_of. rewrite length_map, spans_from_len.
    transitivity (c_owner k); [exact Lr|symmetry; exact Lu]. }
  assert (Lend : sfin 0 (map spanof (recs l)) = sfin 0 (spans_of us)).
  { destruct Sc as (_ & Ec1). destruct Sg as (_ & Ec2).
    unfold spans_of. rewrite <- Ec1, <- Ec2, recs_slen, spans_from_slen.
    assert (Lcat : length (concat us) + length (c_in k) = length (c_all k))
      by (rewrite Ea, length_app; lia).
    lia. }
  assert (Hcont : forall j x y, nth_error (map spanof (recs l)) j = Some x ->
    nth_error (spans_of us) j = Some y -> fst y <= fst x /\ snd x <= snd y).
  { intros j0 x y Nx Ny.
    destruct (nth_error (recs l) j0) as [z|] eqn:Nz;
      [|rewrite nth_error_map, Nz in Nx; discriminate Nx].
    rewrite nth_error_map, Nz in Nx. cbn in Nx. injection Nx as <-.
    pose proof (Ri j0 z Nz) as Ez. destruct z as ((i0 & a1) & e1). cbn [fst snd spanof] in *.
    subst i0.
    assert (Lj0 : j0 < c_owner k) by (rewrite <- Lr; exact (nth_error_lt _ _ _ Nz)).
    destruct (Hc j0 a1 e1 (nth_error_In _ _ Nz) Lj0) as (u1 & Nu1 & La1 & Le1).
    destruct y as (y1 & y2).
    destruct (spans_from_nth us 0 j0 y1 y2 Ny) as (u2 & Nu2 & Ea2 & Ee2).
    assert (Eu : u1 = u2) by exact (nth_error_det us j0 u1 u2 Nu1 Nu2). subst u2.
    assert (Ey1 : y1 = length (concat (firstn j0 us))) by (rewrite Ea2; reflexivity).
    assert (Ey2 : y2 = length (concat (firstn j0 us)) + length u1)
      by (rewrite Ee2, Ea2; reflexivity).
    cbn [fst snd]. rewrite Ey1, Ey2. split; [exact La1|exact Le1]. }
  intros i a e I Li.
  destruct (Hc i a e I Li) as (u & Nu & La & Le).
  exists u. split; [exact Nu|].
  apply In_nth_error in I as (j & Nj).
  pose proof (Ri j _ Nj) as Eij. cbn [fst] in Eij. subst j.
  assert (Nm : nth_error (map spanof (recs l)) i = Some (a, e))
    by (rewrite nth_error_map, Nj; reflexivity).
  assert (Ng : nth_error (spans_of us) i =
    Some (length (concat (firstn i us)), length (concat (firstn i us)) + length u)).
  { unfold spans_of.
    destruct (nth_error (spans_from 0 us) i) as [(a0 & e0)|] eqn:Nsp;
      [|exfalso; apply nth_error_None in Nsp; rewrite spans_from_len in Nsp;
        assert (Li2 : length us <= i) by exact Nsp;
        assert (Li3 : i < length us) by (rewrite Lu; exact Li); lia].
    destruct (spans_from_nth us 0 i a0 e0 Nsp) as (u0 & Nu0 & Ea0 & Ee0).
    assert (Eu0 : u = u0) by exact (nth_error_det us i u u0 Nu Nu0). subst u0.
    cbn [Nat.add] in Ea0. subst a0 e0. reflexivity. }
  pose proof (tilings_agree 0 (map spanof (recs l)) (spans_of us) Sc Sg Lcount Lend Hcont
    i (a, e) (length (concat (firstn i us)), length (concat (firstn i us)) + length u) Nm Ng) as Eq.
  injection Eq as <- <-. split; [reflexivity|reflexivity].
Qed.

(** ** HS636 (d): what the two ends' records share, and what [SentAs] alone
    does not give (HS-F272)

    [HFMulti.conn_exchange] relates the server's responses to the
    client's by [HFDuplex.SentAs].  That relation gives the version, the
    status, the reason and the fields up to runs of spaces, but its
    content clause is only
    [exists b, rsp_body r = rsp_body r' ++ b]: the client's content may be
    a beginning of the server's.  So [SentAs] on its own is not
    "the same response at both ends", and this file does not claim it is.
    [exchange_fields] states exactly what it does give, and makes the
    content an implication: once the client's content is no shorter, the
    two contents are equal.  Deriving that length fact from complete
    delivery is what HS-F272 still asks for. *)

Lemma forall2_nth {X Y} (R : X -> Y -> Prop) l1 l2 j x y :
  Forall2 R l1 l2 -> nth_error l1 j = Some x -> nth_error l2 j = Some y -> R x y.
Proof.
  intros F. revert j. induction F as [|a b l1' l2' Rab F IH]; intros [|j] N1 N2;
    cbn [nth_error] in N1, N2; try discriminate.
  - injection N1 as <-. injection N2 as <-. exact Rab.
  - exact (IH j N1 N2).
Qed.

Lemma sentas_body_full r r' : SentAs r r' ->
  length (rsp_body r) <= length (rsp_body r') -> rsp_body r = rsp_body r'.
Proof.
  intros (_ & _ & _ & _ & (b & Eb)) Lb. rewrite Eb in Lb |- *.
  rewrite length_app in Lb.
  assert (Zb : b = []) by (destruct b as [|x b]; [reflexivity|cbn [length] in Lb; lia]).
  rewrite Zb, app_nil_r. reflexivity.
Qed.

Theorem exchange_fields c d k s i :
  Steady c d (k, s) -> Framings k s -> i < c_owner k -> i < s_done s ->
  exists ws, nth_error (s_said s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k)) /\
    (forall j r r', nth_error ws j = Some r -> nth_error (got_of i (c_got k)) j = Some r' ->
       rsp_version r = rsp_version r' /\ rsp_status r = rsp_status r' /\
       rsp_reason r = rsp_reason r' /\ fs_sim (rsp_fields r) (rsp_fields r') /\
       (length (rsp_body r) <= length (rsp_body r') -> rsp_body r = rsp_body r')).
Proof.
  intros Sy F L Ld.
  destruct (conn_exchange _ _ _ _ _ Sy F L Ld)
    as (q & a & ws & w & h & u & y & _ & _ & Nws & _ & _ & _ & _ & _ & _ & F2).
  exists ws. split; [exact Nws|]. split; [exact F2|].
  intros j r r' Nr Nr'. pose proof (forall2_nth _ _ _ _ _ _ F2 Nr Nr') as S.
  destruct S as (E1 & E2 & E3 & V & Bd). split; [exact E1|]. split; [exact E2|].
  split; [exact E3|]. split; [exact V|].
  intros Lb. exact (sentas_body_full r r' (conj E1 (conj E2 (conj E3 (conj V Bd)))) Lb).
Qed.

(** ** HS636 (e): the premises on an archived run

    The general statement is only as good as the executions that meet its
    premises.  The pipelined pair of HS632 meets all of them: the two
    framing premises come from [HFMultiEx.two_done] and
    [HSProjEx.two_reads], and the rest are facts about that run's own
    state. *)

Theorem two_match : exists us, c_all two_k = concat us ++ c_in two_k /\
  length us = c_owner two_k /\
  (forall i u, nth_error us i = Some u -> exists q ws h,
     nth_error (c_sent two_k) i = Some q /\ nth_error (vgroups two_s) i = Some ws /\
     Wrote (req_method q) (offers_upgrade q) ws u false h) /\
  (forall i a e, In (i, a, e) (recs HSXPipe.l_two) -> i < c_owner two_k ->
     exists u, nth_error us i = Some u /\
       a = length (concat (firstn i us)) /\ e = a + length u).
Proof.
  assert (Lt : forall j r, In (j, r) (c_got two_k) -> j < c_owner two_k).
  { intros j r I. vm_compute in I.
    destruct I as [E|[E|F]]; [injection E as <- _|injection E as <- _|contradiction];
      vm_compute; lia. }
  assert (Ne : forall j ws, j < c_owner two_k -> nth_error (vgroups two_s) j = Some ws -> ws <> []).
  { intros j ws L N. assert (Lj : j < 2) by (vm_compute in L; lia).
    destruct j as [|[|j]]; [| |lia]; vm_compute in N; injection N as <-; discriminate. }
  assert (Ri : RecIndexed HSXPipe.l_two).
  { intros [|[|j]] x N; vm_compute in N;
      [injection N as <-; reflexivity|injection N as <-; reflexivity|destruct j; discriminate N]. }
  exact (recs_match cl2 origin2 HSXPipe.l_two two_k two_s HSXPipe.two_run
    (proj1 (proj2 HFMultiEx.two_done)) HSProjEx.two_reads Lt Ne Ri
    ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
    ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity)).
Qed.
