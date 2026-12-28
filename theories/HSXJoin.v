(** * HS635: two tilings of the same prefix, and the server's own layout

    HS634 proved that the client's records tile the octets the client
    consumed.  The general response correspondence needs the other end's
    tiling and a way to put the two together.  This file supplies both
    halves of that arithmetic, over byte intervals alone:

    - [spans_from_stiles]: the layout the server's own writes induce
      ([HSLayout.spans_from] over the texts it wrote) tiles its output,
      as long as no response text is empty - which is a fact of the
      protocol ([HFExpect.rspoctets_nonempty]), not an assumption about
      the client.
    - [tilings_agree]: if two tilings start and end at the same place,
      have the same number of intervals, and each interval of one lies
      inside the interval of the other at the same place, then they are
      the same intervals.  Ending at the same place is a count of octets
      - the client consumed as many as the server wrote - not an
      assumption that the records agree.  This is what turns [SORead.inst_attrib]'s containment
      ("the client's record lies inside the group the server wrote for
      the log entry of that index") into equality.

    Neither statement mentions both ends at once.  Where the containment
    premise of [tilings_agree] is to come from is a separate question,
    and this file answers only part of it (HS-F270):
    [SORead.inst_attrib] supplies containment, but under four premises -
    [SORead.STRun], [HFMulti.Framings k s], [HFClientConn.reads k], and,
    per record, [i < c_owner k] and [i < s_done s].  [Settled] below
    names the last two and [settled_attrib] discharges them; the first
    three stay premises here.  What is *not* settled by this file: a
    record of the group the server has begun but not finished
    ([i = s_done s], HF-III-H) is outside [Settled] and is reached only
    through [SORead.inst_attrib_v]; so is a record filed for a request
    the client still owns ([c_owner k <= i]); and a connection closed
    before the last group was written leaves [c_owner k <= s_done s]
    false, which is why [settled_of_done] carries that inequality as a
    hypothesis rather than proving it.

    [HSAnswer.RespSpan] is not available as a shortcut for any of this:
    it already quotes records of both ends, so it is not a condition the
    server alone can be said to meet.

    No axiom; no file of HF, of HCC-X or of another line is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HFDuplexEx HFMultiEx SORead H1Joint
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSLayout HSProjReq HSProjResp HSAfter HSXObs HSXViews HSXFirst HSXPipe HSXTile HSXMixed.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** Tilings of byte intervals *)

Fixpoint schain (a : nat) (sp : list span) : Prop :=
  match sp with [] => True | x :: t => a <= fst x /\ fst x < snd x /\ schain (snd x) t end.

Fixpoint sfin (a : nat) (sp : list span) : nat :=
  match sp with [] => a | x :: t => sfin (snd x) t end.

Fixpoint slen (sp : list span) : nat :=
  match sp with [] => 0 | x :: t => (snd x - fst x) + slen t end.

Definition STiles (a : nat) (sp : list span) : Prop := schain a sp /\ a + slen sp = sfin a sp.

Lemma schain_sum a sp : schain a sp -> a + slen sp <= sfin a sp.
Proof.
  revert a. induction sp as [|x t IH]; intros a C; [cbn; lia|].
  destruct C as (C1 & C2 & C3). pose proof (IH _ C3) as H. cbn [slen sfin]. lia.
Qed.

Lemma stiles_first a x t : STiles a (x :: t) -> fst x = a.
Proof.
  intros (C & E). destruct C as (C1 & C2 & C3). pose proof (schain_sum _ _ C3) as H.
  cbn [slen sfin] in E. lia.
Qed.

Lemma stiles_cons a x t : STiles a (x :: t) -> STiles (snd x) t.
Proof.
  intros T. pose proof (stiles_first _ _ _ T) as Ef.
  destruct T as (C & E). destruct C as (C1 & C2 & C3). split; [exact C3|].
  cbn [slen sfin] in E |- *. lia.
Qed.

Lemma stiles_fin a x t : STiles a (x :: t) -> sfin (snd x) t = sfin a (x :: t).
Proof. intros _. reflexivity. Qed.

(** ** HS635 (a): the client's records as intervals *)

Definition spanof (x : nat * nat * nat) : span := (snd (fst x), snd x).

Lemma recs_schain a rs : chain a rs -> schain a (map spanof rs).
Proof.
  revert a. induction rs as [|x t IH]; intros a C; [exact I|].
  destruct C as (C1 & C2 & C3). cbn [map schain spanof fst snd].
  split; [exact C1|]. split; [exact C2|exact (IH _ C3)].
Qed.

Lemma recs_sfin a rs : sfin a (map spanof rs) = rend a rs.
Proof.
  revert a. induction rs as [|x t IH]; intros a; [reflexivity|].
  cbn [map sfin rend spanof snd]. exact (IH (snd x)).
Qed.

Lemma recs_slen rs : slen (map spanof rs) = rlen rs.
Proof.
  induction rs as [|x t IH]; [reflexivity|].
  cbn [map slen rlen spanof fst snd]. rewrite IH. reflexivity.
Qed.

Theorem recs_stiles a rs : Tiles a rs -> STiles a (map spanof rs).
Proof.
  intros (C & E). split; [exact (recs_schain _ _ C)|].
  rewrite recs_slen, recs_sfin. exact E.
Qed.

(** ** HS635 (b): the server's own layout tiles its output *)

Theorem spans_from_stiles off ts :
  Forall (fun t : bytes => t <> []) ts -> STiles off (spans_from off ts).
Proof.
  revert off. induction ts as [|t ts IH]; intros off F; [split; [exact I|cbn; lia]|].
  inversion F as [|t0 ts0 Nt Ft]; subst.
  assert (Lt : 0 < length t) by (destruct t as [|b t]; [contradiction|cbn [length]; lia]).
  destruct (IH (off + length t) Ft) as (C & E).
  split; [cbn [spans_from schain fst snd]; split; [lia|split; [lia|exact C]]|].
  cbn [spans_from slen sfin fst snd]. lia.
Qed.

(** ** HS636's arithmetic: containment plus equal counts is equality *)

Theorem tilings_agree a rs gs :
  STiles a rs -> STiles a gs -> length rs = length gs -> sfin a rs = sfin a gs ->
  (forall j x y, nth_error rs j = Some x -> nth_error gs j = Some y ->
     fst y <= fst x /\ snd x <= snd y) ->
  forall j x y, nth_error rs j = Some x -> nth_error gs j = Some y -> x = y.
Proof.
  revert a gs. induction rs as [|x rs IH]; intros a gs Tr Tg Ln Ef In0 j x0 y0 Ex Ey;
    [destruct j; discriminate Ex|].
  destruct gs as [|y gs]; [cbn in Ln; discriminate Ln|].
  assert (Efx : fst x = a) by exact (stiles_first _ _ _ Tr).
  assert (Efy : fst y = a) by exact (stiles_first _ _ _ Tg).
  assert (Ee : snd x = snd y).
  { destruct (In0 0 x y eq_refl eq_refl) as (_ & Le).
    destruct rs as [|x' rs]; destruct gs as [|y' gs];
      [| cbn in Ln; discriminate Ln | cbn in Ln; discriminate Ln |].
    - cbn [sfin] in Ef. exact Ef.
    - assert (Ex' : fst x' = snd x) by exact (stiles_first _ _ _ (stiles_cons _ _ _ Tr)).
      assert (Ey' : fst y' = snd y) by exact (stiles_first _ _ _ (stiles_cons _ _ _ Tg)).
      destruct (In0 1 x' y' eq_refl eq_refl) as (Le' & _). lia. }
  assert (Exy : x = y).
  { destruct x as (xa, xe), y as (ya, ye). cbn [fst snd] in *. rewrite Efx, Efy, Ee. reflexivity. }
  destruct j as [|j]; cbn [nth_error] in Ex, Ey.
  - injection Ex as <-. injection Ey as <-. exact Exy.
  - refine (IH (snd x) gs (stiles_cons _ _ _ Tr) _ _ _ _ _ _ _ Ex Ey).
    + rewrite Exy. exact (stiles_cons _ _ _ Tg).
    + cbn in Ln. injection Ln as Ln. exact Ln.
    + cbn [sfin] in Ef. rewrite <- Ee in Ef. exact Ef.
    + intros j0 x1 y1 E1 E2. exact (In0 (S j0) x1 y1 E1 E2).
Qed.

(** ** HS635: the server's own response texts, and where they sit

    [server_replies_nopre] gives the decomposition of the server's output
    into one text per answered log entry; [replies_texts] names those
    texts.  With every group's text non-empty - which holds as soon as
    the group has a response in it ([replied_nonempty], from
    [HSProjResp.wrote_chunks]) - the layout those texts induce tiles the
    output.

    Note what this does *not* do: it says nothing about the client, and
    it is not [HSAnswer.RespSpan], which mentions both ends' records.
    The premises it does carry are the server's own: a run from
    [sfresh], nothing written early ([s_pre s = []]), and nothing left
    unwritten ([s_left s = []]). *)

Lemma forall_from_nth {X} (P : X -> Prop) (l : list X) :
  (forall j x, nth_error l j = Some x -> P x) -> Forall P l.
Proof.
  induction l as [|x l IH]; intros H; [constructor|].
  constructor; [exact (H 0 x eq_refl)|]. apply IH. intros j y N. exact (H (S j) y N).
Qed.

Lemma nth_error_lt {X} (l : list X) j (x : X) : nth_error l j = Some x -> j < length l.
Proof.
  revert j. induction l as [|y l IH]; intros [|j] N; cbn in N; try discriminate; cbn; [lia|].
  apply IH in N. lia.
Qed.

Lemma nth_firstn_some {X} (l : list X) n j (x : X) : nth_error (firstn n l) j = Some x -> nth_error l j = Some x.
Proof. revert l j. induction n as [|n IH]; intros [|y l] [|j]; cbn; try discriminate; auto. Qed.

Lemma replies_len l rs v ck : Replies l rs v ck -> length l = length rs.
Proof.
  induction 1 as [|l rs v a ws w k R IH Rp]; [reflexivity|].
  rewrite !length_app. cbn [length]. lia.
Qed.

Lemma replied_nonempty e ws w h : Replied e ws w h -> ws <> [] -> w <> [].
Proof.
  intros Rp Nw.
  assert (W : exists m up d, Wrote m up ws w d h).
  { destruct e as [q|st m|m]; cbn in Rp.
    - destruct Rp as (d & W). exists (req_method q), (offers_upgrade q), d. exact W.
    - destruct Rp as (r & d & Ews & _ & W). subst ws. exists m, false, d. exact W.
    - destruct Rp as (r & d & Ews & _ & W). subst ws. exists m, false, d. exact W. }
  destruct W as (m & up & d & W).
  destruct (wrote_chunks _ _ _ _ _ _ W) as (us & Ew & Lu & Ht).
  destruct ws as [|r ws]; [contradiction|].
  destruct us as [|u us]; [cbn in Lu; discriminate Lu|].
  pose proof (rsptext_nonempty m r u (Ht 0 r u eq_refl eq_refl)) as Lt.
  subst w. cbn [concat]. intros Z. apply app_eq_nil in Z as (Zu & _).
  rewrite Zu in Lt. cbn [length] in Lt. lia.
Qed.

Theorem replies_texts l rs v ck : Replies l rs v ck ->
  exists ts, length ts = length rs /\ v = concat ts /\
    (forall j ws, nth_error rs j = Some ws ->
      exists t e h, nth_error ts j = Some t /\ nth_error l j = Some e /\ Replied e ws t h) /\
    (forall j t, nth_error ts j = Some t ->
      exists ws e h, nth_error rs j = Some ws /\ nth_error l j = Some e /\ Replied e ws t h).
Proof.
  induction 1 as [|l rs v a ws w k R IH Rp].
  - exists []. split; [reflexivity|]. split; [reflexivity|].
    split; intros j x N; destruct j; discriminate N.
  - destruct IH as (ts & Lt & Ev & Hj & Hj2). pose proof (replies_len _ _ _ _ R) as Lr.
    exists (ts ++ [w]). split; [rewrite !length_app; cbn [length]; lia|].
    split; [rewrite concat_app; cbn [concat]; rewrite app_nil_r, Ev; reflexivity|].
    split.
    + intros j ws0 N.
      destruct (Nat.lt_ge_cases j (length rs)) as [Lj|Lj].
      * rewrite nth_error_app1 in N by exact Lj.
        destruct (Hj j ws0 N) as (t & e & h & Nt & Ne & Rp0).
        exists t, e, h. split; [rewrite nth_error_app1 by lia; exact Nt|].
        split; [rewrite nth_error_app1 by lia; exact Ne|exact Rp0].
      * pose proof (nth_error_lt _ _ _ N) as Lj2.
        rewrite length_app in Lj2. cbn [length] in Lj2.
        assert (Ej : j = length rs) by lia.
        subst j. rewrite nth_error_app2, Nat.sub_diag in N by lia. cbn in N. injection N as <-.
        exists w, a, k.
        split; [rewrite nth_error_app2, Lt, Nat.sub_diag by lia; reflexivity|].
        split; [rewrite nth_error_app2, Lr, Nat.sub_diag by lia; reflexivity|exact Rp].
    + intros j t N.
      destruct (Nat.lt_ge_cases j (length ts)) as [Lj|Lj].
      * rewrite nth_error_app1 in N by exact Lj.
        destruct (Hj2 j t N) as (ws0 & e & h & Nw & Ne & Rp0).
        exists ws0, e, h. split; [rewrite nth_error_app1 by (rewrite <- Lt; lia); exact Nw|].
        split; [rewrite nth_error_app1 by (rewrite Lr, <- Lt; lia); exact Ne|exact Rp0].
      * pose proof (nth_error_lt _ _ _ N) as Lj2.
        rewrite length_app in Lj2. cbn [length] in Lj2.
        assert (Ej : j = length ts) by lia.
        subst j. rewrite nth_error_app2, Nat.sub_diag in N by lia. cbn in N. injection N as <-.
        exists ws, a, k.
        split; [rewrite nth_error_app2, <- Lt, Nat.sub_diag by lia; reflexivity|].
        split; [rewrite nth_error_app2, Lt, <- Lr, Nat.sub_diag by lia; reflexivity|exact Rp].
Qed.

Theorem srv_texts_tile d s : SRun d sfresh s -> s_pre s = [] -> s_left s = [] ->
  s_done s = length (s_said s) ->
  (forall j ws, nth_error (s_said s) j = Some ws -> ws <> []) ->
  exists ts, length ts = length (s_said s) /\ s_out s = concat ts /\
    STiles 0 (spans_of ts) /\
    (forall j ws, nth_error (s_said s) j = Some ws ->
       exists t e h, nth_error ts j = Some t /\ nth_error (s_log s) j = Some e /\ Replied e ws t h).
Proof.
  intros R Np Nl Ed Ne.
  destruct (server_replies_nopre _ _ R Np) as (ck & Rp & _).
  rewrite Nl, app_nil_r in Rp.
  destruct (replies_texts _ _ _ _ Rp) as (ts & Lt & Ev & Hj & Hj2).
  exists ts. split; [exact Lt|]. split; [exact Ev|].
  split; [|intros j ws Nw; destruct (Hj j ws Nw) as (t & e & h & Nt & Nf & Rp0);
           exists t, e, h; split; [exact Nt|];
           split; [exact (nth_firstn_some _ _ _ _ Nf)|exact Rp0]].
  unfold spans_of. apply spans_from_stiles. apply forall_from_nth.
  intros j t Nt.
  destruct (Hj2 j t Nt) as (ws & e & h & Nw & _ & Rp0).
  exact (replied_nonempty _ _ _ _ Rp0 (Ne j ws Nw)).
Qed.

(** ** HS635-D: the index premises of [SORead.inst_attrib]

    [Settled k s l] says of every record the client filed that its group
    is one the client has finished owning and one the server has
    answered.  It is a condition on indices only - it compares no octets
    and no records of the two ends - and it is exactly what
    [SORead.inst_attrib] needs beyond the run itself. *)

Definition Settled (k : cconn) (s : sconn) (l : list jev) : Prop :=
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k /\ i < s_done s.

(** Where it comes from: the client files records only for groups it
    owns, and the server has answered at least as many entries as the
    client owns groups.  The second half is what a close before the last
    response, or a group still being written, takes away. *)
Lemma settled_of_done k s l :
  (forall i a e, In (i, a, e) (recs l) -> i < c_owner k) ->
  c_owner k <= s_done s -> Settled k s l.
Proof. intros H Le i a e I. pose proof (H _ _ _ I). split; [assumption|lia]. Qed.

Theorem settled_attrib c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  Settled k s l -> forall i a e, In (i, a, e) (recs l) ->
  exists x ws w h v0, GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v0 /\
    nth_error (s_log s) i = Some x /\ nth_error (s_said s) i = Some ws /\
    Replied x ws w h /\ Begins (v0 ++ w) (c_all k) /\ Begins (v0 ++ w) (s_out s) /\
    length v0 <= a < e /\ e <= length v0 + length w.
Proof.
  intros T F Rk St i a e I. destruct (St _ _ _ I) as (L & Ld).
  exact (inst_attrib _ _ _ _ _ T F Rk _ _ _ I L Ld).
Qed.

(** The condition is not vacuous: the archived runs of HS630 and HS632
    meet it. *)
Theorem first_settled : Settled HSAfter.ak4 HSAfter.as4 HSXFirst.l_first.
Proof. intros i a e I. vm_compute in I. destruct I as [E|F]; [injection E as <- <- <-|contradiction]. split; vm_compute; lia. Qed.

Theorem two_settled : Settled two_k two_s HSXPipe.l_two.
Proof.
  intros i a e I. vm_compute in I.
  destruct I as [E|[E|F]]; [injection E as <- <- <-|injection E as <- <- <-|contradiction];
    split; vm_compute; lia.
Qed.
