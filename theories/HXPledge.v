(** * HFX104 to HFX107 (file HXPledge): where an end has committed itself
      that a message stops

    Facts of an execution, on each side by itself; they say nothing of
    whether the two agree, and of nothing that is wrong.

    - [Sender_pledge]: an end has begun to write a message, at least one
      octet of which is out.  Where the message stops is then settled by
      what the end itself has for one message.  [sender_one],
      [sender_kept], [sender_alone];
    - [HRun]: one more event, [HHead]: a client has read the header
      section of the response it waits for, and nothing is consumed by
      that.  The server's [XsHead] has had no counterpart.  It changes no
      state, and without it the executions are those of [HXReply.GRun],
      both ways ([hrun_strip], [strip_lift], [head_any]);
    - [Reader_pledge]: an end has read the header section of a message and
      is still in it; whatever comes, if it takes the message, it takes it
      to stop at [z]; and it can come to that.  To wait is not enough for
      this, nor is it a claim that the message will be taken: the end may
      give it up;
    - [Pledged]: this was so at some time.  [pledged_kept]: it stays a
      fact, also when the message was given up later; [pledged_one]: one
      message, one boundary; [pledged_binds];
    - [server_settled], [client_settled]: a condition on the rule by which
      the end reads, in the state it is in, that is enough. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFGiven HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QARecv HXWrite HXReply.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The client has read a header section *)
Inductive hev := HX (e : xev) | HHead (i : nat) (h : shead) (a : nat).
Definition hrule := request -> bytes -> shead -> Prop.
Definition hstd : hrule := fun q x h => RspPart (req_method q) x h [].
Definition strip : list hev -> list xev := flat_map (fun e => match e with HX e => [e] | HHead _ _ _ => [] end).
Section Run.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Definition HStep (b : cconn * sconn) (e : hev) (b' : cconn * sconn) : Prop :=
  match e with
  | HX e => GStep g c d b e b'
  | HHead i h a => let k := fst b in b' = b /\ reads k /\ i = c_owner k /\ a = kpos k /\ exists q os, c_wait k = q :: os /\ hd q (c_in k) h end.
Inductive HRun : list hev -> cconn * sconn -> Prop :=
| HR_here : HRun [] jfresh
| HR_step t b e b' : HRun t b -> HStep b e b' -> HRun (t ++ [e]) b'.
Lemma strip_app t t' : strip (t ++ t') = strip t ++ strip t'.
Proof. apply flat_map_app. Qed.
Theorem hrun_strip t b : HRun t b -> GRun g c d (strip t) b.
Proof.
  induction 1 as [|t b e b' _ IH S]; [constructor|]. rewrite strip_app. destruct e; cbn [strip flat_map app HStep] in *.
  - econstructor; eassumption.
  - destruct S as (-> & _). rewrite app_nil_r. exact IH.
Qed.
Theorem strip_lift t b : GRun g c d t b -> HRun (map HX t) b /\ strip (map HX t) = t.
Proof.
  intros R. split; [|clear; induction t; cbn; congruence]. induction R as [|t b e b' _ IH S]; [constructor|]. rewrite map_app. econstructor; [exact IH|exact S].
Qed.
(** It may be added wherever it is so, and all goes on as before. *)
Theorem head_any t b h q os : HRun t b -> reads (fst b) -> c_wait (fst b) = q :: os -> hd q (c_in (fst b)) h -> HRun (t ++ [HHead (c_owner (fst b)) h (kpos (fst b))]) b.
Proof. intros R Rd W H. econstructor; [exact R|]. cbn. eauto 8. Qed.
Lemma hrun_split t t' b : HRun (t ++ t') b -> exists b0, HRun t b0.
Proof.
  revert b. induction t' as [|e t' IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|t0 b0 e0 b1 R0 S E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0).
Qed.

(** ** The end that writes *)
Definition Sender_pledge (v : dir) (t : list hev) (a z : nat) : Prop := exists m, WrittenPrefix v (strip t) m 1 /\ mi_at m = a /\ mi_end m = z.
Theorem sender_kept v t t' a z : Sender_pledge v t a z -> Sender_pledge v (t ++ t') a z.
Proof. intros (m & W & E). exists m. split; [|exact E]. rewrite strip_app. exact (proj1 (proj2 (proj2 (proj2 (stages_kept v (strip t) (strip t') m)))) _ W). Qed.
(** Where it begins and where it stops: no other message has an octet
    there, now or later. *)
Theorem sender_alone v t t' b a z m' p : Sender_pledge v t a z -> HRun (t ++ t') b -> Generated v (strip (t ++ t')) m' -> Of m' p -> a <= p < z -> mi_at m' = a /\ mi_end m' = z.
Proof.
  intros S R G O P. destruct (sender_kept _ _ t' _ _ S) as (m & (Gm & _) & Ea & Ez). rewrite (reply_one _ _ _ v _ _ m' m p (hrun_strip _ _ R) G Gm O); [auto|]. unfold Of. lia.
Qed.
Theorem sender_one v t b a z z' : HRun t b -> Sender_pledge v t a z -> Sender_pledge v t a z' -> z = z'.
Proof.
  intros R S (m & (G & L & _) & Ea & Ez). rewrite <- (app_nil_r t) in R. rewrite <- (app_nil_r t) in G. destruct S as (m0 & (G0 & L0 & W0) & Ea0 & Ez0). unfold mi_end in *.
  symmetry. rewrite <- Ez. refine (proj2 (sender_alone v t [] b a z m a _ R G _ _)); [exists m0; repeat split; assumption|unfold Of, mi_end; lia|lia].
Qed.

(** ** The end that reads *)
(** The spans it took for a message.  What a server passes over, or
    answers with an error of its own, it did not take for one. *)
Definition ev_msgs (v : dir) (e : hev) : list (nat * nat) := match v, e with
  | ToServer, HX (XsTake _ (Took _) a z _ _) => [(a, z)]
  | ToClient, HX (XcRead _ _ a z _ _) | ToClient, HX (XcSkip _ _ a z _ _) => [(a, z)]
  | _, _ => [] end.
Definition msgs v := flat_map (ev_msgs v).
(** It has read the header section of the message at [a], and is in it. *)
Definition Inside (v : dir) (t : list hev) (b : cconn * sconn) (a : nat) : Prop := stands v b = a /\ match v with
  | ToServer => exists q, s_mode (snd b) = Bodying q
  | ToClient => exists t1 i h t2, t = t1 ++ HHead i h a :: t2 /\ msgs ToClient t2 = [] end.
Definition Reader_pledge (v : dir) (t : list hev) (a z : nat) : Prop :=
  (exists b, HRun t b /\ Inside v t b a) /\ (forall t' b z', HRun (t ++ t') b -> In (a, z') (msgs v t') -> z' = z) /\ exists t' b, HRun (t ++ t') b /\ In (a, z) (msgs v t').
Definition Pledged (v : dir) (t : list hev) (a z : nat) : Prop := exists t1 t2, t = t1 ++ t2 /\ Reader_pledge v t1 a z.
Theorem pledged_kept v t t' a z : Pledged v t a z -> Pledged v (t ++ t') a z.
Proof. intros (t1 & t2 & -> & P). exists t1, (t2 ++ t'). split; [symmetry; apply app_assoc|exact P]. Qed.
Theorem pledged_binds v t1 t2 b a z z' : Reader_pledge v t1 a z -> HRun (t1 ++ t2) b -> In (a, z') (msgs v t2) -> z' = z.
Proof. intros (_ & P & _). apply P. Qed.
Theorem pledged_one v t a z z' : Pledged v t a z -> Pledged v t a z' -> z = z'.
Proof.
  assert (K : forall t1 l x y, Reader_pledge v t1 a x -> Reader_pledge v (t1 ++ l) a y -> y = x).
  { intros t1 l x y (_ & P & _) (_ & _ & t' & b & R & I). rewrite <- app_assoc in R. apply (P _ _ _ R). unfold msgs. rewrite flat_map_app. apply in_or_app. now right. }
  intros (t1 & t2 & -> & P) (t1' & t2' & E & P'). apply app_eq_app in E as (l & [(-> & _)|(-> & _)]); [exact (K _ _ _ _ P' P)|symmetry; exact (K _ _ _ _ P P')].
Qed.

(** ** When the rule settles it *)
Lemma more_in v t t' b b' : HRun t b -> HRun (t ++ t') b' -> Begins (r_side v b) (r_side v b').
Proof.
  intros R R'. rewrite (proj1 (proj2 (reply_octets _ _ _ v _ _ (hrun_strip _ _ R)))), (proj1 (proj2 (reply_octets _ _ _ v _ _ (hrun_strip _ _ R')))). rewrite strip_app. unfold ins. rewrite flat_map_app. now exists (flat_map (got v) (strip t')).
Qed.
Lemma skip_more (x y : bytes) n : n <= len x -> Begins x y -> Begins (skipn n x) (skipn n y).
Proof. intros L (z & ->). exists z. now rewrite skip_front. Qed.
Lemma msg_at v t e a z : In (a, z) (ev_msgs v e) -> HRun (t ++ [e]) (replay (strip (t ++ [e]))) -> exists x b0, e = HX x /\ HRun t b0 /\ GStep g c d b0 x (replay (strip (t ++ [e]))).
Proof.
  intros I R. inversion R as [E|t0 b0 e0 b1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. destruct e as [x|]; [eauto|destruct v; destruct I].
Qed.
Lemma msg_split v t t' b a z : HRun (t ++ t') b -> In (a, z) (msgs v t') -> exists t1 x b0 b1, HRun (t ++ t1) b0 /\ GStep g c d b0 x b1 /\ In (a, z) (ev_msgs v (HX x)).
Proof.
  intros R I. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (t1 & t2 & ->). change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc, app_assoc in R. destruct (hrun_split _ _ _ R) as (b2 & R2).
  pose proof (reply_state _ _ _ _ _ (hrun_strip _ _ R2)) as E. rewrite E in R2. destruct (msg_at _ _ _ _ _ I R2) as (x & b0 & -> & R0 & S). exists t1, x, b0. eauto.
Qed.
(** What a server may take from where it stands has [n] octets, whatever
    is behind what it has now. *)
Theorem server_settled t b n : HRun t b ->
  (forall w q m due rest, Begins (s_in (snd b)) (v_in w) -> r_take (R_read g) w (Took q) m due rest -> len (v_in w) = n + len rest) ->
  forall t' b' z', HRun (t ++ t') b' -> In (spos (snd b), z') (msgs ToServer t') -> z' = spos (snd b) + n.
Proof.
  intros R H t' b' z' R' I. destruct (msg_split _ _ _ _ _ _ R' I) as (t1 & x & b0 & b1 & R0 & S & J). destruct b0 as [k0 s0]. destruct (reply_before _ _ _ _ _ (hrun_strip _ _ R)) as (L & E & _). destruct (reply_before _ _ _ _ _ (hrun_strip _ _ R0)) as (L0 & E0 & _).
  pose proof (gstep_facts _ _ _ _ _ _ S) as (_ & Fa). destruct x as [| | | | | | | | | | |j en a z m due| | | | | | | | |]; try destruct J; try (destruct en; destruct J; fail). destruct en as [q| |]; try destruct J as [J|[]]; try contradiction J.
  injection J as Ea Ez. subst z. subst a. cbn [gfacts wfacts xfacts fst snd] in *. destruct Fa as (_ & A & Le). destruct S as ((T & _) & _). unfold SAsks in T. cbn [asks fst snd Reads] in T. destruct T as (_ & _ & T).
  assert (B : Begins (s_in (snd b)) (s_in s0)). { rewrite E, E0, <- A. apply skip_more; [exact L|]. exact (more_in ToServer _ _ _ _ R R0). }
  pose proof (H (view s0) q m due _ B T) as X. cbn [view v_in] in X. rewrite length_skipn in X. assert (Y : len (s_in s0) = len (s_all s0) - spos s0) by (rewrite E0 at 1; apply length_skipn). lia.
Qed.
(** And the same of a client. *)
Theorem client_settled t b n : HRun t b ->
  (forall e q x rest, Begins (c_in (fst b)) x -> (exists r ck, kr_read (R_recv g) e q x r rest ck) \/ (exists st, kr_skip (R_recv g) e q x st rest) -> len x = n + len rest) ->
  forall t' b' z', HRun (t ++ t') b' -> In (kpos (fst b), z') (msgs ToClient t') -> z' = kpos (fst b) + n.
Proof.
  intros R H t' b' z' R' I. destruct (msg_split _ _ _ _ _ _ R' I) as (t1 & x & b0 & b1 & R0 & S & J). destruct b0 as [k0 s0]. destruct (reply_before _ _ _ _ _ (hrun_strip _ _ R)) as (_ & _ & L & E). destruct (reply_before _ _ _ _ _ (hrun_strip _ _ R0)) as (_ & _ & L0 & E0). cbn [fst] in *.
  assert (B : kpos k0 = kpos (fst b) -> Begins (c_in (fst b)) (c_in k0)). { intros A. rewrite E, E0, A. apply skip_more; [exact L|]. exact (more_in ToClient _ _ _ _ R R0). }
  assert (Y : len (c_in k0) = len (c_all k0) - kpos k0) by (rewrite E0 at 1; apply length_skipn).
  destruct x; try destruct J as [J|[]]; try contradiction J; injection J as Ea Ez; subst; destruct S as (G & _); cbn [Gives fst snd] in G.
  - destruct G as ((_ & A) & Le & _ & q & os & ck & _ & K & _). pose proof (H _ _ _ _ (B (eq_sym A)) (or_introl (ex_intro _ _ (ex_intro _ _ K)))) as X. rewrite length_skipn in X. lia.
  - destruct G as ((_ & A) & Le & _ & q & os & _ & K & _). pose proof (H (c_end k0) q _ (skipn (z' - kpos (fst b)) (c_in k0)) (B (eq_sym A)) (or_intror (ex_intro _ st K))) as X. rewrite length_skipn in X. lia.
Qed.
End Run.
Theorem hrun_hf hd c d t b : HRun hd (ghf c d) c d t b -> XRun c d (strip t) b.
Proof. intros R. apply reply_hf. exact (hrun_strip _ _ _ _ _ _ R). Qed.
Theorem hf_hrun hd c d t b : XRun c d t b -> HRun hd (ghf c d) c d (map HX t) b.
Proof. intros R. apply reply_hf in R. exact (proj1 (strip_lift hd _ _ _ _ _ R)). Qed.
