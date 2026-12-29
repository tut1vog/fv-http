(** * IV-XII-A, IV949 (file DeltaMute): what an execution of HF-X cannot go
      on to

    [DeltaDuo.lead] asks three things of a later count ([DeltaDuo.Before])
    that are not about growing.  They are needed whatever execution one
    started with, and whatever follows it:

    - [shut_silent]: when the server has generated a response that ends the
      connection, no request is taken and nothing more is generated.  So a
      server that answers early and closes, and reads the rest of the
      request nevertheless, has no event for the end of that request;
    - [closed_silent]: when the client has read such a response, it writes
      nothing more, and what it has read stays.  So octets that a client
      writes before it notices the close have no event after the reading;
    - [late_interim]: a 1xx for a request that was taken is generated only
      together with its final response.  So a server that takes a request,
      says 100, and has not yet decided on an answer has no event for the
      100.

    These are facts about HF-X, and no fault of an implementation.  No
    axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Response RRole HFOctets HFServerRead HFClientRead HFDuplex HFServerConn HFClientConn HFConn HFXRun HFXInst.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Mute.
Variables (c : ccfg) (d : scfg).
Local Abbreviation Run := (XRun c d).

Lemma run_ind2 (P : list xev -> cconn * sconn -> Prop) t b : Run t b -> P [] b -> (forall u e b1 b2, Run (t ++ u) b1 -> P u b1 -> XStep c d b1 e b2 -> P (u ++ [e]) b2) -> forall u b', Run (t ++ u) b' -> P u b'.
Proof.
  intros R0 H0 Hs u. induction u as [|e u IH] using rev_ind; intros b' R.
  - rewrite app_nil_r in R. rewrite (xrun_state _ _ _ _ R), <- (xrun_state _ _ _ _ R0). exact H0.
  - rewrite app_assoc in R. inversion R as [E|t0 b1 e0 b2 R1 St E]; [destruct (t ++ u); discriminate E|]. apply app_inj_tail in E as (-> & ->). exact (Hs _ _ _ _ R1 (IH _ R1) St).
Qed.

(** The server has ended the connection. *)
Theorem shut_silent t b u b' : Run t b -> s_write (snd b) <> WOpen -> Run (t ++ u) b' -> takes u = [] /\ gens u = [] /\ s_write (snd b') <> WOpen.
Proof.
  intros R N R'. revert u b' R'. apply (run_ind2 (fun u b' => takes u = [] /\ gens u = [] /\ s_write (snd b') <> WOpen) t b R); [auto|].
  intros u e b1 b2 _ (T & G & W) (O & -> & _). unfold takes, gens in *. rewrite !flat_map_app, T, G. unfold Occurs in O. cbn [flat_map app]. rewrite !app_nil_r.
  destruct e; cbn [server_ev SOccurs KOccurs fst snd] in O; destruct O as (O & _); cbn [ev_takes ev_gens xapply sapply fst snd s_write]; auto; try (destruct O as (O & _); contradiction); repeat split; discriminate.
Qed.
(** The client has read the end. *)
Theorem closed_silent t b u b' : Run t b -> c_mode (fst b) = MClosed -> Run (t ++ u) b' -> begun u = [] /\ c_out (fst b') = c_out (fst b) /\ c_all (fst b') = c_all (fst b) /\ c_got (fst b') = c_got (fst b) /\ c_mode (fst b') = MClosed.
Proof.
  intros R N R'. revert u b' R'. apply (run_ind2 (fun u b' => begun u = [] /\ c_out (fst b') = c_out (fst b) /\ c_all (fst b') = c_all (fst b) /\ c_got (fst b') = c_got (fst b) /\ c_mode (fst b') = MClosed) t b R); [auto|].
  intros u e b1 b2 _ (T & G1 & G2 & G3 & W) (O & -> & _). unfold begun in *. rewrite !flat_map_app, T. unfold Occurs in O. cbn [flat_map app]. rewrite !app_nil_r.
  destruct e; cbn [server_ev SOccurs KOccurs fst snd] in O; destruct O as (O & _); cbn [ev_begun xapply kapply with_mode fst snd c_out c_all c_got c_mode]; auto; exfalso; unfold reads in O; rewrite W in O;
    repeat match goal with H : _ /\ _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H end; try discriminate; congruence.
Qed.

(** What is taken has a number below the length of the log. *)
Lemma takes_low t b : Run t b -> forall k, In k (takes t) -> tk_num k < len (s_log (snd b)).
Proof.
  induction 1 as [|t b e b' R IH (O & -> & Fa)]; [intros k []|]. intros k I. unfold takes in *. rewrite flat_map_app in I. apply in_app_or in I. cbn [flat_map] in I. rewrite app_nil_r in I.
  assert (Mo : len (s_log (snd b)) <= len (s_log (sapply e (snd b)))) by (destruct e; cbn [sapply s_log]; rewrite ?length_app; lia).
  cbn [xapply snd]. destruct I as [I|I]; [specialize (IH k I); lia|]. destruct e; cbn [ev_takes] in I; try destruct I as [<-|[]]; try destruct I. cbn [xfacts snd] in Fa. destruct Fa as (-> & _). cbn [sapply s_log tk_num]. rewrite length_app. cbn. lia.
Qed.
Lemma wrote_last m up ws w dl k : Wrote m up ws w dl k -> exists ws0 r, ws = ws0 ++ [r] /\ interim (rsp_status r) = false.
Proof.
  intros H. induction H as [r u k Ro I Sw|r u Ro|r u k0 ws w dl k Ro I S H IH].
  - exists [], r. auto.
  - exists [], r. split; [reflexivity|]. destruct Ro as (mi & st & rs & fs & h & _ & _ & _ & -> & _ & Nb & _). cbn [rsp_status]. unfold no_body in Nb. unfold interim. apply orb_false_iff in Nb as (Nb & _). destruct (100 <=? st), (st <? 200); try reflexivity; rewrite ?orb_true_r in Nb; try discriminate Nb.
  - destruct IH as (ws0 & x & -> & I'). exists (r :: ws0), x. auto.
Qed.
Lemma insts_group i ws us : forall o a g, In g (insts i o a ws us) -> ri_group g = i.
Proof. revert us. induction ws as [|w ws IH]; intros [|u us] o a g I; cbn [insts] in I; try destruct I as [<-|I]; try destruct I; try reflexivity; exact (IH _ _ _ _ I). Qed.
Lemma last_new (l ws : list response) ws0 r : l ++ ws = ws0 ++ [r] -> ws <> [] -> In r ws.
Proof. intros E N. destruct (exists_last N) as (w1 & x & ->). rewrite app_assoc in E. apply app_inj_tail in E as (_ & <-). apply in_or_app. right. now left. Qed.
Lemma replied_last a ws w k : Replied a ws w k -> exists ws0 r, ws = ws0 ++ [r] /\ interim (rsp_status r) = false.
Proof. destruct a as [q|st m|m]; cbn [Replied]; [intros (dl & H)|intros (r & dl & -> & _ & H)|intros (r & dl & -> & _ & H)]; exact (wrote_last _ _ _ _ _ _ H). Qed.

(** A 1xx for a request that was taken comes with the final response. *)
Theorem late_interim t e b g k : Run (t ++ [e]) b -> In g (gens [e]) -> interim (rsp_status (ri_rsp g)) = true -> In k (takes t) -> tk_num k = ri_group g ->
  exists f, In f (gens [e]) /\ ri_group f = ri_group g /\ interim (rsp_status (ri_rsp f)) = false.
Proof.
  intros R Ig In_ Ik En. inversion R as [E|t0 b1 e0 b2 R1 (O & _ & Fa) E]; [destruct t; discriminate E|]. apply app_inj_tail in E as (-> & ->). pose proof (takes_low _ _ R1 _ Ik) as Lk. rewrite En in Lk.
  unfold gens in *. cbn [flat_map] in *. rewrite app_nil_r in *.
  assert (Gr : forall i gs, Answers (snd b1) i gs -> In g gs -> (exists ws0 r, map fst (s_pre (snd b1)) ++ news gs = ws0 ++ [r] /\ interim (rsp_status r) = false) -> exists f, In f gs /\ ri_group f = ri_group g /\ interim (rsp_status (ri_rsp f)) = false).
  { intros i gs (_ & _ & Eg & _) I (ws0 & r & El & Ir). apply last_new in El; [|unfold news; destruct gs; [destruct I|discriminate]]. unfold news in El. apply in_map_iff in El as (f & <- & If). exists f. split; [exact If|]. split; [|exact Ir].
    rewrite Eg in If, I. rewrite (insts_group _ _ _ _ _ _ If), (insts_group _ _ _ _ _ _ I). reflexivity. }
  destruct e; cbn [ev_gens] in *; try destruct Ig; unfold Occurs in O; cbn [server_ev SOccurs xfacts snd] in O, Fa.
  - destruct O as ((_ & _ & a & k0 & _ & Rp & _) & _). exact (Gr _ _ Fa Ig (replied_last _ _ _ _ Rp)).
  - destruct O as ((_ & _ & a & _ & _ & Rp & _) & _). exact (Gr _ _ Fa Ig (replied_last _ _ _ _ Rp)).
  - subst. destruct Fa as (_ & Eg & Ed & _). rewrite Eg, Ed in Lk. lia.
  - contradiction.
Qed.
End Mute.
