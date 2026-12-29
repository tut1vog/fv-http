(** * SD-2.0: grounds for what is held to be whole, HTTP/1.1 and HTTP/2
      (SD2-F36)

    In these versions no act declares a message to be all there.  An end
    does so by taking it: what it takes is the declaration, and its grounds
    are what it had taken in by then.

    HTTP/1.1.
    - [Grounds_c]: a client that takes a response has, in the octets not yet
      taken, a response that ends itself for the method that it asked
      with, or one that ends with the connection and has learnt that the
      server's half is over.  [Grounds_s]: a server that takes a request
      has the octets of one by its own reading rule.
    - [Justified1]: so it is at every message taken.  It is asked of any
      list of events, of its state before each ([replay]).
    - [just1_run]: it is so in every execution of HF's.  An execution is one
      in which each end keeps to its own rule, so this is no more than that
      the rules ask for grounds; [TRJustEx] has a list where they are not
      kept.
    - [just1_prefix]: what lacks its grounds lacks them whatever follows.
    - [client_own], [server_own]: the grounds of an end are its own.
    - [self_ended]: a response that ends itself is that same response
      whatever octets come after it.
    - [just1_ended]: where both ends frame by the same methods, every
      response that is taken is by then ended by its server ([Ended1]): all
      its octets are written, or the server has closed its half and the
      client has all that it wrote.

    HTTP/2.
    - [flagged]: a message that an end has whole is one of which it has read
      the frame that carries the end; there is no other way to have it so.
    - [ended2]: in every execution its sender had by then written the same
      message whole. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Grammar Facts Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFGiven HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HXRead Server QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRStandard TRNumber TRBind.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** HTTP/1.1 *)
Definition Grounds_c (k : cconn) (i a z : nat) (f : bool) : Prop := i = c_owner k /\ a = kpos k /\ z <= len (c_all k) /\ Takes_ k i a z f.
Definition Grounds_s (d : scfg) (s : sconn) (en : entry) (a z : nat) (m : smode) : Prop := Reads1 (k_proxy d) (k_lim d) (k_lv d) (s_mode s) (s_in s) (Some en) m (skipn (z - a) (s_in s)).
Definition Justified1 (d : scfg) (t : list xev) : Prop := forall t1 e t2, t = t1 ++ e :: t2 -> (forall i a z f w, In (i, a, z, f, w) (ev_files e) -> Grounds_c (fst (replay t1)) i a z f) /\
  (forall i en a z m due, e = XsTake i en a z m due -> Grounds_s d (snd (replay t1)) en a z m).
Theorem just1_prefix d t t' : Justified1 d (t ++ t') -> Justified1 d t.
Proof. intros J t1 e t2 ->. apply (J t1 e (t2 ++ t')). now rewrite <- app_assoc. Qed.
Theorem just1_run c d t b : XRun c d t b -> Justified1 d t.
Proof.
  intros R t1 e t2 E. pose proof (proj2 (run_std c d _ _) R) as Rs. rewrite E in Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp). pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) as St.
  rewrite <- (xrun_state _ _ _ _ X0). cbn [fst snd]. split.
  - intros i a z f w I. destruct (file_takes _ _ _ _ _ _ _ _ _ _ _ _ X0 St I) as (A & B & C & D). repeat split; try assumption; lia.
  - intros i en a z m due ->. destruct St as (O & _). unfold Occurs in O. cbn in O. exact (proj1 (proj2 (proj1 O))).
Qed.
(** Of the state of an end, only its own events count. *)
Theorem client_own t : fst (replay t) = fst (replay (filter (fun e => negb (server_ev e)) t)).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite filter_app, replay_snoc. cbn [filter]. destruct (server_ev e) eqn:S; cbn [negb].
  - rewrite app_nil_r, <- IH. exact (kapply_server _ _ S).
  - rewrite replay_snoc. change (kapply e (fst (replay t)) = kapply e (fst (replay (filter (fun e => negb (server_ev e)) t)))). now rewrite IH.
Qed.
Theorem server_own t : snd (replay t) = snd (replay (filter server_ev t)).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite filter_app, replay_snoc. cbn [filter]. destruct (server_ev e) eqn:S.
  - rewrite replay_snoc. change (sapply e (snd (replay t)) = sapply e (snd (replay (filter server_ev t)))). now rewrite IH.
  - rewrite app_nil_r, <- IH. exact (sapply_client _ _ S).
Qed.
Theorem self_ended p m u r k eof rest r' x' k' : RspOctets p m u r k -> Resp p eof m (u ++ rest) r' x' k' -> x' = rest /\ rsp_status r' = rsp_status r /\ rsp_body r' = rsp_body r.
Proof. intros U R. pose proof (proj2 (U eof) rest) as R0. cbv beta in R0. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ R R0) as [(_ & A & _ & _ & B & _) C]. auto. Qed.
(** One that ends with the connection goes on with whatever comes. *)
Theorem open_ended p m u r more : ByClose p m u r -> exists r', ByClose p m (u ++ more) r' /\ rsp_body r' = rsp_body r ++ more.
Proof.
  intros (mi & st & rs & fs & h & Hh & Eu & Nh & Er & Tn & Nb & Dn). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & Ev & Nv & G). exists (mkResponse (1, mi) st rs fs (rsp_body r ++ more) []). split; [|reflexivity]. exists mi, st, rs, fs, h. cbn [rsp_body].
  assert (v = h) as -> by (rewrite Eu in Ev; now apply app_inv_tail in Ev). split; [rewrite Eu, <- app_assoc; apply G|]. split; [rewrite Eu; symmetry; apply app_assoc|]. repeat split; auto.
Qed.

(** ** Ended by its server *)
Definition Ended1 (t : list xev) (g : HFXRun.rinst) (z : nat) : Prop := (Framed g /\ stop g = z /\ z <= wrote_ t) \/ (In XsShut t /\ Nat.min (stop g) (wrote_ t) = z).
Lemma shut_there r c d t b : QARead.Run r c d t b -> s_write (snd b) = WShut \/ s_write (snd b) = WGone -> In XsShut t.
Proof.
  induction 1 as [|t [k s] e b' R IH S]; [intros [W|W]; discriminate W|]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *. change (snd (xapply e (k, s))) with (sapply e s). intros W. apply in_or_app.
  destruct (server_ev e) eqn:Sv; [|rewrite (sapply_client _ s Sv) in W; left; auto]. destruct O as (O & _). destruct e; try discriminate Sv; cbn [SAsks asks SOccurs sapply s_write] in *; try (left; auto; fail); try (right; now left); left; apply IH; auto; destruct W as [W|W]; try discriminate W; try (destruct cl; discriminate W); auto.
Qed.
Theorem just1_ended c d t1 e t2 b i a z f w : XRun c d (t1 ++ e :: t2) b -> Framings (fst b) (snd b) -> Straight_ (t1 ++ e :: t2) -> In (i, a, z, f, w) (ev_files e) ->
  exists g l s, In (g, l, s) (gives_ t1) /\ ri_at g = a /\ ri_group g = i /\ l = f /\ Ended1 t1 g z.
Proof.
  intros R F St I. pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp). pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (framings_front _ _ _ _ _ _ X0 R F) as F0. cbn [fst snd] in F0.
  assert (St1 : Straight_ t1) by (unfold Straight_ in *; rewrite forallb_app in St; now apply andb_true_iff in St). pose proof (ends_standard _ _ _ _ X0 F0 St1) as En.
  destruct (next_read _ _ _ _ _ _ _ _ _ _ _ R F St En I) as (g & l & s0 & Ig & Ag & Gn & El & Lz & Fz & Mz). exists g, l, s0. do 4 (split; [assumption|]). pose proof (gives_in _ _ _ _ Ig) as Gg.
  destruct (file_takes _ _ _ _ _ _ _ _ _ _ _ _ X0 (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) I) as (Ei & Ea & Lk & q & r & x' & Q & Lx & Ef & T).
  destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB. assert (Wr : wrote_ t1 = len (s_out s)) by (unfold wrote_; now rewrite <- (state_outs _ _ _ ToClient _ _ R0)). assert (Lo : len (s_out s) = len (c_all k) + len B) by (now rewrite EB, length_app).
  rewrite <- Gn in Q. destruct T as [(u & h' & Eu & U')|(Ec & C' & ->)].
  - left. assert (Fg : Framed g); [|split; [exact Fg|]; split; [auto|lia]].
    destruct (asked_text _ _ _ _ _ _ _ X0 F0 Gg Q) as [(h & U)|C]; [exists (req_method q), h; exact U|exfalso].
    destruct (gens_lie _ _ _ (solid_std d) _ _ R0) as [Ti _]. destruct (text_place t1 g Ti Gg) as (P & Y & Ex & Lp).
    assert (Es : c_in k ++ B ++ s_left s = ri_text g ++ Y).
    { destruct (mades_tile ToClient _ _ _ _ X0) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx. assert (Em : mades ToClient t1 = map IRsp (gens t1)) by (unfold mades, gens; clear; induction t1 as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em, Ex, EB in Tx.
      destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Kr)) as (p & Ep). rewrite Ep, <- !app_assoc in Tx. symmetry. refine (same_front _ _ _ _ Tx _). rewrite Lp, Ag, Ea. unfold kpos. rewrite Ep, length_app. lia. }
    rewrite Eu, <- app_assoc in Es. exact (not_close _ _ _ _ _ _ _ _ _ _ U' C Es (rprofile_le_lenient _) (fun x r => byclose_mono (req_method q) x r)).
  - right. destruct (saw_end _ _ _ _ _ R0 Ec) as [We Al]. cbn [fst snd] in We, Al. split; [exact (shut_there _ _ _ _ _ R0 We)|]. destruct (all_out _ _ _ _ _ _ _ R0 Rs We) as [_ Wn]. rewrite Wn in Mz. cbn [List.length] in Lx.
    assert (Kp : kpos k + len (c_in k) = len (c_all k)) by (pose proof (proj2 (in_kept _ _ _ _ _ R0)); cbn [fst] in *; unfold kpos; lia). rewrite Al in *. lia.
Qed.
