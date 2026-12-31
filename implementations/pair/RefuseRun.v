(** * IV1368-IV1370 (file RefuseRun): a server that refuses a request that it
      has not read to its end, as an execution of the interface of SD 2.1

    [TRLinks.pledge1] and [TRPart1.part_side] have the rule by which the
    server reads its input as a parameter ([QARead.rule]).  [refusing r] is
    [r], and one thing more: at a request that it has begun, or is about to
    begin, the server may stop.  It enters a refusal in its log, after as many
    octets as it likes, and it reads nothing afterwards.  With what status it
    refuses is left open.  Which rule there is decides which executions there
    are; what is a desync is not touched by it.

    Such an execution is had from one in which the server took that request
    whole and nothing after it ([PartRun.partly_run] has it so): only this one
    event is another one ([sw]).

    - [sw_run] (IV1368): it is an execution, of [RRun] and of [PRun];
    - [got_so] (IV1369): and what the server has read of it is each request
      before, whole, and [b0] octets of the one it refused, which it does not
      hold for the whole of it; nor is it bound to any end of it
      ([sw_unbound]);
    - [sw_quiet] (IV1370): if there was no desync, there is none now.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFAssoc HFServerRead HFClientRead HFContext Server HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRHop TRPledge.
From FvHttp Require TRLine TRCommon TRDesync TRUnits TRSpots TRRelay TRLinks TRMade1 TRPart1 TRShape.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import OneConn PartRun PartSeen PartFull.
From FvHttp Require Import HFXOctets.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module M := FvHttp.TRMade1.
Module V := FvHttp.TRPart1.
Module T := FvHttp.TRDesync.

(** ** The rule *)
Definition At_one (m : smode) : Prop := m = Reading \/ exists q, m = Bodying q.
Definition refusing (r : rule) : rule := mkRule
  (fun v a m due z => r_take r v a m due z \/ (exists st mth, a = Refused st mth) /\ At_one (v_mode v) /\ v_in v <> [] /\ m = Halted /\ due = true /\ exists b, z = skipn b (v_in v))
  (r_head r) (r_pass r).
Lemma refusing_solid r : Solid r -> Solid (refusing r).
Proof. intros [A B]. split; [|exact B]. intros v q m due z [H|((st & mth & X) & _)]; [exact (A _ _ _ _ _ H)|discriminate X]. Qed.
Lemma refusing_more r : Within r (refusing r).
Proof. repeat split; auto. intros v a m due z H. now left. Qed.

(** ** Once it has stopped *)
Definition halts (e : xev) : bool := match e with XsTake _ _ _ _ Halted _ => true | _ => false end.
Definition is_take (e : xev) : bool := match e with XsTake _ _ _ _ _ _ => true | _ => false end.
Section HALT.
Variables (d : scfg) (c : ccfg).
Local Abbreviation ref := (refusing (std d)).
Lemma halt_step b e b' : Step ref c d b e b' -> s_mode (snd b) = Halted -> is_take e = false /\ s_mode (snd b') = Halted.
Proof.
  destruct b as [k s]. cbn [snd]. intros (O & -> & Fa) H. unfold Asks, SAsks in O. cbn [fst snd] in O, Fa.
  assert (X : is_take e = false /\ (forall i q, e <> XsHead i q) /\ (forall a z m, e = XsPass a z m -> m = Halted)).
  { destruct e; cbn [server_ev asks Reads is_take] in *; (split; [|split; [|]]); try reflexivity; try discriminate.
    - exfalso. destruct O as ((_ & _ & [(R & _)|(_ & [Q|(q & Q)] & _)]) & _); cbn [view v_mode] in *; [rewrite H in R; inversion R|congruence|congruence].
    - intros j q' Ex. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Q). congruence.
    - intros a1 z1 m1 [= <- <- <-]. destruct O as ((_ & _ & [(Q & _)|(_ & _ & Q)]) & _); cbn [view v_mode] in *; congruence. }
  destruct X as (X1 & X2 & X3). split; [exact X1|]. destruct e; try discriminate X1; cbn [xapply sapply snd fst s_mode]; try exact H; try reflexivity; [destruct (X2 _ _ eq_refl)|exact (X3 _ _ _ eq_refl)|destruct cl; [reflexivity|exact H]|destruct cl; [reflexivity|exact H]].
Qed.
Lemma halt_run e1 e2 b : Run ref c d (e1 ++ e2) b -> existsb halts e1 = true -> existsb is_take e2 = false /\ s_mode (snd b) = Halted.
Proof.
  assert (One : forall e1 b, Run ref c d e1 b -> existsb halts e1 = true -> s_mode (snd b) = Halted).
  { clear. induction 1 as [|t b e b' R IH S]; [discriminate|]. rewrite existsb_app. cbn [existsb]. rewrite orb_false_r. intros H. apply orb_true_iff in H as [H|H]; [exact (proj2 (halt_step _ _ _ S (IH H)))|]. destruct S as (_ & -> & _). destruct b, e; try discriminate H. destruct m; try discriminate H. reflexivity. }
  revert b. induction e2 as [|e e2 IH] using rev_ind; intros b R H; [rewrite app_nil_r in R; split; [reflexivity|exact (One _ _ R H)]|]. rewrite app_assoc in R. destruct (run_last _ _ _ _ _ _ R) as (b0 & R0 & S). destruct (IH _ R0 H) as (N & Hm). destruct (halt_step _ _ _ S Hm) as (N' & Hm'). split; [|exact Hm']. rewrite existsb_app, N. cbn. now rewrite N'.
Qed.
End HALT.
(** Then no request is had for whole that was not before. *)
Lemma whole_stays e2 : existsb is_take e2 = false -> forall bk a n, In (a, n, true) (bk_got (fold_left enter e2 bk)) -> In (a, n, true) (bk_got bk).
Proof.
  induction e2 as [|e e2 IH]; intros H bk a n I; [exact I|]. cbn [existsb] in H. apply orb_false_iff in H as (H & H2). cbn [fold_left] in I. apply (IH H2) in I. destruct bk as [i p g en w bb], e; try discriminate H; cbn in *; try exact I. apply in_app_or in I as [I|[I|[]]]; [exact I|discriminate I].
Qed.

(** ** The one event *)
Section SWAP.
Variables (n st b0 : nat) (mth : bytes).
Definition sw (e : xev) : xev := match e with XsTake i (Took q) a z m due => if i =? n then XsTake i (Refused st mth) a (a + b0) m due else e | _ => e end.
Definition sw1 (e : M.rev1) : M.rev1 := match e with M.ROf e => M.ROf (sw e) | e => e end.
Definition sw2 (e : V.tev) : V.tev := match e with V.PEv e => V.PEv (sw1 e) | e => e end.
Lemma sw_not e : is_take e = false -> sw e = e. Proof. destruct e; try reflexivity. discriminate. Qed.
Lemma sw_flat {A} (f : xev -> list A) c : (forall i en a z m due, f (XsTake i en a z m due) = []) -> flat_map f (map sw c) = flat_map f c.
Proof. intros N. induction c as [|e c IH]; [reflexivity|]. cbn. rewrite IH. f_equal. destruct e; try reflexivity. cbn. destruct en; try reflexivity. destruct (i =? n); now rewrite !N. Qed.
Lemma sw_conn t : M.conn (map sw1 t) = map sw (M.conn t).
Proof. induction t as [|e t IH]; [reflexivity|]. unfold M.conn in *. cbn [map flat_map]. rewrite map_app, IH. now destruct e. Qed.
Lemma sw_makes t : M.makes (map sw1 t) = M.makes t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold M.makes in *. cbn [map flat_map]. rewrite IH. now destruct e. Qed.
Lemma sw_labels t : M.labels (map sw1 t) = M.labels t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold M.labels in *. cbn [map flat_map]. rewrite IH. now destruct e. Qed.
Lemma sw_bare t : V.bare (map sw2 t) = map sw1 (V.bare t).
Proof. induction t as [|e t IH]; [reflexivity|]. unfold V.bare in *. cbn [map flat_map]. rewrite map_app, IH. f_equal. destruct e as [e|]; [|reflexivity]. destruct e; reflexivity. Qed.
Lemma sw_pconn t : V.pconn (map sw2 t) = map sw (V.pconn t). Proof. unfold V.pconn. now rewrite sw_bare, sw_conn. Qed.
Lemma sw_begun c : begun (map sw c) = begun c. Proof. apply sw_flat. reflexivity. Qed.
Lemma sw_gives c : gives_ (map sw c) = gives_ c. Proof. apply sw_flat. reflexivity. Qed.
Lemma sw_files c : files_ (map sw c) = files_ c. Proof. apply sw_flat. reflexivity. Qed.
Lemma sw_outs w c : outs w (map sw c) = outs w c. Proof. apply sw_flat. destruct w; reflexivity. Qed.
Lemma sw_ins w c : ins w (map sw c) = ins w c. Proof. apply sw_flat. destruct w; reflexivity. Qed.
Lemma sw_wrote c : wrote_ (map sw c) = wrote_ c. Proof. unfold wrote_. now rewrite sw_outs. Qed.
Lemma sw_shut c : In XsShut (map sw c) <-> In XsShut c.
Proof. rewrite in_map_iff. split; [intros (e & E & I); destruct e; try discriminate E; [cbn in E; destruct en; try discriminate E; destruct (i =? n); discriminate E|exact I]|intros I; exists XsShut; auto]. Qed.
Lemma sw_use t p j : V.Ptakes (map sw2 t) p j <-> V.Ptakes t p j.
Proof. unfold V.Ptakes. rewrite in_map_iff. split; [intros (e & E & I); destruct e as [[]|]; try discriminate E; injection E as -> ->; exact I|intros I; exists (V.PEv (M.RTake p j)); auto]. Qed.
Lemma sw_part t a z f : V.In_part (map sw2 t) a z f <-> V.In_part t a z f.
Proof. unfold V.In_part. rewrite in_map_iff. split; [intros (e & E & I); destruct e as [|]; try discriminate E; injection E as -> -> ->; exact I|intros I; exists (V.PPart a z f); auto]. Qed.

(** ** It is an execution *)
Variables (c : ccfg) (d : scfg).
Local Abbreviation ref := (refusing (std d)).
Variables (P C : list xev) (q : request) (a0 z0 : nat).
Local Abbreviation Tk := (XsTake n (Took q) a0 z0 Halted true).
Hypothesis Lb : a0 + b0 <= z0.
Hypothesis Fix_ : forall e, In e P -> sw e = e.
Definition early (e : xev) : bool := match e with XsEarly _ _ => true | _ => false end.
Hypothesis Ne : forall e, In e P -> early e = false.
(** What comes behind: nothing is read, and the one response is one. *)
Definition Told_so (e : xev) : Prop := calm e = true /\ forall gs cl, e = XsAnswer n gs cl -> cl = true /\ exists r u dd k, news gs = [r] /\ map ri_text gs = [u] /\ rsp_status r = st /\ Wrote mth false [r] u dd k /\ k <> CTunnel /\ Cut mth [r] [u].
Hypothesis Ct : forall e, In e C -> Told_so e.
Record Near_s (s s1 : sconn) : Prop := {
  ns_all : s_all s1 = s_all s; ns_end : s_end s1 = s_end s; ns_mode : s_mode s1 = s_mode s; ns_due : s_due s1 = s_due s; ns_done : s_done s1 = s_done s; ns_said : s_said s1 = s_said s;
  ns_out : s_out s1 = s_out s; ns_left : s_left s1 = s_left s; ns_write : s_write s1 = s_write s; ns_pre : s_pre s1 = s_pre s;
  ns_log : exists L, len L = n /\ s_log s = L ++ [Took q] /\ s_log s1 = L ++ [Refused st mth] }.
Definition Sim (t : list xev) (b b1 : cconn * sconn) : Prop := s_pre (snd b) = [] /\ ((len t <= len P /\ b1 = b) \/ (len P < len t /\ fst b1 = fst b /\ Near_s (snd b) (snd b1))).
Lemma place t e rest : t ++ e :: rest = P ++ Tk :: C -> (len t < len P /\ In e P) \/ (len t = len P /\ e = Tk) \/ (len P < len t /\ In e C).
Proof.
  intros E. pose proof (f_equal (fun l => nth_error l (len t)) E) as N. cbn beta in N. rewrite nth_error_app2, Nat.sub_diag in N by lia. cbn [nth_error] in N. symmetry in N. destruct (Nat.lt_trichotomy (len t) (len P)) as [L|[L|L]].
  - left. split; [exact L|]. rewrite nth_error_app1 in N by exact L. exact (nth_error_In _ _ N).
  - right. left. split; [exact L|]. rewrite nth_error_app2, L, Nat.sub_diag in N by lia. injection N as <-. reflexivity.
  - right. right. split; [exact L|]. rewrite nth_error_app2 in N by lia. destruct (len t - len P) as [|j] eqn:J; [lia|]. cbn [nth_error] in N. exact (nth_error_In _ _ N).
Qed.
Lemma pre_step b e b' : Step (std d) c d b e b' -> early e = false -> s_pre (snd b) = [] -> s_pre (snd b') = [].
Proof. destruct b as [k s]. intros (_ & -> & _) N E. destruct e; try discriminate N; cbn in *; auto. Qed.
Lemma sw_step t b b1 e rest b' : t ++ e :: rest = P ++ Tk :: C -> Sim t b b1 -> Step (std d) c d b e b' -> exists b1', Step ref c d b1 (sw e) b1' /\ Sim (t ++ [e]) b' b1'.
Proof.
  intros E (Pr & Si) S. unfold Sim. rewrite length_app. cbn [List.length]. destruct (place _ _ _ E) as [(L & I)|[(L & ->)|(L & I)]].
  - destruct Si as [(_ & ->)|(L' & _)]; [|lia]. rewrite (Fix_ _ I). exists b'. split; [exact (step_more _ _ _ _ _ _ _ (refusing_more _) S)|]. split; [exact (pre_step _ _ _ S (Ne _ I) Pr)|]. left. split; [lia|reflexivity].
  - destruct Si as [(_ & ->)|(L' & _)]; [|lia]. pose proof (pre_step _ _ _ S eq_refl Pr) as Pr'. pose proof (so_take _ (solid_std d)) as Sv. destruct b as [k s]. destruct S as (O & -> & Fa). cbn [sw]. rewrite Nat.eqb_refl.
    unfold Asks, SAsks in O. cbn [server_ev asks Reads fst snd] in O. destruct O as ((W & Nb & R) & Bg & Fn). specialize (Sv _ _ _ _ _ R). cbn [xfacts fst snd] in Fa. destruct Fa as (Fi & Fs & Fl & Fz).
    eexists. split; [split; [|split; [reflexivity|]]|].
    + unfold Asks, SAsks. cbn [server_ev asks Reads fst snd]. split; [|split; [exact Bg|exact Fn]]. split; [exact W|]. split; [discriminate|]. right. split; [eauto|]. split; [|split; [|eauto]].
      * destruct R as (R & _). cbn [view v_mode] in *. inversion R; [left|right]; eauto.
      * intros Z. rewrite Z in Sv. cbn in Sv. lia.
    + cbn [xfacts fst snd]. repeat split; auto; lia.
    + split; [exact Pr'|]. right. split; [lia|]. split; [reflexivity|]. split; try reflexivity. exists (s_log s). split; [symmetry; exact Fi|]. split; reflexivity.
  - destruct Si as [(L' & _)|(_ & Ek & Nr)]; [lia|]. destruct (Ct _ I) as (Cm & An). assert (Es : sw e = e) by (apply sw_not; destruct e; try reflexivity; discriminate Cm). rewrite Es.
    assert (Pr' : s_pre (snd b') = []) by (refine (pre_step _ _ _ S _ Pr); destruct e; try reflexivity; discriminate Cm).
    destruct b as [k s], b1 as [k1 s1]. cbn [fst snd] in *. subst k1. destruct Nr as [N1 N2 N3 N4 N5 N6 N7 N8 N9 N10 (Lg & N11 & N12 & N13)]. destruct S as (O & -> & Fa).
    assert (Nr' : forall x, calm e = true -> x = sapply e s1 -> Near_s (sapply e s) x).
    { intros x Q ->. destruct e; try discriminate Q; cbn [sapply]; split; cbn; rewrite ?N1, ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8, ?N9, ?N10; try reflexivity; exists Lg; auto. }
    exists (xapply e (k, s1)). split; [|split; [exact Pr'|right; split; [lia|split; [reflexivity|exact (Nr' _ Cm eq_refl)]]]].
    split; [|split; [reflexivity|]].
    + unfold Asks, SAsks in *. cbn [fst snd] in *. destruct e; try discriminate Cm; cbn [server_ev asks] in *; try (cbn in O |- *; rewrite ?N1, ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8, ?N9, ?N10; unfold WriteEnded in *; rewrite ?N1, ?N2, ?N3, ?N4, ?N5, ?N6, ?N7, ?N8, ?N9, ?N10; exact O).
      destruct O as (O & Bg & Fn). split; [|cbn in Bg, Fn |- *; rewrite N1, N2; auto]. cbn [SOccurs] in *. rewrite ?N4, ?N5, ?N8, ?N9, ?N10, ?N13. destruct O as (W & Le & en & kk & Nl & Rp & K1 & K2 & K3 & K4 & K5 & K6). split; [exact W|]. split; [exact Le|].
      cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ei & _). rewrite N12, length_app in *. cbn [List.length] in *. rewrite Pr in *. destruct (Nat.eq_dec (s_done s) n) as [Dn|Dn].
      * rewrite Dn in *. subst i. destruct (An _ _ eq_refl) as (-> & r & u & dd & k2 & Q1 & Q2 & Q3 & Q4 & Q5 & _). exists (Refused st mth), k2. rewrite nth_error_app2, N11, Nat.sub_diag by lia. split; [reflexivity|]. unfold text_of. rewrite Q1, Q2 in *. cbn [map app concat pre_text] in *. rewrite app_nil_r. split; [exists r, dd; auto|]. split; [exact Q5|]. split; [auto|]. split; [auto|]. split; [exact K4|]. split; [exact K5|discriminate].
      * assert (Ll : s_done s < len Lg) by (assert (s_done s < len (Lg ++ [Took q])) by (apply nth_error_Some; congruence); rewrite length_app in *; cbn in *; lia). exists en, kk. rewrite nth_error_app1 in * by exact Ll. auto 12.
    + cbn [xfacts fst snd] in *. destruct e; try discriminate Cm; cbn [xfacts fst snd] in *; rewrite ?N8; try exact Fa. unfold Answers in *. rewrite N5, N7, N8, N10, N13, N12 in *. destruct Fa as (Fa & Ei & Gs & en & Nl & Cu). split; [exact Fa|]. split; [exact Ei|]. split; [exact Gs|].
      destruct (Nat.eq_dec i n) as [->|Dn].
      * destruct (An _ _ eq_refl) as (_ & r & u & dd & k2 & Q1 & Q2 & _ & _ & _ & Q6). exists (Refused st mth). rewrite nth_error_app2, N11, Nat.sub_diag by lia. split; [reflexivity|]. rewrite Q1, Q2. exact Q6.
      * assert (Ll : i < len Lg) by (assert (i < len (Lg ++ [Took q])) by (apply nth_error_Some; congruence); rewrite length_app in *; cbn in *; lia). exists en. rewrite nth_error_app1 in * by exact Ll. auto.
Qed.
(** IV1368 *)
Theorem sw_run t b : M.RRun (std d) c d t b -> forall rest, M.conn t ++ rest = P ++ Tk :: C -> exists b1, M.RRun ref c d (map sw1 t) b1 /\ Sim (M.conn t) b b1.
Proof.
  induction 1 as [|t b src R IH H|t b v ks b' R IH S L F|t b e b' R IH S W|t b p j R IH H B]; intros rest E.
  - exists jfresh. split; [constructor|]. split; [reflexivity|]. left. split; [cbn; lia|reflexivity].
  - rewrite M.conn_app in *. cbn [M.conn flat_map M.wire1 app] in *. rewrite app_nil_r in *. destruct (IH _ E) as (b1 & R1 & Si). exists b1. split; [|exact Si]. rewrite map_app. apply M.RR_make; [exact R1|]. intros j Ej. unfold M.Begun1. rewrite sw_conn, sw_begun. exact (H _ Ej).
  - rewrite M.conn_app in *. cbn [M.conn flat_map M.wire1 app] in *. rewrite <- app_assoc in E. cbn [app] in E. destruct (IH _ E) as (b1 & R1 & Si). destruct (sw_step _ _ _ _ _ _ E Si S) as (b1' & S1 & Si'). exists b1'. split; [|exact Si']. rewrite map_app. apply (M.RR_write _ _ _ _ b1); [exact R1|exact S1|exact L|rewrite sw_makes; exact F].
  - rewrite M.conn_app in *. cbn [M.conn flat_map M.wire1 app] in *. rewrite <- app_assoc in E. cbn [app] in E. destruct (IH _ E) as (b1 & R1 & Si). destruct (sw_step _ _ _ _ _ _ E Si S) as (b1' & S1 & Si'). exists b1'. split; [|exact Si']. rewrite map_app. apply (M.RR_of _ _ _ _ b1); [exact R1|exact S1|]. destruct e; try exact W. cbn. destruct en; try reflexivity. destruct (i =? n); reflexivity.
  - rewrite M.conn_app in *. cbn [M.conn flat_map M.wire1 app] in *. rewrite app_nil_r in *. destruct (IH _ E) as (b1 & R1 & Si). exists b1. split; [|exact Si]. rewrite map_app. apply M.RR_take; [exact R1| |].
    + destruct H as (i & H). exists i. unfold M.Filed_as in *. rewrite sw_conn, sw_files. exact H.
    + unfold M.Begun1. rewrite sw_conn, sw_begun. exact B.
Qed.
Lemma sim_client t b b1 : Sim t b b1 -> fst b1 = fst b. Proof. intros (_ & [(_ & ->)|(_ & E & _)]); [reflexivity|exact E]. Qed.
Theorem sw_prun t b : V.PRun (std d) c d t b -> forall rest, V.pconn t ++ rest = P ++ Tk :: C -> exists b1, V.PRun ref c d (map sw2 t) b1 /\ fst b1 = fst b.
Proof.
  induction 1 as [|t b e b' R IH U Rb|t b p j R IH H B|t b a z f R IH E L]; intros rest Er.
  - exists jfresh. split; [constructor|reflexivity].
  - rewrite V.pconn_app in Er. rewrite <- app_assoc in Er. destruct (IH _ Er) as (b1 & R1 & _). assert (Ep : V.pconn [V.PEv e] = M.conn [e]) by (unfold V.pconn, V.bare; cbn; rewrite U; reflexivity). rewrite Ep in Er.
    destruct (sw_run _ _ Rb rest) as (b2 & R2 & Si); [rewrite M.conn_app, <- app_assoc; exact Er|]. exists b2. split; [|exact (sim_client _ _ _ Si)]. rewrite map_app. apply (V.PR_old _ _ _ _ b1); [exact R1|destruct e; try reflexivity; discriminate U|]. rewrite sw_bare. rewrite map_app in R2. exact R2.
  - rewrite V.pconn_app in Er. cbn in Er. rewrite app_nil_r in Er. destruct (IH _ Er) as (b1 & R1 & E1). exists b1. split; [|exact E1]. rewrite map_app. apply V.PR_take; [exact R1| |].
    + destruct H as [(i & H)|H]; [left; exists i; unfold M.Filed_as in *; rewrite sw_pconn, sw_files; exact H|right]. destruct H as (a & z & f & I & H). exists a, z, f. split; [apply sw_part; exact I|exact H].
    + unfold M.Begun1. rewrite sw_pconn, sw_begun. exact B.
  - rewrite V.pconn_app in Er. cbn in Er. rewrite app_nil_r in Er. destruct (IH _ Er) as (b1 & R1 & E1). exists b1. split; [|exact E1]. rewrite map_app. apply V.PR_part; [exact R1|rewrite E1; exact E|rewrite E1; exact L].
Qed.
End SWAP.

(** ** What was read, and what was not *)
(** The requests that are taken before it: the connection goes on. *)
Fixpoint go_all (i a : nat) (ql : list (request * bytes)) : list xev := match ql with [] => [] | (q, u) :: r => XsTake i (Took q) a (a + len u) Reading false :: go_all (S i) (a + len u) r end.
Lemma take_last q u : forall tk i a, take_all i a (tk ++ [(q, u)]) = go_all i a tk ++ [XsTake (i + len tk) (Took q) (a + len (qtext tk)) (a + len (qtext tk) + len u) Halted true].
Proof.
  induction tk as [|[q0 u0] tk IH]; intros i a; [cbn; now rewrite !Nat.add_0_r|]. cbn [app take_all go_all]. rewrite IH. destruct (tk ++ [(q, u)]) as [|x l] eqn:E; [destruct tk; discriminate E|]. cbn [app]. f_equal. f_equal. unfold qtext. cbn [map concat List.length snd]. rewrite length_app. do 2 f_equal; lia.
Qed.
Lemma first_next {A} (l : list A) n x : nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof. revert l. induction n as [|n IH]; intros [|y l] N; try discriminate N; [injection N as ->; reflexivity|cbn; f_equal; exact (IH _ N)]. Qed.
Definition pre_events (ql : list (request * bytes)) (n : nat) : list xev := ask_all 0 0 ql ++ XsArrive (qtext ql) :: go_all 0 0 (firstn n ql).
Lemma half_last ql n q u : nth_error ql n = Some (q, u) -> half_events ql (S n) = pre_events ql n ++ [XsTake n (Took q) (len (qtext (firstn n ql))) (len (qtext (firstn n ql)) + len u) Halted true].
Proof.
  intros N. assert (Ln : len (firstn n ql) = n) by (rewrite length_firstn; assert (n < len ql) by (apply nth_error_Some; congruence); lia). unfold half_events, pre_events. rewrite (first_next _ _ _ N), take_last, Ln, <- app_assoc. reflexivity.
Qed.
Lemma go_index tk : forall i a e, In e (go_all i a tk) -> exists j q x z, e = XsTake j (Took q) x z Reading false /\ i <= j < i + len tk.
Proof. induction tk as [|[q u] tk IH]; intros i a e I; [destruct I|]. destruct I as [<-|I]; [do 4 eexists; split; [reflexivity|cbn; lia]|]. destruct (IH _ _ _ I) as (j & q0 & x & z & -> & L). do 4 eexists. split; [reflexivity|cbn; lia]. Qed.
Lemma ask_index ql : forall i a e, In e (ask_all i a ql) -> (exists j q u x, e = XcStart j q u x) \/ exists w, e = XcWrite w.
Proof. induction ql as [|[q u] ql IH]; intros i a e I; [destruct I|]. destruct I as [<-|[<-|I]]; [left; eauto 6|right; eauto|exact (IH _ _ _ I)]. Qed.
Lemma pre_index ql n e : In e (pre_events ql n) -> (exists j q u x, e = XcStart j q u x) \/ (exists w, e = XcWrite w) \/ (exists w, e = XsArrive w) \/ exists j q x z, e = XsTake j (Took q) x z Reading false /\ j < n.
Proof.
  unfold pre_events. rewrite in_app_iff. cbn [In]. intros [I|[<-|I]]; [apply ask_index in I as [I|I]; auto|eauto|]. apply go_index in I as (j & q & x & z & -> & L). right. right. right. do 4 eexists. split; [reflexivity|]. rewrite length_firstn in L. lia.
Qed.
Lemma take_in b i en a z m due : bk_in (enter b (XsTake i en a z m due)) = bk_in b.
Proof. destruct b as [x p g l w bb]. cbn -[Nat.ltb]. destruct w; [reflexivity|]. destruct (p <? z); [reflexivity|]. destruct (_ && _); reflexivity. Qed.
Lemma go_book (ql : list (request * bytes)) : forall tk i m b, (exists r, skipn m ql = tk ++ r) -> Forall (fun x => snd x <> []) tk -> Read_so ql m b -> m + len tk <= len ql ->
  let a := len (qtext (firstn m ql)) in along (fun b => exists j, j <= m + len tk /\ Read_so ql j b) b (go_all i a tk) /\ Read_so ql (m + len tk) (fold_left enter (go_all i a tk) b) /\ bk_in (fold_left enter (go_all i a tk) b) = bk_in b.
Proof.
  induction tk as [|[q u] tk IH]; intros i m b (r & E) Ne R Lm a.
  - cbn. rewrite Nat.add_0_r. split; [|split; [exact R|reflexivity]]. split; [|exact I]. exists m. auto.
  - assert (N : nth_error ql m = Some (q, u)) by (rewrite <- (Nat.add_0_r m), <- nth_error_skipn, E; reflexivity). inversion Ne as [|? ? Nu Ne']; subst. cbn in Nu, Lm. cbn [go_all].
    pose proof (read_so_next ql m b q u i a Reading false N Nu eq_refl R) as X0.
    pose proof (IH (S i) (S m) _ ltac:(exists r; rewrite <- (skipn_skipn 1 m), E; reflexivity) Ne' X0 ltac:(lia)) as Y. cbv zeta in Y. rewrite (first_next _ _ _ N) in Y. replace (len (qtext (firstn m ql ++ [(q, u)]))) with (a + len u) in Y by (unfold a, qtext; rewrite map_app, concat_app, length_app; cbn; now rewrite app_nil_r).
    destruct Y as (Y1 & Y2 & Y3). replace (m + len ((q, u) :: tk)) with (S m + len tk) by (cbn; lia). split; [split; [exists m; split; [lia|exact R]|exact Y1]|]. split; [exact Y2|]. cbn [fold_left]. etransitivity; [exact Y3|apply take_in].
Qed.
Section READ.
Variables (ql : list (request * bytes)) (n b0 st : nat) (mth : bytes) (q : request) (u : bytes) (C : list xev).
Hypotheses (N : nth_error ql n = Some (q, u)) (Nes : Forall (fun x => snd x <> []) ql) (Lb : b0 <= len u) (Cm : Forall (fun e => calm e = true) C).
Local Abbreviation a0 := (len (qtext (firstn n ql))).
Local Abbreviation sw := (sw n st b0 mth).
Local Abbreviation evs := (half_events ql (S n) ++ C).
(** The books of the server, at every moment. *)
Definition Stood_so (b : book) : Prop := (exists m, m <= n /\ Read_so ql m b) \/ (bk_got b = map whole_at (qins 0 0 (firstn n ql)) ++ [(a0, b0, false)] /\ bk_pos b = a0 + b0 /\ (bk_at b = true -> b0 = 0)).
Lemma n_there : n < len ql. Proof. apply nth_error_Some. congruence. Qed.
Lemma pre_fix e : In e (pre_events ql n) -> sw e = e /\ early e = false /\ halts e = false.
Proof. intros I. apply pre_index in I as [(? & ? & ? & ? & ->)|[(? & ->)|[(? & ->)|(j & ? & ? & ? & -> & L)]]]; auto. cbn. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. auto. Qed.
Lemma calm_fix e : calm e = true -> sw e = e. Proof. intros Q. apply sw_not. destruct e; try reflexivity; discriminate Q. Qed.
Lemma evs_sw : map sw evs = pre_events ql n ++ XsTake n (Refused st mth) a0 (a0 + b0) Halted true :: C.
Proof.
  rewrite (half_last _ _ _ _ N), <- app_assoc, map_app. cbn [app map]. cbn [RefuseRun.sw]. rewrite Nat.eqb_refl. f_equal; [|f_equal].
  - rewrite <- (map_id (pre_events ql n)) at 2. apply map_ext_in. intros e I. exact (proj1 (pre_fix e I)).
  - rewrite <- (map_id C) at 2. apply map_ext_in. intros e I. rewrite Forall_forall in Cm. exact (calm_fix e (Cm e I)).
Qed.
Lemma u_some : u <> []. Proof. rewrite Forall_forall in Nes. exact (Nes _ (nth_error_In _ _ N)). Qed.
Lemma text_past : a0 + len u <= len (qtext ql).
Proof. rewrite <- (firstn_skipn (S n) ql) at 2. rewrite (first_next _ _ _ N). unfold qtext. rewrite !map_app, !concat_app, !length_app. cbn. rewrite app_nil_r. lia. Qed.
Definition Before (b : book) : Prop := exists m, m <= n /\ Read_so ql m b.
Lemma books_pre : along Before book0 (pre_events ql n) /\ Read_so ql n (book_of (pre_events ql n)) /\ bk_in (book_of (pre_events ql n)) = len (qtext ql).
Proof.
  unfold book_of, pre_events. pose proof n_there as Ln.
  assert (R0 : Read_so ql 0 book0) by (split; reflexivity). assert (Up : forall m b, m <= n -> Read_so ql m b -> Before b) by (intros m b L R; exists m; auto).
  assert (A1 : Forall still_b (ask_all 0 0 ql)) by (apply Forall_forall; intros e I; apply ask_index in I as [(? & ? & ? & ? & ->)|(? & ->)]; exact Logic.I).
  destruct (still_along ql 0 _ A1 book0 R0) as (B1 & B2). assert (I1 : bk_in (fold_left enter (ask_all 0 0 ql) book0) = 0).
  { assert (G : forall c b, (forall e, In e c -> (exists j q u x, e = XcStart j q u x) \/ exists w, e = XcWrite w) -> bk_in (fold_left enter c b) = bk_in b).
    { clear. induction c as [|e c IH]; intros b H; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros x I; apply H; now right). destruct (H e (or_introl eq_refl)) as [(? & ? & ? & ? & ->)|(? & ->)]; destruct b; reflexivity. }
    rewrite G; [reflexivity|apply ask_index]. }
  rewrite fold_left_app. cbn [fold_left]. set (b1 := fold_left enter (ask_all 0 0 ql) book0) in *.
  pose proof (still_so ql 0 (XsArrive (qtext ql)) b1 Logic.I B2) as B3. assert (I2 : bk_in (enter b1 (XsArrive (qtext ql))) = len (qtext ql)) by (destruct b1; cbn in *; lia). set (b2 := enter b1 _) in *.
  assert (Lf : len (firstn n ql) = n) by (rewrite length_firstn; lia).
  destruct (go_book ql (firstn n ql) 0 0 b2 ltac:(exists (skipn n ql); cbn; symmetry; apply firstn_skipn) ltac:(rewrite <- (firstn_skipn n ql) in Nes; exact (proj1 (proj1 (Forall_app _ _ _) Nes))) B3 ltac:(lia)) as (D1 & D2 & D3).
  cbn [firstn qtext map concat List.length Nat.add] in D1, D2, D3. unfold qtext in D1, D2, D3. cbn [map concat List.length] in D1, D2, D3. rewrite Lf in D1, D2.
  split; [|split; [exact D2|rewrite D3; exact I2]].
  apply along_app; [refine (along_imp _ _ _ _ _ B1); intros b R; exact (Up 0 b ltac:(lia) R)|]. fold b1. split; [exact (Up 0 _ ltac:(lia) B2)|]. fold b2. refine (along_imp _ _ _ _ _ D1). intros b (j & L & R). exact (Up j b L R).
Qed.
Lemma calm_books l : Forall (fun e => calm e = true) l -> forall b, Stood_so b -> along Stood_so b l.
Proof.
  induction 1 as [|e l Q _ IH]; intros b H; (split; [exact H|]); [exact I|]. apply IH. destruct b, e; try discriminate Q; try exact H; (destruct H as [(m & L & [A1 A2 A3])|H]; [left; exists m; split; [exact L|]; split; assumption|right; exact H]).
Qed.
Lemma books : along Stood_so book0 (map sw evs).
Proof.
  rewrite evs_sw. destruct books_pre as (B & D2 & D3). apply along_app; [refine (along_imp _ _ _ _ _ B); intros b H; left; exact H|]. unfold book_of in D2, D3. set (b3 := fold_left enter _ book0) in *. split; [left; exists n; auto|].
  assert (Hn : let b4 := enter b3 (XsTake n (Refused st mth) a0 (a0 + b0) Halted true) in bk_got b4 = map whole_at (qins 0 0 (firstn n ql)) ++ [(a0, b0, false)] /\ bk_pos b4 = a0 + b0 /\ (bk_at b4 = true -> b0 = 0)).
  { destruct D2 as [E1 E2 E3]. pose proof text_past. pose proof u_some as Un. assert (0 < len u) by (destruct u; [contradiction|cbn; lia]). destruct b3 as [i p g en w bb]. cbn in E1, E2, E3, D3. subst. cbn zeta. cbn [enter TRLine.refused andb TRLine.took]. destruct (Nat.ltb_spec a0 (a0 + b0)).
    - cbn. rewrite Nat.add_comm, Nat.add_sub. repeat split; auto; try lia; try discriminate.
    - assert (b0 = 0) as -> by lia. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. cbn. auto. }
  cbv zeta in Hn. destruct Hn as (H1 & H2 & H3). exact (calm_books C Cm _ (or_intror (conj H1 (conj H2 H3)))).
Qed.
Lemma pre_true c1 c3 a x f : pre_events ql n = c1 ++ c3 -> In (a, x, f) (bk_got (book_of c1)) -> f = true.
Proof. intros E I. pose proof (proj1 books_pre) as B. rewrite E in B. apply along_at in B. destruct B as (m & _ & [_ G _]). unfold book_of in I. rewrite G in I. apply in_map_iff in I as (y & [= _ _ <-] & _). reflexivity. Qed.
Lemma asked_at i y : nth_error (qins 0 0 ql) i = Some y -> exists q u, nth_error ql i = Some (q, u) /\ qi_at y = len (qtext (firstn i ql)) /\ qi_text y = u.
Proof.
  assert (G : forall l i0 a i y, nth_error (qins i0 a l) i = Some y -> exists q u, nth_error l i = Some (q, u) /\ qi_at y = a + len (qtext (firstn i l)) /\ qi_text y = u).
  { clear. induction l as [|[q u] l IH]; intros i0 a [|i] y N; try discriminate N; [injection N as <-; exists q, u; cbn; repeat split; lia|]. cbn [qins nth_error] in N. destruct (IH _ _ _ _ N) as (q1 & u1 & N1 & A & B). exists q1, u1. split; [exact N1|]. split; [|exact B]. rewrite A. unfold qtext. cbn. rewrite length_app. lia. }
  intros Ny. exact (G _ _ _ _ _ Ny).
Qed.
Lemma first_ins m i : i < m -> nth_error (qins 0 0 (firstn m ql)) i = nth_error (qins 0 0 ql) i.
Proof. intros L. destruct (Nat.le_gt_cases (len ql) m) as [G|G]; [rewrite firstn_all2 by exact G; reflexivity|]. rewrite <- (firstn_skipn m ql) at 2. rewrite qins_app, nth_error_app1; [reflexivity|]. rewrite qins_len, length_firstn. lia. Qed.
(** Requests lie one behind the other. *)
Lemma apart i j q1 u1 : i < j -> nth_error ql i = Some (q1, u1) -> len (qtext (firstn i ql)) + len u1 <= len (qtext (firstn j ql)).
Proof.
  intros L E. assert (Q : firstn j ql = firstn (S i) ql ++ firstn (j - S i) (skipn (S i) ql)) by (rewrite firstn_skipn_comm; replace (S i + (j - S i)) with j by lia; rewrite <- (firstn_skipn (S i) (firstn j ql)) at 1; rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  rewrite Q, (first_next _ _ _ E). unfold qtext. rewrite !map_app, !concat_app, !length_app. cbn. rewrite app_nil_r. lia.
Qed.
(** The entries: whole, of a request before; or the one of the refusal. *)
Lemma got_so c1 c2 a x f : map sw evs = c1 ++ c2 -> In (a, x, f) (bk_got (book_of c1)) -> (f = true /\ exists i y, i < n /\ nth_error (qins 0 0 ql) i = Some y /\ a = qi_at y /\ x = len (qi_text y)) \/ (a = a0 /\ x = b0 /\ f = false).
Proof.
  intros E I. pose proof books as Bk. rewrite E in Bk. apply along_at in Bk. fold (book_of c1) in Bk.
  assert (Wh : forall m, m <= n -> In (a, x, f) (map whole_at (qins 0 0 (firstn m ql))) -> f = true /\ exists i y, i < n /\ nth_error (qins 0 0 ql) i = Some y /\ a = qi_at y /\ x = len (qi_text y)).
  { intros m L J. apply in_map_iff in J as (y & [= <- <- <-] & J). split; [reflexivity|]. apply In_nth_error in J as (i & J). assert (Li : i < m) by (assert (i < len (qins 0 0 (firstn m ql))) by (apply nth_error_Some; congruence); rewrite qins_len, length_firstn in *; lia). rewrite (first_ins _ _ Li) in J. exists i, y. repeat split; [lia|exact J]. }
  destruct Bk as [(m & L & [_ G _])|(G & _)]; rewrite G in I; [left; exact (Wh m L I)|]. apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [left; exact (Wh n (le_n _) I)|right; auto].
Qed.
Variables (c : ccfg) (d : scfg) (b1 : cconn * sconn).
Hypothesis R : Run (refusing (std d)) c d (map sw evs) b1.
(** IV1369 *)
Lemma sw_unbound a x : ~ Bound_in (refusing (std d)) c d (map sw evs) a x.
Proof.
  intros (c1 & c2 & E & [(At & Ps) (t' & b' & R' & Wh) _]). pose proof books as Bk. rewrite E in Bk. apply along_at in Bk. fold (book_of c1) in Bk. destruct Bk as [(m & _ & [_ _ Z])|(G & P & Z)]; [congruence|]. specialize (Z At). rewrite Z, Nat.add_0_r in P.
  assert (H : existsb halts c1 = true).
  { destruct (existsb halts c1) eqn:H; [reflexivity|exfalso]. rewrite evs_sw in E. assert (Sh : exists c3, pre_events ql n = c1 ++ c3).
    { destruct (Nat.le_gt_cases (len c1) (len (pre_events ql n))) as [L|L].
      - exists (skipn (len c1) (pre_events ql n)). apply (f_equal (firstn (len c1))) in E. rewrite !firstn_app, firstn_all, Nat.sub_diag, (proj2 (Nat.sub_0_le _ _) L), !firstn_O, !app_nil_r in E. rewrite <- E at 1. symmetry. apply firstn_skipn.
      - exfalso. apply (f_equal (firstn (len c1))) in E. rewrite !firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, (firstn_all2 (pre_events ql n)) in E by lia. destruct (len c1 - len (pre_events ql n)) as [|j] eqn:J; [lia|]. cbn [firstn] in E. rewrite <- E, existsb_app in H. cbn in H. now rewrite orb_true_r in H. }
    destruct Sh as (c3 & Sh). assert (J : In (a0, b0, false) (bk_got (book_of c1))) by (rewrite G; apply in_elt). pose proof (pre_true c1 c3 _ _ _ Sh J) as Q. discriminate Q. }
  destruct (halt_run d c _ _ _ R' H) as (Nt & _). unfold Took_whole in Wh. unfold book_of in Wh. rewrite fold_left_app in Wh. apply (whole_stays _ Nt) in Wh. fold (book_of c1) in Wh.
  destruct (got_so _ _ _ _ _ E Wh) as [(_ & i & y & Li & Ny & Ea & _)|(_ & _ & X)]; [|discriminate X]. destruct (asked_at _ _ Ny) as (q1 & u1 & N1 & Ey & _). pose proof (apart _ _ _ _ Li N1). rewrite Forall_forall in Nes. pose proof (Nes _ (nth_error_In _ _ N1)) as Un. assert (0 < len u1) by (destruct u1; [now destruct Un|cbn; lia]). lia.
Qed.

(** ** No desync by it *)
Lemma desync_less {L} (D D' : T.deed L -> Prop) l0 x0 z0 : (forall e, D' e -> D e \/ e = T.Got l0 x0 z0 false) -> x0 <= z0 -> (forall a z e, D (T.Put l0 a z e) -> z <= x0 \/ (a = x0 /\ z0 <= z) \/ (x0 < a /\ z0 <= a)) -> T.Desync D' -> T.Desync D.
Proof.
  intros Le Lz Pt. assert (P : forall l a z e, D' (T.Put l a z e) -> D (T.Put l a z e)) by (intros l a z e H; apply Le in H as [H|H]; [exact H|discriminate H]).
  assert (Gt : forall l a z, D' (T.Got l a z true) -> D (T.Got l a z true)) by (intros l a z H; apply Le in H as [H|H]; [exact H|discriminate H]).
  assert (Ot : forall e, D' e -> match e with T.Got _ _ _ _ => True | _ => D e end) by (intros e H; apply Le in H as [H| ->]; [destruct e; auto|exact I]).
  intros [X|[X|[X|X]]].
  - left. destruct X as [l a z e a' z' v A G M|l a z e a' z' v A G M1 M2|l a z e z' A G M|l a z z' v A G M|l a z z' A G M]; apply P in A.
    + destruct (Le _ G) as [G'|[= -> -> -> ->]]; [exact (T.DM_inside _ _ _ _ _ _ _ _ A G' M)|]. destruct (Pt _ _ _ A) as [Q|[Q|Q]]; lia.
    + destruct (Le _ G) as [G'|[= -> -> -> ->]]; [exact (T.DM_across _ _ _ _ _ _ _ _ A G' M1 M2)|]. destruct (Pt _ _ _ A) as [Q|[Q|Q]]; lia.
    + exact (T.DM_short _ _ _ _ _ _ A (Gt _ _ _ G) M).
    + destruct (Le _ G) as [G'|[= -> -> -> ->]]; [exact (T.DM_long _ _ _ _ _ _ A G' M)|]. destruct (Pt _ _ _ A) as [Q|[Q|Q]]; lia.
    + exact (T.DM_cut _ _ _ _ _ A (Gt _ _ _ G) M).
  - right. left. destruct X as (l & a & z & e & p & q1 & n1 & n' & A & Lp & Md & As & U & Nn). exists l, a, z, e, p, q1, n1, n'. pose proof (Ot _ Md). pose proof (Ot _ As). pose proof (Ot _ U). auto 9.
  - right. right. left. destruct X; repeat match goal with H : D' _ |- _ => apply Ot in H end; cbn beta iota in *; [eapply T.DA_other|eapply T.DA_none|eapply T.DA_passed|eapply T.DA_own|eapply T.DA_passed_none]; eauto.
  - right. right. right. destruct X as (m & x & y & A & A' & Nn). exists m, x, y. pose proof (Ot _ A). pose proof (Ot _ A'). auto.
Qed.
Variables (t : list V.tev) (b2 b3 : cconn * sconn).
Hypotheses (Et : V.pconn t = evs) (Bg : begun evs = qins 0 0 ql) (Bk0 : Read_so ql (S n) (book_of evs)) (Rt : V.PRun (std d) c d t b2) (Rt' : V.PRun (refusing (std d)) c d (map (sw2 n st b0 mth) t) b3).
Local Abbreviation D0 := (V.part_deeds (std d) c d t).
Local Abbreviation D1 := (V.part_deeds (refusing (std d)) c d (map (sw2 n st b0 mth) t)).
Lemma ev_t : V.pconn (map (sw2 n st b0 mth) t) = map sw evs. Proof. now rewrite sw_pconn, Et. Qed.
Lemma less e : D1 e -> D0 e \/ e = T.Got true a0 (a0 + b0) false.
Proof.
  intros H. unfold V.part_deeds in *. destruct H as [e [H|(a & x & H & _)]|a z f H|a z f H].
  - enough (Q : TRShape.deeds_from M.no_for M.no_none (V.pconn t) e \/ e = T.Got true a0 (a0 + b0) false) by (destruct Q as [Q| ->]; [left; apply V.PD_old; left; exact Q|right; reflexivity]).
    rewrite ev_t in H. rewrite Et. destruct H as [e By H|g q0 _ []|g _ []].
    assert (K : forall x, T.deeds1 evs x -> x = e -> TRShape.deeds_from M.no_for M.no_none evs e \/ e = T.Got true a0 (a0 + b0) false) by (intros x Hx ->; left; apply TRShape.Q_deed; assumption).
    destruct H as [i y Hy|i y Hy|c1 c2 a x f E I|g l s Hg Fr|g l s Hg|g l s Hg Fr Sh|g l s Hg|g l s a x Hg Bb|g l s Hg Bb|i a z f s Hf Lz|i a z f s p Hf Lp|i a z f s Hf Lz]; try discriminate By; rewrite ?sw_begun, ?sw_gives, ?sw_files, ?sw_wrote, ?sw_shut in *.
    + exact (K _ (T.H_ask _ _ _ Hy) eq_refl).
    + exact (K _ (T.H_asked _ _ _ Hy) eq_refl).
    + destruct (got_so _ _ _ _ _ E I) as [(-> & i & y & Li & Ny & -> & ->)|(-> & -> & ->)]; [|right; reflexivity]. refine (K _ (T.H_take evs evs [] _ _ _ (eq_sym (app_nil_r _)) _) eq_refl). rewrite (rs_got _ _ _ Bk0). apply in_map_iff. exists y. split; [reflexivity|]. apply (nth_error_In _ i). rewrite first_ins by lia. exact Ny.
    + exact (K _ (T.H_reply _ _ _ _ Hg Fr) eq_refl).
    + exact (K _ (T.H_reply_out _ _ _ _ Hg) eq_refl).
    + exact (K _ (T.H_reply_shut _ _ _ _ Hg Fr Sh) eq_refl).
    + exact (K _ (T.H_then_s _ _ _ _ Hg) eq_refl).
    + exact (K _ (T.H_read _ _ _ _ _ _ Hf Lz) eq_refl).
    + exact (K _ (T.H_used _ _ _ _ _ _ _ Hf Lp) eq_refl).
    + exact (K _ (T.H_then_c _ _ _ _ _ _ Hf Lz) eq_refl).
  - exfalso. rewrite ev_t in H. exact (sw_unbound _ _ H).
  - left. apply sw_part in H. exact (V.PD_got _ _ _ _ _ _ _ _ H).
  - left. apply sw_part in H. exact (V.PD_then _ _ _ _ _ _ _ _ H).
Qed.
Lemma puts a z e : D0 (T.Put true a z e) -> z <= a0 \/ (a = a0 /\ a0 + b0 <= z) \/ (a0 < a /\ a0 + b0 <= a).
Proof.
  intros H. inversion H as [e0 H0| |]; subst. destruct H0 as [H0|(? & ? & _ & X)]; [|discriminate X]. inversion H0 as [e0 _ H1| |]; subst. inversion H1 as [i y Hy| | | | | | | | | | |]; subst. rewrite Et, Bg in Hy. destruct (asked_at _ _ Hy) as (q1 & u1 & N1 & -> & ->). pose proof u_some as Un. assert (0 < len u) by (destruct u; [contradiction|cbn; lia]).
  destruct (Nat.lt_trichotomy i n) as [L|[->|L]]; [left; exact (apart _ _ _ _ L N1)|right; left; rewrite N in N1; injection N1 as <- <-; lia|right; right; pose proof (apart _ _ _ _ L N); lia].
Qed.
(** IV1370 *)
Theorem sw_quiet : ~ TRRelay.Desync_on (V.part_side (std d) c d t) -> ~ TRRelay.Desync_on (V.part_side (refusing (std d)) c d (map (sw2 n st b0 mth) t)).
Proof.
  intros Q X. apply Q. clear Q. pose proof (V.part_fair _ c d (solid_std d) t b2 Rt) as F0. pose proof (V.part_fair _ c d (refusing_solid _ (solid_std d)) _ b3 Rt') as F1. unfold TRRelay.Desync_on in *. rewrite (TRSpots.spots_desync _ _ _ _ (TRRelay.f_plain _ F1)), TRUnits.desync_u_is in X. rewrite (TRSpots.spots_desync _ _ _ _ (TRRelay.f_plain _ F0)), TRUnits.desync_u_is.
  destruct X as [[X|(l & p & j & X & _)]|X].
  - left. left. exact (desync_less _ _ true a0 (a0 + b0) less ltac:(lia) puts X).
  - destruct l; exact (match X with end).
  - right. destruct X as (x & p & j & U & X). exists x, p, j. split; [apply (sw_use n st b0 mth); exact U|]. destruct X as [(k & O & K)|(q1 & j1 & (k & i & y & O & K & Ny & Eq) & As & Nn)]; [left|right].
    + exists k. unfold M.Octet in *. rewrite sw_bare, sw_labels, sw_makes in *. auto.
    + exists q1, j1. split; [|split; [|exact Nn]].
      * exists k, i, y. unfold M.Octet, M.Right in *. rewrite sw_bare, sw_labels, sw_makes, sw_conn, sw_begun in *. auto.
      * destruct (less _ As) as [Q|Q]; [exact Q|discriminate Q].
Qed.
End READ.
