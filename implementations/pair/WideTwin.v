(** * IV1301, IV1302 (file WideTwin): an execution in which nginx as a proxy
      refuses its client, and one beside it in which it does not

    [BothRefuse.wide_split] says this of each state by itself.  An account is
    of a whole execution, so here it is said of executions.

    - [twins] (IV1301): beside each execution there is one with a proxy that
      does not refuse, and a place in it for each moment; the client's octets,
      the network and the origin are the same.  Up to the refusal the proxy is
      the same too; behind it the proxy beside stays where it was
      ([PageAfter.After]);
    - [same_*] (IV1302): what the proxy says of the lines to the origin, and
      on its books, is what the one beside it says.  A connection to the
      origin can be closed, and then a response that was still read is given
      up.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require ReqLineStep.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairStop Refused RefusedReads BothRefuse.
From IVPair Require Import PageAfter.
From IVPair Require ClientRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation to_client := (Line Down ToClient).

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (B : bytes).
Local Abbreviation Cl := ClientRun.Free.
Local Abbreviation PW := (wide_proxy cd1 (zs hostv)).
Local Abbreviation PX := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation ORG := (refusing_origin cd2).
Local Abbreviation Jw := (joint PW ORG).
Local Abbreviation Jt := (joint PX ORG).
Local Abbreviation After := (After cd1 hostv).
Local Abbreviation Prun := (X.prun cd1 (zs hostv)).
(** [j]: the state beside [w]. *)
Record Beside (j : Jt) (w : Jw) : Prop := mkBeside {
  bs_client : jo_client j = jo_client w; bs_net : jo_net j = jo_net w; bs_or : jo_or j = jo_or w;
  bs_px : (jo_px j = jo_px w /\ Prun (jo_px w)) \/ After (jo_px j) (jo_px w) }.
Definition Refused_px (w : Jw) : Prop := W.Refusal (jo_px w).
Lemma beside_step j w w' : Beside j w -> (Prun (jo_px w) -> NoNine (X.p_n (jo_px w))) -> jo_step PW ORG Cl w w' ->
  exists j', Beside j' w' /\ ((j' = j /\ jo_or w' = jo_or w) \/ jo_step PX ORG Cl j j') /\ (After (jo_px j) (jo_px w) -> jo_px j' = jo_px j).
Proof.
  intros [Bc Bn Bo Bp] Nn S. destruct j as [c1 p1 r1 o1]. destruct S as [c p r o x H|c p r o p' H H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_client jo_px jo_net jo_or] in *; subst c1 r1 o1.
  - exists (@Joint PX ORG (c ++ x) p1 r o). split; [split; auto|]. split; [right; exact (JoClient PX ORG Cl c p1 r o x Logic.I)|reflexivity].
  - destruct Bp as [(-> & R)|A].
    + destruct (refuse_or cd1 hostv p p' R (Nn R) H) as [S|A].
      * exists (@Joint PX ORG c p' r o). split; [split; auto; left; split; [reflexivity|exact (X.PRS _ _ _ _ R S)]|]. split; [right; exact (JoProxy PX ORG Cl c p r o p' S H1 H2)|].
        intros A. exfalso. destruct A as [_ _ _ _ _ Sr _ _ _]. apply (f_equal (@length _)) in Sr. rewrite length_app in Sr. cbn in Sr. lia.
      * exists (@Joint PX ORG c p r o). split; [split; auto|]. split; [left; auto|reflexivity].
    + exists (@Joint PX ORG c p1 r o). split; [split; auto; right; exact (after_stays cd1 hostv _ _ _ A H)|]. split; [left; auto|reflexivity].
  - assert (Tg : X.up_gives p = X.up_gives p1) by (destruct Bp as [(-> & _)|A]; [reflexivity|exact (twin_gives _ _ (af_twin _ _ _ _ A))]).
    exists (@Joint PX ORG c p1 (r ++ x) o). split; [split; auto|]. split; [right; refine (JoNet PX ORG Cl c p1 r o x _); cbn in H |- *; rewrite <- Tg; exact H|reflexivity].
  - exists (@Joint PX ORG c p1 r o'). split; [split; auto|]. split; [right; exact (JoOrigin PX ORG Cl c p1 r o o' H H1)|reflexivity].
Qed.
Lemma after_stays_joint p (w w' : Jw) : After p (jo_px w) -> jo_step PW ORG Cl w w' -> After p (jo_px w').
Proof. intros A S. destruct S; cbn [jo_px] in *; try exact A. exact (after_stays cd1 hostv _ _ _ A H). Qed.
Lemma after_open p : ~ After p p.
Proof. intros A. pose proof (af_src _ _ _ _ A) as Q. apply (f_equal (@length _)) in Q. rewrite length_app in Q. cbn in Q. lia. Qed.

Section HISTORY.
Variables (h : nat -> Jw) (M : nat).
Hypotheses (H : jo_hist PW ORG Cl B h M) (Nn : forall k, k <= M -> Prun (jo_px (h k)) -> NoNine (X.p_n (jo_px (h k)))).
Record Twins (K : nat) (h1 : nat -> Jt) (M1 : nat) (at_ : nat -> nat) : Prop := mkTwins {
  tw_hist : jo_hist PX ORG Cl B h1 M1; tw_last : at_ K = M1;
  tw_up : forall k k', k <= k' -> k' <= K -> at_ k <= at_ k';
  tw_beside : forall k, k <= K -> Beside (h1 (at_ k)) (h k);
  tw_still : forall k k', k <= k' -> k' <= K -> After (jo_px (h1 (at_ k))) (jo_px (h k)) -> jo_px (h1 (at_ k')) = jo_px (h1 (at_ k)) /\ After (jo_px (h1 (at_ k'))) (jo_px (h k')) }.
(** IV1301 *)
Theorem twins : exists h1 M1 at_, Twins M h1 M1 at_.
Proof.
  enough (G : forall K, K <= M -> exists h1 M1 at_, Twins K h1 M1 at_) by exact (G M (le_n M)). induction K as [|K IH]; intros L.
  - pose proof (hi_start _ _ _ _ H) as (p & o & Ip & Io & Co & E). exists (fun _ => @Joint PX ORG B p [] o), 0, (fun _ => 0). split; auto.
    + split; [exists p, o; auto|intros k Q; lia].
    + intros k Q. assert (k = 0) as -> by lia. rewrite E. split; try reflexivity. left. split; [reflexivity|]. cbn in Ip |- *. rewrite Ip. constructor.
    + intros k k' Q Q' A. assert (k' = 0) as -> by lia. assert (k = 0) as -> by lia. auto.
  - destruct (IH ltac:(lia)) as (h1 & M1 & at_ & [T1 T2 T3 T4 T5]). pose proof (T4 K (le_n K)) as Be. rewrite T2 in Be. destruct (beside_step _ _ _ Be (Nn K ltac:(lia)) (hi_step _ _ _ _ H K ltac:(lia))) as (j' & Be' & [(-> & Eo)|St] & Fr).
    + exists h1, M1, (fun k => if k <=? K then at_ k else M1). split; auto.
      * destruct (Nat.leb_spec (S K) K); [lia|reflexivity].
      * intros k k' Q Q'. destruct (Nat.leb_spec k K), (Nat.leb_spec k' K); try lia; [apply T3; lia|rewrite <- T2; apply T3; lia].
      * intros k Q. destruct (Nat.leb_spec k K); [apply T4; lia|]. assert (k = S K) as -> by lia. exact Be'.
      * intros k k' Q Q' A. destruct (Nat.leb_spec k K), (Nat.leb_spec k' K); try lia; [apply T5; [lia|lia|exact A]| |].
        -- destruct (T5 k K ltac:(lia) ltac:(lia) A) as (E1 & A1). rewrite T2 in E1, A1. split; [exact E1|]. assert (k' = S K) as -> by lia. exact (after_stays_joint _ _ _ A1 (hi_step _ _ _ _ H K ltac:(lia))).
        -- assert (k = S K) as -> by lia. assert (k' = S K) as -> by lia. auto.
    + set (h2 := fun n => if n <=? M1 then h1 n else j'). assert (H2 : forall n, n <= M1 -> h2 n = h1 n) by (intros n Q; unfold h2; destruct (Nat.leb_spec n M1); [reflexivity|lia]). assert (H3 : h2 (S M1) = j') by (unfold h2; destruct (Nat.leb_spec (S M1) M1); [lia|reflexivity]).
      assert (A1 : forall k, k <= K -> at_ k <= M1) by (intros k Q; rewrite <- T2; apply T3; lia).
      exists h2, (S M1), (fun k => if k <=? K then at_ k else S M1). split.
      * split; [rewrite H2 by lia; exact (hi_start _ _ _ _ T1)|]. intros n Q. destruct (Nat.eq_dec n M1) as [->|N]; [rewrite H2, H3 by lia; exact St|rewrite !H2 by lia; apply (hi_step _ _ _ _ T1); lia].
      * destruct (Nat.leb_spec (Datatypes.S K) K); [lia|reflexivity].
      * intros k k' Q Q'. destruct (Nat.leb_spec k K), (Nat.leb_spec k' K); try lia; [apply T3; lia|specialize (A1 k ltac:(lia)); lia].
      * intros k Q. destruct (Nat.leb_spec k K); [rewrite H2 by (apply A1; lia); apply T4; lia|]. assert (k = Datatypes.S K) as -> by lia. rewrite H3. exact Be'.
      * intros k k' Q Q' A. destruct (Nat.leb_spec k K), (Nat.leb_spec k' K); try lia.
        -- rewrite !H2 in * by (apply A1; lia). apply T5; [lia|lia|exact A].
        -- rewrite (H2 (at_ k)) in * by (apply A1; lia). rewrite H3. destruct (T5 k K ltac:(lia) ltac:(lia) A) as (E1 & A2). rewrite T2 in E1, A2. rewrite (Fr A2). split; [exact E1|]. assert (k' = Datatypes.S K) as -> by lia. exact (after_stays_joint _ _ _ A2 (hi_step _ _ _ _ H K ltac:(lia))).
        -- assert (k = Datatypes.S K) as -> by lia. assert (k' = Datatypes.S K) as -> by lia. auto.
Qed.
End HISTORY.

(** ** What is the same *)
Section SAME.
Variables (p p' : X.pst) (r : bytes) (o : D.st).
Hypothesis A : After p p'.
Lemma conn_same {T : Type} k (d : T) (f : X.uconn -> T) : (forall u u', X.u_att u' = X.u_att u -> X.u_wire u' = X.u_wire u -> X.u_got u' = X.u_got u -> X.u_used u' = X.u_used u -> X.u_rd u' = X.u_rd u -> f u' = f u) -> on_conn p' k d f = on_conn p k d f.
Proof.
  intros E. destruct (tw_conns _ _ (af_twin _ _ _ _ A)) as (L & N). unfold on_conn. destruct (nth_error (X.p_cs p) k) as [u|] eqn:Eu.
  - destruct (N _ _ Eu) as (u' & -> & E1 & E2 & E3 & E4 & E5 & _). apply E; assumption.
  - replace (nth_error (X.p_cs p') k) with (@None X.uconn); [reflexivity|]. symmetry. apply nth_error_None. rewrite L. apply nth_error_None. exact Eu.
Qed.
Lemma same_put l i : l <> to_client -> put p' o l i = put p o l i.
Proof. intros N. destruct l as [[|[|k]] []]; cbn [put]; try reflexivity; [destruct (N eq_refl)|..]; apply conn_same; intros u u' E1 _ _ _ _; unfold att_at; rewrite E1; reflexivity. Qed.
Lemma same_gen c l : l <> to_client -> gen c p' o l = gen c p o l.
Proof. intros N. destruct l as [[|[|k]] []]; cbn [gen]; try reflexivity; [destruct (N eq_refl)|..]; apply conn_same; intros u u' E1 _ _ _ _; rewrite E1; reflexivity. Qed.
Lemma same_wrote c l : l <> to_client -> wrote c p' o l = wrote c p o l.
Proof. intros N. destruct l as [[|[|k]] []]; cbn [wrote]; try reflexivity; [destruct (N eq_refl)|..]; apply conn_same; intros u u' _ E1 _ _ _; rewrite E1; reflexivity. Qed.
Lemma same_arrived l : arrived p' o l = arrived p o l.
Proof. destruct l as [[|[|k]] []]; cbn [arrived]; try reflexivity; [rewrite (tw_got _ _ (af_twin _ _ _ _ A)); reflexivity|..]; apply conn_same; intros u u' _ _ E1 _ _; rewrite E1; reflexivity. Qed.
Lemma half_none n : (exists o0, D.s_cur n = Some o0 /\ scan (D.o_c o0) = None) -> half n = None.
Proof. intros (o0 & E & Sc). unfold half. rewrite E. destruct (D.o_left o0); [|reflexivity]. unfold taken. rewrite Sc. destruct (scan (D.o_beg o0)); reflexivity. Qed.
Lemma same_got l i a z g fin : got cd1 cd2 p' o l i = Some (a, z, g, fin) -> exists g0, got cd1 cd2 p o l i = Some (a, z, g0, fin) /\ (g = Complete -> g0 = Complete).
Proof.
  assert (Rd : forall k, on_conn p' k None (fun u => rd_at u i) = Some (a, z, g, fin) -> exists g0, on_conn p k None (fun u => rd_at u i) = Some (a, z, g0, fin) /\ (g = Complete -> g0 = Complete)).
  { intros k G. destruct (tw_conns _ _ (af_twin _ _ _ _ A)) as (L & N). unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:Eu.
    - destruct (N _ _ Eu) as (u' & E' & E1 & E2 & E3 & E4 & E5 & E6). rewrite E' in G. unfold rd_at in *. rewrite E5, E4 in G. destruct (nth_error (X.u_rd u) i) as [r0|]; [|discriminate G]. injection G as <- <- <- <-. cbn [option_map]. eexists. split; [reflexivity|]. destruct (X.r_end r0); [auto|destruct (X.u_open u'); discriminate].
    - assert (Q : nth_error (X.p_cs p') k = None) by (apply nth_error_None; rewrite L; apply nth_error_None; exact Eu). rewrite Q in G. discriminate G. }
  destruct l as [[|[|k]] []]; cbn [got]; intros G; try discriminate G; try exact (Rd _ G); [|eauto].
  unfold req_at in *. rewrite (tw_lives _ _ (af_twin _ _ _ _ A)), (half_none _ (af_half _ _ _ _ A)) in G. destruct (nth_error (D.s_lives (X.p_n p)) i); [eauto|]. destruct (i =? _); discriminate G.
Qed.
Lemma same_took x i : took_for p' x i = took_for p x i.
Proof. destruct x as [|k]; cbn [took_for]; [reflexivity|]. apply conn_same. intros u u' _ _ _ _ E. rewrite E. reflexivity. Qed.
Lemma same_sent k j : sent_for p' k j = sent_for p k j.
Proof. unfold sent_for. apply conn_same. intros u u' E _ _ _ _. rewrite E. reflexivity. Qed.
Lemma same_source i x : In (i, Some x) (X.p_src p') <-> In (i, Some x) (X.p_src p).
Proof. rewrite (af_src _ _ _ _ A). split; intros I; [apply in_app_or in I as [I|[I|[]]]; [exact I|discriminate I]|apply in_or_app; auto]. Qed.
Lemma same_given u i : u <> Down -> gave_for p' o u i = gave_for p o u i.
Proof. intros N. destruct u as [|[|u]]; [destruct (N eq_refl)|reflexivity|reflexivity]. Qed.
Lemma more_shut l : l <> to_client -> shuts p o l = true -> shuts p' o l = true.
Proof.
  intros N. assert (C : forall k, on_conn p k false (fun u => negb (X.u_open u)) = true -> on_conn p' k false (fun u => negb (X.u_open u)) = true).
  { intros k. destruct (tw_conns _ _ (af_twin _ _ _ _ A)) as (_ & Nx). unfold on_conn. destruct (nth_error (X.p_cs p) k) as [u|] eqn:Eu; [|discriminate]. destruct (Nx _ _ Eu) as (u' & -> & _ & _ & _ & _ & _ & E6). intros Q. apply negb_true_iff in Q. rewrite (E6 Q). reflexivity. }
  destruct l as [[|[|k]] []]; cbn [shuts]; auto.
Qed.
(** The client is given what it was given at [p], and the page. *)
Lemma page_added i e : nth_error (D.s_resp (X.p_n p')) i = Some e -> nth_error (D.s_resp (X.p_n p)) i = Some e \/ i = len (D.s_resp (X.p_n p)) /\ Page cd1 (X.p_n p) e.
Proof.
  destruct (af_page _ _ _ _ A) as (e0 & -> & Pg). intros E. destruct (Nat.lt_ge_cases i (len (D.s_resp (X.p_n p)))) as [L|L]; [left; rewrite nth_error_app1 in E by exact L; exact E|right].
  rewrite nth_error_app2 in E by exact L. destruct (i - _) as [|n] eqn:Di; [|destruct n; discriminate E]. injection E as <-. split; [lia|exact Pg].
Qed.
End SAME.
End PAIR.
