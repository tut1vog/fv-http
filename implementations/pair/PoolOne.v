(** * DELTA-V (file PoolOne): an execution with one client is one with many

    [ClientRun.whist] has one client before the two nginx, and the theorems of
    the whole chain ([WholeSafe], [WholeLinks]) are of these.  Here each of them
    is laid over an execution of [PoolWorld.phist_w] in which client 0 does
    what the client did there, and no other client does anything.

    - [Same]: the same moment in both.  The client, what it did, the whole
      state of the proxy and the state of the origin are the same; nothing has
      happened with any other client or on any other connection, and what was
      asked on a connection was asked for client 0.  One thing is
      not the same: in [ClientRun] the origin is there before the proxy has a
      connection to it, and may do steps that need no octet.  Here an origin
      begins with its connection, and does these steps then ([Early]);
    - [one_client]: for each execution with one client there is one here, and
      each moment of it is a moment of that, in the same order.  At the last
      moment both are the same.

    Nothing is asked of the execution: not that requests can be passed on, nor
    that any response is right.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr ReqAgree RespAgree.
From IVPair Require Import ClientRun PoolView PoolWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.

Section ONE.
Variables (c : ccfg) (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypothesis Cc : cc 0 = c.
Local Abbreviation Px := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation Or := (sized_origin cd2).
Local Abbreviation Step := (pstep_w cc cd1 cd2 hostv).

(** What the origin did before there was a connection. *)
Definition Early (o : D.st) : Prop := star (fun a b => sized_step cd2 a b /\ D.covers_down b []) D.s0 o.
Record Same (x : whole cd1 cd2 hostv) (w : world) : Prop := mkSame {
  sm_ev : w_ev w 0 = w_t x;
  sm_cl : w_cl w 0 = w_k x;
  sm_px : as_one (w_px w) 0 = jo_px (w_j x);
  sm_rest : forall k, k <> 0 -> w_ev w k = [] /\ w_cl w k = cfresh /\ m_cl (w_px w) k = Cl D.s0 None [];
  sm_others : forall j, j <> 0 -> w_or w j = D.s0;
  sm_who : forall j, exists l, m_who (w_px w) j = repeat 0 l;
  sm_or : match m_cs (w_px w) with [] => w_or w 0 = D.s0 /\ Early (jo_or (w_j x)) | _ :: _ => w_or w 0 = jo_or (w_j x) end }.

Lemma new_conn p p' u cs : X.pstep cd1 (zs hostv) p p' -> X.p_cs p = [] -> X.p_cs p' = u :: cs -> X.u_got u = [] /\ X.u_wire u = [].
Proof.
  intros S E E'. destruct S; cbn [X.p_cs] in *; subst; try discriminate E'; try (match goal with H : nth_error [] ?k = Some _ |- _ => destruct k; discriminate H end). injection E' as <- _. auto.
Qed.
(** The origin comes to where it was. *)
Lemma catch_up (w : world) u cs o : m_cs (w_px w) = u :: cs -> star (fun a b => sized_step cd2 a b /\ D.covers_down b []) (w_or w 0) o ->
  exists w', star Step w w' /\ w_ev w' = w_ev w /\ w_cl w' = w_cl w /\ w_px w' = w_px w /\ w_or w' 0 = o /\ forall j, j <> 0 -> w_or w' j = w_or w j.
Proof.
  intros E Q. induction Q as [|b o (Sb & Cb) _ (w1 & S1 & A & B & C & D1 & F)]; [exists w; split; [apply star_refl|auto]|].
  exists (World (w_ev w1) (w_cl w1) (w_px w1) (put 0 o (w_or w1))). split; [|cbn [w_ev w_cl w_px w_or]; repeat (split; [assumption|]); split; [apply put_at|intros j N; rewrite put_off by exact N; exact (F j N)]].
  eapply star_app; [exact S1|]. apply star_one. apply (PwOrigin cc cd1 cd2 hostv w1 0 u o); [rewrite C, E; reflexivity|rewrite D1; exact Sb|]. exists []. split; [eexists; reflexivity|exact Cb].
Qed.
Lemma same_after x w p' : Same x w -> as_one (after (w_px w) 0 p') 0 = p' /\ forall k, k <> 0 -> m_cl (after (w_px w) 0 p') k = Cl D.s0 None [].
Proof.
  intros Sm. assert (E : as_one (after (w_px w) 0 p') 0 = p') by (now destruct p'). split; [exact E|]. intros k N. cbn. destruct (Nat.eqb_spec k 0); [contradiction|]. exact (proj2 (proj2 (sm_rest _ _ Sm k N))).
Qed.
Lemma who_after x w p' : Same x w -> forall j, exists l, m_who (after (w_px w) 0 p') j = repeat 0 l.
Proof. intros Sm j. destruct (sm_who _ _ Sm j) as (l & E). cbn [after m_who]. rewrite E, <- repeat_app. eauto. Qed.
Lemma one_step x x' w : Joined cd1 cd2 hostv x -> jo_run Px Or Free [] (w_j x) -> wstep c cd1 cd2 hostv x x' -> Same x w -> exists w', star Step w w' /\ Same x' w'.
Proof.
  intros [Jo _] Run S Sm. pose proof Sm as [A B C D0 F Wh G].
  destruct (joint_order _ _ _ _ _ (RoleRun.fit_nginx_proxy cd1 (zs hostv)) (RoleRun.fit_nginx_origin cd2) Run) as (O1 & O2 & O3 & O4).
  destruct S as [e k' K Bg Fi|j' S]; cbn [w_t w_k w_j written] in *.
  - (* the client *) eexists. split; [apply star_one; apply (PwClient cc cd1 cd2 hostv w 0 e)|].
    + rewrite Cc, B. exact K.
    + rewrite B. change (q_n (m_cl (w_px w) 0)) with (X.p_n (as_one (w_px w) 0)). rewrite C. exact Bg.
    + rewrite B. change (q_n (m_cl (w_px w) 0)) with (X.p_n (as_one (w_px w) 0)). rewrite C. exact Fi.
    + split; cbn [w_ev w_cl w_px w_or w_t w_k w_j written jo_px jo_or]; auto.
      * rewrite put_at, A. reflexivity.
      * rewrite put_at, B. reflexivity.
      * intros k N. rewrite !put_off by exact N. exact (D0 k N).
  - destruct S as [b p r o y N|b p r o p' S Cd Cu|b p r o y Le|b p r o o' S Cd]; cbn [jo_client jo_px jo_net jo_or] in *.
    + destruct N.
    + (* the proxy *) assert (Al : Alone (w_px w) 0 p') by (intros k q N T; rewrite (proj2 (proj2 (D0 k N))) in T; discriminate T).
      destruct (same_after _ _ p' Sm) as (E1 & E3). pose proof (who_after _ _ p' Sm) as E4.
      assert (Cv : D.covers_down (X.p_n p') (c_out (w_cl w 0))) by (rewrite B, <- Jo; exact Cd). assert (Sp : X.pstep cd1 (zs hostv) (as_one (w_px w) 0) p') by (rewrite C; exact S).
      cbn [X.nginx_proxy px_up covers gives sized_origin or_down O.nginx_origin D.down_port] in Cu. unfold X.up_covers in Cu.
      set (w1 := World (w_ev w) (w_cl w) (after (w_px w) 0 p') (w_or w)).
      assert (Go : (forall q u, nth_error (X.p_cs p') q = Some u -> exists z, octz (D.s_wire (w_or w q)) = X.u_got u ++ z) -> star Step w w1) by (intros H; apply star_one; exact (PwPool cc cd1 cd2 hostv w 0 p' Sp Al Cv H)).
      assert (Pc : m_cs (w_px w) = X.p_cs p) by exact (f_equal X.p_cs C).
      destruct (m_cs (w_px w)) as [|u0 cs0] eqn:Em.
      * destruct G as (G1 & G2). symmetry in Pc. destruct (X.p_cs p') as [|u cs] eqn:Ep.
        { exists w1. split; [apply Go; intros [|q] u Q; discriminate Q|]. split; cbn [w1 w_ev w_cl w_px w_or w_t w_k w_j jo_px jo_or]; auto.
          - intros k N. destruct (D0 k N) as (X1 & X2 & _). auto.
          - change (m_cs (after (w_px w) 0 p')) with (X.p_cs p'). rewrite Ep. auto. }
        destruct (new_conn _ _ _ _ S Pc Ep) as (Ug & _). destruct Cu as (_ & Cu). rewrite Forall_forall in Cu.
        destruct (catch_up w1 u cs o) as (w2 & S2 & X1 & X2 & X3 & X4 & X5); [exact Ep|cbn [w1 w_or]; rewrite G1; exact G2|]. exists w2. split.
        { eapply star_app; [|exact S2]. apply Go. intros [|q] v Q; [injection Q as <-; rewrite Ug; eexists; reflexivity|]. rewrite (Cu _ (nth_error_In cs q Q)). eexists; reflexivity. }
        split; cbn [w_t w_k w_j jo_px jo_or]; rewrite ?X1, ?X2, ?X3, ?X4; cbn [w1 w_ev w_cl w_px w_or]; auto.
        { intros k N. destruct (D0 k N) as (Y1 & Y2 & _). auto. }
        { intros j N. rewrite (X5 j N). exact (F j N). }
        { change (m_cs (after (w_px w) 0 p')) with (X.p_cs p'). rewrite Ep. reflexivity. }
      * assert (Ne : exists u cs, X.p_cs p' = u :: cs).
        { destruct (XF.pstep_onward _ _ _ _ S) as (_ & Co & _). destruct (Co 0 u0) as (u & Q & _); [rewrite <- Pc; reflexivity|]. destruct (X.p_cs p') as [|v cs]; [discriminate Q|eauto]. }
        destruct Ne as (u & cs & Ep). rewrite Ep in Cu. destruct Cu as (Cu1 & Cu). rewrite Forall_forall in Cu. exists w1. split.
        { apply Go. rewrite Ep. intros [|q] v Q; [injection Q as <-; rewrite G; exact Cu1|]. rewrite (Cu _ (nth_error_In cs q Q)). eexists; reflexivity. }
        split; cbn [w1 w_ev w_cl w_px w_or w_t w_k w_j jo_px jo_or]; auto.
        { intros k N. destruct (D0 k N) as (Y1 & Y2 & _). auto. }
        { change (m_cs (after (w_px w) 0 p')) with (X.p_cs p'). rewrite Ep. exact G. }
    + (* octets on the way: no state is changed by it *) exists w. split; [apply star_refl|]. split; assumption.
    + (* the origin *) cbn [X.nginx_proxy px_up gives sized_origin or_down O.nginx_origin D.down_port covers] in O3, Cd. unfold X.up_gives in O3. assert (Pc : m_cs (w_px w) = X.p_cs p) by exact (f_equal X.p_cs C). rewrite <- Pc in O3.
      destruct (m_cs (w_px w)) as [|u0 cs0] eqn:Em.
      * exists w. split; [apply star_refl|]. split; auto. rewrite Em. destruct G as (G1 & G2). split; [exact G1|]. refine (rtn1_trans _ _ _ _ _ _ G2). split; [exact S|]. destruct O3 as (z & Z). symmetry in Z. apply app_eq_nil in Z as (-> & _). exact Cd.
      * eexists. split; [apply star_one; apply (PwOrigin cc cd1 cd2 hostv w 0 u0 o'); [rewrite Em; reflexivity|rewrite G; exact S|exists r; split; [exact O3|exact Cd]]|].
        split; cbn [w_ev w_cl w_px w_or w_t w_k w_j jo_px jo_or]; auto; [intros j N; rewrite put_off by exact N; exact (F j N)|rewrite Em; apply put_at].
Qed.
Definition world0 : world := World (fun _ => []) (fun _ => cfresh) m0 (fun _ => D.s0).
Theorem one_client h M : whist c cd1 cd2 hostv h M -> exists g N f, phist_w cc cd1 cd2 hostv g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> Same (h n) (g (f n)).
Proof.
  intros H. pose proof (hist_run _ _ _ _ _ _ (wrun_joint c cd1 cd2 hostv h M H)) as Rn.
  destruct (follow Step Same h M world0) as (g & N & f & G0 & G & Rest).
  - destruct (hi_start _ _ _ _ H) as (A & B & (p & o & Ip & Io & _ & E)). split; cbn [world0 w_ev w_cl w_px w_or]; auto; try (intros j; exists 0; reflexivity).
    + rewrite E. cbn. now rewrite Ip.
    + rewrite E. cbn. rewrite Io. split; [reflexivity|apply star_refl].
  - intros n w L Sm. exact (one_step _ _ _ (whole_joined c cd1 cd2 hostv h M n H ltac:(lia)) (Rn n ltac:(lia)) (hi_step _ _ _ _ H n L) Sm).
  - exists g, N, f. split; [split; [rewrite G0; split; reflexivity|exact G]|exact Rest].
Qed.
End ONE.
