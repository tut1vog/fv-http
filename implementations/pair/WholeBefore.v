(** * DELTA-F25 (file WholeBefore): the domain before DELTA-O13-B and O13-C

    [WholeSafe.whole_safe] is frozen; its text did not change when the two
    bounds on the octets of a connection were taken out, but the domain that
    it speaks of did.  Here are the definitions as they were before that
    change (commit 0a860ac), under names of their own:
    - [Reach_before_O13B]: what the client asked can be passed on, and the
      octets of all requests on the server connection can be counted;
    - [Domain_before_O13B]: DELTA's domain with it;
    - [Domain_w_before_O13BC]: that, and the octets of the client can be
      counted.

    [domain_before_included]: each execution state of the old domain is in the
    new one.  [whole_safe_before_O13BC]: so the theorem as it was follows from
    the theorem as it is.  Nothing here says that the inclusion is strict.
    Nothing else uses the old definitions.

    Both definitions use the origin of today.  Since DELTA-O13-D the bound on
    the length of a response is a rule of that origin
    ([NgxOrigin.counted]); before, it stood in a step beside it
    ([SizedBefore.sized_step_before]).  DELTA-F28: here is the whole system
    over the origin of then, step by step as [ClientRun] has it:
    - [whole_step_same], [whole_hist_same]: its steps and histories are those of
      today, both ways;
    - [domain_w_same]: so is its domain, both ways;
    - [whole_safe_before_O13D]: so the theorem over the origin of then follows
      from the theorem as it is; [whole_safe_before_O13BCD] is the same with the two
      bounds on the octets, which is the domain at commit 0a860ac.
      The facts are those of the state of today with the same fields
      ([now_w]); [PairFacts.jsays] reads the fields only.
    No axiom. *)
From Stdlib Require Import List.
From FvHttp Require TRUnits.
From FvHttp Require HFConn.
From FvHttp Require Import Bytes HFClientRead HFClientConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From DMJoint Require SizedBefore.
From IVPair Require Import PairLined ClientRun.
From IVPair Require WholeSafe.
Import ListNotations.
Module X := DMNgxProxy.NgxProxy.
Module D := DMNginx.NgxSide.
Local Abbreviation zs := ReqLineStep.zs.

Definition Reach_before_O13B (hostv : bytes) (p : X.pst) : Prop := Forall (fun l => InDomain hostv (D.l_end l)) (D.s_lives (X.p_n p)) /\ NgxHF.Short (concat (map X.a_text (asked p))).
Lemma reach_before_included hostv p : Reach_before_O13B hostv p -> Reach hostv p.
Proof. exact (@proj1 _ _). Qed.

Section BEFORE.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Definition Domain_before_O13B (j : joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)) : Prop := jo_run (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Free [] j /\ Reach_before_O13B hostv (jo_px j).
Definition Domain_w_before_O13BC (w : whole cd1 cd2 hostv) : Prop := Domain_before_O13B (w_j w) /\ NgxHF.Short (c_out (w_k w) ++ c_left (w_k w)).
Theorem domain_before_included w : Domain_w_before_O13BC w -> Domain_w cd1 cd2 hostv w.
Proof. intros ((S & R) & _). exact (conj S (reach_before_included _ _ R)). Qed.

Theorem whole_safe_before_O13BC c : Contracts cd1 -> Contracts cd2 -> hostv <> [] -> Expecting cd2 -> forall h M, whist c cd1 cd2 hostv h M -> Domain_w_before_O13BC (h M) ->
  ~ TRUnits.Desync_u (Did (Upto_w c cd1 cd2 hostv h M)) (Took_all (Upto_w c cd1 cd2 hostv h M)) (Unsent_all (Upto_w c cd1 cd2 hostv h M)).
Proof. intros Ct1 Ct2 Nh Ex h M H Do. exact (WholeSafe.whole_safe c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H (domain_before_included _ Do)). Qed.
End BEFORE.

(** ** DELTA-F28: over the origin before O13-D *)
Module SB := DMJoint.SizedBefore.
Section ORIGIN.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Px := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation Old := (SB.sized_origin_before cd2).
Record whole_b := mkWholeB { b_t : list xev; b_k : cconn; b_j : joint Px Old }.
Definition wire_down_b (j : joint Px Old) : bytes := D.s_wire (X.p_n (jo_px j)).
Definition written_b (k : cconn) (j : joint Px Old) : joint Px Old := @Joint Px Old (c_out k) (jo_px j) (jo_net j) (jo_or j).
Inductive wstep_before (w : whole_b) : whole_b -> Prop :=
| BClient e : let k' := kapply e (b_k w) in Kstep c e (b_k w) -> HFConn.Begins (c_all k') (wire_down_b (b_j w)) -> HFConn.FinFrom (c_end (b_k w)) (c_end k') (D.s_shut (X.p_n (jo_px (b_j w))) = true) (c_all k') (wire_down_b (b_j w)) ->
    wstep_before w (mkWholeB (b_t w ++ [e]) k' (written_b k' (b_j w)))
| BServer j' : jo_step Px Old Nobody (b_j w) j' -> wstep_before w (mkWholeB (b_t w) (b_k w) j').
Definition wstart_before (w : whole_b) : Prop := b_t w = [] /\ b_k w = cfresh /\ jo_start Px Old [] (b_j w).
Definition whist_before : (nat -> whole_b) -> nat -> Prop := Hist wstart_before wstep_before.
Definition Domain_w_before_O13D (w : whole_b) : Prop := SB.Domain_before cd1 cd2 hostv Free [] (b_j w).

Definition now_w (w : whole_b) : whole cd1 cd2 hostv := mkWhole (b_t w) (b_k w) (SB.now (b_j w)).
Definition was_w (w : whole cd1 cd2 hostv) : whole_b := mkWholeB (w_t w) (w_k w) (SB.was (w_j w)).
Lemma now_was_w w : now_w (was_w w) = w. Proof. destruct w as [t k j]. unfold now_w, was_w. cbn. rewrite SB.now_was. reflexivity. Qed.
Lemma was_now_w w : was_w (now_w w) = w. Proof. destruct w as [t k j]. unfold now_w, was_w. cbn. rewrite SB.was_now. reflexivity. Qed.
Lemma whole_step_was v v' : wstep c cd1 cd2 hostv v v' -> wstep_before (was_w v) (was_w v').
Proof. intros [e k' K Bg Fi|j' S]; [exact (BClient (was_w v) e K Bg Fi)|exact (BServer (was_w v) _ (SB.step_was _ _ _ _ _ S))]. Qed.
Theorem whole_step_same w w' : wstep_before w w' <-> wstep c cd1 cd2 hostv (now_w w) (now_w w').
Proof.
  split; [|intros S; rewrite <- (was_now_w w), <- (was_now_w w'); exact (whole_step_was _ _ S)].
  intros [e k' K Bg Fi|j' S]; [exact (WClient c cd1 cd2 hostv (now_w w) e K Bg Fi)|exact (WServer c cd1 cd2 hostv (now_w w) _ (proj1 (SB.joint_step_same _ _ _ _ _) S))].
Qed.
Theorem whole_hist_same h M : whist_before h M <-> whist c cd1 cd2 hostv (fun k => now_w (h k)) M.
Proof.
  split; intros [(A & B & C) S]; (split; [split; [exact A|split; [exact B|]]|]).
  - exact (proj1 (SB.joint_start_same _ _ _ _) C).
  - intros k K. exact (proj1 (whole_step_same _ _) (S k K)).
  - exact (proj2 (SB.joint_start_same _ _ _ _) C).
  - intros k K. exact (proj2 (whole_step_same _ _) (S k K)).
Qed.
Theorem domain_w_same w : Domain_w_before_O13D w <-> Domain_w cd1 cd2 hostv (now_w w).
Proof. exact (SB.domain_same _ _ _ _ _ _). Qed.

Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Theorem whole_safe_before_O13D h M : whist_before h M -> Domain_w_before_O13D (h M) -> let G := Upto_w c cd1 cd2 hostv (fun k => now_w (h k)) M in ~ TRUnits.Desync_u (Did G) (Took_all G) (Unsent_all G).
Proof. intros H Do. exact (WholeSafe.whole_safe c cd1 cd2 hostv Ct1 Ct2 Nh Ex _ M (proj1 (whole_hist_same h M) H) (proj1 (domain_w_same _) Do)). Qed.
(** All three bounds, as they were at commit 0a860ac. *)
Definition Domain_w_before_O13BCD (w : whole_b) : Prop := (jo_run Px Old Free [] (b_j w) /\ Reach_before_O13B hostv (jo_px (b_j w))) /\ NgxHF.Short (c_out (b_k w) ++ c_left (b_k w)).
Theorem before_O13BCD_included w : Domain_w_before_O13BCD w -> Domain_w cd1 cd2 hostv (now_w w).
Proof. intros ((S & R) & _). apply domain_w_same. exact (conj S (reach_before_included _ _ R)). Qed.
Theorem whole_safe_before_O13BCD h M : whist_before h M -> Domain_w_before_O13BCD (h M) -> let G := Upto_w c cd1 cd2 hostv (fun k => now_w (h k)) M in ~ TRUnits.Desync_u (Did G) (Took_all G) (Unsent_all G).
Proof. intros H Do. exact (WholeSafe.whole_safe c cd1 cd2 hostv Ct1 Ct2 Nh Ex _ M (proj1 (whole_hist_same h M) H) (before_O13BCD_included _ Do)). Qed.
End ORIGIN.
