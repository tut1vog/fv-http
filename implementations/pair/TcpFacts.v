(** * DELTA-D2-C2-A (file TcpFacts): one end, the line, the other end

    (D2-31, D2-32, D2-34, D2-35) in the executions of [TcpWorld].

    - [lines] (D2-31): what was read had arrived, and what arrived was
      written; [waits_there]: octets that arrived stay there to be read,
      whatever becomes of the other end or of the path;
    - [end_is_local] (D2-34): a step that ends something at one end changes
      nothing of the program at the other, nor of what that one has or knows;
    - [comes_later], [found_later] (D2-32): what one end knows of the end of a
      connection arrived at an earlier moment, and was done by the other end,
      or by the path, at a moment before that.  For a client and nginx these
      are three moments: closed, arrived, found;
    - [other_then_pool], [pool_then_other]: whatever one program does, a close too, each step
      that was open to a program at another end is open to it after that, with
      the same note.  So nothing that happens at one end is felt at another
      before something arrives;
    - [half_gets] (D2-34): a client that has shut down its sending still gets
      what arrives; [up_not_half]: nginx never has half of a connection to an
      origin;
    - [line_silent] (D2-35): that octets or an end arrive, that a path fails or
      that a timer could fire changes no program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From DMJoint Require ReqMade.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** The first moment. *)
Lemma turn (P : nat -> Prop) n : (forall m, P m \/ ~ P m) -> ~ P 0 -> P n -> exists m, m < n /\ ~ P m /\ P (S m).
Proof.
  intros De N. induction n as [|n IH]; intros Q; [contradiction|]. destruct (De n) as [Y|Y]; [destruct (IH Y) as (m & L & A & B); exists m; auto|exists n; auto].
Qed.
Lemma told_dec (x : option stop) : x <> None \/ ~ x <> None. Proof. destruct x; [left; discriminate|right; auto]. Qed.
Lemma true_dec (b : bool) : b = true \/ ~ b = true. Proof. destruct b; [auto|right; discriminate]. Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).

(** ** Written, arrived, read (D2-31) *)
Theorem lines h M n i s : Lhist h M -> n <= M -> took (l_w (h n)) i s <= arrived (h n) i (other s) /\ arrived (h n) i (other s) <= wrote (l_w (h n)) i (other s).
Proof. intros H L. pose proof (fit_all _ _ _ _ _ _ n H L) as F. split; [apply (fi_read _ F)|apply (fi_in _ F)]. Qed.
(** Nothing takes back what has arrived: only the reader does, by reading. *)
Theorem waits_there h M n m i s : Lhist h M -> n <= m -> m <= M -> took (l_w (h m)) i s = took (l_w (h n)) i s -> arrived (h n) i (other s) - took (l_w (h n)) i s <= arrived (h m) i (other s) - took (l_w (h m)) i s.
Proof. intros H L Lm E. pose proof (lt_in _ _ (later_all _ _ _ _ _ _ _ _ H L Lm) i (other s)). lia. Qed.

(** ** An end is a thing of one side (D2-34) *)
Theorem end_is_local l l' i s : Lstep l l' -> (quit (l_w l) i s = false /\ quit (l_w l') i s = true) \/ (away (l_w l) i s = false /\ away (l_w l') i s = true) ->
  same_end (l_w l) (l_w l') i (other s) /\ l_dir l' = l_dir l /\ l_saw l' = l_saw l /\ l_cut l' = l_cut l /\
  wrote (l_w l') i (other s) = wrote (l_w l) i (other s) /\ took (l_w l') i (other s) = took (l_w l) i (other s) /\ quit (l_w l') i (other s) = quit (l_w l) i (other s) /\ away (l_w l') i (other s) = away (l_w l) i (other s).
Proof.
  intros S C. destruct S as [j t d _|j _|j d _ _ _ _|j _ _ _|w' N S _ _]; cbn [l_w] in *; try (destruct C as [(A & B)|(A & B)]; congruence).
  assert (Q : same_end (l_w l) w' i (other s)).
  { destruct (one_end_moves _ _ _ _ _ _ i S) as [Q|Q]; destruct s; try exact Q; exfalso; destruct (same_all _ _ _ _ Q) as (_ & _ & Q1 & Q2); destruct C as [(A & B)|(A & B)]; congruence. }
  split; [exact Q|]. cbn [l_dir l_saw l_cut]. do 3 (split; [reflexivity|]). exact (same_all _ _ _ _ Q).
Qed.
(** nginx has no half of a connection to an origin: where it ends its sending
    it is away. *)
Lemma up_not_half w c : quit w (Up c) Front = away w (Up c) Front. Proof. reflexivity. Qed.
(** What is between the programs changes none of them. *)
Theorem line_silent l l' : Lstep l l' -> l_w l' = l_w l \/ (l_dir l' = l_dir l /\ l_cut l' = l_cut l /\ l_saw l' = l_saw l /\ Step (l_w l) (l_w l')).
Proof. intros S. destruct S as [j t d _|j _|j d _ _ _ _|j _ _ _|w' N S _ _]; cbn; auto 6. Qed.

(** ** Closed, arrived, found (D2-32) *)
Lemma start_quit w i s : pstart_o w -> quit w i s = false.
Proof. intros [A B C]. destruct i as [k|c], s; cbn [quit]; unfold con_o, side_o; rewrite ?A, ?B, ?C; try reflexivity. cbn. destruct c; reflexivity. Qed.
Theorem comes_later h M n i s : Lhist h M -> n <= M -> told (h n) i s <> None -> exists a b, a < b /\ b < n /\ told (h b) i s = None /\ told (h (S b)) i s <> None /\
  ((quit (l_w (h a)) i s = false /\ quit (l_w (h (S a))) i s = true) \/ (l_cut (h a) i = false /\ l_cut (h (S a)) i = true)).
Proof.
  intros H L T. pose proof (Hist.hi_start _ _ _ _ H) as [W0 D0 C0 _ _ _].
  destruct (turn (fun m => told (h m) i s <> None) n (fun m => told_dec _)) as (b & Lb & Nb & Yb); [unfold told; rewrite D0; cbn; auto|exact T|].
  assert (Nb' : told (h b) i s = None) by (destruct (told (h b) i s); [destruct Nb; discriminate|reflexivity]).
  assert (Or : quit (l_w (h b)) i s = true \/ l_cut (h b) i = true).
  { pose proof (fit_all _ _ _ _ _ _ b H ltac:(lia)) as F. revert Yb. destruct (Hist.hi_step _ _ _ _ H b ltac:(lia)) as [j t d Tr|j _|j d _ _ _ _|j _ _ _|w' N _ _ _]; unfold told at 1; cbn [l_dir]; try (intros Q; contradiction (Q Nb')).
    destruct (set_dec j t i s) as [[= -> ->]|No]; [|rewrite set_off by exact No; intros Q; contradiction (Q Nb')]. rewrite set_at. destruct Tr as [n0 _ _ _|Q _ _|_ _ _|R _|C _]; cbn [d_told]; intros Y; auto; try (contradiction (Y eq_refl)); try (contradiction (Y Nb')).
    left. apply away_quit. exact (fi_abort _ F _ _ R). }
  destruct Or as [Q|Q].
  - destruct (turn (fun m => quit (l_w (h m)) i s = true) b (fun m => true_dec _)) as (a & La & Na & Ya); [rewrite (start_quit _ _ _ W0); discriminate|exact Q|]. exists a, b. repeat (split; [assumption|]). left. split; [destruct (quit (l_w (h a)) i s); [destruct Na; reflexivity|reflexivity]|exact Ya].
  - destruct (turn (fun m => l_cut (h m) i = true) b (fun m => true_dec _)) as (a & La & Na & Ya); [rewrite C0; discriminate|exact Q|]. exists a, b. repeat (split; [assumption|]). right. split; [destruct (l_cut (h a) i); [destruct Na; reflexivity|reflexivity]|exact Ya].
Qed.
Theorem found_later h M n k : Lhist h M -> n <= M -> l_saw (h n) k = true -> exists a b c, a < b /\ b < c /\ c < n /\
  ((quit (l_w (h a)) (Dn k) Front = false /\ quit (l_w (h (S a))) (Dn k) Front = true) \/ (l_cut (h a) (Dn k) = false /\ l_cut (h (S a)) (Dn k) = true)) /\
  told (h b) (Dn k) Front = None /\ told (h (S b)) (Dn k) Front <> None /\ l_saw (h c) k = false /\ l_saw (h (S c)) k = true.
Proof.
  intros H L Sa. destruct (turn (fun m => l_saw (h m) k = true) n (fun m => true_dec _)) as (c & Lc & Nc & Yc); [rewrite (ls_saw _ (Hist.hi_start _ _ _ _ H)); discriminate|exact Sa|].
  assert (Nc' : l_saw (h c) k = false) by (destruct (l_saw (h c) k); [destruct Nc; reflexivity|reflexivity]).
  assert (T : told (h c) (Dn k) Front <> None).
  { revert Yc. destruct (Hist.hi_step _ _ _ _ H c ltac:(lia)) as [j t d _|j _|j d _ _ _ _|j _ T _|w' N _ _ _]; cbn [l_saw]; try congruence. destruct (Nat.eq_dec k j) as [->|Nj]; [intros _; exact T|rewrite put_off by exact Nj; congruence]. }
  destruct (comes_later _ _ c _ _ H ltac:(lia) T) as (a & b & La & Lb & T1 & T2 & Or). exists a, b, c. auto 10.
Qed.

(** ** One program, and then another *)
Lemma covers_more n x y : D.covers_down n x -> D.covers_down n (x ++ y).
Proof. intros ((z & E) & L). split; [exists (z ++ D.octz y); unfold D.octz in *; now rewrite map_app, E, app_assoc|]. rewrite length_app. lia. Qed.
(** The state when both have made their steps: what the first did at its end,
    and nginx at all of its. *)
Definition over (w1 w2 : oworld) : oworld := OWorld (o_ev w1) (o_px w2) (o_or w1).
Lemma found_move l l1 k c x q : o_px (l_w l1) = o_px (l_w l) -> l_dir l1 = l_dir l -> l_sent l1 k = l_sent l k -> Found l k c x q -> Found l1 k c x q.
Proof. intros Ep Ed Es. unfold Found, told, arrived, took, con_o. rewrite Ep, Ed, Es. exact (fun H => H). Qed.
Lemma why_move l l1 k c x f q : o_px (l_w l1) = o_px (l_w l) -> l_dir l1 = l_dir l -> l_sent l1 k = l_sent l k -> l_saw l1 k = l_saw l k -> Why l k c x f q -> Why l1 k c x f q.
Proof.
  intros Ep Ed Es Ew W. assert (Es' : side_o (l_w l1) k = side_o (l_w l) k) by (unfold side_o; now rewrite Ep). destruct W as [cl P|co cl P F|f0 co cl q0 P F N|ca q0 P F S De|ca q0 m P F S Me De|].
  - exact (WhDone _ _ _ _ cl P).
  - exact (WhEof _ _ _ _ co cl P (found_move _ _ _ _ _ _ Ep Ed Es F)).
  - exact (WhCut _ _ _ _ f0 co cl q0 P (found_move _ _ _ _ _ _ Ep Ed Es F) N).
  - refine (WhOwn _ _ _ _ ca q0 P (found_move _ _ _ _ _ _ Ep Ed Es F) _ _); [congruence|]. rewrite Es, Es'. exact De.
  - refine (WhAgain _ _ _ _ ca q0 m P (found_move _ _ _ _ _ _ Ep Ed Es F) _ _ _); [congruence|rewrite Es'; exact Me|rewrite Es; exact De].
  - apply WhLeft.
Qed.
Lemma on_sent l w1 k : o_px w1 = o_px (l_w l) -> X.tx_on (tx_of (l_w l) k) <> None -> sent_next l w1 k = l_sent l k.
Proof.
  intros Ep T. unfold sent_next, tx_of, wrote, con_o in *. rewrite Ep. destruct (X.tx_on (q_tx (m_cl (o_px (l_w l)) k))) as [c|]; [|contradiction T; reflexivity]. rewrite Nat.ltb_irrefl. apply orb_false_r.
Qed.

(** A step of a client, or of an origin. *)
Inductive aside (w : oworld) : oworld -> Prop :=
| AsClient k e ev : Can (D.s_wire (side_o w k)) (D.s_shut (side_o w k) = true) (o_ev w k) e -> rd k (o_ev w k) e -> ev k = o_ev w k ++ [e] -> (forall j, j <> k -> ev j = o_ev w j) -> aside w (OWorld ev (o_px w) (o_or w))
| AsOrigin c u o' : con_o w c = Some u -> NB.body_step cd2 (o_or w c) o' -> (exists r, starts r (X.u_wire u) /\ D.covers_down o' r) -> aside w (OWorld (o_ev w) (o_px w) (put c o' (o_or w))).
Lemma aside_step w w1 : aside w w1 -> Step w w1 /\ o_px w1 = o_px w.
Proof. intros [k e ev C R E O|c u o' U S Cv]; (split; [|reflexivity]); [exact (OwClient _ _ _ _ w k e ev C R E O)|exact (OwOrigin _ _ _ _ w c u o' U S Cv)]. Qed.

Section APART.
Variables (l : lworld) (w1 : oworld) (N1 : list note) (k : nat) (p' : X.pst) (N2 : list note).
Local Abbreviation w := (l_w l).
Local Abbreviation w2 := (OWorld (o_ev w) (after (o_px w) k p') (o_or w)).
Local Abbreviation l1 := (LW w1 (l_dir l) (l_cut l) (sent_next l w1) (l_saw l) (l_log l ++ N1)).
Local Abbreviation l2 := (LW w2 (l_dir l) (l_cut l) (sent_next l w2) (l_saw l) (l_log l ++ N2)).
(* a step of a client or an origin *)
Hypotheses (A1 : aside w w1) (La1 : Lawful l w1) (No1 : notes l w1 N1).
(* a step of nginx *)
Hypotheses (B : Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p') (Al : Alone (o_px w) k p') (Cv : D.covers_down (X.p_n p') (sent (o_ev w k)))
  (Cu : forall c u, nth_error (X.p_cs p') c = Some u -> exists z, D.octz (D.s_wire (o_or w c)) = X.u_got u ++ z) (La2 : Lawful l w2) (No2 : notes l w2 N2).

Let S1 : Step w w1 := proj1 (aside_step _ _ A1).
Let E1 : o_px w1 = o_px w := proj2 (aside_step _ _ A1).
Lemma more_sent j : exists x, sent (o_ev w1 j) = sent (o_ev w j) ++ x.
Proof.
  destruct S1 as [i e ev _ _ E O|i q _ _ _ _|c u o' _ _ _]; cbn [o_ev]; try (exists []; symmetry; apply app_nil_r).
  destruct (Nat.eq_dec j i) as [->|N]; [rewrite E, sent_snoc; eauto|rewrite (O _ N); exists []; symmetry; apply app_nil_r].
Qed.
Lemma more_back c : exists x, D.s_wire (o_or w1 c) = D.s_wire (o_or w c) ++ x.
Proof.
  destruct S1 as [i e ev _ _ E O|i q _ _ _ _|d u o' _ S _]; cbn [o_or]; try (exists []; symmetry; apply app_nil_r).
  destruct (Nat.eq_dec c d) as [->|N]; [rewrite put_at; exact (NgxFacts.on_wire _ _ (NB.body_onward _ _ _ S))|rewrite put_off by exact N; exists []; symmetry; apply app_nil_r].
Qed.
Lemma pool_open : Step w1 (over w1 w2).
Proof.
  assert (Ew : over w1 w2 = OWorld (o_ev w1) (after (o_px w1) k p') (o_or w1)) by (unfold over; cbn [o_px]; now rewrite E1). rewrite Ew. apply OwPool.
  - rewrite E1. exact B. - rewrite E1. exact Al.
  - destruct (more_sent k) as (x & ->). apply covers_more. exact Cv.
  - intros c u U. destruct (Cu _ _ U) as (z & Z). destruct (more_back c) as (x & ->). exists (z ++ D.octz x). unfold D.octz in *. now rewrite map_app, Z, app_assoc.
Qed.
Theorem other_then_pool : exists l12, Lstep l1 l12 /\ l_w l12 = over w1 w2 /\ l_log l12 = l_log l1 ++ N2 /\ l_dir l12 = l_dir l.
Proof.
  eexists. split; [apply (LsDo _ _ _ _ l1 (over w1 w2) N2 pool_open)|auto].
  - split; cbn [l_w l_dir l_saw].
    + intros i s. destruct i as [j|c], s; [exact (la_read _ _ La1 (Dn j) Front)|exact (la_read _ _ La2 (Dn j) Back)|exact (la_read _ _ La2 (Up c) Front)|exact (la_read _ _ La1 (Up c) Back)].
    + intros i s. destruct i as [j|c], s; [left; reflexivity| | |left; reflexivity].
      * pose proof (la_write _ _ La2 (Dn j) Back) as Q. cbn [wrote quit] in *. unfold side_o in *. rewrite E1. exact Q.
      * pose proof (la_write _ _ La2 (Up c) Front) as Q. cbn [wrote quit] in *. unfold con_o in *. rewrite E1. exact Q.
    + intros j. left. reflexivity.
    + intros i. destruct i as [j|c]; [|cbn [back over o_or]; congruence]. pose proof (la_gone _ _ La2 (Dn j)) as Q. cbn [back] in *. unfold side_o in *. rewrite E1. exact Q.
    + intros j Sj. pose proof (la_saw _ _ La2 j Sj) as Q. unfold Leaving, tx_of, side_o, wrote, con_o in *. rewrite E1. exact Q.
  - destruct No2 as [Nn Ns|k0 c x f q T En F W|i r Nn Si Wy].
    + apply NsNone; cbn [l_w].
      * intros j c Q. apply (Nn j c). unfold Ends, tx_of in *. rewrite E1 in Q. exact Q.
      * intros i Q. apply (Ns i). unfold Shuts in *. destruct i as [j|c]; cbn [back] in *; [unfold side_o in *; rewrite E1 in Q; exact Q|destruct Q; cbn [over o_or] in *; congruence].
    + assert (Oc : pred (asked_on (m_cs (o_px w)) c) = pred (asked_on (m_cs (o_px w1)) c)) by now rewrite E1. rewrite Oc. apply NsEnd; cbn [l_w].
      * unfold tx_of in *. rewrite E1. exact T.
      * unfold Ends, tx_of in *. rewrite E1. exact En.
      * rewrite E1. exact F.
      * refine (why_move l l1 k0 c x f q E1 eq_refl _ eq_refl W). apply on_sent; [exact E1|]. rewrite (proj1 En). discriminate.
    + destruct i as [j|c]; [|destruct Si as (A & A'); cbn [back o_or] in A, A'; congruence]. apply NsShut; cbn [l_w].
      * intros i c Q. apply (Nn i c). unfold Ends, tx_of in *. rewrite E1 in Q. exact Q.
      * unfold Shuts in *. cbn [back] in *. unfold side_o in *. rewrite E1. exact Si.
      * destruct r; cbn [Shut_why] in *; auto; cbn [back l_w] in *; unfold side_o in *; rewrite E1; exact Wy.
Qed.
Lemma other_open : Step w2 (over w1 w2).
Proof.
  clear No1. revert La1. destruct A1 as [i e ev C R E O|c u o' U S (r & Sr & Cr)]; intros _.
  - apply (OwClient _ _ _ _ w2 i e ev); cbn [o_ev]; auto. assert (Gw : exists x, D.s_wire (side_o w2 i) = D.s_wire (side_o w i) ++ x).
    { unfold side_o. cbn [o_px]. destruct (Nat.eq_dec i k) as [->|N]; [rewrite after_at; exact (body_wire _ _ _ _ _ B)|rewrite after_off by exact N; exists []; symmetry; apply app_nil_r]. }
    destruct e; cbn [Can] in *; auto.
    + destruct C as (C1 & C2 & (b & C3)). do 2 (split; [assumption|]). destruct Gw as (x & ->). exists (b ++ x). now rewrite C3, app_assoc.
    + destruct C as (C1 & C2 & C3). do 2 (split; [assumption|]). intros Eo Ef. destruct (C3 Eo Ef) as (Sh & Cm). split.
      * exact (away_stays _ _ _ _ _ _ (Dn i) Back (OwPool rd cd1 cd2 hostv _ _ _ B Al Cv Cu) Sh).
      * destruct (la_write _ _ La2 (Dn i) Back) as [W|(W & _)]; [|cbn [quit] in W; unfold no_more in W; rewrite Sh in W; discriminate W]. cbn [wrote] in W. destruct Gw as (x & Gw). rewrite Gw, length_app in W. destruct x; [rewrite app_nil_r in Gw; congruence|cbn in W; lia].
  - pose proof (con_step cd1 hostv w k p' c B) as Q. rewrite U in Q. destruct Q as (u' & U' & On). refine (OwOrigin _ _ _ _ w2 c u' o' U' S _). exists r. split; [|exact Cr]. destruct (XF.uo_wire _ _ On) as (x & ->). apply starts_app. exact Sr.
Qed.
Theorem pool_then_other : exists l21, Lstep l2 l21 /\ l_w l21 = over w1 w2 /\ l_log l21 = l_log l2 ++ N1 /\ l_dir l21 = l_dir l.
Proof.
  eexists. split; [apply (LsDo _ _ _ _ l2 (over w1 w2) N1 other_open)|auto].
  - split; cbn [l_w l_dir l_saw].
    + intros i s. destruct i as [j|c], s; [exact (la_read _ _ La1 (Dn j) Front)|exact (la_read _ _ La2 (Dn j) Back)|exact (la_read _ _ La2 (Up c) Front)|exact (la_read _ _ La1 (Up c) Back)].
    + intros i s. destruct i as [j|c], s; [exact (la_write _ _ La1 (Dn j) Front)|left; reflexivity|left; reflexivity|exact (la_write _ _ La1 (Up c) Back)].
    + exact (la_sees _ _ La1).
    + intros [j|c]; [intros A B0; discriminate (eq_trans (eq_sym B0) A)|exact (la_gone _ _ La1 (Up c))].
    + intros j _. unfold Leaving. cbn [over]. split; [left; reflexivity|]. split; [reflexivity|]. intros c _. reflexivity.
  - assert (Nd : forall j c, ~ Ends w2 (over w1 w2) j c) by (intros j c (T & T'); discriminate (eq_trans (eq_sym T) T')).
    destruct No1 as [Nn Ns|k0 c x f q T (T1 & T2) F W|i r Nn Si Wy].
    + apply NsNone; cbn [l_w]; [exact Nd|]. intros [j|c] Q; [destruct Q as (Q1 & Q2); discriminate (eq_trans (eq_sym Q2) Q1)|exact (Ns (Up c) Q)].
    + unfold tx_of in T1, T2. rewrite E1 in T2. congruence.
    + destruct i as [j|c]; [destruct Si as (Q1 & Q2); cbn [back] in Q1, Q2; unfold side_o in Q1, Q2; rewrite E1 in Q2; congruence|]. apply NsShut; cbn [l_w]; [exact Nd|exact Si|]. exact Wy.
Qed.
End APART.

(** ** Half closed (D2-34) *)
Definition half (w : oworld) (i : conn) (s : endp) : bool := quit w i s && negb (away w i s).
Theorem half_gets l k y : half (l_w l) (Dn k) Front = true -> seen (o_ev (l_w l) k) = EOpen -> rd k (o_ev (l_w l) k) (ExGets y) ->
  HFConn.Begins (came (o_ev (l_w l) k) ++ y) (D.s_wire (side_o (l_w l) k)) -> took (l_w l) (Dn k) Front + len y <= arrived l (Dn k) Back -> Fit l ->
  exists l', Lstep l l' /\ took (l_w l') (Dn k) Front = took (l_w l) (Dn k) Front + len y /\ half (l_w l') (Dn k) Front = true.
Proof.
  intros Hf Se Rd Bg Le Fi. unfold half in *. apply andb_true_iff in Hf as (Hq & Ha). apply negb_true_iff in Ha. cbn [quit away] in Hq, Ha. set (ev := put k (o_ev (l_w l) k ++ [ExGets y]) (o_ev (l_w l))).
  assert (At : ev k = o_ev (l_w l) k ++ [ExGets y]) by apply put_at. assert (Of : forall j, j <> k -> ev j = o_ev (l_w l) j) by (intros j N; apply put_off; exact N).
  eexists. split; [apply (LsDo _ _ _ _ l (OWorld ev (o_px (l_w l)) (o_or (l_w l))) [])|].
  - apply (OwClient _ _ _ _ _ k (ExGets y)); auto. cbn [Can]. auto.
  - split.
    + intros i s. destruct i as [j|c], s; [|exact (fi_read _ Fi (Dn j) Back)|exact (fi_read _ Fi (Up c) Front)|exact (fi_read _ Fi (Up c) Back)]. cbn [took o_ev]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite At, came_snoc, length_app; exact Le|rewrite Of by exact N; exact (fi_read _ Fi (Dn j) Front)].
    + intros i s. left. destruct i as [j|c], s; try reflexivity. cbn [wrote o_ev]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite At, sent_snoc; cbn; now rewrite app_nil_r|now rewrite Of by exact N].
    + intros j. left. cbn [o_ev]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite At, seen_snoc; reflexivity|now rewrite Of by exact N].
    + intros [j|c] A B; discriminate (eq_trans (eq_sym B) A).
    + intros j _. split; [left; reflexivity|]. split; [reflexivity|]. intros c _. reflexivity.
  - apply NsNone; [intros j c (T & T'); unfold tx_of in T, T'; cbn [o_px] in T'; congruence|]. intros [j|c] (A & A'); cbn [back] in A, A'; unfold side_o in A, A'; cbn [o_px o_or] in A'; congruence.
  - cbn [l_w took quit away o_ev]. rewrite At, came_snoc, length_app, stopped_snoc, Hq. split; [reflexivity|]. unfold gone in *. rewrite existsb_app, Ha. reflexivity.
Qed.
End WORLD.
