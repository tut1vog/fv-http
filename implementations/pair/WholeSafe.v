(** * IV1224 to IV1227 (file WholeSafe): client, nginx and nginx have no desync

    The client is one of its own ([ClientRun]); all that is said of it is read
    off its own execution.

    - [whole_core], [whole_backed]: the five clauses of the core hold of what
      the three claim, and what they did is among it;
    - [whole_safe] (IV1224): no desync, in the sense of SD 2.0 and with the
      units of octets ([TRUnits.Desync_u]);
    - [whole_right] (IV1225): the request that the client counts a response
      for is the one that the proxy answered with it, and the proxy read that
      request from where the client began it, and not beyond its end.  If the
      response is from the origin, then the origin made it for the request
      that the proxy had made of that same one, which was read whole.  The
      two counts are made apart; that they meet is the theorem;
    - [client_reads] (IV1226): the client never refuses a response, never
      passes one over and never throws an octet away;
    - [whole_seen] (IV1227): no fact is left out of the judgement, neither of
      the client ([Shown_c]) nor of the two nginx ([PairCover.Shown]), whose
      claims and deeds are all among those of the whole ([said_into],
      [did_into]).  A response that the client gave up ([Quit]) stays one
      that was not read whole, whatever happens after.

    The premises are those of [PairSafe] and the domain [ClientRun.Domain_w].
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Server.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From DMJoint Require PairCause.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined.
From IVPair Require PairCover PairSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation Nx w := (X.p_n (jo_px (w_j (w : whole)))).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation csays k := (client_facts c (w_t (h k)) (w_k (h k))).
Local Abbreviation Jo := (jo_k c cd1 cd2 hostv h M H).
Local Abbreviation Dk := (do_k c cd1 cd2 hostv h M H Do).
Local Abbreviation Rk := (rd_k c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Ln := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Hj := (wrun_joint c cd1 cd2 hostv h M H).

Theorem whole_core : TRCommon.Core (Said G). Proof. exact (core_lined _ Ln). Qed.
Theorem whole_backed : TRTwice.Backed (Said G) (Did G). Proof. exact (backed_lined _ Ln). Qed.
(** IV1224 *)
Theorem whole_safe : ~ TRUnits.Desync_u (Did G) (Took_all G) (Unsent_all G). Proof. exact (no_desync_lined _ Ln). Qed.
Corollary whole_no_desync : ~ TRDesync.Desync (Did G).
Proof. intros X. apply whole_safe. apply TRUnits.desync_u_is. left. exact X. Qed.

(** ** Whose response it is *)
(** IV1225 *)
Theorem whole_right k i a z g fin : k <= M -> csays k (Got to_client i a z g fin) -> exists j x, csays k (Paired Down i j) /\ nth_error (starts_of (w_t (h k))) j = Some x /\ jsays (w_j (h k)) (Answer Down i j) /\
  (exists z' g', jsays (w_j (h k)) (Got from_client j (snd x) z' g' true) /\ snd x < z' <= snd x + len (text_at x)) /\
  forall u m, jsays (w_j (h k)) (Source i u m) -> u = 0 /\ PairCause.Cause cd1 cd2 hostv (w_j (h k)) i m j /\ exists b, jsays (w_j (h k)) (Got from_client j b (b + len (text_at x)) Complete true) /\ b = snd x.
Proof.
  intros K C. pose proof (Dk k K) as Dn. pose proof (Jo k K) as Jn. destruct (took_is c cd1 cd2 hostv _ Jn Dn (Rk k K) _ _ _ _ _ C) as (e & Ee & _ & _ & _ & _ & _ & _ & Pr). destruct (proxy_put cd1 cd2 hostv (h k) i e Ee) as (P & A).
  destruct (PairCover.response_asked cd1 cd2 hostv Free [] Ct1 Ct2 (w_j (h k)) Down i _ _ _ _ (proj1 Dn) P) as (n & q & z' & g' & A' & Gt & _). assert (n = D.e_no e) as -> by (unfold PairFacts.jsays in A, A'; cbn [says] in A, A'; congruence).
  destruct (asked_is cd1 cd2 hostv Ct1 _ Jn Dn _ _ _ _ _ Gt) as (x & Ei & -> & L1 & L2 & _). exists (D.e_no e), x. split; [exact Pr|]. split; [exact Ei|]. split; [exact A|]. split; [exists z', g'; auto|].
  intros u m S. destruct (PairCause.passed_cause cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ i u m (proj1 Dn) S) as (-> & n & Ca). pose proof (PairCause.cu_for _ _ _ _ _ _ _ Ca) as A2. assert (n = D.e_no e) as -> by (unfold PairFacts.jsays in A, A2; cbn [says] in A, A2; congruence).
  split; [reflexivity|]. split; [exact Ca|]. destruct (PairCause.cu_client _ _ _ _ _ _ _ Ca) as (a1 & z1 & a0 & z0 & As & _). pose proof (PairCause.as_client _ _ _ _ _ _ _ _ _ _ As) as Gw. destruct (asked_is cd1 cd2 hostv Ct1 _ Jn Dn _ _ _ _ _ Gw) as (x' & Ei' & -> & _ & _ & _ & _ & W). assert (x' = x) as -> by congruence. rewrite (W eq_refl) in Gw. eauto.
Qed.
(** IV1226 *)
Theorem client_reads k e : k <= M -> In e (w_t (h k)) -> match e with XcSkip _ _ _ _ _ _ => False | XcExtra a z => a = z | _ => True end.
Proof. intros K. exact (rr_no _ _ _ (Rk k K) e). Qed.
(** Nor does HTTP end on its side. *)
Theorem client_stays k : k <= M -> c_mode (w_k (h k)) <> MSwitched. Proof. intros K. exact (rr_mode _ _ _ (Rk k K)). Qed.

(** ** What the two nginx did is among it *)
Lemma put_not_client k i a z g fin : ~ F k (Put from_client i a z g fin). Proof. intros (_ & Q). discriminate Q. Qed.
Local Abbreviation lift := (lift c cd1 cd2 hostv h M).
Lemma of_into k l i x : Of F k l i x -> Of G k l i x.
Proof. unfold Of. destruct (ln_way l); [auto|]. intros (j & A & E). exists j. split; [exact (lift _ _ A)|exact E]. Qed.
Lemma stands_into d j q : Stands F d j q -> Stands G d j q.
Proof. intros (k & z & g & fin & A). exists k, z, g, fin. exact (lift _ _ A). Qed.
Lemma broke_into k l i a z g fin : Broke F k l i a z g fin -> Broke G k l i a z g fin.
Proof.
  intros (P & B). split; [exact (lift _ _ P)|]. destruct B as [E|(S & B)]; [left; exact E|right]. split; [exact (lift _ _ S)|]. destruct B as [E|N]; [left; exact E|right]. intros W. destruct (written_whose c cd1 cd2 hostv h M H _ _ _ W) as [(W' & _)|(-> & _)]; [exact (N W')|exact (put_not_client _ _ _ _ _ _ P)].
Qed.
Theorem said_into x : Said F x -> Said G x.
Proof. pose proof lift as A. pose proof of_into as O. pose proof stands_into as T. pose proof broke_into as K. intros S. destruct S; [eapply S_part|eapply S_whole|eapply S_broken|eapply S_took|eapply S_read|eapply S_answer|eapply S_from|eapply S_behalf|eapply S_own|eapply S_over|eapply S_over_read]; eauto. Qed.
Theorem did_into x : Did F x -> Did G x.
Proof. pose proof lift as A. pose proof stands_into as T. pose proof broke_into as K. intros S. destruct S; [eapply D_part|eapply D_whole|eapply D_broken|eapply D_got|eapply D_asked|eapply D_then|eapply D_then_read|eapply D_made|eapply D_used|eapply D_passed|eapply D_behalf]; eauto. Qed.

(** ** What the client did is among it *)
(** It gave up the response that is next: it closed, or the line ended. *)
Definition Stuck (i : nat) (w : whole) : Prop := len (taken_of (w_t w)) = i /\
  (c_mode (w_k w) = MClosed \/ exists q os, c_wait (w_k w) = q :: os /\ c_end (w_k w) <> EOpen /\ c_in (w_k w) <> [] /\ ClientSays (c_role c) (c_end (w_k w)) (req_method q) (c_in (w_k w)) CIncomplete).
Lemma sees_now k : k <= M -> c_in (w_k (h k)) <> [] -> exists e q os, nth_error (D.s_resp (Nx (h k))) (len (taken_of (w_t (h k)))) = Some e /\ c_wait (w_k (h k)) = q :: os /\ Sees (w_k (h k)) e q.
Proof. intros K Ne. destruct (seen_now cd1 cd2 hostv _ (Jo k K) (Dk k K) (Rk k K) Ne) as (e & q & os & A & B & _ & S). exists e, q, os. exact (conj A (conj B S)). Qed.
Lemma stuck_starts k i a z fin : k <= M -> took_msg c (w_t (h k)) (w_k (h k)) i a z GivenUp fin -> Stuck i (h k).
Proof.
  intros K [(Q & _)|(-> & q & os & v & minor & st & rs & fs & x1 & Ew & Ne & Cs & Hv & _ & Hd & _ & _ & _ & Hg)]; [discriminate Q|]. split; [reflexivity|]. destruct Hg as [(_ & [Q|Q])|(Q & _)]; [|left; exact Q|discriminate Q]. subst v. right. exists q, os. split; [exact Ew|].
  split; [|auto]. destruct (sees_now k K Ne) as (e & q' & os' & _ & Ew' & full & code & Tf & _ & V). rewrite Ew in Ew'. injection Ew' as <- <-. destruct V as [(y & _ & -> & Ey)|(y & y1 & _ & Ey & _)].
  - exfalso. rewrite Ey in Cs at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs) as (r0 & c0 & Q & _). discriminate Q.
  - exact (part_ended _ _ _ _ _ Tf _ y Ey Cs).
Qed.
Lemma stuck_step k i : S k <= M -> Stuck i (h k) -> Stuck i (h (S k)).
Proof.
  intros K (Li & B). pose proof (hi_step _ _ _ _ H k ltac:(lia)) as St. pose proof (Rk _ K) as Rn. pose proof (sees_now k ltac:(lia)) as Sn. unfold Reads_w in Rn. destruct St as [e k' Ks _ _|j' _ _]; [|exact (conj Li B)]. cbn [w_t w_k w_j] in *.
  pose proof (rr_no _ _ _ Rn e ltac:(apply in_or_app; right; left; reflexivity)) as Ne. destruct Ks as (Se & Oc & Fa).
  unfold Stuck. cbn [w_t w_k]. rewrite taken_snoc, length_app. unfold k'.
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd taken_ev length kapply c_mode with_mode c_wait c_end c_in] in *; try contradiction Ne.
  - split; [lia|]. destruct Oc as (O1 & O2). destruct B as [B|(q & os & _ & B & _)]; contradiction.
  - split; [lia|]. destruct B as [B|(q & os & _ & B & _)]; [left; exact B|destruct Oc as (O1 & _); contradiction].
  - split; [lia|]. destruct Oc as (O1 & _ & O2 & _). destruct B as [B|(q1 & os & _ & B & _)]; [congruence|contradiction].
  - split; [lia|exact B].
  - exfalso. destruct Oc as (Rs & q & os & ck & Ew & Cs & _). destruct B as [B|(q1 & os1 & Ew1 & _ & Ni & Ci)]; [destruct Rs; congruence|]. rewrite Ew in Ew1. injection Ew1 as <- <-.
    destruct (Sn Ni) as (ev & q' & os' & _ & Ew' & full & code & Tf & _ & V). rewrite Ew in Ew'. injection Ew' as <- <-. destruct V as [(y & _ & -> & Ey)|(y & y1 & Ny & Ey & _)].
    + rewrite Ey in Ci at 1. destruct (read_whole _ _ _ _ _ Tf y _ Ci) as (r0 & c0 & Q & _). discriminate Q.
    + destruct (read_part _ _ _ _ _ Tf _ y _ Ey Ni Ny Cs) as [Q|Q]; discriminate Q.
  - exfalso. destruct Oc as (Rs & Ew & _). destruct B as [B|(q1 & os1 & Ew1 & _)]; [destruct Rs|]; congruence.
  - split; [lia|]. destruct B as [B|B]; [congruence|right; exact B].
  - split; [lia|left; reflexivity].
Qed.
Lemma stuck_on k k' i : k <= k' -> k' <= M -> Stuck i (h k) -> Stuck i (h k').
Proof. induction 1 as [|k' L IH]; intros K S; [exact S|]. exact (stuck_step k' i K (IH ltac:(lia) S)). Qed.

(** What each fact of the client has to give. *)
Definition Shown_c (k : nat) (f : cfact) : Prop := match f with
| Put l i a z g fin => l = from_client /\ g = Complete /\ fin = true /\ forall n, G k (Written l n) -> a < n -> let m := Nat.min n z in a < m /\
    Said G (TRCommon.Says (TRCommon.Claim (Some (xid Down i)) l a m TRCommon.Part true)) /\ Did G (TRDesync.Put l a m TRDesync.Open_) /\ Did G (TRDesync.Asked (l, a) (xid Down i)) /\
    (z <= n -> Said G (TRCommon.Says (TRCommon.Claim (Some (xid Down i)) l a z TRCommon.Whole true)) /\ Did G (TRDesync.Put l a z TRDesync.Over)) /\
    (Broke G k l i a z g fin -> Said G (TRCommon.Says (TRCommon.Claim (Some (xid Down i)) l a m TRCommon.Broken true)) /\ Did G (TRDesync.Put l a m TRDesync.Cut))
| Got l i a z g fin => l = to_client /\ a < z /\ exists j, G k (Paired Down i j) /\ Said G (TRCommon.Says (TRCommon.Claim (Some (xid Down j)) l a z (read_ext g) fin)) /\
    Did G (TRDesync.Got l a z (match g with Complete => true | _ => false end)) /\ Did G (TRDesync.Then_ true (l, a) (then_ fin)) /\ forall p, a <= p < z -> Did G (TRDesync.Used (l, p) (xid Down j))
| Written l n => l = from_client /\ forall p, p < n -> exists a z, Did G (TRDesync.Put l a z TRDesync.Open_) /\ a <= p < z
| Generated l n => l = from_client /\ forall p, p < n -> exists i a z, G k (Put l i a z Complete true) /\ a <= p < z
| Delivered l n | Arrived l n => l = to_client /\ F k (Written l n) /\ forall p, p < n -> exists a z, Did G (TRDesync.Put l a z TRDesync.Open_) /\ a <= p < z
| Consumed l p => l = to_client /\ exists a z v, Did G (TRDesync.Got l a z v) /\ a <= p < z
| Paired d i j => d = Down /\ exists a z g fin, G k (Got to_client i a z g fin) /\ forall p, a <= p < z -> Did G (TRDesync.Used (to_client, p) (xid Down j))
| Decided l i a z => l = to_client /\ Did G (TRDesync.Got l a z true) /\ exists fin, F k (Put l i a z Complete fin)
| Quit l i => l = to_client /\ (exists a z fin, G k (Got l i a z GivenUp fin)) /\ (forall k' a z g fin, k <= k' -> G k' (Got l i a z g fin) -> g <> Complete) /\
    forall k' a z g fin, k' <= k -> G k' (Got l i a z g fin) -> Did G (TRDesync.Got l a z false) /\ exists w, Said G (TRCommon.Says (TRCommon.Claim w l a z TRCommon.Part fin))
| Shuts l => l = from_client /\ forall k' n, k <= k' -> G k' (Written l n) -> G k (Written l n)
| Dropped _ _ | Answer _ _ _ | Behalf _ _ _ | Source _ _ _ | SelfMade _ => False end.

(** Each octet of a line of texts is in one of them. *)
Lemma in_text (ls : list bytes) p : p < len (concat ls) -> exists i u, nth_error ls i = Some u /\ len (concat (firstn i ls)) <= p < len (concat (firstn i ls)) + len u.
Proof.
  revert p. induction ls as [|u ls IH]; intros p L; [cbn in L; lia|]. cbn [concat] in L. rewrite length_app in L. destruct (Nat.lt_ge_cases p (len u)) as [Lt|Ge]; [exists 0, u; split; [reflexivity|cbn; lia]|].
  destruct (IH (p - len u) ltac:(lia)) as (i & v & E & B). exists (S i), v. split; [exact E|]. cbn [firstn concat]. rewrite length_app. lia.
Qed.
Lemma asked_there k p : k <= M -> p < len (c_out (w_k (h k)) ++ c_left (w_k (h k))) -> exists i x, nth_error (starts_of (w_t (h k))) i = Some x /\ snd x <= p < snd x + len (text_at x).
Proof.
  intros K L. pose proof (jn_own _ _ _ _ (Jo k K)) as [Li _ _ Pl _]. rewrite <- Li in L. destruct (in_text _ _ L) as (i & u & E & B). rewrite nth_error_map in E. destruct (nth_error (starts_of (w_t (h k))) i) as [x|] eqn:Ei; [|discriminate E]. injection E as <-. exists i, x. split; [exact Ei|]. rewrite firstn_map, <- (Pl _ _ Ei) in B. exact B.
Qed.
Lemma put_c k i x : k <= M -> nth_error (starts_of (w_t (h k))) i = Some x -> G k (Put from_client i (snd x) (snd x + len (text_at x)) Complete true).
Proof. exact (put_client c cd1 cd2 hostv h M k i x). Qed.
Lemma in_down k n : F k (Written to_client n) -> forall p, p < n -> exists a z, Did G (TRDesync.Put to_client a z TRDesync.Open_) /\ a <= p < z.
Proof.
  intros W p L. destruct (PairSafe.pair_seen cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M Hj (proj1 Do) k (Written to_client n) W ltac:(discriminate) p L) as (a & z & A & B). exists a, z. split; [exact (did_into _ A)|exact B].
Qed.
Lemma got_c k i a z g fin : k <= M -> csays k (Got to_client i a z g fin) -> a < z /\ exists j, csays k (Paired Down i j).
Proof. intros K C. destruct (took_is c cd1 cd2 hostv _ (Jo k K) (Dk k K) (Rk k K) _ _ _ _ _ C) as (e & _ & _ & _ & L & _ & _ & _ & P). eauto. Qed.
Lemma down_written k n : k <= M -> n <= len (c_all (w_k (h k))) -> F k (Written to_client n).
Proof. intros K L. split; [exact K|]. unfold PairFacts.jsays. cbn [says wrote]. pose proof (wire_made cd1 cd2 hostv _ (Dk k K) (Rk k K)) as (W & _). cbv beta in *. lia. Qed.
Theorem client_shown k f : k <= M -> csays k f -> Shown_c k f.
Proof.
  intros K C. assert (U : forall f0, csays k f0 -> G k f0) by (intros f0 X; split; [exact K|right; exact X]). pose proof (U _ C) as Gf.
  destruct f; cbn [client_facts] in C; try contradiction C; try (destruct l as [[|u] []]; try contradiction C).
  - (* Generated *) split; [reflexivity|]. intros p L. destruct (asked_there k p K ltac:(lia)) as (i & x & Ei & B). exists i, (snd x), (snd x + len (text_at x)). split; [exact (put_c k i x K Ei)|exact B].
  - (* Written *) split; [reflexivity|]. intros p L. destruct (asked_there k p K ltac:(rewrite length_app; lia)) as (i & x & Ei & B). exists (snd x), (Nat.min n (snd x + len (text_at x))). split; [|lia].
    apply (D_part G k from_client i _ _ _ _ _ (put_c k i x K Ei)); [|lia|lia]. split; [exact K|right]. cbn. lia.
  - (* Delivered *) split; [reflexivity|]. pose proof (down_written k n K C) as W. split; [exact W|exact (in_down k n W)].
  - split; [reflexivity|]. pose proof (down_written k n K C) as W. split; [exact W|exact (in_down k n W)].
  - (* Consumed *) split; [reflexivity|]. destruct C as (i & a & z & g & fin & T & B). exists a, z. eexists. split; [exact (D_got G k _ _ _ _ _ _ (U (Got to_client i a z g fin) T) ltac:(lia))|exact B].
  - (* Dropped *) destruct C as (a & z & I & B). pose proof (client_reads k _ K I) as Q. cbn in Q. lia.
  - (* Put *) destruct C as (-> & -> & x & Ei & -> & ->). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros n W L m. pose proof (li_some _ Ln _ _ _ _ _ _ _ Gf) as Ls.
    assert (Lm : snd x < m) by (unfold m; lia). assert (Wm : G k (Written from_client m)) by (refine (li_written _ Ln _ _ _ _ W _); unfold m; lia). assert (Mz : m <= snd x + len (text_at x)) by (unfold m; lia).
    split; [exact Lm|]. split; [eapply S_part; eauto; reflexivity|]. split; [eapply D_part; eauto|]. split; [eapply D_asked; eauto|]. split.
    + intros Lz. assert (Wz : G k (Written from_client (snd x + len (text_at x)))) by exact (li_written _ Ln _ _ _ _ W Lz). split; [eapply S_whole; eauto; reflexivity|eapply D_whole; eauto].
    + intros Br. split; [eapply S_broken; eauto; reflexivity|eapply D_broken; eauto].
  - (* Got *) split; [reflexivity|]. destruct (got_c _ _ _ _ _ _ K C) as (L & j & P). apply U in P. split; [exact L|]. exists j. split; [exact P|]. split; [exact (S_read G _ _ _ _ _ _ _ _ Gf P L)|]. split; [exact (D_got G _ _ _ _ _ _ _ Gf L)|]. split; [exact (D_then_read G _ _ _ _ _ _ _ Gf L)|]. intros p B. exact (D_used G _ _ _ _ _ _ _ _ _ Gf P B).
  - (* Quit *) split; [reflexivity|]. destruct C as (a & z & fin & T). split; [exists a, z, fin; exact (U (Got to_client i a z GivenUp fin) T)|]. pose proof (stuck_starts k i a z fin K T) as S0.
    assert (N : forall k' a z g fin, k <= k' -> G k' (Got to_client i a z g fin) -> g <> Complete).
    { intros k' a' z' g' fin' L (K' & [J|C']); [discriminate J|]. intros ->. destruct C' as [(_ & j & E)|(_ & Hf)]; [|destruct Hf as (? & ? & ? & ? & ? & ? & ? & ? & Hf); destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [(Q & _)|(Q & _)]); discriminate Q].
      destruct (stuck_on k k' i L K' S0) as (Li & _). assert (i < len (taken_of (w_t (h k')))) by (apply nth_error_Some; congruence). lia. }
    split; [exact N|]. intros k' a' z' g' fin' L Gk. assert (Ng : g' <> Complete).
    { intros ->. destruct Gk as (K' & [J|C']); [discriminate J|]. refine (N k a' z' Complete fin' (le_n k) (conj K (or_intror _)) eq_refl). destruct C' as [(_ & j & E)|(_ & Hf)]; [|destruct Hf as (? & ? & ? & ? & ? & ? & ? & ? & Hf); destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [(Q & _)|(Q & _)]); discriminate Q].
      left. split; [reflexivity|]. exists j. clear - H E L K. induction L as [|k L IH]; [exact E|]. specialize (IH ltac:(lia)). pose proof (hi_step _ _ _ _ H k ltac:(lia)) as St. destruct St as [e k1 _ _ _|j' _ _]; cbn [w_t] in *; [|exact IH]. rewrite taken_snoc. rewrite nth_error_app1; [exact IH|]. apply nth_error_Some. congruence. }
    assert (La : a' < z') by (destruct Gk as (K' & [J|C']); [discriminate J|exact (proj1 (got_c _ _ _ _ _ _ K' C'))]). split; [pose proof (D_got G _ _ _ _ _ _ _ Gk La) as Q; destruct g'; [exact Q|destruct (Ng eq_refl)|exact Q]|]. destruct (got_says _ Ln _ _ _ _ _ _ _ Gk La) as (w & Q). exists w. destruct g'; [exact Q|destruct (Ng eq_refl)|exact Q].
  - (* Decided *) split; [reflexivity|]. destruct C as (fin & T). pose proof (U (Got to_client i a z Complete fin) T) as Gk. destruct (took_is c cd1 cd2 hostv _ (Jo k K) (Dk k K) (Rk k K) _ _ _ _ _ T) as (e & Ee & Ef & Ea & L & _ & _ & W & _). destruct (W eq_refl) as (Wh & Ez). split; [exact (D_got G _ _ _ _ _ _ _ Gk L)|]. exists fin. split; [exact K|]. destruct (proxy_put cd1 cd2 hostv (h k) i e Ee) as (P & _). rewrite Ef, Ea, Ez. rewrite Wh in P. exact P.
  - (* Paired *) destruct c0 as [|u]; [|contradiction C]. split; [reflexivity|]. assert (T : exists a z g fin, csays k (Got to_client i a z g fin)) by (destruct C as [(a & z & fin & E)|(-> & _ & a & z & g & fin & Hf)]; [exists a, z, Complete, fin; left; eauto|exists a, z, g, fin; right; auto]).
    destruct T as (a & z & g & fin & T). apply U in T. exists a, z, g, fin. split; [exact T|]. intros p B. exact (D_used G _ _ _ _ _ _ _ _ _ T Gf B).
  - (* Shuts *) split; [reflexivity|]. intros k' n L W. destruct (written_whose c cd1 cd2 hostv h M H _ _ _ W) as [(_ & N)|(_ & K' & W')]; [destruct (N eq_refl)|]. split; [exact K|right]. cbn. destruct (client_along c cd1 cd2 hostv h M H k k' L K') as (_ & _ & A). destruct (A C) as (<- & _). exact W'.
Qed.
(** IV1227 *)
Theorem whole_seen k f : G k f -> (F k f /\ PairCover.Shown cd1 cd2 hostv (fun k => w_j (h k)) M k f) \/ (csays k f /\ Shown_c k f).
Proof. intros (K & [J|C]); [left|right; split; [exact C|exact (client_shown k f K C)]]. split; [split; [exact K|exact J]|]. exact (PairSafe.pair_seen cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M Hj (proj1 Do) k f (conj K J)). Qed.
End WHOLE.
