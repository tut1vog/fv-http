(** What two faithful histories of one execution have in common (RS25, RS26,
    RS27).

    They need not be the same: HF's machine may split its reading and its
    writing in other places.  But they agree on each request that the proxy
    has read whole, on the request that each origin server has read, on the
    responses given to each such request, on the connection upstream that
    each of these responses is from or that it is the proxy's own, and on
    which connections are closed.

    The responses are the same because the octets are: what the machine has
    written can be read as responses in one way only ([replies_one]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFOctets HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require RefRelayConform RefWalk.
From FvHttp Require Import RSLedger RSExact RSReads RSH1 RSRelay RSWhole RSFaithful.
From FvHttp Require RSFate RSSeat.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The octets are responses in one way only *)
Lemma octets_one m u r k v u' r' k' v' : RspOctets rstrict m u r k -> RspOctets rstrict m u' r' k' -> u ++ v = u' ++ v' -> r = r' /\ u = u' /\ v = v'.
Proof.
  intros A B E. pose proof (proj2 (A false) v) as X. pose proof (proj2 (B false) v') as Y. cbv beta in X, Y. rewrite E in X.
  destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ X Y) as [_ V]. subst v'. apply app_inv_tail in E. split; [symmetry; exact (response_exact _ _ _ _ _ _ X _ _ _ _ Y)|auto].
Qed.
Lemma octets_no_close m u r k v r' : RspOctets rstrict m u r k -> ByClose rstrict m (u ++ v) r' -> False.
Proof. intros A B. exact (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ B) (Resp_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (A false) v))). Qed.
Lemma close_one m u r r' : ByClose rstrict m u r -> ByClose rstrict m u r' -> r = r'.
Proof.
  intros (mi & st & rs & fs & h & H & E & N & R & _) (mi' & st' & rs' & fs' & h' & H' & E' & N' & R' & _).
  destruct (rhead_exact _ _ _ _ _ _ H _ _ _ _ _ _ H') as [-> B]. rewrite R, R', B. f_equal; inversion H as [? c1 ? ? ? ? ? ? L1 S1 _]; inversion H' as [? c2 ? ? ? ? ? ? L2 S2 _]; subst; rewrite L1 in L2; injection L2 as <- <-; apply statusline_exec_complete in S2.
  all: rewrite (statusline_exec_complete _ _ _ _ _ S1) in S2; congruence.
Qed.
Lemma wrote_one m up ws w d k : Wrote m up ws w d k -> forall ws' w' d' k' v v', Wrote m up ws' w' d' k' -> w ++ v = w' ++ v' -> (k = CClose -> v = []) -> (k' = CClose -> v' = []) -> ws = ws' /\ w = w'.
Proof.
  induction 1 as [r u k O I U|r u O|r u k0 ws w d k O I S W IH]; intros ws' w' d' k' v v' W' E K K'; destruct W' as [r' u' k' O' I' U'|r' u' O'|r' u' k1 ws' w' d' k' O' I' S' W']; rewrite <- ?app_assoc in E.
  - destruct (octets_one _ _ _ _ _ _ _ _ _ O O' E) as (-> & -> & _). auto.
  - rewrite (K' eq_refl), app_nil_r in E. subst u'. destruct (octets_no_close _ _ _ _ _ _ O O').
  - destruct (octets_one _ _ _ _ _ _ _ _ _ O O' E) as (-> & _). congruence.
  - rewrite (K eq_refl), app_nil_r in E. subst u. destruct (octets_no_close _ _ _ _ _ _ O' O).
  - rewrite (K eq_refl), (K' eq_refl), !app_nil_r in E. subst u'. now rewrite (close_one _ _ _ _ O O').
  - rewrite (K eq_refl), app_nil_r in E. subst u. destruct (octets_no_close _ _ _ _ _ _ O' O).
  - destruct (octets_one _ _ _ _ _ _ _ _ _ O O' E) as (-> & _). congruence.
  - rewrite (K' eq_refl), app_nil_r in E. rewrite app_assoc in E. rewrite <- app_assoc in E. subst u'. destruct (octets_no_close _ _ _ _ _ _ O O').
  - destruct (octets_one _ _ _ _ _ _ _ _ _ O O' E) as (-> & -> & E'). destruct (IH _ _ _ _ _ _ W' E' K K') as [-> ->]. auto.
Qed.
Lemma replies_one l : RefWalk.all_taken l -> forall rs u k rs' u' k' v v', Replies l rs u k -> Replies l rs' u' k' -> u ++ v = u' ++ v' -> (k = CClose -> v = []) -> (k' = CClose -> v' = []) -> rs = rs' /\ u = u'.
Proof.
  induction l as [|a l IH] using rev_ind; intros At rs u k rs' u' k' v v' R R' E K K'.
  - inversion R as [|? ? ? ? ? ? ? _ _ X]; [|destruct l; discriminate X]. inversion R' as [|? ? ? ? ? ? ? _ _ X]; [|destruct l; discriminate X]. auto.
  - apply Forall_app in At as [At A1]. inversion A1 as [|? ? (q & ->) _]; subst.
    inversion R as [X|l1 rs1 v1 a1 ws1 w1 k1 R1 P1 X]; [destruct l; discriminate X|]. apply app_inj_tail in X as [-> ->]. subst.
    inversion R' as [X|l2 rs2 v2 a2 ws2 w2 k2 R2 P2 X]; [destruct l; discriminate X|]. apply app_inj_tail in X as [-> ->]. subst.
    rewrite <- !app_assoc in E. destruct (IH At _ _ _ _ _ _ _ _ R1 R2 E ltac:(discriminate) ltac:(discriminate)) as [-> ->]. apply app_inv_head in E.
    destruct P1 as (d1 & W1), P2 as (d2 & W2). destruct (wrote_one _ _ _ _ _ _ W1 _ _ _ _ _ _ W2 E K K') as [-> ->]. auto.
Qed.
Lemma replies_first l rs u k : Replies l rs u k -> forall n, n <= length l -> exists u1 v k1, Replies (firstn n l) (firstn n rs) u1 k1 /\ u = u1 ++ v /\ (n < length l -> k1 = CKeep) /\ (n = length l -> k1 = k /\ v = []).
Proof.
  induction 1 as [|l rs v a ws w k R IH P]; intros n L.
  - cbn in L. assert (n = 0) as -> by lia. exists [], [], CKeep. split; [constructor|]. auto.
  - pose proof (RSSeat.replies_length _ _ _ _ R) as Lr. rewrite length_app in *. cbn [length] in *. destruct (Nat.eq_dec n (length l + 1)) as [->|N].
    + exists (v ++ w), [], k. rewrite !firstn_all2 by (rewrite length_app; cbn; lia). split; [now constructor|]. rewrite app_nil_r. split; [reflexivity|]. split; [lia|auto].
    + destruct (IH n ltac:(lia)) as (u1 & v1 & k1 & R1 & E & K1 & K2). exists u1, (v1 ++ w), k1.
      rewrite !firstn_app, Lr. replace (n - length rs) with 0 by lia. cbn [firstn]. rewrite !app_nil_r. split; [exact R1|]. split; [rewrite E; symmetry; apply app_assoc|]. split; [|lia].
      intros _. destruct (Nat.eq_dec n (length l)) as [Z|Z]; [exact (proj1 (K2 Z))|apply K1; lia].
Qed.

(** ** The two histories *)
Section Two.
Variables (y : system) (s1 s2 : list (sconn * list sconn)) (w1 w2 : world).
Hypothesis (F1 : Faithful y s1 w1) (F2 : Faithful y s2 w2).
Lemma faithful_taken s w i q s' w' : Faithful y s w -> Faithful y s' w' -> nth_error (s_log (w_srv w)) i = Some (Took q) -> nth_error (s_log (w_srv w')) i = Some (Took q).
Proof.
  intros (A & _ & B) (A' & _ & B') T. pose proof A as (_ & R & _). destruct (taken_some _ _ (RefRelayConform.rr_exec _ _ _ R)) as (n & Tb).
  destruct (stands_joined _ _ _ A) as (J & _), (stands_joined _ _ _ A') as (J' & _).
  destruct (proj2 (rr_front _ _ _ B' _ Tb i) (proj1 (rr_front _ _ _ B _ Tb i) (ex_intro _ _ T))) as (q' & T').
  pose proof (taken_exact _ _ _ _ _ _ J T) as Q. rewrite (taken_exact _ _ _ _ _ _ J' T') in Q. congruence.
Qed.
(** The proxy has read the same requests (RS25), *)
Theorem same_requests i q : nth_error (s_log (w_srv w1)) i = Some (Took q) <-> nth_error (s_log (w_srv w2)) i = Some (Took q).
Proof. split; eapply faithful_taken; eassumption. Qed.
(** and so has each origin server; *)
Theorem same_read c h k a pa b pb q : nth_error (y_desks y) c = Some (h, k) -> nth_error s1 c = Some (a, pa) -> nth_error s2 c = Some (b, pb) ->
  (nth_error (s_log a) 0 = Some (Took q) <-> nth_error (s_log b) 0 = Some (Took q)).
Proof.
  intros N A B. destruct F1 as (_ & _ & R1), F2 as (_ & _ & R2). rewrite (proj1 (rr_origin _ _ _ R1 _ _ _ _ _ N A q)), (proj1 (rr_origin _ _ _ R2 _ _ _ _ _ N B q)). reflexivity.
Qed.
(** each connection upstream is for the same request, with the same octets
    both ways; *)
Theorem same_wires : wires_of w1 = wires_of w2.
Proof. destruct F1 as ((_ & R1 & _) & _), F2 as ((_ & R2 & _) & _). now rewrite (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R1)), (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R2)). Qed.
Lemma same_numbers c i k : nth_error (w_ups w1) c = Some (i, k) -> exists k', nth_error (w_ups w2) c = Some (i, k') /\ c_out k' = c_out k /\ c_all k' = c_all k /\ c_end k' = c_end k.
Proof.
  intros N. pose proof (f_equal d_ups same_wires) as E. cbn [wires_of d_ups] in E. pose proof (f_equal (fun l => nth_error l c) E) as X. cbv beta in X. rewrite !nth_error_map, N in X. cbn [option_map] in X.
  destruct (nth_error (w_ups w2) c) as [[i' k']|]; [|discriminate X]. unfold wire_of in X. cbn [option_map fst snd] in X. injection X as -> A B C. exists k'. auto.
Qed.
(** the same connections are closed (RS27); *)
Theorem same_closed c i i' k k' : nth_error (w_ups w1) c = Some (i, k) -> nth_error (w_ups w2) c = Some (i', k') -> closed_down k = closed_down k'.
Proof.
  intros N N'. destruct F1 as ((_ & R1 & _) & _), F2 as ((_ & R2 & _) & _). destruct (RefRelayConform.rr_same _ _ _ R1) as [T1 W1 _], (RefRelayConform.rr_same _ _ _ R2) as [T2 W2 _].
  assert (E : c_mode k = MClosed <-> c_mode k' = MClosed).
  { split; intros M; [exact (released_closed _ _ _ _ _ _ T2 W2 (RSFate.closed_released _ _ _ _ _ _ T1 W1 N M) N')|exact (released_closed _ _ _ _ _ _ T1 W1 (RSFate.closed_released _ _ _ _ _ _ T2 W2 N' M) N)]. }
  unfold closed_down. destruct (c_mode k), (c_mode k'); try reflexivity; exfalso; first [discriminate (proj1 E eq_refl)|discriminate (proj2 E eq_refl)].
Qed.

(** ** The responses *)
Lemma texts s w : Faithful y s w -> exists l k u, l = firstn (s_done (w_srv w)) (s_log (w_srv w)) /\ s_out (w_srv w) ++ s_left (w_srv w) = u ++ pre_text (s_pre (w_srv w)) /\ Replies l (s_said (w_srv w)) u k /\
  (s_pre (w_srv w) <> [] -> k = CKeep) /\ s_done (w_srv w) = length (s_log (w_srv w)).
Proof.
  intros (S & _ & _). pose proof S as (_ & R & _). destruct (stands_joined _ _ _ S) as (J & _). destruct (conn_ends _ _ _ _ J) as (_ & Sr & _). pose proof (run_inv _ _ _ (fresh_inv _) Sr) as [_ D (k & u & U & P & K) _ _].
  exists (firstn (s_done (w_srv w)) (s_log (w_srv w))), k, u. split; [reflexivity|]. split; [exact U|]. split; [exact P|]. split; [auto|].
  pose proof (all_said _ (RefRelayConform.rr_exchanges _ _ _ R)) as L. pose proof (RSSeat.replies_length _ _ _ _ P) as L1. rewrite length_firstn in L1. lia.
Qed.
(** To each request that the proxy has read whole it has given the same
    responses. *)
Theorem same_responses i q : nth_error (s_log (w_srv w1)) i = Some (Took q) -> exists g, nth_error (s_said (w_srv w1)) i = Some g /\ nth_error (s_said (w_srv w2)) i = Some g.
Proof.
  intros T1. pose proof (faithful_taken _ _ _ _ _ _ F1 F2 T1) as T2.
  destruct (texts _ _ F1) as (l1 & k1 & u1 & El1 & U1 & P1 & K1 & D1), (texts _ _ F2) as (l2 & k2 & u2 & El2 & U2 & P2 & K2 & D2). rewrite D1, firstn_all in El1. rewrite D2, firstn_all in El2. subst l1 l2.
  destruct (replies_first _ _ _ _ P1 (S i) (nth_lt _ _ _ T1)) as (a1 & b1 & c1 & R1 & E1 & C1 & Z1), (replies_first _ _ _ _ P2 (S i) (nth_lt _ _ _ T2)) as (a2 & b2 & c2 & R2 & E2 & C2 & Z2).
  assert (Up : forall j q0, nth_error (s_log (w_srv w1)) j = Some (Took q0) <-> nth_error (s_log (w_srv w2)) j = Some (Took q0)) by (intros; apply same_requests).
  assert (Bl : forall j, j <= i -> exists q0, nth_error (s_log (w_srv w1)) j = Some (Took q0)).
  { intros j L. destruct F1 as ((_ & R & _) & _ & B). destruct (taken_some _ _ (RefRelayConform.rr_exec _ _ _ R)) as (n & Tb). apply (rr_front _ _ _ B _ Tb). pose proof (proj1 (rr_front _ _ _ B _ Tb i) (ex_intro _ _ T1)). lia. }
  assert (El : firstn (S i) (s_log (w_srv w1)) = firstn (S i) (s_log (w_srv w2))).
  { apply nth_error_ext. intros j. rewrite !nth_error_firstn. destruct (Nat.ltb_spec j (S i)); [|reflexivity]. destruct (Bl j ltac:(lia)) as (q0 & Q). rewrite Q. symmetry. now apply Up. }
  assert (At : RefWalk.all_taken (firstn (S i) (s_log (w_srv w1)))).
  { apply Forall_forall. intros a I. apply In_nth_error in I as (j & N). rewrite nth_error_firstn in N. destruct (Nat.ltb_spec j (S i)); [|discriminate N]. destruct (Bl j ltac:(lia)) as (q0 & Q). rewrite Q in N. injection N as <-. eauto. }
  assert (Tx : s_out (w_srv w1) ++ s_left (w_srv w1) = s_out (w_srv w2) ++ s_left (w_srv w2)).
  { pose proof (f_equal d_sent same_wires) as X. cbn [wires_of d_sent] in X. rewrite X. destruct F1 as ((_ & Ra & _) & _), F2 as ((_ & Rb & _) & _). now rewrite (co_left _ _ _ (RefRelayConform.rr_same _ _ _ Ra)), (co_left _ _ _ (RefRelayConform.rr_same _ _ _ Rb)). }
  rewrite U1, U2, E1, E2, <- !app_assoc in Tx. rewrite <- El in R2.
  assert (Cl : forall (l : list entry) (p : list (response * bytes)) (c k : conn) b, S i <= length l -> (S i < length l -> c = CKeep) -> (S i = length l -> c = k /\ b = []) -> (p <> [] -> k = CKeep) -> c = CClose -> b ++ pre_text p = []).
  { intros l p c k b L A B C E. destruct (Nat.eq_dec (S i) (length l)) as [Q|Q]; [|specialize (A ltac:(lia)); congruence]. destruct (B Q) as [-> ->]. destruct p; [reflexivity|]. specialize (C ltac:(discriminate)). congruence. }
  destruct (replies_one _ At _ _ _ _ _ _ _ _ R1 R2 Tx (Cl _ _ _ _ _ (nth_lt _ _ _ T1) C1 Z1 K1) (Cl _ _ _ _ _ (nth_lt _ _ _ T2) C2 Z2 K2)) as [Eg _].
  pose proof (RSSeat.replies_length _ _ _ _ P1) as L1. pose proof (nth_lt _ _ _ T1) as Li.
  destruct (nth_error (s_said (w_srv w1)) i) as [g|] eqn:G; [|apply nth_error_None in G; lia]. exists g. split; [reflexivity|].
  pose proof (f_equal (fun l => nth_error l i) Eg) as X. cbv beta in X. rewrite !nth_error_firstn, G in X. rewrite (proj2 (Nat.ltb_lt i (S i))) in X by lia. now symmetry.
Qed.
(** Each of them is from the same connection upstream, or is the proxy's
    own (RS26). *)
Theorem same_sources i q h r : nth_error (s_log (w_srv w1)) i = Some (Took q) -> said_at (w_srv w1) i h r -> said_at (w_srv w2) i h r /\ w_org w1 i h = w_org w2 i h.
Proof.
  intros T Sd. destruct (same_responses _ _ T) as (g & G1 & G2).
  assert (V : forall s, nth_error (s_said s) i = Some g -> nth_error (vgroups s) i = Some g) by (intros s G; unfold vgroups; rewrite nth_error_app1; [exact G|exact (nth_lt _ _ _ G)]).
  assert (Sd2 : said_at (w_srv w2) i h r) by (destruct Sd as (g' & G & H); rewrite (V _ G1) in G; injection G as <-; exists g; split; [exact (V _ G2)|exact H]). split; [exact Sd2|].
  pose proof F1 as (A1 & _ & _). pose proof F2 as (A2 & _ & _). destruct (stands_joined _ _ _ A1) as (_ & _ & Up1), (stands_joined _ _ _ A2) as (_ & _ & Up2).
  assert (Lk1 : RefRelay.Linked w1) by (destruct A1 as (_ & R & _); exact (relays_linked _ (RefRelayConform.rr_world _ _ _ R))). assert (Lk2 : RefRelay.Linked w2) by (destruct A2 as (_ & R & _); exact (relays_linked _ (RefRelayConform.rr_world _ _ _ R))).
  pose proof (lk_replies _ Lk1 _ _ _ Sd) as Y1. pose proof (lk_replies _ Lk2 _ _ _ Sd2) as Y2.
  destruct (w_org w1 i h) as [[c1 n1]|], (w_org w2 i h) as [[c2 n2]|]; [| | |reflexivity].
  - destruct Y1 as (k1 & ? & ? & ? & N1 & _ & _ & G & _), Y2 as (k2 & ? & ? & ? & N2 & _ & _ & G' & _). destruct (same_numbers _ _ _ N1) as (k1' & N1' & _).
    assert (E : c1 = c2). { apply (proj1 (NoDup_nth_error _) (lk_once _ Lk2)); [rewrite length_map; exact (nth_lt _ _ _ N1')|]. now rewrite !nth_error_map, N1', N2. }
    assert (Z : forall k0 (r0 : nat * response) n, (c_got k0 = [] \/ exists r1, c_got k0 = [(0, r1)] /\ interim (rsp_status r1) = false) -> nth_error (c_got k0) n = Some r0 -> n = 0) by (intros k0 r0 n [E0|(r1 & E0 & _)] X; rewrite E0 in X; destruct n as [|[|n]]; try discriminate X; reflexivity).
    destruct (Up1 _ _ _ N1) as (_ & _ & X1), (Up2 _ _ _ N2) as (_ & _ & X2). rewrite E, (Z _ _ _ X1 G), (Z _ _ _ X2 G'). reflexivity.
  - destruct Y1 as (? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Pa & _). destruct (RSFate.own_or_passed _ _ _ Y2 Pa).
  - destruct Y2 as (? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Pa & _). destruct (RSFate.own_or_passed _ _ _ Y1 Pa).
Qed.
End Two.
