(** What became of every connection that the REF proxy opened (RS15).

    HF's relation leaves open what is on record as read when the program
    gives up an upstream connection: the machine may close without reading.
    The program has read, though.  It declines a response that it cannot
    use, and answers in its place.  Here the execution of the closed system
    is run once more with that reading on the record ([joint_kept]).  The
    states are states of the same relation, with the same octets on every
    connection.

    [Kept]: of every upstream connection that the program is through with,
    one of three things is so.  A final response was read there and passed
    on; or a final response was read, the program's rule declines it, and
    the program answered 502 in its place; or no final response could be
    read there at all, and the program answered 502.  There is no fourth: no
    final response is read and then lost sight of. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RefLife RefOutbound RefTransport HFProxy HFRoles HFConn HFExpectConn HFInterleave RefProxy RefRelaySession RefRelay RefRelayJoint.
From FvHttp Require RefWalk RefVerdict Mono HFLimits RefCore RSTwo.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Whose a response is can be told from it *)
Local Abbreviation declined := RSTwo.declined.
Lemma passed_via m u r : passed_as m u r -> field_values s_via_n (rsp_fields r) <> [].
Proof.
  intros (a & last & R & _ & ->). unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _ && _ && _); [|discriminate R]. injection R as <-.
  match goal with |- field_values _ (rsp_fields (relayed_as last ?a)) <> _ => assert (F : field_values s_via_n (rsp_fields a) <> []) end.
  { unfold rfwd. cbn [rsp_fields]. unfold rfwd_fields. rewrite !field_values_app. intros X. apply app_eq_nil in X as [_ X]. apply app_eq_nil in X as [X _]. discriminate X. }
  unfold relayed_as. destruct (last && _); [|exact F]. now rewrite closing_values by discriminate.
Qed.
Lemma own_via r : own_answer r -> field_values s_via_n (rsp_fields r) = [].
Proof. intros [(m & st & _ & ->)|(st & I & ->)]; [reflexivity|]. cbn [In] in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I. Qed.
Theorem own_or_passed m u r : own_answer r -> ~ passed_as m u r.
Proof. intros O P. exact (passed_via _ _ _ P (own_via _ O)). Qed.
Lemma passed_same m u d : passed_as m u d -> rsp_status d = rsp_status u.
Proof. intros (a & last & Ra & _ & ->). unfold relay_resp in Ra. cbn [gateway px_clock px_name] in Ra. destruct (_ && _ && _ && _); [|discriminate Ra]. injection Ra as <-. unfold relayed_as. now destruct (last && _). Qed.

(** ** The three ways a connection ends *)
(** The program's 502 for request number [i], which was read whole. *)
Definition stood_in w i := exists h q, said_at (w_srv w) i h (reject_response (req_method q) 502) /\ w_org w i h = None /\ nth_error (s_log (w_srv w)) i = Some (Took q).
(** With what the program gave up on request [i]: it had [c_in k] left to
    read, the connection stood at [e], and its own rule ([proxy_out]) said
    that nothing could be passed on.  [e] is the end as it was at that
    moment.  The record of the connection has the same end now, unless the
    connection was open then: HF lets the end of a closed connection still
    be put on record. *)
Definition decided_on w i k e := (e = EOpen \/ c_end k = e) /\ exists q last, nth_error (s_log (w_srv w)) i = Some (Took q) /\ proxy_out q last e (c_in k) = FailedUp.
Inductive over_with w c i k : Prop :=
| OW_passed pre u h r : c_got k = pre ++ [(0,u)] -> interim (rsp_status u) = false -> said_at (w_srv w) i h r -> w_org w i h = Some (c, length pre) -> over_with w c i k
| OW_replaced pre u q' : c_sent k = [q'] -> c_got k = pre ++ [(0,u)] -> 200 <= rsp_status u -> declined (req_method q') u = true -> stood_in w i -> over_with w c i k
| OW_nothing q' e : c_sent k = [q'] -> decided_on w i k e -> Forall (fun p => fst p = 0 /\ interim (rsp_status (snd p)) = true) (c_got k) ->
    (forall u z kk, client_says RoleProxy e (req_method q') (c_in k) = CRead u z kk -> rsp_status u < 200) -> stood_in w i -> over_with w c i k.
Definition Kept w := forall c i k, nth_error (w_ups w) c = Some (i,k) -> c_mode k = MClosed -> over_with w c i k.

(** ** What an execution keeps *)
Lemma closed_still c k k' : KStep c k k' -> c_mode k = MClosed -> c_mode k' = MClosed /\ c_got k' = c_got k /\ c_sent k' = c_sent k /\ c_in k' = c_in k /\ (c_end k = EOpen \/ c_end k' = c_end k).
Proof.
  intros S M. destruct S; try (match goal with R : reads _ |- _ => destruct R; congruence end); try congruence; cbn; auto 12.
Qed.
Theorem reaches_keeps w w' : reaches w w' ->
  (forall i h r, said_at (w_srv w) i h r -> said_at (w_srv w') i h r /\ w_org w' i h = w_org w i h) /\
  (forall i a, nth_error (s_log (w_srv w)) i = Some a -> nth_error (s_log (w_srv w')) i = Some a) /\
  (forall c i k, nth_error (w_ups w) c = Some (i,k) -> c_mode k = MClosed ->
     exists k', nth_error (w_ups w') c = Some (i,k') /\ c_mode k' = MClosed /\ c_got k' = c_got k /\ c_sent k' = c_sent k /\ c_in k' = c_in k /\ (c_end k = EOpen \/ c_end k' = c_end k)).
Proof.
  induction 1 as [|w1 s' org R (A & L & B) S Ca E Sn Lk|w1 j R (A & L & B) Lk|w1 l j k0 k1 m R (A & L & B) E S Lk]; cbn [w_srv w_ups w_org] in *.
  - split; [auto|]. split; [auto|]. intros c i k N M. exists k. auto 8.
  - split; [|split; [|exact B]].
    + intros i h r Sd. destruct (A _ _ _ Sd) as [Sd1 O]. destruct (E _ _ _ Sd1) as [Sd2 O2]. split; [exact Sd2|congruence].
    + intros i a N. specialize (L _ _ N). destruct (HFLimits.sstep_log _ _ _ S) as [->|(b & ->)]; [exact L|]. rewrite nth_error_app1; [exact L|]. exact (nth_lt _ _ _ L).
  - split; [exact A|]. split; [exact L|]. intros c i k N M. destruct (B _ _ _ N M) as (k' & N' & X). exists k'. split; [|exact X]. rewrite nth_error_app1; [exact N'|exact (nth_lt _ _ _ N')].
  - split; [exact A|]. split; [exact L|]. intros c i k N M. destruct (B _ _ _ N M) as (k' & N' & M' & G & Sk & Ik & Ek). rewrite E in N'.
    destruct (nth_swap _ _ (j,k1) _ _ _ N') as [[-> D]|[_ N2]]; [|exists k'; auto 12]. injection D as -> ->. destruct (closed_still _ _ _ S M') as (M2 & G2 & S2 & I2 & E2).
    exists k1. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|]. split; [exact M2|]. do 3 (split; [congruence|]). destruct E2, Ek; try (left; congruence); right; congruence.
Qed.
Lemma stood_still w w' i : reaches w w' -> stood_in w i -> stood_in w' i.
Proof.
  intros R (h & q & S & O & T). destruct (reaches_keeps _ _ R) as (A & L & _). destruct (A _ _ _ S) as [S' O']. exists h, q. split; [exact S'|]. split; [congruence|exact (L _ _ T)].
Qed.
Lemma over_still w w' c i k k' : reaches w w' -> c_got k' = c_got k -> c_sent k' = c_sent k -> c_in k' = c_in k -> (c_end k = EOpen \/ c_end k' = c_end k) -> over_with w c i k -> over_with w' c i k'.
Proof.
  intros R G S I En [pre u h r E F Sd O|pre u q' Sk E F D St|q' e Sk (Ee & q & la & Tk & Po) E F St].
  - destruct (proj1 (reaches_keeps _ _ R) _ _ _ Sd) as [Sd' O']. eapply OW_passed; [rewrite G; exact E|exact F|exact Sd'|congruence].
  - eapply OW_replaced; [rewrite S; exact Sk|rewrite G; exact E|exact F|exact D|exact (stood_still _ _ _ R St)].
  - eapply OW_nothing; [rewrite S; exact Sk| |rewrite G; exact E|rewrite I; exact F|exact (stood_still _ _ _ R St)].
    split; [destruct Ee as [Ee|Ee]; [now left|destruct En as [En|En]; [left|right]; congruence]|]. exists q, la. split; [exact (proj1 (proj2 (reaches_keeps _ _ R)) _ _ Tk)|now rewrite I].
Qed.
Lemma tracks_count r w W : wires_of w = shown (r_phase r) W -> length (w_ups w) = length (d_ups (shown (r_phase r) W)).
Proof. intros <-. unfold wires_of. cbn [d_ups]. now rewrite length_map. Qed.
(** The connections that are closed are those that the program is through with. *)
Lemma closed_released r w W c i k : tracks r w -> wires_of w = shown (r_phase r) W -> nth_error (w_ups w) c = Some (i,k) -> c_mode k = MClosed -> released r W c.
Proof.
  intros T E N M. pose proof (tracks_count _ _ _ E) as Len. pose proof (nth_lt _ _ _ N) as Lt.
  destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp F Md Fi|r w Hp B Hl Hw Cl]; unfold released; cbn [w_ups r_phase] in *.
  - cbn [shown] in Len. lia.
  - assert (L : c < length ups).
    { destruct (Nat.lt_ge_cases c (length ups)) as [L|L]; [exact L|]. rewrite nth_error_app2 in N by exact L. destruct (c - length ups) as [|[|?]]; try discriminate N. injection N as <- <-. cbn [c_mode] in M. destruct Md; congruence. }
    rewrite length_app in Len. cbn [length] in Len. destruct Fi as [([->| ->] & _)|[-> _]]; cbn [shown open_up d_ups] in *; rewrite ?length_app in Len; cbn [length] in Len; lia.
  - rewrite Hp in *. cbn [shown] in Len. lia.
Qed.
(** Nothing is given up in a step that ends no connection. *)
Lemma kept_on r w W r' w' W' : tracks r w -> wires_of w = shown (r_phase r) W -> Kept w -> reaches w w' -> tracks r' w' -> wires_of w' = shown (r_phase r') W' ->
  (forall c, released r' W' c -> released r W c) -> Kept w'.
Proof.
  intros T E K R T' E' H c i k N M. pose proof (H _ (closed_released _ _ _ _ _ _ T' E' N M)) as Rl.
  assert (Lc : c < length (w_ups w)).
  { rewrite (tracks_count _ _ _ E). unfold released in Rl. destruct (r_phase r); cbn [shown open_up d_ups]; rewrite ?length_app; lia. }
  destruct (nth_error (w_ups w) c) as [[j k0]|] eqn:N0; [|apply nth_error_None in N0; lia]. pose proof (released_closed _ _ _ _ _ _ T E Rl N0) as M0.
  destruct (proj2 (proj2 (reaches_keeps _ _ R)) _ _ _ N0 M0) as (k1 & N1 & _ & G & S & I & En). rewrite N in N1. injection N1 as -> ->. exact (over_still _ _ _ _ _ _ R G S I En (K _ _ _ N0 M0)).
Qed.

(** ** A connection given up *)
Section Ends.
Variables (from : world) (Ok0 : Linked from).
Local Abbreviation relays := (reaches from).
Lemma busy_ends x e a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb :
  let r := mkRelay x e [] (Hearing q tail last ue ux) in let k := mkCconn all ux ue [b] [b] got v left m in
  let w := mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k)]) org in
  length g = length l -> past_ok (eq q) (length l) past -> numbered l ups ->
  Req lenient_req x q tail c -> last = px_close q c -> good_pre (req_method q) pre -> forwarded_as q b ->
  m = MSend \/ m = MQuiet -> (left = [] \/ got = [] /\ ux = [] /\ ue = ELost) ->
  Story HFIngressRun.Open a x l g ups -> proxy_in e x = Forward q u0 tail last -> ReqOctets strict u0 b cb -> v ++ left = u0 -> passed q got pre -> relays w ->
  fst (relay_next r) = Release ->
  exists w' k1, relays w' /\ tracks (snd (relay_next r)) w' /\ (forall W, wires_of w = shown (r_phase r) W -> wires_of w' = shown (r_phase (snd (relay_next r))) W) /\
    w_ups w' = ups ++ [(length l,k1)] /\ s_log (w_srv w') = l ++ [Took q] /\ over_with w' (length ups) (length l) k1.
Proof.
  intros r k w Lg P B Rq El Gp F Md Lf Sy Fw0 U0 Vl Ps R Rel.
  revert Rel. unfold relay_next. cbn [r r_out r_phase r_dend r_down].
  assert (Mb : req_method b = req_method q) by exact (fq_method _ _ _ _ (proj1 F)).
  assert (Lu : length ups = length l) by exact (proj1 (proj1 B)).
  destruct (forward_parts _ _ _ _ _ _ Fw0) as (cr & Rd0 & Lq & Fo).
  assert (Close : forall k0, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k0)]) org) -> c_sent k0 = [b] ->
    exists k1, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k1)]) org) /\ c_sent k1 = [b] /\ c_got k1 = c_got k0 /\ c_in k1 = c_in k0 /\ c_mode k1 = MClosed /\ forall n, wire_of (n,k1) = wire_of (n,k0)).
  { intros k0 R0 Sk. eexists. split; [eapply up_same; [exact Ok0|exact R0|apply K_close|reflexivity|exists []; symmetry; apply app_nil_r|exact (fun H => H)]|]. auto. }
  assert (Rd : reads k) by exact Md.
  assert (Hd : forall r0 z kc wt md, ClientSays RoleProxy ue (req_method b) ux (CRead r0 z kc) -> spoke k -> spoke (mkCconn all z ue [b] wt (got ++ [(0,r0)]) v left md)).
  { intros r0 z kc wt md Cs H q' [= <-]. cbn [c_got c_all c_in c_end]. rewrite map_app. eapply HE_next; [apply (H b eq_refl)|exact Cs]. }
  (* the last response: where it stands and whose it is *)
  assert (Last : forall s' past' k1 org' r0 z, relays (mkWorld s' past' (ups ++ [(length l,k1)]) org') -> s_log s' = l ++ [Took q] -> vgroups s' = (g ++ [map fst pre ++ [r0]]) ++ z ->
    let W := mkWorld s' past' (ups ++ [(length l,k1)]) org' in said_at (w_srv W) (length l) (length pre) r0 /\ nth_error (s_log (w_srv W)) (length l) = Some (Took q)).
  { intros s' past' k1 org' r0 z _ Ls Vs W. cbn [W w_srv]. split.
    - exists (map fst pre ++ [r0]). rewrite Vs, <- app_assoc, <- Lg, nth_error_app2, Nat.sub_diag by reflexivity. split; [reflexivity|]. rewrite nth_error_app2, length_map, Nat.sub_diag by (now rewrite length_map). reflexivity.
    - rewrite Ls, nth_error_app2, Nat.sub_diag by reflexivity. reflexivity. }
  destruct (proxy_out q last ue ux) as [| |wire z again] eqn:E; [discriminate| |].
  - (* the program answers itself *)
    intros _. cbn [snd].
    (* what it read, if it read a final response *)
    assert (Rx : exists k0, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k0)]) org) /\ c_sent k0 = [b] /\ (forall n, wire_of (n,k0) = wire_of (n,k)) /\ incl got (c_got k0) /\
      ((exists u, c_got k0 = got ++ [(0,u)] /\ 200 <= rsp_status u /\ declined (req_method b) u = true) \/
       (c_got k0 = got /\ c_in k0 = ux /\ forall u z kk, client_says RoleProxy ue (req_method b) ux = CRead u z kk -> rsp_status u < 200))).
    { destruct (client_says RoleProxy ue (req_method b) ux) as [u z kk| | | |] eqn:Cv.
      2-5: exists k; split; [exact R|]; split; [reflexivity|]; split; [reflexivity|]; split; [apply incl_refl|]; right; split; [reflexivity|]; split; [reflexivity|]; discriminate.
      destruct (Nat.lt_ge_cases (rsp_status u) 200) as [Lo|Hi].
      { exists k. split; [exact R|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply incl_refl|]. right. split; [reflexivity|]. split; [reflexivity|]. intros ? ? ? [= <- _ _]. exact Lo. }
      pose proof (client_says_ok RoleProxy ue (req_method b) ux) as Cs. rewrite Cv in Cs.
      assert (Ff : is_final b u = true) by (unfold is_final, interim_up, interim; rewrite (proj2 (Nat.ltb_ge _ _) Hi), (proj2 (Nat.eqb_neq (rsp_status u) 101)) by lia; now rewrite !andb_false_r).
      pose proof (K_final upc k b [] u z kk Rd eq_refl Cs Ff) as K. cbn [k c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode] in K. change (c_owner k) with 0 in K.
      eexists. split; [exact (up_same _ Ok0 _ _ _ _ _ _ _ R K eq_refl (ex_intro _ _ eq_refl) (Hd _ _ _ _ _ Cs))|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply incl_appl, incl_refl|]. left. exists u. split; [reflexivity|]. split; [exact Hi|].
      revert E. unfold proxy_out. cbv zeta. rewrite <- Mb, Cv. unfold declined. destruct (unusable (req_method b) u); [reflexivity|]. destruct (relay_resp gateway (req_method b) u); [destruct (interim _); discriminate|reflexivity]. }
    destruct Rx as (k0 & R0 & Sk0 & W0 & In0 & Got). destruct (Close k0 R0 Sk0) as (k1 & R1 & Sk & Gk & Ik & Mk & Wk).
    destruct (answer_taken _ Ok0 a x e l g o past (ups ++ [(length l,k1)]) org Lg (proj2 (proj1 B)) (busy a x e l g o [] q pre) q tail c pre
      (reject_response (req_method q) 502) (rser (reject_response (req_method q) 502)) true None R1)
        as (past' & org' & R' & _); try assumption; try reflexivity.
    + right. auto.
    + discriminate.
    + exact (proj1 (proxy_error_wire _ 502 ltac:(cbn; auto))).
    + discriminate.
    + intros s' past' _ _ _. left. exists (req_method q), 502. split; [cbn; auto 6|reflexivity].
    + assert (Wk1 : forall n, wire_of (n,k1) = wire_of (n,k)) by (intros n; rewrite Wk; apply W0).
      eexists. exists k1. split; [exact R'|]. split; [apply TK_over; cbn; auto; [exact (proj2 (opened_more l q ups k1 B Mk))|]|split; [wiredk Wk1|split; [reflexivity|split; [reflexivity|]]]].
      { apply CL_whole. injection (Wk1 0) as Ko _ _.
        apply (story_forwarded e a x l g ups q tail cr b u0 cb v left got pre (reject_response (req_method q) 502) true k1); try assumption; try exact (proj1 F); try reflexivity.
        - intros N. destruct Lf as [Lf|(Z & _)]; [exact Lf|contradiction].
        - now rewrite Gk.
        - cbn. lia.
        - discriminate. }
      cbn [app] in R'. destruct (Last _ _ _ _ _ [] R' eq_refl eq_refl) as [Sd Tk].
      assert (St : stood_in (mkWorld (mkSconn a tail e (l ++ [Took q]) Halted true (S (length l)) (g ++ [map fst pre ++ [reject_response (req_method q) 502]]) o (rser (reject_response (req_method q) 502)) WLast []) past' (ups ++ [(length l,k1)]) org') (length l)).
      { exists (length pre), q. split; [exact Sd|]. split; [|exact Tk]. pose proof (lk_replies _ (reaches_linked _ Ok0 _ R') _ _ _ Sd) as Y. cbn [w_org] in *. destruct (org' (length l) (length pre)) as [[c1 n1]|]; [|reflexivity].
        exfalso. destruct Y as (? & ? & ? & ? & _ & _ & _ & _ & _ & _ & Pa & _). refine (own_or_passed _ _ _ _ Pa). left. exists (req_method q), 502. split; [cbn; auto 6|reflexivity]. }
      destruct Got as [(u & Eg & Hi & De)|(Eg & Ei & No)].
      * eapply OW_replaced; [exact Sk|rewrite Gk; exact Eg|exact Hi|exact De|exact St].
      * eapply (OW_nothing _ _ _ _ b ue); [exact Sk| |rewrite Gk, Eg; exact (proj1 Ps)|rewrite Ik, Ei; exact No|exact St].
        split; [right; injection (Wk1 0) as _ _ X; exact X|]. exists q, last. split; [exact Tk|]. rewrite Ik, Ei. exact E.
  - destruct again; [discriminate|]. intros _. cbn [snd].
    destruct (proxy_back _ _ _ _ _ _ _ E) as (r0 & a0 & kc & c0 & Hr & Fw & _ & Es & Ea & Oc & Ew & Sc & Ec & Cs & Un & Rg & Pa).
    rewrite <- Mb in Cs.
    assert (Lz : left = []).
    { destruct Lf as [Lf|(_ & -> & ->)]; [exact Lf|exfalso]. inversion Cs as [? ? ? R9| | | | |]. subst. inversion R9. subst. match goal with H : RHead _ [] _ _ _ _ _ |- _ => inversion H end. discriminate. }
    assert (N101 : rsp_status r0 <> 101).
    { intros I. unfold unusable, tunnel in Un. rewrite I in Un. cbn in Un. rewrite orb_true_r in Un. discriminate. }
    assert (Pas : passed_as (req_method q) r0 a0) by (destruct Pa as (a1 & Ra & ->); exists a1,last; auto).
    assert (Src : forall k1 s' past', c_sent k1 = [b] -> c_got k1 = got ++ [(0,r0)] ->
      seen (mkWorld s' past' (ups ++ [(length l,k1)]) org) (length l) q -> whole_for s' (length l) q a0 ->
      sourced s' (ups ++ [(length l,k1)]) org past' (length l) (Some (length ups,length got)) a0).
    { intros k1 s' past' Sk Gk Sn Wh. exists k1,q,b,r0. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
      split; [exact Sn|]. split; [exact Sk|]. split; [rewrite Gk, nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|]. split; [exact Fw|]. split; [exact F|]. split; [exact Pas|exact Wh]. }
    symmetry in Ea. assert (Ff : is_final b r0 = true) by (apply final_interim; [exact Ea|intros X; contradiction]).
    pose proof (K_final upc k b [] r0 z kc Rd eq_refl Cs Ff) as K.
    cbn [k c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode] in K. change (c_owner k) with 0 in K.
    pose proof (up_same _ Ok0 _ _ _ _ _ _ _ R K eq_refl (ex_intro _ _ eq_refl) (Hd _ _ _ _ _ Cs)) as R1.
    destruct (Close _ R1 eq_refl) as (k1 & R2 & Sk & Gk & _ & Mk & Wk). cbn [c_got] in Gk.
    cbn [andb negb] in Sc, Ec, Ew. rewrite andb_true_r in Sc, Ec. subst c0 wire.
    destruct (answer_taken _ Ok0 a x e l g o past (ups ++ [(length l,k1)]) org Lg (proj2 (proj1 B)) (busy a x e l g o [] q pre) q tail c pre
      a0 (rser a0) last (Some (length ups,length got)) R2) as (past' & org' & R' & P'); try assumption.
    + right. auto.
    + intros L0. rewrite El in L0. unfold px_close in L0. apply orb_false_iff in L0 as [Lc Lv]. subst c. split; [reflexivity|].
      apply (kept_req_proxy _ _ _ Rq). apply Nat.eqb_neq in Lv. lia.
    + rewrite Es. exact Ea.
    + rewrite Es. exact N101.
    + intros s' past' _ Sn Lk. apply Src; auto. intros _. exact Lk.
    + injection (Wk 0) as Ko _ _.
      assert (Sn' : Story (if last then HFIngressRun.Ended else HFIngressRun.Open) a tail (l ++ [Took q]) (g ++ [map fst pre ++ [a0]]) (ups ++ [(length l,k1)])).
      { apply (story_forwarded e a x l g ups q tail cr b u0 cb v left got pre a0 last k1); try assumption; try exact (proj1 F); try reflexivity.
        - intros _. exact Lz.
        - rewrite Gk. apply incl_appl, incl_refl.
        - pose proof Ea as Ea1. unfold interim in Ea1. rewrite Es in *. destruct Rg as [G1 G2]. apply Nat.leb_le in G1 as G3. rewrite G3 in Ea1. apply Nat.eqb_neq in N101. rewrite N101 in Ea1.
          cbn [andb negb] in Ea1. rewrite andb_true_r in Ea1. apply Nat.ltb_ge in Ea1. lia.
        - intros ->. unfold px_close in Lq. symmetry in Lq. apply orb_false_iff in Lq as [Lc Lv]. subst cr. split; [reflexivity|].
          apply (kept_req_proxy _ _ _ (Mono.Req_mono _ _ (Mono.profile_le_lenient_req RefCore.reader eq_refl) _ _ _ _ (RefVerdict.read_req _ _ _ _ _ Rd0))). apply Nat.eqb_neq in Lv. lia. }
      eexists. exists k1. split; [exact R'|]. split; [|split; [destruct last; wiredk Wk|split; [reflexivity|split; [now destruct last|]]]].
      * destruct last.
        -- apply TK_over; cbn; auto; [exact (proj2 (opened_more l q ups k1 B Mk))|]. apply CL_whole. exact Sn'.
        -- apply TK_idle; [rewrite !length_app; cbn; lia|exact P'|exact (opened_more l q ups k1 B Mk)|exact Sn'].
      * assert (Sh : exists z0, vgroups (if last then mkSconn a tail e (l ++ [Took q]) Halted true (S (length l)) (g ++ [map fst pre ++ [a0]]) o (rser a0) WLast []
            else idle a tail e (l ++ [Took q]) (g ++ [map fst pre ++ [a0]]) o (rser a0)) = (g ++ [map fst pre ++ [a0]]) ++ z0) by (exists []; destruct last; reflexivity).
        destruct Sh as (z0 & Sh). destruct (Last _ _ _ _ _ z0 R' ltac:(destruct last; reflexivity) Sh) as [Sd Tk].
        pose proof (lk_replies _ (reaches_linked _ Ok0 _ R') _ _ _ Sd) as Y. cbn [w_org w_ups] in Y.
        eapply (OW_passed _ _ _ _ got r0 (length pre) a0); [exact Gk|exact Ea|exact Sd|]. cbn [w_org].
        destruct (org' (length l) (length pre)) as [[c1 n1]|]; [|destruct (own_or_passed _ _ _ Y Pas)].
        destruct Y as (k2 & q2 & q3 & u2 & N2 & _ & _ & G2 & _ & _ & Pa2 & _).
        assert (Ec1 : c1 = length ups).
        { destruct (Nat.lt_ge_cases c1 (length ups)) as [L|L].
          - rewrite nth_error_app1 in N2 by exact L. destruct (proj2 B _ _ (nth_error_In _ _ N2)). lia.
          - rewrite nth_error_app2 in N2 by exact L. destruct (c1 - length ups) as [|[|?]] eqn:D; try discriminate N2. lia. }
        subst c1. rewrite nth_error_app2, Nat.sub_diag in N2 by reflexivity. injection N2 as <-. rewrite Gk in G2.
        destruct (Nat.lt_ge_cases n1 (length got)) as [L|L].
        -- exfalso. rewrite nth_error_app1 in G2 by exact L. pose proof (proj1 (Forall_forall _ _) (proj1 Ps) _ (nth_error_In _ _ G2)) as [_ X]. cbn [snd] in X. rewrite <- (passed_same _ _ _ Pa2), Es in X. congruence.
        -- rewrite nth_error_app2 in G2 by exact L. destruct (n1 - length got) as [|[|?]] eqn:D; try discriminate G2. do 2 f_equal. lia.
Qed.
End Ends.

(** ** What the program has read whole
    [taken_by t r n]: in the execution [t], up to the state [r], the
    program's own reader has given [n] whole requests.  It is counted where
    the program looks at what has come from its client, and from the
    execution alone. *)
Definition reads_now r := match r_out r, r_phase r with
  | [], Listening => match server_says RefCore.reader (r_dend r) (r_down r) with SRead _ _ _ => 1 | _ => 0 end
  | _, _ => 0 end.
Inductive taken_by : list event -> relay -> nat -> Prop :=
| TB_open : taken_by [] relay_open 0
| TB_next t r n : taken_by t r n -> taken_by t (snd (relay_next r)) (n + reads_now r)
| TB_did t r o ev n : taken_by t r n -> tells (fst (relay_next r)) o ev -> taken_by (t ++ [ev]) (relay_did r o) n.
(** The record says the same.  While the program goes on, each request that
    it has read has its connection upstream; when it has finished, those
    that it has read whole are on record as read, and no other. *)
Definition counted r w n := match r_phase r with
  | Finishing => forall i, (exists q, nth_error (s_log (w_srv w)) i = Some (Took q)) <-> i < n
  | _ => length (w_ups w) = n end.
Lemma count_all l m : RefWalk.all_taken l -> (forall q, m <> Took q) -> forall i, (exists q, nth_error l i = Some (Took q)) <-> i < length l.
Proof.
  intros A _ i. split; [intros (q & N); exact (nth_lt _ _ _ N)|]. intros L. destruct (nth_error l i) as [a|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (proj1 (Forall_forall _ _) A _ (nth_error_In _ _ N)) as (q & ->). eauto.
Qed.
Lemma count_refused l st m : RefWalk.all_taken l -> forall i, (exists q, nth_error (l ++ [Refused st m]) i = Some (Took q)) <-> i < length l.
Proof.
  intros A i. rewrite <- (count_all l (Refused st m) A ltac:(discriminate) i). split; intros (q & N); exists q.
  - destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [now rewrite nth_error_app1 in N|]. rewrite nth_error_app2 in N by exact L. destruct (i - length l) as [|[|?]]; discriminate N.
  - rewrite nth_error_app1; [exact N|exact (nth_lt _ _ _ N)].
Qed.
Lemma more_taken l q : RefWalk.all_taken l -> RefWalk.all_taken (l ++ [Took q]).
Proof. intros A. apply Forall_app. split; [exact A|]. repeat constructor. eauto. Qed.

(** The program finishes without a connection upstream. *)
Section Alone.
Variables (from : world) (Ok0 : Linked from).
Local Abbreviation relays := (reaches from).
Lemma idle_ends x e a l g o past ups org : let r := mkRelay x e [] Listening in let w := mkWorld (idle a x e l g o []) past ups org in
  length g = length l -> past_ok (fun _ => False) (length l) past -> numbered l ups -> Story HFIngressRun.Open a x l g ups -> relays w -> r_phase (snd (relay_next r)) = Finishing ->
  exists w', relays w' /\ tracks (snd (relay_next r)) w' /\ wires_of w' = wires_of w /\ forall i, (exists q, nth_error (s_log (w_srv w')) i = Some (Took q)) <-> i < length l + reads_now r.
Proof.
  intros r w Lg P B Sy R. unfold reads_now, relay_next, r. cbn [r_out r_phase r_dend r_down]. pose proof (proj2 (proj1 B)) as At.
  destruct (proxy_in e x) as [| |wire|q u tail last] eqn:E; [| | |cbn [snd r_phase]; discriminate].
  - assert (Nr : (match server_says RefCore.reader e x with SRead _ _ _ => 1 | _ => 0 end) = 0).
    { unfold proxy_in in E. destruct (server_says _ _ _) as [b y k|[st|]| |]; try reflexivity. destruct (expects_continue b); [discriminate E|]. destruct (eligible b); [|discriminate E]. destruct (relay_req _ _); discriminate E. }
    destruct (proxy_early x) as [wire|] eqn:Ea; cbn [snd r_phase]; [|discriminate]. intros _. rewrite Nr, Nat.add_0_r.
    destruct (early_cases _ _ Ea) as (q & st & H & St & Dc & Tf & ->).
    destruct (answer_early _ Ok0 a x e l g o past ups org Lg At q st R P H St Dc) as (w' & R' & L & W & Wi & Eu & Ea' & Ei & El & Eg & Ep).
    exists w'. split; [exact R'|]. split; [apply TK_over; cbn; auto; [rewrite Eu, El; exact (proj2 B)|rewrite Ea', Ei, El, Eg, Ep, Eu; now apply CL_early with (q := q)]|]. split; [exact Wi|].
    rewrite El. exact (count_all l (Refused 400 []) At ltac:(discriminate)).
  - assert (Nr : (match server_says RefCore.reader e x with SRead _ _ _ => 1 | _ => 0 end) = 0).
    { unfold proxy_in in E. destruct (server_says _ _ _) as [b y k|[st|]| |]; try reflexivity. destruct (expects_continue b); [discriminate E|]. destruct (eligible b); [|discriminate E]. destruct (relay_req _ _); discriminate E. }
    intros _. cbn [snd]. rewrite Nr, Nat.add_0_r.
    set (s' := mkSconn a x e l Halted false (length l) g o [] WShut []).
    assert (S : SStep hop (idle a x e l g o []) s') by (apply W_shut; discriminate).
    exists (mkWorld s' (idle a x e l g o [] :: past) ups org). split.
    + apply (down_quiet _ Ok0 _ s' past ups org R S (quiet_care (idle a x e l g o []) s' eq_refl eq_refl eq_refl (or_intror eq_refl))); [|reflexivity]. intros org' i p. now apply seen_same.
    + split; [apply TK_over; cbn; auto; [exact (proj2 B)|now apply CL_end]|]. split; [reflexivity|]. exact (count_all l (Refused 400 []) At ltac:(discriminate)).
  - intros _. cbn [snd]. destruct (local_cases _ _ _ E) as [(q & z & c & st & Rq & St & Es & Nf & X4 & X5 & ->)|(st & Rf & ->)].
    + rewrite Es. destruct (answer_taken _ Ok0 a x e l g o past ups org Lg At (idle a x e l g o []) q z c [] (reject_response (req_method q) st) (rser (reject_response (req_method q) st)) true None R)
        as (past' & org' & R' & _); try assumption; try reflexivity.
      * left. auto.
      * discriminate.
      * constructor.
      * exact (proj1 (proxy_error_wire _ _ St)).
      * destruct St as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
      * destruct St as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
      * intros s' past' _ _ _. left. eauto.
      * eexists. split; [exact R'|]. split; [apply TK_over; cbn; auto; [intros i k I; pose proof (proj2 B i k I) as [? ?]; rewrite length_app; split; [lia|assumption]|]|split; [reflexivity|]].
        -- destruct (RefPolicy.connect_payload q) eqn:Cp.
           ++ assert (Nc : ~ HFIngress.compatible q) by (intros K; apply RefPolicy.payload_compatible in K; congruence). rewrite (X5 Nc). eapply CL_connect; eassumption.
           ++ apply CL_whole. eapply story_local; try eassumption; [exact (proj1 (proj1 B))|now apply RefPolicy.payload_compatible].
        -- replace (length l + 1) with (length (l ++ [Took q])) by (now rewrite length_app). exact (count_all _ (Refused 400 []) (more_taken _ _ At) ltac:(discriminate)).
    + rewrite Rf, Nat.add_0_r. destruct (answer_refused _ Ok0 a x e l g o past ups org Lg st R P Rf) as (w' & m & R' & L & W & Wi & Eu & Ea' & Ei & El & Eg & Ep).
      exists w'. split; [exact R'|]. split; [apply TK_over; cbn; auto; [rewrite Eu, El, length_app; intros i k I; destruct (proj2 B i k I); split; [lia|assumption]|rewrite Ea', Ei, El, Eg, Ep, Eu; apply CL_refused; [exact Sy|eauto]]|]. split; [exact Wi|].
      rewrite El. now apply count_refused.
Qed.
End Alone.

(** *** The count, step by step *)
Lemma forward_reads e x q u z l : proxy_in e x = Forward q u z l -> exists b y k, server_says RefCore.reader e x = SRead b y k.
Proof. unfold proxy_in. destruct (server_says _ _ _) as [b y k|[st|]| |]; try discriminate. eauto. Qed.
Lemma more_reads e x : proxy_in e x = MoreDown -> server_says RefCore.reader e x = SWait.
Proof.
  unfold proxy_in. destruct (server_says _ _ _) as [b y k|[st|]| |]; try discriminate; [|auto].
  destruct (expects_continue b); [discriminate|]. destruct (eligible b); [|discriminate]. destruct (relay_req _ _); discriminate.
Qed.
Lemma next_length r W : r_phase (snd (relay_next r)) <> Finishing -> length (d_ups (shown (r_phase (snd (relay_next r))) W)) = length (d_ups (shown (r_phase r) W)) + reads_now r.
Proof.
  unfold relay_next, reads_now. destruct r as [x d [|? ?] ph]; cbn [r_out r_phase r_down r_dend snd]; [|intros _; now rewrite Nat.add_0_r]. destruct ph as [|q u t l|q u t l|q t l e y|]; cbn [snd r_phase].
  - destruct (proxy_in d x) eqn:E; cbn [snd r_phase]; try congruence.
    + destruct (proxy_early x); cbn [snd r_phase]; [congruence|]. intros _. rewrite (more_reads _ _ E). cbn [shown]. now rewrite Nat.add_0_r.
    + intros _. destruct (forward_reads _ _ _ _ _ _ E) as (b & y & k & ->). cbn [shown open_up d_ups]. now rewrite length_app.
  - intros _. now rewrite Nat.add_0_r.
  - intros _. destruct u; cbn [snd r_phase shown]; now rewrite Nat.add_0_r.
  - destruct (proxy_out q l e y) as [| |w z []]; cbn [snd r_phase shown]; try congruence; intros _; [now rewrite Nat.add_0_r|now rewrite Nat.add_0_r|]. destruct l; cbn [shown]; now rewrite Nat.add_0_r.
  - congruence.
Qed.
Lemma counted_on r w n : r_phase r <> Finishing -> length (w_ups w) = n -> counted r w n.
Proof. unfold counted. destruct (r_phase r); congruence. Qed.
Lemma counted_length r w n : r_phase r <> Finishing -> counted r w n -> length (w_ups w) = n.
Proof. unfold counted. destruct (r_phase r); congruence. Qed.
Lemma finishing_dec r : r_phase r = Finishing \/ r_phase r <> Finishing.
Proof. destruct (r_phase r); first [now left|right; discriminate]. Qed.
Lemma reaches_run w w' : reaches w w' -> SRun hop (w_srv w) (w_srv w').
Proof. induction 1; cbn [w_srv] in *; [constructor|econstructor; eassumption|assumption|assumption]. Qed.
(** When the program has finished, nothing more is put on record. *)
Lemma finished_still r w w' : tracks r w -> reaches world0 w -> r_phase r = Finishing -> reaches w w' -> s_log (w_srv w') = s_log (w_srv w).
Proof.
  intros T W0 F R. assert (M : s_mode (w_srv w) = Halted).
  { apply (si_mode _ _ (run_inv _ _ _ (fresh_inv hop) (relays_down _ W0))). destruct T as [x e w a l g o past ups org Lg P B Sy|x e w ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp Fw Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl].
    - discriminate F.
    - cbn [r_phase] in F. subst ph. destruct Fi as [([X|X] & _)|[X _]]; discriminate X.
    - destruct Hw as [->|[_ ->]]; discriminate. }
  pose proof (reaches_run _ _ R) as S. clear -S M. exact (proj1 (HFServerConn.server_shut _ _ _ M S)).
Qed.

(** ** The execution, step by step *)
Lemma phase_next r : r_out r <> [] \/ fst (relay_next r) <> Release -> forall W c, released (snd (relay_next r)) W c -> released r W c.
Proof.
  intros H W c. unfold relay_next in *. destruct r as [x0 d0 [|? ?] ph]; cbn [r_out r_phase r_down r_dend] in *; [|auto]. destruct H as [H|H]; [congruence|]. unfold released. destruct ph as [|q u t l|q u t l|q t l e x|].
  - destruct (proxy_in _ _); cbn [snd r_phase]; auto. destruct (proxy_early _); cbn [snd r_phase]; auto.
  - auto.
  - destruct u; cbn [snd r_phase]; auto.
  - destruct (proxy_out q l e x) as [| |w z []]; cbn [fst snd r_phase] in *; auto; now destruct H.
  - auto.
Qed.
Lemma next_kept r w W n : tracks r w -> Linked w -> wires_of w = shown (r_phase r) W -> Kept w -> counted r w n ->
  exists w', reaches w w' /\ tracks (snd (relay_next r)) w' /\ wires_of w' = shown (r_phase (snd (relay_next r))) W /\ Kept w' /\ counted (snd (relay_next r)) w' (n + reads_now r).
Proof.
  intros T Lk E K Ct. pose proof T as T0.
  assert (Go : forall w', tracks (snd (relay_next r)) w' -> wires_of w' = shown (r_phase (snd (relay_next r))) W -> r_phase (snd (relay_next r)) <> Finishing -> counted (snd (relay_next r)) w' (n + reads_now r)).
  { intros w' T' E' N. apply counted_on; [exact N|]. rewrite (tracks_count _ _ _ E'), (next_length _ W N), <- (tracks_count _ _ _ E). f_equal. apply (counted_length r); [|exact Ct].
    intros F. apply N. unfold relay_next. destruct (r_out r); cbn [snd]; [|exact F]. rewrite F. exact F. }
  assert (D : (r_out r <> [] \/ fst (relay_next r) <> Release) \/ (r_out r = [] /\ fst (relay_next r) = Release)).
  { destruct (r_out r); [|left; left; discriminate]. destruct (fst (relay_next r)); auto; left; right; discriminate. }
  destruct (finishing_dec r) as [F|F].
  { assert (Er : snd (relay_next r) = r /\ reads_now r = 0) by (unfold relay_next, reads_now; rewrite F; now destruct (r_out r)). destruct Er as [-> ->]. rewrite Nat.add_0_r. exists w. split; [constructor|auto]. }
  destruct D as [D|[O D]].
  - destruct (finishing_dec (snd (relay_next r))) as [F'|F'].
    + (* it finishes here: it was waiting for a request *)
      assert (L : r_phase r = Listening /\ r_out r = []).
      { revert D F F'. unfold relay_next. destruct r as [x d [|b o] ph]; cbn [r_out r_phase r_down r_dend snd fst]; [|contradiction]. destruct ph as [|q u t l|q u t l|q t l e y|]; cbn [snd fst r_phase]; try discriminate; auto.
        - destruct u; discriminate.
        - destruct (proxy_out q l e y) as [| |v z []]; cbn [snd fst r_phase]; try discriminate; intros [X|X]; try now destruct X.
        - congruence. }
      destruct L as [L O]. destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp Fw Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl]; cbn [r_out r_phase] in L, O; [| |congruence].
      * subst w0. destruct (idle_ends _ Lk _ _ _ _ _ _ _ _ _ Lg P B Sy RL_start F') as (w' & R & T' & E' & Nl). cbn [r_phase shown] in E. rewrite E in E'.
        exists w'. split; [exact R|]. split; [exact T'|]. rewrite F'. split; [exact E'|].
        split; [refine (kept_on _ _ _ _ _ _ T0 E K R T' _ (phase_next _ D W)); rewrite F'; exact E'|]. unfold counted in *. rewrite F'. cbn [r_phase w_ups] in Ct. rewrite <- Ct, (proj1 (proj1 B)). exact Nl.
      * exfalso. destruct Fi as [([->| ->] & _)|[-> _]]; discriminate L.
    + destruct (next_from w Lk _ _ T RL_start) as (w' & R & T' & E'). exists w'. split; [exact R|]. split; [exact T'|]. split; [exact (E' _ E)|]. split; [exact (kept_on _ _ _ _ _ _ T0 E K R T' (E' _ E) (phase_next _ D W))|]. exact (Go _ T' (E' _ E) F').
  - destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P B Rq El Gp Fw Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl]; cbn [r_out r_phase] in O; [| |congruence]; subst w0.
    + unfold relay_next in D; cbn [r_out r_phase r_dend r_down] in D. destruct (proxy_in e x); try discriminate D. destruct (proxy_early x); discriminate D.
    + subst last. destruct Fi as [([->| ->] & _)|[-> Lf]]; [discriminate D|destruct left; discriminate D|].
      destruct (busy_ends _ Lk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lg P B Rq eq_refl Gp Fw Md Lf Sy Fw0 U0 Vl Ps RL_start D) as (w' & k1 & R & T' & E' & U & Lw & Ov).
      exists w'. split; [exact R|]. split; [exact T'|]. split; [exact (E' _ E)|]. split.
      * intros c i k N M. rewrite U in N. destruct (Nat.lt_ge_cases c (length ups)) as [L|L].
        -- rewrite nth_error_app1 in N by exact L. assert (N0 : nth_error (ups ++ [(length l, mkCconn all ux ue [b] [b] got v left m)]) c = Some (i,k)) by (now rewrite nth_error_app1).
           exact (over_still _ _ _ _ _ _ R eq_refl eq_refl eq_refl (or_intror eq_refl) (K _ _ _ N0 M)).
        -- rewrite nth_error_app2 in N by exact L. destruct (c - length ups) as [|[|?]] eqn:X; try discriminate N. injection N as <- <-. replace c with (length ups) by lia. exact Ov.
      * destruct (finishing_dec (snd (relay_next (mkRelay x e [] (Hearing q tail (px_close q c0) ue ux))))) as [F'|F']; [|exact (Go _ T' (E' _ E) F')].
        unfold counted in *. rewrite F', Lw. cbn [reads_now r_out r_phase w_ups] in Ct |- *. rewrite Nat.add_0_r, <- Ct, length_app, (proj1 (proj1 B)). cbn [length].
        replace (length l + 1) with (length (l ++ [Took q])) by (now rewrite length_app). exact (count_all _ (Refused 400 []) (more_taken _ _ (proj2 (proj1 B))) ltac:(discriminate)).
Qed.
(** An order carried out changes neither the count nor the record of it. *)
Lemma did_length r o ev W : tells (fst (relay_next r)) o ev -> length (d_ups (shown (r_phase (relay_did r o)) (log1 W ev))) = length (d_ups (shown (r_phase r) W)) /\ (r_phase (relay_did r o) = Finishing <-> r_phase r = Finishing).
Proof.
  assert (Le : forall ph W1 W2, length (d_ups W1) = length (d_ups W2) -> length (d_ups (shown ph W1)) = length (d_ups (shown ph W2))) by (intros ph W1 W2 L; destruct ph; cbn [shown open_up d_ups]; rewrite ?length_app; congruence).
  intros T. pose proof (RefClosed.order_phase r) as P. pose proof (RefClosed.ups_grown W ev) as G.
  destruct T as [| |w n Ln|w n Ln|w|y|e Ne|y|e Ne]; rewrite ?Nat.add_0_r in G.
  1,2: destruct P as (q & w & z & l & P); unfold relay_did; rewrite P; cbn [r_phase shown]; split; [rewrite G; cbn [open_up d_ups]; rewrite length_app; reflexivity|split; discriminate].
  - unfold relay_did. cbn [r_phase]. split; [now apply Le|tauto].
  - destruct P as (q & z & l & P). unfold relay_did. rewrite P. cbn [r_phase shown]. split; [exact G|split; discriminate].
  - destruct P as (q & z & l & P). unfold relay_did. rewrite P. cbn [r_phase shown]. split; [exact G|split; discriminate].
  - unfold relay_did. rewrite P. destruct (r_dend r); cbn [r_phase shown]; rewrite ?P; (split; [exact G|split; discriminate]).
  - unfold relay_did. rewrite P. destruct (r_dend r), e; cbn [r_phase shown]; rewrite ?P; (split; [exact G|split; discriminate]).
  - destruct P as (q & z & l & e & x & P). unfold relay_did. rewrite P. destruct e; cbn [r_phase shown]; rewrite ?P; (split; [exact G|split; discriminate]).
  - destruct P as (q & z & l & e0 & x & P). unfold relay_did. rewrite P. destruct e0; cbn [r_phase shown]; rewrite ?P; (split; [exact G|split; discriminate]).
Qed.
Lemma on_last_length {A} (f : A -> A) l : length (on_last f l) = length l.
Proof. destruct l as [|a l _] using rev_ind; [reflexivity|]. now rewrite on_last_app, !length_app. Qed.
Lemma phase_did r o ev W c : tells (fst (relay_next r)) o ev -> released (relay_did r o) (log1 W ev) c -> released r W c.
Proof.
  intros T. unfold released, relay_next in *. destruct r as [x d w ph]. cbn [r_out r_phase r_down r_dend] in *.
  assert (S : forall o0 ev0 , tells (WriteDown w) o0 ev0 -> match r_phase (relay_did (mkRelay x d w ph) o0) with Asking _ _ _ _ | Hearing _ _ _ _ _ => S c < length (d_ups (log1 W ev0)) | _ => c < length (d_ups (log1 W ev0)) end ->
     match ph with Asking _ _ _ _ | Hearing _ _ _ _ _ => S c < length (d_ups W) | _ => c < length (d_ups W) end) by (intros o0 ev0 T0; inversion T0; subst; destruct ph; exact (fun H => H)).
  destruct w; [|exact (S _ _ T)]. clear S. destruct ph as [|q u t l|q u t l|q t l e y|]; cbn [fst] in T.
  - destruct (proxy_in d x); try (inversion T; fail). destruct (proxy_early x); inversion T; subst; cbn [relay_did r_phase r_dend log1 d_ups]; destruct d; try destruct e; cbn [r_phase]; auto.
  - inversion T; subst; cbn [relay_did r_phase log1 open_up last_up d_ups]; rewrite ?on_last_length, ?length_app; cbn; lia.
  - destruct u; inversion T; subst; cbn [relay_did r_phase log1 last_up d_ups]; rewrite ?on_last_length; auto.
  - destruct (proxy_out q l e y) as [| |? ? []]; inversion T; subst; cbn [relay_did r_phase log1 last_up d_ups]; destruct e; try (match goal with e0 : ending |- _ => destruct e0 end); cbn [r_phase]; rewrite ?on_last_length; auto.
  - inversion T.
Qed.

Section Peers.
Variables (cd : ccfg) (sd : scfg) (dd : dec_t) (lv : elevel).
Local Abbreviation J := (Joint cd sd dd lv).
Local Abbreviation held := (together cd sd dd lv).
Theorem joint_counted t r kd svs : J t r kd svs -> exists w n, held t r kd svs w /\ Kept w /\ taken_by t r n /\ counted r w n.
Proof.
  intros J. induction J as [|t r kd svs J (w & n & T & K & Tb & Ct)|t r kd svs o ev J (w & n & T & K & Tb & Ct) O F|t r kd kd' svs J (w & n & T & K & Tb & Ct) S B F|t r kd l s past s' m i u J (w & n & T & K & Tb & Ct) N S X D B F].
  - exists world0, 0. split; [|split; [intros [|c]; discriminate|split; [constructor|reflexivity]]]. constructor.
    + constructor.
    + constructor; [exact tracks_open|reflexivity|reflexivity].
    + apply begins_nil.
    + intros [|c]; discriminate.
    + intros wf c i kf L N. replace (point_at world0 [] c) with start by (unfold point_at; destruct c; reflexivity). apply HFInterleave.initial.
      split; [reflexivity|]. split; [reflexivity|discriminate].
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. destruct (next_kept _ _ _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) K Ct) as (w' & P & T' & W & K' & Ct').
    exists w', (n + reads_now r). split; [|split; [exact K'|split; [now constructor|exact Ct']]]. eapply went_on; [exact T|exact Len|exact P|exact T'|exact W|eapply quiet_fed; [exact T|reflexivity]|reflexivity].
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. destruct (did_from w (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) _ _ _ _ O (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) RL_start) as (w' & P & T' & W).
    assert (W' : wires_of w' = shown (r_phase (relay_did r o)) (ledger (t ++ [ev]))) by (rewrite (W _ (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T))), (told _ _ _ O); unfold ledger; now rewrite fold_left_app).
    exists w', n. split; [|split; [|split; [econstructor; eassumption|]]].
    + eapply went_on; [exact T|exact Len|exact P|exact T'|exact W'|exact F|].
      intros c. assert (Mo : forall c, server_at (svs ++ [fresh_server]) c = server_at svs c).
      { clear. intros c. unfold server_at. destruct (Nat.lt_trichotomy c (length svs)) as [L|[->|L]]; [now rewrite app_nth1|rewrite app_nth2 by lia; rewrite Nat.sub_diag; symmetry; apply nth_overflow; lia|].
        rewrite !nth_overflow by (rewrite ?length_app; cbn; lia). reflexivity. }
      destruct ev; cbn [joined]; auto.
    + refine (kept_on _ _ _ _ _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) K P T' W' _). intros c. unfold ledger. rewrite fold_left_app. exact (phase_did _ _ _ _ _ O).
    + destruct (did_length _ _ _ (ledger t) O) as [Ln Fi]. destruct (finishing_dec r) as [Fr|Fr].
      * unfold counted in *. rewrite (proj2 Fi Fr). rewrite Fr in Ct. rewrite (finished_still _ _ _ (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) (to_world _ _ _ _ _ _ _ _ _ T) Fr P). exact Ct.
      * apply counted_on; [tauto|]. rewrite (tracks_count _ _ _ W'). unfold ledger in *. rewrite fold_left_app. cbn [fold_left]. rewrite Ln. rewrite <- (counted_length _ _ _ Fr Ct). symmetry. exact (tracks_count _ _ _ (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T))).
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len].
    assert (X : exists w', held t r kd svs w' /\ Kept w' /\ counted r w' n /\ FinFrom (c_end kd) (c_end kd') (WriteEnded (w_srv w')) (c_all kd') (d_sent (ledger t))).
    { destruct (c_end kd) eqn:E0; [|exists w; split; [exact T|split; [exact K|split; [exact Ct|intros X; discriminate X]]]..].
      destruct (c_end kd') eqn:E1; [exists w; split; [exact T|split; [exact K|split; [exact Ct|intros _ X; discriminate X]]]| |exists w; split; [exact T|split; [exact K|split; [exact Ct|intros _ X; discriminate X]]]].
      destruct (F eq_refl eq_refl) as [Q A]. pose proof (co_tracks _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) as Tr. pose proof (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T)) as Wr.
      destruct (quit_closed _ _ Tr (relays_linked _ (to_world _ _ _ _ _ _ _ _ _ T)) Q) as (w' & P & T' & W & Sh). rewrite Wr in W.
      exists w'. split; [|split; [exact (kept_on _ _ _ _ _ _ Tr Wr K P T' W (fun _ Y => Y))|split; [|intros _ _; split; [left; exact Sh|exact A]]]].
      2:{ destruct (finishing_dec r) as [Fr|Fr]; [unfold counted in *; rewrite Fr in *; rewrite (finished_still _ _ _ Tr (to_world _ _ _ _ _ _ _ _ _ T) Fr P); exact Ct|]. apply counted_on; [exact Fr|]. rewrite (tracks_count _ _ _ W), <- (tracks_count _ _ _ Wr). exact (counted_length _ _ _ Fr Ct). }
      eapply went_on; [exact T|exact Len|exact P|exact T'|exact W|eapply quiet_fed; [exact T|reflexivity]|reflexivity]. }
    destruct X as (w' & T' & K' & Ct' & F'). exists w', n. split; [|auto]. assert (Eo : s_out (w_srv w') = d_sent (ledger t)).
    { change (s_out (w_srv w')) with (d_sent (wires_of w')). rewrite (co_wires _ _ _ (to_same _ _ _ _ _ _ _ _ _ T')). now destruct (r_phase r). }
    destruct T' as [R C A Sv Ru]. constructor; auto.
    + exact (begins_trans _ _ _ A (proj1 (kstep_out _ _ _ S))).
    + intros wf c i kf L N. eapply downstream; [exact (Ru wf c i kf L N)| |].
      * apply client_move. apply J_client; [exact S|rewrite Eo; exact B|rewrite Eo; exact F'].
      * eapply aligned_in; [exact (relays_linked _ R)|exact L|exact N].
  - destruct (joint_exec _ _ _ _ _ _ _ _ J) as [_ Len]. exists w, n. split; [eapply server_goes; eassumption|auto].
Qed.
Corollary joint_kept t r kd svs : J t r kd svs -> exists w, held t r kd svs w /\ Kept w.
Proof. intros H. destruct (joint_counted _ _ _ _ H) as (w & n & T & K & _). eauto. Qed.
End Peers.

(** ** The closed system *)
From FvHttp Require Import RefDesk RefClosed RefWalk RefOriginRun RefSeat.
From FvHttp Require RefRelayConform HFLimits.
From FvHttp Require Import RSRelay.
Lemma together_stands u0 y svs w : Closed u0 y -> behind y svs -> together RefClient.ua RefLife.origin early_decision BySent (y_trace y) (y_relay y) (side y) svs w -> stands y svs w.
Proof.
  intros C B T. pose proof (be_joint _ _ B) as A.
  destruct (joint_exec _ _ _ _ _ _ _ _ A) as [Ex Len]. pose proof (to_world _ _ _ _ _ _ _ _ _ T) as Rw. pose proof (to_same _ _ _ _ _ _ _ _ _ T) as Sm. pose proof (to_runs _ _ _ _ _ _ _ _ _ T) as Ru.
  split; [exact B|]. split; [exact (RefRelayConform.relay_any _ _ _ Ex Rw Sm)|]. split; [|split].
  - pose proof (Ru _ (length (w_ups w)) 0 cfresh (later_open w 0) ltac:(cbn [w_ups]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity)) as R. exact (proj1 (proj2 (projections _ _ _ R))).
  - intros c i k N s. pose proof (Ru w c i k (later_refl w) N) as R. unfold point_at, down_at in R. rewrite N in R. destruct (server_at svs c) as [s0 past] eqn:Q. subst s. cbn [fst snd].
    split; [exact (proj2 (connections _ _ _ R))|exact R].
  - intros c h k s past N1 N2. destruct (be_seats _ _ B _ _ _ _ _ N1 N2) as [_ (full & S & _)]. destruct (seated_facts _ _ _ _ _ S) as ([W _] & A1 & A2 & _).
    split; [|split; [exact (walk_gives RefLife.origin early_decision _ _ HFLimits.no_limits_ok W)|auto]]. destruct (closed_runs _ _ C) as (_ & _ & F). exact (proj1 (Forall_forall _ _) F _ (nth_error_In _ _ N1)).
Qed.
Theorem closed_kept u0 y : RefUser.u_conn u0 = cfresh -> Closed u0 y -> exists svs w, stands y svs w /\ Kept w.
Proof.
  intros U C. destruct (closed_behind _ _ U C) as (svs & B). destruct (joint_kept _ _ _ _ _ _ _ _ (be_joint _ _ B)) as (w & T & K).
  exists svs, w. split; [exact (together_stands _ _ _ _ C B T)|exact K].
Qed.
