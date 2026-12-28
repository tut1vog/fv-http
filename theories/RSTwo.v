(** The REF proxy with both its hops, seen by HCC-X ([XTwo]).

    [both_hops]: what is on the record of an execution of the closed
    system over HTTP/1.1.  Hop A is the client's connection; hop B is all
    the connections to origin servers together, one exchange each
    ([RSHops]).  The proxy's own records say which connection was opened
    for which request ([w_ups]) and where each response that it gave came
    from ([w_org]).  The records are the program's, as HF's world of the
    execution has them; they are read off without asking whether anything
    is right.

    [closed_two]: in every execution, and at every moment, there is no
    conflict of any kind in it: on neither hop, in no conversion, and none
    of association: no response goes to a request that it does not belong
    to, none comes from nowhere, no request goes out that nobody asked, and
    no response is passed on twice. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelay RefRelayJoint RefClosed.
From FvHttp Require RefUser RefRelayConform RefRefusals RefWalk RefSeat.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSConv RSHops.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The records *)
Definition up_clients w := map (fun p => client_book (snd p)) (w_ups w).
Definition up_servers w svs := map (fun p => server_book (fst (server_at svs (fst p)))) (indexed (w_ups w)).
Definition hop_a kd w := h1_seen kd (w_srv w).
Definition hop_b w svs := observed (gathered (up_clients w)) (gathered (up_servers w svs)).
Definition forwards w := flat_map (fun p => match c_sent (snd (snd p)) with [] => [] | _ => [(fst (snd p), fst p)] end) (indexed (w_ups w)).
(** The place of each response given: its exchange, and which one there. *)
Fixpoint places (a : nat) (gs : list (list response)) : list (nat * nat) :=
  match gs with [] => [] | g :: gs => map (fun h => (a, h)) (seq 0 (length g)) ++ places (S a) gs end.
Definition source_at w (p : nat * nat) := match w_org w (fst p) (snd p) with Some (c, n) => Relayed (c, n) | None => Local end.
Definition sources w := map (fun x => ((0, fst x), source_at w (snd x))) (indexed (places 0 (vgroups (w_srv w)))).
(** What the proxy does not pass on ([RefProxy.proxy_out]): a response that
    is of no use to it, or that it cannot write again. *)
Definition declined m u := unusable m u || match relay_resp gateway m u with Some _ => false | None => true end.
Definition own_final w i := existsb (fun h => match w_org w i h with None => true | _ => false end && (200 <=? rsp_status (nth h (nth i (vgroups (w_srv w)) []) HFAssoc.none_yet)))
  (seq 0 (length (nth i (vgroups (w_srv w)) []))).
(** A response is on record as replaced only if it is a final one that the
    proxy's own rule declines, and the proxy gave the same request a final
    response of its own.  That it was then passed on nowhere is a theorem
    ([replaced_so]).  Everything else that was read and has no place
    downstream stays without a disposition: an interim response, and a final
    one for which there is no such ground. *)
Definition fates w : list (iid * disp) := flat_map (fun p => let k := snd (snd p) in if own_final w (fst (snd p)) then
    flat_map (fun e => if (200 <=? rsp_status (snd (snd e))) && match c_sent k with [q'] => declined (req_method q') (snd (snd e)) | _ => false end then [((fst p, fst e), Replaced)] else []) (indexed (c_got k))
  else []) (indexed (w_ups w)).
Definition both_hops kd w svs : two (@obs view1) (@obs view1) :=
  Two (hop_a kd w) (hop_b w svs) (forwards w) true [] (sources w) true [] (fates w).
Definition J11 := jd x1p x1p p1 p1.

Lemma lifted a b : fwd1 a b -> lift p1 p1 fwd1 a b.
Proof. intros H. exists a, b. auto. Qed.

(** ** Places *)
Lemma tag_place gs : forall a n i r, nth_error (tag a gs) n = Some (i, r) -> exists h g, nth_error (places a gs) n = Some (i, h) /\ a <= i /\ nth_error gs (i - a) = Some g /\ nth_error g h = Some r.
Proof.
  induction gs as [|g gs IH]; intros a n i r N; [destruct n; discriminate N|]. cbn [tag places] in *. destruct (Nat.lt_ge_cases n (length g)) as [L|L].
  - rewrite nth_error_app1 in N by (now rewrite length_map). rewrite nth_error_map in N. destruct (nth_error g n) as [r0|] eqn:G; [|discriminate N]. injection N as <- <-.
    exists n, g. split; [rewrite nth_error_app1 by (now rewrite length_map, length_seq); rewrite nth_error_map, (nth_error_nth' _ 0), seq_nth by (now rewrite ?length_seq); reflexivity|]. split; [lia|]. rewrite Nat.sub_diag. auto.
  - rewrite nth_error_app2, length_map in N by (now rewrite length_map). destruct (IH _ _ _ _ N) as (h & g0 & P & Le & G & H). exists h, g0.
    split; [rewrite nth_error_app2, length_map, length_seq by (now rewrite length_map, length_seq); exact P|]. split; [lia|]. split; [|exact H]. replace (i - a) with (S (i - S a)) by lia. exact G.
Qed.
Lemma places_above gs : forall a i h, In (i, h) (places a gs) -> a <= i.
Proof. induction gs as [|g gs IH]; intros a i h I; [destruct I|]. cbn in I. apply in_app_iff in I as [I|I]; [apply in_map_iff in I as (? & [= <- _] & _); lia|apply IH in I; lia]. Qed.
Lemma places_once gs : forall a, NoDup (places a gs).
Proof.
  induction gs as [|g gs IH]; intros a; [constructor|]. cbn. apply NoDup_app; [|apply IH|].
  - apply Finite.Injective_map_NoDup; [intros x y; congruence|apply seq_NoDup].
  - intros [i h] X Y. apply in_map_iff in X as (? & [= <- _] & _). apply places_above in Y. lia.
Qed.
Lemma places_length gs : forall a, length (places a gs) = length (tag a gs).
Proof. induction gs as [|g gs IH]; intros a; [reflexivity|]. cbn. now rewrite !length_app, !length_map, length_seq, IH. Qed.

(** ** One final response to a request *)
Lemma wrote_final m up ws w d k : Wrote m up ws w d k -> forall h r, nth_error ws h = Some r -> interim (rsp_status r) = false -> S h = length ws.
Proof.
  induction 1 as [r u k O I U|r u O|r u k0 ws w d k O I S W IH]; intros [|h] r0 N F; cbn in N |- *; try (destruct h; discriminate N); auto; [injection N as ->; congruence|f_equal; eauto].
Qed.
Lemma prewell_final m l : PreWell m l -> forall h r, nth_error (map fst l) h = Some r -> interim (rsp_status r) = false -> S h = length l.
Proof.
  assert (O : forall l, pre_final l = false -> forall h r, nth_error (map fst l) h = Some r -> interim (rsp_status r) = false -> False).
  { intros l0 P h r N F. apply nth_error_In, in_map_iff in N as (e & <- & I). apply not_true_iff_false in P. apply P. unfold pre_final. apply existsb_exists. exists e. split; [exact I|]. now rewrite F. }
  destruct 1 as [|l r t k0 _ P _ _ _|l r t k0 _ P _ _ _]; intros h r0 N F; [destruct h; discriminate N|..];
    rewrite map_app in N; (destruct (Nat.lt_ge_cases h (length (map fst l))) as [L|L]; [rewrite nth_error_app1 in N by exact L; destruct (O _ P _ _ N F)|]);
    rewrite nth_error_app2 in N by exact L; rewrite length_map in *; destruct (h - length l) as [|[|?]] eqn:E; try discriminate N; rewrite length_app; cbn; lia.
Qed.
Lemma one_final_given c d k s : (forall x, ~ k_late d x) -> JRun c d jfresh (k, s) -> RefRefusals.plainly s -> forall i g h h' r r', nth_error (vgroups s) i = Some g ->
  nth_error g h = Some r -> nth_error g h' = Some r' -> interim (rsp_status r) = false -> interim (rsp_status r') = false -> h = h'.
Proof.
  intros La R P i g h h' r r' G N N' F F'. pose proof (steady_awake _ _ _ La R) as Sy. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (never_idle _ _ La R2) as Ni.
  pose proof (RefRefusals.brief_minv _ _ _ Sy P Ni) as M. cbn [fst snd] in M.
  assert (E : forall h r, nth_error g h = Some r -> interim (rsp_status r) = false -> S h = length g).
  { unfold vgroups in G. destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L].
    - rewrite nth_error_app1 in G by exact L. destruct (si_said _ _ (run_inv _ _ _ (fresh_inv d) R2)) as (k0 & u & _ & Rp & _).
      destruct (replies_nth _ _ _ _ _ _ Rp G) as (a & v & k' & Na & Ra & _). destruct a as [q|st m|m]; cbn [Replied] in Ra.
      + destruct Ra as (d1 & W). intros h0 r0 X Y. exact (wrote_final _ _ _ _ _ _ W _ _ X Y).
      + destruct Ra as (r1 & d1 & -> & _). intros [|[|?]] ? X _; try discriminate X; reflexivity.
      + destruct Ra as (r1 & d1 & -> & _). intros [|[|?]] ? X _; try discriminate X; reflexivity.
    - rewrite nth_error_app2 in G by exact L. destruct (s_pre s) as [|e l] eqn:Ep; [destruct (i - _); discriminate G|]. destruct (i - _) as [|[|?]]; try discriminate G. injection G as <-.
      destruct (proj1 (proj2 M)) as (q & _ & W); [rewrite Ep; discriminate|]. rewrite Ep in W. intros h0 r0 X Y. change (fst e :: map fst l) with (map fst (e :: l)) in *. rewrite length_map. exact (prewell_final _ _ W _ _ X Y). }
  pose proof (E _ _ N F). pose proof (E _ _ N' F'). lia.
Qed.

(** ** What a request on the proxy's books is *)
Lemma placed_at r w i k : tracks r w -> In (i, k) (w_ups w) -> i < length (s_log (w_srv w)) \/ (i = length (s_log (w_srv w)) /\ exists q, s_mode (w_srv w) = Bodying q).
Proof.
  destruct 1 as [x e w0 a l g o past ups org Lg P [_ B] Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb Lg P [_ B] Rq El Gp F Md Fi Sy|r w Hp B Hl Hw Cl]; intros I; cbn [w_ups w_srv busy idle s_mode s_log] in *.
  - left. exact (proj1 (B _ _ I)).
  - apply in_app_iff in I as [I|[I|[]]]; [left; exact (proj1 (B _ _ I))|]. injection I as <- _. right. split; [reflexivity|]. exists q. reflexivity.
  - left. exact (proj1 (B _ _ I)).
Qed.
Lemma seen_taken w i q : seen w i q -> i < length (s_log (w_srv w)) -> nth_error (s_log (w_srv w)) i = Some (Took q).
Proof. intros [T|(E & _)] L; [exact T|cbn in E; lia]. Qed.
Lemma blank_forward q : fwd1 blank (req_view q).
Proof. split; [reflexivity|]. repeat split; intros ? ? X; discriminate X. Qed.

(** ** The parts of the hop upstream *)
Lemma client_lines w x : In x (out (gathered (up_clients w))) <-> exists c i k q j, nth_error (w_ups w) c = Some (i, k) /\ nth_error (c_sent k) j = Some q /\ x = moved c (asked_line (j, q)).
Proof.
  cbn [out gathered]. rewrite (in_all out). unfold up_clients. split.
  - intros (c & b & y & N & Y & ->). rewrite nth_error_map in N. destruct (nth_error (w_ups w) c) as [[i k]|] eqn:N0; [|discriminate N]. injection N as <-. apply asked_in in Y as (j & q & Q & ->). exists c, i, k, q, j. split; [exact N0|]. split; [exact Q|reflexivity].
  - intros (c & i & k & q & j & N & Q & ->). exists c, (client_book k), (asked_line (j, q)). split; [now rewrite nth_error_map, N|]. split; [apply asked_in; eauto|reflexivity].
Qed.
Lemma heard_lines w x : In x (into (gathered (up_clients w))) <-> exists c i k j, nth_error (w_ups w) c = Some (i, k) /\ j < length (c_sent k) /\ x = moved c (heard_line k j).
Proof.
  cbn [into gathered]. rewrite (in_all into). unfold up_clients. split.
  - intros (c & b & y & N & Y & ->). rewrite nth_error_map in N. destruct (nth_error (w_ups w) c) as [[i k]|] eqn:N0; [|discriminate N]. injection N as <-. cbn [into client_book] in Y. apply in_map_iff in Y as (j & <- & J). apply in_seq in J. exists c, i, k, j. split; [exact N0|]. split; [cbn in J; lia|reflexivity].
  - intros (c & i & k & j & N & L & ->). exists c, (client_book k), (heard_line k j). split; [now rewrite nth_error_map, N|]. split; [cbn [into client_book]; apply in_map, in_seq; lia|reflexivity].
Qed.
Lemma forwards_in w i c : In (i, c) (forwards w) <-> exists k, nth_error (w_ups w) c = Some (i, k) /\ c_sent k <> [].
Proof.
  unfold forwards. rewrite in_flat_map. split.
  - intros ([c' [i' k]] & I & J). apply indexed_nth in I. cbn [fst snd] in J. destruct (c_sent k) eqn:E; [destruct J|]. destruct J as [J|[]]. injection J as <- <-. exists k. split; [exact I|]. rewrite E. discriminate.
  - intros (k & N & E). exists (c, (i, k)). split; [exact (index_of _ _ _ N)|]. cbn [fst snd]. destruct (c_sent k); [congruence|now left].
Qed.
Lemma sources_in w n src : In ((0, n), src) (sources w) <-> exists p, nth_error (places 0 (vgroups (w_srv w))) n = Some p /\ src = source_at w p.
Proof.
  unfold sources. rewrite in_map_iff. split.
  - intros ([n' p] & [= <- <-] & I). apply indexed_nth in I. eauto.
  - intros (p & N & ->). exists (n, p). split; [reflexivity|exact (index_of _ _ _ N)].
Qed.

(** What a response on record as replaced is. *)
Theorem replaced_so w c n d : RefRelay.Linked w -> In ((c, n), d) (fates w) -> d = Replaced /\ exists i k q' j u, nth_error (w_ups w) c = Some (i, k) /\ c_sent k = [q'] /\
  nth_error (c_got k) n = Some (j, u) /\ 200 <= rsp_status u /\ declined (req_method q') u = true /\
  (exists h r, said_at (w_srv w) i h r /\ w_org w i h = None /\ own_answer r /\ 200 <= rsp_status r) /\
  forall i' h r, said_at (w_srv w) i' h r -> w_org w i' h <> Some (c, n).
Proof.
  intros Lk I. unfold fates in I. apply in_flat_map in I as ([c0 [i k]] & Ic & I). apply indexed_nth in Ic. cbn [fst snd] in I. destruct (own_final w i) eqn:Ow; [|destruct I].
  apply in_flat_map in I as ([n0 [j u]] & In0 & I). apply indexed_nth in In0. cbn [fst snd] in I. destruct (200 <=? rsp_status u) eqn:F; [|destruct I]. apply Nat.leb_le in F.
  destruct (c_sent k) as [|q' [|? ?]] eqn:Sk; try (destruct I; fail). cbn [andb] in I. destruct (declined (req_method q') u) eqn:De; [|destruct I]. destruct I as [I|[]]. injection I as -> -> <-.
  split; [reflexivity|]. exists i, k, q', j, u. do 5 (split; [assumption|]). split.
  - unfold own_final in Ow. apply existsb_exists in Ow as (h & Ih & Ow). apply in_seq in Ih. apply andb_true_iff in Ow as [O S]. apply Nat.leb_le in S.
    destruct (nth_error (vgroups (w_srv w)) i) as [g|] eqn:G; [|rewrite nth_overflow in Ih by (now apply nth_error_None); cbn in Ih; lia]. rewrite (nth_error_nth _ _ [] G) in Ih, S.
    destruct (nth_error g h) as [r|] eqn:H; [|apply nth_error_None in H; lia]. rewrite (nth_error_nth _ _ HFAssoc.none_yet H) in S. exists h, r. assert (Sd : said_at (w_srv w) i h r) by (exists g; auto).
    pose proof (lk_replies _ Lk _ _ _ Sd) as Y. destruct (w_org w i h); [discriminate O|]. auto.
  - intros i' h r Sd E. pose proof (lk_replies _ Lk _ _ _ Sd) as Y. rewrite E in Y. destruct Y as (k1 & q & q1 & u1 & N1 & _ & Sk1 & G1 & _ & (Fw & _) & (a & last & Ra & Un & _) & _).
    rewrite Ic in N1. injection N1 as <- <-. rewrite Sk in Sk1. injection Sk1 as <-. rewrite In0 in G1. injection G1 as -> ->. unfold declined in De. rewrite (fq_method _ _ _ _ Fw), Un, Ra in De. discriminate De.
Qed.

(** ** No conflict *)
(** Each connection's books, and the exchange that is on them. *)
Lemma up_length svs w : length (up_clients w) = length (up_servers w svs).
Proof. unfold up_clients, up_servers. rewrite !length_map. unfold indexed. rewrite length_combine, length_seq. lia. Qed.
Lemma up_at w svs c i k : nth_error (w_ups w) c = Some (i, k) -> nth_error (up_clients w) c = Some (client_book k) /\ nth_error (up_servers w svs) c = Some (server_book (fst (server_at svs c))).
Proof.
  intros N. unfold up_clients, up_servers. rewrite !nth_error_map, N. split; [reflexivity|]. destruct (nth_error (indexed (w_ups w)) c) as [[c' p]|] eqn:N'.
  - assert (X : nth_error (map fst (indexed (w_ups w))) c = Some c') by (now rewrite nth_error_map, N'). rewrite indexed_keys, nth_error_seq in X. destruct (_ <? _); [now injection X as <-|discriminate X].
  - apply nth_error_None in N'. unfold indexed in N'. rewrite length_combine, length_seq in N'. apply nth_lt in N. lia.
Qed.
Lemma up_books y svs w : stands y svs w -> forall c a b, nth_error (up_clients w) c = Some a -> nth_error (up_servers w svs) c = Some b ->
  (exists i k, nth_error (w_ups w) c = Some (i, k) /\ a = client_book k /\ b = server_book (fst (server_at svs c))) /\ Linked a b /\ lone_book a /\ lone_book b.
Proof.
  intros St0. destruct (stands_joined _ _ _ St0) as (Jr & Jd & Up). destruct St0 as (B & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  assert (One : forall c i k, nth_error (w_ups w) c = Some (i, k) -> length (c_sent k) <= 1).
  { intros c i k N. destruct (lk_requests _ Lk _ _ _ N) as [->|(q & q' & -> & _)]; cbn; lia. }
  intros c a b Na Nb. assert (E : exists i k, nth_error (w_ups w) c = Some (i, k)).
  { unfold up_clients in Na. rewrite nth_error_map in Na. destruct (nth_error (w_ups w) c) as [[i k]|]; [eauto|discriminate Na]. }
  destruct E as (i & k & N). destruct (up_at _ svs _ _ _ N) as [Ea Eb]. rewrite Ea in Na. rewrite Eb in Nb. injection Na as <-. injection Nb as <-. split; [eauto|].
  destruct (Up _ _ _ N) as (_ & J & _). pose proof (One _ _ _ N) as O. split; [exact (joined_links _ _ J)|]. pose proof (joined_links _ _ J) as Lj. destruct J as [_ _ _ _ _ Be _ _ Aw].
  assert (Lt : forall x, (In x (out (client_book k)) \/ In x (into (client_book k)) \/ In x (out (server_book (fst (server_at svs c)))) \/ In x (into (server_book (fst (server_at svs c))))) -> key x = 0).
  { destruct Lj as [_ _ [K1 K2] _ Cu _ _]. assert (Z : forall j, In j (map key (out (client_book k))) -> j = 0) by (intros j I; rewrite asked_keys in I; apply in_seq in I; lia).
    assert (Zi : forall x, In x (into (server_book (fst (server_at svs c)))) -> key x = 0).
    { intros x I. destruct (Cu x I) as (z & Iz & Kz & _); [left; intros E; destruct (taken_single _ _ Aw I) as (v & V); rewrite V in E; discriminate E|]. rewrite <- Kz. apply Z. now apply in_map. }
    intros x [I|[I|[I|I]]]; [apply Z; now apply in_map|apply Z, K1; now apply in_map| |exact (Zi _ I)]. pose proof (K2 _ (in_map key _ _ I)) as I'. apply in_map_iff in I' as (z & <- & Iz). exact (Zi _ Iz). }
  split; split; intros x I; (split; [apply Lt; tauto|]); intros m M.
  - apply asked_in in I as (j & q & Q & ->). destruct M as [<-|[]]. reflexivity.
  - cbn [into client_book] in I. apply in_map_iff in I as (j & <- & _). destruct (exchange_in _ _ _ _ M) as (? & ? & _ & ->). reflexivity.
  - cbn [out server_book] in I. apply in_map_iff in I as (j & <- & _). destruct (exchange_in _ _ _ _ M) as (? & ? & _ & ->). reflexivity.
  - destruct (taken_single _ _ Aw I) as (v & V). rewrite V in M. destruct M as [<-|[]]. reflexivity.
Qed.
(** What the proxy wrote on a connection is the request that it was opened for. *)
Lemma stands_asked y svs w : stands y svs w -> forall i c x v, In (i, c) (forwards w) -> In x (r (rqs (hop_a (side y) w))) -> rk x = Some i ->
  In v (XOne.w (rqs (hop_b w svs))) -> wk v = Some c -> lift p1 p1 fwd1 (rv x) (wv v).
Proof.
  intros St0 i c x v Fq X Kx V Kv. destruct (stands_joined _ _ _ St0) as (Jr & _). destruct St0 as (B & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  apply lifted. apply forwards_in in Fq as (k & N & _).
  change (In x (reads (into (server_book (w_srv w))))) in X. change (In v (writes (out (gathered (up_clients w))))) in V.
  apply in_writes in V as (z & m & Z & M & ->). apply client_lines in Z as (c0 & i0 & k0 & q' & j & N0 & Q & ->). cbn in Kv. injection Kv as ->. rewrite N in N0. injection N0 as <- <-. cbn in M. destruct M as [<-|[]]. cbn [wv snd mark].
  destruct (lk_requests _ Lk _ _ _ N) as [E|(q & q1 & E & Sn & Fw)]; [rewrite E in Q; destruct j; discriminate Q|]. rewrite E in Q. destruct j as [|[|?]]; try discriminate Q. injection Q as <-.
  apply in_reads in X as (z & m & Z & M & K & _ & Vx & _). rewrite Kx in K. injection K as K. rewrite Vx. apply taken_in in Z as [(j & a & A & ->)|Z].
  * assert (j = i) as -> by (rewrite K; now destruct a). destruct a as [q0|st m0|m0]; [..|destruct M]; destruct M as [<-|[]]; [|apply blank_forward]. cbn [snd].
    pose proof (seen_taken _ _ _ Sn (nth_lt _ _ _ A)) as T. rewrite A in T. injection T as ->.
    destruct (conn_request_text _ _ _ _ _ _ _ Jr A (taken_exact _ _ _ _ _ _ Jr A)) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Rq & _). exact (asked_on _ _ _ _ _ _ Rq Fw).
  * apply begun_at in Z as (_ & _ & Z & _). rewrite Z in M. destruct M as [<-|[]]. apply blank_forward.
Qed.
Theorem stands_two y svs w : stands y svs w -> TWF J11 (both_hops (side y) w svs) /\ ~ TConflict J11 (both_hops (side y) w svs).
Proof.
  intros St0. pose proof St0 as St1. destruct (stands_joined _ _ _ St0) as (Jr & Jd & Up). destruct St0 as (B & R & _).
  pose proof (RefRelayConform.rr_world _ _ _ R) as Rw. pose proof (relays_linked _ Rw) as Lk. pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as Tr.
  assert (La : Agrees (hop_a (side y) w)) by exact (h1_agrees _ _ Jd).
  assert (Lb : Agrees (hop_b w svs)) by (apply linked_agrees, gathered_linked; [apply up_length|intros c a b Na Nb; exact (proj2 (up_books _ _ _ St1 _ _ _ Na Nb))]).
  (* a response given: its place and its source *)
  assert (Give : forall v, In v (writes (out (server_book (w_srv w)))) -> exists n i h d, wi v = (0, n) /\ wk v = Some i /\ wv v = h1rsp d /\ nth_error (places 0 (vgroups (w_srv w))) n = Some (i, h) /\ said_at (w_srv w) i h d).
  { intros v V. apply in_writes in V as (x & m & X & M & ->). cbn [out server_book] in X. apply in_map_iff in X as (i & <- & _). destruct (exchange_in _ _ _ _ M) as (n & d & N & ->). destruct (tag_place _ _ _ _ _ N) as (h & g & P & _ & G & H).
    exists n, i, h, d. cbn [wi wk wv fst snd key said_line]. do 4 (split; [reflexivity || exact P|]). exists g. rewrite Nat.sub_0_r in G. auto. }
  assert (Src : forall v i', In v (writes (out (server_book (w_srv w)))) -> In (wi v, Relayed i') (sources w) ->
    exists n i h d c n' k q q' u, wi v = (0, n) /\ wk v = Some i /\ wv v = h1rsp d /\ nth_error (places 0 (vgroups (w_srv w))) n = Some (i, h) /\ said_at (w_srv w) i h d /\ i' = (c, n') /\
      nth_error (w_ups w) c = Some (i, k) /\ c_sent k = [q'] /\ nth_error (c_got k) n' = Some (0, u) /\ passed_as (req_method q) u d /\ req_method q' = req_method q).
  { intros v i' V S. destruct (Give _ V) as (n & i & h & d & E1 & E2 & E3 & P & Sd). rewrite E1 in S. apply sources_in in S as (p & P' & S). rewrite P in P'. injection P' as <-. unfold source_at in S. cbn [fst snd] in S.
    pose proof (lk_replies _ Lk _ _ _ Sd) as Y. destruct (w_org w i h) as [[c n']|]; [|discriminate S]. injection S as ->. destruct Y as (k & q & q' & u & N & _ & Sk & G & _ & (F & _) & Pa & _).
    exists n, i, h, d, c, n', k, q, q', u. do 10 (split; [assumption || reflexivity|]). exact (fq_method _ _ _ _ F). }
  (* a response read upstream *)
  assert (Took_ : forall x c n', In x (reads (into (gathered (up_clients w)))) -> rs x = Some (c, n') -> exists i k j u, nth_error (w_ups w) c = Some (i, k) /\ nth_error (c_got k) n' = Some (j, u) /\ rk x = Some c /\ rv x = h1rsp u).
  { intros x c n' X S. apply in_reads in X as (z & m & Z & M & K & Sm & V & _). apply heard_lines in Z as (c0 & i & k & j & N & _ & ->). cbn [msgs moved heard_line] in M. apply in_map_iff in M as (m0 & <- & M). destruct (exchange_in _ _ _ _ M) as (d & u & G & ->).
    rewrite S in Sm. cbn in Sm. injection Sm as <- <-. exists i, k, j, u. auto. }
  assert (Fwd : forall c i k, nth_error (w_ups w) c = Some (i, k) -> c_sent k <> [] -> In i (rkeys (rqs (hop_a (side y) w)))).
  { intros c i k N E. apply reads_keys. destruct (placed_at _ _ _ _ Tr (nth_error_In _ _ N)) as [L|[L (q & M)]].
    - destruct (nth_error (s_log (w_srv w)) i) as [a|] eqn:A; [|apply nth_error_None in A; lia]. exists (taken_line (i, a)). split; [apply taken_in; eauto|]. destruct a; [..|destruct (jo_awake _ _ Jd _ _ A)]; split; (reflexivity || discriminate).
    - unfold begun_line in *. eexists. split; [apply taken_in; right; unfold begun_line, begun; rewrite M; now left|]. split; [now symmetry|discriminate]. }
  split.
  - split; [exact (proj1 La)|]. split; [exact (proj1 Lb)|]. split; cbn [fr fq both_hops].
    + unfold sources. rewrite map_map. cbn [fst]. rewrite <- (map_map fst (fun n : nat => (0, n))), indexed_keys. apply Finite.Injective_map_NoDup; [intros a b; congruence|apply seq_NoDup].
    + unfold forwards. apply nodup_indexed.
      * intros c [i k] _. cbn [fst snd]. destruct (c_sent k); repeat constructor. intros [].
      * intros c [i k] c' [i' k'] x _ _ X Y. cbn [fst snd] in X, Y. destruct (c_sent k); [destruct X|]. destruct (c_sent k'); [destruct Y|]. destruct X as [<-|[]], Y as [Y|[]]. now injection Y.
  - intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]].
    + destruct H as [H|H]; [exact (proj2 La H)|exact (proj2 Lb H)].
    + destruct H as (i & c & x & v & Fq & X & Kx & V & Kv & Nf & _). apply Nf. exact (stands_asked _ _ _ St1 _ _ _ _ Fq X Kx V Kv).
    + destruct H as (v & i' & x & V & S & X & Sx & Nf). apply Nf. clear Nf. apply lifted.
      destruct (Src _ _ V S) as (n & i & h & d & c & n' & k & q & q' & u & _ & _ & Wv & _ & _ & -> & N & Sk & G & Pa & Mq).
      destruct (Took_ _ _ _ X Sx) as (i1 & k1 & j & u1 & N1 & G1 & _ & Vx). rewrite N in N1. injection N1 as <- <-. rewrite G in G1. injection G1 as <- <-. rewrite Wv, Vx. apply (answered_on (req_method q)); [exact Pa|].
      intros Nb. destruct (Up _ _ _ N) as (Ju & _ & _). destruct (conn_ends _ _ _ _ Ju) as (Kr & _). destruct (ki_owns _ _ (krun_inv _ _ _ (cfresh_inv upc) Kr) _ _ (nth_error_In _ _ G)) as [(q1 & e & x0 & x1 & kk & Q1 & Cs) _].
      rewrite Sk in Q1. injection Q1 as <-. apply (no_content_read _ _ _ _ _ _ _ Cs). left. now rewrite Mq.
    + destruct H as (_ & v & i' & x & kA & kB & V & Kv & S & X & Sx & Kx & Nin). apply Nin.
      destruct (Src _ _ V S) as (n & i & h & d & c & n' & k & q & q' & u & _ & Wk & _ & _ & _ & -> & N & Sk & _). rewrite Wk in Kv. injection Kv as <-.
      destruct (Took_ _ _ _ X Sx) as (_ & _ & _ & _ & _ & _ & Rk & _). rewrite Rk in Kx. injection Kx as <-. apply forwards_in. exists k. split; [exact N|]. rewrite Sk. discriminate.
    + destruct H as (_ & v & i' & V & S & Nx). apply Nx. destruct (Src _ _ V S) as (n & i & h & d & c & n' & k & q & q' & u & _ & _ & _ & _ & _ & -> & N & Sk & G & _).
      destruct (reads_in (into (gathered (up_clients w))) (moved c (heard_line k 0)) (mark c ((0, 0 + n'), h1rsp u))) as (x & X & _ & Sx & _).
      * apply heard_lines. exists c, i, k, 0. rewrite Sk. cbn. auto.
      * cbn [msgs moved heard_line]. apply in_map. exact (in_exchange 0 _ _ _ _ G).
      * exists x. split; [exact X|exact Sx].
    + destruct H as (i & c & Fq & H). apply forwards_in in Fq as (k & N & E). destruct H as [[_ H]|[_ H]]; apply H.
      * destruct (c_sent k) as [|q' l] eqn:Sk; [congruence|]. apply writes_keys. exists (moved c (asked_line (0, q'))). split; [apply client_lines; exists c, i, k, q', 0; rewrite Sk; auto|split; [reflexivity|discriminate]].
      * exact (Fwd _ _ _ N E).
    + destruct H as (_ & _ & c & K & Nin & _). apply Nin. apply writes_keys in K as (z & Z & <- & _). apply client_lines in Z as (c & i & k & q & j & N & Q & ->). cbn [key moved]. apply in_map_iff. exists (i, c). split; [reflexivity|]. apply forwards_in. exists k. split; [exact N|]. intros E. rewrite E in Q. destruct j; discriminate Q.
    + destruct H as (v & v' & i' & V & V' & Ne & S & S').
      destruct (Src _ _ V S) as (n & i & h & d & c & n' & k & q & q' & u & W1 & _ & _ & P & Sd & -> & N & _ & G & Pa & _).
      destruct (Src _ _ V' S') as (m & j & h' & d' & c' & m' & k' & q1 & q1' & u' & W1' & _ & _ & P' & Sd' & E & N' & _ & G' & Pa' & _). injection E as <- <-. rewrite N in N'. injection N' as <- <-. rewrite G in G'. injection G' as <-.
      apply Ne. rewrite W1, W1'. f_equal. destruct (Up _ _ _ N) as (_ & _ & [Z|(r0 & Z & If)]); [rewrite Z in G; destruct n'; discriminate G|]. rewrite Z in G. destruct n' as [|[|?]]; try discriminate G. injection G as ->.
      assert (St : forall m u d, passed_as m u d -> rsp_status d = rsp_status u).
      { intros m0 u1 d1 (a & last & Ra & _ & ->). unfold relay_resp in Ra. cbn [gateway px_clock px_name] in Ra. destruct (_ && _ && _ && _); [|discriminate Ra]. injection Ra as <-. unfold relayed_as. now destruct (last && _). }
      destruct Sd as (g & Gg & Hh), Sd' as (g' & Gg' & Hh'). rewrite Gg in Gg'. injection Gg' as <-.
      assert (h = h') as <-. { refine (one_final_given RefClient.ua hop _ _ (fun _ X => X) Jr (RefRefusals.walk_plainly _ _ _ _ (RefRelayConform.rr_machine _ _ _ R)) _ _ _ _ _ _ Gg Hh Hh' _ _); [rewrite (St _ _ _ Pa)|rewrite (St _ _ _ Pa')]; exact If. }
      apply (proj1 (NoDup_nth_error _) (places_once (vgroups (w_srv w)) 0)); [apply nth_error_Some; congruence|congruence].
Qed.
Theorem closed_two u0 y : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  TWF J11 (both_hops (side y) w svs) /\ ~ TConflict J11 (both_hops (side y) w svs).
Proof. intros U C. destruct (closed_stands _ _ U C) as (svs & w & S). exists svs, w. destruct (stands_two _ _ _ S). destruct S as (B & R & _). auto. Qed.
