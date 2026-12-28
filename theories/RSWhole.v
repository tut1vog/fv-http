(** Which HTTP/1.1 executions of the REF closed system HCC-X calls safe:
    all of them, exactly (RS12, RS13, RS16, RS19).

    [closed_exact]: the two hops together are safe if and only if every
    exchange, on the client's connection and on each connection upstream,
    has come to its end ([RSH1.Served]): the request was read whole and has
    a target that HCC-X knows, the server has said its last word on it, and
    the client has that or has closed.  Otherwise the execution is open.
    What the proxy does between the hops never decides: its records have a
    source for every response given, and an outcome for every final
    response read ([RSFate.Kept]).  No status code occurs in this. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefProxy RefRelaySession RefRelay RefRelayJoint RefClosed.
From FvHttp Require XOneH13 RefRender RefUser RefRelayConform RefRefusals RefWalk RefSeat RefOriginRun RefLife RefClient.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSConv RSHops RSTwo RSVerdict.
From FvHttp Require RSer RSFate.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The last word on each request *)
Lemma past_interim st : interim st = false -> st <> 101 -> 100 <= st -> 200 <= st.
Proof. unfold interim. intros I N L. destruct (Nat.ltb_spec st 200) as [Lt|]; [|assumption]. exfalso. rewrite (proj2 (Nat.leb_le _ _) L), (proj2 (Nat.eqb_neq _ _) N) in I. discriminate I. Qed.
Lemma own_status r : own_answer r -> In (rsp_status r) [400;403;417;501;502;505].
Proof. intros [(m & st & I & ->)|(st & I & ->)]; cbn [In] in I; repeat (destruct I as [<-|I]; [cbn; tauto|]); destruct I. Qed.
Lemma own_high r : own_answer r -> 200 <= rsp_status r.
Proof. intros O. apply own_status in O. cbn [In] in O. lia. Qed.
(** A response that the proxy gives and that is no interim one is final. *)
Lemma given_final w i h r : RefRelay.Linked w -> said_at (w_srv w) i h r -> interim (rsp_status r) = false -> 200 <= rsp_status r.
Proof.
  intros Lk S I. pose proof (lk_replies _ Lk _ _ _ S) as Y. destruct (w_org w i h) as [[c n]|]; [|exact (own_high _ Y)]. destruct Y as (k & q & q' & u & _ & _ & _ & _ & _ & _ & Pa & _).
  rewrite (passed_status _ _ _ Pa) in *. destruct Pa as (a & last & Ra & Un & _). apply past_interim; [exact I| |].
  - intros E. unfold unusable, tunnel in Un. rewrite E in Un. cbn in Un. rewrite orb_true_r in Un. discriminate Un.
  - pose proof (relay_resp_ser _ _ _ _ Ra) as O. unfold relay_resp in Ra. cbn [gateway px_clock px_name] in Ra. destruct (_ && _ && _ && _); [|discriminate Ra]. injection Ra as <-.
    unfold RSer.rser_ok in O. rewrite !andb_true_iff in O. destruct O as [[[[[[[[_ L1] _] _] _] _] _] _] _]. now apply Nat.leb_le in L1.
Qed.
Lemma wrote_ends m up ws w d k : Wrote m up ws w d k -> exists r, In r ws /\ interim (rsp_status r) = false.
Proof. induction 1 as [r u k O I U|r u O|r u k0 ws w d k O I S W (r1 & J & F)]; [exists r; split; [now left|exact I]|exists r; split; [now left|exact (proj1 (byclose_final _ _ _ O))]|]. exists r1. split; [now right|exact F]. Qed.
(** Every request that the proxy has taken has its final response. *)
Lemma all_said w : RefRelayConform.exchanged w -> length (s_log (w_srv w)) <= length (s_said (w_srv w)).
Proof.
  destruct 1 as [ups cur Sy _ _|Cl]; [rewrite (story_logs _ _ _ _ _ _ Sy); apply le_n|].
  destruct Cl as [a x l g ups Sy|a x l g ups Sy|a x l g ups q r w0 Sy _ _|a x z l g ups q c Sy _ _|a x l g ups st m Sy _]; pose proof (story_logs _ _ _ _ _ _ Sy); rewrite ?length_app; cbn [length]; lia.
Qed.
Theorem taken_answered y svs w i : stands y svs w -> i < length (s_log (w_srv w)) -> has_final (nth i (vgroups (w_srv w)) []) = true.
Proof.
  intros St0 L. destruct (stands_joined _ _ _ St0) as (Jr & _). destruct St0 as (_ & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk. destruct (conn_ends _ _ _ _ Jr) as (_ & Sr & _).
  pose proof (all_said _ (RefRelayConform.rr_exchanges _ _ _ R)) as Ls. destruct (nth_error (s_said (w_srv w)) i) as [g|] eqn:G; [|apply nth_error_None in G; lia].
  assert (V : nth_error (vgroups (w_srv w)) i = Some g) by (unfold vgroups; rewrite nth_error_app1; [exact G|exact (nth_lt _ _ _ G)]). rewrite (nth_error_nth _ _ _ V).
  destruct (server_reply _ _ _ _ Sr G) as (a & t & k & Na & Rp & _).
  assert (F : exists r, In r g /\ interim (rsp_status r) = false).
  { destruct a as [q|st m|m]; [destruct Rp as (d & W)|destruct Rp as (r & d & -> & _ & W)..]; exact (wrote_ends _ _ _ _ _ _ W). }
  destruct F as (r & I & F). apply existsb_exists. exists r. split; [exact I|]. apply Nat.leb_le. apply In_nth_error in I as (h & H). refine (given_final _ i h r Lk _ F). exists g. auto.
Qed.

(** ** What is read upstream has an outcome *)
Theorem read_disposed y svs w c i k n j u : stands y svs w -> RSFate.Kept w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (c_got k) n = Some (j, u) -> 200 <= rsp_status u ->
  n = 0 /\ ((exists h r, said_at (w_srv w) i h r /\ w_org w i h = Some (c, 0)) \/ In ((c, 0), Replaced) (fates w)).
Proof.
  intros St0 Kp N G F. destruct (stands_joined _ _ _ St0) as (_ & _ & Up). destruct (Up _ _ _ N) as (_ & _ & Gk). destruct St0 as (_ & R & _). pose proof (co_tracks _ _ _ (RefRelayConform.rr_same _ _ _ R)) as Tr.
  destruct Gk as [Z|(r0 & Z & If)]; [rewrite Z in G; destruct n; discriminate G|]. pose proof G as G0. rewrite Z in G. destruct n as [|[|?]]; try discriminate G. injection G as <- <-. split; [reflexivity|].
  assert (M : c_mode k = MClosed).
  { destruct Tr as [x e w0 a l g o past ups org Lg P [_ B] Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c0 u0 cb Lg P [_ B] Rq El Gp Fw Md Fi Sy _ _ _ Ps|r1 w Hp B Hl Hw Cl]; cbn [w_ups] in N; apply nth_error_In in N.
    - exact (proj2 (B _ _ N)).
    - apply in_app_iff in N as [N|[N|[]]]; [exact (proj2 (B _ _ N))|]. injection N as <- <-. cbn [c_got] in Z. subst got. destruct Ps as [Ps _]. inversion Ps as [|? ? [_ X] _]; subst. cbn [snd] in X. congruence.
    - exact (proj2 (B _ _ N)). }
  assert (Pr : forall pre u', c_got k = pre ++ [(0, u')] -> pre = [] /\ u' = r0).
  { intros pre u' E. rewrite Z in E. destruct pre as [|p [|? ?]]; try discriminate E. now injection E. }
  destruct (Kp _ _ _ N M) as [pre u' h r E _ Sd O|pre u' q' Sk E Hi De (h & q & Sd & O & T)|q' e Sk _ E _ _].
  - destruct (Pr _ _ E) as [-> _]. left. exists h, r. auto.
  - destruct (Pr _ _ E) as [-> ->]. right. unfold fates. apply in_flat_map. exists (c, (i, k)). split; [exact (index_of _ _ _ N)|]. cbn [fst snd].
    assert (Ow : own_final w i = true).
    { unfold own_final. destruct Sd as (g & Gg & Hh). rewrite (nth_error_nth _ _ _ Gg). apply existsb_exists. exists h. split; [apply in_seq; pose proof (nth_lt _ _ _ Hh); lia|]. rewrite O, (nth_error_nth _ _ _ Hh). reflexivity. }
    rewrite Ow. apply in_flat_map. exists (0, (0, r0)). split; [exact (index_of _ _ _ G0)|]. cbn [fst snd]. rewrite (proj2 (Nat.leb_le _ _) Hi), Sk. change (declined (req_method q') r0 = true) in De. rewrite De. now left.
  - rewrite Z in E. inversion E as [|? ? [_ X] _]; subst. cbn [snd] in X. congruence.
Qed.

(** ** The verdict *)
Definition Through y svs w := Served (side y) (w_srv w) /\ forall c i k, nth_error (w_ups w) c = Some (i, k) -> served_at svs c k.
Theorem stands_exact y svs w : stands y svs w -> RSFate.Kept w -> (TSafe J11 (both_hops (side y) w svs) <-> Through y svs w).
Proof.
  intros St0 Kp. destruct (stands_two _ _ _ St0) as [Wf Nc]. pose proof St0 as St1. destruct (stands_joined _ _ _ St0) as (Jr & Jd & Up). pose proof St0 as (_ & R & _). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk. split.
  - intros (_ & _ & Ca & Cb & _).
    assert (F : forall o, Agrees o -> Complete vfull1 final1 o -> pc o = FromHF -> ps o = FromHF -> Fulfils o) by (intros o [W0 N0] C0 P Q; split; [split; [exact W0|split; [exact N0|exact C0]]|auto]).
    split.
    + apply (h1_verdict _ _ Jd). apply F; [exact (h1_agrees _ _ Jd)|exact Ca|reflexivity|reflexivity].
    + apply (hop_b_verdict _ _ _ St1). apply F; [|exact Cb|reflexivity|reflexivity]. destruct Wf as (_ & Wb & _). split; [exact Wb|]. intros X. apply Nc. left. right. exact X.
  - intros [Sa Sb]. split; [exact Wf|]. split; [exact Nc|]. pose proof (proj2 (h1_verdict _ _ Jd) Sa) as Fa. pose proof (proj2 (hop_b_verdict _ _ _ St1) Sb) as Fb.
    split; [exact (proj2 (proj2 (proj1 Fa)))|]. split; [exact (proj2 (proj2 (proj1 Fb)))|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [|split]].
    + intros v V. change (In v (writes (out (server_book (w_srv w))))) in V. apply in_writes in V as (x & m & X & M & ->). cbn [out server_book] in X. apply in_map_iff in X as (i & <- & _). destruct (exchange_in _ _ _ _ M) as (n & d & N & ->).
      destruct (tag_place _ _ _ _ _ N) as (h & g & P & _). exists (source_at w (i, h)). cbn [wi fst]. apply sources_in. eauto.
    + intros i I. change (In i (rkeys (rqs (hop_a (side y) w)))) in I. apply reads_keys in I as (x & X & <- & _). assert (L : key x < length (s_log (w_srv w))).
      { apply taken_in in X as [(j & a & N & ->)|X]; [apply nth_lt in N; now destruct a|]. apply begun_at in X as (Bg & -> & _). destruct (Sa _ (jo_early _ _ Jd Bg)) as ((q & T & _) & _). exact (nth_lt _ _ _ T). }
      pose proof (taken_answered _ _ _ _ St1 L) as Hf. apply existsb_exists in Hf as (r & I & F). apply Nat.leb_le in F. destruct (nth_error (vgroups (w_srv w)) (key x)) as [g|] eqn:G; [|rewrite nth_overflow in I by (now apply nth_error_None); destruct I].
      rewrite (nth_error_nth _ _ _ G) in I. apply In_nth_error in I as (h & H). assert (Sd : said_at (w_srv w) (key x) h r) by (exists g; auto). pose proof (lk_replies _ Lk _ _ _ Sd) as Y.
      destruct (w_org w (key x) h) as [[c n]|] eqn:O.
      * left. destruct Y as (k & q & q' & u & N & _ & Sk & _). exists c. cbn [fq both_hops]. apply forwards_in. exists k. split; [exact N|]. rewrite Sk. discriminate.
      * right. destruct (place_of _ 0 _ _ _ _ G H) as (n & P & Tg). cbn [Nat.add] in P, Tg. exists (Wr (0, n) (Some (key x)) (h1rsp r)). split; [|split; [reflexivity|split]].
        -- change (In (Wr (0, n) (Some (key x)) (h1rsp r)) (writes (out (server_book (w_srv w))))). apply in_writes. exists (said_line (w_srv w) (key x)), ((0, n), h1rsp r).
           split; [cbn [out server_book]; apply in_map, in_seq; pose proof (nth_lt _ _ _ G); lia|]. split; [exact (in_exchange 0 _ _ _ _ Tg)|reflexivity].
        -- cbn [wi]. apply sources_in. exists (key x, h). split; [exact P|]. unfold source_at. cbn [fst snd]. now rewrite O.
        -- change (final1 (h1rsp r) = true). rewrite final_role. now apply Nat.leb_le.
    + intros (i & c & x & v & Fq & X & Kx & V & Kv & Nf & _). apply Nf. exact (stands_asked _ _ _ St1 _ _ _ _ Fq X Kx V Kv).
    + intros x X Fx i' Sx. change (In x (reads (into (gathered (up_clients w))))) in X. apply in_reads in X as (z & m & Z & M & _ & Sm & Vx & _). apply heard_lines in Z as (c & i & k & j & N & _ & ->).
      cbn [msgs moved heard_line] in M. apply in_map_iff in M as (m0 & <- & M). destruct (exchange_in _ _ _ _ M) as (d & u & G & ->).
      rewrite Vx in Fx. cbn [mark snd] in Fx. change (final1 (h1rsp u) = true) in Fx. rewrite final_role in Fx. apply Nat.leb_le in Fx. rewrite Sx in Sm. cbn in Sm. injection Sm as ->.
      destruct (read_disposed _ _ _ _ _ _ _ _ _ St1 Kp N G Fx) as [-> [(h & r & (g & Gg & H) & O)|Rp]]; [left|right; left; exact Rp].
      destruct (place_of _ 0 _ _ _ _ Gg H) as (n & P & Tg). cbn [Nat.add] in P, Tg. exists (Wr (0, n) (Some i) (h1rsp r)). split.
      * change (In (Wr (0, n) (Some i) (h1rsp r)) (writes (out (server_book (w_srv w))))). apply in_writes. exists (said_line (w_srv w) i), ((0, n), h1rsp r).
        split; [cbn [out server_book]; apply in_map, in_seq; pose proof (nth_lt _ _ _ Gg); lia|]. split; [exact (in_exchange 0 _ _ _ _ Tg)|reflexivity].
      * cbn [wi]. apply sources_in. exists (i, h). split; [exact P|]. unfold source_at. cbn [fst snd]. now rewrite O.
Qed.
Theorem stands_gap y svs w : stands y svs w -> RSFate.Kept w -> (TGap J11 (both_hops (side y) w svs) <-> ~ Through y svs w).
Proof.
  intros S K. destruct (stands_two _ _ _ S) as [Wf Nc]. pose proof (stands_exact _ _ _ S K) as E. split.
  - intros (_ & _ & N) T. apply N. exact (proj2 (proj2 (proj2 E T))).
  - intros N. split; [exact Wf|]. split; [exact Nc|]. intros C. apply N, E. split; [exact Wf|]. split; [exact Nc|exact C].
Qed.
(** Every execution of the closed system, at every moment, and its verdict. *)
Theorem closed_exact u0 y : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y ->
  exists svs w, stands y svs w /\ RSFate.Kept w /\ (TSafe J11 (both_hops (side y) w svs) <-> Through y svs w) /\ (TGap J11 (both_hops (side y) w svs) <-> ~ Through y svs w).
Proof.
  intros U C. destruct (RSFate.closed_kept _ _ U C) as (svs & w & S & K). exists svs, w. split; [exact S|]. split; [exact K|]. split; [now apply stands_exact|now apply stands_gap].
Qed.
