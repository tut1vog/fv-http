(** * DELTA (question 1): why Node.js would give a second response

    [NodeSource] lets the error response of socketOnError come whenever a
    request is not wholly read.  For a request that has its response already,
    server.js has two causes, and both speak of the rest of that request:
    - its octets are refused by the parser (onParserExecuteCommon);
    - it is not wholly read within requestTimeout, 300 s after its first octet
      by default (checkConnections, 744-764; ConnectionsList::Expired in
      src/node_http_parser.cc, 1333-1391).
    [bad n]: one of the two is the case for request n.  It is a property of
    what was sent and of time, and it does not speak of responses.

    - [cause_item]: an item for a request that has its response needs [bad];
    - [cause_once]: so with no such request Node.js keeps [once], the strong
      form, in its default configuration;
    - [cause_right]: and is right with each orderly proxy, also with one that
      uses the connection again after a request with a body.  The rule [bare],
      needed for the class of all weak sources ([EarlyExact.exact_weak]), is
      not needed for this one;
    - [cause_wrong]: with one bad request, whichever it is, there is a run
      with a wrong owner, also for a proxy that uses a connection again only
      when the request was wholly written before its response was at its end
      ([settled]; ngx_http_upstream_free_keepalive_peer asks for
      request_body_sent);
    - [node_exact]: so for such proxies the condition is exact, for all runs
      together; it is no test of a single run.

    The first request is taken to come in time ([slow] = false in
    [NodeSource]).  The mechanisms are read, not proved.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section CAUSE.
Variable bad : nat -> Prop.
(** The step of [NodeSource]; if it meets an error in the rest of a request
    whose response is detached, there is a cause. *)
Definition cstep (s : nst) (l : list sev) (s' : nst) : Prop :=
  nstep true false s l s' /\ forall n, md s = Live -> md s' = Err (Some n) -> at_ s = None -> rd s = Some (Piece n Headed) -> bad n.
Inductive crun : list sev -> nst -> Prop :=
| CR0 : crun [] n0
| CRS h s l s' : crun h s -> cstep s l s' -> crun (h ++ l) s'.
Definition node_by : source := fun h => exists s, crun h s.

Lemma by_run h s : crun h s -> nrun true false h s.
Proof. induction 1 as [|h s l s' _ IH (St & _)]; [constructor|exact (NRS _ _ _ _ _ _ IH St)]. Qed.
Lemma by_node h : node_by h -> node true false h. Proof. intros (s & R). exists s. exact (by_run _ _ R). Qed.
Lemma by_emit h i s : crun (h ++ [Emit i]) s -> exists s0 s1, crun h s0 /\ nstep true false s0 [Emit i] s1.
Proof.
  intros R. remember (h ++ [Emit i]) as h' eqn:Q. revert Q. induction R as [|h0 s l s' R IH (St & C)]; intros Q; [destruct h; discriminate Q|].
  assert (L : l = [] \/ exists e, l = [e]) by (inversion St; eauto). destruct L as [->|(e & ->)]; [rewrite app_nil_r in Q; auto|]. apply app_inj_tail in Q as (-> & ->). eauto.
Qed.

(** The error keeps its cause. *)
Lemma err_cause h s : crun h s -> spaced h -> forall n, md s = Err (Some n) -> ended h n -> bad n.
Proof.
  induction 1 as [|h s l s' R IH (St & C)]; intros Sp n M E; [discriminate M|]. pose proof (node_inv _ _ _ _ (by_run _ _ R) (spaced_cut _ _ Sp)) as [_ B L _].
  specialize (IH (spaced_cut _ _ Sp)).
  inversion St as [s0 p Lv F|s0 m Lv At Se|s0 m Lv At|s0 m Lv At|s0 m g Lv An Rd Ng Se|s0 Lv An Sl Rd|s0 o Er|s0 o Er|s0]; subst s0 l s'; cbn [md] in M; try discriminate M; try (rewrite Lv in M; discriminate M).
  - unfold attach in M. destruct (arrives (rd s) p); [destruct (at_ s)|]; discriminate M.
  - unfold detach in M. destruct (wait s); discriminate M.
  - injection M as <-. rewrite app_nil_r in E. specialize (B ltac:(rewrite Lv; discriminate) _ E). rewrite Rd in B. cbn in B. destruct B as [B|(_ & B)]; [lia|]. destruct g; try contradiction.
    destruct (L Lv) as (_ & _ & A). destruct (at_ s) as [k|] eqn:At; [|exact (C m Lv eq_refl eq_refl Rd)]. destruct A as (Ne & g & Rd' & _). rewrite Rd in Rd'. injection Rd' as <- _. contradiction.
  - rewrite Er in M. injection M as ->. apply (IH n Er). apply ended_snoc in E as [E|E]; [exact E|discriminate E].
Qed.
Theorem cause_item h i : node_by (h ++ [Emit i]) -> spaced h -> begun h i /\ forall n, i_cause i = Some n -> ended h n -> bad n.
Proof.
  intros N Sp. destruct (node_item _ _ _ _ (by_node _ N) Sp) as [(_ & Q & _)|(Bg & _)]; [discriminate Q|]. split; [exact Bg|]. intros n Ci E.
  destruct N as (s & R). destruct (by_emit _ _ _ R) as (s0 & s1 & R0 & St). destruct (node_inv _ _ _ _ (by_run _ _ R0) Sp) as [_ _ L _].
  assert (Lv : forall m, md s0 = Live -> at_ s0 = Some m -> i_cause i = Some m -> bad n).
  { intros m M At Q. destruct (L M) as (_ & _ & A). rewrite At in A. destruct A as (Ne & _). rewrite Ci in Q. injection Q as <-. contradiction. }
  inversion St; subst; eauto; cbn in Ci; subst; eapply err_cause; eauto.
Qed.
Theorem cause_once : (forall n, ~ bad n) -> gives begun node_by /\ gives once node_by.
Proof. intros G. split; intros h i N Sp; destruct (cause_item h i N Sp) as (Bg & L); [exact Bg|]. intros n Ci E. exact (G n (L n Ci E)). Qed.
Theorem cause_right P ph sh : (forall n, ~ bad n) -> orderly P -> joint P node_by ph sh -> right ph sh.
Proof. intros G O. destruct (cause_once G). apply right_once; auto. Qed.
End CAUSE.

(** ** A proxy that has written the request before it uses the last of the response *)
Definition settled (h : list pev) : Prop := forall a p b n, h = a ++ Put p :: b -> p_no p = S n ->
  (exists g, In (Piece (S n) g) (puts a)) \/ exists c d, a = c ++ Got n Fin :: d /\ In (Piece n Last) (puts c).
Definition settled_pool : proxy := fun h => pool false h /\ settled h.
Lemma settled_front a b : settled (a ++ b) -> settled a.
Proof. intros S x p y n -> E. apply (S x p (y ++ b) n); [rewrite <- app_assoc; reflexivity|exact E]. Qed.
Lemma settled_orderly : orderly settled_pool.
Proof.
  destruct (pool_orderly false) as [A B C D E]. split.
  - intros h e (H & S). destruct (A _ _ H) as [->|Q]; [auto|right; split; [exact Q|exact (settled_front _ _ S)]].
  - intros h (H & _). auto.
  - intros h p (H & _). exact (C h p H).
  - intros h j k (H & _). exact (D h j k H).
  - intros h j k (H & _). exact (E h j k H).
Qed.
Lemma settled_more h e : settled h -> (forall p, e <> Put p) -> settled (h ++ [e]).
Proof. intros S N a p b n Q E. destruct (snoc_split _ _ _ _ _ Q) as [(_ & _ & X)|(b' & _ & ->)]; [destruct (N p); congruence|exact (S a p b' n eq_refl E)]. Qed.
Lemma settled_put h p : settled h -> (forall n, p_no p = S n -> (exists g, In (Piece (S n) g) (puts h)) \/ exists c d, h = c ++ Got n Fin :: d /\ In (Piece n Last) (puts c)) -> settled (h ++ [Put p]).
Proof. intros S N a q b n Q E. destruct (snoc_split _ _ _ _ _ Q) as [(_ & -> & X)|(b' & _ & ->)]; [injection X as ->; exact (N n E)|exact (S a q b' n eq_refl E)]. Qed.

(** ** One bad request is enough *)
Section WRONG.
Variable bad : nat -> Prop.
Local Abbreviation J := (joint settled_pool (node_by bad)).
(** [k] requests without a body, each answered and used. *)
Record Plain (k : nat) (ph : list pev) (sh : list sev) : Prop := mkPlain {
  pl_joint : J ph sh;
  pl_pool : ph = [] /\ k = 0 \/ settled_pool ph;
  pl_run : exists s, crun bad sh s /\ md s = Live /\ at_ s = None /\ wait s = [] /\ match k with 0 => rd s = None | S j => rd s = Some (Piece j Last) end;
  pl_puts : match k with 0 => puts ph = [] | S j => exists l, puts ph = l ++ [Piece j Last] end;
  pl_done : match k with 0 => ph = [] | S j => exists c, ph = c ++ [Got j Fin] /\ In (Piece j Last) (puts c) end;
  pl_takes : takes sh = puts ph;
  pl_come : comes ph = map i_kind (emits sh) /\ gots ph = comes ph;
  pl_fins : fins (gots ph) = k;
  pl_len : length (emits sh) = k /\ length (claims ph) = k }.

Lemma set_pool ph : ph = [] \/ settled_pool ph -> pool false ph /\ settled ph.
Proof. intros [->|H]; [|exact H]. split; [constructor|]. intros [|x a] p b n Q; discriminate Q. Qed.
Lemma row_next k l g : row l -> match k with 0 => l = [] | S j => exists l', l = l' ++ [Piece j Last] end -> row (l ++ [Piece k g]).
Proof. destruct k as [|j]; [intros _ ->; exact (RowFirst g)|intros R (l' & ->); exact (RowNext _ _ _ R)]. Qed.
Lemma put_next k ph sh g : Plain k ph sh -> settled_pool (ph ++ [Put (Piece k g)]).
Proof.
  intros [Jo Po Ru Pu Dn Ta (Co & Go) Fi _]. assert (P0 : ph = [] \/ settled_pool ph) by (destruct Po as [(-> & _)|Po]; auto). destruct (set_pool _ P0) as (P & S). split.
  - apply PPut; [exact P| |cbn; lia|].
    + apply row_next; [|exact Pu]. destruct P0 as [->|P0]; [constructor|exact (or_row _ settled_orderly _ P0)].
    + intros n _. right. right. split; [now rewrite Go|discriminate].
  - apply settled_put; [exact S|]. intros n E. cbn in E. rewrite E in Dn. right. destruct Dn as (c & -> & I). exists c, []. auto.
Qed.
Lemma plain_more k ph sh : Plain k ph sh -> Plain (S k) (ph ++ [Put (Piece k Last); Come Fin; Got k Fin]) (sh ++ [Take (Piece k Last); Emit (Item (Some k) Fin)]).
Proof.
  intros H. pose proof (put_next _ _ _ Last H) as P1. destruct H as [Jo Po (s & Ru & Lv & At & Wa & Rd) Pu Dn Ta (Co & Go) Fi (Le & Lc)].
  assert (P2 : settled_pool ((ph ++ [Put (Piece k Last)]) ++ [Come Fin])) by (split; [apply PCome, P1|apply settled_more; [apply P1|discriminate]]).
  assert (P3 : settled_pool (((ph ++ [Put (Piece k Last)]) ++ [Come Fin]) ++ [Got k Fin])).
  { split; [|apply settled_more; [apply P2|discriminate]]. apply (PGot _ _ (Piece k Last)); [apply P2| | |].
    - rewrite !puts_app, !in_app_iff. cbn. auto.
    - rewrite !gots_app. cbn. rewrite !app_nil_r. now rewrite Fi.
    - rewrite !comes_app, !gots_app. cbn. rewrite !app_nil_r, Go, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (R1 : crun bad (sh ++ [Take (Piece k Last)]) (Nst (Some (Piece k Last)) (Some k) [] false Live)).
  { apply (CRS _ _ s); [exact Ru|]. split; [|intros n _ X; discriminate X].
    replace (Nst (Some (Piece k Last)) (Some k) [] false Live) with (attach s (Piece k Last)); [apply NRead; [exact Lv|]|unfold attach, arrives; destruct k; rewrite Rd, At, Wa; reflexivity]. destruct k; rewrite Rd; reflexivity. }
  assert (R2 : crun bad ((sh ++ [Take (Piece k Last)]) ++ [Emit (Item (Some k) Fin)]) (Nst (Some (Piece k Last)) None [] false Live)).
  { apply (CRS _ _ _ _ _ R1). split; [|intros n _ X; discriminate X]. apply (NFin _ _ (Nst (Some (Piece k Last)) (Some k) [] false Live)); reflexivity. }
  replace (ph ++ [Put (Piece k Last); Come Fin; Got k Fin]) with (((ph ++ [Put (Piece k Last)]) ++ [Come Fin]) ++ [Got k Fin]) by (rewrite <- !app_assoc; reflexivity).
  replace (sh ++ [Take (Piece k Last); Emit (Item (Some k) Fin)]) with ((sh ++ [Take (Piece k Last)]) ++ [Emit (Item (Some k) Fin)]) by (rewrite <- app_assoc; reflexivity).
  split.
  - apply JGot; [|exact P3|rewrite comes_app, !gots_app; cbn; rewrite !app_nil_r, comes_app; cbn; rewrite app_nil_r, Go, nth_error_app2, Nat.sub_diag by lia; reflexivity].
    apply (JCome _ _ _ _ (Item (Some k) Fin)); [|exact P2|].
    + apply JEmit; [|eexists; exact R2]. apply JTake; [|eexists; exact R1|].
      * apply JPut; [exact Jo|exact P1].
      * rewrite puts_app, Ta. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + rewrite !emits_app, comes_app. cbn. rewrite !app_nil_r, Co, length_map, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - right. exact P3.
  - eexists. split; [exact R2|]. auto.
  - exists (puts ph). rewrite !puts_app. cbn. rewrite !app_nil_r. reflexivity.
  - eexists. split; [reflexivity|]. rewrite !puts_app, !in_app_iff. cbn. auto.
  - rewrite !takes_app, !puts_app, Ta. cbn. rewrite !app_nil_r. reflexivity.
  - rewrite !comes_app, !gots_app, !emits_app, map_app, Go, Co. cbn. rewrite !app_nil_r. auto.
  - rewrite !gots_app, !fins_app, Fi. cbn. lia.
  - rewrite !emits_app, !claims_app, !length_app, Le, Lc. cbn. lia.
Qed.
Lemma plain_all k : exists ph sh, Plain k ph sh.
Proof.
  induction k as [|k (ph & sh & H)]; [|do 2 eexists; exact (plain_more _ _ _ H)]. exists [], []. split; try reflexivity; auto; [constructor|]. exists n0. split; [constructor|auto].
Qed.
(** The proxy writes the whole of request k before it uses the end of its
    response.  Node.js has not read the end when the cause strikes. *)
Theorem cause_wrong k : bad k -> exists ph sh, J ph sh /\ ~ right ph sh.
Proof.
  intros Bk. destruct (plain_all k) as (ph & sh & H). pose proof (put_next _ _ _ Headed H) as P1.
  assert (Rw : row (puts ph ++ [Piece k Headed])) by (rewrite <- (app_nil_r [Piece k Headed]); pose proof (or_row _ settled_orderly _ P1) as X; rewrite puts_app in X; exact X).
  destruct H as [Jo Po (s & Ru & Lv & At & Wa & Rd) Pu Dn Ta (Co & Go) Fi (Le & Lc)].
  set (p1 := ph ++ [Put (Piece k Headed)]) in *.
  assert (P2 : settled_pool (p1 ++ [Put (Piece k Last)])).
  { split.
    - apply PPut; [apply P1| | |]; unfold p1.
      + rewrite puts_app. cbn. apply RowMore; [exact Rw|discriminate|discriminate].
      + rewrite gots_app. cbn. rewrite app_nil_r. lia.
      + intros n E. cbn in E. rewrite <- E. right. left. rewrite puts_app, in_app_iff. cbn. auto.
    - apply settled_put; [apply P1|]. intros n E. cbn in E. rewrite <- E. left. exists Headed. unfold p1. rewrite puts_app, in_app_iff. cbn. auto. }
  set (p2 := p1 ++ [Put (Piece k Last)]) in *.
  assert (G2 : gots p2 = gots ph /\ comes p2 = gots ph) by (unfold p2, p1; rewrite !gots_app, !comes_app, Go; cbn; rewrite !app_nil_r; auto). destruct G2 as (G2 & C2).
  assert (P3 : settled_pool (p2 ++ [Come Fin])) by (split; [apply PCome, P2|apply settled_more; [apply P2|discriminate]]).
  assert (P4 : settled_pool ((p2 ++ [Come Fin]) ++ [Got k Fin])).
  { split; [|apply settled_more; [apply P3|discriminate]]. apply (PGot _ _ (Piece k Last)); [apply P3| | |].
    - unfold p2. rewrite !puts_app, !in_app_iff. cbn. auto.
    - rewrite gots_app, G2. cbn. rewrite app_nil_r. now rewrite Fi.
    - rewrite comes_app, gots_app, G2, C2. cbn. rewrite app_nil_r, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  set (p4 := (p2 ++ [Come Fin]) ++ [Got k Fin]) in *.
  assert (G4 : gots p4 = gots ph ++ [Fin] /\ comes p4 = gots ph ++ [Fin] /\ puts p4 = (puts ph ++ [Piece k Headed]) ++ [Piece k Last]).
  { unfold p4, p2, p1. rewrite !gots_app, !comes_app, !puts_app, Go. cbn. rewrite !app_nil_r. auto. } destruct G4 as (G4 & C4 & U4).
  assert (P5 : settled_pool (p4 ++ [Put (Piece (S k) Last)])).
  { split.
    - apply PPut; [apply P4| | |].
      + rewrite U4. apply RowNext. apply RowMore; [exact Rw|discriminate|discriminate].
      + rewrite G4, fins_app, Fi. cbn. lia.
      + intros n _. right. right. split; [now rewrite C4, G4|discriminate].
    - apply settled_put; [apply P4|]. intros n E. injection E as <-. right. exists (p2 ++ [Come Fin]), []. split; [reflexivity|]. unfold p2. rewrite !puts_app, !in_app_iff. cbn. auto. }
  set (p5 := p4 ++ [Put (Piece (S k) Last)]) in *.
  assert (P6 : settled_pool (p5 ++ [Come Fin])) by (split; [apply PCome, P5|apply settled_more; [apply P5|discriminate]]).
  assert (G5 : gots p5 = gots ph ++ [Fin] /\ comes p5 = gots ph ++ [Fin]) by (unfold p5; rewrite gots_app, comes_app, G4, C4; cbn; rewrite app_nil_r; auto). destruct G5 as (G5 & C5).
  assert (P7 : settled_pool ((p5 ++ [Come Fin]) ++ [Got (S k) Fin])).
  { split; [|apply settled_more; [apply P6|discriminate]]. apply (PGot _ _ (Piece (S k) Last)); [apply P6| | |].
    - unfold p5. rewrite !puts_app, !in_app_iff. cbn. auto.
    - rewrite gots_app, G5, !fins_app, Fi. cbn. lia.
    - rewrite comes_app, gots_app, G5, C5. cbn. rewrite app_nil_r, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  assert (R1 : crun bad (sh ++ [Take (Piece k Headed)]) (Nst (Some (Piece k Headed)) (Some k) [] false Live)).
  { apply (CRS _ _ s); [exact Ru|]. split; [|intros n _ X; discriminate X].
    replace (Nst (Some (Piece k Headed)) (Some k) [] false Live) with (attach s (Piece k Headed)); [apply NRead; [exact Lv|]|unfold attach, arrives; destruct k; rewrite Rd, At, Wa; reflexivity]. destruct k; rewrite Rd; reflexivity. }
  assert (R2 : crun bad ((sh ++ [Take (Piece k Headed)]) ++ [Emit (Item (Some k) Fin)]) (Nst (Some (Piece k Headed)) None [] false Live)).
  { apply (CRS _ _ _ _ _ R1). split; [|intros n _ X; discriminate X]. apply (NFin _ _ (Nst (Some (Piece k Headed)) (Some k) [] false Live)); reflexivity. }
  assert (R3 : crun bad (((sh ++ [Take (Piece k Headed)]) ++ [Emit (Item (Some k) Fin)]) ++ [Emit (Item (Some k) Fin)]) (Nst (Some (Piece k Headed)) None [] false Dead)).
  { apply (CRS _ _ (Nst (Some (Piece k Headed)) None [] false (Err (Some k)))); [|split; [apply (NErrFin _ _ (Nst (Some (Piece k Headed)) None [] false (Err (Some k)))); reflexivity|intros n X; discriminate X]].
    rewrite <- (app_nil_r (_ ++ [Emit _])). apply (CRS _ _ _ _ _ R2). split; [apply (NErr _ _ (Nst (Some (Piece k Headed)) None [] false Live) k Headed); cbn; congruence|]. intros n _ X _ _. injection X as <-. exact Bk. }
  exists ((p5 ++ [Come Fin]) ++ [Got (S k) Fin]), (((sh ++ [Take (Piece k Headed)]) ++ [Emit (Item (Some k) Fin)]) ++ [Emit (Item (Some k) Fin)]).
  assert (Lg : length (gots ph) = length (emits sh)) by (rewrite Go, Co; apply length_map). split.
  - apply JGot; [|exact P7|rewrite comes_app, gots_app, G5, C5; cbn; rewrite app_nil_r, nth_error_app2, Nat.sub_diag by lia; reflexivity].
    apply (JCome _ _ _ _ (Item (Some k) Fin)); [|exact P6|rewrite !emits_app, C5, length_app, Lg; cbn; rewrite app_nil_r, nth_error_app2 by (rewrite length_app; cbn; lia); rewrite length_app; cbn; rewrite Nat.sub_diag; reflexivity].
    apply JEmit; [|eexists; exact R3]. apply JPut; [|exact P5].
    apply JGot; [|exact P4|rewrite comes_app, gots_app, G2, C2; cbn; rewrite app_nil_r, nth_error_app2, Nat.sub_diag by lia; reflexivity].
    apply (JCome _ _ _ _ (Item (Some k) Fin)); [|exact P3|rewrite !emits_app, C2, Lg; cbn; rewrite app_nil_r, nth_error_app2, Nat.sub_diag by lia; reflexivity].
    apply JEmit; [|eexists; exact R2]. apply JTake; [|eexists; exact R1|unfold p2, p1; rewrite !puts_app, Ta, <- app_assoc, nth_error_app2, Nat.sub_diag by lia; reflexivity].
    apply JPut; [|exact P2]. apply JPut; [exact Jo|exact P1].
  - assert (Cl : claims ((p5 ++ [Come Fin]) ++ [Got (S k) Fin]) = (claims ph ++ [k]) ++ [S k]) by (unfold p5, p4, p2, p1; rewrite !claims_app; cbn; rewrite !app_nil_r; reflexivity).
    assert (Em : emits (((sh ++ [Take (Piece k Headed)]) ++ [Emit (Item (Some k) Fin)]) ++ [Emit (Item (Some k) Fin)]) = (emits sh ++ [Item (Some k) Fin]) ++ [Item (Some k) Fin]) by (rewrite !emits_app; cbn; rewrite !app_nil_r; reflexivity).
    assert (La : forall T (l : list T) x, length l = S k -> nth_error (l ++ [x]) (S k) = Some x) by (intros T l x L; rewrite <- L, nth_error_app2, Nat.sub_diag by apply le_n; reflexivity).
    intros Rt. destruct (Rt (S k) (S k)) as (i & N & Ci).
    + rewrite Cl. apply La. rewrite length_app, Lc. cbn. lia.
    + rewrite Em, La in N by (rewrite length_app, Le; cbn; lia). injection N as <-. injection Ci as Q. lia.
Qed.
End WRONG.
(** For Node.js by default behind such a proxy: every run is right, exactly
    when no request is bad. *)
Theorem node_exact bad : (forall ph sh, joint settled_pool (node_by bad) ph sh -> right ph sh) <-> forall n, ~ bad n.
Proof.
  split; [|intros G ph sh; exact (cause_right bad _ ph sh G settled_orderly)]. intros R n B. destruct (cause_wrong bad n B) as (ph & sh & Jo & N). exact (N (R ph sh Jo)).
Qed.
(** The same for a proxy with a wider rule, as one that may use the response
    to its end while it still writes the request (HAProxy 3.5.0,
    http_end_response in http_ana.c, 4787), but begins the next request only
    when both are over (h1s_destroy in mux_h1.c, 1128-1137). *)
Theorem node_exact_in bad P : orderly P -> (forall h, settled_pool h -> P h) -> (forall ph sh, joint P (node_by bad) ph sh -> right ph sh) <-> forall n, ~ bad n.
Proof.
  intros O W. split; [|intros G ph sh; exact (cause_right bad _ ph sh G O)]. intros R. apply node_exact. intros ph sh Jo. apply R. clear R.
  induction Jo; [constructor|apply JPut|eapply JCome|apply JGot|apply JLeave|apply JTake|apply JEmit|apply JShut]; auto.
Qed.
Corollary node_exact_pool bad : (forall ph sh, joint (pool false) (node_by bad) ph sh -> right ph sh) <-> forall n, ~ bad n.
Proof. apply node_exact_in; [apply pool_orderly|intros h H; apply H]. Qed.
