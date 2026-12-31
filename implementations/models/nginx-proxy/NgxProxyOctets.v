(** * DELTA-F10: the octets from a server: read, dropped, or left

    [u_used] is the place in the buffer up to which nginx is done.  That it
    grows does not say that the octets were read as a message:
    [NgxProxy.PLeave] moves it over octets that nginx never looks at.  So a
    fact on what nginx consumed is not to be made from [u_used], but from the
    record [u_rd] of the responses.

    A place [a] counts the octets that came on the connection, from 0.
    - [OctetRead]: it lies in a response that nginx read, from its first octet
      to its end, or as far as nginx is if the end was not found.  The 103 that
      are not passed on are responses too;
    - [OctetDropped]: nginx is done with it, and it is in no response;
    - [OctetLeft]: it came, and nginx is not done with it.

    For every run of [NgxProxyChunk.nginx_proxy_body], and so for those of
    [NgxProxy.nginx_proxy] ([NgxProxyChunk.old_is_body]), any server and any
    server connection:
    - [octet_class]: an octet that came is in exactly one of the three;
    - [read_once]: it is read in one response only;
    - [read_stays], [dropped_stays]: the first two are for ever;
    - [left_next]: from the third it goes to one of the others, or stays;
    - [drop_only]: the one step that drops is [NgxProxy.PLeave]: a response
      without a body (to a HEAD, a 204, a 304) is done, nginx keeps the
      connection, and what had come behind it is lost;
    - [leave_drops]: and it drops all that was left, and nothing else;
    - [grown]: so octets by which [u_used] grew are read, or this step was made.

    What is not said: which octets came later than the step and belong to the
    same bytes of the server.  They are read as the next response, and that is
    how the framing of the two sides can part.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts Compose.
From DMNginx Require Import NgxSide NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition rd_to (u : uconn) (r : rd) : nat := match r_end r with Some e => e | None => u_used u end.
Definition Holds (u : uconn) (r : rd) (a : nat) : Prop := r_beg r <= a < rd_to u r.
Definition InRd (u : uconn) (a : nat) : Prop := exists i r, nth_error (u_rd u) i = Some r /\ Holds u r a.
Definition OctetRead (u : uconn) (a : nat) : Prop := a < length (u_got u) /\ InRd u a.
Definition OctetDropped (u : uconn) (a : nat) : Prop := a < length (u_got u) /\ a < u_used u /\ ~ InRd u a.
Definition OctetLeft (u : uconn) (a : nat) : Prop := u_used u <= a < length (u_got u).

(** The responses lie one behind the other, below [u_used]. *)
Record Rows (u : uconn) : Prop := mkRows {
  ro_beg : forall i r, nth_error (u_rd u) i = Some r -> r_beg r <= u_used u;
  ro_end : forall i r e, nth_error (u_rd u) i = Some r -> r_end r = Some e -> r_beg r <= e <= u_used u;
  ro_ord : forall i j r r', i < j -> nth_error (u_rd u) i = Some r -> nth_error (u_rd u) j = Some r' -> exists e, r_end r = Some e /\ e <= r_beg r' }.
Lemma holds_used u i r a : Rows u -> nth_error (u_rd u) i = Some r -> Holds u r a -> a < u_used u.
Proof. intros R E [_ H]. unfold rd_to in H. destruct (r_end r) as [e|] eqn:Q; [pose proof (ro_end _ R _ _ _ E Q); lia|exact H]. Qed.
Lemma in_dec_rd u a : InRd u a \/ ~ InRd u a.
Proof.
  unfold InRd. assert (D : forall l, (exists i r, nth_error l i = Some r /\ Holds u r a) \/ ~ exists i r, nth_error l i = Some r /\ Holds u r a).
  { induction l as [|r l [(i & x & E & H)|N]]; [right; intros ([|i] & r & E & _); discriminate E|left; exists (S i), x; auto|].
    destruct (le_dec (r_beg r) a) as [L|L]; [destruct (lt_dec a (rd_to u r)) as [M|M]; [left; exists 0, r; split; [reflexivity|split; assumption]|]|];
      right; intros ([|i] & x & E & H); try (apply N; exists i, x; auto; fail); injection E as <-; destruct H; lia. }
  apply D.
Qed.
Lemma class_of u a : Rows u -> a < length (u_got u) ->
  (OctetRead u a /\ ~ OctetDropped u a /\ ~ OctetLeft u a) \/ (~ OctetRead u a /\ OctetDropped u a /\ ~ OctetLeft u a) \/ (~ OctetRead u a /\ ~ OctetDropped u a /\ OctetLeft u a).
Proof.
  intros R L. unfold OctetRead, OctetDropped, OctetLeft. destruct (in_dec_rd u a) as [I|N].
  - left. assert (a < u_used u) by (destruct I as (i & r & E & H); exact (holds_used _ _ _ _ R E H)). repeat split; auto; [tauto|lia].
  - right. destruct (Nat.lt_ge_cases a (u_used u)) as [U|U]; [left|right]; repeat split; auto; try tauto; lia.
Qed.

(** ** nginx is never past the octets that came *)
Lemma line_end w l : forall k m, match HL.run true true w k l m with HL.ODone j _ | HL.OHDone j _ => (j < k + Z.of_nat (length l))%Z | _ => True end.
Proof.
  induction l as [|c l IH]; intros k m; [exact I|]. cbn [HL.run length]. destruct (HL.step true true w k c m) as [m'|m'|m'|m']; try exact I; try lia.
  specialize (IH (k + 1)%Z m'). destruct (HL.run true true w (k + 1) l m'); try exact I; lia.
Qed.
Lemma lines_end w : forall f pos fs gs n, read_lines f w pos fs = LAll gs n -> (n <= Z.of_nat (length w))%Z.
Proof.
  induction f as [|f IH]; intros pos fs gs n E; [discriminate E|]. cbn [read_lines] in E. pose proof (line_end w (skipn (Z.to_nat pos) w) pos HL.fresh) as P. unfold HL.parse in E.
  destruct (HL.run true true w pos (skipn (Z.to_nat pos) w) HL.fresh) as [m|k m|k m|m] eqn:Q; try discriminate E.
  - destruct (HL.hns m), (HL.hne m), (HL.hvs m), (HL.hve m); try discriminate E. exact (IH _ _ _ _ E).
  - injection E as _ <-. rewrite length_skipn in P. destruct (skipn (Z.to_nat pos) w) eqn:K; [discriminate Q|]. assert (Z.to_nat pos < length w) by (destruct (Nat.lt_ge_cases (Z.to_nat pos) (length w)); [assumption|rewrite skipn_all2 in K by assumption; discriminate K]). lia.
Qed.
Lemma head_end w h : read_head w = Some h -> uh_len h <= length w.
Proof.
  unfold read_head. cbv zeta. destruct (_ =? 0)%Z; [|discriminate]. destruct (SL.r_pos _) as [p|]; [|discriminate]. destruct (SL.r_version _); [|discriminate]. destruct (SL.r_start _); [|discriminate]. destruct (SL.r_end _); [|discriminate].
  destruct (read_lines _ w p []) as [| |fs n] eqn:E; try discriminate. intros [= <-]. apply lines_end in E. cbn. lia.
Qed.
Lemma chunk_end kt l : forall k q sz, match CK.run kt k l q sz with CK.OEnd _ j _ _ => (j <= k + Z.of_nat (length l))%Z | CK.ODone j _ => (j < k + Z.of_nat (length l))%Z | _ => True end.
Proof.
  induction l as [|c l IH]; intros k q sz; cbn [CK.run length]; [lia|]. destruct (CK.step kt q sz c) as [q' sz'| | | ]; try exact I; try lia.
  specialize (IH (k + 1)%Z q' sz'). destruct (CK.run kt (k + 1) l q' sz'); try exact I; lia.
Qed.
Lemma eat_end f a m y f' : eat f a m y f' -> m <= length a.
Proof.
  intros H. destruct H; try (rewrite length_app; lia).
  all: match goal with H : CK.run _ _ ?a ?q ?sz = _ |- _ => pose proof (chunk_end false a 0 q sz) as P; rewrite H in P end; lia.
Qed.

(** ** What one step does to a connection *)
(** [D]: when octets may be dropped. *)
Inductive Moved (D : Prop) (u u' : uconn) : Prop :=
| MvSame : u_rd u' = u_rd u -> u_used u' = u_used u -> More (u_got u) (u_got u') -> Moved D u u'
| MvNew m r : Ends (u_rd u) -> u_rd u' = u_rd u ++ [r] -> r_beg r = u_used u -> (r_end r = None \/ r_end r = Some (u_used u')) -> u_used u' = u_used u + m -> u_got u' = u_got u -> Moved D u u'
| MvOn m l r r' : u_rd u = l ++ [r] -> Ends l -> r_end r = None -> u_rd u' = l ++ [r'] -> r_beg r' = r_beg r -> (r_end r' = None \/ r_end r' = Some (u_used u')) -> u_used u' = u_used u + m -> u_got u' = u_got u -> Moved D u u'
| MvDrop : D -> Ends (u_rd u) -> u' = emptied u -> Moved D u u'.
Lemma at_snoc {T : Type} (l : list T) x i y : nth_error (l ++ [x]) i = Some y -> (i < length l /\ nth_error l i = Some y) \/ (i = length l /\ y = x).
Proof.
  destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [rewrite nth_error_app1 by exact L; auto|]. rewrite nth_error_app2 by exact L. destruct (i - length l) as [|n] eqn:D; [|destruct n; discriminate]. intros [= <-]. right. split; [lia|reflexivity].
Qed.
Lemma snoc_at {T : Type} (l : list T) x : nth_error (l ++ [x]) (length l) = Some x. Proof. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma snoc_old {T : Type} (l : list T) x i y : nth_error l i = Some y -> nth_error (l ++ [x]) i = Some y. Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma ends_at l i r : Ends l -> nth_error l i = Some r -> exists e, r_end r = Some e. Proof. intros E I. pose proof (E r (nth_error_In _ _ I)). destruct (r_end r); [eauto|congruence]. Qed.

Lemma moved_rows D u u' : Moved D u u' -> Rows u -> Rows u'.
Proof.
  intros M [B E O]. destruct M as [Q U _|m r Al Q Bg En U _|m l r r' Q0 Al Op Q Bg En U _|_ Al ->].
  - split; rewrite Q; rewrite ?U; assumption.
  - split; rewrite Q.
    + intros i x I. apply at_snoc in I as [(_ & I)|(_ & ->)]; [specialize (B _ _ I)|]; lia.
    + intros i x e I X. apply at_snoc in I as [(_ & I)|(_ & ->)]; [specialize (E _ _ _ I X); lia|]. destruct En as [En|En]; [congruence|]. assert (e = u_used u') by congruence. lia.
    + intros i j x y L I J. apply at_snoc in I as [(I1 & I)|(I1 & ->)]; apply at_snoc in J as [(J1 & J)|(J1 & ->)]; try lia; [exact (O _ _ _ _ L I J)|]. destruct (ends_at _ _ _ Al I) as (e & X). exists e. split; [exact X|]. specialize (E _ _ _ I X). lia.
  - rewrite Q0 in *. pose proof (B _ _ (snoc_at l r)) as Br. split; rewrite Q.
    + intros i x I. apply at_snoc in I as [(_ & I)|(_ & ->)]; [specialize (B _ _ (snoc_old _ _ _ _ I))|]; lia.
    + intros i x e I X. apply at_snoc in I as [(_ & I)|(_ & ->)]; [specialize (E _ _ _ (snoc_old _ _ _ _ I) X); lia|]. destruct En as [En|En]; [congruence|]. assert (e = u_used u') by congruence. lia.
    + intros i j x y L I J. apply at_snoc in I as [(I1 & I)|(I1 & ->)]; apply at_snoc in J as [(J1 & J)|(J1 & ->)]; try lia; [exact (O _ _ _ _ L (snoc_old _ _ _ _ I) (snoc_old _ _ _ _ J))|].
      subst j. rewrite Bg. exact (O _ _ _ _ L (snoc_old _ _ _ _ I) (snoc_at _ _)).
  - split; cbn [emptied reads u_rd u_used]; [intros i r I; specialize (B _ _ I); lia|intros i r e I X; specialize (E _ _ _ I X); lia|exact O].
Qed.
Lemma moved_got D u u' : Moved D u u' -> length (u_got u) <= length (u_got u').
Proof. intros [_ _ (z & ->)|m r _ _ _ _ _ ->|m l r r' _ _ _ _ _ _ _ ->|_ _ ->]; [rewrite length_app; lia|lia|lia|cbn; lia]. Qed.
Lemma moved_in D u u' a : Moved D u u' -> InRd u a -> InRd u' a.
Proof.
  intros M (i & x & I & H). unfold InRd, Holds, rd_to in *. destruct M as [Q U _|m r Al Q Bg En U _|m l r r' Q0 Al Op Q Bg En U _|_ Al ->].
  - exists i, x. rewrite Q, U. auto.
  - exists i, x. rewrite Q. split; [exact (snoc_old _ _ _ _ I)|]. destruct (ends_at _ _ _ Al I) as (e & X). rewrite X in *. exact H.
  - rewrite Q0 in I. rewrite Q. apply at_snoc in I as [(_ & I)|(-> & ->)].
    + exists i, x. split; [exact (snoc_old _ _ _ _ I)|]. destruct (ends_at _ _ _ Al I) as (e & X). rewrite X in *. exact H.
    + exists (length l), r'. split; [apply snoc_at|]. rewrite Op in H. rewrite Bg. destruct En as [-> | ->]; lia.
  - exists i, x. split; [exact I|]. destruct (ends_at _ _ _ Al I) as (e & X). rewrite X in *. exact H.
Qed.
Lemma moved_back D u u' a : Moved D u u' -> InRd u' a -> InRd u a \/ u_used u <= a < u_used u'.
Proof.
  intros M (i & x & I & H). unfold InRd, Holds, rd_to in *. destruct M as [Q U _|m r Al Q Bg En U _|m l r r' Q0 Al Op Q Bg En U _|_ Al ->].
  - rewrite Q in I. rewrite U in H. left. eauto.
  - rewrite Q in I. apply at_snoc in I as [(_ & I)|(_ & ->)].
    + left. exists i, x. split; [exact I|]. destruct (ends_at _ _ _ Al I) as (e & X). rewrite X in *. exact H.
    + right. rewrite Bg in H. destruct En as [En|En]; rewrite En in H; exact H.
  - rewrite Q in I. rewrite Q0. apply at_snoc in I as [(_ & I)|(_ & ->)].
    + left. exists i, x. split; [exact (snoc_old _ _ _ _ I)|]. destruct (ends_at _ _ _ Al I) as (e & X). rewrite X in *. exact H.
    + assert (H' : r_beg r <= a < u_used u') by (rewrite <- Bg; destruct En as [En|En]; rewrite En in H; exact H). destruct (Nat.lt_ge_cases a (u_used u)); [left|right; lia].
      exists (length l), r. rewrite snoc_at, Op. split; [reflexivity|lia].
  - left. exists i, x. split; [exact I|]. destruct (ends_at _ _ _ Al I) as (e & X). rewrite X in *. exact H.
Qed.
Lemma moved_new D u u' a : Rows u -> Moved D u u' -> u_used u <= a < u_used u' -> InRd u' a \/ (D /\ u' = emptied u).
Proof.
  intros R M L. destruct M as [Q U _|m r Al Q Bg En U _|m l r r' Q0 Al Op Q Bg En U _|Dr Al ->]; [lia| | |auto]; left; unfold InRd, Holds, rd_to; rewrite Q.
  - exists (length (u_rd u)), r. rewrite snoc_at, Bg. split; [reflexivity|]. destruct En as [-> | ->]; exact L.
  - exists (length l), r'. rewrite snoc_at, Bg. split; [reflexivity|]. assert (r_beg r <= u_used u) by (apply (ro_beg _ R (length l)); rewrite Q0; apply snoc_at). destruct En as [-> | ->]; lia.
Qed.
Lemma moved_used D u u' : Moved D u u' -> u_used u <= u_used u'.
Proof. intros [_ -> _|m r _ _ _ _ -> _|m l r r' _ _ _ _ _ _ -> _|_ _ ->]; cbn; lia. Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pbody cd host).
Local Abbreviation Prun := (pbody_run cd host).
Local Abbreviation px_runs R := (go_runs _ _ (pbody_good _ _ _ R)).
Local Abbreviation step0 := (pstep cd host).

(** nginx keeps a connection behind a response without a body, and forgets the
    buffer. *)
Definition Leaves (p p' : pst) (k : nat) (u : uconn) : Prop :=
  bare_last u /\ nth_error (p_cs p') k = Some (emptied u) /\ p_tx p' = None /\ exists no x, p_tx p = Some (Tx no x (length x) (TDone k false)).

Lemma same_moved D u : Moved D u u. Proof. apply MvSame; [reflexivity|reflexivity|apply more_refl]. Qed.
Lemma step_moved0 p p' : Runs p -> step0 p p' -> forall k u, nth_error (p_cs p) k = Some u -> exists u', nth_error (p_cs p') k = Some u' /\ Moved (Leaves p p' k u) u u'.
Proof.
  intros Ru S.
  assert (Same : forall p', p_cs p' = p_cs p -> forall k u, nth_error (p_cs p) k = Some u -> exists u', nth_error (p_cs p') k = Some u' /\ Moved (Leaves p p' k u) u u') by (intros q Q k u E; exists u; rewrite Q; split; [exact E|apply same_moved]).
  assert (Set1 : forall q j v v', nth_error (p_cs p) j = Some v -> p_cs q = setn j v' (p_cs p) -> Moved (Leaves p q j v) v v' -> forall k u, nth_error (p_cs p) k = Some u -> exists u', nth_error (p_cs q) k = Some u' /\ Moved (Leaves p q k u) u u').
  { intros q j v v' Ev Q M k u E. rewrite Q. destruct (Nat.eq_dec k j) as [->|N]; [exists v'; split; [exact (setn_at _ _ _ _ Ev)|congruence]|exists u; rewrite setn_off by exact N; split; [exact E|apply same_moved]]. }
  assert (Tx1 : forall j v x, nth_error (p_cs p) j = Some v -> p_tx p = Some x -> tx_on (Some x) = Some j -> On x v) by (intros j v x Ev Et On; destruct (Ru _ _ Ev) as [A _]; rewrite Et in A; exact (proj1 (A _ eq_refl On))).
  destruct S; try (apply Same; reflexivity); try (eapply Set1; [eassumption|reflexivity|]; try (apply MvSame; [reflexivity|reflexivity|cbn; auto using more_refl, more_app]; fail)).
  - (* a new connection *) intros k u E. exists u. split; [exact (more_nth _ _ _ _ (more_app _ _) E)|apply same_moved].
  - (* 103 *) destruct (Tx1 _ _ _ H eq_refl eq_refl) as (_ & _ & Al). eapply MvNew; [exact Al|reflexivity|reflexivity|right; reflexivity|reflexivity|reflexivity].
  - (* the head *) destruct (Tx1 _ _ _ H eq_refl eq_refl) as (_ & _ & Al). eapply MvNew; [exact Al|reflexivity|reflexivity|cbn; destruct (over f); auto|reflexivity|reflexivity].
  - (* the body *) destruct (Tx1 _ _ _ H eq_refl eq_refl) as (_ & _ & l & r & Q & Al & Op & _). destruct (over f').
    + eapply MvOn; [exact Q|exact Al|exact Op|cbn [reads u_rd]; rewrite Q, fin_snoc, Op; reflexivity|reflexivity|right; reflexivity|reflexivity|reflexivity].
    + eapply MvOn; [exact Q|exact Al|exact Op|exact Q|reflexivity|left; exact Op|reflexivity|reflexivity].
  - (* the end of the connection *) destruct (Tx1 _ _ _ H eq_refl eq_refl) as (_ & _ & l & r & Q & Al & Op & _).
    eapply (MvOn _ _ _ 0); [exact Q|exact Al|exact Op|cbn [closed reads u_rd]; rewrite Q, fin_snoc, Op; reflexivity|reflexivity|right; cbn; rewrite Nat.add_0_r; reflexivity|reflexivity|reflexivity].
  - (* left *) destruct (Tx1 _ _ _ H eq_refl eq_refl) as (_ & Al). apply MvDrop; [|exact Al|reflexivity]. split; [exact H0|]. split; [exact (setn_at _ _ _ _ H)|]. split; [reflexivity|]. exists no, x. reflexivity.
Qed.
Lemma step_moved p p' : Prun p -> Pstep p p' -> forall k u, nth_error (p_cs p) k = Some u -> exists u', nth_error (p_cs p') k = Some u' /\ Moved (Leaves p p' k u) u u'.
Proof.
  intros R S k u E. destruct (conns_shadow _ _ _ _ S) as [(C & _)|(p1 & S1 & C & T)]; rewrite C; [exists u; split; [exact E|apply same_moved]|]. destruct (step_moved0 _ _ (px_runs R) S1 _ _ E) as (u' & E' & M). exists u'. split; [exact E'|]. unfold Leaves in *. rewrite C, T. exact M.
Qed.
Lemma new_conn0 p p' : step0 p p' -> forall k u, nth_error (p_cs p') k = Some u -> nth_error (p_cs p) k = None -> u_rd u = [] /\ u_got u = [].
Proof.
  intros S k u E N. apply nth_error_None in N. assert (L : k < length (p_cs p')) by (apply nth_error_Some; congruence).
  destruct S; cbn [p_cs] in *; rewrite ?setn_len in L; try lia. rewrite nth_error_app2 in E by exact N. destruct (k - length cs) as [|z]; [|destruct z; discriminate E]. injection E as <-. auto.
Qed.
Lemma new_conn p p' : Pstep p p' -> forall k u, nth_error (p_cs p') k = Some u -> nth_error (p_cs p) k = None -> u_rd u = [] /\ u_got u = [].
Proof. intros S k u. destruct (conns_shadow _ _ _ _ S) as [(-> & _)|(p1 & S1 & -> & _)]; [congruence|exact (new_conn0 _ _ S1 k u)]. Qed.
Theorem px_rows p : Prun p -> forall k u, nth_error (p_cs p) k = Some u -> Rows u.
Proof.
  induction 1 as [|p p' R IH S]; [intros [|k] u E; discriminate E|]. intros k u' E. destruct (nth_error (p_cs p) k) as [u|] eqn:Eu.
  - destruct (step_moved _ _ R S _ _ Eu) as (v & Ev & M). assert (v = u') as -> by congruence. exact (moved_rows _ _ _ M (IH _ _ Eu)).
  - destruct (new_conn _ _ S _ _ E Eu) as (Q & _). split; rewrite Q; intros [|i]; discriminate.
Qed.

Theorem px_reach p : Prun p -> forall k u, nth_error (p_cs p) k = Some u -> u_used u <= length (u_got u).
Proof.
  induction 1 as [|p p' R IH S]; [intros [|k] u E; discriminate E|].
  assert (St : forall cs j v v', (forall k u, nth_error cs k = Some u -> u_used u <= length (u_got u)) -> nth_error cs j = Some v -> (u_used v <= length (u_got v) -> u_used v' <= length (u_got v')) -> forall k u, nth_error (setn j v' cs) k = Some u -> u_used u <= length (u_got u)).
  { intros cs j v v' A E H k u F. destruct (setn_find _ _ _ _ _ _ E F) as [(_ & ->)|(_ & G)]; [exact (H (A _ _ E))|exact (A _ _ G)]. }
  destruct (conns_shadow _ _ _ _ S) as [(-> & _)|(p1 & S1 & -> & _)]; [exact IH|]. clear S R. destruct S1; cbn [p_cs] in *; try exact IH; try (eapply St; [exact IH|eassumption|]; intros U0; try exact U0; cbn [reads closed emptied u_used u_got]).
  - intros k u E. destruct (Nat.lt_ge_cases k (length cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (IH _ _ E)|]. rewrite nth_error_app2 in E by exact L. destruct (k - length cs) as [|z]; [|destruct z; discriminate E]. injection E as <-. cbn. lia.
  - rewrite length_app. lia.
  - match goal with H : read_head (there u) = Some h |- _ => pose proof (head_end _ _ H) as L end. unfold there in L. rewrite length_skipn in L. lia.
  - match goal with H : read_head (there u) = Some h |- _ => pose proof (head_end _ _ H) as L end. unfold there in L. rewrite length_skipn in L. lia.
  - match goal with H : eat _ _ _ _ _ |- _ => pose proof (eat_end _ _ _ _ _ H) as L end. unfold there in L. rewrite length_skipn in L. lia.
  - lia.
  - unfold there. rewrite length_skipn. lia.
Qed.

(** ** The three classes *)
Theorem octet_class p k u a : Prun p -> nth_error (p_cs p) k = Some u -> a < length (u_got u) ->
  (OctetRead u a /\ ~ OctetDropped u a /\ ~ OctetLeft u a) \/ (~ OctetRead u a /\ OctetDropped u a /\ ~ OctetLeft u a) \/ (~ OctetRead u a /\ ~ OctetDropped u a /\ OctetLeft u a).
Proof. intros R E. exact (class_of _ _ (px_rows _ R _ _ E)). Qed.
Theorem read_once p k u a i j r r' : Prun p -> nth_error (p_cs p) k = Some u -> nth_error (u_rd u) i = Some r -> nth_error (u_rd u) j = Some r' -> Holds u r a -> Holds u r' a -> i = j.
Proof.
  intros R E. pose proof (px_rows _ R _ _ E) as Ro. assert (W : forall i j r r', i < j -> nth_error (u_rd u) i = Some r -> nth_error (u_rd u) j = Some r' -> Holds u r a -> Holds u r' a -> False).
  { intros i0 j0 x y L I J H1 H2. destruct (ro_ord _ Ro _ _ _ _ L I J) as (e & Q & Le). unfold Holds, rd_to in *. rewrite Q in H1. lia. }
  intros I J H1 H2. destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [destruct (W _ _ _ _ L I J H1 H2)|exact L|destruct (W _ _ _ _ L J I H2 H1)].
Qed.

Section STEP.
Variables (p p' : pst) (k : nat) (u u' : uconn) (R : Prun p) (S : Pstep p p') (E : nth_error (p_cs p) k = Some u) (E' : nth_error (p_cs p') k = Some u').
Lemma this_moved : Moved (Leaves p p' k u) u u'. Proof using R S E E'. destruct (step_moved _ _ R S _ _ E) as (v & Ev & M). congruence. Qed.
Theorem read_stays a : OctetRead u a -> OctetRead u' a.
Proof using R S E E'. intros (L & I). pose proof (moved_got _ _ _ this_moved). split; [lia|exact (moved_in _ _ _ _ this_moved I)]. Qed.
Theorem dropped_stays a : OctetDropped u a -> OctetDropped u' a.
Proof using R S E E'.
  intros (L & U & N). pose proof (moved_got _ _ _ this_moved). pose proof (moved_used _ _ _ this_moved). split; [lia|]. split; [lia|]. intros I. destruct (moved_back _ _ _ _ this_moved I) as [I'|I']; [exact (N I')|lia].
Qed.
Theorem left_next a : OctetLeft u a -> OctetLeft u' a \/ OctetRead u' a \/ OctetDropped u' a.
Proof using R S E E'.
  intros (U & L). pose proof (moved_got _ _ _ this_moved). destruct (class_of u' a (px_rows _ (PBS _ _ _ _ R S) _ _ E')) as [(A & _)|[(_ & A & _)|(_ & _ & A)]]; [lia|auto|auto|auto].
Qed.
(** Octets by which [u_used] grew are read, or they were left. *)
Theorem grown a : u_used u <= a < u_used u' -> InRd u' a \/ Leaves p p' k u.
Proof using R S E E'. intros L. destruct (moved_new _ _ _ _ (px_rows _ R _ _ E) this_moved L) as [I|(D & _)]; auto. Qed.
Theorem drop_only a : OctetDropped u' a -> OctetDropped u a \/ (OctetLeft u a /\ u' = emptied u /\ Leaves p p' k u).
Proof using R S E E'.
  intros (L & U & N). pose proof (px_reach _ R _ _ E) as Re. destruct (Nat.lt_ge_cases a (u_used u)) as [B|B].
  - left. split; [lia|]. split; [exact B|]. intros I. exact (N (moved_in _ _ _ _ this_moved I)).
  - right. destruct (moved_new _ _ _ _ (px_rows _ R _ _ E) this_moved (conj B U)) as [I|(D & Q)]; [contradiction|]. split; [|split; [exact Q|exact D]]. rewrite Q in L. split; [exact B|exact L].
Qed.
(** That step drops all that was left, and nothing else. *)
Theorem leave_drops a : Leaves p p' k u -> OctetDropped u' a <-> OctetDropped u a \/ OctetLeft u a.
Proof using R S E E'.
  intros (_ & Q & _ & no & x & Et). assert (u' = emptied u) as Eu by congruence. split; [intros D; destruct (drop_only _ D) as [|(D' & _)]; auto|].
  intros [D|(B & L)]; [exact (dropped_stays _ D)|]. rewrite Eu. pose proof (px_rows _ R _ _ E) as Ro. split; [exact L|]. split; [cbn; unfold there; rewrite length_skipn; lia|]. intros (i & r & I & H).
  destruct (px_runs R _ _ E) as [A _]. destruct (A _ Et ltac:(rewrite Et; reflexivity)) as (O & _). destruct O as (_ & Al). destruct (ends_at _ _ _ Al I) as (e & X). pose proof (ro_end _ Ro _ _ _ I X). unfold Holds, rd_to in H. rewrite X in H. lia.
Qed.
End STEP.
End PROXY.
