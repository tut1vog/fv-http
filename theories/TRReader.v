(** * SD-2.0-III: what the client takes the messages for (SD2-25, SD2-26)

    One HTTP/1.1 connection to the client.  The gateway writes messages;
    the client reads responses by their own octets and files them under
    its requests, in order.

    - [Agree]: the client's [k]-th response is the gateway's [k]-th
      message.  [agree_iff]: exactly if each message read is whole, is
      for the exchange whose turn it is, and says its own kind and
      length.
    - [second_final]: once a second final response to an exchange is
      read, [Agree] fails.  Which filing went wrong is not said: it may
      be an earlier one.  [agree_lives]: if everything was read and
      agrees, and nothing was given up, every exchange lived its life.
    - [client_right]: with the core and [Agree], the client files no
      octet that an origin made of another request.  [foreign_exact]:
      with the core alone, that can still go wrong, and in one way: an
      octet put to one exchange is filed under another. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Reader.
Context {B U : Type}.
Variables (parse : nat -> list B -> option (bool * nat)) (u0 : U) (ustep : U -> turn -> U -> Prop).
Hypothesis Ulaid : forall u h, URun u0 ustep u h -> Happened h.
Hypothesis Uquiet : forall u h, URun u0 ustep u h -> Forall quiet (deeds h) /\ convs h = [].
(** A response ends where its own octets say. *)
Hypothesis P_in : forall j l f n, parse j l = Some (f, n) -> 0 < n <= len l.
Hypothesis P_more : forall j l f n l', parse j l = Some (f, n) -> parse j (l ++ l') = Some (f, n).
Hypothesis P_own : forall j l f n, parse j l = Some (f, n) -> parse j (firstn n l) = Some (f, n).
Local Abbreviation Exec := (Exec parse u0 ustep).
Local Abbreviation ev := (@ev B).

(** ** The messages, as the gateway wrote them *)
Record msgd := Msg { m_to : nat; m_last : bool; m_from : nat; m_end : nat; m_whole : bool }.
Record writer := Wr { w_done : list msgd; w_cur : option (nat * bool * nat); w_pos : nat; w_ok : bool }.
Definition writes_on (w : writer) (e : ev) : writer := let (d, c, p, k) := w in match e with
  | ECommit (Open i l _) => match c with None => Wr d (Some (i, l, p)) p k | Some _ => Wr d c p false end
  | ECommit (Close i) => match c with Some (j, l, a) => if j =? i then Wr (d ++ [Msg j l a p true]) None p k else Wr d c p false | None => Wr d c p false end
  | ECommit (Abort i) => match c with Some (j, l, a) => if j =? i then Wr (d ++ [Msg j l a p false]) None p k else w | None => w end
  | EPut i _ bs _ => Wr d c (p + len bs) (k && match c with Some (j, _, _) => j =? i | None => false end)
  | _ => w end.
Definition written (t : list ev) : writer := fold_left writes_on t (Wr [] None 0 true).
(** One message at a time on the connection, and no octet outside. *)
Definition Serial (t : list ev) : Prop := w_ok (written t) = true.
Lemma written_snoc t e : written (t ++ [e]) = writes_on (written t) e.
Proof. unfold written. now rewrite fold_left_app. Qed.
Lemma ok_on w e : w_ok (writes_on w e) = true -> w_ok w = true.
Proof. destruct w as [d c p k]. destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; cbn; auto; destruct c as [[[j0 l0] a0]|]; try destruct (j0 =? i); cbn; try congruence; auto; now intros [? _]%andb_true_iff. Qed.
Lemma serial_before t e : Serial (t ++ [e]) -> Serial t.
Proof. unfold Serial. rewrite written_snoc. apply ok_on. Qed.
Lemma bytes_snoc (t : list ev) e : bytes_of (t ++ [e]) = bytes_of t ++ bytes_of [e].
Proof. apply flat_map_app. Qed.
Lemma files_snoc (t : list ev) e : files (t ++ [e]) = files t ++ files [e].
Proof. apply flat_map_app. Qed.
Definition before (d : list msgd) (k : nat) : nat := match k with 0 => 0 | S k => match nth_error d k with Some m => m_end m | None => 0 end end.
Record Chain (t : list ev) (w : writer) : Prop := {
  ch_pos : w_pos w = len (bytes_of t);
  ch_done : forall k m, nth_error (w_done w) k = Some m -> m_from m = before (w_done w) k /\ m_from m <= m_end m <= w_pos w;
  ch_cur : match w_cur w with Some (_, _, a) => a = before (w_done w) (len (w_done w)) /\ a <= w_pos w | None => w_pos w = before (w_done w) (len (w_done w)) end }.
Lemma before_old d m k : k <= len d -> before (d ++ [m]) k = before d k.
Proof. destruct k as [|k]; [reflexivity|]. intros L. cbn. now rewrite nth_error_app1 by lia. Qed.
Lemma before_end d m : before (d ++ [m]) (len (d ++ [m])) = m_end m.
Proof. rewrite length_app, Nat.add_comm. cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma chain_close t e d j l a p k b w' : Chain t (Wr d (Some (j, l, a)) p k) -> bytes_of [e] = [] -> w' = Wr (d ++ [Msg j l a p b]) None p k -> Chain (t ++ [e]) w'.
Proof.
  intros [C1 C2 [C3 C4]] E ->. cbn [w_pos w_done w_cur] in *. constructor; cbn [w_pos w_done w_cur].
  - now rewrite bytes_snoc, E, app_nil_r.
  - intros n m N. destruct (Nat.lt_ge_cases n (len d)) as [L|L]; [rewrite nth_error_app1 in N by exact L; rewrite before_old by lia; exact (C2 _ _ N)|]. rewrite nth_error_app2 in N by exact L. destruct (n - len d) as [|q] eqn:Q; [|destruct q; discriminate N]. injection N as <-. assert (n = len d) as -> by lia. rewrite before_old by lia. cbn. auto.
  - now rewrite before_end.
Qed.
Theorem chain t : Serial t -> Chain t (written t).
Proof.
  induction t as [|e t IH] using rev_ind; intros S.
  - constructor; [reflexivity|intros k m N; destruct k; discriminate N|reflexivity].
  - specialize (IH (serial_before _ _ S)). unfold Serial in S. rewrite written_snoc in *. destruct (written t) as [d c p k]. pose proof IH as [C1 C2 C3]. cbn [w_pos w_done w_cur w_ok] in *.
    assert (Same : forall w', bytes_of [e] = [] -> w' = Wr d c p k -> Chain (t ++ [e]) w') by (intros w' E ->; constructor; cbn [w_pos w_done w_cur]; [now rewrite bytes_snoc, E, app_nil_r|assumption..]).
    destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; cbn [writes_on] in *; try (apply Same; reflexivity).
    + destruct c as [[[j l0] a]|]; [discriminate S|]. constructor; cbn [w_pos w_done w_cur]; [now rewrite bytes_snoc, app_nil_r|exact C2|rewrite C3; split; lia].
    + destruct c as [[[j l0] a]|]; [|discriminate S]. destruct (j =? i); [|discriminate S]. eapply chain_close; [exact IH|reflexivity|reflexivity].
    + destruct c as [[[j l0] a]|]; [|apply Same; reflexivity]. destruct (j =? i); [|apply Same; reflexivity]. eapply chain_close; [exact IH|reflexivity|reflexivity].
    + cbn [w_ok] in S. apply andb_true_iff in S as [_ S]. destruct c as [[[j l0] a]|]; [|discriminate S]. constructor; cbn [w_pos w_done w_cur].
      * rewrite bytes_snoc, length_app, C1. cbn. now rewrite app_nil_r.
      * intros q m N. destruct (C2 _ _ N). split; [assumption|lia].
      * destruct C3. split; [assumption|lia].
Qed.

(** ** What the client files *)
Lemma gone_app l l' : gone (l ++ l') = gone l + gone l'.
Proof. unfold gone. now rewrite map_app, list_sum_app. Qed.
Theorem file_says t u : Exec t u -> forall k j f n, nth_error (files t) k = Some (j, f, n) -> j = asked (firstn k (files t)) /\ parse j (skipn (gone (firstn k (files t))) (bytes_of t)) = Some (f, n).
Proof.
  assert (More : forall (D z : list B) j g f n, parse j (skipn g D) = Some (f, n) -> parse j (skipn g (D ++ z)) = Some (f, n)).
  { intros D z j g f n E. pose proof (P_in _ _ _ _ E) as L. rewrite length_skipn in L. rewrite skipn_app. replace (g - len D) with 0 by lia. now apply P_more. }
  assert (Old : forall t e, (forall k j f n, nth_error (files t) k = Some (j, f, n) -> j = asked (firstn k (files t)) /\ parse j (skipn (gone (firstn k (files t))) (bytes_of t)) = Some (f, n)) ->
    forall k j f n, nth_error (files t) k = Some (j, f, n) -> j = asked (firstn k (files (t ++ [e]))) /\ parse j (skipn (gone (firstn k (files (t ++ [e])))) (bytes_of (t ++ [e]))) = Some (f, n)).
  { intros t0 e H k j f n N. assert (L : k < len (files t0)) by (apply nth_error_Some; congruence). rewrite files_snoc, firstn_app, bytes_snoc. replace (k - len (files t0)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. destruct (H _ _ _ _ N) as [E1 E2]. split; [exact E1|now apply More]. }
  induction 1 as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f0 n0 X IH P]; intros k j f n E; [destruct k; discriminate E|..].
  1-3: rewrite files_snoc in E; cbn [files flat_map] in E; rewrite app_nil_r in E; exact (Old _ _ IH _ _ _ _ E).
  rewrite files_snoc in E. cbn [files flat_map app] in E. destruct (Nat.lt_ge_cases k (len (files t))) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (Old _ _ IH _ _ _ _ E)|].
  rewrite nth_error_app2 in E by exact L. destruct (k - len (files t)) as [|q] eqn:Q; [|destruct q; discriminate E]. injection E as <- <- <-. assert (k = len (files t)) as -> by lia. rewrite files_snoc, firstn_app, firstn_all, Nat.sub_diag, bytes_snoc. cbn [firstn files bytes_of flat_map]. rewrite !app_nil_r. auto.
Qed.
(** The client's [k]-th response is the gateway's [k]-th message: for the
    same exchange, of the same kind, from and to the same octet. *)
Definition Agree (t : list ev) : Prop := forall k j f n, nth_error (files t) k = Some (j, f, n) ->
  exists m, nth_error (w_done (written t)) k = Some m /\ m_whole m = true /\ m_to m = j /\ m_last m = f /\ m_from m = gone (firstn k (files t)) /\ m_end m = m_from m + n.
(** The message is whole; it is for the exchange whose turn it is, by the
    final messages before it; and its own octets say its kind and length. *)
Definition Fit (t : list ev) (k : nat) : Prop := exists m, nth_error (w_done (written t)) k = Some m /\ m_whole m = true /\ m_to m = finals (map m_last (firstn k (w_done (written t)))) /\
  parse (m_to m) (slice (m_from m) (m_end m - m_from m) (bytes_of t)) = Some (m_last m, m_end m - m_from m).
Lemma firstn_S {A} (l : list A) k x : nth_error l k = Some x -> firstn (S k) l = firstn k l ++ [x].
Proof. revert k. induction l as [|y l IH]; intros [|k] E; try discriminate E; [now injection E as ->|]. cbn in *. now rewrite (IH _ E). Qed.
Lemma firstn_nth {A} (l : list A) k n : k < n -> nth_error (firstn n l) k = nth_error l k.
Proof. intros L. rewrite nth_error_firstn. now rewrite (proj2 (Nat.ltb_lt _ _) L). Qed.
Lemma kinds_same t n : (forall k, k < n -> forall j f z, nth_error (files t) k = Some (j, f, z) -> exists m, nth_error (w_done (written t)) k = Some m /\ m_last m = f) -> n <= len (files t) ->
  map (fun x => snd (fst x)) (firstn n (files t)) = map m_last (firstn n (w_done (written t))).
Proof.
  induction n as [|n IH]; intros H L; [reflexivity|]. destruct (nth_error (files t) n) as [[[j f] z]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (H n (Nat.lt_succ_diag_r n) _ _ _ E) as (m & N & K).
  rewrite (firstn_S _ _ _ E), (firstn_S _ _ _ N), !map_app, IH by (intros; try apply (H k ltac:(lia) _ _ _ H1); lia). cbn. now rewrite K.
Qed.
Theorem agree_iff t u : Exec t u -> Serial t -> (Agree t <-> forall k, k < len (files t) -> Fit t k).
Proof.
  intros X S. pose proof (file_says _ _ X) as F. pose proof (chain _ S) as [C1 C2 _]. split.
  - intros A k L. destruct (nth_error (files t) k) as [[[j f] n]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (A _ _ _ _ E) as (m & N & W & T & K & Fr & En). destruct (F _ _ _ _ E) as [J P]. exists m. split; [exact N|]. split; [exact W|].
    assert (Q : map (fun x => snd (fst x)) (firstn k (files t)) = map m_last (firstn k (w_done (written t)))). { apply kinds_same; [|lia]. intros k0 L0 j0 f0 z0 E0. destruct (A _ _ _ _ E0) as (m0 & N0 & _ & _ & K0 & _). eauto. }
    split; [rewrite T, J; unfold asked; now rewrite Q|]. replace (m_end m - m_from m) with n by lia. rewrite T, K, Fr. unfold slice. exact (P_own _ _ _ _ P).
  - intros H k. induction k as [k IH] using lt_wf_ind. intros j f n E. assert (L : k < len (files t)) by (apply nth_error_Some; congruence). destruct (H _ L) as (m & N & W & T & P). destruct (F _ _ _ _ E) as [J P'].
    assert (Q : map (fun x => snd (fst x)) (firstn k (files t)) = map m_last (firstn k (w_done (written t)))). { apply kinds_same; [|lia]. intros k0 L0 j0 f0 z0 E0. destruct (IH _ L0 _ _ _ E0) as (m0 & N0 & _ & _ & K0 & _). eauto. }
    assert (Tj : m_to m = j) by (rewrite T, J; unfold asked; now rewrite Q). destruct (C2 _ _ N) as [Fr Le].
    assert (G : m_from m = gone (firstn k (files t))).
    { rewrite Fr. destruct k as [|k]; [reflexivity|]. destruct (nth_error (files t) k) as [[[j0 f0] n0]|] eqn:E0; [|apply nth_error_None in E0; lia]. destruct (IH k ltac:(lia) _ _ _ E0) as (m0 & N0 & _ & _ & _ & Fr0 & En0). cbn [before]. rewrite N0, (firstn_S _ _ _ E0), gone_app, <- Fr0, En0. cbn. lia. }
    assert (P2 : parse j (skipn (gone (firstn k (files t))) (bytes_of t)) = Some (m_last m, m_end m - m_from m)).
    { rewrite <- G, <- Tj, <- (firstn_skipn (m_end m - m_from m) (skipn (m_from m) (bytes_of t))). apply P_more. exact P. }
    rewrite P2 in P'. injection P' as <- <-. exists m. repeat split; try assumption. lia.
Qed.

(** ** Life, as the client sees it (SD2-25) *)
Lemma finals_app a b : finals (a ++ b) = finals a + finals b.
Proof. unfold finals. now rewrite filter_app, length_app. Qed.
Lemma finals_grow (d : list msgd) k k' m : k < k' -> nth_error d k = Some m -> m_last m = true -> k' <= len d -> finals (map m_last (firstn k d)) < finals (map m_last (firstn k' d)).
Proof.
  intros L N F _. replace k' with (S k + (k' - S k)) by lia. rewrite <- (firstn_skipn (S k) (firstn (S k + (k' - S k)) d)), firstn_firstn, Nat.min_l by lia. rewrite (firstn_S _ _ _ N), !map_app, !finals_app. cbn. rewrite F. cbn. lia.
Qed.
Theorem final_once t u k k' m m' : Exec t u -> Serial t -> Agree t -> k < k' < len (files t) -> nth_error (w_done (written t)) k = Some m -> nth_error (w_done (written t)) k' = Some m' -> m_last m = true -> m_to m < m_to m'.
Proof.
  intros X S A L N N' F. pose proof (proj1 (agree_iff _ _ X S) A) as H. destruct (H k ltac:(lia)) as (m1 & E1 & _ & T1 & _). destruct (H k' ltac:(lia)) as (m2 & E2 & _ & T2 & _). rewrite N in E1. rewrite N' in E2. injection E1 as <-. injection E2 as <-. rewrite T1, T2. apply (finals_grow _ _ _ m); try assumption; try lia. enough (k' < len (w_done (written t))) by lia. apply nth_error_Some. congruence.
Qed.
(** Once a second final response to an exchange is read, the client's
    filing as a whole no longer agrees; an earlier one may be at fault. *)
Corollary second_final t u k k' m m' : Exec t u -> Serial t -> k < k' < len (files t) -> nth_error (w_done (written t)) k = Some m -> nth_error (w_done (written t)) k' = Some m' -> m_last m = true -> m_to m = m_to m' -> ~ Agree t.
Proof. intros X S L N N' F E A. pose proof (final_once _ _ _ _ _ _ X S A L N N' F). lia. Qed.

(** ** Whose octets the client files *)
Theorem cells t u : Exec t u -> forall s, Laid (base (tale_of t)) s -> len (st_out s) = len (bytes_of t) /\ (Serial t ->
  (forall k m p i z, nth_error (w_done (written t)) k = Some m -> m_from m <= p < m_end m -> nth_error (st_out s) p = Some (i, z) -> i = m_to m) /\
  (forall j l a p i z, w_cur (written t) = Some (j, l, a) -> a <= p -> nth_error (st_out s) p = Some (i, z) -> i = j)).
Proof.
  intros X. induction X as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f n X IH P]; intros s L.
  - apply laid_state in L. injection L as <-. split; [reflexivity|]. intros _. split; [intros k m p i z E; destruct k; discriminate E|intros j l a p i z E; discriminate E].
  - assert (Xn : Exec (t ++ [EUp x]) u') by (econstructor; eassumption). pose proof L as L'. rewrite tale_app, base_app in L'. inversion L' as [E|h y sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb.
    destruct (Uquiet _ _ (exec_up _ _ _ _ _ Xn)) as [Q _]. rewrite ups_app, deeds_app in Q. cbn [ups flat_map app] in Q. rewrite deeds_one in Q. apply Forall_app in Q as [_ Q].
    rewrite (quiet_out _ _ _ Q Pl), bytes_snoc, app_nil_r. destruct (IH _ La) as [I1 I2]. split; [exact I1|]. intros S. rewrite written_snoc. destruct (written t) eqn:W. cbn [writes_on]. rewrite <- W in *. apply I2. exact (serial_before _ _ S).
  - rewrite tale_app, base_app in L. cbn in L. rewrite app_nil_r in L. destruct (IH _ L) as [I1 I2]. rewrite bytes_snoc, app_nil_r. split; [exact I1|]. intros S. pose proof (serial_before _ _ S) as S'. destruct (I2 S') as [I3 I4]. pose proof (chain _ S') as [C1 C2 C3]. unfold Serial in S. rewrite written_snoc in *.
    destruct (written t) as [d cu p k]. cbn [w_done w_cur w_pos] in *. assert (Hl : forall q i z, nth_error (st_out s) q = Some (i, z) -> q < p) by (intros q i z E; rewrite C1, <- I1; apply nth_error_Some; congruence).
    assert (Cl : forall j l a b, cu = Some (j, l, a) -> forall k0 m q i z, nth_error (d ++ [Msg j l a p b]) k0 = Some m -> m_from m <= q < m_end m -> nth_error (st_out s) q = Some (i, z) -> i = m_to m).
    { intros j l a b -> k0 m q i z E Lq Eo. destruct (Nat.lt_ge_cases k0 (len d)) as [Lk|Lk]; [rewrite nth_error_app1 in E by exact Lk; exact (I3 _ _ _ _ _ E Lq Eo)|]. rewrite nth_error_app2 in E by exact Lk. destruct (k0 - len d) as [|r]; [|destruct r; discriminate E]. injection E as <-. cbn in *. exact (I4 _ _ _ _ _ _ eq_refl (proj1 Lq) Eo). }
    destruct c as [i l s0|i|i|i]; cbn [writes_on w_ok] in *.
    + destruct cu as [[[j l0] a]|]; [discriminate S|]. cbn [w_done w_cur]. split; [exact I3|]. intros j l1 a q i1 z [= <- <- <-] Lq Eo. specialize (Hl _ _ _ Eo). lia.
    + destruct cu as [[[j l0] a]|]; [|discriminate S]. destruct (j =? i); [|discriminate S]. cbn [w_done w_cur]. split; [exact (Cl _ _ _ _ eq_refl)|discriminate].
    + destruct cu as [[[j l0] a]|]; [|auto]. destruct (j =? i); [|auto]. cbn [w_done w_cur]. split; [exact (Cl _ _ _ _ eq_refl)|discriminate].
    + auto.
  - rewrite tale_app, base_app in L. inversion L as [E|h y0 sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb. destruct (IH _ La) as [I1 I2].
    assert (O : exists w, st_out s = st_out y0 ++ w /\ len w = len bs /\ forall z, In z w -> fst z = i).
    { cbn [tn_acts play negb orb] in Pl. clear -Pl. destruct y0 as [f ou l r]. destruct o as [c x|]; cbn [act_of does] in Pl.
      - destruct (_ && _) eqn:Z; [|discriminate Pl]. apply andb_true_iff in Z as [_ Z]. apply Nat.leb_le in Z. injection Pl as <-. eexists. split; [reflexivity|]. split; [rewrite length_map; now apply slice_len|]. intros z J. apply in_map_iff in J as (? & <- & _). reflexivity.
      - destruct (0 <? _); [|discriminate Pl]. injection Pl as <-. eexists. split; [reflexivity|]. split; [apply repeat_length|]. intros z J. apply repeat_spec in J. now subst. }
    destruct O as (w & O & Lw & Fw). rewrite O, bytes_snoc, !length_app. cbn [bytes_of flat_map]. rewrite app_nil_r. split; [lia|]. intros S. pose proof (serial_before _ _ S) as S'. destruct (I2 S') as [I3 I4]. pose proof (chain _ S') as [C1 C2 C3]. unfold Serial in S. rewrite written_snoc in *.
    destruct (written t) as [d cu p k]. cbn [writes_on w_done w_cur w_pos w_ok] in *. apply andb_true_iff in S as [_ S]. destruct cu as [[[j l0] a]|]; [|discriminate S]. apply Nat.eqb_eq in S as ->. split.
    + intros k0 m q i1 z E Lq Eo. rewrite nth_error_app1 in Eo by (destruct (C2 _ _ E); lia). exact (I3 _ _ _ _ _ E Lq Eo).
    + intros j l1 a1 q i1 z [= <- <- <-] Lq Eo. destruct (Nat.lt_ge_cases q (len (st_out y0))) as [Q|Q]; [rewrite nth_error_app1 in Eo by exact Q; exact (I4 _ _ _ _ _ _ eq_refl Lq Eo)|]. rewrite nth_error_app2 in Eo by exact Q. exact (Fw _ (nth_error_In _ _ Eo)).
  - rewrite tale_app, base_app in L. cbn in L. rewrite app_nil_r in L. destruct (IH _ L) as [I1 I2]. rewrite bytes_snoc, app_nil_r. split; [exact I1|]. intros S. rewrite written_snoc. destruct (written t) eqn:W. cbn [writes_on]. rewrite <- W in *. apply I2. exact (serial_before _ _ S).
Qed.
(** The client files, as the answer to its [j]-th request, an octet that an
    origin made of anything but that request. *)
Definition Foreign (s : state) (t : list ev) : Prop := exists k j f n p i A, nth_error (files t) k = Some (j, f, n) /\ gone (firstn k (files t)) <= p < gone (firstn k (files t)) + n /\ nth_error (st_out s) p = Some (i, Some A) /\ ~ Own_ A j.
Theorem filed_for t u s : Exec t u -> Laid (base (tale_of t)) s -> Serial t -> Agree t -> forall k j f n p i z, nth_error (files t) k = Some (j, f, n) -> gone (firstn k (files t)) <= p < gone (firstn k (files t)) + n -> nth_error (st_out s) p = Some (i, z) -> i = j.
Proof. intros X L S A k j f n p i z E Lp Eo. destruct (A _ _ _ _ E) as (m & N & _ & T & _ & Fr & En). rewrite <- T. apply (proj1 (proj2 (cells _ _ X _ L) S) _ _ p i z N); [lia|exact Eo]. Qed.
Theorem client_right t u : Exec t u -> Core2F (tale_of t) -> Serial t -> Agree t -> forall s, Laid (base (tale_of t)) s -> ~ Foreign s t.
Proof.
  intros X (s1 & Q & C) S A s L (k & j & f & n & p & i & a & E & Lp & Eo & N). rewrite (laid_state _ _ L) in Q. injection Q as <-. pose proof (filed_for _ _ _ X L S A _ _ _ _ _ _ _ E Lp Eo) as ->. apply N. exact (at_sent _ _ C _ _ (nth_error_In _ _ Eo)).
Qed.

(** Where the core holds, this is the one thing that can go wrong: an
    octet of an origin's put to one exchange and filed under another. *)
Theorem foreign_exact t u s : Exec t u -> Core2F (tale_of t) -> Laid (base (tale_of t)) s ->
  (Foreign s t <-> exists k j f n p i A, nth_error (files t) k = Some (j, f, n) /\ gone (firstn k (files t)) <= p < gone (firstn k (files t)) + n /\ nth_error (st_out s) p = Some (i, Some A) /\ i <> j).
Proof.
  intros X (s1 & Q & C) L. rewrite (laid_state _ _ L) in Q. injection Q as <-. split; intros (k & j & f & n & p & i & a & E & Lp & Eo & N); exists k, j, f, n, p, i, a; (split; [exact E|]); (split; [exact Lp|]); (split; [exact Eo|]); destruct (at_sent _ _ C _ _ (nth_error_In _ _ Eo)) as [Ne Al].
  - intros ->. apply N. split; assumption.
  - intros [_ Al']. destruct a as [|q a]; [now destruct Ne|]. rewrite (Al q (or_introl eq_refl)) in Al'. exact (N (Al' i (or_introl eq_refl))).
Qed.

(** ** All read and agreed: every exchange lived its life *)
Definition alls (w : writer) : list (nat * bool) := map (fun m => (m_to m, m_last m)) (w_done w) ++ match w_cur w with Some (i, l, _) => [(i, l)] | None => [] end.
Definition Once (l : list (nat * bool)) : Prop := forall k k' i i' b, k < k' -> nth_error l k = Some (i, true) -> nth_error l k' = Some (i', b) -> i <> i'.
Definition Runs_on (t : list ev) : Prop := forall i, ~ In (ECommit (Abort i)) t /\ ~ In (ECommit (Tunnel i)) t.
Definition stage (i : nat) (w : writer) : phase := match w_cur w with
  | Some (j, l, _) => if j =? i then Sending l else if existsb (fun m => (m_to m =? i) && m_last m) (w_done w) then Finished else Ready
  | None => if existsb (fun m => (m_to m =? i) && m_last m) (w_done w) then Finished else Ready end.
Lemma once_old l z : Once (l ++ z) -> Once l.
Proof. intros O k k' i i' b L E E'. apply (O k k' i i' b L); rewrite nth_error_app1; try assumption; apply nth_error_Some; congruence. Qed.
Theorem life t u : Exec t u -> Serial t -> Runs_on t -> Once (alls (written t)) -> forall i, phase_of i (tale_of t) = Some (stage i (written t)).
Proof.
  induction 1 as [|t u x u' X IH St|t u c X IH|t u i0 o bs vs X IH N H V|t u f n X IH P]; intros S R O i; [reflexivity|..]; pose proof (serial_before _ _ S) as S'; (assert (R' : Runs_on t) by (intros j; destruct (R j) as [R1 R2]; split; intros I; [apply R1|apply R2]; apply in_or_app; now left)); specialize (IH S' R'); unfold Serial in S; rewrite written_snoc in *; rewrite tale_app, phase_app; destruct (written t) as [d c0 p k]; unfold alls in *; cbn [w_done w_cur] in *.
  - cbn [writes_on w_done w_cur] in *. rewrite (IH O). cbn [tale_of flat_map item_of app fold_left next]. assert (Xn : Exec (t ++ [EUp x]) u') by (econstructor; eassumption). destruct (Uquiet _ _ (exec_up _ _ _ _ _ Xn)) as [Q _]. rewrite ups_app, deeds_app in Q. cbn [ups flat_map app] in Q. rewrite deeds_one in Q. apply Forall_app in Q as [_ Q].
    replace (puts i x) with false; [reflexivity|]. symmetry. apply not_true_is_false. intros E. apply existsb_exists in E as (a & I & E). rewrite Forall_forall in Q. specialize (Q _ I). destruct a; cbn in Q; try discriminate E; contradiction.
  - destruct c as [j l s0|j|j|j]; cbn [writes_on] in *; [| |destruct (R j) as [R1 _]; destruct R1; apply in_or_app; right; now left|destruct (R j) as [_ R2]; destruct R2; apply in_or_app; right; now left].
    + destruct c0 as [[[j0 l0] a]|]; [discriminate S|]. cbn [w_done w_cur] in *. rewrite app_nil_r in IH. rewrite (IH (once_old _ _ O)). unfold stage. cbn [w_done w_cur tale_of flat_map item_of app fold_left next sub_to]. destruct (Nat.eqb_spec j i) as [->|D]; [|reflexivity].
      replace (existsb _ d) with false; [reflexivity|]. symmetry. apply not_true_is_false. intros E. apply existsb_exists in E as (m & I & E). apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1. apply In_nth_error in I as (q & E). assert (Lq : q < len d) by (apply nth_error_Some; congruence).
      refine (O q (len d) i i l Lq _ _ eq_refl); [rewrite nth_error_app1 by (now rewrite length_map); rewrite nth_error_map, E; cbn; now rewrite E1, E2|]. rewrite nth_error_app2; rewrite length_map; [now rewrite Nat.sub_diag|lia].
    + destruct c0 as [[[j0 l0] a]|]; [|discriminate S]. destruct (Nat.eqb_spec j0 j) as [->|D]; [|discriminate S]. cbn [w_done w_cur] in *. rewrite map_app, app_nil_r in O. rewrite (IH O). unfold stage. cbn [w_done w_cur tale_of flat_map item_of app fold_left next sub_to]. rewrite existsb_app. cbn [existsb m_to m_last]. destruct (Nat.eqb_spec j i) as [->|D]; [|now rewrite !orb_false_r].
      cbn [moves andb]. rewrite orb_false_r. destruct l0; [now rewrite orb_true_r|]. rewrite orb_false_r. replace (existsb _ d) with false; [reflexivity|]. symmetry. apply not_true_is_false. intros E. apply existsb_exists in E as (m & I & E). apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1. apply In_nth_error in I as (q & E). assert (Lq : q < len d) by (apply nth_error_Some; congruence).
      refine (O q (len d) i i false Lq _ _ eq_refl); [rewrite nth_error_app1 by (now rewrite length_map); rewrite nth_error_map, E; cbn; now rewrite E1, E2|]. rewrite nth_error_app2; rewrite length_map; [now rewrite Nat.sub_diag|lia].
  - cbn [writes_on w_done w_cur w_ok] in *. apply andb_true_iff in S as [_ S]. destruct c0 as [[[j l] a]|]; [|discriminate S]. apply Nat.eqb_eq in S as ->. rewrite (IH O). unfold stage. cbn [w_done w_cur tale_of flat_map item_of app fold_left next]. replace (puts i (Turn [act_of i0 o (len bs)] [] vs)) with (i0 =? i) by (unfold puts; destruct o; cbn; now rewrite orb_false_r).
    destruct (i0 =? i); [reflexivity|]. now destruct (existsb _ d).
  - cbn [writes_on w_done w_cur] in *. rewrite (IH O). reflexivity.
Qed.
Theorem agree_lives t u : Exec t u -> Serial t -> Agree t -> Runs_on t -> w_cur (written t) = None -> len (files t) = len (w_done (written t)) -> Living (tale_of t).
Proof.
  intros X S A R C L i. rewrite (life _ _ X S R); [discriminate|]. unfold alls. rewrite C, app_nil_r. intros k k' i1 i2 b Lk E E' ->. rewrite nth_error_map in E, E'. destruct (nth_error (w_done (written t)) k) as [m|] eqn:N; [|discriminate E]. destruct (nth_error (w_done (written t)) k') as [m'|] eqn:N'; [|discriminate E'].
  injection E as E1 E2. injection E' as E3 E4. assert (k' < len (w_done (written t))) by (apply nth_error_Some; congruence). assert (Lb : k < k' < len (files t)) by (rewrite L; lia). pose proof (final_once _ _ _ _ _ _ X S A Lb N N' E2). lia.
Qed.
End Reader.
