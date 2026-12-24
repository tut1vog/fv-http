(** * HF-III-D, many requests on one connection: which response answers which (HF121-HF124; RFC 9112 §9.2, §9.3)

    On a connection of [HFConn] the client reads the octets that the server
    has written, response by response, and puts each response in the
    place of the first request that has no final response yet.  Nothing
    on the wire says which request a response is for.  [conn_responses]
    says that the two still agree: every response the client has read in
    the place of its [i]-th request is one that the server wrote in its
    [i]-th place, and once the client has a final response there it has
    all that the server wrote there, in order.

    Two conditions, both about what the server cannot see:

    - [Steady]: the server never writes in a place for which the client
      has not yet sent a request.  It can do so with an answer on an idle
      connection, a 408 say, that crosses a request on its way;
    - [Framings]: a refusal is framed as a response to HEAD exactly when
      the request in that place is a HEAD.  A server that refuses before
      it has the request-line has no way to know ([HFDuplex.AnswersFor]);
      if it then sends content, a client whose request was HEAD takes
      that content for the next response ([HFMultiEx.blind_content]).

    With the server's own place, [HFConn.conn_requests], this is the
    statement HS needs of a persistent connection: request [i], what the
    server makes of it, and the response the client reads for it are in
    the same place. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex
  HFPersist HFSeq HFServerConn HFClientConn HFConn.
Import ListNotations.

(** What the client has read in place [i], in order. *)
Definition got_of (i : nat) (l : list (nat * response)) : list response := map snd (filter (fun p => Nat.eqb (fst p) i) l).

Lemma got_of_snoc i l j r : got_of i (l ++ [(j, r)]) = got_of i l ++ (if Nat.eqb j i then [r] else []).
Proof. unfold got_of. rewrite filter_app, map_app. cbn. destruct (Nat.eqb j i); reflexivity. Qed.
Lemma in_got_of i l r : In (i, r) l <-> In r (got_of i l).
Proof.
  unfold got_of. rewrite in_map_iff. split.
  - intros I0. exists (i, r). split; [reflexivity|]. apply filter_In. split; [exact I0|apply Nat.eqb_refl].
  - intros ([i' r'] & E & I0). cbn in E. subst r'. apply filter_In in I0 as [I0 F]. cbn in F. apply Nat.eqb_eq in F. subst i'. exact I0.
Qed.
Lemma got_of_none i l : (forall j r, In (j, r) l -> j < i) -> got_of i l = [].
Proof.
  intros H. destruct (got_of i l) as [|r t] eqn:E; [reflexivity|]. exfalso. assert (I0 : In r (got_of i l)) by (rewrite E; left; reflexivity).
  apply in_got_of in I0. specialize (H _ _ I0). lia.
Qed.

(** ** The two conditions *)
Definition Framings (k : cconn) (s : sconn) : Prop :=
  forall i st a q, nth_error (s_log s) i = Some (Refused st a) -> nth_error (c_sent k) i = Some q -> bytes_eqb a s_HEAD = bytes_eqb (req_method q) s_HEAD.

Inductive Steady (c : ccfg) (d : scfg) : cconn * sconn -> Prop :=
| SY_here : Steady c d jfresh
| SY_step b b' : Steady c d b -> JStep c d b b' -> s_done (snd b') <= length (c_sent (fst b')) -> Steady c d b'.

Lemma steady_run c d b : Steady c d b -> JRun c d jfresh b.
Proof. induction 1 as [|b b' _ IH H _]; [apply JR_here|exact (JR_step _ _ _ _ _ IH H)]. Qed.
Lemma steady_done c d k s : Steady c d (k, s) -> s_done s <= length (c_sent k).
Proof. intros H. inversion H; subst; [cbn; lia|assumption]. Qed.

(** Places only grow. *)
Definition Grows {A : Type} (l l' : list A) : Prop := exists t, l' = l ++ t.
Lemma grows_nth {A : Type} (l l' : list A) i a : Grows l l' -> nth_error l i = Some a -> nth_error l' i = Some a.
Proof. intros (t & ->) E. rewrite nth_error_app1; [exact E|apply nth_error_Some; congruence]. Qed.
Lemma grows_refl {A : Type} (l : list A) : Grows l l.
Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma grows_snoc {A : Type} (l : list A) a : Grows l (l ++ [a]).
Proof. exists [a]. reflexivity. Qed.

Lemma sstep_grows d s s' : SStep d s s' -> Grows (s_log s) (s_log s') /\ Grows (s_said s) (s_said s') /\ s_done s <= s_done s'.
Proof. intros H. destruct H; cbn [s_log s_said s_done]; (split; [apply grows_refl || apply grows_snoc|split; [apply grows_refl || apply grows_snoc|lia]]). Qed.
Lemma kstep_grows c k k' : KStep c k k' -> Grows (c_sent k) (c_sent k').
Proof.
  intros H. destruct H as [| |q u cl| | | |q os st x' Rd Ew H Sk| | |]; cbn [c_sent]; try apply grows_refl; [apply grows_snoc|].
  destruct (interim_up (offers_upgrade q) st); apply grows_refl.
Qed.

Lemma framings_back c d b b' : JStep c d b b' -> Framings (fst b') (snd b') -> Framings (fst b) (snd b).
Proof.
  intros H F i st a q N Q. destruct H as [k k' s S1 _|k s s' S1 _]; cbn [fst snd] in *.
  - exact (F i st a q N (grows_nth _ _ _ _ (kstep_grows _ _ _ S1) Q)).
  - exact (F i st a q (grows_nth _ _ _ _ (proj1 (sstep_grows _ _ _ S1)) N) Q).
Qed.

(** ** Each place, as the client's method reads it *)
Lemma group_client c d k s i a q ws w kk : JRun c d jfresh (k, s) -> Framings k s -> nth_error (s_log s) i = Some a -> nth_error (c_sent k) i = Some q ->
  Replied a ws w kk -> exists dd, Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof.
  intros R F N Q Rp. destruct a as [q'|st m].
  - destruct (conn_requests _ _ _ _ _ _ R N) as (q0 & Q0 & X & _). rewrite Q in Q0. injection Q0 as <-. destruct Rp as (dd & W).
    exists dd. rewrite <- (offers_sim _ _ X), <- (proj1 X) in W. exact W.
  - destruct Rp as (r & dd & -> & St & W). exists dd. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
    destruct (refused_in _ _ _ _ _ _ _ _ _ (server_log _ _ R2) (nth_error_In _ _ N)) as (y & u & v & e & _ & H). pose proof (refused_status _ _ _ _ _ H) as I0.
    destruct (refused_framing m _ I0) as [T1 N1]. destruct (refused_framing (req_method q) _ I0) as [T2 N2]. rewrite <- St in *.
    apply (wrote_method m _ false _ r w dd kk); [congruence|rewrite N1, N2; exact (F _ _ _ _ N Q)| |exact W].
    intros E. rewrite E in I0. cbn [In] in I0. repeat (destruct I0 as [I0|I0]; [discriminate I0|]). exact I0.
Qed.

(** ** What is still to come *)

(** [Later sent said wm i n gs]: the places [i] to [n - 1], their texts
    [gs], each as the client's request there reads it.  A response that
    ends with the connection ends the run of places. *)
Inductive Later (sent : list request) (said : list (list response)) (wm : wmode) : nat -> nat -> list bytes -> Prop :=
| L_nil i n : i = n -> Later sent said wm i n []
| L_cons i n q ws w dd kk gs : nth_error sent i = Some q -> nth_error said i = Some ws -> Wrote (req_method q) (offers_upgrade q) ws w dd kk ->
    (dd = true -> gs = [] /\ wm <> WOpen) -> Later sent said wm (S i) n gs -> Later sent said wm i n (w :: gs).

Lemma later_len sent said wm i n gs : Later sent said wm i n gs -> i + length gs = n.
Proof. induction 1; cbn; lia. Qed.
Lemma later_mono sent said wm i n gs sent' said' wm' : Later sent said wm i n gs -> Grows sent sent' -> Grows said said' -> (wm <> WOpen -> wm' <> WOpen) ->
  Later sent' said' wm' i n gs.
Proof.
  intros H G1 G2 M. induction H as [i n E|i n q ws w dd kk gs Q W Wr D _ IH]; [apply L_nil; exact E|].
  apply (L_cons _ _ _ _ _ q ws w dd kk); [exact (grows_nth _ _ _ _ G1 Q)|exact (grows_nth _ _ _ _ G2 W)|exact Wr| |exact IH]. intros X. destruct (D X). auto.
Qed.
Lemma later_snoc sent said said' wm' i n gs q ws w dd kk : Later sent said WOpen i n gs -> Grows said said' -> nth_error sent n = Some q -> nth_error said' n = Some ws ->
  Wrote (req_method q) (offers_upgrade q) ws w dd kk -> (dd = true -> wm' <> WOpen) -> Later sent said' wm' i (S n) (gs ++ [w]).
Proof.
  intros H G Q W Wr D. induction H as [i n0 E|i n0 q0 ws0 w0 dd0 kk0 gs Q0 W0 Wr0 D0 _ IH]; cbn [app].
  - subst. apply (L_cons _ _ _ _ _ q ws w dd kk); auto. apply L_nil. reflexivity.
  - apply (L_cons _ _ _ _ _ q0 ws0 w0 dd0 kk0); [exact Q0|exact (grows_nth _ _ _ _ G W0)|exact Wr0| |exact (IH Q W)].
    intros X. destruct (D0 X) as [_ N]. destruct (N eq_refl).
Qed.

Definition Ahead (k : cconn) (s : sconn) (T : bytes) : Prop :=
  let j := c_owner k in
  (j = s_done s /\ T = [] /\ got_of j (c_got k) = []) \/
  (j < s_done s /\ exists q ws rest w dd kk gs, nth_error (c_sent k) j = Some q /\ nth_error (s_said s) j = Some ws /\
     ws = firstn (length (got_of j (c_got k))) ws ++ rest /\ rest <> [] /\ Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
     (dd = true -> gs = [] /\ s_write s <> WOpen) /\ Later (c_sent k) (s_said s) (s_write s) (S j) (s_done s) gs /\ T = w ++ concat gs).

Definition GI (said : list (list response)) (got : list (nat * response)) (owner : nat) : Prop :=
  forall i, got_of i got <> [] \/ i < owner -> exists ws, nth_error said i = Some ws /\
    Forall2 SentAs (firstn (length (got_of i got)) ws) (got_of i got) /\ (i < owner -> length (got_of i got) = length ws).
Definition GotInv (k : cconn) (s : sconn) : Prop := GI (s_said s) (c_got k) (c_owner k).

Definition MInv (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ Ahead k s T).

Lemma minv_fresh : MInv cfresh sfresh.
Proof.
  split; [intros i [N|N]; [destruct N; reflexivity|cbn in N; lia]|]. intros _. exists [], []. split; [reflexivity|]. split; [reflexivity|]. left. cbn. auto.
Qed.

Lemma replies_length l rs v k : Replies l rs v k -> length rs = length l.
Proof. induction 1; [reflexivity|rewrite !length_app; cbn; lia]. Qed.

Lemma ahead_mono k s s' T : Ahead k s T -> s_done s' = s_done s -> Grows (s_said s) (s_said s') -> (s_write s <> WOpen -> s_write s' <> WOpen) -> Ahead k s' T.
Proof.
  intros [(J & -> & Z)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)] Dn G M; [left; rewrite Dn; auto|right].
  split; [lia|]. exists q, ws, rest, w, dd, kk, gs. split; [exact Q|]. split; [exact (grows_nth _ _ _ _ G W)|]. do 3 (split; [assumption|]).
  split; [intros X; destruct (D X); auto|]. split; [rewrite Dn; exact (later_mono _ _ _ _ _ _ _ _ _ L (grows_refl _) G M)|reflexivity].
Qed.

Lemma ahead_snoc k s s' T q ws w dd kk : Ahead k s T -> s_write s = WOpen -> s_done s' = S (s_done s) -> s_said s' = s_said s ++ [ws] -> length (s_said s) = s_done s ->
  nth_error (c_sent k) (s_done s) = Some q -> Wrote (req_method q) (offers_upgrade q) ws w dd kk -> (dd = true -> s_write s' <> WOpen) -> Ahead k s' (T ++ w).
Proof.
  intros A O Dn Es Ls Q Wr D. assert (Nw : nth_error (s_said s') (s_done s) = Some ws) by (rewrite Es, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
  destruct A as [(J & -> & Z)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E & N & Wr0 & D0 & L & ->)]; right; rewrite Dn.
  - split; [lia|]. rewrite J. exists q, ws, ws, w, dd, kk, []. rewrite <- J, Z. cbn [length firstn app]. rewrite J. split; [exact Q|]. split; [exact Nw|]. split; [reflexivity|].
    split; [exact (wrote_some _ _ _ _ _ _ Wr)|]. split; [exact Wr|]. split; [intros X; split; [reflexivity|exact (D X)]|]. split; [apply L_nil; reflexivity|]. cbn. rewrite app_nil_r. reflexivity.
  - split; [lia|]. exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [w]). split; [exact Q0|]. split; [rewrite Es; exact (grows_nth _ _ _ _ (grows_snoc _ _) W0)|]. do 3 (split; [assumption|]).
    split; [intros X; destruct (D0 X) as [_ Y]; contradiction|]. split; [rewrite O in L; refine (later_snoc _ _ _ _ _ _ _ _ _ _ _ _ L _ Q Nw Wr D); rewrite Es; apply grows_snoc|].
    rewrite concat_app, app_assoc. cbn. rewrite app_nil_r. reflexivity.
Qed.

Lemma server_step c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) -> s_done s' <= length (c_sent k) -> Framings k s' -> MInv k s -> MInv k s'.
Proof.
  intros R H B Dn F [G P]. pose proof (JR_step _ _ _ _ _ R (J_server _ _ _ _ _ H B)) as R'. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl (kx & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls. rewrite length_firstn, Nat.min_l in Ls by exact Dl.
  destruct (sstep_grows _ _ _ H) as (_ & Gs & _). split.
  { intros i Hi. destruct (G i Hi) as (ws & N & F2 & L). exists ws. split; [exact (grows_nth _ _ _ _ Gs N)|auto]. }
  intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
  destruct H as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa|a ws w O L N Ls' Rp Sw|v u L O|G0|G0];
    try (exists cons, T; split; [exact E1|]; split; [exact E2|]; apply (ahead_mono _ _ _ _ A); cbn; auto; apply grows_refl; fail).
  - assert (Q : exists q, nth_error (c_sent k) (s_done s) = Some q) by (destruct (nth_error (c_sent k) (s_done s)) eqn:X; [eauto|apply nth_error_None in X; cbn in Dn; lia]).
    destruct Q as (q & Q). destruct (group_client _ _ _ _ _ _ _ _ _ _ R' F N Q Rp) as (dd & Wr). exists cons, (T ++ w). split; [exact E1|]. cbn [s_out s_left]. split.
    + rewrite L, app_nil_r in E2. rewrite E2, app_assoc. reflexivity.
    + refine (ahead_snoc _ _ _ _ _ _ _ _ _ A O _ _ Ls Q Wr _); [reflexivity|reflexivity|]. intros X. subst dd. cbn [s_write]. rewrite (Cc (wrote_close _ _ _ _ _ Wr)). discriminate.
  - assert (Q : exists q, nth_error (c_sent k) (s_done s) = Some q) by (destruct (nth_error (c_sent k) (s_done s)) eqn:X; [eauto|apply nth_error_None in X; cbn in Dn; lia]).
    destruct Q as (q & Q). destruct (group_client _ _ _ _ _ _ _ _ _ _ R' F N Q Rp) as (dd & Wr). exists cons, (T ++ w). split; [exact E1|]. cbn [s_out s_left]. split.
    + rewrite L, app_nil_r in E2. rewrite E2, app_assoc. reflexivity.
    + refine (ahead_snoc _ _ _ _ _ _ _ _ _ A O _ _ Ls Q Wr _); [reflexivity|reflexivity|discriminate].
  - exists cons, T. split; [exact E1|]. cbn [s_out s_left]. split; [rewrite <- app_assoc, <- L; exact E2|]. apply (ahead_mono _ _ _ _ A); cbn; [reflexivity|apply grows_refl|auto].
  - exists cons, T. split; [exact E1|]. split; [exact E2|]. apply (ahead_mono _ _ _ _ A); cbn; [reflexivity|apply grows_refl|discriminate].
  - exists cons, T. split; [exact E1|]. split; [exact E2|]. apply (ahead_mono _ _ _ _ A); cbn; [reflexivity|apply grows_refl|discriminate].
Qed.

(** ** One step of the client *)
Lemma firstn_next {A : Type} (ws : list A) n r t : length (firstn n ws) = n -> ws = firstn n ws ++ r :: t -> firstn (S n) ws = firstn n ws ++ [r].
Proof. intros L E. rewrite E at 1. rewrite firstn_app, L, firstn_all2 by lia. replace (S n - n) with 1 by lia. reflexivity. Qed.

Lemma gi_prefix said got j ws : GI said got j -> nth_error said j = Some ws -> Forall2 SentAs (firstn (length (got_of j got)) ws) (got_of j got).
Proof.
  intros G W. destruct (got_of j got) as [|a l] eqn:E; [constructor|]. assert (Ne : got_of j got <> []) by (rewrite E; discriminate).
  destruct (G j (or_introl Ne)) as (ws' & W' & F & _). rewrite W in W'. injection W' as <-. rewrite E in F. exact F.
Qed.

Lemma got_add said got j ws r t r' (fin : bool) : GI said got j -> (forall i x, In (i, x) got -> i <= j) -> nth_error said j = Some ws ->
  ws = firstn (length (got_of j got)) ws ++ r :: t -> SentAs r r' -> (fin = true -> t = []) -> GI said (got ++ [(j, r')]) (if fin then S j else j).
Proof.
  intros G O W E V T i Hi. rewrite got_of_snoc in *. destruct (Nat.eqb_spec j i) as [Ej|N]; [subst i|].
  - pose proof (gi_prefix _ _ _ _ G W) as F0. pose proof (Forall2_length F0) as L0. exists ws. split; [exact W|]. rewrite length_app. cbn [length].
    replace (length (got_of j got) + 1) with (S (length (got_of j got))) by lia. rewrite (firstn_next _ _ _ _ L0 E). split; [apply Forall2_app; [exact F0|constructor; [exact V|constructor]]|].
    intros X. destruct fin; [|lia]. rewrite (T eq_refl) in E. apply (f_equal (@length _)) in E. rewrite length_app, L0 in E. cbn in E. lia.
  - rewrite app_nil_r in *. assert (Hi' : got_of i got <> [] \/ i < j) by (destruct fin; destruct Hi; [auto|right; lia|auto|right; lia]).
    destruct (G i Hi') as (ws' & W' & F & L). exists ws'. split; [exact W'|]. split; [exact F|]. intros X. apply L. destruct fin; [|exact X].
    destruct (Nat.eq_dec i j); [congruence|]. destruct Hi as [Hi|Hi]; [|lia]. destruct (got_of i got) as [|x l] eqn:Eg; [contradiction|].
    assert (I0 : In x (got_of i got)) by (rewrite Eg; left; reflexivity). apply in_got_of in I0. specialize (O _ _ I0). lia.
Qed.

Lemma no_refuse ro e m u r kk v xs bb : RspOctets rstrict m u r kk -> u ++ v = xs ++ bb -> ~ ClientSays ro e m xs CRefuse.
Proof.
  intros U E H. inversion H as [|A _| | | |]; subst. apply A. exists bb, false, r, v, kk. split; [|discriminate]. rewrite <- E.
  exact (Resp_mono _ _ (rprofile_le_strict_floor ro) _ _ _ _ _ _ (proj2 (U false) v)).
Qed.
Lemma no_refuse_close ro e m xs bb r : ByClose rstrict m (xs ++ bb) r -> ~ ClientSays ro e m xs CRefuse.
Proof.
  intros C H. inversion H as [|A _| | | |]; subst. apply A. exists bb, true, r, [], CClose. split; [|discriminate].
  apply (Resp_mono _ _ (rprofile_le_strict_floor ro)). apply rsp_octets_or_close. right. auto.
Qed.

(** What the client reads at the front: the next response the server
    wrote in this place. *)
Lemma read_case c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> Ahead k s T ->
  exists ws r t, nth_error (s_said s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ r :: t /\ SentAs r r' /\
    (is_final q r' = true -> t = []) /\ (is_final q r' = false -> says_close (rsp_fields r') = false) /\
    (is_final q r' = false -> exists u w' gs dd kk, c_in k = u ++ x' /\ T = u ++ w' ++ concat gs /\ t <> [] /\ Wrote (req_method q) (offers_upgrade q) t w' dd kk /\
       (dd = true -> gs = [] /\ s_write s <> WOpen) /\ Later (c_sent k) (s_said s) (s_write s) (S (c_owner k)) (s_done s) gs) /\
    (is_final q r' = true -> ck = CKeep -> exists u gs, c_in k = u ++ x' /\ T = u ++ concat gs /\ Later (c_sent k) (s_said s) (s_write s) (S (c_owner k)) (s_done s) gs).
Proof.
  intros Q Hr ET A. destruct A as [(J & ET0 & Z)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
  { exfalso. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Hr. inversion Hr as [? ? ? Rr| | | | |]; subst. exact (resp_nonempty _ _ _ _ _ _ Rr). }
  rewrite Q in Q1. injection Q1 as <-. rewrite ET0 in ET.
  inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
  - destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = w) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sim q _ _ V); exact (final_interim q r I0 J0)).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [auto|]. split; [congruence|]. split; [congruence|].
    intros _ _. exists w, gs. auto.
  - destruct (D eq_refl) as [-> _]. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. destruct (cut_read _ _ _ _ _ _ _ _ _ C Hr) as (V & _ & ->).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact V|]. destruct (byclose_final _ _ _ C) as [I1 N1].
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sent q _ _ V); exact (final_interim q r I1 (fun X => False_ind _ (N1 X)))).
    split; [auto|]. split; [congruence|]. split; [congruence|]. discriminate.
  - rewrite <- app_assoc in ET. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = u) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = false) by (rewrite <- (is_final_sim q _ _ V); exact (interim_not_final q r I0)).
    exists ws, r, ws'. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [congruence|].
    split; [intros _; rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))); exact NC|]. split; [|congruence].
    intros _. exists u, w', gs, dd, kk. rewrite <- app_assoc. split; [exact Ec|]. split; [reflexivity|]. split; [exact (wrote_some _ _ _ _ _ _ W')|]. auto.
Qed.

Lemma refuse_allowed ro e m x : ClientSays ro e m x CRefuse -> RAllowed ro false m x RReject.
Proof. inversion 1; assumption. Qed.

Lemma ahead_none k s j : c_owner k = j -> j = s_done s -> got_of j (c_got k) = [] -> Ahead k s [].
Proof. intros <- J Z. left. auto. Qed.
Lemma ahead_some k s j q ws rest w dd kk gs : c_owner k = j -> j < s_done s -> nth_error (c_sent k) j = Some q -> nth_error (s_said s) j = Some ws ->
  ws = firstn (length (got_of j (c_got k))) ws ++ rest -> rest <> [] -> Wrote (req_method q) (offers_upgrade q) rest w dd kk ->
  (dd = true -> gs = [] /\ s_write s <> WOpen) -> Later (c_sent k) (s_said s) (s_write s) (S j) (s_done s) gs -> Ahead k s (w ++ concat gs).
Proof. intros <- J Q W E N Wr D L. right. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. repeat (split; [assumption|]). reflexivity. Qed.
Lemma ahead_client k k' s T : c_owner k' = c_owner k -> c_got k' = c_got k -> Grows (c_sent k) (c_sent k') -> Ahead k s T -> Ahead k' s T.
Proof.
  intros Eo Eg G [(J & -> & Z)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)].
  - apply (ahead_none _ _ (c_owner k)); [exact Eo|exact J|rewrite Eg; exact Z].
  - apply (ahead_some _ _ (c_owner k) q ws rest w dd kk); auto; [exact (grows_nth _ _ _ _ G Q)|rewrite Eg; exact E|exact (later_mono _ _ _ _ _ _ _ _ _ L G (grows_refl _) (fun X => X))].
Qed.

Lemma read_nonempty ro e m x r x' ck : ClientSays ro e m x (CRead r x' ck) -> x <> [].
Proof. inversion 1 as [? ? ? Rr| | | | |]; subst. intros ->. exact (resp_nonempty _ _ _ _ _ _ Rr). Qed.
Lemma owner_ahead k s T bb : Ahead k s T -> T = c_in k ++ bb -> c_in k <> [] -> c_owner k < s_done s.
Proof. intros [(J & -> & _)|(J & _)] E N; [|exact J]. symmetry in E. apply app_eq_nil in E as [E _]. contradiction. Qed.

Lemma client_step c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> s_done s <= length (c_sent k) -> MInv k s -> MInv k' s.
Proof.
  intros R H Dn [G P]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ Ahead k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    exact (ahead_client _ _ _ _ Eo' eq_refl (grows_snoc _ _) A).
  - split; [exact G|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct (read_case c k s T _ q r x' ck Nq Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
    pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
    split.
    + exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
    + intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L). exists (cons ++ u), (w' ++ concat gs). cbn [c_all c_in].
      split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
      apply (ahead_some _ _ (c_owner k) q ws t w' dd kk); [reflexivity|exact (owner_ahead _ _ _ _ A ET (read_nonempty _ _ _ _ _ _ _ Hr))|exact Nq|exact W| |exact Nt|exact Wr|exact D|exact L].
      * cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct (read_case c k s T _ q r x' ck Nq Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1]; subst.
    + exists (cons ++ u), []. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_nil_r; reflexivity|].
      exact (ahead_none _ _ (S (c_owner k)) Eo' Ei Z).
    + exists (cons ++ u), (w1 ++ concat gs1). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
      pose proof (later_len _ _ _ _ _ _ L1) as Ln.
      apply (ahead_some _ _ (S (c_owner k)) q1 ws1 ws1 w1 dd1 kk1); [exact Eo'|lia|exact Q1|exact W1| |exact (wrote_some _ _ _ _ _ _ Wr1)|exact Wr1|exact D1|exact L1].
      cbn [c_got]. rewrite Z. reflexivity.
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & ET0 & Z)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> _]. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    destruct A as [(J & ET0 & Z)|(J & _)]; [|exfalso; unfold c_owner in J; rewrite Wq in J; cbn in J; lia].
    rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. exact (ahead_none _ _ (c_owner k) Eo' J Z).
  - split; [exact G|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. intros [X|X]; discriminate X.
Qed.

(** ** Every run *)
Lemma steady_minv c d b : Steady c d b -> Framings (fst b) (snd b) -> MInv (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros F; [exact minv_fresh|].
  pose proof (IH (framings_back _ _ _ _ H F)) as M. pose proof (steady_run _ _ _ Sy) as R. pose proof Sy as Sy'.
  destruct b as [k s]. apply steady_done in Sy'. inversion H as [k0 k' s0 S1 B|k0 s0 s' S1 B]; subst; cbn [fst snd] in *.
  - exact (client_step _ _ _ _ _ R S1 Sy' M).
  - exact (server_step _ _ _ _ _ R S1 B Dn F M).
Qed.

Lemma forall2_right {A B : Type} (P : A -> B -> Prop) l l' b : Forall2 P l l' -> In b l' -> exists a, In a l /\ P a b.
Proof. induction 1 as [|a b0 l l' H _ IH]; [intros []|intros [<-|I0]]; [exists a; split; [left|]; auto|destruct (IH I0) as (a' & I1 & P1); exists a'; split; [right|]; auto]. Qed.
Lemma in_firstn {A : Type} n (l : list A) a : In a (firstn n l) -> In a l.
Proof. intros I0. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact I0. Qed.

(** Responses are associated by position (RFC 9112 §9.3): on a run that
    keeps every refusal framed as the server read it, each response the
    client reads is one the server wrote for the request the client puts
    it to, and the responses of every request already answered are, in
    order, all those the server wrote for it. *)
Theorem conn_responses c d k s : Steady c d (k, s) -> Framings k s ->
  (forall i r', In (i, r') (c_got k) -> exists ws r, nth_error (s_said s) i = Some ws /\ In r ws /\ SentAs r r') /\
  (forall i, i < c_owner k -> exists ws, nth_error (s_said s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k))).
Proof.
  intros Sy F. destruct (steady_minv _ _ _ Sy F) as [G _]. split.
  - intros i r' I0. apply in_got_of in I0. assert (N : got_of i (c_got k) <> []) by (intros E; rewrite E in I0; destruct I0).
    destruct (G i (or_introl N)) as (ws & W & F2 & _). destruct (forall2_right _ _ _ _ F2 I0) as (r & I1 & V).
    exists ws, r. split; [exact W|]. split; [exact (in_firstn _ _ _ I1)|exact V].
  - intros i L. destruct (G i (or_intror L)) as (ws & W & F2 & E). exists ws. split; [exact W|]. rewrite (E L), firstn_all in F2. exact F2.
Qed.

(** ** Each completed exchange, in both directions (HF125)

    The [i]-th exchange of a connection on which the client has read a
    final response to its [i]-th request: what the server read for it is a
    single reading of the octets left after the client's first [i]
    requests ([conn_split]); what it wrote for it is the [i]-th group,
    written for that entry; and what the client read for it is, in order,
    that group.  An exchange that is not completed stays a prefix:
    [conn_responses] says of it only that what was read was written. *)
Theorem conn_exchange c d k s i : Steady c d (k, s) -> Framings k s -> i < c_owner k ->
  exists q a ws w h u y, nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\
    s_all s = u ++ y /\ Texts (firstn i (c_sent k)) u /\ Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (firstn i (s_log s)) Reading y /\
    ReadAt (k_lim d) (k_lv d) y a /\ (forall q', a = Took q' -> req_sim q q') /\
    Replied a ws w h /\ Forall2 SentAs ws (got_of i (c_got k)).
Proof.
  intros Sy F L. pose proof (steady_run _ _ _ Sy) as R. destruct (proj2 (conn_responses _ _ _ _ Sy F) i L) as (ws & W & F2).
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (server_reply _ _ _ _ R2 W) as (a & w & h & N & Rp & _).
  assert (Q : exists q, nth_error (c_sent k) i = Some q).
  { unfold c_owner in L. destruct (nth_error (c_sent k) i) eqn:E; [eauto|]. apply nth_error_None in E. lia. }
  destruct Q as (q & Q). destruct (conn_split _ _ _ _ _ _ R N) as (u & y & E & T & K & A).
  exists q, a, ws, w, h, u, y. do 7 (split; [assumption|]). split; [|split; assumption].
  intros q' ->. destruct (conn_requests _ _ _ _ _ _ R N) as (q0 & Q0 & V & _). rewrite Q in Q0. injection Q0 as <-. exact V.
Qed.

(** ** What is completed stays so (HF129)

    No step undoes a completed exchange: not a close by either side, not
    the end of the input, not a switch of protocols.  What the server read
    and wrote for it, the request the client sent and the responses the
    client read for it stay as they were; later responses go to later
    requests. *)
Lemma kstep_owner c k k' : KStep c k k' -> c_owner k <= c_owner k' /\
  exists l, c_got k' = c_got k ++ l /\ forall j r, In (j, r) l -> c_owner k <= j.
Proof.
  unfold c_owner. destruct 1 as [| |q u cl| |q os r x' k0 Rd Ew H Ff|q os r x' k0 Rd Ew H Ff|q os st x' Rd Ew H Sk|n Rd Ew U N| |]; cbn [c_sent c_wait c_got];
    try (split; [lia|exists []; split; [symmetry; apply app_nil_r|intros ? ? []]]).
  - rewrite !length_app. cbn. split; [lia|exists []; split; [symmetry; apply app_nil_r|intros ? ? []]].
  - split; [lia|]. exists [(c_owner k, r)]. split; [reflexivity|]. intros j r0 [E|[]]. injection E as <- _. unfold c_owner. lia.
  - rewrite Ew. cbn [length]. split; [lia|]. exists [(c_owner k, r)]. split; [reflexivity|]. intros j r0 [E|[]]. injection E as <- _. unfold c_owner. rewrite Ew. cbn [length]. lia.
  - destruct (interim_up (offers_upgrade q) st); cbn [c_sent c_wait c_got].
    + split; [lia|exists []; split; [symmetry; apply app_nil_r|intros ? ? []]].
    + rewrite Ew. cbn [length]. split; [lia|exists []; split; [symmetry; apply app_nil_r|intros ? ? []]].
  - rewrite Ew. cbn [length]. split; [lia|exists []; split; [symmetry; apply app_nil_r|intros ? ? []]].
Qed.
Lemma got_of_app_above i l t : (forall j r, In (j, r) t -> i < j) -> got_of i (l ++ t) = got_of i l.
Proof.
  intros H. unfold got_of. rewrite filter_app, map_app.
  replace (filter (fun p => Nat.eqb (fst p) i) t) with (@nil (nat * response)); [apply app_nil_r|].
  induction t as [|[j r] t IH]; [reflexivity|]. cbn. destruct (Nat.eqb_spec j i) as [->|_].
  - specialize (H i r (or_introl eq_refl)). lia.
  - apply IH. intros j0 r0 I0. exact (H j0 r0 (or_intror I0)).
Qed.
Definition Kept (b b' : cconn * sconn) : Prop :=
  Grows (s_log (snd b)) (s_log (snd b')) /\ Grows (s_said (snd b)) (s_said (snd b')) /\ Grows (c_sent (fst b)) (c_sent (fst b')) /\
  c_owner (fst b) <= c_owner (fst b') /\ forall i, i < c_owner (fst b) -> got_of i (c_got (fst b')) = got_of i (c_got (fst b)).
Lemma kept_refl b : Kept b b.
Proof. split; [apply grows_refl|split; [apply grows_refl|split; [apply grows_refl|split; [lia|reflexivity]]]]. Qed.
Lemma grows_trans {A : Type} (l1 l2 l3 : list A) : Grows l1 l2 -> Grows l2 l3 -> Grows l1 l3.
Proof. intros (t1 & ->) (t2 & ->). exists (t1 ++ t2). symmetry. apply app_assoc. Qed.
Lemma jstep_kept c d b b' : JStep c d b b' -> Kept b b'.
Proof.
  destruct 1 as [k k' s H _|k s s' H _]; cbn [fst snd].
  - destruct (kstep_owner _ _ _ H) as (O & t & G & T). split; [apply grows_refl|split; [apply grows_refl|split; [exact (kstep_grows _ _ _ H)|split; [exact O|]]]].
    intros i L. cbn [fst snd] in *. rewrite G. apply got_of_app_above. intros j r I0. specialize (T j r I0). lia.
  - destruct (sstep_grows _ _ _ H) as (G1 & G2 & _). split; [exact G1|split; [exact G2|split; [apply grows_refl|split; [cbn [fst snd]; lia|reflexivity]]]].
Qed.
Theorem completed_kept c d b b' : JRun c d b b' -> Kept b b'.
Proof.
  induction 1 as [|b1 b2 _ IH H]; [apply kept_refl|]. destruct IH as (G1 & G2 & G3 & O & K). destruct (jstep_kept _ _ _ _ H) as (H1 & H2 & H3 & O' & K').
  split; [exact (grows_trans _ _ _ G1 H1)|split; [exact (grows_trans _ _ _ G2 H2)|split; [exact (grows_trans _ _ _ G3 H3)|split; [lia|]]]].
  intros i L. rewrite (K' i ltac:(lia)). exact (K i L).
Qed.
(** So [conn_exchange] at one moment stays true at every later one: the
    [i]-th entries are the same, and the client has read for the [i]-th
    request the same responses. *)
Corollary exchange_kept c d b b' i : JRun c d b b' -> i < c_owner (fst b) ->
  nth_error (s_log (snd b')) i = nth_error (s_log (snd b)) i \/ nth_error (s_log (snd b)) i = None.
Proof.
  intros R _. destruct (completed_kept _ _ _ _ R) as ((t & E) & _). rewrite E. destruct (nth_error (s_log (snd b)) i) eqn:N; [left|right; reflexivity].
  rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.

(** ** Decided, begun, written, received

    Four stages of the response to the [i]-th entry, which the review asks
    to keep apart.  [s_done] counts the groups the server has decided on
    ([W_answer], [W_switch] count a group when they put its text in
    [s_left]); it is not the number of completed exchanges, which is the
    client's [c_owner].

    - decided: [i < s_done s];
    - begun: decided, and some of its text is out ([s_out]);
    - written: decided, and all of its text is out.  A server decides on
      the next group only when [s_left] is empty, so every decided group
      but the last is written;
    - received: the client has read its final response, [i < c_owner k]. *)
Definition Decided (s : sconn) (i : nat) : Prop := i < s_done s.
Definition Written (s : sconn) (i : nat) : Prop := S i < s_done s \/ (S i = s_done s /\ s_left s = []).
Definition Begun (s : sconn) (i : nat) : Prop :=
  Written s i \/ (S i = s_done s /\ exists a ws w h v, nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\
    Replied a ws w h /\ w = v ++ s_left s /\ v <> []).
Lemma written_begun s i : Written s i -> Begun s i.
Proof. left. assumption. Qed.
Lemma begun_decided s i : Begun s i -> Decided s i.
Proof. unfold Decided. intros [[L|[L _]]|[L _]]; lia. Qed.
Lemma said_done c s : SRun c sfresh s -> length (s_said s) = s_done s.
Proof.
  intros R. pose proof (run_inv _ _ _ (fresh_inv c) R) as I. destruct (si_said _ _ I) as (k & P & _).
  rewrite (replies_length _ _ _ _ P), length_firstn. pose proof (si_done _ _ I). lia.
Qed.
Theorem received_decided c d k s i : Steady c d (k, s) -> Framings k s -> i < c_owner k -> Decided s i.
Proof.
  intros Sy F L. destruct (proj2 (conn_responses _ _ _ _ Sy F) i L) as (ws & W & _). unfold Decided.
  rewrite <- (said_done _ _ (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy))))). apply nth_error_Some. congruence.
Qed.
(** What the client has received the server has written, while the client
    still reads: the client reads only octets that are out. *)
Theorem received_written c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> Written s i.
Proof.
  intros Sy F Rk L. pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _ & (b & B)).
  destruct (steady_minv _ _ _ Sy F) as [_ M]. destruct (M Rk) as (consumed & T & Ca & O & A). cbn [fst snd] in Ca, O, A. unfold Ahead in A.
  pose proof (received_decided _ _ _ _ _ Sy F L) as Dc. unfold Decided in Dc. unfold Written.
  destruct (Nat.lt_ge_cases (S i) (s_done s)) as [Lt|Ge]; [left; exact Lt|right]. split; [lia|].
  destruct A as [(E & -> & _)|(Lt & _)]; [|lia].
  rewrite app_nil_r in O. rewrite B, Ca, <- !app_assoc in O. apply (f_equal (@length byte)) in O. rewrite !length_app in O.
  destruct (s_left s); [reflexivity|cbn in O; lia].
Qed.
(** Decided is not written: just after [W_answer] the whole text of the
    group is still in [s_left]. *)
Lemma decided_unwritten s i : S i = s_done s -> s_left s <> [] -> Decided s i /\ ~ Written s i.
Proof. unfold Decided, Written. intros E N. split; [lia|]. intros [L|[_ L]]; [lia|exact (N L)]. Qed.

(** ** The octets of a completed request (HF-III-D acceptance B)

    The server's reading of the [i]-th request takes exactly the octets
    the client wrote for it: where the first [i] texts end, the text of
    the [i]-th follows, and what the server leaves is what comes after it. *)
Lemma texts_unique qs u1 u2 b1 b2 : Texts qs u1 -> Texts qs u2 -> u1 ++ b1 = u2 ++ b2 -> u1 = u2.
Proof.
  intros T1. revert u2 b1 b2. induction T1 as [|q u c qs v U T IH]; intros u2 b1 b2 T2 E; inversion T2 as [|q' u' c' qs' v' U' T' E1 E2]; subst; [reflexivity|].
  rewrite <- !app_assoc in E. destruct U as [_ R1], U' as [_ R2]. pose proof (R1 (v ++ b1)) as X1. pose proof (R2 (v' ++ b2)) as X2. rewrite E in X1.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ X1 X2) as [Ev _]. pose proof (IH _ _ _ T' Ev) as <-. rewrite Ev in E. apply app_inv_tail in E. subst. reflexivity.
Qed.
Lemma texts_nth qs v i q : Texts qs v -> nth_error qs i = Some q ->
  exists u0 ui rest c, v = u0 ++ ui ++ rest /\ Texts (firstn i qs) u0 /\ ReqOctets strict ui q c.
Proof.
  intros T. revert i. induction T as [|q0 u c qs v U T IH]; intros i N; [destruct i; discriminate N|]. destruct i as [|i].
  - injection N as ->. exists [], u, v, c. split; [reflexivity|]. split; [constructor|exact U].
  - destruct (IH i N) as (u0 & ui & rest & cl & E & T0 & Ui). exists (u ++ u0), ui, rest, cl. split; [rewrite E, app_assoc; reflexivity|]. split; [|exact Ui].
    cbn [firstn]. exact (X_cons _ _ _ _ _ U T0).
Qed.
Theorem conn_request_text c d k s i q q' : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Took q') -> nth_error (c_sent k) i = Some q ->
  exists u ui y r cl c', s_all s = u ++ y /\ Texts (firstn i (c_sent k)) u /\ ReqOctets strict ui q cl /\ Req lenient_req y q' r c' /\ y = ui ++ r.
Proof.
  intros R N Q. destruct (conn_ends _ _ _ _ R) as (R1 & _ & (b & B) & _). destruct (conn_split _ _ _ _ _ _ R N) as (u & y & E & T & _ & (r & c' & Rq)).
  destruct (texts_nth _ _ _ _ (client_texts _ _ R1) Q) as (u0 & ui & rest & cl & Ev & T0 & Ui).
  assert (Ex : u ++ (y ++ b ++ c_left k) = u0 ++ (ui ++ rest)) by (rewrite <- Ev, B, E, <- !app_assoc; reflexivity).
  pose proof (texts_unique _ _ _ _ _ T T0 Ex) as <-. apply app_inv_head in Ex.
  pose proof (req_more lenient_req y q' r c' (b ++ c_left k) Rq) as Rq'. pose proof (proj2 Ui rest) as Rs. rewrite <- Ex in Rs.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ Rq' Rs) as [Er _].
  exists u, ui, y, r, cl, c'. do 4 (split; [assumption|]). rewrite <- Er in Ex. rewrite (app_assoc ui r) in Ex. apply app_inv_tail in Ex. exact Ex.
Qed.

(** ** Where each group is in what the server wrote (HF-F71, HF-F72)

    [s_left] is what is still to be written of the last group decided on:
    what is out is the texts of the groups before it, and then a beginning
    of its text. *)
Definition Out (s : sconn) : Prop :=
  s_left s = [] \/ exists n sd v x a ws h, s_done s = S n /\ s_said s = sd ++ [ws] /\ Replies (firstn n (s_log s)) sd v CKeep /\
    nth_error (s_log s) n = Some a /\ Replied a ws (x ++ s_left s) h /\ s_out s = v ++ x.
Lemma firstn_snoc_le {A : Type} n (l : list A) a : n <= length l -> firstn n (l ++ [a]) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite app_nil_r. reflexivity. Qed.
Lemma out_step c s s' : SInv c s -> Out s -> SStep c s s' -> Out s'.
Proof.
  intros I O H. pose proof (si_done _ _ I) as D. destruct (si_said _ _ I) as (k & P & K).
  destruct H as [y E G|e E Ne|a m z b Ow R En|m z Ow R|a ws w k0 cl Ow L N Rp T Cc Cd To Sa|a ws w Ow L N Ls Rp Sw|v u L Ow|G|G];
    unfold Out in *; cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write]; try exact O.
  - destruct O as [O|(n & sd & v & x & a0 & ws & h & Dn & Sd & Rr & Na & Ra & So)]; [left; exact O|right].
    exists n, sd, v, x, a0, ws, h. split; [exact Dn|]. split; [exact Sd|]. rewrite firstn_snoc_le by lia. split; [exact Rr|].
    split; [rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact Na|]. split; [exact Ra|exact So].
  - right. rewrite L, app_nil_r in P. rewrite (K Ow) in P. exists (s_done s), (s_said s), (s_out s), [], a, ws, k0. split; [reflexivity|split; [reflexivity|split; [exact P|split; [exact N|split; [exact Rp|symmetry; apply app_nil_r]]]]].
  - right. rewrite L, app_nil_r in P. rewrite (K Ow) in P. exists (s_done s), (s_said s), (s_out s), [], a, ws, CTunnel. split; [reflexivity|split; [reflexivity|split; [exact P|split; [exact N|split; [exact Rp|symmetry; apply app_nil_r]]]]].
  - destruct O as [O|(n & sd & v0 & x & a0 & ws & h & Dn & Sd & Rr & Na & Ra & So)].
    + rewrite O in L. symmetry in L. apply app_eq_nil in L as [-> ->]. left. reflexivity.
    + right. exists n, sd, v0, (x ++ v), a0, ws, h. split; [exact Dn|]. split; [exact Sd|]. split; [exact Rr|]. split; [exact Na|].
      rewrite L in Ra. rewrite <- app_assoc. split; [exact Ra|]. rewrite So, app_assoc. reflexivity.
Qed.
Lemma run_out c s : SRun c sfresh s -> SInv c s /\ Out s.
Proof.
  induction 1 as [|s1 s2 _ [I O] H]; [split; [apply fresh_inv|left; reflexivity]|]. split; [exact (step_inv _ _ _ I H)|exact (out_step _ _ _ I O H)].
Qed.

Lemma replies_split l rs v k i : Replies l rs v k -> i < length rs ->
  exists v0 w v1 a ws h, v = v0 ++ w ++ v1 /\ Replies (firstn i l) (firstn i rs) v0 CKeep /\ nth_error l i = Some a /\ nth_error rs i = Some ws /\ Replied a ws w h.
Proof.
  induction 1 as [|l rs v a ws w k R IH Rp]; intros L; [cbn in L; lia|]. pose proof (replies_length _ _ _ _ R) as Lr. rewrite length_app in L. cbn in L.
  destruct (Nat.lt_ge_cases i (length rs)) as [Li|Li].
  - destruct (IH Li) as (v0 & w0 & v1 & a0 & ws0 & h & E & R0 & Na & Nw & Rp0). exists v0, w0, (v1 ++ w), a0, ws0, h.
    split; [rewrite E, !app_assoc; reflexivity|]. rewrite !firstn_snoc_le by lia. split; [exact R0|].
    split; [rewrite nth_error_app1 by lia; exact Na|]. split; [rewrite nth_error_app1 by lia; exact Nw|exact Rp0].
  - assert (Ei : i = length rs) by lia. subst i. exists v, w, [], a, ws, k. split; [rewrite app_nil_r; reflexivity|].
    rewrite !firstn_snoc_le by lia. rewrite Lr at 1. rewrite !firstn_all. split; [exact R|].
    split; [rewrite nth_error_app2, Lr, Nat.sub_diag by lia; reflexivity|]. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact Rp].
Qed.

(** A written group is in what is out, right after the groups before it:
    the octets the server actually wrote for the [i]-th entry. *)
Theorem written_out c s i : SRun c sfresh s -> Written s i ->
  exists v0 w t a ws h, s_out s = v0 ++ w ++ t /\ Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\
    nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\ Replied a ws w h.
Proof.
  intros R W. destruct (run_out _ _ R) as [I O]. pose proof (said_done _ _ R) as Ls. destruct (si_said _ _ I) as (k & P & _).
  pose proof (si_done _ _ I) as D.
  destruct O as [O|(n & sd & v & x & a & ws & h & Dn & Sd & Rr & Na & Ra & So)].
  - rewrite O, app_nil_r in P. assert (L : i < length (s_said s)) by (rewrite Ls; destruct W as [W|[W _]]; lia).
    destruct (replies_split _ _ _ _ _ P L) as (v0 & w & v1 & a & ws & h & E & R0 & Na & Nw & Rp).
    rewrite firstn_firstn, Nat.min_l in R0 by (destruct W as [W|[W _]]; lia). rewrite nth_error_firstn in Na. destruct (Nat.ltb_spec i (s_done s)); [|discriminate Na].
    exists v0, w, v1, a, ws, h. auto.
  - assert (Lsd : length sd = n) by (rewrite Sd, length_app in Ls; cbn in Ls; lia).
    destruct W as [W|[W L]].
    + assert (Li : i < length sd) by lia. destruct (replies_split _ _ _ _ _ Rr Li) as (v0 & w & v1 & a0 & ws0 & h0 & E & R0 & Na0 & Nw & Rp).
      rewrite firstn_firstn, Nat.min_l in R0 by lia. rewrite nth_error_firstn in Na0. destruct (Nat.ltb_spec i n); [|discriminate Na0].
      exists v0, w, (v1 ++ x), a0, ws0, h0. split; [rewrite So, E, <- !app_assoc; reflexivity|]. rewrite Sd, firstn_snoc_le by lia.
      split; [exact R0|]. split; [exact Na0|]. split; [rewrite nth_error_app1 by lia; exact Nw|exact Rp].
    + assert (Ei : i = n) by lia. subst i. rewrite L, app_nil_r in Ra. exists v, x, [], a, ws, h. split; [rewrite So, app_nil_r; reflexivity|].
      rewrite Sd, firstn_snoc_le by lia. rewrite <- Lsd at 2. rewrite firstn_all. split; [exact Rr|]. split; [exact Na|].
      split; [rewrite nth_error_app2, Lsd, Nat.sub_diag by lia; reflexivity|exact Ra].
Qed.
(** The last group decided on, while some of it is still to write: what
    is out of it is a beginning of its text, right after the groups before
    it, and the rest is [s_left].  So [Begun] is about the octets out. *)
Theorem last_out c s n : SRun c sfresh s -> s_done s = S n -> s_left s <> [] ->
  exists v0 x a ws h, s_out s = v0 ++ x /\ Replies (firstn n (s_log s)) (firstn n (s_said s)) v0 CKeep /\
    nth_error (s_log s) n = Some a /\ nth_error (s_said s) n = Some ws /\ Replied a ws (x ++ s_left s) h.
Proof.
  intros R Dn Nl. destruct (run_out _ _ R) as [I O]. pose proof (said_done _ _ R) as Ls.
  destruct O as [O|(n' & sd & v & x & a & ws & h & Dn' & Sd & Rr & Na & Ra & So)]; [contradiction|].
  rewrite Dn in Dn'. injection Dn' as <-. assert (Lsd : length sd = n) by (rewrite Sd, length_app in Ls; cbn in Ls; lia).
  exists v, x, a, ws, h. split; [exact So|]. rewrite Sd, firstn_snoc_le by lia. rewrite <- Lsd at 2. rewrite firstn_all.
  split; [exact Rr|]. split; [exact Na|]. split; [rewrite nth_error_app2, Lsd, Nat.sub_diag by lia; reflexivity|exact Ra].
Qed.

(** ** The client's place moves on only past a recorded response (HF-F72)

    [c_owner] moves past a request also when the client refuses what came
    for it ([K_skip]).  Under [Steady] and [Framings] that does not happen
    to a completed request: it has a response recorded for it, as many as
    the server wrote. *)
Lemma wrote_nonempty m up ws w d k : Wrote m up ws w d k -> ws <> [].
Proof. destruct 1; discriminate. Qed.
Lemma replied_nonempty a ws w h : Replied a ws w h -> ws <> [].
Proof. destruct a as [q|st m]; [intros (d & W); exact (wrote_nonempty _ _ _ _ _ _ W)|intros (r & d & -> & _); discriminate]. Qed.
Theorem received_recorded c d k s i : Steady c d (k, s) -> Framings k s -> i < c_owner k -> exists r, In (i, r) (c_got k).
Proof.
  intros Sy F L. destruct (proj2 (conn_responses _ _ _ _ Sy F) i L) as (ws & W & F2).
  destruct (server_reply _ _ _ _ (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy)))) W) as (a & w & h & _ & Rp & _).
  destruct (got_of i (c_got k)) as [|r rs] eqn:G; [inversion F2; subst; destruct (replied_nonempty _ _ _ _ Rp eq_refl)|].
  exists r. apply in_got_of. rewrite G. left. reflexivity.
Qed.
