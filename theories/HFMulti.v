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
    - [Framings]: a refusal, or the connection's own 408 (HS-O44c), is
      framed as a response to HEAD exactly when the request in that place
      is a HEAD.  A server that refuses before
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
(** The method an entry's answer is framed for, when the server chose it. *)
Definition framed (a : entry) : option bytes := match a with Took _ => None | Refused _ m => Some m | Idled m => Some m end.
Definition Framings (k : cconn) (s : sconn) : Prop :=
  forall i a m q, nth_error (s_log s) i = Some a -> framed a = Some m -> nth_error (c_sent k) i = Some q -> bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD.
(** The same at one place. A step of the server that answers a request
    needs it at that place only (HS-O52). *)
Definition FramedAt (i : nat) (k : cconn) (s : sconn) : Prop :=
  forall a m q, nth_error (s_log s) i = Some a -> framed a = Some m -> nth_error (c_sent k) i = Some q -> bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD.
Lemma framed_everywhere k s : Framings k s <-> forall i, FramedAt i k s.
Proof. split; [intros F i a m q; exact (F i a m q)|intros F i a m q; exact (F i a m q)]. Qed.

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
  intros H F i a m q N Fa Q. destruct H as [k k' s S1 _|k s s' S1 _]; cbn [fst snd] in *.
  - exact (F i a m q N Fa (grows_nth _ _ _ _ (kstep_grows _ _ _ S1) Q)).
  - exact (F i a m q (grows_nth _ _ _ _ (proj1 (sstep_grows _ _ _ S1)) N) Fa Q).
Qed.

(** ** Each place, as the client's method reads it *)
Lemma group_client_at c d k s i a q ws w kk : JRun c d jfresh (k, s) -> FramedAt i k s -> nth_error (s_log s) i = Some a -> nth_error (c_sent k) i = Some q ->
  Replied a ws w kk -> exists dd, Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof.
  intros R F N Q Rp. destruct a as [q'|st m|m].
  - destruct (conn_requests _ _ _ _ _ _ R N) as (q0 & Q0 & X & _). rewrite Q in Q0. injection Q0 as <-. destruct Rp as (dd & W).
    exists dd. rewrite <- (offers_sim _ _ X), <- (proj1 X) in W. exact W.
  - destruct Rp as (r & dd & -> & St & W). exists dd. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
    destruct (refused_in _ _ _ _ _ _ _ _ _ (server_log _ _ R2) (nth_error_In _ _ N)) as (y & u & v & e & _ & _ & H). pose proof (refused_status _ _ _ _ _ H) as I0.
    destruct (refused_framing m _ I0) as [T1 N1]. destruct (refused_framing (req_method q) _ I0) as [T2 N2]. rewrite <- St in *.
    apply (wrote_method m _ false _ r w dd kk); [congruence|rewrite N1, N2; exact (F _ _ _ N eq_refl Q)| |exact W].
    intros E. rewrite E in I0. cbn [In] in I0. repeat (destruct I0 as [I0|I0]; [discriminate I0|]). exact I0.
  - destruct Rp as (r & dd & -> & St & W). exists dd.
    destruct (refused_framing m 408 ltac:(cbn; tauto)) as [T1 N1]. destruct (refused_framing (req_method q) 408 ltac:(cbn; tauto)) as [T2 N2]. rewrite <- St in *.
    apply (wrote_method m _ false _ r w dd kk); [congruence|rewrite N1, N2; exact (F _ _ _ N eq_refl Q)| |exact W].
    intros E. rewrite St in E. discriminate E.
Qed.
Lemma group_client c d k s i a q ws w kk : JRun c d jfresh (k, s) -> Framings k s -> nth_error (s_log s) i = Some a -> nth_error (c_sent k) i = Some q ->
  Replied a ws w kk -> exists dd, Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof. intros R F. exact (group_client_at c d k s i a q ws w kk R (F i)). Qed.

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

(** ** HF-R4: what the server wrote before the content

    The responses of [s_pre] are written in the place of the request whose
    content the server has not read, before the entry for it is made: the
    client may read them, the 1xx ones and the final one, while its
    request is still being written.  [vgroups]: the groups the client may
    read, that one included; [vopen]: those of [s_pre] that are not yet a
    group with a final response; [wleft]: the write side, as far as
    groups go (open while such a group is). *)
Inductive IText (m : bytes) : list response -> bytes -> Prop :=
| IT_nil : IText m [] []
| IT_snoc l p r u k0 : IText m l p -> RspOctets rstrict m u r k0 -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false -> IText m (l ++ [r]) (p ++ u).
Lemma itext_wrote m up l p rest w d k : IText m l p -> Wrote m up rest w d k -> Wrote m up (l ++ rest) (p ++ w) d k.
Proof.
  intros T. revert rest w. induction T as [|l p r u k0 T IH U I0 N]; intros rest w W; [exact W|].
  rewrite <- !app_assoc. apply IH. cbn [app]. exact (W_interim _ _ r u k0 rest w d k U I0 N W).
Qed.
Lemma rsp_text_unique m u1 u2 r1 r2 k1 k2 b1 b2 : RspOctets rstrict m u1 r1 k1 -> RspOctets rstrict m u2 r2 k2 -> u1 ++ b1 = u2 ++ b2 -> u1 = u2 /\ b1 = b2.
Proof.
  intros U1 U2 E. pose proof (proj2 (U1 false) b1) as R1. pose proof (proj2 (U2 false) b2) as R2. cbv beta in R1, R2. rewrite E in R1.
  destruct (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R1 R2) as [Eb _]. subst b2. split; [exact (app_inv_tail _ _ _ E)|reflexivity].
Qed.
Definition vopen (s : sconn) : list (response * bytes) := if pre_final (s_pre s) then [] else s_pre s.
Definition wleft (s : sconn) : wmode := match vopen s with [] => s_write s | _ :: _ => WOpen end.
Definition OpenOk (m : bytes) (e : response * bytes) : Prop :=
  (exists k0, RspOctets rstrict m (snd e) (fst e) k0) /\ interim (rsp_status (fst e)) = true /\ says_close (rsp_fields (fst e)) = false.
Inductive PreWell (m : bytes) : list (response * bytes) -> Prop :=
| PW_nil : PreWell m []
| PW_int l r t k0 : PreWell m l -> pre_final l = false -> RspOctets rstrict m t r k0 -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false ->
    PreWell m (l ++ [(r, t)])
| PW_fin l r t k0 : PreWell m l -> pre_final l = false -> RspOctets rstrict m t r k0 -> interim (rsp_status r) = false -> rsp_status r <> 101 ->
    PreWell m (l ++ [(r, t)]).

Lemma pre_final_snoc d e : pre_final (d ++ [e]) = pre_final d || negb (interim (rsp_status (fst e))).
Proof. unfold pre_final. rewrite existsb_app. cbn. rewrite orb_false_r. reflexivity. Qed.
Lemma pre_text_snoc d r t : pre_text (d ++ [(r, t)]) = pre_text d ++ t.
Proof. rewrite pre_text_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma map_skipn {A B : Type} (f : A -> B) n l : map f (skipn n l) = skipn n (map f l).
Proof. revert l. induction n as [|n IH]; intros [|a l]; cbn; auto. Qed.
Lemma map_firstn {A B : Type} (f : A -> B) n l : map f (firstn n l) = firstn n (map f l).
Proof. revert l. induction n as [|n IH]; intros [|a l]; cbn; auto. f_equal. apply IH. Qed.
Lemma skipn_snoc {A : Type} n (l : list A) a : n <= length l -> skipn n (l ++ [a]) = skipn n l ++ [a].
Proof. intros L. rewrite skipn_app. replace (n - length l) with 0 by lia. reflexivity. Qed.

Lemma forall_itext m l : Forall (OpenOk m) l -> IText m (map fst l) (pre_text l).
Proof.
  induction l as [|e l IH] using rev_ind; intros F; [constructor|]. apply Forall_app in F as [F1 F2]. inversion F2 as [|? ? ((k0 & U) & I0 & N) _]; subst.
  destruct e as [r t]. rewrite map_app, pre_text_snoc. exact (IT_snoc _ _ _ _ _ _ (IH F1) U I0 N).
Qed.
Lemma prewell_open m d : PreWell m d -> pre_final d = false -> Forall (OpenOk m) d.
Proof.
  induction 1 as [|l r t k0 P IH F U I0 N|l r t k0 P IH F U I0 N]; intros E; [constructor| |].
  - apply Forall_app. split; [exact (IH F)|]. constructor; [|constructor]. split; [eauto|auto].
  - rewrite pre_final_snoc in E. cbn [fst] in E. rewrite I0, orb_true_r in E. discriminate E.
Qed.
Lemma prewell_last m d : PreWell m d -> pre_final d = true -> exists l r t k0, d = l ++ [(r, t)] /\ Forall (OpenOk m) l /\
  RspOctets rstrict m t r k0 /\ interim (rsp_status r) = false /\ rsp_status r <> 101.
Proof.
  destruct 1 as [|l r t k0 P F U I0 N|l r t k0 P F U I0 N]; intros E; [discriminate E| |].
  - rewrite pre_final_snoc in E. cbn [fst] in E. rewrite F, I0 in E. discriminate E.
  - exists l, r, t, k0. split; [reflexivity|]. split; [exact (prewell_open _ _ P F)|auto].
Qed.
Lemma prewell_snoc m d r t k0 : PreWell m d -> pre_final d = false -> RspOctets rstrict m t r k0 -> rsp_status r <> 101 ->
  (interim (rsp_status r) = true -> says_close (rsp_fields r) = false) -> PreWell m (d ++ [(r, t)]).
Proof.
  intros P F U N C. destruct (interim (rsp_status r)) eqn:I0; [exact (PW_int _ _ _ _ _ P F U I0 (C eq_refl))|exact (PW_fin _ _ _ _ _ P F U I0 N)].
Qed.
Lemma open_wrote m up l r t k0 : Forall (OpenOk m) l -> RspOctets rstrict m t r k0 -> interim (rsp_status r) = false -> rsp_status r <> 101 ->
  Wrote m up (map fst l ++ [r]) (pre_text l ++ t) false k0.
Proof. intros F U I0 N. apply itext_wrote; [exact (forall_itext _ _ F)|]. apply W_final; [exact U|exact I0|intros X; contradiction]. Qed.
Lemma wrote_strip m up l p ws w d k : IText m l p -> Wrote m up (l ++ ws) (p ++ w) d k -> Wrote m up ws w d k.
Proof.
  intros T. revert ws w. induction T as [|l p r u k0 T IH U I0 N]; intros ws w W; [exact W|].
  rewrite <- !app_assoc in W. cbn [app] in W. apply IH in W.
  inversion W as [r' u' k' U' I'|r' u' C|r' u' k1 ws' w' d' k'' U' I' N' W']; subst.
  - congruence.
  - destruct (byclose_final _ _ _ C) as [X _]. congruence.
  - match goal with X : _ ++ _ = _ ++ _ |- _ => first [destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U U' X) as [_ <-]|destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U' U X) as [_ ->]] end. exact W'.
Qed.
Lemma forall_firstn {A : Type} (P : A -> Prop) n l : Forall P l -> Forall P (firstn n l).
Proof. intros F. rewrite <- (firstn_skipn n l) in F. apply Forall_app in F. exact (proj1 F). Qed.
Lemma forall_skipn {A : Type} (P : A -> Prop) n l : Forall P l -> Forall P (skipn n l).
Proof. intros F. rewrite <- (firstn_skipn n l) in F. apply Forall_app in F. exact (proj2 F). Qed.

Definition Ahead (k : cconn) (s : sconn) (T : bytes) : Prop :=
  let j := c_owner k in
  (j = vdone s /\ length (got_of j (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of j (c_got k))) (vopen s))) \/
  (j < vdone s /\ exists q ws rest w dd kk gs, nth_error (c_sent k) j = Some q /\ nth_error (vgroups s) j = Some ws /\
     ws = firstn (length (got_of j (c_got k))) ws ++ rest /\ rest <> [] /\ Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
     (dd = true -> gs = [] /\ wleft s <> WOpen) /\ Later (c_sent k) (vgroups s) (wleft s) (S j) (vdone s) gs /\ T = w ++ concat gs ++ pre_text (vopen s)).

Definition GI (said : list (list response)) (got : list (nat * response)) (owner : nat) : Prop :=
  forall i, got_of i got <> [] \/ i < owner -> exists ws, nth_error said i = Some ws /\
    Forall2 SentAs (firstn (length (got_of i got)) ws) (got_of i got) /\ (i < owner -> length (got_of i got) = length ws).
Definition GotInv (k : cconn) (s : sconn) : Prop := GI (vgroups s) (c_got k) (c_owner k).
(** The responses written early are those of a group for the client's
    request in that place. *)
Definition PreOk (k : cconn) (s : sconn) : Prop :=
  s_pre s <> [] -> exists q, nth_error (c_sent k) (s_done s) = Some q /\ PreWell (req_method q) (s_pre s).

Definition MInv (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ PreOk k s /\ c_owner k <= vdone s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ Ahead k s T).

Lemma minv_fresh : MInv cfresh sfresh.
Proof.
  split; [intros i [N|N]; [destruct N; reflexivity|cbn in N; lia]|]. split; [intros N; destruct (N eq_refl)|]. split; [cbn; lia|].
  intros _. exists [], []. split; [reflexivity|]. split; [reflexivity|]. left. cbn. auto.
Qed.

Lemma replies_length l rs v k : Replies l rs v k -> length rs = length l.
Proof. induction 1; [reflexivity|rewrite !length_app; cbn; lia]. Qed.

Lemma later_same sent said said' wm wm' i n gs : Later sent said wm i n gs -> (forall j, j < n -> nth_error said' j = nth_error said j) -> (wm <> WOpen -> wm' <> WOpen) ->
  Later sent said' wm' i n gs.
Proof.
  intros H E M. induction H as [i n Ei|i n q ws w dd kk gs Q W Wr D L IH]; [apply L_nil; exact Ei|].
  pose proof (later_len _ _ _ _ _ _ L) as Ln. apply (L_cons _ _ _ _ _ q ws w dd kk); [exact Q|rewrite E by lia; exact W|exact Wr| |exact (IH E)].
  intros X. destruct (D X). auto.
Qed.
Lemma ahead_same k s s' T : Ahead k s T -> vdone s' = vdone s -> vopen s' = vopen s -> (forall j, j < vdone s -> nth_error (vgroups s') j = nth_error (vgroups s) j) ->
  (wleft s <> WOpen -> wleft s' <> WOpen) -> Ahead k s' T.
Proof.
  intros [(J & L & ->)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)] Dn Eo Eg M.
  - left. rewrite Dn, Eo. auto.
  - right. rewrite Dn, Eo. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. split; [exact Q|]. split; [rewrite Eg by exact J; exact W|]. do 3 (split; [assumption|]).
    split; [intros X; destruct (D X); auto|]. split; [|reflexivity]. apply (later_same _ _ _ _ _ _ _ _ L); [intros j0 Lj; rewrite Eg by lia; reflexivity|exact M].
Qed.
(** A step that does not touch what was said, done or written early. *)
Lemma ahead_kept k s s' T : Ahead k s T -> s_said s' = s_said s -> s_done s' = s_done s -> s_pre s' = s_pre s -> (s_write s <> WOpen -> s_write s' <> WOpen) -> Ahead k s' T.
Proof.
  intros A Es Ed Ep M. apply (ahead_same _ _ _ _ A).
  - unfold vdone. rewrite Ed, Ep. reflexivity.
  - unfold vopen. rewrite Ep. reflexivity.
  - intros j _. unfold vgroups. rewrite Es, Ep. reflexivity.
  - unfold wleft, vopen. rewrite Ep. destruct (if pre_final (s_pre s) then [] else s_pre s); auto.
Qed.
Lemma gi_same said said' got o : GI said got o -> (forall i, got_of i got <> [] \/ i < o -> nth_error said' i = nth_error said i) -> GI said' got o.
Proof. intros G E i Hi. rewrite (E i Hi). exact (G i Hi). Qed.
Lemma gi_last said got o i ws ws' : GI (said ++ [ws]) got o -> length said = i -> o <= i -> GI (said ++ [ws ++ ws']) got o.
Proof.
  intros G L O j Hj. destruct (G j Hj) as (v & N & F & Lv). destruct (Nat.lt_ge_cases j (length said)) as [Lt|Ge].
  - exists v. rewrite nth_error_app1 in * by exact Lt. auto.
  - rewrite nth_error_app2 in N by exact Ge. destruct (j - length said) as [|x] eqn:X; [|destruct x; discriminate N]. injection N as <-.
    exists (ws ++ ws'). rewrite nth_error_app2, X by exact Ge. split; [reflexivity|]. split; [|intros Y; lia].
    assert (Lg : length (got_of j got) <= length ws) by (rewrite <- (Forall2_length F), length_firstn; lia).
    rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) Lg), app_nil_r. exact F.
Qed.

Lemma later_snoc' sent said said' wm wm' i n gs q ws w dd kk : Later sent said wm i n gs -> (forall j, j < n -> nth_error said' j = nth_error said j) ->
  wm = WOpen -> nth_error sent n = Some q -> nth_error said' n = Some ws ->
  Wrote (req_method q) (offers_upgrade q) ws w dd kk -> (dd = true -> wm' <> WOpen) -> Later sent said' wm' i (S n) (gs ++ [w]).
Proof.
  intros H E O Q W Wr D. subst wm. induction H as [i n0 Ei|i n0 q0 ws0 w0 dd0 kk0 gs Q0 W0 Wr0 D0 L IH]; cbn [app].
  - subst. apply (L_cons _ _ _ _ _ q ws w dd kk); auto. apply L_nil. reflexivity.
  - pose proof (later_len _ _ _ _ _ _ L) as Ln. apply (L_cons _ _ _ _ _ q0 ws0 w0 dd0 kk0); [exact Q0|rewrite E by lia; exact W0|exact Wr0| |exact (IH E Q W)].
    intros X. destruct (D0 X) as [_ N]. destruct (N eq_refl).
Qed.

Lemma firstn_group n (d : list (response * bytes)) ws : n <= length d -> map fst d ++ ws = firstn n (map fst d ++ ws) ++ (map fst (skipn n d) ++ ws).
Proof.
  intros L. rewrite firstn_app, length_map, (proj2 (Nat.sub_0_le n (length d))) by exact L. cbn [firstn]. rewrite app_nil_r, map_skipn, app_assoc, firstn_skipn. reflexivity.
Qed.
Lemma rsp101_tunnel' rp m u r k : RspOctets rp m u r k -> rsp_status r = 101 -> k = CTunnel.
Proof.
  intros U S. destruct (U false) as [_ H]. specialize (H []). inversion H as [x maj minor st rs fs x1 body tr x' c0 c1 Hh Hm Hb Hc]; subst. cbn in S. subst st.
  apply rsp_kind_reads in Hb as (_ & _ & T). unfold rsp_kind, tunnel in T. rewrite orb_true_r in T. pose proof (proj2 T eq_refl) as E. rewrite E in Hc. exact Hc.
Qed.
Lemma ahead_le k s T : Ahead k s T -> c_owner k <= vdone s.
Proof. intros [(J & _)|(J & _)]; lia. Qed.
Lemma vgroups_below s i : length (s_said s) = s_done s -> i < s_done s -> nth_error (vgroups s) i = nth_error (s_said s) i.
Proof. intros L I0. unfold vgroups. apply nth_error_app1. lia. Qed.
Lemma vopen_open s : pre_final (s_pre s) = false -> vopen s = s_pre s.
Proof. unfold vopen. intros ->. reflexivity. Qed.
Lemma vdone_open s : pre_final (s_pre s) = false -> vdone s = s_done s.
Proof. unfold vdone. intros ->. lia. Qed.
Lemma wleft_open s : s_write s = WOpen -> wleft s = WOpen.
Proof. unfold wleft. intros O. destruct (vopen s); auto. Qed.
(** A new group in place [s_done]: the one begun early, now ended, or a whole one. *)
Lemma gi_group said (pre : list (response * bytes)) got o ws : GI (said ++ match pre with [] => [] | _ :: _ => [map fst pre] end) got o -> o <= length said ->
  GI (said ++ [map fst pre ++ ws]) got o.
Proof.
  intros G O. destruct pre as [|e pre].
  - rewrite app_nil_r in G. apply (gi_same _ _ _ _ G). intros i Hi. destruct (G i Hi) as (v & N & _). apply nth_error_app1. apply nth_error_Some. congruence.
  - exact (gi_last _ _ _ (length said) _ _ G eq_refl O).
Qed.

(** The bound below is used for one thing: a request at the place being
    answered.  [server_step_q] asks for exactly that.

    [server_step_at] asks for the agreement of framing at that place too,
    and only there. An answer takes the place [s_done s] of the state
    BEFORE the step, while the entry is read in the log of the state
    after it; at any later place, the last one included, the two sides
    may differ. A step that answers nothing asks for no agreement. *)
Lemma server_step_at c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  (s_done s < s_done s' -> exists q, nth_error (c_sent k) (s_done s) = Some q) -> (s_done s < s_done s' -> FramedAt (s_done s) k s') -> MInv k s -> MInv k s'.
Proof.
  intros R H B Fn Dn F [G [Po [Ob P]]]. pose proof (JR_step _ _ _ _ _ R (J_server _ _ _ _ _ H B Fn)) as R'. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls. rewrite length_firstn, Nat.min_l in Ls by exact Dl.
  destruct H as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls' Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G0|G0];
    try (split; [exact G|]; split; [exact Po|]; split; [exact Ob|]; intros Rd; destruct (P Rd) as (cons & T & E1 & E2 & A); exists cons, T; split; [exact E1|]; split; [exact E2|];
         apply (ahead_kept _ _ _ _ A); cbn; auto; congruence; fail).
  - (* answered: the group in place [s_done], begun early or not *)
    assert (Q : exists q, nth_error (c_sent k) (s_done s) = Some q) by (apply Dn; cbn; lia).
    destruct Q as (q & Q). destruct (group_client_at _ _ _ _ _ _ _ _ _ _ R' (F ltac:(cbn; lia)) N Q Rp) as (dd & Wr).
    set (s1 := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ ws]) (s_out s) w (if cl then WLast else WOpen) []).
    assert (Wl : wleft s1 = if cl then WLast else WOpen) by reflexivity.
    assert (Dd : dd = true -> wleft s1 <> WOpen) by (intros X; subst dd; rewrite Wl, (Cc (wrote_close _ _ _ _ _ Wr)); discriminate).
    destruct (pre_final (s_pre s)) eqn:Pr.
    + destruct (Pf eq_refl) as [-> ->]. assert (Np : s_pre s <> []) by (intros X; rewrite X in Pr; discriminate Pr).
      assert (Eg : vgroups s1 = vgroups s) by (unfold s1, vgroups; cbn [s_said s_pre]; destruct (s_pre s); [contradiction|rewrite !app_nil_r; reflexivity]).
      split; [unfold GotInv; rewrite Eg; exact G|]. split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone in *; cbn [s_done s_pre]; rewrite Pr in Ob; cbn; lia|].
      intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. cbn [s_out s_left]. split; [rewrite L in E2; exact E2|].
      apply (ahead_same _ _ _ _ A); [unfold vdone; cbn [s_done s_pre]; rewrite Pr; cbn; lia|unfold vopen; cbn [s_pre]; rewrite Pr; reflexivity|intros j _; rewrite Eg; reflexivity|].
      intros X. exfalso. apply X. apply wleft_open, O.
    + rewrite (vdone_open _ Pr) in Ob. assert (Wo : wleft s = WOpen) by exact (wleft_open _ O).
      assert (Wq : PreWell (req_method q) (s_pre s)) by (destruct (s_pre s) as [|e l] eqn:Ep; [apply PW_nil|destruct (Po ltac:(rewrite Ep; discriminate)) as (q0 & Q0 & W0); rewrite Q in Q0; injection Q0 as <-; rewrite Ep in W0; exact W0]).
      assert (Fo : Forall (OpenOk (req_method q)) (s_pre s)) by exact (prewell_open _ _ Wq Pr).
      assert (Ng : nth_error (vgroups s1) (s_done s) = Some (map fst (s_pre s) ++ ws)) by (unfold vgroups, s1; cbn [s_said s_pre]; rewrite app_nil_r, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
      assert (Eb : forall j, j < s_done s -> nth_error (vgroups s1) j = nth_error (vgroups s) j).
      { intros j Lj. unfold vgroups, s1. cbn [s_said s_pre]. rewrite app_nil_r, !nth_error_app1 by lia. reflexivity. }
      split; [unfold GotInv, s1, vgroups; cbn [s_said s_pre]; rewrite app_nil_r; apply gi_group; [exact G|rewrite Ls; exact Ob]|].
      split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone, s1; cbn [s_done s_pre]; cbn; lia|].
      intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, (T ++ w). split; [exact E1|].
      split; [unfold s1; cbn [s_out s_left]; rewrite L, app_nil_r in E2; rewrite E2, app_assoc; reflexivity|].
      assert (Eo : vopen s1 = []) by reflexivity. assert (Ed : vdone s1 = S (s_done s)) by (unfold vdone, s1; cbn; lia).
      destruct A as [(J & Lg & ET)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E0 & N0 & Wr0 & D0 & L0 & ET)].
      * right. rewrite (vdone_open _ Pr) in J. rewrite (vopen_open _ Pr) in Lg, ET. rewrite Ed. split; [lia|]. rewrite J. rewrite J in Lg, ET.
        set (n := length (got_of (s_done s) (c_got k))) in *.
        assert (Ws : Wrote (req_method q) (offers_upgrade q) (map fst (skipn n (s_pre s)) ++ ws) (pre_text (skipn n (s_pre s)) ++ w) dd kk).
        { rewrite <- (firstn_skipn n (s_pre s)), map_app, pre_text_app, <- !app_assoc in Wr. apply (wrote_strip _ _ _ _ _ _ _ _ (forall_itext _ _ (forall_firstn _ n _ Fo)) Wr). }
        exists q, (map fst (s_pre s) ++ ws), (map fst (skipn n (s_pre s)) ++ ws), (pre_text (skipn n (s_pre s)) ++ w), dd, kk, [].
        split; [exact Q|]. split; [exact Ng|]. split; [exact (firstn_group _ _ _ Lg)|].
        split; [exact (wrote_some _ _ _ _ _ _ Ws)|]. split; [exact Ws|]. split; [intros X; split; [reflexivity|exact (Dd X)]|]. split; [apply L_nil; reflexivity|].
        rewrite ET, Eo. cbn. rewrite !app_nil_r. reflexivity.
      * right. rewrite Ed. rewrite (vdone_open _ Pr) in J, L0. rewrite (vopen_open _ Pr) in ET. split; [lia|].
        exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [pre_text (s_pre s) ++ w]). split; [exact Q0|]. split; [rewrite Eb by exact J; exact W0|]. do 3 (split; [assumption|]).
        split; [intros X; destruct (D0 X) as [_ Y]; contradiction|].
        split; [exact (later_snoc' _ _ _ _ _ _ _ _ _ _ _ _ _ L0 Eb Wo Q Ng Wr Dd)|]. rewrite ET, Eo, concat_app. cbn. rewrite !app_nil_r, <- !app_assoc. reflexivity.
  - (* a switch: as an answer *)
    assert (Q : exists q, nth_error (c_sent k) (s_done s) = Some q) by (apply Dn; cbn; lia).
    destruct Q as (q & Q). destruct (group_client_at _ _ _ _ _ _ _ _ _ _ R' (F ltac:(cbn; lia)) N Q Rp) as (dd & Wr).
    set (s1 := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ ws]) (s_out s) w WSwitched []).
    assert (Dd : dd = true -> wleft s1 <> WOpen) by (intros _; discriminate).
    rewrite (vdone_open _ Pf) in Ob. assert (Wo : wleft s = WOpen) by exact (wleft_open _ O).
    assert (Wq : PreWell (req_method q) (s_pre s)) by (destruct (s_pre s) as [|e l] eqn:Ep; [apply PW_nil|destruct (Po ltac:(rewrite Ep; discriminate)) as (q0 & Q0 & W0); rewrite Q in Q0; injection Q0 as <-; rewrite Ep in W0; exact W0]).
    assert (Fo : Forall (OpenOk (req_method q)) (s_pre s)) by exact (prewell_open _ _ Wq Pf).
    assert (Ng : nth_error (vgroups s1) (s_done s) = Some (map fst (s_pre s) ++ ws)) by (unfold vgroups, s1; cbn [s_said s_pre]; rewrite app_nil_r, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
    assert (Eb : forall j, j < s_done s -> nth_error (vgroups s1) j = nth_error (vgroups s) j).
    { intros j Lj. unfold vgroups, s1. cbn [s_said s_pre]. rewrite app_nil_r, !nth_error_app1 by lia. reflexivity. }
    split; [unfold GotInv, s1, vgroups; cbn [s_said s_pre]; rewrite app_nil_r; apply gi_group; [exact G|rewrite Ls; exact Ob]|].
    split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone, s1; cbn [s_done s_pre]; cbn; lia|].
    intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, (T ++ w). split; [exact E1|].
    split; [unfold s1; cbn [s_out s_left]; rewrite L, app_nil_r in E2; rewrite E2, app_assoc; reflexivity|].
    assert (Eo : vopen s1 = []) by reflexivity. assert (Ed : vdone s1 = S (s_done s)) by (unfold vdone, s1; cbn; lia).
    destruct A as [(J & Lg & ET)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E0 & N0 & Wr0 & D0 & L0 & ET)].
    + right. rewrite (vdone_open _ Pf) in J. rewrite (vopen_open _ Pf) in Lg, ET. rewrite Ed. split; [lia|]. rewrite J. rewrite J in Lg, ET.
      set (n := length (got_of (s_done s) (c_got k))) in *.
      assert (Ws : Wrote (req_method q) (offers_upgrade q) (map fst (skipn n (s_pre s)) ++ ws) (pre_text (skipn n (s_pre s)) ++ w) dd CTunnel).
      { rewrite <- (firstn_skipn n (s_pre s)), map_app, pre_text_app, <- !app_assoc in Wr. apply (wrote_strip _ _ _ _ _ _ _ _ (forall_itext _ _ (forall_firstn _ n _ Fo)) Wr). }
      exists q, (map fst (s_pre s) ++ ws), (map fst (skipn n (s_pre s)) ++ ws), (pre_text (skipn n (s_pre s)) ++ w), dd, CTunnel, [].
      split; [exact Q|]. split; [exact Ng|]. split; [exact (firstn_group _ _ _ Lg)|].
      split; [exact (wrote_some _ _ _ _ _ _ Ws)|]. split; [exact Ws|]. split; [intros X; split; [reflexivity|exact (Dd X)]|]. split; [apply L_nil; reflexivity|].
      rewrite ET, Eo. cbn. rewrite !app_nil_r. reflexivity.
    + right. rewrite Ed. rewrite (vdone_open _ Pf) in J, L0. rewrite (vopen_open _ Pf) in ET. split; [lia|].
      exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [pre_text (s_pre s) ++ w]). split; [exact Q0|]. split; [rewrite Eb by exact J; exact W0|]. do 3 (split; [assumption|]).
      split; [intros X; destruct (D0 X) as [_ Y]; contradiction|].
      split; [exact (later_snoc' _ _ _ _ _ _ _ _ _ _ _ _ _ L0 Eb Wo Q Ng Wr Dd)|]. rewrite ET, Eo, concat_app. cbn. rewrite !app_nil_r, <- !app_assoc. reflexivity.
  - (* an early response, in the place of the request whose header section was read *)
    destruct (conn_head _ _ _ _ _ R Mq) as (q' & Nq & Em & _ & _). rewrite <- Dq in Nq.
    set (s1 := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) t (if cl then WLast else WOpen) (s_pre s ++ [(r, t)])).
    rewrite (vdone_open _ Pf) in Ob. assert (Wo : wleft s = WOpen) by exact (wleft_open _ O).
    assert (Wq : PreWell (req_method q') (s_pre s)) by (destruct (s_pre s) as [|e l] eqn:Ep; [apply PW_nil|destruct (Po ltac:(rewrite Ep; discriminate)) as (q0 & Q0 & W0); rewrite Nq in Q0; injection Q0 as <-; rewrite Ep in W0; exact W0]).
    assert (Fo : Forall (OpenOk (req_method q')) (s_pre s)) by exact (prewell_open _ _ Wq Pf).
    rewrite <- Em in Ro. assert (N1 : rsp_status r <> 101) by (intros X; exact (T0 (rsp101_tunnel' _ _ _ _ _ Ro X))).
    assert (Wq' : PreWell (req_method q') (s_pre s ++ [(r, t)])) by (apply (prewell_snoc _ _ _ _ _ Wq Pf Ro N1); intros X; exact (proj1 (proj2 (Ir X)))).
    assert (Eg : vgroups s1 = s_said s ++ [map fst (s_pre s) ++ [r]]).
    { unfold vgroups, s1. cbn [s_said s_pre]. destruct (s_pre s) as [|e l]; [reflexivity|]. simpl. rewrite map_app. reflexivity. }
    assert (Ng : nth_error (vgroups s1) (s_done s) = Some (map fst (s_pre s) ++ [r])) by (rewrite Eg, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
    assert (Eb : forall j, j < s_done s -> nth_error (vgroups s1) j = nth_error (vgroups s) j).
    { intros j Lj. rewrite Eg. unfold vgroups. rewrite !nth_error_app1 by lia. reflexivity. }
    assert (Fs : pre_final (s_pre s1) = negb (interim (rsp_status r))) by (unfold s1; cbn [s_pre]; rewrite pre_final_snoc, Pf; reflexivity).
    split; [unfold GotInv; rewrite Eg; apply gi_group; [exact G|rewrite Ls; exact Ob]|].
    split; [intros _; exists q'; split; [exact Nq|exact Wq']|]. split; [unfold vdone; rewrite Fs; unfold s1; cbn [s_done]; destruct (negb _); lia|].
    intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, (T ++ t). split; [exact E1|].
    split; [unfold s1; cbn [s_out s_left]; rewrite L, app_nil_r in E2; rewrite E2, app_assoc; reflexivity|].
    destruct (interim (rsp_status r)) eqn:I0.
    + (* a 1xx: the group stays open *)
      assert (Eo : vopen s1 = s_pre s ++ [(r, t)]) by (unfold vopen; rewrite Fs; reflexivity).
      assert (Ed : vdone s1 = s_done s) by (unfold vdone; rewrite Fs; unfold s1; cbn; lia).
      destruct A as [(J & Lg & ET)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E0 & N0 & Wr0 & D0 & L0 & ET)].
      * left. rewrite (vdone_open _ Pf) in J. rewrite (vopen_open _ Pf) in Lg, ET. rewrite Ed, Eo. split; [exact J|]. rewrite length_app. split; [cbn; lia|].
        rewrite ET, skipn_snoc, pre_text_snoc by exact Lg. reflexivity.
      * right. rewrite Ed. rewrite (vdone_open _ Pf) in J, L0. rewrite (vopen_open _ Pf) in ET. split; [exact J|].
        exists q0, ws0, rest, w0, dd0, kk0, gs. split; [exact Q0|]. split; [rewrite Eb by exact J; exact W0|]. do 3 (split; [assumption|]).
        split; [intros X; destruct (D0 X) as [_ Y]; contradiction|].
        split; [apply (later_same _ _ _ _ _ _ _ _ L0); [exact Eb|intros X; contradiction]|]. rewrite ET, Eo, pre_text_snoc, <- !app_assoc. reflexivity.
    + (* the final response: the group is complete *)
      assert (Eo : vopen s1 = []) by (unfold vopen; rewrite Fs; reflexivity).
      assert (Ed : vdone s1 = S (s_done s)) by (unfold vdone; rewrite Fs; unfold s1; cbn; lia).
      destruct A as [(J & Lg & ET)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E0 & N0 & Wr0 & D0 & L0 & ET)].
      * right. rewrite (vdone_open _ Pf) in J. rewrite (vopen_open _ Pf) in Lg, ET. rewrite Ed. split; [lia|]. rewrite J. rewrite J in Lg, ET.
        set (n := length (got_of (s_done s) (c_got k))) in *.
        assert (Ws : Wrote (req_method q') (offers_upgrade q') (map fst (skipn n (s_pre s)) ++ [r]) (pre_text (skipn n (s_pre s)) ++ t) false k0)
          by exact (open_wrote _ _ _ _ _ _ (forall_skipn _ n _ Fo) Ro I0 N1).
        exists q', (map fst (s_pre s) ++ [r]), (map fst (skipn n (s_pre s)) ++ [r]), (pre_text (skipn n (s_pre s)) ++ t), false, k0, [].
        split; [exact Nq|]. split; [exact Ng|]. split; [exact (firstn_group _ _ _ Lg)|].
        split; [exact (wrote_some _ _ _ _ _ _ Ws)|]. split; [exact Ws|]. split; [intros X; discriminate X|]. split; [apply L_nil; reflexivity|].
        rewrite ET, Eo. cbn. rewrite !app_nil_r. reflexivity.
      * right. rewrite Ed. rewrite (vdone_open _ Pf) in J, L0. rewrite (vopen_open _ Pf) in ET. split; [lia|].
        exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [pre_text (s_pre s) ++ t]). split; [exact Q0|]. split; [rewrite Eb by exact J; exact W0|]. do 3 (split; [assumption|]).
        split; [intros X; destruct (D0 X) as [_ Y]; contradiction|].
        split; [exact (later_snoc' _ _ _ _ _ _ _ _ _ _ _ _ _ L0 Eb Wo Nq Ng (open_wrote _ _ _ _ _ _ Fo Ro I0 N1) (fun X => ltac:(discriminate X)))|].
        rewrite ET, Eo, concat_app. cbn. rewrite !app_nil_r, <- !app_assoc. reflexivity.
  - (* written: the text moves out *)
    split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. cbn [s_out s_left].
    split; [rewrite <- app_assoc, <- L; exact E2|]. apply (ahead_kept _ _ _ _ A); cbn; auto.
Qed.
Lemma server_step_q c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  (s_done s < s_done s' -> exists q, nth_error (c_sent k) (s_done s) = Some q) -> Framings k s' -> MInv k s -> MInv k s'.
Proof. intros R H B Fn Dn F. exact (server_step_at c d k s s' R H B Fn Dn (fun _ => F (s_done s))). Qed.

Lemma server_step c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  s_done s' <= length (c_sent k) -> Framings k s' -> MInv k s -> MInv k s'.
Proof.
  intros R H B Fn Dn. apply (server_step_q c d k s s' R H B Fn). intros Lt.
  destruct (nth_error (c_sent k) (s_done s)) eqn:X; [eauto|apply nth_error_None in X; lia].
Qed.

(** Where nothing was decided early the readable groups are the old
    fields (for invariants stated past HF's own, as HS's). *)
Lemma vopen_nopre s : s_pre s = [] -> vopen s = [].
Proof. unfold vopen. intros ->. destruct (pre_final []); reflexivity. Qed.
Lemma wleft_nopre s : s_pre s = [] -> wleft s = s_write s.
Proof. intros P. unfold wleft. rewrite (vopen_nopre _ P). reflexivity. Qed.
(** The client in front of the last group decided, with none of it read. *)
Lemma ahead_last k s q ws w dd kk : s_pre s = [] -> S (c_owner k) = s_done s -> nth_error (c_sent k) (c_owner k) = Some q ->
  nth_error (s_said s) (c_owner k) = Some ws -> got_of (c_owner k) (c_got k) = [] -> ws <> [] ->
  Wrote (req_method q) (offers_upgrade q) ws w dd kk -> (dd = true -> s_write s <> WOpen) -> Ahead k s w.
Proof.
  intros P Sj Q W Z N Wr D. unfold Ahead. rewrite (vgroups_nopre _ P), (vdone_nopre _ P), (vopen_nopre _ P), (wleft_nopre _ P). right.
  split; [lia|]. exists q, ws, ws, w, dd, kk, []. rewrite Z. cbn [length firstn app]. split; [exact Q|]. split; [exact W|].
  split; [reflexivity|]. split; [exact N|]. split; [exact Wr|]. split; [intros X; split; [reflexivity|exact (D X)]|].
  split; [apply L_nil; exact Sj|]. cbn. rewrite app_nil_r. reflexivity.
Qed.
(** With the write side ended no step changes the readable groups. *)
Lemma sstep_closed_vgroups d s s' : SStep d s s' -> s_write s <> WOpen -> vgroups s' = vgroups s.
Proof.
  intros H O. destruct H as [y E G0|e E Ne|a m z b O0 R0 En|m z O0 R0|a ws w kk cl O0 L N Rp T0 Cc Cd To Sa Pf|a ws w O0 L N Ls' Rp Sa Sw Pf|q r t k0 cl O0 L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O0|G0|G0];
    try (destruct (O O0)); reflexivity.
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
    wrote in this place, of a group the server has ended. *)
Lemma wleft_closed s : wleft s <> WOpen -> vopen s = [] /\ s_write s <> WOpen.
Proof. unfold wleft. destruct (vopen s); [auto|intros X; destruct (X eq_refl)]. Qed.
Lemma read_case c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q -> c_owner k < vdone s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> Ahead k s T ->
  exists ws r t, nth_error (vgroups s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ r :: t /\ SentAs r r' /\
    (is_final q r' = true -> t = []) /\ (is_final q r' = false -> says_close (rsp_fields r') = false) /\
    (is_final q r' = false -> exists u w' gs dd kk, c_in k = u ++ x' /\ T = u ++ w' ++ concat gs ++ pre_text (vopen s) /\ t <> [] /\ Wrote (req_method q) (offers_upgrade q) t w' dd kk /\
       (dd = true -> gs = [] /\ wleft s <> WOpen) /\ Later (c_sent k) (vgroups s) (wleft s) (S (c_owner k)) (vdone s) gs /\
       exists k0, RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = true /\ says_close (rsp_fields r) = false) /\
    (is_final q r' = true -> ck = CKeep -> exists u gs, c_in k = u ++ x' /\ T = u ++ concat gs ++ pre_text (vopen s) /\ Later (c_sent k) (vgroups s) (wleft s) (S (c_owner k)) (vdone s) gs /\
       exists k0, RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = false /\ (rsp_status r = 101 -> offers_upgrade q = true)).
Proof.
  intros Q Lo Hr ET A. destruct A as [(J & _)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)]; [lia|].
  rewrite Q in Q1. injection Q1 as <-. rewrite ET0 in ET.
  inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
  - destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = w) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sim q _ _ V); exact (final_interim q r I0 J0)).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [auto|]. split; [congruence|]. split; [congruence|].
    intros _ _. exists w, gs. split; [exact Ec|]. split; [reflexivity|]. split; [exact L|]. exists kk. auto.
  - destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo _]. rewrite Eo in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C.
    destruct (cut_read _ _ _ _ _ _ _ _ _ C Hr) as (V & _ & ->).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact V|]. destruct (byclose_final _ _ _ C) as [I1 N1].
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sent q _ _ V); exact (final_interim q r I1 (fun X => False_ind _ (N1 X)))).
    split; [auto|]. split; [congruence|]. split; [congruence|]. discriminate.
  - rewrite <- app_assoc in ET. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = u) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = false) by (rewrite <- (is_final_sim q _ _ V); exact (interim_not_final q r I0)).
    exists ws, r, ws'. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [congruence|].
    split; [intros _; rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))); exact NC|]. split; [|congruence].
    intros _. exists u, w', gs, dd, kk. rewrite <- !app_assoc. split; [exact Ec|]. split; [reflexivity|]. split; [exact (wrote_some _ _ _ _ _ _ W')|].
    split; [exact W'|]. split; [exact D|]. split; [exact L|]. exists k0. auto.
Qed.
(** ... or of the group begun early, still open: a 1xx. *)
Lemma read_open c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q -> PreOk k s -> c_owner k = vdone s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) ->
  exists r t rest, skipn (length (got_of (c_owner k) (c_got k))) (vopen s) = (r, t) :: rest /\ vopen s = s_pre s /\ vdone s = s_done s /\ SentAs r r' /\ is_final q r' = false /\
    says_close (rsp_fields r') = false /\ c_in k = t ++ x' /\ T = t ++ pre_text rest.
Proof.
  intros Q Po J Hr ET ET0. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r t] rest] eqn:Sk.
  { exfalso. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Hr. inversion Hr as [? ? ? Rr| | | | |]; subst. exact (resp_nonempty _ _ _ _ _ _ Rr). }
  assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk; discriminate Sk).
  destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk, Ne.
  assert (Ed : vdone s = s_done s) by exact (vdone_open _ Pr).
  destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, Ed, Q0 in Q. injection Q as <-.
  pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk in Fo.
  apply Forall_cons_iff in Fo as [((k0 & U) & I0 & NC) _]. cbn [fst snd] in U, I0, NC.
  assert (ET2 : t ++ pre_text rest = c_in k ++ bb).
  { rewrite <- ET, ET0. reflexivity. }
  destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET2 Hr) as (V & Z & u' & Ec).
  assert (Eu : u' = t) by (rewrite Ec, Z, <- (app_assoc u') in ET2; symmetry; exact (app_inv_tail _ _ _ ET2)). subst u'.
  exists r, t, rest. split; [reflexivity|]. split; [exact (vopen_open _ Pr)|]. split; [exact Ed|]. split; [exact (sim_sent _ _ V)|].
  split; [rewrite <- (is_final_sim q0 _ _ V); exact (interim_not_final q0 r I0)|].
  split; [rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))); exact NC|]. split; [exact Ec|]. rewrite ET0. reflexivity.
Qed.

Lemma refuse_allowed ro e m x : ClientSays ro e m x CRefuse -> RAllowed ro false m x RReject.
Proof. inversion 1; assumption. Qed.

Lemma ahead_client k k' s T : c_owner k' = c_owner k -> c_got k' = c_got k -> Grows (c_sent k) (c_sent k') -> Ahead k s T -> Ahead k' s T.
Proof.
  intros Eo Eg G [(J & L & ->)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)].
  - left. rewrite Eo, Eg. auto.
  - right. rewrite Eo, Eg. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. split; [exact (grows_nth _ _ _ _ G Q)|]. do 5 (split; [assumption|]).
    split; [exact (later_mono _ _ _ _ _ _ _ _ _ L G (grows_refl _) (fun X => X))|reflexivity].
Qed.

Lemma read_nonempty ro e m x r x' ck : ClientSays ro e m x (CRead r x' ck) -> x <> [].
Proof. inversion 1 as [? ? ? Rr| | | | |]; subst. intros ->. exact (resp_nonempty _ _ _ _ _ _ Rr). Qed.

Lemma client_step c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> s_done s <= length (c_sent k) -> MInv k s -> MInv k' s.
Proof.
  intros R H Dn [G [Po [Ob P]]]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ Ahead k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [intros Np; destruct (Po Np) as (q0 & Q0 & W0); exists q0; cbn [c_sent]; split; [exact (grows_nth _ _ _ _ (grows_snoc _ _) Q0)|exact W0]|].
    split; [rewrite Eo'; exact Ob|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    exact (ahead_client _ _ _ _ Eo' eq_refl (grows_snoc _ _) A).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { pose proof (run_inv _ _ _ (fresh_inv d) (proj1 (proj2 (conn_ends _ _ _ _ R)))) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls.
        rewrite length_firstn, Nat.min_l in Ls by exact Dl. unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [rewrite Eop, skipn_nil in Sk; discriminate Sk|].
        rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      split; [unfold GotInv; rewrite Eg; exact (got_add _ _ _ _ r0 (map fst rest) r false G (fun i x I0 => proj2 (Ow i x I0)) Nv Ew V (fun X => ltac:(discriminate X)))|].
      split; [exact Po|]. split; [rewrite Eg; exact Ob|].
      intros _. exists (cons ++ t), (pre_text rest). cbn [c_all c_in]. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET1, app_assoc; reflexivity|].
      left. rewrite Eg. split; [exact J|]. cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
      assert (Ls' : skipn (length (got_of (c_owner k) (c_got k)) + 1) (vopen s) = rest).
      { rewrite Nat.add_1_r. rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite Sk, skipn_app, length_firstn, Nat.min_l by exact Lg.
        replace (S (length (got_of (c_owner k) (c_got k))) - length (got_of (c_owner k) (c_got k))) with 1 by lia. rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
      rewrite Ls'. split; [|reflexivity]. assert (X : length (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) = length ((r0, t) :: rest)) by (rewrite Sk; reflexivity).
      rewrite length_skipn in X. cbn in X. lia.
    + assert (Lo : c_owner k < vdone s) by lia.
      destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
      split.
      * unfold GotInv. rewrite Eg. exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
      * split; [exact Po|]. split; [rewrite Eg; exact Ob|]. intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs ++ pre_text (vopen s)). cbn [c_all c_in].
        split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
        right. rewrite Eg. split; [exact Lo|]. exists q, ws, t, w', dd, kk, gs. split; [exact Nq|]. split; [exact W|].
        split; [|split; [exact Nt|split; [exact Wr|split; [exact D|split; [exact L|reflexivity]]]]].
        cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (ahead_le _ _ _ A); lia).
    destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    split; [exact Po|]. split; [rewrite Eo'; lia|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1]; subst.
    + exists (cons ++ u), (pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite app_assoc; reflexivity|].
      left. rewrite Eo'. cbn [c_got]. rewrite Z. cbn. split; [exact Ei|]. split; [lia|reflexivity].
    + exists (cons ++ u), (w1 ++ concat gs1 ++ pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_assoc; reflexivity|].
      pose proof (later_len _ _ _ _ _ _ L1) as Ln. right. rewrite Eo'. split; [lia|].
      exists q1, ws1, ws1, w1, dd1, kk1, gs1. cbn [c_got]. rewrite Z. cbn [length firstn app]. split; [exact Q1|]. split; [exact W1|]. split; [reflexivity|].
      split; [exact (wrote_some _ _ _ _ _ _ Wr1)|]. split; [exact Wr1|]. split; [exact D1|]. split; [exact L1|reflexivity].
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [exact Po|]. split; [rewrite Eo'; exact Ob|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    assert (Vb : vdone s <= length (c_sent k)).
    { unfold vdone. destruct (pre_final (s_pre s)) eqn:Pr; [|lia]. assert (Np : s_pre s <> []) by (intros X; rewrite X in Pr; discriminate Pr).
      destruct (Po Np) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X. lia. }
    destruct A as [(J & Lg & ET0)|(J & _)]; [|exfalso; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. rewrite Eo'. split; [exact J|]. split; [exact Lg|]. rewrite Eo0, skipn_nil. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros [X|X]; discriminate X.
Qed.

(** ** Every run *)
Lemma steady_minv c d b : Steady c d b -> Framings (fst b) (snd b) -> MInv (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros F; [exact minv_fresh|].
  pose proof (IH (framings_back _ _ _ _ H F)) as M. pose proof (steady_run _ _ _ Sy) as R. pose proof Sy as Sy'.
  destruct b as [k s]. apply steady_done in Sy'. inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [fst snd] in *.
  - exact (client_step _ _ _ _ _ R S1 Sy' M).
  - exact (server_step _ _ _ _ _ R S1 B Fs Dn F M).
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
  (forall i r', In (i, r') (c_got k) -> exists ws r, nth_error (vgroups s) i = Some ws /\ In r ws /\ SentAs r r') /\
  (forall i, i < c_owner k -> exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k))).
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
Lemma said_done c s : SRun c sfresh s -> length (s_said s) = s_done s.
Proof.
  intros R. pose proof (run_inv _ _ _ (fresh_inv c) R) as I. destruct (si_said _ _ I) as (k & u & U & P & _).
  rewrite (replies_length _ _ _ _ P), length_firstn. pose proof (si_done _ _ I). lia.
Qed.

Theorem conn_exchange c d k s i : Steady c d (k, s) -> Framings k s -> i < c_owner k -> i < s_done s ->
  exists q a ws w h u y, nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\
    s_all s = u ++ y /\ Texts (firstn i (c_sent k)) u /\ Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (firstn i (s_log s)) Reading y /\
    ReadAt (k_lim d) (k_lv d) y a /\ (forall q', a = Took q' -> req_sim q q') /\
    Replied a ws w h /\ Forall2 SentAs ws (got_of i (c_got k)).
Proof.
  intros Sy F L Ld. pose proof (steady_run _ _ _ Sy) as R. destruct (proj2 (conn_responses _ _ _ _ Sy F) i L) as (ws & W & F2).
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). rewrite vgroups_below in W; [|exact (said_done _ _ R2)|exact Ld].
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
Definition Decided (s : sconn) (i : nat) : Prop := i < vdone s.
Definition Written (s : sconn) (i : nat) : Prop := S i < vdone s \/ (S i = vdone s /\ (s_left s = [] \/ vopen s <> [])).
Definition Begun (s : sconn) (i : nat) : Prop :=
  Written s i \/
  (S i = s_done s /\ s_pre s = [] /\ exists v0 x a ws h, s_out s = v0 ++ x /\ x <> [] /\
    Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\ nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\
    Replied a ws (x ++ s_left s) h) \/
  (i = s_done s /\ pre_final (s_pre s) = true /\ exists v0 x, s_out s = v0 ++ x /\ x <> [] /\
    Replies (firstn i (s_log s)) (s_said s) v0 CKeep /\ x ++ s_left s = pre_text (s_pre s)).
Lemma written_begun s i : Written s i -> Begun s i.
Proof. left. assumption. Qed.
Lemma begun_decided s i : Begun s i -> Decided s i.
Proof. unfold Begun, Written, Decided, vdone. intros [[L|[L _]]|[[L _]|(L & P & _)]]; [lia|lia|destruct (pre_final (s_pre s)); lia|rewrite P; lia]. Qed.
Theorem received_decided c d k s i : Steady c d (k, s) -> Framings k s -> i < c_owner k -> Decided s i.
Proof.
  intros Sy F L. destruct (proj2 (conn_responses _ _ _ _ Sy F) i L) as (ws & W & _). unfold Decided.
  assert (X : i < length (vgroups s)) by (apply nth_error_Some; congruence). unfold vgroups in X. rewrite length_app in X.
  rewrite (said_done _ _ (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy))))) in X.
  destruct (steady_minv _ _ _ Sy F) as (_ & _ & Ob & _). cbn [fst snd] in Ob. lia.
Qed.
(** What the client has received the server has written, while the client
    still reads: the client reads only octets that are out. *)
Theorem received_written c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> Written s i.
Proof.
  intros Sy F Rk L. pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _ & (b & B)).
  destruct (steady_minv _ _ _ Sy F) as (_ & _ & _ & M). destruct (M Rk) as (consumed & T & Ca & O & A). cbn [fst snd] in Ca, O, A. unfold Ahead in A.
  pose proof (received_decided _ _ _ _ _ Sy F L) as Dc. unfold Decided in Dc. unfold Written.
  destruct (Nat.lt_ge_cases (S i) (vdone s)) as [Lt|Ge]; [left; exact Lt|right]. split; [lia|].
  destruct A as [(E & _ & ET)|(Lt & _)]; [|lia]. destruct (vopen s) as [|e es] eqn:Ev; [left|right; discriminate].
  rewrite skipn_nil in ET. cbn in ET. subst T.
  rewrite app_nil_r in O. rewrite B, Ca, <- !app_assoc in O. apply (f_equal (@length byte)) in O. rewrite !length_app in O.
  destruct (s_left s); [reflexivity|cbn in O; lia].
Qed.
(** Decided is not written: just after [W_answer] the whole text of the
    group is still in [s_left]. *)
Lemma decided_unwritten s i : S i = vdone s -> s_left s <> [] -> vopen s = [] -> Decided s i /\ ~ Written s i.
Proof. unfold Decided, Written. intros E N V. split; [lia|]. intros [L|[_ [L|L]]]; [lia|exact (N L)|exact (L V)]. Qed.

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
  s_left s = [] \/ (s_pre s <> [] /\ exists x, pre_text (s_pre s) = x ++ s_left s) \/ exists n sd v x a ws h, s_pre s = [] /\ s_done s = S n /\ s_said s = sd ++ [ws] /\ Replies (firstn n (s_log s)) sd v CKeep /\
    nth_error (s_log s) n = Some a /\ Replied a ws (x ++ s_left s) h /\ s_out s = v ++ x.
Lemma firstn_snoc_le {A : Type} n (l : list A) a : n <= length l -> firstn n (l ++ [a]) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite app_nil_r. reflexivity. Qed.
Lemma out_step c s s' : SInv c s -> Out s -> SStep c s s' -> Out s'.
Proof.
  intros I O H. pose proof (si_done _ _ I) as D. destruct (si_said _ _ I) as (k & u & U & P & K).
  destruct H as [y E G|e E Ne|a m z b Ow R En|m z Ow R|a ws w k0 cl Ow L N Rp T Cc Cd To Sa Pf|a ws w Ow L N Ls Rp Sa Sw Pf|q r t k0 cl Ow L Mq Dn Pf Ro T Ir Cc Cl|v u0 L Ow|G|G];
    unfold Out in *; cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]; try exact O.
  - destruct O as [O|[O|(n & sd & v & x & a0 & ws & h & Pn & Dn & Sd & Rr & Na & Ra & So)]]; [left; exact O|right; left; exact O|right; right].
    exists n, sd, v, x, a0, ws, h. split; [exact Pn|]. split; [exact Dn|]. split; [exact Sd|]. rewrite firstn_snoc_le by lia. split; [exact Rr|].
    split; [rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact Na|]. split; [exact Ra|exact So].
  - right; right. rewrite L, app_nil_r in U. rewrite (K (or_introl Ow)) in P. exists (s_done s), (s_said s), u, (pre_text (s_pre s)), a, (map fst (s_pre s) ++ ws), k0.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact P|split; [exact N|split; [exact Rp|exact U]]]]]].
  - right; right. rewrite L, app_nil_r in U. rewrite (K (or_introl Ow)) in P. exists (s_done s), (s_said s), u, (pre_text (s_pre s)), a, (map fst (s_pre s) ++ ws), CTunnel.
    split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [exact P|split; [exact N|split; [exact Rp|exact U]]]]]].
  - right; left. split; [intros X; apply app_eq_nil in X as [_ X]; discriminate X|]. exists (pre_text (s_pre s)). apply pre_text_snoc.
  - destruct O as [O|[(Np & x & Ex)|(n & sd & v0 & x & a0 & ws & h & Pn & Dn & Sd & Rr & Na & Ra & So)]].
    + rewrite O in L. symmetry in L. apply app_eq_nil in L as [-> ->]. left. reflexivity.
    + right; left. split; [exact Np|]. exists (x ++ v). rewrite Ex, L, app_assoc. reflexivity.
    + right; right. exists n, sd, v0, (x ++ v), a0, ws, h. split; [exact Pn|]. split; [exact Dn|]. split; [exact Sd|]. split; [exact Rr|]. split; [exact Na|].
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
Theorem written_out c s i : SRun c sfresh s -> Written s i -> i < s_done s ->
  exists v0 w t a ws h, s_out s = v0 ++ w ++ t /\ Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\
    nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\ Replied a ws w h.
Proof.
  intros R W Li. destruct (run_out _ _ R) as [I O]. pose proof (said_done _ _ R) as Ls. destruct (si_said _ _ I) as (k & u & U & P & _).
  pose proof (si_done _ _ I) as D.
  assert (Wd : S i < s_done s \/ (S i = s_done s /\ s_left s = [] /\ s_pre s = []) \/ (s_left s = [] \/ s_pre s <> [])).
  { unfold Written, vdone, vopen in W. destruct (pre_final (s_pre s)) eqn:Pf.
    - right; right. right. intros X. rewrite X in Pf. discriminate Pf.
    - destruct W as [W|[W [W'|W']]]; [left; lia|right; right; left; exact W'|right; right; right; exact W']. }
  destruct O as [O|[(Np & x & Ex)|(n & sd & v & x & a & ws & h & Pn & Dn & Sd & Rr & Na & Ra & So)]].
  1,2: assert (Ey : exists y, s_out s = u ++ y) by
    (first [rewrite O, app_nil_r in U; exists (pre_text (s_pre s)); exact U
           |rewrite Ex, app_assoc in U; apply app_inv_tail in U; exists x; exact U]);
    destruct Ey as (y & Ey);
    assert (L : i < length (s_said s)) by lia;
    destruct (replies_split _ _ _ _ _ P L) as (v0 & w & v1 & a & ws & h & E & R0 & Na & Nw & Rp);
    rewrite firstn_firstn, Nat.min_l in R0 by lia; rewrite nth_error_firstn in Na; destruct (Nat.ltb_spec i (s_done s)); [|lia];
    exists v0, w, (v1 ++ y), a, ws, h; (split; [rewrite Ey, E, <- !app_assoc; reflexivity|auto]).
  - assert (Lsd : length sd = n) by (rewrite Sd, length_app in Ls; cbn in Ls; lia).
    destruct (Nat.lt_ge_cases i n) as [Lin|Gin].
    + assert (Li' : i < length sd) by lia. destruct (replies_split _ _ _ _ _ Rr Li') as (v0 & w & v1 & a0 & ws0 & h0 & E & R0 & Na0 & Nw & Rp).
      rewrite firstn_firstn, Nat.min_l in R0 by lia. rewrite nth_error_firstn in Na0. destruct (Nat.ltb_spec i n); [|discriminate Na0].
      exists v0, w, (v1 ++ x), a0, ws0, h0. split; [rewrite So, E, <- !app_assoc; reflexivity|]. rewrite Sd, firstn_snoc_le by lia.
      split; [exact R0|]. split; [exact Na0|]. split; [rewrite nth_error_app1 by lia; exact Nw|exact Rp].
    + assert (Ei : i = n) by lia. subst i. assert (L : s_left s = []).
      { destruct Wd as [Wd|[(_ & Wd & _)|[Wd|Wd]]]; [lia|exact Wd|exact Wd|contradiction]. }
      rewrite L, app_nil_r in Ra. exists v, x, [], a, ws, h. split; [rewrite So, app_nil_r; reflexivity|].
      rewrite Sd, firstn_snoc_le by lia. rewrite <- Lsd at 2. rewrite firstn_all. split; [exact Rr|]. split; [exact Na|].
      split; [rewrite nth_error_app2, Lsd, Nat.sub_diag by lia; reflexivity|exact Ra].
Qed.
(** The last group decided on, while some of it is still to write: what
    is out of it is a beginning of its text, right after the groups before
    it, and the rest is [s_left].  So [Begun] is about the octets out. *)
Theorem last_out c s n : SRun c sfresh s -> s_done s = S n -> s_left s <> [] -> s_pre s = [] ->
  exists v0 x a ws h, s_out s = v0 ++ x /\ Replies (firstn n (s_log s)) (firstn n (s_said s)) v0 CKeep /\
    nth_error (s_log s) n = Some a /\ nth_error (s_said s) n = Some ws /\ Replied a ws (x ++ s_left s) h.
Proof.
  intros R Dn Nl Pn. destruct (run_out _ _ R) as [I O]. pose proof (said_done _ _ R) as Ls.
  destruct O as [O|[(Np & _)|(n' & sd & v & x & a & ws & h & _ & Dn' & Sd & Rr & Na & Ra & So)]]; [contradiction|contradiction|].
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
Proof. destruct a as [q|st m|m]; [intros (d & W); exact (wrote_nonempty _ _ _ _ _ _ W)|intros (r & d & -> & _); discriminate|intros (r & d & -> & _); discriminate]. Qed.
Lemma vgroups_nonempty c s i ws : SRun c sfresh s -> nth_error (vgroups s) i = Some ws -> ws <> [].
Proof.
  intros R W. unfold vgroups in W. destruct (Nat.lt_ge_cases i (length (s_said s))) as [Li|Gi].
  - rewrite nth_error_app1 in W by exact Li. destruct (server_reply _ _ _ _ R W) as (a & w & h & _ & Rp & _). exact (replied_nonempty _ _ _ _ Rp).
  - rewrite nth_error_app2 in W by exact Gi. destruct (s_pre s) as [|e es]; [destruct (i - length (s_said s)); discriminate W|].
    destruct (i - length (s_said s)) as [|j]; [injection W as <-; discriminate|destruct j; discriminate W].
Qed.
Theorem received_recorded c d k s i : Steady c d (k, s) -> Framings k s -> i < c_owner k -> exists r, In (i, r) (c_got k).
Proof.
  intros Sy F L. destruct (proj2 (conn_responses _ _ _ _ Sy F) i L) as (ws & W & F2).
  pose proof (vgroups_nonempty _ _ _ _ (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy)))) W) as Ne.
  destruct (got_of i (c_got k)) as [|r rs] eqn:G; [inversion F2; subst; destruct (Ne eq_refl)|].
  exists r. apply in_got_of. rewrite G. left. reflexivity.
Qed.

(** ** The client's octets for each completed group (HF-F71-R1)

    [IText m l p]: [p] is a text of the interim responses [l], one after
    the other.  [GTexts qs rs v]: [v] is a text of the groups [rs], each a
    group for the request in the same place of [qs] and each ending by
    itself (not by the close of the connection). *)

Inductive GTexts : list request -> list (list response) -> bytes -> Prop :=
| GT_nil : GTexts [] [] []
| GT_snoc qs rs v q ws w h : GTexts qs rs v -> Wrote (req_method q) (offers_upgrade q) ws w false h -> GTexts (qs ++ [q]) (rs ++ [ws]) (v ++ w).
Lemma gtexts_length qs rs v : GTexts qs rs v -> length qs = length rs.
Proof. induction 1; [reflexivity|rewrite !length_app; cbn; lia]. Qed.
Lemma gtexts_split qs rs v i : GTexts qs rs v -> i < length qs ->
  exists v0 w v1 q ws h, v = v0 ++ w ++ v1 /\ GTexts (firstn i qs) (firstn i rs) v0 /\ nth_error qs i = Some q /\ nth_error rs i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h.
Proof.
  induction 1 as [|qs rs v q ws w h G IH W]; intros L; [cbn in L; lia|]. pose proof (gtexts_length _ _ _ G) as Lg. rewrite length_app in L. cbn in L.
  destruct (Nat.lt_ge_cases i (length qs)) as [Li|Li].
  - destruct (IH Li) as (v0 & w0 & v1 & q0 & ws0 & h0 & E & G0 & Nq & Nw & W0). exists v0, w0, (v1 ++ w), q0, ws0, h0.
    split; [rewrite E, !app_assoc; reflexivity|]. rewrite !firstn_snoc_le by lia. split; [exact G0|].
    split; [rewrite nth_error_app1 by lia; exact Nq|]. split; [rewrite nth_error_app1 by lia; exact Nw|exact W0].
  - assert (Ei : i = length qs) by lia. subst i. exists v, w, [], q, ws, h. split; [rewrite app_nil_r; reflexivity|].
    rewrite !firstn_snoc_le by lia. rewrite Lg at 2. rewrite !firstn_all. split; [exact G|].
    split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [rewrite nth_error_app2, Lg, Nat.sub_diag by lia; reflexivity|exact W].
Qed.
Lemma firstn_S_nth {A : Type} (l : list A) j x : nth_error l j = Some x -> firstn (S j) l = firstn j l ++ [x].
Proof. revert l. induction j as [|j IH]; intros [|y l] N; try discriminate N; cbn in N |- *; [injection N as ->; reflexivity|]. f_equal. exact (IH l N). Qed.

Definition XInv (k : cconn) (s : sconn) : Prop :=
  reads k -> exists V0 pre, c_all k = V0 ++ pre ++ c_in k /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    (nth_error (vgroups s) (c_owner k) = None -> pre = []) /\
    (forall ws q, nth_error (vgroups s) (c_owner k) = Some ws -> nth_error (c_sent k) (c_owner k) = Some q ->
       IText (req_method q) (firstn (length (got_of (c_owner k) (c_got k))) ws) pre).
Lemma xinv_fresh : XInv cfresh sfresh.
Proof. intros _. exists [], []. split; [reflexivity|]. split; [constructor|]. split; [auto|]. intros ws q W. discriminate W. Qed.
Lemma firstn_app_le {A : Type} n (l t : list A) : n <= length l -> firstn n (l ++ t) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite app_nil_r. reflexivity. Qed.

(** How a server step changes the groups: none, one more, or more of the last. *)
Definition VExt (s s' : sconn) (o : nat) : Prop :=
  vgroups s' = vgroups s \/ (exists ws, vgroups s' = vgroups s ++ [ws] /\ o <= length (vgroups s)) \/
  (exists l ws ws', vgroups s = l ++ [ws] /\ vgroups s' = l ++ [ws ++ ws'] /\ o <= length l).
Lemma sstep_vext c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> MInv k s -> VExt s s' (c_owner k).
Proof.
  intros R H (_ & _ & Ob & _). destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (said_done _ _ R2) as Ls.
  destruct H as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls' Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G0|G0];
    try (left; reflexivity).
  - destruct (pre_final (s_pre s)) eqn:Pr.
    + left. destruct (Pf eq_refl) as [-> _]. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l]; [discriminate Pr|]. rewrite !app_nil_r. reflexivity.
    + rewrite (vdone_open _ Pr) in Ob. right. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l].
      * left. exists ws. rewrite !app_nil_r. split; [reflexivity|lia].
      * right. exists (s_said s), (map fst (e :: l)), ws. rewrite app_nil_r. split; [reflexivity|split; [reflexivity|lia]].
  - rewrite (vdone_open _ Pf) in Ob. right. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l].
    + left. exists ws. rewrite !app_nil_r. split; [reflexivity|lia].
    + right. exists (s_said s), (map fst (e :: l)), ws. rewrite app_nil_r. split; [reflexivity|split; [reflexivity|lia]].
  - rewrite (vdone_open _ Pf) in Ob. right. unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l].
    + left. exists [r]. rewrite !app_nil_r. split; [reflexivity|lia].
    + right. exists (s_said s), (map fst (e :: l)), [r]. cbn [app map]. rewrite map_app. split; [reflexivity|split; [reflexivity|lia]].
Qed.
(** A group the server has decided on stays as it is, and so does the count. *)
Lemma sstep_vstable c d s s' : SRun c sfresh s -> SStep d s s' -> vdone s <= vdone s' /\ forall i, i < vdone s -> nth_error (vgroups s') i = nth_error (vgroups s) i.
Proof.
  intros R H. pose proof (said_done _ _ R) as Ls.
  destruct H as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls' Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G0|G0];
    try (split; [unfold vdone; cbn [s_done s_pre]; lia|intros i _; reflexivity]).
  - destruct (pre_final (s_pre s)) eqn:Pr.
    + destruct (Pf eq_refl) as [-> _]. assert (Eg : vgroups (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ []]) (s_out s) w (if cl then WLast else WOpen) []) = vgroups s).
      { unfold vgroups. cbn [s_said s_pre]. destruct (s_pre s) as [|e l]; [discriminate Pr|]. rewrite !app_nil_r. reflexivity. }
      rewrite Eg. split; [unfold vdone; cbn [s_done s_pre]; rewrite Pr; cbn; lia|auto].
    + split; [unfold vdone; cbn [s_done s_pre]; rewrite Pr; cbn; lia|]. intros i Li. rewrite (vdone_open _ Pr) in Li. unfold vgroups. cbn [s_said s_pre].
      rewrite app_nil_r, !nth_error_app1 by lia. reflexivity.
  - split; [unfold vdone; cbn [s_done s_pre]; rewrite Pf; cbn; lia|]. intros i Li. rewrite (vdone_open _ Pf) in Li. unfold vgroups. cbn [s_said s_pre].
    rewrite app_nil_r, !nth_error_app1 by lia. reflexivity.
  - split; [unfold vdone; cbn [s_done s_pre]; rewrite Pf; destruct (pre_final _); lia|]. intros i Li. rewrite (vdone_open _ Pf) in Li. unfold vgroups. cbn [s_said s_pre].
    destruct (s_pre s ++ [(r, t)]) as [|e l]; [|rewrite nth_error_app1 by lia]; destruct (s_pre s); rewrite ?app_nil_r, ?nth_error_app1 by lia; reflexivity.
Qed.
Lemma jrun_vstable c d k s b : JRun c d jfresh (k, s) -> JRun c d (k, s) b ->
  vdone s <= vdone (snd b) /\ forall i, i < vdone s -> nth_error (vgroups (snd b)) i = nth_error (vgroups s) i.
Proof.
  intros R0. induction 1 as [|b1 b2 R1 IH H]; [split; auto|]. destruct IH as [L E].
  inversion H as [k1 k1' s1 _ _ _|k1 s1 s1' S1 _ _]; subst; cbn [snd] in *; [split; auto|].
  pose proof (jrun_trans _ _ _ _ _ R0 R1) as R2. destruct (conn_ends _ _ _ _ R2) as (_ & Rs & _). destruct (sstep_vstable _ _ _ _ Rs S1) as [L' E'].
  split; [lia|]. intros i Li. rewrite E' by lia. exact (E i Li).
Qed.
Lemma vgroups_len c k s : SRun c sfresh s -> s_done s <= length (c_sent k) -> PreOk k s -> length (vgroups s) <= length (c_sent k).
Proof.
  intros R Dn Po. pose proof (said_done _ _ R) as Ls. unfold vgroups. rewrite length_app, Ls. destruct (s_pre s) as [|e l] eqn:Ep; [cbn; lia|].
  destruct (Po ltac:(rewrite Ep; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X. cbn. lia.
Qed.

Lemma server_xstep c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> MInv k s -> XInv k s -> XInv k s'.
Proof.
  intros R H M X Rd. pose proof (sstep_vext _ _ _ _ _ R H M) as Vx. destruct M as (G & _). unfold GotInv in G. destruct (X Rd) as (V0 & pre & E & Gt & Z & I).
  exists V0, pre. split; [exact E|].
  destruct Vx as [Eg|[(ws & Eg & Lo)|(l & ws & ws' & Eg1 & Eg2 & Lo)]].
  - rewrite Eg. auto.
  - rewrite Eg. split; [rewrite firstn_app_le by exact Lo; exact Gt|]. split.
    + intros N. apply Z. apply nth_error_None. apply nth_error_None in N. rewrite length_app in N. lia.
    + intros ws0 q W Q. destruct (Nat.lt_ge_cases (c_owner k) (length (vgroups s))) as [Lt|Ge].
      * rewrite nth_error_app1 in W by exact Lt. exact (I _ _ W Q).
      * assert (N0 : nth_error (vgroups s) (c_owner k) = None) by (apply nth_error_None; exact Ge). rewrite (Z N0).
        destruct (got_of (c_owner k) (c_got k)) as [|g gl] eqn:Gg; [constructor|exfalso].
        assert (Ng : got_of (c_owner k) (c_got k) <> []) by (rewrite Gg; discriminate). destruct (G _ (or_introl Ng)) as (v & Nv & _). congruence.
  - rewrite Eg2. rewrite Eg1 in Gt, Z, I, G. rewrite firstn_app_le in Gt |- * by exact Lo. split; [exact Gt|]. split.
    + intros N. apply Z. apply nth_error_None. apply nth_error_None in N. rewrite length_app in N |- *. cbn in N |- *. lia.
    + intros ws0 q W Q. destruct (Nat.lt_ge_cases (c_owner k) (length l)) as [Lt|Ge].
      * rewrite nth_error_app1 in W by exact Lt. apply (I ws0 q); [rewrite nth_error_app1 by exact Lt; exact W|exact Q].
      * assert (Eo : c_owner k = length l) by lia. assert (Nw : nth_error (l ++ [ws]) (c_owner k) = Some ws) by (rewrite nth_error_app2, Eo, Nat.sub_diag by lia; reflexivity).
        rewrite nth_error_app2, Eo, Nat.sub_diag in W by lia. cbn in W. injection W as <-.
        pose proof (Forall2_length (gi_prefix _ _ _ _ G Nw)) as L0. rewrite length_firstn in L0.
        rewrite firstn_app_le by lia. exact (I ws q Nw Q).
Qed.

Lemma client_xstep c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> s_done s <= length (c_sent k) -> MInv k s -> XInv k s -> XInv k' s.
Proof.
  intros R H Dn [G [Po [Ob P]]] X. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (said_done _ _ R2) as Ls.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ Ahead k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  pose proof (vgroups_len _ _ _ R2 Dn Po) as Lv.
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - intros Rd. destruct (X Rd) as (V0 & pre & E & Gt & Z & I). exists V0, pre. cbn [c_all c_in]. rewrite E, !app_assoc. split; [reflexivity|]. auto.
  - exact X.
  - intros _. destruct (X (or_introl M0)) as (V0 & pre & E & Gt & Z & I).
    assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    assert (Lo : c_owner k <= length (c_sent k)) by (unfold c_owner; lia).
    rewrite Eo'. exists V0, pre. cbn [c_all c_in c_sent c_got]. split; [exact E|]. rewrite firstn_app_le by exact Lo. split; [exact Gt|]. split; [exact Z|].
    intros ws q' W Q. apply (I ws q' W). assert (Lw : c_owner k < length (vgroups s)) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1 in Q; [exact Q|]. lia.
  - intros _. exact (X Rd).
  - (* a 1xx *)
    intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. destruct (X Rd) as (V0 & pre & E & Gt & Z & I).
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    rewrite Eg. cbn [c_all c_in c_sent c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
    replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Np : s_pre s <> []) by (intros Y; rewrite Eop, Y, skipn_nil in Sk; discriminate Sk).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [contradiction|]. rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      destruct (Po Np) as (q0 & Q0 & W0). rewrite J, Ed, Q0 in Nq. injection Nq as <-. rewrite <- Ed, <- J in Q0.
      assert (Pf : pre_final (s_pre s) = false) by (unfold vopen in Eop; destruct (pre_final (s_pre s)); [symmetry in Eop; contradiction|reflexivity]).
      pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pf)) as Fo. rewrite <- Eop, Sk in Fo.
      apply Forall_cons_iff in Fo as [((k0 & U) & I0 & N0) _]. cbn [fst snd] in U, I0, N0.
      exists V0, (pre ++ t). split; [rewrite E, Ec, !app_assoc; reflexivity|]. split; [exact Gt|]. split; [intros Y; congruence|].
      intros ws' q' W' Q'. rewrite Nv in W'. injection W' as <-. rewrite Q0 in Q'. injection Q' as <-.
      assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s))) = length (got_of (c_owner k) (c_got k)))
        by (rewrite length_firstn, length_map; lia).
      rewrite (firstn_next _ _ _ _ L1 Ew). exact (IT_snoc _ _ _ r0 t k0 (I _ _ Nv Q0) U I0 N0).
    + assert (Lo : c_owner k < vdone s) by (pose proof (ahead_le _ _ _ A); lia).
      destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & k0 & U & I0 & N0).
      exists V0, (pre ++ u). split; [rewrite E, Ec, !app_assoc; reflexivity|]. split; [exact Gt|]. split; [intros Y; congruence|].
      intros ws' q' W' Q'. rewrite W in W'. injection W' as <-. rewrite Nq in Q'. injection Q' as <-.
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L1. rewrite (firstn_next _ _ _ _ L1 Eq). exact (IT_snoc _ _ _ r0 u k0 (I ws q W Nq) U I0 N0).
  - (* the final response *)
    intros Rd'. destruct ck; [|destruct Rd' as [Y|Y]; discriminate Y|destruct Rd' as [Y|Y]; discriminate Y].
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. destruct (X Rd) as (V0 & pre & E & Gt & Z & I).
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & Y & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (ahead_le _ _ _ A); lia).
    destruct (read_case c k s T _ q r x' CKeep Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & k0 & U & I0 & Up).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (after_final q (c_mode k))) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    rewrite Eo'. cbn [c_all c_in c_sent c_got].
    assert (Zg : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I1. pose proof (ki_owns _ _ KI) as Ow. apply in_app_or in I1 as [I1|[I1|[]]]; [pose proof (proj2 (Ow _ _ I1)); lia|injection I1 as <- _; lia]. }
    exists (V0 ++ pre ++ u), []. split; [rewrite E, Ec, !app_assoc, app_nil_r; reflexivity|].
    split.
    + rewrite (firstn_S_nth _ _ _ Nq), (firstn_S_nth _ _ _ W). refine (GT_snoc _ _ _ _ _ _ k0 Gt _). rewrite (Tf Fi) in Eq. rewrite Eq at 1.
      exact (itext_wrote _ _ _ _ _ _ _ _ (I ws q W Nq) (W_final _ _ r0 u k0 U I0 Up)).
    + split; [reflexivity|]. intros ws' q' _ _. rewrite Zg. constructor.
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros Y; rewrite Y, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). destruct (X Rd) as (V0 & pre & E & Gt & Z & I).
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    assert (Vb : vdone s <= length (c_sent k)).
    { unfold vdone. destruct (pre_final (s_pre s)) eqn:Pr; [|lia]. assert (Np : s_pre s <> []) by (intros Y; rewrite Y in Pr; discriminate Pr).
      destruct (Po Np) as (q0 & Q0 & _). assert (Y : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in Y. lia. }
    destruct A as [(J & Lg & ET0)|(J & _)]; [|exfalso; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (Y : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in Y.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _].
    rewrite Eo'. exists V0, pre. cbn [c_all c_in c_sent c_got]. rewrite E, Ec, app_nil_r. split; [reflexivity|]. auto.
  - intros _. exact (X (or_introl M0)).
  - intros [Y|Y]; discriminate Y.
Qed.

Lemma steady_xinv c d b : Steady c d b -> Framings (fst b) (snd b) -> XInv (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros F; [exact xinv_fresh|].
  pose proof (framings_back _ _ _ _ H F) as F0. pose proof (IH F0) as X. pose proof (steady_minv _ _ _ Sy F0) as M. pose proof (steady_run _ _ _ Sy) as R. pose proof Sy as Sy'.
  destruct b as [k s]. apply steady_done in Sy'. inversion H as [k0 k' s0 S1 B|k0 s0 s' S1 B]; subst; cbn [fst snd] in *.
  - exact (client_xstep _ _ _ _ _ R S1 Sy' M X).
  - exact (server_xstep _ _ _ _ _ R S1 M X).
Qed.

(** A group that ends by itself has one text in a stream: two texts of it
    that both begin where the stream begins are the same octets, and no
    text of it ends with the connection. *)

Lemma octets_not_close m u r k u' r' b1 b2 : RspOctets rstrict m u r k -> ByClose rstrict m u' r' -> u ++ b1 = u' ++ b2 -> False.
Proof.
  intros U C E. apply app_eq_app in E as (z & [[E _]|[E _]]); [|].
  2: { subst u'. pose proof (proj2 (U false) z) as R1. cbv beta in R1.
    exact (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ C) (Resp_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ R1)). }
  - subst u. destruct (byclose_more _ _ _ _ z C) as (r2 & C2). pose proof (proj2 (U false) []) as R1. cbv beta in R1. rewrite app_nil_r in R1.
    exact (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ C2) (Resp_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ R1)).
Qed.
Lemma wrote_unique m up ws w1 w2 d2 k1 k2 b1 b2 : Wrote m up ws w1 false k1 -> Wrote m up ws w2 d2 k2 -> w1 ++ b1 = w2 ++ b2 -> w1 = w2.
Proof.
  intros W1. remember false as d eqn:Ed. revert w2 d2 k2 b1 b2. induction W1 as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W IH]; intros w2 d2 k2 b1 b2 W2 E; [|discriminate Ed|].
  - inversion W2 as [r' u' c' U' I1 J1|r' u' C'|r' u' k0' ws' w' d' c' U' I1 NC' W']; subst.
    + exact (proj1 (rsp_text_unique _ _ _ _ _ _ _ _ _ U U' E)).
    + destruct (octets_not_close _ _ _ _ _ _ _ _ U C' E).
    + destruct (wrote_some _ _ _ _ _ _ W' eq_refl).
  - inversion W2 as [r' u' c' U' I1 J1|r' u' C'|r' u' k0' ws' w' d' c' U' I1 NC' W']; subst.
    + destruct (wrote_some _ _ _ _ _ _ W eq_refl).
    + destruct (wrote_some _ _ _ _ _ _ W eq_refl).
    + rewrite <- !app_assoc in E. destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U U' E) as [-> E2].
      rewrite (IH eq_refl _ _ _ _ _ W' E2). reflexivity.
Qed.

Lemma replies_snoc_inv l a rs ws v k : Replies (l ++ [a]) (rs ++ [ws]) v k -> exists v' w, v = v' ++ w /\ Replies l rs v' CKeep /\ Replied a ws w k.
Proof.
  intros R. remember (l ++ [a]) as L eqn:EL. remember (rs ++ [ws]) as Rs eqn:ER. destruct R as [|l' rs' v' a' ws' w k' R' Rp].
  - destruct l; discriminate EL.
  - apply app_inj_tail in EL as [-> ->]. apply app_inj_tail in ER as [-> ->]. exists v', w. auto.
Qed.
Lemma nth_firstn {A : Type} n (l : list A) i x : nth_error (firstn n l) i = Some x -> nth_error l i = Some x.
Proof. revert l i. induction n as [|n IH]; intros [|y l] [|i] N; cbn in N |- *; try discriminate N; auto. Qed.
Lemma gtexts_unique qs rs v v' b b' : GTexts qs rs v -> GTexts qs rs v' -> v ++ b = v' ++ b' -> v = v'.
Proof.
  intros G. revert v' b b'. induction G as [|qs rs v q ws w h G IH W]; intros v' b b' G' E.
  - inversion G' as [|qs' rs' v1 q' ws' w' h' _ _ Eq]; [reflexivity|destruct qs'; discriminate Eq].
  - inversion G' as [Eq|qs' rs' v1 q' ws' w' h' G1 W1 Eq Er Ev]; [destruct qs; discriminate Eq|].
    apply app_inj_tail in Eq as [<- <-]. apply app_inj_tail in Er as [<- <-]. subst v'. rewrite <- !app_assoc in E.
    rewrite <- (IH _ _ _ G1 E) in E |- *. apply app_inv_head in E. rewrite (wrote_unique _ _ _ _ _ _ _ _ _ _ W W1 E). reflexivity.
Qed.

(** What the server has replied to the requests before [n] on a
    connection kept open: a text of their groups, each ending by itself. *)
Lemma replies_gtexts c d k s n v : JRun c d jfresh (k, s) -> Framings k s -> n <= s_done s -> s_done s <= length (c_sent k) ->
  Replies (firstn n (s_log s)) (firstn n (s_said s)) v CKeep -> GTexts (firstn n (c_sent k)) (firstn n (s_said s)) v.
Proof.
  intros R F. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl _ _ _]. pose proof (said_done _ _ R2) as Ls.
  revert v. induction n as [|n IH]; intros v Ln Dn P.
  - cbn in P |- *. inversion P as [|l rs v' a ws w kk _ _ El]; [constructor|destruct l; discriminate El].
  - destruct (nth_error (s_log s) n) as [a|] eqn:Na; [|apply nth_error_None in Na; lia].
    destruct (nth_error (s_said s) n) as [ws|] eqn:Nw; [|apply nth_error_None in Nw; lia].
    destruct (nth_error (c_sent k) n) as [q|] eqn:Nq; [|apply nth_error_None in Nq; lia].
    rewrite (firstn_S_nth _ _ _ Na), (firstn_S_nth _ _ _ Nw) in P. rewrite (firstn_S_nth _ _ _ Nq), (firstn_S_nth _ _ _ Nw).
    destruct (replies_snoc_inv _ _ _ _ _ _ P) as (v' & w & -> & P' & Rp). destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Nq Rp) as (dd & W).
    destruct dd; [discriminate (wrote_close _ _ _ _ _ W)|]. exact (GT_snoc _ _ _ _ _ _ _ (IH _ ltac:(lia) Dn P') W).
Qed.

(** *** HF-F71-R1: the octets the client consumed for each group

    On a run that keeps every refusal framed as the server read it, for
    each request whose final response the client has read while it still
    reads the connection, the client consumed, from the start of what it
    received, first the texts of the earlier groups and then exactly the
    text the server wrote for this group: the octets [w] that begin at
    the same place [v0] of both streams.  The group ends by itself (its
    text is a [Wrote ... false]), not with the connection.  What the
    client has not yet consumed, [c_in k], comes after. *)
Lemma firstn_vgroups s i : length (s_said s) = s_done s -> i <= s_done s -> firstn i (vgroups s) = firstn i (s_said s).
Proof. intros L I0. unfold vgroups. apply firstn_app_le. lia. Qed.
Theorem group_interval c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> i < s_done s ->
  exists v0 w t t' q a ws h h', c_all k = v0 ++ w ++ t ++ c_in k /\ s_out s = v0 ++ w ++ t' /\
    GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v0 /\ Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\
    nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Replied a ws w h'.
Proof.
  intros Sy F Rk L Ld. pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (steady_done _ _ _ _ Sy) as Dn.
  pose proof (said_done _ _ R2) as Ls.
  destruct (steady_minv _ _ _ Sy F) as (_ & _ & _ & M). destruct (M Rk) as (cons & T & Ca & O & A). cbn [fst snd] in *.
  destruct (steady_xinv _ _ _ Sy F Rk) as (V0 & pre & E & Gt & _ & _). cbn [fst snd] in *.
  rewrite Ca, app_assoc in E. apply app_inv_tail in E. subst cons.
  assert (Lo : c_owner k <= length (c_sent k)) by (unfold c_owner; lia).
  assert (Li : i < length (firstn (c_owner k) (c_sent k))) by (rewrite length_firstn; lia).
  destruct (gtexts_split _ _ _ i Gt Li) as (v0 & w & v1 & q & ws & h & E0 & G0 & Nq & Nw & W).
  rewrite !firstn_firstn, !Nat.min_l in G0 by lia. apply nth_firstn in Nq, Nw. rewrite (firstn_vgroups s i Ls ltac:(lia)) in G0. rewrite (vgroups_below _ _ Ls Ld) in Nw.
  destruct (written_out _ _ _ R2 (received_written _ _ _ _ _ Sy F Rk L) Ld) as (v0' & w' & t' & a & ws' & h' & So & P & Na & Nw' & Rp).
  rewrite Nw in Nw'. injection Nw' as <-.
  pose proof (ahead_le _ _ _ A) as Le.
  pose proof (replies_gtexts _ _ _ _ i _ R F ltac:(lia) Dn P) as G1. destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Nq Rp) as (dd & W1).
  rewrite So, E0, <- !app_assoc in O. assert (Ev : v0 = v0') by exact (gtexts_unique _ _ _ _ _ _ G0 G1 (eq_sym O)). subst v0'.
  apply app_inv_head in O. assert (Ew : w = w') by exact (wrote_unique _ _ _ _ _ _ _ _ _ _ W W1 (eq_sym O)). subst w'.
  exists v0, w, (v1 ++ pre), t', q, a, ws, h, h'. rewrite Ca, E0, <- !app_assoc. split; [reflexivity|]. split; [exact So|]. auto 8.
Qed.

(** *** The group the client is reading: unfinished, or ended

    [final_case]: the final response the client reads at the front is
    the server's, and either ends by itself ([RspOctets], the client
    keeps the rest [x']) or ends with the connection ([ByClose]: the
    client takes all it has, and what the server wrote for it may go on
    past what has arrived). *)
Lemma final_case c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q -> PreOk k s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> Ahead k s T -> is_final q r' = true ->
  c_owner k < vdone s /\ exists ws r, nth_error (vgroups s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ [r] /\ SentAs r r' /\
    ((exists u k0, c_in k = u ++ x' /\ RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = false /\ (rsp_status r = 101 -> offers_upgrade q = true)) \/
     (x' = [] /\ ck = CClose /\ ByClose rstrict (req_method q) (c_in k ++ bb) r)).
Proof.
  intros Q Po Hr ET A Fi. destruct A as [(J & _ & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
  { exfalso. destruct (read_open _ _ _ _ _ _ _ _ _ Q Po J Hr ET ET0) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
  split; [exact J|]. rewrite Q in Q1. injection Q1 as <-. rewrite ET0 in ET.
  inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
  - destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = w) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    exists ws, r. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. left. exists w, kk. auto.
  - destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. destruct (cut_read _ _ _ _ _ _ _ _ _ C Hr) as (V & -> & ->).
    exists ws, r. split; [exact W|]. split; [exact Eq|]. split; [exact V|]. right. auto.
  - exfalso. rewrite <- app_assoc in ET. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & _ & _).
    rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in Fi. discriminate Fi.
Qed.

(** The group the client is reading, before its final response: the
    client consumed the texts of the completed groups, then exactly the
    texts of the interim responses it has read of this one. *)
Theorem owner_interval c d k s ws q : Steady c d (k, s) -> Framings k s -> reads k ->
  nth_error (vgroups s) (c_owner k) = Some ws -> nth_error (c_sent k) (c_owner k) = Some q ->
  exists V0 pre, c_all k = V0 ++ pre ++ c_in k /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    IText (req_method q) (firstn (length (got_of (c_owner k) (c_got k))) ws) pre.
Proof.
  intros Sy F Rk W Q. destruct (steady_xinv _ _ _ Sy F Rk) as (V0 & pre & E & Gt & _ & I). cbn [fst snd] in *.
  exists V0, pre. split; [exact E|]. split; [exact Gt|exact (I ws q W Q)].
Qed.

(** The step that reads the final response of the group the client is
    reading.  Either the response ends by itself: the client consumed
    for the group exactly a text of it that ends by itself, [pre ++ u],
    from where the earlier groups end; or it ends with the connection:
    the client takes all it has, [c_in k], and the server's text for the
    group is that and then [bb], what is in flight or not yet written,
    ending with the connection (a [Wrote ... true CClose]). *)
Theorem final_interval c d k s q os r x' ck : Steady c d (k, s) -> Framings k s -> reads k -> c_wait k = q :: os ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r x' ck) -> is_final q r = true ->
  c_owner k < vdone s /\ exists V0 pre ws, c_all k = V0 ++ pre ++ c_in k /\ GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) V0 /\
    nth_error (vgroups s) (c_owner k) = Some ws /\ nth_error (c_sent k) (c_owner k) = Some q /\
    ((exists u h, c_in k = u ++ x' /\ Wrote (req_method q) (offers_upgrade q) ws (pre ++ u) false h) \/
     (x' = [] /\ ck = CClose /\ exists bb, s_out s ++ s_left s = V0 ++ pre ++ c_in k ++ bb /\ Wrote (req_method q) (offers_upgrade q) ws (pre ++ c_in k ++ bb) true CClose)).
Proof.
  intros Sy F Rk Wq Hr Fi. pose proof (steady_run _ _ _ Sy) as R. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)).
  pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI. destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo.
  assert (Nq : nth_error (c_sent k) (c_owner k) = Some q) by (rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (steady_minv _ _ _ Sy F) as (_ & Po & _ & M). destruct (M Rk) as (cons & T & Ca & O & A). cbn [fst snd] in *.
  assert (ET : T = c_in k ++ (b0 ++ s_left s)) by (rewrite Eb, Ca, <- !app_assoc in O; symmetry; exact (app_inv_head _ _ _ O)).
  destruct (steady_xinv _ _ _ Sy F Rk) as (V0 & pre & E & Gt & _ & I). cbn [fst snd] in *.
  rewrite Ca, app_assoc in E. apply app_inv_tail in E. subst cons.
  destruct (final_case c k s T _ q r x' ck Nq Po Hr ET A Fi) as (Lt & ws & r0 & W & Eq & _ & [(u & k0 & Ec & U & I0 & Up)|(-> & -> & C)]); split; [exact Lt| |exact Lt|].
  - exists V0, pre, ws. split; [rewrite <- app_assoc in Ca; exact Ca|]. split; [exact Gt|]. split; [exact W|]. split; [exact Nq|]. left. exists u, k0. split; [exact Ec|].
    rewrite Eq at 1. exact (itext_wrote _ _ _ _ _ _ _ _ (I ws q W Nq) (W_final _ _ r0 u k0 U I0 Up)).
  - exists V0, pre, ws. split; [rewrite <- app_assoc in Ca; exact Ca|]. split; [exact Gt|]. split; [exact W|]. split; [exact Nq|]. right. split; [reflexivity|]. split; [reflexivity|].
    exists (b0 ++ s_left s). split; [rewrite Eb, Ca, <- !app_assoc; reflexivity|].
    rewrite Eq at 1. exact (itext_wrote _ _ _ _ _ _ _ _ (I ws q W Nq) (W_close _ _ r0 _ C)).
Qed.

(** ** What stays: after the client closes or switches

    Neither side takes back octets: what the client received and what
    the server wrote only grow, and a group the server has written stays
    written. *)
Lemma written_step d s s' i : SStep d s s' -> Written s i -> Written s' i.
Proof.
  unfold Written, vdone, vopen.
  destruct 1 as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls' Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G0|G0];
    cbn [s_done s_left s_pre]; auto.
  - destruct (pre_final (s_pre s)) eqn:Pr; cbn.
    + destruct (Pf eq_refl) as [_ ->]. intros [X|[X _]]; [left; lia|right; split; [lia|left; reflexivity]].
    + intros [X|[X _]]; left; lia.
  - rewrite Pf. cbn. intros [X|[X _]]; left; lia.
  - rewrite Pf, pre_final_snoc, Pf. cbn [orb fst]. destruct (interim (rsp_status r)) eqn:I0; cbn [negb].
    + intros [X|[X _]]; [left; exact X|right; split; [exact X|right; intros Y; apply app_eq_nil in Y as [_ Y]; discriminate Y]].
    + intros [X|[X _]]; left; lia.
  - intros [X|[X [Y|Y]]]; [left; exact X| |right; split; [exact X|right; exact Y]]. rewrite L in Y. apply app_eq_nil in Y as [-> ->]. right. auto.
Qed.
Lemma jstep_streams c d b b' : JStep c d b b' -> Grows (c_all (fst b)) (c_all (fst b')) /\ Grows (s_out (snd b)) (s_out (snd b')) /\
  (forall i, Written (snd b) i -> Written (snd b') i).
Proof.
  destruct 1 as [k k' s H _ _|k s s' H _ _]; cbn [fst snd].
  - split; [|split; [apply grows_refl|auto]]. destruct H; try destruct (interim_up _ _); cbn [c_all]; first [apply grows_refl|exists y; reflexivity].
  - split; [apply grows_refl|]. split; [|intros i; exact (written_step _ _ _ i H)].
    destruct H; cbn [s_out]; first [apply grows_refl|eexists; reflexivity].
Qed.
Lemma jrun_streams c d b b' : JRun c d b b' -> Grows (c_all (fst b)) (c_all (fst b')) /\ Grows (s_out (snd b)) (s_out (snd b')) /\
  (forall i, Written (snd b) i -> Written (snd b') i).
Proof.
  induction 1 as [|b1 b2 _ IH H]; [split; [apply grows_refl|split; [apply grows_refl|auto]]|].
  destruct IH as (G1 & G2 & W1). destruct (jstep_streams _ _ _ _ H) as (H1 & H2 & W2).
  split; [exact (grows_trans _ _ _ G1 H1)|split; [exact (grows_trans _ _ _ G2 H2)|auto]].
Qed.

(** HF-F71-R1, HF-F72-R1: an interval [group_interval] gives at one
    moment is kept at every later moment of the run, whatever either side
    does next (the client closes, the connection switches, the server
    stops): the client's received octets and the server's written octets
    still begin with [v0 ++ w], the [i]-th entries are the same, and the
    group is still all written. *)
Theorem interval_kept c d k s k' s' i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> i < s_done s -> JRun c d (k, s) (k', s') ->
  exists v0 w t t' q a ws h h', c_all k' = v0 ++ w ++ t /\ s_out s' = v0 ++ w ++ t' /\
    GTexts (firstn i (c_sent k')) (firstn i (s_said s')) v0 /\ Replies (firstn i (s_log s')) (firstn i (s_said s')) v0 CKeep /\
    nth_error (c_sent k') i = Some q /\ nth_error (s_log s') i = Some a /\ nth_error (s_said s') i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Replied a ws w h' /\ Written s' i.
Proof.
  intros Sy F Rk L Ld R. destruct (group_interval _ _ _ _ _ Sy F Rk L Ld) as (v0 & w & t & t' & q & a & ws & h & h' & Ca & So & G & P & Nq & Na & Nw & W & Rp).
  destruct (jrun_streams _ _ _ _ R) as ((t1 & E1) & (t2 & E2) & Wm). destruct (completed_kept _ _ _ _ R) as ((t3 & E3) & (t4 & E4) & (t5 & E5) & _). cbn [fst snd] in *.
  assert (Li : i < length (s_said s)) by (apply nth_error_Some; congruence).
  assert (Lq : i < length (c_sent k)) by (apply nth_error_Some; congruence).
  assert (La : i < length (s_log s)) by (apply nth_error_Some; congruence).
  exists v0, w, (t ++ c_in k ++ t1), (t' ++ t2), q, a, ws, h, h'. rewrite E1, E2, E3, E4, E5, Ca, So, !firstn_app_le by lia. rewrite <- !app_assoc.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact G|]. split; [exact P|].
  rewrite !nth_error_app1 by lia. split; [exact Nq|]. split; [exact Na|]. split; [exact Nw|]. split; [exact W|]. split; [exact Rp|].
  apply Wm. exact (received_written _ _ _ _ _ Sy F Rk L).
Qed.

(** HF-F72-R1: [Begun] is about the octets themselves.  On every
    reachable state a begun group has a non-empty part of its text in
    [s_out], right after the texts of the groups before it. *)
Lemma wrote_text_nonempty m up ws w d k : Wrote m up ws w d k -> w <> [].
Proof.
  destruct 1 as [r u k U _ _|r u C|r u k0 ws w d k U _ _ _].
  - exact (proj1 (U false)).
  - destruct C as (minor & st & rs & fs & h & _ & E & N & _). rewrite E. intros X. apply app_eq_nil in X as [X _]. contradiction.
  - intros X. apply app_eq_nil in X as [X _]. exact (proj1 (U false) X).
Qed.
Lemma replied_text_nonempty a ws w h : Replied a ws w h -> w <> [].
Proof. destruct a; [intros (d & W)|intros (r & d & _ & _ & W)|intros (r & d & _ & _ & W)]; exact (wrote_text_nonempty _ _ _ _ _ _ W). Qed.
Theorem begun_out c s i : SRun c sfresh s -> Begun s i -> i < s_done s ->
  exists v0 x y t a ws h, s_out s = v0 ++ x ++ t /\ x <> [] /\ Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\
    nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\ Replied a ws (x ++ y) h.
Proof.
  intros R [W|[(Si & _ & v0 & x & a & ws & h & So & Nx & P & Na & Nw & Rp)|(Ei & _)]] Ld; [| |lia].
  - destruct (written_out _ _ _ R W Ld) as (v0 & w & t & a & ws & h & So & P & Na & Nw & Rp). exists v0, w, [], t, a, ws, h.
    rewrite app_nil_r. split; [exact So|]. split; [exact (replied_text_nonempty _ _ _ _ Rp)|]. auto.
  - exists v0, x, (s_left s), [], a, ws, h. rewrite app_nil_r. split; [exact So|]. auto.
Qed.

(** ** The requests' entries and the connection's (HS-O44c)

    Every entry about a request, taken or refused, has a request of the
    client's at its place: a refusal is made on octets of a request that
    has begun ([HFSeq.RefusedAt]), and those are the client's.  Only the
    connection's own 408 can be past the client's requests, and it is the
    last entry ([HFSeq.sequence_idled_last]).  So the two are counted
    apart: [conn_log_split]. *)
Theorem conn_asked c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a -> asked a = true -> i < length (c_sent k).
Proof.
  intros R N A. destruct (Nat.lt_ge_cases i (length (c_sent k))) as [L|L]; [exact L|exfalso].
  destruct (conn_ends _ _ _ _ R) as (R1 & _ & (b & B) & _).
  destruct (conn_split _ _ _ _ _ _ R N) as (u & y & E & T & _ & Ra).
  rewrite firstn_all2 in T by exact L.
  assert (Ex : u ++ (y ++ b ++ c_left k) = (c_out k ++ c_left k) ++ []) by (rewrite app_nil_r, B, E, <- !app_assoc; reflexivity).
  pose proof (texts_unique _ _ _ _ _ T (client_texts _ _ R1) Ex) as Eu. rewrite <- Eu in Ex. apply app_inv_head in Ex.
  apply app_eq_nil in Ex as [-> _].
  destruct a as [q|st m|m]; [destruct Ra as (r & cl & Rq); exact (no_req_nil _ _ _ _ Rq)| |discriminate A].
  destruct Ra as (u0 & y0 & e & Ey & [Nu _] & _). symmetry in Ey. apply app_eq_nil in Ey as [Ey _]. exact (Nu Ey).
Qed.

Theorem conn_log_split c d k s : JRun c d jfresh (k, s) ->
  exists l o, s_log s = l ++ o /\ Forall (fun a => asked a = true) l /\ length l <= length (c_sent k) /\
    (o = [] \/ exists m, o = [Idled m] /\ s_mode s = Halted).
Proof.
  intros R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (sequence_asked _ _ _ _ _ _ _ (server_log _ _ R2)) as (l & o & E & F & O). exists l, o.
  split; [exact E|]. split; [exact F|]. split; [|exact O].
  destruct l as [|a l] using rev_ind; [cbn; lia|]. clear IHl.
  assert (Na : nth_error (s_log s) (length l) = Some a) by (rewrite E, <- app_assoc, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Ai : asked a = true) by (rewrite Forall_forall in F; apply F; apply in_or_app; right; left; reflexivity).
  pose proof (conn_asked _ _ _ _ _ _ R Na Ai). rewrite length_app. cbn [length]. lia.
Qed.

(** ** HF-F90: before and after HS-O44c, where there is no [Idled]

    The judgements that HS-O44c extended to the connection's own 408 are,
    on a log without it, what they were: [Framings] here; HS's
    [NoRefusal] and [HeadKnown] below, written out as they read before
    and after (HS itself is not imported here). *)
Definition NoIdled (log : list entry) : Prop := forall i m, nth_error log i <> Some (Idled m).
Theorem framings_no_idled k s : NoIdled (s_log s) ->
  (Framings k s <-> forall i st a q, nth_error (s_log s) i = Some (Refused st a) -> nth_error (c_sent k) i = Some q ->
     bytes_eqb a s_HEAD = bytes_eqb (req_method q) s_HEAD).
Proof.
  intros N. split.
  - intros F i st a q E Q. exact (F i (Refused st a) a q E eq_refl Q).
  - intros F i a m q E Fa Q. destruct a as [q0|st m0|m0]; cbn [framed] in Fa; [discriminate Fa|injection Fa as <-; exact (F i st m0 q E Q)|destruct (N i m0 E)].
Qed.
Theorem took_no_idled (log : list entry) : NoIdled log ->
  ((forall i a, nth_error log i = Some a -> exists q, a = Took q) <-> (forall i st m, nth_error log i <> Some (Refused st m))).
Proof.
  intros N. split.
  - intros T i st m E. destruct (T i _ E) as (q & X). discriminate X.
  - intros R i a E. destruct a as [q|st m|m]; [exists q; reflexivity|destruct (R i st m E)|destruct (N i m E)].
Qed.
Theorem head_known_no_idled (log : list entry) (sent : list request) : NoIdled log ->
  ((forall i a m q, nth_error log i = Some a -> framed a = Some m -> nth_error sent i = Some q -> req_method q = s_HEAD -> m = s_HEAD) <->
   (forall i st a q, nth_error log i = Some (Refused st a) -> nth_error sent i = Some q -> req_method q = s_HEAD -> a = s_HEAD)).
Proof.
  intros N. split.
  - intros H i st a q E Q. exact (H i (Refused st a) a q E eq_refl Q).
  - intros H i a m q E Fa Q. destruct a as [q0|st m0|m0]; cbn [framed] in Fa; [discriminate Fa|injection Fa as <-; exact (H i st m0 q E Q)|destruct (N i m0 E)].
Qed.
