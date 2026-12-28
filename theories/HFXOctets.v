(** * HF-X, HFX-F04 (file HFXOctets): generated, written, arrived, read

    A message on a connection goes through stages that are not one: it is
    generated, its octets are written, some at a time; they arrive, cut
    otherwise; the recipient reads.  The stages of several messages
    overlap, and none waits for the end of the one before: the client may
    be reading a response of which the server has written a part.
    Generating is one step, as in HF: the whole text of a message is fixed
    when it is begun, and only its writing is spread out.

    [dir] is the way: [ToClient] for responses, [ToServer] for requests.
    For each, an event may generate messages ([made]), write octets
    ([put]), bring octets in ([got]), or go over a part of the input
    ([over]).  All four are read off the event alone.  [outs], [ins]: what
    has been written, and has come in, on the execution so far.

    - [put_origin]: an octet that is written belongs to one message, and
      that message was generated before the write;
    - [got_origin]: an octet that comes in was written before, by one
      write, and is that octet; with [put_origin], it has one message;
    - [over_origin]: what an end goes over in its input, for a message or
      not, had come in by then, all of it; and every octet of it has the
      arrival, the write and the message it is from; what the client reads
      a response from is that part of its input and nothing else
      ([read_input]);
    - [part_only]: of a message that is not written whole the other end
      has not gone over the last octet, whatever it did; and
      [stopped_unwritten]: when the writer has stopped,
      it never will;
    - [origin_kept] and [stages_kept]: what is so of an octet or of a
      message stays so when the execution goes on, and an octet never gets
      another origin.

    None of this has a condition on the execution ([XRun] alone), and none
    says that the message an octet is from is the one the recipient takes
    it for: [HFXOctetsEx.cut_short] is an execution in which a response of
    which a part was written is read as a whole response. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFGiven HFServerRead HFClientRead HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The stages, off the events *)
Inductive dir := ToClient | ToServer.
Inductive minst := IRsp (g : rinst) | IReq (x : qinst).
Definition mi_at (m : minst) : nat := match m with IRsp g => ri_at g | IReq x => qi_at x end.
Definition mi_text (m : minst) : bytes := match m with IRsp g => ri_text g | IReq x => qi_text x end.
Definition mi_end (m : minst) : nat := mi_at m + length (mi_text m).

Definition made (w : dir) (e : xev) : list minst := match w with ToClient => map IRsp (ev_gens e) | ToServer => map IReq (ev_begun e) end.
Definition put (w : dir) (e : xev) : bytes := match w, e with ToClient, XsWrite v => v | ToServer, XcWrite v => v | _, _ => [] end.
Definition got (w : dir) (e : xev) : bytes := match w, e with ToClient, XcArrive y => y | ToServer, XsArrive y => y | _, _ => [] end.
Definition over (w : dir) (e : xev) : list (nat * nat) :=
  match w, e with
  | ToClient, XcRead _ _ a z _ _ => [(a, z)] | ToClient, XcSkip _ _ a z _ _ => [(a, z)] | ToClient, XcExtra a z => [(a, z)]
  | ToServer, XsTake _ _ a z _ _ => [(a, z)] | ToServer, XsPass a z _ => [(a, z)]
  | _, _ => [] end.
Definition mades w := flat_map (made w).
Definition outs w := flat_map (put w).
Definition ins w := flat_map (got w).
Definition overs w := flat_map (over w).

(** Where the message is, of all that is to be written. *)
Definition Generated (w : dir) (t : list xev) (m : minst) : Prop := In m (mades w t).
Definition WrittenPrefix w t m n : Prop := Generated w t m /\ n <= length (mi_text m) /\ (n = 0 \/ mi_at m + n <= length (outs w t)).
Definition WrittenWhole w t m : Prop := Generated w t m /\ mi_end m <= length (outs w t).
Definition ArrivedPrefix w t m n : Prop := Generated w t m /\ n <= length (mi_text m) /\ (n = 0 \/ mi_at m + n <= length (ins w t)).
Definition ArrivedWhole w t m : Prop := Generated w t m /\ mi_end m <= length (ins w t).
(** Octet [p] is one of [m]'s. *)
Definition Of (m : minst) (p : nat) : Prop := mi_at m <= p < mi_end m.

(** ** The state has what the events say *)
Definition s_side w (b : cconn * sconn) : bytes := match w with ToClient => s_out (snd b) | ToServer => c_out (fst b) end.
Definition r_side w (b : cconn * sconn) : bytes := match w with ToClient => c_all (fst b) | ToServer => s_all (snd b) end.
Definition to_go w (b : cconn * sconn) : bytes := match w with ToClient => s_left (snd b) | ToServer => c_left (fst b) end.
Lemma snoc_flat {A B : Type} (f : A -> list B) t e : flat_map f (t ++ [e]) = flat_map f t ++ f e.
Proof. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Theorem outs_state w c d t b : XRun c d t b -> s_side w b = outs w t.
Proof.
  induction 1 as [|t b e b' _ IH (_ & -> & _)]; [destruct w; reflexivity|]. unfold outs in *. rewrite snoc_flat, <- IH.
  destruct w, e; cbn; rewrite ?app_nil_r; reflexivity.
Qed.
Theorem ins_state w c d t b : XRun c d t b -> r_side w b = ins w t.
Proof.
  induction 1 as [|t b e b' _ IH (_ & -> & _)]; [destruct w; reflexivity|]. unfold ins in *. rewrite snoc_flat, <- IH.
  destruct w, e; cbn; rewrite ?app_nil_r; reflexivity.
Qed.
(** What has come in is the beginning of what was written. *)
Theorem ins_outs w c d t b : XRun c d t b -> Begins (ins w t) (outs w t).
Proof.
  intros R. rewrite <- (outs_state w _ _ _ _ R), <- (ins_state w _ _ _ _ R). destruct b as [k s]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & _ & A & B). destruct w; assumption.
Qed.
Lemma begins_le (x y : bytes) : Begins x y -> length x <= length y.
Proof. intros (z & ->). rewrite length_app. lia. Qed.
Lemma begins_nth (x y : bytes) p v : Begins x y -> nth_error x p = Some v -> nth_error y p = Some v.
Proof. intros (z & ->) N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.

(** ** The messages one after another *)
Fixpoint Tiles (a : nat) (l : list minst) : Prop := match l with [] => True | m :: l' => mi_at m = a /\ Tiles (mi_end m) l' end.
Definition texts (l : list minst) : bytes := concat (map mi_text l).
Lemma tiles_app a l l' : Tiles a (l ++ l') <-> Tiles a l /\ Tiles (a + length (texts l)) l'.
Proof.
  revert a. induction l as [|m l IH]; intros a; cbn [app Tiles]; unfold texts; cbn [map concat length]; [rewrite Nat.add_0_r; tauto|].
  rewrite IH, length_app. unfold texts, mi_end. split.
  - intros (E & A & B). subst a. rewrite Nat.add_assoc. auto.
  - intros ((E & A) & B). subst a. rewrite Nat.add_assoc in B. auto.
Qed.
Lemma tiles_insts i o a ws us : Tiles a (map IRsp (insts i o a ws us)).
Proof. revert o a us. induction ws as [|r ws IH]; intros o a [|u us]; cbn; auto. Qed.
Lemma tiles_qinsts i a qs us : Tiles a (map IReq (qinsts i a qs us)).
Proof. revert i a us. induction qs as [|r qs IH]; intros o a [|u us]; cbn; auto. Qed.
Lemma texts_insts i o a ws us : length ws = length us -> texts (map IRsp (insts i o a ws us)) = concat us.
Proof. revert o a us. induction ws as [|r ws IH]; intros o a [|u us] L; try discriminate L; [reflexivity|]. unfold texts in *. cbn. f_equal. apply IH. cbn in L. lia. Qed.
Lemma texts_qinsts i a qs us : length qs = length us -> texts (map IReq (qinsts i a qs us)) = concat us.
Proof. revert i a us. induction qs as [|r qs IH]; intros i a [|u us] L; try discriminate L; [reflexivity|]. unfold texts in *. cbn. f_equal. apply IH. cbn in L. lia. Qed.
Lemma texts_app l l' : texts (l ++ l') = texts l ++ texts l'.
Proof. unfold texts. rewrite map_app. apply concat_app. Qed.
Lemma tiles_glay i a gs Ts : (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> length ws = length us) -> length gs = length Ts ->
  Tiles a (map IRsp (glay i a gs Ts)) /\ texts (map IRsp (glay i a gs Ts)) = concat (concat Ts).
Proof.
  revert i a Ts. induction gs as [|ws gs IH]; intros i a [|us Ts] H L; try discriminate L; [split; reflexivity|]. cbn [glay concat]. rewrite map_app, concat_app.
  pose proof (texts_insts i 0 a ws us (H 0 _ _ eq_refl eq_refl)) as E. destruct (IH (S i) (a + length (concat us)) Ts (fun j => H (S j)) ltac:(cbn in L; lia)) as [A B].
  split; [apply tiles_app; split; [apply tiles_insts|rewrite E; exact A]|rewrite texts_app, E, B; reflexivity].
Qed.
(** The messages generated so far lie one after another from the first
    octet on, and are what is written and what is still to be. *)
Theorem mades_tile w c d t b : XRun c d t b -> Tiles 0 (mades w t) /\ texts (mades w t) = outs w t ++ to_go w b.
Proof.
  intros R. rewrite <- (outs_state w _ _ _ _ R). destruct b as [k s]. assert (M : forall {A B} (f : xev -> list A) (g : A -> B) l, flat_map (fun e => map g (f e)) l = map g (flat_map f l)).
  { intros A B f g l. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite map_app, IH. reflexivity. }
  destruct w; unfold mades; cbn [made s_side to_go fst snd].
  - change (made ToClient) with (fun e => map IRsp (ev_gens e)). rewrite M. destruct (gens_layout _ _ _ _ _ R) as (Ts & L & E & Et & C). fold gens. rewrite E, <- Et. apply tiles_glay; [|exact L].
    intros j ws us A B. destruct (C _ _ _ A B) as (m & X & _). exact (cut_len _ _ _ X).
  - change (made ToServer) with (fun e => map IReq (ev_begun e)). rewrite M. destruct (begun_sent _ _ _ _ _ R) as (us & L & E & Ec & _). fold begun. rewrite E, <- Ec. split; [apply tiles_qinsts|exact (texts_qinsts _ _ _ _ L)].
Qed.
Lemma tile_at a l p : Tiles a l -> a <= p < a + length (texts l) -> exists m, In m l /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = nth_error (texts l) (p - a).
Proof.
  revert a. induction l as [|m l IH]; intros a T H; [cbn in H; lia|]. destruct T as [E T]. change (texts (m :: l)) with (mi_text m ++ texts l) in *. rewrite length_app in H. unfold mi_end in T.
  destruct (Nat.lt_ge_cases p (a + length (mi_text m))) as [L|L].
  - exists m. split; [left; reflexivity|]. split; [unfold Of, mi_end; lia|]. rewrite E, nth_error_app1 by lia. reflexivity.
  - destruct (IH _ T ltac:(lia)) as (m' & I & O & N). exists m'. split; [right; exact I|]. split; [exact O|]. rewrite N, nth_error_app2 by lia. f_equal. lia.
Qed.
Lemma tiles_low a l m : Tiles a l -> In m l -> a <= mi_at m /\ mi_end m <= a + length (texts l).
Proof.
  revert a. induction l as [|x l IH]; intros a T I; [destruct I|]. destruct T as [E T]. change (texts (x :: l)) with (mi_text x ++ texts l). rewrite length_app. destruct I as [->|I]; [unfold mi_end; lia|].
  destruct (IH _ T I). unfold mi_end in *. lia.
Qed.
Lemma tile_one a l m m' p : Tiles a l -> In m l -> In m' l -> Of m p -> Of m' p -> m = m'.
Proof.
  revert a. induction l as [|x l IH]; intros a T I I' O O'; [destruct I|]. destruct T as [E T]. unfold Of in *.
  destruct I as [->|I], I' as [->|I']; [reflexivity|pose proof (tiles_low _ _ _ T I'); lia|pose proof (tiles_low _ _ _ T I); lia|exact (IH _ T I I' O O')].
Qed.

(** ** Two octets of the events *)
Lemma split_run c d t1 e t2 b : XRun c d (t1 ++ e :: t2) b -> exists b0 b1, XRun c d t1 b0 /\ XStep c d b0 e b1.
Proof.
  intros R. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (xrun_split _ _ _ _ _ R) as (b1 & R1 & _).
  destruct (xrun_last _ _ _ _ _ R1) as (b0 & R0 & S). eauto.
Qed.
Lemma octet_event (f : xev -> bytes) t p v : nth_error (flat_map f t) p = Some v ->
  exists t1 e t2, t = t1 ++ e :: t2 /\ length (flat_map f t1) <= p < length (flat_map f t1) + length (f e) /\ nth_error (f e) (p - length (flat_map f t1)) = Some v.
Proof.
  revert p. induction t as [|x t IH]; intros p N; [destruct p; discriminate N|]. cbn [flat_map] in N.
  destruct (Nat.lt_ge_cases p (length (f x))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. exists [], x, t. cbn. rewrite Nat.sub_0_r. split; [reflexivity|]. split; [lia|exact N].
  - rewrite nth_error_app2 in N by exact L. destruct (IH _ N) as (t1 & e & t2 & -> & B & Nv). exists (x :: t1), e, t2. cbn [flat_map]. rewrite length_app. split; [reflexivity|]. split; [lia|]. rewrite <- Nv. f_equal. lia.
Qed.
Lemma event_one {f : xev -> bytes} t1 e t2 t1' e' t2' p : t1 ++ e :: t2 = t1' ++ e' :: t2' ->
  length (flat_map f t1) <= p < length (flat_map f t1) + length (f e) -> length (flat_map f t1') <= p < length (flat_map f t1') + length (f e') -> t1 = t1' /\ e = e' /\ t2 = t2'.
Proof.
  revert t1' p. induction t1 as [|x t1 IH]; intros [|x' t1'] p E B B'; cbn [app flat_map length] in *; injection E as Ex E; subst; rewrite ?length_app in *.
  - auto.
  - lia.
  - lia.
  - destruct (IH t1' (p - length (f x')) E ltac:(lia) ltac:(lia)) as (-> & -> & ->). auto.
Qed.

(** ** 1. A written octet has its message, generated before *)
(** The event [e], after [t1], writes octet [p]; brings it in. *)
Definition Puts w (t1 : list xev) (e : xev) (p : nat) : Prop := length (outs w t1) <= p < length (outs w t1) + length (put w e).
Definition Brings w (t1 : list xev) (e : xev) (p : nat) : Prop := length (ins w t1) <= p < length (ins w t1) + length (got w e).
Lemma put_alone w e p t1 : Puts w t1 e p -> made w e = [].
Proof. unfold Puts. destruct w, e; cbn; try reflexivity; lia. Qed.
Theorem put_origin w c d t1 e t2 b p : XRun c d (t1 ++ e :: t2) b -> Puts w t1 e p ->
  exists m, Generated w t1 m /\ Of m p /\ nth_error (outs w (t1 ++ e :: t2)) p = nth_error (mi_text m) (p - mi_at m) /\ forall m', Generated w (t1 ++ e :: t2) m' -> Of m' p -> m' = m.
Proof.
  intros R P. pose proof (put_alone _ _ _ _ P) as Mn. destruct (split_run _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). pose proof (XR_step _ _ _ _ _ _ R0 S) as R1.
  destruct (mades_tile w _ _ _ _ R1) as (T & Tx). destruct (mades_tile w _ _ _ _ R) as (T' & Tx'). unfold mades, outs in T, Tx, Tx'. rewrite !snoc_flat, Mn, app_nil_r in *. fold (mades w) (outs w) in *.
  assert (Lp : p < length (outs w t1 ++ put w e)) by (rewrite length_app; unfold Puts in P; lia).
  destruct (tile_at _ _ p T) as (m & I & O & N); [rewrite Tx, length_app; lia|]. exists m. split; [exact I|]. split; [exact O|]. split.
  - rewrite N, Tx, Nat.sub_0_r. unfold outs. rewrite flat_map_app. cbn [flat_map]. fold (outs w). rewrite app_assoc. rewrite (nth_error_app1 (outs w t1 ++ put w e) (to_go w b1) Lp), (nth_error_app1 (outs w t1 ++ put w e) _ Lp). reflexivity.
  - intros m' I' O'. assert (I2 : In m (mades w (t1 ++ e :: t2))) by (unfold mades; rewrite flat_map_app; apply in_or_app; left; exact I). exact (tile_one _ _ _ _ _ T' I' I2 O' O).
Qed.
(** Every octet that is out. *)
Corollary out_origin w c d t b p v : XRun c d t b -> nth_error (outs w t) p = Some v ->
  exists t1 e t2 m, t = t1 ++ e :: t2 /\ Puts w t1 e p /\ Generated w t1 m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v.
Proof.
  intros R N. destruct (octet_event _ _ _ _ N) as (t1 & e & t2 & -> & B & _). destruct (put_origin _ _ _ _ _ _ _ _ R B) as (m & G & O & X & _).
  exists t1, e, t2, m. rewrite <- X. auto.
Qed.

(** ** 2. An octet that comes in was written before *)
Theorem got_origin w c d t1 e t2 b p : XRun c d (t1 ++ e :: t2) b -> Brings w t1 e p ->
  exists v ta e' tb m, nth_error (ins w (t1 ++ e :: t2)) p = Some v /\ t1 = ta ++ e' :: tb /\ Puts w ta e' p /\ nth_error (outs w t1) p = Some v /\
    Generated w ta m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v.
Proof.
  intros R P. destruct (split_run _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). pose proof (XR_step _ _ _ _ _ _ R0 S) as R1.
  pose proof (ins_outs w _ _ _ _ R1) as Bg. unfold Brings in P. assert (Q : put w e = []) by (destruct w, e; cbn in *; try reflexivity; lia).
  assert (Ei : ins w (t1 ++ e :: t2) = ins w (t1 ++ [e]) ++ ins w t2) by (unfold ins; rewrite !flat_map_app; cbn; rewrite app_nil_r, app_assoc; reflexivity).
  assert (Lp : p < length (ins w (t1 ++ [e]))) by (unfold ins in *; rewrite snoc_flat, length_app; lia).
  destruct (nth_error (ins w (t1 ++ [e])) p) as [v|] eqn:N; [|apply nth_error_None in N; lia]. pose proof (begins_nth _ _ _ _ Bg N) as No.
  unfold outs in No. rewrite snoc_flat, Q, app_nil_r in No. fold (outs w) in No. destruct (out_origin _ _ _ _ _ _ _ R0 No) as (ta & e' & tb & m & -> & A & B & C & D).
  exists v, ta, e', tb, m. split; [rewrite Ei, nth_error_app1 by exact Lp; exact N|]. auto 8.
Qed.
Corollary in_origin w c d t b p v : XRun c d t b -> nth_error (ins w t) p = Some v ->
  exists t1 e t2 ta e' tb m, t = t1 ++ e :: t2 /\ Brings w t1 e p /\ t1 = ta ++ e' :: tb /\ Puts w ta e' p /\ Generated w ta m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v.
Proof.
  intros R N. destruct (octet_event _ _ _ _ N) as (t1 & e & t2 & -> & B & _). destruct (got_origin _ _ _ _ _ _ _ _ R B) as (v' & ta & e' & tb & m & N' & X1 & X2 & _ & X).
  rewrite N in N'. injection N' as <-. exists t1, e, t2, ta, e', tb, m. auto 8.
Qed.

(** ** 3. What is gone over had come in *)
Lemma over_in w c d b e b' a z : XStep c d b e b' -> In (a, z) (over w e) -> a <= z <= length (r_side w b).
Proof.
  intros (Oc & _ & Fa) I. destruct w, e; try contradiction I; destruct I as [I|[]]; injection I as <- <-; cbn [xfacts r_side] in *.
  - lia.
  - lia.
  - destruct Fa as (-> & -> & _). unfold kpos. lia.
  - lia.
  - lia.
Qed.
Theorem over_origin w c d t1 e t2 b a z : XRun c d (t1 ++ e :: t2) b -> In (a, z) (over w e) -> a <= z <= length (ins w t1) /\
  forall p, a <= p < z -> exists v ta ea tb tc ew td m, nth_error (ins w t1) p = Some v /\
    t1 = ta ++ ea :: tb /\ Brings w ta ea p /\ ta = tc ++ ew :: td /\ Puts w tc ew p /\ Generated w tc m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v.
Proof.
  intros R I. destruct (split_run _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). pose proof (over_in _ _ _ _ _ _ _ _ S I) as L. rewrite (ins_state _ _ _ _ _ R0) in L. split; [exact L|].
  intros p Lp. destruct (nth_error (ins w t1) p) as [v|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (in_origin _ _ _ _ _ _ _ R0 N) as (ta & ea & tb & tc & ew & td & m & X). exists v, ta, ea, tb, tc, ew, td, m. tauto.
Qed.
(** The client says what it says of the octets from where it stands on,
    as they had come in; it reads those from [a] to [z] and leaves the
    rest for later. *)
Theorem read_input c d t1 i r a z fin m t2 b : XRun c d (t1 ++ XcRead i r a z fin m :: t2) b ->
  exists q en ck, nth_error (map qi_req (begun t1)) i = Some q /\ ClientSays (c_role c) en (req_method q) (skipn a (ins ToClient t1)) (CRead r (skipn z (ins ToClient t1)) ck).
Proof.
  intros R. destruct (split_run _ _ _ _ _ _ R) as ([k s] & b1 & R0 & (((_ & q & os & ck & W & Cs & _) & _) & _ & Fa)). cbn [xfacts fst snd] in *. destruct Fa as (-> & -> & Le & _).
  exists q, (c_end k), ck. pose proof (ins_state ToClient _ _ _ _ R0) as E. cbn in E. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R0)) as (Rk & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI.
  destruct (ki_suffix _ _ KI) as (u & Eu). assert (Ek : kpos k = length u) by (unfold kpos; rewrite Eu, length_app; lia).
  assert (Lz : length u < z) by lia. split.
  - destruct (begun_sent _ _ _ _ _ R0) as (us & L & -> & _). assert (Q : forall qs us i a, length qs = length us -> map qi_req (qinsts i a qs us) = qs).
    { induction qs as [|x qs IH]; intros [|y ys] i a Lq; try discriminate Lq; [reflexivity|]. cbn. f_equal. apply IH. cbn in Lq. lia. }
    rewrite Q by exact L. destruct (ki_waits _ _ KI) as (dn & Ed). rewrite (owner_at _ _ Ed), Ed, nth_error_app2, Nat.sub_diag, W by lia. reflexivity.
  - rewrite <- E, Eu, Ek. rewrite (skipn_cut u (c_in k) (length u) eq_refl). replace (skipn z (u ++ c_in k)) with (skipn (z - length u) (c_in k)); [rewrite <- Ek; exact Cs|].
    rewrite skipn_app, (skipn_all2 u (n := z)) by lia. reflexivity.
Qed.

(** ** 4. A part is a part *)
Theorem over_written w c d t b a z : XRun c d t b -> In (a, z) (overs w t) -> z <= length (ins w t) /\ z <= length (outs w t).
Proof.
  intros R I. apply in_flat_map in I as (e & Ie & I). apply in_split in Ie as (t1 & t2 & ->). destruct (over_origin _ _ _ _ _ _ _ _ _ R I) as (L & _).
  pose proof (begins_le _ _ (ins_outs w _ _ _ _ R)). unfold ins in *. rewrite flat_map_app, length_app in *. lia.
Qed.
Theorem part_only w c d t b m : XRun c d t b -> Generated w t m -> ~ WrittenWhole w t m -> forall a z, In (a, z) (overs w t) -> z < mi_end m.
Proof. intros R G N a z I. destruct (over_written _ _ _ _ _ _ _ R I) as (_ & L). destruct (Nat.lt_ge_cases z (mi_end m)); [assumption|]. destruct N. split; [exact G|lia]. Qed.
(** Arrived whole is written whole, and so with a part. *)
Theorem arrived_written w c d t b m : XRun c d t b -> (ArrivedWhole w t m -> WrittenWhole w t m) /\ forall n, ArrivedPrefix w t m n -> WrittenPrefix w t m n.
Proof. intros R. pose proof (begins_le _ _ (ins_outs w _ _ _ _ R)). unfold ArrivedWhole, WrittenWhole, ArrivedPrefix, WrittenPrefix. split; [intros []|intros n (? & ? & [?|?])]; repeat split; auto; lia. Qed.
(** An end that has seen the other finish has all that was written: which
    may be less than was generated. *)
Theorem fin_all c d t t2 b : XRun c d (t ++ XcEnd EFin :: t2) b -> ins ToClient t = outs ToClient t.
Proof.
  intros R. destruct (split_run _ _ _ _ _ _ R) as ([k s] & b1 & R0 & (((E & _) & _ & Fi) & _)). rewrite <- (ins_state _ _ _ _ _ R0), <- (outs_state _ _ _ _ _ R0). exact (proj2 (Fi E eq_refl)).
Qed.
(** The writer that has shut or closed writes no more. *)
Definition Stopped w (b : cconn * sconn) : Prop := match w with ToClient => s_write (snd b) = WShut \/ s_write (snd b) = WGone | ToServer => c_mode (fst b) = MClosed \/ c_mode (fst b) = MSwitched end.
Lemma stopped_run w c d b b' : JRun c d b b' -> Stopped w b -> Stopped w b' /\ s_side w b' = s_side w b.
Proof.
  intros J S. destruct (jrun_srun _ _ _ _ J) as [Sr Kr]. destruct w; cbn [Stopped s_side] in *.
  - clear J Kr. induction Sr as [|s1 s2 _ [M E] H]; [auto|]. rewrite <- E. destruct H; cbn in *; auto; try (destruct M; congruence); try (split; [auto|reflexivity]).
    match goal with X : _ \/ _ \/ _ |- _ => destruct M as [M|M], X as [X|[X|X]]; congruence end.
  - clear J Sr. induction Kr as [|k1 k2 _ [M E] H]; [auto|]. rewrite <- E.
    destruct H as [y Ee G|e Ee Ne|q u cl M2|v u Rd|q os r x' k0 Rd|q os r x' k0 Rd|q os st x' Rd|n Rd|M2|]; cbn; auto; try (destruct M; congruence); destruct Rd as [Rd|Rd], M; congruence.
Qed.
Theorem stopped_unwritten w c d t t' b b' m : XRun c d t b -> Stopped w b -> Generated w t m -> ~ WrittenWhole w t m -> XRun c d (t ++ t') b' ->
  ~ WrittenWhole w (t ++ t') m /\ forall a z, In (a, z) (overs w (t ++ t')) -> z < mi_end m.
Proof.
  intros R S G N R'. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  destruct (stopped_run w _ _ _ _ J S) as (_ & E). rewrite (outs_state _ _ _ _ _ R), (outs_state _ _ _ _ _ R') in E.
  assert (N' : ~ WrittenWhole w (t ++ t') m) by (intros [_ L]; apply N; split; [exact G|rewrite <- E; exact L]).
  split; [exact N'|]. apply (part_only _ _ _ _ _ _ R'); [|exact N']. unfold Generated, mades in *. rewrite flat_map_app. apply in_or_app. left. exact G.
Qed.

(** ** 5. What is so stays so *)
Lemma flat_more {A} (f : xev -> list A) t t' : length (flat_map f t) <= length (flat_map f (t ++ t')).
Proof. rewrite flat_map_app, length_app. lia. Qed.
Theorem stages_kept w t t' m : (Generated w t m -> Generated w (t ++ t') m) /\ (WrittenWhole w t m -> WrittenWhole w (t ++ t') m) /\ (ArrivedWhole w t m -> ArrivedWhole w (t ++ t') m) /\
  (forall n, WrittenPrefix w t m n -> WrittenPrefix w (t ++ t') m n) /\ (forall n, ArrivedPrefix w t m n -> ArrivedPrefix w (t ++ t') m n) /\ (forall a z, In (a, z) (overs w t) -> In (a, z) (overs w (t ++ t'))).
Proof.
  assert (G : forall m, Generated w t m -> Generated w (t ++ t') m) by (intros x I; unfold Generated, mades in *; rewrite flat_map_app; apply in_or_app; auto).
  pose proof (flat_more (put w) t t') as P. pose proof (flat_more (got w) t t') as Q. unfold WrittenWhole, ArrivedWhole, WrittenPrefix, ArrivedPrefix, outs, ins.
  split; [apply G|]. split; [intros []; split; auto; lia|]. split; [intros []; split; auto; lia|].
  split; [intros n (? & ? & [?|?]); repeat split; auto; lia|]. split; [intros n (? & ? & [?|?]); repeat split; auto; lia|].
  intros a z I. unfold overs in *. rewrite flat_map_app. apply in_or_app. auto.
Qed.
(** The origin of octet [p]: the octet, the write and the message.  It is
    one, and it stays. *)
Definition Origin w t p v (t1 : list xev) e m : Prop := (exists t2, t = t1 ++ e :: t2) /\ Puts w t1 e p /\ nth_error (outs w t) p = Some v /\ Generated w t1 m /\ Of m p /\ nth_error (mi_text m) (p - mi_at m) = Some v.
Theorem origin_some w c d t b p : XRun c d t b -> p < length (outs w t) -> exists v t1 e m, Origin w t p v t1 e m.
Proof.
  intros R L. destruct (nth_error (outs w t) p) as [v|] eqn:N; [|apply nth_error_None in N; lia]. destruct (out_origin _ _ _ _ _ _ _ R N) as (t1 & e & t2 & m & E & X).
  exists v, t1, e, m. split; [eauto|]. tauto.
Qed.
Theorem origin_kept w c d t t' b p v t1 e m v' t1' e' m' : XRun c d (t ++ t') b -> Origin w t p v t1 e m -> Origin w (t ++ t') p v t1 e m /\ (Origin w (t ++ t') p v' t1' e' m' -> v' = v /\ t1' = t1 /\ e' = e /\ m' = m).
Proof.
  intros R ((t2 & ->) & P & N & G & O & Nm).
  assert (X : Origin w ((t1 ++ e :: t2) ++ t') p v t1 e m).
  { split; [exists (t2 ++ t'); rewrite <- app_assoc; reflexivity|]. split; [exact P|]. split; [unfold outs in *; rewrite flat_map_app, nth_error_app1; [exact N|apply nth_error_Some; congruence]|auto]. }
  split; [exact X|]. intros ((t2' & E) & P' & N' & G' & O' & _). destruct X as ((t3 & E3) & _ & N3 & _). rewrite N3 in N'. injection N' as <-.
  destruct (event_one (f := put w) _ _ _ _ _ _ p (eq_trans (eq_sym E) E3) P' P) as (-> & -> & _). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite E3 in R. destruct (put_origin _ _ _ _ _ _ _ _ R P) as (m0 & _ & _ & _ & One). assert (Up : forall x, Generated w t1 x -> Generated w (t1 ++ e :: t3) x) by (intros x; exact (proj1 (stages_kept w t1 (e :: t3) x))).
  rewrite (One _ (Up _ G') O'), (One _ (Up _ G) O). reflexivity.
Qed.
