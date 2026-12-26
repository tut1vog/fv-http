(** RFC 9113 §6.9.2, strict reading, over interleavings of WINDOW_UPDATE,
    SETTINGS and DATA on one hop and in one direction. [strict] covers
    an interval with fixed live streams, [run] a whole connection log in
    which streams open and end.

    A stream window that a SETTINGS change made negative leaves a debt.
    Until the window is positive again no flow-controlled frame may be
    sent on the stream, not even the empty final DATA frame that §6.9.1
    allows without credit.  At a window of exactly zero the balance alone
    does not decide: the mark keeps whether the zero was reached from a
    debt.  This is the default duty of a sender.
    [HFH2FlowHistory.history] alone is the permissive reading.

    One point is read less literally: the debt ends when the window is
    positive, whichever event raised it, while §6.9.2 names WINDOW_UPDATE
    only.  See [settings_repay]. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes HFH2Control HFH2ControlSettings HFH2StateFlow
  HFH2Credit HFH2FlowHistory HFH2Envelope.
From FvHttp Require HFH2SendAudit.
Import ListNotations.
Local Open Scope Z_scope.

(** ** The mark *)

Definition owes (before : bool) (c : Z) := (c <? 0) || ((c =? 0) && before).
Definition marks := nat -> bool.
Definition clear : marks := fun _ => false.
Definition track (m : marks) w : marks := fun i => owes (m i) (credit w i).

Lemma owes_true b c : owes b c = true <-> c < 0 \/ (c = 0 /\ b = true).
Proof. unfold owes. rewrite orb_true_iff, andb_true_iff, Z.ltb_lt, Z.eqb_eq. tauto. Qed.
Lemma owes_positive b c : 0 < c -> owes b c = false.
Proof.
  intros H. destruct (owes b c) eqn:E; [|reflexivity]. apply owes_true in E. lia.
Qed.

(** A negative balance is marked and a positive one is not. *)
Definition agrees (m : marks) w :=
  forall i, (credit w i < 0 -> m i = true) /\ (0 < credit w i -> m i = false).
Lemma track_agrees m w : agrees (track m w) w.
Proof.
  intros i. split; [intros H; apply owes_true; auto|apply owes_positive].
Qed.
Example start_agrees : agrees clear initial.
Proof. intros i. cbn. split; [lia|reflexivity]. Qed.

(** The mark after the balances [cs], in order: some balance was
    negative, or the mark was already there, and none was positive since. *)
Theorem mark_iff cs : forall b,
  fold_left owes cs b = true <->
  (b = true /\ Forall (fun c => c <= 0) cs) \/
  exists xs c ys, cs = xs ++ c :: ys /\ c < 0 /\ Forall (fun c => c <= 0) ys.
Proof.
  induction cs as [|c cs IH]; intros b; cbn [fold_left].
  - split; [auto|]. intros [[H _]|(xs & c & ys & E & _)]; [exact H|].
    destruct xs; discriminate.
  - rewrite IH, owes_true. split.
    + intros [[[N|[Z B]] F]|(xs & d & ys & -> & N & F)].
      * right. exists [],c,cs. auto.
      * left. split; [exact B|]. constructor; [lia|exact F].
      * right. exists (c::xs),d,ys. auto.
    + intros [[B F]|(xs & d & ys & E & N & F)].
      * inversion F; subst. left. split; [|assumption]. lia.
      * destruct xs as [|x xs]; injection E as -> ->; [left; auto|].
        right. exists xs,d,ys. auto.
Qed.

(** ** One interval with fixed live streams *)

Definition strict_sent (m : marks) w i pl fin next :=
  m i = false /\ sent w i pl fin next.
Definition permitted (m : marks) e :=
  match e with Payload i _ _ => m i = false | _ => True end.

Section Interval.
Variable live : list nat.

(** The mark is recomputed after every event, so a debt repaid and
    incurred again between two DATA frames is not missed. *)
Inductive strict (w : windows) (old : Z) (m : marks) :
    list event -> windows -> Z -> marks -> Prop :=
| Done : strict w old m [] w old m
| Then e u mid rest v new n :
    permitted m e -> step live w old e u mid ->
    strict u mid (track m u) rest v new n ->
    strict w old m (e :: rest) v new n.

Theorem strict_history w old m es v new n :
  strict w old m es v new n -> history live w old es v new.
Proof. induction 1; [constructor|econstructor; eassumption]. Qed.

Theorem strict_app w old m a u mid k b v new n :
  strict w old m a u mid k -> strict u mid k b v new n ->
  strict w old m (a ++ b) v new n.
Proof. induction 1; intros; [assumption|]. cbn [app]. econstructor; eauto. Qed.

Theorem strict_split w old m a b v new n :
  strict w old m (a ++ b) v new n ->
  exists u mid k, strict w old m a u mid k /\ strict u mid k b v new n.
Proof.
  revert w old m. induction a as [|e a IH]; intros w old m H.
  - exists w,old,m. split; [constructor|exact H].
  - cbn [app] in H. inversion H as [|? u mid ? ? ? ? P S R]; subst.
    destruct (IH _ _ _ R) as (x & y & k & A & B).
    exists x,y,k. split; [econstructor; eassumption|exact B].
Qed.

Theorem strict_agrees w old m es v new n :
  agrees m w -> strict w old m es v new n -> agrees n v.
Proof. intros A H. induction H; auto using track_agrees. Qed.

(** *** The balances passed through *)

Definition after w old e :=
  match e with
  | Increase j n =>
      (if Nat.eqb j 0 then Windows (total w + n) (credit w) else put w j (credit w j + n), old)
  | Resize new => (adjust w old new, new)
  | Payload i pl _ => (debit w i (Z.of_nat (length pl)), old)
  end.
Lemma step_after w old e v new : step live w old e v new -> (v,new) = after w old e.
Proof.
  intros [j n u _ [_ [_ G]]|x _ _|i pl fin u _ [_ ->]]; [|reflexivity|reflexivity].
  unfold apply_update in G. destruct (n =? 0); [discriminate|].
  destruct (_ <? _); [discriminate|]. cbn [after].
  destruct (Nat.eqb j 0); injection G as <-; reflexivity.
Qed.

Fixpoint balances_of i w old es : list Z :=
  match es with
  | [] => []
  | e :: rest => let (u,mid) := after w old e in credit u i :: balances_of i u mid rest
  end.

Theorem mark_history w old m es v new n i :
  strict w old m es v new n -> n i = fold_left owes (balances_of i w old es) (m i).
Proof.
  induction 1 as [|w old m e u mid rest v new n P S R IH]; [reflexivity|].
  cbn [balances_of]. rewrite <- (step_after _ _ _ _ _ S). exact IH.
Qed.

(** After a debt, a DATA frame of any length needs a positive balance
    in between. SETTINGS, grants on the connection, and traffic on other
    streams may come anywhere. *)
Theorem debt_waits w old m a i pl fin b v new n :
  strict w old m (a ++ Payload i pl fin :: b) v new n ->
  m i = true -> exists c, In c (balances_of i w old a) /\ 0 < c.
Proof.
  intros H M. destruct (strict_split _ _ _ _ _ _ _ _ H) as (u & mid & k & A & B).
  inversion B as [|? ? ? ? ? ? ? P _ _]; subst. cbn [permitted] in P.
  rewrite (mark_history _ _ _ _ _ _ _ i A) in P.
  destruct (Exists_dec (fun c => 0 < c) (balances_of i w old a)
              (fun c => Z_lt_dec 0 c)) as [E|E].
  - apply Exists_exists in E as (c & I & L). eauto.
  - exfalso. rewrite M in P.
    assert (T : fold_left owes (balances_of i w old a) true = true); [|congruence].
    apply mark_iff. left. split; [reflexivity|].
    apply Forall_forall. intros c I. destruct (Z_lt_dec 0 c); [|lia].
    exfalso. apply E, Exists_exists. eauto.
Qed.

(** *** Comparison with the permissive reading *)

(** A marked stream could at most have sent an empty DATA frame. *)
Theorem only_empty m w i pl fin next :
  agrees m w -> m i = true -> sent w i pl fin next -> pl = [].
Proof.
  intros A M [[[Z _]|[_ [_ L]]] _]; [destruct pl; [reflexivity|discriminate]|].
  destruct (Z_lt_dec 0 (credit w i)) as [P|P].
  - pose proof (proj2 (A i) P). congruence.
  - destruct pl; [reflexivity|]. cbn [length] in L. lia.
Qed.

(** Without a debt the two readings coincide. *)
Theorem no_debt_same w old m es v new :
  history live w old es v new -> (forall i, m i = false) ->
  (forall i, Forall (fun c => 0 <= c) (balances_of i w old es)) ->
  exists n, strict w old m es v new n /\ forall i, n i = false.
Proof.
  intros H. revert m. induction H as [|w old e u mid rest v new S R IH]; intros m M F.
  - exists m. split; [constructor|exact M].
  - cbn [balances_of] in F. rewrite <- (step_after _ _ _ _ _ S) in F.
    destruct (IH (track m u)) as (n & A & N).
    + intros i. unfold track. destruct (owes _ _) eqn:E; [|reflexivity].
      apply owes_true in E. specialize (F i). inversion F; subst.
      rewrite M in E. destruct E as [E|[_ E]]; [lia|discriminate].
    + intros i. specialize (F i). now inversion F.
    + exists n. split; [|exact N]. econstructor; [|exact S|exact A].
      destruct e; cbn [permitted]; auto.
Qed.

(** SETTINGS never touches the connection window, so it never owes. *)
Theorem connection_nonnegative w old es v new :
  history live w old es v new -> 0 <= total w -> 0 <= total v.
Proof.
  intros H. induction H as [|w old e u mid rest v new S R IH]; intros T; [exact T|].
  apply IH. destruct S as [j n u _ G|x _ _|i pl fin u _ [[[Z _]|[_ [L _]]] ->]].
  - destruct G as [B G]. destruct j as [|j].
    + rewrite (proj1 (connection_only _ _ _ _ _ (conj B G))). lia.
    + rewrite (proj1 (stream_only _ _ _ _ _ _ (conj B G))). lia.
  - exact T.
  - cbn [debit total]. lia.
  - cbn [debit total]. lia.
Qed.

(** The earlier one-interval policy is the special case in which only
    grants follow the reduction. *)
Definition grant_only e := match e with Increase _ _ => True | _ => False end.
Lemma grants_cons i w j n u v s :
  grant w j n 1 True u -> grants i u v s ->
  grants i w v ((if Nat.eqb j (S i) then n else 0) + s).
Proof.
  intros G H. induction H as [|x y s k n' t urgent H IH A].
  - rewrite Z.add_0_r.
    exact (more i w w u 0 j n 1 True (start i w) G).
  - rewrite Z.add_assoc. eapply more; [exact IH|exact A].
Qed.
Lemma grants_of i w old m es v new n :
  strict w old m es v new n -> Forall grant_only es -> grants i w v (net (S i) es).
Proof.
  induction 1 as [|w old m e u mid rest v new n P S R IH]; intros F; [constructor|].
  inversion F; subst. destruct S as [j k u _ G|x B C|i' pl fin u I D]; try contradiction.
  cbn [net delta]. rewrite (Nat.eqb_sym (S i) j).
  eapply grants_cons; [exact G|]. auto.
Qed.
Lemma grants_rise i w old m es v new n :
  strict w old m es v new n -> Forall grant_only es ->
  Forall (fun c => c <= credit v (S i)) (balances_of (S i) w old es) /\
  credit w (S i) <= credit v (S i).
Proof.
  induction 1 as [|w old m e u mid rest v new n P S R IH]; intros F.
  - split; [constructor|lia].
  - inversion F; subst. destruct (IH ltac:(assumption)) as [A B].
    cbn [balances_of]. rewrite <- (step_after _ _ _ _ _ S).
    split; [constructor; assumption|].
    destruct (one _ _ _ _ _ _ i S) as [_ E].
    destruct S as [j k u _ [K _]|x X Y|i' pl fin u I D]; try contradiction.
    cbn [delta] in E. destruct (Nat.eqb (Datatypes.S i) j); lia.
Qed.
Lemma last_cons (l : list Z) : forall a d, last (a :: l) d = last l a.
Proof.
  induction l as [|b l IH]; intros a d; [reflexivity|].
  change (last (b :: l) d = last (b :: l) a). now rewrite !IH.
Qed.
Theorem after_reduction_iff i w old m es v new n pl fin next :
  strict w old m es v new n -> Forall grant_only es -> m (S i) = (credit w (S i) <? 0) ->
  (HFH2SendAudit.after_reduction i w v (net (S i) es) pl fin next <->
   strict_sent n v (S i) pl fin next).
Proof.
  intros H F M. unfold HFH2SendAudit.after_reduction, strict_sent.
  rewrite (mark_history _ _ _ _ _ _ _ (S i) H), M.
  destruct (grants_rise i _ _ _ _ _ _ _ H F) as [L K].
  assert (X : fold_left owes (balances_of (S i) w old es) (credit w (S i) <? 0) = false <->
    (credit w (S i) < 0 -> 0 < credit v (S i))).
  { split.
    - intros E D. destruct (Z_lt_dec 0 (credit v (S i))); [assumption|exfalso].
      assert (T : fold_left owes (balances_of (S i) w old es) (credit w (S i) <? 0) = true);
        [|congruence].
      apply mark_iff. left. split; [now apply Z.ltb_lt|].
      eapply Forall_impl; [|exact L]. cbn. lia.
    - intros D. destruct (fold_left _ _ _) eqn:E; [exfalso|reflexivity].
      assert (V : forall c, In c (balances_of (S i) w old es) -> credit w (S i) <= c).
      { clear -H F. induction H as [|w old m e u mid rest v new n P S R IH]; [intros c []|].
        inversion F; subst. cbn [balances_of]. rewrite <- (step_after _ _ _ _ _ S).
        destruct (one _ _ _ _ _ _ i S) as [_ E].
        destruct S as [j k u _ [K _]|x X Y|i' pl fin u I D]; try contradiction.
        cbn [delta] in E.
        assert (credit w (Datatypes.S i) <= credit u (Datatypes.S i))
          by (destruct (Nat.eqb (Datatypes.S i) j); lia).
        intros c [<-|I]; [assumption|]. specialize (IH ltac:(assumption) c I). lia. }
      assert (Q : credit v (S i) = last (balances_of (S i) w old es) (credit w (S i))).
      { clear -H. induction H as [|w old m e u mid rest v new n P S R IH]; [reflexivity|].
        cbn [balances_of]. now rewrite <- (step_after _ _ _ _ _ S), IH, last_cons. }
      apply mark_iff in E as [[E F']|(xs & c & ys & E & N & F')].
      + apply Z.ltb_lt in E. specialize (D E).
        destruct (balances_of (S i) w old es) as [|z l] eqn:B; [cbn in Q; lia|].
        assert (I : In (last (z::l) (credit w (S i))) (z::l)).
        { destruct (exists_last (l:=z::l) ltac:(discriminate)) as (l' & a & ->).
          rewrite last_last. apply in_or_app. right. now left. }
        rewrite Forall_forall in F'. specialize (F' _ I). lia.
      + assert (I : In c (balances_of (S i) w old es)) by (rewrite E; apply in_elt).
        specialize (V _ I). assert (0 < credit v (S i)) by (apply D; lia).
        assert (J : In (last (balances_of (S i) w old es) (credit w (S i))) (c::ys)).
        { rewrite E. destruct (exists_last (l:=c::ys) ltac:(discriminate)) as (l' & a & ->).
          rewrite app_assoc, last_last. apply in_or_app. right. now left. }
        rewrite <- Q in J. destruct J as [J|J]; [lia|].
        rewrite Forall_forall in F'. specialize (F' _ J). lia. }
  rewrite X. split; [tauto|]. intros [A B]. split; [|tauto].
  eapply grants_of; eassumption.
Qed.

(** *** A decision procedure *)

Definition live_or_connection j := Nat.eqb j 0 || existsb (Nat.eqb j) live.
Definition stepb w old e :=
  match e with
  | Increase j n =>
      live_or_connection j && (1 <=? n) && (n <=? max_window) &&
      ((if Nat.eqb j 0 then total w else credit w j) + n <=? max_window)
  | Resize new =>
      (0 <=? new) && (new <=? max_window) &&
      forallb (fun j => credit w j + (new - old) <=? max_window) live
  | Payload i pl fin =>
      negb (Nat.eqb i 0) && existsb (Nat.eqb i) live &&
      (match pl with [] => fin | _ => false end ||
       ((Z.of_nat (length pl) <=? total w) && (Z.of_nat (length pl) <=? credit w i)))
  end.
Lemma live_in j : existsb (Nat.eqb j) live = true <-> In j live.
Proof.
  rewrite existsb_exists. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. now subst.
  - intros I. exists j. now rewrite Nat.eqb_refl.
Qed.
Theorem stepb_iff w old e v new :
  step live w old e v new <-> stepb w old e = true /\ (v,new) = after w old e.
Proof.
  split.
  - intros S. split; [|now apply step_after].
    destruct S as [j n u J [B [_ G]]|x B C|i pl fin u I [A _]]; cbn [stepb].
    + unfold apply_update in G. destruct (n =? 0); [discriminate|].
      destruct (max_window <? _) eqn:L; [discriminate|].
      rewrite !andb_true_iff, !Z.leb_le. apply Z.ltb_ge in L.
      repeat split; try lia. unfold live_or_connection. rewrite orb_true_iff, live_in.
      destruct J as [->|J]; [now left|now right].
    + rewrite !andb_true_iff, !Z.leb_le, forallb_forall.
      split; [lia|]. intros j J. apply Z.leb_le. auto.
    + rewrite !andb_true_iff, orb_true_iff, andb_true_iff, !Z.leb_le, live_in.
      split; [split; [reflexivity|exact I]|].
      destruct A as [[Z ->]|[_ A]]; [|now right]. left. destruct pl; [reflexivity|discriminate].
  - intros [S E]. destruct e as [j n|x|i pl fin]; cbn [stepb after] in *; injection E as -> ->.
    + rewrite !andb_true_iff, !Z.leb_le in S. destruct S as [[[J L] U] B].
      constructor.
      * unfold live_or_connection in J. rewrite orb_true_iff, live_in, Nat.eqb_eq in J. exact J.
      * split; [lia|]. split; [auto|]. unfold apply_update.
        rewrite (proj2 (Z.eqb_neq _ _)) by lia. rewrite (proj2 (Z.ltb_ge _ _)) by exact B.
        destruct (Nat.eqb j 0); reflexivity.
    + rewrite !andb_true_iff, !Z.leb_le, forallb_forall in S. destruct S as [B C].
      constructor; [lia|]. intros j J. apply Z.leb_le. auto.
    + rewrite !andb_true_iff, orb_true_iff, andb_true_iff, !Z.leb_le, live_in in S.
      destruct S as [[N I] A]. destruct i as [|i]; [discriminate|].
      constructor; [exact I|]. split; [|reflexivity].
      destruct A as [A|A]; [left|right; lia]. destruct pl; [auto|discriminate].
Qed.

Fixpoint audit w old (m : marks) es : option (windows * Z * marks) :=
  match es with
  | [] => Some (w,old,m)
  | e :: rest =>
      if match e with Payload i _ _ => negb (m i) | _ => true end && stepb w old e then
        let (u,mid) := after w old e in audit u mid (track m u) rest
      else None
  end.
Theorem audit_iff es : forall w old m v new n,
  audit w old m es = Some (v,new,n) <-> strict w old m es v new n.
Proof.
  induction es as [|e es IH]; intros w old m v new n; cbn [audit].
  - split; [intros E; injection E as <- <- <-; constructor|].
    intros H. inversion H; subst. reflexivity.
  - split.
    + destruct (_ && stepb w old e) eqn:C; [|discriminate].
      apply andb_true_iff in C as [P S]. destruct (after w old e) as [u mid] eqn:A.
      intros E. apply IH in E. econstructor; [|apply stepb_iff; eauto|exact E].
      destruct e; cbn [permitted]; auto. now apply negb_true_iff.
    + intros H. inversion H as [|? u mid ? ? ? ? P S R]; subst.
      apply stepb_iff in S as [S A]. rewrite S, <- A.
      assert (Q : match e with Payload i _ _ => negb (m i) | _ => true end = true)
        by (destruct e; cbn [permitted] in P; auto; now rewrite P).
      rewrite Q. cbn [andb]. now apply IH.
Qed.
Definition acceptable w old m es := exists v new n, strict w old m es v new n.
Corollary rejected w old m es : audit w old m es = None <-> ~ acceptable w old m es.
Proof.
  split.
  - intros E (v & new & n & H). apply audit_iff in H. congruence.
  - intros N. destruct (audit w old m es) as [[[v new] n]|] eqn:E; [|reflexivity].
    exfalso. apply N. exists v,new,n. now apply audit_iff.
Qed.
End Interval.

(** ** A connection log

    [sending] are the streams that have a send window here: from HEADERS
    on, or from PUSH_PROMISE for a stream this endpoint pushes, since an
    update may already arrive while it is reserved (§5.1). A stream
    enters with the current initial window and no debt. It leaves when
    its sending side ends or it is reset. [used] keeps every identifier
    ever opened, because §5.1.1 forbids reuse. *)
Record sender := Sender {
  sending : list nat; used : list nat; window : windows; setting : Z; mark : marks
}.
Definition fresh := Sender [] [] initial 65535 clear.
Definition sane s :=
  agrees (mark s) (window s) /\ 0 <= setting s /\ incl (sending s) (used s).

(** Events of one frame, sent or received, in the order in which this
    endpoint processed it. A SETTINGS frame gives one event for each
    initial-window parameter, in frame order. Padding counts. Envelope
    and stream-state rules are checked elsewhere. *)
Inductive way := Out | In_.
Definition observed (w : way) (h : header) (pl : bytes) : list event :=
  match w with
  | Out => if kind h =? 0 then [Payload (Z.to_nat (sid h)) pl (flag h 0)] else []
  | In_ =>
      if kind h =? 8 then
        match pl with [a;b;c;d] => [Increase (Z.to_nat (sid h)) (stream_id a b c d)] | _ => [] end
      else if (kind h =? 4) && negb (ack h) then
        match parameters pl with
        | Some ps => flat_map (fun p => if fst p =? 4 then [Resize (snd p)] else []) ps
        | None => [] end
      else []
  end.
(** [Opens] is recorded just before the frame that opens the stream. A
    frame of the peer that reuses an identifier opens nothing: it is a
    connection error (§5.1.1), and the log ends there. RST_STREAM
    in either direction, and HEADERS or DATA sent with END_STREAM, end the
    sending side by themselves. [Ends] is for other causes, e.g. a stream
    refused by GOAWAY. *)
Inductive item := Opens (i : nat) | Ends (i : nat) | Frame (w : way) (h : header) (pl : bytes).
Definition closes w h :=
  (kind h =? 3) || match w with Out => (kind h =? 1) && flag h 0 | In_ => false end.

(** §6.9: an update may still arrive for a stream that has ended here. *)
Definition relevant live e :=
  match e with Increase j _ => live_or_connection live j | _ => true end.
Definition without i live := filter (fun j => negb (Nat.eqb j i)) live.
(** A zero or overflowing update on one stream is an error of that
    stream only. The stream is reset, the others go on. *)
Definition spoils w live e :=
  match e with
  | Increase (S i) n =>
      existsb (Nat.eqb (S i)) live &&
      match apply_update w (S i) n with Reject (Stream,_) => true | _ => false end
  | _ => false end.
Definition finishes e := match e with Payload i _ true => Some i | _ => None end.

(** [Breach]: this endpoint sent DATA that it must not send. [PeerFault]:
    a connection error in what it received. [BadLog]: the log opens
    stream 0 or an identifier for the second time. *)
Inductive outcome := Fine (s : sender) | Breach | PeerFault | BadLog.
Definition one_item s x : outcome :=
  match x with
  | Opens i =>
      if Nat.eqb i 0 || existsb (Nat.eqb i) (used s) then BadLog
      else Fine (Sender (i :: sending s) (i :: used s) (put (window s) i (setting s)) (setting s)
             (fun j => if Nat.eqb j i then false else mark s j))
  | Ends i => Fine (Sender (without i (sending s)) (used s) (window s) (setting s) (mark s))
  | Frame w h pl =>
      if closes w h
      then Fine (Sender (without (Z.to_nat (sid h)) (sending s)) (used s)
                   (window s) (setting s) (mark s))
      else match observed w h pl with
      | [Increase i n as e] =>
          if spoils (window s) (sending s) e
          then Fine (Sender (without i (sending s)) (used s) (window s) (setting s) (mark s))
          else match audit (sending s) (window s) (setting s) (mark s)
                       (filter (relevant (sending s)) [e]) with
               | Some (v,new,n) => Fine (Sender (sending s) (used s) v new n)
               | None => PeerFault end
      | es =>
          match audit (sending s) (window s) (setting s) (mark s) es with
          | Some (v,new,n) =>
              Fine (Sender (match es with
                            | [e] => match finishes e with Some i => without i (sending s)
                                                          | None => sending s end
                            | _ => sending s end) (used s) v new n)
          | None => match w with Out => Breach | In_ => PeerFault end end
      end
  end.
Fixpoint run s l :=
  match l with
  | [] => Fine s
  | x :: rest => match one_item s x with Fine u => run u rest | o => o end
  end.

(** The default judgement. A connection error caused by the peer ends
    the log without blame, and nothing after it is judged. The starting
    mark must agree with the windows; at zero the caller supplies the
    true history, or starts from [fresh]. *)
Definition sender_complies s l := sane s /\ run s l <> Breach /\ run s l <> BadLog.

(** Blame falls on the side that sent the frame. *)
Theorem received_blameless s h pl : one_item s (Frame In_ h pl) <> Breach.
Proof.
  cbn [one_item]. destruct (closes _ _); [discriminate|].
  destruct (observed _ _ _) as [|[] [|]]; try destruct (spoils _ _ _); try discriminate;
    destruct (audit _ _ _ _ _) as [[[? ?] ?]|]; discriminate.
Qed.
Theorem sent_own_fault s h pl : one_item s (Frame Out h pl) <> PeerFault.
Proof.
  cbn [one_item observed]. destruct (closes _ _); [discriminate|].
  destruct (kind h =? 0); destruct (audit _ _ _ _ _) as [[[? ?] ?]|]; discriminate.
Qed.

Theorem run_app a : forall s b,
  run s (a ++ b) = match run s a with Fine u => run u b | o => o end.
Proof.
  induction a as [|x a IH]; intros s b; [reflexivity|]. cbn [app run].
  destruct (one_item s x); auto.
Qed.

Lemma sent_item s h pl : kind h = 0 ->
  one_item s (Frame Out h pl) <> Breach ->
  mark s (Z.to_nat (sid h)) = false /\ In (Z.to_nat (sid h)) (sending s) /\
  exists u, one_item s (Frame Out h pl) = Fine u /\
    sent (window s) (Z.to_nat (sid h)) pl (flag h 0) (window u).
Proof.
  intros K N. unfold one_item, closes in *. cbn [observed] in *. rewrite K in *.
  cbn [Z.eqb orb andb] in *.
  destruct (audit _ _ _ _ _) as [[[v new] n]|] eqn:A; [|contradiction].
  apply audit_iff in A. inversion A as [|? u mid ? ? ? ? P S R]; subst.
  inversion R; subst. inversion S; subst.
  match goal with H : Datatypes.S _ = _ |- _ => rewrite H in * end.
  split; [exact P|]. split; [assumption|]. eexists. split; [reflexivity|]. assumption.
Qed.
(** Every DATA frame before a connection error finds its stream open,
    unmarked and within both windows, wherever a debt began. *)
Theorem complying_data s a h pl b u :
  sender_complies s (a ++ Frame Out h pl :: b) -> kind h = 0 -> run s a = Fine u ->
  mark u (Z.to_nat (sid h)) = false /\ In (Z.to_nat (sid h)) (sending u) /\
  exists v, sent (window u) (Z.to_nat (sid h)) pl (flag h 0) v.
Proof.
  intros [_ [N _]] K A. rewrite run_app, A in N. cbn [run] in N.
  destruct (sent_item u h pl K) as (M & I & x & _ & S).
  - intros B. rewrite B in N. contradiction.
  - eauto.
Qed.

Lemma audit_agrees live w old m es v new n :
  agrees m w -> 0 <= old -> audit live w old m es = Some (v,new,n) ->
  agrees n v /\ 0 <= new.
Proof.
  intros A O E. apply audit_iff in E. split; [eapply strict_agrees; eassumption|].
  clear A. induction E as [|w old m e u mid rest v new n P S R IH]; [exact O|].
  apply IH. destruct S; lia.
Qed.
Lemma without_incl i l k : incl l k -> incl (without i l) k.
Proof. intros I j J. apply filter_In in J as [J _]. now apply I. Qed.
Lemma item_sane s x u : sane s -> one_item s x = Fine u -> sane u.
Proof.
  intros (A & O & U). pose proof (fun i => without_incl i _ _ U) as W. destruct x as [i|i|w h pl]; cbn [one_item].
  - destruct (_ || _); [discriminate|]. injection 1 as <-. split; [|split; [exact O|]].
    + intros j. cbn [mark window put credit].
      destruct (Nat.eqb j i); [split; [lia|reflexivity]|apply A].
    + intros j J. cbn [sending used] in *. destruct J as [J|J]; [now left|right; now apply U].
  - injection 1 as <-. repeat split; try apply A; auto; apply W.
  - destruct (closes w h); [injection 1 as <-; repeat split; try apply A; auto; apply W|].
    assert (G : forall es f, incl (f es) (used s) ->
      match audit (sending s) (window s) (setting s) (mark s) es with
      | Some (v,new,n) => Fine (Sender (f es) (used s) v new n)
      | None => match w with Out => Breach | In_ => PeerFault end end = Fine u -> sane u).
    { intros es f F. destruct (audit _ _ _ _ _) as [[[v new] n]|] eqn:E.
      - injection 1 as <-. destruct (audit_agrees _ _ _ _ _ _ _ _ A O E) as [B N].
        split; [exact B|]. split; [exact N|]. auto.
      - destruct w; discriminate. }
    destruct (observed w h pl) as [|[i n|z|i q fin] [|e' es]].
    + now apply (G [] (fun _ => sending s)).
    + destruct (spoils _ _ _); [injection 1 as <-; repeat split; try apply A; auto; apply W|].
      destruct (audit _ _ _ _ _) as [[[v new] k]|] eqn:E; [|discriminate].
      injection 1 as <-. destruct (audit_agrees _ _ _ _ _ _ _ _ A O E) as [B N].
      split; [exact B|]. split; [exact N|]. auto.
    + now apply (G _ (fun _ => sending s)).
    + now apply (G _ (fun _ => sending s)).
    + now apply (G _ (fun _ => sending s)).
    + apply (G _ (fun _ => match finishes (Payload i q fin) with
                          | Some i => without i (sending s) | None => sending s end)).
      destruct fin; cbn [finishes]; auto.
    + now apply (G _ (fun _ => sending s)).
Qed.
Theorem run_sane l : forall s u, sane s -> run s l = Fine u -> sane u.
Proof.
  induction l as [|x l IH]; intros s u S; cbn [run]; [intros E; now injection E as <-|].
  destruct (one_item s x) as [t| | |] eqn:E; try discriminate. apply IH.
  eapply item_sane; eassumption.
Qed.
(** So a stream in debt sends nothing: whatever came before, at a
    negative window the next frame cannot be DATA of that stream. *)
Corollary negative_silent s a h pl b u :
  sender_complies s (a ++ Frame Out h pl :: b) -> kind h = 0 -> run s a = Fine u ->
  0 <= credit (window u) (Z.to_nat (sid h)).
Proof.
  intros C K A. destruct (complying_data _ _ _ _ _ _ C K A) as [M _].
  destruct (run_sane _ _ _ (proj1 C) A) as [G _].
  destruct (Z_lt_dec (credit (window u) (Z.to_nat (sid h))) 0) as [L|L]; [|lia].
  apply G in L. congruence.
Qed.

(** One item keeps the mark of a stream, unless the stream is opened
    anew or a positive balance was passed. *)
Definition repaid i s x :=
  exists w h pl c, x = Frame w h pl /\
    In c (balances_of i (window s) (setting s)
            (filter (relevant (sending s)) (observed w h pl))) /\ 0 < c.
Lemma audit_kept i live w old m es v new n :
  audit live w old m es = Some (v,new,n) -> m i = true ->
  n i = true \/ exists c, In c (balances_of i w old es) /\ 0 < c.
Proof.
  intros E M. apply audit_iff in E.
  destruct (Exists_dec (fun c => 0 < c) (balances_of i w old es) (fun c => Z_lt_dec 0 c)) as [X|X].
  - right. apply Exists_exists in X as (c & I & L). eauto.
  - left. rewrite (mark_history _ _ _ _ _ _ _ _ i E), M. apply mark_iff. left.
    split; [reflexivity|]. apply Forall_forall. intros c I.
    destruct (Z_lt_dec 0 c); [exfalso; apply X, Exists_exists; eauto|lia].
Qed.
Lemma item_kept i s x u :
  one_item s x = Fine u -> mark s i = true -> x <> Opens i ->
  mark u i = true \/ repaid i s x.
Proof.
  intros E M N. destruct x as [j|j|w h pl]; cbn [one_item] in E.
  - destruct (_ || _); [discriminate|]. injection E as <-. left. cbn [mark].
    destruct (Nat.eqb i j) eqn:K; [apply Nat.eqb_eq in K; congruence|exact M].
  - injection E as <-. now left.
  - destruct (closes w h); [injection E as <-; now left|].
    assert (G : forall es f, filter (relevant (sending s)) (observed w h pl) = es ->
      match audit (sending s) (window s) (setting s) (mark s) es with
      | Some (v,new,n) => Fine (Sender f (used s) v new n)
      | None => match w with Out => Breach | In_ => PeerFault end end = Fine u ->
      mark u i = true \/ repaid i s (Frame w h pl)).
    { intros es f Q.
      destruct (audit (sending s) (window s) (setting s) (mark s) es) as [[[v new] n]|] eqn:A.
      - intros X. assert (X' : Sender f (used s) v new n = u) by congruence. subst u.
        destruct (audit_kept i _ _ _ _ _ _ _ _ A M) as [K|(c & I & L)];
          [now left|right]. exists w,h,pl,c. rewrite Q. auto.
      - destruct w; discriminate. }
    assert (F : forall e es, observed w h pl = e :: es -> (forall j n, e <> Increase j n) \/ es <> [] ->
      filter (relevant (sending s)) (e :: es) = e :: es).
    { clear. intros e es Q D.
      assert (T : Forall (fun e => forall j n, e <> Increase j n) (e :: es)).
      { unfold observed in Q. destruct w.
        - destruct (kind h =? 0); [|discriminate]. injection Q as <- <-.
          repeat constructor. discriminate.
        - destruct (kind h =? 8).
          + destruct pl as [|a [|b [|c [|d [|]]]]]; try discriminate.
            injection Q as <- <-. destruct D as [D|D]; [|contradiction].
            exfalso. eapply D. reflexivity.
          + destruct (_ && _); [|discriminate]. destruct (parameters pl) as [ps|]; [|discriminate].
            rewrite <- Q. clear. induction ps as [|p ps IH]; [constructor|]. cbn [flat_map].
            destruct (fst p =? 4); [constructor; [discriminate|exact IH]|exact IH]. }
      clear D Q. induction T as [|x xs X _ IH]; [reflexivity|]. cbn [filter].
      destruct x; cbn [relevant]; [exfalso; eapply X; reflexivity| |]; now rewrite IH. }
    destruct (observed w h pl) as [|[j n|z|j q fin] [|e' es]] eqn:O.
    + eapply (G []); [reflexivity|exact E].
    + destruct (spoils _ _ _); [injection E as <-; now left|].
      destruct (audit _ _ _ _ _) as [[[v new] k]|] eqn:A; [|discriminate].
      injection E as <-. destruct (audit_kept i _ _ _ _ _ _ _ _ A M) as [K|(c & I & L)];
        [now left|right]. exists w,h,pl,c. rewrite O. auto.
    + eapply G; [apply (F _ _ eq_refl); right; discriminate|exact E].
    + eapply G; [apply (F _ _ eq_refl); left; discriminate|exact E].
    + eapply G; [apply (F _ _ eq_refl); left; discriminate|exact E].
    + eapply G; [apply (F _ _ eq_refl); left; discriminate|exact E].
    + eapply G; [apply (F _ _ eq_refl); left; discriminate|exact E].
Qed.
(** Once in debt, a stream keeps the mark until some item repays it. *)
Theorem run_kept i l : forall s u,
  run s l = Fine u -> mark s i = true -> ~ In (Opens i) l ->
  mark u i = true \/
  exists a x b t, l = a ++ x :: b /\ run s a = Fine t /\ repaid i t x.
Proof.
  induction l as [|x l IH]; intros s u; cbn [run].
  - intros E M _. injection E as <-. now left.
  - destruct (one_item s x) as [t| | |] eqn:E; try discriminate. intros R M N.
    destruct (item_kept i s x t E M) as [K|K].
    + intros ->. apply N. now left.
    + destruct (IH t u R K) as [Q|(a & y & b & z & -> & A & B)].
      * intros I. apply N. now right.
      * now left.
      * right. exists (x::a),y,b,z. split; [reflexivity|].
        split; [cbn [run]; now rewrite E|exact B].
    + right. exists [],x,l,s. auto.
Qed.

(** ** The three zeros, and repayment

    Stream 1 with 2 octets of credit and an initial window of 5, i.e.
    after 3 octets were sent. *)
Definition two := Windows 100 (fun i => if Nat.eqb i 1 then 2 else 5).
Definition verdict es := match audit [1%nat;3%nat] two 5 clear es with Some _ => true | None => false end.
Definition finish := Payload 1 [] true.

(** Zero without a debt: the empty final frame may go. *)
Example zero_never_owed :
  verdict [Payload 1 [x00;x00] false; finish] = true /\ verdict [Resize 3; finish] = true.
Proof. split; reflexivity. Qed.
(** Zero after a debt: it may not, under any interleaving with the
    connection, the other stream and a second SETTINGS change. *)
Example zero_after_debt :
  verdict [Resize 0; Increase 1 3; finish] = false /\
  verdict [Resize 0; Increase 0 9; Payload 3 [] true; Increase 1 1; Resize 2; finish] = false /\
  verdict [Resize 0; Resize 3; finish] = false.
Proof. repeat split. Qed.
(** Positive after a debt: ordinary sending resumes, and a later zero
    is again a zero without a debt. *)
Example positive_after_debt :
  verdict [Resize 0; Increase 1 4; Payload 1 [x00] false; finish] = true.
Proof. reflexivity. Qed.
(** A second debt counts anew. *)
Example owed_again :
  verdict [Resize 0; Increase 1 4; Resize 0; Resize 0; Increase 1 1; Resize 1; Resize 0;
           finish] = true /\
  verdict [Resize 0; Increase 1 4; Payload 1 [x00] false; Resize 0; finish] = true /\
  verdict [Resize 2; Increase 1 2; Resize 1; Resize 0; Increase 1 1; finish] = false.
Proof. repeat split. Qed.

(** The permissive history accepts what the strict one refuses. *)
Example readings_differ :
  (exists v, history [1%nat;3%nat] two 5 [Resize 0; Increase 1 3; finish] v 0) /\
  ~ acceptable [1%nat;3%nat] two 5 clear [Resize 0; Increase 1 3; finish].
Proof.
  split; [|now apply rejected].
  eexists. econstructor; [apply (stepb_iff _ _ _ _ _ _); split; reflexivity|].
  econstructor; [apply (stepb_iff _ _ _ _ _ _); split; reflexivity|].
  econstructor; [apply (stepb_iff _ _ _ _ _ _); split; reflexivity|constructor].
Qed.

(** SETTINGS values take effect one after the other (§6.5.3), so an
    intermediate value of the same frame can start or end a debt.
    SETTINGS can also repay a debt that SETTINGS made. The peer sees the
    same positive window and has nothing to return credit for, so
    insisting on a WINDOW_UPDATE could stall the stream for good. A
    sender that still waits complies as well. *)
Example settings_repay :
  verdict [Resize 0; Resize 5; Payload 1 [x00;x00] true] = true.
Proof. reflexivity. Qed.

(** The same on the wire: SETTINGS (initial window 0), WINDOW_UPDATE
    of 3 and of 1 on stream 1, and an empty DATA frame with END_STREAM. *)
Definition begun := Sender [1%nat;3%nat] [1%nat;3%nat] two 5 clear.
Definition settings_zero := Frame In_ (Header 6 4 0 0) [x00;x04;x00;x00;x00;x00].
Definition give i n := Frame In_ (Header 4 8 0 i) [x00;x00;x00;n].
Definition last_data i := Frame Out (Header 0 0 1 i) [].
Definition breach l := match run begun l with Breach | BadLog => true | _ => false end.
Lemma begun_sane : sane begun.
Proof.
  split; [|split; [cbn; lia|apply incl_refl]]. intros i. cbn. destruct i as [|[|i]]; cbn; split; (lia || reflexivity).
Qed.
Example on_the_wire :
  ~ sender_complies begun [settings_zero; give 1 x03; last_data 1] /\
  sender_complies begun [settings_zero; give 1 x03; give 1 x01; last_data 1].
Proof.
  split; [intros [_ [N _]]; apply N; reflexivity|].
  split; [exact begun_sane|]. split; discriminate.
Qed.
(** Late updates on an ended stream, and a zero update, do not touch the
    other stream. DATA after END_STREAM is refused. A stream opened
    during the debt of another owes nothing. *)
Example lifecycle :
  breach [last_data 1; give 1 x07; last_data 3] = false /\
  breach [give 1 x00; last_data 3] = false /\
  breach [last_data 1; last_data 1] = true /\
  breach [settings_zero; Opens 5; last_data 5] = false /\
  breach [settings_zero; Opens 5; last_data 1] = true /\
  breach [settings_zero; Ends 1; Opens 1; last_data 1] = true /\
  breach [Frame In_ (Header 4 3 0 1) [x00;x00;x00;x08]; last_data 1] = true /\
  breach [Frame Out (Header 0 1 5 1) []; last_data 1] = true /\
  breach [Opens 2; give 2 x05; Frame Out (Header 5 0 1 2) [x00;x00;x00;x00;x00]] = false.
Proof. repeat split. Qed.
