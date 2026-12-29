(** * SD-2.0-X: one HTTP/2 connection on which each end reads for itself
      (SD2-F46)

    [TRVia2.conn2_core] is of executions in which the reader has every
    frame as its peer meant it, so nothing could be out of step there.
    Here are two lists of frames each way, those written and those read,
    each with the octets it is in, its stream and what it is; nothing says
    that they are alike.  [TRFreeRun] takes them from [HFXH2Free.IRun].

    - [mess_of]: the messages on one stream, by one end.  Between its
      frames there may be frames of other streams;
    - [Free2]: the facts.  A line is one way of one stream as its writer
      has it.  A reader that takes octets of it for a message on another
      stream has made its claim there, by the name of the other;
    - [deeds2]: the deeds of [TRDesync], read off the same lists;
    - [two_exact]: a breach of the core is a desync and a desync a breach,
      for any lists of frames in the order of their octets.  Neither end is
      taken to go by the protocol;
    - [two_core]: so the core holds exactly where there is no desync;
    - [two_same]: it does where the frames read are the first of those
      written, and each response is made for the request on its stream.

    Where frames are cut is on no line: a reader may have two frames for
    one, and the same messages.  Octets that a writer has in no message
    are on no line either (SD2-F54). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRBreach.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Messages among the frames of one way of a connection *)
(** A frame of a message on a stream, whether it is an interim response and
    whether it ends the stream; or the reset of a stream. *)
Inductive kind := KMsg (interim fin : bool) | KRst.
Definition frame := (nat * nat * nat * kind)%type.   (* the octets it is in, its stream, what it is *)
Definition frm := (nat * nat * kind)%type.
Definition own (i : nat) (l : list frame) : list frm := flat_map (fun x => let '(a, z, j, k) := x in if j =? i then [(a, z, k)] else []) l.
Record mess := Mess { m_a : nat; m_z : nat; m_last : bool; m_ext : extent; m_fr : list (nat * nat) }.
Fixpoint close (r : list frm) (z : nat) : nat * extent * list (nat * nat) := match r with
  | [] => (z, Open_, [])
  | (_, _, KRst) :: _ => (z, Cut, [])
  | (a, y, KMsg _ f) :: r => if f then (y, Over, [(a, y)]) else let '(x, e, fr) := close r y in (x, e, (a, y) :: fr) end.
(** A request is one message; of a response the interim ones are each one.
    What is after the end or the reset of a stream is none. *)
Fixpoint mess_of (up : bool) (r : list frm) : list mess := match r with
  | [] | (_, _, KRst) :: _ => []
  | (a, z, KMsg im f) :: r => if negb up && im then Mess a z false Over [(a, z)] :: mess_of up r
      else let '(y, e, fr) := if f then (z, Over, []) else close r z in [Mess a y true e ((a, z) :: fr)] end.

Inductive Row : nat -> list frm -> Prop :=
| Row_nil b : Row b []
| Row_cons b a z k l : b <= a -> a < z -> Row z l -> Row b ((a, z, k) :: l).
Lemma row_less b b' l : b' <= b -> Row b l -> Row b' l.
Proof. intros L R. inversion R; subst; constructor; auto; lia. Qed.
Lemma close_in r : forall z y e fr, Row z r -> close r z = (y, e, fr) -> z <= y /\ forall a b, In (a, b) fr -> z <= a /\ a < b /\ b <= y.
Proof.
  induction r as [|[[a z0] k] r IH]; intros z y e fr R E; cbn in E; [injection E as <- <- <-; split; [lia|intros ? ? []]|]. inversion R as [|? ? ? ? ? L1 L2 R']; subst. destruct k as [im f|]; [|injection E as <- <- <-; split; [lia|intros ? ? []]].
  destruct f; [injection E as <- <- <-; split; [lia|]; intros ? ? [[= <- <-]|[]]; lia|]. destruct (close r z0) as [[x e'] fr'] eqn:C. injection E as <- <- <-. destruct (IH _ _ _ _ R' C) as [L3 H]. split; [lia|]. intros a1 b1 [[= <- <-]|I]; [lia|]. specialize (H _ _ I). lia.
Qed.
Definition Fits (m : mess) : Prop := m_a m < m_z m /\ (forall a b, In (a, b) (m_fr m) -> m_a m <= a /\ a < b /\ b <= m_z m) /\ exists b, In (m_a m, b) (m_fr m).
Lemma mess_fits up r : forall b m, Row b r -> In m (mess_of up r) -> b <= m_a m /\ Fits m.
Proof.
  induction r as [|[[a z] k] r IH]; intros b m R I; [destruct I|]. inversion R as [|? ? ? ? ? L1 L2 R']; subst. destruct k as [im f|]; [|destruct I]. cbn [mess_of] in I. destruct (negb up && im).
  - destruct I as [<-|I].
    + unfold Fits. cbn. split; [lia|]. split; [lia|]. split; [|exists z; auto]. intros ? ? [[= <- <-]|[]]. lia.
    + destruct (IH _ _ R' I) as [L F]. split; [lia|exact F].
  - destruct (if f then (z, Over, []) else close r z) as [[y e] fr] eqn:C. destruct I as [<-|[]]. unfold Fits. cbn. assert (H : z <= y /\ forall a b, In (a, b) fr -> z <= a /\ a < b /\ b <= y) by (destruct f; [injection C as <- <- <-; split; [lia|intros ? ? []]|exact (close_in _ _ _ _ _ R' C)]).
    destruct H as [L3 H]. split; [lia|]. split; [lia|]. split; [|exists z; auto]. intros a1 b1 [[= <- <-]|I]; [lia|]. specialize (H _ _ I). lia.
Qed.
Lemma mess_order up r : forall b k k' m m', Row b r -> nth_error (mess_of up r) k = Some m -> nth_error (mess_of up r) k' = Some m' -> k < k' -> m_z m <= m_a m' /\ m_last m = false.
Proof.
  induction r as [|[[a z] kd] r IH]; intros b k k' m m' R N N' L; [destruct k; discriminate N|]. inversion R as [|? ? ? ? ? L1 L2 R']; subst. destruct kd as [im f|]; [|destruct k; discriminate N]. cbn [mess_of] in *. destruct (negb up && im).
  - destruct k' as [|k']; [lia|]. destruct k as [|k]; [|exact (IH _ _ _ _ _ R' N N' ltac:(lia))]. injection N as <-. cbn in *. split; [|reflexivity]. exact (proj1 (mess_fits _ _ _ _ R' (nth_error_In _ _ N'))).
  - destruct (if f then _ else _) as [[y e] fr]. destruct k' as [|[|k']]; [lia|discriminate N'|discriminate N'].
Qed.
(** What was there earlier is still there, and may have grown. *)
Definition Grown (m m' : mess) : Prop := m_a m' = m_a m /\ m_last m' = m_last m /\ m_z m <= m_z m' /\ incl (m_fr m) (m_fr m') /\ (m_ext m <> Open_ -> m' = m).
Lemma close_more v w : forall z y e fr, Row z (v ++ w) -> close v z = (y, e, fr) -> exists y' e' fr', close (v ++ w) z = (y', e', fr') /\ y <= y' /\ incl fr fr' /\ (e <> Open_ -> (y', e', fr') = (y, e, fr)).
Proof.
  induction v as [|[[a z0] k] v IH]; intros z y e fr R E; cbn [app close] in *.
  - injection E as <- <- <-. destruct (close w z) as [[y e] fr] eqn:C. exists y, e, fr. destruct (close_in _ _ _ _ _ R C) as [L _]. split; [reflexivity|]. split; [exact L|]. split; [intros ? []|]. intros N. now destruct N.
  - destruct k as [im f|]; [|injection E as <- <- <-; eexists _, _, _; split; [reflexivity|]; split; [lia|]; split; [intros ? []|reflexivity]]. inversion R as [|? ? ? ? ? L1 L2 R']; subst.
    destruct f; [injection E as <- <- <-; eexists _, _, _; split; [reflexivity|]; split; [lia|]; split; [apply incl_refl|reflexivity]|]. destruct (close v z0) as [[x e0] fr0] eqn:C. injection E as <- <- <-. destruct (IH _ _ _ _ R' C) as (y' & e' & fr' & -> & L & I & O).
    eexists _, _, _. split; [reflexivity|]. split; [exact L|]. split; [intros q [<-|J]; [now left|right; exact (I _ J)]|]. intros N. specialize (O N). now injection O as -> -> ->.
Qed.
Lemma mess_more up v w : forall b k m, Row b (v ++ w) -> nth_error (mess_of up v) k = Some m -> exists m', nth_error (mess_of up (v ++ w)) k = Some m' /\ Grown m m'.
Proof.
  induction v as [|[[a z] kd] v IH]; intros b k m R N; [destruct k; discriminate N|]. inversion R as [|? ? ? ? ? L1 L2 R']; subst. destruct kd as [im f|]; [|destruct k; discriminate N]. cbn [app mess_of] in *. destruct (negb up && im).
  - destruct k as [|k]; [|exact (IH _ _ _ R' N)]. injection N as <-. eexists. split; [reflexivity|]. unfold Grown. cbn. repeat split; auto. apply incl_refl.
  - destruct (if f then (z, Over, []) else close v z) as [[y e] fr] eqn:C. destruct k as [|k]; [|destruct k; discriminate N]. injection N as <-.
    assert (H : exists y' e' fr', (if f then (z, Over, []) else close (v ++ w) z) = (y', e', fr') /\ y <= y' /\ incl fr fr' /\ (e <> Open_ -> (y', e', fr') = (y, e, fr))) by (destruct f; [injection C as <- <- <-; eexists _, _, _; split; [reflexivity|]; split; [lia|]; split; [apply incl_refl|reflexivity]|exact (close_more _ _ _ _ _ _ R' C)]).
    destruct H as (y' & e' & fr' & -> & L & I & O). eexists. split; [reflexivity|]. unfold Grown. cbn. repeat split; auto; [intros q [<-|J]; [now left|right; exact (I _ J)]|]. intros Nx. specialize (O Nx). now injection O as -> -> ->.
Qed.
Lemma own_app i l l' : own i (l ++ l') = own i l ++ own i l'. Proof. apply flat_map_app. Qed.
Lemma own_firstn i n l : own i l = own i (firstn n l) ++ own i (skipn n l). Proof. rewrite <- own_app. now rewrite firstn_skipn. Qed.

(** They share an octet. *)
Definition Shares (p : nat) (m m' : mess) : Prop := exists a b a' b', In (a, b) (m_fr m) /\ In (a', b') (m_fr m') /\ a <= p < b /\ a' <= p < b'.
Definition Touch (m m' : mess) : Prop := exists p, Shares p m m'.
Lemma shares_in p m m' : Fits m -> Fits m' -> Shares p m m' -> m_a m <= p < m_z m /\ m_a m' <= p < m_z m'.
Proof. intros (_ & F & _) (_ & F' & _) (a & b & a' & b' & I & I' & L & L'). specialize (F _ _ I). specialize (F' _ _ I'). lia. Qed.

(** ** Of frames in one order *)
(** The whole of a way, stream by stream or not: where frames are. *)
Inductive Rows : nat -> list frame -> Prop :=
| Rows_nil b : Rows b []
| Rows_cons b a z i k l : b <= a -> a < z -> Rows z l -> Rows b ((a, z, i, k) :: l).
Lemma rows_less b b' l : b' <= b -> Rows b l -> Rows b' l.
Proof. intros L R. inversion R; subst; constructor; auto; lia. Qed.
Lemma rows_own i l : forall b, Rows b l -> Row b (own i l).
Proof.
  induction l as [|[[[a z] j] k] l IH]; intros b R; [constructor|]. inversion R as [|? ? ? ? ? ? L1 L2 R']; subst. unfold own. cbn [flat_map]. fold (own i l). destruct (j =? i); cbn [app]; [constructor; auto|]. apply (row_less z); [lia|auto].
Qed.
Lemma rows_low l : forall b a z i k, Rows b l -> In (a, z, i, k) l -> b <= a /\ a < z.
Proof.
  induction l as [|[[[a0 z0] j] k0] l IH]; intros b a z i k R I; [destruct I|]. inversion R as [|? ? ? ? ? ? L1 L2 R']; subst. destruct I as [I|I]; [injection I as -> -> _ _; lia|]. destruct (IH _ _ _ _ _ R' I). lia.
Qed.
(** An octet is in one frame. *)
Lemma rows_one l : forall b a z i k a' z' i' k' p, Rows b l -> In (a, z, i, k) l -> In (a', z', i', k') l -> a <= p < z -> a' <= p < z' -> i = i' /\ a = a'.
Proof.
  induction l as [|[[[a0 z0] j] k0] l IH]; intros b a z i k a' z' i' k' p R I I' L L'; [destruct I|]. inversion R as [|? ? ? ? ? ? L1 L2 R']; subst. destruct I as [I|I], I' as [I'|I'].
  - injection I as -> -> -> _. injection I' as -> _ -> _. auto.
  - injection I as -> -> -> _. destruct (rows_low _ _ _ _ _ _ R' I'). lia.
  - injection I' as -> -> -> _. destruct (rows_low _ _ _ _ _ _ R' I). lia.
  - exact (IH _ _ _ _ _ _ _ _ _ _ R' I I' L L').
Qed.
Lemma own_in i l a z k : In (a, z, k) (own i l) <-> In (a, z, i, k) l.
Proof.
  unfold own. rewrite in_flat_map. split.
  - intros ([[[a0 z0] j] k0] & I & H). destruct (Nat.eqb_spec j i) as [->|N]; [|destruct H]. destruct H as [H|[]]. injection H as -> -> ->. exact I.
  - intros I. exists (a, z, i, k). split; [exact I|]. rewrite Nat.eqb_refl. now left.
Qed.
Lemma rows_firstn n l : forall b, Rows b l -> Rows b (firstn n l).
Proof. revert l. induction n as [|n IH]; intros l b R; [constructor|]. destruct R; cbn [firstn]; constructor; auto. Qed.
Lemma firstn_in {A} n (l : list A) x : In x (firstn n l) -> In x l.
Proof. intros I. rewrite <- (firstn_skipn n l). apply in_or_app. now left. Qed.
Lemma firstn_plus {A} n k (l : list A) : firstn (n + k) l = firstn n l ++ firstn k (skipn n l).
Proof. revert l. induction n as [|n IH]; intros l; [reflexivity|]. destruct l as [|x l]; [cbn; now rewrite firstn_nil|]. cbn. now rewrite IH. Qed.
(** Its first frame is one of the stream's. *)
Lemma close_frames r : forall z y e fr, close r z = (y, e, fr) -> forall a b, In (a, b) fr -> exists k, In (a, b, k) r.
Proof.
  induction r as [|[[a0 z0] k] r IH]; intros z y e fr E a b I; cbn in E; [injection E as <- <- <-; destruct I|]. destruct k as [im f|]; [|injection E as <- <- <-; destruct I]. destruct f; [injection E as <- <- <-; destruct I as [[= <- <-]|[]]; eexists; now left|].
  destruct (close r z0) as [[x e'] fr'] eqn:C. injection E as <- <- <-. destruct I as [[= <- <-]|I]; [eexists; now left|]. destruct (IH _ _ _ _ C _ _ I) as (k & J). exists k. now right.
Qed.
Lemma mess_frames up r : forall m, In m (mess_of up r) -> forall a b, In (a, b) (m_fr m) -> exists k, In (a, b, k) r.
Proof.
  induction r as [|[[a0 z] k] r IH]; intros m I a b J; [destruct I|]. destruct k as [im f|]; [|destruct I]. cbn [mess_of] in I. destruct (negb up && im).
  - destruct I as [<-|I]; [destruct J as [[= <- <-]|[]]; eexists; now left|]. destruct (IH _ I _ _ J) as (k & K). exists k. now right.
  - destruct (if f then (z, Over, []) else close r z) as [[y e] fr] eqn:C. destruct I as [<-|[]]. destruct J as [[= <- <-]|J]; [eexists; now left|]. destruct f; [injection C as <- <- <-; destruct J|]. destruct (close_frames _ _ _ _ _ C _ _ J) as (k & K). exists k. now right.
Qed.

(** *** One way: what of it had come about by then, of one stream *)
Section Way.
Variables (l : list frame) (b0 : nat).
Hypothesis Rs : Rows b0 l.
Variable up : bool.
Definition by_ n i : list mess := mess_of up (own i (firstn n l)).
Lemma by_row n i : Row b0 (own i (firstn n l)). Proof. apply rows_own, rows_firstn, Rs. Qed.
Lemma by_fits n i m : In m (by_ n i) -> Fits m. Proof. intros I. exact (proj2 (mess_fits _ _ _ _ (by_row n i) I)). Qed.
Lemma by_more n n' i k m : n <= n' -> nth_error (by_ n i) k = Some m -> exists m', nth_error (by_ n' i) k = Some m' /\ Grown m m'.
Proof.
  intros L N. unfold by_ in *. assert (E : firstn n' l = firstn n l ++ firstn (n' - n) (skipn n l)) by (replace n' with (n + (n' - n)) at 1 by lia; apply firstn_plus). pose proof (by_row n' i) as R. rewrite E, own_app in *. exact (mess_more _ _ _ _ _ _ R N).
Qed.
Lemma by_all n i k m : nth_error (by_ n i) k = Some m -> exists m', nth_error (by_ (len l) i) k = Some m' /\ Grown m m'.
Proof.
  intros N. destruct (Nat.le_gt_cases n (len l)) as [L|L]; [exact (by_more _ _ _ _ _ L N)|]. unfold by_ in *. rewrite firstn_all2 in N by lia. rewrite firstn_all. exists m. split; [exact N|]. repeat split; auto. apply incl_refl.
Qed.
(** Two that are there at two times, of one stream. *)
Lemma by_two n n' i m m' : In m (by_ n i) -> In m' (by_ n' i) -> (m_a m = m_a m' /\ (Grown m m' \/ Grown m' m)) \/ (m_z m <= m_a m' /\ m_last m = false) \/ (m_z m' <= m_a m /\ m_last m' = false).
Proof.
  intros I I'. apply In_nth_error in I as (k & N), I' as (k' & N'). destruct (Nat.lt_trichotomy k k') as [L|[->|L]].
  - right. left. destruct (by_all _ _ _ _ N) as (y & Y & G1 & G2 & G3 & _), (by_all _ _ _ _ N') as (y' & Y' & G1' & _). destruct (mess_order _ _ _ _ _ _ _ (by_row _ _) Y Y' L) as [O1 O2]. rewrite G2 in O2. split; [lia|exact O2].
  - left. destruct (Nat.le_ge_cases n n') as [L|L]; [destruct (by_more _ _ _ _ _ L N) as (y & Y & G)|destruct (by_more _ _ _ _ _ L N') as (y & Y & G)]; [rewrite N' in Y|rewrite N in Y]; injection Y as ->; (split; [|auto]); destruct G as (G & _); auto.
  - right. right. destruct (by_all _ _ _ _ N) as (y & Y & G1 & _), (by_all _ _ _ _ N') as (y' & Y' & G1' & G2' & G3' & _). destruct (mess_order _ _ _ _ _ _ _ (by_row _ _) Y' Y L) as [O1 O2]. rewrite G2' in O2. split; [lia|exact O2].
Qed.
(** An octet is of one stream. *)
Lemma by_stream2 n n' i i' m m' p a b a' b' : In m (by_ n i) -> In m' (by_ n' i') -> In (a, b) (m_fr m) -> In (a', b') (m_fr m') -> a <= p < b -> a' <= p < b' -> i = i'.
Proof.
  intros I I' J J' L L'. destruct (mess_frames _ _ _ I _ _ J) as (k & K), (mess_frames _ _ _ I' _ _ J') as (k' & K'). apply own_in, firstn_in in K, K'. exact (proj1 (rows_one _ _ _ _ _ _ _ _ _ _ _ Rs K K' L L')).
Qed.
End Way.
Lemma fits_start m : Fits m -> exists b, In (m_a m, b) (m_fr m) /\ m_a m < b.
Proof. intros (_ & F & b & I). exists b. split; [exact I|]. specialize (F _ _ I). lia. Qed.
Lemma shares_start m m' : Fits m -> Fits m' -> m_a m = m_a m' -> Shares (m_a m) m m'.
Proof. intros F F' E. destruct (fits_start _ F) as (b & I & L), (fits_start _ F') as (b' & I' & L'). exists (m_a m), b, (m_a m'), b'. repeat split; auto; lia. Qed.

(** ** Facts and deeds *)
(** A line is one way of one stream, as its writer has it, and places on
    it are octets of the connection.  A reader that takes octets of it for
    a message on another stream has said something of that line. *)
Definition line2f : Type := (nat * bool)%type.
Section Two.
(** The frames written and those read, each way: requests are [true]. *)
Variables W R : bool -> list frame.
(** Which request the server had when it began a response, or that it had none. *)
Variables (Made : nat * nat -> nat * nat -> Prop) (Unmade : nat * nat -> Prop).
Definition sent up i : list mess := by_ (W up) up (len (W up)) i.
Definition ext_w (e : extent) : ext := match e with Open_ => Part | Over => Whole | Cut => Broken end.
Definition over (e : extent) : bool := match e with Over => true | _ => false end.
Definition who2 (up reader : bool) (i : nat) : option nat := if Bool.eqb up reader then None else Some i.
Definition fate2 (l : bool) : fate := if l then Ends_ else Goes_on.
Inductive Free2 : @fact nat line2f -> Prop :=
| F_said up i n m : In m (by_ (W up) up n i) -> Free2 (Says (Claim (who2 up false i) (i, up) (m_a m) (m_z m) (ext_w (m_ext m)) (m_last m)))
| F_read up j i n m m' : In m (by_ (R up) up n j) -> In m' (sent up i) -> Touch m m' -> Free2 (Says (Claim (who2 up true j) (i, up) (m_a m) (m_z m) (if over (m_ext m) then Whole else Part) (m_last m)))
| F_for i m j a : In m (sent false i) -> Made (i, m_a m) (j, a) -> Free2 (Answers ((i, false), m_a m) ((j, true), a))
| F_none i m : In m (sent false i) -> Unmade (i, m_a m) -> Free2 (Stray ((i, false), m_a m)).
Inductive deeds2 : deed line2f -> Prop :=
| G_put up i m : In m (sent up i) -> deeds2 (Put (i, up) (m_a m) (m_z m) (m_ext m))
| G_then_w up i m : In m (sent up i) -> deeds2 (Then_ false ((i, up), m_a m) (fate2 (m_last m)))
| G_asked i m : In m (sent true i) -> deeds2 (Asked ((i, true), m_a m) i)
| G_made i m j a : In m (sent false i) -> Made (i, m_a m) (j, a) -> deeds2 (Made_at ((i, false), m_a m) ((j, true), a))
| G_unmade i m : In m (sent false i) -> Unmade (i, m_a m) -> deeds2 (Made_unasked ((i, false), m_a m))
| G_got up j i n m m' : In m (by_ (R up) up n j) -> In m' (sent up i) -> Touch m m' -> deeds2 (Got (i, up) (m_a m) (m_z m) (over (m_ext m)))
| G_then_r up j i n m m' : In m (by_ (R up) up n j) -> In m' (sent up i) -> Touch m m' -> deeds2 (Then_ true ((i, up), m_a m) (fate2 (m_last m)))
| G_used j i n m m' p : In m (by_ (R false) false n j) -> In m' (sent false i) -> Shares p m m' -> deeds2 (Used ((i, false), p) j).

Hypothesis Wr : forall up, Rows 0 (W up).
Hypothesis Rr : forall up, Rows 0 (R up).
Lemma sent_fits up i m : In m (sent up i) -> Fits m. Proof. exact (by_fits _ _ (Wr up) _ _ _ _). Qed.
Lemma read_fits up n j m : In m (by_ (R up) up n j) -> Fits m. Proof. exact (by_fits _ _ (Rr up) _ _ _ _). Qed.
Lemma said_all up n i m : In m (by_ (W up) up n i) -> exists m', In m' (sent up i) /\ Grown m m'.
Proof. intros I. apply In_nth_error in I as (k & N). destruct (by_all _ _ (Wr up) _ _ _ _ _ N) as (m' & N' & G). exact (ex_intro _ m' (conj (nth_error_In _ _ N') G)). Qed.
(** Two that were written on one stream are apart. *)
Lemma sent_apart up i m m' : In m (sent up i) -> In m' (sent up i) -> Nat.max (m_a m) (m_a m') < Nat.min (m_z m) (m_z m') -> m = m'.
Proof.
  intros I I' M. pose proof I as J. pose proof I' as J'. apply In_nth_error in J as (k & N), J' as (k' & N'). destruct (Nat.lt_trichotomy k k') as [L|[->|L]]; [|congruence|].
  - destruct (mess_order _ _ _ _ _ _ _ (by_row _ _ (Wr up) _ _) N N' L). lia.
  - destruct (mess_order _ _ _ _ _ _ _ (by_row _ _ (Wr up) _ _) N' N L). lia.
Qed.
(** One put and one taken, that overlap: they are the same, or a desync. *)
Lemma put_or2 up i m a z v l : In m (sent up i) -> deeds2 (Got (i, up) a z v) -> deeds2 (Then_ true ((i, up), a) (fate2 l)) -> Nat.max (m_a m) a < Nat.min (m_z m) z ->
  (a = m_a m /\ l = m_last m /\ (m_ext m = Over -> z <= m_z m) /\ (v = true -> m_z m <= z /\ m_ext m <> Cut)) \/ Desync deeds2.
Proof.
  intros I G Th M. pose proof (G_put _ _ _ I) as P. destruct (Nat.lt_trichotomy a (m_a m)) as [Q|[Q|Q]]; [right; left; refine (DM_across _ _ _ _ _ _ _ _ P G _ _); lia| |right; left; refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]. subst a.
  destruct (Bool.bool_dec l (m_last m)) as [->|Q].
  2: { right. right. right. right. exists ((i, up), m_a m), (fate2 (m_last m)), (fate2 l). split; [exact (G_then_w _ _ _ I)|]. split; [exact Th|]. destruct l, (m_last m); try congruence; discriminate. }
  assert (A : (m_ext m = Over -> z <= m_z m) \/ Desync deeds2).
  { destruct (m_ext m) eqn:E; [left; discriminate| |left; discriminate]. destruct (Nat.le_gt_cases z (m_z m)) as [Q|Q]; [now left|right; left; refine (DM_long _ _ _ _ _ _ P G _); lia]. }
  assert (B : (v = true -> m_z m <= z /\ m_ext m <> Cut) \/ Desync deeds2).
  { destruct v; [|left; discriminate]. destruct (Nat.le_gt_cases (m_z m) z) as [Q|Q]; [|right; left; exact (DM_short _ _ _ _ _ _ P G Q)]. destruct (m_ext m) eqn:E; [left; intros _; split; [exact Q|discriminate]|left; intros _; split; [exact Q|discriminate]|right; left; refine (DM_cut _ _ _ _ _ P G _); lia]. }
  destruct A as [A|D]; [|now right]. destruct B as [B|D]; [|now right]. left. auto.
Qed.
Lemma grown_meets m m' (x y : nat) : Fits m -> Grown m m' -> Nat.max (m_a m) x < Nat.min (m_z m) y -> Nat.max (m_a m') x < Nat.min (m_z m') y.
Proof. intros _ (E & _ & L & _). lia. Qed.
Lemma ext_whole e : ext_w e = Whole -> e = Over. Proof. destruct e; auto; discriminate. Qed.
Lemma ext_cut e : ext_w e = Broken -> e = Cut. Proof. destruct e; auto; discriminate. Qed.
Lemma got_not (b : bool) : (if b then Whole else Part) <> Broken. Proof. destruct b; discriminate. Qed.

(** *** Two claims on one line *)
Lemma wr_two up i i' n n' m m' : In m (by_ (W up) up n i) -> In m' (by_ (W up) up n' i') -> (i, up) = (i', up) -> Nat.max (m_a m) (m_a m') < Nat.min (m_z m) (m_z m') -> Agree (Claim (who2 up false i) (i, up) (m_a m) (m_z m) (ext_w (m_ext m)) (m_last m)) (Claim (who2 up false i') (i', up) (m_a m') (m_z m') (ext_w (m_ext m')) (m_last m')).
Proof.
  intros I I' [= <-] M. destruct (by_two _ _ (Wr up) _ _ _ _ _ _ I I') as [(E & G)|[(L & _)|(L & _)]]; [|lia|lia]. unfold Agree, Within. cbn [c_who c_from c_to c_ext c_last].
  assert (G' : m_last m = m_last m' /\ (m_ext m <> Open_ -> m_ext m' <> Open_ -> m_z m = m_z m' /\ m_ext m = m_ext m') /\ (m_ext m <> Open_ -> m_z m' <= m_z m) /\ (m_ext m' <> Open_ -> m_z m <= m_z m')).
  { destruct G as [(G1 & G2 & G3 & _ & G5)|(G1 & G2 & G3 & _ & G5)]; (split; [congruence|]); (split; [intros A B; first [rewrite (G5 A); now auto|rewrite (G5 B); now auto]|]); split; intros A; first [exact G3|rewrite (G5 A); lia]. }
  destruct G' as (Gl & Gb & Gz & Gz'). split; [congruence|]. split; [exact E|]. split; [exact Gl|]. split; intros Q; apply ext_whole in Q.
  - split; [apply Gz; congruence|]. intros B. apply ext_cut in B. destruct (Gb ltac:(congruence) ltac:(congruence)). congruence.
  - split; [apply Gz'; congruence|]. intros B. apply ext_cut in B. destruct (Gb ltac:(congruence) ltac:(congruence)). congruence.
Qed.
Definition Claim_w up i m : @claim nat line2f := Claim (who2 up false i) (i, up) (m_a m) (m_z m) (ext_w (m_ext m)) (m_last m).
Definition Claim_r up j i m : @claim nat line2f := Claim (who2 up true j) (i, up) (m_a m) (m_z m) (if over (m_ext m) then Whole else Part) (m_last m).
Lemma over_is e : (if over e then Whole else Part) = Whole -> e = Over. Proof. destruct e; auto; discriminate. Qed.
Lemma wr_two_r up i j n n' m0 m m' : In m0 (by_ (W up) up n i) -> In m (by_ (R up) up n' j) -> In m' (sent up i) -> Touch m m' -> Nat.max (m_a m0) (m_a m) < Nat.min (m_z m0) (m_z m) -> Agree (Claim_w up i m0) (Claim_r up j i m) \/ Desync deeds2.
Proof.
  intros I0 I I' T M. destruct (said_all _ _ _ _ I0) as (m1 & I1 & G). pose proof (grown_meets _ _ _ _ (by_fits _ _ (Wr up) _ _ _ _ I0) G M) as M1. destruct G as (G1 & G2 & G3 & _ & G5).
  destruct (put_or2 _ _ _ _ _ _ _ I1 (G_got _ _ _ _ _ _ I I' T) (G_then_r _ _ _ _ _ _ I I' T) ltac:(lia)) as [(E1 & E2 & A & B)|D]; [left|now right].
  unfold Agree, Within, Claim_w, Claim_r. cbn [c_who c_from c_to c_ext c_last]. split; [unfold who2; destruct up; cbn; intros x y X Y; discriminate|]. split; [lia|]. split; [congruence|]. split; intros Q.
  - apply ext_whole in Q. split; [|apply got_not]. pose proof (G5 ltac:(congruence)) as ->. exact (A Q).
  - apply over_is in Q. rewrite Q in B. destruct (B eq_refl) as [B1 B2]. split; [lia|]. intros C. apply ext_cut in C. pose proof (G5 ltac:(congruence)) as ->. exact (B2 C).
Qed.
Lemma got_two up i j j' n n' m m' x x' : In m (by_ (R up) up n j) -> In m' (by_ (R up) up n' j') -> In x (sent up i) -> In x' (sent up i) -> Touch m x -> Touch m' x' -> Nat.max (m_a m) (m_a m') < Nat.min (m_z m) (m_z m') -> Agree (Claim_r up j i m) (Claim_r up j' i m') \/ Desync deeds2.
Proof.
  intros I I' J J' T T' M. pose proof (read_fits _ _ _ _ I) as F. pose proof (read_fits _ _ _ _ I') as F'. pose proof (sent_fits _ _ _ J) as Fx. pose proof (sent_fits _ _ _ J') as Fx'.
  destruct T as (p & S), T' as (p' & S'). destruct (shares_in _ _ _ F Fx S) as [S1 S2], (shares_in _ _ _ F' Fx' S') as [S1' S2'].
  destruct (put_or2 _ _ _ _ _ _ _ J (G_got _ _ _ _ _ _ I J (ex_intro _ p S)) (G_then_r _ _ _ _ _ _ I J (ex_intro _ p S)) ltac:(lia)) as [(E1 & _)|D]; [|now right].
  destruct (put_or2 _ _ _ _ _ _ _ J' (G_got _ _ _ _ _ _ I' J' (ex_intro _ p' S')) (G_then_r _ _ _ _ _ _ I' J' (ex_intro _ p' S')) ltac:(lia)) as [(E2 & _)|D]; [|now right].
  destruct (Nat.lt_trichotomy (m_a m) (m_a m')) as [L|[E|L]].
  - right. left. refine (DM_across _ _ _ _ _ _ _ _ (G_put _ _ _ J') (G_got _ _ _ _ _ _ I J (ex_intro _ p S)) _ _); lia.
  - left. destruct (shares_start _ _ F F' E) as (a & b & a' & b' & Fa & Fb & La & Lb). pose proof (by_stream2 _ _ (Rr up) _ _ _ _ _ _ _ _ _ _ _ _ I I' Fa Fb La Lb) as <-.
    destruct (by_two _ _ (Rr up) _ _ _ _ _ _ I I') as [(_ & G)|[(L & _)|(L & _)]]; [|lia|lia]. unfold Agree, Within, Claim_r. cbn [c_who c_from c_to c_ext c_last]. split; [congruence|]. split; [exact E|].
    destruct G as [(G1 & G2 & G3 & _ & G5)|(G1 & G2 & G3 & _ & G5)]; (split; [congruence|]); split; intros Q; (split; [|apply got_not]); apply over_is in Q; first [exact G3|rewrite (G5 ltac:(congruence)); lia].
  - right. left. refine (DM_across _ _ _ _ _ _ _ _ (G_put _ _ _ J) (G_got _ _ _ _ _ _ I' J' (ex_intro _ p' S')) _ _); lia.
Qed.
Lemma says2 c : Free2 (Says c) -> (exists up i n m, c = Claim_w up i m /\ In m (by_ (W up) up n i)) \/ exists up j i n m m', c = Claim_r up j i m /\ In m (by_ (R up) up n j) /\ In m' (sent up i) /\ Touch m m'.
Proof. intros H. inversion H; subst; [left; eexists _, _, _, _; split; [reflexivity|eassumption]|right; eexists _, _, _, _, _, _; split; [reflexivity|]; eauto]. Qed.
Lemma answers2 m q : Free2 (Answers m q) -> exists i x j a, In x (sent false i) /\ Made (i, m_a x) (j, a) /\ m = ((i, false), m_a x) /\ q = ((j, true), a).
Proof. intros H. inversion H; subst. eauto 8. Qed.
Lemma stray2 m : Free2 (Stray m) -> exists i x, In x (sent false i) /\ Unmade (i, m_a x) /\ m = ((i, false), m_a x).
Proof. intros H. inversion H; subst. eauto 6. Qed.
(** The one that takes a response, by name, at its start. *)
Lemma user_at c x i y : Free2 (Says c) -> c_who c = Some x -> c_at c = ((i, false), m_a y) -> In y (sent false i) -> deeds2 (Used ((i, false), m_a y) x).
Proof.
  intros A X E J. destruct (says2 _ A) as [(up & i0 & n & m & -> & I)|(up & j & i0 & n & m & m' & -> & I & _)]; unfold c_at, Claim_w, Claim_r in *; cbn in *; injection E as -> -> E; [discriminate X|]. injection X as ->.
  refine (G_used _ _ _ _ _ _ I J _). rewrite <- E. exact (shares_start _ _ (read_fits _ _ _ _ I) (sent_fits _ _ _ J) E).
Qed.
Theorem breach_two : Breach Free2 -> Desync deeds2.
Proof.
  intros [c d A B M D|c d x y A B C _ _ X Y N|m q r _ Re _|m q r q' _ Re _ _|m q r q' q0 _ Re _ _ _|c x S A _ X|c d x A B X Y Li _ _ La F|m b b' A _ _]; try (inversion Re; fail); try (inversion A; fail).
  - assert (Q : Agree c d \/ Agree d c \/ Desync deeds2).
    { destruct (says2 _ A) as [(up & i & n & m & -> & I)|(up & j & i & n & m & m' & -> & I & J & T)], (says2 _ B) as [(up' & i' & n' & m1 & -> & I')|(up' & j' & i' & n' & m1 & m1' & -> & I' & J' & T')]; destruct M as [Li M]; cbn in Li, M; injection Li as <- <-.
      - left. exact (wr_two _ _ _ _ _ _ _ I I' eq_refl M).
      - destruct (wr_two_r _ _ _ _ _ _ _ _ I I' J' T' M); auto.
      - destruct (wr_two_r _ _ _ _ _ _ _ _ I' I J T ltac:(lia)); auto.
      - destruct (got_two _ _ _ _ _ _ _ _ _ _ I I' J J' T T' M); auto. }
    destruct Q as [Q|[Q|Q]]; [destruct (differ_not _ _ D Q)| |exact Q]. destruct (differ_not _ _ D). destruct Q as (Q1 & Q2 & Q3 & Q4 & Q5). split; [intros; symmetry; eauto|]. repeat split; auto; try apply Q5; try apply Q4; auto.
  - apply answers2 in A as (i & x0 & j & a & I & Md & Em & Eq). right. right. left. refine (DA_other _ ((i, false), m_a x0) ((j, true), a) y x (G_made _ _ _ _ I Md) _ (user_at _ _ _ _ B X Em I) (not_eq_sym N)).
    destruct (says2 _ C) as [(up & i0 & n & m & -> & J)|(up & j0 & i0 & n & m & m' & -> & _)]; unfold c_at, Claim_w, Claim_r in *; cbn in *; injection Eq as -> -> <-; [|discriminate Y]. injection Y as ->. destruct (said_all _ _ _ _ J) as (m1 & J1 & G1 & _). rewrite <- G1. exact (G_asked _ _ J1).
  - apply stray2 in S as (i & x0 & I & U & Em). right. right. left. destruct (sent_fits _ _ _ I) as (L & _). refine (DA_none _ _ _ _ _ (m_a x0) x (G_put _ _ _ I) _ (G_unmade _ _ I U) (user_at _ _ _ _ A X Em I)). lia.
  - exfalso. destruct (says2 _ A) as [(up & i & n & m & -> & I)|(up & j & i & n & m & m' & -> & I & J & T)], (says2 _ B) as [(up' & i' & n' & m1 & -> & I')|(up' & j' & i' & n' & m1 & m1' & -> & I' & J' & T')]; cbn in *; injection Li as <- <-; destruct up; cbn in X, Y; try discriminate.
    + destruct (by_two _ _ (Wr true) _ _ _ _ _ _ I I') as [(E & _)|[(_ & E)|(E & _)]]; [lia|congruence|]. destruct (by_fits _ _ (Wr true) _ _ _ _ I') as [L _]. lia.
    + injection X as ->. injection Y as ->. destruct (by_two _ _ (Rr false) _ _ _ _ _ _ I I') as [(E & _)|[(_ & E)|(E & _)]]; [lia|congruence|]. destruct (read_fits _ _ _ _ I') as [L _]. lia.
Qed.
(** *** And back *)
Lemma put_is l a z e : deeds2 (Put l a z e) -> exists up i m, In m (sent up i) /\ l = (i, up) /\ a = m_a m /\ z = m_z m /\ e = m_ext m.
Proof. intros H. inversion H; subst. eauto 9. Qed.
Lemma got_is l a z v : deeds2 (Got l a z v) -> exists up i j n m m', In m (by_ (R up) up n j) /\ In m' (sent up i) /\ Touch m m' /\ l = (i, up) /\ a = m_a m /\ z = m_z m /\ v = over (m_ext m).
Proof. intros H. inversion H; subst. eauto 14. Qed.
Lemma used_is l p n : deeds2 (Used (l, p) n) -> exists i k m m', In m (by_ (R false) false k n) /\ In m' (sent false i) /\ Shares p m m' /\ l = (i, false).
Proof. intros H. inversion H; subst. eauto 9. Qed.
Lemma say_sent up i m : In m (sent up i) -> Free2 (Says (Claim_w up i m)). Proof. exact (F_said _ _ _ _). Qed.
Lemma asked_says q n : deeds2 (Asked q n) -> exists c, Free2 (Says c) /\ c_at c = q /\ c_who c = Some n /\ Some_unit c.
Proof. intros H. inversion H as [| |i m I| | | | |]; subst. exists (Claim_w true n m). split; [exact (say_sent _ _ _ I)|]. repeat split. unfold Some_unit. cbn. exact (proj1 (sent_fits _ _ _ I)). Qed.
(** One that shares an octet with a response, either from its start or not. *)
Lemma user_or i y k n m m' p : In y (sent false i) -> m_a y <= p < m_z y -> In m (by_ (R false) false k n) -> In m' (sent false i) -> Shares p m m' -> (m_a m = m_a y /\ Free2 (Says (Claim_r false n i m)) /\ Some_unit (Claim_r false n i m)) \/ Breach Free2.
Proof.
  intros J L I J' S. pose proof (read_fits _ _ _ _ I) as F. pose proof (F_read _ _ _ _ _ _ I J' (ex_intro _ p S)) as Q. destruct (shares_in _ _ _ F (sent_fits _ _ _ J') S) as [S1 S2]. destruct (Nat.eq_dec (m_a m) (m_a y)) as [E|N].
  - left. split; [exact E|]. split; [exact Q|]. unfold Some_unit. cbn. lia.
  - right. refine (Br_line _ _ _ (say_sent _ _ _ J) Q _ _); [split; [reflexivity|cbn; lia]|apply Df_from; cbn; congruence].
Qed.
Theorem two_breach : Desync deeds2 -> Breach Free2.
Proof.
  intros [D|[D|[D|D]]].
  - assert (Q : exists up i m j n x x', In m (sent up i) /\ In x (by_ (R up) up n j) /\ In x' (sent up i) /\ Touch x x' /\ Nat.max (m_a m) (m_a x) < Nat.min (m_z m) (m_z x) /\ Differ (Claim_w up i m) (Claim_r up j i x)).
    { destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct (put_is _ _ _ _ P) as (up & i & m & I & -> & -> & -> & Ee); destruct (got_is _ _ _ _ G) as (up' & i' & j & n & x & x' & J & J' & T & [= <- <-] & Ea & -> & Ev); subst;
        pose proof (sent_fits _ _ _ I) as (F1 & _); pose proof (read_fits _ _ _ _ J) as (F2 & _); exists up, i, m, j, n, x, x'; (split; [exact I|]); (split; [exact J|]); (split; [exact J'|]); (split; [exact T|]); (split; [lia|]).
      - apply Df_from. cbn. lia.
      - apply Df_from. cbn. lia.
      - apply Df_past_; cbn; [now rewrite <- Ev|lia].
      - apply Df_past; cbn; [now rewrite <- Ee|lia].
      - apply Df_broken_; cbn; [now rewrite <- Ev|now rewrite <- Ee]. }
    destruct Q as (up & i & m & j & n & x & x' & I & J & J' & T & M & D'). exact (Br_line _ _ _ (say_sent _ _ _ I) (F_read _ _ _ _ _ _ J J' T) (conj eq_refl M) D').
  - destruct D as (l & a & z & e & p & q & n & n' & P & Lp & Md & As & U & N). destruct (used_is _ _ _ U) as (i & k & m & m' & I & J' & S & ->). destruct (put_is _ _ _ _ P) as (up & i' & y & J & [= <- <-] & -> & -> & ->).
    destruct (user_or _ _ _ _ _ _ _ J Lp I J' S) as [(E & Q & Sq)|B]; [|exact B]. destruct (asked_says _ _ As) as (d & Qd & Ad & Wd & Sd).
    refine (Br_answer _ (Claim_r false n' i m) d n' n _ Q Qd Sq Sd eq_refl Wd (not_eq_sym N)). unfold c_at at 1. cbn. rewrite E, Ad. inversion Md; subst. now apply F_for.
  - destruct D as [mm q n n' Md As U N|l a z e p n P Lp Un U|? ? ? ? ? H|? ? ? ? H|? ? ? H]; try (inversion H; fail).
    + inversion Md as [| | |i y j a J Mk| | | |]; subst. destruct (used_is _ _ _ U) as (i' & k & m & m' & I & J' & S & [= <-]). destruct (asked_says _ _ As) as (d & Qd & Ad & Wd & Sd).
      assert (Ly : m_a y <= m_a y < m_z y) by (destruct (sent_fits _ _ _ J); lia). destruct (user_or _ _ _ _ _ _ _ J Ly I J' S) as [(E & Q & Sq)|B]; [|exact B]. refine (Br_answer _ (Claim_r false n' i m) d n' n _ Q Qd Sq Sd eq_refl Wd (not_eq_sym N)). unfold c_at at 1. cbn. rewrite E, Ad. now apply F_for.
    + destruct (used_is _ _ _ U) as (i & k & m & m' & I & J' & S & ->). destruct (put_is _ _ _ _ P) as (up & i' & y & J & [= <- <-] & -> & -> & ->).
      destruct (user_or _ _ _ _ _ _ _ J Lp I J' S) as [(E & Q & Sq)|B]; [|exact B]. refine (Br_stray _ (Claim_r false n i m) n _ Q Sq eq_refl). unfold c_at. cbn. rewrite E. inversion Un; subst. now apply F_none.
  - destruct D as ([[i up] a] & x & y & A & B & N). inversion A as [|up' i' m I| | | | | |]; subst. inversion B as [| | | | | |up' j i' n m1 m' J J' T|]; subst.
    pose proof (sent_fits _ _ _ I) as (F1 & _). pose proof (read_fits _ _ _ _ J) as (F2 & _). refine (Br_line _ _ _ (say_sent _ _ _ I) (F_read _ _ _ _ _ _ J J' T) _ _); [split; [reflexivity|cbn; lia]|apply Df_last; cbn; congruence].
Qed.
Theorem two_exact : Breach Free2 <-> Desync deeds2. Proof. split; [exact breach_two|exact two_breach]. Qed.
Lemma line2_dec (x y : line2f) : {x = y} + {x <> y}. Proof. decide equality; [apply Bool.bool_dec|apply Nat.eq_dec]. Defined.
Theorem two_core : Core Free2 <-> ~ Desync deeds2.
Proof. rewrite (breach_free _ Nat.eq_dec line2_dec), two_exact. reflexivity. Qed.
(** What [TRCommon.k_life] says holds of any of them. *)
Theorem two_life c d x : Free2 (Says c) -> Free2 (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> c_last c = true -> c_from d <= c_from c.
Proof.
  intros A B X Y Li La. destruct (Nat.le_gt_cases (c_from d) (c_from c)) as [Q|F]; [exact Q|exfalso].
  destruct (says2 _ A) as [(up & i & n & m & -> & I)|(up & j & i & n & m & m' & -> & I & J & T)], (says2 _ B) as [(up' & i' & n' & m1 & -> & I')|(up' & j' & i' & n' & m1 & m1' & -> & I' & J' & T')]; cbn in *; injection Li as <- <-; destruct up; cbn in X, Y; try discriminate.
  - destruct (by_two _ _ (Wr true) _ _ _ _ _ _ I I') as [(E & _)|[(_ & E)|(E & _)]]; [lia|congruence|]. destruct (by_fits _ _ (Wr true) _ _ _ _ I') as [L _]. lia.
  - injection X as ->. injection Y as ->. destruct (by_two _ _ (Rr false) _ _ _ _ _ _ I I') as [(E & _)|[(_ & E)|(E & _)]]; [lia|congruence|]. destruct (read_fits _ _ _ _ I') as [L _]. lia.
Qed.
(** *** Where both have the same frames *)
Hypothesis Al : forall up, exists k, R up = firstn k (W up).
Hypothesis Own_ : forall i a j b, Made (i, a) (j, b) -> i = j.
Hypothesis Asks : forall i a, ~ Unmade (i, a).
Lemma read_by up n j m : In m (by_ (R up) up n j) -> exists n', In m (by_ (W up) up n' j).
Proof. destruct (Al up) as (k & E). unfold by_. rewrite E, firstn_firstn. eauto. Qed.
Theorem two_same : Core Free2.
Proof.
  apply (breach_free _ Nat.eq_dec line2_dec).
  assert (Nm : forall c x, Free2 (Says c) -> c_who c = Some x -> fst (c_line c) = x).
  { intros c x A X. destruct (says2 _ A) as [(up & i & n & m & -> & I)|(up & j & i & n & m & m' & -> & I & J & (p & a & b & a' & b' & F & F' & L & L'))]; cbn in *; destruct up; cbn in X; try discriminate; injection X as ->; [reflexivity|].
    destruct (read_by _ _ _ _ I) as (n' & I2). symmetry. exact (by_stream2 _ _ (Wr false) _ _ _ _ _ _ _ _ _ _ _ _ I2 J F F' L L'). }
  assert (Of : forall c, Free2 (Says c) -> exists up i n m, In m (by_ (W up) up n i) /\ c_line c = (i, up) /\ c_from c = m_a m /\ c_to c = m_z m /\ c_last c = m_last m /\ (c_ext c = Whole -> m_ext m = Over) /\ (c_ext c = Broken -> m_ext m = Cut)).
  { intros c A. destruct (says2 _ A) as [(up & i & n & m & -> & I)|(up & j & i & n & m & m' & -> & I & J & (p & a & b & a' & b' & F & F' & L & L'))].
    - exists up, i, n, m. repeat split; auto; cbn; [apply ext_whole|apply ext_cut].
    - destruct (read_by _ _ _ _ I) as (n' & I2). pose proof (by_stream2 _ _ (Wr up) _ _ _ _ _ _ _ _ _ _ _ _ I2 J F F' L L') as ->. exists up, i, n', m. repeat split; auto; cbn; [apply over_is|]. intros Q. destruct (got_not _ Q). }
  intros [c d A B [Li M] D|c d x y A B C _ _ X Y N|m q r _ Re _|m q r q' _ Re _ _|m q r q' q0 _ Re _ _ _|c x S _ _ _|c d x A B X Y Li _ _ La F|m b b' A _ _]; try (inversion Re; fail); try (inversion A; fail).
  - apply (differ_not _ _ D). split; [intros x y X Y; rewrite <- (Nm _ _ A X), <- (Nm _ _ B Y); now rewrite Li|].
    destruct (Of _ A) as (up & i & n & m & I & L1 & L2 & L3 & L4 & L5 & L6), (Of _ B) as (up' & i' & n' & m' & I' & K1 & K2 & K3 & K4 & K5 & K6). rewrite L1, K1 in Li. injection Li as <- <-. rewrite L2, L3, K2, K3 in M.
    destruct (wr_two _ _ _ _ _ _ _ I I' eq_refl M) as (_ & E1 & E2 & E3 & E4). cbn in E1, E2, E3, E4. unfold Within in *. cbn in E3, E4. rewrite L2, L3, L4, K2, K3, K4. split; [exact E1|]. split; [exact E2|]. split; intros Q.
    + specialize (L5 Q). rewrite L5 in E3. destruct (E3 eq_refl) as [T1 T2]. split; [exact T1|]. intros Z. apply T2. now rewrite (K6 Z).
    + specialize (K5 Q). rewrite K5 in E4. destruct (E4 eq_refl) as [T1 T2]. split; [exact T1|]. intros Z. apply T2. now rewrite (L6 Z).
  - apply answers2 in A as (i & x0 & j & a & I & Md & Em & Eq). apply Own_ in Md as ->. apply N. rewrite <- (Nm _ _ B X), <- (Nm _ _ C Y). unfold c_at in *. injection Em as -> _. injection Eq as -> _. reflexivity.
  - apply stray2 in S as (i & x0 & _ & U & _). exact (Asks _ _ U).
  - pose proof (two_life _ _ _ A B X Y Li La). lia.
Qed.
End Two.
