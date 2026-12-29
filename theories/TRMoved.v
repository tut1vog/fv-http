(** * SD-2.0-X: what the facts are about has happened

    A claim is of octets of a line, by one end of it.  Are those octets
    ones that this end has had to do with?

    - [free_real], [conn3_real]: on a connection of HTTP/2 or HTTP/3, any
      list of events, a claim reaches no further than what its party has
      written or read there;
    - [file_real]: on one of HTTP/1.1 the same of a response that is read.
      Of what is written there it is not so: [TRHop.W_req] claims a request
      whole from when it is begun, and [TRHop.C_more] a response that
      frames itself one octet further than it is written.  That is what the
      writer is bound to, and not what it has done;
    - [free_source], [conn3_source]: a response is said to be for a request
      only if the server had some of that when it began to write it, and to
      be for none only if it had nothing of any. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFH2Control HFServerConn HFClientConn HFConn HFXRun HFXInst HFXH3Free HFXH3Units HFXH3Life HFXH2Unit HFXH2Wire HFXH2Free QARead QABound TRBook TRCommon TRHop TRConn3 TRFreeTwo TRFreeRun TRUnits2.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** HTTP/1.1 *)
Theorem file_real r cc sc t b i a z : QARead.Run r cc sc t b -> In (i, a, z) (took_in t) -> z <= wrote_ t.
Proof. intros R I. apply took_file in I as (f & s & I). exact (file_out r cc sc _ _ _ _ _ _ _ R I). Qed.

(** ** HTTP/2 *)
Lemma by_high l b up n i m z : Rows b l -> (forall a y j k, In (a, y, j, k) l -> y <= z) -> In m (by_ l up n i) -> m_z m <= z.
Proof.
  intros R H I. unfold by_ in I. set (r := own i (firstn n l)) in *.
  assert (K : forall a y k, In (a, y, k) r -> y <= z) by (intros a y k J; apply own_in in J; apply (H a y i k); rewrite <- (firstn_skipn n l); apply in_or_app; now left).
  clearbody r. clear R H. induction r as [|[[a y] kd] r IH]; [destruct I|]. destruct kd as [im f|]; [|destruct I]. cbn [mess_of] in I. pose proof (K _ _ _ (or_introl eq_refl)) as Ky. destruct (negb up && im).
  - destruct I as [<-|I]; [exact Ky|]. apply IH; [exact I|]. intros a0 y0 k0 J. exact (K _ _ _ (or_intror J)).
  - destruct f; [destruct I as [<-|[]]; exact Ky|]. destruct (close r y) as [[x e] fr] eqn:C. destruct I as [<-|[]]. cbn. assert (K' : forall a y k, In (a, y, k) r -> y <= z) by (intros a0 y0 k0 J; exact (K _ _ _ (or_intror J))). clear K IH.
    revert y x e fr Ky C. induction r as [|[[a1 y1] kd] r IH]; intros y x e fr Ky C; cbn in C; [injection C as <- _ _; exact Ky|]. destruct kd as [im1 f1|]; [|injection C as <- _ _; exact Ky]. pose proof (K' _ _ _ (or_introl eq_refl)) as Ky1.
    destruct f1; [injection C as <- _ _; exact Ky1|]. destruct (close r y1) as [[x1 e1] fr1] eqn:C1. injection C as <- _ _. exact (IH (fun a0 y0 k0 J => K' _ _ _ (or_intror J)) _ _ _ _ Ky1 C1).
Qed.
Theorem free_real t c : Free t (Says c) -> let up := snd (c_line c) in c_to c <= len (HFXH2Free.octets (isaid (from_ up) t)) \/ c_to c <= len (HFXH2Free.octets (iread (other (from_ up)) t)).
Proof.
  intros H. inversion H as [up i n m I|up j i n m m' I _ _| |]; subst; cbn; [left|right]; (refine (by_high _ 0 _ _ _ _ _ (frames_rows _ _ _ (le_n 0)) _ I); intros a y j0 k J; exact (frames_high _ _ _ _ _ _ J)).
Qed.
(** And no reader has read more than is written. *)
Corollary free_written t s c : IRun t s -> Free t (Says c) -> c_to c <= len (HFXH2Free.octets (isaid (from_ (snd (c_line c))) t)).
Proof.
  intros R H. destruct (free_real _ _ H) as [L|L]; [exact L|]. destruct (read_octets _ _ (other (from_ (snd (c_line c)))) R) as (z & E).
  replace (other (other (from_ (snd (c_line c))))) with (from_ (snd (c_line c))) in E by (now destruct (snd (c_line c))). rewrite E, length_app. lia.
Qed.
Theorem free_source t m q : (Free t (Answers m q) -> exists t1 r, Begins2 t (fst (fst m)) (snd m) t1 /\ In r (had2 t1 (fst (fst m))) /\ m_a r = snd q) /\
  (Free t (Stray m) -> exists t1, Begins2 t (fst (fst m)) (snd m) t1 /\ had2 t1 (fst (fst m)) = []).
Proof.
  split; intros H; inversion H as [| |i x j a _ (t1 & r & z & k & B & I & E & _)|i x _ (t1 & B & N)]; subst; [exists t1, r|exists t1]; auto.
Qed.

(** ** HTTP/3 *)
Lemma place_high d l : forall a n f z p, In (f, z, p) (place a n d l) -> z <= a + len (HFXH3Free.octets l).
Proof.
  induction l as [|[txt u] l IH]; intros a n f z p I; [destruct I|]. change (HFXH3Free.octets ((txt, u) :: l)) with (txt ++ HFXH3Free.octets l). rewrite length_app. cbn [place] in I.
  assert (K : In (f, z, p) (place (a + len txt) (S n) d l) -> z <= a + (len txt + len (HFXH3Free.octets l))) by (intros J; specialize (IH _ _ _ _ _ J); lia).
  destruct u as [ty|[]|c|g]; try exact (K I); (destruct I as [E|I]; [injection E as _ <- _; lia|exact (K I)]).
Qed.
Lemma stop_high y l : forall z, z <= y -> (forall f x p, In (f, x, p) l -> x <= y) -> stop z l <= y.
Proof. induction l as [|[[a x] p] l IH]; intros z L H; [exact L|]. cbn [stop]. apply IH; [exact (H _ _ _ (or_introl eq_refl))|intros f x0 p0 I; exact (H _ _ _ (or_intror I))]. Qed.
Lemma msgs_high up e y l f z la h : (forall a x p, In (a, x, p) l -> x <= y) -> In (f, z, la, h) (msgs up e 0 l) -> z <= y.
Proof.
  intros H I. destruct up; cbn [msgs] in I.
  - destruct l as [|[[a x] p] l]; [destruct I|]. destruct I as [E|[]]. injection E as _ <- _ _. rewrite Nat.add_0_r. apply stop_high; [exact (H _ _ _ (or_introl eq_refl))|intros a0 x0 p0 J; exact (H _ _ _ (or_intror J))].
  - induction l as [|[[a x] p] l IH]; [destruct I|]. assert (H' : forall a x p, In (a, x, p) l -> x <= y) by (intros a0 x0 p0 J; exact (H _ _ _ (or_intror J))). pose proof (H _ _ _ (or_introl eq_refl)) as Hx.
    destruct p as [[fs|]|b]; cbn [spans3] in I; [destruct (HFXH2Front.interim_fields fs)| |]; try (destruct I; fail).
    + destruct I as [E|I]; [injection E as _ <- _ _; exact Hx|exact (IH H' I)].
    + destruct I as [E|[]]. injection E as _ <- _ _. rewrite Nat.add_0_r. now apply stop_high.
    + destruct I as [E|[]]. injection E as _ <- _ _. rewrite Nat.add_0_r. now apply stop_high.
Qed.
Lemma said_grows w i t1 t2 : len (HFXH3Free.octets (said w i (xs t1))) <= len (HFXH3Free.octets (said w i (xs (t1 ++ t2)))).
Proof. rewrite xs_app, HFXH3Free.said_app, HFXH3Free.octets_app, length_app. lia. Qed.
Lemma heard_grows w i t1 t2 : len (HFXH3Free.octets (heard w i (xs t1))) <= len (HFXH3Free.octets (heard w i (xs (t1 ++ t2)))).
Proof. rewrite xs_app, HFXH3Free.heard_app, HFXH3Free.octets_app, length_app. lia. Qed.
Theorem conn3_real t c : Conn3 t (Says c) -> let up := snd (c_line c) in let i := fst (c_line c) in
  c_to c <= len (HFXH3Free.octets (said (wr up) i (xs t))) \/ c_to c <= len (HFXH3Free.octets (heard (rdr up) i (xs t))).
Proof.
  intros H. inversion H as [up i t1 t2 m Q E I|up i t1 t2 m Q E I|up i t1 t2 f z Q E N I|up i t1 t2 d m Q E D I|up i t1 t2 d m Q E D I| |]; subst c; try (destruct m as [[[f z] la] h]); cbn [claim3 c_line c_to fst snd]; [left|left|left|right|right];
    (apply (msgs_high _ _ (len (HFXH3Free.octets (_ : list (bytes * unit3)))) _ _ _ _ _ (fun a x p J => place_high _ _ 0 0 a x p J)) in I; cbn [Nat.add] in I; subst t).
  - pose proof (said_grows (wr up) i t1 t2). lia.
  - pose proof (said_grows (wr up) i t1 (CX (XFin (wr up) i) :: t2)). lia.
  - pose proof (said_grows (wr up) i t1 (CX (XReset (wr up) i) :: t2)). lia.
  - pose proof (heard_grows (rdr up) i t1 t2). unfold rdr in *. lia.
  - pose proof (heard_grows (rdr up) i t1 (CDone (rdr up) i :: t2)). unfold rdr in *. lia.
Qed.
Theorem conn3_source t m q : (Conn3 t (Answers m q) -> exists t1, Starts_at t (fst (fst m)) (snd m) t1 /\ Asked_by (fst (fst m)) t1 /\ q = ((fst (fst m), true), 0)) /\
  (Conn3 t (Stray m) -> exists t1, Starts_at t (fst (fst m)) (snd m) t1 /\ ~ Asked_by (fst (fst m)) t1).
Proof.
  split; intros H; inversion H as [| | | | |i f z l h _ I N|i f z l h _ _ N]; subst; cbn [fst snd].
  - destruct (made_asked _ _ _ _ _ _ I N) as (t1 & A & B). exists t1. auto.
  - exact N.
Qed.
