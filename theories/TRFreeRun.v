(** * SD-2.0-X: [TRFreeTwo] of HF-X's HTTP/2 executions (SD2-F46)

    [HFXH2Free.IRun]: octets go through the connection, and each end says
    for itself what frame they are.  No step looks at that, so an end may
    file a frame under another stream than its peer did.

    - [Free], [free_deeds]: the facts and the deeds of an execution.  A
      response is for the request that its server had on that stream when
      it began it; which request of the client that is, is told by the
      octets where it begins;
    - [free_exact], [free_core]: a breach is a desync and back, of any
      list of these events.  Nothing is supposed of either end;
    - [free_same]: where each end has the frames as the other wrote them
      ([HFXH2Free.Consistent], as for ends that conform) and no response
      is before its request, the core holds;
    - [refiled_out]: a client that files a response under another stream
      has it for the answer to another request.  The core fails, and it is
      a desync of attribution.  [parted_out]: one that files a part of the
      content so.  [recut2_fine]: one that takes two frames for one has the
      same messages, and nothing is wrong.
    The octets of these three are not in the wire format: that is no
    matter to a step. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Front TRCommon TRDesync TRBreach TRFreeTwo.
From FvHttp Require HFUri HFH2Frames.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** A frame of a message or a reset; with no octets it is none. *)
Definition kind_of (x : meaning) : option (nat * kind) := match x with
  | Some (i, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Headers fin) fs)) => Some (i, KMsg (interim_fields fs) fin)
  | Some (i, HFXH2Unit.Msg (HFH2Frames.Payload fin _ _)) => Some (i, KMsg false fin)
  | Some (i, HFXH2Unit.Rst) => Some (i, KRst)
  | _ => None end.
Fixpoint frames_of (a : nat) (l : list (bytes * meaning)) : list frame := match l with [] => []
  | (txt, x) :: r => let q := frames_of (a + len txt) r in
    match txt, kind_of x with _ :: _, Some (i, k) => (a, a + len txt, i, k) :: q | _, _ => q end end.
Lemma frames_rows l : forall a b, b <= a -> Rows b (frames_of a l).
Proof.
  induction l as [|[txt x] l IH]; intros a b L; [constructor|]. cbn [frames_of]. destruct txt as [|c txt]; [apply IH; cbn; lia|]. destruct (kind_of x) as [[i k]|]; [|apply IH; lia]. constructor; [exact L|cbn; lia|apply IH; lia].
Qed.
Lemma frames_app l l' : forall a, frames_of a (l ++ l') = frames_of a l ++ frames_of (a + len (octets l)) l'.
Proof.
  induction l as [|[txt x] l IH]; intros a; [cbn; now rewrite Nat.add_0_r|]. cbn [app frames_of]. rewrite IH. change (octets ((txt, x) :: l)) with (txt ++ octets l). rewrite length_app, Nat.add_assoc. destruct txt; [reflexivity|]. destruct (kind_of x) as [[i k]|]; reflexivity.
Qed.
Definition from_ (up : bool) : endpoint := if up then Client else Server.
Definition wrote2 (t : list iev) (up : bool) : list frame := frames_of 0 (isaid (from_ up) t).
Definition took2 (t : list iev) (up : bool) : list frame := frames_of 0 (iread (other (from_ up)) t).
(** The server put its first octet of this at octet [f], when [t1] had
    happened; and the request it had there then. *)
Definition Begins2 (t : list iev) (i f : nat) (t1 : list iev) : Prop := exists txt x k t2, t = t1 ++ ISay Server txt x :: t2 /\ txt <> [] /\ kind_of x = Some (i, k) /\ len (octets (isaid Server t1)) = f.
Definition had2 (t1 : list iev) (i : nat) : list mess := mess_of true (own i (took2 t1 true)).
Definition Made2 (t : list iev) (m q : nat * nat) : Prop := exists t1 r z k, Begins2 t (fst m) (snd m) t1 /\ In r (had2 t1 (fst m)) /\ m_a r = snd q /\ In (snd q, z, fst q, k) (wrote2 t true).
Definition Unmade2 (t : list iev) (m : nat * nat) : Prop := exists t1, Begins2 t (fst m) (snd m) t1 /\ had2 t1 (fst m) = [].
Definition Free (t : list iev) := Free2 (wrote2 t) (took2 t) (Made2 t) (Unmade2 t).
Definition free_deeds (t : list iev) := deeds2 (wrote2 t) (took2 t) (Made2 t) (Unmade2 t).
Theorem free_exact t : Breach (Free t) <-> Desync (free_deeds t).
Proof. apply two_exact; intros up; apply frames_rows; lia. Qed.
Theorem free_core t : Core (Free t) <-> ~ Desync (free_deeds t).
Proof. apply two_core; intros up; apply frames_rows; lia. Qed.
(** Never a response before its request. *)
Definition In_turn2 (t : list iev) : Prop := forall m, ~ Unmade2 t m.
Lemma firstn_frames l n : forall a, exists k, frames_of a (firstn n l) = firstn k (frames_of a l).
Proof.
  intros a. exists (len (frames_of a (firstn n l))). pose proof (frames_app (firstn n l) (skipn n l) a) as E. rewrite firstn_skipn in E. rewrite E, firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r.
Qed.
Theorem free_same t : (forall who, Consistent who t) -> In_turn2 t -> Core (Free t).
Proof.
  intros C T. assert (Al : forall up, exists k, took2 t up = firstn k (wrote2 t up)).
  { intros up. unfold took2, wrote2. pose proof (C (other (from_ up))) as E. unfold Consistent in E. replace (other (other (from_ up))) with (from_ up) in E by (now destruct up). rewrite E. apply firstn_frames. }
  apply two_same; [intros up; apply frames_rows; lia|intros up; apply frames_rows; lia|exact Al| |intros i a; apply T].
  intros i a j b (t1 & r & z & k & (txt & x & k0 & t2 & E & _) & I & Ea & J). cbn [fst snd] in *. pose proof (by_fits (took2 t1 true) 0 (frames_rows _ _ _ (le_n 0)) true (len (took2 t1 true)) i r) as F. unfold by_ in F. rewrite firstn_all in F. specialize (F I).
  destruct (fits_start _ F) as (b0 & Fr & _). destruct (mess_frames _ _ _ I _ _ Fr) as (k1 & K). apply own_in in K. rewrite Ea in K.
  assert (K' : In (b, b0, i, k1) (wrote2 t true)).
  { destruct (Al true) as (n & En). assert (Q : In (b, b0, i, k1) (took2 t true)) by (unfold took2; rewrite E, iread_app, frames_app; apply in_or_app; left; exact K). rewrite En in Q. exact (firstn_in _ _ _ Q). }
  pose proof (frames_rows (isaid (from_ true) t) 0 0 (le_n 0)) as Rs. destruct (rows_low _ _ _ _ _ _ Rs K'), (rows_low _ _ _ _ _ _ Rs J). exact (proj1 (rows_one _ _ _ _ _ _ _ _ _ _ b Rs K' J ltac:(lia) ltac:(lia))).
Qed.

(** ** Three executions *)
Definition iok (s : ist) (e : iev) : bool := match e with
  | ISay who _ _ => i_says s who
  | IWrite who m => i_says s who && (0 <? m) && (i_put s who + m <=? len (i_txt s who))
  | IArrive who m => i_hears s (other who) && i_net s (other who) && (0 <? m) && (i_come s who + m <=? i_put s who)
  | IRead who txt _ _ => i_hears s who && (i_took s who + len txt <=? i_come s (other who)) && bytes_eqb (firstn (len txt) (skipn (i_took s who) (i_txt s (other who)))) txt
  | _ => false end.
Definition inext (s : ist) (e : iev) : ist := match e with
  | ISay who txt _ => Ist (at_end (i_txt s) who (i_txt s who ++ txt)) (i_put s) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s)
  | IWrite who m => Ist (i_txt s) (at_end (i_put s) who (i_put s who + m)) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s)
  | IArrive who m => Ist (i_txt s) (i_put s) (at_end (i_come s) who (i_come s who + m)) (i_took s) (i_says s) (i_hears s) (i_net s)
  | IRead who txt _ _ => Ist (i_txt s) (i_put s) (i_come s) (at_end (i_took s) who (i_took s who + len txt)) (i_says s) (i_hears s) (i_net s)
  | _ => s end.
Lemma iok_step s e : iok s e = true -> IStep s e (inext s e).
Proof.
  destruct e; cbn [iok inext]; try discriminate; rewrite ?andb_true_iff, ?Nat.ltb_lt, ?Nat.leb_le, ?bytes_eqb_eq; intros H; constructor; tauto.
Qed.
Fixpoint igo (s : ist) (l : list iev) : bool := match l with [] => true | e :: r => iok s e && igo (inext s e) r end.
Lemma igo_run l : forall t s, IRun t s -> igo s l = true -> exists s', IRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s R G; [rewrite app_nil_r; eauto|]. cbn in G. apply andb_true_iff in G as [G1 G2]. replace (t ++ e :: l) with ((t ++ [e]) ++ l) by (now rewrite <- app_assoc). exact (IH _ _ (IR_step _ _ _ _ R (iok_step _ _ G1)) G2).
Qed.
Definition head_ (i : nat) (fin : bool) (fs : list field) : meaning := Some (i, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Headers fin) fs)).
Definition data_ (i : nat) (fin : bool) (b : bytes) : meaning := Some (i, HFXH2Unit.Msg (HFH2Frames.Payload fin b (len b))).
Definition ok_ : list field := [(HFUri.B ":status", HFUri.B "200")].
Definition say_ who txt x := [ISay who txt x; IWrite who (len txt); IArrive who (len txt)].
Definition go_ who txt x := say_ who txt x ++ [IRead (other who) txt x true].
Definition asks2 : list iev := IWrite Client (len magic) :: IArrive Client (len magic) :: go_ Client [x61] (head_ 1 true []) ++ go_ Client [x62] (head_ 3 true []).
(** The answer to the request on 1, filed under 3. *)
Definition refiled : list iev := asks2 ++ say_ Server [x63] (head_ 1 true ok_) ++ [IRead Client [x63] (head_ 3 true ok_) true].
(** Both answers are begun; the last of the first is filed under 3. *)
Definition parted : list iev := asks2 ++ go_ Server [x63] (head_ 1 false ok_) ++ go_ Server [x64] (head_ 3 false ok_) ++ say_ Server [x65] (data_ 1 true [x65]) ++ [IRead Client [x65] (data_ 3 true [x65]) true].
(** The two frames of an answer taken for one. *)
Definition recut2 : list iev := asks2 ++ say_ Server [x63] (head_ 1 false ok_) ++ say_ Server [x65] (data_ 1 true [x65]) ++ [IRead Client [x63; x65] (head_ 1 true ok_) true].
Theorem refiled_out : (exists s, IRun refiled s) /\ Breach (Free refiled) /\ D_attribution (free_deeds refiled).
Proof.
  split; [apply (igo_run refiled [] ist0); [constructor|vm_compute; reflexivity]|]. assert (D : D_attribution (free_deeds refiled)); [|split; [apply free_exact; right; right; now left|exact D]].
  set (m := Mess 0 1 true Over [(0, 1)]).
  assert (Sh : Shares 0 m m) by (exists 0, 1, 0, 1; repeat split; try (now left); lia).
  refine (DA_other _ ((1, false), 0) ((1, true), 0) 1 3 _ _ _ ltac:(discriminate)).
  - refine (G_made _ _ _ _ 1 m 1 0 _ _); [vm_compute; now left|]. exists asks2, m, 1, (KMsg false true). split; [exists [x63], (head_ 1 true ok_), (KMsg false true); eexists; split; [reflexivity|]; split; [discriminate|]; split; vm_compute; reflexivity|]. split; [vm_compute; now left|]. split; [reflexivity|vm_compute; now left].
  - refine (G_asked _ _ _ _ 1 m _). vm_compute. now left.
  - refine (G_used _ _ _ _ 3 1 1 m m 0 _ _ Sh); vm_compute; now left.
Qed.
Theorem parted_out : (exists s, IRun parted s) /\ Breach (Free parted) /\ D_message (free_deeds parted).
Proof.
  split; [apply (igo_run parted [] ist0); [constructor|vm_compute; reflexivity]|]. assert (D : D_message (free_deeds parted)); [|split; [apply free_exact; now left|exact D]].
  set (m := Mess 0 3 true Over [(0, 1); (2, 3)]). set (r := Mess 1 3 true Over [(1, 2); (2, 3)]).
  refine (DM_inside _ (1, false) 0 3 Over 1 3 true _ _ ltac:(lia)).
  - refine (G_put _ _ _ _ false 1 m _). vm_compute. now left.
  - refine (G_got _ _ _ _ false 3 1 3 r m _ _ _); [vm_compute; now left|vm_compute; now left|]. exists 2, 2, 3, 2, 3. repeat split; try (right; now left); lia.
Qed.
Lemma recut_put up i m : In m (sent (wrote2 recut2) up i) -> m = Mess (m_a m) (m_z m) true Over [(m_a m, 1)] /\ up = true /\ i = 1 /\ m_a m = 0 /\ m_z m = 1 \/
  m = Mess 1 2 true Over [(1, 2)] /\ up = true /\ i = 3 \/ m = Mess 0 2 true Over [(0, 1); (1, 2)] /\ up = false /\ i = 1.
Proof. intros I. destruct up; destruct i as [|[|[|[|i]]]]; vm_compute in I; repeat (destruct I as [<-|I]; [tauto|]); destruct I. Qed.
Lemma recut_took up n j m : In m (by_ (took2 recut2 up) up n j) -> m = Mess 0 1 true Over [(0, 1)] /\ up = true /\ j = 1 \/ m = Mess 1 2 true Over [(1, 2)] /\ up = true /\ j = 3 \/ m = Mess 0 2 true Over [(0, 2)] /\ up = false /\ j = 1.
Proof. intros I. destruct up; destruct j as [|[|[|[|j]]]]; destruct n as [|[|[|n]]]; vm_compute in I; repeat (destruct I as [<-|I]; [tauto|]); destruct I. Qed.
(** One frame for two: the frames are not alike, and the messages are. *)
Theorem recut2_fine : (exists s, IRun recut2 s) /\ Core (Free recut2) /\ ~ Desync (free_deeds recut2) /\ took2 recut2 false <> wrote2 recut2 false.
Proof.
  split; [apply (igo_run recut2 [] ist0); [constructor|vm_compute; reflexivity]|]. assert (N : ~ Desync (free_deeds recut2)); [|split; [now apply free_core|split; [exact N|vm_compute; discriminate]]].
  assert (T : forall up n i j m m', In m (by_ (took2 recut2 up) up n j) -> In m' (sent (wrote2 recut2) up i) -> Touch m m' -> i = j /\ m_a m = m_a m' /\ m_z m = m_z m' /\ m_last m = m_last m').
  { intros up n i j m m' I J (p & a & b & a' & b' & A & B & L & L'). apply recut_took in I. apply recut_put in J.
    destruct I as [(-> & U1 & U2)|[(-> & U1 & U2)|(-> & U1 & U2)]], J as [(E & V1 & V2 & V3 & V4)|[(-> & V1 & V2)|(-> & V1 & V2)]]; try congruence; try (rewrite V3, V4 in E; subst m'); cbn in A, B |- *; repeat (destruct A as [[= <- <-]|A]; try destruct A); repeat (destruct B as [[= <- <-]|B]; try destruct B); try lia; auto. }
  assert (O : forall up i m, In m (sent (wrote2 recut2) up i) -> m_ext m = Over) by (intros up i m J; apply recut_put in J as [(E & _)|[(-> & _)|(-> & _)]]; [rewrite E|..]; reflexivity).
  assert (One : forall up i m m', In m (sent (wrote2 recut2) up i) -> In m' (sent (wrote2 recut2) up i) -> m_a m = m_a m' /\ m_z m = m_z m').
  { intros up i m m' I J. apply recut_put in I, J. destruct I as [(_ & U1 & U2 & U3 & U4)|[(-> & U1 & U2)|(-> & U1 & U2)]], J as [(_ & V1 & V2 & V3 & V4)|[(-> & V1 & V2)|(-> & V1 & V2)]]; try congruence; cbn; auto; split; congruence. }
  assert (U : forall i p x, free_deeds recut2 (Used ((i, false), p) x) -> x = i) by (intros i p x H; inversion H as [| | | | | | |j i' n m m' p' I J S]; subst; symmetry; exact (proj1 (T _ _ _ _ _ _ I J (ex_intro _ p S)))).
  assert (Mk : forall m q, Made2 recut2 m q -> fst m = 1 /\ fst q = 1).
  { intros m q (t1 & r & z & k & (txt & x & k0 & t2 & E & Nt & K & L) & I & Ea & J).
    assert (X : In (ISay Server txt x) recut2) by (rewrite E; apply in_or_app; right; now left). assert (F1 : fst m = 1). { cbn in X. repeat (destruct X as [X|X]; [first [discriminate X|injection X as <- <-; cbn in K; congruence]|]). destruct X. }
    split; [exact F1|]. rewrite F1 in I. pose proof (by_fits (took2 t1 true) 0 (frames_rows _ _ _ (le_n 0)) true (len (took2 t1 true)) 1 r) as F. unfold by_ in F. rewrite firstn_all in F. specialize (F I). destruct (fits_start _ F) as (b & Fr & _).
    destruct (mess_frames _ _ _ I _ _ Fr) as (k1 & Kf). apply own_in in Kf. assert (Kf' : In (m_a r, b, 1, k1) (took2 recut2 true)) by (unfold took2; rewrite E, iread_app, frames_app; apply in_or_app; now left).
    rewrite Ea in Kf'. destruct q as [qj qa]. cbn [fst snd] in *. vm_compute in Kf'. vm_compute in J. destruct Kf' as [Q|[Q|[]]]; [|discriminate Q]. injection Q as <- _ _. destruct J as [J|[J|[]]]; [|discriminate J]. injection J as _ J _. now symmetry. }
  assert (Nu : forall m, ~ Unmade2 recut2 m).
  { intros m (t1 & (txt & x & k0 & t2 & E & Nt & K & L) & H). assert (X : fst m = 1). { assert (X : In (ISay Server txt x) recut2) by (rewrite E; apply in_or_app; right; now left). cbn in X. repeat (destruct X as [X|X]; [first [discriminate X|injection X as <- <-; cbn in K; congruence]|]). destruct X. }
    rewrite X in H. unfold recut2, asks2, go_, say_ in E. cbn [app] in E. do 10 (destruct t1 as [|? t1]; [discriminate E|injection E as <- E]). unfold had2 in H. unfold took2 in H. cbn in H. discriminate H. }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct (put_is _ _ _ _ _ _ _ _ P) as (up & i & m & I & -> & -> & -> & Ee); destruct (got_is _ _ _ _ _ _ _ _ G) as (up' & i' & j & n & x & x' & J & J' & Tt & [= <- <-] & Ea & Ez & Ev);
      destruct (T _ _ _ _ _ _ J J' Tt) as (_ & A1 & A2 & _); destruct (One _ _ _ _ I J') as [B1 B2]; pose proof (O _ _ _ I); try lia; congruence.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & Md & As & Us & Nn). inversion Md as [| | |i m j b J Mm| | | |]; subst. inversion As; subst. apply U in Us. destruct (Mk _ _ Mm). cbn in *. congruence.
  - destruct D as [mm q n n' Md As Us Nn|l a z e p n P Lp Un Us|? ? ? ? ? H|? ? ? ? H|? ? ? H]; try (inversion H; fail).
    + inversion Md as [| | |i m j b J Mm| | | |]; subst. inversion As; subst. apply U in Us. destruct (Mk _ _ Mm). cbn in *. congruence.
    + inversion Un as [| | | |i m J Mm| | |]; subst. exact (Nu _ Mm).
  - destruct D as ([[i up] a] & x & y & A & B & Nn). inversion A as [|up' i' m I E| | | | | |]; subst. inversion B as [| | | | | |up' j i' n m1 m' J J' Tt|]; subst. destruct (T _ _ _ _ _ _ J J' Tt) as (_ & _ & _ & L). apply Nn. rewrite L.
    apply recut_put in I, J'. destruct I as [(E1 & _)|[(-> & _)|(-> & _)]], J' as [(E2 & _)|[(-> & _)|(-> & _)]]; try rewrite E1; try rewrite E2; reflexivity.
Qed.
