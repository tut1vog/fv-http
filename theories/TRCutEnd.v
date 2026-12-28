(** * SD-2.0-I: a system whose response ends may be wrong (SD2-06)

    The octets of one response arrive in any pieces and the connection may
    end at any time.  The client declares the response whole by [rule],
    which is arbitrary.  The core fails exactly if what was declared is
    not one whole final response by the framing of HTTP/1.1 ([core_end]).
    Each mistake of the rule is reached ([end_reached]); a rule without
    mistakes is never refused ([sound_core]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointRun TRSync TRWhen TRCore.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation inp t := (ins ToClient t).

(** ** One event more *)
Lemma bad_snoc t e : BadEnd (t ++ [e]) <-> BadEnd t \/ exists i a z fin, Declares e i a z fin /\ ~ EndAt t i a z fin.
Proof.
  split.
  - intros (t1 & x & t2 & i & a & z & fin & E & D & N). destruct t2 as [|y t2 _] using rev_ind.
    + apply app_inj_tail in E as [-> ->]. right. exists i, a, z, fin. auto.
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. left. exists t1, x, t2, i, a, z, fin. auto.
  - intros [B|(i & a & z & fin & D & N)]; [now apply bad_stays|exact (bad_when _ _ [] _ _ _ _ D N)].
Qed.
Lemma quiet_snoc t e : Quiet t -> (inp [e] = [] \/ seen t = EOpen) -> Quiet (t ++ [e]).
Proof.
  intros Q H t1 t2 E S. destruct t2 as [|y t2 _] using rev_ind; [reflexivity|]. rewrite app_assoc in E. apply app_inj_tail in E as [-> <-]. rewrite ins_app, (Q _ _ eq_refl S). destruct H as [H|H]; [exact H|]. rewrite seen_app in H by congruence. congruence.
Qed.

Section System.
(** One request, and the octets that the origin sends for it. *)
Variables (q : request) (qtx txt : bytes).
Hypothesis Qtx : qtx <> [].
Hypothesis Txt : txt <> [].
(** How the client tells that a response is whole: from what has come in,
    and whether the connection has ended.  Any rule at all. *)
Variable rule : bytes -> bool -> option (response * nat).
Record ex := Ex { x_in : nat; x_over : bool; x_said : option (nat * bool * nat) }.
Inductive mv := MPiece (n : nat) | MOver | MRead (r : response) (z : nat).
Inductive Step : ex -> mv -> ex -> Prop :=
| S_piece k n w : 0 < n -> k + n <= len txt -> Step (Ex k false w) (MPiece n) (Ex (k + n) false w)
| S_over k w : Step (Ex k false w) MOver (Ex k true w)
| S_read k c r z : rule (firstn k txt) c = Some (r, z) -> 0 < z <= k -> Step (Ex k c None) (MRead r z) (Ex k c (Some (k, c, z))).
Definition turn_of (e : ex) (m : mv) : turn := match m with
  | MPiece n => Turn [] [(0, XcArrive (slice (x_in e) n txt))] []
  | MOver => Turn [] [(0, XcEnd EFin)] []
  | MRead r z => Turn [Hear 0 z] [(0, XcRead 0 r 0 z true MSend)] [] end.
Definition opening : turn := Turn [Write 0 0 (len qtx); Begin 0 (len qtx); End 0; Say 0 0 (len txt)]
  [(0, XcStart 0 q qtx 0); (0, XcWrite qtx); (0, XsArrive qtx); (0, XsTake 0 (HFSeq.Took q) 0 (len qtx) Reading false)] [].
Inductive Realizes : ex -> hist -> Prop :=
| Re_start : Realizes (Ex 0 false None) [opening]
| Re_more e h m e' : Realizes e h -> Step e m e' -> Realizes e' (h ++ [turn_of e m]).
(** The framing says so too (RFC 9112 6.3): of the first [k] octets, the
    first [z] are one whole final response, the end of the connection
    counted if it was seen. *)
Definition Whole (k : nat) (c : bool) (z : nat) : Prop := 0 < z <= k /\ exists r cn, Resp rlenient c (req_method q) (firstn k txt) r (skipn z (firstn k txt)) cn /\ is_final q r = true.

Record Inv (e : ex) (h : hist) (s : state) : Prop := {
  in_real : Actual h s; in_le : x_in e <= len txt;
  in_back : len (p_back (st_pipe s 0)) = len txt;
  in_heard : p_heard (st_pipe s 0) = match x_said e with Some (_, _, z) => [(0, z)] | None => [] end;
  in_hpos : p_hpos (st_pipe s 0) = match x_said e with Some (_, _, z) => z | None => 0 end;
  in_out : st_out s = []; in_convs : convs h = []; in_wire : forall c, c <> 0 -> wire c h = [];
  in_copies : forall i c x n, ~ In (Copy i c x n) (deeds h);
  in_eps : p_eps (st_pipe s 0) = [(0, len qtx)]; in_lab : forall p A, nth_error (p_back (st_pipe s 0)) p = Some A -> A = slice 0 (len qtx) (p_up (st_pipe s 0)); in_up : p_up (st_pipe s 0) = repeat 0 (len qtx);
  in_ids : sent_ids 0 (st_log s) = [0]; in_reads : forall k y, nth_error (reads_in (wire 0 h)) k = Some y -> rd_owner y = 0 /\ k = 0; in_bound : BoundaryOK s;
  in_ins : inp (wire 0 h) = firstn (x_in e) txt; in_seen : seen (wire 0 h) = if x_over e then EFin else EOpen;
  in_req : request_at (wire 0 h) 0 q; in_quiet : Quiet (wire 0 h);
  in_level : forall x, In x (wire 0 h) -> (forall i gs, x <> XsSwitch i gs) /\ (forall i r a z fin, x <> XcRead i r a z fin MSwitched) /\ forall i st a z fin, x <> XcSkip i st a z fin MSwitched;
  in_bad : BadEnd (wire 0 h) <-> match x_said e with Some (k, c, z) => ~ Whole k c z | None => False end }.
Lemma whole_end (t : list xev) (k : nat) (c : bool) (z : nat) : k <= len txt -> inp t = firstn k txt -> seen t = (if c then EFin else EOpen) -> request_at t 0 q -> Quiet t -> (EndAt t 0 0 z true <-> Whole k c z).
Proof.
  intros Lk I S Rq Qu. assert (F : finished (seen t) = c) by (rewrite S; now destruct c). assert (Li : len (inp t) = k) by (rewrite I, length_firstn; lia). split.
  - intros H. apply (end_there _ _ _ _ _ Qu) in H as (q' & r & cn & [A B C] & E). unfold request_at in *. rewrite Rq in A. injection A as <-. rewrite F, I in C. cbn [skipn] in C. split; [lia|]. exists r, cn. auto.
  - intros (L & r & cn & Rs & Fi). exists t, []. split; [now rewrite app_nil_r|]. split; [exact (start_stays [] t 0 0 St_first)|]. exists q, r, cn. split; [|now symmetry]. constructor; [exact Rq|lia|]. rewrite F, I. exact Rs.
Qed.
Lemma slice_on k n (x : bytes) : firstn (k + n) x = firstn k x ++ slice k n x.
Proof. unfold slice. rewrite <- (firstn_skipn k (firstn (k + n) x)) at 1. rewrite firstn_firstn, firstn_skipn_comm. f_equal; f_equal; lia. Qed.
Lemma opened : exists s, Inv (Ex 0 false None) [opening] s.
Proof.
  assert (Lq : 0 < len qtx) by (destruct qtx; [contradiction|cbn; lia]). assert (Lt : 0 < len txt) by (destruct txt; [contradiction|cbn; lia]). set (n := len qtx) in *. set (m := len txt) in *.
  set (l := [Sent 0 0 0 n; Began 0 0 0; Consumed 0 0 n; Answered 0 0 0 m]).
  assert (P : exists s, account [opening] = Some s /\ st_log s = l /\ st_out s = [] /\ p_eps (st_pipe s 0) = [(0, n)] /\ (forall c, c <> 0 -> st_pipe s c = Pipe [] 0 [] [] 0 []) /\ len (p_back (st_pipe s 0)) = m /\ p_heard (st_pipe s 0) = [] /\ p_hpos (st_pipe s 0) = 0 /\ (forall p B, nth_error (p_back (st_pipe s 0)) p = Some B -> B = slice 0 n (p_up (st_pipe s 0))) /\ p_up (st_pipe s 0) = repeat 0 n).
  { unfold account, deeds, opening. cbn [flat_map tn_acts app]. fold n m. cbn [play negb orb true_put does start st_pipe st_out st_log st_read p_up p_pos p_eps p_back p_hpos p_heard List.length app Nat.add].
    rewrite (proj2 (Nat.ltb_lt _ _) Lq).
    repeat (cbn [does st_pipe st_out st_log st_read p_up p_pos p_eps p_back p_hpos p_heard List.length app Nat.add nth_error andb]; rewrite ?set_same, ?repeat_length, ?Nat.leb_refl, ?(proj2 (Nat.ltb_lt _ _) Lq), ?(proj2 (Nat.ltb_lt _ _) Lt)).
 eexists. split; [reflexivity|]. cbn [st_log st_out st_pipe]. rewrite ?set_same. cbn [p_eps p_back p_heard p_hpos app]. rewrite ?repeat_length.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros c N; now rewrite !(set_other _ _ _ _ N)|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    cbn [p_up]. intros p B E. apply nth_error_In, repeat_spec in E. exact E. }
  destruct P as (s & Q & Lg & O & Ep & El & Bk & Hd & Hp & Lb & Up). exists s.
  assert (A : Actual [opening] s).
  { change [opening] with ([] ++ [opening]). apply (Ac_more [] start); [constructor|exact Q| |intros v []]. rewrite Lg. intros c. cbn [app]. rewrite wire_one. destruct (Nat.eq_dec c 0) as [->|N]; [split; reflexivity|]. destruct c; [contradiction|split; reflexivity]. }
  constructor; cbn [x_in x_over x_said]; try assumption; try reflexivity; try lia.
  - intros c N. destruct c; [contradiction|reflexivity].
  - intros i c x k I. cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
  - now rewrite Lg.
  - intros k y N. destruct k; discriminate N.
  - split; [|split].
    + intros c j a k N. destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (El _ D) in N; destruct j; discriminate N]. rewrite Ep in N. destruct j as [|j]; [|destruct j; discriminate N]. injection N as <- <-. exists 0, n. rewrite Lg. now left.
    + intros c j a k i a' b N I K. destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (El _ D) in N; destruct j; discriminate N]. rewrite Ep in N. destruct j as [|j]; [|destruct j; discriminate N]. injection N as <- <-. rewrite Lg in I. destruct I as [I|I]; [injection I as <- <- <-; lia|]. cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
    + intros c j x a k i a' b C N I K. rewrite Lg in I, C. destruct I as [I|I]; [injection I as <- <- <- <-|cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I]. cbn in C. destruct C as [C|[C|[C|[C|[]]]]]; try discriminate C. injection C as <- <-. reflexivity.
  - intros t1 t2 E S. assert (Z : inp (wire 0 [opening]) = []) by reflexivity. rewrite E, ins_app in Z. now apply app_eq_nil in Z.
  - intros x I. cbn in I. repeat (destruct I as [<-|I]; [repeat split; intros; discriminate|]). destruct I.
  - split; [|intros []]. intros (t1 & x & t2 & i & a & z & fin & E & D & _). assert (I : In x (wire 0 [opening])) by (rewrite E; apply in_elt). cbn in I. repeat (destruct I as [<-|I]; [inversion D|]). destruct I.
Qed.
Theorem follow e h : Realizes e h -> exists s, Inv e h s.
Proof.
  induction 1 as [|e h m e' _ (s & I) St]; [exact opened|]. destruct I as [A Lk Bk Hd Hp O C W Cp Ep Lb Up Id Rd Bd Is Sn Rq Qu Lv Ba].
  assert (Wi : wire 0 (h ++ [turn_of e m]) = wire 0 h ++ map snd (tn_wire (turn_of e m))) by (rewrite wire_app, wire_one; destruct St; reflexivity).
  assert (We : forall c, c <> 0 -> wire c (h ++ [turn_of e m]) = []) by (intros c N; rewrite wire_app, wire_one, (W c N); destruct c; [contradiction|]; destruct St; reflexivity).
  assert (Cv : convs (h ++ [turn_of e m]) = []) by (rewrite convs_app, C; destruct St; reflexivity).
  assert (Co : forall i c x n, ~ In (Copy i c x n) (deeds (h ++ [turn_of e m]))).
  { intros i c x n I. rewrite deeds_app, deeds_one in I. apply in_app_or in I as [I|I]; [exact (Cp _ _ _ _ I)|]. destruct St; cbn in I; try contradiction. destruct I as [I|[]]. discriminate I. }
  destruct St as [k n w Ln Lb0|k w|k c r z Ru Lz]; cbn [x_in x_over x_said turn_of tn_wire tn_acts map snd] in *.
  - exists s. constructor; cbn [x_in x_over x_said]; rewrite ?Wi; try assumption.
    + eapply (Ac_more _ _ _ _ A); [reflexivity| |intros v []]. intros c. destruct (actual_tied _ _ A c) as [T1 T2]. destruct (Nat.eq_dec c 0) as [->|N]; [rewrite Wi|now rewrite (We _ N), T1, T2, (W _ N)].
      unfold begun_spans, read_spans, reads_in in *. rewrite begun_app, flat_map_app, !map_app, T1, T2. cbn. now rewrite !app_nil_r.
    + unfold reads_in in *. now rewrite flat_map_app, app_nil_r.
    + rewrite ins_app, Is, slice_on. cbn. now rewrite app_nil_r.
    + unfold seen in *. rewrite fold_left_app, Sn. reflexivity.
    + now apply request_stays.
    + apply quiet_snoc; [exact Qu|now right].
    + intros x I. apply in_app_or in I as [I|[<-|[]]]; [exact (Lv _ I)|repeat split; intros; discriminate].
    + rewrite bad_snoc, <- Ba. split; [intros [B|(i & a & z & fin & D & _)]; [exact B|inversion D]|now left].
  - exists s. constructor; cbn [x_in x_over x_said]; rewrite ?Wi; try assumption.
    + eapply (Ac_more _ _ _ _ A); [reflexivity| |intros v []]. intros c. destruct (actual_tied _ _ A c) as [T1 T2]. destruct (Nat.eq_dec c 0) as [->|N]; [rewrite Wi|now rewrite (We _ N), T1, T2, (W _ N)].
      unfold begun_spans, read_spans, reads_in in *. rewrite begun_app, flat_map_app, !map_app, T1, T2. cbn. now rewrite !app_nil_r.
    + unfold reads_in in *. now rewrite flat_map_app, app_nil_r.
    + rewrite ins_app, Is. cbn. now rewrite app_nil_r.
    + unfold seen in *. rewrite fold_left_app, Sn. reflexivity.
    + now apply request_stays.
    + apply quiet_snoc; [exact Qu|now left].
    + intros x I. apply in_app_or in I as [I|[<-|[]]]; [exact (Lv _ I)|repeat split; intros; discriminate].
    + rewrite bad_snoc, <- Ba. split; [intros [B|(i & a & z & fin & D & _)]; [exact B|inversion D]|now left].
  - destruct s as [f o l rd]. cbn [st_pipe st_out st_log] in *.
    assert (Pl : play true (St f o l rd) [Hear 0 z] = Some (St (set f 0 (Pipe (p_up (f 0)) (p_pos (f 0)) (p_eps (f 0)) (p_back (f 0)) (0 + z) ([] ++ [(0, 0 + z)]))) o (l ++ [Read_ 0 0 0 (0 + z)]) rd)).
    { cbn [play negb orb true_put does]. rewrite Hp, Hd, Bk, (proj2 (Nat.ltb_lt _ _) (proj1 Lz)), (proj2 (Nat.leb_le _ _)) by lia. reflexivity. }
    assert (Nr : read_at 0 l = []). { pose proof (one_key _ _ 0 A) as K. cbn [st_pipe] in K. rewrite Hd in K. destruct (actual_tied _ _ A 0) as [_ T2]. cbn [st_log] in T2. rewrite T2. unfold read_spans in *. destruct (reads_in (wire 0 h)); [reflexivity|discriminate K]. }
    match type of Pl with _ = Some ?s => exists s end.
    constructor; cbn [x_in x_over x_said st_pipe st_out st_log]; rewrite ?set_same, ?Wi; cbn [p_eps p_back p_heard p_hpos p_up]; try assumption; try reflexivity.
    + eapply (Ac_more _ _ _ _ A); [exact Pl| |intros v []]. intros c0. cbn [st_log]. destruct (actual_tied _ _ A c0) as [T1 T2]. cbn [st_log] in *. unfold sent_at, read_at in *. rewrite !flat_map_app. destruct (Nat.eq_dec c0 0) as [->|N].
      * rewrite Wi. unfold begun_spans, read_spans, reads_in in *. rewrite begun_app, flat_map_app, !map_app, T1, T2. cbn. rewrite ?app_nil_r. split; reflexivity.
      * rewrite (We _ N), T1, T2, (W _ N). destruct c0; [contradiction|]. split; reflexivity.
    + unfold sent_ids in *. cbn [st_log] in Id. rewrite flat_map_app, Id. reflexivity.
    + intros k0 y N. unfold read_spans in *. pose proof (one_key _ _ 0 A) as K. cbn [st_pipe] in K. rewrite Hd in K. unfold read_spans in K. symmetry in K. apply map_eq_nil in K. unfold reads_in in *. rewrite flat_map_app, K in N. cbn in N. destruct k0 as [|k0]; [injection N as <-; auto|destruct k0; discriminate N].
    + destruct Bd as (B1 & B2 & B3). assert (Pi : forall c0, p_eps (set f 0 (Pipe (p_up (f 0)) (p_pos (f 0)) (p_eps (f 0)) (p_back (f 0)) (0 + z) ([] ++ [(0, 0 + z)])) c0) = p_eps (f c0)). { intros c0. destruct (Nat.eq_dec c0 0) as [->|N]; [now rewrite set_same|now rewrite (set_other _ _ _ _ N)]. }
      split; [|split]; cbn [st_pipe st_log] in *.
      * intros c0 j a m N. cbn [st_pipe] in N. rewrite Pi in N. destruct (B1 _ _ _ _ N) as (i & b & I). exists i, b. apply in_or_app. now left.
      * intros c0 j a m i a' b N I K. cbn [st_pipe] in N. rewrite Pi in N. apply in_app_or in I as [I|[I|[]]]; [exact (B2 _ _ _ _ _ _ _ N I K)|discriminate I].
      * intros c0 j x a m i a' b C0 N I K. cbn [st_pipe] in N. rewrite Pi in N. apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. apply in_app_or in C0 as [C0|[C0|[]]]; [|discriminate C0]. exact (B3 _ _ _ _ _ _ _ _ C0 N I K).
    + rewrite ins_app, Is. cbn. now rewrite app_nil_r.
    + unfold seen in *. rewrite fold_left_app, Sn. cbn. now destruct c.
    + now apply request_stays.
    + apply quiet_snoc; [exact Qu|now left].
    + intros x I. apply in_app_or in I as [I|[<-|[]]]; [exact (Lv _ I)|repeat split; intros; discriminate].
    + rewrite bad_snoc. pose proof (whole_end _ _ c z Lk Is Sn Rq Qu) as H. split.
      * intros [B|(i & a & z' & fin & D & N)]; [destruct (proj1 Ba B)|]. inversion D; subst. tauto.
      * intros N. right. exists 0, 0, z, true. split; [constructor|tauto].
Qed.
(** The core refuses exactly the executions in which the client read what
    is not a whole response (SD2-06). *)
Theorem whole_core e h : Realizes e h -> match x_said e with Some (k, c, z) => Whole k c z | None => True end -> Core h.
Proof.
  intros R H. destruct (follow _ _ R) as (s & [A Lk Bk Hd Hp O C W Cp Ep Lb Up Id Rd Bd Is Sn Rq Qu Lv Ba]). pose proof (actual_account _ _ A) as Q. constructor.
  - exists s. auto.
  - exists s. split; [exact Q|]. intros i B I. rewrite O in I. destruct I.
  - exists s. split; [exact Q|]. intros v I. rewrite C in I. destruct I.
  - intros (e1 & e2 & e3 & i & c & x & n & x' & n' & E & _). apply (Cp i c x n). rewrite E. apply in_elt.
  - intros v I. apply committed_in in I. rewrite C in I. destruct I.
  - intros c (t1 & x & t2 & i & m & E & T & N). destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (W _ D) in E; destruct t1; discriminate E]. assert (Ix : In x (wire 0 h)) by (rewrite E; apply in_elt). destruct (Lv _ Ix) as (_ & V1 & V2). apply N. split.
    + intros ->. destruct T as [(r & a & z & T)|(st & a & z & T)]; [destruct (V1 _ _ _ _ _ T)|destruct (V2 _ _ _ _ _ T)].
    + intros (gs & J). destruct (proj1 (Lv (XsSwitch i gs) ltac:(rewrite E; apply in_or_app; now left)) i gs eq_refl).
  - exists s. split; [exact Q|]. intros c k y p B N Lp Eb. destruct (Nat.eq_dec c 0) as [->|D]; [|rewrite (W _ D) in N; destruct k; discriminate N].
    destruct (Rd _ _ N) as [E1 ->]. rewrite E1, Id. apply Lb in Eb as ->. assert (Lq : 0 < len qtx) by (destruct qtx; [contradiction|cbn; lia]). rewrite Up. unfold slice. cbn [skipn]. rewrite firstn_all2 by (rewrite repeat_length; lia).
    split; [destruct (len qtx); [lia|discriminate]|]. intros a i I [= <-]. now apply repeat_spec in I.
  - intros c. destruct (Nat.eq_dec c 0) as [->|D].
    + rewrite Ba. destruct (x_said e) as [[[k c] z]|]; tauto.
    + rewrite (W _ D). intros (t1 & x & t2 & i & a & z & fin & E & _). destruct t1; discriminate E.
Qed.
Theorem core_end e h : Realizes e h -> (~ Core h <-> exists k c z, x_said e = Some (k, c, z) /\ ~ Whole k c z).
Proof.
  intros R. pose proof (whole_core _ _ R) as F. destruct (follow _ _ R) as (s & I). pose proof (in_bad _ _ _ I) as Ba. split.
  - intros N. destruct (x_said e) as [[[k c] z]|]; [|destruct (N (F Logic.I))]. exists k, c, z. split; [reflexivity|]. intros Wh. exact (N (F Wh)).
  - intros (k & c & z & E & N) C. rewrite E in Ba. exact (co_ends _ C 0 (proj2 Ba N)).
Qed.
Corollary end_wrong e h k c z : Realizes e h -> x_said e = Some (k, c, z) -> ~ Whole k c z -> ~ Core h /\ ~ Sync2 h.
Proof.
  intros R E N. assert (X : ~ Core h) by (apply (core_end _ _ R); eauto). split; [exact X|]. intros S. destruct (follow _ _ R) as (s & I). apply X, sync2_core; [exists s; exact (in_real _ _ _ I)|exact S].
Qed.
(** Whatever the rule says too soon, too late or at the wrong place is
    met by some execution. *)
Theorem end_reached k c r z : k <= len txt -> rule (firstn k txt) c = Some (r, z) -> 0 < z <= k -> exists h, Realizes (Ex k c (Some (k, c, z))) h.
Proof.
  intros L Ru Lz. assert (E0 : exists h, Realizes (Ex k false None) h). { eexists. exact (Re_more _ _ _ _ Re_start (S_piece 0 k None ltac:(lia) L)). }
  assert (E1 : exists h, Realizes (Ex k c None) h). { destruct E0 as (h & R). destruct c; [eexists; exact (Re_more _ _ _ _ R (S_over k None))|now exists h]. }
  destruct E1 as (h & R). eexists. exact (Re_more _ _ _ _ R (S_read k c r z Ru Lz)).
Qed.
Definition Sound_ : Prop := forall k c r z, k <= len txt -> rule (firstn k txt) c = Some (r, z) -> 0 < z <= k -> Whole k c z.
Theorem sound_core e h : Sound_ -> Realizes e h -> Core h.
Proof.
  intros S R. apply (whole_core _ _ R). enough (H : x_in e <= len txt /\ match x_said e with Some (k, c, z) => Whole k c z | None => True end) by exact (proj2 H).
  induction R as [|e h m e' _ [IH1 IH2] St]; [split; [cbn; lia|exact Logic.I]|]. destruct St as [k n w Ln Lb0|k w|k c r z Ru Lz]; cbn [x_in x_said] in *; (split; [assumption|]); try assumption. exact (S _ _ _ _ IH1 Ru Lz).
Qed.
End System.
