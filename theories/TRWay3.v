(** * SD-2.0-X (SD2-F53): what [TRExact3] asks of an HTTP/3 connection

    Three things are supposed there of an execution besides that it is one:
    a section is decoded one way ([One_way]), a reader is done reading when
    it takes a message for whole ([Done_then]), and no frame is empty
    ([Full_frames]).  Here each is left out by itself.

    - Without [One_way] or [Done_then] a reader may contradict itself over
      octets that its peer wrote as no message at all: the core fails and
      there is no desync ([twice_], [after_]).  Over a message that was
      written there is one whatever the reader does ([TRBreach3.self_put]).
      So neither is needed where every frame that was written is one of a
      message, and its writer says what each section is ([all_put],
      [exact_all]).
    - Without [Full_frames] there may be a desync with the core holding
      ([empty_]): the message that is lost has no octets.
    - Two of them come from rules below these.  A reader that has learnt of
      the end before it takes a message for whole, and reads no empty
      frame, is done ([done_from]); a frame that is in the wire format is
      not empty ([full_from]).
    - [ghost_]: all three hold, and a client takes for its response what the
      server wrote in frames of an unknown type.  The core holds and there
      is no desync: neither says anything of a message that was never
      written. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require HFXH2Front.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync TRDesyncThree TRExact3 TRBreach TRBreach3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Where every frame is one of a message *)
Definition All_put (t : list cev) : Prop := forall up i j x, is_req i -> nth_error (said (wr up) i (xs t)) j = Some x -> of_message (snd x) = true /\ (forall b, snd x = UFrame (FHeaders b) -> written (wr up) i (xs t) j <> None).
Lemma stop_place d l : forall a n z, (forall j x, nth_error l j = Some x -> of_message (snd x) = true) -> z = a -> stop z (place a n d l) = a + len (octets l).
Proof.
  induction l as [|[txt u] l IH]; intros a n z H ->; [cbn; lia|]. pose proof (H 0 _ eq_refl) as M. cbn in M. assert (E : stop (a + len txt) (place (a + len txt) (S n) d l) = a + len txt + len (octets l)) by (apply IH; [intros j x N; exact (H (S j) x N)|reflexivity]).
  change (octets ((txt, u) :: l)) with (txt ++ octets l). rewrite length_app. destruct u as [ty|[]|c|f]; try discriminate M; cbn [place stop]; lia.
Qed.
Lemma cover d l : forall a n p, (forall j x, nth_error l j = Some x -> of_message (snd x) = true /\ (forall b, snd x = UFrame (FHeaders b) -> d (n + j) <> None)) -> a <= p < a + len (octets l) ->
  exists k f z la h, nth_error (spans3 false 0 (place a n d l)) k = Some (f, z, la, h) /\ f <= p < z /\ (la = true -> z = a + len (octets l)).
Proof.
  induction l as [|[txt u] l IH]; intros a n p H L; [cbn in L; lia|]. destruct (H 0 _ eq_refl) as [M D]. cbn in M, D. change (octets ((txt, u) :: l)) with (txt ++ octets l) in *. rewrite length_app in *.
  assert (St : stop (a + len txt) (place (a + len txt) (S n) d l) = a + len txt + len (octets l)) by (apply stop_place; [intros j x N; exact (proj1 (H (S j) x N))|reflexivity]).
  assert (Rest : a + len txt <= p -> exists k f z la h, nth_error (spans3 false 0 (place (a + len txt) (S n) d l)) k = Some (f, z, la, h) /\ f <= p < z /\ (la = true -> z = a + (len txt + len (octets l)))).
  { intros Lp. destruct (IH (a + len txt) (S n) p) as (k & f & z & la & h & N & F & Z); [intros j x N; replace (S n + j) with (n + S j) by lia; exact (H (S j) x N)|lia|]. exists k, f, z, la, h. split; [exact N|]. split; [exact F|]. intros Q. specialize (Z Q). lia. }
  destruct u as [ty|[b|b| | | | | | |]|c|f]; try discriminate M; cbn [place spans3].
  all: try (exists 0; eexists _, _, _, _; split; [reflexivity|]; split; [lia|intros _; lia]).
  all: rewrite Nat.add_0_r in D; destruct (d n) as [fs|] eqn:Dn; [|now destruct (D _ eq_refl)]; destruct (HFXH2Front.interim_fields fs); [|exists 0; eexists _, _, _, _; split; [reflexivity|]; split; [lia|intros _; lia]].
  all: destruct (Nat.le_gt_cases (a + len txt) p) as [Q|Q]; [destruct (Rest Q) as (k & f & z & la & h & N & F & Z); exists (S k), f, z, la, h; auto|exists 0; eexists _, _, _, _; split; [reflexivity|]; split; [lia|discriminate]].
Qed.
Lemma stop_high d l : forall a n z b, z <= b -> a + len (octets l) <= b -> stop z (place a n d l) <= b.
Proof.
  induction l as [|[txt u] l IH]; intros a n z b Z L; [exact Z|]. change (octets ((txt, u) :: l)) with (txt ++ octets l) in L. rewrite length_app in L. destruct u as [ty|[]|c|f]; cbn [place stop]; apply IH; lia.
Qed.
Lemma msgs_high up d l b : forall a n f z la h, a + len (octets l) <= b -> In (f, z, la, h) (msgs up false 0 (place a n d l)) -> z <= b.
Proof.
  destruct up; cbn [msgs].
  - intros a n f z la h L I. destruct (place a n d l) as [|[[a0 z0] p0] r] eqn:E; [destruct I|]. destruct I as [I|[]]. injection I as <- <- _ _. pose proof (stop_high d l a n a b ltac:(lia) L) as S. rewrite E in S. cbn [stop] in S. lia.
  - induction l as [|[txt u] l IH]; intros a n f z la h L I; [destruct I|]. change (octets ((txt, u) :: l)) with (txt ++ octets l) in L. rewrite length_app in L. specialize (IH (a + len txt) (S n)). pose proof (stop_high d l (a + len txt) (S n) (a + len txt) b ltac:(lia) ltac:(lia)) as Sh.
    destruct u as [ty|[x|x| | | | | | |]|c|g]; cbn [place spans3] in I; try exact (IH _ _ _ _ ltac:(lia) I).
    + destruct I as [I|[]]. injection I as _ <- _ _. lia.
    + destruct (d n) as [fs|]; [|destruct I]. destruct (HFXH2Front.interim_fields fs); destruct I as [I|I]; try (injection I as _ <- _ _; lia); [exact (IH _ _ _ _ ltac:(lia) I)|destruct I].
Qed.
Lemma heard_less t s up i t1 t2 : CRun t s -> t = t1 ++ t2 -> len (octets (heard (rdr up) i (xs t1))) <= len (octets (said (wr up) i (xs t))).
Proof. intros R E. destruct (read_octets _ _ (wr up) i (crun_x _ _ R)) as (z & Q). change (opposite (wr up)) with (rdr up) in Q. rewrite Q, length_app. rewrite E, xs_app, heard_app, octets_app, length_app. lia. Qed.
Theorem all_put t s : CRun t s -> All_put t -> Put_there t.
Proof.
  intros R Al up i c (Rq & _ & _ & _ & G) U. destruct (G U) as [G1 _]. unfold Some_unit in U.
  assert (Hi : c_to c <= len (octets (said (wr up) i (xs t)))).
  { inversion G1 as [| | | | | | |up0 i0 t1 t2 d f z l h _ E D I _|up0 i0 t1 t2 d f z l h _ E D I _| |]; subst up0 i0.
    - pose proof (heard_less _ _ up i _ _ R E) as Hl. etransitivity; [exact (msgs_high _ _ _ _ 0 0 _ _ _ _ (le_n _) I)|exact Hl].
    - pose proof (heard_less _ _ up i _ _ R E) as Hl. apply In_nth_error in I as (k & N). apply ended3 in N as [_ N]. apply nth_error_In in N. etransitivity; [exact (msgs_high _ _ _ _ 0 0 _ _ _ _ (le_n _) N)|exact Hl]. }
  unfold full3, wrote3. set (l := said (wr up) i (xs t)) in *.
  assert (Q : exists k f z la h, nth_error (msgs up false 0 (place 0 0 (written (wr up) i (xs t)) l)) k = Some (f, z, la, h) /\ f <= c_from c < z /\ (la = true -> z = 0 + len (octets l))).
  { destruct up; [|apply (cover _ l 0 0); [intros j x N; exact (Al false i j x Rq N)|lia]]. cbn [msgs]. pose proof (stop_place (written AtClient i (xs t)) l 0 0 0 (fun j x N => proj1 (Al true i j x Rq N)) eq_refl) as St. change (wr true) with AtClient in *.
    destruct (place 0 0 (written AtClient i (xs t)) l) as [|[[a0 z0] p0] r]; cbn [stop] in St; [lia|]. exists 0; eexists _, _, _, _. split; [reflexivity|]. rewrite Nat.add_0_r. split; [lia|auto]. }
  destruct Q as (k & f & z & la & h & N & F & Z). exists k, f, z, la, h. split; [exact N|]. split; [exact F|]. intros _ La _. rewrite (Z La). exact Hi.
Qed.
Theorem exact_all t s : CRun t s -> Full_frames t -> All_put t -> (Breach (Conn3 t) <-> Desync (deeds3 t)) /\ (Core (Conn3 t) <-> ~ Desync (deeds3 t)).
Proof. intros R Ff Al. pose proof (all_put _ _ R Al) as Pt. split; [exact (breach3_put _ _ R Ff Pt)|exact (core3_put _ _ R Ff Pt)]. Qed.

(** ** Two of the three, from what is below them *)
Theorem full_from t : (forall w i x, In x (said w i (xs t)) -> exists p k, read_unit p k (fst x) = Some (snd x, [])) -> Full_frames t.
Proof. intros H w i x I E. destruct (H _ _ _ I) as (p & k & Q). rewrite E in Q. exact (unit_nonempty _ _ _ _ Q). Qed.
Lemma heard_later who i t2 : forall t1 s s', CRun t1 s -> CRun (t1 ++ t2) s' -> Drained s (opposite who) i -> octets (heard who i (xs t2)) = [].
Proof.
  intros t1 s s' R R' Dr. assert (Dr' : Drained s' (opposite who) i /\ x_txt s' (opposite who) i = x_txt s (opposite who) i).
  { revert s' R'. induction t2 as [|e t2 IH] using rev_ind; intros s' R'.
    - rewrite app_nil_r in R'. now rewrite (xrun_det _ _ _ (crun_x _ _ R') (crun_x _ _ R)).
    - rewrite app_assoc in R'. destruct (crun_last _ _ _ R') as (s0 & R0 & S). destruct (IH _ R0) as [D0 T0]. destruct S as [e s1 S| |]; [|auto|auto]. split; [exact (drained_step _ _ _ _ _ _ (crun_x _ _ R0) S D0)|].
      rewrite <- T0. destruct D0 as [Fi _]. inversion S; subst; cbn [x_txt]; auto. destruct (lane_cases who0 (opposite who) sid i) as [(_ & -> & ->)|(_ & N)]; [congruence|now rewrite at_lane_there]. }
  destruct Dr' as [[_ T'] Tx]. destruct Dr as [_ T]. pose proof (carried _ _ (crun_x _ _ R) (opposite who) i) as C. pose proof (carried _ _ (crun_x _ _ R') (opposite who) i) as C'.
  pose proof (ca_took _ _ _ _ C) as K. pose proof (ca_took _ _ _ _ C') as K'. rewrite opposite_twice in *. rewrite xs_app, heard_app, octets_app, length_app in K'. rewrite Tx in T'. apply length_zero_iff_nil. lia.
Qed.
Theorem done_from t s : CRun t s -> Prompted t -> (forall w i x, In x (heard w i (xs t)) -> fst x <> []) -> Done_then t.
Proof.
  intros R P Ne w i t1 t2 E. pose proof (P _ _ _ _ E) as Pe. subst t. destruct (crun_split _ _ _ R) as (s1 & R1). pose proof (heard_later _ _ (CDone w i :: t2) _ _ _ R1 R (end_grounds _ _ _ _ R1 Pe)) as H. change (xs (CDone w i :: t2)) with (xs t2) in H.
  destruct (heard w i (xs t2)) as [|x l] eqn:El; [reflexivity|exfalso]. apply (Ne w i x).
  - rewrite xs_app, heard_app. apply in_or_app. right. change (xs (CDone w i :: t2)) with (xs t2). rewrite El. now left.
  - cbn in H. now apply app_eq_nil in H.
Qed.

(** ** Each left out *)
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
From Stdlib Require String. Import String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
(** Where on every half nothing was written that is a message, or nothing
    was read, there is no desync. *)
Lemma apart t : (forall up i, msgs up false 0 (full3 t up i) = [] \/ heard (rdr up) i (xs t) = []) -> ~ Desync (deeds3 t).
Proof.
  intros H. assert (No : forall up i x d t1 t2 m, In x (msgs up false 0 (full3 t up i)) -> t = t1 ++ t2 -> In m (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> False).
  { intros up i x d t1 t2 m I E J. destruct (H up i) as [Q|Q]; [rewrite Q in I; destruct I|]. rewrite E, xs_app, heard_app in Q. apply app_eq_nil in Q as [Q _]. rewrite Q in J. destruct up; destruct J. }
  assert (En : forall up l m, In m (msgs up true 0 l) -> exists m', In m' (msgs up false 0 l)). { intros up l [[[f z] la] h] I. apply In_nth_error in I as (k & N). apply ended3 in N as [_ N]. exists (f, z, la, negb la); exact (nth_error_In _ _ N). }
  assert (P : forall up i a z e, deeds3 t (Put (i, up) a z e) -> exists x, In x (msgs up false 0 (full3 t up i))) by (intros up i a z e Q; inversion Q; subst; eauto).
  assert (G : forall up i a z v, deeds3 t (Got (i, up) a z v) -> exists d t1 t2 m, t = t1 ++ t2 /\ In m (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1))))).
  { intros up i a z v Q. inversion Q as [| | | | | | |up0 i0 t1 t2 d f z0 la h _ E D I _|up0 i0 t1 t2 d f z0 la h _ E D I _| |]; subst up0 i0; [eauto 7|]. destruct (En _ _ _ I) as (m & J). exists d, t1, (CDone (rdr up) i :: t2), m. auto. }
  intros [D|[D|[D|D]]].
  - assert (Q : exists l a z e a' z' v, deeds3 t (Put l a z e) /\ deeds3 t (Got l a' z' v)) by (destruct D; eauto 10). destruct Q as ([i up] & a & z & e & a' & z' & v & A & B). apply P in A as (x & I). apply G in B as (d & t1 & t2 & m & E & J). eauto.
  - exact (proj1 (by_stream t) D).
  - destruct D as [m q n n' M A U N|l a z e p n A Lp M U|m r q q' q0 A|m r q q' A|m r q A]; try (inversion A; fail).
    + inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
    + inversion U as [| | | | | | | | | |i t1 t2 d f z0 la h p0 _ E D I _]; subst. apply P in A as (x & J). eauto.
  - destruct D as ([[i up] a] & x & y & A & B & _). inversion A; subst. inversion B as [| | | | | | | | |up0 i0 t1 t2 d f' z' la' h' _ E D I' _|]; subst. eauto.
Qed.
Definition say_u i txt b : cev := CX (XSay AtServer i txt (UFrame (FUnknown 1 b)) None).
Definition ok_fs : list field := fst (fst ans).
Definition hint_fs : list field := [(HFUri.B ":status", HFUri.B "103")].
Definition dec_as fs : cev := CX (XDec AtClient (Deliver (sec_ 0 blk_ok) fs None) 0).
(** The server writes 10 octets in frames of an unknown type; the client
    has them for a response, and then differs with itself. *)
Definition ghost_ : list cev := say_q 0 x61 qa ++ [say_u 0 head_t blk_ok; say_u 0 data_t (HFUri.B "abc"); fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0].
Definition after_ : list cev := say_q 0 x61 qa ++ [say_u 0 head_t blk_ok; say_u 0 data_t (HFUri.B "abc"); fin_ 0; come 0 10; get_h 0; dec_h 0; CDone AtClient 0; get_d 0].
Definition twice_ : list cev := say_q 0 x61 qa ++ [say_u 0 head_t blk_ok; fin_ 0; come 0 5; get_h 0; dec_h 0; dec_as hint_fs].
Lemma ghost_run : CRun ghost_ (state_ ghost_). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma after_run : CRun after_ (state_ after_). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma twice_run : CRun twice_ (state_ twice_). Proof. apply goes_. vm_compute. reflexivity. Qed.
Ltac apart_ := apply apart; intros up i; destruct i as [|i]; destruct up; first [left; vm_compute; reflexivity|right; vm_compute; reflexivity].
Lemma ghost_fine : ~ Desync (deeds3 ghost_). Proof. apart_. Qed.
Lemma after_fine : ~ Desync (deeds3 after_). Proof. apart_. Qed.
Lemma twice_fine : ~ Desync (deeds3 twice_). Proof. apart_. Qed.
Ltac full_ := apply full_right; vm_compute; reflexivity.
Ltac done_all := apply doneb_right; vm_compute; reflexivity.
Definition d_as (fs : list field) (j : nat) : option (list field) := match j with 0 => Some fs | _ => None end.
Lemma dec_is t fs s : In (XDec AtClient (Deliver s fs None) 0) (xs t) -> stream s = 0 -> Decodes AtClient 0 (xs t) (d_as fs).
Proof. intros I S [|j] fs' E; [injection E as <-|discriminate E]. eauto. Qed.
Theorem after_out : CRun after_ (state_ after_) /\ One_way after_ /\ Full_frames after_ /\ ~ Core (Conn3 after_) /\ ~ Desync (deeds3 after_).
Proof.
  split; [exact after_run|]. split; [one_way|]. split; [full_|]. split; [|exact after_fine]. intros [L _ _ _ _ _].
  assert (D : Decodes AtClient 0 (xs after_) (d_as ok_fs)) by (apply (dec_is _ _ (sec_ 0 blk_ok)); [vm_compute; tauto|reflexivity]).
  assert (A : Conn3 after_ (Says (claim3 true 0 false (0, 5, true, true)))). { refine (N_done after_ false 0 (firstn 8 after_) (skipn 9 after_) (d_as ok_fs) _ _ _ D _); [reflexivity|reflexivity|vm_compute; now left]. }
  assert (B : Conn3 after_ (Says (claim3 true 0 false (0, 10, true, false)))). { refine (N_read after_ false 0 after_ [] (d_as ok_fs) _ _ _ D _); [reflexivity|symmetry; apply app_nil_r|vm_compute; now left]. }
  destruct (L _ _ A B) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. destruct (W eq_refl) as [W' _]. cbn in W'. lia.
Qed.
Theorem twice_out : CRun twice_ (state_ twice_) /\ Done_then twice_ /\ Full_frames twice_ /\ ~ Core (Conn3 twice_) /\ ~ Desync (deeds3 twice_).
Proof.
  split; [exact twice_run|]. split; [done_all|]. split; [full_|]. split; [|exact twice_fine]. intros [L _ _ _ _ _].
  assert (D : Decodes AtClient 0 (xs twice_) (d_as ok_fs)) by (apply (dec_is _ _ (sec_ 0 blk_ok)); [vm_compute; tauto|reflexivity]).
  assert (D' : Decodes AtClient 0 (xs twice_) (d_as hint_fs)) by (apply (dec_is _ _ (sec_ 0 blk_ok)); [vm_compute; tauto|reflexivity]).
  assert (A : Conn3 twice_ (Says (claim3 true 0 false (0, 5, true, false)))). { refine (N_read twice_ false 0 twice_ [] (d_as ok_fs) _ _ _ D _); [reflexivity|symmetry; apply app_nil_r|vm_compute; now left]. }
  assert (B : Conn3 twice_ (Says (claim3 true 0 false (0, 5, false, true)))). { refine (N_read twice_ false 0 twice_ [] (d_as hint_fs) _ _ _ D' _); [reflexivity|symmetry; apply app_nil_r|vm_compute; now left]. }
  destruct (L _ _ A B) as (_ & _ & W & _); [split; [reflexivity|cbn; lia]|]. discriminate W.
Qed.
(** Nothing is out of step by the core or by [deeds3], and the client has a
    whole response that nobody wrote. *)
Theorem ghost_unseen : CRun ghost_ (state_ ghost_) /\ Prompted ghost_ /\ One_way ghost_ /\ Done_then ghost_ /\ Full_frames ghost_ /\ Core (Conn3 ghost_) /\ ~ Desync (deeds3 ghost_) /\
  msgs false false 0 (full3 ghost_ false 0) = [] /\ deeds3 ghost_ (Got (0, false) 0 10 true) /\ deeds3 ghost_ (Used ((0, false), 0) 0).
Proof.
  assert (O : One_way ghost_) by one_way. assert (Dt : Done_then ghost_) by done_all. assert (Ff : Full_frames ghost_) by full_.
  assert (D : Decodes AtClient 0 (xs ghost_) (d_as ok_fs)) by (apply (dec_is _ _ (sec_ 0 blk_ok)); [vm_compute; tauto|reflexivity]).
  split; [exact ghost_run|]. split; [apply promptb_right; vm_compute; reflexivity|]. split; [exact O|]. split; [exact Dt|]. split; [exact Ff|]. split; [exact (no_desync_exact _ _ ghost_run O Dt Ff ghost_fine)|]. split; [exact ghost_fine|]. split; [vm_compute; reflexivity|]. split.
  - refine (T_done ghost_ false 0 (removelast ghost_) [] (d_as ok_fs) 0 10 true true _ _ D _ _); [reflexivity|reflexivity|vm_compute; now left|lia].
  - refine (T_used ghost_ 0 ghost_ [] (d_as ok_fs) 0 10 true false 0 _ _ D _ _); [reflexivity|symmetry; apply app_nil_r|vm_compute; now left|lia].
Qed.
(** An interim response of no octets, and then the response.  The client
    begins with the second at the same place, and takes it for the last. *)
Definition empty_ : list cev := say_q 0 x61 qa ++ get_q 0 x61 qa ++ [CX (XSay AtServer 0 [] (UFrame (FHeaders blk_ok)) (Some hint_fs)); say_h 0; come 0 5; get_h 0; dec_h 0].
Lemma empty_run : CRun empty_ (state_ empty_). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma empty_else w i : i <> 0 -> said w i (xs empty_) = [] /\ heard w i (xs empty_) = [].
Proof. intros N. destruct i as [|i]; [now destruct N|]. destruct w; split; reflexivity. Qed.
Lemma empty_asked f : ~ Unasked_at empty_ 0 f.
Proof.
  intros (t1 & (txt & u & fs & t2 & E & _ & _) & H). unfold empty_, say_q, get_q, say_h, come, dec_h in E. cbn [app] in E. do 7 (destruct t1 as [|? t1]; [discriminate E|injection E as <- E]). apply H. eexists. split; [now left|reflexivity].
Qed.
Definition Plain_e (c : @claim nat line3) : Prop := Some_unit c -> c_from c = 0 /\ c_last c = true /\ c_ext c <> Broken /\ (c_line c = (0, true) /\ c_to c = 13 \/ c_line c = (0, false) /\ c_to c = 5 /\ c_ext c = Part).
Lemma empty_says c : Conn3 empty_ (Says c) -> Plain_e c.
Proof.
  intros H.
  assert (Sd : forall w i t1 t2, empty_ = t1 ++ t2 -> exists r, said w i (xs empty_) = said w i (xs t1) ++ r) by (intros w i t1 t2 E; exists (said w i (xs t2)); now rewrite E, xs_app, said_app).
  assert (Hd : forall w i t1 t2, empty_ = t1 ++ t2 -> exists r, heard w i (xs empty_) = heard w i (xs t1) ++ r) by (intros w i t1 t2 E; exists (heard w i (xs t2)); now rewrite E, xs_app, heard_app).
  assert (Wn : forall up i t1 t2 m, empty_ = t1 ++ t2 -> In m (msgs up false 0 (wrote3 up i empty_ t1)) -> i = 0 /\ (m = (0, 0, false, true) \/ up = true /\ m = (0, 13, true, false) \/ up = false /\ m = (0, 5, true, false))).
  { intros up i t1 t2 m E I. destruct (Sd (wr up) i _ _ E) as (r & Q). unfold wrote3 in I. destruct (Nat.eq_dec i 0) as [->|N]; [split; [reflexivity|]|rewrite (proj1 (empty_else _ _ N)) in Q; symmetry in Q; apply app_eq_nil in Q as [Q _]; rewrite Q in I; destruct up; destruct I].
    destruct up; cbn [wr] in *.
    - replace (said AtClient 0 (xs empty_)) with [(blocks (blk_ x61), UFrame (FHeaders (blk_ x61)))] in Q by (vm_compute; reflexivity). destruct (said AtClient 0 (xs t1)) as [|x l]; [destruct I|]. injection Q as <- Q. symmetry in Q. apply app_eq_nil in Q as [-> _]. vm_compute in I. destruct I as [<-|[]]. auto.
    - replace (said AtServer 0 (xs empty_)) with [(@nil byte, UFrame (FHeaders blk_ok)); (head_t, UFrame (FHeaders blk_ok))] in Q by (vm_compute; reflexivity). destruct (said AtServer 0 (xs t1)) as [|x l]; [destruct I|]. injection Q as <- Q. destruct l as [|x l]; [|injection Q as <- Q; symmetry in Q; apply app_eq_nil in Q as [-> _]]; vm_compute in I; repeat (destruct I as [<-|I]; [auto|]); destruct I. }
  assert (Rn : forall up i t1 t2 d m, empty_ = t1 ++ t2 -> Decodes (rdr up) i (xs empty_) d -> In m (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> i = 0 /\ (up = true /\ m = (0, 13, true, false) \/ up = false /\ m = (0, 5, true, false))).
  { intros up i t1 t2 d m E D I. destruct (Hd (rdr up) i _ _ E) as (r & Q). destruct (Nat.eq_dec i 0) as [->|N]; [split; [reflexivity|]|rewrite (proj2 (empty_else _ _ N)) in Q; symmetry in Q; apply app_eq_nil in Q as [Q _]; rewrite Q in I; destruct up; destruct I].
    destruct up; [change (rdr true) with AtServer in *|change (rdr false) with AtClient in *].
    - replace (heard AtServer 0 (xs empty_)) with [(blocks (blk_ x61), UFrame (FHeaders (blk_ x61)))] in Q by (vm_compute; reflexivity). destruct (heard AtServer 0 (xs t1)) as [|x l]; [destruct I|]. injection Q as <- Q. symmetry in Q. apply app_eq_nil in Q as [-> _]. vm_compute in I. destruct I as [<-|[]]. auto.
    - replace (heard AtClient 0 (xs empty_)) with [(head_t, UFrame (FHeaders blk_ok))] in Q by (vm_compute; reflexivity). destruct (heard AtClient 0 (xs t1)) as [|x l]; [destruct I|]. injection Q as <- Q. symmetry in Q. apply app_eq_nil in Q as [-> _]. cbn [place] in I. destruct (d 0) as [fs|] eqn:Df; [|destruct I].
      destruct (D _ _ Df) as (sc & f & J & _). vm_compute in J. repeat (destruct J as [J|J]; [try discriminate J|]); [|destruct J]. injection J as _ <- _. vm_compute in I. destruct I as [<-|[]]. auto. }
  assert (Nr : forall up i, ~ In (XReset (wr up) i) (xs empty_)) by (intros up i Q; vm_compute in Q; repeat (destruct Q as [Q|Q]; [discriminate Q|]); exact Q).
  assert (Wf : forall up i, In (XFin (wr up) i) (xs empty_) -> up = true) by (intros up i Q; destruct up; [reflexivity|]; vm_compute in Q; repeat (destruct Q as [Q|Q]; [discriminate Q|]); destruct Q).
  assert (Cn : forall w i, In (CDone w i) empty_ -> w = AtServer) by (intros w i Q; unfold empty_, say_q, get_q, say_h, come, get_h, dec_h in Q; cbn [app In] in Q; repeat (destruct Q as [Q|Q]; [first [discriminate Q|injection Q as <- _; reflexivity]|]); destruct Q).
  unfold Plain_e, Some_unit. inversion H as [up i t1 t2 m Rq E I|up i t1 t2 m Rq E I|up i t1 t2 f z Rq E Nf I|up i t1 t2 d m Rq E D I|up i t1 t2 d m Rq E D I| |]; subst c.
  - destruct (Wn _ _ _ _ _ E I) as (-> & [->|[(-> & ->)|(-> & ->)]]); cbn; intros U; try lia; repeat split; auto; discriminate.
  - assert (up = true) as -> by (apply (Wf up i); rewrite E, xs_app; apply in_or_app; right; now left). destruct m as [[[f z] la] h]. apply In_nth_error in I as (k & N). apply ended3 in N as [-> N]. apply nth_error_In in N. destruct (Wn _ _ _ _ _ E N) as (-> & [Q|[(_ & Q)|(Q & _)]]); try discriminate Q; injection Q; intros; subst; cbn in *; try lia; repeat split; auto; discriminate.
  - destruct (Nr up i). rewrite E, xs_app. apply in_or_app. right. now left.
  - destruct (Rn _ _ _ _ _ _ E D I) as (-> & [(-> & ->)|(-> & ->)]); cbn; intros U; repeat split; auto; discriminate.
  - assert (up = true) as -> by (assert (J : In (CDone (rdr up) i) empty_) by (rewrite E; apply in_or_app; right; now left); apply Cn in J; destruct up; [reflexivity|discriminate J]). destruct m as [[[f z] la] h]. apply In_nth_error in I as (k & N). apply ended3 in N as [-> N]. apply nth_error_In in N. destruct (Rn _ _ _ _ _ _ E D N) as (-> & [(_ & Q)|(Q & _)]); [injection Q; intros; subst; cbn in *; repeat split; auto; discriminate|discriminate Q].
Qed.
Theorem empty_out : CRun empty_ (state_ empty_) /\ One_way empty_ /\ Done_then empty_ /\ ~ Full_frames empty_ /\ Core (Conn3 empty_) /\ D_state (deeds3 empty_).
Proof.
  split; [exact empty_run|]. split; [one_way|]. split; [done_all|]. split; [intros F; apply (F AtServer 0 ([], UFrame (FHeaders blk_ok))); [vm_compute; now left|reflexivity]|]. split.
  - constructor.
    + intros c d A B M. destruct M as [El M]. pose proof (empty_says _ A ltac:(unfold Some_unit; lia)) as (Fa & La & Na & Ka). pose proof (empty_says _ B ltac:(unfold Some_unit; lia)) as (Fb & Lb & Nb & Kb).
      split; [intros x y X Y; rewrite (conn3_spot _ _ (fst (c_line c)) (snd (c_line c)) (c_from c) A ltac:(unfold c_at; now destruct (c_line c)) _ X), (conn3_spot _ _ (fst (c_line d)) (snd (c_line d)) (c_from d) B ltac:(unfold c_at; now destruct (c_line d)) _ Y); now rewrite El|].
      split; [congruence|]. split; [congruence|]. assert (Et : c_to c = c_to d) by (destruct Ka as [(K1 & K2)|(K1 & K2 & _)], Kb as [(K3 & K4)|(K3 & K4 & _)]; congruence). split; intros _; (split; [lia|assumption]).
    + intros m q c d x y An A B Ec Ed _ _ X Y. apply conn3_answers in An as (i & f & z & l & h & _ & _ & -> & -> & _). rewrite (conn3_spot _ _ _ _ _ A Ec _ X), (conn3_spot _ _ _ _ _ B Ed _ Y). reflexivity.
    + intros m q r _ Re. destruct (conn3_plain _ _ _ Re).
    + intros m c St A Ec Sc. apply conn3_stray in St as (i & f & z & l & h & _ & I & -> & U). exfalso. destruct (empty_says _ A Sc) as (_ & _ & _ & [(K & _)|(K & _)]); unfold c_at in Ec; rewrite K in Ec; injection Ec; intros; subst; try discriminate. exact (empty_asked _ U).
    + intros c d x A B _ _ _ Sc Sd _. pose proof (empty_says _ A Sc) as (Fa & _). pose proof (empty_says _ B Sd) as (Fb & _). lia.
    + intros m b b' A _. inversion A.
  - exists ((0, false), 0), Goes_on, Ends_. split; [refine (T_then_w empty_ false 0 0 0 false true _ _); [reflexivity|vm_compute; now left]|]. split; [|discriminate].
    refine (T_then_r empty_ false 0 empty_ [] (d_as ok_fs) 0 5 true false _ _ _ _ _); [reflexivity|symmetry; apply app_nil_r|apply (dec_is _ _ (sec_ 0 blk_ok)); [vm_compute; tauto|reflexivity]|vm_compute; now left|lia].
Qed.
