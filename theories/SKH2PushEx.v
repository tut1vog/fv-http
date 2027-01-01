(** * SK-Q7-T58, T60: connections with a push, computed

    One connection, [push_c].  The client GETs "/" on stream 1.  The server
    promises, on stream 1, the request of stream 2, answers on stream 1, and
    answers the promised request on stream 2.  The client then GETs on
    stream 3 and is answered.  Every frame is octets, and both ends conform
    at every level and under every reading ([push_conf]); what is promised
    may be promised, and each response is one to its request
    ([push_messages]).

    Put next to it:
    - [push_normal]: each response is made for the request of its stream
      once that is there, and the content of all three is used, that of
      stream 2 for the promised request: every prefix is without desync, in
      both readings.  So [SKH2PushDuty.push_safe] is not empty;
    - [push_before]: the pushed response is made before the promise is
      said, and said after it.  In the later reading nothing is wrong; in
      the earlier it is a desync.  No octet tells the two apart, and RFC
      9113 has no rule on it: which of them SD should have is to be settled
      with the definition (FS);
    - [push_reused]: what came on stream 2 is used for the client's own
      request on stream 3.  In both readings, and in SD 2.2 as it is, that
      is a desync, though RFC 9113 §8.4.2 and RFC 9111 may allow it (E3);
    - [push_refused]: on [refuse_c] the client cancels stream 2 after the
      promise.  The response to the request on stream 1 is used, and no
      prefix has a desync;
    - [plain_kept]: on [push_c], with nothing of stream 2 used, the
      execution is one of SD 2.2, with the same verdict.

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRUnits TRUnits2 TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack HFH2Examples TRSides FSJoinState SKH2Duty.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).

(** ** Both ends, computed *)
Definition reserve_of who (d : direction) (b : book) (q : nat) : option state := match advance who (view b q) d Reserve with
  | Some t => if (0 <? Z.of_nat q)%Z && (Z.of_nat q <=? 2147483647)%Z && (negb (allocate (view b q) t) ||
      (is_end (HFH2State.owner q) (initiator who d) && forallb (fun j => negb (is_end (HFH2State.owner j) (initiator who d)) || (j <? q)) (seen b))) then Some t else None
  | None => None end.
Lemma reserve_ok who d b q t : reserve_of who d b q = Some t -> Reserves who d b q t.
Proof.
  unfold reserve_of, Reserves. destruct (advance _ _ _ _) as [t'|] eqn:A; [|discriminate]. destruct (_ && _) eqn:C; [|discriminate]. intros [= ->].
  split; [reflexivity|]. apply andb_true_iff in C as [R C]. apply andb_true_iff in R as [R0 R1]. apply Z.ltb_lt in R0. apply Z.leb_le in R1. split; [unfold in_range; lia|]. intros Al. rewrite Al in C. cbn [negb orb] in C.
  apply andb_true_iff in C as [O F]. apply is_end_eq in O. rewrite forallb_forall in F.
  split; [split; [unfold in_range; lia|exact O]|]. intros j J W. specialize (F _ J). rewrite (proj2 (is_end_eq _ _) W) in F. cbn [negb orb] in F. apply Nat.ltb_lt in F. exact F.
Qed.
Definition psay1 who (p : peer) (i : nat) (x : item) : option peer := match x with
  | Bye g => if i =? 0 then Some p else None
  | Promise_ q _ => match who, view (p_book p) i, reserve_of Server Local (p_book p) q with
      | Server, Open, Some ReservedLocal | Server, HalfRemote, Some ReservedLocal => if Nat.odd i then Some (moved p q ReservedLocal (p_rst p)) else None | _, _, _ => None end
  | _ => match move_of who Local (p_book p) i x with
      | Some t => if is_idle (view (p_book p) i) && negb (is_none (p_bye p)) then None else Some (moved p i t (match x with Rst => i :: p_rst p | _ => p_rst p end))
      | None => None end end.
Lemma psay1_ok who p i x q : psay1 who p i x = Some q -> PSpeaks who p i x q.
Proof.
  assert (Old : match move_of who Local (p_book p) i x with Some t => if is_idle (view (p_book p) i) && negb (is_none (p_bye p)) then None else Some (moved p i t (match x with Rst => i :: p_rst p | _ => p_rst p end)) | None => None end = Some q -> PSpeaks who p i x q).
  { destruct (move_of _ _ _ _ _) as [t|] eqn:M; [|discriminate]. destruct (_ && _) eqn:C; [discriminate|]. intros [= <-]. constructor. apply Sp_item; [exact (move_moves _ _ _ _ _ _ M)|]. intros V. rewrite V in C. destruct (p_bye p); [discriminate C|reflexivity]. }
  destruct x as [[[f|r] fs|f d z|]| |g]; cbn [psay1]; try exact Old.
  - destruct who; [discriminate|]. destruct (view (p_book p) i) eqn:V; try discriminate; (destruct (reserve_of _ _ _ _) as [[]|] eqn:E; try discriminate); destruct (Nat.odd i) eqn:Od; try discriminate; intros [= <-]; (eapply PS_promise; [reflexivity|reflexivity|now apply Nat.odd_spec|rewrite V; auto|exact (reserve_ok _ _ _ _ _ E)]).
  - destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. intros [= <-]. constructor. now apply (Sp_bye _ _ _ _ g).
Qed.
(** Kept if it may be. *)
Definition pread1 who (p : peer) (i : nat) (x : item) : option (bool * peer) := match x with
  | Bye g => if (i =? 0) && (0 <=? last g)%Z && (last g <=? limit_of (p_bye p))%Z then Some (true, noted p g) else None
  | Promise_ q _ => match who, (match view (p_book p) i with Open | HalfLocal => true | Closed => existsb (Nat.eqb i) (p_rst p) | _ => false end), reserve_of Client Remote (p_book p) q with
      | Client, true, Some ReservedRemote => if Nat.odd i then Some (true, moved p q ReservedRemote (p_rst p)) else None | _, _, _ => None end
  | _ => match move_of who Remote (p_book p) i x with
      | Some t => Some (true, moved p i t (p_rst p))
      | None => match view (p_book p) i with Closed => if match x with Rst => true | _ => existsb (Nat.eqb i) (p_rst p) end then Some (false, p) else None | _ => None end end end.
Lemma mem_eqb i l : existsb (Nat.eqb i) l = true -> In i l.
Proof. intros E. apply existsb_exists in E as (z & I & E). apply Nat.eqb_eq in E as ->. exact I. Qed.
Lemma pread1_ok who p i x k q : pread1 who p i x = Some (k, q) -> PLearns who p i x k q.
Proof.
  assert (Old : is_promise x = false -> (match x with Rst | Msg _ => True | _ => False end) -> match move_of who Remote (p_book p) i x with Some t => Some (true, moved p i t (p_rst p))
      | None => match view (p_book p) i with Closed => if match x with Rst => true | _ => existsb (Nat.eqb i) (p_rst p) end then Some (false, p) else None | _ => None end end = Some (k, q) -> PLearns who p i x k q).
  { intros Np Kx. destruct (move_of _ _ _ _ _) as [t|] eqn:M; [intros [= <- <-]; constructor; [exact Np|]; apply Le_item; exact (move_moves _ _ _ _ _ _ M)|].
    destruct (view _ _) eqn:V; try discriminate. destruct x as [e| |g]; [|intros [= <- <-]; constructor; [exact Np|]; apply Le_late; auto|destruct Kx].
    destruct (existsb _ _) eqn:E; [|discriminate]. intros [= <- <-]. constructor; [exact Np|]. apply Le_late; [exact V|]. left. split; [exact (mem_eqb _ _ E)|reflexivity]. }
  destruct x as [[[f|r] fs|f d z|]| |g]; cbn [pread1]; try (exact (Old eq_refl I)).
  - destruct who; [|discriminate]. destruct (match view (p_book p) i with Open | HalfLocal => true | Closed => existsb (Nat.eqb i) (p_rst p) | _ => false end) eqn:V; [|discriminate]. destruct (reserve_of _ _ _ _) as [[]|] eqn:E; try discriminate. destruct (Nat.odd i) eqn:Od; [|discriminate]. intros [= <- <-].
    eapply PL_promise; [reflexivity|reflexivity|now apply Nat.odd_spec| |exact (reserve_ok _ _ _ _ _ E)]. destruct (view (p_book p) i); try discriminate V; auto. right. right. split; [reflexivity|exact (mem_eqb _ _ V)].
  - destruct (_ && _) eqn:C; [|discriminate]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C0 C1]. apply Nat.eqb_eq in C0 as ->. intros [= <- <-]. constructor; [reflexivity|]. apply (Le_bye _ _ _ _ g); auto. split; apply Z.leb_le; assumption.
Qed.
Record duo := Duo { d_i : ist; d_c : loc; d_s : loc }.
Definition d_of (s : duo) who : loc := match who with Client => d_c s | Server => d_s s end.
Definition d_put (s : duo) (i : ist) who (l : loc) : duo := match who with Client => Duo i l (d_s s) | Server => Duo i (d_c s) l end.
(** One end says a frame, its octets go, and the other end reads it. *)
Inductive move := Says_ (who : endpoint) (text : bytes) | Goes_ (who : endpoint) (n : nat) | Reads_ (who : endpoint) (text : bytes).
Definition step_ (s : duo) (a : move) : option (iev * duo) := match a with
  | Says_ who text => match piece_from text with None => None | Some p =>
      match understand lim p None (l_out (d_of s who)) with None => None | Some (c, x) => let e := ISay who text x in
        match (if p_says (l_peer (d_of s who)) && iok (d_i s) e then match x with Some (i, y) => psay1 who (l_peer (d_of s who)) i y | None => Some (l_peer (d_of s who)) end else None) with
        | Some q => Some (e, d_put s (inext (d_i s) e) who (Loc q c (l_in (d_of s who)))) | None => None end end end
  | Goes_ who n => let e := IWrite who n in if iok (d_i s) e then Some (e, Duo (inext (d_i s) e) (d_c s) (d_s s)) else None
  | Reads_ who text => match piece_from text with None => None | Some p =>
      match understand lim p None (l_in (d_of s who)) with None => None | Some (c, x) =>
        match (if p_hears (l_peer (d_of s who)) then match x with Some (i, y) => pread1 who (l_peer (d_of s who)) i y | None => Some (true, l_peer (d_of s who)) end else None) with
        | Some (k, q) => let e := IRead who text x k in if iok (d_i s) e then Some (e, d_put s (inext (d_i s) e) who (Loc q (l_out (d_of s who)) c)) else None | None => None end end end end.
Definition Both (t : list iev) (s : duo) : Prop := IRun t (d_i s) /\ forall who, PBehaves lim HFXH2Ex.top who t (d_of s who).
Lemma piece_ok text p : piece_from text = Some p -> framed HFXH2Ex.top p /\ pc_text p = text.
Proof. unfold piece_from. destruct (HFH2Envelope.extract HFXH2Ex.top text) as [| |h pl [|? ?]] eqn:X; try discriminate. intros [= <-]. split; [exact X|reflexivity]. Qed.
Lemma unsized : sized None. Proof. intros n E. discriminate E. Qed.
Lemma put_same s i who l : d_of (d_put s i who l) who = l. Proof. now destruct who. Qed.
Lemma put_i s i who l : d_i (d_put s i who l) = i. Proof. now destruct who. Qed.
Lemma put_else s i who l w : is_end who w = false -> d_of (d_put s i who l) w = d_of s w. Proof. destruct who, w; try discriminate; reflexivity. Qed.
Lemma step_both t s a e s' : Both t s -> step_ s a = Some (e, s') -> Both (t ++ [e]) s'.
Proof.
  intros [R B] H. destruct a as [who text|who n|who text]; cbn [step_] in H.
  - destruct (piece_from text) as [p|] eqn:P; [|discriminate H]. apply piece_ok in P as [F <-]. destruct (understand _ _ _ _) as [[c x]|] eqn:U; [|discriminate H].
    destruct (p_says _ && _) eqn:Q; [|discriminate H]. apply andb_true_iff in Q as [Q1 Q2]. destruct (match x with Some _ => _ | None => _ end) as [q|] eqn:S in H; [|discriminate H]. injection H as <- <-.
    split; [rewrite put_i; exact (IR_step _ _ _ _ R (iok_step _ _ Q2))|]. intros w. destruct (is_end who w) eqn:W; [apply is_end_eq in W as <-; rewrite put_same|rewrite put_else by exact W; apply PB_else; [apply B|exact W]].
    refine (PB_say _ _ _ _ _ _ None _ _ _ (B who) F unsized U _). split; [exact Q1|]. destruct x as [[i y]|]; [exact (psay1_ok _ _ _ _ _ S)|now injection S as ->].
  - destruct (iok _ _) eqn:Q; [|discriminate H]. injection H as <- <-. split; [exact (IR_step _ _ _ _ R (iok_step _ _ Q))|]. intros w. apply PB_else; [|reflexivity]. specialize (B w). destruct w; exact B.
  - destruct (piece_from text) as [p|] eqn:P; [|discriminate H]. apply piece_ok in P as [F <-]. destruct (understand _ _ _ _) as [[c x]|] eqn:U; [|discriminate H].
    destruct (p_hears _) eqn:Q1; [|discriminate H]. destruct (match x with Some _ => _ | None => _ end) as [[k q]|] eqn:S in H; [|discriminate H]. destruct (iok _ _) eqn:Q2; [|discriminate H]. injection H as <- <-.
    split; [rewrite put_i; exact (IR_step _ _ _ _ R (iok_step _ _ Q2))|]. intros w. destruct (is_end who w) eqn:W; [apply is_end_eq in W as <-; rewrite put_same|rewrite put_else by exact W; apply PB_else; [apply B|exact W]].
    refine (PB_read _ _ _ _ _ _ None _ _ _ _ (B who) F unsized U _). split; [exact Q1|]. destruct x as [[i y]|]; [exact (pread1_ok _ _ _ _ _ _ S)|now injection S as <- <-].
Qed.
(** What is written has all arrived at once. *)
Definition arrive_ (s : duo) who n : option (iev * duo) := let e := IArrive who n in if iok (d_i s) e then Some (e, Duo (inext (d_i s) e) (d_c s) (d_s s)) else None.
Definition next_ (s : duo) (a : move) : option (list iev * duo) := match step_ s a with None => None
  | Some (e, s1) => match a with Goes_ who n => match arrive_ s1 who n with Some (e', s2) => Some ([e; e'], s2) | None => None end | _ => Some ([e], s1) end end.
Fixpoint moves_ (s : duo) (l : list move) : option (list iev) := match l with [] => Some []
  | a :: l => match next_ s a with None => None | Some (t, s1) => option_map (app t) (moves_ s1 l) end end.
Definition start_ : duo := Duo ist0 (Loc peer0 dec0 dec0) (Loc peer0 dec0 dec0).
Lemma next_both t s a t' s' : Both t s -> next_ s a = Some (t', s') -> Both (t ++ t') s'.
Proof.
  intros B H. unfold next_ in H. destruct (step_ s a) as [[e s1]|] eqn:S; [|discriminate H]. pose proof (step_both _ _ _ _ _ B S) as B1. destruct a as [who text|who n|who text]; try (injection H as <- <-; exact B1).
  unfold arrive_ in H. destruct (iok _ _) eqn:Q; [|discriminate H]. injection H as <- <-. change [e; IArrive who n] with ([e] ++ [IArrive who n]). rewrite app_assoc. destruct B1 as [R1 B1].
  split; [exact (IR_step _ _ _ _ R1 (iok_step _ _ Q))|]. intros w. apply PB_else; [|reflexivity]. specialize (B1 w). destruct w; exact B1.
Qed.
Lemma moves_both l : forall t s t', Both t s -> moves_ s l = Some t' -> exists s', Both (t ++ t') s'.
Proof.
  induction l as [|a l IH]; intros t s t' B H; cbn [moves_] in H; [injection H as <-; rewrite app_nil_r; now exists s|]. destruct (next_ s a) as [[t1 s1]|] eqn:N; [|discriminate H]. destruct (moves_ s1 l) as [t2|] eqn:M; [|discriminate H]. injection H as <-.
  rewrite app_assoc. exact (IH _ _ _ (next_both _ _ _ _ _ B N) M).
Qed.
Definition trace_ (l : list move) : list iev := match moves_ start_ l with Some t => t | None => [] end.
Definition pfits v r who (t : list iev) : bool := let l := FSH2Local.own who t in pflow_of r who l && pctl_of who l && level_of v l.
Theorem pconf_there l v r : moves_ start_ l <> None -> (forall who, pfits (v who) (r who) who (trace_ l) = true) -> PConf v r lims tops (trace_ l).
Proof.
  intros G F. unfold trace_ in *. destruct (moves_ start_ l) as [t|] eqn:M; [|now destruct G]. destruct (moves_both l [] start_ t) as (s & R & B); [split; [constructor|intros []; constructor]|exact M|]. cbn [app] in R, B.
  split; [now exists (d_i s)|]. intros who. specialize (F who). unfold pfits in F. apply andb_true_iff in F as [F L]. apply andb_true_iff in F as [F C]. split; [exists (d_of s who); now apply pbehaves_own|]. auto.
Qed.

(** ** The execution, computed *)
Definition toldb (n : nat) (c : list iev) : bool := existsb (fun e => match e with IRead Client _ (Some (_, Promise_ q _)) _ => q =? n | _ => false end) c.
Lemma toldb_ok n c : toldb n c = true -> Told n c.
Proof.
  intros H. apply existsb_exists in H as (e & I & H). destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try discriminate H. destruct w; [|discriminate H]. destruct x as [[i [[[f|q] fs|f d z|]| |g]]|]; try discriminate H. apply Nat.eqb_eq in H as ->. now exists i, tx, fs, kp.
Qed.
(** [w = true]: also for a promised request. *)
Definition pok (w : bool) (t : list rev2) (s : ist) (e : rev2) : bool := match e with
  | RTake p n => i_hears s Client && existsb (fun j => heldb (took2 (conn t) false) j p) [1; 2; 3] && (begunb n (conn t) || w && toldb n (conn t)) | _ => rok t s e end.
Fixpoint pgo (w : bool) (t : list rev2) (s : ist) (l : list rev2) : bool := match l with [] => true
  | e :: r => pok w t s e && pgo w (t ++ [e]) (match e with RSay _ e | ROf e => inext s e | _ => s end) r end.
Lemma pgo_run l : forall t s, PRun t s -> pgo true t s l = true -> exists s', PRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s R G; [rewrite app_nil_r; eauto|]. cbn [pgo] in G. apply andb_true_iff in G as [K G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. refine (IH _ _ _ G). destruct e as [src|k e|e|p n]; cbn [pok rok] in K; rewrite ?andb_true_iff in K.
  - constructor; [exact R|exact K].
  - destruct K as [[A B] C]. exact (PR_say _ _ _ _ _ R (iok_step _ _ A) B (proj1 (Nat.ltb_lt _ _) C)).
  - destruct K as [A B]. exact (PR_of _ _ _ _ R (iok_step _ _ A) (proj1 (negb_true_iff _) B)).
  - destruct K as [[A B] C]. apply existsb_exists in B as (j & _ & B). refine (PR_take _ _ _ _ R (or_intror A) (ex_intro _ j (heldb_ok _ _ _ B)) _). apply orb_true_iff in C as [C|C]; [left; exact (proj1 (begunb_is _ _) C)|right; exact (toldb_ok _ _ C)].
Qed.
Lemma ogo_run l : forall t s, RRun t s -> pgo false t s l = true -> exists s', RRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s R G; [rewrite app_nil_r; eauto|]. cbn [pgo] in G. apply andb_true_iff in G as [K G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. refine (IH _ _ _ G). destruct e as [src|k e|e|p n]; cbn [pok rok] in K; rewrite ?andb_true_iff in K.
  - constructor; [exact R|exact K].
  - destruct K as [[A B] C]. exact (RR_say _ _ _ _ _ R (iok_step _ _ A) B (proj1 (Nat.ltb_lt _ _) C)).
  - destruct K as [A B]. exact (RR_of _ _ _ _ R (iok_step _ _ A) (proj1 (negb_true_iff _) B)).
  - destruct K as [[A B] C]. apply existsb_exists in B as (j & _ & B). cbn [andb] in C. rewrite orb_false_r in C. exact (RR_take _ _ _ _ R (or_intror A) (ex_intro _ j (heldb_ok _ _ _ B)) (proj1 (begunb_is _ _) C)).
Qed.
(** Responses are made where [mk] says: before event [n] of the
    connection, those for [mk n]. *)
Fixpoint weave (mk : nat -> list (option nat)) (g : nat -> nat) (c : list iev) (l : list iev) : list rev2 := map RMake (mk (len c)) ++ match l with [] => []
  | e :: r => (if carries2 e then RSay (g (at2 c)) e else ROf e) :: weave mk g (c ++ [e]) r end.
Definition promisedb (q : nat) (c : list iev) : bool := existsb (fun e => match e with ISay Server _ (Some (_, Promise_ q' _)) => q' =? q | _ => false end) c.
Lemma promisedb_is q c : promisedb q c = true <-> Promised q c.
Proof.
  split.
  - intros H. apply existsb_exists in H as (e & I & H). destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try discriminate H. destruct w; [discriminate H|]. destruct x as [[i [[[f|q'] fs|f d z|]| |g]]|]; try discriminate H. apply Nat.eqb_eq in H as ->. now exists i, tx, fs.
  - intros (i & tx & fs & I). apply existsb_exists. eexists. split; [exact I|]. apply Nat.eqb_refl.
Qed.
Fixpoint foundb (c : list iev) (t : list rev2) : bool := match t with [] => true
  | RMake (Some j) :: r => ((match had2 c j with [] => false | _ => true end) || promisedb j c) && foundb c r
  | e :: r => foundb (c ++ wire1 e) r end.
Lemma foundb_ok t : forall t0, foundb (conn t0) t = true -> forall t1 j t2, t = t1 ++ RMake (Some j) :: t2 -> had2 (conn (t0 ++ t1)) j <> [] \/ Promised j (conn (t0 ++ t1)).
Proof.
  induction t as [|e t IH]; intros t0 G t1 j t2 E; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as -> E.
  - cbn [foundb] in G. apply andb_true_iff in G as [G _]. rewrite app_nil_r. apply orb_true_iff in G as [G|G]; [left; destruct (had2 (conn t0) j); discriminate|right; now apply promisedb_is].
  - replace (t0 ++ e1 :: t1) with ((t0 ++ [e1]) ++ t1) by (now rewrite <- app_assoc). refine (IH (t0 ++ [e1]) _ t1 j t2 E). rewrite conn_app. cbn [conn flat_map]. rewrite app_nil_r.
    destruct e1 as [[i|]|k e|e|p n]; cbn [foundb] in G; cbn [wire1] in *; rewrite ?app_nil_r in *; [exact (proj2 (proj1 (andb_true_iff _ _) G))|exact G|exact G|exact G|exact G].
Qed.
Lemma founded_ok t : foundb [] t = true -> Founded t.
Proof. intros G t0 j t3 E. exact (foundb_ok t [] G t0 j t3 E). Qed.
(** For the later reading the promise may come at any time. *)
Fixpoint foundl (full c : list iev) (t : list rev2) : bool := match t with [] => true
  | RMake (Some j) :: r => ((match had2 c j with [] => false | _ => true end) || promisedb j full) && foundl full c r
  | e :: r => foundl full (c ++ wire1 e) r end.
Lemma foundl_ok full t : forall t0, foundl full (conn t0) t = true -> forall t1 j t2, t = t1 ++ RMake (Some j) :: t2 -> had2 (conn (t0 ++ t1)) j <> [] \/ Promised j full.
Proof.
  induction t as [|e t IH]; intros t0 G t1 j t2 E; [destruct t1; discriminate E|]. destruct t1 as [|e1 t1]; injection E as -> E.
  - cbn [foundl] in G. apply andb_true_iff in G as [G _]. rewrite app_nil_r. apply orb_true_iff in G as [G|G]; [left; destruct (had2 (conn t0) j); discriminate|right; now apply promisedb_is].
  - replace (t0 ++ e1 :: t1) with ((t0 ++ [e1]) ++ t1) by (now rewrite <- app_assoc). refine (IH (t0 ++ [e1]) _ t1 j t2 E). rewrite conn_app. cbn [conn flat_map]. rewrite app_nil_r.
    destruct e1 as [[i|]|k e|e|p n]; cbn [foundl] in G; cbn [wire1] in *; rewrite ?app_nil_r in *; [exact (proj2 (proj1 (andb_true_iff _ _) G))|exact G|exact G|exact G|exact G].
Qed.
Lemma late_ok t : foundl (conn t) [] t = true -> Founded_late t.
Proof. intros G t0 j t3 E. exact (foundl_ok (conn t) t [] G t0 j t3 E). Qed.
(** An octet that is used and was made before its request was there. *)
Definition rushed (t : list rev2) (p n : nat) : bool := match TRMade2Ex.owner p 0 t with None => false | Some (k, _) =>
  match cause [] k t with Some (Some j, c) => (j =? n) && negb (begunb n c) && negb (promisedb n c) | _ => false end end.
Lemma rushed_ok t p n : In (RTake p n) t -> rushed t p n = true -> PEarly true t.
Proof.
  intros T H. unfold rushed in H. destruct (TRMade2Ex.owner p 0 t) as [[k i]|] eqn:O; [|discriminate H]. apply (owner_ok p k i t []) in O. destruct (cause [] k t) as [[[j|] c]|] eqn:C; try discriminate H. apply (cause_ok (Some j) c t [] k) in C as (t1 & K & <-). cbn [app makes flat_map List.length Nat.add] in K.
  apply andb_true_iff in H as [H H2]. apply andb_true_iff in H as [H0 H1]. apply Nat.eqb_eq in H0 as ->. apply negb_true_iff in H1, H2. exists p, n, k, t1. split; [exact T|]. split; [now exists i|]. split; [exact K|]. intros [B|(i0 & a & z & P & _)].
  - apply begunb_is in B. congruence.
  - apply promise_is in P. rewrite (proj2 (promisedb_is n _)) in H2; [discriminate H2|now exists i0].
Qed.

(** ** The connection *)
(** Said, written, arrived and read; [first] octets go before the
    client's first frame: the preface. *)
Definition passes_ (w : endpoint) (first : nat) (text : bytes) : list move := [Says_ w text; Goes_ w (first + len text); Reads_ (HFH2Control.other w) text].
Definition passes (w : endpoint) (text : bytes) : list move := passes_ w 0 text.
Definition promise_ i q (block : bytes) : bytes := frame_ 5 4 i (map o [0; 0; 0; q] ++ block).
Definition hello_ := passes_ Client magic_len (settings_ 5) ++ passes Server (settings_ 5) ++ passes Client acks_ ++ passes Server acks_.
Definition asks_1 := passes Client (HFXH2Ex.head_ 1 5 (HFXH2Ex.get_ ++ auth (B "a"))) ++ passes Server (promise_ 1 2 (HFXH2Ex.get_ ++ auth (B "a"))).
Definition push_moves := hello_ ++ asks_1 ++
  passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 1 1 (B "page")) ++
  passes Server (HFXH2Ex.head_ 2 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 2 1 (B "css")) ++
  passes Client (HFXH2Ex.head_ 3 5 (HFXH2Ex.get_ ++ auth (B "b"))) ++ passes Server (HFXH2Ex.head_ 3 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 3 1 (B "next")).
Definition push_c : list iev := Eval vm_compute in trace_ push_moves.
(** The client cancels the promised stream. *)
Definition refuse_moves := hello_ ++ asks_1 ++ passes Client (reset_ 2 8) ++ passes Server (HFXH2Ex.head_ 1 4 HFXH2Ex.ok_) ++ passes Server (HFXH2Ex.data_ 1 1 (B "page")).
Definition refuse_c : list iev := Eval vm_compute in trace_ refuse_moves.
Lemma push_is : push_c = trace_ push_moves. Proof. vm_compute. reflexivity. Qed.
Lemma refuse_is : refuse_c = trace_ refuse_moves. Proof. vm_compute. reflexivity. Qed.
(** The server's octets from 43 on are the response on stream 1, those
    from 66 on that on stream 2, and those from 88 on that on stream 3.
    On [refuse_c] there is the first alone. *)
Definition lanes (a : nat) : nat := if a <? 66 then 0 else if a <? 88 then 1 else 2.
(** The promise is event 20; event 24 begins the response on stream 1;
    at 44 the request on stream 3 has been read. *)
Definition in_time (n : nat) : list (option nat) := if n =? 24 then [Some 1; Some 2] else if n =? 44 then [Some 3] else [].
Definition ahead (n : nat) : list (option nat) := if n =? 20 then [Some 1; Some 2] else if n =? 44 then [Some 3] else [].
Definition put_ mk uses := weave mk lanes [] push_c ++ uses.
Definition normal_ := put_ in_time (use 43 66 1 ++ use 66 88 2 ++ use 88 111 3).
Definition before_ := put_ ahead (use 43 66 1 ++ use 66 88 2 ++ use 88 111 3).
Definition reused_ := put_ in_time (use 43 66 1 ++ use 66 88 3).
Definition plain_ := put_ in_time (use 43 66 1 ++ use 88 111 3).
Definition refused_ := weave (fun n => if n =? 28 then [Some 1; Some 2] else []) lanes [] refuse_c ++ use 43 66 1.

Theorem push_conf v r : PConf v r lims tops push_c.
Proof. rewrite push_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.
Theorem refuse_conf v r : PConf v r lims tops refuse_c.
Proof. rewrite refuse_is. apply pconf_there; [vm_compute; discriminate|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.

(** *** The messages *)
Definition proms (c : list iev) : list (nat * nat * list field) := flat_map (fun e => match e with ISay Server _ (Some (i, Promise_ q fs)) => [(i, q, fs)] | _ => [] end) c.
Lemma proms_in c i q txt fs : In (ISay Server txt (Some (i, Promise_ q fs))) c -> In (i, q, fs) (proms c).
Proof. intros I. apply in_flat_map. eexists. split; [exact I|]. now left. Qed.
Definition gets_ : facts := Facts (fun m => m = B "GET") (fun m => m = B "GET") (fun _ => True) (fun a => a = B "a").
Lemma get_promised : promised HFH2Fields.base gets_ (get_by (B "a")).
Proof.
  split; [exists (B "GET"); split; [apply get_valid; now left|split; reflexivity]|]. split; [exact I|]. split; [intros n [N _]; exfalso; apply N; reflexivity|]. exists (B "a"). split; reflexivity.
Qed.
Import HFH2Fields HFH2Message HFH2Frames.
Theorem push_messages : Promises base gets_ push_c /\ Push_answers base push_c /\ Asks base push_c /\ Answers base push_c.
Proof.
  assert (P : proms push_c = [(1, 2, get_by (B "a"))]) by (vm_compute; reflexivity). split; [|split; [|split]].
  - intros i q txt fs I. apply proms_in in I. rewrite P in I. destruct I as [I|[]]. injection I as <- <- <-. exact get_promised.
  - intros i q txt fs m I _ M. apply proms_in in I. rewrite P in I. destruct I as [I|[]]. injection I as <- <- <-. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity).
    replace (said_on Server 2 push_c) with [Head false (status_ (B "200")); Chunk true (B "css")] by (vm_compute; reflexivity). eexists _, _. apply ok_response.
  - intros i. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
    + replace (said_on Client 1 push_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
    + replace (said_on Client 3 push_c) with [Head true (get_by (B "b"))] by (vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
    + rewrite (said_quiet [1; 3] Client i push_c); [split; discriminate|vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto.
  - intros i m. destruct (Nat.eq_dec i 1) as [->|N1]; [|destruct (Nat.eq_dec i 3) as [->|N3]].
    + replace (said_on Server 1 push_c) with [Head false (status_ (B "200")); Chunk true (B "page")] by (vm_compute; reflexivity). replace (heard_on Server 1 push_c) with [Head true (get_by (B "a"))] by (vm_compute; reflexivity). intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply ok_response.
    + replace (said_on Server 3 push_c) with [Head false (status_ (B "200")); Chunk true (B "next")] by (vm_compute; reflexivity). replace (heard_on Server 3 push_c) with [Head true (get_by (B "b"))] by (vm_compute; reflexivity). intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply ok_response.
    + destruct (Nat.eq_dec i 2) as [->|N2]; [intros _ M; vm_compute in M; discriminate M|]. rewrite (said_quiet [1; 2; 3] Server i push_c); [intros X; discriminate X|vm_compute; reflexivity|]. intros [<-|[<-|[<-|[]]]]; auto.
Qed.

(** *** What is made and used *)
Lemma goes_pconf t c v r : pgo true [] ist0 t = true -> conn t = c -> PConf v r lims tops c -> PConf21 v r lims tops t.
Proof. intros G <- C. split; [exact (pgo_run t [] ist0 PR_here G)|exact C]. Qed.
Lemma takes_ok t p n : existsb (fun e => match e with RTake p' n' => (p' =? p) && (n' =? n) | _ => false end) t = true -> Takes t p n.
Proof. intros H. apply existsb_exists in H as (e & I & H). destruct e as [src|k e|e|p' n']; try discriminate H. apply andb_true_iff in H as [H1 H2]. apply Nat.eqb_eq in H1 as ->, H2 as ->. exact I. Qed.
Lemma idle_ok t p n : existsb (fun e => match e with RTake _ n' => n' =? n | _ => false end) t = false -> ~ Takes t p n.
Proof. intros H T. rewrite (proj2 (existsb_exists _ _)) in H; [discriminate H|]. eexists. split; [exact T|]. apply Nat.eqb_refl. Qed.
Theorem push_normal v r : PConf21 v r lims tops normal_ /\ conn normal_ = push_c /\ By_filing normal_ /\ Own_source normal_ /\ Founded normal_ /\
  Promised 2 push_c /\ Told 2 push_c /\ Takes normal_ 43 1 /\ Takes normal_ 87 2 /\ Takes normal_ 88 3 /\ forall b x y, normal_ = x ++ y -> PSafe b x.
Proof.
  assert (E : conn normal_ = push_c) by (vm_compute; reflexivity). pose proof (goes_pconf normal_ _ v r ltac:(vm_compute; reflexivity) E (push_conf v r)) as C.
  assert (F : By_filing normal_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source normal_) by (apply ownb_ok; vm_compute; reflexivity). assert (G : Founded normal_) by (apply founded_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [exact E|]. split; [exact F|]. split; [exact O|]. split; [exact G|]. split; [apply promisedb_is; vm_compute; reflexivity|]. split; [apply toldb_ok; vm_compute; reflexivity|].
  split; [apply takes_ok; vm_compute; reflexivity|]. split; [apply takes_ok; vm_compute; reflexivity|]. split; [apply takes_ok; vm_compute; reflexivity|]. exact (push_safe _ _ _ _ _ C F O G).
Qed.
(** The same octets, and the pushed response made before the promise. *)
Theorem push_before v r : PConf21 v r lims tops before_ /\ conn before_ = push_c /\ By_filing before_ /\ Own_source before_ /\ Founded_late before_ /\ ~ Founded before_ /\
  Takes before_ 66 2 /\ PDesync true before_ /\ forall x y, before_ = x ++ y -> PSafe false x.
Proof.
  assert (E : conn before_ = push_c) by (vm_compute; reflexivity). pose proof (goes_pconf before_ _ v r ltac:(vm_compute; reflexivity) E (push_conf v r)) as C.
  assert (F : By_filing before_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source before_) by (apply ownb_ok; vm_compute; reflexivity). assert (T : Takes before_ 66 2) by (apply takes_ok; vm_compute; reflexivity).
  assert (D : PDesync true before_) by (apply (push_exactly _ _ _ _ true _ C F O); apply (rushed_ok _ 66 2); [exact T|vm_compute; reflexivity]).
  assert (L : Founded_late before_) by (apply late_ok; rewrite E; vm_compute; reflexivity).
  split; [exact C|]. split; [exact E|]. split; [exact F|]. split; [exact O|]. split; [exact L|]. split; [intros G; exact (proj1 (push_safe _ _ _ _ _ C F O G true before_ [] (eq_sym (app_nil_r _))) D)|]. split; [exact T|]. split; [exact D|].
  exact (late_safe _ _ _ _ _ C F O L).
Qed.
(** The content of stream 2, for the request on stream 3. *)
Theorem push_reused v r : PConf21 v r lims tops reused_ /\ conn reused_ = push_c /\ Own_source reused_ /\ Founded reused_ /\ ~ By_filing reused_ /\ (exists s, RRun reused_ s) /\
  Takes reused_ 66 3 /\ Desync_plus reused_ /\ forall b, PDesync b reused_.
Proof.
  assert (E : conn reused_ = push_c) by (vm_compute; reflexivity). pose proof (goes_pconf reused_ _ v r ltac:(vm_compute; reflexivity) E (push_conf v r)) as C.
  assert (O : Own_source reused_) by (apply ownb_ok; vm_compute; reflexivity). assert (G : Founded reused_) by (apply founded_ok; vm_compute; reflexivity). assert (T : Takes reused_ 66 3) by (apply takes_ok; vm_compute; reflexivity).
  assert (S : Spoken reused_ 66 1 2) by (apply (owner_ok 66 1 2 reused_ []); vm_compute; reflexivity). assert (D : forall b, PDesync b reused_) by (intros b; refine (push_cross _ _ _ _ b _ _ _ _ _ C O T S _); discriminate).
  assert (R : exists s, RRun reused_ s) by (refine (ogo_run reused_ [] ist0 RR_here _); vm_compute; reflexivity).
  split; [exact C|]. split; [exact E|]. split; [exact O|]. split; [exact G|]. split; [intros F; exact (proj1 (push_safe _ _ _ _ _ C F O G true reused_ [] (eq_sym (app_nil_r _))) (D true))|]. split; [exact R|]. split; [exact T|]. split; [|exact D].
  destruct R as (s & R). refine (proj1 (old_kept _ _ _ _ true _ _ R _) (D true)). exact (proj2 C).
Qed.
(** Nothing of stream 2 is used: an execution of SD 2.2, and its verdict. *)
Theorem plain_kept v r : PConf21 v r lims tops plain_ /\ conn plain_ = push_c /\ (exists s, RRun plain_ s) /\ Takes plain_ 43 1 /\ Takes plain_ 88 3 /\ (forall p, ~ Takes plain_ p 2) /\
  ~ Desync_plus plain_ /\ forall b x y, plain_ = x ++ y -> PSafe b x.
Proof.
  assert (E : conn plain_ = push_c) by (vm_compute; reflexivity). pose proof (goes_pconf plain_ _ v r ltac:(vm_compute; reflexivity) E (push_conf v r)) as C.
  assert (F : By_filing plain_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source plain_) by (apply ownb_ok; vm_compute; reflexivity). assert (G : Founded plain_) by (apply founded_ok; vm_compute; reflexivity).
  assert (R : exists s, RRun plain_ s) by (refine (ogo_run plain_ [] ist0 RR_here _); vm_compute; reflexivity). pose proof (push_safe _ _ _ _ _ C F O G) as Sf.
  split; [exact C|]. split; [exact E|]. split; [exact R|]. split; [apply takes_ok; vm_compute; reflexivity|]. split; [apply takes_ok; vm_compute; reflexivity|]. split; [intros p; apply idle_ok; vm_compute; reflexivity|]. split; [|exact Sf].
  destruct R as (s & R). intros D. apply (proj1 (Sf true plain_ [] (eq_sym (app_nil_r _)))). exact (proj2 (old_kept _ _ _ _ true _ _ R (proj2 C)) D).
Qed.
(** The promise is refused: the client resets stream 2. *)
Theorem push_refused v r : PConf21 v r lims tops refused_ /\ conn refused_ = refuse_c /\ Promised 2 refuse_c /\ (exists txt, In (ISay Client txt (Some (2, Rst))) refuse_c) /\ Takes refused_ 43 1 /\ forall b x y, refused_ = x ++ y -> PSafe b x.
Proof.
  assert (E : conn refused_ = refuse_c) by (vm_compute; reflexivity). pose proof (goes_pconf refused_ _ v r ltac:(vm_compute; reflexivity) E (refuse_conf v r)) as C.
  assert (F : By_filing refused_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source refused_) by (apply ownb_ok; vm_compute; reflexivity). assert (G : Founded refused_) by (apply founded_ok; vm_compute; reflexivity).
  split; [exact C|]. split; [exact E|]. split; [apply promisedb_is; vm_compute; reflexivity|]. split; [|split; [apply takes_ok; vm_compute; reflexivity|exact (push_safe _ _ _ _ _ C F O G)]].
  assert (H : existsb (fun e => match e with ISay Client _ (Some (2, Rst)) => true | _ => false end) refuse_c = true) by (vm_compute; reflexivity). apply existsb_exists in H as (e & I & H).
  destruct e as [w tx x|w m|w m|w tx x kp|w y|w|w b|w]; try discriminate H. destruct w; [|discriminate H]. destruct x as [[[|[|[|i]]] [e| |g]]|]; try discriminate H. now exists tx.
Qed.
