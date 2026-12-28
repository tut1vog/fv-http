(** * HF-X-IV: executions of an HTTP/2 connection (file HFXH2Ex)

    [drive] makes the steps of [HFXH2Wire] from a list of acts, or stops;
    what it makes is a run ([drive_runs]).  The frames are octets.

    - [interleaved]: two requests at once, the header section of one in two
      frames, their content in turns: the units of each message, and its
      octets on the connection, which are no one interval;
    - [table_shared]: the same frame, octet for octet, on two connections,
      with two meanings: the block of another stream was different.  On
      its own it has none;
    - [other_goes_on]: a stream reset in the middle of its response, which
      the client then never has; the other stream's is read whole;
    - [answered_early]: the response is whole before the request has ended.
      The request will never be read, and may still be finished by the
      client, who does not know;
    - [last_words]: after GOAWAY the client opens no stream; the stream
      that was open goes on to its end, and one that was on its way is
      still read;
    - [cut_short]: a response written whole of which the last frame never
      comes, as the connection is lost in the middle of it. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Ends HFXH2Wire HFXH2Msg.
From FvHttp Require HFH2Frames HFH2Message HFH2Envelope HFHpack HFHpackWire.
From Stdlib Require Ascii String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

(** ** Steps, computed *)
Definition move_of who (d : direction) (b : book) (i : nat) (x : item) : option state :=
  match op_of x with
  | None => None
  | Some op =>
      match advance who (view b i) d op with
      | Some t =>
          if (0 <? Z.of_nat i)%Z && (Z.of_nat i <=? 2147483647)%Z && (negb (allocate (view b i) t) ||
              (is_end (owner i) (initiator who d) && forallb (fun j => negb (is_end (owner j) (initiator who d)) || (j <? i)) (seen b)))
          then Some t else None
      | None => None end end.
Lemma move_moves who d b i x t : move_of who d b i x = Some t -> Moves who d b i x t.
Proof.
  unfold move_of, Moves. destruct (op_of x) as [op|]; [|discriminate]. destruct (advance _ _ _ _) as [t'|] eqn:A; [|discriminate]. destruct (_ && _) eqn:C; [|discriminate]. intros [= ->].
  exists op. split; [reflexivity|]. split; [exact A|]. apply andb_true_iff in C as [R C]. apply andb_true_iff in R as [R0 R1]. apply Z.ltb_lt in R0. apply Z.leb_le in R1. split; [unfold in_range; lia|]. intros Al. rewrite Al in C. cbn [negb orb] in C.
  apply andb_true_iff in C as [O F]. apply is_end_eq in O. rewrite forallb_forall in F.
  split; [split; [unfold in_range; lia|exact O]|]. intros j J W. specialize (F _ J). rewrite (proj2 (is_end_eq _ _) W) in F. cbn [negb orb] in F. apply Nat.ltb_lt in F. exact F.
Qed.
Fixpoint fields_eqb (a b : list field) : bool := match a, b with [], [] => true | (n, v) :: a, (m, w) :: b => bytes_eqb n m && bytes_eqb v w && fields_eqb a b | _, _ => false end.
Definition item_eqb (a b : item) : bool :=
  match a, b with
  | Msg (HFH2Frames.Fields (HFH2Frames.Headers f) l), Msg (HFH2Frames.Fields (HFH2Frames.Headers g) m) => Bool.eqb f g && fields_eqb l m
  | Msg (HFH2Frames.Payload f c n), Msg (HFH2Frames.Payload g d m) => Bool.eqb f g && bytes_eqb c d && (n =? m)
  | Rst, Rst => true
  | Bye (Notice a c d), Bye (Notice b e f) => (a =? b)%Z && (c =? e)%Z && bytes_eqb d f
  | _, _ => false end.
Lemma fields_same a : forall b, fields_eqb a b = true -> a = b.
Proof.
  induction a as [|[n v] a IH]; intros [|[m w] b] E; try discriminate E; [reflexivity|]. cbn [fields_eqb] in E. apply andb_true_iff in E as [E H]. apply andb_true_iff in E as [E1 E2].
  apply bytes_eqb_eq in E1 as ->, E2 as ->. rewrite (IH _ H). reflexivity.
Qed.
Lemma item_same a b : item_eqb a b = true -> a = b.
Proof.
  destruct a as [[[f|] l|f c n|]| |[a c d]], b as [[[g|] m|g e m|]| |[b e h]]; cbn [item_eqb]; try discriminate; try reflexivity; rewrite ?andb_true_iff.
  - intros [E H]. apply eqb_prop in E as ->. rewrite (fields_same _ _ H). reflexivity.
  - intros [[E H] N]. apply eqb_prop in E as ->. apply bytes_eqb_eq in H as ->. apply Nat.eqb_eq in N as ->. reflexivity.
  - intros [[E H] N]. apply Z.eqb_eq in E as ->, H as ->. apply bytes_eqb_eq in N as ->. reflexivity.
Qed.
Definition is_idle st := match st with Idle => true | _ => false end.
Definition is_none {A : Type} (o : option A) := match o with None => true | _ => false end.
Definition say1 (u : ust) who i x : option ust :=
  if p_says (u_end u who) then
    match x with
    | Bye g => if i =? 0 then Some (say_ u who 0 x (u_end u who)) else None
    | _ => match move_of who Local (p_book (u_end u who)) i x with
           | Some t => if is_idle (view (p_book (u_end u who)) i) && negb (is_none (p_bye (u_end u who))) then None
                       else Some (say_ u who i x (moved (u_end u who) i t (match x with Rst => i :: p_rst (u_end u who) | _ => p_rst (u_end u who) end)))
           | None => None end end
  else None.
Lemma say1_step u who i x u' : say1 u who i x = Some u' -> UStep u (USay who (length (u_said u who)) i x) u'.
Proof.
  unfold say1. destruct (p_says _) eqn:P; [|discriminate]. destruct x as [e| |g].
  3: { destruct (Nat.eqb_spec i 0) as [->|]; [|discriminate]. intros [= <-]. constructor. exact P. }
  all: destruct (move_of _ _ _ _ _) as [t|] eqn:M; [|discriminate]; destruct (_ && _) eqn:C; [discriminate|]; intros [= <-]; apply US_say; [exact P|exact (move_moves _ _ _ _ _ _ M)|];
    intros V; rewrite V in C; destruct (p_bye _); [discriminate C|reflexivity].
Qed.
(** Kept if it may be. *)
Definition read1 (u : ust) who i x : option (bool * ust) :=
  if p_hears (u_end u who) then
    match nth_error (u_said u (other who)) (u_read u who) with
    | Some (j, y) =>
        if (i =? j) && item_eqb x y then
          match x with
          | Bye g => if (i =? 0) && (0 <=? last g)%Z && (last g <=? limit_of (p_bye (u_end u who)))%Z then Some (true, read_ u who (noted (u_end u who) g)) else None
          | _ => match move_of who Remote (p_book (u_end u who)) i x with
                 | Some t => Some (true, read_ u who (moved (u_end u who) i t (p_rst (u_end u who))))
                 | None => match view (p_book (u_end u who)) i with
                           | Closed => if match x with Rst => true | _ => existsb (Nat.eqb i) (p_rst (u_end u who)) end then Some (false, read_ u who (u_end u who)) else None
                           | _ => None end end end
        else None
    | None => None end
  else None.
Lemma read1_step u who i x k u' : read1 u who i x = Some (k, u') -> UStep u (URead who (u_read u who) i x k) u'.
Proof.
  unfold read1. destruct (p_hears _) eqn:P; [|discriminate]. destruct (nth_error _ _) as [[j y]|] eqn:N; [|discriminate]. destruct (_ && _) eqn:C; [|discriminate]. apply andb_true_iff in C as [C1 C2]. apply Nat.eqb_eq in C1 as <-. apply item_same in C2 as <-.
  destruct x as [e| |g].
  3: { destruct (_ && _) eqn:C; [|discriminate]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C0 C1]. apply Nat.eqb_eq in C0 as ->. intros [= <- <-]. apply US_told; [exact P|exact N|]. split; apply Z.leb_le; assumption. }
  all: destruct (move_of _ _ _ _ _) as [t|] eqn:M; [intros [= <- <-]; apply US_read; [exact P|exact N|exact (move_moves _ _ _ _ _ _ M)]|].
  all: destruct (view _ _) eqn:V; try discriminate; intros H.
  - destruct (existsb _ _) eqn:E; [|discriminate H]. injection H as <- <-. apply US_late; auto. left. split; [|reflexivity]. apply existsb_exists in E as (z & I & E). apply Nat.eqb_eq in E as ->. exact I.
  - injection H as <- <-. apply US_late; auto.
Qed.

Definition lim : HFHpack.policy := let b := HFHpackWire.Bound (Some 65536%N) (Some 8) in HFHpack.Policy b b b b.
Definition top : Z := 16384.
Inductive act :=
| Say (who : endpoint) (text : bytes) | Put (who : endpoint) (m : nat) | Come (who : endpoint) (m : nat) | Take_ (who : endpoint)
| Stop (who : endpoint) | End_ (who : endpoint) (clean : bool) | Leave (who : endpoint).
(** The next frame, and all its octets at once, to the reader. *)
Definition piece_from (text : bytes) : option piece := match HFH2Envelope.extract top text with HFH2Envelope.Packet h pl [] => Some (Piece h pl text) | _ => None end.
Definition drive1 (s : wst) (a : act) : option (wev * wst) :=
  match a with
  | Say who text =>
      match piece_from text with
      | None => None
      | Some p =>
          match understand lim p None (w_out s who) with
          | None => None
          | Some (c, x) =>
              option_map (fun u => (WSay who (length (w_txt s who)) p None x, Wst u (at_end (w_txt s) who (w_txt s who ++ [p])) (w_put s) (w_come s) (w_got s) (at_end (w_out s) who c) (w_in s) (w_net s)))
                (if p_says (u_end (w_u s) who) then match x with Some (i, y) => say1 (w_u s) who i y | None => Some (w_u s) end else None) end end
  | Put who m => if p_says (u_end (w_u s) who) && (0 <? m) && (w_put s who + m <=? length (whole_ who (w_txt s who)))
                 then Some (WWrite who m, Wst (w_u s) (w_txt s) (at_end (w_put s) who (w_put s who + m)) (w_come s) (w_got s) (w_out s) (w_in s) (w_net s)) else None
  | Come who m => if p_hears (u_end (w_u s) (other who)) && w_net s (other who) && (0 <? m) && (w_come s who + m <=? w_put s who)
                  then Some (WArrive who m, Wst (w_u s) (w_txt s) (w_put s) (at_end (w_come s) who (w_come s who + m)) (w_got s) (w_out s) (w_in s) (w_net s)) else None
  | Take_ who =>
      match nth_error (w_txt s (other who)) (w_got s who) with
      | None => None
      | Some p =>
          if start_of (other who) (w_txt s (other who)) (S (w_got s who)) <=? w_come s (other who) then
            match understand lim p None (w_in s who) with
            | None => None
            | Some (c, x) =>
                option_map (fun r => (WRead who (w_got s who) p None x (fst r), Wst (snd r) (w_txt s) (w_put s) (w_come s) (at_end (w_got s) who (S (w_got s who))) (w_out s) (at_end (w_in s) who c) (w_net s)))
                  (if p_hears (u_end (w_u s) who) then match x with Some (i, y) => read1 (w_u s) who i y | None => Some (true, w_u s) end else None) end
          else None end
  | Stop who => if p_says (u_end (w_u s) who) then Some (WStop who, Wst (put_ (w_u s) who (with_flags (u_end (w_u s) who) false (p_hears (u_end (w_u s) who)))) (w_txt s) (w_put s) (w_come s) (w_got s) (w_out s) (w_in s) (w_net s)) else None
  | End_ who clean => if p_hears (u_end (w_u s) who) && w_net s who && (negb clean || negb (p_says (u_end (w_u s) (other who))) && (w_come s (other who) =? w_put s (other who)))
                      then Some (WEnd who clean, Wst (w_u s) (w_txt s) (w_put s) (w_come s) (w_got s) (w_out s) (w_in s) (at_end (w_net s) who false)) else None
  | Leave who => if p_hears (u_end (w_u s) who) then Some (WLeave who, Wst (put_ (w_u s) who (with_flags (u_end (w_u s) who) false false)) (w_txt s) (w_put s) (w_come s) (w_got s) (w_out s) (w_in s) (w_net s)) else None
  end.
Lemma drive1_step s a e s' : drive1 s a = Some (e, s') -> WStep lim top s e s'.
Proof.
  destruct a as [who text|who m|who m|who|who|who clean|who]; cbn [drive1].
  - unfold piece_from. destruct (HFH2Envelope.extract top text) as [| |h pl [|? ?]] eqn:X; try discriminate. destruct (understand _ _ _ _) as [[c x]|] eqn:U; [|discriminate].
    destruct (p_says _) eqn:P; [|discriminate]. intros H. destruct x as [[i y]|].
    + destruct (say1 _ _ _ _) as [u|] eqn:Sy; [|discriminate H]. injection H as <- <-. constructor; [exact X|exact U|split; [exact P|exact (say1_step _ _ _ _ _ Sy)]].
    + injection H as <- <-. constructor; [exact X|exact U|split; [exact P|reflexivity]].
  - destruct (_ && _) eqn:C; [|discriminate]. intros [= <- <-]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C M]. constructor; [exact C|apply Nat.ltb_lt; exact M|apply Nat.leb_le; exact L].
  - destruct (_ && _) eqn:C; [|discriminate]. intros [= <- <-]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C M]. apply andb_true_iff in C as [C N]. constructor; [exact C|exact N|apply Nat.ltb_lt; exact M|apply Nat.leb_le; exact L].
  - destruct (nth_error _ _) as [p|] eqn:N; [|discriminate]. destruct (_ <=? _) eqn:L; [|discriminate]. apply Nat.leb_le in L. destruct (understand _ _ _ _) as [[c x]|] eqn:U; [|discriminate].
    destruct (p_hears _) eqn:P; [|discriminate]. intros H. destruct x as [[i y]|].
    + destruct (read1 _ _ _ _) as [[k u]|] eqn:Rd; [|discriminate H]. injection H as <- <-. constructor; [exact N|exact L|exact U|split; [exact P|exact (read1_step _ _ _ _ _ _ Rd)]].
    + injection H as <- <-. constructor; [exact N|exact L|exact U|split; [exact P|split; reflexivity]].
  - destruct (p_says _) eqn:P; [|discriminate]. intros [= <- <-]. constructor. constructor. exact P.
  - destruct (_ && _) eqn:C; [|discriminate]. intros [= <- <-]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C M]. constructor; [exact C|exact M|]. intros ->. cbn [negb orb] in L. apply andb_true_iff in L as [L1 L2]. split; [apply negb_true_iff; exact L1|apply Nat.eqb_eq; exact L2].
  - destruct (p_hears _) eqn:P; [|discriminate]. intros [= <- <-]. constructor. constructor. exact P.
Qed.
Fixpoint drive (s : wst) (l : list act) : option (list wev * wst) :=
  match l with
  | [] => Some ([], s)
  | a :: l => match drive1 s a with Some (e, s1) => match drive s1 l with Some (t, s2) => Some (e :: t, s2) | None => None end | None => None end end.
Theorem drive_runs l : forall s t s' t0, WRun lim top t0 s -> drive s l = Some (t, s') -> WRun lim top (t0 ++ t) s'.
Proof.
  induction l as [|a l IH]; intros s t s' t0 R D; cbn [drive] in D; [injection D as <- <-; rewrite app_nil_r; exact R|].
  destruct (drive1 s a) as [[e s1]|] eqn:E; [|discriminate D]. destruct (drive s1 l) as [[t1 s2]|] eqn:D1; [|discriminate D]. injection D as <- <-.
  change (t0 ++ e :: t1) with (t0 ++ [e] ++ t1). rewrite app_assoc. refine (IH _ _ _ _ _ D1). econstructor; [exact R|exact (drive1_step _ _ _ _ E)].
Qed.
(** The events of a run that is given by its acts. *)
Definition told (l : list act) : list wev := match drive wst0 l with Some (t, _) => t | None => [] end.
Definition ends_in (l : list act) : wst := match drive wst0 l with Some (_, s) => s | None => wst0 end.
Definition goes (l : list act) : bool := match drive wst0 l with Some _ => true | None => false end.
Theorem told_runs l : goes l = true -> WRun lim top (told l) (ends_in l).
Proof.
  unfold goes, told, ends_in. destruct (drive wst0 l) as [[t s]|] eqn:D; [|discriminate]. intros _. exact (drive_runs l _ _ _ [] (WR_here _ _) D).
Qed.

(** ** Frames *)
Definition o (n : nat) : byte := match Byte.of_nat n with Some b => b | None => Byte.x00 end.
Definition frame_ (kind flags sid : nat) (pl : bytes) : bytes := map o [0; 0; length pl; kind; flags; 0; 0; 0; sid] ++ pl.
(** Flags: 1 ends the stream, 4 the field block. *)
Definition head_ i flags pl := frame_ 1 flags i pl.
Definition more_ i flags pl := frame_ 9 flags i pl.
Definition data_ i flags pl := frame_ 0 flags i pl.
Definition reset_ i code := frame_ 3 0 i (map o [0; 0; 0; code]).
Definition bye_ last := frame_ 7 0 0 (map o [0; 0; 0; last; 0; 0; 0; 0]).
(** Field blocks: ":method: GET" and so on by the static table; [auth x]
    is ":authority: x", put in the table; [first_] is what stands first
    there. *)
Definition get_ := map o [130; 132; 134].
Definition post_ := map o [131; 132; 134].
Definition auth (x : bytes) := o 65 :: o (length x) :: x.
Definition first_ := [o 190].
Definition ok_ := [o 136].
(** Said, written, arrived and read, one after the other; [first] is for the client's first
    frame, before which the preface goes. *)
Definition out_ (w : endpoint) (before : nat) (text : bytes) := let n := before + length text in [Say w text; Put w n; Come w n].
Definition pass_ w before text := out_ w before text ++ [Take_ (other w)].
Definition magic_len := 24.
Definition a_ : field := (B ":authority", B "a").
Definition ask_ m := [(B ":method", m); (B ":path", B "/"); (B ":scheme", B "http"); a_].

(** ** What is found on a run *)
Definition gotb who i (t : list uev) := existsb (fun e => match e with URead w _ j x true => is_end w who && (j =? i) && fin_of x | _ => false end) t.
Definition finb who i (t : list uev) := existsb (fun e => match e with USay w _ j x => is_end w who && (j =? i) && fin_of x | _ => false end) t.
Lemma got_there who i t : gotb who i t = true <-> Got who i t.
Proof.
  unfold gotb, Got. rewrite existsb_exists. split.
  - intros ([ |w n j x [|]| |] & I & E); try discriminate E. apply andb_true_iff in E as [E F]. apply andb_true_iff in E as [E1 E2]. apply is_end_eq in E1 as ->. apply Nat.eqb_eq in E2 as ->. eauto.
  - intros (n & x & I & F). exists (URead who n i x true). split; [exact I|]. rewrite is_end_same, Nat.eqb_refl, F. reflexivity.
Qed.
Lemma fin_there who i t : finb who i t = true <-> Finished who i t.
Proof.
  unfold finb, Finished. rewrite existsb_exists. split.
  - intros ([w n j x| | |] & I & E); try discriminate E. apply andb_true_iff in E as [E F]. apply andb_true_iff in E as [E1 E2]. apply is_end_eq in E1 as ->. apply Nat.eqb_eq in E2 as ->. eauto.
  - intros (n & x & I & F). exists (USay who n i x). split; [exact I|]. rewrite is_end_same, Nat.eqb_refl, F. reflexivity.
Qed.
(** What is impossible for the streams is for the connection. *)
Theorem never_wire t t' s P : NeverU (units_of t) P -> WRun lim top (t ++ t') s -> ~ P (units_of (t ++ t')).
Proof. intros N R. pose proof (wire_units _ _ _ _ R) as U. destruct (units_more t t') as (u & E). rewrite E in *. exact (N _ _ U). Qed.
Definition stream_of (l : list act) who i : state := sv (w_u (ends_in l)) who i.
Lemma run_units l : goes l = true -> URun (units_of (told l)) (w_u (ends_in l)).
Proof. intros G. exact (wire_units _ _ _ _ (told_runs l G)). Qed.
Lemma closed_never l who i : goes l = true -> stream_of l who i = Closed -> gotb who i (units_of (told l)) = false -> NeverU (units_of (told l)) (Got who i).
Proof. intros G C N. apply (never_got _ _ _ _ (run_units l G)); [right; unfold stream_of in C; rewrite C; exact Logic.I|]. rewrite <- got_there. congruence. Qed.
Lemma closed_never_said l who i : goes l = true -> stream_of l who i = Closed -> finb who i (units_of (told l)) = false -> NeverU (units_of (told l)) (Finished who i).
Proof. intros G C N. apply (never_finished _ _ _ _ (run_units l G)); [right; unfold stream_of in C; rewrite C; exact Logic.I|]. rewrite <- fin_there. congruence. Qed.
(** Which frames each unit of a stream is made of. *)
Definition places (us : list uinst) := map (fun u => (u_from u, u_to u)) us.
Lemma whole_last us : (match rev us with u :: _ => fin_of (u_item u) | [] => false end) = true -> Whole_ us.
Proof. intros H. destruct us as [|u us _] using rev_ind; [discriminate H|]. rewrite rev_app_distr in H. exists us, u. auto. Qed.

(** ** Two requests at once *)
(** Stream 1 has its header section in two frames and its content in two
    more, with those of stream 3 between them. *)
Definition crossing := pass_ Client magic_len (head_ 1 0 (post_ ++ [o 65])) ++ pass_ Client 0 (more_ 1 4 (o 1 :: B "a")) ++ pass_ Client 0 (head_ 3 4 (post_ ++ first_)) ++
  pass_ Client 0 (data_ 1 0 (B "one-")) ++ pass_ Client 0 (data_ 3 1 (B "three")) ++ pass_ Client 0 (data_ 1 1 (B "two")).
Definition m1 := kept_units Server 1 (told crossing).
Definition m3 := kept_units Server 3 (told crossing).
(** The frames of a message, the octets of the connection its content
    comes from, and the message: they are not one interval. *)
Theorem interleaved : WRun lim top (told crossing) (ends_in crossing) /\
  Delivered (told crossing) Server 1 0 m1 /\ Delivered (told crossing) Server 3 0 m3 /\
  places m1 = [(0, 1); (3, 3); (5, 5)] /\ places m3 = [(2, 2); (4, 4)] /\
  flat_map (span Client (said_ Client (told crossing))) m1 = [(70, 4); (97, 3)] /\ flat_map (span Client (said_ Client (told crossing))) m3 = [(83, 5)] /\
  events_of m1 = [HFH2Frames.Head false (ask_ (B "POST")); HFH2Frames.Chunk false (B "one-"); HFH2Frames.Chunk true (B "two")] /\
  events_of m3 = [HFH2Frames.Head false (ask_ (B "POST")); HFH2Frames.Chunk true (B "three")].
Proof.
  split; [apply told_runs; vm_compute; reflexivity|]. split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|]. split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  repeat split; vm_compute; reflexivity.
Qed.

(** ** The table is the connection's *)
Definition after x := pass_ Client magic_len (head_ 1 5 (get_ ++ auth x)) ++ pass_ Client 0 (head_ 3 5 (get_ ++ first_)).
Definition asks_of l i := events_of (kept_units Server i (told l)).
(** The frame on stream 3 is the same, octet for octet, and says another
    thing: what the block on stream 1 left there.  On its own it says
    nothing. *)
Theorem table_shared : goes (after (B "a")) = true /\ goes (after (B "b")) = true /\
  nth_error (w_txt (ends_in (after (B "a"))) Client) 1 = nth_error (w_txt (ends_in (after (B "b"))) Client) 1 /\
  asks_of (after (B "a")) 3 = [HFH2Frames.Head true (ask_ (B "GET"))] /\
  asks_of (after (B "b")) 3 = [HFH2Frames.Head true [(B ":method", B "GET"); (B ":path", B "/"); (B ":scheme", B "http"); (B ":authority", B "b")]] /\
  HFHpack.decode lim HFHpack.initial (get_ ++ first_) = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** One stream reset, the other going on *)
Definition both := pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++ pass_ Client 0 (head_ 3 5 (get_ ++ first_)).
Definition gives_up := both ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 0 (B "hel")) ++ out_ Client 0 (reset_ 1 8) ++
  pass_ Server 0 (data_ 1 0 (B "lo")) ++ pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (data_ 3 1 (B "abc")) ++ [Take_ Server].
(** The client resets stream 1 in the middle of its response.  What comes
    for it afterwards is read and not kept; it never has that response,
    and it has the other one. *)
Theorem other_goes_on : WRun lim top (told gives_up) (ends_in gives_up) /\ ResetBy Client 1 (units_of (told gives_up)) /\
  places (said_units Server 1 (told gives_up)) = [(0, 0); (1, 1); (2, 2)] /\ places (kept_units Client 1 (told gives_up)) = [(0, 0); (1, 1)] /\
  NeverU (units_of (told gives_up)) (Got Client 1) /\ NeverU (units_of (told gives_up)) (Finished Server 1) /\
  Delivered (told gives_up) Client 3 0 (kept_units Client 3 (told gives_up)) /\ events_of (kept_units Client 3 (told gives_up)) = [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")].
Proof.
  assert (G : goes gives_up = true) by (vm_compute; reflexivity). split; [exact (told_runs _ G)|]. split; [exists 2; vm_compute; auto 20|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply closed_never; [exact G|vm_compute; reflexivity..]|]. split; [apply closed_never_said; [exact G|vm_compute; reflexivity..]|].
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|vm_compute; reflexivity].
Qed.

(** ** Answered before the request has ended *)
Definition early := pass_ Client magic_len (head_ 1 4 (post_ ++ auth (B "a"))) ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "no")) ++ out_ Server 0 (reset_ 1 0).
Definition still := early ++ out_ Client 0 (data_ 1 1 (B "late")).
(** The response is whole at the client; the request will never be at the
    server, and the client, who has not read the reset, may still end
    it.  When it does the request was generated, and never got. *)
Theorem answered_early : WRun lim top (told early) (ends_in early) /\ Delivered (told early) Client 1 0 (kept_units Client 1 (told early)) /\
  NeverU (units_of (told early)) (Got Server 1) /\ OpenU (units_of (told early)) (Finished Client 1) /\
  Generated (told still) Client 1 0 (said_units Client 1 (told still)).
Proof.
  assert (G : goes early = true) by (vm_compute; reflexivity). assert (G' : goes still = true) by (vm_compute; reflexivity). split; [exact (told_runs _ G)|].
  split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|]. split; [apply closed_never; [exact G|vm_compute; reflexivity..]|].
  split; [|split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]]. split; [rewrite <- fin_there; intros F; vm_compute in F; discriminate F|].
  assert (E : exists u, units_of (told still) = units_of (told early) ++ u /\ finb Client 1 (units_of (told early) ++ u) = true).
  { exists (skipn (length (units_of (told early))) (units_of (told still))). assert (E : units_of (told still) = units_of (told early) ++ skipn (length (units_of (told early))) (units_of (told still))) by (vm_compute; reflexivity). rewrite <- E. split; [exact E|vm_compute; reflexivity]. }
  destruct E as (u & E & F). exists u, (w_u (ends_in still)). rewrite <- E. split; [exact (run_units _ G')|]. rewrite E. apply fin_there. exact F.
Qed.

(** ** GOAWAY *)
Definition leaving := pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++ out_ Client 0 (head_ 3 5 (get_ ++ first_)) ++ pass_ Server 0 (bye_ 1).
Definition after_all := leaving ++ [Take_ Server] ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "abc")) ++ [Stop Server; End_ Client true].
(** The server says that stream 1 is the last.  The client opens no other
    from then on.  Stream 1 goes on to its end.  Stream 3 was on its way:
    the server reads its request whole after having said that; the frame
    declares what it will process, and the execution does not enforce it. *)
Theorem last_words : WRun lim top (told leaving) (ends_in leaving) /\ OverU (Starts Client) (w_u (ends_in leaving)) /\ ~ Got Server 3 (units_of (told leaving)) /\
  WRun lim top (told after_all) (ends_in after_all) /\ (exists t, told after_all = told leaving ++ t) /\ Got Server 3 (units_of (told after_all)) /\ Delivered (told after_all) Client 1 0 (kept_units Client 1 (told after_all)).
Proof.
  split; [apply told_runs; vm_compute; reflexivity|]. split; [right; vm_compute; discriminate|]. split; [rewrite <- got_there; intros F; vm_compute in F; discriminate F|]. split; [apply told_runs; vm_compute; reflexivity|].
  split; [exists (skipn (length (told leaving)) (told after_all)); vm_compute; reflexivity|]. split; [apply got_there; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity].
Qed.

(** ** The connection lost in the middle of a frame *)
Definition lost := pass_ Client magic_len (head_ 1 5 (get_ ++ auth (B "a"))) ++ pass_ Server 0 (head_ 1 4 ok_) ++ [Say Server (data_ 1 1 (B "abc")); Put Server 12; Come Server 10; End_ Client false].
(** The response was generated whole and written whole; ten of the twelve
    octets of its last frame have arrived, and that frame is never read:
    no reset, no GOAWAY, and the server's side is as it was. *)
Theorem cut_short : WRun lim top (told lost) (ends_in lost) /\ Generated (told lost) Server 1 0 (said_units Server 1 (told lost)) /\ w_put (ends_in lost) Server = length (whole_ Server (w_txt (ends_in lost) Server)) /\
  stream_of lost Client 1 = HalfLocal /\ p_says (u_end (w_u (ends_in lost)) Server) = true /\ forall t s, WMore lim top (ends_in lost) t s -> w_got s Client <= 1.
Proof.
  assert (R : WRun lim top (told lost) (ends_in lost)) by (apply told_runs; vm_compute; reflexivity). split; [exact R|]. split; [split; [vm_compute; reflexivity|apply whole_last; vm_compute; reflexivity]|].
  do 3 (split; [vm_compute; reflexivity|]). intros t s M. apply (cut_unread _ _ _ _ Client 1 t s R); [vm_compute; reflexivity|vm_compute; lia|vm_compute; lia|exact M].
Qed.
