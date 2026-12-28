(** * SD-TR: an account of who answered whom that does not use the machine

    [TREarly.EOK] judges a record of facts.  Whether it lets too much
    through cannot be told by its own [owner] and [right_place].  Here is a
    small system of octets in which the truth is carried along:

    - every octet of a request bears the exchange that it was written for;
    - every octet that an origin writes bears all the octets that it had
      read for the request it was then answering ([say_]);
    - every octet put on a stream bears what it was copied from, or that
      the gateway made it up ([st_out]).

    [Right]: whatever an origin's octet on stream [i] was made from was
    written for exchange [i], and it was made from something.  No fact, no
    [owner], no span is in this definition.  [Led]: the weaker one, that
    the first octet read was written for [i].

    Connections carry any number of requests.  Origins may begin anywhere
    they have got to, pass over octets, read too little or too much, answer
    early, twice or unasked, and gateways may cut, choose and copy as they
    like.  [st_log] is the record that [TREarly] is given.

    - [led_sound]: if the record is accepted, and the gateway put on a
      stream what it recorded ([true_put]), then [Led].
    - [overrun]: but not [Right].  An origin that reads past the end of a
      request and answers before it is through has a response made from two
      exchanges, and the record does not show it.
    - [right_sound]: with one more thing on record, how much the origin had
      read when it answered ([kept_in]), [Right] follows.
    - [right_exactly]: and then, once the other facts fit together, the
      judgement is exact.
    - [false_own], [false_swap]: that the gateway's record is true has to be
      asked for.  "My own answer" is believed by the machine.
    - [starts_forward], [passed_over], [backwards]: that requests are begun
      in the order in which they were written is a property of reading a
      stream, not of the machine, and attribution does not need it.
    - [halt_free], [late_answer]: nor does it need what happens after a
      reset or a close to be restricted. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun TREarly.
Import ListNotations.
Local Abbreviation len := List.length.

(** ** The system *)
Record pipe := Pipe {
  p_up : list nat;            (* for each octet written upstream, the exchange *)
  p_pos : nat;                (* how far the origin has read *)
  p_eps : list (nat * nat);   (* the requests it has begun: first octet, octets read *)
  p_back : list (list nat);   (* for each octet of the way back, what the origin had read *)
  p_hpos : nat;               (* how far the gateway has read *)
  p_heard : list (nat * nat)  (* its responses *) }.
Record state := St {
  st_pipe : nat -> pipe;
  st_out : list (nat * option (list nat));  (* octets put on streams; None: the gateway's own *)
  st_log : list fact;
  st_read : list (msg * nat)  (* how much had been read when these octets were written *) }.
Definition start := St (fun _ => Pipe [] 0 [] [] 0 []) [] [] [].

Inductive act :=
| Write (i c n : nat)    (* the request of exchange i, n octets, on connection c *)
| Pass (c n : nat)       (* the origin reads n octets for no request *)
| Begin (c n : nat)      (* it begins a request and reads n octets of it *)
| More (c n : nat)       (* it reads on *)
| End (c : nat)          (* it takes this for the end of the request *)
| Say (c j n : nat)      (* it answers its j-th request with n octets *)
| Blurt (c n : nat)      (* it writes n octets that answer nothing *)
| Hear (c n : nat)       (* the gateway takes the next n octets for a response *)
| Pick (i c k : nat)     (* it settles exchange i on its k-th response of connection c *)
| Change (i c k : nat)   (* on an answer of its own in place of it *)
| Make (i : nat)         (* on one of its own *)
| Copy (i c x n : nat)   (* it puts octets [x, x+n) of the way back of c on stream i *)
| Fresh (i n : nat)      (* it puts octets that it made up *)
| Stop.

Definition set (f : nat -> pipe) c p := fun k => if k =? c then p else f k.
Definition slice {A} (a n : nat) (l : list A) := firstn n (skipn a l).
Definition started (i : nat) (s : state) : bool := existsb (fun q => fst q =? i) (st_out s).
Definition place_ i s : list fact := if started i s then [] else [Place i].
Definition does (s : state) (x : act) : option state :=
  let (f, o, l, r) := s in
  match x with
  | Write i c n => let p := f c in if 0 <? n then
      Some (St (set f c (Pipe (p_up p ++ repeat i n) (p_pos p) (p_eps p) (p_back p) (p_hpos p) (p_heard p))) o (l ++ [Sent i c (len (p_up p)) (len (p_up p) + n)]) r) else None
  | Pass c n => let p := f c in if p_pos p + n <=? len (p_up p) then
      Some (St (set f c (Pipe (p_up p) (p_pos p + n) (p_eps p) (p_back p) (p_hpos p) (p_heard p))) o l r) else None
  | Begin c n => let p := f c in if (0 <? n) && (p_pos p + n <=? len (p_up p)) then
      Some (St (set f c (Pipe (p_up p) (p_pos p + n) (p_eps p ++ [(p_pos p, n)]) (p_back p) (p_hpos p) (p_heard p))) o (l ++ [Began c (len (p_eps p)) (p_pos p)]) r) else None
  | More c n => let p := f c in match rev (p_eps p) with
      | (a, m) :: e => if (a + m =? p_pos p) && (p_pos p + n <=? len (p_up p)) then
          Some (St (set f c (Pipe (p_up p) (p_pos p + n) (rev e ++ [(a, m + n)]) (p_back p) (p_hpos p) (p_heard p))) o l r) else None
      | [] => None end
  | End c => let p := f c in match len (p_eps p) with S j => Some (St f o (l ++ [Consumed c j (p_pos p)]) r) | 0 => None end
  | Say c j n => let p := f c in match nth_error (p_eps p) j with
      | Some (a, m) => if 0 <? n then let b := len (p_back p) in
          Some (St (set f c (Pipe (p_up p) (p_pos p) (p_eps p) (p_back p ++ repeat (slice a m (p_up p)) n) (p_hpos p) (p_heard p))) o (l ++ [Answered c j b (b + n)]) (r ++ [((c, (b, b + n)), m)])) else None
      | None => None end
  | Blurt c n => let p := f c in Some (St (set f c (Pipe (p_up p) (p_pos p) (p_eps p) (p_back p ++ repeat [] n) (p_hpos p) (p_heard p))) o l r)
  | Hear c n => let p := f c in if (0 <? n) && (p_hpos p + n <=? len (p_back p)) then
      Some (St (set f c (Pipe (p_up p) (p_pos p) (p_eps p) (p_back p) (p_hpos p + n) (p_heard p ++ [(p_hpos p, p_hpos p + n)]))) o (l ++ [Read_ c (len (p_heard p)) (p_hpos p) (p_hpos p + n)]) r) else None
  | Pick i c k => Some (St f o (l ++ [Use i c k]) r)
  | Change i c k => Some (St f o (l ++ [Swap i c k]) r)
  | Make i => Some (St f o (l ++ [Own i]) r)
  | Copy i c x n => if (0 <? n) && (x + n <=? len (p_back (f c))) then
      Some (St f (o ++ map (fun A => (i, Some A)) (slice x n (p_back (f c)))) (l ++ place_ i s) r) else None
  | Fresh i n => if 0 <? n then Some (St f (o ++ repeat (i, None) n) (l ++ place_ i s) r) else None
  | Stop => Some (St f o (l ++ [Halt]) r) end.

(** What the gateway puts on a stream is what it recorded for it: octets of
    the response that it settled on, and nothing of an origin's where it
    recorded an answer of its own. *)
Definition true_put (s : state) (x : act) : bool :=
  match x with
  | Copy i c x n => match by_nat i (f_ans (gather (st_log s))) with
      | Some (Of c' k) => (c' =? c) && match nth_error (p_heard (st_pipe s c)) k with Some (a, b) => (a <=? x) && (x + n <=? b) | None => false end
      | _ => false end
  | Fresh i _ => is_in (by_nat i (f_ans (gather (st_log s))))
  | _ => true end.
Inductive Run (h : bool) : state -> Prop :=
| R_start : Run h start
| R_step s x s' : Run h s -> does s x = Some s' -> (h = true -> true_put s x = true) -> Run h s'.
Fixpoint play (h : bool) (s : state) (e : list act) : option state :=
  match e with [] => Some s | x :: e => if negb h || true_put s x then match does s x with Some s' => play h s' e | None => None end else None end.
Lemma play_run h e : forall s s', Run h s -> play h s e = Some s' -> Run h s'.
Proof.
  induction e as [|x e IH]; intros s s' R; cbn [play]; [now intros [= <-]|]. destruct (negb h || true_put s x) eqn:T; [|discriminate]. destruct (does s x) as [s1|] eqn:D; [|discriminate].
  apply IH. apply (R_step _ _ _ _ R D). intros ->. exact T.
Qed.
Lemma run_free h s : Run h s -> Run false s.
Proof. induction 1 as [|s x s' _ IH D _]; [constructor|]. exact (R_step _ _ _ _ IH D (fun E => False_ind _ (diff_false_true E))). Qed.

(** ** Who answered whom *)
Definition Right (s : state) : Prop := forall i A, In (i, Some A) (st_out s) -> A <> [] /\ forall k, In k A -> k = i.
Definition Led (s : state) : Prop := forall i A, In (i, Some A) (st_out s) -> hd_error A = Some i.
Theorem right_led s : Right s -> Led s.
Proof. intros H i A I. destruct (H _ _ I) as [N E]. destruct A as [|k A]; [now destruct N|]. cbn. now rewrite (E k (or_introl eq_refl)). Qed.

(** ** What the record says is so *)
Lemma set_same f c p : set f c p c = p.
Proof. unfold set. now rewrite Nat.eqb_refl. Qed.
Lemma set_other f c p k : k <> c -> set f c p k = f k.
Proof. unfold set. intros N. destruct (Nat.eqb_spec k c); [contradiction|reflexivity]. Qed.
Lemma slice_app {A} a n (l l' : list A) : a + n <= len l -> slice a n (l ++ l') = slice a n l.
Proof. intros L. unfold slice. rewrite skipn_app, firstn_app, length_skipn. replace (n - (len l - a)) with 0 by lia. cbn. apply app_nil_r. Qed.
Lemma slice_len {A} a n (l : list A) : a + n <= len l -> len (slice a n l) = n.
Proof. intros L. unfold slice. rewrite length_firstn, length_skipn. lia. Qed.
Lemma slice_nth {A} a n (l : list A) y : y < n -> nth_error (slice a n l) y = nth_error l (a + y).
Proof. intros L. unfold slice. rewrite nth_error_firstn. rewrite (proj2 (Nat.ltb_lt y n) L). now rewrite nth_error_skipn. Qed.
Lemma nth_old {A} (l l' : list A) n v : nth_error l n = Some v -> nth_error (l ++ l') n = Some v.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. now rewrite E. Qed.
Lemma nth_new {A} (l : list A) v n y : len l <= y < len l + n -> nth_error (l ++ repeat v n) y = Some v.
Proof. intros L. rewrite nth_error_app2 by lia. apply nth_error_repeat. lia. Qed.

Lemma grown {A} (l : list A) : exists z, l = l ++ z.
Proof. exists []. symmetry. apply app_nil_r. Qed.

Record Told (f : nat -> pipe) (l : list fact) (r : list (msg * nat)) : Prop := {
  t_up : forall i c a b y, In (Sent i c a b) l -> a <= y < b -> nth_error (p_up (f c)) y = Some i;
  t_began : forall c j a, In (Began c j a) l -> exists m, nth_error (p_eps (f c)) j = Some (a, m);
  t_eps : forall c j a m, nth_error (p_eps (f c)) j = Some (a, m) -> In (Began c j a) l /\ 0 < m /\ a + m <= p_pos (f c);
  t_pos : forall c, p_pos (f c) <= len (p_up (f c));
  t_said : forall c j s e, In (Answered c j s e) l -> s < e /\ exists a m, In (Began c j a) l /\ 0 < m /\ a + m <= len (p_up (f c)) /\ In ((c, (s, e)), m) r /\
    forall y, s <= y < e -> nth_error (p_back (f c)) y = Some (slice a m (p_up (f c)));
  t_much : forall c s e m, In ((c, (s, e)), m) r -> s < e /\ exists A, len A = m /\ forall y, s <= y < e -> nth_error (p_back (f c)) y = Some A;
  t_heard : forall c n s e, In (Read_ c n s e) l -> nth_error (p_heard (f c)) n = Some (s, e) }.
Lemma told_grow f l r c p l' r' : Told f l r ->
  (exists z, p_up p = p_up (f c) ++ z) -> (exists z, p_back p = p_back (f c) ++ z) -> (exists z, p_heard p = p_heard (f c) ++ z) -> p_pos p <= len (p_up p) ->
  (forall j a m, nth_error (p_eps (f c)) j = Some (a, m) -> exists m', nth_error (p_eps p) j = Some (a, m')) ->
  (forall j a m, nth_error (p_eps p) j = Some (a, m) -> In (Began c j a) (l ++ l') /\ 0 < m /\ a + m <= p_pos p) ->
  (forall x, In x l' -> match x with
    | Sent i c' a b => c' = c /\ forall y, a <= y < b -> nth_error (p_up p) y = Some i
    | Began c' j a => c' = c /\ exists m, nth_error (p_eps p) j = Some (a, m)
    | Answered c' j s e => c' = c /\ s < e /\ exists a m, In (Began c j a) l /\ 0 < m /\ a + m <= len (p_up p) /\ In ((c, (s, e)), m) r' /\ forall y, s <= y < e -> nth_error (p_back p) y = Some (slice a m (p_up p))
    | Read_ c' n s e => c' = c /\ nth_error (p_heard p) n = Some (s, e)
    | _ => True end) ->
  (forall c' s e m, In ((c', (s, e)), m) r' -> c' = c /\ s < e /\ exists A, len A = m /\ forall y, s <= y < e -> nth_error (p_back p) y = Some A) ->
  Told (set f c p) (l ++ l') (r ++ r').
Proof.
  intros [H1 H2 H3 H4 H5 H6 H7] Zu Zb Zh Lp E1 E2 N M.
  assert (Q : forall k, (exists z, p_up (set f c p k) = p_up (f k) ++ z) /\ (exists z, p_back (set f c p k) = p_back (f k) ++ z) /\ (exists z, p_heard (set f c p k) = p_heard (f k) ++ z)).
  { intros k. destruct (Nat.eq_dec k c) as [->|D]; [rewrite set_same; auto|rewrite (set_other _ _ _ _ D); repeat split; exists []; symmetry; apply app_nil_r]. }
  constructor.
  - intros i k a b y I Ly. destruct (Q k) as ((z & Z) & _). apply in_app_or in I as [I|I]; [rewrite Z; apply nth_old; exact (H1 _ _ _ _ _ I Ly)|]. destruct (N _ I) as [-> E]. rewrite set_same. exact (E _ Ly).
  - intros k j a I. apply in_app_or in I as [I|I].
    + destruct (H2 _ _ _ I) as (m & E). destruct (Nat.eq_dec k c) as [->|D]; [rewrite set_same; exact (E1 _ _ _ E)|rewrite (set_other _ _ _ _ D); eauto].
    + destruct (N _ I) as [-> E]. rewrite set_same. exact E.
  - intros k j a m. destruct (Nat.eq_dec k c) as [->|D]; [rewrite set_same; apply E2|rewrite (set_other _ _ _ _ D)]. intros E. destruct (H3 _ _ _ _ E) as (I & R). split; [apply in_or_app; now left|exact R].
  - intros k. destruct (Nat.eq_dec k c) as [->|D]; [now rewrite set_same|rewrite (set_other _ _ _ _ D); apply H4].
  - intros k j s e I. apply in_app_or in I as [I|I].
    + destruct (H5 _ _ _ _ I) as (L & a & m & I1 & I2 & I3 & I4 & I5). split; [exact L|]. exists a, m. destruct (Q k) as ((z & ->) & (z' & ->) & _). split; [apply in_or_app; now left|]. split; [exact I2|]. split; [rewrite length_app; lia|]. split; [apply in_or_app; now left|].
      intros y Ly. rewrite slice_app by exact I3. apply nth_old. exact (I5 y Ly).
    + destruct (N _ I) as (-> & L & a & m & I1 & I2 & I3 & I4 & I5). split; [exact L|]. exists a, m. rewrite set_same. split; [apply in_or_app; now left|]. split; [exact I2|]. split; [exact I3|]. split; [apply in_or_app; now right|exact I5].
  - intros k s e m I. apply in_app_or in I as [I|I].
    + destruct (H6 _ _ _ _ I) as (L & A & I1 & I2). split; [exact L|]. exists A. split; [exact I1|]. destruct (Q k) as (_ & (z & ->) & _). intros y Ly. apply nth_old. exact (I2 y Ly).
    + destruct (M _ _ _ _ I) as (-> & L & R). split; [exact L|]. now rewrite set_same.
  - intros k n s e I. apply in_app_or in I as [I|I]; [destruct (Q k) as (_ & _ & (z & ->)); apply nth_old; exact (H7 _ _ _ _ I)|]. destruct (N _ I) as [-> E]. rewrite set_same. exact E.
Qed.
Lemma told_same f l r l' : Told f l r -> (forall x, In x l' -> match x with Sent _ _ _ _ | Began _ _ _ | Answered _ _ _ _ | Read_ _ _ _ _ => False | _ => True end) -> Told f (l ++ l') r.
Proof.
  intros [H1 H2 H3 H4 H5 H6 H7] N. constructor; try assumption.
  - intros i k a b y I. apply in_app_or in I as [I|I]; [exact (H1 _ _ _ _ _ I)|destruct (N _ I)].
  - intros k j a I. apply in_app_or in I as [I|I]; [exact (H2 _ _ _ I)|destruct (N _ I)].
  - intros k j a m I. destruct (H3 _ _ _ _ I) as (I1 & I2). split; [apply in_or_app; now left|exact I2].
  - intros k j s e I. apply in_app_or in I as [I|I]; [|destruct (N _ I)]. destruct (H5 _ _ _ _ I) as (L & a & m & I1 & I2). split; [exact L|]. exists a, m. split; [apply in_or_app; now left|exact I2].
  - intros k n s e I. apply in_app_or in I as [I|I]; [exact (H7 _ _ _ _ I)|destruct (N _ I)].
Qed.
Lemma place_only i s x : In x (place_ i s) -> x = Place i.
Proof. unfold place_. destruct (started i s); [intros []|intros [<-|[]]; reflexivity]. Qed.
Theorem told_run h s : Run h s -> Told (st_pipe s) (st_log s) (st_read s).
Proof.
  induction 1 as [|[f o l r] x s' _ T D _].
  - constructor; cbn; try (intros; contradiction); try (intros c [|j]; discriminate); intros; lia.
  - cbn [st_pipe st_log st_read] in T. destruct x as [i c n|c n|c n|c n|c|c j n|c n|c n|i c k|i c k|i|i c x n|i n|]; cbn [does] in D.
    + destruct (0 <? n) eqn:L; [|discriminate D]. injection D as <-. cbn [st_pipe st_log st_read]. rewrite <- (app_nil_r r). apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown; eauto.
      * rewrite length_app. pose proof (t_pos _ _ _ T c). lia.
      * intros j a m E. destruct (t_eps _ _ _ T _ _ _ _ E) as (I1 & I2). split; [apply in_or_app; now left|exact I2].
      * intros x [<-|[]]. split; [reflexivity|]. intros y Ly. now apply nth_new.
      * intros ? ? ? ? [].
    + destruct (_ <=? _) eqn:L; [|discriminate D]. apply Nat.leb_le in L. injection D as <-. cbn [st_pipe st_log st_read]. rewrite <- (app_nil_r r), <- (app_nil_r l). apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown; eauto.
      * intros j a m E. destruct (t_eps _ _ _ T _ _ _ _ E) as (I1 & I2). split; [apply in_or_app; now left|lia].
      * intros x [].
      * intros ? ? ? ? [].
    + destruct (_ && _) eqn:L; [|discriminate D]. apply andb_true_iff in L as [L0 L]. apply Nat.ltb_lt in L0. apply Nat.leb_le in L. injection D as <-. cbn [st_pipe st_log st_read]. rewrite <- (app_nil_r r). apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown; eauto using nth_old.
      * intros j a m E. destruct (Nat.lt_ge_cases j (len (p_eps (f c)))) as [Lj|Lj].
        -- rewrite nth_error_app1 in E by exact Lj. destruct (t_eps _ _ _ T _ _ _ _ E) as (I1 & I2). split; [apply in_or_app; now left|lia].
        -- rewrite nth_error_app2 in E by exact Lj. destruct (j - len (p_eps (f c))) as [|[|?]] eqn:Z; try discriminate E. injection E as <- <-. assert (j = len (p_eps (f c))) as -> by lia. split; [apply in_elt|lia].
      * intros x [<-|[]]. split; [reflexivity|]. exists n. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
      * intros ? ? ? ? [].
    + destruct (rev (p_eps (f c))) as [|[a0 m0] e0] eqn:Er; [discriminate D|]. destruct (_ && _) eqn:L; [|discriminate D]. apply andb_true_iff in L as [L0 L]. apply Nat.eqb_eq in L0. apply Nat.leb_le in L. injection D as <-. cbn [st_pipe st_log st_read]. rewrite <- (app_nil_r r), <- (app_nil_r l).
      assert (Ee : p_eps (f c) = rev e0 ++ [(a0, m0)]) by (rewrite <- (rev_involutive (p_eps (f c))), Er; reflexivity).
      apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown.
      * intros j a m E. rewrite Ee in E. destruct (Nat.lt_ge_cases j (len (rev e0))) as [Lj|Lj]; [rewrite nth_error_app1 in * by exact Lj; eauto|]. rewrite nth_error_app2 in * by exact Lj. destruct (j - len (rev e0)) as [|[|?]]; try discriminate E. injection E as <- <-. cbn. eauto.
      * intros j a m E. destruct (Nat.lt_ge_cases j (len (rev e0))) as [Lj|Lj].
        -- rewrite nth_error_app1 in E by exact Lj. destruct (t_eps _ _ _ T c j a m) as (I1 & I2); [rewrite Ee; now apply nth_old|]. split; [apply in_or_app; now left|lia].
        -- rewrite nth_error_app2 in E by exact Lj. destruct (j - len (rev e0)) as [|[|?]] eqn:Z; try discriminate E. injection E as <- <-. destruct (t_eps _ _ _ T c j a0 m0) as (I1 & I2); [rewrite Ee, nth_error_app2, Z by exact Lj; reflexivity|]. split; [apply in_or_app; now left|lia].
      * intros x [].
      * intros ? ? ? ? [].
    + destruct (len _); [discriminate D|]. injection D as <-. cbn [st_pipe st_log st_read]. apply told_same; [exact T|]. intros x [<-|[]]. exact I.
    + destruct (nth_error (p_eps (f c)) j) as [[a m]|] eqn:E; [|discriminate D]. destruct (0 <? n) eqn:L; [|discriminate D]. apply Nat.ltb_lt in L. injection D as <-. cbn [st_pipe st_log st_read]. destruct (t_eps _ _ _ T _ _ _ _ E) as (I1 & I2 & I3). pose proof (t_pos _ _ _ T c) as Lp.
      apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown; eauto.
      * intros j' a' m' E'. destruct (t_eps _ _ _ T _ _ _ _ E') as (J1 & J2). split; [apply in_or_app; now left|exact J2].
      * intros x [<-|[]]. split; [reflexivity|]. split; [lia|]. exists a, m. split; [exact I1|]. split; [exact I2|]. split; [lia|]. split; [now left|]. intros y Ly. now apply nth_new.
      * intros c' s e m' [I|[]]. injection I as <- <- <- <-. split; [reflexivity|]. split; [lia|]. exists (slice a m (p_up (f c))). split; [apply slice_len; lia|]. intros y Ly. now apply nth_new.
    + injection D as <-. cbn [st_pipe st_log st_read]. rewrite <- (app_nil_r r), <- (app_nil_r l). apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown; eauto.
      * exact (t_pos _ _ _ T c).
      * intros j a m E. destruct (t_eps _ _ _ T _ _ _ _ E) as (I1 & I2). split; [apply in_or_app; now left|exact I2].
      * intros x [].
      * intros ? ? ? ? [].
    + destruct (_ && _) eqn:L; [|discriminate D]. injection D as <-. cbn [st_pipe st_log st_read]. rewrite <- (app_nil_r r). apply told_grow; cbn [p_up p_eps p_pos p_back p_heard]; auto using grown; eauto.
      * exact (t_pos _ _ _ T c).
      * intros j a m E. destruct (t_eps _ _ _ T _ _ _ _ E) as (I1 & I2). split; [apply in_or_app; now left|exact I2].
      * intros x [<-|[]]. split; [reflexivity|]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
      * intros ? ? ? ? [].
    + injection D as <-. apply told_same; [exact T|]. intros x [<-|[]]. exact I.
    + injection D as <-. apply told_same; [exact T|]. intros x [<-|[]]. exact I.
    + injection D as <-. apply told_same; [exact T|]. intros x [<-|[]]. exact I.
    + destruct (_ && _); [|discriminate D]. injection D as <-. apply told_same; [exact T|]. intros z Iz. apply place_only in Iz as ->. exact I.
    + destruct (0 <? n); [|discriminate D]. injection D as <-. apply told_same; [exact T|]. intros z Iz. apply place_only in Iz as ->. exact I.
    + injection D as <-. apply told_same; [exact T|]. intros x [<-|[]]. exact I.
Qed.

(** ** What is put on a stream *)
Lemma settle_one p : EOK p -> forall i u v, In (i, u) (f_ans (gather p)) -> In (i, v) (f_ans (gather p)) -> u = v.
Proof.
  induction p as [|x p IH] using rev_ind; [intros _ i u v []|]. intros K. apply eok_last in K as [K A]. specialize (IH K). rewrite gather_snoc.
  assert (S : forall i0 z, is_in (by_nat i0 (f_ans (gather p))) = false -> forall i u v, In (i, u) (f_ans (gather p) ++ [(i0, z)]) -> In (i, v) (f_ans (gather p) ++ [(i0, z)]) -> u = v).
  { intros i0 z N i u v I J. assert (Q : forall t, ~ In (i0, t) (f_ans (gather p))) by (intros t It; unfold by_nat in N; destruct (find _ _) eqn:F; [discriminate N|]; pose proof (find_none _ _ F _ It) as X; cbn in X; rewrite Nat.eqb_refl in X; discriminate X).
    apply in_app_or in I as [I|[I|[]]]; apply in_app_or in J as [J|[J|[]]]; [exact (IH _ _ _ I J)|injection J as -> ->; destruct (Q _ I)|injection I as -> ->; destruct (Q _ J)|congruence]. }
  destruct (gather p) as [s g d z r n]. cbn [f_ans] in *. destruct x; cbn [add f_ans allowed_ fits] in *; try exact IH; rewrite ?andb_true_iff, ?negb_true_iff in A; apply S; tauto.
Qed.
Lemma mine_there i : forall p, In (Own i) p \/ (exists c n, In (Swap i c n) p) -> In (i, Mine_) (f_ans (gather p)).
Proof.
  induction p as [|x p IH] using rev_ind; [intros [[]|(c & n & [])]|]. rewrite gather_snoc. destruct (gather p) as [s g d z r a]. cbn [f_ans] in IH. intros H.
  assert (Q : In (i, Mine_) a \/ x = Own i \/ exists c n, x = Swap i c n) by (destruct H as [I|(c & n & I)]; apply in_app_or in I as [I|[I|[]]]; subst; eauto 7).
  destruct Q as [Q|[->|(c & n & ->)]]; [destruct x; cbn [add f_ans]; try exact Q; apply in_or_app; now left|apply in_elt..].
Qed.
Record Put_ (s : state) : Prop := {
  pt_from : forall i A, In (i, Some A) (st_out s) -> exists c k a b y, In (Use i c k) (st_log s) /\ nth_error (p_heard (st_pipe s c)) k = Some (a, b) /\ a <= y < b /\ nth_error (p_back (st_pipe s c)) y = Some A;
  pt_place : forall i z, In (i, z) (st_out s) -> In (Place i) (st_log s);
  pt_after : forall u i v, st_log s = u ++ Place i :: v -> is_in (by_nat i (f_ans (gather u))) = true }.
Lemma started_ok i s : started i s = true <-> exists z, In (i, z) (st_out s).
Proof. unfold started. rewrite existsb_exists. split; [intros ([j z] & I & E); apply Nat.eqb_eq in E; cbn in E; subst j; eauto|intros (z & I); exists (i, z); split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma put_grow s s' : Put_ s -> st_out s' = st_out s -> (exists z, st_log s' = st_log s ++ z /\ forall i, ~ In (Place i) z) ->
  (forall c, (exists z, p_back (st_pipe s' c) = p_back (st_pipe s c) ++ z) /\ exists z, p_heard (st_pipe s' c) = p_heard (st_pipe s c) ++ z) -> Put_ s'.
Proof.
  intros [H1 H2 H3] Eo (l & El & N) G. constructor.
  - intros i A. rewrite Eo, El. intros I. destruct (H1 _ _ I) as (c & k & a & b & y & I1 & I2 & L & I3). destruct (G c) as [(z & Z) (z' & Z')]. exists c, k, a, b, y. rewrite Z, Z'. split; [apply in_or_app; now left|]. split; [now apply nth_old|]. split; [exact L|now apply nth_old].
  - intros i z. rewrite Eo, El. intros I. apply in_or_app. left. exact (H2 _ _ I).
  - intros u i v. rewrite El. intros E. destruct (List.app_eq_app _ _ _ _ E) as (q & [[E1 E2]|[E1 E2]]).
    + destruct q as [|x q]; [cbn in E2; destruct (N i); rewrite <- E2; now left|]. cbn in E2. injection E2 as <- _. exact (H3 _ _ _ E1).
    + destruct (N i). rewrite E2. apply in_elt.
Qed.
Lemma slice_in {A} a n (l : list A) v : In v (slice a n l) -> exists y, a <= y < a + n /\ nth_error l y = Some v.
Proof.
  intros I. apply In_nth_error in I as (y & E). assert (y < n) by (assert (y < len (slice a n l)) by (apply nth_error_Some; now rewrite E); unfold slice in *; rewrite length_firstn in *; lia).
  rewrite slice_nth in E by assumption. exists (a + y). split; [lia|exact E].
Qed.
Theorem put_run s : Run true s -> Put_ s.
Proof.
  induction 1 as [|[f o l r] x s' _ T D Tr].
  - constructor; cbn; [intros i A []|intros i z []|intros [|? ?]; discriminate].
  - specialize (Tr eq_refl). assert (Sm : forall k, (exists z, p_back (f k) = p_back (f k) ++ z) /\ exists z, p_heard (f k) = p_heard (f k) ++ z) by (intros k; split; apply grown).
    assert (Se : forall c p, (exists z, p_back p = p_back (f c) ++ z) -> (exists z, p_heard p = p_heard (f c) ++ z) -> forall k, (exists z, p_back (set f c p k) = p_back (f k) ++ z) /\ exists z, p_heard (set f c p k) = p_heard (f k) ++ z).
    { intros c p E1 E2 k. destruct (Nat.eq_dec k c) as [->|Dk]; [rewrite set_same; auto|rewrite (set_other _ _ _ _ Dk); apply Sm]. }
    assert (Pl : forall i o', is_in (by_nat i (f_ans (gather l))) = true -> o' <> [] -> (forall z, In z o' -> fst z = i /\ forall A, snd z = Some A -> exists c k a b y, In (Use i c k) l /\ nth_error (p_heard (f c)) k = Some (a, b) /\ a <= y < b /\ nth_error (p_back (f c)) y = Some A) ->
      Put_ (St f (o ++ o') (l ++ place_ i (St f o l r)) r)).
    { intros i o' S Ne Q. destruct T as [H1 H2 H3]. constructor; cbn [st_out st_log st_pipe] in *.
      - intros j A I. apply in_app_or in I as [I|I].
        + destruct (H1 _ _ I) as (c & k & a & b & y & I1 & R). exists c, k, a, b, y. split; [apply in_or_app; now left|exact R].
        + destruct (Q _ I) as [E R]. cbn in E. subst j. destruct (R A eq_refl) as (c & k & a & b & y & I1 & R'). exists c, k, a, b, y. split; [apply in_or_app; now left|exact R'].
      - intros j z I. apply in_app_or in I as [I|I]; [apply in_or_app; left; exact (H2 _ _ I)|]. destruct (Q _ I) as [E _]. cbn in E. subst j. unfold place_. destruct (started i _) eqn:Es; [|apply in_elt].
        apply started_ok in Es as (z' & I'). apply in_or_app. left. exact (H2 _ _ I').
      - intros u j v E. unfold place_ in E. destruct (started i _); [rewrite app_nil_r in E; exact (H3 _ _ _ E)|]. destruct v as [|z0 v] using rev_ind.
        + apply app_inj_tail in E as [<- [= <-]]. exact S.
        + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. exact (H3 _ _ _ eq_refl). }
    destruct x as [i c n|c n|c n|c n|c|c j n|c n|c n|i c k|i c k|i|i c x n|i n|]; cbn [does] in D.
    1-11: repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-.
    all: try (apply (put_grow _ _ T); [reflexivity| |cbn [st_pipe]; first [exact Sm|apply Se; cbn [p_back p_heard]; first [apply grown|eexists; reflexivity]]]; cbn [st_log];
      first [exists []; split; [symmetry; apply app_nil_r|intros ? []]|eexists; split; [reflexivity|intros ? [E|[]]; discriminate E]]).
    + destruct (_ && _) eqn:L; [|discriminate D]. apply andb_true_iff in L as [L0 L]. apply Nat.ltb_lt in L0. apply Nat.leb_le in L. injection D as <-. cbn [true_put st_log st_pipe] in Tr. destruct (by_nat i _) as [[c' k|]|] eqn:E; try discriminate Tr. apply andb_true_iff in Tr as [Ec Tr]. apply Nat.eqb_eq in Ec. subst c'. destruct (nth_error _ k) as [[a b]|] eqn:Eh; [|discriminate Tr]. apply andb_true_iff in Tr as [L1 L2]. apply Nat.leb_le in L1, L2.
      apply Pl; [now rewrite E| |].
      * intros N. apply (f_equal (@len _)) in N. rewrite length_map, slice_len in N by exact L. cbn in N. lia.
      * intros z I. apply in_map_iff in I as (A & <- & I). split; [reflexivity|]. intros A' [= <-]. apply slice_in in I as (y & Ly & I). exists c, k, a, b, y. split; [apply in_used; now apply look_nat|]. split; [exact Eh|]. split; [lia|exact I].
    + destruct (0 <? n) eqn:L0; [|discriminate D]. injection D as <-. cbn [true_put st_log] in Tr. apply Pl; [exact Tr| |].
      * destruct n; [discriminate L0|discriminate].
      * intros z I. apply repeat_spec in I as ->. split; [reflexivity|]. intros A [=].
    + injection D as <-. apply (put_grow _ _ T); [reflexivity| |exact Sm]. eexists. split; [reflexivity|]. intros ? [E|[]]. discriminate E.
Qed.

(** ** The judge, with one more thing on record *)
Definition kept_in (w : facts) (r : list (msg * nat)) (i : nat) : bool :=
  match by_nat i (f_ans w) with
  | Some (Of c n) => match by_span (c, n) (f_read w) with
      | Some s => match by_msg (c, s) (f_said w), by_msg (c, s) r with
          | Some j, Some m => match by_span (c, j) (f_began w) with
              | Some a => match by_span (c, a) (f_sent w) with Some (b, _) => a + m <=? b | None => false end
              | None => false end
          | _, _ => false end
      | None => false end
  | _ => true end.
Definition Judge (s : state) : Prop := EOK (st_log s) /\ forall i, In (Place i) (st_log s) -> kept_in (gather (st_log s)) (st_read s) i = true.

(** Where the octets on a stream come from, looked up in the record. *)
Lemma octet_from s i A : Run true s -> EOK (unplaced (st_log s)) -> In (i, Some A) (st_out s) -> forall c n u, by_nat i (f_ans (gather (st_log s))) = Some (Of c n) -> by_span (c, n) (f_read (gather (st_log s))) = Some u ->
  exists y, fst u <= y < snd u /\ nth_error (p_back (st_pipe s c)) y = Some A.
Proof.
  intros R K I c n u E1 E2. destruct (pt_from _ (put_run _ R) _ _ I) as (c' & k & a & b & y & I1 & I2 & L & I3). apply look_nat in E1. apply in_used in I1.
  pose proof (settle_one _ K i (Of c n) (Of c' k)) as Q. rewrite gather_unplaced in Q. specialize (Q E1 I1). injection Q as <- <-. destruct u as [u1 u2]. apply look_span, in_read in E2. rewrite (t_heard _ _ _ (told_run _ _ R) _ _ _ _ E2) in I2. injection I2 as <- <-. exists y. auto.
Qed.
Lemma label_is s c u j a A y : Run true s -> by_msg (c, u) (f_said (gather (st_log s))) = Some j -> (forall a', In (Began c j a') (st_log s) -> a' = a) -> fst u <= y < snd u -> nth_error (p_back (st_pipe s c)) y = Some A ->
  exists m, 0 < m /\ a + m <= len (p_up (st_pipe s c)) /\ In ((c, u), m) (st_read s) /\ A = slice a m (p_up (st_pipe s c)).
Proof.
  intros R E1 U L E2. destruct u as [u1 u2]. apply look_msg, in_said in E1. destruct (t_said _ _ _ (told_run _ _ R) _ _ _ _ E1) as (_ & a' & m & I1 & I2 & I3 & I4 & I5). apply U in I1 as ->. exists m. repeat (split; [assumption|]). rewrite (I5 _ L) in E2. now injection E2.
Qed.
Lemma slice_hd {A} a m (l : list A) : 0 < m -> hd_error (slice a m l) = nth_error l a.
Proof. intros L. transitivity (nth_error (slice a m l) 0); [now destruct (slice a m l)|]. rewrite slice_nth by exact L. now rewrite Nat.add_0_r. Qed.
Lemma began_same s h c j a a' : Run h s -> In (Began c j a) (st_log s) -> In (Began c j a') (st_log s) -> a' = a.
Proof. intros R I J. destruct (t_began _ _ _ (told_run _ _ R) _ _ _ I) as (m & E). destruct (t_began _ _ _ (told_run _ _ R) _ _ _ J) as (m' & E'). congruence. Qed.

Lemma eok_unplaced p : EOK p -> EOK (unplaced p).
Proof. intros K. exact (proj1 (proj1 (only_place p) K)). Qed.
Theorem led_sound s : Run true s -> EOK (st_log s) -> Led s.
Proof.
  intros R K i A I. pose proof (pt_place _ (put_run _ R) _ _ I) as P. pose proof (put_run _ R) as Pr. destruct (pt_from _ Pr _ _ I) as (c & k & u1 & u2 & y & I1 & I2 & L & I3).
  apply in_split in P as (p1 & p2 & E). assert (Sub : forall x, In x p1 -> In x (st_log s)) by (intros x Ix; rewrite E; apply in_or_app; now left).
  pose proof K as K0. rewrite E in K0. pose proof (proj2 (in_used i c k (st_log s)) I1) as I1'. destruct (placed_right _ _ _ K0) as [(c' & n & s1 & e1 & j & a & b & J1 & J2 & J3 & J4 & J5)|M].
  - apply Sub in J1, J2, J3, J4, J5. pose proof (settle_one _ K _ _ _ (proj2 (in_used i c' n _) J1) I1') as Q. injection Q as -> ->. pose proof (told_run _ _ R) as T.
    rewrite (t_heard _ _ _ T _ _ _ _ J2) in I2. injection I2 as -> ->. destruct (t_said _ _ _ T _ _ _ _ J3) as (_ & a' & m & B1 & B2 & B3 & _ & B4). rewrite (B4 _ L) in I3. injection I3 as <-. rewrite (began_same _ _ _ _ _ _ R J4 B1).
    rewrite (slice_hd _ _ _ B2). apply (t_up _ _ _ T _ _ _ _ _ J5). pose proof (sent_full _ _ _ _ _ K J5). lia.
  - assert (M' : In (Own i) (st_log s) \/ exists c n, In (Swap i c n) (st_log s)) by (destruct M as [M|(c' & n & M)]; [left; now apply Sub|right; exists c', n; now apply Sub]). apply mine_there in M'. pose proof (settle_one _ K _ _ _ M' I1') as Q. discriminate Q.
Qed.
Theorem right_sound s : Run true s -> Judge s -> Right s.
Proof.
  intros R [K Kp] i A I. pose proof (led_sound _ R K _ _ I) as Hd. split; [intros ->; discriminate Hd|]. pose proof (put_run _ R) as Pr. pose proof (told_run _ _ R) as T.
  specialize (Kp i (pt_place _ Pr _ _ I)). destruct (pt_from _ Pr _ _ I) as (c0 & k0 & _ & _ & _ & I1 & _). apply in_used in I1. unfold kept_in in Kp. destruct (by_nat i _) as [[c n|]|] eqn:E1.
  - destruct (by_span (c, n) _) as [u|] eqn:E2; [|discriminate Kp]. destruct (by_msg (c, u) (f_said _)) as [j|] eqn:E3; [|discriminate Kp]. destruct (by_msg (c, u) (st_read s)) as [m|] eqn:E4; [|discriminate Kp]. destruct (by_span (c, j) _) as [a|] eqn:E5; [|discriminate Kp]. destruct (by_span (c, a) _) as [[b i']|] eqn:E6; [|discriminate Kp]. apply Nat.leb_le in Kp.
    destruct (octet_from _ _ _ R (eok_unplaced _ K) I _ _ _ E1 E2) as (y & L & Y). apply look_span, in_began in E5. destruct (label_is _ _ _ _ a _ _ R E3 (fun a' J => began_same _ _ _ _ _ _ R E5 J) L Y) as (m' & M1 & M2 & _ & ->).
    apply look_msg in E4. destruct u as [u1 u2]. destruct (t_much _ _ _ T _ _ _ _ E4) as (_ & A' & Q1 & Q2). cbn [fst snd] in L. rewrite (Q2 _ L) in Y. injection Y as ->. rewrite slice_len in Q1 by exact M2. subst m'.
    apply look_span, in_sent in E6. rewrite (slice_hd _ _ _ M1) in Hd. rewrite (t_up _ _ _ T _ _ _ _ a E6) in Hd by lia. injection Hd as ->. intros k Ik. apply slice_in in Ik as (z & Lz & Ez). rewrite (t_up _ _ _ T _ _ _ _ z E6) in Ez by lia. now injection Ez.
  - pose proof (settle_one _ K _ _ _ (look_nat _ _ _ E1) I1) as Q. discriminate Q.
  - assert (N : is_in (by_nat i (f_ans (gather (st_log s)))) = true) by (apply by_nat_in; exact (in_map fst _ _ I1)). rewrite E1 in N. discriminate N.
Qed.

(** ** And lets nothing right go unaccepted *)
Lemma has_span {A} k (l : list (span * A)) v : In (k, v) l -> exists v', by_span k l = Some v'.
Proof. intros I. destruct (by_span k l) as [v'|] eqn:E; [eauto|]. pose proof (proj2 (by_span_in k l) (in_map fst _ _ I)) as N. rewrite E in N. discriminate N. Qed.
Lemma has_msg {A} k (l : list (msg * A)) v : In (k, v) l -> exists v', by_msg k l = Some v'.
Proof.
  intros I. unfold by_msg. destruct (find _ l) as [q|] eqn:F; [cbn; eauto|]. pose proof (find_none _ _ F _ I) as X. cbn [fst] in X. rewrite (proj2 (eqm_ok k k) eq_refl) in X. discriminate X.
Qed.
Definition asked_for (x y : fact) : Prop := match x with
  | Use i c n => exists s e, y = Read_ c n s e
  | Read_ c n s e => exists j, y = Answered c j s e
  | Answered c j s e => exists a, y = Began c j a
  | Began c j a => exists b i, y = Sent i c a b
  | _ => y = x end.
Lemma cause_there p x : EOK p -> In x p -> exists y, asked_for x y /\ In y p.
Proof.
  intros K I. pose proof I as I0. apply in_split in I as (u & v & ->). pose proof (proj1 (eok_iff _) K u _ v eq_refl) as F.
  destruct x as [i c a b|c j a|c j b|c j s e|c n s e|i c n|i c n|i|i|]; cbn [allowed_ fits asked_for] in *; rewrite ?andb_true_iff in F; try (eexists; split; [reflexivity|exact I0]).
  - destruct F as [[F _] _]. destruct (by_span (c, a) _) as [[b i]|] eqn:E; [|discriminate F]. apply look_span, in_sent in E. eexists. split; [eauto|apply in_or_app; left; exact E].
  - destruct F as [[F _] _]. destruct (by_span (c, j) _) as [a|] eqn:E; [|discriminate F]. apply look_span, in_began in E. eexists. split; [eauto|apply in_or_app; left; exact E].
  - destruct F as [[F _] _]. match type of F with context [by_msg ?q ?l] => destruct (by_msg q l) as [j|] eqn:E; [|discriminate F] end. apply look_msg, in_said in E. eexists. split; [eauto|apply in_or_app; left; exact E].
  - destruct F as [F _]. destruct (by_span (c, n) _) as [[s e]|] eqn:E; [|discriminate F]. apply look_span, in_read in E. eexists. split; [eauto|apply in_or_app; left; exact E].
Qed.
(** Everything about a response used can be looked up. *)
Lemma looked_up p i c n : EOK p -> In (Use i c n) p -> exists u j a b k, by_span (c, n) (f_read (gather p)) = Some u /\ by_msg (c, u) (f_said (gather p)) = Some j /\ by_span (c, j) (f_began (gather p)) = Some a /\ by_span (c, a) (f_sent (gather p)) = Some (b, k).
Proof.
  intros K I. destruct (cause_there _ _ K I) as (y & (s & e & ->) & I1). destruct (has_span _ _ _ (proj2 (in_read _ _ _ _ _) I1)) as ([s1 e1] & E1). pose proof (proj1 (in_read _ _ _ _ _) (look_span _ _ _ E1)) as J1.
  destruct (cause_there _ _ K J1) as (y & (j & ->) & I2). destruct (has_msg _ _ _ (proj2 (in_said _ _ _ _ _) I2)) as (j1 & E2). pose proof (proj1 (in_said _ _ _ _ _) (look_msg _ _ _ E2)) as J2.
  destruct (cause_there _ _ K J2) as (y & (a & ->) & I3). destruct (has_span _ _ _ (proj2 (in_began _ _ _ _) I3)) as (a1 & E3). pose proof (proj1 (in_began _ _ _ _) (look_span _ _ _ E3)) as J3.
  destruct (cause_there _ _ K J3) as (y & (b & k & ->) & I4). destruct (has_span _ _ _ (proj2 (in_sent _ _ _ _ _) I4)) as ([b1 k1] & E4). exists (s1, e1), j1, a1, b1, k1. auto.
Qed.
Lemma in_unplaced x p : In x (unplaced p) <-> In x p /\ placing x = false.
Proof. unfold unplaced. rewrite filter_In. now rewrite negb_true_iff. Qed.
Lemma unplaced_app p q : unplaced (p ++ q) = unplaced p ++ unplaced q.
Proof. apply filter_app. Qed.
Lemma covered h s : Run h s -> forall c y i, nth_error (p_up (st_pipe s c)) y = Some i -> exists a b, In (Sent i c a b) (st_log s) /\ a <= y < b.
Proof.
  induction 1 as [|[f o l r] x s' _ T D _]; [intros c [|y]; discriminate|]. cbn [st_pipe st_log] in T.
  assert (Q : forall f' o' l' r', (forall c, p_up (f' c) = p_up (f c)) -> (exists z, l' = l ++ z) -> forall c y i, nth_error (p_up (st_pipe (St f' o' l' r') c)) y = Some i -> exists a b, In (Sent i c a b) (st_log (St f' o' l' r')) /\ a <= y < b).
  { intros f' o' l' r' E (z & ->) c y i. cbn [st_pipe st_log]. rewrite E. intros N. destruct (T _ _ _ N) as (a & b & I & L). exists a, b. split; [apply in_or_app; now left|exact L]. }
  assert (Se : forall c p, p_up p = p_up (f c) -> forall k, p_up (set f c p k) = p_up (f k)) by (intros c p E k; unfold set; destruct (Nat.eqb_spec k c) as [->|]; auto).
  destruct x as [i c n|c n|c n|c n|c|c j n|c n|c n|i c k|i c k|i|i c x n|i n|]; cbn [does] in D.
  - destruct (0 <? n); [|discriminate D]. injection D as <-. cbn [st_pipe st_log]. intros k y i' N. destruct (Nat.eq_dec k c) as [->|Dk].
    + rewrite set_same in N. cbn [p_up] in N. destruct (Nat.lt_ge_cases y (len (p_up (f c)))) as [L|L].
      * rewrite nth_error_app1 in N by exact L. destruct (T _ _ _ N) as (a & b & I & L'). exists a, b. split; [apply in_or_app; now left|exact L'].
      * rewrite nth_error_app2 in N by exact L. assert (y - len (p_up (f c)) < n) by (rewrite <- (repeat_length i n); apply nth_error_Some; now rewrite N). rewrite nth_error_repeat in N by assumption. injection N as <-. eexists _, _. split; [apply in_elt|lia].
    + rewrite (set_other _ _ _ _ Dk) in N. destruct (T _ _ _ N) as (a & b & I & L). exists a, b. split; [apply in_or_app; now left|exact L].
  - destruct (_ <=? _); [|discriminate D]. injection D as <-. apply Q; [now apply Se|apply grown].
  - destruct (_ && _); [|discriminate D]. injection D as <-. apply Q; [now apply Se|eauto].
  - destruct (rev _) as [|[? ?] ?]; [discriminate D|]. destruct (_ && _); [|discriminate D]. injection D as <-. apply Q; [now apply Se|apply grown].
  - destruct (len _); [discriminate D|]. injection D as <-. apply Q; eauto.
  - destruct (nth_error _ j) as [[? ?]|]; [|discriminate D]. destruct (0 <? n); [|discriminate D]. injection D as <-. apply Q; [now apply Se|eauto].
  - injection D as <-. apply Q; [now apply Se|apply grown].
  - destruct (_ && _); [|discriminate D]. injection D as <-. apply Q; [now apply Se|eauto].
  - injection D as <-. apply Q; eauto.
  - injection D as <-. apply Q; eauto.
  - injection D as <-. apply Q; eauto.
  - destruct (_ && _); [|discriminate D]. injection D as <-. apply Q; eauto.
  - destruct (0 <? n); [|discriminate D]. injection D as <-. apply Q; eauto.
  - injection D as <-. apply Q; eauto.
Qed.
(** Each exchange has one request on a connection; and where the gateway
    settled on a response and has begun the answer, some of the response is
    in it. *)
Definition Once (s : state) : Prop := forall i c a b a' b', In (Sent i c a b) (st_log s) -> In (Sent i c a' b') (st_log s) -> a = a'.
Definition Shown (s : state) : Prop := forall i c n, In (Place i) (st_log s) -> In (Use i c n) (st_log s) -> exists A, In (i, Some A) (st_out s).
Theorem right_exactly s : Run true s -> Once s -> Shown s -> EOK (unplaced (st_log s)) -> (Judge s <-> Right s).
Proof.
  intros R On Sh U. split; [exact (right_sound s R)|]. intros Ri. pose proof (put_run _ R) as Pr. pose proof (told_run _ _ R) as T.
  assert (Main : forall i c n u j a b k, In (Place i) (st_log s) -> by_nat i (f_ans (gather (st_log s))) = Some (Of c n) -> by_span (c, n) (f_read (gather (st_log s))) = Some u -> by_msg (c, u) (f_said (gather (st_log s))) = Some j ->
    In (Began c j a) (st_log s) -> In (Sent k c a b) (st_log s) -> k = i /\ exists m, by_msg (c, u) (st_read s) = Some m /\ a + m <= b).
  { intros i c n u j a b k P E1 E2 E3 E4 E5. pose proof (proj1 (in_used _ _ _ _) (look_nat _ _ _ E1)) as I1. destruct (Sh _ _ _ P I1) as (A & I). destruct (octet_from _ _ _ R U I _ _ _ E1 E2) as (y & L & Y).
    destruct (label_is _ _ _ _ a _ _ R E3 (fun a' J => began_same _ _ _ _ _ _ R E4 J) L Y) as (m & M1 & M2 & M3 & ->). destruct (Ri _ _ I) as [_ Al].
    pose proof (sent_full _ _ _ _ _ U (proj2 (in_unplaced _ _) (conj E5 eq_refl))) as Lab.
    assert (Tag : forall z v, a <= z < a + m -> nth_error (p_up (st_pipe s c)) z = Some v -> v = i).
    { intros z v Lz Ez. apply Al. apply (nth_error_In _ (z - a)). rewrite slice_nth by lia. replace (a + (z - a)) with z by lia. exact Ez. }
    assert (k = i) as -> by (apply (Tag a k); [lia|exact (t_up _ _ _ T _ _ _ _ a E5 ltac:(lia))]). split; [reflexivity|].
    destruct (has_msg _ _ _ M3) as (m' & Em). exists m'. split; [exact Em|]. apply look_msg in Em. destruct u as [u1 u2]. destruct (t_much _ _ _ T _ _ _ _ Em) as (_ & A' & Q1 & Q2). rewrite (Q2 _ L) in Y. injection Y as ->. rewrite slice_len in Q1 by exact M2. subst m'.
    destruct (Nat.le_gt_cases (a + m) b) as [Lb|Lb]; [exact Lb|exfalso]. destruct (nth_error (p_up (st_pipe s c)) b) as [v|] eqn:Eb; [|apply nth_error_None in Eb; lia]. rewrite (Tag b v ltac:(lia) Eb) in Eb.
    destruct (covered _ _ R _ _ _ Eb) as (a1 & b1 & I2 & L2). pose proof (On _ _ _ _ _ _ E5 I2) as <-. destruct (start_one _ _ _ _ _ _ _ U (proj2 (in_unplaced _ _) (conj E5 eq_refl)) (proj2 (in_unplaced _ _) (conj I2 eq_refl))) as [_ <-]. lia. }
  assert (Up : forall p q, st_log s = p ++ q -> EOK (unplaced p)) by (intros p q E; rewrite E, unplaced_app in U; exact (eok_before _ _ U)).
  split.
  - apply only_place. split; [exact U|]. intros p i q E. pose proof (Up _ _ E) as Kp. pose proof (pt_after _ Pr _ _ _ E) as S. unfold right_place. destruct (by_nat i _) as [[c n|]|] eqn:E1; [|reflexivity|discriminate S].
    assert (Sub : forall x, In x p -> In x (st_log s)) by (intros x Ix; rewrite E; apply in_or_app; now left).
    pose proof (proj1 (in_used _ _ _ _) (look_nat _ _ _ E1)) as I1. destruct (looked_up _ _ _ _ Kp (proj2 (in_unplaced _ _) (conj I1 eq_refl))) as (u & j & a & b & k & F1 & F2 & F3 & F4). rewrite gather_unplaced in F1, F2, F3, F4. unfold owner. rewrite F1, F2, F3, F4. cbn. apply Nat.eqb_eq.
    assert (P : In (Place i) (st_log s)) by (rewrite E; apply in_elt). destruct (Sh _ _ _ P (Sub _ I1)) as (A & I).
    destruct (pt_from _ Pr _ _ I) as (c' & n' & x1 & x2 & y & J1 & J2 & L & Y). pose proof (settle_one _ U i (Of c n) (Of c' n')) as Q. rewrite gather_unplaced in Q. specialize (Q (proj2 (in_used _ _ _ _) (Sub _ I1)) (proj2 (in_used _ _ _ _) J1)). injection Q as <- <-.
    destruct u as [u1 u2]. apply look_span, in_read, Sub in F1. rewrite (t_heard _ _ _ T _ _ _ _ F1) in J2. injection J2 as <- <-. apply look_msg, in_said, Sub in F2. apply look_span, in_began, Sub in F3. apply look_span, in_sent, Sub in F4.
    destruct (t_said _ _ _ T _ _ _ _ F2) as (_ & a' & m & B1 & B2 & B3 & _ & B4). rewrite (began_same _ _ _ _ _ _ R F3 B1) in *. rewrite (B4 _ L) in Y. injection Y as <-. pose proof (right_led _ Ri _ _ I) as Hd. rewrite (slice_hd _ _ _ B2) in Hd.
    rewrite (t_up _ _ _ T _ _ _ _ a F4) in Hd by (split; [lia|exact (sent_full _ _ _ _ _ U (proj2 (in_unplaced _ _) (conj F4 eq_refl)))]). now injection Hd.
  - intros i P. unfold kept_in. destruct (by_nat i _) as [[c n|]|] eqn:E1; [|reflexivity|reflexivity]. pose proof (proj1 (in_used _ _ _ _) (look_nat _ _ _ E1)) as I1.
    destruct (looked_up _ _ _ _ U (proj2 (in_unplaced _ _) (conj I1 eq_refl))) as (u & j & a & b & k & F1 & F2 & F3 & F4). rewrite gather_unplaced in F1, F2, F3, F4. rewrite F1, F2, F3, F4.
    destruct (Main _ _ _ _ _ _ _ _ P E1 F1 F2 (proj1 (in_began _ _ _ _) (look_span _ _ _ F3)) (proj1 (in_sent _ _ _ _ _) (look_span _ _ _ F4))) as (_ & m & -> & L). now apply Nat.leb_le.
Qed.

(** ** The order in which requests are begun *)
Theorem starts_forward h s : Run h s -> forall c j j' a m a' m', nth_error (p_eps (st_pipe s c)) j = Some (a, m) -> nth_error (p_eps (st_pipe s c)) j' = Some (a', m') -> j < j' -> a + m <= a'.
Proof.
  induction 1 as [|[f o l r] x s' R T D _]; [intros c [|j]; discriminate|]. pose proof (told_run _ _ R) as Td. cbn [st_pipe st_log st_read] in T, Td.
  assert (Se : forall c p, p_eps p = p_eps (f c) -> forall k, p_eps (set f c p k) = p_eps (f k)) by (intros c p E k; unfold set; destruct (Nat.eqb_spec k c) as [->|]; auto).
  assert (Q : forall f', (forall k, p_eps (f' k) = p_eps (f k)) -> forall c j j' a m a' m', nth_error (p_eps (f' c)) j = Some (a, m) -> nth_error (p_eps (f' c)) j' = Some (a', m') -> j < j' -> a + m <= a') by (intros f' E c j j' a m a' m'; rewrite E; apply T).
  destruct x as [i c n|c n|c n|c n|c|c j0 n|c n|c n|i c k|i c k|i|i c x n|i n|]; cbn [does] in D.
  3: { destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe]. intros k j j' a m a' m'. destruct (Nat.eq_dec k c) as [->|Dk]; [|rewrite (set_other _ _ _ _ Dk); apply T]. rewrite set_same. cbn [p_eps]. intros E E' L.
    destruct (Nat.lt_ge_cases j' (len (p_eps (f c)))) as [L'|L']; [rewrite nth_error_app1 in * by lia; exact (T _ _ _ _ _ _ _ E E' L)|]. rewrite (nth_error_app2 _ _ L') in E'. destruct (j' - len (p_eps (f c))) as [|[|?]] eqn:Z; try discriminate E'. injection E' as <- <-.
    rewrite nth_error_app1 in E by lia. exact (proj2 (proj2 (t_eps _ _ _ Td _ _ _ _ E))). }
  3: { destruct (rev (p_eps (f c))) as [|[a0 m0] e0] eqn:Er; [discriminate D|]. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe]. assert (Ee : p_eps (f c) = rev e0 ++ [(a0, m0)]) by (rewrite <- (rev_involutive (p_eps (f c))), Er; reflexivity).
    intros k j j' a m a' m'. destruct (Nat.eq_dec k c) as [->|Dk]; [|rewrite (set_other _ _ _ _ Dk); apply T]. rewrite set_same. cbn [p_eps]. intros E E' L.
    assert (Lj : j' <= len (rev e0)) by (assert (X : j' < len (rev e0 ++ [(a0, m0 + n)])) by (apply nth_error_Some; now rewrite E'); rewrite length_app in X; cbn in X; lia). rewrite nth_error_app1 in E by lia.
    assert (E1 : nth_error (p_eps (f c)) j = Some (a, m)) by (rewrite Ee; now apply nth_old).
    destruct (Nat.eq_dec j' (len (rev e0))) as [->|N].
    - rewrite nth_error_app2, Nat.sub_diag in E' by lia. injection E' as <- <-. apply (T c j (len (rev e0)) a m a0 m0 E1); [rewrite Ee, nth_error_app2, Nat.sub_diag by lia; reflexivity|exact L].
    - rewrite nth_error_app1 in E' by lia. apply (T c j j' a m a' m' E1); [rewrite Ee; now apply nth_old|exact L]. }
  all: repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; first [exact T|apply Q; now apply Se].
Qed.

(** ** Stops *)
Definition halting (x : fact) : bool := match x with Halt => true | _ => false end.
Theorem halt_free p : EOK (filter (fun x => negb (halting x)) p) <-> EOK p.
Proof.
  unfold EOK. generalize no_facts as w. induction p as [|x p IH]; intros w; [reflexivity|]. cbn [filter].
  destruct x; cbn [halting negb goes]; try (destruct (allowed_ w _); [apply IH|tauto]). cbn [allowed_ fits]. replace (add w Halt) with w by now destruct w. apply IH.
Qed.

(** ** Runs *)
Definition eokb (p : list fact) : bool := is_in (goes no_facts p).
Definition judgeb (s : state) : bool := eokb (st_log s) && forallb (fun x => match x with Place i => kept_in (gather (st_log s)) (st_read s) i | _ => true end) (st_log s).
Definition rightb (s : state) : bool := forallb (fun q => match snd q with Some A => negb (len A =? 0) && forallb (Nat.eqb (fst q)) A | None => true end) (st_out s).
Definition ledb (s : state) : bool := forallb (fun q => match snd q with Some A => match hd_error A with Some k => k =? fst q | None => false end | None => true end) (st_out s).
Lemma eokb_ok p : eokb p = true <-> EOK p.
Proof. unfold eokb, EOK. destruct (goes _ p); cbn; split; congruence. Qed.
Lemma judgeb_ok s : judgeb s = true <-> Judge s.
Proof.
  unfold judgeb, Judge. rewrite andb_true_iff, eokb_ok, forallb_forall. split; intros [K H]; (split; [exact K|]); [intros i I; exact (H _ I)|intros [] I; try reflexivity; exact (H _ I)].
Qed.
Lemma rightb_ok s : rightb s = true <-> Right s.
Proof.
  unfold rightb, Right. rewrite forallb_forall. split.
  - intros H i A I. specialize (H _ I). cbn [fst snd] in H. apply andb_true_iff in H as [H1 H2]. split; [intros ->; discriminate H1|]. intros k Ik. rewrite forallb_forall in H2. specialize (H2 _ Ik). now apply Nat.eqb_eq in H2.
  - intros H [i [A|]] I; [|reflexivity]. destruct (H _ _ I) as [N E]. cbn [fst snd]. apply andb_true_iff. split; [destruct A; [now destruct N|reflexivity]|]. apply forallb_forall. intros k Ik. apply Nat.eqb_eq. symmetry. exact (E _ Ik).
Qed.
Lemma ledb_ok s : ledb s = true <-> Led s.
Proof.
  unfold ledb, Led. rewrite forallb_forall. split.
  - intros H i A I. specialize (H _ I). cbn [fst snd] in H. destruct (hd_error A); [|discriminate H]. apply Nat.eqb_eq in H. congruence.
  - intros H [i [A|]] I; [|reflexivity]. cbn [fst snd]. rewrite (H _ _ I). apply Nat.eqb_refl.
Qed.
(** [e] can be done, with a record that is true or not; what [EOK] and
    [Judge] say of it, and what is so. *)
Definition Shows (h : bool) (e : list act) (k j l r : bool) : Prop := exists s, play h start e = Some s /\ Run h s /\
  (k = true <-> EOK (st_log s)) /\ (j = true <-> Judge s) /\ (l = true <-> Led s) /\ (r = true <-> Right s).
Definition shown h e := match play h start e with Some s => Some (eokb (st_log s), judgeb s, ledb s, rightb s) | None => None end.
Lemma shows_by h e k j l r : shown h e = Some (k, j, l, r) -> Shows h e k j l r.
Proof.
  unfold shown. destruct (play h start e) as [s|] eqn:P; [|discriminate]. intros [= <- <- <- <-]. exists s. split; [exact P|]. split; [exact (play_run h e start s (R_start h) P)|]. split; [apply eokb_ok|]. split; [apply judgeb_ok|]. split; [apply ledb_ok|apply rightb_ok].
Qed.
Definition two := [Write 0 0 10; Write 1 0 10].
(** Answered early; the rest read; then the next request of the connection. *)
Definition early_then_next := two ++ [Begin 0 3; Say 0 0 5; Hear 0 5; Pick 0 0 0; Copy 0 0 0 5; More 0 7; End 0; Begin 0 10; End 0; Say 0 1 4; Hear 0 4; Pick 1 0 1; Copy 1 0 5 4].
Definition crossed := two ++ [Begin 0 10; End 0; Say 0 0 5; Hear 0 5; Pick 1 0 0; Copy 1 0 0 5].
Definition overrun := two ++ [Begin 0 15; Say 0 0 5; Hear 0 5; Pick 0 0 0; Copy 0 0 0 5].
(** The same, but the origin has said where it took the end to be. *)
Definition overrun_ended := two ++ [Begin 0 15; End 0; Say 0 0 5; Hear 0 5; Pick 0 0 0; Copy 0 0 0 5].
(** Past the end only after it has answered. *)
Definition overrun_later := two ++ [Begin 0 3; Say 0 0 5; More 0 12; Hear 0 5; Pick 0 0 0; Copy 0 0 0 5].
Definition unasked := two ++ [Blurt 0 5; Hear 0 5; Pick 0 0 0; Copy 0 0 0 5].
Definition passed_over := two ++ [Pass 0 10; Begin 0 10; Say 0 0 5; Hear 0 5; Pick 1 0 0; Copy 1 0 0 5].
Definition late_answer := two ++ [Begin 0 3; Stop; Say 0 0 5; Stop; Hear 0 5; Pick 0 0 0; Stop; Copy 0 0 0 5].
Definition false_own := two ++ [Begin 0 10; Say 0 0 5; Hear 0 5; Make 1; Copy 1 0 0 5].
Definition false_swap := two ++ [Begin 0 10; Say 0 0 5; Hear 0 5; Change 1 0 0; Copy 1 0 0 5].
Theorem ground_runs :
  Shows true early_then_next true true true true /\ Shows true crossed false false false false /\ Shows true overrun true false true false /\
  Shows true overrun_ended false false true false /\ Shows true overrun_later true true true true /\ Shows true unasked false false false false /\
  Shows true passed_over true true true true /\ Shows true late_answer true true true true.
Proof. repeat split. all: apply shows_by; vm_compute; reflexivity. Qed.
Theorem false_records : Shows false false_own true true false false /\ Shows false false_swap true true false false /\ play true start false_own = None /\ play true start false_swap = None.
Proof. split; [apply shows_by; vm_compute; reflexivity|]. split; [apply shows_by; vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
(** The conditions of [right_exactly] are met by the first of these. *)
Theorem ground_met : exists s, play true start early_then_next = Some s /\ Run true s /\ Once s /\ Shown s /\ EOK (unplaced (st_log s)) /\ Right s.
Proof.
  destruct ground_runs as ((s & P & R & _ & J & _ & Ri) & _). exists s. split; [exact P|]. split; [exact R|]. apply proj1 in J. specialize (J eq_refl).
  assert (E : Some s = play true start early_then_next) by now rewrite P. vm_compute in E. injection E as ->. split; [|split; [|split; [exact (eok_unplaced _ (proj1 J))|now apply Ri]]].
  - intros i c a b a' b' I I'. cbn in I, I'. repeat destruct I as [I|I]; try discriminate I; try contradiction; injection I as <- <- <- <-; repeat destruct I' as [I'|I']; try discriminate I'; try contradiction; injection I'; congruence.
  - intros i c n _ I. cbn in I. repeat destruct I as [I|I]; try discriminate I; try contradiction; injection I as <- <- <-; eexists; cbn; [now left|do 5 right; now left].
Qed.
(** The machine accepts requests begun in the wrong order, which no reader
    of a stream does. *)
Definition backwards := [Sent 0 0 0 10; Sent 1 0 10 20; Began 0 0 10; Consumed 0 0 20; Began 0 1 0].
Theorem backwards_only_written : EOK backwards /\ forall h s, Run h s -> st_log s <> backwards.
Proof.
  split; [apply eokb_ok; vm_compute; reflexivity|]. intros h s R E. pose proof (told_run _ _ R) as T. rewrite E in T.
  destruct (t_began _ _ _ T 0 0 10) as (m & E0); [cbn; tauto|]. destruct (t_began _ _ _ T 0 1 0) as (m' & E1); [cbn; tauto|]. pose proof (starts_forward _ _ R _ _ _ _ _ _ _ E0 E1 (Nat.lt_succ_diag_r 0)). lia.
Qed.
(** A connection's number is not to be used for another one after it. *)
Theorem number_once : ~ EOK [Sent 0 0 0 10; Halt; Sent 1 0 0 10].
Proof. intros K. apply eokb_ok in K. vm_compute in K. discriminate K. Qed.
