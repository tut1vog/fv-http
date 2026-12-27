(** The peer's unidirectional streams of one HTTP/3 connection, RFC 9114
    §6.2 and §7.2 and RFC 9204 §4.2.

    A stream is known by the type its first octets give, not by its
    number.  Its control stream is read frame by frame by HF's
    [transition].  The two QPACK streams are read as what they are here:
    this side announces no dynamic table and refers to none, so the peer
    has no encoder instruction to send, and of the decoder instructions
    only Stream Cancellation makes sense.  A stream of a type that is not
    known, the reserved ones among them, is read and discarded, and is
    never an error.

    [faulted] says for each reason to end the connection what the peer did
    to cause it. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Transport HFH3SessionPolicy.
From FvHttp Require HFInterimSeries HFQpackBridge HFQpackTable.
Import ListNotations.

(** What the peer broke, and with it the error code. *)
Inductive breach := Broke (r : failure) | EncoderBad | DecoderBad.
Definition breach_code b :=
  match b with Broke r => wire_code (control_reason r) | EncoderBad => HFQpackBridge.error_code HFQpackTable.EncoderStreamError
  | DecoderBad => HFQpackBridge.error_code HFQpackTable.DecoderStreamError end.
(** The registered values (RFC 9114 §8.1, RFC 9204 §6). *)
Example breach_codes : map breach_code [Broke StreamCreation; Broke ClosedCritical; Broke Unexpected; Broke BadFrame; Broke BadID; Broke BadSettings; Broke MissingSettings; EncoderBad; DecoderBad]
  = [259; 260; 261; 262; 264; 265; 266; 513; 514].
Proof. reflexivity. Qed.

(** ** The control stream *)
(** No extension, no push allowance, no promise, no remembered settings. *)
Definition plain who := Ctx who (fun _ => False) default_value None [] (fun _ _ => True).
Fixpoint once (l : list nat) := match l with [] => true | i :: r => negb (existsb (Nat.eqb i) r) && once r end.
Definition setting_ok i := negb (existsb (Nat.eqb i) [2;3;4;5]).
Definition view_of (pairs : settings_list) : parameters := fun i =>
  if existsb (Nat.eqb i) [1;6;7] then match values pairs i with v :: _ => Some v | [] => default_value i end else default_value i.
Definition enter who st f : outcome :=
  match st with
  | NeedSettings => match f with
      | FSettings ps => if once (map fst ps) && forallb setting_ok (map fst ps) then Live (Active (view_of ps) None None) else Fatal BadSettings
      | _ => Fatal MissingSettings end
  | Active p g m => if placement who Control f then
      match f with
      | FCancel _ => Fatal BadID       (* no push was allowed or promised *)
      | FGoaway i => goaway_update who p g m i
      | FMaxPush i => increase p g m i
      | FUnknown _ _ => Live st
      | _ => Fatal Unexpected end
    else Fatal Unexpected end.
Lemma mem_nat n l : existsb (Nat.eqb n) l = true <-> In n l.
Proof. rewrite existsb_exists. split; [intros (x & I & E); apply Nat.eqb_eq in E; now subst|intros I; exists n; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma once_right l : once l = true <-> NoDup l.
Proof.
  induction l as [|i r IH]; cbn [once]; [split; [constructor|reflexivity]|]. rewrite andb_true_iff, negb_true_iff, IH. split.
  - intros [A B]. constructor; [|exact B]. rewrite <- mem_nat. congruence.
  - intros N. inversion N as [|? ? A B]; subst. split; [|exact B]. rewrite <- mem_nat in A. now destruct (existsb _ _).
Qed.
Theorem enter_right who st f : transition (plain who) st f (enter who st f).
Proof.
  unfold transition, enter. destruct st as [|p g m].
  - destruct f; try reflexivity. destruct (once _ && _) eqn:C.
    + apply andb_true_iff in C as [_ C]. rewrite forallb_forall in C. left. exists (view_of pairs). split; [|reflexivity]. split; [|exact I].
      assert (F : forall i v, In (i,v) pairs -> ~ prohibited_setting i).
      { intros i v I0 P. specialize (C i (in_map fst _ _ I0)). unfold setting_ok in C. apply negb_true_iff in C. apply mem_nat in P. congruence. }
      apply install; [exact F|]. intros i. unfold view_of. assert (E : implemented (fun _ => False) i <-> existsb (Nat.eqb i) [1;6;7] = true).
      { rewrite mem_nat. unfold implemented, base_setting. tauto. }
      destruct (existsb _ [1;6;7]) eqn:B; (split; intros H; [|]).
      * destruct (values pairs i) as [|v vs]; [reflexivity|left; reflexivity].
      * destruct (H (proj2 E eq_refl)).
      * apply E in H. discriminate.
      * reflexivity.
    + right. split; [|reflexivity]. left. apply andb_false_iff in C as [C|C].
      * apply duplicate_parameter. rewrite <- once_right. congruence.
      * assert (X : exists i, In i (map fst pairs) /\ setting_ok i = false).
        { clear -C. induction (map fst pairs) as [|i l IH]; [discriminate|]. cbn in C. destruct (setting_ok i) eqn:S; [destruct (IH C) as (j & J & K); exists j; split; [now right|exact K]|exists i; split; [now left|exact S]]. }
        destruct X as (i & I0 & S). apply in_map_iff in I0 as ((j & v) & <- & I0). unfold setting_ok in S. apply negb_false_iff, mem_nat in S.
        eapply forbidden_parameter; eauto.
  - cbn [receiver plain]. destruct (placement who Control f) eqn:P; [|reflexivity]. destruct f; try reflexivity.
    right. split; [|reflexivity]. unfold cancel_ok, cancel_valid. cbn. intros [A B]. destruct who; [exact A|exact (B eq_refl)].
Qed.
Fixpoint drink fuel who st x : (control_state * bytes) + failure :=
  match fuel with
  | 0 => inl (st,x)
  | S n => match read_one Open x with
      | Next f y => match enter who st f with Live st' => drink n who st' y | Fatal r => inr r end
      | FrameError => inr BadFrame
      | _ => inl (st,x) end
  end.
(** [st'] is reached from [st] by the frames at the head of [x], [y] is
    what is left. *)
Inductive drunk who st x : control_state -> bytes -> Prop :=
| DR_here : drunk who st x st x
| DR_next st1 y f z st2 : drunk who st x st1 y -> read_one Open y = Next f z -> transition (plain who) st1 f (Live st2) -> drunk who st x st2 z.
Definition refused_frame who st y r :=
  (read_one Open y = FrameError /\ r = BadFrame) \/ exists f z, read_one Open y = Next f z /\ transition (plain who) st f (Fatal r).
Lemma drunk_trans who st x st1 y st2 z : drunk who st x st1 y -> drunk who st1 y st2 z -> drunk who st x st2 z.
Proof. intros H. induction 1; [exact H|]. eapply DR_next; eauto. Qed.
Lemma read_more x f z w : read_one Open x = Next f z -> read_one Open (x ++ w) = Next f (z ++ w).
Proof.
  unfold read_one. destruct (envelope x) as [[r y]|] eqn:E; [|discriminate]. rewrite (HFInterimSeries.suffix3 _ _ _ w E).
  destruct (decode r); [|discriminate]. now intros [= -> ->].
Qed.
Lemma drunk_more who st x st' y w : drunk who st x st' y -> drunk who st (x ++ w) st' (y ++ w).
Proof. induction 1 as [|st1 y f z st2 _ IH R T]; [constructor|]. eapply DR_next; [exact IH|apply read_more; exact R|exact T]. Qed.
Theorem drink_right fuel who : forall st x, match drink fuel who st x with
  | inl (st',y) => drunk who st x st' y
  | inr r => exists st1 y, drunk who st x st1 y /\ refused_frame who st1 y r end.
Proof.
  induction fuel as [|n IH]; intros st x; cbn [drink]; [constructor|]. destruct (read_one Open x) as [p| | | |f y] eqn:R; try constructor.
  - exists st,x. split; [constructor|]. left. auto.
  - pose proof (enter_right who st f) as T. destruct (enter who st f) as [st'|r].
    + specialize (IH st' y). assert (D : drunk who st x st' y) by (eapply DR_next; [constructor|exact R|exact T]).
      destruct (drink n who st' y) as [[st2 z]|r]; [exact (drunk_trans _ _ _ _ _ _ _ D IH)|]. destruct IH as (st1 & z & A & B).
      exists st1,z. split; [exact (drunk_trans _ _ _ _ _ _ _ D A)|exact B].
    + exists st,x. split; [constructor|]. right. eauto.
Qed.

(** ** The streams *)
Record door := Door { d_kinds : registry; d_part : list (nat * bytes); d_st : control_state; d_rest : bytes; d_mid : bool }.
Definition shut_door := Door [] [] NeedSettings [] false.
Definition kind_of (l : registry) id := match find (fun p => fst p =? id) l with Some p => Some (snd p) | None => None end.
Definition part_of (l : list (nat * bytes)) id := match find (fun p => fst p =? id) l with Some p => snd p | None => [] end.
Definition admits who k (seen : registry) :=
  match k with
  | Pushed => match who with AtClient => true | AtServer => false end
  | _ => negb (critical k) || negb (existsb (fun p => match k, snd p with Control,Control | Encoder,Encoder | Decoder,Decoder => true | _,_ => false end) seen) end.
Lemma admits_right who k seen : if admits who k seen then admission who k seen else ~ admission who k seen.
Proof.
  unfold admits, admission. destruct k; try (now intros X); try (destruct who; [reflexivity|discriminate]); cbn [critical negb orb];
    destruct (existsb _ seen) eqn:E; cbn [negb].
  all: try (intros H; apply existsb_exists in E as ((i & k) & I & K); destruct k; try discriminate; apply (H eq_refl); apply in_map_iff; eexists; split; [|exact I]; reflexivity).
  all: intros _ I; apply in_map_iff in I as ((i & k) & K & I); cbn in K; subst k;
    apply (proj2 (not_true_iff_false _) E); apply existsb_exists; eexists; (split; [exact I|reflexivity]).
Qed.

(** Stream Cancellation is 01 and a stream number with a six-bit prefix
    (RFC 9204 §4.4.2).  The state: inside such a number, or not. *)
Definition cancels1 (mid : bool) (b : byte) : option bool :=
  let n := bnat b in
  if mid then Some (128 <=? n) else if (64 <=? n) && (n <? 128) then Some (n =? 127) else None.
Fixpoint cancels mid (x : bytes) : option bool :=
  match x with [] => Some mid | b :: y => match cancels1 mid b with Some m => cancels m y | None => None end end.

(** [data] is the next part of a stream of kind [k]. *)
Definition kind_step who dr k (data : bytes) : door + breach :=
  match k with
  | Control => let x := d_rest dr ++ data in
      match drink (S (length x)) who (d_st dr) x with
      | inl (st,y) => inl (Door (d_kinds dr) (d_part dr) st y (d_mid dr))
      | inr r => inr (Broke r) end
  | Encoder => match data with [] => inl dr | _ => inr EncoderBad end
  | Decoder => match cancels (d_mid dr) data with Some m => inl (Door (d_kinds dr) (d_part dr) (d_st dr) (d_rest dr) m) | None => inr DecoderBad end
  | Pushed => inr (Broke BadID)        (* no push ID is allowed *)
  | _ => inl dr end.
Definition ends_kind k (r : door + breach) : door + breach :=
  match r with inl dr => if critical k then inr (Broke ClosedCritical) else r | _ => r end.
Definition uni_step who dr id (data : bytes) (fin : bool) : door + breach :=
  let last k r := if fin then ends_kind k r else r in
  match kind_of (d_kinds dr) id with
  | Some k => last k (kind_step who dr k data)
  | None =>
      let x := part_of (d_part dr) id ++ data in
      match read_type (fun _ => false) Open x with
      | Typed k rest =>
          if admits who k (d_kinds dr)
          then last k (kind_step who (Door ((id,k) :: d_kinds dr) (d_part dr) (d_st dr) (d_rest dr) (d_mid dr)) k rest)
          else inr (Broke StreamCreation)
      | _ => inl (Door (d_kinds dr) ((id,x) :: d_part dr) (d_st dr) (d_rest dr) (d_mid dr)) end
  end.
(** A reset is an end without the rest of the octets; before the type is
    known, and on a stream that is not critical, it is of no account. *)
Definition uni_reset dr id : option breach := option_map Broke (ended_stream (kind_of (d_kinds dr) id)).

Definition typed x k rest := read_type (fun _ => false) Open x = Typed k rest.
Record doored who (arr : nat -> bytes) dr : Prop := {
  dr_streams : streams who (d_kinds dr);
  dr_numbers : forall id k, In (id,k) (d_kinds dr) -> identifiers (opposite who) Uni id;
  dr_part : forall id, kind_of (d_kinds dr) id = None -> identifiers (opposite who) Uni id -> arr id = part_of (d_part dr) id /\ forall k rest, ~ typed (arr id) k rest;
  dr_typed : forall id k, In (id,k) (d_kinds dr) -> exists rest, typed (arr id) k rest /\
    match k with
    | Control => drunk who NeedSettings rest (d_st dr) (d_rest dr)
    | Encoder => rest = []
    | Decoder => cancels false rest = Some (d_mid dr)
    | Pushed => False
    | _ => True end;
  (** Until these streams are there, nothing has been read of them. *)
  dr_calm : (~ occupied Control (d_kinds dr) -> d_st dr = NeedSettings /\ d_rest dr = []) /\ (~ occupied Decoder (d_kinds dr) -> d_mid dr = false) }.

(** The reasons, on the octets [x] that have come on stream [id]. *)
Definition faulted who (seen : registry) id x (over : Prop) b : Prop :=
  match b with
  | Broke ClosedCritical => over /\ exists k, critical k = true /\ (In (id,k) seen \/ exists rest, typed x k rest)
  | Broke StreamCreation => exists k rest, typed x k rest /\ ~ In id (map fst seen) /\ register who seen id k (Refused StreamCreation)
  | Broke BadID => (exists rest, typed x Pushed rest) \/ exists rest st y, typed x Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y BadID
  | Broke r => exists rest st y, typed x Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y r
  | EncoderBad => exists o rest, typed x Encoder (o :: rest)
  | DecoderBad => exists rest, typed x Decoder rest /\ cancels false rest = None end.

Lemma typed_more x k r w : typed x k r -> typed (x ++ w) k (r ++ w).
Proof.
  unfold typed, read_type. destruct (take_integer x) as [[n y]|] eqn:E; [|discriminate]. rewrite (HFInterimSeries.integer_suffix _ _ _ w E). now intros [= -> ->].
Qed.
Lemma cancels_app x y : forall m, cancels m (x ++ y) = match cancels m x with Some n => cancels n y | None => None end.
Proof. induction x as [|b x IH]; intros m; [reflexivity|]. cbn [app cancels]. destruct (cancels1 m b); [apply IH|reflexivity]. Qed.
Lemma kind_in l id k : kind_of l id = Some k -> In (id,k) l.
Proof. unfold kind_of. destruct (find _ l) as [[i j]|] eqn:E; [|discriminate]. apply find_some in E as [I E]. apply Nat.eqb_eq in E. cbn in E. subst i. now intros [= <-]. Qed.
Lemma kind_none l id : kind_of l id = None -> ~ In id (map fst l).
Proof.
  unfold kind_of. destruct (find _ l) eqn:E; [discriminate|]. intros _ I. apply in_map_iff in I as ((i & k) & F & I). cbn in F. subst i.
  pose proof (find_none _ _ E _ I) as F. cbn in F. now rewrite Nat.eqb_refl in F.
Qed.
Lemma kind_unique who l id k k' : streams who l -> In (id,k) l -> In (id,k') l -> k = k'.
Proof.
  intros S. induction S as [|l i q S IH N _]; [intros []|]. intros [A|A] [B|B]; auto; try congruence.
  - injection A as -> ->. destruct N. exact (in_map fst _ _ B).
  - injection B as -> ->. destruct N. exact (in_map fst _ _ A).
Qed.
Lemma typed_same x k r k' r' : typed x k r -> typed x k' r' -> k = k' /\ r = r'.
Proof. unfold typed. intros -> [= -> ->]. auto. Qed.

(** What one part of a stream does to the reading of its kind. *)
Lemma kind_right who arr dr id k rest data dr' : doored who arr dr -> In (id,k) (d_kinds dr) -> typed (arr id) k rest ->
  kind_step who dr k data = inl dr' ->
  doored who (fun j => arr j ++ (if id =? j then data else [])) dr'.
Proof.
  intros [S N P T C] I Ty E.
  assert (Pt : forall j, kind_of (d_kinds dr) j = None -> (if id =? j then data else []) = []).
  { intros j K. destruct (Nat.eqb_spec id j) as [<-|]; [|reflexivity]. destruct (kind_none _ _ K). exact (in_map fst _ _ I). }
  assert (K0 : d_kinds dr' = d_kinds dr /\ d_part dr' = d_part dr).
  { destruct k; cbn [kind_step] in E; try (injection E as <-; auto; fail); try discriminate.
    - cbv zeta in E. destruct (drink _ _ _ _) as [[st y]|]; [|discriminate]. now injection E as <-.
    - destruct data; [|discriminate]. now injection E as <-.
    - destruct (cancels _ _); [|discriminate]. now injection E as <-. }
  destruct K0 as [K1 K2].
  assert (T' : forall j q, In (j,q) (d_kinds dr) -> exists r, typed (arr j ++ (if id =? j then data else [])) q r /\
    match q with Control => drunk who NeedSettings r (d_st dr') (d_rest dr') | Encoder => r = [] | Decoder => cancels false r = Some (d_mid dr') | Pushed => False | _ => True end).
  { intros j q J. destruct (T _ _ J) as (r & Tr & X). destruct (Nat.eqb_spec id j) as [<-|D].
    - assert (q = k) as -> by exact (kind_unique _ _ _ _ _ S J I). destruct (typed_same _ _ _ _ _ Tr Ty) as [_ ->].
      exists (rest ++ data). split; [now apply typed_more|]. destruct k; cbn [kind_step] in E; try contradiction; try exact Logic.I.
      + cbv zeta in E. pose proof (drink_right (Datatypes.S (length (d_rest dr ++ data))) who (d_st dr) (d_rest dr ++ data)) as R.
        destruct (drink _ _ _ _) as [[st y]|]; [|discriminate]. injection E as <-. cbn [d_st d_rest].
        exact (drunk_trans _ _ _ _ _ _ _ (drunk_more _ _ _ _ _ data X) R).
      + destruct data; [|discriminate]. now rewrite X.
      + rewrite cancels_app, X. destruct (cancels _ _); [|discriminate]. now injection E as <-.
    - exists r. rewrite app_nil_r. split; [exact Tr|].
      assert (Nk : critical q = true -> q <> k).
      { intros Q ->. apply D. exact (unique_critical _ _ _ _ _ S Q I J). }
      destruct k; cbn [kind_step] in E; try discriminate; try (injection E as <-; exact X).
      + cbv zeta in E. destruct (drink _ _ _ _) as [[st y]|]; [|discriminate]. injection E as <-. destruct q; try exact X. now destruct (Nk eq_refl).
      + destruct data; [|discriminate]. now injection E as <-.
      + destruct (cancels _ _); [|discriminate]. injection E as <-. destruct q; try exact X. now destruct (Nk eq_refl). }
  constructor; rewrite ?K1, ?K2; auto.
  - intros j K J. pose proof (Pt _ K) as Z0. destruct (id =? j); rewrite ?Z0, app_nil_r; exact (P _ K J).
  - destruct C as [C1 C2]. assert (O : occupied k (d_kinds dr)) by exact (in_map snd _ _ I).
    destruct k; cbn [kind_step] in E; try discriminate; try (injection E as <-; split; assumption).
    + cbv zeta in E. destruct (drink _ _ _ _) as [[st y]|]; [|discriminate]. injection E as <-. split; [contradiction|exact C2].
    + destruct data; [|discriminate]. injection E as <-. split; assumption.
    + destruct (cancels _ _); [|discriminate]. injection E as <-. split; [exact C1|contradiction].
Qed.
Lemma kind_wrong who arr dr id k rest data b seen over : doored who arr dr -> In (id,k) (d_kinds dr) -> typed (arr id) k rest ->
  kind_step who dr k data = inr b -> faulted who seen id (arr id ++ data) over b.
Proof.
  intros [S N P T C] I Ty E. destruct (T _ _ I) as (r & Tr & X). destruct (typed_same _ _ _ _ _ Tr Ty) as [_ ->].
  pose proof (typed_more _ _ _ data Ty) as Ty'.
  destruct k; cbn [kind_step] in E; try discriminate; try contradiction.
  - cbv zeta in E. pose proof (drink_right (Datatypes.S (length (d_rest dr ++ data))) who (d_st dr) (d_rest dr ++ data)) as R.
    destruct (drink _ _ _ _) as [[? ?]|r]; [discriminate|]. injection E as <-. destruct R as (st & y & A & B).
    pose proof (drunk_trans _ _ _ _ _ _ _ (drunk_more _ _ _ _ _ data X) A) as D.
    assert (G : exists rest0 st0 y0, typed (arr id ++ data) Control rest0 /\ drunk who NeedSettings rest0 st0 y0 /\ refused_frame who st0 y0 r) by eauto 8.
    destruct r; try exact G; [| |right; exact G]; exfalso; clear -B; destruct B as [[_ B]|(f & z & _ & B)]; try discriminate;
      unfold transition in B; destruct st; [destruct f; try discriminate; destruct B as [(p & _ & B)|[_ B]]; discriminate| |destruct f; try discriminate; destruct B as [(p & _ & B)|[_ B]]; discriminate|];
      destruct (placement _ _ _); try discriminate; destruct f; try discriminate; try (destruct B as [[_ B]|[_ B]]; discriminate);
      try (unfold goaway_update in B; destruct (HFGoaway.receive _ _ _ _); discriminate); unfold increase in B; destruct (max_update _ _); discriminate.
  - subst rest. destruct data as [|o data]; [discriminate|]. injection E as <-. exists o, data. exact Ty'.
  - destruct (cancels _ data) eqn:Q; [discriminate|]. injection E as <-. exists (rest ++ data). split; [exact Ty'|]. now rewrite cancels_app, X, Q.
Qed.

Lemma integer_head x n y : take_integer x = Some (n,y) -> exists h, x = h ++ y /\ take_integer h = Some (n,[]).
Proof.
  destruct x as [|b x]; [discriminate|]. intros E. exists (b :: firstn (width b - 1) x). revert E. unfold take_integer.
  generalize (width b - 1) (bnat b mod 64). intros w m. destruct (w <=? length x) eqn:L; [|discriminate]. apply Nat.leb_le in L. intros [= <- <-].
  split; [cbn [app]; now rewrite firstn_skipn|]. rewrite length_firstn, (Nat.min_l _ _ L), Nat.leb_refl.
  rewrite firstn_firstn, Nat.min_id, skipn_all2; [reflexivity|]. rewrite length_firstn. lia.
Qed.

Theorem uni_right who arr dr id data fin : doored who arr dr -> identifiers (opposite who) Uni id ->
  match uni_step who dr id data fin with
  | inl dr' => doored who (fun j => arr j ++ (if id =? j then data else [])) dr' /\ exists more, d_kinds dr' = more ++ d_kinds dr
  | inr b => faulted who (d_kinds dr) id (arr id ++ data) (fin = true) b end.
Proof.
  intros G Nu. pose proof G as [S N P T C]. unfold uni_step.
  assert (Kk : forall dr0 k d dr', kind_step who dr0 k d = inl dr' -> d_kinds dr' = d_kinds dr0).
  { intros dr0 k d dr' E. destruct k; cbn [kind_step] in E; try discriminate; try (now injection E as <-).
    - cbv zeta in E. destruct (drink _ _ _ _) as [[st y]|]; [|discriminate]. now injection E as <-.
    - destruct d; [|discriminate]. now injection E as <-.
    - destruct (cancels _ _); [|discriminate]. now injection E as <-. }
  destruct (kind_of _ id) as [k|] eqn:K.
  - apply kind_in in K. destruct (T _ _ K) as (rest & Ty & _).
    destruct (kind_step who dr k data) as [dr'|b] eqn:E.
    + destruct (fin && critical k) eqn:F.
      * apply andb_true_iff in F as [-> F]. cbn [ends_kind]. rewrite F. split; [reflexivity|]. exists k. auto.
      * assert (X : (if fin then ends_kind k (inl dr') else inl dr') = inl dr') by (destruct fin; [cbn in *; now rewrite F|reflexivity]). rewrite X.
        split; [eapply kind_right; eauto|]. exists []. exact (Kk _ _ _ _ E).
    + assert (X : (if fin then ends_kind k (inr b) else inr b) = inr b) by now destruct fin. rewrite X. eapply kind_wrong; eauto.
  - destruct (P _ K Nu) as [A Un]. cbv zeta. destruct (read_type _ Open _) as [p| |k rest] eqn:R.
    + split; [|exists []; reflexivity]. constructor; cbn [d_kinds d_part d_st d_rest d_mid]; auto.
      * intros j Kj J. destruct (Nat.eqb_spec id j) as [<-|D].
        -- unfold part_of. cbn [find fst]. rewrite Nat.eqb_refl. cbn [snd]. rewrite A. split; [reflexivity|].
           intros k r Q. unfold typed in Q. congruence.
        -- unfold part_of. cbn [find fst]. rewrite (proj2 (Nat.eqb_neq _ _) D), app_nil_r. exact (P _ Kj J).
      * intros j k J. destruct (T _ _ J) as (r & Tr & X). exists r. destruct (Nat.eqb_spec id j) as [<-|D]; [destruct (kind_none _ _ K); exact (in_map fst _ _ J)|].
        rewrite app_nil_r. auto.
    + unfold read_type in R. destruct (take_integer _) as [[? ?]|]; discriminate.
    + rewrite <- A in R. pose proof (admits_right who k (d_kinds dr)) as Ad. destruct (admits who k _).
      2: { exists k, rest. split; [exact R|]. split; [now apply kind_none|now constructor]. }
      set (d0 := Door ((id,k) :: d_kinds dr) (d_part dr) (d_st dr) (d_rest dr) (d_mid dr)).
      assert (F0 : ~ In id (map fst (d_kinds dr))) by now apply kind_none.
      assert (Hd : exists hd, arr id ++ data = hd ++ rest /\ typed hd k []).
      { unfold read_type in R. destruct (take_integer _) as [[n y]|] eqn:Q; [|discriminate]. injection R as Rk ->.
        destruct (integer_head _ _ _ Q) as (h & E1 & E2). exists h. split; [exact E1|]. unfold typed, read_type. now rewrite E2, Rk. }
      destruct Hd as (hd & H1 & H2).
      assert (G0 : k <> Pushed -> doored who (fun j => if id =? j then hd else arr j) d0).
      { intros Np. constructor; cbn [d0 d_kinds d_part d_st d_rest d_mid].
        - constructor; [exact S|exact F0|now constructor].
        - intros j q [J|J]; [injection J as <- <-; exact Nu|eauto].
        - intros j Kj J. unfold kind_of in Kj. cbn [find fst] in Kj. destruct (id =? j); [discriminate|]. exact (P _ Kj J).
        - intros j q [J|J].
          + injection J as <- <-. rewrite Nat.eqb_refl. exists []. split; [exact H2|]. destruct C as [C1 C2]. destruct k; auto.
            * destruct C1 as [-> ->]; [exact (Ad eq_refl)|constructor].
            * now rewrite C2 by exact (Ad eq_refl).
          + destruct (Nat.eqb_spec id j) as [<-|D]; [destruct F0; exact (in_map fst _ _ J)|exact (T _ _ J)].
        - destruct C as [C1 C2]. unfold occupied in *. cbn [map snd In]. split; intros Q; [apply C1|apply C2]; tauto. }
      assert (Bd : forall b, kind_step who d0 k rest = inr b -> faulted who (d_kinds dr) id (arr id ++ data) (fin = true) b).
      { intros b E. destruct k; try (cbn [kind_step] in E; injection E as <-; left; exists rest; exact R); 
          pose proof (kind_wrong _ _ _ id _ [] rest b (d_kinds dr) (fin = true) (G0 ltac:(discriminate)) (or_introl eq_refl)) as X;
          cbn beta in X; rewrite Nat.eqb_refl, <- H1 in X; exact (X H2 E). }
      destruct (kind_step who d0 k rest) as [dr'|b] eqn:E.
      * destruct (fin && critical k) eqn:F.
        -- apply andb_true_iff in F as [-> F]. cbn [ends_kind]. rewrite F. split; [reflexivity|]. exists k. split; [exact F|]. right. exists rest. exact R.
        -- assert (X : (if fin then ends_kind k (inl dr') else inl dr') = inl dr') by (destruct fin; [cbn in *; now rewrite F|reflexivity]). rewrite X.
           split; [|exists [(id,k)]; exact (Kk _ _ _ _ E)]. assert (Np : k <> Pushed) by (intros ->; discriminate).
           pose proof (kind_right _ _ _ id k [] rest dr' (G0 Np) (or_introl eq_refl)) as Y. cbn beta in Y. rewrite Nat.eqb_refl in Y. specialize (Y H2 E).
           destruct Y as [Y1 Y2 Y3 Y4 Y5]. 
           assert (Eq : forall j, (if id =? j then hd else arr j) ++ (if id =? j then rest else []) = arr j ++ (if id =? j then data else [])).
           { intros j. destruct (Nat.eqb_spec id j) as [<-|]; [now rewrite <- H1|reflexivity]. }
           constructor; auto; intros j q J; cbn beta; rewrite <- Eq; eauto.
      * assert (X : (if fin then ends_kind k (inr b) else inr b) = inr b) by now destruct fin. rewrite X. auto.
Qed.
Lemma incoming_dec (a b : incoming) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.
(** The peer's settings are in once its control stream has begun with a
    SETTINGS frame that HF accepts. *)
Theorem settled who arr dr p g m : doored who arr dr -> d_st dr = Active p g m ->
  exists id rest, In (id,Control) (d_kinds dr) /\ typed (arr id) Control rest /\ drunk who NeedSettings rest (Active p g m) (d_rest dr).
Proof.
  intros [_ _ _ T [C _]] E. destruct (in_dec incoming_dec Control (map snd (d_kinds dr))) as [I|I].
  - apply in_map_iff in I as ((id & k) & K & I). cbn in K. subst k. destruct (T _ _ I) as (rest & A & B). exists id, rest. rewrite <- E. auto.
  - destruct (C I) as [X _]. congruence.
Qed.
(** Unknown types are never an error. *)
Theorem unknown_tolerated who arr dr id data fin ty rest : doored who arr dr -> identifiers (opposite who) Uni id ->
  take_integer (arr id ++ data) = Some (ty,rest) -> 3 < ty -> exists dr', uni_step who dr id data fin = inl dr' /\ d_st dr' = d_st dr.
Proof.
  intros G Nu E L. assert (K : forall x r, take_integer x = Some (ty,r) -> typed x (IgnoreStream ty) r).
  { intros x r H. unfold typed, read_type. rewrite H. destruct ty as [|[|[|[|ty]]]]; try lia. reflexivity. }
  unfold uni_step. destruct (kind_of _ id) as [k|] eqn:Q.
  - apply kind_in in Q. destruct (dr_typed _ _ _ G _ _ Q) as (r & Ty & _). destruct (typed_same _ _ _ _ _ (typed_more _ _ _ data Ty) (K _ _ E)) as [-> _].
    exists dr. destruct fin; split; reflexivity.
  - destruct (dr_part _ _ _ G _ Q Nu) as [A _]. cbv zeta. rewrite <- A, (K _ _ E). cbn [admits critical negb orb]. eexists. destruct fin; split; reflexivity.
Qed.
