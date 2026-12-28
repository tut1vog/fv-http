(** * HF-X-VI, HFX54 to HFX56 (file HFXH3Plays): each end with its own
      QPACK state, and what a decoded field section means
    An end plays two parts, each by HF's rules and each with limits and
    sizes of its own, and is never told what the other end meant:
    - [Out]: what it writes.  Its units are units of their lanes; its
      encoder instructions go through HF's encoder ([HFQpackState.update]);
      a HEADERS frame it writes is a block that its own table reads as a
      section ([HFQpackWire.parse_section]) that HF's encoder may emit for
      the fields it holds the frame to carry ([HFQpackState.emit]); what it
      reads on the other's decoder stream goes to its encoder
      ([HFQpackState.respond]);
    - [In]: what it reads.  Its units are units of their lanes; encoder
      instructions and field blocks go through HF's decoder
      ([HFQpackDecode.decoder_step]), a block parsed when its frame is read,
      with the table of that moment; a section is given its fields later,
      when HF's decoder delivers it; what the decoder owes the other end it
      writes on its own decoder stream, in order.
    Both are functions of the events of the one end and of what it reads,
    never of the other's state.
    - [SenderConforms], [ReceiverConforms]: there are limits and sizes with
      which the end plays the part;
    - [units_agree]: if the one that writes and the one that reads each
      play their part, the units read on every lane are the first units
      written there;
    - [fields_agree]: and a section that the reader decodes is decoded to
      the fields that the writer holds the frame it came from to carry,
      provided the two use the same largest table capacity, and the
      reader's count of insertions is in the window of the count the frame
      was written with ([CountWindow]; [HFXH3Table.Window]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Kinds and lanes *)
Definition set_kind (f : nat -> lk) sid u : nat -> lk := fun i => if i =? sid then next_kind (f sid) u else f i.
Definition is_frame_kind (k : lk) : bool := match k with Typed Control | Typed Requested => true | _ => false end.
Definition is_enc (ty : nat) : bool := match classify (fun _ => false) ty with HFH3Control.Encoder => true | _ => false end.
Definition is_dec (ty : nat) : bool := match classify (fun _ => false) ty with HFH3Control.Decoder => true | _ => false end.
Definition no_type (u : unit3) : bool := match u with UType _ => false | _ => true end.
Definition no_feed (u : unit3) : bool := match u with UFeed _ => false | _ => true end.
Definition not_headers (f : frame) : bool := match f with FHeaders _ => false | _ => true end.
(** Events that neither writes nor reads a unit of this end. *)
Definition quiet (w : side) (e : xev) : bool :=
  match e with XSay v _ _ _ _ | XRead v _ _ _ | XDec v _ _ => negb (same_side v w) | _ => true end.

(** ** What an end writes *)
Record outst := Outst { o_enc : encoder; o_own : nat -> lk; o_elane : option nat; o_peer : nat -> lk; o_dlane : option nat }.
Definition out0 m b := Outst (fresh m b) kind0 None kind0 None.

Section Parts.
Variables (p q : limits) (m b : nat) (w : side).

Inductive Out : list xev -> outst -> Prop :=
| Ou_here : Out [] (out0 m b)
| Ou_type t o sid txt ty : Out t o -> read_unit p (o_own o sid) txt = Some (UType ty, []) -> (is_enc ty = true -> o_elane o = None) ->
    Out (t ++ [XSay w sid txt (UType ty) None])
      (Outst (o_enc o) (set_kind (o_own o) sid (UType ty)) (if is_enc ty then Some sid else o_elane o) (o_peer o) (o_dlane o))
| Ou_ins t o sid txt c e' : Out t o -> o_elane o = Some sid -> read_unit p (o_own o sid) txt = Some (UIns c, []) -> update (o_enc o) c e' ->
    Out (t ++ [XSay w sid txt (UIns c) None]) (Outst e' (o_own o) (o_elane o) (o_peer o) (o_dlane o))
| Ou_head t o sid txt blk s fs e' : Out t o -> o_own o sid = Typed Requested -> read_unit p (o_own o sid) txt = Some (UFrame (FHeaders blk), []) ->
    parse_section p (dynamic (o_enc o)) sid blk = Some s -> emit (o_enc o) s fs e' ->
    Out (t ++ [XSay w sid txt (UFrame (FHeaders blk)) (Some fs)]) (Outst e' (o_own o) (o_elane o) (o_peer o) (o_dlane o))
| Ou_frame t o sid txt f : Out t o -> not_headers f = true -> read_unit p (o_own o sid) txt = Some (UFrame f, []) ->
    Out (t ++ [XSay w sid txt (UFrame f) None]) o
| Ou_feed t o sid txt f : Out t o -> read_unit p (o_own o sid) txt = Some (UFeed f, []) -> Out (t ++ [XSay w sid txt (UFeed f) None]) o
| Ou_rtype t o sid txt ty : Out t o -> read_unit q (o_peer o sid) txt = Some (UType ty, []) -> (is_dec ty = true -> o_dlane o = None) ->
    Out (t ++ [XRead w sid txt (UType ty)]) (Outst (o_enc o) (o_own o) (o_elane o) (set_kind (o_peer o) sid (UType ty)) (if is_dec ty then Some sid else o_dlane o))
| Ou_rfeed t o sid txt f e' : Out t o -> o_dlane o = Some sid -> read_unit q (o_peer o sid) txt = Some (UFeed f, []) -> respond (o_enc o) f = Some e' ->
    Out (t ++ [XRead w sid txt (UFeed f)]) (Outst e' (o_own o) (o_elane o) (o_peer o) (o_dlane o))
| Ou_rother t o sid txt u : Out t o -> no_type u = true -> no_feed u = true -> Out (t ++ [XRead w sid txt u]) o
| Ou_dec t o op j : Out t o -> Out (t ++ [XDec w op j]) o
| Ou_else t o e : Out t o -> quiet w e = true -> Out (t ++ [e]) o.

(** ** What an end reads *)
Record inst := Inst { i_dec : decoder; i_peer : nat -> lk; i_elane : option nat; i_own : nat -> lk; i_dlane : option nat;
  i_owe : list feedback; i_src : list (section * nat) }.
Definition in0 := Inst (init_decoder m b) kind0 None kind0 None [] [].

Fixpoint take_src (id : nat) (l : list (section * nat)) : option ((section * nat) * list (section * nat)) :=
  match l with
  | [] => None
  | x :: rest => if stream (fst x) =? id then Some (x, rest) else option_map (fun z => (fst z, x :: snd z)) (take_src id rest)
  end.
Definition owed (f : option feedback) : list feedback := match f with Some g => [g] | None => [] end.

Inductive In_ : list xev -> inst -> Prop :=
| In_here : In_ [] in0
| In_rtype t i sid txt ty : In_ t i -> read_unit p (i_peer i sid) txt = Some (UType ty, []) -> (is_enc ty = true -> i_elane i = None) ->
    In_ (t ++ [XRead w sid txt (UType ty)])
      (Inst (i_dec i) (set_kind (i_peer i) sid (UType ty)) (if is_enc ty then Some sid else i_elane i) (i_own i) (i_dlane i) (i_owe i) (i_src i))
| In_rins t i sid txt c d' : In_ t i -> i_elane i = Some sid -> read_unit p (i_peer i sid) txt = Some (UIns c, []) -> decoder_step (i_dec i) (Instruction c) d' ->
    In_ (t ++ [XRead w sid txt (UIns c)]) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i) (i_src i))
| In_rhead t i sid txt blk s d' : In_ t i -> i_peer i sid = Typed Requested -> read_unit p (i_peer i sid) txt = Some (UFrame (FHeaders blk), []) ->
    parse_section p (resident_table (i_dec i)) sid blk = Some s -> decoder_step (i_dec i) (Begin s) d' ->
    In_ (t ++ [XRead w sid txt (UFrame (FHeaders blk))]) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i) (i_src i ++ [(s, length (heard w sid t))]))
| In_rframe t i sid txt f : In_ t i -> not_headers f = true -> read_unit p (i_peer i sid) txt = Some (UFrame f, []) ->
    In_ (t ++ [XRead w sid txt (UFrame f)]) i
| In_rfeed t i sid txt f : In_ t i -> read_unit p (i_peer i sid) txt = Some (UFeed f, []) -> In_ (t ++ [XRead w sid txt (UFeed f)]) i
| In_deliver t i s fs f j rest d' : In_ t i -> take_src (stream s) (i_src i) = Some ((s, j), rest) -> decoder_step (i_dec i) (Deliver s fs f) d' ->
    In_ (t ++ [XDec w (Deliver s fs f) j]) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i ++ owed f) rest)
| In_abandon t i id f j d' : In_ t i -> decoder_step (i_dec i) (Abandon id f) d' ->
    In_ (t ++ [XDec w (Abandon id f) j]) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i ++ owed f) (filter (fun x => negb (stream (fst x) =? id)) (i_src i)))
| In_notify t i n j d' : In_ t i -> decoder_step (i_dec i) (Notify n) d' ->
    In_ (t ++ [XDec w (Notify n) j]) (Inst d' (i_peer i) (i_elane i) (i_own i) (i_dlane i) (i_owe i ++ [Increment n]) (i_src i))
| In_stype t i sid txt ty : In_ t i -> read_unit q (i_own i sid) txt = Some (UType ty, []) -> (is_dec ty = true -> i_dlane i = None) ->
    In_ (t ++ [XSay w sid txt (UType ty) None])
      (Inst (i_dec i) (i_peer i) (i_elane i) (set_kind (i_own i) sid (UType ty)) (if is_dec ty then Some sid else i_dlane i) (i_owe i) (i_src i))
| In_sfeed t i sid txt f owe : In_ t i -> i_dlane i = Some sid -> read_unit q (i_own i sid) txt = Some (UFeed f, []) -> i_owe i = f :: owe ->
    In_ (t ++ [XSay w sid txt (UFeed f) None]) (Inst (i_dec i) (i_peer i) (i_elane i) (i_own i) (i_dlane i) owe (i_src i))
| In_sother t i sid txt u fs : In_ t i -> no_type u = true -> no_feed u = true -> In_ (t ++ [XSay w sid txt u fs]) i
| In_else t i e : In_ t i -> quiet w e = true -> In_ (t ++ [e]) i.

End Parts.

(** One end plays a part if it has limits and sizes with which it does. *)
Definition SenderConforms (w : side) (t : list xev) : Prop := exists p q m b o, Out p q m b w t o.
Definition ReceiverConforms (w : side) (t : list xev) : Prop := exists p q m b i, In_ p q m b w t i.

(** ** Runs of a part *)
Lemma out_last p q m b w t e o' : Out p q m b w (t ++ [e]) o' -> exists o, Out p q m b w t o.
Proof. intros H. inversion H; try (destruct t; discriminate); match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [<- _] end; eauto. Qed.
Lemma in_last p q m b w t e i' : In_ p q m b w (t ++ [e]) i' -> exists i, In_ p q m b w t i.
Proof. intros H. inversion H; try (destruct t; discriminate); match goal with E : _ ++ [_] = _ ++ [_] |- _ => apply app_inj_tail in E as [<- _] end; eauto. Qed.
Lemma out_prefix p q m b w t t' o' : Out p q m b w (t ++ t') o' -> exists o, Out p q m b w t o.
Proof.
  revert o'. induction t' as [|e t' IH] using rev_ind; intros o' H.
  - rewrite app_nil_r in H. eauto.
  - rewrite app_assoc in H. destruct (out_last _ _ _ _ _ _ _ _ H) as [o Ho]. exact (IH _ Ho).
Qed.
Lemma in_prefix p q m b w t t' i' : In_ p q m b w (t ++ t') i' -> exists i, In_ p q m b w t i.
Proof.
  revert i'. induction t' as [|e t' IH] using rev_ind; intros i' H.
  - rewrite app_nil_r in H. eauto.
  - rewrite app_assoc in H. destruct (in_last _ _ _ _ _ _ _ _ H) as [i Hi]. exact (IH _ Hi).
Qed.

(** ** Units of the lanes *)
Definition kind_after (k : lk) (l : list (bytes * unit3)) : lk := fold_left (fun k x => next_kind k (snd x)) l k.

Lemma units_snoc p k l txt u : Units p k l -> read_unit p (kind_after k l) txt = Some (u, []) -> Units p k (l ++ [(txt, u)]).
Proof.
  revert k. induction l as [|[x v] l IH]; intros k U R; cbn in *.
  - constructor; [exact R|constructor].
  - inversion U; subst. constructor; [assumption|]. apply IH; assumption.
Qed.
Lemma kind_after_snoc k l x : kind_after k (l ++ [x]) = next_kind (kind_after k l) (snd x).
Proof. unfold kind_after. rewrite fold_left_app. reflexivity. Qed.

Lemma set_kind_here f sid u : set_kind f sid u sid = next_kind (f sid) u.
Proof. unfold set_kind. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma set_kind_there f sid u i : i <> sid -> set_kind f sid u i = f i.
Proof. intros N. unfold set_kind. replace (i =? sid) with false by (symmetry; apply Nat.eqb_neq; exact N). reflexivity. Qed.
Lemma next_other k u : no_type u = true -> next_kind k u = k.
Proof. destruct k, u; try discriminate; reflexivity. Qed.

Lemma said_one w sid w' sid' txt u fs : said w sid [XSay w' sid' txt u fs] = if same_side w' w && (sid' =? sid) then [(txt, u)] else [].
Proof. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma heard_one w sid w' sid' txt u : heard w sid [XRead w' sid' txt u] = if same_side w' w && (sid' =? sid) then [(txt, u)] else [].
Proof. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma said_other w sid e : (forall w' sid' txt u fs, e <> XSay w' sid' txt u fs) -> said w sid [e] = [].
Proof. intros N. destruct e; try reflexivity. exfalso. eapply N. reflexivity. Qed.
Lemma heard_other w sid e : (forall w' sid' txt u, e <> XRead w' sid' txt u) -> heard w sid [e] = [].
Proof. intros N. destruct e; try reflexivity. exfalso. eapply N. reflexivity. Qed.
Lemma said_quiet w sid e : quiet w e = true -> said w sid [e] = [].
Proof. destruct e; cbn; try reflexivity. intros Q. destruct (same_side who w) eqn:S; [discriminate|]. reflexivity. Qed.
Lemma heard_quiet w sid e : quiet w e = true -> heard w sid [e] = [].
Proof. destruct e; cbn; try reflexivity. intros Q. destruct (same_side who w) eqn:S; [discriminate|]. reflexivity. Qed.
Lemma same_side_refl w : same_side w w = true.
Proof. destruct w; reflexivity. Qed.

Ltac lane_split sid sid0 :=
  destruct (Nat.eq_dec sid sid0) as [->|Nq];
  [rewrite ?Nat.eqb_refl, ?same_side_refl, ?set_kind_here; cbn [andb]
  |replace (sid0 =? sid) with false by (symmetry; apply Nat.eqb_neq; auto); rewrite ?set_kind_there by auto; rewrite ?andb_false_r].

(** What an end writes is units of their lanes, of the kinds it keeps. *)
Theorem out_units p q m b w t o : Out p q m b w t o -> forall sid, Units p (kind0 sid) (said w sid t) /\ o_own o sid = kind_after (kind0 sid) (said w sid t).
Proof.
  induction 1 as [|t o sid0 txt ty H IH R E|t o sid0 txt c e' H IH L R U|t o sid0 txt blk s fs e' H IH K R P Em|t o sid0 txt f H IH N R|t o sid0 txt f H IH R
    |t o sid0 txt ty H IH R E|t o sid0 txt f e' H IH L R Rs|t o sid0 txt u H IH N1 N2|t o op j H IH|t o e H IH Q]; intros sid;
    try (rewrite said_app; first [rewrite heard_one | rewrite said_quiet by exact Q | rewrite (said_other w sid (XDec w op j)) by discriminate | idtac]).
  - split; [constructor|reflexivity].
  - rewrite said_one. destruct (IH sid) as [Us Ks]. cbn [o_own]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc. cbn [snd]. rewrite Ks. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite said_one. destruct (IH sid) as [Us Ks]. cbn [o_own]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite said_one. destruct (IH sid) as [Us Ks]. cbn [o_own]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite said_one. destruct (IH sid) as [Us Ks]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite said_one. destruct (IH sid) as [Us Ks]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite (said_other w sid (XRead w sid0 txt (UType ty))), app_nil_r by discriminate. exact (IH sid).
  - rewrite (said_other w sid (XRead w sid0 txt (UFeed f))), app_nil_r by discriminate. exact (IH sid).
  - rewrite (said_other w sid (XRead w sid0 txt u)), app_nil_r by discriminate. exact (IH sid).
  - rewrite app_nil_r. exact (IH sid).
  - rewrite app_nil_r. exact (IH sid).
Qed.

(** What an end reads is units of their lanes, of the kinds it keeps. *)
Theorem in_units p q m b w t i : In_ p q m b w t i -> forall sid, Units p (kind0 sid) (heard w sid t) /\ i_peer i sid = kind_after (kind0 sid) (heard w sid t).
Proof.
  induction 1 as [|t i sid0 txt ty H IH R E|t i sid0 txt c d' H IH L R D|t i sid0 txt blk s d' H IH K R P D|t i sid0 txt f H IH N R|t i sid0 txt f H IH R
    |t i s fs f j rest d' H IH T D|t i id f j d' H IH D|t i n j d' H IH D|t i sid0 txt ty H IH R E|t i sid0 txt f owe H IH L R O|t i sid0 txt u fs H IH N1 N2|t i e H IH Q]; intros sid;
    rewrite ?heard_app.
  - split; [constructor|reflexivity].
  - rewrite heard_one. destruct (IH sid) as [Us Ks]. cbn [i_peer]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc. cbn [snd]. rewrite Ks. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite heard_one. destruct (IH sid) as [Us Ks]. cbn [i_peer]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite heard_one. destruct (IH sid) as [Us Ks]. cbn [i_peer]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite heard_one. destruct (IH sid) as [Us Ks]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite heard_one. destruct (IH sid) as [Us Ks]. lane_split sid sid0.
    + split; [apply units_snoc; [exact Us|rewrite <- Ks; exact R]|]. rewrite kind_after_snoc, <- Ks. cbn [snd]. symmetry. apply next_other. reflexivity.
    + rewrite app_nil_r. auto.
  - rewrite (heard_other w sid (XDec w (Deliver s fs f) j)), app_nil_r by discriminate. exact (IH sid).
  - rewrite (heard_other w sid (XDec w (Abandon id f) j)), app_nil_r by discriminate. exact (IH sid).
  - rewrite (heard_other w sid (XDec w (Notify n) j)), app_nil_r by discriminate. exact (IH sid).
  - rewrite (heard_other w sid (XSay w sid0 txt (UType ty) None)), app_nil_r by discriminate. exact (IH sid).
  - rewrite (heard_other w sid (XSay w sid0 txt (UFeed f) None)), app_nil_r by discriminate. exact (IH sid).
  - rewrite (heard_other w sid (XSay w sid0 txt u fs)), app_nil_r by discriminate. exact (IH sid).
  - rewrite heard_quiet, app_nil_r by exact Q. exact (IH sid).
Qed.

(** The units read on a lane are the first units written there. *)
Theorem units_agree t st w p1 q1 m1 b1 o p2 q2 m2 b2 i : XRun t st -> Out p1 q1 m1 b1 w t o -> In_ p2 q2 m2 b2 (opposite w) t i ->
  forall sid, heard (opposite w) sid t = firstn (length (heard (opposite w) sid t)) (said w sid t).
Proof.
  intros R O I sid. destruct (read_octets t st w sid R) as [z Z].
  exact (same_units p1 p2 _ _ _ _ (proj1 (out_units _ _ _ _ _ _ _ O sid)) (proj1 (in_units _ _ _ _ _ _ _ I sid)) Z).
Qed.

(** ** The instructions behind each table *)
Definition ins_of (l : list (bytes * unit3)) : list instruction := flat_map (fun x => match snd x with UIns c => [c] | _ => [] end) l.
Definition said_ins (w : side) (t : list xev) : list instruction :=
  flat_map (fun e => match e with XSay v _ _ (UIns c) _ => if same_side v w then [c] else [] | _ => [] end) t.
Definition heard_ins (w : side) (t : list xev) : list instruction :=
  flat_map (fun e => match e with XRead v _ _ (UIns c) => if same_side v w then [c] else [] | _ => [] end) t.
Definition inserting (c : instruction) : bool := match c with SetCapacity _ => false | _ => true end.
Definition count_ins (l : list instruction) : nat := length (filter inserting l).
Definition starts_enc (l : list (bytes * unit3)) : Prop := exists txt ty rest, l = (txt, UType ty) :: rest /\ is_enc ty = true.
Definition lane_ins (e : option nat) (l : nat -> list (bytes * unit3)) : list instruction := match e with Some sid => ins_of (l sid) | None => [] end.

Lemma ins_of_app a c : ins_of (a ++ c) = ins_of a ++ ins_of c.
Proof. apply flat_map_app. Qed.
Lemma said_ins_app w a c : said_ins w (a ++ c) = said_ins w a ++ said_ins w c.
Proof. apply flat_map_app. Qed.
Lemma heard_ins_app w a c : heard_ins w (a ++ c) = heard_ins w a ++ heard_ins w c.
Proof. apply flat_map_app. Qed.

Lemma built_count m cs tb : Built (start m) cs tb -> inserted tb = count_ins cs.
Proof.
  induction 1 as [|cs tb c tb' B IH A]; [reflexivity|]. unfold count_ins in *. rewrite filter_app, length_app, <- IH.
  destruct c; cbn [apply_instruction filter inserting] in *.
  - destruct (n <=? maximum tb); [|discriminate]. injection A as <-. unfold resize. rewrite shrink_count. cbn. lia.
  - destruct (resolve tb _) as [g|]; [|discriminate]. destruct (cost g <=? capacity tb); [|discriminate]. injection A as <-. rewrite append_count. cbn. lia.
  - destruct (resolve tb _) as [g|]; [|discriminate]. destruct (cost g <=? capacity tb); [|discriminate]. injection A as <-. rewrite append_count. cbn. lia.
  - destruct (resolve tb _) as [g|]; [|discriminate]. destruct (cost g <=? capacity tb); [|discriminate]. injection A as <-. rewrite append_count. cbn. lia.
Qed.

Lemma units_untyped p l : Units p Untyped l -> kind_after Untyped l = Untyped -> l = [].
Proof.
  intros U K. inversion U as [|k txt u l0 R U0]; subst; [reflexivity|]. exfalso.
  cbn in R. destruct (take_integer txt) as [[ty r]|]; [|discriminate]. cbn in R. injection R as <- _.
  unfold kind_after in K. cbn [fold_left snd next_kind] in K.
  assert (G : forall (l : list (bytes * unit3)) k, fold_left (fun k (x : bytes * unit3) => next_kind k (snd x)) l (Typed k) <> Untyped).
  { induction l as [|x l IH]; intros k; cbn; [discriminate|]. destruct (snd x); apply IH. }
  exact (G _ _ K).
Qed.


(** The encoder's table is built from all the instructions it wrote, and
    those are what it wrote on its encoder stream. *)
Record OutInv (m : nat) (w : side) (t : list xev) (o : outst) : Prop := {
  oi_built : Built (start m) (said_ins w t) (dynamic (o_enc o));
  oi_lane : said_ins w t = lane_ins (o_elane o) (fun sid => said w sid t);
  oi_starts : forall sid, o_elane o = Some sid -> starts_enc (said w sid t);
  oi_only : forall sid, starts_enc (said w sid t) -> o_elane o = Some sid }.

Lemma starts_enc_app l x : starts_enc l -> starts_enc (l ++ x).
Proof. intros [txt [ty [rest [-> E]]]]. exists txt, ty, (rest ++ x). auto. Qed.
Lemma said_ins_one w e : said_ins w [e] = match e with XSay v _ _ (UIns c) _ => if same_side v w then [c] else [] | _ => [] end.
Proof. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma heard_ins_one w e : heard_ins w [e] = match e with XRead v _ _ (UIns c) => if same_side v w then [c] else [] | _ => [] end.
Proof. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma lane_ins_snoc e (f g : nat -> list (bytes * unit3)) sid0 x : (forall sid, sid <> sid0 -> g sid = f sid) -> g sid0 = f sid0 ++ x ->
  lane_ins e g = lane_ins e f ++ match e with Some sid => if sid =? sid0 then ins_of x else [] | None => [] end.
Proof.
  intros G H. destruct e as [sid|]; [|reflexivity]. cbn. destruct (Nat.eq_dec sid sid0) as [->|N].
  - rewrite Nat.eqb_refl, H, ins_of_app. reflexivity.
  - rewrite (G _ N). replace (sid =? sid0) with false by (symmetry; apply Nat.eqb_neq; exact N). rewrite app_nil_r. reflexivity.
Qed.

Lemma type_untyped p k txt ty r : read_unit p k txt = Some (UType ty, r) -> k = Untyped.
Proof.
  destruct k as [|[]]; cbn; intros H; try reflexivity; try discriminate H.
  - destruct (envelope txt) as [[x y]|]; [|discriminate]. destruct (decode x); discriminate.
  - destruct (read_instruction p txt) as [[x y]|]; discriminate.
  - destruct (read_feedback p txt) as [[x y]|]; discriminate.
  - destruct (envelope txt) as [[x y]|]; [|discriminate]. destruct (decode x); discriminate.
Qed.
Lemma kind_after_typed (l : list (bytes * unit3)) k : kind_after (Typed k) l <> Untyped.
Proof. unfold kind_after. revert k. induction l as [|x l IH]; intros k; cbn; [discriminate|]. destruct (snd x); apply IH. Qed.
Lemma first_type p sid l txt ty r : Units p (kind0 sid) l -> read_unit p (kind_after (kind0 sid) l) txt = Some (UType ty, r) -> l = [].
Proof.
  intros U R. apply type_untyped in R. destruct (kind0 sid) eqn:K.
  - exact (units_untyped _ _ U R).
  - exfalso. exact (kind_after_typed _ _ R).
Qed.
Lemma starts_enc_snoc l x u : starts_enc (l ++ [(x, u)]) -> no_type u = true -> starts_enc l.
Proof.
  intros [txt [ty [rest [E S]]]] N. destruct l as [|y l].
  - cbn in E. injection E as _ -> _. cbn in N. discriminate N.
  - injection E as -> _. exists txt, ty, l. auto.
Qed.
Lemma said_snoc_say w sid w' sid0 txt u fs t : said w sid (t ++ [XSay w' sid0 txt u fs]) = said w sid t ++ if same_side w' w && (sid0 =? sid) then [(txt, u)] else [].
Proof. rewrite said_app, said_one. reflexivity. Qed.

(** A unit that is no instruction and no type, written on any lane. *)
Lemma oi_plain m w t o o' sid0 txt u fs : OutInv m w t o -> no_type u = true -> (forall c, u <> UIns c) ->
  dynamic (o_enc o') = dynamic (o_enc o) -> o_elane o' = o_elane o -> OutInv m w (t ++ [XSay w sid0 txt u fs]) o'.
Proof.
  intros [B L S Y] N I D E. assert (Si : said_ins w (t ++ [XSay w sid0 txt u fs]) = said_ins w t).
  { rewrite said_ins_app, said_ins_one. destruct u; try (rewrite app_nil_r; reflexivity). exfalso. eapply I. reflexivity. }
  split; rewrite ?Si, ?D, ?E.
  - exact B.
  - rewrite L. symmetry. rewrite (lane_ins_snoc _ (fun sid => said w sid t) _ sid0 [(txt, u)]).
    + destruct (o_elane o) as [sid|]; [|reflexivity]. destruct (sid =? sid0); [|apply app_nil_r]. cbn. destruct u; cbn; rewrite ?app_nil_r; try reflexivity. exfalso. eapply I. reflexivity.
    + intros sid Nq. cbn beta. rewrite said_snoc_say, same_side_refl. cbn [andb]. replace (sid0 =? sid) with false by (symmetry; apply Nat.eqb_neq; auto). apply app_nil_r.
    + cbn beta. rewrite said_snoc_say, same_side_refl, Nat.eqb_refl. reflexivity.
  - intros sid H. rewrite said_snoc_say. apply starts_enc_app, S, H.
  - intros sid H. rewrite said_snoc_say, same_side_refl in H. cbn [andb] in H. destruct (sid0 =? sid).
    + exact (Y _ (starts_enc_snoc _ _ _ H N)).
    + rewrite app_nil_r in H. exact (Y _ H).
Qed.

Lemma oi_quiet m w t o e : OutInv m w t o -> (forall sid0 txt u fs, e <> XSay w sid0 txt u fs) -> OutInv m w (t ++ [e]) o.
Proof.
  intros [B L S Y] N. assert (Sd : forall sid, said w sid (t ++ [e]) = said w sid t).
  { intros sid. rewrite said_app. destruct e; try (cbn; apply app_nil_r). rewrite said_one. destruct (same_side who w) eqn:Sw; [|apply app_nil_r].
    apply same_side_iff in Sw. subst. exfalso. eapply N. reflexivity. }
  assert (Si : said_ins w (t ++ [e]) = said_ins w t).
  { rewrite said_ins_app, said_ins_one. destruct e; try apply app_nil_r. destruct u; try apply app_nil_r.
    destruct (same_side who w) eqn:Sw; [|apply app_nil_r]. apply same_side_iff in Sw. subst. exfalso. eapply N. reflexivity. }
  split; rewrite ?Si.
  - exact B.
  - rewrite L. destruct (o_elane o); cbn; [rewrite Sd|]; reflexivity.
  - intros sid H. rewrite Sd. exact (S _ H).
  - intros sid H. rewrite Sd in H. exact (Y _ H).
Qed.

Theorem out_inv p q m b w t o : Out p q m b w t o -> OutInv m w t o.
Proof.
  intros H. pose proof (out_units _ _ _ _ _ _ _ H) as Uo. revert Uo.
  induction H as [|t o sid0 txt ty H IH R E|t o sid0 txt c e' H IH L R U|t o sid0 txt blk s fs e' H IH K R P Em|t o sid0 txt f H IH N R|t o sid0 txt f H IH R
    |t o sid0 txt ty H IH R E|t o sid0 txt f e' H IH L R Rs|t o sid0 txt u H IH N1 N2|t o op j H IH|t o e H IH Q]; intros Uo.
  - split; cbn.
    + constructor.
    + reflexivity.
    + discriminate.
    + intros sid [txt [ty [rest [Hs _]]]]. discriminate.
  - pose proof (IH (out_units _ _ _ _ _ _ _ H)) as [B L S Y].
    destruct (out_units _ _ _ _ _ _ _ H sid0) as [Us Ks]. rewrite Ks in R. pose proof (first_type _ _ _ _ _ _ Us R) as Z.
    assert (Si : said_ins w (t ++ [XSay w sid0 txt (UType ty) None]) = said_ins w t) by (rewrite said_ins_app, said_ins_one; apply app_nil_r).
    split; cbn [o_enc o_elane]; rewrite ?Si.
    + exact B.
    + rewrite L. destruct (is_enc ty) eqn:En.
      * rewrite (E eq_refl). cbn. rewrite said_snoc_say, same_side_refl, Nat.eqb_refl, Z. reflexivity.
      * destruct (o_elane o) as [sid|]; [|reflexivity]. cbn. rewrite said_snoc_say, ins_of_app. destruct (same_side w w && (sid0 =? sid)); cbn; rewrite ?app_nil_r; reflexivity.
    + intros sid Hs. rewrite said_snoc_say. destruct (is_enc ty) eqn:En.
      * injection Hs as <-. rewrite same_side_refl, Nat.eqb_refl, Z. exists txt, ty, []. auto.
      * apply starts_enc_app, S, Hs.
    + intros sid Hs. rewrite said_snoc_say, same_side_refl in Hs. cbn [andb] in Hs. destruct (Nat.eq_dec sid0 sid) as [<-|Nq].
      * rewrite Nat.eqb_refl, Z in Hs. destruct Hs as [x [y [rest [Hx En]]]]. injection Hx as _ <- _. rewrite En. reflexivity.
      * replace (sid0 =? sid) with false in Hs by (symmetry; apply Nat.eqb_neq; exact Nq). rewrite app_nil_r in Hs.
        destruct (is_enc ty) eqn:En; [|exact (Y _ Hs)]. rewrite (E eq_refl) in Y. discriminate (Y _ Hs).
  - pose proof (IH (out_units _ _ _ _ _ _ _ H)) as [B Lw S Y]. destruct U as [_ [t' [A [_ ->]]]].
    split; cbn [o_enc o_elane dynamic].
    + rewrite said_ins_app, said_ins_one, same_side_refl. econstructor; [exact B|exact A].
    + rewrite said_ins_app, said_ins_one, same_side_refl, Lw, L. cbn. rewrite said_snoc_say, same_side_refl, Nat.eqb_refl, ins_of_app. reflexivity.
    + intros sid Hs. rewrite said_snoc_say. apply starts_enc_app, S, Hs.
    + intros sid Hs. rewrite said_snoc_say, same_side_refl in Hs. cbn [andb] in Hs. destruct (Nat.eq_dec sid0 sid) as [<-|Nq]; [exact L|].
      replace (sid0 =? sid) with false in Hs by (symmetry; apply Nat.eqb_neq; exact Nq). rewrite app_nil_r in Hs. exact (Y _ Hs).
  - apply (oi_plain _ _ _ o); auto; [exact (IH (out_units _ _ _ _ _ _ _ H))|discriminate|].
    destruct Em as [_ [_ [_ ->]]]. reflexivity.
  - apply (oi_plain _ _ _ o); auto; [exact (IH (out_units _ _ _ _ _ _ _ H))|discriminate].
  - apply (oi_plain _ _ _ o); auto; [exact (IH (out_units _ _ _ _ _ _ _ H))|discriminate].
  - pose proof (oi_quiet _ _ _ _ (XRead w sid0 txt (UType ty)) (IH (out_units _ _ _ _ _ _ _ H)) ltac:(discriminate)) as [B L S Y]. split; auto.
  - pose proof (oi_quiet _ _ _ _ (XRead w sid0 txt (UFeed f)) (IH (out_units _ _ _ _ _ _ _ H)) ltac:(discriminate)) as [B Lw S Y]. split; cbn [o_enc o_elane]; auto.
    destruct (feedback_progress _ _ _ Rs) as [_ [_ [Dy _]]]. rewrite Dy. exact B.
  - apply oi_quiet; [exact (IH (out_units _ _ _ _ _ _ _ H))|intros ? ? ? ? Hc; discriminate Hc].
  - apply oi_quiet; [exact (IH (out_units _ _ _ _ _ _ _ H))|intros ? ? ? ? Hc; discriminate Hc].
  - apply oi_quiet; [exact (IH (out_units _ _ _ _ _ _ _ H))|]. intros sid0 txt u fs ->. cbn in Q. rewrite same_side_refl in Q. discriminate.
Qed.

(** ** What the decoder's table and pending sections come from *)
Lemma dec_table d op d' : decoder_step d op d' ->
  match op with Instruction c => apply_instruction (resident_table d) c = Some (resident_table d') | _ => resident_table d' = resident_table d end.
Proof.
  intros S. inversion S; subst; cbn; auto.
  unfold enqueue in H. destruct (_ <=? _); [|discriminate]. injection H as <-. reflexivity.
Qed.
Lemma parse_stream p tb id x s : parse_section p tb id x = Some s -> stream s = id.
Proof.
  unfold parse_section. destruct (HFQpackWire.number p 8 x) as [[e [|c tail]]|]; try discriminate.
  destruct (reconstruct _ _ _); [|discriminate]. destruct (HFQpackWire.number p 7 _) as [[d rest]|]; [|discriminate].
  destruct (section_base _ _ _); [|discriminate]. destruct (read_lines _ _ _); [|discriminate]. intros H. injection H as <-. reflexivity.
Qed.
Lemma take_src_incl id l x rest : take_src id l = Some (x, rest) -> List.In x l /\ (forall y, List.In y rest -> List.In y l).
Proof.
  revert x rest. induction l as [|z l IH]; intros x rest; cbn; [discriminate|].
  destruct (stream (fst z) =? id).
  - intros H. injection H as <- <-. split; [left; reflexivity|]. intros y Y. right. exact Y.
  - destruct (take_src id l) as [[x' r']|] eqn:T; [|discriminate]. cbn. intros H. injection H as <- <-.
    destruct (IH _ _ eq_refl) as [A B]. split; [right; exact A|]. intros y [<-|Y]; [left; reflexivity|right; exact (B _ Y)].
Qed.

Record InInv (p : limits) (m : nat) (w : side) (t : list xev) (i : inst) : Prop := {
  ii_built : Built (start m) (heard_ins w t) (resident_table (i_dec i));
  ii_lane : heard_ins w t = lane_ins (i_elane i) (fun sid => heard w sid t);
  ii_starts : forall sid, i_elane i = Some sid -> starts_enc (heard w sid t);
  ii_src : forall s j, List.In (s, j) (i_src i) -> exists t1 t2 txt blk D0, t = t1 ++ XRead w (stream s) txt (UFrame (FHeaders blk)) :: t2 /\
    j = length (heard w (stream s) t1) /\ Built (start m) (heard_ins w t1) D0 /\ parse_section p D0 (stream s) blk = Some s }.

Lemma heard_snoc_read w sid w' sid0 txt u t : heard w sid (t ++ [XRead w' sid0 txt u]) = heard w sid t ++ if same_side w' w && (sid0 =? sid) then [(txt, u)] else [].
Proof. rewrite heard_app, heard_one. reflexivity. Qed.

Lemma src_grow p m w t e (l : list (section * nat)) : (forall s j, List.In (s, j) l -> exists t1 t2 txt blk D0, t = t1 ++ XRead w (stream s) txt (UFrame (FHeaders blk)) :: t2 /\
    j = length (heard w (stream s) t1) /\ Built (start m) (heard_ins w t1) D0 /\ parse_section p D0 (stream s) blk = Some s) ->
  forall s j, List.In (s, j) l -> exists t1 t2 txt blk D0, t ++ [e] = t1 ++ XRead w (stream s) txt (UFrame (FHeaders blk)) :: t2 /\
    j = length (heard w (stream s) t1) /\ Built (start m) (heard_ins w t1) D0 /\ parse_section p D0 (stream s) blk = Some s.
Proof.
  intros G s j I. destruct (G _ _ I) as [t1 [t2 [txt [blk [D0 [E R]]]]]]. exists t1, (t2 ++ [e]), txt, blk, D0. split; [|exact R].
  rewrite E, <- app_assoc. reflexivity.
Qed.

Lemma ii_plain p m w t i i' sid0 txt u : InInv p m w t i -> no_type u = true -> (forall c, u <> UIns c) ->
  resident_table (i_dec i') = resident_table (i_dec i) -> i_elane i' = i_elane i -> (forall y, List.In y (i_src i') -> List.In y (i_src i)) ->
  InInv p m w (t ++ [XRead w sid0 txt u]) i'.
Proof.
  intros [B L S G] N I D E Sr. assert (Si : heard_ins w (t ++ [XRead w sid0 txt u]) = heard_ins w t).
  { rewrite heard_ins_app, heard_ins_one. destruct u; try (rewrite app_nil_r; reflexivity). exfalso. eapply I. reflexivity. }
  split; rewrite ?Si, ?D, ?E.
  - exact B.
  - rewrite L. symmetry. rewrite (lane_ins_snoc _ (fun sid => heard w sid t) _ sid0 [(txt, u)]).
    + destruct (i_elane i) as [sid|]; [|reflexivity]. destruct (sid =? sid0); [|apply app_nil_r]. cbn. destruct u; cbn; rewrite ?app_nil_r; try reflexivity. exfalso. eapply I. reflexivity.
    + intros sid Nq. cbn beta. rewrite heard_snoc_read, same_side_refl. cbn [andb]. replace (sid0 =? sid) with false by (symmetry; apply Nat.eqb_neq; auto). apply app_nil_r.
    + cbn beta. rewrite heard_snoc_read, same_side_refl, Nat.eqb_refl. reflexivity.
  - intros sid H. rewrite heard_snoc_read. apply starts_enc_app, S, H.
  - intros s j Y. exact (src_grow _ _ _ _ _ _ G s j (Sr _ Y)).
Qed.

Lemma ii_quiet p m w t i i' e : InInv p m w t i -> (forall sid0 txt u, e <> XRead w sid0 txt u) ->
  resident_table (i_dec i') = resident_table (i_dec i) -> i_elane i' = i_elane i -> (forall y, List.In y (i_src i') -> List.In y (i_src i)) ->
  InInv p m w (t ++ [e]) i'.
Proof.
  intros [B L S G] N D E Sr. assert (Sd : forall sid, heard w sid (t ++ [e]) = heard w sid t).
  { intros sid. rewrite heard_app. destruct e; try (cbn; apply app_nil_r). rewrite heard_one. destruct (same_side who w) eqn:Sw; [|apply app_nil_r].
    apply same_side_iff in Sw. subst. exfalso. eapply N. reflexivity. }
  assert (Si : heard_ins w (t ++ [e]) = heard_ins w t).
  { rewrite heard_ins_app, heard_ins_one. destruct e; try apply app_nil_r. destruct u; try apply app_nil_r.
    destruct (same_side who w) eqn:Sw; [|apply app_nil_r]. apply same_side_iff in Sw. subst. exfalso. eapply N. reflexivity. }
  split; rewrite ?Si, ?D, ?E.
  - exact B.
  - rewrite L. destruct (i_elane i); cbn; [rewrite Sd|]; reflexivity.
  - intros sid H. rewrite Sd. exact (S _ H).
  - intros s j Y. exact (src_grow _ _ _ _ _ _ G s j (Sr _ Y)).
Qed.

Theorem in_inv p q m b w t i : In_ p q m b w t i -> InInv p m w t i.
Proof.
  intros H. pose proof (in_units _ _ _ _ _ _ _ H) as Ui. revert Ui.
  induction H as [|t i sid0 txt ty H IH R E|t i sid0 txt c d' H IH L R D|t i sid0 txt blk s d' H IH K R P D|t i sid0 txt f H IH N R|t i sid0 txt f H IH R
    |t i s fs f j rest d' H IH T D|t i id f j d' H IH D|t i n j d' H IH D|t i sid0 txt ty H IH R E|t i sid0 txt f owe H IH L R O|t i sid0 txt u fs H IH N1 N2|t i e H IH Q]; intros Ui;
    try specialize (IH (in_units _ _ _ _ _ _ _ H)).
  - split; cbn.
    + constructor.
    + reflexivity.
    + discriminate.
    + intros s j [].
  - destruct IH as [B Lw S G].
    destruct (in_units _ _ _ _ _ _ _ H sid0) as [Us Ks]. rewrite Ks in R. pose proof (first_type _ _ _ _ _ _ Us R) as Z.
    assert (Si : heard_ins w (t ++ [XRead w sid0 txt (UType ty)]) = heard_ins w t) by (rewrite heard_ins_app, heard_ins_one; apply app_nil_r).
    split; cbn [i_dec i_elane i_src]; rewrite ?Si.
    + exact B.
    + rewrite Lw. destruct (is_enc ty) eqn:En.
      * rewrite (E eq_refl). cbn. rewrite heard_snoc_read, same_side_refl, Nat.eqb_refl, Z. reflexivity.
      * destruct (i_elane i) as [sid|]; [|reflexivity]. cbn. rewrite heard_snoc_read, ins_of_app. destruct (same_side w w && (sid0 =? sid)); cbn; rewrite ?app_nil_r; reflexivity.
    + intros sid Hs. rewrite heard_snoc_read. destruct (is_enc ty) eqn:En.
      * injection Hs as <-. rewrite same_side_refl, Nat.eqb_refl, Z. exists txt, ty, []. auto.
      * apply starts_enc_app, S, Hs.
    + exact (src_grow _ _ _ _ _ _ G).
  - destruct IH as [B Lw S G]. pose proof (dec_table _ _ _ D) as A.
    split; cbn [i_dec i_elane i_src].
    + rewrite heard_ins_app, heard_ins_one, same_side_refl. econstructor; [exact B|exact A].
    + rewrite heard_ins_app, heard_ins_one, same_side_refl, Lw, L. cbn. rewrite heard_snoc_read, same_side_refl, Nat.eqb_refl, ins_of_app. reflexivity.
    + intros sid Hs. rewrite heard_snoc_read. apply starts_enc_app, S, Hs.
    + exact (src_grow _ _ _ _ _ _ G).
  - pose proof (dec_table _ _ _ D) as A. pose proof IH as [B Lw S G].
    assert (J : InInv p m w (t ++ [XRead w sid0 txt (UFrame (FHeaders blk))]) i).
    { apply (ii_plain _ _ _ _ i); auto; try discriminate; intros c Hc; discriminate Hc. }
    destruct J as [B' L' S' G']. split; cbn [i_dec i_elane i_src]; rewrite ?A; auto.
    intros s0 j0 Y. apply in_app_iff in Y as [Y|[Y|[]]]; [exact (G' _ _ Y)|]. injection Y as <- <-.
    pose proof (parse_stream _ _ _ _ _ P) as Ps. exists t, [], txt, blk, (resident_table (i_dec i)). rewrite Ps. auto.
  - apply (ii_plain _ _ _ _ i); auto; try discriminate; intros c Hc; discriminate Hc.
  - apply (ii_plain _ _ _ _ i); auto; try discriminate; intros c Hc; discriminate Hc.
  - apply (ii_quiet _ _ _ _ i); auto; [intros ? ? ? Hc; discriminate Hc|exact (dec_table _ _ _ D)|]. cbn. exact (proj2 (take_src_incl _ _ _ _ T)).
  - apply (ii_quiet _ _ _ _ i); auto; [intros ? ? ? Hc; discriminate Hc|exact (dec_table _ _ _ D)|]. cbn. intros y Y. apply filter_In in Y. exact (proj1 Y).
  - apply (ii_quiet _ _ _ _ i); auto; [intros ? ? ? Hc; discriminate Hc|exact (dec_table _ _ _ D)].
  - apply (ii_quiet _ _ _ _ i); auto. intros ? ? ? Hc; discriminate Hc.
  - apply (ii_quiet _ _ _ _ i); auto. intros ? ? ? Hc; discriminate Hc.
  - apply (ii_quiet _ _ _ _ i); auto. intros ? ? ? Hc; discriminate Hc.
  - apply (ii_quiet _ _ _ _ i); auto. intros sid0 txt u ->. cbn in Q. rewrite same_side_refl in Q. discriminate.
Qed.

(** ** The fields of a decoded section *)
(** The reader's count of insertions, when it reads a HEADERS frame, is in
    the window of the count the writer wrote the frame with.  Both counts
    are counts of the instructions on the wire. *)
Definition CountWindow (m : nat) (w : side) (t : list xev) : Prop :=
  forall t1 t2 sid txt blk u1 u2 txt' fs e rest r,
  t = t1 ++ XRead (opposite w) sid txt (UFrame (FHeaders blk)) :: t2 ->
  t = u1 ++ XSay w sid txt' (UFrame (FHeaders blk)) fs :: u2 ->
  length (said w sid u1) = length (heard (opposite w) sid t1) ->
  HFQpackWire.number unlimited 8 blk = Some (e, rest) ->
  reconstruct m (count_ins (said_ins w u1)) e = Some r ->
  Window m (count_ins (heard_ins (opposite w) t1)) r.

Definition prefix {A : Type} (a c : list A) := exists z, c = a ++ z.
Lemma prefix_either {A : Type} (a b c : list A) : prefix a c -> prefix b c -> (exists ds, b = a ++ ds) \/ (exists ds, a = b ++ ds).
Proof.
  intros [z ->] [y E]. revert b E. induction a as [|x a IH]; intros b E; [left; exists b; reflexivity|].
  destruct b as [|x' b]; [right; exists (x :: a); reflexivity|]. cbn in E. injection E as -> E. destruct (IH _ E) as [[ds ->]|[ds ->]]; [left|right]; exists ds; reflexivity.
Qed.
Lemma prefix_trans {A : Type} (a b c : list A) : prefix a b -> prefix b c -> prefix a c.
Proof. intros [z ->] [y ->]. exists (z ++ y). symmetry. apply app_assoc. Qed.
Lemma ins_firstn n l : prefix (ins_of (firstn n l)) (ins_of l).
Proof. exists (ins_of (skipn n l)). rewrite <- ins_of_app, firstn_skipn. reflexivity. Qed.
Lemma nth_firstn {A : Type} n (l : list A) j x : nth_error (firstn n l) j = Some x -> nth_error l j = Some x.
Proof.
  revert n j. induction l as [|y l IH]; intros n j H; [destruct n; destruct j; discriminate|].
  destruct n as [|n]; [destruct j; discriminate|]. destruct j as [|j]; cbn in H |- *; [exact H|exact (IH _ _ H)].
Qed.

Lemma split_saying w sid t j y : nth_error (sayings w sid t) j = Some y ->
  exists u1 u2, t = u1 ++ XSay w sid (fst (fst y)) (snd (fst y)) (snd y) :: u2 /\ length (said w sid u1) = j.
Proof.
  revert j. induction t as [|e t IH]; intros j H; [destruct j; discriminate|].
  change (e :: t) with ([e] ++ t) in H |- *. unfold sayings in H. rewrite flat_map_app in H. fold (sayings w sid t) in H.
  assert (Gen : sayings w sid [e] = [] -> said w sid [e] = [] -> exists u1 u2, [e] ++ t = u1 ++ XSay w sid (fst (fst y)) (snd (fst y)) (snd y) :: u2 /\ length (said w sid u1) = j).
  { intros S0 S1. unfold sayings in S0. rewrite S0 in H. cbn [app] in H. destruct (IH _ H) as [u1 [u2 [E L]]].
    exists ([e] ++ u1), u2. split; [rewrite E; reflexivity|]. rewrite said_app, S1. exact L. }
  destruct e; try (apply Gen; reflexivity).
  cbn [flat_map] in H. rewrite app_nil_r in H.
  destruct (same_side who w && (sid0 =? sid)) eqn:Sw; cbn [app] in H.
  - destruct j as [|j].
    + injection H as <-. apply andb_true_iff in Sw as [S1 S2]. apply same_side_iff in S1 as ->. apply Nat.eqb_eq in S2 as ->.
      exists [], t. split; reflexivity.
    + destruct (IH _ H) as [u1 [u2 [E L]]]. exists ([XSay who sid0 txt u fs] ++ u1), u2. split; [rewrite E; reflexivity|].
      rewrite said_app, said_one, Sw. cbn. lia.
  - apply Gen; [cbn; rewrite Sw; reflexivity|rewrite said_one, Sw; reflexivity].
Qed.

Lemma out_last_head p q m b w u1 sid txt blk fs o' : Out p q m b w (u1 ++ [XSay w sid txt (UFrame (FHeaders blk)) fs]) o' ->
  exists o s fsE e', Out p q m b w u1 o /\ fs = Some fsE /\ parse_section p (dynamic (o_enc o)) sid blk = Some s /\ emit (o_enc o) s fsE e'.
Proof.
  intros H. remember (u1 ++ [XSay w sid txt (UFrame (FHeaders blk)) fs]) as tt eqn:Et. destruct H;
    try (destruct u1; discriminate); apply app_inj_tail in Et as [<- Ee]; try discriminate Ee.
  - injection Ee; intros; subst. eauto 8.
  - injection Ee; intros; subst. match goal with N : not_headers _ = true |- _ => discriminate N end.
  - subst. match goal with Q : quiet _ _ = true |- _ => cbn in Q; rewrite same_side_refl in Q; discriminate Q end.
Qed.

Lemma in_last_deliver p q m b w t1 s fs f j i' : In_ p q m b w (t1 ++ [XDec w (Deliver s fs f) j]) i' ->
  exists i rest d', In_ p q m b w t1 i /\ take_src (stream s) (i_src i) = Some ((s, j), rest) /\ decoder_step (i_dec i) (Deliver s fs f) d'.
Proof.
  intros H. remember (t1 ++ [XDec w (Deliver s fs f) j]) as tt eqn:Et. destruct H;
    try (destruct t1; discriminate); apply app_inj_tail in Et as [<- Ee]; try discriminate Ee.
  - injection Ee; intros; subst. eauto 8.
  - subst. match goal with Q : quiet _ _ = true |- _ => cbn in Q; rewrite same_side_refl in Q; discriminate Q end.
Qed.

Lemma parse_ric p tb id x s : parse_section p tb id x = Some s ->
  exists e rest, HFQpackWire.number unlimited 8 x = Some (e, rest) /\ reconstruct (maximum tb) (inserted tb) e = Some (ric s).
Proof.
  unfold parse_section. destruct (HFQpackWire.number p 8 x) as [[e [|c tail]]|] eqn:N; try discriminate.
  destruct (reconstruct _ _ _) as [k|] eqn:R; [|discriminate]. destruct (HFQpackWire.number p 7 _) as [[d rest]|]; [|discriminate].
  destruct (section_base _ _ _); [|discriminate]. destruct (read_lines _ _ _); [|discriminate]. intros H. injection H as <-.
  exists e, (c :: tail). split; [exact (number_free _ _ _ _ N)|exact R].
Qed.
Lemma delivered d s fs f d' : decoder_step d (Deliver s fs f) d' -> exists policy, decode_section (resident_table d) policy s = Decoded fs.
Proof. intros S. inversion S; subst. eauto. Qed.

Lemma heard_at w sid t1 txt u t2 : nth_error (heard w sid (t1 ++ XRead w sid txt u :: t2)) (length (heard w sid t1)) = Some (txt, u).
Proof.
  change (XRead w sid txt u :: t2) with ([XRead w sid txt u] ++ t2). rewrite !heard_app, heard_one, same_side_refl, Nat.eqb_refl.
  rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** If both ends play their parts with the same largest table capacity,
    and the counts of insertions keep to their window, every section the
    reader decodes is decoded to the fields the writer holds the frame it
    came from to carry. *)
Theorem fields_agree t st w p1 q1 m b1 o p2 q2 b2 i : XRun t st -> Out p1 q1 m b1 w t o -> In_ p2 q2 m b2 (opposite w) t i -> CountWindow m w t ->
  forall t1 t2 s fs f j, t = t1 ++ XDec (opposite w) (Deliver s fs f) j :: t2 ->
  exists txt blk, nth_error (sayings w (stream s) t) j = Some (txt, UFrame (FHeaders blk), Some fs).
Proof.
  intros R O I W t1 t2 s fs f j Et.
  (* the reader's side *)
  assert (Ip : exists i1, In_ p2 q2 m b2 (opposite w) (t1 ++ [XDec (opposite w) (Deliver s fs f) j]) i1).
  { rewrite Et in I. change (XDec (opposite w) (Deliver s fs f) j :: t2) with ([XDec (opposite w) (Deliver s fs f) j] ++ t2) in I.
    rewrite app_assoc in I. exact (in_prefix _ _ _ _ _ _ _ _ I). }
  destruct Ip as [i1 Ip]. destruct (in_last_deliver _ _ _ _ _ _ _ _ _ _ _ Ip) as [i0 [rest [d' [I0 [T D]]]]].
  destruct (in_inv _ _ _ _ _ _ _ I0) as [Bi Li Si Gi].
  destruct (Gi _ _ (proj1 (take_src_incl _ _ _ _ T))) as [a1 [a2 [txt [blk [D0 [Ea [Ej [B0 P0]]]]]]]].
  set (sid := stream s) in *.
  (* the frame read, and the frame written *)
  assert (Hh : nth_error (heard (opposite w) sid t) j = Some (txt, UFrame (FHeaders blk))).
  { rewrite Et, Ea, Ej, <- app_assoc. cbn [app]. apply heard_at. }
  pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid) as Ua. rewrite Ua in Hh. apply nth_firstn in Hh.
  rewrite said_sayings, nth_error_map in Hh. destruct (nth_error (sayings w sid t) j) as [y|] eqn:Ny; [|discriminate].
  cbn in Hh. injection Hh as Hy. destruct y as [[txt0 u0] fs0]. cbn in Hy. injection Hy as -> ->.
  destruct (split_saying _ _ _ _ _ Ny) as [u1 [u2 [Eu Lu]]]. cbn [fst snd] in Eu.
  assert (Op : exists o1, Out p1 q1 m b1 w (u1 ++ [XSay w sid txt (UFrame (FHeaders blk)) fs0]) o1).
  { rewrite Eu in O. change (XSay w sid txt (UFrame (FHeaders blk)) fs0 :: u2) with ([XSay w sid txt (UFrame (FHeaders blk)) fs0] ++ u2) in O.
    rewrite app_assoc in O. exact (out_prefix _ _ _ _ _ _ _ _ O). }
  destruct Op as [o1 Op]. destruct (out_last_head _ _ _ _ _ _ _ _ _ _ _ Op) as [oo [sE [fsE [e' [O0 [-> [PE Em]]]]]]].
  exists txt, blk. enough (fsE = fs) as -> by reflexivity.
  destruct (out_inv _ _ _ _ _ _ _ O0) as [Bo _ _ _].
  (* the same section *)
  destruct (parse_ric _ _ _ _ _ PE) as [e [r0 [Ne Re]]]. rewrite (built_maximum _ _ _ Bo), (built_count _ _ _ Bo) in Re. cbn [maximum start] in Re.
  assert (Wd : Window m (count_ins (heard_ins (opposite w) a1)) (ric sE)).
  { refine (W a1 (a2 ++ [XDec (opposite w) (Deliver s fs f) j] ++ t2) sid txt blk u1 u2 txt (Some fsE) e r0 (ric sE) _ Eu _ Ne Re).
    - rewrite Et, Ea, <- app_assoc. reflexivity.
    - rewrite Lu, Ej. reflexivity. }
  assert (Es : s = sE).
  { apply (same_parse p1 p2 _ _ _ _ _ _ PE P0). rewrite (built_maximum _ _ _ Bo), (built_maximum _ _ _ B0), (built_count _ _ _ B0). cbn. auto. }
  subst sE.
  (* the same fields *)
  destruct Em as [_ [Ex _]]. destruct (delivered _ _ _ _ _ D) as [policy Dd].
  symmetry. apply (same_fields (dynamic (o_enc oo)) (resident_table (i_dec i0)) policy s fsE fs); [|exact Ex|exact Dd].
  intros k g1 g2 L1 L2. apply (same_entry_either m m (said_ins w u1) (heard_ins (opposite w) t1) _ _ k g1 g2 Bo Bi); [|exact L1|exact L2].
  (* the instructions behind the two tables *)
  apply (prefix_either _ _ (said_ins w t)).
  - exists (said_ins w (XSay w sid txt (UFrame (FHeaders blk)) (Some fsE) :: u2)). rewrite Eu, said_ins_app. reflexivity.
  - apply (prefix_trans _ (heard_ins (opposite w) t)).
    + exists (heard_ins (opposite w) (XDec (opposite w) (Deliver s fs f) j :: t2)). rewrite Et, heard_ins_app. reflexivity.
    + destruct (in_inv _ _ _ _ _ _ _ I) as [_ LI SI _]. destruct (out_inv _ _ _ _ _ _ _ O) as [_ LO _ YO].
      rewrite LI, LO. destruct (i_elane i) as [sid'|] eqn:Ei; [|exists (said_ins w t); rewrite LO; reflexivity].
      assert (Os : o_elane o = Some sid').
      { apply YO. destruct (SI _ eq_refl) as [x [ty [rs [Hx En]]]]. pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid') as U'.
        rewrite Hx in U'. destruct (said w sid' t) as [|y ys]; [discriminate|]. cbn in U'. injection U' as <- _. exists x, ty, ys. auto. }
      rewrite Os. cbn. rewrite (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid'). apply ins_firstn.
Qed.
