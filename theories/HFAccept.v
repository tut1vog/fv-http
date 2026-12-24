(** * HF-II-E, what a client says it prefers (HF82 to HF87; RFC 9110 §12.4, §12.5.1 to §12.5.4)

    Four request fields are lists of what is acceptable, each member with
    a weight.

    - [Rated]: the weight such a list gives to one thing: that of a member
      that matches it and that no more specific matching member overrides;
      0, not acceptable, if none matches (§12.4.3).  It is a relation: for
      members of which neither is more specific the RFC has no order.
      [ratings] computes all the weights there are ([rated_iff]), [rate]
      takes one;
    - [PrefField]: the text of Accept-Charset, Accept-Encoding and
      Accept-Language, on the list of [HFRequestFields.TeField];
    - [AcceptField]: the text of Accept, on [HFMedia.MediaText];
    - [TypeWeight], [CharsetWeight], [CodingsWeight], [LanguagesWeight]:
      what they say of a representation described by its fields.

    How a server uses the weights is [HFNegotiate]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFStatus HFMethod HFUri HFResource HFVia HFSyntax HFField HFMedia HFRepr HFValidator HFAuth HFAccess HFRequestFields.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Weights (HF82, §12.4.2) *)

(** In thousandths, as [HFRequestFields.read_q] reads them; without "q"
    the weight is 1. *)
Definition full : nat := 1000.
Definition digit (n : nat) : byte := match n with 0 => x30 | 1 => x31 | 2 => x32 | 3 => x33 | 4 => x34 | 5 => x35 | 6 => x36 | 7 => x37 | 8 => x38 | _ => x39 end.
(** Three digits, no more (MUST NOT). *)
Definition write_q (w : nat) : bytes := if w =? full then [x31] else [x30; x2e; digit (w / 100); digit (w / 10 mod 10); digit (w mod 10)].
Theorem weight_written w : w <= full -> matches qvalue (write_q w) /\ read_q (write_q w) = w.
Proof.
  assert (F : forallb (fun w => matchb qvalue (write_q w) && (read_q (write_q w) =? w)) (seq 0 1001) = true) by (vm_compute; reflexivity).
  intros L. rewrite forallb_forall in F. specialize (F w ltac:(apply in_seq; unfold full in L; lia)). apply andb_true_iff in F as [A B]. split; [apply matchb_spec; exact A|apply Nat.eqb_eq; exact B].
Qed.
(** The number of digits does not matter. *)
Example weights : map read_q [B "1"; B "1.000"; B "0.5"; B "0.500"; B "0.001"; B "0"; B "0."; B "0.000"] = [1000; 1000; 500; 500; 1; 0; 0; 0] /\
  existsb (matchb qvalue) [B "1.001"; B "0.1234"; B ".5"; B "2"; B "-1"; B ""] = false.
Proof. split; vm_compute; reflexivity. Qed.

(** ** The weight of one thing

    [mt e]: the member [e] matches it; [bt a b]: [a] is more specific than
    [b]. *)
Section Rating.
Context {E : Type} (mt : E -> bool) (bt : E -> E -> bool).
Definition Top (l : list (E * nat)) (e : E) : Prop := mt e = true /\ forall e' w', In (e', w') l -> mt e' = true -> bt e' e = false.
Definition Rated (l : list (E * nat)) (w : nat) : Prop :=
  (exists e, In (e, w) l /\ Top l e) \/ ((forall e w', In (e, w') l -> mt e = false) /\ w = 0).
Definition topb (l : list (E * nat)) (e : E) : bool := mt e && forallb (fun x => negb (mt (fst x)) || negb (bt (fst x) e)) l.
Lemma topb_iff l e : topb l e = true <-> Top l e.
Proof.
  unfold topb, Top. rewrite andb_true_iff, forallb_forall. split; intros [M H]; (split; [exact M|]).
  - intros e' w' I M'. specialize (H _ I). cbn [fst] in H. rewrite M' in H. apply negb_true_iff. exact H.
  - intros [e' w'] I. cbn [fst]. destruct (mt e') eqn:M'; [|reflexivity]. rewrite (H e' w' I M'). reflexivity.
Qed.
Definition ratings (l : list (E * nat)) : list nat := if existsb (fun x => mt (fst x)) l then map snd (filter (fun x => topb l (fst x)) l) else [0].
Theorem rated_iff l w : Rated l w <-> In w (ratings l).
Proof.
  unfold Rated, ratings. destruct (existsb _ l) eqn:X.
  - rewrite in_map_iff. split.
    + intros [(e & I & T)|[N _]]; [exists (e, w); split; [reflexivity|]; apply filter_In; split; [exact I|apply topb_iff; exact T]|].
      apply existsb_exists in X as ([e w'] & I & M). cbn [fst] in M. rewrite (N e w' I) in M. discriminate M.
    + intros ([e w'] & <- & I). apply filter_In in I as [I T]. left. exists e. split; [exact I|apply topb_iff; exact T].
  - split.
    + intros [(e & I & [M _])|[_ ->]]; [|left; reflexivity]. exfalso. assert (Y : existsb (fun x => mt (fst x)) l = true) by (apply existsb_exists; exists (e, w); auto). congruence.
    + intros [<-|[]]. right. split; [|reflexivity]. intros e w' I. destruct (mt e) eqn:M; [|reflexivity]. exfalso. assert (Y : existsb (fun x => mt (fst x)) l = true) by (apply existsb_exists; exists (e, w'); auto). congruence.
Qed.
(** One of them: the first that nothing overrides. *)
Definition rate (l : list (E * nat)) : nat := hd 0 (ratings l).
Hypothesis bt_irr : forall a, bt a a = false.
Hypothesis bt_trans : forall a b c, bt a b = true -> bt b c = true -> bt a c = true.
Lemma top_exists l : (exists e w, In (e, w) l /\ mt e = true) -> exists e w, In (e, w) l /\ Top l e.
Proof.
  assert (H : forall l0 l1, incl l0 l1 -> (exists e w, In (e, w) l0 /\ mt e = true) -> exists e w, In (e, w) l0 /\ Top l0 e).
  { intros l0 _ _. induction l0 as [|[x v] l0 IH]; [intros (e & w & [] & _)|]. intros K. destruct (existsb (fun y => mt (fst y)) l0) eqn:X.
    - destruct IH as (e & w & I & M & T); [apply existsb_exists in X as ([e w] & I & M); exists e, w; auto|]. destruct (mt x && bt x e) eqn:Y.
      + apply andb_true_iff in Y as [Mx Bx]. exists x, v. split; [left; reflexivity|]. split; [exact Mx|]. intros e' w' [Q|I'] M'; [injection Q as <- <-; apply bt_irr|]. destruct (bt e' x) eqn:Z; [|reflexivity].
        rewrite <- (T e' w' I' M'). symmetry. exact (bt_trans _ _ _ Z Bx).
      + exists e, w. split; [right; exact I|]. split; [exact M|]. intros e' w' [Q|I'] M'; [injection Q as <- <-; rewrite M' in Y; exact Y|exact (T e' w' I' M')].
    - destruct K as (e & w & [Q|I] & M).
      + injection Q as -> ->. exists e, w. split; [left; reflexivity|]. split; [exact M|]. intros e' w' [Q|I'] M'; [injection Q as <- <-; apply bt_irr|]. exfalso.
        assert (Y : existsb (fun y => mt (fst y)) l0 = true) by (apply existsb_exists; exists (e', w'); auto). congruence.
      + exfalso. assert (Y : existsb (fun y => mt (fst y)) l0 = true) by (apply existsb_exists; exists (e, w); auto). congruence. }
  apply (H l l). apply incl_refl.
Qed.
Theorem rate_ok l : Rated l (rate l).
Proof.
  apply rated_iff. unfold rate, ratings. destruct (existsb _ l) eqn:X; [|left; reflexivity]. apply existsb_exists in X as ([e w] & I & M). destruct (top_exists l) as (e' & w' & I' & T); [exists e, w; auto|].
  assert (J : In (e', w') (filter (fun x => topb l (fst x)) l)) by (apply filter_In; split; [exact I'|apply topb_iff; exact T]). destruct (filter _ l) as [|x r]; [destruct J|left; reflexivity].
Qed.
End Rating.

(** ** A list field

    [P x w]: the text [w] is the member [x].  What a recipient takes,
    over all lines; a sender writes no empty members ([SentLines]). *)
Section ListField.
Context {X : Type} (P : X -> bytes -> Prop).
Definition ListField (xs : list X) (vs : list bytes) : Prop :=
  exists ls, concat ls = xs /\ Forall2 (fun l w => exists ws, Forall2 P l ws /\ Recv COMMA (fun w => exists x, P x w) ws w) ls vs.
Hypothesis solid : forall x w, P x w -> Solid COMMA w.
Lemma field_members xs vs : ListField xs vs -> Forall2 P xs (list_elems vs).
Proof.
  intros (ls & <- & F). induction F as [|l w ls vs (ws & F1 & R) _ IH]; [constructor|]. cbn [concat]. change (w :: vs) with ([w] ++ vs). rewrite list_elems_app. apply Forall2_app; [|exact IH].
  replace (list_elems [w]) with ws; [exact F1|]. symmetry. unfold list_elems. cbn [flat_map]. rewrite app_nil_r, qsplit_comma. refine (recv_reads COMMA _ _ eq_refl eq_refl ws w R). intros e (x & H). exact (solid x e H).
Qed.
Lemma field_reads (rd : bytes -> X) xs vs : (forall x w, P x w -> rd w = x) -> ListField xs vs -> map rd (list_elems vs) = xs.
Proof. intros R F. apply field_members in F. induction F as [|x w xs ws H _ IH]; [reflexivity|]. cbn [map]. rewrite (R x w H), IH. reflexivity. Qed.
Lemma field_written (S : bytes -> Prop) (wr : X -> bytes) xs : Forall (fun x => P x (wr x) /\ S (wr x)) xs -> ListField xs [join_list (map wr xs)] /\ SentLines S [join_list (map wr xs)].
Proof.
  intros F. split.
  - exists [xs]. split; [cbn; apply app_nil_r|]. constructor; [|constructor]. exists (map wr xs). split.
    + induction F as [|x xs [H _] _ IH]; constructor; assumption.
    + apply send_recv, join_sends. apply Forall_map. eapply Forall_impl; [|exact F]. intros x [H _]. exists x. exact H.
  - split; [|left; exists (join_list (map wr xs)); reflexivity]. constructor; [|constructor]. exists (map wr xs). apply join_sends. apply Forall_map. eapply Forall_impl; [|exact F]. intros x [_ H]. exact H.
Qed.
End ListField.

(** ** The three simple fields: #( name [ weight ] ) *)
Definition weight_of (t : tcoding) : nat := match tc_weight t with Some w => w | None => full end.
Definition prefs := list (bytes * nat).
(** [names]: what may stand before the weight; "*" is a token too. *)
Definition PrefMember (names : bytes -> Prop) (x : bytes * nat) (w : bytes) : Prop :=
  trim w = w /\ exists t, TCoding t w /\ names (tc_name t) /\ tc_params t = [] /\ x = (tc_name t, weight_of t).
Definition PrefField (names : bytes -> Prop) : prefs -> list bytes -> Prop := ListField (PrefMember names).
Definition PrefSent (names : bytes -> Prop) (l : prefs) (vs : list bytes) : Prop := PrefField names l vs /\ SentLines (fun w => TeStrict w /\ exists x, PrefMember names x w) vs.
Definition read_pref (w : bytes) : bytes * nat := let t := read_tcoding w in (tc_name t, weight_of t).
Definition read_prefs (vs : list bytes) : prefs := map read_pref (list_elems vs).
Lemma pref_solid names x w : PrefMember names x w -> Solid COMMA w.
Proof. intros (T & t & H & _). apply tcoding_solid; [exists t; exact H|exact T]. Qed.
Theorem prefs_read names l vs : PrefField names l vs -> read_prefs vs = l.
Proof.
  apply field_reads; [exact (pref_solid names)|]. intros x w (_ & t & H & _ & N & ->). unfold read_pref. rewrite (tcoding_read t w H); [reflexivity|]. unfold NoQ. rewrite N. constructor.
Qed.
Corollary prefs_one names names' l l' vs : PrefField names l vs -> PrefField names' l' vs -> l = l'.
Proof. intros H H'. apply prefs_read in H, H'. congruence. Qed.
(** One way to write them. *)
Definition pref_text (x : bytes * nat) : bytes := fst x ++ if snd x =? full then [] else B ";q=" ++ write_q (snd x).
Definition pref_ok (names : bytes -> Prop) (x : bytes * nat) : Prop := names (fst x) /\ matches token (fst x) /\ snd x <= full.
Definition tc_of (x : bytes * nat) : tcoding := mkTc (fst x) [] (if snd x =? full then None else Some (snd x)).
Lemma trim_whole a u r z : a :: r = u ++ [z] -> is_sp_htab a = false -> is_sp_htab z = false -> trim (a :: r) = a :: r.
Proof.
  destruct u as [|c u]; intros E A Z.
  - injection E as -> ->. unfold trim. cbn. rewrite Z. cbn. rewrite Z. reflexivity.
  - injection E as -> ->. exact (HFProxy.trim_ends c u z A Z).
Qed.
Lemma pref_member names x : pref_ok names x -> TCoding (tc_of x) (pref_text x) /\ TeStrict (pref_text x).
Proof.
  destruct x as [n w]. intros (_ & N & L). cbn [fst snd] in *. unfold tc_of, pref_text. cbn [fst snd]. destruct (w =? full) eqn:E.
  - assert (T : TCoding (mkTc n [] None) (n ++ [])) by exact (TC_plain n [] [] [] N (Forall2_nil _) (M_nil _ _)). split; [exact T|]. split; [split; [eexists; exact T|rewrite app_nil_r; destruct (solid_token n N) as [[(b & u & -> & B1) (k & y & Z & Y) _] _]; exact (trim_whole b k u y Z B1 Y)]|].
    exists n, [], []. split; [exact N|split; [constructor|reflexivity]].
  - destruct (weight_written w L) as [V R]. assert (P : Param (B "q") (write_q w) (B "q=" ++ write_q w)).
    { split; [apply matchb_spec; vm_compute; reflexivity|]. exists (write_q w). split; [left; split; [exact (qvalue_token _ V)|reflexivity]|reflexivity]. }
    assert (M : forall E' : bytes -> Prop, E' (B "q=" ++ write_q w) -> More SEMI E' [B "q=" ++ write_q w] (B ";q=" ++ write_q w)).
    { intros E' H. pose proof (M_elem SEMI E' [] [] (B "q=" ++ write_q w) [] [] (Forall_nil _) (Forall_nil _) H (M_nil _ _)) as X. rewrite app_nil_r in X. exact X. }
    assert (T : TCoding (mkTc n [] (Some w)) (n ++ B ";q=" ++ write_q w)).
    { rewrite <- R at 1. apply (TC_weight n [] [] (B "q") (write_q w)); [exact N|constructor|reflexivity|exact V|]. apply M. exists (B "q"), (write_q w). exact (param_bad _ _ _ P). }
    split; [exact T|]. split; [split; [eexists; exact T|]|].
    + pose proof (proj1 (solid_token n N)) as SN. destruct (so_first _ _ SN) as (b & u & EN & B1). destruct (so_last _ _ (proj1 (solid_token _ (qvalue_token _ V)))) as (k & y & EV & Y).
      rewrite EN. apply (trim_whole b (n ++ B ";q=" ++ k) _ y); [rewrite EN, EV; cbn [List.app]; rewrite <- !app_assoc; reflexivity|exact B1|exact Y].
    + exists n, [B "q=" ++ write_q w], (B ";q=" ++ write_q w). split; [exact N|]. split; [|reflexivity]. apply M. exists (B "q"), (write_q w). exact P.
Qed.
Theorem prefs_written names l : Forall (pref_ok names) l -> PrefSent names l [join_list (map pref_text l)].
Proof.
  intros F. apply field_written. eapply Forall_impl; [|exact F]. intros [n w] O. destruct (pref_member names _ O) as [T K]. pose proof K as [[_ TW] _]. destruct O as (N & _ & L). cbn [fst snd] in *.
  assert (M : PrefMember names (n, w) (pref_text (n, w))).
  { split; [exact TW|]. exists (tc_of (n, w)). split; [exact T|]. split; [exact N|]. split; [reflexivity|]. unfold tc_of, weight_of. cbn [fst snd tc_name tc_weight]. destruct (Nat.eqb_spec w full) as [->|]; reflexivity. }
  split; [exact M|]. split; [exact K|]. exists (n, w). exact M.
Qed.

(** *** Which member speaks of a name

    [key]: names with the same key are the same name.  "*" matches what
    no other member names (§12.4.3). *)
Definition star : bytes := [x2a].
Section Names.
Variable key : bytes -> bytes.
Definition names_it (c n : bytes) : bool := bytes_eqb n star || bytes_eqb (key n) (key c).
Definition over_star (a b : bytes) : bool := bytes_eqb b star && negb (bytes_eqb a star).
Definition NameWeight (l : prefs) (c : bytes) (w : nat) : Prop := Rated (names_it c) over_star l w.
Definition name_weight (l : prefs) (c : bytes) : nat := rate (names_it c) over_star l.
Lemma over_irr a : over_star a a = false.
Proof. unfold over_star. destruct (bytes_eqb a star); reflexivity. Qed.
Lemma over_trans a b c : over_star a b = true -> over_star b c = true -> over_star a c = true.
Proof. unfold over_star. destruct (bytes_eqb a star), (bytes_eqb b star), (bytes_eqb c star); auto. Qed.
Theorem name_weight_ok l c : NameWeight l c (name_weight l c).
Proof. apply rate_ok; [exact over_irr|exact over_trans]. Qed.
(** Named, a thing has the weight of a member that names it, whatever "*"
    says; unnamed, that of "*"; and without "*" it is not acceptable. *)
Theorem named_weight l c w : (exists n v, In (n, v) l /\ n <> star /\ key n = key c) -> NameWeight l c w -> exists n, In (n, w) l /\ n <> star /\ key n = key c.
Proof.
  intros (n & v & I & N & K) [(e & J & M & T)|[Z _]].
  - assert (MN : names_it c n = true) by (unfold names_it; rewrite K, (proj2 (bytes_eqb_eq _ _) eq_refl); apply orb_true_r). specialize (T n v I MN). exists e. split; [exact J|].
    assert (NE : e <> star). { intros ->. unfold over_star in T. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in T. destruct (bytes_eqb n star) eqn:X; [apply bytes_eqb_eq in X; contradiction|discriminate T]. }
    split; [exact NE|]. unfold names_it in M. destruct (bytes_eqb e star) eqn:X; [apply bytes_eqb_eq in X; contradiction|]. apply bytes_eqb_eq. exact M.
  - specialize (Z n v I). unfold names_it in Z. rewrite K, (proj2 (bytes_eqb_eq _ _) eq_refl), orb_true_r in Z. discriminate Z.
Qed.
Theorem unnamed_weight l c w : (forall n v, In (n, v) l -> n <> star -> key n <> key c) -> NameWeight l c w -> In (star, w) l \/ (w = 0 /\ forall v, ~ In (star, v) l).
Proof.
  intros N [(e & J & M & _)|[Z ->]].
  - left. unfold names_it in M. destruct (bytes_eqb e star) eqn:X; [apply bytes_eqb_eq in X; subst e; exact J|]. apply bytes_eqb_eq in M. exfalso. apply (N e w J); [|exact M]. intros ->. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in X. discriminate X.
  - right. split; [reflexivity|]. intros v I. specialize (Z star v I). discriminate Z.
Qed.
(** Each name once, there is one weight. *)
Theorem name_weight_one l c w w' : NoDup (map (fun x => key (fst x)) l) -> NameWeight l c w -> NameWeight l c w' -> w = w'.
Proof.
  intros D [(e & I & M & T)|[N ->]] [(e' & I' & M' & T')|[N' ->]]; [|rewrite (N' e w I) in M; discriminate M|rewrite (N e' w' I') in M'; discriminate M'|reflexivity].
  assert (K : key e = key e').
  { specialize (T e' w' I' M'). specialize (T' e w I M). unfold over_star in T, T'. unfold names_it in M, M'. destruct (bytes_eqb e star) eqn:X, (bytes_eqb e' star) eqn:Y; try discriminate.
    - apply bytes_eqb_eq in X, Y. congruence.
    - apply bytes_eqb_eq in M, M'. congruence. }
  assert (Q : (e, w) = (e', w')). { revert D I I' K. clear. induction l as [|x l IH]; [intros _ []|]. cbn [map]. intros D I I' K. inversion D as [|? ? NI D']; subst. destruct I as [->|I], I' as [->|I']; [reflexivity|..].
    - exfalso. apply NI. cbn [fst]. rewrite K. apply in_map_iff. exists (e', w'). auto.
    - exfalso. apply NI. cbn [fst]. rewrite <- K. apply in_map_iff. exists (e, w). auto.
    - exact (IH D' I I' K). }
  congruence.
Qed.
End Names.
(** The order of the members tells nothing (§12.5.4 warns of it). *)
Theorem rated_order {E} (mt : E -> bool) bt l l' w : (forall x, In x l <-> In x l') -> Rated mt bt l w -> Rated mt bt l' w.
Proof.
  intros Q [(e & I & M & T)|[N ->]].
  - left. exists e. split; [apply Q; exact I|]. split; [exact M|]. intros e' w' I'. apply (T e' w'), Q, I'.
  - right. split; [|reflexivity]. intros e w' I. apply (N e w'), Q, I.
Qed.

(** ** Accept (HF83, §12.5.1)

    A media-range is written as a media type is, with "*" for the subtype
    or for both; so it is a [media].  Its parameters are those before the
    weight; none is named "q", for a recipient takes every "q" for the
    weight, wherever it stands (SHOULD). *)
Definition wild_ok (m : media) : bool := negb (bytes_eqb (m_type m) star) || bytes_eqb (m_sub m) star.
Definition no_q (nv : bytes * bytes) : bool := negb (is_q (fst nv)).
Inductive AcceptMember : media * nat -> bytes -> Prop :=
| AM_plain m w : trim w = w -> MediaText m w -> wild_ok m = true -> forallb no_q (m_params m) = true -> AcceptMember (m, full) w
| AM_weight t s a k v b w : trim w = w -> MediaText (mkMedia t s (a ++ (k, v) :: b)) w -> wild_ok (mkMedia t s []) = true -> forallb no_q (a ++ b) = true -> is_q k = true -> matches qvalue v ->
    AcceptMember (mkMedia t s (a ++ b), read_q v) w.
(** The grammar of the RFC: the weight is last, and its value a token.  A
    sender that puts "q" in another place breaks a SHOULD; one with more
    than three digits, a MUST NOT: that is no member at all. *)
Definition AcceptStrict (x : media * nat) (w : bytes) : Prop :=
  trim w = w /\ wild_ok (fst x) = true /\ forallb no_q (m_params (fst x)) = true /\ exists u, MediaText (fst x) u /\
  ((snd x = full /\ w = u) \/ exists o1 o2 k v, Blank o1 /\ Blank o2 /\ is_q k = true /\ matches qvalue v /\ snd x = read_q v /\ w = u ++ o1 ++ SEMI :: o2 ++ k ++ EQ :: v).
Definition accept_reads (w : bytes) : media * nat :=
  match read_media w with
  | None => (mkMedia [] [] [], 0)
  | Some m => (mkMedia (m_type m) (m_sub m) (filter no_q (m_params m)), match find (fun nv => is_q (fst nv)) (m_params m) with Some nv => read_q (snd nv) | None => full end)
  end.
Lemma filter_all {T} (f : T -> bool) l : forallb f l = true -> filter f l = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. intros H. apply andb_true_iff in H as [-> H]. rewrite (IH H). reflexivity. Qed.
Lemma find_no_q l r : forallb no_q l = true -> find (fun nv => is_q (fst nv)) (l ++ r) = find (fun nv => is_q (fst nv)) r.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [forallb List.app find]. intros H. apply andb_true_iff in H as [H1 H]. apply negb_true_iff in H1. rewrite H1. exact (IH H). Qed.
Theorem accept_member_read x w : AcceptMember x w -> accept_reads w = x.
Proof.
  intros [m u _ M _ N|t s a k v b u _ M _ N Q V]; unfold accept_reads; rewrite (media_read _ _ M); cbn [m_type m_sub m_params].
  - rewrite (filter_all _ _ N). rewrite <- (app_nil_r (m_params m)) at 2. rewrite (find_no_q _ [] N). destruct m; reflexivity.
  - rewrite forallb_app in N. apply andb_true_iff in N as [NA NB]. rewrite (find_no_q a _ NA). cbn [find fst]. rewrite Q. rewrite filter_app. cbn [filter]. unfold no_q at 2. cbn [fst]. rewrite Q. cbn [negb]. rewrite (filter_all _ _ NA), (filter_all _ _ NB). reflexivity.
Qed.
Lemma tail_app_one (E : bytes -> Prop) l u o1 o2 e : Tail SEMI E l u -> Blank o1 -> Blank o2 -> E e -> Tail SEMI E (l ++ [e]) (u ++ o1 ++ SEMI :: o2 ++ e).
Proof.
  intros T B1 B2 H. induction T as [|p1 p2 l w P1 P2 T IH|p1 p2 f l w P1 P2 F T IH].
  - cbn [List.app]. rewrite <- (app_nil_r e) at 2. exact (T_elem SEMI E o1 o2 e [] [] B1 B2 H (T_nil _ _)).
  - replace ((p1 ++ SEMI :: p2 ++ w) ++ o1 ++ SEMI :: o2 ++ e) with (p1 ++ SEMI :: p2 ++ w ++ o1 ++ SEMI :: o2 ++ e) by (repeat (rewrite <- app_assoc; cbn [List.app]); reflexivity). exact (T_empty SEMI E p1 p2 _ _ P1 P2 IH).
  - replace ((p1 ++ SEMI :: p2 ++ f ++ w) ++ o1 ++ SEMI :: o2 ++ e) with (p1 ++ SEMI :: p2 ++ f ++ w ++ o1 ++ SEMI :: o2 ++ e) by (repeat (rewrite <- app_assoc; cbn [List.app]); reflexivity). exact (T_elem SEMI E p1 p2 f _ _ P1 P2 F IH).
Qed.
Lemma q_param k v : is_q k = true -> matches qvalue v -> Param k v (k ++ EQ :: v).
Proof.
  intros Q V. split; [|exists v; split; [left; split; [exact (qvalue_token v V)|reflexivity]|reflexivity]]. unfold is_q in Q. apply bytes_eqb_eq in Q.
  destruct k as [|b [|c k]]; [discriminate Q| |discriminate Q]. injection Q as Q. apply matchb_spec. destruct b; try discriminate Q; vm_compute; reflexivity.
Qed.
Theorem strict_member x w : AcceptStrict x w -> AcceptMember x w.
Proof.
  destruct x as [[t s ps] n]. unfold AcceptStrict. cbn [fst snd m_params]. intros (T & W & N & u & M & [[-> ->]|(o1 & o2 & k & v & B1 & B2 & Q & V & -> & ->)]); [apply AM_plain; assumption|].
  replace ps with (ps ++ []) in N |- * by apply app_nil_r. apply (AM_weight t s ps k v []); [exact T| |exact W|exact N|exact Q|exact V].
  destruct M as (M1 & M2 & p & (qs & F & TL) & ->). cbn [m_type m_sub m_params] in *. split; [exact M1|]. split; [exact M2|]. exists (p ++ o1 ++ SEMI :: o2 ++ k ++ EQ :: v). split; [|cbn [m_type m_sub]; repeat (rewrite <- app_assoc; cbn [List.app]); reflexivity].
  pose proof (q_param k v Q V) as K. exists (qs ++ [k ++ EQ :: v]). split; [apply Forall2_app; [exact F|constructor; [exact K|constructor]]|]. apply tail_app_one; [exact TL|exact B1|exact B2|exists k, v; exact K].
Qed.
Lemma accept_solid x w : AcceptMember x w -> Solid COMMA w.
Proof.
  assert (G : forall m w, trim w = w -> MediaText m w -> Solid COMMA w).
  { intros m v T (N1 & N2 & u & (qs & _ & TL) & ->). apply solid_member; [exact N1| |exact T]. change (SLASH :: m_sub m ++ u) with ([SLASH] ++ m_sub m ++ u). apply whole_app; [apply whole_plain; [reflexivity|]; constructor; [split; reflexivity|constructor]|].
    apply whole_app; [exact (so_whole _ _ (proj1 (solid_token _ N2)))|]. refine (tail_whole _ _ _ _ TL). intros e (n & v & P). apply param_whole. exists n, v. exact (param_bad _ _ _ P). }
  intros [m u T M _ _|t s a k v b u T M _ _ _ _]; exact (G _ _ T M).
Qed.
Definition AcceptField : list (media * nat) -> list bytes -> Prop := ListField AcceptMember.
Definition AcceptSent (lv : level) (l : list (media * nat)) (vs : list bytes) : Prop :=
  AcceptField l vs /\ SentLines (fun w => (exists x, AcceptMember x w) /\ (lv = Should -> exists x, AcceptStrict x w)) vs.
Definition read_accept (vs : list bytes) : list (media * nat) := map accept_reads (list_elems vs).
Theorem accept_read l vs : AcceptField l vs -> read_accept vs = l.
Proof. apply field_reads; [exact accept_solid|exact accept_member_read]. Qed.
Corollary accept_one l l' vs : AcceptField l vs -> AcceptField l' vs -> l = l'.
Proof. intros H H'. apply accept_read in H, H'. congruence. Qed.
Definition range_ok (x : media * nat) : Prop := media_ok (fst x) /\ wild_ok (fst x) = true /\ forallb no_q (m_params (fst x)) = true /\ snd x <= full.
Definition range_text (x : media * nat) : bytes := media_text (fst x) ++ if snd x =? full then [] else B ";q=" ++ write_q (snd x).
Theorem accept_written l : Forall range_ok l -> AcceptSent Should l [join_list (map range_text l)].
Proof.
  intros F. apply field_written. eapply Forall_impl; [|exact F]. intros [m n] (O & W & N & L). cbn [fst snd] in *. pose proof (fit_media m O) as (_ & (a & r & E & A) & (y & z & E' & Z)). unfold range_text. cbn [fst snd].
  assert (K : AcceptStrict (m, n) (media_text m ++ if n =? full then [] else B ";q=" ++ write_q n)).
  { destruct (Nat.eqb_spec n full) as [->|NE].
    - rewrite app_nil_r. split; [rewrite E in E' |- *; exact (trim_whole a y r z E' A Z)|]. split; [exact W|]. split; [exact N|]. exists (media_text m). split; [exact (media_written m O)|]. left. split; reflexivity.
    - destruct (weight_written n L) as [V R]. split.
      + destruct (so_last _ _ (proj1 (solid_token _ (qvalue_token _ V)))) as (k & c & EV & C). rewrite E. cbn [List.app]. apply (trim_whole a (a :: r ++ B ";q=" ++ k) _ c); [rewrite EV; cbn [List.app]; repeat (rewrite <- app_assoc; cbn [List.app]); reflexivity|exact A|exact C].
      + split; [exact W|]. split; [exact N|]. exists (media_text m). split; [exact (media_written m O)|]. right. exists [], [], (B "q"), (write_q n). split; [constructor|]. split; [constructor|]. split; [reflexivity|]. split; [exact V|]. split; [symmetry; exact R|reflexivity]. }
  split; [exact (strict_member _ _ K)|]. split; [exists (m, n); exact (strict_member _ _ K)|]. intros _. exists (m, n). exact K.
Qed.
Lemma media_by w m : matchb HFClient.media_type w = true -> read_media w = Some m -> MediaText m w.
Proof. intros M R. apply matchb_spec in M. apply media_type_is in M as (k & K). rewrite (media_read k w K) in R. injection R as <-. exact K. Qed.
Lemma member_shape x w : AcceptMember x w -> exists m, read_media w = Some m /\ wild_ok m = true /\ forall k v, In (k, v) (m_params m) -> is_q k = true -> matches qvalue v.
Proof.
  assert (G : forall l k v, forallb no_q l = true -> In (k, v) l -> is_q k = true -> False).
  { intros l k v F I Q. rewrite forallb_forall in F. specialize (F _ I). unfold no_q in F. cbn [fst] in F. rewrite Q in F. discriminate F. }
  intros [m u _ M W N|t s a k v b u _ M W N Q V].
  - exists m. split; [exact (media_read _ _ M)|]. split; [exact W|]. intros k v I Q. destruct (G _ k v N I Q).
  - eexists. split; [exact (media_read _ _ M)|]. split; [exact W|]. cbn [m_params]. intros k' v' I Q'. apply in_app_iff in I as [I|[I|I]]; [destruct (G _ k' v' N (in_or_app _ _ _ (or_introl I)) Q')|injection I as <- <-; exact V|destruct (G _ k' v' N (in_or_app _ _ _ (or_intror I)) Q')].
Qed.
(** "q" in the middle, in quotes, in the other case: read all the same;
    and what is no member. *)
Example accept_texts : let h ps := mkMedia (B "text") (B "html") ps in
  read_accept [B "text/html;q=0.5;level=1, text/html ; level=1 ;Q=""0.5"""; B " , */*;q=0.1"] = [(h [(B "level", B "1")], 500); (h [(B "level", B "1")], 500); (mkMedia star star [], 100)] /\
  AcceptMember (h [(B "level", B "1")], 500) (B "text/html;q=0.5;level=1") /\ (forall x, ~ AcceptMember x (B "*/html")) /\ forall x, ~ AcceptMember x (B "a/b;q=0.1234").
Proof.
  split; [vm_compute; reflexivity|]. split; [|split].
  - apply (AM_weight (B "text") (B "html") [] (B "q") (B "0.5") [(B "level", B "1")]); [vm_compute; reflexivity|apply media_by; vm_compute; reflexivity|reflexivity|reflexivity|reflexivity|apply matchb_spec; vm_compute; reflexivity].
  - intros x H. destruct (member_shape _ _ H) as (m & R & W & _). vm_compute in R. injection R as <-. discriminate W.
  - intros x H. destruct (member_shape _ _ H) as (m & R & _ & V). vm_compute in R. injection R as <-. specialize (V (B "q") (B "0.1234") (or_introl eq_refl) eq_refl). apply matchb_spec in V. vm_compute in V. discriminate V.
Qed.

(** *** Ranges (HF84) *)
Definition eql (a b : list bytes) : bool := if list_eq_dec (list_eq_dec Byte.byte_eq_dec) a b then true else false.
Lemma eql_iff a b : eql a b = true <-> a = b.
Proof. unfold eql. destruct (list_eq_dec (list_eq_dec Byte.byte_eq_dec) a b); split; congruence. Qed.
Definition pnames (r : media) : list bytes := map (fun nv => lower (fst nv)) (m_params r).
(** [ci]: as in [HFMedia.SameMedia].  A range with parameters is for the
    types that have them, with these values, and maybe more (HF-Q47). *)
Definition InRange (ci : bytes -> bool) (r m : media) : Prop :=
  (m_type r = star \/ lower (m_type r) = lower (m_type m)) /\ (m_sub r = star \/ lower (m_sub r) = lower (m_sub m)) /\
  forall n, In n (pnames r) -> map (pnorm_by ci n) (pvals n (m_params r)) = map (pnorm_by ci n) (pvals n (m_params m)).
Definition in_range (ci : bytes -> bool) (m r : media) : bool :=
  (bytes_eqb (m_type r) star || bytes_eqb (lower (m_type r)) (lower (m_type m))) && (bytes_eqb (m_sub r) star || bytes_eqb (lower (m_sub r)) (lower (m_sub m))) &&
  forallb (fun n => eql (map (pnorm_by ci n) (pvals n (m_params r))) (map (pnorm_by ci n) (pvals n (m_params m)))) (pnames r).
Theorem in_range_iff ci r m : in_range ci m r = true <-> InRange ci r m.
Proof.
  unfold in_range, InRange. rewrite !andb_true_iff, !orb_true_iff, !bytes_eqb_eq, forallb_forall. split.
  - intros [[A B0] C]. split; [exact A|]. split; [exact B0|]. intros n I. apply eql_iff. exact (C n I).
  - intros (A & B0 & C). split; [split; [exact A|exact B0]|]. intros n I. apply eql_iff. exact (C n I).
Qed.
(** A type is in the range it writes itself, however it is written; and
    ranges do not tell apart two types that are the same. *)
Theorem same_in_range ci m k : SameMedia ci m k -> InRange ci m k.
Proof. intros (A & B0 & C). split; [right; exact A|]. split; [right; exact B0|]. intros n _. apply C. Qed.
Theorem range_same_media ci r m k : SameMedia ci m k -> in_range ci m r = in_range ci k r.
Proof.
  intros (A & B0 & C). unfold in_range. rewrite A, B0. f_equal. induction (pnames r) as [|n l IH]; [reflexivity|]. cbn [forallb]. rewrite (C n), IH. reflexivity.
Qed.
(** The more specific: a subtype before "type/*", that before "*/*"; and
    of two alike, the one with all the parameters of the other and more.
    Two ranges with different parameters are not ordered (HF-Q48). *)
Definition breadth (r : media) : nat := if bytes_eqb (m_type r) star then 2 else if bytes_eqb (m_sub r) star then 1 else 0.
Definition inclb (a b : list bytes) : bool := forallb (fun n => mem n b) a.
Definition narrower (a b : media) : bool := (breadth a <? breadth b) || ((breadth a =? breadth b) && inclb (pnames b) (pnames a) && negb (inclb (pnames a) (pnames b))).
Lemma mem_iff n l : mem n l = true <-> In n l.
Proof. unfold mem. rewrite existsb_exists. split; [intros (x & I & E); apply bytes_eqb_eq in E; subst; exact I|intros I; exists n; split; [exact I|apply bytes_eqb_eq; reflexivity]]. Qed.
Lemma inclb_iff a b : inclb a b = true <-> incl a b.
Proof. unfold inclb. rewrite forallb_forall. split; intros H n I; [apply mem_iff, H, I|apply mem_iff, H, I]. Qed.
Lemma narrower_irr a : narrower a a = false.
Proof. unfold narrower. rewrite Nat.ltb_irrefl. destruct (inclb (pnames a) (pnames a)); rewrite ?andb_false_r; reflexivity. Qed.
Lemma narrower_trans a b c : narrower a b = true -> narrower b c = true -> narrower a c = true.
Proof.
  unfold narrower. rewrite !orb_true_iff, !andb_true_iff, !negb_true_iff, !Nat.ltb_lt, !Nat.eqb_eq. intros [H|[[H I] J]] [K|[[K L] M]]; try (left; lia). right.
  apply inclb_iff in I, L. split; [split; [lia|apply inclb_iff; intros n X; apply I, L, X]|]. apply not_true_iff_false. intros X. apply inclb_iff in X. apply not_true_iff_false in M. apply M. apply inclb_iff. intros n Y. apply X, I, Y.
Qed.
Definition TypeWeight (ci : bytes -> bool) (l : list (media * nat)) (m : media) (w : nat) : Prop := Rated (in_range ci m) narrower l w.
Definition type_weight (ci : bytes -> bool) (l : list (media * nat)) (m : media) : nat := rate (in_range ci m) narrower l.
Theorem type_weight_ok ci l m : TypeWeight ci l m (type_weight ci l m).
Proof. apply rate_ok; [exact narrower_irr|exact narrower_trans]. Qed.
Theorem type_weight_same ci l m k w : SameMedia ci m k -> TypeWeight ci l m w -> TypeWeight ci l k w.
Proof.
  intros SM. unfold TypeWeight, Rated, Top. pose proof (fun r => range_same_media ci r m k SM) as Q. intros [(e & I & M & T)|[N Z]].
  - left. exists e. split; [exact I|]. split; [rewrite <- Q; exact M|]. intros e' w' I' M'. rewrite <- Q in M'. exact (T e' w' I' M').
  - right. split; [|exact Z]. intros e w' I. rewrite <- Q. exact (N e w' I).
Qed.
(** The table of §12.5.1.  Its last line, 0.7 for "text/html;level=3", is
    left over from an older list: of the ranges here only "text/*" and
    "*/*" match that type, and the rule of the RFC gives 0.3 (HF-Q46). *)
Definition rfc_accept : list bytes := [B "text/*;q=0.3, text/plain;q=0.7, text/plain;format=flowed,	text/plain;format=fixed;q=0.4, */*;q=0.5"].
Definition weight_in (h : list bytes) (t : bytes) : option nat := option_map (type_weight std_ci (read_accept h)) (read_media t).
Example rfc_table : map (weight_in rfc_accept) [B "text/plain;format=flowed"; B "text/plain"; B "text/html"; B "image/jpeg"; B "text/plain;format=fixed"; B "text/html;level=3"] =
  [Some 1000; Some 700; Some 300; Some 500; Some 400; Some 300].
Proof. vm_compute. reflexivity. Qed.
(** The four in their order, the other two examples, and a range with
    parameters for a type that has more. *)
Example rfc_precedence : let r w := match read_media w with Some m => m | None => mkMedia [] [] [] end in
  narrower (r (B "text/plain;format=flowed")) (r (B "text/plain")) = true /\ narrower (r (B "text/plain")) (r (B "text/*")) = true /\ narrower (r (B "text/*")) (r (B "*/*")) = true /\
  map (weight_in [B "audio/*; q=0.2, audio/basic"]) [B "audio/basic"; B "audio/ogg"; B "text/html"] = [Some 1000; Some 200; Some 0] /\
  map (weight_in [B "text/plain; q=0.5, text/html,"; B "text/x-dvi; q=0.8, text/x-c"]) [B "text/html"; B "text/x-c"; B "text/x-dvi"; B "text/plain"] = [Some 1000; Some 1000; Some 800; Some 500] /\
  map (weight_in [B "text/html;level=1;q=0.4, text/*;q=0"]) [B "Text/HTML;charset=utf-8;Level=1"; B "text/html;level=2"] = [Some 400; Some 0].
Proof. vm_compute. repeat split. Qed.
(** Two ranges with different parameters: either weight is the weight. *)
Theorem precedence_open : let m := mkMedia (B "a") (B "b") [(B "x", B "1"); (B "y", B "2")] in let r nv := mkMedia (B "a") (B "b") [nv] in
  let l := [(r (B "x", B "1"), 300); (r (B "y", B "2"), 800)] in forall w, TypeWeight std_ci l m w <-> w = 300 \/ w = 800.
Proof. intros m r l w. unfold TypeWeight. rewrite rated_iff. replace (ratings (in_range std_ci m) narrower l) with [300; 800] by (vm_compute; reflexivity). cbn. intuition. Qed.
(** ** Accept-Charset (HF85, §12.5.2)

    Of a representation without a charset the field says nothing.  It is
    deprecated: servers still read it, a user agent need not send it. *)
Definition CharsetField : prefs -> list bytes -> Prop := PrefField (matches token).
Definition CharsetWeight (l : prefs) (c : bytes) (w : nat) : Prop := NameWeight lower l c w.
Example rfc_charsets : map (name_weight lower (read_prefs [B "iso-8859-5, unicode-1-1;q=0.8"])) [B "ISO-8859-5"; B "unicode-1-1"; B "utf-8"] = [1000; 800; 0] /\
  map (name_weight lower (read_prefs [B "*;q=0.1, utf-8"])) [B "UTF-8"; B "koi8-r"] = [1000; 100].
Proof. split; vm_compute; reflexivity. Qed.

(** ** Accept-Encoding (HF86, §12.5.3)

    The names are read as those of Content-Encoding ([HFRepr.codings]):
    "x-gzip" is gzip. *)
Definition ckey : bytes -> bytes := coding_name Should.
Definition s_identity : bytes := B "identity".
Definition is_identity (c : bytes) : bool := bytes_eqb (ckey c) s_identity.
Definition EncodingField : prefs -> list bytes -> Prop := PrefField (matches token).
(** The weight of one coding.  None: acceptable, and the RFC gives no
    number; so it is for no coding at all, if neither "identity" nor "*"
    is there. *)
Definition mentioned (l : prefs) (c : bytes) : bool := existsb (fun x => names_it ckey c (fst x)) l.
Definition CodingWeight (l : prefs) (c : bytes) (o : option nat) : Prop :=
  if is_identity c && negb (mentioned l c) then o = None else exists w, o = Some w /\ NameWeight ckey l c w.
Definition coding_weight (l : prefs) (c : bytes) : option nat := if is_identity c && negb (mentioned l c) then None else Some (name_weight ckey l c).
Theorem coding_weight_ok l c : CodingWeight l c (coding_weight l c).
Proof. unfold CodingWeight, coding_weight. destruct (_ && _); [reflexivity|]. exists (name_weight ckey l c). split; [reflexivity|apply name_weight_ok]. Qed.
(** Of a representation with the codings [cs].  With several, all have to
    be acceptable; what weight they have together the RFC does not say:
    here, one of theirs (HF-Q49).  "identity" in the list is none. *)
Definition real (cs : list bytes) : list bytes := filter (fun c => negb (is_identity c)) cs.
Definition CodingsWeight (l : prefs) (cs : list bytes) (o : option nat) : Prop :=
  match real cs with
  | [] => CodingWeight l s_identity o
  | c :: r => exists ws w, Forall2 (NameWeight ckey l) (c :: r) ws /\ o = Some w /\ In w ws /\ (In 0 ws -> w = 0)
  end.
Definition least (ws : list nat) : nat := fold_right Nat.min (hd 0 ws) ws.
Definition codings_weight (l : prefs) (cs : list bytes) : option nat := match real cs with [] => coding_weight l s_identity | r => Some (least (map (name_weight ckey l) r)) end.
Lemma least_le ws : forall w, In w ws -> least ws <= w.
Proof. unfold least. generalize (hd 0 ws). intros h. induction ws as [|x ws IH]; [intros w []|]. cbn. intros w [->|I]; [lia|]. specialize (IH w I). lia. Qed.
Lemma least_in ws : ws <> [] -> In (least ws) ws.
Proof.
  intros N. assert (G : forall h l, fold_right Nat.min h l = h \/ In (fold_right Nat.min h l) l).
  { intros h l. induction l as [|x l IH]; [left; reflexivity|]. cbn. destruct (Nat.min_spec x (fold_right Nat.min h l)) as [[_ ->]|[_ ->]]; [right; left; reflexivity|]. destruct IH as [IH|IH]; [left; exact IH|right; right; exact IH]. }
  destruct ws as [|x ws]; [contradiction|]. destruct (G x (x :: ws)) as [E|I]; [unfold least; cbn [hd]; rewrite E; left; reflexivity|exact I].
Qed.
Theorem codings_weight_ok l cs : CodingsWeight l cs (codings_weight l cs).
Proof.
  unfold CodingsWeight, codings_weight. destruct (real cs) as [|c r]; [apply coding_weight_ok|]. set (ws := map (name_weight ckey l) (c :: r)). exists ws, (least ws). split; [|split; [reflexivity|split]].
  - subst ws. induction (c :: r) as [|x k IH]; constructor; [apply name_weight_ok|exact IH].
  - apply least_in. discriminate.
  - intros I. apply least_le in I. lia.
Qed.
(** The rules of the RFC.  No coding: excluded by "identity;q=0", or by
    "*;q=0" if there is no entry for "identity"; else acceptable. *)
Theorem identity_excluded l o : CodingsWeight l [] o -> o = Some 0 -> In 0 (map snd (filter (fun x => is_identity (fst x)) l)) \/ (In (star, 0) l /\ forall n v, In (n, v) l -> is_identity n = false).
Proof.
  unfold CodingsWeight, CodingWeight. cbn [real filter]. destruct (is_identity s_identity && negb (mentioned l s_identity)) eqn:X; [intros -> E; discriminate E|]. intros (w & -> & H) E. injection E as ->.
  assert (NS : forall n, is_identity n = true -> n <> star) by (intros n I ->; discriminate I).
  destruct (existsb (fun x => is_identity (fst x)) l) eqn:Y.
  - left. apply existsb_exists in Y as ([n v] & I & Y). cbn [fst] in Y. destruct (named_weight ckey l s_identity 0) as (n' & I' & _ & K); [exists n, v; split; [exact I|split; [exact (NS n Y)|apply bytes_eqb_eq; exact Y]]|exact H|].
    apply in_map_iff. exists (n', 0). split; [reflexivity|]. apply filter_In. split; [exact I'|]. apply bytes_eqb_eq. exact K.
  - assert (Z : forall n v, In (n, v) l -> is_identity n = false). { intros n v I. destruct (is_identity n) eqn:J; [|reflexivity]. rewrite <- Y. symmetry. apply existsb_exists. exists (n, v). auto. }
    right. split; [|exact Z]. destruct (unnamed_weight ckey l s_identity 0) as [I|[_ N]]; [|exact H|exact I|].
    + intros n v I _ K. specialize (Z n v I). unfold is_identity in Z. rewrite K in Z. discriminate Z.
    + exfalso. cbn [negb] in X. change (is_identity s_identity) with true in X. cbn [andb] in X. apply negb_false_iff in X. unfold mentioned in X. apply existsb_exists in X as ([n v] & I & X). cbn [fst] in X. unfold names_it in X. apply orb_true_iff in X as [X|X].
      * apply bytes_eqb_eq in X. subst n. exact (N v I).
      * specialize (Z n v I). unfold is_identity in Z. change (ckey s_identity) with s_identity in X. congruence.
Qed.
(** An empty value: no coding is wanted.  Every other one is refused. *)
Theorem empty_wants_none cs o : CodingsWeight [] cs o -> (o = None <-> real cs = []) /\ (real cs <> [] -> o = Some 0).
Proof.
  unfold CodingsWeight. destruct (real cs) as [|c r]; [cbn; intros ->; split; [split; reflexivity|intros X; contradiction]|]. intros (ws & w & F & -> & I & _).
  assert (Z : w = 0). { clear - F I. induction F as [|x y l k H _ IH]; [destruct I|]. destruct I as [->|I]; [|exact (IH I)]. destruct H as [(e & [] & _)|[_ ->]]. reflexivity. }
  split; [split; discriminate|]. intros _. rewrite Z. reflexivity.
Qed.
(** The five examples: compress, gzip, br, no coding. *)
Example rfc_codings : map (fun h => map (codings_weight (read_prefs [h])) [[B "compress"]; [B "GZIP"]; [B "br"]; []; [B "gzip"; B "br"]])
    [B "compress, gzip"; B ""; B "*"; B "compress;q=0.5, gzip;q=1.0"; B "gzip;q=1.0, identity; q=0.5, *;q=0"; B "x-gzip;q=0.3,*;q=0"] =
  [[Some 1000; Some 1000; Some 0; None; Some 0]; [Some 0; Some 0; Some 0; None; Some 0]; [Some 1000; Some 1000; Some 1000; Some 1000; Some 1000];
   [Some 500; Some 1000; Some 0; None; Some 0]; [Some 0; Some 1000; Some 0; Some 500; Some 0]; [Some 0; Some 300; Some 0; Some 0; Some 0]].
Proof. vm_compute. reflexivity. Qed.

(** ** Accept-Language (HF87, §12.5.4)

      language-range = ( 1*8ALPHA *( "-" 1*8alphanum ) ) / "*"   (RFC 4647 §2.1)

    How a range matches a tag, RFC 9110 leaves to the server: RFC 4647
    has several schemes.  A scheme is a parameter; [better] tells which
    of two matching ranges counts. *)
Definition language_range : rule := RAlt (RSeq (between 1 8 ALPHA) (RStar (hy (between 1 8 alphanum)))) (RChar x2a).
Definition LanguageField : prefs -> list bytes -> Prop := PrefField (matches language_range).
Record scheme_of_ranges := mkRanges { rs_match : bytes -> bytes -> bool; rs_better : bytes -> bytes -> bool }.   (* range, tag *)
Definition RangesOk (R : scheme_of_ranges) : Prop := (forall a, rs_better R a a = false) /\ forall a b c, rs_better R a b = true -> rs_better R b c = true -> rs_better R a c = true.
Definition LanguageWeight (R : scheme_of_ranges) (l : prefs) (t : bytes) (w : nat) : Prop := Rated (fun r => rs_match R r t) (rs_better R) l w.
(** For several audiences ([HFRepr.Audience]) it is enough that one of
    the languages is acceptable; for everyone, there is nothing to say
    against it. *)
Definition LanguagesWeight (R : scheme_of_ranges) (l : prefs) (ts : list bytes) (o : option nat) : Prop :=
  match ts with
  | [] => o = None
  | _ => exists ws w, Forall2 (LanguageWeight R l) ts ws /\ o = Some w /\ In w ws /\ (w = 0 -> Forall (fun v => v = 0) ws)
  end.
Definition language_weight (R : scheme_of_ranges) (l : prefs) (t : bytes) : nat := rate (fun r => rs_match R r t) (rs_better R) l.
Definition languages_weight (R : scheme_of_ranges) (l : prefs) (ts : list bytes) : option nat := match ts with [] => None | _ => Some (list_max (map (language_weight R l) ts)) end.
Lemma max_in ws : ws <> [] -> In (list_max ws) ws.
Proof.
  induction ws as [|x ws IH]; [contradiction|]. intros _. destruct ws as [|y ws]; [left; cbn; lia|]. specialize (IH ltac:(discriminate)). change (list_max (x :: y :: ws)) with (Nat.max x (list_max (y :: ws))). destruct (Nat.max_spec x (list_max (y :: ws))) as [[_ E]|[_ E]]; rewrite E; [right; exact IH|left; reflexivity].
Qed.
Theorem languages_weight_ok R l ts : RangesOk R -> LanguagesWeight R l ts (languages_weight R l ts).
Proof.
  intros [I T]. unfold LanguagesWeight, languages_weight. destruct ts as [|t r]; [reflexivity|]. set (ws := map (language_weight R l) (t :: r)). exists ws, (list_max ws). split; [|split; [reflexivity|split]].
  - subst ws. induction (t :: r) as [|x k IH]; constructor; [apply rate_ok; assumption|exact IH].
  - apply max_in. discriminate.
  - intros Z. apply Forall_forall. intros v J. assert (L : list_max ws <= 0) by lia. apply list_max_le in L. rewrite Forall_forall in L. specialize (L v J). lia.
Qed.
(** Basic filtering (RFC 4647 §3.3.1), the one HTTP always had: the range
    is the tag, or the beginning of it before a "-".  Of several, the
    longest counts, as it did in RFC 2616. *)
Definition starts (r t : bytes) : bool := bytes_eqb (lower r) (lower t) || (bytes_eqb (lower r ++ [x2d]) (firstn (S (length r)) (lower t))).
Definition basic : scheme_of_ranges :=
  mkRanges (fun r t => bytes_eqb r star || starts r t) (fun a b => over_star a b || (negb (bytes_eqb a star) && negb (bytes_eqb b star) && (length b <? length a))).
(** Lookup (§3.4) goes the other way: the range is cut down until there
    is a tag for it.  "zh-Hant-CN" finds "zh-Hant". *)
Definition lookup : scheme_of_ranges := mkRanges (fun r t => bytes_eqb r star || starts t r) (rs_better basic).
Lemma better_ok : (forall a, rs_better basic a a = false) /\ forall a b c, rs_better basic a b = true -> rs_better basic b c = true -> rs_better basic a c = true.
Proof.
  unfold basic; cbn [rs_better]. split; [intros a; rewrite over_irr, Nat.ltb_irrefl, andb_false_r; reflexivity|]. intros a b c. unfold over_star. destruct (bytes_eqb a star), (bytes_eqb b star), (bytes_eqb c star); cbn [negb andb orb]; auto; try discriminate. rewrite !Nat.ltb_lt. lia.
Qed.
Theorem schemes_ok : RangesOk basic /\ RangesOk lookup.
Proof. split; exact better_ok. Qed.
Example rfc_languages : map (language_weight basic (read_prefs [B "da, en-gb;q=0.8, en;q=0.7"])) [B "da"; B "en-GB"; B "en-US"; B "en"; B "eng"; B "fr"] = [1000; 800; 700; 700; 0; 0] /\
  map (language_weight basic (read_prefs [B "zh-Hant-CN, *;q=0.1"])) [B "zh-Hant"; B "zh-hant-cn-x-a"] = [100; 1000] /\
  map (language_weight lookup (read_prefs [B "zh-Hant-CN, *;q=0.1"])) [B "zh-Hant"; B "fr"] = [1000; 100] /\
  languages_weight basic (read_prefs [B "en"]) [B "mi"; B "en"] = Some 1000.
Proof. repeat split; vm_compute; reflexivity. Qed.
(** A user agent that gives its user no say in it MUST NOT send the
    field. *)
Definition LanguageAsked (control : bool) (fs : list field) : Prop := control = false -> field_values (B "accept-language") fs = [].
