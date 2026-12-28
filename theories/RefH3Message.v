(** Decision procedures for the final HTTP/3 message entries: what they
    let through satisfies them, and what they refuse is malformed. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire
  HFQpackDecode HFQpackBridge HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Transport HFH3Audit.
From FvHttp Require RefH2Message.
Import ListNotations String.StringSyntax.

Definition nohop : bytes -> Prop := fun _ => False.
Definition noweb : nonweb := fun _ _ _ _ _ => False.
Definition nopush : nat -> list field -> Prop := fun _ _ => False.
Local Abbreviation among := RefH2Message.among.

(** ** Field sections *)
Definition steady (f : field) := bytes_eqb (lower (fst f)) (fst f).
Definition control_ok p (f : field) :=
  pseudo (fst f) && steady f &&
  match p with
  | RequestHead => existsb (bytes_eqb (fst f)) [method_name; scheme_name; path_name; authority_name]
  | ResponseHead => bytes_eqb (fst f) status_name
  | Trailer => false end.
Definition ordinary_ok p (f : field) :=
  let '(n,v) := f in
  negb (pseudo n) && steady f && matchb field_name n && matchb field_value v && negb (existsb (bytes_eqb n) fixed_hop) &&
  (negb (bytes_eqb n te_name) ||
    (match p with RequestHead => true | _ => false end && forallb (fun t => bytes_eqb (lower t) (HFUri.B "trailers")) (list_elems [v]))).
Fixpoint layout_ok p (fs : list field) :=
  match fs with
  | [] => true
  | f :: l => if control_ok p f then layout_ok p l else forallb (ordinary_ok p) fs end.
Lemma control_right p f : control_ok p f = true -> control_line unextended p f.
Proof.
  unfold control_ok, control_line, steady. rewrite !andb_true_iff, bytes_eqb_eq. intros [[P L] A].
  split; [exact P|]. split; [exact L|]. destruct p; [split; [discriminate|left]|split; [discriminate|left]|discriminate].
  - now apply among.
  - now apply bytes_eqb_eq.
Qed.
Lemma ordinary_right p f : ordinary_ok p f = true -> ordinary_line nohop p f.
Proof.
  destruct f as [n v]. unfold ordinary_ok, ordinary_line, steady. cbn [fst snd]. rewrite !andb_true_iff, bytes_eqb_eq.
  intros [[[[[P L] N] V] H] T]. split; [now apply negb_true_iff|]. split; [exact L|]. split; [now apply matchb_spec|].
  split; [now apply matchb_spec|]. split; [now apply RefH2Message.not_among|]. split; [intros []|].
  intros E. apply orb_true_iff in T as [T|T].
  - apply negb_true_iff in T. rewrite (proj2 (bytes_eqb_eq _ _) E) in T. discriminate.
  - apply andb_true_iff in T as [Q T]. split; [now destruct p|]. apply Forall_forall. intros x I.
    rewrite forallb_forall in T. now apply bytes_eqb_eq, T.
Qed.
Lemma layout_right p fs : layout_ok p fs = true -> layout unextended nohop p fs.
Proof.
  induction fs as [|f l IH]; cbn [layout_ok]; [intros _; exists [],[]; repeat split; constructor|].
  destruct (control_ok p f) eqn:C.
  - intros H. destruct (IH H) as (cs & rs & -> & A & R). exists (f :: cs), rs. split; [reflexivity|].
    split; [constructor; [now apply control_right|exact A]|exact R].
  - intros H. exists [], (f :: l). split; [reflexivity|]. split; [constructor|]. apply Forall_forall. intros g I.
    rewrite forallb_forall in H. now apply ordinary_right, H.
Qed.

Definition at_most (vs : list bytes) : option (option bytes) :=
  match vs with [] => Some None | [v] => Some (Some v) | _ => None end.
Lemma at_most_ok vs a : at_most vs = Some a -> optional_value vs a.
Proof. destruct vs as [|v [|]]; try discriminate; intros [= <-]; reflexivity. Qed.
Definition syntax_ok (a : option bytes) := match a with None => true | Some v => matchb web_authority v end.
Lemma syntax_right a : syntax_ok a = true -> syntax a.
Proof. destruct a; [apply matchb_spec|intros _; exact I]. Qed.
Definition present (a : option bytes) := match a with Some (_ :: _) => true | _ => false end.
Definition blank_free (a : option bytes) := match a with Some [] => false | _ => true end.
Definition asks m fs :=
  negb (bytes_eqb m s_CONNECT) && matchb method_r m &&
  match field_values method_name fs, field_values scheme_name fs, field_values path_name fs with
  | [n],[s],[p] => bytes_eqb n m && matchb scheme_r s && (bytes_eqb (lower s) s_http || bytes_eqb (lower s) s_https) && web_pathb m p
  | _,_,_ => false end &&
  match at_most (field_values authority_name fs), at_most (field_values s_host fs) with
  | Some a, Some h => syntax_ok a && syntax_ok h && (present a || present h) && blank_free a && blank_free h &&
      match a,h with Some x, Some y => bytes_eqb x y | _,_ => true end
  | _,_ => false end.
Lemma asks_ok m fs : asks m fs = true -> m <> s_CONNECT /\ request_control noweb fs m.
Proof.
  unfold asks. rewrite !andb_true_iff. intros [[[N M] P] A].
  assert (C : m <> s_CONNECT) by (intros ->; discriminate). split; [exact C|].
  destruct (field_values method_name fs) as [|n [|]] eqn:E1; try discriminate.
  destruct (field_values scheme_name fs) as [|s [|]] eqn:E2; try discriminate.
  destruct (field_values path_name fs) as [|p [|]] eqn:E3; try discriminate.
  rewrite !andb_true_iff in P. destruct P as [[[P1 P2] P3] P4]. apply bytes_eqb_eq in P1. subst n.
  destruct (at_most (field_values authority_name fs)) as [a|] eqn:A1; [|discriminate].
  destruct (at_most (field_values s_host fs)) as [h|] eqn:A2; [|discriminate].
  rewrite !andb_true_iff in A. destruct A as [[[[[S1 S2] R] B1] B2] G].
  unfold request_control. rewrite E1, E2, E3. split; [reflexivity|]. right. exists s,p,a,h. repeat (split; [first [reflexivity|now apply at_most_ok]|]).
  split; [exact C|]. split; [now apply matchb_spec|]. split; [now apply matchb_spec|]. left.
  split. { apply orb_true_iff in P3 as [W|W]; apply bytes_eqb_eq in W; [now left|now right]. }
  split; [now apply path_exact|]. split; [now apply syntax_right|]. split; [now apply syntax_right|].
  split; [|split; [|split]].
  - apply orb_true_iff in R as [R|R]; [left|right]; intros ->; discriminate.
  - intros ->. discriminate.
  - intros ->. discriminate.
  - destruct a, h; cbn; auto. now apply bytes_eqb_eq.
Qed.
Definition replies fs :=
  match field_values status_name fs with
  | [v] => if matchb status_code v && (200 <=? decimal_value v) && (decimal_value v <? 600) then Some (decimal_value v) else None
  | _ => None end.
Lemma replies_ok fs st : replies fs = Some st -> response_control fs st /\ 200 <= st.
Proof.
  unfold replies. destruct (field_values _ _) as [|v [|]] eqn:E; try discriminate. destruct (_ && _) eqn:C; [|discriminate].
  rewrite !andb_true_iff in C. destruct C as [[A B0] D]. apply Nat.leb_le in B0. apply Nat.ltb_lt in D. intros [= <-].
  split; [|exact B0]. exists v. rewrite E. repeat split; try lia. now apply matchb_spec.
Qed.

(** ** Messages *)
Definition size_ok fs pieces :=
  match field_values s_content_length fs with
  | [] => true
  | vs => match cl_elems vs with
          | [] => false
          | v :: l => forallb (fun e => matchb content_length e && (decimal_value e =? data_octets pieces)) (v :: l) end
  end.
Lemma size_right fs pieces : size_ok fs pieces = true -> length_ok fs pieces.
Proof.
  unfold size_ok, length_ok. destruct (field_values _ _) as [|v0 vs]; [now left|]. intros H. right.
  unfold declared. destruct (cl_elems (v0 :: vs)) as [|v l]; [discriminate|]. split; [discriminate|].
  apply Forall_forall. intros x I. rewrite forallb_forall in H. specialize (H _ I). apply andb_true_iff in H as [A B0].
  split; [now apply matchb_spec|now apply Nat.eqb_eq].
Qed.
Definition tail_ok (tr : option (list field)) := match tr with None => true | Some fs => layout_ok Trailer fs end.
Lemma tail_right tr : tail_ok tr = true -> trailers unextended nohop tr.
Proof. destruct tr; [apply layout_right|intros _; exact I]. Qed.
Definition settled s : option (list (list field) * list field * list bytes * option (list field)) :=
  match s with Some (Content i h bs) => Some (i,h,bs,None) | Some (Ended i h bs t) => Some (i,h,bs,Some t) | _ => None end.
Definition request_ok m es :=
  match settled (scan Request es) with
  | Some ([],h,bs,tr) => layout_ok RequestHead h && asks m h && tail_ok tr && size_ok h bs
  | _ => false end.
(** An interim response: only its section can be wrong (RFC 9114 §4.1). *)
Definition info_ok fs := layout_ok ResponseHead fs &&
  match field_values status_name fs with
  | [v] => matchb status_code v && (100 <=? decimal_value v) && (decimal_value v <? 200) && negb (decimal_value v =? 101)
  | _ => false end.
Lemma info_right fs : info_ok fs = true -> interim_message unextended nohop fs.
Proof.
  unfold info_ok. rewrite andb_true_iff. intros [L H]. destruct (field_values _ _) as [|v [|]] eqn:E; try discriminate.
  rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, Nat.ltb_lt, Nat.eqb_neq in H. destruct H as [[[A B0] C] D].
  exists (decimal_value v). split; [|lia]. split; [now apply layout_right|]. exists v. rewrite E. repeat split; try lia. now apply matchb_spec.
Qed.
Definition reply_ok m es :=
  match settled (scan (Reply m) es) with
  | Some (i,h,bs,tr) =>
      forallb info_ok i && negb (bytes_eqb m s_CONNECT) && layout_ok ResponseHead h && tail_ok tr &&
      match replies h with
      | Some st =>
          (negb ((st =? 204) || (st =? 304)) || match tr with None => true | _ => false end) &&
          (if bytes_eqb m s_HEAD || (st =? 204) || (st =? 304) then data_octets bs =? 0 else size_ok h bs)
      | None => false end
  | None => false end.
Theorem both_exchange id m q r : (id mod 4 =? 0) = true -> request_ok m q = true -> reply_ok m r = true ->
  exchange unextended nohop noweb id id q r m.
Proof.
  intros I Q R. split; [now apply Nat.eqb_eq|]. split; [reflexivity|]. split.
  - unfold request_ok in Q. destruct (settled _) as [[[[i h] bs] tr]|] eqn:S; [|discriminate]. destruct i; [|discriminate].
    rewrite !andb_true_iff in Q. destruct Q as [[[L A] T] Z]. exists h,bs,tr. split.
    { unfold settled in S. destruct (scan _ _) as [[]|]; try discriminate; injection S as -> -> -> <-; reflexivity. }
    destruct (asks_ok _ _ A) as [N C]. split; [split; [now apply layout_right|exact C]|]. split; [now apply tail_right|].
    split; [contradiction|]. apply ordinary_size; [exact N|]. now apply size_right.
  - unfold reply_ok in R. destruct (settled _) as [[[[i h] bs] tr]|] eqn:S; [|discriminate].
    rewrite !andb_true_iff in R. destruct R as [[[[In_ N] L] T] Z]. destruct (replies h) as [st|] eqn:P; [|discriminate].
    apply replies_ok in P as [P G]. apply andb_true_iff in Z as [V Z].
    assert (NC : m <> s_CONNECT) by (intros ->; discriminate).
    assert (W : whole unextended nohop noweb (Reply m) i h bs tr).
    { split; [apply Forall_forall; intros x X; rewrite forallb_forall in In_; now apply info_right, In_|]. exists st. split; [split; [now apply layout_right|exact P]|]. split; [exact G|].
      split; [now apply tail_right|]. split.
      - intros E. destruct tr; [|reflexivity]. destruct E as [->| ->]; discriminate.
      - right. split; [intros [E _]; contradiction|].
        destruct (bytes_eqb m s_HEAD || (st =? 204) || (st =? 304)) eqn:D.
        + left. split; [|now apply Nat.eqb_eq]. apply orb_true_iff in D as [D|D]; [apply orb_true_iff in D as [D|D]|].
          * left. now apply bytes_eqb_eq.
          * right; right; left. now apply Nat.eqb_eq.
          * right; right; right. now apply Nat.eqb_eq.
        + right. split; [|now apply size_right]. rewrite !orb_false_iff in D. destruct D as [[D1 D2] D3].
          apply Nat.eqb_neq in D2, D3. intros [E|[E|[E|E]]]; try congruence; [|lia].
          rewrite (proj2 (bytes_eqb_eq _ _) E) in D1. discriminate. }
    unfold settled in S. destruct (scan (Reply m) r) as [[|i0 h' bs'|i0 h' bs' t]|] eqn:SC; try discriminate; injection S as -> -> -> <-;
      exists i,h,bs; [left; auto|right; eauto].
Qed.

(** ** The bounds of the QPACK integers *)
Definition lim : limits := Bound (Some (2 ^ 62 - 1)%N) (Some 10).
Lemma lim_range : supporting_range lim.
Proof. split; [cbn; lia|cbn; lia]. Qed.

(** ** What is refused is malformed *)
Lemma control_full p f : control_line unextended p f -> control_ok p f = true.
Proof.
  unfold control_ok, control_line, steady. intros (P & L & T & [A|[_ []]]). rewrite P, (proj2 (bytes_eqb_eq _ _) L). cbn [andb].
  destruct p; [now apply among|now apply bytes_eqb_eq|now destruct T].
Qed.
Lemma ordinary_full p f : ordinary_line nohop p f -> ordinary_ok p f = true.
Proof.
  destruct f as [n v]. unfold ordinary_ok, ordinary_line, steady. cbn [fst snd]. intros (P & L & N & V & H & _ & T).
  rewrite P, (proj2 (bytes_eqb_eq _ _) L), (proj2 (matchb_spec _ _) N), (proj2 (matchb_spec _ _) V). cbn [negb andb].
  destruct (existsb _ fixed_hop) eqn:E; [destruct H; now apply among|]. cbn [negb andb].
  destruct (bytes_eqb n te_name) eqn:E1; [|reflexivity]. apply bytes_eqb_eq in E1. destruct (T E1) as [-> F]. cbn [negb orb andb].
  apply forallb_forall. intros x I. rewrite Forall_forall in F. now apply bytes_eqb_eq, F.
Qed.
Lemma layout_full p fs : layout unextended nohop p fs -> layout_ok p fs = true.
Proof.
  intros (cs & rs & -> & C & R). induction C as [|f cs F _ IH]; cbn [app layout_ok]; [|now rewrite (control_full _ _ F)].
  destruct rs as [|r rs]; [reflexivity|]. cbn [layout_ok]. pose proof (Forall_inv R) as (P & _).
  assert (E : control_ok p r = false) by (unfold control_ok; now rewrite P). rewrite E.
  apply forallb_forall. intros x I. rewrite Forall_forall in R. now apply ordinary_full, R.
Qed.
Lemma tail_full tr : trailers unextended nohop tr -> tail_ok tr = true.
Proof. destruct tr; [apply layout_full|reflexivity]. Qed.
Lemma size_full fs pieces : length_ok fs pieces -> size_ok fs pieces = true.
Proof.
  unfold size_ok, length_ok, declared. intros [->|[N F]]; [reflexivity|]. destruct (field_values _ _) as [|v0 vs]; [reflexivity|].
  destruct (cl_elems (v0 :: vs)) as [|v l]; [now destruct N|]. apply forallb_forall. intros x I. rewrite Forall_forall in F.
  destruct (F _ I) as [A B0]. now rewrite (proj2 (matchb_spec _ _) A), B0, Nat.eqb_refl.
Qed.
Lemma at_most_full vs a : optional_value vs a -> at_most vs = Some a.
Proof. intros ->. now destruct a. Qed.
Lemma syntax_full a : syntax a -> syntax_ok a = true.
Proof. destruct a; [intros H; now apply matchb_spec, H|reflexivity]. Qed.
(** A scheme other than http and https, with a meaning that this program
    does not know. *)
Definition strange fs := match field_values scheme_name fs with [s] => negb (bytes_eqb (lower s) s_http || bytes_eqb (lower s) s_https) | _ => false end.
Lemma asks_full (other : nonweb) m fs : request_control other fs m -> m <> s_CONNECT -> strange fs = false -> asks m fs = true.
Proof.
  intros [M [[C _]|(s & p & a & h & S & P & A & H & N & Mm & Ss & T)]] C' W; [contradiction|]. unfold strange in W. rewrite S in W. apply negb_false_iff in W.
  destruct T as [(_ & T1 & T2 & T3 & T4 & T5 & T6 & T7)|[T _]].
  2: { exfalso. apply T. apply orb_true_iff in W as [W|W]; apply bytes_eqb_eq in W; [now left|now right]. }
  unfold asks. rewrite M, S, P, (at_most_full _ _ A), (at_most_full _ _ H), W, (proj2 (bytes_eqb_eq _ _) eq_refl), (proj2 (matchb_spec _ _) Mm), (proj2 (matchb_spec _ _) Ss), (proj2 (path_exact _ _) T1), (syntax_full _ T2), (syntax_full _ T3).
  destruct (bytes_eqb m s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; contradiction|]. cbn [negb andb].
  destruct a as [[|x a]|], h as [[|y h]|]; try (now destruct T5); try (now destruct T6); try reflexivity; [|destruct T4 as [T4|T4]; now destruct T4]. cbn [present blank_free orb andb].
  apply bytes_eqb_eq. exact T7.
Qed.
Theorem request_full other m es : accepted unextended nohop other Request es -> m <> s_CONNECT ->
  (forall h bs, settled (scan Request es) = Some ([],h,bs,None) \/ (exists t, settled (scan Request es) = Some ([],h,bs,Some t)) -> field_values method_name h = [m] /\ strange h = false) ->
  request_ok m es = true.
Proof.
  intros (i & h & bs & D) N S.
  assert (E : exists tr, settled (scan Request es) = Some (i,h,bs,tr) /\ whole unextended nohop other Request i h bs tr).
  { destruct D as [[-> D]|(tr & -> & D)]; [exists None|exists (Some tr)]; auto. }
  destruct E as (tr & E & -> & m' & [L C] & T & _ & Z). unfold request_ok. rewrite E.
  destruct (S h bs) as [M St]; [rewrite E; destruct tr; eauto|]. assert (m' = m) by (destruct C as [C _]; congruence). subst m'.
  rewrite (layout_full _ _ L), (asks_full _ _ _ C N St), (tail_full _ T). cbn [andb]. apply size_full. now apply (ordinary_size _ _ _ N).
Qed.
Lemma info_full fs : interim_message unextended nohop fs -> info_ok fs = true.
Proof.
  intros (st & [L (v & E & M & V & R & N)] & G). unfold info_ok. rewrite (layout_full _ _ L), E, (proj2 (matchb_spec _ _) M), V.
  rewrite (proj2 (Nat.leb_le _ _) (proj1 G)), (proj2 (Nat.ltb_lt _ _) (proj2 G)), (proj2 (Nat.eqb_neq _ _) N). reflexivity.
Qed.
Theorem reply_full other m es i h bs tr : accepted unextended nohop other (Reply m) es -> m <> s_CONNECT ->
  settled (scan (Reply m) es) = Some (i,h,bs,tr) -> reply_ok m es = true.
Proof.
  intros (i' & h' & bs' & D) N S.
  assert (E : whole unextended nohop other (Reply m) i h bs tr).
  { destruct D as [[E D]|(t & E & D)]; rewrite E in S; injection S as -> -> -> <-; exact D. }
  destruct E as (In_ & st & [L (v & V1 & V2 & V3 & V4 & _)] & G & T & Ve & Z). unfold reply_ok. rewrite S, (layout_full _ _ L), (tail_full _ T).
  assert (Q : forallb info_ok i = true) by (apply forallb_forall; intros x X; rewrite Forall_forall in In_; now apply info_full, In_). rewrite Q. clear Q In_.
  assert (R : replies h = Some st).
  { unfold replies. rewrite V1, (proj2 (matchb_spec _ _) V2), V3, (proj2 (Nat.leb_le _ _) G), (proj2 (Nat.ltb_lt _ _) (proj2 V4)). reflexivity. }
  rewrite R. destruct (bytes_eqb m s_CONNECT) eqn:C; [apply bytes_eqb_eq in C; contradiction|]. cbn [negb andb].
  assert (Z' : (no_content m st /\ data_octets bs = 0) \/ (~ no_content m st /\ length_ok h bs)) by (destruct Z as [[[Z _] _]|[_ Z]]; [contradiction|exact Z]).
  apply andb_true_iff. split.
  - destruct ((st =? 204) || (st =? 304)) eqn:Q; [|reflexivity]. rewrite Ve; [reflexivity|]. apply orb_true_iff in Q as [Q|Q]; apply Nat.eqb_eq in Q; auto.
  - unfold no_content in Z'. destruct (bytes_eqb m s_HEAD || (st =? 204) || (st =? 304)) eqn:Q.
    + destruct Z' as [[_ Z']|[Z' _]]; [now apply Nat.eqb_eq|]. destruct Z'. rewrite !orb_true_iff, bytes_eqb_eq, !Nat.eqb_eq in Q. tauto.
    + rewrite !orb_false_iff, !Nat.eqb_neq in Q. destruct Q as [[Q1 Q2] Q3]. apply size_full. destruct Z' as [[Z' _]|[_ Z']]; [|exact Z'].
      destruct Z' as [->|Z']; [|lia]. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Q1.
Qed.
(** The first section. *)
Fixpoint opening (es : list event) := match es with Headers h :: _ => h | _ :: l => opening l | _ => [] end.
Lemma consume_head d : forall es i h bs s, consume d (Content i h bs) es = Some s -> exists bs' , (s = Content i h bs' \/ exists t, s = Ended i h bs' t).
Proof.
  assert (E : forall es i h bs t s, consume d (Ended i h bs t) es = Some s -> s = Ended i h bs t).
  { induction es as [|e es IH]; intros i h bs t s; cbn [consume]; [now intros [= <-]|]. destruct (step d (Ended i h bs t) e) as [s'|] eqn:S; [|discriminate].
    assert (s' = Ended i h bs t) as ->; [|apply IH]. destruct e; cbn in S; try discriminate; try (now injection S as <-); [destruct d; try discriminate; now injection S as <-|destruct permitted_http; [now injection S as <-|discriminate]]. }
  induction es as [|e es IH]; intros i h bs s; cbn [consume]; [intros [= <-]; eauto|]. destruct (step d (Content i h bs) e) as [s'|] eqn:S; [|discriminate].
  destruct e; cbn [step] in S; try discriminate.
  - destruct (switches _ _); [discriminate|]. injection S as <-. intros H. apply E in H. eauto.
  - injection S as <-. apply IH.
  - destruct d; try discriminate. destruct (switched _ _); [discriminate|]. injection S as <-. apply IH.
  - injection S as <-. apply IH.
  - destruct (if switched d (Content i h bs) then permitted_tunnel else permitted_http); [|discriminate]. injection S as <-. apply IH.
Qed.
Lemma opening_ok d es i h bs tr : settled (scan d es) = Some (i,h,bs,tr) -> i = [] -> opening es = h.
Proof.
  intros S ->. unfold scan in S.
  assert (W : forall es l s, consume d (Await (l : list (list field))) es = Some s -> settled (Some s) = Some ([],h,bs,tr) -> l = [] /\ opening es = h).
  { clear. induction es as [|e es IH]; intros l s C S; cbn [consume] in C; [injection C as <-; discriminate|]. destruct e; cbn [step switched] in C; try discriminate.
    - destruct (next_is_interim _ _).
      + destruct (IH _ _ C S) as [X _]. now destruct l.
      + destruct (consume_head _ _ _ _ _ _ C) as (bs' & [->|(t & ->)]); injection S as -> -> _ _; auto.
    - destruct d; try discriminate. exact (IH _ _ C S).
    - exact (IH _ _ C S).
    - destruct permitted_http; [|discriminate]. exact (IH _ _ C S). }
  destruct (consume _ _ _) as [s|] eqn:C; [|discriminate]. exact (proj2 (W _ _ _ C S)).
Qed.

(** ** CONNECT
    What RFC 9114 §4.4 calls a CONNECT request: a method and an authority,
    no scheme and no path, and no name that was not agreed on. A request
    with that method and any other head is malformed. *)
Definition tunnel_ok fs := layout_ok RequestHead fs &&
  match field_values method_name fs, field_values scheme_name fs, field_values path_name fs, field_values authority_name fs with
  | [m],[],[],[a] => bytes_eqb m s_CONNECT && matchb connect_authority a && port_ok a && match host_of a with [] => false | _ => true end
  | _,_,_,_ => false end.
Theorem tunnel_right fs : tunnel_ok fs = true -> initial_request unextended nohop noweb s_CONNECT fs.
Proof.
  unfold tunnel_ok. rewrite andb_true_iff. intros [L T]. split; [now apply layout_right|].
  destruct (field_values method_name fs) as [|m [|]] eqn:M; try discriminate. destruct (field_values scheme_name fs) eqn:S; try discriminate.
  destruct (field_values path_name fs) eqn:P; try discriminate. destruct (field_values authority_name fs) as [|a [|]] eqn:A; try discriminate.
  rewrite !andb_true_iff in T. destruct T as [[[T1 T2] T3] T4]. apply bytes_eqb_eq in T1. subst m. split; [exact M|]. left. repeat (split; [first [reflexivity|assumption]|]).
  exists a. split; [exact A|]. split; [now apply matchb_spec|]. split; [exact T3|]. intros E. now rewrite E in T4.
Qed.
Theorem tunnel_full other fs : initial_request unextended nohop other s_CONNECT fs -> tunnel_ok fs = true.
Proof.
  intros [L [M [(_ & S & P & a & A & E1 & E2 & E3)|(s & p & a & h & _ & _ & _ & _ & N & _)]]]; [|now destruct N].
  unfold tunnel_ok. rewrite (layout_full _ _ L), M, S, P, A, (proj2 (bytes_eqb_eq _ _) eq_refl), (proj2 (matchb_spec _ _) E1), E2. destruct (host_of a); [now destruct E3|reflexivity].
Qed.
