(** Decision procedures for the final HTTP/3 message entries, and the
    reading of one finished request stream with the final frame and QPACK
    definitions. The QPACK table has capacity zero in both directions. *)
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
Definition reply_ok m es :=
  match settled (scan (Reply m) es) with
  | Some ([],h,bs,tr) =>
      negb (bytes_eqb m s_CONNECT) && layout_ok ResponseHead h && tail_ok tr &&
      match replies h with
      | Some st =>
          (negb ((st =? 204) || (st =? 304)) || match tr with None => true | _ => false end) &&
          (if bytes_eqb m s_HEAD || (st =? 204) || (st =? 304) then data_octets bs =? 0 else size_ok h bs)
      | None => false end
  | _ => false end.
Theorem both_exchange id m q r : (id mod 4 =? 0) = true -> request_ok m q = true -> reply_ok m r = true ->
  exchange unextended nohop noweb id id q r m.
Proof.
  intros I Q R. split; [now apply Nat.eqb_eq|]. split; [reflexivity|]. split.
  - unfold request_ok in Q. destruct (settled _) as [[[[i h] bs] tr]|] eqn:S; [|discriminate]. destruct i; [|discriminate].
    rewrite !andb_true_iff in Q. destruct Q as [[[L A] T] Z]. exists h,bs,tr. split.
    { unfold settled in S. destruct (scan _ _) as [[]|]; try discriminate; injection S as -> -> -> <-; reflexivity. }
    destruct (asks_ok _ _ A) as [N C]. split; [split; [now apply layout_right|exact C]|]. split; [now apply tail_right|].
    split; [contradiction|]. apply ordinary_size; [exact N|]. now apply size_right.
  - unfold reply_ok in R. destruct (settled _) as [[[[i h] bs] tr]|] eqn:S; [|discriminate]. destruct i; [|discriminate].
    rewrite !andb_true_iff in R. destruct R as [[[N L] T] Z]. destruct (replies h) as [st|] eqn:P; [|discriminate].
    apply replies_ok in P as [P G]. apply andb_true_iff in Z as [V Z].
    assert (NC : m <> s_CONNECT) by (intros ->; discriminate).
    assert (W : whole unextended nohop noweb (Reply m) [] h bs tr).
    { split; [constructor|]. exists st. split; [split; [now apply layout_right|exact P]|]. split; [exact G|].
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
    unfold settled in S. destruct (scan (Reply m) r) as [[|i h' bs'|i h' bs' t]|] eqn:SC; try discriminate; injection S as -> -> -> <-;
      exists [],h,bs; [left; auto|right; eauto].
Qed.

(** ** One finished stream *)
Definition lim : limits := Bound (Some (2 ^ 62 - 1)%N) (Some 10).
Lemma lim_range : supporting_range lim.
Proof. split; [cbn; lia|cbn; lia]. Qed.
Definition section_of id (block : bytes) : option (section * list field) :=
  match parse_section lim (start 0) id block with
  | Some s => match decode_section (start 0) true s with
              | Decoded fs => if (ric s =? 0) && (stream s =? id) then Some (s,fs) else None
              | _ => None end
  | None => None end.
Definition part := (bytes * section * list field)%type.
Fixpoint read_stream fuel id (x : bytes) : option (list frame * list event * list part) :=
  match fuel with
  | 0 => None
  | S n =>
      match read_one Fin x with
      | Done => Some ([],[],[])
      | Next f rest =>
          match read_stream n id rest with
          | None => None
          | Some (fs,es,ps) =>
              match f with
              | FData b => Some (f::fs, Data b :: es, ps)
              | FUnknown _ _ => Some (f::fs, Unknown :: es, ps)
              | FHeaders b => match section_of id b with Some (s,h) => Some (f::fs, Headers h :: es, (b,s,h) :: ps) | None => None end
              | _ => None end
          end
      | _ => None end
  end.
Definition heard id x := read_stream (S (length x)) id x.

(** The octets are exactly these frames, up to the end of the stream. *)
Inductive tiles : bytes -> list frame -> Prop :=
| T_done x : read_one Fin x = Done -> tiles x []
| T_next x f rest fs : read_one Fin x = Next f rest -> tiles rest fs -> tiles x (f :: fs).
Definition entry_items (ps : list part) := map (fun p : part => let '(_,s,h) := p in Item None s h None) ps.
Definition entry_log id (ps : list part) : HFH3Audit.log :=
  flat_map (fun p : part => let '(b,s,h) := p in [(Block id None b, Begin s); (HFH3Audit.Local, Deliver s h None)]) ps.
Definition good_part id (p : part) := let '(b,s,h) := p in section_of id b = Some (s,h).

Lemma read_right fuel id : forall x fs es ps, read_stream fuel id x = Some (fs,es,ps) ->
  tiles x fs /\ Forall (good_part id) ps /\ assembly nopush (entry_items ps) es.
Proof.
  induction fuel as [|n IH]; intros x fs es ps; cbn [read_stream]; [discriminate|].
  destruct (read_one Fin x) as [p| | | |f rest] eqn:R; try discriminate.
  1: { intros [= <- <- <-]. split; [now constructor|]. split; constructor. }
  destruct (read_stream n id rest) as [[[fs' es'] ps']|] eqn:E; [|discriminate]. destruct (IH _ _ _ _ E) as (A & B0 & C).
  destruct f; try discriminate.
  - intros [= <- <- <-]. split; [econstructor; eauto|]. split; [exact B0|now constructor].
  - destruct (section_of id block) as [[s h]|] eqn:S; [|discriminate]. intros [= <- <- <-].
    split; [econstructor; eauto|]. split; [constructor; [exact S|exact B0]|]. cbn [entry_items map]. now constructor.
  - intros [= <- <- <-]. split; [econstructor; eauto|]. split; [exact B0|now constructor].
Qed.
