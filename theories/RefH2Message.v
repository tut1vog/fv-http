(** Decision procedures for the final HTTP/2 field and message
    entries. The programs run these on what they decoded and on what they
    are about to send, so each accepted case is one of the relation. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFGiven HFUri HFWebTarget HFH2Fields HFH2Frames HFH2Message.
Import ListNotations String.StringSyntax.

Fixpoint distinct (ns : list bytes) :=
  match ns with [] => true | n :: l => negb (existsb (bytes_eqb n) l) && distinct l end.
Lemma among n l : existsb (bytes_eqb n) l = true <-> In n l.
Proof.
  rewrite existsb_exists. split; [intros (x & I & E); apply bytes_eqb_eq in E; now subst|].
  intros I. exists n. split; [exact I|now apply bytes_eqb_eq].
Qed.
Lemma not_among n l : negb (existsb (bytes_eqb n) l) = true -> ~ In n l.
Proof. intros H I. apply among in I. now rewrite I in H. Qed.
Lemma distinct_ok ns : distinct ns = true -> NoDup ns.
Proof.
  induction ns as [|n l IH]; cbn [distinct]; [constructor|]. intros H.
  apply andb_true_iff in H as [A K]. constructor; [now apply not_among|auto].
Qed.

(** ** One field section *)
Definition line_ok (f : field) :=
  minimal f && matchb field_name (bare (fst f)) && matchb field_value (snd f).
Definition te_fine k (fs : list field) :=
  match field_values (B "te") fs with
  | [] => true
  | vs => match k with
          | Request _ => negb (is_nil_list (list_elems vs)) && forallb (fun v => bytes_eqb (lower v) (B "trailers")) (list_elems vs)
          | _ => false end
  end.
(** The pseudo-fields come first, each of them standard and once. *)
Fixpoint heading k (seen : list bytes) (fs : list field) :=
  match fs with
  | [] => true
  | f :: l =>
      if pseudo (fst f) then
        existsb (bytes_eqb (fst f)) (standard k) && negb (existsb (bytes_eqb (fst f)) seen) &&
        heading k (fst f :: seen) l
      else forallb (fun g => negb (pseudo (fst g))) fs
  end.
Definition controlled k fs :=
  match k with
  | Request m =>
      match field_values (B ":method") fs, field_values (B ":scheme") fs, field_values (B ":path") fs with
      | [n], [s], [p] =>
          bytes_eqb n m && negb (bytes_eqb m s_CONNECT) && matchb method_r m && matchb scheme_r s &&
          (bytes_eqb (lower s) s_http || bytes_eqb (lower s) s_https) && web_pathb m p &&
          forallb (matchb web_authority) (field_values (B ":authority") fs)
      | _,_,_ => false end
  | Response st =>
      match field_values (B ":status") fs with
      | [c] => matchb status_code c && (decimal_value c =? st) && negb (st =? 101) && (100 <=? st) && (st <=? 599)
      | _ => false end
  | _ => true
  end.
Definition section_ok k fs :=
  forallb line_ok fs && forallb (fun f => negb (existsb (bytes_eqb (lower (fst f))) forbidden)) fs &&
  te_fine k fs && heading k [] fs && controlled k fs.

Lemma headed k fs : forall seen, heading k seen fs = true ->
  exists ps rs, fs = ps ++ rs /\ Forall (fun f => pseudo (fst f) = true /\ authorized (negotiated base) k f) ps /\
    Forall (fun f => pseudo (fst f) = false) rs /\ NoDup (map fst ps) /\ (forall n, In n (map fst ps) -> ~ In n seen).
Proof.
  induction fs as [|f l IH]; intros seen H; cbn [heading] in H.
  - exists [],[]. repeat split; try constructor. intros n [].
  - destruct (pseudo (fst f)) eqn:P.
    + rewrite !andb_true_iff in H. destruct H as [[A N] H]. destruct (IH _ H) as (ps & rs & -> & F & G & D & O).
      exists (f :: ps), rs. split; [reflexivity|]. split; [constructor; [|exact F]|].
      { split; [exact P|]. left. now apply among. }
      split; [exact G|]. cbn [map]. split.
      * constructor; [|exact D]. intros I. exact (O _ I (or_introl eq_refl)).
      * intros n [<-|I]; [now apply not_among|]. intros J. exact (O _ I (or_intror J)).
    + exists [], (f :: l). split; [reflexivity|]. split; [constructor|]. split; [|split; [constructor|intros n []]].
      apply Forall_forall. intros g I. rewrite forallb_forall in H. specialize (H _ I). now apply negb_true_iff in H.
Qed.
Lemma te_right k fs : te_fine k fs = true -> te_ok k fs.
Proof.
  unfold te_fine, te_ok. destruct (field_values (B "te") fs) as [|v vs] eqn:E; [intros _; now left|].
  destruct k as [m| | |]; try discriminate. intros H. apply andb_true_iff in H as [N F]. right. exists m.
  split; [reflexivity|].
  split; [intros X; rewrite X in N; discriminate|].
  apply Forall_forall. intros x I. rewrite forallb_forall in F. now apply bytes_eqb_eq, F.
Qed.

Theorem section_sent k fs : section_ok k fs = true -> HFH2Fields.send base k fs.
Proof.
  unfold section_ok. rewrite !andb_true_iff. intros [[[[L H] T] O] C].
  rewrite forallb_forall in L, H.
  assert (G : Forall generic fs).
  { apply Forall_forall. intros f I. specialize (L _ I). unfold line_ok in L. rewrite !andb_true_iff in L.
    destruct L as [[_ N] V]. split; now apply matchb_spec. }
  assert (V : valid base k fs).
  { constructor.
    - apply Forall_forall. intros f I. split.
      + specialize (L _ I). unfold line_ok in L. rewrite !andb_true_iff in L. tauto.
      + left. rewrite Forall_forall in G. auto.
    - apply Forall_forall. intros f I. split; [|intros []]. apply not_among. exact (H _ I).
    - now apply te_right.
    - destruct (headed _ _ _ O) as (ps & rs & A & F & K & D & _). exists ps,rs. auto.
    - destruct k as [m|st| |]; cbn [controlled control] in *; try exact I.
      + destruct (field_values (B ":method") fs) as [|n [|]] eqn:M; try discriminate.
        destruct (field_values (B ":scheme") fs) as [|s [|]] eqn:S; try discriminate.
        destruct (field_values (B ":path") fs) as [|p [|]] eqn:P; try discriminate.
        rewrite !andb_true_iff in C. destruct C as [[[[[[E N] R] Q] W] X] A].
        apply bytes_eqb_eq in E. subst n. split; [first [exact M|reflexivity]|]. left.
        split; [intros Z; rewrite Z in N; discriminate|]. split; [now apply matchb_spec|].
        exists s,p. split; [first [exact S|reflexivity]|]. split; [first [exact P|reflexivity]|]. split; [now apply matchb_spec|]. left. split.
        { apply orb_true_iff in W as [W|W]; apply bytes_eqb_eq in W; auto. }
        split; [now apply path_exact|]. apply Forall_forall. intros a I. rewrite forallb_forall in A.
        apply matchb_spec. now apply A.
      + destruct (field_values (B ":status") fs) as [|c [|]] eqn:M; try discriminate.
        rewrite !andb_true_iff in C. destruct C as [[[[A D] N] _] _]. exists c. split; [first [exact M|reflexivity]|].
        split; [now apply matchb_spec|]. split; [now apply Nat.eqb_eq|]. intros ->. discriminate. }
  split; [exact V|]. split; [exact G|]. destruct k as [m|st| |]; try exact I.
  cbn [controlled] in C. destruct (field_values _ fs) as [|c [|]]; try discriminate.
  rewrite !andb_true_iff in C. destruct C as [[_ A] D]. apply Nat.leb_le in A, D. lia.
Qed.
Lemma section_valid k fs : section_ok k fs = true -> valid base k fs.
Proof. intros H. exact (proj1 (section_sent _ _ H)). Qed.

(** ** Messages *)
Fixpoint finishes k (es : list event) :=
  match es with
  | [Chunk true _] => true
  | [Head true fs] => section_ok k fs
  | Chunk false _ :: l => finishes k l
  | _ => false
  end.
Definition closes k (fin : bool) es := if fin then is_nil_list es else finishes k es.
Definition length_fits fs es :=
  match cl_elems (field_values s_content_length fs) with
  | [] => true
  | v :: l => forallb (fun e => decimal_value e =? octets es) (v :: l) end.
Definition requested m es :=
  match es with
  | Head fin fs :: l => section_ok (Request m) fs && negb (bytes_eqb m s_CONNECT) &&
                        closes RequestTrailer fin l && length_fits fs l
  | _ => false end.
Definition headless (es : list event) := forallb (fun e => match e with Head _ _ => false | _ => true end) es.
Definition responded m st es :=
  match es with
  | Head fin fs :: l => section_ok (Response st) fs && (200 <=? st) && negb (tunnel m st) &&
      closes ResponseTrailer fin l && (negb ((st =? 204) || (st =? 304)) || headless l) &&
      (if no_body m st then is_nil (body l) else length_fits fs l)
  | _ => false end.

Lemma finished k es : finishes k es = true -> finish base k es.
Proof.
  induction es as [|e l IH]; [discriminate|]. destruct e as [fin fs|fin d]; destruct fin; cbn [finishes].
  - destruct l; [|discriminate]. intros H. constructor. now apply section_valid.
  - discriminate.
  - destruct l; [|discriminate]. intros _. constructor.
  - intros H. constructor. auto.
Qed.
Lemma closed k fin es : closes k fin es = true -> closing base k fin es.
Proof. destruct fin; cbn [closes closing]; [destruct es; [reflexivity|discriminate]|apply finished]. Qed.
Lemma length_right fs es : length_fits fs es = true -> check_length fs es.
Proof.
  unfold length_fits. intros H n (N & _ & F). destruct (cl_elems _) as [|v l]; [contradiction|].
  inversion F; subst. cbn [forallb] in H. apply andb_true_iff in H as [H _]. now apply Nat.eqb_eq in H.
Qed.

Theorem requested_ok m es : requested m es = true ->
  exists fs, HFH2Message.request base m fs es /\ exists fin l, es = Head fin fs :: l.
Proof.
  destruct es as [|[fin fs|] l]; try discriminate. cbn [requested]. rewrite !andb_true_iff.
  intros [[[S N] C] L]. exists fs. split; [|eauto]. split; [now apply section_valid|].
  exists fin,l. split; [reflexivity|]. unfold request_end. apply negb_true_iff in N. rewrite N.
  split; [now apply closed|now apply length_right].
Qed.
Theorem responded_ok m st es : responded m st es = true ->
  exists fs, HFH2Message.response base m st fs es /\ exists fin l, es = Head fin fs :: l.
Proof.
  destruct es as [|[fin fs|] l]; try discriminate. cbn [responded]. rewrite !andb_true_iff.
  intros [[[[[S N] T] C] H] L]. exists fs. split; [|eauto]. split; [now apply section_valid|].
  apply Nat.leb_le in N. split; [lia|]. split; [now apply negb_true_iff|].
  exists [],fin,l. split; [reflexivity|]. split; [constructor|]. split; [now apply closed|]. split.
  - intros Z f gs I. apply orb_true_iff in H as [H|H].
    + destruct Z as [->| ->]; discriminate.
    + unfold headless in H. rewrite forallb_forall in H. specialize (H _ I). discriminate.
  - unfold match_content. destruct (no_body m st).
    + destruct (body l); [reflexivity|discriminate].
    + now apply length_right.
Qed.
