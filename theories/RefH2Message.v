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
      if bytes_eqb m s_CONNECT then (* RFC 9113 §8.5 *)
        match field_values (B ":method") fs, field_values (B ":scheme") fs, field_values (B ":path") fs, field_values (B ":authority") fs with
        | [n], [], [], [v] => bytes_eqb n m && matchb connect_authority v && negb (is_nil (host_of v))
        | _,_,_,_ => false end
      else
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
      + destruct (bytes_eqb m s_CONNECT) eqn:Cn.
        { apply bytes_eqb_eq in Cn. destruct (field_values (B ":method") fs) as [|n [|]] eqn:M; try discriminate.
          destruct (field_values (B ":scheme") fs) eqn:S; try discriminate. destruct (field_values (B ":path") fs) eqn:P; try discriminate.
          destruct (field_values (B ":authority") fs) as [|v [|]] eqn:A; try discriminate. rewrite !andb_true_iff in C. destruct C as [[E X] Y].
          apply bytes_eqb_eq in E. subst n. split; [first [exact M|reflexivity]|]. right. split; [exact Cn|]. left. split; [first [exact S|reflexivity]|]. split; [first [exact P|reflexivity]|].
          exists v. split; [first [exact A|reflexivity]|]. split; [now apply matchb_spec|]. intros Z. rewrite Z in Y. discriminate. }
        destruct (field_values (B ":method") fs) as [|n [|]] eqn:M; try discriminate.
        destruct (field_values (B ":scheme") fs) as [|s [|]] eqn:S; try discriminate.
        destruct (field_values (B ":path") fs) as [|p [|]] eqn:P; try discriminate.
        rewrite !andb_true_iff in C. destruct C as [[[[[[E N] R] Q] W] X] A].
        apply bytes_eqb_eq in E. subst n. split; [first [exact M|reflexivity]|]. left.
        split; [intros Z; rewrite Z in Cn; discriminate|]. split; [now apply matchb_spec|].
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
(** A plain CONNECT that is not granted (RFC 9113 §8.5): the head is the
    whole request. DATA that the client sends before it hears of that
    belongs to no tunnel and to no message. *)
Definition declined m es :=
  match es with
  | Head fin fs :: l => bytes_eqb m s_CONNECT && section_ok (Request m) fs && closes RequestTrailer fin l && headless l
  | _ => false end.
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
Definition turned_down m fs es := m = s_CONNECT /\ exists fin l, es = Head fin fs :: l /\ HFH2Message.request base m fs [Head fin fs] /\ headless l = true /\ (fin = true -> l = []).
Theorem declined_ok m es : declined m es = true -> exists fs, turned_down m fs es.
Proof.
  destruct es as [|[fin fs|] l]; try discriminate. cbn [declined]. rewrite !andb_true_iff. intros [[[M S] C] L]. apply bytes_eqb_eq in M.
  exists fs. split; [exact M|]. exists fin,l. split; [reflexivity|]. subst m. split; [apply connect_head; now apply section_valid|]. split; [exact L|].
  intros ->. cbn [closes] in C. now destruct l.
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

(** ** Completeness
    [plausible], [answering] and [lawfulb] accept every request, response
    section and request message that HF admits under
    [wide], which allows other schemes and leaves out extended CONNECT,
    since no program announces it. So what they refuse is a fault of the
    sender, and not a limit of the audit. *)
Definition wide := Policy (fun _ => False) (fun _ => False) (fun _ _ => False) (fun _ _ _ _ => True) (fun _ => False).
Definition shaped k fs := forallb line_ok fs && forallb (fun f => negb (existsb (bytes_eqb (lower (fst f))) forbidden)) fs && te_fine k fs && heading k [] fs.
Definition web_scheme s := bytes_eqb (lower s) s_http || bytes_eqb (lower s) s_https.
Definition steered fs :=
  match field_values (B ":method") fs, field_values (B ":scheme") fs, field_values (B ":path") fs with
  | [m], [], [] => match field_values (B ":authority") fs with [v] => bytes_eqb m s_CONNECT && matchb connect_authority v && negb (is_nil (host_of v)) | _ => false end
  | [m], [s], [p] => negb (bytes_eqb m s_CONNECT) && matchb method_r m && matchb scheme_r s &&
      (negb (web_scheme s) || web_pathb m p && forallb (matchb web_authority) (field_values (B ":authority") fs))
  | _,_,_ => false end.
Definition plausible fs := shaped (Request []) fs && steered fs.

Lemma heads k rs : Forall (fun f => pseudo (fst f) = false) rs -> forall ps seen, Forall (fun f => pseudo (fst f) = true /\ In (fst f) (standard k)) ps ->
  NoDup (map fst ps) -> (forall n, In n (map fst ps) -> ~ In n seen) -> heading k seen (ps ++ rs) = true.
Proof.
  intros R. induction ps as [|f ps IH]; intros seen F N D; cbn [app].
  - destruct rs as [|g rs]; [reflexivity|]. cbn [heading]. inversion R as [|? ? G R']; subst. rewrite G. apply forallb_forall. intros x I.
    rewrite Forall_forall in R. now rewrite (R _ I).
  - inversion F as [|? ? [P S] F']; subst. cbn [heading map] in *. inversion N as [|? ? NI N']; subst. rewrite P, (proj2 (among _ _) S). cbn [andb].
    destruct (existsb (bytes_eqb (fst f)) seen) eqn:E; [apply among in E; destruct (D _ (or_introl eq_refl) E)|]. cbn [negb andb].
    apply IH; auto. intros n I [<-|J]; [contradiction|]. exact (D _ (or_intror I) J).
Qed.
Lemma shape_complete k fs : valid wide k fs -> shaped k fs = true.
Proof.
  intros [L H T O _]. unfold shaped. rewrite !andb_true_iff. rewrite Forall_forall in L, H. repeat split.
  - apply forallb_forall. intros f I. destruct (L _ I) as [M [[N V]|[]]]. unfold line_ok. rewrite M. now rewrite (proj2 (matchb_spec _ _) N), (proj2 (matchb_spec _ _) V).
  - apply forallb_forall. intros f I. destruct (H _ I) as [N _]. destruct (existsb _ _) eqn:E; [apply among in E; contradiction|reflexivity].
  - unfold te_fine. destruct T as [E|(m & -> & N & F)]; [now rewrite E|]. destruct (field_values (B "te") fs) as [|v vs]; [reflexivity|].
    apply andb_true_iff. split; [destruct (list_elems (v :: vs)); [now destruct N|reflexivity]|]. apply forallb_forall. intros x I. rewrite Forall_forall in F. now apply bytes_eqb_eq, F.
  - destruct O as (ps & rs & -> & P & R & N). apply heads; auto. apply Forall_forall. intros f I. rewrite Forall_forall in P. destruct (P _ I) as [A [B|(_ & _ & _ & [])]]. auto.
Qed.
Lemma shaped_any m n fs : shaped (Request m) fs = shaped (Request n) fs.
Proof. unfold shaped. f_equal. generalize (@nil bytes). induction fs as [|f l IH]; intros seen; [reflexivity|]. cbn [heading]. rewrite IH. reflexivity. Qed.
Theorem plausible_complete m fs : valid wide (Request m) fs -> plausible fs = true /\ field_values (B ":method") fs = [m].
Proof.
  intros V. pose proof (shape_complete _ _ V) as S. destruct (required _ _ _ V) as [M C]. split; [|exact M].
  unfold plausible. rewrite (shaped_any [] m), S. cbn [andb]. unfold steered. rewrite M. destruct C as [(N & R & s & p & -> & -> & Sc & W)|(-> & [(-> & -> & v & -> & A & H)|[]])].
  - assert (Nc : bytes_eqb m s_CONNECT = false) by (destruct (bytes_eqb m s_CONNECT) eqn:E; [now apply bytes_eqb_eq in E|reflexivity]). rewrite Nc, (proj2 (matchb_spec _ _) R), (proj2 (matchb_spec _ _) Sc). cbn [negb andb].
    destruct W as [(_ & P & A)|(N1 & N2 & _)].
    + rewrite (proj2 (path_exact _ _) P). apply orb_true_iff. right. cbn [andb]. apply forallb_forall. intros x I. rewrite Forall_forall in A. now apply matchb_spec, A.
    + unfold web_scheme. destruct (bytes_eqb (lower s) s_http) eqn:E1; [now apply bytes_eqb_eq in E1|]. destruct (bytes_eqb (lower s) s_https) eqn:E2; [now apply bytes_eqb_eq in E2|]. reflexivity.
  - rewrite (proj2 (matchb_spec _ _) A), (proj2 (bytes_eqb_eq _ _) eq_refl). now destruct (host_of v).
Qed.
(** The same for the field section of a response, interim or not. *)
Definition answering fs := shaped (Response 0) fs &&
  match field_values (B ":status") fs with [c] => matchb status_code c && negb (decimal_value c =? 101) | _ => false end.
Theorem answering_complete st fs : valid wide (Response st) fs -> answering fs = true.
Proof.
  intros V. pose proof (shape_complete _ _ V) as S. destruct (required _ _ _ V) as (c & M & G & <- & N). unfold answering. rewrite M, (proj2 (matchb_spec _ _) G), (proj2 (Nat.eqb_neq _ _) N).
  cbn [andb negb]. rewrite andb_true_r. rewrite <- S. unfold shaped. f_equal. generalize (@nil bytes). clear. induction fs as [|f l IH]; intros seen; [reflexivity|]. cbn [heading]. rewrite IH. reflexivity.
Qed.

(** A length that is announced consistently and is not that of the content. *)
Definition length_may fs es :=
  match cl_elems (field_values s_content_length fs) with
  | [] => true
  | v :: l => negb (forallb (fun e => matchb content_length e && (decimal_value e =? decimal_value v)) (v :: l)) || (decimal_value v =? octets es) end.
Fixpoint ends_may (es : list event) :=
  match es with [Chunk true _] => true | [Head true fs] => shaped RequestTrailer fs | Chunk false _ :: l => ends_may l | _ => false end.
Definition is_plain_connect fs := match field_values (B ":method") fs with [m] => bytes_eqb m s_CONNECT | _ => false end.
Definition lawfulb es :=
  match es with
  | Head fin fs :: l => plausible fs && (is_plain_connect fs || ((if fin then is_nil_list l else ends_may l) && length_may fs l))
  | _ => false end.
(** What a client may have sent on a stream once it has ended its side:
    one HF request, or a CONNECT and data after it. *)
Definition lawful es := exists m fs fin l, es = Head fin fs :: l /\
  (HFH2Message.request wide m fs es \/ m = s_CONNECT /\ HFH2Message.request wide m fs [Head fin fs]).
Lemma ends_complete es : finish wide RequestTrailer es -> ends_may es = true.
Proof. induction 1 as [d|fs V|d es F IH]; cbn [ends_may]; [reflexivity|now apply shape_complete|exact IH]. Qed.
Lemma length_complete fs es : check_length fs es -> length_may fs es = true.
Proof.
  unfold check_length, length_may, HFGiven.Announces. intros H. destruct (cl_elems _) as [|v l]; [reflexivity|].
  destruct (forallb _ (v :: l)) eqn:F; [|reflexivity]. cbn [negb orb]. apply Nat.eqb_eq. apply H. split; [discriminate|]. rewrite forallb_forall in F.
  split; apply Forall_forall; intros x I; specialize (F _ I); apply andb_true_iff in F as [A E]; [now apply matchb_spec|now apply Nat.eqb_eq].
Qed.
Theorem lawful_complete es : lawful es -> lawfulb es = true.
Proof.
  intros (m & fs & fin & l & -> & H). cbn [lawfulb].
  assert (V : valid wide (Request m) fs) by (destruct H as [[V _]|[_ [V _]]]; exact V). destruct (plausible_complete _ _ V) as [-> M]. cbn [andb]. unfold is_plain_connect. rewrite M.
  destruct (bytes_eqb m s_CONNECT) eqn:C; [reflexivity|]. cbn [orb]. destruct H as [[_ (f & l' & E & R)]|[-> _]]; [|discriminate C]. injection E as <- <-.
  unfold request_end in R. rewrite C in R. destruct R as [R L]. rewrite (length_complete _ _ L), andb_true_r. destruct fin; cbn [closing] in R; [now subst|now apply ends_complete].
Qed.
