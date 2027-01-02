(** * SK-Q7-E3-C2 (file SKPartMany): a response of several parts that breaks
      off (T138)

    [SKPart.Read] has nothing of a 206 of several parts that is not there to
    its end.  Here is what is there, and when it can be used.
    - [Cut_body]: the content so far: the parts with the delimiter after them
      ([ts]), and the text of a part that is still open;
    - [cut_parts]: whatever comes next, the parts with a delimiter after them
      are the first parts of the whole, and the open text has a beginning in
      common with the next one;
    - [Usable]: of an open part: its header is there with the empty line, and
      its own Content-Range says how long it is.  What is used is no more
      than that length: the octets after it can be those of a delimiter
      ([SKPartManyEx.past_the_part]);
    - [Read_many], [many_true]: if the whole is true ([SKPart.True_all]), so
      is each piece that is read in this way, and a length that the header of
      such a part states is that of the content.  So
      [SKPart.T_many] has a case for what broke off;
    - [Has], [cut_body_one], [cut_octet], [cut_whole]: such responses together
      with those of [SKPart.Read], under one strong tag.

    HF's [HFCacheRange.extracted] and [store] have no such case, so
    [SKPartRun.New_bit] has none: a cache of [SKPartRun] does not store such
    a response when it breaks off.  This is a theorem on what a cache could
    use, not on a run.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules H1Ser Conditional Range Cache CacheMore Origin Client206 HFContext HFOrigin HFStatus HFVia HFMedia HFMultipart HFReceive HFRepr HFCacheRange SKReuse SKCacheRun SKPart.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The text so far *)
(** After a delimiter.  [Some t]: a part is open, and [t] is its text so
    far, which may have the beginning of a delimiter at its end. *)
Inductive Open_from (bnd : bytes) : list bytes -> option bytes -> bytes -> Prop :=
| O_end w : Open_from bnd [] None w
| O_open p t : Blank p -> (exists k, t = crlf ++ k) -> Open_from bnd [] (Some t) (p ++ t)
| O_part p t ts o w : Blank p -> (exists k, t = crlf ++ k) -> occurs (delimiter bnd) t = false -> Open_from bnd ts o w -> Open_from bnd (t :: ts) o (p ++ t ++ delimiter bnd ++ w).
Definition Cut_body (bnd : bytes) (ts : list bytes) (o : option bytes) (x : bytes) : Prop := BoundaryOk bnd /\ exists u w, crlf ++ x = u ++ delimiter bnd ++ w /\ occurs (delimiter bnd) u = false /\ Open_from bnd ts o w.
Lemma cut_delim bnd u r : BoundaryOk bnd -> occurs (delimiter bnd) u = false -> cut_at (delimiter bnd) (u ++ delimiter bnd ++ r) = Some (u, r).
Proof. intros B O. exact (cut_first ([LF; x2d; x2d] ++ bnd) u r (boundary_no_cr bnd B) O). Qed.
Lemma pad_same p p' k k' : Blank p -> Blank p' -> p ++ crlf ++ k = p' ++ crlf ++ k' -> crlf ++ k = crlf ++ k'.
Proof. intros B B' E. apply (f_equal ltrim) in E. rewrite !ltrim_pad in E by assumption. exact E. Qed.
Lemma blank_not_close p k r : Blank p -> p ++ crlf ++ k <> [x2d; x2d] ++ r.
Proof. intros B E. apply (f_equal ltrim) in E. rewrite ltrim_pad in E by assumption. discriminate E. Qed.
Lemma open_enclosed bnd ts o w : BoundaryOk bnd -> Open_from bnd ts o w -> forall ts' w' z, Enclosed false bnd ts' w' -> Apart bnd ts' -> w ++ z = w' ->
  exists more, ts' = ts ++ more /\ forall t, o = Some t -> exists t' rest s, more = t' :: rest /\ t ++ z = t' ++ s.
Proof.
  intros Bo O. induction O as [w|p t B (k & ->)|p t ts o w B (k & ->) Oc O IH]; intros ts' w' z En Ap E.
  - exists ts'. split; [reflexivity|discriminate].
  - exists ts'. split; [reflexivity|]. intros t T. injection T as <-. destruct En as [p' e _ _|p' t' ts' w' [B' _] (k' & ->) En].
    + exfalso. rewrite <- !app_assoc in E. exact (blank_not_close _ _ _ B E).
    + exists (crlf ++ k'), ts', (delimiter bnd ++ w'). split; [reflexivity|]. rewrite <- !app_assoc in E |- *. exact (pad_same _ _ _ _ B B' E).
  - destruct En as [p' e _ _|p' t' ts' w' [B' _] (k' & ->) En].
    + exfalso. rewrite <- !app_assoc in E. exact (blank_not_close _ _ _ B E).
    + inversion Ap as [|? ? A1 A2]; subst. rewrite <- !app_assoc in E. apply (pad_same _ _ _ _ B B') in E. rewrite !(app_assoc crlf) in E. pose proof (f_equal (cut_at (delimiter bnd)) E) as C. rewrite !cut_delim in C by assumption. injection C as -> C.
      destruct (IH _ _ _ En A2 C) as (more & -> & H). exists more. split; [reflexivity|exact H].
Qed.
Theorem cut_parts bnd ts o x z ts' : Cut_body bnd ts o x -> MultiBody false bnd ts' (x ++ z) -> Apart bnd ts' -> exists more, ts' = ts ++ more /\ forall t, o = Some t -> exists t' rest s, more = t' :: rest /\ t ++ z = t' ++ s.
Proof.
  intros (Bo & u & w & E & Oc & O) (_ & _ & u' & w' & E' & Oc' & En) Ap. rewrite app_assoc, E in E'. rewrite <- !app_assoc in E'. pose proof (f_equal (cut_at (delimiter bnd)) E') as C. rewrite !cut_delim in C by assumption. injection C as _ C. exact (open_enclosed _ _ _ _ Bo O _ _ _ En Ap C).
Qed.

(** ** A part that is open *)
Definition Usable (t : bytes) (b : bpart) (a e : nat) : Prop := PartOf b t /\ a <= e /\ (client_part (b_fields b) = Some (CRSatU a e) \/ exists n, client_part (b_fields b) = Some (CRSat a e n)).
Lemma fields_lines fs : Forall (fun f => field_ok f = true) fs -> Forall LineOk fs.
Proof. apply Forall_impl. exact field_line_ok. Qed.
Lemma text_more fs d t z : PartText fs d t -> PartText fs (d ++ z) (t ++ z).
Proof. intros (ls & F & ->). exists ls. split; [exact F|]. now rewrite <- !app_assoc. Qed.
Theorem open_part t b b' t' z s : PartOf b t -> PartOf b' t' -> t ++ z = t' ++ s -> b_fields b = b_fields b' /\ b_data b ++ z = b_data b' ++ s.
Proof. intros (P & K) (P' & K') E. pose proof (text_more _ _ _ z P) as Q. pose proof (text_more _ _ _ s P') as Q'. rewrite <- E in Q'. exact (part_one _ _ _ _ _ (fields_lines _ K) (fields_lines _ K') Q Q'). Qed.

Lemma true_start (body : bytes) x (d : bytes) k : d = firstn (len d) (skipn x body) -> firstn k d = firstn (len (firstn k d)) (skipn x body).
Proof. intros X. rewrite X at 1. rewrite firstn_firstn, length_firstn. reflexivity. Qed.

(** ** What the client reads *)
Definition piece_of (p : nat * bytes) : piece := mkPiece (fst p) (snd p).
Inductive Open_piece : option bytes -> list piece -> list bpart -> Prop :=
| Op_none o : Open_piece o [] []
| Op_some t b a e : Usable t b a e -> Open_piece (Some t) [mkPiece a (firstn (S e - a) (b_data b))] [b].
(** [bs]: the parts whose header is there. *)
Definition Read_many (a : resp) (bs : list bpart) (ps : list piece) : Prop := status a = 206 /\ values s_content_range a = [] /\ exists v m bnd ts o, values s_content_type a = [v] /\ MediaText m v /\ ByteRanges m bnd /\ Cut_body bnd ts o (rbody a) /\
  exists done l bo po, Forall2 PartOf done ts /\ map Some l = map (fun b => placed (b_fields b) (b_data b)) done /\ Open_piece o po bo /\ ps = map piece_of l ++ po /\ bs = done ++ bo.
Lemma parts_first ps ts more qs : Forall2 PartOf ps ts -> Forall2 PartOf qs (ts ++ more) -> exists rest, qs = ps ++ rest /\ Forall2 PartOf rest more.
Proof. intros F G. apply Forall2_app_inv_r in G as (q1 & q2 & G1 & G2 & ->). exists q2. split; [f_equal; exact (parts_one _ _ _ G1 F)|exact G2]. Qed.
Lemma some_map {A B} (f : A -> option B) l1 l2 m1 m : map Some m1 = map f l1 -> map Some m = map f (l1 ++ l2) -> exists m2, m = m1 ++ m2 /\ map Some m2 = map f l2.
Proof.
  revert m1 m. induction l1 as [|x l1 IH]; intros [|y m1] m E F; try discriminate E; [exists m; auto|]. cbn in E, F. destruct m as [|y' m]; [discriminate F|]. cbn in F. injection E as E1 E2. injection F as F1 F2. rewrite <- E1 in F1. injection F1 as ->. destruct (IH _ _ E2 F2) as (m2 & -> & H). exists m2. auto.
Qed.
Theorem many_true W year t q a a' e bs ps : True_all W year t q a -> Received a a' e -> Read_many a' bs ps -> req_method q = s_GET ->
  exists r, W t q = Some r /\ Tells r a' /\ Forall (true_piece (sh_body r)) ps /\ forall b x y n, In b bs -> client_part (b_fields b) = Some (CRSat x y n) -> n = len (sh_body r).
Proof.
  intros (_ & T6 & Tl) (St & F & z & B & _) (S6 & N & v & m & bnd & ts & o & V & M & R & C & done & l & bo & po & Fd & El & Op & -> & ->) G. assert (Sa : status a = 206) by congruence. destruct (T6 Sa G) as (r & E & T & (ps0 & H) & I). specialize (I _ H). exists r. split; [exact E|]. split; [intros x; rewrite F; apply T|].
  destruct H as (_ & [(p & Pl & _)|(Nr & v' & m' & bnd' & ts' & qs & V' & M' & R' & MB & Ap & Fq & Eq)]); [exfalso; unfold placed, client_part in Pl; unfold values in N; rewrite F in N; rewrite N in Pl; discriminate Pl|].
  unfold values in V, V'. rewrite F in V. rewrite V in V'. injection V' as <-. assert (Qb : bnd' = bnd) by (pose proof (media_one _ _ _ M M') as <-; destruct R as (_ & _ & R0), R' as (_ & _ & R0'); congruence). subst bnd'. rewrite B in MB. destruct (cut_parts _ _ _ _ _ _ C MB Ap) as (more & -> & Ho). destruct (parts_first _ _ _ _ Fd Fq) as (rest & -> & Fr). destruct (some_map _ _ _ _ _ El Eq) as (l2 & -> & El2). apply Forall_app in I as [I1 I2].
  assert (Nn : forall b x y n, In b (done ++ rest) -> client_part (b_fields b) = Some (CRSat x y n) -> n = len (sh_body r)).
  { intros b x y n Ib Cb. apply (Tl G _ _ E). apply (T_many _ v m bnd (ts ++ more) (done ++ rest) b x y n Sa Nr V M R); auto. rewrite B. exact MB. }
  assert (D : Forall (true_piece (sh_body r)) (map piece_of l)) by (apply Forall_map; refine (Forall_impl _ _ I1); intros p (X & _); exact X).
  destruct Op as [o|t0 b x e0 (Pb & Lx & Cb)]; [rewrite !app_nil_r; split; [exact D|]; intros b x y n Ib; apply (Nn b x y n), in_or_app; now left|].
  destruct (Ho _ eq_refl) as (t' & rest' & s & -> & Et). inversion Fr as [|b' ? rs ? Pb' Fr']; subst. destruct (open_part _ _ _ _ _ _ Pb Pb' Et) as (Ef & Ed). split.
  - apply Forall_app. split; [exact D|]. constructor; [|constructor]. destruct l2 as [|[x' d'] l2]; [discriminate El2|]. cbn [map] in El2. injection El2 as El2 _. inversion I2 as [|? ? (X & _) _]; subst. unfold true_piece in *. cbn [p_data p_first fst snd] in *.
    rewrite <- Ef in El2. unfold placed in El2. assert (Q : x' = x /\ d' = b_data b' /\ len d' = S e0 - x).
    { destruct Cb as [Cb|(n & Cb)]; rewrite Cb in El2; destruct (_ && _) eqn:K; try discriminate El2; injection El2 as -> ->; apply andb_true_iff in K as [_ K]; apply Nat.eqb_eq in K; auto. }
    destruct Q as (-> & -> & Ld). assert (Pr : firstn (S e0 - x) (b_data b) = firstn (len (b_data b)) (b_data b')).
    { pose proof (f_equal (fun u => firstn (Nat.min (len (b_data b)) (S e0 - x)) u) Ed) as K. cbn beta in K. rewrite !firstn_app in K. replace (Nat.min (len (b_data b)) (S e0 - x) - len (b_data b)) with 0 in K by lia. replace (Nat.min (len (b_data b)) (S e0 - x) - len (b_data b')) with 0 in K by lia. rewrite !firstn_O, !app_nil_r in K.
      rewrite <- (firstn_all (b_data b)) at 1. rewrite firstn_firstn, (Nat.min_comm (S e0 - x)), K. rewrite <- (firstn_all (b_data b')) at 2. now rewrite firstn_firstn, Ld. }
    rewrite Pr. exact (true_start _ _ _ _ X).
  - intros b0 x0 y0 n0 Ib C0. apply in_app_or in Ib as [Ib|[<-|[]]]; [apply (Nn b0 x0 y0), C0; apply in_or_app; now left|]. rewrite Ef in C0. apply (Nn b' x0 y0), C0. apply in_or_app. right. now left.
Qed.

(** ** Together with the others, under one strong tag *)
(** [SKPart.Fine] with this reading too. *)
Definition Has (W : world) (year : nat) (s : source) : Prop := Fine W year s \/ (True_all W year (so_at s) (so_ask s) (so_made s) /\ Received (so_made s) (so_has s) (so_end s) /\ (exists bs, Read_many (so_has s) bs (so_ps s)) /\ req_method (so_ask s) = s_GET).
Lemma has_true W year s : Has W year s -> exists r, W (so_at s) (so_ask s) = Some r /\ Tells r (so_has s) /\ Forall (true_piece (sh_body r)) (so_ps s).
Proof.
  intros [(T & R & Rd & G & C)|(T & R & (bs & Rd) & G)].
  - destruct (read_true _ _ _ _ _ _ _ _ T R Rd G C) as (r & E & Te & F & _). eauto.
  - destruct (many_true _ _ _ _ _ _ _ _ _ T R Rd G) as (r & E & Te & F & _). eauto.
Qed.
Theorem cut_body_one W year tg e l : Strong_res W -> l <> [] -> (forall s, In s l -> Has W year s /\ Part_of tg e s) -> exists b, forall s, In s l -> (exists r, W (so_at s) (so_ask s) = Some r /\ sh_body r = b) /\ Forall (true_piece b) (so_ps s).
Proof.
  intros St N H. destruct l as [|s0 l]; [now destruct N|]. destruct (H s0 (or_introl eq_refl)) as (F0 & P0 & E0 & K). destruct (has_true _ _ _ F0) as (r0 & Er & Te & _). exists (sh_body r0). intros s I.
  destruct (H s I) as (Fs & P & E & _). destruct (has_true _ _ _ Fs) as (r & Er' & Te' & F). assert (Q : sh_body r = sh_body r0) by exact (St _ _ _ _ _ _ _ _ P P0 Er' Er (Te' _ E) (Te _ E0) K).
  split; [exists r; auto|]. rewrite <- Q. exact F.
Qed.
Theorem cut_octet W year tg e l : Strong_res W -> (forall s, In s l -> Has W year s /\ Part_of tg e s) -> forall s, In s l -> exists r, W (so_at s) (so_ask s) = Some r /\ forall i v, has_byte (held l) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros St H s I. destruct (cut_body_one _ _ _ _ l St ltac:(intros ->; destruct I) H) as (b & B). destruct (B _ I) as ((r & E & <-) & _). exists r. split; [exact E|]. apply held_true. intros s' I'. exact (proj2 (B _ I')).
Qed.
(** The length: as in [SKPart.Told], or by the header of a part that has
    come. *)
Definition Told_part (s : source) (n : nat) : Prop := exists bs b x y, Read_many (so_has s) bs (so_ps s) /\ In b bs /\ client_part (b_fields b) = Some (CRSat x y n).
Theorem cut_whole W year tg e l s0 d : Strong_res W -> (forall s, In s l -> Has W year s /\ Part_of tg e s) -> In s0 l ->
  (Told_part s0 (len d) \/ (Fine W year s0 /\ Told s0 (len d) /\ (so_end s0 = false -> status (so_has s0) = 206 -> values s_content_range (so_has s0) <> []))) ->
  (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 d] i v) -> forall s, In s l -> exists r, W (so_at s) (so_ask s) = Some r /\ d = sh_body r.
Proof.
  intros St H I0 T C s I. destruct (cut_body_one _ _ _ _ l St ltac:(intros ->; destruct I) H) as (b & B). assert (L : len d = len b).
  { destruct (B _ I0) as ((r0 & E0 & Q0) & _). destruct T as [(bs & p & x & y & Rd & Ip & Cp)|(F & T & M)].
    - assert (K : True_all W year (so_at s0) (so_ask s0) (so_made s0) /\ Received (so_made s0) (so_has s0) (so_end s0) /\ req_method (so_ask s0) = s_GET) by (destruct (proj1 (H _ I0)) as [(A1 & A2 & _ & A3 & _)|(A1 & A2 & _ & A3)]; auto).
      destruct K as (A1 & A2 & A3). destruct (many_true _ _ _ _ _ _ _ _ _ A1 A2 Rd A3) as (r & E & _ & _ & Nn). rewrite E0 in E. injection E as <-. rewrite <- Q0. exact (Nn _ _ _ _ Ip Cp).
    - destruct (told_made _ _ _ _ F T M) as (r & E & Ln). rewrite E0 in E. injection E as <-. now rewrite <- Q0. }
  destruct (B _ I) as ((r & E & Qr) & _). exists r. split; [exact E|]. rewrite Qr. apply (all_there _ (held l)); [|exact C|exact L]. apply held_true. intros s' I'. exact (proj2 (B _ I')).
Qed.
