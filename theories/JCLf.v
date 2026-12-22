(** * CO-11 (file JCLf): a lone LF, three readings allowed by the RFC

    RFC 9112 §2.2: a recipient MAY recognize a single LF as a line
    terminator and ignore any preceding CR.  If it does not, an LF inside a
    field line is an LF in a field value, and RFC 9110 §5.5 says the
    recipient MUST either reject the message or replace the LF with SP.
    So there are three readings, each from the RFC and none chosen here:

    - [LfEnd]: a lone LF ends the line (RFC 9112 §2.2).  The project's
      Spec relation takes it when [bare_lf_fields] is true; nginx's model
      takes it ([JCLenNgx] and below).
    - [LfReject]: the message is rejected (RFC 9110 §5.5).  Spec takes it
      when [bare_lf_fields] is false.
    - [LfSp]: the LF becomes SP inside the line (RFC 9110 §5.5).

    [lf_read m] is [JCLen.len_read] with the line rule [m]; everything
    after the head is [JCLen.len_body], unchanged.

    - [lf_valid]: each is a valid description.
    - [lf_normal]: on CO-10's normal requests the three agree with
      [len_read]: the parameter changes nothing there.
    - [LNormal]: normal requests whose lines each end in CRLF or in a lone
      LF.  [lf_end_normal], [ngx_lnormal], [lf_agrees], [lf_t1]: on
      streams of these, [lf_read LfEnd] has nginx's model's record, so
      T1's verdicts are nginx's.
    - [lf_modes]: on one such request the three readings cut differently;
      [lf_not_faithful]: only [LfEnd] can be faithful to nginx's model.
    - [lf_pair]: a writer that forwards the bytes it frames with [LfEnd],
      read by [LfSp], violates Q-END; read by [LfEnd] or [LfReject], it
      violates neither target.  A witness in the model only.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes JDDomain JDProfile JCLocal JCComp JCReady JCNgx JCIndep JCLen JCLenNgx.
From FvHttp Require CompStream NgxReqLine NgxHeaders NgxReq NgxNgx.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The readings *)
Inductive lfmode := LfEnd | LfReject | LfSp.

Definition strip (acc : bytes) : bytes := match acc with c :: a => if byte_eqb c CR then a else acc | [] => [] end.

(** Lines end at LF; a CR just before it is dropped. *)
Fixpoint lhead (acc : bytes) (ls : list bytes) (x : bytes) : option (list bytes * bytes) :=
  match x with
  | [] => None
  | b :: x1 =>
      if byte_eqb b LF then
        match rev (strip acc) with
        | [] => Some (rev ls, x1)
        | l => lhead [] (l :: ls) x1
        end
      else lhead (b :: acc) ls x1
  end.

Definition has_lf (l : bytes) : bool := existsb (byte_eqb LF) l.
Definition sp_lf (l : bytes) : bytes := map (fun b => if byte_eqb b LF then SP else b) l.

Definition heads (m : lfmode) (x : bytes) : option (list bytes * bytes) :=
  match m with
  | LfEnd => lhead [] [] x
  | LfReject => match head [] [] x with Some (ls, r) => if existsb has_lf ls then None else Some (ls, r) | None => None end
  | LfSp => match head [] [] x with Some (ls, r) => Some (map sp_lf ls, r) | None => None end
  end.

Definition lf_read (m : lfmode) : rdesc := fun x =>
  match heads m x with
  | Some (_ :: ls, r) => len_body (length x - length r) ls r
  | _ => None
  end.

Lemma lhead_shrinks : forall n x acc ls hs r, length x <= n -> lhead acc ls x = Some (hs, r) -> length r < length x.
Proof.
  induction n as [|n IH]; intros [|b x] acc ls hs r L H; cbn in L; try discriminate; try lia.
  cbn [lhead] in H. destruct (byte_eqb b LF).
  - destruct (rev (strip acc)) as [|c l]; [injection H as _ <-; cbn; lia|].
    apply (IH x _ _ _ _ ltac:(lia)) in H. cbn. lia.
  - apply (IH x _ _ _ _ ltac:(lia)) in H. cbn. lia.
Qed.

Lemma heads_shrinks m x hs r : heads m x = Some (hs, r) -> length r < length x.
Proof.
  destruct m; cbn [heads].
  - apply lhead_shrinks with (n := length x). lia.
  - destruct (head [] [] x) as [[ls r0]|] eqn:E; [|discriminate]. destruct (existsb has_lf ls); [discriminate|].
    intros H. injection H as _ <-. exact (head_shrinks _ _ _ _ _ _ (le_n _) E).
  - destruct (head [] [] x) as [[ls r0]|] eqn:E; [|discriminate].
    intros H. injection H as _ <-. exact (head_shrinks _ _ _ _ _ _ (le_n _) E).
Qed.

Theorem lf_valid m : Valid (lf_read m).
Proof.
  intros s a c k H. unfold lf_read in H. destruct (heads m s) as [[[|l ls] r]|] eqn:E; try discriminate.
  apply heads_shrinks in E. apply len_body_le in H. lia.
Qed.

(** ** Lines of a normal request *)
Lemma vc_crlf b : vchar b = true -> byte_eqb b CR = false /\ byte_eqb b LF = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H|split; reflexivity]. Qed.
Lemma nc_vchar b : nchar b = true -> vchar b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.

Definition lines (q : nreq) : list bytes := q_rl q :: map f_line (q_fs q).
Definition LineOk (l : bytes) : Prop := l <> [] /\ All vchar l.

Lemma lines_ok q : Normal q -> Forall LineOk (lines q).
Proof.
  intros H. constructor.
  - destruct (n_method q H) as (N & Hm & _). destruct (n_target q H) as (u & Et & Hu). split.
    + unfold q_rl. intros X. apply app_eq_nil in X as (X & _). exact (N X).
    + unfold q_rl. rewrite Et. apply Forall_app. split; [eapply Forall_impl; [|exact Hm]; exact bf_up_vchar|].
      constructor; [reflexivity|]. constructor; [reflexivity|]. apply Forall_app. split; [eapply Forall_impl; [|exact Hu]; exact bf_vis_vchar|].
      constructor; [reflexivity|]. repeat constructor.
  - pose proof (n_names q H) as Hn. pose proof (n_values q H) as Hv. apply Forall_map.
    rewrite Forall_forall in Hn, Hv |- *. intros f I. destruct (Hn f I) as (N & Hn1). destruct (Hv f I) as (Hv1 & _). split.
    + unfold f_line. intros X. apply app_eq_nil in X as (X & _). exact (N X).
    + unfold f_line. apply Forall_app. split; [eapply Forall_impl; [|exact Hn1]; exact nc_vchar|].
      constructor; [reflexivity|]. constructor; [reflexivity|exact Hv1].
Qed.

Lemma vchar_has_lf l : All vchar l -> has_lf l = false.
Proof.
  unfold has_lf. induction 1 as [|b l Hb _ IH]; [reflexivity|]. cbn. rewrite IH, orb_false_r.
  destruct (vc_crlf b Hb) as (_ & E). destruct (byte_eqb LF b) eqn:F; [|exact F].
  apply byte_eqb_eq in F. subst b. discriminate Hb.
Qed.

Lemma vchar_sp_lf l : All vchar l -> sp_lf l = l.
Proof. unfold sp_lf. induction 1 as [|b l Hb _ IH]; [reflexivity|]. cbn. rewrite IH. destruct (vc_crlf b Hb) as (_ & ->). reflexivity. Qed.

(** On CO-10's normal requests the parameter changes nothing. *)
Definition eol (b : bool) : bytes := if b then [LF] else crlf.
Definition joined (lns : list bytes) (es : list bool) : bytes := concat (map (fun p => fst p ++ eol (snd p)) (combine lns es)).

Lemma lhead_line l b : forall acc ls x, All vchar l -> Forall (fun c => byte_eqb c CR = false) acc -> rev acc ++ l <> [] ->
  lhead acc ls (l ++ eol b ++ x) = lhead [] ((rev acc ++ l) :: ls) x.
Proof.
  induction l as [|c l IH]; intros acc ls x Hl Ha N.
  - rewrite app_nil_r in *. cbn [app].
    assert (S : strip acc = acc).
    { destruct acc as [|c a]; [reflexivity|]. inversion Ha as [|? ? Hc _]; subst. cbn. rewrite Hc. reflexivity. }
    assert (E : lhead acc ls (eol b ++ x) = match rev acc with [] => Some (rev ls, x) | l => lhead [] (l :: ls) x end).
    { destruct b; cbn [eol crlf app lhead].
      - change (byte_eqb LF LF) with true. cbv iota. rewrite S. reflexivity.
      - change (byte_eqb CR LF) with false. change (byte_eqb LF LF) with true. cbv iota. reflexivity. }
    rewrite E. destruct (rev acc); [contradiction N; reflexivity|reflexivity].
  - inversion Hl as [|? ? Hc Hl']; subst. destruct (vc_crlf c Hc) as (Cr & Lf).
    cbn [app lhead]. rewrite Lf. rewrite IH; [cbn [rev]; rewrite <- app_assoc; reflexivity|exact Hl'|constructor; assumption|].
    cbn [rev]. rewrite <- app_assoc. intros X. apply app_eq_nil in X as (_ & X). discriminate X.
Qed.

Lemma lhead_end b ls x : lhead [] ls (eol b ++ x) = Some (rev ls, x).
Proof. destruct b; reflexivity. Qed.

Lemma lhead_lines : forall lns es ls0 e x, Forall LineOk lns -> length es = length lns ->
  lhead [] ls0 (joined lns es ++ eol e ++ x) = Some (rev ls0 ++ lns, x).
Proof.
  induction lns as [|l lns IH]; intros [|b es] ls0 e x F L; cbn in L; try discriminate.
  - cbn. rewrite lhead_end, app_nil_r. reflexivity.
  - inversion F as [|? ? (N & Hl) F']; subst. unfold joined. cbn [combine map concat fst snd]. fold (joined lns es).
    rewrite <- !app_assoc. rewrite (lhead_line l b [] ls0); [|exact Hl|constructor|exact N].
    cbn [rev app]. rewrite IH by first [exact F'|lia]. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma joined_crlf fs : joined (map f_line fs) (repeat false (length fs)) = f_lines fs.
Proof. induction fs as [|f fs IH]; [reflexivity|]. unfold joined in *. cbn. rewrite IH. reflexivity. Qed.

Theorem lf_normal m q y : Normal q -> lf_read m (q_bytes q ++ y) = Some (length (q_bytes q), length (q_bytes q), q_close q).
Proof.
  intros H. rewrite <- (len_normal q y H). unfold lf_read, len_read. destruct m; cbn [heads].
  - assert (L : lhead [] [] (q_bytes q ++ y) = Some (lines q, q_body q ++ y)).
    { replace (q_bytes q ++ y) with (joined (lines q) (repeat false (length (lines q))) ++ eol false ++ (q_body q ++ y)).
      - exact (lhead_lines _ _ [] false _ (lines_ok q H) (repeat_length _ _)).
      - unfold q_bytes, q_head, lines. cbn [length repeat]. unfold joined. cbn [combine map concat fst snd eol].
        fold (joined (map f_line (q_fs q)) (repeat false (length (map f_line (q_fs q))))).
        rewrite length_map, joined_crlf. rewrite <- !app_assoc. reflexivity. }
    rewrite L, (head_normal q y H). reflexivity.
  - rewrite (head_normal q y H). pose proof (lines_ok q H) as F. unfold lines in F.
    replace (existsb has_lf (q_rl q :: map f_line (q_fs q))) with false; [reflexivity|].
    symmetry. apply not_true_iff_false. intros X. apply existsb_exists in X as (l & I & E).
    rewrite Forall_forall in F. rewrite (vchar_has_lf l (proj2 (F l I))) in E. discriminate E.
  - rewrite (head_normal q y H). pose proof (lines_ok q H) as F. unfold lines in F.
    replace (map sp_lf (q_rl q :: map f_line (q_fs q))) with (q_rl q :: map f_line (q_fs q)); [reflexivity|].
    symmetry. rewrite <- map_id. apply map_ext_in. intros l I. rewrite Forall_forall in F. exact (vchar_sp_lf l (proj2 (F l I))).
Qed.

(** ** Normal requests with lone LFs *)
Record lreq := { lq : nreq; les : list bool; lend : bool }.
Definition l_head (q : lreq) : bytes := joined (lines (lq q)) (les q) ++ eol (lend q).
Definition l_bytes (q : lreq) : bytes := l_head q ++ q_body (lq q).
Definition l_close (q : lreq) : bool := q_close (lq q).
Definition LNormal (q : lreq) : Prop := Normal (lq q) /\ length (les q) = length (lines (lq q)).

Theorem lf_end_normal q y : LNormal q ->
  lf_read LfEnd (l_bytes q ++ y) = Some (length (l_bytes q), length (l_bytes q), l_close q).
Proof.
  intros (H & L). unfold lf_read, heads.
  assert (E : lhead [] [] (l_bytes q ++ y) = Some (lines (lq q), q_body (lq q) ++ y)).
  { unfold l_bytes, l_head. rewrite <- !app_assoc. exact (lhead_lines _ _ [] _ _ (lines_ok _ H) L). }
  rewrite E. unfold lines. replace (length (l_bytes q ++ y) - length (q_body (lq q) ++ y)) with (length (l_head q))
    by (unfold l_bytes; rewrite !length_app; lia).
  rewrite (body_normal _ _ y H). unfold l_bytes. rewrite length_app. reflexivity.
Qed.

(** nginx's model, on the same requests. *)
Lemma eol_crs b x : eol b ++ x = repeat CR (if b then 0 else 1) ++ LF :: x.
Proof. destruct b; reflexivity. Qed.

Lemma ngx_fields_eol : forall fs es e x f, FieldsOk fs -> length es = length fs ->
  length (joined (map f_line fs) es ++ eol e ++ x) < f ->
  NgxHeaders.hrun f NgxHeaders.HStart (joined (map f_line fs) es ++ eol e ++ x) = NgxHeaders.HDone fs x.
Proof.
  induction fs as [|[n v] fs IH]; intros [|b es] e x f (Hn & Hv) Le Lf; cbn in Le; try discriminate.
  - cbn in Lf |- *. destruct e, f as [|[|f]]; cbn in Lf; try lia; reflexivity.
  - inversion Hn as [|? ? (N & Hn1) Hn']; subst. inversion Hv as [|? ? (Hv1 & Hh & Hl) Hv']; subst. cbn [fst snd] in *.
    assert (E : joined (map f_line ((n, v) :: fs)) (b :: es) ++ eol e ++ x =
                n ++ COLON :: (SP :: v) ++ repeat CR (if b then 0 else 1) ++ LF :: (joined (map f_line fs) es ++ eol e ++ x)).
    { unfold joined. cbn [map combine concat fst snd]. fold (joined (map f_line fs) es). unfold f_line. cbn [fst snd].
      rewrite <- !app_assoc. cbn [app]. rewrite eol_crs. reflexivity. }
    rewrite E in Lf |- *.
    destruct (NgxHeaders.line_fwd n (SP :: v) (if b then 0 else 1) (joined (map f_line fs) es ++ eol e ++ x) f) as (f' & L' & ->).
    + exact N.
    + eapply Forall_impl; [|exact Hn1]. intros c Hc. apply (nb_nchar c Hc).
    + constructor; [repeat split; discriminate|]. eapply Forall_impl; [|exact Hv1]. exact nb_vchar.
    + exact Lf.
    + rewrite (sp_trim_tidy v Hh Hl).
      rewrite (NgxHeaders.emit_done _ n v f' _ fs x (IH es e x f' (conj Hn' Hv') ltac:(lia) L')).
      replace (forallb Deviation.alnum_dash n) with true; [reflexivity|].
      symmetry. apply forallb_forall. intros c Hc. apply (nb_nchar c). exact (proj1 (Forall_forall _ _) Hn1 c Hc).
Qed.

Theorem ngx_lnormal lim q y : LNormal q ->
  NgxReq.ngx_req lim (l_bytes q ++ y) = NgxReq.NAccept (q_m (lq q)) (q_t (lq q)) (1, 1) (q_fs (lq q)) (q_body (lq q)) y (l_close q).
Proof.
  intros (H & L). destruct (les q) as [|b es] eqn:Es; [discriminate L|]. cbn in L.
  apply (ngx_from lim (lq q) _ (joined (map f_line (q_fs (lq q))) es ++ eol (lend q) ++ (q_body (lq q) ++ y))); [exact H| |].
  - replace (l_bytes q ++ y) with (q_rl (lq q) ++ eol b ++ (joined (map f_line (q_fs (lq q))) es ++ eol (lend q) ++ (q_body (lq q) ++ y))).
    + apply ngx_rl_eol; [exact H|destruct b; [right|left]; reflexivity].
    + unfold l_bytes, l_head, lines. rewrite Es. unfold joined. cbn [combine map concat fst snd].
      rewrite <- !app_assoc. reflexivity.
  - unfold NgxHeaders.ngx_headers. rewrite length_map in L. apply ngx_fields_eol; [exact (normal_fields _ H)|lia|lia].
Qed.

(** ** Streams *)
Section Gen.
  Context {A : Type} (ser : A -> bytes) (cl : A -> bool).
  Fixpoint gcuts (p : nat) (qs : list A) : list (nat * nat * nat) :=
    match qs with
    | [] => []
    | q :: qs => let e := p + length (ser q) in (p, e, e) :: (if cl q then [] else gcuts e qs)
    end.
  Definition gstream (qs : list A) : bytes := concat (map ser qs).
  Definition GEnds (P : A -> Prop) (r : rdesc) : Prop :=
    forall q y, P q -> r (ser q ++ y) = Some (length (ser q), length (ser q), cl q).

  Theorem gstream_run P r : GEnds P r -> r [] = None -> (forall q, 0 < length (ser q)) ->
    forall qs, Forall P qs -> run r (gstream qs) = gcuts 0 qs.
  Proof.
    intros Hr N Z qs F. unfold run.
    assert (G : forall f p, length (gstream qs) <= f -> go f r p (gstream qs) = gcuts p qs).
    { induction F as [|q qs Hq F IH]; intros f p L.
      - destruct f; [reflexivity|]. cbn. rewrite N. reflexivity.
      - unfold gstream in *. cbn [map concat] in *. rewrite length_app in L. pose proof (Z q) as Zq.
        destruct f as [|f]; [lia|]. cbn [go gcuts]. rewrite (Hr _ _ Hq). f_equal. destruct (cl q); [reflexivity|].
        rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. apply IH. lia. }
    apply G. lia.
  Qed.
End Gen.

Lemma l_bytes_pos q : 0 < length (l_bytes q).
Proof. unfold l_bytes, l_head. rewrite !length_app. destruct (lend q); cbn; lia. Qed.

Definition LKept (early : bytes -> bytes -> bool) (q : lreq) : Prop := LNormal q /\ early (q_m (lq q)) (q_t (lq q)) = false.

Theorem lf_agrees lim early qs : Forall (LKept early) qs ->
  run (lf_read LfEnd) (gstream l_bytes qs) = gcuts l_bytes l_close 0 qs /\
  ngx_real lim early (gstream l_bytes qs) = gcuts l_bytes l_close 0 qs.
Proof.
  intros F. split.
  - apply (gstream_run l_bytes l_close (LKept early)); [|reflexivity|exact l_bytes_pos|exact F].
    intros q y (H & _). apply lf_end_normal, H.
  - unfold ngx_real. rewrite <- (proj1 (ngx_cuts lim early _)).
    apply (gstream_run l_bytes l_close (LKept early)); [|reflexivity|exact l_bytes_pos|exact F].
    intros q y (H & E). unfold desc_of, NgxNgx.ngx_mr. rewrite (ngx_lnormal lim q y H), E, orb_false_r, length_app.
    pose proof (l_bytes_pos q) as P. replace (length y <? length (l_bytes q) + length y) with true by (symmetry; apply Nat.ltb_lt; lia).
    replace (length (l_bytes q) + length y - length y) with (length (l_bytes q)) by lia. reflexivity.
Qed.

Theorem lf_t1 lim early qs w : Forall (LKept early) qs -> concat w = gstream l_bytes qs ->
  (QCross (sys w (lf_read LfEnd)) <-> QCross (realsys w (ngx_real lim early))) /\
  (QEnd (sys w (lf_read LfEnd)) <-> QEnd (realsys w (ngx_real lim early))).
Proof.
  intros F E. destruct (lf_agrees lim early qs F) as (E1 & E2).
  assert (S : sys w (lf_read LfEnd) = realsys w (ngx_real lim early)) by (unfold sys, realsys; rewrite E, E1, E2; reflexivity).
  rewrite S. split; reflexivity.
Qed.

(** ** The three readings differ *)
Definition lone_q : lreq :=
  {| lq := {| q_m := str "POST"; q_t := str "/"; q_fs := [(str "Host", str "a"); (str "Content-Length", str "2")]; q_body := str "xx" |};
     les := [false; true; false]; lend := false |}.

Lemma lone_bytes : l_bytes lone_q = lone_lf.
Proof. vm_compute. reflexivity. Qed.

Lemma lone_normal : LNormal lone_q.
Proof.
  split; [|reflexivity]. constructor.
  - split; [discriminate|split; [repeat constructor|split; discriminate]].
  - exists []. split; [reflexivity|constructor].
  - repeat constructor; discriminate.
  - repeat constructor.
  - intros k I. unfold singles in I. cbn [map In] in I. repeat (destruct I as [<-|I]; [vm_compute; lia|]). destruct I.
  - exists (str "a"). split; [reflexivity|]. exists [x61], [], []. split; [reflexivity|split; [repeat constructor; discriminate|left; reflexivity]].
  - reflexivity.
  - split; [discriminate|split; [repeat constructor|reflexivity]].
  - constructor.
  - reflexivity.
Qed.

Theorem lf_modes :
  run (lf_read LfEnd) lone_lf = [(0, length lone_lf, length lone_lf)] /\
  ngx_real 100 (fun _ _ => false) lone_lf = run (lf_read LfEnd) lone_lf /\
  run (lf_read LfReject) lone_lf = [] /\
  run (lf_read LfSp) lone_lf = [(0, length lone_lf - 2, length lone_lf - 2)].
Proof. vm_compute. repeat split. Qed.

Theorem lf_not_faithful :
  ~ MarksFaithful (lf_read LfReject) (ngx_real 100 (fun _ _ => false)) /\
  ~ MarksFaithful (lf_read LfSp) (ngx_real 100 (fun _ _ => false)).
Proof. split; intros F; specialize (F lone_lf); vm_compute in F; discriminate F. Qed.

(** A writer that frames with [m] and forwards each message's bytes
    unchanged. *)
Definition fwd (m : lfmode) (x : bytes) : list bytes :=
  map (fun c => firstn (snd (fst c) - fst (fst c)) (skipn (fst (fst c)) x)) (run (lf_read m) x).

Lemma exact_safe w r : Forall (fun x => x <> []) w ->
  run r (concat w) = map (fun ab => (fst ab, snd ab, snd ab)) (wmsgs 0 w) -> ~ QCross (sys w r) /\ ~ QEnd (sys w r).
Proof.
  intros Ne E. assert (W : WChain 0 (wmsgs 0 w)) by (apply wmsgs_chain; exact Ne).
  unfold sys. rewrite E. split.
  - intros (s & m & c & I & H). cbn [rd wr] in *. apply in_map_iff in I as ((a & b) & X & J). cbn in X. injection X as <- <- <-.
    exact (H a b J (conj eq_refl (le_n _))).
  - intros (s & m & c & b' & I & J' & N). cbn [rd wr] in *. apply in_map_iff in I as ((a & b) & X & J). cbn in X. injection X as <- <- <-.
    exact (N (wchain_unique _ _ _ _ _ W J J')).
Qed.

Theorem lf_pair :
  fwd LfEnd lone_lf = [lone_lf] /\
  QEnd (sys [lone_lf] (lf_read LfSp)) /\
  (~ QCross (sys [lone_lf] (lf_read LfEnd)) /\ ~ QEnd (sys [lone_lf] (lf_read LfEnd))) /\
  (~ QCross (sys [lone_lf] (lf_read LfReject)) /\ ~ QEnd (sys [lone_lf] (lf_read LfReject))).
Proof.
  split; [vm_compute; reflexivity|]. split; [|split].
  - exists 0, (length lone_lf - 2), (length lone_lf - 2), (length lone_lf).
    vm_compute. split; [left; reflexivity|split; [left; reflexivity|discriminate]].
  - apply exact_safe; [repeat constructor; discriminate|]. vm_compute. reflexivity.
  - assert (R : rd (sys [lone_lf] (lf_read LfReject)) = []) by (vm_compute; reflexivity).
    split; [intros (s & m & c & I & _)|intros (s & m & c & b' & I & _)]; rewrite R in I; destruct I.
Qed.
