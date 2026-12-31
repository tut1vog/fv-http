(** * DELTA101, DELTA102: what nginx passes on, and that nginx reads it so

    nginx accepts requests that a strict sender cannot write, and passes them
    on.  [Pair.ngx_fwd_ok] excludes them, and [ReqFwdDev.ngx_fwd_ok_dev] and
    [NgxH2Pair.qser_ok_ws] take in some.  Here is the class that follows from
    nginx's own parser, with nothing asked of the client:

    - [Passable]: a method of the letters that nginx takes, not CONNECT; a
      target that is "/" and then any octets but SP and controls (so "{",
      "#" and the octets from 0x80 on are in); fields whose name has only
      letters, digits and "-", and whose value has any octets but NUL, CR
      and LF, with no SP at its ends (so controls, and HTAB at the ends, are
      in);
    - [headers_passed]: the fields that nginx's parser gives are of that kind,
      whatever octets it was given;
    - [line_text], [headers_text]: nginx's parsers on a text written with such
      parts give these parts, and stop where they were written to stop;
    - [text_read]: so if nginx takes the request at the head of
      [qser_sp hex m t fs QLen b ++ y], it is [m], [t], [fs], [b], and what is
      left is [y].
    It may still refuse the request.  No axiom. *)
From Stdlib Require Import NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation H1Ser FwdSer NgxHeaders NgxReqLine NgxReq HapChunked ReqFwd Pair ReqFwdSp.
From FvHttp Require ReqFwdDev.
Import ListNotations.
Local Open Scope list_scope.

Record Passed_field (f : field) : Prop := mkPassed {
  pf_name : fst f <> [];
  pf_dash : forallb alnum_dash (fst f) = true;
  pf_value : Forall vbyte (snd f);
  pf_ends : sp_trim (snd f) = snd f }.
Record Passable (m t : bytes) (fs : list field) : Prop := mkPassable {
  pa_method : m <> [] /\ all method_char m;
  pa_connect : bytes_eqb m s_CONNECT = false;
  pa_target : exists u, t = x2f :: u /\ all uri_byte u;
  pa_fields : Forall Passed_field fs }.

(** ** Values *)
Lemma ltrim_sp_in u b : In b (ltrim_sp u) -> In b u.
Proof. induction u as [|c u IH]; [auto|]. cbn [ltrim_sp]. destruct (byte_eqb c SP); [right; auto|auto]. Qed.
Lemma sp_trim_in u b : In b (sp_trim u) -> In b u.
Proof. unfold sp_trim. intros H. apply in_rev, ltrim_sp_in, in_rev, ltrim_sp_in in H. exact H. Qed.
Lemma ltrim_sp_head u : ltrim_sp u = [] \/ exists b w, ltrim_sp u = b :: w /\ byte_eqb b SP = false.
Proof. induction u as [|b u IH]; [auto|]. cbn [ltrim_sp]. destruct (byte_eqb b SP) eqn:E; [exact IH|right; eauto]. Qed.
Lemma ltrim_sp_idem u : ltrim_sp (ltrim_sp u) = ltrim_sp u.
Proof. destruct (ltrim_sp_head u) as [E|(b & w & E & N)]; rewrite E; [reflexivity|]. cbn [ltrim_sp]. rewrite N. reflexivity. Qed.
Lemma rev_trim b w : byte_eqb b SP = false -> rev (ltrim_sp (rev (b :: w))) = b :: rev (ltrim_sp (rev w)).
Proof.
  intros N. cbn [rev]. rewrite ltrim_sp_snoc. destruct (ltrim_sp (rev w)) as [|c l]; [cbn [ltrim_sp]; rewrite N; reflexivity|].
  rewrite rev_app_distr. reflexivity.
Qed.
Lemma sp_trim_idem u : sp_trim (sp_trim u) = sp_trim u.
Proof.
  unfold sp_trim. destruct (ltrim_sp_head u) as [E|(b & w & E & N)]; rewrite E; [reflexivity|]. rewrite (rev_trim b w N).
  assert (H : ltrim_sp (b :: rev (ltrim_sp (rev w))) = b :: rev (ltrim_sp (rev w))) by (cbn [ltrim_sp]; rewrite N; reflexivity). rewrite H.
  rewrite (rev_trim b _ N), rev_involutive, ltrim_sp_idem. reflexivity.
Qed.
Lemma sp_trim_sp v : sp_trim (SP :: v) = sp_trim v. Proof. reflexivity. Qed.

(** ** What the parser gives *)
Lemma headers_back fs : forall f x r, hrun f HStart x = HDone fs r -> Forall Passed_field fs.
Proof.
  assert (G : forall k f x fs0 r, f <= k -> hrun f HStart x = HDone fs0 r -> Forall Passed_field fs0).
  { induction k as [|k IH]; intros f x fs0 r L H; [replace f with 0 in H by lia; discriminate H|].
    destruct (line_back _ _ _ _ H) as [(-> & _)|(n & s & j & x1 & f' & fs' & Lf & _ & N & _ & V & H' & ->)]; [constructor|].
    pose proof (IH f' x1 fs' r ltac:(lia) H') as T. destruct (forallb alnum_dash n) eqn:A; [|exact T]. constructor; [|exact T].
    split; cbn [fst snd]; [exact N|exact A| |apply sp_trim_idem]. rewrite Forall_forall in V |- *. intros b I. exact (V b (sp_trim_in _ _ I)). }
  intros f x r H. exact (G f f x fs r (Nat.le_refl _) H).
Qed.
Theorem headers_passed x fs r : ngx_headers x = HDone fs r -> Forall Passed_field fs.
Proof. exact (headers_back fs _ x r). Qed.

(** ** What it reads of such a text *)
Lemma dash_name n : forallb alnum_dash n = true -> Forall (fun b => name_byte b = true) n.
Proof. intros H. apply Forall_forall. intros b I. pose proof (proj1 (forallb_forall _ _) H b I) as A. destruct b; first [discriminate A|reflexivity]. Qed.
Lemma fields_run fs y : Forall Passed_field fs -> forall f, length (flat_map ser_field_sp fs ++ CRLF_b ++ y) < f -> hrun f HStart (flat_map ser_field_sp fs ++ CRLF_b ++ y) = HDone fs y.
Proof.
  induction 1 as [|[n v] fs [N A V E] F IH]; intros f L.
  - destruct f as [|[|f]]; cbn in L; [lia|lia|]. reflexivity.
  - cbn [fst snd] in *. cbn [flat_map] in *.
    assert (Q : (ser_field_sp (n, v) ++ flat_map ser_field_sp fs) ++ CRLF_b ++ y = n ++ COLON :: (SP :: v) ++ repeat CR 1 ++ LF :: (flat_map ser_field_sp fs ++ CRLF_b ++ y)).
    { unfold ser_field_sp at 1. cbn [fst snd]. unfold CRLF_b at 1. cbn [repeat]. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity. }
    rewrite Q in *. destruct (line_fwd n (SP :: v) 1 (flat_map ser_field_sp fs ++ CRLF_b ++ y) f N (dash_name n A)) as (f' & L' & R); [constructor; [repeat split; discriminate|exact V]|exact L|].
    rewrite R, A, sp_trim_sp, E. cbn [negb]. rewrite (IH f' L'). cbn [emit]. rewrite !rev_involutive. reflexivity.
Qed.
Theorem headers_text fs y : Forall Passed_field fs -> ngx_headers (flat_map ser_field_sp fs ++ CRLF_b ++ y) = HDone fs y.
Proof. intros F. exact (fields_run fs y F _ (Nat.lt_succ_diag_r _)). Qed.

Definition sent_line (m t r : bytes) : bytes := m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ r.
Theorem line_text m t fs r : Passable m t fs -> ngx_reqline (sent_line m t r) = LDone (m, t, (1, 1)) r.
Proof.
  intros [(N & A) Nc (u & -> & U) _]. assert (Co : is_connect (rev m) = false) by (rewrite ReqFwdDev.ngx_connect_rev; exact Nc).
  apply ngx_reqline_refines. exists [], (m ++ [SP] ++ (x2f :: u) ++ [SP] ++ http_1_dot ++ [x31] ++ []), [CR; LF].
  split; [unfold sent_line; cbn [app]; repeat (rewrite <- app_assoc; cbn [app]); reflexivity|]. split; [constructor|]. split; [|left; reflexivity].
  change (1, 1) with (1, decimal_value [x31]). apply (NL_ver m [SP] (x2f :: u) true [SP] [x31] []); try assumption; try discriminate; try (repeat constructor). rewrite Co. constructor. exact U.
Qed.
Lemma sent_split hx m t fs b y : qser_sp hx m t fs QLen b ++ y = sent_line m t (flat_map ser_field_sp fs ++ CRLF_b ++ b ++ y).
Proof. unfold qser_sp, sent_line. cbn [qpayload]. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity. Qed.

(** How the text says where its body ends. *)
Definition Lengthed (fs : list field) (b : bytes) : Prop :=
  field_values s_transfer_encoding fs = [] /\ (field_values s_content_length fs = [] /\ b = [] \/ field_values s_content_length fs = [dec (length b)]).
Theorem text_read lim hx m t fs b y m' t' v' fs' b' r' c' : Passable m t fs -> Lengthed fs b -> ngx_req lim (qser_sp hx m t fs QLen b ++ y) = NAccept m' t' v' fs' b' r' c' ->
  m' = m /\ t' = t /\ v' = (1, 1) /\ fs' = fs /\ b' = b /\ r' = y.
Proof.
  intros P (Te & Cl) H. rewrite sent_split in H. unfold ngx_req in H. rewrite (line_text m t fs _ P) in H. cbn [fst Nat.eqb] in H.
  destruct (match rl_host m t with Some h => negb (validate_host h) | None => false end); [discriminate|].
  rewrite (headers_text fs _ (pa_fields _ _ _ P)) in H. destruct (handle_all nix0 fs) as [s|] eqn:Eh; [|discriminate].
  destruct (_ && ver11 (1, 1)); [discriminate|]. cbv zeta in H.
  destruct (handle_all_val0 NgxReq.s_te fs s (or_intror eq_refl) Eh) as [(Nt & _)|(u & _ & Ft)]; [|rewrite <- s_te_eq, Te in Ft; discriminate Ft]. rewrite n_val_te in Nt. rewrite Nt in H.
  destruct (handle_all_val0 NgxReq.s_cl fs s (or_introl eq_refl) Eh) as [(Nl & Fl)|(u & Nl & Fl)]; rewrite n_val_cl in Nl; rewrite <- s_cl_eq in Fl; rewrite Nl in H.
  - destruct Cl as [(_ & ->)|Cl]; [|rewrite Fl in Cl; discriminate Cl]. cbn [andb] in H. destruct (_ || _); [discriminate|]. injection H as <- <- <- <- <- <- _. auto 10.
  - destruct Cl as [(Cl & _)|Cl]; rewrite Fl in Cl; [discriminate Cl|]. injection Cl as ->. destruct (atoof (dec (length b))) as [k|] eqn:Ea; [|discriminate]. cbn [andb] in H. destruct (_ || _); [discriminate|].
    destruct (atoof_spec _ _ Ea) as (_ & _ & K). rewrite (proj2 (dec_ok _)) in K. rewrite K in H. destruct (length (b ++ y) <? length b); [discriminate|]. rewrite firstn_app_len, skipn_app_len in H. injection H as <- <- <- <- <- <- _. auto 10.
Qed.

(** ** Deciding it, and the fields that the proxy adds *)
Definition vbyte_b (b : byte) : bool := negb (byte_eqb b x00 || byte_eqb b CR || byte_eqb b LF).
Lemma vbyte_b_ok b : vbyte_b b = true -> vbyte b.
Proof. unfold vbyte_b. rewrite negb_true_iff, !orb_false_iff. intros ((H0 & H1) & H2). split; [|split]; intros ->; discriminate. Qed.
Definition passed_b (f : field) : bool := negb (is_nil (fst f)) && forallb alnum_dash (fst f) && forallb vbyte_b (snd f) && bytes_eqb (sp_trim (snd f)) (snd f).
Lemma passed_b_ok f : passed_b f = true -> Passed_field f.
Proof.
  unfold passed_b. rewrite !andb_true_iff. intros (((N & A) & V) & E). split; [intros Z; rewrite Z in N; discriminate N|exact A| |apply bytes_eqb_eq; exact E].
  apply Forall_forall. intros b I. apply vbyte_b_ok. exact (proj1 (forallb_forall _ _) V b I).
Qed.
Definition passable_b (m t : bytes) (fs : list field) : bool :=
  negb (is_nil m) && forallb method_char m && negb (bytes_eqb m s_CONNECT) && match t with c :: u => byte_eqb c x2f && forallb uri_byte u | [] => false end && forallb passed_b fs.
Theorem passable_b_ok m t fs : passable_b m t fs = true -> Passable m t fs.
Proof.
  unfold passable_b. rewrite !andb_true_iff. intros ((((N & A) & C) & T) & F). split.
  - split; [intros ->; discriminate N|]. apply Forall_forall. exact (proj1 (forallb_forall _ _) A).
  - apply negb_true_iff. exact C.
  - destruct t as [|c u]; [discriminate T|]. apply andb_true_iff in T as (T1 & T2). apply byte_eqb_eq in T1. subst c. exists u. split; [reflexivity|]. apply Forall_forall. exact (proj1 (forallb_forall _ _) T2).
  - apply Forall_forall. intros f I. apply passed_b_ok. exact (proj1 (forallb_forall _ _) F f I).
Qed.
Lemma drop_passed ns fs : Forall Passed_field fs -> Forall Passed_field (drop_names ns fs).
Proof. intros F. unfold drop_names. apply Forall_forall. intros f I. apply filter_In in I as (I & _). rewrite Forall_forall in F. exact (F f I). Qed.
Lemma length_passed n : Passed_field (cl_hdr n).
Proof.
  assert (D : Forall (fun b => is_digit b = true) (dec n)).
  { destruct (plus_charclass DIGIT _ eq_refl (proj1 (dec_ok n))) as (_ & F). eapply Forall_impl; [|exact F]. intros b M. cbv beta in M. destruct b; first [reflexivity|vm_compute in M; discriminate M]. }
  split; [discriminate|reflexivity|rewrite cl_hdr_snd|rewrite cl_hdr_snd].
  - eapply Forall_impl; [|exact D]. intros b B. apply vbyte_b_ok. destruct b; first [reflexivity|discriminate B].
  - assert (No : forall u, Forall (fun b => is_digit b = true) u -> ltrim_sp u = u) by (intros u [|b w B _]; [reflexivity|]; cbn [ltrim_sp]; destruct b; first [reflexivity|discriminate B]).
    unfold sp_trim. rewrite (No _ D), (No (rev _)), rev_involutive; [reflexivity|]. apply Forall_rev. exact D.
Qed.

(** The fields of a request that nginx accepts are of that kind. *)
Theorem accept_passed lim x m t v fs b r c : ngx_req lim x = NAccept m t v fs b r c -> Forall Passed_field fs.
Proof.
  intros H. unfold ngx_req in H. destruct (ngx_reqline x) as [[[m0 t0] v0] x1| |]; try discriminate H.
  repeat (match goal with
          | Q : ngx_headers _ = HDone _ _ |- _ => apply headers_passed in Q
          | H : context [match ?e with _ => _ end] |- _ => match type of H with _ = NAccept _ _ _ _ _ _ _ => let E := fresh "E" in destruct e eqn:E; try discriminate H end
          | H : context [if ?e then _ else _] |- _ => match type of H with _ = NAccept _ _ _ _ _ _ _ => let E := fresh "E" in destruct e eqn:E; try discriminate H end
          end); injection H; intros; subst; first [assumption|constructor].
Qed.
