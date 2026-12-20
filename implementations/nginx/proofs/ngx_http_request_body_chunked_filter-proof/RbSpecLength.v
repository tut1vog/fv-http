(** * ngx_http_request_body_length_filter: model and contract

    Model: [lplan rest L] lists, for each input link the loop handles, the
    output buffer it makes, the link's new [pos] and the new [rb->rest].
    The first call ([rb->rest == -1]) takes [content_length_n] as the
    remaining count ([lrest1]); a zero count gives the end-of-body marker
    first ([linit]).  The output buffers are [louts]. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs RbChainLib.
Local Open Scope logic.

(** One step: the output buffer, the link's new [pos], the new rest. *)
Definition obuf (x : ib) (last : Z) (lb : val) (nb tag : val) : cbuf :=
  mkbuf (offset_val (i_pos x) (i_base x)) (offset_val last (i_base x)) (vl 0) (vl 0) (offset_val (i_pos x) (i_base x)) (offset_val (i_en x) (i_base x)) tag nullval nullval (vi 1) (vi 0) (vi 0) (vi 0) (vi 0) nb (vi 0) lb (vi 0) (vi 0) (vi 0) (vi 0).

Definition ostep (x : ib) (rest : Z) (nb tag : val) : cbuf * Z * Z :=
  let size := Zlength (i_s x) - i_pos x in
  if size <? rest then (obuf x (Zlength (i_s x)) (vi 0) nb tag, Zlength (i_s x), rest - size)
  else (obuf x (i_pos x + rest) (vi 1) nb tag, i_pos x + rest, 0).

Definition pbuf (e : cbuf * Z * Z) : cbuf := fst (fst e).
Definition ppos (e : cbuf * Z * Z) : Z := snd (fst e).
Definition prest (e : cbuf * Z * Z) : Z := snd e.

Fixpoint lplan (rest : Z) (L : list ib) (nb tag : val) : list (cbuf * Z * Z) :=
  match L with
  | [] => []
  | x :: L' =>
      if rest =? 0 then []
      else let e := ostep x rest nb tag in e :: lplan (prest e) L' nb tag
  end.

(** [rb->rest] after the entries [P], from [d]. *)
Fixpoint plast (P : list (cbuf * Z * Z)) (d : Z) : Z :=
  match P with [] => d | e :: P' => plast P' (prest e) end.

Definition lrest1 (rest0 cln : Z) : Z := if rest0 =? -1 then cln else rest0.

Definition linit (rest0 cln : Z) : list cbuf :=
  if andb (rest0 =? -1) (cln =? 0) then [lastbuf] else [].

Definition lplanr (rv : rq) (rbv : rbs) (L : list ib) (gv : globals) : list (cbuf * Z * Z) :=
  lplan (lrest1 (rb_rest rbv) (q_cln rv)) L (vi (q_nb rv)) (gv _ngx_http_rb_tag).

Definition louts (rv : rq) (rbv : rbs) (L : list ib) (gv : globals) : list cbuf :=
  linit (rb_rest rbv) (q_cln rv) ++ map pbuf (lplanr rv rbv L gv).

(** The number of loop entries done once [k] buffers are made. *)
Definition ljk (rv : rq) (rbv : rbs) (k : Z) : Z :=
  Z.max 0 (k - Zlength (linit (rb_rest rbv) (q_cln rv))).

(** [rb->rest] and the input positions once [k] buffers are made. *)
Definition lrestk (rv : rq) (rbv : rbs) (L : list ib) (gv : globals) (k : Z) : Z :=
  plast (sublist 0 (ljk rv rbv k) (lplanr rv rbv L gv)) (lrest1 (rb_rest rbv) (q_cln rv)).

Definition lposk (rv : rq) (rbv : rbs) (L : list ib) (gv : globals) (k : Z) : list (ib * Z) :=
  let j := ljk rv rbv k in
  combine (sublist 0 j L) (map ppos (sublist 0 j (lplanr rv rbv L gv))) ++
  ipos0 (sublist j (Zlength L) L).

(** The record of the call: [k] buffers made, then a failed allocation, or
    (all made) the next filter's call with result [rc] and the update. *)
Definition ltrace (outs : list cbuf) (m : list (val * list byte)) (k rc : Z) : list ev :=
  repeat (EAlloc true) (Z.to_nat k) ++
  (if k <? Zlength outs then [EAlloc false] else [ECall outs m rc; EUpd]).

Section Spec.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition length_spec :=
 DECLARE _ngx_http_request_body_length_filter
  WITH gv : globals, r : val, shl : share, shm : share, L : list ib, rv : rq, rbv : rbs,
       fp : val, h : list ev, g : gname
  PRE [ tptr treq, tptr tchain ]
    PROP (readable_share shl; readable_share shm; rq_ok rv; isptr (q_rb rv);
          (rb_rest rbv = -1 /\ 0 <= q_cln rv) \/ 0 <= rb_rest rbv;
          rb_rest rbv <= Int64.max_signed; Int64.min_signed <= rb_recv rbv <= Int64.max_signed;
          Forall ib_ok L;
          rb_rest rbv <> 0 -> lbs h = 0; lbs h <= 1)
    PARAMS (r; inext L) GLOBALS (gv)
    SEP (rq_at rv r; data_at Tsh trb (rb_val rbv) (q_rb rv);
         ST (rb_free rbv) (rb_busy rbv);
         ilseg shl L nullval; ibufs (ipos0 L); mems shm (imem L);
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         func_ptr' (filter_pt_spec ST PASSED) fp; ghost_var gsh1 h g)
  POST [ tlong ]
    EX rc : Z, EX k : Z, EX f' : val, EX bz' : val, EX m' : list (list byte), EX J : list olink,
    PROP (0 <= k <= Zlength (louts rv rbv L gv);
          k < Zlength (louts rv rbv L gv) -> rc = NGX_HTTP_INTERNAL_SERVER_ERROR;
          k = Zlength (louts rv rbv L gv) -> J = [] /\ (rc = NGX_OK \/ 300 <= rc <= Int64.max_signed) /\
            map (@Zlength byte) m' = map (fun x => Zlength (snd x)) (imem L))
    RETURN (vl rc)
    SEP (rq_at rv r;
         data_at Tsh trb (rb_val (mkrb (lrestk rv rbv L gv k) (rb_recv rbv) f' bz' (rb_ch rbv))) (q_rb rv);
         ST f' bz';
         ilseg shl L nullval; ibufs (lposk rv rbv L gv k);
         mems shm (if k =? Zlength (louts rv rbv L gv) then combine (map fst (imem L)) m' else imem L);
         ochain J (onext J);
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         func_ptr' (filter_pt_spec ST PASSED) fp;
         ghost_var gsh1 (h ++ ltrace (louts rv rbv L gv) (imem L) k rc) g).

End Spec.

(** ** The plan, step by step *)

Section Plan.
Variables nb tag : val.

Lemma lplan_zero L : lplan 0 L nb tag = [].
Proof. destruct L; reflexivity. Qed.

Lemma lplan_len rest L : Zlength (lplan rest L nb tag) <= Zlength L.
Proof.
  revert rest; induction L as [|x L IH]; intros rest; cbn [lplan]; [rewrite !Zlength_nil; lia|].
  destruct (rest =? 0); rewrite ?Zlength_cons, ?Zlength_nil;
  [pose proof (Zlength_nonneg L)|specialize (IH (prest (ostep x rest nb tag)))]; lia.
Qed.

Lemma plast_app P Q d : plast (P ++ Q) d = plast Q (plast P d).
Proof. revert d; induction P; simpl; auto. Qed.

(** After [j] entries, the rest of the plan is the plan of the rest. *)
Lemma lplan_split rest L j :
  0 <= j <= Zlength (lplan rest L nb tag) ->
  lplan rest L nb tag =
  sublist 0 j (lplan rest L nb tag) ++
  lplan (plast (sublist 0 j (lplan rest L nb tag)) rest) (sublist j (Zlength L) L) nb tag.
Proof.
  revert rest j; induction L as [|x L IH]; intros rest j Hj.
  - cbn [lplan] in *. rewrite Zlength_nil in Hj. assert (j = 0) by lia. subst. reflexivity.
  - destruct (Z.eq_dec j 0) as [->|Hj0].
    { rewrite !sublist_nil. simpl plast. rewrite sublist_same by auto. reflexivity. }
    simpl lplan in *. destruct (rest =? 0) eqn:E.
    { rewrite Zlength_nil in Hj. lia. }
    rewrite Zlength_cons in Hj.
    specialize (IH (prest (ostep x rest nb tag)) (j - 1) ltac:(lia)).
    rewrite (sublist_S_cons j) by lia. rewrite Zlength_cons.
    rewrite sublist_0_cons by lia.
    simpl plast. replace (Z.succ (Zlength L) - 1) with (Zlength L) by lia.
    rewrite <- app_comm_cons. f_equal. exact IH.
Qed.

Lemma lplan_stop rest L j :
  0 <= j <= Zlength (lplan rest L nb tag) ->
  plast (sublist 0 j (lplan rest L nb tag)) rest = 0 ->
  Zlength (lplan rest L nb tag) = j.
Proof.
  intros Hj E. pose proof (lplan_split rest L j Hj) as S. rewrite E, lplan_zero, app_nil_r in S.
  rewrite S, Zlength_sublist by lia. lia.
Qed.

Lemma lplan_step rest L j :
  0 <= j <= Zlength (lplan rest L nb tag) -> j < Zlength L ->
  plast (sublist 0 j (lplan rest L nb tag)) rest <> 0 ->
  j < Zlength (lplan rest L nb tag) /\
  Znth j (lplan rest L nb tag) = ostep (Znth j L) (plast (sublist 0 j (lplan rest L nb tag)) rest) nb tag.
Proof.
  intros Hj HL E. pose proof (lplan_split rest L j Hj) as S.
  rewrite (sublist_split j (j + 1) (Zlength L)) in S by lia.
  rewrite (sublist_len_1 j) in S by lia. simpl in S.
  rewrite (proj2 (Z.eqb_neq _ _) E) in S.
  set (P := lplan rest L nb tag) in *. clearbody P.
  split.
  - rewrite S, Zlength_app, Zlength_sublist by lia. rewrite Zlength_cons. 
    pose proof (Zlength_nonneg (lplan (prest (ostep (Znth j L) (plast (sublist 0 j P) rest) nb tag))
      (sublist (j + 1) (Zlength L) L) nb tag)). lia.
  - rewrite S at 1. rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
    rewrite Zlength_sublist by lia. replace (j - (j - 0)) with 0 by lia. reflexivity.
Qed.

Lemma lplan_end rest L j :
  0 <= j <= Zlength (lplan rest L nb tag) -> j = Zlength L -> Zlength (lplan rest L nb tag) = j.
Proof. intros. pose proof (lplan_len rest L). lia. Qed.

Lemma plast_snoc P j d : 0 <= j < Zlength P ->
  plast (sublist 0 (j + 1) P) d = prest (Znth j P).
Proof.
  intros. rewrite (sublist_split 0 j (j + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite plast_app. reflexivity.
Qed.

Lemma ostep_rest x r : 0 < r -> 0 <= Zlength (i_s x) - i_pos x ->
  0 <= prest (ostep x r nb tag) <= r.
Proof.
  intros. unfold ostep, prest. cbv zeta.
  destruct (Z.ltb_spec (Zlength (i_s x) - i_pos x) r); simpl; lia.
Qed.

(** The plan's buffers are well formed and at most one is the last. *)
Lemma lplan_ok rest L : 0 <= rest -> Forall ib_ok L ->
  Forall (fun e => buf_ok (pbuf e)) (lplan rest L nb tag) /\
  count_lb (map pbuf (lplan rest L nb tag)) <= 1.
Proof.
  revert rest; induction L as [|x L IH]; intros rest Hr HL; cbn [lplan].
  - split; [apply Forall_nil|cbn; lia].
  - inv HL. destruct (rest =? 0) eqn:E0; [split; [apply Forall_nil|cbn; lia]|].
    apply Z.eqb_neq in E0.
    destruct H1 as (Hb & Hp & He & Hm).
    unfold ostep, pbuf, prest. cbv zeta. destruct (Zlength (i_s x) - i_pos x <? rest) eqn:E; simpl.
    + apply Z.ltb_lt in E. destruct (IH (rest - (Zlength (i_s x) - i_pos x)) ltac:(lia) H2) as [F C].
      split.
      * constructor; auto. right. exists (i_base x), (i_pos x), (i_pos x), (Zlength (i_s x)), (i_en x).
        repeat split; auto; lia.
      * unfold count_lb in *. simpl. unfold is_lb, vi. simpl. exact C.
    + apply Z.ltb_ge in E. rewrite lplan_zero. split.
      * constructor; [|constructor]. right. exists (i_base x), (i_pos x), (i_pos x), (i_pos x + rest), (i_en x).
        repeat split; auto; lia.
      * reflexivity.
Qed.

End Plan.

Lemma louts_ok rv rbv L gv h :
  ((rb_rest rbv = -1 /\ 0 <= q_cln rv) \/ 0 <= rb_rest rbv) -> Forall ib_ok L ->
  (rb_rest rbv <> 0 -> lbs h = 0) -> lbs h <= 1 ->
  Forall buf_ok (louts rv rbv L gv) /\ lbs h + count_lb (louts rv rbv L gv) <= 1.
Proof.
  intros Hr HL Hh1 Hh2. unfold louts, lplanr, lrest1, linit.
  set (cln := q_cln rv). set (r0 := rb_rest rbv).
  assert (R1 : 0 <= (if r0 =? -1 then cln else r0)).
  { destruct (Z.eqb_spec r0 (-1)); [|]; destruct Hr as [[A B]|A]; subst r0 cln; lia. }
  destruct (lplan_ok (vi (q_nb rv)) (gv _ngx_http_rb_tag) _ L R1 HL) as [F C].
  split.
  - apply Forall_app. split.
    + destruct (andb _ _); [constructor; [left; repeat split|constructor]|constructor].
    + rewrite Forall_map. exact F.
  - unfold count_lb in *. rewrite filter_app, Zlength_app.
    destruct (r0 =? -1) eqn:E1.
    + apply Z.eqb_eq in E1. rewrite Hh1 by (subst r0; lia).
      destruct (cln =? 0) eqn:E2; cbn [andb].
      * apply Z.eqb_eq in E2. rewrite E2, lplan_zero. vm_compute. discriminate.
      * cbn [filter]. rewrite Zlength_nil. lia.
    + cbn [andb filter]. rewrite Zlength_nil.
      destruct (Z.eq_dec r0 0) as [E0|E0].
      * rewrite E0, lplan_zero. cbn. lia.
      * rewrite Hh1 by auto. lia.
Qed.

(** ** The contract's terms at [k] *)

Lemma linit_len r0 c : 0 <= Zlength (linit r0 c) <= 1.
Proof. unfold linit. destruct (andb _ _); cbn; lia. Qed.

Lemma ljk_init rv rbv : ljk rv rbv (Zlength (linit (rb_rest rbv) (q_cln rv))) = 0.
Proof. unfold ljk. lia. Qed.

Lemma ljk_0 rv rbv : ljk rv rbv 0 = 0.
Proof. unfold ljk. pose proof (linit_len (rb_rest rbv) (q_cln rv)). lia. Qed.

Lemma ljk_j rv rbv j : 0 <= j -> ljk rv rbv (Zlength (linit (rb_rest rbv) (q_cln rv)) + j) = j.
Proof. unfold ljk. lia. Qed.

Lemma lposk_j rv rbv L gv k j : ljk rv rbv k = j ->
  lposk rv rbv L gv k =
  combine (sublist 0 j L) (map ppos (sublist 0 j (lplanr rv rbv L gv))) ++ ipos0 (sublist j (Zlength L) L).
Proof. unfold lposk. intros ->. reflexivity. Qed.

Lemma lrestk_j rv rbv L gv k j : ljk rv rbv k = j ->
  lrestk rv rbv L gv k = plast (sublist 0 j (lplanr rv rbv L gv)) (lrest1 (rb_rest rbv) (q_cln rv)).
Proof. unfold lrestk. intros ->. reflexivity. Qed.

Lemma ltrace_fail outs m k rc : 0 <= k < Zlength outs ->
  ltrace outs m k rc = repeat (EAlloc true) (Z.to_nat k) ++ [EAlloc false].
Proof. intros. unfold ltrace. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. Qed.

Lemma ltrace_done outs m k rc : k = Zlength outs ->
  ltrace outs m k rc = repeat (EAlloc true) (Z.to_nat k) ++ [ECall outs m rc; EUpd].
Proof. intros. unfold ltrace. rewrite (proj2 (Z.ltb_ge _ _)) by lia. reflexivity. Qed.

Lemma louts_len rv rbv L gv :
  Zlength (louts rv rbv L gv) = Zlength (linit (rb_rest rbv) (q_cln rv)) + Zlength (lplanr rv rbv L gv).
Proof. unfold louts. rewrite Zlength_app, Zlength_map. reflexivity. Qed.

Lemma sublist_nil_ib (L : list ib) : sublist 0 0 L = [].
Proof. apply sublist_nil. Qed.

Lemma ipos0_sublist_all (L : list ib) : ipos0 (sublist 0 (Zlength L) L) = ipos0 L.
Proof. rewrite sublist_same by auto. reflexivity. Qed.
