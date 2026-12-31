(** * IV225-IV227: the request that [ngx_http_create_request] returns

    - [Entry]: what the call needs of its caller: the allocator is ready; the connection, its log
      and the log's context are three separate regions that belong to the
      callers of the allocator, [c->log] points to the log and [log->data]
      to the context;
    - [create_runs_identity] and [create_request_identity]: the same call
      also retains the connection, main-request and pool pointers;
    - [create_runs]: every call that returns gives NULL or a request whose
      facts are those of [InitRun.init]: the writes of
      [ngx_set_connection_log] and of the log context go elsewhere;
    - [ReqInit ge m b o i]: in [m], the C expressions [r->...] read the
      values that [i] records, [r] being [Vptr b o];
    - [create_request_init] and [init_model]: that record is
      [SpecRequestInit.new_request], and no other. *)

From Stdlib Require Import String List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun.
From NginxFV Require SpecRequestInit.
Import ListNotations.
Local Open Scope Z_scope.

Module SI := NginxFV.SpecRequestInit.
Notation thin := (Tstruct _ngx_http_headers_in_t_s noattr).
Notation telt := (Tstruct _ngx_table_elt_s noattr).
Notation tstr := (Tstruct _ngx_str_t_s noattr).


(** Sizes of [ngx_connection_t], [ngx_log_t], [ngx_http_log_ctx_t]; offsets
    of [c->log] and [log->data]. *)
Lemma layout : sizeof cenv treq = 1344 /\ sizeof cenv tconn = 224 /\ sizeof cenv tlog = 80 /\ sizeof cenv (Tstruct _ngx_http_log_ctx_s noattr) = 24.
Proof. vm_compute. auto. Qed.

Record Entry (ready : mem -> Prop) (own : mem -> region -> Prop) (m : mem) (c lg cx : val) : Prop := mkEntry {
  en_ready : ready m;
  en_own_c : own m (rg c 224);
  en_own_l : own m (rg lg 80);
  en_own_x : own m (rg cx 24);
  en_fit : fits_in c 224 /\ fits_in lg 80 /\ fits_in cx 24;
  en_cl : apart (rg c 224) (rg lg 80);
  en_cx : apart (rg c 224) (rg cx 24);
  en_lx : apart (rg lg 80) (rg cx 24);
  en_log : Facts m (rg c 224) [(80, Mint64, is lg)];
  en_data : Facts m (rg lg 80) [(40, Mint64, is cx)] }.


Section Create.
  Context {TR : Run}.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation E := empty_env.
  Local Notation foff_cenv := (foff_cenv ge create palloc pcalloc destroy U).

  Section Regions.
    (** The regions in play and what is known in each. *)
    Variable ws : list (region * list fact).
    Definition W (m : mem) : Prop := Forall (fun w => own m (fst w) /\ Facts m (fst w) (snd w)) ws.
    Variables (K0 : cont) (P : val -> mem -> Prop) (f : function).
    Local Notation Post := (Post ge K0 P).

    Lemma c_full a1 a2 k le m x d ch p n L : lvp ge a1 = Some (x, d, Full) -> le ! x = Some p -> fits_in p n ->
      access_mode (typeof a1) = By_value ch -> 0 <= d -> d + size_chunk ch <= n -> drop d ch L = L ->
      In (rg p n, L) ws -> (forall w, In w ws -> w = (rg p n, L) \/ apart (fst w) (rg p n)) -> W m ->
      (forall m', W m' -> Post (State f Sskip k E le m')) -> Post (State f (Sassign a1 a2) k E le m).
    Proof.
      intros Lv X Ft Am D0 D1 Dr I Ap HW H. destruct p as [| | | | |b o]; try contradiction. cbn [fits_in rg] in *. pose proof (size_chunk_pos ch).
      apply p_assign. intros b1 o1 bf v2 v m' L1 _ _ As. destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ L1) as (-> & -> & ->).
      inv As; [|congruence]. match goal with H : access_mode _ = By_value _ |- _ => rewrite Am in H; inv H end.
      match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into S end. unfold Mem.storev in S.
      destruct (zle _ _); [|discriminate S]. pose proof (Ptrofs.unsigned_range o).
      replace (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) with (Ptrofs.unsigned o + d) in S
        by (unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr d) by lia; rewrite Ptrofs.unsigned_repr by lia; reflexivity).
      match type of S with Mem.store ?c _ _ _ _ = _ =>
        assert (In' : forall i, Ptrofs.unsigned o + d <= i < Ptrofs.unsigned o + d + size_chunk c -> inr (b, Ptrofs.unsigned o, n) b i) by (intros i Hi; cbn; lia) end.
      apply H. unfold W in *. rewrite Forall_forall in *. pose proof (proj1 (HW _ I)) as Oy. cbn [fst] in Oy. intros w Iw. destruct (HW w Iw) as [O F].
      split; [exact (al_own_store _ _ _ _ A _ _ _ _ _ _ _ _ O Oy In' S)|]. destruct (Ap w Iw) as [->|Aw].
      - cbn [fst snd] in *. rewrite <- Dr. exact (facts_same _ _ _ _ _ _ _ _ _ S F).
      - exact (facts_other _ _ _ _ _ _ _ _ _ Aw In' S F).
    Qed.

    Lemma c_rd le m x d ch a v w p n L : lvp ge a = Some (x, d, Full) -> le ! x = Some p -> fits_in p n -> access_mode (typeof a) = By_value ch ->
      In (rg p n, L) ws -> In (d, ch, is w) L -> W m -> eval_expr ge E le m a v -> v = w.
    Proof.
      intros Lv X Ft Am I If HW Ev. destruct p as [| | | | |b o]; try contradiction. cbn [fits_in rg] in *.
      unfold W in HW. rewrite Forall_forall in HW. destruct (HW _ I) as [_ F]. cbn [fst snd] in F. unfold Facts in F. rewrite Forall_forall in F. specialize (F _ If).
      cbn in F. destruct F as (D0 & D1 & w' & Ld & ->). pose proof (size_chunk_pos ch). pose proof (Ptrofs.unsigned_range o).
      inv Ev; try (cbn in Lv; discriminate Lv).
      match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => destruct (lvp_sound _ _ _ _ _ _ _ _ _ _ Lv X _ _ _ H) as (-> & -> & ->) end.
      match goal with H : deref_loc _ _ _ _ _ _ |- _ => inv H; try congruence end.
      match goal with H : access_mode _ = By_value _ |- _ => rewrite Am in H; inv H end.
      match goal with H : Mem.loadv _ _ _ = Some _ |- _ => unfold Mem.loadv in H; destruct (zle _ _); [|discriminate H];
        replace (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) with (Ptrofs.unsigned o + d) in H
          by (unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr d) by lia; rewrite Ptrofs.unsigned_repr by lia; reflexivity) end.
      congruence.
    Qed.
  End Regions.

  (** What the caller keeps over the call: the facts [Lc] about the
      connection (outside [c->requests], which the call counts up), and
      other regions [ex] with their facts, disjoint from what the call
      writes. *)
  Record Kept (m : mem) (c lg cx : val) (Lc : list fact) (ex : list (region * list fact)) : Prop := mkKept {
    kp_c : Facts m (rg c 224) Lc;
    kp_clear : drop 208 Mint64 Lc = Lc;
    kp_ex : W ex m;
    kp_apart : Forall (fun w => apart (fst w) (rg c 224) /\ apart (fst w) (rg lg 80) /\ apart (fst w) (rg cx 24)) ex }.

  Definition after (c lg cx : val) (Lc : list fact) (ex : list (region * list fact)) : list (region * list fact) :=
    (rg c 224, (80, Mint64, is lg) :: Lc) :: (rg lg 80, [(40, Mint64, is cx)]) :: (rg cx 24, []) :: ex.
  Definition PC (Q : val -> Prop) (c lg cx : val) (Lc : list fact) (ex : list (region * list fact)) (v : val) (m' : mem) : Prop :=
    v = Vnullptr \/ exists b o, v = Vptr b o /\ Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned /\
      W ((rg (Vptr b o) 1344, init_h Q) :: after c lg cx Lc ex) m' /\ Forall (fun w => apart (fst w) (rg (Vptr b o) 1344)) (after c lg cx Lc ex).

  Definition PC_identity (Q : val -> Prop) (c lg cx : val) (Lc : list fact) (ex : list (region * list fact)) (v : val) (m' : mem) : Prop :=
    v = Vnullptr \/ exists b o p, v = Vptr b o /\ Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned /\
      W ((rg (Vptr b o) 1344, [(8, Mint64, is c); (984, Mint64, is (Vptr b o));
        (88, Mint64, is p)] ++ init_h Q) :: after c lg cx Lc ex) m' /\
      Forall (fun w => apart (fst w) (rg (Vptr b o) 1344)) (after c lg cx Lc ex).

  Ltac lv := cbn [lvp typeof]; rewrite ?foff_cenv; match goal with |- ?l = _ => let r := eval vm_compute in l in change l with r end; reflexivity.
  Ltac temps :=
    match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) =>
      repeat match goal with H : le ! ?x = Some ?w |- _ =>
        first [ assert ((PTree.set id v le) ! x = Some w) by (rewrite PTree.gso; [exact H|vm_compute; discriminate]); clear H | clear H ] end;
      let le' := fresh "le" in set (le' := PTree.set id v le) in *; clearbody le' end.
  Ltac know := match goal with |- Post _ _ _ (State _ _ _ _ (PTree.set ?id ?v ?le) _) => pose proof (PTree.gss id v le) end; temps.
  Ltac seqs := repeat (apply p_seq || apply p_skip).
  Ltac any := apply p_set; let v := fresh "v" in intros v _; temps.
  Ltac find := first [left; reflexivity|right; left; reflexivity|do 2 right; left; reflexivity|do 3 right; left; reflexivity].
  Ltac rdc := apply p_set; let v := fresh "v" in let Ev := fresh "Ev" in intros v Ev;
    eapply c_rd in Ev; [|lv|eassumption|eassumption|reflexivity| | |eassumption]; [|find|left; reflexivity]; subst v; know.
  Ltac asc Ap := eapply c_full; [lv|eassumption|eassumption|reflexivity|lia|change Mptr with Mint64; cbn [size_chunk]; lia| | |exact Ap|eassumption|];
    [|find|]; [first [vm_compute; reflexivity|eassumption]|]; match goal with H : W _ _ |- _ => clear H end; let m := fresh "m" in let HW := fresh "HW" in intros m HW.

  Theorem create_runs_identity Q Lc ex m0 c lg cx K : is_call_cont K -> Entry (ready _ _ _ _ A) own m0 c lg cx ->
    Src own m0 c Q -> Kept m0 c lg cx Lc ex ->
    Post ge K (PC_identity Q c lg cx Lc ex) (Callstate (Internal f_ngx_http_create_request) [c] K m0).
  Proof.
    intros CK [Rd Oc Ol Ox (Fc & Fl & Fx) Acl Acx Alx Lg Dt] HS [Klc Kcl Kex Kap]. apply p_entry. intros e le m1 En. inv En.
    match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end. rename m1 into m0.
    match goal with H : bind_parameter_temps _ _ _ = Some _ |- _ => cbn [f_ngx_http_create_request fn_params bind_parameter_temps] in H; injection H as H end.
    assert (Hc : le ! _c = Some c) by (subst le; reflexivity).
    match goal with H : _ = le |- _ => clear H end.
    repeat match goal with H : list_norepet _ |- _ => clear H | H : list_disjoint _ _ |- _ => clear H end.
    cbn [fn_body f_ngx_http_create_request]. set (F := f_ngx_http_create_request).
    seqs. apply p_call with (1 := eq_refl). intros vf args fd Ef Ea Ff.
    pose proof (fd_of _ _ _ _ _ _ _ _ _ _ (un_alloc _ _ _ _ _ U) Ef Ff) as ->. clear Ef Ff vf.
    repeat match goal with H : eval_exprlist _ _ _ _ _ _ _ |- _ => inv H end.
    match goal with H : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => pose proof (temp_val _ _ _ _ _ _ _ H Hc) as -> end.
    match goal with H : sem_cast _ (typeof (Etempvar _ _)) _ _ = Some _ |- _ => apply cast_ptr in H; subst end.
    apply p_use; [cbn [ksize]; lia|]. intros r mr R. match type of R with ran _ ?K1 _ _ _ => apply (alloc_runs_identity _ _ _ _ _ U A Q m0 c K1 I Rd HS) in R end. cbn [set_opttemp]. know. seqs.
    apply p_set. intros w Ev. eapply temp_val in Ev; [|eassumption]. subst w. know. seqs.
    apply p_if. intros vt bb Ev Bv. eapply test_null in Ev; [|eassumption|exact Bv]. destruct Ev as [Tn Tp].
    destruct R as [->|(b & o & p & -> & HJ)].
    { rewrite (Tn eq_refl). apply p_return. intros w2 w Ev C. apply null_val in Ev. subst w2. cbn [typeof fn_return F f_ngx_http_create_request] in C. apply cast_ptr in C. subst w.
      cbn [call_cont]. rewrite (is_call_same K CK). apply p_ret. left. reflexivity. }
    rewrite (Tp b o eq_refl). clear Tn Tp Bv vt.
    pose (R := rg (Vptr b o) 1344).
    set (ws := (R, [(8, Mint64, is c); (984, Mint64, is (Vptr b o)); (88, Mint64, is p)] ++ init_h Q) :: after c lg cx Lc ex).
    assert (Dc : drop 208 Mint64 ((80, Mint64, is lg) :: Lc) = (80, Mint64, is lg) :: Lc) by (cbn; unfold drop in Kcl; rewrite Kcl; reflexivity).
    pose proof (j_apart _ _ _ _ _ _ _ _ _ _ _ HJ _ Oc) as Arc. pose proof (j_apart _ _ _ _ _ _ _ _ _ _ _ HJ _ Ol) as Arl. pose proof (j_apart _ _ _ _ _ _ _ _ _ _ _ HJ _ Ox) as Arx.
    pose proof (j_keep _ _ _ _ _ _ _ _ _ _ _ HJ) as Kp. pose proof (j_fit _ _ _ _ _ _ _ _ _ _ _ HJ) as Fr.
    pose proof (j_own _ _ _ _ _ _ _ _ _ _ _ HJ) as Or.
    assert (HW : W ws mr).
    { destruct (Kp _ Oc) as [Oc' Uc]. destruct (Kp _ Ol) as [Ol' Ul]. destruct (Kp _ Ox) as [Ox' _].
      refine (Forall_cons _ _ (Forall_cons _ _ (Forall_cons _ _ (Forall_cons _ _ _)))); cbn [fst snd]; try (split; [assumption|]).
      5: { unfold W in Kex. rewrite Forall_forall in *. intros w Iw. destruct (Kex w Iw) as [O1 F1]. destruct (Kp _ O1) as [O2 U2]. split; [exact O2|exact (facts_unch _ _ _ _ U2 F1)]. }
      - exact (j_facts _ _ _ _ _ _ _ _ _ _ _ HJ).
      - apply Forall_cons; [|exact (facts_unch _ _ _ _ Uc Klc)]. exact (Forall_inv (facts_unch _ _ _ _ Uc Lg)).
      - exact (facts_unch _ _ _ _ Ul Dt).
      - apply Forall_nil. }
    assert (Apc : forall w, In w ws -> w = (rg c 224, (80, Mint64, is lg) :: Lc) \/ apart (fst w) (rg c 224)).
    { intros w Iw. destruct Iw as [<-|[<-|[<-|[<-|Iw]]]]; [..|right; rewrite Forall_forall in Kap; apply (Kap w Iw)]. all: first [left; reflexivity|right].
      all: cbn [fst]; apply apart_sym; assumption. }
    assert (Apl : forall w, In w ws -> w = (rg lg 80, [(40, Mint64, is cx)]) \/ apart (fst w) (rg lg 80)).
    { intros w Iw. destruct Iw as [<-|[<-|[<-|[<-|Iw]]]]; [..|right; rewrite Forall_forall in Kap; apply (Kap w Iw)]. all: first [left; reflexivity|right].
      all: cbn [fst]; first [assumption|apply apart_sym; assumption]. }
    assert (Apx : forall w, In w ws -> w = (rg cx 24, []) \/ apart (fst w) (rg cx 24)).
    { intros w Iw. destruct Iw as [<-|[<-|[<-|[<-|Iw]]]]; [..|right; rewrite Forall_forall in Kap; apply (Kap w Iw)]. all: first [left; reflexivity|right].
      all: cbn [fst]; first [assumption|apply apart_sym; assumption]. }
    assert (Apr : Forall (fun w => apart (fst w) R) (after c lg cx Lc ex)).
    { unfold W in Kex. rewrite Forall_forall in *. intros w Iw. destruct Iw as [<-|[<-|[<-|Iw]]]; [assumption..|]. exact (j_apart _ _ _ _ _ _ _ _ _ _ _ HJ _ (proj1 (Kex w Iw))). }
    clear HJ Kp Oc Ol Ox Lg Dt Acl Acx Alx Arc Arl Arx HS Klc Kex Kap.
    seqs. any. seqs. asc Apc. seqs. any. seqs. any. seqs. any. seqs.
    rdc. seqs. any. seqs. any. seqs. asc Apl. seqs.
    rdc. seqs. any. seqs. any. seqs. asc Apl. seqs.
    rdc. seqs. any. seqs. any. seqs. asc Apl. seqs.
    rdc. seqs. any. seqs. any. seqs. asc Apl. seqs.
    any. seqs. any. seqs.
    match goal with |- Post _ _ _ (State _ _ ?k _ ?l ?m) =>
      assert (Rest : forall l' m', l' ! _c = Some c -> l' ! _r = Some (Vptr b o) -> W ws m' -> Post ge K (PC_identity Q c lg cx Lc ex) (State F Sskip k E l' m')) end.
    2: { apply p_if. intros _ bz _ _. destruct bz; [|apply Rest; assumption].
         apply p_seq. rdc. apply p_skip. apply p_seq. any. apply p_skip. apply p_seq. any. apply p_skip. asc Apl. apply Rest; assumption. }
    clear - Apx Apr Fx Fc Fl Fr CK A U. intros l mz Hc Hr HW. seqs. rdc. seqs. rdc. seqs. asc Apx. seqs. asc Apx. seqs.
    apply p_return. intros w2 w Ev C. eapply temp_val in Ev; [|eassumption]. subst w2. apply cast_ptr in C. subst w.
    cbn [call_cont]. rewrite (is_call_same _ CK). apply p_ret. right. exists b, o, p. split; [reflexivity|]. split; [exact Fr|]. split; assumption.
  Qed.
  Theorem create_runs Q Lc ex m0 c lg cx K : is_call_cont K -> Entry (ready _ _ _ _ A) own m0 c lg cx ->
    Src own m0 c Q -> Kept m0 c lg cx Lc ex ->
    Post ge K (PC Q c lg cx Lc ex) (Callstate (Internal f_ngx_http_create_request) [c] K m0).
  Proof.
    intros CK En Src Ke v m' R.
    destruct (create_runs_identity Q Lc ex m0 c lg cx K CK En Src Ke v m' R)
      as [N|[b [o [p [V [Ft [W0 Ap]]]]]]].
    - left; exact N.
    - right. exists b, o. split; [exact V|]. split; [exact Ft|]. split; [|exact Ap].
      inversion W0 as [|w ws [Ow F] Rest]; subst. constructor; [|exact Rest].
      split; [exact Ow|]. cbn [snd] in F. unfold Facts in *.
      repeat match type of F with Forall _ (_ :: _) => apply Forall_inv_tail in F end.
      exact F.
  Qed.
End Create.

(** ** The record, read by C expressions *)

Definition r_ (f : ident) (ty : type) : expr := Efield (Ederef (Etempvar _r (tptr treq)) treq) f ty.
Definition r_hin (f : ident) (ty : type) : expr := Efield (r_ _headers_in thin) f ty.

(** The pointers that [SpecRequestInit.ptr_names] names. *)
Definition ptr_exprs : list (string * expr) := [
  ("host", r_hin _host (tptr telt));
  ("connection", r_hin _connection (tptr telt));
  ("if_modified_since", r_hin _if_modified_since (tptr telt));
  ("if_unmodified_since", r_hin _if_unmodified_since (tptr telt));
  ("if_match", r_hin _if_match (tptr telt));
  ("if_none_match", r_hin _if_none_match (tptr telt));
  ("user_agent", r_hin _user_agent (tptr telt));
  ("referer", r_hin _referer (tptr telt));
  ("content_length", r_hin _content_length (tptr telt));
  ("content_range", r_hin _content_range (tptr telt));
  ("content_type", r_hin _content_type (tptr telt));
  ("range", r_hin _range (tptr telt));
  ("if_range", r_hin _if_range (tptr telt));
  ("transfer_encoding", r_hin _transfer_encoding (tptr telt));
  ("te", r_hin _te (tptr telt));
  ("expect", r_hin _expect (tptr telt));
  ("upgrade", r_hin _upgrade (tptr telt));
  ("accept_encoding", r_hin _accept_encoding (tptr telt));
  ("via", r_hin _via (tptr telt));
  ("authorization", r_hin _authorization (tptr telt));
  ("proxy_authorization", r_hin _proxy_authorization (tptr telt));
  ("keep_alive", r_hin _keep_alive (tptr telt));
  ("x_forwarded_for", r_hin _x_forwarded_for (tptr telt));
  ("accept", r_hin _accept (tptr telt));
  ("accept_language", r_hin _accept_language (tptr telt));
  ("cookie", r_hin _cookie (tptr telt));
  ("http_protocol.data", Efield (r_ _http_protocol tstr) _data (tptr tuchar));
  ("uri_start", r_ _uri_start (tptr tuchar));
  ("uri_end", r_ _uri_end (tptr tuchar));
  ("uri_ext", r_ _uri_ext (tptr tuchar));
  ("args_start", r_ _args_start (tptr tuchar));
  ("request_start", r_ _request_start (tptr tuchar));
  ("request_end", r_ _request_end (tptr tuchar));
  ("method_end", r_ _method_end (tptr tuchar));
  ("schema_start", r_ _schema_start (tptr tuchar));
  ("schema_end", r_ _schema_end (tptr tuchar));
  ("host_start", r_ _host_start (tptr tuchar));
  ("host_end", r_ _host_end (tptr tuchar))]%string.
Lemma ptr_exprs_names : map fst ptr_exprs = SI.ptr_names.
Proof. reflexivity. Qed.

Definition reads (ge : genv) (m : mem) (b : block) (o : ptrofs) (a : expr) (v : val) : Prop :=
  eval_expr ge empty_env (PTree.set _r (Vptr b o) (PTree.empty val)) m a v.
Definition reads_bits ge m b o (f : expr) (z : Z) : Prop := exists n, reads ge m b o f (Vint n) /\ z = Int.unsigned n.

Record ReqInit (ge : genv) (m : mem) (b : block) (o : ptrofs) (i : SI.req_init) : Prop := mkReqInit {
  qi_server : exists n, reads ge m b o (Efield (r_hin _server tstr) _len tulong) (Vlong n) /\ SI.ri_server_len i = Int64.unsigned n;
  qi_ctype : reads_bits ge m b o (r_hin _connection_type tint) (SI.ri_ctype i);
  qi_clen : exists n, reads ge m b o (r_hin _content_length_n tlong) (Vlong n) /\ SI.ri_clen i = Int64.signed n;
  qi_chunked : reads_bits ge m b o (r_hin _chunked tint) (SI.ri_chunked i);
  qi_ka_n : exists n, reads ge m b o (r_hin _keep_alive_n tlong) (Vlong n) /\ SI.ri_ka_n i = Int64.signed n;
  qi_keepalive : reads_bits ge m b o (r_ _keepalive tint) (SI.ri_keepalive i);
  qi_method : exists n, reads ge m b o (r_ _method tulong) (Vlong n) /\ SI.ri_method i = Int64.unsigned n;
  qi_version : exists n, reads ge m b o (r_ _http_version tulong) (Vlong n) /\ SI.ri_version i = Int64.unsigned n;
  qi_state : exists n, reads ge m b o (r_ _state tulong) (Vlong n) /\ SI.ri_state i = Int64.unsigned n;
  qi_complex : reads_bits ge m b o (r_ _complex_uri tint) (SI.ri_complex i);
  qi_quoted : reads_bits ge m b o (r_ _quoted_uri tint) (SI.ri_quoted i);
  qi_plus : reads_bits ge m b o (r_ _plus_in_uri tint) (SI.ri_plus i);
  qi_empty : reads_bits ge m b o (r_ _empty_path_in_uri tint) (SI.ri_empty i);
  qi_minor : reads_bits ge m b o (r_ _http_minor tint) (SI.ri_minor i);
  qi_major : reads_bits ge m b o (r_ _http_major tint) (SI.ri_major i);
  qi_set : incl (SI.ri_set i) SI.ptr_names;
  qi_ptr : forall f a, In (f, a) ptr_exprs -> exists v, reads ge m b o a v /\ (In f (SI.ri_set i) <-> v <> Vnullptr) }.

Section Read.
  Variable ge : genv.
  Hypothesis Ce : genv_cenv ge = cenv.
  Variables (m : mem) (b : block) (o : ptrofs) (L : list fact).
  Hypothesis Ft : Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned.
  Hypothesis HF : Facts m (b, Ptrofs.unsigned o, 1344) L.

  Lemma foff_ce sid f : foff ge sid f =
    match cenv ! sid with
    | Some co => match co_su co, field_offset cenv f (co_members co) with Struct, Errors.OK r => Some r | _, _ => None end
    | None => None end.
  Proof. unfold foff. rewrite Ce. reflexivity. Qed.

  Lemma fact_load d ch P : In (d, ch, P) L -> exists v, Mem.loadv ch m (Vptr b (Ptrofs.add o (Ptrofs.repr d))) = Some v /\ P v.
  Proof.
    intros I. unfold Facts in HF. rewrite Forall_forall in HF. destruct (HF _ I) as (D0 & D1 & v & Ld & Pv). exists v. split; [|exact Pv].
    pose proof (size_chunk_pos ch). pose proof (Ptrofs.unsigned_range o). unfold Mem.loadv.
    replace (Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d))) with (Ptrofs.unsigned o + d)
      by (unfold Ptrofs.add; rewrite (Ptrofs.unsigned_repr d) by lia; rewrite Ptrofs.unsigned_repr by lia; reflexivity).
    change Ptrofs.max_unsigned with (Ptrofs.modulus - 1) in Ft. rewrite zle_true by lia. exact Ld.
  Qed.

  Lemma r_full a d ch w : lvp ge a = Some (_r, d, Full) -> access_mode (typeof a) = By_value ch -> In (d, ch, is w) L -> reads ge m b o a w.
  Proof.
    intros Lv Am I. destruct (fact_load _ _ _ I) as (v & Ld & ->). unfold reads.
    eapply eval_Elvalue; [exact (lvp_eval _ _ _ _ _ _ _ _ _ _ Lv (PTree.gss _ _ _))|]. eapply deref_loc_value; eassumption.
  Qed.

  Lemma r_bits a d p w ps : lvp ge a = Some (_r, d, Bits I32 Unsigned p w) -> typeof a = tint -> In (d, Mint32, bits0 ps) L ->
    0 <= p -> 0 < w < 32 -> p + w <= 32 -> (forall i, p <= i < p + w -> In i ps) -> reads_bits ge m b o a 0.
  Proof.
    intros Lv Ty I P0 W0 PW Hp. destruct (fact_load _ _ _ I) as (v & Ld & B).
    destruct (bits0_extract ps v p w B P0 ltac:(lia) PW Hp) as (c & -> & X). exists Int.zero. split; [|reflexivity]. rewrite <- X. unfold reads.
    eapply eval_Elvalue; [exact (lvp_eval _ _ _ _ _ _ _ _ _ _ Lv (PTree.gss _ _ _))|]. rewrite Ty. apply deref_loc_bitfield.
    apply (load_bitfield_intro I32 Signed noattr Unsigned p w m _ c); cbn [bitsize_intsize bitsize_carrier]; try lia; [|exact Ld].
    destruct (zlt w 32); [reflexivity|lia].
  Qed.
End Read.

Ltac lvr Ce := cbn [lvp typeof r_ r_hin]; rewrite ?(foff_ce _ Ce); match goal with |- ?l = _ => let r := eval vm_compute in l in change l with r end; reflexivity.
Ltac isin := unfold init, zero_part; cbn [map upto null_at app seq Z.of_nat In]; repeat first [left; reflexivity|right].

Theorem init_reads ge m b o : genv_cenv ge = cenv -> Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned ->
  Facts m (b, Ptrofs.unsigned o, 1344) init -> ReqInit ge m b o SI.new_request.
Proof.
  intros Ce Ft HF.
  assert (Bt : forall a d p w ps, lvp ge a = Some (_r, d, Bits I32 Unsigned p w) -> typeof a = tint -> In (d, Mint32, bits0 ps) init ->
    0 <= p -> 0 < w < 32 -> p + w <= 32 -> (forall i, p <= i < p + w -> In i ps) -> reads_bits ge m b o a 0) by (intros; eapply r_bits; eassumption).
  assert (Fu : forall a d ch w, lvp ge a = Some (_r, d, Full) -> access_mode (typeof a) = By_value ch -> In (d, ch, is w) init -> reads ge m b o a w) by (intros; eapply r_full; eassumption).
  split; cbn [SI.new_request SI.ri_server_len SI.ri_ctype SI.ri_clen SI.ri_chunked SI.ri_ka_n SI.ri_keepalive SI.ri_method SI.ri_version SI.ri_state SI.ri_complex
    SI.ri_quoted SI.ri_plus SI.ri_empty SI.ri_minor SI.ri_major SI.ri_set].
  all: try (eapply Bt; [lvr Ce|reflexivity|isin|lia|lia|lia|]; intros i Hi; cbn; lia).
  1: exists (Int64.repr 0).
  2: exists (Int64.repr (-1)).
  3: exists (Int64.repr (-1)).
  4: exists (Int64.repr 1).
  5: exists (Int64.repr 1000).
  6: exists (Int64.repr 0).
  1-6: split; [eapply Fu; [lvr Ce|reflexivity|isin]|vm_compute; reflexivity].
  - intros f [].
  - intros f a I. exists Vnullptr. split; [|split; [intros []|congruence]].
    unfold ptr_exprs in I. repeat (destruct I as [E|I]; [injection E as <- <-; eapply Fu; [lvr Ce|reflexivity|isin]|]). destruct I.
Qed.

Lemma reads_det ge m b o a v w : reads ge m b o a v -> reads ge m b o a w -> v = w.
Proof. intros X Y. exact (expr_det _ _ _ _ _ _ _ X Y). Qed.

(** The record is a function of the memory. *)
Lemma req_init_det ge m b o i j : ReqInit ge m b o i -> ReqInit ge m b o j -> SI.ri_set j = [] -> i = j.
Proof.
  intros X Y S.
  assert (B : forall a z z', reads_bits ge m b o a z -> reads_bits ge m b o a z' -> z = z').
  { intros a z z' (n & R & ->) (n' & R' & ->). pose proof (reads_det _ _ _ _ _ _ _ R R') as E. injection E as ->. reflexivity. }
  assert (L : forall a (g : int64 -> Z) z z', (exists n, reads ge m b o a (Vlong n) /\ z = g n) -> (exists n, reads ge m b o a (Vlong n) /\ z' = g n) -> z = z').
  { intros a g z z' (n & R & ->) (n' & R' & ->). pose proof (reads_det _ _ _ _ _ _ _ R R') as E. injection E as ->. reflexivity. }
  destruct X as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17], Y as [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15 B16 B17].
  assert (Si : SI.ri_set i = []).
  { destruct (SI.ri_set i) as [|f l] eqn:E; [reflexivity|]. exfalso. assert (I : In f SI.ptr_names) by (apply A16; left; reflexivity).
    rewrite <- ptr_exprs_names in I. apply in_map_iff in I. destruct I as ([f' a] & <- & I). cbn [fst] in *.
    destruct (A17 _ _ I) as (v & R & V). destruct (B17 _ _ I) as (v' & R' & V'). rewrite (reads_det _ _ _ _ _ _ _ R R') in V. rewrite S in V'.
    destruct (proj2 V' (proj1 V (or_introl eq_refl))). }
  apply (B _ _ _ A2) in B2. apply (B _ _ _ A4) in B4. apply (B _ _ _ A6) in B6. apply (B _ _ _ A10) in B10. apply (B _ _ _ A11) in B11. apply (B _ _ _ A12) in B12. apply (B _ _ _ A13) in B13. apply (B _ _ _ A14) in B14. apply (B _ _ _ A15) in B15.
  apply (L _ _ _ _ A1) in B1. apply (L _ _ _ _ A3) in B3. apply (L _ _ _ _ A5) in B5. apply (L _ _ _ _ A7) in B7. apply (L _ _ _ _ A8) in B8. apply (L _ _ _ _ A9) in B9.
  clear - S Si B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 B13 B14 B15. destruct i, j. cbn in *. subst. reflexivity.
Qed.

(** ** The result *)

(** A call of [ngx_http_create_request] in a program with this unit's
    functions, over an allocator that meets [Alloc], returned a request,
    and [i] is what its fields read then. *)
Definition InitRun (ge : genv) (i : SI.req_init) : Prop :=
  exists create palloc pcalloc destroy (A : Alloc ge create palloc pcalloc) m c lg cx b o m',
    Unit ge create palloc pcalloc destroy /\ Entry (ready _ _ _ _ A) (own _ _ _ _ A) m c lg cx /\
    returns ge (Internal f_ngx_http_create_request) [c] m (Vptr b o) m' /\ ReqInit ge m' b o i.

Theorem create_request_init ge create palloc pcalloc destroy (A : Alloc ge create palloc pcalloc) m c lg cx v m' :
  Unit ge create palloc pcalloc destroy -> Entry (ready _ _ _ _ A) (own _ _ _ _ A) m c lg cx ->
  returns ge (Internal f_ngx_http_create_request) [c] m v m' ->
  v = Vnullptr \/ exists b o, v = Vptr b o /\ ReqInit ge m' b o SI.new_request.
Proof.
  intros U En (K & CK & R).
  destruct (post_ret _ _ _ _ _ _ (fun TR => create_runs _ _ _ _ _ U A (fun _ => True) [] [] _ _ _ _ _ CK En (or_introl (fun _ => I)) ltac:(constructor; [constructor|reflexivity|constructor|constructor])) R)
    as [->|(b & o & -> & Ft & F & _)]; [left; reflexivity|].
  right. exists b, o. split; [reflexivity|]. apply (init_reads _ _ _ _ (un_cenv _ _ _ _ _ U) Ft). exact (Forall_inv_tail (proj2 (Forall_inv F))).
Qed.

Theorem init_model ge i : InitRun ge i -> i = SI.new_request.
Proof.
  intros (cr & pa & pc & de & A & m & c & lg & cx & b & o & m' & U & En & R & Q).
  destruct (create_request_init _ _ _ _ _ A _ _ _ _ _ _ U En R) as [X|(b' & o' & X & Q')]; [discriminate X|]. injection X as <- <-.
  exact (req_init_det _ _ _ _ _ _ Q Q' eq_refl).
Qed.

Print Assumptions create_runs_identity.

(** The same returning call, with the actual C pointer-field reads retained. *)
Theorem create_request_identity ge create palloc pcalloc destroy
    (A : Alloc ge create palloc pcalloc) m c lg cx v m' :
  Unit ge create palloc pcalloc destroy -> Entry (ready _ _ _ _ A) (own _ _ _ _ A) m c lg cx ->
  returns ge (Internal f_ngx_http_create_request) [c] m v m' ->
  v = Vnullptr \/ exists b o p, v = Vptr b o /\ ReqInit ge m' b o SI.new_request /\
    reads ge m' b o (r_ _connection (tptr tconn)) c /\
    reads ge m' b o (r_ _main (tptr treq)) (Vptr b o) /\
    reads ge m' b o (r_ _pool (tptr (Tstruct _ngx_pool_s noattr))) p.
Proof.
  intros U En (K & CK & R).
  destruct (post_ret _ _ _ _ _ _ (fun TR => create_runs_identity _ _ _ _ _ U A (fun _ => True) [] [] _ _ _ _ _ CK En (or_introl (fun _ => I)) ltac:(constructor; [constructor|reflexivity|constructor|constructor])) R)
    as [->|(b & o & p & -> & Ft & F & _)]; [left; reflexivity|].
  pose proof (proj2 (Forall_inv F)) as HF.
  pose proof (un_cenv _ _ _ _ _ U) as Ce.
  right. exists b, o, p. split; [reflexivity|]. split.
  - apply (init_reads _ _ _ _ Ce Ft).
    exact (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail HF)))).
  - repeat split; eapply (r_full _ _ _ _ _ Ft HF);
      [lvr Ce|reflexivity|change Mptr with Mint64; cbn [snd In app]; auto|
       lvr Ce|reflexivity|change Mptr with Mint64; cbn [snd In app]; auto|
       lvr Ce|reflexivity|change Mptr with Mint64; cbn [snd In app]; auto].
Qed.
Print Assumptions create_request_identity.
