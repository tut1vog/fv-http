(** * ES-VI-E1-B, part 1: the reader bridge (B4) and the request bridge (B3)

    ES252 / ES253 (B4).  ES180's HTTP instance commits the three-part
    view [(method, target, body)] ([CompInst.spec_view_mr]); IP's chain
    theorems commit the whole request ([InstH1.spec_full_mr]).  Both are
    [Spec.spec] read through a different projection:
    - [full_view]: [spec_view_mr q x] is [spec_full_mr q x] with the
      request projected by [v3]; so the two readers stop at the same
      boundary, keep the same rest and the same close flag, and reject or
      wait together, on every input ([same_boundary]);
    - [view_of_full]: on a write of ES's class [qw_ok] (serialised by
      [qw_bytes]) and on its nginx form ([qw_bytes_sp], IP's hop 2), the
      full reader commits a request whose view is the write's view
      [qw_view w], with rest exactly the following bytes; the write is
      also in IP's class [qw_ok_ws_rt] ([common_class]);
    - [view_transfer]: a property of commits that depends only on the
      view moves from the full reader to the view reader and back;
    - [view_loses]: the view forgets the fields: two inputs with the same
      view commit and different full commits (a Host value), so a
      property of the fields (IP's field observation, [NgxFinal],
      [FrameOK]) is not a property of the view.  B4 is a projection, not
      an equivalence.

    ES254 (B3).  IP's front-end decoding is [SDSemJoint.Dec2]: nginx's
    [H2Chain.h2_req] on a stream's input ([NgxH2.ngx_h2_section], method
    and [:path], the kept fields, the DATA concatenation, version 2.0).
    ES's is [H2Msg.accept] on the reassembled message ([ESReq.req_of])
    followed by the downgrade [h1_req t].
    - [ngx_split]: whenever nginx's field loop accepts, the RFC
      projection's loop accepts with the same pseudo-header section;
    - [dec_agree]: when nginx accepts a stream's input and an RFC
      profile accepts the same header section and DATA, the two requests
      have the same method and body, and the same target when the
      translation is origin-form and verbatim ([t_base]); with IP's
      observers ([dec_obs]);
    - [dec_sep]: the two decoders differ in both directions and on the
      fields: nginx accepts a section every RFC profile rejects (edge
      whitespace), refuses one an RFC profile accepts (TRACE), and when
      both accept may keep different fields (a name nginx drops).  So
      B3 holds on method, target and body on the common domain, and
      fails as an identity of decoders. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec CompStream CompInst InstH1 ReqFwd ReqFwdSp NgxH2Pair H2Chain.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree IPIntent IPFieldObs.
From FvHttp Require H2Msg NgxH2 SpRun SDSemJoint ESXHttp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.

(** ** ES252 / ES253: the two readers *)

Definition v3 (r : request) : Q3 := (req_method r, req_target r, req_body r).

Definition mmap {Q Q' A} (f : Q -> Q') (m : mres Q A) : mres Q' A :=
  match m with MAcc q rest c => MAcc (f q) rest c | MRej => MRej | MMore => MMore end.

Theorem full_view q x : spec_view_mr q x = mmap v3 (spec_full_mr q x).
Proof. unfold spec_view_mr, spec_full_mr. destruct (Exec.spec q x); reflexivity. Qed.

(** ES253: the same boundary on every input. *)
Theorem same_boundary q x :
  (forall v rest c, spec_view_mr q x = MAcc v rest c <-> exists r, spec_full_mr q x = MAcc r rest c /\ v = v3 r) /\
  (spec_view_mr q x = MRej <-> spec_full_mr q x = MRej) /\
  (spec_view_mr q x = MMore <-> spec_full_mr q x = MMore).
Proof.
  rewrite full_view. destruct (spec_full_mr q x) as [r rest c| |]; cbn;
    (split; [intros v rest' c'; split|split; split]); intros E;
    try discriminate E; try (destruct E as (r0 & E & _); discriminate E); try reflexivity.
  - injection E as <- <- <-. exists r. auto.
  - destruct E as (r' & E & ->). injection E as <- <- <-. reflexivity.
Qed.

Lemma v3_full w : v3 (qw_full w) = qw_view w.
Proof. reflexivity. Qed.

Lemma v3_sim r r' : SpRun.req_sim r r' -> v3 r = v3 r'.
Proof. intros (Em & Et & _ & _ & Eb & _). unfold v3. rewrite Em, Et, Eb. reflexivity. Qed.

Lemma v3_trim r : v3 (trim_req r) = v3 r.
Proof. reflexivity. Qed.

Lemma v3_full_ws w : v3 (qw_full_ws w) = qw_view w.
Proof. reflexivity. Qed.

(** ES's write class is inside IP's, and the two readings agree on it. *)
Theorem common_class w : qw_ok w -> qw_ok_ws_rt w /\ qw_full_ws w = qw_full w.
Proof. exact (qw_ok_ws_rt_of_ok w). Qed.

(** ES252: on a write of ES's class, the full reader commits a request
    with the write's view and stops at its end, both on [qw_bytes] (ES)
    and on nginx's [qw_bytes_sp] (IP's hop 2). *)
Theorem view_of_full q w y r rest c : qw_ok w ->
  (spec_full_mr q (qw_bytes w ++ y) = MAcc r rest c -> v3 r = qw_view w /\ rest = y) /\
  (spec_full_mr q (qw_bytes_sp w ++ y) = MAcc r rest c -> v3 r = qw_view w /\ rest = y).
Proof.
  intros Hw. destruct (common_class w Hw) as (Hr & _). split.
  - intros E. destruct (spec_full_exact q) as (_ & F). destruct (F w y r rest c Hw E) as (S & ->).
    split; [|reflexivity]. rewrite (v3_sim _ _ S). reflexivity.
  - intros E. destruct (spec_full_exact_ws_sp q) as (_ & F). destruct (F w y r rest c Hr E) as (S & ->).
    split; [|reflexivity]. rewrite (v3_sim _ _ S). reflexivity.
Qed.

Theorem view_transfer (Pv : Q3 -> Prop) q x :
  (forall r rest c, spec_full_mr q x = MAcc r rest c -> Pv (v3 r)) <->
  (forall v rest c, spec_view_mr q x = MAcc v rest c -> Pv v).
Proof.
  rewrite full_view. destruct (spec_full_mr q x) as [r rest c| |]; cbn; split.
  - intros H v rest' c' E. injection E as <- _ _. exact (H r rest c eq_refl).
  - intros H r' rest' c' E. injection E as <- _ _. exact (H _ rest c eq_refl).
  - intros _ v rest c E; discriminate E.
  - intros _ r rest c E; discriminate E.
  - intros _ v rest c E; discriminate E.
  - intros _ r rest c E; discriminate E.
Qed.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Definition crlf : bytes := [Byte.x0d; Byte.x0a].
Definition rq_a : bytes := s2b "GET / HTTP/1.1" ++ crlf ++ s2b "Host: a" ++ crlf ++ crlf.
Definition rq_b : bytes := s2b "GET / HTTP/1.1" ++ crlf ++ s2b "Host: b" ++ crlf ++ crlf.

(** B4 loses the fields: the same view commit, two different full
    commits. *)
Theorem view_loses : exists x1 x2 v r1 r2 c1 c2,
  spec_view_mr strict x1 = MAcc v [] c1 /\ spec_view_mr strict x2 = MAcc v [] c2 /\
  spec_full_mr strict x1 = MAcc r1 [] c1 /\ spec_full_mr strict x2 = MAcc r2 [] c2 /\
  req_fields r1 <> req_fields r2.
Proof.
  exists rq_a, rq_b. do 5 eexists.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  vm_compute. discriminate.
Qed.

(** ** ES254: the two front-end decoders *)

Lemma set_ps_add k v ps : NgxH2.set_ps k v ps = H2Msg.ps_add k v ps.
Proof. destruct k, ps as [m s a q]; [destruct m|destruct s|destruct a|destruct q]; reflexivity. Qed.

Theorem ngx_split fs : forall seen ps ps' kept, NgxH2.ngx_fields seen ps fs = Some (ps', kept) ->
  exists reg, H2Msg.split_pseudo seen ps fs = Some (ps', reg).
Proof.
  induction fs as [|(n, v) fs IH]; intros seen ps ps' kept E.
  - injection E as <- <-. exists []. reflexivity.
  - cbn in E |- *. destruct (NgxH2.ngx_name n) as [inv|]; [|discriminate E].
    destruct (negb (NgxH2.ngx_value_ok v)); [discriminate E|].
    destruct (H2Msg.is_pseudo n).
    + destruct seen; [discriminate E|]. destruct (H2Msg.pkind_of n) as [k|]; [|discriminate E].
      destruct (NgxH2.ngx_pseudo_ok k v); [|discriminate E]. rewrite set_ps_add in E.
      destruct (H2Msg.ps_add k v ps) as [ps1|]; [|discriminate E]. exact (IH _ _ _ _ E).
    + destruct (NgxH2.ngx_fields true ps fs) as [[ps1 kept1]|] eqn:E1; [|discriminate E].
      injection E as <- _. destruct (IH _ _ _ _ E1) as (reg & ->). eexists. reflexivity.
Qed.

Lemma ngx_section_fields fs ps kept : NgxH2.ngx_h2_section fs = Some (ps, kept) ->
  NgxH2.ngx_fields false H2Msg.ps_empty fs = Some (ps, kept).
Proof.
  unfold NgxH2.ngx_h2_section. destruct (NgxH2.ngx_fields false H2Msg.ps_empty fs) as [[ps1 k1]|]; [|discriminate].
  destruct (_ && _ && _); [|discriminate]. intros E. injection E as <- <-. reflexivity.
Qed.

(** When nginx and an RFC profile both accept the header section, they
    read the same method and [:path]. *)
Theorem ngx_rfc_pseudos p fs data tr ps kept q :
  NgxH2.ngx_h2_section fs = Some (ps, kept) -> H2Msg.accept p fs data tr = Some q ->
  H2Msg.ps_method ps = Some (H2Msg.q_method q) /\ H2Msg.ps_path ps = Some (H2Msg.q_path q) /\
  H2Msg.q_body q = concat data.
Proof.
  intros N A. destruct (ngx_split _ _ _ _ _ (ngx_section_fields _ _ _ N)) as (reg & Sp).
  unfold H2Msg.accept, H2Msg.project in A.
  destruct (existsb (fun f => H2Msg.is_pseudo (fst f)) tr); [discriminate A|]. rewrite Sp in A.
  destruct (H2Msg.ps_method ps) as [m|]; [|discriminate A].
  destruct (H2Msg.ps_scheme ps) as [sc|]; [|discriminate A].
  destruct (H2Msg.ps_path ps) as [pa|]; [|discriminate A].
  destruct (H2Msg.path_present sc pa); [|discriminate A].
  match type of A with context [if H2Msg.guards ?a ?b ?c then _ else _] => destruct (H2Msg.guards a b c) end; [|discriminate A]. injection A as <-. cbn. auto.
Qed.

(** ES254: on the common domain the decoders agree on method, target
    (origin-form, verbatim) and body. *)
Theorem dec_agree p t x rin q :
  tp_target t = TfOrigin -> tp_path t = RVerbatim ->
  h2_req x = Some rin -> (exists fs tr, i_fs x = Some fs /\ H2Msg.accept p fs [concat (i_data x)] tr = Some q) ->
  req_method (h1_req t q) = req_method rin /\ req_target (h1_req t q) = req_target rin /\
  req_body (h1_req t q) = req_body rin.
Proof.
  intros Tt Tp Hr (fs & tr & Ef & A). unfold h2_req in Hr. rewrite Ef in Hr.
  destruct (NgxH2.ngx_h2_section fs) as [[ps kept]|] eqn:N; [|discriminate Hr].
  destruct (ngx_rfc_pseudos p fs _ tr ps kept q N A) as (Em & Ep & Eb).
  rewrite Em, Ep in Hr. injection Hr as <-. cbn. unfold target. rewrite Tt, Tp. cbn.
  rewrite Eb. cbn. rewrite app_nil_r. auto.
Qed.

Theorem dec_obs p t x rin q :
  tp_target t = TfOrigin -> tp_path t = RVerbatim ->
  h2_req x = Some rin -> (exists fs tr, i_fs x = Some fs /\ H2Msg.accept p fs [concat (i_data x)] tr = Some q) ->
  oeq obs_method (h1_req t q) rin /\ oeq obs_target (h1_req t q) rin /\ oeq obs_body (h1_req t q) rin.
Proof.
  intros Tt Tp Hr Ha. destruct (dec_agree p t x rin q Tt Tp Hr Ha) as (Em & Et & Eb).
  apply ESXHttp.view_obs. rewrite Em, Et, Eb. reflexivity.
Qed.

Lemma t_base_origin : tp_target t_base = TfOrigin /\ tp_path t_base = RVerbatim.
Proof. split; reflexivity. Qed.

(** ES254: B3 is not an identity of decoders. *)
Theorem dec_sep :
  (NgxH2.ngx_kept NgxH2.w_edge_ws <> None /\ forall p, H2Msg.accept p NgxH2.w_edge_ws [] [] = None) /\
  (NgxH2.ngx_accepts NgxH2.w_trace = false /\ exists p q, H2Msg.accept p NgxH2.w_trace [] [] = Some q) /\
  (exists p q, NgxH2.ngx_kept NgxH2.w_name_at = Some [] /\ H2Msg.accept p NgxH2.w_name_at [] [] = Some q /\
     H2Msg.q_fields q <> []).
Proof.
  split; [|split].
  - destruct NgxH2.ngx_dev_edge_ws as (K & R). split; [rewrite K; discriminate|exact (NgxH2.rfc_rejects_all _ R)].
  - destruct NgxH2.ngx_lim_trace as (A & R). split; [exact A|exact (NgxH2.rfc_accepts_some _ R)].
  - destruct NgxH2.ngx_dev_drop_at_name as (K & A). do 2 eexists. split; [exact K|]. split; [exact A|]. discriminate.
Qed.
