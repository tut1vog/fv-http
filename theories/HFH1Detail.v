(** RFC 9112 §§2, 6 and 6.3. Request message framing is independent
    of method semantics. The absence of CONNECT content (RFC 9110
    §9.3.6) is checked separately, after delimiting the message.
    Parallel entry to Spec.Req, reusing its Head, Body and checks. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Exec Sound SpRun
  Mono Complete Response HFOctets.
Import ListNotations.

Inductive FramedRequest (p : Profile) : bytes -> request -> bytes -> bool -> Prop :=
| ReadRequest x m t maj minor fs x1 body tr x' forced close :
    Head p x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->                         (* RFC 9112 §2.3: major version 1 *)
    target_ok p m t = true ->
    host_ok minor fs = true ->
    conn_noctl fs = true ->
    Body p minor fs x1 body tr x' forced ->
    (* RFC 9112 §9.3: a connection may always be closed; it may stay open
       only if persistence applies and nothing forces a close. *)
    (close = false -> forced = false /\ persistent minor fs = true) ->
    FramedRequest p x (mkRequest m t (maj, minor) fs body tr) x' close.

Definition NoConnectContent q := req_method q = s_CONNECT -> req_body q = [].
Definition request_kind fs := coded_kind fs KFault KEmpty.
Theorem method_independent p minor fs x b tr rest f :
  Body p minor fs x b tr rest f -> ReadsAs p (request_kind fs) fs x b tr rest.
Proof. intros H. apply (body_kind _ _ _ _ _ _ _ _ _ _ H). auto. Qed.

Theorem other_method p x q rest close :
  req_method q <> s_CONNECT ->
  (FramedRequest p x q rest close <-> Req p x q rest close).
Proof.
  intros N. assert (B : bytes_eqb (req_method q) s_CONNECT = false).
  { destruct (bytes_eqb _ _) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]. }
  split; intros H; destruct H; cbn [req_method] in B.
  - econstructor; eauto. unfold ReqBody. rewrite B. eassumption.
  - unfold ReqBody in *. rewrite B in *. econstructor; eauto.
Qed.

Definition RequestOctets p u q close :=
  Spells (fun x q rest => FramedRequest p x q rest close) u q.

Theorem request_octets p x q rest close :
  FramedRequest p x q rest close <-> exists u, x = u ++ rest /\ RequestOctets p u q close.
Proof.
  split; [|intros (u & -> & _ & H); exact (H rest)].
  destruct 1 as [x m t maj minor fs x1 b tr rest forced close H V T Ho C B K].
  destruct (head_cut _ _ _ _ _ H) as (u & -> & Nu & G).
  destruct (body_cut _ _ _ _ _ _ _ _ B) as (v & -> & Y).
  exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|].
  intros z. rewrite <- app_assoc.
  exact (ReadRequest p _ m t maj minor fs _ b tr z forced close (G _) V T Ho C (Y z) K).
Qed.
Theorem request_more p x q rest close y :
  FramedRequest p x q rest close -> FramedRequest p (x ++ y) q (rest ++ y) close.
Proof.
  rewrite !request_octets. intros (u & -> & O). exists u.
  split; [symmetry; apply app_assoc|exact O].
Qed.

(** Acceptance kernel derived from Exec.exec_core, using body_exec
    uniformly. This does not select recovery or early error policy. *)
Definition framed_core (p : Profile) (fuel : nat) (x : bytes) : res (request * bool) :=
  match head_loop p fuel x with
  | Ok ((m, t, (maj, minor)), fs) x1 =>
      if negb (maj =? 1) then Err 505
      else if negb (target_ok p m t) then Err 400
      else if negb (host_ok minor fs) then Err 400
      else if negb (conn_noctl fs) then Err 400
      else res_map (fun '(body, tr, forced) =>
                      (mkRequest m t (maj, minor) fs body tr, forced || negb (persistent minor fs)))
                   (body_exec p fuel minor fs x1)
  | Err s => Err s
  | More => More
  | OutOfFuel => OutOfFuel
  end.

Theorem core_sound p n x r close rest :
  framed_core p n x = Ok (r,close) rest -> FramedRequest p x r rest close.
Proof.
  unfold framed_core.
  destruct (head_loop p n x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Hh; try discriminate.
  destruct (negb (maj =? 1)) eqn:Mj; [discriminate|].
  destruct (negb (target_ok p m t)) eqn:Tg; [discriminate|].
  destruct (negb (host_ok minor fs)) eqn:Ho; [discriminate|].
  destruct (negb (conn_noctl fs)) eqn:Co; [discriminate|].
  intros H. apply res_map_ok in H as [[[b tr] f] [Hb Heq]]. inversion Heq; subst.
  apply negb_false_iff in Mj, Tg, Ho, Co. apply Nat.eqb_eq in Mj. subst.
  econstructor; eauto using head_loop_sound, body_exec_sound.
  intros Hc. apply orb_false_iff in Hc as [-> Hp]. split; auto. apply negb_false_iff; auto.
Qed.

Theorem core_complete p x r rest close :
  FramedRequest p x r rest close -> forall n, length x < n ->
  exists r' close', framed_core p n x = Ok (r',close') rest /\ req_sim r r'.
Proof.
  intros H n Hlt.
  inversion H as [x0 m t maj minor fs x1 body tr x0' forced c Hh Hmaj Htg Hho Hco Hb Hc]; subst.
  unfold framed_core. destruct (head_loop_complete p _ _ _ _ Hh n Hlt) as (fs' & Eh & Hs). rewrite Eh. simpl.
  rewrite Htg. simpl.
  assert (Hho' : host_ok minor fs' = true).
  { unfold host_ok in *. pose proof (field_values_sim s_host _ _ Hs) as V.
    rewrite <- (map_sq_length _ _ V), <- (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) V). exact Hho. }
  rewrite Hho'. simpl.
  rewrite (conn_noctl_sim _ _ Hs), Hco. simpl.
  pose proof (Head_length _ _ _ _ _ Hh).
  destruct (body_exec_complete p _ _ _ _ _ _ _ _ Hb Hs n) as (tr' & Eb & Ht); [lia|]. rewrite Eb. simpl.
  eexists. eexists. split; [reflexivity|]. repeat split; auto.
Qed.

Lemma request_mono p p' x q rest close :
  profile_le p p' -> FramedRequest p x q rest close -> FramedRequest p' x q rest close.
Proof. intros L H. destruct H. econstructor; eauto using Head_mono, Body_mono, target_ok_mono. Qed.

Theorem request_one_cut p1 p2 x q1 q2 r1 r2 c1 c2 :
  FramedRequest p1 x q1 r1 c1 -> FramedRequest p2 x q2 r2 c2 -> r1 = r2 /\ req_sim q1 q2.
Proof.
  intros H1 H2.
  apply (request_mono _ _ _ _ _ _ (profile_le_lenient p1)) in H1.
  apply (request_mono _ _ _ _ _ _ (profile_le_lenient p2)) in H2.
  destruct (core_complete _ _ _ _ _ H1 (S (length x)) (Nat.lt_succ_diag_r _)) as (a & b & E & U).
  destruct (core_complete _ _ _ _ _ H2 (S (length x)) (Nat.lt_succ_diag_r _)) as (c & d & F & V).
  rewrite E in F. injection F as <- _ <-. split; [reflexivity|].
  exact (req_sim_trans _ _ _ U (req_sim_sym _ _ V)).
Qed.
Theorem request_not_early p1 p2 u v q1 q2 c1 c2 :
  RequestOctets p1 u q1 c1 -> RequestOctets p2 (u ++ v) q2 c2 -> v = [].
Proof.
  intros [_ H1] [_ H2]. destruct (request_one_cut _ _ _ _ _ _ _ _ _ (H1 v)
    ltac:(rewrite <- (app_nil_r (u ++ v)); exact (H2 []))) as [E _]. exact E.
Qed.

(** [NoConnectContent] applies when the transfer codings have already
    been fully decoded. [Body] itself removes only the final chunking. *)
Definition decoded_method (decode : list field -> bytes -> bytes -> Prop) q data :=
  decode (req_fields q) (req_body q) data /\ (req_method q = s_CONNECT -> data = []).

Theorem unframed_connect p minor fs x b tr rest forced :
  field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [] ->
  (Body p minor fs x b tr rest forced <-> ReqBody p s_CONNECT minor fs x b tr rest forced).
Proof.
  intros T L. unfold ReqBody. change (bytes_eqb s_CONNECT s_CONNECT) with true.
  split.
  - intros H. pose proof (Body_framing _ _ _ _ _ _ _ _ H) as F.
    inversion H; subst; try contradiction.
    + match goal with A : cl_elems _ <> [] |- _ => rewrite L in A; contradiction end.
    + auto.
  - intros [-> [-> [-> F]]]. inversion F; subst; try contradiction.
    + match goal with A : cl_elems _ <> [] |- _ => rewrite L in A; contradiction end.
    + now constructor.
Qed.

(** A framing terminator can consume octets even when the content is
    empty. The older CONNECT shortcut cannot read such a body. *)
Theorem chunked_consumes p minor fs x b tr rest forced :
  Body p minor fs x b tr rest forced ->
  field_values s_transfer_encoding fs <> [] ->
  length rest < length x /\ ~ ReqBody p s_CONNECT minor fs x b tr rest forced.
Proof.
  intros H T. inversion H; subst; try contradiction.
  match goal with C : Chunked _ _ _ _ _ |- _ =>
    destruct (chunked_cut _ _ _ _ _ C) as (u & E & N & _)
  end.
  assert (L : length rest < length x).
  { rewrite E, length_app. destruct u; [contradiction|cbn; lia]. }
  split; [exact L|]. intros [_ [_ [R _]]]. rewrite R in L. lia.
Qed.
