(** * SD-II-T-II, T33-T36: message semantics on HCC-X1, minimal regression

    One exchange (key 1, request instance [(1, 0)], response instance
    [(1, 0)]), both sides over, delivery as written; only the views
    differ.  Each row is
    a semantic conflict or a legal difference already settled for HCC v1
    or SD-II-N, now on HCC-X1's views. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri RCore5 SFinal XOne XOneDec XOneView.
From FvHttp Require XCand.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition e1 : list (nat * st) := [(1, Ended)].
Definition ex1 (qw qr rw rr : view1) : @obs view1 :=
  Obs (Dir [Wr (1, 0) (Some 1) qw] [Rd 0 (Some 1) (Some (1, 0)) qr] true true) (Dir [Wr (1, 0) (Some 1) rw] [Rd 0 (Some 1) (Some (1, 0)) rr] true true)
    e1 e1 e1 e1 FromHF FromHF.

Lemma wf_ex qw qr rw rr : WF (ex1 qw qr rw rr).
Proof. apply wfb_ok. reflexivity. Qed.

Lemma noconf_ex qw qr rw rr : vok1 qw qr -> vok1 rw rr -> ~ Conflict vok1 final1 (ex1 qw qr rw rr).
Proof.
  intros Oq Or. apply (noconf_run vok1 final1); [apply wf_ex|apply onceb_ok; reflexivity|apply onceb_ok; reflexivity| | |reflexivity| |reflexivity|reflexivity].
  - intros x [<-|[]]. left. exists (Wr (1, 0) (Some 1) qw). cbn. auto.
  - intros x [<-|[]]. left. exists (Wr (1, 0) (Some 1) rw). cbn. auto.
  - unfold finalsb, finkey. cbn. destruct (final1 rr); reflexivity.
Qed.

Definition q (t : tview) (fs : list field) : view1 := V1 QReq (Some (B "GET")) (Some t) (Some fs) (Some []) (Some []).
Definition rs (role : role1) (st : bytes) (fs : list field) (c : bytes) : view1 := V1 role (Some st) None (Some fs) (Some c) (Some []).

Definition qa := q XCand.ta [].
Definition ok200 := rs QFinal (B "200") [(B "content-length", B "2")] (B "hi").

Lemma viol_q qw qr rv : ~ vok1 qw qr -> Viol vok1 final1 (ex1 qw qr rv rv).
Proof.
  intros N. split; [apply wf_ex|]. left. right. left.
  exists (Rd 0 (Some 1) (Some (1, 0)) qr), (Wr (1, 0) (Some 1) qw). cbn. auto.
Qed.

Lemma viol_r qv rw rr : ~ vok1 rw rr -> Viol vok1 final1 (ex1 qv qv rw rr).
Proof.
  intros N. split; [apply wf_ex|]. right. left. right. left.
  exists (Rd 0 (Some 1) (Some (1, 0)) rr), (Wr (1, 0) (Some 1) rw). cbn. auto.
Qed.

Theorem s_normal : Safe vok1 vfull1 final1 (ex1 qa qa ok200 ok200).
Proof. apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity. Qed.

(** T33: roles and status. *)
Theorem s_role : Viol vok1 final1 (ex1 qa qa (rs QInterim (B "200") [] (B "hi")) (rs QFinal (B "200") [] (B "hi"))).
Proof. apply viol_r. intros (E & _). discriminate E. Qed.

Theorem s_status : Viol vok1 final1 (ex1 qa qa ok200 (rs QFinal (B "204") [(B "content-length", B "2")] (B "hi"))).
Proof. apply viol_r. intros (_ & E & _). specialize (E _ _ eq_refl eq_refl). discriminate E. Qed.

Theorem s_method : Viol vok1 final1 (ex1 qa (V1 QReq (Some (B "HEAD")) (Some XCand.ta) (Some []) (Some []) (Some [])) ok200 ok200).
Proof. apply viol_q. intros (_ & E & _). specialize (E _ _ eq_refl eq_refl). discriminate E. Qed.

(** T34: targets.  Two determined identities that differ: a violation;
    a view with no identity, or of an unsupported class: a gap. *)
Theorem s_target : Viol vok1 final1 (ex1 qa (q XCand.tb []) ok200 ok200).
Proof.
  apply viol_q. intros (_ & _ & T & _). specialize (T _ _ eq_refl eq_refl).
  assert (X : exists x y, tid XCand.ta = Some x /\ tid XCand.tb = Some y /\ x <> y).
  { eexists _, _. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. }
  destruct X as (x & y & Ix & Iy & N). exact (N (T x y Ix Iy)).
Qed.

Lemma gap_q qr : vok1 qa qr -> ~ vfull1 qr -> Gap vok1 vfull1 final1 (ex1 qa qr ok200 ok200).
Proof.
  intros O F. split; [apply wf_ex|split; [apply noconf_ex; [exact O|apply vok1_refl]|]].
  intros (E & _). destruct E as (_ & _ & _ & _ & _ & _ & _ & (_ & Fr) & _). exact (F (Fr _ (or_introl eq_refl))).
Qed.

Lemma okq t : (forall x y, tid XCand.ta = Some x -> tid t = Some y -> x = y) -> vok1 qa (q t []).
Proof.
  intros T. split; [reflexivity|split; [intros x y E F; cbn in E, F; congruence|split; [|split; [|split]]]].
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. exact T.
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl.
  - intros a b E F. cbn in E, F. congruence.
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl.
Qed.

Theorem s_unknown : Gap vok1 vfull1 final1 (ex1 qa (q XCand.tn []) ok200 ok200).
Proof.
  apply gap_q; [apply okq; intros x y _ E; vm_compute in E; discriminate E|].
  intros (_ & T & _). destruct (T eq_refl) as (t & x & E & _ & I). injection E as <-. vm_compute in I. discriminate I.
Qed.

(** [GET /] against [GET *] on host [a]: one identity, two classes. *)
Theorem s_class : Gap vok1 vfull1 final1 (Obs (Dir [Wr (1, 0) (Some 1) (q tslash [])] [Rd 0 (Some 1) (Some (1, 0)) (q tstar [])] true true)
  (Dir [Wr (1, 0) (Some 1) ok200] [Rd 0 (Some 1) (Some (1, 0)) ok200] true true) e1 e1 e1 e1 FromHF FromHF).
Proof.
  assert (O : vok1 (q tslash []) (q tstar [])).
  { split; [reflexivity|split; [intros x y E F; cbn in E, F; congruence|split; [|split; [|split]]]].
    - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. exact tok_u_class.
    - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl.
    - intros a b E F. cbn in E, F. congruence.
    - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl. }
  split; [exact (wf_ex _ _ _ _)|split; [exact (noconf_ex _ _ _ _ O (vok1_refl _))|]].
  intros (E & _). destruct E as (_ & _ & _ & _ & _ & _ & _ & (_ & Fr) & _). destruct (Fr _ (or_introl eq_refl)) as (_ & T & _).
  destruct (T eq_refl) as (t & x & E & K & _). injection E as <-. vm_compute in K. discriminate K.
Qed.

(** T35: fields and content. *)
Theorem s_field : Viol vok1 final1 (ex1 qa qa ok200 (rs QFinal (B "200") [(B "content-length", B "3")] (B "hi"))).
Proof.
  apply viol_r. intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (B "content-length")).
  vm_compute in F. discriminate F.
Qed.

Theorem s_content : Viol vok1 final1 (ex1 qa qa ok200 (rs QFinal (B "200") [(B "content-length", B "2")] (B "yo"))).
Proof. apply viol_r. intros (_ & _ & _ & _ & E & _). specialize (E _ _ eq_refl eq_refl). discriminate E. Qed.

(** A response stream that ended with only an interim response: the
    client says the response direction ended, no final response is
    attributed; not complete. *)
Theorem s_only_interim : Gap vok1 vfull1 final1 (ex1 qa qa (rs QInterim (B "103") [] []) (rs QInterim (B "103") [] [])).
Proof.
  split; [apply wf_ex|split; [apply noconf_ex; apply vok1_refl|]].
  intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (_ & _ & _ & _ & _ & F).
  destruct (F 1 eq_refl) as (x & [<-|[]] & _ & E). discriminate E.
Qed.
