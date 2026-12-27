(** * SD-II-T-II, T33-T36: message semantics on HCC-X1, minimal regression

    One exchange (key 1, request instance 16, response instance 17), both
    sides over, delivery as written; only the views differ.  Each row is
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
  Obs (Dir [(16, 1, qw)] [(1, Some 16, qr)]) (Dir [(17, 1, rw)] [(1, Some 17, rr)]) e1 e1 e1 e1 FromHF FromHF.

Definition q (t : tview) (fs : list field) : view1 := V1 QReq (Some (B "GET")) (Some t) (Some fs) (Some []) (Some []).
Definition rs (role : role1) (st : bytes) (fs : list field) (c : bytes) : view1 := V1 role (Some st) None (Some fs) (Some c) (Some []).

Definition qa := q XCand.ta [].
Definition ok200 := rs QFinal (B "200") [(B "content-length", B "2")] (B "hi").

Lemma safe_ex qv rv : wfb final1 (ex1 qv qv rv rv) = true -> completeb final1 fullb1 (ex1 qv qv rv rv) = true -> Safe vok1 vfull1 final1 (ex1 qv qv rv rv).
Proof. intros W C. apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); auto. Qed.

Lemma viol_q qw qr rv : ~ vok1 qw qr -> Viol vok1 final1 (ex1 qw qr rv rv).
Proof.
  intros N. split; [apply (wfb_ok final1); unfold wfb, finals; cbn; destruct (final1 rv); reflexivity|]. left. right. left.
  exists 1, 16, qr, qw. split; [left; reflexivity|split; [left; reflexivity|exact N]].
Qed.

Lemma viol_r qv rw rr : final1 rr = true -> ~ vok1 rw rr -> Viol vok1 final1 (ex1 qv qv rw rr).
Proof.
  intros Fr N. split; [|right; left; right; left; exists 1, 17, rr, rw; split; [left; reflexivity|split; [left; reflexivity|exact N]]].
  apply (wfb_ok final1). unfold wfb, finals. cbn. rewrite Fr. reflexivity.
Qed.

Theorem s_normal : Safe vok1 vfull1 final1 (ex1 qa qa ok200 ok200).
Proof. apply safe_ex; vm_compute; reflexivity. Qed.

(** T33: roles and status. *)
Theorem s_role : Viol vok1 final1 (ex1 qa qa (rs QInterim (B "200") [] (B "hi")) (rs QFinal (B "200") [] (B "hi"))).
Proof. apply viol_r; [reflexivity|]. intros (E & _). discriminate E. Qed.

Theorem s_status : Viol vok1 final1 (ex1 qa qa ok200 (rs QFinal (B "204") [(B "content-length", B "2")] (B "hi"))).
Proof. apply viol_r; [reflexivity|]. intros (_ & E & _). specialize (E _ _ eq_refl eq_refl). discriminate E. Qed.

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
  intros O F. split; [apply (wfb_ok final1); unfold wfb, finals; cbn; reflexivity|split].
  - intros [X|[X|[X|X]]].
    + destruct X as [X|[X|[X|X]]].
      * destruct X as (k & i & v & j & k' & v' & R & W & E & N). destruct R as [R|[]]. destruct W as [W|[]]. inversion R; inversion W; subst. exact (N eq_refl).
      * destruct X as (k & i & v & v' & R & W & N). destruct R as [R|[]]. destruct W as [W|[]]. inversion R; inversion W; subst. exact (N O).
      * destruct X as (k & i & v & R & N). destruct R as [R|[]]. inversion R; subst. apply N. left. reflexivity.
      * destruct X as (k & v & R & _). destruct R as [R|[]]. discriminate R.
    + apply (noconf_dir vok1 vok1_refl (Dir [(17, 1, ok200)] [(1, Some 17, ok200)]) (nodupb_ok (map wid [(17, 1, ok200)]) eq_refl)); [|exact X].
      intros k s v [R|[]]. inversion R; subst. exists 17. split; [reflexivity|left; reflexivity].
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. destruct W as [W|[]]. inversion W; subst. exact (N eq_refl).
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. destruct W as [W|[]]. inversion W; subst. exact (N eq_refl).
  - intros (E & _). destruct E as (_ & _ & _ & (_ & Fr) & _). exact (F (Fr (1, Some 16, qr) (or_introl eq_refl))).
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
Theorem s_class : Gap vok1 vfull1 final1 (Obs (Dir [(16, 1, q tslash [])] [(1, Some 16, q tstar [])]) (Dir [(17, 1, ok200)] [(1, Some 17, ok200)]) e1 e1 e1 e1 FromHF FromHF).
Proof.
  split; [apply (wfb_ok final1); reflexivity|split].
  - intros [X|[X|[X|X]]].
    + destruct X as [X|[X|[X|X]]].
      * destruct X as (k & i & v & j & k' & v' & R & W & E & N). destruct R as [R|[]]. destruct W as [W|[]]. inversion R; inversion W; subst. exact (N eq_refl).
      * destruct X as (k & i & v & v' & R & W & N). destruct R as [R|[]]. destruct W as [W|[]]. inversion R; inversion W; subst. apply N.
        split; [reflexivity|split; [intros x y E F; cbn in E, F; congruence|split; [|split; [|split]]]].
        -- intros a b E F. cbn in E, F. injection E as <-. injection F as <-. exact tok_u_class.
        -- intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl.
        -- intros a b E F. cbn in E, F. congruence.
        -- intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl.
      * destruct X as (k & i & v & R & N). destruct R as [R|[]]. inversion R; subst. apply N. left. reflexivity.
      * destruct X as (k & v & R & _). destruct R as [R|[]]. discriminate R.
    + apply (noconf_dir vok1 vok1_refl (Dir [(17, 1, ok200)] [(1, Some 17, ok200)]) (nodupb_ok (map wid [(17, 1, ok200)]) eq_refl)); [|exact X].
      intros k s v [R|[]]. inversion R; subst. exists 17. split; [reflexivity|left; reflexivity].
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. destruct W as [W|[]]. inversion W; subst. exact (N eq_refl).
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. destruct W as [W|[]]. inversion W; subst. exact (N eq_refl).
  - intros (E & _). destruct E as (_ & _ & _ & (_ & Fr) & _). destruct (Fr (1, Some 16, q tstar []) (or_introl eq_refl)) as (_ & T & _).
    destruct (T eq_refl) as (t & x & E & K & _). injection E as <-. vm_compute in K. discriminate K.
Qed.

(** T35: fields and content. *)
Theorem s_field : Viol vok1 final1 (ex1 qa qa ok200 (rs QFinal (B "200") [(B "content-length", B "3")] (B "hi"))).
Proof.
  apply viol_r; [reflexivity|]. intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (B "content-length")).
  vm_compute in F. discriminate F.
Qed.

Theorem s_content : Viol vok1 final1 (ex1 qa qa ok200 (rs QFinal (B "200") [(B "content-length", B "2")] (B "yo"))).
Proof. apply viol_r; [reflexivity|]. intros (_ & _ & _ & _ & E & _). specialize (E _ _ eq_refl eq_refl). discriminate E. Qed.

(** A response stream that ended with only an interim response: the
    client says the response direction ended, no final response is
    attributed; not complete. *)
Theorem s_only_interim : Gap vok1 vfull1 final1 (ex1 qa qa (rs QInterim (B "103") [] []) (rs QInterim (B "103") [] [])).
Proof.
  split; [apply (wfb_ok final1); reflexivity|split].
  - intros [X|[X|[X|X]]].
    + apply (noconf_dir vok1 vok1_refl (Dir [(16, 1, qa)] [(1, Some 16, qa)]) (nodupb_ok (map wid [(16, 1, qa)]) eq_refl)); [|exact X].
      intros k s v [R|[]]. inversion R; subst. exists 16. split; [reflexivity|left; reflexivity].
    + apply (noconf_dir vok1 vok1_refl (Dir [(17, 1, rs QInterim (B "103") [] [])] [(1, Some 17, rs QInterim (B "103") [] [])]) (nodupb_ok (map wid [(17, 1, rs QInterim (B "103") [] [])]) eq_refl)); [|exact X].
      intros k s v [R|[]]. inversion R; subst. exists 17. split; [reflexivity|left; reflexivity].
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. destruct W as [W|[]]. inversion W; subst. exact (N eq_refl).
    + destruct X as (k & s & _ & W & N). apply lookup_in in W. destruct W as [W|[]]. inversion W; subst. exact (N eq_refl).
  - intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (_ & _ & _ & _ & _ & F).
    destruct (F 1 eq_refl) as (x & [<-|[]] & _ & E). discriminate E.
Qed.
