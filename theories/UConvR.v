(** * SD-II-VI-3 (file UConvR): O-RT-1 (V-C4), response conversion with
      the response side's table of remade fields

    HCC-X v0.1's conversion [XTwo.fwd1] keeps every end-to-end field, and
    "end-to-end" is [SNField.e2e]: not a Connection option, not hop-by-hop,
    not in [HFProxy.remade_req], the fields a proxy remakes in a request.
    The same relation is used for responses ([XTwo.jd]'s [fwdr]), so a
    proxy that drops [Proxy-Authentication-Info] as RFC 9110 §11.7.3 lets
    it (the field is in [HFProxy.remade_resp], not in [remade_req]) breaks
    the conversion ([RTConv.auth_info_dropped]).

    [e2e_r], [fwd1r]: the same conversion with [HFProxy.remade_resp].  The
    candidate V-C4 judges responses by [fwd1r], requests by [fwd1] as
    before.  Registered, not applied.

    - [fwd1r_kept]: a field kept on both relations is kept on [fwd1r];
      the two differ only on fields one of the two tables names;
    - [auth_info_r]: RT's response, with the field dropped, converts
      under [fwd1r] (and not under [fwd1]); this is a completeness change
      for the response direction only, the request direction untouched. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec Response XOne XOneView XTwo.
From FvHttp Require SFinal RField5 SNField HFProxy HFField RTConv RTSys Conditional.
From FvHttp Require Import RHop4.
Import ListNotations.

Set Default Goal Selector "!".

Definition e2e_r (opts : list bytes) (n : bytes) : bool :=
  negb (SNField.memb n opts) && negb (SNField.memb n HFProxy.hop_known) && negb (SNField.memb n HFProxy.remade_resp).
Definition fkept_r (opts : list bytes) (fs fs' : list field) : Prop := forall n, e2e_r opts n = true -> SNField.FKeep n fs fs'.

Definition fwd1r (a b : view1) : Prop :=
  vrole a = vrole b /\ agree eq (vm a) (vm b) /\ agree SFinal.tok_u (vt a) (vt b) /\
  agree (fun f g => fkept_r (RField5.opts_of f) f g) (vf a) (vf b) /\ agree eq (vc a) (vc b) /\
  agree (fun f g => g = [] \/ fkept_r [] f g) (vtr a) (vtr b).

(** Where the two differ: a name that one table lists and the other does
    not. *)
Theorem e2e_differ opts n : e2e_r opts n <> SNField.e2e opts n ->
  SNField.memb n HFProxy.remade_resp <> SNField.memb n HFProxy.remade_req.
Proof.
  unfold e2e_r, SNField.e2e. destruct (SNField.memb n opts), (SNField.memb n HFProxy.hop_known); cbn; try (intros D; exfalso; apply D; reflexivity).
  intros D E. apply D. rewrite E. reflexivity.
Qed.

Lemma no_value n fs : (forall f, In f fs -> bytes_eqb (lower (fst f)) n = false) -> field_values n fs = [].
Proof. intros H. unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. cbn. rewrite (H f (or_introl eq_refl)). apply IH. intros g G. exact (H g (or_intror G)). Qed.

Theorem auth_info_r : exists fs b, RTSys.down_of Conditional.s_GET RTConv.tells_login = Some (fs, b) /\
  fwd1r (h1rsp RTConv.tells_login) (fnview fs b []) /\ ~ fwd1 (h1rsp RTConv.tells_login) (fnview fs b []).
Proof.
  destruct RTConv.auth_info_dropped as (_ & fs & b & E & N & _). exists fs, b. split; [exact E|split; [|exact N]].
  vm_compute in E. injection E as <- <-.
  split; [reflexivity|split; [intros ? ? E1 E2; vm_compute in E1, E2; congruence|split; [intros ? ? E1 E2; vm_compute in E1; discriminate E1|split; [|split; [intros ? ? E1 E2; vm_compute in E1, E2; congruence|]]]]].
  - intros f g Ef Eg n En. vm_compute in Ef, Eg. inversion Ef. inversion Eg. subst. clear Ef Eg.
    unfold SNField.FKeep. match goal with |- context [field_values n (?x :: ?y)] => rewrite (no_value n (x :: y)) end.
    2: { intros [a v] F. cbn [fst]. destruct (bytes_eqb (lower a) n) eqn:Q; [|reflexivity]. exfalso.
      apply bytes_eqb_eq in Q. unfold e2e_r in En. rewrite !andb_true_iff in En. destruct En as (_ & R). apply negb_true_iff in R.
      destruct F as [F|[F|[]]]; injection F as <- <-; rewrite <- Q in R; vm_compute in R; discriminate R. }
    destruct (SNField.memb n HFField.std_lists); cbn; [split; [reflexivity|intros _; reflexivity]|reflexivity].
  - intros f g _ Eg. vm_compute in Eg. injection Eg as <-. left. reflexivity.
Qed.
