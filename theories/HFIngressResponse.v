(** RFC 9112 section 6.3 item 5. Bind a framing failure to the first
    waiting request. Earlier framing cases take precedence. *)
From Stdlib Require Import List Arith Lia Permutation.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead
  HFClientRead HFClientConn HFH1CoverageTransfer.
Import ListNotations.

Definition fatal_header m x :=
  exists minor st rs fs rest,
    RHead rlenient x (1,minor) st rs fs rest /\
    tunnel m st = false /\ no_body m st = false /\ Unrecoverable fs.

Theorem identified rp x minor st rs fs rest m :
  RHead rp x (1,minor) st rs fs rest ->
  tunnel m st = false -> no_body m st = false -> InvalidCL fs ->
  fatal_header m x.
Proof.
  intros H T N I. exists minor,st,rs,fs,rest. split; [|auto].
  exact (RHead_mono rp rlenient (rprofile_le_lenient _) _ _ _ _ _ _ H).
Qed.

Theorem irrevocable m x y : fatal_header m x -> fatal_header m (x ++ y).
Proof.
  intros (minor & st & rs & fs & rest & H & T & N & I).
  destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & -> & _ & P).
  rewrite <- app_assoc. eapply identified; [apply P|exact T|exact N|exact I].
Qed.

Lemma fatal_broken m x : fatal_header m x -> Broken m x.
Proof.
  intros (minor & st & rs & fs & rest & H & T & N & I).
  exact (bad_length_broken _ _ _ _ _ _ _ H T N I).
Qed.

Lemma no_skip m x rest : fatal_header m x -> ~ RPassed m x rest.
Proof.
  intros F (n & st & rs & fs & x1 & b & tr & H & B & P).
  apply (resp_not_broken false m x (mkResponse (1,n) st rs fs b tr) rest CKeep).
  - econstructor; [exact H|reflexivity|exact B|]. right. auto.
  - now apply fatal_broken.
Qed.

Definition caller ro :=
  match ro with RoleProxy => GatewayIn | RoleUA => UserIn end.
Definition notify ro :=
  match ro with RoleProxy => BadGateway | RoleUA => Discarded end.

Theorem disposition m x ro e v n report :
  fatal_header m x ->
  ClientSays ro e m x v -> ClientThen m x v n -> ClientTells ro v report ->
  v = CRefuse /\ n = CStop /\ report = notify ro.
Proof.
  intros F S T G. pose proof (fatal_broken _ _ F) as B.
  pose proof (broken_told _ _ _ _ _ _ B S G) as R.
  pose proof (end_keeps_error _ _ _ _ _ B S) as E. subst v.
  split; [reflexivity|]. split; [|exact R].
  inversion T; subst; [reflexivity|exfalso; eapply no_skip; eauto|].
  destruct F as (n & st & rs & fs & z & Hd & _). exfalso.
  match goal with A : ~ (exists _ _ _ _ _, _) |- _ =>
    apply A; exists (1,n),st,rs,fs,z; exact Hd end.
Qed.

Definition at_front q s :=
  (exists qs, c_wait s = q::qs) /\ fatal_header (req_method q) (c_in s).

Lemma frozen c s t q : at_front q s -> KStep c s t ->
  at_front q t /\ c_got t = c_got s.
Proof.
  intros [[qs W] F] S. inversion S; subst; cbn [at_front c_wait c_in c_got];
    try (split; [split; [eauto|exact F]|reflexivity]); try congruence.
  { split; [split; [eauto|now apply irrevocable]|reflexivity]. }
  { cbn [c_wait]. rewrite W. eexists. reflexivity. }
  all: match goal with
    | E : c_wait _ = ?a :: _, D : ClientSays _ _ (req_method ?a) _ _ |- _ =>
      assert (a = q) by congruence; subst a
    end.
  all: exfalso; first
   [ match goal with D : ClientSays _ _ _ _ (CRead _ _ _) |- _ =>
       discriminate (end_keeps_error _ _ _ _ _ (fatal_broken _ _ F) D) end
   | match goal with D : Skipped _ _ _ _ |- _ =>
       destruct D as (n & rs & fs & z & b & tr & Head & Bod & Pers);
       eapply no_skip; [exact F|unfold RPassed; eauto 14] end ].
Qed.

Theorem no_later_delivery c s t q : at_front q s -> KRun c s t ->
  at_front q t /\ c_got t = c_got s.
Proof.
  intros A R. induction R; [auto|]. destruct IHR as [U V].
  destruct (frozen _ _ _ _ U H) as [P Q]. split; [exact P|congruence].
Qed.

(** The action list describes one valid implementation order. The
    obligations themselves are attached to the same request owner. *)
Definition stop s :=
  mkCconn (c_all s) (c_in s) (c_end s) (c_sent s) (c_wait s)
          (c_got s) (c_out s) (c_left s) MClosed.
Definition finish c s q owner t actions :=
  reads s /\ at_front q s /\ owner = c_owner s /\
  KStep c s t /\ t = stop s /\ Permutation (Fatal (caller (c_role c))) actions /\
  ClientSays (c_role c) (c_end s) (req_method q) (c_in s) CRefuse /\
  ClientThen (req_method q) (c_in s) CRefuse CStop /\
  ClientTells (c_role c) CRefuse (notify (c_role c)).

Theorem can_finish c s q :
  reads s -> at_front q s ->
  finish c s q (c_owner s) (stop s) (Fatal (caller (c_role c))).
Proof.
  intros R A. destruct (client_exists (c_role c) (c_end s) (req_method q) (c_in s))
    as (v & n & r & V & N & T).
  destruct (disposition _ _ _ _ _ _ _ (proj2 A) V N T) as [-> [-> ->]].
  unfold finish. split; [exact R|]. split; [exact A|]. split; [reflexivity|].
  split; [apply K_close|]. split; [reflexivity|]. split; [reflexivity|]. auto.
Qed.

Theorem attributed c s q owner t actions :
  KRun c cfresh s -> finish c s q owner t actions ->
  nth_error (c_sent s) owner = Some q /\
  In ClosePeer actions /\ In DropResponse actions /\
  (In (Reply 502) actions <-> c_role c = RoleProxy) /\
  (forall u, KRun c t u ->
    c_mode u = MClosed /\ c_out u = c_out s /\ c_got u = c_got s).
Proof.
  intros K [_ [[[qs W] F] [-> [_ [-> [P _]]]]]].
  split.
  - destruct (krun_inv c cfresh s) as [A [done E] _ _ _ _ _ _]; try assumption.
    + apply cfresh_inv.
    + rewrite (owner_at _ _ E), E, nth_error_app2, Nat.sub_diag, W by lia. reflexivity.
  - assert (M : forall a, In a actions <-> In a (Fatal (caller (c_role c)))).
    { intro a. split; apply Permutation_in; [symmetry|]; exact P. }
    rewrite !M. split; [destruct (c_role c); cbn; auto|].
    split; [destruct (c_role c); cbn; auto|].
    split; [destruct (c_role c); cbn; intuition congruence|].
    intros u H. destruct (closed_ends c (stop s) u eq_refl H) as [G [O [_ [_ Closed]]]].
    auto.
Qed.

From FvHttp Require Import Abnf HFUri HFDuplexEx.
From Stdlib Require String.
Import String.StringSyntax.

Example get_bad y : fatal_header (B "GET") (bad_length ++ y).
Proof.
  apply irrevocable.
  pose proof (rhead_exec_sound rlenient (S (length bad_length)) bad_length
    (1,1) 200 (B "OK") [(B "Content-Length",B "x")] (B "ab")
    ltac:(vm_compute; reflexivity)) as H.
  eapply identified; [exact H|reflexivity|reflexivity|].
  split; [reflexivity|]. split; [vm_compute; discriminate|].
  intros (n & _ & F & _). apply Forall_inv in F. apply matchb_spec in F.
  vm_compute in F. discriminate.
Qed.

Example different_methods :
  ~ fatal_header (B "HEAD") bad_length /\
  ~ fatal_header (B "CONNECT") bad_length.
Proof.
  split; intro F; apply fatal_broken in F;
  destruct F as [[_ V]|D].
  all: pose proof (rhead_exec_sound rlenient (S (length bad_length)) bad_length
    (1,1) 200 (B "OK") [(B "Content-Length",B "x")] (B "ab")
    ltac:(vm_compute; reflexivity)) as H.
  all: try (apply (rhead_dead_not_ended _ D); eapply rhead_ended; exact H).
  all: apply V; eexists 1, 200, _, _, _; split; [exact H|];
    first [left; reflexivity|right; left; reflexivity].
Qed.
