(** * SD-II-VI, F302 (file UTargetRT): V-C10 on hop A's views

    The views of hop A keep a target's class and identity, not its form
    ([XOneView.tview]); V-C10 ([UTarget.tclass2]) needs the form.  The one
    case V-C10 adds ([UTarget.tclass2_change]): OPTIONS with an
    origin-form target read by v0.1 as the server as a whole ("//x").  It
    can be told from the view after all: among OPTIONS targets of class
    [TUnsupported] that have an identity, the asterisk form and the
    server-wide absolute form have the path "/" ([HFOrigin.path_norm] of
    the empty path), and so has no other.  [unsup2_ident]: if the class is
    [TUnsupported], the method OPTIONS, the identity there and its path
    not "/", then V-C10's class is [TIdent].  So [vfull2], which accepts
    such a view, accepts no identity that V-C10 does not.  (The converse
    is not claimed: an origin-form "//x/.." whose path normalizes to "/"
    is not accepted.) *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFTargetUri TwoHop SNTarget HFOrigin.
From FvHttp Require UTarget.
Import ListNotations.

Set Default Goal Selector "!".

Lemma path_empty : path_norm [] = [x2f].
Proof. vm_compute. reflexivity. Qed.

Lemma hident_path cx v u x : target_of cx (hreq v) = Some u -> ident_of u = Some x -> i_path x = path_norm (u_path u).
Proof. intros _ I. unfold ident_of in I. destruct (origin_of u); [|discriminate I]. injection I as <-. reflexivity. Qed.

Theorem unsup2_ident cx m t fs b x :
  tclass_of cx (m, t, fs, b) = TUnsupported -> m = s_OPTIONS -> hident cx (m, t, fs, b) = Some x -> i_path x <> [x2f] ->
  UTarget.tclass2 cx (m, t, fs, b) = TIdent.
Proof.
  intros Cl -> H P. pose proof H as Hh. unfold hident in H. destruct (target_of cx (hreq (s_OPTIONS, t, fs, b))) as [u|] eqn:T; [|discriminate H].
  pose proof (hident_path _ _ _ _ T H) as Pt. unfold UTarget.tclass2, UTarget.supported2. unfold hident. rewrite T, H.
  unfold tclass_of, supported in Cl. unfold target_of in T. cbn [hreq req_method req_target] in T.
  assert (Nc : bytes_eqb s_OPTIONS s_CONNECT = false) by (vm_compute; reflexivity).
  rewrite Nc in Cl |- *. cbn [negb andb] in Cl |- *.
  revert Cl. destruct (form_of s_OPTIONS t) eqn:F; intros Cl.
  - reflexivity.
  - exfalso. destruct (server_wide s_OPTIONS (parse_ref t)) eqn:W; [|cbn in Cl; rewrite Hh in Cl; discriminate Cl].
    injection T as <-. unfold server_wide in W. apply andb_true_iff in W as [W _]. apply andb_true_iff in W as [_ W].
    destruct (u_path (parse_ref t)) eqn:U; [|discriminate W]. rewrite Pt, path_empty in P. exact (P eq_refl).
  - exfalso. unfold form_of in F. rewrite Nc in F. destruct (bytes_eqb t [x2a]); [discriminate F|]. destruct t as [|c r]; [discriminate F|]. destruct (byte_eqb c x2f); discriminate F.
  - exfalso. destruct (named_auth cx (host_field _)) as [a|]; [|discriminate T]. injection T as <-. cbn [u_path] in Pt. rewrite Pt, path_empty in P. exact (P eq_refl).
Qed.

(** ** The candidate completeness of a hop-A view *)
From FvHttp Require Import XOneView RCore5.

Definition tok2 (t : tview) (m : option bytes) : Prop :=
  exists x, tid t = Some x /\ (tcls t = TIdent \/ (tcls t = TUnsupported /\ m = Some s_OPTIONS /\ i_path x <> [x2f])).

Definition vfull2 (a : view1) : Prop :=
  vm a <> None /\ (vrole a = QReq -> exists t, vt a = Some t /\ tok2 t (vm a)) /\
  vf a <> None /\ vc a <> None /\ vtr a <> None.

Theorem vfull1_2 a : vfull1 a -> vfull2 a.
Proof.
  intros (M & T & R). split; [exact M|split; [|exact R]]. intros Q. destruct (T Q) as (t & x & E & K & I). exists t. split; [exact E|]. exists x. split; [exact I|left; exact K].
Qed.

(** What [vfull2] accepts of a target view is an identity V-C10 makes. *)
Theorem vfull2_sound cx m p fs b : tok2 (tview_of cx (m, p, fs, b)) (Some m) -> UTarget.tclass2 cx (m, p, fs, b) = TIdent.
Proof.
  intros (x & I & [K|(K & M & P)]).
  - cbn in K. destruct (UTarget.tclass2 cx (m, p, fs, b)) eqn:E2; [reflexivity| |];
      (destruct (UTarget.tclass2_change cx m p fs b) as (_ & _ & U); [rewrite E2, K; discriminate|rewrite U in K; discriminate K]).
  - injection M as ->. exact (unsup2_ident _ _ _ _ _ _ K eq_refl I P).
Qed.

Definition tok2b (t : tview) (m : option bytes) : bool :=
  match tid t with
  | Some x => match tcls t with
              | TIdent => true
              | TUnsupported => match m with Some m' => bytes_eqb m' s_OPTIONS && negb (bytes_eqb (i_path x) [x2f]) | None => false end
              | TNoAuth => false end
  | None => false end.
Definition fullb2 (a : view1) : bool :=
  is_some (vm a) && match vrole a with QReq => match vt a with Some t => tok2b t (vm a) | None => false end | _ => true end &&
  is_some (vf a) && is_some (vc a) && is_some (vtr a).

Lemma some_ok {A} (o : option A) : is_some o = true -> o <> None.
Proof. destruct o; [discriminate|discriminate]. Qed.

Theorem fullb2_ok a : fullb2 a = true -> vfull2 a.
Proof.
  unfold fullb2. rewrite !andb_true_iff. intros ((((M & T) & F) & Cn) & Tr).
  split; [exact (some_ok _ M)|split; [|split; [exact (some_ok _ F)|split; [exact (some_ok _ Cn)|exact (some_ok _ Tr)]]]].
  intros Q. rewrite Q in T. destruct (vt a) as [t|]; [|discriminate T]. exists t. split; [reflexivity|]. unfold tok2b in T. unfold tok2.
  destruct (tid t) as [x|]; [|discriminate T]. exists x. split; [reflexivity|]. destruct (tcls t); [left; reflexivity|discriminate T|].
  right. split; [reflexivity|]. destruct (vm a) as [m'|]; [|discriminate T]. apply andb_true_iff in T as [T1 T2]. apply bytes_eqb_eq in T1. subst m'. split; [reflexivity|].
  intros E. rewrite E in T2. vm_compute in T2. discriminate T2.
Qed.
