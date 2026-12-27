(** * SD-II-T-II, T24, F215, F216: abstract matrices on HCC-X1

    Requests on exchanges 1 and 3 (instances [(1, 0)] and [(3, 0)]),
    responses written as instances [(3, 0)] (for exchange 3) and [(1, 0)]
    (for exchange 1), stream 3 first; all exchanges over on both sides.
    Views are optional numbers as in [XStream]; every view is a final
    response.

    T24, the review's minimal matrix:

    | behaviour                                          | HCC-X1 | theorem      |
    | different contents, correct attribution            | Safe   | [m_diff_ok]  |
    | different contents, wrong attribution              | Viol   | [m_diff_bad] |
    | same contents, correct attribution                 | Safe   | [m_same_ok]  |
    | same contents, wrong attribution, delivery evident | Viol   | [m_same_bad] |
    | same contents, no delivery evidence                | Gap    | [m_same_nosrc] |
    | same instance, content changed                     | Viol, a change, not a misattribution | [m_changed] |
    | legal reverse completion (and in order)            | Safe   | [m_diff_ok], [m_inorder] |

    F215, records and their completeness:

    | take                                                       | HCC-X1 | theorem |
    | instance the complete writer record does not have          | Viol   | [f_unwritten] |
    | the same, writer record not known to be complete           | Gap    | [f_untraced] |
    | no delivery evidence, every instance of a complete record conflicts | Viol | [f_unmatched] |
    | no delivery evidence, a compatible instance exists         | Gap    | [m_same_nosrc] |
    | no delivery evidence, writer record not known to be complete | Gap  | [f_unmatched_open] |

    F216, duplicates and orphans:

    | observation                                                | HCC-X1 | theorem |
    | one take recorded twice                                    | Ill    | [f_dup_record] |
    | one instance taken at two positions                        | Viol   | [f_dup_take] |
    | two final responses taken for one exchange                 | Viol   | [f_extra_final] |
    | a matched response with no request at all                  | Viol   | [f_orphan] |
    | response for an exchange the server's complete read record lacks | Viol | [f_orphan_srv] |
    | the same, server read record not known to be complete      | Gap    | [f_orphan_srv_open] |
    | response taken for an exchange the client's complete write record lacks | Viol | [f_orphan_cli] |
    | the same, client write record not known to be complete     | Gap    | [f_orphan_cli_open] |
    | a connection-level response, written and taken as such     | Safe   | [f_conn] |
    | a connection-level response given to an exchange           | Viol   | [f_conn_misattr] |

    [x0_collapse]: the two histories of [XInst.x0_instance_gap] give one
    HCC-X0 observation and two HCC-X1 verdicts. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XStream XOne XOneDec.
From FvHttp Require XInst.
Import ListNotations.

Definition fin (_ : option nat) : bool := true.
Definition ends : list (nat * st) := [(1, Ended); (3, Ended)].

Definition qw : list (@wrec (option nat)) := [Wr (1, 0) (Some 1) q1; Wr (3, 0) (Some 3) q3].

Definition o1 (w : list (@wrec (option nat))) (rr : list (@rrec (option nat))) (wcv : bool) : @obs (option nat) :=
  Obs (Dir qw (delivered qw) true true) (Dir w rr wcv true) ends ends ends ends FromHF FromHF.

Definition wd := [Wr (3, 0) (Some 3) r3; Wr (1, 0) (Some 1) r1].
Definition rsame := Some 30.
Definition ws := [Wr (3, 0) (Some 3) rsame; Wr (1, 0) (Some 1) rsame].

Definition fullb0 (v : option nat) : bool := match v with Some _ => true | None => false end.
Lemma fullb0_ok v : fullb0 v = true -> vfull v.
Proof. destruct v; cbn; [discriminate|discriminate 1]. Qed.

Definition X1Safe := Safe vok vfull fin.
Definition X1Viol := Viol vok fin.
Definition X1Gap := Gap vok vfull fin.

Ltac safe1 := apply (safe_run vok vfull fin fullb0 fullb0_ok vok_refl);
  vm_compute; reflexivity.

Theorem m_diff_ok : X1Safe (o1 wd (delivered wd) true).
Proof. safe1. Qed.

Theorem m_inorder : X1Safe (o1 (rev wd) (delivered (rev wd)) true).
Proof. safe1. Qed.

Lemma wf1 w rr wcv : wfb (o1 w rr wcv) = true -> WF (o1 w rr wcv).
Proof. apply wfb_ok. Qed.

Ltac rin R := cbn in R; repeat (destruct R as [R|R]; [subst|]); try contradiction.

Theorem m_diff_bad : X1Viol (o1 wd [Rd 0 (Some 1) (Some (3, 0)) r3; Rd 1 (Some 3) (Some (1, 0)) r1] true).
Proof.
  apply misattr_viol; [apply wf1; vm_compute; reflexivity|]. exists (Rd 0 (Some 1) (Some (3, 0)) r3), (Wr (3, 0) (Some 3) r3).
  cbn. repeat split; auto. discriminate.
Qed.

Theorem m_same_ok : X1Safe (o1 ws (delivered ws) true).
Proof. safe1. Qed.

(** Same contents, exchanged, with delivery evidence: a violation, by
    the instance alone. *)
Theorem m_same_bad : X1Viol (o1 ws [Rd 0 (Some 1) (Some (3, 0)) rsame; Rd 1 (Some 3) (Some (1, 0)) rsame] true).
Proof.
  apply misattr_viol; [apply wf1; vm_compute; reflexivity|]. exists (Rd 0 (Some 1) (Some (3, 0)) rsame), (Wr (3, 0) (Some 3) rsame).
  cbn. repeat split; auto. discriminate.
Qed.

(** No conflict, from the take-by-take facts and the computed ones. *)
Lemma noconf1 w rr wcv : wfb (o1 w rr wcv) = true -> onceb (Dir w rr wcv true) = true ->
  (forall x, In x rr -> Fine vok (Dir w rr wcv true) x) ->
  orphanb (o1 w rr wcv) = true -> finalsb fin (o1 w rr wcv) = true -> ~ Conflict vok fin (o1 w rr wcv).
Proof.
  intros W U F Or Fi. apply (noconf_run vok fin); [apply wfb_ok, W|apply delivered_once; vm_compute; repeat constructor; cbn; intuition discriminate|exact (onceb_ok _ U)| |exact F|exact Or|exact Fi|vm_compute; reflexivity|vm_compute; reflexivity].
  apply delivered_fine, vok_refl.
Qed.

(** Same contents, no evidence of which instance was delivered: a gap,
    neither safe nor a violation. *)
Theorem m_same_nosrc : X1Gap (o1 ws [Rd 0 (Some 1) None rsame; Rd 1 (Some 3) None rsame] true).
Proof.
  split; [apply wf1; vm_compute; reflexivity|split].
  - apply noconf1; [vm_compute; reflexivity|vm_compute; reflexivity| |vm_compute; reflexivity|vm_compute; reflexivity].
    intros x X. rin X; right; left; split; [reflexivity| |reflexivity|]; [exists (Wr (1, 0) (Some 1) rsame)|exists (Wr (3, 0) (Some 3) rsame)]; cbn; repeat split; auto; apply vok_refl.
  - intros (E & _). destruct E as (_ & _ & _ & _ & S & _). exact (S _ (or_introl eq_refl) eq_refl).
Qed.

(** The right instance for each exchange, the content of one changed: a
    violation that is a change, not a misattribution. *)
Definition rchg := [Rd 0 (Some 1) (Some (1, 0)) r3; Rd 1 (Some 3) (Some (3, 0)) r1].

Theorem m_changed : X1Viol (o1 wd rchg true) /\ Changed vok (rsp (o1 wd rchg true)) /\ ~ Misattr (rsp (o1 wd rchg true)).
Proof.
  assert (C : Changed vok (rsp (o1 wd rchg true))).
  { exists (Rd 0 (Some 1) (Some (1, 0)) r3), (Wr (1, 0) (Some 1) r1). cbn. repeat split; auto. intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E. }
  split; [apply changed_viol; [apply wf1; vm_compute; reflexivity|exact C]|split; [exact C|]].
  intros (x & y & X & Y & S & N). rin X; rin Y; cbn in S, N; try discriminate S; exact (N eq_refl).
Qed.

(** ** F215 *)
Definition runw := [Rd 0 (Some 3) (Some (3, 0)) r3; Rd 1 (Some 1) (Some (5, 0)) r1].

Theorem f_unwritten : X1Viol (o1 wd runw true).
Proof.
  split; [apply wf1; vm_compute; reflexivity|]. right. left. right. right. right. left.
  split; [reflexivity|]. exists (Rd 1 (Some 1) (Some (5, 0)) r1), (5, 0). cbn. split; [auto|split; [reflexivity|intuition discriminate]].
Qed.

Theorem f_untraced : X1Gap (o1 wd runw false).
Proof.
  apply (untraced_gap vok vfull fin _ (Rd 1 (Some 1) (Some (5, 0)) r1) (5, 0)).
  - apply wf1; vm_compute; reflexivity.
  - apply noconf1; [vm_compute; reflexivity|vm_compute; reflexivity| |vm_compute; reflexivity|vm_compute; reflexivity].
    intros x X. rin X.
    + left. exists (Wr (3, 0) (Some 3) r3). cbn. repeat split; auto. apply vok_refl.
    + right. right. split; [reflexivity|]. intros i E. cbn in E. injection E as <-. cbn. intuition discriminate.
  - cbn. auto.
  - reflexivity.
  - cbn. intuition discriminate.
Qed.

Definition runm := [Rd 0 (Some 3) (Some (3, 0)) r3; Rd 1 (Some 1) None r3].

Theorem f_unmatched : X1Viol (o1 wd runm true).
Proof.
  split; [apply wf1; vm_compute; reflexivity|]. right. left. right. right. right. right.
  split; [reflexivity|]. exists (Rd 1 (Some 1) None r3). cbn. split; [auto|split; [reflexivity|]].
  intros y Y K. rin Y; cbn in K; [discriminate K|]. intros E. specialize (E 21 23 eq_refl eq_refl). discriminate E.
Qed.

Theorem f_unmatched_open : X1Gap (o1 wd runm false).
Proof.
  split; [apply wf1; vm_compute; reflexivity|split].
  - apply noconf1; [vm_compute; reflexivity|vm_compute; reflexivity| |vm_compute; reflexivity|vm_compute; reflexivity].
    intros x X. rin X.
    + left. exists (Wr (3, 0) (Some 3) r3). cbn. repeat split; auto. apply vok_refl.
    + right. right. split; [reflexivity|]. intros i E. discriminate E.
  - intros ((_ & _ & (W & _) & _) & _). discriminate W.
Qed.

(** ** F216 *)

(** The same take twice: a record fault, not a communication fault. *)
Theorem f_dup_record : Ill (o1 wd [Rd 0 (Some 3) (Some (3, 0)) r3; Rd 0 (Some 3) (Some (3, 0)) r3; Rd 1 (Some 1) (Some (1, 0)) r1] true).
Proof.
  intros (_ & (_ & D) & _). cbn in D. inversion D as [|a l N _]; subst. apply N. left. reflexivity.
Qed.

(** One instance taken at positions 1 and 2. *)
Definition rdup := [Rd 0 (Some 3) (Some (3, 0)) r3; Rd 1 (Some 1) (Some (1, 0)) r1; Rd 2 (Some 1) (Some (1, 0)) r1].

Theorem f_dup_take : X1Viol (o1 wd rdup true) /\ Dup (rsp (o1 wd rdup true)).
Proof.
  assert (D : Dup (rsp (o1 wd rdup true))).
  { exists (Rd 1 (Some 1) (Some (1, 0)) r1), (Rd 2 (Some 1) (Some (1, 0)) r1), (1, 0). cbn. repeat split; auto. }
  split; [split; [apply wf1; vm_compute; reflexivity|right; left; right; right; left; exact D]|exact D].
Qed.

(** Two different instances, both final, both taken for exchange 1:
    each delivered as written, and still a violation. *)
Definition wx := wd ++ [Wr (1, 1) (Some 1) r1].

Theorem f_extra_final : X1Viol (o1 wx (delivered wx) true) /\ ~ DirConflict vok (rsp (o1 wx (delivered wx) true)).
Proof.
  split; [split; [apply wf1; vm_compute; reflexivity|]|apply delivered_noconf; [exact vok_refl|vm_compute; repeat constructor; cbn; intuition discriminate]].
  right. right. right. left. exists (Rd 1 (Some 1) (Some (1, 0)) r1), (Rd 2 (Some 1) (Some (1, 1)) r1), 1. cbn. repeat split; auto.
Qed.

(** The review's observation: no request on either side, no lifecycle
    record, one response written and taken as written. *)
Definition orphan_obs : @obs (option nat) :=
  Obs (Dir [] [] true true) (Dir [Wr (1, 0) (Some 1) r1] (delivered [Wr (1, 0) (Some 1) r1]) true true) [] [] [] [] FromHF FromHF.

Theorem f_orphan : X1Viol orphan_obs.
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|]. right. right. left. left. split; [reflexivity|]. exists 1. cbn. auto.
Qed.

(** F220.  Server side: the client opened exchange 1; the server's read
    record has no request; the server wrote a response for 1 and the
    client took it. *)
Definition rsp1 : list (@wrec (option nat)) := [Wr (1, 0) (Some 1) r1].
Definition orphan_srv (rcv : bool) : @obs (option nat) :=
  Obs (Dir [Wr (1, 0) (Some 1) q1] [] true rcv) (Dir rsp1 (delivered rsp1) true true) [(1, Ended)] [(1, Ended)] [] [] FromHF FromHF.

(** Client side: the server read a request for exchange 1 and answered
    it; the client's write record has no request for 1. *)
Definition orphan_cli (wcv : bool) : @obs (option nat) :=
  Obs (Dir [] [Rd 0 (Some 1) (Some (1, 0)) q1] wcv true) (Dir rsp1 (delivered rsp1) true true) [] [] [(1, Ended)] [(1, Ended)] FromHF FromHF.

Theorem f_orphan_srv : X1Viol (orphan_srv true).
Proof. split; [apply wfb_ok; vm_compute; reflexivity|]. right. right. left. left. split; [reflexivity|]. exists 1. cbn. auto. Qed.


Theorem f_orphan_srv_open : X1Gap (orphan_srv false).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|split].
  - apply (noconf_run vok fin); try (apply wfb_ok); try (apply onceb_ok); try (vm_compute; reflexivity).
    all: try (intros x X; destruct X; fail). all: apply delivered_fine, vok_refl.
  - intros ((_ & (_ & R) & _) & _). discriminate R.
Qed.

Theorem f_orphan_cli : X1Viol (orphan_cli true) /\ Orphan (orphan_cli true).
Proof.
  assert (O : Orphan (orphan_cli true)) by (right; split; [reflexivity|exists 1; cbn; auto]).
  split; [split; [apply wfb_ok; vm_compute; reflexivity|right; right; left; exact O]|exact O].
Qed.

Theorem f_orphan_cli_open : X1Gap (orphan_cli false).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|split].
  - apply (noconf_run vok fin); try (apply wfb_ok); try (apply onceb_ok); try (vm_compute; reflexivity).
    all: try (apply delivered_fine, vok_refl).
    intros x [<-|[]]; right; right; split; [reflexivity|]; intros i _ [].
  - intros ((_ & (W & _) & _) & _). discriminate W.
Qed.

(** A connection-level response: written for no exchange, taken for
    none.  Legal, alongside the two exchanges. *)
Definition wconn := wd ++ [Wr (0, 0) None r1].

Theorem f_conn : X1Safe (o1 wconn (delivered wconn) true).
Proof. safe1. Qed.

Theorem f_conn_misattr : X1Viol (o1 wconn (delivered wd ++ [Rd 2 (Some 1) (Some (0, 0)) r1]) true).
Proof.
  apply misattr_viol; [apply wf1; vm_compute; reflexivity|]. exists (Rd 2 (Some 1) (Some (0, 0)) r1), (Wr (0, 0) None r1).
  cbn. repeat split; [right; right; left; reflexivity|right; right; left; reflexivity|discriminate].
Qed.

(** ** HCC-X0 cannot tell them apart; HCC-X1 can *)
Definition key0 (k : option nat) : nat := match k with Some k => k | None => 0 end.

Definition drop1 (o : @obs (option nat)) : @XStream.xobs (option nat) :=
  let f (y : @wrec (option nat)) := (key0 (wk y), wv y) in
  let g (x : @rrec (option nat)) := (key0 (rk x), rv x) in
  XStream.XObs (map f (w (rqs o))) (map g (r (rqs o))) (map f (w (rsp o))) (map g (r (rsp o))) [].

Theorem x0_collapse :
  drop1 (o1 ws [Rd 0 (Some 1) (Some (3, 0)) rsame; Rd 1 (Some 3) (Some (1, 0)) rsame] true) = drop1 (o1 ws [Rd 0 (Some 1) (Some (1, 0)) rsame; Rd 1 (Some 3) (Some (3, 0)) rsame] true) /\
  X1Safe (o1 ws [Rd 0 (Some 1) (Some (1, 0)) rsame; Rd 1 (Some 3) (Some (3, 0)) rsame] true) /\
  X1Viol (o1 ws [Rd 0 (Some 1) (Some (3, 0)) rsame; Rd 1 (Some 3) (Some (1, 0)) rsame] true).
Proof.
  split; [reflexivity|split; [|exact m_same_bad]].
  apply (safe_check vok vfull fin fullb0 fullb0_ok);
    try (vm_compute; reflexivity).
  - intros x X. cbn [o1 rqs r] in X. apply delivered_in in X as (n & y & I & ->). left. exists y. cbn. split; [exact (indexed_in _ _ _ I)|]. repeat split; apply vok_refl.
  - intros x X. rin X; left; [exists (Wr (1, 0) (Some 1) rsame)|exists (Wr (3, 0) (Some 3) rsame)]; cbn; repeat split; auto; apply vok_refl.
Qed.
