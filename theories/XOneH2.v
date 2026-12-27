(** * SD-II-T-II: HCC-X1 on HTTP/2 executions of HF (T23, T24, T26, T28, T31, T32, T39)

    The client side comes from HF's client-side audit of the execution
    [os] ([HFH2AuditSession]): the requests it wrote, the response
    instances it received on each stream (their delivery evidence is the
    stream they arrived on and their position on it: instance
    [16 s + 1 + n] is the [n]-th response instance on stream [s]), the
    key [att s] it attributes them to, and its lifecycle record of each
    stream from END_STREAM flags and its own resets.

    The server side is not in HF's HTTP/2 audit (it fixes the client).
    It is an explicit external input [srv] (T26): what the server read,
    what it wrote and for which stream, its lifecycle record, and its
    origin.  [faithful os ks] is the server record that corresponds to
    the execution over in-order delivery on one connection: it read the
    requests the client wrote, wrote on stream [s] the instances the
    client received on [s], and its lifecycle record is the one the
    frames carry.  The verdicts below are about a client side from HF
    and a server side given as input: a faithful one gives safe runs; a
    server record that differs gives a violation on the same client
    execution ([h2_server_changed]); the same records marked as mirrored
    give a gap ([h2_mirrored]), never a safe verdict. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Frames HFH2State HFH2AuditSession XOne XOneDec XOneView.
From FvHttp Require XH2 HFH2Examples HFH2AuditEx.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition indexed {A} (l : list A) : list (nat * A) := combine (seq 0 (length l)) l.

Definition reset (os : list observation) (s : nat) : bool :=
  existsb (fun o => match o with Control Local i Reset => Nat.eqb i s | _ => false end) os.
Definition ended (es : list event) : bool := existsb (fun e => match e with Head f _ | Chunk f _ => f end) es.
Definition stat (es : list event) (rs : bool) : st := if ended es then Ended else if rs then Aborted else Going.

Definition creq (os : list observation) (ks : list nat) : list (nat * nat * view1) :=
  flat_map (fun s => match h2req (XH2.sreq os s) with Some v => [(16 * s, s, v)] | None => [] end) ks.
Definition rw (os : list observation) (ks : list nat) : list (nat * nat * view1) :=
  flat_map (fun s => map (fun nv => (16 * s + 1 + fst nv, s, snd nv)) (indexed (h2rsp (XH2.srsp os s)))) ks.
Definition creads (att : nat -> nat) os ks : list (nat * option nat * view1) :=
  map (fun x => (att (wkey x), Some (wid x), snd x)) (rw os ks).
Definition ccq os ks : list (nat * st) := map (fun s => (s, stat (XH2.sreq os s) (reset os s))) ks.
Definition ccr os ks : list (nat * st) := map (fun s => (s, stat (XH2.srsp os s) (reset os s))) ks.

Record srv := Srv { sreads : list (nat * option nat * view1); swrites : list (nat * nat * view1); ssq : list (nat * st); ssr : list (nat * st); sorig : origin }.

Definition faithful os ks : srv := Srv (delivered (creq os ks)) (rw os ks) (ccq os ks) (ccr os ks) External.

Definition h2obs (att : nat -> nat) os ks (sv : srv) : @obs view1 :=
  Obs (Dir (creq os ks) (sreads sv)) (Dir (swrites sv) (creads att os ks)) (ccq os ks) (ccr os ks) (ssq sv) (ssr sv) FromHF (sorig sv).

Definition X1Safe := Safe vok1 vfull1 final1.
Definition X1Viol := Viol vok1 final1.
Definition X1Gap := Gap vok1 vfull1 final1.
Definition wfb1 := wfb final1.
Definition completeb1 := completeb final1 fullb1.

Theorem safe_faithful os ks : wfb1 (h2obs (fun k => k) os ks (faithful os ks)) = true ->
  completeb1 (h2obs (fun k => k) os ks (faithful os ks)) = true -> X1Safe (h2obs (fun k => k) os ks (faithful os ks)).
Proof.
  intros W C. apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); [exact W|exact C|reflexivity|reflexivity| |]; intros k E; exact E.
Qed.

(** ** Normal runs: safe *)
Theorem h2_inorder : X1Safe (h2obs (fun k => k) XH2.inorder [1; 3] (faithful XH2.inorder [1; 3])).
Proof. apply safe_faithful; vm_compute; reflexivity. Qed.

Theorem h2_reverse : X1Safe (h2obs (fun k => k) XH2.reverse [1; 3] (faithful XH2.reverse [1; 3])).
Proof. apply safe_faithful; vm_compute; reflexivity. Qed.

Theorem h2_same : X1Safe (h2obs (fun k => k) XH2.same_rev [1; 3] (faithful XH2.same_rev [1; 3])).
Proof. apply safe_faithful; vm_compute; reflexivity. Qed.

(** 103 then 200 on one stream: two instances, the interim one and the
    final one, each its own record. *)
Theorem h2_interim : X1Safe (h2obs (fun k => k) XH2.interim [1] (faithful XH2.interim [1])) /\
  map (fun x => (wid x, vrole (snd x))) (rw XH2.interim [1]) = [(17, QInterim); (18, QFinal)].
Proof. split; [apply safe_faithful; vm_compute; reflexivity|reflexivity]. Qed.

(** ** Attribution by order of completion *)
Definition swap13 (k : nat) : nat := if Nat.eqb k 1 then 3 else if Nat.eqb k 3 then 1 else k.

Lemma misattr_of att os ks sv x : swrites sv = rw os ks -> In x (rw os ks) -> att (wkey x) <> wkey x ->
  Misattr (rsp (h2obs att os ks sv)).
Proof.
  intros Ew I N. exists (att (wkey x)), (wid x), (snd x), (wid x), (wkey x), (snd x).
  split; [apply in_map_iff; exists x; split; [reflexivity|exact I]|]. cbn. rewrite Ew.
  split; [destruct x as [[i k] v]; exact I|split; [reflexivity|exact N]].
Qed.

Lemma viol_of att os ks sv x : wfb1 (h2obs att os ks sv) = true -> swrites sv = rw os ks -> In x (rw os ks) -> att (wkey x) <> wkey x ->
  X1Viol (h2obs att os ks sv).
Proof. intros W Ew I N. apply misattr_viol; [exact (wfb_ok _ _ W)|exact (misattr_of _ _ _ _ _ Ew I N)]. Qed.

(** The two responses of [XH2.reverse], attributed by order: a violation. *)
Theorem h2_order_proxy : X1Viol (h2obs swap13 XH2.reverse [1; 3] (faithful XH2.reverse [1; 3])).
Proof.
  apply (viol_of _ _ _ _ (nth 0 (rw XH2.reverse [1; 3]) (0, 0, V1 QReq None None None None None))); [vm_compute; reflexivity|reflexivity| |vm_compute; discriminate].
  apply nth_In. vm_compute. lia.
Qed.

(** F200 on HF: the same with the same content [hi] on both streams.
    HCC-X0 accepted it ([XRun.h2_same_proxy]); HCC-X1 sees the instance
    delivered on stream 3 given to stream 1. *)
Theorem h2_same_proxy : X1Viol (h2obs swap13 XH2.same_rev [1; 3] (faithful XH2.same_rev [1; 3])).
Proof.
  apply (viol_of _ _ _ _ (nth 0 (rw XH2.same_rev [1; 3]) (0, 0, V1 QReq None None None None None))); [vm_compute; reflexivity|reflexivity| |vm_compute; discriminate].
  apply nth_In. vm_compute. lia.
Qed.

(** ** Independent and mirrored server records (T26, T28) *)

(** The server says it wrote [yo] on stream 1, where the client received
    [hi]: a changed content, on the same client execution. *)
Definition recontent (c : bytes) (x : nat * nat * view1) : nat * nat * view1 :=
  if Nat.eqb (wkey x) 1 then (wid x, wkey x, V1 (vrole (snd x)) (vm (snd x)) (vt (snd x)) (vf (snd x)) (Some c) (vtr (snd x))) else x.

Definition changed_srv (os : list observation) ks : srv :=
  Srv (delivered (creq os ks)) (map (recontent (B "yo")) (rw os ks)) (ccq os ks) (ccr os ks) External.

Theorem h2_server_changed : X1Viol (h2obs (fun k => k) XH2.inorder [1; 3] (changed_srv XH2.inorder [1; 3])) /\
  Changed vok1 (rsp (h2obs (fun k => k) XH2.inorder [1; 3] (changed_srv XH2.inorder [1; 3]))).
Proof.
  set (x := nth 0 (rw XH2.inorder [1; 3]) (0, 0, V1 QReq None None None None None)).
  assert (I : In x (rw XH2.inorder [1; 3])) by (apply nth_In; vm_compute; lia).
  assert (C : Changed vok1 (rsp (h2obs (fun k => k) XH2.inorder [1; 3] (changed_srv XH2.inorder [1; 3])))).
  { exists (wkey x), (wid x), (snd x), (snd (recontent (B "yo") x)). split; [apply in_map_iff; exists x; split; [reflexivity|exact I]|].
    split; [unfold h2obs, changed_srv; cbn [rsp w swrites]; apply in_map_iff; exists x; split; [vm_compute; reflexivity|exact I]|].
    intros (_ & _ & _ & _ & E & _). specialize (E _ _ eq_refl eq_refl). vm_compute in E. discriminate E. }
  split; [apply changed_viol; [apply (wfb_ok final1); vm_compute; reflexivity|exact C]|exact C].
Qed.

Definition mirrored os ks : srv := Srv (delivered (creq os ks)) (rw os ks) (ccq os ks) (ccr os ks) Mirrored.

(** The faithful records marked as copied from the client: a gap. *)
Theorem h2_mirrored : X1Gap (h2obs (fun k => k) XH2.inorder [1; 3] (mirrored XH2.inorder [1; 3])).
Proof.
  assert (S : PrefixOK vok1 vfull1 final1 (h2obs (fun k => k) XH2.inorder [1; 3] (faithful XH2.inorder [1; 3]))).
  { destruct h2_inorder as (W & C & (E & _)). exact (conj W (conj C E)). }
  destruct S as (W & C & _). split; [exact W|split; [exact C|]].
  intros ((P & _) & _). destruct P as (_ & P). exact (P eq_refl).
Qed.

(** ** Lifecycle (T31, T32) *)

(** Early response, then the client resets the request stream: the
    request aborted on both sides, the response ended; safe. *)
Theorem h2_early : X1Safe (h2obs (fun k => k) XH2.early [1] (faithful XH2.early [1])) /\
  ccq XH2.early [1] = [(1, Aborted)] /\ ccr XH2.early [1] = [(1, Ended)].
Proof. split; [apply safe_faithful; vm_compute; reflexivity|split; reflexivity]. Qed.

(** The same without the reset: the request is still being sent.  Safe
    up to now, not a finished exchange. *)
Theorem h2_early_open : PrefixOK vok1 vfull1 final1 (h2obs (fun k => k) XH2.early_open [1] (faithful XH2.early_open [1])) /\
  X1Gap (h2obs (fun k => k) XH2.early_open [1] (faithful XH2.early_open [1])) /\ ~ X1Safe (h2obs (fun k => k) XH2.early_open [1] (faithful XH2.early_open [1])) /\
  ccq XH2.early_open [1] = [(1, Going)].
Proof.
  assert (P : PrefixOK vok1 vfull1 final1 (h2obs (fun k => k) XH2.early_open [1] (faithful XH2.early_open [1]))).
  { apply (prefix_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); [vm_compute; reflexivity|vm_compute; reflexivity|reflexivity|reflexivity| |]; intros k E; exact E. }
  destruct (prefix_not_safe vok1 vfull1 final1 _ 1 P (or_introl eq_refl) (or_introl eq_refl)) as (G & N).
  split; [exact P|split; [exact G|split; [exact N|reflexivity]]].
Qed.

(** HCC-X0 gave the two one observation ([XRun.x0_lifecycle_gap]);
    HCC-X1's observations differ in the client's lifecycle record. *)
Theorem lifecycle_apart : h2obs (fun k => k) XH2.early [1] (faithful XH2.early [1]) <> h2obs (fun k => k) XH2.early_open [1] (faithful XH2.early_open [1]).
Proof. intros E. apply (f_equal cq) in E. vm_compute in E. discriminate E. Qed.

(** A cancelled request (HF's [HFH2AuditEx.cancelled_request]): the
    request ended, the response aborted; safe with the record, a gap
    without the client's record of the response direction. *)
Definition cancel_os := [HFH2AuditEx.outbound; Control Local 3 Reset].

Theorem h2_cancel : X1Safe (h2obs (fun k => k) cancel_os [3] (faithful cancel_os [3])) /\ ccr cancel_os [3] = [(3, Aborted)].
Proof. split; [apply safe_faithful; vm_compute; reflexivity|reflexivity]. Qed.

Definition no_cr (o : @obs view1) : @obs view1 := Obs (rqs o) (rsp o) (cq o) [] (sq o) (sr o) (pc o) (ps o).

Theorem h2_cancel_unrecorded : X1Gap (no_cr (h2obs (fun k => k) cancel_os [3] (faithful cancel_os [3]))).
Proof.
  destruct h2_cancel as ((W & C & _) & _). split; [|split].
  - apply (wfb_ok final1). vm_compute. reflexivity.
  - intros X. apply C. destruct X as [X|[X|[X|X]]]; [left; exact X|right; left; exact X|right; right; left; exact X|].
    destruct X as (k & s & R & _). discriminate R.
  - intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (_ & F & _). destruct (F 3 (or_introl eq_refl)) as (s & L & _). discriminate L.
Qed.
