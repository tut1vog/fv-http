(** * SD-II-T-II: HCC-X1 on HTTP/2 executions of HF (T23, T24, T26, T28, T31, T32, T39; F213, F214, F217)

    The client side comes from HF's client-side audit of the execution
    [os] ([HFH2AuditSession]): the requests it wrote (instance [(s, 0)]
    on request stream [s]), the response instances it received (instance
    [(s, n)]: the [n]-th response instance on stream [s], F213), the
    exchange it gives each to, and its lifecycle record of each stream
    from END_STREAM flags and its own resets.  The client's records are
    complete only when the streams [ks] cover every stream the audit has
    a frame on ([covers], F221): the records are computed for [ks] alone,
    so a stream left out would vanish from them.  The flags [wc] of the
    request direction and [rc] of the response direction are [covers os
    ks], computed; for the runs of [XH2.keys_of_runs] the streams [1; 3]
    are the ones with a request and a response.

    The server side is not in HF's HTTP/2 audit (it fixes the client).
    It is an explicit input [srv] (T26) that can vary independently of
    the client: what the server read, what it wrote and for which
    stream, its lifecycle record, whether each of its records is
    complete, and its origin.

    F214: [ideal os ks] is not evidence.  It is the server record built
    under a completion assumption: in-order delivery on one connection,
    so that the server read the requests the client wrote and wrote on
    stream [s] the instances the client received on [s].  It is labelled
    [Ideal]; the safe verdicts on it ([h2_inorder] and the others) are
    safe under that assumption, never [SafeHF] ([ideal_not_safehf]).
    The label alone decides between a safe verdict and a gap on the same
    records ([label_decides]): no label is proof of independence.  A
    server record from elsewhere, labelled [External], stands for
    evidence that HS, IV or another correspondence proof must supply:

    - E1: its reads are the request messages the server's HTTP/2 layer
      delivered, each with the stream it came on ([(s, 0)]);
    - E2: its writes are the response messages it framed, with stream and
      ordinal ([(s, n)]), for the exchange of that stream;
    - E3: its completeness flags are justified (every stream it read or
      wrote is listed; for example by the connection's closure);
    - E4: its lifecycle record follows its own END_STREAM and RST_STREAM
      frames;
    - E5: it is obtained from the server's execution, not from the
      client's records.

    None of E1-E5 is proved here. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Frames HFH2State HFH2AuditSession XOne XOneDec XOneView.
From FvHttp Require XH2 HFH2Examples HFH2AuditEx.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition reset (os : list observation) (s : nat) : bool :=
  existsb (fun o => match o with Control Local i Reset => Nat.eqb i s | _ => false end) os.
Definition ended (es : list event) : bool := existsb (fun e => match e with Head f _ | Chunk f _ => f end) es.
Definition stat (es : list event) (rs : bool) : st := if ended es then Ended else if rs then Aborted else Going.

Definition creq (os : list observation) (ks : list nat) : list (@wrec view1) :=
  flat_map (fun s => match h2req (XH2.sreq os s) with Some v => [Wr (s, 0) (Some s) v] | None => [] end) ks.
Definition rinsts (os : list observation) (s : nat) : list (@wrec view1) :=
  map (fun nv => Wr (s, fst nv) (Some s) (snd nv)) (indexed (h2rsp (XH2.srsp os s))).
Definition rw (os : list observation) (ks : list nat) : list (@wrec view1) := flat_map (rinsts os) ks.
Definition creads (att : option nat -> option nat) os ks : list (@rrec view1) :=
  map (fun p => Rd (fst p) (att (wk (snd p))) (Some (wi (snd p))) (wv (snd p))) (indexed (rw os ks)).
Definition ccq os ks : list (nat * st) := map (fun s => (s, stat (XH2.sreq os s) (reset os s))) ks.
Definition ccr os ks : list (nat * st) := map (fun s => (s, stat (XH2.srsp os s) (reset os s))) ks.

(** The streams of the client's audit: every stream with a frame. *)
Definition astreams (os : list observation) : list nat :=
  filter (fun i => negb (Nat.eqb i 0)) (map fst (half Local os ++ half Remote os)).
Definition covers (os : list observation) (ks : list nat) : bool := forallb (fun i => existsb (Nat.eqb i) ks) (astreams os).

Record srv := Srv { sreads : list (@rrec view1); swrites : list (@wrec view1); ssq : list (nat * st); ssr : list (nat * st);
  swc : bool; src : bool; sorig : origin }.

Definition ideal os ks : srv := Srv (delivered (creq os ks)) (rw os ks) (ccq os ks) (ccr os ks) true true Ideal.

Definition h2obs (att : option nat -> option nat) os ks (sv : srv) : @obs view1 :=
  Obs (Dir (creq os ks) (sreads sv) (covers os ks) (src sv)) (Dir (swrites sv) (creads att os ks) (swc sv) (covers os ks))
    (ccq os ks) (ccr os ks) (ssq sv) (ssr sv) FromHF (sorig sv).

Definition X1Safe := Safe vok1 vfull1 final1.
Definition X1Viol := Viol vok1 final1.
Definition X1Gap := Gap vok1 vfull1 final1.
Definition X1Prefix := PrefixOK vok1 vfull1 final1.
Definition completeb1 := completeb final1 fullb1.
Definition aid (k : option nat) := k.

(** ** F213: instance identities *)

(** The instance [(s, n)] is the [n]-th response instance on stream [s]:
    it depends on that stream's messages alone, so interim responses on
    one stream do not move the identities on another. *)
Lemma rw_id os ks y : In y (rw os ks) ->
  exists s, In s ks /\ wk y = Some s /\ fst (wi y) = s /\ nth_error (h2rsp (XH2.srsp os s)) (snd (wi y)) = Some (wv y).
Proof.
  unfold rw. intros I. apply in_flat_map in I as (s & S & I). unfold rinsts in I. apply in_map_iff in I as ([n v] & <- & I).
  exists s. cbn. split; [exact S|split; [reflexivity|split; [reflexivity|exact (indexed_nth _ _ _ I)]]].
Qed.

Lemma rinsts_nodup os s : NoDup (map wi (rinsts os s)).
Proof.
  unfold rinsts, indexed. rewrite map_map. cbn. generalize 0 as b. generalize (h2rsp (XH2.srsp os s)) as l. intros l.
  induction l as [|v l IH]; intros b; cbn; constructor; [|apply IH].
  intros I. apply in_map_iff in I as ([n u] & E & I). cbn in E. injection E as E. apply combine_seq_nth in I as (L & _). lia.
Qed.

(** Different streams or positions never share an identity: no bound on
    the number of instances on a stream. *)
Theorem rw_nodup os ks : NoDup ks -> NoDup (map wi (rw os ks)).
Proof.
  induction ks as [|s ks IH]; [constructor|]. intros D. inversion D as [|a l N D']; subst.
  unfold rw. cbn. rewrite map_app. apply NoDup_app; [apply rinsts_nodup|exact (IH D')|].
  intros i A B. apply in_map_iff in A as (y & <- & A). apply in_map_iff in B as (z & E & B).
  unfold rinsts in A. apply in_map_iff in A as ([n v] & <- & _). destruct (rw_id os ks z B) as (s' & S' & _ & F & _).
  rewrite E in F. cbn in F. subst s'. exact (N S').
Qed.

(** ** Normal runs: safe under the completion assumption *)
Ltac h2safe := apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity.

Theorem h2_inorder : X1Safe (h2obs aid XH2.inorder [1; 3] (ideal XH2.inorder [1; 3])).
Proof. h2safe. Qed.

Theorem h2_reverse : X1Safe (h2obs aid XH2.reverse [1; 3] (ideal XH2.reverse [1; 3])).
Proof. h2safe. Qed.

Theorem h2_same : X1Safe (h2obs aid XH2.same_rev [1; 3] (ideal XH2.same_rev [1; 3])).
Proof. h2safe. Qed.

(** 103 then 200 on one stream: two instances, [(1, 0)] interim and
    [(1, 1)] final. *)
Theorem h2_interim : X1Safe (h2obs aid XH2.interim [1] (ideal XH2.interim [1])) /\
  map (fun y => (wi y, vrole (wv y))) (rw XH2.interim [1]) = [((1, 0), QInterim); ((1, 1), QFinal)].
Proof. split; [h2safe|reflexivity]. Qed.

Theorem ideal_not_safehf os ks att : ~ SafeHF vok1 vfull1 final1 (h2obs att os ks (ideal os ks)).
Proof. apply nonhf_not_safehf. right. discriminate. Qed.

(** ** Attribution by order of completion

    [swap13] is a hypothetical client attribution, not HF's client: the
    observations below are built from an HF execution with the client's
    attribution replaced, not executions found to be reachable (F219). *)
Definition swap13 (k : nat) : nat := if Nat.eqb k 1 then 3 else if Nat.eqb k 3 then 1 else k.

Lemma viol_of att os ks sv n y : wfb (h2obs att os ks sv) = true -> swrites sv = rw os ks -> In (n, y) (indexed (rw os ks)) -> att (wk y) <> wk y ->
  X1Viol (h2obs att os ks sv).
Proof.
  intros W Ew I N. apply misattr_viol; [exact (wfb_ok _ W)|]. exists (Rd n (att (wk y)) (Some (wi y)) (wv y)), y.
  split; [apply in_map_iff; exists (n, y); auto|]. cbn. rewrite Ew. split; [exact (indexed_in _ _ _ I)|auto].
Qed.

Theorem h2_order_proxy : X1Viol (h2obs (option_map swap13) XH2.reverse [1; 3] (ideal XH2.reverse [1; 3])).
Proof.
  apply (viol_of _ _ _ _ 0 (Wr (1, 0) (Some 1) (nth 0 (h2rsp (XH2.srsp XH2.reverse 1)) (V1 QReq None None None None None))));
    [vm_compute; reflexivity|reflexivity|vm_compute; auto|discriminate].
Qed.

(** F200 on HF: the same with the same content [hi] on both streams.
    HCC-X0 accepted it ([XRun.h2_same_proxy]); HCC-X1 sees the instance
    delivered on stream 1 given to stream 3. *)
Theorem h2_same_proxy : X1Viol (h2obs (option_map swap13) XH2.same_rev [1; 3] (ideal XH2.same_rev [1; 3])).
Proof.
  apply (viol_of _ _ _ _ 0 (Wr (1, 0) (Some 1) (nth 0 (h2rsp (XH2.srsp XH2.same_rev 1)) (V1 QReq None None None None None))));
    [vm_compute; reflexivity|reflexivity|vm_compute; auto|discriminate].
Qed.

(** ** Server records that vary (T26, T28, F214) *)

(** A server record that says it wrote [yo] on stream 1, where the client
    received [hi]: a changed content, on the same client execution. *)
Definition recontent (c : bytes) (y : @wrec view1) : @wrec view1 :=
  if (match wk y with Some 1 => true | _ => false end) then Wr (wi y) (wk y) (V1 (vrole (wv y)) (vm (wv y)) (vt (wv y)) (vf (wv y)) (Some c) (vtr (wv y))) else y.

Definition changed_srv (os : list observation) ks : srv :=
  Srv (delivered (creq os ks)) (map (recontent (B "yo")) (rw os ks)) (ccq os ks) (ccr os ks) true true External.

Theorem h2_server_changed : X1Viol (h2obs aid XH2.inorder [1; 3] (changed_srv XH2.inorder [1; 3])) /\
  Changed vok1 (rsp (h2obs aid XH2.inorder [1; 3] (changed_srv XH2.inorder [1; 3]))).
Proof.
  set (y := nth 0 (rw XH2.inorder [1; 3]) (Wr (0, 0) None (V1 QReq None None None None None))).
  assert (C : Changed vok1 (rsp (h2obs aid XH2.inorder [1; 3] (changed_srv XH2.inorder [1; 3])))).
  { exists (Rd 0 (wk y) (Some (wi y)) (wv y)), (recontent (B "yo") y). split; [vm_compute; auto|].
    split; [unfold h2obs, changed_srv; cbn [rsp w swrites]; apply in_map; apply nth_In; vm_compute; lia|].
    split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]].
    intros (_ & _ & _ & _ & E & _). specialize (E _ _ eq_refl eq_refl). vm_compute in E. discriminate E. }
  split; [apply changed_viol; [apply wfb_ok; vm_compute; reflexivity|exact C]|exact C].
Qed.

Definition relabel (o : origin) (sv : srv) : srv := Srv (sreads sv) (swrites sv) (ssq sv) (ssr sv) (swc sv) (src sv) o.

(** The same records, two labels, two verdicts: the label alone decides
    (F214).  Safe on [Ideal] is safe under the completion assumption. *)
Theorem label_decides :
  X1Safe (h2obs aid XH2.inorder [1; 3] (ideal XH2.inorder [1; 3])) /\
  X1Gap (h2obs aid XH2.inorder [1; 3] (relabel Mirrored (ideal XH2.inorder [1; 3]))) /\
  X1Safe (h2obs aid XH2.inorder [1; 3] (relabel External (ideal XH2.inorder [1; 3]))).
Proof.
  split; [exact h2_inorder|split; [|h2safe]].
  destruct h2_inorder as (W & C & _). split; [exact W|split; [exact C|]].
  intros ((P & _) & _). destruct P as (_ & P). exact (P eq_refl).
Qed.

(** Streams left out of [ks]: the client's records are not known to be
    complete, and the observation is a gap, not safe (F221). *)
Theorem h2_partial_keys : covers XH2.inorder [1] = false /\ X1Gap (h2obs aid XH2.inorder [1] (ideal XH2.inorder [1])).
Proof.
  split; [reflexivity|]. split; [apply wfb_ok; vm_compute; reflexivity|split].
  - apply (noconf_delivered vok1 final1 vok1_refl); vm_compute; reflexivity.
  - intros ((_ & (W & _) & _) & _). discriminate W.
Qed.

(** ** Lifecycle (T31, T32, F217) *)

(** 2. Early response, then the client resets the request stream: the
    request aborted on both sides, the response ended; safe. *)
Theorem h2_early : X1Safe (h2obs aid XH2.early [1] (ideal XH2.early [1])) /\
  ccq XH2.early [1] = [(1, Aborted)] /\ ccr XH2.early [1] = [(1, Ended)].
Proof. split; [h2safe|split; reflexivity]. Qed.

Ltac h2prefix := apply (prefix_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity.

(** 3. The same without the reset: the request is still being sent.  Safe
    up to now, not a finished exchange. *)
Theorem h2_early_open : X1Prefix (h2obs aid XH2.early_open [1] (ideal XH2.early_open [1])) /\
  X1Gap (h2obs aid XH2.early_open [1] (ideal XH2.early_open [1])) /\ ~ X1Safe (h2obs aid XH2.early_open [1] (ideal XH2.early_open [1])) /\
  ccq XH2.early_open [1] = [(1, Going)].
Proof.
  assert (P : X1Prefix (h2obs aid XH2.early_open [1] (ideal XH2.early_open [1]))) by h2prefix.
  destruct (prefix_not_safe vok1 vfull1 final1 _ 1 P (or_introl eq_refl) (or_introl eq_refl)) as (G & N).
  split; [exact P|split; [exact G|split; [exact N|reflexivity]]].
Qed.

(** HCC-X0 gave the two one observation ([XRun.x0_lifecycle_gap]);
    HCC-X1's observations differ in the client's lifecycle record. *)
Theorem lifecycle_apart : h2obs aid XH2.early [1] (ideal XH2.early [1]) <> h2obs aid XH2.early_open [1] (ideal XH2.early_open [1]).
Proof. intros E. apply (f_equal cq) in E. vm_compute in E. discriminate E. Qed.

(** 1. The client opened stream 1, its request not yet complete, and
    reset it; the server took no request.  With the server's read record
    complete, that it never took the request is a fact: the exchange was
    cancelled cleanly, safe (under the assumption of that record).
    Without it, a gap. *)
Definition cancel_unread_os := [XH2.qopen; Control Local 1 Reset].
Definition unread_srv (complete : bool) : srv := Srv [] [] [] [] true complete Ideal.

Theorem h2_cancel_unread : X1Safe (h2obs aid cancel_unread_os [1] (unread_srv true)) /\
  X1Gap (h2obs aid cancel_unread_os [1] (unread_srv false)) /\
  ccq cancel_unread_os [1] = [(1, Aborted)] /\ map wi (creq cancel_unread_os [1]) = [(1, 0)].
Proof.
  split; [|split; [|split; reflexivity]].
  - apply (safe_check vok1 vfull1 final1 fullb1 fullb1_ok); try (vm_compute; reflexivity); intros x X; destruct X.
  - split; [apply wfb_ok; vm_compute; reflexivity|split].
    + apply (noconf_run vok1 final1); try (vm_compute; reflexivity).
      * apply wfb_ok; vm_compute; reflexivity.
      * intros x y i X. destruct X.
      * intros x y i X. destruct X.
      * intros x X. destruct X.
      * intros x X. destruct X.
    + intros ((_ & (_ & R) & _) & _). discriminate R.
Qed.

(** 4. The client ended request stream 1; the server's record still has
    it being read.  The writer is ahead of the reader: consistent up to
    now, not finished. *)
Definition lag_srv os ks : srv := Srv (delivered (creq os ks)) (rw os ks) [(1, Going); (3, Ended)] (ccr os ks) true true Ideal.

Theorem h2_writer_ahead : X1Prefix (h2obs aid XH2.inorder [1; 3] (lag_srv XH2.inorder [1; 3])) /\
  X1Gap (h2obs aid XH2.inorder [1; 3] (lag_srv XH2.inorder [1; 3])) /\ lookup (ccq XH2.inorder [1; 3]) 1 = Some Ended.
Proof.
  assert (P : X1Prefix (h2obs aid XH2.inorder [1; 3] (lag_srv XH2.inorder [1; 3]))) by h2prefix.
  destruct (prefix_not_safe vok1 vfull1 final1 _ 1 P (or_introl eq_refl) (or_intror (or_intror (or_introl eq_refl)))) as (G & _).
  split; [exact P|split; [exact G|reflexivity]].
Qed.

(** A cancelled request (HF's [HFH2AuditEx.cancelled_request]): the
    request ended, the response aborted; safe with the record, a gap
    without the client's record of the response direction. *)
Definition cancel_os := [HFH2AuditEx.outbound; Control Local 3 Reset].

Theorem h2_cancel : X1Safe (h2obs aid cancel_os [3] (ideal cancel_os [3])) /\ ccr cancel_os [3] = [(3, Aborted)].
Proof. split; [h2safe|reflexivity]. Qed.

Definition no_cr (o : @obs view1) : @obs view1 := Obs (rqs o) (rsp o) (cq o) [] (sq o) (sr o) (pc o) (ps o).

Theorem h2_cancel_unrecorded : X1Gap (no_cr (h2obs aid cancel_os [3] (ideal cancel_os [3]))).
Proof.
  destruct h2_cancel as ((W & C & _) & _). split; [|split].
  - apply wfb_ok. vm_compute. reflexivity.
  - intros X. apply C. destruct X as [X|[X|[X|[X|[X|X]]]]]; [left; exact X|right; left; exact X|right; right; left; exact X|right; right; right; left; exact X|right; right; right; right; left; exact X|].
    destruct X as (k & s & R & _). discriminate R.
  - intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (_ & F & _). destruct (F 3 (or_introl eq_refl)) as (s & L & _). discriminate L.
Qed.
