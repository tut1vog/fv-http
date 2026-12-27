(** The HTTP/1.1 server as a controller. It says when to read, what to
    write and when to stop, through a protocol switch and after it. The
    program only moves the octets and reads the clock. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HFClientConn HFServerConn RefServer RefStream RefLife RefTimed RefTrace RefConform.
Import ListNotations.

Inductive after := Back (e : ending) (x : bytes) (p : option request) | Leave | Echoing.
Inductive desk := Look (e : ending) (x : bytes) (p : option request) | Await (x : bytes) (p : option request) | Putting (w : bytes) (a : after) | Echo | Over.
Definition desk_open := Look EOpen [] None.
Inductive desk_order := DWrite (w : bytes) | DRead | DProceed | DStop.
Inductive desk_outcome := DWrote (n : nat) | DCame (y : bytes) | DGone (e : ending).

Definition settle a := match a with Back e x p => Look e x p | Leave => Over | Echoing => Echo end.
(** What follows an output, with the start of the new protocol. *)
Definition whole e x n (w : bytes) := match n with Handoff z => w ++ opening e x ++ z | _ => w end.
Definition then_ e n := match n with Again z h => Back e z h | Last => Leave | Handoff _ => Echoing end.
(** One reading of the clock is taken for each decision. *)
Definition desk_decide d k :=
  match k with
  | Look e x p =>
      match run_server d e x p with
      | Pull => Await x p
      | Disconnect => Over
      | Output w n => Putting (whole e x n w) (then_ e n) end
  | Putting [] a => settle a
  | _ => k end.
Definition desk_next k :=
  match k with Await _ _ | Echo => DRead | Look _ _ _ | Putting [] _ => DProceed | Putting w _ => DWrite w | Over => DStop end.
Definition desk_did k o :=
  match k,o with
  | Await x p, DCame y => Look EOpen (x ++ y) p
  | Await x p, DGone e => match e with EOpen => Over | _ => Look e x p end
  | Putting w a, DWrote n => Putting (skipn n w) a
  | Echo, DCame y => Putting y Echoing
  | _,_ => Over
  end.
(** For display only: how much of the current request's content is here. *)
Definition desk_shown k := match k with Await x _ => partial_q x | _ => None end.

(** ** Runs *)
Inductive desk_event := EvOut (b : bytes) | EvIn (b : bytes) | EvEnd (e : ending).
Definition out_of evs := concat (map (fun v => match v with EvOut b => b | _ => [] end) evs).
Definition in_of evs := concat (map (fun v => match v with EvIn b => b | _ => [] end) evs).
Inductive attends : list desk_event -> desk -> Prop :=
| A_open : attends [] desk_open
| A_decide t k d : attends t k -> attends t (desk_decide d k)
| A_wrote t k w n : attends t k -> desk_next k = DWrite w -> n <= length w -> attends (t ++ [EvOut (firstn n w)]) (desk_did k (DWrote n))
| A_came t k y : attends t k -> desk_next k = DRead -> attends (t ++ [EvIn y]) (desk_did k (DCame y))
| A_gone t k e : attends t k -> desk_next k = DRead -> e <> EOpen -> attends (t ++ [EvEnd e]) (desk_did k (DGone e)).

Definition switched d e x p w z (evs : list event) := Run clocked evs e x p /\ run_server d e x p = Output w (Handoff z).
Inductive stands (i o : bytes) : desk -> Prop :=
| S_look evs e x p : Run clocked evs e x p -> got evs = i -> put evs = o -> stands i o (Look e x p)
| S_await evs x p : Run clocked evs EOpen x p -> drive EOpen x p = Pull -> got evs = i -> put evs = o -> stands i o (Await x p)
| S_putting evs e x p d w n sent rest : Run clocked evs e x p -> run_server d e x p = Output w n -> got evs = i ->
    whole e x n w = sent ++ rest -> put evs ++ sent = o -> stands i o (Putting rest (then_ e n))
| S_echoing evs e x p d w z more sent rest : switched d e x p w z evs ->
    got evs ++ more = i -> more = sent ++ rest -> put evs ++ (w ++ opening e x ++ z) ++ sent = o -> stands i o (Putting rest Echoing)
| S_echo evs e x p d w z more : switched d e x p w z evs ->
    got evs ++ more = i -> put evs ++ (w ++ opening e x ++ z) ++ more = o -> stands i o Echo
| S_over k : k <> Over -> stands i o k -> stands i o Over.
Lemma out_snoc t v : out_of (t ++ [v]) = out_of t ++ match v with EvOut b => b | _ => [] end.
Proof. unfold out_of. rewrite map_app, concat_app. cbn. now rewrite app_nil_r. Qed.
Lemma in_snoc t v : in_of (t ++ [v]) = in_of t ++ match v with EvIn b => b | _ => [] end.
Proof. unfold in_of. rewrite map_app, concat_app. cbn. now rewrite app_nil_r. Qed.
Lemma got_put evs w : got (evs ++ [Put w]) = got evs /\ put (evs ++ [Put w]) = put evs ++ w.
Proof. rewrite got_app, put_app, got_one, put_one, app_nil_r. auto. Qed.

(** The controller runs exactly the server of [RefConform]: whenever it
    is about to decide, the octets so far are those of a [Run]. After a
    switch it returns every later octet once, in order. *)
Theorem desk_runs t k : attends t k -> stands (in_of t) (out_of t) k.
Proof.
  induction 1 as [|t k d _ IH|t k w n _ IH N L|t k y _ IH N|t k e _ IH N E].
  - eapply (S_look _ _ []); [constructor|reflexivity|reflexivity].
  - destruct IH as [evs e x p R G P|evs x p R D G P|evs e x p d' w n sent rest R D G W P|evs e x p d' w z more sent rest S G M P|evs e x p d' w z more S G P|k0 N0 IH0]; cbn [desk_decide].
    + pose proof (S_look _ _ _ _ _ _ R G P) as Z. destruct (run_server d e x p) as [|w n|] eqn:D.
      * pose proof (timed_end _ _ _ _ D). subst e. eapply S_await; eauto. now apply (pull_independent (timestamp d)).
      * eapply (S_putting _ _ _ _ _ _ _ _ _ []); [exact R|exact D|exact G|reflexivity|]. now rewrite app_nil_r.
      * eapply S_over; [|exact Z]; discriminate.
    + econstructor; eauto.
    + destruct rest as [|b rest]; [|eapply S_putting; eauto]. rewrite app_nil_r in W. destruct n as [z h| |z]; cbn [then_ settle whole] in *.
      * subst sent. destruct (got_put evs w) as [A B]. eapply (S_look _ _ (evs ++ [Put w])); [|congruence|congruence].
        eapply Go_put; [|exact R|exact D]. now exists d'.
      * eapply (S_over _ _ (Putting [] Leave)); [discriminate|]. refine (S_putting _ _ evs e x p d' w Last w [] R D G _ _); cbn [whole]; [now rewrite app_nil_r|congruence].
      * eapply (S_echo _ _ evs _ _ _ _ _ _ []); [split; [exact R|exact D]|rewrite app_nil_r; exact G|]. rewrite app_nil_r. congruence.
    + destruct rest as [|b rest]; [|eapply S_echoing; eauto]. rewrite app_nil_r in M. subst sent. eapply S_echo; eauto.
    + eapply S_echo; eauto.
    + eapply S_over; eauto.
  - rewrite in_snoc, out_snoc, app_nil_r. destruct IH as [evs e x p R G P|evs x p R D G P|evs e x p d' w' n' sent rest R D G W P|evs e x p d' w' z more sent rest S G M P|evs e x p d' w' z more S G P|k0 N0 IH0];
      cbn [desk_next] in N; try discriminate; (destruct rest as [|b rest]; [discriminate|]); injection N as <-; cbn [desk_did].
    + eapply S_putting; [exact R|exact D|exact G| |rewrite app_assoc; f_equal; exact P]. now rewrite <- app_assoc, firstn_skipn.
    + eapply S_echoing; [exact S|exact G| |rewrite <- P, <- !app_assoc; reflexivity]. now rewrite <- app_assoc, firstn_skipn.
  - rewrite in_snoc, out_snoc, app_nil_r. destruct IH as [evs e x p R G P|evs x p R D G P|evs e x p d' w' n' sent rest R D G W P|evs e x p d' w' z more sent rest S G M P|evs e x p d' w' z more S G P|k0 N0 IH0];
      cbn [desk_next] in N; try discriminate; try (destruct rest; discriminate); cbn [desk_did].
    + eapply (S_look _ _ (evs ++ [Got y])); [now apply Go_read|now rewrite got_app, got_one, G|now rewrite put_app, put_one, app_nil_r].
    + eapply (S_echoing _ _ evs _ _ _ _ _ _ (more ++ y) more y); [exact S|now rewrite app_assoc, G|reflexivity|exact P].
  - rewrite in_snoc, out_snoc, !app_nil_r. destruct IH as [evs e' x p R G P|evs x p R D G P|evs e' x p d' w' n' sent rest R D G W P|evs e' x p d' w' z more sent rest S G M P|evs e' x p d' w' z more S G P|k0 N0 IH0];
      cbn [desk_next] in N; try discriminate; try (destruct rest; discriminate); cbn [desk_did]; [|eapply S_over; [|eapply S_echo; eauto]; discriminate].
    assert (X : stands (in_of t) (out_of t) (Look e x p)).
    { eapply (S_look _ _ (evs ++ [Eof e])); [now apply Go_end|now rewrite got_app, got_one, app_nil_r|now rewrite put_app, put_one, app_nil_r]. }
    destruct e; [congruence|exact X|exact X].
Qed.
(** It never waits once the client has ended its side. *)
Corollary desk_waits t x p : attends t (Await x p) -> exists evs, Run clocked evs EOpen x p /\ drive EOpen x p = Pull /\ got evs = in_of t /\ put evs = out_of t.
Proof. intros A. apply desk_runs in A. inversion A; subst. eauto. Qed.
(** The final output is one [server_last] speaks of. *)
Corollary desk_last t rest : attends t (Putting rest Leave) -> exists evs e x p d w sent, Run clocked evs e x p /\
  run_server d e x p = Output w Last /\ got evs = in_of t /\ w = sent ++ rest /\ put evs ++ sent = out_of t.
Proof.
  intros A. apply desk_runs in A. remember (Putting rest Leave) as k eqn:K. destruct A as [| |evs e x p d w n sent r R D G W P| | |]; try discriminate.
  injection K as -> T. destruct n; try discriminate. cbn [whole] in W. exists evs,e,x,p,d,w,sent. auto.
Qed.

(** The same without the state: what a connection has read and written,
    also when it is over. *)
Inductive attended i o : Prop :=
| At_run evs e x p : Run clocked evs e x p -> got evs = i -> put evs = o -> attended i o
| At_output evs e x p d w n sent rest : Run clocked evs e x p -> run_server d e x p = Output w n -> got evs = i ->
    whole e x n w = sent ++ rest -> put evs ++ sent = o -> attended i o
| At_echo evs e x p d w z more sent rest : switched d e x p w z evs ->
    got evs ++ more = i -> more = sent ++ rest -> put evs ++ (w ++ opening e x ++ z) ++ sent = o -> attended i o.
Theorem desk_attended t k : attends t k -> attended (in_of t) (out_of t).
Proof.
  intros A. apply desk_runs in A. induction A.
  - eapply At_run; eauto.
  - eapply At_run; eauto.
  - eapply At_output; eauto.
  - eapply At_echo; eauto.
  - eapply (At_echo _ _ _ _ _ _ _ _ _ more more []); eauto. now rewrite app_nil_r.
  - assumption.
Qed.
