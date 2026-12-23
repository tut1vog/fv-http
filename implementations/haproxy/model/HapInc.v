(** * IV122, IV123: the header section read in several calls

    [HapState.HStage] has one header call: it reads the buffer from the
    start and gives a result.  HAProxy's function is called again when a
    call ran out of input, and it does not start afresh: it goes on from
    what the last call saved, with a buffer the last call may have written
    to.  This file describes that, in HAProxy's own terms, and says what it
    has in common with the one-call stage.

    What is told apart (IV123):
    - the octets received so far ([ip_hist]), which no call changes;
    - what the input buffer holds now ([ip_buf]): of the same length, but a
      call may have rewritten octets it has passed;
    - what is saved between two calls ([ip_sv]): the parser's state, the
      position, and whatever else a later parse depends on ([sv_keep]);
    - what the stream is given: nothing before a call finishes ([InDone]),
      and then what that call read from the buffer.

    The function is a parameter ([istages]), as the stages of [HapState]
    are.  [IncOk] says what is used of it; the essential point is
    [ic_done]: a call that finishes gives the result of a whole parse
    ([is_parse]) of the buffer as it is now.  That a resumed call gives
    what one call on the octets received would have given is not asked for:
    a run can finish on a buffer that is not the input ([Quiet] says when
    it is), and a refusal can come later than in one call ([Prompt] is the
    property that fails; [Catchup] the one that is left).

    What this gives for the runs of [HapState] is HapIncObs.v. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapState.
Import ListNotations.

(** ** The state between two calls *)
Section INC.
Variable K : Type.          (* what a parse that starts over depends on besides the buffer *)

Record isave := ISave {
  sv_st : nat;              (* h1m->state, a header state *)
  sv_next : nat;            (* h1m->next *)
  sv_keep : K
}.

Inductive incret :=
| InWait (s : isave) (b : octs)                      (* 0; what is saved, and the buffer afterwards *)
| InErr (k pos : nat)                                (* negative: final *)
| InDone (n : nat) (st : hmst) (fl len : N) (l : hline) (hs : list hfield) (b : octs).

Record istages := IStages {
  is_first : isave;                                  (* before the first call *)
  is_call : isave -> octs -> incret -> Prop;         (* one call *)
  is_parse : K -> octs -> headret -> octs -> Prop;   (* a whole parse, and the buffer afterwards *)
  is_tlr : octs -> tlrret -> Prop;
  is_inv : isave -> octs -> Prop                     (* what holds between two calls *)
}.

(** The one-call stage of the existing semantics, for a given [k]. *)
Definition whole (C : istages) (k : K) : hstages := HStages (fun x r => exists b, is_parse C k x r b) (is_tlr C).

Record IncOk (Kok : K -> Prop) (C : istages) : Prop := {
  ic_whole : forall k, Kok k -> StagesOk (whole C k);
  ic_buf : forall k x n st fl len l hs b, Kok k -> is_parse C k x (HrDone n st fl len l hs) b ->
    length b = length x /\ skipn n b = skipn n x;
  ic_first : forall b, is_inv C (is_first C) b;
  ic_recv : forall s b d, is_inv C s b -> is_inv C s (b ++ d);
  ic_wait : forall s b s' b', is_inv C s b -> is_call C s b (InWait s' b') ->
    is_inv C s' b' /\ length b' = length b /\ sv_next s' = length b;
  ic_done : forall s b n st fl len l hs b', is_inv C s b -> is_call C s b (InDone n st fl len l hs b') ->
    exists k, Kok k /\ is_parse C k b (HrDone n st fl len l hs) b'
}.

(** ** Runs *)
Record ipoint := IPoint { ip_hist : octs; ip_buf : octs; ip_sv : isave }.

(** The points between two calls: a request begins, octets arrive, a call
    waits. *)
Inductive IncRun (C : istages) : ipoint -> Prop :=
| IBegin b : IncRun C (IPoint b b (is_first C))
| IRecv h b s d : IncRun C (IPoint h b s) -> IncRun C (IPoint (h ++ d) (b ++ d) s)
| IWait h b s s' b' : IncRun C (IPoint h b s) -> is_call C s b (InWait s' b') -> IncRun C (IPoint h b' s').

Section OK.
Variables (Kok : K -> Prop) (C : istages).
Hypothesis OK : IncOk Kok C.

(** Between two calls: the buffer is as long as the input, equal to it from
    the saved position on, and that position is in it. *)
Theorem inc_account p : IncRun C p -> is_inv C (ip_sv p) (ip_buf p) /\ length (ip_buf p) = length (ip_hist p) /\
  (sv_next (ip_sv p) <= length (ip_hist p) \/ ip_buf p = ip_hist p) /\
  skipn (sv_next (ip_sv p)) (ip_buf p) = skipn (sv_next (ip_sv p)) (ip_hist p).
Proof.
  induction 1 as [b|h b s d _ IH|h b s s' b' _ IH Hc]; cbn [ip_sv ip_buf ip_hist] in *.
  - split; [exact (ic_first _ _ OK b)|]. auto.
  - destruct IH as (I & L & P & E). split; [exact (ic_recv _ _ OK _ _ d I)|]. split; [rewrite !length_app; lia|].
    split; [destruct P as [P| ->]; [left; rewrite length_app; lia|right; reflexivity]|]. rewrite !skipn_app, E, L. reflexivity.
  - destruct IH as (I & L & _). destruct (ic_wait _ _ OK _ _ _ _ I Hc) as (I' & L' & P'). split; [exact I'|].
    split; [lia|]. split; [left; lia|]. rewrite P', L, !skipn_all2; [reflexivity|lia..].
Qed.

(** The octets after the header section are those received, when the
    section ends at or after the saved position. *)
Theorem inc_rest h b s n : IncRun C (IPoint h b s) -> sv_next s <= n -> skipn n b = skipn n h.
Proof.
  intros R Hn. destruct (inc_account _ R) as (_ & _ & _ & E). cbn [ip_sv ip_buf ip_hist] in E.
  replace n with ((n - sv_next s) + sv_next s) by lia. rewrite <- !skipn_skipn, E. reflexivity.
Qed.

(** ** Runs in which nothing was rewritten *)

(** The stage of [HapState] that is the first call. *)
Definition whole0 : hstages := whole C (sv_keep (is_first C)).

(** [Kq]: what is saved does not change a parse that starts over. *)
Variable Kq : K -> Prop.
Record QuietOk : Prop := {
  qk_k0 : Kok (sv_keep (is_first C));
  qk_first : Kq (sv_keep (is_first C));
  qk_done : forall s b n st fl len l hs b', is_inv C s b -> Kq (sv_keep s) -> is_call C s b (InDone n st fl len l hs b') ->
    is_parse C (sv_keep (is_first C)) b (HrDone n st fl len l hs) b'
}.

(** The runs whose waiting calls left the buffer as it was and saved
    nothing that a later parse depends on. *)
Inductive Quiet : octs -> isave -> Prop :=
| QBegin b : Quiet b (is_first C)
| QRecv h s d : Quiet h s -> Quiet (h ++ d) s
| QWait h s s' : Quiet h s -> is_call C s h (InWait s' h) -> Kq (sv_keep s') -> Quiet h s'.

Lemma quiet_run h s : Quiet h s -> IncRun C (IPoint h h s).
Proof. induction 1; [constructor|constructor; assumption|econstructor; eassumption]. Qed.

Hypothesis QOK : QuietOk.
Lemma quiet_keep h s : Quiet h s -> Kq (sv_keep s).
Proof. induction 1; [exact (qk_first QOK)|assumption|assumption]. Qed.

(** A quiet run that finishes gives what one call on all the octets gives:
    the existing semantics, on the input itself. *)
Theorem quiet_done h s n st fl len l hs b' : Quiet h s -> is_call C s h (InDone n st fl len l hs b') ->
  st_head whole0 h (HrDone n st fl len l hs).
Proof.
  intros Q Hc. destruct (inc_account _ (quiet_run _ _ Q)) as (I & _). cbn [ip_sv ip_buf] in I.
  exists b'. exact (qk_done QOK _ _ _ _ _ _ _ _ _ I (quiet_keep _ _ Q) Hc).
Qed.

(** ** What a resumed call may still do differently *)

(** It finishes whenever one call on the same octets finishes: it does not
    wait for more, and does not refuse. *)
Definition Catchup : Prop := forall h s n st fl len l hs, Quiet h s -> st_head whole0 h (HrDone n st fl len l hs) ->
  exists b', is_call C s h (InDone n st fl len l hs b').
(** It refuses whenever one call would refuse.  This one does not hold for
    HAProxy's label machine: see [MachIncWit.delayed]. *)
Definition Prompt : Prop := forall h s k p, Quiet h s -> st_head whole0 h (HrErr k p) -> exists k' p', is_call C s h (InErr k' p').

(** With [Catchup], waiting means that one call on the octets received so
    far would not have finished either. *)
Theorem wait_not_done h s s' b' n st fl len l hs : Catchup ->
  (forall r r', is_call C s h r -> is_call C s h r' -> r = r') ->
  Quiet h s -> is_call C s h (InWait s' b') -> ~ st_head whole0 h (HrDone n st fl len l hs).
Proof. intros Cu Fu Q Hw Hd. destruct (Cu _ _ _ _ _ _ _ _ Q Hd) as (b & Hc). discriminate (Fu _ _ Hw Hc). Qed.
End OK.
End INC.
