(** * HF-X-III (file HFXFate): what is over for an intermediary, and what it
      has given up

    Two things are not the same.  What an ended connection makes
    impossible follows from the connection: [down_never], [up_never] carry
    [HFXEnds.Never] of one connection to every continuation of the
    intermediary's execution, whatever it does on the others.  What the
    intermediary has *given up* does not follow from the facts of the
    connections and the general rules of an intermediary (the states of a
    given program may show it): a request that
    it has in hand may be sent on over a new connection also when the
    client is gone ([HFXEndsEx.sent_after_all]).  So giving up is an act
    of its own, and has to be on record: [LLeave k], the request in hand
    [k] is not to be sent on; [LDrop k i], the response in hand [k] is not
    to be used, with the declaration that it is one to request [i].  Only
    [k] is bound to the execution; that the declaration is true is a
    property of its own ([HFXWhole.Faithful]).

    - [LRun]: executions with these acts.  Leaving them out gives an
      execution of [HFXProxy] ([l_erase]), and every one is got so
      ([l_lift]);
    - an act needs its object to be in hand ([leave_cause], [drop_cause]),
      and nothing else: neither that there is a reason for it nor that the
      intermediary keeps to it;
    - [Kept]: it does keep to it.  Then what is given up is never used
      after ([kept_leave], [kept_drop]).  This is a property of an
      execution; [HXRtAbort.not_kept] is on executions without it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops HFXOctets HFXEnds.
Import ListNotations.

Set Default Goal Selector "!".

(** ** From one connection to all *)
Section Bridge.
Variables (cu : ccfg) (su : scfg).
Theorem up_never (F : front) (G : program F) d0 t s c b (P : list xev -> Prop) : PRun G cu su d0 t s -> nth_error (p_up s) c = Some b -> Never cu su (up_ev c t) P ->
  forall t' s', PRun G cu su d0 (t ++ t') s' -> ~ P (up_ev c (t ++ t')).
Proof.
  intros R N H t' s' R'. destruct (records_kept F t t') as (_ & _ & _ & _ & _ & E). pose proof (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ N) as X. destruct (nth_error (p_up s') c) as [b'|] eqn:N'.
  - pose proof (proj1 (up_proj _ _ _ _ _ _ _ R') _ _ N') as X'. rewrite E in *. exact (H _ _ X').
  - apply nth_error_None in N'. pose proof (proj2 (up_proj _ _ _ _ _ _ _ R') _ N') as X'. rewrite X'. rewrite E in X'. apply app_eq_nil in X' as [X' _]. rewrite X' in *. exact (never_not_done _ _ _ _ _ X H).
Qed.
Theorem down_never cd sd G t s (P : list xev -> Prop) : PRun (F := h1_front cd sd) G cu su jfresh t s -> Never cd sd (down_ev t) P ->
  forall t' s', PRun (F := h1_front cd sd) G cu su jfresh (t ++ t') s' -> ~ P (down_ev (t ++ t')).
Proof.
  intros _ H t' s' R'. pose proof (h1_down _ _ _ _ _ _ _ R') as X. destruct (records_kept (h1_front cd sd) t t') as (_ & _ & _ & _ & E & _). rewrite E in *. exact (H _ _ X).
Qed.
End Bridge.

(** ** Giving up *)
Section Left.
Variable F : front.
Inductive lev := LDo (e : pev F) | LLeave (k : nat) | LDrop (k i : nat).
Definition done_of (e : lev) : list (pev F) := match e with LDo e => [e] | _ => [] end.
Definition does_ := flat_map done_of.
Definition leaves := flat_map (fun e => match e with LLeave k => [k] | _ => [] end).
Definition drops := flat_map (fun e => match e with LDrop k i => [(k, i)] | _ => [] end).
Variables (G : program F) (cu : ccfg) (su : scfg) (d0 : f_st F).
Inductive LRun : list lev -> pst F -> Prop :=
| LR_here : LRun [] (mkPst (F := F) d0 [])
| LR_do h s e s' : LRun h s -> PStep G cu su (does_ h) s e s' -> LRun (h ++ [LDo e]) s'
| LR_leave h s k : LRun h s -> k < length (holds (does_ h)) -> LRun (h ++ [LLeave k]) s
| LR_drop h s k i : LRun h s -> k < length (picks (does_ h)) -> LRun (h ++ [LDrop k i]) s.
Lemma does_app a b : does_ (a ++ b) = does_ a ++ does_ b. Proof. apply flat_map_app. Qed.
Theorem l_erase h s : LRun h s -> PRun G cu su d0 (does_ h) s.
Proof.
  induction 1 as [|h s e s' _ IH S|h s k _ IH _|h s k i _ IH _]; [apply PR_here|..]; rewrite does_app; cbn [does_ flat_map done_of app]; rewrite ?app_nil_r; [exact (PR_step _ _ _ _ _ _ _ _ _ IH S)|exact IH|exact IH].
Qed.
Theorem l_lift t s : PRun G cu su d0 t s -> LRun (map LDo t) s /\ does_ (map LDo t) = t.
Proof.
  assert (E : forall t, does_ (map LDo t) = t) by (induction t0 as [|e t0 IH]; [reflexivity|]; cbn; f_equal; exact IH).
  intros R. split; [|apply E]. induction R as [|t s e s' _ IH S]; [apply LR_here|]. rewrite map_app. apply (LR_do _ _ _ _ IH). rewrite E. exact S.
Qed.
Lemma l_prefix a b s : LRun (a ++ b) s -> exists s0, LRun a s0.
Proof.
  revert s. induction b as [|e b IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|h s0 e0 s1 R0 S E|h s0 k R0 L E|h s0 k i R0 L E]; [destruct (a ++ b); discriminate E|..];
    apply app_inj_tail in E as [-> _]; exact (IH _ R0).
Qed.
Theorem leave_cause h1 k h2 s : LRun (h1 ++ LLeave k :: h2) s -> exists x, nth_error (holds (does_ h1)) k = Some x.
Proof.
  intros R. change (LLeave k :: h2) with ([LLeave k] ++ h2) in R. rewrite app_assoc in R. destruct (l_prefix _ _ _ R) as (s0 & R0). inversion R0 as [E|h s1 e0 s2 _ _ E|h s1 k0 _ L E|h s1 k0 i _ _ E]; [destruct h1; discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E.
  injection E as ->. destruct (nth_error (holds _) k) as [x|] eqn:N; [eauto|]. apply nth_error_None in N. lia.
Qed.
Theorem drop_cause h1 k i h2 s : LRun (h1 ++ LDrop k i :: h2) s -> exists x, nth_error (picks (does_ h1)) k = Some x.
Proof.
  intros R. change (LDrop k i :: h2) with ([LDrop k i] ++ h2) in R. rewrite app_assoc in R. destruct (l_prefix _ _ _ R) as (s0 & R0). inversion R0 as [E|h s1 e0 s2 _ _ E|h s1 k0 _ _ E|h s1 k0 i0 _ L E]; [destruct h1; discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E.
  injection E as -> _. destruct (nth_error (picks _) k) as [x|] eqn:N; [eauto|]. apply nth_error_None in N. lia.
Qed.
(** *** Keeping to it
    One request or response may be taken in hand several times, so what is
    given up is the thing and not the taking of it: a request is its
    number downstream, a response its connection and first octet. *)
Definition same_req (t : list (pev F)) (k k' : nat) : Prop := exists i v v', nth_error (holds t) k = Some (i, v) /\ nth_error (holds t) k' = Some (i, v').
Definition same_rsp (t : list (pev F)) (k k' : nat) : Prop := exists a b, nth_error (picks t) k = Some a /\ nth_error (picks t) k' = Some b /\ h_conn a = h_conn b /\ h_at a = h_at b.
Lemma same_kept t t' k k' : (same_req t k k' -> same_req (t ++ t') k k') /\ (same_rsp t k k' -> same_rsp (t ++ t') k k').
Proof.
  destruct (records_kept F t t') as (E1 & E2 & _). split.
  - intros (i & v & v' & A & B). exists i, v, v'. rewrite E1. split; apply nth_kept; assumption.
  - intros (a & b & A & B & C). exists a, b. rewrite E2. split; [apply nth_kept; assumption|]. split; [apply nth_kept; assumption|exact C].
Qed.
(** Among the events [l] of the history [t] there is a request begun that
    is made of the one in hand as [k]; a response generated that is made
    of the one in hand as [k], or put in its place. *)
Definition uses_req (t : list (pev F)) (k : nat) (l : list lev) : Prop := exists x k', In x (sends (does_ l)) /\ sd_src x = Some k' /\ same_req t k k'.
Definition uses_rsp (t : list (pev F)) (k : nat) (l : list lev) : Prop := exists x src k', In (x, src) (gives (does_ l)) /\ named src = Some k' /\ same_rsp t k k'.
(** Whatever was given up is not used afterwards. *)
Definition Kept (h : list lev) : Prop := forall h1 e h2, h = h1 ++ e :: h2 -> match e with LDo _ => True | LLeave k => ~ uses_req (does_ h) k h2 | LDrop k _ => ~ uses_rsp (does_ h) k h2 end.
Theorem kept_prefix h h' : Kept (h ++ h') -> Kept h.
Proof.
  intros K h1 e h2 ->. rewrite <- app_assoc in K. specialize (K h1 e (h2 ++ h') eq_refl). change ((e :: h2) ++ h') with (e :: h2 ++ h') in *.
  assert (Q : does_ (h1 ++ e :: h2 ++ h') = does_ (h1 ++ e :: h2) ++ does_ h') by (rewrite <- does_app, <- app_assoc; reflexivity). rewrite Q in K. destruct e as [e|k|k i]; [exact I|..].
  - intros (x & k' & Ix & E & S). apply K. exists x, k'. split; [|split; [exact E|exact (proj1 (same_kept _ _ _ _) S)]]. rewrite does_app. unfold sends in *. rewrite flat_map_app. apply in_or_app. auto.
  - intros (x & src & k' & Ix & E & S). apply K. exists x, src, k'. split; [|split; [exact E|exact (proj2 (same_kept _ _ _ _) S)]]. rewrite does_app. unfold gives in *. rewrite flat_map_app. apply in_or_app. auto.
Qed.
Theorem kept_leave h1 k h2 : let h := h1 ++ LLeave k :: h2 in Kept h -> uses_req (does_ h) k h -> uses_req (does_ h) k h1.
Proof.
  intros h K (x & k' & I & E). unfold h at 1 in I. rewrite does_app in I. unfold sends in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [exists x, k'; auto|]. destruct (K _ _ _ eq_refl). exists x, k'. auto.
Qed.
Theorem kept_drop h1 k i h2 : let h := h1 ++ LDrop k i :: h2 in Kept h -> uses_rsp (does_ h) k h -> uses_rsp (does_ h) k h1.
Proof.
  intros h K (x & src & k' & I & E). unfold h at 1 in I. rewrite does_app in I. unfold gives in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [exists x, src, k'; auto|]. destruct (K _ _ _ eq_refl). exists x, src, k'. auto.
Qed.
End Left.
