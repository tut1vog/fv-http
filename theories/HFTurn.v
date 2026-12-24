(** * HF-I-C, both directions joined (HF30)

    [Turn lv c s q s' r]: a client that knows [c] sends [q] as RFC 9110
    lets it; the octets are read by a server of some profile; and
    [HFExchange.Exchange] lets that server answer with [r] and be left in
    [s'].  Every duty of the request side ([HFClient.ClientReq]) and of
    the answer side holds at once, and what the server answers is framed
    for the method the client sent. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Prefix Response H1Ser RSer Conditional Range Cache Origin Server Proxy
  ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient.
Import ListNotations.

(** What a server reads from the client's octets, whatever follows them
    on the connection. *)
Definition Reads (p : Profile) (q q' : request) : Prop := forall y, exists c, spec p (ser q ++ y) = OAccept q' y c.

Section Turn.
Context {St : Type} (A : app St) (L : local).

Inductive Turn (lv : level) (c : client) (p : Profile) (s : St) (q : request) (s' : St) (r : resp) : Prop :=
| T_turn q' : ClientReq lv c q -> Reads p q q' -> req_sim q q' -> Exchange A L lv s q' s' r -> Turn lv c p s q s' r.

(** The two sides fit: whatever a client may send is read, as what it
    meant, and has an answer that obeys every SHOULD. *)
Theorem turn_nonempty c p s q : ClientReq Should c q -> AppOk A -> (forall q', PreOk A L Should s q') ->
  (forall k a, exists b, a_side A k a b) -> exists s' r, Turn Should c p s q s' r.
Proof.
  intros C K P T. pose proof (client_ok_ser _ (proj1 C)) as O.
  destruct (ser_all_profiles p q [] O) as (q' & c' & E & S).
  destruct (exchange_nonempty A L s q' K (P q') T) as (s' & r & X). exists s', r. apply T_turn with q'; auto.
  intros y. exists c'. rewrite app_nil_r in E. exact (spec_prefix_accept p (ser q) y q' [] c' E).
Qed.

(** The answer is framed for the request the client remembers. *)
Theorem turn_framed lv c p s q s' r : Turn lv c p s q s' r -> Framed (req_method q) r /\ Required r.
Proof.
  intros [q' _ _ S X]. destruct S as (M & _). rewrite M. split; [exact (exchange_framed _ _ _ _ _ _ _ X)|].
  exact (exchange_required _ _ _ _ _ _ _ X).
Qed.

(** A safe request, sent by anyone, leaves side effects only. *)
Theorem turn_safe lv c p s q s' r : is_safe (req_method q) = true -> Turn lv c p s q s' r ->
  exists s1 k, Same A s s1 /\ a_side A k s1 s'.
Proof. intros Z [q' _ _ (M & _) X]. rewrite M in Z. exact (safe_exchange A L lv s q' s' r Z X). Qed.

Lemma set_at_after t v s s1 s2 : SetAt A t v s s1 -> Same A s1 s2 -> SetAt A t v s s2.
Proof. intros [X Y] H. split; [rewrite (H t); exact X|]. intros u N. rewrite (H u). exact (Y u N). Qed.

Lemma done_same s q s1 s2 : Done A s q s1 -> Same A s1 s2 -> req_method q = s_PUT_h \/ req_method q = s_DELETE_h ->
  Done A s q s2.
Proof.
  intros D H M. unfold Done, is_m in *. destruct M as [M|M]; rewrite M in *; cbn in *.
  - destruct D as (p & P & X). exists p. split; [exact P|exact (set_at_after _ _ _ _ _ X H)].
  - exact (set_at_after _ _ _ _ _ D H).
Qed.

(** ** A retry, end to end

    A success of PUT or DELETE carried out the action or, where the
    server takes the change to be there already ([l_applied]), did not. *)
Lemma exchange_done lv s q s' r : req_method q = s_PUT_h \/ req_method q = s_DELETE_h -> l_applied L = false ->
  (forall k a b, a_side A k a b -> Same A a b) ->
  Exchange A L lv s q s' r -> is_2xx (status r) = true -> status r <> 202 ->
  exists s1, Done A s (bare q) s1 /\ Same A s1 s'.
Proof.
  intros M N SD H Z N2. inversion H; subst.
  - match goal with X : MethodSem _ _ _ _ _ _ |- _ => destruct X as (s1 & E & S1) end. exists s1.
    split; [exact (success_done A lv s (bare q) s1 r M E Z N2)|exact (SD _ _ _ S1)].
  - exfalso. match goal with X : _ \/ _ |- _ => destruct X as [->|[->| ->]] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end.
    + match goal with X : Gen304 _ _ _ _ _ |- _ => destruct X as (E & _) end. rewrite E in Z. discriminate Z.
    + match goal with X : status r = 412 |- _ => rewrite X in Z end. discriminate Z.
    + match goal with X : x_applied _ = true |- _ => cbn in X; congruence end.
  - exfalso. match goal with X : _ \/ _ |- _ => destruct X as [->| ->] end;
      match goal with X : Processing _ _ _ _ |- _ =>
        first [apply allowed_206 in X|apply allowed_416 in X]; destruct X as (_ & _ & (G & _) & _) end;
      destruct M as [M|M]; rewrite M in G; discriminate G.
  - exfalso. match goal with X : RejectOk _ _ _ _ _ |- _ => destruct X as (_ & X' & _) end.
    unfold is_4xx in X'. unfold is_2xx in Z. apply andb_true_iff in X' as [X1 _], Z as [_ X2].
    apply Nat.leb_le in X1. apply Nat.ltb_lt in X2. lia.
Qed.

(** §9.2.2: the response to a DELETE, or to a PUT whose transformation is
    stable, is lost; the client may retry; and after the second success
    the resources are as after the first. *)
Theorem retried_turn lv reg c p s q s1 r1 s2 r2 :
  req_method q = s_DELETE_h \/ (req_method q = s_PUT_h /\ forall q', req_method q' = s_PUT_h -> Stable A q') ->
  l_applied L = false -> (forall k a b, a_side A k a b -> Same A a b) ->
  Turn lv c p s q s1 r1 -> is_2xx (status r1) = true -> status r1 <> 202 ->
  Turn lv c p s1 q s2 r2 -> is_2xx (status r2) = true -> status r2 <> 202 ->
  MayRetry lv reg RClient (mkKnow false false) false q /\ MayRetry lv reg RProxy (mkKnow false false) false q /\ Same A s1 s2.
Proof.
  intros M N SD [qa _ Ra Sa Xa] Z1 N1 [qb _ Rb Sb Xb] Z2 N2.
  assert (I : c_idempotent (classify reg (req_method q)) = true) by (destruct M as [M|[M _]]; rewrite M; reflexivity).
  split; [apply retry_idempotent; exact I|]. split; [apply retry_idempotent; exact I|].
  assert (E : qb = qa).
  { destruct (Ra []) as (ca & Ea). destruct (Rb []) as (cb & Eb). congruence. }
  subst qb. destruct Sa as (Ma & _). rewrite Ma in M.
  assert (M' : req_method qa = s_PUT_h \/ req_method qa = s_DELETE_h) by tauto.
  destruct (exchange_done lv s qa s1 r1 M' N SD Xa Z1 N1) as (t1 & D1 & E1).
  destruct (exchange_done lv s1 qa s2 r2 M' N SD Xb Z2 N2) as (t2 & D2 & E2).
  assert (I' : Same A s1 t2).
  { apply (done_idempotent A s (bare qa) s1 t2).
    - destruct M as [M|[M T]]; [right; exact M|left; split; [exact M|exact (T (bare qa) M)]].
    - exact (done_same s (bare qa) t1 s1 D1 E1 M').
    - exact D2. }
  exact (same_trans A _ _ _ I' E2).
Qed.
End Turn.
