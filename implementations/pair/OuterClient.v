(** * DELTA-D2-A (file OuterClient): a client that may send anything

    The client of [ClientRun] sends by the grammar of HF: it can begin a
    message only with octets that are a request of the strict grammar, and it
    reads what comes as the answers to those.  Here the two are apart, and
    what a client sends is octets, with no grammar.

    A client is the list of what it did ([xdo]), and all that is said of it is
    read from that list:
    - [ExSends]: octets went out;
    - [ExMeans]: it holds that a message of its own begins at place [a] of its
      line with the octets [u], and, if it can say so, that this is the
      request [q].  This is what it says of itself and no more: nothing ties
      [u] to what it sends, nor [q] to [u];
    - [ExGets], [ExSees], [ExDrops]: octets came, the line ended, octets were
      thrown away;
    - [ExUses]: it used the octets from [a] to [z] of what came, as an answer
      to its message [i], or to none that it can name;
    - [ExRests], [ExShuts], [ExLeaves]: it begins no more, it sends no more
      and may still read, it is gone.

    Two rules, one beside the other (D2-01, D2-03):
    - [Can]: what a line lets anybody do.  Nothing is sent behind the end of
      one's own sending; what comes is a front part of what was written;
      what is used has come.  The octets sent are not looked at;
    - a rule [xdo -> Prop] for what it does with what came, given to the joint
      execution as a parameter.  [anyhow] asks nothing; [by_rfc] is how the
      client of HF reads ([HFXRun.KOccurs]), said of a client that sends
      anything.

    [as_outer]: the events of the client of HF are of these, one by one;
    [Alike]: then both clients have sent, got, asked, used and left open the
    same ([alike_step]), and [strict_can], [strict_rfc]: what was allowed is
    allowed (D2-07).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvHttp Require Server.
From IVPair Require Import ClientRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What a client does *)
Inductive xdo :=
| ExSends (v : bytes) | ExMeans (a : nat) (u : bytes) (q : option request)
| ExGets (y : bytes) | ExSees (e : ending)
| ExUses (i : option nat) (r : option response) (a z : nat) (fin : bool) (m : cmode) | ExDrops (a z : nat)
| ExRests | ExShuts | ExLeaves.

(** ** What is read from the list *)
Definition sent_ev (e : xdo) : bytes := match e with ExSends v => v | _ => [] end.
Definition got_ev (e : xdo) : bytes := match e with ExGets y => y | _ => [] end.
(** What it says of its own messages: where each begins, its octets, and the
    request, or [None]: it does not say. *)
Definition claim_ev (e : xdo) : list (nat * bytes * option request) := match e with ExMeans a u q => [(a, u, q)] | _ => [] end.
Definition use_ev (e : xdo) : list (option nat * option response * nat * nat * bool) := match e with ExUses i r a z fin _ => [(i, r, a, z, fin)] | _ => [] end.
Definition drop_ev (e : xdo) : list (nat * nat) := match e with ExDrops a z => [(a, z)] | _ => [] end.
Definition sent (t : list xdo) : bytes := flat_map sent_ev t.
Definition came (t : list xdo) : bytes := flat_map got_ev t.
Definition claims (t : list xdo) : list (nat * bytes * option request) := flat_map claim_ev t.
Definition uses (t : list xdo) : list (option nat * option response * nat * nat * bool) := flat_map use_ev t.
Definition drops (t : list xdo) : list (nat * nat) := flat_map drop_ev t.
(** The end that it saw. *)
Definition saw_ev (b : ending) (e : xdo) : ending := match e with ExSees x => x | _ => b end.
Definition seen (t : list xdo) : ending := fold_left saw_ev t EOpen.
(** Where it stands in what came. *)
Definition at_ev (b : nat) (e : xdo) : nat := match e with ExUses _ _ _ z _ _ | ExDrops _ z => z | _ => b end.
Definition at_ (t : list xdo) : nat := fold_left at_ev t 0.
Definition unread (t : list xdo) : bytes := skipn (at_ t) (came t).
(** Its messages that have no last answer yet, in the order it began them. *)
Definition done_ev (e : xdo) : bool := match e with ExUses _ _ _ _ fin _ => fin | _ => false end.
Definition done_ (t : list xdo) : nat := len (filter done_ev t).
Definition meant (t : list xdo) : list (option request) := map snd (claims t).
Definition waits (t : list xdo) : list (option request) := skipn (done_ t) (meant t).
Definition owner (t : list xdo) : nat := len (meant t) - len (waits t).
(** What it goes on to do, by the same words as in HF.  A message of which it
    says no request changes nothing here. *)
Definition mode_ev (b : cmode) (e : xdo) : cmode := match e with
  | ExMeans _ _ (Some q) => if says_close (req_fields q) then MQuiet else MSend
  | ExUses _ _ _ _ _ m => m | ExRests | ExShuts => MQuiet | ExLeaves => MClosed | _ => b end.
Definition mode (t : list xdo) : cmode := fold_left mode_ev t MSend.
(** It has ended its sending: it said so, or it is gone. *)
Definition stops (e : xdo) : bool := match e with ExShuts | ExLeaves => true | ExUses _ _ _ _ _ MClosed => true | _ => false end.
Definition leaves (e : xdo) : bool := match e with ExLeaves => true | ExUses _ _ _ _ _ MClosed => true | _ => false end.
Definition stopped (t : list xdo) : bool := existsb stops t.
Definition gone (t : list xdo) : bool := existsb leaves t.

Section SNOC.
Variables (t : list xdo) (e : xdo).
Lemma sent_snoc : sent (t ++ [e]) = sent t ++ sent_ev e. Proof. unfold sent. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma came_snoc : came (t ++ [e]) = came t ++ got_ev e. Proof. unfold came. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma claims_snoc : claims (t ++ [e]) = claims t ++ claim_ev e. Proof. unfold claims. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma uses_snoc : uses (t ++ [e]) = uses t ++ use_ev e. Proof. unfold uses. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma drops_snoc : drops (t ++ [e]) = drops t ++ drop_ev e. Proof. unfold drops. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma seen_snoc : seen (t ++ [e]) = saw_ev (seen t) e. Proof. unfold seen. now rewrite fold_left_app. Qed.
Lemma at_snoc : at_ (t ++ [e]) = at_ev (at_ t) e. Proof. unfold at_. now rewrite fold_left_app. Qed.
Lemma mode_snoc : mode (t ++ [e]) = mode_ev (mode t) e. Proof. unfold mode. now rewrite fold_left_app. Qed.
Lemma done_snoc : done_ (t ++ [e]) = done_ t + (if done_ev e then 1 else 0). Proof. unfold done_. rewrite filter_app, length_app. cbn. destruct (done_ev e); reflexivity. Qed.
Lemma meant_snoc : meant (t ++ [e]) = meant t ++ map snd (claim_ev e). Proof. unfold meant. now rewrite claims_snoc, map_app. Qed.
Lemma stopped_snoc : stopped (t ++ [e]) = stopped t || stops e. Proof. unfold stopped. rewrite existsb_app. cbn. now rewrite orb_false_r. Qed.
Lemma gone_snoc : gone (t ++ [e]) = gone t || leaves e. Proof. unfold gone. rewrite existsb_app. cbn. now rewrite orb_false_r. Qed.
End SNOC.

(** ** What a line lets anybody do *)
(** [wire]: what the other end has written on the line; [over]: it has ended
    its own sending. *)
Definition Can (wire : bytes) (over : Prop) (t : list xdo) (e : xdo) : Prop := match e with
  | ExSends _ => stopped t = false
  | ExGets y => gone t = false /\ seen t = EOpen /\ HFConn.Begins (came t ++ y) wire
  | ExSees x => seen t = EOpen /\ x <> EOpen /\ HFConn.FinFrom (seen t) x over (came t) wire
  | ExUses _ _ a z _ _ | ExDrops a z => a <= z <= len (came t)
  | _ => True end.
(** What it means is its own affair, and so is the time it says it at. *)
Lemma can_mean wire over t a u q : Can wire over t (ExMeans a u q). Proof. exact I. Qed.
(** Any octets may go out, whatever was sent before and whatever was meant. *)
Lemma can_send wire over t v : stopped t = false -> Can wire over t (ExSends v). Proof. exact (fun H => H). Qed.
(** What came may be used in any way, for any message, and also again. *)
Lemma can_use wire over t i r a z fin m : a <= z <= len (came t) -> Can wire over t (ExUses i r a z fin m). Proof. exact (fun H => H). Qed.

(** ** How it reads *)
(** What a client does with what came.  The list is what it did before. *)
Definition reading := list xdo -> xdo -> Prop.
Definition anyhow : reading := fun _ _ => True.
(** RFC 9112 §9.2 and §6.3, as the client of HF has them: the next octets are
    the answer to its first message that waits, and that must be one of which
    it knows the request.  Nothing is said of what it sends, nor of whether
    what it sent is that request. *)
Definition by_rfc (c : ccfg) : reading := fun t e => match e with
  | ExUses i (Some r) a z fin m => (mode t = MSend \/ mode t = MQuiet) /\ i = Some (owner t) /\ a = at_ t /\ exists q os ck, waits t = Some q :: os /\
      ClientSays (c_role c) (seen t) (req_method q) (unread t) (CRead r (skipn (z - a) (unread t)) ck) /\ fin = is_final q r /\
      m = (if fin then match ck with CKeep => after_final q (mode t) | CClose => MClosed | CTunnel => MSwitched end else if says_close (rsp_fields r) then MClosed else mode t)
  | ExUses i None a z fin m => (mode t = MSend \/ mode t = MQuiet) /\ i = Some (owner t) /\ a = at_ t /\ exists q os st, waits t = Some q :: os /\
      ClientSays (c_role c) (seen t) (req_method q) (unread t) CRefuse /\ Skipped (req_method q) (unread t) st (skipn (z - a) (unread t)) /\
      fin = negb (interim_up (Server.offers_upgrade q) st) /\ m = (if fin then after_final q (mode t) else mode t)
  | ExDrops a z => (mode t = MSend \/ mode t = MQuiet) /\ a = at_ t /\ waits t = [] /\ skipn (z - a) (unread t) = [] /\ exists n, Unowned (c_lv c) (unread t) n /\ n <> CStop
  | _ => True end.
(** Neither rule says anything of a sending. *)
Lemma rfc_silent c t e : (forall i r a z fin m, e <> ExUses i r a z fin m) -> (forall a z, e <> ExDrops a z) -> by_rfc c t e.
Proof. intros A B. destruct e; try exact I; [destruct (A _ _ _ _ _ _ eq_refl)|destruct (B _ _ eq_refl)]. Qed.

(** ** The client of HF is one of these *)
Definition as_outer (e : xev) : xdo := match e with
  | XcArrive y => ExGets y | XcEnd x => ExSees x | XcStart _ q u a => ExMeans a u (Some q) | XcWrite v => ExSends v
  | XcRead i r a z fin m => ExUses (Some i) (Some r) a z fin m | XcSkip i _ a z fin m => ExUses (Some i) None a z fin m
  | XcExtra a z => ExDrops a z | XcQuiet => ExRests | _ => ExLeaves end.
Definition outer (t : list xev) : list xdo := map as_outer t.
(** The two have done the same. *)
Record Alike (t : list xev) (k : cconn) : Prop := mkAlike {
  al_sent : sent (outer t) = c_out k; al_came : came (outer t) = c_all k; al_unread : unread (outer t) = c_in k; al_at : at_ (outer t) = kpos k; al_in : at_ (outer t) <= len (c_all k);
  al_seen : seen (outer t) = c_end k; al_meant : meant (outer t) = map Some (c_sent k); al_waits : waits (outer t) = map Some (c_wait k); al_done : done_ (outer t) <= len (c_sent k);
  al_mode : mode (outer t) = c_mode k; al_gone : gone (outer t) = true -> c_mode k = MClosed; al_stop : stopped (outer t) = gone (outer t);
  al_claims : claims (outer t) = map (fun x => (snd x, text_at x, Some (asked_at x))) (starts_of t);
  al_uses : map (fun x => (fst (fst (fst (fst x))), snd (fst (fst x)), snd (fst x), snd x)) (uses (outer t)) = map (fun x => (Some (fst (fst (fst x))), snd (fst (fst x)), snd (fst x), snd x)) (taken_of t) }.
Lemma alike_fresh : Alike [] cfresh. Proof. split; try reflexivity; try (cbn; lia); discriminate. Qed.
Lemma skip_more {A : Type} (l : list A) a b : a <= b -> skipn b l = skipn (b - a) (skipn a l). Proof. intros L. rewrite skipn_skipn. f_equal. lia. Qed.
Lemma alike_owner t k : Alike t k -> owner (outer t) = c_owner k.
Proof. intros A. unfold owner, c_owner. rewrite (al_meant _ _ A), (al_waits _ _ A), !length_map. reflexivity. Qed.

(** What the event says of the places is what the list says of them. *)
Lemma alike_cut t k a z : Alike t k -> a = kpos k -> a <= z <= len (c_all k) -> skipn z (c_all k) = skipn (z - a) (c_in k) /\ z = len (c_all k) - len (skipn (z - a) (c_in k)).
Proof.
  intros A -> L. assert (Q : skipn z (c_all k) = skipn (z - kpos k) (c_in k)).
  { rewrite (skip_more _ (kpos k) z) by lia. f_equal. pose proof (al_unread _ _ A) as U. unfold unread in U. rewrite (al_came _ _ A), (al_at _ _ A) in U. exact U. }
  split; [exact Q|]. rewrite <- Q, length_skipn. lia.
Qed.
Lemma wait_one {A : Type} (l m : list A) n x : skipn n l = x :: m -> n < len l /\ skipn (n + 1) l = m.
Proof. intros E. split; [destruct (Nat.lt_ge_cases n (len l)) as [L|L]; [exact L|rewrite skipn_all2 in E by exact L; discriminate E]|]. rewrite (skip_more _ n (n + 1)) by lia. rewrite E. replace (n + 1 - n) with 1 by lia. reflexivity. Qed.

Theorem alike_step c t k e : Kstep c e k -> Alike t k -> Alike (t ++ [e]) (kapply e k).
Proof.
  intros (Se & Oc & Fa) A. pose proof A as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14].
  assert (Eo : outer (t ++ [e]) = outer t ++ [as_outer e]) by (unfold outer; rewrite map_app; reflexivity).
  assert (Ek : kpos k = len (c_all k) - len (c_in k)) by reflexivity.
  (* an event that uses or drops octets *)
  assert (Cut : forall a z, a = kpos k -> a <= z <= len (c_all k) -> skipn z (c_all k) = skipn (z - a) (c_in k) /\ z = len (c_all k) - len (skipn (z - a) (c_in k))) by (intros a z; exact (alike_cut _ _ a z A)).
  assert (Dn : forall q os, c_wait k = q :: os -> skipn (done_ (outer t) + 1) (meant (outer t)) = map Some os /\ done_ (outer t) + 1 <= len (c_sent k)).
  { intros q os Ew. unfold waits in A8. rewrite Ew in A8. cbn [map] in A8. destruct (wait_one _ _ _ _ A8) as (X1 & X2). rewrite A7, length_map in X1. split; [exact X2|lia]. }
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd as_outer] in *;
    (split; rewrite ?Eo, ?sent_snoc, ?came_snoc, ?at_snoc, ?seen_snoc, ?meant_snoc, ?done_snoc, ?mode_snoc, ?stopped_snoc, ?gone_snoc, ?claims_snoc, ?uses_snoc, ?starts_snoc, ?taken_snoc, ?map_app; unfold unread, waits, kpos; rewrite ?Eo, ?came_snoc, ?at_snoc, ?meant_snoc, ?done_snoc;
     cbn [sent_ev got_ev claim_ev use_ev saw_ev at_ev done_ev mode_ev stops leaves map fst snd kapply with_mode c_all c_in c_end c_sent c_wait c_out c_mode start_ev taken_ev]; rewrite ?app_nil_r, ?orb_false_r, ?Nat.add_0_r; try assumption; try reflexivity).
  all: try (rewrite A2; reflexivity).
  all: try (rewrite A13; reflexivity).
  all: try (rewrite A14; reflexivity).
  all: try (rewrite A12; reflexivity).
  all: try (rewrite A1; reflexivity).
  all: assert (In_ : len (c_in k) = len (c_all k) - at_ (outer t)) by (rewrite <- A3; unfold unread; rewrite length_skipn, A2; reflexivity).
  (* octets came *)
  1-3: rewrite ?length_app; try lia.
  { rewrite skipn_app, A2. unfold unread in A3. rewrite A2 in A3. rewrite A3. replace (at_ (outer t) - len (c_all k)) with 0 by lia. reflexivity. }
  (* the end *)
  1: rewrite A6; exact (proj1 Oc).
  (* a message *)
  1: rewrite A7, map_app; reflexivity.
  1: { rewrite skipn_app, map_app. fold (waits (outer t)). rewrite A8, A7, length_map. replace (done_ (outer t) - len (c_sent k)) with 0 by lia. reflexivity. }
  1: rewrite length_app; lia.
  1: { intros G. specialize (A11 G). destruct Oc as (M & _). congruence. }
  (* octets used *)
  all: try (destruct Oc as (Rd & Oc)).
  all: assert (NG : gone (outer t) = false) by (destruct (gone (outer t)) eqn:G; [specialize (A11 eq_refl); first [destruct Rd; congruence|congruence]|reflexivity]).
  all: try (intros G; destruct Oc; congruence).
  all: try (rewrite A12, NG; destruct m; reflexivity).
  all: try (rewrite NG; destruct m; cbn; congruence).
  all: try (rewrite A12; apply orb_true_r || reflexivity).
  all: rewrite ?A2.
  all: match type of Fa with
    | _ /\ _ /\ c_wait _ = [] => destruct Fa as (Ea & Ez & _); assert (Lz : a <= e <= len (c_all k)) by lia
    | _ => destruct Fa as (_ & Ea & Lz0 & q & os & Ew & _); assert (Lz : a <= e <= len (c_all k)) by lia end.
  all: try exact (proj1 (Cut _ _ Ea Lz)).
  all: try exact (proj2 (Cut _ _ Ea Lz)).
  all: try lia.
  all: destruct fin; rewrite ?Nat.add_0_r; rewrite ?Ew; cbn [tl]; try assumption; try exact (proj1 (Dn _ _ Ew)); try exact (proj2 (Dn _ _ Ew)).
  all: rewrite <- Ew; exact A8.
Qed.
(** What the lines let it do before, they let it do now. *)
Theorem strict_can c t k e wire over : Kstep c e k -> Alike t k -> HFConn.Begins (c_all (kapply e k)) wire -> HFConn.FinFrom (c_end k) (c_end (kapply e k)) over (c_all (kapply e k)) wire -> Can wire over (outer t) (as_outer e).
Proof.
  intros (Se & Oc & Fa) A Bg Fn. assert (Gn : c_mode k <> MClosed -> gone (outer t) = false) by (intros N; destruct (gone (outer t)) eqn:G; [destruct (N (al_gone _ _ A G))|reflexivity]).
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd as_outer Can kapply c_all c_end] in *; rewrite ?(al_came _ _ A), ?(al_seen _ _ A); try exact I.
  - destruct Oc as (E & N). auto.
  - destruct Oc as (E & N). auto.
  - destruct Oc as (Rd & _). rewrite (al_stop _ _ A). apply Gn. destruct Rd; congruence.
  - lia.
  - lia.
  - pose proof (al_at _ _ A). pose proof (al_in _ _ A). lia.
Qed.
(** And how it reads is how HF reads. *)
Theorem strict_rfc c t k e : Kstep c e k -> Alike t k -> by_rfc c (outer t) (as_outer e).
Proof.
  intros (Se & Oc & Fa) A. destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd as_outer by_rfc] in *; try exact I; rewrite (al_mode _ _ A), ?(alike_owner _ _ A), (al_at _ _ A), (al_waits _ _ A), ?(al_seen _ _ A), (al_unread _ _ A).
  - destruct Oc as (Rd & q & os & ck & Ew & Cs & Ff & Fm), Fa as (Ei & Ea & _). split; [exact Rd|]. split; [congruence|]. split; [exact Ea|]. exists q, (map Some os), ck. rewrite Ew. auto.
  - destruct Oc as (Rd & q & os & Ew & Cs & Sk & Ff & Fm), Fa as (Ei & Ea & _). split; [exact Rd|]. split; [congruence|]. split; [exact Ea|]. exists q, (map Some os), st. rewrite Ew. auto.
  - destruct Oc as (Rd & Ew & Sk & n & U & N), Fa as (Ea & _ & _). split; [exact Rd|]. split; [exact Ea|]. rewrite Ew. eauto.
Qed.
