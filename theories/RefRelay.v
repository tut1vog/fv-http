(** The proxy as one execution.  The controller below reads the downstream
    connection, opens one upstream connection for each request, writes the
    request there, relays what comes back, answers itself where it must,
    and decides when the downstream connection goes on.  The program
    outside only moves octets, opens sockets and closes them.

    [relays] is the relation: one downstream connection, all the upstream
    connections of its life, and the record of where each response comes
    from.  Every step is a step of HF's server or of HF's client, and in
    every state each request sent upstream is a forwarding of one received
    ([FwdReq]), and each response sent downstream either is the proxy's own
    or a forwarding of one read from the connection that carried that very
    request ([FwdResp]).  [upstream_aligned] is this in the terms of
    [HFInterleave]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RefLife RefOutbound RefTransport HFProxy HFRoles HFExpectConn HFInterleave RefProxy.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.

(** ** The controller *)
Inductive phase :=
| Listening
| Calling (q : request) (u tail : bytes) (last : bool)
| Asking (q : request) (u tail : bytes) (last : bool)
| Hearing (q : request) (tail : bytes) (last : bool) (e : ending) (x : bytes)
| Finishing.
Record relay := mkRelay { r_down : bytes; r_dend : ending; r_out : bytes; r_phase : phase }.
Inductive order := Dial | WriteDown (w : bytes) | WriteUp (w : bytes) | ReadDown | ReadUp | Release | Proceed | Done.
Inductive report :=
| Connected | Unreachable | SentDown (n : nat) | SentUp (n : nat)
| FromDown (y : bytes) | DownEnds (e : ending) | FromUp (y : bytes) | UpEnds (e : ending).

Definition relay_open := mkRelay [] EOpen [] Listening.
Definition relay_next r : order * relay :=
  let say w p := mkRelay (r_down r) (r_dend r) w p in
  match r_out r with
  | _ :: _ => (WriteDown (r_out r), r)
  | [] =>
    match r_phase r with
    | Finishing => (Done, r)
    | Calling _ _ _ _ => (Dial, r)
    | Asking q u tail last =>
        match u with [] => (Proceed, say [] (Hearing q tail last EOpen [])) | _ => (WriteUp u, r) end
    | Hearing q tail last e x =>
        match proxy_out q last e x with
        | MoreUp => (ReadUp, r)
        | FailedUp => (Release, say (unavailable q) Finishing)
        | Deliver w z true => (Proceed, say w (Hearing q tail last e z))
        | Deliver w _ false => (Release, mkRelay tail (r_dend r) w (if last then Finishing else Listening))
        end
    | Listening =>
        match proxy_in (r_dend r) (r_down r) with
        | EndDown => (Proceed, say [] Finishing)
        | Local w => (Proceed, say w Finishing)
        | MoreDown => match proxy_early (r_down r) with
            | Some w => (Proceed, say w Finishing) | None => (ReadDown, r) end
        | Forward q u tail last => (Proceed, say [] (Calling q u tail last))
        end
    end
  end.
Definition relay_did r (o : report) : relay :=
  let phase p := mkRelay (r_down r) (r_dend r) (r_out r) p in
  match o, r_phase r with
  | SentDown n, _ => mkRelay (r_down r) (r_dend r) (skipn n (r_out r)) (r_phase r)
  | FromDown y, Listening => match r_dend r with EOpen => mkRelay (r_down r ++ y) EOpen (r_out r) Listening | _ => r end
  | DownEnds e, Listening => match r_dend r, e with EOpen, (EFin | ELost) => mkRelay (r_down r) e (r_out r) Listening | _, _ => r end
  | Connected, Calling q u t l => phase (Asking q u t l)
  | Unreachable, Calling q _ t l => phase (Hearing q t l ELost [])
  | SentUp n, Asking q u t l => phase (Asking q (skipn n u) t l)
  | UpEnds _, Asking q _ t l => phase (Hearing q t l ELost [])
  | FromUp y, Hearing q t l EOpen x => phase (Hearing q t l EOpen (x ++ y))
  | UpEnds e, Hearing q t l EOpen x => phase (Hearing q t l e x)
  | _, _ => r
  end.

(** ** The execution relation *)
Definition hop := mkScfg true true no_limits Should (fun _ => False).
Definition upc := mkCcfg RoleProxy true Should.
(** [w_ups]: each upstream connection with the number of the request it was
    opened for.  [w_org i h]: where the [h]-th response to request [i]
    comes from: a response read from an upstream connection, or none. *)
Record world := mkWorld { w_srv : sconn; w_past : list sconn; w_ups : list (nat * cconn); w_org : nat -> nat -> option (nat * nat) }.
Definition here w := Pt cfresh (w_srv w) (w_past w).
Definition seen w i q := observed (here w) i q.
Definition said_at s i h r := exists g, nth_error (vgroups s) i = Some g /\ nth_error g h = Some r.
Definition own_answer r :=
  (exists m st, In st [403;417;501;502] /\ r = reject_response m st) \/
  (exists st, In st [400;501;505] /\ r = bare_answer st).

Record Linked w : Prop := {
  lk_requests : forall c i k, nth_error (w_ups w) c = Some (i,k) ->
    c_sent k = [] \/ exists q q', c_sent k = [q'] /\ seen w i q /\ FwdReq Should gateway q q';
  lk_replies : forall i h r, said_at (w_srv w) i h r ->
    match w_org w i h with
    | None => own_answer r
    | Some (c,n) => exists k q q' u, nth_error (w_ups w) c = Some (i,k) /\ seen w i q /\ c_sent k = [q'] /\
        nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r
    end;
  (* each request is sent upstream at most once *)
  lk_once : NoDup (map fst (w_ups w)) }.

Inductive relays : world -> Prop :=
| RL_start : relays (mkWorld sfresh [] [] (fun _ _ => None))
| RL_down w s' org : relays w -> SStep hop (w_srv w) s' ->
    (forall i h r, said_at (w_srv w) i h r -> org i h = w_org w i h) ->
    Linked (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) -> relays (mkWorld s' (w_srv w :: w_past w) (w_ups w) org)
| RL_open w i : relays w ->
    Linked (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w)) ->
    relays (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w))
| RL_up w l i k k' m : relays w -> w_ups w = l ++ (i,k) :: m -> KStep upc k k' ->
    Linked (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)) ->
    relays (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)).

Lemma linked_start : Linked (mkWorld sfresh [] [] (fun _ _ => None)).
Proof.
  constructor; cbn.
  - intros [|c]; discriminate.
  - intros i h r (g & G & _). destruct i; discriminate.
  - constructor.
Qed.
Theorem relays_linked w : relays w -> Linked w.
Proof. destruct 1; try assumption. apply linked_start. Qed.
Theorem relays_down w : relays w -> SRun hop sfresh (w_srv w).
Proof. induction 1; try assumption; [constructor|]. eapply SR_step; eassumption. Qed.
Lemma nth_lt {A} (l : list A) n a : nth_error l n = Some a -> n < length l.
Proof. intros H. apply nth_error_Some. congruence. Qed.
Lemma nth_swap {A} (l m : list A) x y c z : nth_error (l ++ y :: m) c = Some z ->
  (c = length l /\ z = y) \/ (c <> length l /\ nth_error (l ++ x :: m) c = Some z).
Proof.
  intros N. destruct (Nat.lt_trichotomy c (length l)) as [L|[->|L]].
  - right. split; [lia|]. rewrite nth_error_app1 in * by exact L. exact N.
  - left. rewrite nth_error_app2, Nat.sub_diag in N by reflexivity. injection N as <-. auto.
  - right. split; [lia|]. rewrite nth_error_app2 in * by lia. destruct (c - length l) eqn:E; [lia|]. exact N.
Qed.
Theorem relays_up w : relays w -> forall c i k, nth_error (w_ups w) c = Some (i,k) -> KRun upc cfresh k.
Proof.
  induction 1 as [|w s' org R IH S E L|w j R IH L|w l j k0 k' m R IH E S L]; cbn [w_ups] in *; intros c i k N.
  - destruct c; discriminate.
  - eauto.
  - apply nth_error_In, in_app_iff in N as [N|[N|[]]]; [apply In_nth_error in N as [c' N]; eauto|]. injection N as <- <-. constructor.
  - destruct (nth_swap _ _ (j,k0) _ _ _ N) as [[-> D]|[_ N']]; [|rewrite <- E in N'; eauto].
    injection D as -> ->. eapply KR_step; [|exact S]. apply (IH (length l) j). rewrite E, nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
Qed.

(** ** Steps that keep the record *)
Definition past_ok (P : request -> Prop) n past :=
  forall s, In s past -> length (s_log s) < n \/ (length (s_log s) = n /\ forall q, s_mode s = Bodying q -> P q).
Lemma seen_same s s' past ups ups' org org' i q : s_log s' = s_log s ->
  seen (mkWorld s past ups org) i q -> seen (mkWorld s' (s :: past) ups' org') i q.
Proof.
  intros E [N|(I & t & J & T)]; unfold seen, observed, here, history in *; cbn [writer HFInterleave.past w_srv w_past] in *; rewrite E; [left; exact N|right].
  split; [exact I|]. exists t. split; [right; exact J|exact T].
Qed.
Lemma seen_take s s' past ups ups' org org' i q q0 : s_log s' = s_log s ++ [Took q0] ->
  past_ok (eq q0) (length (s_log s)) (s :: past) ->
  seen (mkWorld s past ups org) i q -> seen (mkWorld s' (s :: past) ups' org') i q.
Proof.
  intros E P [N|(I & t & J & T & M)]; unfold seen, observed, here, history in *; cbn [writer HFInterleave.past w_srv w_past] in *; rewrite E; left.
  - rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
  - destruct (P t J) as [L|[_ B]]; [lia|]. rewrite <- (B q M), I, nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
Qed.

Section Down.
Variables (s s' : sconn) (past : list sconn) (ups : list (nat * cconn)) (org : nat -> nat -> option (nat * nat)).
Let w := mkWorld s past ups org.
Hypothesis R : relays w.
Hypothesis S : SStep hop s s'.
Hypothesis Sn : forall org' i q, seen w i q -> seen (mkWorld s' (s :: past) ups org') i q.

Lemma down_quiet : vgroups s' = vgroups s -> relays (mkWorld s' (s :: past) ups org).
Proof.
  intros V. destruct (relays_linked _ R) as [A B C]. apply (RL_down w); [exact R|exact S|reflexivity|].
  assert (E : forall i h r, said_at s' i h r -> said_at s i h r) by (unfold said_at; rewrite V; auto).
  constructor; cbn [w_srv w_past w_ups w_org].
  - intros c i k N. destruct (A c i k N) as [Z|(q & q' & Z & O & F)]; [auto|right]. exists q,q'. split; [exact Z|]. split; [now apply Sn|exact F].
  - intros i h r H. specialize (B i h r (E _ _ _ H)). cbn [w w_ups w_org] in B. destruct (org i h) as [[c n]|]; [|exact B].
    destruct B as (k & q & q' & u & N & O & F). exists k,q,q',u. split; [exact N|]. split; [now apply Sn|exact F].
  - exact C.
Qed.

Definition put i h src : nat -> nat -> option (nat * nat) := fun i' h' => if (i' =? i) && (h' =? h) then src else org i' h'.
Definition sourced past' i src r :=
  match src with
  | None => own_answer r
  | Some (c,n) => exists k q q' u, nth_error ups c = Some (i,k) /\ seen (mkWorld s' past' ups org) i q /\ c_sent k = [q'] /\
      nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r
  end.
Lemma down_says g pre r src :
  vgroups s = g ++ (match pre with [] => [] | _ => [map fst pre] end) ->
  vgroups s' = g ++ [map (@fst response bytes) pre ++ [r]] -> sourced (s :: past) (length g) src r ->
  relays (mkWorld s' (s :: past) ups (put (length g) (length pre) src)).
Proof.
  intros V V' Src. destruct (relays_linked _ R) as [A B C].
  assert (Nw : forall r0, ~ said_at s (length g) (length pre) r0).
  { intros r0 (g0 & G & H). rewrite V, nth_error_app2, Nat.sub_diag in G by reflexivity.
    destruct pre as [|p pre]; [discriminate|]. injection G as <-. apply nth_lt in H. cbn in H; rewrite length_map in H; lia. }
  assert (E : forall i h r0, said_at s' i h r0 -> (said_at s i h r0 /\ (i <> length g \/ h <> length pre)) \/ (i = length g /\ h = length pre /\ r0 = r)).
  { intros i h r0 (g0 & G & H). rewrite V' in G. destruct (Nat.lt_trichotomy i (length g)) as [L|[->|L]].
    - left. split; [|left; lia]. exists g0. rewrite V. rewrite nth_error_app1 in * by exact L. auto.
    - rewrite nth_error_app2, Nat.sub_diag in G by reflexivity. injection G as <-.
      destruct (Nat.lt_trichotomy h (length pre)) as [L|[->|L]].
      + left. split; [|right; lia]. rewrite nth_error_app1 in H by (rewrite length_map; exact L). exists (map fst pre). split; [|exact H].
        rewrite V, nth_error_app2, Nat.sub_diag by reflexivity. destruct pre; [cbn in L; lia|reflexivity].
      + right. rewrite nth_error_app2, length_map, Nat.sub_diag in H by (rewrite length_map; reflexivity). injection H as <-. auto.
      + exfalso. apply nth_lt in H. rewrite length_app, length_map in H. cbn in H. lia.
    - exfalso. apply nth_lt in G. rewrite length_app in G. cbn in G. lia. }
  assert (Pt : forall i h, (i <> length g \/ h <> length pre) -> put (length g) (length pre) src i h = org i h).
  { intros i h D. unfold put. destruct (Nat.eqb_spec i (length g)), (Nat.eqb_spec h (length pre)); cbn; try reflexivity. destruct D; contradiction. }
  apply (RL_down w); [exact R|exact S| |].
  - intros i h r0 H. cbn [w w_srv w_org] in *. apply Pt. destruct (Nat.eq_dec i (length g)) as [->|]; [|auto]. destruct (Nat.eq_dec h (length pre)) as [->|]; [destruct (Nw _ H)|auto].
  - constructor; cbn [w_srv w_past w_ups w_org].
    + intros c i k N. destruct (A c i k N) as [Z|(q & q' & Z & O & F)]; [auto|right]. exists q,q'. split; [exact Z|]. split; [now apply Sn|exact F].
    + intros i h r0 H. destruct (E _ _ _ H) as [[H0 D]|(-> & -> & ->)].
      * rewrite (Pt _ _ D). specialize (B i h r0 H0). cbn [w w_ups w_org] in B. destruct (org i h) as [[c n]|]; [|exact B].
        destruct B as (k & q & q' & u & N & O & F). exists k,q,q',u. split; [exact N|]. split; [now apply Sn|exact F].
      * unfold put. rewrite !Nat.eqb_refl. exact Src.
    + exact C.
Qed.
End Down.

Lemma up_same s past l i k k' org : relays (mkWorld s past (l ++ [(i,k)]) org) -> KStep upc k k' ->
  c_sent k' = c_sent k -> (exists new, c_got k' = c_got k ++ new) -> relays (mkWorld s past (l ++ [(i,k')]) org).
Proof.
  intros R S Es [new Eg]. destruct (relays_linked _ R) as [A B C]. cbn [w_srv w_past w_ups w_org] in *.
  apply (RL_up _ l i k k' [] R eq_refl S). constructor; cbn [w_srv w_past w_ups w_org].
  - intros c j k0 N. destruct (nth_swap _ _ (i,k) _ _ _ N) as [[-> D]|[_ N']]; [|exact (A c j k0 N')].
    injection D as -> ->. rewrite Es. apply (A (length l) i k). rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
  - intros j h r H. specialize (B j h r H). destruct (org j h) as [[c n]|]; [|exact B].
    destruct B as (k0 & q & q' & u & N & O & Z & G & F).
    destruct (nth_swap _ _ (i,k') _ _ _ N) as [[-> D]|[_ N']]; [|exists k0,q,q',u; auto 6].
    injection D as -> ->. exists k',q,q',u. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
    split; [exact O|]. split; [congruence|]. split; [|exact F]. rewrite Eg, nth_error_app1; [exact G|]. apply nth_error_Some. congruence.
  - rewrite map_app in *. exact C.
Qed.
Lemma up_begin s past l i org q q' u c : relays (mkWorld s past l org) -> ~ In i (map fst l) ->
  seen (mkWorld s past l org) i q -> FwdReq Should gateway q q' -> ReqOctets strict u q' c ->
  relays (mkWorld s past (l ++ [(i,mkCconn [] [] EOpen [q'] [q'] [] [] u (if says_close (req_fields q') then MQuiet else MSend))]) org).
Proof.
  intros R N O F U. pose proof (relays_linked _ R) as [A B C]. cbn [w_srv w_past w_ups w_org] in *.
  assert (Nd : NoDup (map (@fst nat cconn) (l ++ [(i,cfresh)]))).
  { rewrite map_app. cbn [map fst]. apply (Permutation_NoDup (Permutation_cons_append (map fst l) i)). now constructor. }
  assert (B' : forall k0, forall j h r, said_at s j h r -> match org j h with
    | None => own_answer r
    | Some (c0,n) => exists k p p' u0, nth_error (l ++ [(i,k0)]) c0 = Some (j,k) /\ seen (mkWorld s past (l ++ [(i,k0)]) org) j p /\ c_sent k = [p'] /\
        nth_error (c_got k) n = Some (0,u0) /\ FwdResp Should gateway (req_method p) u0 r end).
  { intros k0 j h r H. specialize (B j h r H). destruct (org j h) as [[c0 n]|]; [|exact B].
    destruct B as (k & p & p' & u0 & N0 & O0 & X). exists k,p,p',u0. split; [|split; [exact O0|exact X]].
    rewrite nth_error_app1; [exact N0|]. apply nth_error_Some. congruence. }
  assert (R1 : relays (mkWorld s past (l ++ [(i,cfresh)]) org)).
  { apply (RL_open _ i R). constructor; cbn [w_srv w_past w_ups w_org]; [|apply B'|exact Nd].
    intros c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (A c1 j k H)|].
    injection H as <- <-. left. reflexivity. }
  assert (K : KStep upc cfresh (mkCconn [] [] EOpen [q'] [q'] [] [] u (if says_close (req_fields q') then MQuiet else MSend))).
  { apply (K_start upc cfresh q' u c eq_refl eq_refl eq_refl U); [intros D; discriminate|reflexivity]. }
  apply (RL_up _ l i cfresh _ [] R1 eq_refl K). constructor; cbn [w_srv w_past w_ups w_org]; [|apply B'|rewrite map_app in *; exact Nd].
  intros c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (A c1 j k H)|].
  injection H as <- <-. right. exists q,q'. auto.
Qed.
