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
From FvHttp Require RefEntries RefWalk RefMethod HFLimits RefPolicy RefVerdict Mono.
From FvHttp Require Import RefRelaySession.
Import ListNotations.

(** ** The controller *)
Inductive phase :=
| Listening
| Calling (q : request) (u tail : bytes) (last : bool)
| Asking (q : request) (u tail : bytes) (last : bool)
| Hearing (q : request) (tail : bytes) (last : bool) (e : ending) (x : bytes)
| Finishing.
Record relay := mkRelay { r_down : bytes; r_dend : ending; r_out : bytes; r_phase : phase }.
Inductive order := Dial | WriteDown (w : bytes) | WriteUp (w : bytes) | ReadDown | ReadUp | Release | Proceed | Quit.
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
    | Finishing => (Quit, r)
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
(** What the proxy answers from a header section alone: an expectation it
    does not take on, and CONNECT. *)
Definition relay_dec : dec_t := fun h r => exists q, req_head q = h /\
  (expects_continue q = true /\ r = reject_response (req_method q) 417 \/ req_method q = s_CONNECT /\ r = reject_response (req_method q) 403).
Local Abbreviation careful := (RefWalk.careful hop relay_dec).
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

(** What the program made of a request and of a response that it sent on:
    the message that [relay_req] and [relay_resp] give, of a request whose
    target may be served and of a response that is of use. All that
    RefEntries says of forwarded messages follows from these. *)
Definition forwarded_as q b := FwdReq Should gateway q b /\ relay_req gateway q = Some b /\ RefEntries.taken q = true.
Definition passed_as m u r := exists a last, relay_resp gateway m u = Some a /\ unusable m u = false /\ r = relayed_as last a.
(** A final response goes out after the request has been read whole. *)
Definition whole_for s i q r := interim (rsp_status r) = false -> nth_error (s_log s) i = Some (Took q).

(** The responses read from the octets [x] of a connection, one after the
    other from the first octet on; [z] is what is left. *)
Inductive heard e m x : list response -> bytes -> Prop :=
| HE_none : heard e m x [] x
| HE_next l y r z k : heard e m x l y -> ClientSays RoleProxy e m y (CRead r z k) -> heard e m x (l ++ [r]) z.
Lemma heard_more m x l z e y : heard EOpen m x l z -> heard e m (x ++ y) l (z ++ y).
Proof.
  induction 1 as [|l z r z' k _ IH S]; [constructor|]. eapply HE_next; [exact IH|]. apply (client_keeps _ _ e _ _ _ _ _ y S). discriminate.
Qed.
Definition spoke k := forall q', c_sent k = [q'] -> heard (c_end k) (req_method q') (c_all k) (map snd (c_got k)) (c_in k).

Record Linked w : Prop := {
  lk_requests : forall c i k, nth_error (w_ups w) c = Some (i,k) ->
    c_sent k = [] \/ exists q q', c_sent k = [q'] /\ seen w i q /\ forwarded_as q q';
  lk_replies : forall i h r, said_at (w_srv w) i h r ->
    match w_org w i h with
    | None => own_answer r
    | Some (c,n) => exists k q q' u, nth_error (w_ups w) c = Some (i,k) /\ seen w i q /\ c_sent k = [q'] /\
        nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r /\ forwarded_as q q' /\
        passed_as (req_method q) u r /\ whole_for (w_srv w) i q r
    end;
  (* each request is sent upstream at most once *)
  lk_once : NoDup (map fst (w_ups w));
  lk_heard : forall c i k, nth_error (w_ups w) c = Some (i,k) -> spoke k }.

Definition world0 := mkWorld sfresh [] [] (fun _ _ => None).
(** [reaches w0 w]: the execution goes on from [w0] to [w]. *)
Inductive reaches (w0 : world) : world -> Prop :=
| RL_start : reaches w0 w0
| RL_down w s' org : reaches w0 w -> SStep hop (w_srv w) s' -> careful (w_srv w) s' ->
    (forall i h r, said_at (w_srv w) i h r -> said_at s' i h r /\ org i h = w_org w i h) ->
    (forall i q, seen w i q -> seen (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) i q) ->
    Linked (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) -> reaches w0 (mkWorld s' (w_srv w :: w_past w) (w_ups w) org)
| RL_open w i : reaches w0 w ->
    Linked (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w)) ->
    reaches w0 (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w))
| RL_up w l i k k' m : reaches w0 w -> w_ups w = l ++ (i,k) :: m -> KStep upc k k' ->
    Linked (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)) ->
    reaches w0 (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)).

Arguments RL_start {w0}.
Arguments RL_down {w0}.
Arguments RL_open {w0}.
Arguments RL_up {w0}.

Lemma linked_start : Linked world0.
Proof.
  constructor; cbn.
  - intros [|c]; discriminate.
  - intros i h r (g & G & _). destruct i; discriminate.
  - constructor.
  - intros [|c]; discriminate.
Qed.
Lemma reaches_trans w0 w1 w2 : reaches w0 w1 -> reaches w1 w2 -> reaches w0 w2.
Proof. intros A. induction 1; [exact A|now apply RL_down|now apply RL_open|eapply RL_up; eassumption]. Qed.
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

(** ** What went over the wires
    The octets of an execution, on the downstream connection and on each
    upstream one.  The number of an upstream connection is the number of
    the request it was opened for. *)
Record upwire := mkUp { u_sent : bytes; u_came : bytes; u_end : ending }.
Record wires := mkWires { d_came : bytes; d_end : ending; d_sent : bytes; d_ups : list (nat * upwire) }.
Definition wire_of (p : nat * cconn) := (fst p, mkUp (c_out (snd p)) (c_all (snd p)) (c_end (snd p))).
Definition wires_of w := mkWires (s_all (w_srv w)) (s_end (w_srv w)) (s_out (w_srv w)) (map wire_of (w_ups w)).
Fixpoint on_last {A} (f : A -> A) l := match l with [] => [] | [a] => [f a] | a :: l => a :: on_last f l end.
Lemma on_last_app {A} (f : A -> A) l a : on_last f (l ++ [a]) = l ++ [f a].
Proof. induction l as [|b l IH]; [reflexivity|]. cbn [app on_last]. rewrite IH. now destruct l. Qed.
Definition open_up W := mkWires (d_came W) (d_end W) (d_sent W) (d_ups W ++ [(length (d_ups W), mkUp [] [] EOpen)]).
Definition last_up f W := mkWires (d_came W) (d_end W) (d_sent W) (on_last (fun p => (fst p, f (snd p))) (d_ups W)).

(** What can be seen of the program from outside.  [NotOpened] is an attempt
    to open a connection that fails: a connection that ends with nothing
    sent. *)
Inductive event := Came (y : bytes) | Ended (e : ending) | Put (w : bytes)
| Opened | NotOpened | UpPut (w : bytes) | UpCame (y : bytes) | UpEnded (e : ending).
Definition log1 W ev := match ev with
  | Came y => mkWires (d_came W ++ y) (d_end W) (d_sent W) (d_ups W)
  | Ended e => mkWires (d_came W) e (d_sent W) (d_ups W)
  | Put w => mkWires (d_came W) (d_end W) (d_sent W ++ w) (d_ups W)
  | Opened => open_up W
  | NotOpened => last_up (fun u => mkUp (u_sent u) (u_came u) ELost) (open_up W)
  | UpPut w => last_up (fun u => mkUp (u_sent u ++ w) (u_came u) (u_end u)) W
  | UpCame y => last_up (fun u => mkUp (u_sent u) (u_came u ++ y) (u_end u)) W
  | UpEnded e => last_up (fun u => mkUp (u_sent u) (u_came u) e) W end.
Definition ledger (t : list event) := fold_left log1 t (mkWires [] EOpen [] []).

(** [tells order report ev]: the report is an answer to the order, and [ev]
    is what happened. *)
Inductive tells : order -> report -> event -> Prop :=
| T_open : tells Dial Connected Opened
| T_refused : tells Dial Unreachable NotOpened
| T_put w n : n <= length w -> tells (WriteDown w) (SentDown n) (Put (firstn n w))
| T_up_put w n : n <= length w -> tells (WriteUp w) (SentUp n) (UpPut (firstn n w))
| T_up_lost w : tells (WriteUp w) (UpEnds ELost) (UpEnded ELost)
| T_came y : tells ReadDown (FromDown y) (Came y)
| T_ended e : e <> EOpen -> tells ReadDown (DownEnds e) (Ended e)
| T_up_came y : tells ReadUp (FromUp y) (UpCame y)
| T_up_ended e : e <> EOpen -> tells ReadUp (UpEnds e) (UpEnded e).

(** While a request waits for its connection the relation has it already. *)
Definition shown ph W := match ph with Calling _ _ _ _ => open_up W | _ => W end.

Ltac wired := let W := fresh "W" in let E := fresh "E" in intros W E; cbn [shown r_phase snd] in *;
  first [rewrite <- E|idtac]; unfold wires_of; cbn; rewrite ?map_app; reflexivity.
Ltac wiredk H := let W := fresh "W" in let E := fresh "E" in intros W E; cbn [shown r_phase snd] in *;
  rewrite <- E; unfold wires_of; cbn; rewrite !map_app; cbn [map]; rewrite H; reflexivity.

(** ** Steps that keep the record
    They are the same from any state in which the record is right. *)
Section From.
Variable from : world.
Hypothesis Ok0 : Linked from.
Local Abbreviation relays := (reaches from).
Theorem reaches_linked w : relays w -> Linked w.
Proof. destruct 1; assumption. Qed.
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

Lemma whole_on s s' i q r : SStep hop s s' -> whole_for s i q r -> whole_for s' i q r.
Proof. intros S W I. destruct (HFLimits.sstep_log _ _ _ S) as [->|(a & ->)]; [auto|]. rewrite nth_error_app1; [auto|]. eapply nth_lt. exact (W I). Qed.

Section Down.
Variables (s s' : sconn) (past : list sconn) (ups : list (nat * cconn)) (org : nat -> nat -> option (nat * nat)).
Let w := mkWorld s past ups org.
Hypothesis R : relays w.
Hypothesis S : SStep hop s s'.
Hypothesis Ca : careful s s'.
Hypothesis Sn : forall org' i q, seen w i q -> seen (mkWorld s' (s :: past) ups org') i q.

Lemma down_quiet : vgroups s' = vgroups s -> relays (mkWorld s' (s :: past) ups org).
Proof.
  intros V. destruct (reaches_linked _ R) as [A B C H4]. apply (RL_down w); [exact R|exact S|exact Ca|intros i h r H; split; [unfold said_at; rewrite V; exact H|reflexivity]|exact (Sn org)|].
  assert (E : forall i h r, said_at s' i h r -> said_at s i h r) by (unfold said_at; rewrite V; auto).
  constructor; cbn [w_srv w_past w_ups w_org].
  - intros c i k N. destruct (A c i k N) as [Z|(q & q' & Z & O & F)]; [auto|right]. exists q,q'. split; [exact Z|]. split; [now apply Sn|exact F].
  - intros i h r H. specialize (B i h r (E _ _ _ H)). cbn [w w_ups w_org] in B. destruct (org i h) as [[c n]|]; [|exact B].
    destruct B as (k & q & q' & u & N & O & Z & G & F & F' & Pa & Wh). exists k,q,q',u. split; [exact N|]. split; [now apply Sn|]. do 5 (split; [assumption|]). exact (whole_on _ _ _ _ _ S Wh).
  - exact C.
  - exact H4.
Qed.

Definition put i h src : nat -> nat -> option (nat * nat) := fun i' h' => if (i' =? i) && (h' =? h) then src else org i' h'.
Definition sourced past' i src r :=
  match src with
  | None => own_answer r
  | Some (c,n) => exists k q q' u, nth_error ups c = Some (i,k) /\ seen (mkWorld s' past' ups org) i q /\ c_sent k = [q'] /\
      nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r /\ forwarded_as q q' /\
      passed_as (req_method q) u r /\ whole_for s' i q r
  end.
Lemma down_says g pre r src :
  vgroups s = g ++ (match pre with [] => [] | _ => [map fst pre] end) ->
  vgroups s' = g ++ [map (@fst response bytes) pre ++ [r]] -> sourced (s :: past) (length g) src r ->
  relays (mkWorld s' (s :: past) ups (put (length g) (length pre) src)).
Proof.
  intros V V' Src. destruct (reaches_linked _ R) as [A B C H4].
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
  apply (RL_down w); [exact R|exact S|exact Ca| |exact (Sn _)|].
  - intros i h r0 H. cbn [w w_srv w_org] in *. split.
    { destruct H as (g0 & G & H). rewrite V in G. destruct (Nat.lt_ge_cases i (length g)) as [L|L].
      - rewrite nth_error_app1 in G by exact L. exists g0. rewrite V', nth_error_app1 by exact L. auto.
      - rewrite nth_error_app2 in G by exact L. destruct pre as [|p pre]; [destruct (i - length g); discriminate|].
        destruct (i - length g) as [|[|?]] eqn:D; try discriminate. injection G as <-. exists (map fst (p :: pre) ++ [r]).
        rewrite V', nth_error_app2, D by exact L. split; [reflexivity|]. apply nth_lt in H as Lh. now rewrite nth_error_app1. }
    apply Pt. destruct (Nat.eq_dec i (length g)) as [->|]; [|auto]. destruct (Nat.eq_dec h (length pre)) as [->|]; [destruct (Nw _ H)|auto].
  - constructor; cbn [w_srv w_past w_ups w_org].
    + intros c i k N. destruct (A c i k N) as [Z|(q & q' & Z & O & F)]; [auto|right]. exists q,q'. split; [exact Z|]. split; [now apply Sn|exact F].
    + intros i h r0 H. destruct (E _ _ _ H) as [[H0 D]|(-> & -> & ->)].
      * rewrite (Pt _ _ D). specialize (B i h r0 H0). cbn [w w_ups w_org] in B. destruct (org i h) as [[c n]|]; [|exact B].
        destruct B as (k & q & q' & u & N & O & Z & G & F & F' & Pa & Wh). exists k,q,q',u. split; [exact N|]. split; [now apply Sn|]. do 5 (split; [assumption|]). exact (whole_on _ _ _ _ _ S Wh).
      * unfold put. rewrite !Nat.eqb_refl. exact Src.
    + exact C.
    + exact H4.
Qed.
End Down.

Lemma up_same s past l i k k' org : relays (mkWorld s past (l ++ [(i,k)]) org) -> KStep upc k k' ->
  c_sent k' = c_sent k -> (exists new, c_got k' = c_got k ++ new) -> (spoke k -> spoke k') -> relays (mkWorld s past (l ++ [(i,k')]) org).
Proof.
  intros R S Es [new Eg] Hd. destruct (reaches_linked _ R) as [A B C H4]. cbn [w_srv w_past w_ups w_org] in *.
  apply (RL_up _ l i k k' [] R eq_refl S). constructor; cbn [w_srv w_past w_ups w_org].
  - intros c j k0 N. destruct (nth_swap _ _ (i,k) _ _ _ N) as [[-> D]|[_ N']]; [|exact (A c j k0 N')].
    injection D as -> ->. rewrite Es. apply (A (length l) i k). rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
  - intros j h r H. specialize (B j h r H). destruct (org j h) as [[c n]|]; [|exact B].
    destruct B as (k0 & q & q' & u & N & O & Z & G & F).
    destruct (nth_swap _ _ (i,k') _ _ _ N) as [[-> D]|[_ N']]; [|exists k0,q,q',u; auto 6].
    injection D as -> ->. exists k',q,q',u. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
    split; [exact O|]. split; [congruence|]. split; [|exact F]. rewrite Eg, nth_error_app1; [exact G|]. apply nth_error_Some. congruence.
  - rewrite map_app in *. exact C.
  - intros c j k0 N. destruct (nth_swap _ _ (i,k) _ _ _ N) as [[-> D]|[_ N']]; [|exact (H4 c j k0 N')].
    injection D as -> ->. apply Hd. apply (H4 (length l) i k). rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
Qed.
Lemma up_begin s past l i org q q' u c : relays (mkWorld s past l org) -> ~ In i (map fst l) ->
  seen (mkWorld s past l org) i q -> forwarded_as q q' -> ReqOctets strict u q' c ->
  relays (mkWorld s past (l ++ [(i,mkCconn [] [] EOpen [q'] [q'] [] [] u (if says_close (req_fields q') then MQuiet else MSend))]) org).
Proof.
  intros R N O F U. pose proof (reaches_linked _ R) as [A B C H4]. cbn [w_srv w_past w_ups w_org] in *.
  assert (Nd : NoDup (map (@fst nat cconn) (l ++ [(i,cfresh)]))).
  { rewrite map_app. cbn [map fst]. apply (Permutation_NoDup (Permutation_cons_append (map fst l) i)). now constructor. }
  assert (B' : forall k0, forall j h r, said_at s j h r -> match org j h with
    | None => own_answer r
    | Some (c0,n) => exists k p p' u0, nth_error (l ++ [(i,k0)]) c0 = Some (j,k) /\ seen (mkWorld s past (l ++ [(i,k0)]) org) j p /\ c_sent k = [p'] /\
        nth_error (c_got k) n = Some (0,u0) /\ FwdResp Should gateway (req_method p) u0 r /\ forwarded_as p p' /\
        passed_as (req_method p) u0 r /\ whole_for s j p r end).
  { intros k0 j h r H. specialize (B j h r H). destruct (org j h) as [[c0 n]|]; [|exact B].
    destruct B as (k & p & p' & u0 & N0 & O0 & X). exists k,p,p',u0. split; [|split; [exact O0|exact X]].
    rewrite nth_error_app1; [exact N0|]. apply nth_error_Some. congruence. }
  assert (H4' : forall k0, spoke k0 -> forall c0 j k, nth_error (l ++ [(i,k0)]) c0 = Some (j,k) -> spoke k).
  { intros k0 K0 c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (H4 c1 j k H)|].
    injection H as _ <-. exact K0. }
  assert (R1 : relays (mkWorld s past (l ++ [(i,cfresh)]) org)).
  { apply (RL_open _ i R). constructor; cbn [w_srv w_past w_ups w_org]; [|apply B'|exact Nd|apply H4'; intros ? [=]].
    intros c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (A c1 j k H)|].
    injection H as <- <-. left. reflexivity. }
  assert (K : KStep upc cfresh (mkCconn [] [] EOpen [q'] [q'] [] [] u (if says_close (req_fields q') then MQuiet else MSend))).
  { apply (K_start upc cfresh q' u c eq_refl eq_refl eq_refl U); [intros D; discriminate|reflexivity]. }
  apply (RL_up _ l i cfresh _ [] R1 eq_refl K). constructor; cbn [w_srv w_past w_ups w_org]; [|apply B'|rewrite map_app in *; exact Nd|apply H4'; intros ? _; constructor].
  intros c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (A c1 j k H)|].
  injection H as <- <-. right. exists q,q'. auto.
Qed.

(** ** The downstream connection *)
Definition idle a x e l g o w := mkSconn a x e l Reading false (length l) g o w WOpen [].
Definition busy a x e l g o w q p := mkSconn a x e l (Bodying q) false (length l) g o w WOpen p.
Lemma quiet_care s s' : s_log s' = s_log s -> s_said s' = s_said s -> s_pre s' = s_pre s -> s_mode s' = s_mode s \/ s_mode s' = Halted -> careful s s'.
Proof. intros L S P M. apply RefWalk.careful_quiet; auto. now apply RefWalk.begun_same. Qed.
Local Abbreviation all_taken := RefWalk.all_taken.
Lemma head_care a x e l g o q : length g = length l -> all_taken l -> careful (idle a x e l g o []) (busy a x e l g o [] q []).
Proof.
  intros Lg T. assert (F : RefWalk.finished (idle a x e l g o []) (busy a x e l g o [] q []) = []).
  { unfold RefWalk.finished. cbn [idle busy s_said s_pre]. now rewrite RefWalk.skip_all. }
  constructor.
  - exact (proj1 (HFLimits.refusal_quiet _ (idle a x e l g o []) (busy a x e l g o [] q []) eq_refl)).
  - now apply dec_same.
  - rewrite F. intros ? ? [].
  - rewrite F. intros ? ? [].
  - intros _. repeat split. exact T.
  - now apply RefWalk.unsaid.
Qed.
Definition good_pre m (p : list (response * bytes)) := Forall (fun e =>
  RspOctets rstrict m (snd e) (fst e) CKeep /\ interim (rsp_status (fst e)) = true /\ says_close (rsp_fields (fst e)) = false) p.
Lemma good_final m p : good_pre m p -> pre_final p = false.
Proof. unfold pre_final. induction 1 as [|e p (_ & I & _) _ IH]; [reflexivity|]. cbn [existsb]. now rewrite I. Qed.
Lemma good_wrote m up p r w k : good_pre m p -> RspOctets rstrict m w r k -> interim (rsp_status r) = false ->
  (rsp_status r = 101 -> up = true) -> Wrote m up (map fst p ++ [r]) (pre_text p ++ w) false k.
Proof.
  intros G W I J. induction G as [|[r0 t] p (O & N & C) _ IH]; [now apply W_final|].
  cbn [map fst List.app]. unfold pre_text in *. cbn [map concat snd]. rewrite <- app_assoc. eapply W_interim; eassumption.
Qed.

Lemma answer_step a x e l en md due g o pre r w k (cl : bool) :
  Replied en (map fst pre ++ [r]) (pre_text pre ++ w) k -> k <> CTunnel -> (k = CClose -> cl = true) -> (due = true -> cl = true) ->
  (cl = true -> says_close (rsp_fields r) = true) -> pre_final pre = false ->
  SStep hop (mkSconn a x e (l ++ [en]) md due (length l) g o [] WOpen pre)
    (mkSconn a x e (l ++ [en]) (if cl then Halted else md) due (S (length l)) (g ++ [map fst pre ++ [r]]) o w (if cl then WLast else WOpen) []).
Proof.
  intros Rp T C D Sc P.
  apply (W_answer hop (mkSconn a x e (l ++ [en]) md due (length l) g o [] WOpen pre) en [r] w k cl eq_refl eq_refl (idx l en) Rp T C);
    cbn [s_due s_pre].
  - intros E _. auto.
  - intros _ E. destruct cl; [|discriminate]. rewrite last_last. auto.
  - discriminate.
  - rewrite P. discriminate.
Qed.

Lemma take_care s a x e z l g o q pre md due : all_taken l -> pre_final pre = false -> length g = length l ->
  s = idle a x e l g o [] /\ pre = [] \/ s = busy a x e l g o [] q pre -> careful s (mkSconn a z e (l ++ [Took q]) md due (length l) g o [] WOpen pre).
Proof.
  intros T P Lg Sh. set (t := mkSconn _ _ _ _ _ _ _ _ _ _ _ _).
  assert (F : RefWalk.finished s t = []).
  { unfold RefWalk.finished. destruct Sh as [(-> & ->)| ->]; unfold t; cbn [idle busy s_said s_pre]; rewrite RefWalk.skip_all; [reflexivity|now rewrite P]. }
  constructor.
  - intros b B. assert (E : s_log s = l) by (destruct Sh as [(-> & _)| ->]; reflexivity). rewrite E in B. unfold t in B. cbn [s_log] in B. apply app_inv_head in B. injection B as <-. exact I.
  - apply dec_same. destruct Sh as [(-> & ->)| ->]; reflexivity.
  - rewrite F. intros ? ? [].
  - rewrite F. intros ? ? [].
  - intros N. destruct Sh as [(-> & _)| ->]; [repeat split; exact T|now destruct N].
  - apply RefWalk.unsaid. destruct Sh as [(-> & _)| ->]; reflexivity.
Qed.
Lemma answer_care a x e l en md due g o pre r w (cl : bool) : pre_final pre = false ->
  (forall q, en = Took q -> (cl = true \/ says_close (rsp_fields r) = false /\ says_close (req_fields q) = false) /\
    (says_close (req_fields q) = true -> says_close (rsp_fields r) = true)) ->
  (forall st m, en = Refused st m -> pre = [] /\ RefWalk.brief r) ->
  careful (mkSconn a x e (l ++ [en]) md due (length l) g o [] WOpen pre)
    (mkSconn a x e (l ++ [en]) (if cl then Halted else md) due (S (length l)) (g ++ [map fst pre ++ [r]]) o w (if cl then WLast else WOpen) []).
Proof.
  intros P C Ba. set (s := mkSconn _ _ _ _ _ _ _ _ _ _ _ _). set (t := mkSconn _ _ _ _ _ _ (S _) _ _ _ _ _).
  assert (F : RefWalk.finished s t = match en with Took q => [(q,r)] | _ => [] end).
  { unfold RefWalk.finished, s, t. cbn [s_said s_pre s_log s_done]. now rewrite RefWalk.skip_app, P, idx, last_last. }
  constructor.
  - exact (proj1 (HFLimits.refusal_quiet _ s t eq_refl)).
  - now apply dec_nil.
  - rewrite F. intros q r0 J. destruct en as [q1| |]; try destruct J as [J|[]]; try contradiction. injection J as <- <-.
    destruct (proj1 (C _ eq_refl)) as [->|X]; [left; discriminate|now right].
  - rewrite F. intros q r0 J. destruct en as [q1| |]; try destruct J as [J|[]]; try contradiction. injection J as <- <-. exact (proj2 (C _ eq_refl)).
  - intros N. destruct N. apply RefWalk.begun_same; [reflexivity|]. unfold t. cbn [s_mode]. destruct cl; auto.
  - intros st m g0 N E. unfold s, t in N, E. cbn [s_log s_done s_said] in N, E. rewrite idx in N. injection N as N. apply app_inv_head in E. injection E as <-.
    destruct (Ba _ _ N) as [-> B]. exists r. split; [reflexivity|exact B].
Qed.

Lemma vg_idle a x e l g o w : vgroups (idle a x e l g o w) = g ++ [].
Proof. reflexivity. Qed.

Section Answering.
Variables (a x : bytes) (e : ending) (l : list entry) (g : list (list response)) (o : bytes) (past : list sconn) (ups : list (nat * cconn)) (org : nat -> nat -> option (nat * nat)).
Hypothesis Lg : length g = length l.
Hypothesis At : all_taken l.

(** The whole request is taken and answered. *)
Lemma answer_taken s q z c pre r w (cl : bool) src :
  relays (mkWorld s past ups org) ->
  (s = idle a x e l g o [] /\ pre = [] /\ past_ok (fun _ => False) (length l) past \/ s = busy a x e l g o [] q pre /\ past_ok (eq q) (length l) past) ->
  Req lenient_req x q z c -> (cl = false -> MayGoOn true q c) -> good_pre (req_method q) pre ->
  RspOctets rstrict (req_method q) w r (if cl then CClose else CKeep) -> says_close (rsp_fields r) = cl ->
  interim (rsp_status r) = false -> rsp_status r <> 101 ->
  (forall s' past', (forall i p, seen (mkWorld s past ups org) i p -> seen (mkWorld s' past' ups org) i p) -> seen (mkWorld s' past' ups org) (length l) q ->
    nth_error (s_log s') (length l) = Some (Took q) -> sourced s' ups org past' (length l) src r) ->
  exists past' org', relays (mkWorld (if cl then mkSconn a z e (l ++ [Took q]) Halted true (S (length l)) (g ++ [map fst pre ++ [r]]) o w WLast []
     else idle a z e (l ++ [Took q]) (g ++ [map fst pre ++ [r]]) o w) past' ups org') /\ past_ok (fun _ => False) (length (l ++ [Took q])) past'.
Proof.
  intros R Sh Rq Go Gp Oc Sc I J Src.
  set (md := if cl then Halted else Reading).
  set (t := mkSconn a z e (l ++ [Took q]) md cl (length l) g o [] WOpen pre).
  assert (Md : md = Halted \/ (md = Reading /\ MayGoOn true q c)) by (unfold md; destruct cl; auto).
  assert (T : SStep hop s t).
  { assert (En : Ends hop e x (Took q) md cl).
    { apply E_took; [intros N; destruct cl; [reflexivity|]; exfalso; apply N; exact (proj2 (Go eq_refl))|unfold md; intros ->; reflexivity]. }
    destruct Sh as [(-> & -> & _)|(-> & _)].
    - apply (W_take hop (idle a x e l g o []) (Took q) md z cl eq_refl); [exact (R1_take _ _ _ _ _ _ _ _ Rq Md)|exact En].
    - apply (W_take hop (busy a x e l g o [] q pre) (Took q) md z cl eq_refl); [exact (R1_rest _ _ _ _ _ _ _ _ Rq Md)|exact En]. }
  assert (Ls : s_log s = l) by (destruct Sh as [(-> & _)|(-> & _)]; reflexivity).
  assert (P0 : past_ok (eq q) (length l) (s :: past)).
  { intros s0 [<-|H].
    - right. rewrite Ls. split; [reflexivity|]. destruct Sh as [(-> & _)|(-> & _)]; [discriminate|]. intros q0 E. now injection E.
    - destruct Sh as [(_ & _ & P)|(_ & P)]; destruct (P s0 H) as [L|[L M]]; auto. right. split; [exact L|]. intros q0 E. destruct (M q0 E). }
  assert (Vs : vgroups t = vgroups s) by (destruct Sh as [(-> & -> & _)|(-> & _)]; reflexivity).
  assert (S1 : forall org' i p, seen (mkWorld s past ups org) i p -> seen (mkWorld t (s :: past) ups org') i p).
  { intros org' i p. apply (seen_take s t past ups ups org org' i p q); rewrite Ls; [reflexivity|exact P0]. }
  assert (T1 : careful s t).
  { apply (take_care s a x e z l g o q pre md cl At (good_final _ _ Gp) Lg). destruct Sh as [(-> & -> & _)|(-> & _)]; auto. }
  assert (R1 : relays (mkWorld t (s :: past) ups org)) by (apply (down_quiet s t past ups org R T T1 S1 Vs)).
  set (u := mkSconn a z e (l ++ [Took q]) (if cl then Halted else md) cl (S (length l)) (g ++ [map fst pre ++ [r]]) o w (if cl then WLast else WOpen) []).
  assert (U : SStep hop t u).
  { apply (answer_step a z e l (Took q) md cl g o pre r w (if cl then CClose else CKeep) cl).
    - exists false. apply good_wrote; [exact Gp|exact Oc|exact I|intros E; contradiction].
    - destruct cl; discriminate.
    - destruct cl; [reflexivity|discriminate].
    - auto.
    - congruence.
    - exact (good_final _ _ Gp). }
  assert (U1 : careful t u).
  { apply answer_care; [exact (good_final _ _ Gp)| |discriminate]. intros q0 [= <-]. destruct cl; [auto|]. pose proof (persists_close _ _ _ _ (proj2 (Go eq_refl))) as Qq. rewrite Qq. split; [auto|discriminate]. }
  assert (S2 : forall org' i p, seen (mkWorld t (s :: past) ups org) i p -> seen (mkWorld u (t :: s :: past) ups org') i p)
    by (intros org' i p; now apply seen_same).
  assert (Now : seen (mkWorld u (t :: s :: past) ups org) (length l) q).
  { left. cbn. rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity. }
  assert (R2 : relays (mkWorld u (t :: s :: past) ups (put org (length g) (length pre) src))).
  { apply (down_says t u (s :: past) ups org R1 U U1 S2 g pre r src).
    - unfold t, vgroups. cbn [s_said s_pre]. now destruct pre.
    - unfold u, vgroups. cbn [s_said s_pre]. apply app_nil_r.
    - rewrite Lg. apply Src; [|exact Now|]; [|unfold u; cbn [s_log]; rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity]. intros i p H. apply S2, S1, H. }
  exists (t :: s :: past), (put org (length g) (length pre) src). split.
  - unfold u, md in R2. destruct cl; [exact R2|]. unfold idle. rewrite length_app. cbn [length]. rewrite Nat.add_1_r. exact R2.
  - intros s0 [<-|H]; [right; split; [reflexivity|]; unfold t, md; cbn [s_mode]; destruct cl; discriminate|].
    rewrite length_app. cbn [length]. destruct (P0 s0 H) as [L|[L _]]; left; lia.
Qed.

(** A message that is refused. *)
Lemma answer_refused st : relays (mkWorld (idle a x e l g o []) past ups org) -> past_ok (fun _ => False) (length l) past ->
  server_says RefCore.reader e x = SRefuse (Some st) ->
  exists w' m, relays w' /\ s_left (w_srv w') = rser (bare_answer st) /\ s_write (w_srv w') = WLast /\ wires_of w' = wires_of (mkWorld (idle a x e l g o []) past ups org) /\
    w_ups w' = ups /\ s_all (w_srv w') = a /\ s_in (w_srv w') = x /\ s_log (w_srv w') = l ++ [Refused st m] /\ s_said (w_srv w') = g ++ [[bare_answer st]] /\ s_pre (w_srv w') = [].
Proof.
  intros R P E. set (s := idle a x e l g o []) in *.
  destruct (RefMethod.refusal_method x st) as (m & M & Me). pose proof (server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as H.
  rewrite E in H. destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-.
  assert (B : ReqBegun Should x).
  { destruct (begun_dec Should x) as [D|[->|[_ ->]]]; [exact D|destruct e; discriminate|destruct e; discriminate]. }
  set (t := mkSconn a x e (l ++ [Refused st m]) Halted true (length l) g o [] WOpen []).
  assert (T : SStep hop s t).
  { apply (W_take hop s (Refused st m) Halted x true eq_refl).
    - apply R1_refuse; [exists x,[],e; rewrite app_nil_r; auto|left; auto].
    - apply E_stops. split; [exact H|]. split; [exact M|]. split; [|exact B].
      intros D. destruct I as [I|[I|[I|[]]]]; subst st; discriminate. }
  assert (S1 : forall org' i p, seen (mkWorld s past ups org) i p -> seen (mkWorld t (s :: past) ups org') i p).
  { intros org' i p [N|(I0 & s0 & J0 & T0 & M0)]; unfold here, history in *; cbn in *.
    - left. cbn. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
    - destruct J0 as [<-|J0]; [discriminate|]. destruct (P s0 J0) as [L|[_ B0]]; [lia|destruct (B0 _ M0)]. }
  assert (T1 : careful s t).
  { constructor.
    - intros b B0. cbn [s t idle s_log s_in] in B0 |- *. apply app_inv_head in B0. injection B0 as <-. exact Me.
    - now apply dec_same.
    - unfold RefWalk.finished, s, t. cbn [idle s_said s_pre]. rewrite RefWalk.skip_all. intros ? ? [].
    - unfold RefWalk.finished, s, t. cbn [idle s_said s_pre]. rewrite RefWalk.skip_all. intros ? ? [].
    - unfold RefWalk.begun, RefWalk.fresh_entry, s, t. cbn [idle s_mode s_log]. rewrite RefWalk.skip_app. intros []. reflexivity.
    - now apply RefWalk.unsaid. }
  assert (R1 : relays (mkWorld t (s :: past) ups org)) by (apply (down_quiet s t past ups org R T T1 S1 eq_refl)).
  set (u := mkSconn a x e (l ++ [Refused st m]) Halted true (S (length l)) (g ++ [[bare_answer st]]) o (rser (bare_answer st)) WLast []).
  assert (U : SStep hop t u).
  { apply (answer_step a x e l (Refused st m) Halted true g o [] (bare_answer st) _ CClose true).
    - exists (bare_answer st), false. split; [reflexivity|]. split; [reflexivity|exact (bare_wrote m false st I)].
    - discriminate.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (U1 : careful t u) by exact (answer_care a x e l (Refused st m) Halted true g o [] (bare_answer st) _ true eq_refl ltac:(discriminate) ltac:(intros ? ? _; repeat split)).
  assert (R2 : relays (mkWorld u (t :: s :: past) ups (put org (length g) 0 None))).
  { apply (down_says t u (s :: past) ups org R1 U U1 ltac:(intros org' i p; now apply seen_same) g [] (bare_answer st) None).
    - reflexivity.
    - unfold u, vgroups. cbn [s_said s_pre]. apply app_nil_r.
    - right. eauto. }
  eexists. exists m. split; [exact R2|]. repeat split.
Qed.

(** The header section alone is answered, and the connection ends. *)
Lemma answer_early q st : relays (mkWorld (idle a x e l g o []) past ups org) -> past_ok (fun _ => False) (length l) past ->
  HeadOf x q -> In st [403;417;501;502] -> relay_dec (req_head q) (reject_response (req_method q) st) ->
  exists w', relays w' /\ s_left (w_srv w') = rser (reject_response (req_method q) st) /\ s_write (w_srv w') = WLast /\ wires_of w' = wires_of (mkWorld (idle a x e l g o []) past ups org) /\
    w_ups w' = ups /\ s_all (w_srv w') = a /\ s_in (w_srv w') = x /\ s_log (w_srv w') = l /\ s_said (w_srv w') = g /\ s_pre (w_srv w') = [(reject_response (req_method q) st,rser (reject_response (req_method q) st))].
Proof.
  intros R P H I Dc. set (s := idle a x e l g o []) in *. set (r := reject_response (req_method q) st).
  set (t := busy a x e l g o [] q []).
  assert (T : SStep hop s t) by exact (W_pass hop s (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)).
  assert (R1 : relays (mkWorld t (s :: past) ups org)) by (apply (down_quiet s t past ups org R T (head_care a x e l g o q Lg At) ltac:(intros org' i p; now apply seen_same) eq_refl)).
  set (u := mkSconn a x e l Halted false (length l) g o (rser r) WLast [(r,rser r)]).
  assert (U : SStep hop t u).
  { apply (W_early hop t q r (rser r) CClose true eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 (proxy_error_wire _ _ I))).
    - discriminate.
    - intros X. exfalso. destruct I as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
    - reflexivity.
    - intros _. split; [intros _ _; reflexivity|discriminate]. }
  assert (R2 : relays (mkWorld u (t :: s :: past) ups (put org (length g) 0 None))).
  { assert (F : RefWalk.finished t u = [(q,r)]).
    { unfold RefWalk.finished, t, u. cbn [busy s_said s_pre s_mode]. rewrite RefWalk.skip_all.
      replace (pre_final [(r,rser r)]) with true by (destruct I as [<-|[<-|[<-|[<-|[]]]]]; reflexivity). reflexivity. }
    assert (U1 : careful t u).
    { constructor.
      - exact (proj1 (HFLimits.refusal_quiet _ t u eq_refl)).
      - intros q0 r0 t0 [= <-] [= <- _] _. exact Dc.
      - rewrite F. intros ? ? _. left. discriminate.
      - rewrite F. intros q0 r0 [[= <- <-]|[]] _. reflexivity.
      - intros []. reflexivity.
      - now apply RefWalk.unsaid. }
    apply (down_says t u (s :: past) ups org R1 U U1 ltac:(intros org' i p; now apply seen_same) g [] r None).
    - reflexivity.
    - reflexivity.
    - left. exists (req_method q), st. auto. }
  eexists. split; [exact R2|]. repeat split.
Qed.
End Answering.

Lemma local_cases e x w : proxy_in e x = Local w ->
  (exists q z c st, Req lenient_req x q z c /\ In st [403;417;501;502] /\ server_says RefCore.reader e x = SRead q z c /\ forwardable q = false /\
     (expects_continue q = true -> st = 417) /\ (~ HFIngress.compatible q -> st = if expects_continue q then 417 else 403) /\ w = rser (reject_response (req_method q) st)) \/
  (exists st, server_says RefCore.reader e x = SRefuse (Some st) /\ w = rser (bare_answer st)).
Proof.
  unfold proxy_in. pose proof (server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as R.
  destruct (server_says _ _ _) as [q z k|[s|]| |] eqn:E; try discriminate.
  - assert (Q : Req lenient_req x q z k) by (inversion R; assumption).
    intros H. left. exists q,z,k.
    assert (Cp : eligible q = true -> HFIngress.compatible q).
    { intros L. apply RefPolicy.payload_compatible. unfold RefPolicy.connect_payload, eligible in *. destruct (RefPolicy.destination q); try discriminate. now destruct (bytes_eqb (req_method q) s_CONNECT). }
    destruct (expects_continue q) eqn:X; [|destruct (eligible q) eqn:L; [destruct (relay_req _ _) eqn:F; [discriminate|]|]]; injection H as <-; eexists; (split; [exact Q|]);
      (split; [|split; [reflexivity|split; [unfold forwardable; rewrite X, ?L, ?F; reflexivity|split; [|split; [|reflexivity]]]]]); try (cbn; tauto); try discriminate; auto.
  - intros [= <-]. right. eauto.
Qed.

Lemma early_cases x w : proxy_early x = Some w ->
  exists q st, HeadOf x q /\ In st [403;417;501;502] /\ relay_dec (req_head q) (reject_response (req_method q) st) /\ told_off q (HFStatus.to_resp (reject_response (req_method q) st)) /\ w = rser (reject_response (req_method q) st).
Proof.
  unfold proxy_early. destruct (preview x) as [q|] eqn:E; [|discriminate]. destruct (preview_sound _ _ E) as [H _].
  intros W. exists q. destruct (expects_continue q) eqn:X; [|destruct (bytes_eqb _ _) eqn:Y; [|discriminate]]; injection W as <-.
  - exists 417. split; [exact H|]. split; [cbn; auto|]. split; [exists q; auto|]. split; [left; auto|reflexivity].
  - apply bytes_eqb_eq in Y. exists 403. split; [exact H|]. split; [cbn; auto|]. split; [exists q; auto|]. split; [right; auto|reflexivity].
Qed.

(** ** Every run of the controller is one of the relation *)
Definition retired n (ups : list (nat * cconn)) := forall i k, In (i,k) ups -> i < n /\ c_mode k = MClosed.
Definition numbered (l : list entry) (ups : list (nat * cconn)) := (length ups = length l /\ all_taken l) /\ retired (length l) ups.
(** Reading upstream begins when the request is written, or when the
    connection is lost before that. *)
Definition fits q tail last ux ue left (got : list (nat * response)) ph :=
  ((ph = Calling q left tail last \/ ph = Asking q left tail last) /\ ux = [] /\ ue = EOpen /\ got = []) \/
  ph = Hearing q tail last ue ux /\ (left = [] \/ got = [] /\ ux = [] /\ ue = ELost).
Inductive tracks : relay -> world -> Prop :=
| TK_idle x e w a l g o past ups org : length g = length l -> past_ok (fun _ => False) (length l) past ->
    numbered l ups -> Story HFIngressRun.Open a x l g ups ->
    tracks (mkRelay x e w Listening) (mkWorld (idle a x e l g o w) past ups org)
| TK_busy x e w ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb : length g = length l -> past_ok (eq q) (length l) past ->
    numbered l ups ->
    Req lenient_req x q tail c -> last = px_close q c -> good_pre (req_method q) pre -> forwarded_as q b ->
    m = MSend \/ m = MQuiet -> fits q tail last ux ue left got ph ->
    Story HFIngressRun.Open a x l g ups -> proxy_in e x = Forward q u0 tail last -> ReqOctets strict u0 b cb -> v ++ left = u0 -> passed q got pre ->
    tracks (mkRelay x e w ph) (mkWorld (busy a x e l g o w q pre) past (ups ++ [(length l,mkCconn all ux ue [b] [b] got v left m)]) org)
| TK_over r w : r_phase r = Finishing -> retired (length (s_log (w_srv w))) (w_ups w) -> s_left (w_srv w) = r_out r -> s_write (w_srv w) = WLast \/ r_out r = [] /\ s_write (w_srv w) = WShut ->
    Closing (s_all (w_srv w)) (s_in (w_srv w)) (s_log (w_srv w)) (s_said (w_srv w)) (s_pre (w_srv w)) (w_ups w) -> tracks r w.

Lemma not_opened (l : list entry) (ups : list (nat * cconn)) : numbered l ups -> ~ In (length l) (map fst ups).
Proof. intros [_ H] I. apply in_map_iff in I as ((i & k) & E & I). cbn in E. subst i. destruct (H _ _ I). lia. Qed.
Lemma opened_more (l : list entry) q (ups : list (nat * cconn)) k0 : numbered l ups -> c_mode k0 = MClosed -> numbered (l ++ [Took q]) (ups ++ [(length l,k0)]).
Proof.
  intros [[L T] H] M. split; [split; [rewrite !length_app; cbn; lia|apply Forall_app; split; [exact T|repeat constructor; eauto]]|]. intros i k I. rewrite length_app. cbn. apply in_app_iff in I as [I|[I|[]]]; [destruct (H _ _ I); split; [lia|assumption]|injection I as <- <-; split; [lia|exact M]].
Qed.

Lemma idle_next x e a l g o past ups org : let r := mkRelay x e [] Listening in let w := mkWorld (idle a x e l g o []) past ups org in
  length g = length l -> past_ok (fun _ => False) (length l) past -> numbered l ups -> Story HFIngressRun.Open a x l g ups -> relays w ->
  exists w', relays w' /\ tracks (snd (relay_next r)) w' /\ forall W, wires_of w = shown (r_phase r) W -> wires_of w' = shown (r_phase (snd (relay_next r))) W.
Proof.
  intros r w Lg P B Sy R. unfold relay_next, r. cbn [r_out r_phase r_dend r_down].
  destruct (proxy_in e x) as [| |wire|q u tail last] eqn:E.
  - destruct (proxy_early x) as [wire|] eqn:Ea; cbn [snd].
    + destruct (early_cases _ _ Ea) as (q & st & H & St & Dc & Tf & ->).
      destruct (answer_early a x e l g o past ups org Lg (proj2 (proj1 B)) q st R P H St Dc) as (w' & R' & L & W & Wi & Eu & Ea' & Ei & El & Eg & Ep).
      exists w'. split; [exact R'|]. split; [apply TK_over; cbn; auto; [rewrite Eu, El; try rewrite length_app; intros i k I; destruct (proj2 B i k I); split; [lia|assumption]|rewrite Ea', Ei, El, Eg, Ep, Eu; now apply CL_early with (q := q)]|]. cbn [r_phase shown]. intros W0 <-. exact Wi.
    + exists w. split; [exact R|]. split; [now constructor|auto].
  - set (s' := mkSconn a x e l Halted false (length l) g o [] WShut []).
    assert (S : SStep hop (idle a x e l g o []) s') by (apply W_shut; discriminate).
    exists (mkWorld s' (idle a x e l g o [] :: past) ups org). split.
    + apply (down_quiet _ s' past ups org R S (quiet_care (idle a x e l g o []) s' eq_refl eq_refl eq_refl (or_intror eq_refl))); [|reflexivity]. intros org' i p. now apply seen_same.
    + split; [apply TK_over; cbn; auto; [exact (proj2 B)|now apply CL_end]|wired].
  - cbn [snd]. destruct (local_cases _ _ _ E) as [(q & z & c & st & Rq & St & Es & Nf & X4 & X5 & ->)|(st & Rf & ->)].
    + destruct (answer_taken a x e l g o past ups org Lg (proj2 (proj1 B)) (idle a x e l g o []) q z c [] (reject_response (req_method q) st) (rser (reject_response (req_method q) st)) true None R)
        as (past' & org' & R' & _); try assumption; try reflexivity.
      * left. auto.
      * discriminate.
      * constructor.
      * exact (proj1 (proxy_error_wire _ _ St)).
      * destruct St as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
      * destruct St as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
      * intros s' past' _ _ _. left. eauto.
      * eexists. split; [exact R'|]. split; [apply TK_over; cbn; auto; [intros i k I; pose proof (proj2 B i k I) as [? ?]; rewrite length_app; split; [lia|assumption]|]|wired].
        destruct (RefPolicy.connect_payload q) eqn:Cp.
        -- assert (Nc : ~ HFIngress.compatible q) by (intros K; apply RefPolicy.payload_compatible in K; congruence). rewrite (X5 Nc). eapply CL_connect; eassumption.
        -- apply CL_whole. eapply story_local; try eassumption; [exact (proj1 (proj1 B))|now apply RefPolicy.payload_compatible].
    + destruct (answer_refused a x e l g o past ups org Lg st R P Rf) as (w' & m & R' & L & W & Wi & Eu & Ea' & Ei & El & Eg & Ep).
      exists w'. split; [exact R'|]. split; [apply TK_over; cbn; auto; [rewrite Eu, El; try rewrite length_app; intros i k I; destruct (proj2 B i k I); split; [lia|assumption]|rewrite Ea', Ei, El, Eg, Ep, Eu; apply CL_refused; [exact Sy|eauto]]|]. cbn [r_phase shown]. intros W0 <-. exact Wi.
  - cbn [snd]. destruct (proxy_forward _ _ _ _ _ _ E) as [(c & Rq & El) [_ (b & cb & F0 & U & _ & _ & Rl)]].
    assert (F : forwarded_as q b) by (destruct (RefEntries.forwarded_from _ _ _ _ _ _ E) as (_ & _ & _ & Tk); exact (conj F0 (conj Rl Tk))).
    set (s' := busy a x e l g o [] q []).
    assert (H : HeadOf x q) by (inversion Rq; subst; eexists; repeat split; eassumption).
    assert (S : SStep hop (idle a x e l g o []) s') by exact (W_pass hop (idle a x e l g o []) (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)).
    assert (R1 : relays (mkWorld s' (idle a x e l g o [] :: past) ups org)).
    { apply (down_quiet _ s' past ups org R S (head_care a x e l g o q Lg (proj2 (proj1 B)))); [|reflexivity]. intros org' i p. now apply seen_same. }
    pose proof (up_begin _ _ _ (length l) _ q b u cb R1 (not_opened _ _ B)) as R2.
    eexists. split; [apply R2; [|exact F|exact U]|].
    + right. split; [reflexivity|]. exists s'. split; [left; reflexivity|auto].
    + split; [|intros W E0; cbn [shown r_phase] in *; subst W; unfold wires_of, open_up; cbn; rewrite map_app, length_map, (proj1 (proj1 B)); reflexivity].
      eapply TK_busy; try eassumption.
      * intros s0 [<-|J]; [right; split; [reflexivity|discriminate]|]. destruct (P s0 J) as [L|[L M]]; [auto|right].
        split; [exact L|]. intros q0 X. destruct (M q0 X).
      * constructor.
      * destruct (says_close (req_fields b)); auto.
      * left. auto.
      * reflexivity.
      * split; [constructor|]. destruct (Nat.eq_dec (snd (req_version q)) 0) as [V|V]; [left; auto|right; split; [lia|constructor]].
Qed.

Lemma busy_next x e ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb :
  let r := mkRelay x e [] ph in let k := mkCconn all ux ue [b] [b] got v left m in
  let w := mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k)]) org in
  length g = length l -> past_ok (eq q) (length l) past -> numbered l ups ->
  Req lenient_req x q tail c -> last = px_close q c -> good_pre (req_method q) pre -> forwarded_as q b ->
  m = MSend \/ m = MQuiet -> fits q tail last ux ue left got ph ->
  Story HFIngressRun.Open a x l g ups -> proxy_in e x = Forward q u0 tail last -> ReqOctets strict u0 b cb -> v ++ left = u0 -> passed q got pre -> relays w ->
  exists w', relays w' /\ tracks (snd (relay_next r)) w' /\ forall W, wires_of w = shown (r_phase r) W -> wires_of w' = shown (r_phase (snd (relay_next r))) W.
Proof.
  intros r k w Lg P B Rq El Gp F Md Fi Sy Fw0 U0 Vl Ps R.
  assert (Same : exists w', relays w' /\ tracks r w' /\ forall W, wires_of w = shown (r_phase r) W -> wires_of w' = shown (r_phase r) W)
    by (exists w; split; [exact R|split; [eapply TK_busy; eassumption|auto]]).
  unfold relay_next. cbn [r r_out r_phase r_dend r_down].
  destruct Fi as [([->| ->] & -> & -> & ->)|[-> Lf]]; [exact Same| |].
  { destruct left; [|exact Same]. exists w. split; [exact R|]. split; [eapply TK_busy; try eassumption; right; auto|auto]. }
  assert (Mb : req_method b = req_method q) by exact (fq_method _ _ _ _ (proj1 F)).
  destruct (forward_parts _ _ _ _ _ _ Fw0) as (cr & Rd0 & Lq & Fo).
  assert (Close : forall k0, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k0)]) org) -> c_sent k0 = [b] ->
    exists k1, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k1)]) org) /\ c_sent k1 = [b] /\ c_got k1 = c_got k0 /\ c_mode k1 = MClosed /\ forall n, wire_of (n,k1) = wire_of (n,k0)).
  { intros k0 R0 Sk. eexists. split; [eapply up_same; [exact R0|apply K_close|reflexivity|exists []; symmetry; apply app_nil_r|exact (fun H => H)]|]. auto. }
  destruct (proxy_out q last ue ux) as [| |wire z again] eqn:E; [exact Same| |].
  - destruct (Close k R eq_refl) as (k1 & R1 & Sk & Gk & Mk & Wk). cbn [snd].
    destruct (answer_taken a x e l g o past (ups ++ [(length l,k1)]) org Lg (proj2 (proj1 B)) (busy a x e l g o [] q pre) q tail c pre
      (reject_response (req_method q) 502) (rser (reject_response (req_method q) 502)) true None R1)
        as (past' & org' & R' & _); try assumption; try reflexivity.
    + right. auto.
    + discriminate.
    + exact (proj1 (proxy_error_wire _ 502 ltac:(cbn; auto))).
    + discriminate.
    + intros s' past' _ _ _. left. exists (req_method q), 502. split; [cbn; auto 6|reflexivity].
    + eexists. split; [exact R'|]. split; [apply TK_over; cbn; auto; [exact (proj2 (opened_more l q ups k1 B Mk))|]|wiredk Wk].
      apply CL_whole. injection (Wk 0) as Ko _ _.
      apply (story_forwarded e a x l g ups q tail cr b u0 cb v left got pre (reject_response (req_method q) 502) true k1); try assumption; try exact (proj1 F); try reflexivity.
      * exact (proj1 (proj1 B)).
      * intros N. destruct Lf as [Lf|(Z & _)]; [exact Lf|contradiction].
      * rewrite Gk. apply incl_refl.
      * cbn. lia.
      * discriminate.
  - destruct (proxy_back _ _ _ _ _ _ _ E) as (r0 & a0 & kc & c0 & Hr & Fw & _ & Es & Ea & Oc & Ew & Sc & Ec & Cs & Un & Rg & Pa).
    rewrite <- Mb in Cs.
    assert (Lz : left = []).
    { destruct Lf as [Lf|(_ & -> & ->)]; [exact Lf|exfalso]. inversion Cs as [? ? ? R9| | | | |]. subst. inversion R9. subst. match goal with H : RHead _ [] _ _ _ _ _ |- _ => inversion H end. discriminate. }
    assert (Rd : reads k) by exact Md.
    assert (Hd : forall wt md, spoke k -> spoke (mkCconn all z ue [b] wt (got ++ [(0,r0)]) v left md)).
    { intros wt md H q' [= <-]. cbn [c_got c_all c_in c_end]. rewrite map_app. eapply HE_next; [apply (H b eq_refl)|exact Cs]. }
    assert (Sp : interim (rsp_status r0) = true -> says_close (rsp_fields r0) = false).
    { intros I. unfold unusable in Un. rewrite I in Un. rewrite !orb_false_iff in Un. exact (proj1 (proj2 Un)). }
    assert (N101 : rsp_status r0 <> 101).
    { intros I. unfold unusable, tunnel in Un. rewrite I in Un. cbn in Un. rewrite orb_true_r in Un. discriminate. }
    assert (Src : forall k1 s' past', c_sent k1 = [b] -> c_got k1 = got ++ [(0,r0)] ->
      seen (mkWorld s' past' (ups ++ [(length l,k1)]) org) (length l) q -> whole_for s' (length l) q a0 ->
      sourced s' (ups ++ [(length l,k1)]) org past' (length l) (Some (length ups,length got)) a0).
    { intros k1 s' past' Sk Gk Sn Wh. exists k1,q,b,r0. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
      split; [exact Sn|]. split; [exact Sk|]. split; [rewrite Gk, nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|]. split; [exact Fw|]. split; [exact F|]. split; [|exact Wh].
      destruct Pa as (a1 & Ra & ->). exists a1,last. auto. }
    destruct again; cbn [snd].
    + symmetry in Ea. pose proof (K_interim upc k b [] r0 z kc Rd eq_refl Cs (interim_not_final b r0 Ea)) as K.
      rewrite (Sp Ea) in K. cbn [k c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode] in K. change (c_owner k) with 0 in K.
      pose proof (up_same _ _ _ _ _ _ _ R K eq_refl (ex_intro _ _ eq_refl) (Hd _ _)) as R1.
      set (ups1 := ups ++ _) in R1.
      rewrite andb_false_r in Sc, Ec. subst c0.
      destruct (snd (req_version q) =? 0) eqn:V; cbn [andb] in Ew; subst wire.
      * eexists. split; [exact R1|]. split; [eapply TK_busy; try eassumption; [right; auto|]|unfold ups1; wired].
        destruct Ps as [Z1 Z2]. split; [apply Forall_app; auto|]. apply Nat.eqb_eq in V. destruct Z2 as [Z2|[Z2 _]]; [left; exact Z2|lia].
      * apply Nat.eqb_neq in V. set (s' := busy a x e l g o (rser a0) q (pre ++ [(a0,rser a0)])).
        assert (S : SStep hop (busy a x e l g o [] q pre) s').
        { apply (W_early hop (busy a x e l g o [] q pre) q a0 (rser a0) CKeep false eq_refl eq_refl eq_refl eq_refl (good_final _ _ Gp) Oc);
            try discriminate. intros _. split; [lia|auto]. }
        assert (Ca : careful (busy a x e l g o [] q pre) s').
        { assert (Fi : RefWalk.finished (busy a x e l g o [] q pre) s' = []).
          { unfold RefWalk.finished, s'. cbn [busy s_said s_pre s_mode]. rewrite RefWalk.skip_all. pose proof (good_final _ _ Gp) as Pf. unfold pre_final in *.
            rewrite existsb_app, Pf. cbn [existsb fst]. rewrite Es, Ea. reflexivity. }
          constructor.
          - exact (proj1 (HFLimits.refusal_quiet _ (busy a x e l g o [] q pre) s' eq_refl)).
          - eapply (dec_interim _ _ _ a0); [reflexivity|now rewrite Es].
          - rewrite Fi. intros ? ? [].
          - rewrite Fi. intros ? ? [].
          - intros []. reflexivity.
          - now apply RefWalk.unsaid. }
        assert (Sn : forall org' i p, seen (mkWorld (busy a x e l g o [] q pre) past ups1 org) i p ->
            seen (mkWorld s' (busy a x e l g o [] q pre :: past) ups1 org') i p)
          by (intros org' i p; apply seen_same; reflexivity).
        eexists. split.
        -- refine (down_says _ s' past _ org R1 S Ca Sn g pre a0 (Some (length ups,length got)) _ _ _).
           ++ unfold vgroups. cbn [busy s_said s_pre]. now destruct pre.
           ++ unfold vgroups. cbn [s' busy s_said s_pre]. rewrite map_app. now destruct pre.
           ++ rewrite Lg. apply Src; [reflexivity|reflexivity| |intros X; rewrite Es, Ea in X; discriminate X]. right. split; [reflexivity|]. exists s'. split; [left; reflexivity|auto].
        -- split; [|unfold ups1; wired]. eapply TK_busy; try eassumption; [|apply Forall_app; split; [exact Gp|constructor; [|constructor]]; cbn [fst snd]; split; [exact Oc|]; split; [congruence|exact Sc]|right; auto|].
           2: { destruct Ps as [Z1 Z2]. split; [apply Forall_app; auto|]. destruct Z2 as [[Z2 _]|[_ Z2]]; [lia|right]. split; [lia|]. apply Forall2_app; auto. }
           intros s0 [<-|J]; [right; split; [reflexivity|]; intros q0 X; now injection X|exact (P s0 J)].
    + symmetry in Ea. assert (Ff : is_final b r0 = true) by (apply final_interim; [exact Ea|intros X; contradiction]).
      pose proof (K_final upc k b [] r0 z kc Rd eq_refl Cs Ff) as K.
      cbn [k c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode] in K. change (c_owner k) with 0 in K.
      pose proof (up_same _ _ _ _ _ _ _ R K eq_refl (ex_intro _ _ eq_refl) (Hd _ _)) as R1.
      destruct (Close _ R1 eq_refl) as (k1 & R2 & Sk & Gk & Mk & Wk). cbn [c_got] in Gk.
      cbn [andb negb] in Sc, Ec, Ew. rewrite andb_true_r in Sc, Ec. subst c0 wire.
      destruct (answer_taken a x e l g o past (ups ++ [(length l,k1)]) org Lg (proj2 (proj1 B)) (busy a x e l g o [] q pre) q tail c pre
        a0 (rser a0) last (Some (length ups,length got)) R2) as (past' & org' & R' & P'); try assumption.
      * right. auto.
      * intros L0. rewrite El in L0. unfold px_close in L0. apply orb_false_iff in L0 as [Lc Lv]. subst c. split; [reflexivity|].
        apply (kept_req_proxy _ _ _ Rq). apply Nat.eqb_neq in Lv. lia.
      * rewrite Es. exact Ea.
      * rewrite Es. exact N101.
      * intros s' past' _ Sn Lk. apply Src; auto. intros _. exact Lk.
      * injection (Wk 0) as Ko _ _. rewrite <- Es in Ea.
        assert (Sn' : Story (if last then HFIngressRun.Ended else HFIngressRun.Open) a tail (l ++ [Took q]) (g ++ [map fst pre ++ [a0]]) (ups ++ [(length l,k1)])).
        { apply (story_forwarded e a x l g ups q tail cr b u0 cb v left got pre a0 last k1); try assumption; try exact (proj1 F); try reflexivity.
          - exact (proj1 (proj1 B)).
          - intros _. exact Lz.
          - rewrite Gk. apply incl_appl, incl_refl.
          - pose proof Ea as Ea1. unfold interim in Ea1. rewrite Es in *. destruct Rg as [G1 G2]. apply Nat.leb_le in G1 as G3. rewrite G3 in Ea1. apply Nat.eqb_neq in N101. rewrite N101 in Ea1.
            cbn [andb negb] in Ea1. rewrite andb_true_r in Ea1. apply Nat.ltb_ge in Ea1. lia.
          - intros ->. unfold px_close in Lq. symmetry in Lq. apply orb_false_iff in Lq as [Lc Lv]. subst cr. split; [reflexivity|].
            apply (kept_req_proxy _ _ _ (Mono.Req_mono _ _ (Mono.profile_le_lenient_req RefCore.reader eq_refl) _ _ _ _ (RefVerdict.read_req _ _ _ _ _ Rd0))). apply Nat.eqb_neq in Lv. lia. }
        eexists. split; [exact R'|]. split; [|destruct last; wiredk Wk]. destruct last.
        -- apply TK_over; cbn; auto. exact (proj2 (opened_more l q ups k1 B Mk)). apply CL_whole. exact Sn'.
        -- apply TK_idle; [rewrite !length_app; cbn; lia|exact P'|exact (opened_more l q ups k1 B Mk)|exact Sn'].
Qed.

Theorem next_from r w : tracks r w -> relays w -> exists w', relays w' /\ tracks (snd (relay_next r)) w' /\
  forall W, wires_of w = shown (r_phase r) W -> wires_of w' = shown (r_phase (snd (relay_next r))) W.
Proof.
  intros T R. destruct (r_out r) as [|b0 out] eqn:O.
  2: { exists w. split; [exact R|]. unfold relay_next. rewrite O. auto. }
  destruct T; cbn [r_out] in O; subst.
  - eapply idle_next; eassumption.
  - eapply busy_next; try eassumption; reflexivity.
  - exists w. split; [exact R|]. unfold relay_next. rewrite O, H. split; [now apply TK_over|cbn [snd]; now rewrite H].
Qed.

(** What a report adds, in any phase; a report nobody asked for is ignored. *)
Definition note r (o : report) : list event :=
  match o, r_phase r with
  | SentDown n, _ => [Put (firstn n (r_out r))]
  | FromDown y, Listening => match r_dend r with EOpen => [Came y] | _ => [] end
  | DownEnds e, Listening => match r_dend r, e with EOpen, (EFin | ELost) => [Ended e] | _, _ => [] end
  | Connected, Calling _ _ _ _ => [Opened]
  | Unreachable, Calling _ _ _ _ => [NotOpened]
  | SentUp n, Asking _ u _ _ => [UpPut (firstn n u)]
  | UpEnds _, Asking _ _ _ _ => [UpEnded ELost]
  | FromUp y, Hearing _ _ _ EOpen _ => [UpCame y]
  | UpEnds e, Hearing _ _ _ EOpen _ => match e with EOpen => [] | _ => [UpEnded e] end
  | _, _ => [] end.
Lemma listening_open e x : e <> EOpen -> proxy_in e x <> MoreDown.
Proof.
  intros N. unfold proxy_in, server_says. destruct (spec _ x) as [q z c|s|].
  - destruct (expects_continue q); [discriminate|]. destruct (eligible q); [destruct (relay_req _ q)|]; discriminate.
  - discriminate.
  - destruct e; [contradiction| |]; destruct (blank x); discriminate.
Qed.
Lemma hearing_open q l e x : e <> EOpen -> proxy_out q l e x <> MoreUp.
Proof.
  intros N. unfold proxy_out. cbv zeta. pose proof (client_says_ok RoleProxy e (req_method q) x) as S.
  destruct (client_says _ _ _ _) as [r z k| | | |]; try discriminate.
  - destruct (unusable _ r); [discriminate|]. destruct (relay_resp _ _ r); [|discriminate]. destruct (interim _); discriminate.
  - inversion S. contradiction.
Qed.
Lemma told r ev e : tells (fst (relay_next r)) ev e -> note r ev = [e].
Proof.
  destruct r as [x d w ph]. unfold relay_next. cbn [r_out r_phase r_down r_dend]. destruct w as [|c w].
  2: { cbn [fst]. intros T. inversion T. reflexivity. }
  destruct ph as [|q u t l|q u t l|q t l e0 y|]; cbn [fst].
  - destruct (proxy_in d x) as [| |y|q u t l] eqn:E; cbn [fst]; try (intros T; inversion T; fail).
    destruct (proxy_early x); cbn [fst]; intros T; inversion T; subst; cbn [note r_phase r_dend].
    + destruct d; try reflexivity; exfalso; (refine (listening_open _ _ _ E); discriminate).
    + destruct d; try (match goal with N : ?z <> EOpen |- _ => destruct z; [contradiction| |]; reflexivity end); exfalso; (refine (listening_open _ _ _ E); discriminate).
  - intros T; inversion T; reflexivity.
  - destruct u; cbn [fst]; intros T; inversion T; reflexivity.
  - destruct (proxy_out q l e0 y) as [| |z y' []] eqn:E; cbn [fst]; intros T; inversion T; subst; cbn [note r_phase].
    + destruct e0; try reflexivity; exfalso; (refine (hearing_open _ _ _ _ _ E); discriminate).
    + destruct e0; try (match goal with N : ?z <> EOpen |- _ => destruct z; [contradiction| |]; reflexivity end); exfalso; (refine (hearing_open _ _ _ _ _ E); discriminate).
  - intros T; inversion T.
Qed.
Theorem did_from r w ev ev' : tells (fst (relay_next r)) ev ev' -> tracks r w -> relays w -> exists w', relays w' /\ tracks (relay_did r ev) w' /\
  forall W, wires_of w = shown (r_phase r) W -> wires_of w' = shown (r_phase (relay_did r ev)) (fold_left log1 (note r ev) W).
Proof.
  intros Tl T R. pose proof T as T0. destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb Lg P B Rq El Gp F Md Fi Sy Fw0 U0 Vl Ps|r w Hp B Hl Hw Cl].
  - assert (Same : exists w', relays w' /\ tracks (mkRelay x e w0 Listening) w' /\ forall W, wires_of (mkWorld (idle a x e l g o w0) past ups org) = W -> wires_of w' = W) by eauto.
    assert (Qt : forall s', SStep hop (idle a x e l g o w0) s' -> s_log s' = l -> vgroups s' = vgroups (idle a x e l g o w0) ->
      s_said s' = g -> s_pre s' = [] -> s_mode s' = Reading -> relays (mkWorld s' (idle a x e l g o w0 :: past) ups org)).
    { intros s' S Ls V Sd Pr Mo. apply (down_quiet _ s' past ups org R S (quiet_care (idle a x e l g o w0) s' Ls Sd Pr (or_introl Mo))); [|exact V]. intros org' i p. now apply seen_same. }
    assert (P1 : past_ok (fun _ => False) (length l) (idle a x e l g o w0 :: past)).
    { intros s0 [<-|J]; [right; split; [reflexivity|discriminate]|exact (P s0 J)]. }
    destruct ev; cbn [relay_did r_phase r_dend r_down r_out]; try exact Same.
    + eexists. split; [apply Qt; [apply (W_write hop (idle a x e l g o w0) (firstn n w0) (skipn n w0)); [symmetry; apply firstn_skipn|auto]|reflexivity..]|].
      split; [now apply TK_idle|wired].
    + destruct e; try exact Same.
      assert (Rd : proxy_in EOpen x = MoreDown /\ proxy_early x = None).
      { unfold relay_next in Tl. cbn [r_out r_phase r_dend r_down] in Tl. destruct w0; [|inversion Tl]. destruct (proxy_in EOpen x) as [| | |]; try (inversion Tl; fail).
        destruct (proxy_early x); [inversion Tl|auto]. }
      destruct Rd as [Rd1 Rd2]. eexists. split; [apply Qt; [apply (W_arrive hop (idle a x EOpen l g o w0) y); [reflexivity|discriminate]|reflexivity..]|].
      split; [apply TK_idle; auto; now apply story_read|wired].
    + destruct e; try exact Same. destruct e0 as [| |]; [exact Same| |];
      match goal with |- context [mkRelay x ?z w0 Listening] =>
        eexists; split; [apply Qt; [apply (W_end hop (idle a x EOpen l g o w0) z); [reflexivity|discriminate]|reflexivity..]|split; [now apply TK_idle|wired]] end.
  - set (s := busy a x e l g o w0 q pre) in *. set (k := mkCconn all ux ue [b] [b] got v left m) in *.
    assert (Same : exists w', relays w' /\ tracks (mkRelay x e w0 ph) w' /\
      forall W, wires_of (mkWorld s past (ups ++ [(length l,k)]) org) = shown ph W -> wires_of w' = shown ph W) by eauto.
    assert (Rd : reads k) by exact Md.
    assert (Up : forall ux' ue' all' v' left' ph' evs, KStep upc k (mkCconn all' ux' ue' [b] [b] got v' left' m) -> fits q tail last ux' ue' left' got ph' -> v' ++ left' = u0 ->
      (spoke k -> spoke (mkCconn all' ux' ue' [b] [b] got v' left' m)) ->
      (forall W, mkWires a e o (map wire_of ups ++ [(length l,mkUp v all ue)]) = shown ph W ->
        mkWires a e o (map wire_of ups ++ [(length l,mkUp v' all' ue')]) = shown ph' (fold_left log1 evs W)) ->
      exists w', relays w' /\ tracks (mkRelay x e w0 ph') w' /\
        forall W, wires_of (mkWorld s past (ups ++ [(length l,k)]) org) = shown ph W -> wires_of w' = shown ph' (fold_left log1 evs W)).
    { intros ux' ue' all' v' left' ph' evs K Fi' Vl' Hd Wi. eexists. split; [eapply up_same; [exact R|exact K|reflexivity|exists []; symmetry; apply app_nil_r|exact Hd]|].
      split; [eapply TK_busy; eassumption|]. unfold wires_of. cbn [w_srv w_ups s busy s_all s_end s_out]. rewrite !map_app. exact Wi. }
    assert (Hend : forall e', ue = EOpen -> spoke k -> spoke (mkCconn all ux e' [b] [b] got v left m)).
    { intros e' -> H q' E. specialize (H q' E). cbn [k c_end c_all c_got c_in] in *. rewrite <- (app_nil_r all), <- (app_nil_r ux). now apply heard_more. }
    destruct ev; cbn [relay_did r_phase r_dend r_down r_out].
    + destruct ph; try exact Same. exists (mkWorld s past (ups ++ [(length l,k)]) org). split; [exact R|]. split; [|auto]. eapply TK_busy; try eassumption.
      destruct Fi as [([X|X] & Y)|[X _]]; try discriminate. injection X as -> -> -> ->. left. auto.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & Y & Z & Gn)|[X _]]; try discriminate. injection X as -> -> -> ->. subst ux ue got.
      eapply (Up [] ELost); [apply (K_end upc k ELost); [reflexivity|discriminate]|right; split; [reflexivity|right; auto]|exact Vl|now apply Hend|].
      intros W E. cbn [note r_phase r_dend r_out shown fold_left log1] in *. rewrite <- E. unfold last_up. cbn [d_ups d_came d_end d_sent]. rewrite on_last_app. reflexivity.
    + assert (S : SStep hop s (busy a x e l g (o ++ firstn n w0) (skipn n w0) q pre))
        by (apply (W_write hop s (firstn n w0) (skipn n w0)); [symmetry; apply firstn_skipn|auto]).
      eexists. split; [apply (down_quiet _ _ past _ org R S (quiet_care s (busy a x e l g (o ++ firstn n w0) (skipn n w0) q pre) eq_refl eq_refl eq_refl (or_introl eq_refl))); [|reflexivity]; intros org' i p; now apply seen_same|].
      split; [eapply TK_busy; try eassumption; intros s0 [<-|J]; [right; split; [reflexivity|]; intros q0 X; now injection X|exact (P s0 J)]|].
      intros W E. destruct ph; cbn [shown fold_left log1 note r_out r_phase] in *; try (rewrite <- E; reflexivity).
      unfold open_up in *. unfold wires_of in *. cbn [w_srv w_ups s busy s_all s_end s_out d_came d_end d_sent d_ups] in *.
      injection E as -> -> -> E. rewrite E. reflexivity.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & Y & Z & Gn)|[X _]]; try discriminate. injection X as -> -> -> ->. subst ux ue got.
      eapply Up; [apply (K_write upc k (firstn n left) (skipn n left)); [exact Rd|symmetry; apply firstn_skipn]|left; auto|rewrite <- app_assoc, firstn_skipn; exact Vl|exact (fun H => H)|].
      intros W E. cbn [note r_phase r_dend r_out shown fold_left log1] in *. rewrite <- E. unfold last_up. cbn [d_ups d_came d_end d_sent]. rewrite on_last_app. reflexivity.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & _)|[X _]]; discriminate.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & _)|[X _]]; discriminate.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & _)|[X Lf]]; try discriminate. injection X as -> -> -> -> ->.
      destruct ue; try exact Same. eapply Up; [apply (K_arrive upc k y); [reflexivity|destruct Md as [->| ->]; discriminate]|right; split; [reflexivity|destruct Lf as [Lf|(_ & _ & Lf)]; [auto|discriminate Lf]]|exact Vl| |].
      { intros H q' E. specialize (H q' E). cbn [k c_end c_all c_got c_in] in *. now apply heard_more. }
      intros W E. cbn [note r_phase r_dend r_out shown fold_left log1] in *. rewrite <- E. unfold last_up. cbn [d_ups d_came d_end d_sent]. rewrite on_last_app. reflexivity.
    + destruct ph; try exact Same.
      * destruct Fi as [([X|X] & Y & Z & Gn)|[X _]]; try discriminate. injection X as -> -> -> ->. subst ux ue got.
        eapply (Up [] ELost); [apply (K_end upc k ELost); [reflexivity|discriminate]|right; split; [reflexivity|right; auto]|exact Vl|now apply Hend|].
        intros W E. cbn [note r_phase r_dend r_out shown fold_left log1] in *. rewrite <- E. unfold last_up. cbn [d_ups d_came d_end d_sent]. rewrite on_last_app. reflexivity.
      * destruct Fi as [([X|X] & _)|[X Lf]]; try discriminate. injection X as -> -> -> -> ->.
        destruct ue; try exact Same. destruct e0 as [| |]; [exact Same| |];
        match goal with |- context [Hearing _ _ _ ?z _] =>
          eapply Up; [apply (K_end upc k z); [reflexivity|discriminate]|right; split; [reflexivity|destruct Lf as [Lf|(_ & _ & Lf)]; [auto|discriminate Lf]]|exact Vl|now apply Hend|];
          intros W E; cbn [note r_phase r_dend r_out shown fold_left log1] in *; rewrite <- E; unfold last_up; cbn [d_ups d_came d_end d_sent]; rewrite on_last_app; reflexivity end.
  - destruct r as [x e w0 ph]. cbn [r_phase r_out] in *. subst ph.
    assert (Same : exists w', relays w' /\ tracks (mkRelay x e w0 Finishing) w' /\ forall W, wires_of w = W -> wires_of w' = W) by eauto.
    destruct ev; cbn [relay_did r_phase r_dend r_down r_out]; try exact Same.
    apply or_comm in Hw. destruct Hw as [[-> Hw]|Hw]; [rewrite skipn_nil; exists w; split; [exact R|split; [exact T0|]]; intros W E; cbn [note shown r_out r_phase fold_left log1] in *; rewrite firstn_nil, app_nil_r, E; now destruct W|]. destruct w as [s past ups org]. cbn [w_srv] in *.
    pose proof (W_write hop s (firstn n w0) (skipn n w0) ltac:(rewrite Hl; symmetry; apply firstn_skipn) (or_intror (or_introl Hw))) as S.
    eexists. split; [apply (down_quiet s _ past ups org R S ltac:(now apply quiet_care; [..|left])); [|reflexivity]; intros org' i p; now apply seen_same|].
    split; [apply TK_over; cbn; auto|wired].
Qed.

End From.

(** ** The execution from its beginning *)
Abbreviation relays := (reaches world0).
Theorem relays_linked w : relays w -> Linked w.
Proof. apply reaches_linked, linked_start. Qed.
Theorem relays_down w : relays w -> SRun hop sfresh (w_srv w).
Proof. induction 1; try assumption; [constructor|]. eapply SR_step; eassumption. Qed.
(** The downstream connection is one run of HF's server machine with the
    care of [RefWalk] at each step, and [w_past] are its states. *)
Theorem relays_walk w : relays w -> RefWalk.Walk hop relay_dec (w_srv w :: w_past w).
Proof. induction 1; try assumption; [constructor|]. apply RefWalk.WK_step; auto. now apply proxy_free. Qed.
Theorem relays_up w : relays w -> forall c i k, nth_error (w_ups w) c = Some (i,k) -> KRun upc cfresh k.
Proof.
  induction 1 as [|w s' org R IH S Ca E L|w j R IH L|w l j k0 k' m R IH E S L]; cbn [w_ups] in *; intros c i k N.
  - destruct c; discriminate.
  - eauto.
  - apply nth_error_In, in_app_iff in N as [N|[N|[]]]; [apply In_nth_error in N as [c' N]; eauto|]. injection N as <- <-. constructor.
  - destruct (nth_swap _ _ (j,k0) _ _ _ N) as [[-> D]|[_ N']]; [|rewrite <- E in N'; eauto].
    injection D as -> ->. eapply KR_step; [|exact S]. apply (IH (length l) j). rewrite E, nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
Qed.
(** When there is nothing left to do the program closes the connection. *)
Theorem quit_closed r w : tracks r w -> Linked w -> fst (relay_next r) = Quit ->
  exists w', reaches w w' /\ tracks r w' /\ wires_of w' = wires_of w /\ s_write (w_srv w') = WShut.
Proof.
  intros T L Q. unfold relay_next in Q. destruct T as [x e w0 a l g o past ups org Lg P B Sy|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c u0 cb Lg P B Rq El Gp F Md Fi|r w Hp B Hl Hw Cl]; cbn [r_out r_phase r_down r_dend] in Q.
  - destruct w0; [|discriminate]. destruct (proxy_in e x); try discriminate. destruct (proxy_early x); discriminate.
  - destruct w0; [|discriminate]. destruct Fi as [([->| ->] & _)|[-> _]]; try discriminate; [destruct left; discriminate|]. destruct (proxy_out _ _ _ _) as [| |? ? []]; discriminate.
  - destruct (r_out r) eqn:O; [|discriminate]. destruct Hw as [Hw|[_ Hw]].
    2: { exists w. split; [constructor|]. split; [apply TK_over; rewrite ?O; auto|auto]. }
    set (s := w_srv w) in *. set (s' := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WShut (s_pre s)).
    assert (S : SStep hop s s') by (apply W_shut; congruence).
    exists (mkWorld s' (s :: w_past w) (w_ups w) (w_org w)). split.
    + destruct w as [s0 past ups org]. cbn [w_srv w_past w_ups w_org] in *. subst s. refine (down_quiet (mkWorld s0 past ups org) L s0 s' past ups org RL_start S (quiet_care s0 s' eq_refl eq_refl eq_refl (or_intror eq_refl)) _ eq_refl). intros org' i p. now apply seen_same.
    + split; [|split; [reflexivity|reflexivity]]. apply TK_over; cbn [w_srv w_ups]; auto. cbn [s' s_left]. congruence.
Qed.
Definition next_tracked := next_from world0 linked_start.
Definition did_tracked := did_from world0 linked_start.

(** What the program does: it takes the orders and reports, in any way. *)
Inductive RRun : relay -> Prop :=
| RR_open : RRun relay_open
| RR_next r : RRun r -> RRun (snd (relay_next r))
| RR_did r ev e : RRun r -> tells (fst (relay_next r)) ev e -> RRun (relay_did r ev).
Lemma tracks_open : tracks relay_open world0.
Proof.
  apply (TK_idle [] EOpen [] [] [] [] []); [reflexivity|intros s []|split; [split; [reflexivity|constructor]|intros i k []]|exact story_open].
Qed.
Theorem relay_runs r : RRun r -> exists w, relays w /\ tracks r w.
Proof.
  induction 1 as [|r _ (w & R & T)|r ev e _ (w & R & T) O].
  - eexists. split; [constructor|exact tracks_open].
  - destruct (next_tracked _ _ T R) as (w' & R' & T' & _). eauto.
  - destruct (did_tracked _ _ ev e O T R) as (w' & R' & T' & _). eauto.
Qed.

(** ** The execution with its history
    [RelayExec t r]: the program has carried out orders and reported, [t]
    is all that happened on its connections, in order, and [r] is where
    it stands. *)
Inductive RelayExec : list event -> relay -> Prop :=
| RX_open : RelayExec [] relay_open
| RX_next t r : RelayExec t r -> RelayExec t (snd (relay_next r))
| RX_did t r o ev : RelayExec t r -> tells (fst (relay_next r)) o ev -> RelayExec (t ++ [ev]) (relay_did r o).
(** At every moment of an execution, not only at its end: what holds of
    all executions holds of this one after each of its events. *)
Theorem exec_earlier t ev r : RelayExec (t ++ [ev]) r -> exists r0 o, RelayExec t r0 /\ tells (fst (relay_next r0)) o ev.
Proof.
  intros H. remember (t ++ [ev]) as u eqn:U. revert t ev U. induction H as [|u r H IH|u r o e H IH T]; intros t ev U.
  - destruct t; discriminate.
  - exact (IH _ _ U).
  - apply app_inj_tail in U as [-> ->]. eauto.
Qed.
Lemma exec_runs t r : RelayExec t r -> RRun r.
Proof. induction 1; econstructor; eassumption. Qed.

(** The state of the relation that belongs to a history: its connections
    carried these very octets, and what it still has to write is what the
    controller still has to write. *)
Record Corresponds t r w : Prop := {
  co_tracks : tracks r w;
  co_wires : wires_of w = shown (r_phase r) (ledger t);
  co_left : s_left (w_srv w) = r_out r }.
Lemma tracks_left r w : tracks r w -> s_left (w_srv w) = r_out r.
Proof. destruct 1; [reflexivity|reflexivity|assumption]. Qed.
Theorem relay_history t r : RelayExec t r -> exists w, relays w /\ Corresponds t r w.
Proof.
  intros H. enough (X : exists w, relays w /\ tracks r w /\ wires_of w = shown (r_phase r) (ledger t)).
  { destruct X as (w & R & T & E). exists w. split; [exact R|]. constructor; [exact T|exact E|exact (tracks_left _ _ T)]. }
  induction H as [|t r _ (w & R & T & E)|t r o ev _ (w & R & T & E) O].
  - eexists. split; [constructor|]. split; [exact tracks_open|reflexivity].
  - destruct (next_tracked _ _ T R) as (w' & R' & T' & W). exists w'. auto.
  - destruct (did_tracked _ _ o ev O T R) as (w' & R' & T' & W). exists w'. split; [exact R'|]. split; [exact T'|].
    rewrite (W _ E), (told _ _ _ O). unfold ledger. now rewrite fold_left_app.
Qed.

(** *** What the history says of the octets themselves *)
Lemma ledger_numbers t c i v : nth_error (d_ups (ledger t)) c = Some (i,v) -> i = c.
Proof.
  unfold ledger. revert c i v. induction t as [|ev t IH] using rev_ind; [intros [|c]; discriminate|].
  rewrite fold_left_app. cbn [fold_left]. set (W := fold_left log1 t _) in *. clearbody W.
  assert (Op : forall c i v, nth_error (d_ups (open_up W)) c = Some (i,v) -> i = c).
  { intros c i v N. cbn [open_up d_ups] in N. destruct (Nat.lt_ge_cases c (length (d_ups W))) as [L|L]; [rewrite nth_error_app1 in N by exact L; eauto|].
    rewrite nth_error_app2 in N by exact L. destruct (c - length (d_ups W)) as [|[|?]] eqn:D; try discriminate. injection N as <- _. lia. }
  assert (La : forall f V, (forall c i v, nth_error (d_ups V) c = Some (i,v) -> i = c) -> forall c i v, nth_error (d_ups (last_up f V)) c = Some (i,v) -> i = c).
  { intros f V H c i v N. unfold last_up in N. cbn [d_ups] in N. destruct (d_ups V) as [|p l0 _] using rev_ind; [destruct c; discriminate|].
    rewrite on_last_app in N. destruct p as [j u]. destruct (Nat.lt_ge_cases c (length l0)) as [L|L].
    - rewrite nth_error_app1 in N by exact L. apply (H c i v). rewrite nth_error_app1 by exact L. exact N.
    - rewrite nth_error_app2 in N by exact L. destruct (c - length l0) as [|[|?]] eqn:D; try discriminate. injection N as <- _.
      apply (H c j u). rewrite nth_error_app2, D by exact L. reflexivity. }
  destruct ev; cbn [log1]; try exact IH; try exact Op; try (apply La; exact IH). apply La, Op.
Qed.
(** Request number [i] of the connection: taken, or the one whose content
    is being read. *)
Definition request_at (l : list entry) (m : smode) i q := nth_error l i = Some (Took q) \/ (i = length l /\ m = Bodying q).
Lemma tracked_request r w i k q : tracks r w -> In (i,k) (w_ups w) -> seen w i q -> request_at (s_log (w_srv w)) (s_mode (w_srv w)) i q.
Proof.
  intros T I [N|(J & s & H & M)]; [left; exact N|]. unfold history, here in *. cbn [writer HFInterleave.past] in *.
  destruct T as [x e w0 a l g o past ups org Lg P [_ B] _|x e w0 ph a l g o past ups org q0 tail last pre b all ux ue got v left m c u0 cb Lg P B Rq El Gp F Md Fi _ _ _ _ _|r w Hp B Hl Hw _];
    cbn [w_srv w_ups w_past idle busy s_log s_mode] in *.
  - destruct (B _ _ I). lia.
  - right. split; [exact J|]. destruct M as [M0 M]. destruct H as [<-|H]; [exact M|]. destruct (P s H) as [L|[_ E]]; [cbn in M0; lia|]. now rewrite (E q M).
  - destruct (B _ _ I). lia.
Qed.

(** Everything the proxy did, from the octets alone.  [ph_down]: the
    requests are what HF's server reads from the octets that came.
    [ph_said]: what it wrote, with what is still to be written, are the
    answers to these requests, in their order.  [ph_up]: the upstream
    connection number [i] was opened for request number [i], and what it
    wrote there is, up to where it has come, the forwarding of this
    request.  [ph_source]: each response is the proxy's own, or it is the
    forwarding of one read from the octets that came on the connection of
    the same number, reading it from its first octet on. *)
Record ProxyHistory (W : wires) (out : bytes) : Prop := {
  ph_all : exists l m z said pre u k,
    Sequence true no_limits Should (d_came W) l m z /\
    d_sent W ++ out = u ++ pre_text pre /\ Replies (firstn (length said) l) said u k /\
    (forall c i v, nth_error (d_ups W) c = Some (i,v) -> i = c /\
      (u_sent v = [] \/ exists q q' rest k', request_at l m i q /\ FwdReq Should gateway q q' /\ ReqOctets strict (u_sent v ++ rest) q' k')) /\
    (forall i h a, (exists g, nth_error (said ++ (match pre with [] => [] | _ :: _ => [map fst pre] end)) i = Some g /\ nth_error g h = Some a) ->
      own_answer a \/ exists v q q' rest k' read z' n r, nth_error (d_ups W) i = Some (i,v) /\
        request_at l m i q /\ FwdReq Should gateway q q' /\ ReqOctets strict (u_sent v ++ rest) q' k' /\
        heard (u_end v) (req_method q') (u_came v) read z' /\ nth_error read n = Some r /\ FwdResp Should gateway (req_method q) r a) }.
Lemma replies_length l rs w k : Replies l rs w k -> length rs = length l.
Proof. induction 1; rewrite ?length_app; cbn; congruence. Qed.
Lemma heard_nothing e m l z : heard e m [] l z -> l = [] /\ z = [].
Proof.
  intros H. remember [] as x eqn:X in H. induction H as [|l y r z k _ IH S]; [auto|]. destruct IH as [_ ->]. exfalso.
  inversion S as [r0 x1 c R| | | | |]. subst. inversion R. subst. match goal with H : RHead _ [] _ _ _ _ _ |- _ => inversion H end. discriminate.
Qed.
Theorem proxy_history t r : RelayExec t r -> ProxyHistory (ledger t) (r_out r).
Proof.
  intros X. destruct (relay_history _ _ X) as (w & R & [T E Lf]). constructor.
  pose proof (relays_down _ R) as D. destruct (server_replies _ _ D) as (k & u & Eu & Rp & _).
  assert (Ec : d_came (ledger t) = s_all (w_srv w) /\ d_sent (ledger t) = s_out (w_srv w)).
  { change (s_all (w_srv w)) with (d_came (wires_of w)). change (s_out (w_srv w)) with (d_sent (wires_of w)). rewrite E. now destruct (r_phase r). }
  destruct Ec as [Ec Es].
  assert (Up : forall c i v, nth_error (d_ups (ledger t)) c = Some (i,v) -> exists k0, nth_error (w_ups w) c = Some (i,k0) /\ wire_of (i,k0) = (i,v)).
  { intros c i v N. assert (N' : nth_error (d_ups (wires_of w)) c = Some (i,v)).
    { rewrite E. destruct (r_phase r); try exact N. cbn [shown open_up d_ups]. rewrite nth_error_app1; [exact N|]. eapply nth_lt; exact N. }
    unfold wires_of in N'. cbn [d_ups] in N'. rewrite nth_error_map in N'. destruct (nth_error (w_ups w) c) as [[j k0]|]; [|discriminate].
    injection N' as -> <-. eauto. }
  assert (Dn : forall c i k0, nth_error (w_ups w) c = Some (i,k0) -> c_got k0 <> [] -> spoke k0 -> (exists q', c_sent k0 = [q']) ->
    nth_error (d_ups (ledger t)) c = Some (wire_of (i,k0))).
  { intros c i k0 N G Sp [q' Sq]. assert (N' : nth_error (d_ups (wires_of w)) c = Some (wire_of (i,k0))) by (unfold wires_of; cbn [d_ups]; now rewrite nth_error_map, N).
    rewrite E in N'. destruct (r_phase r); try exact N'. cbn [shown open_up d_ups] in N'.
    destruct (Nat.lt_ge_cases c (length (d_ups (ledger t)))) as [L|L]; [now rewrite nth_error_app1 in N' by exact L|].
    rewrite nth_error_app2 in N' by exact L. destruct (c - length (d_ups (ledger t))) as [|[|?]]; try discriminate.
    unfold wire_of in N'. cbn [nth_error fst snd] in N'. injection N' as _ _ A _. exfalso. apply G.
    specialize (Sp q' Sq). rewrite <- A in Sp. apply heard_nothing in Sp as [Sp _]. now apply map_eq_nil in Sp. }
  destruct (relays_linked _ R) as [Rs Ry _ Hd].
  assert (Wr : forall c i k0 q', nth_error (w_ups w) c = Some (i,k0) -> c_sent k0 = [q'] -> exists c0, ReqOctets strict (c_out k0 ++ c_left k0) q' c0).
  { intros c i k0 q' N Sq. pose proof (client_texts _ _ (relays_up _ R _ _ _ N)) as Tx. rewrite Sq in Tx. clear - Tx. remember [q'] as l0 eqn:L0. destruct Tx as [|q0 u0 c0 qs v0 U0 V0]; [discriminate|].
    injection L0 as -> ->. inversion V0. rewrite app_nil_r. eauto. }
  exists (s_log (w_srv w)), (s_mode (w_srv w)), (s_in (w_srv w)), (s_said (w_srv w)), (s_pre (w_srv w)), u, k.
  split; [rewrite Ec; exact (server_log _ _ D)|]. split; [rewrite Es, <- Lf; exact Eu|]. split.
  { rewrite (replies_length _ _ _ _ Rp), length_firstn, Nat.min_l; [exact Rp|]. exact (si_done _ _ (run_inv _ _ _ (fresh_inv _) D)). }
  split.
  - intros c i v N. split; [exact (ledger_numbers _ _ _ _ N)|]. destruct (Up _ _ _ N) as (k0 & N0 & Ew). injection Ew as <-. cbn [u_sent fst snd].
    destruct (Rs _ _ _ N0) as [Z|(q & q' & Z & O & F)].
    + left. pose proof (client_texts _ _ (relays_up _ R _ _ _ N0)) as Tx. rewrite Z in Tx. inversion Tx as [E0 E1|]. symmetry in E1. now apply app_eq_nil in E1 as [E1 _].
    + right. destruct (Wr _ _ _ _ N0 Z) as [c0 U0]. exists q,q',(c_left k0),c0. split; [|split; [exact (proj1 F)|exact U0]]. eapply tracked_request; [exact T|eapply nth_error_In; exact N0|exact O].
  - intros i h a H. specialize (Ry i h a H). destruct (w_org w i h) as [[c n]|]; [|left; exact Ry]. right.
    destruct Ry as (k0 & q & q' & r0 & N0 & O & Z & G & F & (F' & _) & _).
    assert (N1 : nth_error (d_ups (ledger t)) c = Some (wire_of (i,k0))).
    { apply (Dn _ _ _ N0); [intros G0; rewrite G0 in G; destruct n; discriminate|exact (Hd _ _ _ N0)|eauto]. }
    unfold wire_of in N1. cbn [fst snd] in N1. pose proof (ledger_numbers _ _ _ _ N1) as I. subst c.
    destruct (Wr _ _ _ _ N0 Z) as [c0 U0]. eexists _,q,q',(c_left k0),c0,(map snd (c_got k0)),(c_in k0),n,r0. split; [exact N1|]. cbn [u_sent u_end u_came].
    split; [eapply tracked_request; [exact T|eapply nth_error_In; exact N0|exact O]|]. split; [exact F'|]. split; [exact U0|].
    split; [exact (Hd _ _ _ N0 q' Z)|]. split; [now rewrite nth_error_map, G|exact F].
Qed.

(** ** In HF's own terms
    Each upstream connection stands to the downstream one as
    [HFInterleave.aligned] says.  To one of them, what another connection
    of the same execution brought is a reply of the proxy's own making,
    and [local_ok] says exactly where it came from. *)
Section Aligned.
Variables (client_side server_side : line).
Hypothesis Srv : srv client_side = hop.
Hypothesis Cli : cli server_side = upc.
Definition other_answer w c i h r := own_answer r \/
  exists c' n k q u, c' <> c /\ w_org w i h = Some (c',n) /\ nth_error (w_ups w) c' = Some (i,k) /\
    seen w i q /\ nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r.
Definition link_to w c i := Link client_side server_side IProxy Should gateway cli_user (fun _ => i)
  (fun j h => match w_org w j h with Some (c',n) => if c' =? c then Relayed 0 n else LocalReply | None => LocalReply end)
  (fun _ j h r => other_answer w c j h r).
Theorem upstream_aligned w c i k peer past : relays w -> nth_error (w_ups w) c = Some (i,k) ->
  roles (link_to w c i) /\ aligned (link_to w c i) (here w) (Pt k peer past).
Proof.
  intros R N. destruct (relays_linked _ R) as [A B _]. split.
  { split; [cbn; rewrite Srv; reflexivity|]. split; [cbn; rewrite Cli; reflexivity|discriminate]. }
  constructor; cbn [HFInterleave.reader].
  - intros j q' S. destruct (A c i k N) as [Z|(q & p & Z & O & F)]; rewrite Z in S; [destruct j; discriminate|].
    destruct j as [|[|j]]; try discriminate. injection S as <-. exists q. split; [exact O|]. intros rr. split; [reflexivity|exact (proj1 F)].
  - intros j g h r G H. specialize (B j h r (ex_intro _ g (conj G H))). unfold reply. cbn [origin link_to].
    destruct (w_org w j h) as [[c' n]|] eqn:E; [|left; exact B].
    destruct B as (k' & q & q' & u & N' & O & S & T & F & _). destruct (Nat.eqb_spec c' c) as [->|D].
    + rewrite N in N'. injection N' as <- <-. split; [reflexivity|]. exists q,q',u. split; [exact O|].
      cbn [HFInterleave.reader]. rewrite S. split; [reflexivity|]. split; [exact T|]. split; [reflexivity|exact F].
    + right. exists c',n,k',q,u. auto 8.
Qed.
End Aligned.

(** A response the proxy relays was read on the connection that carried
    the request it answers, and no request went upstream twice. *)
Theorem relayed_origin r i h a : RRun r -> exists w, relays w /\ tracks r w /\
  (said_at (w_srv w) i h a -> own_answer a \/
    exists c n k q q' u, nth_error (w_ups w) c = Some (i,k) /\ KRun upc cfresh k /\ seen w i q /\ c_sent k = [q'] /\
      forwarded_as q q' /\ nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u a /\
      forall c' k', nth_error (w_ups w) c' = Some (i,k') -> c' = c).
Proof.
  intros H. destruct (relay_runs r H) as (w & R & T). exists w. split; [exact R|]. split; [exact T|]. intros S.
  destruct (relays_linked _ R) as [A B C]. specialize (B i h a S). destruct (w_org w i h) as [[c n]|]; [|left; exact B]. right.
  destruct B as (k & q & q' & u & N & O & Z & G & F & F' & _). exists c,n,k,q,q',u.
  split; [exact N|]. split; [exact (relays_up _ R _ _ _ N)|]. do 5 (split; [assumption|]).
  intros c' k' N'. rewrite NoDup_nth_error in C. apply C.
  - rewrite length_map. eapply nth_lt; exact N'.
  - rewrite !nth_error_map, N, N'. reflexivity.
Qed.
