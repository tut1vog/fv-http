(** * SD-TR-I: what the parties commit to, and the abstract transaction machine (TR01 to TR04)

    The domain of the first round (TR01): one gateway, two hops, each
    client exchange sent on at most once ([TRRun.Single]), no response
    shared between exchanges, no retry, no cache, no protocol switch.

    [commit] is what an execution leaves behind that no party can take
    back, with the operands that it in fact had (TR02).  Upstream these are
    [RTSys]'s events: numbers and intervals of octets counted from the start
    of the connection.  Downstream: [Put i], the first unit of an answer put
    on stream [i].  The gateway's choice of an answer is a commit too, but
    nobody outside has seen anything of it before [Put].

    The machine (TR03) says what the parties of ONE exchange do with the
    messages of that exchange.  It is a store of the messages written so
    far, by the octets where they stand:

    - a request is written for an exchange at octets that hold no other;
    - the origin takes, as one request, octets at which one was written,
      once; it answers a request that it took, once;
    - the gateway takes, as one response, octets at which one was written,
      once;
    - it settles an exchange once, on a response that it holds or on an
      answer of its own;
    - it puts on an exchange the answer settled for it; a response only on
      the exchange for whose request the origin wrote it: from the
      response's octets to the origin's answer, from there to the request
      that the origin took, from its octets to the exchange that it was
      written for ([belongs]).
    - any party may stop anywhere: reset a stream, close, drop a response,
      give up a request, or do nothing more.  Stopping is always allowed
      and changes nothing in the store.

    It mentions no observation, no conflict and no verdict of HCC-X.
    Whether it accepts too much or too little is not a matter of definition:
    [TRRun.walk_exactly] compares it with an error stated on the execution
    alone.

    [OK p] (TR04): the machine can do [p].  [ok_before], [never_mended]: a
    history that has gone wrong stays wrong whatever follows, an abort
    included.  [first_wrong]: it goes wrong at one commit. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RTSys RTAbort.
Import ListNotations.

(** ** Commits *)
Inductive side := AtClient | AtGate.
Inductive commit :=
| Ev (e : event)              (* on the way up and back, and the gateway's choice *)
| Nt (n : note)               (* an answer because of the closed connection; a response dropped *)
| Put (i : nat)               (* the first unit of the answer on stream i *)
| Quit (w : side) (i : nat)   (* stream i reset, as written or read at this end *)
| Shut                        (* the origin's close, read by the gateway *)
| Left (i : nat).             (* request i given up by the gateway *)

(** ** The machine *)
Inductive basis := From (n : nat) | Mine.
Record store := Store {
  m_sent : list (span * nat);     (* requests written: the octets, the exchange *)
  m_took : list (nat * span);     (* requests taken by the origin: its number, the octets *)
  m_said : list (span * nat);     (* responses written: the octets, the origin's number of the request *)
  m_got : list (nat * span);      (* responses taken by the gateway: its number, the octets *)
  m_ans : list (nat * basis) }.   (* exchanges settled *)
Definition empty_store := Store [] [] [] [] [].
Definition eqs (s r : span) : bool := (fst s =? fst r) && (snd s =? snd r).
Lemma eqs_ok s r : eqs s r = true <-> s = r.
Proof. destruct s, r. unfold eqs. cbn. rewrite andb_true_iff, !Nat.eqb_eq. split; [intros [-> ->]; reflexivity|intros [= -> ->]; auto]. Qed.
Definition by_nat {A} (n : nat) (l : list (nat * A)) : option A := option_map snd (find (fun p => fst p =? n) l).
Definition by_span {A} (s : span) (l : list (span * A)) : option A := option_map snd (find (fun p => eqs (fst p) s) l).
Definition is_in {A} (o : option A) : bool := match o with Some _ => true | None => false end.
(** The exchange for whose request the gateway's n-th response was written. *)
Definition belongs (m : store) (n : nat) : option nat :=
  match by_nat n (m_got m) with
  | Some s => match by_span s (m_said m) with
              | Some j => match by_nat j (m_took m) with Some q => by_span q (m_sent m) | None => None end
              | None => None end
  | None => None end.
Definition settle_on (m : store) i b := if is_in (by_nat i (m_ans m)) then None else Some (Store (m_sent m) (m_took m) (m_said m) (m_got m) (m_ans m ++ [(i, b)])).
Definition does (m : store) (c : commit) : option store :=
  match c with
  | Ev (EFwd i _ a b) => if is_in (by_span (a, b) (m_sent m)) then None else Some (Store (m_sent m ++ [((a, b), i)]) (m_took m) (m_said m) (m_got m) (m_ans m))
  | Ev (ETake j a b) => if is_in (by_span (a, b) (m_sent m)) && negb (existsb (fun p => eqs (snd p) (a, b)) (m_took m)) && negb (is_in (by_nat j (m_took m)))
      then Some (Store (m_sent m) (m_took m ++ [(j, (a, b))]) (m_said m) (m_got m) (m_ans m)) else None
  | Ev (ESaid j a b) => if is_in (by_nat j (m_took m)) && negb (existsb (fun p => snd p =? j) (m_said m)) && negb (is_in (by_span (a, b) (m_said m)))
      then Some (Store (m_sent m) (m_took m) (m_said m ++ [((a, b), j)]) (m_got m) (m_ans m)) else None
  | Ev (EGot n a b) => if is_in (by_span (a, b) (m_said m)) && negb (existsb (fun p => eqs (snd p) (a, b)) (m_got m)) && negb (is_in (by_nat n (m_got m)))
      then Some (Store (m_sent m) (m_took m) (m_said m) (m_got m ++ [(n, (a, b))]) (m_ans m)) else None
  | Ev (ERelay i n) => if is_in (by_nat n (m_got m)) then settle_on m i (From n) else None
  | Ev (EReplace i n) => if is_in (by_nat n (m_got m)) then settle_on m i Mine else None
  | Ev (EOwn i) | Nt (NFail i) => settle_on m i Mine
  | Put i => match by_nat i (m_ans m) with
             | Some (From n) => match belongs m n with Some k => if k =? i then Some m else None | None => None end
             | Some Mine => Some m
             | None => None end
  | Nt (NDrop _ _) | Quit _ _ | Shut | Left _ => Some m
  end.
Fixpoint runs_on (m : store) (p : list commit) : option store :=
  match p with [] => Some m | c :: p => match does m c with Some m' => runs_on m' p | None => None end end.
Definition play (p : list commit) : option store := runs_on empty_store p.
Definition OK (p : list commit) : Prop := play p <> None.

Lemma runs_app p q : forall m, runs_on m (p ++ q) = match runs_on m p with Some m' => runs_on m' q | None => None end.
Proof. induction p as [|c p IH]; intros m; [reflexivity|]. cbn [app runs_on]. destruct (does m c); [apply IH|reflexivity]. Qed.
Theorem ok_start : OK [].
Proof. discriminate. Qed.
Theorem ok_before p q : OK (p ++ q) -> OK p.
Proof. unfold OK, play. rewrite runs_app. destruct (runs_on _ p); [discriminate|auto]. Qed.
Theorem never_mended p q : ~ OK p -> ~ OK (p ++ q).
Proof. intros N K. exact (N (ok_before _ _ K)). Qed.
Lemma ok_dec p : {OK p} + {~ OK p}.
Proof. unfold OK. destruct (play p); [left; discriminate|right; auto]. Qed.
Theorem first_wrong p : ~ OK p -> exists a c b m, p = a ++ c :: b /\ play a = Some m /\ does m c = None.
Proof.
  unfold OK, play. generalize empty_store as m. induction p as [|c p IH]; intros m N; [destruct N; discriminate|]. cbn [runs_on] in N. destruct (does m c) as [m'|] eqn:D.
  - destruct (IH m' N) as (a & c' & b & m2 & -> & P & Q). exists (c :: a), c', b, m2. split; [reflexivity|]. split; [cbn [runs_on]; now rewrite D|exact Q].
  - exists [], c, p, m. auto.
Qed.
(** Stopping is always allowed, and changes nothing. *)
Definition stops (c : commit) : bool := match c with Nt (NDrop _ _) | Quit _ _ | Shut | Left _ => true | _ => false end.
Theorem stops_free m c : stops c = true -> does m c = Some m.
Proof. destruct c as [e|[i|i n]|i|w i| |i]; cbn; intros H; congruence || reflexivity. Qed.
