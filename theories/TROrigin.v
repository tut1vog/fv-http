(** * SD-2.0-VI: whose request a response answers (SD2-F11 to SD2-F13)

    [TRPairs.for_whom] writes the source of a request sent upstream as a
    number, and for one that the intermediary sent of its own accord takes
    a number [own] given from outside.  Nothing in the types keeps [own]
    from being the number of an exchange with the client.  Here the two are
    of different kinds, and a source that is not known is neither.

    - [Origin]: the intermediary itself, or a request of the client.
      [origin_of]: [None] when it is not known; [origin_known]: in an
      execution it always is.
    - [old_numbers], [old_back]: the numbered interface says the same as
      long as no response is given to the number [own]; one way round it
      need not ([TROriginEx]).
    - Three things that [TRPairs.read_of] has in one: which exchange a
      response is for ([Caused]), which response it is ([instance_of]),
      and whether it has been read to its end ([complete]).  [Caused] asks
      whose request the response in fact answers, by the octets it rests
      on; [caused_one]: there is one answer at most. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole.
Import ListNotations.
Set Default Goal Selector "!".

Inductive Origin (Txn : Type) := ProxyOwn | ClientRequest (id : Txn).
Arguments ProxyOwn {Txn}. Arguments ClientRequest {Txn}.

Section Source.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Definition origin_of (t : list (pev F)) (src : option nat) : option (Origin nat) := match src with None => Some ProxyOwn | Some k => option_map (fun x => ClientRequest (fst x)) (nth_error (holds t) k) end.
Theorem origin_known t s y : PairR t s -> In y (sends (F := F) t) -> exists o, origin_of t (sd_src y) = Some o.
Proof.
  intros R I. apply In_nth_error in I as (n & N). destruct (sent_before _ _ _ _ _ _ _ _ _ _ _ R N) as (t1 & e & t2 & E & _ & _ & M). destruct (sd_src y) as [k|]; [|exists ProxyOwn; reflexivity]. destruct M as (i & v & Nh & _). exists (ClientRequest i). cbn. rewrite E.
  destruct (records_kept F t1 (PSend (sd_conn y) e (Some k) :: t2)) as (Eh & _). rewrite Eh, (nth_kept _ _ _ _ Nh). reflexivity.
Qed.

(** ** The response in hand *)
Definition hand_of (t : list (pev F)) (src : HFXProxy.source) : option hand := match src with OfHand k => nth_error (picks t) k | _ => None end.
Definition on_conn (t : list (pev F)) (c : nat) : list sending := filter (fun y => sd_conn y =? c) (sends (F := F) t).
(** Whose request it answers: that of the request whose octets it rests on. *)
Definition Caused (t : list (pev F)) (h : hand) (o : Origin nat) : Prop := exists j z, Rests (up_ev (h_conn h) t) (h_at h) j /\ nth_error (on_conn t (h_conn h)) j = Some z /\ origin_of t (sd_src z) = Some o.
Definition instance_of (h : hand) : nat * nat := (h_conn h, h_at h).
Definition complete (h : hand) : bool := whole_view h.
Theorem caused_one t s h o o' : PairR t s -> Caused t h o -> Caused t h o' -> o = o'.
Proof.
  intros R (j & z & (a & n & L & A) & N & O) (j' & z' & (a' & n' & L' & A') & N' & O'). rewrite L in L'. injection L' as <- <-. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ (h_conn h) R) as (b & Rb).
  assert (j = j') as <- by (apply (of_one _ _ _ _ _ a _ _ Rb); [apply A|apply A']; lia). congruence.
Qed.

(** ** The interface with numbers *)
(** The request it was read for, as the reader counts. *)
Definition Sent_by (t : list (pev F)) (h : hand) (o : Origin nat) : Prop := exists y, nth_error (on_conn t (h_conn h)) (h_for h) = Some y /\ origin_of t (sd_src y) = Some o.
Definition GivenTo (t : list (pev F)) : Prop := forall x src h, Put_out cd sd t x src -> hand_of t src = Some h -> Sent_by t h (ClientRequest (ri_group x)).
Variable own : nat.
Definition Apart (t : list (pev F)) : Prop := forall x src, In (x, src) (gives (F := F) t) -> ri_group x <> own.
Lemma old_numbers t h i : Sent_by t h (ClientRequest i) -> Sent_for cd sd own t h i.
Proof. intros (y & N & O). exists y. split; [exact N|]. destruct (sd_src y) as [k|]; cbn [origin_of for_whom] in *; [|discriminate O]. destruct (nth_error _ k) as [[i' v]|]; [|discriminate O]. cbn in O. congruence. Qed.
Lemma numbers_old t h i : i <> own -> Sent_for cd sd own t h i -> Sent_by t h (ClientRequest i).
Proof. intros N0 (y & N & O). exists y. split; [exact N|]. destruct (sd_src y) as [k|]; cbn [origin_of for_whom] in *; [|congruence]. destruct (nth_error _ k) as [[i' v]|]; cbn in *; congruence. Qed.
Theorem old_back t s : PairR t s -> Read_whole cd sd t -> Apart t -> (GivenBack cd sd own t <-> GivenTo t).
Proof.
  intros R W Ap. split.
  - intros Gb x src h Po H. assert (Gx : In (x, src) (gives (F := F) t)) by (destruct Po as (t1 & y & t2 & E & I & _); rewrite E; unfold gives; rewrite flat_map_app; apply in_or_app; now left). apply numbers_old; [exact (Ap _ _ Gx)|].
    unfold Read_whole, read_wholeb in W. rewrite forallb_forall in W. specialize (W _ Gx). cbn [snd] in W. destruct src as [|k|k]; try discriminate H. cbn [whole_src hand_of] in *. rewrite H in W. unfold whole_view in W. destruct (h_view h) as [n r|] eqn:V; [|discriminate W].
    apply (Gb x (OfHand k) h n r Po). cbn. now rewrite H, V.
  - intros Gt x src h n r Po E. apply old_numbers. apply (Gt x src h Po). destruct (read_there _ _ _ _ _ _ _ _ _ _ _ _ _ R E) as (k & e & fin & -> & N & _). exact N.
Qed.
End Source.
