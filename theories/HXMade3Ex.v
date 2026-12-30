(** * HFX139 (file HXMade3Ex): what was read, on which stream, and for which
      request, one without the other

    Two connections of [HFXH3End.CRun], each with the same response on
    stream 0, a header section and content, of one response.  On both the
    client has opened streams 0 and 4.

    - [ahead]: the server has read the request on stream 4 and nothing on
      stream 0;
    - [both]: it has read a header section on each; that on stream 0 is not
      ended.

    On each the same events are had with the response made for the request
    on stream 0, for that on stream 4, and for none.

    - [ahead_all]: nothing of stream 0 was read; the response is for the
      request on stream 4, or for none, and both are grounded.  For the
      request on stream 0 it is not grounded.  So that nothing was read on a
      stream does not tell that the response there is for no request;
    - [both_all]: a part of the request on stream 0 was read, and not its
      end; for each of the three sources the execution is grounded.  Only
      one has the response on the stream of its request.  So that something
      was read there does not tell that the response is for it: the converse
      of [HXMade3.own_heard] fails.

    The header blocks are not decoded here, and neither end is said to go by
    the protocol.  The response has the block of the requests, whose one line
    is [:method: GET] (entry 17 of the static table), and a response has a
    [:status]: these executions show that the source is not seen on the
    connection, and are not of ends that conform. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFXH3Free HFXBackH3 HXMade3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition blk : bytes := [x00; x00; xd1].
Definition head_ : bytes := [x01; x03] ++ blk.
Definition body_ : bytes := [x00; x01; x61].
Definition ask (i : nat) : cev := CX (XSay AtClient i head_ (UFrame (FHeaders blk)) None).
Definition come (i : nat) : cev := CX (XArrive AtClient i 5).
Definition got (i : nat) : cev := CX (XRead AtServer i head_ (UFrame (FHeaders blk))).
Definition reply : list mev := [MPut 0 (CX (XSay AtServer 0 head_ (UFrame (FHeaders blk)) None)); MPut 0 (CX (XSay AtServer 0 body_ (UFrame (FData [x61])) None))].
Definition before_ahead : list cev := [ask 0; ask 4; come 4; got 4].
Definition before_both : list cev := [ask 0; ask 4; come 4; got 4; come 0; got 0].
Definition with_ (b : list cev) (src : option nat) : list mev := map MConn b ++ MMake src :: reply.
Definition ahead := with_ before_ahead.
Definition both := with_ before_both.

Definition mnext (s : ist) (e : mev) : ist := match e with MPut _ (CX x) | MConn (CX x) => xnext s x | _ => s end.
Definition mok (k : nat) (s : ist) (e : mev) : bool := match e with
  | MMake src => x_live s AtServer && match src with Some j => on_request j | None => true end
  | MPut n (CX x) => xok s x && carries (CX x) && (n <? k)
  | MConn (CX x) => xok s x && negb (carries (CX x))
  | _ => false end.
Fixpoint mgo (k : nat) (s : ist) (l : list mev) : option ist := match l with [] => Some s
  | e :: r => if mok k s e then mgo (match e with MMake _ => S k | _ => k end) (mnext s e) r else None end.
Lemma mgo_run l : forall t s s', MRun t s -> mgo (length (makes t)) s l = Some s' -> MRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s s' R G; cbn [mgo] in G; [injection G as <-; now rewrite app_nil_r|]. destruct (mok _ s e) eqn:K; [|discriminate G].
  replace (t ++ e :: l) with ((t ++ [e]) ++ l) by (now rewrite <- app_assoc). apply (IH _ (mnext s e)).
  - destruct e as [src|n e|e]; [|destruct e as [x|? ?|? ?]|destruct e as [x|? ?|? ?]]; cbn [mok] in K; try discriminate K; cbn [mnext].
    + apply andb_true_iff in K as [K1 K2]. constructor; [exact R|exact K1|]. intros j ->. exact K2.
    + apply andb_true_iff in K as [K K3]. apply andb_true_iff in K as [K1 K2]. exact (MR_put _ _ _ _ _ R (CS_x _ _ _ (xok_step _ _ K1)) K2 (proj1 (Nat.ltb_lt _ _) K3)).
    + apply andb_true_iff in K as [K1 K2]. exact (MR_conn _ _ _ _ R (CS_x _ _ _ (xok_step _ _ K1)) (proj1 (negb_true_iff _) K2)).
  - rewrite makes_app, length_app. destruct e as [src|n e|e]; cbn [makes flat_map app length]; rewrite ?Nat.add_0_r, ?Nat.add_1_r; exact G.
Qed.

Definition three (src : option nat) : Prop := src = Some 0 \/ src = Some 4 \/ src = None.
Lemma ahead_run src : three src -> exists s, MRun (ahead src) s.
Proof. intros [->|[->| ->]]; (eexists; refine (mgo_run _ [] ist0 _ MR_here _); vm_compute; reflexivity). Qed.
Lemma both_run src : three src -> exists s, MRun (both src) s.
Proof. intros [->|[->| ->]]; (eexists; refine (mgo_run _ [] ist0 _ MR_here _); vm_compute; reflexivity). Qed.

(** Any frame of a response in these is of the one made. *)
Lemma no_put b src t1 t2 n e : map MConn b ++ MMake src :: reply = t1 ++ MPut n e :: t2 -> n = 0 /\ exists m, t1 = map MConn b ++ MMake src :: m.
Proof.
  revert t1. induction b as [|x b IH]; intros [|y t1] E; cbn [map app] in E; try discriminate E.
  - injection E as <- E. unfold reply in E. destruct t1 as [|z t1]; [injection E as <- _ _; split; [reflexivity|now exists []]|]. injection E as <- E.
    destruct t1 as [|z t1]; [injection E as <- _ _; split; [reflexivity|eexists; reflexivity]|]. injection E as _ E. destruct t1; discriminate E.
  - injection E as <- E. destruct (IH _ E) as (-> & m & ->). split; [reflexivity|now exists m].
Qed.
Lemma with_makes b src : makes (with_ b src) = [src].
Proof. unfold with_. rewrite makes_app, makes_conns. reflexivity. Qed.
Lemma with_under b src : under (with_ b src) = b ++ under reply.
Proof. unfold with_. rewrite under_app, under_conns. reflexivity. Qed.
Lemma with_source b src i a src' : Source_of (with_ b src) i a src' -> src' = src /\ i = 0.
Proof.
  intros (n & (t1 & txt & u & fs & t2 & E & _) & N). rewrite with_makes in N. pose proof E as E0. apply no_put in E as (-> & m & ->). injection N as <-. split; [reflexivity|].
  unfold with_, reply in E0. rewrite <- app_assoc in E0. apply app_inv_head in E0. cbn [app] in E0. injection E0 as E0. destruct m as [|z m]; [injection E0 as <- _ _ _ _; reflexivity|]. injection E0 as _ E0.
  destruct m as [|z' m]; [injection E0 as <- _ _ _ _; reflexivity|]. injection E0 as _ E0. destruct m; discriminate E0.
Qed.
Lemma with_first b src : at_octet 0 b = 0 -> Put_after (with_ b src) 0 0 0 (map MConn b ++ [MMake src]).
Proof.
  intros A. exists head_, (UFrame (FHeaders blk)), None, (tl reply). split; [unfold with_; now rewrite <- app_assoc|].
  rewrite under_app, under_conns. cbn [under flat_map]. now rewrite app_nil_r.
Qed.
Lemma with_grounded b src : Grounded (with_ b src) <-> forall j, src = Some j -> Heard_of j b.
Proof.
  pose proof under_conns as U. split.
  - intros G j ->. specialize (G (map MConn b) j reply eq_refl). now rewrite U in G.
  - intros H t1 j t2 E. unfold with_ in E.
    assert (X : t1 = map MConn b /\ src = Some j).
    { clear H U. revert t1 E. induction b as [|x b IH]; intros [|y t1] E; cbn [map app] in E; try discriminate E.
      - injection E as -> _. auto.
      - exfalso. injection E as _ E. unfold reply in E. repeat (destruct t1 as [|? t1]; [discriminate E|injection E as _ E]). destruct t1; discriminate E.
      - injection E as <- E. destruct (IH _ E) as [-> ->]. auto. }
    destruct X as [-> ->]. rewrite U. now apply H.
Qed.
Lemma with_own b src : at_octet 0 b = 0 -> (Own_stream (with_ b src) <-> src = Some 0).
Proof.
  intros A. split.
  - intros O. apply (O 0 0 src). exists 0. split; [eexists; exact (with_first b src A)|now rewrite with_makes].
  - intros -> i a src' S. apply with_source in S as [-> ->]. reflexivity.
Qed.
Lemma with_put b src : at_octet 0 b = 0 -> Source_of (with_ b src) 0 0 src.
Proof. intros A. exists 0. split; [eexists; exact (with_first b src A)|now rewrite with_makes]. Qed.
Ltac heard_now := eexists; split; [vm_compute; left; reflexivity|reflexivity].

Theorem ahead_all : ~ Heard_of 0 before_ahead /\ Heard_of 4 before_ahead /\ (forall src, three src -> (exists s, MRun (ahead src) s) /\ under (ahead src) = under (ahead None) /\ Source_of (ahead src) 0 0 src) /\
  Grounded (ahead (Some 4)) /\ Grounded (ahead None) /\ ~ Grounded (ahead (Some 0)).
Proof.
  assert (N : ~ Heard_of 0 before_ahead) by (intros (x & I & _); exact I). assert (F : Heard_of 4 before_ahead) by heard_now. split; [exact N|]. split; [exact F|]. split; [|split; [|split]].
  - intros src T. split; [exact (ahead_run src T)|]. split; [unfold ahead; now rewrite !with_under|]. now apply with_put.
  - apply with_grounded. now intros j [= <-].
  - apply with_grounded. discriminate.
  - intros G. exact (N (proj1 (with_grounded _ _) G 0 eq_refl)).
Qed.
Theorem both_all : Heard_of 0 before_both /\ ~ In (CX (XFin AtClient 0)) (under (both None)) /\ (forall src, three src -> (exists s, MRun (both src) s) /\ under (both src) = under (both None) /\ Source_of (both src) 0 0 src /\ Grounded (both src)) /\
  Own_stream (both (Some 0)) /\ ~ Own_stream (both (Some 4)) /\ ~ Own_stream (both None).
Proof.
  assert (Z : Heard_of 0 before_both) by heard_now. assert (F : Heard_of 4 before_both) by heard_now. split; [exact Z|]. split; [intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I|]. split; [|split; [|split]].
  - intros src T. split; [exact (both_run src T)|]. split; [unfold both; now rewrite !with_under|]. split; [now apply with_put|]. apply with_grounded. intros j ->. destruct T as [T|[T|T]]; [injection T as ->; exact Z|injection T as ->; exact F|discriminate T].
  - now apply with_own.
  - intros O. now apply with_own in O.
  - intros O. now apply with_own in O.
Qed.
