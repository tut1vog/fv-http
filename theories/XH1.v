(** * SD-II-T-I, HTTP/1.1 from HF's client connection (T20, H1)

    HF's client connection ([HFClientConn.KStep]) records each response it
    reads with the number of the request it takes it for
    ([c_got], the key [c_owner]: the first request still waiting).  So
    on HTTP/1.1 the correlation key is the position, given by HF.  As
    for HTTP/2, the server side is mirrored (in-order delivery on one
    connection), an assumption of the extraction (T1-5). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFClientConn HFConnEx.
From FvHttp Require XStream.
Import ListNotations.

Definition v1 := (request + response)%type.

Definition indexed (l : list request) : list (nat * v1) := combine (seq 0 (length l)) (map inl l).
Definition got (l : list (nat * response)) : list (nat * v1) := map (fun x => (fst x, inr (snd x))) l.

Definition xobs_h1 (s : cconn) : @XStream.xobs v1 :=
  XStream.XObs (indexed (c_sent s)) (indexed (c_sent s)) (got (c_got s)) (got (c_got s)) [].

Definition full (_ : v1) : Prop := True.

Theorem h1_cons s : XStream.XCons eq (xobs_h1 s).
Proof. split; intros k v I; exists v; split; [exact I|reflexivity|exact I|reflexivity]. Qed.

Lemma fst_combine {A B} (a : list A) (b : list B) : length a = length b -> map fst (combine a b) = a.
Proof. revert b. induction a as [|x a IH]; intros [|y b] L; cbn in *; try discriminate; [reflexivity|]. f_equal. apply IH. lia. Qed.

Lemma keys_indexed l : XStream.keys (indexed l) = seq 0 (length l).
Proof. unfold XStream.keys, indexed. apply fst_combine. rewrite length_seq, length_map. reflexivity. Qed.

Lemma keys_got l : XStream.keys (got l) = map fst l.
Proof. unfold XStream.keys, got. rewrite map_map. reflexivity. Qed.

(** HF's run [HFConnEx.second_unanswered]: two requests sent, the
    response to the first says close, the client closes, the second
    still waits.  The observation is consistent and incomplete: a gap,
    not a violation (RFC 9112 §9.6: the client may retry it). *)
Theorem h1_unanswered_gap ro : exists s, KRun (mkCcfg ro true Should) cfresh s /\ XStream.XGap eq full (xobs_h1 s) /\ ~ XStream.XViol eq (xobs_h1 s).
Proof.
  destruct (second_unanswered ro) as (s & R & Ls & Lg & _ & _). exists s. split; [exact R|].
  assert (G : XStream.XGap eq full (xobs_h1 s)).
  { split; [|split; [|exact (h1_cons s)]].
    - unfold XStream.XWF, xobs_h1. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx].
      rewrite keys_indexed, keys_got, Lg, Ls.
      split; [apply seq_NoDup|split; [apply seq_NoDup|split; [repeat constructor; intros []|split; [repeat constructor; intros []|]]]].
      split; [intros k [<-|[]]; cbn; auto|intros k []].
    - intros (_ & C & _). unfold xobs_h1 in C. cbn [XStream.wq XStream.rq XStream.wr XStream.rr XStream.cx] in C.
      rewrite keys_indexed, keys_got, Lg, Ls in C. destruct (C 1 ltac:(cbn; auto)) as [[E|[]]|[]]. discriminate E. }
  split; [exact G|intros V; exact (proj2 (proj2 (XStream.xverdicts_disjoint eq full _)) (conj V G))].
Qed.
