(** * SD-II-T-FINAL: the anchors of the HCC-X v0.1 research candidate

    The candidate is three files, unchanged here: HCC-X1 ([XOne],
    [XOneView], [XOneDec]), its HTTP/1.1 instance ([XOneH1B]), and the
    two-hop observation with the proxy's records ([XTwo]).  This file
    states, in one place, the facts the T stage's final report relies on;
    each is a restatement of a theorem proved elsewhere, so that the
    report can name a single list.

    - [end_to_end_hops]: end-to-end safe implies both hops safe;
    - [hops_not_end_to_end]: the converse fails, across versions (HTTP/2
      to HTTP/1.1), with both hops safe and the same response contents,
      by an association conflict only, whose meaning for the client is
      [hops_not_end_to_end_delivery];
    - [six_combinations]: every combination of the six has a safe
      (constructed) two-hop observation;
    - [translation_conflict]: on HF's downgrade of PH-19's request, the
      conversion conflict follows from the translation and one forwarding
      association, [In (1, 0) fq], whatever the proxy's other records
      ([XTwoHF.ph19_convq_any]); without any forwarding association there
      is no conversion conflict to state (F236);
    - [missing_prevents_complete]: an open expectation removal or an
      unknown fate of an upstream final response makes the observation
      not complete; [missing_gap]: with the observation well formed and
      no conflict, that is a gap; [conflict_viol]: with a conflict it is
      a violation whatever is missing (F236);
    - [shared_fetch_viol]: two client exchanges legitimately sharing one
      upstream fetch are judged a violation by [DupRelay] alone, a known
      expressive limit (F235). *)
From Stdlib Require Import List.
From FvHttp Require Import XOneView XOneH1B XOne XTwo.
From FvHttp Require XTwoEx XTwoHF XOneH1Ex.
Import ListNotations.

Theorem end_to_end_hops {HA HB VA VB} (J : judge HA HB VA VB) t : TSafe J t -> JSafe (PA J) (ta t) /\ JSafe (PB J) (tb t).
Proof. exact (tsafe_hops J t). Qed.

Theorem hops_not_end_to_end : exists t : two (@obs view1) hobs,
  JSafe x1p (ta t) /\ JSafe h1p (tb t) /\ TViol XTwoEx.J21 t /\ ~ KDesync XTwoEx.J21 t /\ ~ KConv XTwoEx.J21 t.
Proof.
  exists (XTwoEx.t21 XTwoEx.fr21s). destruct XTwoEx.t73_h21_assoc as (A & B & V & _ & D & C). auto.
Qed.

Theorem hops_not_end_to_end_delivery : exists c y i x z kA kB,
  In c (r (rsp (oa XTwoEx.J21 (XTwoEx.t21 XTwoEx.fr21s)))) /\ rk c = Some kA /\ rs c = Some (wi y) /\
  In y (w (rsp (oa XTwoEx.J21 (XTwoEx.t21 XTwoEx.fr21s)))) /\ In (wi y, Relayed i) (fr (XTwoEx.t21 XTwoEx.fr21s)) /\
  In x (r (rsp (ob XTwoEx.J21 (XTwoEx.t21 XTwoEx.fr21s)))) /\ rs x = Some i /\
  In z (w (rsp (ob XTwoEx.J21 (XTwoEx.t21 XTwoEx.fr21s)))) /\ wi z = i /\ wk z = Some kB /\
  fqc (XTwoEx.t21 XTwoEx.fr21s) = true /\ ~ In (kA, kB) (fq (XTwoEx.t21 XTwoEx.fr21s)).
Proof. exact XTwoEx.t73_delivered. Qed.

Theorem six_combinations :
  TSafe XTwoEx.J11 (XTwoEx.t11 XTwoEx.fr_right true) /\
  TSafe XTwoEx.J22 (XTwoEx.tmux 1 3 1 3 false false [((1, 0), Relayed (1, 0)); ((3, 0), Relayed (3, 0))]) /\
  TSafe XTwoEx.J22 (XTwoEx.tmux 0 4 0 4 false true [((0, 0), Relayed (0, 0)); ((4, 0), Relayed (4, 0))]) /\
  TSafe XTwoEx.J21 (XTwoEx.t21 XTwoEx.fr21) /\
  TSafe XTwoEx.J21 (Two (XTwoEx.mux 0 4 XTwoEx.q1 XTwoEx.f1 false) XOneH1Ex.pipe [(0, 0); (4, 1)] true [] [((0, 0), Relayed (0, 0)); ((4, 0), Relayed (0, 1))] true [] []) /\
  TSafe XTwoEx.J22 (XTwoEx.tmux 1 3 0 4 true false [((1, 0), Relayed (0, 0)); ((3, 0), Relayed (4, 0))]).
Proof.
  exact (conj XTwoEx.t66_h11_safe (conj XTwoEx.t67_h22_safe (conj XTwoEx.t68_h33_safe
        (conj XTwoEx.t69_h21_safe (conj XTwoEx.t70_h31_safe XTwoEx.t71_h23_safe))))).
Qed.

Theorem translation_conflict fq fqc fo fr frc fx fd : In (1, 0) fq ->
  ConvQ XTwoHF.J21 (Two (XTwoHF.ahop 1 XTwoHF.ph19_va) (XTwoHF.bhop XTwoHF.ph19_wr XTwoHF.ph19_rd) fq fqc fo fr frc fx fd).
Proof. intros F. apply XTwoHF.ph19_convq_any with (kB := 0); auto. Qed.

Theorem missing_prevents_complete {HA HB VA VB} (J : judge HA HB VA VB) t :
  (ExpectOpen J t -> ~ TComplete J t) /\
  (forall x, In x (r (rsp (ob J t))) -> finalB J (rv x) = true -> ~ Disposed J t x -> ~ TComplete J t).
Proof. split; [apply expect_open_gap|intros x; apply undisposed_gap]. Qed.

Theorem missing_gap {HA HB VA VB} (J : judge HA HB VA VB) t : TWF J t -> ~ TConflict J t ->
  (ExpectOpen J t \/ exists x, In x (r (rsp (ob J t))) /\ finalB J (rv x) = true /\ ~ Disposed J t x) -> TGap J t.
Proof.
  intros W N [E|(x & X & F & D)]; (split; [exact W|split; [exact N|]]).
  - exact (expect_open_gap J t E).
  - exact (undisposed_gap J t x X F D).
Qed.

Theorem conflict_viol {HA HB VA VB} (J : judge HA HB VA VB) t : TWF J t -> TConflict J t -> TViol J t.
Proof. intros W C. exact (conj W C). Qed.

Theorem shared_fetch_viol :
  JSafe x1p (ta XTwoEx.tshare) /\ JSafe x1p (tb XTwoEx.tshare) /\ TComplete XTwoEx.J22 XTwoEx.tshare /\
  TViol XTwoEx.J22 XTwoEx.tshare /\ DupRelay XTwoEx.J22 XTwoEx.tshare /\ ~ KDesync XTwoEx.J22 XTwoEx.tshare /\
  ~ KConv XTwoEx.J22 XTwoEx.tshare /\ ~ Assoc XTwoEx.J22 XTwoEx.tshare.
Proof. destruct XTwoEx.t81_shared_fetch as (A & B & C & V & D & K & K' & N & _). tauto. Qed.

(** ** The HS 042 witness on HCC-X v0.1 (T-FINAL-L4)
    HCC-X's H1 view keeps the raw status ([h1m]) apart from the role the
    projection gives it ([h1k]); HF's projection makes every status below
    200, 042 included, an interim role ([h1rsp_low]).  The exception for
    the connection's own 408 asks every earlier exchange to have a taken
    final response ([res408_earlier_final]), so on the witness's shape
    (one 042, then the connection's 408 for the next request) the
    exception does not apply and the 408's misattribution stands
    ([XOneH1B.conn_misattr_viol]): the same verdict as HCC v1's
    [FinalOK]. *)
Lemma h1rsp_low r : Response.rsp_status r < 200 -> final1 (h1rsp r) = false.
Proof. intros L. unfold final1, h1rsp. cbn [vrole]. apply PeanoNat.Nat.ltb_lt in L. rewrite L. reflexivity. Qed.

Lemma res408_earlier_final o k : Res408 o k ->
  forall j, j < k -> exists x, In x (br (hr o)) /\ bkey x = Some j /\ hfinal (bval x) = true.
Proof.
  intros (pre & z & prew & y & E & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & F) j J.
  destruct (F j J) as (x & X & K & H). exists x. rewrite E. split; [apply in_or_app; left; exact X|split; assumption].
Qed.
