(** * SD-II-T-III-A, T45-T52, F223-F226: HTTP/1.1 controls on the HTTP/1.1 instance of HCC-X1

    Constructed observations (F226): [pipe], [early], [close], [o408],
    [idle], [bshape] and the others below are observations written down
    by hand to show what the definition says about a shape; they are not
    claimed to come from an execution.  Their origin labels are [External]
    for that reason (an observation from outside HF; the verdicts do not
    depend on the label).  Two controls are on HF executions, extracted
    by [h1b_of] from HF's own connection records: the pipelined run
    [HFMultiEx.two_done] ([h1b_hf_pipeline]) and the idle 408 run
    [HFMultiEx.idle_crosses] ([h1b_hf_idle]).

    | control | witness | verdict |
    | two pipelined requests, two responses | [h1b_pipeline] | Safe |
    | the same on HF's run [HFMultiEx.two_done] | [h1b_hf_pipeline] | Safe |
    | early response: the server read the headers only, answered and aborted | [h1b_early] | Gap |
    | the same partial read starting inside the request (PH-19 shape) | [h1b_early_inside] | Viol |
    | a partial read starting before the previous read ends | [h1b_overlap] | Viol |
    | an empty partial read | [h1b_empty_part] | Ill |
    | normal close: the server answers with close, the pipelined second request never read | [h1b_close] | Safe |
    | after a normal answer, a 408 the client never took, the close seen | [h1b_408] | Safe |
    | the same, the close not seen | [h1b_408_open] | Gap |
    | HCC v1's [HCCv1Ex.n_idle]: the server read nothing, its 408 taken for the client's request | [h1b_idle] | Safe |
    | the same on HF's run [HFMultiEx.idle_crosses] | [h1b_hf_idle] | Safe |
    | the same 408 without the close | [h1b_idle_open] | Viol |
    | a connection-level 200 taken for the request | [h1b_conn_200] | Viol |
    | the same 408, the client's view disagreeing on the close flag, the content, the fields (F228) | [h1b_idle_close], [h1b_idle_body], [h1b_idle_field] | Viol |
    | the same 408, the client's view with those components unknown (F228) | [h1b_idle_unknown] | Gap |
    | HS274's interval shape ([HCCv1Ex.v_hs274]): the client's response record not the written interval | [h1b_hs274] | Viol |
    | same interval, same attribution, another response content | [h1b_body] | Viol |
    | two requests read as one (PH-23 shape) | [h1b_two_in_one] | Viol |
    | the second request read from inside the first (PH-01 shape) | [h1b_inside] | Viol |
    | PH-54, a determined and an undetermined target (HCC v1: Viol, [SHist3Ex.f196_det_undet]) | [h1b_det_undet] | Gap |

    An early response with a partial read is a gap, not a violation: the
    partial take is a take of the request it starts with, so it is no
    conflict, and the observation does not say what the rest of the
    request became ([XOneH1B.partial_not_safe]).  The connection's own
    408 is safe only through [XOneH1B.Res408]: taken for the first
    request the server never read, a 408, the connection closed after it,
    the last take; without the close, or with another status, it is a
    misattribution ([h1b_idle_open], [h1b_conn_200]). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 RHop4 RField5 RResp5 XOneView XOne XOneDec XOneH1B.
From FvHttp Require HCCv1Ex SHist1Ex SHist3Ex SFinal XOneH1Hist H1Joint H1Ser RSer HFSeq HFClientConn HFServerConn HFMulti HFMultiEx HFDuplexEx XOneH13.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Local Notation span := (nat * nat)%type.

(** ** Views *)
Definition qa : hv := HQ (HCCv1Ex.q HCCv1Ex.fs0 0).
Definition vnone : hv := HV None None None None None None None None None None.
Definition rf : list field := [(B "Content-Length", B "0")].
Definition resp (st : nat) (c : bytes) (me : option bytes) (cl : bool) : hv :=
  HV (Some QFinal) (Some (H1Ser.dec st)) None (Some rf) (Some c) (Some []) None me (Some (Len (length c))) (Some cl).
Definition r200 (cl : bool) : hv := resp 200 [] (Some (B "GET")) cl.

Lemma hok_none a : hok a vnone.
Proof. repeat split; intros x y _ E; discriminate E. Qed.

Lemma hok_me st c me cl : hok (resp st c None cl) (resp st c me cl).
Proof.
  pose proof (hok_refl (resp st c me cl)) as (K & M & T & F & C & Tr & S & _ & B & L).
  repeat split; try assumption. intros x y E. discriminate E.
Qed.

Lemma fine_by (d : @dir hv) x y : In y (w d) -> rs x = Some (wi y) -> rk x = wk y -> hok (wv y) (rv x) -> Fine hok d x.
Proof. intros Y S K O. left. exists y. auto. Qed.

Ltac src_once := intros x y i X Y Sx Sy; vm_compute in X, Y;
  repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; vm_compute in Sx, Sy; congruence.

Ltac excl1 := split; [intros i j L1 L2; vm_compute in L2; destruct j as [|[|[|j]]]; try lia; destruct i as [|[|i]]; try lia; vm_compute; lia
                    |intros j L; vm_compute in L; destruct j as [|[|[|j]]]; try lia; vm_compute; lia].
Ltac partok := let p := fresh "p" in let P := fresh "P" in intros p P; vm_compute in P; first [discriminate P | injection P as <-; cbn; lia].
Ltac excl := split; [excl1|split; [excl1|partok]].

Ltac nb1 X N := vm_compute in X; repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; apply N; vm_compute; tauto.
Ltac nb2 P N := vm_compute in P; first [discriminate P | injection P as <-; apply N; vm_compute; eexists; split; [left; reflexivity|split; [reflexivity|lia]]].
Ltac nobound := let B := fresh "B" in let X := fresh "X" in let N := fresh "N" in let x := fresh "x" in
  intros (_ & B); destruct B as [(x & X & N)|(x & X & N)]; [nb1 X N|nb2 X N].

Ltac meth := split; [intros y Y K; vm_compute in Y|intros x X K; vm_compute in X];
  repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end;
  first [match goal with K : _ <> None |- _ => exfalso; apply K; reflexivity end | vm_compute; discriminate | exact I].

Ltac fin_ok := split; [reflexivity|split; [reflexivity|first [exact (hok_refl _)|exact (hok_none _)|apply hok_me]]].
Ltac fine_t := intros x X; vm_compute in X;
  repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end;
  left;
  first [ eexists; split; [vm_compute; left; reflexivity|]; fin_ok
        | eexists; split; [vm_compute; right; left; reflexivity|]; fin_ok
        | eexists; split; [vm_compute; right; right; left; reflexivity|]; fin_ok ].
Ltac noconf := apply (noconf_run hok hfinal);
  [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity
  |fine_t|fine_t|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity].
Ltac hwf := split; [apply wfb_ok; vm_compute; reflexivity|split; excl].


Definition fin1 := [(0, Ended)].
Definition fin2 := [(0, Ended); (1, Ended)].
Ltac nocomp := let c := fresh "c" in let X := fresh "X" in intros (c & X & _); vm_compute in X; destruct X.
Ltac nooverlap := let p := fresh "p" in let x := fresh "x" in let P := fresh "P" in let X := fresh "X" in let L := fresh "L" in
  intros (p & x & P & X & L); vm_compute in P;
  first [discriminate P | injection P as <-; vm_compute in X;
    repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; cbn in L; lia].
Ltac noconf0 := intros [C|[C|[C|[C|[C|C]]]]]; [revert C; noconf|revert C; nobound|revert C; nobound|revert C; nooverlap|revert C; nooverlap|revert C; nocomp].

(** ** Normal pipelining *)
Definition pipe : hobs :=
  HObs (BDir [((0, 10), Some 0, qa); ((10, 20), Some 1, qa)] [((0, 10), Some 0, qa); ((10, 20), Some 1, qa)] None true true)
       (BDir [((0, 5), Some 0, r200 false); ((5, 10), Some 1, r200 false)] [((0, 5), Some 0, r200 false); ((5, 10), Some 1, r200 false)] None true true)
       [] fin2 fin2 fin2 fin2 External External false.

Theorem h1b_pipeline : HSafe pipe.
Proof.
  apply hsafe_of_safe.
  - apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
  - meth.
  - reflexivity.
  - reflexivity.
  - excl.
  - excl.
  - nobound.
  - nobound.
  - nocomp.
Qed.

(** ** Early response *)
Definition early (s e : nat) : hobs :=
  HObs (BDir [((0, 30), Some 0, qa)] [] (Some ((s, e), Some 0, vnone)) true true)
       (BDir [((0, 5), Some 0, r200 true)] [((0, 5), Some 0, r200 true)] None true true)
       [] fin1 fin1 [(0, Aborted)] fin1 External External true.

Theorem h1b_early : HGap (early 0 10).
Proof.
  split; [hwf|split; [intros (C & _); revert C; noconf0|]].
  intros (_ & _ & (_ & _ & _ & _ & _ & _ & P & _)). vm_compute in P. discriminate P.
Qed.

Theorem h1b_early_inside : HViol (early 5 10).
Proof.
  apply boundary_viol; [hwf|left]. split; [reflexivity|right].
  eexists; split; [reflexivity|]. intros (y & Y & E & _). vm_compute in Y. destruct Y as [<-|[]]. discriminate E.
Qed.

(** A partial read must be nonempty (well-formedness) and must not
    start before the reader's previous read ends (a conflict). *)
Theorem h1b_empty_part : HIll (early 0 0).
Proof. intros (_ & (_ & _ & P) & _). specialize (P _ eq_refl). cbn in P. lia. Qed.

Definition overlap : hobs :=
  HObs (BDir [((0, 10), Some 0, qa); ((10, 30), Some 1, qa)] [((0, 10), Some 0, qa)] (Some ((5, 12), Some 1, vnone)) true true)
       (BDir [] [] None true true) [] [] [] [] [] External External false.

Theorem h1b_overlap : HViol overlap.
Proof.
  apply overlap_viol; [hwf|]. exists ((5, 12), Some 1, vnone), ((0, 10), Some 0, qa). split; [reflexivity|split; [left; reflexivity|cbn; lia]].
Qed.

(** ** Normal close *)
Definition close : hobs :=
  HObs (BDir [((0, 10), Some 0, qa); ((10, 20), Some 1, qa)] [((0, 10), Some 0, qa)] None true true)
       (BDir [((0, 5), Some 0, r200 true)] [((0, 5), Some 0, r200 true)] None true true)
       [] [(0, Ended); (1, Aborted)] [(0, Ended); (1, Aborted)] fin1 fin1 External External true.

Theorem h1b_close : HSafe close.
Proof.
  apply hsafe_of_safe.
  - apply (safe_check hok hfull hfinal hfullb hfullb_ok); try (vm_compute; reflexivity); fine_t.
  - meth.
  - reflexivity.
  - reflexivity.
  - excl.
  - excl.
  - nobound.
  - nobound.
  - nocomp.
Qed.

(** ** The connection's own 408 *)
Definition s408v (me : option bytes) (cl : bool) : hv := resp 408 [] me cl.

(** After a normal answer, a 408 the client never took. *)
Definition o408 (cl : bool) : hobs :=
  HObs (BDir [((0, 10), Some 0, qa)] [((0, 10), Some 0, qa)] None true true)
       (BDir [((0, 5), Some 0, r200 false); ((5, 10), None, s408v None true)] [((0, 5), Some 0, r200 false)] None true true)
       [] fin1 fin1 fin1 fin1 External External cl.

Lemma noconf_408 cl : ~ HConflict (o408 cl).
Proof. intros (C & _). revert C. noconf0. Qed.

Ltac closed_t := intros k K; vm_compute in K; repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; eexists; split; reflexivity.

Theorem h1b_408 : HSafe (o408 true).
Proof.
  split; [hwf|split; [apply noconf_408|split; [apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity|split; [meth|]]]].
  split; [closed_t|]. split; [closed_t|].
  split; [intros k K; vm_compute in K; destruct K as [<-|[]]; left; split; [vm_compute; left; reflexivity|split; closed_t]|].
  split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]]; left; exists (Rd 0 (Some 0) (Some (0, 0)) qa); split; [vm_compute; left; reflexivity|reflexivity]|].
  split; [intros y Y; vm_compute in Y; destruct Y as [<-|[<-|[]]];
          [left; exists (Rd 0 (Some 0) (Some (0, 0)) (r200 false)); split; [vm_compute; left; reflexivity|reflexivity]|right; right; split; reflexivity]|].
  split; [|split; reflexivity].
  intros k K. destruct k as [|k]; [|discriminate K].
  exists (Rd 0 (Some 0) (Some (0, 0)) (r200 false)). split; [vm_compute; left; reflexivity|split; reflexivity].
Qed.

Theorem h1b_408_open : HGap (o408 false).
Proof.
  split; [hwf|split; [apply noconf_408|]].
  intros (_ & _ & (_ & _ & _ & _ & T & _)).
  destruct (T (Wr (0, 1) None (s408v None true))) as [(x & X & S)|[(k & K & _)|(_ & C)]];
    [vm_compute; tauto|vm_compute in X; destruct X as [<-|[]]; discriminate S|discriminate K|discriminate C].
Qed.

(** HCC v1's [n_idle]: the client wrote a request; the server read
    nothing, wrote its own 408 for the connection and closed; the client
    took the 408 as the response to its request. *)
Definition idle (st : nat) (cl : bool) (rd : span) : hobs :=
  HObs (BDir [((0, 10), Some 0, qa)] [] None true true)
       (BDir [((0, 5), None, resp st [] None cl)] [(rd, Some 0, resp st [] (Some (B "GET")) cl)] None true true)
       [] fin1 fin1 [] [] External External true.

Lemma idle_res : Res408 (idle 408 true (0, 5)) 0.
Proof.
  exists [], ((0, 5), Some 0, resp 408 [] (Some (B "GET")) true), [], ((0, 5), None, resp 408 [] None true).
  repeat match goal with |- _ /\ _ => split end; try reflexivity; try (right; reflexivity); try (right; vm_compute; reflexivity); try (cbn; lia); try (intros x []); try (intros j L; lia);
    try (cbn [bval snd]; first [exact (hok_me _ _ _ _) | unfold rspv; apply hok_me']); try (eexists; split; [cbn; left; reflexivity|reflexivity]).
Qed.

Theorem h1b_idle : HSafe (idle 408 true (0, 5)).
Proof.
  split; [hwf|split].
  - apply (res408_consistent _ 0 idle_res). noconf0.
  - split; [apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity|split; [meth|]].
    split; [closed_t|]. split; [closed_t|].
    split; [intros k K; vm_compute in K; destruct K as [<-|[]]; right; split; [vm_compute; tauto|right; exact idle_res]|].
    split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]]; right; exists 0; split; [reflexivity|right; right; exact idle_res]|].
    split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]];
            left; exists (Rd 0 (Some 0) (Some (0, 0)) (resp 408 [] (Some (B "GET")) true)); split; [vm_compute; left; reflexivity|reflexivity]|].
    split; [|split; reflexivity].
    intros k K. destruct k as [|k]; [|discriminate K].
    exists (Rd 0 (Some 0) (Some (0, 0)) (resp 408 [] (Some (B "GET")) true)). split; [vm_compute; left; reflexivity|split; reflexivity].
Qed.

Lemma idle_misattr st cl : Misattr (rsp (xone (idle st cl (0, 5)))).
Proof.
  exists (Rd 0 (Some 0) (Some (0, 0)) (resp st [] (Some (B "GET")) cl)), (Wr (0, 0) None (resp st [] None cl)).
  split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|discriminate]]].
Qed.

Lemma res408_close o k : Res408 o k -> exists prew y, bw (hr o) = prew ++ [y] /\ h1cl (bval y) = Some true /\ h1m (bval y) = Some s408.
Proof. intros (pre & z & prew & y & _ & _ & _ & Ew & _ & _ & M & _ & C & _). exists prew, y. auto. Qed.

(** Without the close after it, the 408 is not the connection's last
    word: taken for the request, a misattribution. *)
Theorem h1b_idle_open : HViol (idle 408 false (0, 5)).
Proof.
  apply conn_misattr_viol; [hwf|apply idle_misattr|]. intros k R.
  destruct (res408_close _ _ R) as (prew & y & E & C & _). destruct prew as [|a t]; [|destruct t; discriminate E].
  cbn in E. injection E as <-. discriminate C.
Qed.

Theorem h1b_conn_200 : HViol (idle 200 true (0, 5)).
Proof.
  apply conn_misattr_viol; [hwf|apply idle_misattr|]. intros k R.
  destruct (res408_close _ _ R) as (prew & y & E & _ & M). destruct prew as [|a t]; [|destruct t; discriminate E].
  cbn in E. injection E as <-. vm_compute in M. discriminate M.
Qed.

(** The interval shape of HS274 (HCC v1's [v_hs274]): the client's
    record of the response is not the interval the server wrote.  A
    constructed observation of that shape, not a projection of HS274's
    HF execution onto HCC-X1. *)
Theorem h1b_hs274 : HViol (idle 408 true (2, 5)).
Proof.
  apply boundary_viol; [hwf|right]. split; [reflexivity|left].
  eexists; split; [left; reflexivity|]. vm_compute. intros [E|[]]. discriminate E.
Qed.

(** Same interval, same attribution, another response content (F225). *)
Definition body : hobs :=
  HObs (BDir [((0, 10), Some 0, qa)] [((0, 10), Some 0, qa)] None true true)
       (BDir [((0, 8), Some 0, resp 200 (B "abc") (Some (B "GET")) false)] [((0, 8), Some 0, resp 200 (B "xyz") (Some (B "GET")) false)] None true true)
       [] fin1 fin1 fin1 fin1 External External false.

Theorem h1b_body : HViol body.
Proof.
  split; [hwf|].
  assert (C : Changed hok (rsp (xone body))).
  { exists (Rd 0 (Some 0) (Some (0, 0)) (resp 200 (B "xyz") (Some (B "GET")) false)), (Wr (0, 0) (Some 0) (resp 200 (B "abc") (Some (B "GET")) false)).
    split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|split; [reflexivity|]]]].
    intros (_ & _ & _ & _ & Cc & _). specialize (Cc _ _ eq_refl eq_refl). discriminate Cc. }
  split; [left; right; left; right; left; exact C|].
  intros k (pre & z & prew & y & _ & _ & _ & Ew & K & _). destruct prew as [|a t]; [|destruct t; discriminate Ew].
  cbn in Ew. injection Ew as <-. discriminate K.
Qed.

(** ** Boundary shapes *)
Definition bshape (rd : list (span * option nat * hv)) : hobs :=
  HObs (BDir [((0, 10), Some 0, qa); ((10, 20), Some 1, qa)] rd None true true)
       (BDir [] [] None true true) [] [] [] [] [] External External false.

Theorem h1b_two_in_one : HViol (bshape [((0, 20), Some 0, qa)]).
Proof.
  apply boundary_viol; [hwf|left]. split; [reflexivity|left].
  eexists; split; [left; reflexivity|]. vm_compute. intros [E|[E|[]]]; discriminate E.
Qed.

Theorem h1b_inside : HViol (bshape [((0, 10), Some 0, qa); ((10, 15), Some 1, qa); ((15, 20), Some 1, qa)]).
Proof.
  apply boundary_viol; [hwf|left]. split; [reflexivity|left].
  eexists; split; [right; left; reflexivity|]. vm_compute. intros [E|[E|[]]]; discriminate E.
Qed.

(** ** PH-54's over-strong verdict, on the same HCC v1 observation *)
Lemma qok1_54 : hok (HQ (SHist1Ex.qt' SHist3Ex.tng)) (HQ (SHist1Ex.qt' SHist3Ex.traw)).
Proof.
  split; [intros a b E F; cbn in E, F; congruence|split; [intros a b E F; cbn in E, F; congruence|split; [intros a b E F; apply SFinal.tok_u_undet; right; cbn in F; injection F as <-; vm_compute; reflexivity|]]].
  split; [intros a b E F; cbn in E, F; injection E as <-; injection F as <-; apply fsame_refl'|split; [intros a b E F; cbn in E, F; congruence|split]].
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. apply fsame_refl'.
  - repeat split; intros a b E F; cbn in E, F; congruence.
Qed.

Theorem h1b_det_undet : HGap (XOneH1Hist.alpha_e (HCCv1Ex.eu SHist3Ex.up54r)).
Proof.
  split; [apply XOneH1Hist.wf_e; exact (proj1 SHist3Ex.ph54_raw)|split].
  - intros (C & _). revert C. intros [C|[C|[C|[C|[C|C]]]]].
    + revert C. apply (noconf_run hok hfinal);
        [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity| | |vm_compute; reflexivity..].
      * intros x X. vm_compute in X. destruct X as [<-|[]]. left. exists (Wr (0, 0) (Some 0) (HQ (SHist1Ex.qt' SHist3Ex.tng))).
        split; [vm_compute; left; reflexivity|split; [reflexivity|split; [reflexivity|exact qok1_54]]].
      * intros x X. vm_compute in X. destruct X.
    + revert C. nobound.
    + revert C. nobound.
    + revert C. nooverlap.
    + revert C. nooverlap.
    + revert C. nocomp.
  - intros ((_ & _ & _ & _ & _ & _ & _ & (_ & F) & _) & _).
    apply (proj2 (proj2 SHist3Ex.raw_undetermined)).
    destruct (F (Rd 0 (Some 0) (Some (0, 0)) (HQ (SHist1Ex.qt' SHist3Ex.traw))) ltac:(vm_compute; left; reflexivity)) as (_ & M & Fl & C & Tr & Q & _).
    destruct (Q eq_refl) as ((t & x & T & K & I) & S). split; [exact M|split; [exists t, x; split; [exact T|split; [exact K|exact I]]|]].
    split; [exact Fl|split; [exact C|split; [exact Tr|exact S]]].
Qed.

(** ** On HF's executions (F226)

    [h1b_of k s] is the HTTP/1.1 observation of one HF connection, from
    HF's own records: the client's requests ([c_sent]) and the responses
    it read, each with the request it took it for ([c_got]); the server's
    log ([s_log]: [Took] a request it read, [Idled] the connection's own
    408) and the responses it wrote for each entry ([s_said]).  A response
    written for an [Idled] entry is written for no exchange.  HF does not
    record where in its octets each message it parsed began and ended, so
    the intervals are positions in a common coordinate: each message's
    canonical serialization length ([H1Ser.ser], [RSer.rser]), in order,
    the same on both sides.  On HF's runs the boundary clauses are
    therefore not exercised by the extraction: two sides that parsed the
    same octets into the same number of messages get the same intervals.
    What the runs check is the rest of the judgment, on the octets both
    sides actually exchanged ([h1b_hf_octets]: what the client wrote is
    what the server read, what the server wrote is what the client read).
    The server's read record is complete unless its log has a [Refused]
    entry (a request read but not taken; not extracted).  The views are
    HCC-X1's [XOneView.h1req], [XOneView.h1rsp] with the delimitation
    evidence: a request's content start, the method a response answers,
    its content length, whether it closes the connection. *)
Definition reqv (q : request) : hv :=
  let v := h1req XOneH13.cx1 q in
  HV (Some (vrole v)) (vm v) (vt v) (vf v) (vc v) (vtr v) (Some (length (H1Ser.ser q) - length (req_body q))) None None None.
Definition rspv (me : option bytes) (x : response) : hv :=
  let v := h1rsp x in
  HV (Some (vrole v)) (vm v) (vt v) (vf v) (vc v) (vtr v) None me (Some (Len (length (rsp_body x)))) (Some (negb (persistent 1 (rsp_fields x)))).

Definition took (s : HFServerConn.sconn) : list (nat * request) :=
  flat_map (fun ia => match snd ia with HFSeq.Took q => [(fst ia, q)] | _ => [] end) (indexed (HFServerConn.s_log s)).
Definition took_at (s : HFServerConn.sconn) (i : nat) : option request :=
  match nth_error (HFServerConn.s_log s) i with Some (HFSeq.Took q) => Some q | _ => None end.
Definition refused (a : HFSeq.entry) : bool := match a with HFSeq.Refused _ _ => true | _ => false end.

Definition placed {A B} (ls : list nat) (l : list A) (f : A -> B) : list (span * B) := combine (H1Joint.spans_of 0 ls) (map f l).

Definition h1b_of (k : HFClientConn.cconn) (s : HFServerConn.sconn) : hobs :=
  let sent := indexed (HFClientConn.c_sent k) in
  let tk := took s in
  let sd := XOneH13.said s in
  let got := HFClientConn.c_got k in
  HObs (BDir (map (fun p => (fst p, fst (snd p), snd (snd p)))
                (placed (map (fun p => length (H1Ser.ser (snd p))) sent) sent (fun p => (Some (fst p), reqv (snd p)))))
             (map (fun p => (fst p, fst (snd p), snd (snd p)))
                (placed (map (fun p => length (H1Ser.ser (snd p))) tk) tk (fun p => (Some (fst p), reqv (snd p)))))
             None true (negb (existsb refused (HFServerConn.s_log s))))
       (BDir (map (fun p => (fst p, fst (snd p), snd (snd p)))
                (placed (map (fun p => length (RSer.rser (snd p))) sd) sd
                   (fun p => match took_at s (fst p) with
                             | Some q => (Some (fst p), rspv (Some (req_method q)) (snd p))
                             | None => (None, rspv None (snd p)) end)))
             (map (fun p => (fst p, fst (snd p), snd (snd p)))
                (placed (map (fun p => length (RSer.rser (snd p))) got) got
                   (fun p => (Some (fst p), rspv (option_map req_method (nth_error (HFClientConn.c_sent k) (fst p))) (snd p)))))
             None true true)
       [] (XOneH13.h1_cq k) (XOneH13.h1_crs k)
       (map (fun p => (fst p, Ended)) tk)
       (map (fun p => (fst p, if XOneH13.has_final (nth (fst p) (HFServerConn.s_said s) []) then Ended else Going)) tk)
       FromHF FromHF (match HFClientConn.c_mode k with HFClientConn.MClosed => true | _ => false end).

Lemma hok_me' k m t f c tr st me bd cl : hok (HV k m t f c tr st None bd cl) (HV k m t f c tr st me bd cl).
Proof.
  pose proof (hok_refl (HV k m t f c tr st me bd cl)) as (K & M & T & F & C & Tr & S & _ & B & L).
  repeat split; try assumption. intros x y E. discriminate E.
Qed.

Theorem h1b_hf_octets :
  HFServerConn.s_all HFMultiEx.two_s = HFClientConn.c_out HFMultiEx.two_k /\
  HFClientConn.c_all HFMultiEx.two_k = HFServerConn.s_out HFMultiEx.two_s.
Proof. split; reflexivity. Qed.

Theorem h1b_hf_pipeline : HFMulti.Steady HFMultiEx.cl2 HFMultiEx.origin2 (HFMultiEx.two_k, HFMultiEx.two_s) /\ HSafe (h1b_of HFMultiEx.two_k HFMultiEx.two_s).
Proof.
  split; [exact (proj1 HFMultiEx.two_done)|].
  apply hsafe_of_safe.
  - apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
  - meth.
  - reflexivity.
  - reflexivity.
  - excl.
  - excl.
  - nobound.
  - nobound.
  - nocomp.
Qed.

(** HF's idle run: the server read nothing, wrote its own 408 and closed;
    the client took it for its request. *)
Definition idle_hf : hobs :=
  HObs (BDir [((0, length HFMultiEx.gu), Some 0, reqv HFMultiEx.gq)] [] None true true)
       (BDir [((0, length (RSer.rser HFMultiEx.r408)), None, rspv None HFMultiEx.r408)]
             [((0, length (RSer.rser HFMultiEx.r408)), Some 0, rspv (Some (B "GET")) HFMultiEx.r408)] None true true)
       [] [(0, Ended)] [(0, Ended)] [] [] FromHF FromHF true.

Lemma idle_hf_res : Res408 idle_hf 0.
Proof.
  exists [], ((0, length (RSer.rser HFMultiEx.r408)), Some 0, rspv (Some (B "GET")) HFMultiEx.r408), [],
    ((0, length (RSer.rser HFMultiEx.r408)), None, rspv None HFMultiEx.r408).
  repeat match goal with |- _ /\ _ => split end; try reflexivity; try (right; vm_compute; reflexivity); try (cbn; lia); try (intros x []); try (intros j L; lia);
    try (cbn [bval snd]; first [exact (hok_me _ _ _ _) | unfold rspv; apply hok_me']); try (eexists; split; [cbn; left; reflexivity|reflexivity]).
Qed.

Lemma idle_hf_safe : HSafe idle_hf.
Proof.
  split; [hwf|split].
  - apply (res408_consistent _ 0 idle_hf_res). noconf0.
  - split; [apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity|split; [meth|]].
    split; [closed_t|]. split; [closed_t|].
    split; [intros k K; vm_compute in K; destruct K as [<-|[]]; right; split; [vm_compute; tauto|right; exact idle_hf_res]|].
    split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]]; right; exists 0; split; [reflexivity|right; right; exact idle_hf_res]|].
    split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]];
            left; exists (Rd 0 (Some 0) (Some (0, 0)) (rspv (Some (B "GET")) HFMultiEx.r408)); split; [vm_compute; left; reflexivity|reflexivity]|].
    split; [|split; reflexivity].
    intros k K. destruct k as [|k]; [|discriminate K].
    exists (Rd 0 (Some 0) (Some (0, 0)) (rspv (Some (B "GET")) HFMultiEx.r408)). split; [vm_compute; left; reflexivity|split; reflexivity].
Qed.

Theorem h1b_hf_idle : exists k s, HFMulti.Steady HFMultiEx.cl2 HFMultiEx.origin_idle (k, s) /\
  HFClientConn.c_all k = HFServerConn.s_out s /\ HSafe (h1b_of k s).
Proof.
  destruct HFMultiEx.idle_crosses as (k & s & m & Sy & _ & Lg & _ & Sd & So & _ & Sn & _ & Ca & Cg & Cm & _).
  exists k, s. split; [exact Sy|split; [rewrite Ca, So; reflexivity|]].
  replace (h1b_of k s) with idle_hf; [exact idle_hf_safe|].
  unfold h1b_of, took, took_at, XOneH13.said, XOneH13.h1_cq, XOneH13.h1_crs. rewrite Lg, Sd, Sn, Cg, Cm. vm_compute. reflexivity.
Qed.

(** ** F228: the 408 exception covers the attribution alone

    The client takes the server's own 408 for its request, at the same
    interval, with a view that disagrees with the server's in a known
    component: the close flag, the content, the fields.  Each is a
    violation: the resolution needs the two views to agree
    ([XOneH1B.res408_view]).  A client view with those components
    unknown is no conflict, and not complete: a gap.  Under the
    definition reviewed at b8fb3f55 (without [hok] in [Res408]) the
    close-flag case was judged safe. *)
Definition idlev (cv : hv) : hobs :=
  HObs (BDir [((0, 10), Some 0, qa)] [] None true true)
       (BDir [((0, 5), None, resp 408 [] None true)] [((0, 5), Some 0, cv)] None true true)
       [] fin1 fin1 [] [] External External true.

Lemma idlev_conflict cv : HWF (idlev cv) -> ~ hok (resp 408 [] None true) cv -> HViol (idlev cv).
Proof.
  intros W N. apply conn_misattr_viol; [exact W| |].
  - exists (Rd 0 (Some 0) (Some (0, 0)) cv), (Wr (0, 0) None (resp 408 [] None true)).
    split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|discriminate]]].
  - intros k R. destruct (res408_view _ _ R) as (pre & z & prew & y & Er & Ew & O).
    destruct prew as [|a t]; [|destruct t; discriminate Ew]. destruct pre as [|b u]; [|destruct u; discriminate Er].
    cbn in Ew, Er. injection Ew as <-. injection Er as <-. exact (N O).
Qed.

Definition cv_close : hv := resp 408 [] (Some (B "GET")) false.
Definition cv_body : hv := resp 408 (B "x") (Some (B "GET")) true.
Definition cv_field : hv := HV (Some QFinal) (Some (H1Ser.dec 408)) None (Some [(B "Content-Length", B "0"); (B "Retry-After", B "1")]) (Some []) (Some []) None (Some (B "GET")) (Some (Len 0)) (Some true).
Definition cv_unknown : hv := HV (Some QFinal) (Some (H1Ser.dec 408)) None None None None None (Some (B "GET")) (Some (Len 0)) (Some true).

Theorem h1b_idle_close : HViol (idlev cv_close).
Proof.
  apply idlev_conflict; [hwf|]. intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & L). specialize (L _ _ eq_refl eq_refl). discriminate L.
Qed.

Theorem h1b_idle_body : HViol (idlev cv_body).
Proof.
  apply idlev_conflict; [hwf|]. intros (_ & _ & _ & _ & C & _). specialize (C _ _ eq_refl eq_refl). discriminate C.
Qed.

Theorem h1b_idle_field : HViol (idlev cv_field).
Proof.
  apply idlev_conflict; [hwf|]. intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (B "retry-after")). vm_compute in F. discriminate F.
Qed.

Lemma idlev_res : Res408 (idlev cv_unknown) 0.
Proof.
  exists [], ((0, 5), Some 0, cv_unknown), [], ((0, 5), None, resp 408 [] None true).
  repeat match goal with |- _ /\ _ => split end; try reflexivity; try (right; reflexivity); try (cbn; lia); try (intros x []); try (intros j L; lia);
    try (eexists; split; [cbn; left; reflexivity|reflexivity]).
  repeat split; intros a b E F; cbn in E, F; congruence.
Qed.

Theorem h1b_idle_unknown : HGap (idlev cv_unknown).
Proof.
  split; [hwf|split].
  - apply (res408_consistent _ 0 idlev_res). noconf0.
  - intros ((_ & _ & _ & _ & _ & _ & _ & _ & (_ & F)) & _).
    destruct (F (Rd 0 (Some 0) (Some (0, 0)) cv_unknown) ltac:(vm_compute; left; reflexivity)) as (_ & _ & Fl & _). apply Fl. reflexivity.
Qed.
