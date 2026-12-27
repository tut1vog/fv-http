(** * SD-II-T-III-B, T70, T76-T78: HTTP/2 to HTTP/1.1 and HTTP/3 to HTTP/1.1 from HF's downgrade

    The two-hop observation of one stream forwarded by HF's translator
    ([H2Trans.serialize]) to an HTTP/1.1 back end ([Stream.stream]):

    - hop A (HTTP/2 or HTTP/3): the client wrote, and the proxy read, the
      request HF's message layer accepted ([H2Msg.accept], or
      [H3Msg.h3_accept]), with its view [XOneView.rqview] (stream [sid]);
    - hop B (HTTP/1.1, [XOneH1B]): the proxy's write record is what its
      bytes encode under the strict grammar ([stream strict]): the
      requests a strict reader delimits, in canonical coordinates as in
      [XOneH1Ex.h1b_of]; the origin's read record is what the back-end
      profile [b] reads from the same bytes;
    - the proxy's forwarding record: stream [sid] as exchange [0] of B,
      complete; no request of its own; no response (HF's translator has
      none), so the two-hop observation is never complete.

    The write record of hop B is the encoded message, not the message
    the proxy meant to write: a translator's intention is the request it
    read on A, and comparing that intention with what the origin read
    would mix the conversion into the back-end hop.  With the encoded
    record, the back-end hop is a hop of HTTP/1.1 like any other, and the
    conversion is the relation between A's request and B's encoded
    requests.

    Results (all computed from HF's functions; the records are labelled
    [External], since they are built from HF's message-layer and receiver
    results, not from a connection-level execution):

    - [t76_ph19_h2]: PH-19's shape (H2.CL, [BfClVerbatim] on a message
      without content-length): both hops are free of conflict (the strict
      and the lenient reader delimit the same two requests), and the
      two-hop observation is a violation of the conversion kind: the
      forwarded request lost its content ([ConvQ]), and the origin was
      given a second request that no stream of A asked for ([Orphan]).
      Each hop is consistent; the cross-protocol communication is not.
    - [t76_ph19_h3]: the same from HTTP/3 ([h3_accept] gives the same
      request).
    - [t76_base_h2], [t76_base_h3]: the contrast, [BfClFromData] on the
      same message: no conflict of any kind.
    - [t77_ph24_ws]: the content-start case of HF's downgrade
      ([DowngradeUnchecked.ex_method_ws_smuggles]): the strict grammar
      refuses the proxy's bytes, the back end that parses the request
      line on whitespace reads two requests; a violation of the back-end
      kind ([HopConf]: the origin read requests the proxy's bytes do not
      encode), with the forwarding dangling. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Stream Downgrade H2Msg H2Trans XOneView XOneH1B XOneH1Ex XOne XOneDec XTwo.
From FvHttp Require DowngradeUnchecked H3Msg H1Joint XTwoEx.
Import ListNotations.

Definition hst (n : nat) : list (nat * st) := map (fun k => (k, Ended)) (seq 0 n).

Definition placedq (l : list request) : list ((nat * nat) * option nat * hv) :=
  map (fun p => (fst p, fst (snd p), snd (snd p)))
    (placed (map (fun p => length (H1Ser.ser (snd p))) (indexed l)) (indexed l) (fun p => (Some (fst p), reqv (snd p)))).

(** Hop B: the proxy wrote [wr] (its encoded requests), the origin read [rd]. *)
Definition bhop (wr rd : list request) : hobs :=
  HObs (BDir (placedq wr) (placedq rd) None true true) (BDir [] [] None true true)
       [] (hst (length wr)) [] (hst (length rd)) [] External External false.

(** Hop A: stream [sid] carrying [v], read by the proxy. *)
Definition ahop (sid : nat) (v : view1) : @obs view1 :=
  Obs (Dir [Wr (sid, 0) (Some sid) v] [Rd 0 (Some sid) (Some (sid, 0)) v] true true) (Dir [] [] true true)
      [(sid, Ended)] [] [(sid, Ended)] [] External External.

Definition dtwo (sid : nat) (v : view1) (wr rd : list request) : two (@obs view1) hobs :=
  Two (ahop sid v) (bhop wr rd) [(sid, 0)] true [] [] true [] [].

(** HTTP/2 or HTTP/3 to HTTP/1.1. *)
Definition J21 := jd x1p h1p p1 v1of.

Definition downgrade (acc : option H2Msg.h2req) (sid : nat) (fs : list field) (t : tprofile) (b : Profile) : option (two (@obs view1) hobs) :=
  match acc with
  | Some q => let x := serialize t q in Some (dtwo sid (rqview fs (q_body q) (q_trailers q)) (fst (stream strict x)) (fst (stream b x)))
  | None => None
  end.


Ltac inl := repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end.
Ltac x1fine := intros x X; vm_compute in X; inl; (left; first [eexists; split; [vm_compute; left; reflexivity|split; [reflexivity|split; [reflexivity|apply vok1_refl]]] | eexists; split; [vm_compute; right; left; reflexivity|split; [reflexivity|split; [reflexivity|apply vok1_refl]]]]).
Ltac x1noconf := apply (noconf_run vok1 final1);
  [apply wfb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity|apply onceb_ok; vm_compute; reflexivity
  |x1fine|x1fine|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity].
Ltac hnoconf := let C := fresh "C" in intros (C & _); revert C; noconf0.
Ltac twf := split; [apply wfb_ok; vm_compute; reflexivity|split; [hwf|split; cbn; [apply NoDup_nil|constructor; [intros []|apply NoDup_nil]]]].

Definition dq (acc : option H2Msg.h2req) : H2Msg.h2req := match acc with Some q => q | None => mkH2Req [] [] None [] [] [] [] end.

(** The components, computed once (closed normal forms; each equal to
    its HF expression by [vm_compute], see [ph19_dg] and the others). *)
Definition ph19_q := accept p_loose fl_post_nocl [evil_request] [].
Definition ph19_va := Eval vm_compute in rqview fl_post_nocl (q_body (dq ph19_q)) (q_trailers (dq ph19_q)).
Definition ph19_wr := Eval vm_compute in fst (stream strict (serialize t_verbatim (dq ph19_q))).
Definition ph19_rd := Eval vm_compute in fst (stream lenient (serialize t_verbatim (dq ph19_q))).
Definition base_wr := Eval vm_compute in fst (stream strict (serialize t_base (dq ph19_q))).
Definition base_rd := Eval vm_compute in fst (stream lenient (serialize t_base (dq ph19_q))).
Definition ws_q := accept p_loose DowngradeUnchecked.fl_method_ws [DowngradeUnchecked.smuggled] [].
Definition ws_va := Eval vm_compute in rqview DowngradeUnchecked.fl_method_ws (q_body (dq ws_q)) (q_trailers (dq ws_q)).
Definition ws_wr := Eval vm_compute in fst (stream strict (serialize t_base (dq ws_q))).
Definition ws_rd := Eval vm_compute in fst (stream DowngradeUnchecked.b_ws (serialize t_base (dq ws_q))).

Lemma ph19_h3 : H3Msg.h3_accept p_loose fl_post_nocl [evil_request] [] = ph19_q.
Proof. vm_compute. reflexivity. Qed.

(** (Stream [1] on HTTP/2, [0] on HTTP/3.) *)
Lemma ph19_dg sid : sid = 0 \/ sid = 1 -> downgrade ph19_q sid fl_post_nocl t_verbatim lenient = Some (dtwo sid ph19_va ph19_wr ph19_rd).
Proof. intros [->| ->]; vm_compute; reflexivity. Qed.
Lemma base_dg sid : sid = 0 \/ sid = 1 -> downgrade ph19_q sid fl_post_nocl t_base lenient = Some (dtwo sid ph19_va base_wr base_rd).
Proof. intros [->| ->]; vm_compute; reflexivity. Qed.
Lemma ws_dg : downgrade ws_q 1 DowngradeUnchecked.fl_method_ws t_base DowngradeUnchecked.b_ws = Some (dtwo 1 ws_va ws_wr ws_rd).
Proof. vm_compute. reflexivity. Qed.

(** ** PH-19
    Both readers delimit the same two requests: the verbatim translator
    wrote two requests, whatever the back end. *)
Lemma ph19_readers : ph19_wr = ph19_rd /\ length ph19_wr = 2.
Proof. split; reflexivity. Qed.

Ltac ph19_body sid := refine (conj _ (conj _ (conj _ (conj _ _)))); [> twf | cbn; x1noconf | cbn; hnoconf
  | exists sid, 0; eexists; eexists;
    split; [left; reflexivity|split; [left; reflexivity|split; [reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|]]]]];
    split;
    [ let a := fresh "a" in let b := fresh "b" in let A := fresh "A" in let B := fresh "B" in let F := fresh "F" in
      intros (a & b & A & B & F); injection A as <-; vm_compute in B; injection B as <-;
      revert F; apply fwd1_content with (c := evil_request) (d := []); [reflexivity|reflexivity|discriminate]
    | let a := fresh "a" in let b := fresh "b" in let A := fresh "A" in let B := fresh "B" in let F := fresh "F" in
      intros (a & b & A & B & F); injection A as <-; vm_compute in B; injection B as <-;
      revert F; unfold fwd1x; apply fwd1_content with (c := evil_request) (d := []); [reflexivity|reflexivity|discriminate] ]
  | split; [reflexivity|split; [reflexivity|]]; exists 1; split; [vm_compute; tauto|cbn; split; let H := fresh "H" in intros H; inl; lia] ].

Lemma ph19_shape sid : sid = 0 \/ sid = 1 -> let t := dtwo sid ph19_va ph19_wr ph19_rd in
  TWF J21 t /\ ~ pconf x1p (ta t) /\ ~ pconf h1p (tb t) /\ ConvQ J21 t /\ Orphan J21 t.
Proof. intros S t. subst t. destruct S as [->| ->]; [ph19_body 0|ph19_body 1]. Qed.

Theorem t76_ph19_h2 : exists t, downgrade ph19_q 1 fl_post_nocl t_verbatim lenient = Some t /\
  TViol J21 t /\ ~ pconf x1p (ta t) /\ ~ pconf h1p (tb t) /\ ConvQ J21 t /\ Orphan J21 t.
Proof.
  eexists. split; [apply ph19_dg; right; reflexivity|]. destruct (ph19_shape 1 (or_intror eq_refl)) as (W & A & B & C & O).
  split; [split; [exact W|right; left; exact C]|auto].
Qed.

Theorem t76_ph19_h3 : exists t, downgrade (H3Msg.h3_accept p_loose fl_post_nocl [evil_request] []) 0 fl_post_nocl t_verbatim lenient = Some t /\
  TViol J21 t /\ ~ pconf x1p (ta t) /\ ~ pconf h1p (tb t) /\ ConvQ J21 t /\ Orphan J21 t.
Proof.
  rewrite ph19_h3. eexists. split; [apply ph19_dg; left; reflexivity|]. destruct (ph19_shape 0 (or_introl eq_refl)) as (W & A & B & C & O).
  split; [split; [exact W|right; left; exact C]|auto].
Qed.

(** ** The contrast: the content-length recomputed *)
Ltac base_body := split; [twf|];
  let H := fresh "H" in intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]];
  [> destruct H as [H|H]; revert H; cbn; [x1noconf|hnoconf]
  | let kA := fresh in let kB := fresh in let x := fresh in let y := fresh in let F := fresh in let X := fresh in
    let K := fresh in let Y := fresh in let L := fresh in let N := fresh in
    destruct H as (kA & kB & x & y & F & X & K & Y & L & N & _); destruct F as [F|[]]; injection F as <- <-;
    destruct X as [<-|[]]; vm_compute in Y; inl;
    apply N; eexists; eexists; split; [reflexivity|split; [reflexivity|]];
    split; [reflexivity|split; [let A := fresh in let B := fresh in intros ? ? A B; vm_compute in A, B; congruence|split; [|split; [|split; [let A := fresh in let B := fresh in intros ? ? A B; vm_compute in A, B; congruence|]]]]];
    [ let a := fresh in let b := fresh in let A := fresh in let B := fresh in
      intros a b A B; vm_compute in A, B; rewrite A in B; injection B as <-; apply SFinal.tok_u_of_eq; reflexivity
    | let a := fresh in let b := fresh in let A := fresh in let B := fresh in
      intros a b A B; vm_compute in A, B; injection A as <-; injection B as <-; apply fkept_remade; repeat constructor
    | let a := fresh in let b := fresh in let A := fresh in let B := fresh in
      intros a b A B; vm_compute in A, B; injection A as <-; injection B as <-; left; reflexivity ]
  | let Y := fresh in destruct H as (? & ? & ? & Y & _); destruct Y
  | let Y := fresh in destruct H as (_ & ? & ? & ? & ? & ? & Y & _); destruct Y
  | let Y := fresh in destruct H as (_ & ? & ? & Y & _); destruct Y
  | let F := fresh in let N := fresh in destruct H as (? & ? & F & [(_ & N)|(_ & N)]); destruct F as [F|[]]; injection F as <- <-; apply N; vm_compute; tauto
  | let K := fresh in let N := fresh in destruct H as (_ & _ & ? & K & N & _); vm_compute in K; inl; apply N; left; reflexivity
  | let Y := fresh in destruct H as (? & ? & ? & Y & _); destruct Y ].

Lemma base_shape sid : sid = 0 \/ sid = 1 -> let t := dtwo sid ph19_va base_wr base_rd in TWF J21 t /\ ~ TConflict J21 t.
Proof. intros S t. subst t. destruct S as [->| ->]; base_body. Qed.

Theorem t76_base_h2 : exists t, downgrade ph19_q 1 fl_post_nocl t_base lenient = Some t /\ TWF J21 t /\ ~ TConflict J21 t.
Proof. eexists. split; [apply base_dg; right; reflexivity|]. exact (base_shape 1 (or_intror eq_refl)). Qed.

Theorem t76_base_h3 : exists t, downgrade (H3Msg.h3_accept p_loose fl_post_nocl [evil_request] []) 0 fl_post_nocl t_base lenient = Some t /\
  TWF J21 t /\ ~ TConflict J21 t.
Proof. rewrite ph19_h3. eexists. split; [apply base_dg; left; reflexivity|]. exact (base_shape 0 (or_introl eq_refl)). Qed.

(** ** The content start: CONNECT with whitespace in its method *)
Lemma ws_readers : ws_wr = [] /\ length ws_rd = 2.
Proof. split; reflexivity. Qed.

Theorem t77_ph24_ws : exists t, downgrade ws_q 1 DowngradeUnchecked.fl_method_ws t_base DowngradeUnchecked.b_ws = Some t /\
  TViol J21 t /\ ~ pconf x1p (ta t) /\ pconf h1p (tb t) /\ Dangling J21 t.
Proof.
  eexists. split; [apply ws_dg|].
  assert (C : pconf h1p (tb (dtwo 1 ws_va ws_wr ws_rd))).
  { split.
    - left. left. right. right. right. right. split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|split; [reflexivity|]].
      intros y Y. destruct Y.
    - intros k (pre & z & prew & y & E & _). destruct pre as [|a pre]; discriminate E. }
  assert (D : Dangling J21 (dtwo 1 ws_va ws_wr ws_rd)).
  { exists 1, 0. split; [left; reflexivity|left; split; [reflexivity|intros []]]. }
  split; [split; [twf|left; right; exact C]|split; [cbn; x1noconf|split; assumption]].
Qed.

(** ** PH-23 and F-026: the whole chain
    PH-23 (request splitting after an HTTP/2 downgrade) was explained
    from the downgraded HTTP/1.1 write on; its response consequence
    (F-026: each user is given the response to another request) was
    open.  The two-hop observation [ph23]:

    - hop A (HTTP/2): stream [1] carries the request of [ph19_q] (the
      split request), stream [3] a later user's request [XTwoEx]-style
      ([qa]'s view); each got one final response from the proxy;
    - hop B (HTTP/1.1): the proxy's encoded requests are HF's two
      requests [ph19_wr] (exchanges [0], [1]) followed by stream [3]'s
      request (exchange [2]); the origin answered all three, in order;
      the proxy took the first two responses, for its exchanges [0] and
      [2] (the ones it forwarded);
    - the proxy's records: [1 -> 0], [3 -> 2]; stream [1]'s response
      relayed from the origin's first response, stream [3]'s from the
      second.

    Hop A, the requests of hop B and their delimitation are HF's (as in
    [t76_ph19_h2]); the responses of hop B and the proxy's records are
    constructed ([External]).  [t78_ph23_chain]: the observation is a
    violation of all three kinds at once, in the order they happen:
    the conversion lost stream [1]'s content ([ConvQ]) and gave the
    origin a request no stream asked for ([Orphan]); on the back-end
    connection the proxy took the origin's response to that request as
    the response to exchange [2] ([HopConf]: misattribution on B); and
    the client of stream [3] was given it.  [t78_f026] states the last
    fact on its own: the response stream [3] received is the response the
    origin wrote for an exchange no stream of A was forwarded as. *)
Definition f1x := Eval vm_compute in XTwoEx.f1.
Definition q1x := Eval vm_compute in XTwoEx.q1.
Definition qa_len := 10.

Definition ph23_b : hobs :=
  HObs (BDir (placedq ph19_wr ++ [((57, 67), Some 2, qa)]) (placedq ph19_wr ++ [((57, 67), Some 2, qa)]) None true true)
       (BDir [((0, 5), Some 0, r200 false); ((5, 10), Some 1, r200 false); ((10, 15), Some 2, r200 false)]
             [((0, 5), Some 0, r200 false); ((5, 10), Some 2, r200 false)] None true true)
       [] (hst 3) (hst 3) (hst 3) (hst 3) External External false.

Definition ph23_a : @obs view1 :=
  Obs (Dir [Wr (1, 0) (Some 1) ph19_va; Wr (3, 0) (Some 3) q1x] [Rd 0 (Some 1) (Some (1, 0)) ph19_va; Rd 1 (Some 3) (Some (3, 0)) q1x] true true)
      (Dir [Wr (1, 0) (Some 1) f1x; Wr (3, 0) (Some 3) f1x] [Rd 0 (Some 1) (Some (1, 0)) f1x; Rd 1 (Some 3) (Some (3, 0)) f1x] true true)
      [(1, Ended); (3, Ended)] [(1, Ended); (3, Ended)] [(1, Ended); (3, Ended)] [(1, Ended); (3, Ended)] External External.

Definition ph23 : two (@obs view1) hobs :=
  Two ph23_a ph23_b [(1, 0); (3, 2)] true [] [((1, 0), Relayed (0, 0)); ((3, 0), Relayed (0, 1))] true [] [].

Theorem t78_ph23_chain : TViol J21 ph23 /\ ~ pconf x1p (ta ph23) /\ ConvQ J21 ph23 /\ Orphan J21 ph23 /\ pconf h1p (tb ph23) /\
  KDesync J21 ph23 /\ KConv J21 ph23 /\ KAssoc J21 ph23.
Proof.
  assert (W : TWF J21 ph23).
  { split; [apply wfb_ok; vm_compute; reflexivity|split; [hwf|split; apply inodup_ok; vm_compute; reflexivity]]. }
  assert (C : ConvQ J21 ph23).
  { exists 1, 0. eexists; eexists. split; [left; reflexivity|split; [left; reflexivity|split; [reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|]]]]].
    split.
    - intros (a & b & A & B & F). injection A as <-. vm_compute in B. injection B as <-.
      revert F. apply fwd1_content with (c := evil_request) (d := []); [reflexivity|reflexivity|discriminate].
    - intros (a & b & A & B & F). injection A as <-. vm_compute in B. injection B as <-.
      revert F. unfold fwd1x. apply fwd1_content with (c := evil_request) (d := []); [reflexivity|reflexivity|discriminate]. }
  assert (O : Orphan J21 ph23).
  { split; [reflexivity|split; [reflexivity|]]. exists 1. split; [vm_compute; tauto|cbn; split; intros H; inl; lia]. }
  assert (D : pconf h1p (tb ph23)).
  { split.
    - left. right. left. left. exists (Rd 1 (Some 2) (Some (0, 1)) (r200 false)), (Wr (0, 1) (Some 1) (r200 false)).
      split; [vm_compute; tauto|split; [vm_compute; tauto|split; [reflexivity|discriminate]]].
    - intros k (pre & z & prew & y & _ & _ & _ & E & Ky & _). apply (f_equal (@rev _)) in E. rewrite rev_app_distr in E.
      cbn in E. injection E as <- _. discriminate Ky. }
  split; [split; [exact W|left; right; exact D]|].
  split; [cbn; x1noconf|split; [exact C|split; [exact O|split; [exact D|split; [right; exact D|split; [left; exact C|right; right; right; left; exact O]]]]]].
Qed.

Theorem t78_f026 : exists c y i z, In c (r (rsp (oa J21 ph23))) /\ rk c = Some 3 /\ rs c = Some (wi y) /\
  In y (w (rsp (oa J21 ph23))) /\ wk y = Some 3 /\ In (wi y, Relayed i) (fr ph23) /\
  (exists x, In x (r (rsp (ob J21 ph23))) /\ rs x = Some i /\ rk x = Some 2) /\
  In z (w (rsp (ob J21 ph23))) /\ wi z = i /\ wk z = Some 1 /\ ~ In 1 (map snd (fq ph23)) /\ ~ In 1 (fo ph23).
Proof.
  exists (Rd 1 (Some 3) (Some (3, 0)) f1x), (Wr (3, 0) (Some 3) f1x), (0, 1), (Wr (0, 1) (Some 1) (r200 false)).
  split; [vm_compute; tauto|split; [reflexivity|split; [reflexivity|]]].
  split; [vm_compute; tauto|split; [reflexivity|split; [cbn; tauto|split; [|split; [vm_compute; tauto|split; [reflexivity|split; [reflexivity|]]]]]]].
  - exists (Rd 1 (Some 2) (Some (0, 1)) (r200 false)). split; [vm_compute; tauto|split; reflexivity].
  - cbn. split; intros H; inl; lia.
Qed.

(** ** F229: what each PH-19 conflict needs
    The conversion conflict needs only that the proxy forwarded the
    stream as one of the exchanges its bytes encode, whichever, with any
    forwarding, provenance or own-request records, complete or not: it
    comes from the translation itself.  The orphan needs the proxy's
    records besides: a complete forwarding record and no claim of the
    other exchange as the proxy's own. *)
Theorem ph19_convq_any sid kB fq fqc fo fr frc fx fd : sid = 0 \/ sid = 1 -> In (sid, kB) fq -> kB = 0 \/ kB = 1 ->
  ConvQ J21 (Two (ahop sid ph19_va) (bhop ph19_wr ph19_rd) fq fqc fo fr frc fx fd).
Proof.
  intros S F K. exists sid, kB, (Rd 0 (Some sid) (Some (sid, 0)) ph19_va).
  destruct S as [->| ->]; destruct K as [->| ->]; eexists;
  (split; [exact F|split; [left; reflexivity|split; [reflexivity|first [split; [vm_compute; left; reflexivity|split; [reflexivity|]] | split; [vm_compute; right; left; reflexivity|split; [reflexivity|]]]]]]);
  (split; [intros (a & b & A & B & G); injection A as <-; vm_compute in B; injection B as <-;
           revert G; apply fwd1_content with (c := evil_request) (d := []); [reflexivity|reflexivity|discriminate]
          |intros (a & b & A & B & G); injection A as <-; vm_compute in B; injection B as <-;
           revert G; unfold fwd1x; apply fwd1_content with (c := evil_request) (d := []); [reflexivity|reflexivity|discriminate]]).
Qed.

Theorem ph19_orphan_needs sid fq fqc fo fr frc fx fd :
  Orphan J21 (Two (ahop sid ph19_va) (bhop ph19_wr ph19_rd) fq fqc fo fr frc fx fd) ->
  fqc = true /\ exists kB, (kB = 0 \/ kB = 1) /\ ~ In kB (map snd fq) /\ ~ In kB fo.
Proof.
  intros (F & _ & kB & K & N & M). split; [exact F|]. exists kB. split; [|split; assumption].
  vm_compute in K. inl; auto.
Qed.

(** The two apart: the same translation, the proxy claiming the second
    exchange as its own, is a conversion conflict without an orphan. *)
Theorem ph19_conv_without_orphan :
  let t := Two (ahop 1 ph19_va) (bhop ph19_wr ph19_rd) [(1, 0)] true [1] [] true [] [] in ConvQ J21 t /\ ~ Orphan J21 t.
Proof.
  intros t. split; [apply ph19_convq_any with (kB := 0); auto; left; reflexivity|].
  intros O. destruct (ph19_orphan_needs _ _ _ _ _ _ _ _ O) as (_ & kB & K & N & M). destruct K as [->| ->]; [apply N; left; reflexivity|apply M; left; reflexivity].
Qed.
