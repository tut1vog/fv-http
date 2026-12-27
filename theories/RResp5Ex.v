(** * SD-II-R-V (R111–R115): controls of [RResp5]

    All controls sit on the fourth round's normal relay of a 100 and a 200
    ([RHop4Ex.t_relay_100], lifted to the fifth round by
    [RHop5Ex.lift_relay_100]), which is safe on spans and attribution:

    - [s_views]: every component's views agree and are known: Safe.
    - [g_bare]: no views recorded: Gap (the response observation is
      missing, not contradicted).
    - [v_bnd]: the proxy took the upstream 100 as delimited by close while
      the origin wrote it without content (the PH-40 interpretation); the
      spans coincide, the interpretation does not: Viol.
    - [v_role]: the proxy recorded the upstream 100 as interim and wrote
      it to the client as a final response: Viol, by the relay clause.
    - [v_reframe_ok]: the proxy rewrote the hop-by-hop framing of the
      relayed 200 (a length upstream, chunked to the client): Safe.
    - [i_meth]: the client took a response for its GET request as a
      response to HEAD: Ill (its own records contradict each other). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFUri RHccI RHop4 RHop5 RResp5 RHop4Ex RHop5Ex.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition x100 : @hop4 cview :=
  Hop4 [(co2, [])] u100 [] fq1 [] [((0, 0), 0, (0, 0)); ((0, 0), 1, (0, 1))] [] [] ust100 true true [].

Definition v100 : rview := RV (Some 100) (Some (B "GET")) (Some Interim) (Some NoBody) (Some false).
Definition v200 : rview := RV (Some 200) (Some (B "GET")) (Some Final) (Some (Len 2)) (Some false).

Definition vl (a b : rview) : list (span * rview) := [((0, 2), a); ((2, 6), b)].
Definition pv : vpair := (vl v100 v200, vl v100 v200).

Definition ev (pc pu : vpair) : @rhop cview rview := RH (lift x100) [pc] pu.

Ltac cl := repeat (cbn in *; match goal with
  | H : _ \/ _ |- _ => destruct H as [H|H]
  | H : False |- _ => destruct H
  | H : Some _ = Some _ |- _ => injection H; clear H; intros; subst
  | H : (_, _) = (_, _) |- _ => injection H; clear H; intros; subst
  | H : _ = _ |- _ => discriminate H
  end).

Ltac mg := intros ? ? Ea Eb; cbn in Ea, Eb; congruence.

(** [ConnWF] for [co2] (also [u100]) with views on its two responses. *)
Lemma cwf (a b c d : rview) : rmeth a = Some (B "GET") -> rmeth b = Some (B "GET") -> rmeth c = Some (B "GET") -> rmeth d = Some (B "GET") ->
  ConnWF cm rmeth co2 (vl a b, vl c d).
Proof.
  intros Ma Mb Mc Md.
  split; [intros s x y I J; cl; reflexivity|split; [intros s x y I J; cl; reflexivity|]].
  split; [intros s r I; cl; eexists; inn|split; [intros s r I; cl; eexists; inn|split]].
  - intros s j r sp v I N J. cl; intros p q E F; cbn in F; congruence.
  - intros i s r w sp v I Ew N J. cl; intros p q E F; cbn in F; congruence.
Qed.

(** No view ends the connection, and no end was decided. *)
Lemma ewf (a b c d : rview) : rclose a = Some false -> rclose b = Some false -> EndWF rclose co2 (vl a b) false.
Proof.
  intros Ca Cb s x r q I J E. assert (Q : q = false) by (cl; congruence). subst q.
  split; [discriminate|intros (F & _); discriminate F].
Qed.

Lemma wf_ev a b c d a' b' c' d' :
  rmeth a = Some (B "GET") -> rmeth b = Some (B "GET") -> rmeth c = Some (B "GET") -> rmeth d = Some (B "GET") ->
  rmeth a' = Some (B "GET") -> rmeth b' = Some (B "GET") -> rmeth c' = Some (B "GET") -> rmeth d' = Some (B "GET") ->
  rclose a = Some false -> rclose b = Some false -> rclose a' = Some false -> rclose b' = Some false ->
  WFV cm rmeth rclose (ev (vl a b, vl c d) (vl a' b', vl c' d')).
Proof.
  intros. split; [exact (proj1 lift_relay_100)|split; [cbn; lia|split]].
  - intros [|c0] o xs N; [cbn in N; injection N as <- <-; split; [apply cwf; assumption|apply ewf; assumption]|destruct c0; discriminate N].
  - split; [split; [apply cwf; assumption|apply ewf; assumption]|split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E]].
Qed.

Lemma cvw_ev pc pu c : c <> 0 -> cvw_at (ev pc pu) c = ([], []).
Proof. intros N. destruct c as [|[|c]]; [lia|reflexivity|reflexivity]. Qed.

Lemma full_v (a b c d : rview) : rfullc a -> rfullc b -> rfullc c -> rfullc d -> ConnFull rfullc co2 (vl a b, vl c d).
Proof. intros. split; [intros s j I|split; [intros s I|intros i s I]]; cl; eexists; first [split; [inn|assumption]|inn]. Qed.

Lemma v100_full : rfullc v100.
Proof. repeat split; discriminate. Qed.
Lemma v200_full : rfullc v200.
Proof. repeat split; discriminate. Qed.

Theorem s_views : SafeV cok cok fwdc cfull rokc rfwdc rfullc cm rmeth rclose (ev pv pv).
Proof.
  split; [apply wf_ev; reflexivity|split].
  - split; [exact (proj1 (proj2 lift_relay_100))|split].
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-; apply full_v; first [exact v100_full|exact v200_full]|destruct c0; discriminate N].
    + apply full_v; first [exact v100_full|exact v200_full].
  - split; [exact (proj2 (proj2 lift_relay_100))|split; [|split]].
    + intros [|c0] s x y I J; [cl; apply rokc_refl|rewrite cvw_ev in I by lia; destruct I].
    + intros s x y I J. cl; apply rokc_refl.
    + intros a m k n s s' ra rb I K M Ia Ib. cl; apply rfwdc_refl.
Qed.

Theorem g_bare : GapV cok cok fwdc cfull rokc rfwdc rfullc cm rmeth rclose (bare (lift x100)).
Proof.
  split; [apply bare_wf; split; [exact (proj1 lift_relay_100)|split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E]]|split].
  - eapply bare_not_complete with (s := (0, 2)). right. exists 0. inn.
  - apply bare_cons. exact (proj2 (proj2 lift_relay_100)).
Qed.

(** The PH-40 interpretation, on coinciding spans. *)
Definition vclose : rview := RV (Some 100) (Some (B "GET")) (Some Interim) (Some ToClose) (Some false).

Theorem v_bnd : ViolV cok cok fwdc rokc rfwdc cm rmeth rclose (ev pv (vl v100 v200, vl vclose v200)).
Proof.
  apply (up_view_conflict _ _ _ _ _ _ _ _ _ (wf_ev v100 v200 v100 v200 v100 v200 vclose v200 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) (0, 2) v100 vclose); [inn|inn|].
  intros (_ & _ & _ & B & _). specialize (B _ _ eq_refl eq_refl). discriminate B.
Qed.

(** The relay turned an interim response into a final one. *)
Definition vfin : rview := RV (Some 100) (Some (B "GET")) (Some Final) (Some NoBody) (Some false).

Theorem v_role : ViolV cok cok fwdc rokc rfwdc cm rmeth rclose (ev (vl vfin v200, vl vfin v200) pv).
Proof.
  apply (relay_conflict _ _ _ _ _ _ _ _ _ (wf_ev vfin v200 vfin v200 v100 v200 v100 v200 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
    (0, 0) 0 0 0 (0, 2) (0, 2) v100 vfin); [inn|reflexivity|reflexivity|inn|inn|].
  intros (_ & _ & Ro). specialize (Ro _ _ eq_refl eq_refl). discriminate Ro.
Qed.

(** Framing is hop-by-hop: the relay may change it. *)
Definition vchunk : rview := RV (Some 200) (Some (B "GET")) (Some Final) (Some Chunked) (Some false).

Theorem v_reframe_ok : SafeV cok cok fwdc cfull rokc rfwdc rfullc cm rmeth rclose (ev (vl v100 vchunk, vl v100 vchunk) pv).
Proof.
  assert (Fc : rfullc vchunk) by (repeat split; discriminate).
  split; [apply wf_ev; reflexivity|split].
  - split; [exact (proj1 (proj2 lift_relay_100))|split].
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-; apply full_v; first [exact v100_full|exact Fc]|destruct c0; discriminate N].
    + apply full_v; first [exact v100_full|exact v200_full].
  - split; [exact (proj2 (proj2 lift_relay_100))|split; [|split]].
    + intros [|c0] s x y I J; [cl; apply rokc_refl|rewrite cvw_ev in I by lia; destruct I].
    + intros s x y I J. cl; apply rokc_refl.
    + intros a m k n s s' ra rb I K M Ia Ib. cl; first [apply rfwdc_refl|repeat split; intros p q E F; cbn in E, F; congruence].
Qed.

(** The client's own records contradict each other. *)
Definition vhead : rview := RV (Some 200) (Some (B "HEAD")) (Some Final) (Some NoBody) (Some false).

Theorem i_meth : IllV cm rmeth rclose (ev (vl v100 v200, vl v100 vhead) pv).
Proof.
  intros (_ & _ & C & _). destruct (C 0 co2 [] eq_refl) as ((_ & _ & _ & _ & _ & T) & _).
  specialize (T 0 (2, 6) vhead w1 (0, 4) vq ltac:(inn) eq_refl eq_refl ltac:(inn) _ _ eq_refl eq_refl).
  discriminate T.
Qed.

(** R-V-1: the proxy's view of the 100 says the connection ends, but it
    wrote a 200 after it and decided no end: its records contradict. *)
Definition vend : rview := RV (Some 100) (Some (B "GET")) (Some Interim) (Some NoBody) (Some true).

Theorem i_close : IllV cm rmeth rclose (ev (vl vend v200, vl vend v200) pv).
Proof.
  intros (_ & _ & C & _). destruct (C 0 co2 [] eq_refl) as (_ & Ew).
  destruct (proj1 (Ew (0, 2) (Some 0) vend true ltac:(inn) ltac:(inn) eq_refl) eq_refl) as (Ef & _). discriminate Ef.
Qed.
