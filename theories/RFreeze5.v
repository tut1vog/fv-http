(** * SD-II-R-V (R-V-3): the 408 race and HS274 on the integrated candidate

    The response layer is checked on the integrated two-hop candidate
    with the 408 exception, termination and views together:

    - [idle5]: [HFMultiEx.idle_crosses], abstractly, on the proxy's
      client connection.  The proxy read nothing of the client's GET,
      decided to end the connection and wrote its own 408, which the
      client took for its GET.  The views agree, the proxy's view says
      the connection ends after the 408, which is its end decision:
      Safe.
    - [hs274_5]: HS274, the client drops the 408's head and takes the
      rest for its GET: Viol.
    - [idle5_no_end]: the same records without the end decision: the
      exception does not apply and the view that the connection ends
      contradicts the proxy's own decision: Ill.
    - [client_violv], [ph39_5]: a client hop that is inconsistent without
      a connection-level response gives Viol on every well-formed
      integrated observation; PH-39's over-read ([RHop3Ex.v_cross_i]) is
      such a hop.  The intervals are an abstract shape; the projection of
      the HF run itself is HS-V's. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFUri RHccI RHop4 RResolve RHop5 RResp5 RHop4Ex RHop5Ex RResp5Ex.
From FvHttp Require RHccIEx RHop3 RHop3Ex.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Definition co_idle (c : list (nat * span)) : @iobs cview := IObs (Some w1) [] None [((0, 3), None)] c.
Definition x_idle (c : list (nat * span)) : hop4 := Hop4 [(co_idle c, [])] up0 [] [] [] [] [] [] [] true true [].
Definition e_idle (c : list (nat * span)) (rend : bool) : hop5 := Hop5 (x_idle c) [(rend, [((0, 3), 408)])] (false, []).

Definition v408p (b : bool) : rview := RV (Some 408) None (Some Final) (Some (Len 0)) (Some b).
Definition v408c : rview := RV (Some 408) (Some (B "GET")) (Some Final) (Some (Len 0)) (Some true).

Definition r_idle (c : list (nat * span)) (rend : bool) (vc : list (span * rview)) : @rhop cview rview :=
  RH (e_idle c rend) [([((0, 3), v408p rend)], vc)] ([], []).

Lemma co_idle_wf c : (c = [(0, (0, 3))] \/ c = [(0, (2, 3))]) -> XObsWF (co_idle c) [].
Proof.
  intros Hc. split; [|constructor].
  split; [intros w E; injection E as <-; split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
  split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
  split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
  destruct Hc as [->| ->]; (split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]).
Qed.

Lemma wf_idle c rend : (c = [(0, (0, 3))] \/ c = [(0, (2, 3))]) -> WF5 (e_idle c rend).
Proof.
  intros Hc. split; [|split; [intros [|[|c0]]; unfold crs_at; cbn; [intros x s1 s2 [E|[]] [F|[]]; injection E as _ <-; injection F as _ <-; reflexivity|intros x s1 s2 []|destruct c0; intros x s1 s2 []]|intros x s1 s2 []]].
  split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; exact (co_idle_wf c Hc)|destruct c0; discriminate N]|split; [exact (proj1 up0_x)|split]].
  - intros _ k L. cbn in L. lia.
  - split; [intros _ [|c0] i m L; unfold cinst in L; [cbn in L; destruct i; cbn in L; lia|destruct c0; cbn in L; lia]|].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
Qed.

Lemma idle_strip : HCCIx cok (strip (co_idle [(0, (0, 3))]) []) [].
Proof.
  apply hccix_nil. exists [((0, 4), vq, [])]. split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|split].
  - split; [intros w E; injection E as <-; split; reflexivity|].
    split; [intros i N; exfalso; apply N; reflexivity|intros i k s []].
  - split; [intros j sp v N; destruct j; discriminate|].
    split; [intros sp E; discriminate E|intros [|[|j]]; reflexivity].
Qed.

Lemma idle_resolves : Resolves0 (co_idle [(0, (0, 3))]) true [] 0 (0, 3).
Proof.
  split; [reflexivity|split; [exists []; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
  split; [intros w E; injection E as <-; cbn; lia|split; [reflexivity|intros j L; lia]].
Qed.

Lemma cvw_idle c rend vc k : k <> 0 -> cvw_at (r_idle c rend vc) k = ([], []).
Proof. intros N. destruct k as [|[|k]]; [lia|reflexivity|reflexivity]. Qed.

Theorem idle5 : SafeV cok cok fwdc cfull rokc rfwdc rfullc cm rmeth rclose (r_idle [(0, (0, 3))] true [((0, 3), v408c)]).
Proof.
  split; [|split].
  - split; [exact (wf_idle _ true (or_introl eq_refl))|split; [cbn; lia|split]].
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-|destruct c0; discriminate N].
      split; [split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]|].
      * split; [intros s r I; cl; eexists; inn|split; [intros s r I; cl; eexists; inn|split]].
        -- intros s j r sp v I. cl.
        -- intros i s r w sp v I Ew N J. cl. intros p q E F. cbn in E, F. congruence.
      * intros s a r b I J E. cl. split; [intros _; split; reflexivity|intros _; reflexivity].
    + split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v []|intros i s r w sp v []]]]]]|intros s a r b []]|].
      split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E].
  - split; [split; [split; [|split; [eexists; reflexivity|split; [split; intros x X; cbn in X; destruct X|]]]|split; [|split]]|split].
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-; split; [eexists; reflexivity|viewst]|destruct c0; discriminate N].
    + split; [reflexivity|split; [reflexivity|intros a m k n n' []]].
    + intros [|c0] o xs s N I; [cbn in N; injection N as <- <-; cl; exists 408; left; reflexivity|destruct c0; discriminate N].
    + intros s [].
    + split; [intros c0 o xs c' i s N R j L; destruct c0 as [|c0]; [cbn in N; injection N as <- <-; destruct R as (_ & _ & _ & Ei & _); cbn in Ei; lia|destruct c0; discriminate N]|].
      intros c' i s (_ & (g & Eg) & _). cbn in Eg. destruct g; discriminate Eg.
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-|destruct c0; discriminate N].
      split; [intros s j I; cl|split; [intros s I; cl; eexists; inn|intros i s I; cl; eexists; split; [inn|repeat split; discriminate]]].
    + split; [intros s j []|split; [intros s []|intros i s []]].
  - split; [|split; [|split]].
    + split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-|destruct c0; discriminate N]|].
      * right. exists [], 0, (0, 3). split; [exact idle_resolves|split; [exact idle_strip|split; [intros st [E|[]]; injection E as <-; reflexivity|intros j ? ? L; lia]]].
      * split; [left; exact (proj2 up0_x)|].
        split; [intros c i k v v' []|split; [intros _ a m k n []|split; [intros a m s s' []|split; [intros a m m' s []|]]]].
        split; [intros a m m' k n k' n' []|split; [intros _ a m k n []|split; [intros a m s []|intros a m k n sp v []]]].
    + intros [|c0] s a b I J; [cl; repeat split; intros p q E F; cbn in E, F; congruence|rewrite cvw_idle in I by lia; destruct I].
    + intros s a b [].
    + intros a m k n s s' ra rb [].
Qed.

(** HS274: the client drops the 408's head. *)
Lemma lax_not (o : @iobs cview) : o = co_idle [(0, (2, 3))] -> ~ HCCIxR cok o [] true [((0, 3), 408)].
Proof.
  intros -> [X|(c & i & s & (_ & (g & Eg) & Ec & _) & _)].
  - destruct X as (H & _ & (_ & Cw & _) & (_ & _ & Cr) & _).
    specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  - cbn in Eg, Ec. apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. subst s. injection Ec as _ E. discriminate E.
Qed.

Theorem hs274_5 : ViolV cok cok fwdc rokc rfwdc cm rmeth rclose (r_idle [(0, (2, 3))] true [((2, 3), v408c)]).
Proof.
  split.
  - split; [exact (wf_idle _ true (or_intror eq_refl))|split; [cbn; lia|split]].
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-|destruct c0; discriminate N].
      split; [split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]|].
      * split; [intros s r I; cl; eexists; inn|split; [intros s r I; cl; eexists; inn|split]].
        -- intros s j r sp v I. cl.
        -- intros i s r w sp v I Ew N J. cl. intros p q E F. cbn in E, F. congruence.
      * intros s a r b I J E. cl. split; [intros _; split; reflexivity|intros _; reflexivity].
    + split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v []|intros i s r w sp v []]]]]]|intros s a r b []]|].
      split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E].
  - intros ((Cc & _) & _). exact (lax_not _ eq_refl (Cc 0 _ _ eq_refl)).
Qed.

(** Without the end decision the proxy's view that the connection ends
    contradicts its own records. *)
Theorem idle5_no_end : IllV cm rmeth rclose (RH (e_idle [(0, (0, 3))] false) [([((0, 3), v408p true)], [((0, 3), v408c)])] ([], [])).
Proof.
  intros (_ & _ & C & _). destruct (C 0 _ _ eq_refl) as (_ & Ew).
  destruct (proj1 (Ew (0, 3) None (v408p true) true ltac:(inn) ltac:(inn) eq_refl) eq_refl) as (F & _). discriminate F.
Qed.

(** ** A client hop inconsistent without a connection-level response *)
Theorem client_violv {V R} ok1 ok2 fwdok (rok rfwd : R -> R -> Prop) mV mR mC (e : @rhop V R) c o xs :
  WFV mV mR mC e -> nth_error (cs (hx e)) c = Some (o, xs) -> (forall s, ~ In (s, None) (ig o)) -> ~ HCCIx ok1 o xs ->
  ViolV ok1 ok2 fwdok rok rfwd mV mR mC e.
Proof.
  intros W N Nc X. split; [exact W|intros ((Cc & _) & _)].
  apply X. apply (proj1 (hccixr_no_conn ok1 o xs (fst (crs_at (h5 e) c)) (snd (crs_at (h5 e) c)) Nc)). exact (Cc c o xs N).
Qed.

Definition o39 : @iobs RHccIEx.fv := IObs (Some RHccIEx.w24) RHccIEx.w24 None RHop3Ex.gh [(0, (0, 7))].

Theorem ph39_5 {R} (rok rfwd : R -> R -> Prop) (mV : RHccIEx.fv -> option bytes) mR mC (e : @rhop RHccIEx.fv R) c :
  WFV mV mR mC e -> nth_error (cs (hx e)) c = Some (o39, []) -> ViolV eq eq eq rok rfwd mV mR mC e.
Proof.
  intros W N. apply (client_violv _ _ _ _ _ _ _ _ e c o39 [] W N).
  - intros s [E|[E|[]]]; discriminate E.
  - intros X. apply hccix_nil in X. exact (proj2 RHop3Ex.v_cross_i X).
Qed.
