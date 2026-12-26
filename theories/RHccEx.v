(** * SD-II-R: witnesses of the communication-consistency candidate [RHcc.HCC]

    Values are request views ([TwoHop.fview]) of concrete HTTP requests;
    the policy is equality (nothing granted) unless stated.  The
    observations are built by hand except [pipe_safe], which is the
    observation of the HF run of two pipelined GETs ([RCWit.rc_normal]).

    - Violations: PH-01, PH-05, PH-19 on the backend connection
      ([v_start_inside]); PH-09, PH-23 ([v_two_in_one]); PH-22 and PH-06
      ([v_straddles]); PH-24 ([v_content]); PH-13 ([v_host]); PH-39
      ([v_cross]); PH-40, F-119 ([v_close]); PH-42 ([v_order]).
    - Normal behaviour: pipelining ([pipe_safe]), a close-delimited
      response ([n_close]), an idle 408 ([n_408]), 100 Continue
      ([n_continue]), a rejection that leaves a request unread
      ([n_reject]), an early response and close ([n_early]), an
      authorized rewrite ([n_rewrite]).
    - Too weak or too strong: no span evidence is a gap, not safe
      ([g_nospans]); an invented request or response is a violation
      ([v_invented_req], [v_invented_resp]); a lax client that takes an
      idle 408 for its answer is a violation ([v_408_lax]); an
      unauthorized rewrite is one ([v_rewrite]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFUri.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require TwoHop SNField SLHist SNSource RCReg QHist2 RHcc SOEvent SORead SOWrite SOCtl RCCore RCWit HFMultiEx HFDuplexEx HFClientConn HFServerConn.
Import ListNotations.
Import RHcc.

Definition fv : Type := TwoHop.fview.
Definition va : fv := SNField.fview_of RCReg.qa.
Definition vc : fv := SNField.fview_of QHist2.qc.
(** PH-13: the same bytes [Host: a], [Host: b]; the reader chose the second. *)
Definition vhb : fv := SNField.fview_of (RCReg.rq (B "/a") [(B "Host", B "b")]).
Definition vx : fv := SNField.fview_of (RCReg.rq (B "/a") [(B "Host", B "a"); (B "x-fwd", B "1")]).

Definition w24 : list (span * fv) := [((0, 2), va); ((2, 4), va)].

Ltac nthc := intros [|[|[|?]]]; cbn; intros; try discriminate.

(** ** Violations *)
Theorem v_start_inside : ~ HCC eq (HObs (Some w24) [((0, 1), va); ((1, 4), va)] None [] []).
Proof. intros S. refine (hcc_no_start_inside eq _ w24 _ S _); [reflexivity|]. exists 1, 0. vm_compute. lia. Qed.

Theorem v_two_in_one : ~ HCC eq (HObs (Some w24) [((0, 1), va); ((1, 2), va)] None [] []).
Proof. intros S. refine (hcc_no_two_in_one eq _ w24 _ S _); [reflexivity|]. exists 0, 0, 1. vm_compute. lia. Qed.

Theorem v_straddles : ~ HCC eq (HObs (Some w24) [((0, 3), va)] None [] []).
Proof. intros S. refine (hcc_no_straddles eq _ w24 _ S _); [reflexivity|]. exists 0, 1. vm_compute. lia. Qed.

Lemma sem_differs (v v' : fv) (o : @hobs fv) : hw o = Some [((0, 2), v)] -> hr o = [((0, 2), v')] -> v <> v' -> ~ HCC eq o.
Proof.
  intros Ew Er D (H & _ & (W & _) & (R & _)). destruct (W _ Ew) as (_ & Vl).
  rewrite Er in R. destruct (R 0 (0, 2) v' eq_refl) as (v0 & g & N & O).
  destruct H as [|x H]; [discriminate N|]. cbn in N. injection N as N. subst x. cbn in Vl. unfold lval in Vl. cbn in Vl.
  injection Vl as E _. apply D. rewrite E, O. reflexivity.
Qed.

Theorem v_content : ~ HCC eq (HObs (Some [((0, 2), va)]) [((0, 2), vc)] None [] []).
Proof. apply (sem_differs va vc); [reflexivity|reflexivity|vm_compute; discriminate]. Qed.

Theorem v_host : ~ HCC eq (HObs (Some [((0, 2), va)]) [((0, 2), vhb)] None [] []).
Proof. apply (sem_differs va vhb); [reflexivity|reflexivity|vm_compute; discriminate]. Qed.

(** A record of request [i] that the only group answering [i] does not hold. *)
Lemma resp_outside (o : @hobs fv) i a e g : In (i, (a, e)) (hc o) -> a < e -> (forall g', In (g', Some i) (hg o) -> g' = g) ->
  ~ (fst g <= a /\ e <= snd g) -> ~ HCC eq o.
Proof.
  intros I L U N (H & _ & (_ & C) & (_ & _ & G & _)). destruct (C i a e I L) as (g' & Ng & A & B).
  rewrite (U g' (G i g' Ng)) in A, B. exact (N (conj A B)).
Qed.

Theorem v_cross : ~ HCC eq (HObs (Some w24) w24 None [((0, 5), Some 0); ((5, 9), Some 1)] [(0, (0, 8))]).
Proof.
  apply (resp_outside _ 0 0 8 (0, 5)); [left; reflexivity|lia| |cbn; lia].
  intros g' [E|[E|[]]]; injection E; intros; subst; [reflexivity|discriminate].
Qed.

Theorem v_close : ~ HCC eq (HObs (Some w24) w24 None [((0, 6), Some 0); ((6, 10), Some 1)] [(0, (0, 10))]).
Proof.
  apply (resp_outside _ 0 0 10 (0, 6)); [left; reflexivity|lia| |cbn; lia].
  intros g' [E|[E|[]]]; injection E; intros; subst; [reflexivity|discriminate].
Qed.

Theorem v_order : ~ HCC eq (HObs (Some w24) w24 None [((0, 5), Some 1); ((5, 9), Some 0)] [(0, (0, 5)); (1, (5, 9))]).
Proof.
  apply (resp_outside _ 0 0 5 (5, 9)); [left; reflexivity|lia| |cbn; lia].
  intros g' [E|[E|[]]]; injection E; intros; subst; [discriminate|reflexivity].
Qed.

Theorem v_408_lax : ~ HCC eq (HObs (Some [((0, 2), va)]) [] None [((0, 3), None)] [(0, (0, 3))]).
Proof.
  intros (H & _ & (_ & C) & (_ & _ & G & _)). destruct (C 0 0 3 (or_introl eq_refl) ltac:(lia)) as (g & Ng & _).
  destruct (G 0 g Ng) as [E|[]]. discriminate E.
Qed.

Theorem v_invented_req : ~ HCC eq (HObs (Some [((0, 2), va)]) w24 None [] []).
Proof.
  intros (H & _ & (W & _) & (R & _)). destruct (W _ eq_refl) as (Sp & _).
  destruct (R 1 (2, 4) va eq_refl) as (v0 & g & N & _). apply (f_equal (@length _)) in Sp. rewrite !length_map in Sp.
  assert (L : 1 < length H) by (apply nth_error_Some; rewrite N; discriminate). cbn in Sp. lia.
Qed.

Theorem v_invented_resp : ~ HCC eq (HObs (Some [((0, 2), va)]) [((0, 2), va)] None [((0, 3), Some 0); ((3, 5), Some 1)] []).
Proof.
  intros (H & _ & (W & _) & (_ & _ & _ & G)). destruct (W _ eq_refl) as (Sp & _).
  pose proof (G (3, 5) 1 (or_intror (or_introl eq_refl))) as N. apply (f_equal (@length _)) in Sp. rewrite !length_map in Sp.
  assert (L : 1 < length (map lresp H)) by (apply nth_error_Some; rewrite N; discriminate). rewrite length_map in L. cbn in Sp. lia.
Qed.

(** ** Normal behaviour *)
Ltac compat H :=
  exists H; split; [split; [intros [|[|?]] [|[|?]]; cbn; lia|intros [|[|?]]; cbn; lia]|split; [split|split; [|split; [|split]]]].

Theorem n_close : HSafe eq (HObs (Some [((0, 2), va)]) [((0, 2), va)] None [((0, 10), Some 0)] [(0, (0, 10))]).
Proof.
  split; [eexists; reflexivity|]. compat [((0, 2), va, Some (0, 10))].
  - intros w E. injection E as <-. split; reflexivity.
  - intros i a e [E|[]] _. injection E as <- <- <-. exists (0, 10). split; [reflexivity|cbn; lia].
  - intros [|j] sp v N; cbn in N; [injection N as <- <-; exists va, (Some (0, 10)); split; reflexivity|destruct j; discriminate].
  - intros sp N. discriminate N.
  - intros [|j] g N; cbn in N; [injection N as <-; left; reflexivity|destruct j; discriminate].
  - intros g j [E|[]]. injection E as <- <-. reflexivity.
Qed.

Theorem n_408 : HSafe eq (HObs (Some [((0, 2), va)]) [] None [((0, 3), None)] []).
Proof.
  split; [eexists; reflexivity|]. compat [((0, 2), va, @None span)].
  - intros w E. injection E as <-. split; reflexivity.
  - intros i a e [].
  - intros j sp v N. destruct j; discriminate N.
  - intros sp N. discriminate N.
  - intros [|j] g N; cbn in N; [discriminate|destruct j; discriminate].
  - intros g j [E|[]]. discriminate E.
Qed.

Theorem n_continue : HSafe eq (HObs (Some [((0, 2), va)]) [((0, 2), va)] None [((0, 6), Some 0)] [(0, (0, 2)); (0, (2, 6))]).
Proof.
  split; [eexists; reflexivity|]. compat [((0, 2), va, Some (0, 6))].
  - intros w E. injection E as <-. split; reflexivity.
  - intros i a e [E|[E|[]]] _; injection E as <- <- <-; exists (0, 6); (split; [reflexivity|cbn; lia]).
  - intros [|j] sp v N; cbn in N; [injection N as <- <-; exists va, (Some (0, 6)); split; reflexivity|destruct j; discriminate].
  - intros sp N. discriminate N.
  - intros [|j] g N; cbn in N; [injection N as <-; left; reflexivity|destruct j; discriminate].
  - intros g j [E|[]]. injection E as <- <-. reflexivity.
Qed.

Theorem n_reject : HSafe eq (HObs (Some w24) [((0, 2), va)] None [((0, 3), Some 0)] [(0, (0, 3))]).
Proof.
  split; [eexists; reflexivity|]. compat [((0, 2), va, Some (0, 3)); ((2, 4), va, @None span)].
  - intros w E. injection E as <-. split; reflexivity.
  - intros i a e [E|[]] _. injection E as <- <- <-. exists (0, 3). split; [reflexivity|cbn; lia].
  - intros [|j] sp v N; cbn in N; [injection N as <- <-; exists va, (Some (0, 3)); split; reflexivity|destruct j; discriminate].
  - intros sp N. discriminate N.
  - intros [|[|j]] g N; cbn in N; [injection N as <-; left; reflexivity|discriminate|destruct j; discriminate].
  - intros g j [E|[]]. injection E as <- <-. reflexivity.
Qed.

Theorem n_early : HSafe eq (HObs (Some [((0, 4), va)]) [] (Some (0, 2)) [((0, 3), Some 0)] [(0, (0, 3))]).
Proof.
  split; [eexists; reflexivity|]. compat [((0, 4), va, Some (0, 3))].
  - intros w E. injection E as <-. split; reflexivity.
  - intros i a e [E|[]] _. injection E as <- <- <-. exists (0, 3). split; [reflexivity|cbn; lia].
  - intros j sp v N. destruct j; discriminate N.
  - intros sp N. injection N as <-. exists (0, 4), va, (Some (0, 3)). split; [reflexivity|cbn; lia].
  - intros [|j] g N; cbn in N; [injection N as <-; left; reflexivity|destruct j; discriminate].
  - intros g j [E|[]]. injection E as <- <-. reflexivity.
Qed.

(** An authorized rewrite: the policy grants adding [x-fwd: 1], fixed
    before the history. *)
Definition okx (v0 v : fv) : Prop := v = v0 \/ (v0 = va /\ v = vx).

Theorem n_rewrite : HSafe okx (HObs (Some [((0, 2), va)]) [((0, 2), vx)] None [] []).
Proof.
  split; [eexists; reflexivity|]. compat [((0, 2), va, @None span)].
  - intros w E. injection E as <-. split; reflexivity.
  - intros i a e [].
  - intros [|j] sp v N; cbn in N; [injection N as <- <-; exists va, None; split; [reflexivity|right; split; reflexivity]|destruct j; discriminate].
  - intros sp N. discriminate N.
  - intros [|j] g N; cbn in N; [discriminate|destruct j; discriminate].
  - intros g j [].
Qed.

Theorem v_rewrite : ~ HCC okx (HObs (Some [((0, 2), va)]) [((0, 2), vc)] None [] []).
Proof.
  intros (H & _ & (W & _) & (R & _)). destruct (W _ eq_refl) as (_ & Vl).
  destruct (R 0 (0, 2) vc eq_refl) as (v0 & g & N & O).
  destruct H as [|x H]; [discriminate N|]. cbn in N. injection N as N. subst x. cbn in Vl. unfold lval in Vl. cbn in Vl.
  injection Vl as E _. subst v0. destruct O as [E|(_ & E)]; vm_compute in E; discriminate E.
Qed.

(** ** Unknown is not consistent: the reads of [v_start_inside] without
    span evidence are a gap. *)
Theorem g_nospans : HGap eq (HObs None [((0, 1), va); ((1, 4), va)] None [] []).
Proof.
  split; [reflexivity|]. compat [((0, 1), va, @None span); ((1, 4), va, @None span)].
  - intros w E. discriminate E.
  - intros i a e [].
  - intros [|[|j]] sp v N; cbn in N; [injection N as <- <-|injection N as <- <-|destruct j; discriminate];
      (exists va, None; split; reflexivity).
  - intros sp N. discriminate N.
  - intros [|[|j]] g N; cbn in N; [discriminate|discriminate|destruct j; discriminate].
  - intros g j [].
Qed.

(** ** The observation of an HF run: two pipelined GETs ([RCWit.rc_normal])

    [of_run w o g]: the writer's messages are the client's registered
    requests on the spans [w]; the reader's reads are the server's events;
    the writer's records are the run's records; the groups [g] are given
    with their intervals in the server's output. *)
Definition of_run (w : list span) (o : RCCore.obs) (g : list (span * option nat)) : @hobs fv :=
  HObs (Some (combine w (map SNField.fview_of (HFClientConn.c_sent (RCCore.o_k o)))))
    (combine (SOEvent.msgs (RCCore.o_ls o)) (map (fun x => SNField.fview_of (fst x)) (RCCore.tooks (RCCore.o_ls o))))
    None g (map (fun x => (fst (fst x), (snd (fst x), snd x))) (SORead.recs (RCCore.o_lj o))).

Definition g2 : list (span * option nat) := [((0, 41), Some 0); ((41, 82), Some 1)].
Definition vg : fv := SNField.fview_of HFMultiEx.gq.

Theorem pipe_safe :
  SOWrite.WSpans 0 (HFClientConn.c_sent HFMultiEx.two_k) (SOWrite.ctext HFMultiEx.two_k) SOCtl.w2 /\
  RCCore.ufin RCWit.pipe_u = (HFMultiEx.two_k, HFMultiEx.two_s) /\
  HFServerConn.s_out HFMultiEx.two_s = HFDuplexEx.ok3 ++ HFDuplexEx.ok3 /\ length HFDuplexEx.ok3 = 41 /\
  HSafe eq (of_run SOCtl.w2 (RCCore.obs_of RCWit.pipe_u) g2).
Proof.
  split; [exact SOWrite.pipeline_wspans|split; [exact RCWit.pipe_fin|split; [reflexivity|split; [vm_compute; reflexivity|]]]].
  assert (E : of_run SOCtl.w2 (RCCore.obs_of RCWit.pipe_u) g2 =
    HObs (Some [((0, 26), vg); ((26, 52), vg)]) [((0, 26), vg); ((26, 52), vg)] None g2 [(0, (0, 41)); (1, (41, 82))])
    by (vm_compute; reflexivity).
  rewrite E. split; [eexists; reflexivity|]. compat [((0, 26), vg, Some (0, 41)); ((26, 52), vg, Some (41, 82))].
  - intros w E'. injection E' as <-. split; reflexivity.
  - intros i a e [E'|[E'|[]]] _; injection E' as <- <- <-; [exists (0, 41)|exists (41, 82)]; (split; [reflexivity|cbn; lia]).
  - intros [|[|j]] sp v N; cbn in N; [injection N as <- <-; exists vg, (Some (0, 41))|injection N as <- <-; exists vg, (Some (41, 82))|destruct j; discriminate];
      split; reflexivity.
  - intros sp N. discriminate N.
  - intros [|[|j]] g N; cbn in N; [injection N as <-; left; reflexivity|injection N as <-; right; left; reflexivity|destruct j; discriminate].
  - intros g j [E'|[E'|[]]]; injection E' as <- <-; reflexivity.
Qed.

(** ** The units that DCore v0.3 can only reach with extra internal state

    PH-03, PH-07: two parse views of the same bytes, the firewall's and the
    server's; no writer span ([hw = None]). *)
Theorem v_parse_ph03 : ~ HCCx eq (HObs None [((0, 3), va); ((3, 6), va)] None [] []) [[(0, 6)]].
Proof. apply parse_start_inside. exists 1, 0. vm_compute. lia. Qed.

Theorem v_parse_ph07 : ~ HCCx eq (HObs None [((0, 2), va); ((2, 4), va)] None [] []) [[(0, 4)]].
Proof. apply parse_two_in_one. exists 0, 0, 1. vm_compute. lia. Qed.

(** The firewall's division agrees with the server's: consistent, and still
    a gap, not safe, since nothing is known of the writer. *)
Theorem n_parse_agree : HCCx eq (HObs None w24 None [] []) [[(0, 2); (2, 4)]] /\ HGap eq (HObs None w24 None [] []).
Proof.
  assert (S : HCCx eq (HObs None w24 None [] []) [[(0, 2); (2, 4)]]).
  { exists [((0, 2), va, @None span); ((2, 4), va, @None span)].
    split; [split; [intros [|[|?]] [|[|?]]; cbn; lia|intros [|[|?]]; cbn; lia]|].
    split; [split; [intros w E; discriminate E|intros i a e []]|].
    split; [split; [|split; [|split]]|].
    - intros [|[|j]] sp v N; cbn in N; [injection N as <- <-|injection N as <- <-|destruct j; discriminate];
        (exists va, None; split; reflexivity).
    - intros sp N. discriminate N.
    - intros [|[|j]] g N; cbn in N; [discriminate|discriminate|destruct j; discriminate].
    - intros g j [].
    - constructor; [intros [|[|j]] L; cbn in L |- *; [split; [lia|reflexivity]|split; [lia|reflexivity]|lia]|constructor]. }
  split; [exact S|split; [reflexivity|exact (hccx_hcc _ _ _ S)]].
Qed.

(** PH-24: the interpretation is the message role, here the offset at
    which each side takes the content to start.  One message on each side
    and different roles is a violation, whatever the two intervals. *)
Theorem v_role s s' : ~ HCC eq (HObs (Some [(s, 6)]) [(s', 10)] None [] []).
Proof. apply (one_message_differs eq _ s s' 6 10); [intros a b E; exact E|reflexivity|reflexivity|discriminate]. Qed.

Theorem n_role : HSafe eq (HObs (Some [((0, 20), 6)]) [((0, 20), 6)] None [] []).
Proof.
  split; [eexists; reflexivity|]. exists [((0, 20), 6, @None span)].
  split; [split; [intros [|?] [|?]; cbn; lia|intros [|?]; cbn; lia]|].
  split; [split; [intros w E; injection E as <-; split; reflexivity|intros i a e []]|].
  split; [|split; [|split]].
  - intros [|j] sp v N; cbn in N; [injection N as <- <-; exists 6, None; split; reflexivity|destruct j; discriminate].
  - intros sp N. discriminate N.
  - intros [|j] g N; cbn in N; [discriminate|destruct j; discriminate].
  - intros g j [].
Qed.

(** PH-39 without a complete group or [RespScope]: the front end delivered
    as the HEAD response part of the next group (bytes 5 to 7 of the group
    5 to 9). *)
Theorem v_cross_partial : ~ HCC eq (HObs (Some w24) w24 None [((0, 5), Some 0); ((5, 9), Some 1)] [(0, (0, 7))]).
Proof.
  apply (resp_outside _ 0 0 7 (0, 5)); [left; reflexivity|lia| |cbn; lia].
  intros g' [E|[E|[]]]; injection E; intros; subst; [reflexivity|discriminate].
Qed.
