(** * IC05: the header loop of [ngx_http_process_request_headers] across reads

    [BridgeHeaders.hcaller] is the loop of
    [ngx_http_process_request_headers] over a buffer that already holds
    every byte: one [ngx_http_parse_header_line] call per line, from a
    fresh state.  nginx runs it as the bytes come: when a call returns
    NGX_AGAIN, [ngx_http_read_request_header] appends what the next
    [recv()] brought to the same buffer, and the loop calls the parser
    again from the state the last call saved in [r] (its [r->state],
    [header_hash], [lowcase_index], [lowcase_header],
    [header_name_start]); the pointers that call does not write stay what
    the earlier ones wrote.

    - [line]: one header line across reads: the calls on the buffer, and
      after each NGX_AGAIN, the next piece appended and a call from the
      saved state ([ParseResume.resume]), the pointers merged
      ([ParseResume.omerge]).
    - [hreads]: the loop: lines one after another, each across as many
      reads as it needs; the fields are cut from the buffer as it is when
      the line ends.
    - [hreads_eq]: however the bytes are split into reads, [hreads] gives
      what [hcaller] gives on all of them at once.  So
      [BridgeHeaders.headers_bridge] ([hcaller] is fv-http's
      [NgxHeaders.ngx_headers]) holds for the loop as nginx runs it:
      [hreads_bridge].

    Not covered: [ngx_http_alloc_large_header_buffer] (moving a partial
    line to a larger buffer, which rewrites the saved pointers by one
    offset), and the request line, whose resumption fv-nginx proves
    ([SpecProcessLine.reach_parse]). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxHeaders.
From NginxFV Require SpecHeader.
From FvNgxBridge Require ReqLineStep BridgeHeaders ParseResume.
Import ListNotations.

Module C := NginxFV.SpecHeader.
Module BH := FvNgxBridge.BridgeHeaders.
Module PR := FvNgxBridge.ParseResume.

Local Open Scope Z_scope.

(** ** One line across reads *)

Fixpoint line (buf : list Z) (pos : Z) (m : C.pm) (ss : list (list Z)) : C.out * list Z * list (list Z) :=
  match C.parse false false buf pos m with
  | C.OAgain m1 =>
      match ss with
      | [] => (C.OAgain m1, buf, [])
      | s :: ss' =>
          let '(o, b, r) := line (buf ++ s) (Z.of_nat (length buf)) (PR.resume m1) ss' in
          (PR.omerge m1 o, b, r)
      end
  | o => (o, buf, ss)
  end.

Lemma run_done_lt s : forall l k m k' m', C.run false false s k l m = C.ODone k' m' -> k' < k + Z.of_nat (length l).
Proof.
  induction l as [|c l IH]; intros k m k' m' H; cbn [C.run] in H; [discriminate H|].
  destruct (C.step false false s k c m); try discriminate H.
  - apply IH in H. cbn [length]. lia.
  - injection H as <- _. cbn [length]. lia.
Qed.

Lemma parse_done_lt s pos m k m' : 0 <= pos -> C.parse false false s pos m = C.ODone k m' -> k < Z.of_nat (length s).
Proof.
  unfold C.parse. intros Hp H. destruct (Nat.le_gt_cases (length s) (Z.to_nat pos)) as [L|L].
  - rewrite skipn_all2 in H by exact L. discriminate H.
  - apply run_done_lt in H. rewrite length_skipn in H. lia.
Qed.

Lemma omerge_done o x k m : PR.omerge o x = C.ODone k m -> exists m', x = C.ODone k m'.
Proof. destruct x; cbn; intros H; try discriminate H. injection H as <- _. eauto. Qed.

Lemma line_spec ss : forall buf pos m, 0 <= pos <= Z.of_nat (length buf) -> PR.Saved m ->
  let '(o, b, r) := line buf pos m ss in
  b ++ concat r = buf ++ concat ss /\ o = C.parse false false (buf ++ concat ss) pos m /\
  (forall k m', o = C.ODone k m' -> k < Z.of_nat (length b)).
Proof.
  induction ss as [|s ss IH]; intros buf pos m Hp Hs; cbn [line concat].
  - destruct (C.parse false false buf pos m) as [m1|k m1|k m1|m1] eqn:E;
      (split; [reflexivity|]); rewrite app_nil_r; (split; [symmetry; exact E|]);
      intros k' m' H; try discriminate H.
    injection H as <- <-. exact (parse_done_lt _ _ _ _ _ (proj1 Hp) E).
  - destruct (C.parse false false buf pos m) as [m1|k m1|k m1|m1] eqn:E.
    + assert (Hs1 : PR.Saved m1) by (unfold C.parse in E; exact (PR.run_saved _ _ _ _ _ Hs E)).
      specialize (IH (buf ++ s) (Z.of_nat (length buf)) (PR.resume m1)
                    ltac:(rewrite length_app; lia) (PR.saved_resume m1)).
      destruct (line (buf ++ s) (Z.of_nat (length buf)) (PR.resume m1) ss) as [[o b] r].
      destruct IH as (Eb & Eo & Hk). split; [rewrite Eb, <- app_assoc; reflexivity|]. split.
      * rewrite (PR.parse_two_calls buf (s ++ concat ss) pos m m1 Hp E Hs1), Eo, app_assoc. reflexivity.
      * intros k m' H. destruct (omerge_done _ _ _ _ H) as (m'' & ->). exact (Hk k m'' eq_refl).
    + split; [reflexivity|]. split; [symmetry; apply (PR.parse_prefix _ _ _ _ _ Hp E); discriminate|].
      intros k' m' H. injection H as <- <-. exact (parse_done_lt _ _ _ _ _ (proj1 Hp) E).
    + split; [reflexivity|]. split; [symmetry; apply (PR.parse_prefix _ _ _ _ _ Hp E); discriminate|].
      intros k' m' H. discriminate H.
    + split; [reflexivity|]. split; [symmetry; apply (PR.parse_prefix _ _ _ _ _ Hp E); discriminate|].
      intros k' m' H. discriminate H.
Qed.

(** ** The loop across reads *)

Fixpoint hreads (f : nat) (buf : list Z) (pos : Z) (ss : list (list Z)) : BH.hcres :=
  match f with
  | O => BH.HCMore
  | S g =>
      let '(o, b, r) := line buf pos C.fresh ss in
      match o with
      | C.ODone k m =>
          match C.hns m, C.hne m, C.hvs m, C.hve m, C.inv m with
          | Some a, Some e, Some c, Some d, Some z =>
              if z =? 0 then
                match hreads g b (k + 1) r with
                | BH.HCDone fs rest => BH.HCDone ((C.slice b a (e - a), C.slice b c (d - c)) :: fs) rest
                | o => o
                end
              else hreads g b (k + 1) r
          | _, _, _, _, _ => BH.HCErr
          end
      | C.OHDone k _ => BH.HCDone [] (skipn (Z.to_nat (k + 1)) (b ++ concat r))
      | C.OAgain _ => BH.HCMore
      | C.OInval _ => BH.HCErr
      end
  end.

(** *** The pointers a call writes are at or before the byte it stopped at *)

Definition ole (lo : Z) (o : option Z) (k : Z) : Prop := match o with Some p => lo <= p <= k | None => True end.
Definition Bnd (lo k : Z) (m : C.pm) : Prop :=
  ole lo (C.hns m) k /\ ole lo (C.hne m) k /\ ole lo (C.hvs m) k /\ ole lo (C.hve m) k.

Lemma ole_mono lo o k k' : k <= k' -> ole lo o k -> ole lo o k'.
Proof. destruct o; cbn; lia. Qed.

Lemma bnd_mono lo k k' m : k <= k' -> Bnd lo k m -> Bnd lo k' m.
Proof. intros L (A & B & C & D). repeat split; eapply ole_mono; eauto. Qed.

Definition rbnd (lo k : Z) (r : C.res) : Prop :=
  match r with C.RCont m | C.RDone m | C.RHDone m | C.RInval m => Bnd lo k m end.

Lemma step_bnd s lo k c m : lo <= k -> Bnd lo k m -> rbnd lo k (C.step false false s k c m).
Proof.
  intros Lk (A & B & D & E). unfold C.step.
  destruct (C.st m);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    cbn [rbnd]; unfold Bnd;
    cbn [C.st C.hns C.hne C.hvs C.hve C.set_st C.set_inv C.set_hns C.set_hne C.set_hvs C.set_hve C.first C.push C.reset ole];
    repeat split; try lia; assumption.
Qed.

Definition obnd (lo : Z) (o : C.out) : Prop :=
  match o with C.ODone k m => Bnd lo k m | _ => True end.

Lemma run_bnd s lo : forall l k m, lo <= k -> Bnd lo k m -> obnd lo (C.run false false s k l m).
Proof.
  induction l as [|c l IH]; intros k m Lk H; cbn [C.run]; [exact I|].
  pose proof (step_bnd s lo k c m Lk H) as S.
  destruct (C.step false false s k c m); cbn [rbnd obnd] in *; try exact I; [|exact S].
  apply IH; [lia|]. eapply bnd_mono; [|exact S]. lia.
Qed.

Lemma fresh_bnd lo k : Bnd lo k C.fresh.
Proof. repeat split. Qed.

Lemma slice_prefix b z a e k : Z.of_nat (length b) > k -> 0 <= a -> a <= k -> e <= k ->
  C.slice (b ++ z) a (e - a) = C.slice b a (e - a).
Proof.
  intros Hb Ha Hak Hek. unfold C.slice.
  rewrite skipn_app. replace (Z.to_nat a - length b)%nat with 0%nat by lia. rewrite skipn_O.
  rewrite firstn_app. rewrite length_skipn.
  replace (Z.to_nat (e - a) - (length b - Z.to_nat a))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma run_done_ge s : forall l k m k' m', C.run false false s k l m = C.ODone k' m' -> k <= k'.
Proof.
  induction l as [|c l IH]; intros k m k' m' H; cbn [C.run] in H; [discriminate H|].
  destruct (C.step false false s k c m); try discriminate H.
  - apply IH in H. lia.
  - injection H as <- _. lia.
Qed.

(** IC05: however the header section was split into reads, the loop gives
    what the one-buffer loop gives. *)
Theorem hreads_eq f : forall buf pos ss, 0 <= pos <= Z.of_nat (length buf) ->
  hreads f buf pos ss = BH.hcaller f (buf ++ concat ss) pos.
Proof.
  induction f as [|g IH]; intros buf pos ss Hp; [reflexivity|].
  cbn [hreads BH.hcaller].
  pose proof (line_spec ss buf pos C.fresh Hp ltac:(unfold PR.Saved; cbn; discriminate)) as L.
  destruct (line buf pos C.fresh ss) as [[o b] r]. destruct L as (Eb & Eo & Hk).
  rewrite <- Eo. destruct o as [m1|k m1|k m1|m1]; try reflexivity.
  - pose proof (Hk k m1 eq_refl) as Kb.
    assert (Kp : pos <= k) by (unfold C.parse in Eo; symmetry in Eo; exact (run_done_ge _ _ _ _ _ _ Eo)).
    assert (Bm : Bnd pos k m1).
    { pose proof (run_bnd (buf ++ concat ss) pos (skipn (Z.to_nat pos) (buf ++ concat ss)) pos C.fresh
                    ltac:(lia) (fresh_bnd pos pos)) as R.
      unfold C.parse in Eo. rewrite <- Eo in R. exact R. }
    destruct Bm as (B1 & B2 & B3 & B4).
    destruct (C.hns m1) as [a|], (C.hne m1) as [e|], (C.hvs m1) as [c|], (C.hve m1) as [d|], (C.inv m1) as [z|];
      try reflexivity. cbn [ole] in *.
    rewrite (IH b (k + 1) r ltac:(lia)), Eb.
    destruct (z =? 0); [|reflexivity].
    destruct (BH.hcaller g (buf ++ concat ss) (k + 1)) as [fs rest| |]; try reflexivity.
    rewrite <- Eb.
    rewrite (slice_prefix b (concat r) a e k), (slice_prefix b (concat r) c d k); try lia; try reflexivity.
  - rewrite Eb. reflexivity.
Qed.

(** IC05: with [BridgeHeaders.headers_bridge]: the loop as nginx runs it,
    on the header section split into any reads, computes fv-http's
    [NgxHeaders.ngx_headers] of all of it. *)
Corollary hreads_bridge (ss : list bytes) :
  hreads (S (S (length (concat ss)))) [] 0 (map ReqLineStep.zs ss) = BH.lift (NgxHeaders.ngx_headers (concat ss)).
Proof.
  rewrite hreads_eq by (cbn; lia). cbn [app].
  assert (E : concat (map ReqLineStep.zs ss) = ReqLineStep.zs (concat ss)).
  { unfold ReqLineStep.zs. rewrite concat_map. reflexivity. }
  rewrite E. apply BH.headers_bridge.
Qed.
