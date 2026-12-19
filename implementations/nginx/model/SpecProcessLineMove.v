(** * ngx_http_process_request_line: the request line moved to a new buffer

    No C here.  When ngx_http_alloc_large_header_buffer copies
    [request_start .. pos) to the start of a new buffer and relocates every
    pointer of the parser by [- request_start] ([shift]), the state is again
    one reached from a new request on the new buffer ([reach_move]). *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine SpecProcessLine.
Import ListNotations.
Open Scope Z_scope.

Definition pshift (a : Z) (p : pv) : pv :=
  match p with PAt z => PAt (z - a) | q => q end.

(** Every pointer field moved by [- a]. *)
Definition shift (a : Z) (s : st) : st :=
  St (s_q s) (s_method s) (s_major s) (s_minor s) (pshift a (s_rs s)) (pshift a (s_me s))
     (pshift a (s_ss s)) (pshift a (s_se s)) (pshift a (s_hs s)) (pshift a (s_he s))
     (pshift a (s_us s)) (pshift a (s_ue s)) (pshift a (s_ux s)) (pshift a (s_as s))
     (pshift a (s_re s)) (pshift a (s_hp s)) (s_cx s) (s_qu s) (s_pl s) (s_em s).

Definition shift_res (a : Z) (r : res) : res :=
  match r with
  | RCont s => RCont (shift a s) | RDone s => RDone (shift a s) | RErr rc s => RErr rc (shift a s)
  end.

Definition shift_out (a : Z) (o : out) : out :=
  match o with
  | OAgain k s => OAgain (k - a) (shift a s) | ODone k s => ODone (k - a) (shift a s)
  | OErr rc s => OErr rc (shift a s)
  end.

(** In [sw_method], [request_start] is not before the cut. *)
Definition J (a : Z) (s : st) : Prop :=
  s_q s = QMethod -> exists z, s_rs s = PAt z /\ a <= z.

Local Ltac unfold_step := unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

Lemma mbytes_shift bs a z k :
  0 <= a <= z ->
  mbytes (skipn (Z.to_nat a) bs) (PAt (z - a)) (k - a) = mbytes bs (PAt z) k.
Proof.
  intro H. unfold mbytes. rewrite skipn_skipn.
  replace (Z.to_nat (z - a) + Z.to_nat a)%nat with (Z.to_nat z) by lia.
  f_equal. f_equal. lia.
Qed.

Lemma shift_res_if a (b : bool) (x y : res) :
  shift_res a (if b then x else y) = if b then shift_res a x else shift_res a y.
Proof. destruct b; reflexivity. Qed.

Lemma shift_res_opt a (o : option Z) (f : Z -> res) (y : res) :
  shift_res a (match o with Some z => f z | None => y end) =
  match o with Some z => shift_res a (f z) | None => shift_res a y end.
Proof. destruct o; reflexivity. Qed.

Lemma shift_if a (b : bool) (x y : st) :
  shift a (if b then x else y) = if b then shift a x else shift a y.
Proof. destruct b; reflexivity. Qed.

Lemma pshift_padd a p d : pshift a (padd p d) = padd (pshift a p) d.
Proof. destruct p; cbn; try reflexivity. f_equal. lia. Qed.

Lemma pshift_at a z : pshift a (PAt z) = PAt (z - a).
Proof. reflexivity. Qed.

Section Setters.
Variables (a : Z) (s : st).
Lemma sh_q q : shift a (set_q s q) = set_q (shift a s) q. Proof. reflexivity. Qed.
Lemma sh_method x : shift a (set_method s x) = set_method (shift a s) x. Proof. reflexivity. Qed.
Lemma sh_major x : shift a (set_major s x) = set_major (shift a s) x. Proof. reflexivity. Qed.
Lemma sh_minor x : shift a (set_minor s x) = set_minor (shift a s) x. Proof. reflexivity. Qed.
Lemma sh_rs p : shift a (set_rs s p) = set_rs (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_me p : shift a (set_me s p) = set_me (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_ss p : shift a (set_ss s p) = set_ss (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_se p : shift a (set_se s p) = set_se (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_hs p : shift a (set_hs s p) = set_hs (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_he p : shift a (set_he s p) = set_he (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_us p : shift a (set_us s p) = set_us (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_ue p : shift a (set_ue s p) = set_ue (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_ux p : shift a (set_ux s p) = set_ux (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_as p : shift a (set_as s p) = set_as (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_re p : shift a (set_re s p) = set_re (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_hp p : shift a (set_hp s p) = set_hp (shift a s) (pshift a p). Proof. reflexivity. Qed.
Lemma sh_cx : shift a (set_cx s) = set_cx (shift a s). Proof. reflexivity. Qed.
Lemma sh_qu : shift a (set_qu s) = set_qu (shift a s). Proof. reflexivity. Qed.
Lemma sh_pl : shift a (set_pl s) = set_pl (shift a s). Proof. reflexivity. Qed.
Lemma sh_em : shift a (set_em s) = set_em (shift a s). Proof. reflexivity. Qed.
Lemma sh_se_get : s_se (shift a s) = pshift a (s_se s). Proof. reflexivity. Qed.
Lemma sh_method_get : s_method (shift a s) = s_method s. Proof. reflexivity. Qed.
Lemma sh_major_get : s_major (shift a s) = s_major s. Proof. reflexivity. Qed.
Lemma sh_minor_get : s_minor (shift a s) = s_minor s. Proof. reflexivity. Qed.
Lemma sh_q_get : s_q (shift a s) = s_q s. Proof. reflexivity. Qed.
End Setters.

Lemma step_shift bs a k s c :
  0 <= a <= k -> J a s ->
  step (skipn (Z.to_nat a) bs) (k - a) (shift a s) c = shift_res a (step bs k s c).
Proof.
  intros Ha HJ.
  assert (E1 : k - a + 1 = k + 1 - a) by lia.
  assert (E2 : k - a - 1 = k - 1 - a) by lia.
  unfold_step.
  rewrite sh_q_get, sh_method_get, sh_major_get, sh_minor_get.
  destruct (s_q s) eqn:Q.
  2: { destruct (HJ Q) as (z & Hz & Hz').
       change (s_rs (shift a s)) with (pshift a (s_rs s)). rewrite Hz. cbn [pshift].
       rewrite mbytes_shift by lia. rewrite E2. clear Q.
       destruct (c =? 32); [|destruct (negb (is_mchar c)); reflexivity].
       destruct (method_of _); [|reflexivity]. reflexivity. }
  all: clear Q; rewrite ?E1, ?E2;
       repeat (rewrite shift_res_if || rewrite shift_res_opt); cbn [shift_res];
       repeat first [ rewrite shift_if | rewrite sh_q | rewrite sh_method | rewrite sh_major
                    | rewrite sh_minor | rewrite sh_rs | rewrite sh_me | rewrite sh_ss
                    | rewrite sh_se | rewrite sh_hs | rewrite sh_he | rewrite sh_us
                    | rewrite sh_ue | rewrite sh_ux | rewrite sh_as | rewrite sh_re
                    | rewrite sh_hp | rewrite sh_cx | rewrite sh_qu | rewrite sh_pl
                    | rewrite sh_em | rewrite pshift_padd | rewrite pshift_at
                    | rewrite sh_se_get | rewrite sh_method_get ];
       reflexivity.
Qed.

Lemma step_J bs a k s c s' :
  a <= k -> J a s -> step bs k s c = RCont s' -> J a s'.
Proof.
  intros Ha HJ. unfold J in *. unfold_step.
  destruct (s_q s) eqn:Q; intro S;
    repeat match type of S with
    | context [if ?b then _ else _] => destruct b
    | context [match ?o with Some _ => _ | None => _ end] => destruct o
    end;
    try discriminate S; injection S as <-; st_simpl;
    try (intro E; discriminate E); auto.
  all: try (intros _; exists k; split; [reflexivity | lia]).
  all: try (match goal with |- context [if ?b then _ else _] => destruct b end; intro E; discriminate E).
  all: try (rewrite Q; intro E; discriminate E).
Qed.

Lemma run_shift bs a l : forall k s,
  0 <= a <= k -> J a s ->
  run (skipn (Z.to_nat a) bs) (k - a) l (shift a s) = shift_out a (run bs k l s).
Proof.
  induction l as [|c l IH]; intros k s Ha HJ; simpl; [reflexivity|].
  rewrite step_shift by auto.
  destruct (step bs k s c) as [s1|s1|rc s1] eqn:S; cbn [shift_res]; try reflexivity.
  replace (k - a + 1) with (k + 1 - a) by lia.
  apply IH; [lia | eapply step_J; eauto; lia].
Qed.

(** ** Splitting the run where the line starts *)

Lemma run_leave bs l : forall k x k' m,
  run bs k l (fresh_rs x) = OAgain k' m -> s_q m <> QStart ->
  exists j y l1 l2,
    l = l1 ++ l2 /\ j = k + Z.of_nat (length l1) /\ l2 <> [] /\
    run bs k l1 (fresh_rs x) = OAgain j (fresh_rs y) /\
    run bs j l2 (fresh_rs y) = OAgain k' m /\ s_rs m = PAt j.
Proof.
  induction l as [|c l IH]; intros k x k' m E N; simpl in E.
  - injection E as <- <-. contradiction.
  - rewrite step_start in E.
    destruct ((c =? 13) || (c =? 10)) eqn:C.
    + destruct (IH _ _ _ _ E N) as (j & y & l1 & l2 & -> & Hj & NE & E1 & E2 & Hr).
      exists j, y, (c :: l1), l2. simpl length. split; [reflexivity|]. split; [lia|].
      split; [exact NE|]. split; [simpl; rewrite step_start, C; exact E1|]. auto.
    + destruct (negb (is_mchar c)) eqn:M; [discriminate|].
      exists k, x, [], (c :: l). split; [reflexivity|]. split; [simpl; lia|].
      split; [discriminate|]. split; [reflexivity|]. split.
      * simpl. rewrite step_start, C, M. exact E.
      * apply run_rs in E; [|discriminate]. destruct E as [E _]. rewrite E. reflexivity.
Qed.

Lemma run_start_any bs k l y y' :
  l <> [] -> run bs k l (fresh_rs y) = run bs k l (fresh_rs y').
Proof.
  intro N. destruct l as [|c l]; [contradiction|]. simpl. rewrite !step_start. reflexivity.
Qed.

Lemma skipn_seg_seg bs p0 a pos :
  0 <= p0 <= a -> a <= pos ->
  skipn (Z.to_nat (a - p0)) (seg bs p0 pos) = seg bs a pos.
Proof.
  intros H1 H2. unfold seg. rewrite skipn_firstn_comm, skipn_skipn. f_equal; [lia|]. f_equal. lia.
Qed.

Lemma shift_fresh a : shift a (fresh_rs PNull) = fresh_rs PNull.
Proof. reflexivity. Qed.

Lemma blen_seg bs i j : 0 <= i <= j -> j <= blen bs -> blen (seg bs i j) = j - i.
Proof. intros. unfold blen. apply length_seg; auto. Qed.

(** The move: the new buffer holds [request_start .. pos) at its start. *)
Theorem reach_move bs p0 x pos m a :
  Reach bs p0 x pos m -> s_q m <> QStart -> s_rs m = PAt a ->
  p0 <= a < pos /\ Reach (seg bs a pos) 0 PNull (pos - a) (shift a m).
Proof.
  intros (H1 & H2 & N & E) Q Ha.
  destruct (run_leave _ _ _ _ _ _ E Q) as (j & y & l1 & l2 & EL & Hj & NE & E1 & E2 & Hr).
  rewrite Ha in Hr. injection Hr as <-.
  pose proof (run_pos bs p0 l1 (fresh_rs x)) as P1. rewrite E1 in P1.
  pose proof (run_pos bs a l2 (fresh_rs y)) as P2. rewrite E2 in P2.
  assert (LL : Z.of_nat (length (seg bs p0 pos)) = pos - p0) by (apply length_seg; lia).
  rewrite EL, length_app in LL.
  assert (Hl2 : l2 = seg bs a pos).
  { rewrite <- (skipn_seg_seg bs p0 a pos) by lia. rewrite EL.
    replace (Z.to_nat (a - p0)) with (length l1) by lia. symmetry. apply skipn_app_exact. }
  assert (Ha' : p0 <= a < pos).
  { destruct l2; [contradiction|]. simpl length in LL. lia. }
  split; [exact Ha'|].
  rewrite (run_start_any bs a l2 y PNull NE) in E2.
  pose proof (run_shift bs a l2 a (fresh_rs PNull) ltac:(lia) ltac:(intro D; discriminate D)) as S.
  rewrite E2, shift_fresh, Z.sub_diag in S. cbn [shift_out] in S.
  unfold Reach. rewrite blen_seg by lia.
  split; [lia|]. split; [lia|]. split; [left; reflexivity|].
  replace (seg (seg bs a pos) 0 (pos - a)) with (seg bs a pos).
  2: { unfold seg at 2. rewrite Z.sub_0_r. simpl skipn. rewrite firstn_all2; [reflexivity|].
       pose proof (length_seg bs a pos ltac:(lia) ltac:(lia)). lia. }
  rewrite (run_prefix (seg bs a pos) (skipn (Z.to_nat a) bs) (pos - a)); try lia.
  - rewrite <- Hl2. exact S.
  - rewrite length_seg by lia. lia.
  - rewrite blen_seg by lia. lia.
  - unfold blen. rewrite length_skipn. unfold blen in H2. lia.
  - unfold seg. rewrite firstn_firstn. f_equal. lia.
  - apply mok_start.
Qed.
