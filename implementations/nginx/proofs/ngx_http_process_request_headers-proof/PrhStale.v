(** * ngx_http_process_request_headers: the stale header pointers

    [stale_ok] (PrhDefs.v) across the loop's steps, and what it gives the
    call of ngx_http_alloc_large_header_buffer: its precondition on the
    header pointers ([stale_pre]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
From NginxFV Require Import PrhLemmas_run PrhLemmas_sinv PrhLemmas.
Local Open Scope Z_scope.

(** ** The parser's pointers *)

(** A step keeps a pointer or sets it to the byte it reads. *)
Definition kept_or (k : Z) (o o' : option Z) : Prop := o' = o \/ o' = Some k.

Lemma step_ptrs au up s k c m :
  match step au up s k c m with
  | RCont m' | RDone m' | RHDone m' | RInval m' =>
      kept_or k (hns m) (hns m') /\ kept_or k (hne m) (hne m') /\
      kept_or k (hvs m) (hvs m') /\ kept_or k (hve m) (hve m')
  end.
Proof.
  destruct m as [q h i l v a1 a2 a3 a4]. unfold kept_or.
  destruct q; unfold step; simpl; bdestr; simpl; auto 10.
Qed.

(** A run that ends with NGX_AGAIN keeps a pointer or sets it in the
    bytes it read. *)
Definition set_in (lo hi : Z) (o o' : option Z) : Prop :=
  o' = o \/ exists z, o' = Some z /\ lo <= z < hi.

Lemma set_in_step k hi o o' o'' :
  kept_or k o o' -> set_in (k + 1) hi o' o'' -> k < hi -> set_in k hi o o''.
Proof.
  unfold kept_or, set_in. intros [-> | ->] [-> | (z & -> & Hz)] Hk; auto.
  - right. exists z. split; auto. lia.
  - right. exists k. split; auto. lia.
  - right. exists z. split; auto. lia.
Qed.

Lemma run_ptrs au up s :
  forall l k m m1, run au up s k l m = OAgain m1 ->
  set_in k (k + Zlength l) (hns m) (hns m1) /\ set_in k (k + Zlength l) (hne m) (hne m1) /\
  set_in k (k + Zlength l) (hvs m) (hvs m1) /\ set_in k (k + Zlength l) (hve m) (hve m1).
Proof.
  induction l as [|c l IH]; intros k m m1 H; simpl in H.
  - injection H as <-. unfold set_in. auto.
  - pose proof (step_ptrs au up s k c m) as SP.
    destruct (step au up s k c m) as [p|p|p|p]; try discriminate.
    destruct SP as (S1 & S2 & S3 & S4).
    destruct (IH (k + 1) p m1 H) as (I1 & I2 & I3 & I4).
    rewrite Zlength_cons. pose proof (Zlength_nonneg l).
    replace (k + Z.succ (Zlength l)) with (k + 1 + Zlength l) by lia.
    repeat split; eapply set_in_step; eauto; lia.
Qed.

(** Inside a line header_name_start is not written. *)
Lemma step_keep_hns au s k c m m' :
  st m <> SStart -> step au false s k c m = RCont m' -> hns m' = hns m.
Proof.
  intros Hn H. destruct m as [q h i l v a1 a2 a3 a4]; simpl in Hn.
  destruct q; try congruence; unfold step in H; simpl in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b eqn:? end;
  inversion H; subst; reflexivity.
Qed.

Lemma step_start_hns au s k c m m' :
  st m = SStart -> step au false s k c m = RCont m' -> hns m' = Some k.
Proof.
  intros Hn H. destruct m as [q h i l v a1 a2 a3 a4]; simpl in Hn. subst q.
  unfold step in H; simpl in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b eqn:? end;
  inversion H; subst; reflexivity.
Qed.

Lemma run_keep_hns au s :
  forall l k m m1, st m <> SStart -> st m <> SIgnore -> run au false s k l m = OAgain m1 ->
  hns m1 = hns m /\ st m1 <> SStart.
Proof.
  induction l as [|c l IH]; intros k m m1 N1 N2 H; simpl in H.
  - injection H as <-. auto.
  - destruct (step au false s k c m) as [p|p|p|p] eqn:Es; try discriminate.
    destruct (step_noign au s k c m p N2 Es) as [M1 M2].
    destruct (IH (k + 1) p m1 M1 M2 H) as [A B].
    rewrite A. split; auto. exact (step_keep_hns au s k c m p N1 Es).
Qed.

Lemma run_start_hns au s l k m m1 :
  st m = SStart -> run au false s k l m = OAgain m1 -> st m1 <> SStart -> hns m1 = Some k.
Proof.
  intros E H N. destruct l as [|c l]; simpl in H.
  - injection H as <-. contradiction.
  - destruct (step au false s k c m) as [p|p|p|p] eqn:Es; try discriminate.
    destruct (step_noign au s k c m p ltac:(congruence) Es) as [M1 M2].
    destruct (run_keep_hns au s l (k + 1) p m1 M1 M2 H) as [A _].
    rewrite A. exact (step_start_hns au s k c m p E Es).
Qed.

(** ** [fields_in] *)

Lemma fld_in_pos B v pos' :
  fld_in B v -> b_pos B <= pos' -> fld_in (set_pos pos' B) v.
Proof.
  intros [-> | (z & Hz & ->)] Hp; [left; reflexivity | right].
  exists z. split; [simpl; lia | reflexivity].
Qed.

(** A field after the parser returned NGX_AGAIN at [pos']. *)
Lemma fld_after B o o' v hi pos' :
  ptr_at (b_base B) o v -> fld_in B v -> set_in (b_pos B) hi o o' ->
  0 <= b_pos B -> hi <= pos' -> b_pos B <= pos' ->
  fld_in (set_pos pos' B) (opt_ptr' (b_base B) o' v).
Proof.
  intros Hp Hf [-> | (z & -> & Hz)] H0 Hh Hpp.
  - replace (opt_ptr' (b_base B) o v) with v
      by (destruct o; simpl in *; auto).
    apply fld_in_pos; auto.
  - right. exists z. split; [simpl; lia | reflexivity].
Qed.

Lemma fields_in_stored S m1 lv E : fields_in S -> fields_in (stored_state S m1 lv E).
Proof. intro H. exact H. Qed.

Lemma fields_in_cf S C : fields_in S -> fields_in (set_cf C S).
Proof. intro H. exact H. Qed.

(** NGX_OK: the parser has set the four pointers in this buffer. *)
Lemma fields_in_done S k m1 :
  sinv S -> parse_of S = ODone k m1 -> fields_in (done_state S k m1).
Proof.
  intros SI EO.
  destruct (done_facts S k m1 SI EO)
    as (a & b & c & d & Ea & Eb & Ec & Ed & Hab & Hbc & Hd & Hk & _).
  unfold fields_in, fld_in, done_state, parsed, pf_after, opt_ptr', set_pos; simpl.
  rewrite Ea, Eb, Ec, Ed.
  repeat split; right; eexists; (split; [| reflexivity]); lia.
Qed.

(** ** [stale_ok] across the steps *)

Lemma stale_done G S k m1 :
  sinv S -> parse_of S = ODone k m1 -> stale_ok G (done_state S k m1).
Proof. intros. left. eapply fields_in_done; eauto. Qed.

Lemma stale_stored G S m1 lv E : fields_in S -> stale_ok G (stored_state S m1 lv E).
Proof. intro. left. apply fields_in_stored; auto. Qed.

Lemma stale_hstep G S m1 lv E off els0 S' :
  fields_in S -> h_step off (stored_state S m1 lv E) els0 E S' -> stale_ok G S'.
Proof.
  intros H (els0' & nx & H' & C & -> & _). left. exact (fields_in_stored S m1 lv E H).
Qed.

Lemma stale_read G S n nb S' : read_ok S n nb S' -> stale_ok G S -> stale_ok G S'.
Proof.
  intros (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & _) H.
  unfold stale_ok, fields_in, fld_in, first_line in *.
  rewrite E2, E3, E4, E6, E7, E13. exact H.
Qed.

(** ngx_http_alloc_large_header_buffer returned NGX_OK: the line, if one
    is unfinished, starts the new buffer, which is at least the current
    size long: new, or from [hc->free] under [free_ok]. *)
Lemma stale_alloc Gl S S' :
  sinv S -> alloc_ok S S' -> alloc_cap Gl S S' -> free_ok Gl -> stale_ok Gl S'.
Proof.
  intros SI A AC FO. right.
  pose proof SI as SI'. dsinv SI'.
  unfold alloc_ok in A.
  destruct A as (Q1 & Q2 & Q3 & Q4 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & Erc & A).
  split.
  - unfold first_line. destruct (st (s_m S)) eqn:Est.
    1: { destruct A as (_ & Epos & Em & _). rewrite Em. unfold trim. rewrite Est. simpl. exact Epos. }
    all: try congruence.
    all: assert (N : st (s_m S) <> SStart) by congruence;
      assert (N2 : st (s_m S) <> SIgnore) by congruence;
      destruct (line_start_bound S SI N) as [Ea _];
      destruct A as (_ & _ & Em & _); rewrite Em;
      rewrite (proj1 (shift_trim_fields (line_start (s_m S)) (s_m S))), Est;
      unfold line_start at 1;
      rewrite (shift_trim_hns (line_start (s_m S)) (s_m S) N N2 Ea); reflexivity.
  - rewrite E6. destruct AC as [-> | Hin]; [lia | exact (FO _ Hin _)].
Qed.

(** NGX_AGAIN from the parser. *)
Lemma stale_again Gl S m1 :
  sinv S -> parse_of S = OAgain m1 -> stale_ok Gl S -> stale_ok Gl (again_state S m1).
Proof.
  intros SI EO H. pose proof SI as SI'. dsinv SI'.
  unfold parse_of, prun, parse in EO.
  set (au := negb (c_au (s_cf S) =? 0)) in *. set (s := bytes (b_bs (s_buf S))) in *.
  assert (Hlen : b_pos (s_buf S) + Zlength (skipn (Z.to_nat (b_pos (s_buf S))) s) =
                 b_last (s_buf S)).
  { rewrite Zlength_skipn. subst s. rewrite Zlength_bytes'. unfold b_last in *. lia. }
  destruct H as [F | [FL Hc]].
  - left.
    destruct (run_ptrs au false s _ _ _ _ EO) as (R1 & R2 & R3 & R4). rewrite Hlen in *.
    destruct PR as (P1 & P2 & P3 & P4 & _). destruct F as (F1 & F2 & F3 & F4).
    unfold fields_in, again_state, pf_after; simpl.
    repeat split; eapply fld_after; eauto; lia.
  - right. split; [| exact Hc].
    unfold first_line in *. unfold again_state; simpl.
    destruct (run_noign au s _ _ _ m1 Nign EO) as [_ B].
    destruct (st (s_m S)) eqn:Est.
    1: { destruct (st m1) eqn:Est1.
         1: { destruct (B eq_refl) as [Hn _].
              assert (Hz : Zlength (skipn (Z.to_nat (b_pos (s_buf S))) s) = 0)
                by (rewrite Hn; reflexivity).
              lia. }
         all: unfold line_start;
           rewrite (run_start_hns au s _ _ _ m1 Est EO ltac:(congruence)); simpl; exact FL. }
    all: try (exfalso; congruence).
    all: destruct (run_keep_hns au s (skipn (Z.to_nat (b_pos (s_buf S))) s) (b_pos (s_buf S))
                     (s_m S) m1 ltac:(congruence) ltac:(congruence) EO) as [A N];
      destruct (st m1); try congruence; unfold line_start in *; rewrite A; exact FL.
Qed.

(** ** The call of ngx_http_alloc_large_header_buffer *)

(** Its precondition on the header pointers: when the line is shorter than
    the size, they are in the buffer.  Otherwise the buffer is full, at
    least the size long, and the line started it. *)
Lemma stale_pre G S :
  sinv S -> full S -> stale_ok G S -> st (s_m S) <> SStart ->
  b_pos (s_buf S) - line_start (s_m S) < g_ls G (c_cscf (s_cf S)) -> fields_in S.
Proof.
  intros SI F [H | [FL Hc]] N L; auto.
  exfalso. unfold first_line, full in *.
  destruct (st (s_m S)); try congruence; lia.
Qed.

Lemma offset_not_undef p z : isptr p -> offset_val z p <> Vundef.
Proof. destruct p; simpl; intros; try contradiction; discriminate. Qed.

(** ** The request left waiting

    ngx_http_read_request_header returned NGX_AGAIN: nothing changed, so
    the state the handler leaves is one its precondition holds in. *)
Lemma sinv_read_again S nb S' : sinv S -> read_ok S NGX_AGAIN nb S' -> sinv S'.
Proof.
  intros SI R. unfold read_ok in R.
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & R).
  destruct (b_pos (s_buf S) <? b_last (s_buf S)) eqn:Elt.
  - destruct R as (_ & _ & ->). exact SI.
  - destruct R as [(_ & _ & Ebs) | [R | (Hn & _)]].
    + dsinv SI.
      assert (Hl' : b_last (s_buf S') = b_last (s_buf S)) by (unfold b_last; rewrite Ebs; reflexivity).
      rewrite E3, Hl' in E5.
      unfold sinv. rewrite E1, E2, E3, E4, E6, E7, E9, E13, E14, Hl', Ebs.
      refine (conj Pb (conj Pp (conj Hpos (conj Hlast (conj Hcap (conj E5 (conj G (conj Nign
        (conj Hidx (conj Hlc (conj PR (conj HNS (conj Hcnt (conj Hels _)))))))))))))).
      unfold rlok, cs in *. rewrite E3, E4, E6, E8. exact RL.
    + unfold NGX_AGAIN, NGX_ERROR in R; lia.
    + unfold NGX_AGAIN in Hn; lia.
Qed.
