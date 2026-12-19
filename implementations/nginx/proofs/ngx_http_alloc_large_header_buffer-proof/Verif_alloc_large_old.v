(** * ngx_http_alloc_large_header_buffer, block 2: [old].

    [old = request_line ? r->request_start : r->header_name_start;] *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib.

Lemma blk_old {Espec : OracleKind} (w : W) (MORE : statement) :
  pre_ok w -> crlf_ok w ->
  semax Delta_f (S0o w) MORE (RETA w) ->
  semax Delta_f (S0 w) (cut 1 (tail 1 body) MORE) (RETA w).
Proof.
  intros Hw Enc HK. open_w w. open_pre Hw. open_block.
  rewrite req_split. unfold req_ptrs, vl in *. Intros.
  assert_PROP (isptr hs) as Phs by entailer!.
  (* the field loaded is the start of the line ([hs + O]) when
     [r->state <> 0]; when [r->state = 0] (a header line: post-crlf is
     past) it is initialised, so a pointer or NULL, and is not used *)
  assert_PROP (tc_val' (tptr tuchar) (orig ov 1)) as Tc1 by entailer!.
  assert (Hoff : st <> 0 -> is_pointer_or_null (orig ov (old_ix rl))).
  { intro N. unfold orig. rewrite (Hold N). destruct hs; try contradiction; exact I. }
  assert (Hop9 : rl <> 0 -> is_pointer_or_null (orig ov 9)).
  { intro N. assert (Nst : st <> 0).
    { intro E. rewrite E, (proj2 (Z.eqb_neq rl 0) N) in Enc. simpl in Enc. discriminate. }
    generalize (Hoff Nst). unfold old_ix. rewrite (proj2 (Z.eqb_neq rl 0) N). auto. }
  assert (Hop1 : rl = 0 -> is_pointer_or_null (orig ov 1)).
  { intro E. destruct (Z.eq_dec st 0) as [Est|Nst]; [exact (Tc1 (Hty E Est))|].
    generalize (Hoff Nst). unfold old_ix. rewrite E. auto. }
  forward_if (temp _t'2 (orig ov (old_ix rl))).
  { assert (Nrl : rl <> 0).
    { intro E; subst rl. match goal with H : Int64.repr 0 <> _ |- _ => apply H; reflexivity end. }
    fwd. fwd. entailer!. unfold old_ix. destruct (Z.eqb_spec rl 0); [contradiction|reflexivity]. }
  { assert (Erl : rl = 0).
    { match goal with H : Int64.repr rl = Int64.zero |- _ =>
        apply repr64_eq0 in H; [exact H | lia] end. }
    fwd. fwd. entailer!. }
  forward.
  sep_apply (req_ptrs_fold r (orig ov)).
  sep_apply (req_join c hplen hcp hb st (orig ov) r).
  eapply semax_pre; [| apply HK].
  entailer!.
Qed.
