(** * ngx_http_alloc_large_header_buffer, block 8: the relocation block in
    the function's state (the frame rule around
    [Verif_alloc_large_relocs.reloc_if]). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_steps Verif_alloc_large_relocs.

(** List append, under its own name: the frame is computed with [cbv],
    which must not unfold [app] inside the assertions. *)
Fixpoint cat {A : Type} (x y : list A) : list A :=
  match x with nil => y | h :: t => h :: cat t y end.

Lemma not_modified_b : ~ modifiedvars s_reloc _b.
Proof. intro H. unfold modifiedvars in H. vm_compute in H. exact H. Qed.

Lemma blk_reloc {Espec : OracleKind} (w : W) (tk : fre) (la : list bool) (o' : bufo)
    (bytes' : list val) (MORE : statement) :
  pre_ok w -> head_ok w -> taken w tk la -> w_st w <> 0 -> w_P w - w_O w <= fr_len tk ->
  semax Delta_f
    (S4 w tk la o' bytes' (reloc_code (w_rl w) (w_O w) (fr_s tk) (w_hs w) (w_f w) (w_ov w)))
    MORE (RETA w) ->
  semax Delta_f (S4 w tk la o' bytes' (orig (w_ov w)))
    (cut 1 (tail 15 body) MORE) (RETA w).
Proof.
  intros Hw Hh Htk Nst HL HK.
  pose proof (live_fields w tk la Hw Hh Htk Nst HL) as LF.
  open_w w. open_pre Hw. open_block.
  destruct tk as [cl b nx bo bs BL bbytes].
  cbn [fr_cl fr_b fr_next fr_o fr_s fr_len fr_bytes] in *.
  destruct Htk as (Pbs & HBL & Hbb & Hcase).
  set (HB := data_at Tsh tbuf _ hb). set (TB := data_at Tsh tbuf _ b).
  assert_PROP (isptr hs) as Phs by entailer!.
  (* the function relocates: the fields of the parser that was run are in
     the header buffer *)
  destruct (LF Phs) as (Hfb & _ & _ & Hin).
  rewrite (req_at_ext c hplen hcp hb st _ _ Hin).
  rewrite req_split. unfold req_ptrs, vl in *. Intros.
  match goal with |- semax _ (PROPx _ (LOCALx _ (SEPx ?R))) _ _ =>
    let fr := eval cbv [firstn skipn cat] in
                (cat (firstn 6 R) (cat (firstn 1 (skipn 22 R)) (skipn 24 R))) in
    eapply (semax_frame_seq [temp _b b; gvars gv] fr)
  end.
  - apply (reloc_if r bs hs O P rl shb hbytes f ov); auto; lia.
  - unfold reloc_locals, rfields. cbn [app]. entailer!.
  - unfold closed_wrt_modvars. apply closed_wrt_LOCALx; [|apply closed_wrt_SEPx].
    repeat constructor.
    apply closed_wrt_temp. exact not_modified_b.
  - unfold reloc_locals, rfields. cbn [app]. Intros.
    sep_apply (req_join_all c hplen hcp hb st (reloc_code rl O bs hs f ov) r).
    subst HB TB.
    eapply semax_pre; [| apply HK].
    entailer!.
Qed.
