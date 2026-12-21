(** * VST proof: ngx_http_process_header_line (nginx-1.31.10 src/http/ngx_http_request.c:1825) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import HdrDefs HdrLemmas ngx_http_header_handlers.
Local Open Scope logic.

Lemma body_ngx_http_process_header_line {XR : Type} (Rq : XR -> mpred) :
  semax_body Vprog (Gprog Rq) f_ngx_http_process_header_line ngx_http_process_header_line_spec.
Proof.
  start_function.
  rename H into FCr, H0 into FCh, H1 into FCps, H2 into Hoff.
  forward.
  assert (E : force_val (sem_binary_operation' Oadd (tptr tschar) tulong
                    (eval_cast (tptr (Tstruct _ngx_http_headers_in_s noattr))
                       (tptr tschar) (eval_field treq _headers_in r)) (vl off)) = slot r off).
  { unfold slot, field_address. rewrite if_true by auto with field_compatible.
    assert (Pr : isptr r) by auto with field_compatible.
    destruct r; try contradiction. unfold eval_field, eval_cast. simpl.
    unfold sem_add_ptr_long. simpl.
    rewrite Ptrofs.mul_commut, Ptrofs.mul_one. unfold Ptrofs.of_int64.
    rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
  rewrite E. clear E.
  assert (FCps' : Forall (field_compatible telt []) (map fst es))
    by (rewrite Forall_map; exact FCps).
  forward_loop
    (EX ps1 : list val, EX ps2 : list val,
     PROP ((map fst es) = ps1 ++ ps2)
     LOCAL (temp _ph (endc (slot r off) ps1); temp _r r; temp _h h; temp _offset (vl off))
     SEP (seg (slot r off) ps1; cells (endc (slot r off) ps1) ps2; hashes es;
          data_at_ Tsh (tptr telt) (nx h)))
  break:
    (PROP ()
     LOCAL (temp _ph (endc (slot r off) (map fst es)); temp _r r; temp _h h; temp _offset (vl off))
     SEP (seg (slot r off) (map fst es); data_at Tsh (tptr telt) nullval (endc (slot r off) (map fst es)); hashes es;
          data_at_ Tsh (tptr telt) (nx h))).
  { Exists (@nil val) (map fst es). entailer!. }
  { Intros ps1 ps2. destruct ps2 as [|p ps2]; simpl cells.
    - forward. forward_if; [contradiction|].
      forward. rewrite app_nil_r in H. rewrite H. entailer!.
    - assert (FCp : field_compatible telt [] p).
      { rewrite H in FCps'. rewrite Forall_app in FCps'. destruct FCps' as [_ F]. exact (Forall_inv F). }
      assert (Inp : In p (map fst es)) by (rewrite H; apply in_app_iff; right; left; auto).
      Intros. forward. forward_if.
      { apply denote_tc_test_eq_split; [| apply valid_pointer_zero64; auto].
        eapply derives_trans with (hashes es * TT); [cancel |].
        apply sepcon_valid_pointer1, hashes_valid, Inp. }
      { forward. forward.
        Exists (ps1 ++ [p]) ps2. entailer!.
        { split; [rewrite <- app_assoc; auto |].
          rewrite endc_snoc. unfold nx. rewrite field_address_offset by auto with field_compatible.
          reflexivity. }
        rewrite seg_snoc, endc_snoc. cancel. }
      { exfalso. assert (isptr p) by auto with field_compatible. subst p. contradiction. } }
  forward.
  rewrite nx_field_.
  forward.
  forward.
  rewrite <- nx_field. rewrite cells_app. simpl cells. entailer!.
Qed.