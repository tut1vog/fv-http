(** * Response-direction waiting (validation V6): witnesses

    [Response.RAllowed] lets a client wait ([RNeedMore]) only on live
    input ([Response.resp_wait_live] shows the executable layer meets
    this).  Three inputs that used to be allowed to wait:
    - the validation report's example, a complete header section with
      [Content-Length: zz] ([rwait_cl_zz_not_allowed]);
    - a status-line that no completion makes valid, "HTTP/1.1 2x"
      ([rwait_status_not_allowed]: every response profile rejects at once);
    - chunked content whose chunk-size line starts "zz"
      ([rwait_chunk_zz_not_allowed]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Sound Complete Dead Response Ambiguity.
Import ListNotations.

Definition rw_cl_zz : bytes :=
  bytes_of_nats [72;84;84;80;47;49;46;49;32;50;48;48;32;79;75;13;10;
                 67;111;110;116;101;110;116;45;76;101;110;103;116;104;58;32;122;122;13;10;13;10].

Theorem rwait_cl_zz_not_allowed ro : ~ RAllowed ro false s_GET_m rw_cl_zz RNeedMore.
Proof.
  intros (_ & _ & H & _).
  assert (HE : RHeadEnded rw_cl_zz).
  { eexists _, _, _. split; [vm_compute; reflexivity|].
    eapply FE_line; [vm_compute; reflexivity|]. eapply FE_end. vm_compute. reflexivity. }
  destruct (H HE) as (minor & st & rs & fs & x1 & Hh & Hb).
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh (S (length rw_cl_zz))) as (fs' & Eh & Hs); [lia|].
  vm_compute in Eh. injection Eh as <- <- _ <- <-.
  pose proof (field_values_sim s_transfer_encoding _ _ Hs) as Vte.
  pose proof (field_values_sim s_content_length _ _ Hs) as Vcl.
  destruct Hb as [Hb|[Hb|[Hb|[Hb|[f Hf]]]]].
  - vm_compute in Hb. discriminate.
  - vm_compute in Hb. discriminate.
  - apply te_close_b_iff in Hb. rewrite (te_close_b_sim _ _ _ _ Hs) in Hb. vm_compute in Hb. discriminate.
  - destruct Hb as [_ Hb]. rewrite Hb in Vcl. vm_compute in Vcl. discriminate.
  - pose proof (framing_exec_complete _ _ _ _ [] _ Hf Hs) as E. vm_compute in E. discriminate E.
Qed.

Definition rw_status : bytes := bytes_of_nats [72;84;84;80;47;49;46;49;32;50;120].

Theorem rwait_status_not_allowed ro :
  ~ RAllowed ro false s_GET_m rw_status RNeedMore /\
  forall rp eof, spec_resp rp eof s_GET_m rw_status = RReject.
Proof.
  split.
  - intros (_ & _ & _ & H & _). apply H. apply RHD_here; vm_compute; reflexivity.
  - intros rp eof. unfold spec_resp, resp_exec, rhead_exec, pline.
    rewrite (line_of_split _ _ rw_status) by (vm_compute; reflexivity).
    replace (status_dead rw_status) with true by (vm_compute; reflexivity). reflexivity.
Qed.

Definition rw_chunk_zz : bytes :=
  bytes_of_nats [72;84;84;80;47;49;46;49;32;50;48;48;32;79;75;13;10;
                 84;114;97;110;115;102;101;114;45;69;110;99;111;100;105;110;103;58;32;
                 99;104;117;110;107;101;100;13;10;13;10;122;122].

Theorem rwait_chunk_zz_not_allowed ro : ~ RAllowed ro false s_GET_m rw_chunk_zz RNeedMore.
Proof.
  intros (_ & _ & _ & _ & H). apply H.
  destruct (rhead_exec rlenient 100 rw_chunk_zz) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:E;
    [|vm_compute in E; discriminate E..].
  pose proof (rhead_exec_sound _ _ _ _ _ _ _ _ E) as Hh.
  vm_compute in E. injection E as <- <- <- <- <- <-.
  eexists _, _, _, _, _. split; [exact Hh|].
  repeat split; try (vm_compute; reflexivity); [vm_compute; discriminate|].
  apply CD_line; vm_compute; reflexivity.
Qed.
