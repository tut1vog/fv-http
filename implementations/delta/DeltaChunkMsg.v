(** * IV1054, second part (file DeltaChunkMsg): a chunked request that HAProxy passes on
      while it comes: one end for the whole message, and none before it

    DeltaChunkOut is about the body.  Here the header section stands in front
    of it: [Headed H m t fs], octets that are a header section with these
    lines, whatever follows, and that say the body is chunked and give no
    length.  What HAProxy has written of the message is [H] and the output of
    a run of [crun].

    - [req_whole]: at [XDone] it is one request, with the content passed on;
    - [no_req_before]: before that, no front part of it, however far the head
      or a chunk has come, is a whole request for any reader that follows the
      grammar in any of the profiles;
    - [req_one_end]: at [XDone], what such a reader takes for the request ends
      there and nowhere else.

    That the head HAProxy writes is so is not shown here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HSSend HFOctets SpRun.
From IVDelta Require Import DeltaChunkOut.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Record Headed (H m u : bytes) (fs : list field) : Prop := mkHeaded {
  hd_reads : forall z, Head strict (H ++ z) (m, u, (1, 1)) fs z;
  hd_target : target_ok strict m u = true; hd_host : host_ok 1 fs = true; hd_conn : conn_noctl fs = true;
  hd_meth : m <> s_CONNECT;
  hd_te : field_values s_transfer_encoding fs = [s_chunked]; hd_cl : field_values s_content_length fs = [] }.
Section MSG.
Variables (H m u : bytes) (fs : list field).
Hypothesis A : Headed H m u fs.
Theorem req_whole o d t : crun XSize o d t XDone -> ReqOctets strict (H ++ o) (mkRequest m u (1, 1) fs d (map trimf t)) true.
Proof.
  intros R. split.
  { intros E. apply app_eq_nil in E as (_ & ->). pose proof (out_whole _ _ _ [] R) as C. apply chunked_cut in C as (v & E & Nv & _). destruct v; [exact (Nv eq_refl)|discriminate E]. }
  intros z. rewrite <- app_assoc. eapply R_intro with (forced := false); [exact (hd_reads _ _ _ _ A _)|reflexivity|exact (hd_target _ _ _ _ A)|exact (hd_host _ _ _ _ A)|exact (hd_conn _ _ _ _ A)| |discriminate].
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; destruct (hd_meth _ _ _ _ A E)|]. pose proof (B_chunked strict 1 fs) as B. rewrite (hd_te _ _ _ _ A), (hd_cl _ _ _ _ A) in B.
  assert (T : Forall (matches transfer_coding) (list_elems [s_chunked])) by (change (list_elems [s_chunked]) with [s_chunked]; constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]).
  apply (B (o ++ z) d (map trimf t) z); try exact T; try exact (out_whole _ _ _ z R); first [reflexivity|discriminate|intros X; exfalso; first [exact (X eq_refl)|discriminate X]].
Qed.
Theorem no_req_before p o d t s v w q c : crun XSize o d t s -> s <> XDone -> H ++ o = v ++ w -> ~ ReqOctets p v q c.
Proof.
  intros R N E V. destruct (out_on s (live_run _ _ _ _ _ R ltac:(discriminate)) N) as (o' & d' & No & R').
  pose proof (req_whole _ _ _ (crun_app _ _ _ _ _ R _ _ _ _ R')) as W. rewrite app_assoc, E, <- app_assoc in W.
  pose proof (req_not_early _ _ _ _ _ _ _ _ V W) as X. apply app_eq_nil in X as (_ & X). exact (No X).
Qed.
Theorem req_one_end p o d t z q z' c : crun XSize o d t XDone -> Req p ((H ++ o) ++ z) q z' c -> z' = z /\ req_sim q (mkRequest m u (1, 1) fs d (map trimf t)).
Proof. intros R Q. exact (req_one_cut _ _ _ _ _ _ _ _ _ Q (proj2 (req_whole _ _ _ R) z)). Qed.
End MSG.
