(** * IV976, IV977, the client's side (file RplyCli): what a front part of a
      response is to the client's reader

    A response that is passed on while it comes may stop anywhere.  What can
    the client tell from the octets that it has, and from the close of the
    connection?  By the grammar of RFC 9112 ([Response.Resp]; its argument
    [eof] says that the connection is closed):

    - [until_open]: a response with neither Content-Length nor
      Transfer-Encoding has no end while the connection is open;
    - [until_closed]: after the close, any front part of its content reads as
      a whole response.  So the client cannot tell a response that was cut
      from one that was not;
    - [short_no_end]: no proper front part of a response with a length reads
      as a response, before or after the close.  So here the client can tell.

    No axiom. *)
From Stdlib Require Import NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer HSRHead FwdSer ReqFwdSp HFOctets.
From FvHttp Require DowngradeAgree CurlRespDev.
From IVLife Require Import RespText RplyPlus.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section FRONT.
Variables (m : bytes) (code : nat) (why : bytes) (fs : list field).
Hypotheses (Hc : 200 <= code < 600) (Hw : reason_ok why = true) (Hf : forallb field_ok fs = true) (Hte : field_values s_transfer_encoding fs = [])
  (Ht : tunnel m code = false).

Lemma text_head x : RHead rstrict (resp_text code why fs x) (1, 1) code why fs x.
Proof.
  pose proof Hw as Hw'. unfold reason_ok in Hw'. apply andb_true_iff in Hw' as [Hr Htr]. apply matchb_spec in Hr. apply bytes_eqb_eq in Htr. destruct (st_bytes_ok code ltac:(lia)) as [Hs Hsv].
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (SL_strict rstrict s_HTTP11 (st_bytes code) why Hv Hs Hr) as HSL. rewrite Hsv, Htr in HSL. change (version_of s_HTTP11) with (1, 1) in HSL.
  assert (E : resp_text code why fs x = (s_HTTP11 ++ SP :: st_bytes code ++ SP :: why) ++ CR :: LF :: (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ x)).
  { unfold resp_text. rewrite (flat_map_ext _ _ ser_field_sp_lf fs). repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply RH_intro; [|exact HSL|].
  - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_version Hv)|]. constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_status Hs)|].
    constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_reason Hr)].
  - exact (DowngradeAgree.ser_fields_sp_ok fs None [] true x eq_refl Hf).
Qed.

(** ** Until the connection closes *)
Section UNTIL.
Hypotheses (Hb : no_body m code = false) (Hcl : field_values s_content_length fs = []).
Theorem until_closed b : Response.Resp rstrict true m (resp_text code why fs b) (mkResponse (1, 1) code why fs b []) [] CClose.
Proof. eapply Rs_intro; [apply text_head|reflexivity|apply RB_eof; auto|reflexivity]. Qed.
Theorem until_open rp b v rest c : ~ Response.Resp rp false m (resp_text code why fs b) v rest c.
Proof.
  intros H. inversion H as [x maj minor st rs fs' x1 body tr x' c0 c' Hh Hm Hbd Hco]; subst.
  pose proof (text_head b) as Hh0. rewrite <- (app_nil_r (resp_text code why fs b)) in Hh0. destruct (rhead_prefix_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hh Hh0) as (Ev & Es & _ & _ & Ef). subst st.
  pose proof (fun n => CurlRespDev.nil_sim n _ _ Ef) as Fv.
  inversion Hbd; subst; try congruence.
  match goal with X : _ \/ _ |- _ => destruct X as [X|X]; apply X end; specialize (Fv s_transfer_encoding) as F1; specialize (Fv s_content_length) as F2; tauto.
Qed.
End UNTIL.

(** ** With a length *)
Section LENGTH.
Variable b : bytes.
Hypothesis Hfr : if no_body m code then b = [] else field_values s_content_length fs <> [] /\ cl_ok fs b = true.
Theorem whole_end rp : c_end rp m (resp_text code why fs b) (length (resp_text code why fs b)).
Proof.
  pose proof (text_resp_at m code why fs b Hc Hw Hf Hte Ht Hfr false []) as H. rewrite app_nil_r in H. eexists _, [], _. split; [exact (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _ H)|cbn; lia].
Qed.
Theorem short_no_end rp eof n v rest c : n < length (resp_text code why fs b) -> ~ Response.Resp rp eof m (firstn n (resp_text code why fs b)) v rest c.
Proof.
  intros L H. set (w := resp_text code why fs b) in *.
  assert (H0 : Response.Resp rp false m (firstn n w) v rest c).
  { destruct eof; [|exact H]. inversion H as [x maj minor st rs fs' x1 body tr x' c0 c' Hh Hm Hbd Hco]; subst.
    pose proof (text_head b) as Hh0. fold w in Hh0. rewrite <- (firstn_skipn n w) in Hh0. destruct (rhead_prefix_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hh Hh0) as (Ev & Es & _ & _ & Ef). subst st.
    pose proof (fun n => CurlRespDev.nil_sim n _ _ Ef) as Fv. specialize (Fv s_transfer_encoding) as F1; specialize (Fv s_content_length) as F2.
    eapply Rs_intro; [exact Hh|reflexivity| |exact Hco]. inversion Hbd; subst; try (econstructor; eassumption).
    - exfalso. match goal with X : TeClose _ _ _ |- _ => apply (proj1 X), F1, Hte end.
    - exfalso. rewrite H1 in Hfr. destruct Hfr as (Q & _). apply Q, F2. assumption. }
  apply rsp_octets in H0 as Q. destruct Q as (u & Eu & U).
  assert (E : c_end rp m (firstn n w) (length (firstn n w) - length rest)).
  { exists v, rest, c. split; [exact H0|]. rewrite Eu, length_app. lia. }
  destruct (c_end_more rp _ _ (skipn n w) _ E) as (E1 & L1). rewrite firstn_skipn in E1. pose proof (c_end_one rp _ _ _ _ E1 (whole_end rp)) as E2. fold w in E2. rewrite length_firstn in L1, E2. lia.
Qed.
End LENGTH.
End FRONT.
