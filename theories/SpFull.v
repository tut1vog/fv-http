(** * V03 (U4): the full observation on the bytes nginx really writes

    [InstH1.h1_full] is stated for [ReqFwd.qw_bytes], field lines written
    "name:value".  nginx writes "name: value" ([ReqFwdSp.qw_bytes_sp];
    the C code is proved to write exactly these bytes in fv-nginx).
    [ReqFwdSp] lifted the (method, target, content) pair theorems to
    those bytes; this file lifts [CompSpec.Full], on the real byte
    offsets, and its trace version.

    - [spec_full_exact_sp]: on [qw_bytes_sp w ++ y] for [w] in [qw_ok],
      the RFC reader of any profile reads [qw_full w] up to [req_sim] and
      stops at the end of the write ([ReqFwdSp.qser_sp_roundtrip],
      [Main.spec_complete] through [Mono.Req_mono]).
    - [h1_full_sp]: the back end's logical requests on the "name: value"
      carrier are a [Full] prefix of the front end's, with the request
      ends measured on [qw_bytes_sp] ([h1_sent_sp]).
    - [h1_full_sp_trace_safe_close]: the trace system on the
      "name: value" bytes, for profile [p] with its close flag and
      [profile_le p q]: at every reachable state the back end has
      committed a [req_sim] prefix of the full written requests, with the
      boundary invariant on the real byte offsets. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun Prefix ReqFwd ReqFwdSp CompSpec CompStream CompRefine
  CompTrace ProfileRefine CloseExec TraceRefine InstH1 TraceFull.
From FvHttp Require Stream.
Import ListNotations.

Lemma spec_full_exact_sp q :
  faithful_exact byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok (spec_full_mr q).
Proof.
  split.
  - intros v r c E. unfold spec_full_mr in E. rewrite spec_nil in E. discriminate E.
  - intros [hx m t fs fr body] y v r c (Hx & Hok & Hfr) E. unfold spec_full_mr, qw_bytes_sp in E.
    cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    destruct (spec_complete q _ _ _ _
                (Req_mono strict q (profile_le_strict q) _ _ _ _
                   (qser_sp_roundtrip hx m t fs fr body y Hx Hok Hfr))) as (r' & c' & E' & S).
    rewrite E' in E. injection E as <- <- _. split; [apply req_sim_sym; exact S|reflexivity].
Qed.

Lemma spec_full_tr_sp q : faithful_tr qw_bytes_sp qw_full req_sim qw_ok (spec_full_mr q).
Proof.
  destruct (spec_full_exact_sp q) as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Definition h1_sent_sp (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i we => h1_lreq_of conn orgs i (qw_full (fst we)) (snd we)) (ends qw_bytes_sp ws 0).

  Definition h1_read_sp (q : Profile) (fuel : nat) (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at (spec_full_mr q) fuel (qstream_sp ws) 0).

  Theorem h1_full_sp q fuel ws :
    Forall qw_ok ws -> Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read_sp q fuel ws) (h1_sent_sp ws).
  Proof.
    intros Hws. unfold Full, h1_read_sp, h1_sent_sp.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes_sp qw_full req_sim qw_ok _ (spec_full_exact_sp q) ws Hws fuel 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [Hs He]. cbn in Hs, He |- *. split; [exact He|].
    apply req_sim_meaning. exact Hs.
  Qed.
End Hop.

Theorem h1_full_sp_trace_safe_close p q s :
  profile_le p q -> Reach byte qwrite request qw_bytes_sp qw_ok (Stream.spec_mr p) s ->
  Inv byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok s.
Proof.
  intros Hle. apply (profile_trace_safe_compat p q qw_bytes_sp qw_full req_sim qw_ok Hle req_sim_compat).
  - rewrite spec_mr_full. apply spec_full_tr_sp.
  - rewrite spec_mr_full. apply spec_full_stable.
Qed.
