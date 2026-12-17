(** * V04: nginx's forwarding policy, field by field

    An intermediary may legitimately change a request it passes on.  The
    change nginx makes ([Pair.ngx_fwd], [ngx_http_proxy_create_request])
    is stated here as an explicit relation between the request nginx read
    and the request it writes, [NgxPolicy hostv rin rout], with the
    dimensions it may not touch kept apart from the ones it rewrites:

    - not authorised, preserved: method, target, content, and every field
      whose name is not in [Pair.ngx_req_hidden] (same values, same
      order, untrimmed);
    - authorised, as declared: the version becomes HTTP/1.1, Host becomes
      the configured value [hostv], the framing is regenerated (either
      [Transfer-Encoding: chunked] and no Content-Length, or
      Content-Length equal to the length of the content and no
      Transfer-Encoding), the hop-by-hop fields of [ngx_removed] are
      removed, and trailers are dropped.

    - [ngx_fwd_policy]: every write of [ngx_fwd] satisfies [NgxPolicy]
      against the request nginx read, for either framing choice.
    - [ngx_reads_close]: the requests nginx reads and forwards on one
      connection, with its lifecycle (the same recursion as
      [RelayClose.ngx_relay_close]).
    - [ngx_relay_close_policy]: the relay's writes are, position by
      position, [NgxPolicy] images of those reads: the i-th write comes
      from the i-th read (order and origin), and there are exactly as
      many writes as forwarded reads (no request is made up).
    - [ngx_reads_close_mr], [ngx_close_mr_prefix], [ngx_reads_full_mr]:
      the forwarded reads are a prefix of what nginx's closing reader
      [ngx_full_mr_close] takes off the connection, which stops after a
      request it closes on, and so also a prefix of [NgxFull.ngx_full_mr]
      (hop 1).
    - [ngx_relay_close_after_close]: when the first request closes the
      connection ([c] from the parser, or the early-close policy), the
      relay forwards at most that request and reads nothing after it.

    The policy is nginx's documented default ([proxy_set_header Host] set
    to [hostv], [proxy_http_version 1.1], no extra [proxy_set_header]):
    it is a model of the configuration, not derived from nginx's C code
    here; the correspondence of [ngx_fwd] with the C code is the external
    assumption already listed for [Pair] in docs/trusted-base.md. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun FwdSer H1Ser NgxReq ReqFwd Pair
  CompSpec CompStream Middle RelayClose InstH1.
From FvHttp Require NgxFull.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The policy *)

Definition ngx_kept (nm : bytes) : bool := negb (existsb (bytes_eqb nm) ngx_req_hidden).

(** The hidden names nginx does not regenerate. *)
Definition ngx_removed : list bytes :=
  [s_connection; s2b "proxy-connection"; s2b "te"; s2b "keep-alive"; s2b "expect"; s2b "upgrade"].

Definition NgxPolicy (hostv : bytes) (rin rout : request) : Prop :=
  (* not authorised: preserved *)
  req_method rout = req_method rin /\ req_target rout = req_target rin /\ req_body rout = req_body rin /\
  (forall nm, ngx_kept nm = true -> field_values nm (req_fields rout) = field_values nm (req_fields rin)) /\
  (* authorised, as declared *)
  req_version rout = (1, 1) /\
  field_values s_host (req_fields rout) = [hostv] /\
  ((field_values s_transfer_encoding (req_fields rout) = [s_chunked] /\
    field_values s_content_length (req_fields rout) = []) \/
   (field_values s_transfer_encoding (req_fields rout) = [] /\
    field_values s_content_length (req_fields rout) = [dec (length (req_body rin))])) /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields rout) = []) /\
  req_trailers rout = [].

(** ** Field lookup through [drop_names] *)

Lemma drop_names_kept nm ns fs :
  existsb (bytes_eqb nm) ns = false -> field_values nm (drop_names ns fs) = field_values nm fs.
Proof.
  intros H. unfold field_values, drop_names.
  induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [filter fst].
  destruct (existsb (bytes_eqb (lower n)) ns) eqn:E; cbn [negb].
  - destruct (bytes_eqb (lower n) nm) eqn:En; [|exact IH].
    apply bytes_eqb_eq in En. rewrite En in E. congruence.
  - cbn [filter fst]. destruct (bytes_eqb (lower n) nm); cbn [map]; [f_equal|]; exact IH.
Qed.

Lemma kept_neq a nm :
  existsb (bytes_eqb a) ngx_req_hidden = true -> ngx_kept nm = true -> bytes_eqb a nm = false.
Proof.
  intros Ha Hk. destruct (bytes_eqb a nm) eqn:E; [|reflexivity].
  apply bytes_eqb_eq in E. subst. unfold ngx_kept in Hk. rewrite Ha in Hk. discriminate.
Qed.

Lemma lower_host hostv : lower (fst (host_hdr hostv)) = s_host.
Proof. reflexivity. Qed.
Lemma lower_te : lower (fst te_hdr) = s_transfer_encoding.
Proof. reflexivity. Qed.
Lemma lower_cl n : lower (fst (cl_hdr n)) = s_content_length.
Proof. reflexivity. Qed.

Lemma removed_hidden nm : In nm ngx_removed -> existsb (bytes_eqb nm) ngx_req_hidden = true.
Proof. intros H. repeat (destruct H as [<-|H]; [reflexivity|]). destruct H. Qed.

Lemma removed_not nm a :
  In nm ngx_removed -> In a [s_host; s_transfer_encoding; s_content_length] -> bytes_eqb a nm = false.
Proof.
  intros H Ha. repeat (destruct H as [<-|H]; [repeat (destruct Ha as [<-|Ha]; [reflexivity|]); destruct Ha|]). destruct H.
Qed.

(** ** One write *)

Theorem ngx_fwd_policy hostv buffering part m t v fs ch b :
  NgxPolicy hostv (mkRequest m t v fs b []) (qw_full (ngx_fwd hostv buffering part m t fs ch b)).
Proof.
  unfold ngx_fwd, NgxPolicy.
  set (ds := drop_names ngx_req_hidden fs).
  assert (Dh : field_values s_host ds = []) by apply (drop_names_values _ _ _ ngx_hidden_host).
  assert (Dc : field_values s_content_length ds = []) by apply (drop_names_values _ _ _ ngx_hidden_cl).
  assert (Dt : field_values s_transfer_encoding ds = []) by apply (drop_names_values _ _ _ ngx_hidden_te).
  assert (Dk : forall nm, ngx_kept nm = true -> field_values nm ds = field_values nm fs).
  { intros nm Hk. apply drop_names_kept. unfold ngx_kept in Hk. destruct (existsb _ _); [discriminate|reflexivity]. }
  assert (Dr : forall nm, In nm ngx_removed -> field_values nm ds = []).
  { intros nm Hn. apply drop_names_values, removed_hidden, Hn. }
  assert (Kh : forall nm, ngx_kept nm = true -> bytes_eqb s_host nm = false) by (intros; apply kept_neq; [reflexivity|assumption]).
  assert (Kt : forall nm, ngx_kept nm = true -> bytes_eqb s_transfer_encoding nm = false) by (intros; apply kept_neq; [reflexivity|assumption]).
  assert (Kc : forall nm, ngx_kept nm = true -> bytes_eqb s_content_length nm = false) by (intros; apply kept_neq; [reflexivity|assumption]).
  destruct (ch && negb buffering); unfold qw_full; cbn [qw_m qw_t qw_fs qw_fr qw_body qtr req_method req_target
    req_version req_fields req_body req_trailers].
  - repeat split.
    + intros nm Hk. rewrite (fv_cons_other nm (host_hdr hostv)) by (rewrite lower_host; exact (Kh nm Hk)).
      rewrite (fv_cons_other nm te_hdr) by (rewrite lower_te; exact (Kt nm Hk)). exact (Dk nm Hk).
    + rewrite (fv_cons_same s_host (host_hdr hostv)) by (rewrite lower_host; reflexivity).
      rewrite (fv_cons_other s_host te_hdr) by (rewrite lower_te; reflexivity). rewrite Dh. reflexivity.
    + left. split.
      * rewrite (fv_cons_other s_transfer_encoding (host_hdr hostv)) by (rewrite lower_host; reflexivity).
        rewrite (fv_cons_same s_transfer_encoding te_hdr) by (rewrite lower_te; reflexivity). rewrite Dt. reflexivity.
      * rewrite (fv_cons_other s_content_length (host_hdr hostv)) by (rewrite lower_host; reflexivity).
        rewrite (fv_cons_other s_content_length te_hdr) by (rewrite lower_te; reflexivity). exact Dc.
    + intros nm Hn.
      rewrite (fv_cons_other nm (host_hdr hostv)) by (rewrite lower_host; apply removed_not; [exact Hn|left; reflexivity]).
      rewrite (fv_cons_other nm te_hdr) by (rewrite lower_te; apply removed_not; [exact Hn|right; left; reflexivity]).
      exact (Dr nm Hn).
  - repeat split.
    + intros nm Hk. rewrite (fv_cons_other nm (host_hdr hostv)) by (rewrite lower_host; exact (Kh nm Hk)).
      rewrite (fv_cons_other nm (cl_hdr (length b))) by (rewrite lower_cl; exact (Kc nm Hk)). exact (Dk nm Hk).
    + rewrite (fv_cons_same s_host (host_hdr hostv)) by (rewrite lower_host; reflexivity).
      rewrite (fv_cons_other s_host (cl_hdr (length b))) by (rewrite lower_cl; reflexivity). rewrite Dh. reflexivity.
    + right. split.
      * rewrite (fv_cons_other s_transfer_encoding (host_hdr hostv)) by (rewrite lower_host; reflexivity).
        rewrite (fv_cons_other s_transfer_encoding (cl_hdr (length b))) by (rewrite lower_cl; reflexivity). exact Dt.
      * rewrite (fv_cons_other s_content_length (host_hdr hostv)) by (rewrite lower_host; reflexivity).
        rewrite (fv_cons_same s_content_length (cl_hdr (length b))) by (rewrite lower_cl; reflexivity).
        rewrite Dc, cl_hdr_snd. reflexivity.
    + intros nm Hn.
      rewrite (fv_cons_other nm (host_hdr hostv)) by (rewrite lower_host; apply removed_not; [exact Hn|left; reflexivity]).
      rewrite (fv_cons_other nm (cl_hdr (length b))) by (rewrite lower_cl; apply removed_not; [exact Hn|right; right; left; reflexivity]).
      exact (Dr nm Hn).
Qed.

(** ** The relay *)

Fixpoint ngx_reads_close (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (fuel : nat) (x : bytes)
    : list request :=
  match fuel with
  | 0 => []
  | S f =>
      match ngx_req lim x with
      | NAccept m t v fs b r c =>
          if ngx_fwd_ok hostv m t fs
          then mkRequest m t v fs b [] :: (if c || early m t then [] else ngx_reads_close lim early hostv f r)
          else []
      | _ => []
      end
  end.

Theorem ngx_relay_close_policy lim early hostv buffering part fuel : forall x,
  Forall2 (fun rin w => NgxPolicy hostv rin (qw_full w))
    (ngx_reads_close lim early hostv fuel x) (ngx_relay_close lim early hostv buffering part fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [constructor|].
  cbn [ngx_reads_close ngx_relay_close].
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try constructor.
  destruct (ngx_fwd_ok hostv m t fs); [|constructor].
  constructor; [apply ngx_fwd_policy|]. destruct (c || early m t); [constructor|apply IH].
Qed.

(** No request is made up: as many writes as forwarded reads. *)
Corollary ngx_relay_close_count lim early hostv buffering part fuel x :
  length (ngx_relay_close lim early hostv buffering part fuel x) = length (ngx_reads_close lim early hostv fuel x).
Proof. symmetry. exact (Forall2_length (ngx_relay_close_policy lim early hostv buffering part fuel x)). Qed.

(** nginx as a reader of whole requests, with its lifecycle. *)
Definition ngx_full_mr_close (lim : nat) (early : bytes -> bytes -> bool) : mreader request byte := fun x =>
  match ngx_req lim x with
  | NAccept m t v fs b r c => MAcc (mkRequest m t v fs b []) r (c || early m t)
  | NErr => MRej
  | NMore => MMore
  end.

Theorem ngx_reads_close_mr lim early hostv fuel : forall x,
  is_prefix (ngx_reads_close lim early hostv fuel x) (mstream (ngx_full_mr_close lim early) fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [ngx_reads_close mstream]. unfold ngx_full_mr_close at 1.
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try (exists 0; reflexivity).
  destruct (ngx_fwd_ok hostv m t fs); [|exists 0; reflexivity].
  destruct (c || early m t).
  - exists 1. reflexivity.
  - destruct (IH r) as [k Hk]. exists (S k). cbn [firstn]. rewrite Hk. reflexivity.
Qed.

(** The early-close policy only stops the reader sooner. *)
Theorem ngx_close_mr_prefix lim early fuel : forall x,
  is_prefix (mstream (ngx_full_mr_close lim early) fuel x) (mstream (NgxFull.ngx_full_mr lim) fuel x).
Proof.
  induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [mstream]. unfold ngx_full_mr_close at 1, NgxFull.ngx_full_mr at 1.
  destruct (ngx_req lim x) as [m t v fs b r c| |]; try (exists 0; reflexivity).
  destruct c; cbn [orb].
  - exists 1. reflexivity.
  - destruct (early m t).
    + exists 1. reflexivity.
    + destruct (IH r) as [k Hk]. exists (S k). cbn [firstn]. rewrite Hk. reflexivity.
Qed.

Corollary ngx_reads_full_mr lim early hostv fuel x :
  is_prefix (ngx_reads_close lim early hostv fuel x) (mstream (NgxFull.ngx_full_mr lim) fuel x).
Proof. eapply is_prefix_trans; [apply ngx_reads_close_mr|apply ngx_close_mr_prefix]. Qed.

(** After a request the connection closes on, nothing more is read or
    forwarded. *)
Theorem ngx_relay_close_after_close lim early hostv buffering part f x m t v fs b r c :
  ngx_req lim x = NAccept m t v fs b r c -> c || early m t = true ->
  length (ngx_reads_close lim early hostv (S f) x) <= 1 /\
  length (ngx_relay_close lim early hostv buffering part (S f) x) <= 1.
Proof.
  intros E C. cbn [ngx_reads_close ngx_relay_close]. rewrite E, C.
  destruct (ngx_fwd_ok hostv m t fs); cbn; lia.
Qed.
