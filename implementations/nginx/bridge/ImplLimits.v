(** * IC07: implementation limits are rejections and closes

    nginx's limits are not in the decision [ImplDecide.c_req]: the
    header buffers ([client_header_buffer_size],
    [large_client_header_buffers]: 414 for the request line, 494 for a
    header line), [max_headers] (494), [client_max_body_size] (413), the
    timeouts ([client_header_timeout], [client_body_timeout]: 408),
    [keepalive_requests] and [keepalive_timeout].  Each one only makes
    nginx refuse a request it would otherwise accept, or close the
    connection earlier; none makes it accept something else.  The fv-nginx
    contracts say so for the request side ([PrhProps.P_max_headers],
    [P_too_large], [P_timeout]; [Verif_process_line_props.P_too_long],
    [P_timeout]).

    This file states that shape and proves what it gives:

    - [limits], [within]: the body-size and header-count limits of a
      request; [over]: the buffer limit on the bytes nginx holds without a
      complete request.  The values are parameters.
    - [LStep]: [ImplRaw]'s steps, except that a request is committed only
      if it is [within] the limits; and when [over] fires (or a timeout,
      any time), nginx closes.
    - [lstep_raw], [lreach_raw]: every such step is an [ImplRaw] step
      (the close is [RClose]), so every reachable state is.
    - [lim_impl_raw_secure]: [ImplRaw.impl_raw_secure] holds for nginx
      with limits, for any values of the limits.
    - [lim_within]: and every request it forwarded is within them.

    What this does not cover: a limit that changes what is accepted (none
    is known on this path; the chunk-size cap is in the model,
    [ImplDecide.lim]) and the response side ([proxy_buffer_size],
    [proxy_read_timeout]), where the reader is the parameter [xr]. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  NgxPolicy InstH1 SpFull.
From FvNgxBridge Require ImplDecide ImplConn ImplScope ImplTarget ImplTiles ImplRaw.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

Record limits := Lim { l_body : nat; l_nhdr : nat; l_buf : nat }.

(** [client_max_body_size] and [max_headers] on a committed request. *)
Definition within (L : limits) (q : D.creq) : bool :=
  (length (D.c_body q) <=? l_body L) && (length (D.c_fs q) <=? l_nhdr L).

(** The header buffers: more unparsed bytes than they hold. *)
Definition over (L : limits) (n : I.nst) : bool := l_buf L <? length (I.cbuf n).

Definition close (c : R.rst) : R.rst :=
  let n := R.rn c in
  R.RS (R.rkk c) (I.Nn (I.n_in n) (I.n_pos n) (I.n_reqs n) true (I.n_fq n) (I.n_out n)) (R.ru c).

Section Lim.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (mr2 : mreader request byte) (L : limits).

  Inductive LStep : R.rst -> R.rst -> Prop :=
  | LPass c c' : R.RStep early hostv mr2 c c' ->
      (forall nw, I.n_reqs (R.rn c') = I.n_reqs (R.rn c) ++ nw -> Forall (fun q => within L q = true) nw) ->
      LStep c c'
  | LOver c : over L (R.rn c) = true -> LStep c (close c)
  | LTimeout c : LStep c (close c).

  Inductive LReach : R.rst -> Prop :=
  | LR0 : LReach R.rinit
  | LR1 c c' : LReach c -> LStep c c' -> LReach c'.

  Lemma close_raw c : R.RStep early hostv mr2 c (close c).
  Proof. destruct c as [k n u]. apply R.RClose. Qed.

  Theorem lstep_raw c c' : LStep c c' -> R.RStep early hostv mr2 c c'.
  Proof. intros [c0 c0' S _|c0 _|c0]; [exact S|apply close_raw|apply close_raw]. Qed.

  Theorem lreach_raw c : LReach c -> R.RReach early hostv mr2 c.
  Proof.
    induction 1 as [|c c' _ IH S]; [apply R.RRInit|].
    exact (R.RRStep early hostv mr2 c c' IH (lstep_raw c c' S)).
  Qed.

  Lemma rstep_reqs c c' : R.RStep early hostv mr2 c c' -> exists nw, I.n_reqs (R.rn c') = I.n_reqs (R.rn c) ++ nw.
  Proof. destruct 1; cbn [R.rn I.n_reqs]; eauto using app_nil_r; exists []; rewrite app_nil_r; reflexivity. Qed.

  (** IC07: every request nginx forwarded is within the limits. *)
  Theorem lim_within c : LReach c -> Forall (fun q => within L q = true) (I.n_reqs (R.rn c)).
  Proof.
    induction 1 as [|c c' _ IH St]; [constructor|].
    destruct St as [c0 c0' S W|c0 _|c0].
    - destruct (rstep_reqs c0 c0' S) as (nw & E). rewrite E. apply Forall_app. split; [exact IH|exact (W nw E)].
    - exact IH.
    - exact IH.
  Qed.
End Lim.

(** IC07: the implementation-level result holds for nginx with limits,
    whatever their values. *)
Theorem lim_impl_raw_secure (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (q : Profile)
  (L : limits) c :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  LReach early hostv (spec_full_mr q) L c ->
  (Z.of_nat (length (R.r_wire (R.rkk c))) < 10 ^ 64)%Z ->
  (forall r, In r (I.n_reqs (R.rn c)) -> R.RawScope r = true) ->
  let ws := map (fun r => I.fw hostv part (T.fwq r)) (I.n_reqs (R.rn c)) in
  D.bs (I.n_out (R.rn c)) = flat_map qw_bytes_sp ws /\
  prefix_by req_sim (I.u_got (R.ru c)) (map qw_full ws) /\
  (I.u_bclosed (R.ru c) = false ->
     I.u_pos (R.ru c) = length (flat_map qw_bytes_sp (firstn (length (I.u_got (R.ru c))) ws))) /\
  (forall r, In r (I.n_reqs (R.rn c)) -> NgxPolicy hostv (D.areq (T.fwq r)) (qw_full (I.fw hostv part (T.fwq r)))) /\
  (forall r, In r (I.n_reqs (R.rn c)) -> R.FromWire early (R.r_wire (R.rkk c)) r) /\
  ImplTiles.Tiles early (R.r_wire (R.rkk c)) 0 (I.n_reqs (R.rn c)) (I.n_pos (R.rn c)) /\
  Forall (fun r => within L r = true) (I.n_reqs (R.rn c)).
Proof.
  intros Hc Hp Rc Hb Hs ws.
  pose proof (R.impl_raw_secure early hostv part q c Hc Hp (lreach_raw early hostv (spec_full_mr q) L c Rc) Hb Hs) as H.
  cbv zeta in H. destruct H as (A & B & C & D0 & E & F).
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D0|]. split; [exact E|]. split; [exact F|].
  exact (lim_within early hostv (spec_full_mr q) L c Rc).
Qed.
