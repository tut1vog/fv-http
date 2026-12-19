(** * IC04: [ngx_http_process_connection]: the connection type fv-http computes is the C code's

    - [NgxReq.handle] (fv-http), on a "Connection" line: the connection
      type becomes [ctype_close] when [has_sub "close"] finds "close" in
      the value ignoring case, else [ctype_keep] on "keep-alive", else it
      is unchanged; [NgxReq.ngx_req] closes the connection after the
      request from it;
    - [SpecConnType.conn_type] (fv-nginx, pinned in [bridge/nginx/]):
      fv-nginx's [ConnTypePure.conn_type_pure] shows it is
      [HdrModel.conn_type], which the VST proof
      [Verif_conn.body_ngx_http_process_connection] shows the compiled C
      function computes on the value array.

    [conn_bridge]: on a value without NUL, followed in memory by the NUL
    the caller writes at [value.len] ([ngx_http_process_request_headers]:
    [h->value.data[h->value.len] = '\0']), the two give the same type;
    the constants agree (1 and 2).  [handle_conn_bridge]: the same for the
    whole of fv-http's handler step on such a line.
    [ngx_headers_nonul]: values that fv-http's header-line model
    ([NgxHeaders], VST-bridged by [BridgeHeaders]) delivers never contain
    NUL, so the premise always holds on the request path. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes NgxReq.
From FvHttp Require NgxHeaders.
From FvNgxBridge Require ReqLineStep.
From NginxFV Require SpecConnType.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Module C := NginxFV.SpecConnType.
Notation bz := ReqLineStep.bz.
Notation zs := ReqLineStep.zs.

Lemma bz_inj a b : bz a = bz b -> a = b.
Proof. unfold bz. intros H. apply Nat2Z.inj in H. exact (bnat_inj a b H). Qed.

Lemma eqb_corr c d : byte_eqb c d = (bz c =? bz d)%Z.
Proof.
  apply eq_true_iff_eq. rewrite Z.eqb_eq. unfold byte_eqb. split.
  - intros H. apply Byte.byte_dec_bl in H. subst. reflexivity.
  - intros H. apply bz_inj in H. subst. apply Byte.byte_dec_lb. reflexivity.
Qed.

Lemma lc_corr b : bz (lower_byte b) = C.lc (bz b).
Proof. destruct b; reflexivity. Qed.

Lemma pre_corr s : Forall (fun b => lower_byte b = b) s -> forall u,
  (bytes_eqb (firstn (length s) (lower u)) s && (length s <=? length u)) = C.pre_ci (zs s) (zs u).
Proof.
  induction 1 as [|a s Ha _ IH]; intros u.
  - destruct u; reflexivity.
  - destruct u as [|b u]; [reflexivity|].
    unfold lower, ReqLineStep.zs in *. cbn [length firstn map bytes_eqb C.pre_ci].
    rewrite <- IH. cbn [Nat.leb]. rewrite eqb_corr, lc_corr.
    replace (C.lc (bz a)) with (bz a) by (rewrite <- lc_corr, Ha; reflexivity).
    rewrite Z.eqb_sym. rewrite andb_assoc. reflexivity.
Qed.

Lemma has_corr s : s <> [] -> Forall (fun b => lower_byte b = b) s -> forall u,
  has_sub s u = C.has_ci (zs s) (zs u).
Proof.
  intros Ne Hs. induction u as [|b u IH].
  - destruct s; [congruence|reflexivity].
  - cbn [has_sub]. rewrite IH. rewrite (pre_corr s Hs (b :: u)). reflexivity.
Qed.

Lemma cstr_nonul v rest : ~ In x00 v -> C.cstr (zs v ++ 0%Z :: rest) = zs v.
Proof.
  induction v as [|b v IH]; intros N; [reflexivity|].
  unfold ReqLineStep.zs. cbn [map app C.cstr]. fold (zs v).
  replace (bz b =? 0)%Z with false.
  - rewrite IH; [reflexivity|]. intros H. exact (N (or_intror H)).
  - symmetry. apply Z.eqb_neq. intros E. apply N. left. symmetry. apply bz_inj. rewrite E. reflexivity.
Qed.

Lemma close_eq : zs (s2b "close") = C.s_close. Proof. reflexivity. Qed.
Lemma keep_eq : zs (s2b "keep-alive") = C.s_keep_alive. Proof. reflexivity. Qed.

(** IC04: the connection type. *)
Theorem conn_bridge v rest n : ~ In x00 v ->
  (if has_sub (s2b "close") v then ctype_close else if has_sub (s2b "keep-alive") v then ctype_keep else n) =
  match C.conn_type (zs v ++ 0%Z :: rest) with Some k => Z.to_nat k | None => n end.
Proof.
  intros N. unfold C.conn_type. rewrite (cstr_nonul v rest N).
  rewrite (has_corr (s2b "close") ltac:(discriminate) ltac:(repeat constructor) v), close_eq.
  rewrite (has_corr (s2b "keep-alive") ltac:(discriminate) ltac:(repeat constructor) v), keep_eq.
  destruct (C.has_ci C.s_close (zs v)); [reflexivity|].
  destruct (C.has_ci C.s_keep_alive (zs v)); reflexivity.
Qed.

(** IC04: fv-http's handler step on a Connection line. *)

Theorem handle_conn_bridge s (f : bytes * bytes) rest : lower (fst f) = s2b "connection" -> ~ In x00 (snd f) ->
  handle s f = Some (mkNix (n_host s) (n_cl s) (n_te s)
                       (match C.conn_type (zs (snd f) ++ 0%Z :: rest) with Some k => Z.to_nat k | None => n_ctype s end)
                       (n_seen s)).
Proof.
  intros H N. unfold handle. rewrite H.
  change (bytes_eqb (s2b "connection") (s2b "host")) with false.
  change (existsb (bytes_eqb (s2b "connection")) unique_names) with false.
  change (bytes_eqb (s2b "connection") (s2b "connection")) with true. cbv beta iota.
  rewrite (conn_bridge (snd f) rest (n_ctype s) N). reflexivity.
Qed.

(** ** No NUL in a header value on the request path *)

Module H := FvHttp.NgxHeaders.

Definition nonul (st : H.hst) : Prop :=
  match st with
  | H.HValue _ _ v | H.HSpAfter _ _ v _ | H.HAlmost _ _ v => ~ In x00 v
  | _ => True
  end.

Lemma nonul_cons ch v : byte_eqb ch x00 = false -> ~ In x00 v -> ~ In x00 (ch :: v).
Proof.
  intros E N [H|H]; [|exact (N H)]. subst ch. discriminate E.
Qed.

Lemma nonul_sp k v : ~ In x00 v -> ~ In x00 (repeat SP k ++ v).
Proof.
  intros N H. apply in_app_or in H as [H|H]; [|exact (N H)].
  apply repeat_spec in H. discriminate H.
Qed.

Lemma hstep_nonul st ch : nonul st ->
  match H.hstep st ch with H.HNext st' => nonul st' | H.HLine _ _ v => ~ In x00 v | _ => True end.
Proof.
  destruct st; cbn [nonul H.hstep]; intros N;
    repeat match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
    cbn [nonul]; auto;
    try (apply nonul_cons; [assumption|first [exact N|apply nonul_sp; exact N|intros []]]).
Qed.

Lemma hrun_nonul f : forall st x fs r, nonul st -> H.hrun f st x = H.HDone fs r ->
  Forall (fun p => ~ In x00 (snd p)) fs.
Proof.
  induction f as [|f IH]; intros st x fs r N E; [discriminate E|].
  destruct x as [|ch x]; [discriminate E|]. cbn [H.hrun] in E.
  pose proof (hstep_nonul st ch N) as S.
  destruct (H.hstep st ch) as [st'|n inv v| |]; [exact (IH st' x fs r S E)| | |discriminate E].
  - unfold H.emit in E. destruct inv; [exact (IH H.HStart x fs r I E)|].
    destruct (H.hrun f H.HStart x) as [fs0 r0| |] eqn:E0; try discriminate E.
    injection E as <- <-. constructor.
    + cbn [snd]. intros Hi. apply S. apply in_rev. exact Hi.
    + exact (IH H.HStart x fs0 r0 I E0).
  - injection E as <- <-. constructor.
Qed.

(** IC04: the premise of [conn_bridge] holds on every value the request
    path delivers. *)
Theorem ngx_headers_nonul x fs r : H.ngx_headers x = H.HDone fs r -> Forall (fun p => ~ In x00 (snd p)) fs.
Proof. apply hrun_nonul. exact I. Qed.

(** ** The handler chain with the C connection type *)

(** [handle] with the Connection branch replaced by the C model: the
    value array the C handler sees is the value and the NUL the caller
    wrote after it. *)
Definition c_handle (s : nix) (f : bytes * bytes) : option nix :=
  if bytes_eqb (lower (fst f)) (s2b "connection") then
    Some (mkNix (n_host s) (n_cl s) (n_te s)
                (match C.conn_type (zs (snd f) ++ [0%Z]) with Some k => Z.to_nat k | None => n_ctype s end)
                (n_seen s))
  else handle s f.

Fixpoint c_handle_all (s : nix) (fs : list (bytes * bytes)) : option nix :=
  match fs with
  | [] => Some s
  | f :: fs' => match c_handle s f with Some s' => c_handle_all s' fs' | None => None end
  end.

Lemma bytes_eqb_eq u v : bytes_eqb u v = true -> u = v.
Proof.
  revert v. induction u as [|a u IH]; intros [|b v] H; try discriminate; [reflexivity|].
  cbn [bytes_eqb] in H. apply andb_true_iff in H as [H1 H2].
  apply Byte.byte_dec_bl in H1. subst. rewrite (IH v H2). reflexivity.
Qed.

Lemma c_handle_eq s (f : bytes * bytes) : ~ In x00 (snd f) -> c_handle s f = handle s f.
Proof.
  intros N. unfold c_handle. destruct (bytes_eqb (lower (fst f)) (s2b "connection")) eqn:E; [|reflexivity].
  symmetry. exact (handle_conn_bridge s f [] (bytes_eqb_eq _ _ E) N).
Qed.

(** IC04: on the values the request path delivers, the chain with the C
    connection type is fv-http's. *)
Theorem c_handle_all_eq fs : Forall (fun p => ~ In x00 (snd p)) fs -> forall s, c_handle_all s fs = handle_all s fs.
Proof.
  induction 1 as [|f fs Hf _ IH]; intros s; [reflexivity|].
  cbn [c_handle_all handle_all]. rewrite (c_handle_eq s f Hf).
  destruct (handle s f); [apply IH|reflexivity].
Qed.
