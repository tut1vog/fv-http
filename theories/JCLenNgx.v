(** * CO-10 (file JCLenNgx): nginx's model agrees with the length-field reader

    [JCLen.len_read] is written without any model of nginx.  Here it is
    compared with nginx's request parser [NgxReq.ngx_req] on the normal
    requests of [JCLen.Normal].

    - [ngx_normal]: nginx's parser accepts every normal request, whatever
      follows it, and returns its method, target, fields and body and the
      bytes after it.  Nothing is assumed about nginx accepting.
    - [len_agrees]: on a stream of normal requests (that nginx answers
      without closing early), the reader and nginx's model have the same
      record.
    - [len_t1]: T1's verdicts on the reader are the verdicts on nginx's
      model, for every writer whose bytes are such a stream, however the
      writer divides them.
    - [normal_safe]: if the writer divides them where the requests end,
      neither target is violated; [split_end]: a writer that does not,
      where both readers violate [QEnd].
    - [len_spec]: the RFC relation [Spec.Req], under any profile of
      [NgxReq.ngx_agree_profile], also ends a normal request where the
      reader does.
    - [len_not_faithful], [len_no_chunked]: outside the class the reader
      and nginx differ, so the restriction to the class is needed.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes JDDomain JDProfile JCLocal JCComp JCReady JCNgx JCIndep.
From FvHttp Require Abnf Grammar Spec Deviation CompStream NgxReqLine NgxHeaders NgxChunked NgxReq NgxNgx.
From FvHttp Require Import JCLen.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The request line *)
Lemma nb_upper b : upper b = true -> NgxReqLine.method_char b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma nb_visible b : visible b = true -> NgxReqLine.uri_byte b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H|reflexivity]. Qed.
Lemma nb_nchar b : nchar b = true -> Deviation.name_byte b = true /\ Deviation.alnum_dash b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H|split; reflexivity]. Qed.
Lemma nb_vchar b : vchar b = true -> NgxHeaders.vbyte b.
Proof. destruct b; vm_compute; intros H; first [discriminate H|repeat split; discriminate]. Qed.
Lemma nb_dig b : dig b = NgxReqLine.is_digit b.
Proof. reflexivity. Qed.

Lemma ngx_rl_eol q e x : Normal q -> (e = [CR; LF] \/ e = [LF]) ->
  NgxReqLine.ngx_reqline (q_rl q ++ e ++ x) = NgxReqLine.LDone (q_m q, q_t q, (1, 1)) x.
Proof.
  intros H He. destruct (n_method q H) as (N & Hm & Nc & _). destruct (n_target q H) as (u & Et & Hu).
  unfold NgxReqLine.ngx_reqline. apply NgxReqLine.ngx_reqline_complete; [|lia].
  exists [], (q_rl q), e. split; [reflexivity|split; [constructor|split; [|exact He]]].
  unfold q_rl. change (str "HTTP/1.1") with (NgxReqLine.http_1_dot ++ [Byte.x31] ++ []).
  change (1, 1) with (1, decimal_value [Byte.x31]). apply (NgxReqLine.NL_ver _ _ _ true).
  - exact N.
  - eapply Forall_impl; [|exact Hm]. exact nb_upper.
  - discriminate.
  - repeat constructor.
  - destruct (NgxReqLine.is_connect (rev (q_m q))) eqn:C.
    + exfalso. apply Nc. unfold NgxReqLine.is_connect in C. apply bytes_eqb_eq in C.
      apply (f_equal (@rev byte)) in C. rewrite rev_involutive in C. exact C.
    + rewrite Et. constructor. eapply Forall_impl; [|exact Hu]. exact nb_visible.
  - discriminate.
  - repeat constructor.
  - discriminate.
  - repeat constructor.
  - vm_compute. lia.
  - constructor.
Qed.

Lemma ngx_rl_normal q x : Normal q -> NgxReqLine.ngx_reqline (q_rl q ++ crlf ++ x) = NgxReqLine.LDone (q_m q, q_t q, (1, 1)) x.
Proof. intros H. apply ngx_rl_eol; [exact H|left; reflexivity]. Qed.

(** ** The fields *)
Lemma sp_trim_tidy v : visible (hd x61 v) = true -> visible (last v x61) = true -> Deviation.sp_trim (SP :: v) = v.
Proof.
  assert (B : forall b, visible b = true -> byte_eqb b SP = false).
  { intros b H. apply bf_visible, orb_false_iff in H. exact (proj1 H). }
  assert (F : forall u, visible (hd x61 u) = true -> Deviation.ltrim_sp u = u).
  { intros [|b u] H; [reflexivity|]. cbn in H |- *. rewrite (B b H). reflexivity. }
  intros H1 H2. unfold Deviation.sp_trim. change (Deviation.ltrim_sp (SP :: v)) with (Deviation.ltrim_sp v).
  rewrite (F v H1). destruct v as [|b v]; [reflexivity|]. rewrite F; [apply rev_involutive|].
  destruct (exists_last (l := b :: v) ltac:(discriminate)) as (w & e & E). rewrite E in H2 |- *.
  rewrite last_last in H2. rewrite rev_app_distr. exact H2.
Qed.

Lemma ngx_fields_normal : forall fs x f, FieldsOk fs -> length (f_lines fs ++ crlf ++ x) < f ->
  NgxHeaders.hrun f NgxHeaders.HStart (f_lines fs ++ crlf ++ x) = NgxHeaders.HDone fs x.
Proof.
  induction fs as [|[n v] fs IH]; intros x f (Hn & Hv) L.
  - destruct f as [|[|f]]; cbn in L; try lia. reflexivity.
  - inversion Hn as [|? ? (N & Hn1) Hn']; subst. inversion Hv as [|? ? (Hv1 & Hh & Hl) Hv']; subst. cbn [fst snd] in *.
    assert (E : f_lines ((n, v) :: fs) ++ crlf ++ x = n ++ COLON :: (SP :: v) ++ repeat CR 1 ++ LF :: f_lines fs ++ crlf ++ x).
    { unfold f_lines. cbn [map concat]. unfold f_line, crlf. cbn [fst snd]. rewrite <- !app_assoc. reflexivity. }
    rewrite E in L |- *.
    destruct (NgxHeaders.line_fwd n (SP :: v) 1 (f_lines fs ++ crlf ++ x) f) as (f' & L' & ->).
    + exact N.
    + eapply Forall_impl; [|exact Hn1]. intros b Hb. apply (nb_nchar b Hb).
    + constructor; [repeat split; discriminate|]. eapply Forall_impl; [|exact Hv1]. exact nb_vchar.
    + exact L.
    + rewrite (sp_trim_tidy v Hh Hl).
      rewrite (NgxHeaders.emit_done _ n v f' _ fs x (IH x f' (conj Hn' Hv') L')).
      replace (forallb Deviation.alnum_dash n) with true; [reflexivity|].
      symmetry. apply forallb_forall. intros b Hb. apply (nb_nchar b). exact (proj1 (Forall_forall _ _) Hn1 b Hb).
Qed.

(** ** The host *)
Lemma nb_host b : nchar b = true ->
  byte_eqb b x5b = false /\ byte_eqb b x3a = false /\ byte_eqb b x2e = false /\ NgxReq.host_char b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H|repeat split; reflexivity]. Qed.

Lemma vh_label l : All nchar l -> forall i dot hl r,
  NgxReq.vh_run NgxReq.VHost i dot hl (l ++ r) = NgxReq.vh_run NgxReq.VHost (i + length l) dot hl r.
Proof.
  induction 1 as [|b l Hb _ IH]; intros i dot hl r; [cbn; rewrite Nat.add_0_r; reflexivity|].
  destruct (nb_host b Hb) as (_ & E2 & E3 & E4). cbn [app NgxReq.vh_run]. rewrite E2, E3, E4, IH. cbn [length]. f_equal. lia.
Qed.

Lemma vh_labels ls : Forall (fun l => l <> [] /\ All nchar l) ls -> forall i dot r,
  (forall d, dot = Some d -> S d <> i) -> exists dot',
  NgxReq.vh_run NgxReq.VHost i dot None (concat (map (fun l => x2e :: l) ls) ++ r) =
  NgxReq.vh_run NgxReq.VHost (i + length (concat (map (fun l => x2e :: l) ls))) dot' None r /\
  (forall d, dot' = Some d -> S d <> i + length (concat (map (fun l => x2e :: l) ls))).
Proof.
  induction 1 as [|l ls (N & Hl) _ IH]; intros i dot r D.
  - exists dot. cbn. rewrite Nat.add_0_r. split; [reflexivity|exact D].
  - assert (P : 0 < length l) by (destruct l; [contradiction N; reflexivity|cbn; lia]).
    destruct (IH (S i + length l) (Some i) r) as (dot' & E & D'); [intros d X; injection X as <-; lia|].
    exists dot'. cbn [map concat]. rewrite <- app_assoc. cbn [app NgxReq.vh_run].
    change (byte_eqb x2e x3a) with false. change (byte_eqb x2e x2e) with true. cbv iota.
    replace (match dot with Some d => negb (S d =? i) | None => true end) with true.
    2:{ destruct dot as [d|]; [|reflexivity]. symmetry. apply negb_true_iff, Nat.eqb_neq, D. reflexivity. }
    rewrite (vh_label l Hl), E. cbn [length]. rewrite length_app.
    replace (S i + length l + length (concat (map (fun l => x2e :: l) ls))) with
      (i + S (length l + length (concat (map (fun l => x2e :: l) ls)))) in * by lia.
    split; [reflexivity|exact D'].
Qed.

Lemma vh_port ds : All dig ds -> forall p i dot hl, S p * 10 ^ length ds <= 10 ^ 4 ->
  exists p', NgxReq.vh_run (NgxReq.VPort p) i dot hl ds = Some (NgxReq.VPort p', dot, hl).
Proof.
  induction 1 as [|b ds Hb _ IH]; intros p i dot hl L; [exists p; reflexivity|].
  cbn [NgxReq.vh_run]. rewrite <- nb_dig, Hb. cbv zeta.
  assert (Z : 1 <= 10 ^ length ds) by (apply Nat.neq_0_lt_0, Nat.pow_nonzero; lia).
  cbn [length] in L. rewrite Nat.pow_succ_r' in L. change (10 ^ 4) with (10 * 1000) in L.
  assert (B : p <= 999) by nia.
  replace (6553 <=? p) with false.
  2:{ symmetry. apply Nat.leb_gt. apply (Nat.le_lt_trans _ _ _ B). apply Nat.ltb_lt. vm_compute. reflexivity. }
  cbn [andb].
  apply IH. unfold dig in Hb. apply andb_true_iff in Hb as [H1 H2]. apply Nat.leb_le in H1, H2.
  assert (D : S (p * 10 + (bnat b - 48)) <= S p * 10) by lia.
  apply (Nat.le_trans _ _ _ (Nat.mul_le_mono_r _ _ _ D)). change (10 ^ 4) with (10 * 1000). lia.
Qed.

Lemma host_ok v : HostOk v -> NgxReq.validate_host v = true.
Proof.
  intros (l & ls & po & -> & Hls & Hpo). inversion Hls as [|? ? (N & Hl) Hls']; subst.
  unfold NgxReq.validate_host.
  assert (P : 0 < length l) by (destruct l; [contradiction N; reflexivity|cbn; lia]).
  assert (E0 : forall r, NgxReq.vh_run NgxReq.VStart 0 None None (l ++ r) = NgxReq.vh_run NgxReq.VHost (length l) None None r).
  { intros r. destruct l as [|b l']; [cbn in P; lia|]. inversion Hl as [|? ? Hb Hl']; subst.
    destruct (nb_host b Hb) as (E1 & E2 & E3 & E4). cbn [app NgxReq.vh_run]. rewrite E1, E2, E3, E4.
    exact (vh_label l' Hl' 1 None None r). }
  rewrite E0. destruct (vh_labels ls Hls' (length l) None po) as (dot & E & D); [discriminate|]. rewrite E.
  rewrite !length_app. set (L := length l + length (concat (map (fun l => x2e :: l) ls))) in *.
  assert (LP : 0 < L) by (unfold L; lia).
  assert (Fin : negb ((match dot with Some d => if S d =? L then L - 1 else L | None => L end) =? 0) = true).
  { apply negb_true_iff, Nat.eqb_neq. destruct dot as [d|]; [|lia]. rewrite (proj2 (Nat.eqb_neq _ _) (D d eq_refl)). lia. }
  destruct Hpo as [->|(ds & -> & Hd & Ld)].
  - cbn [NgxReq.vh_run length]. replace (length l + (length (concat (map (fun l => x2e :: l) ls)) + 0)) with L by (unfold L; lia). exact Fin.
  - cbn [NgxReq.vh_run]. change (byte_eqb x3a x3a) with true. cbv iota.
    destruct (vh_port ds Hd 0 (S L) dot (Some L)) as (p' & ->); [|exact Fin].
    assert (Q : 10 ^ length ds <= 10 ^ 4) by (apply Nat.pow_le_mono_r; lia). rewrite Nat.mul_1_l. exact Q.
Qed.

(** ** The length *)
Definition dstep (a : nat) (b : byte) : nat := a * 10 + (bnat b - 48).

Lemma fold_ge u : forall a, a <= fold_left dstep u a.
Proof. induction u as [|b u IH]; intros a; [apply le_n|]. cbn [fold_left]. etransitivity; [|apply IH]. unfold dstep. lia. Qed.

Lemma atoof_go_ok u : All dig u -> forall acc,
  (N.of_nat (fold_left dstep u (N.to_nat acc)) <= NgxReq.max_off)%N ->
  NgxReq.atoof_go acc u = Some (N.of_nat (fold_left dstep u (N.to_nat acc))).
Proof.
  induction 1 as [|b u Hb _ IH]; intros acc L; [cbn; rewrite N2Nat.id; reflexivity|].
  cbn [NgxReq.atoof_go fold_left] in *. rewrite <- nb_dig, Hb. cbn [negb]. cbv zeta.
  assert (E : dstep (N.to_nat acc) b = N.to_nat (acc * 10 + N.of_nat (bnat b - 48))) by (unfold dstep; lia).
  rewrite E in L |- *. pose proof (fold_ge u (N.to_nat (acc * 10 + N.of_nat (bnat b - 48)))) as G.
  replace (NgxReq.max_off <? acc * 10 + N.of_nat (bnat b - 48))%N with false by (symmetry; apply N.ltb_ge; lia).
  apply IH. exact L.
Qed.

Lemma atoof_ok v n : v <> [] -> All dig v -> decimal_value v = n -> (N.of_nat n < 2 ^ 63)%N -> NgxReq.atoof v = Some (N.of_nat n).
Proof.
  intros N D <- L. unfold NgxReq.atoof. destruct v as [|b v]; [contradiction N; reflexivity|].
  apply (atoof_go_ok _ D 0%N). change (N.of_nat (decimal_value (b :: v)) <= NgxReq.max_off)%N.
  unfold NgxReq.max_off. change (2 ^ 63)%N with 9223372036854775808%N in L. lia.
Qed.

(** ** The header handlers *)
Definition ctype_of (d : nat) (vs : list bytes) : nat :=
  match vs with
  | [] => d
  | v :: _ => if NgxReq.has_sub (NgxReq.s2b "close") v then NgxReq.ctype_close
              else if NgxReq.has_sub (NgxReq.s2b "keep-alive") v then NgxReq.ctype_keep else d
  end.
Definition last_of (d : option bytes) (vs : list bytes) : option bytes := match vs with [] => d | v :: _ => Some v end.

Lemma fvals_cons k f fs : fvals k (f :: fs) = if bytes_eqb (lower (fst f)) k then snd f :: fvals k fs else fvals k fs.
Proof. unfold fvals. cbn [filter]. unfold named at 1. destruct (bytes_eqb (lower (fst f)) k); reflexivity. Qed.

Lemma beqb_refl u : bytes_eqb u u = true.
Proof. apply bytes_eqb_eq. reflexivity. Qed.

Lemma unique_single k : existsb (bytes_eqb k) NgxReq.unique_names = true -> In k singles.
Proof.
  intros H. apply existsb_exists in H as (x & I & E). apply bytes_eqb_eq in E. subst x.
  cbn in I. unfold singles. cbn. tauto.
Qed.

Lemma handle_all_normal : forall fs s,
  (forall k, In k singles -> length (fvals k fs) <= 1) ->
  (forall k, In k singles -> NgxReq.seen k s = true -> fvals k fs = []) ->
  Forall (fun v => NgxReq.validate_host v = true) (fvals (str "host") fs) ->
  exists s', NgxReq.handle_all s fs = Some s' /\
    NgxReq.n_host s' = last_of (NgxReq.n_host s) (fvals (str "host") fs) /\
    NgxReq.n_cl s' = last_of (NgxReq.n_cl s) (fvals (str "content-length") fs) /\
    NgxReq.n_te s' = last_of (NgxReq.n_te s) (fvals (str "transfer-encoding") fs) /\
    NgxReq.n_ctype s' = ctype_of (NgxReq.n_ctype s) (fvals (str "connection") fs).
Proof.
  induction fs as [|f fs IH]; intros s S1 S2 Hh; [exists s; repeat split; reflexivity|].
  set (n := lower (fst f)).
  assert (S1' : forall k, In k singles -> length (fvals k fs) <= 1).
  { intros k I. specialize (S1 k I). rewrite fvals_cons in S1. destruct (bytes_eqb _ k); cbn in S1; lia. }
  assert (Once : In n singles -> fvals n fs = []).
  { intros I. specialize (S1 n I). rewrite fvals_cons in S1. fold n in S1. rewrite beqb_refl in S1. cbn in S1.
    destruct (fvals n fs); [reflexivity|cbn in S1; lia]. }
  assert (New : In n singles -> NgxReq.seen n s = false).
  { intros I. destruct (NgxReq.seen n s) eqn:E; [|reflexivity]. specialize (S2 n I E). rewrite fvals_cons in S2.
    fold n in S2. rewrite beqb_refl in S2. discriminate S2. }
  assert (Old : forall k, In k singles -> NgxReq.seen k s = true -> fvals k fs = []).
  { intros k I E. specialize (S2 k I E). rewrite fvals_cons in S2. destruct (bytes_eqb _ k); [discriminate S2|exact S2]. }
  assert (Add : In n singles -> forall k, In k singles -> existsb (bytes_eqb k) (n :: NgxReq.n_seen s) = true -> fvals k fs = []).
  { intros I k Ik E. cbn [existsb] in E. apply orb_true_iff in E as [E|E]; [|exact (Old k Ik E)].
    apply bytes_eqb_eq in E. subst k. exact (Once I). }
  assert (Hh' : Forall (fun v => NgxReq.validate_host v = true) (fvals (str "host") fs)).
  { rewrite fvals_cons in Hh. destruct (bytes_eqb _ _); [inversion Hh; assumption|exact Hh]. }
  cbn [NgxReq.handle_all]. rewrite !fvals_cons. fold n. unfold NgxReq.handle. fold n. cbv zeta.
  cbn [NgxReq.n_host NgxReq.n_cl NgxReq.n_te NgxReq.n_ctype NgxReq.n_seen].
  change (NgxReq.s2b "host") with (str "host"). change (NgxReq.s2b "content-length") with (str "content-length").
  change (NgxReq.s2b "transfer-encoding") with (str "transfer-encoding"). change (NgxReq.s2b "connection") with (str "connection").
  destruct (bytes_eqb n (str "host")) eqn:E1.
  { assert (I : In n singles) by (apply bytes_eqb_eq in E1; rewrite E1; left; reflexivity).
    rewrite (New I). pose proof Hh as V. rewrite fvals_cons in V. fold n in V. rewrite E1 in V. inversion V as [|? ? V1 _]; subst.
    rewrite V1. cbn [negb orb].
    destruct (IH (NgxReq.mkNix (Some (snd f)) (NgxReq.n_cl s) (NgxReq.n_te s) (NgxReq.n_ctype s) (n :: NgxReq.n_seen s)) S1' (Add I) Hh')
      as (s' & -> & H1 & H2 & H3 & H4). cbn [NgxReq.n_host NgxReq.n_cl NgxReq.n_te NgxReq.n_ctype] in *.
    pose proof (Once I) as O. apply bytes_eqb_eq in E1. rewrite E1 in O |- *. rewrite O in H1.
    exists s'. repeat split; assumption. }
  destruct (existsb (bytes_eqb n) NgxReq.unique_names) eqn:E2.
  { pose proof (unique_single n E2) as I. rewrite (New I).
    destruct (IH (NgxReq.mkNix (NgxReq.n_host s) (if bytes_eqb n (str "content-length") then Some (snd f) else NgxReq.n_cl s)
                    (if bytes_eqb n (str "transfer-encoding") then Some (snd f) else NgxReq.n_te s) (NgxReq.n_ctype s) (n :: NgxReq.n_seen s))
                S1' (Add I) Hh') as (s' & -> & H1 & H2 & H3 & H4).
    cbn [NgxReq.n_host NgxReq.n_cl NgxReq.n_te NgxReq.n_ctype] in *. exists s'. split; [reflexivity|split; [exact H1|]].
    pose proof (Once I) as O. repeat split.
    - destruct (bytes_eqb n (str "content-length")) eqn:C; [|exact H2]. apply bytes_eqb_eq in C. rewrite C in O. rewrite O in H2. exact H2.
    - destruct (bytes_eqb n (str "transfer-encoding")) eqn:C; [|exact H3]. apply bytes_eqb_eq in C. rewrite C in O. rewrite O in H3. exact H3.
    - destruct (bytes_eqb n (str "connection")) eqn:C; [|exact H4]. apply bytes_eqb_eq in C. rewrite C in E2. discriminate E2. }
  replace (bytes_eqb n (str "content-length")) with false.
  2:{ symmetry. apply not_true_iff_false. intros C. apply bytes_eqb_eq in C. rewrite C in E2. discriminate E2. }
  replace (bytes_eqb n (str "transfer-encoding")) with false.
  2:{ symmetry. apply not_true_iff_false. intros C. apply bytes_eqb_eq in C. rewrite C in E2. discriminate E2. }
  destruct (bytes_eqb n (str "connection")) eqn:E3.
  - assert (I : In n singles) by (apply bytes_eqb_eq in E3; rewrite E3; do 3 right; left; reflexivity).
    match goal with |- context [NgxReq.handle_all ?a fs] => destruct (IH a S1' Old Hh') as (s' & -> & H1 & H2 & H3 & H4) end.
    cbn [NgxReq.n_host NgxReq.n_cl NgxReq.n_te NgxReq.n_ctype] in *. exists s'. repeat split; try assumption.
    pose proof (Once I) as O. apply bytes_eqb_eq in E3. rewrite E3 in O. rewrite O in H4. exact H4.
  - exact (IH s S1' Old Hh').
Qed.

Lemma has_sub_lower s : forall u u', lower u = lower u' -> NgxReq.has_sub s u = NgxReq.has_sub s u'.
Proof.
  induction u as [|b u IH]; intros [|b' u'] E; try discriminate E; [reflexivity|].
  cbn [NgxReq.has_sub]. rewrite E. pose proof (f_equal (@length byte) E) as L. unfold lower in L. rewrite !length_map in L. rewrite L.
  f_equal. apply IH. injection E as _ E. exact E.
Qed.

(** ** nginx on a normal request *)
(** Once the request line and the fields are read as they are written,
    nginx's request handling ends a normal request after its body. *)
Lemma ngx_from lim q x x1 y : Normal q ->
  NgxReqLine.ngx_reqline x = NgxReqLine.LDone (q_m q, q_t q, (1, 1)) x1 ->
  NgxHeaders.ngx_headers x1 = NgxHeaders.HDone (q_fs q) (q_body q ++ y) ->
  NgxReq.ngx_req lim x = NgxReq.NAccept (q_m q) (q_t q) (1, 1) (q_fs q) (q_body q) y (q_close q).
Proof.
  intros H Erl Ehd. unfold NgxReq.ngx_req. rewrite Erl. destruct (n_method q H) as (_ & _ & Nc & Nt). destruct (n_target q H) as (u & Et & _).
  assert (C : bytes_eqb (q_m q) (NgxReq.s2b "CONNECT") = false) by (apply not_true_iff_false; intros X; exact (Nc (proj1 (bytes_eqb_eq _ _) X))).
  assert (T : bytes_eqb (q_m q) (NgxReq.s2b "TRACE") = false) by (apply not_true_iff_false; intros X; exact (Nt (proj1 (bytes_eqb_eq _ _) X))).
  replace (NgxReq.rl_host (q_m q) (q_t q)) with (@None bytes) by (unfold NgxReq.rl_host; rewrite C, Et; reflexivity).
  cbn [fst Nat.eqb]. rewrite Ehd.
  destruct (n_host q H) as (h & Eh & Hh).
  destruct (handle_all_normal (q_fs q) NgxReq.nix0) as (s & -> & S1 & S2 & S3 & S4).
  { exact (n_single q H). } { discriminate. } { rewrite Eh. constructor; [exact (host_ok h Hh)|constructor]. }
  rewrite Eh in S1. rewrite (n_te q H) in S3. cbn [last_of NgxReq.n_te NgxReq.nix0] in S1, S3.
  rewrite S1, S3, C, T. change (NgxReq.ver11 (1, 1)) with true. cbn [andb orb negb].
  assert (K : negb (if NgxReq.n_ctype s =? NgxReq.ctype_close then false
                    else if NgxReq.n_ctype s =? NgxReq.ctype_keep then true else true) = q_close q).
  { rewrite S4. unfold q_close. pose proof (n_conn q H) as Co.
    pose proof (n_single q H (str "connection") ltac:(do 3 right; left; reflexivity)) as Cs.
    destruct (fvals (str "connection") (q_fs q)) as [|v [|? ?]]; [reflexivity| |cbn in Cs; lia].
    inversion Co as [|? ? Cv _]; subst. unfold ctype_of. cbn [existsb]. unfold is_close.
    destruct Cv as [Cv|Cv]; rewrite Cv.
    - rewrite (has_sub_lower _ v (str "close")) by (rewrite Cv; reflexivity). reflexivity.
    - rewrite (has_sub_lower _ v (str "keep-alive")) by (rewrite Cv; reflexivity).
      rewrite (has_sub_lower (NgxReq.s2b "keep-alive") v (str "keep-alive")) by (rewrite Cv; reflexivity). reflexivity. }
  cbv zeta. pose proof (n_length q H) as B. rewrite S2.
  destruct (fvals (str "content-length") (q_fs q)) as [|v vs]; cbn [last_of NgxReq.n_cl NgxReq.nix0].
  - rewrite B, K. reflexivity.
  - destruct B as (N & D & V). rewrite (atoof_ok v _ N D V (n_size q H)). rewrite Nat2N.id.
    replace (length (q_body q ++ y) <? length (q_body q)) with false by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite firstn_app, firstn_all, Nat.sub_diag, skipn_app, skipn_all, Nat.sub_diag. cbn [firstn skipn app]. rewrite app_nil_r, K. reflexivity.
Qed.

Theorem ngx_normal lim q y : Normal q ->
  NgxReq.ngx_req lim (q_bytes q ++ y) = NgxReq.NAccept (q_m q) (q_t q) (1, 1) (q_fs q) (q_body q) y (q_close q).
Proof.
  intros H. apply (ngx_from lim q _ (f_lines (q_fs q) ++ crlf ++ (q_body q ++ y))); [exact H| |].
  - replace (q_bytes q ++ y) with (q_rl q ++ crlf ++ (f_lines (q_fs q) ++ crlf ++ (q_body q ++ y)))
      by (unfold q_bytes, q_head; rewrite <- !app_assoc; reflexivity).
    apply ngx_rl_normal, H.
  - unfold NgxHeaders.ngx_headers. apply ngx_fields_normal; [exact (normal_fields q H)|lia].
Qed.

(** ** Agreement on streams *)
Definition Kept (early : bytes -> bytes -> bool) (q : nreq) : Prop := Normal q /\ early (q_m q) (q_t q) = false.

Lemma ngx_ends lim early : Ends (Kept early) (desc_of (NgxNgx.ngx_mr lim early)).
Proof.
  intros q y (H & E). unfold desc_of, NgxNgx.ngx_mr. rewrite (ngx_normal lim q y H), E, orb_false_r, length_app.
  pose proof (q_bytes_pos q) as P. replace (length y <? length (q_bytes q) + length y) with true by (symmetry; apply Nat.ltb_lt; lia).
  replace (length (q_bytes q) + length y - length y) with (length (q_bytes q)) by lia. reflexivity.
Qed.

Theorem len_agrees lim early qs : Forall (Kept early) qs ->
  run len_read (stream qs) = cuts 0 qs /\ ngx_real lim early (stream qs) = cuts 0 qs.
Proof.
  intros F. split.
  - apply len_run. eapply Forall_impl; [|exact F]. intros q (H & _). exact H.
  - unfold ngx_real. rewrite <- (proj1 (ngx_cuts lim early (stream qs))).
    exact (stream_run _ _ (ngx_ends lim early) eq_refl qs F).
Qed.

Theorem len_t1 lim early qs w : Forall (Kept early) qs -> concat w = stream qs ->
  (QCross (sys w len_read) <-> QCross (realsys w (ngx_real lim early))) /\
  (QEnd (sys w len_read) <-> QEnd (realsys w (ngx_real lim early))).
Proof.
  intros F E. destruct (len_agrees lim early qs F) as (E1 & E2).
  assert (S : sys w len_read = realsys w (ngx_real lim early)) by (unfold sys, realsys; rewrite E, E1, E2; reflexivity).
  rewrite S. split; reflexivity.
Qed.

Lemma cuts_msgs : forall qs p x, In x (cuts p qs) -> exists a b, x = (a, b, b) /\ In (a, b) (wmsgs p (map q_bytes qs)).
Proof.
  induction qs as [|q qs IH]; intros p x I; [destruct I|]. cbn [cuts map wmsgs] in *. destruct I as [<-|I].
  - eexists _, _. split; [reflexivity|left; reflexivity].
  - destruct (q_close q); [destruct I|]. destruct (IH _ _ I) as (a & b & E & J). exists a, b. split; [exact E|right; exact J].
Qed.

Theorem normal_safe qs : Forall Normal qs ->
  ~ QCross (sys (map q_bytes qs) len_read) /\ ~ QEnd (sys (map q_bytes qs) len_read).
Proof.
  intros F. assert (W : WChain 0 (wmsgs 0 (map q_bytes qs))).
  { apply wmsgs_chain, Forall_map, Forall_forall. intros q _ X. pose proof (q_bytes_pos q) as P. rewrite X in P. cbn in P. lia. }
  unfold sys. fold (stream qs). rewrite (len_run qs F). split.
  - intros (s & m & c & I & H). cbn [rd wr] in *. destruct (cuts_msgs qs 0 _ I) as (a & b & E & J). injection E as -> -> ->.
    exact (H a b J (conj eq_refl (le_n _))).
  - intros (s & m & c & b' & I & J' & N). cbn [rd wr] in *. destruct (cuts_msgs qs 0 _ I) as (a & b & E & J). injection E as -> -> ->.
    exact (N (wchain_unique _ _ _ _ _ W J J')).
Qed.

(** ** The RFC relation *)
Theorem len_spec p q y rq r c : NgxReq.ngx_agree_profile p -> Normal q -> Spec.Req p (q_bytes q ++ y) rq r c ->
  r = y /\ Spec.req_body rq = q_body q /\
  len_read (q_bytes q ++ y) = Some (length (q_bytes q ++ y) - length r, length (q_bytes q ++ y) - length r, q_close q).
Proof.
  intros A H R. destruct (NgxReq.ngx_req_agree 0 p _ _ _ _ _ _ _ _ _ _ _ A (ngx_normal 0 q y H) R) as (_ & _ & E & ->).
  split; [reflexivity|split; [exact E|]]. rewrite (len_normal q y H), length_app.
  replace (length (q_bytes q) + length y - length y) with (length (q_bytes q)) by lia. reflexivity.
Qed.

(** ** Examples, and the edge of the class *)
Definition get1 : nreq := {| q_m := str "GET"; q_t := str "/"; q_fs := [(str "Host", str "a.b:80")]; q_body := [] |}.
Definition post1 : nreq :=
  {| q_m := str "POST"; q_t := str "/p"; q_fs := [(str "Host", str "a"); (str "Content-Length", str "3")]; q_body := str "xyz" |}.

Lemma get1_normal : Normal get1.
Proof.
  constructor.
  - split; [discriminate|split; [repeat constructor|split; discriminate]].
  - exists []. split; [reflexivity|constructor].
  - repeat constructor. discriminate.
  - repeat constructor.
  - intros k I. unfold singles in I. cbn [map In] in I. repeat (destruct I as [<-|I]; [vm_compute; lia|]). destruct I.
  - exists (str "a.b:80"). split; [reflexivity|]. exists [x61], [[x62]], (str ":80").
    split; [reflexivity|split; [repeat constructor; discriminate|right; exists (str "80"); repeat split; [repeat constructor|cbn; lia]]].
  - reflexivity.
  - reflexivity.
  - constructor.
  - reflexivity.
Qed.

Lemma post1_normal : Normal post1.
Proof.
  constructor.
  - split; [discriminate|split; [repeat constructor|split; discriminate]].
  - exists (str "p"). split; [reflexivity|repeat constructor].
  - repeat constructor; discriminate.
  - repeat constructor.
  - intros k I. unfold singles in I. cbn [map In] in I. repeat (destruct I as [<-|I]; [vm_compute; lia|]). destruct I.
  - exists (str "a"). split; [reflexivity|]. exists [x61], [], []. split; [reflexivity|split; [repeat constructor; discriminate|left; reflexivity]].
  - reflexivity.
  - split; [discriminate|split; [repeat constructor|reflexivity]].
  - constructor.
  - reflexivity.
Qed.

(** A writer that sends the two requests as one message. *)
Theorem split_end lim : Forall Normal [post1; get1] /\
  QEnd (sys [stream [post1; get1]] len_read) /\
  QEnd (realsys [stream [post1; get1]] (ngx_real lim (fun _ _ => false))).
Proof.
  assert (F : Forall Normal [post1; get1]) by (constructor; [exact post1_normal|constructor; [exact get1_normal|constructor]]).
  assert (E : QEnd (sys [stream [post1; get1]] len_read)).
  { exists 0, (length (q_bytes post1)), (length (q_bytes post1)), (length (stream [post1; get1])).
    vm_compute. split; [left; reflexivity|split; [left; reflexivity|discriminate]]. }
  split; [exact F|split; [exact E|]].
  apply (len_t1 lim (fun _ _ => false) [post1; get1]); [|cbn [concat]; apply app_nil_r|exact E].
  eapply Forall_impl; [|exact F]. intros q H. split; [exact H|reflexivity].
Qed.

(** Outside the class: a lone LF ends a line for nginx and not for the
    reader, so the reader does not see the length field. *)
Definition lone_lf : bytes :=
  str "POST / HTTP/1.1" ++ crlf ++ str "Host: a" ++ [LF] ++ str "Content-Length: 2" ++ crlf ++ crlf ++ str "xx".
Theorem len_not_faithful : ~ MarksFaithful len_read (ngx_real 100 (fun _ _ => false)).
Proof. intros F. specialize (F lone_lf). vm_compute in F. discriminate F. Qed.

Definition chunked1 : bytes :=
  str "POST / HTTP/1.1" ++ crlf ++ str "Host: a" ++ crlf ++ str "Transfer-Encoding: chunked" ++ crlf ++ crlf ++ str "0" ++ crlf ++ crlf.
Theorem len_no_chunked : run len_read chunked1 = [] /\ ngx_real 100 (fun _ _ => false) chunked1 <> [].
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
