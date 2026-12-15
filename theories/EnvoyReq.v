(** * Envoy 1.40.2 as an HTTP/1.1 receiver: the model and its theorems

    [EnvoyProfile.v] is data: the RFC choice Envoy's H1 codec makes at
    each decision point, and its values in the deviation vocabularies.
    This file turns that data into a reading relation and proves what the
    pair theorems need from it, as [NgxTomcat.v] does for Tomcat.  Envoy
    is C++ (its H1 codec on top of QUICHE's BalsaFrame); there is no
    channel like VST from C++ to Rocq, so the relation is a model built
    from the profile, read from source and checked by differential
    testing ([docs/envoy-profile.md]).  The theorems hold for Envoy to the
    extent the profile describes it.

    The reading relation [EnvReq] is [Spec.Req] for [envoy_profile] with
    every deviation the documentation lists put in:

    - D1, D7 (target bytes): the request-line vocabulary of [XReqLine]:
      [Schema.envoy_lead_dev] and [Schema.envoy_reqline_dev];
    - D3, D4: the field section is read by [Deviation.XFields] with
      [envoy_hdev] (a lone CR inside a value is removed, an obs-fold line
      is appended with its leading whitespace), in the header section and
      in the trailer section;
    - D5: chunk extensions are skipped ([envoy_cdev], [ext_skip]);
    - D2: any bytes between the end of the chunk data and the next LF are
      skipped (Envoy's default [strict_chunk_parsing] off), [EChunked];
    - D6, D7 (Host): there is no Host check at all ([host_ok] is gone).

    Every limit of [Schema.envoy_limits] only rejects, so a receiver that
    has them is still in the class [envoy_be] below.  The relation is
    wider than Envoy, which is the safe direction for the pair theorems:
    whatever Envoy reads, the relation reads.

    The upgrade path is outside the relation: on a request that names an
    upgrade, Envoy's codec stops reading the body by Content-Length or
    chunked and treats the rest of the connection as upgrade payload
    (codec_impl.cc, [handling_upgrade_]).  It then either tunnels from the
    end of the head or closes; it never reads a next request there.
    [docs/pair-envoy.md] has the case.

    Results:

    - [env_fields_write], [env_chunked_write]: on the field lines and
      chunks a forwarding intermediary writes, D2-D5 do not fire.
    - [env_write]: Envoy reads a forwarded write whose target is visible
      ASCII ([NgxTomcat.qw_ok_vis]) exactly: method, target, field
      section and content, and stops at the boundary.
    - [envoy_be], [envoy_faithful]: the class of Envoy back ends (any
      reader that only takes what [EnvReq] allows, then goes on at the
      boundary or closes), and the faithfulness of every member.
    - the limits Envoy's body reading enforces, proved over every input:
      [env_body_te_cl] (Transfer-Encoding with Content-Length),
      [env_body_cl_dup] (two Content-Length pieces), [env_body_te_chunked]
      (a coding other than chunked).
    - the deviations, each with a witness: [env_d1_witness] (bare CR before
      the request line), [env_d2_witness] (stray bytes after chunk data),
      [env_d3_witness] (a lone CR in a value hides the next field line:
      Envoy and a profile that ends lines at a bare CR both accept, and
      cut the message at different bytes), [env_d4_witness] (a fold keeps
      its HTAB), [env_d5_witness] (a chunk extension that is not
      [chunk-ext]), [env_d6_witness] (two Host lines), [env_d7_witness]
      (a target byte outside RFC 3986). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Deviation H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev Downgrade.
From FvHttp Require XReqLine Schema EnvoyProfile Expect NgxReqLine HapReqLine HapChunked
  LlhttpReq NgxTomcat NgxChunked.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The model *)

Definition env_p : Profile := EnvoyProfile.envoy_profile.
Definition env_rldev : XReqLine.RLDev :=
  XReqLine.mkRLDev Schema.envoy_lead_dev Schema.envoy_reqline_dev.
Definition env_hdev : HeaderDev := EnvoyProfile.envoy_hdev.
Definition env_cdev : ChunkDev := EnvoyProfile.envoy_cdev.

(** The head: what may come before the request line (D1), the request line
    (D7), and the field section read with D3 and D4. *)
Definition EHead (x : bytes) (rl : reqline) (fs : list field) (x' : bytes) : Prop :=
  exists x0 c x1, XReqLine.XLead env_rldev env_p x x0 /\ pline env_p PStart x0 = LOk c x1 /\
    XReqLine.XReqLine env_rldev env_p c rl /\ XFields env_hdev env_p PFields x1 fs x'.

(** Chunked content: [XChunked] with [envoy_cdev] (D5), stray bytes after
    the data up to LF (D2), and the trailer section read as fields with D3
    and D4.  Trailers are not kept: the pair theorems compare boundaries
    and content.  The chunk-size bound of [envoy_cdev] (2^64 - 1, a 400
    above it) is a limit and is left out: the relation is wider. *)
Inductive EChunked : bytes -> bytes -> bytes -> Prop :=
| EC_last x x1 zs ext tr x' :
    line false (bare_cr_chunk env_p) x = LOk (zs ++ ext) x1 ->
    matches zeros zs -> chunk_ext_ok env_cdev ext ->
    XFields env_hdev env_p PTrailer x1 tr x' ->
    EChunked x [] x'
| EC_chunk x x1 hs ext d j x2 data x' :
    line false (bare_cr_chunk env_p) x = LOk (hs ++ ext) x1 ->
    matches chunk_size hs -> chunk_ext_ok env_cdev ext ->
    0 < hex_value hs -> length d = hex_value hs ->
    ~ In LF j -> x1 = d ++ j ++ LF :: x2 ->
    EChunked x2 data x' ->
    EChunked x (d ++ data) x'.

(** The body: [Spec.Body] for [envoy_profile], with [EChunked]. *)
Inductive EBody (minor : nat) (fs : list field) : bytes -> bytes -> bytes -> bool -> Prop :=
| EB_chunked x body x' :
    field_values s_transfer_encoding fs <> [] ->
    list_elems (field_values s_transfer_encoding fs) <> [] ->
    Forall (matches transfer_coding) (list_elems (field_values s_transfer_encoding fs)) ->
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked ->
    (field_values s_content_length fs <> [] -> te_with_cl env_p = true) ->
    (minor = 0 -> te_in_http10 env_p = true) ->
    (map coding_name (list_elems (field_values s_transfer_encoding fs)) <> [s_chunked] ->
     other_codings env_p = true) ->
    (has_semi (last (list_elems (field_values s_transfer_encoding fs)) []) = true ->
     chunked_params env_p = true) ->
    (existsb comp_param (list_elems (field_values s_transfer_encoding fs)) = true ->
     comp_params env_p = true) ->
    EChunked x body x' ->
    EBody minor fs x body x'
      (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0))
| EB_length x n body x' :
    field_values s_transfer_encoding fs = [] ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    (1 < length (cl_pieces (field_values s_content_length fs)) -> cl_duplicates env_p = true) ->
    x = body ++ x' -> length body = n ->
    EBody minor fs x body x' false
| EB_none x :
    field_values s_transfer_encoding fs = [] ->
    field_values s_content_length fs = [] ->
    EBody minor fs x [] x false.

Definition EReqBody (m : bytes) (minor : nat) (fs : list field) (x body x' : bytes) (forced : bool) : Prop :=
  if bytes_eqb m s_CONNECT then body = [] /\ x' = x /\ Framing env_p minor fs forced
  else EBody minor fs x body x' forced.

(** One request.  No [host_ok]: D6 and D7 (Host). *)
Inductive EnvReq : bytes -> request -> bytes -> bool -> Prop :=
| ER_intro x m t maj minor fs x1 body x' forced close :
    EHead x (m, t, (maj, minor)) fs x1 ->
    maj = 1 ->
    XReqLine.xtarget_ok env_rldev env_p m t ->
    conn_noctl fs = true ->
    EReqBody m minor fs x1 body x' forced ->
    (close = false -> forced = false /\ persistent minor fs = true) ->
    EnvReq x (mkRequest m t (maj, minor) fs body []) x' close.

(** ** Field lines as an intermediary writes them *)

Definition not_colon (b : byte) : bool := negb (byte_eqb b COLON).
Definition not_spht (b : byte) : bool := negb (is_sp_htab b).

Lemma name_not_colon : alpha_ok not_colon field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma name_nocrlf : alpha_ok HapReqLine.nocrlf field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma flr_ctl_nocrlf : alpha_ok HapReqLine.nocrlf field_line_rest_ctl = true. Proof. vm_compute. reflexivity. Qed.
Lemma flr_ctl_nocr : alpha_ok NgxChunked.not_cr field_line_rest_ctl = true. Proof. vm_compute. reflexivity. Qed.
Lemma name_first : first_ok not_spht field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma colon_nocrlf : HapReqLine.nocrlf COLON = true. Proof. reflexivity. Qed.

Definition is_colon (b : byte) : bool := byte_eqb b COLON.

Lemma no_colon u : Forall (fun b => not_colon b = true) u -> Forall (fun b => is_colon b = false) u.
Proof.
  intros H. eapply Forall_impl; [|exact H]. intros b Hb. unfold not_colon in Hb.
  apply negb_true_iff in Hb. exact Hb.
Qed.

Lemma env_line pos c y : HapReqLine.all HapReqLine.nocrlf c ->
  forall c' y', pline env_p pos (c ++ CR :: LF :: y) = LOk c' y' -> c' = c /\ y' = y.
Proof. intros H. apply LlhttpReq.line_any. exact H. Qed.

Lemma xline_env pos x : xline env_hdev env_p pos x = pline env_p pos x.
Proof. reflexivity. Qed.

Lemma fvalue_env pos r : fvalue env_p pos r = r.
Proof. destruct pos; reflexivity. Qed.

Lemma filter_nocr v : Forall (fun b => NgxChunked.not_cr b = true) v ->
  filter (fun b => negb (byte_eqb b CR)) v = v.
Proof.
  induction 1 as [|b v Hb _ IH]; [reflexivity|]. cbn [filter].
  unfold NgxChunked.not_cr in Hb. rewrite Hb, IH. reflexivity.
Qed.

Lemma field_line_shape n v : field_ok_ctl (n, v) = true ->
  matches field_name n /\ n <> [] /\ HapReqLine.all HapReqLine.nocrlf (n ++ COLON :: v) /\
  Forall (fun b => NgxChunked.not_cr b = true) v /\ trim v = v /\
  Forall (fun b => not_colon b = true) n.
Proof.
  unfold field_ok_ctl. cbn [fst snd]. rewrite !andb_true_iff.
  intros [[[Hn Hv] Ht] _]. apply matchb_spec in Hn, Hv. apply bytes_eqb_eq in Ht.
  split; [exact Hn|]. split.
  { intros ->. apply matchb_spec in Hn. vm_compute in Hn. discriminate Hn. }
  split; [|split; [exact (alpha_ok_sound _ _ _ flr_ctl_nocr Hv)|split; [exact Ht|exact (alpha_ok_sound _ _ _ name_not_colon Hn)]]].
  unfold HapReqLine.all. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ name_nocrlf Hn)|].
  constructor; [reflexivity|exact (alpha_ok_sound _ _ _ flr_ctl_nocrlf Hv)].
Qed.

Lemma ser_cons n v fs z :
  flat_map ser_field ((n, v) :: fs) ++ CRLF_b ++ z =
  (n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CRLF_b ++ z).
Proof.
  cbn [flat_map]. unfold ser_field, CRLF_b. cbn [fst snd].
  rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.

(** After a written field line comes another written field line or the
    empty line: never a continuation. *)
Lemma folds_write pos fs z r r' x2 : forallb field_ok_ctl fs = true ->
  Folds env_hdev env_p pos (flat_map ser_field fs ++ CRLF_b ++ z) r r' x2 ->
  r' = r /\ x2 = flat_map ser_field fs ++ CRLF_b ++ z.
Proof.
  intros Hok HF. inversion HF as [x r0 | x x1 b c r0 r'0 x'0 _ E Hb _]; subst; [auto|].
  exfalso. rewrite xline_env in E. destruct fs as [|[n v] fs].
  - cbn [flat_map app CRLF_b] in E.
    destruct (env_line pos [] z (Forall_nil _) _ _ E) as [Hc _]. discriminate Hc.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf _].
    destruct (field_line_shape n v Hf) as (Hn & Hne & Hl & _).
    rewrite ser_cons in E. destruct (env_line pos _ _ Hl _ _ E) as [Hc _].
    destruct n as [|a n]; [congruence|]. cbn [app] in Hc. injection Hc as -> _.
    pose proof (first_ok_sound _ _ _ _ name_first Hn) as Ha. unfold not_spht in Ha.
    rewrite Hb in Ha. discriminate Ha.
Qed.

(** D3 and D4 do not fire on written field lines: Envoy reads them as
    written, in the header section and in the trailer section. *)
Theorem env_fields_write pos fs : forall z fs' z',
  forallb field_ok_ctl fs = true ->
  XFields env_hdev env_p pos (flat_map ser_field fs ++ CRLF_b ++ z) fs' z' -> fs' = fs /\ z' = z.
Proof.
  induction fs as [|[n v] fs IH]; intros z fs' z' Hok HX.
  - cbn [flat_map app CRLF_b] in HX.
    inversion HX as [x x' E | x x1 n' r fs0 x' E _ _ _ | x x1 x2 n' r r' fs0 x' _ E _ _ _ _]; subst.
    + destruct (env_line pos [] z (Forall_nil _) _ _ E) as [_ ->]. auto.
    + rewrite xline_env in E. destruct (env_line pos [] z (Forall_nil _) _ _ E) as [Hc _].
      destruct n'; discriminate Hc.
    + rewrite xline_env in E. destruct (env_line pos [] z (Forall_nil _) _ _ E) as [Hc _].
      destruct n'; discriminate Hc.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf Hfs].
    destruct (field_line_shape n v Hf) as (Hn & Hne & Hl & Hcr & Ht & Hnc).
    rewrite ser_cons in HX.
    inversion HX as [x x' E | x x1 n' r fs0 x' E Hn' _ HX' | x x1 x2 n' r r' fs0 x' _ E HF Hn' _ HX']; subst.
    + destruct (env_line pos _ _ Hl _ _ E) as [Hc _]. destruct n; [congruence|discriminate Hc].
    + rewrite xline_env in E. destruct (env_line pos _ _ Hl _ _ E) as [Hc ->].
      assert (Hn'c : Forall (fun b => not_colon b = true) n').
      { cbn [name_ok env_hdev EnvoyProfile.envoy_hdev ignore_bad_names keep_bad_names orb] in Hn'.
        exact (alpha_ok_sound _ _ _ name_not_colon Hn'). }
      destruct (first_sep is_colon n' n COLON COLON r v (no_colon _ Hn'c) (no_colon _ Hnc) eq_refl eq_refl Hc) as (-> & _ & ->).
      destruct (IH z fs0 z' Hfs HX') as [-> ->]. split; [|reflexivity].
      unfold vtrim. cbn [trim_sp_only env_hdev EnvoyProfile.envoy_hdev name_kept keep_bad_names ignore_bad_names].
      rewrite fvalue_env, Ht. reflexivity.
    + rewrite xline_env in E. destruct (env_line pos _ _ Hl _ _ E) as [Hc ->].
      destruct (folds_write pos fs z r r' x2 Hfs HF) as [-> ->].
      assert (Hn'c : Forall (fun b => not_colon b = true) n').
      { cbn [name_ok env_hdev EnvoyProfile.envoy_hdev ignore_bad_names keep_bad_names orb] in Hn'.
        exact (alpha_ok_sound _ _ _ name_not_colon Hn'). }
      destruct (first_sep is_colon n' n COLON COLON r v (no_colon _ Hn'c) (no_colon _ Hnc) eq_refl eq_refl Hc) as (-> & _ & ->).
      destruct (IH z fs0 z' Hfs HX') as [-> ->]. split; [|reflexivity].
      unfold vtrim, vraw. cbn [trim_sp_only strip_lone_cr env_hdev EnvoyProfile.envoy_hdev name_kept keep_bad_names ignore_bad_names].
      rewrite filter_nocr by exact Hcr. rewrite fvalue_env, Ht. reflexivity.
Qed.

(** ** Chunks as an intermediary writes them *)

Lemma app_same_len (a b c d : bytes) : a ++ b = c ++ d -> length a = length c -> a = c /\ b = d.
Proof.
  intros E L. pose proof (f_equal (firstn (length a)) E) as E1. pose proof (f_equal (skipn (length a)) E) as E2.
  rewrite HapChunked.firstn_app_len in E1. rewrite HapChunked.skipn_app_len in E2.
  rewrite L, HapChunked.firstn_app_len in E1. rewrite L, HapChunked.skipn_app_len in E2. auto.
Qed.

Lemma ext_not_hex b : ext_start b = true -> is_hexdig b = false.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.

Lemma env_ext_hdnh ext : chunk_ext_ok env_cdev ext -> LlhttpReq.hdnh ext.
Proof.
  unfold chunk_ext_ok. cbn [ext_skip env_cdev EnvoyProfile.envoy_cdev].
  intros [->|(b & r & -> & Hb & _)]; [exact I|exact (ext_not_hex b Hb)].
Qed.

(** The chunk line of a written chunk is its size and nothing else. *)
Lemma chunk_line_write hs0 hs ext : NgxChunked.all_hex hs0 -> matches chunk_size hs ->
  chunk_ext_ok env_cdev ext -> hs ++ ext = hs0 -> hs = hs0 /\ ext = [].
Proof.
  intros H0 Hs He E. destruct (HapChunked.hex_of_size hs Hs) as [_ Hh].
  destruct (LlhttpReq.hex_split hs ext hs0 [] Hh H0 (env_ext_hdnh ext He) I) as [-> ->];
    [rewrite app_nil_r; exact E|]. auto.
Qed.

Lemma all_hex_nocrlf u : NgxChunked.all_hex u -> HapReqLine.all HapReqLine.nocrlf u.
Proof. intros H. eapply Forall_impl; [|exact H]. exact LlhttpReq.hex_nocrlf. Qed.

Lemma stray_crlf j x2 r : ~ In LF j -> j ++ LF :: x2 = CR :: LF :: r -> j = [CR] /\ x2 = r.
Proof.
  intros Hj E. destruct j as [|c [|c' j]]; cbn [app] in E.
  - discriminate E.
  - injection E as -> ->. auto.
  - injection E as -> -> _. exfalso. apply Hj. right. left. reflexivity.
Qed.

(** D2 and D5 do not fire on written chunks: Envoy reads the content as
    written and stops after the trailer section. *)
Theorem env_chunked_write hx cs tr : hx_ok hx -> forallb field_ok_ctl tr = true ->
  forall y d y', EChunked (chunk_enc hx cs tr ++ y) d y' -> d = concat cs /\ y' = y.
Proof.
  intros Hx Htr. induction cs as [|d0 cs IH]; intros y d y' HC.
  - unfold chunk_enc in HC. cbn [flat_map app CRLF_b] in HC.
    change (x30 :: CR :: LF :: (flat_map ser_field tr ++ [CR; LF]) ++ y)
      with ([x30] ++ CR :: LF :: (flat_map ser_field tr ++ CRLF_b ++ y)) in HC.
    + rewrite <- app_assoc in HC.
      inversion HC as [x x1 zs ext tr' x' E Hz He HT | x x1 hs ext d' j x2 data x' E Hs He Hp _ _ _ _]; subst.
      * destruct (LlhttpReq.line_any _ _ _ _ (Forall_cons _ (eq_refl : HapReqLine.nocrlf x30 = true) (Forall_nil _)) _ _ E) as [_ ->].
        destruct (env_fields_write PTrailer tr y tr' y' Htr HT) as [_ ->]. auto.
      * destruct (LlhttpReq.line_any _ _ _ _ (Forall_cons _ (eq_refl : HapReqLine.nocrlf x30 = true) (Forall_nil _)) _ _ E) as [Ec _].
        destruct (chunk_line_write [x30] hs ext (Forall_cons x30 (eq_refl : is_hexdig x30 = true) (Forall_nil _)) Hs He Ec) as [-> _].
        vm_compute in Hp. lia.
  - destruct d0 as [|b0 d0'].
    + unfold chunk_enc in HC. cbn [flat_map chunk1 app] in HC. destruct (IH y d y' HC) as [-> ->]. auto.
    + destruct (Hx (length (b0 :: d0')) ltac:(cbn; lia)) as [Hsz Hval].
      destruct (HapChunked.hex_of_size _ Hsz) as [_ Hh].
      assert (Ein : chunk_enc hx ((b0 :: d0') :: cs) tr ++ y =
                    hx (length (b0 :: d0')) ++ CR :: LF :: ((b0 :: d0') ++ CR :: LF :: (chunk_enc hx cs tr ++ y))).
      { unfold chunk_enc. cbn [flat_map]. unfold chunk1, CRLF_b.
        rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
      pose proof (eq_rect _ (fun z => EChunked z d y') HC _ Ein) as HC2. clear HC. rename HC2 into HC.
      inversion HC as [x x1 zs ext tr' x' E Hz He HT | x x1 hs ext d' j x2 data x' E Hs He Hp Hl Hj E1 HC']; subst.
      * destruct (LlhttpReq.line_any _ _ _ _ (all_hex_nocrlf _ Hh) _ _ E) as [Ec _].
        destruct (chunk_line_write _ zs ext Hh (HapChunked.zeros_size zs Hz) He Ec) as [Ez _].
        rewrite <- Ez, (HapChunked.zeros_value zs Hz) in Hval. cbn in Hval. lia.
      * destruct (LlhttpReq.line_any _ _ _ _ (all_hex_nocrlf _ Hh) _ _ E) as [Ec E1].
        destruct (chunk_line_write _ hs ext Hh Hs He Ec) as [Ehs _].
        rewrite Ehs, Hval in Hl.
        destruct (app_same_len (b0 :: d0') (CR :: LF :: (chunk_enc hx cs tr ++ y)) d' (j ++ LF :: x2) (eq_sym E1) (eq_sym Hl))
          as [<- E2].
        destruct (stray_crlf j x2 _ Hj (eq_sym E2)) as [_ ->].
        destruct (IH y data y' HC') as [-> ->]. auto.
Qed.

(** ** A whole forwarded request *)

Lemma env_only_rx : NgxTomcat.only_rx env_rldev.
Proof. intros d [<-|[]]. right. reflexivity. Qed.

(** The body of a written request, as Envoy reads it. *)
Lemma env_body_write hx fs fr body y minor body' y' forced :
  hx_ok hx -> qfr_ok fs fr body ->
  EBody minor fs (qpayload hx fr body ++ y) body' y' forced -> body' = body /\ y' = y.
Proof.
  intros Hx Hfr HB. destruct fr as [|cs tr]; cbn [qpayload] in HB.
  - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
    inversion HB as [x b x' Hte' _ _ _ _ _ _ _ _ _ | x n b x' _ Hne _ Hn _ Ex Hl | x _ Hcl0]; subst.
    + congruence.
    + destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      * exfalso. apply Hne. reflexivity.
      * apply andb_true_iff in Hcl as [Hc Hn']. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn'.
        rewrite (cl_elems_single v Hc) in Hn. inversion Hn as [|? ? Hv _]; subst.
        destruct (app_same_len body y body' y' Ex ltac:(lia)) as [-> ->]. auto.
    + rewrite Hcl0 in Hcl. apply is_nil_true in Hcl. subst body. auto.
  - destruct Hfr as (Hte & Hcl & Hcs & Htr).
    inversion HB as [x b x' _ _ _ _ _ _ _ _ _ HC | x n b x' Hte' _ _ _ _ _ _ | x Hte' _]; subst.
    + destruct (env_chunked_write hx cs tr Hx (forallb_ctl_wider tr Htr) y body' y' HC) as [-> ->]. auto.
    + rewrite Hte in Hte'. discriminate Hte'.
    + rewrite Hte in Hte'. discriminate Hte'.
Qed.

(** Envoy reads a forwarded write exactly: the method, the target, the
    field section and the content, and stops at its end.  The deviations
    D1-D5 need bytes a writer does not write; D6 and D7 only accept
    more. *)
Theorem env_write w y r y' c :
  NgxTomcat.qw_ok_vis w -> EnvReq (qw_bytes w ++ y) r y' c ->
  req_method r = qw_m w /\ req_target r = qw_t w /\ req_fields r = qw_fs w /\
  req_body r = qw_body w /\ y' = y.
Proof.
  intros ((Hx & Hok & Hfr) & Hvis) HX.
  destruct w as [hx m t fs fr body]. unfold qw_bytes in *. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  pose proof (NgxTomcat.qser_ok_dev_nonempty m t fs Hok) as Hne.
  assert (Hm : matches method_r m).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply matchb_spec. tauto. }
  assert (Hcn : bytes_eqb m s_CONNECT = false).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. apply negb_true_iff. tauto. }
  assert (Hfs : forallb field_ok_ctl fs = true).
  { unfold qser_ok_dev in Hok. rewrite !andb_true_iff in Hok. tauto. }
  destruct (method_nosep m Hm) as [Hmne Hmn].
  pose proof (NgxTomcat.vis_Forall t Hvis) as Htv.
  assert (Hline : HapReqLine.all HapReqLine.nocrlf (m ++ SP :: t ++ SP :: s_HTTP11)).
  { unfold HapReqLine.all. apply Forall_app. split; [exact (NgxTomcat.Forall_nosep_nocrlf _ Hmn)|].
    constructor; [reflexivity|]. apply Forall_app.
    split; [eapply Forall_impl; [|exact Htv]; exact NgxTomcat.vis_nocrlf|].
    constructor; [reflexivity|exact (NgxTomcat.Forall_nosep_nocrlf _ NgxTomcat.http11_nosep)]. }
  rewrite qser_split in HX.
  destruct m as [|b m0]; [congruence|].
  assert (Hb : nosep b = true) by (inversion Hmn; assumption).
  inversion HX as [x0 m' t' maj minor fs' x1 body' x'' forced cl Hh Hmaj Ht' Hco Hbd Hc]; subst.
  destruct Hh as (x0 & c0 & x1' & HL & E & Hr & Hf).
  rewrite (NgxTomcat.lead_none _ _ _ _ HL b _ eq_refl Hb) in E.
  destruct (LlhttpReq.line_any _ _ _ _ Hline _ _ E) as [-> ->].
  destruct (NgxTomcat.xrl_write env_rldev env_p (b :: m0) t m' t' (1, minor) env_only_rx Hm Hne Hvis Hr)
    as (-> & -> & Hv).
  destruct (env_fields_write PFields fs _ fs' x1 Hfs Hf) as [-> ->].
  unfold EReqBody in Hbd. rewrite Hcn in Hbd.
  destruct (env_body_write hx fs fr body y _ _ _ _ Hx Hfr Hbd) as [-> ->].
  cbn. auto.
Qed.

(** The writes of [ReqFwdDev.qw_ok_ctl] (strict targets, CTL in values)
    have visible targets. *)
Lemma qw_ok_ctl_vis w : qw_ok_ctl w -> NgxTomcat.qw_ok_vis w.
Proof.
  intros Hw. split; [exact (qw_ok_ctl_dev w Hw)|].
  destruct Hw as (_ & Hok & _). unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[_ Ht] _] _] _] _]. apply matchb_spec in Ht.
  apply forallb_forall. intros b Hin.
  exact (proj1 (Forall_forall _ _) (alpha_ok_sound _ _ _ NgxTomcat.vis_target Ht) b Hin).
Qed.

(** ** The class of Envoy back ends *)

(** A back end that only takes what [EnvReq] allows, and after a request
    goes on at the boundary or closes.  The limits of
    [Schema.envoy_limits] (426, the method list, 400/501 on framing
    fields, size_t), the early answer that resets the stream and closes
    the connection ([ConnectionManagerImpl::doEndStream] resets a stream
    whose request is not complete; the codec then closes), [Connection:
    close] and [max_requests_per_connection] are all in it. *)
Definition envoy_be (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists rq r0 c, EnvReq x rq r0 c /\
      req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ (r = r0 \/ r = []).

(** Closing after any request keeps a back end in the class. *)
Lemma envoy_be_close (close : bytes -> bytes -> bool) be : envoy_be be ->
  envoy_be (fun x => match be x with
                     | Some (m, t, b, r) => if close m t then Some (m, t, b, []) else Some (m, t, b, r)
                     | None => None
                     end).
Proof.
  intros [Hn Hb]. split; [rewrite Hn; reflexivity|].
  intros x m t b r. destruct (be x) as [[[[m0 t0] b0] r0]|] eqn:E; [|discriminate].
  destruct (Hb _ _ _ _ _ E) as (rq & r1 & c & Hq & Hm & Ht & Hbd & Hr).
  destruct (close m0 t0); intros H; injection H as <- <- <- <-;
    exists rq, r1, c; repeat split; auto; destruct Hr; auto.
Qed.

Theorem envoy_faithful be : envoy_be be -> Expect.faithful_close_on NgxTomcat.qw_ok_vis be.
Proof.
  intros [Hn Hb]. split; [exact Hn|]. intros w y Hw.
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|] eqn:E; [|exact I].
  destruct (Hb _ _ _ _ _ E) as (rq & r0 & c & Hq & <- & <- & <- & Hr).
  destruct (env_write w y rq r0 c Hw Hq) as (-> & -> & _ & -> & ->). auto.
Qed.

(** ** Limits of the body reading, on every input *)

(** Transfer-Encoding with Content-Length: 400 (codec_impl.cc:904). *)
Theorem env_body_te_cl minor fs x b x' f :
  field_values s_transfer_encoding fs <> [] -> field_values s_content_length fs <> [] ->
  ~ EBody minor fs x b x' f.
Proof.
  intros Hte Hcl HB. inversion HB as [? ? ? _ _ _ _ Hw _ _ _ _ _ | ? ? ? ? Hte' _ _ _ _ _ _ | ? Hte' _]; subst.
  - discriminate (Hw Hcl).
  - exact (Hte Hte').
  - exact (Hte Hte').
Qed.

(** Two Content-Length pieces, equal or not: 400
    ([disallow_multiple_content_length]). *)
Theorem env_body_cl_dup minor fs x b x' f :
  1 < length (cl_pieces (field_values s_content_length fs)) ->
  field_values s_transfer_encoding fs = [] -> ~ EBody minor fs x b x' f.
Proof.
  intros Hn Hte HB. inversion HB as [? ? ? Hte' _ _ _ _ _ _ _ _ _ | ? ? ? ? _ _ _ _ Hd _ _ | ? _ Hcl]; subst.
  - exact (Hte' Hte).
  - discriminate (Hd Hn).
  - rewrite Hcl in Hn. cbn in Hn. lia.
Qed.

(** A Transfer-Encoding other than exactly chunked: 501
    (codec_impl.cc:919). *)
Theorem env_body_te_chunked minor fs x b x' f :
  field_values s_transfer_encoding fs <> [] ->
  map coding_name (list_elems (field_values s_transfer_encoding fs)) <> [s_chunked] ->
  ~ EBody minor fs x b x' f.
Proof.
  intros Hte Hc HB. inversion HB as [? ? ? _ _ _ _ _ _ Ho _ _ _ | ? ? ? ? Hte' _ _ _ _ _ _ | ? Hte' _]; subst.
  - discriminate (Ho Hc).
  - exact (Hte Hte').
  - exact (Hte Hte').
Qed.

(** ** Readings of concrete inputs *)

Lemma env_req_build x c x1 m t v minor fs x2 body x' forced :
  pline env_p PStart x = LOk c x1 -> c = m ++ SP :: t ++ SP :: v ->
  matches method_r m -> XReqLine.xtarget env_rldev t -> XReqLine.xversion env_rldev v (1, minor) ->
  XFields env_hdev env_p PFields x1 fs x2 ->
  XReqLine.xtarget_ok env_rldev env_p m t -> conn_noctl fs = true ->
  EReqBody m minor fs x2 body x' forced ->
  EnvReq x (mkRequest m t (1, minor) fs body []) x' true.
Proof.
  intros E -> Hm Ht Hv HF Htg Hc Hb.
  eapply ER_intro; [|reflexivity|exact Htg|exact Hc|exact Hb|discriminate].
  exists x, (m ++ SP :: t ++ SP :: v), x1. split; [apply XReqLine.XL_none|]. split; [exact E|].
  split; [|exact HF]. apply XReqLine.XRL_dev; assumption.
Qed.

Lemma ereq_nc m minor fs x body x' forced : bytes_eqb m s_CONNECT = false ->
  EBody minor fs x body x' forced -> EReqBody m minor fs x body x' forced.
Proof. intros H Hb. unfold EReqBody. rewrite H. exact Hb. Qed.

Lemma eb_chunked minor fs x body x' :
  field_values s_transfer_encoding fs = [s_chunked] -> field_values s_content_length fs = [] ->
  minor <> 0 -> EChunked x body x' -> EBody minor fs x body x' false.
Proof.
  intros Hte Hcl Hmin HC.
  replace false with (negb (is_nil_list (field_values s_content_length fs)) || (minor =? 0))
    by (rewrite Hcl; destruct minor; [congruence|reflexivity]).
  apply EB_chunked; rewrite ?Hte, ?te_chunked_elems.
  - discriminate.
  - discriminate.
  - constructor; [apply matchb_spec; reflexivity|constructor].
  - reflexivity.
  - intros HH; exfalso; apply HH; exact Hcl.
  - intros HH; congruence.
  - intros HH; exfalso; apply HH; reflexivity.
  - cbn. discriminate.
  - cbn. discriminate.
  - exact HC.
Qed.

Lemma eb_length minor fs v x body x' :
  field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [v] ->
  matches content_length v -> x = body ++ x' -> length body = decimal_value v ->
  EBody minor fs x body x' false.
Proof.
  intros Hte Hcl Hc Ex Hl. eapply EB_length; [exact Hte| | | | |exact Ex|exact Hl];
    rewrite Hcl, ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
  - discriminate.
  - constructor; [exact Hc|constructor].
  - constructor; [reflexivity|constructor].
  - cbn. lia.
Qed.

Lemma lenient_rejects x s : spec lenient x = OReject s -> forall p r x' c, ~ Req p x r x' c.
Proof.
  intros E p r x' c H. apply (Req_mono p lenient (profile_le_lenient p)) in H.
  destruct (spec_complete _ _ _ _ _ H) as (r' & c' & E' & _). congruence.
Qed.

Ltac xf_line n r :=
  eapply (XF_line env_hdev env_p _ _ _ n r);
  [compute; reflexivity
  |cbn [name_ok env_hdev EnvoyProfile.envoy_hdev ignore_bad_names keep_bad_names orb]; XReqLine.mtch
  |unfold value_ok; XReqLine.mtch
  |].
Ltac xf_end := apply XF_end; vm_compute; reflexivity.
Ltac rl_strict := [> compute; reflexivity | reflexivity | XReqLine.mtch | left; XReqLine.mtch
                  | left; split; [XReqLine.mtch|reflexivity] | ..].

Definition crlf : bytes := [CR; LF].

(** ** The deviations, each with a witness *)

(** D1: a bare CR before the request line is skipped
    ("\r\r\nGET / HTTP/1.1\r\n\r\n"); no RFC profile reads a head there. *)
Theorem env_d1_witness :
  EHead NgxReqLine.w_lead (NgxReqLine.get_bytes, [x2f], (1, 1)) [] []
  /\ forall p rl fs x', ~ Head p NgxReqLine.w_lead rl fs x'.
Proof.
  split; [|exact (proj2 NgxReqLine.ngx_leading_crlf_needed)].
  exists ([x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ [CR; LF; CR; LF]),
         [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31], [CR; LF].
  split; [|split; [vm_compute; reflexivity|split]].
  - apply XReqLine.XL_cr; [left; reflexivity|].
    eapply XReqLine.XL_empty; [reflexivity|vm_compute; reflexivity|apply XReqLine.XL_none].
  - apply XReqLine.XRL_rfc.
    change [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] with
      (NgxReqLine.get_bytes ++ SP :: [x2f] ++ SP :: [x48; x54; x54; x50; x2f; x31; x2e; x31]).
    apply RL_strict; XReqLine.mtch.
  - xf_end.
Qed.

(** D2: bytes between the chunk data and its CRLF are skipped
    ([strict_chunk_parsing] off).  Envoy reads the content "abc"; no RFC
    profile accepts the message. *)
Definition w_d2 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "3" ++ crlf ++ s2b "abcXX" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Theorem env_d2_witness :
  (exists r, EnvReq w_d2 r [] true /\ req_body r = s2b "abc")
  /\ forall p r x' c, ~ Req p w_d2 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (env_req_build w_d2 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") (s2b "HTTP/1.1") 1);
      rl_strict.
    + xf_line (s2b "Host") (s2b " a"). xf_line (s2b "Transfer-Encoding") (s2b " chunked"). xf_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply ereq_nc; [vm_compute; reflexivity|]. apply eb_chunked; [vm_compute; reflexivity|vm_compute; reflexivity|discriminate|].
      eapply (EC_chunk _ _ (s2b "3") [] (s2b "abc") (s2b "XX" ++ [CR])).
      * compute. reflexivity.
      * XReqLine.mtch.
      * left. reflexivity.
      * vm_compute. lia.
      * reflexivity.
      * cbn. intuition discriminate.
      * reflexivity.
      * eapply (EC_last _ _ (s2b "0") [] []); [compute; reflexivity|XReqLine.mtch|left; reflexivity|xf_end].
  - reflexivity.
Qed.

(** D3: a lone CR inside a value is removed and the value runs on.  In
    "Content-Length: 1\r2" Envoy reads the length 12 and takes 12 bytes
    of content; an RFC receiver rejects the CR or reads it as SP, and
    "1 2" is not a length: no RFC profile accepts the message. *)
Definition w_d3 : bytes :=
  s2b "POST /x HTTP/1.1" ++ crlf ++ s2b "Host: a" ++ crlf ++
  s2b "Content-Length: 1" ++ [CR] ++ s2b "2" ++ crlf ++ crlf ++ s2b "abcdefghijkl".

Theorem env_d3_witness :
  (exists r, EnvReq w_d3 r [] true /\ req_body r = s2b "abcdefghijkl")
  /\ forall p r x' c, ~ Req p w_d3 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (env_req_build w_d3 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") (s2b "HTTP/1.1") 1);
      rl_strict.
    + xf_line (s2b "Host") (s2b " a").
      eapply (XF_xline env_hdev env_p _ _ _ _ (s2b "Content-Length") (s2b " 1" ++ [CR] ++ s2b "2")).
      * reflexivity.
      * compute. reflexivity.
      * apply FO_none.
      * cbn [name_ok env_hdev EnvoyProfile.envoy_hdev ignore_bad_names keep_bad_names orb]. XReqLine.mtch.
      * unfold value_ok. XReqLine.mtch.
      * xf_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply ereq_nc; [vm_compute; reflexivity|].
      apply (eb_length _ _ (s2b "12") _ (s2b "abcdefghijkl") []);
        [vm_compute; reflexivity|vm_compute; reflexivity|XReqLine.mtch|reflexivity|reflexivity].
  - reflexivity.
Qed.

(** D4: an obs-fold continuation is appended with its leading HTAB.
    Envoy reads "X: 1" CRLF HTAB "2" as the value "1" HTAB "2"; the
    profile's own reading (and every RFC reading) replaces the fold by
    SP. *)
Definition w_d4 : bytes :=
  s2b "GET / HTTP/1.1" ++ crlf ++ s2b "Host: a" ++ crlf ++ s2b "X: 1" ++ crlf ++
  [HTAB] ++ s2b "2" ++ crlf ++ crlf.

Theorem env_d4_witness :
  (exists r, EnvReq w_d4 r [] true /\
     field_values (s2b "x") (req_fields r) = [s2b "1" ++ HTAB :: s2b "2"])
  /\ (exists r c, spec env_p w_d4 = OAccept r [] c /\ field_values (s2b "x") (req_fields r) = [s2b "1 2"]).
Proof.
  split; [|eexists; eexists; split; vm_compute; reflexivity].
  eexists. split.
  - eapply (env_req_build w_d4 (s2b "GET / HTTP/1.1") _ (s2b "GET") (s2b "/") (s2b "HTTP/1.1") 1);
      rl_strict.
    + xf_line (s2b "Host") (s2b " a").
      eapply (XF_xline env_hdev env_p _ _ _ _ (s2b "X") (s2b " 1")).
      * reflexivity.
      * compute. reflexivity.
      * eapply (FO_more env_hdev env_p _ _ _ HTAB (s2b "2"));
          [reflexivity|compute; reflexivity|reflexivity|apply FO_none].
      * cbn [name_ok env_hdev EnvoyProfile.envoy_hdev ignore_bad_names keep_bad_names orb]. XReqLine.mtch.
      * unfold value_ok. XReqLine.mtch.
      * xf_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply ereq_nc; [vm_compute; reflexivity|]. apply EB_none; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

(** D5: a chunk extension that is not [chunk-ext] ("3 " with a space and
    nothing after it) is skipped; no RFC profile accepts the message. *)
Definition w_d5 : bytes :=
  NgxReq.req_of ["POST /x HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "3 " ++ crlf ++ s2b "abc" ++ crlf ++ s2b "0" ++ crlf ++ crlf).

Theorem env_d5_witness :
  (exists r, EnvReq w_d5 r [] true /\ req_body r = s2b "abc")
  /\ forall p r x' c, ~ Req p w_d5 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (env_req_build w_d5 (s2b "POST /x HTTP/1.1") _ (s2b "POST") (s2b "/x") (s2b "HTTP/1.1") 1);
      rl_strict.
    + xf_line (s2b "Host") (s2b " a"). xf_line (s2b "Transfer-Encoding") (s2b " chunked"). xf_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply ereq_nc; [vm_compute; reflexivity|]. apply eb_chunked; [vm_compute; reflexivity|vm_compute; reflexivity|discriminate|].
      eapply (EC_chunk _ _ (s2b "3") [SP] (s2b "abc") [CR]).
      * compute. reflexivity.
      * XReqLine.mtch.
      * right. exists SP, []. split; [reflexivity|split; [reflexivity|constructor]].
      * vm_compute. lia.
      * reflexivity.
      * cbn. intuition discriminate.
      * reflexivity.
      * eapply (EC_last _ _ (s2b "0") [] []); [compute; reflexivity|XReqLine.mtch|left; reflexivity|xf_end].
  - reflexivity.
Qed.

(** D6: two Host lines are taken (and forwarded as one Host value); RFC
    9110 §7.2 makes the request invalid, no RFC profile accepts it. *)
Definition w_d6 : bytes := NgxReq.req_of ["GET / HTTP/1.1"; "Host: a"; "Host: b"] [].

Theorem env_d6_witness :
  (exists r, EnvReq w_d6 r [] true /\ field_values s_host (req_fields r) = [s2b "a"; s2b "b"])
  /\ forall p r x' c, ~ Req p w_d6 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (env_req_build w_d6 (s2b "GET / HTTP/1.1") _ (s2b "GET") (s2b "/") (s2b "HTTP/1.1") 1);
      rl_strict.
    + xf_line (s2b "Host") (s2b " a"). xf_line (s2b "Host") (s2b " b"). xf_end.
    + left. vm_compute. reflexivity.
    + vm_compute. reflexivity.
    + apply ereq_nc; [vm_compute; reflexivity|]. apply EB_none; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

(** D7: a target byte outside RFC 3986 ("/w[").  The target is opaque to
    the framing ([env_write] covers every visible target); no RFC profile
    accepts it. *)
Definition w_d7 : bytes := NgxReq.req_of ["GET /w[ HTTP/1.1"; "Host: a"] [].

Theorem env_d7_witness :
  (exists r, EnvReq w_d7 r [] true /\ req_target r = s2b "/w[")
  /\ forall p r x' c, ~ Req p w_d7 r x' c.
Proof.
  split; [|apply (lenient_rejects _ 400); vm_compute; reflexivity].
  eexists. split.
  - eapply (env_req_build w_d7 (s2b "GET /w[ HTTP/1.1") _ (s2b "GET") (s2b "/w[") (s2b "HTTP/1.1") 1).
    + compute. reflexivity.
    + reflexivity.
    + XReqLine.mtch.
    + right. split; [left; reflexivity|split; [discriminate|reflexivity]].
    + left. split; [XReqLine.mtch|reflexivity].
    + xf_line (s2b "Host") (s2b " a"). xf_end.
    + right. right. split; [left; reflexivity|split; vm_compute; reflexivity].
    + vm_compute. reflexivity.
    + apply ereq_nc; [vm_compute; reflexivity|]. apply EB_none; vm_compute; reflexivity.
  - reflexivity.
Qed.

(** The request-line entries [Schema] lists for Envoy, each witnessed by
    this model ([Schema.envoy_lead_dev], [Schema.envoy_reqline_dev]). *)
Theorem envoy_reqline_dev_witnessed :
  (forall d, In d Schema.envoy_lead_dev -> d = SkipBareCr /\
     ltac:(let t := type of env_d1_witness in exact t))
  /\ (forall d, In d Schema.envoy_reqline_dev -> d = TargetExtraBytes /\
     ltac:(let t := type of env_d7_witness in exact t)).
Proof.
  split; intros d H; destruct H as [<-|[]]; split; try reflexivity.
  - exact env_d1_witness.
  - exact env_d7_witness.
Qed.
