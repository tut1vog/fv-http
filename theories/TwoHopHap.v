(** * HAProxy as the back end of two hops: the header section it sees

    [TwoHop] compares what a back end reads with what the front end
    wrote, header section included, for RFC back ends and nginx.  Here the
    back end is HAProxy's request model [HapReq.hap_req] (the model the C
    proof in [haproxy-c/h1] is about).  Behind any front end whose writes
    are [qw_ok_ctl] (nginx, HAProxy, the browser, Pingora, Envoy with an
    RFC target):

    - [ffaithful_hap]: HAProxy's field list is the written list folded
      through [index_all] (the per-field checks of
      [h1_headers_to_hdr_list]), and nothing else: the Host it would add
      from an absolute-form target is never added, because the front end
      wrote exactly one Host.
    - [two_hop_hap_no_hv]: every field HAProxy sees has the name of a field
      the front end wrote.  H-V is impossible.
    - [two_hop_hap_values]: for a name without '_' other than
      Content-Length, Connection and Upgrade (the three fields whose value
      HAProxy rewrites: the number kept, the connection options it
      consumes), HAProxy sees the written values, in order; Host and
      Transfer-Encoding included.  A name with '_' is hidden.
    - [hap_vh]: so the only V-H is the '_' filter: a front end that
      forwards [X_A: 1] has it seen by an RFC back end and not by HAProxy. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Prefix Stream H1Ser FwdSer ReqFwd Pair Ambiguity ReqFwdDev HapReqLine HapHeaders HapChunked HapReq TwoHop.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition fbe_hap : fbackend := fun x =>
  match hap_req x with
  | RAccept m u v fs b _ r _ => Some ((m, u, fs, b), r)
  | _ => None
  end.

(** ** [index_all] keeps names, and the values of the plain fields *)

Lemma has_us_lower n : has_us (lower n) = has_us n.
Proof.
  unfold has_us, lower. induction n as [|b n IH]; [reflexivity|]. cbn [map existsb].
  rewrite IH. f_equal. destruct b; reflexivity.
Qed.

Lemma beq_refl u : bytes_eqb u u = true.
Proof. apply bytes_eqb_eq; reflexivity. Qed.

Lemma fv_app n0 a b : field_values n0 (a ++ b) = field_values n0 a ++ field_values n0 b.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma fv_cons n0 f l : field_values n0 (f :: l) = field_values n0 [f] ++ field_values n0 l.
Proof. exact (fv_app n0 [f] l). Qed.

Lemma fv_one n0 n a : field_values n0 [(n, a)] = if bytes_eqb (lower n) n0 then [a] else [].
Proof. unfold field_values. cbn. unfold lower. destruct (bytes_eqb (map lower_byte n) n0); reflexivity. Qed.

Lemma index_names tlr s n v s' o : index tlr s (n, v) = Some (s', o) -> Forall (fun g => fst g = n) o.
Proof.
  unfold index. intros H.
  repeat match type of H with
  | context [if ?c then _ else _] => destruct c
  | context [match ?e with _ => _ end] => destruct e
  end;
  try discriminate H; injection H as _ <-; repeat constructor.
Qed.

Lemma index_all_names tlr fs : forall s s' out, index_all tlr s fs = Some (s', out) ->
  forall g, In g out -> exists f, In f fs /\ fst g = fst f.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out H g Hg; cbn [index_all] in H.
  - injection H as _ <-. destruct Hg.
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:E1; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out2]|] eqn:E2; [|discriminate].
    injection H as _ <-. apply in_app_or in Hg as [Hg|Hg].
    + pose proof (index_names _ _ _ _ _ _ E1) as Hn. rewrite Forall_forall in Hn.
      exists (n, v). split; [left; reflexivity|]. exact (Hn g Hg).
    + destruct (IH _ _ _ E2 g Hg) as (f & Hf & Hfg). exists f. split; [right; exact Hf|exact Hfg].
Qed.

Lemma fv_nil_out tlr fs s s' out n0 :
  index_all tlr s fs = Some (s', out) -> field_values n0 fs = [] -> field_values n0 out = [].
Proof.
  intros H Hn. unfold field_values in *.
  destruct (filter (fun f => bytes_eqb (lower (fst f)) n0) out) as [|g gs] eqn:E; [reflexivity|].
  exfalso. assert (Hg : In g (filter (fun f => bytes_eqb (lower (fst f)) n0) out)) by (rewrite E; left; reflexivity).
  apply filter_In in Hg as [Hg Hb].
  destruct (index_all_names _ _ _ _ _ H g Hg) as (f & Hf & Hfg).
  assert (Hf' : In f (filter (fun f => bytes_eqb (lower (fst f)) n0) fs)) by (apply filter_In; rewrite <- Hfg; auto).
  destruct (filter (fun f => bytes_eqb (lower (fst f)) n0) fs); [destruct Hf'|discriminate].
Qed.

(** A plain name: not one of the fields [index] rewrites or checks. *)
Definition plain (n0 : bytes) : Prop :=
  has_us n0 = false /\ n0 <> s_content_length /\ n0 <> s_connection /\ n0 <> s_upgrade /\ n0 <> s_host.

Lemma ieq_spec n c : ieq n c = bytes_eqb (lower n) c.
Proof. reflexivity. Qed.

Lemma index_plain tlr s n v s' o n0 :
  index tlr s (n, v) = Some (s', o) -> plain n0 -> field_values n0 o = field_values n0 [(n, v)].
Proof.
  intros H (Hu & Hcl & Hcn & Hup & Hh). rewrite fv_one.
  destruct (bytes_eqb (lower n) n0) eqn:En.
  - apply bytes_eqb_eq in En. subst n0.
    unfold index in H. rewrite <- has_us_lower, Hu in H. rewrite !ieq_spec in H.
    destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Ete.
    + destruct (te_parse s v); [|discriminate]. injection H as _ <-. rewrite fv_one, beq_refl. reflexivity.
    + destruct (bytes_eqb (lower n) s_content_length) eqn:Ecl; [apply bytes_eqb_eq in Ecl; contradiction|].
      destruct (bytes_eqb (lower n) s_connection) eqn:Ecn; [apply bytes_eqb_eq in Ecn; contradiction|].
      destruct (bytes_eqb (lower n) s_upgrade) eqn:Eup; [apply bytes_eqb_eq in Eup; contradiction|].
      destruct (bytes_eqb (lower n) s_host) eqn:Eh; [apply bytes_eqb_eq in Eh; contradiction|].
      rewrite andb_false_r in H. injection H as _ <-. rewrite fv_one, beq_refl. reflexivity.
  - pose proof (index_names _ _ _ _ _ _ H) as Hn. clear H.
    unfold field_values. induction Hn as [|[a b] o Ha _ IH]; [reflexivity|].
    cbn [fst] in Ha. subst a. cbn [filter fst]. rewrite En. exact IH.
Qed.

Theorem index_all_plain tlr fs : forall s s' out n0,
  index_all tlr s fs = Some (s', out) -> plain n0 -> field_values n0 out = field_values n0 fs.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out n0 H Hp; cbn [index_all] in H.
  - injection H as _ <-. reflexivity.
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:E1; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out2]|] eqn:E2; [|discriminate].
    injection H as _ <-. rewrite fv_app, fv_cons, (index_plain _ _ _ _ _ _ _ E1 Hp), (IH _ _ _ _ E2 Hp).
    reflexivity.
Qed.

(** A name with '_' is dropped. *)
Theorem index_all_us tlr fs : forall s s' out n0,
  index_all tlr s fs = Some (s', out) -> has_us n0 = true -> field_values n0 out = [].
Proof.
  intros s s' out n0 H Hu. unfold field_values.
  destruct (filter (fun f => bytes_eqb (lower (fst f)) n0) out) as [|g gs] eqn:E; [reflexivity|].
  exfalso. assert (Hg : In g (filter (fun f => bytes_eqb (lower (fst f)) n0) out)) by (rewrite E; left; reflexivity).
  apply filter_In in Hg as [Hg Hb]. apply bytes_eqb_eq in Hb.
  clear E gs. revert s s' out H Hg.
  induction fs as [|[n v] fs IH]; intros s s' out H Hg; cbn [index_all] in H.
  - injection H as _ <-. destruct Hg.
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:E1; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out2]|] eqn:E2; [|discriminate].
    injection H as _ <-. apply in_app_or in Hg as [Hg|Hg]; [|exact (IH _ _ _ E2 Hg)].
    pose proof (index_names _ _ _ _ _ _ E1) as Hn. rewrite Forall_forall in Hn. pose proof (Hn g Hg) as Hgn.
    unfold index in E1. rewrite <- has_us_lower, <- Hgn, Hb, Hu in E1. injection E1 as _ <-. destruct Hg.
Qed.

(** ** Host *)

Lemma te_loop_host f : forall s v s', te_loop f s v = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  induction f as [|f IH]; intros s v s' H; cbn [te_loop] in H; [injection H as <-; auto|].
  destruct v as [|c v]; [injection H as <-; auto|].
  destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve false false (c :: v)) as [w r].
  destruct r as [|b [|b' r]]; try discriminate;
  (destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; [|discriminate];
   apply IH in H; rewrite (proj1 H), (proj2 H);
   unfold te_word in Ew; repeat match type of Ew with context [if ?c then _ else _] => destruct c end;
   try discriminate; injection Ew as <-; auto).
Qed.

Lemma te_parse_host s v s' : te_parse s v = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof. unfold te_parse. destruct (is_nil v); [discriminate|]. intros H. apply te_loop_host in H. exact H. Qed.

(** An [index] step on a field that is not Host keeps [ix_host]; on Host
    (request direction) it leaves [ix_host] set. *)
Lemma index_host tlr s n v s' o :
  index tlr s (n, v) = Some (s', o) -> ix_resp s' = ix_resp s /\
  (bytes_eqb (lower n) s_host = false -> ix_host s' = ix_host s) /\
  (bytes_eqb (lower n) s_host = true -> ix_resp s = false -> ix_host s' <> None) /\
  (ix_host s <> None -> ix_host s' <> None).
Proof.
  intros H. unfold index in H. rewrite !ieq_spec in H.
  destruct (has_us n) eqn:Hu.
  { injection H as <- _. repeat split; auto. intros Eh. apply bytes_eqb_eq in Eh.
    rewrite <- has_us_lower, Eh in Hu. discriminate. }
  destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:Ete.
  { destruct (te_parse s v) as [s1|] eqn:Et; [|discriminate]. injection H as <- _.
    apply te_parse_host in Et as [-> ->]. repeat split; auto.
    intros Eh. apply bytes_eqb_eq in Eh. rewrite Eh in Ete. discriminate. }
  destruct (bytes_eqb (lower n) s_content_length) eqn:Ecl.
  { assert (Eh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in Ecl; rewrite Ecl; reflexivity).
    destruct (cl_parse (ix_clen s) v) as [[[cl w] [|]]|]; try discriminate; injection H as <- _;
      repeat split; auto; rewrite Eh; discriminate. }
  destruct (bytes_eqb (lower n) s_connection) eqn:Ecn.
  { assert (Eh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in Ecn; rewrite Ecn; reflexivity).
    destruct (is_nil (snd (conn_parse (negb tlr) s v))); unfold conn_parse in H; cbn [fst snd] in H;
      destruct (is_nil _); injection H as <- _; repeat split; auto; rewrite Eh; discriminate. }
  destruct (bytes_eqb (lower n) s_upgrade) eqn:Eup.
  { assert (Eh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in Eup; rewrite Eup; reflexivity).
    unfold upg_parse in H. destruct (is_nil _); injection H as <- _; repeat split; auto; rewrite Eh; discriminate. }
  destruct (negb (ix_resp s) && bytes_eqb (lower n) s_host) eqn:Eh.
  - apply andb_true_iff in Eh as [Er Eh]. rewrite Eh.
    destruct (ix_host s) as [h|] eqn:Ehs.
    + destruct (ieq2 v h); [|discriminate]. injection H as <- _. rewrite Ehs. repeat split; auto; discriminate.
    + destruct (auth_forbidden v); [discriminate|]. injection H as <- _. cbn. repeat split; auto; discriminate.
  - injection H as <- _. repeat split; auto. intros Eh' Er. rewrite Er, Eh' in Eh. discriminate.
Qed.

Lemma index_all_resp tlr fs : forall s s' out, index_all tlr s fs = Some (s', out) -> ix_resp s' = ix_resp s.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out H; cbn [index_all] in H.
  - injection H as <- _. reflexivity.
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:E1; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out2]|] eqn:E2; [|discriminate].
    injection H as <- _. rewrite (IH _ _ _ E2). exact (proj1 (index_host _ _ _ _ _ _ E1)).
Qed.

Lemma index_all_host_set tlr fs : forall s s' out, index_all tlr s fs = Some (s', out) ->
  ix_resp s = false -> (field_values s_host fs <> [] \/ ix_host s <> None) -> ix_host s' <> None.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out H Hr Hh; cbn [index_all] in H.
  - injection H as <- _. destruct Hh as [Hh|Hh]; [exfalso; apply Hh; reflexivity|exact Hh].
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:E1; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out2]|] eqn:E2; [|discriminate].
    injection H as <- _. destruct (index_host _ _ _ _ _ _ E1) as (Er & Hk & Hs & Hp).
    apply (IH _ _ _ E2); [rewrite Er; exact Hr|].
    rewrite fv_cons, fv_one in Hh. destruct (bytes_eqb (lower n) s_host) eqn:En.
    + right. exact (Hs eq_refl Hr).
    + cbn [app] in Hh. destruct Hh as [Hh|Hh]; [left; exact Hh|right; exact (Hp Hh)].
Qed.

(** At most one Host: HAProxy keeps it. *)
Theorem index_all_host tlr fs : forall s s' out,
  index_all tlr s fs = Some (s', out) -> ix_resp s = false -> ix_host s = None ->
  length (field_values s_host fs) <= 1 -> field_values s_host out = field_values s_host fs.
Proof.
  induction fs as [|[n v] fs IH]; intros s s' out H Hr Hn Hl; cbn [index_all] in H.
  - injection H as _ <-. reflexivity.
  - destruct (index tlr s (n, v)) as [[s1 o]|] eqn:E1; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out2]|] eqn:E2; [|discriminate].
    injection H as _ <-. destruct (index_host _ _ _ _ _ _ E1) as (Er & Hk & _ & _).
    rewrite fv_app, fv_cons. rewrite fv_cons, fv_one in Hl.
    destruct (bytes_eqb (lower n) s_host) eqn:En.
    + cbn [app length] in Hl.
      assert (Hrest : field_values s_host fs = []) by (destruct (field_values s_host fs); [reflexivity|cbn in Hl; lia]).
      rewrite (fv_nil_out _ _ _ _ _ _ E2 Hrest), Hrest, app_nil_r, fv_one, En.
      unfold index in E1. rewrite !ieq_spec in E1. apply bytes_eqb_eq in En.
      assert (Hu : has_us n = false) by (rewrite <- has_us_lower, En; reflexivity).
      rewrite Hu, En, Hr, Hn in E1. cbn in E1.
      destruct (auth_forbidden v); [discriminate|]. injection E1 as _ <-. rewrite fv_one, En, beq_refl. reflexivity.
    + rewrite (IH _ _ _ E2); [| rewrite Er; exact Hr | rewrite (Hk eq_refl); exact Hn | exact Hl].
      f_equal. rewrite fv_one, En.
      pose proof (index_names _ _ _ _ _ _ E1) as Hns. unfold field_values. clear E1 E2.
      induction Hns as [|[a b] o Ha _ IH2]; [reflexivity|]. cbn [fst] in Ha. subst a. cbn [filter fst]. rewrite En. exact IH2.
Qed.

(** ** The field list HAProxy reads behind a front end *)

Definition hview_rel (seen written : list field) : Prop :=
  exists s, index_all false ix0 written = Some (s, seen).

Lemma uri_check_host mt u h addh : uri_check mt u (Some h) = Some addh -> addh = [].
Proof.
  unfold uri_check. destruct u as [|c u]; [discriminate|].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
  try (destruct mt); intros H; try discriminate; try (injection H as <-; reflexivity).
  all: repeat match type of H with context [match ?e with _ => _ end] => destruct e end;
       try discriminate; injection H as <-; reflexivity.
Qed.

Lemma host_ok_one fs : host_ok 1 fs = true -> length (field_values s_host fs) = 1.
Proof.
  unfold host_ok. rewrite !andb_true_iff. intros [[_ H] _]. cbn [Nat.eqb orb] in H. apply Nat.eqb_eq in H. exact H.
Qed.

Lemma ffaithful_hap : ffaithful_on qw_ok_ctl hview_rel fbe_hap.
Proof.
  split; [vm_compute; reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold fbe_hap, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (hap_req (qser hx m t fs fr body ++ y)) as [m' u' v' fs' b' tr' r' c'| |] eqn:E; try exact I.
  pose proof (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr) as HR.
  destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ E HR) as (Hm & Ht & Hb & Hr). cbn in Hm, Ht, Hb. subst.
  assert (Hh1 : length (field_values s_host fs) = 1).
  { unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [[_ Hho] _]. exact (host_ok_one _ Hho). }
  unfold hap_req in E.
  destruct (hap_reqline _) as [[[m0 u0] v0] x1| |] eqn:Erl; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:Eh; try discriminate.
  destruct (uri_check (find_meth m0) u0 (ix_host s)) as [addh|] eqn:Eu; [|discriminate].
  assert (Hfs : fs' = fs0 ++ addh).
  { repeat match type of E with
      | context [if ?c then _ else _] => destruct c; try discriminate
      | context [match ?e with _ => _ end] => destruct e; try discriminate
      end; injection E; intros; subst; reflexivity. }
  apply hap_reqline_refines in Erl.
  destruct (hap_fields_back false _ x1 ix0 [] s fs0 x2 Eh) as (fsH & out & HX & Hi & Eout).
  inversion HR as [x0 mq tq maj minor fsq x1q body0 trq x' forced close Hhead Hmaj Htq Hhq _ Hb0 Hcl]; subst.
  destruct (hap_rl_agree _ _ _ _ _ _ _ fs x1q Erl Hhead) as (_ & _ & _ & HF).
  destruct (hap_det _ false _ fsH _ HX None true fs x1q HF) as (o & Ho & Efs & _).
  injection Ho as <-. cbn [app] in Efs. subst fsH.
  cbn [req_fields rev app] in *.
  assert (Hs : ix_host s <> None).
  { apply (index_all_host_set _ _ _ _ _ Hi); [reflexivity|]. left. intros E0. rewrite E0 in Hh1. discriminate. }
  destruct (ix_host s) as [h|] eqn:Ehs; [|contradiction].
  rewrite (uri_check_host _ _ _ _ Eu), app_nil_r.
  split; [|reflexivity]. cbn. repeat split; try reflexivity. exists s. exact Hi.
Qed.

(** ** The two-hop statements *)

Theorem two_hop_hap_no_hv fuel ws :
  Forall qw_ok_ctl ws ->
  exists k, k <= length ws /\
    Forall2 (fun v w => forall f, In f (seen_fields v) -> exists g, In g (qw_fs w) /\ fst f = fst g)
      (fbe_stream fbe_hap fuel (qstream ws)) (firstn k ws).
Proof.
  intros H. destruct (fbe_stream_prefix _ _ _ fuel ws ffaithful_hap H) as (k & Hk & HF).
  exists k. split; [exact Hk|]. eapply Forall2_impl; [|exact HF].
  intros v w Hs f Hf. apply sees_fields in Hs. destruct Hs as (s & Hi).
  exact (index_all_names _ _ _ _ _ Hi f Hf).
Qed.

Theorem two_hop_hap_values fuel ws :
  Forall qw_ok_ctl ws ->
  exists k, k <= length ws /\
    Forall2 (fun v w =>
               (forall n, plain n -> field_values n (seen_fields v) = field_values n (qw_fs w)) /\
               field_values s_host (seen_fields v) = field_values s_host (qw_fs w) /\
               (forall n, has_us n = true -> field_values n (seen_fields v) = []))
      (fbe_stream fbe_hap fuel (qstream ws)) (firstn k ws).
Proof.
  intros H. destruct (fbe_stream_prefix _ _ _ fuel ws ffaithful_hap H) as (k & Hk & HF).
  exists k. split; [exact Hk|].
  assert (Hw : forall w, In w (firstn k ws) -> qw_ok_ctl w).
  { intros w Hin. rewrite Forall_forall in H. apply H. exact (in_firstn _ _ _ Hin). }
  revert HF Hw. generalize (firstn k ws) (fbe_stream fbe_hap fuel (qstream ws)).
  intros l vs HF. induction HF as [|v w vs0 l0 Hs _ IH]; intros Hw; constructor.
  - apply sees_fields in Hs. destruct Hs as (s & Hi).
    pose proof (Hw w (or_introl eq_refl)) as (_ & Hok & _).
    unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [[_ Hho] _].
    pose proof (host_ok_one _ Hho) as H1.
    split; [intros n Hn; exact (index_all_plain _ _ _ _ _ _ Hi Hn)|split].
    + apply (index_all_host _ _ _ _ _ Hi); [reflexivity|reflexivity|lia].
    + intros n Hn. exact (index_all_us _ _ _ _ _ _ Hi Hn).
  - apply IH. intros w' Hin. apply Hw. right. exact Hin.
Qed.

(** The front end of [TwoHop.hap_ngx_vh] forwards [X_A: 1]; HAProxy behind
    it hides the field, an RFC back end sees it. *)
Theorem hap_vh :
  field_values (s2b "x_a") (qw_fs vh_w) = [s2b "1"] /\
  map (fun v => field_values (s2b "x_a") (seen_fields v)) (fbe_stream fbe_hap 2 (qstream [vh_w])) = [[]] /\
  map (fun v => field_values (s2b "x_a") (seen_fields v)) (fbe_stream (fbe_spec strict) 2 (qstream [vh_w])) =
    [[s2b "1"]].
Proof. split; [|split]; vm_compute; reflexivity. Qed.
