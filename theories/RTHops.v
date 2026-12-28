(** * RT-II: each hop of a right gateway, at every moment

    [hop_b]: on the HTTP/1.1 connection both ends hold the same messages
    at the same octets, in one order: the observation of the hop is well
    formed and has no conflict.  This is for every request that REF's
    client can ask and every order of moves; it needs the gateway to be a
    right one only because the client's part of the other hop does.

    [hop_a]: the same for the HTTP/2 connection, from [RTWay.exec_way].

    Both are statements about every moment of an execution, finished or
    not.  What a finished one adds is in [RTRight]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HFUri HFClientConn HFServerConn HFConn HFSeq RefClient RefServer XOne XOneView XOneH1B XTwo RefH2Watch RefH2Run RTSys RTObs RTGen RTConv RTProxy RTWay.
From FvHttp Require Import HFH2AuditSession XOneH2.
From FvHttp Require HFH2Control RefH2Pair RefH2Notes RefH2Safe HFH2Frames HFH2State HFH2Message XH2 H1Joint SMCore XOneH13 XOneH1Ex HFMulti RefH2 RefH2Duo RefBridge SNTarget XRun.
Import ListNotations String.StringSyntax.
Local Abbreviation U := HFUri.B.
Local Abbreviation Client := HFH2Control.Client.
Local Abbreviation Server := HFH2Control.Server.
Local Abbreviation project := HFH2Frames.project.
Local Abbreviation content_of := RefH2Safe.content_of.
Local Abbreviation length := List.length.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Local Abbreviation span := RTSys.span.
Local Abbreviation rowt := ((nat * nat) * option nat * hv)%type.

(** ** One direction of the HTTP/1.1 connection *)
Record On (l : list rowt) (m : list (nat * span)) (N : nat) : Prop := {
  on_rows : map at_ l = map key_of m; on_keys : map fst m = seq 0 N; on_full : full_spans m; on_chain : exists c, chain 0 m c }.
Lemma map_at {A B} (f : A -> B) l n z : nth_error (map f l) n = Some z -> exists x, nth_error l n = Some x /\ f x = z.
Proof. rewrite nth_error_map. destruct (nth_error l n) as [x|]; [|intros E; discriminate E]. intros [= <-]. eauto. Qed.
Lemma on_nth l m N n x : On l m N -> nth_error l n = Some x -> bkey x = Some n /\ nth_error m n = Some (n, bsp x) /\ n < N.
Proof.
  intros [R K _ _] E. pose proof (map_nth_error at_ _ _ E) as A. rewrite R, nth_error_map in A. destruct (nth_error m n) as [[j s]|] eqn:M; [|discriminate A]. unfold at_, key_of in A. cbn [option_map fst snd] in A. injection A as A1 A2. subst s.
  pose proof (map_nth_error fst _ _ M) as B. rewrite K in B. cbn in B. assert (L : n < N) by (rewrite <- (length_seq N 0); apply nth_error_Some; congruence).
  rewrite (nth_error_nth' _ 0), seq_nth in B by (rewrite ?length_seq; exact L). injection B as <-. cbn in A1. auto.
Qed.
Lemma on_length l m N : On l m N -> length l = N.
Proof. intros [R K _ _]. rewrite <- (length_map at_), R, length_map, <- (length_map fst), K. apply length_seq. Qed.
Lemma chain_apart m : forall a c, chain a m c -> forall i j x y, i < j -> nth_error m i = Some x -> nth_error m j = Some y -> snd (snd x) <= fst (snd y).
Proof.
  assert (G : forall m a c, chain a m c -> forall j y, nth_error m j = Some y -> a <= fst (snd y)).
  { clear. induction m as [|[i [u v]] m IH]; intros a c C j y E; [destruct j; discriminate|]. destruct C as (-> & L & C). destruct j as [|j]; cbn in E; [injection E as <-; cbn; lia|]. specialize (IH _ _ C _ _ E). lia. }
  induction m as [|[k [u v]] m IH]; intros a c C i j x y L X Y; [destruct i; discriminate|]. destruct C as (-> & L1 & C). destruct j as [|j]; [lia|]. destruct i as [|i]; cbn in X, Y.
  - injection X as <-. exact (G _ _ _ C _ _ Y).
  - exact (IH _ _ C i j _ _ ltac:(lia) X Y).
Qed.
Lemma on_seq l m N : On l m N -> Seq (map bsp l).
Proof.
  intros H. destruct (on_chain _ _ _ H) as (c & C). assert (G : forall i, i < length (map bsp l) -> exists x, nth_error l i = Some x /\ nth i (map bsp l) (0, 0) = bsp x).
  { intros i L. rewrite length_map in L. destruct (nth_error l i) as [x|] eqn:E; [|apply nth_error_None in E; lia]. exists x. split; [reflexivity|]. exact (nth_error_nth _ _ _ (map_nth_error bsp _ _ E)). }
  split.
  - intros i j L M. destruct (G i ltac:(lia)) as (x & X & ->). destruct (G j M) as (y & Y & ->). destruct (on_nth _ _ _ _ _ H X) as (_ & A & _). destruct (on_nth _ _ _ _ _ H Y) as (_ & B & _).
    exact (chain_apart _ _ _ C _ _ _ _ L A B).
  - intros j L. destruct (G j L) as (x & X & ->). destruct (on_nth _ _ _ _ _ H X) as (_ & A & _). apply nth_error_In in A. destruct (bsp x) as [a b]. exact (on_full _ _ _ H _ _ _ A).
Qed.
Section Way.
Variables (wl rl : list rowt) (mw mr : list (nat * span)) (nw nr : nat) (cw cr : bool).
Hypothesis W : On wl mw nw.
Hypothesis R : On rl mr nr.
Hypothesis Ahead : exists z, mw = mr ++ z.
Let b := BDir wl rl None cw cr.
Let d := xdir b.
Lemma way_w y : In y (w d) <-> exists n x, nth_error wl n = Some x /\ y = Wr (0, n) (Some n) (bval x).
Proof.
  cbn. rewrite in_map_iff. split.
  - intros ([n x] & <- & I). apply indexed_nth in I. exists n, x. split; [exact I|]. cbn. now rewrite (proj1 (on_nth _ _ _ _ _ W I)).
  - intros (n & x & E & ->). exists (n, x). split; [cbn; now rewrite (proj1 (on_nth _ _ _ _ _ W E))|]. exact (indexed_has _ _ _ E).
Qed.
Lemma way_both n x : nth_error rl n = Some x -> exists y, nth_error wl n = Some y /\ bsp y = bsp x /\ srcof wl (bsp x) = Some (0, n).
Proof.
  intros E. destruct (on_nth _ _ _ _ _ R E) as (_ & M & _). destruct Ahead as (z & A). assert (M' : nth_error mw n = Some (n, bsp x)) by (rewrite A, nth_error_app1; [exact M|apply nth_error_Some; congruence]).
  pose proof (map_nth_error key_of _ _ M') as K. rewrite <- (on_rows _ _ _ W) in K. apply map_at in K as (y & Y & K). exists y. split; [exact Y|]. unfold at_, key_of in K. cbn [option_map fst snd] in K. injection K as _ K. split; [exact K|].
  destruct (on_chain _ _ _ W) as (c & C). exact (source_at _ _ _ _ _ (spans_of _ _ (on_rows _ _ _ W)) (on_keys _ _ _ W) (chain_once _ _ _ C (on_full _ _ _ W)) (nth_error_In _ _ M')).
Qed.
Lemma way_r v : In v (r d) <-> exists n x, nth_error rl n = Some x /\ v = Rd n (Some n) (Some (0, n)) (bval x).
Proof.
  cbn. rewrite app_nil_r, in_map_iff. split.
  - intros ([n x] & <- & I). apply indexed_nth in I. exists n, x. split; [exact I|]. cbn. destruct (way_both _ _ I) as (_ & _ & _ & S). now rewrite (proj1 (on_nth _ _ _ _ _ R I)), S.
  - intros (n & x & E & ->). exists (n, x). destruct (way_both _ _ E) as (_ & _ & _ & S). split; [cbn; now rewrite (proj1 (on_nth _ _ _ _ _ R E)), S|]. exact (indexed_has _ _ _ E).
Qed.
Lemma indexed_keys {A} (l : list A) : map fst (indexed l) = seq 0 (length l).
Proof. unfold indexed. generalize 0. induction l as [|a l IH]; intros k; [reflexivity|]. cbn. now rewrite IH. Qed.
Lemma way_wkeys k : In k (wkeys d) <-> k < nw.
Proof.
  unfold wkeys. rewrite somes_in, in_map_iff. split.
  - intros (y & K & I). apply way_w in I as (n & x & E & ->). cbn in K. injection K as <-. exact (proj2 (proj2 (on_nth _ _ _ _ _ W E))).
  - intros L. rewrite <- (on_length _ _ _ W) in L. destruct (nth_error wl k) as [x|] eqn:E; [|apply nth_error_None in E; lia]. eexists. split; [|apply way_w; exists k, x; split; [exact E|reflexivity]]. reflexivity.
Qed.
Lemma way_rkeys k : In k (rkeys d) <-> k < nr.
Proof.
  unfold rkeys. rewrite somes_in, in_map_iff. split.
  - intros (y & K & I). apply way_r in I as (n & x & E & ->). cbn in K. injection K as <-. exact (proj2 (proj2 (on_nth _ _ _ _ _ R E))).
  - intros L. rewrite <- (on_length _ _ _ R) in L. destruct (nth_error rl k) as [x|] eqn:E; [|apply nth_error_None in E; lia]. eexists. split; [|apply way_r; exists k, x; split; [exact E|reflexivity]]. reflexivity.
Qed.
Lemma way_wf : DirWF d.
Proof.
  split.
  - cbn. rewrite map_map. cbn [wi]. match goal with |- NoDup ?l => replace l with (map (fun n => (0, n)) (map fst (indexed wl))) by (rewrite map_map; reflexivity) end. rewrite indexed_keys. apply Finite.Injective_map_NoDup; [intros x y; congruence|apply seq_NoDup].
  - cbn. rewrite app_nil_r, map_map. cbn [rp]. match goal with |- NoDup ?l => change l with (map fst (indexed rl)) end. rewrite indexed_keys. apply seq_NoDup.
Qed.
Lemma way_ok : (forall n x y, nth_error rl n = Some x -> nth_error wl n = Some y -> bval y = bval x) -> ~ DirConflict hok d.
Proof.
  intros V. apply noconf_dir; [exact (proj1 way_wf)| |].
  - intros x y i X Y Sx Sy. apply way_r in X as (n & ? & _ & ->). apply way_r in Y as (n' & ? & _ & ->). cbn in *. congruence.
  - intros x X. apply way_r in X as (n & v & E & ->). left. destruct (way_both _ _ E) as (y & Y & _). exists (Wr (0, n) (Some n) (bval y)). split; [apply way_w; eauto|]. cbn. split; [reflexivity|split; [reflexivity|]]. rewrite (V _ _ _ E Y). apply hok_refl.
Qed.
Lemma way_bseq : BSeq b.
Proof. split; [exact (on_seq _ _ _ W)|]. split; [exact (on_seq _ _ _ R)|]. intros p P. discriminate P. Qed.
Lemma way_overlap : ~ Overlap b.
Proof. intros (p & x & P & _). discriminate P. Qed.
Lemma way_sourced : Sourced d /\ Traced d.
Proof.
  split.
  - intros x X. apply way_r in X as (n & v & _ & ->). discriminate.
  - intros x i X S. apply way_r in X as (n & v & E & ->). cbn in S. injection S as <-. destruct (way_both _ _ E) as (y & Y & _). apply (in_map wi _ (Wr (0, n) (Some n) (bval y))). apply way_w. eauto.
Qed.
End Way.

(** ** The messages of the HTTP/1.1 connection *)
(** What the gateway holds as a whole request is one of the client's jobs. *)
Definition Asked (jobs : list job) (y : core) := forall i fs b, whole (y_g y) i = Some (fs, b) -> exists j, In (i, j) (asks jobs) /\ job_ok j = true /\ fs = ask_fields j /\ b = content_of j.
Theorem exec_asked jobs t y : Exec jobs t y -> CorrectProxy t y -> Asked jobs y.
Proof.
  intros X C i fs b W. destruct (exec_way _ _ _ X C) as (P & Q & [[_ T _ _ _] _ _]). unfold still in T.
  assert (Nq : asked (y_g y) i <> []) by (intros Z; unfold whole in W; rewrite Z in W; discriminate W). destruct (asked_of _ _ _ _ _ _ i T Nq) as (j & I & J & _). destruct (whole_job _ _ _ _ _ _ _ _ _ _ T W I) as (-> & -> & _). eauto 6.
Qed.
Section Conn.
Variables (jobs : list job) (t : list event) (y : core).
Hypothesis X : Reach jobs t y.
Hypothesis C : Asked jobs y.
Let k := g_up (y_g y).
Let s := y_o y.
Let F : Facts t y := proj1 (exec_facts _ _ _ X).
Let L : level t y := same_places _ _ _ X.
Lemma sent_on : On (sentq t k) (fwds t) (length (c_sent k)).
Proof. constructor; [exact (rows_sent _ _ F)|exact (proj1 (fa_fwds _ _ F))|exact (fwds_full _ _ F)|]. eexists. exact (proj2 (fa_fwds _ _ F)). Qed.
Lemma took_on : On (tookq t s) (takes t) (length (s_log s)).
Proof. constructor; [exact (rows_took _ _ F)|exact (proj1 (fa_takes _ _ F))|exact (takes_full _ _ F)|]. eexists. exact (proj2 (fa_takes _ _ F)). Qed.
Lemma said_on : On (saidr t s) (saids t) (length (s_said s)).
Proof. constructor; [exact (rows_said _ _ F)|exact (proj1 (fa_saids _ _ F))|exact (saids_full _ _ F)|]. eexists. exact (proj2 (fa_saids _ _ F)). Qed.
Lemma got_on : On (gotr t k) (gots t) (length (c_got k)).
Proof. constructor; [exact (rows_got _ _ F L)|exact (proj1 (fa_gots _ _ F))|exact (gots_full _ _ F)|]. eexists. exact (proj2 (fa_gots _ _ F)). Qed.

Lemma sent_val n x : nth_error (sentq t k) n = Some x -> exists q, nth_error (c_sent k) n = Some q /\ bval x = XOneH1Ex.reqv q.
Proof.
  intros E. destruct (on_nth _ _ _ _ _ sent_on E) as (K & _). apply nth_error_In, in_flat_map in E as (e & _ & E). destruct e; try (now destruct E). destruct (nth_error (c_sent k) j) as [q|] eqn:N; [|destruct E]. destruct E as [<-|[]]. cbn in K. injection K as ->. eauto.
Qed.
Lemma took_val n x : nth_error (tookq t s) n = Some x -> exists q, nth_error (s_log s) n = Some (HFSeq.Took q) /\ bval x = XOneH1Ex.reqv q.
Proof.
  intros E. destruct (on_nth _ _ _ _ _ took_on E) as (K & _). apply nth_error_In, in_flat_map in E as (e & _ & E). destruct e; try (now destruct E). destruct (nth_error (s_log s) j) as [[q| |]|] eqn:N; try (now destruct E). destruct E as [<-|[]]. cbn in K. injection K as ->. eauto.
Qed.
Lemma said_val n x : nth_error (saidr t s) n = Some x -> exists q r, nth_error (s_log s) n = Some (HFSeq.Took q) /\ nth_error (s_said s) n = Some [r] /\ bval x = XOneH1Ex.rspv (Some (req_method q)) r.
Proof.
  intros E. destruct (on_nth _ _ _ _ _ said_on E) as (K & _). apply nth_error_In, in_flat_map in E as (e & _ & E). destruct e; try (now destruct E). destruct (nth_error (s_log s) j) as [[q| |]|] eqn:N; try (now destruct E).
  destruct (nth_error (s_said s) j) as [[|r [|? ?]]|] eqn:M; try (now destruct E). destruct E as [<-|[]]. cbn in K. injection K as ->. eauto.
Qed.
Lemma got_val n x : nth_error (gotr t k) n = Some x -> exists r, nth_error (c_got k) n = Some (n, r) /\ bval x = XOneH1Ex.rspv (option_map req_method (nth_error (c_sent k) n)) r.
Proof.
  intros E. destruct (on_nth _ _ _ _ _ got_on E) as (K & _). apply nth_error_In, in_flat_map in E as (e & _ & E). destruct e; try (now destruct E). destruct (nth_error (c_got k) n0) as [[j r]|] eqn:N; [|destruct E]. destruct (lv_got _ _ L _ _ _ N) as (-> & _). destruct E as [<-|[]]. cbn in K. injection K as ->. eauto.
Qed.

(** Every request sent upstream is the conversion of one of the client's
    jobs. *)
Lemma sent_from n q : nth_error (c_sent k) n = Some q -> exists i j u, In (i, n) (fwd_pairs t) /\ In (i, j) (asks jobs) /\ job_ok j = true /\ whole (y_g y) i = Some (ask_fields j, content_of j) /\ up_of (ask_fields j) (content_of j) = Some (u, q).
Proof.
  intros N. destruct (fwd_pair_of _ _ _ n X) as (i & I); [apply nth_error_Some; fold k; congruence|]. pose proof I as I0. apply fwd_pair_in in I as (a & b & I). apply (fa_true _ _ F) in I. cbn [true_of] in I. destruct I as (_ & fs & bd & q' & Wh & Up & N').
  fold k in N'. rewrite N in N'. injection N' as <-. destruct (C _ _ _ Wh) as (j & Ij & J & -> & ->). eauto 10.
Qed.
Lemma job_solid j : forallb solid (RefBridge.regular (regular (ask_fields j))) = true /\ plain_hop (ask_fields j) = true.
Proof. destruct j as [[[m a] p] b]. unfold ask_fields. destruct (_ || _); split; reflexivity. Qed.
Lemma no_space r v : alpha_ok (fun b => negb (byte_eqb SP b)) r = true -> matchb r v = true -> solid ([], v) = true.
Proof.
  intros A M. apply matchb_spec in M. pose proof (alpha_ok_sound _ _ _ A M) as Q. unfold solid. cbn [snd]. clear -Q. induction Q as [|c v H _ IH]; [reflexivity|]. apply negb_true_iff in H. change (existsb (byte_eqb SP) (c :: v)) with (byte_eqb SP c || existsb (byte_eqb SP) v). rewrite H. exact IH.
Qed.
Lemma sent_solid n q : nth_error (c_sent k) n = Some q -> forallb solid (req_fields q) = true /\ req_trailers q = [] /\ (req_method q = U "GET" \/ req_method q = U "POST").
Proof.
  intros N. destruct (sent_from _ _ N) as (i & j & u & _ & _ & _ & _ & Up). destruct (up_is _ _ _ _ Up) as (m & a & p & -> & _ & _ & _ & _ & M & Ha & _). cbn [RefBridge.pack1 req_fields req_trailers req_method RefBridge.method RefBridge.authority RefBridge.content RefBridge.headers forallb]. split; [|split; [reflexivity|]].
  - rewrite (proj1 (job_solid j)). pose proof (no_space _ a (eq_refl : alpha_ok (fun b => negb (byte_eqb SP b)) host_value = true) Ha) as S1. pose proof (digits_solid (length (content_of j))) as S2. cbn [forallb] in S2. rewrite andb_true_r in S2 |- *. apply andb_true_iff. split; [exact S1|exact S2].
  - unfold RefBridge.simple in M. apply orb_true_iff in M as [M|M]; apply bytes_eqb_eq in M; auto.
Qed.
Lemma took_same n q : nth_error (s_log s) n = Some (HFSeq.Took q) -> nth_error (c_sent k) n = Some q.
Proof.
  intros N. destruct (conn_requests _ _ _ _ _ _ (reach_h1 _ _ _ X) N) as (q0 & N0 & (E1 & E2 & E3 & E4 & E5 & E6) & _). fold k in N0. rewrite N0. destruct (sent_solid _ _ N0) as (S & Tr & _). f_equal. rewrite Tr in E6. inversion E6 as [E|]. symmetry in E.
  pose proof (solid_same _ _ E4 S) as E7. destruct q, q0. cbn in *. congruence.
Qed.
Lemma reply_solid q r w : req_method q = U "GET" \/ req_method q = U "POST" -> reply q false = (r, w, CKeep) -> forallb solid (rsp_fields r) = true /\ forallb solid (rsp_trailers r) = true /\ 200 <= rsp_status r.
Proof.
  intros M E. unfold reply in E. destruct (RefPolicy.policy q) as [p|].
  - injection E as <- _. split; [destruct p; vm_compute; reflexivity|]. split; [reflexivity|]. destruct p; vm_compute; lia.
  - assert (N : bytes_eqb (req_method q) s_CONNECT = false /\ bytes_eqb (req_method q) s_HEAD = false) by (destruct M as [-> | ->]; split; reflexivity). destruct N as [N1 N2]. rewrite N1 in E. destruct (can_upgrade q); [discriminate|]. rewrite N2 in E.
    destruct (_ && _); injection E as <- _; (split; [|split; [vm_compute; reflexivity|cbn; lia]]); [vm_compute; reflexivity|exact (digits_solid (length (echo_body q)))].
Qed.
Lemma got_same n j r : nth_error (c_got k) n = Some (j, r) -> j = n /\ exists q w, nth_error (s_log s) n = Some (HFSeq.Took q) /\ nth_error (c_sent k) n = Some q /\ nth_error (s_said s) n = Some [r] /\ reply q false = (r, w, CKeep) /\ 200 <= rsp_status r.
Proof.
  intros N. destruct (lv_got _ _ L _ _ _ N) as (-> & r0 & Sd & (E1 & E2 & E3 & E4 & E5 & E6) & _). fold s in Sd. split; [reflexivity|].
  assert (I : n < length (c_sent k)). { destruct (got_span _ _ n F) as (sp & I & _); [apply nth_error_Some; fold k; congruence|]. apply (got_said _ _ _ _ L) in I. apply (in_map fst) in I. rewrite (proj1 (fa_saids _ _ F)) in I. apply in_seq in I.
    pose proof (proj2 (exec_facts _ _ _ X)) as P. rewrite (pl_even _ P) in I. fold s in I. cbn in I. destruct (nth_error (s_log s) n) as [e|] eqn:Q; [|apply nth_error_None in Q; lia].
    assert (T : In n (map fst (takes t))) by (rewrite (proj1 (fa_takes _ _ F)); apply in_seq; fold s; lia). destruct (lv_q _ _ L) as (z & Z). assert (T' : In n (map fst (fwds t))) by (rewrite Z, map_app; apply in_or_app; now left). rewrite (proj1 (fa_fwds _ _ F)) in T'. apply in_seq in T'. fold k in T'. lia. }
  destruct (nth_error (c_sent k) n) as [q0|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (said_reply _ _ _ _ _ _ X Q Sd) as (q & w & _ & Lg & Rp). fold s in Lg. pose proof (took_same _ _ Lg) as Q'. rewrite Q in Q'. injection Q' as ->.
  destruct (sent_solid _ _ Q) as (_ & _ & M). destruct (reply_solid _ _ _ M Rp) as (S1 & S2 & S3). assert (E : r = r0). { pose proof (solid_same _ _ E4 S1) as E7. pose proof (solid_same _ _ E6 S2) as E8. destruct r, r0. cbn in *. congruence. }
  subst r0. exists q, w. auto 10.
Qed.
Lemma lookup_seq (f : nat -> st) n : forall a j, lookup (map (fun i => (i, f i)) (seq a n)) j = if (a <=? j) && (j <? a + n) then Some (f j) else None.
Proof.
  unfold lookup. induction n as [|n IH]; intros a j; cbn [seq map find fst snd].
  - destruct (Nat.leb_spec a j), (Nat.ltb_spec j (a + 0)); try reflexivity. lia.
  - destruct (Nat.eqb_spec a j) as [->|N]; [rewrite Nat.leb_refl; replace (j <? j + S n) with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity|]. rewrite IH.
    destruct (Nat.leb_spec (S a) j), (Nat.leb_spec a j), (Nat.ltb_spec j (S a + n)), (Nat.ltb_spec j (a + S n)); try reflexivity; lia.
Qed.
Lemma keyed_seq {A} (f : nat -> st) (l : list (nat * A)) n : map fst l = seq 0 n -> map (fun x => (fst x, f (fst x))) l = map (fun i => (i, f i)) (seq 0 n).
Proof. intros <-. now rewrite map_map. Qed.

Lemma log_le : length (s_log s) <= length (c_sent k) /\ length (s_said s) = length (s_log s) /\ length (c_got k) <= length (s_said s).
Proof.
  assert (G : forall (a b : list (nat * span)) m n, (exists z, b = a ++ z) -> map fst a = seq 0 m -> map fst b = seq 0 n -> m <= n).
  { intros a b m n (z & ->) A B. apply (f_equal (@length _)) in A, B. rewrite length_map, length_seq in A, B. rewrite length_app in B. lia. }
  split; [exact (G _ _ _ _ (lv_q _ _ L) (proj1 (fa_takes _ _ F)) (proj1 (fa_fwds _ _ F)))|]. split; [exact (pl_even _ (proj2 (exec_facts _ _ _ X)))|]. exact (G _ _ _ _ (lv_r _ _ L) (proj1 (fa_gots _ _ F)) (proj1 (fa_saids _ _ F))).
Qed.
Lemma got_final j : XOneH13.has_final (HFMulti.got_of j (c_got k)) = true <-> j < length (c_got k).
Proof.
  unfold XOneH13.has_final, HFMulti.got_of. split.
  - intros H. apply existsb_exists in H as (r & I & _). apply in_map_iff in I as ([i r'] & <- & I). apply filter_In in I as [I E]. cbn in E. apply Nat.eqb_eq in E as ->. apply In_nth_error in I as (n & N). destruct (got_same _ _ _ N) as (-> & _). apply nth_error_Some. congruence.
  - intros I. destruct (nth_error (c_got k) j) as [[i r]|] eqn:N; [|apply nth_error_None in N; lia]. destruct (got_same _ _ _ N) as (-> & _ & _ & _ & _ & _ & _ & S). apply existsb_exists. exists r. split; [|now apply Nat.leb_le].
    apply in_map_iff. exists (j, r). split; [reflexivity|]. apply filter_In. split; [exact (nth_error_In _ _ N)|apply Nat.eqb_refl].
Qed.
Lemma said_final j : j < length (s_said s) -> XOneH13.has_final (nth j (s_said s) []) = true.
Proof.
  intros I. destruct (nth_error (s_log s) j) as [e|] eqn:Q; [|apply nth_error_None in Q; destruct log_le as (_ & A & _); lia].
  assert (T : In j (map fst (saids t))) by (rewrite (proj1 (fa_saids _ _ F)); apply in_seq; fold s; lia). apply in_map_iff in T as ([j' sp] & E & T). cbn in E. subst j'. apply said_event, (fa_true _ _ F) in T. cbn [true_of fst snd] in T. destruct T as (_ & q & r & Lg & Sd & Rp). fold s in Lg, Sd.
  rewrite (nth_error_nth _ _ _ Sd). destruct (sent_solid _ _ (took_same _ _ Lg)) as (_ & _ & M). destruct (reply_solid _ _ _ M Rp) as (_ & _ & S). unfold XOneH13.has_final. cbn [existsb]. now rewrite (proj2 (Nat.leb_le _ _) S).
Qed.
Let o := hopB t y.
Let e := xone o.
Lemma b_cq j : lookup (cq e) j = if j <? length (c_sent k) then Some Ended else None.
Proof. exact (lookup_seq (fun _ => Ended) _ 0 j). Qed.
Lemma b_cr j : lookup (cr e) j = if j <? length (c_sent k) then Some (if XOneH13.has_final (HFMulti.got_of j (c_got k)) then Ended else Going) else None.
Proof. exact (lookup_seq (fun i => if XOneH13.has_final (HFMulti.got_of i (c_got k)) then Ended else Going) _ 0 j). Qed.
Lemma b_sq j : lookup (sq e) j = if j <? length (s_log s) then Some Ended else None.
Proof. cbn. rewrite (keyed_seq (fun _ => Ended) _ _ (proj1 (fa_takes _ _ F))). exact (lookup_seq (fun _ => Ended) _ 0 j). Qed.
Lemma b_sr j : lookup (sr e) j = if j <? length (s_log s) then Some Ended else None.
Proof.
  refine (eq_trans (eq_trans (f_equal (fun l => lookup l j) (keyed_seq (fun i => if XOneH13.has_final (nth i (s_said s) []) then Ended else Going) _ _ (proj1 (fa_takes _ _ F)))) (lookup_seq _ _ 0 j)) _). cbn [Nat.leb andb Nat.add]. fold s. destruct (Nat.ltb_spec j (length (s_log s))) as [I|]; [|reflexivity].
  rewrite said_final; [reflexivity|]. now rewrite (proj1 (proj2 log_le)).
Qed.
Let Wq := sent_on.
Let Rq := took_on.
Let Wr := said_on.
Let Rr := got_on.
Lemma b_qval n x x' : nth_error (tookq t s) n = Some x -> nth_error (sentq t k) n = Some x' -> bval x' = bval x.
Proof. intros A B. destruct (took_val _ _ A) as (q & Q & ->). destruct (sent_val _ _ B) as (q' & Q' & ->). apply took_same in Q. congruence. Qed.
Lemma b_rval n x x' : nth_error (gotr t k) n = Some x -> nth_error (saidr t s) n = Some x' -> bval x' = bval x.
Proof.
  intros A B. destruct (got_val _ _ A) as (r & Q & ->). destruct (said_val _ _ B) as (q & r' & Q' & Sd & ->). destruct (got_same _ _ _ Q) as (_ & q2 & w & L1 & L2 & L3 & _). rewrite L1 in Q'. injection Q' as ->. rewrite L3 in Sd. injection Sd as ->. now rewrite L2.
Qed.
Lemma b_wkeys j : In j (wkeys (rqs e)) <-> j < length (c_sent k). Proof. exact (way_wkeys _ _ _ _ _ _ Wq j). Qed.
Lemma b_rkeys j : In j (rkeys (rqs e)) <-> j < length (s_log s). Proof. exact (way_rkeys _ _ _ _ _ _ _ _ Wq Rq (lv_q _ _ L) j). Qed.
Lemma b_wkeysr j : In j (wkeys (rsp e)) <-> j < length (s_said s). Proof. exact (way_wkeys _ _ _ _ _ _ Wr j). Qed.
Lemma b_rkeysr j : In j (rkeys (rsp e)) <-> j < length (c_got k). Proof. exact (way_rkeys _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L) j). Qed.
Lemma lookup_some l j : In j (map fst l) -> lookup l j <> None.
Proof. intros I E. unfold lookup in E. destruct (find _ l) as [p|] eqn:Fd; [discriminate|]. apply in_map_iff in I as (p & <- & I). pose proof (find_none _ _ Fd _ I) as Z. cbn in Z. now rewrite Nat.eqb_refl in Z. Qed.
Theorem hop_b_wf : HWF o.
Proof.
  destruct log_le as (A1 & A2 & A3). split; [|split; [exact (way_bseq _ _ _ _ _ _ _ _ Wq Rq)|exact (way_bseq _ _ _ _ _ _ _ _ Wr Rr)]].
  assert (Ks : forall (g : nat -> st) n, map fst (map (fun i => (i, g i)) (seq 0 n)) = seq 0 n) by (intros; rewrite map_map; apply map_id).
  assert (Kt : forall (g : nat * span -> st), map fst (map (fun x => (fst x, g x)) (takes t)) = seq 0 (length (s_log s))) by (intros g; rewrite map_map; exact (proj1 (fa_takes _ _ F))).
  assert (E1 : map fst (cq e) = seq 0 (length (c_sent k))) by exact (Ks (fun _ => Ended) _).
  assert (E2 : map fst (cr e) = seq 0 (length (c_sent k))) by exact (Ks (fun i => if XOneH13.has_final (HFMulti.got_of i (c_got k)) then Ended else Going) _).
  assert (E3 : map fst (sq e) = seq 0 (length (s_log s))) by exact (Kt (fun _ => Ended)).
  assert (E4 : map fst (sr e) = seq 0 (length (s_log s))) by exact (Kt (fun x => if XOneH13.has_final (nth (fst x) (s_said s) []) then Ended else Going)).
  repeat split.
  - exact (proj1 (way_wf _ _ _ _)).
  - exact (proj2 (way_wf _ _ _ _)).
  - exact (proj1 (way_wf _ _ _ _)).
  - exact (proj2 (way_wf _ _ _ _)).
  - intros z I. apply (way_w _ _ _ _ _ _ Wq) in I as (n & x & _ & ->). discriminate.
  - intros z I. apply (way_r _ _ _ _ _ _ _ _ Wq Rq (lv_q _ _ L)) in I as (n & x & _ & ->). discriminate.
  - change (NoDup (map fst (cq e))). rewrite E1. apply seq_NoDup.
  - intros j I. apply b_wkeys. change (In j (map fst (cq e))) in I. rewrite E1 in I. apply in_seq in I. fold k s. lia.
  - change (NoDup (map fst (cr e))). rewrite E2. apply seq_NoDup.
  - intros j I. apply b_wkeys. change (In j (map fst (cr e))) in I. rewrite E2 in I. apply in_seq in I. fold k s. lia.
  - change (NoDup (map fst (sq e))). rewrite E3. apply seq_NoDup.
  - intros j I. apply b_rkeys. change (In j (map fst (sq e))) in I. rewrite E3 in I. apply in_seq in I. fold k s. lia.
  - change (NoDup (map fst (sr e))). rewrite E4. apply seq_NoDup.
  - intros j I. apply b_rkeys. change (In j (map fst (sr e))) in I. rewrite E4 in I. apply in_seq in I. fold k s. lia.
Qed.
Theorem hop_b_consistent : ~ HConflict o.
Proof.
  destruct log_le as (A1 & A2 & A3). intros ([[A|[A|[A|[A|[A|A]]]]]|[A|[A|[A|[A|A]]]]] & _).
  - exact (way_ok _ _ _ _ _ _ _ _ Wq Rq (lv_q _ _ L) b_qval A).
  - exact (way_ok _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L) b_rval A).
  - destruct A as [(_ & j & I & N)|(_ & j & I & N)]; apply N; [apply b_rkeys; apply b_wkeysr in I; lia|apply b_wkeys; apply b_rkeysr in I; lia].
  - destruct A as (x & x' & j & I & I' & Np & E & E' & _). apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L)) in I as (n & ? & _ & ->). apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L)) in I' as (n' & ? & _ & ->). cbn in *. congruence.
  - revert A. apply noend. intros j H. rewrite b_sq in H. rewrite b_cq. destruct (Nat.ltb_spec j (length (s_log s))); [|discriminate]. now rewrite (proj2 (Nat.ltb_lt _ _)) by lia.
  - revert A. apply noend. intros j H. rewrite b_cr in H. rewrite b_sr. destruct (_ <? _); [|discriminate]. destruct (XOneH13.has_final _) eqn:Fn; [|discriminate]. apply got_final in Fn. now rewrite (proj2 (Nat.ltb_lt _ _)) by lia.
  - exact (proj1 (no_boundary _ _ _ X) A).
  - exact (proj2 (no_boundary _ _ _ X) A).
  - exact (way_overlap _ _ _ _ A).
  - exact (way_overlap _ _ _ _ A).
  - destruct A as (c & [] & _).
Qed.
Lemma sent_full n q : nth_error (c_sent k) n = Some q -> hfull (XOneH1Ex.reqv q).
Proof.
  intros N. destruct (sent_from _ _ N) as (i & j & u & _ & _ & _ & _ & Up). destruct (req_kept _ _ _ _ Up (proj2 (job_solid j))) as [_ Ti].
  destruct (sent_solid _ _ N) as (_ & Tr & _). apply hfullb_ok. unfold hfullb, XOneH1Ex.reqv, h1req. cbn [h1k h1m h1t h1f h1c h1tr h1st vrole vm vt vf vc vtr is_some andb]. now rewrite Ti.
Qed.
(** What is recorded of this hop is recorded in full, at every moment. *)
Lemma hop_b_evidence : Evidence hfull e /\ MethFull o.
Proof.
  destruct log_le as (A1 & A2 & A3). assert (Al : forall (A B : Type) (a : list A) (b : list B), length a = length b -> all_in a b = true) by (intros; now apply Nat.eqb_eq).
  assert (Rf : forall me r, hfull (XOneH1Ex.rspv me r)) by (intros me r; apply hfullb_ok; unfold hfullb, XOneH1Ex.rspv, h1rsp; destruct (rsp_status r <? 200); reflexivity).
  split.
  - split; [split; discriminate|]. split; [split; apply Al; [exact (on_length _ _ _ Wq)|exact (on_length _ _ _ Rq)]|]. split; [split; apply Al; [exact (on_length _ _ _ Wr)|exact (on_length _ _ _ Rr)]|].
    destruct (way_sourced _ _ _ _ _ _ (all_in (sentq t k) (c_sent k)) (all_in (tookq t s) (s_log s)) Wq Rq (lv_q _ _ L)) as [S1 T1]. destruct (way_sourced _ _ _ _ _ _ (all_in (saidr t s) (s_said s)) (all_in (gotr t k) (c_got k)) Wr Rr (lv_r _ _ L)) as [S2 T2].
    split; [exact S1|]. split; [exact S2|]. split; [exact T1|]. split; [exact T2|]. split; split.
    + intros z I. apply (way_w _ _ _ _ _ _ Wq) in I as (n & x & E & ->). destruct (sent_val _ _ E) as (q & Q & ->). exact (sent_full _ _ Q).
    + intros z I. apply (way_r _ _ _ _ _ _ _ _ Wq Rq (lv_q _ _ L)) in I as (n & x & E & ->). destruct (took_val _ _ E) as (q & Q & ->). exact (sent_full _ _ (took_same _ _ Q)).
    + intros z I. apply (way_w _ _ _ _ _ _ Wr) in I as (n & x & E & ->). destruct (said_val _ _ E) as (q & r & _ & _ & ->). apply Rf.
    + intros z I. apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L)) in I as (n & x & E & ->). destruct (got_val _ _ E) as (r & _ & ->). apply Rf.
  - split.
    + intros z I _. apply (way_w _ _ _ _ _ _ Wr) in I as (n & x & E & ->). destruct (said_val _ _ E) as (q & r & _ & _ & ->). discriminate.
    + intros z I _. apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L)) in I as (n & x & E & ->). destruct (got_val _ _ E) as (r & Q & ->). destruct (got_same _ _ _ Q) as (_ & q2 & w & _ & L2 & _). cbn [rv]. rewrite L2. discriminate.
Qed.
(** Once every request sent upstream has its response, nothing is missing. *)
Theorem hop_b_complete : length (c_got k) = length (c_sent k) -> HComplete o.
Proof.
  intros Ev. destruct log_le as (A1 & A2 & A3). destruct hop_b_evidence as [Hv Hm]. split; [exact Hv|]. split; [exact Hm|].
  assert (Ec : forall j, j < length (c_sent k) -> lookup (cr e) j = Some Ended).
  { intros j I. rewrite b_cr, (proj2 (Nat.ltb_lt _ _) I). now rewrite (proj2 (got_final j)) by lia. }
  assert (Nt : forall {A} (l : list A) n, n < length l -> exists x, nth_error l n = Some x) by (intros A l n I; destruct (nth_error l n) eqn:E; [eauto|apply nth_error_None in E; lia]).
  split; [|split; [|split; [|split; [|split; [|split; [|split; reflexivity]]]]]].
  - intros j I. apply b_wkeys in I. exists Ended. split; [|reflexivity]. change (hcq o) with (cq e). now rewrite b_cq, (proj2 (Nat.ltb_lt _ _) I).
  - intros j I. apply b_wkeys in I. exists Ended. split; [exact (Ec _ I)|reflexivity].
  - intros j I. apply b_wkeys in I. left. split; [apply b_rkeys; lia|]. split; intros j' [<-|[]]; exists Ended; (split; [|reflexivity]).
    + change (lookup (sq e) j = Some Ended). now rewrite b_sq, (proj2 (Nat.ltb_lt _ _)) by lia.
    + change (lookup (sr e) j = Some Ended). now rewrite b_sr, (proj2 (Nat.ltb_lt _ _)) by lia.
  - intros z I. left. apply (way_w _ _ _ _ _ _ Wq) in I as (n & x & E & ->). destruct (sent_val _ _ E) as (q & Q & _). assert (I : n < length (c_sent k)) by (apply nth_error_Some; congruence).
    destruct (Nt _ (tookq t s) n) as (x' & E'); [refine (eq_ind_r (fun v => _ < v) _ (on_length _ _ _ Rq)); lia|]. eexists. split; [apply (way_r _ _ _ _ _ _ _ _ Wq Rq (lv_q _ _ L)); exists n, x'; split; [exact E'|reflexivity]|]. reflexivity.
  - intros z I. left. apply (way_w _ _ _ _ _ _ Wr) in I as (n & x & E & ->). destruct (on_nth _ _ _ _ _ Wr E) as (_ & _ & I).
    destruct (Nt _ (gotr t k) n) as (x' & E'); [refine (eq_ind_r (fun v => _ < v) _ (on_length _ _ _ Rr)); lia|]. eexists. split; [apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L)); exists n, x'; split; [exact E'|reflexivity]|]. reflexivity.
  - intros j H. change (lookup (cr e) j = Some Ended) in H. rewrite b_cr in H. destruct (_ <? _); [|discriminate]. destruct (XOneH13.has_final _) eqn:Fn; [|discriminate]. apply got_final in Fn.
    destruct (Nt _ (gotr t k) j) as (x' & E'); [refine (eq_ind_r (fun v => _ < v) _ (on_length _ _ _ Rr)); lia|]. eexists. split; [apply (way_r _ _ _ _ _ _ _ _ Wr Rr (lv_r _ _ L)); exists j, x'; split; [exact E'|reflexivity]|]. split; [reflexivity|].
    destruct (got_val _ _ E') as (r & Q & V). cbn [rv]. rewrite V. destruct (got_same _ _ _ Q) as (_ & _ & _ & _ & _ & _ & _ & S). unfold hfinal, XOneH1Ex.rspv, h1rsp. cbn [h1k vrole]. now rewrite (proj2 (Nat.ltb_ge _ _) S).
Qed.
End Conn.

(** ** One end's record of the HTTP/2 connection
    [Kept S l]: in the log [l] (turned so that requests go out) every
    whole request is the client's job of that stream, every whole answer
    the one settled in [S], and none is there before its request. *)
Section End.
Variables (jobs : list job) (S : table).
Record Kept (l : list observation) : Prop := {
  kp_ask : forall i, done_on l HFH2State.Local i = true -> exists j, In (i, j) (asks jobs) /\ RefH2Duo.full (ask_fields j) (content_of j) (project i (half HFH2State.Local l));
  kp_answer : forall i, done_on l HFH2State.Remote i = true -> done_on l HFH2State.Local i = true /\ exists fs b, S i = Some (fs, b) /\ RefH2Duo.full fs b (project i (half HFH2State.Remote l)) /\ XRun.interim_fs fs = false }.
Definition qv (j : job) := rqview (ask_fields j) (content_of j) [].
Lemma full_heads h b es : RefH2Duo.full h b es -> h2heads es = [h] /\ HFH2Message.body es = b.
Proof.
  intros F. split; [|exact (proj2 (RefH2Duo.full_says _ _ _ F))]. destruct F as [[_ ->]|(cs & d & -> & _)]; [reflexivity|]. cbn [h2heads flat_map Datatypes.app]. f_equal. induction cs; [reflexivity|assumption].
Qed.
Variable l : list observation.
Hypothesis G : Kept l.
Let os := wholes l.
Let ks := ones os.
Lemma ks_nodup : NoDup ks. Proof. apply NoDup_nodup. Qed.
Lemma in_ks i : In i ks <-> done_on l HFH2State.Local i = true.
Proof.
  unfold ks, ones. rewrite nodup_In. unfold astreams. rewrite filter_In, in_map_iff. split.
  - intros [([j e] & E & I) _]. cbn in E. subst j. apply in_app_or in I as [I|I]; unfold os in I; rewrite half_wholes in I; apply filter_In in I as [_ I]; cbn in I; [exact I|exact (proj1 (kp_answer _ G _ I))].
  - intros D. destruct (kp_ask _ G _ D) as (j & I & Fu). split.
    + destruct (project i (half HFH2State.Local l)) as [|u z] eqn:P; [destruct Fu as [[_ Fu]|(? & ? & Fu & _)]; discriminate Fu|]. destruct (RefH2Watch.project_in _ _ _ _ P) as (e & Ie). exists (i, e). split; [reflexivity|]. apply in_or_app. left. unfold os. rewrite half_wholes. apply filter_In. split; [exact Ie|exact D].
    + destruct (RefH2Safe.numbered_in _ _ _ _ I) as (_ & L & _). apply negb_true_iff. apply Nat.eqb_neq. lia.
Qed.
Lemma whole_ask i : XH2.sreq os i = if done_on l HFH2State.Local i then project i (half HFH2State.Local l) else [].
Proof. exact (wholes_on l HFH2State.Local i). Qed.
Lemma whole_answer i : XH2.srsp os i = if done_on l HFH2State.Remote i then project i (half HFH2State.Remote l) else [].
Proof. exact (wholes_on l HFH2State.Remote i). Qed.
Lemma k_creq y : In y (creq os ks) <-> exists i j, In (i, j) (asks jobs) /\ done_on l HFH2State.Local i = true /\ y = Wr (i, 0) (Some i) (qv j).
Proof.
  unfold creq. rewrite in_flat_map. split.
  - intros (i & I & Y). apply in_ks in I. rewrite whole_ask, I in Y. destruct (kp_ask _ G _ I) as (j & Ij & Fu). destruct (full_heads _ _ _ Fu) as [H1 H2]. unfold h2req in Y. rewrite H1, H2 in Y. destruct Y as [<-|[]]. exists i, j. auto.
  - intros (i & j & Ij & D & ->). exists i. split; [now apply in_ks|]. rewrite whole_ask, D. destruct (kp_ask _ G _ D) as (j' & Ij' & Fu). rewrite (RefH2Safe.numbered_one _ _ _ _ _ Ij' Ij) in Fu. destruct (full_heads _ _ _ Fu) as [H1 H2]. unfold h2req. rewrite H1, H2. now left.
Qed.
Lemma k_rw y : In y (rw os ks) <-> exists i fs b, S i = Some (fs, b) /\ done_on l HFH2State.Remote i = true /\ y = Wr (i, 0) (Some i) (fnview fs b []).
Proof.
  assert (E : forall i fs b, S i = Some (fs, b) -> done_on l HFH2State.Remote i = true -> rinsts os i = [Wr (i, 0) (Some i) (fnview fs b [])]).
  { intros i fs b Si D. destruct (kp_answer _ G _ D) as (_ & fs' & b' & Si' & Fu & Nt). rewrite Si in Si'. injection Si' as <- <-. destruct (full_heads _ _ _ Fu) as [H1 H2]. unfold rinsts. rewrite whole_answer, D. unfold h2rsp. rewrite H1, H2. cbn [rinst]. rewrite Nt. reflexivity. }
  unfold rw. rewrite in_flat_map. split.
  - intros (i & I & Y). destruct (done_on l HFH2State.Remote i) eqn:D; [|unfold rinsts in Y; rewrite whole_answer, D in Y; destruct Y]. destruct (kp_answer _ G _ D) as (_ & fs & b & Si & _). rewrite (E _ _ _ Si D) in Y. destruct Y as [<-|[]]. exists i, fs, b. auto.
  - intros (i & fs & b & Si & D & ->). exists i. split; [apply in_ks; exact (proj1 (kp_answer _ G _ D))|]. rewrite (E _ _ _ Si D). now left.
Qed.
Lemma creq_nodup : NoDup (map wi (creq os ks)).
Proof.
  pose proof ks_nodup as N. revert N. generalize ks as zs. induction zs as [|z zs IH]; intros N; [constructor|]. inversion N as [|? ? N1 N2]; subst. unfold creq. cbn [flat_map]. rewrite map_app. apply NoDup_app; [|exact (IH N2)|].
  - destruct (h2req _); constructor; [intros []|constructor].
  - intros i A B. destruct (h2req _); [|destruct A]. destruct A as [<-|[]]. apply in_map_iff in B as (y & E & B). apply in_flat_map in B as (z' & Z & B). destruct (h2req _); [|destruct B]. destruct B as [<-|[]]. cbn in E. injection E as ->. contradiction.
Qed.
Lemma lookup_map (f : nat -> st) zs i : (In i zs -> lookup (map (fun s => (s, f s)) zs) i = Some (f i)) /\ (~ In i zs -> lookup (map (fun s => (s, f s)) zs) i = None).
Proof.
  unfold lookup. induction zs as [|z zs [IH1 IH2]]; [split; [intros []|reflexivity]|]. cbn [map find fst snd]. destruct (Nat.eqb_spec z i) as [->|N]; split; intros I; [reflexivity|destruct I; now left|apply IH1; destruct I; [contradiction|assumption]|apply IH2; intros J; apply I; now right].
Qed.
Lemma k_ccq i : done_on l HFH2State.Local i = true -> lookup (ccq os ks) i = Some Ended.
Proof.
  intros D. unfold ccq. rewrite (proj1 (lookup_map _ _ _)) by (now apply in_ks). rewrite whole_ask, D. unfold stat. now rewrite (D : ended (project i (half HFH2State.Local l)) = true).
Qed.
Lemma k_ccr i : lookup (ccr os ks) i = Some Ended <-> done_on l HFH2State.Remote i = true.
Proof.
  unfold ccr. split.
  - destruct (in_dec Nat.eq_dec i ks) as [I|I]; [rewrite (proj1 (lookup_map _ _ _) I), whole_answer|rewrite (proj2 (lookup_map _ _ _) I); discriminate]. destruct (done_on l HFH2State.Remote i); [reflexivity|]. unfold stat. cbn [ended existsb]. destruct (reset _ _); discriminate.
  - intros D. rewrite (proj1 (lookup_map _ _ _)) by (apply in_ks; exact (proj1 (kp_answer _ G _ D))). rewrite whole_answer, D. unfold stat. now rewrite (D : ended (project i (half HFH2State.Remote l)) = true).
Qed.
Lemma k_keys : map fst (ccq os ks) = ks /\ map fst (ccr os ks) = ks.
Proof. unfold ccq, ccr. rewrite !map_map. cbn [fst]. split; apply map_id. Qed.
Lemma k_covers : (forall i e d, In (i, e) (half d l) -> done_on l HFH2State.Local i = true) -> covers l ks = true.
Proof.
  intros H. unfold covers. apply forallb_forall. intros i I. unfold astreams in I. apply filter_In in I as [I _]. apply in_map_iff in I as ([j e] & E & I). cbn in E. subst j. apply existsb_exists. exists i. split; [|apply Nat.eqb_refl]. apply in_ks. apply in_app_or in I as [I|I]; eauto.
Qed.
End End.

(** ** Both ends of the HTTP/2 connection *)
Lemma fit_final m fs b : Fit m fs b -> XRun.interim_fs fs = false.
Proof.
  intros (r & -> & _ & Ft & _ & L). destruct (RefH2App.ft_code _ _ Ft) as [L1 _]. destruct (status_text _ L1 L) as (_ & a & z & E1 & E2). unfold XRun.interim_fs, XRun.lookup, RefH2App.section_of. cbn [find fst]. change (bytes_eqb (U ":status") (U ":status")) with true. cbn iota. cbn [snd]. now rewrite E1.
Qed.
Lemma ended_some (es : list HFH2Frames.event) : RefH2Duo.ended es = true -> es <> [].
Proof. intros E ->. discriminate E. Qed.
Lemma turned_half os : half HFH2State.Remote (mirror os) = half HFH2State.Local os.
Proof. unfold mirror, half. induction os as [|o os IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. destruct o as [[]| [] | |]; reflexivity. Qed.
(** What the two ends' logs have to say to each other: the messages that
    are whole at one end were written by the other. *)
Record Ends (jobs : list job) (S : table) (y : core) : Prop := {
  en_cl_asks : forall i, done_on (cl_seen y) HFH2State.Local i = true -> exists j, In (i, j) (asks jobs) /\ RefH2Duo.full (ask_fields j) (content_of j) (project i (half HFH2State.Local (cl_seen y)));
  en_gw_asks : forall i, done_on (gw_seen y) HFH2State.Local i = true -> done_on (cl_seen y) HFH2State.Local i = true /\ exists j, In (i, j) (asks jobs) /\ RefH2Duo.full (ask_fields j) (content_of j) (project i (half HFH2State.Local (gw_seen y)));
  en_gw_answers : forall i, done_on (gw_seen y) HFH2State.Remote i = true -> done_on (gw_seen y) HFH2State.Local i = true /\ exists fs b, S i = Some (fs, b) /\ RefH2Duo.full fs b (project i (half HFH2State.Remote (gw_seen y))) /\ XRun.interim_fs fs = false;
  en_cl_answers : forall i, done_on (cl_seen y) HFH2State.Remote i = true -> done_on (gw_seen y) HFH2State.Remote i = true /\ done_on (cl_seen y) HFH2State.Local i = true /\ exists fs b, S i = Some (fs, b) /\ RefH2Duo.full fs b (project i (half HFH2State.Remote (cl_seen y))) /\ XRun.interim_fs fs = false }.
Section Reached.
Variables (jobs : list job) (y : core) (P Q : list RefH2Notes.note).
Hypothesis H : Hop jobs y P Q.
Let S := settled (y_g y).
Let lc := cl_seen y.
Let lg := gw_seen y.
Let wc := k_watch (m_link (y_c y)).
Let ws := watch_of (y_g y).
Let T : Trio jobs S wc ws P Q := RefH2Pair.ps_still _ _ _ _ _ _ _ _ (ho_client _ _ _ _ H).
Lemma gw_q i : project i (half HFH2State.Local lg) = request_of Server i (w_seen ws).
Proof. unfold lg, gw_seen. now rewrite mirror_half. Qed.
Lemma gw_r i : project i (half HFH2State.Remote lg) = reply_of Server i (w_seen ws).
Proof. unfold lg, gw_seen. now rewrite turned_half. Qed.
Lemma x_cl_asks i : done_on lc HFH2State.Local i = true -> exists j, In (i, j) (asks jobs) /\ RefH2Duo.full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)).
Proof.
  intros D. change (RefH2Duo.ended (request_of Client i (w_seen wc)) = true) in D. destruct (request_of Client i (w_seen wc)) as [|u z] eqn:E; [discriminate D|]. destruct (project_in _ _ _ _ E) as (e & I).
  destruct (RefH2Safe.cs_mine _ _ (RefH2Safe.we_shape _ _ _ (tr_client _ _ _ _ _ _ T)) i e I) as (j & Ij). exists j. split; [exact Ij|]. rewrite <- E in *. exact (RefH2Duo.script_ended _ _ _ (tr_ask _ _ _ _ _ _ T _ _ Ij) D).
Qed.
Lemma x_gw_asks i : done_on lg HFH2State.Local i = true -> done_on lc HFH2State.Local i = true /\ exists j, In (i, j) (asks jobs) /\ RefH2Duo.full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)).
Proof.
  intros D. unfold done_on in D. rewrite gw_q in D. pose proof (ended_some _ D) as N. destruct (asked_of _ _ _ _ _ _ i T N) as (j & Ij & _ & _ & Sc). pose proof (RefH2Duo.script_ended _ _ _ Sc D) as Fu. split; [|eauto].
  destruct (RefH2Duo.behind _ _ _ _ _ i (tr_up _ _ _ _ _ _ T)) as (z & Z). pose proof (tr_ask _ _ _ _ _ _ T _ _ Ij) as K. unfold request_of in K, Fu. cbn [asking] in K, Fu. rewrite Z in K. pose proof (RefH2Duo.full_stops _ _ _ _ Fu K) as ->. rewrite app_nil_r in Z.
  change (RefH2Duo.ended (project i (half HFH2State.Local (w_seen wc))) = true). rewrite Z. exact (RefH2Duo.full_ended _ _ _ Fu).
Qed.
Lemma x_gw_answers i : done_on lg HFH2State.Remote i = true -> done_on lg HFH2State.Local i = true /\ exists fs b, S i = Some (fs, b) /\ RefH2Duo.full fs b (reply_of Server i (w_seen ws)) /\ XRun.interim_fs fs = false.
Proof.
  intros D. unfold done_on in *. rewrite gw_r in D. rewrite gw_q. pose proof (ended_some _ D) as N. destruct (answer_state _ _ _ _ _ _ i T N) as (j & fs & b & Ij & J & _ & _ & Fu & Si & Sc). split; [exact (RefH2Duo.full_ended _ _ _ Fu)|]. exists fs, b. split; [exact Si|].
  split; [exact (RefH2Duo.script_ended _ _ _ Sc D)|]. destruct (RefH2Duo.job_facts _ J) as (m & M & _). exact (fit_final _ _ _ (tr_fit _ _ _ _ _ _ T _ _ _ _ _ Si Ij M)).
Qed.
Lemma x_cl_answers i : done_on lc HFH2State.Remote i = true -> done_on lg HFH2State.Remote i = true /\ done_on lc HFH2State.Local i = true /\ exists fs b, S i = Some (fs, b) /\ RefH2Duo.full fs b (reply_of Client i (w_seen wc)) /\ XRun.interim_fs fs = false.
Proof.
  intros D. change (RefH2Duo.ended (reply_of Client i (w_seen wc)) = true) in D. destruct (RefH2Duo.behind _ _ _ _ _ i (tr_down _ _ _ _ _ _ T)) as (z & Z). change (reply_of Server i (w_seen ws) = reply_of Client i (w_seen wc) ++ z) in Z.
  assert (N : reply_of Server i (w_seen ws) <> []) by (rewrite Z; intros E; apply app_eq_nil in E as [E _]; rewrite E in D; discriminate D). destruct (answer_state _ _ _ _ _ _ i T N) as (j & fs & b & Ij & J & Fc & _ & Fu & Si & Sc).
  rewrite Z in Sc. pose proof (RefH2Duo.script_ended _ _ _ (RefH2Duo.script_prefix _ _ _ _ Sc) D) as Fr. pose proof (RefH2Duo.full_stops _ _ _ _ Fr Sc) as ->. rewrite app_nil_r in Z.
  split; [unfold done_on; rewrite gw_r, Z; exact D|]. split; [exact (RefH2Duo.full_ended _ _ _ Fc)|]. exists fs, b. split; [exact Si|]. split; [exact Fr|]. destruct (RefH2Duo.job_facts _ J) as (m & M & _). exact (fit_final _ _ _ (tr_fit _ _ _ _ _ _ T _ _ _ _ _ Si Ij M)).
Qed.
Theorem exec_ends : Ends jobs S y.
Proof.
  constructor.
  - exact x_cl_asks.
  - intros i D. rewrite gw_q. exact (x_gw_asks _ D).
  - intros i D. rewrite gw_r. exact (x_gw_answers _ D).
  - exact x_cl_answers.
Qed.
End Reached.
Section HopA.
Variables (jobs : list job) (S : table) (y : core).
Hypothesis H : Ends jobs S y.
Let lc := cl_seen y.
Let lg := gw_seen y.
Let cl_asks := en_cl_asks _ _ _ H.
Let gw_asks := en_gw_asks _ _ _ H.
Let gw_answers := en_gw_answers _ _ _ H.
Let cl_answers := en_cl_answers _ _ _ H.
Lemma kept_c : Kept jobs S lc.
Proof. constructor; [exact cl_asks|]. intros i D. exact (proj2 (cl_answers _ D)). Qed.
Lemma kept_g : Kept jobs S lg.
Proof. constructor; intros i D; [exact (proj2 (gw_asks _ D))|exact (gw_answers _ D)]. Qed.
Let oc := wholes lc.
Let og := wholes lg.
Let o := hopA y.
Lemma a_wq v : In v (w (rqs o)) <-> exists i j, In (i, j) (asks jobs) /\ done_on lc HFH2State.Local i = true /\ v = Wr (i, 0) (Some i) (qv j).
Proof. exact (k_creq _ _ _ kept_c v). Qed.
Lemma a_rq v : In v (r (rqs o)) -> exists n i j, In (i, j) (asks jobs) /\ done_on lg HFH2State.Local i = true /\ v = Rd n (Some i) (Some (i, 0)) (qv j).
Proof. intros I. apply delivered_in in I as (n & v' & I & ->). apply indexed_in, (k_creq _ _ _ kept_g) in I as (i & j & A & B & ->). exists n, i, j. auto. Qed.
Lemma in_delivered {V} (l : list (@wrec V)) v : In v l -> exists n, In (Rd n (wk v) (Some (wi v)) (wv v)) (delivered l).
Proof. intros I. apply In_nth_error in I as (n & E). exists n. unfold delivered. apply in_map_iff. exists (n, v). split; [reflexivity|exact (indexed_has _ _ _ E)]. Qed.
Lemma a_rq_in i j : In (i, j) (asks jobs) -> done_on lg HFH2State.Local i = true -> exists n, In (Rd n (Some i) (Some (i, 0)) (qv j)) (r (rqs o)).
Proof. intros A B. exact (in_delivered _ (Wr (i, 0) (Some i) (qv j)) (proj2 (k_creq _ _ _ kept_g _) (ex_intro _ i (ex_intro _ j (conj A (conj B eq_refl)))))). Qed.
Lemma a_wr v : In v (w (rsp o)) <-> exists i fs b, S i = Some (fs, b) /\ done_on lg HFH2State.Remote i = true /\ v = Wr (i, 0) (Some i) (fnview fs b []).
Proof. exact (k_rw _ _ _ kept_g v). Qed.
Lemma a_rr v : In v (r (rsp o)) -> exists n i fs b, S i = Some (fs, b) /\ done_on lc HFH2State.Remote i = true /\ v = Rd n (Some i) (Some (i, 0)) (fnview fs b []).
Proof. intros I. change (In v (delivered (rw oc (ones oc)))) in I. apply delivered_in in I as (n & v' & I & ->). apply indexed_in, (k_rw _ _ _ kept_c) in I as (i & fs & b & A & B & ->). exists n, i, fs, b. auto. Qed.
Lemma a_rr_in i fs b : S i = Some (fs, b) -> done_on lc HFH2State.Remote i = true -> exists n, In (Rd n (Some i) (Some (i, 0)) (fnview fs b [])) (r (rsp o)).
Proof. intros A B. exact (in_delivered _ (Wr (i, 0) (Some i) (fnview fs b [])) (proj2 (k_rw _ _ _ kept_c _) (ex_intro _ i (ex_intro _ fs (ex_intro _ b (conj A (conj B eq_refl))))))). Qed.
Lemma keys_w {V} (l : list (@wrec V)) k : In k (somes (map wk l)) <-> exists v, In v l /\ wk v = Some k.
Proof. rewrite somes_in, in_map_iff. split; intros (v & A & B); eauto. Qed.
Lemma keys_r {V} (l : list (@rrec V)) k : In k (somes (map rk l)) <-> exists v, In v l /\ rk v = Some k.
Proof. rewrite somes_in, in_map_iff. split; intros (v & A & B); eauto. Qed.
Lemma a_wkeys i : In i (wkeys (rqs o)) <-> done_on lc HFH2State.Local i = true.
Proof.
  unfold wkeys. rewrite keys_w. split; [intros (v & I & K); apply a_wq in I as (i' & j & _ & D & ->); injection K as <-; exact D|]. intros D. destruct (cl_asks _ D) as (j & I & _). exists (Wr (i, 0) (Some i) (qv j)). split; [apply a_wq; eauto|reflexivity].
Qed.
Lemma a_rkeys i : In i (rkeys (rqs o)) <-> done_on lg HFH2State.Local i = true.
Proof.
  unfold rkeys. rewrite keys_r. split; [intros (v & I & K); apply a_rq in I as (n & i' & j & _ & D & ->); injection K as <-; exact D|]. intros D. destruct (gw_asks _ D) as (_ & j & I & _). destruct (a_rq_in _ _ I D) as (n & Z). eauto.
Qed.
Lemma a_dir_nodup : NoDup (map wi (creq oc (ones oc))) /\ NoDup (map wi (creq og (ones og))) /\ NoDup (map wi (rw og (ones og))) /\ NoDup (map wi (rw oc (ones oc))).
Proof. repeat split; try (apply creq_nodup); apply rw_nodup, ks_nodup. Qed.
Lemma rp_nodup {V} (l : list (@wrec V)) : NoDup (map rp (delivered l)).
Proof. unfold delivered. rewrite map_map. cbn [rp]. match goal with |- NoDup ?z => change z with (map fst (indexed l)) end. rewrite indexed_keys. apply seq_NoDup. Qed.
Theorem hop_a_wf : WF o.
Proof.
  destruct a_dir_nodup as (N1 & N2 & N3 & N4).
  assert (Z : forall l, Kept jobs S l -> let ks := ones (wholes l) in NoDup (map fst (ccq (wholes l) ks)) /\ NoDup (map fst (ccr (wholes l) ks)) /\ (forall i, In i (map fst (ccq (wholes l) ks)) -> done_on l HFH2State.Local i = true) /\ (forall i, In i (map fst (ccr (wholes l) ks)) -> done_on l HFH2State.Local i = true)).
  { intros l K. cbv zeta. destruct (k_keys l) as [-> ->]. split; [apply ks_nodup|]. split; [apply ks_nodup|]. split; intros i I; exact (proj1 (in_ks _ _ _ K i) I). }
  destruct (Z _ kept_c) as (A1 & A2 & A3 & A4). destruct (Z _ kept_g) as (B1 & B2 & B3 & B4).
  split; [split; [exact N1|apply rp_nodup]|]. split; [split; [exact N3|exact (rp_nodup (rw oc (ones oc)))]|]. split; [split|].
  - intros v I. apply a_wq in I as (i & j & _ & _ & ->). discriminate.
  - intros v I. apply a_rq in I as (n & i & j & _ & _ & ->). discriminate.
  - split; [split; [exact A1|intros i I; apply a_wkeys; auto]|]. split; [split; [exact A2|intros i I; apply a_wkeys; auto]|]. split; [split; [exact B1|intros i I; apply a_rkeys; auto]|]. split; [exact B2|intros i I; apply a_rkeys; auto].
Qed.
Theorem hop_a_consistent : ~ Conflict vok1 final1 o.
Proof.
  destruct a_dir_nodup as (N1 & N2 & N3 & N4). assert (SqO : SrcOnce (rqs o)) by (exact (delivered_once (creq oc (ones oc)) _ true true N2)). assert (SrO : SrcOnce (rsp o)) by (exact (delivered_once (rw og (ones og)) (rw oc (ones oc)) true true N4)).
  intros [A|[A|[A|[A|[A|A]]]]].
  - revert A. apply noconf_dir; [exact N1|exact SqO|]. intros v I. apply a_rq in I as (n & i & j & Ij & D & ->). left. exists (Wr (i, 0) (Some i) (qv j)). split; [apply a_wq; exists i, j; split; [exact Ij|split; [exact (proj1 (gw_asks _ D))|reflexivity]]|]. split; [reflexivity|]. split; [reflexivity|]. apply vok1_refl.
  - revert A. apply noconf_dir; [exact N3|exact SrO|]. intros v I. apply a_rr in I as (n & i & fs & b & Si & D & ->). left. exists (Wr (i, 0) (Some i) (fnview fs b [])). split; [apply a_wr; exists i, fs, b; split; [exact Si|split; [exact (proj1 (cl_answers _ D))|reflexivity]]|]. split; [reflexivity|]. split; [reflexivity|]. apply vok1_refl.
  - destruct A as [(_ & i & I & N)|(_ & i & I & N)]; apply N.
    + unfold wkeys in I. apply keys_w in I as (v & I & K). apply a_wr in I as (i' & fs & b & _ & D & ->). injection K as ->. apply a_rkeys. exact (proj1 (gw_answers _ D)).
    + unfold rkeys in I. apply keys_r in I as (v & I & K). apply a_rr in I as (n & i' & fs & b & _ & D & ->). injection K as ->. apply a_wkeys. exact (proj1 (proj2 (cl_answers _ D))).
  - destruct A as (u & v & i & I & I' & Np & K & K' & _). apply Np. pose proof I as J. pose proof I' as J'. apply a_rr in I as (n & i1 & ? & ? & _ & _ & ->). apply a_rr in I' as (n' & i2 & ? & ? & _ & _ & ->). cbn in K, K'. injection K as ->. injection K' as ->. exact (SrO _ _ _ J J' eq_refl eq_refl).
  - revert A. apply noend. intros i E. apply (k_ccq _ _ _ kept_c). apply lookup_key in E. change (map fst (sq o)) with (map fst (ccq og (ones og))) in E. destruct (k_keys lg) as [Kk _]. fold og in Kk. rewrite Kk in E. apply (in_ks _ _ _ kept_g) in E. exact (proj1 (gw_asks _ E)).
  - revert A. apply noend. intros i E. apply (k_ccr _ _ _ kept_c) in E. apply (k_ccr _ _ _ kept_g). exact (proj1 (cl_answers _ E)).
Qed.
End HopA.
