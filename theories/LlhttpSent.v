(** * DELTA: llhttp on a request that a front end wrote

    Node.js answers a request that its parser refuses, also when the refused
    octets belong to a body whose request has its response already
    (server.js, onParserExecuteCommon).  Can that happen behind nginx?

    - [ll_req_err]: what llhttp refuses, it refuses whatever comes after; so
      no part of a request that it accepts is refused ([ll_req_part]);
    - [head_whole]: let the text be a request with a Content-Length that is
      right, no Transfer-Encoding and no Upgrade.  If llhttp has read its head
      ([headed]), it reads the whole of it and stops where it ends;
    - [no_refusal]: so no part of such a text that has the whole head is
      refused.  Only the head can be.

    Little is asked of the text ([Plain_line], [Plain_field]): no part of it
    contains what ends it.  Controls in values, letters of any case, octets
    from 0x80 on: llhttp may refuse them, in the head.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation HapReqLine HapHeaders H1Ser Llhttp LlhttpHeaders LlhttpReq ReqFwd ReqFwdSp NgxNode.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The head of a message, once read *)
Definition headed (x : bytes) : Prop := exists m u v x1 s fs x2, ll_reqline x = QDone m u v x1 /\ ll_headers lx0 x1 = HDone s fs x2.
Lemma headed_more x z : headed x -> headed (x ++ z).
Proof.
  intros (m & u & v & x1 & s & fs & x2 & Hl & Hh).
  destruct (ll_reqline_indep _ _ _ _ _ Hl) as (p1 & -> & P1). destruct (ll_headers_indep _ _ _ _ _ Hh) as (p2 & -> & P2).
  exists m, u, v, (p2 ++ x2 ++ z), s, fs, (x2 ++ z). split; [rewrite <- !app_assoc; apply P1|apply P2].
Qed.

(** ** The fields *)
Definition blank_ends (v : bytes) : bytes := rtrim (ltrim v).
Definition seen_f (f : field) : field := (fst f, blank_ends (snd f)).
Definition free (l : bytes) (b : byte) : Prop := ~ In b l.
Definition run (st : lst) (s : lx) (acc : list field) (x : bytes) : hres := lrun (S (length x)) st s acc x.
Lemma run_cons st s acc c x : run st s acc (c :: x) = lgo (S (length x)) x (lstep st c) s acc.
Proof. unfold run. cbn [length]. apply lrun_cons. Qed.

Lemma name_run n : forall a s acc x s' fs r, Forall (fun b => b <> COLON) n -> run (LName a) s acc (n ++ COLON :: x) = HDone s' fs r ->
  run (LL1Sp (rev n ++ a)) s acc x = HDone s' fs r.
Proof.
  induction n as [|c n IH]; intros a s acc x s' fs r F H; cbn [app] in H; rewrite run_cons in H; cbn [lstep] in H; unfold lname_step in H.
  - change (hap_tok COLON) with false in H. cbn iota in H. rewrite (proj2 (byte_eqb_eq COLON COLON) eq_refl) in H.
    destruct (is_nil a); [discriminate|exact H].
  - inversion F as [|? ? Hc F']; subst. destruct (hap_tok c).
    + cbn [rev]. rewrite <- app_assoc. exact (IH _ _ _ _ _ _ _ F' H).
    + destruct (byte_eqb c COLON) eqn:E; [apply byte_eqb_eq in E; contradiction|discriminate].
Qed.
Lemma first_name c n s acc x s' fs r : Forall (fun b => b <> COLON /\ b <> CR) (c :: n) -> run LFirst s acc ((c :: n) ++ COLON :: x) = HDone s' fs r ->
  run (LL1Sp (rev (c :: n))) s acc x = HDone s' fs r.
Proof.
  intros F H. inversion F as [|? ? [Hc Hr] F']; subst. cbn [app] in H. rewrite run_cons in H. cbn [lstep] in H. unfold lfirst_step in H.
  destruct (byte_eqb c CR) eqn:E; [apply byte_eqb_eq in E; contradiction|]. destruct (byte_eqb c LF); [discriminate|].
  unfold lname_step in H. destruct (hap_tok c); [|destruct (byte_eqb c COLON); discriminate].
  cbn [rev]. apply name_run; [|exact H]. eapply Forall_impl; [|exact F']. intros b (B & _). exact B.
Qed.
Lemma value_run v : forall n w s acc x s' fs r, Forall (fun b => b <> CR) v -> run (LVal n w) s acc (v ++ CR :: LF :: x) = HDone s' fs r ->
  run (LL2Lws n (rev v ++ w)) s acc x = HDone s' fs r.
Proof.
  induction v as [|c v IH]; intros n w s acc x s' fs r F H; cbn [app] in H; rewrite run_cons in H; cbn [lstep] in H.
  - change (vb CR) with false in H. cbn iota in H. change (byte_eqb CR CR) with true in H. cbn iota in H. cbn [lgo] in H.
    change (run (LL2Lf n w) s acc (LF :: x) = HDone s' fs r) in H. rewrite run_cons in H. exact H.
  - inversion F as [|? ? Hc F']; subst. destruct (vb c).
    + cbn [rev]. rewrite <- app_assoc. exact (IH _ _ _ _ _ _ _ _ F' H).
    + destruct (byte_eqb c CR) eqn:E; [apply byte_eqb_eq in E; contradiction|discriminate].
Qed.
Lemma spht_same c : hap_spht c = is_sp_htab c.
Proof. destruct c; reflexivity. Qed.
(** After a line the next octet says that the field is whole. *)
Lemma line_run v : forall n s acc c x s' fs r, Forall (fun b => b <> CR) v -> hap_spht c = false ->
  run (LL1Sp n) s acc (v ++ CR :: LF :: c :: x) = HDone s' fs r ->
  exists s1, lindex s (rev n, blank_ends v) = Some s1 /\ run LFirst s1 ((rev n, blank_ends v) :: acc) (c :: x) = HDone s' fs r.
Proof.
  induction v as [|b v IH]; intros n s acc c x s' fs r F Hc H; cbn [app] in H; rewrite run_cons in H; cbn [lstep] in H.
  - change (hap_spht CR) with false in H. change (byte_eqb CR CR) with true in H. cbn iota in H. cbn [lgo] in H.
    change (run (LL1Lf n) s acc (LF :: c :: x) = HDone s' fs r) in H. rewrite run_cons in H. cbn [lstep] in H. change (byte_eqb LF LF) with true in H. cbn iota in H. cbn [lgo] in H.
    change (run (LL1Lws n) s acc (c :: x) = HDone s' fs r) in H. rewrite run_cons in H. cbn [lstep] in H. rewrite Hc in H. cbn [lgo] in H.
    change (blank_ends []) with (@nil byte). destruct (lindex s (rev n, [])) as [s1|] eqn:L; [|discriminate]. exists s1. split; [first [exact L|reflexivity]|]. rewrite run_cons. exact H.
  - inversion F as [|? ? Hb F']; subst. destruct (hap_spht b) eqn:Es.
    + cbn [lgo] in H. replace (blank_ends (b :: v)) with (blank_ends v) by (unfold blank_ends; cbn [ltrim]; rewrite <- spht_same, Es; reflexivity).
      exact (IH _ _ _ _ _ _ _ _ F' Hc H).
    + destruct (byte_eqb b CR) eqn:E; [apply byte_eqb_eq in E; contradiction|]. destruct (vb b); [|discriminate]. cbn [lgo] in H.
      apply (value_run v n [b] s acc (c :: x) s' fs r F') in H. rewrite run_cons in H. cbn [lstep] in H. rewrite Hc in H. cbn [lgo] in H.
      replace (rtrim (rev (rev v ++ [b]))) with (blank_ends (b :: v)) in H.
      2: { rewrite rev_app_distr, rev_involutive. unfold blank_ends. cbn [ltrim rev app]. rewrite <- spht_same, Es. reflexivity. }
      destruct (lindex s (rev n, blank_ends (b :: v))) as [s1|] eqn:L; [|discriminate]. exists s1. split; [first [exact L|reflexivity]|]. rewrite run_cons. exact H.
Qed.

(** What a front end may write: a method, a target, names and values that do
    not contain what ends them.  The rest is for llhttp to refuse. *)
Record Plain_field (f : field) : Prop := mkPlainF {
  pl_name : fst f <> []; pl_chars : Forall (fun b => b <> COLON /\ b <> CR) (fst f); pl_blank : Forall (fun b => hap_spht b = false) (fst f); pl_value : Forall (fun b => b <> CR) (snd f) }.
Lemma fields_run fs : forall s acc y s' fs' r, Forall Plain_field fs -> run LFirst s acc (flat_map ser_field_sp fs ++ CRLF_b ++ y) = HDone s' fs' r ->
  lindex_all s (map seen_f fs) = Some s' /\ fs' = rev acc ++ map seen_f fs /\ r = y.
Proof.
  induction fs as [|[n v] fs IH]; intros s acc y s' fs' r F H.
  - cbn [flat_map app] in H. change (run LLastLf s acc (LF :: y) = HDone s' fs' r) in H. change (HDone s (rev acc) y = HDone s' fs' r) in H. injection H as <- <- <-.
    cbn. rewrite app_nil_r. auto.
  - inversion F as [|? ? [N C B V] F']; subst. cbn [fst snd] in *. cbn [flat_map] in H.
    set (z := flat_map ser_field_sp fs ++ CRLF_b ++ y) in *.
    replace ((ser_field_sp (n, v) ++ flat_map ser_field_sp fs) ++ CRLF_b ++ y) with (n ++ COLON :: (SP :: v) ++ CR :: LF :: z) in H.
    2: { unfold ser_field_sp, z. cbn [fst snd]. unfold CRLF_b at 1. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity. }
    destruct n as [|c n]; [congruence|]. apply first_name in H; [|exact C].
    assert (Z : exists d w, z = d :: w /\ hap_spht d = false).
    { unfold z. destruct F' as [|[[|d n'] v'] fs2 [N2 _ B2 _] _]; [do 2 eexists; split; reflexivity|cbn in N2; congruence|].
      cbn [flat_map]. unfold ser_field_sp at 1. cbn [fst snd app]. do 2 eexists. split; [reflexivity|]. inversion B2; assumption. }
    destruct Z as (d & w & Ez & Hd). rewrite Ez in H.
    apply line_run in H; [|constructor; [discriminate|exact V]|exact Hd]. rewrite rev_involutive in H. destruct H as (s1 & L & H). rewrite <- Ez in H.
    replace (blank_ends (SP :: v)) with (blank_ends v) in * by reflexivity.
    destruct (IH _ _ _ _ _ _ F' H) as (La & -> & ->). cbn [map lindex_all]. change (seen_f (c :: n, v)) with (c :: n, blank_ends v). rewrite L.
    split; [exact La|]. split; [|reflexivity]. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

(** ** The request line *)
Definition rgo (st : rst) (x : bytes) : qres := rrun (S (length x)) st x.
Lemma rgo_cons st c x : rgo st (c :: x) = match rstep st c with RNx st' => rgo st' x | RLine m u v => QDone (rev m) (rev u) v x | RBad => QErr end.
Proof. reflexivity. Qed.
Lemma method_run m : forall a x m' u' v' r, Forall (fun b => b <> SP) m -> rgo (RMeth a) (m ++ SP :: x) = QDone m' u' v' r -> rgo (RSps (rev m ++ a)) x = QDone m' u' v' r.
Proof.
  induction m as [|c m IH]; intros a x m' u' v' r F H; cbn [app] in H; rewrite rgo_cons in H; cbn [rstep] in H.
  - change (byte_eqb SP SP) with true in H. cbn iota in H. destruct (mem (rev a) m_all); [exact H|discriminate].
  - inversion F as [|? ? Hc F']; subst. destruct (byte_eqb c SP) eqn:E; [apply byte_eqb_eq in E; contradiction|].
    destruct (meth_prefix (rev (c :: a))); [|discriminate]. cbn [rev]. rewrite <- app_assoc. exact (IH _ _ _ _ _ _ F' H).
Qed.
Lemma target_run u : forall m st a x m' u' v' r, Forall (fun b => is_end b = false) u -> st = UPath \/ st = UQuery \/ st = UFrag ->
  rgo (RUrl m st a) (u ++ SP :: x) = QDone m' u' v' r -> rgo (RHttpStart m (rev u ++ a)) x = QDone m' u' v' r.
Proof.
  induction u as [|c u IH]; intros m st a x m' u' v' r F S H; cbn [app] in H; rewrite rgo_cons in H; cbn [rstep] in H.
  - destruct S as [->|[->| ->]]; exact H.
  - inversion F as [|? ? Hc F']; subst. cbn [rev]. rewrite <- app_assoc.
    unfold ustep in H. destruct (byte_eqb c HTAB || byte_eqb c x0c); [discriminate|].
    destruct S as [->|[->| ->]]; unfold qof_step in H; rewrite Hc in H;
      repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate; (eapply IH; [exact F'| |exact H]); auto.
Qed.
Lemma pri_never x : forall k m u v r, rgo (RPri k) x <> QDone m u v r.
Proof. induction x as [|c x IH]; intros k m u v r; [discriminate|]. rewrite rgo_cons. cbn [rstep]. destruct (_ && _); [apply IH|discriminate]. Qed.
Lemma version_run m u x m' u' v' r : rgo (RHttpStart m u) (s_HTTP11 ++ CRLF_b ++ x) = QDone m' u' v' r ->
  m' = rev m /\ u' = rev u /\ v' = Some (s_HTTP, 1, 1) /\ r = x.
Proof.
  intros H. change (s_HTTP11 ++ CRLF_b ++ x) with (x48 :: x54 :: x54 :: x50 :: x2f :: x31 :: x2e :: x31 :: CR :: LF :: x) in H.
  do 3 (rewrite rgo_cons in H; cbn - [mem rgo] in H). rewrite rgo_cons in H. cbn - [mem rgo] in H.
  destruct (mem (rev m) _); [|discriminate].
  do 3 (rewrite rgo_cons in H; cbn - [mem rgo] in H). rewrite rgo_cons in H. cbn - [mem rgo s_PRI] in H.
  match type of H with context [bytes_eqb (rev m) ?p] => destruct (bytes_eqb (rev m) p) end; [destruct (pri_never _ _ _ _ _ _ H)|].
  do 2 (rewrite rgo_cons in H; cbn - [mem rgo] in H). injection H as <- <- <- <-. auto.
Qed.
Record Plain_line (m t : bytes) : Prop := mkPlainL {
  pn_method : m <> [] /\ Forall (fun b => is_end b = false) m; pn_connect : bytes_eqb m s_CONNECT = false;
  pn_target : exists u, t = x2f :: u /\ Forall (fun b => is_end b = false) u }.
Lemma line_sent m t x m' u' v' r : Plain_line m t -> ll_reqline (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ x) = QDone m' u' v' r ->
  m' = m /\ u' = t /\ v' = Some (s_HTTP, 1, 1) /\ r = x.
Proof.
  intros [(N & M) C (u & -> & U)] H. change (rgo RStart (m ++ SP :: (x2f :: u) ++ SP :: s_HTTP11 ++ CRLF_b ++ x) = QDone m' u' v' r) in H.
  destruct m as [|c m]; [congruence|]. cbn [app] in H. rewrite rgo_cons in H. cbn [rstep] in H. inversion M as [|? ? Mc M']; subst.
  assert (E : byte_eqb c CR || byte_eqb c LF = false) by (unfold is_end in Mc; destruct (byte_eqb c SP); [discriminate|exact Mc]). rewrite E in H.
  destruct (meth_prefix [c]); [|discriminate]. apply method_run in H.
  2: { eapply Forall_impl; [|exact M']. intros b B Q. subst b. discriminate B. }
  change (rev m ++ [c]) with (rev (c :: m)) in H. rewrite rgo_cons in H. cbn [rstep] in H. change (byte_eqb x2f SP) with false in H. cbn iota in H.
  rewrite rev_involutive, connect_name, C in H. change (ustep (rev (c :: m)) UStart [] x2f) with (RNx (RUrl (rev (c :: m)) UPath [x2f])) in H. cbn iota in H.
  apply target_run in H; [|exact U|auto]. apply version_run in H as (-> & -> & -> & ->).
  rewrite rev_app_distr, !rev_involutive. auto.
Qed.

(** ** The whole request *)
Definition Length_says (fs : list field) (b : bytes) : Prop :=
  field_values s_transfer_encoding fs = [] /\ (field_values s_content_length fs = [] /\ b = [] \/ field_values s_content_length fs = [dec (length b)]).
Lemma seen_values nm fs : field_values nm (map seen_f fs) = map blank_ends (field_values nm fs).
Proof.
  unfold field_values. induction fs as [|[n v] fs IH]; [reflexivity|]. cbn [map filter seen_f fst snd].
  destruct (bytes_eqb (lower n) nm); cbn [map snd]; rewrite IH; reflexivity.
Qed.
Lemma dec_digits n : Forall (fun b => is_digit b = true) (dec n).
Proof. destruct (plus_charclass DIGIT _ eq_refl (proj1 (dec_ok n))) as (_ & F). eapply Forall_impl; [|exact F]. intros b M. cbv beta in M. destruct b; first [reflexivity|vm_compute in M; discriminate M]. Qed.
Lemma dec_ends n : blank_ends (dec n) = dec n.
Proof.
  assert (No : forall u, Forall (fun b => is_digit b = true) u -> ltrim u = u) by (intros u [|b w B _]; [reflexivity|]; cbn [ltrim]; rewrite (digit_nsp _ B); reflexivity).
  unfold blank_ends, rtrim. rewrite (No _ (dec_digits n)), (No (rev _)), rev_involutive; [reflexivity|]. apply Forall_rev, dec_digits.
Qed.

(** Once llhttp has read the head of such a request, it reads the body that
    was meant, and stops at its end. *)
Theorem head_whole hx m t fs b y : Plain_line m t -> Forall Plain_field fs -> Length_says fs b -> field_values s_upgrade_h fs = [] ->
  headed (qser_sp hx m t fs QLen b ++ y) ->
  exists s e, ll_req (qser_sp hx m t fs QLen b ++ y) = LAccept m t (Some (s_HTTP, 1, 1)) (map seen_f fs) s b [] y e /\ e <> MUpgrade.
Proof.
  intros L F (Te & Cl) Up (m1 & u1 & v1 & x1 & s & fs1 & x2 & Hl & Hh).
  assert (Q : qser_sp hx m t fs QLen b ++ y = m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field_sp fs ++ CRLF_b ++ b ++ y).
  { unfold qser_sp. cbn [qpayload]. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity. }
  rewrite Q in *. clear Q. unfold ll_req. rewrite Hl. pose proof Hl as Hl'. apply (line_sent _ _ _ _ _ _ _ L) in Hl' as (-> & -> & -> & ->). rewrite Hh.
  pose proof (fields_run fs lx0 [] (b ++ y) s fs1 x2 F Hh) as (La & -> & ->). cbn [rev app].
  pose proof (lindex_all_te _ _ _ La) as T. rewrite seen_values, Te in T. cbn in T.
  assert (Ch : lx_chunked s = false) by (destruct (lx_chunked s) eqn:E; [rewrite (lindex_all_chunked _ _ _ La (fun X => X) E) in T; discriminate|reflexivity]).
  assert (Ug : lx_upg s = false) by (rewrite (lindex_all_upg _ _ _ (ltac:(rewrite seen_values, Up; reflexivity)) La); reflexivity).
  pose proof (lindex_all_cl _ _ _ La) as K. cbn [lx_cl lx0] in K. rewrite seen_values in K.
  cbv zeta. rewrite Ug, connect_name, (pn_connect _ _ L), Ch, T. cbn [andb orb].
  assert (Fin : forall v, fin s v false <> MUpgrade) by (intros v; unfold fin; destruct (keep s v); discriminate).
  destruct K as [(Kf & ->)|(v & k & Kf & _ & Ks & ->)].
  - destruct Cl as [(_ & ->)|Cl]; [|rewrite Cl in Kf; discriminate Kf]. do 2 eexists. split; [reflexivity|exact (Fin (Some (s_HTTP, 1, 1)))].
  - destruct Cl as [(Cl & _)|Cl]; rewrite Cl in Kf; [discriminate Kf|]. cbn [map] in Kf. rewrite dec_ends in Kf. injection Kf as <-.
    destruct (cl_scan_spec _ _ _ Ks) as (_ & V). change (N.to_nat 0) with 0 in V. change (fold_left _ (dec (length b)) 0) with (decimal_value (dec (length b))) in V. rewrite (proj2 (dec_ok _)) in V.
    destruct ((k =? 0)%N) eqn:E0.
    + apply N.eqb_eq in E0. subst k. destruct b; [|discriminate V]. do 2 eexists. split; [reflexivity|apply Fin].
    + rewrite V. replace (length (b ++ y) <? length b) with false by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
      rewrite firstn_app_len, skipn_app_len. do 2 eexists. split; [reflexivity|apply Fin].
Qed.
Lemma rrun_err f : forall st x, rrun f st x = QErr -> forall f' z, length x < f' -> rrun f' st (x ++ z) = QErr.
Proof.
  induction f as [|g IH]; intros st x H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. cbn [rrun] in H.
  intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app rrun].
  destruct (rstep st c) as [st'|m u v|]; [|discriminate|reflexivity].
  apply IH; [exact H|]. cbn in Hl. lia.
Qed.
Lemma ll_reqline_err x z : ll_reqline x = QErr -> ll_reqline (x ++ z) = QErr.
Proof. intros H. apply (rrun_err _ _ _ H). rewrite length_app. lia. Qed.
Lemma csrun_err f : forall st x, csrun f st x = LnErr -> forall f' z, length x < f' -> csrun f' st (x ++ z) = LnErr.
Proof.
  induction f as [|g IH]; intros st x H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. cbn [csrun] in H.
  intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app csrun].
  destruct (cstep st c) as [st'|n|]; [|discriminate|reflexivity].
  apply IH; [exact H|]. cbn in Hl. lia.
Qed.
Lemma chunk_line_err x z : chunk_line x = LnErr -> chunk_line (x ++ z) = LnErr.
Proof. intros H. apply (csrun_err _ _ _ H). rewrite length_app. lia. Qed.
Lemma lrun_err f : forall st s acc x, lrun f st s acc x = HErr ->
  forall f' z, length x < f' -> lrun f' st s acc (x ++ z) = HErr.
Proof.
  induction f as [|g IH]; intros st s acc x H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. rewrite lrun_cons in H.
  intros [|g'] z Hl; [cbn in Hl; lia|]. cbn [app]. rewrite lrun_cons.
  assert (Hg : length x' < g') by (cbn in Hl; lia). clear Hl.
  revert s acc H. induction (lstep st c) as [st'| | |fl k IHk]; intros s0 acc0 H; cbn [lgo] in H |- *.
  - apply (IH _ _ _ _ H). exact Hg.
  - discriminate.
  - reflexivity.
  - destruct (lindex s0 fl) as [s1|]; [|reflexivity]. exact (IHk _ _ H).
Qed.
Lemma ll_headers_err s x z : ll_headers s x = HErr -> ll_headers s (x ++ z) = HErr.
Proof. intros H. apply (lrun_err _ _ _ _ _ H). rewrite length_app. lia. Qed.
Lemma crun_err f : forall s x, crun f s x = CErr ->
  forall f' z, length x < f' -> crun f' s (x ++ z) = CErr.
Proof.
  induction f as [|g IH]; intros s x H; [discriminate|].
  cbn [crun] in H. intros [|g'] z Hl; [lia|]. cbn [crun].
  destruct (chunk_line x) as [n x1| |] eqn:Ec; [|rewrite (chunk_line_err _ _ Ec); reflexivity|discriminate].
  destruct (chunk_line_indep _ _ _ Ec) as (p1 & -> & Hp1).
  assert (Hp0 : 0 < length p1).
  { destruct p1; [|cbn; lia]. specialize (Hp1 []). discriminate Hp1. }
  rewrite <- app_assoc, Hp1. rewrite length_app in Hl.
  destruct ((n =? 0)%N).
  { destruct (ll_headers s x1) eqn:Eh; try discriminate. rewrite (ll_headers_err _ _ _ Eh). reflexivity. }
  set (k := N.to_nat n) in *.
  destruct (length x1 <? k + 2) eqn:El.
  - destruct (is_prefix (skipn k x1) [CR; LF]) eqn:Ep; [discriminate|].
    apply Nat.ltb_lt in El.
    destruct (Nat.le_gt_cases k (length x1)) as [Hk|Hk].
    2: { rewrite skipn_all2 in Ep by lia. discriminate. }
    rewrite skipn_app_le' by lia.
    pose proof (length_skipn k x1) as Lt.
    destruct (skipn k x1) as [|c [|d t]]; [discriminate| |cbn in Lt; lia].
    cbn [is_prefix] in Ep. rewrite andb_true_r in Ep.
    assert (Ep' : byte_eqb CR c = false).
    { destruct (byte_eqb CR c) eqn:E; [|reflexivity]. apply byte_eqb_eq in E. subst c. discriminate. }
    cbn [app is_prefix]. rewrite Ep, Ep'. cbn [andb].
    destruct (length (x1 ++ z) <? k + 2); reflexivity.
  - apply Nat.ltb_ge in El.
    assert (L : (length (x1 ++ z) <? k + 2) = false) by (apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite L, !skipn_app_le' by lia.
    assert (Pf : forall t : bytes, 2 <= length t -> is_prefix [CR; LF] (t ++ z) = is_prefix [CR; LF] t).
    { intros [|a [|b t]] Ht; cbn in Ht; try lia. reflexivity. }
    rewrite Pf by (rewrite length_skipn; lia).
    destruct (is_prefix [CR; LF] (skipn k x1)); [|reflexivity].
    destruct (crun g s (skipn (k + 2) x1)) eqn:Er; try discriminate.
    rewrite (IH _ _ Er); [reflexivity|]. rewrite length_skipn. lia.
Qed.
Lemma ll_chunked_err s x z : ll_chunked s x = CErr -> ll_chunked s (x ++ z) = CErr.
Proof. intros H. apply (crun_err _ _ _ H). rewrite length_app. lia. Qed.

(** What llhttp refuses it refuses whatever comes after. *)
Theorem ll_req_err x z : ll_req x = LErr -> ll_req (x ++ z) = LErr.
Proof.
  unfold ll_req. intros H.
  destruct (ll_reqline x) as [m u v x1| |] eqn:Er; [|rewrite (ll_reqline_err _ _ Er); reflexivity|discriminate].
  destruct (ll_reqline_indep _ _ _ _ _ Er) as (p1 & -> & Hp1). rewrite <- app_assoc, Hp1.
  destruct (ll_headers lx0 x1) as [s fs x2| |] eqn:Eh; [|rewrite (ll_headers_err _ _ _ Eh); reflexivity|discriminate].
  destruct (ll_headers_indep _ _ _ _ _ Eh) as (p2 & -> & Hp2). rewrite <- app_assoc, Hp2.
  cbv zeta in H |- *.
  destruct (_ && _); [discriminate|].
  destruct (lx_chunked s).
  { destruct (ll_chunked s x2) eqn:Ec; try discriminate. rewrite (ll_chunked_err _ _ _ Ec). reflexivity. }
  destruct (lx_te s); [reflexivity|].
  destruct (_ =? _)%N; [discriminate|]. destruct (_ <? _); discriminate.
Qed.

(** So no part of a request that it accepts is refused. *)
Corollary ll_req_part x m u v fs s b tr r e : ll_req x = LAccept m u v fs s b tr r e ->
  forall p q, x = p ++ q -> ll_req p <> LErr.
Proof. intros H p q -> E. rewrite (ll_req_err _ q E) in H. discriminate. Qed.
(** So no part of it is refused once its head is read. *)
Theorem no_refusal hx m t fs b p q : Plain_line m t -> Forall Plain_field fs -> Length_says fs b -> field_values s_upgrade_h fs = [] ->
  qser_sp hx m t fs QLen b = p ++ q -> headed p -> ll_req p <> LErr.
Proof.
  intros L F S U E H. destruct (head_whole hx m t fs b [] L F S U) as (s & e & A & _); rewrite E, app_nil_r in *; [exact (headed_more _ _ H)|]. exact (ll_req_part _ _ _ _ _ _ _ _ _ _ A p q eq_refl).
Qed.
