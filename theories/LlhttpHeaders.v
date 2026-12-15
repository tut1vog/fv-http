(** * llhttp 9.5.0 field sections: refinement of the field machine.

    [Llhttp.lrun] transcribes llhttp's header states (T:569-921) for
    Node.js's default configuration.  This file proves that, as far as
    syntax goes, it reads a field section exactly as the RFC relation
    [Spec.Fields] does under the profile [node_profile]: CRLF only (no bare
    LF), no obs-fold, no whitespace-preceded line, no bare CR, NUL or other
    CTL in a value, a token name followed directly by ':'.  Everything else
    llhttp does with a field is in [lindex] (Content-Length,
    Transfer-Encoding, Connection, Upgrade), which only rejects or sets
    flags and never changes a field.

    The proof follows [HapHeaders] (HAProxy's field machine has the same
    shape); the two differ in the line ending, which here is CR LF only.

    Main result: [ll_headers_refines]. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation HapReqLine HapHeaders Llhttp.
Import ListNotations.

(** ** The profile of Node.js 26.15.0 (default options)

    Each value is the strict branch of the corresponding lenient-flag test
    in http.ts, or the behaviour of http.c; [docs/node-profile.md] gives
    the source position of every value. *)
Definition node_profile : Profile :=
  {| bare_lf_start := false;          (* T:532 OPTIONAL_CR_BEFORE_LF *)
     bare_lf_fields := false;         (* T:579, T:677, T:871 *)
     bare_lf_trailer := false;        (* same states *)
     skip_leading_empty := true;      (* T:276 CR and LF skipped before a request *)
     lenient_request_line := true;    (* T:445, T:489 runs of SP (not HTAB) *)
     consume_ws_lines := false;       (* T:569 HPE_UNEXPECTED_SPACE *)
     unfold_obs_fold_fields := false; (* T:705, T:900 *)
     unfold_obs_fold_trailer := false;
     te_with_cl := false;             (* T:608-622 *)
     cl_duplicates := false;          (* T:783 "Duplicate Content-Length", "3, 3" is T:799 *)
     te_in_http10 := true;            (* no version test on Transfer-Encoding *)
     other_codings := true;           (* "gzip, chunked" framed by chunked (N:70) *)
     bare_cr_start := false; bare_cr_fields := false; bare_cr_trailer := false; bare_cr_chunk := false;
     nul_sp_fields := false; nul_sp_trailer := false;
     ctl_fields := false; ctl_trailer := false;   (* HEADER_CHARS, T:853 *)
     userinfo_ok := true;             (* U:94 USERINFO_CHARS and '@' *)
     chunked_params := false;         (* "chunked;a=b" is not chunked: N:72 return 5 *)
     ws_colon := false;               (* T:637 *)
     comp_params := true |}.          (* "gzip;a=b, chunked" is chunked *)

Definition lpos (tlr : bool) : Pos := if tlr then PTrailer else PFields.

Lemma lpos_lf tlr : bare_lf node_profile (lpos tlr) = false. Proof. destruct tlr; reflexivity. Qed.
Lemma lpos_cr tlr : bare_cr node_profile (lpos tlr) = false. Proof. destruct tlr; reflexivity. Qed.

(** ** Lines *)

Abbreviation crlf2 := ([CR; LF] : bytes) (only parsing).

Lemma pline_node tlr c y : all nocrlf c -> pline node_profile (lpos tlr) (c ++ crlf2 ++ y) = LOk c y.
Proof.
  intros Hc. unfold pline, line, next_line. rewrite lpos_lf, lpos_cr.
  rewrite (no_crlf_split c crlf2 y Hc (or_introl eq_refl)). simpl. rewrite strip_cr_app'. reflexivity.
Qed.

Lemma pline_node_inv tlr x c y : pline node_profile (lpos tlr) x = LOk c y -> x = c ++ crlf2 ++ y.
Proof.
  unfold pline, line, next_line. rewrite lpos_lf, lpos_cr. intros H.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> Hn].
  destruct (strip_cr raw) as [c0|] eqn:S; [|discriminate].
  injection H as <- <-. unfold strip_cr in S. destruct (rev raw) as [|c1 r] eqn:R; [discriminate|].
  destruct (byte_eqb c1 CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c1.
  injection S as <-. assert (Hr : raw = rev r ++ [CR]) by (rewrite <- (rev_involutive raw), R; reflexivity).
  subst raw. rewrite <- app_assoc. reflexivity.
Qed.

Lemma value_ok_node tlr r : value_ok node_profile (lpos tlr) r <-> all vb r.
Proof. unfold value_ok, frule, fvalue. destruct tlr; simpl; apply flr_iff. Qed.

Lemma vtrim_node tlr r : vtrim rfc_hdev node_profile (lpos tlr) r = trim r.
Proof. unfold vtrim, fvalue. destruct tlr; reflexivity. Qed.

(** ** Running the model *)

Fixpoint lgo (f : nat) (x' : bytes) (k : lstep_res) (s : lx) (acc : list field) : hres :=
  match k with
  | LNx st' => lrun f st' s acc x'
  | LFin => HDone s (rev acc) x'
  | LBad => HErr
  | LEmit fl k' =>
      match lindex s fl with
      | None => HErr
      | Some s' => lgo f x' k' s' (fl :: acc)
      end
  end.

Lemma lrun_cons f st s acc c x : lrun (S f) st s acc (c :: x) = lgo f x (lstep st c) s acc.
Proof.
  simpl. generalize (lstep st c) s acc. induction l as [st'| | |fl k IH]; intros s0 acc0; try reflexivity.
  simpl. destruct (lindex s0 fl) as [s'|]; [apply IH|reflexivity].
Qed.

Lemma lrun_next f st s acc c x st' : lstep st c = LNx st' -> lrun (S f) st s acc (c :: x) = lrun f st' s acc x.
Proof. intros E. rewrite lrun_cons, E. reflexivity. Qed.

Section LLoop.
  Variables (A : Type) (S : A -> lst) (P : byte -> bool) (nx : A -> byte -> A) (E : A -> byte -> lstep_res).
  Hypothesis HS : forall a b, lstep (S a) b = if P b then LNx (S (nx a b)) else E a b.

  Lemma lloop_fwd u : forall a s acc y f, all P u -> length (u ++ y) < f ->
    exists f', length y < f' /\ lrun f (S a) s acc (u ++ y) = lrun f' (S (fold_left nx u a)) s acc y.
  Proof.
    induction u as [|b u IH]; intros a s acc y f Hu Hl.
    - exists f. split; [exact Hl|reflexivity].
    - inversion Hu as [|? ? Hb Hu']; subst. destruct f as [|f]; [simpl in Hl; lia|].
      rewrite <- app_comm_cons, (lrun_next f (S a) s acc b (u ++ y) (S (nx a b))) by (rewrite HS, Hb; reflexivity).
      exact (IH (nx a b) s acc y f Hu' ltac:(simpl in Hl; lia)).
  Qed.

  Lemma lloop_back x : forall a f s acc s' fs r, lrun f (S a) s acc x = HDone s' fs r ->
    exists u b y f', f' < f /\ x = u ++ b :: y /\ all P u /\ P b = false /\
      lgo f' y (E (fold_left nx u a) b) s acc = HDone s' fs r.
  Proof.
    induction x as [|c x IH]; intros a f s acc s' fs r H.
    - destruct f; discriminate.
    - destruct f as [|f0]; [discriminate|]. rewrite lrun_cons, HS in H. destruct (P c) eqn:Ep.
      + simpl in H. destruct (IH _ _ _ _ _ _ _ H) as (u & b & y & f' & Hf & -> & Hu & Hb & H').
        exists (c :: u), b, y, f'. split; [lia|split; [reflexivity|split; [constructor; assumption|split; assumption]]].
      + exists [], c, x, f0. split; [lia|split; [reflexivity|split; [constructor|split; [assumption|exact H]]]].
  Qed.
End LLoop.

Definition lname_exit (n : bytes) (c : byte) : lstep_res :=
  if byte_eqb c COLON then (if is_nil n then LBad else LNx (LL1Sp n)) else LBad.
Lemma nf_lname n c : lstep (LName n) c = if hap_tok c then LNx (LName (c :: n)) else lname_exit n c.
Proof. destruct c; reflexivity. Qed.

Definition l1_exit (n : bytes) (c : byte) : lstep_res :=
  if byte_eqb c CR then LNx (LL1Lf n) else if vb c then LNx (LVal n [c]) else LBad.
Lemma nf_l1 n c : lstep (LL1Sp n) c = if hap_spht c then LNx (LL1Sp n) else l1_exit n c.
Proof. reflexivity. Qed.

Definition lval_exit (n v : bytes) (c : byte) : lstep_res := if byte_eqb c CR then LNx (LL2Lf n v) else LBad.
Lemma nf_lval n v c : lstep (LVal n v) c = if vb c then LNx (LVal n (c :: v)) else lval_exit n v c.
Proof. destruct c; reflexivity. Qed.

Lemma lfirst_tok c : hap_tok c = true -> lfirst_step c = LNx (LName [c]).
Proof. destruct c; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.
Lemma l1_val n d : vb d = true -> hap_spht d = false -> l1_exit n d = LNx (LVal n [d]).
Proof. destruct d; vm_compute; intros H1 H2; first [reflexivity | discriminate H1 | discriminate H2]. Qed.

(** The value llhttp hands on: what follows the leading OWS (skipped by
    [header_value_discard_ws]), with trailing OWS removed by
    [ToTrimmedString] (src/node_http_parser.cc). *)
Lemma rtrim_trim d m : is_sp_htab d = false -> rtrim (d :: m) = trim (d :: m).
Proof. intros Hd. unfold trim. simpl ltrim. rewrite Hd. reflexivity. Qed.

(** ** One field line, forwards *)

Lemma eol_l2 n v c y f s acc : hap_spht c = false -> length (CR :: LF :: c :: y) < f ->
  exists f', length y < f' /\
  lrun f (LVal n v) s acc (CR :: LF :: c :: y) = lgo f' y (LEmit (rev n, rtrim (rev v)) (lfirst_step c)) s acc.
Proof.
  intros Hc Hl. destruct f as [|[|[|f]]]; simpl in Hl; try lia. exists f. split; [simpl; lia|].
  cbn [app]. rewrite (lrun_next _ _ _ _ _ _ (LL2Lf n v)) by reflexivity.
  rewrite (lrun_next _ _ _ _ _ _ (LL2Lws n v)) by reflexivity.
  rewrite lrun_cons. simpl lstep. rewrite Hc. reflexivity.
Qed.

Lemma eol_l1 n c y f s acc : hap_spht c = false -> length (CR :: LF :: c :: y) < f ->
  exists f', length y < f' /\
  lrun f (LL1Sp n) s acc (CR :: LF :: c :: y) = lgo f' y (LEmit (rev n, []) (lfirst_step c)) s acc.
Proof.
  intros Hc Hl. destruct f as [|[|[|f]]]; simpl in Hl; try lia. exists f. split; [simpl; lia|].
  cbn [app]. rewrite (lrun_next _ _ _ _ _ _ (LL1Lf n)) by reflexivity.
  rewrite (lrun_next _ _ _ _ _ _ (LL1Lws n)) by reflexivity.
  rewrite lrun_cons. simpl lstep. rewrite Hc. reflexivity.
Qed.

Lemma lgo_first f y c s acc : lgo f y (lfirst_step c) s acc = lrun (S f) LFirst s acc (c :: y).
Proof. rewrite lrun_cons. reflexivity. Qed.

Lemma lgo_emit f y fl c s acc :
  lgo f y (LEmit fl (lfirst_step c)) s acc =
  match lindex s fl with
  | None => HErr
  | Some s1 => lrun (S f) LFirst s1 (fl :: acc) (c :: y)
  end.
Proof. cbn [lgo]. destruct (lindex s fl) as [s1|]; [apply lgo_first|reflexivity]. Qed.

Lemma line_fwd n r c y s acc f :
  ne_all hap_tok n -> all vb r -> hap_spht c = false ->
  length ((n ++ COLON :: r) ++ crlf2 ++ c :: y) < f ->
  exists f', length (c :: y) < S f' /\
  lrun f LFirst s acc ((n ++ COLON :: r) ++ crlf2 ++ c :: y) =
  match lindex s (n, trim r) with
  | None => HErr
  | Some s1 => lrun (S f') LFirst s1 ((n, trim r) :: acc) (c :: y)
  end.
Proof.
  intros [Hn0 Hn] Hr Hc Hl.
  destruct n as [|a n]; [congruence|]. inversion Hn as [|? ? Ha Hn']; subst.
  destruct f as [|f]; [simpl in Hl; lia|]. rewrite <- !app_assoc. cbn [app].
  rewrite (lrun_next f LFirst s acc a _ (LName [a]) (lfirst_tok a Ha)).
  match goal with |- context [lrun f _ _ _ ?z] => assert (L1 : length z < f) by (rewrite <- !app_assoc in Hl; simpl in Hl; lia) end.
  destruct (lloop_fwd bytes LName hap_tok (fun a b => b :: a) lname_exit nf_lname n [a] s acc _ f Hn' L1)
    as (f1 & Hf1 & ->). rewrite fold_cons_rev.
  destruct f1 as [|f1]; [simpl in Hf1; lia|].
  rewrite (lrun_next _ _ _ _ _ _ (LL1Sp (rev n ++ [a]))) by (rewrite nf_lname; unfold lname_exit; simpl; destruct (rev n); reflexivity).
  destruct (first_nonws r) as [Hw | (w & d & m & -> & Hw & Hd)].
  - match goal with |- context [lrun f1 _ _ _ ?z] => assert (L2 : length z < f1) by (simpl in Hf1; lia) end.
    destruct (lloop_fwd unit (fun _ => LL1Sp (rev n ++ [a])) hap_spht (fun a _ => a) (fun _ b => l1_exit (rev n ++ [a]) b)
                (fun _ b => nf_l1 _ b) r tt s acc _ f1 Hw L2) as (f2 & Hf2 & E2).
    rewrite E2. clear E2.
    destruct (eol_l1 (rev n ++ [a]) c y f2 s acc Hc Hf2) as (f3 & Hf3 & ->).
    exists f3. split; [simpl; lia|].
    rewrite trim_ws by exact Hw. rewrite lgo_emit, rev_app_distr, rev_involutive. reflexivity.
  - unfold all in Hr. apply Forall_app in Hr as [Hrw Hrdm]. inversion Hrdm as [|? ? Hdv Hm]; subst.
    match goal with |- context [lrun f1 _ _ _ ?z] => assert (L2 : length z < f1) by (simpl in Hf1; lia) end.
    rewrite <- app_assoc in L2.
    destruct (lloop_fwd unit (fun _ => LL1Sp (rev n ++ [a])) hap_spht (fun a _ => a) (fun _ b => l1_exit (rev n ++ [a]) b)
                (fun _ b => nf_l1 _ b) w tt s acc _ f1 Hw L2) as (f2 & Hf2 & E2).
    rewrite <- app_assoc. rewrite E2. clear E2.
    destruct f2 as [|f2]; [simpl in Hf2; lia|]. cbn [app].
    rewrite (lrun_next _ _ _ _ _ _ (LVal (rev n ++ [a]) [d])) by (rewrite nf_l1, spht_is, Hd; apply l1_val; [exact Hdv|rewrite spht_is; exact Hd]).
    match goal with |- context [lrun f2 _ _ _ ?z] => assert (L3 : length z < f2) by (simpl in Hf2; lia) end.
    destruct (lloop_fwd bytes (LVal (rev n ++ [a])) vb (fun a b => b :: a) (lval_exit (rev n ++ [a])) (nf_lval _) m [d] s acc _ f2 Hm L3)
      as (f3 & Hf3 & ->). rewrite fold_cons_rev.
    destruct (eol_l2 (rev n ++ [a]) (rev m ++ [d]) c y f3 s acc Hc Hf3) as (f4 & Hf4 & ->).
    exists f4. split; [simpl; lia|].
    rewrite trim_lead by exact Hw. rewrite !rev_app_distr, !rev_involutive. cbn [rev app].
    rewrite rtrim_trim by exact Hd. rewrite lgo_emit. reflexivity.
Qed.

(** ** The field section, forwards *)

Fixpoint lindex_all (s : lx) (fs : list field) : option lx :=
  match fs with
  | [] => Some s
  | f :: fs' => match lindex s f with Some s' => lindex_all s' fs' | None => None end
  end.

Lemma xfields_head tlr x fs r : XFields rfc_hdev node_profile (lpos tlr) x fs r ->
  exists c y, x = c :: y /\ hap_spht c = false.
Proof.
  intros H. inversion H as [x0 x' E | x0 x1 n r0 fs0 x' E Hn Hv _ | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _]; subst; try discriminate Hxd.
  - rewrite (pline_node_inv tlr x [] r E). eexists _, _. split; reflexivity.
  - rewrite xline_rfc in E. apply name_iff in Hn.
    rewrite (pline_node_inv tlr x _ x1 E).
    destruct Hn as [Hn0 Hn]. destruct n as [|a n]; [congruence|]. inversion Hn; subst.
    exists a, (n ++ COLON :: r0 ++ crlf2 ++ x1). split; [rewrite <- !app_assoc; reflexivity|].
    destruct a; vm_compute in H2 |- *; first [reflexivity | discriminate H2].
Qed.

Lemma eol_end y s acc f : length (crlf2 ++ y) < f -> lrun f LFirst s acc (crlf2 ++ y) = HDone s (rev acc) y.
Proof. intros Hl. destruct f as [|[|f]]; simpl in Hl; try lia. reflexivity. Qed.

Theorem ll_fields_fwd tlr x fs0 r : XFields rfc_hdev node_profile (lpos tlr) x fs0 r ->
  forall s s' acc f, lindex_all s fs0 = Some s' -> length x < f ->
  lrun f LFirst s acc x = HDone s' (rev acc ++ fs0) r.
Proof.
  induction 1 as [x x' E | x x1 n r0 fs x' E Hn Hv HX IH | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _ _]; try discriminate Hxd; intros s s' acc f Hi Hl.
  - simpl in Hi. injection Hi as <-. rewrite app_nil_r.
    rewrite (pline_node_inv tlr x [] x' E) in Hl |- *. cbn [app] in *. apply eol_end; assumption.
  - rewrite xline_rfc in E. apply name_iff in Hn. apply value_ok_node in Hv.
    rewrite (pline_node_inv tlr x _ x1 E) in Hl |- *.
    destruct (xfields_head tlr _ _ _ HX) as (c & y & -> & Hc).
    unfold rfc_hdev, name_kept in Hi |- *. cbn [keep_bad_names ignore_bad_names] in Hi |- *. rewrite vtrim_node in Hi |- *.
    change (lindex_all s ((n, trim r0) :: fs) = Some s') in Hi. cbn [lindex_all] in Hi.
    destruct (line_fwd n r0 c y s acc f Hn Hv Hc Hl) as (f' & Hf' & E9). rewrite E9. clear E9.
    change (match lindex s (n, trim r0) with Some s1 => lrun (S f') LFirst s1 ((n, trim r0) :: acc) (c :: y)
            | None => HErr end = HDone s' (rev acc ++ ((n, trim r0) :: fs)) x').
    destruct (lindex s (n, trim r0)) as [s1|] eqn:Ei; [|discriminate].
    rewrite (IH s1 s' ((n, trim r0) :: acc) (S f') Hi Hf'). cbn [rev app]. rewrite <- app_assoc. reflexivity.
Qed.

(** ** The field section, backwards *)

Definition After (f : nat) (fl : field) (z : bytes) (s : lx) (acc : list field) (s' : lx) (fs : list field) (r : bytes) : Prop :=
  exists c y f' s1, z = c :: y /\ hap_spht c = false /\ f' < f /\ lindex s fl = Some s1 /\
    lrun (S f') LFirst s1 (fl :: acc) (c :: y) = HDone s' fs r.

Lemma lws_back f st fl z s acc s' fs r :
  (forall c, hap_spht c = true -> lstep st c = LBad) ->
  (forall c, hap_spht c = false -> lstep st c = LEmit fl (lfirst_step c)) ->
  lrun f st s acc z = HDone s' fs r -> After f fl z s acc s' fs r.
Proof.
  intros H1 H2 H. destruct f as [|f]; [discriminate|]. destruct z as [|c y]; [discriminate|].
  rewrite lrun_cons in H. destruct (hap_spht c) eqn:Ec; [rewrite H1 in H by exact Ec; discriminate|].
  rewrite H2 in H by exact Ec. rewrite lgo_emit in H.
  destruct (lindex s fl) as [s1|] eqn:Ei; [|discriminate].
  exists c, y, f, s1. repeat split; auto.
Qed.

Lemma l2_back f n v z s acc s' fs r : lrun f (LL2Lws n v) s acc z = HDone s' fs r ->
  After f (rev n, rtrim (rev v)) z s acc s' fs r.
Proof. apply lws_back; intros c Hc; simpl; rewrite Hc; reflexivity. Qed.

Lemma l1lws_back f n z s acc s' fs r : lrun f (LL1Lws n) s acc z = HDone s' fs r ->
  After f (rev n, []) z s acc s' fs r.
Proof. apply lws_back; intros c Hc; simpl; rewrite Hc; reflexivity. Qed.

Lemma After_mono f g fl z s acc s' fs r : f <= g -> After f fl z s acc s' fs r -> After g fl z s acc s' fs r.
Proof. intros Hle (c & y & f' & s1 & H1 & H2 & H3 & H4 & H5). exists c, y, f', s1. repeat split; auto. lia. Qed.


Lemma val_back n v x f s acc s' fs r : lrun f (LVal n v) s acc x = HDone s' fs r ->
  exists m z, x = m ++ crlf2 ++ z /\ all vb m /\ After f (rev n, rtrim (rev v ++ m)) z s acc s' fs r.
Proof.
  intros H. destruct (lloop_back bytes (LVal n) vb (fun a b => b :: a) (lval_exit n) (nf_lval n) x v f s acc s' fs r H)
    as (m & b & y & f' & Hf & -> & Hm & Hb & Hc). rewrite fold_cons_rev in Hc.
  unfold lval_exit in Hc. exists m.
  replace (rev v ++ m) with (rev (rev m ++ v)) by (rewrite rev_app_distr, rev_involutive; reflexivity).
  destruct (byte_eqb b CR) eqn:Ecr; [|discriminate].
  apply byte_eqb_eq in Ecr. subst b. simpl in Hc.
  destruct f' as [|f1]; [discriminate|]. destruct y as [|b2 y]; [discriminate|].
  rewrite lrun_cons in Hc. simpl lstep in Hc. destruct (byte_eqb b2 LF) eqn:El; [|discriminate].
  apply byte_eqb_eq in El. subst b2. simpl in Hc. apply l2_back in Hc.
  exists y. split; [reflexivity|split; [exact Hm|]].
  eapply After_mono; [|exact Hc]. lia.
Qed.

Lemma l1_exit_cases n b : hap_spht b = false ->
  l1_exit n b = (if byte_eqb b CR then LNx (LL1Lf n) else if vb b then LNx (LVal n [b]) else LBad).
Proof. reflexivity. Qed.

Lemma l1sp_back n x f s acc s' fs r : lrun f (LL1Sp n) s acc x = HDone s' fs r ->
  exists v z, x = v ++ crlf2 ++ z /\ all vb v /\ After f (rev n, trim v) z s acc s' fs r.
Proof.
  intros H. destruct (lloop_back unit (fun _ => LL1Sp n) hap_spht (fun a _ => a) (fun _ b => l1_exit n b)
                        (fun _ b => nf_l1 n b) x tt f s acc s' fs r H) as (w & b & y & f' & Hf & -> & Hw & Hb & Hc).
  assert (Hwv : all vb w) by (eapply all_impl; [|exact Hw]; intros c Hc'; unfold vb; rewrite Hc'; reflexivity).
  assert (Hws : Forall (fun b => is_sp_htab b = true) w) by exact Hw.
  rewrite (l1_exit_cases n b Hb) in Hc.
  destruct (byte_eqb b CR) eqn:Ecr.
  - apply byte_eqb_eq in Ecr. subst b. simpl in Hc.
    destruct f' as [|f1]; [discriminate|]. destruct y as [|b2 y]; [discriminate|].
    rewrite lrun_cons in Hc. simpl lstep in Hc. destruct (byte_eqb b2 LF) eqn:El; [|discriminate].
    apply byte_eqb_eq in El. subst b2. simpl in Hc. apply l1lws_back in Hc.
    exists w, y. split; [reflexivity|split; [exact Hwv|]].
    rewrite trim_ws by exact Hws. eapply After_mono; [|exact Hc]. lia.
  - destruct (vb b) eqn:Ev; [|discriminate]. simpl in Hc.
    destruct (val_back n [b] y f' s acc s' fs r Hc) as (m & z & -> & Hm & Ha).
    exists (w ++ b :: m), z. split; [rewrite <- !app_assoc; reflexivity|].
    split; [apply all_app; split; [exact Hwv|constructor; assumption]|].
    rewrite trim_lead by exact Hws. simpl rev in Ha.
    assert (Hbs : is_sp_htab b = false) by exact Hb.
    rewrite <- rtrim_trim by exact Hbs.
    eapply After_mono; [|exact Ha]. lia.
Qed.

Lemma first_back x f s acc s' fs r : lrun f LFirst s acc x = HDone s' fs r ->
  (x = crlf2 ++ r /\ s' = s /\ fs = rev acc) \/
  (exists n v z, x = (n ++ COLON :: v) ++ crlf2 ++ z /\ ne_all hap_tok n /\ all vb v /\
     After (pred f) (n, trim v) z s acc s' fs r).
Proof.
  intros H. destruct f as [|f]; [discriminate|]. cbn [pred]. destruct x as [|c y]; [discriminate|].
  rewrite lrun_cons in H. simpl lstep in H. unfold lfirst_step in H.
  destruct (byte_eqb c CR) eqn:Ecr.
  - apply byte_eqb_eq in Ecr. subst c. simpl in H.
    destruct f as [|f]; [discriminate|]. destruct y as [|b y]; [discriminate|].
    rewrite lrun_cons in H. simpl lstep in H. destruct (byte_eqb b LF) eqn:El; [|discriminate].
    apply byte_eqb_eq in El. subst b. simpl in H. injection H as <- <- <-.
    left. repeat split.
  - destruct (byte_eqb c LF); [discriminate|].
    unfold lname_step in H. destruct (hap_tok c) eqn:Et.
    + simpl in H.
      destruct (lloop_back bytes LName hap_tok (fun a b => b :: a) lname_exit nf_lname y [c] f s acc s' fs r H)
        as (u & b & y2 & f' & Hf & -> & Hu & Hb & Hc). rewrite fold_cons_rev in Hc.
      unfold lname_exit in Hc. destruct (byte_eqb b COLON) eqn:Eco; [|discriminate].
      apply byte_eqb_eq in Eco. subst b.
      replace (is_nil (rev u ++ [c])) with false in Hc by (destruct (rev u); reflexivity). simpl in Hc.
      destruct (l1sp_back _ _ _ _ _ _ _ _ Hc) as (v & z & -> & Hv & Ha).
      right. exists (c :: u), v, z. split; [rewrite <- !app_assoc; reflexivity|].
      split; [split; [discriminate|constructor; assumption]|split; [exact Hv|]].
      rewrite rev_app_distr, rev_involutive in Ha. eapply After_mono; [|exact Ha]. lia.
    + destruct (byte_eqb c COLON); simpl in H; discriminate.
Qed.

Lemma tok_vb_nocrlf n v : all hap_tok n -> all vb v -> all nocrlf (n ++ COLON :: v).
Proof. apply fline_nocrlf. Qed.

Theorem ll_fields_back tlr f : forall x s acc s' fs r, lrun f LFirst s acc x = HDone s' fs r ->
  exists fs0, XFields rfc_hdev node_profile (lpos tlr) x fs0 r /\ lindex_all s fs0 = Some s' /\
    fs = rev acc ++ fs0.
Proof.
  induction f as [f IH] using lt_wf_ind. intros x s acc s' fs r H.
  destruct (first_back x f s acc s' fs r H) as [(-> & -> & ->) | (n & v & z & -> & Hn & Hv & Ha)].
  - exists []. split; [apply XF_end; exact (pline_node tlr [] r (Forall_nil _))|].
    split; [reflexivity|rewrite app_nil_r; reflexivity].
  - destruct Ha as (c & y & f' & s1 & -> & Hc & Hf & Ei & Hr).
    assert (Hlt : S f' < f) by (destruct f; simpl in Hf; lia).
    destruct (IH (S f') Hlt _ _ _ _ _ _ Hr) as (fs0 & HX & Hi & ->).
    exists ((n, trim v) :: fs0). split; [|split].
    + assert (Hk : name_kept rfc_hdev n = true) by reflexivity.
      pose proof (XF_line rfc_hdev node_profile (lpos tlr) ((n ++ COLON :: v) ++ crlf2 ++ c :: y) (c :: y) n v fs0 r) as HL.
      rewrite Hk, vtrim_node in HL. apply HL; [| |apply value_ok_node; exact Hv|exact HX].
      * rewrite xline_rfc. apply pline_node. apply fline_nocrlf; [exact (proj2 Hn)|exact Hv].
      * unfold name_ok, rfc_hdev; cbn. apply name_iff. exact Hn.
    + cbn [lindex_all]. rewrite Ei. exact Hi.
    + cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

(** ** Refinement of the field section *)

Lemma node_unfold tlr : unfold_obs_fold node_profile (lpos tlr) = false.
Proof. destruct tlr; reflexivity. Qed.

(** llhttp's field machine accepts exactly the field sections of the RFC
    relation [Fields] under [node_profile], with the same fields; what it
    does beyond the RFC is all in [lindex_all], which only rejects or sets
    flags.  The same statement holds for the header section ([tlr = false])
    and the trailer section ([tlr = true]), which llhttp reads with the
    same states. *)
Theorem ll_headers_refines tlr s x s' fs r first :
  ll_headers s x = HDone s' fs r <->
  Fields node_profile (lpos tlr) None first x fs r /\ lindex_all s fs = Some s'.
Proof.
  split.
  - intros H. destruct (ll_fields_back tlr _ x s [] s' fs r H) as (fs0 & HX & Hi & ->).
    split; [|exact Hi]. exact (xfields_fields _ _ _ _ _ HX None first [] eq_refl).
  - intros (HF & Hi).
    destruct (fields_xfields _ _ _ _ _ _ _ (node_unfold tlr) eq_refl (ltac:(destruct tlr; reflexivity)) HF) as (o & fs' & Ho & -> & HX).
    injection Ho as <-. unfold ll_headers.
    exact (ll_fields_fwd tlr x fs' r HX s s' [] (S (length x)) Hi (Nat.lt_succ_diag_r _)).
Qed.
