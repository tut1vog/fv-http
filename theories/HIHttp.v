(** * SD221-SD227 (file HIHttp): R3 on the HTTP request of fv-http

    SD-II-C (docs/sd-ii-c-v1.md).  The candidate R3 of [HISem] instantiated
    with the request view [TwoHop.fview] (method, target, field list,
    content) that the RFC parser [Spec.spec] gives.

    SD221, the fixed policy.  [hnf] is the normal form of each aspect
    ([ha]), the same for every execution:
    - [HAuth]: the authority of an http(s) absolute-form target if there is
      one, else the single Host value (RFC 9112 §3.2.2, §3.3,
      [Spec.target_authority]), lower-cased (RFC 9110 §4.2.3, RFC 3986
      §6.2.2.1);
    - [HPath], [HQuery]: the path and the query of the target, split at the
      first raw "?"; the path with [pnorm]: a percent-encoded unreserved
      character is decoded, every other percent-encoding gets upper-case hex
      digits (RFC 3986 §6.2.2.1, §6.2.2.2).  A reserved character and its
      encoding stay different (§2.2): [pct_q_differs];
    - [HField nm]: the values of the lines named [nm] (case-insensitive), in
      order, trimmed and with SP runs squeezed ([SDSemPolicy.fnorm]);
    - [HMethod], [HContent]: as they are.
    [hnf_ext]: it depends on the fields only through [fnorm] of their values.

    SD222-SD224, SD226, R3 on parsed requests.  [hx]: a front end writes
    [ws] on an HTTP/1.1 connection, the back end reads with any RFC profile
    ([TwoHop.fbe_spec]).  [twohop_r3sem]: with the identity step, every
    request the back end reads is the declared result of the one the front
    end wrote, in every aspect.  [twohop_r3plus]: so every decision the
    front end makes on its own view, on any aspects, still holds where the
    back end reads the request.

    SD224, field rewrites.  [drop_step L]: remove the lines whose names are
    in [L] (hop-by-hop fields, RFC 9110 §7.6.1).  [drop_framed]: if Host is
    not in [L] the step touches only the fields it is granted.
    [host_step]: replace Host by the authority of an absolute-form target
    (RFC 9112 §3.2.2); [host_framed]: it is granted Host and keeps the
    authority.  [rewrite_keeps]: a decision on aspects the step is not
    granted survives it.

    SD227, a rewrite with a second check.  [prefix_step]: a gateway maps
    "/app/" to "/" (a deployment policy, RFC 9110 §7.7, transforming
    proxy).  [recheck_safe]: the front end admits only "/app/", the back end
    checks its own rule again; the execution meets [R3plus_live], not the
    strict version, and every request the back end relies on passes a
    check made on the way ([HISem.live_effective]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun ReqFwd ReqFwdDev TwoHop.
From FvHttp Require SDSemPolicy HISem NgxReq.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** SD221: aspects and their normal forms *)
Inductive ha := HMethod | HAuth | HPath | HQuery | HField (nm : bytes) | HContent.

Definition fnorm := SDSemPolicy.fnorm.

(** What follows "scheme://authority" in an http(s) absolute-form target. *)
Definition after_authority (t : bytes) : option bytes :=
  match http_scheme t with
  | Some (s1 :: s2 :: rest) =>
      if byte_eqb s1 x2f && byte_eqb s2 x2f then Some (skipn (length (authority_prefix rest)) rest) else None
  | _ => None
  end.

Definition path_query (t : bytes) : bytes := match after_authority t with Some p => p | None => t end.
Definition raw_path (t : bytes) : bytes := match split_first x3f (path_query t) with Some (p, _) => p | None => path_query t end.
Definition raw_query (t : bytes) : list bytes := match split_first x3f (path_query t) with Some (_, q) => [q] | None => [] end.

Definition hexv (b : byte) : option nat :=
  let n := bnat b in
  if (48 <=? n) && (n <=? 57) then Some (n - 48)
  else if (65 <=? n) && (n <=? 70) then Some (n - 55)
  else if (97 <=? n) && (n <=? 102) then Some (n - 87) else None.
Definition hexd (n : nat) : byte := nth n [x30;x31;x32;x33;x34;x35;x36;x37;x38;x39;x41;x42;x43;x44;x45;x46] x30.
(** ALPHA / DIGIT / "-" / "." / "_" / "~" (RFC 3986 §2.3) *)
Definition unres (n : nat) : bool :=
  ((65 <=? n) && (n <=? 90)) || ((97 <=? n) && (n <=? 122)) || ((48 <=? n) && (n <=? 57)) ||
  (n =? 45) || (n =? 46) || (n =? 95) || (n =? 126).

Fixpoint pnorm (u : bytes) : bytes :=
  match u with
  | b :: (h1 :: h2 :: r) as t =>
      if byte_eqb b x25 then
        match hexv h1, hexv h2 with
        | Some a, Some c =>
            match Byte.of_nat (a * 16 + c) with
            | Some d => if unres (a * 16 + c) then d :: pnorm r else b :: hexd a :: hexd c :: pnorm r
            | None => b :: pnorm t
            end
        | _, _ => b :: pnorm t
        end
      else b :: pnorm t
  | _ => u
  end.

Definition auth_of (t : bytes) (fs : list field) : list bytes :=
  match target_authority t with
  | Some a => [lower a]
  | None => match fnorm (field_values s_host fs) with [h] => [lower h] | _ => [] end
  end.

Definition hnf (x : ha) (v : fview) : list bytes :=
  match v with
  | (m, t, fs, b) =>
      match x with
      | HMethod => [m]
      | HAuth => auth_of t fs
      | HPath => [pnorm (raw_path t)]
      | HQuery => raw_query t
      | HField nm => fnorm (field_values nm fs)
      | HContent => [b]
      end
  end.

Lemma hnf_ext m t fs fs' b : (forall nm, fnorm (field_values nm fs) = fnorm (field_values nm fs')) ->
  forall x, hnf x (m, t, fs, b) = hnf x (m, t, fs', b).
Proof. intros F [| | | |nm|]; cbn [hnf]; try reflexivity; [unfold auth_of; rewrite F|apply F]; reflexivity. Qed.

(** The path normal form keeps "%3F" apart from "?" and decodes "%7E". *)
Theorem pct_q_differs :
  hnf HPath (NgxReq.s2b "GET", NgxReq.s2b "/a%3Fb", [], []) <> hnf HPath (NgxReq.s2b "GET", NgxReq.s2b "/a?b", [], []) /\
  hnf HPath (NgxReq.s2b "GET", NgxReq.s2b "/%7Ea", [], []) = hnf HPath (NgxReq.s2b "GET", NgxReq.s2b "/~a", [], []) /\
  hnf HPath (NgxReq.s2b "GET", NgxReq.s2b "/a%3fb", [], []) = hnf HPath (NgxReq.s2b "GET", NgxReq.s2b "/a%3Fb", [], []).
Proof. split; [vm_compute; discriminate|split; vm_compute; reflexivity]. Qed.

(** ** SD222-SD226: two HTTP/1.1 hops, any RFC back end *)
Section TwoHopR3.
  Context {Q : Type}.

  Definition fv0 : fview := ([], [], [], []).
  Definition qw0 : qwrite := mkQw (fun _ => []) [] [] [] QLen [].
  Definition wview (w : qwrite) : fview := (qw_m w, qw_t w, qw_fs w, qw_body w).
  Definition hid : @HISem.step fview ha := HISem.Step (fun v => v) (fun _ => False).

  Definition hpol (t : @HISem.step fview ha) (g : Q -> nat -> fview -> Prop) (d : Q -> nat -> ha -> Prop) (rn : Q -> nat -> Prop)
    : @HISem.policy fview ha (list bytes) Q := HISem.Policy 1 hnf (fun _ => t) g d rn.

  Definition back (q : Profile) (fuel : nat) (ws : list qwrite) : list fview := fbe_stream (fbe_spec q) fuel (qstream ws).

  (** Component 0: what the front end wrote; component 1: what the back end read. *)
  Definition hx q fuel ws (chk : nat -> nat -> fview -> Q -> Prop) : @HISem.exec fview Q :=
    HISem.Exec (fun k => match k with 0 => length ws | _ => length (back q fuel ws) end) (fun _ j i => j = i)
      (fun k j => match k with 0 => nth j (map wview ws) fv0 | _ => nth j (back q fuel ws) fv0 end) (fun k _ => k = 1) chk.

  Lemma f2nth {X Y} (R : X -> Y -> Prop) l1 l2 dx dy : Forall2 R l1 l2 -> forall i, i < length l1 -> R (nth i l1 dx) (nth i l2 dy).
  Proof. induction 1 as [|a b l1 l2 H _ IH]; intros [|i] L; cbn in *; [lia|lia|exact H|apply IH; lia]. Qed.

  Lemma sees_hnf v w : sees fs_sim v w -> forall x, hnf x v = hnf x (wview w).
  Proof.
    destruct v as [[[m t] fs] b]. intros (-> & -> & F & ->). apply hnf_ext. intros nm. unfold fnorm.
    rewrite !SDSemPolicy.fnorm_sq, (field_values_sim nm _ _ F). reflexivity.
  Qed.

  Theorem twohop_r3sem q fuel ws g d rn chk : Forall qw_ok_ctl ws -> HISem.R3sem (hpol hid g d rn) (hx q fuel ws chk).
  Proof.
    intros H. destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_spec q) H) as (k & Lk & F).
    pose proof (Forall2_length F) as L. rewrite length_firstn in L.
    intros k' j Lk' Lj. cbn in Lk'. assert (k' = 0) as -> by lia. cbn in Lj. unfold back in Lj.
    split; [exists j; split; [cbn; lia|reflexivity]|].
    intros i ->. intros x. cbn. unfold back.
    pose proof (f2nth _ _ _ fv0 qw0 F i Lj) as S. rewrite nth_firstn in S.
    destruct (Nat.ltb_spec i k) as [_|]; [|lia].
    change fv0 with (wview qw0). rewrite map_nth. exact (sees_hnf _ _ S x).
  Qed.

  (** Every decision the front end makes on its own view holds on the back end's. *)
  Theorem twohop_r3plus q fuel ws g d rn chk : Forall qw_ok_ctl ws ->
    HISem.R3int (hpol hid g d rn) (hx q fuel ws chk) -> HISem.R3plus (hpol hid g d rn) (hx q fuel ws chk).
  Proof.
    intros H I. apply HISem.r3_transport; [intros k _ x a _; reflexivity|apply twohop_r3sem, H|exact I|].
    intros k i v q' _ m j _ m' _ _ x _ F. exact F.
  Qed.

  (** The front end checks each request it writes, with [G q], on aspects [d q 0]. *)
  Definition front_chk ws (G : Q -> fview -> Prop) (k i : nat) (v : fview) (q : Q) : Prop :=
    k = 0 /\ i < length ws /\ v = nth i (map wview ws) fv0 /\ G q v.

  Theorem twohop_front_safe q fuel ws G d rn : Forall qw_ok_ctl ws ->
    (forall q', HISem.Reads hnf (G q') (d q' 0)) ->
    HISem.R3plus (hpol hid (fun q' _ => G q') d rn) (hx q fuel ws (front_chk ws G)) /\
    forall i q', i < length (back q fuel ws) -> G q' (nth i (map wview ws) fv0) -> G q' (nth i (back q fuel ws) fv0).
  Proof.
    intros H R. assert (P : HISem.R3plus (hpol hid (fun q' _ => G q') d rn) (hx q fuel ws (front_chk ws G))).
    { apply twohop_r3plus; [exact H|]. intros k i v q' (-> & L & -> & Gv). split; [exact Gv|]. split; [exact (R q')|].
      intros x _. reflexivity. }
    split; [exact P|]. intros i q' Li Gi. destruct P as (_ & S & _ & D).
    assert (Lw : i < length ws).
    { destruct (S 0 i ltac:(cbn; lia) Li) as ((i' & L' & E) & _). cbn in E, L'. subst. exact L'. }
    apply (D 0 i _ q' (conj eq_refl (conj Lw (conj eq_refl Gi))) 1 i).
    apply (HISem.anc_step _ _ 0 i 0 i i); [constructor|cbn; lia|exact Li|reflexivity].
  Qed.
End TwoHopR3.

(** ** SD224: field rewrites that keep what they are not granted *)
Definition dropped (L : list bytes) (f : field) : bool := existsb (bytes_eqb (lower (fst f))) L.
Definition drop_fs (L : list bytes) (fs : list field) : list field := filter (fun f => negb (dropped L f)) fs.

Lemma fv_drop L nm fs : ~ In nm L -> field_values nm (drop_fs L fs) = field_values nm fs.
Proof.
  intros N. unfold field_values, drop_fs. f_equal. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter].
  destruct (dropped L f) eqn:D; cbn [negb filter]; destruct (bytes_eqb (lower (fst f)) nm) eqn:E; try rewrite IH; try reflexivity.
  exfalso. apply bytes_eqb_eq in E. unfold dropped in D. apply existsb_exists in D as (y & Iy & Ey).
  apply bytes_eqb_eq in Ey. apply N. congruence.
Qed.

Definition drop_step (L : list bytes) : @HISem.step fview ha :=
  HISem.Step (fun v => match v with (m, t, fs, b) => (m, t, drop_fs L fs, b) end) (fun x => exists nm, x = HField nm /\ In nm L).

Theorem drop_framed L : ~ In s_host L -> HISem.Framed hnf (drop_step L).
Proof.
  intros Hh x [[[m t] fs] b] G. destruct x as [| | | |nm|]; cbn; try reflexivity.
  - unfold auth_of. rewrite (fv_drop _ _ _ Hh). reflexivity.
  - rewrite fv_drop; [reflexivity|]. intros I. apply G. exists nm. auto.
Qed.

(** RFC 9112 §3.2.2: a proxy forwarding an absolute-form request generates Host from the target. *)
Definition host_edit (v : fview) : fview :=
  match v with
  | (m, t, fs, b) => match target_authority t with Some a => (m, t, (s_host, a) :: drop_fs [s_host] fs, b) | None => v end
  end.
Definition host_step : @HISem.step fview ha := HISem.Step host_edit (fun x => x = HField s_host).

Theorem host_framed : HISem.Framed hnf host_step.
Proof.
  intros x [[[m t] fs] b] G. cbn [HISem.edit host_step host_edit]. destruct (target_authority t) as [a|] eqn:T; [|reflexivity].
  destruct x as [| | | |nm|]; cbn [hnf]; try reflexivity.
  - unfold auth_of. rewrite T. reflexivity.
  - assert (Nh : nm <> s_host) by (intros ->; apply G; reflexivity).
    unfold field_values at 1. cbn [filter fst]. replace (bytes_eqb (lower s_host) nm) with false.
    + fold (field_values nm (drop_fs [s_host] fs)). rewrite fv_drop; [reflexivity|]. intros [E|[]]. exact (Nh (eq_sym E)).
    + symmetry. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. apply Nh. rewrite <- E. reflexivity.
Qed.

(** A decision that does not read Host survives the Host rewrite. *)
Theorem host_decision_kept {Q} g (d : Q -> nat -> ha -> Prop) rn e :
  (forall q k, ~ d q k (HField s_host)) ->
  HISem.R3sem (hpol host_step g d rn) e -> HISem.R3int (hpol host_step g d rn) e -> HISem.R3plus (hpol host_step g d rn) e.
Proof.
  intros N S I. apply HISem.r3_transport; [intros k _; exact host_framed|exact S|exact I|].
  intros k i v q _ m j _ m' _ _ x Dx G. cbn in G. subst x. exact (N q k Dx).
Qed.

(** ** SD227: a gateway rewrites "/app/" to "/" and the back end checks again *)
Definition s_app : bytes := NgxReq.s2b "/app/".

Lemma s_app_eq : s_app = [x2f; x61; x70; x70; x2f].
Proof. reflexivity. Qed.

Definition prefix_edit (v : fview) : fview :=
  match v with
  | (m, t, fs, b) => if bytes_eqb (firstn 5 t) s_app then (m, x2f :: skipn 5 t, fs, b) else v
  end.
Definition prefix_step : @HISem.step fview ha := HISem.Step prefix_edit (fun x => x = HPath).

Lemma scheme_slash u : http_scheme (x2f :: u) = None.
Proof. unfold http_scheme. cbn [split_first]. destruct (split_first COLON u) as [[l r]|]; reflexivity. Qed.

Lemma split_noq p r : forallb (fun b => negb (byte_eqb b x3f)) p = true ->
  split_first x3f (p ++ r) = match split_first x3f r with Some (l, q) => Some (p ++ l, q) | None => None end.
Proof.
  induction p as [|b p IH]; intros H; [cbn [app]; destruct (split_first x3f r) as [[l q]|]; reflexivity|].
  cbn [forallb] in H. apply andb_true_iff in H as [Hb H]. cbn [app split_first].
  destruct (byte_eqb b x3f); [discriminate Hb|]. rewrite (IH H). destruct (split_first x3f r) as [[l q]|]; reflexivity.
Qed.

Theorem prefix_framed : HISem.Framed hnf prefix_step.
Proof.
  intros x [[[m t] fs] b] G. cbn [HISem.edit prefix_step prefix_edit].
  destruct (bytes_eqb (firstn 5 t) s_app) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E.
  assert (T : t = s_app ++ skipn 5 t) by (rewrite <- E, firstn_skipn; reflexivity).
  set (r := skipn 5 t) in *. destruct x as [| | | |nm|]; cbn [hnf]; try reflexivity.
  - unfold auth_of, target_authority. rewrite T, s_app_eq. cbn [app]. rewrite !scheme_slash. reflexivity.
  - exfalso. apply G. reflexivity.
  - unfold raw_query, path_query, after_authority. rewrite T, s_app_eq. cbn [app].
    rewrite !scheme_slash. simpl. destruct (split_first x3f r) as [[l q]|]; reflexivity.
Qed.

Definition path_is (v : fview) : bytes := hd [] (hnf HPath v).
(** The front end exposes only "/app/"; the back end refuses "/admin". *)
Definition g_app (k : nat) (v : fview) : Prop :=
  match k with 0 => firstn 5 (path_is v) = s_app | _ => path_is v <> NgxReq.s2b "/admin" end.
Definition d_path (_ : unit) (_ : nat) (x : ha) : Prop := x = HPath.

Definition gw_in : fview := (NgxReq.s2b "GET", NgxReq.s2b "/app/x", [(s_host, NgxReq.s2b "a")], []).
Definition gw_out : fview := prefix_edit gw_in.
Definition gw_pol : @HISem.policy fview ha (list bytes) unit := hpol prefix_step (fun _ => g_app) d_path (fun _ k => k = 1).
Definition gw_chk (k i : nat) (v : fview) (_ : unit) : Prop := i = 0 /\ k <= 1 /\ v = match k with 0 => gw_in | _ => gw_out end.
Definition gw (used1 : Prop) (chk : nat -> nat -> fview -> unit -> Prop) : @HISem.exec fview unit :=
  HISem.Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => gw_in | _ => gw_out end) (fun k _ => k = 1 /\ used1) chk.

Lemma gw_reads k : HISem.Reads hnf (g_app k) (d_path tt k).
Proof. intros a c E. unfold g_app, path_is. rewrite (E HPath eq_refl). exact (fun H => H). Qed.

Lemma gw_sem u c : HISem.R3sem gw_pol (gw u c).
Proof.
  intros k j Lk Lj. cbn in Lk, Lj. assert (k = 0) as -> by lia. assert (j = 0) as -> by lia.
  split; [exists 0; split; [cbn; lia|reflexivity]|]. intros i _ x. reflexivity.
Qed.

Lemma gw_anc u c : HISem.anc gw_pol (gw u c) 0 0 1 0.
Proof. apply (HISem.anc_step _ _ 0 0 0 0 0); [constructor|cbn; lia|cbn; lia|reflexivity]. Qed.

Theorem recheck_safe :
  HISem.R3plus_live gw_pol (gw True gw_chk) /\ ~ HISem.R3dec_strict gw_pol (gw True gw_chk) /\
  path_is gw_out = NgxReq.s2b "/x" /\
  forall m j, HISem.anc gw_pol (gw True gw_chk) 0 0 m j -> HISem.relied gw_pol (gw True gw_chk) m j ->
    exists k' i' v', HISem.anc gw_pol (gw True gw_chk) k' i' m j /\ gw_chk k' i' v' tt /\ g_app k' (HISem.view (gw True gw_chk) m j).
Proof.
  assert (I : HISem.R3int gw_pol (gw True gw_chk)).
  { intros k i v [] (-> & L & ->). split; [destruct k as [|[|k]]; [vm_compute; reflexivity|vm_compute; discriminate|lia]|].
    split; [apply gw_reads|]. intros x _. destruct k as [|[|k]]; reflexivity || lia. }
  assert (L : HISem.R3plus_live gw_pol (gw True gw_chk)).
  { apply HISem.r3_transport_live; [intros k _; exact prefix_framed|apply gw_sem|exact I|].
    intros k i v [] (-> & Lk & ->) m j H Rl. destruct k as [|k].
    - inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; [left; intros m' L1 L2; lia|]. right. cbn in Lm, Lj.
      assert (m0 = 0) as -> by lia. assert (j = 0) as -> by lia.
      exists 1, 0, gw_out. split; [lia|]. split; [apply gw_anc|]. split; [constructor|]. split; [reflexivity|]. repeat split; lia.
    - left. intros m' L1 L2. assert (m <= 1) by (inversion H; subst; cbn in *; lia). lia. }
  split; [exact L|]. split; [|split; [vm_compute; reflexivity|]].
  - intros D. specialize (D 0 0 gw_in tt (conj eq_refl (conj (Nat.le_0_l 1) eq_refl)) 1 0 (gw_anc _ _)). vm_compute in D. discriminate D.
  - intros m j H Rl. destruct (HISem.live_effective _ _ (proj2 (proj2 (proj2 L))) 0 0 gw_in tt m j
      (conj eq_refl (conj (Nat.le_0_l 1) eq_refl)) H Rl) as (k' & i' & v' & _ & A & C & G).
    exists k', i', v'. split; [exact A|]. split; [exact C|]. exact G.
Qed.

(** Without the second check the rewrite breaks the front end's decision. *)
Theorem recheck_needed : ~ HISem.R3dec_live gw_pol (gw True (fun k i v _ => k = 0 /\ i = 0 /\ v = gw_in)).
Proof.
  intros D. destruct (D 0 0 gw_in tt (conj eq_refl (conj eq_refl eq_refl)) 1 0 (gw_anc _ _)) as [G|(k' & i' & v' & Lk & _ & H & R & C)].
  - left. cbn. auto.
  - vm_compute in G. discriminate G.
  - cbn in R. subst k'. destruct C as (C & _). discriminate C.
Qed.
