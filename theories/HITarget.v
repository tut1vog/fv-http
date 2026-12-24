(** * SDII-F15 (file HITarget): the request target of [HIHttp.hnf], what it covers,
    and the interface by which HF's target semantics replaces it

    SD-II-C, after the review of PR #625 (docs/sd-ii-c-v1.md §9).

    [tsem]: what a target semantics gives, from the request target and the
    normalized Host values: the authority, the path, the query.  [hnf_t T]
    is [HIHttp.hnf] with the target taken from [T]; [hnf_is_t]: [hnf] is
    [hnf_t sd_ii_c_ts], the provisional semantics of SD-II-C.  The two-hop
    theorems hold for every [T] ([twohop_r3sem_t], [twohop_r3plus_t]),
    because the target is carried by the request line and the Host lines,
    which the pair theorem keeps; so a target semantics of HF can be put
    in place of [sd_ii_c_ts] without redoing them.  A [tsem] that needs the
    scheme of the connection or the default port of a scheme would need a
    wider interface; the scheme is not an aspect.

    What [sd_ii_c_ts] covers ([coverage]):
    - percent-encoding: hex digits upper-cased, unreserved characters
      decoded, a reserved character kept apart from its encoding
      ([HIHttp.pct_q_differs]);
    - not covered: dot segments ("/a/../b" and "/b" differ), the default
      port ("a:80" and "a" differ), the empty path of an absolute-form
      target ("http://a" and "http://a/" differ), any normalization of the
      query; the scheme ("http" and "https" give the same normal form in
      every aspect). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun ReqFwd ReqFwdDev TwoHop HIHttp.
From FvHttp Require SDSemPolicy HISem NgxReq.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Record tsem := TSem {
  ts_auth : bytes -> list bytes -> list bytes;   (* target, normalized Host values *)
  ts_path : bytes -> list bytes;
  ts_query : bytes -> list bytes }.

Definition hnf_t (T : tsem) (x : ha) (v : fview) : list bytes :=
  match v with
  | (m, t, fs, b) =>
      match x with
      | HMethod => [m]
      | HAuth => ts_auth T t (fnorm (field_values s_host fs))
      | HPath => ts_path T t
      | HQuery => ts_query T t
      | HField nm => fnorm (field_values nm fs)
      | HContent => [b]
      end
  end.

Definition sd_ii_c_ts : tsem :=
  TSem (fun t hs => match target_authority t with Some a => [lower a] | None => match hs with [h] => [lower h] | _ => [] end end)
    (fun t => [pnorm (raw_path t)]) raw_query.

Theorem hnf_is_t x v : hnf x v = hnf_t sd_ii_c_ts x v.
Proof. destruct v as [[[m t] fs] b]. destruct x; reflexivity. Qed.

Lemma hnf_t_ext T m t fs fs' b : (forall nm, fnorm (field_values nm fs) = fnorm (field_values nm fs')) ->
  forall x, hnf_t T x (m, t, fs, b) = hnf_t T x (m, t, fs', b).
Proof. intros F [| | | |nm|]; cbn [hnf_t]; try reflexivity; [rewrite F|apply F]; reflexivity. Qed.

Section TwoHopT.
  Context {Q : Type} (T : tsem).

  Definition hpol_t (t : @HISem.step fview ha) (g : Q -> nat -> fview -> Prop) (d : Q -> nat -> ha -> Prop) (rn : Q -> nat -> Prop)
    : @HISem.policy fview ha (list bytes) Q := HISem.Policy 1 (hnf_t T) (fun _ => t) g d rn.

  Lemma sees_hnf_t v w : sees fs_sim v w -> forall x, hnf_t T x v = hnf_t T x (wview w).
  Proof.
    destruct v as [[[m t] fs] b]. intros (-> & -> & F & ->). apply hnf_t_ext. intros nm. unfold fnorm.
    rewrite !SDSemPolicy.fnorm_sq, (field_values_sim nm _ _ F). reflexivity.
  Qed.

  Theorem twohop_r3sem_t q fuel ws g d rn chk : Forall qw_ok_ctl ws -> HISem.R3sem (hpol_t hid g d rn) (hx q fuel ws chk).
  Proof.
    intros H. destruct (fbe_stream_prefix _ _ _ fuel ws (ffaithful_spec q) H) as (k & Lk & F).
    pose proof (Forall2_length F) as L. rewrite length_firstn in L.
    intros k' j Lk' Lj. cbn in Lk'. assert (k' = 0) as -> by lia. cbn in Lj. unfold back in Lj.
    split; [exists j; split; [cbn; lia|reflexivity]|].
    intros i ->. intros x. cbn. unfold back.
    pose proof (f2nth _ _ _ fv0 qw0 F i Lj) as S. rewrite nth_firstn in S.
    destruct (Nat.ltb_spec i k) as [_|]; [|lia].
    change fv0 with (wview qw0). rewrite map_nth. exact (sees_hnf_t _ _ S x).
  Qed.

  Theorem twohop_r3plus_t q fuel ws g d rn chk : Forall qw_ok_ctl ws ->
    HISem.R3int (hpol_t hid g d rn) (hx q fuel ws chk) -> HISem.R3plus (hpol_t hid g d rn) (hx q fuel ws chk).
  Proof.
    intros H I. apply HISem.r3_transport; [intros k _ x a _; reflexivity|apply twohop_r3sem_t, H|exact I|].
    intros k i v q' _ m j _ m' _ _ x _ F. exact F.
  Qed.
End TwoHopT.

Definition tv (t : String.string) : fview := (NgxReq.s2b "GET", NgxReq.s2b t, [], []).

Theorem coverage :
  hnf HPath (tv "/a/../b") <> hnf HPath (tv "/b") /\
  hnf HAuth (tv "http://a:80/") <> hnf HAuth (tv "http://a/") /\
  hnf HPath (tv "http://a") <> hnf HPath (tv "http://a/") /\
  hnf HQuery (tv "/?%41") <> hnf HQuery (tv "/?A") /\
  (forall x, hnf x (tv "http://a/x") = hnf x (tv "https://a/x")).
Proof.
  split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|].
  split; [vm_compute; discriminate|]. intros [| | | |nm|]; vm_compute; reflexivity.
Qed.
