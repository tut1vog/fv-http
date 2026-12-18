(** * Profile inference for HTTP/1.1 request parsers (AA02–AA07 instance).

    The hypothesis space is the whole of [Spec.Profile] (2^24 profiles);
    nothing is enumerated.  The observation is the coarsest useful one:
    whether the parser accepts the input ([facc]); every finer lens of
    [Observation.v] refines it ([cand_lens_acc]).

    The key fact is monotonicity: acceptance is upward closed in the
    profile order ([facc_mono], from [Mono.Req_mono], [Main.spec_accept]
    and [Main.spec_complete]).  So the acceptance condition of a probe on
    all 2^24 profiles is fixed by two or three closed computations: the
    least profiles that accept it and the greatest that do not
    ([acc_single], [acc_or], [acc_and]).

    Results.

    - [probe_formula]: the 24 probes below have acceptance conditions that
      are single decision points, except probe 12 (accepted iff
      [lenient_request_line || bare_cr_start]) and probe 23 (accepted iff
      [other_codings && comp_params]).
    - [h1_cand_iff]: the exact candidate set after the 24 probes: every
      point is fixed, except [bare_cr_start] when the true profile is
      lenient on the request-line, and [comp_params] when it rejects other
      codings.  [h1_identified]: otherwise the profile is identified
      uniquely in 2^24.  [h1_undetermined]: the two exceptions are real
      for this probe set (both values remain).
    - [infer], [infer_exact]: a blind inference procedure that sees only
      an acceptance oracle, and returns a three-valued summary that is
      exactly the candidate set for this probe set.
    - [three_valued_loses]: for other evidence a three-valued summary is
      not exact: after probe 23 alone is rejected, [lenient] is excluded
      but every one of its points occurs in some candidate.
    - AA07: [Covers f q] (every request [q] accepts, the inspector [f]
      accepts with the same boundary and reading) holds on every
      candidate when [ws_colon] is identified false ([cand_covered]), and
      fails on every candidate when one probe separates them
      ([cand_not_covered]). *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Exec Mono SpRun Main Observation Candidates ObsEquiv.
Import ListNotations.

(** ** The acceptance observation *)

Definition acc (o : outcome) : bool := match o with OAccept _ _ _ => true | _ => false end.
Definition facc (p : Profile) (x : bytes) : bool := acc (spec p x).

Definition vacc (v : obsv) : bool := match o_verdict v with VAccept => true | _ => false end.

Lemma facc_fobs L p x : facc p x = vacc (fobs L p x).
Proof. unfold facc, fobs, vacc. destruct (spec p x); reflexivity. Qed.

Lemma facc_mono p q x : profile_le p q -> facc p x = true -> facc q x = true.
Proof.
  intros Hle. unfold facc, acc. destruct (spec p x) as [r rest c| |] eqn:E; try discriminate.
  intros _. apply spec_accept in E. apply (Req_mono p q Hle) in E.
  destruct (spec_complete q _ _ _ _ E) as (r' & c' & E' & _). rewrite E'. reflexivity.
Qed.

(** ** Decision points by index *)

Definition fld (i : nat) (p : Profile) : bool :=
  match i with
  | 0 => bare_lf_start p | 1 => bare_lf_fields p | 2 => bare_lf_trailer p
  | 3 => skip_leading_empty p | 4 => lenient_request_line p | 5 => consume_ws_lines p
  | 6 => unfold_obs_fold_fields p | 7 => unfold_obs_fold_trailer p | 8 => te_with_cl p
  | 9 => cl_duplicates p | 10 => te_in_http10 p | 11 => other_codings p
  | 12 => bare_cr_start p | 13 => bare_cr_fields p | 14 => bare_cr_trailer p
  | 15 => bare_cr_chunk p | 16 => nul_sp_fields p | 17 => nul_sp_trailer p
  | 18 => ctl_fields p | 19 => ctl_trailer p | 20 => userinfo_ok p
  | 21 => chunked_params p | 22 => ws_colon p | 23 => comp_params p
  | _ => false
  end.

Definition prof_of (f : nat -> bool) : Profile :=
  mkProfile (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11)
            (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19) (f 20) (f 21) (f 22) (f 23).

Lemma fld_prof_of i f : i < 24 -> fld i (prof_of f) = f i.
Proof. intros H. do 24 (destruct i as [|i]; [reflexivity|]). lia. Qed.

Lemma profile_ext p q : (forall i, i < 24 -> fld i p = fld i q) -> p = q.
Proof.
  intros H. destruct p, q.
  pose proof (H 0 ltac:(lia)); pose proof (H 1 ltac:(lia)); pose proof (H 2 ltac:(lia));
  pose proof (H 3 ltac:(lia)); pose proof (H 4 ltac:(lia)); pose proof (H 5 ltac:(lia));
  pose proof (H 6 ltac:(lia)); pose proof (H 7 ltac:(lia)); pose proof (H 8 ltac:(lia));
  pose proof (H 9 ltac:(lia)); pose proof (H 10 ltac:(lia)); pose proof (H 11 ltac:(lia));
  pose proof (H 12 ltac:(lia)); pose proof (H 13 ltac:(lia)); pose proof (H 14 ltac:(lia));
  pose proof (H 15 ltac:(lia)); pose proof (H 16 ltac:(lia)); pose proof (H 17 ltac:(lia));
  pose proof (H 18 ltac:(lia)); pose proof (H 19 ltac:(lia)); pose proof (H 20 ltac:(lia));
  pose proof (H 21 ltac:(lia)); pose proof (H 22 ltac:(lia)); pose proof (H 23 ltac:(lia)).
  cbn in *. subst. reflexivity.
Qed.

Definition profile_leb (p q : Profile) : bool :=
  forallb (fun i => implb (fld i p) (fld i q)) (seq 0 24).

Lemma implb_le a b : implb a b = true -> (a = true -> b = true).
Proof. destruct a, b; cbn; auto. Qed.

Lemma profile_leb_le p q : profile_leb p q = true -> profile_le p q.
Proof.
  unfold profile_leb. cbn [seq forallb fld]. intros H.
  repeat match goal with Hc : _ && _ = true |- _ => apply andb_prop in Hc; destruct Hc end.
  unfold profile_le. repeat split; apply implb_le; assumption.
Qed.

Definition only (ds : list nat) : Profile := prof_of (fun i => existsb (Nat.eqb i) ds).
Definition allbut (ds : list nat) : Profile := prof_of (fun i => negb (existsb (Nat.eqb i) ds)).

Lemma only_le ds p : (forall d, In d ds -> fld d p = true) -> profile_le (only ds) p.
Proof.
  intros H. apply profile_leb_le. unfold profile_leb. apply forallb_forall.
  intros i Hi. apply in_seq in Hi. unfold only. rewrite fld_prof_of by lia.
  destruct (existsb (Nat.eqb i) ds) eqn:E; [|reflexivity].
  apply existsb_exists in E as (d & Hd & Ed). apply Nat.eqb_eq in Ed. subst d.
  rewrite (H i Hd). reflexivity.
Qed.

Lemma allbut_le ds p : (forall d, In d ds -> fld d p = false) -> profile_le p (allbut ds).
Proof.
  intros H. apply profile_leb_le. unfold profile_leb. apply forallb_forall.
  intros i Hi. apply in_seq in Hi. unfold allbut. rewrite fld_prof_of by lia.
  destruct (existsb (Nat.eqb i) ds) eqn:E; [|destruct (fld i p); reflexivity].
  apply existsb_exists in E as (d & Hd & Ed). apply Nat.eqb_eq in Ed. subst d.
  rewrite (H i Hd). reflexivity.
Qed.

(** ** Acceptance conditions from closed computations *)

Lemma acc_single d x :
  facc (only [d]) x = true -> facc (allbut [d]) x = false -> forall p, facc p x = fld d p.
Proof.
  intros H1 H0 p. destruct (fld d p) eqn:E.
  - apply (facc_mono (only [d]) p x); [apply only_le; intros d' [<-|[]]; exact E|exact H1].
  - destruct (facc p x) eqn:A; [|reflexivity].
    apply (facc_mono p (allbut [d]) x) in A; [congruence|].
    apply allbut_le. intros d' [<-|[]]. exact E.
Qed.

Lemma acc_or a b x :
  facc (only [a]) x = true -> facc (only [b]) x = true -> facc (allbut [a; b]) x = false ->
  forall p, facc p x = fld a p || fld b p.
Proof.
  intros Ha Hb H0 p. destruct (fld a p) eqn:Ea; [|destruct (fld b p) eqn:Eb]; cbn.
  - apply (facc_mono (only [a]) p x); [apply only_le; intros d' [<-|[]]; exact Ea|exact Ha].
  - apply (facc_mono (only [b]) p x); [apply only_le; intros d' [<-|[]]; exact Eb|exact Hb].
  - destruct (facc p x) eqn:A; [|reflexivity].
    apply (facc_mono p (allbut [a; b]) x) in A; [congruence|].
    apply allbut_le. intros d' [<-|[<-|[]]]; assumption.
Qed.

Lemma acc_and a b x :
  facc (only [a; b]) x = true -> facc (allbut [a]) x = false -> facc (allbut [b]) x = false ->
  forall p, facc p x = fld a p && fld b p.
Proof.
  intros H1 Ha Hb p. destruct (fld a p) eqn:Ea; [destruct (fld b p) eqn:Eb|]; cbn.
  - apply (facc_mono (only [a; b]) p x); [|exact H1].
    apply only_le. intros d' [<-|[<-|[]]]; assumption.
  - destruct (facc p x) eqn:A; [|reflexivity].
    apply (facc_mono p (allbut [b]) x) in A; [congruence|].
    apply allbut_le. intros d' [<-|[]]. exact Eb.
  - destruct (facc p x) eqn:A; [|reflexivity].
    apply (facc_mono p (allbut [a]) x) in A; [congruence|].
    apply allbut_le. intros d' [<-|[]]. exact Ea.
Qed.

(** ** The probes *)

Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Definition CRLF : bytes := [x0d; x0a].
Definition LFb : bytes := [x0a].
Definition CRb : bytes := [x0d].
Definition rline : bytes := s2b "GET / HTTP/1.1".
Definition host : bytes := s2b "Host: a".
Definition base : bytes := rline ++ CRLF ++ host ++ CRLF.
Definition te_chunked : bytes := s2b "Transfer-Encoding: chunked".
(** A chunked request up to its trailer section. *)
Definition chk : bytes := base ++ te_chunked ++ CRLF ++ CRLF ++ s2b "0" ++ CRLF.
Definition fline (s : String.string) : bytes := s2b s ++ CRLF.

(** Probe [k] targets decision point [k] (see [fld]). *)
Definition probes : list bytes := [
  (*  0 *) rline ++ LFb ++ host ++ CRLF ++ CRLF;
  (*  1 *) base ++ s2b "X: y" ++ LFb ++ CRLF;
  (*  2 *) chk ++ s2b "X: y" ++ LFb ++ CRLF;
  (*  3 *) CRLF ++ base ++ CRLF;
  (*  4 *) fline "GET  / HTTP/1.1" ++ host ++ CRLF ++ CRLF;
  (*  5 *) rline ++ CRLF ++ fline " X: y" ++ host ++ CRLF ++ CRLF;
  (*  6 *) base ++ fline "X: y" ++ fline " z" ++ CRLF;
  (*  7 *) chk ++ fline "X: y" ++ fline " z" ++ CRLF;
  (*  8 *) base ++ fline "Content-Length: 0" ++ te_chunked ++ CRLF ++ CRLF ++ fline "0" ++ CRLF;
  (*  9 *) base ++ fline "Content-Length: 0" ++ fline "Content-Length: 0" ++ CRLF;
  (* 10 *) fline "GET / HTTP/1.0" ++ te_chunked ++ CRLF ++ CRLF ++ fline "0" ++ CRLF;
  (* 11 *) base ++ fline "Transfer-Encoding: gzip, chunked" ++ CRLF ++ fline "0" ++ CRLF;
  (* 12 *) s2b "GET /" ++ CRb ++ fline "HTTP/1.1" ++ host ++ CRLF ++ CRLF;
  (* 13 *) base ++ s2b "X: y" ++ CRb ++ fline "z" ++ CRLF;
  (* 14 *) chk ++ s2b "X: y" ++ CRb ++ fline "z" ++ CRLF;
  (* 15 *) base ++ te_chunked ++ CRLF ++ CRLF ++ s2b "0;a=" ++ [x22] ++ s2b "b" ++ CRb
             ++ s2b "c" ++ [x22] ++ CRLF ++ CRLF;
  (* 16 *) base ++ s2b "X: y" ++ [x00] ++ fline "z" ++ CRLF;
  (* 17 *) chk ++ s2b "X: y" ++ [x00] ++ fline "z" ++ CRLF;
  (* 18 *) base ++ s2b "X: y" ++ [x01] ++ fline "z" ++ CRLF;
  (* 19 *) chk ++ s2b "X: y" ++ [x01] ++ fline "z" ++ CRLF;
  (* 20 *) fline "GET http://u@a/ HTTP/1.1" ++ host ++ CRLF ++ CRLF;
  (* 21 *) base ++ fline "Transfer-Encoding: chunked;a=b" ++ CRLF ++ fline "0" ++ CRLF;
  (* 22 *) base ++ fline "X : y" ++ CRLF;
  (* 23 *) base ++ fline "Transfer-Encoding: gzip;a=b, chunked" ++ CRLF ++ fline "0" ++ CRLF
].

Lemma probes_length : length probes = 24.
Proof. reflexivity. Qed.

Definition probe_at (k : nat) : bytes := nth k probes [].

(** The acceptance condition of probe [k]. *)
Definition pform (k : nat) (p : Profile) : bool :=
  if k =? 12 then fld 4 p || fld 12 p
  else if k =? 23 then fld 11 p && fld 23 p
  else fld k p.

Ltac single := apply acc_single; vm_compute; reflexivity.

Theorem probe_formula k p : k < 24 -> facc p (probe_at k) = pform k p.
Proof.
  intros Hk. unfold pform.
  do 24 (destruct k as [|k]; [cbn [Nat.eqb]; revert p;
    first [ apply acc_or; vm_compute; reflexivity
          | apply acc_and; vm_compute; reflexivity
          | single ]|]).
  lia.
Qed.

(** ** The candidate set *)

Definition semA : Profile -> bytes -> bool -> Prop := semf facc.
Definition Hall : Profile -> Prop := fun _ => True.

(** The evidence of probing a black box that behaves like [t]. *)
Definition E_of (t : Profile) : evidence bytes bool := probe facc t probes.

Lemma in_probes x : In x probes <-> exists k, k < 24 /\ x = probe_at k.
Proof.
  split.
  - intros Hx. destruct (In_nth probes x [] Hx) as (k & Hk & E).
    exists k. rewrite probes_length in Hk. split; [exact Hk|]. symmetry. exact E.
  - intros (k & Hk & ->). apply nth_In. rewrite probes_length. exact Hk.
Qed.

Lemma cand_pform t q :
  Cand semA Hall (E_of t) q <-> forall k, k < 24 -> pform k q = pform k t.
Proof.
  unfold Cand, Hall, E_of, semA. rewrite probe_compatible. split.
  - intros [_ H] k Hk. rewrite <- !probe_formula by exact Hk. apply H, in_probes. eauto.
  - intros H. split; [exact I|]. intros x Hx. apply in_probes in Hx as (k & Hk & ->).
    rewrite !probe_formula by exact Hk. apply H, Hk.
Qed.

Lemma pform_other k p : k <> 12 -> k <> 23 -> pform k p = fld k p.
Proof.
  intros H1 H2. unfold pform. apply Nat.eqb_neq in H1, H2. rewrite H1, H2. reflexivity.
Qed.

(** The exact candidate set: a cube with at most two free points. *)
Theorem h1_cand_iff t q :
  Cand semA Hall (E_of t) q <->
  (forall k, k < 24 -> k <> 12 -> k <> 23 -> fld k q = fld k t) /\
  (fld 4 t = false -> fld 12 q = fld 12 t) /\
  (fld 11 t = true -> fld 23 q = fld 23 t).
Proof.
  rewrite cand_pform. split.
  - intros H. assert (Hf : forall k, k < 24 -> k <> 12 -> k <> 23 -> fld k q = fld k t).
    { intros k Hk H1 H2. rewrite <- !(pform_other k) by assumption. apply H, Hk. }
    split; [exact Hf|split].
    + intros E4. pose proof (H 12 ltac:(lia)) as H12. unfold pform in H12. cbn [Nat.eqb] in H12.
      rewrite (Hf 4 ltac:(lia) ltac:(lia) ltac:(lia)), E4 in H12. exact H12.
    + intros E11. pose proof (H 23 ltac:(lia)) as H23. unfold pform in H23. cbn [Nat.eqb] in H23.
      rewrite (Hf 11 ltac:(lia) ltac:(lia) ltac:(lia)), E11 in H23. exact H23.
  - intros (Hf & H12 & H23) k Hk.
    destruct (Nat.eq_dec k 12) as [->|N12]; [|destruct (Nat.eq_dec k 23) as [->|N23]].
    + unfold pform. cbn [Nat.eqb]. rewrite (Hf 4 ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (fld 4 t); [reflexivity|]. rewrite H12 by reflexivity. reflexivity.
    + unfold pform. cbn [Nat.eqb]. rewrite (Hf 11 ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (fld 11 t); [|reflexivity]. rewrite H23 by reflexivity. reflexivity.
    + rewrite !pform_other by assumption. apply Hf; assumption.
Qed.

(** The true profile is never excluded. *)
Corollary h1_truth_kept t : Cand semA Hall (E_of t) t.
Proof. apply probe_self. exact I. Qed.

(** Unique identification in the whole space of 2^24 profiles. *)
Theorem h1_identified t :
  lenient_request_line t = false -> other_codings t = true ->
  forall q, Cand semA Hall (E_of t) q <-> q = t.
Proof.
  intros E4 E11 q. split; [|intros ->; apply h1_truth_kept].
  rewrite h1_cand_iff. intros (Hf & H12 & H23). apply profile_ext. intros i Hi.
  destruct (Nat.eq_dec i 12) as [->|N12]; [apply H12, E4|].
  destruct (Nat.eq_dec i 23) as [->|N23]; [apply H23, E11|].
  apply Hf; assumption.
Qed.

(** The profile with point [j] flipped. *)
Definition flip (j : nat) (p : Profile) : Profile :=
  prof_of (fun i => if i =? j then negb (fld j p) else fld i p).

Lemma fld_flip i j p : i < 24 -> fld i (flip j p) = if i =? j then negb (fld j p) else fld i p.
Proof. intros Hi. unfold flip. rewrite fld_prof_of by exact Hi. reflexivity. Qed.

(** The two free points are really free for this probe set. *)
Theorem h1_undetermined t :
  (lenient_request_line t = true ->
     Cand semA Hall (E_of t) (flip 12 t) /\ bare_cr_start (flip 12 t) <> bare_cr_start t) /\
  (other_codings t = false ->
     Cand semA Hall (E_of t) (flip 23 t) /\ comp_params (flip 23 t) <> comp_params t).
Proof.
  split; intros E.
  - split.
    + apply h1_cand_iff. split; [|split].
      * intros k Hk N1 N2. rewrite fld_flip by exact Hk. apply Nat.eqb_neq in N1. rewrite N1. reflexivity.
      * intros E4. cbn in E4. congruence.
      * intros _. rewrite fld_flip by lia. reflexivity.
    + change (bare_cr_start (flip 12 t)) with (fld 12 (flip 12 t)).
      rewrite fld_flip by lia. cbn. destruct (bare_cr_start t); discriminate.
  - split.
    + apply h1_cand_iff. split; [|split].
      * intros k Hk N1 N2. rewrite fld_flip by exact Hk. apply Nat.eqb_neq in N2. rewrite N2. reflexivity.
      * intros _. rewrite fld_flip by lia. reflexivity.
      * intros E11. cbn in E11. congruence.
    + change (comp_params (flip 23 t)) with (fld 23 (flip 23 t)).
      rewrite fld_flip by lia. cbn. destruct (comp_params t); discriminate.
Qed.

(** Every finer lens gives a candidate set inside this one. *)
Theorem cand_lens_acc L t q xs :
  Cand (semf (fobs L)) Hall (probe (fobs L) t xs) q -> Cand semA Hall (probe facc t xs) q.
Proof.
  intros [_ Hc]. split; [exact I|].
  exact (compat_coarsen (fobs L) facc vacc (facc_fobs L) t q xs Hc).
Qed.

(** ** Blind inference: an acceptance oracle in, a three-valued summary out *)

(** [infer] sees only the oracle; the profile is not an argument. *)
Definition infer (oracle : bytes -> bool) : list (option bool) :=
  map (fun k =>
         if k =? 12 then (if oracle (probe_at 4) then None else Some (oracle (probe_at 12)))
         else if k =? 23 then (if oracle (probe_at 11) then Some (oracle (probe_at 23)) else None)
         else Some (oracle (probe_at k)))
      (seq 0 24).

Lemma infer_nth o k : k < 24 ->
  nth k (infer o) None =
    if k =? 12 then (if o (probe_at 4) then None else Some (o (probe_at 12)))
    else if k =? 23 then (if o (probe_at 11) then Some (o (probe_at 23)) else None)
    else Some (o (probe_at k)).
Proof.
  intros Hk. do 24 (destruct k as [|k]; [reflexivity|]). lia.
Qed.

(** The summary is exact for this probe set: a profile is a candidate iff
    it matches every known point. *)
Theorem infer_exact t q :
  Cand semA Hall (E_of t) q <->
  forall k b, k < 24 -> nth k (infer (facc t)) None = Some b -> fld k q = b.
Proof.
  rewrite h1_cand_iff. split.
  - intros (Hf & H12 & H23) k b Hk. rewrite infer_nth by exact Hk.
    destruct (Nat.eq_dec k 12) as [->|N12]; [|destruct (Nat.eq_dec k 23) as [->|N23]].
    + cbn [Nat.eqb]. rewrite !probe_formula by lia. unfold pform; cbn [Nat.eqb].
      destruct (fld 4 t) eqn:E4; [discriminate|]. cbn [orb]. intros [=<-]. apply H12. reflexivity.
    + cbn [Nat.eqb]. rewrite !probe_formula by lia. unfold pform; cbn [Nat.eqb].
      destruct (fld 11 t) eqn:E11; [|discriminate]. cbn [andb]. intros [=<-]. apply H23. reflexivity.
    + rewrite (proj2 (Nat.eqb_neq k 12) N12), (proj2 (Nat.eqb_neq k 23) N23).
      rewrite probe_formula, pform_other by assumption. intros [=<-]. apply Hf; assumption.
  - intros H. split; [|split].
    + intros k Hk N1 N2. apply (H k); [exact Hk|]. rewrite infer_nth by exact Hk.
      rewrite (proj2 (Nat.eqb_neq k 12) N1), (proj2 (Nat.eqb_neq k 23) N2).
      rewrite probe_formula, pform_other by assumption. reflexivity.
    + intros E4. apply (H 12); [lia|]. rewrite infer_nth by lia. cbn [Nat.eqb].
      rewrite !probe_formula by lia. unfold pform; cbn [Nat.eqb]. rewrite E4. reflexivity.
    + intros E11. apply (H 23); [lia|]. rewrite infer_nth by lia. cbn [Nat.eqb].
      rewrite !probe_formula by lia. unfold pform; cbn [Nat.eqb]. rewrite E11. reflexivity.
Qed.

(** The points the summary leaves open. *)
Definition unknowns (oracle : bytes -> bool) : list nat :=
  let l := infer oracle in
  filter (fun k => match nth k l None with None => true | Some _ => false end) (seq 0 24).

(** ** A three-valued summary can lose information *)

(** After probe 23 alone is seen rejected, the candidates are the
    profiles with [~ (other_codings /\ comp_params)].  Each point takes
    each value in some candidate, so the per-point summary is "unknown"
    everywhere and admits [lenient], which is not a candidate. *)
Theorem three_valued_loses :
  let E := [(probe_at 23, false)] in
  ~ Cand semA Hall E lenient /\
  forall i b, i < 24 -> exists q, Cand semA Hall E q /\ fld i q = b.
Proof.
  intros E. split.
  - intros [_ Hc]. inversion Hc as [|e l He _]; subst. unfold semA, semf in He. cbn [fst snd] in He.
    rewrite probe_formula in He by lia. discriminate He.
  - intros i b Hi.
    assert (Hc : forall q, fld 11 q && fld 23 q = false -> Cand semA Hall E q).
    { intros q Hq. split; [exact I|]. constructor; [|constructor].
      unfold semA, semf. cbn [fst snd]. rewrite probe_formula by lia. exact Hq. }
    destruct b.
    + destruct (Nat.eq_dec i 11) as [->|N].
      * exists (allbut [23]). split; [apply Hc; reflexivity|reflexivity].
      * exists (allbut [11]). split; [apply Hc; reflexivity|].
        unfold allbut. rewrite fld_prof_of by exact Hi. cbn.
        apply Nat.eqb_neq in N. rewrite N. reflexivity.
    + exists strict. split; [apply Hc; reflexivity|].
      do 24 (destruct i as [|i]; [reflexivity|]). lia.
Qed.

(** ** AA07: an inspector that covers every candidate *)

(** [f] covers [q]: whatever [q] accepts, [f] accepts with the same
    boundary and the same request (up to SP runs).  An inspector (a WAF,
    a logging front) with profile [f] then sees every request that a back
    end with profile [q] acts on, exactly as the back end reads it. *)
Definition Covers (f q : Profile) : Prop :=
  forall x r rest c, spec q x = OAccept r rest c ->
    exists r' c', spec f x = OAccept r' rest c' /\ req_sim r r'.

Lemma covers_le f q : profile_le q f -> Covers f q.
Proof.
  intros Hle x r rest c E. apply spec_accept in E. apply (Req_mono q f Hle) in E.
  exact (spec_complete f _ _ _ _ E).
Qed.

Lemma not_covers f q x : facc q x = true -> facc f x = false -> ~ Covers f q.
Proof.
  unfold facc, acc. intros Hq Hf Hc.
  destruct (spec q x) as [r rest c| |] eqn:E; try discriminate.
  destruct (Hc x r rest c E) as (r' & c' & E' & _). rewrite E' in Hf. discriminate.
Qed.

(** The most lenient RFC request parser covers every candidate once the
    evidence shows the black box rejects whitespace before a colon; free
    points do not matter. *)
Theorem cand_covered t :
  ws_colon t = false -> forall q, Cand semA Hall (E_of t) q -> Covers lenient_req q.
Proof.
  intros Hw q Hq. apply covers_le, profile_le_lenient_req.
  apply h1_cand_iff in Hq as (Hf & _). exact (eq_trans (Hf 22 ltac:(lia) ltac:(lia) ltac:(lia)) Hw).
Qed.

(** One separating probe in the evidence decides the opposite verdict
    for every candidate. *)
Theorem cand_not_covered t f k :
  k < 24 -> facc t (probe_at k) = true -> facc f (probe_at k) = false ->
  forall q, Cand semA Hall (E_of t) q -> ~ Covers f q.
Proof.
  intros Hk Ht Hf q Hq. apply (not_covers f q (probe_at k)); [|exact Hf].
  destruct Hq as [_ Hc].
  rewrite (proj1 (probe_compatible _ _ _ facc t q probes) Hc); [exact Ht|].
  apply in_probes. eauto.
Qed.

(** The real implementation: if its acceptance is represented by some
    profile, the evidence above transfers to it. *)
Definition Iacc (accepts : bytes -> bool) : bytes -> bool -> Prop := fun x b => accepts x = b.

Theorem impl_accept_covered (accepts : bytes -> bool) t :
  (forall x, In x probes -> accepts x = facc t x) ->
  ws_colon t = false ->
  (exists q, Represents semA (Iacc accepts) q) ->
  forall x, accepts x = true -> facc lenient_req x = true.
Proof.
  intros Hobs Hw [q Hr] x Hx.
  assert (Hq : Cand semA Hall (E_of t) q).
  { apply (inference_sound _ _ _ semA Hall (Iacc accepts)); [exact I|exact Hr|].
    unfold Observes, E_of, probe. rewrite Forall_map, Forall_forall. intros y Hy.
    apply Hobs, Hy. }
  pose proof (Hr x true Hx) as Hqx. unfold semA, semf, facc, acc in Hqx.
  destruct (spec q x) as [r rest c| |] eqn:E; try discriminate.
  destruct (cand_covered t Hw q Hq x r rest c E) as (r' & c' & E' & _).
  unfold facc, acc. rewrite E'. reflexivity.
Qed.
