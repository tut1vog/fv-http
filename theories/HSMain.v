(** * HS07-HS09 (file HSMain): the HTTP Standard Safety proposition and its first HTTP/1.1 answer

    HS07, the proposition (section [Goal]).  For a domain [Exec] of
    executions, the compliant ones [Compliant] (the set H_RFC), a chain
    length [len] and an observation map [obs] to SD 1.0 hops (pi):
    - [HSYes]: some compliant execution has [SDCore.ChainSmuggling];
    - [HSNo]: no compliant execution has it.
    [hs_no_iff]: [HSNo] is exactly [~ HSYes] (constructively);
    [hs_no_of_boundary]: [ChainBoundary] on every compliant execution
    gives [HSNo] ([SDCore.boundary_no_smuggling]).  SD 1.0 is used as
    frozen; nothing here redefines it.

    HS08-HS09, the HTTP/1.1 instance (H1-v1 domain of [HSDomain]):
    - [H1Compliant]: every hop [k <= n] has a compliant writer and a
      compliant recipient ([HSDomain.WriterCompliant],
      [HSDomain.ReaderCompliant]); [h1obs] is [HSDomain.pi] per hop.
    - [hs_h1_boundary], [hs_h1_no]: every such execution has
      [ChainBoundary], so [HSNo] holds on the H1-v1 domain.
    - [hs_h1_nonvacuous]: the domain contains a two-hop execution where
      each recipient takes two requests, one framed by its (absent)
      content length and one chunked.
    - [hs_h1_reduction]: for any larger class of sender outputs, one
      RFC-level lemma, [SelfDelim], is a sufficient condition for the
      answer NO: every RFC-permitted accept of a write followed by any
      bytes ends at the end of the write.  Only this direction is proved;
      [SelfDelim] quantifies over every suffix, [HSNo] only over the
      executions of the domain, so a failure of [SelfDelim] does not by
      itself give [HSYes] (HS-F01).  [qw_selfdelim] proves it for the
      H1-v1 writer; for the full RFC 9112 sender relation it is open
      obligation HS-O1 ([docs/hs-v1.md]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Ambiguity H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HSDomain.
Import ListNotations.

(** ** HS07: the proposition *)
Section Goal.
  Variable Exec : Type.
  Variable Compliant : Exec -> Prop.
  Variable len : Exec -> nat.
  Variable U : nat -> Type.
  Variable obs : Exec -> forall k, hop (U k).

  Definition HSYes : Prop := exists t, Compliant t /\ ChainSmuggling (obs t) (len t).
  Definition HSNo : Prop := forall t, Compliant t -> ~ ChainSmuggling (obs t) (len t).

  Theorem hs_no_iff : HSNo <-> ~ HSYes.
  Proof.
    split.
    - intros N (t & C & S). exact (N t C S).
    - intros N t C S. apply N. exists t. auto.
  Qed.

  Theorem hs_no_of_boundary : (forall t, Compliant t -> ChainBoundary (obs t) (len t)) -> HSNo.
  Proof. intros B t C. exact (boundary_no_smuggling _ _ _ (B t C)). Qed.
End Goal.

Arguments HSYes {Exec} Compliant len {U} obs.
Arguments HSNo {Exec} Compliant len {U} obs.

(** ** HS08-HS09: HTTP/1.1, domain H1-v1 *)

Record h1exec := H1X {
  hx_n : nat;                      (** last hop *)
  hx_ws : nat -> list qwrite;      (** what the sender of hop [k] writes *)
  hx_be : nat -> backend;          (** the recipient of hop [k] *)
  hx_fuel : nat -> nat;            (** how many takes of hop [k] are observed *)
}.

Definition H1Compliant (t : h1exec) : Prop :=
  forall k, k <= hx_n t -> WriterCompliant (hx_ws t k) /\ ReaderCompliant (hx_be t k).

Definition h1obs (t : h1exec) : forall k, hop nat := fun k => pi (hx_ws t k) (hx_be t k) (hx_fuel t k).

Theorem hs_h1_boundary t : H1Compliant t -> ChainBoundary (h1obs t) (hx_n t).
Proof.
  intros C k Lk. destruct (C k Lk) as [Hw Hr].
  exact (pi_boundary _ _ _ Hw (reader_faithful _ Hr)).
Qed.

Theorem hs_h1_no : HSNo H1Compliant hx_n h1obs.
Proof. apply hs_no_of_boundary. exact hs_h1_boundary. Qed.

Corollary hs_h1_not_yes : ~ HSYes H1Compliant hx_n h1obs.
Proof. apply hs_no_iff. exact hs_h1_no. Qed.

(** ** HS08: the domain is not empty *)

Definition s_Host : bytes := [x48; x6f; x73; x74].
Definition s_TE : bytes := [x54; x72; x61; x6e; x73; x66; x65; x72; x2d; x45; x6e; x63; x6f; x64; x69; x6e; x67].
Definition s_POST : bytes := [x50; x4f; x53; x54].

(** "POST / HTTP/1.1", Host, Transfer-Encoding: chunked, content "ab" in
    one chunk. *)
Definition w_post : qwrite :=
  mkQw hex s_POST [x2f] [(s_Host, [x61]); (s_TE, s_chunked)] (QChunk [[x61; x62]] []) [x61; x62].

Lemma w_post_ok : qw_ok w_post.
Proof.
  split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|].
  cbn [qw_fs qw_fr qw_body w_post qfr_ok].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; reflexivity.
Qed.

Definition t_demo : h1exec := H1X 1 (fun _ => [w_get; w_post]) (fun _ => be_spec strict) (fun _ => 3).

Theorem hs_h1_nonvacuous :
  H1Compliant t_demo /\ (forall k, k <= 1 -> length (hr (h1obs t_demo k)) = 2) /\
  ChainBoundary (h1obs t_demo) 1 /\ ~ ChainSmuggling (h1obs t_demo) 1.
Proof.
  assert (C : H1Compliant t_demo).
  { intros k _. split.
    - constructor; [exact w_get_ok|constructor; [exact w_post_ok|constructor]].
    - apply spec_reader_compliant. reflexivity. }
  split; [exact C|]. split.
  - intros k _. vm_compute. reflexivity.
  - split; [exact (hs_h1_boundary _ C)|exact (hs_h1_no _ C)].
Qed.

(** ** HS09: the reduction for any sender class *)
Section Gen.
  Variables (W : Type) (wb : W -> bytes) (P : W -> Prop).

  (** The RFC-level lemma the answer needs: an RFC-permitted accept of a
      compliant write, followed by anything, stops at its end. *)
  Definition SelfDelim : Prop := forall w y q r c, P w -> Allowed (wb w ++ y) (OAccept q r c) -> r = y.
  Definition NonEmptyW : Prop := forall w, P w -> 0 < length (wb w).

  Fixpoint gcums (off : nat) (ws : list W) : list nat :=
    match ws with [] => [] | w :: r => (off + length (wb w)) :: gcums (off + length (wb w)) r end.

  Definition gstream (ws : list W) : bytes := flat_map wb ws.

  Definition gpi (ws : list W) (be : backend) (fuel : nat) : hop nat :=
    Hop (h1_w (gcums 0 ws)) (h1_r (rends be fuel 0 (gstream ws)) (rends be fuel 0 (gstream ws))).

  Hypotheses (Hsd : SelfDelim) (Hne : NonEmptyW).

  Lemma gcums_length off ws : length (gcums off ws) = length ws.
  Proof. revert off. induction ws as [|w ws IH]; intros off; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

  Lemma gcums_gt ws : Forall P ws -> forall off i, i < length ws -> off < nth i (gcums off ws) 0.
  Proof.
    induction 1 as [|w ws Hw _ IH]; intros off i L; cbn in L; [lia|].
    pose proof (Hne w Hw). destruct i as [|i]; cbn [gcums nth]; [lia|].
    pose proof (IH (off + length (wb w)) i ltac:(lia)). lia.
  Qed.

  Lemma gcums_incr ws : Forall P ws -> forall off, Incr (gcums off ws).
  Proof.
    induction 1 as [|w ws Hw Hws IH]; intros off j Lj; cbn [gcums length] in *; [lia|].
    pose proof (Hne w Hw). rewrite gcums_length in Lj.
    destruct j as [|j]; [cbn; lia|].
    cbn [prev nth]. destruct j as [|j].
    - apply gcums_gt; [exact Hws|lia].
    - pose proof (IH (off + length (wb w)) (S j) ltac:(rewrite gcums_length; lia)) as I.
      cbn [prev] in I. exact I.
  Qed.

  Lemma grends_prefix be : ReaderCompliant be -> forall ws, Forall P ws -> forall fuel off,
    exists k, k <= length ws /\ rends be fuel off (gstream ws) = firstn k (gcums off ws).
  Proof.
    intros [Hn Ha] ws Hws fuel. revert ws Hws. induction fuel as [|f IH]; intros ws Hws off.
    - exists 0. split; [lia|reflexivity].
    - destruct ws as [|w ws].
      + exists 0. split; [lia|]. cbn [rends gstream flat_map]. rewrite Hn. reflexivity.
      + inversion Hws as [|? ? Hw Hws']; subst. cbn [gstream flat_map rends]. fold (gstream ws).
        destruct (be (wb w ++ gstream ws)) as [[[[m t] b] r]|] eqn:E.
        * destruct (Ha _ _ _ _ _ E) as (q & c & HA & _). rewrite (Hsd w _ q r c Hw HA).
          replace (length (wb w ++ gstream ws) - length (gstream ws)) with (length (wb w))
            by (rewrite length_app; lia).
          destruct (IH ws Hws' (off + length (wb w))) as (k & Lk & Ek).
          exists (S k). split; [cbn; lia|]. rewrite Ek. reflexivity.
        * exists 0. split; [lia|reflexivity].
  Qed.

  Theorem gpi_boundary ws be fuel : Forall P ws -> ReaderCompliant be ->
    HopSI (gpi ws be fuel) /\ Exclusive (hr (gpi ws be fuel)).
  Proof.
    intros Hws Hr.
    destruct (grends_prefix be Hr ws Hws fuel 0) as (k & Lk & Ek).
    unfold gpi. rewrite Ek. set (cs := gcums 0 ws).
    assert (Ic : Incr cs) by (apply gcums_incr; exact Hws).
    assert (Ie : Incr (firstn k cs)) by (apply incr_firstn; exact Ic).
    assert (Lc : length cs = length ws) by apply gcums_length.
    split.
    - unfold HopSI. cbn [hw hr]. intros m Hm. unfold h1_r in Hm. apply in_map_iff in Hm as (j & <- & Ij).
      apply in_seq in Ij. rewrite length_firstn in Ij.
      exists (WM j (prev cs j) (iv (prev cs j) (nth j cs 0))). split.
      + unfold h1_w. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
      + unfold Owns. cbn. unfold ms. rewrite prev_firstn_lt, nth_firstn_lt' by lia.
        split; [reflexivity|]. intros u Hu. exact Hu.
    - cbn [hr]. apply (h1_exclusive _ _ (firstn k cs)).
      split; [reflexivity|]. split; [reflexivity|]. intros j Lj. unfold ms.
      pose proof (Ie j Lj). lia.
  Qed.
End Gen.

(** The general chain domain over a sender class, and its answer. *)
Record gexec (W : Type) := GX { gx_n : nat; gx_ws : nat -> list W; gx_be : nat -> backend; gx_fuel : nat -> nat }.
Arguments GX {W}. Arguments gx_n {W}. Arguments gx_ws {W}. Arguments gx_be {W}. Arguments gx_fuel {W}.

Definition GCompliant {W} (P : W -> Prop) (t : gexec W) : Prop :=
  forall k, k <= gx_n t -> Forall P (gx_ws t k) /\ ReaderCompliant (gx_be t k).

Definition gobs {W} (wb : W -> bytes) (t : gexec W) : forall k, hop nat :=
  fun k => gpi W wb (gx_ws t k) (gx_be t k) (gx_fuel t k).

Theorem hs_h1_reduction W (wb : W -> bytes) (P : W -> Prop) :
  SelfDelim W wb P -> NonEmptyW W wb P -> HSNo (GCompliant P) gx_n (gobs wb).
Proof.
  intros Hsd Hne. apply hs_no_of_boundary. intros t C k Lk. destruct (C k Lk) as [Hw Hr].
  exact (gpi_boundary W wb P Hsd Hne _ _ _ Hw Hr).
Qed.

(** The H1-v1 writer meets the reduction's hypotheses. *)
Theorem qw_selfdelim : SelfDelim qwrite qw_bytes qw_ok.
Proof. intros w y q r c Hw HA. exact (proj2 (allowed_on_write w y q r c Hw HA)). Qed.

Theorem qw_nonempty : NonEmptyW qwrite qw_bytes qw_ok.
Proof. intros w _. apply qw_bytes_nonempty. Qed.

Corollary hs_h1_no_gen : HSNo (GCompliant qw_ok) gx_n (gobs qw_bytes).
Proof. exact (hs_h1_reduction _ _ _ qw_selfdelim qw_nonempty). Qed.
