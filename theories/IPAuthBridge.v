(** * IP49 (file IPAuthBridge): SD's [HopSpec] / [Conforms] as authorised intent preservation

    A bridge file: with [IPBridge] it is one of the two IP files allowed
    to import SD modules (registered in scripts/check-ip.sh).  It changes
    nothing in SD; it states [SDAudit.Conforms], [SDAudit.seq] and
    [SDChainInt.EConf] in the terms of IP-III-B (IPAuth, IPAuthComp).

    The canonical interpretation [IPBridge.sreq] gives each request
    exactly itself as intent (singleton, deterministic), and
    [IPBridge.obs_preserve k] is [SDSemPolicy.Preserve k] as an observer.
    - [asound_sreq], [acomplete_sreq], [aexact_sreq]: on singletons the
      three authorised guarantees are all the relation itself
      ([A a c]).
    - [conforms_apres]: [Conforms P a c] is exactly [IPAuth.APres] with
      protected family [[obs_preserve (keep P)]] and authorisation
      [auth P]: intent equivalence on the kept dimensions and authorised
      soundness; [conforms_ieq_aexact]: equivalently with [AExact]
      (singletons); [conforms_asoundp]: and with the single-witness form
      [IPAuth.ASoundP].  So a [HopSpec] is a (protected family,
      authorisation) pair with [P = [obs_preserve keep]]; SD does not
      require [auth P] to fix the kept fields ([IPAuth.AFixes]) -- it
      intersects them.  [conforms_fixed]: when [auth P] does fix them,
      [Conforms P] is [auth P] alone.
    - [tconforms_iff]: every pair of a transformation conforms iff it
      is [IPAuth.TAPres].
    - Sequential composition.  [conforms_seq_iff]: [Conforms (seq P Q)]
      is equivalence on the intersection of the kept sets and
      authorised soundness for the relational composite
      [IPAuthComp.rcomp (auth P) (auth Q)]; [conforms_seq_ip]
      re-derives [SDAudit.conforms_seq] from [IPAuthComp.asound_comp]
      and [SDSemPolicy.preserve_meet].  The converse fails:
      [seq_not_chain] gives [P], [Q], [a], [c] with [Conforms (seq P Q) a c]
      and no intermediate [b] with [Conforms P a b /\ Conforms Q b c]
      (the composite authorisation passes through a request the first
      hop's [Preserve] forbids).  So [seq] is an over-approximation of
      a two-hop chain: it forgets the intermediate [Preserve], as the
      relational composite of IP48 forgets the intermediate message.
    - The nondeterministic decoder.  [econf_asound]: [EConf Dec P e c]
      is [ASound (Conforms P) Dec sreq e c] (some decoding of [e]
      conforms to [c]), i.e. the single-witness [ASoundP]
      ([econf_asoundp]).  [econf_split]: it implies [EPol] (the
      [Preserve] part, = [IPAuth.ISub] by [IPBridge.epol_sound]) and
      [ASound (auth P)] separately; [econf_split_unamb]: for an
      unambiguous decoder the converse holds; [econf_not_split]: for the
      ambiguous decoder [IPBridge.Damb] it fails (one decoding agrees on
      the kept fields, another authorises the change).  [econf_exact]:
      for an interpretable unambiguous decoder [EConf] is the exact
      form [AExact (Conforms P)]; [econf_not_exact]: [Damb] separates
      them, as [IPBridge.epol_not_exact] separates [EPol] from [IEq].
    - [econf_chain]: the chain of SD168 ([SDChainInt.chain_spec]) is an
      instance. *)
From Stdlib Require Import List Bool Setoid.
From FvHttp Require Import Bytes Spec SDSemPolicy SDAudit SDConsolidate SDChainInt.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPFamily IPBridge IPAuth IPAuthComp.
Import ListNotations.

(** ** Singletons *)
Theorem asound_sreq (A : Auth request) a c : ASound A sreq sreq a c <-> A a c.
Proof.
  unfold ASound, sreq, sself, fsem. split; [intros H; destruct (H c eq_refl) as (i & -> & K); exact K|].
  intros H j ->. exists a. auto.
Qed.

Theorem acomplete_sreq (A : Auth request) a c : AComplete A sreq sreq a c <-> A a c.
Proof.
  unfold AComplete, sreq, sself, fsem. split; [intros H; destruct (H a eq_refl) as (j & -> & K); exact K|].
  intros H i ->. exists c. auto.
Qed.

Theorem aexact_sreq (A : Auth request) a c : AExact A sreq sreq a c <-> A a c.
Proof. unfold AExact. rewrite asound_sreq, acomplete_sreq. tauto. Qed.

Lemma ieq_single {M1 M2 I} (O : Observer I) (S1 : Sem M1 I) (S2 : Sem M2 I) x y :
  IEq S1 S2 (obs_meets [O]) x y <-> IEq S1 S2 O x y.
Proof.
  split; apply ieq_finer; intros i j E; apply meets_single, E.
Qed.

(** ** [Conforms] *)
Theorem conforms_apres (P : HopSpec) a c :
  Conforms P a c <-> APres [obs_preserve (keep P)] (auth P) sreq sreq a c.
Proof. unfold APres, Conforms. rewrite ieq_single, <- preserve_ieq, asound_sreq. reflexivity. Qed.

Theorem conforms_ieq_aexact (P : HopSpec) a c :
  Conforms P a c <-> IEq sreq sreq (obs_preserve (keep P)) a c /\ AExact (auth P) sreq sreq a c.
Proof. unfold Conforms. rewrite <- preserve_ieq, aexact_sreq. reflexivity. Qed.

Theorem conforms_asoundp (P : HopSpec) a c :
  Conforms P a c <-> ASoundP [obs_preserve (keep P)] (auth P) sreq sreq a c.
Proof.
  unfold ASoundP. rewrite asound_sreq, meets_single. unfold Conforms. cbn. tauto.
Qed.

Theorem conforms_fixed (P : HopSpec) :
  AFixes (obs_preserve (keep P)) (auth P) -> forall a c, Conforms P a c <-> auth P a c.
Proof. intros F a c. split; [intros [_ A]; exact A|intros A; split; [exact (F a c A)|exact A]]. Qed.

Theorem tconforms_iff (P : HopSpec) (T : Trans request request) :
  (forall a c, T a c -> Conforms P a c) <-> TAPres [obs_preserve (keep P)] (auth P) sreq sreq T.
Proof. unfold TAPres. split; intros H a c Tac; apply conforms_apres; apply H, Tac. Qed.

(** ** [seq] *)
Theorem conforms_seq_iff (P Q : HopSpec) a c :
  Conforms (seq P Q) a c <->
  IEq sreq sreq (obs_preserve (fun nm => keep P nm && keep Q nm)) a c /\ ASound (rcomp (auth P) (auth Q)) sreq sreq a c.
Proof. unfold Conforms. rewrite <- preserve_ieq, asound_sreq. reflexivity. Qed.

Theorem conforms_seq_ip (P Q : HopSpec) a b c : Conforms P a b -> Conforms Q b c -> Conforms (seq P Q) a c.
Proof.
  intros [P1 A1] [P2 A2]. apply conforms_seq_iff. split.
  - apply preserve_ieq, (preserve_meet _ _ a b c P1 P2).
  - apply (asound_comp (auth P) (auth Q) sreq sreq sreq a b c); apply asound_sreq; assumption.
Qed.

Definition hp_post : HopSpec := {| keep := fun _ => false; auth := fun _ b => b = r_post |}.
Definition hp_get : HopSpec := {| keep := fun _ => false; auth := fun _ c => c = r_get |}.

Theorem seq_not_chain :
  Conforms (seq hp_post hp_get) r_get r_get /\ ~ exists b, Conforms hp_post r_get b /\ Conforms hp_get b r_get.
Proof.
  split.
  - split; [apply preserve_refl|]. exists r_post. cbn. auto.
  - intros (b & [Pr Ab] & _). cbn in Ab. subst b. exact (post_not_get _ (preserve_sym _ _ _ Pr)).
Qed.

(** ** [EConf]: a nondeterministic decoder *)
Section EConfIP.
  Context {E : Type} (Dec : E -> request -> Prop) (P : HopSpec).

  Theorem econf_asound e c : EConf Dec P e c <-> ASound (Conforms P) Dec sreq e c.
  Proof.
    unfold EConf, ASound, sreq, sself, fsem. split.
    - intros (rin & D & C) j ->. exists rin. auto.
    - intros H. destruct (H c eq_refl) as (rin & D & C). exists rin. auto.
  Qed.

  Theorem econf_asoundp e c : EConf Dec P e c <-> ASoundP [obs_preserve (keep P)] (auth P) Dec sreq e c.
  Proof.
    rewrite econf_asound. unfold ASoundP. split; apply asound_mono; intros i j; rewrite meets_single; cbn;
      unfold Conforms; tauto.
  Qed.

  Theorem econf_split e c : EConf Dec P e c -> EPol Dec (keep P) e c /\ ASound (auth P) Dec sreq e c.
  Proof.
    intros H. split; [exact (econf_epol Dec P e c H)|].
    apply (asound_mono (Conforms P)); [intros i j [_ A]; exact A|apply econf_asound, H].
  Qed.

  Theorem econf_split_unamb e c :
    Unambiguous Dec e -> (EConf Dec P e c <-> EPol Dec (keep P) e c /\ ASound (auth P) Dec sreq e c).
  Proof.
    intros U. split; [apply econf_split|]. intros [Ep As]. apply econf_asoundp.
    apply apres_asoundp; [exact U| |exact As].
    apply (isub_finer (obs_preserve (keep P))); [intros i j Pr; apply meets_single, Pr|]. apply epol_sound, Ep.
  Qed.

  Theorem econf_exact e c :
    Interpretable Dec e -> Unambiguous Dec e -> (EConf Dec P e c <-> AExact (Conforms P) Dec sreq e c).
  Proof.
    intros (r0 & D0) U. rewrite econf_asound. split; [|intros [S _]; exact S].
    intros S. split; [exact S|]. intros r Dr. destruct (S c eq_refl) as (r' & Dr' & C).
    exists c. split; [reflexivity|]. rewrite (U r r' Dr Dr'). exact C.
  Qed.
End EConfIP.

Definition hp_from_post (k : bytes -> bool) : HopSpec := {| keep := k; auth := fun rin _ => rin = r_post |}.
Definition hp_any (k : bytes -> bool) : HopSpec := {| keep := k; auth := fun _ _ => True |}.

Theorem econf_not_split k :
  EPol Damb k tt r_get /\ ASound (auth (hp_from_post k)) Damb sreq tt r_get /\ ~ EConf Damb (hp_from_post k) tt r_get.
Proof.
  split; [exists r_get; split; [left; reflexivity|apply preserve_refl]|]. split.
  - apply (asound_mono (fun rin (_ : request) => rin = r_post)); [auto|]. intros j _. exists r_post. split; [right; reflexivity|reflexivity].
  - intros (rin & _ & Pr & A). cbn in A. subst rin. exact (post_not_get k Pr).
Qed.

Theorem econf_not_exact k : EConf Damb (hp_any k) tt r_get /\ ~ AExact (Conforms (hp_any k)) Damb sreq tt r_get.
Proof.
  split; [exists r_get; split; [left; reflexivity|split; [apply preserve_refl|exact Logic.I]]|].
  intros [_ C]. destruct (C r_post (or_intror eq_refl)) as (j & Ej & Pr & _).
  unfold sreq, sself, fsem in Ej. subst j. exact (post_not_get k Pr).
Qed.

Theorem econf_chain {E} (Dec : E -> request -> Prop) hostv P2 P3 e c :
  EConf Dec (chain_spec hostv P2 P3) e c <-> ASound (Conforms (chain_spec hostv P2 P3)) Dec sreq e c.
Proof. apply econf_asound. Qed.
