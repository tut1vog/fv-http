(** * DELTA-F10, DELTA-O11: the octets from the client: taken, or dropped

    nginx at the server side of a connection has taken the octets [s_got] into
    the buffers of its requests.  Behind these it may read more and not look at
    them: in the lingering close ([NgxSide.NLost]), and behind a refusal
    ([NgxRefuse.WDrain]).  Both leave [Lost a b].  As in
    [NgxProxyOctets.OctetDropped] on the other side of the proxy, these octets
    left the kernel and were read as no message.  Places count from 0.

    For every run, with refusals:
    - [side_class]: an octet that nginx read from the connection was taken or
      dropped, and not both: the dropped ones are all behind the taken ones;
    - [dropped_last]: once one octet is dropped, nothing is taken any more; so
      no request begins behind it.  This is where it differs from
      [NgxProxy.PLeave], behind which the connection goes on;
    - [side_dropped_stays].

    Not said: which octets that were taken belong to a request that was read
    whole; see [NgxFacts], and [NgxEnds].  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition SideTaken (s : st) (a : Z) : Prop := 0 <= a < Z.of_nat (length (s_got s)).
Definition SideDropped (s : st) (a : Z) : Prop := exists x y, In (Lost x y) (s_octs s) /\ x <= a < y.
Definition Shutting (s : st) : Prop := k_ling (s_ctl s) = true \/ Closing s.
Record Behind (s : st) : Prop := mkBehind {
  be_all : forall a, SideDropped s a <-> Z.of_nat (length (s_got s)) <= a < read_to s;
  be_pos : 0 <= lost (s_octs s);
  be_shut : forall a, SideDropped s a -> Shutting s }.

Lemma lost_app F G : lost (F ++ G) = lost F + lost G.
Proof. induction F as [|[] F IH]; cbn [app lost fold_right]; unfold lost in *; lia. Qed.
Definition quiet_ev (e : oct_ev) : Prop := match e with Lost _ _ => False | _ => True end.
Lemma quiet_lost F : Forall quiet_ev F -> lost F = 0.
Proof. induction 1 as [|e F Q _ IH]; [reflexivity|]. destruct e; try contradiction Q; exact IH. Qed.
Lemma quiet_in F G x y : Forall quiet_ev G -> In (Lost x y) (F ++ G) -> In (Lost x y) F.
Proof. intros Q I. apply in_app_or in I as [I|I]; [exact I|]. rewrite Forall_forall in Q. destruct (Q _ I). Qed.
Lemma quiet_came a b : Forall quiet_ev (came a b). Proof. unfold came. destruct (a <? b); repeat constructor. Qed.
Lemma quiet_took n h a b : Forall quiet_ev (took n h a b). Proof. unfold took. destruct (a <? b); repeat constructor. Qed.

Section RUN.
Variables (cd : code) (base : st -> st -> Prop).
Hypothesis Base : forall s s', base s s' -> side cd s s' \/ exists h b u, answer h b u s s'.
Local Abbreviation Wide := (wide cd base).
Local Abbreviation Run := (wide_run cd base).

(** A step either drops octets, or tells of none. *)
Lemma wide_octs s s' : Wide s s' -> (exists G, s_octs s' = s_octs s ++ G /\ Forall quiet_ev G) \/
  (exists a b, a < b /\ a = read_to s /\ s_octs s' = s_octs s ++ [Lost a b] /\ s_got s' = s_got s /\ Shutting s /\ Shutting s').
Proof.
  intros [B|L|a b C _ _ Lt Ea ->]; [destruct (Base _ _ B) as [S|(h & b & u & A)]| |].
  - destruct S; cbn [s_octs s_got]; try (left; eexists; split; [first [reflexivity|symmetry; apply app_nil_r]|]; repeat constructor; try (apply Forall_app; split); auto using quiet_came, quiet_took; fail).
    right. exists a, b. split; [assumption|]. split; [assumption|]. split; [reflexivity|]. split; [reflexivity|]. split; left; assumption.
  - left. exists []. destruct A. subst a. split; [symmetry; apply app_nil_r|constructor].
  - left. exists []. destruct L; (split; [symmetry; apply app_nil_r|constructor]).
  - right. exists a, b. split; [exact Lt|]. split; [exact Ea|]. split; [reflexivity|]. split; [reflexivity|]. split; right; exact C.
Qed.
(** Once the end is near nothing is taken. *)
Lemma shutting_stays s s' : Wide s s' -> Shutting s -> Shutting s' /\ s_got s' = s_got s.
Proof.
  intros W [K|C]; [|destruct (closing_stays _ _ Base _ _ W C) as (C' & F); split; [right; exact C'|exact (fr_got _ _ F)]].
  destruct W as [B|L|a b C _ _ Lt Ea ->]; [destruct (Base _ _ B) as [S|(h & b & u & A)]| |].
  - destruct S; cbn [s_ctl s_got] in *; subst; try discriminate K; try (match goal with H : at_work _ |- _ => destruct H as ((_ & Q) & _); congruence end); try congruence;
      (split; [left; cbn; first [exact K|reflexivity|idtac]|reflexivity]).
    all: try (destruct h; exact K). all: try (unfold final; destruct (k_cnt k =? 1)%nat; exact K).
  - destruct A. split; [left; exact K|reflexivity].
  - exfalso. destruct L; discriminate K.
  - split; [left; exact K|reflexivity].
Qed.
Lemma taken_more s s' : Wide s s' -> More (s_got s) (s_got s').
Proof. intros W. exact (on_got _ _ (wide_onward _ _ Base _ _ W)). Qed.

Theorem behind s : Run s -> Behind s.
Proof.
  induction 1 as [|s s' _ [A P Sh] W].
  - split; [intros a; split; [intros (x & y & [] & _)|unfold read_to; cbn; lia]|cbn; lia|intros a (x & y & [] & _)].
  - destruct (wide_octs _ _ W) as [(G & E & Q)|(a & b & Lt & Ea & E & Eg & S1 & S2)].
    + assert (D : forall a, SideDropped s' a <-> SideDropped s a).
      { intros a. unfold SideDropped. rewrite E. split; intros (x & y & I & L); exists x, y; (split; [|exact L]); [exact (quiet_in _ _ _ _ Q I)|apply in_or_app; auto]. }
      assert (El : lost (s_octs s') = lost (s_octs s)) by (rewrite E, lost_app, (quiet_lost _ Q); lia).
      split; [|rewrite El; exact P|intros a I; apply D in I; exact (proj1 (shutting_stays _ _ W (Sh _ I)))]. intros a. rewrite D, A. unfold read_to in *. rewrite El.
      destruct (Z.eq_dec (lost (s_octs s)) 0) as [N|N]; [rewrite N; lia|].
      assert (I : SideDropped s (Z.of_nat (length (s_got s)))) by (apply A; lia). destruct (shutting_stays _ _ W (Sh _ I)) as (_ & ->). reflexivity.
    + assert (El : lost (s_octs s') = lost (s_octs s) + (b - a)) by (rewrite E, lost_app; cbn; lia).
      split; [|rewrite El; lia|intros _ _; exact S2]. intros c. unfold read_to in *. rewrite El, Eg. split.
      * intros (x & y & I & L). rewrite E in I. apply in_app_or in I as [I|[[= <- <-]|[]]]; [pose proof (proj1 (A c) ltac:(exists x, y; auto)); lia|lia].
      * intros L. unfold SideDropped. rewrite E. destruct (Z.lt_ge_cases c a) as [H|H]; [destruct (proj2 (A c) ltac:(lia)) as (x & y & I & L'); exists x, y; split; [apply in_or_app; auto|exact L']|].
        exists a, b. split; [apply in_or_app; right; left; reflexivity|lia].
Qed.
Theorem side_class s a : Run s -> 0 <= a < read_to s -> (SideTaken s a /\ ~ SideDropped s a) \/ (~ SideTaken s a /\ SideDropped s a).
Proof. intros R L. destruct (behind _ R) as [A _ _]. unfold SideTaken. destruct (Z.lt_ge_cases a (Z.of_nat (length (s_got s)))) as [H|H]; [left|right]; rewrite A; lia. Qed.
Theorem dropped_last s s' a : Run s -> Wide s s' -> SideDropped s a -> s_got s' = s_got s.
Proof. intros R W D. exact (proj2 (shutting_stays _ _ W (be_shut _ (behind _ R) _ D))). Qed.
Theorem side_dropped_stays s s' a : Wide s s' -> SideDropped s a -> SideDropped s' a.
Proof. intros W (x & y & I & L). exists x, y. split; [|exact L]. destruct (on_octs _ _ (wide_onward _ _ Base _ _ W)) as (z & ->). apply in_or_app. auto. Qed.
End RUN.
