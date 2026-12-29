(** * SD-2.0-III: in the new executions too, what is wrong stays wrong

    - [serve_prefix], [serve_stays]: an execution without the core has no
      continuation with it, if a message that names a response is begun
      after that response was read. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Section Stay.
Context {B U : Type}.
Variables (parse : nat -> list B -> option (bool * nat)) (u0 : U) (ustep : U -> turn -> U -> Prop).
(** Here the way up keeps to the older account of histories. *)
Hypothesis Ureal : forall u h, URun u0 ustep u h -> Real h.
Hypothesis Uquiet : forall u h, URun u0 ustep u h -> Forall quiet (deeds h) /\ convs h = [].
Local Abbreviation Exec := (Exec parse u0 ustep).
Local Abbreviation ev := (@ev B).
Lemma real_laid u h : URun u0 ustep u h -> Happened h.
Proof. intros R. destruct (Ureal _ _ R) as (s & A). exists s. exact (actual_laid _ _ A). Qed.
Lemma exec_before t t' : forall u', Exec (t ++ t') u' -> exists u, Exec t u.
Proof.
  induction t' as [|e t' IH] using rev_ind; intros u' X; [rewrite app_nil_r in X; eauto|]. rewrite app_assoc in X. inversion X as [E|t1 u x u1 X1 St E|t1 u c X1 E|t1 u i o bs vs X1 N H V E|t1 u f n X1 P E]; [now destruct (t ++ t')|..]; apply app_inj_tail in E as [-> _]; exact (IH _ X1).
Qed.
Definition bare (t : list ev) : tale := flat_map (fun e => match e with EUp x => [Do x] | ECommit s => [Sub s] | _ => [] end) t.
Lemma bare_base t : base (bare t) = ups t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold bare, ups in *. cbn [flat_map]. rewrite base_app, IH. now destruct e. Qed.
Lemma bare_opens t s : In (Sub s) (bare t) <-> In (ECommit s) t.
Proof. unfold bare. rewrite in_flat_map. split; [intros (e & I & J); destruct e; cbn in J; repeat destruct J as [J|J]; try discriminate J; try contradiction; now injection J as <-|intros I; exists (ECommit s); split; [exact I|now left]]. Qed.
(** A message that names a response is begun after that response was read. *)
Definition In_time (t : list ev) : Prop := Timely (bare t).
Lemma made_read t u : Exec t u -> forall i o bs vs v, In (EPut i o bs vs) t -> In v vs -> SourceF (ups t) v.
Proof.
  assert (G : forall h h' v, SourceF h v -> SourceF (h ++ h') v).
  { intros h h' v. unfold SourceF. destruct (cv_key v) as [c k]. intros (y & q & N & R & Z). exists y, q. rewrite wire_app. split; [unfold reads_in; rewrite flat_map_app; now apply nth_old|]. split; [now apply request_stays|exact Z]. }
  induction 1 as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f n X IH P]; intros i1 o1 b1 v1 v I J; [destruct I|..]; rewrite ups_app; (apply in_app_or in I as [I|[I|[]]]; [apply G; exact (IH _ _ _ _ _ I J)|]); try discriminate I. injection I as -> -> -> ->. apply G. exact (proj2 (V _ J)).
Qed.
Theorem serve_prefix t t' u' : Exec (t ++ t') u' -> In_time t -> Core2F (tale_of (t ++ t')) -> Core2F (tale_of t).
Proof.
  intros X' T C. destruct (exec_before _ _ _ X') as (u & X). destruct (Ureal _ _ (exec_up _ _ _ _ _ X')) as (s' & A'). pose proof A' as A1. rewrite ups_app in A1. destruct (actual_prefix _ _ _ A1) as (s & A & P). destruct (play_grows _ _ _ _ P) as ((z & Z) & _).
  apply (serve_core parse _ _ real_laid Uquiet _ _ _ X' (actual_laid _ _ A')) in C as ([U1 U2 U3 U4] & Pu & Ma & Na & Lv). apply (serve_core parse _ _ real_laid Uquiet _ _ _ X (actual_laid _ _ A)).
  pose proof (actual_account _ _ A) as Q. pose proof (actual_account _ _ A1) as Q'. rewrite ups_app in U2, U3, U4.
  assert (Own : forall c k y q, nth_error (reads_in (wire c (ups t))) k = Some y -> request_at (wire c (ups t)) (rd_owner y) q -> forall i, nth_error (sent_ids c (st_log s')) (rd_owner y) = Some i -> nth_error (sent_ids c (st_log s)) (rd_owner y) = Some i).
  { intros c k y q N R i E. assert (L : rd_owner y < len (sent_ids c (st_log s))). { rewrite (ids_begun _ _ _ A). unfold request_at in R. rewrite nth_error_map in R. apply nth_error_Some. intros K. rewrite K in R. discriminate R. }
    rewrite Z in E. unfold sent_ids in *. rewrite flat_map_app, nth_error_app1 in E by exact L. exact E. }
  split; [constructor|split; [|split; [|split]]].
  - destruct (boundary_prefix _ _ _ A1 (ex_intro _ s' (conj Q' U1))) as (s1 & E1 & B1). rewrite Q in E1. now injection E1 as <-.
  - destruct (hop_right_prefix _ _ _ A1 (ex_intro _ s' (conj Q' U2))) as (s1 & E1 & B1). rewrite Q in E1. now injection E1 as <-.
  - intros c K. apply (U3 c). rewrite wire_app. now apply bad_switch_stays.
  - exact (grounded_prefix _ _ U4).
  - intros i c x bs vs I p a Lp E. apply (Pu i c x bs vs (in_or_app _ _ _ (or_introl I)) p a Lp). destruct (back_grows _ _ _ (play_free _ _ _ _ P) c) as (w & ->). now apply nth_old.
  - intros i o bs vs v I J. destruct (Ma i o bs vs v (in_or_app _ _ _ (or_introl I)) J) as (y & N & O). pose proof (made_read _ _ X _ _ _ _ _ I J) as Sf. unfold SourceF in Sf. destruct (cv_key v) as [c k]. cbn [fst snd] in *. destruct Sf as (y1 & q & N1 & R1 & _).
    rewrite ups_app, wire_app in N. unfold reads_in in N. rewrite flat_map_app in N. pose proof (nth_old _ (flat_map ev_reads (wire c (ups t'))) _ _ N1) as N2. unfold reads_in in N2. rewrite N2 in N. injection N as ->. exists y. split; [exact N1|]. exact (Own _ _ _ _ N1 R1 _ O).
  - assert (Sr : Sourced (bare (t ++ t'))). { exists s'. rewrite bare_base. split; [now rewrite ups_app|]. intros i l c k I. apply bare_opens in I. exact (Na _ _ _ _ I). }
    assert (Eb : bare (t ++ t') = bare t ++ bare t') by apply flat_map_app. rewrite Eb in Sr. apply (sourced_prefix) in Sr; [|rewrite <- Eb, bare_base; now exists s'|exact T]. destruct Sr as (s1 & E1 & Sr). rewrite bare_base in *. rewrite Q in E1. injection E1 as <-. intros i l c k I. apply Sr. now apply bare_opens.
  - rewrite tale_app in Lv. exact (living_prefix _ _ Lv).
Qed.
Corollary serve_stays t t' u' : Exec (t ++ t') u' -> In_time t -> ~ Core2F (tale_of t) -> ~ Core2F (tale_of (t ++ t')).
Proof. intros X T N C. exact (N (serve_prefix _ _ _ X T C)). Qed.
End Stay.
