(** Configured control stream per peer. Until its settings arrive
    no eventual peer value is required. Local decoder limits are fixed. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Transport
 HFHpackWire HFXH3Free HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
 HFXConform HFXBudget HFXBudgetEx HFH3SessionEarly.
Import ListNotations.
Definition writes w t c b := exists p q o, Out p q c b w t o.
Definition now w sid old blocked d e t :=
  (exists p q i, In_ p q d e w t i) /\
  (Unsettled w t -> writes w t old blocked) /\
  (forall pairs, on_control (heard w sid t) pairs ->
    exists c b, AdoptsBoth w sid t c b /\ writes w t c b).
Definition during w sid old blocked d e t :=
  forall a u, t = a ++ u -> now w sid old blocked d e a.
Theorem earlier w sid m n d e t u :
  during w sid m n d e (t ++ u) -> during w sid m n d e t.
Proof. intros P a b ->. apply (P a (b ++ u)). now rewrite app_assoc. Qed.
Theorem budget_prefix w sid c b d e t :
  H3Budgeted w t c b d e -> AdoptsBoth w sid t c b -> during w sid 0 0 d e t.
Proof.
  intros ((p & q & o & O) & (r & s & i & I) & _ & _ & _ & _ & Early)
    (ps & ext & view & (x & y & X & Y) & Rest) a u ->.
  split.
  - destruct (in_prefix _ _ _ _ _ _ _ _ I) as (j & J). eauto.
  - split; [apply (Early a u eq_refl)|]. intros pairs (x' & y' & A & B).
    assert (T : on_control (heard w sid (a ++ u)) pairs).
    { rewrite heard_app. apply on_control_app. exists x',y'. auto. }
    destruct T as (_ & z & _ & Z). rewrite Y in Z. injection Z as _ <-.
    exists c,b. split.
    + exists ps,ext,view. split; [now exists x',y'|exact Rest].
    + destruct (out_prefix _ _ _ _ _ _ _ _ O) as (j & J). unfold writes. eauto.
Qed.
Definition finish w sid d e t :=
  Final w t /\ OneControl w t /\ (exists id, AnnouncesBoth w id t d e) /\
  exists pairs, on_control (heard w sid t) pairs.
Theorem restore w sid d e t :
  during w sid 0 0 d e t -> finish w sid d e t ->
  exists c b, H3Budgeted w t c b d e.
Proof.
  intros D (F & One & Ann & ps & T).
  destruct (D t [] (eq_sym (app_nil_r _))) as (I & _ & K).
  destruct (K ps T) as (c & b & A & O). exists c,b.
  split; [exact O|]. split; [exact I|]. split; [exact F|]. split; [exact One|].
  split; [exact Ann|]. split; [eauto|]. intros a u E. exact (proj1 (proj2 (D a u E))).
Qed.
Definition live t := during AtClient 11 0 0 0 0 t /\ during AtServer 10 0 0 64 1 t.
Theorem stages n : live (firstn n good_t).
Proof.
  split; eapply earlier with (u:=skipn n good_t); rewrite firstn_skipn.
  - exact (budget_prefix _ _ _ _ _ _ _ good_client_budgeted good_client_adopts).
  - exact (budget_prefix _ _ _ _ _ _ _ good_server_budgeted good_server_adopts).
Qed.
Theorem frontiers :
  Unsettled AtClient (firstn 4 good_t) /\ Unsettled AtServer (firstn 4 good_t) /\
  Unsettled AtClient (firstn 7 good_t) /\ AdoptsBoth AtServer 10 (firstn 7 good_t) 0 0 /\
  AdoptsBoth AtClient 11 (firstn 10 good_t) 64 1 /\
  Consistent3 AtClient good_t /\ Consistent3 AtServer good_t.
Proof.
  do 3 (split; [intros id ps (x & y & X & Y);discriminate|]).
  split; [ado (@nil (nat * nat))|]. split; [ado good_pairs|].
  destruct good_run as (s & R).
  exact (budgeted_both _ _ _ _ _ _ _ _ _ _ _ R good_client_budgeted good_server_budgeted).
Qed.

From FvHttp Require Import HFH3ControlSettings HFH3Resumption HFH3BaseResume HYRetry.
Theorem remembered :
  base_ok (view_of good_pairs) (view_of good_pairs) good_pairs /\
  during AtClient 11 64 1 0 0 late_t /\ during AtServer 10 0 0 64 1 late_t /\
  ~ during AtClient 11 0 0 0 0 late_t.
Proof.
  split.
  - assert (A : installed (fun _ => False) (view_of good_pairs) good_pairs)
      by (apply applied;ids).
    split; [exact A|]. split; [split; [intros x H; exact H|apply (current_values _ _ _ A)]|].
    intros _. reflexivity.
  - split.
    + intros a u E. destruct late_plays as ([o O] & [ii I] & _). rewrite E in O,I.
      destruct (out_prefix _ _ _ _ _ _ _ _ O) as [j J].
      destruct (in_prefix _ _ _ _ _ _ _ _ I) as [k K]. split; [eauto|].
      split; [intros;unfold writes;eauto|].
      intros ps P. exists 64,1. split; [|unfold writes;eauto].
      assert (Q : on_control (heard AtClient 11 late_t) ps).
      { rewrite E,heard_app. apply on_control_app. exact P. }
      destruct Q as (x & y & _ & Y).
      change (Some (good_frame,UFrame (FSettings good_pairs)) = Some (y,UFrame (FSettings ps))) in Y.
      injection Y as _ <-. exists good_pairs,(fun _ => False),(view_of good_pairs).
      split; [exact P|]. split; [apply applied;clear x;ids|auto].
    + split; [exact (budget_prefix _ _ _ _ _ _ _ late_server_budgeted late_server_adopts)|].
      intros P. apply late_client_not_early. intros a u E. exact (proj1 (proj2 (P a u E))).
Qed.

Definition quit := firstn 4 good_t ++ [XLeave AtClient;XLeave AtServer].
Theorem abort : exists s, XRun quit s /\ x_live s AtClient = false /\ x_live s AtServer = false /\
  Unsettled AtClient quit /\ Unsettled AtServer quit /\ ~finish AtClient 11 0 0 quit.
Proof.
  eexists. split; [apply xgo_ok;vm_compute;reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. do 2 (split; [intros id ps (x & y & X & _);discriminate|]).
  intros (_ & _ & _ & ps & x & y & X & _). discriminate.
Qed.
Theorem restarted :
  next a3 fresh /\ restart True (next a3 fresh) False (live good_t) [HFH3SessionEarly.ZeroRTT] /\
  ~ restart True (next a3 a3) False (live good_t) [HFH3SessionEarly.ZeroRTT].
Proof.
  assert (N : next a3 fresh) by (unfold next;cbn;lia).
  split; [exact N|]. split.
  - intros _ _. split; [exact N|]. right. split.
    + exact (budget_prefix _ _ _ _ _ _ _ good_client_budgeted good_client_adopts).
    + exact (budget_prefix _ _ _ _ _ _ _ good_server_budgeted good_server_adopts).
  - intros H. destruct (H I (or_introl eq_refl)) as ((_ & S & _) & _). discriminate.
Qed.

Lemma pending w sid d e t :
  Unsettled w t -> writes w t 0 0 -> (exists p q i, In_ p q d e w t i) ->
  during w sid 0 0 d e t.
Proof.
  intros N (p & q & o & O) (r & s & i & I) a u ->.
  destruct (out_prefix _ _ _ _ _ _ _ _ O) as [o' O'].
  destruct (in_prefix _ _ _ _ _ _ _ _ I) as [i' I'].
  split; [eauto|]. split; [intros;unfold writes;eauto|].
  intros ps C. exfalso. apply (N sid ps). rewrite heard_app. now apply on_control_app.
Qed.
From FvHttp Require Import HFXH3JointEx.
Theorem abort_live : live quit.
Proof.
  destruct abort as (_ & _ & _ & _ & A & B & _).
  split; apply pending; try assumption;
    let l := eval vm_compute in quit in change quit with (snocs [] l);
      unfold writes; cbv beta iota zeta delta [snocs];
      exists unlimited, unlimited; eexists; first [fow | fir].
Qed.
