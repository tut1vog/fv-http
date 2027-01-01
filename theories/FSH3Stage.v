(** * FS-III-A, FS47: the octets come, HTTP reads, the header section is
      decoded, the application has it

    The connection has the first three of these as events of its own
    ([XArrive], [XRead], [XDec] with [Deliver]).  [sev] adds the fourth,
    [SApply i]: the server hands the request on stream [i] to what
    processes it, which it can only do with fields it has decoded.

    - [moments_nest]: in an execution where the server conforms, decoded
      implies read, read implies come, come implies that the stream is
      open.  So [FSH3Local.need], which asks for all that is below, asks
      for no more than its own moment ([need_is]);
    - [applied_decoded]: and processed implies decoded;
    - [srun_m], [mrun_s]: the executions with sources are what is left of
      these when the fourth is dropped, and each of them is one in which
      nothing was ever handed on.

    That no two of the five are one moment is in FSH3Moments. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3End HFXBackH3 HXMade3 FSH3Local FSH3Conf.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** With what processes the request *)
Inductive sev := SOf (e : mev) | SApply (i : nat).
Definition bare (h : list sev) : list mev := flat_map (fun e => match e with SOf e => [e] | SApply _ => [] end) h.
Definition wire (h : list sev) : list cev := under (bare h).
Inductive SRun : list sev -> ist -> Prop :=
| S_here : SRun [] ist0
| S_of h s e s' : SRun h s -> MRun (bare h ++ [e]) s' -> SRun (h ++ [SOf e]) s'
| S_apply h s i : SRun h s -> x_live s AtServer = true -> decoded i (wire h) = true -> SRun (h ++ [SApply i]) s.
Lemma bare_app a b : bare (a ++ b) = bare a ++ bare b. Proof. apply flat_map_app. Qed.
Lemma wire_app a b : wire (a ++ b) = wire a ++ wire b. Proof. unfold wire. now rewrite bare_app, under_app. Qed.
Theorem srun_m h s : SRun h s -> MRun (bare h) s.
Proof. induction 1 as [|h s e s' R IH M|h s i R IH L D]; [constructor| |]; rewrite bare_app; [exact M|cbn; now rewrite app_nil_r]. Qed.
Lemma srun_c h s : SRun h s -> CRun (wire h) s. Proof. intros R. exact (under_run _ _ (srun_m _ _ R)). Qed.
Theorem mrun_s m s : MRun m s -> SRun (map SOf m) s /\ bare (map SOf m) = m.
Proof.
  assert (B : forall l, bare (map SOf l) = l) by (induction l as [|e l IH]; [reflexivity|exact (f_equal (cons e) IH)]). intros M. split; [|apply B].
  induction M as [|t s src M IH L N|t s n e s' M IH S C L|t s e s' M IH S C]; [constructor| | |]; rewrite map_app; (eapply S_of; [exact IH|]); rewrite B; econstructor; eauto.
Qed.
Lemma srun_last h e s' : SRun (h ++ [e]) s' -> exists s, SRun h s /\ match e with SOf e => MRun (bare h ++ [e]) s' | SApply i => s' = s /\ x_live s AtServer = true /\ decoded i (wire h) = true end.
Proof. intros R. inversion R as [E|h0 s e0 s1 R0 M E|h0 s i R0 L D E]; [destruct h; discriminate E| |]; apply app_inj_tail in E as [-> <-]; eauto. Qed.
Lemma srun_front b : forall a s, SRun (a ++ b) s -> exists s0, SRun a s0.
Proof. induction b as [|e b IH] using rev_ind; intros a s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. apply srun_last in R as (s0 & R & _). exact (IH _ _ R). Qed.

(** ** The moments *)
Lemma decoded_app i a b : decoded i (a ++ b) = decoded i a || decoded i b. Proof. apply existsb_app. Qed.
Theorem applied_decoded h s i : SRun h s -> In (SApply i) h -> decoded i (wire h) = true.
Proof.
  intros R. induction R as [|h s e s' R IH M|h s j R IH L D]; intros I; [destruct I| |]; apply in_app_or in I as [I|[I|[]]]; rewrite wire_app, decoded_app; try (now rewrite (IH I)); [discriminate I|]. injection I as ->. now rewrite D.
Qed.
Lemma come_by t s w i : XRun t s -> 0 < x_come s w i -> exists m, In (XArrive w i m) t.
Proof.
  intros R. induction R as [|t s e s' R IH S]; intros L; [cbn in L; lia|]. assert (K : 0 < x_come s w i -> exists m, In (XArrive w i m) (t ++ [e])) by (intros Q; destruct (IH Q) as (m & I); exists m; apply in_or_app; now left).
  inversion S; subst; cbn [x_come] in L; try exact (K L). destruct (lane_cases w w0 i sid) as [[_ [-> ->]]|[Q N]]; [exists m; apply in_or_app; right; now left|]. rewrite at_lane_there in L; [exact (K L)|congruence].
Qed.
Lemma cx_in_xs x c : In (CX x) c <-> In x (xs c).
Proof. split; [intros I; unfold xs; apply in_flat_map; exists (CX x); split; [exact I|now left]|apply cx_in]. Qed.
Theorem read_arrived {ord : bool} v r cfg c s i : CRun c s -> EndConf_ ord v r cfg AtServer (own AtServer c) -> taken_up i c = true -> arrived i c = true.
Proof.
  intros R C T. apply existsb_exists in T as (x & I & _). pose proof (heard_full _ _ _ _ _ C i x I) as N. pose proof (carried _ _ (crun_x _ _ R) AtClient i) as [_ K _ L]. cbn [opposite] in K.
  destruct (come_by _ _ AtClient i (crun_x _ _ R)) as (m & J).
  { apply in_split in I as (a & b & E). rewrite E in K. change (octets (a ++ x :: b)) with (octets (a ++ [x] ++ b)) in K. assert (O1 : octets [x] = fst x) by (cbn; apply app_nil_r). rewrite !octets_app, !length_app, O1 in K. destruct (fst x) as [|y z]; [now destruct N|]. cbn [List.length] in K. lia. }
  apply existsb_exists. exists (CX (XArrive AtClient i m)). split; [now apply cx_in_xs|apply Nat.eqb_refl].
Qed.
Theorem decoded_read {ord : bool} v r cfg c i : EndConf_ ord v r cfg AtServer (own AtServer c) -> decoded i c = true -> taken_up i c = true.
Proof.
  intros C D. destruct (end_parts _ _ _ _ _ C) as (m & b & _ & (p & q & z & I) & _). apply existsb_exists in D as (e & J & Q). destruct e as [[| | |[] op j| | | | |]|w x|w x]; try discriminate Q. destruct op as [| |s fs f| |]; try discriminate Q. apply Nat.eqb_eq in Q as <-.
  apply cx_in_xs, in_split in J as (t1 & t2 & E). rewrite E in I. change (XDec AtServer (Deliver s fs f) j :: t2) with ([XDec AtServer (Deliver s fs f) j] ++ t2) in I. rewrite app_assoc in I. apply in_prefix in I as (z1 & I). apply in_last_deliver in I as (z0 & rest & d' & I & T & _).
  apply take_src_incl in T as [T _]. destruct (ii_src _ _ _ _ _ (in_inv _ _ _ _ _ _ _ I) _ _ T) as (u1 & u2 & txt & blk & D0 & E1 & _). apply existsb_exists. exists (txt, UFrame (FHeaders blk)). split; [|reflexivity].
  apply heard_in. rewrite E, E1. apply in_or_app. left. apply in_or_app. right. now left.
Qed.
Theorem arrived_opened c i : on_request i = true -> arrived i c = true -> opened i c = true.
Proof. intros Q A. apply existsb_exists in A as (e & I & H). apply existsb_exists. exists e. split; [exact I|]. destruct e as [[|[] j m| | | | | | |]|w x|w x]; try discriminate H. apply Nat.eqb_eq in H as ->. unfold on_request in Q. now rewrite Q, Nat.leb_refl. Qed.
Theorem moments_nest {ord : bool} v r cfg c s i : CRun c s -> EndConf_ ord v r cfg AtServer (own AtServer c) -> on_request i = true ->
  (decoded i c = true -> taken_up i c = true) /\ (taken_up i c = true -> arrived i c = true) /\ (arrived i c = true -> opened i c = true).
Proof. intros R C Q. split; [exact (decoded_read _ _ _ _ _ C)|]. split; [exact (read_arrived _ _ _ _ _ _ R C)|exact (arrived_opened _ _ Q)]. Qed.
Definition moment (r : timing) (i : nat) (c : list cev) : bool := match r with StreamG => opened i c | ByteG => arrived i c | ReadG => taken_up i c | DecodeG => decoded i c end.
Theorem need_is {ord : bool} v r0 cfg c s i r : CRun c s -> EndConf_ ord v r0 cfg AtServer (own AtServer c) -> on_request i = true -> opened i c && need r i c = moment r i c.
Proof.
  intros R C Q. destruct (moments_nest _ _ _ _ _ _ R C Q) as (A & B & D). destruct r; cbn [need moment]; destruct (opened i c), (arrived i c), (taken_up i c), (decoded i c); try reflexivity; intuition discriminate.
Qed.
