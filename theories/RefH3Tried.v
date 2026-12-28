(** When the controller inside the layer gives up.

    Its reasons are about what it has been told, not about what the peer
    has sent. Here they are carried back: each is a reason on the octets of
    the peer ([RefH3Blame.told_off]), and those that would be this
    program's own doing do not occur. The controller never finds fault with
    a request stream, for the layer has read it before; it never sees an
    encoder stream or a decoder stream; and what it objects to on the
    control stream is there on the peer's control stream too. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Support RefH3Conform RefH3Pair RefH3Whole RefH3Press RefH3Joint RefH3Dynamic
  RefH3Follow RefH3Link RefH3Inlet RefH3Heeds RefH3Lone RefH3Relay RefH3Sends RefH3Encodes RefH3Writes RefH3Clean RefH3Blame.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).

(** ** The control stream *)
(** What this side's reading of the control stream says does not hang on
    the peer's settings. *)
Lemma same_step who p q g m f : (forall st, transition (plain who) (Active p g m) f (Live st) -> exists g' m', st = Active p g' m' /\ transition (plain who) (Active q g m) f (Live (Active q g' m'))) /\
  (forall r, transition (plain who) (Active p g m) f (Fatal r) -> transition (plain who) (Active q g m) f (Fatal r)).
Proof.
  unfold transition. destruct (placement (receiver (plain who)) Control f); [|split; [discriminate|auto]]. destruct f; try (split; [discriminate|auto; fail]).
  - split; [intros st [[C E]|[_ E]]; [injection E as ->; exists g,m; auto|discriminate]|intros r [[_ E]|[C E]]; [discriminate|right; auto]].
  - unfold goaway_update. destruct (HFGoaway.receive _ _ _ _); (split; [intros st E; try discriminate; injection E as ->; eexists _,_; split; reflexivity|intros r E; try discriminate; exact E]).
  - unfold increase. destruct (max_update m id); (split; [intros st E; try discriminate; injection E as ->; eexists _,_; split; reflexivity|intros r E; try discriminate; exact E]).
  - split; [intros st [= ->]; exists g,m; auto|discriminate].
Qed.
Lemma never_first who r g : ~ refused_frame who NeedSettings (put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings) ++ g) r.
Proof.
  destruct (settings_back who g) as [R T]. intros [[E _]|(f & z & E & Tr)]; [congruence|]. rewrite R in E. injection E as <- _. cbn [transition] in T, Tr.
  destruct Tr as [(p & _ & X)|[B _]]; [discriminate|]. destruct T as [(p & C & _)|[_ X]]; [|discriminate]. destruct B as [B|(q & _ & B)]; [|apply B; exact I].
  inversion B as [i v I P|N|]; subst.
  - destruct I as [I|[I|[]]]; injection I as <- <-; cbn in P; intuition discriminate.
  - apply N. repeat constructor; cbn; intuition discriminate.
Qed.
Local Abbreviation hello_frame := (put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings)).
(** Behind the SETTINGS both readings go the same way. *)
Lemma hello_drunk who b ps g st0 : read_one Open b = Next (FSettings ps) g -> enter who NeedSettings (FSettings ps) = Live st0 -> forall st y, drunk who NeedSettings (hello_frame ++ g) st y ->
  (st = NeedSettings /\ y = hello_frame ++ g) \/ exists p q g' m, st = Active p g' m /\ drunk who NeedSettings b (Active q g' m) y.
Proof.
  intros R En. induction 1 as [|st1 y f z st2 _ IH R1 T U]; [now left|]. right. destruct IH as [[-> ->]|(p & q & g' & m & -> & D)].
  - destruct (settings_back who g) as [R2 _]. rewrite R2 in R1. injection R1 as <- <-. destruct (first_is_settings _ _ _ T) as (fs & p & _ & _ & ->).
    pose proof (enter_right who NeedSettings (FSettings ps)) as T0. rewrite En in T0. destruct (first_is_settings _ _ _ T0) as (fs0 & q & _ & _ & ->). exists p,q,None,None. split; [reflexivity|].
    exact (DR_next _ _ _ _ _ _ _ _ (DR_here _ _ _) R T0 (enter_undoubled _ _ _ _ En)).
  - destruct (same_step who p q g' m f) as [S _]. destruct (S _ T) as (g2 & m2 & -> & T2). exists p,q,g2,m2. split; [reflexivity|]. exact (DR_next _ _ _ _ _ _ _ _ D R1 T2 U).
Qed.
Lemma hello_refused who b ps g st0 : read_one Open b = Next (FSettings ps) g -> enter who NeedSettings (FSettings ps) = Live st0 -> forall st y r, drunk who NeedSettings (hello_frame ++ g) st y -> refused_frame who st y r ->
  exists st' y', drunk who NeedSettings b st' y' /\ refused_frame who st' y' r.
Proof.
  intros R En st y r D F. destruct (hello_drunk _ _ _ _ _ R En _ _ D) as [[-> ->]|(p & q & g' & m & -> & D')]; [destruct (never_first _ _ _ F)|]. exists (Active q g' m),y. split; [exact D'|].
  destruct F as [F|(f & z & R1 & T)]; [now left|]. right. exists f,z. split; [exact R1|]. exact (proj2 (same_step who p q g' m f) _ T).
Qed.
(** What the controller hears of a stream has the kind that the stream has,
    and a refusal of a control frame carries over. *)
Lemma greets_typed who X x k r : greets who X x -> RefH3Door.typed x k r -> (k = Control /\ exists b, RefH3Door.typed X Control b /\ forall st y f, drunk who NeedSettings r st y -> refused_frame who st y f -> exists st' y', drunk who NeedSettings b st' y' /\ refused_frame who st' y' f) \/ (k <> Control /\ RefH3Door.typed X k r).
Proof.
  assert (Z : forall w, RefH3Door.typed (vint 0 ++ w) Control w) by (intros w; unfold RefH3Door.typed, read_type; rewrite vint_read by (unfold vlimit; lia); reflexivity).
  intros [|b T|ps b rest st T R En] Ty.
  - assert (D : k = Control \/ k <> Control) by (destruct k; auto; right; discriminate). destruct D as [->|D]; [left; split; [reflexivity|]; exists r; split; [exact Ty|]; eauto|right; auto].
  - destruct (typed_same _ _ _ _ _ Ty (Z b)) as [-> ->]. left. split; [reflexivity|]. exists b. split; [exact T|]. eauto.
  - unfold my_hello in Ty. rewrite <- app_assoc in Ty. destruct (typed_same _ _ _ _ _ Ty (Z _)) as [-> ->]. left. split; [reflexivity|]. exists b. split; [exact T|]. exact (fun st y f => hello_refused _ _ _ _ _ R En st y f).
Qed.
Theorem faulted_carried who seen id X x over b : greets who X x -> faulted who seen id x over b -> faulted who seen id X over b.
Proof.
  intros G. assert (Ct : forall f, (exists rest st y, RefH3Door.typed x Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y f) -> exists rest st y, RefH3Door.typed X Control rest /\ drunk who NeedSettings rest st y /\ refused_frame who st y f).
  { intros f (r & st & y & T & D & R). destruct (greets_typed _ _ _ _ _ G T) as [(_ & b0 & T0 & C)|[N _]]; [|contradiction]. destruct (C _ _ _ D R) as (st' & y' & D' & R'). exists b0,st',y'. auto. }
  assert (Kd : forall k r, RefH3Door.typed x k r -> exists r', RefH3Door.typed X k r') by (intros k r T; destruct (greets_typed _ _ _ _ _ G T) as [(-> & b0 & T0 & _)|[_ T0]]; eauto).
  destruct b as [f]. destruct f; cbn [faulted]; try (apply Ct).
  all: try (intros [O (k & C & [I|(r & T)])]; (split; [exact O|]); exists k; (split; [exact C|]); [now left|right; eauto]; fail).
  - intros (k & r & T & N & R). destruct (Kd _ _ T) as (r' & T'). exists k,r'. auto.
  - intros [(r & T)|H]; [left; eauto|right; now apply Ct].
Qed.
