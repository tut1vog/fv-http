(** * FS-V-D, FS95 for the nine pairs of versions

    [FSGrammar] through an intermediary.  Only HTTP/1.1 asks the grammar of
    HTTP where a response ends: over HTTP/2 and HTTP/3 the frames say it.

    - [lean_side], [lean_of]: the sides with [FSGrammar.bare] for
      HTTP/1.1;
    - [Final_bare]: a desync by what was done on some connection, or an
      answer taken from the wrong response, or too early;
    - [final_ends]: with the standard rules SD 2.2 has a desync if and only
      if there is a [Final_bare], or on some HTTP/1.1 connection a response
      was given up where the client ended it ([Given_of]);
    - [final_off]: where no HTTP/1.1 client ended a response at the shut
      ([Close_of]), the three states are those of what was done.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFConn HFServerConn HFClientConn QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks FSEnd FSCandSide FSCandState FSJoin FSJoinState FSH3Side FSFinal FSFinalNine FSPledge FSPledgeNine FSGrammar.
From FvHttp Require TRMade1 TRHop.
Import ListNotations.
Set Default Goal Selector "!".

Definition lean_side (t : list TRMade1.rev1) : side bool unit := Side _ _ (fun _ => False) (bare (TRMade1.conn t)) (fun _ => TRMade1.Takes t) (TRMade1.Made_for t) (TRMade1.Made_none t) TRMade1.none3 TRMade1.none2.
Lemma lean_like t : Like (free_side t) (lean_side t).
Proof.
  constructor; try (intros; reflexivity). intros q j. cbn [free_side lean_side s_deeds]. rewrite <- put_same. split; intros H; [now apply put_rest in H|now apply P_bare].
Qed.

Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Local Abbreviation E := (engine_of r cc sc).
Definition lean_of (v : version) : list (g_ev (E v)) -> side (g_L (E v)) (g_X (E v)) := match v with Http1 => lean_side | Http2 => g_side engine2 | Http3 => side3o end.
Definition Bare_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => Bare | Http2 => fun t => Desync_on (g_side engine2 t) | Http3 => fun t => Desync_on (side3o t) end.
Definition Given_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => Given_up TRHop.Framed by_request (TRMade1.conn t) | _ => fun _ => False end.
Definition Close_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => At_close (TRMade1.conn t) | _ => fun _ => False end.
(** What is open, by the events alone. *)
Definition Ended_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => exists g, Ended_here (TRMade1.conn t) g | Http2 => fun t => Open_end (TRSides.side2 t) | Http3 => fun t => Open_end (TRSides.side3 t) end.
Lemma lean_like_of v t : Like (sideF_of r cc sc v t) (lean_of v t).
Proof.
  destruct v; [|apply like_refl|apply like_refl]. pose proof (like0_of r cc sc Http1 t) as K. pose proof (lean_like t) as K'.
  constructor; intros; [rewrite (lk_asked _ _ K); exact (lk_asked _ _ K' _ _)|rewrite (lk_takes _ _ K); exact (lk_takes _ _ K' _ _ _)|rewrite (lk_for _ _ K); exact (lk_for _ _ K' _ _ _)|rewrite (lk_none _ _ K); exact (lk_none _ _ K' _ _)].
Qed.
Lemma given_close_of v t : Given_of v t -> Close_of v t.
Proof. destruct v; [apply given_close|auto|auto]. Qed.
Lemma open_off_of v t : ~ Close_of v t -> (Unsettled_of v r cc sc t <-> Ended_of v t).
Proof. destruct v; [exact (open_off TRHop.Framed by_request _)|reflexivity|reflexivity]. Qed.
End One.
Lemma ends_of c d v t : g_run (engine_of (std d) c d v) t -> (Desync_on (sideF_of (std d) c d v t) <-> Bare_of (std d) c d v t \/ Given_of (std d) c d v t).
Proof. destruct v; [intros (b & R); exact (bare_exact c d t b R)|cbn; tauto|cbn; tauto]. Qed.

Section Std.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg) (vd vu : version).
Local Abbreviation A := (engine_of (std sd) cd sd vd).
Local Abbreviation B := (engine_of (std su) cu su vu).
Local Abbreviation La := (lawful_of (std sd) cd sd (solid_std sd) vd).
Local Abbreviation Lb := (lawful_of (std su) cu su (solid_std su) vu).
Definition Final_bare (t : list (jev A B)) : Prop :=
  Bare_of (std sd) cd sd vd (dn A B t) \/ (exists c, Bare_of (std su) cu su vu (ups A B c t)) \/ FL_mis A B (lean_of (std sd) cd sd vd) (lean_of (std su) cu su vu) t.
Definition Final_ended (t : list (jev A B)) : Prop := Ended_of (std sd) cd sd vd (dn A B t) \/ exists c, Ended_of (std su) cu su vu (ups A B c t).
Theorem final_ends t : JRun A B t -> Goods A B t ->
  (Final_desync (std sd) (std su) cd sd cu su vd vu t <-> Final_bare t \/ Given_of (std sd) cd sd vd (dn A B t) \/ exists c, Given_of (std su) cu su vu (ups A B c t)).
Proof.
  intros R G. unfold Final_desync, Final_bare.
  rewrite (finalg_by A B _ _ La Lb (lawfulF_of _ cd sd (solid_std sd) vd) (lawfulF_of _ cu su (solid_std su) vu) (wider_of _ cd sd vd) t R G).
  rewrite (like_mis A B _ (lean_of (std sd) cd sd vd) _ (lean_of (std su) cu su vu) (lean_like_of _ cd sd vd) (lean_like_of _ cu su vu) t), (ends_of _ _ vd _ (jrun_dn _ _ La _ R)).
  pose proof (fun c => ends_of _ _ vu _ (jrun_up _ _ Lb _ c R)) as Q. split.
  - intros [[X|X]|[(c & X)|X]]; [tauto|tauto| |tauto]. apply Q in X as [X|X]; eauto 6.
  - intros [[X|[(c & X)|X]]|[X|(c & X)]]; [tauto| |tauto|tauto|]; right; left; exists c; apply Q; auto.
Qed.
Theorem final_off t : JRun A B t -> Goods A B t -> ~ Close_of (std sd) cd sd vd (dn A B t) -> (forall c, ~ Close_of (std su) cu su vu (ups A B c t)) ->
  (Final_viol (std sd) (std su) cd sd cu su vd vu t <-> Final_bare t) /\
  (Final_pending (std sd) (std su) cd sd cu su vd vu t <-> ~ Final_bare t /\ Final_ended t) /\
  (Final_safe (std sd) (std su) cd sd cu su vd vu t <-> ~ Final_bare t /\ ~ Final_ended t).
Proof.
  intros R G Nd Nu. assert (V : Final_viol (std sd) (std su) cd sd cu su vd vu t <-> Final_bare t).
  { unfold Final_viol. rewrite (final_ends t R G). split; [|now left]. intros [X|[X|(c & X)]]; [exact X|destruct (Nd (given_close_of _ _ _ _ _ X))|destruct (Nu c (given_close_of _ _ _ _ _ X))]. }
  assert (O : Final_open (std sd) (std su) cd sd cu su vd vu t <-> Final_ended t).
  { unfold Final_open, Final_ended. rewrite (open_off_of _ _ _ _ _ Nd). split; (intros [X|(c & X)]; [now left|right; exists c; now apply (open_off_of _ _ _ _ _ (Nu c))]). }
  unfold Final_pending, Final_safe. rewrite V, O. tauto.
Qed.
End Std.
