(** * FS-V-A, FS80 and FS81 for the nine pairs of versions

    [FSPledge] through an intermediary.  Only HTTP/1.1 has pledges:
    HTTP/2 and HTTP/3 mark the end of a message in the frames.

    - [like_mis], [like_sent]: two readings of the sides that are [Like]
      find the same answers drawn from the wrong response, and the same
      requests sent for the same;
    - [side0_of], [Free_desync]: the verdict of [FSFinalNine] with the
      HTTP/1.1 sides read without the pledges; [free_is]: how it is made
      up; it has a core, [free_facts_exact];
    - [free_gap]: with any rules, SD 2.2 has a desync if and only if that
      has one or the server of an HTTP/1.1 connection is bound to octets
      that are not a request's, in both start and length;
    - [final_free]: with the standard rules the two are the same, for each
      of the nine; [final_free_states]: and so are [Final_viol],
      [Final_pending] and [Final_safe].
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFConn HFServerConn HFClientConn QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks FSCandSide FSCandState FSJoin FSJoinState FSH3Side FSFinal FSFinalNine FSPledge.
From FvHttp Require TRMade1.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Two readings of the sides *)
Section Alike.
Variables (a b : engine) (sa sa' : list (g_ev a) -> side (g_L a) (g_X a)) (sb sb' : list (g_ev b) -> side (g_L b) (g_X b)).
Hypothesis Ka : forall t, Like (sa t) (sa' t).
Hypothesis Kb : forall t, Like (sb t) (sb' t).
Lemma like_early t c j : Early a b sa sb t c j <-> Early a b sa' sb' t c j.
Proof.
  split; intros (t1 & e & ds & t2 & E & x & p & l0 & y & p' & q' & N & (q & F) & Ds & I & F' & A & Na); exists t1, e, ds, t2; (split; [exact E|]); exists x, p, l0, y, p', q';
    (split; [exact N|]); (split; [exists q; now apply (lk_for _ _ (Ka _))|]); (split; [exact Ds|]); (split; [exact I|]); (split; [now apply (lk_for _ _ (Kb _))|]); (split; [now apply (lk_asked _ _ (Kb _))|exact Na]).
Qed.
Lemma like_sent t c j o : SentF a b sa sb t c j o <-> SentF a b sa' sb' t c j o.
Proof. unfold SentF. now rewrite like_early. Qed.
Theorem like_mis t : FL_mis a b sa sb t <-> FL_mis a b sa' sb' t.
Proof.
  unfold FL_mis, Misdrawn. split; intros (x & p & q & i & c & y & p' & F & A & Dr & H); exists x, p, q, i, c, y, p'; (split; [now apply (lk_for _ _ (Ka _))|]); (split; [now apply (lk_asked _ _ (Ka _))|]); (split; [exact Dr|]);
    (destruct H as [Z|(q' & j & o & F' & A' & S & Ne)]; [left; now apply (lk_none _ _ (Kb _))|right; exists q', j, o]);
    (split; [now apply (lk_for _ _ (Kb _))|]); (split; [now apply (lk_asked _ _ (Kb _))|]); (split; [now apply like_sent|exact Ne]).
Qed.
End Alike.

(** ** One connection *)
Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Local Abbreviation E := (engine_of r cc sc).
Definition side0_of (v : version) : list (g_ev (E v)) -> side (g_L (E v)) (g_X (E v)) := match v with Http1 => free_side | Http2 => g_side engine2 | Http3 => side3o end.
Definition Misbound_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => Misbound r cc sc (TRMade1.conn t) | _ => fun _ => False end.
Theorem like0_of v t : Like (sideF_of r cc sc v t) (side0_of v t).
Proof. destruct v; [|apply like_refl|apply like_refl]. constructor; try (intros; reflexivity). intros q j. exact (free_asked r cc sc _ q j). Qed.
Hypothesis So : Solid r.
Theorem fair0_of v t : g_run (E v) t -> g_good (E v) t -> Fair (side0_of v t).
Proof. intros R G. destruct v; [destruct R as (b & R); exact (free_fair r cc sc So t b R)|exact (g_fair _ (lawfulF_of r cc sc So Http2) t R G)|exact (g_fair _ (lawfulF_of r cc sc So Http3) t R G)]. Qed.
Theorem gap_of v t : g_run (E v) t -> (Desync_on (sideF_of r cc sc v t) <-> Desync_on (side0_of v t) \/ Misbound_of v t).
Proof. destruct v; [intros (b & R); exact (free_split r cc sc So t b R)|cbn; tauto|cbn; tauto]. Qed.
Theorem wider0_of v : Wider (E v) (side0_of v).
Proof.
  destruct v; [|exact (wider_of r cc sc Http2)|exact (wider_of r cc sc Http3)]. apply (like_wider (E Http1)); [|exact (few1 r cc sc)].
  intros t. pose proof (like_of r cc sc Http1 t) as K. pose proof (like0_of Http1 t) as K'. constructor; intros.
  - now rewrite (lk_asked _ _ K), <- (lk_asked _ _ K').
  - now rewrite (lk_takes _ _ K), <- (lk_takes _ _ K').
  - now rewrite (lk_for _ _ K), <- (lk_for _ _ K').
  - now rewrite (lk_none _ _ K), <- (lk_none _ _ K').
Qed.
End One.
Lemma misbound_std c d v t : g_run (engine_of (std d) c d v) t -> ~ Misbound_of (std d) c d v t.
Proof. destruct v; [intros (b & R); exact (no_misbound c d _ _ (TRMade1.rrun_x _ _ _ _ _ R))|intros _ []|intros _ []]. Qed.

(** ** The nine pairs *)
Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Local Abbreviation A0 := (side0_of rd cd sd vd).
Local Abbreviation B0 := (side0_of ru cu su vu).
Local Abbreviation La := (lawful_of rd cd sd Sd vd).
Local Abbreviation Lb := (lawful_of ru cu su Su vu).
Definition Free_desync : list (jev A B) -> Prop := FL_desync A B A0 B0.
Definition Free_mis : list (jev A B) -> Prop := FL_mis A B A0 B0.
Section Of.
Variable t : list (jev A B).
Hypothesis R : JRun A B t.
Hypothesis G : Goods A B t.
Lemma free_dn : Fair (A0 (dn A B t)). Proof. exact (fair0_of _ _ _ Sd vd _ (jrun_dn _ _ La _ R) (proj1 G)). Qed.
Lemma free_up c : Fair (B0 (ups A B c t)). Proof. exact (fair0_of _ _ _ Su vu _ (jrun_up _ _ Lb _ c R) (proj2 G c)). Qed.
Lemma free_back c q j i : s_deeds (B0 (ups A B c t)) (Asked q j) -> SentF A B A0 B0 t c j (ClientRequest i) -> exists q', s_deeds (A0 (dn A B t)) (Asked q' i).
Proof. exact (sentf_asked A B A0 B0 La Lb (wider0_of rd cd sd vd) t c q j i R). Qed.
Lemma free_one c j o o' : SentF A B A0 B0 t c j o -> SentF A B A0 B0 t c j o' -> o = o'.
Proof. exact (sentf_one A B A0 B0 Lb t c j o o' R). Qed.
Theorem free_is : Free_desync t <-> Desync_on (A0 (dn A B t)) \/ (exists c, Desync_on (B0 (ups A B c t))) \/ Free_mis t.
Proof. exact (relay_is _ _ _ free_dn free_up free_back _). Qed.
Theorem free_facts_exact : Core (FL_facts A B A0 B0 t) <-> ~ Free_desync t.
Proof. exact (relay_exact _ _ _ free_dn free_up free_one free_back _). Qed.
Theorem free_gap : Final_desync rd ru cd sd cu su vd vu t <-> Free_desync t \/ Misbound_of rd cd sd vd (dn A B t) \/ exists c, Misbound_of ru cu su vu (ups A B c t).
Proof.
  rewrite free_is. unfold Final_desync. rewrite (finalg_by A B _ _ La Lb (lawfulF_of rd cd sd Sd vd) (lawfulF_of ru cu su Su vu) (wider_of rd cd sd vd) t R G).
  rewrite (like_mis A B _ A0 _ B0 (like0_of rd cd sd vd) (like0_of ru cu su vu) t), (gap_of _ _ _ Sd vd _ (jrun_dn _ _ La _ R)).
  pose proof (fun c => gap_of _ _ _ Su vu _ (jrun_up _ _ Lb _ c R)) as Q. unfold Free_mis. split.
  - intros [[X|X]|[(c & X)|X]]; [tauto|tauto| |tauto]. apply Q in X as [X|X]; eauto 6.
  - intros [[X|[(c & X)|X]]|[X|(c & X)]]; [tauto| |tauto|tauto|]; right; left; exists c; apply Q; auto.
Qed.
End Of.
Definition Free_pending (t : list (jev A B)) : Prop := ~ Free_desync t /\ Final_open rd ru cd sd cu su vd vu t.
Definition Free_safe (t : list (jev A B)) : Prop := ~ Free_desync t /\ ~ Final_open rd ru cd sd cu su vd vu t.
End Pairs.

Section Std.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg) (vd vu : version).
Local Abbreviation A := (engine_of (std sd) cd sd vd).
Local Abbreviation B := (engine_of (std su) cu su vu).
(** FS80 *)
Theorem final_free t : JRun A B t -> Goods A B t -> (Final_desync (std sd) (std su) cd sd cu su vd vu t <-> Free_desync (std sd) (std su) cd sd cu su vd vu t).
Proof.
  intros R G. rewrite (free_gap _ _ cd sd cu su (solid_std sd) (solid_std su) vd vu t R G). split; [|now left]. intros [X|[X|(c & X)]]; [exact X| |].
  - destruct (misbound_std _ _ _ _ (jrun_dn _ _ (lawful_of (std sd) cd sd (solid_std sd) vd) _ R) X).
  - destruct (misbound_std _ _ _ _ (jrun_up _ _ (lawful_of (std su) cu su (solid_std su) vu) _ c R) X).
Qed.
(** FS81 *)
Theorem final_free_states t : JRun A B t -> Goods A B t ->
  (Final_viol (std sd) (std su) cd sd cu su vd vu t <-> Free_desync (std sd) (std su) cd sd cu su vd vu t) /\
  (Final_pending (std sd) (std su) cd sd cu su vd vu t <-> Free_pending (std sd) (std su) cd sd cu su vd vu t) /\
  (Final_safe (std sd) (std su) cd sd cu su vd vu t <-> Free_safe (std sd) (std su) cd sd cu su vd vu t).
Proof. intros R G. unfold Final_pending, Final_safe, Free_pending, Free_safe, Final_viol. rewrite (final_free t R G). tauto. Qed.
End Std.
