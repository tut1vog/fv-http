(** * SD-2.0: in step, and on grounds, with an HTTP/2 client (SD2-F40)

    The counterpart of [TRJustVia] for HTTP/2.
    - [Justified2]: whenever an end has a final message whole, the last
      frame that it has read of it carries the end.
    - [just2_all]: that is so in any list of events at all: to have it
      whole is to have read that frame.  So here the rules of the frames
      give the grounds, and nothing further is to be checked; while in
      HTTP/3 declaring is an act of its own, and is to be checked.
    - [Secure2]; [secure2_core], [secure2_is]: it is [TRVia2.InStep2], no
      more; [secure2_filed]: no response is filed under another request;
      [secure2_whole]: and each message that is held whole had been
      written, whole, by then. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFXH2Front TRSafe TRCommon TRStreams TRNumber TROrigin TRGate TRVia2 TRJustOne TRJustTwo QARead HSH2Src.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition Justified2 (t : list wev) : Prop := forall t1 t2 who i up a f z, t = t1 ++ t2 -> In (f, z, true, true) (spans (negb up) a (kept_units who i t1)) ->
  exists v u, kept_units who i t1 = v ++ [u] /\ fin_of (u_item u) = true.
Theorem just2_all t : Justified2 t.
Proof. intros t1 t2 who i up a f z _ I. exact (proj2 (flagged _ _ _ _ _ _ I) eq_refl). Qed.

Section Two.
Variables (pol : HFHpack.policy) (limit : Z).
Local Abbreviation F := (h2_front pol limit).
Variables (G : program F) (cu : ccfg) (su : scfg).
Local Abbreviation Run := (PRun (F := F) G cu su hst0).
Definition Grounded2 (t : list (pev F)) : Prop := Justified2 (down_conn pol limit t) /\ forall c, Justified1 su (up_ev c t).
Definition Secure2 (t : list (pev F)) : Prop := Core (All2 pol limit t) /\ Known (All2 pol limit t) /\ Grounded2 t.
Definition Misfiled2 (t : list (pev F)) : Prop := exists i k a src h o v, In (((i, k), a), src) (gives t) /\ in_hand F t src = Some h /\ nth_error (spans true 0 (said_units Server i (down_conn pol limit t))) k = Some v /\
  CausedBy F t h o /\ o <> ClientRequest i.
Theorem grounded2_run t s : Run t s -> Grounded2 t.
Proof. intros R. split; [apply just2_all|]. intros c. destruct (TRGate.up_run _ _ _ _ _ _ _ c R) as (b & Rb). apply run_std in Rb. exact (just1_run _ _ _ _ Rb). Qed.
Theorem secure2_core t : Secure2 t -> Core (All2 pol limit t).
Proof. now intros [C _]. Qed.
Theorem secure2_is t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (Secure2 t <-> InStep2 pol limit t).
Proof. intros R St. rewrite (via_is _ _ _ _ _ _ _ R St). pose proof (grounded2_run _ _ R). unfold Secure2. tauto. Qed.
Theorem secure2_filed t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> Secure2 t -> ~ Misfiled2 t.
Proof. intros R St (C & _) (i & k & a & src & h & o & v & I & H & N & Ca & Ne). exact (via_wrong _ _ _ _ _ _ _ _ _ _ _ _ _ _ R St I H N Ca Ne C). Qed.
Theorem secure2_whole t s t1 t2 up i f z l : Run t s -> down_conn pol limit t = t1 ++ t2 -> In (f, z, l, true) (spans (negb up) 0 (kept_units (other (sender up)) i t1)) -> In (f, z, l, true) (spans (negb up) 0 (said_units (sender up) i t1)).
Proof. intros R E I. destruct (via_wire _ _ _ _ _ _ _ R) as (w & W). rewrite E in W. exact (ended2 _ _ _ _ _ _ _ _ _ _ W I). Qed.
End Two.
