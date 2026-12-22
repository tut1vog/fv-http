(** * IV-F12: what the connection model observes of an answer of the header processing

    [SpecPrhCall.seen i o'] fills in two parts of the answer [o'] of a
    call of [ngx_http_process_request_header] from the record [i]: the
    keep-alive time and the event of the virtual server.  That is sound
    for the consumers of the answer when none of them depends on the two
    parts.  Here this is proved of the consumers themselves:

    - [obs o]: the returned value, [content_length_n] and [chunked];
      [obs_seen]: [seen] keeps them, whatever [i];
    - [body_at_obs], [body_later_obs]: the body callers of the connection
      model read [obs] only;
    - [idec_obs]: so does a decision of [PCNgxDecide.IDec], for any two
      relations [PrhR], [PrhR'] whose answers are observed alike;
    - [raw_decides]: hence the decisions with the calls' own answers
      ([PrhRaw]: no field is filled in) and those with [PrhP] are the same.

    The steps of the connection model are in [IVNgxObsConn].

    The two unobserved parts are not facts about nginx being harmless:
    the keep-alive time and the choice of the virtual server matter to
    nginx, and are outside what this connection model says.

    No axiom. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec.
From FvHttp Require NgxReq.
From NginxFV Require SpecPrhCall SpecPrhHeader.
From FvNgxBridge Require PCNgxDecide CallerHandoff CallerCompose.
Import ListNotations.
Local Open Scope Z_scope.

Module P := NginxFV.SpecPrhHeader.
Module PC := NginxFV.SpecPrhCall.

(** ** The observation *)

Definition obs (o : P.prh_out) : Z * Z * Z := (P.out_ret o, P.out_content_length_n o, P.out_chunked o).

Theorem obs_seen i o : obs (PC.seen i o) = obs o.
Proof. reflexivity. Qed.

(** The filled-in parts are free: any two records [i], [i'] give answers
    that are observed alike. *)
Theorem seen_free i i' o : obs (PC.seen i o) = obs (PC.seen i' o).
Proof. reflexivity. Qed.

Lemma obs_ret o o' : obs o = obs o' -> P.out_ret o = P.out_ret o'.
Proof. intros H. exact (f_equal (fun p => fst (fst p)) H). Qed.
Lemma obs_cl o o' : obs o = obs o' -> P.out_content_length_n o = P.out_content_length_n o'.
Proof. intros H. exact (f_equal (fun p => snd (fst p)) H). Qed.
Lemma obs_ch o o' : obs o = obs o' -> P.out_chunked o = P.out_chunked o'.
Proof. intros H. exact (f_equal snd H). Qed.

(** ** The body callers *)

Theorem body_at_obs o o' w k r out e : obs o = obs o' -> CallerHandoff.BodyAt o w k r out e -> CallerHandoff.BodyAt o' w k r out e.
Proof.
  intros E B. pose proof (obs_cl _ _ E) as L. pose proof (obs_ch _ _ E) as C.
  destruct B as [Ch Hn|c Ch Hn S Z0|c kb sz1 Ch Hb S Dn].
  - apply CallerHandoff.BANone; congruence.
  - rewrite L in S. apply CallerHandoff.BALength; congruence || assumption.
  - apply (CallerHandoff.BAChunked o' w k c kb sz1); congruence || assumption.
Qed.

Theorem body_later_obs o o' r z : obs o = obs o' -> CallerCompose.BodyLater o r z -> CallerCompose.BodyLater o' r z.
Proof. intros E B C. apply B. rewrite (obs_ch _ _ E). exact C. Qed.

(** ** Decisions *)

(** Every answer of [PrhR] has an answer of [PrhR'] observed alike. *)
Definition ObsIn (PrhR PrhR' : P.prh_in -> P.prh_out -> Prop) : Prop :=
  forall i o, PrhR i o -> exists o', PrhR' i o' /\ obs o = obs o'.

Section Obs.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxDecide.RL.st -> bool -> Prop.
  Variable HandR : list field -> option FvHttp.NgxReq.nix -> Prop.
  Variables PrhR PrhR' : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> FvHttp.NgxReq.nix -> bool -> Prop.
  Hypothesis O : ObsIn PrhR PrhR'.

  Theorem idec_obs s y : PCNgxDecide.IDec early HostR HandR PrhR TgtR CloseR s y -> PCNgxDecide.IDec early HostR HandR PrhR' TgtR CloseR s y.
  Proof.
    intros H. destruct H as
      [w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Th Po Ro B Lz Tg Cz
      |w1 c1 z k1 ver a e t S1 Ok Pk Vr Hv Es Ra Me Ho Tg
      |w1 c1 z S1 Na No Es
      |w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho].
    - destruct (O _ _ Po) as (o' & Po' & E). rewrite (obs_ret _ _ E) in Ro.
      exact (PCNgxDecide.DAcc _ _ _ _ _ _ s w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t cl0 o' S1 Ok Pk Vr Hv S2 Dn Es Ra Me Ho Th Po' Ro
        (body_at_obs _ _ _ _ _ _ _ E B) (body_later_obs _ _ _ _ E Lz) Tg Cz).
    - exact (PCNgxDecide.DAcc09 _ _ _ _ _ _ s w1 c1 z k1 ver a e t S1 Ok Pk Vr Hv Es Ra Me Ho Tg).
    - exact (PCNgxDecide.DRejLine _ _ _ _ _ _ s w1 c1 z S1 Na No Es).
    - exact (PCNgxDecide.DRejHost _ _ _ _ _ _ s w1 c1 z k1 ver a e S1 Ok Pk Vr Es Ra Me Ho).
  Qed.
End Obs.

(** ** With and without the replacement *)

(** The answer of the call as it is. *)
Definition PrhRaw (Call : P.prh_in -> P.prh_out -> Prop) (i : P.prh_in) (o : P.prh_out) : Prop :=
  PC.Asked i /\ exists x, PC.Rep x i /\ PC.Env x i /\ Call x o.

Lemma raw_in Call : ObsIn (PrhRaw Call) (PC.PrhP Call).
Proof.
  intros i o (A & x & R & E & H). exists (PC.seen i o). split; [|reflexivity]. split; [exact A|]. exists x, o. auto.
Qed.
Lemma in_raw Call : ObsIn (PC.PrhP Call) (PrhRaw Call).
Proof.
  intros i o (A & x & o' & R & E & H & ->). exists o'. split; [|reflexivity]. split; [exact A|]. exists x. auto.
Qed.

Section Raw.
  Variable Call : P.prh_in -> P.prh_out -> Prop.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxDecide.RL.st -> bool -> Prop.
  Variable HandR : list field -> option FvHttp.NgxReq.nix -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> FvHttp.NgxReq.nix -> bool -> Prop.

  Theorem raw_decides s y :
    PCNgxDecide.IDec early HostR HandR (PrhRaw Call) TgtR CloseR s y <-> PCNgxDecide.IDec early HostR HandR (PC.PrhP Call) TgtR CloseR s y.
  Proof. split; apply idec_obs; [apply raw_in|apply in_raw]. Qed.
End Raw.
