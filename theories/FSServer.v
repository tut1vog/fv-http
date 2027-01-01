(** * FS-IV, FS69: for SK, to speak of servers and not of connections

    A claim of SK is most often on every conforming connection
    ([FSUse.Within], [FSH2Conf.Conf], [FSH3Conf.Conf]).  Here it is on
    every connection of every server that is independent ([FSEarly]) and
    conforms in all that it does.  What is between the two:

    - HTTP/1.1, [servers1_is]: such a claim is one on [FSH1Early.Blind].
      [within_servers1]: a claim on all that conforms gives it;
      [servers1_more]: under the formal duty on HEAD it can hold where that
      does not; [servers1_same]: and not where the duty is none or H₂;
      [formal_no_servers]: the NO of SD 2.0 under the formal readings is one
      on servers as well;
    - HTTP/2, [servers2_is], [servers2_msg]; HTTP/3, [servers3_is]: it is
      the claim on all that conforms, with or without the rules on messages
      (HTTP/3: [FSH3Serve.served] is from the connection alone).  With the
      rules on messages HTTP/3 is not so: [FSH3Duty.servers3_msg];
    - [view3_lawful], [serving3], [independent3]: [FSH3Early] is [FSEarly]
      for HTTP/3.  So what compares two executions is there once for all:
      [FSEarly.same_acts], [FSEarly.first_difference].

    In each the server may be taken to have no choice left.  A claim that
    is true of conforming connections needs no server; one that compares
    the answers of two executions can not do without.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require FSEarly FSH3Early FSH3Serve FSH2Seen FSH2Conf FSH2Msg FSH3Conf FSH3Local FSH3Stage HFH3Control HFXH3Units HFXBackH3 HXMade3 HFXH3Free HFXH3Plays HFXH2Free HFH2Control.
From FvHttp Require Import Bytes Spec HFServerConn HFClientConn HFConn HFXRun HSDInterp TRDesync HSDOne FSLocal FSInterp FSOrder FSApart FSUse FSEarly FSH1Seen FSH1Early.
Import ListNotations.
Set Default Goal Selector "!".

(** ** HTTP/1.1 *)
Definition Servers1 Ls Lc si ci (P : ccfg -> scfg -> list xev -> Prop) : Prop :=
  forall d B, Kept Ls si d B -> forall c t b, B t -> XRun c d t b -> ClientConf Lc ci c (kevs t) -> P c d t.
Theorem servers1_is Ls Lc si ci P : (Servers1 Ls Lc si ci P <-> forall c d t, Blind Ls Lc si ci c d t -> P c d t) /\
  ((forall d B, Kept Ls si d B -> One_way (view1 d) B -> forall c t b, B t -> XRun c d t b -> ClientConf Lc ci c (kevs t) -> P c d t) <-> forall c d t, Blind Ls Lc si ci c d t -> P c d t).
Proof.
  split; split; intros H.
  - intros c d. exact (proj1 (proj1 (blind_exact Ls Lc si ci d (fun c t => P c d t))) (H d) c).
  - intros d. exact (proj2 (proj1 (blind_exact Ls Lc si ci d (fun c t => P c d t))) (fun c => H c d)).
  - intros c d. exact (proj1 (proj2 (blind_exact Ls Lc si ci d (fun c t => P c d t))) (H d) c).
  - intros d. exact (proj2 (proj2 (blind_exact Ls Lc si ci d (fun c t => P c d t))) (fun c => H c d)).
Qed.
Corollary within_servers1 Ls Lc si ci P : Within Ls Lc si ci P -> Servers1 Ls Lc si ci P.
Proof. intros W. apply servers1_is. intros c d t (C & _). exact (W c d t C). Qed.
Corollary servers1_same Ls Lc si ci P : head_of si = HKnown \/ head_of si = HBare -> (Servers1 Ls Lc si ci P <-> Within Ls Lc si ci P).
Proof. intros H. split; [|apply within_servers1]. intros S c d t C. apply (proj1 (proj1 (servers1_is Ls Lc si ci P)) S), (known_blind Ls Lc si ci c d t H), C. Qed.
Corollary servers1_more Ls Lc z ci : exists P, Servers1 Ls Lc (mkS z HSent) ci P /\ ~ Within Ls Lc (mkS z HSent) ci P.
Proof.
  destruct (hex_not_blind Ls Lc z HSent ci (or_introl eq_refl)) as [C N]. exists (fun c d t => Blind Ls Lc (mkS z HSent) ci c d t). split; [apply servers1_is; auto|]. intros W. exact (N (W _ _ _ C)).
Qed.
Corollary formal_no_servers Ls Lc si ci : Formal si ci -> ~ Servers1 Ls Lc si ci (fun c d t => ~ D c d t).
Proof. intros F S. destruct (formal_no_blind Ls Lc si ci F) as [B X]. exact (proj1 (proj1 (servers1_is _ _ _ _ _)) S _ _ _ B X). Qed.

(** ** HTTP/2 *)
Module Two.
Import HFH2Control HFXH2Free FSH2Conf FSH2Msg FSH2Seen.
Definition Servers2 v r pol limit (P : list iev -> Prop) : Prop := forall B, Kept2 (v Server) (r Server) (pol Server) (limit Server) B -> forall t, B t ->
  EndConf (v Client) (r Client) (pol Client) (limit Client) Client (FSH2Local.own Client t) -> P t.
Theorem servers2_is v r pol limit P : Servers2 v r pol limit P <-> forall t, Conf v r pol limit t -> P t.
Proof. exact (proj1 (end_exact v r pol limit P)). Qed.
Definition ServersM c v r pol limit (P : list iev -> Prop) : Prop := forall B, KeptM c (v Server) (r Server) (pol Server) (limit Server) B -> forall t, B t ->
  EndConf (v Client) (r Client) (pol Client) (limit Client) Client (FSH2Local.own Client t) /\ Asks c t -> P t.
Theorem servers2_msg c v r pol limit P : ServersM c v r pol limit P <-> forall t, Conf v r pol limit t -> Asks c t -> Answers c t -> P t.
Proof. exact (proj1 (message_exact c v r pol limit P)). Qed.
End Two.

(** ** HTTP/3 *)
Module Three.
Import HFH3Control HFXH3Units HXMade3 HFXBackH3 HFXH3Free HFXH3Plays FSH3Local FSH3Conf FSH3Stage FSH3Early FSH3Serve.
Definition mine3 (a : sight) : bool := match a with Did _ => true | _ => false end.
Definition view3 : FSEarly.view := FSEarly.View sev sight (fun h => exists s, SRun h s) acts seen Did mine3.
Theorem view3_lawful : FSEarly.Lawful view3.
Proof.
  constructor; cbn [view3 FSEarly.v_run FSEarly.v_act FSEarly.v_seen FSEarly.v_did FSEarly.v_mine].
  - exists ist0. constructor.
  - intros a b (s & R). exact (srun_front _ _ _ R).
  - reflexivity.
  - intros h e (s & R) A. destruct (srun_last _ _ _ R) as (s0 & R0 & _). now rewrite (seen_snoc _ _ _ R0), (shows_act _ _ A).
  - intros h e (s & R) A. destruct (srun_last _ _ _ R) as (s0 & R0 & _). rewrite (seen_snoc _ _ _ R0).
    destruct e as [[src|n c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]]|i]; try discriminate A; cbn; first [left; apply app_nil_r|right; eexists; split; reflexivity].
  - reflexivity.
Qed.
Theorem serving3 B : FSEarly.Serving view3 B <-> Server B.
Proof.
  split; intros [S1 S2 S3 S4]; (split; [exact S1|exact S2|exact S3|]).
  - intros h e s H A R. exact (S4 h e H A (ex_intro _ s R)).
  - intros h e H A (s & R). exact (S4 h e s H A R).
Qed.
Theorem independent3 B : Server B -> (FSEarly.Independent view3 B <-> Independent B).
Proof.
  intros Sv. split.
  - intros I h1 h2 e H1 H2 E A H. refine (I h1 h2 e e H1 H2 E A A eq_refl H _). destruct (sv_runs _ Sv _ H1) as (s1 & R1), (sv_runs _ Sv _ H2) as (s2 & R2), (sv_runs _ Sv _ H) as (s & R). exact (acts_local _ _ _ _ _ _ R1 R2 E A R).
  - intros I h1 h2 e e' H1 H2 E A _ De H _. injection De as <-. exact (I h1 h2 e H1 H2 E A H).
Qed.
(** With any sources for the octets that the server writes ([HXMade3]). *)
Definition Servers3 (v : side -> level) r cfg (P : list cev -> Prop) : Prop := forall B, Good (v AtServer) r cfg B -> forall h, B h -> Conf v r cfg (wire h) -> P (wire h).
Theorem servers3_is v r cfg P : (Servers3 v r cfg P <-> forall c, Conf v r cfg c -> P c) /\
  ((forall B, Good (v AtServer) r cfg B -> One_way B -> forall h, B h -> Conf v r cfg (wire h) -> P (wire h)) <-> forall c, Conf v r cfg c -> P c).
Proof.
  assert (M : forall c, Conf v r cfg c -> exists B h, Good (v AtServer) r cfg B /\ One_way B /\ B h /\ wire h = c).
  { intros c C. pose proof C as ((s & R) & _). destruct (any_labels c s 1 (fun _ _ => 0) (fun _ => None) R) as (m & Rm & U & _); [intros; lia|intros n j E; discriminate E|]. subst c.
    destruct (conf_served v r cfg m s Rm C) as (B & G & O & H). destruct (mrun_s _ _ Rm) as [_ E]. exists B, (map SOf m). split; [exact G|]. split; [exact O|]. split; [exact H|]. unfold wire. now rewrite E. }
  split; split; intros H.
  - intros c C. destruct (M c C) as (B & h & G & _ & Hh & <-). exact (H B G h Hh C).
  - intros B _ h _. apply H.
  - intros c C. destruct (M c C) as (B & h & G & O & Hh & <-). exact (H B G O h Hh C).
  - intros B _ _ h _. apply H.
Qed.
End Three.
