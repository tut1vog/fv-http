(** * HF-X-IX, HFX91 (file HFXBackH3Done): HTTP/3 upstream, a response
      being whole when the intermediary declares it so

    In [HFXBackH3.h3_back] a response is shown whole when the server has
    ended the stream and the intermediary has read all of it.  That is a
    fact of the transport, and says neither that the intermediary has been
    told nor what it takes the response to be.  Here the connection has the
    two acts of [HFXH3End], and a response is whole when the intermediary has
    declared it to be ([CDone]), with what it had read and decoded by then
    and nothing that came after.  Nothing holds it back from declaring too
    soon.

    - [conn_done], [asks_done], [h3_done_once]: the connection is one of
      [HFXH3End], and its requests are those of [h3_back];
    - [whole_declared]: a final response shown whole was declared;
    - [prompted_shown]: if the client declares nothing before it has been
      told, what is shown is what [h3_back] shows at some moment up to then,
      so that [HFXBackH3.shown3_said] holds of it;
    - [Shown_all], [all_shown], [all_there], [all_faithful], [all_most]: showing a response
      with every section decoded by then is a further property, which can
      always be had; what is shown with fewer is a beginning of that;
    - [some_left]: and [HFXBackH3.Shown3] does not have it;
    - [too_soon]: without [Prompted], a response is taken in hand as whole where
      the server has not ended the stream, no act of the server needs to
      follow, and [h3_back] shows no such response at any moment;
    - [cut_short]: from there the server may go on, and write content that
      the response declared whole is without. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXProxy HFXBack HFXH3Free HFXH3Life HFXH3End HFXBackH2 HFXBackH3.
From Stdlib Require String.
From FvHttp Require HFXH2Front HFUri HFXBackEx.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation interim_fields := HFXH2Front.interim_fields.

Definition asks_c (past : list cev) (e : cev) : option request2 := match e with CX x => asks3 (xs past) x | _ => None end.
(** What was read up to now, not whole; or what was read when it was
    declared to be whole. *)
Definition shows_done (past : list cev) (r : response2) : Prop :=
  Shown3 (fun _ => False) (xs past) r \/ exists t1 t2, past = t1 ++ CDone AtClient (p2_stream r) :: t2 /\ Shown3 (fun _ => True) (xs t1) r.
Definition h3_done_back : back := mkBack ist cev request2 response2 (nat * nat) ist0 CStep asks_c (fun q => (q2_stream q, 0)) (fun past _ => shows_done past) (fun r => (p2_stream r, p2_start r)).

Theorem conn_done l s : BConn h3_done_back l s -> CRun l s.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (CR_step _ _ _ _ IH S)]. Qed.
Lemma conn_there l s : XRun l s -> BConn h3_back l s.
Proof. induction 1 as [|l s e s' _ IH S]; [exact (BC_here h3_back)|exact (BC_step h3_back _ _ _ _ IH S)]. Qed.
Theorem asks_done l : asks_of h3_done_back l = asks_of h3_back (xs l).
Proof.
  induction l as [|e l IH] using rev_ind; [reflexivity|]. rewrite asks_snoc, IH, xs_app. destruct e as [x|w i|w i]; cbn [b_asks h3_done_back asks_c xs flat_map app opt].
  - rewrite asks_snoc. reflexivity.
  - rewrite !app_nil_r. reflexivity.
  - rewrite !app_nil_r. reflexivity.
Qed.
Theorem h3_done_once : Once h3_done_back.
Proof.
  intros l s C. rewrite asks_done. apply conn_done, crun_x, conn_there in C. exact (h3_once _ _ C).
Qed.

(** ** What the fields shown rest on
    [HFXBackH3.Decoded_on] asks that fields made use of were decoded before.
    It lets the intermediary leave some out.  [All_on] asks that none is
    left out: each section decoded has some fields on record, whichever they
    are.  With [Decoded_on] they are fields that it was decoded to, and with
    [One_decoding] those of every decoding of it ([all_faithful]).
    [Shown_all]: a response shown with the first two. *)
Definition All_on (who : side) (i : nat) (t : list xev) (d : nat -> option (list field)) : Prop :=
  forall j s fs f, In (XDec who (Deliver s fs f) j) t -> stream s = i -> exists fs', d j = Some fs'.
Definition Shown_all (Over : nat -> Prop) (t : list xev) (r : response2) : Prop :=
  on_request (p2_stream r) = true /\ exists d e, Decoded_on AtClient (p2_stream r) t d /\ All_on AtClient (p2_stream r) t d /\ (e = true -> Over (p2_stream r)) /\
    In (p2_start r, p2_seen r) (responses3 e (frames3 0 0 d (heard AtClient (p2_stream r) t))).
(** Nothing in [XRun] has a section decoded once only, or always to the same. *)
Definition One_decoding (who : side) (i : nat) (t : list xev) : Prop :=
  forall j s fs f s' fs' f', In (XDec who (Deliver s fs f) j) t -> In (XDec who (Deliver s' fs' f') j) t -> stream s = i -> stream s' = i -> fs = fs'.
Theorem all_shown Over t r : Shown_all Over t r -> Shown3 Over t r.
Proof. intros (Rq & d & e & D & _ & O & I). split; [exact Rq|]. exists d, e. auto. Qed.
Theorem all_there who i t : exists d, Decoded_on who i t d /\ All_on who i t d.
Proof.
  induction t as [|x t (d & D & A)]; [exists (fun _ => None); split; [intros j fs E; discriminate E|intros j s fs f []]|].
  assert (K : (exists s fs f j, x = XDec who (Deliver s fs f) j /\ stream s = i) \/ ~ exists s fs f j, x = XDec who (Deliver s fs f) j /\ stream s = i).
  { destruct x as [| | |w op j| | | | |]; try (right; intros (? & ? & ? & ? & E & _); discriminate E). destruct op as [s | | | | ]; try (right; intros (? & ? & ? & ? & E & _); discriminate E).
    destruct (Nat.eq_dec (stream s) i) as [Es|Ne]; [|right; intros (? & ? & ? & ? & E & Es); injection E as _ -> _ _ _; contradiction]. destruct (same_side w who) eqn:W; [apply same_side_iff in W as ->; left; eauto 8|right; intros (? & ? & ? & ? & E & _); injection E as -> _ _ _ _; destruct who; discriminate W]. }
  destruct K as [(s & fs & f & j & -> & Es)|N].
  - exists (fun k => if k =? j then Some fs else d k). split.
    + intros k gs E. destruct (Nat.eqb_spec k j) as [->|_]; [injection E as <-; exists s, f; split; [left; reflexivity|exact Es]|]. destruct (D _ _ E) as (s' & f' & I & Es'). exists s', f'. split; [right; exact I|exact Es'].
    + intros k s' gs f' [E|I] Es'; [injection E as -> -> -> ->; rewrite Nat.eqb_refl; eauto|]. destruct (k =? j); [eauto|exact (A _ _ _ _ I Es')].
  - exists d. split; [intros k gs E; destruct (D _ _ E) as (s & f & I & Es); exists s, f; split; [right; exact I|exact Es]|].
    intros k s gs f [->|I] Es; [destruct N; eauto 8|exact (A _ _ _ _ I Es)].
Qed.
Theorem all_faithful who i t d : Decoded_on who i t d -> All_on who i t d -> One_decoding who i t ->
  forall j s fs f, In (XDec who (Deliver s fs f) j) t -> stream s = i -> d j = Some fs.
Proof. intros D A One j s fs f I Es. destruct (A _ _ _ _ I Es) as (gs & G). destruct (D _ _ G) as (s' & f' & I' & Es'). rewrite G. f_equal. exact (One _ _ _ _ _ _ _ I' I Es' Es). Qed.
(** What is shown with some of the fields is a beginning of what is shown
    with all of them. *)
Theorem all_most Over t r : Shown3 Over t r -> One_decoding AtClient (p2_stream r) t ->
  exists w, Shown_all Over t (Response2 (p2_stream r) (p2_start r) w) /\ Beginning (p2_seen r) w.
Proof.
  intros (Rq & d & e & D & O & I) One. destruct (all_there AtClient (p2_stream r) t) as (d' & D' & A).
  assert (H : forall j fs, d j = Some fs -> d' j = Some fs).
  { intros j fs E. destruct (D _ _ E) as (s & f & J & Es). destruct (A _ _ _ _ J Es) as (gs & G). destruct (D' _ _ G) as (s' & f' & J' & Es'). rewrite G. f_equal. exact (One _ _ _ _ _ _ _ J' J Es' Es). }
  pose proof (frames_fewer d d' [] (heard AtClient (p2_stream r) t) H 0 0) as Fw. rewrite app_nil_r in Fw.
  destruct (responses_fewer e e _ _ Fw (fun _ => frames_length _ _ _ _ _) _ _ I) as (w & Iw & Bg). exists w. split; [|exact Bg]. split; [exact Rq|]. exists d', e. auto.
Qed.

Lemma never_whole l : forall a w, In (a, w) (responses3 false l) -> se_whole w = true -> interim_fields (se_fields w) = true.
Proof.
  induction l as [|[[a0 z0] [[fs|]|c]] l IH]; intros a w I W; try destruct I. cbn [responses3] in I. destruct (interim_fields fs) eqn:E; destruct I as [I|I]; [injection I as <- <-; exact E|exact (IH _ _ I W)|injection I as <- <-; discriminate W|destruct I].
Qed.
Theorem whole_declared l r : shows_done l r -> se_whole (p2_seen r) = true -> interim_fields (se_fields (p2_seen r)) = false ->
  exists t1 t2, l = t1 ++ CDone AtClient (p2_stream r) :: t2 /\ Shown3 (fun _ => True) (xs t1) r.
Proof.
  intros [(_ & d & e & _ & O & I)|H] W N; [|exact H]. destruct e; [destruct (O eq_refl)|]. rewrite (never_whole _ _ _ I W) in N. discriminate N.
Qed.
Theorem prompted_shown l s r : BConn h3_done_back l s -> Prompted l -> shows_done l r -> exists t1 t2 s1, l = t1 ++ t2 /\ BConn h3_back (xs t1) s1 /\ shows3 (xs t1) s1 r.
Proof.
  intros C P [(Rq & d & e & D & O & I)|(t1 & t2 & E & Rq & d & e & D & _ & I)]; apply conn_done in C.
  - exists l, [], s. split; [symmetry; apply app_nil_r|]. split; [exact (conn_there _ _ (crun_x _ _ C))|]. split; [exact Rq|]. exists d, e. split; [exact D|]. split; [intros Q; destruct (O Q)|exact I].
  - pose proof (P _ _ _ _ E) as En. rewrite E in C. destruct (crun_split _ _ _ C) as (s1 & R1). exists t1, (CDone AtClient (p2_stream r) :: t2), s1. split; [exact E|]. split; [exact (conn_there _ _ (crun_x _ _ R1))|].
    split; [exact Rq|]. exists d, e. split; [exact D|]. split; [intros _; exact (end_grounds _ _ _ _ R1 En)|exact I].
Qed.

(** ** Declared too soon *)
Import HFXBackEx.
Local Abbreviation B := HFUri.B.
Definition soon : list cev := map CX alone3 ++ [CDone AtClient 0].
Definition short_ : response2 := Response2 0 0 (Seen ok_fields [] [] true).
Definition rest3 : list xev := content3 AtServer 0 (B "abc") ++ [XFin AtServer 0].
Lemma crun_conn l s : CRun l s -> BConn h3_done_back l s.
Proof. induction 1 as [|l s e s' _ IH S]; [exact (BC_here h3_done_back)|exact (BC_step h3_done_back _ _ _ _ IH S)]. Qed.
Lemma soon_goes l : match xgo ist0 (alone3 ++ l) with Some s => true | None => false end = true -> exists s, CRun (map CX alone3 ++ CDone AtClient 0 :: map CX l) s /\ xgo ist0 (alone3 ++ l) = Some s.
Proof.
  destruct (xgo ist0 (alone3 ++ l)) as [s|] eqn:G; [|discriminate]. intros _. exists s. split; [|reflexivity]. pose proof (proj1 (xrun_c _ _ (xgo_ok _ _ G))) as R. rewrite map_app in R.
  destruct (xgo ist0 alone3) as [s1|] eqn:G1; [|vm_compute in G1; discriminate G1]. refine (proj1 (done_anywhere _ _ s1 _ _ _ (proj1 (xrun_c _ _ (xgo_ok _ _ G1))) R _)).
  revert G1. vm_compute. intros [= <-]. reflexivity.
Qed.
Lemma short_shown l : shows_done (map CX alone3 ++ CDone AtClient 0 :: l) short_.
Proof.
  right. exists (map CX alone3), l. split; [reflexivity|]. split; [reflexivity|]. exists (knows [ok_fields]), true. split; [|split; [auto|vm_compute; left; reflexivity]].
  intros [|[|j]] fs E; try discriminate E. injection E as <-. exists (sec3 0 ok3b), None. split; [vm_compute; tauto|vm_compute; reflexivity].
Qed.
Lemma no_fin_shown t s r : XRun t s -> ~ In (XFin AtServer (p2_stream r)) t -> shows3 t s r -> se_whole (p2_seen r) = true -> interim_fields (se_fields (p2_seen r)) = true.
Proof.
  intros R N (_ & d & e & _ & O & I) W. destruct e; [|exact (never_whole _ _ _ I W)]. destruct (O eq_refl) as [Fi _]. destruct N.
  clear -R Fi. induction R as [|t s e s' R IH S]; [discriminate Fi|]. apply in_or_app. destruct (x_fin s AtServer (p2_stream r)) eqn:F; [left; exact (IH eq_refl)|right].
  inversion S; subst; cbn [x_fin] in Fi; try congruence. destruct (lane_cases who AtServer sid (p2_stream r)) as [[_ [-> ->]]|[_ Ne]]; [left; reflexivity|]. rewrite at_lane_there in Fi by exact Ne. congruence.
Qed.
Theorem too_soon : exists s, BConn h3_done_back soon s /\ shows_done soon short_ /\ ~ Prompted soon /\ ~ In (XFin AtServer 0) (xs soon) /\
  forall t1 t2 s1, soon = t1 ++ t2 -> XRun (xs t1) s1 -> ~ shows3 (xs t1) s1 short_.
Proof.
  destruct (soon_goes [] ltac:(vm_compute; reflexivity)) as (s & R & _). exists s. assert (N : ~ In (XFin AtServer 0) (xs soon)) by (vm_compute; intuition discriminate).
  split; [exact (crun_conn _ _ R)|]. split; [apply short_shown|]. split.
  - intros P. specialize (P AtClient 0 (map CX alone3) [] eq_refl). vm_compute in P. intuition discriminate.
  - split; [exact N|]. intros t1 t2 s1 E R1 Sh. assert (N1 : ~ In (XFin AtServer 0) (xs t1)) by (intros I; apply N; rewrite E, xs_app; apply in_or_app; auto).
    pose proof (no_fin_shown _ _ short_ R1 N1 Sh eq_refl) as X. vm_compute in X. discriminate X.
Qed.
Theorem cut_short : exists s, BConn h3_done_back (soon ++ map CX rest3) s /\ shows_done (soon ++ map CX rest3) short_ /\ octets (heard AtClient 0 (xs (soon ++ map CX rest3))) = octets (said AtServer 0 (xs (soon ++ map CX rest3))) /\
  responses3 true (frames3 0 0 (meant 0 (xs (soon ++ map CX rest3))) (said AtServer 0 (xs (soon ++ map CX rest3)))) = [(0, Seen ok_fields (B "abc") [] true)].
Proof.
  destruct (soon_goes rest3 ltac:(vm_compute; reflexivity)) as (s & R & _). exists s. unfold soon. rewrite <- app_assoc. cbn [app]. split; [exact (crun_conn _ _ R)|]. split; [apply short_shown|]. split; vm_compute; reflexivity.
Qed.
(** ** Decoded, and left out *)
Definition interim_then : list xev := headers3 AtServer 4 hints3b hint_fields ++ headers3 AtServer 4 ok3b ok_fields ++ [decodes3 AtClient 4 hints3b hint_fields 0; decodes3 AtClient 4 ok3b ok_fields 1].
Theorem some_left : exists s d, BConn h3_back interim_then s /\ Decoded_on AtClient 4 interim_then d /\ ~ All_on AtClient 4 interim_then d /\
  responses3 false (frames3 0 0 d (heard AtClient 4 interim_then)) = [(0, Seen hint_fields [] [] true)] /\ Shown_all (fun _ => False) interim_then (Response2 4 5 (Seen ok_fields [] [] false)).
Proof.
  destruct (xgo_conn interim_then ltac:(vm_compute; reflexivity)) as (s & C). exists s, (knows [hint_fields]). split; [exact C|].
  assert (I0 : In (decodes3 AtClient 4 hints3b hint_fields 0) interim_then) by (vm_compute; tauto). assert (I1 : In (decodes3 AtClient 4 ok3b ok_fields 1) interim_then) by (vm_compute; tauto).
  split; [intros [|[|j]] fs E; try discriminate E; injection E as <-; exists (sec3 4 hints3b), None; split; [exact I0|vm_compute; reflexivity]|].
  split; [intros A; destruct (A _ _ _ _ I1 ltac:(vm_compute; reflexivity)) as (fs & E); discriminate E|]. split; [vm_compute; reflexivity|].
  split; [reflexivity|]. exists (knows [hint_fields; ok_fields]), false. split; [|split; [|split; [discriminate|vm_compute; right; left; reflexivity]]].
  - intros [|[|[|j]]] fs E; try discriminate E; injection E as <-; [exists (sec3 4 hints3b), None; split; [exact I0|vm_compute; reflexivity]|exists (sec3 4 ok3b), None; split; [exact I1|vm_compute; reflexivity]].
  - intros j s' fs f I _. vm_compute in I. repeat (destruct I as [I|I]; [try discriminate I; injection I as _ _ _ <-; eexists; reflexivity|]). destruct I.
Qed.
