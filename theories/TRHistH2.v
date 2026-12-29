(** * SD-2.0-X-A: a client of HTTP/2, and a length nobody reads (H2.0)

    PH-21.  The client sends a request with content on a stream; the
    intermediary writes it on a connection of HTTP/1.1 with the length
    that the content has; the origin passes over that length and has the
    content for the next request.  All that is sent is in order, on both
    sides.

    - [joint_put_up]: the events of any connection are those of an upstream
      connection of the intermediary, if what is sent there is made of a
      request in hand;
    - [h2_zero]: the execution, from the first frame of the client on;
    - [h2_zero_always]: in every execution of an intermediary, whatever
      the version its client speaks, an upstream connection on which that
      happens breaks the core; so does all that contains the facts of that
      connection ([hop_breaks]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFUri HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFDuplexEx HFXRun HFXInst HFXOctets HFXProxy HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx QARead QARecv QAPair TRCommon TRHop TRHistMech TRHistEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One connection upstream *)
Section Up.
Variable F : front.
Variables (dn : f_st F -> f_ev F -> f_st F -> Prop) (h : krule) (r : rule) (cu : ccfg) (su : scfg) (G : program F) (d0 : f_st F).
Local Abbreviation Jo := (Joint (F := F) dn (RStep h r cu su) G cu su d0).
Definition put_ (src : option nat) (e : xev) : pev F := match ev_begun e with [] => @PUp F 0 e | _ => @PSend F 0 e src end.
Lemma joint_put_up t0 d src t b : Jo t0 (mkPst d [jfresh]) -> RRun h r cu su t b -> (forall x, In x (begun t) -> MadeOf G t0 src (qi_req x)) -> Jo (t0 ++ map (put_ src) t) (mkPst d [b]).
Proof.
  intros P0. induction 1 as [|t b e b' R IH S]; intros M; [cbn; rewrite app_nil_r; exact P0|]. rewrite map_app, app_assoc. cbn [map]. unfold begun in *. rewrite snoc_flat in M.
  refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ (IH (fun x I => M x (in_or_app _ _ _ (or_introl I)))) _). unfold put_. destruct (ev_begun e) as [|x xs] eqn:E.
  - exact (J_up _ _ _ _ _ _ _ d [] b e b' [] S E).
  - pose proof (begun_one _ _ _ E). subst xs. refine (J_send _ _ _ _ _ _ _ d [] b e b' [] x src S E _). apply madeof_more, M, in_or_app. right. now left.
Qed.
Lemma put_ups src t : up_ev 0 (map (put_ src) t) = t.
Proof. unfold up_ev. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold put_. destruct (ev_begun e); reflexivity. Qed.
Theorem joint_links t s c : Jo t s -> exists b, Links (up_ev c t) b.
Proof.
  intros R. destruct (joint_up _ _ _ _ _ _ _ _ _ R) as (H & N). destruct (nth_error (p_up s) c) as [b|] eqn:E.
  - exists b. apply (rrun_links h r cu su). specialize (H _ _ E). clear -H. induction H as [|l b e b' _ IH S]; [constructor|econstructor; eassumption].
  - exists jfresh. rewrite (N _ (proj1 (nth_error_None _ _) E)). constructor.
Qed.
Theorem h2_zero_always t s c : Jo t s -> M_length_unread (up_ev c t) -> ~ Core (Wire (up_ev c t)).
Proof. intros R M. destruct (joint_links _ _ c R) as (b & L). exact (length_unread _ _ L M). Qed.
End Up.
(** What breaks on one connection breaks the whole. *)
Theorem hop_breaks {H E L : Type} (P : H -> @fact E L -> Prop) R h : (forall h m r, ~ P h (Relays m r)) -> ~ Core (P h) -> ~ Core (Joined P R).
Proof. intros N B C. exact (B (proj1 (core_hops _ _ N C) h)). Qed.

(** ** The client's side *)
Local Abbreviation F2 := (h2_front lim top).
Definition length_told : program F2 := mkProgram F2 (fun v q => v = HWhole (fields2 q) (req_body q) [] /\ lengths q = [H1Ser.dec (len (req_body q))]) (fun _ => False) (fun _ _ => False) (fun _ _ => False) (fun _ => False).
Definition ask5 : list act := pass_ Client magic_len (HFXH2Ex.head_ 1 4 (map o [131; 134] ++ path (B "/a") ++ auth (B "a"))) ++ pass_ Client 0 (data_ 1 1 gb).
Definition asked5 : f_rq F2 := HWhole (fields2 p5) gb [].
Local Abbreviation Jo2 := (Joint (F := F2) (f_step F2) (RStep as_get no_content cx px) length_told cx px hst0).
Lemma acts_joint : forall acts t tt w l es w', Jo2 t (mkPst (F := F2) (Hst tt w l) []) -> drive w acts = Some (es, w') -> (forall i, Follows (for_ i l) (said_events i (tt ++ es))) ->
  Jo2 (t ++ downs es) (mkPst (F := F2) (Hst (tt ++ es) w' l) []).
Proof.
  induction acts as [|a acts IH]; intros t tt w l es w' R D Fo; cbn [drive] in D; [injection D as <- <-; unfold downs; cbn [map]; rewrite !app_nil_r; exact R|].
  destruct (drive1 w a) as [[e w1]|] eqn:E; [|discriminate D]. destruct (drive w1 acts) as [[es1 w2]|] eqn:D1; [|discriminate D]. injection D as <- <-. unfold downs in *. cbn [map].
  change (t ++ @PDown F2 (HConn e) :: map (fun e => @PDown F2 (HConn e)) es1) with (t ++ [@PDown F2 (HConn e)] ++ map (fun e => @PDown F2 (HConn e)) es1).
  change (tt ++ e :: es1) with (tt ++ [e] ++ es1) in *. rewrite !app_assoc in *. refine (IH _ _ _ _ _ _ _ D1 Fo). refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ R _). apply (J_down F2); [|reflexivity].
  constructor; [exact (drive1_step _ _ _ _ E)|]. intros i. destruct (said_events_more i (tt ++ [e]) es1) as (r & Er). specialize (Fo i). rewrite Er in Fo. exact (follows_less _ _ _ Fo).
Qed.
Lemma unread_up : exists b, RRun as_get no_content cx px unread b.
Proof.
  unfold unread. begin_ as_get no_content cx px. go (XcStart 0 p5 t5 0). go (XcWrite t5). go (XsArrive t5).
  go (XsTake 0 (Took (bare p5)) 0 n5 Reading false); [take_ ltac:(heads p5)|]. go (XsTake 1 (Took qb) n5 (len t5) Reading false); [take_ ltac:(heads qb)|]. done_.
Qed.
Theorem h2_zero : exists t s, Jo2 t s /\ holds t = [(1, asked5)] /\ up_ev 0 t = unread /\ M_length_unread (up_ev 0 t) /\ ~ Core (Wire (up_ev 0 t)).
Proof.
  assert (D : drive wst0 ask5 = Some (told ask5, ends_in ask5)).
  { assert (G : goes ask5 = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 ask5) as [[? ?]|]; [reflexivity|discriminate G]. }
  pose proof (Jt_here F2 (f_step F2) (RStep as_get no_content cx px) length_told cx px hst0) as R0. apply (acts_joint _ _ _ _ _ _ _ R0) in D; [|intros i; apply nothing_said; vm_compute; reflexivity]. cbn [app] in D.
  match type of D with Joint _ _ _ _ _ _ ?t (mkPst ?d _) => set (t1 := t) in *; set (d1 := d) in * end.
  assert (Sh : f_shows F2 d1 1 asked5) by (eexists _, _; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; apply whole_last; vm_compute; reflexivity).
  pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ D (QAPair.J_own _ _ _ _ _ _ _ _ (@PHold F2 1 asked5) _ eq_refl (PS_hold F2 length_told cx px t1 d1 [] 1 asked5 Sh))) as D2.
  pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ D2 (QAPair.J_own _ _ _ _ _ _ _ _ (@POpen F2) _ eq_refl (PS_open F2 length_told cx px _ d1 []))) as D3. cbn [app] in D3.
  destruct unread_up as (b & U). assert (Ho : holds ((t1 ++ [@PHold F2 1 asked5]) ++ [@POpen F2]) = [(1, asked5)]) by (vm_compute; reflexivity).
  eexists _, _. split; [refine (joint_put_up F2 _ _ _ _ _ _ _ _ _ (Some 0) _ _ D3 U _); intros x [<-|[]]; exists 1, asked5; split; [rewrite Ho; reflexivity|split; vm_compute; reflexivity]|].
  assert (Eu : up_ev 0 (((t1 ++ [@PHold F2 1 asked5]) ++ [@POpen F2]) ++ map (put_ F2 (Some 0)) unread) = unread).
  { unfold up_ev. rewrite flat_map_app. fold (up_ev (F := F2) 0). rewrite put_ups. replace (up_ev 0 ((t1 ++ [@PHold F2 1 asked5]) ++ [@POpen F2])) with (@nil xev) by (vm_compute; reflexivity). reflexivity. }
  split; [unfold holds; rewrite flat_map_app; fold (holds (F := F2)); rewrite Ho; vm_compute; reflexivity|]. rewrite Eu. split; [reflexivity|]. split; [exact unread_is|]. exact (length_unread _ _ (rrun_links _ _ _ _ _ _ U) unread_is).
Qed.
