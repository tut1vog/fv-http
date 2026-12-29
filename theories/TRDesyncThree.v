(** * SD-2.0-X: desync on an HTTP/3 connection, against the core

    [deeds3] reads the deeds of [TRDesync] off the events of a connection
    ([HFXH3End.CRun]).  A line is one half of a stream; its units are
    octets.  Each response is asked for by itself: it is made at the
    request on its stream if its server had read something of that when it
    began this response, and for none otherwise ([Unasked_at]).  What it
    read later does not change that ([unasked_stays]), and an answer begun
    before the request was there whole is an answer ([early_asked]).

    - [cuts_apart]: a frame is not a message.  In [recut] a reader takes the
      two frames of a response for one; what message that is, how far it
      goes and that it is the last are the same for both ends.  The two
      ends cut the stream otherwise ([TRConn3.Cuts3]) and there is no
      desync.
    - [ahead1_astray]: both ends may read alike, and claim nothing too
      soon, and there is one: a response made for no request is used as the
      answer to one.
    That the core of the facts of the connection says just this is in
    [TRExact3]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HSH3Dom HSH3Inst TRCommon TRConn3 TRDesync.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition fate3 (last : bool) : fate := if last then Ends_ else Goes_on.
Inductive deeds3 (t : list cev) : deed line3 -> Prop :=
| T_put up i f z l h : is_req i -> In (f, z, l, h) (msgs up false 0 (full3 t up i)) -> deeds3 t (Put (i, up) f z (if h then Over else Open_))
| T_fin up i f z l h : is_req i -> In (XFin (wr up) i) (xs t) -> In (f, z, l, h) (msgs up true 0 (full3 t up i)) -> deeds3 t (Put (i, up) f z Over)
| T_cut up i f z : is_req i -> In (XReset (wr up) i) (xs t) -> ~ In (XFin (wr up) i) (xs t) -> In (f, z, true, false) (msgs up false 0 (full3 t up i)) -> deeds3 t (Put (i, up) f z Cut)
| T_then_w up i f z l h : is_req i -> In (f, z, l, h) (msgs up false 0 (full3 t up i)) -> deeds3 t (Then_ false ((i, up), f) (fate3 l))
| T_asked i f z l h : is_req i -> In (f, z, l, h) (msgs true false 0 (full3 t true i)) -> deeds3 t (Asked ((i, true), f) i)
| T_made i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> ~ Unasked_at t i f -> deeds3 t (Made_at ((i, false), f) ((i, true), 0))
| T_unasked i f z l h : is_req i -> In (f, z, l, h) (msgs false false 0 (full3 t false i)) -> Unasked_at t i f -> deeds3 t (Made_unasked ((i, false), f))
| T_got up i t1 t2 d f z l h : is_req i -> t = t1 ++ t2 -> Decodes (rdr up) i (xs t) d -> In (f, z, l, h) (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> f < z -> deeds3 t (Got (i, up) f z h)
| T_done up i t1 t2 d f z l h : is_req i -> t = t1 ++ CDone (rdr up) i :: t2 -> Decodes (rdr up) i (xs t) d -> In (f, z, l, h) (msgs up true 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> f < z -> deeds3 t (Got (i, up) f z h)
| T_then_r up i t1 t2 d f z l h : is_req i -> t = t1 ++ t2 -> Decodes (rdr up) i (xs t) d -> In (f, z, l, h) (msgs up false 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> f < z -> deeds3 t (Then_ true ((i, up), f) (fate3 l))
| T_used i t1 t2 d f z l h p : is_req i -> t = t1 ++ t2 -> Decodes AtClient i (xs t) d -> In (f, z, l, h) (msgs false false 0 (place 0 0 d (heard AtClient i (xs t1)))) -> f <= p < z -> deeds3 t (Used ((i, false), p) i).
Lemma inner3 t d : deeds3 t d -> match d with Passed _ _ _ | Behalf _ _ | Own_ask _ => False | _ => True end.
Proof. intros []; exact I. Qed.

Definition Cuts_alike (t : list cev) : Prop := forall up i m m', In m (cuts 0 (said (wr up) i (xs t))) -> In m' (cuts 0 (heard (rdr up) i (xs t))) -> Nat.max (fst m) (fst m') < Nat.min (snd m) (snd m') -> m = m'.

Section Real.
Variable t : list cev.
Hypothesis No : ~ Desync (deeds3 t).
Local Abbreviation full up i := (full3 t up i).
Local Abbreviation nth_msg up i k := (nth_error (msgs up false 0 (full up i)) k).
Lemma no_msg3 : ~ D_message (deeds3 t). Proof. intros D. apply No. now left. Qed.
Lemma full_sorted up i : Sorted3 0 (full up i). Proof. apply place_sorted. Qed.
(** A message put and one taken that share an octet. *)
Lemma put_got up i k f z l h a z' v l' : is_req i -> nth_msg up i k = Some (f, z, l, h) -> deeds3 t (Got (i, up) a z' v) -> deeds3 t (Then_ true ((i, up), a) (fate3 l')) -> Nat.max f a < Nat.min z z' ->
  a = f /\ l' = l /\ (h = true -> z' <= z) /\ (v = true -> z <= z').
Proof.
  intros Rq N G Th M. pose proof (nth_error_In _ _ N) as I. pose proof (T_put _ _ _ _ _ _ _ Rq I) as P.
  assert (E : a = f). { destruct (Nat.lt_trichotomy a f) as [Q|[Q|Q]]; [exfalso|exact Q|exfalso]; apply no_msg3; [eapply DM_across|eapply DM_inside]; eauto; lia. }
  subst a. split; [reflexivity|]. split; [|split].
  - destruct (Bool.bool_dec l' l) as [Q|Q]; [exact Q|exfalso]. apply No. right. right. right. exists ((i, up), f), (fate3 l), (fate3 l'). split; [exact (T_then_w _ _ _ _ _ _ _ Rq I)|]. split; [exact Th|]. destruct l, l'; try congruence; discriminate.
  - intros ->. destruct (Nat.le_gt_cases z' z) as [Q|Q]; [exact Q|exfalso]. apply no_msg3. eapply DM_long; eauto. lia.
  - intros ->. destruct (Nat.le_gt_cases z z') as [Q|Q]; [exact Q|exfalso]. apply no_msg3. eapply DM_short; eauto.
Qed.
End Real.

(** ** Frames cut otherwise, and the same message *)
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
Definition recut : list cev := say_q 0 x61 qa ++ get_q 0 x61 qa ++ [say_h 0; say_d 0; fin_ 0; come 0 10; CX (XRead AtClient 0 (head_t ++ data_t) (UFrame (FHeaders (blk_ok ++ data_t)))); dec_h 0; CEnd AtClient 0; CDone AtClient 0].
Theorem recut_run : CRun recut (state_ recut). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma recut_else w i : i <> 0 -> said w i (xs recut) = [] /\ heard w i (xs recut) = [].
Proof. intros N. destruct i as [|i]; [now destruct N|]. destruct w; split; reflexivity. Qed.
Definition far_ (up : bool) : nat := if up then 13 else 10.
Lemma recut_put up i e m : In m (msgs up e 0 (full3 recut up i)) -> i = 0 /\ m = (0, far_ up, true, e).
Proof.
  intros I. unfold full3, wrote3 in I. destruct (Nat.eq_dec i 0) as [->|N]; [|rewrite (proj1 (recut_else _ _ N)) in I; destruct up; destruct I]. split; [reflexivity|]. destruct up; vm_compute in I; destruct I as [<-|[]]; reflexivity.
Qed.
Lemma recut_dec who i d fs : Decodes who i (xs recut) d -> d 0 = Some fs -> i = 0 -> who = AtClient -> fs = fst (fst ans).
Proof. intros D E -> ->. destruct (D _ _ E) as (sc & f & I & _). vm_compute in I. repeat (destruct I as [I|I]; [try discriminate I|]); [|destruct I]. injection I as _ <- _. reflexivity. Qed.
Lemma recut_got up i e t1 t2 d m : recut = t1 ++ t2 -> Decodes (rdr up) i (xs recut) d -> In m (msgs up e 0 (place 0 0 d (heard (rdr up) i (xs t1)))) -> i = 0 /\ m = (0, far_ up, true, e).
Proof.
  intros E D I. pose proof (heard_app (rdr up) i (xs t1) (xs t2)) as H. rewrite <- xs_app, <- E in H.
  destruct (Nat.eq_dec i 0) as [->|N]; [split; [reflexivity|]|rewrite (proj2 (recut_else _ _ N)) in H; symmetry in H; apply app_eq_nil in H as [H _]; rewrite H in I; destruct up; destruct I].
  assert (X : exists x, heard (rdr up) 0 (xs recut) = [x] /\ len (fst x) = far_ up /\ exists b, snd x = UFrame (FHeaders b)) by (destruct up; (eexists; split; [vm_compute; reflexivity|]); (split; [reflexivity|eexists; reflexivity])). destruct X as ([txt u] & X & Lx & b & Eu). cbn in Lx, Eu. subst u. rewrite X in H.
  destruct (heard (rdr up) 0 (xs t1)) as [|y l]; [destruct up; destruct I|]. injection H as <- H. symmetry in H. apply app_eq_nil in H as [-> _]. cbn [place] in I. rewrite Lx in I. destruct up; cbn [msgs spans3 stop far_ Nat.add] in I; [destruct I as [<-|[]]; reflexivity|].
  destruct (d 0) as [fs|] eqn:Df; [|destruct I]. rewrite (recut_dec _ _ _ _ D Df eq_refl eq_refl) in I. vm_compute in I. destruct I as [<-|[]]; reflexivity.
Qed.
Lemma recut_asked i f : ~ Unasked_at recut i f.
Proof.
  intros (t1 & (txt & u & fs & t2 & E & _ & _) & H). assert (Q : i = 0 -> False).
  { intros ->. unfold recut, say_q, get_q, say_h, say_d, fin_, come, dec_h in E. cbn [app] in E. do 7 (destruct t1 as [|? t1]; [discriminate E|injection E as <- E]). apply H. eexists. split; [now left|reflexivity]. }
  apply Q. assert (I : In (txt, u) (said AtServer i (xs recut))) by (rewrite E, xs_app; unfold said; rewrite flat_map_app; apply in_or_app; right; cbn; rewrite Nat.eqb_refl; now left). destruct (Nat.eq_dec i 0) as [Z|Z]; [exact Z|]. rewrite (proj1 (recut_else _ _ Z)) in I. destruct I.
Qed.
(** Whose a response is, is settled by its stream. *)
Lemma by_stream t : ~ D_consumption (deeds3 t) /\ (D_attribution (deeds3 t) -> exists i f, Unasked_at t i f).
Proof.
  split.
  - intros (l & a & z & e & p & q & n & n' & _ & _ & M & A & U & N). inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
  - intros [m q n n' M A U N|l a z e p n _ _ M _|m r q q' q0 P|m r q q' P|m r q P]; try (exfalso; inversion P; fail).
    + exfalso. inversion M; subst. inversion A; subst. inversion U; subst. now apply N.
    + inversion M; subst. eauto.
Qed.
Theorem recut_fine : ~ Desync (deeds3 recut).
Proof.
  assert (P : forall l a z e, deeds3 recut (Put l a z e) -> a = 0 /\ z = far_ (snd l) /\ e <> Cut).
  { intros l a z e H. inversion H as [up i f z0 la h _ I|up i f z0 la h _ _ I|up i f z0 _ Rs _ I| | | | | | | |]; subst; cbn [snd]; [| |exfalso; vm_compute in Rs; repeat (destruct Rs as [Rs|Rs]; [discriminate Rs|]); exact Rs];
      apply recut_put in I as (_ & I); injection I as -> -> _ ->; repeat split; discriminate. }
  assert (G : forall l a z v, deeds3 recut (Got l a z v) -> a = 0 /\ z = far_ (snd l)).
  { intros l a z v H. inversion H as [| | | | | | |up i t1 t2 d f z0 la h _ E D I _|up i t1 t2 d f z0 la h _ E D I _| |]; subst; cbn [snd]; apply (recut_got _ _ _ _ _ _ _ E D) in I as (_ & I); injection I as -> -> _ _; auto. }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v H H'|l a z e a' z' v H H' ? ?|l a z e z' H H' ?|l a z z' v H H' ?|l a z z' H H' ?]; apply P in H as (? & ? & Nc); apply G in H' as (? & ?); subst; try lia. now apply Nc.
  - exact (proj1 (by_stream recut) D).
  - destruct (proj2 (by_stream recut) D) as (i & f & U). exact (recut_asked i f U).
  - destruct D as (m & x & y & A & B & N). inversion A as [| | |up i f z la h _ I| | | | | | |]; subst. inversion B as [| | | | | | | | |up' i' t1 t2 d f' z' la' h' _ E D I' _|]; subst. apply recut_put in I as (_ & I). apply (recut_got _ _ _ _ _ _ _ E D) in I' as (_ & I'). injection I as _ _ -> _. injection I' as _ _ -> _. now apply N.
Qed.
Theorem cuts_apart : CRun recut (state_ recut) /\ ~ Core (Cuts3 recut) /\ ~ Desync (deeds3 recut) /\ ~ Cuts_alike recut /\ deeds3 recut (Put (0, false) 0 10 Over) /\ deeds3 recut (Got (0, false) 0 10 true).
Proof.
  split; [exact recut_run|]. split; [refine (cuts_out recut false 0 0 5 0 10 _ _ _ _); [vm_compute; now left|vm_compute; now left|cbn; lia|discriminate]|]. split; [exact recut_fine|]. split; [|split].
  - intros C. discriminate (C false 0 (0, 5) (0, 10) ltac:(vm_compute; now left) ltac:(vm_compute; now left) ltac:(cbn; lia)).
  - refine (T_fin recut false 0 0 10 true true _ _ _); [reflexivity|vm_compute; tauto|vm_compute; now left].
  - refine (T_done recut false 0 (removelast recut) [] (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end) 0 10 true true _ _ _ _ _); [reflexivity|reflexivity| |vm_compute; now left|lia].
    intros [|j] fs E; [injection E as <-|discriminate E]. exists (sec_ 0 blk_ok), None. split; [vm_compute; tauto|reflexivity].
Qed.

(** ** A response that was there before its request *)
(** The server writes its response on the stream first; the client then
    writes the request there, and reads that response as its answer.  Both
    ends read what was sent, and nothing is claimed too soon. *)
Definition ahead1 : list cev := [say_h 0; say_d 0; fin_ 0] ++ say_q 0 x61 qa ++ get_q 0 x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0].
Theorem ahead1_astray : CRun ahead1 (state_ ahead1) /\ (forall w, Sound3 w (xs ahead1)) /\ Prompted ahead1 /\ Unasked_at ahead1 0 0 /\ D_attribution (deeds3 ahead1).
Proof.
  assert (R : CRun ahead1 (state_ ahead1)) by (apply goes_; vm_compute; reflexivity). assert (S : forall w, Sound3 w (xs ahead1)) by (intros []; sound3). assert (P : Prompted ahead1) by (apply promptb_right; vm_compute; reflexivity).
  assert (U : Unasked_at ahead1 0 0) by (exists []; split; [exists head_t, (UFrame (FHeaders blk_ok)), (Some (fst (fst ans))), (tl ahead1); repeat split|intros (x & [] & _)]).
  split; [exact R|]. split; [exact S|]. split; [exact P|]. split; [exact U|].
  apply (DA_none _ (0, false) 0 10 Open_ 0 0); [|lia| |].
  - refine (T_put ahead1 false 0 0 10 true false _ _); [reflexivity|vm_compute; now left].
  - refine (T_unasked ahead1 0 0 10 true false _ _ U); [reflexivity|vm_compute; now left].
  - refine (T_used ahead1 0 ahead1 [] (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end) 0 10 true false 0 _ _ _ _ _); [reflexivity|symmetry; apply app_nil_r| |vm_compute; now left|lia].
    intros [|j] fs E; [injection E as <-|discriminate E]. exists (sec_ 0 blk_ok), None. split; [vm_compute; tauto|reflexivity].
Qed.

(** *** A response made for none, and the answer after it *)
(** The server writes a 103 before it has read anything, then reads the
    request and answers it.  The client passes over the first frame, whose
    type it takes for an unknown one, and reads the answer.  The first
    response is made for none and is not used; the second is made for the
    request.  To ask of the stream as a whole whether there was a response
    before the request would have the answer made for none too. *)
From Stdlib Require String. Import String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Definition blk_h : bytes := [x00; x00; xd8].
Definition hint_t : bytes := [x01; x03] ++ blk_h.
Definition say_hint : cev := CX (XSay AtServer 0 hint_t (UFrame (FHeaders blk_h)) (Some [(HFUri.B ":status", HFUri.B "103")])).
Definition hinted : list cev := [say_hint] ++ say_q 0 x61 qa ++ get_q 0 x61 qa ++ [say_h 0; say_d 0; fin_ 0; come 0 15; CX (XRead AtClient 0 hint_t (UFrame (FUnknown 1 blk_h))); get_h 0;
  CX (XDec AtClient (Deliver (sec_ 0 blk_ok) (fst (fst ans)) None) 1); get_d 0; CEnd AtClient 0; CDone AtClient 0].
(** What was asked of the whole stream before. *)
Definition Unasked_on (t : list cev) (i : nat) : Prop := exists f, Unasked_at t i f.
Theorem hinted_run : CRun hinted (state_ hinted). Proof. apply goes_. vm_compute. reflexivity. Qed.
Theorem hinted_own : Unasked_at hinted 0 0 /\ ~ Unasked_at hinted 0 5 /\ deeds3 hinted (Made_unasked ((0, false), 0)) /\ deeds3 hinted (Made_at ((0, false), 5) ((0, true), 0)) /\ deeds3 hinted (Used ((0, false), 5) 0).
Proof.
  assert (U : Unasked_at hinted 0 0) by (exists []; split; [eexists _, _, _, _; repeat split|intros (x & [] & _)]).
  assert (N : ~ Unasked_at hinted 0 5).
  { refine (early_asked _ _ _ ([say_hint] ++ say_q 0 x61 qa ++ get_q 0 x61 qa) _ _ _).
    - intros x I. vm_compute in I. repeat (destruct I as [<-|I]; [discriminate|]). destruct I.
    - eexists _, _, _, _. split; [reflexivity|]. split; reflexivity.
    - eexists. split; [vm_compute; now left|reflexivity]. }
  split; [exact U|]. split; [exact N|]. split; [|split].
  - refine (T_unasked hinted 0 0 5 false true _ _ U); [reflexivity|vm_compute; now left].
  - refine (T_made hinted 0 5 15 true false _ _ N); [reflexivity|vm_compute; right; now left].
  - refine (T_used hinted 0 hinted [] (fun j => match j with 1 => Some (fst (fst ans)) | _ => None end) 5 15 true false 5 _ _ _ _ _); [reflexivity|symmetry; apply app_nil_r| |vm_compute; now left|lia].
    intros [|[|j]] fs E; try discriminate E. injection E as <-. exists (sec_ 0 blk_ok), None. split; [vm_compute; tauto|reflexivity].
Qed.
