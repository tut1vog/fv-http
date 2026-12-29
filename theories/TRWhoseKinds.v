(** * SD-2.0: grounds for whose a response is, by version (SD2-F38)

    What stands before a server and speaks HTTP/1.1 takes the [n]th response
    for the [n]th request ([Takes1]); in HTTP/2 and HTTP/3 it takes a
    response for the request on its stream ([Takes_]).
    - [takes1_ok], [takes2_ok], [takes3_ok]: these are such rules as
      [TRWhose] asks for.
    - [first1], [first2]: in every execution over HTTP/1.1 or HTTP/2 a
      response is in sight only where its request had been sent.  So whose
      it is, by the intermediary's own records, is settled before it can be
      given.  Over HTTP/3 a response may be in sight before
      ([not_first3]); but one that was made for a request on its stream may
      not, where both ends read alike ([due_asked3]).
    - [true2], [told2]; [true3], [told3]: on HTTP/2 the rule is what the
      connection says.  On HTTP/3 it says no more than the rule; and as
      much, where both ends read alike and no response was begun before
      its request ([Turn_up]). *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH3Control HFH3Transport HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXBack HFXBackH1 HFXBackH2 HFXBackH3 HFXH3Free HFXH3Life TRSafe TRCommon TROrigin TRStreams TRVia2 TRConn3 TRCross TRTalk TRBack TRBackKinds TRWhose.
From FvHttp Require HFHpack HFXBackEx.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".

Definition Takes1 (l : list qinst) (r : rsp1) (a : qinst) : Prop := nth_error l (r1_for r) = Some a.
Definition Takes_ (l : list request2) (r : response2) (a : request2) : Prop := In a l /\ q2_stream a = p2_stream r.

Lemma qinsts_len : forall qs us i a, length qs = length us -> length (qinsts i a qs us) = length qs.
Proof. induction qs as [|q qs IH]; intros [|u us] i a L; try discriminate L; [reflexivity|]. cbn [qinsts length]. f_equal. apply IH. now injection L. Qed.
Section One.
Variables (cu : ccfg) (su : scfg).
Theorem takes1_ok : Takes_ok (h1_back cu su) Takes1.
Proof. constructor; [intros l l' r a N; exact (HFXProxy.nth_kept _ _ _ _ N)|unfold Takes1; intros; congruence]. Qed.
Theorem first1 : Asked_first (h1_back cu su) Takes1.
Proof.
  intros l [k s] r C (N & _). apply conn_h1 in C. rewrite asks_h1. destruct (begun_sent _ _ _ _ _ C) as (us & L & E & _).
  assert (Lt : r1_for r < length (begun l)) by (rewrite E, qinsts_len by exact L; apply nth_error_Some; cbn [fst] in N; congruence).
  destruct (nth_error (begun l) (r1_for r)) as [a|] eqn:Na; [|apply nth_error_None in Na; lia]. exists a. split; [exact (nth_error_In _ _ Na)|exact Na].
Qed.
End One.
Section Two.
Variables (F : front) (d0 : f_st F) (pol : HFHpack.policy) (limit : Z).
Local Abbreviation B := (h2_back pol limit).
Variable G : plan F B.
Theorem takes2_ok : Takes_ok B Takes_.
Proof. constructor; [intros l l' r a [I E]; split; [apply in_or_app; auto|exact E]|]. intros l s r a a' _ [_ E] [_ E']. cbn. congruence. Qed.
Theorem first2 : Asked_first B Takes_.
Proof. intros l s r C S. destruct (shown2_asked _ _ _ _ _ C S) as (a & I & E). exists a. split; [exact I|split; [exact I|exact E]]. Qed.
Lemma rec2 t s h o : BRun G d0 t s -> (Whose F B Takes_ t h o <-> SentB F B (req_at : _ -> @spot line2) t (tk_conn h) (req_at (p2_stream (tk_rs h), 0)) o).
Proof.
  intros R. split.
  - intros (x & I & C & [_ E] & O). exists x. split; [exact I|]. split; [exact C|]. split; [cbn; now rewrite E|exact O].
  - intros (x & I & C & E & O). exists x. split; [exact I|]. split; [exact C|]. split; [|exact O]. split; [|unfold req_at in E; cbn in E; congruence]. rewrite <- (sends_asked _ _ _ _ _ _ _ R). apply in_map, filter_In. split; [exact I|now apply Nat.eqb_eq].
Qed.
Theorem true2 t s : BRun G d0 t s -> True_to F B Takes_ Conn2 req_at rsp_at t.
Proof. intros R k h o N W. exact (proj2 (for_two _ _ _ _ _ _ _ _ _ _ R N) (proj1 (rec2 _ _ _ _ R) W)). Qed.
Theorem told2 t s : BRun G d0 t s -> Told_by F B Takes_ Conn2 req_at rsp_at t.
Proof. intros R k h o N W. exact (proj2 (rec2 _ _ _ _ R) (proj1 (for_two _ _ _ _ _ _ _ _ _ _ R N) W)). Qed.
End Two.
Section Three.
Variables (F : front) (d0 : f_st F).
Local Abbreviation B := h3_back.
Variable G : plan F B.
Theorem takes3_ok : Takes_ok B Takes_.
Proof. constructor; [intros l l' r a [I E]; split; [apply in_or_app; auto|exact E]|]. intros l s r a a' _ [_ E] [_ E']. cbn. congruence. Qed.
Theorem not_first3 : ~ Asked_first B Takes_.
Proof. intros A. destruct HFXBackEx.unasked as (s & C & S & E). destruct (A _ _ _ C S) as (a & I & _). rewrite E in I. destruct I. Qed.
Lemma rec3 t s h o : BRun G d0 t s -> (Whose F B Takes_ t h o <-> SentB F B req_at3 t (tk_conn h) (req_at3 (p2_stream (tk_rs h), 0)) o).
Proof.
  intros R. split.
  - intros (x & I & C & [_ E] & O). exists x. split; [exact I|]. split; [exact C|]. split; [cbn; now rewrite E|exact O].
  - intros (x & I & C & E & O). exists x. split; [exact I|]. split; [exact C|]. split; [|exact O]. split; [|unfold req_at3 in E; cbn in E; congruence]. rewrite <- (sends_asked _ _ _ _ _ _ _ R). apply in_map, filter_In. split; [exact I|now apply Nat.eqb_eq].
Qed.
Definition Alike_up (t : list (bev F B)) : Prop := forall c w, Sound3 w (ups_b c t).
(** Its server had something of the request before it began the response. *)
Definition Turn_up (t : list (bev F B)) : Prop := forall c, In_turn (map CX (ups_b c t)).
Theorem true3 t s : BRun G d0 t s -> Alike_up t -> Turn_up t -> True_to F B Takes_ Up3_ req_at3 rsp_at3 t.
Proof.
  intros R Sd Tn k h o N W. refine (proj2 (for_three _ _ _ _ _ _ _ _ R N (Sd _) (Tn _ _ _ _)) (proj1 (rec3 _ _ _ _ R) W)). destruct (pick_before _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & _ & _ & _ & b & _ & (Rq & _)). exact (proj1 (Nat.eqb_eq _ _) Rq).
Qed.
Theorem told3 t s : BRun G d0 t s -> Told_by F B Takes_ Up3_ req_at3 rsp_at3 t.
Proof. intros R k h o N W. exact (proj2 (rec3 _ _ _ _ R) (three_rec F t h o W)). Qed.
End Three.
(** A response that is made for a request on its stream is in sight only
    after that request was asked: its server had read a frame of the request
    before it began the response, and the client had written it. *)
Theorem due_asked3 : Due_asked h3_back Takes_ Up3_ rsp_at3 (fun l => forall w, Sound3 w l).
Proof.
  intros l l' s s' r q C C2 Sd (Rq & d & e & _ & _ & I) A. apply conn_h3 in C, C2. destruct (xrun_c _ _ C2) as [CR X]. unfold Up3_ in A.
  apply conn3_answers in A as (i & f & z & la & h & Rq' & Sp & E & _ & Nu). injection E as Ei Ef. subst i f.
  destruct (made_asked _ _ _ _ _ _ Sp Nu) as (t1 & (txt & u & fs & t2 & E & M & Lf) & (x & Ix & Mx)). pose proof X as X1. rewrite E, xs_app in X1. change (xs (CX (XSay AtServer (p2_stream r) txt u fs) :: t2)) with (XSay AtServer (p2_stream r) txt u fs :: xs t2) in X1.
  assert (Hd : In x (heard AtServer (p2_stream r) l)).
  { apply app_eq_app in X1 as (y & [[P Q]|[P Q]]).
    - exfalso. destruct (begins_place _ _ _ _ _ _ _ I) as (z' & la' & h' & J). apply spans_at in J as (z2 & p & J). apply place_at in J as (l1 & txt' & u' & l2 & J & _ & F). cbn in F.
      assert (Ne : txt' <> []).
      { destruct (Sd AtServer) as [[Hh _] Nz]. apply (Nz (p2_stream r) (txt', u')). rewrite <- (firstn_skipn (len (heard (opposite AtServer) (p2_stream r) (l ++ l'))) (said AtServer (p2_stream r) (l ++ l'))), <- Hh. apply in_or_app. left. cbn [opposite]. rewrite heard_app. apply in_or_app. left. rewrite J. apply in_or_app. right. now left. }
      destruct (read_octets _ _ AtServer (p2_stream r) C) as (y' & Y). cbn [opposite] in Y. rewrite J in Y. rewrite P, said_app, octets_app, length_app, Y, octets_app, !length_app in Lf. cbn [octets flat_map fst] in Lf. rewrite length_app in Lf. destruct txt'; [now destruct Ne|cbn in Lf; lia].
    - rewrite P, heard_app. apply in_or_app. now left. }
  assert (W : written_on (p2_stream r) l = true).
  { assert (Cl : In x (said AtClient (p2_stream r) l)).
    { destruct (read_octets _ _ AtClient (p2_stream r) C) as (y' & Y). cbn [opposite] in Y. destruct (Sd AtClient) as [[Hh _] Nz]. specialize (Hh (p2_stream r)). cbn [opposite] in Hh.
      pose proof (firstn_skipn (len (heard AtServer (p2_stream r) (l ++ l'))) (said AtClient (p2_stream r) (l ++ l'))) as K. rewrite <- Hh, heard_app, said_app, <- app_assoc in K. apply app_eq_app in K as (k & [[P Q]|[P Q]]).
      - destruct k as [|y k]; [rewrite app_nil_r in P; now rewrite <- P|]. exfalso. assert (Ny : fst y <> []) by (apply (Nz (p2_stream r)); rewrite said_app, Q; apply in_or_app; right; now left).
        apply (f_equal (fun v : bytes => len v)) in Y. cbv beta in Y. rewrite P, octets_app, !length_app in Y. cbn [octets flat_map] in Y. rewrite length_app in Y. destruct y as [yt yu]. cbn [fst] in Y, Ny. destruct yt as [|b0 w0]; [now destruct Ny|]. cbn [length app] in Y. lia.
      - rewrite P. apply in_or_app. now left. }
    apply existsb_exists. exists x. split; [exact Cl|exact Mx]. }
  destruct (h3_all_asked _ _ Rq W) as (a & Ia & Ea). exists a. split; [exact Ia|]. split; [exact Ia|exact Ea].
Qed.
