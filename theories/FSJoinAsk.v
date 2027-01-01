(** * FS-S10-C: SD 2.2 through an intermediary: which request a response
      is judged by, and what its text is (S10-C07, S10-C08)

    Which request.  [FSCandAsk.numbered_run] had a premise: the server
    answers no idle connection.  It is not needed:
    - [back_any]: in every execution of the standard reading, a 408 to an
      idle connection included, the octets of a response were made at the
      request with its number, or at none, and then its entry is one of an
      idle connection.  [numbered_any]: so [Numbered] holds of them all;
    - [idled_last], [unasked_over]: after such an entry the server comes
      upon no other request.  So in the model none is counted wrong after
      it.  A program that goes on has to show [Numbered] by itself;
    - [Unasked], [Method_open]: the response was made at no request, so
      there is no method it can be judged by, whatever request of that
      number the client may have begun since.  [unasked_open]: while there
      is none of that number, it is neither whole nor given up, and an end
      there is not settled, also after the shut;
    - [none_used]: an octet on record as made for no request, and used
      for one, is a desync on a connection of any version, and so for the
      whole ([FSJoin.join_is]).

    Through an intermediary:
    - [own_sound]: an octet that the intermediary made itself is not taken
      from a wrong one;
    - [client_side]: the end of a response to the client depends on that
      connection alone.  The method is that of the client's request, not
      of the one that was sent upstream for it, nor is the number.

    What the text is.  Of a text that does not end itself there are three:
    - [Close_ended]: it ends with the connection; [Ill_formed]: it is no
      response by the strict grammar; and one of which the header section
      is not all written: not [Headed].
    - [no_ill]: none is ill formed in an execution;
      [ill_as_close]: but by the rule of the ends alone one that is would
      be taken for the second kind.  So with texts of other programs the
      format has to be looked at first;
    - [read_headed], [cut_head_unread]: nobody ends a response in its
      header section: what a client reads or passes over has it all;
    - [Audited]: what a report has to say beside [Safe]: no text is ill
      formed, and no response that the client ended early is without its
      request.  [run_audited]: of an execution of the model only the
      second is to be shown, and so of each HTTP/1.1 connection of an
      intermediary ([join_audited], [join_audited_up]).
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRMade1.
From FvHttp Require Import Bytes Spec SpRun Response RRole HFOctets HFServerRead HFClientRead HFGiven HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRLine TRBook TRSafe TRNumber TRSettled TRHop TRBind TRCommon TROrigin TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRLink HSDInterp HSDUnasked HSDBound HSDHop HSDStraight FSEnd FSEndEx FSCand FSCandSide FSCandState FSCandAsk TRTalk TRLinks FSJoin.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Which request, with idle connections answered *)
Theorem idled_last c d t b : XRun c d t b -> forall j m, nth_error (s_log (snd b)) j = Some (Idled m) -> S j = len (s_log (snd b)) /\ s_mode (snd b) = Halted.
Proof.
  induction 1 as [|t b e b' X IH S1]; [intros [|j] m N; discriminate N|]. intros j m N. destruct S1 as (O & -> & F). destruct b as [k s]. cbn [fst snd] in *. unfold Occurs in O. cbn [fst snd] in O.
  assert (Same : s_log (sapply e s) = s_log s -> (s_mode s = Halted -> s_mode (sapply e s) = Halted) -> S j = len (s_log (sapply e s)) /\ s_mode (sapply e s) = Halted).
  { intros E M. unfold xapply in N. cbn [snd] in N. rewrite E in N |- *. destruct (IH _ _ N) as [A B]. auto. }
  unfold xapply. cbn [snd]. destruct e; cbn [server_ev] in O; try (apply Same; [reflexivity|cbn; auto]; fail); try (apply Same; [reflexivity|cbn; try destruct cl; auto]; fail).
  - destruct O as ((_ & Rd & _) & _). unfold xapply in N. cbn [snd sapply s_log s_mode] in *. destruct (Nat.lt_ge_cases j (len (s_log s))) as [L|L].
    + rewrite nth_error_app1 in N by exact L. destruct (IH _ _ N) as [_ M]. rewrite M in Rd. destruct (reads_from _ _ _ _ _ _ _ _ Rd) as [Q|(q & Q)]; discriminate Q.
    + rewrite nth_error_app2 in N by exact L. rewrite length_app. cbn. destruct (j - len (s_log s)) as [|z] eqn:Z; [|destruct z; discriminate N]. injection N as ->. split; [lia|]. exact (reads_idle _ _ _ _ _ _ _ _ Rd).
  - apply Same; [reflexivity|]. destruct O as ((_ & M & _) & _). intros H. rewrite M in H. discriminate H.
  - apply Same; [reflexivity|]. cbn. destruct O as ((_ & [(M & _)|(_ & _ & ->)]) & _); [intros H; rewrite M in H; discriminate H|reflexivity].
Qed.

(** As [HSDHop.run_back], and no premise on idle connections. *)
Theorem back_any c d t b : XRun c d t b -> forall g, In g (gens t) ->
  (exists a n y, nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ nth_error (begun t) (ri_group g) = Some y /\ qi_at y = a) \/
  nth_error (bk_back (book_of t)) (ri_at g) = Some None /\ exists m, nth_error (s_log (snd b)) (ri_group g) = Some (Idled m).
Proof.
  induction 1 as [|t b e b' X IH S1]; intros g I; [destruct I|].
  pose proof (XR_step _ _ _ _ _ _ X S1) as X'.
  pose proof (xrun_state _ _ _ _ X) as Eb. subst b. pose proof (run_bi _ _ _ _ X) as Bi. pose proof (run_ni _ _ _ _ X) as Ni.
  pose proof (proj2 (run_std c d _ _) X) as R. pose proof (solid_std d) as So.
  assert (Lb : forall j y, nth_error (begun t) j = Some y -> nth_error (begun (t ++ [e])) j = Some y) by (intros j y N; rewrite begun_snoc, nth_error_app1 by (apply nth_error_Some; congruence); exact N).
  assert (Lgm : forall j a, nth_error (s_log (snd (replay t))) j = Some a -> nth_error (s_log (snd b')) j = Some a).
  { intros j a N. destruct (xstep_log _ _ _ _ _ S1) as [E|(x & E)]; rewrite E; [exact N|]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact N. }
  unfold gens in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I].
  - assert (Kp : forall x, nth_error (bk_back (book_of t)) (ri_at g) = Some x -> nth_error (bk_back (book_of (t ++ [e]))) (ri_at g) = Some x).
    { intros x Nb. destruct (back_more t [e]) as (z & ->). rewrite nth_error_app1; [exact Nb|]. apply nth_error_Some. congruence. }
    destruct (IH g I) as [(a & n & y & Nb & Ny & Ay)|(Nb & m & Nm)]; [left; exists a, n, y; split; [exact (Kp _ Nb)|]; split; [exact (Lb _ _ Ny)|exact Ay]|right; split; [exact (Kp _ Nb)|exists m; exact (Lgm _ _ Nm)]].
  - cbn [flat_map] in I. rewrite app_nil_r in I.
    (* a label at entry [j] that is about its own request *)
    assert (At : forall j, j < len (s_log (snd (replay t))) -> nth_error (bk_ent (book_of t)) j <> Some None ->
      exists a n y, rest_ (book_of t) (nth j (bk_ent (book_of t)) None) = Some (a, n) /\ nth_error (begun t) j = Some y /\ qi_at y = a).
    { intros j L Nn. rewrite <- (bi_ent _ _ Bi) in L. destruct (nth_error (bk_ent (book_of t)) j) as [oo|] eqn:N; [|apply nth_error_None in N; lia].
      destruct oo as [o|]; [|destruct (Nn eq_refl)]. pose proof (ni_idx _ _ _ Ni _ _ N) as ->. pose proof (bi_some _ _ Bi _ _ N) as Lo.
      destruct (nth_error (bk_got (book_of t)) j) as [[[a n] f]|] eqn:G; [|apply nth_error_None in G; lia].
      destruct (ni_pos _ _ _ Ni _ _ _ _ G) as (y & Ny & Ay). exists a, n, y. rewrite (nth_error_nth _ _ None N). cbn [rest_]. rewrite G. auto. }
    destruct S1 as (O & _ & F). unfold Occurs in O.
    destruct e; cbn [ev_gens server_ev] in I, O; try (destruct I; fail); cbn [xfacts] in F.
    + destruct F as (_ & Ei & Eg & en1 & Ne1 & _). pose proof I as I0. rewrite Eg in I0. apply insts_in in I0 as (Gi & _). rewrite Gi.
      assert (Nn : nth_error (bk_ent (book_of t)) i <> Some None \/ nth_error (bk_ent (book_of t)) i = Some None).
      { destruct (nth_error (bk_ent (book_of t)) i) as [[o|]|]; [left; discriminate|now right|left; discriminate]. }
      destruct Nn as [Nn|N0].
      2: { right. destruct (bi_none _ _ Bi _ N0) as (m & Em). split; [|exists m; exact (Lgm _ _ Em)].
        rewrite (back_new _ _ _ _ _ (nth i (bk_ent (book_of t)) None) gs _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) I), (nth_error_nth _ _ None N0). reflexivity. }
      left. destruct (At i ltac:(apply nth_error_Some; congruence) Nn) as (a & n & y & Ra & Ny & Ay). exists a, n, y.
      rewrite (back_new _ _ _ _ _ (nth i (bk_ent (book_of t)) None) gs _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) I), Ra. auto.
    + destruct F as (_ & Ei & Eg & en1 & Ne1 & _). pose proof I as I0. rewrite Eg in I0. apply insts_in in I0 as (Gi & _). rewrite Gi.
      assert (Nn : nth_error (bk_ent (book_of t)) i <> Some None).
      { intros N. destruct (bi_none _ _ Bi _ N) as (m & Em). destruct O as ((_ & _ & a & Na & _ & Rp & _) & _). rewrite <- Ei, Em in Na. injection Na as <-. exact (idled_not_tunnel _ _ _ Rp). }
      left. destruct (At i ltac:(apply nth_error_Some; congruence) Nn) as (a & n & y & Ra & Ny & Ay). exists a, n, y.
      rewrite (back_new _ _ _ _ _ (nth i (bk_ent (book_of t)) None) gs _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) I), Ra. auto.
    + left. destruct I as [<-|[]]. destruct F as (_ & Gg & Ed & _ & _ & q & M & _). destruct (ni_body _ _ _ Ni q M) as (Lg & _). rewrite <- (bi_ent _ _ Bi) in Ed.
      destruct (nth_error (bk_got (book_of t)) (len (bk_ent (book_of t)))) as [[[a n] f]|] eqn:G; [|apply nth_error_None in G; lia].
      destruct (ni_pos _ _ _ Ni _ _ _ _ G) as (y & Ny & Ay). exists a, n, y. rewrite Gg, Ed. split; [|split; [exact (Lb _ _ Ny)|exact Ay]].
      rewrite (back_new _ _ _ _ _ (Some (len (bk_got (book_of t)) - 1)) [g0] _ X' ltac:(rewrite book_snoc; destruct (book_of t); reflexivity) (or_introl eq_refl)).
      cbn [rest_]. replace (len (bk_got (book_of t)) - 1) with (len (bk_ent (book_of t))) by lia. rewrite G. reflexivity.
Qed.


Theorem numbered_any c d t b : XRun c d t b -> Numbered t.
Proof. intros X g a n I B. destruct (back_any _ _ _ _ X g I) as [(a' & n' & y & B' & Y & A)|(B' & _)]; [rewrite B in B'; injection B' as <- _; eauto|congruence]. Qed.
(** Made at no request. *)
Definition Unasked (t : list xev) (g : HFXRun.rinst) : Prop := nth_error (bk_back (book_of t)) (ri_at g) = Some None.
Theorem ask_any c d t b g : XRun c d t b -> In g (gens t) -> (exists y a n, nth_error (begun t) (ri_group g) = Some y /\ nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ qi_at y = a) \/ Unasked t g.
Proof. intros X I. destruct (back_any _ _ _ _ X g I) as [(a & n & y & B & Y & A)|(B & _)]; [left; exists y, a, n; auto|now right]. Qed.
Theorem unasked_over c d t t' b b' g : XRun c d t b -> XRun c d (t ++ t') b' -> In g (gens t) -> Unasked t g -> S (ri_group g) = len (s_log (snd b)) /\ s_log (snd b') = s_log (snd b).
Proof.
  intros X X' I U. destruct (back_any _ _ _ _ X g I) as [(a & n & y & B & _)|(_ & m & N)]; [unfold Unasked in U; congruence|]. destruct (idled_last _ _ _ _ X _ _ N) as [L _]. split; [exact L|].
  revert b' X'. induction t' as [|e t' IH] using rev_ind; intros b' X'; [rewrite app_nil_r in X'; rewrite (xrun_state _ _ _ _ X), (xrun_state _ _ _ _ X'); reflexivity|].
  rewrite app_assoc in X'. inversion X' as [E|t0 b0 e0 b1 X0 S1 E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> ->]. subst b1. pose proof (IH _ X0) as E0.
  destruct (xstep_log _ _ _ _ _ S1) as [E|(x & E)]; [congruence|]. rewrite E0 in E. assert (N' : nth_error (s_log (snd b')) (ri_group g) = Some (Idled m)) by (rewrite E, nth_error_app1 by (apply nth_error_Some; congruence); exact N).
  destruct (idled_last _ _ _ _ X' _ _ N') as [L' _]. rewrite E, length_app in L'. cbn in L'. lia.
Qed.
(** No method: neither whole nor given up, and nothing is settled by the shut. *)
Theorem unasked_open t g : nth_error (begun t) (ri_group g) = None -> ~ Is_whole by_request t g /\ ~ Is_cut by_request t g /\ (Ended_here t g -> Framed g -> Unsettled t).
Proof.
  intros N. assert (W : ~ Is_whole by_request t g) by (intros (y & Y & _); congruence). assert (C : ~ Is_cut by_request t g) by (intros (y & Y & _); congruence). split; [exact W|]. split; [exact C|].
  intros E Fr. exists g. split; [exact E|]. intros [L|[_ [F|[F|F]]]]; [destruct E as (? & ? & ? & ? & ? & _ & _ & L'); lia|now apply F|now apply W|now apply C].
Qed.
(** Of any version: what was made for none and is used is a desync. *)
Theorem none_used {L X} (s : side L X) x p n : Fair s -> s_takes s x p n -> s_none s x p -> Desync_on s.
Proof. intros F T Z. apply (side_desync _ F). left. unfold Acts_of. apply (acts_desync _ _ _ _ (f_plain _ F)). right. exists x, p, n. split; [exact T|now left]. Qed.

(** ** Through an intermediary *)
Section Link.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
(** Of an octet of its own nothing wrong is said of where it is from. *)
Theorem own_sound t x p : JRun a b t -> Rec_of a b t x p (Some []) -> forall c y p', ~ drew_ a b t x p c y p'.
Proof. intros R O c y p' (l & Rl & I). pose proof (rec_one _ _ La _ _ _ _ _ R O Rl) as E. injection E as <-. destruct I. Qed.
(** What the client's connection says is the same, whatever was done
    upstream, and for which request there. *)
Theorem client_side t t' : dn a b t = dn a b t' -> g_side a (dn a b t) = g_side a (dn a b t').
Proof. now intros ->. Qed.
End Link.

(** ** What the text is *)
Definition Close_ended (g : HFXRun.rinst) : Prop := ~ Framed g /\ exists m, ByClose rstrict m (ri_text g) (ri_rsp g).
Definition Ill_formed (g : HFXRun.rinst) : Prop := ~ Framed g /\ ~ exists m, ByClose rstrict m (ri_text g) (ri_rsp g).
Theorem no_ill r c d t b g : QARead.Run r c d t b -> In g (gens t) -> ~ Ill_formed g.
Proof. intros R I [N1 N2]. destruct (formed _ _ _ _ _ _ R I) as [F|F]; auto. Qed.
(** The rule of the ends does not look at the format. *)
Theorem ill_as_close t g : Ill_formed g -> In XsShut t -> ri_at g < wrote_ t -> Bound2 t g (Nat.min (stop g) (wrote_ t)) TRCommon.Whole.
Proof. intros [N _] S L. exact (B_close _ _ N S L). Qed.
Definition only_x : bytes := String.list_byte_of_string (String.String (Ascii.ascii_of_nat 120) String.EmptyString).
Definition junk : HFXRun.rinst := mkRinst 0 0 (mkResponse (1, 1) 200 [] [] [] []) only_x 0.
Theorem junk_ill : Ill_formed junk.
Proof.
  assert (Hd : forall ver st rs fs x1, ~ RHead rstrict only_x ver st rs fs x1).
  { intros ver st rs fs x1 H. inversion H as [x c x2 v s r f x3 P]; subst. vm_compute in P. discriminate P. }
  split; [intros (m & k & F)|intros (m & minor & st & rs & fs & h & H & _)].
  - destruct (F true) as (_ & G). specialize (G []). change (ri_text junk ++ []) with only_x in G. inversion G as [x maj minor st rs fs x1 body tr x0 c0 c1 H]; subst. exact (Hd _ _ _ _ _ H).
  - exact (Hd _ _ _ _ _ H).
Qed.
(** *** The header section *)
Definition Headed (x : bytes) : Prop := exists ver st rs fs x1, RHead rlenient x ver st rs fs x1.
Lemma rbody_tail eof m st minor fs x b tr x' c : RBody (rp_base rlenient) eof m st minor fs x b tr x' c -> exists v, x = v ++ x'.
Proof. intros H. inversion H; subst; try (now exists []); try (exists b; now rewrite app_nil_r). match goal with Q : Body _ _ _ _ _ _ _ _ |- _ => destruct (body_cut _ _ _ _ _ _ _ _ Q) as (u & -> & _); eauto end. Qed.
Lemma headed_cut x ver st rs fs x1 v x' : RHead rlenient x ver st rs fs x1 -> x1 = v ++ x' -> exists w, x = w ++ x' /\ Headed w.
Proof. intros H ->. destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & E & _ & G). exists (u ++ v). split; [now rewrite <- app_assoc|]. exists ver, st, rs, fs, v. apply G. Qed.
Lemma in_tail r c d t b : QARead.Run r c d t b -> exists v, c_all (fst b) = v ++ c_in (fst b).
Proof.
  induction 1 as [|t [k s] e b' R (v & IH) (_ & -> & _)]; [now exists []|]. cbn [fst snd xapply] in *. assert (Sk : forall n, exists v', c_all k = v' ++ skipn n (c_in k)) by (intros n; exists (v ++ firstn n (c_in k)); now rewrite <- app_assoc, firstn_skipn).
  destruct e; cbn [kapply with_mode c_all c_in]; try (now exists v); try apply Sk. exists v. now rewrite IH, app_assoc.
Qed.
Theorem read_headed r c d t b i a z f s : Solid r -> QARead.Run r c d t b -> In (i, a, z, f, s) (files_ t) -> Headed (firstn (z - a) (skipn a (outs ToClient t))).
Proof.
  intros So R. revert i a z f s. induction R as [|t b e b' R IH S1]; intros i a z f s I; [destruct I|]. unfold files_ in I. rewrite flat_map_app in I. cbn [flat_map] in I. rewrite app_nil_r in I.
  assert (Eo : outs ToClient (t ++ [e]) = outs ToClient t ++ put ToClient e) by (unfold outs; rewrite flat_map_app; cbn; now rewrite app_nil_r).
  assert (Keep : forall y w, outs ToClient t = y ++ w -> z <= len y -> firstn (z - a) (skipn a (outs ToClient (t ++ [e]))) = firstn (z - a) (skipn a y)).
  { intros y w E L. rewrite Eo, E, <- app_assoc, skipn_app, firstn_app. replace (z - a - len (skipn a y)) with 0 by (rewrite length_skipn; lia). cbn. apply app_nil_r. }
  apply in_app_or in I as [I|I].
  - pose proof (file_out _ _ _ _ _ _ _ _ _ _ R I) as L. rewrite (Keep _ [] (eq_sym (app_nil_r _)) L). exact (IH _ _ _ _ _ I).
  - destruct b as [k s0]. destruct (in_tail _ _ _ _ _ R) as (v & Ev). destruct (proj2 (QAKeep.both_begin _ _ _ _ _ R)) as (w & B). pose proof (QAKeep.state_outs _ _ _ ToClient _ _ R) as Es. cbn in Ev, B, Es. rewrite Es in B.
    assert (Pk : kpos k = len v) by (unfold kpos; rewrite Ev, length_app; lia). destruct S1 as (O & _ & Fa). unfold QARead.Asks in O. cbn [fst snd] in O.
    assert (Fin : forall ver st rs fs x1 v1, a = kpos k -> z <= len (c_all k) -> RHead rlenient (c_in k) ver st rs fs x1 -> x1 = v1 ++ skipn (z - a) (c_in k) -> Headed (firstn (z - a) (skipn a (outs ToClient (t ++ [e]))))).
    { intros ver st rs fs x1 v1 Ea Lz H E. rewrite (Keep _ _ B Lz), Ev, Ea, Pk, (skipn_cut v _ _ eq_refl). destruct (headed_cut _ _ _ _ _ _ _ _ H E) as (u & Eu & Hu). rewrite Ea, Pk in Eu.
      rewrite <- (firstn_skipn (z - len v) (c_in k)) in Eu at 1. apply app_inv_tail in Eu as ->. exact Hu. }
    destruct e; cbn [ev_files] in I; try (destruct I; fail); destruct I as [[= <- <- <- <- _]|[]]; cbn [server_ev KOccurs xfacts fst snd] in O, Fa.
    + destruct O as ((_ & q & os & ck & _ & Cs & _) & _), Fa as (_ & Ea & Lz & _). inversion Cs as [r1 x' c1 Rs| | | | |]; subst r1 x' c1. inversion Rs as [x maj minor st rs fs x1 body tr x0 c0 c2 H Mj Bd Cn]; subst. destruct (rbody_tail _ _ _ _ _ _ _ _ _ _ Bd) as (v1 & E1). exact (Fin _ _ _ _ _ _ eq_refl (proj2 Lz) H E1).
    + destruct O as ((_ & q & os & _ & _ & (minor & rs & fs & x1 & b0 & tr & H & Bd & _) & _) & _), Fa as (_ & Ea & Lz & _). destruct (rbody_tail _ _ _ _ _ _ _ _ _ _ Bd) as (v1 & E1). exact (Fin _ _ _ _ _ _ Ea (proj2 Lz) H E1).
Qed.
(** What is written of a response is at its place. *)
Lemma tile_text a l m : Tiles a l -> In m l -> exists u v, texts l = u ++ mi_text m ++ v /\ a + len u = mi_at m.
Proof.
  revert a. induction l as [|x l IH]; intros a T I; [destruct I|]. destruct T as [E T]. change (texts (x :: l)) with (mi_text x ++ texts l). destruct I as [->|I]; [exists [], (texts l); cbn; split; [reflexivity|lia]|].
  destruct (IH _ T I) as (u & v & -> & L). exists (mi_text x ++ u), v. rewrite <- app_assoc. split; [reflexivity|]. unfold mi_end in L. rewrite length_app. lia.
Qed.
Lemma put_is r c d t b g : QARead.Run r c d t b -> In g (gens t) -> ri_at g < wrote_ t < stop g -> firstn (wrote_ t - ri_at g) (skipn (ri_at g) (outs ToClient t)) = put_of t g.
Proof.
  intros R I L. destruct (QAKeep.mades_lie _ _ _ ToClient _ _ R) as [T Tx]. assert (E : mades ToClient t = map IRsp (gens t)) by (unfold mades, gens; clear; induction t as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite E in *.
  destruct (tile_text _ _ _ T (in_map IRsp _ _ I)) as (u & v & Eu & Lu). cbn [mi_text mi_at Nat.add] in Eu, Lu. rewrite Eu in Tx.
  assert (Ep : firstn (wrote_ t) (outs ToClient t ++ to_go ToClient b) = outs ToClient t) by (unfold wrote_; rewrite firstn_app, firstn_all, Nat.sub_diag; cbn; apply app_nil_r).
  rewrite <- Ep, <- Tx, firstn_skipn_comm. replace (ri_at g + (wrote_ t - ri_at g)) with (wrote_ t) by lia. rewrite firstn_firstn, Nat.min_id.
  rewrite skipn_firstn_comm, (skipn_cut u _ _ (eq_sym Lu)). unfold put_of. rewrite firstn_app. replace (wrote_ t - ri_at g - len (ri_text g)) with 0 by (unfold stop in L; lia). cbn. apply app_nil_r.
Qed.
Theorem cut_head_unread r c d t b g : Solid r -> QARead.Run r c d t b -> Ended_here t g -> Headed (put_of t g).
Proof. intros So R (l & s & i & f & s' & I & K & L). rewrite <- (put_is _ _ _ _ _ _ R (gives_in _ _ _ _ I) L). exact (read_headed _ _ _ _ _ _ _ _ _ _ So R K). Qed.

(** ** What a report has to say besides *)
Definition Method_open (t : list xev) : Prop := exists g, Ended_here t g /\ Framed g /\ Unasked t g.
Definition Audited (t : list xev) : Prop := (forall g, In g (gens t) -> ~ Ill_formed g) /\ (forall g, Ended_here t g -> Headed (put_of t g)) /\ Numbered t /\ ~ Method_open t.
Theorem run_audited c d t b : XRun c d t b -> (Audited t <-> ~ Method_open t).
Proof.
  intros X. pose proof (proj2 (run_std c d _ _) X) as R. split; [now intros (_ & _ & _ & N)|]. intros N. split; [intros g I; exact (no_ill _ _ _ _ _ _ R I)|]. split; [intros g E; exact (cut_head_unread _ _ _ _ _ _ (solid_std d) R E)|]. split; [exact (numbered_any _ _ _ _ X)|exact N].
Qed.
Corollary idled_audited c d t b : XRun c d t b -> ServerIdled t -> Audited t.
Proof.
  intros X Si. apply (run_audited _ _ _ _ X). intros (g & E & _ & U). destruct E as (l & s & i & f & s' & I & _). destruct (ask_there _ _ _ _ _ X Si (gives_in _ _ _ _ I)) as (y & a & n & _ & B & _). unfold Unasked in U. congruence.
Qed.
(** *** On the HTTP/1.1 connections of an intermediary *)
Theorem join_audited c d b t : Lawful b -> JRun (engine22_of (std d) c d Http1) b t -> (Audited (TRMade1.conn (dn _ _ t)) <-> ~ Method_open (TRMade1.conn (dn _ _ t))).
Proof. intros Lb R. destruct (jrun_dn _ _ (lawful22_of (std d) c d (solid_std d) Http1) _ R) as (x & Rx). exact (run_audited c d _ x (proj1 (run_std c d _ _) (TRMade1.rrun_x _ _ _ _ _ Rx))). Qed.
Theorem join_audited_up a c d t k : Lawful a -> JRun a (engine22_of (std d) c d Http1) t -> (Audited (TRMade1.conn (ups _ _ k t)) <-> ~ Method_open (TRMade1.conn (ups _ _ k t))).
Proof. intros La R. destruct (jrun_up _ _ (lawful22_of (std d) c d (solid_std d) Http1) _ k R) as (x & Rx). exact (run_audited c d _ x (proj1 (run_std c d _ _) (TRMade1.rrun_x _ _ _ _ _ Rx))). Qed.
