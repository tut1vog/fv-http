(** * SD-2.0-IV: histories with both ends of the way down (SD2-31 to SD2-35, SD2-37)

    [TRServe.tale_of] forgets what the octets written to the client say,
    and what the client files.  A [story] keeps both.

    - [story_all]: two executions with one story are one; [thin_story]:
      what was kept before is kept.  A story holds what was done and no
      judgement of it.
    - [Owned]: no octet put to one exchange is filed under another.
      [Down]: every response filed is the message in its place, or can
      still turn out to be.  [DownConsistent]: the first, and the second
      for as long as the gateway wrote one message at a time.
    - [down_stays]: once it fails it fails for good.  [down_can]: [Down]
      fails exactly if no continuation whatever makes the two ends agree.
      [down_settled]: with no message open it is [TRReader.Agree].
    - [first_wrong]: where it fails, a first response filed wrongly, and
      in what.  [second_final_at]: a second final response, read when all
      before it was right, is filed under a later request.
    - [story_right]: the core and [DownConsistent] leave the client no
      octet of another request.  [TRReader.Serial] is not asked for. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Stories *)
Section Story.
Context {B : Type}.
Local Abbreviation ev := (@ev B).
Inductive fact2 :=
| Was (x : item)                              (* on the way up, or a commitment *)
| Wrote (i : nat) (bs : list B) (x : turn)    (* these octets went to exchange i; x says from where *)
| Took2 (j : nat) (f : bool) (n : nat).       (* the client filed n octets under its request j *)
Definition story := list fact2.
Definition fact_of (e : ev) : fact2 := match e with
  | EUp x => Was (Do x) | ECommit s => Was (Sub s) | EPut i o bs vs => Wrote i bs (Turn [act_of i o (len bs)] [] vs) | EFile j f n => Took2 j f n end.
Definition story_of (t : list ev) : story := map fact_of t.
Definition thin (d : story) : tale := flat_map (fun x => match x with Was y => [y] | Wrote _ _ x => [Do x] | Took2 _ _ _ => [] end) d.
Theorem thin_story t : thin (story_of t) = tale_of t.
Proof. unfold thin, story_of, tale_of. rewrite flat_map_concat_map, map_map, <- flat_map_concat_map. apply flat_map_ext. now intros []. Qed.
Theorem story_all t t' : story_of t = story_of t' -> t = t'.
Proof.
  revert t'. induction t as [|e t IH]; intros [|e' t'] E; try discriminate E; [reflexivity|]. cbn in E. injection E as E1 E2. f_equal; [|exact (IH _ E2)].
  destruct e as [x|s|i o bs vs|j f n], e' as [x'|s'|i' o' bs' vs'|j' f' n']; cbn in E1; try discriminate E1; try congruence. injection E1 as -> -> E1 ->. f_equal. destruct o, o'; cbn in E1; congruence.
Qed.
Lemma story_app t t' : story_of (t ++ t') = story_of t ++ story_of t'.
Proof. apply map_app. Qed.

(** What a story says of the two ends. *)
Definition ev_back (x : fact2) : ev := match x with Was (Do y) => EUp y | Was (Sub s) => ECommit s | Wrote i bs y => EPut i Mine bs (tn_convs y) | Took2 j f n => EFile j f n end.
Definition down_part (d : story) : list ev := map ev_back d.
Definition octets (d : story) : list B := bytes_of (down_part d).
Definition filed (d : story) : list (nat * bool * nat) := files (down_part d).
Definition writer_of (d : story) : writer := written (down_part d).
(** The exchange that each octet was put to. *)
Definition owners (d : story) : list nat := flat_map (fun x => match x with Wrote i bs _ => repeat i (len bs) | _ => [] end) d.
Lemma part_app d d' : down_part (d ++ d') = down_part d ++ down_part d'.
Proof. apply map_app. Qed.
Lemma octets_app d d' : octets (d ++ d') = octets d ++ octets d'.
Proof. unfold octets. rewrite part_app. apply flat_map_app. Qed.
Lemma filed_app d d' : filed (d ++ d') = filed d ++ filed d'.
Proof. unfold filed. rewrite part_app. apply flat_map_app. Qed.
Lemma owners_app d d' : owners (d ++ d') = owners d ++ owners d'.
Proof. apply flat_map_app. Qed.
Lemma writer_app d d' : writer_of (d ++ d') = fold_left writes_on (down_part d') (writer_of d).
Proof. unfold writer_of, written. rewrite part_app. apply fold_left_app. Qed.
Lemma story_reads t : octets (story_of t) = bytes_of t /\ filed (story_of t) = files t /\ writer_of (story_of t) = written t.
Proof.
  induction t as [|e t (I1 & I2 & I3)] using rev_ind; [repeat split|]. rewrite story_app, octets_app, filed_app, writer_app, I1, I2, I3, written_snoc. unfold bytes_of, files. rewrite !flat_map_app. now destruct e.
Qed.

(** ** Conditions on the way down *)
Definition from_ (d : story) (k : nat) : nat := gone (firstn k (filed d)).
Definition Owned (d : story) : Prop := forall k j f n p i, nth_error (filed d) k = Some (j, f, n) -> from_ d k <= p < from_ d k + n -> nth_error (owners d) p = Some i -> i = j.
(** The message in its place, whole and as it was filed ... *)
Definition Same (d : story) (k j : nat) (f : bool) (n : nat) : Prop := exists m, nth_error (w_done (writer_of d)) k = Some m /\ m_whole m = true /\ m_to m = j /\ m_last m = f /\ m_from m = from_ d k /\ m_end m = m_from m + n.
(** ... or the one still open there, with nothing written beyond what was
    filed: the gateway has yet to say that it is done. *)
Definition Pending (d : story) (k j : nat) (f : bool) (n : nat) : Prop := k = len (w_done (writer_of d)) /\ w_cur (writer_of d) = Some (j, f, from_ d k) /\ w_pos (writer_of d) <= from_ d k + n.
Definition Down (d : story) : Prop := forall k j f n, nth_error (filed d) k = Some (j, f, n) -> Same d k j f n \/ Pending d k j f n.
Definition Serial2 (d : story) : Prop := w_ok (writer_of d) = true.
Definition Agree2 (d : story) : Prop := forall k j f n, nth_error (filed d) k = Some (j, f, n) -> Same d k j f n.
Definition DownConsistent (d : story) : Prop := Owned d /\ forall d0 d1, d = d0 ++ d1 -> Serial2 d0 -> Down d0.
Theorem agree_story t : (Agree2 (story_of t) <-> Agree t) /\ (Serial2 (story_of t) <-> Serial t).
Proof. destruct (story_reads t) as (_ & E2 & E3). unfold Agree2, Agree, Same, Serial2, Serial, from_. rewrite E2, E3. tauto. Qed.

(** ** What fails stays so (SD2-34) *)
Lemma from_more d d' k : k <= len (filed d) -> from_ (d ++ d') k = from_ d k.
Proof. intros L. unfold from_. rewrite filed_app, firstn_app. replace (k - len (filed d)) with 0 by lia. cbn. now rewrite app_nil_r. Qed.
Lemma nth_more {A} (l l' : list A) k x : nth_error l k = Some x -> nth_error (l ++ l') k = Some x.
Proof. intros E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
Lemma owned_before d d' : Owned (d ++ d') -> Owned d.
Proof.
  intros H k j f n p i E Lp O. assert (L : k < len (filed d)) by (apply nth_error_Some; congruence). apply (H k j f n p i); [rewrite filed_app; now apply nth_more|rewrite from_more by lia; exact Lp|rewrite owners_app; now apply nth_more].
Qed.
Theorem down_stays d d' : ~ DownConsistent d -> ~ DownConsistent (d ++ d').
Proof. intros N [H1 H2]. apply N. split; [exact (owned_before _ _ H1)|]. intros d0 d1 -> S. apply (H2 d0 (d1 ++ d')); [now rewrite app_assoc|exact S]. Qed.
Lemma ok_more w l : w_ok (fold_left (@writes_on B) l w) = true -> w_ok w = true.
Proof. revert w. induction l as [|e l IH]; intros w; [auto|]. cbn. intros K. exact (ok_on _ _ (IH _ K)). Qed.
Lemma serial_front d d' : Serial2 (d ++ d') -> Serial2 d.
Proof. unfold Serial2. rewrite writer_app. apply ok_more. Qed.
(** The writer goes on: messages done stay, one open is done with or open
    still; octets are only added. *)
Lemma writer_on (e : ev) w : w_ok (writes_on w e) = true -> let w' := writes_on w e in
  w_pos w <= w_pos w' /\
  match w_cur w with
  | Some (j, l, a) => w_cur w' = Some (j, l, a) /\ w_done w' = w_done w \/ exists b, w_cur w' = None /\ w_done w' = w_done w ++ [Msg j l a (w_pos w) b]
  | None => w_done w' = w_done w /\ (w_cur w' = None \/ exists j l, w_cur w' = Some (j, l, w_pos w)) end.
Proof.
  destruct w as [d [[[j0 l0] a0]|] p k]; destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; cbn; intros K; try discriminate K; try (destruct (j0 =? i); cbn in *; try discriminate K);
    (split; [lia|]); eauto; try (split; [reflexivity|]; eauto).
Qed.
(** The client filed only what was written, and never nothing. *)
Definition Sane (d : story) : Prop := gone (filed d) <= w_pos (writer_of d) /\ forall k j f n, nth_error (filed d) k = Some (j, f, n) -> 0 < n.
Lemma gone_upto (l : list (nat * bool * nat)) k j f n : nth_error l k = Some (j, f, n) -> gone (firstn k l) + n <= gone l.
Proof. intros E. rewrite <- (firstn_skipn (S k) l) at 2. rewrite (firstn_S _ _ _ E), !gone_app. cbn. lia. Qed.
Lemma down_back d x : Sane d -> Serial2 (d ++ [x]) -> Down (d ++ [x]) -> Down d.
Proof.
  unfold Serial2. rewrite writer_app. cbn [down_part map fold_left]. intros [Sa Sn] S H k j f n E. assert (L : k < len (filed d)) by (apply nth_error_Some; congruence).
  specialize (H k j f n ltac:(rewrite filed_app; now apply nth_more)). unfold Same, Pending in *. rewrite from_more, writer_app in H by lia. cbn [down_part map fold_left] in H.
  destruct (writer_on _ _ S) as (P & C). pose proof (Sn _ _ _ _ E) as N0. pose proof (gone_upto _ _ _ _ _ E) as G. fold (from_ d k) in G. destruct (writer_of d) as [dn c p k0]. cbn [w_done w_cur w_pos] in *.
  destruct c as [[[j0 l0] a0]|].
  - destruct C as [[Cu Dn]|(b & Cu & Dn)]; rewrite Cu, Dn in H.
    + destruct H as [H|(-> & Cw & Pw)]; [now left|right]. repeat split; [exact Cw|lia].
    + destruct H as [(m & N & W & T & K & Fr & En)|(_ & Cw & _)]; [|discriminate Cw]. destruct (Nat.lt_ge_cases k (len dn)) as [Lk|Lk]; [left; exists m; rewrite nth_error_app1 in N by exact Lk; auto 7|]. right.
      rewrite nth_error_app2 in N by exact Lk. destruct (k - len dn) as [|q] eqn:Q; [|destruct q; discriminate N]. injection N as <-. cbn in *. subst. repeat split; lia.
  - destruct C as [Dn [Cu|(j0 & l0 & Cu)]]; rewrite Cu, Dn in H; (destruct H as [H|(_ & Cw & Pw)]; [now left|]); [discriminate Cw|]. injection Cw as -> -> E3. lia.
Qed.
End Story.
Arguments story : clear implicits.
Arguments fact2 : clear implicits.

(** ** On executions *)
Section Runs.
Context {B U : Type}.
Variables (parse : nat -> list B -> option (bool * nat)) (u0 : U) (ustep : U -> turn -> U -> Prop).
Hypothesis Ulaid : forall u h, URun u0 ustep u h -> Happened h.
Hypothesis Uquiet : forall u h, URun u0 ustep u h -> Forall quiet (deeds h) /\ convs h = [].
Hypothesis P_in : forall j l f n, parse j l = Some (f, n) -> 0 < n <= len l.
Hypothesis P_more : forall j l f n l', parse j l = Some (f, n) -> parse j (l ++ l') = Some (f, n).
Local Abbreviation Exec := (Exec parse u0 ustep).
Local Abbreviation ev := (@ev B).
Lemma exec_front t t' u : Exec (t ++ t') u -> exists u', Exec t u'.
Proof. revert u. induction t' as [|e t' IH] using rev_ind; intros u X; [rewrite app_nil_r in X; eauto|]. rewrite app_assoc in X. remember ((t ++ t') ++ [e]) as z eqn:Z. destruct X; [now destruct (t ++ t')|..]; apply app_inj_tail in Z as [-> _]; eauto. Qed.
Lemma pos_bytes (t : list ev) : w_pos (written t) = len (bytes_of t).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite written_snoc, bytes_snoc, length_app, <- IH. destruct (written t) as [d c p k]. destruct e as [x|[i l s|i|i|i]|i o bs vs|j f n]; cbn; rewrite ?app_nil_r; try lia; destruct c as [[[? ?] ?]|]; cbn; try destruct (_ =? _); cbn; lia.
Qed.
Lemma exec_sane t u : Exec t u -> Sane (story_of t).
Proof.
  intros X. unfold Sane. destruct (story_reads t) as (_ & -> & ->). rewrite pos_bytes. induction X as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f n X IH P]; [split; [cbn; lia|intros [] ? ? ? E; discriminate E]|..]; rewrite files_snoc, bytes_snoc, length_app; destruct IH as [I1 I2]; cbn [files bytes_of flat_map]; rewrite ?app_nil_r; try (split; [lia|exact I2]).
  pose proof (P_in _ _ _ _ P) as L. rewrite length_skipn in L. split; [rewrite gone_app; cbn; lia|]. intros k j g m E. destruct (Nat.lt_ge_cases k (len (files t))) as [Lk|Lk]; [rewrite nth_error_app1 in E by exact Lk; exact (I2 _ _ _ _ E)|]. rewrite nth_error_app2 in E by exact Lk. destruct (k - len (files t)) as [|q]; [|destruct q; discriminate E]. injection E as _ _ <-. lia.
Qed.
Lemma part_cut (t : list ev) d0 d1 : story_of t = d0 ++ d1 -> exists t0 t1, t = t0 ++ t1 /\ d0 = story_of t0 /\ d1 = story_of t1.
Proof. intros E. unfold story_of in E. apply map_eq_app in E as (t0 & t1 & -> & <- & <-). exists t0, t1. auto. Qed.
Lemma down_front t t' u : Exec (t ++ t') u -> Serial (t ++ t') -> Down (story_of (t ++ t')) -> Down (story_of t).
Proof.
  revert u. induction t' as [|e t' IH] using rev_ind; intros u X S H; [now rewrite app_nil_r in H|]. rewrite app_assoc in X, S, H. destruct (exec_front _ _ _ X) as (u' & X'). apply (IH _ X' (serial_before _ _ S)). rewrite story_app in H. cbn [story_of map] in H. apply (down_back _ _ (exec_sane _ _ X')) with (2 := H). apply agree_story in S. now rewrite story_app in S.
Qed.

(** *** Whose octets lie in a message *)
Lemma owners_out t u s : Exec t u -> Laid (base (tale_of t)) s -> map fst (st_out s) = owners (story_of t).
Proof.
  intros X. revert s. induction X as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f n X IH P]; intros s L.
  - apply laid_state in L. injection L as <-. reflexivity.
  - assert (Xn : Exec (t ++ [EUp x]) u') by (econstructor; eassumption). pose proof L as L'. rewrite tale_app, base_app in L'. inversion L' as [E|h y sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb.
    destruct (Uquiet _ _ (exec_up _ _ _ _ _ Xn)) as [Q _]. rewrite ups_app, deeds_app in Q. cbn [ups flat_map app] in Q. rewrite deeds_one in Q. apply Forall_app in Q as [_ Q]. rewrite (quiet_out _ _ _ Q Pl), (IH _ La), story_app, owners_app. cbn. now rewrite app_nil_r.
  - rewrite tale_app, base_app in L. cbn in L. rewrite app_nil_r in L. rewrite (IH _ L), story_app, owners_app. cbn. now rewrite app_nil_r.
  - rewrite tale_app, base_app in L. inversion L as [E|h y0 sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb. rewrite story_app, owners_app, <- (IH _ La). cbn [story_of map fact_of owners flat_map]. rewrite app_nil_r.
    cbn [tn_acts play negb orb] in Pl. clear -Pl. match type of Pl with context [does ?z _] => destruct z as [f ou l r] end. destruct o as [c x|]; cbn [act_of does] in Pl.
    + destruct (_ && _) eqn:Z; [|discriminate Pl]. apply andb_true_iff in Z as [_ Z]. apply Nat.leb_le in Z. injection Pl as <-. cbn [st_out]. rewrite map_app, map_map. f_equal. cbn. rewrite map_const, slice_len by exact Z. reflexivity.
    + destruct (0 <? _); [|discriminate Pl]. injection Pl as <-. cbn [st_out]. rewrite map_app, map_repeat. reflexivity.
  - rewrite tale_app, base_app in L. cbn in L. rewrite app_nil_r in L. rewrite (IH _ L), story_app, owners_app. cbn. now rewrite app_nil_r.
Qed.
Theorem down_owned t u : Exec t u -> Serial t -> Down (story_of t) -> Owned (story_of t).
Proof.
  intros X S H k j f n p i E Lp O. destruct (exec_laid _ _ _ Ulaid Uquiet _ _ X) as (_ & s & _ & L & _). rewrite <- (owners_out _ _ _ X L), nth_error_map in O. destruct (nth_error (st_out s) p) as [[i' z]|] eqn:Eo; [|discriminate O]. injection O as ->.
  destruct (proj2 (cells _ _ _ Uquiet _ _ X _ L) S) as [C1 C2]. destruct (story_reads t) as (_ & _ & W). specialize (H _ _ _ _ E). unfold Same, Pending in H. rewrite W in H. destruct H as [(m & N & _ & <- & _ & Fr & En)|(_ & Cu & _)].
  - apply (C1 _ _ p _ z N); [lia|exact Eo].
  - exact (C2 _ _ _ p _ z Cu (proj1 Lp) Eo).
Qed.
(** On an execution that wrote one message at a time, only [Down] is left. *)
Theorem down_serial t u : Exec t u -> Serial t -> (DownConsistent (story_of t) <-> Down (story_of t)).
Proof.
  intros X S. split; [intros [_ H]; apply (H _ []); [now rewrite app_nil_r|now apply agree_story]|]. intros H. split; [exact (down_owned _ _ X S H)|]. intros d0 d1 E _. apply part_cut in E as (t0 & t1 & -> & -> & _). exact (down_front _ _ _ X S H).
Qed.

(** *** Against [Agree] (SD2-34) *)
Lemma agree_down (t : list ev) : Agree t -> Down (story_of t).
Proof. intros A k j f n E. left. exact (proj2 (proj1 (agree_story t)) A _ _ _ _ E). Qed.
(** [Down] fails exactly if nothing that may still happen makes the two
    ends agree; if it holds, one step at most is wanting. *)
Theorem down_can t u : Exec t u -> Serial t -> (Down (story_of t) <-> exists t' u', Exec (t ++ t') u' /\ Serial (t ++ t') /\ Agree (t ++ t')).
Proof.
  intros X S. split; [|intros (t' & u' & X' & S' & A); exact (down_front _ _ _ X' S' (agree_down _ A))].
  intros H. pose proof (exec_sane _ _ X) as [Sa Sn]. destruct (story_reads t) as (_ & Fi & W). unfold Sane in *. rewrite W, Fi in Sa. destruct (Nat.le_gt_cases (len (files t)) (len (w_done (written t)))) as [L|L].
  - exists [], u. rewrite app_nil_r. split; [exact X|]. split; [exact S|]. apply agree_story. intros k j f n E. destruct (H _ _ _ _ E) as [G|(-> & _)]; [exact G|]. exfalso. rewrite W in E. assert (len (w_done (written t)) < len (filed (story_of t))) by (apply nth_error_Some; congruence). rewrite Fi in *. lia.
  - set (k0 := len (w_done (written t))) in *. destruct (nth_error (files t) k0) as [[[j0 f0] n0]|] eqn:E0; [|apply nth_error_None in E0; lia]. rewrite Fi in *. destruct (H k0 j0 f0 n0 ltac:(now rewrite Fi)) as [(m & N & _)|(_ & Cu & Po)]; [rewrite W in N; assert (k0 < len (w_done (written t))) by (apply nth_error_Some; congruence); unfold k0 in *; lia|]. rewrite W in Cu, Po. unfold from_ in Cu, Po. rewrite Fi in Cu, Po.
    pose proof (gone_upto _ _ _ _ _ E0) as G. exists [ECommit (Close j0)], u. unfold Serial in *. rewrite written_snoc. split; [now constructor|]. destruct (written t) as [d c p k1] eqn:Wt. cbn [w_cur w_pos w_done] in *. subst c. cbn [writes_on]. rewrite Nat.eqb_refl. split; [exact S|].
    intros k j f n E. rewrite files_snoc in E. cbn [files flat_map] in E. rewrite app_nil_r in E. rewrite written_snoc, files_snoc, Wt. cbn [files flat_map writes_on]. rewrite Nat.eqb_refl, app_nil_r. cbn [w_done]. destruct (Nat.eq_dec k k0) as [->|Ne].
    + rewrite E0 in E. injection E as <- <- <-. eexists. split; [unfold k0; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn. unfold k0 in *. cbn [w_done] in *. repeat split. lia.
    + destruct (H k j f n ltac:(now rewrite Fi)) as [(m & N & R)|(-> & _)]; [|rewrite W in Ne; now destruct Ne]. rewrite W in N. unfold from_ in R. rewrite Fi in R. exists m. split; [cbn in N; now apply nth_more|exact R].
Qed.
Theorem down_settled t u : Exec t u -> Serial t -> w_cur (written t) = None -> (DownConsistent (story_of t) <-> Agree t).
Proof.
  intros X S C. rewrite (down_serial _ _ X S). split; [|apply agree_down]. intros H. apply agree_story. intros k j f n E. destruct (H _ _ _ _ E) as [G|(_ & Cu & _)]; [exact G|]. destruct (story_reads t) as (_ & _ & W). rewrite W, C in Cu. discriminate Cu.
Qed.

(** *** The first that goes wrong (SD2-F02) *)
Definition Clash (t : list ev) (k : nat) (j : nat) (f : bool) (n : nat) : Prop :=
  (exists m, nth_error (w_done (written t)) k = Some m /\ (m_to m <> j \/ m_last m <> f \/ m_end m <> gone (firstn k (files t)) + n \/ m_whole m = false)) \/
  (k = len (w_done (written t)) /\ exists i l a, w_cur (written t) = Some (i, l, a) /\ (i <> j \/ l <> f \/ gone (firstn k (files t)) + n < w_pos (written t))).
Lemma before_gone t u k : Exec t u -> Serial t -> k <= len (files t) -> (forall k', k' < k -> forall j f n, nth_error (files t) k' = Some (j, f, n) -> Same (story_of t) k' j f n) -> k <= len (w_done (written t)) /\ before (w_done (written t)) k = gone (firstn k (files t)).
Proof.
  intros X S L H. destruct k as [|k]; [split; [lia|reflexivity]|]. destruct (nth_error (files t) k) as [[[j f] n]|] eqn:E; [|apply nth_error_None in E; lia]. destruct (H k ltac:(lia) _ _ _ E) as (m & N & _ & _ & _ & Fr & En). destruct (story_reads t) as (_ & Fi & W). rewrite W in N. unfold from_ in Fr. rewrite Fi in Fr. split; [apply nth_error_Some; congruence|].
  cbn [before]. rewrite N, (firstn_S _ _ _ E), gone_app, En, Fr. cbn. lia.
Qed.
Theorem first_wrong t u : Exec t u -> Serial t -> (~ Down (story_of t) <-> exists k j f n, nth_error (files t) k = Some (j, f, n) /\ (forall k', k' < k -> forall j' f' n', nth_error (files t) k' = Some (j', f', n') -> Same (story_of t) k' j' f' n') /\ Clash t k j f n).
Proof.
  intros X S. destruct (story_reads t) as (_ & Fi & W). pose proof (exec_sane _ _ X) as [Sa Sn]. unfold Sane in *. rewrite Fi, W in *. pose proof (chain _ S) as [C1 C2 C3]. split.
  - intros N. assert (G : forall k, k <= len (files t) -> (forall k', k' < k -> forall j f n, nth_error (files t) k' = Some (j, f, n) -> Same (story_of t) k' j f n) \/ exists k0 j f n, nth_error (files t) k0 = Some (j, f, n) /\ (forall k', k' < k0 -> forall j' f' n', nth_error (files t) k' = Some (j', f', n') -> Same (story_of t) k' j' f' n') /\ (Clash t k0 j f n \/ Pending (story_of t) k0 j f n)).
    { induction k as [|k IH]; intros L; [left; intros; lia|]. destruct (IH ltac:(lia)) as [A|A]; [|now right]. destruct (nth_error (files t) k) as [[[j f] n]|] eqn:E; [|apply nth_error_None in E; lia].
      destruct (before_gone _ _ k X S ltac:(lia) A) as [Lk Bg]. pose proof (gone_upto _ _ _ _ _ E) as Gu. pose proof (Sn _ _ _ _ E) as N0. destruct (nth_error (w_done (written t)) k) as [m|] eqn:Nm.
      - destruct (C2 _ _ Nm) as [Fr Le]. destruct (Nat.eq_dec (m_to m) j) as [T|T]; [|right; exists k, j, f, n; split; [exact E|]; split; [exact A|]; left; left; eauto]. destruct (bool_dec (m_last m) f) as [K|K]; [|right; exists k, j, f, n; split; [exact E|]; split; [exact A|]; left; left; eauto].
        destruct (Nat.eq_dec (m_end m) (gone (firstn k (files t)) + n)) as [En|En]; [|right; exists k, j, f, n; split; [exact E|]; split; [exact A|]; left; left; eauto 7]. destruct (m_whole m) eqn:Wh; [|right; exists k, j, f, n; split; [exact E|]; split; [exact A|]; left; left; eauto 7].
        left. intros k' Lk' j' f' n' E'. destruct (Nat.eq_dec k' k) as [->|Nk]; [|apply (A k' ltac:(lia) _ _ _ E')]. rewrite E in E'. injection E' as <- <- <-. exists m. rewrite W. unfold from_. rewrite Fi. repeat split; try assumption; lia.
      - apply nth_error_None in Nm. assert (k = len (w_done (written t))) as Ek by lia. destruct (w_cur (written t)) as [[[i l] a]|] eqn:Cu; [|exfalso; rewrite <- Ek, Bg in C3; lia]. destruct C3 as [Ea _]. rewrite <- Ek, Bg in Ea.
        right. exists k, j, f, n. split; [exact E|]. split; [exact A|]. destruct (Nat.eq_dec i j) as [T|T]; [|left; right; split; [exact Ek|]; eauto 7]. destruct (bool_dec l f) as [K|K]; [|left; right; split; [exact Ek|]; exists i, l, a; auto]. destruct (Nat.lt_ge_cases (gone (firstn k (files t)) + n) (w_pos (written t))) as [P|P]; [left; right; split; [exact Ek|]; exists i, l, a; auto|].
        right. unfold Pending, from_. rewrite W, Fi. repeat split; [exact Ek|rewrite Cu; congruence|exact P]. }
    destruct (G (len (files t)) (Nat.le_refl _)) as [A|(k & j & f & n & E & A & [C|P])]; [| |].
    + destruct N. intros k j f n E. left. rewrite Fi in E. apply (A k); [apply nth_error_Some; congruence|exact E].
    + exists k, j, f, n. auto.
    + (* the one that is pending is the last *)
      destruct N. intros k' j' f' n' E'. rewrite Fi in E'. destruct (Nat.lt_trichotomy k' k) as [L|[->|L]]; [left; exact (A _ L _ _ _ E')|right; rewrite E in E'; now injection E' as <- <- <-|]. exfalso.
      destruct P as (_ & _ & P). unfold from_ in P. rewrite W, Fi in P. pose proof (gone_upto _ _ _ _ _ E') as Gu. pose proof (Sn _ _ _ _ E') as N0. pose proof (gone_upto (firstn k' (files t)) k j f n ltac:(rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L); exact E)) as Z. rewrite firstn_firstn, Nat.min_l in Z by lia. lia.
  - intros (k & j & f & n & E & _ & C) H. specialize (H k j f n ltac:(now rewrite Fi)). unfold Same, Pending, from_ in H. rewrite Fi, W in H.
    destruct H as [(m & N & Wh & T & K & Fr & En)|(Ek & Cu & P)]; destruct C as [(m' & N' & C)|(Ek' & i & l & a & Cu' & C)].
    + rewrite N in N'. injection N' as <-. destruct C as [C|[C|[C|C]]]; try congruence.
    + assert (k < len (w_done (written t))) by (apply nth_error_Some; congruence). lia.
    + assert (k < len (w_done (written t))) by (apply nth_error_Some; congruence). lia.
    + rewrite Cu in Cu'. injection Cu' as <- <- <-. destruct C as [C|[C|C]]; try congruence. lia.
Qed.
(** A second final response, where all before it was filed rightly: now it
    is this one that is wrong, and under a later request. *)
Theorem second_final_at t u k k' m m' j f n : Exec t u -> Serial t -> k < k' -> nth_error (w_done (written t)) k = Some m -> nth_error (w_done (written t)) k' = Some m' -> m_last m = true -> m_to m = m_to m' ->
  nth_error (files t) k' = Some (j, f, n) -> (forall k0, k0 < k' -> forall j0 f0 n0, nth_error (files t) k0 = Some (j0, f0, n0) -> Same (story_of t) k0 j0 f0 n0) -> m_to m' < j.
Proof.
  intros X _ L N N' F E En A. destruct (story_reads t) as (_ & Fi & W). assert (Lk : k' < len (files t)) by (apply nth_error_Some; congruence). assert (Hf : exists j0 f0 n0, nth_error (files t) k = Some (j0, f0, n0)) by (destruct (nth_error (files t) k) as [[[j0 f0] n0]|] eqn:Q; [eauto|apply nth_error_None in Q; lia]). destruct Hf as (j0 & f0 & n0 & E0).
  destruct (A k L _ _ _ E0) as (m0 & N0 & _ & T0 & K0 & _). rewrite W, N in N0. injection N0 as <-. rewrite <- E, T0.
  pose proof (proj1 (file_says _ _ _ P_in P_more _ _ X _ _ _ _ E0)) as Aj0. pose proof (proj1 (file_says _ _ _ P_in P_more _ _ X _ _ _ _ En)) as Aj. rewrite Aj0, Aj. unfold asked.
  replace (firstn k' (files t)) with (firstn k (files t) ++ (j0, f0, n0) :: skipn (S k) (firstn k' (files t))).
  - rewrite map_app, finals_app. cbn. rewrite <- K0, F. cbn. lia.
  - rewrite <- (firstn_skipn (S k) (firstn k' (files t))) at 2. rewrite firstn_firstn, Nat.min_l, (firstn_S _ _ _ E0), <- app_assoc by lia. reflexivity.
Qed.

(** *** Whose octets the client has (SD2-37) *)
Theorem story_right t u : Exec t u -> Core2F (thin (story_of t)) -> DownConsistent (story_of t) -> forall s, Laid (base (tale_of t)) s -> ~ Foreign s t.
Proof.
  rewrite thin_story. intros X C [O _] s L Fo. apply (foreign_exact _ _ _ _ _ _ X C L) in Fo as (k & j & f & n & p & i & a & E & Lp & Eo & N). apply N. destruct (story_reads t) as (_ & Fi & _). apply (O k j f n p i).
  - now rewrite Fi.
  - unfold from_. now rewrite Fi.
  - rewrite <- (owners_out _ _ _ X L), nth_error_map, Eo. reflexivity.
Qed.
End Runs.
