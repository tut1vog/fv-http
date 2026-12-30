(** HTTP/1.1 idle timeout evidence at two different cuts. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFContext HFOctets
 HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst.
Import ListNotations.

Definition unread t := s_in (snd (replay t)).
Definition at_cut t n := unread (firstn n t).
Theorem immutable a b : at_cut (a ++ b) (length a) = unread a.
Proof.
  unfold at_cut. now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
Qed.
Lemma occurs_before c d a e b z :
  XRun c d (a ++ e :: b) z -> Occurs c d e (replay a) /\ xfacts e (replay a).
Proof.
  change (e :: b) with ([e] ++ b). rewrite app_assoc.
  intros H. destruct (xrun_split _ _ _ _ _ H) as (v & R & _).
  destruct (xrun_last _ _ _ _ _ R) as (w & P & O & _ & F).
  now rewrite <- (xrun_state _ _ _ _ P).
Qed.
Theorem recover_idle c d a b z i m lo hi mode due :
  XRun c d (a ++ XsTake i (Idled m) lo hi mode due :: b) z ->
  blank (unread a) = true /\ k_late d (unread a) /\ AnswersFor (unread a) m /\
  i = length (s_log (snd (replay a))) /\ mode = Halted /\ due = true.
Proof.
  intros R. destruct (occurs_before _ _ _ _ _ _ R) as [[[_ [_ E]] _] [I _]].
  unfold unread. inversion E; subst. auto 7.
Qed.
Definition arrival e := match e with XsArrive x => x | _ => [] end.
Definition quiet e := match e with XsTake _ _ _ _ _ _ | XsPass _ _ _ => False | _ => True end.
Theorem gap a u : Forall quiet u ->
  unread (a ++ u) = unread a ++ flat_map arrival u.
Proof.
  revert a. induction u as [|e u IH]; intros a H; [now rewrite !app_nil_r|].
  inversion H as [|? ? Q L]; subst. change (e :: u) with ([e] ++ u).
  rewrite app_assoc, IH by assumption. unfold unread. rewrite replay_snoc.
  change ([e] ++ u) with (e :: u). cbn [flat_map]. destruct e; try contradiction;
    cbn [xapply snd sapply s_in arrival]; now rewrite ?app_assoc, ?app_nil_r.
Qed.

Theorem before_answer c d a u b i m lo hi mode due gs cl z :
  let mark := XsTake i (Idled m) lo hi mode due in
  XRun c d (a ++ mark :: u ++ XsAnswer i gs cl :: b) z ->
  Forall quiet u ->
  blank (unread a) = true /\
  unread ((a ++ [mark]) ++ u) = unread a ++ flat_map arrival u /\
  Answers (snd (replay ((a ++ [mark]) ++ u))) i gs.
Proof.
  intros mark R Q. split; [exact (proj1 (recover_idle _ _ _ _ _ _ _ _ _ _ _ R))|].
  split.
  - rewrite gap by exact Q. unfold unread. rewrite replay_snoc.
    destruct (occurs_before _ _ _ _ _ _ R) as [[[_ [L _]] _] _].
    unfold mark in *. cbn [xapply snd sapply s_in]. inversion L; subst; congruence.
  - rewrite <- (app_assoc a [mark] u). change ([mark] ++ u) with (mark :: u).
    refine (proj2 (occurs_before c d (a ++ mark :: u) (XsAnswer i gs cl) b z _)).
    now rewrite <- app_assoc.
Qed.

Theorem blanks :
  (forall lv, ~ ReqBegun lv []) /\
  (forall lv, ReqBegun lv [CR;LF] <-> lv <> Should) /\
  (forall lv, blank [CR;LF;CR;LF] = true /\ ReqBegun lv [CR;LF;CR;LF]) /\
  (forall lv, ReqBegun lv [x47] /\ blank [x47] = false).
Proof.
  split; [intros lv; apply idle_not_begun; auto|].
  split; [intros []; unfold ReqBegun, obeys; intuition discriminate|].
  split; intros lv; unfold ReqBegun; intuition discriminate.
Qed.

(** At byte zero of a joint strict sender, a nonempty all-blank
    arrival is excluded by the request line, even though locally idle. *)
Theorem initial_blank c d t k s : XRun c d t (k,s) ->
  blank (s_all s) = true -> s_all s = [].
Proof.
  intros R B.
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & _ & [u U] & _).
  destruct (begun_sent _ _ _ _ _ R) as (ws & _ & _ & E & W).
  rewrite U, <- app_assoc in E.
  destruct (s_all s) as [|x [|y v]]; [reflexivity|discriminate|].
  apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [A B].
  apply byte_eqb_eq in A,B. subst x y.
  inversion W as [|q w qs rest [cl [_ P]] _]; subst; [discriminate|].
  specialize (P (concat rest)). change (w ++ concat rest) with (concat (w :: rest)) in P.
  rewrite E in P. inversion P as [? ? ? ? ? ? ? ? ? ? ? ? Hd]; subst.
  inversion Hd as [? ? ? ? ? ? ? ?|? line ? ? ? ? F L _]; subst; [discriminate|].
  apply reqline_nonempty in L. exfalso. apply L. injection F as E0 E1. congruence.
Qed.
