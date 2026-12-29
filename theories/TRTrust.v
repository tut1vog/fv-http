(** * SD-2.0-VI: where the intermediary's word is taken (SD2-F23)

    An execution has, for every response given, what the intermediary says
    it is made of ([HFXProxy.source]).  Four things are to be told apart:
    a response of its own; the response to a request, handed on; one put
    in the place of another; and one whose origin cannot be found.

    - [Source_of], [source_one], [source_all]: which of them it is, by the
      record and by cause; at most one holds, and one does.  [Unrooted]
      and [Unclear] are answers of their own and not the intermediary's.
    - [declared]: the record says "my own" only where the program allows
      that response as its own, and the like for the others.  So what a
      program declares is what has to be trusted;
      [honest]: a program with no response of its own, and none put in
      another's place, hands on whatever it gives.
    - [unlabel_run], [unlabel_conns], [unlabel_step]: any execution is one,
      with the same connections, of a program that calls everything its
      own; and that one is in step as soon as its connections are.  So a
      response that was taken from another exchange and is then declared
      the intermediary's own is not found out, by these conditions nor by
      any that go by the record.  This is a limit of the model, and not a
      statement that such an execution is safe. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRAcross TROrigin TRActual.
Import ListNotations.
Set Default Goal Selector "!".

Section Trust.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).

(** ** What a response is made of *)
Inductive made_of := SelfMade | Substitute (k : nat) | AnswerTo (h : hand) (o : Origin nat) | Unrooted (h : hand) | Unclear (h : hand).
Definition Label (t : list (pev F)) (h : hand) : option (option (nat * nat)) := nth_error (bk_back (book_of (up_ev (h_conn h) t))) (h_at h).
Definition Source_of (t : list (pev F)) (src : HFXProxy.source) (m : made_of) : Prop := match m with
  | SelfMade => src = HFXProxy.Own
  | Substitute k => src = InPlace k
  | AnswerTo h o => hand_of cd sd t src = Some h /\ Caused cd sd t h o
  | Unrooted h => hand_of cd sd t src = Some h /\ Label t h = Some None
  | Unclear h => hand_of cd sd t src = Some h /\ Label t h <> Some None /\ forall o, ~ Caused cd sd t h o
  end.
Lemma caused_label t h o : Caused cd sd t h o -> exists a n, Label t h = Some (Some (a, n)).
Proof. intros (j & z & (a & n & L & _) & _). exists a, n. exact L. Qed.
Theorem source_one t s src m m' : PairR t s -> Source_of t src m -> Source_of t src m' -> m = m'.
Proof.
  intros R A B. destruct m as [|k|h o|h|h], m' as [|k'|h' o'|h'|h']; cbn in A, B; try congruence;
    try (subst src; destruct B as [B _]; discriminate B); try (subst src; destruct A as [A _]; discriminate A); destruct A as [A A1], B as [B B1]; rewrite A in B; injection B as <-; try reflexivity.
  - now rewrite (caused_one rd ru cd sd cu su G _ _ _ _ _ R A1 B1).
  - destruct (caused_label _ _ _ A1) as (a & n & L). congruence.
  - destruct (proj2 B1 _ A1).
  - destruct (caused_label _ _ _ B1) as (a & n & L). congruence.
  - destruct (proj1 B1 A1).
  - destruct (proj2 A1 _ B1).
  - destruct (proj1 A1 B1).
Qed.
Lemma given_from t s x src : PairR t s -> In (x, src) (gives (F := F) t) -> match src with HFXProxy.Own => g_own G x | OfHand k => exists h, nth_error (picks t) k = Some h /\ g_pass G h x | InPlace k => exists h, nth_error (picks t) k = Some h /\ g_instead G h x end.
Proof.
  intros R I. apply In_nth_error in I as (n & N). destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R N) as (t1 & e & srcs & t2 & -> & _ & Gv).
  destruct (records_kept F t1 (PGive e srcs :: t2)) as (_ & Ep & _). destruct src as [|k|k]; cbn in Gv |- *; [exact Gv|destruct Gv as (h & Nh & Q); exists h; split; [|exact Q]; rewrite Ep; exact (nth_kept _ _ _ _ Nh)..].
Qed.
Theorem source_all t s x src : PairR t s -> In (x, src) (gives (F := F) t) -> ~ ~ exists m, Source_of t src m.
Proof.
  intros R I N. pose proof (given_from _ _ _ _ R I) as Gv. destruct src as [|k|k]; [apply N; now exists SelfMade| |apply N; now exists (Substitute k)]. destruct Gv as (h & Nh & _).
  assert (Nr : Label t h <> Some None) by (intros L; apply N; exists (Unrooted h); split; assumption). apply N. exists (Unclear h). split; [exact Nh|]. split; [exact Nr|]. intros o C. apply N. exists (AnswerTo h o). split; assumption.
Qed.

(** ** What the record rests on *)
Theorem declared t s x src : PairR t s -> In (x, src) (gives (F := F) t) -> (src = HFXProxy.Own -> g_own G x) /\ (forall k, src = InPlace k -> exists h, nth_error (picks t) k = Some h /\ g_instead G h x) /\ (forall h, hand_of cd sd t src = Some h -> g_pass G h x).
Proof.
  intros R I. pose proof (given_from _ _ _ _ R I) as Gv. split; [intros ->; exact Gv|]. split; [intros k ->; exact Gv|]. intros h H. destruct src as [|k|k]; try discriminate H. destruct Gv as (h' & N & Q). cbn in H. congruence.
Qed.
Corollary honest t s x src : (forall x, ~ g_own G x) -> (forall h x, ~ g_instead G h x) -> PairR t s -> In (x, src) (gives (F := F) t) -> exists h, hand_of cd sd t src = Some h /\ g_pass G h x.
Proof.
  intros N1 N2 R I. pose proof (given_from _ _ _ _ R I) as Gv. destruct src as [|k|k]; [destruct (N1 _ Gv)|destruct Gv as (h & N & Q); exists h; split; assumption|destruct Gv as (h & _ & Q); destruct (N2 _ _ Q)].
Qed.

(** ** What the record cannot show *)
Definition boastful : program F := mkProgram F (g_send G) (g_ask G) (fun _ _ => False) (fun _ _ => False) (fun _ => True).
Definition unlabel (e : pev F) : pev F := match e with PGive e srcs => PGive (F := F) e (map (fun _ => HFXProxy.Own) srcs) | e => e end.
Local Abbreviation un t := (map unlabel t).
Lemma unlabel_same t : down_ev (F := F) (un t) = down_ev (F := F) t /\ (forall c, up_ev (F := F) c (un t) = up_ev (F := F) c t) /\ holds (F := F) (un t) = holds (F := F) t /\ picks (F := F) (un t) = picks (F := F) t /\ sends (F := F) (un t) = sends (F := F) t /\ conns (F := F) (un t) = conns (F := F) t.
Proof.
  induction t as [|e t (A & B & C & D & E & H)]; [repeat split|]. unfold down_ev, up_ev, holds, picks, sends, conns in *. cbn [map flat_map]. rewrite A, C, D, E, H. repeat split; [now destruct e|intros c; rewrite B; now destruct e|now destruct e..].
Qed.
Theorem unlabel_run t s : PairR t s -> Pair rd ru cd sd cu su boastful (un t) s.
Proof.
  unfold Pair. induction 1 as [|t s e s' _ IH S]; [constructor|]. rewrite map_app. refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ IH _). destruct (unlabel_same t) as (_ & Eu & Eh & Ep & _).
  destruct S as [d ups e d' X B|d ups e d' srcs X B Gv|d l b e b' m X B|d l b e b' m x src X B M|s e s' In S].
  - now constructor.
  - apply J_give; [exact X|exact B|]. clear - Gv. induction Gv; constructor; [exact I|assumption].
  - now constructor.
  - cbn [unlabel]. econstructor; [exact X|exact B|]. destruct src as [k|]; [|exact M]. destruct M as (i & v & N & Q). exists i, v. rewrite Eh. auto.
  - destruct S; try discriminate In; cbn [unlabel]; apply QAPair.J_own; try exact In; constructor; try assumption. destruct H as (k & s0 & A & B & C). exists k, s0. split; [exact A|]. split; [exact B|]. rewrite Eu. exact C.
Qed.
Theorem unlabel_conns t : conns (F := F) (un t) = conns (F := F) t.
Proof. apply unlabel_same. Qed.
Lemma unlabel_own t x src : In (x, src) (gives (F := F) (un t)) -> src = HFXProxy.Own.
Proof.
  unfold gives. rewrite in_flat_map. intros (e & I & J). apply in_map_iff in I as (e0 & <- & _). destruct e0; try contradiction J. cbn in J. apply in_combine_r in J. apply in_map_iff in J as (? & <- & _). reflexivity.
Qed.
Theorem unlabel_step t : Fair_hops cd sd t -> InStep cd sd (un t).
Proof.
  intros Fh. destruct (unlabel_same t) as (Ed & Eu & _). assert (N : forall x src h, Began cd sd (un t) x src -> hand_of cd sd (un t) src = Some h -> False).
  { intros x src h B H. rewrite (unlabel_own _ _ _ (proj2 (began_put _ _ _ _ _ B))) in H. discriminate H. }
  split; [|split; [intros x src h B H; destruct (N _ _ _ B H)|intros x src h w g l s B H; destruct (N _ _ _ B H)]].
  intros h. specialize (Fh h). destruct h as [c|]; cbn [TRAcross.hop_ev] in *; [rewrite Eu|rewrite Ed]; exact Fh.
Qed.
End Trust.
