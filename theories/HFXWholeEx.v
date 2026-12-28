(** * HF-X-III, HFX-F07 (file HFXWholeEx): the four cases, as executions

    The client's request has two octets of content.

    - [idle_left_early]: the intermediary reads the header section, takes
      the request in hand and gives it up: it is [Idle] and [Left], and it
      was never received whole;
    - [whole_after_left]: the content comes after that and the request is
      read whole.  It is then [Complete], [Idle] and [Left], and still was
      not given up after it had been received ([LeftWhole]): the order
      counts;
    - [whole_open]: a request received whole, not given up: it may still
      be sent on;
    - [whole_forsaken]: the same request given up: [Forsaken], and never
      sent on by an intermediary that keeps to it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFExpectEx HFExpectConnEx HFXRun HFXEvents HFXInst HFXProxy HFXHops HFXPairEx HFXOctets HFXOctetsEx HFXEnds HFXEndsEx HFXFate HFXStatus HFXStatusEx HFXWhole.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation Runs := (LRun F copier cx origin2 jfresh).
Definition ee := hd_e ++ bd.
Definition headed_run : list (pev F) := [@PDown F (XcStart 0 q_e ee 0); @PDown F (XcWrite ee); @PDown F (XsArrive hd_e); @PDown F (XsHead 0 q_e); @PHold F 0 (HFXProxy.Headed q_e)].
Definition rest_run : list (pev F) := [@PDown F (XsArrive bd); @PDown F (XsTake 0 (Took q_e) 0 (length ee) Reading false)].
Ltac dn e := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b) in assert (X : XStep cl2 px b e b');
  [clear R|let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_down F G c d t b u e b' X eq_refl)) as R'; clear R X; cbn [app] in R'] end.
Lemma headed_runs : exists s, PRun copier cx origin2 jfresh headed_run s /\ exists s', PRun copier cx origin2 jfresh (headed_run ++ rest_run) s'.
Proof.
  start copier. dn (XcStart 0 q_e ee 0).
  { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_start c d k s q_e _ _ _ fine_e _ _ _) end; yes. }
  dn (XcWrite ee); [side|]. dn (XsArrive hd_e); [side|].
  dn (XsHead 0 q_e). { plain; [split; [reflexivity|split; [reflexivity|exact head_e1]]|exact (fin_same _ _ _ _)|split; reflexivity]. }
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (Sh : f_shows F b 0 (HFXProxy.Headed q_e)) by (split; reflexivity); pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_hold F G c d t b u 0 _ Sh)) as R1; clear R; cbn [app] in R1; exists (mkPst (F := F) b u); split; [exact R1|] end.
  dn (XsArrive bd); [side|]. dn (XsTake 0 (Took q_e) 0 (length ee) Reading false).
  { pose proof (req_e []) as R0. rewrite app_nil_r in R0. assert (Ps : ReqPersists true q_e) by (apply persists_iff; split; [reflexivity|left; vm_compute; lia]). plain.
    - split; [reflexivity|]. split; [exact (R1_rest _ _ _ q_e _ false Reading _ R0 (or_intror (conj eq_refl (conj eq_refl Ps))))|]. apply E_took; [intros N; destruct (N Ps)|discriminate].
    - exact (fin_same _ _ _ _).
    - split; [reflexivity|]. split; [reflexivity|]. vm_compute. lia. }
  match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
Definition early_h : list (lev F) := map (LDo F) headed_run ++ [LLeave F 0].
Lemma early_left : Left F early_h 0 /\ Idle F early_h 0 /\ LeftEarly cl2 px early_h 0 /\ ~ Complete cl2 px early_h 0.
Proof.
  assert (N : ~ Complete cl2 px early_h 0) by (intros (q & a & e & [])). split; [exists 0, (HFXProxy.Headed q_e); split; [cbn; tauto|reflexivity]|].
  split; [split; [exists (HFXProxy.Headed q_e); left; reflexivity|split; [intros (x & k & v & [] & _)|intros (x & src & [] & _)]]|]. split; [|exact N].
  exists (map (LDo F) headed_run), 0, (HFXProxy.Headed q_e), []. split; [reflexivity|]. split; [reflexivity|]. intros (q & a & e & []).
Qed.
Lemma early_runs : exists s, Runs early_h s.
Proof. destruct headed_runs as (s & R & _). exists s. apply LR_leave; [exact (proj1 (l_lift _ _ _ _ _ _ _ R))|cbn; lia]. Qed.
Theorem idle_left_early : exists s, Runs early_h s /\ Idle F early_h 0 /\ Left F early_h 0 /\ LeftEarly cl2 px early_h 0 /\ ~ Complete cl2 px early_h 0 /\ ~ LeftWhole cl2 px early_h 0.
Proof.
  destruct early_runs as (s & R). exists s. destruct early_left as (L & Id & E & N). split; [exact R|]. split; [exact Id|]. split; [exact L|]. split; [exact E|]. split; [exact N|]. intros W. exact (N (left_whole_complete _ _ _ _ W)).
Qed.
Theorem whole_after_left : exists s, let h := early_h ++ map (LDo F) rest_run in Runs h s /\ Complete cl2 px h 0 /\ Idle F h 0 /\ Left F h 0 /\ LeftEarly cl2 px h 0 /\ ~ LeftWhole cl2 px h 0.
Proof.
  destruct headed_runs as (s0 & R0 & s1 & R1). destruct early_runs as (s & Rl).
  assert (R : exists s, Runs (early_h ++ map (LDo F) rest_run) s).
  { change (headed_run ++ rest_run) with ((headed_run ++ [@PDown F (XsArrive bd)]) ++ [@PDown F (XsTake 0 (Took q_e) 0 (length ee) Reading false)]) in R1.
    destruct (prun_last _ _ _ _ _ _ _ _ R1) as (s2 & R2 & S2). destruct (prun_last _ _ _ _ _ _ _ _ R2) as (s3 & R3 & S3). exists s1.
    change (early_h ++ map (LDo F) rest_run) with ((early_h ++ [LDo F (@PDown F (XsArrive bd))]) ++ [LDo F (@PDown F (XsTake 0 (Took q_e) 0 (length ee) Reading false))]).
    apply (LR_do _ _ _ _ _ _ s2); [|exact S2]. apply (LR_do _ _ _ _ _ _ s3); [|exact S3]. apply LR_leave; [exact (proj1 (l_lift _ _ _ _ _ _ _ R3))|cbn; lia]. }
  destruct R as (s2 & R). exists s2. split; [exact R|]. split; [exists q_e, 0, (length ee); left; reflexivity|]. destruct early_left as (L & _ & E & _).
  split; [split; [exists (HFXProxy.Headed q_e); left; reflexivity|split; [intros (x & k & v & [] & _)|intros (x & src & [] & _)]]|].
  split; [exact (proj2 (proj2 (proj2 (disposed_stays F _ _ 0))) L)|]. split; [exact (left_at_stays _ _ _ _ _ _ E)|].
  intros (h1 & k & v & h2 & Eh & _ & C). assert (h1 = map (LDo F) headed_run) as ->.
  { clear - Eh. cbn in Eh. do 5 (destruct h1 as [|? h1]; [discriminate Eh|]; injection Eh as <- Eh). destruct h1 as [|? h1]; [reflexivity|]. injection Eh as _ Eh. destruct h1 as [|? [|? [|? ?]]]; discriminate Eh. }
  destruct C as (q & a & e & []).
Qed.

(** ** Received whole *)
Lemma kept_acts (t : list (pev F)) : Kept F (map (LDo F) t).
Proof. intros h1 e h2 E. assert (I : In e (map (LDo F) t)) by (rewrite E; apply in_or_app; right; left; reflexivity). apply in_map_iff in I as (e0 & <- & _). exact I. Qed.
Definition whole_h : list (lev F) := map (LDo F) gone_client.
Lemma whole_runs : exists s, Runs whole_h s.
Proof. destruct held_idle as (s & _ & R & _). exists s. exact R. Qed.
Theorem whole_open : exists s, Runs whole_h s /\ Complete cl2 px whole_h 0 /\ Idle F whole_h 0 /\ ~ Left F whole_h 0 /\ MaySend cl2 cx px origin2 copier whole_h 0.
Proof.
  destruct held_idle as (s & _ & R & (H & N & P) & _). exists s. split; [exact R|]. split; [exists qa, 0, (length ga); left; reflexivity|]. split; [exact (conj H (conj N P))|].
  assert (Nl : ~ Left F whole_h 0) by (intros (k & v & [] & _)). split; [exact Nl|].
  refine (may_send _ _ _ _ _ whole_h s 0 0 (Whole qa) qa R (kept_acts _) eq_refl Nl N eq_refl _). exists ga, false. split; [exact fine_a|]. discriminate.
Qed.
Theorem whole_forsaken : exists s, let h := whole_h ++ [LLeave F 0] in Runs h s /\ Forsaken cl2 px h 0 /\ ~ MaySend cl2 cx px origin2 copier h 0.
Proof.
  destruct whole_open as (s & R & C & (H & N & P) & _). exists s. assert (Rl : Runs (whole_h ++ [LLeave F 0]) s) by (apply LR_leave; [exact R|cbn; lia]). split; [exact Rl|].
  assert (Fs : Forsaken cl2 px (whole_h ++ [LLeave F 0]) 0).
  { constructor; [exists whole_h, 0, (Whole qa), []; split; [reflexivity|]; split; [reflexivity|exact C]|exact N|exact P|]. intros h1 e h2 E. destruct e as [e|k|k i]; [exact I|..].
    - assert (h2 = []) as ->. { clear - E. cbn in E. do 7 (destruct h1 as [|? h1]; [discriminate E|]; injection E as <- E). destruct h1 as [|? [|? ?]]; [injection E as _ E; symmetry; exact E|discriminate E..]. }
      intros (x & k' & [] & _).
    - exfalso. cbn in E. do 8 (destruct h1 as [|? h1]; [discriminate E|]; injection E as <- E). destruct h1; discriminate E. }
  split; [exact Fs|exact (proj2 (proj2 (proj2 (forsaken_facts _ _ _ _ _ _ _ _ Rl Fs))))].
Qed.
