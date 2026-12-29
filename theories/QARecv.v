(** * QA-III, QA34 and QA35 (file QARecv): the rule by which responses are
      read taken out

    [QARead.Run] has the rule for reading requests as a parameter; the
    gateway still reads responses by HF's.  Here that is a parameter as
    well: which octets it takes for a response, and which it passes over
    as one that it can not use.  Whether it goes on after that, whom the
    response is put to, and the states and events are HF-X's.

    - [recv_std], [qa_pair_recv_std]: with HF's rule the executions are the
      ones there were, of one connection and of an intermediary.  The
      latter is [QAPair.Joint] with another relation upstream, so its
      projections and records hold as they are ([qa_pair_recv_up]);
    - [heard_there], [heard_next] (QA35): where a response was taken to begin and to
      end is in the event, and the octets there are those that came in,
      each response behind the last;
    - [any_end]: wherever HF's gateway reads a response in an execution,
      one with another rule can take it to end anywhere else in what has
      come in; and then SD-2.0's [TREnd.BadEnd] holds.  So the condition
      [EndGrounded], which no execution of HF-X fails, has something to
      find here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HFXProxy TREnd QARead QAPair.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The rule *)
(** Of the ending of the input, the request that is answered, and the
    octets not gone over yet: which response is taken, what is left, and
    what that means for the connection; or that one of this status is
    passed over, and what is left. *)
Record krule := mkKrule {
  kr_read : ending -> request -> bytes -> response -> bytes -> conn -> Prop;
  kr_skip : ending -> request -> bytes -> nat -> bytes -> Prop }.
Definition kstd (c : ccfg) : krule := mkKrule
  (fun e q x r z ck => ClientSays (c_role c) e (req_method q) x (CRead r z ck))
  (fun e q x st z => ClientSays (c_role c) e (req_method q) x CRefuse /\ Skipped (req_method q) x st z).
Definition kany : krule := mkKrule (fun _ _ _ _ _ _ => True) (fun _ _ _ _ _ => True).
Definition KWithin (r r' : krule) : Prop := (forall e q x rs z ck, kr_read r e q x rs z ck -> kr_read r' e q x rs z ck) /\ (forall e q x st z, kr_skip r e q x st z -> kr_skip r' e q x st z).
Definition KAsks (h : krule) (c : ccfg) (e : xev) (k : cconn) : Prop := match e with
  | XcRead _ r a z fin m => reads k /\ exists q os ck, c_wait k = q :: os /\ kr_read h (c_end k) q (c_in k) r (skipn (z - a) (c_in k)) ck /\ fin = is_final q r /\
      m = (if fin then match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end else if says_close (rsp_fields r) then MClosed else c_mode k)
  | XcSkip _ st a z fin m => reads k /\ exists q os, c_wait k = q :: os /\ kr_skip h (c_end k) q (c_in k) st (skipn (z - a) (c_in k)) /\
      fin = negb (interim_up (offers_upgrade q) st) /\ m = (if fin then after_final q (c_mode k) else c_mode k)
  | _ => KOccurs c e k end.
Definition RAsks (h : krule) (r : rule) (c : ccfg) (d : scfg) (e : xev) (b : cconn * sconn) : Prop :=
  let k := fst b in let s := snd b in let k' := kapply e k in
  if server_ev e then Asks r c d e b else KAsks h c e k /\ Begins (c_all k') (s_out s) /\ FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s).
Definition RStep (h : krule) (r : rule) (c : ccfg) (d : scfg) (b : cconn * sconn) (e : xev) (b' : cconn * sconn) : Prop := RAsks h r c d e b /\ b' = xapply e b /\ xfacts e b.
Inductive RRun (h : krule) (r : rule) (c : ccfg) (d : scfg) : list xev -> cconn * sconn -> Prop :=
| RR_here : RRun h r c d [] jfresh
| RR_step t b e b' : RRun h r c d t b -> RStep h r c d b e b' -> RRun h r c d (t ++ [e]) b'.

(** ** HF's rule gives the executions back *)
Lemma asks_std c e k : KAsks (kstd c) c e k <-> KOccurs c e k.
Proof. destruct e; try reflexivity. cbn. split; intros (R & q & os & H); (split; [exact R|]); exists q, os; tauto. Qed.
Theorem rstep_std r c d b e b' : RStep (kstd c) r c d b e b' <-> QARead.Step r c d b e b'.
Proof. unfold RStep, QARead.Step, RAsks, Asks. destruct (server_ev e); [reflexivity|]. rewrite asks_std. reflexivity. Qed.
Theorem recv_std r c d t b : RRun (kstd c) r c d t b <-> QARead.Run r c d t b.
Proof. split; induction 1 as [|t b e b' _ IH S]; try constructor; (econstructor; [exact IH|]); now apply rstep_std. Qed.
Corollary recv_hf c d t b : RRun (kstd c) (std d) c d t b <-> XRun c d t b.
Proof. rewrite recv_std. apply run_std. Qed.
Lemma rstep_more h h' r r' c d b e b' : KWithin h h' -> Within r r' -> RStep h r c d b e b' -> RStep h' r' c d b e b'.
Proof.
  intros (K1 & K2) W (O & X). split; [|exact X]. unfold RAsks in *. destruct (server_ev e) eqn:Sv.
  - destruct (QARead.step_more r r' c d b e b' W (conj O X)) as (O' & _). exact O'.
  - destruct O as (O & Y). split; [|exact Y]. destruct e; try exact O; cbn [KAsks] in *; [destruct O as (R & q & os & ck & A & B & C)|destruct O as (R & q & os & A & B & C)]; (split; [exact R|]); [exists q, os, ck|exists q, os]; auto.
Qed.
Theorem recv_more h h' r r' c d t b : KWithin h h' -> Within r r' -> RRun h r c d t b -> RRun h' r' c d t b.
Proof. intros K W. induction 1 as [|t b e b' _ IH S]; [constructor|]. econstructor; [exact IH|exact (rstep_more _ _ _ _ _ _ _ _ _ K W S)]. Qed.

(** ** Behind an intermediary *)
Section Between.
Variables (h : krule) (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Definition PairR (h : krule) (G : program F) : list (pev F) -> pst F -> Prop := Joint (F := F) (QARead.Step rd cd sd) (RStep h ru cu su) G cu su jfresh.
Theorem qa_pair_recv_std G t s : PairR (kstd cu) G t s <-> Pair rd ru cd sd cu su G t s.
Proof. split; apply joint_more; try (intros; assumption); intros l b e b' _; apply rstep_std. Qed.
Theorem qa_pair_recv_up G t s c : PairR h G t s -> exists b, RRun h ru cu su (up_ev c t) b.
Proof.
  intros R. destruct (joint_up _ _ _ _ _ _ _ _ _ R) as (H & N). destruct (nth_error (p_up s) c) as [b|] eqn:E.
  - exists b. specialize (H _ _ E). clear -H. induction H as [|l b e b' _ IH S]; [constructor|econstructor; eassumption].
  - exists jfresh. rewrite (N _ (proj1 (nth_error_None _ _) E)). constructor.
Qed.
End Between.

(** ** Where a response was taken to begin and end (QA35) *)
Section Heard.
Variables (h : krule) (r : rule) (c : ccfg) (d : scfg).
Definition heard1 (n : nat) (e : xev) : nat := match e with XcRead _ _ _ z _ _ | XcSkip _ _ _ z _ _ | XcExtra _ z => z | _ => n end.
Definition heard (t : list xev) : nat := fold_left heard1 t 0.
Theorem heard_there t k s : RRun h r c d t (k, s) -> c_all k = ins ToClient t /\ kpos k = heard t /\ heard t <= len (ins ToClient t) /\ c_in k = skipn (heard t) (ins ToClient t).
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH S]; intros k s Eb; [injection Eb as <- <-; cbn; auto|].
  destruct (IH _ _ eq_refl) as (A & P & L & I). destruct S as (_ & -> & Fa). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as <- _. unfold heard in *. rewrite fold_left_app, ins_app. cbn [fold_left].
  assert (Sk : forall a z, a = kpos k0 -> a <= z -> skipn (z - a) (c_in k0) = skipn z (c_all k0)) by (intros a z -> Le; rewrite I, skipn_skipn, P, A; f_equal; unfold heard in P; lia).
  assert (Lk : len (c_in k0) = len (c_all k0) - fold_left heard1 t 0) by (rewrite I, A; apply length_skipn).
  destruct e; cbn [kapply with_mode c_all c_in heard1 xfacts fst snd] in *; unfold kpos in *; cbn [c_all c_in]; unfold ins; cbn [flat_map got]; rewrite ?app_nil_r; fold (ins ToClient t); try (exact (conj A (conj P (conj L I)))).
  - rewrite !length_app, <- A. split; [reflexivity|]. split; [lia|]. split; [lia|]. rewrite I, A. symmetry. apply skip_in. exact L.
  - destruct Fa as (_ & Ea & Le & _). rewrite Sk by (unfold kpos; lia). rewrite length_skipn, <- A. split; [reflexivity|]. split; [lia|]. split; [lia|reflexivity].
  - destruct Fa as (_ & Ea & Le & _). rewrite Sk by (unfold kpos; lia). rewrite length_skipn, <- A. split; [reflexivity|]. split; [lia|]. split; [lia|reflexivity].
  - destruct Fa as (Ea & Ee & _). rewrite Sk by (unfold kpos; lia). rewrite length_skipn, <- A. split; [reflexivity|]. split; [lia|]. split; [lia|reflexivity].
Qed.
(** Each begins where what came before was taken to end. *)
Theorem heard_next t1 e t2 b i a z fin : RRun h r c d (t1 ++ e :: t2) b -> Declares e i a z fin -> a = heard t1 /\ a <= z <= len (ins ToClient t1).
Proof.
  revert b. induction t2 as [|x t2 IH] using rev_ind; intros b R D.
  - inversion R as [E|t0 b0 e0 b1 R0 (_ & _ & Fa) E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->]. destruct b0 as [k s]. destruct (heard_there _ _ _ R0) as (A & P & _).
    destruct D; cbn [xfacts fst snd] in Fa; destruct Fa as (_ & -> & Le & _); rewrite P, A in *; lia.
  - rewrite app_comm_cons, app_assoc in R. inversion R as [E|t0 b0 e0 b1 R0 _ E]; [destruct (t1 ++ e :: t2); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0 D).
Qed.
End Heard.

(** ** Another rule, another end *)
Theorem any_end c d t k s i r a z0 fin m b z : XRun c d t (k, s) -> XStep c d (k, s) (XcRead i r a z0 fin m) b -> a < z <= len (ins ToClient t) -> z <> z0 ->
  exists b', RRun kany (std d) c d (t ++ [XcRead i r a z fin m]) b' /\ BadEnd (t ++ [XcRead i r a z fin m]).
Proof.
  intros R S Lz N. eexists. split.
  - eapply RR_step.
    + refine (recv_more (kstd c) kany (std d) (std d) c d _ _ _ _ (proj2 (recv_hf _ _ _ _) R)); [split; intros; exact I|split; [|split]; intros; assumption].
    + destruct S as (O & _ & Fa). cbn [Occurs server_ev fst snd] in O. split; [|split; [reflexivity|]].
      * unfold RAsks. cbn [server_ev fst snd KAsks]. destruct O as ((Rd & q & os & ck & W & _ & E & M) & Y). split; [|exact Y]. split; [exact Rd|]. exists q, os, ck. cbn [kr_read kany]. auto.
      * cbn [xfacts fst snd] in *. destruct Fa as (E1 & E2 & Le & X). split; [exact E1|]. split; [exact E2|]. split; [|exact X]. destruct (run_there _ _ _ _ _ R) as (A & _). rewrite A. exact Lz.
  - apply (bad_when t _ [] i a z fin (D_read _ _ _ _ _ _)). intros E. pose proof (run_grounded c d t (XcRead i r a z0 fin m) [] b i a z0 fin (XR_step _ _ _ _ _ _ R S) (D_read _ _ _ _ _ _)) as E0.
    destruct (end_one _ _ _ _ _ _ _ (run_quiet _ _ _ _ R) E E0) as (X & _). exact (N X).
Qed.
