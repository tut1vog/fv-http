(** * HF-X-III, HFX-F07 to HFX-F09 (file HFXWhole): received whole, given up
      for whom, and what is decided

    *** Received whole (F07)

    That an intermediary has a request in hand ([HFXStatus.Held]) does not
    say that it received it whole: HTTP/1.1 downstream shows a request
    also by its header section alone ([HFXProxy.Headed]).  [Complete h i]:
    the server side of the intermediary took request [i] with all of its
    content ([XsTake], one event).  It is a fact of the connection and not
    of the hand.

    - [take_whole]: at such an event every octet of the request that the
      client began as the [i]-th has arrived, and what was taken is that
      request; [held_whole]: a request in hand as [Whole] is [Complete];
      [headed_not_yet]: one that is taken in hand by its header section is
      not, at that moment;
    - four cases, by when it was given up:

          LeftEarly h i         given up while it was not [Complete]
          LeftWhole h i         given up when it was
          Complete, no Left     nothing given up: it may still be sent on
                                ([may_send])
          LeftWhole, Kept       it is never sent on ([left_whole_final])

    [Idle] with [Left] is the first or the second ([left_when]); so it is
    no evidence that the request was received whole
    ([HFXWholeEx.idle_left_early]).  [Forsaken] is what the second and the
    fourth say together.

    *** Whose response was given up (F08)

    [LDrop k i] declares that the response in hand [k] was for request
    [i], and nothing in [LRun] checks it ([HXRtFaithful.wrong_label]).
    [Faithful]: every such label is true, that is, the response was read
    for a request that had been made of request [i] downstream.  It is a
    property to be proved of an adapter ([HXRtAbort]'s: [HXRtFaithful]).

    *** Done, never, open (F09)

    They exclude each other on executions ([three_apart]).  That one of
    them holds needs that two questions are decided ([three_cover]); for
    all facts at once it is the excluded middle ([cover_classical]), which
    is not assumed here: without it, no more than [three_not_not]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole HFGiven HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops HFXOctets HFXEnds HFXFate HFXStatus.
Import ListNotations.

Set Default Goal Selector "!".

(** ** One connection: what is taken has arrived whole *)
Definition TextOf (q : request) (u : bytes) : Prop := exists c, ReqOctets strict u q c.
Lemma sequence_whole px lim lv qs us : Forall2 TextOf qs us -> forall x l m z b i q', Sequence px lim lv x l m z -> concat us = x ++ b -> nth_error l i = Some (Took q') ->
  exists q, nth_error qs i = Some q /\ req_sim q q' /\ length (concat (firstn (S i) us)) <= length x.
Proof.
  induction 1 as [|q u qs us (c & U) T IH]; intros x l m z b i q' H E N; cbn [concat] in E.
  - symmetry in E. apply app_eq_nil in E as [-> _]. exfalso.
    assert (Nr : forall q r c, ~ Req lenient_req [] q r c). { intros q r c R. apply req_octets in R as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    assert (Np : forall r, ~ PassedBy px [] r). { intros r P. destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    destruct l as [|a l]; [destruct i; discriminate N|]. apply sequence_uncons in H. destruct a as [q|st a|a0]; [destruct H as (r & c & R & _); exact (Nr _ _ _ R)| |destruct H as (-> & _); destruct i as [|[|i]]; discriminate N].
    destruct H as (_ & [->|(r & P & _)]); [destruct i as [|[|i]]; discriminate N|exact (Np _ P)].
  - pose proof (proj2 U (concat us)) as R0. cbv beta in R0. rewrite E in R0. destruct l as [|a l]; [destruct i; discriminate N|]. apply sequence_uncons in H.
    assert (Len : forall r, concat us = r ++ b -> length x = length u + length r) by (intros r Er; apply (f_equal (@length _)) in E, Er; rewrite !length_app in *; lia).
    destruct i as [|i].
    + injection N as ->. destruct H as (r & c' & R & _). destruct (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R)) as [Er S]. exists q. split; [reflexivity|]. split; [exact S|].
      cbn [firstn concat]. rewrite app_nil_r, (Len _ Er). lia.
    + cbn [nth_error] in N |- *. assert (K : l = [] \/ exists r, concat us = r ++ b /\ Sequence px lim lv r l m z).
      { destruct a as [q0|st a|a0]; [| |left; exact (proj1 H)].
        - destruct H as (r & c' & R & _ & [->|H]); [auto|]. right. exists r. split; [|exact H]. exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R))).
        - destruct H as (_ & [->|(r & P & H)]); [auto|]. right. exists r. split; [|exact H]. symmetry. exact (passed_end strict _ _ _ _ _ eq_refl R0 (passed_more _ _ b (passed_by_passed _ _ _ P))). }
      destruct K as [->|(r & Ev & K)]; [destruct i; discriminate N|]. destruct (IH _ _ _ _ _ _ _ K Ev N) as (q1 & N1 & S1 & L1). exists q1. split; [exact N1|]. split; [exact S1|].
      change (firstn (S (S i)) (u :: us)) with (u :: firstn (S i) us). cbn [concat]. rewrite length_app, (Len _ Ev). lia.
Qed.
Lemma qinsts_nth qs : forall us i0 a i q, length qs = length us -> nth_error qs i = Some q ->
  exists x, nth_error (qinsts i0 a qs us) i = Some x /\ qi_num x = i0 + i /\ qi_req x = q /\ qi_at x + length (qi_text x) = a + length (concat (firstn (S i) us)).
Proof.
  induction qs as [|q0 qs IH]; intros [|u us] i0 a [|i] q L N; try discriminate; cbn [qinsts nth_error] in *.
  - injection N as ->. eexists. split; [reflexivity|]. cbn. rewrite app_nil_r. auto.
  - destruct (IH us (S i0) (a + length u) i q ltac:(cbn in L; lia) N) as (x & A & B & C & D). exists x. split; [exact A|]. split; [lia|]. split; [exact C|].
    rewrite D. change (firstn (S (S i)) (u :: us)) with (u :: firstn (S i) us). cbn [concat]. rewrite length_app. lia.
Qed.
Theorem take_whole c d t b i q a z : XRun c d t b -> In (mkTaking i (Took q) a z) (takes t) ->
  exists x, nth_error (begun t) i = Some x /\ qi_num x = i /\ req_sim (qi_req x) q /\ ArrivedWhole ToServer t (IReq x).
Proof.
  destruct b as [k s]. intros R I. destruct (takes_log _ _ _ _ _ R) as (El & P). apply In_nth_error in I as (n & N). destruct (P _ _ N) as [En _]. cbn in En. subst n.
  assert (Nl : nth_error (s_log s) i = Some (Took q)) by (rewrite <- El, nth_error_map, N; reflexivity).
  destruct (begun_sent _ _ _ _ _ R) as (us & L & Eb & Ec & F). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & (b & B) & _).
  destruct (sequence_whole _ _ _ _ _ F _ _ _ _ (b ++ c_left k) _ _ (server_log _ _ Rs) ltac:(rewrite Ec, B, <- app_assoc; reflexivity) Nl) as (q0 & N0 & S0 & Le).
  destruct (qinsts_nth _ _ 0 0 _ _ L N0) as (x & Nx & Nu & Q & E). exists x. rewrite Eb. split; [exact Nx|]. split; [exact Nu|]. split; [rewrite Q; exact S0|].
  split.
  - unfold Generated, mades. cbn [made]. assert (I : In x (begun t)) by (rewrite Eb; exact (nth_error_In _ _ Nx)). unfold begun in I. apply in_flat_map in I as (e & Ie & I). apply in_flat_map. exists e. split; [exact Ie|apply in_map; exact I].
  - unfold mi_end. cbn [mi_at mi_text]. rewrite E, <- (ins_state ToServer _ _ _ _ R). exact Le.
Qed.
Lemma committed_dec t i : Committed t i \/ ~ Committed t i.
Proof.
  unfold Committed. induction (takes t) as [|[j en a e] l [IH|IH]]; [right; intros (? & ? & ? & [])|left; destruct IH as (q & a' & e' & I); exists q, a', e'; right; exact I|].
  destruct (Nat.eq_dec j i) as [->|N]; [destruct en as [q|st m|m]|]; [left; exists q, a, e; left; reflexivity|..]; right; intros (q' & a' & e' & [X|X]); try congruence; apply IH; eauto.
Qed.
Lemma committed_more t t' i : Committed t i -> Committed (t ++ t') i.
Proof. intros (q & a & e & I). exists q, a, e. unfold takes in *. rewrite flat_map_app. apply in_or_app. auto. Qed.
Theorem never_committed c d t b i : XRun c d t b -> Over (Reads ToServer) b -> ~ Committed t i -> Never c d t (fun u => Committed u i).
Proof. intros R O N t' b' R' (q & a & e & I). apply N. exists q, a, e. rewrite (no_takes _ _ _ _ _ _ R R' O) in I. exact I. Qed.

(** ** The intermediary *)
Section Whole.
Variables (cd cu : ccfg) (sd su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Implicit Types h : list (lev F).
Local Abbreviation done := (does_ F).
Local Abbreviation Runs := (LRun F G cu su jfresh).

(** The server side took request [i] whole. *)
Definition Complete h (i : nat) : Prop := Committed (down_ev (done h)) i.
Lemma down_app h h' : down_ev (done (h ++ h')) = down_ev (done h) ++ down_ev (done h').
Proof. rewrite does_app. unfold down_ev. apply flat_map_app. Qed.
Theorem complete_arrived h s i : Runs h s -> Complete h i -> exists x q, nth_error (begun (down_ev (done h))) i = Some x /\ qi_num x = i /\ req_sim (qi_req x) q /\ ArrivedWhole ToServer (down_ev (done h)) (IReq x) /\
  nth_error (s_log (snd (p_dn s))) i = Some (Took q).
Proof.
  intros R (q & a & e & I). pose proof (h1_down _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R)) as D. destruct (take_whole _ _ _ _ _ _ _ _ D I) as (x & A & B & C & W). exists x, q.
  split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact W|]. destruct (p_dn s) as [k s0]. destruct (takes_log _ _ _ _ _ D) as (El & P). apply In_nth_error in I as (n & N). destruct (P _ _ N) as [En _]. cbn in En. subst n.
  cbn [snd]. rewrite <- El, nth_error_map, N. reflexivity.
Qed.
Theorem complete_stays h h' i : Complete h i -> Complete (h ++ h') i.
Proof. unfold Complete. rewrite down_app. apply committed_more. Qed.
(** What is in hand as whole was received whole; what is taken in hand by
    its header section was not, then. *)
Theorem held_whole h s i q : Runs h s -> In (i, Whole q) (holds (done h)) -> Complete h i.
Proof.
  intros R I. apply In_nth_error in I as (k & N). destruct (hold_cause _ _ _ _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R) N) as (t1 & t2 & s1 & E & _ & R1 & Sh). unfold Complete. rewrite E.
  destruct (records_kept F t1 (@PHold F i (Whole q) :: t2)) as (_ & _ & _ & _ & -> & _). apply committed_more. pose proof (h1_down _ _ _ _ _ _ _ R1) as D. destruct (p_dn s1) as [k1 s0]. cbn in Sh.
  destruct (takes_nth _ _ _ _ _ _ _ D Sh) as ([j en a e] & Nx & En & Ee). cbn in En, Ee. subst j en. exists q, a, e. exact (nth_error_In _ _ Nx).
Qed.
Theorem headed_not_yet h1 h2 s i q : Runs (h1 ++ LDo F (@PHold F i (HFXProxy.Headed q)) :: h2) s -> ~ Complete h1 i.
Proof.
  intros R (q' & a & e & I). change (LDo F (@PHold F i (HFXProxy.Headed q)) :: h2) with ([LDo F (@PHold F i (HFXProxy.Headed q))] ++ h2) in R. rewrite app_assoc in R. destruct (l_prefix _ _ _ _ _ _ _ _ R) as (s1 & R1). pose proof (l_erase _ _ _ _ _ _ _ R1) as P. rewrite does_app in P.
  destruct (prun_last _ _ _ _ _ _ _ _ P) as (s0 & P0 & S). pose proof (h1_down _ _ _ _ _ _ _ P0) as D. inversion S as [| | | | |d ups i0 v Sh E1 E2 E3|]; subst. cbn [p_dn] in D. destruct d as [k0 sc]. destruct Sh as [-> _]. cbn [snd] in *.
  destruct (takes_log _ _ _ _ _ D) as (El & Pn). apply In_nth_error in I as (n & N). destruct (Pn _ _ N) as [En _]. cbn in En. subst n. assert (L : length (s_log sc) < length (takes (down_ev (done h1)))) by (apply nth_error_Some; rewrite N; discriminate). rewrite <- El, length_map in L. lia.
Qed.

(** *** Given up when? *)
Definition LeftAt (P : list (lev F) -> Prop) h (i : nat) : Prop := exists h1 k v h2, h = h1 ++ LLeave F k :: h2 /\ nth_error (holds (done h1)) k = Some (i, v) /\ P h1.
Definition LeftEarly h i := LeftAt (fun h1 => ~ Complete h1 i) h i.
Definition LeftWhole h i := LeftAt (fun h1 => Complete h1 i) h i.
Lemma left_at h s i : Runs h s -> Left F h i <-> LeftAt (fun _ => True) h i.
Proof.
  intros R. split.
  - intros (k & v & I & N). unfold leaves in I. apply in_flat_map in I as (e & Ie & I). destruct e as [e|k0|k0 i0]; try contradiction I. destruct I as [->|[]]. apply in_split in Ie as (h1 & h2 & ->).
    destruct (leave_cause _ _ _ _ _ _ _ _ _ R) as (x & Nx). exists h1, k, v, h2. split; [reflexivity|]. split; [|exact I]. rewrite does_app, (proj1 (records_kept F _ _)), (nth_kept _ _ _ _ Nx) in N. congruence.
  - intros (h1 & k & v & h2 & -> & N & _). exists k, v. split; [unfold leaves; rewrite flat_map_app; apply in_or_app; right; left; reflexivity|]. rewrite does_app, (proj1 (records_kept F _ _)). apply nth_kept. exact N.
Qed.
Theorem left_when h s i : Runs h s -> Left F h i <-> LeftEarly h i \/ LeftWhole h i.
Proof.
  intros R. rewrite (left_at _ _ _ R). split.
  - intros (h1 & k & v & h2 & E & N & _). destruct (committed_dec (down_ev (done h1)) i) as [C|C]; [right|left]; exists h1, k, v, h2; auto.
  - intros [(h1 & k & v & h2 & E & N & _)|(h1 & k & v & h2 & E & N & _)]; exists h1, k, v, h2; auto.
Qed.
Theorem left_whole_complete h i : LeftWhole h i -> Complete h i.
Proof. intros (h1 & k & v & h2 & -> & _ & C). apply complete_stays. exact C. Qed.
Lemma left_at_stays P h h' i : LeftAt P h i -> LeftAt P (h ++ h') i.
Proof. intros (h1 & k & v & h2 & -> & X). exists h1, k, v, (h2 ++ h'). rewrite <- app_assoc. auto. Qed.
(** Given up early, and never received whole: when the reading is over. *)
Theorem early_never h s i : Runs h s -> Over (Reads ToServer) (p_dn s) -> ~ Complete h i -> forall h' s', Runs (h ++ h') s' -> ~ Complete (h ++ h') i.
Proof.
  intros R O N h' s' R'. unfold Complete. pose proof (h1_down _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R')) as D. rewrite down_app in *. exact (never_committed _ _ _ _ _ (h1_down _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R)) O N _ _ D).
Qed.

(** *** Not given up: it may still be sent on *)
Definition MaySend h i : Prop := ~ Sent F h i /\ exists h' s', Runs (h ++ h') s' /\ Kept F (h ++ h') /\ Sent F (h ++ h') i.
(** It may begin [q] on a connection of its own. *)
Definition Beginnable (q : request) : Prop := exists u cl, ReqOctets strict u q cl /\ SaysAlways (c_persist cu) (req_fields q).
Lemma nth_split_mid {A} (a : list A) x l l' y : a ++ l = l' ++ x :: y -> (exists b, a = l' ++ x :: b) \/ exists b, l = b ++ x :: y.
Proof.
  revert l'. induction a as [|z a IH]; intros [|w l'] E; cbn in E.
  - right. exists []. exact E.
  - right. exists (w :: l'). exact E.
  - injection E as -> _. left. exists a. reflexivity.
  - injection E as -> E. destruct (IH _ E) as [(b & ->)|X]; [left; exists b; reflexivity|auto].
Qed.
Theorem may_send h s i k v q : Runs h s -> Kept F h -> nth_error (holds (done h)) k = Some (i, v) -> ~ Left F h i -> ~ Sent F h i -> g_send G v q -> Beginnable q -> MaySend h i.
Proof.
  intros R K N Nl Ns Gs (u & cl & U & Sa). split; [exact Ns|]. destruct s as [dn ups]. set (e := XcStart 0 q u 0). set (x := mkQinst 0 q u 0). set (h' := [LDo F POpen; LDo F (PSend (length ups) e (Some k))]).
  assert (R1 : Runs (h ++ [LDo F POpen]) (mkPst (F := F) dn (ups ++ [jfresh]))) by (apply (LR_do _ _ _ _ _ _ _ _ _ R); constructor).
  assert (St : XStep cu su jfresh e (xapply e jfresh)).
  { split; [|split; [reflexivity|]].
    - cbn. split; [|split; [exists []; reflexivity|apply fin_same]]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [eauto|]. split; [exact Sa|reflexivity].
    - cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|eauto]. }
  assert (Ed : done (h ++ [LDo F POpen]) = done h ++ [POpen]) by apply does_app.
  assert (R2 : Runs (h ++ h') (mkPst (F := F) dn (ups ++ [xapply e jfresh]))).
  { change h' with ([LDo F POpen] ++ [LDo F (PSend (length ups) e (Some k))]). rewrite app_assoc. apply (LR_do _ _ _ _ _ _ _ _ _ R1). refine (PS_send _ _ _ _ _ dn ups jfresh e (xapply e jfresh) [] x (Some k) St eq_refl _).
    exists i, v. rewrite Ed, (proj1 (records_kept F _ _)). split; [apply nth_kept; exact N|exact Gs]. }
  exists h', (mkPst (F := F) dn (ups ++ [xapply e jfresh])). split; [exact R2|]. assert (Eh : holds (done (h ++ h')) = holds (done h)) by (rewrite does_app, (proj1 (records_kept F _ _)); apply app_nil_r).
  assert (Es : sends (done h') = [mkSending (length ups) x (Some k)]) by reflexivity. split.
  - intros h1 e1 h2 E. destruct (nth_split_mid _ _ _ _ _ E) as [(b & Eb)|(b & Eb)].
    + assert (Eh2 : h2 = b ++ h') by (rewrite Eb, <- app_assoc in E; apply app_inv_head in E; injection E as E; symmetry; exact E). pose proof (K _ _ _ Eb) as K1. destruct e1 as [e1|k1|k1 i1]; [exact I|..]; rewrite Eh2.
      * intros (y & k' & Iy & Sy & (i0 & v0 & v1 & A & B)). rewrite Eh in A, B. rewrite does_app, (proj1 (proj2 (proj2 (records_kept F _ _)))) in Iy. apply in_app_or in Iy as [Iy|Iy]; [apply K1; exists y, k'; split; [exact Iy|]; split; [exact Sy|exists i0, v0, v1; auto]|].
        rewrite Es in Iy. destruct Iy as [<-|[]]. cbn in Sy. injection Sy as <-. rewrite N in B. injection B as <- _. apply Nl. exists k1, v0. split; [|exact A]. rewrite Eb. unfold leaves. rewrite flat_map_app. apply in_or_app. right. left. reflexivity.
      * intros (y & src & k' & Iy & Sy & (a0 & b0 & A & B & C)). assert (Ep : picks (done (h ++ h')) = picks (done h)) by (rewrite does_app, (proj1 (proj2 (records_kept F _ _))); apply app_nil_r). rewrite Ep in A, B.
        rewrite does_app, (proj1 (proj2 (proj2 (proj2 (records_kept F _ _))))) in Iy. apply in_app_or in Iy as [Iy|[]]. apply K1. exists y, src, k'. split; [exact Iy|]. split; [exact Sy|exists a0, b0; auto].
    + destruct b as [|? [|? [|? ?]]]; injection Eb as; subst; first [exact I|discriminate].
  - exists (mkSending (length ups) x (Some k)), k, v. split; [rewrite does_app, (proj1 (proj2 (proj2 (records_kept F _ _)))), Es; apply in_or_app; right; left; reflexivity|]. split; [reflexivity|rewrite Eh; exact N].
Qed.

(** *** Given up, and kept to *)
Theorem left_no_more h s i : Runs h s -> Left F h i -> ~ MaySend h i.
Proof. intros R L (N & h' & s' & R' & K & S). exact (left_unsent _ _ _ _ _ _ _ _ _ R' L N K S). Qed.
(** The request was received whole, was given up after that, was neither
    sent on nor answered, and the intermediary has kept to what it gave
    up. *)
Record Forsaken h i : Prop := { fs_when : LeftWhole h i; fs_unsent : ~ Sent F h i; fs_unsaid : ~ Replied F h i; fs_kept : Kept F h }.
Theorem forsaken_facts h s i : Runs h s -> Forsaken h i -> Complete h i /\ Idle F h i /\ Left F h i /\ ~ MaySend h i.
Proof.
  intros R [W N P _]. assert (L : Left F h i) by (apply (left_when _ _ _ R); auto). split; [exact (left_whole_complete _ _ W)|]. split; [split; [exact (left_held _ _ _ L)|auto]|]. split; [exact L|exact (left_no_more _ _ _ R L)].
Qed.
Theorem left_whole_final h h' s i : Runs (h ++ h') s -> Forsaken h i -> Kept F (h ++ h') -> LeftWhole (h ++ h') i /\ ~ Sent F (h ++ h') i /\ (~ Replied F (h ++ h') i -> Forsaken (h ++ h') i).
Proof.
  intros R [W N P _] K. destruct (l_prefix _ _ _ _ _ _ _ _ R) as (s0 & R0). assert (L : Left F h i) by (apply (left_when _ _ _ R0); auto). pose proof (left_at_stays _ _ h' _ W) as W'. pose proof (left_unsent _ _ _ _ _ _ _ _ _ R L N K) as N'.
  split; [exact W'|]. split; [exact N'|]. intros P'. constructor; assumption.
Qed.
(** Nor answered, once the intermediary answers no more there. *)
Theorem forsaken_stays h h' s s' i : Runs h s -> Over Generates (p_dn s) -> Forsaken h i -> Runs (h ++ h') s' -> Kept F (h ++ h') -> Forsaken (h ++ h') i.
Proof. intros R O S R' K. apply (left_whole_final _ _ _ _ R' S K). exact (unreplied_stays _ _ _ _ _ _ _ _ _ _ R O (fs_unsaid _ _ S) R'). Qed.
End Whole.

(** ** Whose response was given up *)
Section Labels.
Variable F : front.
Variables (G : program F) (cu : ccfg) (su : scfg) (d0 : f_st F).
Implicit Types h : list (lev F).
Local Abbreviation done := (does_ F).
(** Request [j] of connection [c] was made of request [i] downstream:
    [HFXHops.SentFor], for any side downstream. *)
Definition MadeFor (t : list (pev F)) (i c j : nat) : Prop := exists x k v, In x (sends t) /\ sd_conn x = c /\ qi_num (sd_inst x) = j /\ sd_src x = Some k /\ nth_error (holds t) k = Some (i, v).
(** The label that the act gives, and the one that can be shown. *)
Definition Declared h (k i : nat) : Prop := In (k, i) (drops F h).
Definition PickedFor (t : list (pev F)) (k i : nat) : Prop := exists a, nth_error (picks t) k = Some a /\ MadeFor t i (h_conn a) (h_for a).
Definition Faithful h : Prop := forall h1 k i h2, h = h1 ++ LDrop F k i :: h2 -> PickedFor (done h1) k i.
Lemma made_more t t' i c j : MadeFor t i c j -> MadeFor (t ++ t') i c j.
Proof. intros (x & k & v & I & A & B & C & N). exists x, k, v. destruct (records_kept F t t') as (E1 & _ & E3 & _). rewrite E1, E3. split; [apply in_or_app; auto|]. split; [exact A|]. split; [exact B|]. split; [exact C|apply nth_kept; exact N]. Qed.
Lemma picked_more t t' k i : PickedFor t k i -> PickedFor (t ++ t') k i.
Proof. intros (a & N & M). exists a. rewrite (proj1 (proj2 (records_kept F t t'))). split; [apply nth_kept; exact N|apply made_more; exact M]. Qed.
Theorem made_once t s i i' c j : PRun G cu su d0 t s -> MadeFor t i c j -> MadeFor t i' c j -> i = i'.
Proof.
  intros R (r & k & v & I & Ec & Ej & Es & N) (r' & k' & v' & I' & Ec' & Ej' & Es' & N'). pose proof (sends_begun _ _ _ _ _ _ _ c R) as Eb.
  assert (P : forall y, In y (sends t) -> sd_conn y = c -> qi_num (sd_inst y) = j -> nth_error (filter (fun x => sd_conn x =? c) (sends t)) j = Some y).
  { intros y Iy Cy Jy. assert (If : In y (filter (fun x => sd_conn x =? c) (sends t))) by (apply filter_In; split; [exact Iy|apply Nat.eqb_eq; exact Cy]).
    apply In_nth_error in If as (n & Nn). pose proof (map_nth_error sd_inst _ _ Nn) as Nb. rewrite Eb in Nb. destruct (nth_error (p_up s) c) as [[kc sc]|] eqn:Nc.
    - pose proof (proj2 (begun_back _ _ _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ Nc) Nb)) as En. rewrite Jy in En. subst n. exact Nn.
    - apply nth_error_None in Nc. rewrite (proj2 (up_proj _ _ _ _ _ _ _ R) _ Nc) in Nb. destruct n; discriminate Nb. }
  pose proof (P _ I Ec Ej) as A. rewrite (P _ I' Ec' Ej') in A. injection A as ->. congruence.
Qed.
(** The request a response was taken for is settled when it is taken: at
    most one, and it never changes. *)
Theorem picked_once t s k i i' : PRun G cu su d0 t s -> PickedFor t k i -> PickedFor t k i' -> i = i'.
Proof. intros R (a & N & M) (a' & N' & M'). rewrite N in N'. injection N' as <-. exact (made_once _ _ _ _ _ _ R M M'). Qed.
Theorem picked_then t t' s k i a : (forall q, ~ g_ask G q) -> PRun G cu su d0 (t ++ t') s -> nth_error (picks t) k = Some a -> PickedFor (t ++ t') k i -> PickedFor t k i.
Proof.
  intros Na R N P. exists a. split; [exact N|]. destruct (prun_app _ _ _ _ _ _ _ _ R) as (s0 & R0).
  assert (M : exists i0, MadeFor t i0 (h_conn a) (h_for a)).
  { destruct (pick_cause _ _ _ _ _ _ _ _ _ R0 N) as (t1 & t2 & s1 & E & _ & R1 & (k0 & sc & Nc & Nq & _)). destruct (begun_nth _ _ _ _ _ _ _ (proj1 (up_proj _ _ _ _ _ _ _ R1) _ _ Nc) Nq) as (x & Nx & En & _).
    pose proof (nth_error_In _ _ Nx) as Ix. rewrite <- (sends_begun _ _ _ _ _ _ _ _ R1) in Ix. apply in_map_iff in Ix as (y & Ey & Iy). apply filter_In in Iy as [Iy Cy]. apply Nat.eqb_eq in Cy. pose proof Iy as Iy0. apply In_nth_error in Iy as (n & Ny).
    destruct (send_cause _ _ _ _ _ _ _ _ _ R1 Ny) as (ta & e & tb & Et & _ & _ & Md). destruct (sd_src y) as [k1|] eqn:Sy; [|destruct (Na _ Md)]. destruct Md as (i0 & v0 & Nh & _). exists i0. rewrite E. apply made_more.
    exists y, k1, v0. split; [exact Iy0|]. split; [exact Cy|]. split; [rewrite Ey; exact En|]. split; [exact Sy|]. rewrite Et, (proj1 (records_kept F _ _)). apply nth_kept. exact Nh. }
  destruct M as (i0 & M). rewrite (picked_once _ _ _ _ _ R P (picked_more _ t' _ _ (ex_intro _ a (conj N M)))). exact M.
Qed.
(** With faithful labels the declared request is the one. *)
Theorem declared_true h k i : Faithful h -> Declared h k i -> PickedFor (done h) k i.
Proof.
  intros Fa D. unfold Declared, drops in D. apply in_flat_map in D as (e & Ie & D). destruct e as [e|k0|k0 i0]; try contradiction D. destruct D as [D|[]]. injection D as -> ->. apply in_split in Ie as (h1 & h2 & ->).
  rewrite does_app. apply picked_more. exact (Fa _ _ _ _ eq_refl).
Qed.
Corollary declared_once h s k i i' : LRun F G cu su d0 h s -> Faithful h -> Declared h k i -> Declared h k i' -> i = i'.
Proof. intros R Fa D D'. exact (picked_once _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R) (declared_true _ _ _ Fa D) (declared_true _ _ _ Fa D')). Qed.
End Labels.

(** ** Done, never, open *)
Section Three.
Variables (c : ccfg) (d : scfg).
Implicit Types (P : list xev -> Prop) (t : list xev).
Definition Covered t P : Prop := P t \/ Never c d t P \/ Open c d t P.
Definition Later t P : Prop := exists t' b, XRun c d (t ++ t') b /\ P (t ++ t').
Theorem three_apart t b P : XRun c d t b -> ~ (P t /\ Never c d t P) /\ ~ (P t /\ Open c d t P) /\ ~ (Never c d t P /\ Open c d t P).
Proof.
  intros R. split; [intros [A N]; exact (never_not_done _ _ _ _ _ R N A)|]. split; [intros [A [N _]]; exact (N A)|]. intros [N O]. exact (open_not_never _ _ _ _ O N).
Qed.
(** One of the three, if it is decided whether it is so now and whether it
    can become so. *)
Theorem three_cover t P : P t \/ ~ P t -> Later t P \/ ~ Later t P -> Covered t P.
Proof. intros [A|A] [L|L]; [left; exact A|left; exact A|right; right; split; assumption|right; left]. intros t' b R H. apply L. exists t', b. auto. Qed.
Theorem three_not_not t P : ~ ~ Covered t P.
Proof. intros N. apply N. right. left. intros t' b R H. apply N. right. right. split; [intros A; apply N; left; exact A|exists t', b; auto]. Qed.
(** For every fact at once it says no less than the excluded middle. *)
Theorem cover_classical t b : XRun c d t b -> (forall P, Covered t P) -> forall A : Prop, A \/ ~ A.
Proof.
  intros R H A. destruct (H (fun _ => A)) as [X|[X|[_ (t' & b' & _ & X)]]]; [left; exact X|right|left; exact X]. intros a. apply (X [] b); [rewrite app_nil_r; exact R|exact a].
Qed.
(** Where the work is over nothing has to be supposed: of a request, taken
    or never. *)
Theorem taken_or_never t b j : XRun c d t b -> Over (Reads ToServer) b -> Taken t j \/ Never c d t (fun u => Taken u j).
Proof. intros R O. destruct (in_dec Nat.eq_dec j (map tk_num (takes t))) as [I|I]; [left; exact I|right; exact (never_taken _ _ _ _ R _ O I)]. Qed.
(** Of a message, written whole or never; but for that its writing has to
    be over, not only that it is not written whole. *)
Theorem written_or_never w t b m : XRun c d t b -> Generated w t m -> Over (Writes w) b -> WrittenWhole w t m \/ Never c d t (fun u => WrittenWhole w u m).
Proof.
  intros R Gn O. destruct (le_dec (mi_end m) (length (outs w t))) as [L|L]; [left; split; assumption|right]. apply (never_written _ _ _ _ R w m Gn O). intros [_ X]. contradiction.
Qed.
(** The exception in [HFXEnds.settled] is there: a server that has halted
    and still writes may go over an empty interval, any number of times. *)
Theorem empty_pass t k s : XRun c d t (k, s) -> s_mode s = Halted -> s_write s = WOpen -> XRun c d (t ++ [XsPass (spos s) (spos s) Halted]) (k, s) /\ overs ToServer (t ++ [XsPass (spos s) (spos s) Halted]) = overs ToServer t ++ [(spos s, spos s)].
Proof.
  intros R M W. split; [|unfold overs; rewrite flat_map_app; reflexivity]. apply (XR_step _ _ _ _ _ _ R). pose proof (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & _ & B & _).
  split; [split; [split; [exact W|right; split; [intros q; cbn [snd]; rewrite M; discriminate|auto]]|split; [exact B|apply fin_same]]|]. split.
  - unfold xapply. cbn [kapply sapply fst snd]. rewrite Nat.sub_diag. cbn [skipn]. clear - M. destruct s. cbn in M. subst. reflexivity.
  - cbn [xfacts fst snd]. split; [reflexivity|]. split; [unfold spos; lia|]. intros q. rewrite M. discriminate.
Qed.
End Three.
