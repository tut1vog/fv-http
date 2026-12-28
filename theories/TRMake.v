(** * SD-TR: a two-hop system whose gateway makes representations (TR56, TR57, TR58) *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx
  XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation rtext := RSer.rser.

(** ** Lists by number *)
Lemma nth_firstn_lt {A} (l : list A) n j : j < n -> nth_error (firstn n l) j = nth_error l j.
Proof. revert l j. induction n as [|n IH]; intros l j L; [lia|]. destruct l as [|x l]; [reflexivity|]. destruct j as [|j]; [reflexivity|]. cbn. apply IH. lia. Qed.
Lemma firstn_S {A} (l : list A) n x : nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof. revert l. induction n as [|n IH]; intros [|y l] E; try discriminate E; [cbn in E; now injection E as ->|]. cbn [firstn app]. f_equal. now apply IH. Qed.
Lemma skipn_S {A} (l : list A) n x : nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
Proof. revert l. induction n as [|n IH]; intros [|y l] E; try discriminate E; [cbn in E; now injection E as ->|]. cbn [skipn]. exact (IH _ E). Qed.
Lemma firstn_app_le {A} (l z : list A) n : n <= len l -> firstn n (l ++ z) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - len l) with 0 by lia. apply app_nil_r. Qed.
Lemma nth_app_lt {A} (l z : list A) n : n < len l -> nth_error (l ++ z) n = nth_error l n.
Proof. intros L. now apply nth_error_app1. Qed.
Lemma seq_last n : seq 0 (S n) = seq 0 n ++ [n].
Proof. now rewrite seq_S. Qed.
Lemma find_app {A} (f : A -> bool) l z : find f (l ++ z) = match find f l with Some x => Some x | None => find f z end.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. destruct (f x); [reflexivity|exact IH]. Qed.
Lemma find_seq {A} (f : A -> bool) (g : nat -> A) n j : j < n -> f (g j) = true -> (forall i, i < n -> f (g i) = true -> i = j) -> find f (map g (seq 0 n)) = Some (g j).
Proof.
  induction n as [|n IH]; intros L T U; [lia|]. rewrite seq_last, map_app, find_app. destruct (Nat.eq_dec j n) as [->|N].
  - destruct (find f (map g (seq 0 n))) as [x|] eqn:E; [|cbn; now rewrite T]. apply find_some in E as [I F]. apply in_map_iff in I as (i & <- & I). apply in_seq in I. rewrite (U i) in I by (lia || exact F). lia.
  - rewrite IH; [reflexivity|lia|exact T|]. intros i Li. apply U. lia.
Qed.
Lemma find_seq_none {A} (f : A -> bool) (g : nat -> A) n : (forall i, i < n -> f (g i) = false) -> find f (map g (seq 0 n)) = None.
Proof. intros H. destruct (find f _) as [x|] eqn:E; [|reflexivity]. apply find_some in E as [I F]. apply in_map_iff in I as (i & <- & I). apply in_seq in I. rewrite H in F by lia. discriminate F. Qed.
Lemma forall_seq {A} (f : A -> bool) (g : nat -> A) n : (forall i, i < n -> f (g i) = true) -> forallb f (map g (seq 0 n)) = true.
Proof. intros H. apply forallb_forall. intros x I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. apply H. lia. Qed.
Lemma exists_seq {A} (f : A -> bool) (g : nat -> A) n : (forall i, i < n -> f (g i) = false) -> existsb f (map g (seq 0 n)) = false.
Proof. intros H. destruct (existsb _ _) eqn:E; [|reflexivity]. apply existsb_exists in E as (x & I & F). apply in_map_iff in I as (i & <- & I). apply in_seq in I. rewrite H in F by lia. discriminate F. Qed.
Lemma combine_app {A B} (l l' : list A) (z z' : list B) : len l = len z -> combine (l ++ l') (z ++ z') = combine l z ++ combine l' z'.
Proof. revert z. induction l as [|x l IH]; intros [|y z] L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. now injection L. Qed.
Lemma map_seq_ext {A} (f g : nat -> A) n : (forall i, i < n -> f i = g i) -> map f (seq 0 n) = map g (seq 0 n).
Proof. intros H. apply map_ext_in. intros i I. apply in_seq in I. apply H. lia. Qed.

(** ** The system *)
Section System.
Variables (jobs : list request) (site : request -> response).
(** What the gateway may do with a response it has read: the operation, and
    what it writes.  Nothing is asked of it here. *)
Variable able : request -> response -> op -> response -> Prop.
Definition no_q : request := mkRequest [] [] (1, 1) [] [] [].
Definition jobq i := nth i jobs no_q.
Definition jobr i := site (jobq i).
Definition proper_one (q : request) : Prop := HFXPairEx.Fine q /\ ReqPersists false q /\ rsp_status (site q) <> 101 /\ interim (rsp_status (site q)) = false /\ is_final q (site q) = true /\ says_close (req_fields q) = false /\
  RspOctets rstrict (req_method q) (rtext (site q)) (site q) CKeep.
Definition Proper : Prop := forall q, In q jobs -> proper_one q.

(** An answer of the gateway: to which exchange, on which response of the
    connection, by which operation, and what was written. *)
Record give := Give { gv_to : nat; gv_from : nat; gv_op : op; gv_out : response }.
(** The exchanges whose requests were sent, in order; how many of them the
    origin has served, how many responses the gateway has read, and what
    it has given. *)
Record ex := Ex { x_sent : list nat; x_served : nat; x_got : nat; x_given : list give }.
Definition x_start := Ex [] 0 0 [].
Inductive mv := MSend_ (i : nat) | MServe | MFetch | MGive (g : give).
Definition from_job (e : ex) (g : give) : nat := nth (gv_from g) (x_sent e) 0.
Inductive Step : ex -> mv -> ex -> Prop :=
| S_send e i : i < len jobs -> ~ In i (x_sent e) -> Step e (MSend_ i) (Ex (x_sent e ++ [i]) (x_served e) (x_got e) (x_given e))
| S_serve e : x_served e < len (x_sent e) -> Step e MServe (Ex (x_sent e) (S (x_served e)) (x_got e) (x_given e))
| S_fetch e : x_got e < x_served e -> Step e MFetch (Ex (x_sent e) (x_served e) (S (x_got e)) (x_given e))
(** The response is any that was read, whichever exchange it was read for. *)
| S_give e g : In (gv_to g) (x_sent e) -> ~ In (gv_to g) (map gv_to (x_given e)) -> gv_from g < x_got e ->
    able (jobq (from_job e g)) (jobr (from_job e g)) (gv_op g) (gv_out g) -> Step e (MGive g) (Ex (x_sent e) (x_served e) (x_got e) (x_given e ++ [g])).

(** *** Octets *)
Definition qlen i := len (ser (jobq i)).
Definition rlen i := len (rtext (jobr i)).
Definition off (sz : nat -> nat) (l : list nat) n := list_sum (map sz (firstn n l)).
Definition offq (e : ex) := off qlen (x_sent e).
Definition offr (e : ex) := off rlen (x_sent e).

(** ** What a move does, on record (TR57)
    The step of the joint history: the octets, the events of the
    connection, and for an answer the response it was made from, the
    operation and the message written. *)
Definition is_head (q : request) : bool := bytes_eqb (req_method q) Response.s_HEAD.
Definition done_conv (e : ex) (g : give) : conv := Conv (gv_to g) (0, gv_from g) (is_head (jobq (from_job e g))) (gv_op g) (h1rsp (jobr (from_job e g))) (h1rsp (gv_out g)).
Definition turn_of (e : ex) (m : mv) : turn :=
  match m with
  | MSend_ i => Turn [Write i 0 (qlen i)] [(0, XcStart (len (x_sent e)) (jobq i) (ser (jobq i)) (offq e (len (x_sent e)))); (0, XcWrite (ser (jobq i)))] []
  | MServe => let j := x_served e in let i := nth j (x_sent e) 0 in
      Turn [Begin 0 (qlen i); End 0; Say 0 j (rlen i)]
        [(0, XsArrive (ser (jobq i))); (0, XsTake j (HFSeq.Took (jobq i)) (offq e j) (offq e j + qlen i) Reading false);
         (0, XsAnswer j [mkRinst j 0 (jobr i) (rtext (jobr i)) (offr e j)] false); (0, XsWrite (rtext (jobr i)))] []
  | MFetch => let k := x_got e in let i := nth k (x_sent e) 0 in
      Turn [Hear 0 (rlen i)] [(0, XcArrive (rtext (jobr i))); (0, XcRead k (jobr i) (offr e k) (offr e k + rlen i) true MSend)] []
  | MGive g => let k := gv_from g in Turn [Pick (gv_to g) 0 k; Copy (gv_to g) 0 (offr e k) (rlen (from_job e g))] [] [done_conv e g] end.
(** [Realizes e h]: the history [h] is what happened on the way to [e].
    It says of every answer how it was made and what was written, and
    nothing on whether that was right. *)
Inductive Realizes : ex -> hist -> Prop :=
| Re_start : Realizes x_start []
| Re_more e h m e' : Realizes e h -> Step e m e' -> Realizes e' (h ++ [turn_of e m]).
Definition Reached (e : ex) : Prop := exists h, Realizes e h.

(** ** Shapes *)
Record Shape (e : ex) : Prop := {
  sh_jobs : forall i, In i (x_sent e) -> i < len jobs;
  sh_once : NoDup (x_sent e);
  sh_served : x_served e <= len (x_sent e);
  sh_got : x_got e <= x_served e;
  sh_to : forall g, In g (x_given e) -> In (gv_to g) (x_sent e);
  sh_from : forall g, In g (x_given e) -> gv_from g < x_got e;
  sh_one : NoDup (map gv_to (x_given e));
  sh_able : forall g, In g (x_given e) -> able (jobq (from_job e g)) (jobr (from_job e g)) (gv_op g) (gv_out g) }.
Lemma nodup_snoc {A} (l : list A) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros H N. apply NoDup_app; [exact H|repeat constructor; intros []|]. intros y I [<-|[]]. exact (N I). Qed.
Lemma from_more l i n m g g' e : gv_from g < len l -> x_sent e = l -> from_job (Ex (l ++ [i]) n m g') g = from_job e g.
Proof. intros L E. unfold from_job. cbn [x_sent]. rewrite E. now apply app_nth1. Qed.
Theorem shape_of e h : Realizes e h -> Shape e.
Proof.
  induction 1 as [|e h m e' _ [H1 H2 H3 H4 H5 H6 H7 H8] St]; [constructor; cbn; try (intros; contradiction); try constructor; lia|].
  destruct St as [e i L N|e L|e L|e g T N L A]; constructor; cbn [x_sent x_served x_got x_given] in *; try assumption; try lia.
  - intros k I. apply in_app_or in I as [I|[<-|[]]]; auto.
  - now apply nodup_snoc.
  - rewrite length_app. cbn. lia.
  - intros g I. apply in_or_app. left. auto.
  - intros g I. rewrite (from_more (x_sent e) i _ _ _ _ e); [auto|specialize (H6 _ I); lia|reflexivity].
  - intros g I. specialize (H6 _ I). lia.
  - intros g0 I. apply in_app_or in I as [I|[<-|[]]]; auto.
  - intros g0 I. apply in_app_or in I as [I|[<-|[]]]; auto.
  - rewrite map_app. now apply nodup_snoc.
  - intros g0 I. apply in_app_or in I as [I|[<-|[]]]; [exact (H8 _ I)|exact A].
Qed.
Lemma step_moves e m e' : Step e m e' -> exists z, x_sent e' = x_sent e ++ z.
Proof. destruct 1; cbn [x_sent]; first [eexists; reflexivity|exists []; now rewrite app_nil_r]. Qed.

(** ** Offsets *)
Lemma off_app sz l z n : n <= len l -> off sz (l ++ z) n = off sz l n.
Proof. intros L. unfold off. now rewrite firstn_app_le. Qed.
Lemma off_S sz l n i : nth_error l n = Some i -> off sz l (S n) = off sz l n + sz i.
Proof. intros E. unfold off. rewrite (firstn_S _ _ _ E), map_app, list_sum_app. cbn. lia. Qed.
Lemma off_le sz l n n' : n <= n' -> off sz l n <= off sz l n'.
Proof.
  intros L. induction L as [|n' L IH]; [lia|]. destruct (nth_error l n') as [i|] eqn:E; [rewrite (off_S _ _ _ _ E); lia|]. apply nth_error_None in E. unfold off in *. rewrite !(firstn_all2 (n := S n')), !(firstn_all2 (n := n')) in * by lia. exact IH.
Qed.
Lemma off_lt sz l n n' : (forall i, In i l -> 0 < sz i) -> n < n' <= len l -> off sz l n < off sz l n'.
Proof.
  intros P [L L']. destruct (nth_error l n) as [i|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (off_S sz _ _ _ E). pose proof (P i (nth_error_In _ _ E)). pose proof (off_le sz l (S n) n' ltac:(lia)). lia.
Qed.
Lemma off_inj sz l n n' : (forall i, In i l -> 0 < sz i) -> n <= len l -> n' <= len l -> off sz l n = off sz l n' -> n = n'.
Proof. intros P L L' E. destruct (Nat.lt_trichotomy n n') as [K|[K|K]]; [|exact K|]; [pose proof (off_lt sz l n n' P ltac:(lia))|pose proof (off_lt sz l n' n P ltac:(lia))]; lia. Qed.
Lemma off_len (tx : nat -> bytes) l n : off (fun i => len (tx i)) l n = len (concat (map tx (firstn n l))).
Proof. unfold off. rewrite length_concat, !map_map. reflexivity. Qed.

Section Good_origin.
Hypothesis P : Proper.
Lemma job_in i : i < len jobs -> In (jobq i) jobs.
Proof. intros L. now apply nth_In. Qed.
Lemma job_ok i : i < len jobs -> proper_one (jobq i).
Proof. intros L. exact (P _ (job_in _ L)). Qed.
Lemma qlen_pos i : i < len jobs -> 0 < qlen i.
Proof. intros L. destruct (job_ok _ L) as ([N _] & _). unfold qlen. destruct (ser (jobq i)); [now destruct N|cbn; lia]. Qed.
Lemma rlen_pos i : i < len jobs -> 0 < rlen i.
Proof. intros L. destruct (job_ok _ L) as (_ & _ & _ & _ & _ & _ & U). destruct (U false) as [N _]. unfold rlen, jobr. destruct (rtext _); [now destruct N|cbn; lia]. Qed.

(** ** The connection is an execution of HF's machines *)
Local Abbreviation qs e := (map jobq (x_sent e)).
Local Abbreviation qt e := (map (fun i => ser (jobq i)) (x_sent e)).
Local Abbreviation rt e := (map (fun i => rtext (jobr i)) (x_sent e)).
Definition conn_k (e : ex) : cconn := mkCconn (concat (firstn (x_got e) (rt e))) [] EOpen (qs e) (skipn (x_got e) (qs e)) (combine (seq 0 (x_got e)) (map site (firstn (x_got e) (qs e)))) (concat (qt e)) [] MSend.
Definition conn_s (e : ex) : sconn := mkSconn (concat (firstn (x_served e) (qt e))) [] EOpen (map HFSeq.Took (firstn (x_served e) (qs e))) Reading false (x_served e) (map (fun q => [site q]) (firstn (x_served e) (qs e))) (concat (firstn (x_served e) (rt e))) [] WOpen [].
Definition conn (e : ex) := (conn_k e, conn_s e).

Lemma firsts_begin (l : list bytes) n n' : n <= n' -> Begins (concat (firstn n l)) (concat (firstn n' l)).
Proof. intros L. exists (concat (skipn n (firstn n' l))). rewrite <- concat_app. f_equal. rewrite <- (firstn_skipn n (firstn n' l)) at 1. f_equal. rewrite firstn_firstn. f_equal. lia. Qed.
Lemma firsts_all (l : list bytes) n : Begins (concat (firstn n l)) (concat l).
Proof. exists (concat (skipn n l)). now rewrite <- concat_app, firstn_skipn. Qed.
Lemma nth_job e j i : nth_error (x_sent e) j = Some i -> nth j (x_sent e) 0 = i.
Proof. intros E. now apply nth_error_nth. Qed.
Lemma concat_S (l : list bytes) n x : nth_error l n = Some x -> concat (firstn (S n) l) = concat (firstn n l) ++ x.
Proof. intros E. rewrite (firstn_S _ _ _ E), concat_app. cbn. now rewrite app_nil_r. Qed.
Lemma offq_len e n : offq e n = len (concat (firstn n (qt e))).
Proof. unfold offq, qlen. now rewrite off_len, firstn_map. Qed.
Lemma offr_len e n : offr e n = len (concat (firstn n (rt e))).
Proof. unfold offr, rlen. now rewrite off_len, firstn_map. Qed.
Local Abbreviation XR := (XRun cx origin2).

Theorem hop_step e m e' h : Shape e -> Step e m e' -> XR (wire 0 h) (conn e) -> XR (wire 0 (h ++ [turn_of e m])) (conn e').
Proof.
  intros [H1 H2 H3 H4 H5 H6 H7 H8] St R. rewrite wire_app, wire_one. destruct St as [e i L N|e L|e L|e g T N L A].
  - cbn [turn_of tn_wire on_wire flat_map fst snd Nat.eqb app]. change (?x :: ?y :: nil) with ([x] ++ [y]). rewrite app_assoc.
    destruct (job_ok _ L) as (Fi & _ & _ & _ & _ & Sc & _).
    assert (E1 : XR (wire 0 h ++ [XcStart (len (x_sent e)) (jobq i) (ser (jobq i)) (offq e (len (x_sent e)))]) (xapply (XcStart (len (x_sent e)) (jobq i) (ser (jobq i)) (offq e (len (x_sent e)))) (conn e))).
    { eapply XR_step; [exact R|]. replace (len (x_sent e)) with (len (c_sent (conn_k e))) at 1 3 by (cbn; now rewrite length_map). replace (offq e (len (x_sent e))) with (len (c_out (conn_k e))) by (unfold offq, qlen; rewrite off_len, firstn_all; reflexivity).
      apply HFXPairEx.x_start; try reflexivity; [exact Fi|]. cbn. apply firsts_begin. exact H4. }
    replace (conn (Ex (x_sent e ++ [i]) (x_served e) (x_got e) (x_given e))) with (xapply (XcWrite (ser (jobq i))) (xapply (XcStart (len (x_sent e)) (jobq i) (ser (jobq i)) (offq e (len (x_sent e)))) (conn e))).
    + eapply XR_step; [exact E1|]. unfold conn, xapply at 1. cbn [fst snd]. eapply (x_write _ _ _ _ _ []); [left; cbn; now rewrite Sc|cbn; now rewrite app_nil_r|]. cbn. apply firsts_begin. exact H4.
    + unfold conn, xapply, conn_k, conn_s. cbn [fst snd kapply sapply x_sent x_served x_got c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode].
      rewrite !map_app, !firstn_app_le, skipn_app, concat_app by (rewrite length_map; lia). rewrite Sc, skipn_all. cbn [map concat]. rewrite length_map. replace (x_got e - len (x_sent e)) with 0 by lia. cbn [skipn]. rewrite app_nil_r. reflexivity.
  - pose proof (nth_error_Some (x_sent e) (x_served e)) as Q. destruct (nth_error (x_sent e) (x_served e)) as [i|] eqn:E; [clear Q|destruct (proj2 Q L eq_refl)]. cbn [turn_of]. rewrite (nth_job _ _ _ E). cbn [tn_wire on_wire flat_map fst snd Nat.eqb app].
    destruct (job_ok i (H1 _ (nth_error_In _ _ E))) as (Fi & Pe & N1 & Nf & _ & _ & U).
    assert (Eq : nth_error (qt e) (x_served e) = Some (ser (jobq i))) by (rewrite nth_error_map, E; reflexivity). assert (Er : nth_error (rt e) (x_served e) = Some (rtext (jobr i))) by (rewrite nth_error_map, E; reflexivity). assert (Ej : nth_error (qs e) (x_served e) = Some (jobq i)) by (rewrite nth_error_map, E; reflexivity).
    assert (Bq : Begins (concat (firstn (x_served e) (qt e)) ++ ser (jobq i)) (concat (qt e))) by (rewrite <- (concat_S _ _ _ Eq); apply firsts_all). assert (Br : Begins (concat (firstn (x_served e) (rt e)) ++ rtext (jobr i)) (concat (rt e))) by (rewrite <- (concat_S _ _ _ Er); apply firsts_all).
    set (b0 := conn e) in R. set (e1 := XsArrive (ser (jobq i))). set (e2 := XsTake _ _ _ _ _ _). set (e3 := XsAnswer _ _ _). set (e4 := XsWrite _).
    assert (R1 : XR (wire 0 h ++ [e1]) (xapply e1 b0)).
    { eapply XR_step; [exact R|]. apply x_sarrive; [reflexivity|discriminate|]. exact Bq. }
    assert (R2 : XR ((wire 0 h ++ [e1]) ++ [e2]) (xapply e2 (xapply e1 b0))).
    { eapply XR_step; [exact R1|]. unfold b0, conn, e1, xapply at 1 2. cbn [fst snd kapply]. set (sx := sapply _ _). replace e2 with (XsTake (len (s_log sx)) (Took (jobq i)) (spos sx) (spos sx + len (ser (jobq i))) Reading false).
      - apply (x_take _ _ _ _ _ []); try reflexivity; [cbn; now rewrite app_nil_r|exact Fi|exact Pe|cbn; rewrite !length_app; lia|exact Bq].
      - unfold e2, qlen. assert (Es : spos sx = offq e (x_served e)) by (rewrite offq_len; unfold spos, sx; cbn [sapply s_all s_in conn_s app snd conn xapply fst]; rewrite length_app; lia). rewrite Es. f_equal. unfold sx. cbn. rewrite length_map, length_firstn, length_map. lia. }
    assert (R3 : XR (((wire 0 h ++ [e1]) ++ [e2]) ++ [e3]) (xapply e3 (xapply e2 (xapply e1 b0)))).
    { eapply XR_step; [exact R2|]. unfold e3. replace (offr e (x_served e)) with (len (s_out (snd (xapply e2 (xapply e1 b0))))) by (rewrite offr_len; reflexivity).
      refine (x_answer _ _ (fst (xapply e2 (xapply e1 b0))) (snd (xapply e2 (xapply e1 b0))) (jobq i) (jobr i) (rtext (jobr i)) _ _ _ _ _ _ _ _ _ _); try reflexivity; try assumption.
      cbn. rewrite nth_error_app2; rewrite length_map, length_firstn, length_map; [|lia]. replace (_ - _) with 0 by lia. reflexivity. }
    assert (R4 : XR ((((wire 0 h ++ [e1]) ++ [e2]) ++ [e3]) ++ [e4]) (xapply e4 (xapply e3 (xapply e2 (xapply e1 b0))))).
    { eapply XR_step; [exact R3|]. refine (x_swrite _ _ (fst (xapply e3 (xapply e2 (xapply e1 b0)))) (snd (xapply e3 (xapply e2 (xapply e1 b0)))) _ [] _ _ _); [reflexivity|reflexivity|]. exact Bq. }
    rewrite <- !app_assoc in R4. cbn [app] in R4. match goal with |- XR ?t ?b => replace b with (xapply e4 (xapply e3 (xapply e2 (xapply e1 b0)))); [exact R4|] end.
    assert (Ex : text_of [mkRinst (x_served e) 0 (jobr i) (rtext (jobr i)) (offr e (x_served e))] = rtext (jobr i)) by (unfold text_of; cbn [map concat ri_text]; apply app_nil_r).
    unfold b0, conn, xapply, conn_k, conn_s, e1, e2, e3, e4. cbn [fst snd kapply sapply x_sent x_served x_got s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre map ri_rsp ri_text concat app].
    rewrite (concat_S _ _ _ Eq), (concat_S _ _ _ Er), (firstn_S _ _ _ Ej), !map_app, ?app_nil_r, Ex, ?skipn_all. unfold qlen. replace (offq e (x_served e) + len (ser (jobq i)) - offq e (x_served e)) with (len (ser (jobq i))) by lia. rewrite skipn_all. reflexivity.
  - pose proof (nth_error_Some (x_sent e) (x_got e)) as Q. destruct (nth_error (x_sent e) (x_got e)) as [i|] eqn:E; [clear Q|destruct (proj2 Q ltac:(lia) eq_refl)]. cbn [turn_of]. rewrite (nth_job _ _ _ E). cbn [tn_wire on_wire flat_map fst snd Nat.eqb app].
    destruct (job_ok i (H1 _ (nth_error_In _ _ E))) as (Fi & Pe & N1 & Nf & Fl & Sc & U).
    assert (Er : nth_error (rt e) (x_got e) = Some (rtext (jobr i))) by (rewrite nth_error_map, E; reflexivity). assert (Ej : nth_error (qs e) (x_got e) = Some (jobq i)) by (rewrite nth_error_map, E; reflexivity).
    set (b0 := conn e) in R. set (e1 := XcArrive (rtext (jobr i))). set (e2 := XcRead _ _ _ _ _ _).
    assert (Bg : Begins (concat (firstn (x_got e) (rt e)) ++ rtext (jobr i)) (concat (firstn (x_served e) (rt e)))) by (rewrite <- (concat_S _ _ _ Er); apply firsts_begin; lia).
    assert (R1 : XR (wire 0 h ++ [e1]) (xapply e1 b0)) by (eapply XR_step; [exact R|]; apply x_arrive; [reflexivity|discriminate|exact Bg]).
    assert (R2 : XR ((wire 0 h ++ [e1]) ++ [e2]) (xapply e2 (xapply e1 b0))).
    { eapply XR_step; [exact R1|]. unfold b0, conn, e1, xapply at 1 2. cbn [fst snd sapply]. set (kx := kapply _ _). replace e2 with (XcRead (c_owner kx) (jobr i) (kpos kx) (kpos kx + len (rtext (jobr i))) true (after_final (jobq i) (c_mode kx))).
      - destruct (U false) as [Nu V]. apply (x_read _ _ _ _ _ (skipn (S (x_got e)) (qs e)) _ _ []); [now left|exact (skipn_S _ _ _ Ej)|cbn; now rewrite app_nil_r|exact Nu|unfold kx; cbn [kapply c_all c_in conn_k app]; rewrite length_app; lia|exact Fl| |exact Bg].
        intros z. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (V z)).
      - unfold e2, rlen. assert (Es : kpos kx = offr e (x_got e)) by (rewrite offr_len; unfold kpos, kx; cbn [kapply c_all c_in conn_k app fst conn xapply snd]; rewrite length_app; lia). rewrite Es. f_equal; [|unfold after_final; now rewrite Sc]. unfold kx, c_owner. cbn. rewrite length_skipn, !length_map. lia. }
    rewrite <- !app_assoc in R2. cbn [app] in R2. match goal with |- XR ?t ?b => replace b with (xapply e2 (xapply e1 b0)); [exact R2|] end.
    unfold b0, conn, xapply, conn_k, conn_s, e1, e2. cbn [fst snd kapply sapply x_sent x_served x_got c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode app].
    rewrite (concat_S _ _ _ Er), (firstn_S _ _ _ Ej), map_app, (skipn_S _ _ _ Ej), seq_last. unfold rlen. replace (offr e (x_got e) + len (rtext (jobr i)) - offr e (x_got e)) with (len (rtext (jobr i))) by lia. rewrite skipn_all. cbn [tl map]. rewrite combine_app; [reflexivity|]. rewrite length_seq, length_map, length_firstn, length_map. lia.
  - cbn [turn_of tn_wire on_wire flat_map]. rewrite app_nil_r. exact R.
Qed.
Theorem hop_run e h : Realizes e h -> XR (wire 0 h) (conn e).
Proof. induction 1 as [|e h m e' R IH St]; [exact (XR_here _ _)|exact (hop_step _ _ _ _ (shape_of _ _ R) St IH)]. Qed.

(** ** The account *)
Definition matched (e : ex) (g : give) : Prop := nth_error (x_sent e) (gv_from g) = Some (gv_to g).
Definition book (e : ex) : facts := let l := x_sent e in Facts_
  (map (fun j => ((0, offq e j), (offq e (S j), nth j l 0))) (seq 0 (len l)))
  (map (fun j => ((0, j), offq e j)) (seq 0 (x_served e)))
  (map (fun j => ((0, j), offq e (S j))) (seq 0 (x_served e)))
  (map (fun j => ((0, (offr e j, offr e (S j))), j)) (seq 0 (x_served e)))
  (map (fun k => ((0, k), (offr e k, offr e (S k)))) (seq 0 (x_got e)))
  (map (fun g => (gv_to g, Of 0 (gv_from g))) (x_given e)).
Definition amounts (e : ex) : list (msg * nat) := map (fun j => ((0, (offr e j, offr e (S j))), qlen (nth j (x_sent e) 0))) (seq 0 (x_served e)).
Record Acc (e : ex) (s : state) : Prop := {
  ac_gather : gather (st_log s) = book e;
  ac_up : len (p_up (st_pipe s 0)) = offq e (len (x_sent e));
  ac_pos : p_pos (st_pipe s 0) = offq e (x_served e);
  ac_eps : p_eps (st_pipe s 0) = map (fun j => (offq e j, qlen (nth j (x_sent e) 0))) (seq 0 (x_served e));
  ac_back : len (p_back (st_pipe s 0)) = offr e (x_served e);
  ac_hpos : p_hpos (st_pipe s 0) = offr e (x_got e);
  ac_heard : p_heard (st_pipe s 0) = map (fun k => (offr e k, offr e (S k))) (seq 0 (x_got e));
  ac_read : st_read s = amounts e;
  ac_out : forall i, started i s = true -> In i (map gv_to (x_given e));
  ac_else : forall c, c <> 0 -> p_eps (st_pipe s c) = [];
  ac_place : forall i, In (Place i) (st_log s) -> In i (map gv_to (x_given e));
  ac_eok : EOK (st_log s) <-> forall g, In g (x_given e) -> matched e g }.
Lemma offq_S e j i : nth_error (x_sent e) j = Some i -> offq e (S j) = offq e j + qlen i.
Proof. apply off_S. Qed.
Lemma offr_S e j i : nth_error (x_sent e) j = Some i -> offr e (S j) = offr e j + rlen i.
Proof. apply off_S. Qed.
Lemma sent_nth e j : j < len (x_sent e) -> exists i, nth_error (x_sent e) j = Some i /\ nth j (x_sent e) 0 = i.
Proof. intros L. destruct (nth_error (x_sent e) j) as [i|] eqn:E; [exists i; split; [reflexivity|now apply nth_job]|]. apply nth_error_None in E. lia. Qed.
Lemma eqs_no a b : a <> b -> eqs a b = false.
Proof. intros N. destruct (eqs a b) eqn:E; [apply eqs_ok in E; contradiction|reflexivity]. Qed.
Lemma eqm_no a b : a <> b -> eqm a b = false.
Proof. intros N. destruct (eqm a b) eqn:E; [apply eqm_ok in E; contradiction|reflexivity]. Qed.
Section Look.
Variable e : ex.
Hypothesis Sh : Shape e.
Local Lemma qpos : forall i, In i (x_sent e) -> 0 < qlen i.
Proof. intros i I. exact (qlen_pos _ (sh_jobs _ Sh _ I)). Qed.
Local Lemma rpos : forall i, In i (x_sent e) -> 0 < rlen i.
Proof. intros i I. exact (rlen_pos _ (sh_jobs _ Sh _ I)). Qed.
Lemma offq_inj j j' : j <= len (x_sent e) -> j' <= len (x_sent e) -> offq e j = offq e j' -> j = j'.
Proof. exact (off_inj _ _ _ _ qpos). Qed.
Lemma offr_inj j j' : j <= len (x_sent e) -> j' <= len (x_sent e) -> offr e j = offr e j' -> j = j'.
Proof. exact (off_inj _ _ _ _ rpos). Qed.
Lemma look_sent j : j < len (x_sent e) -> by_span (0, offq e j) (f_sent (book e)) = Some (offq e (S j), nth j (x_sent e) 0).
Proof.
  intros L. unfold by_span. cbn [book f_sent]. rewrite (find_seq _ _ _ j L); [reflexivity|now apply eqs_ok|]. intros i Li E. apply eqs_ok in E. cbn in E. injection E as E. apply offq_inj; [lia|lia|exact E].
Qed.
Lemma look_began j : j < x_served e -> by_span (0, j) (f_began (book e)) = Some (offq e j).
Proof. intros L. unfold by_span. cbn [book f_began]. rewrite (find_seq _ _ _ j L); [reflexivity|now apply eqs_ok|]. intros i Li E. apply eqs_ok in E. cbn in E. now injection E. Qed.
Lemma look_said j : j < x_served e -> by_msg (0, (offr e j, offr e (S j))) (f_said (book e)) = Some j.
Proof. pose proof (sh_served _ Sh). intros L. unfold by_msg. cbn [book f_said]. rewrite (find_seq _ _ _ j L); [reflexivity|now apply eqm_ok|]. intros i Li E. apply eqm_ok in E. cbn in E. injection E as E _. apply offr_inj; [lia|lia|exact E]. Qed.
Lemma look_much j : j < x_served e -> by_msg (0, (offr e j, offr e (S j))) (amounts e) = Some (qlen (nth j (x_sent e) 0)).
Proof. pose proof (sh_served _ Sh). intros L. unfold by_msg, amounts. rewrite (find_seq _ _ _ j L); [reflexivity|now apply eqm_ok|]. intros i Li E. apply eqm_ok in E. cbn in E. injection E as E _. apply offr_inj; [lia|lia|exact E]. Qed.
Lemma look_read k : k < x_got e -> by_span (0, k) (f_read (book e)) = Some (offr e k, offr e (S k)).
Proof. intros L. unfold by_span. cbn [book f_read]. rewrite (find_seq _ _ _ k L); [reflexivity|now apply eqs_ok|]. intros i Li E. apply eqs_ok in E. cbn in E. now injection E. Qed.
Lemma look_ans g : In g (x_given e) -> by_nat (gv_to g) (f_ans (book e)) = Some (Of 0 (gv_from g)).
Proof.
  intros I. unfold by_nat. cbn [book f_ans]. pose proof (sh_one _ Sh) as N. induction (x_given e) as [|g0 l IH]; [destruct I|]. cbn in N. inversion N as [|? ? N1 N2]; subst. cbn [map find fst].
  destruct I as [->|I]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (gv_to g0) (gv_to g)) as [E|_]; [destruct N1; rewrite E; now apply in_map|exact (IH I N2)].
Qed.
Lemma look_no i : ~ In i (map gv_to (x_given e)) -> by_nat i (f_ans (book e)) = None.
Proof.
  intros N. unfold by_nat. cbn [book f_ans]. destruct (find _ _) as [[j v]|] eqn:E; [|reflexivity]. apply find_some in E as [I E]. apply in_map_iff in I as (g & [= <- <-] & I). apply Nat.eqb_eq in E. cbn in E. destruct N. rewrite <- E. now apply in_map.
Qed.
Lemma own_ k : k < x_got e -> owner (book e) 0 k = Some (nth k (x_sent e) 0).
Proof. pose proof (sh_served _ Sh). pose proof (sh_got _ Sh). intros L. unfold owner. rewrite look_read by exact L. rewrite look_said, look_began, look_sent by lia. reflexivity. Qed.
End Look.
Theorem judge_is e s : Shape e -> Acc e s -> (Judge s <-> forall g, In g (x_given e) -> matched e g).
Proof.
  intros Sh A. rewrite <- (ac_eok _ _ A). split; [intros [K _]; exact K|]. intros K. split; [exact K|]. intros i I. unfold kept_in. rewrite (ac_gather _ _ A), (ac_read _ _ A).
  destruct (proj1 (in_map_iff _ _ _) (ac_place _ _ A _ I)) as (g & <- & Ig). pose proof (sh_from _ Sh _ Ig). pose proof (sh_served _ Sh). pose proof (sh_got _ Sh).
  rewrite (look_ans _ Sh _ Ig), look_read, look_said, look_much, look_began, look_sent by (assumption || lia). apply Nat.leb_le. destruct (sent_nth e (gv_from g) ltac:(lia)) as (k & E & ->). rewrite (offq_S _ _ _ E). lia.
Qed.
Theorem bound_is e s : Shape e -> Acc e s -> BoundaryOK s.
Proof.
  intros Sh A. pose proof (sh_served _ Sh) as Ls.
  assert (Ep : forall c j a m, nth_error (p_eps (st_pipe s c)) j = Some (a, m) -> c = 0 /\ j < x_served e /\ a = offq e j /\ a + m = offq e (S j)).
  { intros c j a m E. destruct (Nat.eq_dec c 0) as [->|N]; [|rewrite (ac_else _ _ A _ N) in E; now destruct j]. rewrite (ac_eps _ _ A), nth_error_map in E. destruct (nth_error (seq 0 (x_served e)) j) as [k|] eqn:Ek; [|discriminate E].
    assert (Lj : j < x_served e) by (rewrite <- (length_seq (x_served e) 0); apply nth_error_Some; now rewrite Ek). apply nth_error_nth with (d := 0) in Ek. rewrite seq_nth in Ek by exact Lj. cbn in Ek. subst k. cbn in E. injection E as <- <-. split; [reflexivity|]. split; [exact Lj|]. split; [reflexivity|].
    destruct (sent_nth e j ltac:(lia)) as (i & Ei & ->). now rewrite (offq_S _ _ _ Ei). }
  assert (Se : forall i c a b, In (Sent i c a b) (st_log s) -> exists j, j < len (x_sent e) /\ a = offq e j /\ b = offq e (S j)).
  { intros i c a b I. apply in_sent in I. rewrite (ac_gather _ _ A) in I. cbn [book f_sent] in I. apply in_map_iff in I as (j & [= <- <- <- <-] & I). apply in_seq in I. exists j. split; [lia|auto]. }
  assert (On : forall j i c a b, j < x_served e -> In (Sent i c a b) (st_log s) -> a <= offq e j < b -> b = offq e (S j)).
  { intros j i c a b Lj I [L1 L2]. destruct (Se _ _ _ _ I) as (j' & Lj' & -> & ->). destruct (Nat.lt_trichotomy j j') as [Q|[->|Q]]; [|reflexivity|].
    - pose proof (off_lt _ _ _ _ (qpos _ Sh) (conj Q (Nat.lt_le_incl _ _ Lj'))). unfold offq in *. lia.
    - pose proof (off_le qlen (x_sent e) (S j') j ltac:(lia)). unfold offq in *. lia. }
  split; [|split].
  - intros c j a m E. destruct (Ep _ _ _ _ E) as (-> & Lj & -> & _). exists (nth j (x_sent e) 0), (offq e (S j)). apply in_sent. rewrite (ac_gather _ _ A). cbn [book f_sent]. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia.
  - intros c j a m i a' b E I L. destruct (Ep _ _ _ _ E) as (-> & Lj & -> & ->). rewrite (On _ _ _ _ _ Lj I L). lia.
  - intros c j x a m i a' b I E J L. destruct (Ep _ _ _ _ E) as (-> & Lj & -> & _). apply in_done in I. rewrite (ac_gather _ _ A) in I. cbn [book f_done] in I. apply in_map_iff in I as (j' & [= <- <-] & _). symmetry. exact (On _ _ _ _ _ Lj J L).
Qed.

Lemma eok_snoc p x : EOK (p ++ [x]) <-> EOK p /\ allowed_ (gather p) x = true.
Proof.
  split; [apply eok_last|]. intros [K A]. unfold EOK in *. rewrite goes_app. destruct (goes no_facts p) as [w|] eqn:G; [|destruct (K eq_refl)]. pose proof (goes_gathers _ _ _ G) as ->. cbn [goes]. unfold gather in A. rewrite A. discriminate.
Qed.
Lemma tied_more l h l' x : Tied l h -> (forall c, sent_at c l' = begun_spans (on_wire c (tn_wire x)) /\ read_at c l' = read_spans (on_wire c (tn_wire x))) -> Tied (l ++ l') (h ++ [x]).
Proof.
  intros T H c. destruct (T c) as [T1 T2]. destruct (H c) as [H1 H2]. rewrite wire_app, wire_one. unfold sent_at, read_at, begun_spans, read_spans, begun, reads_in in *. rewrite !flat_map_app, !map_app. split; congruence.
Qed.
Lemma none_in {A B} (o : option (A * B)) : o = None -> is_in (option_map snd o) = false.
Proof. now intros ->. Qed.
Section More.
Variables (l : list nat) (i sv gt : nat) (gs : list give).
Let e := Ex l sv gt gs.
Let e' := Ex (l ++ [i]) sv gt gs.
Lemma offq_more j : j <= len l -> offq e' j = offq e j.
Proof. intros L. unfold offq. cbn [x_sent e e']. now apply off_app. Qed.
Lemma offr_more j : j <= len l -> offr e' j = offr e j.
Proof. intros L. unfold offr. cbn [x_sent e e']. now apply off_app. Qed.
Lemma nth_more j : j < len l -> nth j (l ++ [i]) 0 = nth j l 0.
Proof. intros L. now apply app_nth1. Qed.
End More.
Theorem acc_start : Acc x_start start.
Proof.
  constructor; try reflexivity; try (cbn; contradiction); [intros i; discriminate|]. split; [intros _ g []|discriminate].
Qed.
Lemma acc_send e i s h : Shape e -> i < len jobs -> ~ In i (x_sent e) -> Acc e s -> Tied (st_log s) h ->
  let e' := Ex (x_sent e ++ [i]) (x_served e) (x_got e) (x_given e) in
  exists s', play true s (tn_acts (turn_of e (MSend_ i))) = Some s' /\ Acc e' s' /\ Tied (st_log s') (h ++ [turn_of e (MSend_ i)]).
Proof.
  intros Sh Li Ni [G Up Pos Ep Bk Hp Hd Rd Ou El Pl Ek] T e'. pose proof (sh_served _ Sh) as L1. pose proof (sh_got _ Sh) as L2. destruct s as [f o l r]. cbn [st_pipe st_log st_read] in *.
  cbn [turn_of tn_acts play true_put negb orb does]. rewrite (proj2 (Nat.ltb_lt 0 _) (qlen_pos _ Li)), Up. eexists. split; [reflexivity|].
  assert (Oq : forall j, j <= len (x_sent e) -> offq e' j = offq e j) by (destruct e; intros; now apply offq_more). assert (Or : forall j, j <= len (x_sent e) -> offr e' j = offr e j) by (destruct e; intros; now apply offr_more).
  assert (On : forall j, j < len (x_sent e) -> nth j (x_sent e') 0 = nth j (x_sent e) 0) by (intros; now apply nth_more).
  assert (Ei : nth_error (x_sent e') (len (x_sent e)) = Some i) by (cbn; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Es : offq e' (S (len (x_sent e))) = offq e (len (x_sent e)) + qlen i) by (rewrite (offq_S _ _ _ Ei), Oq by lia; reflexivity).
  split.
  - constructor; cbn [st_pipe st_log st_read]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + rewrite gather_snoc, G. unfold book. cbn [add x_sent x_served x_got x_given e']. rewrite length_app, Nat.add_1_r, seq_last, map_app. cbn [map]. f_equal.
      * f_equal; [apply map_seq_ext; intros j Lj; now rewrite !Oq, On by lia|]. pose proof (nth_job e' _ _ Ei) as Nj. cbn [x_sent e'] in Nj. now rewrite Oq, Es, Nj by lia.
      * apply map_seq_ext. intros j Lj. now rewrite Oq by lia.
      * apply map_seq_ext. intros j Lj. now rewrite Oq by lia.
      * apply map_seq_ext. intros j Lj. now rewrite !Or by lia.
      * apply map_seq_ext. intros j Lj. now rewrite !Or by lia.
    + rewrite length_app, repeat_length, Up. cbn [x_sent e']. rewrite length_app, Nat.add_1_r. symmetry. exact Es.
    + cbn [x_served e']. now rewrite Oq.
    + rewrite Ep. apply map_seq_ext. cbn [x_served e']. intros j Lj. now rewrite Oq, On by lia.
    + cbn [x_served e']. now rewrite Or.
    + cbn [x_got e']. now rewrite Or by lia.
    + rewrite Hd. apply map_seq_ext. cbn [x_got e']. intros j Lj. now rewrite !Or by lia.
    + rewrite Rd. apply map_seq_ext. cbn [x_served e']. intros j Lj. now rewrite !Or, On by lia.
    + exact Ou.
    + intros c N. rewrite (set_other _ _ _ _ N). exact (El _ N).
    + intros k I. apply in_app_or in I as [I|[I|[]]]; [exact (Pl _ I)|discriminate I].
    + rewrite eok_snoc, Ek, G. cbn [allowed_ fits]. split.
      * intros [H _] g I. unfold matched. cbn [x_sent e']. rewrite nth_error_app1 by (pose proof (sh_from _ Sh _ I); lia). exact (H g I).
      * intros H. split; [intros g I; specialize (H g I); unfold matched in *; cbn [x_sent e'] in H; rewrite nth_error_app1 in H by (pose proof (sh_from _ Sh _ I); lia); exact H|].
        apply andb_true_iff. pose proof (qlen_pos _ Li). split; [apply Nat.ltb_lt; lia|]. cbn [book f_sent]. apply forall_seq. intros j Lj. cbn [fst snd on]. apply orb_true_iff. right. apply Nat.leb_le. apply off_le. lia.
  - cbn [st_log]. apply tied_more; [exact T|]. intros c. cbn [turn_of tn_wire on_wire flat_map fst snd sent_at read_at app]. destruct c as [|c]; cbn; [|auto]. unfold qlen. auto.
Qed.
Lemma acc_serve e s h : Shape e -> x_served e < len (x_sent e) -> Acc e s -> Tied (st_log s) h ->
  let e' := Ex (x_sent e) (S (x_served e)) (x_got e) (x_given e) in
  exists s', play true s (tn_acts (turn_of e MServe)) = Some s' /\ Acc e' s' /\ Tied (st_log s') (h ++ [turn_of e MServe]).
Proof.
  intros Sh L [G Up Pos Ep Bk Hp Hd Rd Ou El Pl Ek] T e'. pose proof (sh_got _ Sh) as L2. destruct (sent_nth e _ L) as (i & Ei & Ni). pose proof (sh_jobs _ Sh _ (nth_error_In _ _ Ei)) as Li. destruct s as [f o l r]. cbn [st_pipe st_log st_read] in *.
  pose proof (qlen_pos _ Li) as Pq. pose proof (rlen_pos _ Li) as Pr. pose proof (offq_S _ _ _ Ei) as Sq. pose proof (offr_S _ _ _ Ei) as Sr. pose proof (off_le qlen (x_sent e) (S (x_served e)) (len (x_sent e)) L) as Lq. fold (offq e (S (x_served e))) (offq e (len (x_sent e))) in Lq.
  assert (Le : len (p_eps (f 0)) = x_served e) by (now rewrite Ep, length_map, length_seq).
  cbn [turn_of tn_acts]. rewrite Ni. cbn [play true_put negb orb does]. rewrite Pos, Up, (proj2 (Nat.ltb_lt 0 _) Pq), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb play true_put negb orb does]. rewrite set_same. cbn [p_up p_pos p_eps p_back p_hpos p_heard].
  rewrite length_app, Nat.add_1_r, Le. cbn [play true_put negb orb does]. rewrite set_same. cbn [p_up p_pos p_eps p_back p_hpos p_heard]. rewrite nth_error_app2, Le, Nat.sub_diag by lia. cbn [nth_error]. rewrite (proj2 (Nat.ltb_lt 0 _) Pr), Bk. eexists. split; [reflexivity|]. rewrite <- Sq, <- Sr.
  set (j := x_served e) in *.
  assert (Fo : f_began (book e) ++ [((0, j), offq e j)] = map (fun j => ((0, j), offq e j)) (seq 0 (S j))) by (rewrite seq_last, map_app; reflexivity).
  split.
  - constructor; cbn [st_pipe st_log st_read]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + rewrite !gather_snoc, G. unfold book. cbn [add x_sent x_served x_got x_given e']. fold j. rewrite !seq_last, !map_app. reflexivity.
    + exact Up.
    + reflexivity.
    + rewrite Ep. cbn [x_served e']. fold j. rewrite seq_last, map_app. cbn [map]. cbn [x_sent e']. rewrite Ni. reflexivity.
    + rewrite length_app, repeat_length, Bk. symmetry. exact Sr.
    + exact Hp.
    + exact Hd.
    + rewrite Rd. unfold amounts. cbn [x_served e']. fold j. rewrite seq_last, map_app. cbn [map]. cbn [x_sent e']. rewrite Ni. reflexivity.
    + exact Ou.
    + intros c N. rewrite !(set_other _ _ _ _ N). exact (El _ N).
    + intros k I. rewrite !in_app_iff in I. destruct I as [[[I|[I|[]]]|[I|[]]]|[I|[]]]; [exact (Pl _ I)|discriminate I|discriminate I|discriminate I].
    + rewrite !eok_snoc, !gather_snoc, G. split; [intros [[[K _] _] _]; exact (proj1 Ek K)|]. intros K0. pose proof (proj2 Ek K0) as K. split; [split; [split; [exact K|]|]|].
      * cbn [allowed_ fits]. rewrite (look_sent _ Sh _ L). rewrite !andb_true_iff, negb_true_iff. split; [split; [reflexivity|]|].
        -- unfold by_span. cbn [book f_began]. rewrite find_seq_none; [reflexivity|]. intros k Lk. apply eqs_no. cbn. intros [= E]. fold j in Lk. lia.
        -- cbn [book f_began]. apply forall_seq. intros k Lk. fold j in Lk. cbn [fst snd on]. apply orb_true_iff. right. apply andb_true_iff. split; [apply negb_true_iff, Nat.eqb_neq; intros E; apply (offq_inj _ Sh) in E; lia|].
           unfold by_span. cbn [book f_done]. rewrite (find_seq _ _ _ k Lk); [reflexivity|now apply eqs_ok|]. intros m Lm E. apply eqs_ok in E. cbn in E. now injection E.
      * cbn [allowed_ fits]. assert (A1 : by_span (0, j) (f_began (add (book e) (Began 0 j (offq e j)))) = Some (offq e j)).
        { cbn [add book f_began]. change (map _ _ ++ _) with (f_began (book e) ++ [((0, j), offq e j)]). rewrite Fo. unfold by_span. rewrite (find_seq _ _ _ j) by (try lia; try (now apply eqs_ok); intros m Lm E; apply eqs_ok in E; cbn in E; now injection E). reflexivity. }
        assert (A2 : f_sent (add (book e) (Began 0 j (offq e j))) = f_sent (book e)) by reflexivity. rewrite A1, A2, (look_sent _ Sh _ L), Nat.eqb_refl, andb_true_r. apply negb_true_iff. unfold by_span. cbn [add book f_done]. rewrite find_seq_none; [reflexivity|]. intros k Lk. apply eqs_no. cbn. intros [= E]. fold j in Lk. lia.
      * cbn [allowed_ fits]. assert (A1 : by_span (0, j) (f_began (add (add (book e) (Began 0 j (offq e j))) (Consumed 0 j (offq e (S j))))) = Some (offq e j)).
        { cbn [add book f_began]. change (map _ _ ++ _) with (f_began (book e) ++ [((0, j), offq e j)]). rewrite Fo. unfold by_span. rewrite (find_seq _ _ _ j) by (try lia; try (now apply eqs_ok); intros m Lm E; apply eqs_ok in E; cbn in E; now injection E). reflexivity. }
        rewrite A1. cbn [is_in andb]. rewrite andb_true_iff, !negb_true_iff. cbn [add book f_said]. split; [apply exists_seq; intros k Lk; fold j in Lk; cbn [fst snd]; apply andb_false_iff; right; apply Nat.eqb_neq; lia|].
        unfold by_msg. rewrite find_seq_none; [reflexivity|]. intros k Lk. fold j in Lk. apply eqm_no. cbn. intros [= E _]. apply (offr_inj _ Sh) in E; lia.
  - cbn [st_log]. rewrite <- !app_assoc. apply tied_more; [exact T|]. intros c. cbn [turn_of tn_wire on_wire flat_map fst snd sent_at read_at app]. destruct c as [|c]; cbn; auto.
Qed.
Lemma acc_fetch e s h : Shape e -> x_got e < x_served e -> Acc e s -> Tied (st_log s) h ->
  let e' := Ex (x_sent e) (x_served e) (S (x_got e)) (x_given e) in
  exists s', play true s (tn_acts (turn_of e MFetch)) = Some s' /\ Acc e' s' /\ Tied (st_log s') (h ++ [turn_of e MFetch]).
Proof.
  intros Sh L [G Up Pos Ep Bk Hp Hd Rd Ou El Pl Ek] T e'. pose proof (sh_served _ Sh) as L2. destruct (sent_nth e (x_got e) ltac:(lia)) as (i & Ei & Ni). pose proof (sh_jobs _ Sh _ (nth_error_In _ _ Ei)) as Li. destruct s as [f o l r]. cbn [st_pipe st_log st_read] in *.
  pose proof (rlen_pos _ Li) as Pr. pose proof (offr_S _ _ _ Ei) as Sr. pose proof (off_le rlen (x_sent e) (S (x_got e)) (x_served e) L) as Lq. fold (offr e (S (x_got e))) (offr e (x_served e)) in Lq.
  assert (Le : len (p_heard (f 0)) = x_got e) by (now rewrite Hd, length_map, length_seq).
  cbn [turn_of tn_acts]. rewrite Ni. cbn [play true_put negb orb does]. rewrite Hp, Bk, (proj2 (Nat.ltb_lt 0 _) Pr), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. rewrite Le. eexists. split; [reflexivity|]. rewrite <- Sr. set (k := x_got e) in *.
  split.
  - constructor; cbn [st_pipe st_log st_read]; rewrite ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + rewrite !gather_snoc, G. unfold book. cbn [add x_sent x_served x_got x_given e']. fold k. rewrite !seq_last, !map_app. reflexivity.
    + exact Up.
    + exact Pos.
    + exact Ep.
    + exact Bk.
    + reflexivity.
    + rewrite Hd. cbn [x_got e']. fold k. rewrite seq_last, map_app. reflexivity.
    + exact Rd.
    + exact Ou.
    + intros c N. rewrite !(set_other _ _ _ _ N). exact (El _ N).
    + intros q I. rewrite !in_app_iff in I. destruct I as [I|[I|[]]]; [exact (Pl _ I)|discriminate I].
    + rewrite !eok_snoc, G. split; [intros [K _]; exact (proj1 Ek K)|]. intros K0. pose proof (proj2 Ek K0) as K. split; [exact K|]. cbn [allowed_ fits]. rewrite (look_said _ Sh _ L). rewrite !andb_true_iff, !negb_true_iff. split; [split; [reflexivity|]|].
      * cbn [book f_read]. apply exists_seq. intros q Lq'. fold k in Lq'. cbn [fst snd]. apply andb_false_iff. right. apply eqs_no. intros [= E _]. apply (offr_inj _ Sh) in E; lia.
      * unfold by_span. cbn [book f_read]. rewrite find_seq_none; [reflexivity|]. intros q Lq'. fold k in Lq'. apply eqs_no. cbn. intros [= E]. lia.
  - cbn [st_log]. apply tied_more; [exact T|]. intros c. cbn [turn_of tn_wire on_wire flat_map fst snd sent_at read_at app]. destruct c as [|c]; cbn; auto.
Qed.
Lemma acc_give e g s h : Shape e -> In (gv_to g) (x_sent e) -> ~ In (gv_to g) (map gv_to (x_given e)) -> gv_from g < x_got e -> Acc e s -> Tied (st_log s) h ->
  let e' := Ex (x_sent e) (x_served e) (x_got e) (x_given e ++ [g]) in
  exists s', play true s (tn_acts (turn_of e (MGive g))) = Some s' /\ Acc e' s' /\ Tied (st_log s') (h ++ [turn_of e (MGive g)]).
Proof.
  intros Sh It Ni L [G Up Pos Ep Bk Hp Hd Rd Ou El Pl Ek] T e'. pose proof (sh_served _ Sh) as L2. pose proof (sh_got _ Sh) as L3. destruct (sent_nth e (gv_from g) ltac:(lia)) as (i & Ei & Nt). pose proof (sh_jobs _ Sh _ (nth_error_In _ _ Ei)) as Li. destruct s as [f o l r]. cbn [st_pipe st_log st_read] in *.
  pose proof (rlen_pos _ Li) as Pr. pose proof (offr_S _ _ _ Ei) as Sr. pose proof (off_le rlen (x_sent e) (S (gv_from g)) (x_served e) ltac:(lia)) as Lq. fold (offr e (S (gv_from g))) (offr e (x_served e)) in Lq.
  assert (Ns : started (gv_to g) (St f o (l ++ [Use (gv_to g) 0 (gv_from g)]) r) = false).
  { destruct (started _ _) eqn:E; [|reflexivity]. destruct (Ni (Ou _ E)). }
  assert (Ga : f_ans (gather (l ++ [Use (gv_to g) 0 (gv_from g)])) = f_ans (book e')) by (rewrite gather_snoc, G; unfold book; cbn [add f_ans x_given e']; now rewrite map_app).
  assert (An : by_nat (gv_to g) (f_ans (book e')) = Some (Of 0 (gv_from g))).
  { unfold by_nat. cbn [book f_ans x_given e']. rewrite map_app, find_app. pose proof (look_no e _ Ni) as N. unfold by_nat in N. cbn [book f_ans] in N. destruct (find _ _); [discriminate N|]. cbn. now rewrite Nat.eqb_refl. }
  cbn [turn_of tn_acts]. unfold from_job at 1. rewrite Nt. cbn [play negb orb]. change (does (St f o l r) (Pick (gv_to g) 0 (gv_from g))) with (Some (St f o (l ++ [Use (gv_to g) 0 (gv_from g)]) r)). change (true_put (St f o l r) (Pick (gv_to g) 0 (gv_from g))) with true. cbn iota.
  replace (true_put _ _) with true.
  2: { symmetry. cbn [true_put st_log st_pipe]. rewrite Ga, An, Nat.eqb_refl, Hd, nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. cbn [option_map Nat.add andb]. apply andb_true_iff. split; apply Nat.leb_le; lia. }
  cbn [does]. rewrite (proj2 (Nat.ltb_lt 0 _) Pr), Bk, (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. unfold place_. rewrite Ns. eexists. split; [reflexivity|].
  split.
  - constructor; cbn [st_pipe st_log st_read].
    + rewrite !gather_snoc, G. unfold book. cbn [add x_sent x_served x_got x_given e']. rewrite map_app. reflexivity.
    + exact Up.
    + exact Pos.
    + exact Ep.
    + exact Bk.
    + exact Hp.
    + exact Hd.
    + exact Rd.
    + intros k H. apply started_ok in H as (z & I). cbn [st_out x_given e'] in *. rewrite map_app. apply in_or_app. apply in_app_or in I as [I|I]; [left; apply Ou; apply started_ok; exists z; exact I|]. apply in_map_iff in I as (A & [= <- _] & _). right. now left.
    + exact El.
    + intros q I. cbn [x_given e']. rewrite map_app, !in_app_iff in *. destruct I as [[I|[I|[]]]|[I|[]]]; [left; exact (Pl _ I)|discriminate I|injection I as <-; right; now left].
    + assert (F : allowed_ (book e) (Use (gv_to g) 0 (gv_from g)) = true) by (cbn [allowed_ fits]; rewrite (look_read _ _ L), (look_no _ _ Ni); reflexivity).
      assert (Q : allowed_ (gather (l ++ [Use (gv_to g) 0 (gv_from g)])) (Place (gv_to g)) = true <-> matched e g).
      { cbn [allowed_]. unfold right_place. rewrite Ga, An. replace (owner _ 0 (gv_from g)) with (owner (book e) 0 (gv_from g)) by (rewrite gather_snoc, G; reflexivity). rewrite (own_ _ Sh _ L), Nat.eqb_eq, Nt. unfold matched. rewrite Ei. split; congruence. }
      rewrite !eok_snoc, G, Q, Ek. cbn [x_given e']. split.
      * intros [[K _] M] g0 I. apply in_app_or in I as [I|[<-|[]]]; [exact (K _ I)|exact M].
      * intros K. split; [split; [|exact F]|].
        -- intros g0 I. apply (K g0). apply in_or_app. now left.
        -- apply (K g). apply in_elt.
  - cbn [st_log]. rewrite <- app_assoc. apply tied_more; [exact T|]. intros c. cbn. auto.
Qed.
Theorem acc_step e m e' s h : Shape e -> Step e m e' -> Acc e s -> Tied (st_log s) h -> exists s', play true s (tn_acts (turn_of e m)) = Some s' /\ Acc e' s' /\ Tied (st_log s') (h ++ [turn_of e m]).
Proof.
  intros Sh St A T. destruct St as [e i L N|e L|e L|e g I N L _]; [now apply acc_send|now apply acc_serve|now apply acc_fetch|now apply acc_give].
Qed.

(** ** What the history says (TR58) *)
(** The events of the connection, and the conversions, are those of the
    execution, no more and no less. *)
Theorem says_reads e h : Realizes e h -> reads_in (wire 0 h) = map (fun k => mkReading k (jobr (nth k (x_sent e) 0)) (offr e k) (offr e (S k)) true) (seq 0 (x_got e)).
Proof.
  induction 1 as [|e h m e' R IH St]; [reflexivity|]. pose proof (shape_of _ _ R) as Sh. pose proof (sh_served _ Sh) as L1. pose proof (sh_got _ Sh) as L2. unfold reads_in in *. rewrite wire_app, wire_one, flat_map_app, IH. destruct St as [e i L N|e L|e L|e g T N L A]; cbn [x_got turn_of tn_wire on_wire flat_map]; rewrite ?app_nil_r.
  - cbn [fst snd Nat.eqb app flat_map ev_reads]. apply map_seq_ext. intros k Lk. unfold offr. cbn [x_sent]. rewrite nth_more, !off_app by lia. reflexivity.
  - cbn. now rewrite ?app_nil_r.
  - rewrite seq_last, map_app. cbn. do 2 f_equal. destruct (sent_nth e (x_got e) ltac:(lia)) as (i & E & ->). f_equal. symmetry. exact (offr_S _ _ _ E).
  - reflexivity.
Qed.
Theorem says_begun e h : Realizes e h -> map qi_req (begun (wire 0 h)) = map jobq (x_sent e).
Proof.
  induction 1 as [|e h m e' R IH St]; [reflexivity|]. unfold begun in *. rewrite wire_app, wire_one, flat_map_app, map_app, IH. destruct St; cbn; rewrite ?app_nil_r; try reflexivity. now rewrite map_app.
Qed.
Theorem says_convs e h : Realizes e h -> convs h = map (done_conv e) (x_given e).
Proof.
  induction 1 as [|e h m e' R IH St]; [reflexivity|]. pose proof (shape_of _ _ R) as Sh. pose proof (sh_served _ Sh) as L1. pose proof (sh_got _ Sh) as L2. rewrite convs_app, IH. destruct St as [e i L N|e L|e L|e g T N L A]; cbn [x_given]; unfold convs; cbn; rewrite ?app_nil_r; try reflexivity.
  - apply map_ext_in. intros g I. unfold done_conv. rewrite (from_more (x_sent e) i _ _ _ _ e); [reflexivity|pose proof (sh_from _ Sh _ I); lia|reflexivity].
  - now rewrite map_app.
Qed.
Lemma other_wire e h c : Realizes e h -> c <> 0 -> wire c h = [].
Proof.
  intros R N. destruct c as [|c]; [destruct (N eq_refl)|]. clear N. induction R as [|e h m e' R IH St]; [reflexivity|]. rewrite wire_app, wire_one, IH. destruct m; reflexivity.
Qed.
Lemma source_there e h s g : Realizes e h -> Acc e s -> In g (x_given e) -> Source (st_log s) h (done_conv e g).
Proof.
  intros R A I. pose proof (shape_of _ _ R) as Sh. pose proof (sh_from _ Sh _ I) as L. pose proof (sh_served _ Sh) as L1. pose proof (sh_got _ Sh) as L2. unfold Source, done_conv. cbn [cv_key cv_to cv_in cv_head]. split; [rewrite (ac_gather _ _ A); exact (look_ans _ Sh _ I)|].
  eexists _, _. rewrite (says_reads _ _ R), nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. cbn [option_map Nat.add]. split; [reflexivity|]. cbn [rd_owner rd_rsp]. unfold request_at. rewrite (says_begun _ _ R), nth_error_map, (nth_error_nth' _ 0) by lia.
  split; [reflexivity|]. split; [reflexivity|]. unfold is_head. apply bytes_eqb_eq.
Qed.
Theorem realizes_acts e h : Realizes e h -> exists s, Actual h s /\ Acc e s.
Proof.
  induction 1 as [|e h m e' R (s & A & K) St]; [exists start; split; [constructor|exact acc_start]|]. pose proof (Re_more _ _ _ _ R St) as R'.
  destruct (acc_step _ _ _ _ _ (shape_of _ _ R) St K (actual_tied _ _ A)) as (s' & P' & K' & T'). exists s'. split; [|exact K']. apply (Ac_more _ s _ _ A P' T'). intros v I.
  assert (Iv : In v (convs (h ++ [turn_of e m]))) by (rewrite convs_app; apply in_or_app; right; unfold convs; cbn; now rewrite app_nil_r).
  rewrite (says_convs _ _ R') in Iv. apply in_map_iff in Iv as (g & <- & Ig). exact (source_there _ _ _ _ R' K' Ig).
Qed.
Theorem realizes_real e h : Realizes e h -> Real h.
Proof. intros R. destruct (realizes_acts _ _ R) as (s & A & _). now exists s. Qed.

(** ** Which conditions can fail here (TR63)
    Boundaries and response ends are right whatever the gateway does:
    they are matters of the origin and of the reading.  Attribution and
    conversion are not, and neither gives the other. *)
Theorem always_bound e h : Realizes e h -> Boundary h.
Proof. intros R. destruct (realizes_acts _ _ R) as (s & A & K). apply (boundary_same _ _ A). exact (bound_is _ _ (shape_of _ _ R) K). Qed.
Theorem always_grounded e h : Realizes e h -> EndGrounded h.
Proof.
  intros R c. destruct (Nat.eq_dec c 0) as [->|N]; [exact (run_no_bad _ _ _ _ (hop_run _ _ R))|]. rewrite (other_wire _ _ _ R N). intros (t1 & e0 & t2 & i & a & z & fin & E & _). destruct t1; discriminate E.
Qed.
Theorem attribution_is e h : Realizes e h -> (Attribution h <-> forall g, In g (x_given e) -> matched e g).
Proof. intros R. destruct (realizes_acts _ _ R) as (s & A & K). rewrite (attribution_same _ _ A). exact (judge_is _ _ (shape_of _ _ R) K). Qed.
Theorem transformation_is e h : Realizes e h -> (Transformation h <-> forall g, In g (x_given e) -> Faithful (done_conv e g)).
Proof.
  intros R. unfold Transformation. rewrite (says_convs _ _ R). split; [intros H g I; apply H; now apply in_map|]. intros H v I. apply in_map_iff in I as (g & <- & I). exact (H _ I).
Qed.
Theorem good_is e h : Realizes e h -> (Good h <-> forall g, In g (x_given e) -> matched e g /\ Faithful (done_conv e g)).
Proof.
  intros R. unfold Good. rewrite (attribution_is _ _ R), (transformation_is _ _ R). split; [intros (_ & H1 & H2 & _); auto|]. intros H. split; [exact (always_bound _ _ R)|]. split; [intros g I; exact (proj1 (H g I))|]. split; [intros g I; exact (proj2 (H g I))|exact (always_grounded _ _ R)].
Qed.
(** An execution has a history, and all that it has agree. *)
Theorem one_verdict e h h' : Realizes e h -> Realizes e h' -> Good h -> Good h'.
Proof. intros R R' G. apply (good_is _ _ R'). exact (proj1 (good_is _ _ R) G). Qed.
Definition ExOK (e : ex) : Prop := exists h, Realizes e h /\ Good h.
Theorem exok_is e : Reached e -> (ExOK e <-> forall g, In g (x_given e) -> matched e g /\ Faithful (done_conv e g)).
Proof. intros (h & R). split; [intros (h' & R' & G); exact (proj1 (good_is _ _ R') G)|]. intros H. exists h. split; [exact R|]. exact (proj2 (good_is _ _ R) H). Qed.

(** *** A gateway that converts rightly
    Not a part of [Realizes]: a theorem on those gateways of which it is
    true that they do. *)
Theorem right_maker : (forall q o out, In q jobs -> able q (site q) o out -> forall i k, Faithful (Conv i k (is_head q) o (h1rsp (site q)) (h1rsp out))) -> forall e h, Realizes e h -> Transformation h.
Proof.
  intros H e h R. pose proof (shape_of _ _ R) as Sh. pose proof (sh_served _ Sh) as L1. pose proof (sh_got _ Sh) as L2. apply (transformation_is _ _ R). intros g I. apply H; [|exact (sh_able _ Sh _ I)]. apply job_in. pose proof (sh_from _ Sh _ I) as L.
  destruct (sent_nth e (gv_from g) ltac:(lia)) as (i & E & Nt). unfold from_job. rewrite Nt. exact (sh_jobs _ Sh _ (nth_error_In _ _ E)).
Qed.
End Good_origin.
End System.
