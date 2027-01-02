(** * DELTA-O97 (file HapFlowWorld): HAProxy that sends on, and nginx

    The joint execution of DELTA-D3-B ([HapFileWorld]: any number of clients,
    one HAProxy with its pool, one nginx with static files, its timers, workers
    and limits) with the HAProxy of [HapFlow] in the place of that of [HapPool].
    The conditions between the two sides are the same ([Hap_law], [Srv_law]).

    Compatible both ways:
    - [under_step], [under_hist]: without what is being read and written, each
      execution is one of [HapFileWorld.jhist], with moments in which nothing
      happens there.  So what was proved of every moment there holds here
      ([under_at]; [under_fit] and [under_role] are two such);
    - [joint_in]: each execution there is one here, in which every response is
      read and written at once.

    The octets, from the client back to nginx:
    - [four_places]: of a response under way, written by HAProxy, read by
      HAProxy, arrived, and written by nginx, in this order;
    - [given_made], [whole_made]: an octet of the content written to a client is
      octet [z] of a response that nginx made on this connection, and this
      response has its number and its head on the record of nginx.

    That this response is the one to the client's request is
    [HapFileFacts.delivered], for those that were relayed whole; no security
    property is stated here.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine HapPoolFacts HapOwner HapPart HapFlow HapFlowFacts HapFlowSays.
From DMNginx Require NgxSide NgxFacts NgxChunk NgxFile NgxFileRun NgxFileRole NgxServerFacts.
From DMNginx Require Import NgxTimes NgxCaps NgxServer.
From DMJoint Require Import HapFileWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section WORLD.
Context {Tm : times}.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Variables (ca : caps) (ph : nat) (cd : D.code) (date : bytes -> Z) (page : nat -> bytes) (etag : NgxFile.stat -> bytes).
Local Abbreviation Fstep := (fstep K Sg kf cap thr tries).
Local Abbreviation Frun := (frun K Sg kf cap thr tries).
Local Abbreviation Sstep := (sstep ca ph cd date page etag).
Local Abbreviation Jstep := (jstep K Sg kf cap thr tries ca ph cd date page etag).
Local Abbreviation Jstart := (jstart K Sg).
Local Abbreviation Jhist := (jhist K Sg kf cap thr tries ca ph cd date page etag).
Local Abbreviation tells_ := (FR.tells cd).

(** ** The state, and the steps *)
Record flows := Flows { o_hap : flow K; o_srv : server }.
(** What DELTA-D3-B sees of it. *)
Definition under (o : flows) : joint K := Joined K (f_m (o_hap o)) (o_srv o).
Inductive ostep (o : flows) : flows -> Prop :=
| OsHap f' : Fstep (o_hap o) f' -> Hap_law K (under o) (f_m f') -> ostep o (Flows f' (o_srv o))
| OsSrv s' : Sstep (o_srv o) s' -> Srv_law K (under o) s' -> ostep o (Flows (o_hap o) s').
Definition ostart (o : flows) : Prop := finit K Sg (o_hap o) /\ sstart (o_srv o).
Definition ohist : (nat -> flows) -> nat -> Prop := Hist ostart ostep.

(** ** Compatible with DELTA-D3-B *)
Lemma under_start o : ostart o -> Jstart (under o).
Proof. intros ((m & I & E) & S). split; [unfold under; cbn; now rewrite E|exact S]. Qed.
Theorem under_step o o' : ostep o o' -> under o' = under o \/ Jstep (under o) (under o').
Proof.
  intros [f' S L|s' S L]; [|right; exact (JsSrv _ _ _ _ _ _ _ _ _ _ _ _ (under o) s' S L)]. destruct (pool_sees _ _ _ _ _ _ _ _ S) as [E|S']; [left; unfold under; cbn; now rewrite E|right; exact (JsHap _ _ _ _ _ _ _ _ _ _ _ _ (under o) _ S' L)].
Qed.
(** An execution is one of [HapFileWorld.jhist], with moments in which nothing
    happens there.  [f n] is the moment there. *)
Theorem under_hist h M : ohist h M -> exists g N f, Jhist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = under (h n)) /\
  (forall n, n < M -> f (S n) <= S (f n)) /\ forall i, i <= N -> exists n, n <= M /\ f n = i.
Proof. intros [I St]. apply (squeeze under); [exact (under_start _ I)|]. intros n L. exact (under_step _ _ (St n L)). Qed.
(** And each execution there is one here, in which each response is read and
    written at once. *)
Theorem joint_in h M : Jhist h M -> ohist (fun n => Flows (still K (j_hap K (h n))) (j_srv K (h n))) M.
Proof.
  intros [[I1 I2] St]. split; [split; [exists (j_hap K (h 0)); auto|exact I2]|]. intros n L. cbn beta. destruct (St n L) as [m' S X|s' S X]; cbn [j_hap j_srv].
  - apply (OsHap (Flows (still K (j_hap K (h n))) (j_srv K (h n))) (still K m')); [|destruct (h n); exact X]. apply FPool; [exact S|split; discriminate].
  - apply (OsSrv (Flows (still K (j_hap K (h n))) (j_srv K (h n))) s'); [exact S|destruct (h n); exact X].
Qed.
(** What holds at each moment there holds here. *)
Corollary under_at (P : joint K -> Prop) : (forall h M n, Jhist h M -> n <= M -> P (h n)) -> forall h M n, ohist h M -> n <= M -> P (under (h n)).
Proof. intros Q h M n H L. destruct (under_hist _ _ H) as (g & N & f & G & Fm & Mo & A & _). rewrite <- (A n L). apply (Q g N); [exact G|]. rewrite <- Fm. apply Mo; lia. Qed.
Theorem flow_runs h M n : ohist h M -> n <= M -> Frun (o_hap (h n)).
Proof. intros [[I _] St]. induction n as [|n IH]; intros L; [exact (FR0 _ _ _ _ _ _ _ I)|]. specialize (IH ltac:(lia)). destruct (St n L) as [f' S _|s' _ _]; cbn; [exact (FRS _ _ _ _ _ _ _ _ IH S)|exact IH]. Qed.

(** ** Four places on one line *)
Hypothesis One : 0 < cp_req ca.
Lemma under_fit h M n : ohist h M -> n <= M -> Fit K (under (h n)).
Proof. apply (under_at (Fit K)). intros g N i G L. exact (fit_all K Sg kf cap thr tries ca ph cd date page etag One g N i G L). Qed.
Lemma under_role h M n c : ohist h M -> n <= M -> or_run (FR.file_role cd date page etag) (a_or (line_at K (under (h n)) c)).
Proof. apply (under_at (fun j => or_run (FR.file_role cd date page etag) (a_or (line_at K j c)))). intros g N i G L. exact (fn_run _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ (srv_good K Sg kf cap thr tries ca ph cd date page etag One g N i G L) c)). Qed.
(** The side of nginx on connection [c]. *)
Definition side_at (o : flows) (c : nat) : D.st := side_of (line_at K (under o) c).
Definition wire (o : flows) (c : nat) : bytes := D.s_wire (side_at o c).
Lemma front_nth (x y : bytes) p b : starts x y -> nth_error x p = Some b -> nth_error y p = Some b.
Proof. intros (z & ->) E. rewrite nth_error_app1; [exact E|]. apply nth_error_Some. congruence. Qed.
(** What HAProxy has is the front of what nginx has written. *)
Lemma came_wire h M n c p b : ohist h M -> n <= M -> nth_error (from_server K (f_m (o_hap (h n))) c) p = Some b -> nth_error (wire (h n) c) p = Some b.
Proof.
  intros H L E. pose proof (ft_read _ _ (under_fit _ _ _ H L) c) as F. cbn [under j_hap] in F. apply (front_nth _ _ _ _ F) in E. unfold here in E. rewrite nth_error_firstn in E. destruct (p <? _); [exact E|discriminate E].
Qed.
(** Of a response under way: written to the client, read by HAProxy, arrived,
    written by nginx. *)
Theorem four_places h M n k w : ohist h M -> n <= M -> let f := o_hap (h n) in f_wr f k = Some w -> let c := w_on w in let g := got K (f_m f) (f_rd f c) w in
  w_n w <= len (head_out (w_ka w) (w_head w)) + g /\ w_at w + (oh_len (w_head w) + g) <= len (from_server K (f_m f) c) /\ len (from_server K (f_m f) c) <= a_out (line_at K (under (h n)) c) /\ len (from_server K (f_m f) c) <= len (wire (h n) c).
Proof.
  intros H L f E c g. destruct (in_order _ _ _ _ _ _ _ _ _ (flow_runs _ _ _ H L) E) as (A & B). split; [exact A|]. split; [exact B|]. destruct (ft_read _ _ (under_fit _ _ _ H L) c) as (z & Z). apply (f_equal (@List.length _)) in Z. cbn [under j_hap] in Z. unfold here in Z. rewrite length_firstn, length_app in Z. unfold wire, side_at. fold f in Z. lia.
Qed.

(** ** Each octet of content, back to a response of nginx *)
Lemma in_texts E p b : nth_error (DMNginx.NgxFacts.texts E) p = Some b -> exists i x z, nth_error E i = Some x /\ nth_error (D.e_text x) z = Some b /\ p = len (DMNginx.NgxFacts.texts (firstn i E)) + z.
Proof.
  revert p. induction E as [|x E IH]; intros p N; [destruct p; discriminate N|]. unfold DMNginx.NgxFacts.texts in *. cbn [map concat] in N. destruct (Nat.lt_ge_cases p (len (D.e_text x))) as [Q|Q].
  - rewrite nth_error_app1 in N by exact Q. exists 0, x, p. auto.
  - rewrite nth_error_app2 in N by exact Q. destruct (IH _ N) as (i & y & z & A & B & C). exists (S i), y, z. split; [exact A|]. split; [exact B|]. cbn [firstn map concat]. rewrite length_app. lia.
Qed.
(** Octet [p] of what nginx wrote on [c] is octet [z] of its response number
    [i], made for its request number [r] by reason [y]. *)
Definition NgxOctet (o : flows) (c p : nat) (b : byte) : Prop := exists i x z r y, nth_error (D.s_resp (side_at o c)) i = Some x /\ nth_error (D.e_text x) z = Some b /\
  p = len (DMNginx.NgxFacts.texts (firstn i (D.s_resp (side_at o c)))) + z /\ tells_ (a_or (line_at K (under o) c)) (FR.Made i r y).
Lemma wire_made h M n c p b : ohist h M -> n <= M -> nth_error (wire (h n) c) p = Some b -> NgxOctet (h n) c p b.
Proof.
  intros H L E. pose proof (under_role _ _ _ c H L) as R. pose proof (NgxFileRun.file_text _ _ _ _ _ (FR.role_file _ _ _ _ _ R)) as T. cbn [FR.pair_of fst] in T. unfold wire, side_at, side_of in *.
  assert (E' : nth_error (DMNginx.NgxFacts.texts (D.s_resp (FR.f_st (a_or (line_at K (under (h n)) c))))) p = Some b) by (rewrite T, nth_error_app1; [exact E|apply nth_error_Some; congruence]).
  destruct (in_texts _ _ _ E') as (i & x & z & A & B & C). destruct (FR.all_made _ _ _ _ _ _ _ R A) as (y & Y). exists i, x, z, (D.e_no x), y. auto.
Qed.
(** An octet that client [k] has of a response under way is of the head that
    HAProxy made, or nginx wrote it, in this response.  It does not say that
    nginx made that one for the request of [k]: that is the question of the
    pair (DELTA-O73, SK-Q3). *)
Theorem given_made h M n k w z b : ohist h M -> n <= M -> let f := o_hap (h n) in f_wr f k = Some w -> nth_error (given K (f_m f) w) z = Some b -> let hd := len (head_out (w_ka w) (w_head w)) in
  (z < hd /\ nth_error (head_out (w_ka w) (w_head w)) z = Some b) \/ exists i, z = hd + i /\ i < got K (f_m f) (f_rd f (w_on w)) w /\ NgxOctet (h n) (w_on w) (w_at w + (oh_len (w_head w) + i)) b.
Proof.
  intros H L f E N hd. destruct (given_from _ _ _ _ _ _ _ _ _ _ _ (flow_runs _ _ _ H L) E N) as ([X|(i & X1 & X2 & X3)] & _); [left; exact X|right]. exists i. split; [exact X1|]. split; [exact X2|]. apply (wire_made _ _ _ _ _ _ H L). exact (came_wire _ _ _ _ _ _ H L X3).
Qed.
(** The same for one that was relayed whole. *)
Theorem whole_made h M n k w j p b : ohist h M -> n <= M -> let m := f_m (o_hap (h n)) in In w (cs_wr (m_cl m k)) -> wv_fin w = true -> wv_src w = Some j -> fst (wv_at w) <= p < snd (wv_at w) -> nth_error (to_client K m k) p = Some b ->
  let c := m_src m k (wv_no w) in exists e ka h0 s, nth_error (u_rd (m_up m c)) j = Some e /\ oh_bound h0 = BLen s /\ let z := p - fst (wv_at w) in let hd := len (head_out ka h0) in
  (z < hd /\ nth_error (head_out ka h0) z = Some b) \/ exists i, z = hd + i /\ i < s /\ NgxOctet (h n) c (fst (rv_at e) + (oh_len h0 + i)) b.
Proof.
  intros H L m I F E X N c. destruct (told_from _ _ _ _ _ _ _ _ _ _ _ _ (pool_under _ _ _ _ _ _ _ (flow_runs _ _ _ H L)) I F E X N) as (e & ka & h0 & s & E1 & _ & E3 & Q). exists e, ka, h0, s. split; [exact E1|]. split; [exact E3|]. cbv zeta. destruct Q as [Q|(i & Q1 & Q2 & Q3)]; [left; exact Q|right].
  exists i. split; [exact Q1|]. split; [exact Q2|]. apply (wire_made _ _ _ _ _ _ H L). exact (came_wire _ _ _ _ _ _ H L Q3).
Qed.
End WORLD.
