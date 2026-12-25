(** * IV281-IV288: HS's request boundary on two requests that nginx read

    [HSJoint.hs_conn_no] is about a run of HF's client and server together
    ([HFConn.JRun]).  Here it is brought to a given execution of
    [NgxTwo.TwoExec].

    - [Client], [client_two] (IV281, IV282): what is asked of the client.
      Its own run has to have written every octet that arrived
      ([lift_server] asks that), also those behind the second request.  If
      there are none ([Drained]) the run exists; otherwise it is a premise,
      and [close_no_more] shows that it can be impossible;
    - [joint] (IV283, IV284): the two runs are one run of the connection;
    - [ngx_obs] (IV285): what nginx did, as an SD 1.0 hop.  A reader is an
      accepted request: it begins at the octets that nginx had received less
      those that were left in its buffer at the parser's entry, and takes
      what nginx took.  A writer is one of the client's texts, at the place
      where it lies in what was written.  Neither mentions the other, nor
      HF, nor HS's conclusion; [obs_can_fail] in SafeWit.v has a hop of this
      form that is smuggling;
    - [writers_same] (IV286), [readers_same] (IV287): they are the writers
      and readers of [HSJoint.conn_obs];
    - [ngx_two_safe] (IV288): so there is no chain smuggling in [ngx_obs];
    - [accepted_written]: the two accepted requests are written out, not only
      begun;
    - [ngx_two_safe_direct]: the same, for the given division of the octets
      into the two requests' texts, from [NgxTwoHS.TwoJoined] alone,
      without [ReqPersists] and without a run of HF;
    - [text_readers_at], [text_safe_direct] (IV391): that for any two texts
      that the strict grammar reads as two requests.

    Request direction, one connection, two accepted requests, SD 1.0.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require HFDuplex.
From FvHttp Require Import HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HSJoint.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import ConnSafe NgxLife LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo ConnHS NgxTwoHS NgxTwoHF.
Import ListNotations.
Local Open Scope nat_scope.

Lemma dec_length a : length (dec a) = length a.
Proof. exact (length_map _ a). Qed.

(** ** The client (IV281, IV282) *)

(** The client that wrote two requests, and waits. *)
Definition client_two (q1 q2 : request) : cconn :=
  mkCconn [] [] EOpen [q1; q2] [q1; q2] [] (ser q1 ++ ser q2) [] (if says_close (req_fields q2) then MQuiet else MSend).

Lemma persists_no_close q : ReqPersists false q -> says_close (req_fields q) = false.
Proof. exact (persists_close _ _ _ _). Qed.

Theorem client_two_run c q1 q2 : c_persist c = true -> ser_ok q1 = true -> ser_ok q2 = true -> ReqPersists false q1 -> KRun c cfresh (client_two q1 q2).
Proof.
  intros Cp O1 O2 P. apply persists_no_close in P.
  assert (Al : forall q, SaysAlways (c_persist c) (req_fields q)) by (intros q E; congruence).
  pose proof (K_start c cfresh q1 (ser q1) _ eq_refl eq_refl eq_refl (ser_octets q1 O1) (Al q1) (fun _ => eq_refl)) as S1. rewrite P in S1. cbn [cfresh c_all c_in c_end c_sent c_wait c_got c_out app] in S1.
  match type of S1 with KStep _ _ ?s => set (s1 := s) in * end.
  pose proof (K_write c s1 (ser q1) [] (or_introl eq_refl) (eq_sym (app_nil_r _))) as S2. unfold s1 in S2 at 2. cbn [s1 c_all c_in c_end c_sent c_wait c_got c_out c_mode app] in S2.
  match type of S2 with KStep _ _ ?s => set (s2 := s) in * end.
  pose proof (K_start c s2 q2 (ser q2) _ eq_refl eq_refl eq_refl (ser_octets q2 O2) (Al q2) ltac:(intros E; discriminate E)) as S3. cbn [s2 c_all c_in c_end c_sent c_wait c_got c_out app] in S3.
  match type of S3 with KStep _ _ ?s => set (s3 := s) in * end.
  assert (S4 : KStep c s3 (client_two q1 q2)).
  { refine (K_write c s3 (ser q2) [] _ (eq_sym (app_nil_r _))). unfold reads, s3. cbn [c_mode]. destruct (says_close (req_fields q2)); [right|left]; reflexivity. }
  exact (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_step _ _ _ _ (KR_here _ _) S1) S2) S3) S4).
Qed.

(** nginx has nothing left behind the second request. *)
Definition Drained (e : exec) : Prop := forall W p o, c_ph (e_s2 e) = PEnd (EAcc W p o) -> Z.to_nat p = length W.

(** A client that said "close" writes no octet behind that request: there is
    no [Client] of what arrived if anything did. *)
Theorem close_no_more c k q1 q2 a x : ser_ok q1 = true -> ser_ok q2 = true -> says_close (req_fields q2) = true ->
  Client c k (ser q1 ++ ser q2 ++ a :: x) -> False.
Proof.
  intros O1 O2 Cl Ck. refine (ConnSafe.close_no_more c k [q1] q2 a x ltac:(repeat constructor; assumption) Cl _).
  cbn. rewrite app_nil_r, <- app_assoc. exact Ck.
Qed.

(** ** One run of the connection (IV283, IV284) *)
(** HS-O44a: nor has the server seen the client's FIN. *)
Theorem joint c d k h : Client c k (s_all h) -> SRun d sfresh h -> s_end h <> EFin -> JRun c d jfresh (k, h).
Proof. intros Ck S Fh. exact (ConnSafe.joint c d k h Ck S (fun X => match Fh X with end)). Qed.

(** ** What nginx did (IV285)

    Places are octets of the connection, counted from the first request. *)

(** What has arrived when the second request ends: what the first run got,
    and what the second read. *)
Definition arrived (e : exec) : bytes :=
  dec (skipn (length (e_k0 e)) (got (c_ph (e_s1 e)))) ++ dec (skipn (length (e_k e ++ e_r e)) (got (c_ph (e_s2 e)))).
(** Where the second run begins: at the first octet of its buffer that is
    not consumed, that is, as many octets before the last one received as
    are left there. *)
Definition second_at (e : exec) : nat := (length (got (c_ph (e_s1 e))) - length (e_k0 e)) - length (e_r e).
(** An accepted request, from [a] on, behind [K] in the buffer. *)
Definition reader (K : list Z) (a : nat) (s : cst) : list (rmsg nat) :=
  match c_ph s with PEnd (EAcc _ p _) => [RM a (iv a (a + (Z.to_nat p - length K)))] | _ => [] end.
Definition readers (e : exec) : list (rmsg nat) := reader (e_k0 e) 0 (e_s1 e) ++ reader (e_k e) (second_at e) (e_s2 e).

Definition ngx_obs (us : list bytes) (e : exec) : nat -> hop nat := fun _ => Hop (writers 0 0 us) (readers e).

(** ** The writers (IV286) *)
Theorem writers_same k us : TextsOf us (c_sent k) -> xs us = c_out k ++ c_left k -> conn_w (c_out k ++ c_left k) (length (c_sent k)) = writers 0 0 us.
Proof. exact (ConnSafe.writers_same k us). Qed.

(** ** Any two texts (IV391)

    [u1], [u2]: octets that the strict grammar reads as [q1], [q2], alone and
    whatever follows; nothing is asked of how they were written.  nginx
    accepts them at their own places, so the hop with these two writers is
    not smuggling. *)
Section Texts.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IRm : forall i, IR i -> i = SI.new_request.
  Variable BR : SE.kept -> Prop.
  Hypothesis BRm : forall x, BR x -> SE.kept_ok x.
  Hypothesis BRi : forall x, BR x -> SE.kept_in x.
  Variable on : S.guard -> bool.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
  Variables (u1 u2 : bytes) (q1 q2 : request) (cl1 cl2 : bool).
  Variable later : list bytes.
  Hypothesis O1 : ReqOctets strict u1 q1 cl1.
  Hypothesis O2 : ReqOctets strict u2 q2 cl2.
  Hypothesis Sh : NgxHF.Short (xs (u1 :: u2 :: later)).
  Variable e : exec.
  Variable x : SE.kept.
  Hypothesis T : TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (u1 :: u2 :: later))) e.
  Hypothesis R : TwoRepr IR BR x e.
  Hypothesis G : Continuous e.
  Local Abbreviation n1 := (length u1).
  Local Abbreviation n2 := (length u2).

  Lemma text_joined : TextJoined false u1 u2 q1 q2 later e.
  Proof. exact (ngx_two_texts_continuous IR IRm BR BRm BRi _ _ _ _ _ _ CS false u1 u2 q1 q2 cl1 cl2 later O1 O2 Sh e x T R G). Qed.
  Lemma text_ends : exists W1 p1 o1 W2 p2 o2, c_ph (e_s1 e) = PEnd (EAcc W1 p1 o1) /\ c_ph (e_s2 e) = PEnd (EAcc W2 p2 o2) /\
    Z.to_nat p1 = length (e_k0 e) + n1 /\ Z.to_nat p2 = length (e_k e) + n2 /\ Z.to_nat p1 <= length W1 /\ Z.to_nat p2 <= length W2 /\ second_at e = n1.
  Proof.
    pose proof text_joined as [Cf Rs _ _]. destruct T as [Hd _ Bo (W1 & p1 & o1 & E1) _ Nx (W2 & p2 & o2 & E2) _ _]. destruct R as [(i & Ii & Ri) B _ _ _ Rn].
    assert (F1 : Q.Fresh (e_q1 e)) by (apply init_fresh; rewrite <- (IRm _ Ii); exact Ri).
    assert (F2 : Q.Fresh (e_q2 e)) by (apply init_fresh; rewrite <- (proj2 (proj2 (BRm x B))); exact Rn).
    pose proof (end_inside _ _ _ _ _ _ _ _ _ _ _ _ _ F1 (cstar_trans _ _ _ _ _ _ _ _ _ Hd Bo) E1) as L1. pose proof (end_inside _ _ _ _ _ _ _ _ _ _ _ _ _ F2 Nx E2) as L2.
    pose proof (xc_end1 _ _ _ _ _ _ _ Cf _ _ _ E1) as P1. pose proof (xc_end2 _ _ _ _ _ _ _ Cf _ _ _ E2) as P2. pose proof (Rs _ _ _ E1) as Er.
    exists W1, p1, o1, W2, p2, o2. do 6 (split; [assumption|]). unfold second_at. rewrite E1, Er, length_skipn. cbn [got]. lia.
  Qed.

  Theorem text_readers_at : readers e = [RM 0 (iv 0 n1); RM n1 (iv n1 (n1 + n2))].
  Proof.
    destruct text_ends as (W1 & p1 & o1 & W2 & p2 & o2 & E1 & E2 & P1 & P2 & _ & _ & A). unfold readers, reader. rewrite E1, E2, A, P1, P2.
    replace (length (e_k0 e) + n1 - length (e_k0 e)) with n1 by lia. replace (length (e_k e) + n2 - length (e_k e)) with n2 by lia. reflexivity.
  Qed.
  Theorem text_safe_direct us : ~ ChainSmuggling (ngx_obs (u1 :: u2 :: us) e) 0.
  Proof.
    apply (boundary_no_smuggling _ (ngx_obs (u1 :: u2 :: us) e) 0). intros n _. unfold ngx_obs. rewrite text_readers_at. cbn [writers hw hr Nat.add].
    assert (N1 : 0 < n1) by (destruct O1 as [N _]; destruct u1; [contradiction|cbn; lia]). split.
    - intros m [<-|[<-|[]]]; eexists; [split; [left; reflexivity|]|split; [right; left; reflexivity|]]; (split; [reflexivity|intros u H; exact H]).
    - intros [|[|j]] [|[|i]] a b A B E; cbn in A, B; try reflexivity; try (destruct j; discriminate A); try (destruct i; discriminate B); injection A as <-; injection B as <-; cbn in E; lia.
  Qed.
End Texts.

(** ** The readers (IV287) *)
Section Main.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IRm : forall i, IR i -> i = SI.new_request.
  Variable BR : SE.kept -> Prop.
  Hypothesis BRm : forall x, BR x -> SE.kept_ok x.
  Hypothesis BRi : forall x, BR x -> SE.kept_in x.
  Variable on : S.guard -> bool.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
  Variables q1 q2 : request.
  Variable later : list bytes.
  Hypothesis O1 : ser_ok q1 = true.
  Hypothesis O2 : ser_ok q2 = true.
  Hypothesis Sh : NgxHF.Short (xs (ser q1 :: ser q2 :: later)).
  Variable e : exec.
  Variable x : SE.kept.
  Hypothesis T : TwoExec Q.conf_default V Call Disp PCall KR (enc (xs (ser q1 :: ser q2 :: later))) e.
  Hypothesis R : TwoRepr IR BR x e.
  Hypothesis G : Continuous e.
  Local Abbreviation n1 := (length (ser q1)).
  Local Abbreviation n2 := (length (ser q2)).

  Lemma joined_ : TwoJoined false q1 q2 later e.
  Proof. exact (ngx_two_requests_continuous IR IRm BR BRm BRi _ _ _ _ _ _ CS false q1 q2 later O1 O2 Sh e x T R G). Qed.

  (** Where the two runs ended, and that they had received as much. *)
  Lemma ends : exists W1 p1 o1 W2 p2 o2, c_ph (e_s1 e) = PEnd (EAcc W1 p1 o1) /\ c_ph (e_s2 e) = PEnd (EAcc W2 p2 o2) /\
    Z.to_nat p1 = length (e_k0 e) + n1 /\ Z.to_nat p2 = length (e_k e) + n2 /\ Z.to_nat p1 <= length W1 /\ Z.to_nat p2 <= length W2 /\ second_at e = n1.
  Proof. exact (text_ends IR IRm BR BRm BRi on V Call Disp PCall KR CS (ser q1) (ser q2) q1 q2 _ _ later (ser_octets q1 O1) (ser_octets q2 O2) Sh e x T R G). Qed.

  Theorem readers_at : readers e = [RM 0 (iv 0 n1); RM n1 (iv n1 (n1 + n2))].
  Proof. exact (text_readers_at IR IRm BR BRm BRi on V Call Disp PCall KR CS (ser q1) (ser q2) q1 q2 _ _ later (ser_octets q1 O1) (ser_octets q2 O2) Sh e x T R G). Qed.
  Theorem readers_same z : conn_r (ser q1 ++ ser q2 ++ z) (took_ix [Took q1; Took q2]) = readers e.
  Proof.
    rewrite readers_at. change (took_ix [Took q1; Took q2]) with [0; 1]. unfold conn_r. cbn [map].
    rewrite !(ncut_cons _ _ _ _ _ (ser_octets q1 O1)), !(ncut_cons _ _ _ _ _ (ser_octets q2 O2)). cbn [ncut]. rewrite !Nat.add_0_r. reflexivity.
  Qed.

  (** What arrived in nginx is what arrived in HF's run. *)
  Lemma arrived_same d h : TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h -> s_all h = arrived e.
  Proof.
    intros Tk. pose proof joined_ as [_ Rs (W & y & z & G1 & G2 & Ew) _]. destruct ends as (W1 & p1 & o1 & W2 & p2 & o2 & E1 & E2 & P1 & P2 & L1 & L2 & _).
    destruct (tt_stream _ _ _ _ _ _ _ _ _ _ _ _ Tk) as (z' & Ez). pose proof (Rs _ _ _ E1) as Er. pose proof (tt_rest2 _ _ _ _ _ _ _ _ _ _ _ _ Tk _ _ _ E2) as Si.
    assert (Ar : arrived e = dec (W ++ y)). { unfold arrived. rewrite G1, G2, app_assoc, !skip_all, dec_app. reflexivity. }
    assert (Ls : length (s_all h) = length (arrived e)).
    { rewrite Ar, (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk), Si. rewrite E1 in G1. rewrite E2 in G2. cbn [got] in G1, G2.
      rewrite !length_app, !dec_length, length_skipn, length_app. apply (f_equal (@length Z)) in Er, G1, G2. rewrite length_skipn in Er. rewrite !length_app in G1, G2. pose proof (length_app (e_r e) y). lia. }
    assert (Ea : s_all h ++ z' = arrived e ++ dec z).
    { rewrite <- Ez, Ar, <- dec_app, <- app_assoc, <- Ew. symmetry. apply dec_enc. }
    apply (f_equal (firstn (length (s_all h)))) in Ea. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, Ls, firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in Ea. exact Ea.
  Qed.

  (** ** The transfer (IV288) *)
  Theorem ngx_two_safe c d k us : k_proxy d = false -> ReqPersists false q1 -> Client c k (arrived e) -> TextsOf us (c_sent k) -> xs us = c_out k ++ c_left k ->
    exists h, TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h /\ JRun c d jfresh (k, h) /\ conn_obs k h = ngx_obs us e /\ ~ ChainSmuggling (ngx_obs us e) 0.
  Proof.
    intros Px P Ck F E. destruct (ngx_two_taken IR IRm BR BRm BRi _ _ _ _ _ _ CS q1 q2 later O1 O2 Sh d Px e x T R G P) as (h & Rn & Tk).
    pose proof (arrived_same d h Tk) as Ar. rewrite <- Ar in Ck. pose proof (joint c d k h Ck Rn ltac:(rewrite (proj2 (proj2 (tt_quiet _ _ _ _ _ _ _ _ _ _ _ _ Tk))); discriminate)) as J.
    assert (Eo : conn_obs k h = ngx_obs us e).
    { unfold conn_obs, ngx_obs. rewrite (writers_same k us F E), (tt_log _ _ _ _ _ _ _ _ _ _ _ _ Tk). destruct Ck as (_ & _ & (b & B) & _).
      rewrite B, (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk), <- !app_assoc, readers_same. reflexivity. }
    exists h. split; [exact Tk|]. split; [exact J|]. split; [exact Eo|]. rewrite <- Eo. exact (hs_conn_no _ _ _ _ J).
  Qed.

  (** IV-F87: the observation has a writer for each text that the client has
      begun.  The two that nginx accepted are written out, not only begun:
      their octets lie in [c_out k]; and HS's observation with the
      written-out requests alone is safe too. *)
  Theorem accepted_written c d k h : TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h -> JRun c d jfresh (k, h) ->
    Written k 0 /\ Written k 1 /\ (exists b, c_out k = ser q1 ++ ser q2 ++ b) /\ ~ ChainSmuggling (conn_obs_out k h) 0.
  Proof.
    intros Tk J. pose proof (tt_log _ _ _ _ _ _ _ _ _ _ _ _ Tk) as L.
    split; [apply (conn_read_written _ _ _ _ _ J); exists q1; rewrite L; reflexivity|].
    split; [apply (conn_read_written _ _ _ _ _ J); exists q2; rewrite L; reflexivity|].
    split; [|exact (hs_conn_out_no _ _ _ _ J)]. destruct (conn_ends _ _ _ _ J) as (_ & _ & (b & B) & _).
    exists (s_in h ++ b). rewrite B, (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk), <- !app_assoc. reflexivity.
  Qed.

  (** Nothing behind the second request: the client need not be assumed. *)
  Lemma drained_arrived : Drained e -> ReqPersists false q1 -> arrived e = ser q1 ++ ser q2.
  Proof.
    intros D P. set (d := mkScfg false true no_limits Should (fun _ => True)).
    destruct (ngx_two_taken IR IRm BR BRm BRi _ _ _ _ _ _ CS q1 q2 later O1 O2 Sh d eq_refl e x T R G P) as (h & _ & Tk).
    rewrite <- (arrived_same d h Tk), (tt_all _ _ _ _ _ _ _ _ _ _ _ _ Tk). destruct ends as (_ & _ & _ & W2 & p2 & o2 & _ & E2 & _).
    rewrite (tt_rest2 _ _ _ _ _ _ _ _ _ _ _ _ Tk _ _ _ E2), (D _ _ _ E2), skipn_all, app_nil_r. reflexivity.
  Qed.
  Theorem ngx_two_safe_drained c d : c_persist c = true -> k_proxy d = false -> ReqPersists false q1 -> Drained e ->
    exists h, TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h /\ s_in h = [] /\ JRun c d jfresh (client_two q1 q2, h) /\
      conn_obs (client_two q1 q2) h = ngx_obs [ser q1; ser q2] e /\ ~ ChainSmuggling (ngx_obs [ser q1; ser q2] e) 0.
  Proof.
    intros Cp Px P D. pose proof (drained_arrived D P) as Ar.
    destruct (ngx_two_safe c d (client_two q1 q2) [ser q1; ser q2] Px P) as (h & Tk & J & Eo & N).
    - split; [exact (client_two_run c q1 q2 Cp O1 O2 P)|]. split; [reflexivity|]. split; [|discriminate]. rewrite Ar. exists []. symmetry. apply app_nil_r.
    - repeat constructor; eexists; [exact (ser_octets q1 O1)|exact (ser_octets q2 O2)].
    - cbn. rewrite !app_nil_r. reflexivity.
    - exists h. split; [exact Tk|]. split; [|auto]. destruct ends as (_ & _ & _ & W2 & p2 & o2 & _ & E2 & _).
      rewrite (tt_rest2 _ _ _ _ _ _ _ _ _ _ _ _ Tk _ _ _ E2), (D _ _ _ E2), skipn_all. reflexivity.
  Qed.

  Lemma taken_drained d h : TwoTaken Q.conf_default V Call Disp PCall KR d q1 q2 later e h -> s_in h = [] -> Drained e.
  Proof.
    intros Tk N W p o E. destruct ends as (_ & _ & _ & W2 & p2 & o2 & _ & E2 & _ & _ & _ & L2 & _). rewrite E2 in E. injection E as <- <- _.
    rewrite (tt_rest2 _ _ _ _ _ _ _ _ _ _ _ _ Tk _ _ _ E2) in N. apply (f_equal (@length _)) in N. rewrite dec_length, length_skipn in N. cbn [length] in N. lia.
  Qed.

  (** ** Without HF

      IV-F88: the division into [ser q1], [ser q2] is given, not found, and
      nothing is asked of [us], nor of a client.  It is not a statement about
      another writer's division of the same octets. *)
  Theorem ngx_two_safe_direct us : ~ ChainSmuggling (ngx_obs (ser q1 :: ser q2 :: us) e) 0.
  Proof. exact (text_safe_direct IR IRm BR BRm BRi on V Call Disp PCall KR CS (ser q1) (ser q2) q1 q2 _ _ later (ser_octets q1 O1) (ser_octets q2 O2) Sh e x T R G us). Qed.
End Main.
