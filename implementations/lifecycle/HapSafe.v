(** * IV339-IV348: HS's request boundary on a HAProxy connection, any number of requests

    [HSJoint.hs_conn_no] is about a run of HF's client and server together.
    [HapServer] gives the server's run for a given HAProxy connection,
    [ConnSafe] what is asked of the client.

    - [exec], [Log] (IV339): one connection written down: for each request
      the state in which its stream began, its steps, the state in which it
      was detached, and the octets that came in between.  [log_conn],
      [conn_log]: it is [HapMany.Conn] with nothing added; [ExecM] is the
      same for [HapServer.ConnM];
    - [hap_reads], [hap_obs] (IV340, IV341): what HAProxy did, as an SD 1.0
      hop.  A reader is a request that HAProxy completed.  It begins at the
      octets received so far less those in the buffer when the stream began,
      and ends at the octets received less those left when it was complete.
      Neither HTTP, nor the client's requests, nor HF is mentioned;
      [HapSafeWit.obs_can_fail] has such a hop that is smuggling;
    - [reads_at] (IV342-IV344): these are the places of the client's texts;
    - [hap_safe] (IV343-IV346): with a client of HF that wrote what arrived,
      the two are one run of the connection, whose hop is [hap_obs]: no
      chain smuggling, and every request that HAProxy completed is written
      out;
    - [hap_safe_texts] (IV337, IV338): the client need not be assumed if
      nothing is left in the buffer, nor if what is left begins more
      requests and the last one completed did not say "close".
      [no_client]: if it did, there is none;
    - [hap_safe_direct] (IV347, IV348): for the given division of the octets
      the same from [Conn] and [HeadReads] alone: without the mode
      ([ConnM], IV-O300-2), without [HeadFlags], without HF or a client.

    Request direction, one connection, SD 1.0, the domain of
    [HapServer.hap_conform].  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require Import HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HSJoint.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream.
From IVHF Require Import HapHF HapHFConn.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS ConnHS HapMany HapServer.
Import ListNotations.

(** ** The execution (IV339) *)
Section EXEC.
Variables (K : Type) (C : istages K) (rk : N -> option K) (kf : K -> N) (cap2 : nat).

(** A request that was kept behind: its steps, the state in which its stream
    was detached, the writes of the mode, what came before the next stream,
    and the state in which that one began. *)
Record item := Item { i_steps : list (dev K); i_end : dst K; i_modes : list mstep; i_idle : octs; i_next : dst K }.
Record exec := Exec { x_start : dst K; x_kept : list item; x_steps : list (dev K); x_end : dloc * dst K }.

(** [M]: what is known of the modes. *)
Definition evidence := nat -> dst K -> list (dev K) -> dst K -> h1c -> list mstep -> Prop.
Inductive Log (M : evidence) (cap : nat) (x : dst K) : list item -> list (dev K) -> dloc * dst K -> Prop :=
| LLast tr y : DStar K C rk cap (LOut, x) tr y -> Log M cap x [] tr y
| LKept tr w m c d e c' w' g tr2 y : DStar K C rk cap (LOut, x) tr (LOut, w) -> M cap x tr w c m -> At K kf c w -> Next cap c d e c' -> At K kf c' w' ->
    length (d_buf K w ++ d) <= cap2 -> Log M cap2 w' g tr2 y -> Log M cap x (Item tr w m d w' :: g) tr2 y.

Definition nothing : evidence := fun _ _ _ _ _ _ => True.
Definition modes : evidence := fun cap x tr w c m => Stream K C rk cap (LOut, x) tr (LOut, w) m /\ exists s, c_h1s c = Some s /\ s_kal s = is_kal (mode m).
Definition Exe (cap : nat) (e : exec) : Prop := Log nothing cap (x_start e) (x_kept e) (x_steps e) (x_end e).
Definition ExeM (cap : nat) (e : exec) : Prop := Log modes cap (x_start e) (x_kept e) (x_steps e) (x_end e).

Definition later_got (g : list item) (tr : list (dev K)) : octs := flat_map (fun i => d_recvd K (i_steps i) ++ i_idle i) g ++ d_recvd K tr.
(** All that arrived, and what was left when the last request was complete. *)
Definition arrived (e : exec) : octs := d_buf K (x_start e) ++ later_got (x_kept e) (x_steps e).

Lemma log_weak M cap x g tr y : Log M cap x g tr y -> Log nothing cap x g tr y.
Proof. induction 1; [constructor; assumption|econstructor; eauto; exact I]. Qed.
Lemma exem_exe cap e : ExeM cap e -> Exe cap e.
Proof. apply log_weak. Qed.
Lemma got_kept i g tr : later_got (i :: g) tr = d_recvd K (i_steps i) ++ i_idle i ++ later_got g tr.
Proof. unfold later_got. cbn [flat_map]. rewrite <- !app_assoc. reflexivity. Qed.

Theorem log_conn M cap x g tr y : Log M cap x g tr y -> Conn K C rk kf cap2 cap (LOut, x) (map i_end g) (later_got g tr) y.
Proof. induction 1; [constructor; assumption|]. rewrite got_kept. cbn [map i_end i_steps i_idle]. econstructor; eassumption. Qed.
Theorem conn_log cap x l r y : Conn K C rk kf cap2 cap x l r y -> forall w0, x = (LOut, w0) -> exists g tr, Log nothing cap w0 g tr y /\ map i_end g = l /\ later_got g tr = r.
Proof.
  induction 1 as [cap x tr y S|cap x tr w c d e c' w' l r y S A N A' L _ IH]; intros w0 ->.
  - exists [], tr. split; [constructor; exact S|auto].
  - destruct (IH w' eq_refl) as (g & tr2 & Lg & El & Er). exists (Item tr w [] d w' :: g), tr2. split; [econstructor; eauto; exact I|].
    split; [cbn; rewrite El; reflexivity|]. rewrite got_kept, Er. reflexivity.
Qed.
Theorem log_connm cap x g tr y : Log modes cap x g tr y -> ConnM K C rk kf cap2 cap (LOut, x) (map (fun i => (i_end i, i_modes i)) g) (later_got g tr) y.
Proof.
  induction 1 as [|cap x tr w m c d e c' w' g tr2 y S (Sm & s & Es & Hk) A N A' L _ IH]; [constructor; assumption|]. rewrite got_kept. cbn [map i_end i_modes i_steps i_idle]. econstructor; eassumption.
Qed.
Theorem connm_log cap x l r y : ConnM K C rk kf cap2 cap x l r y -> forall w0, x = (LOut, w0) -> exists g tr, Log modes cap w0 g tr y /\ map (fun i => (i_end i, i_modes i)) g = l /\ later_got g tr = r.
Proof.
  induction 1 as [cap x tr y S|cap x tr w m c s d e c' w' l r y S A Es Hk N A' L _ IH]; intros w0 ->.
  - exists [], tr. split; [constructor; exact S|auto].
  - destruct (IH w' eq_refl) as (g & tr2 & Lg & El & Er). exists (Item tr w m d w' :: g), tr2.
    split; [refine (LKept _ _ _ _ _ _ _ _ _ _ _ _ _ _ (stream_star _ _ _ _ _ _ _ _ S) _ A N A' L Lg); split; [exact S|exists s; auto]|].
    split; [cbn; rewrite El; reflexivity|]. rewrite got_kept, Er. reflexivity.
Qed.

(** ** The observation (IV340, IV341)

    [n]: the octets received when the stream began in the state [x]; [n']:
    those received when it ended; [z]: what was left then. *)
Definition read_span (n : nat) (x : dst K) (n' : nat) (z : octs) : rmsg nat :=
  let a := n - length (d_buf K x) in RM a (iv a (n' - length z)).
Fixpoint hap_reads (n : nat) (x : dst K) (g : list item) (tr : list (dev K)) (y : dloc * dst K) : list (rmsg nat) :=
  match g with
  | [] => match d_stat K (snd y) with DBlk => [read_span n x (n + length (d_recvd K tr)) (left K y)] | _ => [] end
  | i :: g => let n' := n + length (d_recvd K (i_steps i)) in read_span n x n' (d_buf K (i_end i)) :: hap_reads (n' + length (i_idle i)) (i_next i) g tr y
  end.
Definition readers (e : exec) : list (rmsg nat) := hap_reads (length (d_buf K (x_start e))) (x_start e) (x_kept e) (x_steps e) (x_end e).
(** [us]: the texts that the client wrote one after another. *)
Definition hap_obs (us : list bytes) (e : exec) : nat -> hop nat := fun _ => Hop (writers 0 0 us) (readers e).
End EXEC.
Arguments x_end {K}. Arguments x_kept {K}. Arguments x_start {K}. Arguments x_steps {K}. Arguments i_end {K}. Arguments i_modes {K}.

(** ** The places (IV342 to IV344) *)
Section PLACES.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).

Lemma cut_last cap B e tr o w q z y : (Z.of_nat cap <= 2147483647)%Z -> Plain q -> length B <= cap -> DStar K Q (no_undo K) cap (LOut, begin K Q e B) tr (o, w) -> d_stat K w = DBlk ->
  (B ++ d_recvd K tr) ++ z = ser q ++ y -> B ++ d_recvd K tr = ser q ++ left K (o, w) /\ y = left K (o, w) ++ z.
Proof.
  intros Hc (O & Nc & NT) LB S G E. destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). rewrite <- V in E |- *. exact (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc O Nc NT R G E).
Qed.
Lemma cut_kept cap B e tr w c d e' c' w' q z y : (Z.of_nat cap <= 2147483647)%Z -> Plain q -> length B <= cap -> DStar K Q (no_undo K) cap (LOut, begin K Q e B) tr (LOut, w) ->
  At K kf c w -> Next cap c d e' c' -> At K kf c' w' -> (B ++ d_recvd K tr) ++ z = ser q ++ y ->
  B ++ d_recvd K tr = ser q ++ d_buf K w /\ y = d_buf K w ++ z /\ w' = begin K Q e' (d_buf K w ++ d).
Proof.
  intros Hc (O & Nc & NT) LB S A N A' E. assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
  destruct (next_start K Q kf IO' cap c w d e' c' w' A N A') as (D & G & _ & _ & Ew).
  destruct (begin_run K Q (no_undo K) _ _ _ _ _ LB S) as (tr' & R & V). destruct (done_blocks _ _ _ _ _ _ _ R D G) as (tr1 & w1 & R1 & V1 & G1 & B1 & _).
  assert (Vr : d_recvd K tr1 = d_recvd K tr) by congruence. rewrite <- Vr in E |- *. rewrite <- B1.
  destruct (hap_whole _ _ _ _ _ _ _ _ _ _ _ _ OK QOK HR Hc O Nc NT R1 G1 E) as (E1 & E2). split; [exact E1|]. split; [exact E2|]. rewrite B1. exact Ew.
Qed.
Lemma begin_buf e B : d_buf K (begin K Q e B) = B.
Proof. destruct e; reflexivity. Qed.

Lemma reads_log M cap2 (Hc2 : (Z.of_nat cap2 <= 2147483647)%Z) cap x g tr y : Log K Q (no_undo K) kf cap2 M cap x g tr y -> (Z.of_nat cap <= 2147483647)%Z ->
  forall e B n qs v z, x = begin K Q e B -> length B <= cap -> length B <= n -> d_stat K (snd y) = DBlk -> length qs = S (length g) -> Forall Plain qs ->
  (B ++ later_got K g tr) ++ z = xs (map ser qs) ++ v -> hap_reads K n x g tr y = cuts (n - length B) (map ser qs) /\ B ++ later_got K g tr = xs (map ser qs) ++ left K y.
Proof.
  intros Lg. induction Lg as [cap x tr y S|cap x tr w m c d e' c' w' g tr2 y S _ A N A' Lc _ IH]; intros Hc e B n qs v z -> LB Ln G Lq Pq E;
    (destruct qs as [|q qs]; [discriminate Lq|]); injection Lq as Lq; inversion_clear Pq as [|? ? Pl Pq']; cbn [map] in E; rewrite xs_cons, <- (app_assoc (ser q)) in E; cbn [hap_reads map cuts]; unfold read_span; rewrite begin_buf.
  - destruct qs; [|discriminate Lq]. unfold later_got in *. cbn [flat_map app map] in *. change (xs []) with (@nil byte) in *. cbn [app cuts] in *. destruct y as [o w]. cbn [snd] in *.
    destruct (cut_last _ _ _ _ _ _ _ _ _ Hc Pl LB S G E) as (E1 & _). rewrite G. split; [|rewrite xs_cons, app_nil_r; exact E1].
    apply (f_equal (@length _)) in E1. rewrite !length_app in E1. cbn zeta.
    replace (n + length (d_recvd K tr) - length (left K (o, w))) with (n - length B + length (ser q)) by lia. reflexivity.
  - rewrite got_kept in E |- *. cbn [i_steps i_idle i_end i_next] in *.
    assert (E' : (B ++ d_recvd K tr) ++ ((d ++ later_got K g tr2) ++ z) = ser q ++ xs (map ser qs) ++ v) by (rewrite <- E, <- !app_assoc; reflexivity).
    destruct (cut_kept _ _ _ _ _ _ _ _ _ _ _ _ _ Hc Pl LB S A N A' E') as (E1 & E2 & Ew).
    pose proof (f_equal (@length _) E1) as Ll. rewrite !length_app in Ll.
    destruct (IH Hc2 e' (d_buf K w ++ d) (n + length (d_recvd K tr) + length d) qs v z Ew Lc ltac:(rewrite length_app; lia) G Lq Pq' ltac:(rewrite E2, <- !app_assoc; reflexivity)) as (I1 & I2).
    split.
    + rewrite I1. cbn zeta. rewrite length_app. replace (n + length (d_recvd K tr) - length (d_buf K w)) with (n - length B + length (ser q)) by lia.
      replace (n + length (d_recvd K tr) + length d - (length (d_buf K w) + length d)) with (n - length B + length (ser q)) by lia. reflexivity.
    + rewrite xs_cons, (app_assoc B), E1, <- !app_assoc. f_equal. rewrite <- I2, <- app_assoc. reflexivity.
Qed.

Variables (cap cap2 : nat) (qs : list request) (B : octs) (e : exec K).
Hypotheses (Hc : (Z.of_nat cap <= 2147483647)%Z) (Hc2 : (Z.of_nat cap2 <= 2147483647)%Z) (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))).
Hypotheses (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : d_stat K (snd (x_end e)) = DBlk).
(** What the client wrote begins with [qs]. *)
Definition Wrote (us : list bytes) : Prop := exists z, xs (map ser qs ++ us) = arrived K e ++ z.

Theorem reads_at us : Exe K Q (no_undo K) kf cap2 cap e -> Wrote us -> readers K e = cuts 0 (map ser qs) /\ arrived K e = xs (map ser qs) ++ left K (x_end e).
Proof.
  intros X (z & Ez). rewrite xs_app in Ez. unfold readers, arrived in *. rewrite St, begin_buf in *. replace 0 with (length B - length B) by lia.
  refine (reads_log _ cap2 Hc2 cap _ _ _ _ _ Hc false B (length B) qs (xs us) z eq_refl LB (le_n _) G Lq Pq (eq_sym Ez)). unfold Exe in X. rewrite St in X. exact X.
Qed.

(** ** Without HF (IV347, IV348) *)
Theorem hap_safe_direct us : Exe K Q (no_undo K) kf cap2 cap e -> Wrote us -> ~ ChainSmuggling (hap_obs K (map ser qs ++ us) e) 0.
Proof.
  intros X W. unfold hap_obs. rewrite (proj1 (reads_at us X W)). apply places_safe. rewrite Forall_map. rewrite Forall_forall in *. intros q Hq. exact (ser_not_nil q (proj1 (Pq q Hq))).
Qed.

(** ** With HF's client and server (IV343 to IV346) *)
Hypothesis HF : HeadFlags (whole0 K C).
Hypothesis X : ExeM K Q (no_undo K) kf cap2 cap e.
Local Abbreviation kept := (map i_end (x_kept e)).

Lemma plain_ok : Forall (fun q => ser_ok q = true) qs.
Proof. rewrite Forall_forall in *. intros q Hq. exact (proj1 (Pq q Hq)). Qed.
Lemma as_connm : ConnM K Q (no_undo K) kf cap2 cap (LOut, begin K Q false B) (map (fun i => (i_end i, i_modes i)) (x_kept e)) (later_got K (x_kept e) (x_steps e)) (fst (x_end e), snd (x_end e)).
Proof. rewrite <- surjective_pairing, <- St. apply log_connm. exact X. Qed.
Lemma got_B : arrived K e = B ++ later_got K (x_kept e) (x_steps e).
Proof. unfold arrived. rewrite St, begin_buf. reflexivity. Qed.
Lemma kept_goes us : Wrote us -> Forall Goes (firstn (length (x_kept e)) qs).
Proof.
  intros (z & Ez). rewrite got_B in Ez.
  pose proof (kept_reqs_persist K Kok Kq C kf OK QOK IO HR HF cap cap2 qs us B _ _ _ _ Hc Hc2 Pq ltac:(rewrite length_map; exact Lq) LB as_connm G (ex_intro _ z Ez) false) as P.
  rewrite length_map in P. eapply Forall_impl; [|exact P]. intros q. apply persists_goes.
Qed.

Definition Safe (c : ccfg) (d : scfg) (k : cconn) (us : list bytes) (h : sconn) : Prop :=
  Follows K d qs kept (arrived K e) (x_end e) h /\ JRun c d jfresh (k, h) /\ conn_obs k h = hap_obs K us e /\ ~ ChainSmuggling (hap_obs K us e) 0 /\
  (forall i, i < length qs -> Written k i) /\ (exists b, c_out k = xs (map ser qs) ++ b) /\ ~ ChainSmuggling (conn_obs_out k h) 0.

Theorem hap_safe c d k us more : Wrote more -> Client c k (arrived K e) -> (d_eos K (snd (x_end e)) = true -> Ended k (arrived K e)) ->
  TextsOf us (c_sent k) -> xs us = c_out k ++ c_left k -> exists h, SRun d sfresh h /\ Safe c d k us h.
Proof.
  intros W Ck Fk F E. pose proof W as (z & Ez). rewrite got_B in Ez.
  destruct (hap_server K Kok Kq C kf OK QOK IO HR HF cap cap2 qs more B _ _ _ _ Hc Hc2 Pq ltac:(rewrite length_map; exact Lq) LB as_connm G (ex_intro _ z Ez) d) as (h & Rn & Fo).
  rewrite <- got_B, <- surjective_pairing, map_map in Fo. exists h. split; [exact Rn|].
  destruct (reads_at more (exem_exe _ _ _ _ _ _ _ X) W) as (Er & Ea). pose proof (fo_all _ _ _ _ _ _ _ Fo) as Al.
  assert (J : JRun c d jfresh (k, h)).
  { apply joint; [rewrite Al; exact Ck|exact Rn|]. rewrite Al, (fo_end _ _ _ _ _ _ _ Fo). intros Ef. apply Fk. destruct (d_eos K (snd (x_end e))); [reflexivity|discriminate Ef]. }
  destruct Ck as (_ & _ & (b & Eb) & _).
  assert (Eo : conn_obs k h = hap_obs K us e).
  { unfold hap_obs. rewrite Er. apply (obs_same k h us (map ser qs) qs (left K (x_end e) ++ b ++ c_left k) F E (fo_log _ _ _ _ _ _ _ Fo) (sers_texts qs plain_ok)).
    rewrite Eb, Ea, <- !app_assoc. reflexivity. }
  split; [exact Fo|]. split; [exact J|]. split; [exact Eo|]. split; [rewrite <- Eo; exact (hs_conn_no _ _ _ _ J)|]. split; [|split; [|exact (hs_conn_out_no _ _ _ _ J)]].
  - intros i Li. apply (conn_read_written _ _ _ _ _ J). destruct (nth_error qs i) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia].
    exists q. rewrite (fo_log _ _ _ _ _ _ _ Fo), nth_error_map, Eq. reflexivity.
  - exists (left K (x_end e) ++ b). rewrite Eb, Ea, <- app_assoc. reflexivity.
Qed.

(** IV337, IV338.  [qs2]: what the client wrote behind [qs].  The client is
    built: if octets are left in the buffer, the last request completed must
    not have said "close", nor those behind it but for the last. *)
Theorem hap_safe_texts c d qs2 : c_persist c = true -> Forall (fun q => ser_ok q = true) qs2 -> Wrote (map ser qs2) ->
  (left K (x_end e) <> [] -> Forall Goes (removelast (skipn (length (x_kept e)) qs ++ qs2))) ->
  exists k n h, length qs <= n /\ c_out k = arrived K e /\ c_sent k = firstn n (qs ++ qs2) /\ SRun d sfresh h /\ Safe c d k (map ser (firstn n (qs ++ qs2))) h.
Proof.
  intros Cp O2 W Gl. destruct (reads_at _ (exem_exe _ _ _ _ _ _ _ X) W) as (_ & Ea). pose proof (kept_goes _ W) as Gk. pose proof plain_ok as O.
  assert (Sk : skipn (length (x_kept e)) qs <> []) by (intros Z; apply (f_equal (@length _)) in Z; rewrite length_skipn in Z; cbn in Z; lia).
  assert (Y : exists l z, Forall (fun q => ser_ok q = true) (qs ++ l) /\ Forall Goes (removelast (qs ++ l)) /\ xs (map ser (qs ++ l)) = arrived K e ++ z /\ (forall n, exists m, firstn n (qs ++ l) = firstn m (qs ++ qs2))).
  { destruct (left K (x_end e)) as [|a y] eqn:El.
    - exists [], []. rewrite !app_nil_r in *. split; [exact O|]. split; [|split; [symmetry; exact Ea|]].
      + rewrite removelast_firstn_len, Lq. exact Gk.
      + intros n. exists (min n (length qs)). rewrite firstn_app. replace (min n (length qs) - length qs) with 0 by lia. rewrite firstn_O, app_nil_r, <- firstn_firstn, firstn_all. reflexivity.
    - destruct W as (z & Ez). exists qs2, z. split; [apply Forall_app; auto|]. split; [|split; [rewrite map_app; exact Ez|intros n; exists n; reflexivity]].
      specialize (Gl ltac:(discriminate)). rewrite <- (firstn_skipn (length (x_kept e)) qs), <- app_assoc, removelast_app by (intros Z; apply app_eq_nil in Z as [Z _]; exact (Sk Z)). apply Forall_app. auto. }
  destruct Y as (l & z & Ol & Gg & Ez & Fn).
  assert (Na : arrived K e <> []).
  { rewrite Ea. intros Z. apply app_eq_nil in Z as [Z _]. destruct qs as [|q qs']; [discriminate Lq|]. cbn [map] in Z. rewrite xs_cons in Z. apply app_eq_nil in Z as [Z _].
    inversion O as [|? ? Oq _]; subst. exact (ser_not_nil q Oq Z). }
  destruct (client_covers c (qs ++ l) (arrived K e) z (d_eos K (snd (x_end e))) Cp Ol Gg Na Ez) as (k & n & Ck & Eo & En & Es & Et).
  destruct (Fn n) as (m & Em). rewrite Em in Es, Et.
  assert (Om : Forall (fun q => ser_ok q = true) (firstn m (qs ++ qs2))) by (rewrite <- Em; rewrite Forall_forall in *; intros q Hq; apply Ol; rewrite <- (firstn_skipn n (qs ++ l)); apply in_or_app; auto).
  destruct (hap_safe c d k (map ser (firstn m (qs ++ qs2))) (map ser qs2) W Ck En) as (h & Rn & S); [rewrite Es; exact (sers_texts _ Om)|exact Et|].
  exists k, m, h. split; [|auto].
  destruct S as (_ & _ & _ & _ & Wr & _). destruct (Wr (length (x_kept e)) ltac:(lia)) as (L & _). rewrite Es, length_firstn in L. lia.
Qed.

(** If the last request completed said "close", nothing covers what is left. *)
Theorem no_client c k q more : Wrote more -> nth_error qs (length (x_kept e)) = Some q -> says_close (req_fields q) = true -> left K (x_end e) <> [] -> ~ Client c k (arrived K e).
Proof.
  intros W Nq Cl Nl Ck. destruct (reads_at _ (exem_exe _ _ _ _ _ _ _ X) W) as (_ & Ea). destruct (nth_error_split _ _ Nq) as (a & b & Eq & La).
  assert (b = []) as -> by (apply (f_equal (@length _)) in Eq; rewrite length_app in Eq; cbn in Eq; destruct b; [reflexivity|cbn in Eq; lia]).
  rewrite Ea in Ck. destruct (left K (x_end e)) as [|y v]; [contradiction|]. pose proof plain_ok as O. rewrite Eq in O, Ck. exact (close_no_more c k a q y v O Cl Ck).
Qed.
End PLACES.
