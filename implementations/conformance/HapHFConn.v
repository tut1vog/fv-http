(** * IV314 to IV319: HAProxy's flags and HF's persistence of a request

    [HapMode.req_keeps] is what h1_set_cli_conn_mode asks of the flags of a
    request before HAProxy goes on reading.  HF asks [HFPersist.ReqPersists]
    (RFC 9112 §9.3).  Under the contract [HeadSpec.HeadFlags], and for a
    request that HAProxy completed and HF reads in the same octets:

    - [flags_persist]: HAProxy's condition is [Spec.persistent], but for a
      Transfer-Encoding in HTTP/1.0, where HAProxy closes (§6.1);
    - [kept_persists]: so where HAProxy goes on, the request persists for a
      recipient that is not a proxy;
    - [kept_proxy]: for one that is a proxy exactly from HTTP/1.1 on, and
      [old_client]: after an HTTP/1.0 request with "keep-alive" HAProxy's
      flags allow another request, which §9.3 leaves to servers that are
      not proxies.  It is about the flags: no connection that went on
      behind such a request is given.

    [CF]: stages with the reference's flags, for which every premise is a
    theorem; the label machine's are in another build
    ([h1/bridge/HeadInc.v]).  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun H1Ser HapReqLine HapHeaders HapChunked HapReq HapConn HapTrace PCHapStage HFPersist.
From HapFV Require HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapCandFns IVHapCand HeadSpec HapMode.
From IVHF Require Import HapHF HapHFWitness.
Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The flags against the fields that HF reads *)
Section FLAGS.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (cap : nat).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (HR : HeadReads (whole0 K C)) (HF : HeadFlags (whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.

Theorem flags_persist p w z r rest q y c : Completes K Kq C cap w r rest -> Req p (w ++ z) q y c -> req_method q <> m_connect ->
  req_keeps (r_flags r) = persistent (snd (req_version q)) (req_fields q) &&
    negb ((snd (req_version q) =? 0) && negb (is_nil_list (field_values s_transfer_encoding (req_fields q)))).
Proof.
  intros A R Nc. destruct (completes_head K Kok Kq C cap OK QOK _ _ _ A) as (c0 & wb & -> & (st & len & (x & Hh) & _) & Lc).
  assert (Bc : (Z.of_nat (length c0) <= 2147483647)%Z) by lia. rewrite <- app_assoc in R.
  rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh Bc R) in Nc.
  destruct (HF _ _ _ _ _ _ _ Hh Bc Nc) as (x1 & s & fs0 & E1 & E2 & F1 & F2 & F3).
  assert (Vo : vsn_ok (hl_v (r_line r)) = true) by (destruct (HR _ _ _ _ _ _ _ Hh Bc) as (_ & H); destruct (H Nc) as (? & ? & ? & ? & _ & _ & _ & _ & V & _); exact V).
  set (t := (wb ++ rest) ++ z) in *. apply (fun E => hap_reqline_app _ _ _ t E) in E1. apply (fun E => hap_headers_app _ _ _ _ _ _ t E) in E2. cbn [app] in E2.
  apply hap_reqline_refines in E1. destruct (hap_fields_back false _ _ ix0 [] s fs0 t E2) as (fsH & out & HX & Hi & _).
  inversion R as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hho Hco Hb0 Hcl]; subst.
  destruct (hap_rl_agree _ _ _ _ _ _ _ _ _ E1 Hhead) as (Erl & _ & _ & HFs). injection Erl as _ _ E3.
  destruct (hap_det _ _ _ _ _ HX None true _ _ HFs) as (o & Ho & -> & ->). injection Ho as <-. cbn [app req_version req_fields snd] in *.
  pose proof (hap_keep_rfc minor fsH s out Hi (xfields_vals false _ _ _ HX)) as Hk. pose proof (index_all_te false fsH ix0 s out Hi) as Ete. cbn [ix_te ix0 orb] in Ete.
  assert (V11 : ver11 (hl_v (r_line r)) = (1 <=? minor)) by (rewrite (vsn_ver11 _ Vo); unfold version_of in *; cbn [snd] in *; congruence).
  unfold req_keeps, VER_11, CONN_KAL, CONN_CLO. rewrite F1, F2, F3, <- Hk, <- Ete, V11. unfold hap_keep.
  destruct (ix_clo s), (ix_te s), (ix_kal s), minor; reflexivity.
Qed.

(** IV317 to IV319: what HAProxy goes on after, HF may go on after. *)
Theorem kept_persists p w z r rest q y c : Completes K Kq C cap w r rest -> Req p (w ++ z) q y c -> req_method q <> m_connect ->
  req_keeps (r_flags r) = true -> ReqPersists false q.
Proof.
  intros A R Nc E. rewrite (flags_persist _ _ _ _ _ _ _ _ A R Nc) in E. apply andb_true_iff in E as [E _]. apply persists_iff. auto.
Qed.
(** IV327: the role. *)
Theorem kept_proxy p w z r rest q y c : Completes K Kq C cap w r rest -> Req p (w ++ z) q y c -> req_method q <> m_connect ->
  req_keeps (r_flags r) = true -> (ReqPersists true q <-> 1 <= snd (req_version q)).
Proof.
  intros A R Nc E. pose proof (kept_persists _ _ _ _ _ _ _ _ A R Nc E) as P. unfold ReqPersists in *. rewrite persists_iff in *.
  destruct P as [P _]. split; [intros [_ [H|[H|H]]]; [exact H|discriminate H..]|auto].
Qed.
End FLAGS.

(** ** Stages with the reference's flags *)

(** The bits 4, 5 and 6 of a section. *)
Definition conn_bits (x : bytes) : N :=
  match hap_reqline x with
  | QDone (m, u, v) x1 => match hap_headers false ix0 x1 with
      | HDone s _ _ => ((if ver11 v then 16 else 0) + (if ix_clo s || ix_te s && negb (ver11 v) then 32 else 0) + (if ix_kal s then 64 else 0))%N
      | _ => 0%N end
  | _ => 0%N
  end.
Definition full_head (x : octs) (r : headret) : Prop :=
  match r with
  | HrDone n st fl len l hs => fl = N.lor (N.land fl 3) (conn_bits x) /\ cand_head x (HrDone n st (N.land fl 3) len l hs)
  | _ => cand_head x r
  end.
Definition CF : istages unit :=
  IStages unit (ISave unit 0 0 tt)
    (fun _ x r => match r with
       | InWait _ s y => cand_head x (HrWait 0 (length x)) /\ y = x /\ s = ISave unit 0 (length x) tt
       | InErr _ k n => cand_head x (HrErr k n)
       | InDone _ n st fl len l hs y => full_head x (HrDone n st fl len l hs) /\ y = x
       end)
    (fun _ x r y => full_head x r /\ y = x) cand_tlr (fun _ _ => True).

Lemma bits8 x : In (conn_bits x) [0; 16; 32; 48; 64; 80; 96; 112]%N.
Proof. unfold conn_bits. destruct (hap_reqline x) as [[[m u] v] x1| |]; try (left; reflexivity). destruct (hap_headers _ _ _) as [s fs z| |]; try (left; reflexivity). destruct (ver11 v), (ix_clo s), (ix_te s), (ix_kal s); cbn; tauto. Qed.
Lemma kinds k st fl len : cand_kind k st fl len -> In fl [0; 1; 2]%N.
Proof. destruct k; intros (_ & -> & _); vm_compute; tauto. Qed.
Lemma bits_own c x t k z : head_dec (c ++ x) = HdDone t k z -> length c = length (c ++ x) - length z -> forall y, conn_bits (c ++ y) = conn_bits (c ++ x).
Proof.
  intros H L y. unfold head_dec in H. destruct (hap_reqline (c ++ x)) as [[[m u] v] x1| |] eqn:E1; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs x2| |] eqn:E2; try discriminate.
  assert (Ez : z = x2).
  { revert H. destruct (uri_check _ _ _); [|discriminate]. destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|]. destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
    destruct (is_connect _); [intros H; injection H; auto|]. destruct (ix_te s); [intros H; injection H; auto|]. destruct (ix_clen s); intros H; injection H; auto. }
  subst z. destruct (reqline_own _ _ _ E1) as (c1 & _ & Ex & Y1). destruct (headers_own _ _ _ _ _ _ E2) as (c2 & _ & -> & Y2).
  assert (c = c1 ++ c2) as Ec.
  { rewrite app_assoc in Ex. assert (Lc : length c = length (c1 ++ c2)) by (rewrite L, Ex, length_app; lia).
    apply (f_equal (firstn (length c))) in Ex. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Ex. rewrite Lc, firstn_app, firstn_all, Nat.sub_diag, app_nil_r in Ex. exact Ex. }
  rewrite Ec. unfold conn_bits. rewrite <- !app_assoc, !Y1, !Y2. reflexivity.
Qed.

Lemma low_flag f0 x : In f0 [0; 1; 2]%N -> hflag F_CHNK (N.lor f0 (conn_bits x)) = hflag F_CHNK f0 /\ hflag F_CLEN (N.lor f0 (conn_bits x)) = hflag F_CLEN f0.
Proof. intros H. pose proof (bits8 x) as B. cbn [In] in H, B. intuition (subst; match goal with E : _ = conn_bits x |- _ => rewrite <- E end; vm_compute; auto). Qed.
Lemma cand_low x n st fl len l hs : cand_head x (HrDone n st fl len l hs) -> In fl [0; 1; 2]%N.
Proof. unfold cand_head. destruct (head_dec x) as [t k z| |]; [|contradiction..]. intros (_ & H & _). exact (kinds _ _ _ _ H). Qed.
Lemma cand_bits c x st fl len l hs : cand_head (c ++ x) (HrDone (length c) st fl len l hs) -> forall y, conn_bits (c ++ y) = conn_bits (c ++ x).
Proof. unfold cand_head. destruct (head_dec (c ++ x)) as [t k z| |] eqn:E; [|contradiction..]. intros (H & _). exact (bits_own _ _ _ _ _ E H). Qed.

Lemma cf_whole k : StagesOk (whole unit CF k).
Proof.
  destruct cand_ok as [A1 A2 A3 A4 A5]. constructor; cbn [whole st_head st_tlr CF is_parse is_tlr].
  - intros x n st fl len l hs (y & (_ & H) & _). exact (A1 _ _ _ _ _ _ _ H).
  - intros x n st fl len l hs (y & (E & H) & _). pose proof (low_flag _ x (cand_low _ _ _ _ _ _ _ H)) as (L1 & L2). apply A2 in H. rewrite <- E in L1, L2.
    unfold head_next in *. rewrite L1, L2. exact H.
  - intros c x y st fl len l hs r (z & (E & H) & _) (z' & H' & _). destruct r as [k' p|k' p|n st' fl' len' l' hs'].
    + discriminate (A3 _ _ _ _ _ _ _ _ _ H H').
    + discriminate (A3 _ _ _ _ _ _ _ _ _ H H').
    + destruct H' as (E' & H'). pose proof (A3 _ _ _ _ _ _ _ _ _ H H') as X. injection X as -> -> X -> -> ->. rewrite E', E, X, (cand_bits _ _ _ _ _ _ _ H y). reflexivity.
  - exact A4.
  - exact A5.
Qed.
Lemma cf_ok : IncOk unit top CF.
Proof.
  constructor; cbn; auto.
  - intros k _. apply cf_whole.
  - intros k x n st fl len l hs y _ [_ ->]. auto.
  - intros s x s' y _ (_ & -> & ->). auto.
  - intros s x n st fl len l hs y _ [H ->]. exists tt. split; [exact I|]. auto.
Qed.
Lemma cf_quiet : QuietOk unit top CF top.
Proof. constructor; cbn; auto; exact I. Qed.
Lemma cf_reads : HeadReads (whole0 unit CF).
Proof. intros c x st fl len l hs (y & (_ & H) & _). exact (cand_reads c x st _ len l hs H). Qed.
Lemma cf_flags : HeadFlags (whole0 unit CF).
Proof.
  intros c x st fl len l hs (y & (E & H) & _) Bc Nc. pose proof (cand_low _ _ _ _ _ _ _ H) as Lw. pose proof (cand_bits _ _ _ _ _ _ _ H []) as Eb. rewrite app_nil_r in Eb. rewrite <- Eb in E.
  destruct (cand_reads c x st _ len l hs H Bc) as (_ & Is). destruct (Is Nc) as (x1 & s & fs & addh & E1 & E2 & _). exists x1, s, fs. split; [exact E1|]. split; [exact E2|].
  unfold conn_bits in E. rewrite E1, E2 in E. rewrite E. unfold FlagsAre. cbn [In] in Lw.
  intuition (match goal with F : _ = N.land fl 3 |- _ => rewrite <- F end; destruct (ver11 (hl_v l)), (ix_clo s), (ix_te s), (ix_kal s); reflexivity).
Qed.

(** ** HTTP/1.0 with "keep-alive" (IV327) *)
Definition x_old : bytes := b "GET / HTTP/1.0" ++ crlf ++ b "Host: a" ++ crlf ++ b "Connection: keep-alive" ++ crlf ++ crlf.
Definition q_old : request := mkRequest (b "GET") (b "/") (1, 0) [(b "Host", b "a"); (b "Connection", b "keep-alive")] [] [].
(** The parser's flags let HAProxy go on, and so does §9.3 for a server; for
    a proxy it does not. *)
Theorem old_client : (exists n st len l hs fl, st_head (whole0 unit CF) x_old (HrDone n st fl len l hs) /\ n = length x_old /\ hl_v l = b "HTTP/1.0" /\ req_keeps fl = true) /\
  (exists m u v fs bd tr r, hap_req x_old = RAccept m u v fs bd tr r false) /\ ReqPersists false q_old /\ ~ ReqPersists true q_old.
Proof.
  split; [|split; [|split]].
  - exists (length x_old), MDone, 0%N, (HLine (b "GET") (b "/") (b "HTTP/1.0")), [(b "Host", b "a")], 64%N.
    split; [exists x_old; split; [vm_compute; repeat split; reflexivity|reflexivity]|]. repeat split.
  - vm_compute. do 7 eexists. reflexivity.
  - apply persists_iff. split; [vm_compute; reflexivity|auto].
  - intros H. discriminate (proxy_10_closes _ _ H).
Qed.
