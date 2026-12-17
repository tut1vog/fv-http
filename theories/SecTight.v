(** * W01, W03, W04: tightening the five security properties

    - W01 ([reach_two_unread], [h1_sp_two_unread]): what [CompTrace.Inv]
      does and does not say.  Its position clause holds only while the
      back end is open, and its prefix clause is about [s_tail], the
      bytes of an aborted write, not about [avail], the bytes delivered
      and not consumed.  A reachable state with two whole requests
      delivered and none read: [Inv] holds, [s_tail] is empty and
      [avail] holds both writes.
    - W04 ([with_close_exact], [mstream_at_close_prefix], [ngx_read_close],
      [ngx_full_close], [ngx_read_close_prefix], [ngx_reads_close_at],
      [chain_security_close]): the hop-1 boundary of the five properties
      on the reader nginx actually relays with, [ngx_close_mr lim early]
      (close flag [c || early m t]): [Full] over [W_ngx]/[N_ngx] with the
      end offsets, a prefix of [NgxFull.ngx_read] ends included, and the
      forwarded reads a prefix of it.
    - W03 ([identity_origin_gen], [ngx_chain_semantic_indep],
      [ngx_chain_identity_origin], [ngx_chain_origin_hops],
      [ngx_hop1_identity_origin], [ngx_chain_origin_mismatch],
      [ngx_chain_hop_origin_not_needed]): three independent origin
      records, [orgsF] (front end), [orgsM] (nginx), [orgsB] (back end).
      End to end, [Semantic] holds iff the back end's and the front
      end's records agree on the positions the back end accepted; the
      agreement of each hop ([orgsB] with [orgsM], [orgsM] with
      [orgsF]) is sufficient, and not necessary: nginx's record may
      disagree with the front end's (hop-1 [Identity] fails) while the
      end-to-end statement holds.  HTTP/1.1 carries no origin: agreement
      is a property of the records, which the wire does not supply. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy Security.
From FvHttp Require NgxReq.
Import ListNotations.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** W01 *)

Theorem reach_two_unread {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop)
    (mr : mreader Q' A) w1 w2 :
  faithful_tr wbytes view R P mr -> accept_stable mr -> P w1 -> P w2 ->
  exists s, Reach A W Q' wbytes P mr s /\ Inv A W Q Q' wbytes view R P s /\
    s_tail _ _ _ s = [] /\ s_bclosed _ _ _ s = false /\ s_got _ _ _ s = [] /\ s_pos _ _ _ s = 0 /\
    avail A W Q' wbytes s = wbytes w1 ++ wbytes w2.
Proof.
  intros Hf Hs H1 H2.
  set (s1 := St A W Q' ([] ++ [w1]) [] false 0 [] 0 false).
  set (s2 := St A W Q' (([] ++ [w1]) ++ [w2]) [] false 0 [] 0 false).
  set (d := length (wire A W Q' wbytes s2)).
  set (s3 := St A W Q' (([] ++ [w1]) ++ [w2]) [] false d [] 0 false).
  assert (R1 : Reach A W Q' wbytes P mr s1).
  { eapply CompTrace.RStep; [apply CompTrace.RInit|]. exact (SWrite A W Q' wbytes P mr (init A W Q') w1 H1 eq_refl). }
  assert (R2 : Reach A W Q' wbytes P mr s2).
  { eapply CompTrace.RStep; [exact R1|]. exact (SWrite A W Q' wbytes P mr s1 w2 H2 eq_refl). }
  assert (R3 : Reach A W Q' wbytes P mr s3).
  { eapply CompTrace.RStep; [exact R2|]. apply (SDeliver A W Q' wbytes P mr s2 d); cbn; lia. }
  exists s3. split; [exact R3|]. split; [exact (trace_safe A W Q Q' wbytes view R P mr Hf Hs s3 R3)|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  unfold avail, s3, d, wire, s2. cbn [s_dlv s_pos s_fwd s_tail]. rewrite Nat.sub_0_r. cbn [skipn].
  rewrite firstn_all. unfold carrier. cbn. rewrite !app_nil_r. reflexivity.
Qed.

(** On hop 2, RFC back end of profile [q], two writes nginx relays. *)
Corollary h1_sp_two_unread q :
  exists s, Reach byte qwrite request qw_bytes_sp qw_ok (spec_full_mr q) s /\
    Inv byte qwrite request request qw_bytes_sp qw_full req_sim qw_ok s /\
    s_tail _ _ _ s = [] /\ s_bclosed _ _ _ s = false /\ s_got _ _ _ s = [] /\ s_pos _ _ _ s = 0 /\
    avail byte qwrite request qw_bytes_sp s = qw_bytes_sp w_close ++ qw_bytes_sp w_next.
Proof.
  destruct ngx_relay_close_stops as [Hok _]. inversion Hok as [|? ? H1 Hr]; subst. inversion Hr as [|? ? H2 _]; subst.
  exact (reach_two_unread qw_bytes_sp qw_full req_sim qw_ok (spec_full_mr q) w_close w_next
           (spec_full_tr_sp q) (spec_full_stable q) H1 H2).
Qed.

(** ** W04 *)

Lemma with_close_exact {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop)
    (mr : mreader Q' A) pol :
  faithful_exact A W Q Q' wbytes view R P mr -> faithful_exact A W Q Q' wbytes view R P (with_close mr pol).
Proof.
  intros [Hn Hf]. split.
  - intros q r c E. unfold with_close in E. destruct (mr []) as [q0 r0 c0| |] eqn:E0; try discriminate E.
    exact (Hn q0 r0 c0 eq_refl).
  - intros w y q r c Hw E. unfold with_close in E.
    destruct (mr (wbytes w ++ y)) as [q0 r0 c0| |] eqn:E0; try discriminate E. injection E as <- <- <-.
    exact (Hf w y q0 r0 c0 Hw E0).
Qed.

Lemma mstream_at_close_prefix {A Q} (mr : mreader Q A) pol fuel : forall x off,
  is_prefix (mstream_at (with_close mr pol) fuel x off) (mstream_at mr fuel x off).
Proof.
  induction fuel as [|f IH]; intros x off; [exists 0; reflexivity|].
  cbn [mstream_at]. unfold with_close at 1.
  destruct (mr x) as [q r c| |]; try (exists 0; reflexivity).
  destruct c; cbn [orb].
  - exists 1. reflexivity.
  - destruct (pol q).
    + exists 1. reflexivity.
    + destruct (IH r (off + (length x - length r))) as [k Hk]. exists (S k). cbn [firstn]. rewrite Hk. reflexivity.
Qed.

Lemma is_prefix_imap {X Y} (f : nat -> X -> Y) n (a b : list X) : is_prefix a b -> is_prefix (imap n f a) (imap n f b).
Proof. intros [k ->]. exists k. symmetry. apply imap_firstn. Qed.

Lemma mstream_ext {Q A} (mr mr' : mreader Q A) : (forall x, mr x = mr' x) -> forall fuel x, mstream mr fuel x = mstream mr' fuel x.
Proof.
  intros E. induction fuel as [|f IH]; intros x; [reflexivity|]. cbn [mstream]. rewrite E.
  destruct (mr' x) as [q r c| |]; [destruct c; [|rewrite IH]|..]; reflexivity.
Qed.

Section Hop1.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Definition ngx_read_close (lim : nat) (early : bytes -> bytes -> bool) (fuel : nat) (ws : list qwrite)
      : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at (ngx_close_mr lim early) fuel (qstream ws) 0).

  Theorem ngx_full_close lim early fuel ws :
    Forall qw_ok ws -> Full _ _ _ _ _ _ W_ngx N_ngx (ngx_read_close lim early fuel ws) (h1_sent O conn orgs ws).
  Proof.
    intros Hws. unfold Full, ngx_read_close, h1_sent.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes qw_full R_ngx qw_ok _
                  (with_close_exact _ _ _ _ _ (fun rq => early (req_method rq) (req_target rq)) (ngx_full_exact lim)) ws Hws fuel 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [Hs He]. cbn in Hs, He |- *. split; [exact He|].
    apply ngx_meaning. exact Hs.
  Qed.

  (** The closing reader's logical requests, end offsets included, are a
      prefix of [ngx_full_mr]'s. *)
  Theorem ngx_read_close_prefix lim early fuel ws :
    is_prefix (ngx_read_close lim early fuel ws) (ngx_read O conn orgs lim fuel ws).
  Proof. apply is_prefix_imap, mstream_at_close_prefix. Qed.

  (** What nginx forwards is a prefix of what the closing reader takes. *)
  Theorem ngx_reads_close_at lim early hostv fuel ws :
    is_prefix (ngx_reads_close lim early hostv fuel (qstream ws))
              (map fst (mstream_at (ngx_close_mr lim early) fuel (qstream ws) 0)).
  Proof.
    rewrite mstream_at_fst. rewrite (mstream_ext _ (ngx_full_mr_close lim early) (ngx_close_mr_eq lim early)).
    apply ngx_reads_close_mr.
  Qed.

  Theorem chain_security_close mr Rb Nb lim early hostv buffering part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
    let r := chain_read O conn orgs mr fuel2 ws2 in
    let s := h1_sent O conn orgs ws in
    BoundaryI O (ngx_read_close lim early fuel ws) s r (h1_sent_sp O conn orgs ws2) /\
    RequestI O (W_e2e hostv) (N_chain Nb) r s /\
    OriginI O r s /\ OrderI O r s /\
    ConnI lim early hostv buffering part fuel ws.
  Proof.
    intros Hb HB Hws Hp ws2 r s.
    destruct (chain_security O conn orgs mr Rb Nb lim early hostv buffering part fuel fuel2 ws Hb HB Hws Hp)
      as ([_ B2] & Rq & Or & Od & Cn).
    split; [split; [|exact B2]|auto].
    destruct (proj1 (full_iff _ _ _ _ _ _ _ _ _ _) (ngx_full_close lim early fuel ws Hws)) as [B _]. exact B.
  Qed.
End Hop1.

(** ** W03 *)

Lemma identity_origin_gen {O X Y} conn (orgsB orgsF : nat -> O) (f : X -> request) (g : Y -> request)
    (eX : X -> nat) (eY : Y -> nat) (l1 : list X) (l2 : list Y) :
  Identity _ _ _ _ _ _ (imap 0 (fun i x => h1_lreq_of conn orgsB i (f x) (eX x)) l1)
                       (imap 0 (fun i y => h1_lreq_of conn orgsF i (g y) (eY y)) l2) ->
  forall i, i < length l1 -> orgsB i = orgsF i.
Proof.
  intros (k & _ & F) i Hi.
  destruct (nth_error l1 i) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia].
  assert (Ea' : nth_error (imap 0 (fun i x => h1_lreq_of conn orgsB i (f x) (eX x)) l1) i =
                Some (h1_lreq_of conn orgsB i (f a) (eX a))) by (rewrite nth_error_imap, Ea; reflexivity).
  destruct (Forall2_nth_l _ _ _ F i _ Ea') as (b & Eb & _ & Ho).
  apply nth_error_firstn_some in Eb. rewrite nth_error_imap in Eb.
  destruct (nth_error l2 i); [|discriminate]. cbn in Eb. injection Eb as <-. exact Ho.
Qed.

Lemma relabel_origin {O X} conn (orgsB orgsF : nat -> O) (f : X -> request) (eX : X -> nat) (l : list X) :
  (forall i, i < length l -> orgsB i = orgsF i) ->
  imap 0 (fun i x => h1_lreq_of conn orgsB i (f x) (eX x)) l = imap 0 (fun i x => h1_lreq_of conn orgsF i (f x) (eX x)) l.
Proof.
  intros Ag. apply imap_ext_lt. intros i x Hi. unfold h1_lreq_of. rewrite Ag by lia. reflexivity.
Qed.

Section Origins.
  Variable O : Type.
  Variables (conn : nat) (orgsF orgsM orgsB : nat -> O).

  (** End to end: the back end's record agreeing with the front end's on
      the accepted positions is sufficient ... *)
  Theorem ngx_chain_semantic_indep mr Rb Nb lim early hostv buffering part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    let r := chain_read O conn orgsB mr fuel2 (ngx_hop2 lim early hostv buffering part fuel ws) in
    (forall i, i < length r -> orgsB i = orgsF i) ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) r (h1_sent O conn orgsF ws).
  Proof.
    intros Hb HB Hws Hp r Ag. unfold r, chain_read in *. rewrite imap_length in Ag.
    rewrite (relabel_origin conn orgsB orgsF fst snd _ Ag).
    exact (ngx_chain_semantic O conn orgsF mr Rb Nb lim early hostv buffering part fuel fuel2 ws Hb HB Hws Hp).
  Qed.

  (** ... and necessary. *)
  Theorem ngx_chain_identity_origin mr fuel2 ws2 ws :
    Identity _ _ _ _ _ _ (chain_read O conn orgsB mr fuel2 ws2) (h1_sent O conn orgsF ws) ->
    forall i, i < length (chain_read O conn orgsB mr fuel2 ws2) -> orgsB i = orgsF i.
  Proof.
    intros I i Hi. unfold chain_read in Hi. rewrite imap_length in Hi.
    exact (identity_origin_gen conn orgsB orgsF fst (fun we => qw_full (fst we)) snd snd _ _ I i Hi).
  Qed.

  (** Per hop: nginx's record against the front end's on hop 1, the back
      end's against nginx's on hop 2.  Together sufficient. *)
  Corollary ngx_chain_origin_hops mr Rb Nb lim early hostv buffering part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    let r := chain_read O conn orgsB mr fuel2 (ngx_hop2 lim early hostv buffering part fuel ws) in
    (forall i, i < length r -> orgsB i = orgsM i) -> (forall i, i < length r -> orgsM i = orgsF i) ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) r (h1_sent O conn orgsF ws).
  Proof.
    intros Hb HB Hws Hp r A1 A2. apply (ngx_chain_semantic_indep mr Rb); auto.
    intros i Hi. rewrite (A1 i Hi). apply A2, Hi.
  Qed.

  Theorem ngx_hop1_identity_origin lim early fuel ws :
    Identity _ _ _ _ _ _ (ngx_read_close O conn orgsM lim early fuel ws) (h1_sent O conn orgsF ws) ->
    forall i, i < length (ngx_read_close O conn orgsM lim early fuel ws) -> orgsM i = orgsF i.
  Proof.
    intros I i Hi. unfold ngx_read_close in Hi. rewrite imap_length in Hi.
    exact (identity_origin_gen conn orgsM orgsF fst (fun we => qw_full (fst we)) snd snd _ _ I i Hi).
  Qed.
End Origins.

(** ** A live chain *)

Definition live_ws : list qwrite := [w_next].
Definition live_r {O} (orgs : nat -> O) : list (h1_lreq O) :=
  h1_read_sp O 0 orgs strict 2 (ngx_hop2 1000 never (b2 "b") true (fun d => [d]) 2 live_ws).

Lemma live_ok : Forall qw_ok live_ws.
Proof.
  destruct ngx_relay_close_stops as [Hok _]. inversion Hok as [|? ? _ Hr]; subst. exact Hr.
Qed.

Lemma live_len {O} (orgs : nat -> O) : length (live_r orgs) = 1.
Proof. unfold live_r, h1_read_sp. rewrite imap_length. vm_compute. reflexivity. Qed.

Lemma live_read_close_len {O} (orgs : nat -> O) : length (ngx_read_close O 0 orgs 1000 never 2 live_ws) = 1.
Proof. unfold ngx_read_close. rewrite imap_length. vm_compute. reflexivity. Qed.

(** Records that disagree on the one request break end-to-end [Identity]. *)
Theorem ngx_chain_origin_mismatch :
  ~ Identity _ _ _ _ _ _ (live_r (fun i => Nat.eqb i 0)) (h1_sent bool 0 (fun _ => false) live_ws).
Proof.
  intros I. unfold live_r, h1_read_sp in I.
  pose proof (ngx_chain_identity_origin bool 0 (fun _ => false) (fun i => Nat.eqb i 0) (spec_full_mr strict) 2 _ live_ws I 0) as H.
  assert (L : 0 < length (live_r (fun i => Nat.eqb i 0))) by (rewrite live_len; lia).
  unfold live_r, h1_read_sp in L. specialize (H L). discriminate H.
Qed.

(** nginx's record may disagree with the front end's: hop-1 [Identity]
    fails, the end-to-end statement holds. *)
Theorem ngx_chain_hop_origin_not_needed :
  ~ Identity _ _ _ _ _ _ (ngx_read_close bool 0 (fun _ => true) 1000 never 2 live_ws) (h1_sent bool 0 (fun _ => false) live_ws) /\
  Semantic _ _ _ _ _ _ (W_e2e (b2 "b")) (N_chain (fun _ => True)) (live_r (fun _ => false)) (h1_sent bool 0 (fun _ => false) live_ws).
Proof.
  split.
  - intros I. pose proof (ngx_hop1_identity_origin bool 0 (fun _ => false) (fun _ => true) 1000 never 2 live_ws I 0) as H.
    rewrite live_read_close_len in H. specialize (H ltac:(lia)). discriminate H.
  - exact (ngx_chain_semantic bool 0 (fun _ => false) (spec_full_mr strict) req_sim _ 1000 never (b2 "b") true (fun d => [d]) 2 2
             live_ws (spec_full_exact_sp strict) req_sim_back live_ok (fun b => app_nil_r b)).
Qed.
