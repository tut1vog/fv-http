(** * ES-VI-E2-A: the HTTP/2 to HTTP/1.1 instance (ES273, ES274, ES277–ES279)

    The streaming model of [ESStream] instantiated with [H2Msg]'s request
    validation and [H2Trans.serialize]:

    - a head is the request with empty body and trailers ([hd]); header
      validation [hv] is [H2Msg.project] with the guards that read only
      the header section; final validation [fin] adds the trailer guards
      and the content-length check.  [fin_accept]: validating the head and
      then finishing is exactly [H2Msg.accept] on the whole message;
      [accept_head]: every accepted message passed header validation.
    - [hdet_verbatim]: with the content-length copied verbatim and the
      trailers not merged into the header, [serialize] is head-determined,
      so the translation contracts hold ([verbatim_contract]).
    - [base_no_stream], [merge_no_stream]: with content-length computed
      from the data ([t_base], the translation ES250's instance uses), or
      with trailers merged into the header ([t_merge]), no partial
      translation meeting [PrefixC] can contain a body byte, or even reach
      the end of the header block, before the request is complete.
    - [es279]: a run in which the back-end write starts (head and one body
      byte written) before the request is complete, and which finishes
      with exactly the full-buffering bytes. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Downgrade H2Msg H2Trans ESStream.
Import ListNotations.
Import String.StringSyntax.
Open Scope string_scope.

Definition hd (q : h2req) : h2req := mkH2Req (q_method q) (q_scheme q) (q_authority q) (q_path q) (q_fields q) [] [].

Definition hguards (p : mprofile) (q : h2req) : bool :=
  field_checks p (q_fields q) && pseudo_checks (mp_pseudo p) q &&
  (negb (mp_host_check p) || host_agrees_n (q_scheme q) (q_authority q) (q_fields q)).

(** Header validation: the header section alone. *)
Definition hv (p : mprofile) (fs : list field) : option h2req :=
  match project fs [] [] with
  | Some q => if hguards p q then Some q else None
  | None => None
  end.

(** Final validation: the trailers and the content-length against the
    received body. *)
Definition hnorm (h : h2req) : bool := match q_body h, q_trailers h with [], [] => true | _, _ => false end.

Definition fin (p : mprofile) (h : h2req) (b : bytes) (tr : list field) : option h2req :=
  if negb (hnorm h) then None else if existsb (fun f => is_pseudo (fst f)) tr then None
  else if field_checks p tr && cl_consistent (q_fields h) [b]
       then Some (mkH2Req (q_method h) (q_scheme h) (q_authority h) (q_path h) (q_fields h) b tr) else None.

Lemma concat_one (b : bytes) : concat [b] = b.
Proof. cbn. apply app_nil_r. Qed.

(** ES273: head validation then final validation is [accept]. *)
Theorem fin_accept p fs h b tr : hv p fs = Some h -> fin p h b tr = accept p fs [b] tr.
Proof.
  unfold hv, fin, accept, project. destruct (split_pseudo false ps_empty fs) as [[ps rg]|]; [|discriminate].
  destruct (ps_method ps) as [m|]; [|discriminate]. destruct (ps_scheme ps) as [sc|]; [|discriminate].
  destruct (ps_path ps) as [pa|]; [|discriminate]. cbn [existsb]. destruct (path_present sc pa); [|discriminate].
  destruct (hguards p _) eqn:G; [|discriminate]. intros E. injection E as <-. cbn [q_method q_scheme q_authority q_path q_fields].
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [reflexivity|]. unfold guards, hguards in *.
  cbn [q_fields q_trailers q_scheme q_authority q_method q_path] in *. rewrite concat_one.
  unfold pseudo_checks in *. cbn [q_method q_scheme q_path q_authority] in *.
  apply andb_true_iff in G as (G & G3). apply andb_true_iff in G as (G1 & G2). rewrite G1, G2, G3.
  destruct (field_checks p tr), (cl_consistent rg [b]); reflexivity.
Qed.

Theorem accept_head p fs b tr q : accept p fs [b] tr = Some q -> hv p fs = Some (hd q) /\ fin p (hd q) b tr = Some q.
Proof.
  intros A. assert (Hv : hv p fs = Some (hd q)).
  { revert A. unfold hv, accept, project. destruct (existsb (fun f => is_pseudo (fst f)) tr); [discriminate|].
    destruct (split_pseudo false ps_empty fs) as [[ps rg]|]; [|discriminate].
    destruct (ps_method ps) as [m|]; [|discriminate]. destruct (ps_scheme ps) as [sc|]; [|discriminate].
    destruct (ps_path ps) as [pa|]; [|discriminate]. cbn [existsb]. destruct (path_present sc pa); [|discriminate].
    destruct (guards p _ [b]) eqn:G; [|discriminate]. intros E. injection E as <-.
    unfold guards, hguards, pseudo_checks in *. cbn [q_fields q_trailers q_scheme q_authority q_method q_path] in *.
    apply andb_true_iff in G as (G & G5). apply andb_true_iff in G as (G & G4). apply andb_true_iff in G as (G & G3).
    apply andb_true_iff in G as (G1 & G2). rewrite G1, G3, G5. reflexivity. }
  split; [exact Hv|]. rewrite (fin_accept p fs (hd q) b tr Hv). exact A.
Qed.

(** ** ES274: the translation, partial and full *)
Definition Tf (t : tprofile) (q : h2req) : bytes := serialize t q.
Definition hb (t : tprofile) (h : h2req) : bytes := serialize t (hd h).
Definition Tp (t : tprofile) (h : h2req) (b : bytes) : bytes := hb t h ++ b.

Lemma hd_hd q : hd (hd q) = hd q.
Proof. reflexivity. Qed.

(** ES277 (instance): content-length copied verbatim and trailers not
    merged: the translation is head-determined. *)
Theorem hdet_verbatim t : tp_body t = BfClVerbatim -> tp_trailers t <> TrMergeIfSafe ->
  HDet h2req h2req hd q_body (Tf t) (hb t).
Proof.
  intros Bv Tm q. unfold Tf, hb, serialize. rewrite Bv.
  destruct (tp_trailers t); [| |congruence]; unfold host_line, target, forwarded_fields;
    cbn [hd q_method q_scheme q_authority q_path q_fields q_body q_trailers];
    destruct (filter _ _); rewrite ?app_nil_r, <- ?app_assoc; reflexivity.
Qed.

Theorem verbatim_contract t : tp_body t = BfClVerbatim -> tp_trailers t <> TrMergeIfSafe ->
  Mono h2req (Tp t) /\ PrefixC h2req h2req hd q_body (Tf t) (Tp t) /\ CompleteC h2req h2req hd q_body (Tf t) (Tp t).
Proof.
  intros Bv Tm. apply (hdet_contract h2req h2req hd q_body (Tf t) (Tp t) (hb t) (hdet_verbatim t Bv Tm)).
  intros h b. reflexivity.
Qed.

Theorem fin_ok p : FinC h2req h2req (list field) hd q_body (fin p).
Proof.
  intros h b tr q. unfold fin, hnorm. destruct h as [m sc a pa fs [|x bb] [|y tt]]; cbn [negb q_body q_trailers]; try discriminate.
  destruct (existsb _ _); [discriminate|]. destruct (_ && _); [|discriminate].
  intros E. injection E as <-. split; reflexivity.
Qed.

(** ** Separation: content-length from the data, trailers merged *)
Fixpoint lcp (a b : bytes) : nat :=
  match a, b with
  | x :: a', y :: b' => if Byte.eqb x y then S (lcp a' b') else 0
  | _, _ => 0
  end.

Lemma prefix_lcp (o a b : bytes) : prefix o a -> prefix o b -> length o <= lcp a b.
Proof.
  revert a b. induction o as [|x o IH]; intros a b (c & ->) (d & ->); [cbn; lia|].
  cbn. change (Byte.eqb x x) with (byte_eqb x x). rewrite (proj2 (byte_eqb_eq x x) eq_refl). apply le_n_S. apply IH; [exists c|exists d]; reflexivity.
Qed.

Definition bs (s : String.string) : bytes := String.list_byte_of_string s.
Definition h0 : h2req := mkH2Req (bs "POST") (bs "https") None (bs "/a") [] [] [].
Definition qb (b : bytes) (tr : list field) : h2req := mkH2Req (bs "POST") (bs "https") None (bs "/a") [] b tr.

Ltac numify := repeat match goal with
  | L : _ <= ?x |- _ => lazymatch x with S _ => fail | O => fail | _ => let v := eval vm_compute in x in change x with v in L end
  | |- _ < ?x => lazymatch x with S _ => fail | O => fail | _ => let v := eval vm_compute in x in change x with v end
  end.

(** With content-length computed from the data (ES250's [t_base]), any
    output that is a prefix of the translations of both completions
    "a" and "aa" of the partial request (h0, "a") stops before the end of
    the header block, so before any body byte. *)
Theorem base_no_stream (o : bytes) : prefix o (Tf t_base (qb (bs "a") [])) -> prefix o (Tf t_base (qb (bs "aa") [])) ->
  length o + 3 < length (Tf t_base (qb (bs "a") [])).
Proof. intros P1 P2. pose proof (prefix_lcp _ _ _ P1 P2) as L. numify. lia. Qed.

Theorem base_not_prefixc Tp' : PrefixC h2req h2req hd q_body (Tf t_base) Tp' ->
  length (Tp' h0 (bs "a")) + 3 < length (Tf t_base (qb (bs "a") [])).
Proof.
  intros Pc. apply base_no_stream.
  - apply (Pc (qb (bs "a") []) (bs "a")). apply prefix_refl.
  - apply (Pc (qb (bs "aa") []) (bs "a")). exists (bs "a"). reflexivity.
Qed.

(** With trailers merged into the header ([t_merge]), the same holds
    already for the empty body: completions with and without a trailer
    disagree inside the header block. *)
Definition tr1 : list field := [(bs "x", bs "1")].

Theorem merge_not_prefixc Tp' : PrefixC h2req h2req hd q_body (Tf t_merge) Tp' ->
  length (Tp' h0 []) + 2 < length (Tf t_merge (qb [] [])).
Proof.
  intros Pc. pose proof (Pc (qb [] []) [] (prefix_nil _)) as P1. pose proof (Pc (qb [] tr1) [] (prefix_nil _)) as P2.
  change (hd (qb [] [])) with h0 in P1. change (hd (qb [] tr1)) with h0 in P2. cbn [q_body qb] in P1, P2.
  pose proof (prefix_lcp _ _ _ P1 P2) as L. numify. lia.
Qed.

(** ** ES279: writing before the request is complete *)
Definition pS : mprofile := mkMProfile VFull VFull PlSyntax true.
Definition tv : tprofile := t_verbatim.

Local Abbreviation step := (sstep (list field) h2req h2req (list field) (hv pS) (fin pS) (Tf tv) (Tp tv)).
Local Abbreviation run := (srun (list field) h2req h2req (list field) (hv pS) (fin pS) (Tf tv) (Tp tv)).
Local Abbreviation S0 := (s0 h2req h2req).

Definition fs1 : list field := [(bs ":method", bs "POST"); (bs ":scheme", bs "https"); (bs ":path", bs "/a"); (bs "content-length", bs "2")].
Definition fs3 : list field := [(bs ":method", bs "GET"); (bs ":scheme", bs "https"); (bs ":path", bs "/b")].
Definition q1 : h2req := mkH2Req (bs "POST") (bs "https") None (bs "/a") [(bs "content-length", bs "2")] (bs "hi") [].
Definition q3 : h2req := mkH2Req (bs "GET") (bs "https") None (bs "/b") [] [] [].

Definition evA : list (sev (list field) (list field)) :=
  [EStart _ _ 1; EHead _ _ 1 fs1; EAssign _ _ 1 0; EConv _ _ 1; EWrite _ _ 1 (length (hb tv q1));
   EData _ _ 1 (bs "h"); EConv _ _ 1; EWrite _ _ 1 1;
   EStart _ _ 3; EHead _ _ 3 fs3; EAssign _ _ 3 1; EEnd _ _ 3 []; EConv _ _ 3; EWrite _ _ 3 (length (Tf tv q3)); ECommit _ _ 3].
Definition evB : list (sev (list field) (list field)) := [EData _ _ 1 (bs "i"); EEnd _ _ 1 []].
Definition evC : list (sev (list field) (list field)) := [EConv _ _ 1; EWrite _ _ 1 1; ECommit _ _ 1].

Definition chkA (s : sst h2req h2req) : bool :=
  b_write _ _ s 1 && negb (b_done _ _ s 1) && bytes_eqb (wrof _ _ s 1) (hb tv q1 ++ bs "h") &&
  committed _ _ s 3 && bytes_eqb (cstream _ _ s 1) (Tf tv q3) && bytes_eqb (cstream _ _ s 0) (hb tv q1 ++ bs "h").
Definition chkB (s : sst h2req h2req) : bool := b_done _ _ s 1 && negb (committed _ _ s 1).
Definition chkC (s : sst h2req h2req) : bool :=
  committed _ _ s 1 && bytes_eqb (cstream _ _ s 0) (Tf tv q1) && bytes_eqb (cstream _ _ s 1) (Tf tv q3).

Lemma runA : match run S0 evA with Some s => chkA s | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Lemma runB : match run S0 (evA ++ evB) with Some s => chkB s | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Lemma runC : match run S0 (evA ++ evB ++ evC) with Some s => chkC s | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma accept_q1 : accept pS fs1 [bs "hi"] [] = Some q1.
Proof. vm_compute. reflexivity. Qed.
Lemma accept_q3 : accept pS fs3 [[]] [] = Some q3.
Proof. vm_compute. reflexivity. Qed.

Local Ltac beq H := apply bytes_eqb_eq in H.

(** ES279: a non-empty run.  Request 1 (POST /a, content-length 2) has
    its head and one body byte on back-end connection 0 while it is not
    yet complete; meanwhile request 3 (GET /b) starts later, completes
    and is committed on connection 1.  Request 1 then completes (not yet
    committed), and finishes with exactly the full-buffering bytes
    [serialize t_verbatim q1], q1 being [accept]'s request for the whole
    message. *)
Theorem es279 : exists sA sB sC, run S0 evA = Some sA /\
  f_write _ _ sA 1 /\ ~ f_done _ _ sA 1 /\ wrof _ _ sA 1 = hb tv q1 ++ bs "h" /\ cstream _ _ sA 0 = hb tv q1 ++ bs "h" /\
  f_commit _ _ sA 3 /\ cstream _ _ sA 1 = Tf tv q3 /\
  run sA evB = Some sB /\ f_done _ _ sB 1 /\ ~ f_commit _ _ sB 1 /\
  run sB evC = Some sC /\ f_commit _ _ sC 1 /\ cstream _ _ sC 0 = Tf tv q1 /\ cstream _ _ sC 1 = Tf tv q3 /\
  accept pS fs1 [bs "hi"] [] = Some q1 /\ accept pS fs3 [[]] [] = Some q3.
Proof.
  pose proof runA as A. pose proof runB as B. pose proof runC as C. rewrite srun_app in B. rewrite srun_app in C.
  destruct (run S0 evA) as [sA|] eqn:EA; [|cbn in A; discriminate A]. rewrite srun_app in C. destruct (run sA evB) as [sB|] eqn:EB; [|cbn in B; discriminate B].
  destruct (run sB evC) as [sC|] eqn:EC; [|cbn in C; discriminate C].
  exists sA, sB, sC. cbv beta iota in A, B, C. unfold chkA, chkB, chkC in *.
  repeat match goal with Hh : _ && _ = true |- _ => apply andb_true_iff in Hh; destruct Hh end.
  repeat match goal with Hh : bytes_eqb _ _ = true |- _ => apply bytes_eqb_eq in Hh end.
  repeat match goal with Hh : negb _ = true |- _ => apply negb_true_iff in Hh end.
  repeat split; try reflexivity; try assumption; try exact accept_q1; try exact accept_q3;
    try (apply b_write_iff; assumption); try (apply b_done_iff; assumption); try (apply b_commit_iff; assumption);
    intros F; [apply b_done_iff in F|apply b_commit_iff in F]; congruence.
Qed.

(** ** ES280 on the HTTP/2 to HTTP/1.1 instance *)
Theorem es280_h2 p t es s : tp_body t = BfClVerbatim -> tp_trailers t <> TrMergeIfSafe ->
  srun (list field) h2req h2req (list field) (hv p) (fin p) (Tf t) (Tp t) (s0 h2req h2req) es = Some s ->
  Concl280 (list field) h2req h2req (list field) (hv p) hd q_body (fin p) (Tf t) (Tp t) s.
Proof.
  intros Bv Tm E. destruct (verbatim_contract t Bv Tm) as (Mo & Pc & Cc).
  exact (es280 _ _ _ _ (hv p) hd q_body (fin p) (Tf t) (Tp t) es s Mo Pc Cc (fin_ok p) E).
Qed.

(** ** INV170: the conditional correspondence with full buffering and ES250

    - Every full-buffering run is a streaming run, and writes nothing
      before completion ([ESStream.fb_is_stream], [ESStream.fb_no_early]).
    - After completion only the commit sequence and the final requests
      are observable ([ESStream.obs_equiv]).
    - Each committed request's final request is [accept]'s request for
      the whole message ([fin_accept]): on the instance, a committed
      request's written bytes are [serialize t (accept p fs [b] tr)].
    - The translation ES250's HTTP instance uses ([t_base]) is not
      prefix-preserving ([base_not_prefixc]): a streaming front end with
      it can write at most a strict prefix of the header block before
      completion, so ES250's correspondence is with the full-buffering
      special case only. *)
Theorem inv170 p t es s i r fs : tp_body t = BfClVerbatim -> tp_trailers t <> TrMergeIfSafe ->
  srun (list field) h2req h2req (list field) (hv p) (fin p) (Tf t) (Tp t) (s0 h2req h2req) es = Some s ->
  s_rq _ _ s i = Some r -> r_cm _ _ r = true -> (forall h, r_h _ _ r = Some h -> hv p fs = Some h) ->
  exists q tr, accept p fs [r_in _ _ r] tr = Some q /\ r_q _ _ r = Some q /\ r_wr _ _ r = serialize t q.
Proof.
  intros Bv Tm E Ei C Hv. destruct (es280_h2 p t es s Bv Tm E) as (_ & _ & _ & _ & _ & _ & Cm & _).
  destruct (Cm i r Ei C) as (q & h & tr & Eq & Ew & Eh & F & _).
  exists q, tr. split; [rewrite <- (fin_accept p fs h _ tr (Hv h Eh)); exact F|]. split; [exact Eq|exact Ew].
Qed.

(** ** Boundary: writes can outrun final validation

    Final validation (content-length against the received body,
    trailers) happens at the end.  A streaming front end that writes what
    it has translated can put on the back-end connection bytes that no
    accepted request explains: here the head declares content-length 2,
    three body bytes arrive and are written, and every request [accept]
    could produce for this header section translates to bytes that the
    connection's content does not prefix.  The normal-completion results
    above are unaffected (this request never completes); what happens to
    the written bytes and the connection is ES-VI-E2-B's question. *)
Definition evR : list (sev (list field) (list field)) :=
  [EStart _ _ 1; EHead _ _ 1 fs1; EAssign _ _ 1 0; EConv _ _ 1; EWrite _ _ 1 (length (hb tv q1));
   EData _ _ 1 (bs "hix"); EConv _ _ 1; EWrite _ _ 1 3].

Definition chkR (s : sst h2req h2req) : bool :=
  bytes_eqb (cstream _ _ s 0) (hb tv q1 ++ bs "hix") && negb (b_done _ _ s 1).

Lemma runR : match run S0 evR with Some s => chkR s | None => false end = true.
Proof. vm_compute. reflexivity. Qed.

Lemma hv_fs1 : hv pS fs1 = Some (hd q1).
Proof. vm_compute. reflexivity. Qed.

Theorem stream_outruns : exists s, run S0 evR = Some s /\ cstream _ _ s 0 = hb tv q1 ++ bs "hix" /\ ~ f_done _ _ s 1 /\
  (forall b tr q, accept pS fs1 [b] tr = Some q -> ~ prefix (cstream _ _ s 0) (Tf tv q)) /\
  (forall tr, fin pS (hd q1) (bs "hix") tr = None).
Proof.
  pose proof runR as A. destruct (run S0 evR) as [s|] eqn:E; [|cbn in A; discriminate A].
  cbv beta iota in A. unfold chkR in A. apply andb_true_iff in A as (A1 & A2). apply bytes_eqb_eq in A1. apply negb_true_iff in A2.
  exists s. split; [reflexivity|]. split; [exact A1|]. split; [intros F; apply b_done_iff in F; congruence|]. split.
  - intros b tr q Ac P. destruct (accept_head pS fs1 b tr q Ac) as (Hv & F). rewrite hv_fs1 in Hv. assert (Hq : hd q1 = hd q) by congruence.
    unfold fin in F. rewrite <- Hq in F. destruct (negb (hnorm (hd q1))); [discriminate F|].
    destruct (existsb (fun f : bytes * bytes => is_pseudo (fst f)) tr); [discriminate F|]. destruct (field_checks pS tr && cl_consistent (q_fields (hd q1)) [b]) eqn:G; [|discriminate F].
    apply andb_true_iff in G as (_ & G). injection F as Fq.
    assert (Lb : length b = 2) by (cbn -[Nat.eqb length] in G; rewrite ?app_nil_r in G; apply Nat.eqb_eq in G; lia).
    rewrite A1 in P. apply prefix_len in P. rewrite (hdet_verbatim tv eq_refl ltac:(discriminate) q), <- Hq, <- Fq in P.
    cbn [q_body] in P. rewrite !length_app, Lb in P. cbn in P. lia.
  - intros tr. unfold fin. assert (Cl : cl_consistent (q_fields (hd q1)) [bs "hix"] = false) by (vm_compute; reflexivity).
    change (negb (hnorm (hd q1))) with false. cbv iota. destruct (existsb (fun f : bytes * bytes => is_pseudo (fst f)) tr); [reflexivity|].
    rewrite Cl, andb_false_r. reflexivity.
Qed.
