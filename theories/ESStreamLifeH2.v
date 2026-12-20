(** * ES-VI-E2-B: the HTTP/2 to HTTP/1.1 instance with an independent back end (ES284, ES289)

    The translation writes a [ReqFwd.qwrite] (content-length framing,
    content-length copied from the HTTP/2 header section); the back end
    reads with [InstH1.spec_full_mr strict], the RFC reference reader.
    Final validation [fin2] is [ESStreamH2.fin] plus the writer's own
    well-formedness ([good]); incremental validation [iv2] checks that
    padding the body to the declared length gives a legal request. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser FwdSer ReqFwd CompStream InstH1 Downgrade H2Msg H2Trans ESStream ESStreamH2 ESStreamLife.
Import ListNotations.
Import String.StringSyntax.
Open Scope string_scope.

Definition tv : tprofile := t_verbatim.
Definition hx0 : nat -> bytes := hex.

Definition hostf (q : h2req) : list field := match q_authority q with Some a => [(H2Trans.s_host, a)] | None => [] end.
Definition clf (q : h2req) : list field := filter (fun f => bytes_eqb (fst f) s_cl) (q_fields q).
Definition h1f (q : h2req) : list field := hostf q ++ forwarded_fields tv q ++ clf q.

Definition wq (q : h2req) : qwrite := mkQw hx0 (q_method q) (target tv q) (h1f q) QLen (q_body q).
Definition Tf2 (q : h2req) : bytes := qw_bytes (wq q).
Definition hb2 (h : h2req) : bytes := qw_bytes (wq (hd h)).
Definition Tp2 (h : h2req) (b : bytes) : bytes := hb2 h ++ b.

Definition lnil {A} (l : list A) : bool := match l with [] => true | _ => false end.

Definition good (q : h2req) : bool :=
  qser_ok (q_method q) (target tv q) (h1f q) && lnil (field_values s_transfer_encoding (h1f q)) && cl_ok (h1f q) (q_body q).

Definition fin2 (p : mprofile) (h : h2req) (b : bytes) (tr : list field) : option h2req :=
  match fin p h b tr with Some q => if good q then Some q else None | None => None end.

(** The declared length, read the way the writer's [cl_ok] reads it. *)
Definition clv (h : h2req) : nat :=
  match field_values s_content_length (h1f h) with [v] => decimal_value v | _ => 0 end.

Definition pad (h : h2req) (b : bytes) : bytes := b ++ repeat x00 (clv h - length b).

Definition iv2 (p : mprofile) (h : h2req) (b : bytes) : bool :=
  match fin2 p h (pad h b) [] with Some _ => true | None => false end.

Definition lim2 (h : h2req) : nat := length (hb2 h) + clv h - 1.

Definition bp2 : mreader request byte := spec_full_mr strict.
Definition Obs2 (q : h2req) (m : request) : Prop := req_sim m (qw_full (wq q)).

Definition pS : mprofile := ESStreamH2.pS.

Local Abbreviation step c1 c2 c3 := (lstep (list field) h2req h2req (list field) request (hv pS) (fin2 pS) (Tf2) (Tp2) (iv2 pS) lim2 bp2 c1 c2 c3).
Local Abbreviation run c1 c2 c3 := (lrun (list field) h2req h2req (list field) request (hv pS) (fin2 pS) (Tf2) (Tp2) (iv2 pS) lim2 bp2 c1 c2 c3).
Local Abbreviation L0 := (ls0 h2req h2req request).

Definition fa : list field := [(bs ":method", bs "POST"); (bs ":scheme", bs "https"); (bs ":authority", bs "x"); (bs ":path", bs "/a"); (bs "content-length", bs "2")].
Definition fb : list field := [(bs ":method", bs "GET"); (bs ":scheme", bs "https"); (bs ":authority", bs "x"); (bs ":path", bs "/b")].
Definition ha : h2req := match hv pS fa with Some h => h | None => ESStreamH2.h0 end.
Definition hbb : h2req := match hv pS fb with Some h => h | None => ESStreamH2.h0 end.

Definition E := lev (list field) (list field).
Definition postA (n : nat) : list E := [LStart _ _ 1; LHead _ _ 1 fa; LAssign _ _ 1 n; LConv _ _ 1; LWrite _ _ 1 (length (hb2 ha));
  LData _ _ 1 (bs "h"); LConv _ _ 1; LWrite _ _ 1 1].
Definition getB (n : nat) : list E := [LStart _ _ 3; LHead _ _ 3 fb; LAssign _ _ 3 n; LEnd _ _ 3 []; LConv _ _ 3; LWrite _ _ 3 (length (hb2 hbb)); LFCommit _ _ 3].

Definition dbg (o : option (ls h2req h2req request)) :=
  match o with Some s => Some (map (fun x => match x with (m, a, e) => (req_body m, a, e) end) (s_bc _ _ _ s 0 0), map (fun x => match x with (m, a, e) => (req_method m, a, e) end) (s_bc _ _ _ s 0 1), s_rd _ _ _ s 0 0) | None => None end.

(** ** The contracts of ES-VI-E2-B hold for this instance *)
Lemma hdet2 : HDet h2req h2req hd q_body Tf2 hb2.
Proof.
  intros q. unfold Tf2, hb2, wq, qw_bytes, qser, qpayload. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body hd q_method q_body].
  unfold h1f, hostf, clf, target, forwarded_fields. cbn [hd q_method q_scheme q_authority q_path q_fields q_body q_trailers].
  rewrite ?app_nil_r. repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). reflexivity.
Qed.

Theorem contract2 : Mono h2req Tp2 /\ PrefixC h2req h2req hd q_body Tf2 Tp2 /\ CompleteC h2req h2req hd q_body Tf2 Tp2.
Proof. apply (hdet_contract h2req h2req hd q_body Tf2 Tp2 hb2 hdet2). intros h b. reflexivity. Qed.

Theorem fin2_ok p : FinC h2req h2req (list field) hd q_body (fin2 p).
Proof.
  intros h b tr q F. unfold fin2 in F. destruct (fin p h b tr) as [q'|] eqn:E; [|discriminate F].
  destruct (good q'); [|discriminate F]. injection F as <-. exact (fin_ok p h b tr q' E).
Qed.

Lemma fin2_good p h b tr q : fin2 p h b tr = Some q -> good q = true.
Proof.
  unfold fin2. destruct (fin p h b tr); [|discriminate]. destruct (good h0) eqn:G; [|discriminate]. intros E. injection E as <-. exact G.
Qed.

(** ES282 (instance): incremental validation pads the received body to
    the declared length and runs final validation on it. *)
Theorem iv2_sound p : IVSound h2req h2req (list field) (fin2 p) (iv2 p).
Proof.
  intros h b. unfold iv2. destruct (fin2 p h (pad h b) []) as [q|] eqn:F; [|discriminate]. intros _.
  exists (pad h b), [], q. split; [exists (repeat x00 (clv h - length b)); reflexivity|exact F].
Qed.

Lemma fin_shape p h b tr q : fin p h b tr = Some q ->
  q = mkH2Req (q_method h) (q_scheme h) (q_authority h) (q_path h) (q_fields h) b tr.
Proof.
  unfold fin. destruct (negb (hnorm h)); [discriminate|]. destruct (existsb (fun f => is_pseudo (fst f)) tr); [discriminate|].
  destruct (field_checks p tr && cl_consistent (q_fields h) [b]); [|discriminate]. intros E. injection E as <-. reflexivity.
Qed.

(** A legal request's body has exactly the declared length. *)
Lemma clv_eq p h b tr q : fin2 p h b tr = Some q -> clv h = length b.
Proof.
  intros F. pose proof (fin2_good p h b tr q F) as G. unfold fin2 in F.
  destruct (fin p h b tr) as [q'|] eqn:E; [|discriminate F]. destruct (good q'); [|discriminate F]. injection F as ->.
  apply fin_shape in E. subst q. unfold good in G. apply andb_true_iff in G as (_ & G).
  change (h1f (mkH2Req (q_method h) (q_scheme h) (q_authority h) (q_path h) (q_fields h) b tr)) with (h1f h) in G.
  cbn [q_body] in G. unfold cl_ok in G. unfold clv.
  destruct (field_values s_content_length (h1f h)) as [|v [|v' l]]; [| |discriminate G].
  - destruct b; [reflexivity|discriminate G].
  - apply andb_true_iff in G as (_ & G). apply Nat.eqb_eq in G. exact G.
Qed.

Lemma clv_le p h b tr q : fin2 p h b tr = Some q -> clv h <= length b.
Proof. intros F. rewrite (clv_eq p h b tr q F). lia. Qed.

(** INV188: [IVFin] holds for this instance.  The only check of final
    validation that looks at the body is its length (against the declared
    content-length, in [cl_consistent] and [cl_ok]), and padding a prefix
    of a legal body gives a body of exactly that length. *)
Lemma cl_consistent_len fs (x y : bytes) : length x = length y -> cl_consistent fs [x] = cl_consistent fs [y].
Proof. intros L. unfold cl_consistent. cbn [concat]. rewrite !app_nil_r, L. reflexivity. Qed.

Lemma cl_ok_len fs x y : length x = length y -> cl_ok fs x = cl_ok fs y.
Proof. intros L. unfold cl_ok. destruct x, y; cbn in L |- *; try discriminate L; rewrite ?L; reflexivity. Qed.

Lemma good_len m sc a pa fs x t y u : length x = length y ->
  good (mkH2Req m sc a pa fs x t) = good (mkH2Req m sc a pa fs y u).
Proof. intros L. unfold good. cbn [q_body]. rewrite (cl_ok_len _ x y L). reflexivity. Qed.

Lemma pad_len p h b tr q b' : fin2 p h b tr = Some q -> prefix b' b -> length (pad h b') = length b.
Proof.
  intros F (c & ->). pose proof (clv_eq p h _ tr q F) as C. unfold pad. rewrite length_app, repeat_length, C, length_app. lia.
Qed.

Theorem ivfin2 p : IVFin h2req h2req (list field) (fin2 p) (iv2 p).
Proof.
  intros h b tr q b' F Pr. pose proof (pad_len p h b tr q b' F Pr) as L. unfold iv2, fin2 in F |- *.
  destruct (fin p h b tr) as [q'|] eqn:E; [|discriminate F]. destruct (good q') eqn:G; [|discriminate F].
  pose proof (fin_shape p h b tr q' E) as ->. unfold fin in E |- *.
  destruct (negb (hnorm h)); [discriminate E|]. destruct (existsb (fun f => is_pseudo (fst f)) tr); [discriminate E|].
  cbn [existsb]. replace (field_checks p []) with true by reflexivity. rewrite (cl_consistent_len _ (pad h b') b L).
  destruct (field_checks p tr && cl_consistent (q_fields h) [b]) eqn:K; [|discriminate E].
  apply andb_true_iff in K as (_ & ->). cbn [andb]. rewrite (good_len _ _ _ _ _ (pad h b') [] b tr L), G. reflexivity.
Qed.

(** The withhold limit: one byte short of the declared length. *)
Theorem lim2_ok p : LimC h2req h2req (list field) (fin2 p) Tf2 lim2.
Proof.
  intros h b tr q F. pose proof (fin2_ok p h b tr q F) as (Hq & Bq).
  pose proof (clv_le p h b tr q F) as Lc. unfold lim2. rewrite hdet2, Hq, Bq, length_app.
  assert (Lh : 1 <= length (hb2 h)) by (unfold hb2, wq, qw_bytes, qser; cbn; rewrite length_app; cbn; lia). lia.
Qed.

(** The back end: the RFC reference reader is faithful on the
    translation of every legal request and stable under extension. *)
Lemma legal_ok p q : Legal h2req h2req (list field) (fin2 p) q -> qw_ok (wq q).
Proof.
  intros (h & b & tr & F). pose proof (fin2_good p h b tr q F) as G. unfold good in G.
  apply andb_true_iff in G as (G & Gc). apply andb_true_iff in G as (Gs & Gt).
  split; [exact hex_hx_ok|]. split; [exact Gs|]. unfold qfr_ok, wq. cbn [qw_fs qw_fr qw_body]. split; [|exact Gc].
  destruct (field_values s_transfer_encoding (h1f q)); [reflexivity|discriminate Gt].
Qed.

Theorem faith2 p : Faith h2req h2req (list field) request (fin2 p) Tf2 bp2 Obs2.
Proof.
  destruct (spec_full_exact strict) as (Hn & Hf). split; [exact Hn|].
  intros q y m r c Lg E. exact (Hf (wq q) y m r c (legal_ok p q Lg) E).
Qed.

Theorem stab2 : Stab request bp2.
Proof. exact (spec_full_stable strict). Qed.

(** ** ES290 for this instance *)
Theorem es290_h2 es s : run true true true L0 es = Some s ->
  Concl290 (list field) h2req h2req (list field) request (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 true true true s.
Proof.
  destruct contract2 as (Mo & Pc & _).
  exact (es290 _ _ _ _ _ (hv pS) hd q_body (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 true true true eq_refl eq_refl eq_refl
           Mo Pc (fin2_ok pS) (iv2_sound pS) (lim2_ok pS) (faith2 pS) stab2 es s).
Qed.

Theorem inv180_h2 c1 c2 es s : forallb (normal (list field) (list field)) es = true -> run c1 c2 true L0 es = Some s ->
  exists t, srun (list field) h2req h2req (list field) (hv pS) (fin2 pS) Tf2 Tp2 (s0 h2req h2req) (map (pe _ _) es) = Some t /\
    PRel h2req h2req request s t /\ Concl280 (list field) h2req h2req (list field) (hv pS) hd q_body (fin2 pS) Tf2 Tp2 t.
Proof.
  destruct contract2 as (Mo & Pc & Cc).
  exact (inv180 _ _ _ _ _ (hv pS) hd q_body (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 c1 c2 true eq_refl es s Mo Pc Cc (fin2_ok pS)).
Qed.

(** ** ES289: executions *)
Definition bcv (s : ls h2req h2req request) b g : list (bytes * bytes * nat * nat) :=
  map (fun x => match x with (m, a, e) => (req_method m, req_body m, a, e) end) (s_bc _ _ _ s b g).
Definition rv (s : ls h2req h2req request) i : option (bytes * option h2req * bool * bool * option (nat * nat)) :=
  option_map (fun r => (l_wr _ _ r, l_q _ _ r, l_fc _ _ r, l_ab _ _ r, l_c _ _ r)) (s_r _ _ _ s i).

Definition evN : list E := postA 0 ++ [LData _ _ 1 (bs "i"); LEnd _ _ 1 []; LConv _ _ 1; LWrite _ _ 1 1; LFCommit _ _ 1; LRead _ _ 0 0] ++ getB 0 ++ [LRead _ _ 0 0].
Definition evX : list E := [LStart _ _ 1; LHead _ _ 1 fa; LAssign _ _ 1 0; LAbort _ _ 1] ++ getB 0 ++ [LRead _ _ 0 0].
Definition evP : list E := postA 0 ++ [LAbort _ _ 1; LClose _ _ 0] ++ getB 0 ++ [LRead _ _ 0 1].
Definition evW : list E := postA 0 ++ [LData _ _ 1 (bs "i"); LConv _ _ 1; LWrite _ _ 1 1; LAbort _ _ 1; LRead _ _ 0 0].
Definition evC : list E := postA 0 ++ [LAbort _ _ 1] ++ getB 0 ++ [LRead _ _ 0 0].

Definition POST : bytes := bs "POST".
Definition GET : bytes := bs "GET".

(** Normal completion: two requests on one connection, each committed
    by the back end over exactly its bytes. *)
Theorem es289_normal : exists s, run true true true L0 evN = Some s /\
  bcv s 0 0 = [(POST, bs "hi", 0, 48); (GET, [], 48, 75)] /\
  option_map (fun r => (l_fc _ _ r, l_ab _ _ r)) (s_r _ _ _ s 1) = Some (true, false).
Proof.
  assert (K : match run true true true L0 evN with
              | Some s => bcv s 0 0 = [(POST, bs "hi", 0, 48); (GET, [], 48, 75)] /\
                          option_map (fun r => (l_fc _ _ r, l_ab _ _ r)) (s_r _ _ _ s 1) = Some (true, false)
              | None => False end) by (vm_compute; split; reflexivity).
  destruct (run true true true L0 evN) as [s|]; [exists s; split; [reflexivity|exact K]|destruct K].
Qed.

(** Aborting before any write: the request is cancelled and leaves its
    connection, which the next request reuses from offset 0. *)
Theorem es289_cancel : exists s, run true true true L0 evX = Some s /\
  bcv s 0 0 = [(GET, [], 0, 27)] /\ s_ids _ _ _ s 0 0 = [3] /\
  option_map (fun r => (l_wr _ _ r, l_ab _ _ r, l_c _ _ r)) (s_r _ _ _ s 1) = Some ([], true, None).
Proof.
  assert (K : match run true true true L0 evX with
              | Some s => bcv s 0 0 = [(GET, [], 0, 27)] /\ s_ids _ _ _ s 0 0 = [3] /\
                          option_map (fun r => (l_wr _ _ r, l_ab _ _ r, l_c _ _ r)) (s_r _ _ _ s 1) = Some ([], true, None)
              | None => False end) by (vm_compute; repeat split; reflexivity).
  destruct (run true true true L0 evX) as [s|]; [exists s; split; [reflexivity|exact K]|destruct K].
Qed.

(** Aborting after a partial write: the 47 bytes stay on generation 0,
    which is closed and never committed by the back end; the next
    request goes to generation 1 and is committed there from offset 0.
    Reading generation 0 again is impossible. *)
Theorem es289_close : exists s, run true true true L0 evP = Some s /\
  bcv s 0 0 = [] /\ bcv s 0 1 = [(GET, [], 0, 27)] /\
  s_clo _ _ _ s 0 0 = true /\ s_gen _ _ _ s 0 = 1 /\ lstream _ _ _ s 0 0 = Tp2 ha (bs "h") /\
  option_map (fun r => (l_q _ _ r, l_ab _ _ r, l_c _ _ r)) (s_r _ _ _ s 1) = Some (None, true, Some (0, 0)) /\
  step true true true s (LRead _ _ 0 0) = None.
Proof.
  assert (K : match run true true true L0 evP with
              | Some s => bcv s 0 0 = [] /\ bcv s 0 1 = [(GET, [], 0, 27)] /\
                          s_clo _ _ _ s 0 0 = true /\ s_gen _ _ _ s 0 = 1 /\ lstream _ _ _ s 0 0 = Tp2 ha (bs "h") /\
                          option_map (fun r => (l_q _ _ r, l_ab _ _ r, l_c _ _ r)) (s_r _ _ _ s 1) = Some (None, true, Some (0, 0)) /\
                          step true true true s (LRead _ _ 0 0) = None
              | None => False end) by (vm_compute; repeat split; reflexivity).
  destruct (run true true true L0 evP) as [s|]; [exists s; split; [reflexivity|exact K]|destruct K].
Qed.

(** ** Separations: each half of the conservative policy is needed *)

(** Without withholding ([wh] off) the whole translation of an
    unvalidated request can be written; after an abort the back end
    commits it: a back-end commit without front-end validation.  With
    [wh] on, the same events are refused. *)
Theorem no_withhold_commit : exists s, run true false true L0 evW = Some s /\
  bcv s 0 0 = [(POST, bs "hi", 0, 48)] /\
  option_map (fun r => (l_q _ _ r, l_ab _ _ r)) (s_r _ _ _ s 1) = Some (None, true) /\
  run true true true L0 evW = None.
Proof.
  assert (K : match run true false true L0 evW with
              | Some s => bcv s 0 0 = [(POST, bs "hi", 0, 48)] /\
                          option_map (fun r => (l_q _ _ r, l_ab _ _ r)) (s_r _ _ _ s 1) = Some (None, true) /\
                          run true true true L0 evW = None
              | None => False end) by (vm_compute; repeat split; reflexivity).
  destruct (run true false true L0 evW) as [s|]; [exists s; split; [reflexivity|exact K]|destruct K].
Qed.

(** Without closing ([cl] off) a connection whose last request was cut
    short is reused: the back end's only commit spans the aborted
    request's 47 bytes and the first byte of the next one, a body "hG"
    that neither request had, while the next request already carries a
    front-end commit. *)
Theorem no_close_misattribution : exists s, run true true false L0 evC = Some s /\
  bcv s 0 0 = [(POST, bs "hG", 0, 48)] /\
  option_map (fun r => (l_q _ _ r, l_ab _ _ r)) (s_r _ _ _ s 1) = Some (None, true) /\
  option_map (fun r => l_fc _ _ r) (s_r _ _ _ s 3) = Some true /\
  run true true true L0 evC = None.
Proof.
  assert (K : match run true true false L0 evC with
              | Some s => bcv s 0 0 = [(POST, bs "hG", 0, 48)] /\
                          option_map (fun r => (l_q _ _ r, l_ab _ _ r)) (s_r _ _ _ s 1) = Some (None, true) /\
                          option_map (fun r => l_fc _ _ r) (s_r _ _ _ s 3) = Some true /\
                          run true true true L0 evC = None
              | None => False end) by (vm_compute; repeat split; reflexivity).
  destruct (run true true false L0 evC) as [s|]; [exists s; split; [reflexivity|exact K]|destruct K].
Qed.
