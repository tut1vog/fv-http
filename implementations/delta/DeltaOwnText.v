(** * IV1104 (file DeltaOwnText): the responses that HAProxy makes itself

    Read in HAProxy 3.5.0, there are two ways for such a text to the client.

    - For a stream ([http_reply_and_close], http_ana.c): the message goes
      through the mux.  [h1_process_demux] has noted the method, and
      [h1_make_data] leaves the content out for HEAD
      (H1S_F_BODYLESS_RESP).  This is [HapProxy.HOwn].
    - For the connection ([h1_send_error], mux_h1.c): what cannot be read
      never became a stream.  [h1_format_htx_msg] writes the message whole,
      with its content, and it does not look at the method.  Then the
      connection is closed.  This is [DeltaMixHap.FRefuse].

    [Err_of h c s]: [h ++ c] is a final response with status [s] for a method
    with content, and its head [h] is one for HEAD.

    - [strict_meth]: what is one response for GET is one for each method but
      HEAD, for these codes;
    - [shipped], [shipped_ok]: the messages in http.c (names of fields in
      small letters, as [htx_add_header] writes them) are of this kind;
    - [Own_made]: what was read in the source, with [hm], the methods as
      HAProxy read them.  [own_from]: if they are the client's, and no
      request that was refused for the connection is a HEAD, then
      [DeltaCliSaid.Own_ok];
    - [refused_head], [head_rest]: for a HEAD that is refused so it does not
      hold: the client is behind the head, the content follows, and that is
      not the beginning of any response.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Mono Sound Dead  Response H1Ser RSer HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixRead DeltaRespText DeltaRespPart DeltaChunkOut DeltaCliText DeltaCliRow DeltaCliWalk.
From IVLife Require HapRespOut RespText HccClient RplyPlus.
From IVDelta Require Import DeltaCliSaid.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation at_place := HapFwdObs.at_place.
Local Abbreviation texts := NgxFacts.texts.


Definition s_GET : bytes := String.list_byte_of_string "GET".
Local Abbreviation s_HEAD := Response.s_HEAD.

(** ** One text, two kinds of methods *)
Lemma strict_meth m t s : Strict s_GET t s -> 300 <= s -> s <> 304 -> m <> s_HEAD -> Strict m t s.
Proof.
  intros (v & c & Es & R) Lo N Nm. exists v, c. split; [exact Es|]. intros rest. specialize (R rest).
  inversion R as [x maj minor st rs fs x1 body tr x' c0 c1 Hd Mj Bd Co E1 E2 E3 E4]; subst. cbn in Lo, N |- *.
  assert (Nb : no_body m st = false).
  { unfold no_body. replace (bytes_eqb m Response.s_HEAD) with false by (symmetry; destruct (bytes_eqb m Response.s_HEAD) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]).
    replace (st <? 200) with false by (symmetry; apply Nat.ltb_ge; lia). rewrite andb_false_r. rewrite (proj2 (Nat.eqb_neq st 204)), (proj2 (Nat.eqb_neq st 304)) by lia. reflexivity. }
  assert (Tn : forall m0, tunnel m0 st = false) by (intros m0; unfold tunnel; replace (st <? 300) with false by (symmetry; apply Nat.ltb_ge; lia); rewrite andb_false_r; apply Nat.eqb_neq; lia).
  assert (Nb0 : no_body s_GET st = false) by (unfold no_body; replace (st <? 200) with false by (symmetry; apply Nat.ltb_ge; lia); rewrite andb_false_r, (proj2 (Nat.eqb_neq st 204)), (proj2 (Nat.eqb_neq st 304)) by lia; reflexivity).
  eapply Rs_intro; [exact Hd|reflexivity| |exact Co]. inversion Bd; subst; try congruence; try (rewrite Tn in *; discriminate). apply RB_framed; auto.
Qed.
Record Err_of (h c : bytes) (s : nat) : Prop := mkErrOf {
  er_code : 300 <= s; er_not : s <> 304; er_all : Strict s_GET (h ++ c) s; er_head : Strict s_HEAD h s }.
(** What the client gets of it, by the method that the mux has noted. *)
Definition cut_for (m h c : bytes) : bytes := if bytes_eqb m s_HEAD then h else h ++ c.
Lemma cut_strict m h c s : Err_of h c s -> Strict m (cut_for m h c) s.
Proof. intros [E1 E2 E3 E4]. unfold cut_for. destruct (bytes_eqb m s_HEAD) eqn:Q; [apply bytes_eqb_eq in Q; subst m; exact E4|]. apply strict_meth; auto. intros ->. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Q. discriminate Q. Qed.

(** ** The messages that HAProxy has by default *)
Definition strictb (m t : bytes) (s : nat) : bool := match spec_resp rstrict false m t with RAccept v [] _ => rsp_status v =? s | _ => false end.
Lemma strictb_ok m t s : strictb m t s = true -> Strict m t s.
Proof.
  unfold strictb. destruct (spec_resp rstrict false m t) as [v [|a r] c| |] eqn:E; try discriminate. intros H. apply Nat.eqb_eq in H. exists v, c. split; [exact H|]. intros rest.
  exact (HccClient.resp_more _ _ _ _ _ _ rest (spec_resp_accept _ _ _ _ _ _ _ E)).
Qed.
(** Status, reason, whether it says that the connection closes, and the two
    lines of its page. *)
Record msg := Msg { g_code : nat; g_why : String.string; g_close : bool; g_title : String.string; g_line : String.string }.
Local Open Scope string_scope.
Definition shipped : list msg :=
  [
   Msg 400 "Bad request" true "400 Bad request" "Your browser sent an invalid request.";
   Msg 401 "Unauthorized" false "401 Unauthorized" "You need a valid user and password to access this content.";
   Msg 403 "Forbidden" false "403 Forbidden" "Request forbidden by administrative rules.";
   Msg 404 "Not Found" false "404 Not Found" "The resource could not be found.";
   Msg 405 "Method Not Allowed" false "405 Method Not Allowed" "A request was made of a resource using a request method not supported by that resource.";
   Msg 407 "Unauthorized" false "407 Unauthorized" "You need a valid user and password to access this content.";
   Msg 408 "Request Time-out" true "408 Request Time-out" "Your browser didn't send a complete request in time.";
   Msg 410 "Gone" false "410 Gone" "The resource is no longer available and will not be available again.";
   Msg 411 "Length Required" false "411 Length Required" "The request was sent without a required length indication.";
   Msg 413 "Payload Too Large" false "413 Payload Too Large" "The request entity exceeds the maximum allowed.";
   Msg 414 "URI Too Long" false "414 URI Too Long" "The URI provided was too long for the server to process.";
   Msg 421 "Misdirected Request" false "421 Misdirected Request" "Request sent to a non-authoritative server.";
   Msg 422 "Unprocessable Content" false "422 Unprocessable Content" "The server cannot process the contained instructions.";
   Msg 425 "Too Early" false "425 Too Early" "Your browser sent early data.";
   Msg 429 "Too Many Requests" false "429 Too Many Requests" "You have sent too many requests in a given amount of time.";
   Msg 431 "Request Header Fields Too Large" false "431 Request Header Fields Too Large" "Request Header Fields Too Large.";
   Msg 500 "Internal Server Error" false "500 Internal Server Error" "An internal server error occurred.";
   Msg 501 "Not Implemented" false "501 Not Implemented" "The server does not support the functionality required to fulfill the request.";
   Msg 502 "Bad Gateway" false "502 Bad Gateway" "The server returned an invalid or incomplete response.";
   Msg 503 "Service Unavailable" false "503 Service Unavailable" "No server is available to handle this request.";
   Msg 504 "Gateway Time-out" false "504 Gateway Time-out" "The server didn't respond in time."]%list.
Local Close Scope string_scope.
Local Abbreviation b := String.list_byte_of_string (only parsing).
Definition page (g : msg) : bytes := b "<html><body><h1>" ++ b (g_title g) ++ b "</h1>" ++ [x0a] ++ b (g_line g) ++ [x0a] ++ b "</body></html>" ++ [x0a].
Definition head_ (g : msg) : bytes := msg_text (g_code g) (b (g_why g))
  ([(b "content-length", H1Ser.dec (length (page g))); (b "cache-control", b "no-cache")] ++ (if g_close g then [(b "connection", b "close")] else []) ++ [(b "content-type", b "text/html")]) [].
Definition errb (h c : bytes) (s : nat) : bool := (300 <=? s) && negb (s =? 304) && strictb s_GET (h ++ c) s && strictb s_HEAD h s.
Lemma errb_ok h c s : errb h c s = true -> Err_of h c s.
Proof. unfold errb. intros H. apply andb_true_iff in H as (H & H4). apply andb_true_iff in H as (H & H3). apply andb_true_iff in H as (H1 & H2). apply Nat.leb_le in H1. apply negb_true_iff, Nat.eqb_neq in H2. split; auto using strictb_ok. Qed.
Theorem shipped_ok g : In g shipped -> Err_of (head_ g) (page g) (g_code g).
Proof.
  assert (A : forallb (fun x => errb (head_ x) (page x) (g_code x)) shipped = true) by (vm_compute; reflexivity). intros I. apply errb_ok. exact (proj1 (forallb_forall _ _) A g I).
Qed.

(** ** A HEAD that is refused for the connection *)
Lemma head_read rp h c s y : Err_of h c s -> exists v k, rsp_status v = s /\ Response.Resp rp false s_HEAD (h ++ y) v y k.
Proof. intros [_ _ _ (v & k & E & R)]. exists v, k. split; [exact E|]. eapply Resp_mono; [apply rprofile_le_strict|exact (R y)]. Qed.
Theorem refused_head h c s : Err_of h c s -> c <> [] -> forall s', ~ Strict s_HEAD (h ++ c) s'.
Proof.
  intros [_ _ _ (v & k & _ & R)] N s' (v' & k' & _ & R'). specialize (R c). specialize (R' []). rewrite app_nil_r in R'.
  assert (E1 : RplyPlus.c_end rstrict s_HEAD (h ++ c) (length h)) by (exists v, c, k; split; [exact R|symmetry; apply length_app]).
  assert (E2 : RplyPlus.c_end rstrict s_HEAD (h ++ c) (length (h ++ c))) by (exists v', [], k'; split; [exact R'|cbn; lia]).
  pose proof (RplyPlus.c_end_one _ _ _ _ _ E1 E2) as X. rewrite length_app in X. destruct c; [contradiction|cbn in X; lia].
Qed.
(** No parser of [Response] takes the page for the beginning of a response. *)
Theorem head_rest rp m y v r k : ~ Response.Resp rp false m (b "<html>" ++ y) v r k.
Proof.
  intros R. inversion R as [x maj minor st rs fs x1 body tr x' c0 c1 Hd _ _ _ E1 E2 E3 E4]. subst x. clear R. inversion Hd as [x c x2 ver st0 rs0 fs0 x3 P S _]. subst.
  assert (D : status_dead (b "<html>") = true) by (vm_compute; reflexivity).
  assert (M : pline (rp_base rp) PStart (b "<html>") = LMore) by (unfold pline; destruct (rp_base rp) as []; vm_compute; repeat match goal with |- context [if ?z then _ else _] => destruct z end; reflexivity).
  unfold pline in M, P. pose proof (line_more_split _ _ _ M) as Hx. destruct (line_app_more _ _ _ _ _ _ Hx P) as (x' & w & Hx' & ->). exact (status_dead_content rp _ x' w _ _ _ _ D Hx' S).
Qed.

Section MIX.

Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_l := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation xg j := (h_log (hx_b K (fx_x K (px j)))).

Local Abbreviation rds x := (g_rd (h_log (hx_b K x))).
Local Abbreviation Read_o := (Read_m V Call Disp PCall KA K0).
Local Abbreviation wrs j := (g_wr (xg j)).

(** ** In the runs *)
Variable ms : list bytes.
Variable hm : nat -> option bytes.
Definition Own_made (j : J) : Prop :=
  (forall w, In w (wrs j) -> wv_fin w = true -> wv_src w = None -> exists m h c s, hm (wv_no w) = Some m /\ Err_of h c s /\ at_place (p_out (xp j)) (wv_at w) = cut_for m h c) /\
  match fx_tail K (px j) with TOwn _ e => exists h c s, Err_of h c s /\ e = h ++ c | _ => Logic.True end.
Definition Same_meth : Prop := forall i m m', nth_error ms i = Some m -> hm i = Some m' -> m' = m.
Definition No_head (j : J) : Prop := forall i e, fx_tail K (px j) = TOwn i e -> nth_error ms i <> Some s_HEAD.
Theorem own_from j : Own_made j -> Same_meth -> No_head j -> Own_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B ms j.
Proof.
  intros (A1 & A2) Sm Nh. split.
  - intros w Iw Fw Sw m Em. destruct (A1 w Iw Fw Sw) as (m' & h & c & s & Hm & Er & ->). rewrite (Sm _ _ _ Em Hm). exists s. split; [pose proof (er_code _ _ _ Er); lia|exact (cut_strict m h c s Er)].
  - destruct (fx_tail K (px j)) as [|n|i e] eqn:Et; try exact Logic.I. destruct A2 as (h & c & s & Er & ->). intros m Em. pose proof (Nh _ _ Et) as N. rewrite Em in N. exists s. split; [pose proof (er_code _ _ _ Er); lia|].
    apply strict_meth; [exact (er_all _ _ _ Er)|exact (er_code _ _ _ Er)|exact (er_not _ _ _ Er)|congruence].
Qed.
End MIX.
