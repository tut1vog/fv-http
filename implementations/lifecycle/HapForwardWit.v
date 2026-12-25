(** * Requests that go through (IV380)

    Three requests run through [HapDemux] with the reference's flags
    ([HapHFConn.CF]): one without content ([get_forward]), one with a fixed
    length ([post_forward]), and one with several fields, among them a
    mixed-case name, two fields of one name, a list in Connection and a
    list in TE ([many_forward]).  For each every premise of
    [HapForward.forward] is met and the octets that [W] gives are written
    out.

    Then what the functions do where the theorems have a premise or a
    limit:
    - [length_lost]: with the flag of a length and no such field, [W] gives
      "content-length: 0" and no body.  So [W] does not say by itself that
      the output is the request; [Good] is needed;
    - [line_end_written]: nor does [W] look at the octets of a value;
    - [blank_left]: rewriting Connection can leave a blank at the end of
      the value;
    - [close_added]: the server connection is to be closed, and a second
      Connection line says so;
    - [upgrade_cut]: an "upgrade" option without an Upgrade field is taken
      out before HTX;
    - [refuses], [stays_outside]: the other two answers of [D];
    - [half_written]: a run that stopped inside the header section. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith ZArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd ReqFwdSp HapHeaders HapReq.
From HapFV Require Import HapOct HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapOutput HapForward.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The runs *)
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation done := (Completes unit top CF 1024).

Lemma body_cf w t ev q : BodyRun (whole unit Q1 tt) (d_view unit w t) ev q -> q_err q = None -> BStop (whole unit Q1 tt) q -> length (b_used ev) <> 0 ->
  BodyCall unit Q1 1024 w t (RdOk (length (b_used ev))) ev (set_body unit w (q_state q) (q_curr q) (q_body q) (d_data unit w ++ b_pay ev) (d_buf unit w)).
Proof.
  intros R E S N. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data unit w ++ b_pay ev); split; reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [left; exact S|]. intros (Z & _). contradiction.
Qed.
Ltac enter_f R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XEnter unit Q1 (no_undo unit) cap w eq_refl) as S; step_with R S; clear S end.
Ltac fin_f R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => pose proof (XDone unit Q1 (no_undo unit) cap w t eq_refl) as S; step_with R S; clear S end;
  match type of R with DRun _ _ _ ?cap _ _ (LLeave ?t ?c, ?w) => pose proof (XLeave unit Q1 (no_undo unit) cap w t c ltac:(discriminate)) as S; step_with R S; clear S end.
Ltac head_f R n st fl len q hs := let S := fresh in let H := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    assert (H : is_call unit Q1 (d_sv unit 0 w) (skipn t (d_buf unit w)) (InDone unit n st fl len (HLine (req_method q) (req_target q) (b "HTTP/1.1")) hs (skipn t (d_buf unit w))))
      by (split; [split; [vm_compute; repeat split; reflexivity|reflexivity]|exact I]);
    pose proof (XHead unit Q1 (no_undo unit) cap w t 0 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) H) as S; step_with R S; clear S H end.
Ltac data_f R k := let S := fresh in
  match type of R with DRun _ _ _ _ _ _ (LLoop ?t, ?w) =>
    pose proof (br_data (whole unit Q1 tt) (d_view unit w t) k eq_refl eq_refl ltac:(lia) ltac:(le_c) ltac:(vm_compute; discriminate)) as S;
    apply body_cf in S; [|reflexivity|right; right; right; reflexivity|vm_compute; discriminate];
    apply (XBody unit Q1 (no_undo unit) 1024 w t) in S; [|right; left; reflexivity]; step_with R S; clear S end.

(** The third request. *)
Definition q_many : request :=
  mkRequest (b "POST") (b "/m") (1, 1)
    [(b "Host", b "a.example"); (b "X-Mixed", b "One"); (b "Accept", b "a"); (b "Connection", b "close, X-Hop"); (b "X-Hop", b "1"); (b "TE", b "gzip, trailers"); (b "Accept", b "b"); (b "Content-Length", b "3")]
    (b "abc") [].
(** What HAProxy holds of its fields: "close" is gone from Connection. *)
Definition many_held : list field :=
  [(b "Host", b "a.example"); (b "X-Mixed", b "One"); (b "Accept", b "a"); (b "Connection", b "X-Hop"); (b "X-Hop", b "1"); (b "TE", b "gzip, trailers"); (b "Accept", b "b"); (b "Content-Length", b "3")].

Definition held (q : request) (hs : list field) (fl : N) : hreq := HReqd (HLine (req_method q) (req_target q) (b "HTTP/1.1")) hs fl (req_body q) [].

Lemma get_done : done (ser q_get ++ more) (held q_get (req_fields q_get) 16) more.
Proof. pose proof (DRun0 unit Q1 (no_undo unit) 1024 (ser q_get ++ more) ltac:(le_c)) as R. enter_f R. head_f R (length (ser q_get)) MDone 16%N 0%N q_get (req_fields q_get). fin_f R. report R. Qed.
Lemma post_done : done (ser q_post ++ more) (held q_post (req_fields q_post) 17) more.
Proof. pose proof (DRun0 unit Q1 (no_undo unit) 1024 (ser q_post ++ more) ltac:(le_c)) as R. enter_f R. head_f R (length (ser q_post) - 5) MData 17%N 5%N q_post (req_fields q_post). data_f R 5. fin_f R. report R. Qed.
Lemma many_done : done (ser q_many ++ more) (held q_many many_held 49) more.
Proof. pose proof (DRun0 unit Q1 (no_undo unit) 1024 (ser q_many ++ more) ltac:(le_c)) as R. enter_f R. head_f R (length (ser q_many) - 3) MData 49%N 3%N q_many many_held. data_f R 3. fin_f R. report R. Qed.

(** ** What is sent on *)
Definition lines (ls : list String.string) (body : bytes) : bytes := flat_map (fun l => b l ++ [CR; LF]) ls ++ [CR; LF] ++ body.

(** Every premise of [forward] for [q], and the octets [o]. *)
Definition Goes (q : request) (r : hreq) (len : N) (o : bytes) : Prop :=
  ser_ok q = true /\ req_method q <> m_connect /\ done (ser q ++ more) r more /\ FlagsOf q (r_flags r) /\
  exists h, D (rec_from r len) = DFwd h /\ W phi0 h = Some o /\
    let a := fwd_request phi0 (rec_from r len) in ser_ok a = true /\ FwdCorr q a /\ forall z, Req strict (o ++ z) a z (negb (persistent 1 (req_fields a))).

Lemma goes_of q r len o h : ser_ok q = true -> req_method q <> m_connect -> done (ser q ++ more) r more -> FlagsOf q (r_flags r) -> D (rec_from r len) = DFwd h -> W phi0 h = Some o -> Goes q r len o.
Proof.
  intros Ok Nc R F HD HW. destruct (forward unit top top CF 1024 cf_ok cf_quiet cf_reads ltac:(lia) phi0 q more r more len h Ok Nc R F HD) as (Oa & Co & o' & HW' & _ & Rd & _).
  rewrite HW in HW'. injection HW' as <-. unfold Goes. repeat (split; [assumption|]). exists h. auto.
Qed.
Ltac flags := split; [vm_compute; reflexivity|]; do 2 eexists; split; [vm_compute; reflexivity|]; repeat split; vm_compute; reflexivity.
Ltac goes R := eapply goes_of; [vm_compute; reflexivity|discriminate|exact R|flags|vm_compute; reflexivity|vm_compute; reflexivity].

Theorem get_forward : Goes q_get (held q_get (req_fields q_get) 16) 0 (lines ["GET /index.html?x=1 HTTP/1.1"; "host: a.example"; "accept: */*"] []).
Proof. goes get_done. Qed.
Theorem post_forward : Goes q_post (held q_post (req_fields q_post) 17) 5
  (lines ["POST /form HTTP/1.1"; "host: a.example"; "content-type: text/plain"; "content-length: 5"] (b "hello")).
Proof. goes post_done. Qed.
(** The option "X-Hop" and the field it names both go on. *)
Theorem many_forward : Goes q_many (held q_many many_held 49) 3
  (lines ["POST /m HTTP/1.1"; "host: a.example"; "x-mixed: One"; "accept: a"; "connection: X-Hop"; "x-hop: 1"; "te: trailers"; "accept: b"; "content-length: 3"] (b "abc")).
Proof. goes many_done. Qed.

(** ** Where the premises matter *)
Definition out_of (p : phi) (r : hrec) : option bytes := match D r with DFwd h => W p h | _ => None end.
Definition rec (m u : String.string) (hs : list field) (fl len : N) (d : bytes) : hrec := HRec (HLine (b m) (b u) (b "HTTP/1.1")) hs fl len d.
Definition f_host : field := (b "Host", b "a").

Theorem length_lost : out_of phi0 (rec "POST" "/" [f_host] 17 3 (b "abc")) = Some (lines ["POST / HTTP/1.1"; "host: a"; "content-length: 0"] []) /\ ~ Good (rec "POST" "/" [f_host] 17 3 (b "abc")).
Proof. split; [vm_compute; reflexivity|]. intros [_ _ G _]. vm_compute in G. destruct G as (w & G & _). discriminate G. Qed.

(** A record whose value has a line end in it: [W] writes it as it is, and
    the output has a line more.  Nothing in [W] looks at the octets of a
    value; that HAProxy holds no such value is [Good]. *)
Theorem line_end_written : out_of phi0 (rec "GET" "/" [f_host; (b "X-A", b "1" ++ [CR; LF] ++ b "x-b: 2")] 16 0 []) =
  Some (lines ["GET / HTTP/1.1"; "host: a"; "x-a: 1"; "x-b: 2"] []) /\ ~ Good (rec "GET" "/" [f_host; (b "X-A", b "1" ++ [CR; LF] ++ b "x-b: 2")] 16 0 []).
Proof. split; [vm_compute; reflexivity|]. intros [G _ _ _]. vm_compute in G. discriminate G. Qed.

Theorem blank_left : exists s, index_all false ix0 [f_host; (b "Connection", b "X-A , close")] = Some (s, [f_host; (b "Connection", b "X-A ")]) /\
  out_of phi0 (rec "GET" "/" [f_host; (b "Connection", b "X-A ")] 48 0 []) = Some (lines ["GET / HTTP/1.1"; "host: a"; "connection: X-A "] []).
Proof. eexists. split; vm_compute; reflexivity. Qed.

Theorem close_added : out_of (Phi false false true false false) (rec "GET" "/" [f_host; (b "Connection", b "X-Hop")] 48 0 []) =
  Some (lines ["GET / HTTP/1.1"; "host: a"; "connection: X-Hop"; "connection: close"] []).
Proof. vm_compute. reflexivity. Qed.

(** 144: H1_MF_VER_11 and H1_MF_CONN_UPG. *)
Theorem upgrade_cut : out_of phi0 (rec "GET" "/" [f_host; (b "Connection", b "Upgrade, X-Hop")] 144 0 []) = Some (lines ["GET / HTTP/1.1"; "host: a"; "connection: X-Hop"] []).
Proof. vm_compute. reflexivity. Qed.

Theorem refuses : D (rec "TRACE" "/" [f_host; (b "Content-Length", b "1")] 17 1 (b "x")) = DRefuse /\ D (rec "PRI" "/" [f_host] 16 0 []) = DRefuse.
Proof. split; vm_compute; reflexivity. Qed.
Theorem stays_outside : D (rec "GET" "http://a/" [f_host] 16 0 []) = DOutside /\ D (rec "POST" "/" [f_host; (b "Content-Length", b "3")] 17 3 (b "ab")) = DOutside.
Proof. split; vm_compute; reflexivity. Qed.

(** One line written, the next not yet. *)
Theorem half_written : exists h c, D (rec "GET" "/" [f_host] 16 0 []) = DFwd h /\ Written phi0 h (b "GET / HTTP/1.1" ++ [CR; LF]) c /\ snd c = [BHdr (b "host") (b "a"); BEoh].
Proof.
  eexists. eexists. split; [vm_compute; reflexivity|]. split.
  - unfold Written. cbn [hx_blks hx_eom]. apply (WRS phi0 true _ [] _ _ _ (WR0 _ _ _)). eapply (SReq phi0 true); [reflexivity|vm_compute; reflexivity].
  - reflexivity.
Qed.
