(** * HF-III-B, on concrete octets (HF101 to HF110)

    Each example is a place where giving a content on before its end is
    easy to get wrong. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole RSer FwdSer HFContext HFUri
  HFOctets HFDecode HFServerRead HFClientRead HFDuplexEx HFGiven HFSend HFFlow HFIncr.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The chunked coding *)

(** The size counts only once its line is over: after "1" the chunk may
    have sixteen octets as well as one. *)
Example half_size d : Decodes (B "1") d -> d = [].
Proof. intros H. apply decoded_iff in H as (t & E). change (decoded (B "1")) with (@nil byte) in E. symmetry in E. apply app_eq_nil in E. tauto. Qed.
Example size_open : decoded (lines [B "1"] ++ B "0123456789abcdef") = B "0" /\ decoded (lines [B "10"] ++ B "0123456789abcdef") = B "0123456789abcdef".
Proof. split; vm_compute; reflexivity. Qed.
(** Inside a chunk the octets that are there may be used. *)
Example in_a_chunk : decoded (lines [B "5"] ++ B "hel") = B "hel" /\ decoded (lines [B "5;a=b"; B "hello"; B "3"] ++ B "wo") = B "hellowo".
Proof. split; vm_compute; reflexivity. Qed.
(** The CR LF after a chunk is no data. *)
Example not_the_end : decoded (lines [B "3"] ++ B "abcd") = B "abc".
Proof. vm_compute. reflexivity. Qed.
(** One content, cut into chunks in two ways. *)
Example two_ways : Chunks (lines [B "5"; B "hello"]) (B "hello") /\ Chunks (lines [B "02;x"; B "he"; B "3"; B "llo"]) (B "hello").
Proof.
  split.
  - refine (CK_chunk (B "5") [] (B "hello") [] [] _ _ eq_refl _ CK_none); [apply matchb_spec; vm_compute; reflexivity..|cbn; lia].
  - refine (CK_chunk (B "02") (B ";x") (B "he") (lines [B "3"; B "llo"]) (B "llo") _ _ eq_refl _ _); [apply matchb_spec; vm_compute; reflexivity..|cbn; lia|].
    refine (CK_chunk (B "3") [] (B "llo") [] [] _ _ eq_refl _ CK_none); [apply matchb_spec; vm_compute; reflexivity..|cbn; lia].
Qed.

(** ** Requests *)
Definition post : list bytes := [B "POST / HTTP/1.1"; B "Host: a"; B "Transfer-Encoding: chunked"; []].
Definition post_head : qhead := (B "POST", B "/", 1, [(B "Host", B "a"); (B "Transfer-Encoding", B "chunked")]).
Lemma post_part x d : Decodes x d -> ReqPart (lines post ++ x) post_head d.
Proof.
  intros D. exists x, false. split.
  { pose proof (head_loop_sound lenient_req (S (length (lines post))) (lines post) (B "POST", B "/", (1, 1)) (snd post_head) [] ltac:(vm_compute; reflexivity)) as H.
    apply head_cut in H as (u & E & _ & G). rewrite app_nil_r in E. subst u. exact (G x). }
  do 3 (split; [vm_compute; reflexivity|]). split; [|exact D].
  apply (FR_chunked lenient_req 1 (snd post_head)); try (vm_compute; congruence). vm_compute. constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
Qed.

(** A client that does not know the length in advance can send the content
    as it comes, and a server can do so to every client of HTTP/1.1: no
    rule on framing stands against it, SHOULD included. *)
Example stream_request u d : Chunks u d -> ReqFraming Should true false (snd post_head) /\ ReqSent post_head (lines post ++ u) d.
Proof.
  intros C. split.
  - constructor; try (vm_compute; reflexivity); try (intros _; vm_compute; reflexivity); discriminate.
  - exists (lines post), u, false. split; [reflexivity|]. split; [discriminate|]. split.
    { pose proof (head_loop_sound strict (S (length (lines post))) (lines post) (B "POST", B "/", (1, 1)) (snd post_head) [] ltac:(vm_compute; reflexivity)) as H.
      apply head_cut in H as (h & E & _ & G). rewrite app_nil_r in E. subst h. exact G. }
    do 3 (split; [vm_compute; reflexivity|]). split; [|exact (PU_chunks _ _ _ C)].
    apply (FR_chunked strict 1 (snd post_head)); try (vm_compute; congruence). vm_compute. constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
Qed.
Definition ok_chunked : list bytes := [B "HTTP/1.1 200 OK"; B "Transfer-Encoding: chunked"; []].
Definition ok_head : shead := (1, 200, B "OK", [(B "Transfer-Encoding", B "chunked")]).
Example stream_response q u d : 1 <= snd (req_version q) -> tunnel (req_method q) 200 = false -> no_body (req_method q) 200 = false -> Chunks u d ->
  RspFraming Should false q 200 (snd ok_head) /\ RspSent (req_method q) ok_head (lines ok_chunked ++ u) d.
Proof.
  intros V T N C. assert (K : rsp_kind (req_method q) 200 (snd ok_head) = KChunks) by (unfold rsp_kind; rewrite T, N; vm_compute; reflexivity). split.
  - constructor; try (intros _; vm_compute; reflexivity); [|auto|vm_compute; lia|intros _ _; rewrite K; discriminate].
    unfold no_cl. rewrite T. discriminate.
  - exists (lines ok_chunked), u. split; [reflexivity|]. split; [discriminate|]. split.
    { intros z. pose proof (rhead_exec_sound rstrict (S (length (lines ok_chunked))) (lines ok_chunked) (1, 1) 200 (B "OK") (snd ok_head) [] ltac:(vm_compute; reflexivity)) as H.
      destruct (rhead_cut _ _ _ _ _ _ _ H) as (h & E & _ & G). rewrite app_nil_r in E. subst h. exact (G z). }
    split; [|change (Puts (rsp_kind (req_method q) 200 (snd ok_head)) (snd ok_head) u d); rewrite K; exact (PU_chunks _ _ _ C)]. right; right; right; right. exists false.
    apply (FR_chunked (rp_base rstrict) 1 (snd ok_head)); try (vm_compute; congruence). vm_compute. constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
Qed.

(** What was given may belong to a request that is refused in the end: an
    application that acts on it has to be able to give it up. *)
Definition spoilt : bytes := lines (post ++ [B "3"; B "abc"; B "zz"]).
Example given_then_refused : ReqPart spoilt post_head (B "abc") /\ forall y q r c, ~ Req lenient_req (spoilt ++ y) q r c.
Proof.
  split.
  - change spoilt with (lines post ++ lines [B "3"; B "abc"; B "zz"]). apply post_part, decoded_iff. exists []. vm_compute. reflexivity.
  - intros y q r c R. destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _). rewrite (spec_prefix_reject lenient_req spoilt y 400) in E by (vm_compute; reflexivity). discriminate E.
Qed.
(** All the data is there, and the request is not complete yet: the
    trailer section is still to come. *)
Definition no_trailer_yet : bytes := lines (post ++ [B "3"; B "abc"; B "0"]).
Example data_before_end : ReqPart no_trailer_yet post_head (B "abc") /\ (forall q r c, ~ Req lenient_req no_trailer_yet q r c) /\ MayWait no_trailer_yet /\
  exists q, Req strict (no_trailer_yet ++ lines [[]]) q [] false /\ req_body q = B "abc".
Proof.
  split; [|split; [|split]].
  - change no_trailer_yet with (lines post ++ lines [B "3"; B "abc"; B "0"]). apply post_part, decoded_iff. exists []. vm_compute. reflexivity.
  - intros q r c R. destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _). vm_compute in E. discriminate E.
  - pose proof (server_says_ok no_limits lenient_req EOpen no_trailer_yet eq_refl eq_refl) as H. change (server_says lenient_req EOpen no_trailer_yet) with SWait in H. inversion H. assumption.
  - eexists. split; [apply (exec_fuel_sound strict (S (length (no_trailer_yet ++ lines [[]])))); vm_compute; reflexivity|reflexivity].
Qed.

(** One arrival, three recipients: one passes on what comes, one passes on
    whole chunks, and one waits for the end. *)
Definition first_part : bytes := lines (post ++ [B "3"; B "abc"; B "2"]) ++ B "d".
Example three_recipients : ReqCourse post_head first_part [B "a"; B "bc"; B "d"] /\ ReqCourse post_head first_part [B "abc"] /\ ReqCourse post_head first_part [].
Proof.
  assert (P : forall d t, B "abcd" = d ++ t -> ReqPart first_part post_head d).
  { intros d t E. change first_part with (lines post ++ lines [B "3"; B "abc"; B "2"] ++ B "d"). apply post_part, decoded_iff. exists t. rewrite <- E. vm_compute. reflexivity. }
  assert (L : forall x d e, ReqPart x post_head (d ++ e) -> ReqPart x post_head d) by (intros x d e; apply req_part_less).
  split; [|split]; apply course_free; try exact L; try (repeat constructor; discriminate).
  - exact (P (B "abcd") [] eq_refl).
  - exact (P (B "abc") (B "d") eq_refl).
  - exact (P [] (B "abcd") eq_refl).
Qed.

(** ** Responses *)
Definition five : list bytes := [B "HTTP/1.1 200 OK"; B "Content-Length: 5"; []].
Definition five_head : shead := (1, 200, B "OK", [(B "Content-Length", B "5")]).
Lemma five_sent d : length d <= 5 -> RspSent (B "GET") five_head (lines five ++ d) d.
Proof.
  intros L. exists (lines five), d. split; [reflexivity|]. split; [discriminate|]. split.
  { intros z. pose proof (rhead_exec_sound rstrict (S (length (lines five))) (lines five) (1, 1) 200 (B "OK") (snd five_head) [] ltac:(vm_compute; reflexivity)) as H.
    destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & E & _ & G). rewrite app_nil_r in E. subst u. exact (G z). }
  split; [right; right; right; right; exists false; apply (FR_length _ _ _ 5); try (vm_compute; congruence)|].
  - vm_compute. constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
  - vm_compute. repeat constructor.
  - vm_compute. lia.
  - change (Puts KCount (snd five_head) d d). apply (PU_count _ _ 5); [|exact L]. split; [vm_compute; congruence|]. split; [vm_compute; constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]|vm_compute; repeat constructor].
Qed.
(** The server breaks off after three octets of five.  They could be given
    on when they came; in the end the response is incomplete, however the
    connection ended. *)
Example broken_off ro e : RspPart (B "GET") (lines five ++ B "hel") five_head (B "hel") /\ (e <> EOpen -> ClientSays ro e (B "GET") (lines five ++ B "hel") CIncomplete) /\
  forall r x' c, ~ ClientSays ro e (B "GET") (lines five ++ B "hel") (CRead r x' c).
Proof.
  pose proof (five_sent (B "hel") ltac:(cbn; lia)) as S. assert (O : StillOpen (rsp_kind (B "GET") 200 (snd five_head)) (snd five_head) (B "hel")).
  { right. split; [reflexivity|]. exists 5. split; [|cbn; lia]. split; [vm_compute; congruence|]. split; [vm_compute; constructor; [apply matchb_spec; vm_compute; reflexivity|constructor]|vm_compute; repeat constructor]. }
  assert (N : forall eof r x' c, ~ Resp rlenient eof (B "GET") (lines five ++ B "hel") r x' c) by (intros eof r x' c; exact (rsp_sent_stopped _ _ _ _ _ _ _ _ [] _ _ _ _ S O (eq_sym (app_nil_r _)))).
  split; [exact (rsp_sent_gives _ _ _ _ S)|]. split.
  - intros E. apply CS_short; [exact E|discriminate| |].
    + intros (r & x' & c & R). exact (N _ _ _ _ (Resp_mono (rfloor ro) rlenient (rprofile_le_lenient _) _ _ _ _ _ _ R)).
    + pose proof (rlenient_sound ro false (B "GET") (lines five ++ B "hel")) as A. replace (spec_resp rlenient false (B "GET") (lines five ++ B "hel")) with RNeedMore in A by (vm_compute; reflexivity).
      destruct A as (_ & _ & V & D & _). intros [[B1 B2]|B]; [exact (B2 (V B1))|contradiction].
  - intros r x' c H. inversion H as [? ? ? R| | | | |]; subst. exact (N _ _ _ _ R).
Qed.
(** To a HEAD request the same octets give no content at all (§6.3). *)
Example head_gives_none d : RspPart (B "HEAD") (lines five ++ B "hel") five_head d -> d = [].
Proof. intros (x1 & _ & _ & G). exact G. Qed.

(** ** In pieces and at once (HF109)

    One octet at a time, in two pieces, or all together: the same
    request, the same octets left. *)
Definition two_posts : bytes := chunked_post ++ B "GET /next".
Example in_pieces :
  closed strict EOpen (fold_left (feed strict) (map (fun b => [b]) two_posts) (Kept [])) = server_says strict EOpen two_posts /\
  closed strict EOpen (fold_left (feed strict) [firstn 40 two_posts; skipn 40 two_posts] (Kept [])) = server_says strict EOpen two_posts /\
  exists q, server_says strict EOpen two_posts = SRead q (B "GET /next") false.
Proof.
  rewrite !feed_once. assert (K : forall x : bytes, concat (map (fun b => [b]) x) = x) by (induction x as [|b x IH]; [reflexivity|cbn; congruence]). rewrite K. split; [reflexivity|].
  split; [f_equal; cbn [concat]; rewrite app_nil_r; apply firstn_skipn|]. eexists. vm_compute. reflexivity.
Qed.

(** A refusal that comes early is not always one that all the octets
    together allow.  After the request-line a method that is not known may
    be answered with 501.  When the header section is over it turns out to
    have no Host, and then the answer is 400. *)
Definition foo_line : bytes := lines [B "FOO / HTTP/1.1"].
Example early_501 : (exists g, Serving no_limits Should foo_line EOpen (Some (SRefuse (Some 501))) g) /\
  forall lv e, ~ ServerSays no_limits lv e (foo_line ++ [CR; LF]) (SRefuse (Some 501)).
Proof.
  split.
  - exists []. apply SV_judge; [exact (SV_arrive _ _ [] [] foo_line (SV_start _ _))| |discriminate]. apply SS_refuse. split; [|split; [|split; [|split]]].
    + do 4 right. left. split; [reflexivity|]. exists (B "FOO / HTTP/1.1"), [], (B "FOO"), (B "/"), (1, 1). split; [vm_compute; reflexivity|]. split; [|split; vm_compute; reflexivity].
      destruct (reqline_exec lenient_req (B "FOO / HTTP/1.1")) as [rl|] eqn:E; [|vm_compute in E; discriminate E]. pose proof (reqline_exec_sound _ _ _ E) as R. vm_compute in E. injection E as <-. exact R.
    + intros [L|[L|L]]; discriminate L.
    + assert (N : forall p rl fs x1, ~ Head p foo_line rl fs x1).
      { intros p rl fs x1 K. pose proof (Dead.Head_ended _ _ _ _ _ K) as D. inversion D as [? ? E _|? b c x2 E F]; subst; vm_compute in E; [discriminate E|]. injection E as _ _ <-.
        inversion F as [? ? E|? ? ? ? E]; vm_compute in E; discriminate E. }
      intros [(m & t & minor & fs & x1 & K & _)|[(m & t & minor & fs & x1 & K) _]]; destruct (N _ _ _ _ K).
    + discriminate.
    + intros _ x' E. discriminate E.
  - intros lv e H. assert (O : Only400 (foo_line ++ [CR; LF])).
    { left. exists (B "FOO"), (B "/"), 1, [], []. split; [apply (head_loop_sound strict 100); vm_compute; reflexivity|]. split; [vm_compute; reflexivity|left; vm_compute; reflexivity]. }
    discriminate (no_limit_400 _ _ _ _ _ O (fun st u z _ _ L => L) H).
Qed.

(** ** Why the connection ended (HF-F65)

    The same cut-off request, for each cause.  Only a timeout is answered
    with 408; a close by the peer, a fault and giving up read alike. *)
Example cut_by_cause lv :
  Judged no_limits lv HPeer cut_get (SRefuse (Some 400)) /\ Judged no_limits lv HFault cut_get (SRefuse (Some 400)) /\
  Judged no_limits lv HAbandon cut_get (SRefuse (Some 400)) /\ Judged no_limits lv HTimeout cut_get (SRefuse (Some 408)) /\
  ~ Judged no_limits lv HPeer cut_get (SRefuse (Some 408)) /\ ~ Judged no_limits lv HFault cut_get (SRefuse (Some 408)) /\
  ~ Judged no_limits lv HAbandon cut_get (SRefuse (Some 408)).
Proof.
  destruct (cut_get_ended lv) as (A & B & _).
  assert (P : Judged no_limits lv HPeer cut_get (SRefuse (Some 400))) by (apply says_judged; [apply says_lost; exact A|discriminate]).
  split; [exact P|]. split; [apply says_judged; [exact A|discriminate]|]. split; [apply says_judged; [exact A|discriminate]|].
  split; [exact (timeout_judged _ _ ELost _ _ ltac:(discriminate) B)|]. split; [|split]; intros J; pose proof (judged_408 _ _ _ _ J) as X; discriminate X.
Qed.
(** The client: a response delimited by the close is whole only when the
    peer closed. *)
Example by_close_by_cause ro :
  client_says ro (ending_of HPeer) (B "GET") by_close = CRead (mkResponse (1, 1) 200 (B "OK") [] (B "ab") []) [] CClose /\
  client_says ro (ending_of HFault) (B "GET") by_close = CIncomplete /\ client_says ro (ending_of HAbandon) (B "GET") by_close = CIncomplete.
Proof. destruct (three_ends ro) as (_ & A & B & _). auto. Qed.
