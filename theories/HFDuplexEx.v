(** * HF-III-A, on concrete octets (HF91 to HF100, HF-R1)

    Each example is an input on which one of the questions of this stage
    has an answer that is easy to get wrong. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Fixpoint lines (l : list bytes) : bytes := match l with [] => [] | u :: r => u ++ CR :: LF :: lines r end.

(** ** HF-R1: a Host value outside the grammar

    [a%zz] is no uri-host (RFC 9110 §7.2: "%" begins a percent-encoded
    octet).  RFC 9112 §3.2: the server MUST answer 400.  [Req] and the
    rules on errors agree: no server reads a request here, and whatever
    refuses it answers 400, limits aside.  The message is framed, so the
    connection need not be closed. *)
Definition bad_host : bytes := lines [B "GET / HTTP/1.1"; B "Host: a%zz"; []].
Lemma bad_host_400 : Must400 bad_host.
Proof.
  exists (B "GET"), (B "/"), 1, [(B "Host", B "a%zz")], []. split; [|split; [vm_compute; reflexivity|left; vm_compute; reflexivity]].
  apply (head_loop_sound strict (S (length bad_host))). vm_compute. reflexivity.
Qed.
Lemma bad_host_more y : Must400 (bad_host ++ y).
Proof.
  destruct bad_host_400 as (m & t & minor & fs & x1 & H & X). apply head_cut in H as (u & E & _ & G). exists m, t, minor, fs, (x1 ++ y). rewrite E, <- app_assoc. auto.
Qed.
Theorem hf_r1 lim lv e y v : ServerSays lim lv e (bad_host ++ y) v -> v = SRefuse (Some 400) \/ exists st, v = SRefuse (Some st) /\ limit st /\ Stopped lim st (bad_host ++ y).
Proof.
  pose proof (bad_host_more y) as M.
  assert (N : forall q r c, ~ Req lenient_req (bad_host ++ y) q r c).
  { intros q r c R. destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _). rewrite (spec_prefix_reject lenient_req bad_host y 400) in E by (vm_compute; reflexivity). discriminate E. }
  intros H. destruct v as [q r c|a| |].
  - inversion H as [? ? ? R| | | |]; subst. destruct (N _ _ _ R).
  - destruct (only_400 _ _ _ _ _ (or_introl M) H) as [->|(st & -> & L)]; [left; reflexivity|right; eauto].
  - exfalso. inversion H as [| |_ [[_ [W _]] _]| |]; subst. destruct M as (m & t & minor & fs & x1 & Hh & T & K). destruct (W (Dead.Head_ended strict _ _ _ _ Hh)) as (m' & t' & minor' & fs' & x1' & f & Hh' & _ & Ho & _ & F).
    destruct (head_one _ _ _ _ _ _ _ _ (head_strict_lenient _ _ _ _ Hh) Hh') as (E & V & _). injection E as <- <- <-.
    assert (HO : host_ok minor fs = true).
    { rewrite <- Ho. unfold host_ok. pose proof (field_values_sim s_host _ _ V) as U. rewrite (map_sq_length _ _ U), (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) U). reflexivity. }
    destruct K as [K|[_ K]]; [congruence|]. exact (faulty_not_framed _ _ _ _ _ V K F).
  - exfalso. inversion H as [| | | |_ X]; subst. discriminate X.
Qed.

(** HF-F56.  A server with no limit, or with one that this input does not
    meet, answers 400 and nothing else. *)
Example bad_host_no_limit lv e y v : ServerSays no_limits lv e (bad_host ++ y) v -> v = SRefuse (Some 400).
Proof. intros H. destruct (hf_r1 _ _ _ _ _ H) as [E|(st & _ & _ & u & z & _ & [] & _)]. exact E. Qed.

(** A header section of at most 20 octets: the limit is met before the
    section is over and the error seen, so 431 is an answer.  With 200
    octets the error is seen first, and it is not, however much follows. *)
Definition header_limit (n : nat) : limits := fun st u => st = 431 /\ n <= length u.
Example limit_first lv : ServerSays (header_limit 20) lv EOpen bad_host (SRefuse (Some 431)).
Proof.
  apply SS_refuse. split; [do 9 right; reflexivity|]. split; [|split; [right; unfold limit; auto|split; [discriminate|]]].
  - intros _. exists (firstn 20 bad_host), (skipn 20 bad_host). split; [symmetry; apply firstn_skipn|]. split; [split; [reflexivity|vm_compute; repeat constructor]|].
    assert (N : forall p rl fs x1, ~ Head p (firstn 20 bad_host) rl fs x1).
    { intros p rl fs x1 H. pose proof (Dead.Head_ended p _ _ _ _ H) as D. assert (K : forall x1, next_line true (firstn 20 bad_host) = LOk (B "GET / HTTP/1.1") x1 -> ~ FieldsEnded x1).
      { intros x2 E F. vm_compute in E. injection E as <-. inversion F as [? ? E|? ? ? ? E]; vm_compute in E; discriminate E. }
      inversion D as [? x2 E|? b c x2 E F]; [vm_compute in E; discriminate E|]. apply (K x2); [|exact F]. rewrite E. vm_compute in E |- *. congruence. }
    intros [(m & t & minor & fs & x1 & H & _)|[(m & t & minor & fs & x1 & H) _]]; exact (N _ _ _ _ H).
  - intros _ x' E. discriminate E.
Qed.
Example error_first lv e y a : ServerSays (header_limit 200) lv e (bad_host ++ y) (SRefuse a) -> a = Some 400.
Proof.
  apply seen_is_400; [exact (or_introl bad_host_400)|]. intros st u z E _ [_ L]. pose proof (f_equal (@length byte) E) as X. rewrite length_app in X.
  assert (K : length bad_host = 30) by (vm_compute; reflexivity). lia.
Qed.

(** An unfinished request is no way around the condition of a status. *)
Definition cut_get : bytes := B "GET / HTTP/1.1".
Lemma cut_get_head p rl fs x1 : ~ Head p cut_get rl fs x1.
Proof. intros K. pose proof (Dead.Head_ended _ _ _ _ _ K) as D. inversion D as [? ? E _|? ? ? ? E _]; vm_compute in E; discriminate E. Qed.
Example cut_get_status lv e st : ServerSays no_limits lv e cut_get (SRefuse (Some st)) -> st <> 411 /\ st <> 413 /\ st <> 414 /\ st <> 417 /\ st <> 431.
Proof.
  intros H.
  assert (L : ~ limit st) by (intros L; destruct (limit_met _ _ _ _ _ H L) as (u & z & _ & [] & _)).
  destruct (named_met _ _ _ _ _ H) as (N1 & N2 & _). unfold limit in L. repeat split; intros ->; try tauto.
  - destruct (N1 eq_refl) as (rl & fs & x1 & K & _). exact (cut_get_head _ _ _ _ K).
  - destruct (N2 eq_refl) as (rl & fs & x1 & K & _). exact (cut_get_head _ _ _ _ K).
Qed.
Example cut_get_ended lv : ServerSays no_limits lv ELost cut_get (SRefuse (Some 400)) /\ ServerSays no_limits lv ELost cut_get (SRefuse (Some 408)) /\ ServerSays no_limits lv ELost cut_get (SRefuse None).
Proof.
  assert (N : NoRequest cut_get) by (intros (q & r & c & R); destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _); vm_compute in E; discriminate E).
  assert (O : ~ Only400 cut_get).
  { intros [(m & t & minor & fs & x1 & K & _)|[(m & t & minor & fs & x1 & K) _]]; exact (cut_get_head _ _ _ _ K). }
  repeat split; (apply SS_incomplete; [discriminate|exact N|apply blank_begun; vm_compute; reflexivity|auto|intros X; destruct (O X)]).
Qed.
(** [Spec.Allowed] does not know that the connection has ended. *)
Example ended_not_allowed : ~ Allowed cut_get (OReject 400).
Proof.
  intros [[_ [N _]]|[[E _]|[[E _]|[[_ (q & r & c & R & _)]|[[E _]|[[E _]|[[E _]|[E|[E|E]]]]]]]]]; try discriminate E.
  - apply N. exists (CR :: LF :: B "Host:a" ++ [CR; LF; CR; LF]), (mkRequest (B "GET") (B "/") (1, 1) [(B "Host", B "a")] [] []), [], false.
    pose proof (ser_roundtrip (mkRequest (B "GET") (B "/") (1, 1) [(B "Host", B "a")] [] []) [] ltac:(vm_compute; reflexivity)) as X. vm_compute in X. vm_compute. exact X.
  - remember cut_get as x eqn:X. destruct R as [? ? ? ? ? ? ? ? ? ? ? ? K _ _ _ _ _ _]. subst x. exact (cut_get_head _ _ _ _ K).
Qed.

Example bad_host_goes_on y : ServerThen Should (bad_host ++ y) (SRefuse (Some 400)) (Next y).
Proof.
  apply ST_passed. exists (B "GET"), (B "/"), 1, [(B "Host", B "a%zz")], y, [], []. split; [|split; [|reflexivity]].
  - pose proof (head_loop_sound lenient_req (S (length bad_host)) bad_host (B "GET", B "/", (1, 1)) [(B "Host", B "a%zz")] [] ltac:(vm_compute; reflexivity)) as H.
    apply head_cut in H as (u & E & _ & G). rewrite app_nil_r in E. subst u. exact (G y).
  - change (Body lenient_req 1 [(B "Host", B "a%zz")] y [] [] y false). apply B_none; reflexivity.
Qed.

(** The one place where [Spec.Allowed] says less than §3.2: it lets the
    server call this complete request a timeout. *)
Example allowed_looser : Allowed bad_host (OReject 408) /\ ~ Refusal no_limits Lax bad_host 408.
Proof.
  split.
  - do 6 right. left. split; [reflexivity|]. intros (q & r & c & R). destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _). vm_compute in E. discriminate E.
  - intros (_ & _ & H & _). destruct (H (or_introl bad_host_400)) as [E|[E|[E|E]]]; discriminate E.
Qed.

(** ** §5.1: a space before the colon *)
Definition space_colon : bytes := lines [B "POST / HTTP/1.1"; B "Host: a"; B "Transfer-Encoding : chunked"; []; B "0"; []].
Example space_colon_400 lv e a : ServerSays no_limits lv e space_colon (SRefuse a) -> a = Some 400.
Proof.
  apply no_limit_400; [|intros st u z _ _ []]. right. split.
  - pose proof (head_loop_sound lenient (S (length space_colon)) space_colon) as H.
    do 5 eexists. apply H. vm_compute. reflexivity.
  - intros (rl & fs & x1 & H). destruct (head_loop_complete _ _ _ _ _ H (S (length space_colon)) ltac:(lia)) as (fs' & E & _). vm_compute in E. discriminate E.
Qed.

(** ** §6.3: a length that cannot be told ends the connection *)
Definition te_last : bytes := lines [B "POST / HTTP/1.1"; B "Host: a"; B "Transfer-Encoding: gzip"; []].
Example te_last_closes lv y a n : ServerThen lv (te_last ++ y) (SRefuse a) n -> n = Stop.
Proof.
  pose proof (head_loop_sound strict (S (length te_last)) te_last (B "POST", B "/", (1, 1)) [(B "Host", B "a"); (B "Transfer-Encoding", B "gzip")] [] ltac:(vm_compute; reflexivity)) as H.
  apply head_cut in H as (u & E & _ & G). rewrite app_nil_r in E. subst u. apply (faulty_closes lv _ _ _ _ _ _ a n (G y)). left. split; [discriminate|]. vm_compute. discriminate.
Qed.

(** ** Early refusal: the rest of the message has to come in *)
Definition half_post : bytes := lines [B "POST / HTTP/1.1"; B "Host: a%zz"; B "Content-Length: 5"; []] ++ B "he".
Example half_post_drain : ServerThen Should half_post (SRefuse (Some 400)) Drain /\ ~ exists r, ServerThen Should half_post (SRefuse (Some 400)) (Next r).
Proof.
  assert (H : Head lenient_req half_post (B "POST", B "/", (1, 1)) [(B "Host", B "a%zz"); (B "Content-Length", B "5")] (B "he")) by (apply (head_loop_sound lenient_req (S (length half_post))); vm_compute; reflexivity).
  assert (NP : forall r, ~ Passed half_post r).
  { intros r (m & t & minor & fs & x1 & b & tr & H' & C & _). destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & V & <-). injection E as <- <- <-.
    change (Body lenient_req 1 fs (B "he") b tr r false) in C. destruct (body_exec_complete _ _ _ _ _ _ _ _ _ C (fs_sim_sym _ _ V) 3 ltac:(cbn; lia)) as (w & E & _). vm_compute in E. discriminate E. }
  split.
  - apply (ST_drain Should half_post 400 (B "llo") []); [exact NP|]. exists (B "POST"), (B "/"), 1, [(B "Host", B "a%zz"); (B "Content-Length", B "5")], (B "hello"), (B "hello"), [].
    split; [|split; [|reflexivity]].
    + apply (head_loop_sound lenient_req 100). vm_compute. reflexivity.
    + change (Body lenient_req 1 [(B "Host", B "a%zz"); (B "Content-Length", B "5")] (B "hello") (B "hello") [] [] false).
      apply (B_length _ _ _ _ 5); try reflexivity; try (vm_compute; congruence).
      * constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
      * constructor; [vm_compute; reflexivity|constructor].
  - intros (r & T). inversion T; subst. eapply NP. eassumption.
Qed.

(** ** Chunked: extensions, trailer section, and where it all ends *)
Definition chunked_post : bytes := lines [B "POST / HTTP/1.1"; B "Host: a"; B "Transfer-Encoding: chunked"; []; B "3;x=y"; B "abc"; B "0"; B "Tag: t"; []].
Example chunked_cut_here : server_says strict EOpen (chunked_post ++ B "GET /next") =
  SRead (mkRequest (B "POST") (B "/") (1, 1) [(B "Host", B "a"); (B "Transfer-Encoding", B "chunked")] (B "abc") [(B "Tag", B "t")]) (B "GET /next") false.
Proof. vm_compute. reflexivity. Qed.
Example chunked_waits : forallb (fun n => match server_says strict EOpen (firstn n chunked_post) with SWait => true | _ => false end) (seq 0 (length chunked_post)) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** The method decides where a response ends (§6.3) *)
Definition ok3 : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 3"; []] ++ B "abc".
Example head_or_get ro :
  client_says ro EOpen (B "GET") ok3 = CRead (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] (B "abc") []) [] CKeep /\
  client_says ro EOpen (B "HEAD") ok3 = CRead (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] [] []) (B "abc") CKeep /\
  (forall n, Unowned Should (B "abc") n -> n = CStop).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intros n. apply unowned_should. reflexivity. Qed.

(** ** Content that ends with the connection (§8, §9.8) *)
Definition by_close : bytes := lines [B "HTTP/1.1 200 OK"; []] ++ B "ab".
Example three_ends ro :
  client_says ro EOpen (B "GET") by_close = CWait /\
  client_says ro EFin (B "GET") by_close = CRead (mkResponse (1, 1) 200 (B "OK") [] (B "ab") []) [] CClose /\
  client_says ro ELost (B "GET") by_close = CIncomplete /\ (forall r x c, ~ ClientSays ro ELost (B "GET") by_close (CRead r x c)).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros r x c H. inversion H as [? ? ? R| | | | |]; subst. destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (r' & c' & E & _). vm_compute in E. discriminate E.
Qed.

(** ** Decoding fails (§8): incomplete, and the last thing read *)
Definition bad_chunk : bytes := lines [B "HTTP/1.1 200 OK"; B "Transfer-Encoding: chunked"; []] ++ B "zz".
Example bad_chunk_incomplete ro v n : ClientSays ro EOpen (B "GET") bad_chunk v -> ClientThen (B "GET") bad_chunk v n -> v = CIncomplete /\ n = CStop.
Proof.
  intros H T. assert (CH : ChunkedHead ro (B "GET") bad_chunk).
  { exists 1, 200, (B "OK"), [(B "Transfer-Encoding", B "chunked")], (B "zz"), (B "chunked").
    split; [apply (rhead_exec_sound (rfloor ro) (S (length bad_chunk))); destruct ro; vm_compute; reflexivity|]. repeat (split; [vm_compute; congruence|]). reflexivity. }
  assert (V : v = CIncomplete).
  { inversion H as [r x' c R|_ N| | |_ (_ & _ & _ & _ & W) _|N _]; subst; try reflexivity; try congruence; exfalso.
    - destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (r' & c' & E & _). vm_compute in E. discriminate E.
    - apply W. exists 1, 200, (B "OK"), [(B "Transfer-Encoding", B "chunked")], (B "zz"). split; [apply (rhead_exec_sound rlenient (S (length bad_chunk))); vm_compute; reflexivity|].
      repeat (split; [vm_compute; congruence|]). apply CD_line; vm_compute; reflexivity.
  }
  subst v. split; [reflexivity|]. exact (incomplete_stops _ _ _ T).
Qed.

Lemma zz_not_dead v : v = lines [B "zz"] -> ~ ChunksDead v.
Proof.
  intros X D. assert (NL : next_line false v = LOk (B "zz") []) by (subst v; vm_compute; reflexivity).
  assert (SL : split_lf v <> None) by (subst v; vm_compute; discriminate). clear X.
  destruct D as [u S0 _|w c x1 hs ext E Sp P _ _|w c x1 hs ext d x2 E Sp P _ _ _]; [contradiction|..];
    rewrite NL in E; injection E as <- <-; vm_compute in Sp; injection Sp as <- <-; vm_compute in P; lia.
Qed.
(** The same line with its CRLF: [Response.RAllowed] lets the client wait,
    though nothing that comes can help; [ClientSays] does not. *)
Definition bad_line : bytes := bad_chunk ++ [CR; LF].
Example bad_line_no_wait ro : RAllowed ro false (B "GET") bad_line RNeedMore /\ ~ ClientSays ro EOpen (B "GET") bad_line CWait.
Proof.
  assert (H : RHead rlenient bad_line (1, 1) 200 (B "OK") [(B "Transfer-Encoding", B "chunked")] (lines [B "zz"])) by (apply (rhead_exec_sound rlenient (S (length bad_line))); vm_compute; reflexivity).
  split.
  - split; [reflexivity|]. split; [|split; [|split]].
    + intros (r & x' & c & R). apply (Resp_mono _ rlenient (rprofile_le_lenient _)) in R. destruct (spec_resp_complete _ _ _ _ _ _ _ R) as (r' & c' & E & _). vm_compute in E. discriminate E.
    + intros _. exists 1, 200, (B "OK"), [(B "Transfer-Encoding", B "chunked")], (lines [B "zz"]). split; [exact H|]. do 4 right.
      destruct (framing_exec (rp_base rlenient) 1 [(B "Transfer-Encoding", B "chunked")] []) as [[[b tr] f] x'|?| |] eqn:E; try (vm_compute in E; discriminate E).
      exists f. exact (proj2 (proj2 (proj2 (framing_exec_sound _ _ _ _ _ _ _ _ E)))).
    + intros D. exact (rhead_dead_not_ended _ D (rhead_ended _ _ _ _ _ _ _ H)).
    + intros (minor & st & rs & fs & x1 & H' & _ & _ & _ & _ & D).
      destruct (rhead_exec_complete _ _ _ _ _ _ _ H (S (length bad_line)) ltac:(lia)) as (f1 & E1 & _). destruct (rhead_exec_complete _ _ _ _ _ _ _ H' (S (length bad_line)) ltac:(lia)) as (f2 & E2 & _).
      rewrite E1 in E2. injection E2 as _ _ _ _ <-. exact (zz_not_dead _ eq_refl D).
  - intros W. apply client_no_wait in W as (_ & _ & _ & _ & _ & W). apply W. exists 1, 200, (B "OK"), [(B "Transfer-Encoding", B "chunked")], (lines [B "zz"]). split; [exact H|].
    do 4 (split; [vm_compute; congruence|]). apply (CO_line _ (B "zz") []); vm_compute; reflexivity.
Qed.

(** ** Two requests outstanding, one interim response (§9.2) *)
Definition q_of (m : bytes) : request := mkRequest m (B "/") (1, 1) [(B "Host", B "a")] [] [].
Definition two_answers : bytes := lines [B "HTTP/1.1 103 Early Hints"; []] ++ lines [B "HTTP/1.1 200 OK"; B "Content-Length: 3"; []] ++ ok3.
Example owners : exists r1 r2 r3, Answers RoleUA EOpen 0 [q_of (B "HEAD"); q_of (B "GET")] two_answers [(0, r1); (0, r2); (1, r3)] ([], CNext []) /\
  rsp_body r2 = [] /\ rsp_body r3 = B "abc".
Proof.
  exists (mkResponse (1, 1) 103 (B "Early Hints") [] [] []), (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] [] []), (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] (B "abc") []).
  split; [|split; reflexivity].
  eapply A_interim with (c := CKeep); [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
  eapply A_final; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|].
  eapply A_final; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|].
  apply A_here.
Qed.

(** ** HF-F57: the end of the connection does not mend an error

    A Content-Length that is no number: a user agent discards the
    response, a proxy answers 502, while the connection is open, when it
    has ended normally and when it was lost.  Beside it a response that is
    sound and short: incomplete at either end. *)
Definition bad_length : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: x"; []] ++ B "ab".
Definition short_length : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 5"; []] ++ B "ab".
Example bad_length_refused ro e v t : ClientSays ro e (B "GET") bad_length v -> ClientTells ro v t ->
  v = CRefuse /\ t = match ro with RoleUA => Discarded | RoleProxy => BadGateway end.
Proof.
  assert (K : Broken (B "GET") bad_length).
  { pose proof (rhead_exec_sound rlenient (S (length bad_length)) bad_length (1, 1) 200 (B "OK") [(B "Content-Length", B "x")] (B "ab") ltac:(vm_compute; reflexivity)) as H.
    apply (bad_length_broken _ _ _ _ _ _ _ H); [reflexivity|reflexivity|]. split; [reflexivity|]. split; [vm_compute; discriminate|]. intros (n & _ & F & _). apply Forall_inv in F. apply matchb_spec in F. vm_compute in F. discriminate F. }
  intros H T. split; [exact (end_keeps_error _ _ _ _ _ K H)|exact (broken_told _ _ _ _ _ _ K H T)].
Qed.
Example two_kinds ro :
  map (fun e => client_says ro e (B "GET") bad_length) [EOpen; EFin; ELost] = [CRefuse; CRefuse; CRefuse] /\
  map (fun e => client_says ro e (B "GET") short_length) [EOpen; EFin; ELost] = [CWait; CIncomplete; CIncomplete].
Proof. destruct ro; split; vm_compute; reflexivity. Qed.
Example dead_line_refused ro : map (fun e => client_says ro e (B "GET") (B "HTTX")) [EOpen; EFin; ELost] = [CRefuse; CRefuse; CRefuse].
Proof. destruct ro; vm_compute; reflexivity. Qed.

(** ** HF-F59: an interim response with "close"

    The client closes after that response, though its request has had no
    final one; without "close" it reads on. *)
Definition early_hints (l : list bytes) : bytes := lines (B "HTTP/1.1 103 Early Hints" :: l ++ [[]]).
Example interim_close ro e l n : Answers ro e 0 [q_of (B "GET")] (early_hints [B "Connection: close"] ++ ok3) l n ->
  length l <= 1 /\ (l <> [] -> n = ([q_of (B "GET")], CStop)).
Proof.
  assert (R0 : forall r x1 c, ClientSays ro e (B "GET") (early_hints [B "Connection: close"] ++ ok3) (CRead r x1 c) -> is_final (q_of (B "GET")) r = false /\ says_close (rsp_fields r) = true).
  { intros r x1 c H. inversion H as [? ? ? R| | | | |]; subst.
    pose proof (resp_exec_sound rlenient (finished e) 200 (B "GET") (early_hints [B "Connection: close"] ++ ok3)) as R1.
    destruct (rsp_one_cut _ _ _ _ _ _ (mkResponse (1, 1) 103 (B "Early Hints") [(B "Connection", B "close")] [] []) _ ok3 _ CClose R (R1 _ _ _ ltac:(destruct e; vm_compute; reflexivity))) as [_ V].
    rewrite (is_final_sim _ _ _ V), (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))). split; vm_compute; reflexivity. }
  intros A. inversion A as [|? ? ? ? ? ? ? ? ? R F C _|? ? ? ? ? ? ? R F C|? ? ? ? ? ? ? ? R F _|? ? ? ? ? ? ? ? R F _ _]; subst; cbn; try (destruct (R0 _ _ _ R); congruence); (split; [lia|congruence]).
Qed.
Example interim_open : exists r1 r2, Answers RoleUA EOpen 0 [q_of (B "GET")] (early_hints [] ++ ok3) [(0, r1); (0, r2)] ([], CNext []) /\ rsp_body r2 = B "abc".
Proof.
  exists (mkResponse (1, 1) 103 (B "Early Hints") [] [] []), (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] (B "abc") []). split; [|reflexivity].
  eapply A_interim with (c := CKeep); [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
  eapply A_final; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|apply A_here].
Qed.

(** May be used again, and is closed all the same: the choice of the
    client is not the choice of the server (§9.5). *)
Definition ok3_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] (B "abc") [].
Example may_but_closes : MayKeep (B "GET") ok3_r /\
  exists sn, Trip no_limits Should RoleUA (q_of (B "GET")) (ser (q_of (B "GET"))) [] EOpen (ser (q_of (B "GET"))) (Some (q_of (B "GET"))) [ok3_r] ok3 false sn [] EOpen ok3 [(0, ok3_r)] ([], CStop) /\ sn = Next [].
Proof.
  assert (R : forall c, c = CKeep \/ c = CClose -> Resp rstrict false (B "GET") ok3 ok3_r [] c).
  { intros c C. pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep ltac:(vm_compute; reflexivity)) as R. destruct C as [->| ->]; [exact R|exact (may_close _ _ _ _ _ _ R)]. }
  assert (U : RspOctets rstrict (B "GET") ok3 ok3_r CKeep).
  { destruct (proj1 (rsp_octets _ _ _ _ _ _) (R CKeep (or_introl eq_refl))) as (u & E & V). rewrite app_nil_r in E. subst u. exact V. }
  assert (V : ReqOctets strict (ser (q_of (B "GET"))) (q_of (B "GET")) false).
  { split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip (q_of (B "GET")) z ltac:(vm_compute; reflexivity)). }
  split; [apply (kept_may false _ ok3 _ []); exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (R CKeep (or_introl eq_refl)))|].
  exists (Next []). split; [|reflexivity]. constructor.
  - exists false. exact V.
  - exists []. reflexivity.
  - apply (SA_serve _ _ _ _ _ [] false _ _ _ CKeep); [| |reflexivity|intros _ E; discriminate E].
    + apply SS_read. pose proof (proj2 (octets_strict lenient_req _ _ _ V) []) as X. cbv beta in X. rewrite app_nil_r in X. exact X.
    + apply W_final; [exact U|reflexivity|discriminate].
  - exists []. reflexivity.
  - intros [E|E]; [discriminate E|reflexivity].
  - eapply A_last; [apply CS_read; exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (R CClose (or_intror eq_refl)))|vm_compute; reflexivity|discriminate|constructor].
Qed.

(** ** HF-F58: no response where the server sent none

    Half a request has come in.  A server that waits for the rest, or one
    that finds the connection ended and closes in silence, leaves the
    client without a response, whatever the client is ready to read. *)
Example nothing_sent lim lv ro q u y es xq got w d sn z ec xs seen left : Trip lim lv ro q u y es xq got [] w d sn z ec xs seen left ->
  seen = [] /\ xs = [] /\ z = [] /\ (got = None).
Proof.
  intros T. split; [exact (proj1 (not_answered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T))|]. destruct T as [_ _ A (b & Dn) Ov _]. pose proof (Ov (or_introl eq_refl)) as Z. subst z.
  inversion A as [? ? ? ? ? ? ? ? _ W _ _| | |]; subst; [destruct (wrote_some _ _ _ _ _ _ W eq_refl)|..]; symmetry in Dn; apply app_eq_nil in Dn as [-> _]; auto.
Qed.
