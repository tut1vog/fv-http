(** * HF-III-A, on concrete octets (HF91 to HF100, HF-R1)

    Each example is an input on which one of the questions of this stage
    has an answer that is easy to get wrong. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole Server HFContext HFUri HFOctets HFWaits HFServerRead HFClientRead HFAssoc.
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
Theorem hf_r1 lv e y v : ServerSays lv e (bad_host ++ y) v -> v = SRefuse (Some 400) \/ exists st, v = SRefuse (Some st) /\ limit st.
Proof.
  assert (M : Must400 (bad_host ++ y)).
  { destruct bad_host_400 as (m & t & minor & fs & x1 & H & X). apply head_cut in H as (u & E & _ & G). exists m, t, minor, fs, (x1 ++ y). rewrite E, <- app_assoc. auto. }
  assert (N : forall q r c, ~ Req lenient_req (bad_host ++ y) q r c).
  { intros q r c R. destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _). rewrite (spec_prefix_reject lenient_req bad_host y 400) in E by (vm_compute; reflexivity). discriminate E. }
  intros H. inversion H as [q r c R|st [_ [B0 _]]|_ [[_ [W _]] _]|a _ _ B0 C|_ X]; subst.
  - destruct (N _ _ _ R).
  - destruct (B0 (or_introl M)) as [->|L]; [left; reflexivity|right; eauto].
  - exfalso. destruct M as (m & t & minor & fs & x1 & Hh & T & K). destruct (W (Dead.Head_ended strict _ _ _ _ Hh)) as (m' & t' & minor' & fs' & x1' & f & Hh' & _ & Ho & _ & F).
    destruct (head_one _ _ _ _ _ _ _ _ (head_strict_lenient _ _ _ _ Hh) Hh') as (E & V & _). injection E as <- <- <-.
    assert (HO : host_ok minor fs = true).
    { rewrite <- Ho. unfold host_ok. pose proof (field_values_sim s_host _ _ V) as U. rewrite (map_sq_length _ _ U), (map_sq_forallb _ _ _ (Cl_spfree _ nsp_host_value) U). reflexivity. }
    destruct K as [K|[_ K]]; [congruence|]. exact (faulty_not_framed _ _ _ _ _ V K F).
  - left. destruct a as [st|]; [destruct (B0 st eq_refl) as [_ X]; rewrite (X (or_introl M)); reflexivity|destruct (C eq_refl (or_introl M))].
  - discriminate X.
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
Example allowed_looser : Allowed bad_host (OReject 408) /\ ~ Refusal Lax bad_host 408.
Proof.
  split.
  - do 6 right. left. split; [reflexivity|]. intros (q & r & c & R). destruct (spec_complete _ _ _ _ _ R) as (q' & c' & E & _). vm_compute in E. discriminate E.
  - intros (_ & H & _). destruct (H (or_introl bad_host_400)) as [E|[E|[E|E]]]; discriminate E.
Qed.

(** ** §5.1: a space before the colon *)
Definition space_colon : bytes := lines [B "POST / HTTP/1.1"; B "Host: a"; B "Transfer-Encoding : chunked"; []; B "0"; []].
Example space_colon_400 lv e a : ServerSays lv e space_colon (SRefuse a) -> exists st, a = Some st /\ (st = 400 \/ limit st).
Proof.
  apply only_400. right. split.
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
  { inversion H as [r x' c R|_ N| | |_ (_ & _ & _ & _ & W) _|N]; subst; try reflexivity; try congruence; exfalso.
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
  eapply A_interim with (c := CKeep); [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|].
  eapply A_final; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|].
  eapply A_final; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|vm_compute; reflexivity|].
  apply A_here.
Qed.
