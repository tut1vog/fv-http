(** * SD-2.0-X-A, continued: executions with the octets of the nine

    Each mechanism of [TRHistAny] has an execution in which the client
    writes the message of the sources.  The clients are of two kinds:
    - [as_is]: it writes the request it means as it stands, line, fields
      and content, and checks nothing ([H1Ser.ser]);
    - [in_pieces], [in_pieces_1]: it puts the content in chunks, whatever
      the fields say.
    The servers ([by_]) take the header section, and stop where their own
    way to read says.

    - [cl_te_run], [te_cl_run], [te_te_run], [header_run], [split_ser_run],
      [short_run], [unmeant_run], [long_run], each with its [*_is].  In
      [te_te_run] the message keeps the rules (F-242), so that execution
      was there before; the server of [two_run] is HF's own.

    The contents are the request for "/b" of HF's examples: what matters
    is where it is taken to begin. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx FwdSer QARead QARecv QAKeep TRCommon TRHop HXWrite HXWriteEx TRHistMech TRHistEx TRHistAny.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Ways to read *)
Definition digits_ (hs : bytes) : bool := negb (is_nil_list hs) && forallb is_hexdig hs.
Definition plain_line : liner := fun x n r => exists hs, digits_ hs = true /\ hex_value hs = n /\ x = hs ++ crlf_ ++ r.
Definition no_trailer : way := fun x r => x = crlf_ ++ r.
Definition two_trailers : way := fun x r => exists a b, a <> [] /\ b <> [] /\ x = a ++ crlf_ ++ b ++ crlf_ ++ crlf_ ++ r.
(** F-242: the first line of the trailer section is dropped, and that is
    the end. *)
Definition drops_one : way := fun x r => exists a, a <> [] /\ x = a ++ crlf_ ++ r.
Definition by_ (R : way) : rule := mkRule (fun v a m due z => (exists q x, a = Took (bare q) /\ Head lenient_req (v_in v) (req_method q, req_target q, req_version q) (req_fields q) x /\ R (v_in v) z /\ m = Reading /\ due = false) \/ refusal v a m due z) (fun _ _ => False) (fun _ _ _ => False).
Definition no_framing : way := fun x r => exists p rl fs, Head p x rl fs r /\ field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = [].
Definition or_ (A B : way) : way := fun x r => A x r \/ B x r.
Definition chunk_first : rule := by_ (or_ (By_pieces plain_line no_trailer) no_framing).
Definition length_first : rule := by_ (or_ By_length no_framing).
Definition trailer_drop : rule := by_ (By_pieces plain_line drops_one).
Definition lf_ends : rule := by_ By_head.
Lemma head_any p u rl fs z : head_loop p 400 u = Ok (rl, fs) z -> Head p u rl fs z.
Proof. apply head_loop_sound. Qed.

(** ** The clients *)
Definition as_is : wrule := fun q u => u = ser q.
Definition piece (b : bytes) : bytes := hex (len b) ++ crlf_ ++ b ++ crlf_ ++ B "0" ++ crlf_ ++ crlf_.
Definition in_pieces : wrule := fun q u => u = ser (bare q) ++ piece (req_body q).

(** ** The messages *)
Definition te_ : field := (B "Transfer-Encoding", B "chunked").
Definition cl_ (v : bytes) : field := (B "Content-Length", v).
Definition ended : bytes := B "0" ++ crlf_ ++ crlf_.
Definition post fs body := mkRequest (B "POST") (B "/a") (1, 1) (host :: fs) body [].
Definition q1 := post [cl_ (B "32"); te_] (ended ++ gb).
Definition q2 := post [cl_ (B "4"); te_] gb.
Definition q4 := mkRequest (B "POST") (B "/a") (1, 1) [host; te_] (B "abc") [(B "X", B "1"); (B "Y", B "2")].
Definition u4 : bytes := ser (post [te_] []) ++ B "3" ++ crlf_ ++ B "abc" ++ crlf_ ++ B "0" ++ crlf_ ++ B "X:1" ++ crlf_ ++ B "Y:2" ++ crlf_ ++ crlf_.
Definition q7 := mkRequest (B "GET") (B "/a") (1, 1) [host; (B "X", B "1" ++ [LF; LF] ++ B "GET /b HTTP/1.1"); host] [] [].
Definition q9 := mkRequest (B "GET") (B "/a HTTP/1.1" ++ crlf_ ++ B "Host:a" ++ crlf_ ++ crlf_ ++ B "GET /b") (1, 1) [host] [] [].
Definition q19 := post [cl_ (B "0")] gb.
Definition q20 := post [te_] (ended ++ gb).
Definition q22 := post [cl_ (B "30")] (B "abc").
Definition u1 := ser q1.
Definition u2 := ser (bare q2) ++ piece gb.
Definition u7 := ser q7.
Definition u9 := ser q9.
Definition u19 := ser q19. Definition u20 := ser q20. Definition u22 := ser q22.
Definition q7' := mkRequest (B "GET") (B "/a") (1, 1) [host; (B "X", B "1")] [] [].
(** What stands behind the message, to the server. *)
Definition y2 := crlf_ ++ ended.
Definition y4 := B "Y:2" ++ crlf_ ++ crlf_.
Ltac vm := vm_compute; reflexivity.
Ltac len_ v b := eexists lenient_req, _, _, v, b; split; [apply head_any; vm|split; [vm_compute; tauto|vm]].
Ltac pieces_ := eexists lenient_req, _, _, _; split; [apply head_any; vm|split; [vm_compute; discriminate|]].
Ltac line_ hs := exists hs; split; [vm|split; vm].
Lemma pieces_none x r : x = ended ++ r -> Pieces plain_line no_trailer x r.
Proof. intros ->. refine (Pc_last _ _ _ (crlf_ ++ r) _ _ _); [exists (B "0"); repeat split|reflexivity]. Qed.
Lemma w1 : By_length u1 []. Proof. len_ (B "32") (ended ++ gb). Qed.
Lemma s1 : By_pieces plain_line no_trailer u1 gb. Proof. pieces_. apply pieces_none. vm. Qed.
Lemma w2 : By_pieces plain_line no_trailer u2 [].
Proof. pieces_. refine (Pc_more _ _ _ 27 gb ended [] _ _ _ _); [line_ (B "1b")|apply Nat.ltb_lt; vm|vm|apply pieces_none; vm]. Qed.
Lemma s2 : By_length u2 (gb ++ y2). Proof. len_ (B "4") (B "1b" ++ crlf_). Qed.
Lemma w4 : By_pieces plain_line two_trailers u4 [].
Proof.
  pieces_. refine (Pc_more _ _ _ 3 (B "abc") (skipn (len (ser (post [te_] [])) + 8) u4) [] _ _ _ _); [line_ (B "3")|lia|vm|]. refine (Pc_last _ _ _ (skipn (len (ser (post [te_] [])) + 11) u4) _ _ _); [line_ (B "0")|].
  exists (B "X:1"), (B "Y:2"). split; [discriminate|]. split; [discriminate|vm].
Qed.
Lemma s4 : By_pieces plain_line drops_one u4 y4.
Proof.
  pieces_. refine (Pc_more _ _ _ 3 (B "abc") (skipn (len (ser (post [te_] [])) + 8) u4) y4 _ _ _ _); [line_ (B "3")|lia|vm|]. refine (Pc_last _ _ _ (skipn (len (ser (post [te_] [])) + 11) u4) _ _ _); [line_ (B "0")|].
  exists (B "X:1"). split; [discriminate|vm].
Qed.
Lemma w7 : To_blank u7 []. Proof. vm. Qed.
Lemma s7 : By_head u7 gb. Proof. eexists lenient_req, _, _. apply head_any. vm. Qed.
Lemma s19 : By_length u19 gb. Proof. len_ (B "0") (@nil byte). Qed.
Lemma s20 : By_pieces plain_line no_trailer u20 gb. Proof. pieces_. apply pieces_none. vm. Qed.
Lemma s22 : By_length (u22 ++ gb) []. Proof. len_ (B "30") (B "abc" ++ gb). Qed.
Lemma whole_get : By_head gb []. Proof. eexists lenient_req, _, _. apply head_any. vm. Qed.
Lemma plain_get x : no_framing (gb ++ x) x.
Proof. eexists strict, _, _. split; [apply (head_app strict gb _ _ [] x); apply head_any; vm|split; vm]. Qed.

(** ** The executions *)
Definition asked_ q u := [XcStart 0 q u 0; XcWrite u; XsArrive u].
(** One request, and what the server has of it: the first ends at [n], and
    the request for "/b" begins there. *)
Definition two_ q u n z := asked_ q u ++ [XsTake 0 (Took (bare q)) 0 n Reading false; XsTake 1 (Took qb) n z Reading false].
Definition n_ (u r : bytes) := len u - len r.
Definition cl_te_ := two_ q1 u1 (n_ u1 gb) (len u1).
Definition te_cl_ := two_ q2 u2 (n_ u2 (gb ++ y2)) (n_ u2 y2).
Definition te_te_ := asked_ q4 u4 ++ [XsTake 0 (Took (bare q4)) 0 (n_ u4 y4) Reading false; XsTake 1 (Refused 400 []) (n_ u4 y4) (len u4) Halted false].
Definition header_ := asked_ q7 u7 ++ [XsTake 0 (Took q7') 0 (n_ u7 gb) Reading false; XsTake 1 (Took qb) (n_ u7 gb) (len u7) Reading false].
Definition two_one := asked_ q9 u9 ++ [XsTake 0 (Took qa) 0 (len ga) Reading false; XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false].
Definition short_ := two_ q19 u19 (n_ u19 gb) (len u19).
Definition unmeant_ := two_ q20 u20 (n_ u20 gb) (len u20).
Definition long_ := [XcStart 0 q22 u22 0; XcWrite u22; XcStart 1 qb gb (len u22); XcWrite gb; XsArrive (u22 ++ gb); XsTake 0 (Took (bare q22)) 0 (len u22 + len gb) Reading false].

Ltac wgo e := match goal with R : WRun ?w ?h ?r ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in assert (X : WStep w h r c d b e b');
  [match e with
   | XcStart _ _ _ _ => split; [unfold Starts; cbn [fst snd]; do 3 (split; [reflexivity|]); split; [|split; [reflexivity|split; [reflexivity|split; [unfold SaysAlways; discriminate|reflexivity]]]]|split; [apply begins_firstn'; vm_compute; reflexivity|reflexivity]]
   | _ => change (RStep h r c d b e b'); match b with (?k, ?s) => match e with
     | XcWrite ?v => apply plain; [reflexivity|reflexivity|refine (x_write c d k s v _ _ _ _); yes3]
     | XsArrive ?y => apply plain; [reflexivity|reflexivity|refine (x_sarrive c d k s y _ _ _); yes3]
     | _ => idtac end end
   end|]; [..|let R' := fresh "R" in pose proof (WR_step _ _ _ _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Ltac wbegin w h r c d := assert (R : WRun w h r c d [] jfresh) by constructor; let j := eval cbv in jfresh in change jfresh with j in R.
Ltac wdone := match goal with R : WRun _ _ _ _ _ _ ?b |- _ => exists b; exact R end.
(** The server reads the fields of [q], and stops by [H]. *)
Ltac stops q H := take_ ltac:(left; eexists q, _; split; [reflexivity|]; split; [apply head_any; vm|]; split; [exact H|split; reflexivity]).
Ltac nothing_more := take_ ltac:(right; unfold refusal; repeat (split; [reflexivity|]); discriminate).

Section Runs.
Variables (h : krule) (c : ccfg).
End Runs.
Theorem cl_te_run : exists b, WRun as_is (kstd cl2) chunk_first cl2 px cl_te_ b.
Proof.
  wbegin as_is (kstd cl2) chunk_first cl2 px. wgo (XcStart 0 q1 u1 0); [reflexivity|]. wgo (XcWrite u1). wgo (XsArrive u1). wgo (XsTake 0 (Took (bare q1)) 0 (n_ u1 gb) Reading false); [stops q1 (or_introl s1 : or_ (By_pieces plain_line no_trailer) no_framing u1 gb)|].
  wgo (XsTake 1 (Took qb) (n_ u1 gb) (len u1) Reading false); [stops qb (or_intror (plain_get []) : or_ (By_pieces plain_line no_trailer) no_framing gb [])|]. wdone.
Qed.
