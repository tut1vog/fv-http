(** * SD-2.0-X-A, continued: executions with the octets of the nine

    Each mechanism of [TRHistAny] has an execution in which the client
    writes the message of the sources.  The clients are of two kinds:
    - [as_is]: it writes the request it means as it stands, line, fields
      and content, and checks nothing ([H1Ser.ser]);
    - [in_pieces], [in_pieces_1]: it puts the content in chunks, whatever
      the fields say.
    The servers ([by_]) take the header section, and stop where their own
    way to read says.

    - [cl_te_run], [te_cl_run], [te_te_run], [header_run], [two_run],
      [short_run], [unmeant_run], [long_run], [early_run] (PH-06), each with its [*_is].  In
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
(** The same, after it has read the header section by itself. *)
Definition length_later : rule := mkRule (r_take length_first) (fun v q => v_in v <> [] /\ exists x, Head lenient_req (v_in v) (req_method q, req_target q, req_version q) (req_fields q) x) (fun _ _ _ => False).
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
(** The names as HTTP/2 has them: see [TRHistAnyH2]. *)
Definition q19 := post [(B "content-length", B "0")] gb.
Definition q20 := post [(B "transfer-encoding", B "chunked")] (ended ++ gb).
Definition q22 := post [(B "content-length", B "30")] (B "abc").
Definition u1 := ser q1.
Definition u2 := ser (bare q2) ++ piece gb.
Definition u7 := ser q7.
Definition u9 := ser q9.
Definition u19 := ser q19. Definition u20 := ser q20. Definition u22 := ser q22.
Definition q7' := mkRequest (B "GET") (B "/a") (1, 1) [host; (B "X", B "1")] [] [].
Definition q6 := mkRequest (B "GET") (B "/a") (1, 1) [host; cl_ (B "27")] [] [].
Definition u6 := ser q6.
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
Lemma s6 : By_length (u6 ++ gb) []. Proof. len_ (B "27") gb. Qed.
Lemma whole_get : By_head gb []. Proof. eexists lenient_req, _, _. apply head_any. vm. Qed.
Lemma next_end : no_framing gb [].
Proof. eexists lenient_req, _, _. split; [apply head_any; vm|split; vm]. Qed.
Lemma next_y2 : no_framing (gb ++ y2) y2.
Proof. eexists lenient_req, _, _. split; [apply head_any; vm|split; vm]. Qed.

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

Theorem cl_te_run : exists b, WRun as_is (kstd cl2) chunk_first cl2 px cl_te_ b.
Proof.
  unfold cl_te_. wbegin as_is (kstd cl2) chunk_first cl2 px. wgo (XcStart 0 q1 u1 0); [reflexivity|]. wgo (XcWrite u1). wgo (XsArrive u1). wgo (XsTake 0 (Took (bare q1)) 0 (n_ u1 gb) Reading false); [stops q1 (or_introl s1 : or_ (By_pieces plain_line no_trailer) no_framing u1 gb)|].
  wgo (XsTake 1 (Took qb) (n_ u1 gb) (len u1) Reading false); [stops qb (or_intror next_end : or_ (By_pieces plain_line no_trailer) no_framing gb [])|]. wdone.
Qed.
Theorem te_cl_run : exists b, WRun in_pieces (kstd cl2) length_first cl2 px te_cl_ b.
Proof.
  unfold te_cl_. wbegin in_pieces (kstd cl2) length_first cl2 px. wgo (XcStart 0 q2 u2 0); [reflexivity|]. wgo (XcWrite u2). wgo (XsArrive u2). wgo (XsTake 0 (Took (bare q2)) 0 (n_ u2 (gb ++ y2)) Reading false); [stops q2 (or_introl s2 : or_ By_length no_framing u2 (gb ++ y2))|].
  wgo (XsTake 1 (Took qb) (n_ u2 (gb ++ y2)) (n_ u2 y2) Reading false); [stops qb (or_intror next_y2 : or_ By_length no_framing (gb ++ y2) y2)|]. wdone.
Qed.
Theorem te_te_run : exists b, WRun strictly (kstd cl2) trailer_drop cl2 px te_te_ b.
Proof.
  unfold te_te_. wbegin strictly (kstd cl2) trailer_drop cl2 px. wgo (XcStart 0 q4 u4 0); [exists false; apply req_text; vm|]. wgo (XcWrite u4). wgo (XsArrive u4). wgo (XsTake 0 (Took (bare q4)) 0 (n_ u4 y4) Reading false); [stops q4 s4|]. wgo (XsTake 1 (Refused 400 []) (n_ u4 y4) (len u4) Halted false); [nothing_more|]. wdone.
Qed.
Theorem header_run : exists b, WRun as_is (kstd cl2) lf_ends cl2 px header_ b.
Proof.
  unfold header_. wbegin as_is (kstd cl2) lf_ends cl2 px. wgo (XcStart 0 q7 u7 0); [reflexivity|]. wgo (XcWrite u7). wgo (XsArrive u7). wgo (XsTake 0 (Took q7') 0 (n_ u7 gb) Reading false); [stops q7' s7|]. wgo (XsTake 1 (Took qb) (n_ u7 gb) (len u7) Reading false); [stops qb whole_get|]. wdone.
Qed.
Theorem two_run : exists b, WRun as_is (kstd cl2) (std px) cl2 px two_one b.
Proof.
  unfold two_one. wbegin as_is (kstd cl2) (std px) cl2 px. wgo (XcStart 0 q9 u9 0); [reflexivity|]. wgo (XcWrite u9). wgo (XsArrive u9). wgo (XsTake 0 (Took qa) 0 (len ga) Reading false); [serves qa|]. wgo (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false); [serves qb|]. wdone.
Qed.
(** The four that begin with HTTP/2 are written by an intermediary: [cx]. *)
Theorem two_up : exists b, WRun as_is (kstd cx) (std px) cx px two_one b.
Proof.
  unfold two_one. wbegin as_is (kstd cx) (std px) cx px. wgo (XcStart 0 q9 u9 0); [reflexivity|]. wgo (XcWrite u9). wgo (XsArrive u9). wgo (XsTake 0 (Took qa) 0 (len ga) Reading false); [serves qa|]. wgo (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false); [serves qb|]. wdone.
Qed.
Theorem short_run : exists b, WRun as_is (kstd cx) length_first cx px short_ b.
Proof.
  unfold short_. wbegin as_is (kstd cx) length_first cx px. wgo (XcStart 0 q19 u19 0); [reflexivity|]. wgo (XcWrite u19). wgo (XsArrive u19). wgo (XsTake 0 (Took (bare q19)) 0 (n_ u19 gb) Reading false); [stops q19 (or_introl s19 : or_ By_length no_framing u19 gb)|].
  wgo (XsTake 1 (Took qb) (n_ u19 gb) (len u19) Reading false); [stops qb (or_intror next_end : or_ By_length no_framing gb [])|]. wdone.
Qed.
Theorem unmeant_run : exists b, WRun as_is (kstd cx) chunk_first cx px unmeant_ b.
Proof.
  unfold unmeant_. wbegin as_is (kstd cx) chunk_first cx px. wgo (XcStart 0 q20 u20 0); [reflexivity|]. wgo (XcWrite u20). wgo (XsArrive u20). wgo (XsTake 0 (Took (bare q20)) 0 (n_ u20 gb) Reading false); [stops q20 (or_introl s20 : or_ (By_pieces plain_line no_trailer) no_framing u20 gb)|].
  wgo (XsTake 1 (Took qb) (n_ u20 gb) (len u20) Reading false); [stops qb (or_intror next_end : or_ (By_pieces plain_line no_trailer) no_framing gb [])|]. wdone.
Qed.
Theorem long_run : exists b, WRun as_is (kstd cx) length_first cx px long_ b.
Proof.
  unfold long_. wbegin as_is (kstd cx) length_first cx px. wgo (XcStart 0 q22 u22 0); [reflexivity|]. wgo (XcWrite u22). wgo (XcStart 1 qb gb (len u22)); [reflexivity|]. wgo (XcWrite gb). wgo (XsArrive (u22 ++ gb)).
  wgo (XsTake 0 (Took (bare q22)) 0 (len u22 + len gb) Reading false); [stops q22 (or_introl s22 : or_ By_length no_framing (u22 ++ gb) [])|]. wdone.
Qed.
Definition early_ := [XcStart 0 q6 u6 0; XcWrite u6; XsArrive u6; XsHead 0 q6; XsEarly o1 false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend; XcStart 1 qb gb (len u6); XcWrite gb; XsArrive gb; XsTake 0 (Took (bare q6)) 0 (len u6 + len gb) Reading false].
Theorem early_run : exists b, WRun as_is (kstd cl2) length_later cl2 px early_ b.
Proof.
  pose proof ok3_text as Ok. unfold early_. wbegin as_is (kstd cl2) length_later cl2 px. wgo (XcStart 0 q6 u6 0); [reflexivity|]. wgo (XcWrite u6). wgo (XsArrive u6).
  wgo (XsHead 0 q6); [match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_head h r c d k s q6 _ _ _ _); [reflexivity|reflexivity|split; [discriminate|eexists; apply head_any; vm]|apply begins_firstn'; vm] end|].
  wgo (XsEarly o1 false).
  { apply plain; [reflexivity|reflexivity|]. split; [split; [|split; [apply begins_firstn'; vm|exact (fin_same _ _ _ _)]]|split; [reflexivity|]].
    - do 4 (split; [reflexivity|]). exists q6, CKeep. split; [reflexivity|]. split; [exact ok3_text|]. split; [discriminate|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|intros E; discriminate E].
    - do 5 (split; [reflexivity|]). exists q6. split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ ok3_text (Cut_nil _)). }
  wgo (XsWrite ok3); [apply plain; [reflexivity|reflexivity|match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_swrite c d k s ok3 _ _ _ _); yes3 end]|].
  wgo (XcArrive ok3); [apply plain; [reflexivity|reflexivity|match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_arrive c d k s ok3 _ _ _); yes3 end]|].
  wgo (XcRead 0 ok3_r 0 (len ok3) true MSend); [hears q6 CKeep (@nil byte) ltac:(cbn [kr_read kstd c_end c_in]; exact (ok3_reads _ []))|].
  wgo (XcStart 1 qb gb (len u6)); [reflexivity|]. wgo (XcWrite gb). wgo (XsArrive gb). wgo (XsTake 0 (Took (bare q6)) 0 (len u6 + len gb) Reading false); [stops q6 (or_introl s6 : or_ By_length no_framing (u6 ++ gb) [])|]. wdone.
Qed.

(** ** Each is its mechanism *)
Ltac ltv := apply Nat.ltb_lt; vm.
(** [r]: what is behind the message to the server, which has it by [H]. *)
Ltac ends_ n r H tk := exists n, r; split; [split; [now left|]; eexists 0, _, _, _; tk|]; split; [exact H|]; split; [discriminate|]; split; [ltv|apply Nat.eqb_neq; vm].
Ltac third := do 3 right; now left.
Theorem cl_te_is : M_cl_te cl_te_.
Proof. exists (mkQinst 0 q1 u1 0), plain_line, no_trailer. split; [discriminate|]. split; [discriminate|]. split; [exact w1|]. ends_ (n_ u1 gb) gb s1 third. Qed.
Theorem te_cl_is : M_te_cl te_cl_.
Proof. exists (mkQinst 0 q2 u2 0), plain_line, no_trailer, By_length. split; [discriminate|]. split; [now left|]. split; [exact w2|]. ends_ (n_ u2 (gb ++ y2)) (gb ++ y2) s2 third. Qed.
Theorem te_te_is : M_te_te te_te_.
Proof. exists (mkQinst 0 q4 u4 0), plain_line, two_trailers, plain_line, drops_one. split; [discriminate|]. split; [exact w4|]. ends_ (n_ u4 y4) y4 s4 third. Qed.
Theorem header_is : M_header header_.
Proof. exists (mkQinst 0 q7 u7 0). split; [exact w7|]. ends_ (n_ u7 gb) gb s7 third. Qed.
Theorem short_is : M_length_short short_.
Proof.
  exists (mkQinst 0 q19 u19 0). split; [discriminate|]. split; [split; [reflexivity|]; ends_ (n_ u19 gb) gb s19 third|]. exists (n_ u19 gb). split; [split; [now left|]; eexists 0, _, _, _; third|ltv].
Qed.
Theorem unmeant_is : M_pieces_unmeant unmeant_.
Proof. exists (mkQinst 0 q20 u20 0), plain_line, no_trailer. split; [discriminate|]. split; [reflexivity|]. ends_ (n_ u20 gb) gb s20 third. Qed.
Theorem long_is : M_length_long long_.
Proof.
  exists (mkQinst 0 q22 u22 0), (mkQinst 1 qb gb (len u22)), (len u22 + len gb). split; [discriminate|]. split; [split; [reflexivity|]; ends_ (len u22 + len gb) (@nil byte) s22 ltac:(do 5 right; now left)|].
  split; [split; [now left|]; eexists 0, _, _, _; do 5 right; now left|]. split; [right; now left|]. split; [reflexivity|ltv].
Qed.
Theorem early_is : M_early early_.
Proof.
  exists (mkQinst 0 q6 u6 0), (mkQinst 1 qb gb (len u6)), (len u6 + len gb), (firstn 8 early_), (skipn 8 early_), o1, false. split; [reflexivity|]. split; [discriminate|]. split; [split; [reflexivity|]; ends_ (len u6 + len gb) (@nil byte) s6 ltac:(do 11 right; now left)|].
  split; [split; [now left|]; eexists 0, _, _, _; do 11 right; now left|]. split; [reflexivity|]. split; [now left|]. split; [do 4 right; now left|]. split; [now left|]. split; [reflexivity|ltv].
Qed.
Theorem two_is : M_two_in_one two_one.
Proof.
  exists (mkQinst 0 q9 u9 0), ga, gb, qa, qb, 0, 1, Reading, Reading, false, false, false, false. split; [now left|]. split; [vm|]. split; [exact ta_text|]. split; [exact tb_text|]. split; [do 3 right; now left|do 4 right; now left].
Qed.
