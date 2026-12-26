(** HF-R5. On two persistent connections, an origin answers early.
    Relay the first content octet before the second is received. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Response RRole HFContext HFUri
  HFOctets HFDecode HFGiven HFSend HFFlow HFFlowEx HFProxy HFSeq HFServerRead HFClientRead HFDuplexEx
  HFServerConn HFClientConn HFConn HFMultiEx HFExpect HFExpectEx HFExpectConn
  HFExpectConnEx HFProxyRunEx HFRoles HFInterleave HFInterleaveEx HFRelayFlow.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition src_hd := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 3"; []].
Definition dst_hd := lines [B "HTTP/1.1 200 OK"; B "Via:1.1 p"; B "Content-Length:3"; []].
Definition meth := B "POST".
Definition src_head : shead := (1,200,B "OK",rsp_fields ok3_r).
Definition dst_head : shead := (1,200,B "OK",rsp_fields HFProxyRunEx.r2).

Lemma send_three hd fs d :
  rhead_exec rstrict 200 hd = Ok ((1,1),200,B "OK",fs) [] ->
  field_values s_transfer_encoding fs = [] ->
  field_values s_content_length fs = [B "3"] ->
  length d <= 3 -> RspSent meth (1,200,B "OK",fs) (hd ++ d) d.
Proof.
  intros H T L D. apply rhead_exec_sound in H.
  destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & E & N & R). rewrite app_nil_r in E. subst u.
  exists hd,d. split; [reflexivity|]. split; [exact N|]. split; [exact R|].
  assert (A : Announces fs 3).
  { unfold Announces. rewrite L. split; [vm_compute; congruence|]. split.
    - constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
    - repeat constructor. }
  split.
  - right; right; right; right. exists false. destruct A as (N' & M & F).
    apply (FR_length _ _ _ 3); try assumption; rewrite L; vm_compute; lia.
  - assert (K : rsp_kind meth 200 fs = KCount).
    { unfold rsp_kind, coded_kind. rewrite T,L. reflexivity. }
    rewrite K. exact (PU_count _ _ _ A D).
Qed.

Lemma src_sent d : length d <= 3 -> RspSent meth src_head (src_hd ++ d) d.
Proof. apply send_three; vm_compute; reflexivity. Qed.
Lemma dst_sent d : length d <= 3 -> RspSent meth dst_head (dst_hd ++ d) d.
Proof. apply send_three; vm_compute; reflexivity. Qed.

Definition response_span := Span (ResponseFlow meth) 0 0.
Definition relay := stream pair_cfg [response_span] identity_flow (live pair_cfg).

Lemma first_byte : copied (ResponseFlow meth) (src_hd ++ B "a") (dst_hd ++ B "a").
Proof.
  pose proof (dst_sent (B "a") ltac:(cbn; lia)) as S.
  apply (proj2 (response_cut _ _ _ _ _ S)).
  exists src_head. apply rsp_sent_gives. apply src_sent. cbn; lia.
Qed.

Lemma too_soon : ~ copied (ResponseFlow meth) (src_hd ++ B "a") (dst_hd ++ B "ab").
Proof.
  intros C. destruct (proj1 (response_cut _ _ _ _ _ (dst_sent (B "ab") ltac:(cbn; lia))) C) as [h P].
  destruct (flow_bound _ _ _ _ _ [] _ _ (src_sent (B "a") ltac:(cbn; lia)) (eq_sym (app_nil_r _)) P) as [z E].
  discriminate E.
Qed.

Lemma no_reply a b : run pair_cfg a b -> s_out (writer a) = [] -> relay a b.
Proof.
  induction 1 as [R|a a' b H IH M A|a b b' H IH M A]; intros E.
  - apply begin_stream; [exact R|]. apply buffered_live. constructor; intros [|i]; discriminate.
  - assert (Z : s_out (writer a) = []).
    { destruct M as [|k s s' ss J S]; [exact E|].
      destruct (proj1 (sstep_out _ _ _ S)) as [z F]. cbn in E. rewrite E in F.
      exact (proj1 (app_eq_nil _ _ (eq_sym F))). }
    eapply down_step; [exact (IH Z)|exact M|exact (buffered_live _ _ _ A)|].
    intros f [<-|[]] N. exfalso. apply N. change (s_out (writer a') = s_out (writer a)). congruence.
  - eapply up_step; [exact (IH E)|exact M|exact (buffered_live _ _ _ A)|].
    intros f [<-|[]] N. contradiction N. reflexivity.
Qed.

Definition uk := written qe2 hde2.
Definition s1 := mkSconn hde2 hde2 EOpen [] Reading false 0 [] [] [] WOpen [].
Definition s2 := mkSconn hde2 hde2 EOpen [] (Bodying qe2) false 0 [] [] [] WOpen [].
Definition s3 := mkSconn hde2 hde2 EOpen [] (Bodying qe2) false 0 [] [] ok3 WOpen [(ok3_r,ok3)].
Definition s4 := mkSconn hde2 hde2 EOpen [] (Bodying qe2) false 0 [] (src_hd ++ B "a") (B "bc") WOpen [(ok3_r,ok3)].
Definition got_one := mkCconn (src_hd ++ B "a") (src_hd ++ B "a") EOpen [qe2] [qe2] [] hde2 (B "xy") MSend.
Definition partial := Pt got_one s4 [s3;s2;s1;sfresh].

Lemma receive_one : relay front partial.
Proof.
  assert (S1 : SStep oe sfresh s1) by exact (W_arrive oe sfresh hde2 eq_refl ltac:(discriminate)).
  assert (S2 : SStep oe s1 s2).
  { apply (W_pass oe s1 (Bodying qe2) hde2); [reflexivity|]. apply R1_head. exists []. split.
    - apply (head_loop_sound lenient_req 100). vm_compute; reflexivity.
    - repeat split; vm_compute; reflexivity. }
  assert (S3 : SStep oe s2 s3).
  { exact (W_early oe s2 qe2 ok3_r ok3 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u200
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). }
  assert (S4 : SStep oe s3 s4) by exact (W_write oe s3 (src_hd ++ B "a") (B "bc") eq_refl (or_introl eq_refl)).
  assert (U : KStep (cli (up pair_cfg)) uk got_one) by
    exact (K_arrive _ uk (src_hd ++ B "a") eq_refl ltac:(discriminate)).
  assert (step : forall s s' ss, SStep oe s s' -> s_all s' = hde2 ->
      s_log s' = s_log s -> s_end s = s_end s' -> EarlyDec dec_e s s' ->
      move (up pair_cfg) (Pt uk s ss) (Pt uk s' (s :: ss))).
  { intros s s' ss S X L End D. apply server_move; [apply J_server|exact S|apply quiet; exact L|exact D].
    - exact S.
    - rewrite X. exists []; symmetry; apply app_nil_r.
    - rewrite End. apply fin_same. }
  assert (D3 : EarlyDec dec_e s2 s3).
  { intros q r t M E _. injection M as <-. cbn in E. injection E as <- _. split; [reflexivity|left; reflexivity]. }
  unfold partial. eapply up_step with (b := Pt uk s4 [s3;s2;s1;sfresh]).
  2: { apply client_move. apply J_client; [exact U|exists []; symmetry; apply app_nil_r|apply fin_same]. }
  eapply up_step; [|exact (step _ _ _ S4 eq_refl eq_refl eq_refl ltac:(intros q r t H E; discriminate E))| |].
  eapply up_step; [|exact (step _ _ _ S3 eq_refl eq_refl eq_refl D3)| |].
  eapply up_step; [|exact (step _ _ _ S2 eq_refl eq_refl eq_refl ltac:(intros q r t; discriminate))| |].
  eapply up_step; [|exact (step _ _ _ S1 eq_refl eq_refl eq_refl ltac:(intros q r t; discriminate))| |].
  apply no_reply; [exact (proj1 expect_relay)|reflexivity].
  all: first [apply buffered_live; apply with_request; reflexivity | intros f [<-|[]] N; exfalso; apply N; reflexivity].
Qed.

Definition dst_r := HFProxyRunEx.r2.
Definition committed := mkSconn hde1 hde1 EOpen [] (Bodying qe1) false 0 [] [] t2 WOpen [(dst_r,t2)].
Definition wrote d tail := mkSconn hde1 hde1 EOpen [] (Bodying qe1) false 0 [] (dst_hd ++ d) tail WOpen [(dst_r,t2)].
Definition sending := Pt (reader front) committed (history front).
Definition sent d tail := Pt (reader front) (wrote d tail) (history sending).

Lemma prospective_more a b z : c_in (reader b) = (src_hd ++ B "a") ++ z ->
  c_sent (reader b) = [qe2] -> HFClientConn.c_wait (reader b) = [qe2] -> c_got (reader b) = [] ->
  s_mode (writer a) = Bodying qe1 -> s_log (writer a) = [] ->
  vgroups (writer a) = [[dst_r]] -> live pair_cfg a b.
Proof.
  intros X Q W Gt M L V. assert (O : observed a 0 qe1).
  { right. rewrite L. split; [reflexivity|exists (writer a); split; [left; reflexivity|rewrite L; auto]]. }
  constructor.
  - rewrite Q. intros [|[|j]] q N; try discriminate. injection N as <-.
    exists qe1. split; [exact O|]. intros rr. split; [reflexivity|exact fwd_ee].
  - rewrite V. intros [|[|i]] g [|[|h]] r G R; try discriminate; injection G as <-; try discriminate.
    injection R as <-. right. exists 0,0. split; [reflexivity|].
    unfold pending, c_owner. rewrite Q,W,Gt. do 3 (split; [reflexivity|]). exists qe1,qe2,[],ok3_r.
    split; [exact O|]. do 2 (split; [reflexivity|]). split.
    + rewrite X. apply rsp_part_more. exact (rsp_part_less _ _ _ [] (B "a") (rsp_sent_gives _ _ _ _ (src_sent (B "a") ltac:(cbn; lia)))).
    + split; [reflexivity|exact fwd200].
Qed.

Lemma prospective a : s_mode (writer a) = Bodying qe1 -> s_log (writer a) = [] ->
  vgroups (writer a) = [[dst_r]] -> live pair_cfg a partial.
Proof. apply (prospective_more _ _ []); reflexivity. Qed.

Lemma commit_partial : relay sending partial.
Proof.
  assert (S : SStep px parsed committed).
  { exact (W_early px parsed qe1 dst_r t2 CKeep false eq_refl eq_refl eq_refl eq_refl eq_refl u2
      ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). }
  eapply down_step; [exact receive_one| |apply prospective; reflexivity|].
  - apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|
      exact S|apply proxy_free; reflexivity|].
    intros q r t M E _. injection M as <-. cbn in E. injection E as <- _. split; [reflexivity|left; reflexivity].
  - intros f [<-|[]] N. exfalso. apply N. reflexivity.
Qed.

Lemma emit d tail : B "abc" = d ++ tail -> move (down pair_cfg) sending (sent d tail).
Proof.
  intros E. assert (S : SStep px committed (wrote d tail)).
  { apply (W_write px committed (dst_hd ++ d) tail); [|left; reflexivity].
    change (dst_hd ++ B "abc" = (dst_hd ++ d) ++ tail). rewrite E, app_assoc. reflexivity. }
  apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|
    exact S|apply proxy_free; reflexivity|].
  intros q r t M H. discriminate H.
Qed.

Theorem before_complete :
  relay (sent (B "a") (B "bc")) partial /\
  c_got (reader partial) = [] /\ s_left (writer partial) = B "bc" /\
  s_out (writer (sent (B "a") (B "bc"))) = dst_hd ++ B "a" /\
  ~ run pair_cfg (sent (B "a") (B "bc")) partial.
Proof.
  split.
  - eapply down_step; [exact commit_partial|exact (emit (B "a") (B "bc") eq_refl)|apply prospective; reflexivity|].
    intros f [<-|[]] _. exact first_byte.
  - do 3 (split; [reflexivity|]). intros R.
    destruct (proxy_source _ _ _ 0 [dst_r] 0 dst_r 0 0 R eq_refl eq_refl eq_refl eq_refl)
      as (_ & q & q' & u & _ & _ & N & _). discriminate N.
Qed.

Theorem second_waits :
  move (down pair_cfg) sending (sent (B "ab") (B "c")) /\
  live pair_cfg (sent (B "ab") (B "c")) partial /\
  ~ relay (sent (B "ab") (B "c")) partial.
Proof.
  split; [apply emit; reflexivity|]. split; [apply prospective; reflexivity|].
  intros R. exact (too_soon (streamed _ _ _ _ _ response_span R (or_introl eq_refl))).
Qed.

Definition first_out := sent (B "a") (B "bc").
Definition s5 := mkSconn hde2 hde2 EOpen [] (Bodying qe2) false 0 [] ok3 [] WOpen [(ok3_r,ok3)].
Definition got_all := mkCconn ok3 ok3 EOpen [qe2] [qe2] [] hde2 (B "xy") MSend.
Definition read_all := mkCconn ok3 [] EOpen [qe2] [] [(0,ok3_r)] hde2 (B "xy") MSend.
Definition upstream_done := Pt read_all s5 (history partial).
Definition downstream_done := Pt (reader front) (wrote (B "abc") []) (history first_out).

Lemma matched a : s_mode (writer a) = Bodying qe1 -> s_log (writer a) = [] ->
  vgroups (writer a) = [[dst_r]] -> aligned pair_cfg a upstream_done.
Proof.
  intros M L V. assert (O : observed a 0 qe1).
  { right. rewrite L. split; [reflexivity|exists (writer a); split; [left; reflexivity|rewrite L; auto]]. }
  constructor.
  - intros [|[|j]] q N; try discriminate. injection N as <-.
    exists qe1. split; [exact O|]. intros rr. split; [reflexivity|exact fwd_ee].
  - rewrite V. intros [|[|i]] g [|[|h]] r G R; try discriminate; injection G as <-; try discriminate.
    injection R as <-. split; [reflexivity|]. exists qe1,qe2,ok3_r.
    split; [exact O|]. do 3 (split; [reflexivity|]). exact fwd200.
Qed.

Lemma read_rest : relay first_out upstream_done.
Proof.
  assert (S : SStep oe s4 s5) by exact (W_write oe s4 (B "bc") [] eq_refl (or_introl eq_refl)).
  assert (K : KStep (cli (up pair_cfg)) got_one got_all) by
    exact (K_arrive _ got_one (B "bc") eq_refl ltac:(discriminate)).
  assert (R : KStep (cli (up pair_cfg)) got_all read_all).
  { apply (K_final _ got_all qe2 [] ok3_r [] CKeep); [left; reflexivity|reflexivity| |reflexivity].
    apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute; reflexivity. }
  eapply up_step with (b := Pt got_all s5 (history partial)).
  2: { apply client_move. apply J_client; [exact R|exists []; reflexivity|apply fin_same]. }
  2: { apply buffered_live. apply matched; reflexivity. }
  eapply up_step with (b := Pt got_one s5 (history partial)).
  2: { apply client_move. apply J_client; [exact K|exists []; reflexivity|apply fin_same]. }
  2: { apply (prospective_more _ _ (B "bc")); reflexivity. }
  eapply up_step; [exact (proj1 before_complete)| |apply (prospective_more _ _ []); reflexivity|].
  apply server_move; [apply J_server; [exact S|exists []; reflexivity|apply fin_same]|
      exact S|apply quiet; reflexivity|intros q r t M H; discriminate H].
  all: intros f [<-|[]] N; exfalso; apply N; reflexivity.
Qed.

Theorem finish_relay :
  relay downstream_done upstream_done /\ aligned pair_cfg downstream_done upstream_done /\
  c_got (reader upstream_done) = [(0,ok3_r)] /\ s_out (writer downstream_done) = t2.
Proof.
  assert (A : aligned pair_cfg downstream_done upstream_done) by (apply matched; reflexivity).
  split; [|exact (conj A (conj eq_refl eq_refl))].
  eapply down_step; [exact read_rest| |exact (buffered_live _ _ _ A)|].
  - assert (S : SStep px (writer first_out) (writer downstream_done)) by
      exact (W_write px (writer first_out) (B "bc") [] eq_refl (or_introl eq_refl)).
    apply server_move; [apply J_server; [exact S|exists []; reflexivity|apply fin_same]|
      exact S|apply quiet; reflexivity|intros q r t M H; discriminate H].
  - intros f [<-|[]] _.
    apply (proj2 (response_cut _ _ _ _ _ (dst_sent (B "abc") ltac:(cbn; lia)))).
    exists src_head. exact (rsp_sent_gives _ _ _ _ (src_sent (B "abc") ltac:(cbn; lia))).
Qed.

(** A request direction control. The proxy has selected an entire
    upstream plan but has received only its downstream header section. *)
Definition request_span := Span RequestFlow 0 0.
Definition qh q : qhead := (req_method q,req_target q,1,req_fields q).
Lemma send_two hd q d :
  head_loop strict 100 hd = Ok ((req_method q, req_target q, (1,1)), req_fields q) [] ->
  target_ok strict (req_method q) (req_target q) = true ->
  host_ok 1 (req_fields q) = true -> conn_noctl (req_fields q) = true ->
  req_kind (req_method q) (req_fields q) = KCount ->
  field_values s_transfer_encoding (req_fields q) = [] ->
  field_values s_content_length (req_fields q) = [B "2"] ->
  length d <= 2 -> ReqSent (qh q) (hd ++ d) d.
Proof.
  intros H T V O K F L D. apply head_loop_sound in H.
  destruct (head_cut _ _ _ _ _ H) as (u & E & N & R). rewrite app_nil_r in E. subst u.
  exists hd,d,false. split; [reflexivity|]. split; [exact N|]. split; [exact R|].
  split; [exact T|]. split; [exact V|]. split; [exact O|].
  assert (A : Announces (req_fields q) 2).
  { unfold Announces. rewrite L. split; [vm_compute; congruence|]. split.
    - constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
    - repeat constructor. }
  split.
  - destruct A as (N' & M & G). apply (FR_length _ _ _ 2); try assumption; rewrite L; vm_compute; lia.
  - rewrite K. exact (PU_count _ _ _ A D).
Qed.
Lemma req_in d : length d <= 2 -> ReqSent (qh qe1) (hde1 ++ d) d.
Proof. apply send_two; vm_compute; reflexivity. Qed.
Lemma req_out d : length d <= 2 -> ReqSent (qh qe2) (hde2 ++ d) d.
Proof. apply send_two; vm_compute; reflexivity. Qed.

Definition body_one := Pt (mkCconn [] [] EOpen [qe2] [qe2] [] (hde2 ++ B "x") (B "y") MSend) sfresh [].
Theorem request_waits :
  run pair_cfg front body_one /\
  ~ stream pair_cfg [request_span] identity_flow (aligned pair_cfg) front body_one.
Proof.
  split.
  - eapply upstream; [exact (proj1 expect_relay)| |apply with_request; reflexivity].
    apply client_move. apply J_client.
    + exact (K_write _ uk (B "x") (B "y") (or_introl eq_refl) eq_refl).
    + exists []; reflexivity.
    + apply fin_same.
  - intros S. pose proof (streamed _ _ _ _ _ request_span S (or_introl eq_refl)) as C.
    change (copied RequestFlow (hde1 ++ []) (hde2 ++ B "x")) in C.
    destruct (proj1 (request_cut _ _ _ _ (req_out (B "x") ltac:(cbn; lia))) C) as [h P].
    destruct (flow_request_bound _ _ _ _ [] _ _ (req_in [] ltac:(cbn; lia)) (eq_sym (app_nil_r _)) P) as [z E].
    discriminate E.
Qed.

Definition request_relay := stream pair_cfg [request_span] identity_flow (aligned pair_cfg).
Lemma head_only : request_relay front back.
Proof.
  eapply up_step; [|exact (write_head _ qe2 hde2)|apply with_request; reflexivity|].
  2: { intros f [<-|[]] _.
    change (copied RequestFlow (hde1 ++ []) (hde2 ++ [])).
    apply (proj2 (request_cut _ _ _ _ (req_out [] ltac:(cbn; lia)))).
    exists (qh qe1). exact (req_sent_gives _ _ _ (req_in [] ltac:(cbn; lia))). }
  eapply up_step; [|exact (queue (up pair_cfg) qe2 hde2 eq_refl eq_refl plane2)|apply with_request; reflexivity|].
  eapply down_step; [|exact parsed_head| |].
  eapply down_step; [|exact received| |].
  eapply down_step; [|exact (write_head _ qe1 hde1)| |].
  eapply down_step; [|exact (queue (down pair_cfg) qe1 hde1 eq_refl eq_refl plane1)| |].
  apply begin_stream; [repeat split; discriminate|].
  all: first [constructor; intros [|j]; discriminate | intros f [<-|[]] N; exfalso; apply N; reflexivity].
Qed.

Definition client_one := mkCconn [] [] EOpen [qe1] [qe1] [] (hde1 ++ B "x") (B "y") MSend.
Definition proxy_one := mkSconn (hde1 ++ B "x") (hde1 ++ B "x") EOpen [] (Bodying qe1) false 0 [] [] [] WOpen [].
Definition got_x := Pt client_one proxy_one (history front).

Lemma request_link a b : s_mode (writer a) = Bodying qe1 -> s_log (writer a) = [] ->
  vgroups (writer a) = [] -> c_sent (reader b) = [qe2] -> aligned pair_cfg a b.
Proof.
  intros M L V Q. constructor.
  - rewrite Q. intros [|[|j]] q N; try discriminate. injection N as <-. exists qe1. split.
    + right. rewrite L. split; [reflexivity|exists (writer a); split; [left; reflexivity|rewrite L; auto]].
    + intros rr. split; [reflexivity|exact fwd_ee].
  - rewrite V. intros [|i]; discriminate.
Qed.

Theorem request_progress : request_relay got_x body_one /\
  s_log (writer got_x) = [] /\ c_left (reader body_one) = B "y".
Proof.
  split; [|split; reflexivity].
  eapply up_step with (b := back).
  2: { apply client_move. apply J_client.
    - exact (K_write _ uk (B "x") (B "y") (or_introl eq_refl) eq_refl).
    - exists []; reflexivity.
    - apply fin_same. }
  2: { apply request_link; reflexivity. }
  2: { intros f [<-|[]] _.
    change (copied RequestFlow (hde1 ++ B "x") (hde2 ++ B "x")).
    apply (proj2 (request_cut _ _ _ _ (req_out (B "x") ltac:(cbn; lia)))).
    exists (qh qe1). exact (req_sent_gives _ _ _ (req_in (B "x") ltac:(cbn; lia))). }
  eapply down_step with (a := Pt client_one parsed (past front)).
  2: { assert (S : SStep px parsed proxy_one) by exact (W_arrive px parsed (B "x") eq_refl ltac:(discriminate)).
    apply server_move; [apply J_server; [exact S|exists []; reflexivity|apply fin_same]|
      exact S|apply proxy_free; reflexivity|intros q r t M E; discriminate E]. }
  2: { apply request_link; reflexivity. }
  eapply down_step; [exact head_only| |apply request_link; reflexivity|].
  { apply client_move. apply J_client.
  - exact (K_write _ (reader front) (B "x") (B "y") (or_introl eq_refl) eq_refl).
  - exists []; reflexivity.
  - apply fin_same. }
  all: intros f [<-|[]] N; exfalso; apply N; reflexivity.
Qed.

(** The first three data octets of a five-octet chunk can be sent as
    their own chunk. Neither the remaining data nor a zero chunk has
    arrived. This test is at the content layer, independent of Via. *)
Example resegment :
  copied RequestFlow (lines post ++ (lines [B "5"] ++ B "hel"))
    (lines post ++ lines [B "3"; B "hel"]).
Proof.
  assert (C : Chunks (lines [B "3"; B "hel"]) (B "hel")).
  { refine (CK_chunk (B "3") [] (B "hel") [] [] _ _ eq_refl _ CK_none);
      [apply matchb_spec; vm_compute; reflexivity..|cbn; lia]. }
  apply (proj2 (request_cut _ _ _ _ (proj2 (stream_request _ _ C)))).
  exists post_head. apply post_part. apply decoded_iff. exists []. vm_compute; reflexivity.
Qed.

Example changed_octet :
  ~ copied (ResponseFlow meth) (src_hd ++ B "a") (dst_hd ++ B "b").
Proof.
  intros C. destruct (proj1 (response_cut _ _ _ _ _ (dst_sent (B "b") ltac:(cbn; lia))) C) as [h P].
  destruct (flow_bound _ _ _ _ _ [] _ _ (src_sent (B "a") ltac:(cbn; lia)) (eq_sym (app_nil_r _)) P) as [z E].
  discriminate E.
Qed.
