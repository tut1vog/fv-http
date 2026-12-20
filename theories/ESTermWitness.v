(** * ES170 (file ESTermWitness): full HTTP byte-level runs, normal and incomplete

    [ESBytes] instantiated with real HTTP/1.1 on both sides
    ([ESTermRFC]'s [ht_*] instance): requests are [ReqFwd.qwrite]s, written
    by the RFC serialiser and committed by the RFC parser
    ([CompInst.spec_view_mr]); responses are written by [RSer.rser] and
    read by [Response.spec_resp] with the method of the request.

    [ht_run_head]: a HEAD and a GET, pipelined on one connection; the
    HEAD answer carries "Content-Length: 5" and no content, and the GET
    answer follows it.  Both requests are completed ([INVOblig.LDone]),
    each with its own response, read with its own method.
    [ht_run_close]: a GET answered with "Connection: close" while a second
    GET is pipelined behind it; the back end answers the second too, but
    the reader stops after the first: the first is completed, the second
    terminated ([LTerm]), its response left unread on the wire.
    [ht_run_eof]: a GET committed by the back end, which then closes
    without answering: the slot is drained ([ESTerm.Drained]), the request
    waits ([LWait]) and is unfinished; by [ESTerm.drained_run] the slot is
    never read again before it is opened again.
    [ht_run_interim]: a GET answered by "100 Continue" (read; the request
    is partial, [LPart]) and then by a 100 carrying "Connection: close":
    the reader stops and the request is terminated with two interim
    responses and no final one -- terminated, not completed.
    Model witnesses only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC.
Import ListNotations.

Local Abbreviation Q3 := (bytes * bytes * bytes)%type.
Local Abbreviation BSt := (BStep byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx).
Local Abbreviation BB := (bstate byte qwrite Q3 qwrite response byte bytes).
Local Abbreviation BI := (fun b : BB => b = binit byte qwrite Q3 qwrite 1 response byte bytes).
Local Abbreviation lstat := (blstat byte qwrite Q3 qwrite response byte bytes).

Definition f_host : field := (bytes_of_nats [72; 111; 115; 116], bytes_of_nats [97]).
Definition w_head : qwrite := mkQw hex (bytes_of_nats [72; 69; 65; 68]) (bytes_of_nats [47; 97]) [f_host] QLen [].
Definition w_get : qwrite := mkQw hex (bytes_of_nats [71; 69; 84]) (bytes_of_nats [47; 98]) [f_host] QLen [].

Lemma w_head_ok : qw_ok w_head.
Proof. split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]]. cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. split; reflexivity. Qed.
Lemma w_get_ok : qw_ok w_get.
Proof. split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]]. cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. split; reflexivity. Qed.

Definition r200 : response :=
  mkResponse (1, 1) 200 (bytes_of_nats [79; 75])
    [(bytes_of_nats [67;111;110;116;101;110;116;45;76;101;110;103;116;104], bytes_of_nats [50])] (bytes_of_nats [104; 105]) [].
Definition r100 : response := mkResponse (1, 1) 100 (bytes_of_nats [67; 111; 110; 116; 105; 110; 117; 101]) [] [] [].
Definition r100close : response :=
  mkResponse (1, 1) 100 (bytes_of_nats [67; 111; 110; 116; 105; 110; 117; 101])
    [(bytes_of_nats [67;111;110;110;101;99;116;105;111;110], bytes_of_nats [99;108;111;115;101])] [] [].

Lemma ok_rhead : rwok (qw_m w_head) rhead. Proof. split; vm_compute; reflexivity. Qed.
Lemma ok_r200 : rwok (qw_m w_get) r200. Proof. split; vm_compute; reflexivity. Qed.
Lemma ok_r200close : rwok (qw_m w_get) r200close. Proof. split; vm_compute; reflexivity. Qed.
Lemma ok_r100 : rwok (qw_m w_get) r100. Proof. split; vm_compute; reflexivity. Qed.
Lemma ok_r100close : rwok (qw_m w_get) r100close. Proof. split; vm_compute; reflexivity. Qed.

Ltac qsolve := repeat first [reflexivity | exact w_head_ok | exact w_get_ok | eapply SWrite | eapply SDeliver | eapply SReadAcc
                             | (vm_compute; reflexivity) | (cbn; lia)].
Tactic Notation "fn" hyp(H) tactic(t) :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|t]; cbn in H.
Ltac not_open := intros ? ?; discriminate.
Ltac not_disp := intros ? ? ?; discriminate.
Ltac not_in := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.
Ltac ureq c := eapply BSReq; [eapply FReq; [eapply VOther; [c|not_open|not_disp]|not_open]|not_open].
Ltac rdc := match goal with |- ?l = Some _ => let v := eval vm_compute in l in change l with v; reflexivity end.
Ltac open0 := eapply BSOpen; eapply FOpen; eapply VOpen with (k := 0); reflexivity.
Ltac disp0 gg := eapply BSReq; [eapply FReq; [eapply VDispatch with (k := 0) (g := gg); try reflexivity;
                  [not_in|intros g0 r0 Lt E0; first [lia|assert (g0 = 0) by lia; subst g0; cbn in E0; injection E0 as E0; discriminate E0]|qsolve]
                  |not_open]|not_open].
Ltac gen0 mm xx ok := eapply BSGen with (m := mm); [eapply FGen with (k := 0) (x := xx) (m := mm); try reflexivity; eapply VResp; reflexivity
                      |reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact ok].
Ltac read0 := eapply BSRead with (k := 0); [reflexivity|reflexivity|cbn; first [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity]|reflexivity|reflexivity|rdc
                |eapply FRead; eapply VRead with (k := 0); reflexivity].

(** ** HEAD, then GET *)
Theorem ht_run_head : exists b, Reach _ _ BI BSt b /\
  (exists x1 x2, b_dl _ _ _ _ _ _ _ b = [x1; x2] /\ rsp_sim x1 rhead /\ rsp_sim x2 r200) /\
  lstat b 0 = LDone /\ lstat b 1 = LDone /\ b_wire _ _ _ _ _ _ _ b 0 = [].
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_head))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  fn H (disp0 1).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_head ++ qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_head)); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (gen0 0 rhead ok_rhead).
  fn H (gen0 1 r200 ok_r200).
  fn H (eapply BSFlush with (k := 0) (n := 1000)).
  fn H read0.
  fn H read0.
  eexists. split; [exact H|].
  split; [eexists _, _; split; [reflexivity|split; unfold rsp_sim; repeat split; first [reflexivity | apply fs_sim_refl | (repeat constructor) | vm_compute; reflexivity]]|].
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|reflexivity]].
Qed.

(** ** "Connection: close" with a request pipelined behind *)
Theorem ht_run_close : exists b, Reach _ _ BI BSt b /\
  (exists x, b_dl _ _ _ _ _ _ _ b = [x] /\ rsp_sim x r200close) /\
  lstat b 0 = LDone /\ lstat b 1 = LTerm /\ b_stop _ _ _ _ _ _ _ b 0 = true /\ b_wire _ _ _ _ _ _ _ b 0 = rser r200.
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_get))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  fn H (disp0 1).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_get ++ qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (gen0 0 r200close ok_r200close).
  fn H (gen0 1 r200 ok_r200).
  fn H (eapply BSFlush with (k := 0) (n := 1000)).
  fn H read0.
  eexists. split; [exact H|].
  split; [eexists; split; [reflexivity|unfold rsp_sim; repeat split; first [reflexivity | apply fs_sim_refl | (repeat constructor) | vm_compute; reflexivity]]|].
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [reflexivity|vm_compute; reflexivity]]].
Qed.

(** ** The back end closes without answering *)
Theorem ht_run_eof : exists b, Reach _ _ BI BSt b /\
  Drained byte qwrite Q3 qwrite response byte bytes b 0 /\ lstat b 0 = LWait /\
  Unfinished _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ b)) 0 /\
  forall es b', BRun byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin byte bytes
                  ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx b es b' ->
    ~ In (BReq qwrite qwrite response (UEOpen qwrite qwrite 0)) es -> ~ In (BRead qwrite qwrite response 0) es.
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (eapply BSClose with (k := 0); reflexivity).
  eexists. split; [exact H|].
  match type of H with Reach _ _ _ _ ?s =>
    assert (D : Drained byte qwrite Q3 qwrite response byte bytes s 0) by (split; [reflexivity|split; reflexivity]) end.
  split; [exact D|split; [vm_compute; reflexivity|split]].
  - split; [cbn; lia|]. intros (d & I & _). exact I.
  - intros es b' Rn Ni. exact (proj2 (drained_run byte qwrite Q3 qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response rfin
                                       byte bytes ser_rfc rwok rcls rd_rfc ht_qctx ht_lctx rd_rfc_nil _ es b' 0 Rn Ni D)).
Qed.

(** ** Terminated after interim responses *)
Theorem ht_run_interim : exists b1 b2, Reach _ _ BI BSt b1 /\ BSt b1 (BRead qwrite qwrite response 0) b2 /\
  lstat b1 0 = LPart /\ lstat b2 0 = LTerm /\
  (exists x1 x2, b_dl _ _ _ _ _ _ _ b2 = [x1; x2] /\ rsp_sim x1 r100 /\ rsp_sim x2 r100close /\ rfin x1 = false /\ rfin x2 = false) /\
  ~ Completed _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ b2)) 0.
Proof.
  assert (H : Reach _ _ BI BSt (binit byte qwrite Q3 qwrite 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 w_get))).
  fn H open0.
  fn H (disp0 0).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ (length (qw_bytes w_get)))); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (qw_view w_get)); solve [qsolve])).
  fn H (gen0 0 r100 ok_r100).
  fn H (gen0 0 r100close ok_r100close).
  fn H (eapply BSFlush with (k := 0) (n := 1000)).
  fn H read0.
  match type of H with Reach _ _ _ _ ?s => exists s end.
  eexists. split; [exact H|]. split; [read0|].
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split]].
  - eexists _, _. split; [reflexivity|].
    split; [unfold rsp_sim; repeat split; first [reflexivity | apply fs_sim_refl | (repeat constructor) | vm_compute; reflexivity]|].
    split; [unfold rsp_sim; repeat split; first [reflexivity | apply fs_sim_refl | (repeat constructor) | vm_compute; reflexivity]|].
    split; reflexivity.
  - intros (d & I & F & _). cbn in I. destruct I as [<-|[<-|[]]]; cbn in F; discriminate F.
Qed.
