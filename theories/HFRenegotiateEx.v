(** The proxy generates its own offer, advertising just the second
    choice made on the downstream connection. Both peers switch. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Response H1Ser RSer Server HFContext
  HFUri HFSyntax HFStatus HFProxy HFAssoc HFOctets HFDuplex HFSwitch HFSwitchEx HFRenegotiate.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition active := mkPx (B "p") (fun _ => false) (fun _ => false) 10
  (fun _ => false) (fun n => bytes_eqb n s_upgrade)
  (fun n => if bytes_eqb n s_upgrade then [B "x-early"] else [])
  (fun _ _ => false) false None.
Definition local_fields : list field :=
  [(s_via_n,B "1.1 p");(s_connection,s_upgrade);(s_upgrade,B "x-early")].
Definition offer := mkRequest (B "GET") (B "/") (1,1)
  [(s_connection,s_upgrade);(s_upgrade,B "y, x-early");(s_host,B "a")] [] [].
Definition reoffer := mkRequest (B "GET") (B "/") (1,1)
  (local_fields ++ [(s_host,B "a")]) [] [].
Definition answer := mkResponse (1,1) 101 (B "Switching Protocols") local_fields [] [].

Lemma generated fs tail remade :
  conn_options fs = [s_upgrade] ->
  (tail = [] \/ tail = [(s_host,B "a")]) ->
  HopOk Should active remade fs (local_fields ++ tail).
Proof.
  intros E T. unfold HopOk. rewrite E. destruct T as [->| ->];
    (split; [change (forall o, In o [s_upgrade] -> px_own active o = true); intros o [<-|[]]; reflexivity|];
     split; [intros n [<-|[]] _; right; split; [reflexivity|left; left; reflexivity]|];
     intros n [<-|[<-|[<-|[<-|[<-|[]]]]]]; try (left; reflexivity);
     right; left; split; [reflexivity|left; left; reflexivity]).
Qed.

Lemma unchanged_fields fs v n :
  s_via_n <> n -> s_connection <> n -> s_upgrade <> n ->
  field_values n (local_fields ++ fs) =
  field_values n ((s_connection,s_upgrade)::(s_upgrade,v)::fs).
Proof.
  intros V C U. unfold local_fields, field_values.
  cbn [app filter fst].
  change (lower s_via_n) with s_via_n.
  change (lower s_connection) with s_connection.
  change (lower s_upgrade) with s_upgrade.
  rewrite (eqb_neq _ _ V), (eqb_neq _ _ C), (eqb_neq _ _ U). reflexivity.
Qed.

Lemma actual_request : FwdReq Should active offer reoffer.
Proof.
  constructor.
  - reflexivity.
  - intros H. discriminate.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros a H. discriminate.
  - intros. reflexivity.
  - intros _ [E|[]]. discriminate.
  - apply generated; [reflexivity|right; reflexivity].
  - left. reflexivity.
  - left. reflexivity.
  - intros n [_ [K [R _]]]. apply unchanged_fields; intros E; subst;
      solve [apply K; repeat (first [left; reflexivity|right]) | apply R; repeat (first [left; reflexivity|right])].
  - intros. reflexivity.
  - exists []. split; [apply VE_same|].
    exists (via_value (1,1) (px_name active)). split; [reflexivity|].
    exists None. apply own_member; reflexivity.
  - split; [intros; reflexivity|intros n F; discriminate].
  - intros. reflexivity.
  - apply no_trailers_ok.
Qed.

Lemma actual_response : FwdResp Should active (B "GET") r101 answer.
Proof.
  constructor.
  - reflexivity.
  - reflexivity.
  - left. reflexivity.
  - apply (generated _ []); [reflexivity|left; reflexivity].
  - intros n [_ [K [R _]]].
    assert (V : s_via_n <> n) by (intros E; subst; apply R; right; left; reflexivity).
    assert (C : s_connection <> n) by (intros E; subst; apply R; left; reflexivity).
    assert (U : s_upgrade <> n) by (intros E; subst; apply K; do 4 right; left; reflexivity).
    unfold field_values. cbn [answer r101 local_fields rsp_fields filter fst].
    change (lower s_via_n) with s_via_n.
    change (lower s_connection) with s_connection.
    change (lower s_upgrade) with s_upgrade.
    change (lower (B "Connection")) with s_connection.
    change (lower (B "Upgrade")) with s_upgrade.
    rewrite (eqb_neq _ _ V), (eqb_neq _ _ C), (eqb_neq _ _ U). reflexivity.
  - intros n [<-|[<-|[<-|[]]]] _; reflexivity.
  - intros n [<-|[<-|[]]]; left; reflexivity.
  - exists []. split; [apply VE_same|].
    exists (via_value (1,1) (px_name active)). split; [reflexivity|].
    exists None. apply own_member; reflexivity.
  - intros. reflexivity.
  - left. reflexivity.
  - intros H. contradiction.
  - left. reflexivity.
  - intros. left. reflexivity.
  - apply framed_bare; intros; reflexivity.
  - apply no_trailers_ok.
Qed.

Definition prefer_y (a b : bytes) := a = B "y" /\ b = B "x-early".

Lemma proto_x : ProtoOk (B "x-early").
Proof. split; [split; [discriminate|reflexivity]|exact I]. Qed.

Lemma one_protocol fs :
  field_values s_upgrade fs = [B "x-early"] -> named fs -> header fs.
Proof.
  intros E N _. split; [exact N|]. unfold protos. rewrite E.
  split; [discriminate|]. intros w [<-|[]]. exists [B "x-early"].
  split; [discriminate|]. exact (S_some _ _ _ _ [] proto_x (M_nil _ _)).
Qed.

Lemma invitation_down : invitation prefer_y offer.
Proof.
  split.
  - intros _. split; [left; reflexivity|]. split; [discriminate|].
    intros w H. change (In w [B "y, x-early"]) in H. destruct H as [<-|[]].
    exists [B "y";B "x-early"]. split; [discriminate|].
    apply (S_some _ _ (B "y") [B "x-early"] (B ", x-early")).
    + split; [split; [discriminate|reflexivity]|exact I].
    + exact (M_elem _ _ [] [SP] (B "x-early") [] [] (Forall_nil _)
        (Forall_cons SP eq_refl (Forall_nil _)) proto_x (M_nil _ _)).
  - change (ordered prefer_y [B "y";B "x-early"]).
    intros [|[|i]] [|[|j]] a b L A D; try lia; try discriminate; try (destruct j; discriminate).
    inversion A; inversion D; subst. intros [E _]. discriminate.
Qed.

Lemma invitation_up : invitation prefer_y reoffer.
Proof.
  split; [apply one_protocol; [reflexivity|left; reflexivity]|].
  change (ordered prefer_y [B "x-early"]). intros i [|[|j]]; intros; try lia; discriminate.
Qed.

Lemma accepted_x q r :
  snd (req_version q) = 1 -> expects_continue q = false ->
  In (B "x-early") (protos (req_fields q)) -> rsp_status r = 101 ->
  field_values s_upgrade (rsp_fields r) = [B "x-early"] -> named (rsp_fields r) ->
  accepted xp q [] r.
Proof.
  intros V E I T F N. constructor.
  - exact T.
  - exact (one_protocol _ F N).
  - unfold protos. rewrite F. discriminate.
  - intros i j a b L A D. exact (fun x => x).
  - unfold protos. rewrite F. intros u U. change (In u [B "x-early"]) in U.
    destruct U as [<-|[]]. split; [exact proto_x|].
    exists (B "x-early"). split; [unfold offered; rewrite V; exact I|split; reflexivity].
  - right. exact Logic.I.
  - congruence.
Qed.

Theorem two_hops :
  invitation prefer_y offer /\ FwdReq Should active offer reoffer /\
  invitation prefer_y reoffer /\ accepted xp reoffer [] r101 /\
  FwdResp Should active (B "GET") r101 answer /\ accepted xp offer [] answer /\
  protos (req_fields offer) <> protos (req_fields reoffer).
Proof.
  split; [exact invitation_down|]. split; [exact actual_request|].
  split; [exact invitation_up|]. split.
  - apply accepted_x; try reflexivity; left; reflexivity.
  - split; [exact actual_response|]. split; [|discriminate].
    apply accepted_x; try reflexivity; [right; left; reflexivity|left; reflexivity].
Qed.

Theorem wire_pair :
  ReqOctets strict (ser offer) offer false /\
  ReqOctets strict (ser reoffer) reoffer false /\
  RspOctets rstrict (B "GET") t101 r101 CTunnel /\
  RspOctets rstrict (B "GET") (rser answer) answer CTunnel.
Proof.
  split; [split; [discriminate|intros z; apply ser_roundtrip; vm_compute; reflexivity]|].
  split; [split; [discriminate|intros z; apply ser_roundtrip; vm_compute; reflexivity]|].
  split; [exact t101_octets|].
  pose proof (resp_exec_sound rstrict false 200 (B "GET") (rser answer)
    answer [] CTunnel ltac:(vm_compute; reflexivity)) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W).
  rewrite app_nil_r in E. rewrite E. exact W.
Qed.
