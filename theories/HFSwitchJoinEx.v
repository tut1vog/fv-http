(** Two end-to-end instantiations: explicit Upgrade on each hop and
    CONNECT to a second proxy. The next hop speaks H1 in both cases. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Response RRole H1Ser RSer Server
  HFContext HFUri HFProxy HFRequestFields HFOctets HFAssoc HFDuplex HFPersist
  HFSeq HFServerRead HFServerConn HFClientConn HFConn HFMultiEx HFExpectConn
  HFExpectConnEx HFProxyRunEx HFRoles HFInterleave HFRelayFlow HFPositions
  HFSwitch HFSwitchEx HFTunnelLink HFRenegotiate HFRenegotiateEx HFSwitchPath HFSwitchJoin.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition links (a : proxy) (s : scfg) :=
  Link (Line cl2 px dec_e BySent) (Line (mkCcfg RoleProxy true Should) s dec_e BySent)
    IProxy Should a kc (fun i => i) (fun i j => Relayed i j) (fun _ _ _ _ => False).

Definition upgraded := links active oe.
Definition ud := Plan offer (ser offer) answer (rser answer).
Definition uuplink := Plan reoffer (ser reoffer) r101 t101.

Lemma ready_down : ready (down upgraded) ud.
Proof.
  destruct wire_pair as [Q [_ [_ R]]]. destruct two_hops as [_ [_ [_ [_ [_ [A _]]]]]].
  constructor; try reflexivity; try (intros; reflexivity).
  - exact Q.
  - exact R.
  - intros N. exfalso. apply N. reflexivity.
  - exact (proj1 (upgrade_switch _ _ _ _ A ltac:(intros r [<-|[]]; split; reflexivity))).
Qed.

Lemma ready_up : ready (up upgraded) uuplink.
Proof.
  destruct wire_pair as [_ [Q [R _]]]. destruct two_hops as [_ [_ [_ [A _]]]].
  constructor; try reflexivity; try (intros; reflexivity).
  - exact Q.
  - exact R.
  - intros N. exfalso. apply N. reflexivity.
  - exact (proj1 (upgrade_switch _ _ _ _ A ltac:(intros r [<-|[]]; split; reflexivity))).
Qed.

Definition selects_x (a b : point) :=
  exists r t, s_said (writer a) = [[r]] /\ c_got (reader b) = [(0,t)] /\
    rsp_status r = 101 /\ rsp_status t = 101 /\
    protos (rsp_fields r) = [B "x-early"] /\ protos (rsp_fields t) = [B "x-early"].

Theorem upgrade_join :
  joined upgraded first_only (whole ud uuplink) selects_x (a8 ud) (a8 uuplink).
Proof.
  apply complete_pair; [repeat split; discriminate|reflexivity|reflexivity| | |exact ready_down|exact ready_up|].
  - intros rr. split; [reflexivity|exact actual_request].
  - split; [reflexivity|exact actual_response].
  - exists answer,r101. repeat split.
Qed.

Definition via_proxy := mkPx (B "p") (fun _ => true) (fun _ => false) 10
  (fun _ => false) (fun _ => false) (fun _ => []) (fun _ _ => false) false None.
Definition connect := links via_proxy px.
Definition sent_q := fwd (B "p") q_cn.
Definition sent_r := rfwd (B "p") s_CONNECT r200.
Definition cd := Plan q_cn cn sent_r (rser sent_r).
Definition cu := Plan sent_q (ser sent_q) r200 t200.

Lemma sent_q_ok : FwdReq Should via_proxy q_cn sent_q.
Proof. apply relay_req_ok; [reflexivity|vm_compute; reflexivity]. Qed.

Lemma sent_r_ok : FwdResp Should via_proxy s_CONNECT r200 sent_r.
Proof. apply relay_resp_ok; [reflexivity|intros; reflexivity|vm_compute; reflexivity]. Qed.

Lemma connect_down : ready (down connect) cd.
Proof.
  constructor; try reflexivity.
  - exact cn_octets.
  - change (RspOctets rstrict s_CONNECT (rser sent_r) sent_r CTunnel).
    pose proof (resp_exec_sound rstrict false 200 s_CONNECT (rser sent_r)
      sent_r [] CTunnel ltac:(vm_compute; reflexivity)) as R.
    destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (v & E & W).
    rewrite app_nil_r in E. rewrite E. exact W.
  - discriminate.
  - intros _ H. discriminate.
  - split; [intros r [<-|[]]; split; reflexivity|discriminate].
Qed.

Lemma connect_up : ready (up connect) cu.
Proof.
  constructor; try reflexivity.
  - split; [discriminate|intros z; apply ser_roundtrip; vm_compute; reflexivity].
  - exact t200_octets.
  - discriminate.
  - intros _ H. discriminate.
  - split; [intros r [<-|[]]; split; reflexivity|discriminate].
Qed.

Definition same_tunnel (a b : point) :=
  exists q q', s_log (writer a) = [Took q] /\ c_sent (reader b) = [q'] /\
    req_method q = s_CONNECT /\ req_method q' = s_CONNECT /\ req_target q = req_target q'.

Theorem connect_join :
  joined connect first_only (whole cd cu) same_tunnel (a8 cd) (a8 cu).
Proof.
  apply complete_pair; [repeat split; discriminate|reflexivity|reflexivity| | |exact connect_down|exact connect_up|].
  - intros rr. split; [reflexivity|exact sent_q_ok].
  - split; [reflexivity|exact sent_r_ok].
  - exists q_cn,sent_q. repeat split.
Qed.

Example both_anchors :
  bridge (down connect) (up connect) loose loose (lift (a8 cd)) (lift (a8 cu)) tfresh /\
  bridge (down upgraded) (up upgraded) loose loose (lift (a8 ud)) (lift (a8 uuplink)) tfresh.
Proof.
  split; [exact (start_bridge _ _ _ _ _ _ connect_join eq_refl eq_refl)|
          exact (start_bridge _ _ _ _ _ _ upgrade_join eq_refl eq_refl)].
Qed.
