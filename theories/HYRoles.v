(** Role-specific obligations over the actual local traces. The direct
    H2 trace starts at the first stream in a default-window session. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFContext HFOctets
 HFGiven HFServerConn HFClientConn HFConn HFDuplexEx HFSeq HFMultiEx HFExpect HFProxyRun HFProxyRunEx
 HFXRun HFXInst HFXPairEx HXPledge HXOrder HXOrderEx HFH2Fields HFH2Frames HFH2Message
 HFH2Examples HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFYLocal HFYHead HFYWire2
 HYDirect3 HYStream3 HYJoint HFH2DebtHistory.
From FvHttp Require HFH3Audit HYRows HFXProxy HFXH2Front HFXH2PairEx HY408Joint.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Definition opened x := match x with
 | Some (i,Msg (Fields (Headers _) _)) => [Opens i] | _ => [] end.
Definition debt who t := flat_map (fun e => match e with
 | WSay w _ p _ x => if is_end w who then
    (match w with Client => opened x | Server => [] end) ++ [Frame Out (pc_head p) (pc_load p)] else []
 | WRead w _ p _ x _ => if is_end w who then
    (match w with Server => opened x | Client => [] end) ++ [Frame In_ (pc_head p) (pc_load p)] else []
 | _ => [] end) t.
Definition allows w t := sender_complies fresh (debt w t).
Lemma initial_ok : sane fresh.
Proof. split; [intros i;vm_compute;split;intros;congruence|split;[cbn;lia|apply incl_refl]]. Qed.
Lemma flow : allows Client normal2 /\ allows Server normal2.
Proof. split;split;try exact initial_ok;split;vm_compute;discriminate. Qed.
Definition writes2 t :=
  events_of (said_units Client 1 t) = [Head false (ask_ (B "POST")); Chunk true [x61]] /\
  HFH2Fields.send base (Request (B "POST")) (ask_ (B "POST")) /\
  events_of (said_units Server 1 t) = answer2 /\
  HFH2Fields.send base (Response 200) h200.
Lemma sent2 : writes2 normal2.
Proof.
  split;[reflexivity|]. split.
  - split; [exact post_valid|]. split;[|exact I].
    repeat (constructor;[split;apply matchb_spec;reflexivity|]). constructor.
  - split;[reflexivity|]. split;[exact (proj1 answer2_valid)|].
    split; [constructor;[split;apply matchb_spec;reflexivity|constructor]|lia].
Qed.

(** Configuration is supplied once per connection, with a half-open
    validity window. The event lookup derives the connection, stream,
    message and position. Equal bytes are deliberately not a key. *)
Record stamp := At { link : nat; lane : nat; ordinal : nat; instant : nat }.
Record lease := Lease { provider : nat; target : stamp; first : nat; until : nat }.
Definition usable who (s : stamp) l :=
  provider l = who /\ target l = s /\ first l <= instant s < until l.
Theorem cannot_borrow w s t l :
  usable w s l -> usable w t l -> link s = link t /\ lane s = lane t /\
  ordinal s = ordinal t /\ instant s = instant t.
Proof. intros [_ [E _]] [_ [F _]]. rewrite <- E,<- F. auto. Qed.
Definition live_for s := Lease 7 s 0 25.
Definition bridge := HFXH2Front.h2_front lim top.
Definition upstream (t : list (HFXProxy.pev bridge)) k c l :=
  usable 7 (At c 0 0 k) l /\
  nth_error t k = Some (@HFXProxy.PUp bridge c (XsAnswer 0 [x0] false)).
Definition gw n := HFXH2PairEx.story n.
Definition left_token := live_for (At 0 0 0 16).
Theorem two_links n :
  upstream (gw n) 16 0 left_token /\
  upstream (gw n) 24 1 (live_for (At 1 0 0 24)) /\
  ~upstream (gw n) 24 1 left_token /\
  ~upstream (gw n) 16 1 left_token /\
  ~upstream (gw n) 15 0 left_token.
Proof.
  split;[split;[split;[reflexivity|split;[reflexivity|vm_compute;lia]]|reflexivity]|].
  split;[split;[split;[reflexivity|split;[reflexivity|vm_compute;lia]]|reflexivity]|].
  repeat split;intros [[_ [E _]] _];discriminate.
Qed.

Definition grant3 j i n l := usable 7 (At 2 i 0 n) l /\
  exists d, handled (pair j) n i d.
Definition checked := fun v role strength how r =>
  slice v role strength how r /\
  match r with
  | H1 t => exists x, HFXRun.XRun cl2 origin2 (HXOrder.wire t) x
  | H2 t => writes2 t /\ allows Client t /\ allows Server t
  | H3 t p => exists j, t = pair j /\ p = serve j /\
      HFH3Audit.completed_set (HYRows.server j) (HYRows.client j)
        HFH3Fields.unextended HFH3Examples.no_hop HFH3Examples.no_extra HYRows.none (HYRows.rows t) /\
      grant3 j 4 8 (Lease 7 (At 2 4 0 8) 7 9) /\ grant3 j 0 9 (Lease 7 (At 2 0 0 9) 8 10)
  | Idle t => match how with Timeout a b => HY408Joint.entry a b t | _ => False end
  | Relay s => PSettled kp p1 p2 s /\ cw (up s) <> [] /\ BodySent p2 (up s)
  | Convert t => exists n, n < 2 /\ t = gw n /\
      upstream t 16 0 left_token /\ upstream t 24 1 (live_for (At 1 0 0 24))
  end.
Definition joint v r := checked v UserAgent Must Direct r /\ checked v Origin Must Direct r.
Theorem direct :
  joint V1 (H1 alike_own) /\ joint V2 (H2 normal2) /\ joint V3 (H3 (pair 0) (serve 0)).
Proof.
  destruct witnesses as ([U V] & [P Q] & [S T] & _).
  destruct no_look as (x & y & _ & R & _). split.
  - assert (L : HFXRun.XRun cl2 origin2 (HXOrder.wire alike_own) (o_two y)).
    { exact (hrun_hf _ _ _ _ _ (order_std _ _ _ _ _ _ R)). }
    split;split;try assumption;now exists (o_two y).
  - split.
    + split;split;try assumption;exact (conj sent2 flow).
    + destruct (local_instances 0) as (A & B & _).
      split;split;try assumption.
      all: exists 0;split;[reflexivity|];split;[reflexivity|];split;[apply HYRows.audit;auto|].
      all: split;split;try (unfold usable;vm_compute;repeat split;lia);eauto.
Qed.
Theorem intermediaries :
  checked V1 Proxy Should Forward (Relay s22) /\
  (forall n, n < 2 -> checked V2 Gateway Must Translate (Convert (gw n))).
Proof.
  destruct witnesses as (_ & _ & _ & P & G). split.
  - split;[exact P|]. split;[exact settled_e|]. split;[discriminate|reflexivity].
  - intros n L. split; [exact (G n L)|].
    destruct (two_links n) as (A & B & _). exists n;auto.
Qed.

Theorem endpoints1 t : joint V1 (H1 t) ->
  KRun cl2 cfresh (fst (replay (HXOrder.wire t))) /\
  SRun origin2 sfresh (snd (replay (HXOrder.wire t))) /\
  credited1 t HYJoint.first 0 /\ (exists! i,gen1 t HYJoint.first i).
Proof.
  intros [[C [x R]] [S _]]. destruct (direct1_input _ (conj C S)) as (U & G & _).
  rewrite (xrun_state _ _ _ _ R) in R.
  pose proof (xrun_jrun _ _ _ _ R) as J. destruct (replay (HXOrder.wire t)) as [k s].
  destruct (conn_ends _ _ _ _ J) as (P & Q & _). auto.
Qed.
Theorem endpoints2 t : joint V2 (H2 t) ->
  (exists s, WRun lim top t s) /\ allows Client t /\ allows Server t /\
  reply2 source2 = HFYWire2.decision (admit2 source2) env1 1 t 8 /\
  Delivered t Client 1 0 (kept_units Client 1 t).
Proof.
  intros [[C [_ [U V]]] [S _]]. destruct (direct2_input _ (conj C S)) as (P & _ & D & R & _).
  auto.
Qed.
Theorem expired j :
  ~grant3 j 0 9 (Lease 7 (At 2 0 0 9) 0 9) /\
  ~grant3 j 0 9 (Lease 7 (At 2 4 0 8) 7 10) /\
  ~grant3 j 0 9 (Lease 6 (At 2 0 0 9) 8 10).
Proof.
  split; [intros [[_ [_ T]] _];cbn in T;lia|].
  split;[intros [[_ [E _]] _]|intros [[E _] _]];discriminate.
Qed.
Theorem endpoints3 t p a i d b : joint V3 (H3 t p) -> t = a ++ Make i d :: b ->
  d = p fixed (local a) i /\ plays (events t) /\
  exists j, t = pair j /\ HFH3Audit.completed_set (HYRows.server j) (HYRows.client j)
     HFH3Fields.unextended HFH3Examples.no_hop HFH3Examples.no_extra HYRows.none (HYRows.rows t).
Proof.
  intros [[U (j & E & _ & A & _)] [V _]] F.
  destruct (direct3_input _ _ _ _ _ _ (conj U V) F) as (D & R & _).
  split;[exact D|]. split; [exact R|now exists j].
Qed.
Theorem proxy s : checked V1 Proxy Should Forward (Relay s) ->
  CompliantXRun kc (p_dn kp) p1 (dn s) /\
  ReqOctets Spec.strict (cw (up s)) (x_q p2) (x_cl p2) /\
  (forall e, In e (HFExpect.dec (up s)) -> Response.interim (rsp_status (fst e)) = false ->
    exists b, Starts (x_hd p2) b /\ Starts b (sr (up s)) /\ x_by (p_up kp) b (fst e)).
Proof.
  intros [A [_ [N B]]]. inversion A;subst.
  split; [eapply compliant_down;eassumption|]. split; [exact (proxy_output _ A N B)|].
  eapply upstream_basis;eassumption.
Qed.
Theorem gateway t : checked V2 Gateway Must Translate (Convert t) ->
  (exists s, HFXProxy.PRun HFXH2PairEx.turner cx origin2 HFXH2Front.hst0 t s) /\
  HFXH2Front.DeliveredAs2 lim top t 1 0 HFXH2PairEx.ans /\
  HFXWhole.PickedFor bridge t 0 1 /\ HFXWhole.PickedFor bridge t 1 3.
Proof.
  intros [G [n (L & -> & _)]].
  split;[exact (HFXH2PairEx.either_run _ L)|].
  split;[apply HFXH2PairEx.either_there|apply HFXH2PairEx.each_picked].
Qed.
Theorem accepted_wrong :
  checked V2 Gateway Must Translate (Convert (gw 1)) /\
  ~HFXH2Front.Right2 lim top (gw 1) /\
  joint V3 (H3 (pair 4) (serve 4)).
Proof.
  split; [apply intermediaries;lia|]. split; [exact (proj1 HFXH2PairEx.stream_wrong)|].
  destruct two_sources as ([C S] & _). destruct (local_instances 4) as (A & B & _).
  split; split; try assumption.
  all: exists 4;split;[reflexivity|];split;[reflexivity|];split;[apply HYRows.audit;auto|].
  all: split;split;try (unfold usable;vm_compute;repeat split;lia);eauto.
Qed.
