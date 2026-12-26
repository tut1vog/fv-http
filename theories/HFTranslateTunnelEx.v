(** CONNECT handoff witnesses. Stream allocation, SETTINGS and the
    field forwarding policy remain independent obligations. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFConn HFServerRead
  HFSwitch HFIngressSwitchEx HFH2Fields HFH2Examples HFH2State
  HFH3Control HFH3Transport HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle
  HFH3Examples HFH3TunnelEx HFTranslateTunnel.
Import ListNotations String.StringSyntax.

Definition addr := B "a:80".
Definition query := [(method_name,s_CONNECT);(authority_name,addr)].
Definition channels := [Text;Two 1;Three 0].

Lemma valid_two : valid base (HFH2Fields.Request s_CONNECT) query.
Proof.
  valid_section query (@nil field). split; [reflexivity|].
  right. split; [reflexivity|]. left.
  split; [reflexivity|]. split; [reflexivity|].
  exists addr. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|discriminate].
Qed.
Lemma response_two : valid base (Response 200) HFH3TunnelEx.ok.
Proof.
  valid_section HFH3TunnelEx.ok (@nil field).
  exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|discriminate].
Qed.
Lemma valid_three :
  request_message unextended no_hop no_extra s_CONNECT query [] None.
Proof.
  split; [split|].
  - exists query, []. split; [reflexivity|]. split; [|constructor].
    unfold query. repeat (apply Forall_cons; [split; [reflexivity|];
      split; [reflexivity|]; split; [discriminate|]; left;
      cbn [fst allowed_control In]; auto 6 |]). constructor.
  - split; [reflexivity|]. left. do 3 (split; [reflexivity|]).
    exists addr. split; [reflexivity|].
    split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [exact I|]. split; [auto|]. left. reflexivity.
Qed.
Lemma open_leg ch (remote : bytes -> Prop) :
  In ch channels -> remote addr -> ready remote addr ch.
Proof.
  intros [<-|[<-|[<-|[]]]] R.
  - eapply OneReady; [| | |exact both_sides|exact R]; try reflexivity.
    change (200 <= 200 < 300). lia.
  - eapply TwoReady with (q:=query) (st:=200) (r:=HFH3TunnelEx.ok).
    + split; [unfold HFH2State.in_range; lia|reflexivity].
    + split; [exact valid_two|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact R|]. split; [exact response_two|lia].
  - eapply ThreeReady with (ext:=unextended) (hop:=no_hop) (other:=no_extra)
      (q:=[Headers query]) (r:=r) (h:=query); try reflexivity; try exact R.
    + split; [unfold HFH3Transport.in_range; vm_compute; reflexivity|reflexivity].
    + destruct ready_tunnel as [[I [E [_ P]]] S].
      split; [|exact S]. split; [exact I|]. split; [exact E|]. split; [|exact P].
      exists query, [], None. split; [reflexivity|exact valid_three].
Qed.

Definition stream ch data :=
  match ch with
  | Text => Octets [data]
  | Two i => Payloads i [(false,data)]
  | Three i => QuicFrames i [Data data]
  end.

Lemma segment ch data : carries ch (stream ch data) data.
Proof.
  destruct ch; cbn [stream].
  - replace data with (concat [data]) at 2 by (cbn; apply app_nil_r). constructor.
  - replace data with (HFH2Tunnel.text [(false,data)]) at 2 by (cbn; apply app_nil_r).
    constructor. left. repeat constructor.
  - constructor. cbn. now rewrite app_nil_r.
Qed.

Definition delivered x y := mkTun x x y y EOpen EOpen false false false false.
Lemma both_paths x y : TRun tfresh (delivered x y).
Proof.
  pose proof (TR_step _ _ _ (TR_here tfresh) (T_down_in tfresh x eq_refl eq_refl)) as A.
  assert (B : Begins x x) by (exists []; symmetry; apply app_nil_r).
  pose proof (TR_step _ _ _ A (T_up (mkTun x [] [] [] EOpen EOpen false false false false) x eq_refl eq_refl B)) as C.
  pose proof (TR_step _ _ _ C (T_up_in (delivered x []) y eq_refl eq_refl)) as D.
  assert (E : Begins y y) by (exists []; symmetry; apply app_nil_r).
  exact (TR_step _ _ _ D (T_down (mkTun x x y [] EOpen EOpen false false false false) y eq_refl eq_refl E)).
Qed.

Theorem nine_pairs (remote : bytes -> Prop) down up x y :
  In down channels -> In up channels -> remote addr ->
  relay remote addr down up
    (Paths (stream down x) (stream up x) (stream up y) (stream down y))
    (delivered x y).
Proof.
  intros D U E. constructor.
  - apply open_leg; [exact D|]. apply open_leg; assumption.
  - apply both_paths.
  - apply segment.
  - apply segment.
  - apply segment.
  - apply segment.
Qed.
