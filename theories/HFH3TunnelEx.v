(** Ordinary replies, unsuccessful CONNECT and the same frames after a
    successful CONNECT. All examples start after QPACK decoding. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition ask := [(method_name,s_CONNECT); (authority_name,B "a:443")].
Definition ok := [(status_name,B "200")].
Definition denied := [(status_name,B "403")].
Definition q := [Headers ask].
Definition r := [Headers ok].

Lemma connect_request :
  request_message unextended no_hop no_extra s_CONNECT ask [] None.
Proof.
  split; [split|].
  - exists ask, []. split; [reflexivity|]. split; [|constructor].
    unfold ask. repeat (apply Forall_cons; [split; [reflexivity|];
      split; [reflexivity|]; split; [discriminate|]; left;
      cbn [fst allowed_control In]; auto 6 |]). constructor.
  - split; [reflexivity|]. left. do 3 (split; [reflexivity|]).
    exists (B "a:443"). split; [reflexivity|].
    split; [apply matchb_spec; reflexivity|]. split; [reflexivity|discriminate].
  - split; [exact I|]. split; [auto|]. left. reflexivity.
Qed.
Lemma status_ok : response_control ok 200.
Proof.
  exists (B "200"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|]. lia.
Qed.
Lemma ready_tunnel : handshake unextended no_hop no_extra 0 0 q r.
Proof.
  split.
  - split; [reflexivity|]. split; [reflexivity|]. split.
    + exists ask,[],None. split; [reflexivity|exact connect_request].
    + exists [],ok,[]. left. split; [reflexivity|]. split; [constructor|].
      exists 200. split; [split; [|exact status_ok]|].
      * exists ok,[]. split; [reflexivity|]. split; [|constructor].
        constructor; [|constructor]. split; [reflexivity|].
        split; [reflexivity|]. split; [discriminate|]. left. reflexivity.
      * split; [lia|]. split; [exact I|]. split; [now intros _|].
        left. unfold tunnel_reply. intuition lia.
  - exists [],ok,200. split; [reflexivity|]. split; [exact status_ok|lia].
Qed.

Example ordinary : scan (Reply get) (r ++ [Promise;Headers []]) =
  Some (Ended [] ok [] []).
Proof. reflexivity. Qed.
Example unsuccessful :
  scan (Reply s_CONNECT) [Headers denied;Promise;Headers []] =
    Some (Ended [] denied [] []).
Proof. reflexivity. Qed.
Example before_success :
  scan (Reply s_CONNECT) [Promise;Headers ok] = Some (Content [] ok []).
Proof. reflexivity. Qed.
Example no_promise :
  ~ exchange unextended no_hop no_extra 0 0 q (r ++ [Promise]) s_CONNECT.
Proof.
  intros E. destruct (exchange_tunnel _ _ _ _ _ _ r [] ok [] [Promise]
    eq_refl eq_refl E) as [bytes H]. discriminate.
Qed.
Example no_headers tr :
  detected unextended no_hop no_extra (Reply s_CONNECT) (r ++ [Headers tr])
    (ConnectionError FrameUnexpected).
Proof. apply sequence_fault. reflexivity. Qed.
Example no_denied_extension :
  scan (Reply s_CONNECT) (r ++ [Extension true false]) = None.
Proof. reflexivity. Qed.
Example duplex :
  connected_exchange unextended no_hop no_extra 0 0 q r
    [Data (B "a"); Unknown; Data (B "b")]
    [Unknown; Extension false true; Data (B "c")] [B "ab"] [B "c"].
Proof. split; [apply ready_tunnel|]. split; reflexivity. Qed.
Example reply_complete :
  exchange unextended no_hop no_extra 0 0 q
    (r ++ [Unknown; Extension false true; Data (B "c")]) s_CONNECT.
Proof. eapply connected_reply. exact duplex. Qed.
