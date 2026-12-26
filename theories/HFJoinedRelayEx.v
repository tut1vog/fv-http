(** Whole runs: HTTP request, switched response and blind relay.
    The outer endpoints receive the very bytes emitted across both hops. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFInterleave
  HFSwitch HFTunnelLink HFSwitchPath HFSwitchJoin HFSwitchJoinEx HFJoinedRelay.

Example connect_transfer x y :
  continues connect same_tunnel cd cu (delivered cd x y) (delivered cu x y) (transfer x y).
Proof. apply exchange_bytes. exact connect_join. Qed.

Example upgrade_transfer x y :
  continues upgraded selects_x ud uuplink (delivered ud x y) (delivered uuplink x y) (transfer x y).
Proof. apply exchange_bytes. exact upgrade_join. Qed.

Theorem client_to_server x y :
  exists a b t, continues connect same_tunnel cd cu a b t /\
    g_cu a = x /\ s_in (g_s b) = x /\ g_su b = y /\ c_in (g_k a) = y /\
    s_all (g_s b) = outgoing cu ++ x /\ c_all (g_k a) = incoming cd ++ y.
Proof.
  exists (delivered cd x y),(delivered cu x y),(transfer x y).
  split; [apply connect_transfer|]. repeat split.
Qed.
