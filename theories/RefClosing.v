(** REF-F11.  A request that says "close" is the last of its connection,
    whatever its method: the server closes after the final response (RFC
    9112 §9.6).  The answer says so too, no other protocol follows, what
    came after the request is neither read nor sent back, and the controller
    goes on to its end without waiting for the client. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Mono HFOctets HFServerRead HFClientRead HFServerConn.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefVerdict RefTimed RefSwitch RefOutcome RefOriginRun RefDesk.
Import ListNotations.

Lemma close_reply q : says_close (req_fields q) = true -> exists r u, reply q true = (r,u,CClose) /\ says_close (rsp_fields r) = true /\
  (req_method q = s_CONNECT -> 300 <= rsp_status r).
Proof.
  intros S. destruct (reply q true) as [[r u] k] eqn:E. exists r,u. pose proof (reply_says _ _ _ _ _ E S eq_refl) as C.
  assert (K : k = CClose).
  { destruct (reply_good _ _ _ _ _ E) as [_ [[K _]|[K _]]]; [exact K|]. subst k. destruct (reply_switch _ _ _ _ E) as [(_ & X & _) _]. congruence. }
  subst k. split; [reflexivity|]. split; [exact C|]. intros M.
  destruct (policy q) as [p|] eqn:P; [|rewrite (accepted_lasting q P M) in S; discriminate].
  unfold reply in E. rewrite P in E. injection E as <- _. destruct p; cbn; lia.
Qed.
Theorem close_decided d e x p q z c : server_says reader e x = SRead q z c -> says_close (req_fields q) = true -> owes_100 q p = false ->
  exists r u, reply q true = (r,u,CClose) /\ says_close (rsp_fields r) = true /\ (req_method q = s_CONNECT -> 300 <= rsp_status r) /\
    desk_decide d (Look e x p) = Putting (wire (timestamp d) r u) Leave.
Proof.
  intros E S O. destruct (close_reply q S) as (r & u & R & C & M). exists r,u. do 3 (split; [assumption|]).
  assert (Cl : connection_close q c = true).
  { destruct c; [apply orb_true_r|]. exfalso. pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Q.
    rewrite (kept_quiet _ _ _ Q) in S. discriminate. }
  unfold desk_decide, run_server, drive_with, server. rewrite E. unfold dispatch. rewrite Cl, R. cbn [follow]. now rewrite O.
Qed.

(** From the answer on: writes of any length, decisions at any time. *)
Inductive Goes (k : desk) : desk -> Prop :=
| G_here : Goes k k
| G_decide v d : Goes k v -> Goes k (desk_decide d v)
| G_wrote v w n : Goes k v -> desk_next v = DWrite w -> Goes k (desk_did v (DWrote n)).
Theorem leaves_only w k : Goes (Putting w Leave) k -> k = Over \/ exists done u, k = Putting u Leave /\ w = done ++ u.
Proof.
  induction 1 as [|v d G IH|v w0 n G IH N]; [right; now exists [],w| |].
  - destruct IH as [->|(done & u & -> & E)]; [now left|]. destruct u as [|b u]; [now left|]. right. now exists done,(b :: u).
  - destruct IH as [->|(done & u & -> & E)]; [discriminate N|]. right. exists (done ++ firstn n u),(skipn n u). split; [reflexivity|]. now rewrite <- app_assoc, firstn_skipn.
Qed.
(** It never waits for more, and what stands at the end is the order to stop. *)
Corollary leaves_unread w k : Goes (Putting w Leave) k -> desk_next k <> DRead.
Proof. intros G. destruct (leaves_only _ _ G) as [->|(done & [|b u] & -> & _)]; discriminate. Qed.
Theorem leaves_stops w : exists k, Goes (Putting w Leave) k /\ desk_next k = DStop.
Proof.
  exists Over. split; [|reflexivity]. destruct w as [|b w]; [exact (G_decide _ _ None (G_here _))|].
  pose proof (G_wrote _ _ _ (length (b :: w)) (G_here (Putting (b :: w) Leave)) eq_refl) as G. cbn [desk_did] in G. rewrite skipn_all in G. exact (G_decide _ _ None G).
Qed.
