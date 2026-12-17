(** * Tunnels: when the bytes after a request stop being requests

    After a [101 Switching Protocols] (or a [2xx] to CONNECT) the bytes on
    the connection are tunnel data, not HTTP.  A front end and a back end
    that disagree on whether the connection switched disagree on what
    those bytes are, whatever they agree on otherwise: the front end
    forwards them unparsed, the back end parses them as requests.  This
    is the WebSocket smuggling family (a proxy that assumes the upgrade
    succeeded when the back end refused it).

    The decision is the back end's: it sends the status, and RFC 9110
    §7.8 / §15.2.2 lets it switch only to a protocol the request named in
    [Upgrade].  A front end that follows the RFC switches exactly when it
    sees 101 ([ftun_rfc]).

    - [be_ustream]: the back end reads requests until it answers one with
      101; the rest of the connection is the tunnel.
    - [fwd_conn]: what the front end puts on the back-end connection:
      the forwarded requests up to the one it believes switched, then the
      tunnel bytes unparsed.
    - [tunnel_agree]: if the front end switches exactly when the back end
      answered 101, the back end reads a prefix of the forwarded requests,
      and if it reaches the switching request its tunnel is exactly the
      bytes the front end sent as tunnel.
    - [ws_smuggle]: a front end that switches on the request alone
      ([ftun_on_request]); the back end refuses the upgrade (426) and
      reads the tunnel bytes as a request the front end never forwarded.

    The front end's writer is [ReqFwd.qser], which excludes CONNECT (its
    target is in authority-form); [tunnel_agree] is parametric in the
    class of writes, so a faithful CONNECT writer would plug in as is. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Mono Sound SpRun Complete
  Prefix Main Stream Ambiguity NgxReq H1Ser FwdSer ReqFwd Pair Kettle ReqFwdDev.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition view := (bytes * bytes * bytes)%type.

(** ** The back end *)

(** [status v] is the status the back end answers the request [v] with. *)
Fixpoint be_ustream (be : backend) (status : view -> nat) (fuel : nat) (x : bytes)
  : list view * option bytes :=
  match fuel with
  | 0 => ([], None)
  | S fuel' =>
      match be x with
      | Some (m, t, b, r) =>
          if status (m, t, b) =? 101 then ([(m, t, b)], Some r)
          else let (vs, tun) := be_ustream be status fuel' r in ((m, t, b) :: vs, tun)
      | None => ([], None)
      end
  end.

(** ** The front end *)

Fixpoint fwd_conn (ftun : qwrite -> nat -> bool) (status : view -> nat)
  (ws : list qwrite) (z : bytes) : bytes :=
  match ws with
  | [] => []
  | w :: ws' => qw_bytes w ++ (if ftun w (status (qw_view w)) then z else fwd_conn ftun status ws' z)
  end.

(** The requests the front end forwarded as requests. *)
Fixpoint fwd_reqs (ftun : qwrite -> nat -> bool) (status : view -> nat) (ws : list qwrite)
  : list qwrite :=
  match ws with
  | [] => []
  | w :: ws' => w :: (if ftun w (status (qw_view w)) then [] else fwd_reqs ftun status ws')
  end.

Definition has_upgrade (fs : list field) : bool :=
  negb (is_nil_list (field_values (s2b "upgrade") fs)).

Definition ftun_rfc (w : qwrite) (st : nat) : bool := st =? 101.
Definition ftun_on_request (w : qwrite) (st : nat) : bool := has_upgrade (qw_fs w).

(** ** Agreement

    Both theorems are instances of [CompSched.sched_safe] (through
    [ReqFwd.be_sched_prefix]): one state, the back end switches to a tunnel
    on a 101, the front end on the same status. *)
Lemma be_ustream_sched be status fuel x :
  be_ustream be status fuel x =
  CompSched.sstream (fun _ : unit => be_mr be) (fun _ _ => tt) (fun v => status v =? 101) fuel tt x.
Proof.
  revert x. induction fuel as [|f IH]; intros x; [reflexivity|]. cbn [be_ustream CompSched.sstream].
  unfold be_mr. destruct (be x) as [[[[m t] b] r]|]; [|reflexivity].
  destruct (status (m, t, b) =? 101); [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma fwd_conn_sched status ws z :
  fwd_conn ftun_rfc status ws z = CompSched.tcarrier qw_bytes (fun w => status (qw_view w) =? 101) ws z.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma fwd_reqs_sched status ws :
  fwd_reqs ftun_rfc status ws = CompSched.treqs (fun w => status (qw_view w) =? 101) ws.
Proof. induction ws as [|w ws IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.


Theorem tunnel_agree (P : qwrite -> Prop) be status fuel : forall ws z,
  faithful_on P be -> Forall P ws ->
  exists k, k <= length (fwd_reqs ftun_rfc status ws) /\
    fst (be_ustream be status fuel (fwd_conn ftun_rfc status ws z)) =
      map qw_view (firstn k (fwd_reqs ftun_rfc status ws)) /\
    (forall tun, snd (be_ustream be status fuel (fwd_conn ftun_rfc status ws z)) = Some tun ->
       tun = z).
Proof.
  intros ws z [Hn Hf] Hok. rewrite be_ustream_sched, fwd_conn_sched, fwd_reqs_sched.
  apply (be_sched_prefix (fun _ : unit => be) _ _ _ eq P); auto.
Qed.

(** ** The smuggle *)

Definition w_ws : bytes :=
  req_of ["GET /ws HTTP/1.1"; "Host: a"; "Upgrade: websocket"; "Connection: Upgrade"] [].

(** The back end refuses every upgrade with 426 Upgrade Required. *)
Definition refuse (v : view) : nat := 426.

(** What a front end that switches on the request alone writes: the
    upgrade request, then the client's "WebSocket" bytes, which are
    [GET /evil].  The front end forwarded one request.  The back end
    reads two. *)
Theorem ws_smuggle :
  fst (be_ustream (be_spec strict) refuse 3 (w_ws ++ w_prefix)) =
    [(s2b "GET", s2b "/ws", []); (s2b "GET", s2b "/evil", [])] /\
  map (fun r => req_target r) (fst (stream strict w_ws)) = [s2b "/ws"].
Proof. split; vm_compute; reflexivity. Qed.

(** With a 101 the same bytes are a tunnel for the back end too. *)
Theorem ws_accepted :
  be_ustream (be_spec strict) (fun _ => 101) 3 (w_ws ++ w_prefix) =
    ([(s2b "GET", s2b "/ws", [])], Some w_prefix).
Proof. vm_compute. reflexivity. Qed.
