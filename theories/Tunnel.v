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

(** ** Agreement *)

Theorem tunnel_agree (P : qwrite -> Prop) be status fuel : forall ws z,
  faithful_on P be -> Forall P ws ->
  exists k, k <= length (fwd_reqs ftun_rfc status ws) /\
    fst (be_ustream be status fuel (fwd_conn ftun_rfc status ws z)) =
      map qw_view (firstn k (fwd_reqs ftun_rfc status ws)) /\
    (forall tun, snd (be_ustream be status fuel (fwd_conn ftun_rfc status ws z)) = Some tun ->
       tun = z).
Proof.
  induction fuel as [|fuel IH]; intros ws z [Hnil Hf] Hok.
  - exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [fwd_conn be_ustream]. rewrite Hnil.
      split; [reflexivity|]. intros tun H. discriminate H.
    + inversion Hok as [|? ? Hw Hws]; subst.
      cbn [fwd_conn fwd_reqs be_ustream]. change (ftun_rfc w (status (qw_view w))) with (status (qw_m w, qw_t w, qw_body w) =? 101).
      destruct (status (qw_m w, qw_t w, qw_body w) =? 101) eqn:Es.
      * pose proof (Hf w z Hw) as Hstep.
        destruct (be (qw_bytes w ++ z)) as [[[[m t] b] r]|]; cbv beta iota.
        -- destruct Hstep as (-> & -> & -> & ->).
           rewrite Es.
           exists 1. cbn [length firstn map fst snd qw_view]. split; [lia|]. split; [reflexivity|].
           intros tun H. injection H as H. auto.
        -- exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
      * pose proof (Hf w (fwd_conn ftun_rfc status ws z) Hw) as Hstep.
        destruct (be (qw_bytes w ++ fwd_conn ftun_rfc status ws z)) as [[[[m t] b] r]|];
          cbv beta iota.
        -- destruct Hstep as (-> & -> & -> & ->).
           rewrite Es.
           destruct (IH ws z (conj Hnil Hf) Hws) as (k & Hk & Hv & Ht).
           destruct (be_ustream be status fuel (fwd_conn ftun_rfc status ws z)) as [vs tun].
           exists (S k). cbn [length firstn map fst snd] in *.
           split; [lia|]. split; [rewrite Hv; reflexivity|exact Ht].
        -- exists 0. split; [lia|]. split; [reflexivity|]. intros tun H. discriminate H.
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
