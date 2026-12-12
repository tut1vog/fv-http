(** * Response recipient roles: witnesses (RFC 9112 §5.1, §5.2)

    [Response.RAllowed] is parameterized by the recipient's role.  The
    strict response profile is not sound for either role:
    - [ua_must_unfold]: a user agent must read a response whose fields
      contain obs-fold (replacing it by SP), so rejecting it, as [rstrict]
      does, is outside [RAllowed RoleUA].
    - [proxy_must_strip]: a proxy must remove whitespace before a field
      colon and forward, so rejecting it is outside [RAllowed RoleProxy].
    [rlenient] is sound for both roles ([rlenient_sound]). *)
From Stdlib Require Import List String.
From FvHttp Require Import Bytes Spec Exec Response.
Import ListNotations.

Definition s2b (s : string) : bytes := list_byte_of_string s.
Definition crlf : bytes := [CR; LF].

(** "HTTP/1.1 200 OK", "X: a", " b", "Content-Length: 2", "", "hi" *)
Definition w_fold : bytes :=
  s2b "HTTP/1.1 200 OK" ++ crlf ++ s2b "X: a" ++ crlf ++ s2b " b" ++ crlf ++
  s2b "Content-Length: 2" ++ crlf ++ crlf ++ s2b "hi".

(** "HTTP/1.1 200 OK", "Content-Length : 2", "", "hi" *)
Definition w_wscolon : bytes :=
  s2b "HTTP/1.1 200 OK" ++ crlf ++ s2b "Content-Length : 2" ++ crlf ++ crlf ++ s2b "hi".

Definition m_get : bytes := s2b "GET".

Example ua_must_unfold :
  spec_resp rstrict false m_get w_fold = RReject /\ ~ RAllowed RoleUA false m_get w_fold RReject.
Proof.
  split; [vm_compute; reflexivity|]. intros H. apply H.
  destruct (resp_exec (rfloor RoleUA) false (S (List.length w_fold)) m_get w_fold) as [[r c] rest| | |] eqn:E.
  all: try (exfalso; vm_compute in E; discriminate E).
  exists [], false, r, rest, c. split.
  - rewrite app_nil_r. eapply resp_exec_sound. exact E.
  - intros Hf. discriminate Hf.
Qed.

Example proxy_must_strip :
  spec_resp rstrict false m_get w_wscolon = RReject /\ ~ RAllowed RoleProxy false m_get w_wscolon RReject.
Proof.
  split; [vm_compute; reflexivity|]. intros H. apply H.
  destruct (resp_exec (rfloor RoleProxy) false (S (List.length w_wscolon)) m_get w_wscolon) as [[r c] rest| | |] eqn:E.
  all: try (exfalso; vm_compute in E; discriminate E).
  exists [], false, r, rest, c. split.
  - rewrite app_nil_r. eapply resp_exec_sound. exact E.
  - intros Hf. discriminate Hf.
Qed.

Theorem rlenient_sound ro eof m x : RAllowed ro eof m x (spec_resp rlenient eof m x).
Proof. apply spec_resp_sound, rprofile_le_floor_lenient. Qed.
