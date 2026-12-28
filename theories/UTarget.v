(** * SD-II-VI-3 (file UTarget): O-RT-2, the target class of an
      origin-form OPTIONS whose path begins with two slashes

    RT's [RTRightEx.two_slashes_gap]: a correct and complete execution
    with the request [OPTIONS //x] is a Gap, because the request's target
    class is [SNTarget.TUnsupported] although the model made its identity
    (path [//x]).  The cause is [SNTarget.supported]: it asks whether the
    request means the server as a whole ([HFTargetUri.server_wide]) on
    [HFUri.parse_ref t], the target read as a generic URI reference, and
    [//x] read that way is a network-path reference with authority [x] and
    an empty path.  RFC 9112 §3.2.1: the origin form is an absolute path,
    so [//x] is a path; a request for the server as a whole is the
    asterisk form, or an absolute-form target with an empty path that a
    proxy forwards as such (§3.2.4).  An origin-form target is never one.

    [supported2], [tclass2]: the same classification, with the server-wide
    test applied to absolute-form targets only.  HCC-X v0.1 and
    [SNTarget] stay as they are; this is the candidate V-C10, registered,
    not applied.

    - [tclass2_change]: the two classifications differ only for an
      origin-form OPTIONS target that [parse_ref] reads with an empty path
      and no query, and there [tclass_of] says [TUnsupported];
    - [tclass2_ident]: where the new class is [TIdent], so is the old one,
      or it is that case; so V-C10 accepts no target identity the model
      did not make;
    - [slashes]: on RT's request the old class is [TUnsupported], the new
      one [TIdent]; the other cases of [SNTarget.tclass_cases] keep their
      class ([cases_kept]). *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar HFUri HFTargetUri TwoHop SNTarget.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".
Local Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

Definition is_absolute (f : tform) : bool := match f with FAbsolute => true | _ => false end.

Definition supported2 (v : fview) : bool :=
  match v with (m, t, _, _) =>
    negb (bytes_eqb m s_CONNECT) &&
    match form_of m t with FOrigin | FAbsolute => true | _ => false end &&
    negb (is_absolute (form_of m t) && server_wide m (parse_ref t))
  end.

Definition tclass2 (cx : inbound) (v : fview) : tclass :=
  if negb (supported2 v) then TUnsupported
  else match hident cx v with Some _ => TIdent | None => TNoAuth end.

Theorem tclass2_change cx m t fs b :
  tclass2 cx (m, t, fs, b) <> tclass_of cx (m, t, fs, b) ->
  form_of m t = FOrigin /\ server_wide m (parse_ref t) = true /\ tclass_of cx (m, t, fs, b) = TUnsupported.
Proof.
  unfold tclass2, tclass_of, supported2, supported. intros D.
  destruct (bytes_eqb m s_CONNECT); cbn in D |- *; [contradiction|].
  destruct (form_of m t); cbn in D |- *; try contradiction.
  all: destruct (server_wide m (parse_ref t)); cbn in D |- *; auto; contradiction.
Qed.

Theorem tclass2_ident cx v : tclass2 cx v = TIdent ->
  tclass_of cx v = TIdent \/ (exists m t fs b, v = (m, t, fs, b) /\ form_of m t = FOrigin /\ server_wide m (parse_ref t) = true /\ hident cx v <> None).
Proof.
  destruct v as [[[m t] fs] b]. intros E. destruct (tclass_of cx (m, t, fs, b)) eqn:O; [left; reflexivity|..];
  (right; exists m, t, fs, b; split; [reflexivity|];
   destruct (tclass2_change cx m t fs b ltac:(rewrite E, O; discriminate)) as (F & S & _); split; [exact F|split; [exact S|]];
   unfold tclass2 in E; destruct (supported2 _); cbn in E; [destruct (hident cx _); [discriminate|discriminate E]|discriminate E]).
Qed.

Theorem slashes :
  tclass_of cxh (s2b "OPTIONS", s2b "//x", [(s_host, s2b "a")], []) = TUnsupported /\
  tclass2 cxh (s2b "OPTIONS", s2b "//x", [(s_host, s2b "a")], []) = TIdent.
Proof. split; vm_compute; reflexivity. Qed.

Theorem cases_kept :
  tclass2 cxh (s2b "OPTIONS", s2b "*", [(s_host, s2b "a")], []) = TUnsupported /\
  tclass2 cxh (s2b "OPTIONS", s2b "http://a", [(s_host, s2b "a")], []) = TUnsupported /\
  tclass2 cxh (s2b "OPTIONS", s2b "/x", [(s_host, s2b "a")], []) = TIdent /\
  tclass2 cxh (s2b "CONNECT", s2b "a:443", [(s_host, s2b "a:443")], []) = TUnsupported /\
  tclass2 cxh (v_get (s2b "/x") (s2b "a")) = TIdent /\
  tclass2 cxh (v_get (s2b "//x") (s2b "a")) = TIdent.
Proof. repeat split; vm_compute; reflexivity. Qed.
