(** * SD-II-VI, F290 (file UTargetId): the identity V-C10 accepts is the
      right one

    [UTarget.tclass2_ident] says only that V-C10 accepts an identity the
    model made.  The user asks that the identity be the correct one (the
    authority from Host, the path the request named) and that it not be
    merged with the identity of another resource.

    - [origin_ident]: for every origin-form target, the identity is the
      one of the authority that Host names and of the target's own path
      and query: no generic URI reading enters;
    - [slashes_ident]: on RT's [OPTIONS //x] with [Host: a], the authority
      is [a] (scheme http, port 80) and the path is [//x] (with no
      query); where the class changes, it is to [TIdent] with this
      identity ([slashes_class]);
    - [slashes_apart]: the identity differs from those of [/x], of [/],
      of the network-path reading's own resource ([http://x/]) and of the
      server as a whole ([OPTIONS *]), and [//x] and [//y] differ: no two
      different resources are merged. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFResource HFTargetUri HFOrigin TwoHop SNTarget UTarget.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

Local Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

Theorem origin_ident cx m t fs b a :
  form_of m t = FOrigin -> named_auth cx (host_field (hreq (m, t, fs, b))) = Some a ->
  hident cx (m, t, fs, b) = ident_of (mkRef (Some (scheme_name (in_scheme cx))) (Some a) (fst (cut x3f t)) (snd (cut x3f t)) None).
Proof.
  intros F A. unfold hident, HFTargetUri.target_of. cbn [hreq req_target req_method] in *.
  change (req_method (hreq (m, t, fs, b))) with m. change (req_target (hreq (m, t, fs, b))) with t.
  rewrite F, A. destruct (cut x3f t). reflexivity.
Qed.

Definition v_slashes : fview := (s2b "OPTIONS", s2b "//x", [(s_host, s2b "a")], []).

Theorem slashes_ident :
  exists i, hident cxh v_slashes = Some i /\
    i_origin i = mkOrigin Http (s2b "a") 80 /\ i_path i = s2b "//x" /\ i_query i = None.
Proof. eexists. split; [vm_compute; reflexivity|]. vm_compute. repeat split. Qed.

Theorem slashes_class : tclass_of cxh v_slashes = TUnsupported /\ tclass2 cxh v_slashes = TIdent.
Proof. exact UTarget.slashes. Qed.

Theorem slashes_apart :
  hident cxh v_slashes <> hident cxh (s2b "OPTIONS", s2b "/x", [(s_host, s2b "a")], []) /\
  hident cxh v_slashes <> hident cxh (s2b "OPTIONS", s2b "/", [(s_host, s2b "a")], []) /\
  hident cxh v_slashes <> hident cxh (s2b "OPTIONS", s2b "http://x/", [(s_host, s2b "a")], []) /\
  hident cxh v_slashes <> hident cxh (s2b "OPTIONS", s2b "*", [(s_host, s2b "a")], []) /\
  hident cxh v_slashes <> hident cxh (s2b "OPTIONS", s2b "//y", [(s_host, s2b "a")], []).
Proof. repeat split; vm_compute; discriminate. Qed.
