(** * The HTTP/2 message layer: when a field list is a valid request.

    Step 3 of [docs/h2-h3-design.md] §11.  The input is what the wire
    layer produced ([H2Wire.h2msg]) after HPACK decoding: a field list,
    the DATA payloads, and an optional trailer field list.  HPACK itself
    stays a parameter (§5), so this file takes the decoded lists.

    Two things are proved here, and together with [H2Wire] they say that
    an HTTP/2 front end has no freedom about *what* it accepted, only
    about *whether*:

    - [accept_profile_free]: the decision points of this layer are pure
      guards.  None of them transforms the message, so two receivers
      that both accept the same field list produce the same request.
    - [accept_monotone]: a looser profile accepts everything a stricter
      one accepts, with the same request.  This is the H2 counterpart of
      [Mono.v], and it is what lets a search fix the strictest profile
      and lift the result to the others.

    Known approximations, in the style of [docs/traceability.md]:
    RFC 9110 §5.5 field-content and the RFC 3986 productions behind
    [:path], [:scheme] and [:authority] are approximated by byte classes
    (see [value_full], [path_syntax] etc.); CONNECT and the extended
    CONNECT protocol pseudo-header are out of scope; the response
    direction is out of scope. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Downgrade.
Import ListNotations.

(** ** Byte classes *)

Definition in_range (lo hi : nat) (b : byte) : bool :=
  (lo <=? bnat b) && (bnat b <=? hi).

Definition is_upper (b : byte) : bool := in_range 65 90 b.
Definition is_lower (b : byte) : bool := in_range 97 122 b.
Definition is_alpha (b : byte) : bool := is_upper b || is_lower b.
Definition is_digit (b : byte) : bool := in_range 48 57 b.
Definition is_ws (b : byte) : bool := byte_eqb b SP || byte_eqb b HTAB.

(** RFC 9113 §8.2.1, the MUST minimum for a field name: no 0x00-0x20, no
    0x41-0x5A, no 0x7F-0xFF, and no COLON. *)
Definition name_byte_min (b : byte) : bool :=
  in_range 33 126 b && negb (byte_eqb b COLON) && negb (is_upper b).

(** The SHOULD full check: a token (RFC 9110 §5.6.2) without uppercase. *)
Definition name_byte_full (b : byte) : bool :=
  is_tchar b && negb (is_upper b).

Definition name_ok (l : ValidationLevel) (n : bytes) : bool :=
  negb (Nat.eqb (length n) 0) &&
  match l with
  | VMinimal => forallb name_byte_min n
  | VFull => forallb name_byte_full n
  end.

(** A field value: the MUST minimum forbids NUL, LF and CR anywhere and
    leading or trailing SP/HTAB. *)
Definition value_byte_min (b : byte) : bool :=
  negb (byte_eqb b x00) && negb (byte_eqb b LF) && negb (byte_eqb b CR).

(** The full check approximates field-content: VCHAR or obs-text, with
    SP/HTAB allowed inside only. *)
Definition value_byte_full (b : byte) : bool :=
  in_range 33 126 b || in_range 128 255 b || is_ws b.

Definition no_edge_ws (v : bytes) : bool :=
  match v with
  | [] => true
  | b :: _ => negb (is_ws b) && negb (is_ws (last v b))
  end.

Definition value_ok (l : ValidationLevel) (v : bytes) : bool :=
  no_edge_ws v &&
  match l with
  | VMinimal => forallb value_byte_min v
  | VFull => forallb value_byte_full v
  end.

(** ** Pseudo-header values ([docs/h2-h3-design.md] §6.2)
    The three levels, in the order of increasing strictness given by the
    implementations: Go, nghttp2, nginx. *)

(** nghttp2's class: no SP, no CTL, no DEL; 0x80-0xFF allowed. *)
Definition pseudo_byte_class (b : byte) : bool :=
  (33 <=? bnat b) && negb (Nat.eqb (bnat b) 127).

Definition method_syntax (v : bytes) : bool :=
  negb (Nat.eqb (length v) 0) && forallb is_tchar v.

Definition scheme_byte (b : byte) : bool :=
  is_alpha b || is_digit b || byte_eqb b x2b || byte_eqb b x2d || byte_eqb b x2e.

Definition scheme_syntax (v : bytes) : bool :=
  match v with
  | [] => false
  | b :: _ => is_alpha b && forallb scheme_byte v
  end.

(** An approximation of absolute-path [ "?" query ]: non-empty, starts
    with "/" (or is exactly "*" for asterisk-form OPTIONS), and every
    byte is a VCHAR other than SP, DEL, CR, LF. *)
Definition path_syntax (v : bytes) : bool :=
  match v with
  | [] => false
  | b :: _ =>
      (byte_eqb b x2f || (byte_eqb b x2a && Nat.eqb (length v) 1))
      && forallb (fun c => in_range 33 126 c) v
  end.

(** [:authority]: no SP, no CTL, and no userinfo marker for http(s). *)
Definition authority_syntax (v : bytes) : bool :=
  forallb (fun c => pseudo_byte_class c && negb (byte_eqb c x40)) v.

(** The name of a pseudo-header, without its leading colon. *)
Inductive pkind := PkMethod | PkScheme | PkAuthority | PkPath.

Definition pseudo_value_ok (l : PseudoLevel) (k : pkind) (v : bytes) : bool :=
  match l with
  | PlFieldValue => value_ok VMinimal v
  | PlByteClass => forallb pseudo_byte_class v
  | PlSyntax =>
      match k with
      | PkMethod => method_syntax v
      | PkScheme => scheme_syntax v
      | PkAuthority => authority_syntax v
      | PkPath => path_syntax v
      end
  end.

(** ** The message-layer profile
    The decision points of [Downgrade.PointH2] that act here. *)
Record mprofile := mkMProfile {
  mp_name : ValidationLevel;      (** [H2FieldNameValidation] *)
  mp_value : ValidationLevel;     (** [H2FieldValueValidation] *)
  mp_pseudo : PseudoLevel;        (** [H2PseudoValueValidation] *)
  mp_host_check : bool;           (** [H2HostAuthorityCheck], §8.3.1 SHOULD *)
}.

(** ** Projection: the request a field list denotes
    No profile appears here.  Everything this function rejects is a MUST
    of RFC 9113 §8.3: an unknown or repeated pseudo-header, a
    pseudo-header after a regular field, a missing mandatory one, or a
    pseudo-header in the trailer section. *)

Definition is_pseudo (n : bytes) : bool :=
  match n with b :: _ => byte_eqb b COLON | [] => false end.

Definition pname (k : pkind) : bytes :=
  match k with
  | PkMethod => [COLON; x6d; x65; x74; x68; x6f; x64]            (** :method *)
  | PkScheme => [COLON; x73; x63; x68; x65; x6d; x65]            (** :scheme *)
  | PkAuthority =>
      [COLON; x61; x75; x74; x68; x6f; x72; x69; x74; x79]       (** :authority *)
  | PkPath => [COLON; x70; x61; x74; x68]                        (** :path *)
  end.

Definition pkind_of (n : bytes) : option pkind :=
  if bytes_eqb n (pname PkMethod) then Some PkMethod
  else if bytes_eqb n (pname PkScheme) then Some PkScheme
  else if bytes_eqb n (pname PkAuthority) then Some PkAuthority
  else if bytes_eqb n (pname PkPath) then Some PkPath
  else None.

Record h2req := mkH2Req {
  q_method : bytes;
  q_scheme : bytes;
  q_authority : option bytes;   (** absent when the client sent none *)
  q_path : bytes;
  q_fields : list field;        (** regular fields, in order, Host kept *)
  q_body : bytes;
  q_trailers : list field;
}.

(** The pseudo-header section, collected in order.  [None] marks a MUST
    violation: an undefined pseudo-header, a repeat, or one appearing
    after a regular field. *)
Record pseudos := mkPseudos {
  ps_method : option bytes;
  ps_scheme : option bytes;
  ps_authority : option bytes;
  ps_path : option bytes;
}.

Definition ps_empty := mkPseudos None None None None.

Definition ps_add (k : pkind) (v : bytes) (p : pseudos) : option pseudos :=
  match k, p with
  | PkMethod, mkPseudos None s a q => Some (mkPseudos (Some v) s a q)
  | PkScheme, mkPseudos m None a q => Some (mkPseudos m (Some v) a q)
  | PkAuthority, mkPseudos m s None q => Some (mkPseudos m s (Some v) q)
  | PkPath, mkPseudos m s a None => Some (mkPseudos m s a (Some v))
  | _, _ => None                 (** repeated pseudo-header: malformed *)
  end.

Fixpoint split_pseudo (seen_regular : bool) (p : pseudos) (fs : list field)
  : option (pseudos * list field) :=
  match fs with
  | [] => Some (p, [])
  | (n, v) :: fs' =>
      if is_pseudo n then
        if seen_regular then None   (** pseudo after a regular field *)
        else
          match pkind_of n with
          | None => None            (** undefined pseudo-header *)
          | Some k =>
              match ps_add k v p with
              | None => None
              | Some p' => split_pseudo false p' fs'
              end
          end
      else
        match split_pseudo true p fs' with
        | None => None
        | Some (p', rest) => Some (p', (n, v) :: rest)
        end
  end.

(** RFC 9113 §8.3.1: [:path] "MUST NOT be empty for "http" or "https"
    URIs; "http" or "https" URIs that do not contain a path component
    MUST include a value of '/'" (RFC 9114 §4.3.1 says the same for
    HTTP/3).  A MUST, so it sits in the profile-free projection, next to
    "exactly one of each".  Before the revision only the [PlSyntax] level
    rejected an empty path -- and for every scheme -- while
    [PlFieldValue] and [PlByteClass] let an http(s) one through (finding
    X5 of the independent-case check).  Other schemes may have an empty
    path, which [DowngradeUnchecked]'s CONNECT witness relies on. *)
Definition http_scheme (s : bytes) : bool :=
  bytes_eqb s [x68; x74; x74; x70] || bytes_eqb s [x68; x74; x74; x70; x73].

Definition path_present (s pa : bytes) : bool :=
  negb (http_scheme s) || negb (Nat.eqb (length pa) 0).

Definition project (fs : list field) (data : list bytes) (tr : list field)
  : option h2req :=
  if existsb (fun f => is_pseudo (fst f)) tr then None   (** §8.3: MUST NOT *)
  else
    match split_pseudo false ps_empty fs with
    | None => None
    | Some (p, regular) =>
        match ps_method p, ps_scheme p, ps_path p with
        | Some m, Some s, Some pa =>
            if path_present s pa
            then Some (mkH2Req m s (ps_authority p) pa regular (concat data) tr)
            else None              (** §8.3.1: empty http(s) :path *)
        | _, _, _ => None          (** §8.3.1: exactly one of each *)
        end
    end.

(** ** Guards: the profile-dependent checks *)

Definition lower (n : bytes) : bytes := map lower_byte n.

Definition conn_specific (n : bytes) : bool :=
  bytes_eqb n (lower [x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e])
  || bytes_eqb n (lower [x4b; x65; x65; x70; x2d; x41; x6c; x69; x76; x65])
  || bytes_eqb n (lower [x55; x70; x67; x72; x61; x64; x65])
  || bytes_eqb n (lower [x54; x72; x61; x6e; x73; x66; x65; x72; x2d;
                         x45; x6e; x63; x6f; x64; x69; x6e; x67])
  || bytes_eqb n (lower [x50; x72; x6f; x78; x79; x2d;
                         x43; x6f; x6e; x6e; x65; x63; x74; x69; x6f; x6e]).

Definition te_name : bytes := [x74; x65].
Definition trailers_value : bytes :=
  [x74; x72; x61; x69; x6c; x65; x72; x73].
Definition host_name : bytes := [x68; x6f; x73; x74].
Definition cl_name : bytes :=
  [x63; x6f; x6e; x74; x65; x6e; x74; x2d;
   x6c; x65; x6e; x67; x74; x68].

(** RFC 9113 §8.2.2: connection-specific fields are forbidden, and TE
    may only carry "trailers". *)
Definition field_allowed (f : field) : bool :=
  negb (conn_specific (fst f))
  && (negb (bytes_eqb (fst f) te_name) || bytes_eqb (snd f) trailers_value).

Definition decimal (v : bytes) : option nat :=
  match v with
  | [] => None
  | _ =>
      fold_left
        (fun acc b =>
           match acc with
           | None => None
           | Some n =>
               if is_digit b then Some (n * 10 + (bnat b - 48)) else None
           end)
        v (Some 0)
  end.

(** RFC 9113 §8.1.1: a content-length must equal the sum of the DATA
    payload lengths.  Several content-length fields, or one that is not a
    number, are malformed. *)
Definition cl_consistent (fs : list field) (data : list bytes) : bool :=
  match filter (fun f => bytes_eqb (fst f) cl_name) fs with
  | [] => true
  | [f] =>
      match decimal (snd f) with
      | None => false
      | Some n => Nat.eqb n (length (concat data))
      end
  | _ => false
  end.

(** RFC 9113 §8.3.1: a server SHOULD treat a request whose Host differs
    from [:authority] as malformed -- the one SHOULD of this layer. *)
Definition host_agrees (a : option bytes) (fs : list field) : bool :=
  match filter (fun f => bytes_eqb (fst f) host_name) fs with
  | [] => true
  | [f] => match a with
           | None => true
           | Some av => bytes_eqb (snd f) av
           end
  | _ => false
  end.

(** *** Comparing Host with [:authority] after normalization

    §8.3.1 goes on: "The values of fields need to be normalized to compare
    them (see Section 6.2 of [RFC3986]).  An origin server can apply any
    normalization method, whereas other servers MUST perform scheme-based
    normalization (see Section 6.2.3 of [RFC3986]) of the two fields."
    [auth_norm] is that normalization for an authority, with the
    syntax-based steps it rests on: case (§6.2.2.1: the host and
    percent-encoding hex digits are case-insensitive), percent-encoding
    (§6.2.2.2: an encoded unreserved character is the character), and
    then the scheme-based step (§6.2.3: an empty port, or the scheme's
    default port, is the same as no port; http 80, https 443).  The
    receiver compares with it ([host_agrees_n]); a sender keeps the
    byte-for-byte rule ([host_agrees]), which is stricter
    ([host_agrees_norm]). *)
Definition is_unreserved (b : byte) : bool :=
  is_alpha b || is_digit b || byte_eqb b x2d || byte_eqb b x2e
  || byte_eqb b x5f || byte_eqb b x7e.

Definition hexval (b : byte) : option nat :=
  let n := bnat b in
  if in_range 48 57 b then Some (n - 48)
  else if in_range 65 70 b then Some (n - 55)
  else if in_range 97 102 b then Some (n - 87)
  else None.

Fixpoint pct_decode (v : bytes) : bytes :=
  match v with
  | b :: (h1 :: h2 :: rest) as t =>
      if byte_eqb b x25 then
        match hexval h1, hexval h2 with
        | Some x, Some y =>
            match Byte.of_nat (16 * x + y) with
            | Some d => if is_unreserved d then d :: pct_decode rest
                        else b :: pct_decode t
            | None => b :: pct_decode t
            end
        | _, _ => b :: pct_decode t
        end
      else b :: pct_decode t
  | _ => v
  end.

Fixpoint span_digits (l : bytes) : bytes * bytes :=
  match l with
  | b :: r => if is_digit b then let (d, rest) := span_digits r in (b :: d, rest)
              else ([], l)
  | [] => ([], [])
  end.

(** Host and port, split at a final ":" followed only by digits; an
    IPv6 literal ends in "]", so its colons are never taken for one. *)
Definition split_port (v : bytes) : bytes * option bytes :=
  let (drev, rest) := span_digits (rev v) in
  match rest with
  | c :: hrev => if byte_eqb c COLON then (rev hrev, Some (rev drev)) else (v, None)
  | [] => (v, None)
  end.

Definition s_http_n : bytes := [x68; x74; x74; x70].
Definition s_https_n : bytes := [x68; x74; x74; x70; x73].

Definition default_port (s : bytes) : option bytes :=
  if bytes_eqb (lower s) s_http_n then Some [x38; x30]
  else if bytes_eqb (lower s) s_https_n then Some [x34; x34; x33]
  else None.

Definition drop_port (s p : bytes) : bool :=
  Nat.eqb (length p) 0
  || match default_port s with Some d => bytes_eqb p d | None => false end.

Definition auth_norm (s v : bytes) : bytes :=
  let w := lower (pct_decode v) in
  match split_port w with
  | (h, Some p) => if drop_port s p then h else h ++ [COLON] ++ p
  | (h, None) => h
  end.

Definition host_agrees_n (s : bytes) (a : option bytes) (fs : list field) : bool :=
  match filter (fun f => bytes_eqb (fst f) host_name) fs with
  | [] => true
  | [f] => match a with
           | None => true
           | Some av => bytes_eqb (auth_norm s (snd f)) (auth_norm s av)
           end
  | _ => false
  end.

Theorem host_agrees_norm s a fs :
  host_agrees a fs = true -> host_agrees_n s a fs = true.
Proof.
  unfold host_agrees, host_agrees_n.
  destruct (filter (fun f => bytes_eqb (fst f) host_name) fs) as [|f [|g l]]; try (intros H; exact H).
  destruct a as [av|]; [|intros H; exact H].
  intros H. apply bytes_eqb_eq in H. rewrite H. apply bytes_eqb_eq. reflexivity.
Qed.

(** What the normalization identifies, and what it keeps apart. *)
Theorem auth_norm_cases :
  auth_norm s_http_n [x41; COLON; x38; x30] = auth_norm s_http_n [x61]          (** A:80 = a *)
  /\ auth_norm s_http_n [x61; COLON] = auth_norm s_http_n [x61]                 (** a: = a *)
  /\ auth_norm s_http_n [x25; x36; x31] = auth_norm s_http_n [x61]              (** %61 = a *)
  /\ auth_norm s_http_n [x25; x32; x66] = auth_norm s_http_n [x25; x32; x46]    (** %2f = %2F *)
  /\ auth_norm s_http_n [x25; x32; x46] <> auth_norm s_http_n [x2f]             (** %2F, reserved, stays *)
  /\ auth_norm s_http_n [x61; COLON; x34; x34; x33] <> auth_norm s_http_n [x61] (** a:443 <> a over http *)
  /\ auth_norm s_https_n [x61; COLON; x34; x34; x33] = auth_norm s_https_n [x61] (** but = over https *)
  /\ auth_norm s_http_n [x5b; x3a; x3a; x31; x5d; COLON; x38; x30]
     = auth_norm s_http_n [x5b; x3a; x3a; x31; x5d].                            (** [::1]:80 = [::1] *)
Proof. repeat split; vm_compute; first [reflexivity | discriminate]. Qed.

Definition pseudo_checks (l : PseudoLevel) (q : h2req) : bool :=
  pseudo_value_ok l PkMethod (q_method q)
  && pseudo_value_ok l PkScheme (q_scheme q)
  && pseudo_value_ok l PkPath (q_path q)
  && match q_authority q with
     | None => true
     | Some a => pseudo_value_ok l PkAuthority a
     end.

Definition field_checks (p : mprofile) (fs : list field) : bool :=
  forallb (fun f => name_ok (mp_name p) (fst f)
                    && value_ok (mp_value p) (snd f)
                    && field_allowed f) fs.

Definition guards (p : mprofile) (q : h2req) (data : list bytes) : bool :=
  field_checks p (q_fields q)
  && field_checks p (q_trailers q)
  && pseudo_checks (mp_pseudo p) q
  && cl_consistent (q_fields q) data
  && (negb (mp_host_check p) || host_agrees_n (q_scheme q) (q_authority q) (q_fields q)).

(** The message layer: a guard in front of a profile-free projection. *)
Definition accept (p : mprofile) (fs : list field) (data : list bytes)
                  (tr : list field) : option h2req :=
  match project fs data tr with
  | None => None
  | Some q => if guards p q data then Some q else None
  end.

(** ** The decision points are pure guards
    Nothing in this layer rewrites the message, so two receivers that
    both accept produce the same request.  Together with
    [H2Wire.assemble_profile_free] this covers the whole H2 front end:
    the profile decides whether, never what. *)
(** §8.3.1 at every profile: an accepted http(s) request has a
    non-empty [:path]. *)
Theorem accepted_http_path_nonempty p fs data tr q :
  accept p fs data tr = Some q -> http_scheme (q_scheme q) = true -> q_path q <> [].
Proof.
  unfold accept, project.
  destruct (existsb (fun f => is_pseudo (fst f)) tr); [discriminate|].
  destruct (split_pseudo false ps_empty fs) as [[ps regular]|]; [|discriminate].
  destruct (ps_method ps) as [m|]; [|discriminate].
  destruct (ps_scheme ps) as [sc|]; [|discriminate].
  destruct (ps_path ps) as [pa|]; [|discriminate].
  destruct (path_present sc pa) eqn:PP; [|discriminate].
  destruct (guards p _ data); [|discriminate].
  intros H. injection H as <-. cbn [q_scheme q_path]. intros Hs E. subst pa.
  unfold path_present in PP. rewrite Hs in PP. discriminate.
Qed.

Theorem accept_profile_free p1 p2 fs data tr q1 q2 :
  accept p1 fs data tr = Some q1 ->
  accept p2 fs data tr = Some q2 ->
  q1 = q2.
Proof.
  unfold accept. destruct (project fs data tr) as [q|]; [|discriminate].
  destruct (guards p1 q data); [|discriminate].
  destruct (guards p2 q data); [|discriminate].
  intros H1 H2. injection H1 as <-. injection H2 as <-. reflexivity.
Qed.

(** ** Monotonicity
    [level_le] and [pseudo_le] order the levels by strictness; a looser
    profile accepts whatever a stricter one accepts. *)
Definition level_le (l1 l2 : ValidationLevel) : bool :=
  match l1, l2 with
  | VMinimal, _ => true
  | VFull, VFull => true
  | VFull, VMinimal => false
  end.

Definition pseudo_le (l1 l2 : PseudoLevel) : bool :=
  match l1, l2 with
  | PlFieldValue, _ => true
  | PlByteClass, PlFieldValue => false
  | PlByteClass, _ => true
  | PlSyntax, PlSyntax => true
  | PlSyntax, _ => false
  end.

Definition mp_le (p q : mprofile) : bool :=
  level_le (mp_name p) (mp_name q)
  && level_le (mp_value p) (mp_value q)
  && pseudo_le (mp_pseudo p) (mp_pseudo q)
  && implb (mp_host_check p) (mp_host_check q).

(** The byte-level inclusions, checked over all 256 bytes. *)
Lemma name_byte_full_min b : name_byte_full b = true -> name_byte_min b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma value_byte_full_min b : value_byte_full b = true -> value_byte_min b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma pseudo_class_value_min b :
  pseudo_byte_class b = true -> value_byte_min b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma pseudo_class_no_ws b : pseudo_byte_class b = true -> is_ws b = false.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma forallb_impl {A} (f g : A -> bool) (l : list A) :
  (forall a, f a = true -> g a = true) -> forallb f l = true -> forallb g l = true.
Proof.
  intros H. induction l as [|a l IH]; [reflexivity|].
  simpl. intros Hl. apply andb_true_iff in Hl as [Ha Hl].
  rewrite (H a Ha), (IH Hl). reflexivity.
Qed.

Lemma name_ok_le l1 l2 n :
  level_le l1 l2 = true -> name_ok l2 n = true -> name_ok l1 n = true.
Proof.
  destruct l1, l2; try discriminate; intros _ H; try exact H.
  unfold name_ok in *. apply andb_true_iff in H as [Hl H].
  rewrite Hl. apply (forallb_impl _ _ _ name_byte_full_min H).
Qed.

Lemma value_ok_le l1 l2 v :
  level_le l1 l2 = true -> value_ok l2 v = true -> value_ok l1 v = true.
Proof.
  destruct l1, l2; try discriminate; intros _ H; try exact H.
  unfold value_ok in *. apply andb_true_iff in H as [Hl H].
  rewrite Hl. apply (forallb_impl _ _ _ value_byte_full_min H).
Qed.

Lemma last_in {A} (l : list A) (d : A) : l <> [] -> In (last l d) l.
Proof.
  destruct l as [|a l]; [congruence|]. intros _. revert a.
  induction l as [|b l IH]; intros a.
  - left. reflexivity.
  - right. apply (IH b).
Qed.

Lemma no_edge_ws_of_class v :
  forallb pseudo_byte_class v = true -> no_edge_ws v = true.
Proof.
  intros H.
  assert (Hall : forall z, In z v -> is_ws z = false).
  { rewrite forallb_forall in H. intros z Hz. apply pseudo_class_no_ws, H, Hz. }
  destruct v as [|b v']; [reflexivity|].
  assert (Hne : b :: v' <> []) by discriminate.
  unfold no_edge_ws.
  rewrite (Hall b (or_introl eq_refl)).
  rewrite (Hall _ (last_in (b :: v') b Hne)).
  reflexivity.
Qed.

(** Each syntax check implies the byte class, so the three levels are
    totally ordered by strictness. *)
Lemma tchar_class b : is_tchar b = true -> pseudo_byte_class b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma scheme_byte_class b : scheme_byte b = true -> pseudo_byte_class b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma vchar_class b : in_range 33 126 b = true -> pseudo_byte_class b = true.
Proof. destruct b; reflexivity || discriminate. Qed.

Lemma syntax_class k v :
  pseudo_value_ok PlSyntax k v = true -> forallb pseudo_byte_class v = true.
Proof.
  destruct k; cbn [pseudo_value_ok].
  - unfold method_syntax. intros H. apply andb_true_iff in H as [_ H].
    exact (forallb_impl _ _ _ tchar_class H).
  - unfold scheme_syntax. destruct v as [|b v']; [discriminate|].
    intros H. apply andb_true_iff in H as [_ H].
    exact (forallb_impl _ _ _ scheme_byte_class H).
  - unfold authority_syntax. intros H.
    refine (forallb_impl _ _ _ _ H). intros a Ha.
    apply andb_true_iff in Ha as [Ha _]. exact Ha.
  - unfold path_syntax. destruct v as [|b v']; [discriminate|].
    intros H. apply andb_true_iff in H as [_ H].
    exact (forallb_impl _ _ _ vchar_class H).
Qed.

Lemma pseudo_value_ok_le l1 l2 k v :
  pseudo_le l1 l2 = true ->
  pseudo_value_ok l2 k v = true -> pseudo_value_ok l1 k v = true.
Proof.
  destruct l1, l2; try discriminate; intros _ H; try exact H.
  - (* PlFieldValue from PlByteClass *)
    cbn [pseudo_value_ok] in *. unfold value_ok.
    rewrite (no_edge_ws_of_class v H). cbn [andb].
    exact (forallb_impl _ _ _ pseudo_class_value_min H).
  - (* PlFieldValue from PlSyntax *)
    cbn [pseudo_value_ok]. unfold value_ok.
    pose proof (syntax_class k v H) as Hc.
    rewrite (no_edge_ws_of_class v Hc). cbn [andb].
    exact (forallb_impl _ _ _ pseudo_class_value_min Hc).
  - (* PlByteClass from PlSyntax *)
    cbn [pseudo_value_ok]. exact (syntax_class k v H).
Qed.

(** ** A looser profile accepts whatever a stricter one accepts *)

Lemma field_checks_le p q fs :
  mp_le p q = true -> field_checks q fs = true -> field_checks p fs = true.
Proof.
  unfold mp_le. intros Hle Hq.
  apply andb_true_iff in Hle as [Hle _].
  apply andb_true_iff in Hle as [Hle Hp].
  apply andb_true_iff in Hle as [Hn Hv].
  unfold field_checks in *. refine (forallb_impl _ _ _ _ Hq).
  intros f Hf.
  apply andb_true_iff in Hf as [Hf Hallowed].
  apply andb_true_iff in Hf as [Hname Hvalue].
  rewrite (name_ok_le _ _ _ Hn Hname), (value_ok_le _ _ _ Hv Hvalue), Hallowed.
  reflexivity.
Qed.

Lemma pseudo_checks_le p q r :
  mp_le p q = true -> pseudo_checks (mp_pseudo q) r = true ->
  pseudo_checks (mp_pseudo p) r = true.
Proof.
  unfold mp_le. intros Hle Hq.
  apply andb_true_iff in Hle as [Hle _].
  apply andb_true_iff in Hle as [_ Hps].
  unfold pseudo_checks in *.
  apply andb_true_iff in Hq as [Hq Hauth].
  apply andb_true_iff in Hq as [Hq Hpath].
  apply andb_true_iff in Hq as [Hm Hs].
  rewrite (pseudo_value_ok_le _ _ _ _ Hps Hm),
          (pseudo_value_ok_le _ _ _ _ Hps Hs),
          (pseudo_value_ok_le _ _ _ _ Hps Hpath).
  cbn [andb]. destruct (q_authority r) as [a|]; [|reflexivity].
  exact (pseudo_value_ok_le _ _ _ _ Hps Hauth).
Qed.

Theorem accept_monotone p q fs data tr r :
  mp_le p q = true -> accept q fs data tr = Some r -> accept p fs data tr = Some r.
Proof.
  unfold accept. intros Hle H.
  destruct (project fs data tr) as [q0|] eqn:P; [|discriminate].
  destruct (guards q q0 data) eqn:G; [|discriminate].
  injection H as <-.
  unfold guards in G |- *.
  apply andb_true_iff in G as [G Ghost].
  apply andb_true_iff in G as [G Gcl].
  apply andb_true_iff in G as [G Gps].
  apply andb_true_iff in G as [Gf Gtr].
  rewrite (field_checks_le p q _ Hle Gf), (field_checks_le p q _ Hle Gtr),
          (pseudo_checks_le p q _ Hle Gps), Gcl.
  cbn [andb].
  destruct (mp_host_check p) eqn:HP; [|reflexivity].
  cbn [negb orb].
  unfold mp_le in Hle. apply andb_true_iff in Hle as [_ Himp].
  rewrite HP in Himp. cbn [implb] in Himp.
  rewrite Himp in Ghost. cbn [negb orb] in Ghost. rewrite Ghost. reflexivity.
Qed.

(** ** An invariant the translation layer needs
    An accepted message's content-length, if it has one, is the length of
    its content.  RFC 9113 §8.1.1 makes this a MUST, so it holds for
    every profile -- which is why H2.CL smuggling needs a deviation and
    cannot be built from RFC-internal choices
    ([docs/h2-h3-design.md] §6.3). *)
Theorem accept_cl_consistent p fs data tr r :
  accept p fs data tr = Some r -> cl_consistent (q_fields r) data = true.
Proof.
  unfold accept. destruct (project fs data tr) as [q0|]; [|discriminate].
  destruct (guards p q0 data) eqn:G; [|discriminate]. intros H.
  injection H as <-.
  unfold guards in G.
  apply andb_true_iff in G as [G _].
  apply andb_true_iff in G as [_ G]. exact G.
Qed.

(** ** Executable examples
    The three levels are not a hypothetical distinction: the same field
    list is accepted by one and rejected by another.  The second and
    third example are the concrete form of the finding in
    [docs/h2-h3-design.md] §6.2 -- a [:path] containing SP passes the
    level Go implements and fails the level nginx implements, and both
    are readings of RFC 9113 §8.3.1. *)

Definition fl_get : list field :=
  [(pname PkMethod, [x47; x45; x54]);                 (** GET *)
   (pname PkScheme, [x68; x74; x74; x70]);            (** http *)
   (pname PkPath, [x2f]);                             (** / *)
   (pname PkAuthority, [x61])].                       (** a *)

Definition p_loose := mkMProfile VMinimal VMinimal PlFieldValue false.
Definition p_strict := mkMProfile VFull VFull PlSyntax true.

Example ex_get_ok :
  match accept p_strict fl_get [] [] with
  | Some r => bytes_eqb (q_path r) [x2f] && bytes_eqb (q_method r) [x47; x45; x54]
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** [:path] = "/a /b": two spaces-separated words in the request line
    after translation. *)
Definition fl_sp_path : list field :=
  [(pname PkMethod, [x47; x45; x54]);
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f; x61; SP; x2f; x62]);
   (pname PkAuthority, [x61])].

Example ex_sp_path_loose :
  match accept p_loose fl_sp_path [] [] with
  | Some r => bytes_eqb (q_path r) [x2f; x61; SP; x2f; x62]
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_sp_path_strict : accept p_strict fl_sp_path [] [] = None.
Proof. vm_compute. reflexivity. Qed.

(** §8.3.1: an empty [:path] on an https request is malformed at every
    level, the loosest included (finding X5); on a scheme other than
    http(s) the RFC does not forbid it. *)
Definition fl_empty_path (sch : bytes) : list field :=
  [(pname PkMethod, [x47; x45; x54]);
   (pname PkScheme, sch);
   (pname PkPath, []);
   (pname PkAuthority, [x61])].

Example ex_empty_path_loose :
  accept p_loose (fl_empty_path [x68; x74; x74; x70; x73]) [] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example ex_empty_path_other_scheme :
  match accept p_loose (fl_empty_path [x78]) [] [] with
  | Some _ => true | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** A content-length that does not match the DATA total is malformed for
    every profile (RFC 9113 §8.1.1), [accept_cl_consistent]. *)
Definition fl_bad_cl : list field :=
  [(pname PkMethod, [x50; x4f; x53; x54]);            (** POST *)
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f]);
   (cl_name, [x35])].                                 (** content-length: 5 *)

Example ex_bad_cl_loose : accept p_loose fl_bad_cl [[x41]] [] = None.
Proof. vm_compute. reflexivity. Qed.

Example ex_good_cl_loose :
  match accept p_loose fl_bad_cl [[x41; x42; x43; x44; x45]] [] with
  | Some r => Nat.eqb (length (q_body r)) 5
  | None => false
  end = true.
Proof. vm_compute. reflexivity. Qed.

(** Transfer-Encoding is forbidden outright (RFC 9113 §8.2.2), so H2.TE
    smuggling needs a deviation, not an RFC-internal choice. *)
Definition fl_te : list field :=
  [(pname PkMethod, [x47; x45; x54]);
   (pname PkScheme, [x68; x74; x74; x70]);
   (pname PkPath, [x2f]);
   ([x74; x72; x61; x6e; x73; x66; x65; x72; x2d;
     x65; x6e; x63; x6f; x64; x69; x6e; x67],
    [x63; x68; x75; x6e; x6b; x65; x64])].            (** chunked *)

Example ex_te_rejected_everywhere :
  accept p_loose fl_te [] [] = None /\ accept p_strict fl_te [] [] = None.
Proof. split; vm_compute; reflexivity. Qed.
