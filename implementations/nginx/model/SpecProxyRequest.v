(** * ngx_http_proxy_create_request: a model of the bytes it writes

    Independent of C, CompCert and VST.  Bytes are their unsigned values
    (a [Z] in [0,255]).

    C function (nginx-1.31.10, src/http/modules/ngx_http_proxy_module.c):
      static ngx_int_t ngx_http_proxy_create_request(ngx_http_request_t *r);
    Builds the request nginx sends to the upstream: a length pass computes
    [len], [ngx_create_temp_buf] allocates it, a copy pass writes the
    request line, the Host line, the lines of the compiled
    [proxy_set_header] script, the client's header lines that the script's
    hash does not hide, and the empty line; then the body buffers the
    client sent are linked after it.

    [request] is what the copy pass writes on the path that the default
    configuration takes (no [proxy_method], [proxy_pass] without a URI and
    without variables, the request line's target kept as received, no
    [proxy_set_body], [proxy_pass_request_headers on],
    [proxy_http_version 1.1]): it is parametric in the header script
    ([es], one entry per [proxy_set_header Name $variable]), in the
    variable values the script reads ([vf]) and in the names the hash hides
    ([hidden]).  [Verif_pcr.v] proves the C code writes exactly
    [request ...] into a buffer of exactly that size.

    [proxy_vf], [default_entries] and [default_hidden] are what nginx
    compiles from [ngx_http_proxy_headers] (the default header list, no
    [proxy_set_header]): [Content-Length: $proxy_internal_body_length],
    [Transfer-Encoding: $proxy_internal_chunked], nine hidden names. *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Lemma Zlength_app {A} (a b : list A) : Zlength (a ++ b) = Zlength a + Zlength b.
Proof. rewrite !Zlength_correct, length_app. lia. Qed.

Definition crlf : list Z := [13; 10].
(** [" HTTP/1.1" CRLF] ([ngx_http_proxy_version_11]) *)
Definition s_http11 : list Z := [32; 72; 84; 84; 80; 47; 49; 46; 49; 13; 10].
(** ["Host: "] *)
Definition s_host : list Z := [72; 111; 115; 116; 58; 32].
(** [": "] *)
Definition colon_sp : list Z := [58; 32].

(** One header line as nginx writes it. *)
Definition line (k v : list Z) : list Z := k ++ colon_sp ++ v ++ crlf.

(** A client header line as [ngx_http_process_request_headers] stores it:
    the name, the value, and the lower-cased name ([h->lowcase_key]). *)
Record hdr := Hdr { hkey : list Z; hval : list Z; hlow : list Z }.

(** An entry of the compiled header script: the name, and the index of
    the one variable its value consists of. *)
Record hent := Hent { ekey : list Z; eidx : Z }.

Fixpoint zl_eqb (a b : list Z) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => (x =? y) && zl_eqb a' b'
  | _, _ => false
  end.

Lemma zl_eqb_eq a b : zl_eqb a b = true <-> a = b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b]; simpl; split; intro H;
    try discriminate; try reflexivity.
  - apply andb_true_iff in H as [H1 H2]. apply Z.eqb_eq in H1. apply IH in H2. congruence.
  - inversion H; subst. rewrite Z.eqb_refl. simpl. apply IH. reflexivity.
Qed.

Section Req.

(** The value of the variable [i] while the function runs ([None]: not
    found). *)
Variable vf : Z -> option (list Z).
(** The names in [headers->hash], lower case. *)
Variable hidden : list (list Z).

Definition vval (i : Z) : list Z := match vf i with Some v => v | None => [] end.

(** A script entry whose value is empty is skipped (val_len == 0). *)
Definition ent_line (e : hent) : list Z :=
  match vval (eidx e) with [] => [] | v => line (ekey e) v end.

Definition is_hidden (n : list Z) : bool := existsb (zl_eqb n) hidden.

Definition hdr_line (h : hdr) : list Z :=
  if is_hidden (hlow h) then [] else line (hkey h) (hval h).

Definition host_line (host : list Z) : list Z :=
  match host with [] => [] | _ => s_host ++ host ++ crlf end.

Definition request (m t host : list Z) (es : list hent) (hs : list hdr) : list Z :=
  m ++ [32] ++ t ++ s_http11 ++ host_line host ++ flat_map ent_line es ++
  flat_map hdr_line hs ++ crlf.

(** The sums the length pass computes. *)
Definition ent_len (e : hent) : Z :=
  match vval (eidx e) with [] => 0 | v => Zlength (ekey e) + 2 + Zlength v + 2 end.

Definition hdr_len (h : hdr) : Z :=
  if is_hidden (hlow h) then 0 else Zlength (hkey h) + 2 + Zlength (hval h) + 2.

Definition host_len (host : list Z) : Z :=
  match host with [] => 0 | _ => 6 + Zlength host + 2 end.

Fixpoint sum {A} (f : A -> Z) (l : list A) : Z :=
  match l with [] => 0 | x :: l' => f x + sum f l' end.

Lemma ent_line_len e : Zlength (ent_line e) = ent_len e.
Proof.
  unfold ent_line, ent_len, line. destruct (vval (eidx e)) as [|x v]; [reflexivity|].
  rewrite !Zlength_app. unfold colon_sp, crlf. rewrite !Zlength_correct. simpl length. lia.
Qed.

Lemma hdr_line_len h : Zlength (hdr_line h) = hdr_len h.
Proof.
  unfold hdr_line, hdr_len, line. destruct (is_hidden (hlow h)); [reflexivity|].
  rewrite !Zlength_app. unfold colon_sp, crlf. rewrite !Zlength_correct. simpl length. lia.
Qed.

Lemma flat_map_len {A} (f : A -> list Z) g l :
  (forall x, Zlength (f x) = g x) -> Zlength (flat_map f l) = sum g l.
Proof.
  intro H. induction l as [|x l IH]; [reflexivity|]. simpl. rewrite Zlength_app, H, IH. reflexivity.
Qed.

Lemma request_len m t host es hs :
  Zlength (request m t host es hs) =
  Zlength m + 1 + 11 + 2 + Zlength t + host_len host + sum ent_len es + sum hdr_len hs.
Proof.
  unfold request. rewrite !Zlength_app.
  rewrite (flat_map_len _ _ _ ent_line_len), (flat_map_len _ _ _ hdr_line_len).
  replace (Zlength (host_line host)) with (host_len host)
    by (destruct host; [reflexivity|]; unfold host_line, host_len; rewrite !Zlength_app;
        unfold s_host, crlf; rewrite !Zlength_correct; simpl length; lia).
  unfold s_http11, crlf. rewrite !(Zlength_correct [_]), !(Zlength_correct (_ :: _ :: _)). simpl length. lia.
Qed.

End Req.

(** ** The default header script *)

(** [ngx_sprintf(v->data, "%O", n)] for [n >= 0]: decimal, no leading zero. *)
Fixpoint dec_aux (fuel : nat) (n : Z) (acc : list Z) : list Z :=
  match fuel with
  | O => acc
  | S f => let acc' := (48 + n mod 10) :: acc in
           if n <? 10 then acc' else dec_aux f (n / 10) acc'
  end.

Definition dec (n : Z) : list Z := dec_aux 64 n [].

Definition s_chunked : list Z := [99; 104; 117; 110; 107; 101; 100].

(** [$proxy_internal_body_length] (index [icl]) and [$proxy_internal_chunked]
    (index [ite]), from [ngx_http_proxy_internal_body_length_variable] and
    [ngx_http_proxy_internal_chunked_variable]: [ctx->internal_body_length]
    in decimal unless it is negative, ["chunked"] if
    [ctx->internal_chunked]. *)
Definition proxy_vf (icl ite : Z) (ibl : Z) (ich : bool) (i : Z) : option (list Z) :=
  if i =? icl then (if ibl <? 0 then None else Some (dec ibl))
  else if i =? ite then (if ich then Some s_chunked else None)
  else None.

Definition s_Content_Length : list Z :=
  [67; 111; 110; 116; 101; 110; 116; 45; 76; 101; 110; 103; 116; 104].
Definition s_Transfer_Encoding : list Z :=
  [84; 114; 97; 110; 115; 102; 101; 114; 45; 69; 110; 99; 111; 100; 105; 110; 103].

(** [ngx_http_proxy_init_headers] over [ngx_http_proxy_headers]: the
    entries with a non-empty value, in order. *)
Definition default_entries (icl ite : Z) : list hent :=
  [Hent s_Content_Length icl; Hent s_Transfer_Encoding ite].

(** Every name of [ngx_http_proxy_headers] goes into the hash, lower case
    ([ngx_hash_init] stores names with [ngx_strlow]). *)
Definition default_hidden : list (list Z) :=
  [ [104; 111; 115; 116];                                              (* host *)
    [99; 111; 110; 110; 101; 99; 116; 105; 111; 110];                  (* connection *)
    [112; 114; 111; 120; 121; 45; 99; 111; 110; 110; 101; 99; 116; 105; 111; 110];
                                                                       (* proxy-connection *)
    [99; 111; 110; 116; 101; 110; 116; 45; 108; 101; 110; 103; 116; 104];
                                                                       (* content-length *)
    [116; 114; 97; 110; 115; 102; 101; 114; 45; 101; 110; 99; 111; 100; 105; 110; 103];
                                                                       (* transfer-encoding *)
    [116; 101];                                                        (* te *)
    [107; 101; 101; 112; 45; 97; 108; 105; 118; 101];                  (* keep-alive *)
    [101; 120; 112; 101; 99; 116];                                     (* expect *)
    [117; 112; 103; 114; 97; 100; 101] ].                              (* upgrade *)
