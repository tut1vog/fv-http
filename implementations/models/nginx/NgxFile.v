(** * DELTA-O84 (file NgxFile): the response of nginx 1.31.10 for a file

    What the configuration conf/nginx.conf that comes with nginx does with a
    request for a file: which response it makes, from the method, the fields
    of the request that it looks at, and what the file system answered.
    Transcribed by hand; that it follows from the C code is not proved.
    - [static]: ngx_http_static_handler (ngx_http_static_module.c, 49 to 278);
    - [index]: ngx_http_index_handler, ngx_http_index_test_dir and
      ngx_http_index_error (ngx_http_index_module.c, 97 to 395), for
      "index index.html index.htm";
    - [pick]: both, and the end of the content phase
      (ngx_http_core_module.c, 1336 to 1350);
    - [conds]: ngx_http_not_modified_header_filter and its tests
      (ngx_http_not_modified_filter_module.c, 55 to 256);
    - [ranges]: ngx_http_range_header_filter and ngx_http_range_parse
      (ngx_http_range_filter_module.c, 147 to 424), "max_ranges" by default;
    - [single], [multi]: the two forms of a 206 (428 to 610 and 730 to 960);
    - [reply]: all of it, with "error_page 500 502 503 504 /50x.html".

    A response has a plan: the octets that are given, and the places of the
    file that are to be sent.  The header filter writes the length that the C
    code computed beside that, [m_len].
    - [reply_len]: the two are the same number, for every response;
    - [parts_ok]: each part lies in the file, and is not empty;
    - [single_exact], [single_field]: a 206 with one part has just the octets
      that its Content-Range names, as HF writes that field;
    - [reply_codes]: the codes; [range_codes], [cond_codes]: what a 206, 416,
      304 or 412 needs; [error_code]: an error page is never one of the four;
    - [cut_is_412]: the response behind which the connection is always closed
      is the 412 of the filter, and only it.

    Abstract: the reader of a date, the media type, the text of the pages,
    and the file that a URI names.  Outside: other configurations; a request
    without a version.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar H1Ser Conditional Range.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Set Default Goal Selector "!".

(** ** The request, as the handlers and the filters see it *)
Inductive meth := Get | Head | Post | Other.
Definition meth_eqb (a b : meth) : bool := match a, b with Get, Get | Head, Head | Post, Post | Other, Other => true | _, _ => false end.
(** [a_dir]: the URI ends with a slash.  The fields are the values as the
    parser left them; of several Range lines nginx keeps the first, and two of
    any of the others is a 400 before the handler. *)
Record ask := Ask { a_meth : meth; a_dir : bool; a_im : option bytes; a_ius : option bytes; a_inm : option bytes; a_ims : option bytes; a_range : option bytes; a_ifr : option bytes }.

(** ** The file system's answers *)
Inductive errno := ENone | ENoent | ENotdir | ELong | EAcces | ELoop | EOther.
Record stat := Stat { t_size : Z; t_time : Z }.
Inductive opened := No (e : errno) | IsDir | Odd | IsFile (f : stat).
(** What the calls for one request gave: for the two index files, for their
    directory, for the file itself, and for 50x.html. *)
Record world := World { w_index : list opened; w_dir : opened; w_file : opened; w_50x : opened }.

(** ** Which file, or which status *)
Inductive picked := Status (c : nat) | Serve (f : stat) | Pass.
Definition open_code (e : errno) : nat := match e with ENoent | ENotdir | ELong => 404 | EAcces | ELoop => 403 | ENone | EOther => 500 end.
Definition static (m : meth) (dir : bool) (o : opened) : picked := match m with
  | Other => Status 405
  | _ => if dir then Pass else match o with No e => Status (open_code e) | IsDir => Status 301 | Odd => Status 404 | IsFile f => if meth_eqb m Post then Status 405 else Serve f end end.
(** [None]: the search goes on. *)
Definition test_dir (o : opened) : option nat := match o with
  | IsDir => None | No EAcces => None | No ELoop => Some 403%nat | No ENoent => Some 404%nat | _ => Some 500%nat end.
Inductive found := FStatus (c : nat) | FRedirect | FNone.
Fixpoint index (l : list opened) (d : opened) (tested : bool) : found := match l with
  | [] => FNone
  | No e :: l' => match e with
    | ENone => FStatus 500 | ELoop => FStatus 403 | EAcces => FStatus 403 | ENotdir | ELong => FStatus 404
    | ENoent => match (if tested then None else test_dir d) with Some c => FStatus c | None => index l' d true end
    | EOther => match (if tested then None else test_dir d) with Some c => FStatus c | None => FStatus 500 end end
  | _ :: _ => FRedirect end.
(** The index handler is asked first.  Its redirect is to a name without a
    slash at the end, which is opened anew. *)
Definition pick (m : meth) (dir : bool) (w : world) : picked :=
  let none p := match p with Pass => Status (if dir then 403 else 404) | _ => p end in
  if dir && negb (meth_eqb m Other) then match index (w_index w) (w_dir w) false with FStatus c => Status c | FRedirect => static m false (w_file w) | FNone => none (static m true (w_file w)) end
  else none (static m dir (w_file w)).

(** ** The conditions *)
Fixpoint ows (u : bytes) : bytes := match u with b :: r => if is_sp_htab b then ows r else u | [] => [] end.
Fixpoint to_comma (u : bytes) : bytes := match u with b :: r => if byte_eqb b COMMA then u else to_comma r | [] => [] end.
Fixpoint ows_commas (u : bytes) : bytes := match u with b :: r => if is_sp_htab b || byte_eqb b COMMA then ows_commas r else u | [] => [] end.
Definition bare (weak : bool) (u : bytes) : bytes := if weak && (2 <? length u)%nat && bytes_eqb (firstn 2 u) [x57; x2f] then skipn 2 u else u.
Fixpoint tags (n : nat) (weak : bool) (tag u : bytes) : bool := match n with O => false | S n => match u with
  | [] => false
  | _ => let u := bare weak u in
    if (length u <? length tag)%nat then false
    else if bytes_eqb (firstn (length tag) u) tag then match ows (skipn (length tag) u) with [] => true | b :: r => if byte_eqb b COMMA then true else tags n weak tag (ows_commas (to_comma (b :: r))) end
    else tags n weak tag (ows_commas (to_comma u)) end end.
Definition s_star : bytes := [x2a].
(** ngx_http_test_if_match *)
Definition if_match (tag : option bytes) (v : bytes) (weak : bool) : bool := bytes_eqb v s_star || match tag with Some t => tags (S (length v)) weak t v | None => false end.
(** [r->headers_out.etag] and [last_modified_time]; -1 if there is none. *)
Record valid := Valid { v_tag : option bytes; v_time : Z }.
Inductive cond := Goes | NotModified | Failed.
Section RESPONSE.
Variable date : bytes -> Z.                                     (* ngx_parse_http_time: -1 if it is none *)
Definition unmodified_since (v : valid) (d : bytes) : bool := negb (v_time v =? -1) && (v_time v <=? date d).
(** "if_modified_since exact", the default. *)
Definition modified_since (v : valid) (d : bytes) : bool := (v_time v =? -1) || negb (date d =? v_time v).
Definition has {A : Type} (o : option A) : bool := match o with Some _ => true | None => false end.
Definition holds_of {A : Type} (f : A -> bool) (o : option A) : bool := match o with Some v => f v | None => false end.
Definition conds (v : valid) (a : ask) : cond :=
  if holds_of (fun d => negb (unmodified_since v d)) (a_ius a) then Failed
  else if holds_of (fun l => negb (if_match (v_tag v) l false)) (a_im a) then Failed
  else if has (a_ims a) || has (a_inm a) then
    if holds_of (modified_since v) (a_ims a) then Goes else if holds_of (fun l => negb (if_match (v_tag v) l true)) (a_inm a) then Goes else NotModified
  else Goes.

(** ** The ranges *)
Definition off_max : Z := 2 ^ 63 - 1.
Fixpoint blanks (u : bytes) : bytes := match u with b :: r => if byte_eqb b SP then blanks r else u | [] => [] end.
Fixpoint number (n : Z) (u : bytes) : option (Z * bytes) := match u with
  | b :: r => match dig b with Some d => let n := n * 10 + Z.of_nat d in if n <=? off_max then number n r else None | None => Some (n, u) end
  | [] => Some (n, []) end.
Definition starts_digit (u : bytes) : bool := match u with b :: _ => has (dig b) | [] => false end.
(** At the end of one range: the end of the value, or a comma. *)
Definition ends (u : bytes) : option bytes := match blanks u with [] => Some [] | b :: r => if byte_eqb b COMMA then Some (b :: r) else None end.
Definition clamp (len e : Z) : Z := if len <=? e then len else e + 1.
Definition one (len : Z) (u : bytes) : option (Z * Z * bytes) := match blanks u with
  | [] => None
  | b :: r =>
    if byte_eqb b x2d then
      if starts_digit r then match number 0 r with Some (n, r1) => match ends r1 with Some t => Some (if n <? len then len - n else 0, clamp len (len - 1), t) | None => None end | None => None end else None
    else if starts_digit (b :: r) then match number 0 (b :: r) with
      | Some (s, r1) => match blanks r1 with
        | c :: r2 => if byte_eqb c x2d then match ends r2 with Some t => Some (s, len, t) | None =>
              let r3 := blanks r2 in if starts_digit r3 then match number 0 r3 with Some (e, r4) => match ends r4 with Some t => Some (s, clamp len e, t) | None => None end | None => None end else None end else None
        | [] => None end
      | None => None end else None end.
(** [RNo]: 416.  [RAll]: the whole file, as if no range was asked for. *)
Inductive ranged := RNo | RAll | RParts (l : list (Z * Z)).
Definition settle (len : Z) (l : list (Z * Z)) (size : Z) : ranged := match l with
  | [] => RNo | [_] => RParts l
  | _ => if (len <? size) || (len + 4096 <? size + Z.of_nat (length l) * 256) then RAll else RParts l end.
Fixpoint go (n : nat) (len : Z) (l : list (Z * Z)) (size : Z) (u : bytes) : ranged := match n with O => RNo | S n => match one len u with
  | None => RNo
  | Some (s, e, t) => let next l size := match t with [] => settle len l size | _ :: r => go n len l size r end in
    if s <? e then if off_max - (e - s) <? size then RNo else next (l ++ [(s, e)]) (size + (e - s))
    else if s =? 0 then RAll else next l size end end.
Definition s_bytes_eq : bytes := s_bytes ++ [x3d].
Definition ranges (v : valid) (len : Z) (a : ask) : ranged := match a_range a with
  | None => RAll
  | Some r => if (length r <? 7)%nat || negb (bytes_eqb (lower (firstn 6 r)) s_bytes_eq) then RAll else
    let parse := go (S (length r)) len [] 0 (skipn 6 r) in match a_ifr a with
    | None => parse
    | Some i => if (2 <=? length i)%nat && byte_eqb (last i x00) x22 then (if holds_of (bytes_eqb i) (v_tag v) then parse else RAll)
      else if negb (v_time v =? -1) && (date i =? v_time v) then parse else RAll end end.

(** ** The response *)
Inductive piece := Lit (b : bytes) | Part (s e : Z).
Definition extent (p : piece) : Z := match p with Lit b => Z.of_nat (length b) | Part s e => e - s end.
Definition extents (l : list piece) : Z := fold_right (fun p z => extent p + z) 0 l.
(** [m_shown]: the value of Content-Range.  [m_cut]: made by
    ngx_http_filter_finalize_request, which has the connection closed. *)
Record made := Made { m_code : nat; m_len : option Z; m_plan : list piece; m_shown : option bytes; m_cut : bool }.
Variable page : nat -> bytes.                                   (* ngx_http_error_pages, the tail, and the padding *)
Variable media : bytes.                                         (* Content-Type of the file *)
Variable mark : bytes.                                          (* the 20 digits of the boundary *)
Definition decz (z : Z) : bytes := dec (Z.to_nat z).
Definition error (c : nat) : made := Made c (Some (Z.of_nat (length (page c)))) [Lit (page c)] None false.
Definition span (len s e : Z) : bytes := decz s ++ x2d :: decz (e - 1) ++ x2f :: decz len.
Definition single (len s e : Z) : made := Made 206 (Some (e - s)) [Part s e] (Some (s_bytes ++ SP :: span len s e)) false.
Definition s_type : bytes := [x43; x6f; x6e; x74; x65; x6e; x74; x2d; x54; x79; x70; x65; x3a; x20].              (* "Content-Type: " *)
Definition s_range_b : bytes := [x43; x6f; x6e; x74; x65; x6e; x74; x2d; x52; x61; x6e; x67; x65; x3a; x20] ++ s_bytes ++ [SP]. (* "Content-Range: bytes " *)
Definition front : bytes := CRLF_b ++ [x2d; x2d] ++ mark ++ CRLF_b ++ s_type ++ media ++ CRLF_b ++ s_range_b.
Definition shown_in (len s e : Z) : bytes := span len s e ++ CRLF_b ++ CRLF_b.
Definition tail : bytes := CRLF_b ++ [x2d; x2d] ++ mark ++ [x2d; x2d] ++ CRLF_b.
(** The sum in ngx_http_range_multipart_header; 20 is NGX_ATOMIC_T_LEN. *)
Definition multi_len (len : Z) (l : list (Z * Z)) : Z :=
  fold_left (fun z r => z + (Z.of_nat (length front) + Z.of_nat (length (shown_in len (fst r) (snd r))) + (snd r - fst r))) l (4 + 20 + 4).
Definition multi (len : Z) (l : list (Z * Z)) : made :=
  Made 206 (Some (multi_len len l)) (flat_map (fun r => [Lit front; Lit (shown_in len (fst r) (snd r)); Part (fst r) (snd r)]) l ++ [Lit tail]) None false.
Definition whole_file (c : nat) (f : stat) : made := Made c (Some (t_size f)) [Part 0 (t_size f)] None false.
Definition cut_412 : made := Made 412 (Some (Z.of_nat (length (page 412)))) [Lit (page 412)] None true.
Definition only_304 : made := Made 304 None [] None false.
Definition unsatisfied (len : Z) : made := Made 416 (Some (Z.of_nat (length (page 416)))) [Lit (page 416)] (Some (s_bytes ++ [SP; x2a; x2f] ++ decz len)) false.
Variable etag : stat -> bytes.                                  (* ngx_http_set_etag *)
Definition valid_of (f : stat) : valid := Valid (Some (etag f)) (t_time f).
Definition serve (a : ask) (f : stat) : made := let v := valid_of f in match conds v a with
  | Failed => cut_412 | NotModified => only_304
  | Goes => match ranges v (t_size f) a with RNo => unsatisfied (t_size f) | RAll => whole_file 200 f | RParts [(s, e)] => single (t_size f) s e | RParts l => multi (t_size f) l end end.
(** ngx_http_special_response_handler.  For a 500 the page is the file
    50x.html: the status stays, so neither filter does anything; if that file
    cannot be served, it is the status of that. *)
Definition failed (m : meth) (w : world) (c : nat) : made :=
  if (c =? 500)%nat then match static (if meth_eqb m Head then Head else Get) false (w_50x w) with Serve f => whole_file 500 f | Status c' => error c' | Pass => error 404 end else error c.
Definition reply (a : ask) (w : world) : made := match pick (a_meth a) (a_dir a) w with Status c => failed (a_meth a) w c | Serve f => serve a f | Pass => error 404 end.
(** The body that is sent with it. *)
Definition sent_plan (m : meth) (r : made) : list piece := if meth_eqb m Head then [] else m_plan r.

(** ** The ranges lie in the file *)
Definition in_file (len : Z) (r : Z * Z) : Prop := 0 <= fst r < snd r /\ snd r <= len.
Lemma number_ge u : forall n m r, 0 <= n -> number n u = Some (m, r) -> 0 <= m.
Proof.
  induction u as [|b u IH]; intros n m r N E; cbn in E; [injection E as <- <-; exact N|]. destruct (dig b); [|injection E as <- <-; exact N].
  destruct (_ <=? _); [|discriminate E]. apply (IH _ _ _) in E; lia.
Qed.
Lemma one_in len u s e t : 0 <= len -> one len u = Some (s, e, t) -> 0 <= s /\ e <= len.
Proof.
  intros L E. unfold one in E. assert (C : forall x, clamp len x <= len) by (intros x; unfold clamp; destruct (Z.leb_spec len x); lia). destruct (blanks u) as [|b r]; [discriminate E|]. destruct (byte_eqb b x2d).
  - destruct (starts_digit r); [|discriminate E]. destruct (number 0 r) as [[n r1]|] eqn:N; [|discriminate E]. apply number_ge in N; [|lia]. destruct (ends r1); [|discriminate E]. injection E as <- <- <-. split; [|apply C]. destruct (Z.ltb_spec n len); lia.
  - destruct (starts_digit (b :: r)); [|discriminate E]. destruct (number 0 (b :: r)) as [[n r1]|] eqn:N; [|discriminate E]. apply number_ge in N; [|lia]. destruct (blanks r1) as [|c r2]; [discriminate E|]. destruct (byte_eqb c x2d); [|discriminate E].
    destruct (ends r2); [injection E as <- <- <-; lia|]. cbv zeta in E. destruct (starts_digit (blanks r2)); [|discriminate E]. destruct (number 0 (blanks r2)) as [[e1 r4]|]; [|discriminate E]. destruct (ends r4); [|discriminate E]. injection E as <- <- <-. auto.
Qed.
Lemma settle_in len l size p : settle len l size = RParts p -> p = l /\ l <> [].
Proof. unfold settle. destruct l as [|x [|y l]]; [discriminate|intros [= <-]; split; [reflexivity|discriminate]|]. destruct (_ || _); [discriminate|]. intros [= <-]. split; [reflexivity|discriminate]. Qed.
Lemma go_in len n : 0 <= len -> forall l size u p, Forall (in_file len) l -> go n len l size u = RParts p -> Forall (in_file len) p /\ p <> [].
Proof.
  intros L. induction n as [|n IH]; intros l size u p F E; [discriminate E|]. cbn [go] in E. destruct (one len u) as [[[s e] t]|] eqn:O; [|discriminate E]. apply one_in in O as (O1 & O2); [|exact L]. cbv zeta in E.
  assert (Nx : forall l size, Forall (in_file len) l -> match t with [] => settle len l size | _ :: r => go n len l size r end = RParts p -> Forall (in_file len) p /\ p <> []).
  { intros l1 z F1 E1. destruct t; [apply settle_in in E1 as (-> & N); auto|exact (IH _ _ _ _ F1 E1)]. }
  destruct (Z.ltb_spec s e) as [Q|Q]; [destruct (_ <? size); [discriminate E|]; refine (Nx _ _ _ E); apply Forall_app; split; [exact F|]; repeat constructor; cbn; lia|]. destruct (s =? 0); [discriminate E|exact (Nx _ _ F E)].
Qed.
Theorem parts_ok v len a p : 0 <= len -> ranges v len a = RParts p -> Forall (in_file len) p /\ p <> [].
Proof.
  intros L E. unfold ranges in E. destruct (a_range a) as [r|]; [|discriminate E]. destruct (_ || _); [discriminate E|]. cbv zeta in E.
  destruct (a_ifr a) as [i|]; [destruct (_ && _); [destruct (holds_of _ _)|destruct (_ && _)]; try discriminate E|]; exact (go_in _ _ L _ _ _ _ (Forall_nil _) E).
Qed.

(** ** The length that is written is the length of the plan *)
Lemma extents_app l k : extents (l ++ k) = extents l + extents k.
Proof. induction l as [|p l IH]; [reflexivity|]. cbn. unfold extents in *. rewrite IH. lia. Qed.
Theorem multi_len_is len l : length mark = 20%nat -> multi_len len l = extents (m_plan (multi len l)).
Proof.
  intros M. cbn [multi m_plan]. rewrite extents_app. unfold multi_len.
  assert (G : forall z, fold_left (fun z r => z + (Z.of_nat (length front) + Z.of_nat (length (shown_in len (fst r) (snd r))) + (snd r - fst r))) l z = z + extents (flat_map (fun r => [Lit front; Lit (shown_in len (fst r) (snd r)); Part (fst r) (snd r)]) l)).
  { induction l as [|r l IH]; intros z; cbn [fold_left flat_map]; [cbn; lia|]. rewrite IH, extents_app. match goal with |- context [extents [?a; ?b; ?c]] => change (extents [a; b; c]) with (extent a + (extent b + (extent c + 0))) end. cbn [extent]. lia. }
  assert (T : length tail = 28%nat) by (unfold tail; rewrite !length_app, M; reflexivity).
  rewrite G. change (extents [Lit tail]) with (Z.of_nat (length tail) + 0). rewrite T. lia.
Qed.
Definition len_right (r : made) : Prop := match m_len r with Some z => z = extents (m_plan r) | None => m_plan r = [] end.
Lemma serve_cases a f : 0 <= t_size f -> serve a f = cut_412 \/ serve a f = only_304 \/ serve a f = unsatisfied (t_size f) \/ serve a f = whole_file 200 f \/
  (exists s e, in_file (t_size f) (s, e) /\ serve a f = single (t_size f) s e) \/ exists l, (2 <= length l)%nat /\ Forall (in_file (t_size f)) l /\ serve a f = multi (t_size f) l.
Proof.
  intros L. unfold serve. cbv zeta. destruct (conds (valid_of f) a); auto. destruct (ranges (valid_of f) (t_size f) a) as [| |p] eqn:E; auto. destruct (parts_ok _ _ _ _ L E) as (F & N). destruct p as [|(s, e) [|r p]]; [destruct (N eq_refl)| |].
  - inversion_clear F. eauto 9.
  - do 5 right. eexists. split; [|split; [exact F|reflexivity]]. cbn. lia.
Qed.
Lemma serve_len a f : length mark = 20%nat -> 0 <= t_size f -> len_right (serve a f).
Proof. intros M L. destruct (serve_cases a f L) as [->|[->|[->|[->|[(s & e & _ & ->)|(l & _ & _ & ->)]]]]]; unfold len_right; cbn; try lia; try reflexivity. exact (multi_len_is _ _ M). Qed.
(** The sizes that fstat gives are not negative. *)
Definition sized (o : opened) : Prop := match o with IsFile f => 0 <= t_size f | _ => True end.
Lemma static_serves m d o f : static m d o = Serve f -> o = IsFile f /\ m <> Post /\ m <> Other.
Proof. unfold static. destruct m; try discriminate; destruct d; try discriminate; destruct o; try discriminate; cbn; intros [= <-]; split; [reflexivity|split; discriminate|reflexivity|split; discriminate]. Qed.
Lemma pick_serves m d w f : pick m d w = Serve f -> w_file w = IsFile f /\ (m = Get \/ m = Head).
Proof.
  assert (G : forall b, static m b (w_file w) = Serve f -> w_file w = IsFile f /\ (m = Get \/ m = Head)) by (intros b E; apply static_serves in E as (E & N1 & N2); split; [exact E|destruct m; auto; contradiction]).
  unfold pick. cbv zeta. destruct (_ && _); [destruct (index _ _ _); [discriminate|apply G|destruct (static m true (w_file w)) eqn:E; try discriminate; intros [= ->]; exact (G _ E)]|destruct (static m d (w_file w)) eqn:E; try discriminate; intros [= ->]; exact (G _ E)].
Qed.
Lemma error_len c : len_right (error c). Proof. unfold len_right. cbn. lia. Qed.
Lemma failed_len m w c : len_right (failed m w c).
Proof. unfold failed. destruct (c =? 500)%nat; [|apply error_len]. destruct (static _ _ _); [apply error_len|unfold len_right; cbn; lia|apply error_len]. Qed.
Theorem reply_len a w : length mark = 20%nat -> sized (w_file w) -> len_right (reply a w).
Proof.
  intros M S. unfold reply. destruct (pick (a_meth a) (a_dir a) w) as [c|f|] eqn:E; [apply failed_len| |apply error_len]. apply pick_serves in E as (E & _). rewrite E in S. exact (serve_len _ _ M S).
Qed.

(** ** A part of the file, in the terms of HF *)
Lemma single_field len s e : m_shown (single len s e) = Some (content_range (CRSat (Z.to_nat s) (Z.to_nat (e - 1)) (Z.to_nat len))).
Proof. reflexivity. Qed.
Lemma unsatisfied_field len : m_shown (unsatisfied len) = Some (content_range (CRUnsat (Z.to_nat len))).
Proof. reflexivity. Qed.

(** ** The codes *)
Definition error_codes : list nat := [301; 403; 404; 405; 500]%nat.
Lemma static_code m d o c : static m d o = Status c -> In c error_codes.
Proof. unfold static. destruct m, d; try discriminate; try (intros [= <-]; cbn; tauto); destruct o as [[]| | |]; cbn; try discriminate; intros [= <-]; cbn; tauto. Qed.
Lemma test_code d c : test_dir d = Some c -> In c error_codes.
Proof. unfold test_dir. destruct d as [[]| | |]; try discriminate; intros [= <-]; cbn; tauto. Qed.
Lemma index_code l d : forall b c, index l d b = FStatus c -> In c error_codes.
Proof.
  induction l as [|o l IH]; intros b c E; [discriminate E|]. destruct o as [e| | |]; try discriminate E. cbn in E. destruct e; try (injection E as <-; cbn; tauto).
  - destruct b; [exact (IH _ _ E)|]. destruct (test_dir d) eqn:T; [injection E as <-; exact (test_code _ _ T)|exact (IH _ _ E)].
  - destruct b; [injection E as <-; cbn; tauto|]. destruct (test_dir d) eqn:T; injection E as <-; [exact (test_code _ _ T)|cbn; tauto].
Qed.
Lemma pick_code m d w c : pick m d w = Status c -> In c error_codes.
Proof.
  unfold pick. cbv zeta.
  assert (G : forall b, match static m b (w_file w) with Pass => Status (if d then 403 else 404) | _ => static m b (w_file w) end = Status c -> In c error_codes) by (intros b; destruct (static m b (w_file w)) eqn:E; [intros [= <-]; exact (static_code _ _ _ _ E)|discriminate|intros [= <-]; destruct d; cbn; tauto]).
  destruct (_ && _); [|apply G]. destruct (index _ _ _) eqn:E; [intros [= <-]; exact (index_code _ _ _ _ E)|intros Q; exact (static_code _ _ _ _ Q)|apply G].
Qed.
Lemma failed_code m w c : In c error_codes -> In (m_code (failed m w c)) error_codes /\ m_cut (failed m w c) = false.
Proof. intros I. unfold failed. destruct (c =? 500)%nat; [|auto]. destruct (static _ _ _) eqn:E; (split; [|reflexivity]); [exact (static_code _ _ _ _ E)|cbn; tauto|cbn; tauto]. Qed.
(** A response to a condition or to a range is made only for a file that was
    opened, and only for GET and HEAD. *)
Theorem error_code a w : ~ In (m_code (reply a w)) error_codes -> exists f, w_file w = IsFile f /\ (a_meth a = Get \/ a_meth a = Head) /\ reply a w = serve a f.
Proof.
  unfold reply. destruct (pick (a_meth a) (a_dir a) w) as [c|f|] eqn:E; [intros N; destruct (N (proj1 (failed_code _ _ _ (pick_code _ _ _ _ E))))|intros _; apply pick_serves in E as (E & M); eauto|intros N; destruct N; cbn; tauto].
Qed.
Definition file_codes : list nat := ([200; 206; 304; 412; 416] ++ error_codes)%nat.
Theorem reply_codes a w : sized (w_file w) -> In (m_code (reply a w)) file_codes.
Proof.
  intros S. apply in_or_app. destruct (in_dec Nat.eq_dec (m_code (reply a w)) error_codes) as [I|N]; [right; exact I|left]. destruct (error_code _ _ N) as (f & E & _ & ->). rewrite E in S.
  destruct (serve_cases a f S) as [->|[->|[->|[->|[(s & e & _ & ->)|(l & _ & _ & ->)]]]]]; cbn; tauto.
Qed.
Theorem range_codes a f : 0 <= t_size f -> m_code (serve a f) = 206%nat \/ m_code (serve a f) = 416%nat -> has (a_range a) = true /\ conds (valid_of f) a = Goes.
Proof.
  intros L C. unfold serve in C. cbv zeta in C. destruct (conds (valid_of f) a); [|destruct C; discriminate..]. split; [|reflexivity]. unfold ranges in C. destruct (a_range a); [reflexivity|destruct C; discriminate].
Qed.
Theorem cond_codes a f : 0 <= t_size f -> (m_code (serve a f) = 304%nat <-> conds (valid_of f) a = NotModified) /\ (m_code (serve a f) = 412%nat <-> conds (valid_of f) a = Failed).
Proof.
  intros L. unfold serve. cbv zeta. destruct (conds (valid_of f) a); try (split; split; intros; try reflexivity; discriminate).
  destruct (ranges _ _ _) as [| |[|(s, e) [|]]]; split; split; intros Q; discriminate Q.
Qed.
Theorem cut_is_412 a w : m_cut (reply a w) = true <-> m_code (reply a w) = 412%nat.
Proof.
  unfold reply. destruct (pick (a_meth a) (a_dir a) w) as [c|f|] eqn:E; [|unfold serve; cbv zeta; destruct (conds _ _); [destruct (ranges _ _ _) as [| |[|(s, e) [|]]]|..]; cbn; split; congruence|cbn; split; discriminate].
  destruct (failed_code (a_meth a) w c (pick_code _ _ _ _ E)) as (I & ->). split; [discriminate|]. intros Q. rewrite Q in I. cbn in I. intuition discriminate.
Qed.
End RESPONSE.

(** ** The file is read while it is sent *)
(** An octet of the plan: given, or a place of the file. *)
Inductive src := Is (b : byte) | At (p : nat).
Definition srcs (p : piece) : list src := match p with Lit b => map Is b | Part s e => map At (seq (Z.to_nat s) (Z.to_nat (e - s))) end.
Definition flat (l : list piece) : list src := flat_map srcs l.
Definition proper (len : Z) (p : piece) : Prop := match p with Lit _ => True | Part s e => 0 <= s <= e /\ e <= len end.
Definition fair (p : piece) : Prop := match p with Lit _ => True | Part s e => 0 <= s <= e end.
Lemma flat_len l : Forall fair l -> Z.of_nat (length (flat l)) = extents l.
Proof.
  induction 1 as [|p l P _ IH]; [reflexivity|]. change (flat (p :: l)) with (srcs p ++ flat l). change (extents (p :: l)) with (extent p + extents l). rewrite length_app, Nat2Z.inj_add, IH. f_equal. destruct p; cbn [srcs extent fair] in *; rewrite length_map; [reflexivity|rewrite length_seq; lia].
Qed.
Theorem reply_fair date page media mark etag a w : sized (w_file w) -> sized (w_50x w) -> Forall fair (m_plan (reply date page media mark etag a w)).
Proof.
  intros S S5. unfold reply. destruct (pick (a_meth a) (a_dir a) w) as [c|f|] eqn:E; [| |repeat constructor].
  - unfold failed. destruct (c =? 500)%nat; [|repeat constructor]. destruct (static _ _ _) eqn:Q; [repeat constructor| |repeat constructor]. apply static_serves in Q as (Q & _). rewrite Q in S5. repeat constructor; cbn in *; lia.
  - apply pick_serves in E as (E & _). rewrite E in S. cbn in S. destruct (serve_cases date page media mark etag a f S) as [->|[->|[->|[->|[(s & e & (I & _) & ->)|(l & _ & F & ->)]]]]]; cbn [m_plan cut_412 only_304 unsatisfied whole_file single multi]; try (repeat constructor; cbn in *; lia).
    apply Forall_app. split; [|repeat constructor]. induction F as [|r l (I & _) _ IH]; [constructor|]. cbn [flat_map app]. repeat (constructor; [first [exact Logic.I|cbn in *; lia]|]). exact IH.
Qed.
Definition gives (C : bytes) (s : src) (b : byte) : Prop := match s with Is c => b = c | At p => nth_error C p = Some b end.
(** [d_left]: what is still to be sent.  The descriptor stays open, and the
    file may be written and cut short meanwhile: each write finds the content
    [C] of its own moment.  [d_end]: no octet follows any more. *)
Record snd_st := Snd { d_left : list src; d_done : bytes; d_end : bool }.
Inductive sends (C : bytes) : snd_st -> snd_st -> Prop :=
| SdWrite xs ys w bs : xs <> [] -> Forall2 (gives C) xs bs -> sends C (Snd (xs ++ ys) w false) (Snd ys (w ++ bs) false)
(* sendfile gives 0: the file ends before this place *)
| SdShort p ys w : (length C <= p)%nat -> sends C (Snd (At p :: ys) w false) (Snd (At p :: ys) w true)
(* any other error, or the connection is closed *)
| SdStop xs w : sends C (Snd xs w false) (Snd xs w true).
Inductive sending (l : list src) : list bytes -> snd_st -> Prop :=
| Sn0 : sending l [] (Snd l [] false)
| SnS Cs C a b : sending l Cs a -> sends C a b -> sending l (Cs ++ [C]) b.
(** Each octet that was sent was in the file, at its place, when it was sent. *)
Theorem sent_right l Cs d : sending l Cs d -> exists xs, l = xs ++ d_left d /\ Forall2 (fun s b => exists C, In C Cs /\ gives C s b) xs (d_done d).
Proof.
  induction 1 as [|Cs C a b R IH S]; [exists []; split; [reflexivity|constructor]|]. destruct IH as (xs & E & F).
  assert (F1 : Forall2 (fun s b => exists D, In D (Cs ++ [C]) /\ gives D s b) xs (d_done a)) by (eapply Forall2_impl; [|exact F]; intros s c (D & I & G); exists D; split; [apply in_or_app; auto|exact G]).
  destruct S as [x1 ys w bs _ G| |]; cbn [d_left d_done] in *; [|exists xs; auto..]. exists (xs ++ x1). split; [rewrite <- app_assoc; exact E|]. apply Forall2_app; [exact F1|]. eapply Forall2_impl; [|exact G]. intros s c Q. exists C. split; [apply in_or_app; right; left; reflexivity|exact Q].
Qed.
(** What was sent and what is left make up the length that was promised. *)
Theorem sent_count l Cs d : sending l Cs d -> (length (d_done d) + length (d_left d) = length l)%nat.
Proof. intros R. destruct (sent_right _ _ _ R) as (xs & E & F). apply Forall2_length in F. rewrite E, length_app. lia. Qed.
(** So whatever the file did, it can be completed to a body of that length. *)
Theorem sent_front l Cs d : sending l Cs d -> exists b, length b = length l /\ firstn (length (d_done d)) b = d_done d.
Proof.
  intros R. exists (d_done d ++ repeat x00 (length (d_left d))). split; [rewrite length_app, repeat_length; exact (sent_count _ _ _ R)|]. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. apply app_nil_r.
Qed.
(** [shaped]: a body made by the plan, whatever the file held. *)
Definition shaped (l : list src) (b : bytes) : Prop := Forall2 (fun s c => match s with Is d => c = d | At _ => True end) l b.
Theorem sent_shaped l Cs d : sending l Cs d -> exists b, shaped l (d_done d ++ b).
Proof.
  intros R. destruct (sent_right _ _ _ R) as (xs & E & F). exists (map (fun s => match s with Is c => c | At _ => x00 end) (d_left d)). rewrite E. apply Forall2_app.
  - eapply Forall2_impl; [|exact F]. intros [c|p] b (C & _ & G); [exact G|exact I].
  - clear E. induction (d_left d) as [|[c|p] ys IH]; constructor; try exact IH; [reflexivity|exact I].
Qed.
(** A file that became shorter: fewer octets than the length says, and none
    after them. *)
Theorem short_is_less l Cs a C b : sending l Cs a -> sends C a b -> d_end b = true -> d_left b <> [] -> (length (d_done b) < length l)%nat /\ forall D c, ~ sends D b c.
Proof.
  intros R S E N. pose proof (sent_count _ _ _ (SnS _ _ _ _ _ R S)) as Q. split; [destruct (d_left b); [contradiction|cbn in Q; lia]|]. intros D c T. destruct T; discriminate E.
Qed.
(** A file that did not change. *)
Definition slice (C : bytes) (p : piece) : bytes := match p with Lit b => b | Part s e => firstn (Z.to_nat (e - s)) (skipn (Z.to_nat s) C) end.
Definition slices (C : bytes) (l : list piece) : bytes := flat_map (slice C) l.
Lemma part_gives C n : forall s, (s + n <= length C)%nat -> Forall2 (gives C) (map At (seq s n)) (firstn n (skipn s C)).
Proof.
  induction n as [|n IH]; intros s L; [constructor|]. cbn [seq map]. destruct (nth_error C s) as [b|] eqn:E; [|apply nth_error_None in E; lia].
  assert (K : skipn s C = b :: skipn (S s) C). { clear -E. revert C E. induction s as [|s IH]; intros [|c C] E; try discriminate E; [injection E as ->; reflexivity|exact (IH _ E)]. }
  rewrite K. cbn [firstn]. constructor; [exact E|apply IH; lia].
Qed.
Theorem slices_give C l : Forall (proper (Z.of_nat (length C))) l -> Forall2 (gives C) (flat l) (slices C l).
Proof.
  induction 1 as [|p l P _ IH]; [constructor|]. unfold flat, slices in *. cbn. apply Forall2_app; [|exact IH]. destruct p as [b|s e]; cbn in *; [induction b; constructor; [reflexivity|assumption]|apply part_gives; lia].
Qed.
Lemma gives_one C s b c : gives C s b -> gives C s c -> b = c.
Proof. destruct s; cbn; congruence. Qed.
Theorem slices_shaped C l : Forall (proper (Z.of_nat (length C))) l -> shaped (flat l) (slices C l).
Proof. intros P. eapply Forall2_impl; [|exact (slices_give _ _ P)]. intros [c|p] b G; [exact G|exact I]. Qed.
Theorem still_file C l Cs d : Forall (proper (Z.of_nat (length C))) l -> Forall (eq C) Cs -> sending (flat l) Cs d -> firstn (length (d_done d)) (slices C l) = d_done d /\ (d_left d = [] -> d_done d = slices C l).
Proof.
  intros P Q R. destruct (sent_right _ _ _ R) as (xs & E & F). pose proof (slices_give _ _ P) as G. rewrite E in G. apply Forall2_app_inv_l in G as (b1 & b2 & G1 & G2 & Eb). rewrite Eb.
  assert (b1 = d_done d) as ->.
  { clear -F G1 Q. revert b1 G1. induction F as [|s b xs bs (D & I & G) _ IH]; intros b1 H; inversion H; subst; [reflexivity|]. f_equal; [|auto]. rewrite Forall_forall in Q. rewrite <- (Q _ I) in G. eapply gives_one; eassumption. }
  split; [rewrite firstn_app, Nat.sub_diag, firstn_all; apply app_nil_r|]. intros N. rewrite N in G2. inversion G2. symmetry. apply app_nil_r.
Qed.
(** The one part of a 206 is the part of HF. *)
Theorem single_exact C s e : in_file (Z.of_nat (length C)) (s, e) -> slices C [Part s e] = partial_body C (Z.to_nat s, Z.to_nat (e - 1)).
Proof. intros ((S & L) & _). cbn [fst snd] in S, L. unfold slices. cbn [flat_map slice]. rewrite app_nil_r. unfold partial_body. cbn [fst snd]. replace (Datatypes.S (Z.to_nat (e - 1)) - Z.to_nat s)%nat with (Z.to_nat (e - s)) by lia. reflexivity. Qed.
