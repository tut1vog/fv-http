(** * nginx 1.31.10 as a reverse proxy: reading the upstream response.

    The model follows the proxy module with its default configuration
    (proxy_http_version 1.0 or 1.1, no cache):

    - [srun]: [ngx_http_parse_status_line] (src/http/ngx_http_parse.c),
      state by state.  Spaces between the version and the status code, and
      between the digits of the code, are skipped; a code is any three
      digits; after the code comes SP, "." (IIS's "403.1") or the end of
      the line; the text up to the line end is not checked.
    - [ngx_http_proxy_process_status_line]: when the status line does not
      parse, nginx does not fail: it treats the whole response, from its
      first byte, as an HTTP/0.9 body with status 200, read until the
      upstream closes.  A 103 from an HTTP/1.0 upstream is an error; any
      HTTP/1.0 response closes the connection.
    - [urun]: [ngx_http_parse_header_line] with [allow_underscores] set,
      as [ngx_http_proxy_process_header] calls it.  Unlike the request
      path, a line with an invalid name is kept, not dropped, and a line
      starting "HTTP/" (IIS's repeated status line) is skipped.
    - The handlers of [ngx_http_upstream_headers_in]: a second
      Content-Length or Transfer-Encoding, both together, a
      Content-Length [ngx_atoof] refuses, or a Transfer-Encoding other than
      exactly "chunked" (any case) are errors (502); a Connection value
      containing "close" closes the connection.
    - [ngx_http_proxy_input_filter_init]: no body after 204, 304 or HEAD;
      chunked by [NgxChunked.ngx_chunked]; else Content-Length; else until
      the upstream closes.  A 103 is skipped and the status line read
      again; a 101 switches protocols.  Other 1xx are read like final
      responses.

    Results:
    - deviations from every RFC response profile, each with a minimal
      witness: [ngx_resp_dev_09] (an invalid status line becomes a 200),
      [ngx_resp_dev_sp_code] ("HTTP/1.1 2 00"), [ngx_resp_dev_bad_name]
      (a field name with "@" is kept), [ngx_resp_dev_iis] (a repeated
      "HTTP/1.1 ..." line inside the header section), [ngx_resp_dev_1xx]
      (a 100 read as a final response with a body). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete Response Deviation.
From FvHttp Require NgxHeaders NgxChunked NgxReq NgxReqLine.
Import ListNotations.
Import String.StringSyntax.

Definition s2b (s : String.string) : bytes := NgxReq.s2b s.
Definition ieq (u s : bytes) : bool := NgxReq.ieq u s.

Local Open Scope string_scope.

(** ** Status line *)

Inductive sst :=
| SStart | SH | SHT | SHTT | SHTTP
| SMaj1 | SMaj (maj : nat)
| SMin1 (maj : nat) | SMin (maj mi : nat)
| SCode (maj mi code count : nat)
| SSpAfter (maj mi code : nat)
| SText (maj mi code : nat)
| SAlmost (maj mi code : nat).

Inductive sres := SOk (maj mi code : nat) (rest : bytes) | SErr | SMore.

Definition digit (b : byte) : bool := NgxReqLine.is_digit b.
Definition dv (b : byte) : nat := bnat b - 48.

Definition sstep (st : sst) (ch : byte) : option (sst + (nat * nat * nat)) :=
  match st with
  | SStart => if byte_eqb ch x48 then Some (inl SH) else None
  | SH => if byte_eqb ch x54 then Some (inl SHT) else None
  | SHT => if byte_eqb ch x54 then Some (inl SHTT) else None
  | SHTT => if byte_eqb ch x50 then Some (inl SHTTP) else None
  | SHTTP => if byte_eqb ch x2f then Some (inl SMaj1) else None
  | SMaj1 => if digit ch && negb (byte_eqb ch x30) then Some (inl (SMaj (dv ch))) else None
  | SMaj maj =>
      if byte_eqb ch x2e then Some (inl (SMin1 maj))
      else if digit ch && (maj <=? 99) then Some (inl (SMaj (maj * 10 + dv ch))) else None
  | SMin1 maj => if digit ch then Some (inl (SMin maj (dv ch))) else None
  | SMin maj mi =>
      if byte_eqb ch SP then Some (inl (SCode maj mi 0 0))
      else if digit ch && (mi <=? 99) then Some (inl (SMin maj (mi * 10 + dv ch))) else None
  | SCode maj mi code count =>
      if byte_eqb ch SP then Some (inl st)
      else if digit ch then
        if count =? 2 then Some (inl (SSpAfter maj mi (code * 10 + dv ch)))
        else Some (inl (SCode maj mi (code * 10 + dv ch) (S count)))
      else None
  | SSpAfter maj mi code =>
      if byte_eqb ch SP || byte_eqb ch x2e then Some (inl (SText maj mi code))
      else if byte_eqb ch CR then Some (inl (SAlmost maj mi code))
      else if byte_eqb ch LF then Some (inr (maj, mi, code))
      else None
  | SText maj mi code =>
      if byte_eqb ch CR then Some (inl (SAlmost maj mi code))
      else if byte_eqb ch LF then Some (inr (maj, mi, code))
      else Some (inl st)
  | SAlmost maj mi code => if byte_eqb ch LF then Some (inr (maj, mi, code)) else None
  end.

Fixpoint srun (st : sst) (x : bytes) : sres :=
  match x with
  | [] => SMore
  | ch :: x' =>
      match sstep st ch with
      | Some (inl st') => srun st' x'
      | Some (inr (maj, mi, code)) => SOk maj mi code x'
      | None => SErr
      end
  end.

(** ** Header lines on the upstream path *)

Inductive ust := UH (st : NgxHeaders.hst) | UIgnore.

Inductive ures := UDone (fs : list field) (rest : bytes) | UErr | UMore.

Definition s_HTTP_rev : bytes := rev (s2b "HTTP").

Definition ucons (n v : bytes) (o : ures) : ures :=
  match o with UDone fs r => UDone ((rev n, rev v) :: fs) r | o => o end.

Definition ugo (hs : NgxHeaders.hst) (ch : byte) (k : ust -> ures) (x' : bytes) : ures :=
  match NgxHeaders.hstep hs ch with
  | NgxHeaders.HNext st' => k (UH st')
  | NgxHeaders.HLine n _ v => ucons n v (k (UH NgxHeaders.HStart))
  | NgxHeaders.HEnd => UDone [] x'
  | NgxHeaders.HInvalid => UErr
  end.

Fixpoint urun (st : ust) (x : bytes) : ures :=
  match x with
  | [] => UMore
  | ch :: x' =>
      match st with
      | UIgnore => if byte_eqb ch LF then urun (UH NgxHeaders.HStart) x' else urun UIgnore x'
      | UH hs =>
          match hs with
          | NgxHeaders.HName n _ =>
              if byte_eqb ch x2f && bytes_eqb n s_HTTP_rev then urun UIgnore x'
              else ugo hs ch (fun s => urun s x') x'
          | _ => ugo hs ch (fun s => urun s x') x'
          end
      end
  end.

(** ** The header handlers *)

Record uix := mkUix { u_cl : option N; u_te : bool; u_seen_cl : bool; u_seen_te : bool; u_close : bool }.
Definition uix0 : uix := mkUix None false false false false.

Definition uhandle (s : uix) (f : field) : option uix :=
  let n := lower (fst f) in
  let v := snd f in
  if bytes_eqb n (s2b "content-length") then
    if u_seen_cl s || u_seen_te s then None
    else match NgxReq.atoof v with
         | Some k => Some (mkUix (Some k) (u_te s) true (u_seen_te s) (u_close s))
         | None => None
         end
  else if bytes_eqb n (s2b "transfer-encoding") then
    if u_seen_te s || u_seen_cl s then None
    else if ieq v (s2b "chunked") then Some (mkUix (u_cl s) true (u_seen_cl s) true (u_close s))
    else None
  else if bytes_eqb n (s2b "connection") then
    Some (mkUix (u_cl s) (u_te s) (u_seen_cl s) (u_seen_te s) (u_close s || NgxReq.has_sub (s2b "close") v))
  else Some s.

Fixpoint uhandle_all (s : uix) (fs : list field) : option uix :=
  match fs with
  | [] => Some s
  | f :: fs' => match uhandle s f with Some s' => uhandle_all s' fs' | None => None end
  end.

(** ** The whole response *)

(** [NRAccept ver st fs body rest close]: [ver] is (0, 9) for the HTTP/0.9
    fallback; [close] says nginx will not reuse the connection. *)
Inductive nresp :=
| NRAccept (ver : nat * nat) (st : nat) (fs : list field) (body rest : bytes) (close : bool)
| NRTunnel (st : nat) (fs : list field) (rest : bytes)
| NRErr
| NRMore.

Definition s_HEAD_n : bytes := s2b "HEAD".

Fixpoint ngx_resp_go (fuel lim : nat) (eof : bool) (m x : bytes) : nresp :=
  match fuel with
  | 0 => NRMore
  | S f =>
      match srun SStart x with
      | SErr => if eof then NRAccept (0, 9) 200 [] x [] true else NRMore
      | SMore => if eof then NRAccept (0, 9) 200 [] x [] true else NRMore
      | SOk maj mi code x1 =>
          let v11 := 1001 <=? maj * 1000 + mi in
          if (code =? 103) && negb v11 then NRErr else
          match urun (UH NgxHeaders.HStart) x1 with
          | UErr => NRErr
          | UMore => NRMore
          | UDone fs x2 =>
              if code =? 103 then ngx_resp_go f lim eof m x2 else
              match uhandle_all uix0 fs with
              | None => NRErr
              | Some s =>
                  let close := u_close s || negb v11 in
                  if code =? 101 then NRTunnel code fs x2
                  else if (code =? 204) || (code =? 304) || bytes_eqb m s_HEAD_n then
                    NRAccept (maj, mi) code fs [] x2 close
                  else if u_te s then
                    match NgxChunked.ngx_chunked lim x2 with
                    | NgxChunked.NDone b r => NRAccept (maj, mi) code fs b r close
                    | NgxChunked.NError => NRErr
                    | NgxChunked.NAgain => NRMore
                    end
                  else match u_cl s with
                       | Some k =>
                           let n := N.to_nat k in
                           if n <=? length x2 then NRAccept (maj, mi) code fs (firstn n x2) (skipn n x2) close
                           else if eof then NRErr else NRMore
                       | None => if eof then NRAccept (maj, mi) code fs x2 [] true else NRMore
                       end
              end
          end
      end
  end.

Definition ngx_resp (lim : nat) (eof : bool) (m x : bytes) : nresp := ngx_resp_go (S (length x)) lim eof m x.

(** ** Smoke tests *)

Definition crlf : bytes := [CR; LF].
Definition resp_of (ls : list String.string) (body : String.string) : bytes :=
  flat_map (fun l => s2b l ++ crlf) ls ++ crlf ++ s2b body.

Definition lim0 : nat := 4096.
Definition get : bytes := s2b "GET".

Definition view (o : nresp) : option (nat * list (bytes * bytes) * bytes * bytes * bool) :=
  match o with NRAccept _ st fs b r c => Some (st, fs, b, r, c) | _ => None end.

Example ngx_resp_smoke :
  view (ngx_resp lim0 false get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 2"] "hiX")) =
    Some (200, [(s2b "Content-Length", s2b "2")], s2b "hi", s2b "X", false) /\
  view (ngx_resp lim0 true get (resp_of ["HTTP/1.0 200 OK"] "hi")) =
    Some (200, [], s2b "hi", [], true) /\
  view (ngx_resp lim0 false get (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: chunked"] "" ++
                                 s2b "1" ++ crlf ++ s2b "a" ++ crlf ++ s2b "0" ++ crlf ++ crlf ++ s2b "X")) =
    Some (200, [(s2b "Transfer-Encoding", s2b "chunked")], s2b "a", s2b "X", false) /\
  ngx_resp lim0 false get (resp_of ["HTTP/1.1 200 OK"; "Content-Length: 1"; "Content-Length: 1"] "a") = NRErr /\
  ngx_resp lim0 false get (resp_of ["HTTP/1.1 200 OK"; "Transfer-Encoding: gzip, chunked"] "") = NRErr /\
  view (ngx_resp lim0 false get (resp_of ["HTTP/1.1 103 Early Hints"; "Link: x"; ""; "HTTP/1.1 204 No Content"] "X")) =
    Some (204, [], [], s2b "X", false).
Proof. vm_compute. repeat split. Qed.

(** ** Deviations *)

Definition accepts_r (o : nresp) : Prop := match o with NRAccept _ _ _ _ _ _ => True | _ => False end.

Lemma no_rprofile eof m w : (forall r rest c, spec_resp rlenient eof m w <> RAccept r rest c) ->
  forall rp, ~ exists r rest c, Resp rp eof m w r rest c.
Proof.
  intros H rp (r & rest & c & HR). apply (Resp_mono rp rlenient (rprofile_le_lenient rp)) in HR.
  destruct (spec_resp_complete rlenient _ _ _ _ _ _ HR) as (r' & c' & E & _). exact (H _ _ _ E).
Qed.

Ltac rwitness := split; [vm_compute; exact I|apply no_rprofile; intros r rest c; vm_compute; discriminate].

(** An upstream reply that is not HTTP at all: nginx forwards it as a
    200 (the HTTP/0.9 fallback); every RFC client rejects it. *)
Definition w_09 : bytes := s2b "hello".
Theorem ngx_resp_dev_09 : accepts_r (ngx_resp lim0 true get w_09) /\
  forall rp, ~ exists r rest c, Resp rp true get w_09 r rest c.
Proof. rwitness. Qed.

(** Spaces inside the status code are skipped. *)
Definition w_sp_code : bytes := resp_of ["HTTP/1.1 2 00 OK"; "Content-Length: 0"] "".
Theorem ngx_resp_dev_sp_code : accepts_r (ngx_resp lim0 false get w_sp_code) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_sp_code r rest c.
Proof. split; [vm_compute; exact I|intros rp eof; apply no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate]. Qed.

(** A field name that is not a token is kept on the upstream path. *)
Definition w_bad_name : bytes := resp_of ["HTTP/1.1 200 OK"; "a@b: 1"; "Content-Length: 0"] "".
Theorem ngx_resp_dev_bad_name : accepts_r (ngx_resp lim0 false get w_bad_name) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_bad_name r rest c.
Proof. split; [vm_compute; exact I|intros rp eof; apply no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate]. Qed.

(** IIS's repeated status line inside the header section is skipped. *)
Definition w_iis : bytes := resp_of ["HTTP/1.1 200 OK"; "HTTP/1.1 200 OK"; "Content-Length: 0"] "".
Theorem ngx_resp_dev_iis : accepts_r (ngx_resp lim0 false get w_iis) /\
  forall rp eof, ~ exists r rest c, Resp rp eof get w_iis r rest c.
Proof. split; [vm_compute; exact I|intros rp eof; apply no_rprofile; intros r rest c; destruct eof; vm_compute; discriminate]. Qed.

(** A 100 with a Content-Length: nginx reads two bytes of content and
    stops; an RFC client reads no content (a 1xx has none, RFC 9112 §6.3)
    and takes the next bytes as the start of the final response. *)
Definition w_1xx : bytes := resp_of ["HTTP/1.1 100 Continue"; "Content-Length: 2"] "hi".
Theorem ngx_resp_dev_1xx :
  view (ngx_resp lim0 false get w_1xx) = Some (100, [(s2b "Content-Length", s2b "2")], s2b "hi", [], false) /\
  forall rp eof r rest c, Resp rp eof get w_1xx r rest c -> rsp_body r = [] /\ rest = s2b "hi".
Proof.
  split; [vm_compute; reflexivity|].
  intros rp eof r rest c HR. apply (Resp_mono rp rlenient (rprofile_le_lenient rp)) in HR.
  destruct (spec_resp_complete rlenient _ _ _ _ _ _ HR) as (r' & c' & E & Hs).
  destruct eof; vm_compute in E; injection E as <- <- _; destruct Hs as (_ & _ & _ & _ & Hb & _);
    (split; [rewrite Hb; reflexivity|vm_compute; reflexivity]).
Qed.

(** ** The upstream header path against the request path

    [urun] keeps the lines [NgxHeaders.hrun] drops and skips IIS lines,
    which [hrun] drops too (their names contain "/").  So where both read
    a field section, they stop at the same byte and [hrun]'s fields are
    the alphanumeric-named ones of [urun]'s ([urun_hrun]). *)

Import NgxHeaders.

Lemma urun_uh s ch x :
  (forall n inv, s = HName n inv -> byte_eqb ch x2f && bytes_eqb n s_HTTP_rev = false) ->
  urun (UH s) (ch :: x) =
  match hstep s ch with
  | HNext st' => urun (UH st') x
  | HLine n _ v => ucons n v (urun (UH HStart) x)
  | HEnd => UDone [] x
  | HInvalid => UErr
  end.
Proof. intros H. destruct s; cbn [urun]; try reflexivity. rewrite (H _ _ eq_refl). reflexivity. Qed.

Lemma vstate_not_name nm inv u n i : vstate nm inv u <> HName n i.
Proof. unfold vstate. destruct u as [|b u]; [discriminate|]. destruct (byte_eqb b SP); discriminate. Qed.

Lemma name_fwd_u n : forall acc inv x, Forall (fun b => name_byte b = true) n ->
  (forall n1 n2, n = n1 ++ x2f :: n2 -> rev n1 ++ acc <> s_HTTP_rev) ->
  urun (UH (HName acc inv)) (n ++ x) =
  urun (UH (HName (rev n ++ acc) (if forallb alnum_dash n then inv else true))) x.
Proof.
  induction n as [|b n IH]; intros acc inv x Hn Hi; [reflexivity|].
  inversion Hn as [|? ? Hb Hn']; subst. rewrite <- app_comm_cons, urun_uh.
  - rewrite hstep_name. rewrite NgxChunked.byte_eqb_false by (intros ->; discriminate Hb). rewrite Hb.
    cbv beta iota. rewrite (IH (b :: acc) (name_inv b inv) x Hn').
    + simpl. rewrite <- app_assoc. simpl. unfold name_inv. destruct (alnum_dash b), (forallb alnum_dash n); reflexivity.
    + intros n1 n2 E. specialize (Hi (b :: n1) n2 ltac:(rewrite E; reflexivity)). simpl in Hi.
      rewrite <- app_assoc in Hi. exact Hi.
  - intros n0 i E. injection E as <- _. destruct (byte_eqb b x2f) eqn:E1; [|reflexivity].
    apply byte_eqb_eq in E1. subst. specialize (Hi [] n eq_refl). simpl in Hi.
    destruct (bytes_eqb acc s_HTTP_rev) eqn:E2; [|reflexivity]. apply bytes_eqb_eq in E2. contradiction.
Qed.

Lemma value_fwd_u nm inv t : forall u x, Forall vbyte t ->
  urun (UH (vstate nm inv u)) (t ++ x) = urun (UH (vstate nm inv (fold_left vext t u))) x.
Proof.
  induction t as [|b t IH]; intros u x Ht; [reflexivity|].
  inversion Ht as [|? ? (H0 & H1 & H2) Ht']; subst.
  rewrite <- app_comm_cons, urun_uh by (intros n i E; exfalso; exact (vstate_not_name _ _ _ _ _ E)).
  rewrite hstep_v, (NgxChunked.byte_eqb_false _ _ H1), (NgxChunked.byte_eqb_false _ _ H2),
    (NgxChunked.byte_eqb_false _ _ H0). cbv beta iota. exact (IH (vext u b) x Ht').
Qed.

Lemma almost_fwd_u nm inv v k x :
  urun (UH (HAlmost nm inv v)) (repeat CR k ++ LF :: x) = ucons nm v (urun (UH HStart) x).
Proof.
  induction k as [|k IH].
  - simpl app. rewrite urun_uh by discriminate. reflexivity.
  - simpl repeat. rewrite <- app_comm_cons, urun_uh by discriminate. rewrite hstep_almost.
    simpl (byte_eqb CR LF). rewrite NgxChunked.beq_refl. exact IH.
Qed.

Lemma end_fwd_u nm inv u k x :
  urun (UH (vstate nm inv u)) (repeat CR k ++ LF :: x) = ucons nm (ltrim_sp u) (urun (UH HStart) x).
Proof.
  destruct k as [|k].
  - simpl app. rewrite urun_uh by (intros n i E; exfalso; exact (vstate_not_name _ _ _ _ _ E)).
    rewrite hstep_v. simpl (byte_eqb LF CR). rewrite NgxChunked.beq_refl. reflexivity.
  - simpl repeat. rewrite <- app_comm_cons, urun_uh by (intros n i E; exfalso; exact (vstate_not_name _ _ _ _ _ E)).
    rewrite hstep_v, NgxChunked.beq_refl. apply almost_fwd_u.
Qed.

Definition s_HTTP_sl : bytes := s2b "HTTP/".

Lemma line_fwd_u n s k x1 :
  n <> [] -> Forall (fun b => name_byte b = true) n -> Forall vbyte s ->
  (forall n2, n <> s_HTTP_sl ++ n2) ->
  urun (UH HStart) (n ++ COLON :: s ++ repeat CR k ++ LF :: x1) =
  ucons (rev n) (rev (sp_trim s)) (urun (UH HStart) x1).
Proof.
  intros Hne Hn Hs Hi. destruct n as [|b n]; [congruence|].
  inversion Hn as [|? ? Hb Hn']; subst.
  rewrite <- app_comm_cons, urun_uh by discriminate. rewrite hstep_start.
  rewrite NgxChunked.byte_eqb_false by (intros ->; discriminate Hb).
  rewrite NgxChunked.byte_eqb_false by (intros ->; discriminate Hb). rewrite Hb. cbv beta iota.
  rewrite (name_fwd_u n [b] (name_inv b false) (COLON :: s ++ repeat CR k ++ LF :: x1) Hn').
  2:{ intros n1 n2 E Hr. apply (Hi n2). change (rev n1 ++ [b]) with (rev (b :: n1)) in Hr.
      rewrite E. change (b :: n1 ++ x2f :: n2) with ((b :: n1) ++ x2f :: n2).
      rewrite <- (rev_involutive (b :: n1)), Hr. vm_compute. reflexivity. }
  rewrite urun_uh by (intros n0 i E; injection E as <- _; reflexivity). rewrite hstep_name, NgxChunked.beq_refl.
  cbv beta iota.
  change (HSpBefore (rev n ++ [b]) (if forallb alnum_dash n then name_inv b false else true))
    with (vstate (rev n ++ [b]) (if forallb alnum_dash n then name_inv b false else true) []).
  rewrite value_fwd_u by exact Hs. rewrite end_fwd_u.
  replace (rev n ++ [b]) with (rev (b :: n)) by reflexivity.
  rewrite <- (value_of_fold s), rev_involutive. reflexivity.
Qed.

Lemma ignore_skip y x1 : ~ In LF y -> urun UIgnore (y ++ LF :: x1) = urun (UH HStart) x1.
Proof.
  induction y as [|b y IH]; intros Hy.
  - reflexivity.
  - rewrite <- app_comm_cons. cbn [urun].
    rewrite NgxChunked.byte_eqb_false by (intros ->; apply Hy; left; reflexivity).
    apply IH. intros H. apply Hy. right. exact H.
Qed.

Lemma line_iis_u n2 s k x1 :
  Forall (fun b => name_byte b = true) n2 -> Forall vbyte s ->
  urun (UH HStart) ((s_HTTP_sl ++ n2) ++ COLON :: s ++ repeat CR k ++ LF :: x1) = urun (UH HStart) x1.
Proof.
  intros Hn Hs. rewrite <- app_assoc. cbn. rewrite app_comm_cons, app_assoc, (app_assoc _ (repeat CR k)).
  apply ignore_skip. intros H. apply in_app_or in H as [H|H].
  - apply in_app_or in H as [H|[H|H]].
    + exact (name_nolf n2 Hn H).
    + discriminate.
    + exact (vbyte_nolf s Hs H).
  - apply repeat_spec in H. discriminate.
Qed.

Lemma nview_cons n v fs :
  nview ((n, v) :: fs) = (if forallb alnum_dash n then [(n, v)] else []) ++ nview fs.
Proof. unfold nview. simpl. destruct (forallb alnum_dash n); reflexivity. Qed.

Theorem urun_hrun f : forall x fs r fsu r',
  hrun f HStart x = HDone fs r -> urun (UH HStart) x = UDone fsu r' -> r' = r /\ nview fsu = fs.
Proof.
  induction f as [f IH] using (well_founded_induction lt_wf). intros x fs r fsu r' Hh Hu.
  apply line_back in Hh as [[-> [-> | ->]] | (n & s & k & x1 & f' & fs' & Hf & -> & Hne & Hn & Hs & Hh & ->)].
  - cbn in Hu. injection Hu as <- <-. auto.
  - cbn in Hu. injection Hu as <- <-. auto.
  - destruct (list_eq_dec Byte.byte_eq_dec (firstn 5 n) s_HTTP_sl) as [E|E].
    + rewrite <- (firstn_skipn 5 n), E in Hu |- *.
      rewrite (line_iis_u (skipn 5 n) s k x1) in Hu.
      * replace (forallb alnum_dash (s_HTTP_sl ++ skipn 5 n)) with false
          by (rewrite forallb_app; reflexivity). exact (IH f' Hf _ _ _ _ _ Hh Hu).
      * rewrite <- (firstn_skipn 5 n) in Hn. apply Forall_app in Hn. tauto.
      * exact Hs.
    + rewrite line_fwd_u in Hu by (try assumption; intros n2 ->; apply E; reflexivity).
      unfold ucons in Hu. destruct (urun (UH HStart) x1) as [fsu' r''| |] eqn:E1; try discriminate.
      injection Hu as <- <-. rewrite !rev_involutive.
      destruct (IH f' Hf _ _ _ _ _ Hh E1) as [-> <-]. split; [reflexivity|]. apply nview_cons.
Qed.
