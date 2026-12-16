(** * Go net/http, the response direction

    Two roles of Go in a pair:

    - In front ([httputil.ReverseProxy], so also Caddy and Traefik), Go's
      [http.Transport] reads the back end's answers with
      [http.ReadResponse] (net/http/response.go, RS) and [readTransfer]
      (transfer.go, TR), on textproto's [ReadLine] and [ReadMIMEHeader]
      (net/textproto/reader.go, TP), and skips interim 1xx answers other
      than 101 (transport.go, TP2:2470 [readLoop]/[readResponse]).
    - Behind, Go's server writes the answers its handlers make
      (server.go, [chunkWriter.writeHeader], SV:1393).

    Sources: Go 1.27.5 (tag go1.27.5).

    ** The reader: [GResp]

    The relation is wider than Go: every reading Go takes is one of its
    readings, and it has more.  What it keeps from Go:
    - a line runs to the first LF; a CR just before the LF is dropped
      (TP:61 [readLineSlice], bufio [ReadLine]); [GLine];
    - the status line is cut at the first SP; spaces after it are skipped;
      the status code is the next three bytes, followed by the end or a
      SP, and is below 1000; when the three bytes are digits it is their
      value (RS:182-200); the version is "HTTP/d.d" (RS:203
      [ParseHTTPVersion]); [GStatus];
    - a field line is any line not starting with SP or HTAB; lines after
      it that start with SP or HTAB continue it (TP:151
      [readContinuedLineSlice]); without a continuation the name is what
      is before the first colon and the value is the rest, trimmed
      (TP:527 [readMIMEHeader]).  Go does not check response field names
      for spaces: "Content-Length : 5" is a field named
      "Content-Length " ([go_r1]).  With a continuation, any name and
      value; [GRFields];
    - the body (TR:499 [readTransfer], TR:640 [fixLength]): none for a
      HEAD request or a 1xx, 204 or 304 status; chunked when the version
      is at least 1.1 and the one Transfer-Encoding value is "chunked"
      (Transfer-Encoding is ignored before 1.1: [go_r2]); else by
      Content-Length, all values the same number; else until the
      connection closes; [GRBody];
    - interim answers (1xx but 101) before the final one; [GResp].

    [go_rd rd]: every answer [rd] reads is a [GResp] reading.
    [go_rfaithful]: such a reader is [RPair.rfaithful].

    ** The writer: [go_rw]

    [chunkWriter.writeHeader]: a 204 or 304 status drops Content-Length
    and Transfer-Encoding and has no body; for HEAD, the handler's
    Content-Length is sent and no body; else the handler's Content-Length
    (writes past it fail with [ErrContentLength], so the content is cut
    there); else, when the handler returned before the buffer was flushed,
    Content-Length of what it wrote; else chunked to an HTTP/1.1 request;
    else (HTTP/1.0) the body runs until Go closes the connection.  The
    status line is "HTTP/1.1" or "HTTP/1.0" after the request.
    [go_writes_ok]: an answer is [rw_ok] when the handler writes at least
    the length it announced (a shorter body makes Go close the
    connection, SV:1620 [shouldReuseConnection]; not modelled, as for
    Tomcat).

    ** Pairs

    [rpair_go_*]: Go in front, nginx, HAProxy, Tomcat, Envoy or Go
    behind; [rpair_*_go]: nginx, HAProxy or Pingora in front of Go. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response H1Ser RSer FwdSer ReqFwd
  ReqFwdDev RPair RPairImpl RespWriters RPairs GoProfile GoReq GoPair.
From FvHttp Require HapReqLine EnvoyReq EnvoyPair NgxTomcat PingoraFwd Pair Expect.
Import ListNotations.
Import String.StringSyntax.

(** ** Lines *)

Definition not_lf (b : byte) : bool := negb (byte_eqb b LF).

Definition GLine (x l x1 : bytes) : Prop :=
  (x = l ++ CR :: LF :: x1 /\ HapReqLine.all not_lf l) \/
  (x = l ++ LF :: x1 /\ HapReqLine.all not_lf l /\ forall p, l <> p ++ [CR]).

Lemma nocrlf_not_lf b : HapReqLine.nocrlf b = true -> not_lf b = true.
Proof.
  unfold HapReqLine.nocrlf, HapReqLine.hap_crlf, not_lf. intros H.
  apply negb_true_iff in H. apply orb_false_iff in H as [_ H]. rewrite H. reflexivity.
Qed.

Lemma gline_written c y l x1 : HapReqLine.all HapReqLine.nocrlf c ->
  GLine (c ++ CR :: LF :: y) l x1 -> l = c /\ x1 = y.
Proof.
  intros Hc Hl.
  assert (Hc' : Forall (fun b => byte_eqb b LF = false) (c ++ [CR])).
  { apply Forall_app. split; [|constructor; [reflexivity|constructor]].
    eapply Forall_impl; [|exact Hc]. intros b Hb. apply nocrlf_not_lf in Hb.
    apply negb_true_iff in Hb. exact Hb. }
  assert (Ha : forall u, HapReqLine.all not_lf u -> Forall (fun b => byte_eqb b LF = false) u).
  { intros u Hu. eapply Forall_impl; [|exact Hu]. intros b Hb. apply negb_true_iff in Hb. exact Hb. }
  destruct Hl as [[E Hl]|(E & Hl & Hnc)].
  - assert (E' : (l ++ [CR]) ++ LF :: x1 = (c ++ [CR]) ++ LF :: y) by (rewrite <- !app_assoc; symmetry; exact E).
    assert (Hl' : Forall (fun b => byte_eqb b LF = false) (l ++ [CR])).
    { apply Forall_app. split; [exact (Ha _ Hl)|constructor; [reflexivity|constructor]]. }
    destruct (first_sep (fun b => byte_eqb b LF) (l ++ [CR]) (c ++ [CR]) LF LF x1 y Hl' Hc' eq_refl eq_refl E') as (E1 & _ & E2).
    apply app_inj_tail in E1 as [E1 _]. auto.
  - assert (E' : l ++ LF :: x1 = (c ++ [CR]) ++ LF :: y) by (rewrite <- app_assoc; symmetry; exact E).
    destruct (first_sep (fun b => byte_eqb b LF) l (c ++ [CR]) LF LF x1 y (Ha _ Hl) Hc' eq_refl eq_refl E') as (E1 & _ & _).
    exfalso. exact (Hnc c E1).
Qed.

Lemma gline_nil l x1 : GLine [] l x1 -> False.
Proof. intros [[E _]|(E & _)]; destruct l; discriminate E. Qed.

(** ** The status line *)

Definition dgb (b : byte) : bool := (48 <=? bnat b) && (bnat b <=? 57).

Definition GStatus (l : bytes) (maj minor code : nat) : Prop :=
  exists proto rest sps c3 r,
    l = proto ++ SP :: rest /\ Forall (fun b => byte_eqb b SP = false) proto /\
    matches HTTP_version proto /\ version_of proto = (maj, minor) /\
    rest = sps ++ c3 ++ r /\ Forall (fun b => byte_eqb b SP = true) sps /\
    length c3 = 3 /\ (forall b c3', c3 = b :: c3' -> byte_eqb b SP = false) /\
    (r = [] \/ exists r', r = SP :: r') /\
    code < 1000 /\ (forallb dgb c3 = true -> c3 = st_bytes code).

(** ** Field lines *)

Inductive GCont : bytes -> list bytes -> bytes -> Prop :=
| GCo_nil x : GCont x [] x
| GCo_cons x b l x1 ls x2 :
    GLine x (b :: l) x1 -> is_sp_htab b = true -> GCont x1 ls x2 -> GCont x ((b :: l) :: ls) x2.

Inductive GRFields : bytes -> list field -> bytes -> Prop :=
| GRF_end x x' : GLine x [] x' -> GRFields x [] x'
| GRF_line x b l x1 ls x2 n v fs x' :
    GLine x (b :: l) x1 -> is_sp_htab b = false -> GCont x1 ls x2 ->
    (ls = [] -> exists rest, b :: l = n ++ COLON :: rest /\
       Forall (fun c => byte_eqb c COLON = false) n /\ v = trim rest) ->
    GRFields x2 fs x' -> GRFields x ((n, v) :: fs) x'.

(** ** The body *)

Definition atleast11 (maj minor : nat) : bool := (1 <? maj) || ((maj =? 1) && (1 <=? minor)).

Definition te_r (maj minor : nat) (fs : list field) : bool :=
  atleast11 maj minor && negb (is_nil_list (field_values s_transfer_encoding fs)).

Inductive GRBody (m : bytes) (code maj minor : nat) (fs : list field) : bytes -> bytes -> bytes -> Prop :=
| GRB_none x : no_body m code = true -> GRBody m code maj minor fs x [] x
| GRB_chunked x v body x' :
    no_body m code = false -> atleast11 maj minor = true ->
    field_values s_transfer_encoding fs = [v] -> lower v = s_chunked ->
    GChunked x body x' -> GRBody m code maj minor fs x body x'
| GRB_length x n body x' :
    no_body m code = false -> te_r maj minor fs = false ->
    cl_elems (field_values s_content_length fs) <> [] ->
    Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
    Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
    x = body ++ x' -> length body = n -> GRBody m code maj minor fs x body x'
| GRB_close x :
    no_body m code = false -> te_r maj minor fs = false ->
    ~ (cl_elems (field_values s_content_length fs) <> [] /\
       Forall (matches content_length) (cl_elems (field_values s_content_length fs))) ->
    GRBody m code maj minor fs x x [].

(** ** One answer, after any interim ones *)

Inductive GResp (m : bytes) : bytes -> nat -> bytes -> bytes -> Prop :=
| GRs_final x l x1 maj minor code fs x2 body x' :
    GLine x l x1 -> GStatus l maj minor code -> GRFields x1 fs x2 ->
    GRBody m code maj minor fs x2 body x' -> GResp m x code body x'
| GRs_interim x l x1 maj minor code fs x2 code' body x' :
    GLine x l x1 -> GStatus l maj minor code -> 100 <= code < 200 -> code <> 101 ->
    GRFields x1 fs x2 -> GResp m x2 code' body x' -> GResp m x code' body x'.

Definition go_rd (rd : rreader) : Prop :=
  forall eof m x c b r k, rd eof m x = Some (c, b, r, k) -> GResp m x c b r.

(** ** Go reads a written answer as written *)

Lemma dg_facts k : k < 10 -> dgb (dg k) = true /\ byte_eqb (dg k) SP = false /\ HapReqLine.nocrlf (dg k) = true.
Proof. intros H. do 10 (destruct k as [|k]; [vm_compute; auto|]). lia. Qed.

Lemma st_facts code : code < 1000 ->
  exists a b c, st_bytes code = [a; b; c] /\ dgb a = true /\ dgb b = true /\ dgb c = true /\
    byte_eqb a SP = false /\ HapReqLine.all HapReqLine.nocrlf (st_bytes code).
Proof.
  intros H.
  assert (H1 : code / 100 < 10) by (apply Nat.Div0.div_lt_upper_bound; lia).
  pose proof (Nat.mod_upper_bound (code / 10) 10 ltac:(lia)) as H2.
  pose proof (Nat.mod_upper_bound code 10 ltac:(lia)) as H3.
  destruct (dg_facts _ H1) as (A1 & A2 & A3). destruct (dg_facts _ H2) as (B1 & B2 & B3).
  destruct (dg_facts _ H3) as (C1 & C2 & C3).
  exists (dg (code / 100)), (dg (code / 10 mod 10)), (dg (code mod 10)).
  repeat split; auto. unfold st_bytes, HapReqLine.all. repeat constructor; auto.
Qed.

Lemma ver_shape v minor : ver_ok v minor ->
  Forall (fun b => byte_eqb b SP = false) v /\ HapReqLine.all HapReqLine.nocrlf v /\ version_of v = (1, minor).
Proof.
  intros [[-> ->]|[-> ->]]; (split; [repeat constructor|split; [repeat constructor|reflexivity]]).
Qed.

Lemma gstatus_written v minor code rs maj' minor' code' :
  ver_ok v minor -> code < 1000 -> GStatus (v ++ SP :: st_bytes code ++ SP :: rs) maj' minor' code' ->
  maj' = 1 /\ minor' = minor /\ code' = code.
Proof.
  intros Hv Hc (proto & rest & sps & c3 & r & E & Hp & _ & Hver & Er & Hsps & Hl3 & _ & _ & Hc' & Hd).
  destruct (ver_shape v minor Hv) as (Hvs & _ & Hvv).
  destruct (first_sep (fun b => byte_eqb b SP) v proto SP SP _ _ Hvs Hp eq_refl eq_refl E) as (<- & _ & <-).
  rewrite Hvv in Hver. injection Hver as <- <-.
  destruct (st_facts code Hc) as (a & b & c & Est & Ha & Hb & Hcc & HaS & _).
  rewrite Est in Er.
  destruct sps as [|s sps].
  - cbn [app] in Er.
    destruct (EnvoyReq.app_same_len [a; b; c] (SP :: rs) c3 r Er ltac:(rewrite Hl3; reflexivity)) as [E3 _].
    subst c3. rewrite <- Est in Hd.
    assert (Hd' : st_bytes code = st_bytes code') by (apply Hd; rewrite Est; cbn; rewrite Ha, Hb, Hcc; reflexivity).
    destruct (st_bytes_ok code Hc) as [_ V1]. destruct (st_bytes_ok code' Hc') as [_ V2].
    rewrite Hd' in V1. auto with *.
  - exfalso. cbn [app] in Er. injection Er as Es _. subst s. inversion Hsps as [|? ? Hs _]; subst.
    rewrite Hs in HaS. discriminate HaS.
Qed.

Lemma ser_fields_split n v fs y :
  flat_map ser_field ((n, v) :: fs) ++ y = (n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ y).
Proof. cbn [flat_map]. unfold ser_field, CRLF_b. cbn [fst snd]. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. Qed.

Lemma next_not_cont fs y : forallb field_ok fs = true ->
  forall b l x1, GLine (flat_map ser_field fs ++ CRLF_b ++ y) (b :: l) x1 -> is_sp_htab b = false.
Proof.
  intros Hok b l x1 Hl. destruct fs as [|[n v] fs].
  - cbn [flat_map app CRLF_b] in Hl.
    destruct (gline_written [] y (b :: l) x1 (Forall_nil _) Hl) as [E _]. discriminate E.
  - cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf _].
    destruct (EnvoyReq.field_line_shape n v (field_ok_ctl_wider _ Hf)) as (Hn & Hne & Hall & _).
    rewrite ser_fields_split in Hl.
    destruct (gline_written _ _ _ _ Hall Hl) as [E _].
    destruct n as [|b0 n]; [contradiction|]. injection E as <- _.
    pose proof (first_ok_sound _ _ _ _ EnvoyReq.name_first Hn) as H. unfold EnvoyReq.not_spht in H.
    apply negb_true_iff in H. exact H.
Qed.

Lemma gcont_none x ls x2 : GCont x ls x2 ->
  (forall b l x1, GLine x (b :: l) x1 -> is_sp_htab b = false) -> ls = [] /\ x2 = x.
Proof.
  intros H Hn. inversion H as [|x0 b l x1 ls' x2' Hl Hs _]; subst; [auto|].
  rewrite (Hn _ _ _ Hl) in Hs. discriminate Hs.
Qed.

Theorem grfields_write fs : forall y fs' y',
  forallb field_ok fs = true -> GRFields (flat_map ser_field fs ++ CRLF_b ++ y) fs' y' -> fs' = fs /\ y' = y.
Proof.
  induction fs as [|[n v] fs IH]; intros y fs' y' Hok HF.
  - cbn [flat_map app CRLF_b] in HF.
    inversion HF as [x x' Hl | x b l x1 ls x2 n' v' fs0 x' Hl _ _ _ _]; subst.
    + destruct (gline_written [] y [] y' (Forall_nil _) Hl) as [_ ->]. auto.
    + destruct (gline_written [] y _ _ (Forall_nil _) Hl) as [E _]. discriminate E.
  - pose proof Hok as Hok'. cbn [forallb] in Hok. apply andb_true_iff in Hok as [Hf Hfs].
    destruct (EnvoyReq.field_line_shape n v (field_ok_ctl_wider _ Hf)) as (_ & Hne & Hall & _ & Ht & Hnc).
    rewrite ser_fields_split in HF.
    inversion HF as [x x' Hl | x b l x1 ls x2 n' v' fs0 x' Hl _ Hc Hkv HF']; subst.
    + destruct (gline_written _ _ _ _ Hall Hl) as [E _]. destruct n; [contradiction|discriminate E].
    + destruct (gline_written _ _ _ _ Hall Hl) as [E ->].
      destruct (gcont_none _ _ _ Hc (next_not_cont fs y Hfs)) as [-> ->].
      destruct (Hkv eq_refl) as (rest & E' & Hn' & ->).
      rewrite E in E'.
      destruct (first_sep EnvoyReq.is_colon n n' COLON COLON v rest (EnvoyReq.no_colon _ Hnc) Hn' eq_refl eq_refl E')
        as (<- & _ & <-).
      destruct (IH y fs0 y' Hfs HF') as [-> ->]. rewrite Ht. auto.
Qed.

Lemma rw_split w y : rw_bytes w ++ y =
  (rw_v w ++ SP :: st_bytes (rw_code w) ++ SP :: rw_rs w) ++ CR :: LF ::
  (flat_map ser_field (rw_fs w) ++ CRLF_b ++ opayload (rw_hx w) (rw_fr w) (rw_body w) ++ y).
Proof. unfold rw_bytes, oser. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. cbn [app]. unfold CRLF_b at 1. cbn [app]. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. Qed.

Lemma grhead_write w y l x1 maj minor code fs x2 : rw_ok w ->
  GLine (rw_bytes w ++ y) l x1 -> GStatus l maj minor code -> GRFields x1 fs x2 ->
  maj = 1 /\ minor = rw_minor w /\ code = rw_code w /\ fs = rw_fs w /\
  x2 = opayload (rw_hx w) (rw_fr w) (rw_body w) ++ y.
Proof.
  intros Hw Hl Hs HF. pose proof Hw as (_ & Hv & [_ Hc] & _ & Hr & _ & Hfs & _).
  rewrite rw_split in Hl.
  assert (Hall : HapReqLine.all HapReqLine.nocrlf (rw_v w ++ SP :: st_bytes (rw_code w) ++ SP :: rw_rs w)).
  { destruct (ver_shape _ _ Hv) as (_ & Hv' & _). destruct (st_facts _ Hc) as (_ & _ & _ & _ & _ & _ & _ & _ & Hst).
    apply matchb_spec in Hr. pose proof (alpha_ok_sound _ _ _ nocrlf_reason Hr) as Hrs.
    unfold HapReqLine.all in *. apply Forall_app. split; [exact Hv'|]. constructor; [reflexivity|].
    apply Forall_app. split; [exact Hst|]. constructor; [reflexivity|exact Hrs]. }
  destruct (gline_written _ _ _ _ Hall Hl) as [-> ->].
  destruct (gstatus_written _ _ _ _ _ _ _ Hv Hc Hs) as (-> & -> & ->).
  destruct (grfields_write _ _ _ _ Hfs HF) as [-> ->]. auto.
Qed.

Lemma grbody_write w y body' y' : rw_ok w -> (rw_fr w = OClose -> y = []) ->
  GRBody (rw_m w) (rw_code w) 1 (rw_minor w) (rw_fs w) (opayload (rw_hx w) (rw_fr w) (rw_body w) ++ y) body' y' ->
  body' = obody (rw_fr w) (rw_body w) /\ y' = y.
Proof.
  intros Hw Hc HB. pose proof Hw as (Hx & _ & _ & _ & _ & _ & _ & _ & _ & Hfr).
  destruct (rw_fr w) as [| |cs tr|] eqn:Efr; cbn [opayload obody] in HB |- *.
  - inversion HB as [x Hnb | x v b x' Hnb _ _ _ _ | x n b x' Hnb _ _ _ _ _ _ | x Hnb _ _]; subst;
      [auto|rewrite Hfr in Hnb; discriminate..].
  - destruct Hfr as (Hnb & Hte & w0 & Hcl & Hm & Hd).
    inversion HB as [x Hnb' | x v b x' _ _ Hte' _ _ | x n b x' _ _ _ _ Hn Ex Hl | x _ _ Hno]; subst.
    + rewrite Hnb in Hnb'. discriminate.
    + rewrite Hte in Hte'. discriminate.
    + rewrite Hcl, (cl_elems_single w0 Hm) in Hn. inversion Hn as [|? ? Hv _]; subst.
      destruct (EnvoyReq.app_same_len _ _ _ _ Ex ltac:(lia)) as [-> ->]. auto.
    + exfalso. apply Hno. rewrite Hcl, (cl_elems_single w0 Hm). split; [discriminate|repeat constructor; exact Hm].
  - destruct Hfr as (Hnb & Hmin & Hte & Hcl & Hcs & Htr).
    assert (Ht : te_r 1 (rw_minor w) (rw_fs w) = true) by (unfold te_r; rewrite Hmin, Hte; reflexivity).
    inversion HB as [x Hnb' | x v b x' _ _ Hte' Hlv HC | x n b x' _ Ht' _ _ _ _ _ | x _ Ht' _]; subst.
    + rewrite Hnb in Hnb'. discriminate.
    + destruct (go_chunked_write (rw_hx w) cs tr Hx (forallb_ctl_wider tr Htr) y body' y' HC) as [-> ->]. auto.
    + rewrite Ht in Ht'. discriminate.
    + rewrite Ht in Ht'. discriminate.
  - destruct Hfr as (Hnb & Hte & Hcl & _). specialize (Hc eq_refl). subst y.
    inversion HB as [x Hnb' | x v b x' _ _ Hte' _ _ | x n b x' _ _ Hne _ _ _ _ | x _ _ _]; subst.
    + rewrite Hnb in Hnb'. discriminate.
    + rewrite Hte in Hte'. discriminate.
    + rewrite Hcl in Hne. exfalso. apply Hne. reflexivity.
    + rewrite app_nil_r. auto.
Qed.

Theorem go_resp_write w y c b r : rw_ok w -> (rw_fr w = OClose -> y = []) ->
  GResp (rw_m w) (rw_bytes w ++ y) c b r -> (c, b) = rw_view w /\ r = y.
Proof.
  intros Hw Hc HR. pose proof Hw as (_ & _ & [Hlo _] & _).
  inversion HR as [x l x1 maj minor code fs x2 body x' Hl Hs HF HB
                  | x l x1 maj minor code fs x2 code' body x' Hl Hs Hi _ HF _]; subst.
  - destruct (grhead_write w y _ _ _ _ _ _ _ Hw Hl Hs HF) as (-> & -> & -> & -> & ->).
    destruct (grbody_write w y _ _ Hw Hc HB) as [-> ->]. auto.
  - destruct (grhead_write w y _ _ _ _ _ _ _ Hw Hl Hs HF) as (_ & _ & -> & _). lia.
Qed.

Lemma gresp_nil m c b r : GResp m [] c b r -> False.
Proof. intros H. inversion H; subst; eapply gline_nil; eassumption. Qed.

Theorem go_rfaithful rd : go_rd rd -> rfaithful rd.
Proof.
  intros H. split.
  - intros eof m. destruct (rd eof m []) as [[[[c b] r] k]|] eqn:E; [|reflexivity].
    exfalso. exact (gresp_nil _ _ _ _ (H _ _ _ _ _ _ _ E)).
  - intros w eof y Hw Hc.
    destruct (rd eof (rw_m w) (rw_bytes w ++ y)) as [[[[c b] r] k]|] eqn:E; [|exact I].
    apply (go_resp_write w y c b r Hw); [intros Ho; exact (proj2 (Hc Ho))|exact (H _ _ _ _ _ _ _ E)].
Qed.

(** ** Go's server writes its answers *)

Record go_res := mkGoRes {
  gr_code : nat;
  gr_rs : bytes;
  gr_v11 : bool;              (** the request was HTTP/1.1 *)
  gr_hs : list field;         (** the handler's fields, framing excluded *)
  gr_cl : option nat;         (** the handler's Content-Length *)
  gr_small : bool;            (** the handler returned before the first flush *)
  gr_parts : list bytes;      (** the handler's writes *)
}.

Definition go_frame (m : bytes) (r : go_res) : list field * ofr * bytes :=
  let body := concat (gr_parts r) in
  if (gr_code r =? 204) || (gr_code r =? 304) then ([], OBodiless, [])
  else if bytes_eqb m s_HEAD then
    (match gr_cl r with Some n => [cl_f n] | None => [] end, OBodiless, [])
  else match gr_cl r with
  | Some n => ([cl_f n], OLen, firstn n body)
  | None =>
      if gr_small r then ([cl_f (length body)], OLen, body)
      else if gr_v11 r then ([te_f], OChunk (gr_parts r) [], body)
      else ([], OClose, body)
  end.

Definition go_rw (m : bytes) (r : go_res) : rwrite :=
  mkRw hex m (if gr_v11 r then s_HTTP11 else s_HTTP10) (if gr_v11 r then 1 else 0)
    (gr_code r) (gr_rs r) (gr_hs r ++ fst (fst (go_frame m r)))
    (snd (fst (go_frame m r))) (snd (go_frame m r)).

Definition go_ok (m : bytes) (r : go_res) : Prop :=
  200 <= gr_code r < 1000 /\ bytes_eqb m s_CONNECT = false /\
  matchb reason_phrase (gr_rs r) = true /\ bytes_eqb (trim_lws (SP :: gr_rs r)) (gr_rs r) = true /\
  forallb field_ok (gr_hs r) = true /\
  field_values s_content_length (gr_hs r) = [] /\ field_values s_transfer_encoding (gr_hs r) = [] /\
  (forall n, gr_cl r = Some n -> n <= length (concat (gr_parts r))).

Theorem go_writes_ok m r : go_ok m r -> rw_ok (go_rw m r).
Proof.
  intros ([Hlo Hhi] & Hcn & Hr & Htr & Hfs & Hcl & Hte & Hlen).
  assert (Htn : tunnel m (gr_code r) = false).
  { unfold tunnel. rewrite Hcn. replace (gr_code r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
  assert (Hnb : no_body m (gr_code r) = (gr_code r =? 204) || (gr_code r =? 304) || bytes_eqb m s_HEAD).
  { unfold no_body. replace (gr_code r <? 200) with false by (symmetry; apply Nat.ltb_ge; exact Hlo).
    rewrite !andb_false_r, !orb_false_r. destruct (bytes_eqb m s_HEAD), (gr_code r =? 204), (gr_code r =? 304); reflexivity. }
  assert (Hff : forallb field_ok (fst (fst (go_frame m r))) = true).
  { unfold go_frame. destruct ((gr_code r =? 204) || (gr_code r =? 304)); [reflexivity|].
    destruct (bytes_eqb m s_HEAD); [destruct (gr_cl r); cbn [fst forallb]; rewrite ?cl_f_ok; reflexivity|].
    destruct (gr_cl r); [cbn [fst forallb]; rewrite cl_f_ok; reflexivity|].
    destruct (gr_small r); [cbn [fst forallb]; rewrite cl_f_ok; reflexivity|].
    destruct (gr_v11 r); cbn [fst forallb]; rewrite ?te_f_ok; reflexivity. }
  unfold rw_ok, go_rw. cbn [rw_hx rw_m rw_v rw_minor rw_code rw_rs rw_fs rw_fr rw_body].
  split; [exact hex_hx_ok|]. split; [destruct (gr_v11 r); [left|right]; auto|]. split; [lia|]. split; [exact Hcn|].
  split; [exact Hr|]. split; [exact Htr|]. split; [rewrite forallb_app, Hfs, Hff; reflexivity|].
  unfold ofr_ok. rewrite !field_values_app, Hcl, Hte. cbn [app]. rewrite Hnb.
  unfold go_frame.
  destruct ((gr_code r =? 204) || (gr_code r =? 304)) eqn:E24.
  - cbn [fst snd]. split; [left; reflexivity|]. split; [exact Htn|]. reflexivity.
  - cbn [orb]. destruct (bytes_eqb m s_HEAD) eqn:Eh.
    + destruct (gr_cl r); cbn [fst snd]; rewrite ?fv_cl_f_te; (split; [left; reflexivity|]); (split; [exact Htn|reflexivity]).
    + destruct (gr_cl r) as [n|] eqn:El.
      * cbn [fst snd]. rewrite fv_cl_f_te, fv_cl_f_cl. split; [left; reflexivity|]. split; [exact Htn|].
        split; [reflexivity|]. split; [reflexivity|].
        exists (dec n). split; [reflexivity|]. split; [apply dec_ok|]. rewrite (proj2 (dec_ok n)). symmetry.
        apply firstn_length_le. exact (Hlen n eq_refl).
      * destruct (gr_small r).
        -- cbn [fst snd]. rewrite fv_cl_f_te, fv_cl_f_cl. split; [left; reflexivity|]. split; [exact Htn|].
           split; [reflexivity|]. split; [reflexivity|].
           exists (dec (length (concat (gr_parts r)))). split; [reflexivity|]. split; [apply dec_ok|]. apply dec_ok.
        -- destruct (gr_v11 r); cbn [fst snd].
           ++ rewrite fv_te_f_te, fv_te_f_cl. split; [right; reflexivity|]. split; [exact Htn|]. repeat split.
           ++ split; [left; reflexivity|]. split; [exact Htn|]. repeat split.
Qed.

Definition go_writes (w : rwrite) : Prop := exists m r, go_ok m r /\ w = go_rw m r.

Lemma go_writes_rw w : go_writes w -> rw_ok w.
Proof. intros (m & r & H & ->). exact (go_writes_ok m r H). Qed.

(** Close-delimited only to an HTTP/1.0 request without a length. *)
Lemma go_rw_close m r : rw_fr (go_rw m r) = OClose -> gr_v11 r = false.
Proof.
  unfold go_rw, go_frame. cbn [rw_fr].
  destruct ((gr_code r =? 204) || (gr_code r =? 304)); [discriminate|].
  destruct (bytes_eqb m s_HEAD); [discriminate|]. destruct (gr_cl r); [discriminate|].
  destruct (gr_small r); [discriminate|]. destruct (gr_v11 r); [discriminate|reflexivity].
Qed.

(** ** Pairs, both directions *)

(** Go in front.  [rd] is any reader in Go's class. *)
Theorem rpair_go_ngx rd lim fuel eof ws serve :
  go_rd rd -> Forall go_front ws -> answers NgxW.ngx_writes eof serve ->
  reads_answers rd eof ws (be_stream (be_ngx lim) fuel (qstream ws)) serve.
Proof.
  intros Hrd Hws Hs. apply (rpair_gen NgxW.ngx_writes); [apply go_rfaithful; exact Hrd|exact NgxW.ngx_writes_ok| |exact Hs].
  exact (pair_go_ngx lim fuel ws Hws).
Qed.

Theorem rpair_go_hap rd fuel eof ws serve :
  go_rd rd -> Forall go_front ws -> answers HapW.hap_writes eof serve ->
  reads_answers rd eof ws (be_stream be_hap fuel (qstream ws)) serve.
Proof.
  intros Hrd Hws Hs. apply (rpair_gen HapW.hap_writes); [apply go_rfaithful; exact Hrd|exact HapW.hap_writes_ok| |exact Hs].
  exact (pair_go_hap fuel ws Hws).
Qed.

Theorem rpair_go_tomcat rd be fuel eof ws serve :
  go_rd rd -> NgxTomcat.tomcat_be be -> Forall go_front ws -> answers tc_writes eof serve ->
  reads_answers rd eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hrd Hb Hws Hs. apply (rpair_gen tc_writes); [apply go_rfaithful; exact Hrd|exact tc_writes_rw| |exact Hs].
  exact (pair_go_tomcat be fuel ws Hb Hws).
Qed.

(** Envoy behind: any writer whose answers are [rw_ok]. *)
Theorem rpair_go_env rd be fuel eof ws serve :
  go_rd rd -> EnvoyReq.envoy_be be -> Forall go_front ws -> answers rw_ok eof serve ->
  reads_answers rd eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hrd Hb Hws Hs. apply (rpair_gen rw_ok); [apply go_rfaithful; exact Hrd|auto| |exact Hs].
  exact (pair_go_env be fuel ws Hb Hws).
Qed.

Theorem rpair_go_go rd be fuel eof ws serve :
  go_rd rd -> go_be be -> Forall go_front ws -> answers go_writes eof serve ->
  reads_answers rd eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hrd Hb Hws Hs. apply (rpair_gen go_writes); [apply go_rfaithful; exact Hrd|exact go_writes_rw| |exact Hs].
  exact (pair_go_go be fuel ws Hb Hws).
Qed.

(** Go behind. *)
Theorem rpair_ngx_go lim be fuel eof ws serve :
  go_be be -> Forall NgxTomcat.ngx_front_vis ws -> answers go_writes eof serve ->
  reads_answers (rd_ngx lim) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen go_writes); [apply rfaithful_ngx|exact go_writes_rw| |exact Hs].
  exact (pair_ngx_go be fuel ws Hb Hws).
Qed.

Theorem rpair_hap_go be fuel eof ws serve :
  go_be be -> Forall (fun w => hap_front_dev w /\ forallb XReqLine.vis_byte (qw_t w) = true) ws ->
  answers go_writes eof serve ->
  reads_answers (rd_hap true) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen go_writes); [apply rfaithful_hap|exact go_writes_rw| |exact Hs].
  exact (pair_hap_go be fuel ws Hb Hws).
Qed.

Theorem rpair_pg_go upg be fuel eof ws serve :
  go_be be -> Forall PingoraFwd.pg_front ws -> answers go_writes eof serve ->
  reads_answers (rd_pg upg) eof ws (be_stream be fuel (qstream ws)) serve.
Proof.
  intros Hb Hws Hs. apply (rpair_gen go_writes); [apply rfaithful_pg|exact go_writes_rw| |exact Hs].
  exact (pair_pg_go be fuel ws Hb Hws).
Qed.

(** ** A deviation: a space before the colon *)

(** "Content-Length : 5" is a field named "Content-Length " for Go, so
    the answer has no length and runs to the end of the connection,
    taking the next answer into its content.  A lenient RFC reader takes
    it as Content-Length 5 (RFC 9112 §5.1 says to reject it; a strict
    reader does).  Go's reading never ends an answer earlier than the
    back end meant, so it does not poison the queue: it swallows. *)
Local Open Scope string_scope.
Definition r_crlf : bytes := [CR; LF].
Definition r_get : bytes := s2b "GET".
Definition r1_next : bytes := s2b "HTTP/1.1 200 OK" ++ r_crlf ++ s2b "Content-Length: 0" ++ r_crlf ++ r_crlf.
Definition r1_wire : bytes :=
  s2b "HTTP/1.1 200 OK" ++ r_crlf ++ s2b "Content-Length : 5" ++ r_crlf ++ r_crlf ++ s2b "hello" ++ r1_next.

Theorem go_r1 :
  GResp r_get r1_wire 200 (s2b "hello" ++ r1_next) [] /\
  exists r c, spec_resp rlenient false r_get r1_wire = RAccept r r1_next c /\ rsp_body r = s2b "hello".
Proof.
  split.
  - apply (GRs_final r_get r1_wire (s2b "HTTP/1.1 200 OK")
      (s2b "Content-Length : 5" ++ r_crlf ++ r_crlf ++ s2b "hello" ++ r1_next) 1 1 200
      [(s2b "Content-Length ", s2b "5")] (s2b "hello" ++ r1_next)).
    + left. split; [reflexivity|]. vm_compute. repeat constructor.
    + exists (s2b "HTTP/1.1"), (s2b "200 OK"), [], (s2b "200"), (s2b " OK").
      split; [reflexivity|]. split; [vm_compute; repeat constructor|].
      split; [apply matchb_spec; vm_compute; reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [constructor|]. split; [reflexivity|].
      split; [intros b c3' E; vm_compute in E; injection E as <- _; reflexivity|].
      split; [right; eexists; reflexivity|]. split; [lia|]. intros _. vm_compute. reflexivity.
    + eapply (GRF_line _ x43 (s2b "ontent-Length : 5") (r_crlf ++ s2b "hello" ++ r1_next) [] _
        (s2b "Content-Length ") (s2b "5")).
      * left. split; [vm_compute; reflexivity|]. vm_compute. repeat constructor.
      * reflexivity.
      * constructor.
      * intros _. exists (s2b " 5"). split; [vm_compute; reflexivity|]. split; [vm_compute; repeat constructor|].
        vm_compute. reflexivity.
      * apply GRF_end. left. split; [vm_compute; reflexivity|constructor].
    + apply GRB_close; [vm_compute; reflexivity|vm_compute; reflexivity|].
      vm_compute. intros [H _]. apply H. reflexivity.
  - eexists. eexists. split; [vm_compute; reflexivity|reflexivity].
Qed.
