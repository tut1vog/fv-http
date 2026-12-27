(** * IV601 to IV610: what HAProxy writes to the client for a response

    [HapRelay.YPut] said that a response is written, and where; the octets
    were a number (IV-O399).  Here is the text, as a function of what was
    read, for the default configuration, a response from an HTTP/1.1 server
    to an HTTP/1.1 client, with a length ([Out_ok]).  Written by reading
    HAProxy 3.5.0 (IV-O399a):

    - [h1_format_htx_stline]: "HTTP/1.1", the code; the reason that was
      read, or that of [http_get_reason] if it was empty ([std_reason]);
    - [h1_make_headers], [h1_format_htx_hdr]: "name: value" for each field
      held, in order, names in lower case (since they were read).  Of
      several Content-Length fields the first; Transfer-Encoding goes, when
      the output is not chunked ([HapFwd.hap_hdrs]);
    - [h1_make_eoh], [h1_update_res_conn_value]: "connection: close" behind
      them, if this connection is not kept.  [ka] is that choice; it is
      HAProxy's, and free here;
    - then the content.  That the octets which pass through the channel, or
      through the fast-forward path beside it, are those that were read is
      IV-O399b; it is not shown.

    What is proved, apart from each other:
    - what must be kept (IV605, IV607, IV608): [put_status], [put_body],
      [put_kept] (every field but Connection, Content-Length and
      Transfer-Encoding, with its value and in its order; no domain needed),
      [put_length] (the length), [put_client]: any client that follows RFC
      9112 reads status, content and these fields, and stops at the end;
    - what may change (IV602): [put_fields_ok]: on the domain the fields are
      those held, with names in lower case, and at most one field more;
      [put_differs]: so the octets need not be those of the server;
    - what is not modelled: response rules and filters, compression, cache,
      h1-case-adjust, chunked and close-delimited output, HTTP/1.0 peers,
      upgrades, 1xx, 204, trailers.

    [zrun] (IV604, IV609): a run of [HapRelay] with the octets on the client
    connection.  It adds no step, and a step that writes a response writes
    [hap_text] of the response taken.  What HAProxy writes of its own stays
    free.  [z_len]: the places of [HapRelay] count these octets; [z_at]: at
    the place of a relayed response stands its text.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response H1Ser RSer HapReqLine HapHeaders.
From FvHttp Require HapResp HapFwd HapFull.
From FvHapBridge Require Import HapHtx.
From IVLife Require Import HapSafe HapOutput HapLength HapRelay HapRespSrc RespText.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The writing function (IV603) *)
Definition reasons : list (nat * String.string) :=
  [(100, "Continue"); (101, "Switching Protocols"); (102, "Processing");
   (200, "OK"); (201, "Created"); (202, "Accepted");
   (203, "Non-Authoritative Information"); (204, "No Content"); (205, "Reset Content");
   (206, "Partial Content"); (207, "Multi-Status"); (210, "Content Different");
   (226, "IM Used"); (300, "Multiple Choices"); (301, "Moved Permanently");
   (302, "Found"); (303, "See Other"); (304, "Not Modified");
   (305, "Use Proxy"); (307, "Temporary Redirect"); (308, "Permanent Redirect");
   (310, "Too many Redirects"); (400, "Bad Request"); (401, "Unauthorized");
   (402, "Payment Required"); (403, "Forbidden"); (404, "Not Found");
   (405, "Method Not Allowed"); (406, "Not Acceptable"); (407, "Proxy Authentication Required");
   (408, "Request Time-out"); (409, "Conflict"); (410, "Gone");
   (411, "Length Required"); (412, "Precondition Failed"); (413, "Request Entity Too Large");
   (414, "Request-URI Too Long"); (415, "Unsupported Media Type"); (416, "Requested range unsatisfiable");
   (417, "Expectation failed"); (418, "I'm a teapot"); (421, "Misdirected Request");
   (422, "Unprocessable Content"); (423, "Locked"); (424, "Method failure");
   (425, "Too Early"); (426, "Upgrade Required"); (428, "Precondition Required");
   (429, "Too Many Requests"); (431, "Request Header Fields Too Large"); (449, "Retry With");
   (450, "Blocked by Windows Parental Controls"); (451, "Unavailable For Legal Reasons"); (456, "Unrecoverable Error");
   (499, "client has closed connection"); (500, "Internal Server Error"); (501, "Not Implemented");
   (502, "Bad Gateway or Proxy Error"); (503, "Service Unavailable"); (504, "Gateway Time-out");
   (505, "HTTP Version not supported"); (506, "Variant also negotiate"); (507, "Insufficient storage");
   (508, "Loop detected"); (509, "Bandwidth Limit Exceeded"); (510, "Not extended");
   (511, "Network authentication required"); (520, "Web server is returning an unknown error")].
Definition other_reason (c : nat) : String.string :=
  if c <? 100 then "Other" else if c <? 200 then "Informational" else if c <? 300 then "Success" else if c <? 400 then "Redirection" else if c <? 500 then "Client Error" else if c <? 600 then "Server Error" else "Other".
Definition std_reason (c : nat) : bytes := s2b (match find (fun x => fst x =? c) reasons with Some x => snd x | None => other_reason c end).
Lemma std_reason_ok c : reason_ok (std_reason c) = true.
Proof.
  unfold std_reason. destruct (find _ reasons) as [x|] eqn:E.
  - apply find_some in E as (I & _). assert (A : forallb (fun x => reason_ok (s2b (snd x))) reasons = true) by (vm_compute; reflexivity). rewrite forallb_forall in A. exact (A x I).
  - unfold other_reason. repeat match goal with |- context [if ?b then _ else _] => destruct b end; vm_compute; reflexivity.
Qed.
Definition put_reason (c : nat) (why : bytes) : bytes := if is_nil why then std_reason c else why.
Definition put_fields (ka : bool) (r : resp) : list field :=
  HapFwd.hap_hdrs false true false false (map lower_hdr (rp_fields r)) ++ (if ka then [] else [(s_connection, s_close)]).
Definition hap_text (ka : bool) (why : bytes) (r : resp) : bytes := resp_text (rp_code r) (put_reason (rp_code r) why) (put_fields ka r) (rp_body r).

(** *** Where the function is that of the code *)
Record Out_ok (r : resp) : Prop := mkOutOk {
  oo_version : rp_vsn r = s_HTTP11;
  oo_code : 200 <= rp_code r < 600 /\ rp_code r <> 204;
  oo_trail : rp_trail r = [];
  oo_fields : exists a nm n b, rp_fields r = a ++ [(nm, dec n)] ++ b /\ lower nm = s_content_length /\ matchb field_name nm = true /\ forallb plain_field a = true /\ forallb plain_field b = true /\ (rp_body r = [] \/ n = length (rp_body r)) }.

(** ** What must be kept, without a domain (IV605, IV607, IV608) *)
Definition passes (f : field) : bool := let n := lower (fst f) in negb (bytes_eqb n s_content_length) && negb (bytes_eqb n s_transfer_encoding) && negb (bytes_eqb n s_connection).
Lemma passes_lower f : passes (lower_hdr f) = passes f.
Proof. unfold passes, lower_hdr. cbn [fst]. rewrite lower2. reflexivity. Qed.
Lemma hdrs_passes c l fs : forall t s, filter passes (HapFwd.hap_hdrs c l t s fs) = filter passes fs.
Proof.
  induction fs as [|[n v] fs IH]; intros t s; [reflexivity|]. cbn [HapFwd.hap_hdrs filter]. unfold ieq. destruct (bytes_eqb (lower n) s_transfer_encoding) eqn:E1.
  - assert (P : forall w, passes (n, w) = false) by (intros w; unfold passes; cbn [fst]; rewrite E1, andb_false_r; reflexivity). rewrite P. destruct (c && negb t); cbn [filter]; rewrite ?P; apply IH.
  - destruct (bytes_eqb (lower n) s_content_length) eqn:E2.
    + assert (P : passes (n, v) = false) by (unfold passes; cbn [fst]; rewrite E2; reflexivity). rewrite P. destruct (l && negb s); cbn [filter]; rewrite ?P; apply IH.
    + cbn [filter]. rewrite IH. reflexivity.
Qed.
Theorem put_kept ka r : filter passes (put_fields ka r) = map lower_hdr (filter passes (rp_fields r)).
Proof.
  unfold put_fields. rewrite filter_app, hdrs_passes. replace (filter passes (if ka then [] else [(s_connection, s_close)])) with (@nil field) by (destruct ka; reflexivity). rewrite app_nil_r.
  induction (rp_fields r) as [|f fs IH]; [reflexivity|]. cbn [map filter]. rewrite passes_lower. destruct (passes f); cbn [map]; rewrite IH; reflexivity.
Qed.
Corollary put_values ka r n : n <> s_content_length -> n <> s_transfer_encoding -> n <> s_connection -> field_values n (put_fields ka r) = field_values n (rp_fields r).
Proof.
  intros N1 N2 N3. assert (Q : forall fs, field_values n (filter passes fs) = field_values n fs).
  { induction fs as [|f fs IH]; [reflexivity|]. unfold field_values in *. cbn [filter]. destruct (passes f) eqn:P; cbn [filter]; destruct (bytes_eqb (lower (fst f)) n) eqn:E; cbn [map]; rewrite ?IH; try reflexivity.
    exfalso. apply bytes_eqb_eq in E. unfold passes in P. rewrite E, !andb_false_iff, !negb_false_iff in P. destruct P as [[P|P]|P]; apply bytes_eqb_eq in P; contradiction. }
  rewrite <- Q, put_kept, fv_lower. apply Q.
Qed.
Theorem put_length ka r : field_values s_content_length (put_fields ka r) = firstn 1 (field_values s_content_length (rp_fields r)).
Proof. unfold put_fields. rewrite field_values_app, HapFwd.hdrs_cl_gen, fv_lower. destruct ka; cbn; apply app_nil_r. Qed.
Theorem put_no_te ka r : field_values s_transfer_encoding (put_fields ka r) = [].
Proof. unfold put_fields. rewrite field_values_app, HapFwd.hdrs_te_off. destruct ka; reflexivity. Qed.

(** ** What may change, on the domain (IV602) *)
Lemma hdrs_plain fs : forall t s, forallb plain_field fs = true -> HapFwd.hap_hdrs false true t s (map lower_hdr fs) = map lower_hdr fs.
Proof.
  induction fs as [|f fs IH]; intros t s; [reflexivity|]. cbn [forallb map]. rewrite andb_true_iff. intros [P F]. unfold plain_field, HapFull.keep_hap in P. rewrite !andb_true_iff, !negb_true_iff in P.
  unfold lower_hdr at 1. cbn [HapFwd.hap_hdrs]. unfold ieq. rewrite lower2. replace (bytes_eqb (lower (fst f)) s_transfer_encoding) with false by (symmetry; tauto). replace (bytes_eqb (lower (fst f)) s_content_length) with false by (symmetry; tauto). rewrite (IH _ _ F). reflexivity.
Qed.
Lemma hdrs_app2 a : forall t s b, forallb plain_field a = true -> HapFwd.hap_hdrs false true t s (map lower_hdr a ++ b) = map lower_hdr a ++ HapFwd.hap_hdrs false true t s b.
Proof.
  induction a as [|f fs IH]; intros t s b; [reflexivity|]. cbn [forallb map app]. rewrite andb_true_iff. intros [P F]. unfold plain_field, HapFull.keep_hap in P. rewrite !andb_true_iff, !negb_true_iff in P.
  unfold lower_hdr at 1. cbn [HapFwd.hap_hdrs]. unfold ieq. rewrite lower2. replace (bytes_eqb (lower (fst f)) s_transfer_encoding) with false by (symmetry; tauto). replace (bytes_eqb (lower (fst f)) s_content_length) with false by (symmetry; tauto). rewrite (IH _ _ _ F). reflexivity.
Qed.
Theorem put_fields_ok ka r : Out_ok r -> put_fields ka r = map lower_hdr (rp_fields r) ++ (if ka then [] else [(s_connection, s_close)]).
Proof.
  intros [_ _ _ (a & nm & n & b & E & L & _ & Pa & Pb & _)]. unfold put_fields. f_equal. rewrite E, !map_app, (hdrs_app2 a _ _ _ Pa). f_equal. unfold lower_hdr at 1 3. cbn [map app HapFwd.hap_hdrs fst snd]. unfold ieq. rewrite L.
  change (bytes_eqb (lower s_content_length) s_transfer_encoding) with false. change (bytes_eqb (lower s_content_length) s_content_length) with true. cbn [andb negb]. rewrite (hdrs_plain b _ _ Pb). reflexivity.
Qed.

(** ** How a client reads it (IV604 to IV608) *)
Lemma lower_field f : field_ok f = true -> field_ok (lower_hdr f) = true.
Proof. unfold field_ok, lower_hdr. cbn [fst snd]. rewrite !andb_true_iff. intros [[N V] T]. rewrite V, T, (name_lower _ N). auto. Qed.
Lemma put_field_ok ka r : Out_ok r -> forallb field_ok (put_fields ka r) = true.
Proof.
  intros O. rewrite (put_fields_ok ka r O). destruct O as [_ _ _ (a & nm & n & b & E & L & Nm & Pa & Pb & _)]. rewrite forallb_app. apply andb_true_iff. split; [|destruct ka; vm_compute; reflexivity].
  rewrite E. apply forallb_forall. intros f I. apply in_map_iff in I as (g & <- & I). apply lower_field. rewrite !in_app_iff in I. destruct I as [I|[[<-|[]]|I]].
  - pose proof (plain_ok _ Pa) as Q. rewrite forallb_forall in Q. exact (Q g I).
  - pose proof (HFReceive.cl_field_ok n) as Q. unfold field_ok in *. cbn [fst snd] in *. rewrite !andb_true_iff in Q. rewrite Nm. cbn [andb]. apply andb_true_iff. tauto.
  - pose proof (plain_ok _ Pb) as Q. rewrite forallb_forall in Q. exact (Q g I).
Qed.
(** The content fits the request's method: as it does for what is read. *)
Definition Fits_m (m : bytes) (r : resp) : Prop := if no_body m (rp_code r) then rp_body r = [] else exists w, field_values s_content_length (rp_fields r) = [w] /\ cl_ok [(s_content_length, w)] (rp_body r) = true.
Lemma put_frame ka m r : Out_ok r -> Fits_m m r -> if no_body m (rp_code r) then rp_body r = [] else field_values s_content_length (put_fields ka r) <> [] /\ cl_ok (put_fields ka r) (rp_body r) = true.
Proof.
  intros O F. unfold Fits_m in F. destruct (no_body m (rp_code r)); [exact F|]. destruct F as (w & E & C). unfold cl_ok in *. rewrite put_length, E. split; [discriminate|exact C].
Qed.
Lemma put_reason_ok c why : reason_ok why = true -> reason_ok (put_reason c why) = true.
Proof. intros W. unfold put_reason. destruct (is_nil why); [apply std_reason_ok|exact W]. Qed.
Section READ.
Variables (ka : bool) (m why : bytes) (r : resp).
Hypotheses (O : Out_ok r) (W : reason_ok why = true) (F : Fits_m m r) (Nc : bytes_eqb m s_CONNECT = false).
(** By the strict reader, with the fields as written; and by any profile. *)
Theorem put_client_at eof x : Response.Resp rstrict eof m (hap_text ka why r ++ x) (mkResponse (1, 1) (rp_code r) (put_reason (rp_code r) why) (put_fields ka r) (rp_body r) []) x (if persistent 1 (put_fields ka r) then CKeep else CClose).
Proof.
  destruct (oo_code _ O) as (Hc & _). apply text_resp_at; [exact Hc|exact (put_reason_ok _ _ W)|exact (put_field_ok ka r O)|exact (put_no_te ka r)|apply no_tunnel; [lia|exact Nc]|exact (put_frame ka m r O F)].
Qed.
Theorem put_client eof x : exists c, Response.Resp rstrict eof m (hap_text ka why r ++ x) (mkResponse (1, 1) (rp_code r) (put_reason (rp_code r) why) (put_fields ka r) (rp_body r) []) x c.
Proof. eexists. apply put_client_at. Qed.
Theorem put_status rp eof x : exists v c, spec_resp rp eof m (hap_text ka why r ++ x) = RAccept v x c /\ rsp_status v = rp_code r /\ rsp_reason v = put_reason (rp_code r) why /\ rsp_body v = rp_body r.
Proof.
  destruct (oo_code _ O) as (Hc & _). apply text_client; [exact Hc|exact (put_reason_ok _ _ W)|exact (put_field_ok ka r O)|exact (put_no_te ka r)|apply no_tunnel; [lia|exact Nc]|exact (put_frame ka m r O F)].
Qed.
End READ.

(** ** The run with its octets (IV609) *)
(** The reason of response [m], where it was read. *)
Definition Said (s : yst) (m : nat) (why : bytes) : Prop := exists x v c z, nth_error (y_rd s) m = Some x /\ HapResp.prun HapResp.PBefore (skipn (fst (rd_at x)) (y_in s)) = HapResp.PDone v c why z.
Section RUN.
Variables (u : rules) (K : Type) (e : exec K).
Inductive zrun : yst -> bytes -> Prop :=
| Z0 : zrun ys0 []
| ZS s z s' t : zrun s z -> ystep u K e s s' -> length t = y_out s' - y_out s ->
    (forall w m r, y_wr s' = y_wr s ++ [w] -> wr_from w = Some (m, r) -> Out_ok r /\ exists ka why, Said s m why /\ t = hap_text ka why r) -> zrun s' (z ++ t).
Theorem z_run s z : zrun s z -> yrun u K e s.
Proof. induction 1 as [|s z s' t _ R S _ _]; [constructor|exact (YRS _ _ _ _ _ R S)]. Qed.

Lemma grown {T : Type} (l : list T) : exists k, l = l ++ k. Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma step_out s s' : ystep u K e s s' -> (exists l, y_rd s' = y_rd s ++ l) /\ (y_wr s' = y_wr s /\ y_out s' = y_out s \/ exists w, y_wr s' = y_wr s ++ [w] /\ wr_at w = (y_out s, y_out s') /\ y_out s < y_out s').
Proof.
  destruct 1; cbn [y_rd y_wr y_out]; (split; [first [apply grown|eexists; reflexivity]|]); try (left; split; reflexivity); right; eexists; (split; [reflexivity|]); cbn; (split; [reflexivity|lia]).
Qed.
Lemma said_grows s s' m why : ystep u K e s s' -> Said s m why -> Said s' m why.
Proof.
  intros S (x & v & c & z & E & P). destruct (step_out _ _ S) as ((l & El) & _). destruct (log_grows u K e _ _ S) as ((k & Ek) & _). exists x, v, c, (z ++ k). split; [rewrite El, nth_error_app1; [exact E|apply nth_error_Some; congruence]|].
  assert (L : fst (rd_at x) <= length (y_in s)). { destruct (Nat.le_gt_cases (fst (rd_at x)) (length (y_in s))) as [Q|Q]; [exact Q|]. rewrite skipn_all2 in P by lia. discriminate P. }
  rewrite Ek, skipn_app. replace (fst (rd_at x) - length (y_in s)) with 0 by lia. exact (prun_app _ _ _ _ _ _ k P).
Qed.
Theorem z_len s z : zrun s z -> length z = y_out s.
Proof.
  induction 1 as [|s z s' t _ IH S L _]; [reflexivity|]. rewrite length_app, IH, L. destruct (step_out _ _ S) as (_ & [(_ & E)|(w & _ & _ & Q)]); lia.
Qed.
(** At its place stands the text of the response taken. *)
Definition at_place (z : bytes) (p : nat * nat) : bytes := firstn (snd p - fst p) (skipn (fst p) z).
Theorem z_at s z i w m r : zrun s z -> nth_error (y_wr s) i = Some w -> wr_from w = Some (m, r) ->
  snd (wr_at w) <= length z /\ Out_ok r /\ exists ka why, Said s m why /\ at_place z (wr_at w) = hap_text ka why r.
Proof.
  intros R. induction R as [|s z s' t R IH S L T]; intros E F; [destruct i; discriminate E|]. pose proof (z_len _ _ R) as Lz. destruct (step_out _ _ S) as (_ & O).
  assert (Old : nth_error (y_wr s) i = Some w -> snd (wr_at w) <= length (z ++ t) /\ Out_ok r /\ exists ka why, Said s' m why /\ at_place (z ++ t) (wr_at w) = hap_text ka why r).
  { intros E'. destruct (IH E' F) as (Q & Ok & ka & why & Sd & A). split; [rewrite length_app; lia|]. split; [exact Ok|]. exists ka, why. split; [exact (said_grows _ _ _ _ S Sd)|]. rewrite <- A. unfold at_place. rewrite skipn_app, firstn_app.
    pose proof (pl_out _ (places_ok u K e s (z_run _ _ R))) as Pl.
    assert (B : fst (wr_at w) <= snd (wr_at w)).
    { apply (map_nth_error wr_at) in E'. revert E' Pl. generalize (map wr_at (y_wr s)) as l. generalize 0 as a. clear. intros a l. revert a i. induction l as [|(b, c) l IHl]; intros a [|i] E Pl; try discriminate E; destruct Pl as (Ea & Lt & Pl); [injection E as <-; cbn; lia|exact (IHl _ _ E Pl)]. }
    rewrite length_skipn. replace (snd (wr_at w) - fst (wr_at w) - (length z - fst (wr_at w))) with 0 by lia. apply app_nil_r. }
  destruct O as [(E1 & _)|(w' & E1 & A & Lt)]; [rewrite E1 in E; exact (Old E)|]. rewrite E1 in E. apply snoc_inv in E as [E|(_ & ->)]; [exact (Old E)|]. destruct (T w' m r E1 F) as (Ok & ka & why & Sd & Et).
  rewrite A. cbn [snd]. split; [rewrite length_app; lia|]. split; [exact Ok|]. exists ka, why. split; [exact (said_grows _ _ _ _ S Sd)|]. rewrite <- Et. unfold at_place. cbn [fst snd].
  rewrite skipn_app, <- Lz, skipn_all, Nat.sub_diag. cbn [app skipn]. apply firstn_all2. lia.
Qed.
End RUN.
