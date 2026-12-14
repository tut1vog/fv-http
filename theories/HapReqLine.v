(** * HAProxy 3.5.0 request line: a byte-level model and its refinement.

    [qstep]/[qrun] transcribe the request-line states of
    [h1_headers_to_hdr_list] (src/h1.c, tag v3.5.0), from
    [H1_MSG_RQBEFORE] to [H1_MSG_RQLINE_END], for a request received on a
    frontend with the defaults that apply to a client on a public address:

    - the implicit "untrusted" hardening profile
      ([HTTP_HRD_UNTRUSTED_DEFAULT], src/mux_h1.c [h1_init]), so
      [http_harden(HTTP_HRD_REJ_LCASE_METHOD)] holds;
    - no "option accept-unsafe-violations-in-http-request", so
      [h1m->err_pos = -2] ([h1m_init_req]) and every [err_pos < -1] test
      takes the strict branch ('#' and bytes >= 0x80 in the target are
      rejected).

    The pointers [sl.rq.m], [sl.rq.u], [sl.rq.v] are replaced by the bytes
    they delimit, accumulated in reverse.  The model returns the raw
    version bytes: the version check ([h1_process_req_vsn], src/h1_htx.c)
    runs only once the whole header block is in, so it belongs to the
    request-level model ([HapReq]).  An HTTP/0.9 line (no version) always
    ends in a rejection: [h1_process_req_vsn] refuses an empty version in
    strict mode; until the LF after a CR arrives the C code waits, and so
    does the model ([Q09CR]).

    Results:
    - [hap_reqline_refines]: the model accepts exactly the lines of the
      grammar [HapRL] (empty lines, then method, SP/HTAB run, target,
      SP/HTAB run, version, CRLF or LF).
    - [hap_rl_rfc]: such a line is an RFC request line of the profile
      [hap_profile] as soon as its target is a [request_target] and its
      version is HTTP/1.0 or HTTP/1.1 (the request-level model insists on
      the latter).
    - [hap_target_bytes_needed]: the one way the line leaves RFC 9112 §3:
      target bytes outside [request_target]. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Exec Mono Complete.
Import ListNotations.

(** ** Byte classes, as [http_char_classes] (src/http.c) and libc test them *)

Definition rng (lo hi : nat) (b : byte) : bool := (lo <=? bnat b) && (bnat b <=? hi).

(** [HTTP_IS_TOKEN]: the table's [HTTP_FLG_TOK] entries. *)
Definition hap_tok (b : byte) : bool :=
  rng 33 33 b || rng 35 39 b || rng 42 43 b || rng 45 46 b || rng 48 57 b
  || rng 65 90 b || rng 94 122 b || rng 124 124 b || rng 126 126 b.
(** [HTTP_IS_VER_TOKEN] *)
Definition hap_ver (b : byte) : bool := rng 46 57 b || rng 65 90 b.
(** [HTTP_IS_SPHT], [HTTP_IS_CRLF], [HTTP_IS_LWS] *)
Definition hap_spht (b : byte) : bool := byte_eqb b SP || byte_eqb b HTAB.
Definition hap_crlf (b : byte) : bool := byte_eqb b CR || byte_eqb b LF.
Definition hap_lws (b : byte) : bool := hap_spht b || hap_crlf b.
(** [islower] in the C locale *)
Definition hap_lower (b : byte) : bool := rng 97 122 b.
(** [(unsigned char)( *ptr - 33) <= 93]: 33 to 126 *)
Definition hap_vis (b : byte) : bool := rng 33 126 b.

(** A method byte that survives [HTTP_HRD_REJ_LCASE_METHOD]. *)
Definition meth_ok (b : byte) : bool := hap_tok b && negb (hap_lower b).
(** A target byte that survives the strict branch: '#' and >= 0x80 fail. *)
Definition uri_ok (b : byte) : bool := hap_vis b && negb (byte_eqb b x23).

Lemma hap_tok_tchar b : hap_tok b = is_tchar b.
Proof. destruct b; reflexivity. Qed.

(** ** The model *)

Inductive qst :=
| QBefore                       (* H1_MSG_RQBEFORE *)
| QBeforeCR                     (* H1_MSG_RQBEFORE_CR *)
| QMeth (m : bytes)             (* H1_MSG_RQMETH, method reversed *)
| QMethSp (m : bytes)           (* H1_MSG_RQMETH_SP *)
| QUri (m u : bytes)            (* H1_MSG_RQURI *)
| QUriSp (m u : bytes)          (* H1_MSG_RQURI_SP *)
| QVer (m u v : bytes)          (* H1_MSG_RQVER *)
| QLineEnd (m u v : bytes)      (* H1_MSG_RQLINE_END after a CR *)
| Q09CR.                        (* HTTP/0.9 line, after its CR *)

Inductive qstep_res := QNext (st : qst) | QLine (m u v : bytes) | QInv.

(** HTTP/0.9: the line ends where a version was expected.  After LF the
    header block is complete and [h1_process_req_vsn] rejects; after CR
    the parser first waits for the LF ([http_msg_last_lf]). *)
Definition req09 (c : byte) : qstep_res := if byte_eqb c CR then QNext Q09CR else QInv.

Definition meth_step (m : bytes) (c : byte) : qstep_res :=
  if hap_tok c then (if hap_lower c then QInv else QNext (QMeth (c :: m)))
  else if hap_spht c then QNext (QMethSp m)
  else if hap_crlf c then req09 c
  else QInv.

Definition uri_step (m u : bytes) (c : byte) : qstep_res :=
  if hap_vis c then (if byte_eqb c x23 then QInv else QNext (QUri m (c :: u)))
  else if hap_spht c then QNext (QUriSp m u)
  else if 128 <=? bnat c then QInv
  else if hap_crlf c then req09 c
  else QInv.

Definition ver_step (m u v : bytes) (c : byte) : qstep_res :=
  if hap_ver c then QNext (QVer m u (c :: v))
  else if byte_eqb c CR then QNext (QLineEnd m u v)
  else if byte_eqb c LF then QLine m u v
  else QInv.

Definition qstep (st : qst) (c : byte) : qstep_res :=
  match st with
  | QBefore =>
      if hap_tok c then meth_step [] c
      else if byte_eqb c LF then QNext QBefore
      else if byte_eqb c CR then QNext QBeforeCR
      else QInv
  | QBeforeCR => if byte_eqb c LF then QNext QBefore else QInv
  | QMeth m => meth_step m c
  | QMethSp m =>
      if negb (hap_lws c) then uri_step m [] c
      else if hap_spht c then QNext (QMethSp m)
      else req09 c
  | QUri m u => uri_step m u c
  | QUriSp m u =>
      if negb (hap_lws c) then (if hap_ver c then QNext (QVer m u [c]) else QInv)
      else if hap_spht c then QNext (QUriSp m u)
      else req09 c
  | QVer m u v => ver_step m u v c
  | QLineEnd m u v => if byte_eqb c LF then QLine m u v else QInv
  | Q09CR => QInv
  end.

(** Method, target, version (raw bytes). *)
Definition hrl := (bytes * bytes * bytes)%type.

Inductive qres := QDone (rl : hrl) (rest : bytes) | QErr | QMore.

Fixpoint qrun (fuel : nat) (st : qst) (x : bytes) : qres :=
  match fuel with
  | 0 => QMore
  | S f =>
      match x with
      | [] => QMore
      | c :: x' =>
          match qstep st c with
          | QNext st' => qrun f st' x'
          | QLine m u v => QDone (rev m, rev u, rev v) x'
          | QInv => QErr
          end
      end
  end.

Definition hap_reqline (x : bytes) : qres := qrun (S (length x)) QBefore x.

(** ** The grammar *)

Definition all (P : byte -> bool) (u : bytes) : Prop := Forall (fun b => P b = true) u.
Definition ne_all (P : byte -> bool) (u : bytes) : Prop := u <> [] /\ all P u.

Definition eol_ok (e : bytes) : Prop := e = [CR; LF] \/ e = [LF].

(** Empty lines before the request line ([HTTP_IS_CRLF] runs where every
    CR is followed by LF). *)
Inductive Lead : bytes -> Prop :=
| Lead_nil : Lead []
| Lead_cons e l : eol_ok e -> Lead l -> Lead (e ++ l).

Definition HapRL (x : bytes) (rl : hrl) (x' : bytes) : Prop :=
  exists lead m w1 u w2 v eol,
    x = lead ++ m ++ w1 ++ u ++ w2 ++ v ++ eol ++ x' /\ Lead lead /\
    ne_all meth_ok m /\ ne_all hap_spht w1 /\ ne_all uri_ok u /\ ne_all hap_spht w2 /\
    ne_all hap_ver v /\ eol_ok eol /\ rl = (m, u, v).

(** ** Running the model *)

Definition cont (f : nat) (res : qstep_res) (y : bytes) (rl : hrl) (r : bytes) : Prop :=
  match res with
  | QNext st' => qrun f st' y = QDone rl r
  | QLine m u v => QDone (rev m, rev u, rev v) y = QDone rl r
  | QInv => False
  end.

Lemma qrun_cons f st c x :
  qrun (S f) st (c :: x) =
  match qstep st c with
  | QNext st' => qrun f st' x
  | QLine m u v => QDone (rev m, rev u, rev v) x
  | QInv => QErr
  end.
Proof. reflexivity. Qed.

Lemma qrun_next f st c x st' : qstep st c = QNext st' -> qrun (S f) st (c :: x) = qrun f st' x.
Proof. intros E. rewrite qrun_cons, E. reflexivity. Qed.

Lemma qrun_inv f st x rl r : qrun f st x = QDone rl r ->
  exists f0 c x', f = S f0 /\ x = c :: x' /\ cont f0 (qstep st c) x' rl r.
Proof.
  intros H. destruct f as [|f0]; [discriminate|]. destruct x as [|c x']; [discriminate|].
  exists f0, c, x'. split; [reflexivity|split; [reflexivity|]].
  rewrite qrun_cons in H. unfold cont. destruct (qstep st c); auto. discriminate.
Qed.

Lemma fold_cons_rev (u t : bytes) : fold_left (fun t b => b :: t) u t = rev u ++ t.
Proof. revert t. induction u as [|b u IH]; intros t; [reflexivity|]. simpl. rewrite IH, <- app_assoc. reflexivity. Qed.

Section Loop.
  Variables (A : Type) (S : A -> qst) (P : byte -> bool) (nx : A -> byte -> A) (E : A -> byte -> qstep_res).
  Hypothesis HS : forall a b, qstep (S a) b = if P b then QNext (S (nx a b)) else E a b.

  Lemma loop_fwd u : forall a y f, all P u -> length (u ++ y) < f ->
    exists f', length y < f' /\ qrun f (S a) (u ++ y) = qrun f' (S (fold_left nx u a)) y.
  Proof.
    induction u as [|b u IH]; intros a y f Hu Hl.
    - exists f. split; [exact Hl|reflexivity].
    - inversion Hu as [|? ? Hb Hu']; subst. destruct f as [|f]; [simpl in Hl; lia|].
      rewrite <- app_comm_cons, (qrun_next f (S a) b (u ++ y) (S (nx a b))) by (rewrite HS, Hb; reflexivity).
      exact (IH (nx a b) y f Hu' ltac:(simpl in Hl; lia)).
  Qed.

  Lemma loop_back x : forall a f rl r, qrun f (S a) x = QDone rl r ->
    exists u b y f', f' < f /\ x = u ++ b :: y /\ all P u /\ P b = false /\
      cont f' (E (fold_left nx u a) b) y rl r.
  Proof.
    induction x as [|c x IH]; intros a f rl r H.
    - apply qrun_inv in H as (f0 & c & x' & _ & Ex & _). discriminate.
    - apply qrun_inv in H as (f0 & c' & x' & -> & Ex & H). injection Ex as <- <-.
      unfold cont in H. rewrite HS in H. destruct (P c) eqn:Ep.
      + destruct (IH _ _ _ _ H) as (u & b & y & f' & Hf & -> & Hu & Hb & H').
        exists (c :: u), b, y, f'. split; [lia|split; [reflexivity|split; [constructor; assumption|split; assumption]]].
      + exists [], c, x, f0. split; [lia|split; [reflexivity|split; [constructor|split; [assumption|exact H]]]].
  Qed.
End Loop.

(** ** Step lemmas, decided over all bytes *)

Definition meth_exit (m : bytes) (c : byte) : qstep_res :=
  if hap_spht c then QNext (QMethSp m) else req09 c.
Lemma nf_meth m c : qstep (QMeth m) c = if meth_ok c then QNext (QMeth (c :: m)) else meth_exit m c.
Proof. destruct c; reflexivity. Qed.

Definition uri_exit (m u : bytes) (c : byte) : qstep_res :=
  if hap_spht c then QNext (QUriSp m u) else req09 c.
Lemma nf_uri m u c : qstep (QUri m u) c = if uri_ok c then QNext (QUri m (c :: u)) else uri_exit m u c.
Proof. destruct c; reflexivity. Qed.

Definition ver_exit (m u v : bytes) (c : byte) : qstep_res :=
  if byte_eqb c CR then QNext (QLineEnd m u v) else if byte_eqb c LF then QLine m u v else QInv.
Lemma nf_ver m u v c : qstep (QVer m u v) c = if hap_ver c then QNext (QVer m u (c :: v)) else ver_exit m u v c.
Proof. destruct c; reflexivity. Qed.

Definition msp_exit (m : bytes) (c : byte) : qstep_res :=
  if uri_ok c then QNext (QUri m [c]) else if hap_crlf c then req09 c else QInv.
Lemma nf_msp m c : qstep (QMethSp m) c = if hap_spht c then QNext (QMethSp m) else msp_exit m c.
Proof. destruct c; reflexivity. Qed.

Definition usp_exit (m u : bytes) (c : byte) : qstep_res :=
  if hap_ver c then QNext (QVer m u [c]) else if hap_crlf c then req09 c else QInv.
Lemma nf_usp m u c : qstep (QUriSp m u) c = if hap_spht c then QNext (QUriSp m u) else usp_exit m u c.
Proof. destruct c; reflexivity. Qed.

Lemma before_meth c : meth_ok c = true -> qstep QBefore c = QNext (QMeth [c]).
Proof. destruct c; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.

Lemma before_cases c : meth_ok c = false -> byte_eqb c LF = false -> byte_eqb c CR = false ->
  qstep QBefore c = QInv.
Proof. destruct c; vm_compute; intros H1 H2 H3; first [reflexivity | discriminate H1 | discriminate H2 | discriminate H3]. Qed.

Lemma before_lf : qstep QBefore LF = QNext QBefore. Proof. reflexivity. Qed.
Lemma before_cr : qstep QBefore CR = QNext QBeforeCR. Proof. reflexivity. Qed.

Lemma req09_not_line c rl r f y : ~ cont f (req09 c) y rl r.
Proof.
  unfold req09. destruct (byte_eqb c CR); simpl; [|tauto].
  destruct f; [discriminate|]. destruct y; discriminate.
Qed.

(** Byte-class facts. *)
Lemma meth_not_lws c : meth_ok c = true -> hap_spht c = false /\ hap_crlf c = false /\ byte_eqb c LF = false /\ byte_eqb c CR = false.
Proof. destruct c; vm_compute; intros H; first [discriminate H | repeat split]. Qed.
Lemma uri_not_lws c : uri_ok c = true -> hap_spht c = false /\ hap_crlf c = false.
Proof. destruct c; vm_compute; intros H; first [discriminate H | split; reflexivity]. Qed.
Lemma ver_not_lws c : hap_ver c = true -> hap_spht c = false /\ byte_eqb c CR = false /\ byte_eqb c LF = false.
Proof. destruct c; vm_compute; intros H; first [discriminate H | repeat split]. Qed.
Lemma ver_uri c : hap_ver c = true -> uri_ok c = true.
Proof. destruct c; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma spht_not_crlf c : hap_spht c = true -> hap_crlf c = false /\ byte_eqb c LF = false /\ byte_eqb c CR = false.
Proof. destruct c; vm_compute; intros H; first [discriminate H | repeat split]. Qed.
Lemma cr_lf_false : byte_eqb CR LF = false. Proof. reflexivity. Qed.

Lemma beq_true c d : byte_eqb c d = true -> c = d.
Proof. apply byte_eqb_eq. Qed.

(** ** Forwards: every [HapRL] line is accepted *)

Lemma lead_fwd lead : Lead lead -> forall y f, length (lead ++ y) < f ->
  exists f', length y < f' /\ qrun f QBefore (lead ++ y) = qrun f' QBefore y.
Proof.
  induction 1 as [|e l He Hl IH]; intros y f Hlen.
  - exists f. split; [exact Hlen|reflexivity].
  - rewrite <- app_assoc in *. destruct He as [-> | ->].
    + destruct f as [|[|f]]; simpl in Hlen; try lia.
      cbn [app]. rewrite (qrun_next _ _ _ _ _ before_cr). rewrite (qrun_next _ QBeforeCR LF _ QBefore eq_refl).
      apply IH. simpl in Hlen. lia.
    + destruct f as [|f]; simpl in Hlen; try lia.
      cbn [app]. rewrite (qrun_next _ _ _ _ _ before_lf). apply IH. simpl in Hlen. lia.
Qed.

Lemma all_app P u v : all P (u ++ v) <-> all P u /\ all P v.
Proof. unfold all. apply Forall_app. Qed.

Theorem hap_reqline_complete x rl x' : HapRL x rl x' -> forall f, length x < f -> qrun f QBefore x = QDone rl x'.
Proof.
  intros (lead & m & w1 & u & w2 & v & eol & -> & Hld & [Hm0 Hm] & [Hw10 Hw1] & [Hu0 Hu] & [Hw20 Hw2] & [Hv0 Hv] & He & ->) f Hf.
  destruct (lead_fwd lead Hld _ f Hf) as (f1 & Hf1 & ->).
  destruct m as [|c m]; [congruence|]. inversion Hm as [|? ? Hc Hm']; subst.
  destruct f1 as [|f1]; [simpl in Hf1; lia|]. cbn [app]. rewrite (qrun_next _ _ _ _ _ (before_meth c Hc)).
  match goal with |- qrun _ _ ?y = _ => assert (L1 : length y < f1) by (simpl in Hf1; lia) end.
  destruct (loop_fwd bytes QMeth meth_ok (fun a b => b :: a) meth_exit nf_meth m [c] _ f1 Hm' L1)
    as (f2 & Hf2 & ->). rewrite fold_cons_rev.
  destruct w1 as [|s w1]; [congruence|]. inversion Hw1 as [|? ? Hs Hw1']; subst.
  destruct f2 as [|f2]; [simpl in Hf2; lia|]. cbn [app].
  rewrite (qrun_next _ _ s _ (QMethSp (rev m ++ [c]))) by (rewrite nf_meth; unfold meth_exit;
    destruct (meth_ok s) eqn:E; [apply meth_not_lws in E; destruct E; congruence|rewrite Hs; reflexivity]).
  match goal with |- qrun _ _ ?y = _ => assert (L2 : length y < f2) by (simpl in Hf2; lia) end.
  destruct (loop_fwd unit (fun _ => QMethSp (rev m ++ [c])) hap_spht (fun a _ => a) (fun _ b => msp_exit (rev m ++ [c]) b)
              (fun _ b => nf_msp _ b) w1 tt _ f2 Hw1' L2) as (f3 & Hf3 & E3). rewrite E3. clear E3.
  destruct u as [|a u]; [congruence|]. inversion Hu as [|? ? Ha Hu']; subst.
  destruct f3 as [|f3]; [simpl in Hf3; lia|]. cbn [app].
  rewrite (qrun_next _ _ a _ (QUri (rev m ++ [c]) [a])) by (rewrite nf_msp; unfold msp_exit;
    destruct (uri_not_lws a Ha) as [E _]; rewrite E, Ha; reflexivity).
  match goal with |- qrun _ _ ?y = _ => assert (L3 : length y < f3) by (simpl in Hf3; lia) end.
  destruct (loop_fwd bytes (QUri (rev m ++ [c])) uri_ok (fun a b => b :: a) (uri_exit (rev m ++ [c])) (nf_uri _) u [a] _ f3 Hu'
              L3) as (f4 & Hf4 & ->). rewrite fold_cons_rev.
  destruct w2 as [|s2 w2]; [congruence|]. inversion Hw2 as [|? ? Hs2 Hw2']; subst.
  destruct f4 as [|f4]; [simpl in Hf4; lia|]. cbn [app].
  rewrite (qrun_next _ _ s2 _ (QUriSp (rev m ++ [c]) (rev u ++ [a]))) by (rewrite nf_uri; unfold uri_exit;
    destruct (uri_ok s2) eqn:E; [apply uri_not_lws in E; destruct E; congruence|rewrite Hs2; reflexivity]).
  match goal with |- qrun _ _ ?y = _ => assert (L4 : length y < f4) by (simpl in Hf4; lia) end.
  destruct (loop_fwd unit (fun _ => QUriSp (rev m ++ [c]) (rev u ++ [a])) hap_spht (fun a _ => a)
              (fun _ b => usp_exit (rev m ++ [c]) (rev u ++ [a]) b) (fun _ b => nf_usp _ _ b) w2 tt _ f4 Hw2'
              L4) as (f5 & Hf5 & E5). rewrite E5. clear E5.
  destruct v as [|d v]; [congruence|]. inversion Hv as [|? ? Hd Hv']; subst.
  destruct f5 as [|f5]; [simpl in Hf5; lia|]. cbn [app].
  rewrite (qrun_next _ _ d _ (QVer (rev m ++ [c]) (rev u ++ [a]) [d])) by (rewrite nf_usp; unfold usp_exit;
    destruct (ver_not_lws d Hd) as [E _]; rewrite E, Hd; reflexivity).
  match goal with |- qrun _ _ ?y = _ => assert (L5 : length y < f5) by (simpl in Hf5; lia) end.
  destruct (loop_fwd bytes (QVer (rev m ++ [c]) (rev u ++ [a])) hap_ver (fun a b => b :: a)
              (ver_exit (rev m ++ [c]) (rev u ++ [a])) (nf_ver _ _) v [d] _ f5 Hv' L5)
    as (f6 & Hf6 & ->). rewrite fold_cons_rev.
  replace (c :: m) with (rev (rev m ++ [c])) by (rewrite rev_app_distr, rev_involutive; reflexivity).
  replace (a :: u) with (rev (rev u ++ [a])) by (rewrite rev_app_distr, rev_involutive; reflexivity).
  replace (d :: v) with (rev (rev v ++ [d])) by (rewrite rev_app_distr, rev_involutive; reflexivity).
  destruct He as [-> | ->].
  - destruct f6 as [|[|f6]]; simpl in Hf6; try lia. cbn [app].
    rewrite (qrun_next _ _ CR _ (QLineEnd (rev m ++ [c]) (rev u ++ [a]) (rev v ++ [d]))) by reflexivity.
    reflexivity.
  - destruct f6 as [|f6]; simpl in Hf6; try lia. cbn [app]. reflexivity.
Qed.

(** ** Backwards: every accepted line is a [HapRL] line *)

Lemma rev_ne (u : bytes) b : rev u ++ [b] <> [].
Proof. destruct (rev u); discriminate. Qed.

Lemma all_rev P u : all P u -> all P (rev u).
Proof. unfold all. intros H. apply Forall_rev. exact H. Qed.

Lemma ver_back m u v x f rl r : qrun f (QVer m u v) x = QDone rl r ->
  exists v2 eol, x = v2 ++ eol ++ r /\ all hap_ver v2 /\ eol_ok eol /\ rl = (rev m, rev u, rev v ++ v2).
Proof.
  intros H. destruct (loop_back bytes (QVer m u) hap_ver (fun a b => b :: a) (ver_exit m u) (nf_ver m u) x v f rl r H)
    as (v2 & b & y & f' & _ & -> & Hv2 & Hb & Hc). rewrite fold_cons_rev in Hc.
  exists v2. unfold ver_exit in Hc.
  destruct (byte_eqb b CR) eqn:Ecr.
  - apply beq_true in Ecr. subst b. simpl in Hc.
    apply qrun_inv in Hc as (f0 & c & x' & _ & -> & Hc). simpl in Hc.
    destruct (byte_eqb c LF) eqn:El; [|contradiction]. apply beq_true in El. subst c.
    injection Hc as <- <-. exists [CR; LF]. split; [reflexivity|split; [exact Hv2|split; [left; reflexivity|]]].
    rewrite rev_app_distr, rev_involutive. reflexivity.
  - destruct (byte_eqb b LF) eqn:Elf; [|contradiction]. apply beq_true in Elf. subst b. simpl in Hc.
    injection Hc as <- <-. exists [LF]. split; [reflexivity|split; [exact Hv2|split; [right; reflexivity|]]].
    rewrite rev_app_distr, rev_involutive. reflexivity.
Qed.

Lemma usp_back m u x f rl r : qrun f (QUriSp m u) x = QDone rl r ->
  exists w2 v eol, x = w2 ++ v ++ eol ++ r /\ ne_all hap_spht (SP :: w2) /\ all hap_spht w2 /\ ne_all hap_ver v /\
    eol_ok eol /\ rl = (rev m, rev u, v).
Proof.
  intros H. destruct (loop_back unit (fun _ => QUriSp m u) hap_spht (fun a _ => a) (fun _ b => usp_exit m u b)
                        (fun _ b => nf_usp m u b) x tt f rl r H) as (w2 & b & y & f' & _ & -> & Hw & Hb & Hc).
  unfold usp_exit in Hc. destruct (hap_ver b) eqn:Ev.
  - simpl in Hc. destruct (ver_back _ _ _ _ _ _ _ Hc) as (v2 & eol & -> & Hv2 & He & ->).
    exists w2, (b :: v2), eol. split; [reflexivity|].
    split; [split; [discriminate|constructor; [reflexivity|exact Hw]]|split; [exact Hw|]].
    split; [split; [discriminate|constructor; assumption]|split; [exact He|reflexivity]].
  - destruct (hap_crlf b); [|contradiction]. exfalso. exact (req09_not_line _ _ _ _ _ Hc).
Qed.

Lemma uri_back m u x f rl r : qrun f (QUri m u) x = QDone rl r ->
  exists u2 w2 v eol, x = u2 ++ w2 ++ v ++ eol ++ r /\ all uri_ok u2 /\ ne_all hap_spht w2 /\ ne_all hap_ver v /\
    eol_ok eol /\ rl = (rev m, rev u ++ u2, v).
Proof.
  intros H. destruct (loop_back bytes (QUri m) uri_ok (fun a b => b :: a) (uri_exit m) (nf_uri m) x u f rl r H)
    as (u2 & b & y & f' & _ & -> & Hu & Hb & Hc). rewrite fold_cons_rev in Hc.
  unfold uri_exit in Hc. destruct (hap_spht b) eqn:Es.
  - simpl in Hc. destruct (usp_back _ _ _ _ _ _ Hc) as (w2 & v & eol & -> & _ & Hw2 & Hv & He & ->).
    exists u2, (b :: w2), v, eol. split; [reflexivity|split; [exact Hu|]].
    split; [split; [discriminate|constructor; assumption]|split; [exact Hv|split; [exact He|]]].
    rewrite rev_app_distr, rev_involutive. reflexivity.
  - exfalso. exact (req09_not_line _ _ _ _ _ Hc).
Qed.

Lemma msp_back m x f rl r : qrun f (QMethSp m) x = QDone rl r ->
  exists w1 u w2 v eol, x = w1 ++ u ++ w2 ++ v ++ eol ++ r /\ all hap_spht w1 /\ ne_all uri_ok u /\
    ne_all hap_spht w2 /\ ne_all hap_ver v /\ eol_ok eol /\ rl = (rev m, u, v).
Proof.
  intros H. destruct (loop_back unit (fun _ => QMethSp m) hap_spht (fun a _ => a) (fun _ b => msp_exit m b)
                        (fun _ b => nf_msp m b) x tt f rl r H) as (w1 & b & y & f' & _ & -> & Hw & Hb & Hc).
  unfold msp_exit in Hc. destruct (uri_ok b) eqn:Eu.
  - simpl in Hc. destruct (uri_back _ _ _ _ _ _ Hc) as (u2 & w2 & v & eol & -> & Hu2 & Hw2 & Hv & He & ->).
    exists w1, (b :: u2), w2, v, eol. split; [reflexivity|split; [exact Hw|]].
    split; [split; [discriminate|constructor; assumption]|split; [exact Hw2|split; [exact Hv|split; [exact He|reflexivity]]]].
  - destruct (hap_crlf b); [|contradiction]. exfalso. exact (req09_not_line _ _ _ _ _ Hc).
Qed.

Lemma meth_back m x f rl r : qrun f (QMeth m) x = QDone rl r ->
  exists m2 w1 u w2 v eol, x = m2 ++ w1 ++ u ++ w2 ++ v ++ eol ++ r /\ all meth_ok m2 /\ ne_all hap_spht w1 /\
    ne_all uri_ok u /\ ne_all hap_spht w2 /\ ne_all hap_ver v /\ eol_ok eol /\ rl = (rev m ++ m2, u, v).
Proof.
  intros H. destruct (loop_back bytes QMeth meth_ok (fun a b => b :: a) meth_exit nf_meth x m f rl r H)
    as (m2 & b & y & f' & _ & -> & Hm & Hb & Hc). rewrite fold_cons_rev in Hc.
  unfold meth_exit in Hc. destruct (hap_spht b) eqn:Es.
  - simpl in Hc. destruct (msp_back _ _ _ _ _ Hc) as (w1 & u & w2 & v & eol & -> & Hw1 & Hu & Hw2 & Hv & He & ->).
    exists m2, (b :: w1), u, w2, v, eol. split; [reflexivity|split; [exact Hm|]].
    split; [split; [discriminate|constructor; assumption]|].
    split; [exact Hu|split; [exact Hw2|split; [exact Hv|split; [exact He|]]]].
    rewrite rev_app_distr, rev_involutive. reflexivity.
  - exfalso. exact (req09_not_line _ _ _ _ _ Hc).
Qed.

Lemma before_back f : forall x rl r, qrun f QBefore x = QDone rl r -> HapRL x rl r.
Proof.
  induction f as [f IH] using lt_wf_ind.
  intros x rl r H. apply qrun_inv in H as (f0 & c & x' & -> & -> & Hc).
  destruct (meth_ok c) eqn:Em.
  - rewrite (before_meth c Em) in Hc. simpl in Hc.
    destruct (meth_back _ _ _ _ _ Hc) as (m2 & w1 & u & w2 & v & eol & -> & Hm2 & Hw1 & Hu & Hw2 & Hv & He & ->).
    exists [], (c :: m2), w1, u, w2, v, eol. split; [reflexivity|split; [constructor|]].
    split; [split; [discriminate|constructor; assumption]|]. tauto.
  - destruct (byte_eqb c LF) eqn:El.
    + apply beq_true in El. subst c. rewrite before_lf in Hc. simpl in Hc.
      destruct (IH f0 ltac:(lia) _ _ _ Hc) as (lead & m & w1 & u & w2 & v & eol & -> & Hld & Hrest).
      exists ([LF] ++ lead), m, w1, u, w2, v, eol. split; [reflexivity|split; [|exact Hrest]].
      constructor; [right; reflexivity|exact Hld].
    + destruct (byte_eqb c CR) eqn:Ec.
      * apply beq_true in Ec. subst c. rewrite before_cr in Hc. simpl in Hc.
        apply qrun_inv in Hc as (f1 & c2 & x2 & -> & -> & Hc). simpl in Hc.
        destruct (byte_eqb c2 LF) eqn:E2; [|contradiction]. apply beq_true in E2. subst c2. simpl in Hc.
        destruct (IH f1 ltac:(lia) _ _ _ Hc) as (lead & m & w1 & u & w2 & v & eol & -> & Hld & Hrest).
        exists ([CR; LF] ++ lead), m, w1, u, w2, v, eol. split; [reflexivity|split; [|exact Hrest]].
        constructor; [left; reflexivity|exact Hld].
      * rewrite (before_cases c Em El Ec) in Hc. contradiction.
Qed.

Theorem hap_reqline_refines x rl x' : hap_reqline x = QDone rl x' <-> HapRL x rl x'.
Proof.
  split.
  - apply (before_back (S (length x))).
  - intros H. apply (hap_reqline_complete x rl x' H). lia.
Qed.

(** ** HAProxy's RFC profile

    The RFC choices HAProxy 3.5.0 makes for a request on a connection
    that gets the "untrusted" hardening profile: a bind line with
    [http-hardening untrusted], or the default ("auto") for a client whose
    address is not local ([is_ip_untrusted], src/tools.c: anything but
    0/8, 10/8, 127/8, 169.254/16, 172.16/12, 192.168/16, ::, ::1,
    fc00::/7, fe80::/10, fec0::/10 and non-IP sockets).  A client on a
    private address gets [hap_profile_trusted] below instead.  Each
    choice is read off the C code: bare LF is a line end in the
    start line, the field section and the trailers; empty lines before
    the request line are skipped; the request line may use SP/HTAB runs;
    lines starting with whitespace, obs-fold ([HTTP_HRD_REJ_HDR_FOLD]),
    bare CR, NUL and other CTLs ([HTTP_HRD_REJ_CTL_IN_HDR]) are rejected;
    Transfer-Encoding with Content-Length ([HTTP_HRD_REJ_CL_TE]) and a
    repeated Content-Length ([HTTP_HRD_REJ_CL_DUP]) are rejected;
    Transfer-Encoding in HTTP/1.0 forces a close; any coding other than
    chunked is refused ([H1_MF_TE_OTHER], 422 in [h1_handle_headers]);
    userinfo in an absolute-form target is accepted (and
    stripped from the authority). *)
Definition hap_profile : Profile :=
  {| bare_lf_start := true; bare_lf_fields := true; bare_lf_trailer := true;
     skip_leading_empty := true; lenient_request_line := true; consume_ws_lines := false;
     unfold_obs_fold_fields := false; unfold_obs_fold_trailer := false;
     te_with_cl := false; cl_duplicates := false; te_in_http10 := true; other_codings := false;
     bare_cr_start := false; bare_cr_fields := false; bare_cr_trailer := false; bare_cr_chunk := false;
     nul_sp_fields := false; nul_sp_trailer := false; ctl_fields := false; ctl_trailer := false;
     userinfo_ok := true; chunked_params := false; ws_colon := false; comp_params := false |}.

(** The RFC choices on a connection that gets the "trusted" hardening
    profile ([HTTP_HRD_TRUSTED_DEFAULT] = no hardening rule): a bind line
    with [http-hardening trusted], or "auto" for a client on a loopback,
    RFC 1918, link-local or IPv6 unique-local address, or on a UNIX
    socket ([h1_init], src/mux_h1.c).  Without [HTTP_HRD_REJ_HDR_FOLD],
    [HTTP_HRD_REJ_CTL_IN_HDR], [HTTP_HRD_REJ_CL_TE] and
    [HTTP_HRD_REJ_CL_DUP], obs-fold is replaced by SP and other CTLs are
    kept, in fields and in trailers; Transfer-Encoding wins over
    Content-Length and the connection is closed after the response; a
    repeated Content-Length value is merged.  The other choices are those
    of [hap_profile].  The restrictions outside the profile record that
    the untrusted set adds (lowercase methods, Content-Length with leading
    zeros, names with '_' dropped) are lifted too.

    This record is read from the source and checked on the compiled
    binary (diff/hap_hardening.py: 18 requests on an "auto" bind reached
    from 127.0.0.1 and on explicit trusted/untrusted binds), but no
    function model is proved against it: [HapHeaders] and [HapReq]
    transcribe the untrusted rules only.  It is at least as permissive as
    [hap_profile] ([hap_profile_le_trusted]), so by [Mono] every request
    that [hap_profile] accepts is accepted here with the same framing. *)
Definition hap_profile_trusted : Profile :=
  {| bare_lf_start := true; bare_lf_fields := true; bare_lf_trailer := true;
     skip_leading_empty := true; lenient_request_line := true; consume_ws_lines := false;
     unfold_obs_fold_fields := true; unfold_obs_fold_trailer := true;
     te_with_cl := true; cl_duplicates := true; te_in_http10 := true; other_codings := false;
     bare_cr_start := false; bare_cr_fields := false; bare_cr_trailer := false; bare_cr_chunk := false;
     nul_sp_fields := false; nul_sp_trailer := false; ctl_fields := true; ctl_trailer := true;
     userinfo_ok := true; chunked_params := false; ws_colon := false; comp_params := false |}.

Lemma hap_profile_le_trusted : profile_le hap_profile hap_profile_trusted.
Proof. unfold profile_le; simpl; repeat split; auto. Qed.

(** ** The line in RFC terms *)

Definition http10 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x30].
Definition http11 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x31].

Definition nocrlf (b : byte) : bool := negb (hap_crlf b).

Lemma no_crlf_split c e y : all nocrlf c -> eol_ok e ->
  split_lf (c ++ e ++ y) = Some (c ++ (if bytes_eqb e [LF] then [] else [CR]), y).
Proof.
  intros Hc He. induction Hc as [|b c Hb _ IH].
  - destruct He as [-> | ->]; reflexivity.
  - simpl. replace (byte_eqb b LF) with false by (destruct b; vm_compute in Hb |- *; first [reflexivity | discriminate Hb]).
    rewrite IH. reflexivity.
Qed.

Lemma strip_cr_no c : all nocrlf c -> strip_cr c = None.
Proof.
  intros H. unfold strip_cr. destruct (rev c) as [|b r] eqn:E; [reflexivity|].
  assert (Hb : In b c) by (apply in_rev; rewrite E; left; reflexivity).
  unfold all in H. rewrite Forall_forall in H. specialize (H b Hb).
  replace (byte_eqb b CR) with false by (destruct b; vm_compute in H |- *; first [reflexivity | discriminate H]). reflexivity.
Qed.

Lemma map_sub_nocr c : all nocrlf c -> map (sub_byte CR SP) c = c.
Proof.
  induction 1 as [|b c Hb _ IH]; [reflexivity|]. simpl. rewrite IH. unfold sub_byte.
  replace (byte_eqb b CR) with false by (destruct b; vm_compute in Hb |- *; first [reflexivity | discriminate Hb]). reflexivity.
Qed.

Lemma strip_cr_app' c : strip_cr (c ++ [CR]) = Some c.
Proof.
  unfold strip_cr. rewrite rev_app_distr. cbn [rev app]. rewrite (proj2 (byte_eqb_eq CR CR) eq_refl), rev_involutive. reflexivity.
Qed.

(** A HAProxy line (no CR or LF inside) as [pline] reads it, in any
    profile: the same content, or a refusal of the bare LF. *)
Lemma pline_line p c e y : all nocrlf c -> eol_ok e ->
  pline p PStart (c ++ e ++ y) = LOk c y \/ pline p PStart (c ++ e ++ y) = LBad.
Proof.
  intros Hc He. unfold pline, line, next_line. simpl bare_lf. simpl bare_cr. rewrite (no_crlf_split c e y Hc He).
  destruct He as [-> | ->]; simpl.
  - rewrite strip_cr_app'. left. destruct (bare_cr_start p); [rewrite map_sub_nocr by exact Hc|]; reflexivity.
  - rewrite app_nil_r, strip_cr_no by exact Hc. destruct (bare_lf_start p); [left|right; reflexivity].
    destruct (bare_cr_start p); [rewrite map_sub_nocr by exact Hc|]; reflexivity.
Qed.

Lemma pline_line_lf p c e y : bare_lf_start p = true -> all nocrlf c -> eol_ok e ->
  pline p PStart (c ++ e ++ y) = LOk c y.
Proof.
  intros Hb Hc He. destruct (pline_line p c e y Hc He) as [E|E]; [exact E|].
  revert E. unfold pline, line, next_line. simpl bare_lf. simpl bare_cr. rewrite (no_crlf_split c e y Hc He).
  destruct He as [-> | ->]; simpl; [rewrite strip_cr_app'; destruct (bare_cr_start p); discriminate|].
  rewrite app_nil_r, strip_cr_no, Hb by exact Hc. destruct (bare_cr_start p); discriminate.
Qed.

Lemma eol_nocrlf : all nocrlf [].
Proof. constructor. Qed.

Lemma pline_eol p e y : eol_ok e -> pline p PStart (e ++ y) = LOk [] y \/ pline p PStart (e ++ y) = LBad.
Proof. intros He. exact (pline_line p [] e y eol_nocrlf He). Qed.

(** Byte facts. *)
Lemma meth_nocrlf b : meth_ok b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma spht_nocrlf b : hap_spht b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma uri_nocrlf b : uri_ok b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma ver_nocrlf b : hap_ver b = true -> nocrlf b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma meth_nlws b : meth_ok b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma uri_nlws b : uri_ok b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma ver_nlws b : hap_ver b = true -> not_lws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma spht_lws b : hap_spht b = true -> is_lenient_ws b = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma meth_tchar b : meth_ok b = true -> matchb tchar [b] = true.
Proof. destruct b; vm_compute; intros H; first [discriminate H | reflexivity]. Qed.
Lemma lws_not b : is_lenient_ws b = true -> not_lws b = false.
Proof. unfold not_lws. intros ->. reflexivity. Qed.
Lemma nlws_not b : not_lws b = true -> is_lenient_ws b = false.
Proof. unfold not_lws. destruct (is_lenient_ws b); [discriminate|reflexivity]. Qed.

Lemma all_impl (P Q : byte -> bool) u : (forall b, P b = true -> Q b = true) -> all P u -> all Q u.
Proof. intros H. unfold all. apply Forall_impl. exact H. Qed.

Lemma line_nocrlf m w1 u w2 v : all meth_ok m -> all hap_spht w1 -> all uri_ok u -> all hap_spht w2 -> all hap_ver v ->
  all nocrlf (m ++ w1 ++ u ++ w2 ++ v).
Proof.
  intros Hm Hw1 Hu Hw2 Hv. repeat (apply all_app; split);
    (eapply all_impl; [|eassumption]); auto using meth_nocrlf, spht_nocrlf, uri_nocrlf, ver_nocrlf.
Qed.

Lemma ne_cons P u : ne_all P u -> exists b u', u = b :: u' /\ P b = true /\ all P u'.
Proof. intros [Hn Ha]. destruct u as [|b u']; [congruence|]. inversion Ha; subst. eauto. Qed.

Lemma span_all P u : all P u -> span P u = (u, []).
Proof. induction 1 as [|b u Hb _ IH]; [reflexivity|]. simpl. rewrite Hb, IH. reflexivity. Qed.

(** [reqline_exec] on a HAProxy line: the words are the same; only the
    target and the version still have to pass the RFC grammar. *)
Lemma rl_exec m w1 u w2 v : ne_all meth_ok m -> ne_all hap_spht w1 -> ne_all uri_ok u -> ne_all hap_spht w2 ->
  ne_all hap_ver v ->
  reqline_exec lenient (m ++ w1 ++ u ++ w2 ++ v) =
  if matchb request_target u && matchb HTTP_version v then Some (m, u, version_of v) else None.
Proof.
  intros Hm Hw1 Hu Hw2 Hv. unfold reqline_exec.
  destruct (ne_cons _ _ Hm) as (bm & m' & Em & Hbm & _).
  destruct (ne_cons _ _ Hw1) as (b1 & w1' & Ew1 & Hb1 & _).
  destruct (ne_cons _ _ Hu) as (bu & u' & Eu & Hbu & _).
  destruct (ne_cons _ _ Hw2) as (b2 & w2' & Ew2 & Hb2 & _).
  destruct (ne_cons _ _ Hv) as (bv & v' & Ev & Hbv & _).
  rewrite (span_stop is_lenient_ws (m ++ w1 ++ u ++ w2 ++ v)) by (rewrite Em; simpl; apply nlws_not, meth_nlws, Hbm).
  rewrite (span_app not_lws m (w1 ++ u ++ w2 ++ v)) by
    ((eapply all_impl; [exact meth_nlws|exact (proj2 Hm)]) || (rewrite Ew1; simpl; apply lws_not, spht_lws, Hb1)).
  rewrite (span_app is_lenient_ws w1 (u ++ w2 ++ v)) by
    ((eapply all_impl; [exact spht_lws|exact (proj2 Hw1)]) || (rewrite Eu; simpl; apply nlws_not, uri_nlws, Hbu)).
  rewrite (span_app not_lws u (w2 ++ v)) by
    ((eapply all_impl; [exact uri_nlws|exact (proj2 Hu)]) || (rewrite Ew2; simpl; apply lws_not, spht_lws, Hb2)).
  rewrite (span_app is_lenient_ws w2 v) by
    ((eapply all_impl; [exact spht_lws|exact (proj2 Hw2)]) || (rewrite Ev; simpl; apply nlws_not, ver_nlws, Hbv)).
  rewrite (span_all not_lws v) by (eapply all_impl; [exact ver_nlws|exact (proj2 Hv)]).
  simpl.
  assert (Mm : matchb method_r m = true) by (apply matchb_spec, plus_of; [exact (proj1 Hm)|];
    eapply Forall_impl; [|exact (proj2 Hm)]; intros b Hb; apply meth_tchar, Hb).
  assert (M1 : matchb (RPlus lenient_ws) w1 = true) by (apply matchb_spec, plus_of; [exact (proj1 Hw1)|];
    eapply Forall_impl; [|exact (proj2 Hw1)]; intros b Hb; apply spht_lws, Hb).
  assert (M2 : matchb (RPlus lenient_ws) w2 = true) by (apply matchb_spec, plus_of; [exact (proj1 Hw2)|];
    eapply Forall_impl; [|exact (proj2 Hw2)]; intros b Hb; apply spht_lws, Hb).
  rewrite Mm, M1, M2. simpl.
  destruct (matchb request_target u), (matchb HTTP_version v); reflexivity.
Qed.

(** ** The line in RFC terms *)

(** A HAProxy line whose target and version pass the RFC grammar is the
    request line of any profile that skips empty lines, takes bare LF and
    reads the line on whitespace boundaries (as [hap_profile] does). *)
Theorem hap_rl_head p x m u v x1 fs x2 :
  bare_lf_start p = true -> skip_leading_empty p = true -> lenient_request_line p = true ->
  HapRL x (m, u, v) x1 -> matches request_target u -> matches HTTP_version v ->
  Fields p PFields None true x1 fs x2 -> Head p x (m, u, version_of v) fs x2.
Proof.
  intros Hb Hs Hl (lead & m0 & w1 & u0 & w2 & v0 & eol & -> & Hld & Hm & Hw1 & Hu & Hw2 & Hv & He & E) Ht Hver HF.
  injection E as E1 E2 E3. subst m0 u0 v0.
  induction Hld as [|e l Hel _ IH].
  - simpl. apply (H_start p _ (m ++ w1 ++ u ++ w2 ++ v) x1).
    + replace (m ++ w1 ++ u ++ w2 ++ v ++ eol ++ x1) with ((m ++ w1 ++ u ++ w2 ++ v) ++ eol ++ x1)
        by (rewrite <- !app_assoc; reflexivity).
      apply pline_line_lf; [exact Hb| |exact He].
      apply line_nocrlf; [exact (proj2 Hm)|exact (proj2 Hw1)|exact (proj2 Hu)|exact (proj2 Hw2)|exact (proj2 Hv)].
    + replace (m ++ w1 ++ u ++ w2 ++ v) with ([] ++ m ++ w1 ++ u ++ w2 ++ v ++ []) by (rewrite app_nil_r; reflexivity).
      apply RL_lenient; [exact Hl|constructor| | |constructor| | |exact Hver].
      * apply plus_of; [exact (proj1 Hw1)|]. eapply Forall_impl; [|exact (proj2 Hw1)]. intros b Hb'. apply spht_lws, Hb'.
      * apply plus_of; [exact (proj1 Hw2)|]. eapply Forall_impl; [|exact (proj2 Hw2)]. intros b Hb'. apply spht_lws, Hb'.
      * apply plus_of; [exact (proj1 Hm)|]. eapply Forall_impl; [|exact (proj2 Hm)]. intros b Hb'. apply meth_tchar, Hb'.
      * exact Ht.
    + exact HF.
  - rewrite <- app_assoc. apply (H_skip_empty p _ (l ++ m ++ w1 ++ u ++ w2 ++ v ++ eol ++ x1)); [exact Hs| |exact IH].
    exact (pline_line_lf p [] e _ Hb eol_nocrlf Hel).
Qed.

(** Conversely, whenever some profile's [Head] accepts an input that
    HAProxy reads as a request line, both read the same line: same
    method, target and version, and the field section starts at the same
    byte.  In particular the target and the version are RFC ones. *)
Theorem hap_rl_agree p x m u v x1 rl fs x2 :
  HapRL x (m, u, v) x1 -> Head p x rl fs x2 ->
  rl = (m, u, version_of v) /\ matches request_target u /\ matches HTTP_version v /\
  Fields p PFields None true x1 fs x2.
Proof.
  intros (lead & m0 & w1 & u0 & w2 & v0 & eol & -> & Hld & Hm & Hw1 & Hu & Hw2 & Hv & He & E).
  injection E as E1 E2 E3. subst m0 u0 v0.
  assert (Hc : all nocrlf (m ++ w1 ++ u ++ w2 ++ v)) by (apply line_nocrlf; [exact (proj2 Hm)|exact (proj2 Hw1)|exact (proj2 Hu)|exact (proj2 Hw2)|exact (proj2 Hv)]).
  assert (Hne : m ++ w1 ++ u ++ w2 ++ v <> []) by (destruct Hm as [Hm0 _]; destruct m; [congruence|discriminate]).
  revert rl fs x2. induction Hld as [|e l Hel _ IH]; intros rl fs x2 H; simpl in H.
  - assert (Ex : m ++ w1 ++ u ++ w2 ++ v ++ eol ++ x1 = (m ++ w1 ++ u ++ w2 ++ v) ++ eol ++ x1) by (rewrite <- !app_assoc; reflexivity).
    rewrite Ex in H.
    inversion H as [x0 x1' rl0 fs0 x0' _ E0 _ | x0 c x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + destruct (pline_line p _ eol x1 Hc He) as [E1|E1]; rewrite E1 in E0; [injection E0 as E0 _; congruence|discriminate].
    + destruct (pline_line p _ eol x1 Hc He) as [E1|E1]; rewrite E1 in E0; [|discriminate].
      injection E0 as <- <-.
      apply (ReqLine_mono p lenient (profile_le_lenient p)) in Hr.
      apply reqline_exec_complete in Hr. rewrite rl_exec in Hr by assumption.
      destruct (matchb request_target u) eqn:Mt; [|discriminate].
      destruct (matchb HTTP_version v) eqn:Mv; [|discriminate].
      injection Hr as <-. apply matchb_spec in Mt, Mv. tauto.
  - rewrite <- app_assoc in H.
    inversion H as [x0 x1' rl0 fs0 x0' _ E0 Hh | x0 c x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + match type of E0 with pline _ _ (e ++ ?y) = _ => destruct (pline_eol p e y Hel) as [E1|E1] end;
        rewrite E1 in E0; [|discriminate].
      injection E0 as <-. exact (IH _ _ _ Hh).
    + match type of E0 with pline _ _ (e ++ ?y) = _ => destruct (pline_eol p e y Hel) as [E1|E1] end;
        rewrite E1 in E0; [|discriminate].
      injection E0 as <- _. exfalso. exact (ReqLine_nonempty p _ _ Hr eq_refl).
Qed.

(** ** The deviation: target bytes outside [request_target]

    HAProxy checks only that each target byte is visible ASCII and not
    '#'.  Quotes, braces, '\', '^', '`', '|', '<', '>' and stray '%'
    pass; RFC 3986 allows none of them in a path.  The request-target
    form check that runs after the header block ([http_uri_parser_init])
    looks at the first byte only, so a path with a double quote in it
    goes through as an origin-form target. *)

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition w_quote_line : bytes := s2b "GET /a""b HTTP/1.1".

Theorem hap_target_bytes_needed :
  hap_reqline (w_quote_line ++ [CR; LF]) = QDone (s2b "GET", s2b "/a""b", s2b "HTTP/1.1") [] /\
  ~ matches request_target (s2b "/a""b") /\
  forall p rl, ~ ReqLine p w_quote_line rl.
Proof.
  split; [vm_compute; reflexivity|split].
  - intros H. apply matchb_spec in H. vm_compute in H. discriminate H.
  - intros p rl H. apply (ReqLine_mono p lenient (profile_le_lenient p)) in H.
    apply reqline_exec_complete in H. vm_compute in H. discriminate H.
Qed.
