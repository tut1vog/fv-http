(** * SD-II-U-III: mechanism models for the Kettle units (L3)

    The level-3 correspondence of the U-III review: a mechanism the
    sources describe, completed in an abstract execution, and decided on
    the frozen HCC-X v0.1.  The completion is made of HF's own protocol
    semantics wherever HF has it, so that the added conditions are
    behaviours of components, never the inconsistency itself:

    - the client's request is an [H2Msg.h2req] record; a front end that
      lets a field name the source names through is the premise that it
      skips RFC 9113 §8.2.1's name check (HF's [H2Msg.accept] refuses such
      names at every level, so the record is given, not accepted);
    - the proxy writes it with HF's downgrade ([H2Trans.serialize
      t_base]);
    - the back end reads the bytes with an HF reader profile ([Spec.Profile]),
      one RFC 9112 choice changed where the source names one, or, where
      the source names a behaviour HF does not have, a reading rule stated
      on bytes ([junk_tolerant]);
    - the two-hop observation is [XTwoHF.dtwo]: hop A the stream, hop B
      the proxy's bytes as the strict grammar delimits them (its write
      record) and as the back end read them (the origin's read record).

    Each unit has the verdict theorem, its premises as definitions that
    do not mention HCC-X, a computed fact that shows the mechanism is the
    one the source describes, and a control that changes only the
    premise.  The frozen candidate does not change. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require HFUri.
From FvHttp Require Import Bytes Spec Stream Downgrade H2Msg H2Trans XOneView XOneH1B XOneH1Ex XOne XOneDec XTwo XTwoHF.
From FvHttp Require RCore5 UHist1F UHist2 XOneH2 XH2 XRun HFH2Examples HFH2Frames HFH2State HFH2AuditSession.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

Local Notation s2b := HFUri.B.

(** A request on stream 1 with the given method, path and regular fields. *)
Definition mk (m p : bytes) (fs : list field) : H2Msg.h2req := H2Msg.mkH2Req m (s2b "https") (Some (s2b "a")) p fs [] [].
Definition pseudo4 (m p : bytes) : list field :=
  [(pname PkMethod, m); (pname PkScheme, s2b "https"); (pname PkPath, p); (pname PkAuthority, s2b "a")].
Definition va (m p : bytes) (fs : list field) : view1 := rqview (pseudo4 m p ++ fs) [] [].
Definition run (b : bytes -> list request) (m p : bytes) (fs : list field) : two (@obs view1) hobs :=
  dtwo 1 (va m p fs) (fst (stream strict (serialize t_base (mk m p fs)))) (b (serialize t_base (mk m p fs))).
Definition rd (b : Profile) (x : bytes) : list request := fst (stream b x).

(** ** PH-30 (F-045): a field name starting with a space, a back end that unfolds

    Premises: the front end lets an HTTP/2 field name begin with a space
    (F-045's "lets you send header names starting with a space"); the
    back end replaces an obs-fold by a space (RFC 9112 §5.2's other
    choice; F-045's "supports line-folding").  On HTTP/1.1 the field is
    written as a continuation line of the field before it. *)
Definition b_fold : Profile :=
  mkProfile false false false false false false true false false false false false
            false false false false false false false false false false false false.
Definition fs30 : list field := [(s2b "foo", s2b "bar"); (s2b " x-internal", s2b "evil")].
Definition va30 := Eval vm_compute in va (s2b "GET") (s2b "/") fs30.
Definition wr30 := Eval vm_compute in rd strict (serialize t_base (mk (s2b "GET") (s2b "/") fs30)).
Definition rd30 := Eval vm_compute in rd b_fold (serialize t_base (mk (s2b "GET") (s2b "/") fs30)).
Definition t30 := dtwo 1 va30 wr30 rd30.
Lemma t30_run : t30 = run (rd b_fold) (s2b "GET") (s2b "/") fs30.
Proof. vm_compute. reflexivity. Qed.

(** The mechanism as the source describes it: the back end read one
    request whose field [foo] absorbed the injected name and value, and
    no field [x-internal]; the strict grammar refuses the bytes. *)
Lemma m30_tamper : map req_fields (rd b_fold (serialize t_base (mk (s2b "GET") (s2b "/") fs30))) =
    [[(s2b "host", s2b "a"); (s2b "foo", s2b "bar x-internal: evil"); (s2b "content-length", s2b "0")]] /\
  rd strict (serialize t_base (mk (s2b "GET") (s2b "/") fs30)) = [].
Proof. split; vm_compute; reflexivity. Qed.

Theorem m30 : TViol J21 t30 /\ ~ pconf x1p (ta t30) /\ pconf h1p (tb t30) /\ Dangling J21 t30.
Proof.
  assert (C : pconf h1p (tb t30)).
  { split.
    - left. left. right. right. right. right. split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|split; [reflexivity|]].
      intros y Y. destruct Y.
    - intros k (pre & z & prew & y & E & _). destruct pre as [|a pre]; discriminate E. }
  assert (D : Dangling J21 t30).
  { exists 1, 0. split; [left; reflexivity|left; split; [reflexivity|intros []]]. }
  split; [split; [twf|left; right; exact C]|split; [cbn; x1noconf|split; assumption]].
Qed.

(** Control: the same field without the leading space; both readers read
    the same single request, the field kept. *)
Lemma c30 : let fs := [(s2b "foo", s2b "bar"); (s2b "x-internal", s2b "evil")] in
  rd b_fold (serialize t_base (mk (s2b "GET") (s2b "/") fs)) = rd strict (serialize t_base (mk (s2b "GET") (s2b "/") fs)) /\
  length (rd strict (serialize t_base (mk (s2b "GET") (s2b "/") fs))) = 1.
Proof. split; vm_compute; reflexivity. Qed.

(** ** PH-28 (F-041, F-042): a field name containing a colon

    Premise: the front end lets an HTTP/2 field name contain a colon
    (F-041).  On HTTP/1.1 the line [name: value] is split at the first
    colon (RFC 9112 §5.1), so the field the client sent under the name
    [x-host: evil] arrives as the field [x-host] with the value
    [evil: 443]: the end-to-end field of the client's view is gone, a
    conversion conflict ([XTwo.ConvQ]), with both hops free of conflict.
    The Host-forming case of F-041 ([host: evil]) gives a second Host
    line, which every HF reader refuses (RFC 9112 §3.2: exactly one Host),
    strict and lenient alike ([m28_host_refused]): with HF's readers the
    Host case gives no desync, as F-042 says it rarely does. *)
Definition fs28 : list field := [(s2b "x-host: evil", s2b "443")].
Definition va28 := Eval vm_compute in va (s2b "GET") (s2b "/") fs28.
Definition wr28 := Eval vm_compute in rd strict (serialize t_base (mk (s2b "GET") (s2b "/") fs28)).
Definition t28 := dtwo 1 va28 wr28 wr28.
Lemma t28_run : t28 = run (rd strict) (s2b "GET") (s2b "/") fs28.
Proof. vm_compute. reflexivity. Qed.

Lemma m28_split : map req_fields (rd strict (serialize t_base (mk (s2b "GET") (s2b "/") fs28))) =
  [[(s2b "host", s2b "a"); (s2b "x-host", s2b "evil: 443"); (s2b "content-length", s2b "0")]].
Proof. vm_compute. reflexivity. Qed.

Lemma m28_host_refused : let x := serialize t_base (mk (s2b "GET") (s2b "/") [(s2b "host: evil", s2b "443")]) in
  rd strict x = [] /\ rd lenient x = [].
Proof. split; vm_compute; reflexivity. Qed.

Theorem m28 : TViol J21 t28 /\ ~ pconf x1p (ta t28) /\ ~ pconf h1p (tb t28) /\ ConvQ J21 t28.
Proof.
  assert (W : TWF J21 t28) by twf.
  assert (Q : ConvQ J21 t28).
  { exists 1, 0. eexists. eexists.
    split; [left; reflexivity|split; [left; reflexivity|split; [reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|]]]]].
    split; intros (a & b & A & B & F); injection A as <-; vm_compute in B; injection B as <-;
      destruct F as (_ & _ & _ & F & _); specialize (F _ _ eq_refl eq_refl (s2b "x-host: evil") eq_refl); vm_compute in F; discriminate F. }
  split; [split; [exact W|right; left; exact Q]|split; [cbn; x1noconf|split; [cbn; hnoconf|exact Q]]].
Qed.

(** ** PH-29 (F-043): whitespace in :method, a back end that tolerates trailing junk

    Premises: the front end lets :method contain spaces (F-043, Apache
    mod_proxy); the back end tolerates trailing junk on the request line
    (F-043's condition), stated on bytes: everything on the request line
    after its third space-separated word is dropped, and the rest is read
    by the strict grammar ([junk_tolerant]).  The method [GET /admin
    HTTP/1.1] with :path [/public] is written as the request line [GET
    /admin HTTP/1.1 /public HTTP/1.1]: the strict grammar refuses it, the
    tolerant back end reads a request for [/admin], where the stream asked
    for [/public]. *)
Fixpoint cut_line (b : bytes) : bytes * bytes :=
  match b with
  | c :: ((d :: _) as r) => if Byte.eqb c CR && Byte.eqb d LF then ([], b) else let '(l, t) := cut_line r in (c :: l, t)
  | _ => (b, [])
  end.
Fixpoint join_sp (ws : list bytes) : bytes :=
  match ws with [] => [] | [w] => w | w :: r => w ++ SP :: join_sp r end.
Definition junk_tolerant (x : bytes) : bytes := let '(l, t) := cut_line x in join_sp (firstn 3 (split_on SP l)) ++ t.
Definition b_junk (x : bytes) : list request := rd strict (junk_tolerant x).

Definition m29 : bytes := s2b "GET /admin HTTP/1.1".
Definition va29 := Eval vm_compute in va m29 (s2b "/public") [].
Definition wr29 := Eval vm_compute in rd strict (serialize t_base (mk m29 (s2b "/public") [])).
Definition rd29 := Eval vm_compute in b_junk (serialize t_base (mk m29 (s2b "/public") [])).
Definition t29 := dtwo 1 va29 wr29 rd29.
Lemma t29_run : t29 = run b_junk m29 (s2b "/public") [].
Proof. vm_compute. reflexivity. Qed.

Lemma m29_target : let x := serialize t_base (mk m29 (s2b "/public") []) in
  map (fun r => (req_method r, req_target r)) (b_junk x) = [(s2b "GET", s2b "/admin")] /\ rd strict x = [] /\
  vt (va m29 (s2b "/public") []) <> None.
Proof. split; [|split]; vm_compute; [reflexivity|reflexivity|discriminate]. Qed.

Theorem m29_viol : TViol J21 t29 /\ ~ pconf x1p (ta t29) /\ pconf h1p (tb t29) /\ Dangling J21 t29.
Proof.
  assert (C : pconf h1p (tb t29)).
  { split.
    - left. left. right. right. right. right. split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|split; [reflexivity|]].
      intros y Y. destruct Y.
    - intros k (pre & z & prew & y & E & _). destruct pre as [|a pre]; discriminate E. }
  assert (D : Dangling J21 t29).
  { exists 1, 0. split; [left; reflexivity|left; split; [reflexivity|intros []]]. }
  split; [split; [twf|left; right; exact C]|split; [cbn; x1noconf|split; assumption]].
Qed.

(** Control: a method without spaces; the tolerant back end reads what the
    strict grammar reads. *)
Lemma c29 : let x := serialize t_base (mk (s2b "GET") (s2b "/public") []) in b_junk x = rd strict x /\ length (rd strict x) = 1.
Proof. split; vm_compute; reflexivity. Qed.

(** ** PH-21 (F-062, F-063): a back end that ignores Content-Length

    Premise: the back end ignores the Content-Length of the request (F-062,
    amazon.com on /b/), stated on bytes: its first [content-length] line is
    dropped before the strict grammar reads ([b_nocl]).  The stream's
    request is a POST to /b/ whose content is a request; the proxy writes
    it with its Content-Length.  The back end reads the POST without
    content, then the content as a request of its own: the content of the
    first request taken as another request, the content attribution F248
    asks for.  On hop B the origin's second take begins strictly inside the
    proxy's one request ([UHist1F.starts_inside_x]). *)
Fixpoint prefixb (p x : bytes) : bool :=
  match p, x with [], _ => true | a :: p', b :: x' => Byte.eqb a b && prefixb p' x' | _, [] => false end.
Fixpoint skip_line (x : bytes) : bytes :=
  match x with c :: ((d :: _) as r) => if Byte.eqb c CR && Byte.eqb d LF then x else skip_line r | _ => [] end.
Definition pre_cl : bytes := CR :: LF :: s2b "content-length:".
Fixpoint drop_cl (x : bytes) : bytes :=
  match x with [] => [] | c :: r => if prefixb pre_cl x then skip_line (skipn 2 x) else c :: drop_cl r end.
Definition b_nocl (x : bytes) : list request := rd strict (drop_cl x).

Definition body21 : bytes := s2b "GET /x HTTP/1.1" ++ CR :: LF :: s2b "host: a" ++ CR :: LF :: CR :: LF :: [].
Definition q21 : H2Msg.h2req := H2Msg.mkH2Req (s2b "POST") (s2b "https") (Some (s2b "a")) (s2b "/b/") [] body21 [].
Definition va21 := Eval vm_compute in rqview (pseudo4 (s2b "POST") (s2b "/b/")) body21 [].
Definition wr21 := Eval vm_compute in rd strict (serialize t_base q21).
Definition rd21 := Eval vm_compute in b_nocl (serialize t_base q21).
Definition t21 := dtwo 1 va21 wr21 rd21.

Lemma m21_reads : map (fun r => (req_method r, req_target r, req_body r)) (b_nocl (serialize t_base q21)) =
    [(s2b "POST", s2b "/b/", []); (s2b "GET", s2b "/x", [])] /\
  map (fun r => (req_method r, req_target r, req_body r)) (rd strict (serialize t_base q21)) = [(s2b "POST", s2b "/b/", body21)].
Proof. split; vm_compute; reflexivity. Qed.

Theorem m21 : TViol J21 t21 /\ HViol (tb t21).
Proof.
  assert (W : HWF (tb t21)) by (split; [apply wfb_ok; vm_compute; reflexivity|split; excl]).
  assert (V : HViol (tb t21)).
  { apply (UHist1F.starts_inside_x _ W). split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|].
    left. eexists. split; [vm_compute; right; left; reflexivity|vm_compute; lia]. }
  split; [split; [twf|left; right; exact (proj2 V)]|exact V].
Qed.

(** Control: a back end that honours Content-Length reads the one request
    the proxy wrote. *)
Lemma c21 : length (rd strict (serialize t_base q21)) = 1.
Proof. vm_compute. reflexivity. Qed.

(** ** PH-25 (F-037) and PH-26 (F-038): which field names the target

    Premises: the server's target selection rule, stated on the request's
    field section and independent of HCC-X.  F-037: implementations differ
    in which of several :path fields they process; [first_wins] is HF's
    (and the client's view, [XOneView.target_of]), [last_wins] takes the
    last.  F-038: :authority and Host may both be present; RFC 9113
    §8.3.1 takes :authority ([XOneView.target_of]); [host_wins] lets a
    Host field override it.  The server's read record is the delivered
    request with the target its rule selects; the client's records are
    HF's.  Same rule, same target: safe; different rules on a request
    where the two fields differ: a changed request, a violation.  Neither
    source says which component took which field, so the rule is the
    supplied condition of the L3 model. *)
Definition first_wins (fs : list field) : option RCore5.tview := target_of fs.
Definition last_wins (fs : list field) : option RCore5.tview := target_of (rev fs).
Definition host_wins (fs : list field) : option RCore5.tview :=
  match XRun.lookup (s2b "host") fs with
  | Some h => target_of (map (fun f => if Bytes.bytes_eqb (fst f) (pname PkAuthority) then (pname PkAuthority, h) else f) fs)
  | None => target_of fs
  end.

Definition retarget (t : option RCore5.tview) (x : @rrec view1) : @rrec view1 :=
  Rd (rp x) (rk x) (rs x) (V1 (vrole (rv x)) (vm (rv x)) t (vf (rv x)) (vc (rv x)) (vtr (rv x))).
Definition srv_rule (rule : list field -> option RCore5.tview) (fs : list field) os : XOneH2.srv :=
  XOneH2.Srv (map (retarget (rule fs)) (delivered (XOneH2.creq os [1]))) (XOneH2.rw os [1]) (XOneH2.ccq os [1]) (XOneH2.ccr os [1]) true true External.
Definition o_rule rule fs os := XOneH2.h2obs XOneH2.aid os [1] (srv_rule rule fs os).

Theorem m25_same : XOneH2.X1Safe (o_rule first_wins UHist2.get_pp UHist2.pp).
Proof. apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity. Qed.

Theorem m25_diff : XOneH2.X1Viol (o_rule last_wins UHist2.get_pp UHist2.pp).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|]. left. right. left.
  set (y := nth 0 (XOneH2.creq UHist2.pp [1]) (Wr (0, 0) None (V1 QReq None None None None None))).
  exists (retarget (last_wins UHist2.get_pp) (Rd 0 (wk y) (Some (wi y)) (wv y))), y.
  split; [vm_compute; auto|split; [vm_compute; auto|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
  intros (_ & _ & T & _). vm_compute in T. specialize (T _ _ eq_refl eq_refl _ _ eq_refl eq_refl). discriminate T.
Qed.

(** PH-26: :authority [a] with Host [b]. *)
Definition get26 : list field := HFH2Examples.get ++ [(s2b "host", s2b "b")].
Definition os26 : list HFH2AuditSession.observation :=
  [HFH2AuditSession.Frame HFH2State.Local 1 (HFH2Frames.Fields (HFH2Frames.Headers true) get26); XH2.h 1; XH2.d 1 (s2b "hi")].

Theorem m26_diff : XOneH2.X1Viol (o_rule host_wins get26 os26).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|]. left. right. left.
  set (y := nth 0 (XOneH2.creq os26 [1]) (Wr (0, 0) None (V1 QReq None None None None None))).
  exists (retarget (host_wins get26) (Rd 0 (wk y) (Some (wi y)) (wv y))), y.
  split; [vm_compute; auto|split; [vm_compute; auto|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
  intros (_ & _ & T & _). vm_compute in T. specialize (T _ _ eq_refl eq_refl _ _ eq_refl eq_refl). discriminate T.
Qed.

(** Controls: the same Host value under [host_wins], and the RFC rule on
    differing values: both safe. *)
Theorem m26_same : XOneH2.X1Safe (o_rule host_wins UHist2.get2 UHist2.dual) /\ XOneH2.X1Safe (o_rule first_wins get26 os26).
Proof. split; apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity. Qed.

(** ** PH-02 (F-005, F-008; L2: F-160, F-162, F-163): TE.CL

    Premises: the front end processes a request with both Transfer-Encoding
    and Content-Length by Transfer-Encoding alone (RFC 9112 §6.3's choice;
    F-160: Tomcat, HAProxy and Akamai use Transfer-Encoding) and forwards
    the bytes; the back end uses Content-Length and ignores
    Transfer-Encoding (F-008: the back end does not support chunked;
    F-160, F-162, F-163: Cloudflare, CloudFront and, in another case,
    Akamai use Content-Length), stated on bytes: its first
    [transfer-encoding] line is dropped before the strict grammar reads
    ([b_cl]).  Hop B: the front end wrote the one request its own reading
    delimits; the back end read a shorter request, then the chunk's data
    as a request of its own, starting strictly inside the written one. *)
Definition b_te : Profile :=
  mkProfile false false false false false false false false true false false false
            false false false false false false false false false false false false.
Definition pre_te : bytes := CR :: LF :: s2b "transfer-encoding:".
Fixpoint drop_te (x : bytes) : bytes :=
  match x with [] => [] | c :: r => if prefixb pre_te x then skip_line (skipn 2 x) else c :: drop_te r end.
Definition b_cl (x : bytes) : list request := rd strict (drop_te x).

Definition crlf : bytes := CR :: LF :: [].
Definition smug : bytes := s2b "GET /x HTTP/1.1" ++ crlf ++ s2b "host: a" ++ crlf ++ crlf.
Definition x02 : bytes :=
  s2b "POST / HTTP/1.1" ++ crlf ++ s2b "host: a" ++ crlf ++ s2b "content-length: 4" ++ crlf ++
  s2b "transfer-encoding: chunked" ++ crlf ++ crlf ++ s2b "1c" ++ crlf ++ smug ++ crlf ++ s2b "0" ++ crlf ++ crlf.
Definition wr02 := Eval vm_compute in rd b_te x02.
Definition rd02 := Eval vm_compute in b_cl x02.
Definition o02 : hobs := bhop wr02 rd02.

Lemma m02_reads : map (fun r => (req_method r, req_target r, req_body r)) wr02 = [(s2b "POST", s2b "/", smug)] /\
  map (fun r => (req_method r, req_target r, req_body r)) rd02 = [(s2b "POST", s2b "/", s2b "1c" ++ crlf); (s2b "GET", s2b "/x", [])] /\
  wr02 = rd b_te x02 /\ rd02 = b_cl x02.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem m02 : HViol o02.
Proof.
  assert (W : HWF o02) by (split; [apply wfb_ok; vm_compute; reflexivity|split; excl]).
  apply (UHist1F.starts_inside_x _ W). split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|].
  left. eexists. split; [vm_compute; right; left; reflexivity|vm_compute; lia].
Qed.

(** Control: a back end that also processes Transfer-Encoding reads the
    request the front end wrote. *)
Lemma c02 : rd b_te x02 = wr02.
Proof. vm_compute. reflexivity. Qed.

(** ** F251: the Host case of PH-28, with the stop states

    The full result of the stream, not only the requests it accepted:
    both the strict and the lenient reader stop with a rejection (400),
    neither waits for more input.  This is what HF computes; RFC 9112
    §3.2 asks for the 400; no HCC-X verdict on the Host case is claimed. *)
Lemma m28_host_stop : let x := serialize t_base (mk (s2b "GET") (s2b "/") [(s2b "host: evil", s2b "443")]) in
  stream strict x = ([], SReject 400) /\ stream lenient x = ([], SReject 400).
Proof. split; vm_compute; reflexivity. Qed.

(** ** F254: PH-30 and PH-29 without the strict write record

    In [m30] and [m29_viol] hop B's write record is what the strict
    grammar delimits in the proxy's bytes; it rejects them (400), so the
    record is empty and marked complete, the origin's take has no written
    message (the hop conflict), and the forwarded stream has no request on
    B ([Dangling]).  The verdicts therefore rest partly on how the
    observation records a write the strict grammar cannot parse.  The
    comparison below does not use that record: the message the proxy
    meant to write and the message the origin read disagree, on a field
    for PH-30 and on the target for PH-29. *)
Lemma m30_strict_stop : snd (stream strict (serialize t_base (mk (s2b "GET") (s2b "/") fs30))) = SReject 400.
Proof. vm_compute. reflexivity. Qed.
Lemma m29_strict_stop : snd (stream strict (serialize t_base (mk m29 (s2b "/public") []))) = SReject 400.
Proof. vm_compute. reflexivity. Qed.

Definition dreq : request := mkRequest [] [] (0, 0) [] [] [].
(** The request the proxy meant (PH-30): the stream's fields as written. *)
Definition req30 : request :=
  mkRequest (s2b "GET") (s2b "/") (1, 1) [(s2b "host", s2b "a"); (s2b "foo", s2b "bar"); (s2b " x-internal", s2b "evil"); (s2b "content-length", s2b "0")] [] [].

Lemma m30_intent : ~ hok (reqv req30) (reqv (nth 0 rd30 dreq)).
Proof.
  intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (s2b "foo")). vm_compute in F. discriminate F.
Qed.

(** PH-29: the stream's target and the origin's target are both
    determined and different. *)
Lemma m29_intent : exists a b, option_map RCore5.tid (vt va29) = Some (Some a) /\
  option_map RCore5.tid (h1t (reqv (nth 0 rd29 dreq))) = Some (Some b) /\ a <> b.
Proof. do 2 eexists. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|discriminate]]. Qed.
