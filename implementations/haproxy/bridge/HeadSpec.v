(** * What a finished header call reads, in the reference's own functions

    [HeadIs c st len l hs]: the octets [c] of one header section, read by
    the reference ([HapReqLine], [HapHeaders], [HapReq]), give the start
    line [l], the fields [hs], and a body that starts in state [st] with
    length [len].

    [HeadReads T]: a finished header call of the stages [T] reads the
    octets it consumed so.  Two limits: the section is at most
    [Int.max_signed] octets (the C code counts in [int]), and [HeadIs] is
    said for methods other than CONNECT only, because on CONNECT HAProxy
    may shorten the Host value ([h1/bridge/HeadCon.v]).  The start line is
    said for every method.

    [HeadFlags T] (IV314): what the flags word of a finished call says of
    the connection.  The bits H1_MF_VER_11, H1_MF_CONN_CLO and
    H1_MF_CONN_KAL are the version and the Connection fields as the
    reference read them.  It is a premise of its own: [HeadReads] does not
    speak of the flags, and what does not depend on the connection does not
    ask for it.  It is said of a call on a new request, which finds neither
    of the last two set.

    [h1/bridge/HeadMain.v] proves both for the label machine of
    [h1_headers_to_hdr_list]; [conformance/HapHF.v] uses them. *)
From Stdlib Require Import List Bool NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec HapReqLine HapHeaders HapReq.
From HapFV Require HapOct HapState.
Import HapOct HapState ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition m_connect : bytes := s2b "CONNECT".

(** The body that the flags announce. *)
Definition body_is (s : ix) (st : hmst) (len : N) : Prop :=
  if ix_te s then ix_clen s = None /\ ix_chnk s = true /\ st = MSize
  else match ix_clen s with Some n => st = MData /\ len = n | None => st = MDone end.

Definition HeadIs (c : bytes) (st : hmst) (len : N) (l : hline) (hs : list hfield) : Prop :=
  exists x1 s fs addh, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1 /\ hap_headers false ix0 x1 = HDone s fs [] /\
    uri_check (find_meth (hl_m l)) (hl_u l) (ix_host s) = Some addh /\ hs = fs ++ addh /\
    vsn_ok (hl_v l) = true /\ mux_ok (find_meth (hl_m l)) (hl_v l) s hs = true /\ body_is s st len.

Definition HeadReads (T : hstages) : Prop := forall c a st fl len l hs, st_head T (c ++ a) (HrDone (length c) st fl len l hs) ->
  (Z.of_nat (length c) <= 2147483647)%Z ->
  (exists x1, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1) /\ (hl_m l <> m_connect -> HeadIs c st len l hs).

(** The bits 4, 5 and 6 (include/haproxy/h1.h 87 to 89).  A
    Transfer-Encoding in HTTP/1.0 closes as well (src/h1.c 1393). *)
Definition FlagsAre (v : bytes) (s : ix) (fl : N) : Prop :=
  N.testbit fl 4 = ver11 v /\ N.testbit fl 5 = ix_clo s || ix_te s && negb (ver11 v) /\ N.testbit fl 6 = ix_kal s.
Definition HeadFlags (T : hstages) : Prop := forall c a st fl len l hs, st_head T (c ++ a) (HrDone (length c) st fl len l hs) ->
  (Z.of_nat (length c) <= 2147483647)%Z -> hl_m l <> m_connect ->
  exists x1 s fs, hap_reqline c = QDone (hl_m l, hl_u l, hl_v l) x1 /\ hap_headers false ix0 x1 = HDone s fs [] /\ FlagsAre (hl_v l) s fl.
