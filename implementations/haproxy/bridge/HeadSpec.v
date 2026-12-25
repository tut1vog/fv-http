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

    [h1/bridge/HeadMain.v] proves [HeadReads] for the label machine of
    [h1_headers_to_hdr_list]; [conformance/HapHF.v] uses it. *)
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
