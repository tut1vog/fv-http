(** * On CONNECT the section does not read as the reference says

    [h1_validate_connect_authority] ([UriM.vconn_m]) shortens the Host
    value when its port is the default one: a request for "a:443" with
    "Host: a:443" leaves "Host: a".  The reference's [uri_check] keeps the
    value.  So [HeadReads] without its limit to other methods is false for
    the label machine, for parsers and checks that meet every premise of
    [mach_reads]. *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From Stdlib Require String.
Import String.StringSyntax.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders HapReq.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Mach MachStage.
From HapFV Require Import HapOct HapState.
From FvHapBridge Require Import HeadSpec.
From FvH1B Require Import HeadHd HeadMain HeadWit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition w_con : bytes := s2b "CONNECT a:443 HTTP/1.1" ++ crlf ++ s2b "Host: a:443" ++ crlf ++ crlf.
Definition l_con : hline := HLine (s2b "CONNECT") (s2b "a:443") v11.
Theorem con_done : exists st fl, st_head (mach_stages g_ref P_ref) (w_con ++ []) (HrDone (length w_con) st fl 0 l_con [(s2b "Host", s2b "a")]).
Proof. do 2 eexists. cbn [st_head mach_stages]. apply mach_head_ne; [discriminate|]. exists 200%nat, 200%nat. vm_compute. reflexivity. Qed.
Theorem con_not st len : ~ HeadIs w_con st len l_con [(s2b "Host", s2b "a")].
Proof.
  intros (x1 & s & fs & addh & R & H & U & E & _). vm_compute in R. injection R as <-. vm_compute in H. injection H as <- <-. vm_compute in U. injection U as <-. discriminate E.
Qed.
Theorem connect_differs : mcfg_ok g_ref /\ CcRead (m_cc g_ref) /\ PostRead P_ref /\
  ~ (forall c a st fl len l hs, st_head (mach_stages g_ref P_ref) (c ++ a) (HrDone (length c) st fl len l hs) -> HeadIs c st len l hs).
Proof.
  split; [exact ref_cfg|]. split; [exact ref_read|]. split; [exact ref_post|]. intros H. destruct con_done as (st & fl & D). exact (con_not _ _ (H _ _ _ _ _ _ _ D)).
Qed.
