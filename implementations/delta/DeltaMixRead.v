(** * IV1078 (file DeltaMixRead): the head of a response of nginx, as HAProxy
      reads it before the rest has come

    [opens_text]: the octets begin with the text of a response of nginx
    ([DMNginx.NgxOrigin.resp_text]), for the method [m], and HAProxy's reader
    of a head ([RplyPart.opens]) takes one from them.  Then the head ends
    where nginx ended it, and the length that it announces is that of the
    content.  [opens_100]: the bare 100 is not the head of a final response.
    Statements on two functions; no run is here.  No axiom. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders.
From FvHttp Require Import Deviation ReqFwdSp.
From FvHttp Require HapReq HapResp DowngradeAgree ReqFwdSp Mono HFReceive.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxOrigin NgxSide.
From DMHaproxy Require Import HapProxy.
From IVLife Require RespText HapInterim HapRespSrc HccInterim.
From IVLife Require Import RplyPart.
From IVDelta Require Import DeltaSeqRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module D := DMNginx.NgxSide.

(** ** The head of a response of nginx *)
Lemma opens_100 m z : opens m (D.s100 ++ z) = None.
Proof. unfold opens. change (HapResp.prun HapResp.PBefore (D.s100 ++ z)) with (HapResp.PDone [x48; x54; x54; x50; x2f; x31; x2e; x31] 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] (CRLF_b ++ z)). cbv beta iota. match goal with |- context [HapHeaders.hap_headers ?a ?b ?c] => destruct (HapHeaders.hap_headers a b c) end; [|reflexivity|reflexivity]. destruct (negb _); reflexivity. Qed.
Theorem opens_text m r y h : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> m <> s_CONNECT -> opens m (O.resp_text m r ++ y) = Some h ->
  oh_bound h = BLen (length (O.resp_body m r)) /\ oh_len h + length (O.resp_body m r) = length (O.resp_text m r).
Proof.
  intros Ok Le Nc H.
  assert (Tx : O.resp_text m r ++ y = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y))
    by (unfold O.resp_text, msg_text; change field_line with ser_field_sp; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
  pose proof (O.ro_code _ Ok) as Hc. pose proof (RespText.prun_line (O.r_code r) (O.r_why r) (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y) ltac:(lia) (O.ro_why _ Ok)) as P.
  unfold opens in H. rewrite Tx, P in H. destruct (hap_headers false ix0r _) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (head_end _ _ _ _ _ (fields_ok r Ok) Hh) as (-> & Ix). destruct (fields_index r s fs Ok Le Ix) as (T & L).
  assert (Cn : HapReq.is_connect (HapReq.find_meth m) = false) by (rewrite HapReq.is_connect_find; destruct (bytes_eqb m s_CONNECT) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]).
  destruct (negb (HapResp.head_ok _ _ _ _)); [discriminate H|]. replace (O.r_code r <? 200) with false in H by (symmetry; apply Nat.ltb_ge; lia).
  rewrite Cn, T in H. cbn [andb] in H. rewrite <- Tx in H.
  assert (Ln : length (O.resp_text m r ++ y) - length (O.resp_body m r ++ y) + length (O.resp_body m r) = length (O.resp_text m r)).
  { assert (Q : exists a, O.resp_text m r = a ++ O.resp_body m r) by (exists (msg_text (O.r_code r) (O.r_why r) (O.resp_fields r) []); unfold O.resp_text, msg_text; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity). destruct Q as (a & ->). rewrite !length_app. lia. }
  assert (Hd : match HapReq.find_meth m with HapReq.MHead => true | _ => false end = bytes_eqb m s_HEAD) by exact (HapResp.is_head_find m).
  rewrite Hd in H. unfold O.resp_body in *. unfold framed in L. unfold O.no_body in *. destruct ((O.r_code r =? 204) || (O.r_code r =? 304)) eqn:Nb.
  - cbn [orb] in H. rewrite orb_true_r in *. injection H as <-. cbn [oh_bound oh_len]. auto.
  - cbn [orb] in H. rewrite orb_false_r in *. destruct (bytes_eqb m s_HEAD); [injection H as <-; cbn [oh_bound oh_len]; auto|]. rewrite L, Nat2N.id in H. injection H as <-. cbn [oh_bound oh_len]. auto.
Qed.
