(** * IV-XI, IV935 and IV936 (file DeltaText): the texts of the two programs
      as HF-X reads them

    One lemma for each kind of response text of IV-X: which response it is
    by the strict grammar of HF-X, whether the connection goes on behind it,
    and which view HCC-X has of it.  [gives_same]: the text that HAProxy
    writes for a response of nginx is a [Gives] of the delta.

    Only the grammar lemmas of IV-X are used, none of its verdicts.
    No axiom. *)

From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser HFOctets RResp5 RField5 HFClientRead.
From IVLife Require Import HccView RespText NgxRespGen NgxRespText HapRespOut HccXSeen HccXSafe HapRelay HccTwoSeen HccTwoFirst HccTwoSafe HccClient.
From IVLife Require NgxToClient HccLife HapOutput NgxInterim.
From IVDelta Require Import DeltaSem.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition ngx_rsp (m : bytes) (r : nresp) : response := mkResponse (1, 1) (nr_code r) (nr_why r) (ngx_fields r) (ngx_body m r) [].
Definition hap_rsp (ka : bool) (m why : bytes) (r : nresp) : response := mkResponse (1, 1) (nr_code r) (put_reason (nr_code r) why) (put_fields ka (value_of m r)) (ngx_body m r) [].
Definition go_on (b : bool) : conn := if b then CKeep else CClose.
Lemma octets_rsp m u r c : u <> [] -> (forall eof x, Response.Resp rstrict eof m (u ++ x) r x c) -> RspOctets rstrict m u r c.
Proof. intros N H eof. split; [exact N|exact (H eof)]. Qed.

Lemma ngx_persistent r : nresp_ok r -> persistent 1 (ngx_fields r) = nr_keep r.
Proof.
  intros [_ _ _ Pr Mi Po _]. unfold persistent, conn_options, ngx_fields.
  rewrite !field_values_app, (plain_values _ _ ltac:(right; right; reflexivity) Pr), (plain_values _ _ ltac:(right; right; reflexivity) Mi), (plain_values _ _ ltac:(right; right; reflexivity) Po). destruct (nr_keep r); reflexivity.
Qed.
Lemma ngx_item m r : nresp_ok r -> bytes_eqb m s_CONNECT = false -> RspOctets rstrict m (ngx_text m r) (ngx_rsp m r) (go_on (nr_keep r)).
Proof.
  intros Ok Hm. apply octets_rsp; [unfold ngx_text, resp_text; discriminate|]. intros eof x. unfold go_on. rewrite <- (ngx_persistent r Ok). pose proof (ngx_fields_ok r Ok) as F. destruct Ok as [Co (N4 & N3) Wh Pr Mi Po _]. apply text_resp_at; try assumption.
  - unfold ngx_fields. rewrite !field_values_app, (plain_values _ _ ltac:(right; left; reflexivity) Pr), (plain_values _ _ ltac:(right; left; reflexivity) Mi), (plain_values _ _ ltac:(right; left; reflexivity) Po). reflexivity.
  - apply no_tunnel; [lia|exact Hm].
  - rewrite (no_body_head m (nr_code r) (proj1 Co) N4 N3). unfold ngx_body. destruct (bytes_eqb m s_HEAD); [reflexivity|].
    assert (V : field_values s_content_length (ngx_fields r) = [dec (length (nr_body r))]).
    { unfold ngx_fields. rewrite !field_values_app, (plain_values _ _ ltac:(left; reflexivity) Pr), (plain_values _ _ ltac:(left; reflexivity) Mi), (plain_values _ _ ltac:(left; reflexivity) Po). reflexivity. }
    unfold cl_ok. rewrite V. split; [discriminate|]. destruct (dec_ok (length (nr_body r))) as (M & Va). rewrite Va, Nat.eqb_refl. apply matchb_spec in M. rewrite M. reflexivity.
Qed.
Lemma hap_item ka m why r : nresp_ok r -> reason_ok why = true -> bytes_eqb m s_CONNECT = false -> RspOctets rstrict m (hap_text ka why (value_of m r)) (hap_rsp ka m why r) (go_on ka).
Proof.
  intros Ok Wh Hm. apply octets_rsp; [unfold hap_text, resp_text; discriminate|]. intros eof x. unfold go_on. replace (if ka then CKeep else CClose) with (if persistent 1 (put_fields ka (value_of m r)) then CKeep else CClose) by (rewrite (HccLife.put_persistent ka m r Ok); reflexivity).
  exact (put_client_at ka m why (value_of m r) (NgxToClient.value_out m r Ok) Wh (NgxToClient.value_fits m r Ok) Hm eof x).
Qed.
Definition go_rsp : response := mkResponse (1, 1) 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] [] [] [].
Lemma s100_item m : RspOctets rstrict m NgxInterim.s100 go_rsp CKeep.
Proof.
  apply octets_rsp; [discriminate|]. intros eof x. pose proof (s100_strict m x) as H. unfold go_rsp. inversion H as [x0 maj minor st rs fs x1 body tr x' c0 c Hh Hmaj Hb Hc]; subst.
  assert (Nb : no_body m 100 = true) by (unfold no_body; cbn; rewrite orb_true_r; reflexivity). assert (Tn : tunnel m 100 = false) by (unfold tunnel; cbn; rewrite andb_false_r; reflexivity).
  econstructor; [exact Hh|exact Hmaj| |exact Hc]. inversion Hb; subst; try congruence. apply RB_nobody; assumption.
Qed.

Lemma ngx_seen m r : nresp_ok r -> client_view m (200 <=? rsp_status (ngx_rsp m r)) (ngx_rsp m r) = fin_view m (nr_code r) (plain (ngx_fields r)) (ngx_body m r) (negb (nr_keep r)).
Proof. intros Ok. pose proof (ngx_persistent r Ok) as P. destruct Ok as [Co _ _ _ _ _ _]. unfold client_view, keeps_open, ngx_rsp. cbn [rsp_status rsp_version rsp_fields rsp_body rsp_trailers snd]. rewrite P, (proj2 (Nat.leb_le 200 _) (proj1 Co)). reflexivity. Qed.
Lemma s100_seen m : client_view m (200 <=? rsp_status go_rsp) go_rsp = mid_view m.
Proof. exact (client_mid m _). Qed.

Lemma gives_same a m ka why r : nresp_ok r -> Gives a (ngx_rsp m r) (hap_rsp ka m why r).
Proof.
  intros Ok. split; try reflexivity. intros n N. cbn [hap_rsp ngx_rsp rsp_fields].
  rewrite <- (values_plain n _ N), (put_plain ka _ (NgxToClient.value_out m r Ok)), values_low, values_plain by exact N.
  change (rp_fields (value_of m r)) with (kept_fields r). rewrite <- (values_plain n _ N), plain_kept. apply values_plain. exact N.
Qed.
Lemma gives_100 a : Gives a go_rsp go_rsp. Proof. split; reflexivity. Qed.
(** One text is one response, up to nothing. *)
Lemma rsp_same m u r c r' c' : RspOctets rstrict m u r c -> RspOctets rstrict m u r' c' -> rsp_trailers r = [] -> rsp_trailers r' = [] /\ rsp_status r' = rsp_status r /\ rsp_fields r' = rsp_fields r /\ rsp_body r' = rsp_body r /\ rsp_version r' = rsp_version r.
Proof.
  intros H H' T. destruct (H false) as (_ & A). destruct (H' false) as (_ & B). destruct (resp_agree _ _ _ _ _ _ _ _ _ _ (A []) (B [])) as (_ & V & S & F & Bo & Tr). auto 6.
Qed.
