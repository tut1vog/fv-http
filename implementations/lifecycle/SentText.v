(** * DELTA103 (file SentText): the texts that nginx reads as they
      were written

    The theorems on where the requests of nginx lie on a connection
    ([BodyCount], and [NgxReadsAs] of the joint models) asked for texts of the strict grammar.
    They need less.  [Text u a c]: the octets [u] are the request [a], either
    by the strict grammar or as nginx passes a request on
    ([FvHttp.NgxPassed.Passable]).  The second kind has requests that no
    strict sender writes: octets in the target that RFC 3986 does not allow,
    controls in a value, HTAB at its ends.

    - [text_any] (DELTA103): if nginx accepts a request at the head of [u] and
      any octets [y], it is [a], and what is left is [y];
    - [text_fields]: and its field lines are those of [a] once the header
      section is read, also before the body;
    - [text_shape]: [u] has the empty line that ends the header section, and
      begins with neither CR nor LF.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation HSExec H1Ser FwdSer ReqFwd ReqFwdSp HFOctets NgxPassed.
From FvHttp Require NgxHeaders NgxReqLine NgxReq NgxFull.
From NginxFV Require SpecBodyEnd SpecJoin SpecRequestInit SpecChunked SpecTarget.
From FvNgxBridge Require ReqLineStep ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxEntry NgxPartial.
From IVLife Require WireLen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module NL := FvHttp.NgxReqLine.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation tp := NgxReq.tp.

Inductive Text (u : bytes) (a : request) (c : bool) : Prop :=
| TxStrict : ReqOctets strict u a c -> Text u a c
| TxPassed m t fs b : Passable m t fs -> Lengthed fs b -> u = qser_sp hex m t fs QLen b -> a = mkRequest m t (1, 1) (map tp fs) b [] -> c = negb (persistent 1 (map tp fs)) -> Text u a c.

Lemma dash_view fs : Forall Passed_field fs -> NgxHeaders.nview (map tp fs) = map tp fs.
Proof.
  induction 1 as [|[n v] fs [_ A _ _] _ IH]; [reflexivity|]. unfold NgxHeaders.nview in *. cbn [map filter tp fst] in *. unfold NgxReq.tp at 1. cbn [fst] in *. rewrite A, IH. reflexivity.
Qed.
Lemma text_takes lim u a c y m t v fs b r k : Text u a c -> NgxReq.ngx_req lim (u ++ y) = NgxReq.NAccept m t v fs b r k ->
  req_method a = m /\ req_target a = t /\ req_body a = b /\ r = y /\ req_version a = v /\ map tp fs = NgxHeaders.nview (req_fields a).
Proof.
  intros [U|m0 t0 fs0 b0 P L -> -> _] H.
  - destruct (NgxFull.ngx_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ NgxHF.strict_reader H (proj2 U y)) as (H1 & H2 & H3 & H4 & H5 & H6). auto 10.
  - destruct (text_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ P L H) as (-> & -> & -> & -> & -> & ->). cbn [req_method req_target req_body req_version req_fields]. rewrite (dash_view _ (pa_fields _ _ _ P)). auto 10.
Qed.
Lemma text_fields u a c y rl x1 fs x2 : Text u a c -> NL.ngx_reqline (u ++ y) = NL.LDone rl x1 -> NgxHeaders.ngx_headers x1 = NgxHeaders.HDone fs x2 -> map tp fs = NgxHeaders.nview (req_fields a).
Proof.
  intros [U|m0 t0 fs0 b0 P L -> -> _] E1 E2.
  - destruct rl as [[m0 t0] v0]. apply NL.ngx_reqline_refines in E1. pose proof (proj2 U y) as Rq. cbv beta in Rq. inversion Rq as [x0 mq tq maj1 minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
    destruct (NgxFull.ngx_rl_agree_ver strict _ _ _ _ _ _ _ _ _ _ E1 Hhead) as (_ & _ & _ & _ & HF).
    exact (proj2 (NgxHeaders.nginx_fields_agree strict _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl eq_refl HF E2)).
  - rewrite sent_split, (line_text _ _ fs0 _ P) in E1. injection E1 as _ <-. assert (E3 : NgxHeaders.HDone fs x2 = NgxHeaders.HDone fs0 (b0 ++ y)) by (rewrite <- E2; exact (headers_text fs0 (b0 ++ y) (pa_fields _ _ _ P))). injection E3 as -> _. cbn [req_fields]. rewrite (dash_view _ (pa_fields _ _ _ P)). reflexivity.
Qed.
Lemma text_shape u a c : Text u a c -> exists x y, enc u = x ++ eol ++ y /\ forall z, Firm (enc u ++ z).
Proof.
  intros [U|m t fs b P L -> _ _]; [exact (text_z _ _ _ U)|]. destruct P as [(N & A) _ _ _].
  assert (E : exists w, qser_sp hex m t fs QLen b = w ++ [LF; CR; LF] ++ b).
  { unfold qser_sp. cbn [qpayload]. destruct fs as [|f fs] using rev_ind.
    - exists (m ++ SP :: t ++ SP :: s_HTTP11 ++ [CR]). cbn [flat_map app]. unfold CRLF_b. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity.
    - clear IHfs. exists (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field_sp fs ++ fst f ++ COLON :: SP :: snd f ++ [CR]). rewrite flat_map_app. cbn [flat_map]. unfold ser_field_sp at 2. unfold CRLF_b. repeat (rewrite <- !app_assoc; cbn [app]). reflexivity. }
  destruct E as (w & E). exists (enc w), (enc b). split; [rewrite E; unfold ReqLineStep.zs; rewrite !map_app; reflexivity|].
  intros z. unfold qser_sp. destruct m as [|x m]; [congruence|]. inversion A as [|? ? X _]; subst. cbn. split; intros Q; destruct x; try discriminate Q; vm_compute in X; discriminate X.
Qed.

(** What nginx accepts at the head of such a text. *)
Section TAKE.
Variables (on : S.guard -> bool) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall TgtR KR.
(** DELTA103 *)
Theorem text_any u a c y r body rest : Text u a c -> NgxHF.Accepts Srv V Call Disp PCall TgtR KR (u ++ y) r body rest -> NgxHF.Corresponds a (NgxHF.ngx_reads r body) /\ rest = enc y.
Proof.
  intros U A. destruct (WireLen.model_any on Srv V Call Disp PCall TgtR KR CS _ r body rest A) as (m & t & v & fs & b & y' & c' & N & E1 & E2 & E3 & E4 & -> & ->).
  destruct (text_takes _ _ _ _ _ _ _ _ _ _ _ _ U N) as (H1 & H2 & H3 & -> & H5 & H6).
  split; [|reflexivity]. unfold NgxHF.ngx_reads, NgxHF.ows_free, NgxHF.ngx_request. constructor; cbn [req_method req_target req_version req_fields req_body req_trailers];
    rewrite ?E1, ?E2, ?E3, ?E4, ?NgxHF.D.bpair_zs, ?NgxHF.D.bs_zs; auto.
Qed.
End TAKE.

(** Of a list of texts. *)
Lemma os_at os qs : Forall2 (fun o a => exists c, Text o a c) os qs -> forall n o, nth_error os n = Some o -> exists a c, nth_error qs n = Some a /\ Text o a c.
Proof. induction 1 as [|o0 a0 l1 l2 (c & U) F IH]; intros [|n] o E; try discriminate E; [injection E as <-; exists a0, c; auto|exact (IH n o E)]. Qed.
Lemma all_texts os qs : Forall2 (fun o a => exists c, ReqOctets strict o a c) os qs -> Forall2 (fun o a => exists c, Text o a c) os qs.
Proof. induction 1 as [|o a l1 l2 (c & U) F IH]; constructor; [exists c; exact (TxStrict _ _ _ U)|exact IH]. Qed.
