(** * IV161-IV165: an accepted request consumes at least one octet

    Asked by a client of the interfaces (docs/iv-v-a.md): a reader
    that goes on with what an acceptance left must get shorter inputs.
    Both semantics have it already, and nothing in them is changed.

    [Consumes R]: what is left is shorter than the input.

    nginx: [ngx_consumes], for every accepted request with a header, at any
    relations of the calls.  HAProxy: [hap_consumes], for every request
    reported, rewritten octets and undone sections included; so also for
    [Returned] and [QuietReports].  An HTTP/0.9 request has no rest:
    [ngx_line09] says that its line was read.

    This is about one request.  That the next request is read from what is
    left is not said by either semantics as a theorem on a connection.

    No axiom. *)
From Stdlib Require Import List ZArith Lia.
From FvNgxBridge Require IVNgxSemObs IVNgxCallerRun.
From HapFV Require HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From IVClients Require Import IVBoth.
Import ListNotations.

Definition Consumes {A X} (R : list A -> X -> list A -> Prop) : Prop := forall w x rest, R w x rest -> length rest < length w.

(** ** nginx *)
Module NR := FvNgxBridge.IVNgxCallerRun.
Module NC := FvNgxBridge.IVNgxCaller.
Module CL := NginxFV.SpecLineCaller.
Module HSC := NginxFV.SpecHeaderCaller.
Module BSC := NginxFV.SpecBodyCaller.
Module RL := NginxFV.SpecRequestLine.
Module HD := NginxFV.SpecHeader.
Local Open Scope Z_scope.
Local Abbreviation blen := NginxFV.SpecProcessLine.blen.

Lemma start_ok w1 c1 k1 : CL.LStar (N.line_init w1) c1 -> RL.r_rc (N.line_call c1) = RL.NGX_OK -> RL.r_pos (N.line_call c1) = Some k1 ->
  NR.HI (N.head_start c1 k1).
Proof.
  intros L Rc Ps. change N.line_call with NC.line_call in *. destruct (NR.line_cases c1) as [E|[(_ & k & ver & P & V)|(_ & E)]]; [rewrite Rc in E; discriminate E| |contradiction].
  assert (k = k1) as -> by congruence.
  pose proof (NR.loop_stream c1 k1 ver (NC.head_of c1 k1) (conj (ex_intro _ w1 L) (conj Rc (conj P V))) (HSC.HS0 _)) as (_ & _ & D & _ & I & _).
  destruct I as (_ & P0 & Pb & T & Q). unfold NR.HI, N.head_start, NC.head_of, HSC.hbuf in *. cbn [HSC.h_w HSC.h_d HSC.h_p0 HSC.h_pos HSC.h_m] in *.
  split; [pose proof (NR.blen_pos (CL.cbuf c1)); lia|]. cbn [Z.to_nat skipn]. auto.
Qed.

Lemma hi_star h h' : HSC.HStar h h' -> NR.HI h -> NR.HI h'.
Proof. induction 1 as [h|h h1 h2 X _ IH]; intros I; [exact I|]. exact (IH (proj1 (NR.hi_step h h1 I X))). Qed.

(** The body starts past the empty line and does not go back. *)
Lemma len_ahead c c' : BSC.LStarB c c' -> BSC.l_d c + BSC.l_p c <= BSC.l_d c' + BSC.l_p c'.
Proof. induction 1 as [c|c c1 c2 X _ IH]; [lia|]. destruct X; cbn in *; lia. Qed.

Lemma body_ahead cl ch w p r out e : 0 < p <= blen w -> N.BodyRun cl ch w p r out e -> 0 < e /\ exists more, r = w ++ more.
Proof.
  intros P [_ _|c _ _ S _|c kb sz _ _ S K].
  - split; [lia|]. exists []. symmetry. apply app_nil_r.
  - split; [pose proof (len_ahead _ _ S) as A; cbn in A; lia|].
    destruct (NR.bodyL_star 0 _ _ S) as (_ & _ & _ & M); [cbn; lia| |exact M].
    split; cbn; [lia|]. unfold BSC.lbuf. cbn. change (0 <= p <= blen w). lia.
  - destruct (NR.bodyK_star 0 _ _ S) as (_ & _ & (D & Pp) & M); [cbn; lia| |].
    { split; cbn; [lia|]. unfold BSC.kbuf. cbn. change (0 <= p <= blen w). lia. }
    split; [|exact M]. unfold BSC.kcall in K. pose proof (NR.chunk_done_pos _ _ _ _ _ _ _ K). lia.
Qed.

Section NGINX.
Variables (C : Q.conf) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : NginxFV.SpecHeadersIn.CallR) (Disp : NginxFV.SpecHeadersIn.DispR).
Variables (PCall : NginxFV.SpecPrhHeader.prh_in -> NginxFV.SpecPrhHeader.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : NginxFV.SpecKeepalive.ka_in -> Z -> Prop).

Theorem ngx_consumes : Consumes (ngx_accepts C Srv V Call Disp PCall TgtR KR).
Proof.
  intros w [r body] rest H. unfold ngx_accepts in H. cbn [fst snd] in H.
  remember (N.RsAcc r body rest) as x eqn:E. destruct H as [| w1 c1 z j _ _ _ _ [-> |(t & ->)]| | | |w1 c1 k1 c2 kh m r3 out e3 z q t o c L Rc Ps St Hc W _ Bd];
    try discriminate E. injection E as _ _ <-.
  pose proof (hi_star _ _ St (start_ok _ _ _ L Rc Ps)) as I. pose proof (NR.empty_in _ _ _ I Hc) as Ek.
  pose proof (NR.head_call_run c2 I) as R. change (NC.head_call c2) with (N.head_call c2) in R. rewrite Hc in R. destruct I as (_ & P0 & _).
  assert (Pk : 0 < kh + 1 <= blen (HSC.hbuf c2)) by lia. destruct (body_ahead _ _ _ _ _ _ _ Pk Bd) as (Pe & more & ->).
  rewrite W. unfold N.stream. rewrite !length_app, length_skipn, !length_app. unfold blen in R. lia.
Qed.

(** IV163: an accepted HTTP/0.9 request is outside [ngx_accepts]: its
    result has no body and no rest.  What the semantics says is that its
    line ends at a position of the input, past the start. *)
Theorem ngx_line09 w l : N.WRun C Srv V Call Disp PCall TgtR KR w (N.RsAcc09 l) -> exists k, RL.r_pos (RL.parse w 0 RL.fresh) = Some k /\ 0 < k <= blen w.
Proof.
  intros H. remember (N.RsAcc09 l) as x eqn:E. destruct H as [|w1 c1 z j L Rc -> _ _| | | |]; try discriminate E. clear E.
  change N.line_call with NC.line_call in *. destruct (NR.line_cases c1) as [X|[(_ & k & v & X & Y)|(_ & X)]]; [rewrite Rc in X; discriminate X| |contradiction].
  assert (Ln : NR.Line c1 k v) by (split; [exists w1; exact L|]; repeat split; assumption).
  destruct (NR.line_continuity c1 k v z Ln) as (R & _ & Ps & _ & _ & D & K0). exists (CL.c_d c1 + k). split; [exact Ps|].
  assert (Lb : blen (CL.cbuf c1) = blen (CL.c_w c1) - CL.c_d c1) by (apply NR.blen_skip; exact D). split; [|rewrite NR.blen_app; pose proof (NR.blen_pos z); lia].
  unfold RL.parse in R, Ps. cbn [Z.to_nat skipn] in R, Ps. destruct (CL.c_w c1 ++ z) as [|b s]; [discriminate R|].
  pose proof (RL.run_pos (b :: s) 0 (b :: s) RL.fresh) as P. destruct (RL.run (b :: s) 0 (b :: s) RL.fresh) as [k' q|k' q|rc q]; cbn [RL.finish RL.r_pos RL.r_rc] in *; [discriminate R| |discriminate Ps].
  injection Ps as <-. lia.
Qed.
End NGINX.
Local Close Scope Z_scope.

(** ** HAProxy *)
Import HapFV.HapObs HapFV.HapInc HapFV.HapIncObs HapFV.HapDemuxSem HapFV.HapFinal.

Section HAPROXY.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
Hypothesis OK : IncOk K Kok C.
Hypothesis UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b.

Theorem hap_consumes : Consumes (Reports K C rk cap).
Proof.
  intros w r rest H. destruct (reports_rest K Kok C rk cap OK UNDO _ _ _ H) as (k & m & c & wb & Hk & (st & len & (x & Hh) & _) & L & _).
  pose proof (HapFV.HapState.head_bound _ (ic_whole _ _ _ OK k Hk) _ _ _ _ _ _ _ Hh) as B. rewrite length_app in L. lia.
Qed.

End HAPROXY.

(** The instance needs neither a quiet stage nor a saved one. *)
Theorem hap_quiet_consumes (K : Type) (Kok Kq : K -> Prop) (C : istages K) (cap : nat) : IncOk K Kok C -> Consumes (QuietReports K Kq C cap).
Proof.
  intros OK w r rest H.
  apply (hap_consumes K Kok C (fun _ => None) cap OK ltac:(discriminate) w r rest). exact (quiet_reports K Kq C (fun _ => None) cap w r rest H).
Qed.
