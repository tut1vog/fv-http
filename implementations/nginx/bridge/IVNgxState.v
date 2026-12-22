(** * IV63-IV70: the five local results of one request, from its shared state

    [PCNgxDecide.LocalContracts] is five statements.  Each has an answer
    of its own, and nothing in them says that the answers belong to one
    request.  [IVNgxReqState.JRun] takes one request through the
    stages, each from the state in which the one before ended.  Here:

    - [line_at], [host_keeps], [head_keeps], [line_kept]: what the later
      stages leave of the earlier ones' results (from the stages, not
      assumed): the line and the parser's fields to
      the end (IV63, IV68), the values of
      [ngx_http_alloc_request] up to the header processing;
    - [fresh_wf] (IV64): the state in which the header loop starts meets
      what the handlers' contracts need, [IVNgxHand.Wf];
    - [head_wf] (IV65): every accepted prefix of the header lines leaves
      such a state, with byte values and a connection type in range;
    - [run_at_headers] (IV66): the record of the header processing meets
      [IVNgxPrh.AtHeaders]: it is what the handlers left, the parser's
      method and version, and the two initial values;
    - [run_prh] (IV67): with the environment's part it is an answer of
      [PrhP] on the connection model's record;
    - [run_state_rep] (IV68): when the request is accepted, the fields
      that [ngx_http_handler] reads meet [IVNgxClose.StateRep], and the
      answer is one of [CloseK];
    - [joint_local]: so on one request all five relations of
      [LocalContracts] answer, with the same line, parser state, handler
      state, method and version;
    - [joint_refines] (IV69): every run of the stages, whatever its end,
      ends as the reference decision does; [joint_idec]: with the runs of
      the three callers it is a decision of [IDec];
    - [joint_exists] (IV70): a run exists on every request whose line the
      parser accepts, when the calls answer; [joint_accepts]: and it is
      an accepting one when the reference accepts.  This is a separate
      statement: [joint_refines] is about all runs.

    The premises are the contracts of the single calls and the
    environment's part ([IVNgxReqState.Env], in [PrhStep]).  No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import List ZArith Lia Bool.
From FvHttp Require Import Bytes Spec NgxReq.
From NginxFV Require SpecPrhHeader SpecPrhCall SpecHeadersIn SpecHostCheck SpecKeepalive SpecHost.
From NginxFV Require SpecLineCaller SpecHeader SpecHeaderCaller.
From FvNgxBridge Require ReqLineStep ImplDecide PCNgxDecide CallerCompose CallerHandoff.
From FvNgxBridge Require IVNgxClose IVNgxHand IVNgxTarget IVNgxHost IVNgxPrh IVNgxObs IVNgxAgent IVNgxReqState.
Import ListNotations.
Local Open Scope Z_scope.

Module Q := FvNgxBridge.IVNgxReqState.
Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module PC := NginxFV.SpecPrhCall.
Module K := NginxFV.SpecKeepalive.
Module HK := NginxFV.SpecHostCheck.
Module D := FvNgxBridge.ImplDecide.
Module HA := FvNgxBridge.IVNgxHand.
Module HP := FvNgxBridge.IVNgxPrh.
Module CL := FvNgxBridge.IVNgxClose.

Local Abbreviation pl := (fun s => RL.parse s 0 RL.fresh).

(** ** What the stages keep *)

(** The part of the state that is settled by the request line. *)
Definition AtLine (s : list Z) (q : Q.req) : Prop :=
  RL.r_rc (pl s) = RL.NGX_OK /\ RL.r_version (pl s) = Some (Q.rq_ver q) /\ Q.rq_line q = s /\ Q.rq_p q = RL.r_st (pl s).

(** The values of a new request that no stage before the header
    processing writes. *)
Definition New (q : Q.req) : Prop := Q.rq_cl q = -1 /\ Q.rq_ch q = 0 /\ Q.rq_ka q = -1 /\ Q.rq_keep q = 0.

Section Joint.
  Variable on : S.guard -> bool.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.

  Lemma line_at s q q' : Q.Fresh q -> Q.LineStep s q q' -> AtLine s q' /\ New q' /\ Q.rq_hin q' = S.hst0.
  Proof. intros [F1 F2 F3 F4 F5 F6] (ver & A & B & ->). split; [|split]; [repeat split; assumption|repeat split; assumption|exact F1]. Qed.

  Lemma host_keeps s q q' : Q.HostStep V q (Some q') -> AtLine s q -> New q -> Q.rq_hin q = S.hst0 ->
    AtLine s q' /\ New q' /\ Q.rq_hin q' = S.hst0 /\ HK.HostP V s (RL.r_st (pl s)) true.
  Proof.
    intros (b & n & H & E) (A1 & A2 & A3 & A4) N F. destruct b; [|discriminate E]. injection E as ->. rewrite A3, A4 in H.
    split; [split; [exact A1|]; split; [exact A2|]; split; assumption|]. split; [exact N|]. split; [exact F|exact H].
  Qed.

  Lemma host_refuses s q : Q.HostStep V q None -> AtLine s q -> HK.HostP V s (RL.r_st (pl s)) false.
  Proof. intros (b & n & H & E) (A1 & A2 & A3 & A4). destruct b; [discriminate E|]. rewrite A3, A4 in H. exact H. Qed.

  Lemma head_keeps s ls q q' : Q.HeadStep Call Disp ls q (Some q') -> AtLine s q -> New q -> Q.rq_hin q = S.hst0 ->
    AtLine s q' /\ New q' /\ S.Lines Call Disp ls S.hst0 (Some (Q.rq_hin q')).
  Proof.
    intros (o & n & H & E) A N F. destruct o as [h|]; [|discriminate E]. injection E as ->. rewrite F in H.
    split; [exact A|]. split; [exact N|exact H].
  Qed.

  Lemma head_refuses ls q : Q.HeadStep Call Disp ls q None -> Q.rq_hin q = S.hst0 -> S.Lines Call Disp ls S.hst0 None.
  Proof. intros (o & n & H & E) F. destruct o as [h|]; [discriminate E|]. rewrite F in H. exact H. Qed.

  (** IV63, IV68: the line, the parser's fields and the version, and the
      header fields with [connection_type], to the end. *)
  Theorem line_kept s q o q' : Q.PrhStep PCall q o q' -> AtLine s q ->
    AtLine s q' /\ Q.rq_hin q' = Q.rq_hin q /\ Q.rq_keep q' = Q.rq_keep q /\
    Q.rq_cl q' = P.out_content_length_n o /\ Q.rq_ch q' = P.out_chunked o.
  Proof. intros (x & _ & _ & _ & ->) A. split; [exact A|]. repeat split. Qed.

  (** ** IV64, IV65: the handlers' state *)

  Hypothesis HC : HA.HandlerContracts on Call Disp.

  Theorem fresh_wf s q q' : Q.Fresh q -> Q.LineStep s q q' -> HA.Wf (Q.rq_hin q') /\ S.ctype (Q.rq_hin q') = 0.
  Proof. intros F L. destruct (line_at s q q' F L) as (_ & _ & ->). split; [exact HA.wf0|reflexivity]. Qed.

  (** Stored lines are lines of the request, with byte values. *)
  Definition Good (h : S.hst) : Prop := (forall f, Forall HP.bytes_line (S.slots h f)) /\ 0 <= S.ctype h <= 2.

  Lemma good0 : Good S.hst0.
  Proof. split; [intros f; constructor|cbn; lia]. Qed.

  Lemma good_set h f ls ct g : Good h -> Forall HP.bytes_line ls -> 0 <= ct <= 2 -> Good (S.mkHst (S.set_slot h f ls) ct g).
  Proof.
    intros [G _] L C. split; [|exact C]. intros f'. cbn [S.slots]. unfold S.set_slot. destruct (String.eqb f' f); [exact L|apply G].
  Qed.

  Lemma conn_type_range v k : SpecConnType.conn_type v = Some k -> 0 <= k <= 2.
  Proof.
    unfold SpecConnType.conn_type. destruct (SpecConnType.has_ci _ _); [injection 1 as <-; lia|].
    destruct (SpecConnType.has_ci _ _); [injection 1 as <-; lia|discriminate].
  Qed.

  Lemma good_call ver h f l s s' : Good s -> HP.bytes_line l -> S.call_fun ver h f l s = Some s' -> Good s'.
  Proof.
    intros G L H. pose proof G as [G1 G2].
    assert (App : forall g, Forall HP.bytes_line (S.slots s g ++ [l])) by (intros g; apply Forall_app; split; [apply G1|repeat constructor; exact L]).
    assert (One : Forall HP.bytes_line [l]) by (repeat constructor; exact L).
    destruct h; cbn [S.call_fun] in H.
    - unfold S.call_host in H. destruct (S.slots s _); [|discriminate]. destruct (SpecHost.host_model _); [|discriminate].
      injection H as <-. apply good_set; assumption.
    - injection H as <-. apply good_set; [exact G|apply App|].
      destruct (SpecConnType.conn_type _) as [k|] eqn:E; [exact (conn_type_range _ _ E)|exact G2].
    - unfold S.call_proxy_connection in H. destruct (2000 <=? ver); [discriminate|]. injection H as <-. exact G.
    - unfold S.call_unique in H. destruct (S.slots s f); [|discriminate]. injection H as <-. apply good_set; assumption.
    - injection H as <-. apply good_set; [exact G|apply App|exact G2].
    - injection H as <-. apply good_set; [exact G|apply App|exact G2].
  Qed.

  Lemma handle_fun l s o : S.Handle1 Call Disp l s o -> o = Some s \/ exists ver h f, o = S.call_fun ver h f l s.
  Proof.
    intros (x & _ & H). destruct x as [[h f]|]; [right|left; exact H]. destruct h.
    - exists 0, S.PHost, f. exact (HA.hc_host _ _ _ HC _ _ _ _ H).
    - exists 0, S.PConnection, f. exact (HA.hc_connection _ _ _ HC _ _ _ _ H).
    - destruct (HA.hc_proxy_connection _ _ _ HC _ _ _ _ H) as (ver & _ & E). exists ver, S.PProxyConnection, f. exact E.
    - exists 0, S.PUnique, f. exact (HA.hc_unique _ _ _ HC _ _ _ _ H).
    - exists 0, S.PUserAgent, f. exact (HA.hc_user_agent _ _ _ HC _ _ _ _ H).
    - exists 0, S.PLine, f. exact (HA.hc_line _ _ _ HC _ _ _ _ H).
  Qed.

  Lemma lines_good ls : forall s s', Forall HP.bytes_line ls -> Good s -> S.Lines Call Disp ls s (Some s') -> Good s'.
  Proof.
    induction ls as [|l ls IH]; intros s s' B G H; inversion H; subst; [exact G|]. inversion B as [|? ? Bl Bs]; subst.
    match goal with X : S.Handle1 _ _ _ _ (Some ?t), Y : S.Lines _ _ _ ?t _ |- _ => apply (IH t s' Bs); [|exact Y];
      destruct (handle_fun _ _ _ X) as [E|(ver & h & f & E)]; [injection E as ->; exact G|exact (good_call ver h f l s t G Bl (eq_sym E))] end.
  Qed.

  Lemma zlines_bytes fs : Forall HP.bytes_line (map HA.zline fs).
  Proof.
    apply Forall_forall. intros l Hl. apply in_map_iff in Hl as (f & <- & _). unfold HP.bytes_line, HA.zline. cbn [snd].
    apply Forall_forall. intros z Hz. apply in_map_iff in Hz as (b & <- & _). destruct b; vm_compute; split; congruence.
  Qed.

  (** IV65: after any accepted lines [fs] ([fs] may be a prefix of the
      request's), the state meets what the next call and the header
      processing need. *)
  Theorem head_wf fs q q' : Q.HeadStep Call Disp (map HA.zline fs) q (Some q') -> Q.rq_hin q = S.hst0 ->
    HA.Wf (Q.rq_hin q') /\ Good (Q.rq_hin q') /\ D.t_handle fs = Some (HA.nix_of (Q.rq_hin q')).
  Proof.
    intros (o & n & H & E) F. destruct o as [h|]; [|discriminate E]. injection E as ->. rewrite F in H. cbn.
    split; [exact (HA.hand_state on Call Disp fs h HC H)|]. split; [exact (lines_good _ _ _ (zlines_bytes fs) good0 H)|].
    symmetry. exact (HA.hand_contract on Call Disp HC fs (Some (HA.nix_of h)) (ex_intro _ (Some h) (conj H eq_refl))).
  Qed.

  (** ** IV66, IV67: from the handlers to the header processing *)

  Theorem rec_at_headers q x : Q.Rec q x -> New q -> 0 <= S.ctype (Q.rq_hin q) ->
    HP.AtHeaders (Q.rq_hin q) (Q.rq_method q) (Q.rq_ver q) x.
  Proof.
    intros [R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11] (N1 & N2 & N3 & N4) C. split; try assumption; try congruence. now rewrite R8.
  Qed.

  Theorem run_at_headers s fs q0 q1 q2 q3 x :
    Q.Fresh q0 -> Q.LineStep s q0 q1 -> Q.HostStep V q1 (Some q2) -> Q.HeadStep Call Disp (map HA.zline fs) q2 (Some q3) -> Q.Rec q3 x ->
    HP.AtHeaders (Q.rq_hin q3) (RL.s_method (RL.r_st (pl s))) (Q.rq_ver q1) x.
  Proof.
    intros F L H T R. destruct (line_at _ _ _ F L) as (A1 & N1 & F1). destruct (host_keeps s _ _ H A1 N1 F1) as (A2 & N2 & F2 & _).
    destruct (head_wf _ _ _ T F2) as (_ & [_ C] & _). destruct (head_keeps s _ _ _ T A2 N2 F2) as (A3 & N3 & _).
    pose proof (rec_at_headers q3 x R N3 (proj1 C)) as G. unfold Q.rq_method in G.
    destruct A3 as (_ & W3 & _ & P3). destruct A1 as (_ & W1 & _). rewrite P3 in G. rewrite W3 in W1. injection W1 as <-. exact G.
  Qed.

  Theorem run_prh q o q' : Q.PrhStep PCall q o q' -> New q -> 0 <= S.ctype (Q.rq_hin q) ->
    let i := D.c_prh_in (Q.rq_method q) (Q.rq_ver q) (HA.nix_of (Q.rq_hin q)) in PC.PrhP PCall i (PC.seen i o).
  Proof.
    intros (x & R & [E1 E2] & H & ->) N C i. split; [exact (HP.asked _ _ _)|]. exists x, o.
    split; [exact (HP.at_rep _ _ _ _ (rec_at_headers q x R N C))|]. split; [|split; [exact H|reflexivity]]. split; [exact E1|exact E2].
  Qed.

  (** ** IV68: from the header processing to the keep-alive decision *)

  Hypothesis CP : PC.PrhCallC PCall.

  Theorem run_state_rep s fs q o q' : Q.PrhStep PCall q o q' -> AtLine s q -> New q -> Good (Q.rq_hin q) ->
    D.t_handle fs = Some (HA.nix_of (Q.rq_hin q)) -> P.out_ret o = P.NGX_OK ->
    CL.StateRep (D.vdec (Q.rq_ver q)) (HA.nix_of (Q.rq_hin q)) (Q.ka_of q').
  Proof.
    intros St A N [_ C] T O. pose proof (run_prh q o q' St N (proj1 C)) as R. cbv zeta in R.
    apply (PC.prh_contract PCall CP) in R.
    assert (O' : P.out_ret (P.spec_process_request_header (D.c_prh_in (Q.rq_method q) (Q.rq_ver q) (HA.nix_of (Q.rq_hin q)))) = P.NGX_OK) by (rewrite <- R; exact O).
    destruct (CL.accepted_rep s (Q.rq_ver q) (Q.rq_method q) fs _ (proj1 (proj2 A)) T O') as [B1 B2 B3 B4 B5].
    destruct St as (x & _ & _ & _ & ->).
    split; [exact B1|cbn [Q.ka_of K.ka_ctype Q.rq_hin Q.with_prh HA.nix_of n_ctype]; now rewrite Z2Nat.id by apply C|exact B3|exact B4|exact B5].
  Qed.

  (** ** The five relations on one request *)

  Theorem joint_local s fs q t o c : Q.JRun V Call Disp PCall TgtR KR s (map HA.zline fs) (Q.Acc q t o c) ->
    let m := RL.r_st (pl s) in
    exists ver st, RL.r_rc (pl s) = RL.NGX_OK /\ RL.r_version (pl s) = Some ver /\ 1000 <= ver /\
      let i := D.c_prh_in (RL.s_method m) ver st in
      HK.HostP V s m true /\ HA.HandP Call Disp fs (Some st) /\ PC.PrhP PCall i (PC.seen i o) /\ P.out_ret (PC.seen i o) = P.NGX_OK /\
      TgtR s t /\ CL.CloseK KR (D.vdec ver) st c /\
      Q.rq_ver q = ver /\ Q.rq_p q = m /\ st = HA.nix_of (Q.rq_hin q) /\
      Q.rq_cl q = P.out_content_length_n o /\ Q.rq_ch q = P.out_chunked o.
  Proof.
    intros J m. inversion J as [| | | |q0 q1 q2 q3 o' q4 t' k F L W H T Pr O Tg Kr]; subst.
    destruct (line_at _ _ _ F L) as (A1 & N1 & F1). destruct (host_keeps s _ _ H A1 N1 F1) as (A2 & N2 & F2 & Ho).
    destruct (head_wf _ _ _ T F2) as (_ & G & Th). destruct (head_keeps s _ _ _ T A2 N2 F2) as (A3 & N3 & Ls).
    destruct (line_kept s _ _ _ Pr A3) as (A4 & Eh & Ek & El & Ec).
    pose proof (run_prh _ _ _ Pr N3 (proj1 (proj2 G))) as R. pose proof (run_state_rep s fs _ _ _ Pr A3 N3 G Th O) as Sr.
    pose proof A3 as (B1 & B2 & B3 & B4). pose proof A4 as (_ & B2' & B3' & B4').
    unfold Q.rq_method in R. rewrite B4 in R. fold m in R.
    exists (Q.rq_ver q3), (HA.nix_of (Q.rq_hin q3)). split; [exact B1|]. split; [exact B2|].
    split; [destruct A1 as (_ & B2'' & _); rewrite B2 in B2''; injection B2'' as ->; exact W|]. cbv zeta.
    split; [exact Ho|]. split; [exists (Some (Q.rq_hin q3)); split; [exact Ls|reflexivity]|]. split; [exact R|]. split; [exact O|].
    split; [rewrite B3' in Tg; exact Tg|]. split; [exists (Q.ka_of q), k; auto|].
    split; [rewrite B2 in B2'; injection B2'; auto|]. split; [exact B4'|]. split; [now rewrite Eh|]. split; [exact El|exact Ec].
  Qed.

  (** ** IV69: every run ends as the reference does *)

  Hypothesis CV : HK.HostCheck V.
  Hypothesis HT : IVNgxTarget.TargetOf TgtR.
  Hypothesis HKR : CL.KeepaliveOf KR.

  Definition Ends (s : list Z) (fs : list field) (out : Q.jout) : Prop :=
    let m := RL.r_st (pl s) in
    exists ver, RL.r_rc (pl s) = RL.NGX_OK /\ RL.r_version (pl s) = Some ver /\
    match out with
    | Q.RefHost => D.c_host_ok s m = false
    | Q.Acc09 t => ver < 1000 /\ D.c_host_ok s m = true /\ t = D.t_target s
    | Q.RefHand => 1000 <= ver /\ D.c_host_ok s m = true /\ D.t_handle fs = None
    | Q.RefPrh o => 1000 <= ver /\ D.c_host_ok s m = true /\ exists st, D.t_handle fs = Some st /\
        P.out_ret (P.spec_process_request_header (D.c_prh_in (RL.s_method m) ver st)) = P.out_ret o /\ P.out_ret o <> P.NGX_OK
    | Q.Acc q t o c => 1000 <= ver /\ D.c_host_ok s m = true /\ exists st, D.t_handle fs = Some st /\
        let i := D.c_prh_in (RL.s_method m) ver st in
        PC.seen i o = P.spec_process_request_header i /\ P.out_ret o = P.NGX_OK /\
        t = D.t_target s /\ c = D.t_close (D.vdec ver) st
    end.

  Theorem joint_refines s fs out : Q.JRun V Call Disp PCall TgtR KR s (map HA.zline fs) out -> Ends s fs out.
  Proof.
    intros J. unfold Ends. pose proof (HP.local_contracts_p on Call Disp KR V PCall TgtR HC HKR CV HT CP) as [Lh Ld Lp Lt Lc].
    destruct J as [q0 q1 F L H|q0 q1 q2 t F L W H Tg|q0 q1 q2 F L W H T|q0 q1 q2 q3 o q4 F L W H T Pr O|q0 q1 q2 q3 o q4 t k F L W H T Pr O Tg Kr].
    - destruct (line_at _ _ _ F L) as (A1 & _). exists (Q.rq_ver q1). split; [apply A1|]. split; [apply A1|].
      symmetry. exact (Lh _ _ _ (host_refuses s q1 H A1)).
    - destruct (line_at _ _ _ F L) as (A1 & N1 & F1). destruct (host_keeps s _ _ H A1 N1 F1) as (A2 & N2 & F2 & Ho).
      exists (Q.rq_ver q1). split; [apply A1|]. split; [apply A1|]. split; [exact W|]. split; [symmetry; exact (Lh _ _ _ Ho)|].
      destruct A2 as (_ & _ & E & _). rewrite E in Tg. exact (Lt _ _ Tg).
    - destruct (line_at _ _ _ F L) as (A1 & N1 & F1). destruct (host_keeps s _ _ H A1 N1 F1) as (A2 & N2 & F2 & Ho).
      exists (Q.rq_ver q1). split; [apply A1|]. split; [apply A1|]. split; [exact W|]. split; [symmetry; exact (Lh _ _ _ Ho)|].
      symmetry. apply (Ld fs None). exists None. split; [exact (head_refuses _ _ T F2)|reflexivity].
    - destruct (line_at _ _ _ F L) as (A1 & N1 & F1). destruct (host_keeps s _ _ H A1 N1 F1) as (A2 & N2 & F2 & Ho).
      destruct (head_wf _ _ _ T F2) as (_ & G & Th). destruct (head_keeps s _ _ _ T A2 N2 F2) as (A3 & N3 & _).
      pose proof (Lp _ _ (run_prh _ _ _ Pr N3 (proj1 (proj2 G)))) as R. cbv zeta in R.
      destruct A3 as (B1 & B2 & B3 & B4). unfold Q.rq_method in R. rewrite B4 in R.
      exists (Q.rq_ver q3). split; [exact B1|]. split; [exact B2|].
      split; [destruct A1 as (_ & B2' & _); rewrite B2 in B2'; injection B2' as ->; exact W|].
      split; [symmetry; exact (Lh _ _ _ Ho)|]. exists (HA.nix_of (Q.rq_hin q3)). split; [exact Th|]. split; [now rewrite <- R|exact O].
    - destruct (joint_local s fs q4 t o (k =? 0) (Q.JAcc _ _ _ _ _ _ s _ q0 q1 q2 q3 o q4 t k F L W H T Pr O Tg Kr))
        as (ver & st & B1 & B2 & B3 & Ho & Th & R & _ & Tg' & Cz & _). cbv zeta in R.
      exists ver. split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [symmetry; exact (Lh _ _ _ Ho)|].
      exists st. split; [symmetry; exact (Ld _ _ Th)|]. cbv zeta. split; [exact (Lp _ _ R)|]. split; [exact O|].
      split; [exact (Lt _ _ Tg')|exact (Lc _ _ _ Cz)].
  Qed.

  (** The five relations and the runs of the three callers (request line,
      header lines, body) on one request are a decision of [IDec]. *)
  Theorem joint_idec early s w1 c1 k1 c2 kh m1 r3 out e3 z a e q t o c :
    Q.JRun V Call Disp PCall TgtR KR s (map HA.zline (map D.bpair (SpecHeaderCaller.h_fs c2))) (Q.Acc q t o c) ->
    SpecLineCaller.LStar (SpecLineCaller.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
    let r1 := RL.parse (SpecLineCaller.cbuf c1) (SpecLineCaller.c_pos c1) (SpecLineCaller.c_m c1) in
    RL.r_rc r1 = RL.NGX_OK -> RL.r_pos r1 = Some k1 ->
    SpecHeaderCaller.HStar (CallerHandoff.head_start c1 k1) c2 ->
    SpecHeader.parse false false (SpecHeaderCaller.hbuf c2) (SpecHeaderCaller.h_pos c2) (SpecHeaderCaller.h_m c2) = SpecHeader.OHDone kh m1 ->
    s = CallerHandoff.stream c1 c2 r3 z ->
    RL.s_rs (Q.rq_p q) = RL.PAt a -> RL.s_me (Q.rq_p q) = RL.PAt e ->
    CallerHandoff.BodyAt o (SpecHeaderCaller.hbuf c2) (kh + 1) r3 out e3 -> CallerCompose.BodyLater o r3 z ->
    let y := D.CAcc (D.CReq (D.zsl s a (e + 1)) t (Q.rq_ver q) (SpecHeaderCaller.h_fs c2) out)
               (skipn (Z.to_nat e3) (r3 ++ z)) (c || early (D.bs (D.zsl s a (e + 1))) (D.bs t)) in
    PCNgxDecide.IDec early (HK.HostP V) (HA.HandP Call Disp) (PC.PrhP PCall) TgtR (CL.CloseK KR) s y /\ y = D.c_req early s.
  Proof.
    intros J S1 r1 Ok Pk S2 Dn Es Ra Me B Lz y.
    destruct (joint_local _ _ _ _ _ _ J) as (ver & st & B1 & B2 & B3 & Ho & Th & R & O & Tg & Cz & Ev & Ep & _). cbv zeta in R.
    subst y. rewrite Ev. rewrite Ep in Ra, Me.
    assert (Vr : RL.r_version r1 = Some ver).
    { assert (Na : RL.r_rc r1 <> RL.NGX_AGAIN) by (rewrite Ok; discriminate).
      assert (Ew : exists z', s = SpecLineCaller.c_w c1 ++ z').
      { destruct (CallerHandoff.hstar_grow _ _ S2) as (rh & Eh). cbn [CallerHandoff.head_start SpecHeaderCaller.h_w] in Eh.
        destruct (CallerHandoff.body_at_grow _ _ _ _ _ _ B) as (rb & Eb). exists (rh ++ rb ++ z). subst s. unfold CallerHandoff.stream.
        rewrite Eb. repeat rewrite <- app_assoc.
        rewrite (app_assoc (firstn _ (SpecHeaderCaller.h_w c2)) (SpecHeaderCaller.hbuf c2)).
        unfold SpecHeaderCaller.hbuf at 1. rewrite firstn_skipn, Eh. repeat rewrite <- app_assoc.
        rewrite (app_assoc (firstn _ (SpecLineCaller.c_w c1)) (SpecLineCaller.cbuf c1)).
        unfold SpecLineCaller.cbuf at 1. rewrite firstn_skipn. reflexivity. }
      destruct Ew as [z' Ew]. destruct (CallerCompose.line_c_req w1 c1 z' S1 Na) as (_ & E2 & _). cbv zeta in E2. rewrite <- Ew in E2.
      exact (eq_trans (eq_sym E2) B2). }
    set (o' := PC.seen (D.c_prh_in (RL.s_method (RL.r_st (pl s))) ver st) o) in *.
    pose proof (IVNgxObs.body_at_obs o o' _ _ _ _ _ eq_refl B) as B'. pose proof (IVNgxObs.body_later_obs o o' _ _ eq_refl Lz) as Lz'.
    set (y := D.CAcc _ _ _).
    assert (I : PCNgxDecide.IDec early (HK.HostP V) (HA.HandP Call Disp) (PC.PrhP PCall) TgtR (CL.CloseK KR) s y).
    { exact (PCNgxDecide.DAcc early _ _ _ _ _ s w1 c1 k1 ver a e c2 kh m1 st r3 out e3 z t c o'
        S1 Ok Pk Vr B3 S2 Dn Es Ra Me Ho Th R O B' Lz' Tg Cz). }
    split; [exact I|].
    exact (PCNgxDecide.idec_graph early _ _ _ _ _ (HP.local_contracts_p on Call Disp KR V PCall TgtR HC HKR CV HT CP) s y I).
  Qed.

  (** ** IV70: joint existence *)

  (** The calls answer: where the program's functions are called with the
      values that such a request has.  Nothing is said of what they
      answer. *)
  (** What they ask of the line: bytes, and a length that fits. *)
  Variable StreamOk : list Z -> Prop.
  Hypothesis TV : forall s, StreamOk s -> HK.HostTotal V s.
  (** What the calls ask of a line, besides byte values ([LineOk]: for
      nginx's handlers, that the value does not end in a space). *)
  Variable LineOk : S.line -> Prop.
  Hypothesis TC : forall h f l s, Good s -> HP.bytes_line l -> LineOk l -> exists o, Call h f l s o.
  Hypothesis TD : forall k, exists x, Disp k x.
  Definition Small (x : P.prh_in) : Prop :=
    0 <= P.in_server_len x <= 1 /\ 0 <= P.in_http_version x < 2000 /\ P.in_content_length_n x = -1 /\ P.in_chunked x = 0 /\
    0 <= P.in_connection_type x <= 2 /\ P.in_keep_alive_n x = -1 /\ 0 <= P.in_method x < RL.M64.
  Hypothesis TP : forall x, Small x -> P.in_vs_ok x = true -> exists o, PCall x o.
  Hypothesis TT : forall s, StreamOk s -> RL.r_rc (pl s) = RL.NGX_OK -> exists t, TgtR s t.
  Hypothesis TK : forall i, 0 <= K.ka_method i < RL.M64 -> 0 <= K.ka_ctype i <= 2 -> 0 <= K.ka_version i < 2000 -> K.ka_old i = 0 ->
    exists k, KR i k.

  Lemma lines_answer ls : forall h, Forall HP.bytes_line ls -> Forall LineOk ls -> Good h -> exists o, S.Lines Call Disp ls h o.
  Proof.
    induction ls as [|l ls IH]; intros h B K G; [eexists; constructor|]. inversion B as [|? ? Bl Bs]; inversion K as [|? ? Kl Ks]; subst.
    assert (E : exists o, S.Handle1 Call Disp l h o).
    { destruct (TD (S.key l)) as [[[k f]|] X].
      - destruct (TC k f l h G Bl Kl) as [o Ho]. exists o. exists (Some (k, f)). split; assumption.
      - exists (Some h). exists None. split; [exact X|reflexivity]. }
    destruct E as [[h'|] E]; [|exists None; constructor; exact E].
    destruct (IH h' Bs Ks) as [o Ho]; [|exists o; econstructor; eassumption].
    destruct (handle_fun _ _ _ E) as [E'|(ver & k & f & E')]; [injection E' as ->; exact G|exact (good_call ver k f l h h' G Bl (eq_sym E'))].
  Qed.

  (** A record of the state, in an environment that finds the virtual
      server and has [allow_connect] off. *)
  Definition rec_of (q : Q.req) : P.prh_in :=
    let v f := option_map (fun l : S.line => map Integers.Byte.repr (snd l)) (hd_error (S.slots (Q.rq_hin q) f)) in
    P.mkPrhIn (Q.rq_srv q) true (match S.slots (Q.rq_hin q) "host"%string with [] => false | _ => true end) (Q.rq_ver q)
      (v "content_length"%string) (Q.rq_cl q) (v "transfer_encoding"%string) (Q.rq_ch q) (S.ctype (Q.rq_hin q))
      (v "keep_alive"%string) (Q.rq_ka q) (Q.rq_method q) 0.

  Lemma rec_of_rec q : (forall f, Forall HP.bytes_line (S.slots (Q.rq_hin q) f)) -> Q.Rec q (rec_of q).
  Proof.
    intros B.
    assert (V' : forall f, option_map Q.mem_bytes (option_map (fun l : S.line => map Integers.Byte.repr (snd l)) (hd_error (S.slots (Q.rq_hin q) f))) =
      Q.first (Q.rq_hin q) f).
    { intros f. unfold Q.first. specialize (B f). destruct (S.slots (Q.rq_hin q) f) as [|l ls]; [reflexivity|]. inversion B as [|? ? Bl _]; subst.
      cbn [hd_error option_map]. f_equal. unfold Q.mem_bytes. rewrite map_map. rewrite <- (map_id (snd l)) at 2.
      apply map_ext_in. intros x Hx. apply Integers.Byte.unsigned_repr. pose proof (proj1 (Forall_forall _ _) Bl x Hx) as R.
      change Integers.Byte.max_unsigned with 255. cbv beta in R. lia. }
    split; cbn; auto.
  Qed.

  Lemma step_meth s k c m : 0 <= RL.s_method m < RL.M64 ->
    match RL.step s k m c with RL.RCont m' | RL.RDone m' => 0 <= RL.s_method m' < RL.M64 | RL.RErr _ _ => True end.
  Proof.
    intros M. destruct (RL.step s k m c) as [m'|m'|rc m'] eqn:E; [| |exact I];
      revert E; unfold RL.step, RL.port_start, RL.port, RL.uri_end, RL.host_start, RL.host, RL.host_end, RL.after_host;
      destruct (RL.s_q m); intro E; RL.step_cases E; try discriminate E; injection E as <-; first [exact M|
        cbn; match goal with X : RL.method_of _ = Some _ |- _ => exact (RL.method_of_range _ _ X) end].
  Qed.

  Lemma method_range s : 0 <= RL.s_method (RL.r_st (pl s)) < RL.M64.
  Proof.
    assert (G : forall l k m, 0 <= RL.s_method m < RL.M64 ->
      0 <= RL.s_method (RL.r_st (RL.finish (RL.run s k l m))) < RL.M64).
    { induction l as [|c l IH]; intros k m M; [exact M|]. cbn [RL.run]. pose proof (step_meth s k c m M) as E.
      destruct (RL.step s k m c) as [m'|m'|rc m'] eqn:Es; [exact (IH _ _ E)|cbn [RL.finish RL.r_st]; destruct (RL.s_re m'); exact E|].
      revert Es; unfold RL.step, RL.port_start, RL.port, RL.uri_end, RL.host_start, RL.host, RL.host_end, RL.after_host;
      destruct (RL.s_q m); intro Es; RL.step_cases Es; try discriminate Es; injection Es as <- <-; first [exact M|
        cbn; match goal with X : RL.method_of _ = Some _ |- _ => exact (RL.method_of_range _ _ X) end]. }
    apply G. vm_compute. split; congruence.
  Qed.

  Definition fresh_req : Q.req := Q.mkReq [] RL.fresh 0 0 S.hst0 (-1) 0 (-1) 0.

  (** On every request whose line the parser accepts there is a run
      through one state. *)
  Theorem joint_exists s fs : StreamOk s -> Forall (fun f => LineOk (HA.zline f)) fs -> RL.r_rc (pl s) = RL.NGX_OK ->
    exists out, Q.JRun V Call Disp PCall TgtR KR s (map HA.zline fs) out.
  Proof.
    intros Bs Kf Ok. assert (Vr : exists ver, RL.r_version (pl s) = Some ver).
    { unfold RL.parse in *. destruct (RL.run _ _ _ _) as [? ?|? ?|rc ?] eqn:E; [discriminate Ok|eexists; reflexivity|].
      exfalso. apply RL.run_err_rc in E. cbn in Ok. unfold RL.NGX_OK in Ok. lia. }
    destruct Vr as [ver Vr]. set (m := RL.r_st (pl s)).
    set (q1 := Q.with_line fresh_req s m ver).
    assert (F : Q.Fresh fresh_req) by (split; reflexivity).
    assert (L : Q.LineStep s fresh_req q1) by (exists ver; auto).
    destruct (HK.hostp_total V s (TV s Bs) Ok) as [[|] Ho];
      [|exists Q.RefHost; apply (Q.JHost _ _ _ _ _ _ s _ fresh_req q1 F L); exists false, 0; split; [exact Ho|reflexivity]].
    assert (H : Q.HostStep V q1 (Some (Q.with_srv q1 0))) by (exists true, 0; split; [exact Ho|reflexivity]).
    set (q2 := Q.with_srv q1 0) in *.
    destruct (TT s Bs Ok) as [t Ht].
    destruct (Z_lt_ge_dec ver 1000) as [W|W].
    { exists (Q.Acc09 t). exact (Q.JAcc09 _ _ _ _ _ _ s _ fresh_req q1 q2 t F L W H Ht). }
    apply Z.ge_le in W.
    destruct (lines_answer (map HA.zline fs) S.hst0 (zlines_bytes fs) (proj2 (Forall_map _ _ _) Kf) good0) as [[h|] Ls];
      [|exists Q.RefHand; apply (Q.JHand _ _ _ _ _ _ s _ fresh_req q1 q2 F L W H); exists None, 0; split; [exact Ls|reflexivity]].
    assert (T : Q.HeadStep Call Disp (map HA.zline fs) q2 (Some (Q.with_srv (Q.with_hin q2 h) 1))) by (exists (Some h), 1; split; [exact Ls|reflexivity]).
    set (q3 := Q.with_srv (Q.with_hin q2 h) 1) in *.
    destruct (head_wf fs _ _ T eq_refl) as (_ & G & _). change (Q.rq_hin q3) with h in G.
    pose proof (CL.version_range s ver Vr) as Rv. pose proof (method_range s) as Rm. fold m in Rm.
    destruct (TP (rec_of q3)) as [o Po].
    { unfold Small. cbn. destruct G as [_ G2]. repeat split; lia || apply Rv || apply Rm || apply G2. }
    { reflexivity. }
    set (q4 := Q.with_prh q3 o).
    assert (Pr : Q.PrhStep PCall q3 o q4).
    { exists (rec_of q3). split; [apply rec_of_rec; apply G|]. split; [split; reflexivity|]. split; [exact Po|reflexivity]. }
    destruct (Z.eq_dec (P.out_ret o) P.NGX_OK) as [Oo|Oo];
      [|exists (Q.RefPrh o); exact (Q.JPrh _ _ _ _ _ _ s _ fresh_req q1 q2 q3 o q4 F L W H T Pr Oo)].
    destruct (TK (Q.ka_of q4)) as [k Hk]; [exact Rm|exact (proj2 G)|exact Rv|reflexivity|].
    exists (Q.Acc q4 t o (k =? 0)). exact (Q.JAcc _ _ _ _ _ _ s _ fresh_req q1 q2 q3 o q4 t k F L W H T Pr Oo Ht Hk).
  Qed.

  (** Where the reference accepts, the runs accept, and there is one. *)
  Theorem joint_accepts s fs ver st : StreamOk s -> Forall (fun f => LineOk (HA.zline f)) fs -> RL.r_rc (pl s) = RL.NGX_OK ->
    RL.r_version (pl s) = Some ver -> 1000 <= ver -> D.c_host_ok s (RL.r_st (pl s)) = true -> D.t_handle fs = Some st ->
    P.out_ret (P.spec_process_request_header (D.c_prh_in (RL.s_method (RL.r_st (pl s))) ver st)) = P.NGX_OK ->
    (exists q t o c, Q.JRun V Call Disp PCall TgtR KR s (map HA.zline fs) (Q.Acc q t o c)) /\
    (forall out, Q.JRun V Call Disp PCall TgtR KR s (map HA.zline fs) out -> exists q t o c, out = Q.Acc q t o c).
  Proof.
    intros Bs Kf Ok Vr W Ho Th Po.
    assert (A : forall out, Q.JRun V Call Disp PCall TgtR KR s (map HA.zline fs) out -> exists q t o c, out = Q.Acc q t o c).
    { intros out J. destruct (joint_refines s fs out J) as (ver' & _ & Vr' & E). rewrite Vr in Vr'. injection Vr' as <-.
      destruct out as [| |o|t|q t o c]; [congruence|destruct E as (_ & _ & E); congruence| |destruct E as [E _]; lia|exists q, t, o, c; reflexivity].
      destruct E as (_ & _ & st' & Th' & E1 & E2). rewrite Th in Th'. injection Th' as <-. congruence. }
    split; [|exact A]. destruct (joint_exists s fs Bs Kf Ok) as [out J]. destruct (A out J) as (q & t & o & c & ->). exists q, t, o, c. exact J.
  Qed.
End Joint.

(** ** IV-F11: the lines of the connection model are clean *)

(** What the header caller stores after the request-line caller returned
    NGX_OK: no value ends in a space, none has a NUL.  With
    [IVNgxAgent.value_clean]. *)
Theorem caller_lines w1 c1 k1 c2 : SpecLineCaller.LStar (SpecLineCaller.Cfg w1 0 0 RL.PNull 0 RL.fresh) c1 ->
  RL.r_pos (RL.parse (SpecLineCaller.cbuf c1) (SpecLineCaller.c_pos c1) (SpecLineCaller.c_m c1)) = Some k1 ->
  SpecHeaderCaller.HStar (CallerHandoff.head_start c1 k1) c2 ->
  Forall (fun f => IVNgxAgent.Clean (snd f)) (SpecHeaderCaller.h_fs c2).
Proof.
  intros S1 Pk S2. assert (H0 : 0 <= 0 <= SpecProcessLine.blen w1) by (unfold SpecProcessLine.blen; lia).
  pose proof (SpecLineCaller.inv_star 0 _ c1 (SpecLineCaller.inv_init 0 w1 H0) S1) as (_ & (Rp1 & Rp2 & _) & _).
  assert (Hp : 0 <= SpecLineCaller.c_pos c1 <= Z.of_nat (length (SpecLineCaller.cbuf c1))) by (unfold SpecProcessLine.blen in Rp2; lia).
  destruct (RL.parse_pos (SpecLineCaller.cbuf c1) (SpecLineCaller.c_pos c1) (SpecLineCaller.c_m c1) Hp) as (P1 & _).
  unfold RL.pos_after in P1. rewrite Pk in P1. refine (IVNgxAgent.value_clean _ k1 c2 _ S2). unfold SpecHeaderCaller.blen. lia.
Qed.

(** The same of the lines as the connection model hands them to the
    handlers. *)
Lemma trim_zline f : last (snd f) 0 <> 32 -> last (snd (HA.zline (D.bpair f))) 0 <> 32.
Proof.
  intros H E. apply H. clear H. revert E. unfold HA.zline, D.bpair, D.bs, ReqLineStep.zs. cbn [snd]. rewrite map_map.
  destruct (snd f) as [|z v _] using rev_ind; [discriminate|]. rewrite map_app. cbn [map]. rewrite !last_last.
  unfold D.zb, ReqLineStep.bz. destruct (Byte.of_nat (Z.to_nat z)) as [b|] eqn:B; [|discriminate].
  apply Byte.to_of_nat in B. rewrite B. lia.
Qed.
