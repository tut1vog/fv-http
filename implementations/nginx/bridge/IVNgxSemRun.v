(** * IV72, IV77: one request through nginx's functions, by itself

    [IVNgxReqState.JRun] is one request through the stages on one state.
    What it computes is stated here without a reference: from the
    contracts of the single calls ([IVNgxSemCall.Calls]) alone.

    - [sem_fun]: the function of the line, the header lines and the three
      answers that the request does not fix: the lookup of a virtual
      server, [allow_connect] of the server, and the length left in
      [headers_in.server];
    - [run_is_fun]: every run ends with a value of [sem_fun], at answers
      that the configuration allows;
    - [srv_free], [run_det] (IV-F15): with a server found, the length of
      the server name changes nothing but itself; so two runs of one
      request with one value of [allow_connect] end alike up to it;
    - [acc_server]: where the length of an accepted request comes from;
    - [run_good]: the state between the header lines, at every prefix;
    - [run_exists]: where the calls answer, there is a run, in any
      configuration that has a value of [allow_connect] and whose lookup
      can succeed; [model_run]: at the function models.

    No reference parser, no profile, no connection model.  No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Integers.
From NginxFV Require SpecRequestLine SpecProcessLine SpecHeadersIn SpecHostCheck SpecPrhHeader SpecPrhCall SpecKeepalive SpecTarget SpecHost SpecConnType.
From FvNgxBridge Require Import IVNgxSemCall.
From FvNgxBridge Require IVNgxReqState.
Import ListNotations.
Local Open Scope Z_scope.

Module Q := FvNgxBridge.IVNgxReqState.

Local Abbreviation pl s := (RL.parse s 0 RL.fresh).

(** ** The function *)

Definition fresh_req : Q.req := Q.mkReq [] RL.fresh 0 0 S.hst0 (-1) 0 (-1) 0.

(** The Host check of the request line: no host, or an accepted one. *)
Definition host_okb (s : list Z) (m : RL.st) : bool :=
  match RL.s_hs m, RL.s_he m with
  | RL.PAt a, RL.PAt e => match SpecHost.host_model (SpecProcessLine.seg s a e) with Some _ => true | None => false end
  | _, _ => true
  end.

(** One header line, all header lines. *)
Definition line_fun (on : S.guard -> bool) (l : S.line) (h : S.hst) : option S.hst :=
  match S.lookup on (S.key l) with None => Some h | Some (k, f) => S.call_fun 1001 k f l h end.
Fixpoint lines_fun (on : S.guard -> bool) (ls : list S.line) (h : S.hst) : option S.hst :=
  match ls with [] => Some h | l :: ls => match line_fun on l h with None => None | Some h' => lines_fun on ls h' end end.

Lemma lines_cons on l ls h : lines_fun on (l :: ls) h = match line_fun on l h with None => None | Some h' => lines_fun on ls h' end.
Proof. reflexivity. Qed.

(** The record of the header processing in the state [q], with the answers
    [vs] of the lookup and [a] of the configuration. *)
Definition rec_of (q : Q.req) (vs : bool) (a : Z) : P.prh_in :=
  let v f := option_map (fun l : S.line => map Byte.repr (snd l)) (hd_error (S.slots (Q.rq_hin q) f)) in
  P.mkPrhIn (Q.rq_srv q) vs (match S.slots (Q.rq_hin q) "host"%string with [] => false | _ => true end) (Q.rq_ver q)
    (v "content_length"%string) (Q.rq_cl q) (v "transfer_encoding"%string) (Q.rq_ch q) (S.ctype (Q.rq_hin q))
    (v "keep_alive"%string) (Q.rq_ka q) (Q.rq_method q) a.

(** The state at the header processing, for the parser's result [m],
    [ver], the handlers' state [h] and the server name's length [n]. *)
Definition at_prh (s : list Z) (m : RL.st) (ver n : Z) (h : S.hst) : Q.req :=
  Q.with_srv (Q.with_hin (Q.with_line fresh_req s m ver) h) n.

Definition sem_fun (on : S.guard -> bool) (vs : bool) (a n : Z) (s : list Z) (ls : list S.line) : option Q.jout :=
  let r := RL.parse s 0 RL.fresh in
  match RL.r_version r with
  | Some ver =>
      if RL.r_rc r =? RL.NGX_OK then Some (
        if negb (host_okb s (RL.r_st r)) then Q.RefHost
        else if ver <? 1000 then Q.Acc09 (ST.target_history s)
        else match lines_fun on ls S.hst0 with
        | None => Q.RefHand
        | Some h =>
            let q := at_prh s (RL.r_st r) ver n h in
            let o := P.spec_process_request_header (rec_of q vs a) in
            if P.out_ret o =? P.NGX_OK
            then Q.Acc (Q.with_prh q o) (ST.target_history s) o (K.handler_keepalive (Q.ka_of (Q.with_prh q o)) =? 0)
            else Q.RefPrh o
        end)
      else None
  | None => None
  end.

(** ** The record is the state's *)

Lemma repr_bytes b : map Byte.repr (Q.mem_bytes b) = b.
Proof. unfold Q.mem_bytes. rewrite map_map. rewrite <- (map_id b) at 2. apply map_ext. exact Byte.repr_unsigned. Qed.

Lemma value_of h f o : option_map Q.mem_bytes o = Q.first h f -> o = option_map (fun l : S.line => map Byte.repr (snd l)) (hd_error (S.slots h f)).
Proof.
  unfold Q.first. destruct o as [b|], (hd_error (S.slots h f)) as [l|]; try discriminate; [|reflexivity].
  cbn [option_map]. injection 1 as E. rewrite <- E, repr_bytes. reflexivity.
Qed.

(** Nothing of the record is free but the two answers. *)
Theorem rec_det q x : Q.Rec q x -> x = rec_of q (P.in_vs_ok x) (P.in_allow_connect x).
Proof.
  intros [R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11]. apply value_of in R4, R6, R9. unfold rec_of. rewrite <- R1, <- R2, <- R3, <- R4, <- R5, <- R6, <- R7, <- R8, <- R9, <- R10, <- R11.
  destruct x; reflexivity.
Qed.

(** ** The state between the header lines *)

Definition bytes_line (l : S.line) : Prop := Forall (fun z => 0 <= z < 256) (snd l).
Definition Good (h : S.hst) : Prop := (forall f, Forall bytes_line (S.slots h f)) /\ 0 <= S.ctype h <= 2.

Lemma good0 : Good S.hst0.
Proof. split; [intros f; constructor|cbn; lia]. Qed.

Lemma good_set h f ls ct g : Good h -> Forall bytes_line ls -> 0 <= ct <= 2 -> Good (S.mkHst (S.set_slot h f ls) ct g).
Proof.
  intros [G _] L C. split; [|exact C]. intros f'. cbn [S.slots]. unfold S.set_slot. destruct (String.eqb f' f); [exact L|apply G].
Qed.

Lemma conn_type_range v k : SpecConnType.conn_type v = Some k -> 0 <= k <= 2.
Proof.
  unfold SpecConnType.conn_type. destruct (SpecConnType.has_ci _ _); [injection 1 as <-; lia|].
  destruct (SpecConnType.has_ci _ _); [injection 1 as <-; lia|discriminate].
Qed.

Lemma good_call ver h f l s s' : Good s -> bytes_line l -> S.call_fun ver h f l s = Some s' -> Good s'.
Proof.
  intros G L H. pose proof G as [G1 G2].
  assert (App : forall g, Forall bytes_line (S.slots s g ++ [l])) by (intros g; apply Forall_app; split; [apply G1|repeat constructor; exact L]).
  assert (One : Forall bytes_line [l]) by (repeat constructor; exact L).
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

Lemma good_line on l h h' : Good h -> bytes_line l -> line_fun on l h = Some h' -> Good h'.
Proof.
  intros G L. unfold line_fun. destruct (S.lookup on (S.key l)) as [[k f]|]; [apply good_call; assumption|injection 1 as <-; exact G].
Qed.

Lemma good_lines on ls : forall h h', Good h -> Forall bytes_line ls -> lines_fun on ls h = Some h' -> Good h'.
Proof.
  induction ls as [|l ls IH]; intros h h' G B E; [injection E as <-; exact G|]. rewrite lines_cons in E.
  inversion B as [|? ? Bl Bs]; subst. destruct (line_fun on l h) as [h1|] eqn:E1; [|discriminate].
  exact (IH h1 h' (good_line on l h h1 G Bl E1) Bs E).
Qed.

Section Run.
  Variable on : S.guard -> bool.
  Variable C : Q.conf.
  Variable Srv : Q.srvR.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.

  Local Abbreviation JRun := (Q.JRun C Srv V Call Disp PCall TgtR KR).

  (** ** The stages are functions *)

  Section Handlers.
  Hypothesis HC : HandlerContracts on Call Disp.

  Lemma handle_is_fun l h o : S.Handle1 Call Disp l h o -> o = line_fun on l h.
  Proof.
    intros (x & D & H). apply (hc_dispatch _ _ _ HC) in D. unfold line_fun. rewrite <- D. destruct x as [[k f]|]; [|exact H]. destruct k.
    - exact (hc_host _ _ _ HC _ _ _ _ H).
    - exact (hc_connection _ _ _ HC _ _ _ _ H).
    - destruct (hc_proxy_connection _ _ _ HC _ _ _ _ H) as (ver & W & ->). cbn [S.call_fun]. unfold S.call_proxy_connection.
      destruct (Z.leb_spec 2000 ver); [lia|reflexivity].
    - exact (hc_unique _ _ _ HC _ _ _ _ H).
    - exact (hc_user_agent _ _ _ HC _ _ _ _ H).
    - exact (hc_line _ _ _ HC _ _ _ _ H).
  Qed.

  Theorem lines_are_fun ls h o : S.Lines Call Disp ls h o -> o = lines_fun on ls h.
  Proof.
    induction 1 as [h|l ls h H|l ls h h' o H _ IH]; [reflexivity| |]; rewrite lines_cons, <- (handle_is_fun _ _ _ H); [reflexivity|exact IH].
  Qed.

  (** ** After any accepted prefix of the header lines *)

  Theorem run_good ls q q' : Q.HeadStep Srv Call Disp ls q (Some q') -> Q.rq_hin q = S.hst0 -> Forall bytes_line ls ->
    Good (Q.rq_hin q') /\ lines_fun on ls S.hst0 = Some (Q.rq_hin q').
  Proof.
    intros (o & n & H & _ & E) F B. destruct o as [h|]; [|discriminate E]. injection E as ->. rewrite F in H. cbn [Q.with_srv Q.with_hin Q.rq_hin].
    apply lines_are_fun in H. split; [exact (good_lines on ls _ _ good0 B (eq_sym H))|exact (eq_sym H)].
  Qed.
  End Handlers.

  Section Contracts.
  Hypothesis CS : Calls on V Call Disp PCall TgtR KR.

  Lemma host_is_fun s m b : HK.HostP V s m b -> b = host_okb s m.
  Proof.
    intros [[N|N]|hs he b' H1 H2 _ _ H3]; unfold host_okb.
    - rewrite N. reflexivity.
    - rewrite N. destruct (RL.s_hs m); reflexivity.
    - rewrite H1, H2. exact (cs_host _ _ _ _ _ _ _ CS _ _ H3).
  Qed.

  Lemma fresh_line q s m ver : Q.Fresh q -> Q.with_line q s m ver = Q.with_line fresh_req s m ver.
  Proof. intros [F1 F2 F3 F4 F5 F6]. unfold Q.with_line. now rewrite F1, F2, F3, F4, F5, F6. Qed.

  Lemma prh_is_fun (HP : SpecPrhCall.PrhCallC PCall) q o q' : Q.PrhStep C PCall q o q' ->
    exists vs a, (Q.rq_srv q = 0 -> Q.cf_lookup C vs) /\ (Q.rq_method q = P.NGX_HTTP_CONNECT -> Q.cf_connect C a) /\
      o = P.spec_process_request_header (rec_of q vs a) /\ q' = Q.with_prh q o.
  Proof.
    intros (x & R & [E1 E2] & Pc & Eq). exists (P.in_vs_ok x), (P.in_allow_connect x).
    split; [intros N; apply E1; rewrite (Q.rc_srv _ _ R); exact N|]. split; [intros M; apply E2; rewrite (Q.rc_method _ _ R); exact M|].
    split; [rewrite <- (rec_det _ _ R); exact (HP _ _ Pc)|exact Eq].
  Qed.

  (** What the configuration allows, where the request gets that far. *)
  Definition Asked (out : Q.jout) (m : RL.st) (vs : bool) (a n : Z) : Prop :=
    match out with
    | Q.RefPrh _ | Q.Acc _ _ _ _ => (n = 0 -> Q.cf_lookup C vs) /\ (RL.s_method m = P.NGX_HTTP_CONNECT -> Q.cf_connect C a)
    | _ => True
    end.

  (** IV72: a run is a value of the function. *)
  Theorem run_is_fun s ls out : JRun s ls out ->
    exists vs a n, sem_fun on vs a n s ls = Some out /\ Asked out (RL.r_st (pl s)) vs a n.
  Proof.
    pose proof (cs_target _ _ _ _ _ _ _ CS) as HT. pose proof (cs_prh _ _ _ _ _ _ _ CS) as HP. pose proof (cs_keep _ _ _ _ _ _ _ CS) as HK'.
    intros J. unfold sem_fun.
    destruct J as [q0 q1 F L H|q0 q1 q2 t F L W H Tg|q0 q1 q2 F L W H T|q0 q1 q2 q3 o q4 F L W H T Pr O|q0 q1 q2 q3 o q4 t k F L W H T Pr O Tg Kr];
      destruct L as (ver & Rc & Vr & ->); rewrite (fresh_line _ _ _ _ F) in *; clear F q0; rewrite Rc, Vr, Z.eqb_refl;
      destruct H as (b & n1 & Ho & _ & E); apply host_is_fun in Ho; cbn [Q.with_line Q.rq_line Q.rq_p] in Ho; rewrite <- Ho;
      destruct b; try discriminate E; try (injection E as ->); cbn [negb].
    - exists true, 0, 0. split; [reflexivity|exact I].
    - exists true, 0, 0. split; [|exact I]. cbn [Q.with_line Q.rq_ver] in W. destruct (Z.ltb_spec ver 1000); [|lia].
      cbn in Tg. rewrite <- (ST.target_hist _ _ (HT _ _ Tg)). reflexivity.
    - exists true, 0, 0. split; [|exact I]. cbn [Q.with_line Q.rq_ver] in W. destruct (Z.ltb_spec ver 1000); [lia|].
      destruct T as (o' & n & Ls & _ & E). destruct o' as [h|]; [discriminate E|]. apply (lines_are_fun (cs_hand _ _ _ _ _ _ _ CS)) in Ls. cbn in Ls. rewrite <- Ls. reflexivity.
    - cbn [Q.with_line Q.rq_ver] in W. destruct (Z.ltb_spec ver 1000); [lia|].
      destruct T as (o' & n & Ls & _ & E). destruct o' as [h|]; [|discriminate E]. injection E as ->. apply (lines_are_fun (cs_hand _ _ _ _ _ _ _ CS)) in Ls. cbn in Ls. rewrite <- Ls.
      destruct (prh_is_fun HP _ _ _ Pr) as (vs & a & E1 & E2 & -> & _). exists vs, a, n.
      change (P.out_ret (P.spec_process_request_header (rec_of (at_prh s (RL.r_st (RL.parse s 0 RL.fresh)) ver n h) vs a)) <> P.NGX_OK) in O.
      split; [cbv zeta; rewrite (proj2 (Z.eqb_neq _ _) O); reflexivity|]. exact (conj E1 E2).
    - cbn [Q.with_line Q.rq_ver] in W. destruct (Z.ltb_spec ver 1000); [lia|].
      destruct T as (o' & n & Ls & _ & E). destruct o' as [h|]; [|discriminate E]. injection E as ->. apply (lines_are_fun (cs_hand _ _ _ _ _ _ _ CS)) in Ls. cbn in Ls. rewrite <- Ls.
      destruct (prh_is_fun HP _ _ _ Pr) as (vs & a & E1 & E2 & -> & ->). exists vs, a, n. apply HK' in Kr. subst k.
      change (P.out_ret (P.spec_process_request_header (rec_of (at_prh s (RL.r_st (RL.parse s 0 RL.fresh)) ver n h) vs a)) = P.NGX_OK) in O.
      cbn [Q.with_prh Q.with_srv Q.with_hin Q.with_line Q.rq_line] in Tg.
      split; [cbv zeta; rewrite O, Z.eqb_refl, <- (ST.target_hist _ _ (HT _ _ Tg)); reflexivity|]. exact (conj E1 E2).
  Qed.

  End Contracts.

  (** ** IV-F15: the server name of an accepted request *)

  Theorem acc_server s ls q t o c : JRun s ls (Q.Acc q t o c) ->
    exists ver n1, RL.r_version (pl s) = Some ver /\
      let q1 := Q.with_line fresh_req s (RL.r_st (pl s)) ver in
      Q.sv_line Srv q1 n1 /\ Q.sv_head Srv (Q.with_hin (Q.with_srv q1 n1) (Q.rq_hin q)) (Q.rq_srv q).
  Proof.
    intros J. inversion J as [| | | |q0 q1 q2 q3 o' q4 t' k F L W H T Pr O Tg Kr]; subst.
    destruct L as (ver & _ & Vr & ->). rewrite (fresh_line _ _ _ _ F) in *. destruct H as (b & n1 & _ & Sl & E). destruct b; [|discriminate E]. injection E as ->.
    destruct T as (o' & n & _ & Sh & E). destruct o' as [h|]; [|discriminate E]. injection E as ->. destruct Pr as (x & _ & _ & _ & ->).
    exists ver, n1. split; [exact Vr|]. split; [exact (Sl eq_refl)|exact (Sh h eq_refl)].
  Qed.

  (** ** There is a run *)

  (** The calls answer, where they are called with the values that such a
      request has.  Nothing is said of what they answer.  [StreamOk]: what
      they ask of the line; [LineOk]: of a header line, besides byte
      values (for nginx's handlers, that the value does not end in a
      space: [IVNgxAgent.value_clean]). *)
  Hypothesis CS : Calls on V Call Disp PCall TgtR KR.
  Variable StreamOk : list Z -> Prop.
  Variable LineOk : S.line -> Prop.
  Definition Small (x : P.prh_in) : Prop :=
    0 <= P.in_server_len x < RL.M64 /\ 0 <= P.in_http_version x < 2000 /\ P.in_content_length_n x = -1 /\ P.in_chunked x = 0 /\
    0 <= P.in_connection_type x <= 2 /\ P.in_keep_alive_n x = -1 /\ 0 <= P.in_method x < RL.M64.
  Hypothesis TV : forall s, StreamOk s -> HK.HostTotal V s.
  Hypothesis TC : forall h f l s, Good s -> bytes_line l -> LineOk l -> exists o, Call h f l s o.
  Hypothesis TD : forall k, exists x, Disp k x.
  Hypothesis TP : forall x, Small x -> P.in_vs_ok x = true -> exists o, PCall x o.
  Hypothesis TT : forall s, StreamOk s -> RL.r_rc (pl s) = RL.NGX_OK -> exists t, TgtR s t.
  Hypothesis TK : forall i, 0 <= K.ka_method i < RL.M64 -> 0 <= K.ka_ctype i <= 2 -> 0 <= K.ka_version i < 2000 -> K.ka_old i = 0 ->
    exists k, KR i k.
  (** The configuration: the lookup can succeed, and [allow_connect] has a
      value; the rule for the server name leaves some length. *)
  Hypothesis CL : Q.cf_lookup C true.
  Hypothesis CC : exists a, Q.cf_connect C a.
  Hypothesis SL : forall q, exists n, Q.sv_line Srv q n.
  Hypothesis SH : forall q, exists n, 0 <= n < RL.M64 /\ Q.sv_head Srv q n.

  Lemma lines_answer ls : forall h, Forall bytes_line ls -> Forall LineOk ls -> Good h -> exists o, S.Lines Call Disp ls h o.
  Proof.
    induction ls as [|l ls IH]; intros h B K G; [eexists; constructor|]. inversion B as [|? ? Bl Bs]; inversion K as [|? ? Kl Ks]; subst.
    assert (E : exists o, S.Handle1 Call Disp l h o).
    { destruct (TD (S.key l)) as [[[k f]|] X].
      - destruct (TC k f l h G Bl Kl) as [o Ho]. exists o. exists (Some (k, f)). split; assumption.
      - exists (Some h). exists None. split; [exact X|reflexivity]. }
    destruct E as [[h'|] E]; [|exists None; constructor; exact E].
    destruct (IH h' Bs Ks) as [o Ho]; [|exists o; econstructor; eassumption].
    exact (good_line on l h h' G Bl (eq_sym (handle_is_fun (cs_hand _ _ _ _ _ _ _ CS) _ _ _ E))).
  Qed.

  Lemma rec_of_rec q vs a : (forall f, Forall bytes_line (S.slots (Q.rq_hin q) f)) -> Q.Rec q (rec_of q vs a).
  Proof.
    intros B.
    assert (V' : forall f, option_map Q.mem_bytes (option_map (fun l : S.line => map Byte.repr (snd l)) (hd_error (S.slots (Q.rq_hin q) f))) =
      Q.first (Q.rq_hin q) f).
    { intros f. unfold Q.first. specialize (B f). destruct (S.slots (Q.rq_hin q) f) as [|l ls]; [reflexivity|]. inversion B as [|? ? Bl _]; subst.
      cbn [hd_error option_map]. f_equal. unfold Q.mem_bytes. rewrite map_map. rewrite <- (map_id (snd l)) at 2.
      apply map_ext_in. intros x Hx. apply Byte.unsigned_repr. pose proof (proj1 (Forall_forall _ _) Bl x Hx) as R.
      change Byte.max_unsigned with 255. cbv beta in R. lia. }
    split; cbn; auto.
  Qed.

  (** On every request whose line the parser accepts there is a run
      through one state. *)
  Theorem run_exists s ls : StreamOk s -> Forall bytes_line ls -> Forall LineOk ls -> RL.r_rc (pl s) = RL.NGX_OK -> exists out, JRun s ls out.
  Proof.
    intros Bs Bl Kf Ok. assert (Vr : exists ver, RL.r_version (pl s) = Some ver).
    { unfold RL.parse in *. destruct (RL.run _ _ _ _) as [? ?|? ?|rc ?] eqn:E; [discriminate Ok|eexists; reflexivity|].
      exfalso. apply RL.run_err_rc in E. cbn in Ok. unfold RL.NGX_OK in Ok. lia. }
    destruct Vr as [ver Vr]. set (m := RL.r_st (pl s)).
    set (q1 := Q.with_line fresh_req s m ver).
    assert (F : Q.Fresh fresh_req) by (split; reflexivity).
    assert (L : Q.LineStep s fresh_req q1) by (exists ver; auto).
    destruct (SL q1) as [n1 Hn1].
    destruct (HK.hostp_total V s (TV s Bs) Ok) as [[|] Ho];
      [|exists Q.RefHost; apply (Q.JHost _ _ _ _ _ _ _ _ s _ fresh_req q1 F L); exists false, 0; split; [exact Ho|split; [discriminate|reflexivity]]].
    assert (H : Q.HostStep Srv V q1 (Some (Q.with_srv q1 n1))) by (exists true, n1; split; [exact Ho|split; [intros _; exact Hn1|reflexivity]]).
    set (q2 := Q.with_srv q1 n1) in *.
    destruct (TT s Bs Ok) as [t Ht].
    destruct (Z_lt_ge_dec ver 1000) as [W|W].
    { exists (Q.Acc09 t). exact (Q.JAcc09 _ _ _ _ _ _ _ _ s _ fresh_req q1 q2 t F L W H Ht). }
    apply Z.ge_le in W.
    destruct (lines_answer ls S.hst0 Bl Kf good0) as [[h|] Ls];
      [|exists Q.RefHand; apply (Q.JHand _ _ _ _ _ _ _ _ s _ fresh_req q1 q2 F L W H); exists None, 0; split; [exact Ls|split; [discriminate|reflexivity]]].
    destruct (SH (Q.with_hin q2 h)) as (n2 & Rn & Hn2).
    assert (T : Q.HeadStep Srv Call Disp ls q2 (Some (Q.with_srv (Q.with_hin q2 h) n2))).
    { exists (Some h), n2. split; [exact Ls|]. split; [intros h' E; injection E as <-; exact Hn2|reflexivity]. }
    set (q3 := Q.with_srv (Q.with_hin q2 h) n2) in *.
    destruct (run_good (cs_hand _ _ _ _ _ _ _ CS) ls _ _ T eq_refl Bl) as [G _]. change (Q.rq_hin q3) with h in G.
    pose proof (version_range s ver Vr) as Rv. pose proof (method_range s) as Rm. fold m in Rm.
    destruct CC as [a Ca].
    destruct (TP (rec_of q3 true a)) as [o Po].
    { unfold Small. cbn. destruct G as [_ G2]. repeat split; lia || apply Rn || apply Rv || apply Rm || apply G2. }
    { reflexivity. }
    set (q4 := Q.with_prh q3 o).
    assert (Pr : Q.PrhStep C PCall q3 o q4).
    { exists (rec_of q3 true a). split; [apply rec_of_rec; apply G|]. split; [split; intros _; [exact CL|exact Ca]|]. split; [exact Po|reflexivity]. }
    destruct (Z.eq_dec (P.out_ret o) P.NGX_OK) as [Oo|Oo];
      [|exists (Q.RefPrh o); exact (Q.JPrh _ _ _ _ _ _ _ _ s _ fresh_req q1 q2 q3 o q4 F L W H T Pr Oo)].
    destruct (TK (Q.ka_of q4)) as [k Hk]; [exact Rm|exact (proj2 G)|exact Rv|reflexivity|].
    exists (Q.Acc q4 t o (k =? 0)). exact (Q.JAcc _ _ _ _ _ _ _ _ s _ fresh_req q1 q2 q3 o q4 t k F L W H T Pr Oo Ht Hk).
  Qed.
End Run.

(** ** IV-F15: the length of the server name is free, and only it *)

(** An answer without the event of the lookup. *)
Definition erase (o : P.prh_out) : P.prh_out :=
  P.mkPrhOut (P.out_ret o) (P.out_content_length_n o) (P.out_chunked o) (P.out_keep_alive_n o)
    (filter SpecPrhCall.is_fin (P.out_events o)).

Definition blur (j : Q.jout) : Q.jout :=
  match j with
  | Q.RefPrh o => Q.RefPrh (erase o)
  | Q.Acc q t o c => Q.Acc (Q.with_srv q 0) t (erase o) c
  | j => j
  end.

Lemma spec_srv n vs hh ver cl cln te ch ct ka kan me a : (n = 0 -> vs = true) ->
  erase (P.spec_process_request_header (P.mkPrhIn n vs hh ver cl cln te ch ct ka kan me a)) =
  erase (P.spec_process_request_header (P.mkPrhIn 0 true hh ver cl cln te ch ct ka kan me a)).
Proof.
  intros H. unfold P.spec_process_request_header.
  cbn [P.in_server_len P.in_vs_ok P.in_has_host P.in_http_version P.in_content_length P.in_content_length_n P.in_transfer_encoding P.in_chunked
    P.in_connection_type P.in_keep_alive P.in_keep_alive_n P.in_method P.in_allow_connect].
  assert (E1 : ((n =? 0) && negb vs)%bool = false).
  { destruct (Z.eqb_spec n 0) as [E|E]; [rewrite (H E)|]; reflexivity. }
  rewrite E1. cbn [Z.eqb negb andb].
  assert (F : forall l, filter SpecPrhCall.is_fin ((if n =? 0 then [P.EvSetVirtualServer vs] else []) ++ l) = filter SpecPrhCall.is_fin l).
  { intros l. destruct (n =? 0); reflexivity. }
  assert (F0 : filter SpecPrhCall.is_fin (if n =? 0 then [P.EvSetVirtualServer vs] else []) = []).
  { destruct (n =? 0); reflexivity. }
  set (ev := if n =? 0 then [P.EvSetVirtualServer vs] else []) in *. clearbody ev. clear E1.
  repeat match goal with |- context [match ?b with _ => _ end] =>
    lazymatch b with context [match _ with _ => _ end] => fail | _ => destruct b end end;
  unfold erase; cbn [P.out_ret P.out_content_length_n P.out_chunked P.out_keep_alive_n P.out_events]; rewrite ?F, ?F0; reflexivity.
Qed.

(** [allow_connect] is read for a CONNECT only. *)
Lemma spec_connect n vs hh ver cl cln te ch ct ka kan me a a' : me <> P.NGX_HTTP_CONNECT ->
  P.spec_process_request_header (P.mkPrhIn n vs hh ver cl cln te ch ct ka kan me a) =
  P.spec_process_request_header (P.mkPrhIn n vs hh ver cl cln te ch ct ka kan me a').
Proof.
  intros M. unfold P.spec_process_request_header.
  cbn [P.in_server_len P.in_vs_ok P.in_has_host P.in_http_version P.in_content_length P.in_content_length_n P.in_transfer_encoding P.in_chunked
    P.in_connection_type P.in_keep_alive P.in_keep_alive_n P.in_method P.in_allow_connect].
  rewrite (proj2 (Z.eqb_neq _ _) M). reflexivity.
Qed.

Lemma prh_srv q vs a : (Q.rq_srv q = 0 -> vs = true) ->
  erase (P.spec_process_request_header (rec_of q vs a)) = erase (P.spec_process_request_header (rec_of (Q.with_srv q 0) true a)).
Proof. intros H. exact (spec_srv _ _ _ _ _ _ _ _ _ _ _ _ _ H). Qed.

Theorem srv_free on vs a n s ls : (n = 0 -> vs = true) ->
  option_map blur (sem_fun on vs a n s ls) = option_map blur (sem_fun on true a 0 s ls).
Proof.
  intros H. unfold sem_fun. destruct (RL.r_version _) as [ver|]; [|reflexivity]. destruct (_ =? RL.NGX_OK); [|reflexivity].
  destruct (negb _); [reflexivity|]. destruct (ver <? 1000); [reflexivity|]. destruct (lines_fun on ls S.hst0) as [h|]; [|reflexivity].
  cbv zeta. set (q := at_prh s _ ver n h). set (q0 := at_prh s _ ver 0 h).
  pose proof (prh_srv q vs a H) as E. change (Q.with_srv q 0) with q0 in E.
  set (o := P.spec_process_request_header (rec_of q vs a)) in *. set (o' := P.spec_process_request_header (rec_of q0 true a)) in *.
  assert (R : P.out_ret o = P.out_ret o') by exact (f_equal P.out_ret E).
  assert (R1 : P.out_content_length_n o = P.out_content_length_n o') by exact (f_equal P.out_content_length_n E).
  assert (R2 : P.out_chunked o = P.out_chunked o') by exact (f_equal P.out_chunked E).
  assert (R3 : P.out_keep_alive_n o = P.out_keep_alive_n o') by exact (f_equal P.out_keep_alive_n E).
  rewrite R. destruct (_ =? P.NGX_OK); cbn [option_map blur]; [|rewrite E; reflexivity].
  rewrite E. do 2 f_equal. unfold Q.with_prh, Q.with_srv. rewrite R1, R2, R3. reflexivity.
Qed.

(** Up to the header processing the answers do not matter. *)
Lemma same_stage on s ls vs a n vs' a' n' x y : sem_fun on vs a n s ls = Some x -> sem_fun on vs' a' n' s ls = Some y ->
  match x with Q.RefPrh _ | Q.Acc _ _ _ _ => match y with Q.RefPrh _ | Q.Acc _ _ _ _ => True | _ => False end | _ => x = y end.
Proof.
  unfold sem_fun. destruct (RL.r_version _) as [ver|]; [|discriminate]. destruct (_ =? RL.NGX_OK); [|discriminate].
  destruct (negb _); [intros A B; injection A as <-; injection B as <-; reflexivity|].
  destruct (ver <? 1000); [intros A B; injection A as <-; injection B as <-; reflexivity|].
  destruct (lines_fun on ls S.hst0); [|intros A B; injection A as <-; injection B as <-; reflexivity].
  cbv zeta. intros A B. injection A as <-. injection B as <-. destruct (_ =? _); destruct (_ =? _); exact I.
Qed.

(** Two runs of one request, in a configuration where a server is found
    and [allow_connect] has one value: the same end, up to the length of
    the server name. *)
Theorem run_det on C Srv V Call Disp PCall TgtR KR s ls out out' : Calls on V Call Disp PCall TgtR KR ->
  (forall b, Q.cf_lookup C b -> b = true) -> (forall a a', Q.cf_connect C a -> Q.cf_connect C a' -> a = a') ->
  Q.JRun C Srv V Call Disp PCall TgtR KR s ls out -> Q.JRun C Srv V Call Disp PCall TgtR KR s ls out' -> blur out = blur out'.
Proof.
  intros CS CL CC J J'. destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J) as (vs & a & n & E & A).
  destruct (run_is_fun _ _ _ _ _ _ _ _ _ CS _ _ _ J') as (vs' & a' & n' & E' & A').
  pose proof (same_stage _ _ _ _ _ _ _ _ _ _ _ E E') as G1.
  assert (Main : (n = 0 -> Q.cf_lookup C vs) /\ (RL.s_method (RL.r_st (pl s)) = P.NGX_HTTP_CONNECT -> Q.cf_connect C a) ->
    (n' = 0 -> Q.cf_lookup C vs') /\ (RL.s_method (RL.r_st (pl s)) = P.NGX_HTTP_CONNECT -> Q.cf_connect C a') -> blur out = blur out').
  { intros [A1 A2] [B1 B2]. pose proof (srv_free on vs a n s ls (fun N => CL _ (A1 N))) as F1.
    pose proof (srv_free on vs' a' n' s ls (fun N => CL _ (B1 N))) as F2. rewrite E in F1. rewrite E' in F2. cbn [option_map] in F1, F2.
    destruct (Z.eq_dec (RL.s_method (RL.r_st (pl s))) P.NGX_HTTP_CONNECT) as [M|M].
    - rewrite (CC a a' (A2 M) (B2 M)) in F1. congruence.
    - enough (X : sem_fun on true a 0 s ls = sem_fun on true a' 0 s ls) by congruence.
      unfold sem_fun. destruct (RL.r_version _) as [ver|]; [|reflexivity]. destruct (lines_fun on ls S.hst0) as [h|]; [|reflexivity].
      cbv zeta. enough (X : P.spec_process_request_header (rec_of (at_prh s (RL.r_st (pl s)) ver 0 h) true a) =
        P.spec_process_request_header (rec_of (at_prh s (RL.r_st (pl s)) ver 0 h) true a')) by (rewrite X; reflexivity).
      exact (spec_connect _ _ _ _ _ _ _ _ _ _ _ _ a a' M). }
  destruct out, out'; cbn [Asked] in A, A'; try contradiction G1; try discriminate G1; try exact (f_equal blur G1); exact (Main A A').
Qed.

(** ** Not empty *)

Definition no_mod (_ : S.guard) : bool := false.
Definition gT : SpecHash.table S.target := S.one_bucket no_mod.

(** At the function models: a run for every line of bytes that the parser
    accepts and every list of header lines, in the default configuration
    and with [allow_connect on]. *)
Theorem model_run C s ls : Q.cf_lookup C true -> (exists a, Q.cf_connect C a) ->
  Forall ST.isb s -> Forall bytes_line ls -> RL.r_rc (pl s) = RL.NGX_OK ->
  exists out, Q.JRun C Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep s ls out.
Proof.
  intros CL CC Bs Bl Ok.
  apply (run_exists no_mod C Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep (g_calls no_mod gT (S.run_table_exists no_mod))
    (Forall ST.isb) (fun _ => True)); try assumption.
  - intros s' _ i j. eexists. reflexivity.
  - intros h f l h' _ _ _. eexists. reflexivity.
  - intros k. eexists. reflexivity.
  - intros x _ _. eexists. reflexivity.
  - intros s' B R. eexists. exact (ST.target_total s' B R).
  - intros i _ _ _ _. eexists. reflexivity.
  - intros q. exists 0. exact I.
  - intros q. exists 0. split; [unfold RL.M64; lia|exact I].
  - apply Forall_forall. intros l _. exact I.
Qed.
