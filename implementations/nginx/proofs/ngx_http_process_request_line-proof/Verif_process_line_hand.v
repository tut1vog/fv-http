(** * ngx_http_process_request_line: what it hands to the header handler (CH04)

    [run_headers] says where [Sh]'s buffer and [b->pos] are.  The header
    handler also starts from [r->state]: the line ended with NGX_OK, so the
    parser left [r->state] at sw_start (0), and nothing between the parse
    and the call (process_request_uri, the scheme, the host, the header
    list) writes it.  [run_headers_state]: [r->state] in [Sh] is 0. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk SpecLineCaller.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_proj.

Section Hand.
Variables (t : Z) (rm ra : val) (F : fx) (gv : globals).

Definition hsame (S S' : xs) : Prop := p_state (x_P S') = p_state (x_P S).

Lemma next_st S ver E fin Sh : Next F gv S ver E fin -> In (EvHeaders Sh) E -> hsame S Sh.
Proof.
  intros H Hin. destruct H; cbn [In] in Hin.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[D|[]]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]. injection D as <-. reflexivity.
Qed.

Lemma host_st S m ver E fin Sh : Host F gv S m ver E fin -> In (EvHeaders Sh) E -> hsame S Sh.
Proof.
  intros H Hin. destruct H.
  - eapply next_st; eassumption.
  - exfalso. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + assert (N : nohdr (logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_6))))
        by (apply nohdr_logif; intros ? D; discriminate D).
      exact (N Sh Hin).
    + destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|Hin]; [discriminate D|].
    exact (next_st _ _ _ _ _ H4 Hin).
Qed.

Lemma ok_st S m ver E fin Sh : Ok F gv S m ver E fin -> In (EvHeaders Sh) E -> hsame S Sh.
Proof.
  intros H Hin. destruct H as [rc Hrc | qu pl ux ars E fin HH].
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|Hin]; [discriminate D|].
    pose proof (host_st _ _ _ _ _ _ HH Hin) as E1. unfold hsame in *. rewrite E1.
    unfold schema_set. destruct (s_se m); reflexivity.
Qed.

Theorem run_headers_state S m E fin c Sh : Run t rm ra F gv S m E fin ->
  LRep c S -> c_m c = m -> In (EvHeaders Sh) E -> p_state (x_P Sh) = vl 0.
Proof.
  intros HR Rp Hm Hin.
  destruct (run_proj t rm ra F gv S m E fin HR c Rp Hm) as (c' & Ep & Et & L & -> & NH & La).
  apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [destruct (NH Sh Hin)|].
  destruct La as [E' fin' NH' _ | S1 s o E2 fin' R1 PP Eok HOk | E' _ _ NH' | S1 s E' _ _ _ NH'];
    try destruct (NH' Sh Hin).
  pose proof (ok_st _ _ _ _ _ _ HOk Hin) as Hs. unfold hsame in Hs. rewrite Hs.
  pose proof R1 as (Hcp & Hpl & Hcap & Fr & Hd & Hb & Hsl & Hsub).
  unfold parse_upd. cbn [x_P]. unfold pf_rep. cbn [p_state].
  assert (Er : res_of s (q_pos (x_q S1)) (c_m c') = parse (cbuf c') (c_pos c') (c_m c'))
    by (unfold res_of; rewrite Hb, Hcp; reflexivity).
  rewrite Er.
  assert (Hp : 0 <= c_pos c' <= Z.of_nat (length (cbuf c'))).
  { rewrite Hb. unfold bytes. rewrite length_map, <- Zlength_correct. lia. }
  destruct (parse_pos (cbuf c') (c_pos c') (c_m c') Hp) as (_ & _ & Hok & _).
  destruct (Hok (or_introl Eok)) as (_ & ->). reflexivity.
Qed.

(** From the start of a request, as [run_headers_stream]. *)
Corollary run_headers_stream_state S0 s0 p0 o E fin Sh :
  line_inv S0 s0 p0 PNull fresh o -> q_pos (x_q S0) = p0 ->
  Run t rm ra F gv S0 fresh E fin -> In (EvHeaders Sh) E -> p_state (x_P Sh) = vl 0.
Proof.
  intros LI Hp HR Hin.
  assert (Hd : 0 <= 0 <= blen (bytes s0)) by (unfold blen; lia).
  pose proof (line_inv_rep S0 s0 p0 PNull fresh o (bytes s0) 0 LI Hd eq_refl) as Rp.
  exact (run_headers_state S0 fresh E fin _ Sh HR (ex_intro _ s0 Rp) eq_refl Hin).
Qed.

(** CH03: the state a new request is handed over in.  [line_inv] at the
    start of a request ([PNull], [fresh]) is the buffer holding the bytes
    [s] read so far with [b->pos = p0], the parser fields of [*r] as a fresh
    request has them ([r->state = 0], the pointers NULL, the flags clear),
    and the flags of [c] and [rev].  For the first request of a connection
    [p0 = 0]; a pipelined request starts at the end of the one before. *)
Lemma line_inv_init S s p0 o :
  pre_buffer S -> 0 < x_cap S -> Zlength s = q_last (x_q S) ->
  sublist 0 (Zlength s) (q_cts (x_q S)) = map Vubyte s -> q_pos (x_q S) = p0 ->
  x_P S = pf_rep o (x_st S) (vl 0) (p_ver o) fresh ->
  p_cx o = vi 0 -> p_qu o = vi 0 -> p_pl o = vi 0 -> p_em o = vi 0 ->
  flag (q_err (x_q S)) -> flag (q_rdy (x_q S)) -> flag (q_ts (x_q S)) ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  line_inv S s p0 PNull fresh o.
Proof.
  intros Pb Hc Hl Hs Hp HP H1 H2 H3 H4 F1 F2 F3 Hv.
  pose proof Pb as (Pb1 & Pb2 & _). subst p0.
  unfold line_inv. split; [exact Pb|]. split; [exact Hc|]. split; [exact Hl|]. split; [exact Hs|].
  split.
  { unfold Reach. split; [lia|]. split; [unfold blen, bytes; rewrite length_map, <- Zlength_correct; lia|].
    split; [left; reflexivity|]. unfold seg. rewrite Z.sub_diag. reflexivity. }
  split; [rewrite HP; reflexivity|].
  repeat split; auto.
Qed.

End Hand.
