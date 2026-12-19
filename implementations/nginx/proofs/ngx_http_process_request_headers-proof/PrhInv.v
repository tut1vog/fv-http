(** * ngx_http_process_request_headers: the loop's assertions and its parts

    [INV]: at the head of [for (;;)]; [MIDA]: before the parser runs;
    [BRK]: after the loop.  The parts of the loop body as statements, for
    the lemmas of [Verif_prh_*.v]. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
Local Open Scope logic.

Section Asserts.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname) (tmo : Z).

Definition FRAME : list mpred :=
  [data_at (g_sh G) tev (g_c G, vi tmo) (g_rev G); frame_rep P G].

Definition loc (a : bool) : list localdef :=
  [temp _rc (vl (if a then NGX_AGAIN else NGX_OK)); temp _r (g_r G); temp _c (g_c G);
   temp _cmcf (g_cmcf G); gvars (g_gv G)].

Definition INV : environ -> mpred :=
  EX its : list itr, EX S : rs, EX a : bool, EX k : Z,
  PROPx [chain G S0 true its (RNext a S); sinv S; cf_ok G (s_cf S);
         a = false -> 0 < b_last (s_buf S); stale_ok G S; hinv S]
  (LOCALx (loc a)
  (SEPx (FRAME ++ [conn_rep G; req_mem P G S k; srv_rep G (s_cf S);
                   ghost_var gsh1 (l ++ evs_of its) g; RW P g]))).

(** Before the parser: phase A ran (or not, if [rc == NGX_OK]). *)
Definition MIDA : environ -> mpred :=
  EX its : list itr, EX S : rs, EX a : bool, EX e1 : list ev, EX S2 : rs, EX k : Z,
  PROPx [chain G S0 true its (RNext a S);
         if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S;
         sinv S2; cf_ok G (s_cf S2); 0 < b_last (s_buf S2); stale_ok G S2; hinv S2]
  (LOCALx (loc a)
  (SEPx (FRAME ++ [conn_rep G; req_mem P G S2 k; srv_rep G (s_cf S2);
                   ghost_var gsh1 (l ++ evs_of its ++ e1) g; RW P g]))).

Definition gone_rep : mpred :=
  (EX cv : reptype tconn, data_at Tsh tconn cv (g_c G)) * (EX C : cf, srv_rep G C).

Definition fin_rep (fin : result) : mpred :=
  match fin with
  | RAlive Sx => !! (sinv Sx /\ cf_ok G (s_cf Sx) /\ stale_ok G Sx) && !! hinv Sx &&
                 (EX k : Z, req_mem P G Sx k * srv_rep G (s_cf Sx) * conn_rep G)
  | _ => gone_rep
  end.

Definition BRK : environ -> mpred :=
  EX its : list itr, EX fin : result,
  PROPx [chain G S0 true its fin; forall a Sx, fin <> RNext a Sx]
  (LOCALx [temp _c (g_c G); gvars (g_gv G)]
  (SEPx (FRAME ++ [fin_rep fin; ghost_var gsh1 (l ++ evs_of its) g; RW P g]))).

End Asserts.

(** ** The parts of the body *)

Definition seq1 (s : statement) : statement :=
  match s with Ssequence a _ => a | _ => Sskip end.
Definition seq2 (s : statement) : statement :=
  match s with Ssequence _ b => b | _ => Sskip end.

Definition loop_body : statement :=
  match seq2 (seq2 (seq2 (seq2 (seq2 (fn_body f_ngx_http_process_request_headers))))) with
  | Ssequence (Sloop b _) _ => b
  | _ => Sskip
  end.

Definition partA : statement :=
  Eval cbv [seq1 seq2 loop_body f_ngx_http_process_request_headers fn_body] in seq1 (seq2 loop_body).
Definition partB : statement :=
  Eval cbv [seq1 seq2 loop_body f_ngx_http_process_request_headers fn_body] in seq2 (seq2 loop_body).

Lemma loop_body_eq : loop_body = Ssequence Sskip (Ssequence partA partB).
Proof. reflexivity. Qed.

(** ** The chain of iterations, one more *)

Lemma chain_a_end G S0 its S e1 fin :
  chain G S0 true its (RNext true S) -> pa G S e1 (inl fin) ->
  (forall a S', fin <> RNext a S') ->
  chain G S0 true (its ++ [IT S true e1 None [] None fin]) fin /\
  evs_of (its ++ [IT S true e1 None [] None fin]) = evs_of its ++ e1.
Proof.
  intros Hc Hp Hf. split.
  - eapply chain_snoc; eauto; simpl.
    + unfold iter_ok; simpl. auto.
    + destruct fin; auto.
  - rewrite evs_of_snoc. unfold it_evs. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma chain_b_end G S0 its S a e1 S2 e2 el fin :
  chain G S0 true its (RNext a S) ->
  (if a then pa G S e1 (inr S2) else e1 = [] /\ S2 = S) ->
  pb G S2 e2 el fin ->
  chain G S0 true (its ++ [IT S a e1 (Some S2) e2 el fin]) fin /\
  evs_of (its ++ [IT S a e1 (Some S2) e2 el fin]) = evs_of its ++ e1 ++ e2.
Proof.
  intros Hc Ha Hb. split.
  - eapply chain_snoc; eauto; simpl.
    + unfold iter_ok; simpl. auto.
    + destruct fin; auto.
  - rewrite evs_of_snoc. reflexivity.
Qed.
