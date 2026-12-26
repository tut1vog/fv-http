(** The switching response and the first non-HTTP octets arrive together.
    The suffix is arbitrary, including strings that look like HTTP. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFContext HFUri HFOctets
  HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn
  HFConn HFMulti HFMultiEx HFSwitch HFSwitchEx HFCut.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition together x := mkCconn (t200 ++ x) (t200 ++ x) EOpen [q_cn] [q_cn] [] cn [] MSend.
Definition after x := mkCconn (t200 ++ x) x EOpen [q_cn] [] [(0,r200)] cn [] MSwitched.
Definition crossed x := mkGst (after x) cs4 [] x false.

Lemma start_cn : GRun xp cl2 origin_up gfresh (mkGst ck2 cs4 [] [] false).
Proof.
  assert (W : Replied (Took q_cn) [r200] t200 CTunnel)
    by (exists false; apply W_final; [exact t200_octets|reflexivity|discriminate]).
  eapply GR_step with (g1 := mkGst ck2 cs3 [] [] false).
  - eapply GR_step; [exact cn_taken|].
    apply (G_server xp cl2 origin_up (mkGst ck2 cs2 [] [] false) cs3); [|exact (begins_refl cn)|apply fin_same|apply fits_xp].
    refine (W_switch origin_up cs2 (Took q_cn) [r200] t200 eq_refl eq_refl eq_refl eq_refl W _ _ eq_refl).
    + intros _ H. discriminate.
    + intros q E. injection E as <-. exact r200_ok.
  - apply (G_server xp cl2 origin_up (mkGst ck2 cs3 [] [] false) cs4); [|exact (begins_refl cn)|apply fin_same|intros H; destruct (H eq_refl)].
    exact (W_write origin_up cs3 t200 [] (eq_sym (app_nil_r _)) (or_intror (or_intror eq_refl))).
Qed.

Lemma take_cn x : KStep cl2 (together x) (after x).
Proof.
  apply (K_final cl2 (together x) q_cn [] r200 x CTunnel); [left; reflexivity|reflexivity| |reflexivity].
  apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t200_octets false) x)).
Qed.

Lemma cn_history x : retained cl2 (after x).
Proof.
  eapply next; [|exact (take_cn x)|discriminate].
  eapply next; [|exact (K_arrive cl2 ck2 (t200 ++ x) eq_refl ltac:(discriminate))|discriminate].
  eapply next; [|exact (K_write cl2 ck1 cn [] (or_introl eq_refl) (eq_sym (app_nil_r _)))|discriminate].
  eapply next; [apply fresh|exact (K_start cl2 cfresh q_cn cn false eq_refl eq_refl eq_refl cn_octets ltac:(discriminate) ltac:(reflexivity))|unfold preserves_input; auto].
Qed.

Theorem crossed_run x : GRun xp cl2 origin_up gfresh (crossed x).
Proof.
  eapply GR_step with (g1 := mkGst (together x) cs4 [] x false).
  - eapply GR_step with (g1 := mkGst ck2 cs4 [] x false).
    + eapply GR_step; [exact start_cn|]. exact (G_su xp cl2 origin_up (mkGst ck2 cs4 [] [] false) x eq_refl eq_refl ltac:(discriminate)).
    + apply (G_client xp cl2 origin_up (mkGst ck2 cs4 [] x false) (together x)); [exact (K_arrive cl2 ck2 (t200 ++ x) eq_refl ltac:(discriminate))|
        intros H; destruct (H eq_refl)|apply begins_refl|apply fin_same|apply pipe_xp].
  - apply (G_client xp cl2 origin_up (mkGst (together x) cs4 [] x false) (after x)); [exact (take_cn x)|intros H; destruct (H eq_refl)|apply begins_refl|apply fin_same|apply pipe_xp].
Qed.

Theorem crossed_cut x :
  c_all (g_k (crossed x)) = s_out (g_s (crossed x)) ++ c_in (g_k (crossed x)) /\
  Begins (c_in (g_k (crossed x))) (g_su (crossed x)) /\
  exists l r, c_got (g_k (crossed x)) = l ++ [(0,r)] /\ rsp_sim r200 r.
Proof.
  pose proof (crossed_run x) as R.
  destruct (grun_ends _ _ _ _ _ R) as (_ & S & _).
  exact (client_boundary _ _ _ _ R (server_switch _ _ S eq_refl) eq_refl
    ltac:(intros a [<-|[]]; eexists; reflexivity) (Nat.le_refl _) (cn_history x) eq_refl).
Qed.

Example upgrade_wire x : wire [q_up;gq] x 0 r101 0 (t101 ++ x).
Proof. apply (transfer _ _ _ _ q_up); [reflexivity|exact t101_octets|reflexivity]. Qed.
