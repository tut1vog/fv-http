(** * The composed execution with any H1 intermediary

    [ChainTrace] puts nginx between two [CompTrace] hops.  Nothing in
    its joint system depends on nginx except four parameters: how the
    intermediary reads hop 1 ([mr1]), what it writes for a request it
    committed ([fwd]), its side check ([ok]), and the relation its
    writes satisfy against its reads ([Pol]).  This file is that joint
    system with the four as parameters, over the same joint states
    ([ChainTrace.jst]) and the same one-hop facts
    ([ChainTrace.step_read_open], ...), so that another intermediary
    joins the framework by giving its reader, writer, check and policy.

    - [MStep], [MReach]: the joint steps of [ChainTrace.JStep], with
      [mr1], [fwd], [ok] in place of nginx's.
    - [mreach_parts]: at every reachable joint state, each hop is a
      reachable [CompTrace] state, and the intermediary's writes on hop 2
      are, position by position, [Pol] images of a prefix of its commits
      on hop 1, all of them unless it closed the client connection
      ([MidInv]).
    - [mid_trace_safe]: if hop 1 is [faithful_tr] up to [R1] and hop 2 up
      to [Rb] (both [accept_stable]), every reachable joint state has
      each hop's [CompTrace.Inv], and the back end's commits are an
      [R_mid] ([Rb ∘ Pol ∘ R1]) prefix of the front end's writes.
    - [mid_trace_semantic]: given a meaning lemma for [R_mid] (the
      instance's), the same as [CompSpec.Semantic] over the instance's
      rewrites and scope.
    - [mjstep_fn], [mjrun], [mjrun_sound]: an executable joint step
      function, sound for [MStep], over [ChainRun.step_fn] and
      [ChainRun.jev], to build concrete runs. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle InstH1 SpFull NgxE2E ChainTrace ChainRun.
Import ListNotations.

Section Mid.
  Variable mr1 : mreader request byte.
  Variable fwd : request -> qwrite.
  Variable ok : request -> bool.
  Variable Pol : request -> request -> Prop.
  Hypothesis Hpol : forall q, Pol q (qw_full (fwd q)).
  Variable mr2 : mreader request byte.

  Abbreviation Step1 := (CompTrace.Step byte qwrite request qw_bytes qw_ok mr1).
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok mr2).
  Abbreviation Reach1 := (CompTrace.Reach byte qwrite request qw_bytes qw_ok mr1).
  Abbreviation Reach2 := (CompTrace.Reach byte qwrite request qw_bytes_sp qw_ok mr2).

  Inductive MStep : jst -> jst -> Prop :=
  | MFront s1 s1' s2 e : front_ev e -> Step1 s1 e s1' -> MStep (J s1 s2) (J s1' s2)
  | MFwd s1 s1' s2 s2' q : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q] ->
      ok q = true -> Step2 s2 (EWrite qwrite (fwd q)) s2' -> MStep (J s1 s2) (J s1' s2')
  | MStop s1 s1' s1'' s2 q : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q] ->
      ok q = false -> Step1 s1' (EBClose qwrite) s1'' -> MStep (J s1 s2) (J s1'' s2)
  | MMidRead s1 s1' s2 : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 -> MStep (J s1 s2) (J s1' s2)
  | MMidClose s1 s1' s2 : Step1 s1 (EBClose qwrite) s1' -> MStep (J s1 s2) (J s1' s2)
  | MBack s1 s2 s2' e : back_ev e -> Step2 s2 e s2' -> MStep (J s1 s2) (J s1 s2').

  Inductive MReach : jst -> Prop :=
  | MRInit : MReach jinit
  | MRStep S S' : MReach S -> MStep S S' -> MReach S'.

  (** The intermediary's writes against its commits. *)
  Definition MidInv (S : jst) : Prop :=
    let got1 := s_got _ _ _ (j1 S) in let fwd2 := s_fwd _ _ _ (j2 S) in
    Forall2 (fun rin w => Pol rin (qw_full w)) (firstn (length fwd2) got1) fwd2 /\
    (length fwd2 = length got1 \/ s_bclosed _ _ _ (j1 S) = true).

  Theorem mreach_parts S : MReach S -> Reach1 (j1 S) /\ Reach2 (j2 S) /\ MidInv S.
  Proof.
    induction 1 as [|S S' _ (R1 & R2 & M) St].
    - split; [apply CompTrace.RInit|]. split; [apply CompTrace.RInit|]. split; [constructor|left; reflexivity].
    - destruct M as [F L]. inversion St as [s1 s1' s2 e Fe S1 | s1 s1' s2 s2' q S1 G Ok S2 | s1 s1' s1'' s2 q S1 G Ok S1b
                                           | s1 s1' s2 S1 G | s1 s1' s2 S1 | s1 s2 s2' e Be S2]; subst; cbn [j1 j2] in *.
      + destruct (front_ev_ne e Fe) as [N1 N2]. destruct (step_front _ _ _ _ _ S1 N1 N2) as [Eg Eb].
        split; [eapply CompTrace.RStep; eassumption|]. split; [exact R2|]. unfold MidInv. cbn [j1 j2]. rewrite Eg, Eb. split; assumption.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1)) by (destruct L as [L|L]; [exact L|congruence]).
        split; [eapply CompTrace.RStep; eassumption|]. split; [eapply CompTrace.RStep; eassumption|].
        unfold MidInv. cbn [j1 j2]. rewrite (step_write _ _ _ _ _ S2), G, !length_app, Le. cbn [length].
        split; [|left; reflexivity].
        rewrite firstn_len_eq by (rewrite length_app; reflexivity).
        apply Forall2_app; [|constructor; [apply Hpol|constructor]].
        rewrite firstn_len_eq in F by exact Le. exact F.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1)) by (destruct L as [L|L]; [exact L|congruence]).
        destruct (step_close _ _ _ _ S1b) as (Eg & Ec & _).
        split; [eapply CompTrace.RStep; [eapply CompTrace.RStep; eassumption|eassumption]|]. split; [exact R2|].
        unfold MidInv. cbn [j1 j2]. rewrite Eg, G, Ec. split; [|right; reflexivity].
        rewrite firstn_app, Le, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- Le. exact F.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1)) by (destruct L as [L|L]; [exact L|congruence]).
        split; [eapply CompTrace.RStep; eassumption|]. split; [exact R2|]. unfold MidInv. cbn [j1 j2]. rewrite G. split; [exact F|left; exact Le].
      + destruct (step_close _ _ _ _ S1) as (Eg & Ec & _).
        split; [eapply CompTrace.RStep; eassumption|]. split; [exact R2|]. unfold MidInv. cbn [j1 j2]. rewrite Eg, Ec. split; [exact F|right; reflexivity].
      + destruct (back_ev_ne e Be) as [N1 N2]. pose proof (step_back _ _ _ _ _ S2 N1 N2) as Ef.
        split; [exact R1|]. split; [eapply CompTrace.RStep; eassumption|]. unfold MidInv. cbn [j1 j2]. rewrite Ef. split; assumption.
  Qed.

  Section Safe.
    Variable R1 : request -> request -> Prop.
    Hypothesis Hf1 : faithful_tr qw_bytes qw_full R1 qw_ok mr1.
    Hypothesis Hs1 : accept_stable mr1.
    Variable Rb : request -> request -> Prop.
    Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
    Hypothesis Hs2 : accept_stable mr2.

    Definition R_mid (r3 r1 : request) : Prop := exists rin rout, Rb r3 rout /\ Pol rin rout /\ R1 rin r1.

    Theorem mid_trace_safe S :
      MReach S ->
      Inv byte qwrite request request qw_bytes qw_full R1 qw_ok (j1 S) /\
      Inv byte qwrite request request qw_bytes_sp qw_full Rb qw_ok (j2 S) /\ MidInv S /\
      prefix_by R_mid (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
    Proof.
      intros H. destruct (mreach_parts S H) as (R1' & R2 & M).
      pose proof (trace_safe _ _ _ _ _ _ _ _ _ Hf1 Hs1 _ R1') as I1.
      pose proof (trace_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ R2) as I2.
      split; [exact I1|]. split; [exact I2|]. split; [exact M|].
      destruct I1 as (_ & P1 & _), I2 as (_ & P2 & _), M as [F _].
      set (n := length (s_fwd _ _ _ (j2 S))) in F.
      assert (Pm : prefix_by (fun rout rin => Pol rin rout) (map qw_full (s_fwd _ _ _ (j2 S))) (s_got _ _ _ (j1 S))).
      { exists n. split.
        - pose proof (Forall2_length F) as L. rewrite length_firstn in L. unfold n in *. lia.
        - clear -F. induction F; cbn; constructor; auto. }
      pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ P2 Pm) P1) as T.
      eapply prefix_by_impl; [|exact T]. intros r3 r1 (rin & (rout & Hs & Hp) & Hn). exists rin, rout. auto.
    Qed.

    Section Lreqs.
      Variable O : Type.
      Variables (conn : nat) (orgs : nat -> O).
      Variable W : rewrites h1_cont (list bytes) h1_name bytes.
      Variable N : h1_name -> Prop.
      Hypothesis Hmean : forall i r3 r1 e e', R_mid r3 r1 -> req_version r1 = (1, 1) ->
        same_meaning _ _ _ _ _ _ W N (h1_lreq_of conn orgs i r3 e) (h1_lreq_of conn orgs i r1 e').

      Theorem mid_trace_semantic S :
        MReach S -> Semantic _ _ _ _ _ _ W N (j_got O conn orgs S) (j_fwd O conn orgs S).
      Proof.
        intros H. destruct (mid_trace_safe S H) as (_ & _ & _ & P).
        assert (V : Forall (fun r => req_version r = (1, 1)) (map qw_full (s_fwd _ _ _ (j1 S)))).
        { apply Forall_map. apply Forall_forall. intros w _. reflexivity. }
        pose proof (prefix_by_Forall_r _ _ _ _ P V) as P'. apply prefix_by_map_r in P'.
        unfold Semantic, j_got, j_fwd. refine (prefix_by_imap _ _ _ _ 0 _ _ _ P').
        intros i r w [Hr Hv]. apply Hmean; assumption.
      Qed.
    End Lreqs.
  End Safe.

  (** ** Executable *)
  Abbreviation sf1 := (step_fn byte qwrite request qw_bytes mr1).
  Abbreviation sf2 := (step_fn byte qwrite request qw_bytes_sp mr2).

  Definition mjstep_fn (S : jst) (e : jev) : option jst :=
    match e with
    | JEFront e => match e with ERead _ | EBClose _ => None | _ => option_map (fun s1 => J s1 (j2 S)) (sf1 (j1 S) e) end
    | JENgx =>
        if s_bclosed _ _ _ (j1 S) then None else
        match mr1 (avail _ _ _ qw_bytes (j1 S)) with
        | MAcc q _ _ =>
            match sf1 (j1 S) (ERead qwrite) with
            | None => None
            | Some s1' =>
                if ok q
                then option_map (fun s2' => J s1' s2') (sf2 (j2 S) (EWrite qwrite (fwd q)))
                else option_map (fun s1'' => J s1'' (j2 S)) (sf1 s1' (EBClose qwrite))
            end
        | _ => option_map (fun s1' => J s1' (j2 S)) (sf1 (j1 S) (ERead qwrite))
        end
    | JEClose => option_map (fun s1' => J s1' (j2 S)) (sf1 (j1 S) (EBClose qwrite))
    | JEBack e => match e with EWrite _ _ | EAbort _ _ _ => None | _ => option_map (fun s2' => J (j1 S) s2') (sf2 (j2 S) e) end
    end.

  Fixpoint mjrun (S : jst) (es : list jev) : option jst :=
    match es with
    | [] => Some S
    | e :: es => match mjstep_fn S e with Some S' => mjrun S' es | None => None end
    end.

  Hypothesis Hok : forall q, ok q = true -> qw_ok (fwd q).

  Lemma mjstep_fn_sound S e S' : jev_ok e -> mjstep_fn S e = Some S' -> MStep S S'.
  Proof.
    destruct S as [s1 s2]. intros Ok H. destruct e as [e| | |e]; cbn [mjstep_fn j1 j2 jev_ok] in Ok, H.
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (sf1 s1 _) as [s1'|] eqn:E; try discriminate H; injection H as <-;
        (refine (MFront _ _ _ _ _ (step_fn_sound _ _ _ _ _ _ _ _ _ Ok E)); exact I).
    - destruct (s_bclosed _ _ _ s1) eqn:B; [discriminate H|].
      destruct (mr1 (avail _ _ _ qw_bytes s1)) as [q r c| |] eqn:M.
      + destruct (sf1 s1 (ERead qwrite)) as [s1'|] eqn:E1; [|discriminate H].
        assert (G : s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q]).
        { cbn in E1. rewrite B, M in E1. injection E1 as <-. reflexivity. }
        pose proof (step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E1) as S1.
        destruct (ok q) eqn:O.
        * destruct (sf2 s2 _) as [s2'|] eqn:E2; [|discriminate H]. injection H as <-.
          apply (MFwd _ _ _ _ q S1 G O). apply (step_fn_sound _ _ _ _ qw_ok _ _ (EWrite qwrite (fwd q)) _ (Hok q O) E2).
        * destruct (sf1 s1' _) as [s1''|] eqn:E3; [|discriminate H]. injection H as <-.
          apply (MStop _ _ _ _ q S1 G O). apply (step_fn_sound _ _ _ _ qw_ok _ _ (EBClose qwrite) _ I E3).
      + destruct (sf1 s1 (ERead qwrite)) as [s1'|] eqn:E1; [|discriminate H]. injection H as <-.
        apply MMidRead; [apply (step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E1)|].
        cbn in E1. rewrite B, M in E1. injection E1 as <-. reflexivity.
      + destruct (sf1 s1 (ERead qwrite)) as [s1'|] eqn:E1; [|discriminate H]. injection H as <-.
        apply MMidRead; [apply (step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E1)|].
        cbn in E1. rewrite B, M in E1. injection E1 as <-. reflexivity.
    - destruct (sf1 s1 _) as [s1'|] eqn:E; [|discriminate H]. injection H as <-.
      apply MMidClose. apply (step_fn_sound _ _ _ _ qw_ok _ _ (EBClose qwrite) _ I E).
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (sf2 s2 _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
        (refine (MBack _ _ _ _ _ (step_fn_sound _ _ _ _ qw_ok _ _ _ _ _ E)); exact I).
  Qed.

  Theorem mjrun_sound es : forall S S', Forall jev_ok es -> MReach S -> mjrun S es = Some S' -> MReach S'.
  Proof.
    induction es as [|e es IH]; intros S S' Ok R H; cbn in H.
    - injection H as <-. exact R.
    - inversion Ok as [|? ? Oe Oes]; subst.
      destruct (mjstep_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' Oes (MRStep _ _ R (mjstep_fn_sound S e S1 Oe E)) H).
  Qed.
End Mid.
