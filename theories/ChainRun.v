(** * W06: a non-vacuous composed execution

    [ChainTrace.chain_trace_safe] and [ChainBatch.chain_trace_batch] are
    statements about every reachable joint state.  This file shows the
    reachable set is not trivial: an executable joint step function
    ([jstep_fn], sound for [JStep]: [jrun_sound]) and one concrete run
    ([run_ex]) through it, with three requests written by the front end,
    two read and forwarded by nginx with Host rewritten, the second
    carrying [Connection: close] so that nginx closes the client
    connection with the third request unread, and both forwarded
    requests committed by the RFC back end ([chain_run_witness]).

    Nothing here runs a real server: the run is a term of the model,
    evaluated by [vm_compute]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy ChainTrace ChainBatch.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** One hop, executable *)
Section StepFn.
  Variables (A W Q' : Type).
  Variable wbytes : W -> list A.
  Variable P : W -> Prop.
  Variable mr : mreader Q' A.

  Definition step_fn (s : CompTrace.st A W Q') (e : ev W) : option (CompTrace.st A W Q') :=
    match e with
    | EWrite _ w => if s_fclosed _ _ _ s then None
        else Some (St A W Q' (s_fwd _ _ _ s ++ [w]) (s_tail _ _ _ s) false (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s))
    | EAbort _ w k => if s_fclosed _ _ _ s then None else if k <? length (wbytes w) then
        Some (St A W Q' (s_fwd _ _ _ s) (firstn k (wbytes w)) true (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s))
        else None
    | EDeliver _ d => if (s_dlv _ _ _ s <=? d) && (d <=? length (wire A W Q' wbytes s)) then
        Some (St A W Q' (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) d (s_got _ _ _ s) (s_pos _ _ _ s) (s_bclosed _ _ _ s))
        else None
    | ERead _ => if s_bclosed _ _ _ s then None else
        match mr (avail A W Q' wbytes s) with
        | MAcc q r c => Some (St A W Q' (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s) (s_got _ _ _ s ++ [q])
                               (s_pos _ _ _ s + (length (avail A W Q' wbytes s) - length r)) c)
        | MRej => Some (St A W Q' (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) true)
        | MMore => Some s
        end
    | EBClose _ => Some (St A W Q' (s_fwd _ _ _ s) (s_tail _ _ _ s) (s_fclosed _ _ _ s) (s_dlv _ _ _ s) (s_got _ _ _ s) (s_pos _ _ _ s) true)
    end.

  Definition ev_ok (e : ev W) : Prop :=
    match e with EWrite _ w | EAbort _ w _ => P w | _ => True end.

  Lemma step_fn_sound s e s' : ev_ok e -> step_fn s e = Some s' -> Step A W Q' wbytes P mr s e s'.
  Proof.
    intros Ok H. destruct e as [w|w k|d| |]; cbv beta iota delta [ev_ok] in Ok; cbv beta iota delta [step_fn] in H.
    - destruct (s_fclosed _ _ _ s) eqn:F; [discriminate H|]. injection H as <-. constructor; assumption.
    - destruct (s_fclosed _ _ _ s) eqn:F; [discriminate H|]. destruct (k <? length (wbytes w)) eqn:L; [|discriminate H].
      injection H as <-. apply Nat.ltb_lt in L. constructor; assumption.
    - destruct ((s_dlv _ _ _ s <=? d) && (d <=? length (wire A W Q' wbytes s))) eqn:L; [|discriminate H].
      apply andb_true_iff in L as [L1 L2]. apply Nat.leb_le in L1, L2. injection H as <-. constructor; assumption.
    - destruct (s_bclosed _ _ _ s) eqn:B; [discriminate H|].
      destruct (mr (avail A W Q' wbytes s)) as [q r c| |] eqn:M; injection H as <-.
      + apply SReadAcc; assumption.
      + apply SReadRej; assumption.
      + apply SReadMore; assumption.
    - injection H as <-. constructor.
  Qed.

End StepFn.

(** ** The joint system, executable *)
Inductive jev := JEFront (e : ev qwrite) | JENgx | JEClose | JEBack (e : ev qwrite).

Section JointFn.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation sf1 := (step_fn byte qwrite request qw_bytes (mr1 lim early)).
  Abbreviation sf2 := (step_fn byte qwrite request qw_bytes_sp mr2).

  (** nginx's read: a commit is forwarded if its check passes, otherwise
      nginx closes the client connection. *)
  Definition jstep_fn (S : jst) (e : jev) : option jst :=
    match e with
    | JEFront e => match e with ERead _ | EBClose _ => None | _ => option_map (fun s1 => J s1 (j2 S)) (sf1 (j1 S) e) end
    | JENgx =>
        if s_bclosed _ _ _ (j1 S) then None else
        match mr1 lim early (avail _ _ _ qw_bytes (j1 S)) with
        | MAcc q _ _ =>
            match sf1 (j1 S) (ERead qwrite) with
            | None => None
            | Some s1' =>
                if ok_of hostv q
                then option_map (fun s2' => J s1' s2') (sf2 (j2 S) (EWrite qwrite (fwd_of hostv buffering part q)))
                else option_map (fun s1'' => J s1'' (j2 S)) (sf1 s1' (EBClose qwrite))
            end
        | _ => option_map (fun s1' => J s1' (j2 S)) (sf1 (j1 S) (ERead qwrite))
        end
    | JEClose => option_map (fun s1' => J s1' (j2 S)) (sf1 (j1 S) (EBClose qwrite))
    | JEBack e => match e with EWrite _ _ | EAbort _ _ _ => None | _ => option_map (fun s2' => J (j1 S) s2') (sf2 (j2 S) e) end
    end.

  Fixpoint jrun (S : jst) (es : list jev) : option jst :=
    match es with
    | [] => Some S
    | e :: es => match jstep_fn S e with Some S' => jrun S' es | None => None end
    end.

  Definition jev_ok (e : jev) : Prop :=
    match e with JEFront e => ev_ok qwrite qw_ok e | _ => True end.

  Hypothesis Hp : forall b, concat (part b) = b.

  Lemma jstep_fn_sound S e S' : jev_ok e -> jstep_fn S e = Some S' ->
    JStep lim early hostv buffering part mr2 S S'.
  Proof.
    destruct S as [s1 s2]. intros Ok H. destruct e as [e| | |e]; cbn [jstep_fn j1 j2 jev_ok] in Ok, H.
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (sf1 s1 _) as [s1'|] eqn:E; try discriminate H; injection H as <-;
        (refine (JFront _ _ _ _ _ _ _ _ _ _ _ (step_fn_sound _ _ _ _ _ _ _ _ _ Ok E)); exact I).
    - destruct (s_bclosed _ _ _ s1) eqn:B; [discriminate H|].
      destruct (mr1 lim early (avail _ _ _ qw_bytes s1)) as [q r c| |] eqn:M.
      + destruct (sf1 s1 (ERead qwrite)) as [s1'|] eqn:E1; [|discriminate H].
        assert (G : s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q]).
        { cbn in E1. rewrite B, M in E1. injection E1 as <-. reflexivity. }
        pose proof (step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E1) as S1.
        destruct (ok_of hostv q) eqn:O.
        * destruct (sf2 s2 _) as [s2'|] eqn:E2; [|discriminate H]. injection H as <-.
          apply (JFwd _ _ _ _ _ _ _ _ _ _ q S1 G O). apply (step_fn_sound _ _ _ _ qw_ok _ _ (EWrite qwrite (fwd_of hostv buffering part q)) _ (fwd_of_ok _ _ _ _ Hp O) E2).
        * destruct (sf1 s1' _) as [s1''|] eqn:E3; [|discriminate H]. injection H as <-.
          apply (JStop _ _ _ _ _ _ _ _ _ _ q S1 G O). apply (step_fn_sound _ _ _ _ qw_ok _ _ (EBClose qwrite) _ I E3).
      + destruct (sf1 s1 (ERead qwrite)) as [s1'|] eqn:E1; [|discriminate H]. injection H as <-.
        apply JMidRead; [apply (step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E1)|].
        cbn in E1. rewrite B, M in E1. injection E1 as <-. reflexivity.
      + destruct (sf1 s1 (ERead qwrite)) as [s1'|] eqn:E1; [|discriminate H]. injection H as <-.
        apply JMidRead; [apply (step_fn_sound _ _ _ _ qw_ok _ _ (ERead qwrite) _ I E1)|].
        cbn in E1. rewrite B, M in E1. injection E1 as <-. reflexivity.
    - destruct (sf1 s1 _) as [s1'|] eqn:E; [|discriminate H]. injection H as <-.
      apply JMidClose. apply (step_fn_sound _ _ _ _ qw_ok _ _ (EBClose qwrite) _ I E).
    - destruct e as [w|w k|d| |]; try discriminate H;
        destruct (sf2 s2 _) as [s2'|] eqn:E; try discriminate H; injection H as <-;
        (refine (JBack _ _ _ _ _ _ _ _ _ _ _ (step_fn_sound _ _ _ _ qw_ok _ _ _ _ _ E)); exact I).
  Qed.

  Theorem jrun_sound es : forall S S', Forall jev_ok es ->
    JReach lim early hostv buffering part mr2 S -> jrun S es = Some S' -> JReach lim early hostv buffering part mr2 S'.
  Proof.
    induction es as [|e es IH]; intros S S' Ok R H; cbn in H.
    - injection H as <-. exact R.
    - inversion Ok as [|? ? Oe Oes]; subst.
      destruct (jstep_fn S e) as [S1|] eqn:E; [|discriminate H].
      exact (IH S1 S' Oes (JRStep _ _ _ _ _ _ _ _ R (jstep_fn_sound S e S1 Oe E)) H).
  Qed.
End JointFn.

(** ** The run *)
Definition w_post : qwrite :=
  mkQw hex (b2 "POST") (b2 "/a") [(b2 "Host", b2 "a"); (b2 "Content-Length", b2 "2")] QLen (b2 "hi").

Definition hostv_ex : bytes := b2 "b".
Definition part_ex (d : bytes) : list bytes := [d].

Definition ev_ex : list jev :=
  [JEFront (EWrite qwrite w_post); JEFront (EWrite qwrite w_close); JEFront (EWrite qwrite w_next);
   JEFront (EDeliver qwrite (length (qw_bytes w_post)));
   JENgx;
   JEFront (EDeliver qwrite (length (qw_bytes w_post ++ qw_bytes w_close ++ qw_bytes w_next)));
   JENgx;
   JEBack (EDeliver qwrite 1);
   JEBack (ERead qwrite);
   JEBack (EDeliver qwrite (length (qw_bytes_sp (fwd_of hostv_ex true part_ex (qw_full w_post)))));
   JEBack (ERead qwrite);
   JEBack (EDeliver qwrite (length (qw_bytes_sp (fwd_of hostv_ex true part_ex (qw_full w_post)) ++
                                  qw_bytes_sp (fwd_of hostv_ex true part_ex (qw_full w_close)))));
   JEBack (ERead qwrite)].

Definition run_ex : option jst := jrun 1000 never hostv_ex true part_ex (spec_full_mr strict) jinit ev_ex.

Lemma qw_ok_ex : Forall qw_ok [w_post; w_close; w_next].
Proof.
  assert (K : forall w, w = w_post \/ w = w_close \/ w = w_next -> qw_ok w).
  { intros w [-> | [-> | ->]]; (split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]]);
      cbn [qfr_ok qw_fs qw_fr qw_body]; vm_compute; split; reflexivity. }
  repeat constructor; apply K; auto.
Qed.

Lemma ev_ex_ok : Forall (jev_ok) ev_ex.
Proof.
  pose proof qw_ok_ex as K. inversion K as [|? ? K1 K']; inversion K' as [|? ? K2 K'']; inversion K'' as [|? ? K3 _].
  unfold ev_ex. repeat (apply Forall_cons; [cbn; first [exact I|assumption]|]). apply Forall_nil.
Qed.

Lemma run_ex_some : exists S, run_ex = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

(** The run, observed: the front end wrote three requests; nginx
    committed two, closed the client connection, forwarded both with the
    Host field rewritten; the back end committed both, the first one
    the rewritten POST with its body; the third request was delivered
    to nginx and never read. *)
Definition observe (S : jst) :=
  (length (s_fwd _ _ _ (j1 S)), length (s_got _ _ _ (j1 S)), s_bclosed _ _ _ (j1 S),
   length (s_fwd _ _ _ (j2 S)), length (s_got _ _ _ (j2 S)), s_bclosed _ _ _ (j2 S),
   map (fun r => (req_target r, field_values s_host (req_fields r), req_body r)) (s_got _ _ _ (j1 S)),
   map (fun r => (req_target r, field_values s_host (req_fields r), req_body r)) (s_got _ _ _ (j2 S))).

Theorem chain_run_witness :
  exists S, JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\
    observe S = (3, 2, true, 2, 2, false,
                 [(b2 "/a", [b2 "a"], b2 "hi"); (b2 "/", [b2 "a"], [])],
                 [(b2 "/a", [b2 "b"], b2 "hi"); (b2 "/", [b2 "b"], [])]) /\
    s_got _ _ _ (j1 S) = map qw_full [w_post; w_close] /\
    s_got _ _ _ (j2 S) = map qw_full (s_fwd _ _ _ (j2 S)) /\
    length (avail _ _ _ qw_bytes (j1 S)) = length (qw_bytes w_next).
Proof.
  destruct run_ex_some as [S HS]. exists S. split.
  - exact (jrun_sound 1000 never hostv_ex true part_ex (spec_full_mr strict) (fun b => app_nil_r b) ev_ex jinit S ev_ex_ok (JRInit _ _ _ _ _ _) HS).
  - unfold run_ex in HS. vm_compute in HS. injection HS as <-. vm_compute. repeat split; reflexivity.
Qed.

(** The theorems apply to it: the back end's commits are an [R_chain]
    prefix of the front end's writes, and a prefix of the batch chain. *)
Corollary chain_run_safe :
  exists S, JReach 1000 never hostv_ex true part_ex (spec_full_mr strict) S /\
    length (s_got _ _ _ (j2 S)) = 2 /\
    prefix_by (R_chain req_sim hostv_ex) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))) /\
    s_got _ _ _ (j2 S) = firstn 2 (chain_batch 1000 never hostv_ex true part_ex (spec_full_mr strict) 2 2 2
                                     (wire _ _ _ qw_bytes (j1 S))).
Proof.
  destruct chain_run_witness as (S & H & O & _).
  assert (L : length (s_got _ _ _ (j2 S)) = 2 /\ length (s_got _ _ _ (j1 S)) = 2 /\ length (s_fwd _ _ _ (j2 S)) = 2)
    by (unfold observe in O; injection O; intros; repeat split; assumption).
  destruct L as (L2 & L1 & Lf).
  exists S. split; [exact H|]. split; [exact L2|]. split; [exact (proj2 (ngx_rfc_chain_trace _ _ _ _ _ _ _ H))|].
  pose proof (ngx_rfc_chain_batch strict 1000 never hostv_ex true part_ex S 2 2 H) as B.
  rewrite L1, L2, Lf in B. apply B; lia.
Qed.
