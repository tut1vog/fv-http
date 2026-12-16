(** * The header machine: the invariant each label needs

    [HINV L X s] is what the simulation lemma of label [L] asks of the
    machine state (beyond the memory relation), with [X] the buffer as
    [complete_header] leaves it.  [hstep] and [hcomplete] keep it.  For
    [hcomplete] this needs three facts about the abstract callees
    ([ccs_wf]): the value [http_parse_cont_len_header] keeps, and the
    lengths [h1_parse_connection_header] and [h1_parse_upgrade_header]
    leave, lie inside the old value. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Lib Callee Mach MachH MachC HdBase HdCBase HdC.
Import ListNotations.
Local Open Scope Z_scope.

Definition ccs_wf (cc : ccs) : Prop :=
  (forall v bl nf r fo fx,
     let '(r', _, off, len, _, _) := cl_c cc v bl nf r fo fx in
     (Int.lt (Int.repr r') (Int.repr 0) = false -> Int.eq (Int.repr r') (Int.repr 0) = false ->
      0 <= off /\ 0 <= len /\ off + len <= Z.of_nat (length v)) /\
     (Int.lt (Int.repr r') (Int.repr 0) = true -> 0 <= off <= Z.of_nat (length v))) /\
  (forall v fl, let '(_, len, _) := conn_c cc v fl in 0 <= len <= Z.of_nat (length v)) /\
  (forall v fl r fo fx, let '(_, len, _, _, _) := upg_c cc v fl r fo fx in 0 <= len <= Z.of_nat (length v)).

Section HINV.
Variables (sk : Z) (rules h1st hnum : int).

Definition hcom (X : list byte) (s : hs) : Prop :=
  WFH X hnum sk s /\ Z.of_nat (length (hl s)) = hhc s /\ (hidx s = -1 \/ 0 <= hidx s < hhc s) /\
  (forall i np nl hp hln, nth_error (hl s) i = Some (np, nl, hp, hln) -> vok X hp hln).

Definition HINV (L : hlbl) (X : list byte) (s : hs) : Prop :=
  match L with
  | HdrFirst' | LastLf' => hcom X s
  | HdrName => hcom X s /\ sk + hsol s <= hpi s
  | HdrL1Sp => hcom X s /\ hsol s < hcol s /\ sk + hcol s < hpi s
  | HdrVal | HdrVal2 | HdrL1Lf | HdrL1Lws => hcom X s /\ hsol s < hcol s < hsov s /\ sk + hsov s <= hpi s
  | HdrL2Lf | HdrL2Lws | Complete =>
      hcom X s /\ hsol s < hcol s < hsov s /\ hsov s <= heol s /\ sk + heol s <= hpi s /\ 1 <= heol s
  | HOod | HInvalid | HFull => 0 <= hpi s <= Z.of_nat (length X)
  | _ => True
  end.

(** The labels [hstep] handles. *)
Definition hlab (L : hlbl) : bool :=
  match L with
  | HdrFirst' | HdrName | HdrL1Sp | HdrL1Lf | HdrL1Lws | HdrVal | HdrVal2 | HdrL2Lf | HdrL2Lws => true
  | _ => false
  end.

Lemma hinv_step L X s :
  hlab L = true -> HINV L X s -> let r := hstep X sk rules h1st L s in HINV (fst r) X (snd r).
Proof.
  intros HL HI. cbv zeta.
  destruct L; try discriminate HL; cbn [HINV] in HI;
  repeat match type of HI with _ /\ _ => let H := fresh "H" in destruct HI as [H HI] end;
  repeat match goal with H : hcom _ _ |- _ =>
    destruct H as ((?W1 & ?W2 & ?W3 & ?W4 & ?W5 & ?W6 & ?W7 & ?W8 & ?W9) & ?C2 & ?C3 & ?C4) end;
  cbv [hstep hval2 heat hharden];
  repeat match goal with
  | |- context [harden ?a ?b ?c ?d] => let fo := fresh "fo" in let fx := fresh "fx" in let r := fresh "r" in
      destruct (harden a b c d) as [[fo fx] r]
  | |- context [if ?c then _ else _] =>
      let E := fresh "E" in destruct c eqn:E; [try apply Z.ltb_lt in E; try apply Z.leb_le in E
                                              | try apply Z.ltb_ge in E; try apply Z.leb_gt in E]
  end;
  cbn [fst snd HINV hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
       hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd] in *;
  unfold hcom, WFH in *; cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl
       hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd] in *;
  unfold nb in *;
  repeat match goal with |- _ /\ _ => split end; try exact I; try assumption; lia.
Qed.

(** What the [do { } while (0)] block leaves. *)
Definition dinv (s : hs) (vp vl : Z) (r : dres) : Prop :=
  match r with
  | DSkip s' _ =>
      hpi s' = hpi s /\ hsol s' = hsol s /\ hcol s' = hcol s /\ hsov s' = hsov s /\ heol s' = heol s /\
      hhc s' = hhc s /\ hst s' = hst s /\ hl s' = hl s /\ hidx s' = hidx s
  | DAdd s' _ (vp', vl') =>
      hpi s' = hpi s /\ hsol s' = hsol s /\ hcol s' = hcol s /\ hsov s' = hsov s /\ heol s' = heol s /\
      hhc s' = hhc s /\ hst s' = hst s /\ hl s' = hl s /\ (hidx s' = hidx s \/ hidx s' = hhc s) /\
      vp <= vp' /\ 0 <= vl' /\ vp' + vl' <= vp + vl
  | DOut L s' _ => (L = HInvalid \/ L = HUnsup) /\ (hpi s' = hpi s \/ vp <= hpi s' <= vp + vl)
  end.

Variable cc : ccs.
Hypothesis Hwf : ccs_wf cc.

Lemma hchain_dinv X s np nl vp vl :
  0 <= vp -> 0 <= vl -> vp + vl <= Z.of_nat (length X) ->
  dinv s vp vl (hchain cc rules h1st X s np nl vp vl).
Proof.
  intros H1 H2 H3. destruct Hwf as (Wcl & Wcn & Wup).
  pose proof (sub_len X vp vl H1 H2 H3) as Hsl.
  unfold hchain, hharden. cbv zeta.
  repeat (first [ progress cbn [dinv hpi hsol hcol hsov heol hhc hst hl hidx hset_fl hset_hd hset_len hset_idx hset_pi hset_st fst snd]
                | match goal with |- context [if ?c then _ else _] => destruct c eqn:? end
                | match goal with |- context [match cl_c ?c ?v ?b ?n ?r ?f ?x with _ => _ end] =>
                    specialize (Wcl v b n r f x); destruct (cl_c c v b n r f x) as [[[[[? ?] ?] ?] ?] ?];
                    destruct Wcl as [Wcl ?Wcl'] end
                | match goal with |- context [match conn_c ?c ?v ?f with _ => _ end] =>
                    specialize (Wcn v f); destruct (conn_c c v f) as [[? ?] ?] end
                | match goal with |- context [match upg_c ?c ?v ?f ?r ?o ?x with _ => _ end] =>
                    specialize (Wup v f r o x); destruct (upg_c c v f r o x) as [[[[? ?] ?] ?] ?] end
                | match goal with |- context [match ?p with (_, _) => _ end] =>
                    lazymatch p with
                    | context [match _ with _ => _ end] => fail
                    | _ => destruct p end end ]);
  repeat split; auto; try lia.
  all: try (match goal with H : _ -> _ -> 0 <= _ /\ _ |- _ => destruct H as (? & ? & ?); [assumption | assumption | lia] end).
  all: try (match goal with H : Int.lt _ _ = true -> 0 <= _ <= _, E : Int.lt _ _ = true |- _ => specialize (H E) end;
            right; lia).
Qed.

Lemma hbody_dinv X s np nl vp vl :
  0 <= vp -> 0 <= vl -> vp + vl <= Z.of_nat (length X) ->
  dinv s vp vl (hbody cc rules h1st X s np nl vp vl).
Proof.
  intros H1 H2 H3. unfold hbody, hharden.
  repeat (first [ match goal with |- context [if ?c then _ else _] => destruct c eqn:? end
                | match goal with |- context [harden ?a ?b ?c ?d] => destruct (harden a b c d) as [[? ?] ?] end ]);
  try (apply hchain_dinv; assumption);
  try (lazymatch goal with |- dinv _ _ _ (hchain ?a ?b ?c ?d ?s1 ?e ?f ?g ?h) =>
    pose proof (hchain_dinv X s1 np nl vp vl H1 H2 H3) as HH;
    destruct (hchain a b c d s1 e f g h) as [? ? | ? ? [? ?] | ? ? ?];
    cbn [dinv hpi hsol hcol hsov heol hhc hst hl hidx hset_hd] in HH |- *; exact HH end);
  cbn [dinv hpi hsol hcol hsov heol hhc hst hl hidx hset_hd]; repeat split; reflexivity.
Qed.

Lemma htail_hinv X s :
  hcom X s -> sk <= hpi s ->
  let r := htail sk X s in HINV (fst r) X (snd r).
Proof.
  intros ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4) Hsk. cbv zeta. unfold htail.
  repeat match goal with |- context [if ?c then _ else _] =>
    let E := fresh "E" in destruct c eqn:E; [try apply Z.ltb_lt in E | try apply Z.ltb_ge in E] end;
  cbn [fst snd HINV]; try exact I;
  unfold hcom, WFH; cbn [hpi hsol hcol hsov heol hhc hst hidx hl hset_sol hset_pi hset_st]; unfold nb in *;
  repeat match goal with |- _ /\ _ => split end; try assumption; lia.
Qed.

Lemma hinv_complete X s :
  HINV Complete X s ->
  let r := hcomplete cc sk rules h1st hnum X s in
  length (snd r) = length X -> HINV (fst (fst r)) (snd r) (snd (fst r)).
Proof.
  intros (HC & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5). cbv zeta.
  pose proof HC as ((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4).
  unfold hcomplete.
  set (sov := trim1 sk X (Z.to_nat (heol s - hsov s)) (hsov s) (heol s)).
  pose proof (trim1_range sk X (Z.to_nat (heol s - hsov s)) (hsov s) (heol s) ltac:(lia)) as Hsov. fold sov in Hsov.
  set (eol := trim2 sk X (Z.to_nat (heol s - sov)) (heol s) sov).
  pose proof (trim2_range sk X (Z.to_nat (heol s - sov)) (heol s) sov ltac:(lia)) as Heol. fold eol in Heol.
  destruct (Int.unsigned hnum <=? hhc (hset_sov (hset_eol s eol) sov)) eqn:Ef;
    [intros _; cbn [fst snd HINV hpi hset_st hset_sov hset_eol]; unfold nb in *; lia|].
  apply Z.leb_gt in Ef. cbn [hhc hset_sov hset_eol] in Ef.
  unfold nb in *.
  pose proof (hbody_dinv X (hset_sov (hset_eol s eol) sov) (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov)) as HD.
  cbn [hsol hcol hset_sov hset_eol].
  specialize (HD ltac:(lia) ltac:(lia) ltac:(lia)).
  destruct (hbody cc rules h1st X (hset_sov (hset_eol s eol) sov) (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov))
    as [s' X' | s' X' [vp vl] | L s' X'];
    cbn [dinv hpi hsol hcol hsov heol hhc hst hl hidx hset_sov hset_eol] in HD.
  - destruct HD as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9).
    destruct (htail sk X' s') as [L s''] eqn:Et. cbn [fst snd]. intros Hlen.
    pose proof (htail_hinv X' s') as HT. rewrite Et in HT. cbn [fst snd] in HT. apply HT; [|lia].
    unfold hcom, WFH, nb. rewrite D1, D2, D3, D4, D5, D6, D7, D8, D9, Hlen.
    repeat match goal with |- _ /\ _ => split end; try assumption; try lia.
    intros j0 np0 nl0 hp0 hln0 Hj0. specialize (C4 j0 np0 nl0 hp0 hln0 Hj0). unfold vok in *. rewrite Hlen. exact C4.
  - destruct HD as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12).
    destruct (htail sk X' (hadd s' (sk + hsol s, hcol s - hsol s, vp, vl))) as [L s''] eqn:Et. cbn [fst snd]. intros Hlen.
    pose proof (htail_hinv X' (hadd s' (sk + hsol s, hcol s - hsol s, vp, vl))) as HT. rewrite Et in HT. cbn [fst snd] in HT.
    apply HT; [|cbn [hadd hpi]; lia].
    unfold hcom, WFH, nb. cbn [hadd hpi hsol hcol hsov heol hhc hst hidx hl].
    rewrite D1, D2, D3, D4, D5, D6, D7, D8, Hlen, length_app. cbn [length].
    repeat match goal with |- _ /\ _ => split end; try lia.
    all: try (destruct D9 as [E9 | E9]; rewrite E9; lia).
    intros i0 np0 nl0 hp0 hln0 Hi. destruct (Nat.lt_ge_cases i0 (length (hl s))) as [Hi' | Hi'].
    + rewrite nth_error_app1 in Hi by exact Hi'. specialize (C4 _ _ _ _ _ Hi). unfold vok in *. rewrite Hlen. exact C4.
    + rewrite nth_error_app2 in Hi by exact Hi'.
      destruct (i0 - length (hl s))%nat as [|j]; cbn in Hi; [|destruct j; discriminate].
      injection Hi as <- <- <- <-. unfold vok. rewrite Hlen. lia.
  - intros Hlen. destruct HD as [[-> | ->] Hp]; cbn [fst snd HINV]; [|exact I].
    cbn [fst snd] in Hlen. rewrite Hlen. destruct Hp as [Hp | Hp]; [rewrite Hp; cbn [hpi hset_sov hset_eol] |]; lia.
Qed.

End HINV.
