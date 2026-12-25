(** * HS-IV-L: a response group tracked through a run (HS232)

    HS-IV-K read a group's octets; HS-IV-L A showed a run cannot misread
    or skip the front of one.  What was still missing is the induction
    along the run itself: that a client reading a group the server wrote
    records **that** group, response by response, whatever else it does in
    between.

    The invariant is [GroupAt]: the group is split into a part already
    recorded (up to [rsp_sim]) and a part still in front of the client,
    and the part still in front is itself a [HFDuplex.Wrote] group — which
    is what makes the induction go through, since [W_interim]'s premise is
    exactly the group's own tail.  The review allowed reaching the goal
    without going through [HFAssoc.Answers]; this is that route.

    No premise is quantified over the states in between: further octets
    may arrive, further requests may be sent, the client may write, go
    quiet, learn the end of the input or close.  What is assumed is where
    the run starts — at the group's first octet, with nothing recorded yet
    under that request — and that the group is one the server wrote with
    [d = false].  What is concluded is [rsp_sim], response by response, so
    HS-O48b-2 (the same up to the letter) stays open; and the group is
    taken as given here, so tying it to the server's own log is still
    HS-O48a's part.  See the report. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Lemma wrote_front q ws w h : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  exists r0 ws0 u w0 k0, ws = r0 :: ws0 /\ w = u ++ w0 /\ RspOctets rstrict (req_method q) u r0 k0 /\
    (if is_final q r0 then ws0 = [] /\ w0 = [] else Wrote (req_method q) (offers_upgrade q) ws0 w0 false h).
Proof.
  intros W. remember false as d eqn:Ed.
  destruct W as [r u c U I0 J|r u C|r u k0 ws0 w0 d c U I0 NC W].
  - exists r, [], u, [], c. rewrite (final_interim q r I0 J), app_nil_r.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact U|]. split; reflexivity.
  - discriminate Ed.
  - exists r, ws0, u, w0, k0. rewrite (interim_not_final q r I0).
    split; [reflexivity|]. split; [reflexivity|]. split; [exact U|]. subst d. exact W.
Qed.

(** ** The invariant

    The group is split into a part already recorded, up to runs of spaces,
    and a part still in front of the client; the part still in front is
    itself a [HFDuplex.Wrote] group, which is what carries the induction,
    since [W_interim]'s premise is exactly the group's own tail.  Nothing
    is fixed about what follows the group ([z2]) or about the rest of the
    pipeline ([os2]): octets may arrive and further requests may be sent
    while the client reads. *)
Definition GroupAt (k : cconn) (q : request) (ws : list response) (h : conn) (k2 : cconn) : Prop :=
  exists ws1 ws2, ws = ws1 ++ ws2 /\ Forall2 rsp_sim ws1 (got_of (c_owner k) (c_got k2)) /\
    ((ws2 = [] /\ c_owner k < c_owner k2) \/
     (exists w2 z2 os2, c_in k2 = w2 ++ z2 /\ Wrote (req_method q) (offers_upgrade q) ws2 w2 false h /\
        c_wait k2 = q :: os2 /\ c_owner k2 = c_owner k)).

(** ** HS232: the group is recorded as it was written

    No premise is quantified over the states in between: whatever else the
    client does while it reads the group — more octets arriving, more
    requests sent, the end of the input learnt, writing, going quiet,
    closing — the records it puts under that request are that group's
    responses, in order, up to runs of spaces. *)
Theorem group_run c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  GroupAt k q ws h k'.
Proof.
  intros R0 Ew Ex W G0 R. induction R as [|k2 k3 R IH S0].
  - exists [], ws. split; [reflexivity|]. split; [rewrite G0; constructor|].
    right. exists w, z, os. split; [exact Ex|]. split; [exact W|]. split; [exact Ew|reflexivity].
  - assert (Lk2 : length (c_wait k2) <= length (c_sent k2)).
    { destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) (krun_trans _ _ _ _ R0 R))) as (done & Wd).
      rewrite Wd, length_app. lia. }
    destruct IH as (ws1 & ws2 & Ews & Fa & [[-> Lo]|(w2 & z2 & os2 & Ei & Wt & Ewt & Eo)]).
    + (* the group is already recorded: later records sit at a higher place *)
      assert (Eq : got_of (c_owner k) (c_got k3) = got_of (c_owner k) (c_got k2) /\ c_owner k < c_owner k3).
      { destruct S0 as [y ? ?|e0 ? ?|q0 u cl ? ? ? ? ? J|v u ? ?|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 r0 x0 k0 ? Ew0 Cs Ff|q0 os0 st x0 ? Ew0 ? ?|n0 ? ? ? ?|?|];
          cbn [c_got c_in c_wait c_sent] in *; try (split; [reflexivity|unfold c_owner in *; cbn [c_sent c_wait length] in *; lia]).
        - (* K_start: both lists grow by one, so the place does not move *)
          split; [reflexivity|]. unfold c_owner in *; cbn [c_sent c_wait] in *. rewrite !length_app. cbn [length]. lia.
        - (* K_interim *) rewrite got_of_snoc. unfold c_owner in *; cbn [c_sent c_wait] in *.
          replace (Nat.eqb (length (c_sent k2) - length (c_wait k2)) (length (c_sent k) - length (c_wait k))) with false
            by (symmetry; apply Nat.eqb_neq; lia).
          rewrite app_nil_r. split; [reflexivity|lia].
        - (* K_final *) rewrite got_of_snoc. unfold c_owner in *; cbn [c_sent c_wait] in *.
          replace (Nat.eqb (length (c_sent k2) - length (c_wait k2)) (length (c_sent k) - length (c_wait k))) with false
            by (symmetry; apply Nat.eqb_neq; lia).
          rewrite app_nil_r. split; [reflexivity|]. rewrite Ew0 in Lk2, Lo. cbn [length] in Lk2, Lo. lia.
        - (* K_skip *) destruct (interim_up (offers_upgrade q0) st); cbn [c_got c_wait c_sent] in *;
            (split; [reflexivity|]); unfold c_owner in *; cbn [c_sent c_wait] in *;
            rewrite Ew0 in Lk2, Lo; rewrite ?Ew0; cbn [length] in Lk2, Lo |- *; lia.
 }
      exists ws1, []. rewrite app_nil_r in Ews. rewrite app_nil_r. split; [exact Ews|].
      split; [rewrite (proj1 Eq); exact Fa|]. left. split; [reflexivity|exact (proj2 Eq)].
    + (* still reading the group *)
      destruct (wrote_front q ws2 w2 h Wt) as (r0 & ws0 & u & w0 & k0 & Ews2 & Ew2 & U & Wf).
      destruct S0 as [y Eo0 ?|e0 ? ?|q0 u1 cl ? ? ? ? ? J|v u1 ? ?|q0 os0 r1 x0 k1 ? Ew0 Cs Ff|q0 os0 r1 x0 k1 ? Ew0 Cs Ff|q0 os0 st x0 ? Ew1 Cr Sk|n0 ? Ew0 ? ?|?|].
      * (* K_arrive: more octets only lengthen what follows the group *)
        exists ws1, ws2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
        right. exists w2, (z2 ++ y), os2. cbn [c_in c_wait c_sent].
        split; [rewrite Ei, app_assoc; reflexivity|]. split; [exact Wt|].
        split; [exact Ewt|]. unfold c_owner in *. cbn [c_sent c_wait]. exact Eo.
      * (* K_end *) exists ws1, ws2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
        right. exists w2, z2, os2. cbn [c_in c_wait c_sent]. split; [exact Ei|]. split; [exact Wt|]. split; [exact Ewt|exact Eo].
      * (* K_start: another request joins the queue behind this one *)
        exists ws1, ws2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
        right. exists w2, z2, (os2 ++ [q0]). cbn [c_in c_wait c_sent].
        split; [exact Ei|]. split; [exact Wt|].
        split; [rewrite Ewt; reflexivity|]. unfold c_owner in *; cbn [c_sent c_wait] in *. rewrite !length_app. cbn [length]. lia.
      * (* K_write *) exists ws1, ws2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
        right. exists w2, z2, os2. cbn [c_in c_wait c_sent]. split; [exact Ei|]. split; [exact Wt|]. split; [exact Ewt|exact Eo].
      * (* K_interim: not the last response of the group *)
        rewrite Ewt in Ew0. assert (Eqq : q0 = q) by congruence. subst q0.
        rewrite Ei, Ew2 in Cs.
        destruct (front_read (c_role c) (c_end k2) _ u r0 k0 (w0 ++ z2) ((u ++ w0) ++ z2) [] r1 x0 k1 U
                    ltac:(rewrite app_nil_r, app_assoc; reflexivity) Cs) as (Sm & Ez & _).
        rewrite app_nil_r in Ez. subst x0.
        rewrite (is_final_sim q _ _ Sm), Ff in Wf.
        exists (ws1 ++ [r0]), ws0. split; [rewrite Ews, Ews2, <- app_assoc; reflexivity|].
        split.
        { cbn [c_got]. rewrite got_of_snoc, Eo, Nat.eqb_refl. apply Forall2_app; [exact Fa|constructor; [exact Sm|constructor]]. }
        right. exists w0, z2, os2. cbn [c_in c_wait c_sent]. split; [reflexivity|]. split; [exact Wf|].
        split; [exact Ewt|]. unfold c_owner in *. cbn [c_sent c_wait]. exact Eo.
      * (* K_final: the last response of the group *)
        rewrite Ewt in Ew0. assert (Eqq : q0 = q) by congruence. assert (Eos : os0 = os2) by congruence. subst q0 os0.
        rewrite Ei, Ew2 in Cs.
        destruct (front_read (c_role c) (c_end k2) _ u r0 k0 (w0 ++ z2) ((u ++ w0) ++ z2) [] r1 x0 k1 U
                    ltac:(rewrite app_nil_r, app_assoc; reflexivity) Cs) as (Sm & Ez & _).
        rewrite app_nil_r in Ez.
        rewrite (is_final_sim q _ _ Sm), Ff in Wf. destruct Wf as (-> & ->).
        exists ws, []. split; [rewrite app_nil_r; reflexivity|]. split.
        { cbn [c_got]. rewrite got_of_snoc, Eo, Nat.eqb_refl, Ews, Ews2.
          apply Forall2_app; [exact Fa|constructor; [exact Sm|constructor]]. }
        left. split; [reflexivity|]. unfold c_owner in *.
        rewrite Ewt in Lk2, Eo. cbn [length] in Lk2, Eo. cbn [c_sent c_wait]. lia.
      * (* K_skip: unreachable inside a written group *)
        exfalso. rewrite Ei, Ew2 in Cr. rewrite Ewt in Ew1. assert (Eqq : q0 = q) by congruence. subst q0.
        refine (group_no_skip (c_role c) (c_end k2) q ws2 w2 h z2 Wt _). rewrite Ew2. exact Cr.
      * (* K_extra: needs an empty queue *)
        exfalso. rewrite Ewt in Ew0. discriminate Ew0.
      * (* K_quiet *) exists ws1, ws2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
        right. exists w2, z2, os2. cbn [c_in c_wait c_sent]. split; [exact Ei|]. split; [exact Wt|]. split; [exact Ewt|exact Eo].
      * (* K_close *) exists ws1, ws2. split; [exact Ews|]. split; [cbn [c_got]; exact Fa|].
        right. exists w2, z2, os2. cbn [c_in c_wait c_sent]. split; [exact Ei|]. split; [exact Wt|]. split; [exact Ewt|exact Eo].
Qed.

(** The client never records more than the group wrote. *)
Corollary group_run_bound c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  length (got_of (c_owner k) (c_got k')) <= length ws.
Proof.
  intros R0 Ew Ex W G0 R.
  destruct (group_run c k k' q os ws w z h R0 Ew Ex W G0 R) as (ws1 & ws2 & Ews & Fa & _).
  apply Forall2_length in Fa. rewrite Ews, length_app. lia.
Qed.

(** Once the client has gone on to the next request, the records under this
    one are that group, in order, up to runs of spaces: nothing of the group
    is missing, and nothing that is not the group has been put there.  This
    is HS-O48b-1 for one request of a pipeline. *)
Corollary group_run_passed c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' -> c_owner k < c_owner k' ->
  Forall2 rsp_sim ws (got_of (c_owner k) (c_got k')).
Proof.
  intros R0 Ew Ex W G0 R Lt.
  destruct (group_run c k k' q os ws w z h R0 Ew Ex W G0 R)
    as (ws1 & ws2 & Ews & Fa & [[-> _]|(w2 & z2 & os2 & _ & _ & _ & Eo)]).
  - rewrite Ews, app_nil_r. exact Fa.
  - exfalso. lia.
Qed.

(** Once the records are as many as the group's responses, they are the
    group, up to runs of spaces: HS-O48b-1 on such a run. *)
Corollary group_run_exact c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  length (got_of (c_owner k) (c_got k')) = length ws ->
  Forall2 rsp_sim ws (got_of (c_owner k) (c_got k')).
Proof.
  intros R0 Ew Ex W G0 R Ln.
  destruct (group_run c k k' q os ws w z h R0 Ew Ex W G0 R) as (ws1 & ws2 & Ews & Fa & _).
  assert (L1 : length ws1 = length (got_of (c_owner k) (c_got k'))) by (apply Forall2_length in Fa; exact Fa).
  assert (E2 : ws2 = []).
  { rewrite Ews, length_app in Ln. rewrite <- L1 in Ln. destruct ws2; [reflexivity|cbn [length] in Ln; lia]. }
  rewrite Ews, E2, app_nil_r. exact Fa.
Qed.
