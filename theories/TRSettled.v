(** * SD-2.0-VI: for which method a server is answering (SD2-F29)

    Whether a response ends itself depends on the method of the request.
    What counts for what the server is bound to is the method that it
    answers itself, as it had it when it made the response: not the one
    of the client, which it may never have learnt.

    - [logged], [heading]: from the server's own events alone, the
      requests it has done with, and the one whose header section it has
      read and whose content it still awaits;
    - [Settled]: a response was made for that method.  An early one is
      for the request that is being read, every other for the entry the
      server has made of what it took, which for a refusal is what
      [HFDuplex.AnswersFor] lets it assume;
    - [settled_more]: what comes later does not alter it;
    - [close_whole]: a response that is to end with the connection and one
      that ends itself for any method have only an empty end in common. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFGiven HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst.
Import ListNotations.
Set Default Goal Selector "!".
Definition logged (t : list xev) : list entry := flat_map (fun e => match e with XsTake _ en _ _ _ _ => [en] | _ => [] end) t.
Definition heading (t : list xev) : option request := fold_left (fun h e => match e with XsHead _ q => Some q | XsTake _ _ _ _ _ _ => None | _ => h end) t None.
Definition method_at (t : list xev) (e : xev) (g : HFXRun.rinst) : option bytes := match e with XsEarly _ _ => option_map req_method (heading t) | _ => option_map amethod (nth_error (logged t) (ri_group g)) end.
Definition Settled (t : list xev) (g : HFXRun.rinst) (m : bytes) : Prop := exists t1 e t2, t = t1 ++ e :: t2 /\ In g (ev_gens e) /\ method_at t1 e g = Some m.
Lemma settled_more t t' g m : Settled t g m -> Settled (t ++ t') g m.
Proof. intros (t1 & e & t2 & -> & I & M). exists t1, e, (t2 ++ t'). split; [now rewrite <- app_assoc|auto]. Qed.

(** The head of a response that is to end with the connection, and a
    text that begins with it and ends itself for some other method: there
    is nothing after the head. *)
Lemma close_whole m m' w y r r' k : ByClose rstrict m w r' -> RspOctets rstrict m' (w ++ y) r k -> rsp_body r' = [] /\ y = [].
Proof.
  intros (minor & st & rs & fs & h & Hh & _ & _ & E & T & N & D) U. pose proof (proj2 (U false) []) as R. cbv beta in R. rewrite app_nil_r in R.
  inversion R as [? maj minor' st' rs' fs' x1 b tr ? c0 ? Hh' V B K]; subst.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Ew & _ & G). rewrite Ew, <- app_assoc in Hh'. pose proof (G (rsp_body r' ++ y)) as G1.
  destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ Hh') (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ G1)) as (Ev & Es & _ & Sf & Ex). injection Ev as Ev. subst st' minor'.
  assert (Z : x1 = [] -> rsp_body r' = [] /\ y = []) by (intros Z; rewrite Z in Ex; symmetry in Ex; now apply app_eq_nil in Ex).
  inversion B; subst; try discriminate; try (apply Z; congruence).
  exfalso. match goal with X : Body _ _ _ _ _ _ _ _ |- _ => apply Body_framing in X end.
  destruct D as [(D1 & D3 & D4 & D2 & D5)|[D1 D2]].
  - eapply (faulty_not_framed _ _ _ _ _ (fs_sim_sym _ _ Sf)); [left; split; eassumption|eassumption].
  - match goal with Y : _ <> [] \/ _ <> [] |- _ => destruct Y as [Y|Y]; apply Y end; [exact (proj1 (none_sim _ _ _ (fs_sim_sym _ _ Sf)) D1)|exact (proj1 (none_sim _ _ _ (fs_sim_sym _ _ Sf)) D2)].
Qed.

