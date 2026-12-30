From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response HFContext HFOctets HFWaits HFServerRead HFPersist.
From FvHttp Require Import HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HYIdle.
Import ListNotations.
Lemma aligned px lim lv x l z qs v b :
  Sequence px lim lv x l Reading z -> Texts qs v -> v = x ++ b ->
  exists tail, Texts tail (z ++ b).
Proof.
  intros S T. revert x l S. induction T as [|q u c qs v U T IH];intros x l S E.
  - symmetry in E. apply app_eq_nil in E as [-> ->].
    destruct l as [|a l];[inversion S;subst;exists [];constructor|].
    apply reading_uncons in S as (r & P & _). destruct a;[| |contradiction].
    + destruct P as [d R]. apply req_octets in R as (w & A & N & _).
      symmetry in A; apply app_eq_nil in A as [-> _];contradiction.
    + destruct (passed_by_cut _ _ _ P) as (w & A & N & _).
      symmetry in A;apply app_eq_nil in A as [-> _];contradiction.
  - destruct l as [|a l].
    + inversion S;subst. rewrite <- E. eexists;econstructor;eassumption.
    + apply reading_uncons in S as (r & P & S).
      pose proof (proj2 U v) as R. cbv beta in R. rewrite E in R.
      apply (IH r l S). destruct a;[| |contradiction].
      * destruct P as [d Q]. exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R (req_more _ _ _ _ _ b Q))).
      * symmetry. exact (passed_end strict _ _ _ _ _ eq_refl R (passed_more _ _ b (passed_by_passed _ _ _ P))).
Qed.
Lemma strict_blank z b qs : Texts qs (z ++ b) -> blank z = true -> z = [].
Proof.
  intros T B. destruct z as [|x [|y v]];[reflexivity|discriminate|].
  apply andb_true_iff in B as [B _]. apply andb_true_iff in B as [A B].
  apply byte_eqb_eq in A,B. subst x y.
  inversion T as [|q w c rest u [_ P] _ E];subst;try discriminate.
  specialize (P u). rewrite H in P.
  inversion P as [? ? ? ? ? ? ? ? ? ? ? ? Hd];subst.
  inversion Hd as [? ? ? ? ? ? ? ?|? line ? ? ? ? F L _];subst;[discriminate|].
  apply reqline_nonempty in L. exfalso. apply L. injection F as E0 E1. congruence.
Qed.
Theorem reading c d t k s : XRun c d t (k,s) ->
  s_mode s = Reading -> blank (s_in s) = true -> s_in s = [].
Proof.
  intros R M B. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (K & S & [u U] & _).
  apply server_log in S. rewrite M in S. apply client_texts in K.
  rewrite U,<- app_assoc in K. destruct (aligned _ _ _ _ _ _ _ _ _ S K eq_refl) as [qs T].
  exact (strict_blank _ _ _ T B).
Qed.

Theorem all_idle c d a b z i m lo hi mode due :
  XRun c d (a ++ XsTake i (Idled m) lo hi mode due :: b) z ->
  unread a = [] /\ forall lv, ~ ReqBegun lv (unread a).
Proof.
  intros R. destruct (recover_idle _ _ _ _ _ _ _ _ _ _ _ R) as (B & _).
  destruct (occurs_before _ _ _ _ _ _ R) as [[[_ [P _]] _] _].
  destruct (xrun_split _ _ _ _ _ R) as ([k s] & T & _).
  pose proof (xrun_state _ _ _ _ T) as E.
  unfold unread in *. rewrite <- E in *. cbn [snd] in *.
  assert (M : s_mode s = Reading) by (inversion P;reflexivity).
  rewrite (reading _ _ _ _ _ T M B). split;[reflexivity|exact (proj1 blanks)].
Qed.
