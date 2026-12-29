(** * SD-2.0-VI: what a server is bound to by what it has written (SD2-F28)

    [TRHop.C_more] says of a response that is written in part that there is
    more of it, and it says so by looking at the whole of the text the
    server means to write.  Here the same is had from the octets that were
    written and from the method the server answers, and from nothing that
    is still to come.

    - [Answer_to]: a text that a server may write for a method, whether it
      ends itself or with the connection;
    - [none_whole]: a proper part of a text that ends itself is no answer
      to the method, however it is to end; so [always_more]: whatever the
      server goes on to write, for it to be an answer it goes on beyond
      what was written;
    - [more_run]: this holds of every response in every execution, so
      [C_more] never binds a server to more than it has said;
    - [done_run]: with [C_done] it is so but for one case: a response
      without content that is to end with the connection.  Its text would
      be whole for HEAD, and [TRHop.Framed] allows any method; for the
      method that the server answers it ends only when the server closes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFGiven HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HXRead QARead QAKeep QABound TRCommon TRHop TRStandard.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Definition Answer_to (m u : bytes) (r : response) : Prop := (exists k, RspOctets rstrict m u r k) \/ ByClose rstrict m u r.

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

(** ** More of it *)
Theorem none_whole m m' w y r r' k : Answer_to m (w ++ y) r -> RspOctets rstrict m' (w ++ y) r k -> y <> [] -> ~ Answer_to m w r'.
Proof.
  intros A F Ny [(k' & W)|W]; [|exact (Ny (proj2 (close_whole _ _ _ _ _ _ _ W F)))]. destruct A as [(k1 & A)|A]; [exact (Ny (rsp_not_early _ _ _ _ _ _ _ _ _ W A))|].
  refine (not_close _ _ _ _ _ _ _ _ y [] W A _ (rprofile_le_lenient _) _); [now rewrite app_nil_r|]. intros x r0. apply byclose_mono.
Qed.
Corollary always_more m m' w y r k : Answer_to m (w ++ y) r -> RspOctets rstrict m' (w ++ y) r k -> y <> [] -> forall z r', Answer_to m (w ++ z) r' -> z <> [].
Proof. intros A F Ny z r' A' ->. rewrite app_nil_r in A'. exact (none_whole _ _ _ _ _ _ _ A F Ny A'). Qed.

(** ** In an execution *)
(** The method that the server answers with [g]: of the request it has
    taken there, or, where it answers before, of the one it is to take. *)
Definition Answers_method (k : cconn) (s : sconn) (g : HFXRun.rinst) (m : bytes) : Prop :=
  (forall a, nth_error (s_log s) (ri_group g) = Some a -> m = amethod a) /\ (nth_error (s_log s) (ri_group g) = None -> exists q, nth_error (c_sent k) (ri_group g) = Some q /\ m = req_method q).
Lemma answers_text c d t k s g : XRun c d t (k, s) -> In g (gens t) -> exists m, Answers_method k s g m /\ Answer_to m (ri_text g) (ri_rsp g).
Proof.
  intros R I. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  exists m. split; [split; assumption|]. exact (cut_in _ _ _ _ _ _ C N1 N2).
Qed.
Theorem more_run c d t k s g : XRun c d t (k, s) -> In g (gens t) -> Framed g -> exists m, Answers_method k s g m /\ Answer_to m (ri_text g) (ri_rsp g) /\
  forall w y, ri_text g = w ++ y -> y <> [] -> forall z r', Answer_to m (w ++ z) r' -> z <> [].
Proof.
  intros R I (m' & k' & F). destruct (answers_text _ _ _ _ _ _ R I) as (m & M & A). exists m. split; [exact M|]. split; [exact A|]. intros w y E Ny. rewrite E in A, F. exact (always_more _ _ _ _ _ _ A F Ny).
Qed.
Theorem done_run c d t k s g : XRun c d t (k, s) -> In g (gens t) -> Framed g -> exists m, Answers_method k s g m /\
  ((exists h, RspOctets rstrict m (ri_text g) (ri_rsp g) h) \/ ByClose rstrict m (ri_text g) (ri_rsp g) /\ rsp_body (ri_rsp g) = []).
Proof.
  intros R I (m' & k' & F). destruct (answers_text _ _ _ _ _ _ R I) as (m & M & [A|A]); exists m; (split; [exact M|]); [now left|right]. split; [exact A|]. rewrite <- (app_nil_r (ri_text g)) in F. exact (proj1 (close_whole _ _ _ _ _ _ _ A F)).
Qed.
