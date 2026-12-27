(** Where every message of the closed system comes from.

    Equal content shows nothing about the origin of a response: two
    requests may get the same answer. So a message is named here by the
    stream it is on and its ordinal there, and what a reader has taken is
    traced by its position: the [n]-th message frame that one side reads is
    the [n]-th that the other has written, since the octets are those of
    one connection. The records have the form of HCC-X1 ([XOne]): the
    instance and the exchange that the writer has it for, the position at
    which the reader takes it, the instance that is there, and the
    exchange to which the reader gives it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Conform RefH2Notes RefH2Way RefH2Duo RefH2Rest RefH2Pair.
From FvHttp Require HFH2Envelope RefH2 XOne Response.
Import ListNotations.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).

(** ** Instances, by stream, ordinal and position *)
(** The message heads among the message frames of one direction: the
    position, the stream with the ordinal on it, and the fields. *)
Fixpoint marks_at (n : nat) (before : list nat) (U : list (nat * unit_event)) : list (nat * XOne.iid * list field) :=
  match U with
  | [] => []
  | (i,Fields (HFH2Frames.Headers _) fs) :: l => (n,(i,count_occ Nat.eq_dec before i),fs) :: marks_at (S n) (i :: before) l
  | _ :: l => marks_at (S n) before l end.
Definition marks := marks_at 0 [].
Definition where_at (m : nat * XOne.iid * list field) := fst (fst m).
Definition which (m : nat * XOne.iid * list field) : XOne.iid := snd (fst m).
Definition heads_on i (U : list (nat * unit_event)) := length (filter (fun e => match e with Head _ _ => true | _ => false end) (project i U)).
Lemma marks_in U : forall n s m, In m (marks_at n s U) -> exists a f b i fs, U = a ++ (i,Fields (HFH2Frames.Headers f) fs) :: b /\ m = (n + length a,(i,heads_on i a + count_occ Nat.eq_dec s i),fs).
Proof.
  induction U as [|[i e] U IH]; intros n s m I; [destruct I|].
  assert (K : (forall k, heads_on k [(i,e)] = 0) -> In m (marks_at (S n) s U) -> exists a f b i0 fs, (i,e) :: U = a ++ (i0,Fields (HFH2Frames.Headers f) fs) :: b /\ m = (n + length a,(i0,heads_on i0 a + count_occ Nat.eq_dec s i0),fs)).
  { intros Z0 I'. destruct (IH _ _ _ I') as (a & f & b & k & fs & -> & ->). exists ((i,e) :: a),f,b,k,fs. split; [reflexivity|]. cbn [length]. rewrite Nat.add_succ_r. do 3 f_equal.
    specialize (Z0 k). unfold heads_on in *. change ((i,e) :: a) with ([(i,e)] ++ a). now rewrite project_app, filter_app, length_app, Z0. }
  assert (H0 : (match e with Fields (HFH2Frames.Headers _) _ => False | _ => True end) -> forall k, heads_on k [(i,e)] = 0).
  { intros H k. unfold heads_on. rewrite project_one. destruct (k =? i); [|reflexivity]. destruct e as [[f|p] fs|f d x|]; try reflexivity. destruct H. }
  destruct e as [[f|p] fs|f d x|]; cbn [marks_at] in I; try (apply K; [apply H0; exact Logic.I|exact I]).
  destruct I as [<-|I].
  - exists [],f,U,i,fs. cbn. now rewrite Nat.add_0_r.
  - destruct (IH _ _ _ I) as (a & g & b & k & gs & -> & ->). exists ((i,Fields (HFH2Frames.Headers f) fs) :: a),g,b,k,gs. split; [reflexivity|]. cbn [length]. rewrite Nat.add_succ_r. do 3 f_equal.
    unfold heads_on. change ((i,Fields (HFH2Frames.Headers f) fs) :: a) with ([(i,Fields (HFH2Frames.Headers f) fs)] ++ a). rewrite project_app, filter_app, length_app, project_one. cbn [count_occ].
    destruct (Nat.eq_dec i k) as [->|N]; [rewrite Nat.eqb_refl; cbn; lia|]. rewrite (proj2 (Nat.eqb_neq k i)) by congruence. reflexivity.
Qed.
Lemma marks_more U V : forall n s, exists s', marks_at n s (U ++ V) = marks_at n s U ++ marks_at (n + length U) s' V.
Proof.
  induction U as [|[i e] U IH]; intros n s; cbn [Datatypes.app length marks_at]; [exists s; now rewrite Nat.add_0_r|].
  destruct e as [[f|p] fs|f d x|]; [destruct (IH (S n) (i :: s)) as [s' ->]|destruct (IH (S n) s) as [s' ->]..]; exists s'; rewrite Nat.add_succ_r; reflexivity.
Qed.
Lemma marks_after U : forall n s m, In m (marks_at n s U) -> n <= where_at m < n + length U.
Proof. intros n s m I. destruct (marks_in _ _ _ _ I) as (a & f & b & i & fs & -> & ->). unfold where_at. cbn [fst]. rewrite length_app. cbn. lia. Qed.
Lemma marks_apart U : forall n s, NoDup (map where_at (marks_at n s U)).
Proof.
  induction U as [|[i e] U IH]; intros n s; cbn [marks_at]; [constructor|]. destruct e as [[f|p] fs|f d x|]; try apply IH. cbn [map]. constructor; [|apply IH].
  intros I. apply in_map_iff in I as (m & E & I). apply marks_after in I. unfold where_at at 2 in E. cbn [fst] in E. lia.
Qed.

(** What one side has written, and what the other has taken of it. The
    source of a take is what the writer has at the same position. *)
Definition view_of (U : list (nat * unit_event)) (m : nat * XOne.iid * list field) := (snd m,body (project (fst (which m)) U)).
Definition written W : list (@XOne.wrec (list field * bytes)) := map (fun m => XOne.Wr (which m) (Some (fst (which m))) (view_of W m)) (marks W).
Definition source W n : option XOne.iid := option_map which (find (fun m => where_at m =? n) (marks W)).
Definition took W R : list (@XOne.rrec (list field * bytes)) := map (fun m => XOne.Rd (where_at m) (Some (fst (which m))) (source W (where_at m)) (view_of R m)) (marks R).
Lemma source_is W m : In m (marks W) -> source W (where_at m) = Some (which m).
Proof.
  intros I. unfold source. pose proof (marks_apart W 0 []) as N. fold (marks W) in N. revert I N. induction (marks W) as [|x l IH]; intros I N; [destruct I|]. cbn [find]. cbn [map] in N. inversion N as [|? ? N1 N2]; subst.
  destruct (Nat.eqb_spec (where_at x) (where_at m)) as [E|E].
  - destruct I as [->|I]; [reflexivity|]. destruct N1. rewrite E. now apply in_map.
  - destruct I as [->|I]; [now destruct E|auto].
Qed.

(** ** The origin of what is taken *)
(** One direction whose messages are each [Script] of what [head] and
    [all] say for the stream. *)
Record traced jobs (head : job -> list field) (all : job -> bytes) W R : Prop := {
  (** Every take: one job, the first message of its stream, at one
      position of both records, given to the exchange it was written for;
      its fields are those written, and its content is the start of it. *)
  tr_takes : forall r, In r (took W R) -> exists i j w, In (i,j) (asks jobs) /\ In w (written W) /\ XOne.rk r = Some i /\ XOne.rs r = Some (i,0) /\
    XOne.wi w = (i,0) /\ XOne.wk w = Some i /\ fst (XOne.rv r) = head j /\ fst (XOne.wv w) = head j /\
    (exists more, snd (XOne.wv w) = snd (XOne.rv r) ++ more) /\ (exists more, all j = snd (XOne.wv w) ++ more) /\
    (ended (project i R) = true -> XOne.rv r = (head j,all j) /\ XOne.wv w = (head j,all j));
  (** No instance is taken twice, and none is written twice. *)
  tr_once : NoDup (map XOne.rs (took W R)) /\ NoDup (map XOne.wi (written W));
  (** The [n]-th message frame read is the [n]-th written. *)
  tr_frames : forall n u, nth_error R n = Some u -> nth_error W n = Some u }.
Lemma script_body h a es : Script h a es -> exists more, a = body es ++ more.
Proof.
  intros [->|[(cs & m & -> & -> & _)|F]]; [exists a; reflexivity| |exists []; now rewrite (proj2 (full_says _ _ _ F)), app_nil_r].
  exists m. change (body (Head false h :: map (Chunk false) cs)) with (body (map (Chunk false) cs)). now rewrite body_chunks.
Qed.
Lemma first_only jobs head all U : (forall i, project i U <> [] -> exists j, In (i,j) (asks jobs) /\ Script (head j) (all j) (project i U)) -> forall m, In m (marks U) ->
  exists i j, In (i,j) (asks jobs) /\ which m = (i,0) /\ snd m = head j /\ project i U <> [] /\ Script (head j) (all j) (project i U).
Proof.
  intros H m I. destruct (marks_in _ _ _ _ I) as (a & f & b & i & fs & E & ->). assert (N : project i U <> []) by (rewrite E, project_next; destruct (project i a); discriminate).
  destruct (H i N) as (j & Ij & S). exists i,j. split; [exact Ij|]. pose proof S as S'. rewrite E, project_next in S'. cbn [event_of Datatypes.app] in S'. apply script_next in S' as [(Z0 & f' & [= _ ->] & _)|(_ & _ & f' & d & [=] & _)].
  unfold which, heads_on. cbn [fst snd]. rewrite Z0. auto.
Qed.
Lemma ones_apart (l : list (nat * XOne.iid * list field)) U : l = marks U -> (forall m, In m l -> snd (which m) = 0) -> NoDup (map which l).
Proof.
  intros -> Z0. assert (G : forall V n s, (forall m, In m (marks_at n s V) -> snd (which m) = 0) -> NoDup (map which (marks_at n s V)) /\ forall m, In m (marks_at n s V) -> ~ In (fst (which m)) s).
  { clear Z0. induction V as [|[i e] V IH]; intros n s H; [split; [constructor|intros m []]|]. destruct e as [[f|p] fs|f d x|]; cbn [marks_at] in *; try (now apply IH).
    destruct (IH (S n) (i :: s) (fun m I => H m (or_intror I))) as [A B]. assert (C : ~ In i s) by (pose proof (H _ (or_introl eq_refl)) as C; unfold which in C; cbn in C; now apply (count_occ_not_In Nat.eq_dec)).
    split.
    - cbn [map]. constructor; [|exact A]. intros I. apply in_map_iff in I as (m & E & I). apply (B m I). left. rewrite E. reflexivity.
    - intros m [<-|I]; [exact C|]. intros X. apply (B m I). now right. }
  exact (proj1 (G U 0 [] Z0)).
Qed.
Theorem traces jobs head all W R z : W = R ++ z -> (forall i, project i W <> [] -> exists j, In (i,j) (asks jobs) /\ Script (head j) (all j) (project i W)) -> traced jobs head all W R.
Proof.
  intros E H. assert (HR : forall i, project i R <> [] -> exists j, In (i,j) (asks jobs) /\ Script (head j) (all j) (project i R)).
  { intros i N. destruct (H i) as (j & I & S); [rewrite E, project_app; intros X; apply app_eq_nil in X as [X _]; contradiction|]. exists j. split; [exact I|]. rewrite E, project_app in S. exact (script_prefix _ _ _ _ S). }
  pose proof (first_only _ _ _ _ H) as Fw. pose proof (first_only _ _ _ _ HR) as Fr.
  assert (Sub : forall m, In m (marks R) -> In m (marks W)) by (intros m I; unfold marks; rewrite E; destruct (marks_more R z 0 []) as [s' ->]; apply in_or_app; now left).
  constructor.
  - intros r I. unfold took in I. apply in_map_iff in I as (m & <- & I). destruct (Fr _ I) as (i & j & Ij & Wm & Hm & Nm & Sm). pose proof (Sub _ I) as Iw.
    destruct (H i) as (j' & Ij' & Sw); [rewrite E, project_app; intros X; apply app_eq_nil in X as [X _]; contradiction|]. rewrite (numbered_one _ _ _ _ _ Ij' Ij) in Sw.
    exists i,j,(XOne.Wr (which m) (Some (fst (which m))) (view_of W m)). cbn [XOne.rk XOne.rs XOne.rv XOne.wi XOne.wk XOne.wv]. rewrite (source_is _ _ Iw), Wm. unfold view_of. rewrite Wm, Hm. cbn [fst snd].
    split; [exact Ij|]. split; [unfold written; apply in_map_iff; exists m; split; [unfold view_of; now rewrite Wm, Hm|exact Iw]|]. repeat (split; [reflexivity|]).
    split; [exists (body (project i z)); now rewrite E, project_app, body_app|]. split; [exact (script_body _ _ _ Sw)|].
    intros En. destruct Sm as [X|[X|X]]; [contradiction|rewrite (begun_open _ _ _ X) in En; discriminate|]. rewrite E, project_app in *. rewrite (full_stops _ _ _ _ X Sw), app_nil_r. now rewrite (proj2 (full_says _ _ _ X)).
  - split.
    + unfold took. rewrite map_map. cbn [XOne.rs]. rewrite (map_ext_in _ (fun m => Some (which m))) by (intros m I; now apply source_is, Sub).
      rewrite <- (map_map which Some). apply Finite.Injective_map_NoDup; [now intros x y [= ->]|]. apply (ones_apart _ R eq_refl). intros m I. destruct (Fr _ I) as (? & ? & _ & -> & _). reflexivity.
    + unfold written. rewrite map_map. cbn [XOne.wi]. apply (ones_apart _ W eq_refl). intros m I. destruct (Fw _ I) as (? & ? & _ & -> & _). reflexivity.
  - intros n u N. rewrite E, nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.
