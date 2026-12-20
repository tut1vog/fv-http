(** * ES-VI-E2-C: early responses and the streaming request/response lifecycle (ES291–ES298, ES300, INV181–INV190)

    ES-VI-E2-B ([ESStreamLife]) has requests, partial writes, aborts and
    connection generations, with an independent back-end parse commit.
    This file adds the response side on top of its conservative policy:

    - ES291 [rst]: the lifecycle state plus, per connection generation,
      the back end's final responses [r_rs] (the n-th answers the n-th
      back-end commit), an early response [r_er], a stop flag [r_stop]
      (the back end answered early and reads nothing more there), the
      number of responses the front end delivered [r_dv] and whether it
      delivered the early one [r_ed].
    - ES292: five separate events: front-end final validation
      ([LEnd]), request bytes written ([LWrite]; the fact is
      [l_wr = Tf q]), back-end parse commit ([LRead]), back-end final
      response ([RGen]) and front-end delivery ([RDel], [RDelE]).
    - ES293 [REarly]: the back end answers from the bytes it has not
      consumed ([ef]), before it commits the request they belong to.
    - ES294: after an early response the front end writes nothing more
      to that generation and the back end reads nothing more there.
    - ES295: a generation is reused only when every request there was
      answered and delivered; after an early response it never is: the
      request can be aborted and the connection closed.

    The back end's response content is a function [rf] of the message it
    committed; [ef] is its early-response decision on unread bytes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes CompStream ESStream ESStreamLife.
Import ListNotations.

Section Resp.
Variables (X H R T B P : Type).
Variable hv : X -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable fin : H -> bytes -> T -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable iv : H -> bytes -> bool.
Variable lim : H -> nat.
Variable bp : mreader B byte.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.
Variable ef : bytes -> option P.

Local Abbreviation ls := (ls H R B).
Local Abbreviation lr := (lr H R).
Local Abbreviation lev := (lev X T).
Local Abbreviation s_r := (s_r H R B).
Local Abbreviation s_gen := (s_gen H R B).
Local Abbreviation s_ids := (s_ids H R B).
Local Abbreviation s_clo := (s_clo H R B).
Local Abbreviation s_rd := (s_rd H R B).
Local Abbreviation s_bc := (s_bc H R B).
Local Abbreviation l_h := (l_h H R).
Local Abbreviation l_wr := (l_wr H R).
Local Abbreviation l_q := (l_q H R).
Local Abbreviation l_fc := (l_fc H R).
Local Abbreviation l_ab := (l_ab H R).
Local Abbreviation l_c := (l_c H R).
Local Abbreviation lwr := (lwr H R B).
Local Abbreviation lstream := (lstream H R B).
Local Abbreviation kill := (kill H R B).
Local Abbreviation lstep := (lstep X H R T B hv fin Tf Tp iv lim bp true true true).
Local Abbreviation lrun := (lrun X H R T B hv fin Tf Tp iv lim bp true true true).
Local Abbreviation LInv := (LInv H R T B fin Tf Tp lim Obs).
Local Abbreviation ls0 := (ls0 H R B).
Local Abbreviation LStart := (LStart X T).
Local Abbreviation LHead := (LHead X T).
Local Abbreviation LData := (LData X T).
Local Abbreviation LReject := (LReject X T).
Local Abbreviation LRejEnd := (LRejEnd X T).
Local Abbreviation LAbort := (LAbort X T).
Local Abbreviation LConv := (LConv X T).
Local Abbreviation LAssign := (LAssign X T).
Local Abbreviation LWrite := (LWrite X T).
Local Abbreviation LEnd := (LEnd X T).
Local Abbreviation LFCommit := (LFCommit X T).
Local Abbreviation LClose := (LClose X T).
Local Abbreviation LRead := (LRead X T).

(** ** Frame facts of one lifecycle step *)

Ltac lcases Se :=
  match type of Se with lstep _ ?e = Some _ =>
    destruct e as [i0|i0 x|i0 d|i0 d|i0 t|i0|i0|i0 b0|i0 n|i0 t|i0|b0|b0 g0] end; cbn [ESStreamLife.lstep] in Se;
  repeat (match type of Se with
          | context [match ?t with _ => _ end] => let E := fresh "E" in destruct t eqn:E
          | context [if ?c then _ else _] => let G := fresh "G" in destruct c eqn:G
          end; try discriminate Se);
  injection Se as <-.

Lemma kill_bc s i r : s_bc (kill s i r) = s_bc s.
Proof. unfold ESStreamLife.kill. destruct (ESStreamLife.l_wr _ _ r); [destruct (ESStreamLife.l_c _ _ r) as [[? ?]|]|]; reflexivity. Qed.

Lemma kill_rd s i r : s_rd (kill s i r) = s_rd s.
Proof. unfold ESStreamLife.kill. destruct (ESStreamLife.l_wr _ _ r); [destruct (ESStreamLife.l_c _ _ r) as [[? ?]|]|]; reflexivity. Qed.

Lemma kill_gen s i r : s_gen (kill s i r) = s_gen s.
Proof. unfold ESStreamLife.kill. destruct (ESStreamLife.l_wr _ _ r); [destruct (ESStreamLife.l_c _ _ r) as [[? ?]|]|]; reflexivity. Qed.

Lemma kill_ids s i r b g : s_ids (kill s i r) b g = s_ids s b g \/
  (l_wr r = [] /\ l_c r = Some (b, g) /\ s_ids (kill s i r) b g = removelast (s_ids s b g)).
Proof.
  unfold ESStreamLife.kill. destruct (ESStreamLife.l_wr _ _ r) eqn:Ew; [destruct (ESStreamLife.l_c _ _ r) as [[b0 g0]|] eqn:Ec|];
    cbn; try (left; reflexivity).
  unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [right|left; reflexivity].
  apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. auto.
Qed.

Lemma kill_r s i0 r i : i <> i0 -> s_r (kill s i0 r) i = s_r s i.
Proof.
  intros N. unfold ESStreamLife.kill. destruct (ESStreamLife.l_wr _ _ r); [destruct (ESStreamLife.l_c _ _ r) as [[b g]|]|]; cbn; unfold upd;
    destruct (Nat.eqb_spec i i0); congruence.
Qed.

(** Back-end commits and the read position change only by a read of
    that generation, which appends one commit. *)
Lemma bc_step s e s' b g : lstep s e = Some s' ->
  (s_bc s' b g = s_bc s b g /\ s_rd s' b g = s_rd s b g) \/ (e = LRead b g /\ exists x, s_bc s' b g = s_bc s b g ++ [x]).
Proof.
  intros Se. lcases Se; cbn; rewrite ?kill_bc, ?kill_rd; try (left; split; reflexivity).
  unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [right|left; split; reflexivity].
  apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. split; [reflexivity|eexists; reflexivity].
Qed.

Lemma gen_step s e s' b : lstep s e = Some s' -> s_gen s' b = s_gen s b \/ (e = LClose b /\ s_gen s' b = S (s_gen s b)).
Proof.
  intros Se. lcases Se; cbn; rewrite ?kill_gen; try (left; reflexivity).
  unfold upd. destruct (Nat.eqb_spec b b0) as [->|N]; [right; split; reflexivity|left; reflexivity].
Qed.

Lemma clo_step s e s' b g : lstep s e = Some s' -> s_clo s b g = true -> s_clo s' b g = true.
Proof.
  intros Se C. lcases Se; cbn; try exact C; try (rewrite kill_clo; exact C).
  unfold upd2. destruct (_ && _); [reflexivity|exact C].
Qed.

(** Request ids on a generation change only by an assignment to the
    current generation or by cancelling a request with nothing written. *)
Lemma ids_step s e s' b g : lstep s e = Some s' ->
  s_ids s' b g = s_ids s b g \/
  (exists i, e = LAssign i b /\ g = s_gen s b /\ s_ids s' b g = s_ids s b g ++ [i]) \/
  (exists i r, s_r s i = Some r /\ l_wr r = [] /\ l_c r = Some (b, g) /\ l_fc r = false /\ s_ids s' b g = removelast (s_ids s b g)).
Proof.
  intros Se. lcases Se; cbn; try (left; reflexivity).
  all: try (match goal with |- context [ESStreamLife.kill _ _ _ ?s ?i ?r] =>
         destruct (kill_ids s i r b g) as [K|(Kw & Kc & K)]; [left; exact K|right; right; exists i, r; repeat split; auto] end).
  unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g (s_gen s b0)) eqn:Eb; [right; left|left; reflexivity].
  apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. exists i0. auto.
Qed.

Lemma nth_error_firstn_lt {A} (l : list A) k n : n < k -> nth_error (firstn k l) n = nth_error l n.
Proof. revert k n. induction l as [|a l IH]; intros [|k] [|n] L; cbn; try lia; try reflexivity. apply IH. lia. Qed.

Lemma removelast_len_le {A} (l : list A) : length (removelast l) <= length l.
Proof. induction l as [|a [|b l] IH]; cbn in *; lia. Qed.

Lemma prefix_nil_r {A} (a : list A) : prefix a [] -> a = [].
Proof. intros (c & E). symmetry in E. apply app_eq_nil in E as (-> & _). reflexivity. Qed.

(** Written bytes only grow. *)
Lemma lwr_step s e s' j : LInv s -> lstep s e = Some s' -> prefix (lwr s j) (lwr s' j).
Proof.
  intros I Se. pose proof I as (A & _).
  assert (Kl : forall i0 r, s_r s i0 = Some r -> l_fc r = false -> prefix (lwr s j) (lwr (kill s i0 r) j)).
  { intros i0 r E0 F0. destruct (Nat.eq_dec j i0) as [->|N]; [|unfold ESStreamLife.lwr; rewrite kill_r by exact N; apply prefix_refl].
    unfold ESStreamLife.lwr, ESStreamLife.kill. rewrite E0. destruct (ESStreamLife.l_wr _ _ r) eqn:Ew;
      [destruct (ESStreamLife.l_c _ _ r) as [[b g]|]|]; cbn; rewrite upd_eq; cbn; rewrite ?Ew; apply prefix_refl. }
  lcases Se.
  all: try (match goal with |- prefix _ (ESStreamLife.lwr _ _ _ (ESStreamLife.kill _ _ _ _ ?i ?r) _) => apply (Kl i r); [assumption|reflexivity] end).
  all: try (unfold ESStreamLife.lwr; cbn [ESStreamLife.s_r]; apply prefix_refl).
  all: unfold ESStreamLife.lwr; cbn; unfold upd; destruct (Nat.eqb_spec j i0) as [->|N]; try apply prefix_refl.
  all: rewrite ?E; cbn; try apply prefix_refl; try apply prefix_nil.
  all: try (unfold upd2; destruct (_ && _); cbn; apply prefix_refl).
  all: try (pose proof (A i0 _ E) as (_ & _ & R3 & _); cbn in R3; apply prefix_firstn_ext; exact R3).
  pose proof (A i0 _ E) as (R1 & _). cbn in R1. destruct (R1 eq_refl) as (_ & _ & -> & _). apply prefix_refl.
Qed.

Lemma lwr_nonempty_step s e s' j : LInv s -> lstep s e = Some s' -> lwr s j <> [] -> lwr s' j <> [].
Proof. intros I Se N E. apply N. apply prefix_nil_r. rewrite <- E. exact (lwr_step s e s' j I Se). Qed.

(** ** ES291–ES295: the joint state and its events *)
Record rst := RS {
  r_l : ls;                          (** the request side, ES-VI-E2-B *)
  r_rs : nat -> nat -> list P;       (** final responses, in commit order *)
  r_er : nat -> nat -> option P;     (** an early response *)
  r_stop : nat -> nat -> bool;       (** the back end stopped reading after an early response *)
  r_dv : nat -> nat -> nat;          (** final responses delivered *)
  r_ed : nat -> nat -> bool;         (** early response delivered *)
}.

Definition rs0 : rst := RS ls0 (fun _ _ => []) (fun _ _ => None) (fun _ _ => false) (fun _ _ => 0) (fun _ _ => false).

Definition setL (s : rst) (l : ls) : rst := RS l (r_rs s) (r_er s) (r_stop s) (r_dv s) (r_ed s).

Inductive rev :=
  | RL (e : lev)          (** a request-side event *)
  | RGen (b g : nat)      (** the back end produces the final response to its next commit *)
  | REarly (b g : nat)    (** the back end answers early and stops reading *)
  | RDel (b g : nat)      (** the front end delivers the next final response *)
  | RDelE (b g : nat).    (** the front end delivers the early response *)

(** The request-side events the response side restricts: no write and
    no read on a stopped generation; a generation takes a new request
    only when every request there had its response delivered. *)
Definition rguard (s : rst) (e : lev) : bool :=
  match e with
  | ESStreamLife.LWrite _ _ i _ =>
      match s_r (r_l s) i with
      | Some r => match l_c r with Some (b, g) => negb (r_stop s b g) | None => true end
      | None => true
      end
  | ESStreamLife.LRead _ _ b g => negb (r_stop s b g)
  | ESStreamLife.LAssign _ _ _ b =>
      let g := s_gen (r_l s) b in negb (r_stop s b g) && Nat.eqb (r_dv s b g) (length (s_ids (r_l s) b g))
  | _ => true
  end.

Definition rstep (s : rst) (e : rev) : option rst :=
  let l := r_l s in
  match e with
  | RL e => if rguard s e then match lstep l e with Some l' => Some (setL s l') | None => None end else None
  | RGen b g =>
      if s_clo l b g then None else
      match nth_error (s_bc l b g) (length (r_rs s b g)) with
      | Some (m, _, _) => Some (RS l (upd2 (r_rs s) b g (r_rs s b g ++ [rf m])) (r_er s) (r_stop s) (r_dv s) (r_ed s))
      | None => None
      end
  | REarly b g =>
      if s_clo l b g || r_stop s b g || negb (Nat.eqb (length (r_rs s b g)) (length (s_bc l b g))) then None else
      match ef (skipn (s_rd l b g) (lstream l b g)) with
      | Some p => Some (RS l (r_rs s) (upd2 (r_er s) b g (Some p)) (upd2 (r_stop s) b g true) (r_dv s) (r_ed s))
      | None => None
      end
  | RDel b g =>
      if s_clo l b g || negb (Nat.ltb (r_dv s b g) (length (r_rs s b g))) then None
      else Some (RS l (r_rs s) (r_er s) (r_stop s) (upd2 (r_dv s) b g (S (r_dv s b g))) (r_ed s))
  | RDelE b g =>
      match r_er s b g with
      | Some _ => if s_clo l b g || r_ed s b g then None else Some (RS l (r_rs s) (r_er s) (r_stop s) (r_dv s) (upd2 (r_ed s) b g true))
      | None => None
      end
  end.

Fixpoint rrun (s : rst) (es : list rev) : option rst :=
  match es with
  | [] => Some s
  | e :: es' => match rstep s e with Some s' => rrun s' es' | None => None end
  end.

(** The request-side events of a run. *)
Definition levs (es : list rev) : list lev := flat_map (fun e => match e with RL e => [e] | _ => [] end) es.

(** ES296, INV190: every run's request side is a run of ES-VI-E2-B. *)
Theorem proj_rstep s e s' : rstep s e = Some s' -> lrun (r_l s) (levs [e]) = Some (r_l s').
Proof.
  destruct e as [e|b g|b g|b g|b g]; cbn [rstep levs flat_map app].
  - destruct (rguard s e); [|discriminate]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate].
    intros F. injection F as <-. cbn. rewrite E. reflexivity.
  - destruct (s_clo _ b g); [discriminate|]. destruct (nth_error _ _) as [[[m a] e]|]; [|discriminate]. intros F. injection F as <-. reflexivity.
  - destruct (_ || _ || _); [discriminate|]. destruct (ef _); [|discriminate]. intros F. injection F as <-. reflexivity.
  - destruct (_ || _); [discriminate|]. intros F. injection F as <-. reflexivity.
  - destruct (r_er s b g); [|discriminate]. destruct (_ || _); [discriminate|]. intros F. injection F as <-. reflexivity.
Qed.

Theorem proj_rrun s es s' : rrun s es = Some s' -> lrun (r_l s) (levs es) = Some (r_l s').
Proof.
  revert s. induction es as [|e es IH]; intros s Ru; cbn in Ru; [injection Ru as <-; reflexivity|].
  destruct (rstep s e) as [s1|] eqn:Se; [|discriminate Ru].
  replace (levs (e :: es)) with (levs [e] ++ levs es) by (unfold levs; cbn [flat_map]; rewrite app_nil_r; reflexivity). rewrite lrun_app, (proj_rstep s e s1 Se). exact (IH s1 Ru).
Qed.

(** ** INV181: the joint invariant *)
Definition RInv (s : rst) : Prop :=
  let l := r_l s in
  LInv l /\
  (forall b g, length (r_rs s b g) <= length (s_bc l b g)) /\
  (forall b g n p, nth_error (r_rs s b g) n = Some p -> exists m a e, nth_error (s_bc l b g) n = Some (m, a, e) /\ p = rf m) /\
  (forall b g, r_dv s b g <= length (r_rs s b g)) /\
  (forall b g, length (s_ids l b g) <= S (r_dv s b g)) /\
  (forall b g p, r_er s b g = Some p -> r_stop s b g = true /\ length (r_rs s b g) = length (s_bc l b g) /\
     S (length (s_bc l b g)) = length (s_ids l b g) /\
     exists j, nth_error (s_ids l b g) (length (s_bc l b g)) = Some j /\ lwr l j <> []) /\
  (forall b g, r_stop s b g = true -> r_er s b g <> None) /\
  (forall b g, r_ed s b g = true -> r_er s b g <> None) /\
  (forall b g, s_gen l b < g -> r_rs s b g = [] /\ r_er s b g = None /\ r_stop s b g = false /\ r_dv s b g = 0 /\ r_ed s b g = false).

Section RInvS.
Hypotheses (Mo : Mono H Tp) (Pc : PrefixC H R hd bd Tf Tp) (Fc : FinC H R T hd bd fin).
Hypotheses (Iv : IVSound H R T fin iv) (Lc : LimC H R T fin Tf lim) (Fa : Faith H R T B fin Tf bp Obs) (St : Stab B bp).
(** The back end never answers early on nothing. *)
Hypothesis EfC : ef [] = None.

Lemma lstep_inv s e s' : LInv s -> lstep s e = Some s' -> LInv s'.
Proof. exact (linv_step X H R T B hv hd bd fin Tf Tp iv lim bp Obs true true true eq_refl eq_refl eq_refl Mo Pc Fc Iv Lc Fa St s e s'). Qed.

Lemma rinv_init : RInv rs0.
Proof.
  split; [exact (linv_init H R T B fin Tf Tp lim Obs)|]. cbn.
  split; [intros; lia|]. split; [intros b g [|n] p E; discriminate E|]. split; [intros; lia|]. split; [intros; cbn; lia|].
  split; [intros b g p E; discriminate E|]. split; [intros b g E; discriminate E|]. split; [intros b g E; discriminate E|].
  intros; repeat split.
Qed.

Ltac u2 Eb := let Eg := fresh "Eg" in apply andb_true_iff in Eb as (Eb & Eg); apply Nat.eqb_eq in Eb, Eg;
  match type of Eb with ?x = _ => subst x end; match type of Eg with ?y = _ => subst y end.

(** The cancelled request is the last of its generation. *)
Lemma cancel_last s i r b g : LInv s -> s_r s i = Some r -> l_c r = Some (b, g) -> l_fc r = false ->
  s_ids s b g = removelast (s_ids s b g) ++ [i].
Proof.
  intros (A & C1 & C2 & C3 & _) E Ec F. apply last_split.
  - apply C1. exists r. auto.
  - intros Ir. pose proof (C3 b g i Ir) as F'. unfold fcj in F'. rewrite E in F'. congruence.
Qed.

Lemma rl_inv s e l' : RInv s -> rguard s e = true -> lstep (r_l s) e = Some l' -> RInv (setL s l').
Proof.
  intros (I & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8) Gd Se. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
  unfold RInv, setL. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [exact (lstep_inv _ _ _ I Se)|].
  assert (Bc : forall b g, prefix (s_bc (r_l s) b g) (s_bc l' b g)).
  { intros b g. destruct (bc_step _ _ _ b g Se) as [(-> & _)|(_ & x & ->)]; [apply prefix_refl|apply prefix_app]. }
  split; [intros b g; pose proof (prefix_len _ _ (Bc b g)); specialize (P1 b g); lia|].
  split; [intros b g n p En; destruct (P2 b g n p En) as (m & a & e0 & Eb & ->); exists m, a, e0; split; [|reflexivity];
          destruct (Bc b g) as (c & ->); rewrite nth_error_app1; [exact Eb|apply nth_error_Some; congruence]|].
  split; [exact P3|].
  split.
  { intros b g. destruct (ids_step _ _ _ b g Se) as [->|[(i & -> & -> & ->)|(i & r & E & Ew & Ec & F & ->)]]; [apply P4| |].
    - cbn in Gd. apply andb_true_iff in Gd as (_ & Gd). apply Nat.eqb_eq in Gd. rewrite length_app. cbn. lia.
    - pose proof (P4 b g). pose proof (removelast_len_le (s_ids (r_l s) b g)). lia. }
  split.
  { intros b g p Er. destruct (P5 b g p Er) as (Sp & Lr & Li & j & Ej & Nj). split; [exact Sp|].
    assert (Eb : s_bc l' b g = s_bc (r_l s) b g).
    { destruct (bc_step _ _ _ b g Se) as [(-> & _)|(-> & _)]; [reflexivity|]. cbn in Gd. rewrite Sp in Gd. discriminate Gd. }
    assert (Ei : s_ids l' b g = s_ids (r_l s) b g).
    { destruct (ids_step _ _ _ b g Se) as [->|[(i & -> & -> & _)|(i & r & E & Ew & Ec & F & _)]]; [reflexivity| |].
      - cbn in Gd. rewrite Sp in Gd. discriminate Gd.
      - exfalso. pose proof (cancel_last _ i r b g I E Ec F) as Sl. assert (Ji : j = i).
        { rewrite Sl in Ej. rewrite nth_error_app2 in Ej by (rewrite Sl, length_app in Li; cbn in Li; lia).
          rewrite Sl, length_app in Li. cbn in Li. replace (length (s_bc (r_l s) b g) - length (removelast (s_ids (r_l s) b g))) with 0 in Ej by lia.
          injection Ej as <-. reflexivity. }
        subst j. apply Nj. unfold ESStreamLife.lwr. rewrite E. exact Ew. }
    rewrite Eb, Ei. split; [exact Lr|]. split; [exact Li|]. exists j. split; [exact Ej|]. exact (lwr_nonempty_step _ _ _ j I Se Nj). }
  split; [exact P6|]. split; [exact P7|].
  intros b g L. destruct (gen_step _ _ _ b Se) as [Eg|(_ & Eg)]; rewrite Eg in L; apply P8; lia.
Qed.

Lemma remainder s b g : LInv s -> exists k, length (s_bc s b g) = k /\ k <= length (s_ids s b g) /\
  skipn (s_rd s b g) (lstream s b g) = flat_map (lwr s) (skipn k (s_ids s b g)).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Tl). destruct (Tl b g) as (k & Lk & Rd & Lb & _).
  exists k. split; [exact Lb|]. split; [exact Lk|]. rewrite (lstream_split H R B s b g k), Rd. apply skipn_len_app.
Qed.

Theorem rinv_step s e s' : RInv s -> rstep s e = Some s' -> RInv s'.
Proof.
  intros Ri Se. destruct e as [e|b g|b g|b g|b g]; cbn [rstep] in Se.
  - destruct (rguard s e) eqn:Gd; [|discriminate Se]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate Se].
    injection Se as <-. exact (rl_inv s e l' Ri Gd E).
  - pose proof Ri as (I & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8). pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
    destruct (s_clo _ b g); [discriminate Se|]. destruct (nth_error (s_bc (r_l s) b g) (length (r_rs s b g))) as [[[m a] e]|] eqn:En; [|discriminate Se].
    injection Se as <-. unfold RInv. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [exact I|].
    assert (Ln : length (r_rs s b g) < length (s_bc (r_l s) b g)) by (apply nth_error_Some; congruence).
    split; [intros b' g'; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb; rewrite length_app; cbn; lia|apply P1]|].
    split; [intros b' g' n p; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb|apply P2]|].
    { intros Ep. destruct (Nat.lt_ge_cases n (length (r_rs s b g))) as [Lt|Ge].
      - rewrite nth_error_app1 in Ep by exact Lt. exact (P2 b g n p Ep).
      - rewrite nth_error_app2 in Ep by exact Ge. destruct (n - length (r_rs s b g)) eqn:Z; [|destruct n0; discriminate Ep].
        injection Ep as <-. replace n with (length (r_rs s b g)) by lia. exists m, a, e. auto. }
    split; [intros b' g'; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb; rewrite length_app; cbn; specialize (P3 b g); lia|apply P3]|].
    split; [exact P4|].
    split; [intros b' g' p Er; destruct (P5 b' g' p Er) as (Sp & Lr & Rest); unfold upd2;
            destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb; lia|auto]|].
    split; [exact P6|]. split; [exact P7|].
    intros b' g' L. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb|apply P8, L].
    exfalso. destruct (D1 b g L) as (_ & _ & _ & Eb0). rewrite Eb0 in Ln. cbn in Ln. lia.
  - pose proof Ri as (I & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8). pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
    destruct (s_clo _ b g || r_stop s b g || negb (Nat.eqb (length (r_rs s b g)) (length (s_bc (r_l s) b g)))) eqn:G; [discriminate Se|].
    destruct (ef (skipn (s_rd (r_l s) b g) (lstream (r_l s) b g))) as [p|] eqn:Ef; [|discriminate Se]. injection Se as <-.
    apply orb_false_iff in G as (G & Gr). apply orb_false_iff in G as (_ & Gs). apply negb_false_iff, Nat.eqb_eq in Gr.
    destruct (remainder _ b g I) as (k & Lb & Lk & Ex). rewrite Ex in Ef.
    assert (Lt : k < length (s_ids (r_l s) b g)).
    { destruct (Nat.lt_ge_cases k (length (s_ids (r_l s) b g))) as [L|L]; [exact L|]. rewrite skipn_all2 in Ef by exact L. cbn in Ef. congruence. }
    destruct (nth_error (s_ids (r_l s) b g) k) as [j|] eqn:Ej; [|apply nth_error_None in Ej; lia].
    assert (Li : length (s_ids (r_l s) b g) = S k) by (specialize (P4 b g); specialize (P3 b g); lia).
    assert (Nj : lwr (r_l s) j <> []).
    { rewrite (skipn_nth _ _ _ Ej) in Ef. replace (skipn (S k) (s_ids (r_l s) b g)) with (@nil nat) in Ef
        by (symmetry; apply skipn_all2; lia). cbn in Ef. rewrite app_nil_r in Ef. intros Z. rewrite Z, EfC in Ef. discriminate Ef. }
    unfold RInv. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [exact I|]. split; [exact P1|]. split; [exact P2|]. split; [exact P3|]. split; [exact P4|].
    split; [intros b' g' p' Er; unfold upd2 in Er |- *; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb|exact (P5 b' g' p' Er)]|].
    { split; [reflexivity|]. split; [exact Gr|]. rewrite Lb. split; [lia|]. exists j. auto. }
    split; [intros b' g'; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [intros _; discriminate|apply P6]|].
    split; [intros b' g' Ed; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [discriminate|exact (P7 b' g' Ed)]|].
    intros b' g' L. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb|apply P8, L].
    exfalso. destruct (D1 b g L) as (E0 & _). rewrite E0 in Lt. cbn in Lt. lia.
  - pose proof Ri as (I & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8).
    destruct (s_clo _ b g || negb (Nat.ltb (r_dv s b g) (length (r_rs s b g)))) eqn:G; [discriminate Se|]. injection Se as <-.
    apply orb_false_iff in G as (_ & G). apply negb_false_iff, Nat.ltb_lt in G.
    unfold RInv. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [exact I|]. split; [exact P1|]. split; [exact P2|].
    split; [intros b' g'; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb; lia|apply P3]|].
    split; [intros b' g'; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb; specialize (P4 b g); lia|apply P4]|].
    split; [exact P5|]. split; [exact P6|]. split; [exact P7|].
    intros b' g' L. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb|apply P8, L].
    exfalso. destruct (P8 b g L) as (E0 & _). rewrite E0 in G. cbn in G. lia.
  - pose proof Ri as (I & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8).
    destruct (r_er s b g) as [p|] eqn:Er; [|discriminate Se]. destruct (s_clo _ b g || r_ed s b g); [discriminate Se|]. injection Se as <-.
    unfold RInv. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [exact I|]. do 6 (split; [assumption|]).
    split; [intros b' g'; unfold upd2; destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb; intros _; congruence|apply P7]|].
    intros b' g' L. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [u2 Eb|apply P8, L].
    exfalso. destruct (P8 b g L) as (_ & E0 & _). congruence.
Qed.

(** INV189: every finite interleaving keeps the joint invariant. *)
Theorem rinv_run s es s' : RInv s -> rrun s es = Some s' -> RInv s'.
Proof.
  revert s. induction es as [|e es IH]; intros s I Ru; cbn in Ru; [injection Ru as <-; exact I|].
  destruct (rstep s e) as [s1|] eqn:Se; [|discriminate Ru]. exact (IH s1 (rinv_step s e s1 I Se) Ru).
Qed.

Corollary rinv_reach es s : rrun rs0 es = Some s -> RInv s.
Proof. apply rinv_run, rinv_init. Qed.

Local Abbreviation Legal := (Legal H R T fin).

Lemma bcs s b g n m a e : LInv s -> nth_error (s_bc s b g) n = Some (m, a, e) ->
  exists j r q, nth_error (s_ids s b g) n = Some j /\ s_r s j = Some r /\ l_c r = Some (b, g) /\
    l_q r = Some q /\ Legal q /\ l_wr r = Tf q /\ Obs q m.
Proof.
  intros I En. destruct (backend_commit_sound H R T B fin Tf Tp lim Obs s b g n m a e I En) as (j & r & q & H1 & H2 & H3 & H4 & H5 & H6 & H7 & _).
  exists j, r, q. repeat split; assumption.
Qed.

(** A committed request wrote something: legal translations are longer
    than the withhold limit. *)
Lemma committed_nonempty s b g n j : LInv s -> n < length (s_bc s b g) -> nth_error (s_ids s b g) n = Some j -> lwr s j <> [].
Proof.
  intros I Ln Ej. destruct (nth_error (s_bc s b g) n) as [[[m a] e]|] eqn:En; [|apply nth_error_None in En; lia].
  destruct (bcs s b g n m a e I En) as (j' & r & q & Ej' & Er & _ & _ & (h & b0 & t & F) & Ew & _).
  rewrite Ej in Ej'. injection Ej' as <-. unfold ESStreamLife.lwr. rewrite Er, Ew. pose proof (Lc h b0 t q F) as L.
  intros Z. rewrite Z in L. cbn in L. lia.
Qed.

(** Positions already committed by the back end never move. *)
Lemma committed_ids_step s e s' b g n : LInv s -> lstep s e = Some s' -> n < length (s_bc s b g) ->
  nth_error (s_ids s' b g) n = nth_error (s_ids s b g) n.
Proof.
  intros I Se Ln. pose proof I as (_ & _ & _ & _ & _ & _ & _ & Tl). destruct (Tl b g) as (k & Lk & _ & Lb & _).
  destruct (ids_step _ _ _ b g Se) as [->|[(i & _ & _ & ->)|(i & r & E & Ew & Ec & F & ->)]]; [reflexivity| |].
  - rewrite nth_error_app1 by lia. reflexivity.
  - pose proof (cancel_last s i r b g I E Ec F) as Sl.
    assert (Lr : n < length (removelast (s_ids s b g))).
    { destruct (Nat.lt_ge_cases n (length (removelast (s_ids s b g)))) as [L|L]; [exact L|exfalso].
      assert (Li : length (s_ids s b g) = S (length (removelast (s_ids s b g)))) by (rewrite Sl at 1; rewrite length_app; cbn; lia).
      assert (Ei : nth_error (s_ids s b g) (length (removelast (s_ids s b g))) = Some i)
        by (rewrite Sl at 1; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
      apply (committed_nonempty s b g (length (removelast (s_ids s b g))) i I); [lia|exact Ei|]. unfold ESStreamLife.lwr. rewrite E. exact Ew. }
    rewrite Sl at 2. rewrite nth_error_app1 by exact Lr. reflexivity.
Qed.

(** On a generation that answered early nothing changes on the request
    side: no write, no read, no new request, no cancellation. *)
Lemma stopped_rl s e l' b g p : RInv s -> r_er s b g = Some p -> rguard s e = true -> lstep (r_l s) e = Some l' ->
  s_ids l' b g = s_ids (r_l s) b g /\ s_bc l' b g = s_bc (r_l s) b g /\ s_rd l' b g = s_rd (r_l s) b g /\
  lstream l' b g = lstream (r_l s) b g.
Proof.
  intros (I & _ & _ & _ & _ & P5 & _) Er Gd Se. destruct (P5 b g p Er) as (Sp & _ & Li & j & Ej & Nj).
  assert (Ei : s_ids l' b g = s_ids (r_l s) b g).
  { destruct (ids_step _ _ _ b g Se) as [->|[(i & -> & -> & _)|(i & r & E & Ew & Ec & F & _)]]; [reflexivity| |].
    - cbn in Gd. rewrite Sp in Gd. discriminate Gd.
    - exfalso. pose proof (cancel_last _ i r b g I E Ec F) as Sl.
      assert (Ji : j = i).
      { rewrite Sl in Ej. rewrite Sl, length_app in Li. cbn in Li.
        rewrite nth_error_app2 in Ej by lia. replace (length (s_bc (r_l s) b g) - length (removelast (s_ids (r_l s) b g))) with 0 in Ej by lia.
        injection Ej as <-. reflexivity. }
      subst j. apply Nj. unfold ESStreamLife.lwr. rewrite E. exact Ew. }
  destruct (bc_step _ _ _ b g Se) as [(Eb & Er')|(-> & _)]; [|cbn in Gd; rewrite Sp in Gd; discriminate Gd].
  split; [exact Ei|]. split; [exact Eb|]. split; [exact Er'|].
  apply (stream_frozen X H R T B hv fin Tf Tp iv lim bp Obs true true true _ e _ b g I Se).
  - intros i n r -> E Ec. cbn in Gd. rewrite E, Ec, Sp in Gd. discriminate Gd.
  - intros i -> Eg. subst g. cbn in Gd. rewrite Sp in Gd. discriminate Gd.
Qed.

(** ** INV182: delivered responses and their requests *)
Definition Deliv (s : rst) b g n p : Prop :=
  (n < r_dv s b g /\ nth_error (r_rs s b g) n = Some p) \/
  (r_ed s b g = true /\ n = length (s_bc (r_l s) b g) /\ r_er s b g = Some p).

(** A delivered final response answers the back end's n-th commit, a
    validated, legal, completely written request of that generation; a
    delivered early response answers the request the back end was
    reading, which wrote bytes and was never committed. *)
Theorem deliv_owner s b g n p : RInv s -> Deliv s b g n p ->
  exists j r, nth_error (s_ids (r_l s) b g) n = Some j /\ s_r (r_l s) j = Some r /\ l_c r = Some (b, g) /\
    ((exists q m a e, nth_error (s_bc (r_l s) b g) n = Some (m, a, e) /\ l_q r = Some q /\ Legal q /\ l_wr r = Tf q /\ Obs q m /\ p = rf m) \/
     (n = length (s_bc (r_l s) b g) /\ r_stop s b g = true /\ l_wr r <> [])).
Proof.
  intros (I & P1 & P2 & P3 & P4 & P5 & _) [(Ln & En)|(_ & -> & Er)].
  - destruct (P2 b g n p En) as (m & a & e & Eb & ->). destruct (bcs _ b g n m a e I Eb) as (j & r & q & Ej & Er & Ec & Eq & Lg & Ew & Ob).
    exists j, r. split; [exact Ej|]. split; [exact Er|]. split; [exact Ec|]. left. exists q, m, a, e. repeat split; assumption.
  - destruct (P5 b g p Er) as (Sp & _ & _ & j & Ej & Nj). pose proof I as (_ & C1 & _).
    destruct (proj1 (C1 b g j) (nth_error_In _ _ Ej)) as (r & E & Ec). exists j, r. split; [exact Ej|]. split; [exact E|].
    split; [exact Ec|]. right. split; [reflexivity|]. split; [exact Sp|]. unfold ESStreamLife.lwr in Nj. rewrite E in Nj. exact Nj.
Qed.

(** Delivery and its request are stable under every later step. *)
Theorem deliv_step s e s' b g n p : RInv s -> Deliv s b g n p -> rstep s e = Some s' ->
  Deliv s' b g n p /\ nth_error (s_ids (r_l s') b g) n = nth_error (s_ids (r_l s) b g) n.
Proof.
  intros Ri D Se. pose proof Ri as (I & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8).
  assert (Nc : n < r_dv s b g -> n < length (s_bc (r_l s) b g)) by (intros L; specialize (P3 b g); specialize (P1 b g); lia).
  destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; cbn [rstep] in Se.
  - destruct (rguard s e) eqn:Gd; [|discriminate Se]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate Se].
    injection Se as <-. unfold Deliv, setL. cbn [r_l r_rs r_er r_stop r_dv r_ed]. destruct D as [(Ln & En)|(Ed & -> & Er)].
    + split; [left; auto|]. exact (committed_ids_step _ _ _ b g n I E (Nc Ln)).
    + destruct (stopped_rl s e l' b g p Ri Er Gd E) as (Ei & Eb & _). rewrite Eb, Ei. split; [right; auto|reflexivity].
  - destruct (s_clo _ b0 g0); [discriminate Se|]. destruct (nth_error _ _) as [[[m a] e]|] eqn:En0; [|discriminate Se].
    injection Se as <-. unfold Deliv in *. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [|reflexivity].
    destruct D as [(Ln & En)|D]; [left; split; [exact Ln|]|right; exact D]. unfold upd2.
    destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|exact En]. apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst.
    rewrite nth_error_app1; [exact En|apply nth_error_Some; congruence].
  - destruct (s_clo (r_l s) b0 g0 || r_stop s b0 g0 || negb (Nat.eqb (length (r_rs s b0 g0)) (length (s_bc (r_l s) b0 g0)))) eqn:G; [discriminate Se|]. (match type of Se with context [ef ?x] => destruct (ef x) end); [|discriminate Se]. injection Se as <-.
    unfold Deliv in *. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [|reflexivity].
    destruct D as [D|(Ed & -> & Er)]; [left; exact D|right]. split; [exact Ed|]. split; [reflexivity|]. unfold upd2.
    destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|exact Er]. apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst.
    destruct (P5 b0 g0 p Er) as (Sp & _). rewrite Sp, orb_true_r in G. discriminate G.
  - destruct (_ || _); [discriminate Se|]. injection Se as <-. unfold Deliv in *. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [|reflexivity].
    destruct D as [(Ln & En)|D]; [left; split; [|exact En]|right; exact D]. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|exact Ln].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. lia.
  - destruct (r_er s b0 g0); [|discriminate Se]. destruct (_ || _); [discriminate Se|]. injection Se as <-.
    unfold Deliv in *. cbn [r_l r_rs r_er r_stop r_dv r_ed]. split; [|reflexivity].
    destruct D as [D|(Ed & En & Er)]; [left; exact D|right]. split; [|auto]. unfold upd2. destruct (_ && _); [reflexivity|exact Ed].
Qed.

(** ** INV183, INV184: response events never touch the request side *)
Theorem resp_no_request s e s' : rstep s e = Some s' -> (forall e0, e <> RL e0) -> r_l s' = r_l s.
Proof.
  intros Se N. destruct e as [e|b g|b g|b g|b g]; [destruct (N e eq_refl)| | | |]; cbn [rstep] in Se.
  - destruct (s_clo _ b g); [discriminate Se|]. destruct (nth_error _ _) as [[[m a] e]|]; [|discriminate Se]. injection Se as <-. reflexivity.
  - destruct (_ || _ || _); [discriminate Se|]. (match type of Se with context [ef ?x] => destruct (ef x) end); [|discriminate Se]. injection Se as <-. reflexivity.
  - destruct (_ || _); [discriminate Se|]. injection Se as <-. reflexivity.
  - destruct (r_er s b g); [|discriminate Se]. destruct (_ || _); [discriminate Se|]. injection Se as <-. reflexivity.
Qed.

(** INV185: request-side events, aborts included, keep every response
    fact and only extend the back end's commits. *)
Theorem rl_keeps s e s' : RInv s -> rstep s (RL e) = Some s' ->
  r_rs s' = r_rs s /\ r_er s' = r_er s /\ r_stop s' = r_stop s /\ r_dv s' = r_dv s /\ r_ed s' = r_ed s /\
  forall b g, prefix (s_bc (r_l s) b g) (s_bc (r_l s') b g).
Proof.
  intros _ Se. cbn [rstep] in Se. destruct (rguard s e); [|discriminate Se]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate Se].
  injection Se as <-. cbn. repeat split. intros b g. destruct (bc_step _ _ _ b g E) as [(-> & _)|(_ & x & ->)]; [apply prefix_refl|apply prefix_app].
Qed.

(** ES293, ES294: after an early response the generation's request side
    is frozen for every later run: no write, no read, no new request. *)
Theorem early_frozen s es s' b g p : RInv s -> r_er s b g = Some p -> rrun s es = Some s' ->
  r_er s' b g = Some p /\ s_ids (r_l s') b g = s_ids (r_l s) b g /\ s_bc (r_l s') b g = s_bc (r_l s) b g /\
  lstream (r_l s') b g = lstream (r_l s) b g.
Proof.
  revert s. induction es as [|e es IH]; intros s Ri Er Ru; cbn in Ru; [injection Ru as <-; auto|].
  destruct (rstep s e) as [s1|] eqn:Se; [|discriminate Ru].
  pose proof (rinv_step s e s1 Ri Se) as Ri1. pose proof Ri as (I & _ & _ & _ & _ & P5 & _). destruct (P5 b g p Er) as (Sp & _).
  assert (K : r_er s1 b g = Some p /\ s_ids (r_l s1) b g = s_ids (r_l s) b g /\ s_bc (r_l s1) b g = s_bc (r_l s) b g /\
              lstream (r_l s1) b g = lstream (r_l s) b g).
  { destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; cbn [rstep] in Se.
    - destruct (rguard s e) eqn:Gd; [|discriminate Se]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate Se].
      injection Se as <-. destruct (stopped_rl s e l' b g p Ri Er Gd E) as (Ei & Eb & _ & El). cbn. auto.
    - destruct (s_clo _ b0 g0); [discriminate Se|]. destruct (nth_error _ _) as [[[m a] e]|]; [|discriminate Se]. injection Se as <-. cbn. auto.
    - destruct (s_clo (r_l s) b0 g0 || r_stop s b0 g0 || negb (Nat.eqb (length (r_rs s b0 g0)) (length (s_bc (r_l s) b0 g0)))) eqn:G; [discriminate Se|]. (match type of Se with context [ef ?x] => destruct (ef x) end); [|discriminate Se]. injection Se as <-. cbn. split; [|auto].
      unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|exact Er]. apply andb_true_iff in Eb as (Eb & Eg).
      apply Nat.eqb_eq in Eb, Eg. subst. rewrite Sp, orb_true_r in G. discriminate G.
    - destruct (_ || _); [discriminate Se|]. injection Se as <-. cbn. auto.
    - destruct (r_er s b0 g0); [|discriminate Se]. destruct (_ || _); [discriminate Se|]. injection Se as <-. cbn. auto. }
  destruct K as (K1 & K2 & K3 & K4). destruct (IH s1 Ri1 K1 Ru) as (L1 & L2 & L3 & L4). rewrite L2, L3, L4, K2, K3, K4. auto.
Qed.

(** ES295: a generation that answered early is never reused. *)
Theorem early_no_reuse s i b p : RInv s -> r_er s b (s_gen (r_l s) b) = Some p -> rstep s (RL (LAssign i b)) = None.
Proof.
  intros (_ & _ & _ & _ & _ & P5 & _) Er. destruct (P5 _ _ p Er) as (Sp & _). cbn. rewrite Sp. reflexivity.
Qed.

(** ** INV186: reuse needs both sides done *)
Theorem reuse_both s i b s' : RInv s -> rstep s (RL (LAssign i b)) = Some s' ->
  let g := s_gen (r_l s) b in
  r_stop s b g = false /\ r_dv s b g = length (s_ids (r_l s) b g) /\
  forall n j, nth_error (s_ids (r_l s) b g) n = Some j ->
    exists r q m a e, s_r (r_l s) j = Some r /\ l_fc r = true /\ l_q r = Some q /\ l_wr r = Tf q /\
      nth_error (s_bc (r_l s) b g) n = Some (m, a, e) /\ Obs q m /\ Deliv s b g n (rf m).
Proof.
  intros Ri Se g. pose proof Ri as (I & P1 & P2 & P3 & P4 & _). cbn [rstep] in Se.
  destruct (rguard s (LAssign i b)) eqn:Gd; [|discriminate Se]. destruct (lstep (r_l s) (LAssign i b)) as [l'|] eqn:E; [|discriminate Se].
  cbn in Gd. apply andb_true_iff in Gd as (Gs & Gv). apply negb_true_iff in Gs. apply Nat.eqb_eq in Gv. fold g in Gs, Gv.
  split; [exact Gs|]. split; [exact Gv|]. intros n j Ej.
  destruct (reuse_boundary X H R T B hv fin Tf Tp iv lim bp Obs true true true eq_refl _ i b l' I E) as (_ & Rb).
  destruct (Rb j (nth_error_In _ _ Ej)) as (r & q & Er & Fc1 & Eq & Ew).
  assert (Ln : n < r_dv s b g) by (rewrite Gv; apply nth_error_Some; congruence).
  assert (Lr : n < length (r_rs s b g)) by (specialize (P3 b g); lia).
  destruct (nth_error (r_rs s b g) n) as [p|] eqn:En; [|apply nth_error_None in En; lia].
  destruct (P2 b g n p En) as (m & a & e & Eb & ->). destruct (bcs _ b g n m a e I Eb) as (j' & r' & q' & Ej' & Er' & _ & Eq' & _ & _ & Ob).
  rewrite Ej in Ej'. injection Ej' as <-. rewrite Er in Er'. injection Er' as <-. rewrite Eq in Eq'. injection Eq' as <-.
  exists r, q, m, a, e. split; [exact Er|]. split; [exact Fc1|]. split; [exact Eq|]. split; [exact Ew|]. split; [exact Eb|].
  split; [exact Ob|]. left. split; [exact Ln|exact En].
Qed.

(** ** INV187: a closed generation is frozen on both sides *)
Theorem closed_both s e s' b g : RInv s -> s_clo (r_l s) b g = true -> rstep s e = Some s' ->
  s_clo (r_l s') b g = true /\ lstream (r_l s') b g = lstream (r_l s) b g /\
  r_rs s' b g = r_rs s b g /\ r_er s' b g = r_er s b g /\ r_dv s' b g = r_dv s b g /\ r_ed s' b g = r_ed s b g.
Proof.
  intros (I & _) Cl Se. destruct e as [e|b0 g0|b0 g0|b0 g0|b0 g0]; cbn [rstep] in Se.
  - destruct (rguard s e); [|discriminate Se]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate Se].
    injection Se as <-. cbn. destruct (closed_frozen X H R T B hv fin Tf Tp iv lim bp Obs true true true _ e l' b g I Cl E) as (C & L). repeat split; auto.
  - destruct (s_clo _ b0 g0) eqn:C0; [discriminate Se|]. destruct (nth_error _ _) as [[[m a] e]|]; [|discriminate Se]. injection Se as <-. cbn.
    repeat split; auto. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|reflexivity].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. congruence.
  - destruct (s_clo _ b0 g0 || _ || _) eqn:G; [discriminate Se|]. (match type of Se with context [ef ?x] => destruct (ef x) end); [|discriminate Se]. injection Se as <-. cbn.
    repeat split; auto. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|reflexivity].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. rewrite Cl in G. discriminate G.
  - destruct (s_clo _ b0 g0 || _) eqn:G; [discriminate Se|]. injection Se as <-. cbn.
    repeat split; auto. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|reflexivity].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. rewrite Cl in G. discriminate G.
  - destruct (r_er s b0 g0); [|discriminate Se]. destruct (s_clo _ b0 g0 || _) eqn:G; [discriminate Se|]. injection Se as <-. cbn.
    repeat split; auto. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb; [|reflexivity].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. rewrite Cl in G. discriminate G.
Qed.

(** ** ES297, ES298: observations and conditional equivalence *)
Definition qof (l : ls) j : option R := match s_r l j with Some r => l_q r | None => None end.

(** Request observation: the final request of every request the back end
    committed, in commit order. *)
Definition ReqObs (s : rst) b g : list (option R) :=
  map (qof (r_l s)) (firstn (length (s_bc (r_l s) b g)) (s_ids (r_l s) b g)).
(** Response observation: the final responses delivered, in order, and
    the early response if delivered. *)
Definition RespObs (s : rst) b g : list P * option P :=
  (firstn (r_dv s b g) (r_rs s b g), if r_ed s b g then r_er s b g else None).
(** Lifecycle observation: per request, front-end commit, abort and
    connection generation; per generation, the current generation,
    closure and the back end's stop. *)
Definition LifeObs (s : rst) i : option (bool * bool * option (nat * nat)) :=
  option_map (fun r => (l_fc r, l_ab r, l_c r)) (s_r (r_l s) i).
Definition GenObs (s : rst) b g : nat * bool * bool := (s_gen (r_l s) b, s_clo (r_l s) b g, r_stop s b g).

(** Every commit's message is observed as the front end's final request
    of that position. *)
Theorem req_obs_sound s b g n m a e : RInv s -> nth_error (s_bc (r_l s) b g) n = Some (m, a, e) ->
  exists q, nth_error (ReqObs s b g) n = Some (Some q) /\ Legal q /\ Obs q m.
Proof.
  intros (I & _) Eb. destruct (bcs _ b g n m a e I Eb) as (j & r & q & Ej & Er & _ & Eq & Lg & _ & Ob).
  exists q. split; [|auto]. unfold ReqObs. rewrite nth_error_map, nth_error_firstn_lt, Ej.
  - cbn. unfold qof. rewrite Er, Eq. reflexivity.
  - apply nth_error_Some. congruence.
Qed.

(** The back end's responses depend on the committed message only
    through the request it stands for. *)
Definition RespC : Prop := forall q m m', Obs q m -> Obs q m' -> rf m = rf m'.

(** ES298, response level: equal request observation gives equal final
    responses at every common position. *)
Theorem resp_equiv s1 s2 b1 g1 b2 g2 : RespC -> RInv s1 -> RInv s2 -> ReqObs s1 b1 g1 = ReqObs s2 b2 g2 ->
  forall n p1 p2, nth_error (r_rs s1 b1 g1) n = Some p1 -> nth_error (r_rs s2 b2 g2) n = Some p2 -> p1 = p2.
Proof.
  intros Rc R1 R2 Eo n p1 p2 E1 E2. pose proof R1 as (_ & _ & Q1 & _). pose proof R2 as (_ & _ & Q2 & _).
  destruct (Q1 _ _ n p1 E1) as (m1 & a1 & e1 & B1 & ->). destruct (Q2 _ _ n p2 E2) as (m2 & a2 & e2 & B2 & ->).
  destruct (req_obs_sound s1 b1 g1 n m1 a1 e1 R1 B1) as (q1 & O1 & _ & Ob1).
  destruct (req_obs_sound s2 b2 g2 n m2 a2 e2 R2 B2) as (q2 & O2 & _ & Ob2).
  rewrite Eo, O2 in O1. injection O1 as <-. exact (Rc q2 m1 m2 Ob1 Ob2).
Qed.

Lemma firstn_pointwise {A} (l1 l2 : list A) k : k <= length l1 -> k <= length l2 ->
  (forall n x y, n < k -> nth_error l1 n = Some x -> nth_error l2 n = Some y -> x = y) -> firstn k l1 = firstn k l2.
Proof.
  revert l1 l2. induction k as [|k IH]; intros [|x l1] [|y l2] L1 L2 Pw; cbn in *; try reflexivity; try lia.
  rewrite (Pw 0 x y ltac:(lia) eq_refl eq_refl). f_equal. apply IH; [lia|lia|]. intros n a c L. apply (Pw (S n)). lia.
Qed.

(** ES298: request observation and delivery counts determine the final
    responses delivered. *)
Theorem es298 s1 s2 b1 g1 b2 g2 : RespC -> RInv s1 -> RInv s2 -> ReqObs s1 b1 g1 = ReqObs s2 b2 g2 ->
  r_dv s1 b1 g1 = r_dv s2 b2 g2 -> fst (RespObs s1 b1 g1) = fst (RespObs s2 b2 g2).
Proof.
  intros Rc R1 R2 Eo Ed. cbn. rewrite Ed. pose proof R1 as (_ & _ & _ & D1 & _). pose proof R2 as (_ & _ & _ & D2 & _).
  apply firstn_pointwise; [rewrite <- Ed; apply D1|apply D2|]. intros n x y _ Ex Ey. exact (resp_equiv s1 s2 b1 g1 b2 g2 Rc R1 R2 Eo n x y Ex Ey).
Qed.

(** ** The full-buffering subset: no byte of a request is written before
    its final validation *)
Definition fbguard (s : rst) (e : rev) : bool :=
  match e with
  | RL (ESStreamLife.LWrite _ _ i _) => match s_r (r_l s) i with Some r => match l_q r with Some _ => true | None => false end | None => false end
  | _ => true
  end.

Definition fbstep (s : rst) (e : rev) : option rst := if fbguard s e then rstep s e else None.

Fixpoint fbrun (s : rst) (es : list rev) : option rst :=
  match es with
  | [] => Some s
  | e :: es' => match fbstep s e with Some s' => fbrun s' es' | None => None end
  end.

Theorem fb_is_run s es s' : fbrun s es = Some s' -> rrun s es = Some s'.
Proof.
  revert s. induction es as [|e es IH]; intros s Ru; cbn in Ru |- *; [exact Ru|]. unfold fbstep in Ru.
  destruct (fbguard s e); [|discriminate Ru]. destruct (rstep s e); [apply IH, Ru|discriminate Ru].
Qed.

Definition qSome (l : ls) j : Prop := exists r q, s_r l j = Some r /\ l_q r = Some q.
Definition FBInv (s : rst) : Prop := forall j, lwr (r_l s) j <> [] -> qSome (r_l s) j.

Lemma kill_lwr l i r j : s_r l i = Some r -> lwr (kill l i r) j = lwr l j \/ lwr (kill l i r) j = [].
Proof.
  intros E. destruct (Nat.eq_dec j i) as [->|N]; [|left; unfold ESStreamLife.lwr; rewrite kill_r by exact N; reflexivity].
  unfold ESStreamLife.lwr, ESStreamLife.kill. rewrite E. destruct (ESStreamLife.l_wr _ _ r) eqn:Ew;
    [destruct (ESStreamLife.l_c _ _ r) as [[b g]|]|]; cbn; unfold upd; rewrite ?Nat.eqb_refl; cbn; rewrite ?Ew; auto.
Qed.

Lemma kill_q l i r j : s_r l i = Some r -> qSome l j -> qSome (kill l i r) j.
Proof.
  intros E (r0 & q & E0 & Eq). destruct (Nat.eq_dec j i) as [->|N]; [|exists r0, q; rewrite kill_r by exact N; auto].
  rewrite E in E0. injection E0 as <-. unfold ESStreamLife.kill. destruct (ESStreamLife.l_wr _ _ r);
    [destruct (ESStreamLife.l_c _ _ r) as [[b g]|]|]; unfold qSome;
    (eexists; exists q; split; [cbn; unfold upd; rewrite Nat.eqb_refl; reflexivity|exact Eq]).
Qed.

(** Outside writes, written bytes stay or vanish (a cancellation). *)
Lemma lwr_nowrite l e l' j : lstep l e = Some l' -> (forall i n, e <> LWrite i n) -> lwr l' j = lwr l j \/ lwr l' j = [].
Proof.
  intros Se Nw. lcases Se; try (exfalso; eapply Nw; reflexivity).
  all: try (match goal with |- context [ESStreamLife.kill _ _ _ ?l ?i ?r] => apply (kill_lwr l i r j); assumption end).
  all: unfold ESStreamLife.lwr; cbn; try (left; reflexivity).
  all: unfold upd; destruct (Nat.eqb_spec j i0) as [->|N]; [rewrite ?E|left; reflexivity]; cbn; auto.
Qed.

(** Final validation, once done, stays. *)
Lemma q_step l e l' j : LInv l -> lstep l e = Some l' -> qSome l j -> qSome l' j.
Proof.
  intros I Se Q. pose proof Q as (r0 & q0 & E0 & Eq0). lcases Se.
  all: try (match goal with |- qSome (ESStreamLife.kill _ _ _ ?l ?i ?r) ?jj => apply (kill_q l i r jj); assumption end).
  all: try (exists r0, q0; split; [cbn; exact E0|exact Eq0]).
  all: unfold qSome; cbn; unfold upd; destruct (Nat.eqb_spec j i0) as [->|N]; [|exists r0, q0; split; assumption].
  all: rewrite E0 in E; try discriminate E; injection E as ->; cbn in Eq0; try discriminate Eq0.
  all: try (eexists; exists q0; split; [reflexivity|exact Eq0]).
  all: try (eexists; eexists; split; [reflexivity|reflexivity]).
  pose proof I as (A & _). pose proof (A _ _ E0) as (R1 & _). cbn in R1. destruct (R1 eq_refl) as (_ & _ & _ & Hq & _). congruence.
Qed.

Lemma fb_inv_step s e s' : RInv s -> FBInv s -> fbstep s e = Some s' -> FBInv s'.
Proof.
  intros Ri Fb Se. pose proof Ri as (I & _). unfold fbstep in Se. destruct (fbguard s e) eqn:Gf; [|discriminate Se].
  destruct e as [e|b g|b g|b g|b g].
  - cbn [rstep] in Se. destruct (rguard s e); [|discriminate Se]. destruct (lstep (r_l s) e) as [l'|] eqn:E; [|discriminate Se].
    injection Se as <-. intros j Nj. cbn [r_l setL] in Nj |- *.
    destruct e as [i0|i0 x|i0 d|i0 d|i0 t|i0|i0|i0 b0|i0 n|i0 t|i0|b0|b0 g0];
      try (destruct (lwr_nowrite _ _ _ j E ltac:(intros ? ? F; discriminate F)) as [Ew|Ew]; [|contradiction];
           rewrite Ew in Nj; exact (q_step _ _ _ j I E (Fb j Nj))).
    cbn in Gf. cbn [ESStreamLife.lstep] in E.
    destruct (s_r (r_l s) i0) as [[[h|] bi cv wr q [|] [|] [[b g]|]]|] eqn:Ei; try discriminate E. destruct q as [q|]; [|discriminate Gf].
    destruct (_ && _ && _); [|discriminate E]. injection E as <-.
    unfold qSome. cbn. unfold upd. destruct (Nat.eqb_spec j i0) as [->|N]; [eexists; exists q; split; reflexivity|].
    apply Fb. unfold ESStreamLife.lwr in Nj |- *. cbn in Nj. unfold upd in Nj. destruct (Nat.eqb_spec j i0); [contradiction|exact Nj].
  - unfold FBInv. rewrite (resp_no_request s _ s' Se ltac:(intros ? F; discriminate F)). intros j Nj. exact (Fb j Nj).
  - unfold FBInv. rewrite (resp_no_request s _ s' Se ltac:(intros ? F; discriminate F)). intros j Nj. exact (Fb j Nj).
  - unfold FBInv. rewrite (resp_no_request s _ s' Se ltac:(intros ? F; discriminate F)). intros j Nj. exact (Fb j Nj).
  - unfold FBInv. rewrite (resp_no_request s _ s' Se ltac:(intros ? F; discriminate F)). intros j Nj. exact (Fb j Nj).
Qed.

Theorem fb_reach es s : fbrun rs0 es = Some s -> RInv s /\ FBInv s.
Proof.
  assert (G : forall s0 es s, RInv s0 -> FBInv s0 -> fbrun s0 es = Some s -> RInv s /\ FBInv s).
  { intros s0 es0. revert s0. induction es0 as [|e es0 IH]; intros s0 s1 R0 F0 Ru; cbn in Ru; [injection Ru as <-; auto|].
    destruct (fbstep s0 e) as [s2|] eqn:Se; [|discriminate Ru].
    assert (Se' : rstep s0 e = Some s2) by (unfold fbstep in Se; destruct (fbguard s0 e); [exact Se|discriminate Se]).
    exact (IH s2 s1 (rinv_step s0 e s2 R0 Se') (fb_inv_step s0 e s2 R0 F0 Se) Ru). }
  apply G; [apply rinv_init|]. intros j N. exfalso. apply N. reflexivity.
Qed.

(** The boundary: under full buffering an early response is always to a
    request that already passed final validation. *)
Theorem fb_early_validated es s b g p : fbrun rs0 es = Some s -> r_er s b g = Some p ->
  exists j, nth_error (s_ids (r_l s) b g) (length (s_bc (r_l s) b g)) = Some j /\ qSome (r_l s) j.
Proof.
  intros Ru Er. destruct (fb_reach es s Ru) as ((_ & _ & _ & _ & _ & P5 & _) & Fb).
  destruct (P5 b g p Er) as (_ & _ & _ & j & Ej & Nj). exists j. split; [exact Ej|exact (Fb j Nj)].
Qed.

(** ES292: the orders that hold.  A final response needs the back end's
    commit of its position, and that commit needs final validation and a
    complete write; delivery of a final response needs the response. *)
Theorem resp_needs_commit s b g n p : RInv s -> nth_error (r_rs s b g) n = Some p ->
  exists j r q m a e, nth_error (s_ids (r_l s) b g) n = Some j /\ s_r (r_l s) j = Some r /\
    nth_error (s_bc (r_l s) b g) n = Some (m, a, e) /\ l_q r = Some q /\ l_wr r = Tf q /\ Obs q m /\ p = rf m.
Proof.
  intros (I & _ & P2 & _) En. destruct (P2 b g n p En) as (m & a & e & Eb & ->).
  destruct (bcs _ b g n m a e I Eb) as (j & r & q & Ej & Er & _ & Eq & _ & Ew & Ob). exists j, r, q, m, a, e. repeat split; assumption.
Qed.

(** ** ES300: the main theorem *)
Local Abbreviation Concl290 := (Concl290 X H R T B hv fin Tf Tp iv lim bp Obs true true true).

Definition Concl300 (s : rst) : Prop :=
  RInv s /\ Concl290 (r_l s) /\
  (forall b g n p, Deliv s b g n p ->
     exists j r, nth_error (s_ids (r_l s) b g) n = Some j /\ s_r (r_l s) j = Some r /\ l_c r = Some (b, g) /\
       ((exists q m a e, nth_error (s_bc (r_l s) b g) n = Some (m, a, e) /\ l_q r = Some q /\ Legal q /\ l_wr r = Tf q /\ Obs q m /\ p = rf m) \/
        (n = length (s_bc (r_l s) b g) /\ r_stop s b g = true /\ l_wr r <> []))) /\
  (forall b g p, r_er s b g = Some p -> forall es s', rrun s es = Some s' ->
     r_er s' b g = Some p /\ s_ids (r_l s') b g = s_ids (r_l s) b g /\ s_bc (r_l s') b g = s_bc (r_l s) b g /\
     lstream (r_l s') b g = lstream (r_l s) b g) /\
  (forall e s', rstep s e = Some s' ->
     RInv s' /\
     (forall b g n p, Deliv s b g n p -> Deliv s' b g n p /\ nth_error (s_ids (r_l s') b g) n = nth_error (s_ids (r_l s) b g) n) /\
     ((forall e0, e <> RL e0) -> r_l s' = r_l s) /\
     (forall b g, s_clo (r_l s) b g = true -> s_clo (r_l s') b g = true /\ lstream (r_l s') b g = lstream (r_l s) b g /\
        r_rs s' b g = r_rs s b g /\ r_er s' b g = r_er s b g /\ r_dv s' b g = r_dv s b g /\ r_ed s' b g = r_ed s b g)).

Theorem es300 es s : rrun rs0 es = Some s -> Concl300 s.
Proof.
  intros Ru. pose proof (rinv_reach es s Ru) as Ri. split; [exact Ri|].
  split; [exact (es290 X H R T B hv hd bd fin Tf Tp iv lim bp Obs true true true eq_refl eq_refl eq_refl Mo Pc Fc Iv Lc Fa St
                  (levs es) (r_l s) (proj_rrun rs0 es s Ru))|].
  split; [intros b g n p D; exact (deliv_owner s b g n p Ri D)|].
  split; [intros b g p Er es' s' Ru'; exact (early_frozen s es' s' b g p Ri Er Ru')|].
  intros e s' Se. split; [exact (rinv_step s e s' Ri Se)|].
  split; [intros b g n p D; exact (deliv_step s e s' b g n p Ri D Se)|].
  split; [intros N; exact (resp_no_request s e s' Se N)|].
  intros b g Cl. exact (closed_both s e s' b g Ri Cl Se).
Qed.

(** INV190: every run's request side satisfies ES290. *)
Corollary inv190 es s : rrun rs0 es = Some s -> lrun ls0 (levs es) = Some (r_l s) /\ Concl290 (r_l s).
Proof.
  intros Ru. split; [exact (proj_rrun rs0 es s Ru)|]. exact (proj1 (proj2 (es300 es s Ru))).
Qed.

End RInvS.

End Resp.
