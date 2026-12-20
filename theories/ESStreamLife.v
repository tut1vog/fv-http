(** * ES-VI-E2-B: partial writes, aborts and connection lifecycle (ES281–ES288, ES290, INV171–INV179)

    ES-VI-E2-A's streaming model ([ESStream]) covers the normal-completion
    path.  This file adds what happens when a request that has already
    produced output does not complete:

    - ES281 [Realizable]: a partial request has at least one legal
      completion (prefix realizability), separate from prefix
      preservation ([ESStream.PrefixC]).
    - ES282 [IVSound]: an incremental validation [iv], checked on every
      body chunk; [IVFin] relates it to final validation.
    - ES283: three separate facts per request: front-end validation done
      ([l_q]), write complete ([l_wr] = full translation), front-end
      commit record ([l_fc]); plus the back end's own commits.
    - ES284 [LRead]: the back end reads the bytes of one connection
      generation with its own reader [bp] (an [mreader], as
      [CompStream]); a back-end commit is whatever [bp] accepts.  Nothing
      in the state makes a back-end commit imply front-end validity.
    - ES285: abort by the client ([LAbort]), rejection by incremental or
      final validation ([LReject], [LRejEnd]), connection close
      ([LClose]).
    - ES286–ES288: the conservative policy, three flags of the model:
      [chk] (incremental validation on), [wh] (withhold: before final
      validation write at most [lim h] bytes), [cl] (a connection whose
      last request is unfinished is not reused: it must be closed); a
      close moves the connection to a new generation.

    The back-end correspondence ([LInv], clause [BTile]) is a theorem
    under the contracts: the reader is faithful on translations of
    legal requests and stable under extension ([Faith], [Stab]), the
    translation preserves prefixes, and the limit is below every legal
    translation's length ([LimC]).

    Consequences: [backend_commit_sound] (INV175), [abort_shape] and
    [abort_frozen] (ES286, INV173, INV174), [no_reattribution] (INV176),
    [reuse_boundary] (ES287, INV177), [closed_frozen] (ES288, INV178),
    [linv_run] (INV179), the main theorem [es290] (ES290) and the
    projection of the normal path onto [ESStream] ([inv180], INV180). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes CompStream ESStream.
Import ListNotations.

Section Life.
Variables (X H R T B : Type).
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
Variables (chk wh cl : bool).

(** ** ES281, ES282: realizability and incremental validation *)
Definition Legal (q : R) : Prop := exists h b t, fin h b t = Some q.
Definition Realizable (h : H) (b : bytes) : Prop := exists b' t q, prefix b b' /\ fin h b' t = Some q.
Definition IVSound : Prop := forall h b, iv h b = true -> Realizable h b.
Definition IVFin : Prop := forall h b t q b', fin h b t = Some q -> prefix b' b -> iv h b' = true.
Definition LimC : Prop := forall h b t q, fin h b t = Some q -> lim h < length (Tf q).

(** The back end's reader: it never accepts nothing; on the translation
    of a legal request followed by anything it reads that request and
    stops at its end; an acceptance survives extension. *)
Definition Faith : Prop :=
  (forall m r c, bp [] <> MAcc m r c) /\
  (forall q y m r c, Legal q -> bp (Tf q ++ y) = MAcc m r c -> Obs q m /\ r = y).
Definition Stab : Prop := forall x z m r c, bp x = MAcc m r c -> bp (x ++ z) = MAcc m (r ++ z) c.

(** Realizability alone, with prefix preservation: the translation of
    a realizable partial request is a prefix of some legal translation. *)
Theorem pp_pr h b : PrefixC H R hd bd Tf Tp -> FinC H R T hd bd fin -> Realizable h b ->
  exists q, Legal q /\ PComp H R hd bd h b q /\ prefix (Tp h b) (Tf q).
Proof.
  intros Pc Fc (b' & t & q & Pb & F). destruct (Fc _ _ _ _ F) as (Hq & Bq). exists q. split; [exists h, b', t; exact F|].
  split; [split; [exact Hq|rewrite Bq; exact Pb]|]. rewrite <- Hq. apply Pc. rewrite Bq. exact Pb.
Qed.

(** A final acceptance makes its own body realizable. *)
Lemma fin_realizable h b t q : fin h b t = Some q -> Realizable h b.
Proof. intros F. exists b, t, q. split; [apply prefix_refl|exact F]. Qed.

(** ** ES283–ES285: state and events *)
Record lr := LR {
  l_h : option H; l_in : bytes; l_cv : bytes; l_wr : bytes;
  l_q : option R;           (** front-end validation done *)
  l_fc : bool;              (** front-end commit record *)
  l_ab : bool;              (** aborted or rejected *)
  l_c : option (nat * nat); (** connection and generation *)
}.

Record ls := LS {
  s_r : nat -> option lr;
  s_gen : nat -> nat;
  s_ids : nat -> nat -> list nat;
  s_clo : nat -> nat -> bool;
  s_rd : nat -> nat -> nat;
  s_bc : nat -> nat -> list (B * nat * nat);   (** back-end commits: message, start, end *)
}.

Definition ls0 : ls := LS (fun _ => None) (fun _ => 0) (fun _ _ => []) (fun _ _ => false) (fun _ _ => 0) (fun _ _ => []).

Definition upd2 {A} (f : nat -> nat -> A) (b g : nat) (a : A) : nat -> nat -> A :=
  fun b' g' => if Nat.eqb b' b && Nat.eqb g' g then a else f b' g'.

Definition setl (s : ls) i r : ls := LS (upd (s_r s) i (Some r)) (s_gen s) (s_ids s) (s_clo s) (s_rd s) (s_bc s).
Definition setids (s : ls) b g l : ls := LS (s_r s) (s_gen s) (upd2 (s_ids s) b g l) (s_clo s) (s_rd s) (s_bc s).

Definition lwr (s : ls) j : bytes := match s_r s j with Some r => l_wr r | None => [] end.
Definition lstream (s : ls) b g : bytes := flat_map (lwr s) (s_ids s b g).

Definition fcj (s : ls) j : bool := match s_r s j with Some r => l_fc r | None => false end.
Definition abj (s : ls) j : bool := match s_r s j with Some r => l_ab r | None => false end.

(** [cl]: a connection is busy while any of its requests has no front-end
    commit; without [cl], aborted requests do not keep it busy. *)
Definition busy (s : ls) b g : bool :=
  existsb (fun j => negb (fcj s j) && (cl || negb (abj s j))) (s_ids s b g).

Inductive lev :=
  | LStart (i : nat) | LHead (i : nat) (x : X) | LData (i : nat) (d : bytes) | LReject (i : nat) (d : bytes)
  | LRejEnd (i : nat) (t : T) | LAbort (i : nat) | LConv (i : nat) | LAssign (i b : nat) | LWrite (i n : nat)
  | LEnd (i : nat) (t : T) | LFCommit (i : nat) | LClose (b : nat) | LRead (b g : nat).

(** Aborting: a request with nothing written leaves its connection (it is
    cancelled); otherwise its written bytes stay where they are. *)
Definition kill (s : ls) i (r : lr) : ls :=
  match l_wr r, l_c r with
  | [], Some (b, g) => setids (setl s i (LR (l_h r) (l_in r) (l_cv r) [] (l_q r) false true None)) b g (removelast (s_ids s b g))
  | _, _ => setl s i (LR (l_h r) (l_in r) (l_cv r) (l_wr r) (l_q r) false true (l_c r))
  end.

Definition lstep (s : ls) (e : lev) : option ls :=
  match e with
  | LStart i => match s_r s i with None => Some (setl s i (LR None [] [] [] None false false None)) | Some _ => None end
  | LHead i x =>
      match s_r s i, hv x with
      | Some (LR None _ _ _ _ _ _ _), Some h =>
          if negb chk || iv h [] then Some (setl s i (LR (Some h) [] (Tp h []) [] None false false None)) else None
      | _, _ => None
      end
  | LData i d =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr None false false c) =>
          if negb chk || iv h (bi ++ d) then Some (setl s i (LR (Some h) (bi ++ d) cv wr None false false c)) else None
      | _ => None
      end
  | LReject i d =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr None false false c as r) => if chk && negb (iv h (bi ++ d)) then Some (kill s i r) else None
      | _ => None
      end
  | LRejEnd i t =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr None false false c as r) => match fin h bi t with None => Some (kill s i r) | Some _ => None end
      | _ => None
      end
  | LAbort i =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr q false false c as r) => Some (kill s i r)
      | _ => None
      end
  | LConv i =>
      match s_r s i with
      | Some (LR (Some h) bi _ wr q false false c) => Some (setl s i (LR (Some h) bi (Tp h bi) wr q false false c))
      | _ => None
      end
  | LAssign i b =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr q false false None) =>
          let g := s_gen s b in
          if s_clo s b g || busy s b g then None
          else Some (setids (setl s i (LR (Some h) bi cv wr q false false (Some (b, g)))) b g (s_ids s b g ++ [i]))
      | _ => None
      end
  | LWrite i n =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr q false false (Some (b, g))) =>
          if negb (s_clo s b g) && Nat.leb (length wr + n) (length cv) &&
             (negb wh || match q with Some _ => true | None => Nat.leb (length wr + n) (lim h) end)
          then Some (setl s i (LR (Some h) bi cv (firstn (length wr + n) cv) q false false (Some (b, g)))) else None
      | _ => None
      end
  | LEnd i t =>
      match s_r s i with
      | Some (LR (Some h) bi cv wr None false false c) =>
          match fin h bi t with Some q => Some (setl s i (LR (Some h) bi cv wr (Some q) false false c)) | None => None end
      | _ => None
      end
  | LFCommit i =>
      match s_r s i with
      | Some (LR h bi cv wr (Some q) false false (Some c)) =>
          if bytes_eqb wr (Tf q) then Some (setl s i (LR h bi cv wr (Some q) true false (Some c))) else None
      | _ => None
      end
  | LClose b =>
      let g := s_gen s b in
      Some (LS (s_r s) (upd (s_gen s) b (S g)) (s_ids s) (upd2 (s_clo s) b g true) (s_rd s) (s_bc s))
  | LRead b g =>
      let x := skipn (s_rd s b g) (lstream s b g) in
      match bp x with
      | MAcc m r _ =>
          let k := length x - length r in
          Some (LS (s_r s) (s_gen s) (s_ids s) (s_clo s) (upd2 (s_rd s) b g (s_rd s b g + k))
                   (upd2 (s_bc s) b g (s_bc s b g ++ [(m, s_rd s b g, s_rd s b g + k)])))
      | _ => None
      end
  end.

Fixpoint lrun (s : ls) (es : list lev) : option ls :=
  match es with
  | [] => Some s
  | e :: es' => match lstep s e with Some s' => lrun s' es' | None => None end
  end.

Lemma lrun_app s es1 es2 : lrun s (es1 ++ es2) = match lrun s es1 with Some s' => lrun s' es2 | None => None end.
Proof. revert s. induction es1 as [|e es1 IH]; intros s; [reflexivity|]. cbn. destruct (lstep s e); [apply IH|reflexivity]. Qed.

(** ** INV171: the joint invariant with aborts and the connection lifecycle *)
Definition LRI (r : lr) : Prop :=
  (l_h r = None -> l_in r = [] /\ l_cv r = [] /\ l_wr r = [] /\ l_q r = None /\ l_fc r = false /\ l_ab r = false /\ l_c r = None) /\
  (forall h, l_h r = Some h -> exists b', prefix b' (l_in r) /\ l_cv r = Tp h b') /\
  prefix (l_wr r) (l_cv r) /\
  (l_c r = None -> l_wr r = [] /\ l_fc r = false) /\
  (forall q, l_q r = Some q -> exists h t, l_h r = Some h /\ fin h (l_in r) t = Some q) /\
  (l_fc r = true -> l_ab r = false /\ exists q, l_q r = Some q /\ l_wr r = Tf q) /\
  (forall h, l_h r = Some h -> l_q r = None -> Realizable h (l_in r)) /\
  (forall h, l_h r = Some h -> l_q r = None -> length (l_wr r) <= lim h).

(** The back end's commits on one connection generation: the first [k]
    requests there are validated and completely written, and the [n]-th
    commit is the [n]-th of them, read exactly over its bytes. *)
Definition Done (s : ls) j : Prop := exists r q, s_r s j = Some r /\ l_q r = Some q /\ l_wr r = Tf q.

Definition BTileK (s : ls) b g k : Prop :=
  k <= length (s_ids s b g) /\ s_rd s b g = length (flat_map (lwr s) (firstn k (s_ids s b g))) /\
    length (s_bc s b g) = k /\
    forall n, n < k -> exists j r q m a e, nth_error (s_ids s b g) n = Some j /\ s_r s j = Some r /\ l_q r = Some q /\
      l_wr r = Tf q /\ nth_error (s_bc s b g) n = Some (m, a, e) /\ Obs q m /\
      a = length (flat_map (lwr s) (firstn n (s_ids s b g))) /\ e = length (flat_map (lwr s) (firstn (S n) (s_ids s b g))).

Definition BTile (s : ls) b g : Prop := exists k, BTileK s b g k.

Definition LInv (s : ls) : Prop :=
  (forall i r, s_r s i = Some r -> LRI r) /\
  (forall b g j, In j (s_ids s b g) <-> exists r, s_r s j = Some r /\ l_c r = Some (b, g)) /\
  (forall b g, NoDup (s_ids s b g)) /\
  (forall b g j, In j (removelast (s_ids s b g)) -> fcj s j = true) /\
  (forall b g, s_gen s b < g -> s_ids s b g = [] /\ s_clo s b g = false /\ s_rd s b g = 0 /\ s_bc s b g = []) /\
  (forall b g, g < s_gen s b -> s_clo s b g = true) /\
  (forall b, s_clo s b (s_gen s b) = false) /\
  (forall b g, BTile s b g).

Section Inv.
Hypotheses (Hchk : chk = true) (Hwh : wh = true) (Hcl : cl = true).
Hypotheses (Mo : Mono H Tp) (Pc : PrefixC H R hd bd Tf Tp) (Fc : FinC H R T hd bd fin).
Hypotheses (Iv : IVSound) (Lc : LimC) (Fa : Faith) (St : Stab).

Lemma linv_init : LInv ls0.
Proof.
  split; [intros i r E; discriminate E|]. split; [intros b g j; split; [intros []|intros (r & E & _); discriminate E]|].
  split; [intros; constructor|]. split; [intros b g j []|]. split; [intros; cbn; repeat split|].
  split; [intros b g L; cbn in L; lia|]. split; [reflexivity|].
  intros b g. exists 0. cbn. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. intros n L; lia.
Qed.

(** A validated request's translated and written bytes are prefixes of
    its full translation. *)
Lemma done_cv r q : LRI r -> l_q r = Some q -> prefix (l_cv r) (Tf q) /\ prefix (l_wr r) (Tf q).
Proof.
  intros (_ & R2 & R3 & _ & R5 & _) Eq. destruct (R5 q Eq) as (h & t & Eh & F). destruct (Fc _ _ _ _ F) as (Hq & Bq).
  destruct (R2 h Eh) as (b' & Pb & Ec). assert (P : prefix (l_cv r) (Tf q)) by (rewrite Ec, <- Hq; apply Pc; rewrite Bq; exact Pb).
  split; [exact P|eapply prefix_trans; [exact R3|exact P]].
Qed.

(** An unfinished request's written bytes are a strict prefix of the
    translation of some legal request. *)
Lemma unfinished_strict r : LRI r -> (forall q, l_q r = Some q -> l_wr r <> Tf q) -> l_h r <> None ->
  exists q, Legal q /\ prefix (l_wr r) (Tf q) /\ length (l_wr r) < length (Tf q).
Proof.
  intros Ri Nf Nh. pose proof Ri as (_ & R2 & R3 & _ & R5 & _ & R7 & R8).
  destruct (l_h r) as [h|] eqn:Eh; [|contradiction]. destruct (l_q r) as [q|] eqn:Eq.
  - destruct (done_cv r q Ri Eq) as (_ & Pw). exists q. split; [destruct (R5 q eq_refl) as (h' & t & _ & F); exists h', (l_in r), t; exact F|].
    split; [exact Pw|]. pose proof (prefix_len _ _ Pw) as L. destruct (Nat.eq_dec (length (l_wr r)) (length (Tf q))) as [E|N]; [|lia].
    exfalso. apply (Nf q eq_refl). apply prefix_eq_len; [exact Pw|lia].
  - destruct (R7 h eq_refl eq_refl) as (b' & t & q & Pb & F). destruct (Fc _ _ _ _ F) as (Hq & Bq).
    destruct (R2 h eq_refl) as (b'' & Pb' & Ec). exists q. split; [exists h, b', t; exact F|].
    assert (Pw : prefix (l_wr r) (Tf q)) by (eapply prefix_trans; [exact R3|rewrite Ec, <- Hq; apply Pc; rewrite Bq; eapply prefix_trans; eauto]).
    split; [exact Pw|]. pose proof (R8 h eq_refl eq_refl). pose proof (Lc _ _ _ _ F). lia.
Qed.

(** ES284 core: the reader accepts nothing on a strict prefix of a legal
    translation. *)
Lemma no_accept_strict q w m r c : Legal q -> prefix w (Tf q) -> length w < length (Tf q) -> bp w <> MAcc m r c.
Proof.
  intros Lg (z & Ez) Lt A. pose proof (St w z m r c A) as A'. rewrite <- Ez in A'.
  rewrite <- (app_nil_r (Tf q)) in A'. destruct (proj2 Fa q [] m (r ++ z) c Lg A') as (_ & E).
  apply app_eq_nil in E as (_ & ->). rewrite app_nil_r in Ez. subst w. lia.
Qed.

Lemma in_firstn_nth {A} (l : list A) k j : In j (firstn k l) -> exists n, n < k /\ nth_error l n = Some j.
Proof.
  revert k. induction l as [|a l IH]; intros k I; [rewrite firstn_nil in I; destruct I|].
  destruct k as [|k]; [destruct I|]. cbn in I. destruct I as [<-|I]; [exists 0; split; [lia|reflexivity]|].
  destruct (IH k I) as (n & L & E). exists (S n). split; [lia|exact E].
Qed.

Lemma in_firstn_nth' {A} (l : list A) k j : In j (firstn k l) -> In j l.
Proof. intros I. rewrite <- (firstn_skipn k l). apply in_or_app. left. exact I. Qed.

Lemma firstn_le_sub {A} (l : list A) n k j : n <= k -> In j (firstn n l) -> In j (firstn k l).
Proof.
  intros L I. rewrite <- (firstn_skipn n (firstn k l)). apply in_or_app. left. rewrite firstn_firstn.
  replace (Nat.min n k) with n by lia. exact I.
Qed.

(** Tiles survive any change that keeps the ids, the read state and the
    validated, completely written requests among the first [k]. *)
Lemma tile_ext s s' b g x : BTile s b g -> s_ids s' b g = s_ids s b g ++ [x] -> ~ In x (s_ids s b g) ->
  s_rd s' b g = s_rd s b g -> s_bc s' b g = s_bc s b g -> (forall j, In j (s_ids s b g) -> s_r s' j = s_r s j) -> BTile s' b g.
Proof.
  intros (k & Lk & Rd & Lb & Tl) Ei Nx Er Eb Keep. unfold BTile, BTileK. rewrite Ei, Er, Eb.
  assert (Fm : forall n, n <= k -> flat_map (lwr s') (firstn n (s_ids s b g ++ [x])) = flat_map (lwr s) (firstn n (s_ids s b g))).
  { intros n Ln. rewrite firstn_app. replace (n - length (s_ids s b g)) with 0 by lia. rewrite app_nil_r.
    apply flat_map_ext_in'. intros j I. unfold lwr. rewrite (Keep j (in_firstn_nth' _ _ _ I)). reflexivity. }
  exists k. split; [rewrite length_app; lia|]. split; [rewrite Fm by lia; exact Rd|]. split; [exact Lb|].
  intros n Ln. destruct (Tl n Ln) as (j & r & q & m & a & e & Ej & E0 & Eq & Ew & Eb0 & Ob & Ea & Ee).
  exists j, r, q, m, a, e. split; [rewrite nth_error_app1; [exact Ej|apply nth_error_Some; congruence]|].
  split; [rewrite Keep; [exact E0|exact (nth_error_In _ _ Ej)]|]. repeat split; auto. rewrite Fm by lia; exact Ea. rewrite Fm by lia; exact Ee.
Qed.

Lemma tile_frame s s' b g : BTile s b g -> s_ids s' b g = s_ids s b g -> s_rd s' b g = s_rd s b g -> s_bc s' b g = s_bc s b g ->
  (forall j r q, In j (s_ids s b g) -> s_r s j = Some r -> l_q r = Some q -> l_wr r = Tf q ->
     exists r', s_r s' j = Some r' /\ l_q r' = Some q /\ l_wr r' = Tf q) ->
  BTile s' b g.
Proof.
  intros (k & Lk & Rd & Lb & Tl) Ei Er Eb Keep. unfold BTile, BTileK. rewrite Ei, Er, Eb.
  assert (Fm : forall n, n <= k -> flat_map (lwr s') (firstn n (s_ids s b g)) = flat_map (lwr s) (firstn n (s_ids s b g))).
  { intros n Ln. apply flat_map_ext_in'. intros j I. apply (firstn_le_sub _ n k j Ln) in I.
    destruct (in_firstn_nth _ k j I) as (m & Lm & Ej). destruct (Tl m Lm) as (j' & r & q & _ & _ & _ & Ej' & Er' & Eq & Ew & _).
    rewrite Ej in Ej'. injection Ej' as <-. destruct (Keep j r q (nth_error_In _ _ Ej) Er' Eq Ew) as (r' & E' & Eq' & Ew').
    unfold lwr. rewrite Er', E', Ew, Ew'. reflexivity. }
  exists k. split; [exact Lk|]. split; [rewrite Fm by lia; exact Rd|]. split; [exact Lb|].
  intros n Ln. destruct (Tl n Ln) as (j & r & q & m & a & e & Ej & Er' & Eq & Ew & Eb' & Ob & Ea & Ee).
  destruct (Keep j r q (nth_error_In _ _ Ej) Er' Eq Ew) as (r' & E' & Eq' & Ew').
  exists j, r', q, m, a, e. repeat split; auto. rewrite Fm by lia; exact Ea. rewrite Fm by lia; exact Ee.
Qed.

(** A step that changes only request [i]'s record. *)
Lemma rec_step s i r r' : LInv s -> s_r s i = Some r -> LRI r' -> l_c r' = l_c r -> (l_fc r = true -> l_fc r' = true) ->
  (forall q, l_q r = Some q -> l_wr r = Tf q -> l_q r' = Some q /\ l_wr r' = l_wr r) -> LInv (setl s i r').
Proof.
  intros (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl) E Ri Ec Ef Ek. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros j r0. cbn. unfold upd. destruct (Nat.eqb j i); [intros Ej; injection Ej as <-; exact Ri|apply A].
  - intros b g j. cbn. rewrite C1. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|reflexivity].
    rewrite E. split; intros (r0 & E0 & B0); injection E0 as <-; [exists r'|exists r]; split; congruence.
  - exact C2.
  - intros b g j I. pose proof (C3 b g j I) as F. unfold fcj in *. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exact F].
    rewrite E in F. auto.
  - exact D1.
  - exact D2.
  - exact D3.
  - intros b g. apply (tile_frame s); [apply Tl|reflexivity..|]. intros j r0 q _ E0 Eq Ew. cbn. unfold upd.
    destruct (Nat.eqb_spec j i) as [->|N]; [|exists r0; auto]. rewrite E in E0. injection E0 as <-.
    destruct (Ek q Eq Ew) as (Eq' & Ew'). exists r'. split; [reflexivity|]. split; [exact Eq'|congruence].
Qed.

Lemma last_split {A} (l : list A) i : In i l -> ~ In i (removelast l) -> l = removelast l ++ [i].
Proof.
  intros I N. destruct l as [|a l'] eqn:El; [destruct I|]. rewrite <- El in *.
  assert (Ne : l <> []) by (rewrite El; discriminate).
  pose proof (app_removelast_last a Ne) as E. rewrite E in I. apply in_app_or in I as [I|[<-|[]]]; [contradiction|exact E].
Qed.

Lemma nodup_removelast {A} (l : list A) : NoDup l -> NoDup (removelast l).
Proof.
  intros Nd. destruct l as [|a l']; [constructor|]. rewrite (app_removelast_last a (l := a :: l')) in Nd by discriminate.
  apply NoDup_app_remove_r in Nd. exact Nd.
Qed.

Lemma firstn_removelast {A} (l : list A) k : k < length l -> firstn k (removelast l) = firstn k l.
Proof.
  revert k. induction l as [|a l IH]; intros k L; [cbn in L; lia|]. destruct l as [|b l]; [cbn in L; replace k with 0 by lia; reflexivity|].
  destruct k as [|k]; [reflexivity|]. cbn [removelast firstn]. f_equal. apply IH. cbn in L |- *. lia.
Qed.

Lemma lri_ab r : LRI r -> l_h r <> None -> LRI (LR (l_h r) (l_in r) (l_cv r) (l_wr r) (l_q r) false true (l_c r)).
Proof.
  intros (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8) Nh. unfold LRI; cbn [l_h l_in l_cv l_wr l_q l_fc l_ab l_c].
  split; [intros Eh; contradiction|].
  split; [exact R2|]. split; [exact R3|]. split; [intros Ec; split; [apply R4, Ec|reflexivity]|].
  split; [exact R5|]. split; [intros F; discriminate F|]. split; [exact R7|exact R8].
Qed.

Lemma lri_cancel r : LRI r -> l_h r <> None -> LRI (LR (l_h r) (l_in r) (l_cv r) [] (l_q r) false true None).
Proof.
  intros (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8) Nh. unfold LRI; cbn [l_h l_in l_cv l_wr l_q l_fc l_ab l_c].
  split; [intros Eh; contradiction|]. split; [exact R2|]. split; [apply prefix_nil|]. split; [intros _; split; reflexivity|].
  split; [exact R5|]. split; [intros F; discriminate F|]. split; [exact R7|intros h _ _; cbn; lia].
Qed.

Lemma kill_inv s i r : LInv s -> s_r s i = Some r -> l_h r <> None -> l_fc r = false -> LInv (kill s i r).
Proof.
  intros I E Nh Ef. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl). pose proof (A i r E) as Ri.
  unfold kill. destruct (l_wr r) as [|w0 wr'] eqn:Ew; [destruct (l_c r) as [[b g]|] eqn:Ec|].
  2: { pose proof (lri_ab r Ri Nh) as Rab. rewrite Ew, Ec in Rab. apply (rec_step s i r); [exact I|exact E|exact Rab|cbn; congruence|rewrite Ef; discriminate|].
       intros q Eq Ew'. split; [exact Eq|cbn; congruence]. }
  2: { pose proof (lri_ab r Ri Nh) as Rab. rewrite Ew in Rab. apply (rec_step s i r); [exact I|exact E|exact Rab|reflexivity|rewrite Ef; discriminate|].
       intros q Eq Ew'. split; [exact Eq|cbn; congruence]. }
  (* cancellation: [i] is the last request of (b, g) *)
  assert (Ii : In i (s_ids s b g)) by (apply C1; exists r; auto).
  assert (Ni : ~ In i (removelast (s_ids s b g))) by (intros In'; pose proof (C3 b g i In') as F; unfold fcj in F; rewrite E, Ef in F; discriminate F).
  pose proof (last_split _ _ Ii Ni) as Sp.
  assert (Hrl : forall j, j <> i -> (In j (removelast (s_ids s b g)) <-> In j (s_ids s b g))).
  { intros j N. rewrite Sp at 2. split; [intros In'; apply in_or_app; left; exact In'|intros In'; apply in_app_or in In' as [In'|[E'|[]]]; [exact In'|congruence]]. }
  set (r' := LR (l_h r) (l_in r) (l_cv r) [] (l_q r) false true None).
  assert (Ri' : LRI r') by (apply lri_cancel; assumption).
  assert (Lw : forall j, j <> i -> lwr (setids (setl s i r') b g (removelast (s_ids s b g))) j = lwr s j)
    by (intros j N; unfold lwr; cbn; unfold upd; destruct (Nat.eqb_spec j i); [contradiction|reflexivity]).
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros j r0. cbn. unfold upd. destruct (Nat.eqb j i); [intros Ej; injection Ej as <-; exact Ri'|apply A].
  - intros b' g' j. cbn. unfold upd2, upd. destruct (Nat.eqb_spec b' b) as [->|Nb]; destruct (Nat.eqb_spec g' g) as [->|Ng]; cbn;
      destruct (Nat.eqb_spec j i) as [->|Nj].
    + split; [intros In'; contradiction|intros (r0 & E0 & B0); injection E0 as <-; discriminate B0].
    + rewrite (Hrl j Nj), C1. split; intros (r0 & E0 & B0); exists r0; split; auto.
    + split; [intros In'; apply C1 in In' as (r0 & E0 & B0); rewrite E in E0; injection E0 as <-; congruence|intros (r0 & E0 & B0); injection E0 as <-; discriminate B0].
    + apply C1.
    + split; [intros In'; apply C1 in In' as (r0 & E0 & B0); rewrite E in E0; injection E0 as <-; congruence|intros (r0 & E0 & B0); injection E0 as <-; discriminate B0].
    + apply C1.
    + split; [intros In'; apply C1 in In' as (r0 & E0 & B0); rewrite E in E0; injection E0 as <-; congruence|intros (r0 & E0 & B0); injection E0 as <-; discriminate B0].
    + apply C1.
  - intros b' g'. cbn. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [|apply C2].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. apply nodup_removelast, C2.
  - intros b' g' j In'. unfold fcj. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|Nj].
    + exfalso. cbn in In'. unfold upd2 in In'. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
      * apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. apply Ni. apply in_removelast in In'. exact In'.
      * apply in_removelast in In'. apply C1 in In' as (r0 & E0 & B0). rewrite E in E0. injection E0 as <-. rewrite Ec in B0. injection B0 as -> ->.
        rewrite !Nat.eqb_refl in Eb. discriminate Eb.
    + change (fcj s j = true). cbn in In'. unfold upd2 in In'. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
      * apply (C3 b g j). apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst.
        rewrite Sp, removelast_snoc. rewrite Sp, removelast_snoc in In'. apply in_removelast in In'. exact In'.
      * exact (C3 b' g' j In').
  - intros b' g' L. cbn. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [|apply D1, L].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. destruct (D1 b g L) as (Ei & _). rewrite Ei in Ii. destruct Ii.
  - exact D2.
  - exact D3.
  - intros b' g'. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
    + apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst.
      destruct (Tl b g) as (k & Lk & Rd & Lb & T1).
      assert (Kl : k < length (s_ids s b g)).
      { destruct (Nat.eq_dec k (length (s_ids s b g))) as [Ek|]; [|lia]. exfalso.
        assert (Ln : length (removelast (s_ids s b g)) < k) by (rewrite Ek; pose proof (f_equal (@length nat) Sp) as Lsp; rewrite length_app in Lsp; cbn in Lsp; lia).
        destruct (T1 _ Ln) as (j & r0 & q & _ & _ & _ & Ej & E0 & Eq & Ew0 & _).
        remember (removelast (s_ids s b g)) as L eqn:EL. rewrite Sp, nth_error_app2, Nat.sub_diag in Ej by lia. cbn in Ej. injection Ej as <-.
        rewrite E in E0. injection E0 as <-. rewrite Ew in Ew0.
        destruct (proj1 (proj2 (proj2 (proj2 (proj2 Ri)))) q Eq) as (h' & t & _ & F). pose proof (Lc _ _ _ _ F) as Lq. rewrite <- Ew0 in Lq. cbn in Lq. lia. }
      assert (Fk : forall n, n <= k -> flat_map (lwr (setids (setl s i r') b g (removelast (s_ids s b g)))) (firstn n (removelast (s_ids s b g)))
                                    = flat_map (lwr s) (firstn n (s_ids s b g))).
      { intros n Ln. rewrite firstn_removelast by lia. apply flat_map_ext_in'. intros j In'. apply Lw. intros ->.
        apply (firstn_le_sub _ n k i Ln) in In'. destruct (in_firstn_nth _ k i In') as (m & Lm & Ej).
        destruct (T1 m Lm) as (j & r0 & q & _ & _ & _ & Ej' & E0 & Eq & Ew0 & _). rewrite Ej in Ej'. injection Ej' as <-.
        rewrite E in E0. injection E0 as <-. rewrite Ew in Ew0.
        destruct (proj1 (proj2 (proj2 (proj2 (proj2 Ri)))) q Eq) as (h' & t & _ & F). pose proof (Lc _ _ _ _ F) as Lq. rewrite <- Ew0 in Lq. cbn in Lq. lia. }
      assert (Ei' : s_ids (setids (setl s i r') b g (removelast (s_ids s b g))) b g = removelast (s_ids s b g))
        by (cbn; unfold upd2; rewrite !Nat.eqb_refl; reflexivity).
      unfold BTile, BTileK. rewrite Ei'. cbn [s_rd s_bc setids setl].
      exists k.
      split; [pose proof (f_equal (@length nat) Sp) as Lsp; rewrite length_app in Lsp; cbn in Lsp; lia|].
      split; [rewrite Fk by lia; exact Rd|]. split; [exact Lb|].
      intros n Ln. destruct (T1 n Ln) as (j & r0 & q & m & a & e & Ej & E0 & Eq & Ew0 & Eb0 & Ob & Ea & Ee).
      assert (Nj : j <> i).
      { intros ->. rewrite E in E0. injection E0 as <-. rewrite Ew in Ew0.
        destruct (proj1 (proj2 (proj2 (proj2 (proj2 Ri)))) q Eq) as (h' & t & _ & F). pose proof (Lc _ _ _ _ F) as Lq. rewrite <- Ew0 in Lq. cbn in Lq. lia. }
      exists j, r0, q, m, a, e.
      split; [pose proof (f_equal (@length nat) Sp) as Lsp; rewrite length_app in Lsp; cbn in Lsp;
              remember (removelast (s_ids s b g)) as L eqn:EL; rewrite Sp, nth_error_app1 in Ej by lia; exact Ej|].
      split; [cbn; unfold upd; destruct (Nat.eqb_spec j i); [contradiction|exact E0]|].
      split; [exact Eq|]. split; [exact Ew0|]. split; [exact Eb0|]. split; [exact Ob|].
      split; [rewrite Fk by lia; exact Ea|rewrite Fk by lia; exact Ee].
    + apply (tile_frame s); [apply Tl| | | |].
      * cbn. unfold upd2. rewrite Eb. reflexivity.
      * reflexivity.
      * reflexivity.
      * intros j r0 q In' E0 Eq Ew0. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r0; auto].
        exfalso. apply C1 in In' as (r1 & E1 & B1). rewrite E in E1. injection E1 as <-. rewrite Ec in B1. injection B1 as -> ->.
        rewrite !Nat.eqb_refl in Eb. discriminate Eb.
Qed.


Lemma new_step s i r' : LInv s -> s_r s i = None -> LRI r' -> l_c r' = None -> l_fc r' = false -> LInv (setl s i r').
Proof.
  intros (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl) E Ri Ec Ef. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - intros j r0. cbn. unfold upd. destruct (Nat.eqb j i); [intros Ej; injection Ej as <-; exact Ri|apply A].
  - intros b g j. cbn. rewrite C1. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|reflexivity].
    rewrite E. split; intros (r0 & E0 & B0); [discriminate E0|injection E0 as <-; congruence].
  - exact C2.
  - intros b g j I. pose proof (C3 b g j I) as F. unfold fcj in *. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exact F].
    rewrite E in F. discriminate F.
  - exact D1.
  - exact D2.
  - exact D3.
  - intros b g. apply (tile_frame s); [apply Tl|reflexivity..|]. intros j r0 q _ E0 Eq Ew. cbn. unfold upd.
    destruct (Nat.eqb_spec j i) as [->|N]; [congruence|exists r0; auto].
Qed.

Lemma lri_of s i r : LInv s -> s_r s i = Some r -> LRI r.
Proof. intros (A & _) E. exact (A i r E). Qed.

Local Ltac lri_tac := unfold LRI; cbn [l_h l_in l_cv l_wr l_q l_fc l_ab l_c].

Lemma prefix_antisym (a b : bytes) : prefix a b -> prefix b a -> a = b.
Proof. intros P1 P2. apply prefix_eq_len; [exact P1|exact (prefix_len _ _ P2)]. Qed.

Lemma lstream_split s b g k : lstream s b g = flat_map (lwr s) (firstn k (s_ids s b g)) ++ flat_map (lwr s) (skipn k (s_ids s b g)).
Proof. unfold lstream. rewrite <- flat_map_app, firstn_skipn. reflexivity. Qed.

Lemma skipn_len_app {A} (a c : list A) : skipn (length a) (a ++ c) = c.
Proof. induction a; [reflexivity|exact IHa]. Qed.

Lemma close_inv s b : LInv s ->
  LInv (LS (s_r s) (upd (s_gen s) b (S (s_gen s b))) (s_ids s) (upd2 (s_clo s) b (s_gen s b) true) (s_rd s) (s_bc s)).
Proof.
  intros (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl). split; [exact A|]. split; [exact C1|]. split; [exact C2|].
  split; [exact C3|]. cbn [s_gen s_clo s_ids s_rd s_bc]. split; [|split; [|split]].
  - intros b' g L. destruct (Nat.eq_dec b' b) as [->|N].
    + rewrite upd_eq in L. unfold upd2. rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq g (s_gen s b)) ltac:(lia)). cbn. apply D1. lia.
    + rewrite upd_ne in L by exact N. unfold upd2. rewrite (proj2 (Nat.eqb_neq b' b) N). cbn. apply D1, L.
  - intros b' g L. destruct (Nat.eq_dec b' b) as [->|N].
    + rewrite upd_eq in L. unfold upd2. rewrite Nat.eqb_refl. cbn. destruct (Nat.eqb_spec g (s_gen s b)) as [->|Ng]; [reflexivity|]. apply D2. lia.
    + rewrite upd_ne in L by exact N. unfold upd2. rewrite (proj2 (Nat.eqb_neq b' b) N). cbn. apply D2, L.
  - intros b'. destruct (Nat.eq_dec b' b) as [->|N].
    + rewrite upd_eq. unfold upd2. rewrite Nat.eqb_refl, (proj2 (Nat.eqb_neq (S (s_gen s b)) (s_gen s b)) ltac:(lia)). cbn.
      apply (D1 b (S (s_gen s b))). lia.
    + rewrite upd_ne by exact N. unfold upd2. rewrite (proj2 (Nat.eqb_neq b' b) N). cbn. apply D3.
  - intros b' g. apply (tile_frame s); [apply Tl|reflexivity..|]. intros j r q _ E Eq Ew. exists r. auto.
Qed.

Lemma skipn_nth {A} (l : list A) k j : nth_error l k = Some j -> skipn k l = j :: skipn (S k) l.
Proof. revert k. induction l as [|a l IH]; intros [|k] E; cbn in *; try discriminate; [injection E as ->; reflexivity|apply IH, E]. Qed.

Lemma firstn_nth {A} (l : list A) k j : nth_error l k = Some j -> firstn (S k) l = firstn k l ++ [j].
Proof.
  revert k. induction l as [|a l IH]; intros [|k] E; cbn in *; try discriminate; [injection E as ->; reflexivity|].
  rewrite (IH k E). reflexivity.
Qed.

(** ES284 core: what the back end reads next on a generation is exactly
    the next validated, completely written request there. *)
Lemma read_next s b g m r c : LInv s -> bp (skipn (s_rd s b g) (lstream s b g)) = MAcc m r c ->
  exists k j rj q, BTileK s b g k /\ nth_error (s_ids s b g) k = Some j /\ s_r s j = Some rj /\ l_q rj = Some q /\
    l_wr rj = Tf q /\ Obs q m /\ length (skipn (s_rd s b g) (lstream s b g)) - length r = length (Tf q).
Proof.
  intros I Bp. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
  destruct (Tl b g) as (k & Tk). pose proof Tk as (Lk & Rd & Lb & _).
  assert (Ex : skipn (s_rd s b g) (lstream s b g) = flat_map (lwr s) (skipn k (s_ids s b g)))
    by (rewrite (lstream_split s b g k), Rd; apply skipn_len_app).
  rewrite Ex in Bp |- *. destruct (Nat.eq_dec k (length (s_ids s b g))) as [Ek|Nk].
  { exfalso. rewrite Ek, skipn_all in Bp. exact (proj1 Fa m r c Bp). }
  destruct (nth_error (s_ids s b g) k) as [j|] eqn:Ej; [|apply nth_error_None in Ej; lia].
  rewrite (skipn_nth _ _ _ Ej) in Bp |- *. cbn [flat_map] in Bp |- *.
  destruct (proj1 (C1 b g j) (nth_error_In _ _ Ej)) as (rj & Erj & Bj). pose proof (A j rj Erj) as Rj.
  assert (Lj : lwr s j = l_wr rj) by (unfold lwr; rewrite Erj; reflexivity). rewrite Lj in Bp |- *.
  assert (Last : skipn (S k) (s_ids s b g) <> [] -> exists q, l_q rj = Some q /\ l_wr rj = Tf q).
  { intros Ne. destruct (skipn (S k) (s_ids s b g)) as [|j' rest] eqn:Er; [congruence|].
    assert (Ir : In j (removelast (s_ids s b g)))
      by (rewrite <- (firstn_skipn k (s_ids s b g)), (skipn_nth _ _ _ Ej), Er, removelast_app by discriminate;
          apply in_or_app; right; cbn; left; reflexivity).
    pose proof (C3 b g j Ir) as F. unfold fcj in F. rewrite Erj in F.
    destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Rj))))) F) as (_ & q' & Eq' & Ew'). exists q'. auto. }
  assert (Dn : exists q, l_q rj = Some q /\ l_wr rj = Tf q).
  { destruct (skipn (S k) (s_ids s b g)) as [|j' rest] eqn:Er; [|apply Last; discriminate].
    change (flat_map (lwr s) []) with (@nil byte) in Bp. rewrite app_nil_r in Bp.
    assert (Nh : l_h rj <> None) by (intros Eh; destruct (proj1 Rj Eh) as (_ & _ & _ & _ & _ & _ & Ec); congruence).
    destruct (l_q rj) as [q|] eqn:Eq; [destruct (bytes_eqb (l_wr rj) (Tf q)) eqn:Bq;
      [exists q; split; [reflexivity|apply bytes_eqb_eq, Bq]|]|].
    - exfalso. assert (Nf : forall q0, l_q rj = Some q0 -> l_wr rj <> Tf q0).
      { intros q0 Eq0 Ew0. rewrite Eq in Eq0. injection Eq0 as <-. rewrite Ew0 in Bq.
        rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Bq. discriminate Bq. }
      destruct (unfinished_strict rj Rj Nf Nh) as (q0 & Lg & Pw & Lw). exact (no_accept_strict q0 _ m r c Lg Pw Lw Bp).
    - exfalso. assert (Nf : forall q0, l_q rj = Some q0 -> l_wr rj <> Tf q0) by (intros q0 Eq0; rewrite Eq in Eq0; discriminate Eq0).
      destruct (unfinished_strict rj Rj Nf Nh) as (q0 & Lg & Pw & Lw). exact (no_accept_strict q0 _ m r c Lg Pw Lw Bp). }
  destruct Dn as (q & Eq & Ew). destruct (proj1 (proj2 (proj2 (proj2 (proj2 Rj)))) q Eq) as (h & t & _ & F).
  rewrite Ew in Bp |- *. destruct (proj2 Fa q _ m r c (ex_intro _ h (ex_intro _ (l_in rj) (ex_intro _ t F))) Bp) as (Ob & ->).
  exists k, j, rj, q. split; [exact Tk|]. repeat split; auto. rewrite length_app. lia.
Qed.

Lemma read_inv s b g m r c : LInv s -> bp (skipn (s_rd s b g) (lstream s b g)) = MAcc m r c ->
  let k' := length (skipn (s_rd s b g) (lstream s b g)) - length r in
  LInv (LS (s_r s) (s_gen s) (s_ids s) (s_clo s) (upd2 (s_rd s) b g (s_rd s b g + k'))
           (upd2 (s_bc s) b g (s_bc s b g ++ [(m, s_rd s b g, s_rd s b g + k')]))).
Proof.
  intros I Bp k'. destruct (read_next s b g m r c I Bp) as (k & j & rj & q & Tk & Ej & Erj & Eq & Ew & Ob & Kk).
  fold k' in Kk. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
  set (s' := LS _ _ _ _ _ _). assert (Lw : lwr s' = lwr s) by reflexivity.
  split; [exact A|]. split; [exact C1|]. split; [exact C2|]. split; [exact C3|].
  split; [|split; [exact D2|split; [exact D3|]]].
  - intros b' g' L. cbn. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [|apply D1, L].
    apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. exfalso.
    destruct (D1 b g L) as (E0 & _). rewrite E0 in Ej. destruct k; discriminate Ej.
  - intros b' g'. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
    + apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst b' g'.
      destruct Tk as (Lk & Rd & Lb & Tk). unfold BTile, BTileK. rewrite Lw. cbn [s_ids s_rd s_bc s_r s'].
      unfold upd2. rewrite !Nat.eqb_refl. cbn [andb].
      assert (Ln : k < length (s_ids s b g)) by (apply nth_error_Some; congruence).
      assert (Fs : length (flat_map (lwr s) (firstn (S k) (s_ids s b g))) = s_rd s b g + k').
      { rewrite (firstn_nth _ _ _ Ej), flat_map_app, length_app, <- Rd, Kk. cbn. unfold lwr. rewrite Erj, Ew, app_nil_r. reflexivity. }
      exists (S k). split; [lia|]. split; [symmetry; exact Fs|]. split; [rewrite length_app; cbn; lia|].
      intros n Ln'. destruct (Nat.eq_dec n k) as [->|Nn].
      * exists j, rj, q, m, (s_rd s b g), (s_rd s b g + k'). repeat split; auto.
        rewrite nth_error_app2 by lia. rewrite Lb, Nat.sub_diag. reflexivity.
      * destruct (Tk n ltac:(lia)) as (j0 & r0 & q0 & m0 & a0 & e0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
        exists j0, r0, q0, m0, a0, e0. repeat split; auto. rewrite nth_error_app1 by lia. exact H5.
    + apply (tile_frame s); [apply Tl|cbn; reflexivity|cbn; unfold upd2; rewrite Eb; reflexivity|cbn; unfold upd2; rewrite Eb; reflexivity|].
      intros j0 r0 q0 _ E0 Eq0 Ew0. exists r0. auto.
Qed.

(** INV171–INV178 preserved by every step. *)
Theorem linv_step s e s' : LInv s -> lstep s e = Some s' -> LInv s'.
Proof.
  intros I Se. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
  destruct e as [i|i x|i d|i d|i t|i|i|i b|i n|i t|i|b|b g]; cbn [lstep] in Se.
  - (* LStart *) destruct (s_r s i) eqn:E; [discriminate Se|]. injection Se as <-.
    apply new_step; [exact I|exact E| |reflexivity|reflexivity]. lri_tac.
    split; [intros _; repeat split|]. split; [intros h F; discriminate F|]. split; [apply prefix_nil|].
    split; [intros _; split; reflexivity|]. split; [intros q F; discriminate F|]. split; [intros F; discriminate F|].
    split; intros h F; discriminate F.
  - (* LHead *) destruct (s_r s i) as [[[h0|] bi cv wr q fc ab c]|] eqn:E; try discriminate Se.
    destruct (hv x) as [h|]; [|discriminate Se]. destruct (negb chk || iv h []) eqn:G; [|discriminate Se]. injection Se as <-.
    pose proof (A i _ E) as (R1 & _). cbn in R1. destruct (R1 eq_refl) as (-> & -> & -> & -> & -> & -> & ->).
    eapply (rec_step s i); [exact I|exact E| |reflexivity|cbn; auto|intros q F; discriminate F].
    lri_tac. split; [intros F; discriminate F|]. split; [intros h' F; injection F as <-; exists []; split; [apply prefix_nil|reflexivity]|].
    split; [apply prefix_nil|]. split; [intros _; split; reflexivity|]. split; [intros q F; discriminate F|].
    split; [intros F; discriminate F|]. split; [|intros h' _ _; cbn; lia].
    intros h' F _. injection F as <-. apply Iv. rewrite Hchk in G. exact G.
  - (* LData *) destruct (s_r s i) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (negb chk || iv h (bi ++ d)) eqn:G; [|discriminate Se]. injection Se as <-.
    pose proof (A i _ E) as (_ & R2 & R3 & R4 & _ & _ & _ & R8). cbn in *.
    eapply (rec_step s i); [exact I|exact E| |reflexivity|cbn; auto|intros q F; discriminate F].
    lri_tac. split; [intros F; discriminate F|].
    split; [intros h' F; destruct (R2 h' F) as (b' & Pb & Ec); exists b'; split; [eapply prefix_trans; [exact Pb|apply prefix_app]|exact Ec]|].
    split; [exact R3|]. split; [exact R4|]. split; [intros q F; discriminate F|]. split; [intros F; discriminate F|].
    split; [intros h' F _; injection F as <-; apply Iv; rewrite Hchk in G; exact G|exact R8].
  - (* LReject *) destruct (s_r s i) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (chk && negb (iv h (bi ++ d))); [|discriminate Se]. injection Se as <-. apply kill_inv; [exact I|exact E|discriminate|reflexivity].
  - (* LRejEnd *) destruct (s_r s i) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t); [discriminate Se|]. injection Se as <-. apply kill_inv; [exact I|exact E|discriminate|reflexivity].
  - (* LAbort *) destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se.
    injection Se as <-. apply kill_inv; [exact I|exact E|discriminate|reflexivity].
  - (* LConv *) destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se. injection Se as <-.
    pose proof (A i _ E) as (_ & R2 & R3 & R4 & R5 & _ & R7 & R8). cbn in *.
    eapply (rec_step s i); [exact I|exact E| |reflexivity|cbn; auto|intros q' Eq _; split; [exact Eq|reflexivity]].
    lri_tac. split; [intros F; discriminate F|]. split; [intros h' F; injection F as <-; exists bi; split; [apply prefix_refl|reflexivity]|].
    split; [destruct (R2 h eq_refl) as (b' & Pb & ->); eapply prefix_trans; [exact R3|apply Mo, Pb]|].
    split; [exact R4|]. split; [exact R5|]. split; [intros F; discriminate F|]. split; [exact R7|exact R8].
  - (* LAssign *) destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (s_clo s b (s_gen s b) || busy s b (s_gen s b)) eqn:G; [discriminate Se|]. injection Se as <-.
    apply orb_false_iff in G as (Gc & Gb). set (g := s_gen s b) in *.
    pose proof (A i _ E) as Ri. pose proof Ri as (_ & R2 & R3 & R4 & R5 & _ & R7 & R8). cbn in *.
    destruct (R4 eq_refl) as (Ew & _). subst wr.
    assert (Ni : forall b' g', ~ In i (s_ids s b' g')) by (intros b' g' In'; apply C1 in In' as (r0 & E0 & B0); rewrite E in E0; injection E0 as <-; discriminate B0).
    assert (Af : forall j, In j (s_ids s b g) -> fcj s j = true).
    { intros j In'. unfold busy in Gb. rewrite Hcl in Gb. destruct (fcj s j) eqn:F; [reflexivity|].
      assert (Ex : existsb (fun j => negb (fcj s j) && (true || negb (abj s j))) (s_ids s b g) = true)
        by (apply existsb_exists; exists j; rewrite F; auto). congruence. }
    set (r' := LR (Some h) bi cv [] q false false (Some (b, g))).
    assert (Ri' : LRI r'). { unfold r'. lri_tac. split; [intros F; discriminate F|]. split; [exact R2|]. split; [exact R3|].
      split; [intros F; discriminate F|]. split; [exact R5|]. split; [intros F; discriminate F|]. split; [exact R7|exact R8]. }
    split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + intros j r0. cbn. unfold upd. destruct (Nat.eqb j i); [intros Ej; injection Ej as <-; exact Ri'|apply A].
    + intros b' g' j. cbn. unfold upd2, upd. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
      * apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst b' g'. destruct (Nat.eqb_spec j i) as [->|Nj].
        -- split; [intros _; exists r'; split; reflexivity|intros _; apply in_or_app; right; left; reflexivity].
        -- rewrite in_app_iff, C1. cbn. split; [intros [I0|[F|[]]]; [exact I0|congruence]|intros I0; left; exact I0].
      * destruct (Nat.eqb_spec j i) as [->|Nj].
        -- split; [intros I0; destruct (Ni b' g' I0)|intros (r0 & E0 & B0); injection E0 as <-; unfold r' in B0; cbn in B0; injection B0 as -> ->].
           rewrite !Nat.eqb_refl in Eb. discriminate Eb.
        -- apply C1.
    + intros b' g'. cbn. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [|apply C2].
      apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst b' g'.
      apply NoDup_app; [apply C2|constructor; [intros []|constructor]|]. intros j I1 [<-|[]]. exact (Ni b g I1).
    + intros b' g' j I0. unfold fcj. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|Nj].
      * exfalso. cbn in I0. unfold upd2 in I0. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
        -- apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. rewrite removelast_snoc in I0. exact (Ni b g I0).
        -- exact (Ni b' g' (in_removelast _ _ I0)).
      * change (fcj s j = true). cbn in I0. unfold upd2 in I0. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
        -- apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. rewrite removelast_snoc in I0. exact (Af j I0).
        -- exact (C3 b' g' j I0).
    + intros b' g' L. cbn. unfold upd2. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb; [|apply D1, L].
      apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. exfalso. unfold g in L. cbn in L. lia.
    + exact D2.
    + exact D3.
    + intros b' g'. destruct (Nat.eqb b' b && Nat.eqb g' g) eqn:Eb.
      * apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst b' g'.
        apply (tile_ext s _ b g i (Tl b g)); [cbn; unfold upd2; rewrite !Nat.eqb_refl; reflexivity|apply Ni|reflexivity|reflexivity|].
        intros j I0. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|Nj]; [destruct (Ni b g I0)|reflexivity].
      * apply (tile_frame s); [apply Tl|cbn; unfold upd2; rewrite Eb; reflexivity|reflexivity|reflexivity|].
        intros j r0 q0 I0 E0 Eq0 Ew0. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|Nj]; [destruct (Ni b' g' I0)|exists r0; auto].
  - (* LWrite *) destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] [[b g]|]]|] eqn:E; try discriminate Se.
    destruct (negb (s_clo s b g) && Nat.leb (length wr + n) (length cv) &&
              (negb wh || match q with Some _ => true | None => Nat.leb (length wr + n) (lim h) end)) eqn:G; [|discriminate Se].
    injection Se as <-. rewrite Hwh in G. cbn [negb orb] in G. apply andb_true_iff in G as (G & Gl). apply andb_true_iff in G as (_ & Gc).
    apply Nat.leb_le in Gc. pose proof (A i _ E) as Ri. pose proof Ri as (_ & R2 & R3 & R4 & R5 & _ & R7 & R8). cbn in *.
    eapply (rec_step s i); [exact I|exact E| |reflexivity|cbn; auto|].
    + lri_tac. split; [intros F; discriminate F|]. split; [exact R2|]. split; [apply prefix_firstn|].
      split; [intros F; discriminate F|]. split; [exact R5|]. split; [intros F; discriminate F|]. split; [exact R7|].
      intros h' F Nq. injection F as <-. subst q. apply Nat.leb_le in Gl. rewrite length_firstn. lia.
    + intros q0 Eq Ew. cbn in Eq, Ew |- *. split; [exact Eq|]. subst q.
      destruct (done_cv _ q0 Ri eq_refl) as (Pc0 & _). cbn in Pc0. rewrite <- Ew in Pc0.
      pose proof (prefix_antisym _ _ R3 Pc0) as Ecv. subst cv. apply firstn_all2. lia.
  - (* LEnd *) destruct (s_r s i) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t) as [q|] eqn:F; [|discriminate Se]. injection Se as <-.
    pose proof (A i _ E) as (_ & R2 & R3 & R4 & _ & _ & _ & _). cbn in *.
    eapply (rec_step s i); [exact I|exact E| |reflexivity|cbn; auto|intros q' F'; discriminate F'].
    lri_tac. split; [intros F'; discriminate F'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [intros q' F'; injection F' as <-; exists h, t; auto|]. split; [intros F'; discriminate F'|].
    split; intros h' _ F'; discriminate F'.
  - (* LFCommit *) destruct (s_r s i) as [[h bi cv wr [q|] [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (bytes_eqb wr (Tf q)) eqn:Eb; [|discriminate Se]. injection Se as <-. apply bytes_eqb_eq in Eb.
    pose proof (A i _ E) as (R1 & R2 & R3 & R4 & R5 & _ & R7 & R8). cbn in *.
    eapply (rec_step s i); [exact I|exact E| |reflexivity|cbn; auto|intros q' Eq _; split; [exact Eq|reflexivity]].
    lri_tac. split; [intros Eh; destruct (R1 Eh) as (_ & _ & _ & F & _); discriminate F|]. split; [exact R2|]. split; [exact R3|].
    split; [intros F; discriminate F|]. split; [exact R5|]. split; [intros _; split; [reflexivity|exists q; auto]|]. split; [exact R7|exact R8].
  - (* LClose *) injection Se as <-. apply close_inv, I.
  - (* LRead *) destruct (bp (skipn (s_rd s b g) (lstream s b g))) as [m r c| |] eqn:Bp; try discriminate Se.
    injection Se as <-. exact (read_inv s b g m r c I Bp).
Qed.

(** INV179: every finite interleaving of events from the empty state
    keeps the invariant. *)
Theorem linv_run s es s' : LInv s -> lrun s es = Some s' -> LInv s'.
Proof.
  revert s. induction es as [|e es IH]; intros s I Ru; cbn in Ru; [injection Ru as <-; exact I|].
  destruct (lstep s e) as [s1|] eqn:Se; [|discriminate Ru]. exact (IH s1 (linv_step s e s1 I Se) Ru).
Qed.

Corollary linv_reach es s : lrun ls0 es = Some s -> LInv s.
Proof. apply linv_run, linv_init. Qed.

(** INV175: every back-end commit, an independent parse of the
    generation's bytes by [bp], is the [n]-th request assigned there; it
    passed front-end validation, is legal, was completely written, and
    the commit covers exactly its bytes. *)
Theorem backend_commit_sound s b g n m a e : LInv s -> nth_error (s_bc s b g) n = Some (m, a, e) ->
  exists j r q, nth_error (s_ids s b g) n = Some j /\ s_r s j = Some r /\ l_c r = Some (b, g) /\
    l_q r = Some q /\ Legal q /\ l_wr r = Tf q /\ Obs q m /\
    a = length (flat_map (lwr s) (firstn n (s_ids s b g))) /\ e = a + length (Tf q).
Proof.
  intros I En. pose proof I as (A & C1 & _ & _ & _ & _ & _ & Tl). destruct (Tl b g) as (k & Lk & Rd & Lb & Tk).
  assert (Ln : n < k) by (rewrite <- Lb; apply nth_error_Some; congruence).
  destruct (Tk n Ln) as (j & r & q & m' & a' & e' & Ej & Er & Eq & Ew & Eb & Ob & Ea & Ee).
  rewrite En in Eb. injection Eb as <- <- <-.
  destruct (proj1 (C1 b g j) (nth_error_In _ _ Ej)) as (r' & Er' & Bc). rewrite Er in Er'. injection Er' as <-.
  destruct (proj1 (proj2 (proj2 (proj2 (proj2 (A j r Er))))) q Eq) as (h & t & _ & F).
  exists j, r, q. repeat split; auto. exists h, (l_in r), t. exact F.
  rewrite Ee, Ea, (firstn_nth _ _ _ Ej), flat_map_app, length_app. cbn. unfold lwr. rewrite Er, Ew, app_nil_r. reflexivity.
Qed.

(** INV176: a request whose output is not a full validated translation
    is never the subject of a back-end commit. *)
Theorem no_reattribution s b g p i r : LInv s -> nth_error (s_ids s b g) p = Some i -> s_r s i = Some r ->
  (forall q, l_q r = Some q -> l_wr r <> Tf q) -> length (s_bc s b g) <= p.
Proof.
  intros I Ep Er Nf. destruct (le_lt_dec (length (s_bc s b g)) p) as [L|L]; [exact L|exfalso].
  destruct (nth_error (s_bc s b g) p) as [[[m a] e]|] eqn:En; [|apply nth_error_None in En; lia].
  destruct (backend_commit_sound s b g p m a e I En) as (j & r' & q & Ej & Er' & _ & Eq & _ & Ew & _).
  rewrite Ep in Ej. injection Ej as <-. rewrite Er in Er'. injection Er' as <-. exact (Nf q Eq Ew).
Qed.

(** INV177: the shape of every generation's byte stream: all but the
    last request there carry a front-end commit, hence their full
    validated translation; any member's output is either its full
    validated translation or a strict prefix of the translation of some
    legal request. *)
Theorem stream_head_done s b g j : LInv s -> In j (removelast (s_ids s b g)) ->
  exists r q, s_r s j = Some r /\ l_fc r = true /\ l_q r = Some q /\ l_wr r = Tf q.
Proof.
  intros I Ij. pose proof I as (A & C1 & _ & C3 & _). pose proof (C3 b g j Ij) as F. unfold fcj in F.
  destruct (s_r s j) as [r|] eqn:Er; [|discriminate F].
  destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (A j r Er)))))) F) as (_ & q & Eq & Ew). exists r, q. auto.
Qed.

Theorem member_output s i r : LInv s -> s_r s i = Some r -> l_h r <> None ->
  (exists q, l_q r = Some q /\ Legal q /\ l_wr r = Tf q) \/
  (exists q, Legal q /\ prefix (l_wr r) (Tf q) /\ length (l_wr r) < length (Tf q)).
Proof.
  intros I Er Nh. pose proof (lri_of s i r I Er) as Ri.
  destruct (l_q r) as [q|] eqn:Eq; [destruct (bytes_eqb (l_wr r) (Tf q)) eqn:Bq|].
  - left. exists q. split; [reflexivity|]. split; [|apply bytes_eqb_eq, Bq].
    destruct (proj1 (proj2 (proj2 (proj2 (proj2 Ri)))) q Eq) as (h & t & _ & F). exists h, (l_in r), t. exact F.
  - right. apply (unfinished_strict r Ri); [|exact Nh]. intros q0 Eq0 Ew0. rewrite Eq in Eq0. injection Eq0 as <-.
    rewrite Ew0, (proj2 (bytes_eqb_eq _ _) eq_refl) in Bq. discriminate Bq.
  - right. apply (unfinished_strict r Ri); [|exact Nh]. intros q0 Eq0. rewrite Eq in Eq0. discriminate Eq0.
Qed.

(** ES286, INV173: an aborted request's output.  Either nothing was
    written and it is on no connection, or it stays the last request of
    its generation, everything before it there is fully written and
    committed, and its own bytes are a full translation or a strict
    prefix of a legal translation: the shape of [ESAbort.es_xinv]. *)
Theorem abort_shape s i r : LInv s -> s_r s i = Some r -> l_ab r = true ->
  l_fc r = false /\ l_h r <> None /\
  ((l_c r = None /\ l_wr r = []) \/
   exists b g, l_c r = Some (b, g) /\ s_ids s b g = removelast (s_ids s b g) ++ [i] /\
     lstream s b g = flat_map (lwr s) (removelast (s_ids s b g)) ++ l_wr r).
Proof.
  intros I Er Ab. pose proof I as (A & C1 & C2 & C3 & _). pose proof (A i r Er) as (R1 & _ & _ & R4 & _ & R6 & _).
  assert (Fc0 : l_fc r = false) by (destruct (l_fc r) eqn:F; [destruct (R6 eq_refl) as (Ab' & _); congruence|reflexivity]).
  assert (Nh : l_h r <> None) by (intros Eh; destruct (R1 Eh) as (_ & _ & _ & _ & _ & Ab' & _); congruence).
  split; [exact Fc0|]. split; [exact Nh|]. destruct (l_c r) as [[b g]|] eqn:Ec; [right|left; split; [reflexivity|apply R4; reflexivity]].
  exists b, g. assert (Ii : In i (s_ids s b g)) by (apply C1; exists r; auto).
  assert (Ni : ~ In i (removelast (s_ids s b g))) by (intros Ir; pose proof (C3 b g i Ir) as F; unfold fcj in F; rewrite Er in F; congruence).
  pose proof (last_split _ i Ii Ni) as Sp. split; [reflexivity|]. split; [exact Sp|]. unfold lstream. rewrite Sp at 1. rewrite flat_map_app. cbn.
  unfold lwr at 2. rewrite Er, app_nil_r. reflexivity.
Qed.

Lemma kill_r s i0 r i : i <> i0 -> s_r (kill s i0 r) i = s_r s i.
Proof.
  intros N. unfold kill. destruct (l_wr r); [destruct (l_c r) as [[b g]|]|]; cbn; unfold upd;
    destruct (Nat.eqb_spec i i0); congruence.
Qed.

(** INV174: an aborted or rejected request is frozen: no later step
    changes its record, in particular its written bytes. *)
Theorem abort_frozen s e s' i r : LInv s -> s_r s i = Some r -> l_ab r = true -> lstep s e = Some s' -> s_r s' i = Some r.
Proof.
  intros I Er Ab Se. pose proof (lri_of s i r I Er) as (R1 & _).
  assert (Nh : l_h r <> None) by (intros Eh; destruct (R1 Eh) as (_ & _ & _ & _ & _ & Ab' & _); congruence).
  destruct e; cbn [lstep] in Se;
    try (match type of Se with context [s_r s ?i0] => destruct (Nat.eq_dec i0 i) as [->|N] end).
  all: try (rewrite Er in Se; destruct r as [h0 bi0 cv0 wr0 q0 fc0 ab0 c0]; cbn in Ab, Nh; subst ab0;
            destruct h0 as [h0|]; [|congruence]; destruct q0, fc0; try destruct c0 as [[? ?]|]; discriminate Se).
  all: repeat (match type of Se with
               | context [match ?t with _ => _ end] => destruct t
               | context [if ?b then _ else _] => destruct b
               end; try discriminate Se).
  all: injection Se as <-; try (rewrite kill_r by congruence; exact Er); cbn; unfold upd;
       try (destruct (Nat.eqb_spec i i0); [congruence|exact Er]); exact Er.
Qed.

(** ES287: a connection generation takes a new request only when every
    request already there carries a front-end commit, so its stream is
    a concatenation of complete validated translations. *)
Theorem reuse_boundary s i b s' : LInv s -> lstep s (LAssign i b) = Some s' ->
  s_clo s b (s_gen s b) = false /\
  forall j, In j (s_ids s b (s_gen s b)) -> exists r q, s_r s j = Some r /\ l_fc r = true /\ l_q r = Some q /\ l_wr r = Tf q.
Proof.
  intros I Se. pose proof I as (A & _). cbn [lstep] in Se.
  destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] [c|]]|]; try discriminate Se.
  destruct (s_clo s b (s_gen s b) || busy s b (s_gen s b)) eqn:G; [discriminate Se|].
  apply orb_false_iff in G as (Gc & Gb). split; [exact Gc|]. intros j Ij.
  unfold busy in Gb. rewrite Hcl in Gb. destruct (fcj s j) eqn:F.
  - unfold fcj in F. destruct (s_r s j) as [r|] eqn:Er; [|discriminate F].
    destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (A j r Er)))))) F) as (_ & q' & Eq & Ew). exists r, q'. auto.
  - exfalso. assert (Ex : existsb (fun j => negb (fcj s j) && (true || negb (abj s j))) (s_ids s b (s_gen s b)) = true)
      by (apply existsb_exists; exists j; rewrite F; auto). congruence.
Qed.

Lemma lstream_same s i0 r0 r' b g : s_r s i0 = Some r0 -> l_wr r' = l_wr r0 -> lstream (setl s i0 r') b g = lstream s b g.
Proof.
  intros E Ew. unfold lstream. cbn [s_ids setl]. apply flat_map_ext_in'. intros j _. unfold lwr. cbn. unfold upd.
  destruct (Nat.eqb_spec j i0) as [->|_]; [rewrite E; exact Ew|reflexivity].
Qed.

Lemma lstream_out s i0 r' b g : ~ In i0 (s_ids s b g) -> lstream (setl s i0 r') b g = lstream s b g.
Proof.
  intros N. unfold lstream. cbn [s_ids setl]. apply flat_map_ext_in'. intros j Ij. unfold lwr. cbn. unfold upd.
  destruct (Nat.eqb_spec j i0) as [->|_]; [contradiction|reflexivity].
Qed.

(** Aborts and rejections never change any generation's bytes: a
    cancelled request had written nothing. *)
Lemma kill_stream s i0 r b g : LInv s -> s_r s i0 = Some r -> l_fc r = false -> lstream (kill s i0 r) b g = lstream s b g.
Proof.
  intros I E F. pose proof I as (A & C1 & C2 & C3 & _). unfold kill.
  destruct (l_wr r) as [|x w] eqn:Ew; [destruct (l_c r) as [[b0 g0]|] eqn:Ec|].
  2, 3: apply (lstream_same s i0 r); [exact E|cbn; symmetry; exact Ew].
  unfold lstream at 1. cbn [s_ids setids]. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g g0) eqn:Eb.
  - apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst b0 g0.
    assert (Ii : In i0 (s_ids s b g)) by (apply C1; exists r; auto).
    assert (Ni : ~ In i0 (removelast (s_ids s b g))) by (intros Ir; pose proof (C3 b g i0 Ir) as F'; unfold fcj in F'; rewrite E in F'; congruence).
    pose proof (last_split _ i0 Ii Ni) as Sp. unfold lstream. transitivity (flat_map (lwr s) (removelast (s_ids s b g))).
    + apply flat_map_ext_in'. intros j Ij. unfold lwr. cbn. unfold upd.
      destruct (Nat.eqb_spec j i0) as [->|_]; [contradiction|reflexivity].
    + assert (Li : lwr s i0 = []) by (unfold lwr; rewrite E, Ew; reflexivity).
      rewrite Sp at 2. rewrite flat_map_app. cbn [flat_map]. rewrite Li, !app_nil_r. reflexivity.
  - change (lstream (setl s i0 (LR (l_h r) (l_in r) (l_cv r) [] (l_q r) false true None)) b g = lstream s b g).
    apply (lstream_same s i0 r); [exact E|cbn; symmetry; exact Ew].
Qed.

Lemma kill_clo s i r : s_clo (kill s i r) = s_clo s.
Proof. unfold kill. destruct (l_wr r); [destruct (l_c r) as [[? ?]|]|]; reflexivity. Qed.

(** ES288, INV178: a closed connection generation is frozen: it stays
    closed and no step changes its bytes; new requests go only to the
    current, open generation. *)
Theorem closed_frozen s e s' b g : LInv s -> s_clo s b g = true -> lstep s e = Some s' ->
  s_clo s' b g = true /\ lstream s' b g = lstream s b g.
Proof.
  intros I Cl Se. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
  destruct e as [i0|i0 x|i0 d|i0 d|i0 t|i0|i0|i0 b0|i0 n|i0 t|i0|b0|b0 g0]; cbn [lstep] in Se.
  - destruct (s_r s i0) eqn:E; [discriminate Se|]. injection Se as <-. split; [exact Cl|]. apply lstream_out.
    intros Ii. apply C1 in Ii as (r0 & E0 & _). congruence.
  - destruct (s_r s i0) as [[[h|] bi cv wr q fc ab c]|] eqn:E; try discriminate Se. destruct (hv x); [|discriminate Se].
    destruct (negb chk || iv h []); [|discriminate Se]. injection Se as <-. split; [exact Cl|].
    apply (lstream_same s i0 _ _ b g E). cbn. pose proof (proj1 (A i0 _ E) eq_refl) as (_ & _ & Ew & _). exact (eq_sym Ew).
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (negb chk || iv h (bi ++ d)); [|discriminate Se]. injection Se as <-. split; [exact Cl|]. eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (chk && negb (iv h (bi ++ d))); [|discriminate Se]. injection Se as <-. split; [rewrite kill_clo; exact Cl|]. exact (kill_stream s i0 _ b g I E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t); [discriminate Se|]. injection Se as <-. split; [rewrite kill_clo; exact Cl|]. exact (kill_stream s i0 _ b g I E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se.
    injection Se as <-. split; [rewrite kill_clo; exact Cl|]. exact (kill_stream s i0 _ b g I E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se.
    injection Se as <-. split; [exact Cl|]. eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (s_clo s b0 (s_gen s b0) || busy s b0 (s_gen s b0)) eqn:G; [discriminate Se|]. injection Se as <-.
    apply orb_false_iff in G as (Gc & _). split; [exact Cl|].
    unfold lstream at 1. cbn [s_ids setids]. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g (s_gen s b0)) eqn:Eb.
    + apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. congruence.
    + change (lstream (setl s i0 (LR (Some h) bi cv wr q false false (Some (b0, s_gen s b0)))) b g = lstream s b g).
      eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] [[b0 g0]|]]|] eqn:E; try discriminate Se.
    destruct (negb (s_clo s b0 g0) && _ && _) eqn:G; [|discriminate Se]. injection Se as <-. split; [exact Cl|].
    apply lstream_out. intros Ii. apply C1 in Ii as (r0 & E0 & B0). rewrite E in E0. injection E0 as <-. cbn in B0.
    injection B0 as -> ->. rewrite Cl in G. discriminate G.
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t); [|discriminate Se]. injection Se as <-. split; [exact Cl|]. eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[h bi cv wr [q|] [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (bytes_eqb wr (Tf q)); [|discriminate Se]. injection Se as <-. split; [exact Cl|]. eapply (lstream_same s i0); [exact E|reflexivity].
  - injection Se as <-. split; [|reflexivity]. cbn. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g (s_gen s b0)); [reflexivity|exact Cl].
  - destruct (bp _); try discriminate Se. injection Se as <-. split; [exact Cl|reflexivity].
Qed.

(** A generation's bytes change only by writes of its own requests and
    by a request joining it. *)
Theorem stream_frozen s e s' b g : LInv s -> lstep s e = Some s' ->
  (forall i n r, e = LWrite i n -> s_r s i = Some r -> l_c r <> Some (b, g)) ->
  (forall i, e = LAssign i b -> s_gen s b <> g) ->
  lstream s' b g = lstream s b g.
Proof.
  intros I Se HW HA. pose proof I as (A & C1 & C2 & C3 & D1 & D2 & D3 & Tl).
  destruct e as [i0|i0 x|i0 d|i0 d|i0 t|i0|i0|i0 b0|i0 n|i0 t|i0|b0|b0 g0]; cbn [lstep] in Se.
  - destruct (s_r s i0) eqn:E; [discriminate Se|]. injection Se as <-. apply lstream_out.
    intros Ii. apply C1 in Ii as (r0 & E0 & _). congruence.
  - destruct (s_r s i0) as [[[h|] bi cv wr q fc ab c]|] eqn:E; try discriminate Se. destruct (hv x); [|discriminate Se].
    destruct (negb chk || iv h []); [|discriminate Se]. injection Se as <-.
    apply (lstream_same s i0 _ _ b g E). cbn. pose proof (proj1 (A i0 _ E) eq_refl) as (_ & _ & Ew & _). exact (eq_sym Ew).
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (negb chk || iv h (bi ++ d)); [|discriminate Se]. injection Se as <-. eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (chk && negb (iv h (bi ++ d))); [|discriminate Se]. injection Se as <-. exact (kill_stream s i0 _ b g I E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t); [discriminate Se|]. injection Se as <-. exact (kill_stream s i0 _ b g I E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se.
    injection Se as <-. exact (kill_stream s i0 _ b g I E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se.
    injection Se as <-. eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (s_clo s b0 (s_gen s b0) || busy s b0 (s_gen s b0)) eqn:G; [discriminate Se|]. injection Se as <-.
    apply orb_false_iff in G as (Gc & _).
    unfold lstream at 1. cbn [s_ids setids]. unfold upd2. destruct (Nat.eqb b b0 && Nat.eqb g (s_gen s b0)) eqn:Eb.
    + apply andb_true_iff in Eb as (Eb & Eg). apply Nat.eqb_eq in Eb, Eg. subst. exfalso. exact (HA i0 eq_refl eq_refl).
    + change (lstream (setl s i0 (LR (Some h) bi cv wr q false false (Some (b0, s_gen s b0)))) b g = lstream s b g).
      eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[[h|] bi cv wr q [|] [|] [[b0 g0]|]]|] eqn:E; try discriminate Se.
    destruct (negb (s_clo s b0 g0) && _ && _) eqn:G; [|discriminate Se]. injection Se as <-.
    apply lstream_out. intros Ii. apply C1 in Ii as (r0 & E0 & B0). rewrite E in E0. injection E0 as <-. cbn in B0.
    injection B0 as -> ->. exact (HW i0 n _ eq_refl E eq_refl).
  - destruct (s_r s i0) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t); [|discriminate Se]. injection Se as <-. eapply (lstream_same s i0); [exact E|reflexivity].
  - destruct (s_r s i0) as [[h bi cv wr [q|] [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (bytes_eqb wr (Tf q)); [|discriminate Se]. injection Se as <-. eapply (lstream_same s i0); [exact E|reflexivity].
  - injection Se as <-. reflexivity.
  - destruct (bp _); try discriminate Se. injection Se as <-. reflexivity.
Qed.

(** ** ES290: the main theorem of ES-VI-E2-B *)

(** Safety under aborts: every back-end commit is a validated, legal,
    completely written request read over exactly its bytes, and every
    aborted request's output stays where it was, the last thing on its
    generation, its bytes a full translation or a strict prefix of a
    legal one. *)
Definition AbortSafe (s : ls) : Prop :=
  (forall b g n m a e, nth_error (s_bc s b g) n = Some (m, a, e) ->
     exists j r q, nth_error (s_ids s b g) n = Some j /\ s_r s j = Some r /\ l_c r = Some (b, g) /\
       l_q r = Some q /\ Legal q /\ l_wr r = Tf q /\ Obs q m /\
       a = length (flat_map (lwr s) (firstn n (s_ids s b g))) /\ e = a + length (Tf q)) /\
  (forall i r, s_r s i = Some r -> l_ab r = true ->
     l_fc r = false /\ l_h r <> None /\
     ((l_c r = None /\ l_wr r = []) \/
      exists b g, l_c r = Some (b, g) /\ s_ids s b g = removelast (s_ids s b g) ++ [i] /\
        lstream s b g = flat_map (lwr s) (removelast (s_ids s b g)) ++ l_wr r)).

Definition Concl290 (s : ls) : Prop :=
  LInv s /\ AbortSafe s /\
  (forall b g p i r, nth_error (s_ids s b g) p = Some i -> s_r s i = Some r ->
     (forall q, l_q r = Some q -> l_wr r <> Tf q) -> length (s_bc s b g) <= p) /\
  (forall i r, s_r s i = Some r -> l_h r <> None ->
     (exists q, l_q r = Some q /\ Legal q /\ l_wr r = Tf q) \/
     (exists q, Legal q /\ prefix (l_wr r) (Tf q) /\ length (l_wr r) < length (Tf q))) /\
  (forall b g j, In j (removelast (s_ids s b g)) -> exists r q, s_r s j = Some r /\ l_fc r = true /\ l_q r = Some q /\ l_wr r = Tf q) /\
  (forall e s', lstep s e = Some s' ->
     LInv s' /\
     (forall i r, s_r s i = Some r -> l_ab r = true -> s_r s' i = Some r) /\
     (forall b g, s_clo s b g = true -> s_clo s' b g = true /\ lstream s' b g = lstream s b g) /\
     (forall i b, e = LAssign i b -> s_clo s b (s_gen s b) = false /\
        forall j, In j (s_ids s b (s_gen s b)) -> exists r q, s_r s j = Some r /\ l_fc r = true /\ l_q r = Some q /\ l_wr r = Tf q)).

Theorem abort_safe s : LInv s -> AbortSafe s.
Proof.
  intros I. split; [intros b g n m a e En; exact (backend_commit_sound s b g n m a e I En)|].
  intros i r Er Ab. exact (abort_shape s i r I Er Ab).
Qed.

Theorem es290 es s : lrun ls0 es = Some s -> Concl290 s.
Proof.
  intros Ru. pose proof (linv_reach es s Ru) as I. split; [exact I|]. split; [exact (abort_safe s I)|].
  split; [intros b g p i r Ep Er Nf; exact (no_reattribution s b g p i r I Ep Er Nf)|].
  split; [intros i r Er Nh; exact (member_output s i r I Er Nh)|].
  split; [intros b g j Ij; exact (stream_head_done s b g j I Ij)|].
  intros e s' Se. split; [exact (linv_step s e s' I Se)|].
  split; [intros i r Er Ab; exact (abort_frozen s e s' i r I Er Ab Se)|].
  split; [intros b g Cl; exact (closed_frozen s e s' b g I Cl Se)|].
  intros i b ->. exact (reuse_boundary s i b s' I Se).
Qed.

End Inv.

(** ** INV180: the normal path projects onto ES-VI-E2-A's model *)
Section Proj.
Hypothesis (Hcl : cl = true).

Lemma existsb_ext' {A} (f g : A -> bool) l : (forall a, f a = g a) -> existsb f l = existsb g l.
Proof. intros E. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite E, IH. reflexivity. Qed.

Definition pr (r : lr) : rq H R := RQ H R (l_h r) (l_in r) (l_cv r) (l_wr r) (l_q r) (l_fc r) (option_map fst (l_c r)).

(** [t] is the projection of [s] on generation 0. *)
Definition PRel (s : ls) (t : sst H R) : Prop :=
  (forall j, s_rq H R t j = option_map pr (s_r s j)) /\ (forall b, s_cn H R t b = s_ids s b 0).

(** The normal path: no rejection, abort, close or back-end read. *)
Definition normal (e : lev) : bool :=
  match e with LReject _ _ | LRejEnd _ _ | LAbort _ | LClose _ | LRead _ _ => false | _ => true end.

Definition NInv (s : ls) : Prop :=
  (forall b, s_gen s b = 0 /\ s_clo s b 0 = false) /\ (forall j r, s_r s j = Some r -> l_ab r = false /\ forall b g, l_c r = Some (b, g) -> g = 0).

Definition pe (e : lev) : sev X T :=
  match e with
  | LStart i => EStart X T i | LHead i x => EHead X T i x | LData i d => EData X T i d | LConv i => EConv X T i
  | LAssign i b => EAssign X T i b | LWrite i n => EWrite X T i n | LEnd i t => EEnd X T i t
  | LFCommit i => ECommit X T i | _ => EStart X T 0
  end.

Lemma prel_set s t i r : PRel s t -> PRel (setl s i r) (setr H R t i (pr r)).
Proof.
  intros (P1 & P2). split; [|exact P2]. intros j. cbn. unfold upd. destruct (Nat.eqb j i); [reflexivity|apply P1].
Qed.

Lemma ninv_set s i r : NInv s -> l_ab r = false -> (forall b g, l_c r = Some (b, g) -> g = 0) -> NInv (setl s i r).
Proof.
  intros (N1 & N2) Ab Cg. split; [exact N1|]. intros j r0. cbn. unfold upd. destruct (Nat.eqb j i); [intros E; injection E as <-; auto|apply N2].
Qed.

Theorem proj_step s t e s' : NInv s -> PRel s t -> normal e = true -> lstep s e = Some s' ->
  NInv s' /\ exists t', sstep X H R T hv fin Tf Tp t (pe e) = Some t' /\ PRel s' t'.
Proof.
  intros Ni Pr Ne Se. pose proof Pr as (P1 & P2). pose proof Ni as (N1 & N2).
  destruct e as [i|i x|i d|i d|i t0|i|i|i b|i n|i t0|i|b|b g]; try discriminate Ne; cbn [lstep] in Se; cbn [pe sstep]; rewrite ?P1.
  - destruct (s_r s i); [discriminate Se|]. injection Se as <-. split; [apply ninv_set; auto; discriminate|].
    eexists. split; [reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
  - destruct (s_r s i) as [[[h0|] bi cv wr q fc ab c]|] eqn:E; try discriminate Se. destruct (hv x) as [h|]; [|discriminate Se].
    destruct (negb chk || iv h []); [|discriminate Se]. injection Se as <-. split; [apply ninv_set; auto; discriminate|].
    eexists. split; [reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
  - destruct (s_r s i) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (negb chk || iv h (bi ++ d)); [|discriminate Se]. injection Se as <-.
    split; [apply ninv_set; auto; intros b g Ec; exact (proj2 (N2 i _ E) b g Ec)|].
    eexists. split; [reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
  - destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] c]|] eqn:E; try discriminate Se. injection Se as <-.
    split; [apply ninv_set; auto; intros b g Ec; exact (proj2 (N2 i _ E) b g Ec)|].
    eexists. split; [reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
  - destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] [c|]]|] eqn:E; try discriminate Se.
    destruct (N1 b) as (Gb & Cb). rewrite Gb, Cb in Se. cbn [orb] in Se.
    destruct (busy s b 0) eqn:Bs; [discriminate Se|]. injection Se as <-.
    assert (Bt : ESStream.busy H R t b = false).
    { unfold ESStream.busy. rewrite P2. unfold busy in Bs. rewrite Hcl in Bs. rewrite <- Bs. apply existsb_ext'. intros j.
      unfold committed, fcj. rewrite P1. destruct (s_r s j); cbn; [rewrite andb_true_r|]; reflexivity. }
    rewrite Bt. split.
    + split; [exact N1|]. intros j r0. cbn [s_r setids setl]. unfold upd. destruct (Nat.eqb j i); [intros E0; injection E0 as <-; cbn|apply N2].
      split; [reflexivity|]. intros b' g' Ec. injection Ec as _ <-. reflexivity.
    + eexists. split; [reflexivity|]. split.
      * intros j. cbn. unfold upd. destruct (Nat.eqb j i); [reflexivity|apply P1].
      * intros b'. cbn. unfold upd, upd2. destruct (Nat.eqb_spec b' b) as [->|Nb]; cbn; [rewrite ?Nat.eqb_refl; cbn; rewrite P2; reflexivity|apply P2].
  - destruct (s_r s i) as [[[h|] bi cv wr q [|] [|] [[b g]|]]|] eqn:E; try discriminate Se.
    destruct (negb (s_clo s b g) && Nat.leb (length wr + n) (length cv) && _) eqn:G; [|discriminate Se]. injection Se as <-.
    apply andb_true_iff in G as (G & _). apply andb_true_iff in G as (_ & G). cbn. rewrite G.
    split; [apply ninv_set; auto; intros b' g' Ec; exact (proj2 (N2 i _ E) b' g' Ec)|].
    eexists. split; [reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
  - destruct (s_r s i) as [[[h|] bi cv wr [q|] [|] [|] c]|] eqn:E; try discriminate Se.
    destruct (fin h bi t0) eqn:F; [|discriminate Se]. injection Se as <-.
    split; [apply ninv_set; auto; intros b g Ec; exact (proj2 (N2 i _ E) b g Ec)|].
    eexists. split; [cbn; rewrite F; reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
  - destruct (s_r s i) as [[h bi cv wr [q|] [|] [|] [[b g]|]]|] eqn:E; try discriminate Se.
    destruct (bytes_eqb wr (Tf q)) eqn:F; [|discriminate Se]. injection Se as <-. cbn.
    split; [apply ninv_set; auto; intros b' g' Ec; exact (proj2 (N2 i _ E) b' g' Ec)|].
    eexists. split; [rewrite F; reflexivity|]. match goal with |- PRel (setl _ _ ?r) _ => exact (prel_set s t i r Pr) end.
Qed.

Lemma prel_init : PRel ls0 (s0 H R).
Proof. split; reflexivity. Qed.

Lemma ninv_init : NInv ls0.
Proof. split; [intros b; split; reflexivity|intros j r E; discriminate E]. Qed.

Theorem proj_run es s s' t : NInv s -> PRel s t -> forallb normal es = true -> lrun s es = Some s' ->
  exists t', srun X H R T hv fin Tf Tp t (map pe es) = Some t' /\ PRel s' t'.
Proof.
  revert s t. induction es as [|e es IH]; intros s t Ni Pr Nm Ru; cbn in Ru |- *; [injection Ru as <-; exists t; auto|].
  apply andb_true_iff in Nm as (Ne & Nm). destruct (lstep s e) as [s1|] eqn:Se; [|discriminate Ru].
  destruct (proj_step s t e s1 Ni Pr Ne Se) as (Ni1 & t1 & St & Pr1). rewrite St. exact (IH s1 t1 Ni1 Pr1 Nm Ru).
Qed.

(** INV180: on the normal path the lifecycle model is a refinement of
    ES-VI-E2-A's: the projected run is a run there, so [Concl280] holds
    of its projection. *)
Theorem inv180 es s : Mono H Tp -> PrefixC H R hd bd Tf Tp -> CompleteC H R hd bd Tf Tp -> FinC H R T hd bd fin ->
  forallb normal es = true -> lrun ls0 es = Some s ->
  exists t, srun X H R T hv fin Tf Tp (s0 H R) (map pe es) = Some t /\ PRel s t /\ Concl280 X H R T hv hd bd fin Tf Tp t.
Proof.
  intros Mo Pc Cc Fc Nm Ru. destruct (proj_run es ls0 s (s0 H R) ninv_init prel_init Nm Ru) as (t & St & Pr).
  exists t. split; [exact St|]. split; [exact Pr|]. exact (es280 _ _ _ _ hv hd bd fin Tf Tp (map pe es) t Mo Pc Cc Fc St).
Qed.

End Proj.

End Life.
