(** * ES-VI-E2-A: streaming forwarding and prefix semantics (ES271–ES278, INV161–INV169)

    The full-buffering joint execution (ES250) translates and commits a
    request only after the HTTP/2 side delivered it complete.  A streaming
    front end overlaps receiving, translating and writing.  This file
    gives a generic streaming joint state over

    - [X]: a raw header section, validated by [hv : X -> option H] into a
      head [H];
    - [R]: complete, validated requests, with head [hd] and body [bd];
    - [T]: what arrives at the end (trailers, END_STREAM);
    - [fin h b t]: final validation of head [h], received body [b] and
      end [t];
    - [Tf : R -> bytes]: the full-buffering translation, and
      [Tp : H -> bytes -> bytes]: the translation of a partial request.

    Five execution facts are kept apart (ES272): started ([s_rq s i] is
    defined), head validated ([r_h]), write started ([r_be]: a back-end
    connection is assigned), complete and validated ([r_q]), committed
    ([r_cm]).

    The contracts on the translation ([Mono], [PrefixC], [CompleteC]) are
    premises, never built into the state; [hdet_contract] proves them for
    every head-determined translation, and [ESStreamH2] proves one
    concrete HTTP/2 to HTTP/1.1 translation head-determined and another
    one not prefix-preserving. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
Import ListNotations.

(** ** Prefixes *)
Definition prefix {A} (a b : list A) : Prop := exists c, b = a ++ c.

Lemma prefix_refl {A} (a : list A) : prefix a a.
Proof. exists []. rewrite app_nil_r. reflexivity. Qed.

Lemma prefix_nil {A} (a : list A) : prefix [] a.
Proof. exists a. reflexivity. Qed.

Lemma prefix_trans {A} (a b c : list A) : prefix a b -> prefix b c -> prefix a c.
Proof. intros (x & ->) (y & ->). exists (x ++ y). rewrite app_assoc. reflexivity. Qed.

Lemma prefix_app {A} (a b : list A) : prefix a (a ++ b).
Proof. exists b. reflexivity. Qed.

Lemma prefix_app_l {A} (p a b : list A) : prefix a b -> prefix (p ++ a) (p ++ b).
Proof. intros (x & ->). exists x. rewrite app_assoc. reflexivity. Qed.

Lemma prefix_firstn {A} k (c : list A) : prefix (firstn k c) c.
Proof. exists (skipn k c). symmetry. apply firstn_skipn. Qed.

Lemma prefix_len {A} (a b : list A) : prefix a b -> length a <= length b.
Proof. intros (x & ->). rewrite length_app. lia. Qed.

Lemma prefix_firstn_ext {A} (a c : list A) n : prefix a c -> prefix a (firstn (length a + n) c).
Proof.
  intros (x & ->). rewrite firstn_app, firstn_all2 by lia.
  replace (length a + n - length a) with n by lia. apply prefix_app.
Qed.

Lemma prefix_eq_len {A} (a b : list A) : prefix a b -> length b <= length a -> a = b.
Proof.
  intros (x & ->) L. rewrite length_app in L. destruct x; [rewrite app_nil_r; reflexivity|cbn in L; lia].
Qed.

Lemma firstn_full {A} (a : list A) k : length a <= k -> firstn k a = a.
Proof. intros L. apply firstn_all2. exact L. Qed.

Section Stream.
Variables (X H R T : Type).
Variable hv : X -> option H.
Variable hd : R -> H.
Variable bd : R -> bytes.
Variable fin : H -> bytes -> T -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.

(** ** ES273, ES274: the translation contract

    [Mono]: the partial translation is monotone in the received body.
    [PrefixC]: p ≼ q ⇒ Tp(p) ≼ Tf(q): the translation of any prefix of a
    request's body is a prefix of the full translation of the request.
    [CompleteC]: on the whole body the two agree.
    [FinC]: final validation keeps the head and the received body. *)
Definition Mono : Prop := forall h b b', prefix b b' -> prefix (Tp h b) (Tp h b').
Definition PrefixC : Prop := forall q b, prefix b (bd q) -> prefix (Tp (hd q) b) (Tf q).
Definition CompleteC : Prop := forall q, Tp (hd q) (bd q) = Tf q.
Definition FinC : Prop := forall h b t q, fin h b t = Some q -> hd q = h /\ bd q = b.
Definition Contract : Prop := Mono /\ PrefixC /\ CompleteC /\ FinC.

(** A legal completion of the partial request (h, b): a validated request
    with the same head whose body extends b. *)
Definition PComp (h : H) (b : bytes) (q : R) : Prop := hd q = h /\ prefix b (bd q).

(** Head-determined translations: the head's bytes followed by the body. *)
Definition HDet (hb : H -> bytes) : Prop := forall q, Tf q = hb (hd q) ++ bd q.

(** ES277 (contract part): every head-determined translation, translated
    partially as head bytes followed by the body received so far, meets
    the three translation contracts. *)
Theorem hdet_contract hb : HDet hb -> (forall h b, Tp h b = hb h ++ b) -> Mono /\ PrefixC /\ CompleteC.
Proof.
  intros D P. split; [|split].
  - intros h b b' Pr. rewrite !P. apply prefix_app_l. exact Pr.
  - intros q b Pr. rewrite P, D. apply prefix_app_l. exact Pr.
  - intros q. rewrite P, D. reflexivity.
Qed.

(** ES277: PrefixC is p ≼ q ⇒ Tp(p) ≼ Tf(q) for every legal completion. *)
Theorem prefix_completion : PrefixC -> forall h b q, PComp h b q -> prefix (Tp h b) (Tf q).
Proof. intros Pc h b q (<- & Pr). apply Pc. exact Pr. Qed.

(** ** ES271: the streaming joint state *)
Record rq := RQ {
  r_h : option H;      (** head validated *)
  r_in : bytes;        (** body received *)
  r_cv : bytes;        (** translated *)
  r_wr : bytes;        (** written to the back end *)
  r_q : option R;      (** complete and validated *)
  r_cm : bool;         (** back-end commit done *)
  r_be : option nat;   (** back-end connection: the write has started *)
}.

Definition rq0 : rq := RQ None [] [] [] None false None.

Record sst := SS { s_rq : nat -> option rq; s_cn : nat -> list nat }.

Definition s0 : sst := SS (fun _ => None) (fun _ => []).

Definition upd {A} (f : nat -> A) (i : nat) (a : A) : nat -> A := fun j => if Nat.eqb j i then a else f j.

Lemma upd_eq {A} (f : nat -> A) i a : upd f i a i = a.
Proof. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_ne {A} (f : nat -> A) i a j : j <> i -> upd f i a j = f j.
Proof. intros N. unfold upd. destruct (Nat.eqb_spec j i); [contradiction|reflexivity]. Qed.

Definition setr (s : sst) (i : nat) (r : rq) : sst := SS (upd (s_rq s) i (Some r)) (s_cn s).

Definition committed (s : sst) (j : nat) : bool :=
  match s_rq s j with Some r => r_cm r | None => false end.

Definition busy (s : sst) (b : nat) : bool := existsb (fun j => negb (committed s j)) (s_cn s b).

(** ** ES272: the events *)
Inductive sev :=
  | EStart (i : nat)            (** the request starts arriving *)
  | EHead (i : nat) (x : X)     (** its header section is validated *)
  | EData (i : nat) (d : bytes) (** body bytes arrive *)
  | EConv (i : nat)             (** the received prefix is translated *)
  | EAssign (i b : nat)         (** a back-end connection is chosen: the write starts *)
  | EWrite (i n : nat)          (** n more translated bytes are written *)
  | EEnd (i : nat) (t : T)      (** the request ends and passes final validation *)
  | ECommit (i : nat).          (** the back-end commit is done *)

Definition ev_id (e : sev) : nat :=
  match e with
  | EStart i | EHead i _ | EData i _ | EConv i | EAssign i _ | EWrite i _ | EEnd i _ | ECommit i => i
  end.

Definition sstep (s : sst) (e : sev) : option sst :=
  match e with
  | EStart i => match s_rq s i with None => Some (setr s i rq0) | Some _ => None end
  | EHead i x =>
      match s_rq s i, hv x with
      | Some (RQ None _ _ _ _ _ _), Some h => Some (setr s i (RQ (Some h) [] (Tp h []) [] None false None))
      | _, _ => None
      end
  | EData i d =>
      match s_rq s i with
      | Some (RQ (Some h) bi cv wr None false be) => Some (setr s i (RQ (Some h) (bi ++ d) cv wr None false be))
      | _ => None
      end
  | EConv i =>
      match s_rq s i with
      | Some (RQ (Some h) bi _ wr q false be) => Some (setr s i (RQ (Some h) bi (Tp h bi) wr q false be))
      | _ => None
      end
  | EAssign i b =>
      match s_rq s i with
      | Some (RQ (Some h) bi cv wr q false None) =>
          if busy s b then None
          else Some (SS (upd (s_rq s) i (Some (RQ (Some h) bi cv wr q false (Some b)))) (upd (s_cn s) b (s_cn s b ++ [i])))
      | _ => None
      end
  | EWrite i n =>
      match s_rq s i with
      | Some (RQ h bi cv wr q false (Some b)) =>
          if Nat.leb (length wr + n) (length cv)
          then Some (setr s i (RQ h bi cv (firstn (length wr + n) cv) q false (Some b))) else None
      | _ => None
      end
  | EEnd i t =>
      match s_rq s i with
      | Some (RQ (Some h) bi cv wr None false be) =>
          match fin h bi t with Some q => Some (setr s i (RQ (Some h) bi cv wr (Some q) false be)) | None => None end
      | _ => None
      end
  | ECommit i =>
      match s_rq s i with
      | Some (RQ h bi cv wr (Some q) false (Some b)) =>
          if bytes_eqb wr (Tf q) then Some (setr s i (RQ h bi cv wr (Some q) true (Some b))) else None
      | _ => None
      end
  end.

Fixpoint srun (s : sst) (es : list sev) : option sst :=
  match es with
  | [] => Some s
  | e :: es' => match sstep s e with Some s' => srun s' es' | None => None end
  end.

Lemma srun_app s es1 es2 : srun s (es1 ++ es2) = match srun s es1 with Some s' => srun s' es2 | None => None end.
Proof.
  revert s. induction es1 as [|e es1 IH]; intros s; [reflexivity|]. cbn. destruct (sstep s e); [apply IH|reflexivity].
Qed.

(** The back-end connection's bytes: the writes of the requests assigned
    to it, in assignment order. *)
Definition wrof (s : sst) (j : nat) : bytes := match s_rq s j with Some r => r_wr r | None => [] end.
Definition cstream (s : sst) (b : nat) : bytes := flat_map (wrof s) (s_cn s b).

(** ** INV161: the streaming joint invariant *)
Definition RInvq (r : rq) : Prop :=
  (r_h r = None -> r_in r = [] /\ r_cv r = [] /\ r_wr r = [] /\ r_q r = None /\ r_be r = None /\ r_cm r = false) /\
  (forall h, r_h r = Some h -> exists b', prefix b' (r_in r) /\ r_cv r = Tp h b') /\
  prefix (r_wr r) (r_cv r) /\
  (r_be r = None -> r_wr r = [] /\ r_cm r = false) /\
  (forall q, r_q r = Some q -> exists h t, r_h r = Some h /\ hd q = h /\ bd q = r_in r /\ fin h (r_in r) t = Some q) /\
  (r_cm r = true -> exists q, r_q r = Some q /\ r_wr r = Tf q).

Definition CnInv (s : sst) : Prop :=
  (forall b i, In i (s_cn s b) <-> exists r, s_rq s i = Some r /\ r_be r = Some b) /\
  (forall b, NoDup (s_cn s b)) /\
  (forall b j, In j (removelast (s_cn s b)) -> committed s j = true).

Definition SInv (s : sst) : Prop := (forall i r, s_rq s i = Some r -> RInvq r) /\ CnInv s.

(** INV152 *)
Lemma sinv_init : SInv s0.
Proof.
  split; [intros i r E; discriminate E|]. split; [|split].
  - intros b i. split; [intros []|intros (r & E & _); discriminate E].
  - intros b. constructor.
  - intros b j [].
Qed.

Ltac dstep E :=
  repeat match type of E with
  | context [match ?x with _ => _ end] =>
      first [ is_var x; destruct x; try discriminate E
            | let K := fresh "K" in destruct x eqn:K; try discriminate E ]
  end.

Lemma removelast_snoc {A} (l : list A) a : removelast (l ++ [a]) = l.
Proof. apply removelast_last. Qed.

Lemma in_removelast {A} (l : list A) x : In x (removelast l) -> In x l.
Proof.
  induction l as [|a l IH]; [intros []|]. cbn. destruct l as [|b l]; [intros []|].
  intros [E|I]; [left; exact E|right; apply IH; exact I].
Qed.

Lemma setr_cn s i r b : s_cn (setr s i r) b = s_cn s b.
Proof. reflexivity. Qed.

Lemma committed_setr s i r j : committed (setr s i r) j = if Nat.eqb j i then r_cm r else committed s j.
Proof. unfold committed, setr, upd. cbn. destruct (Nat.eqb j i); reflexivity. Qed.

(** A record update that keeps the connection and the commit flag of a
    request keeps [CnInv]. *)
Lemma cn_setr s i r0 r : CnInv s -> s_rq s i = Some r0 -> r_be r = r_be r0 -> (r_cm r0 = true -> r_cm r = true) ->
  CnInv (setr s i r).
Proof.
  intros (C1 & C2 & C3) E Be Cm. split; [|split].
  - intros b j. rewrite setr_cn, C1. unfold setr. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N].
    + rewrite E. split; intros (r' & E' & B'); injection E' as <-; [exists r|exists r0]; split; congruence.
    + reflexivity.
  - intros b. rewrite setr_cn. apply C2.
  - intros b j I. rewrite setr_cn in I. pose proof (C3 b j I) as Cj. rewrite committed_setr.
    destruct (Nat.eqb_spec j i) as [->|N]; [|exact Cj]. unfold committed in Cj. rewrite E in Cj. auto.
Qed.

Lemma rinv_set s i r : (forall j r', s_rq s j = Some r' -> RInvq r') -> RInvq r ->
  forall j r', s_rq (setr s i r) j = Some r' -> RInvq r'.
Proof.
  intros A Rr j r'. unfold setr. cbn. unfold upd. destruct (Nat.eqb j i); [intros E; injection E as <-; exact Rr|apply A].
Qed.

(** The record of request [i] after a step about [i]. *)
Lemma rq_of s i r : s_rq s i = Some r -> r = RQ (r_h r) (r_in r) (r_cv r) (r_wr r) (r_q r) (r_cm r) (r_be r).
Proof. intros _. destruct r; reflexivity. Qed.

Lemma busy_false s b j : busy s b = false -> In j (s_cn s b) -> committed s j = true.
Proof.
  unfold busy. intros Bf I. destruct (committed s j) eqn:C; [reflexivity|].
  assert (existsb (fun j => negb (committed s j)) (s_cn s b) = true) as E
    by (apply existsb_exists; exists j; rewrite C; auto). congruence.
Qed.

Local Ltac rq_simpl := unfold RInvq; cbn [r_h r_in r_cv r_wr r_q r_cm r_be].

(** INV161 is preserved by every step, under the contract. *)
Theorem sinv_step s e s' : Mono -> FinC -> SInv s -> sstep s e = Some s' -> SInv s'.
Proof.
  intros Mo Fc (A & Cn) St. destruct e as [i|i x|i d|i|i b|i n|i t|i]; cbn [sstep] in St.
  - (* EStart *) destruct (s_rq s i) eqn:K; [discriminate St|]. injection St as <-. split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [intros _; repeat split|]. split; [intros h E; discriminate E|].
      split; [apply prefix_refl|]. split; [intros _; split; reflexivity|]. split; [intros q E; discriminate E|intros E; discriminate E].
    + destruct Cn as (C1 & C2 & C3). split; [|split].
      * intros b j. rewrite setr_cn, C1. unfold setr; cbn; unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|reflexivity].
        rewrite K. split; [intros (r & E & _); discriminate E|intros (r & E & B); injection E as <-; discriminate B].
      * intros b. apply C2.
      * intros b j I. rewrite committed_setr. destruct (Nat.eqb_spec j i) as [->|N]; [|apply C3 with b; exact I].
        pose proof (C3 b i I) as Ci. unfold committed in Ci. rewrite K in Ci. discriminate Ci.
  - (* EHead *) destruct (s_rq s i) as [[[h0|] bi cv wr q cm be]|] eqn:K; try discriminate St.
    destruct (hv x) as [h|]; [|discriminate St]. injection St as <-.
    pose proof (A i _ K) as (R1 & _). cbn in R1. destruct (R1 eq_refl) as (-> & -> & -> & -> & -> & ->). split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [discriminate|]. split.
      * intros h' E. injection E as <-. exists []. split; [apply prefix_nil|reflexivity].
      * split; [apply prefix_nil|]. split; [intros _; split; reflexivity|]. split; [intros q E; discriminate E|intros E; discriminate E].
    + eapply cn_setr; [exact Cn|exact K|reflexivity|cbn; auto].
  - (* EData *) destruct (s_rq s i) as [[[h|] bi cv wr [q|] [|] be]|] eqn:K; try discriminate St. injection St as <-.
    pose proof (A i _ K) as (_ & R2 & R3 & R4 & _). cbn in R2, R3, R4. split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [discriminate|]. split.
      * intros h' E. destruct (R2 h' E) as (b' & Pb & Ec). exists b'. split; [|exact Ec]. eapply prefix_trans; [exact Pb|apply prefix_app].
      * split; [exact R3|]. split; [exact R4|]. split; [intros q E; discriminate E|intros E; discriminate E].
    + eapply cn_setr; [exact Cn|exact K|reflexivity|cbn; auto].
  - (* EConv *) destruct (s_rq s i) as [[[h|] bi cv wr q [|] be]|] eqn:K; try discriminate St. injection St as <-.
    pose proof (A i _ K) as (_ & R2 & R3 & R4 & R5 & _). cbn in R2, R3, R4, R5. split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [discriminate|]. split.
      * intros h' E. injection E as <-. exists bi. split; [apply prefix_refl|reflexivity].
      * split; [destruct (R2 h eq_refl) as (b' & Pb & ->); eapply prefix_trans; [exact R3|apply Mo; exact Pb]|].
        split; [exact R4|]. split; [exact R5|intros E; discriminate E].
    + eapply cn_setr; [exact Cn|exact K|reflexivity|cbn; auto].
  - (* EAssign *) destruct (s_rq s i) as [[[h|] bi cv wr q [|] [be|]]|] eqn:K; try discriminate St.
    destruct (busy s b) eqn:Bs; [discriminate St|]. injection St as <-.
    pose proof (A i _ K) as (_ & R2 & R3 & R4 & R5 & _). cbn in R2, R3, R4, R5. destruct (R4 eq_refl) as (Ew & _).
    destruct Cn as (C1 & C2 & C3).
    assert (Ni : forall b', ~ In i (s_cn s b')) by (intros b' I; apply C1 in I as (r & E & B); rewrite K in E; injection E as <-; discriminate B).
    split.
    + intros j r. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|apply A].
      intros E; injection E as <-. rq_simpl. split; [discriminate|]. split; [exact R2|]. split; [exact R3|].
      split; [intros E; discriminate E|]. split; [exact R5|intros E; discriminate E].
    + split; [|split].
      * intros b' j. cbn. unfold upd at 1 2. destruct (Nat.eqb_spec b' b) as [->|Nb]; destruct (Nat.eqb_spec j i) as [->|N].
        -- split; [intros _; eexists; split; reflexivity|]. intros _. apply in_or_app. right. left. reflexivity.
        -- rewrite <- C1. split; [intros I; apply in_app_or in I as [I|[E|[]]]; [exact I|congruence]|intros I; apply in_or_app; left; exact I].
        -- split; [intros I; destruct (Ni b' I)|intros (r & E & B); injection E as <-; cbn in B; congruence].
        -- apply C1.
      * intros b'. cbn. unfold upd. destruct (Nat.eqb_spec b' b) as [->|Nb]; [|apply C2].
        apply NoDup_app; [apply C2|constructor; [intros []|constructor]|]. intros j I1 I2. destruct I2 as [<-|[]]. exact (Ni b I1).
      * intros b2 j I. unfold committed. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [Ej|N].
        -- subst j. exfalso. cbn in I. unfold upd in I. destruct (Nat.eqb_spec b2 b) as [Eb|Nb]; [subst b2|].
           ++ rewrite removelast_snoc in I. exact (Ni b I).
           ++ exact (Ni b2 (in_removelast _ _ I)).
        -- change (committed s j = true). cbn in I. unfold upd in I. destruct (Nat.eqb_spec b2 b) as [Eb|Nb]; [subst b2|].
           ++ rewrite removelast_snoc in I. exact (busy_false s b j Bs I).
           ++ exact (C3 b2 j I).
  - (* EWrite *) destruct (s_rq s i) as [[h bi cv wr q [|] [b|]]|] eqn:K; try discriminate St.
    destruct (Nat.leb (length wr + n) (length cv)) eqn:L; [|discriminate St]. injection St as <-.
    pose proof (A i _ K) as (R1 & R2 & R3 & R4 & R5 & _). cbn in R1, R2, R3, R4, R5. split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [intros E; destruct (R1 E) as (_ & _ & _ & _ & B & _); discriminate B|].
      split; [exact R2|]. split; [apply prefix_firstn|]. split; [intros E; discriminate E|]. split; [exact R5|intros E; discriminate E].
    + eapply cn_setr; [exact Cn|exact K|reflexivity|cbn; auto].
  - (* EEnd *) destruct (s_rq s i) as [[[h|] bi cv wr [q|] [|] be]|] eqn:K; try discriminate St.
    destruct (fin h bi t) as [q|] eqn:F; [|discriminate St]. injection St as <-.
    pose proof (A i _ K) as (_ & R2 & R3 & R4 & _). cbn in R2, R3, R4. split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [discriminate|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
      split; [|intros E; discriminate E]. intros q' E. injection E as <-. exists h, t. destruct (Fc _ _ _ _ F). auto.
    + eapply cn_setr; [exact Cn|exact K|reflexivity|cbn; auto].
  - (* ECommit *) destruct (s_rq s i) as [[h bi cv wr [q|] [|] [b|]]|] eqn:K; try discriminate St.
    destruct (bytes_eqb wr (Tf q)) eqn:Eb; [|discriminate St]. injection St as <-. apply bytes_eqb_eq in Eb.
    pose proof (A i _ K) as (R1 & R2 & R3 & R4 & R5 & _). cbn in R1, R2, R3, R4, R5. split.
    + apply rinv_set; [exact A|]. rq_simpl. split; [intros E; destruct (R1 E) as (_ & _ & _ & B & _); discriminate B|].
      split; [exact R2|]. split; [exact R3|]. split; [intros E; discriminate E|]. split; [exact R5|]. intros _. exists q. auto.
    + eapply cn_setr; [exact Cn|exact K|reflexivity|cbn; auto].
Qed.

(** INV169: every finite execution from the initial state keeps INV161. *)
Theorem sinv_run es s : Mono -> FinC -> srun s0 es = Some s -> SInv s.
Proof.
  intros Mo Fc. assert (G : forall s1, SInv s1 -> srun s1 es = Some s -> SInv s).
  { induction es as [|e es IH]; intros s1 I E; cbn in E; [injection E as <-; exact I|].
    destruct (sstep s1 e) as [s2|] eqn:St; [|discriminate E]. apply (IH s2); [|exact E]. exact (sinv_step s1 e s2 Mo Fc I St). }
  apply G, sinv_init.
Qed.

(** ** INV162, INV166: what a step keeps

    A step never shrinks a request's received body or its written bytes,
    never changes a validated head, a final request or an assigned
    connection, and leaves a committed request untouched. *)
Definition RMono (r r' : rq) : Prop :=
  prefix (r_in r) (r_in r') /\ prefix (r_wr r) (r_wr r') /\ (r_cm r = true -> r' = r) /\
  (forall h, r_h r = Some h -> r_h r' = Some h) /\ (forall q, r_q r = Some q -> r_q r' = Some q) /\
  (forall b, r_be r = Some b -> r_be r' = Some b).

Lemma rmono_refl r : RMono r r.
Proof. split; [apply prefix_refl|]. split; [apply prefix_refl|]. repeat split; auto. Qed.

Lemma rmono_trans r1 r2 r3 : RMono r1 r2 -> RMono r2 r3 -> RMono r1 r3.
Proof.
  intros (A1 & B1 & C1 & D1 & E1 & F1) (A2 & B2 & C2 & D2 & E2 & F2). split; [eapply prefix_trans; eauto|].
  split; [eapply prefix_trans; eauto|]. split; [intros Cm; rewrite (C2 (eq_ind_r (fun r => r_cm r = true) Cm (C1 Cm))); apply C1, Cm|].
  split; [auto|]. split; auto.
Qed.

Theorem step_mono s e s' : SInv s -> sstep s e = Some s' ->
  (forall j r, s_rq s j = Some r -> exists r', s_rq s' j = Some r' /\ RMono r r') /\
  (forall j, j <> ev_id e -> s_rq s' j = s_rq s j) /\
  (forall b, s_cn s' b = s_cn s b \/ exists i, e = EAssign i b /\ s_cn s' b = s_cn s b ++ [i] /\ wrof s' i = []).
Proof.
  intros (A & Cn) St.
  assert (Fr : forall i r', s_rq s' = upd (s_rq s) i (Some r') -> ev_id e = i -> (forall j, j <> ev_id e -> s_rq s' j = s_rq s j)).
  { intros i r' E Ei j N. rewrite E. apply upd_ne. congruence. }
  destruct e as [i|i x|i d|i|i b|i n|i t|i]; cbn [sstep ev_id] in *.
  - destruct (s_rq s i) eqn:K; [discriminate St|]. injection St as <-. split; [|split].
    + intros j r E. exists r. split; [|apply rmono_refl]. cbn. rewrite upd_ne; [exact E|congruence].
    + intros j N. cbn. apply upd_ne, N.
    + intros b. left. reflexivity.
  - destruct (s_rq s i) as [[[h0|] bi cv wr q cm be]|] eqn:K; try discriminate St.
    destruct (hv x) as [h|]; [|discriminate St]. injection St as <-.
    pose proof (A i _ K) as (R1 & _). cbn in R1. destruct (R1 eq_refl) as (-> & -> & -> & -> & -> & ->). split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_refl|]. split; [apply prefix_refl|].
      cbn. split; [discriminate|]. split; [discriminate|]. split; discriminate.
    + intros j N. cbn. apply upd_ne, N.
    + intros b. left. reflexivity.
  - destruct (s_rq s i) as [[[h|] bi cv wr [q|] [|] be]|] eqn:K; try discriminate St. injection St as <-. split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_app|]. split; [apply prefix_refl|].
      cbn. split; [discriminate|]. split; [auto|]. split; [discriminate|auto].
    + intros j N. cbn. apply upd_ne, N.
    + intros b. left. reflexivity.
  - destruct (s_rq s i) as [[[h|] bi cv wr q [|] be]|] eqn:K; try discriminate St. injection St as <-. split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_refl|]. split; [apply prefix_refl|].
      cbn. split; [discriminate|]. split; [auto|]. split; auto.
    + intros j N. cbn. apply upd_ne, N.
    + intros b0. left. reflexivity.
  - destruct (s_rq s i) as [[[h|] bi cv wr q [|] [be|]]|] eqn:K; try discriminate St.
    destruct (busy s b) eqn:Bs; [discriminate St|]. injection St as <-.
    pose proof (A i _ K) as (_ & _ & _ & R4 & _). cbn in R4. destruct (R4 eq_refl) as (Ew & _). split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_refl|]. split; [apply prefix_refl|].
      cbn. split; [discriminate|]. split; [auto|]. split; [auto|discriminate].
    + intros j N. cbn. apply upd_ne, N.
    + intros b0. cbn. unfold upd. destruct (Nat.eqb_spec b0 b) as [->|Nb]; [right|left; reflexivity].
      exists i. split; [reflexivity|]. split; [reflexivity|]. unfold wrof. cbn. unfold upd. rewrite Nat.eqb_refl. exact Ew.
  - destruct (s_rq s i) as [[h bi cv wr q [|] [b|]]|] eqn:K; try discriminate St.
    destruct (Nat.leb (length wr + n) (length cv)) eqn:L; [|discriminate St]. injection St as <-.
    pose proof (A i _ K) as (_ & _ & R3 & _). cbn in R3. split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_refl|].
      split; [apply prefix_firstn_ext; exact R3|]. cbn. split; [discriminate|]. split; [auto|]. split; auto.
    + intros j N. cbn. apply upd_ne, N.
    + intros b0. left. reflexivity.
  - destruct (s_rq s i) as [[[h|] bi cv wr [q|] [|] be]|] eqn:K; try discriminate St.
    destruct (fin h bi t) as [q|] eqn:F; [|discriminate St]. injection St as <-. split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_refl|]. split; [apply prefix_refl|].
      cbn. split; [discriminate|]. split; [auto|]. split; [discriminate|auto].
    + intros j N. cbn. apply upd_ne, N.
    + intros b0. left. reflexivity.
  - destruct (s_rq s i) as [[h bi cv wr [q|] [|] [b|]]|] eqn:K; try discriminate St.
    destruct (bytes_eqb wr (Tf q)) eqn:Eb; [|discriminate St]. injection St as <-. split; [|split].
    + intros j r E. cbn. unfold upd. destruct (Nat.eqb_spec j i) as [->|N]; [|exists r; split; [exact E|apply rmono_refl]].
      rewrite K in E. injection E as <-. eexists; split; [reflexivity|]. split; [apply prefix_refl|]. split; [apply prefix_refl|].
      cbn. split; [discriminate|]. split; [auto|]. split; auto.
    + intros j N. cbn. apply upd_ne, N.
    + intros b0. left. reflexivity.
Qed.

(** INV162, INV166 on runs. *)
Theorem run_mono s es s' : Mono -> FinC -> SInv s -> srun s es = Some s' ->
  forall j r, s_rq s j = Some r -> exists r', s_rq s' j = Some r' /\ RMono r r'.
Proof.
  intros Mo Fc. revert s. induction es as [|e es IH]; intros s I E j r Ej; cbn in E.
  - injection E as <-. exists r. split; [exact Ej|apply rmono_refl].
  - destruct (sstep s e) as [s1|] eqn:St; [|discriminate E].
    destruct (proj1 (step_mono s e s1 I St) j r Ej) as (r1 & E1 & M1).
    destruct (IH s1 (sinv_step s e s1 Mo Fc I St) E j r1 E1) as (r2 & E2 & M2).
    exists r2. split; [exact E2|eapply rmono_trans; eauto].
Qed.

Lemma flat_map_ext_in' {A B} (f g : A -> list B) l : (forall a, In a l -> f a = g a) -> flat_map f l = flat_map g l.
Proof. induction l as [|a l IH]; intros E; [reflexivity|]. cbn. rewrite E by (left; reflexivity). f_equal. apply IH. intros x I. apply E. right. exact I. Qed.

(** ** ES277: output monotonicity on each back-end connection *)
Lemma fm_prefix (f g : nat -> bytes) l : (forall j, In j (removelast l) -> g j = f j) ->
  (forall j, In j l -> prefix (f j) (g j)) -> prefix (flat_map f l) (flat_map g l).
Proof.
  induction l as [|a l IH]; intros Eq P; [apply prefix_refl|]. cbn [flat_map].
  destruct l as [|b l].
  - cbn. rewrite !app_nil_r. apply P. left. reflexivity.
  - rewrite (Eq a (or_introl eq_refl)). apply prefix_app_l. apply IH.
    + intros j I. apply Eq. right. exact I.
    + intros j I. apply P. right. exact I.
Qed.

Theorem cstream_step s e s' b : SInv s -> sstep s e = Some s' -> prefix (cstream s b) (cstream s' b).
Proof.
  intros I St. pose proof I as (A & C1 & C2 & C3). destruct (step_mono s e s' I St) as (M & _ & Cb).
  assert (W : forall j, In j (s_cn s b) -> prefix (wrof s j) (wrof s' j) /\ (In j (removelast (s_cn s b)) -> wrof s' j = wrof s j)).
  { intros j Ij. pose proof Ij as Ij'. apply C1 in Ij' as (r & Ej & _). destruct (M j r Ej) as (r' & Ej' & (_ & Pw & Fz & _)).
    unfold wrof. rewrite Ej, Ej'. split; [exact Pw|]. intros Il. pose proof (C3 b j Il) as Cj. unfold committed in Cj. rewrite Ej in Cj.
    rewrite (Fz Cj). reflexivity. }
  unfold cstream. destruct (Cb b) as [E|(i & _ & E & Wi)]; rewrite E.
  - apply fm_prefix; [intros j Il; apply W; [apply in_removelast|]; exact Il|intros j Ij; apply W, Ij].
  - rewrite flat_map_app. cbn. rewrite Wi, !app_nil_r.
    apply fm_prefix; [intros j Il; apply W; [apply in_removelast|]; exact Il|intros j Ij; apply W, Ij].
Qed.

Theorem cstream_run s es s' b : Mono -> FinC -> SInv s -> srun s es = Some s' -> prefix (cstream s b) (cstream s' b).
Proof.
  intros Mo Fc. revert s. induction es as [|e es IH]; intros s I E; cbn in E; [injection E as <-; apply prefix_refl|].
  destruct (sstep s e) as [s1|] eqn:St; [|discriminate E].
  eapply prefix_trans; [exact (cstream_step s e s1 b I St)|exact (IH s1 (sinv_step s e s1 Mo Fc I St) E)].
Qed.

(** ** ES275: the three progress measures

    What is written is a prefix of what is translated, which is a prefix
    of the translation of what has been received; once the request is
    complete, all three are prefixes of its full translation. *)
Theorem progress s i r : Mono -> PrefixC -> SInv s -> s_rq s i = Some r ->
  prefix (r_wr r) (r_cv r) /\
  (forall h, r_h r = Some h -> prefix (r_cv r) (Tp h (r_in r))) /\
  (forall q, r_q r = Some q -> prefix (r_cv r) (Tf q) /\ prefix (r_wr r) (Tf q)).
Proof.
  intros Mo Pc (A & _) E. destruct (A i r E) as (_ & R2 & R3 & _ & R5 & _). split; [exact R3|]. split.
  - intros h Eh. destruct (R2 h Eh) as (b' & Pb & ->). apply Mo, Pb.
  - intros q Eq. destruct (R5 q Eq) as (h & t & Eh & Hq & Bq & Ft). destruct (R2 h Eh) as (b' & Pb & Ec).
    assert (P : prefix (r_cv r) (Tf q)) by (rewrite Ec, <- Hq; apply Pc; rewrite Bq; exact Pb).
    split; [exact P|eapply prefix_trans; [exact R3|exact P]].
Qed.

(** ** INV164, INV167: the source of each written byte

    A back-end connection carries the requests assigned to it one after
    another: every request but the last is committed with exactly its full
    translation, and the last one's written bytes are a prefix of the
    translation of its own head and received body. *)
Definition qtf (s : sst) (j : nat) : bytes :=
  match s_rq s j with Some r => match r_q r with Some q => Tf q | None => [] end | None => [] end.

Theorem cstream_src s b : Mono -> SInv s ->
  (forall j, In j (s_cn s b) -> exists r h, s_rq s j = Some r /\ r_be r = Some b /\ r_h r = Some h /\ prefix (r_wr r) (Tp h (r_in r))) /\
  (forall j, In j (removelast (s_cn s b)) -> exists r q, s_rq s j = Some r /\ r_cm r = true /\ r_q r = Some q /\ wrof s j = Tf q) /\
  (s_cn s b <> [] -> cstream s b = flat_map (qtf s) (removelast (s_cn s b)) ++ wrof s (last (s_cn s b) 0)).
Proof.
  intros Mo (A & C1 & C2 & C3). split; [|split].
  - intros j I. apply C1 in I as (r & Ej & Bj). destruct (A j r Ej) as (R1 & R2 & R3 & _).
    destruct (r_h r) as [h|] eqn:Eh; [|destruct (R1 eq_refl) as (_ & _ & _ & _ & B & _); congruence].
    exists r, h. split; [exact Ej|]. split; [exact Bj|]. split; [exact Eh|].
    destruct (R2 h eq_refl) as (b' & Pb & Ec). eapply prefix_trans; [exact R3|rewrite Ec; apply Mo, Pb].
  - intros j I. pose proof (C3 b j I) as Cj. unfold committed in Cj. destruct (s_rq s j) as [r|] eqn:Ej; [|discriminate Cj].
    destruct (A j r Ej) as (_ & _ & _ & _ & _ & R6). destruct (R6 Cj) as (q & Eq & Ew).
    exists r, q. unfold wrof. rewrite Ej. auto.
  - intros Ne. unfold cstream. destruct (s_cn s b) as [|a l] eqn:L; [contradiction|].
    assert (Hl : forall j, In j (removelast (a :: l)) -> wrof s j = qtf s j).
    { intros j I. rewrite <- L in I. pose proof (C3 b j I) as Cj. unfold committed in Cj. unfold wrof, qtf.
      destruct (s_rq s j) as [r|] eqn:Ej; [|discriminate Cj]. destruct (A j r Ej) as (_ & _ & _ & _ & _ & R6).
      destruct (R6 Cj) as (q & -> & ->). reflexivity. }
    rewrite (app_removelast_last 0 (l := a :: l)) at 1 by discriminate. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
    f_equal. clear L. induction (removelast (a :: l)) as [|c m IH]; [reflexivity|]. cbn [flat_map].
    rewrite (Hl c (or_introl eq_refl)). f_equal. apply IH. intros j I. apply Hl. right. exact I.
Qed.

(** ** ES272: the five facts and the order between them

    committed ⇒ complete ⇒ head validated ⇒ started, and write started ⇒
    head validated.  Nothing more: [ESStreamH2.es279] has a write started
    before completion, and a complete request not yet committed. *)
Definition f_started (s : sst) i : Prop := s_rq s i <> None.
Definition f_head (s : sst) i : Prop := exists r h, s_rq s i = Some r /\ r_h r = Some h.
Definition f_write (s : sst) i : Prop := exists r b, s_rq s i = Some r /\ r_be r = Some b.
Definition f_done (s : sst) i : Prop := exists r q, s_rq s i = Some r /\ r_q r = Some q.
Definition f_commit (s : sst) i : Prop := exists r, s_rq s i = Some r /\ r_cm r = true.

Theorem facts_order s i : SInv s ->
  (f_commit s i -> f_done s i) /\ (f_done s i -> f_head s i) /\ (f_write s i -> f_head s i) /\ (f_head s i -> f_started s i).
Proof.
  intros (A & _). split; [|split; [|split]].
  - intros (r & E & C). destruct (A i r E) as (_ & _ & _ & _ & _ & R6). destruct (R6 C) as (q & Eq & _). exists r, q. auto.
  - intros (r & q & E & Eq). destruct (A i r E) as (_ & _ & _ & _ & R5 & _). destruct (R5 q Eq) as (h & t & Eh & _). exists r, h. auto.
  - intros (r & b & E & Eb). destruct (A i r E) as (R1 & _). exists r. destruct (r_h r) as [h|] eqn:Eh; [exists h; auto|].
    destruct (R1 eq_refl) as (_ & _ & _ & _ & B & _). congruence.
  - intros (r & h & E & _). unfold f_started. congruence.
Qed.


(** Decidable forms of the five facts, for computed instances. *)
Definition b_head (s : sst) i : bool := match s_rq s i with Some r => match r_h r with Some _ => true | None => false end | None => false end.
Definition b_write (s : sst) i : bool := match s_rq s i with Some r => match r_be r with Some _ => true | None => false end | None => false end.
Definition b_done (s : sst) i : bool := match s_rq s i with Some r => match r_q r with Some _ => true | None => false end | None => false end.

Lemma b_head_iff s i : f_head s i <-> b_head s i = true.
Proof.
  unfold f_head, b_head. destruct (s_rq s i) as [r|]; [|split; [intros (r & h & E & _); discriminate E|discriminate]].
  destruct (r_h r) as [h|] eqn:E; split; try discriminate; eauto. intros (r' & h' & E' & H'). injection E' as <-. congruence.
Qed.

Lemma b_write_iff s i : f_write s i <-> b_write s i = true.
Proof.
  unfold f_write, b_write. destruct (s_rq s i) as [r|]; [|split; [intros (r & h & E & _); discriminate E|discriminate]].
  destruct (r_be r) as [h|] eqn:E; split; try discriminate; eauto. intros (r' & h' & E' & H'). injection E' as <-. congruence.
Qed.

Lemma b_done_iff s i : f_done s i <-> b_done s i = true.
Proof.
  unfold f_done, b_done. destruct (s_rq s i) as [r|]; [|split; [intros (r & h & E & _); discriminate E|discriminate]].
  destruct (r_q r) as [h|] eqn:E; split; try discriminate; eauto. intros (r' & h' & E' & H'). injection E' as <-. congruence.
Qed.

Lemma b_commit_iff s i : f_commit s i <-> committed s i = true.
Proof.
  unfold f_commit, committed. destruct (s_rq s i) as [r|]; [|split; [intros (r & E & _); discriminate E|discriminate]].
  split; [intros (r' & E & C); injection E as <-; exact C|intros C; eauto].
Qed.

(** ** ES276: original identity and dispatch identity

    The original identity of a request is its key [i]; its dispatch
    identity is its connection and its position there.  Each request is
    on at most one connection, at one position, and both stay fixed. *)
Definition disp (s : sst) (i b k : nat) : Prop := nth_error (s_cn s b) k = Some i.

Theorem disp_unique s i b b' k k' : SInv s -> disp s i b k -> disp s i b' k' -> b = b' /\ k = k'.
Proof.
  intros (_ & C1 & C2 & _) D D'. unfold disp in *.
  pose proof (nth_error_In _ _ D) as I. pose proof (nth_error_In _ _ D') as I'.
  apply C1 in I as (r & E & B). apply C1 in I' as (r' & E' & B'). rewrite E in E'. injection E' as <-.
  rewrite B in B'. injection B' as E2. subst b'. split; [reflexivity|].
  apply (proj1 (NoDup_nth_error (s_cn s b)) (C2 b)); [apply nth_error_Some; rewrite D; discriminate|rewrite D, D'; reflexivity].
Qed.

Theorem disp_inj s i i' b k : disp s i b k -> disp s i' b k -> i = i'.
Proof. unfold disp. congruence. Qed.

Theorem disp_stable s e s' i b k : SInv s -> sstep s e = Some s' -> disp s i b k -> disp s' i b k.
Proof.
  intros I St D. destruct (step_mono s e s' I St) as (_ & _ & Cb). unfold disp in *.
  destruct (Cb b) as [E|(j & _ & E & _)]; rewrite E; [exact D|]. rewrite nth_error_app1; [exact D|].
  apply nth_error_Some. congruence.
Qed.

(** ** ES278: normal completion

    A committed request's written bytes are its full translation; a
    complete request on a connection can always be finished by
    translating the rest, writing it and committing; and a connection all
    of whose requests are committed carries exactly the full-buffering
    output of its commit sequence. *)
Theorem commit_full s i r : SInv s -> s_rq s i = Some r -> r_cm r = true ->
  exists q, r_q r = Some q /\ r_wr r = Tf q /\ PComp (match r_h r with Some h => h | None => hd q end) (r_in r) q.
Proof.
  intros (A & _) E C. destruct (A i r E) as (_ & _ & _ & _ & R5 & R6). destruct (R6 C) as (q & Eq & Ew).
  destruct (R5 q Eq) as (h & t & Eh & Hq & Bq & Ft). exists q. split; [exact Eq|]. split; [exact Ew|].
  rewrite Eh. split; [exact Hq|rewrite Bq; apply prefix_refl].
Qed.

Theorem finish s i r q b : Mono -> CompleteC -> SInv s -> s_rq s i = Some r -> r_q r = Some q -> r_cm r = false -> r_be r = Some b ->
  exists s', srun s [EConv i; EWrite i (length (Tf q) - length (r_wr r)); ECommit i] = Some s' /\
    exists r', s_rq s' i = Some r' /\ r_cm r' = true /\ r_wr r' = Tf q.
Proof.
  intros Mo Cc (A & _) E Eq Cm Eb. destruct (A i r E) as (_ & R2 & R3 & _ & R5 & _).
  destruct (R5 q Eq) as (h & t & Eh & Hq & Bq & Ft). destruct r as [h0 bi cv wr q0 cm be]. cbn in *. subst h0 q0 cm be.
  destruct (R2 h eq_refl) as (b' & Pb & Ec).
  assert (Tq : Tp h bi = Tf q) by (rewrite <- Hq, <- Bq; apply Cc).
  assert (Pw : prefix wr (Tf q)) by (eapply prefix_trans; [exact R3|rewrite Ec, <- Tq; apply Mo, Pb]).
  pose proof (prefix_len _ _ Pw) as Lw.
  cbn [srun sstep]. rewrite E. cbn. unfold upd at 1. rewrite Nat.eqb_refl. cbn.
  rewrite Tq. replace (length wr + (length (Tf q) - length wr)) with (length (Tf q)) by lia.
  rewrite Nat.leb_refl. cbn. unfold upd at 1. rewrite Nat.eqb_refl. cbn. rewrite firstn_all.
  destruct (bytes_eqb (Tf q) (Tf q)) eqn:B; [|rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in B; discriminate B].
  eexists; split; [reflexivity|]. eexists. split; [cbn; unfold upd; rewrite Nat.eqb_refl; reflexivity|]. auto.
Qed.

(** Observation equivalence after completion: the internal steps
    ([EData], [EConv], partial [EWrite]) are hidden; what a connection
    shows once all its requests are committed depends only on its commit
    sequence and their final requests, as in full buffering. *)
Theorem cstream_done s b : SInv s -> (forall j, In j (s_cn s b) -> committed s j = true) ->
  cstream s b = flat_map (qtf s) (s_cn s b).
Proof.
  intros (A & _) Ca. unfold cstream. induction (s_cn s b) as [|a l IH]; [reflexivity|]. cbn [flat_map].
  f_equal; [|apply IH; intros j I; apply Ca; right; exact I].
  pose proof (Ca a (or_introl eq_refl)) as C. unfold committed in C. unfold wrof, qtf.
  destruct (s_rq s a) as [r|] eqn:E; [|discriminate C]. destruct (A a r E) as (_ & _ & _ & _ & _ & R6).
  destruct (R6 C) as (q & -> & ->). reflexivity.
Qed.

Theorem obs_equiv s1 s2 b : SInv s1 -> SInv s2 -> s_cn s1 b = s_cn s2 b ->
  (forall j, In j (s_cn s1 b) -> committed s1 j = true /\ committed s2 j = true /\
     exists r1 r2, s_rq s1 j = Some r1 /\ s_rq s2 j = Some r2 /\ r_q r1 = r_q r2) ->
  cstream s1 b = cstream s2 b.
Proof.
  intros I1 I2 Eb Ca. rewrite (cstream_done s1 b I1), (cstream_done s2 b I2), <- Eb;
    [|intros j I; rewrite <- Eb in I; apply Ca, I|intros j I; apply Ca, I].
  apply flat_map_ext_in'. intros j I. destruct (Ca j I) as (_ & _ & r1 & r2 & E1 & E2 & Eq). unfold qtf. rewrite E1, E2, Eq. reflexivity.
Qed.

(** Full buffering is the special case where a request is written only
    once it is complete. *)
Definition fb_ev (s : sst) (e : sev) : bool :=
  match e with
  | EWrite i _ => match s_rq s i with Some r => match r_q r with Some _ => true | None => false end | None => false end
  | _ => true
  end.

Fixpoint fbrun (s : sst) (es : list sev) : option sst :=
  match es with
  | [] => Some s
  | e :: es' => if fb_ev s e then match sstep s e with Some s' => fbrun s' es' | None => None end else None
  end.

Theorem fb_is_stream s es s' : fbrun s es = Some s' -> srun s es = Some s'.
Proof.
  revert s. induction es as [|e es IH]; intros s E; [exact E|]. cbn in *. destruct (fb_ev s e); [|discriminate E].
  destruct (sstep s e); [apply IH, E|discriminate E].
Qed.

(** Under full buffering, nothing is written before completion. *)
Theorem fb_no_early es s' : Mono -> FinC -> fbrun s0 es = Some s' ->
  forall i r, s_rq s' i = Some r -> r_q r = None -> r_wr r = [].
Proof.
  intros Mo Fc. assert (G : forall s1, SInv s1 -> (forall i r, s_rq s1 i = Some r -> r_q r = None -> r_wr r = []) ->
    fbrun s1 es = Some s' -> forall i r, s_rq s' i = Some r -> r_q r = None -> r_wr r = []).
  { induction es as [|e es IH]; intros s1 I P E; cbn in E; [injection E as <-; exact P|].
    destruct (fb_ev s1 e) eqn:Fb; [|discriminate E]. destruct (sstep s1 e) as [s2|] eqn:St; [|discriminate E].
    apply (IH s2 (sinv_step s1 e s2 Mo Fc I St)); [|exact E].
    intros i r E2 Nq. destruct (step_mono s1 e s2 I St) as (M & Fr & _).
    destruct (Nat.eq_dec i (ev_id e)) as [->|N]; [|rewrite (Fr i N) in E2; exact (P i r E2 Nq)].
    destruct e as [i|i x|i d|i|i b|i n|i t|i]; cbn [ev_id sstep] in *;
      destruct (s_rq s1 i) as [[h bi cv wr q cm be]|] eqn:K; try discriminate St; dstep St; try discriminate St;
      injection St as <-; cbn in E2; unfold upd in E2; rewrite Nat.eqb_refl in E2; injection E2 as <-; cbn in *;
      try (apply (P i _ K); reflexivity); try reflexivity; try discriminate Nq.
    all: try (apply (P i _ K); cbn; assumption).
    all: cbn in Fb; rewrite K in Fb; cbn in Fb; subst q; discriminate Fb. }
  apply G; [apply sinv_init|intros i r E; discriminate E].
Qed.

(** ** ES280: the streaming request-direction theorem

    On every finite run from the initial state, under the translation
    contract: the invariant; the order of the five facts; the three
    progress measures; the source of every byte on every back-end
    connection; unique dispatch identities; on normal completion the
    written bytes are the full translation, and a complete request can
    always be finished; a connection whose requests are all committed
    carries the full-buffering output; and every continuation of the run
    only extends received bodies, written bytes and connection streams,
    and leaves committed requests untouched. *)
Definition Concl280 (s : sst) : Prop :=
  SInv s /\
  (forall i, (f_commit s i -> f_done s i) /\ (f_done s i -> f_head s i) /\ (f_write s i -> f_head s i) /\ (f_head s i -> f_started s i)) /\
  (forall i r, s_rq s i = Some r ->
     prefix (r_wr r) (r_cv r) /\ (forall h, r_h r = Some h -> prefix (r_cv r) (Tp h (r_in r))) /\
     (forall q, r_q r = Some q -> prefix (r_cv r) (Tf q) /\ prefix (r_wr r) (Tf q))) /\
  (forall b j, In j (s_cn s b) -> exists r h, s_rq s j = Some r /\ r_be r = Some b /\ r_h r = Some h /\ prefix (r_wr r) (Tp h (r_in r))) /\
  (forall b j, In j (removelast (s_cn s b)) -> exists r q, s_rq s j = Some r /\ r_cm r = true /\ r_q r = Some q /\ wrof s j = Tf q) /\
  (forall i b b' k k', disp s i b k -> disp s i b' k' -> b = b' /\ k = k') /\
  (forall i r, s_rq s i = Some r -> r_cm r = true ->
     exists q h t, r_q r = Some q /\ r_wr r = Tf q /\ r_h r = Some h /\ fin h (r_in r) t = Some q /\ PComp h (r_in r) q) /\
  (forall i r q b, s_rq s i = Some r -> r_q r = Some q -> r_cm r = false -> r_be r = Some b ->
     exists s', srun s [EConv i; EWrite i (length (Tf q) - length (r_wr r)); ECommit i] = Some s' /\
       exists r', s_rq s' i = Some r' /\ r_cm r' = true /\ r_wr r' = Tf q) /\
  (forall b, (forall j, In j (s_cn s b) -> committed s j = true) -> cstream s b = flat_map (qtf s) (s_cn s b)) /\
  (forall es' s', srun s es' = Some s' ->
     (forall i r, s_rq s i = Some r -> exists r', s_rq s' i = Some r' /\ RMono r r') /\
     (forall b, prefix (cstream s b) (cstream s' b)) /\
     (forall i b k, disp s i b k -> disp s' i b k)).

Theorem es280 es s : Mono -> PrefixC -> CompleteC -> FinC -> srun s0 es = Some s -> Concl280 s.
Proof.
  intros Mo Pc Cc Fc E. unfold Concl280. pose proof (sinv_run es s Mo Fc E) as I. split; [exact I|].
  split; [intros i; apply facts_order, I|]. split; [intros i r Ei; exact (progress s i r Mo Pc I Ei)|].
  split; [intros b; exact (proj1 (cstream_src s b Mo I))|]. split; [intros b; exact (proj1 (proj2 (cstream_src s b Mo I)))|].
  split; [intros i b b' k k'; apply disp_unique, I|].
  split; [intros i r Ei C; destruct (commit_full s i r I Ei C) as (q & Eq & Ew & _);
          destruct (proj1 I i r Ei) as (_ & _ & _ & _ & R5 & _); destruct (R5 q Eq) as (h & t & Eh & Hq & Bq & Ft);
          exists q, h, t; split; [exact Eq|]; split; [exact Ew|]; split; [exact Eh|]; split; [exact Ft|];
          split; [exact Hq|rewrite Bq; apply prefix_refl]|].
  split; [intros i r q b Ei Eq C Eb; exact (finish s i r q b Mo Cc I Ei Eq C Eb)|].
  split; [intros b; apply cstream_done, I|].
  intros es' s' E'. split; [exact (run_mono s es' s' Mo Fc I E')|]. split; [intros b; exact (cstream_run s es' s' b Mo Fc I E')|].
  clear E. revert s I E'. induction es' as [|e es' IH]; intros s1 I1 E1 i b k D; cbn in E1; [injection E1 as <-; exact D|].
  destruct (sstep s1 e) as [s2|] eqn:St; [|discriminate E1].
  exact (IH s2 (sinv_step s1 e s2 Mo Fc I1 St) E1 i b k (disp_stable s1 e s2 i b k I1 St D)).
Qed.

End Stream.
