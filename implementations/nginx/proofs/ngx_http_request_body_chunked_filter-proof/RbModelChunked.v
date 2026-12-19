(** * Model of ngx_http_request_body_chunked_filter over one input buffer

    The input buffer is the byte array [s] (offsets from its start); the
    filter's state while it walks the buffer is [ck].  Output buffers point
    into the same array: [(start, last)] offsets.  Allocation outcomes come
    from an oracle [k_or] (the proof takes the outcomes the allocator
    recorded) and are logged in [k_ev]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib RbModel.

(** [memmove(s + k, s + j, n)] on the byte list, as the callee's spec
    states it. *)
Definition move {A} (s : list A) (k j n : Z) : list A :=
  sublist 0 k s ++ sublist j (j + n) s ++ sublist (k + n) (Zlength s) s.

Record ck : Type := mkck {
  k_s : list byte;          (* the bytes of the input buffer *)
  k_pos : Z;                (* cl->buf->pos *)
  k_q : cst; k_sz : Z; k_len : val;   (* *rb->chunked *)
  k_cln : Z;                (* r->headers_in.content_length_n *)
  k_b : option Z;           (* b->last, while b is a data buffer of this input buffer *)
  k_outs : list (Z * Z);    (* the data buffers passed on: (start, last) *)
  k_or : list bool;         (* allocation outcomes still to come *)
  k_ev : list bool;         (* allocation outcomes so far *)
  k_done : bool             (* the body ended (rb->rest = 0) *)
}.

Definition alloc (o : list bool) : bool * list bool :=
  match o with [] => (true, []) | b :: o' => (b, o') end.

(** After the parser's call. *)
Definition k_parsed (st : ck) (r : result) : ck :=
  mkck (k_s st) (opos r (k_pos st)) (ost r (k_q st)) (r_size r) (olen r (k_len st))
       (k_cln st) (k_b st) (k_outs st) (k_or st) (k_ev st) (k_done st).

(** The last element's [last] set to [l]. *)
Definition set_last (outs : list (Z * Z)) (l : Z) : list (Z * Z) :=
  match rev outs with
  | [] => []
  | (st, _) :: r => rev r ++ [(st, l)]
  end.

(** A small chunk moved down behind the previous data ([b->last]). *)
Definition k_inplace (st : ck) (bl : Z) : ck :=
  mkck (move (k_s st) bl (k_pos st) (k_sz st)) (k_pos st + k_sz st) CData 0 (k_len st)
       (k_cln st + k_sz st) (Some (bl + k_sz st)) (set_last (k_outs st) (bl + k_sz st))
       (k_or st) (k_ev st) (k_done st).

(** A new output buffer over the chunk data present. *)
Definition k_take (st : ck) (o' : list bool) : ck :=
  let avail := Zlength (k_s st) - k_pos st in
  let k := if avail >? k_sz st then k_sz st else avail in
  mkck (k_s st) (k_pos st + k) CData (k_sz st - k) (k_len st) (k_cln st + k)
       (Some (k_pos st + k)) (k_outs st ++ [(k_pos st, k_pos st + k)]) o'
       (k_ev st ++ [true]) (k_done st).

Definition k_fail (st : ck) (o' : list bool) : ck :=
  mkck (k_s st) (k_pos st) (k_q st) (k_sz st) (k_len st) (k_cln st) (k_b st) (k_outs st) o'
       (k_ev st ++ [false]) (k_done st).

Definition k_end (st : ck) (o' : list bool) : ck :=
  mkck (k_s st) (k_pos st) (k_q st) (k_sz st) (k_len st) (k_cln st) (k_b st) (k_outs st) o'
       (k_ev st ++ [true]) true.

Definition k_setdone (st : ck) : ck :=
  mkck (k_s st) (k_pos st) (k_q st) (k_sz st) (k_len st) (k_cln st) (k_b st) (k_outs st)
       (k_or st) (k_ev st) true.

(** How the inner loop ends. *)
Inductive kout :=
  | KDone (st : ck)       (* NGX_DONE, the end-of-body buffer allocated: break *)
  | KAgain (st : ck)      (* NGX_AGAIN: break *)
  | K413 (st : ck)        (* client_max_body_size exceeded *)
  | K400 (st : ck)        (* invalid framing *)
  | K500 (st : ck)        (* an allocation failed *)
  | KFuel.

(** The decision after an NGX_OK, for [client_max_body_size = cmbs]. *)
Definition k_ok (cmbs : Z) (st : ck) : option (ck + ck + ck) :=
  (* None: 413; Some (inl (inl st')): in place; Some (inl (inr st')): new
     buffer; Some (inr st'): allocation failed *)
  if andb (negb (cmbs =? 0)) (cmbs - k_cln st <? k_sz st) then None
  else
    match k_b st with
    | Some bl =>
        if andb (k_sz st <=? 128) (k_sz st <=? Zlength (k_s st) - k_pos st)
        then Some (inl (inl (k_inplace st bl)))
        else let (a, o') := alloc (k_or st) in
             if a then Some (inl (inr (k_take st o'))) else Some (inr (k_fail st o'))
    | None =>
        let (a, o') := alloc (k_or st) in
        if a then Some (inl (inr (k_take st o'))) else Some (inr (k_fail st o'))
    end.

(** One turn of the inner loop: it ends ([inl]) or goes on ([inr]). *)
Definition kstep (cmbs : Z) (st : ck) : kout + ck :=
  let r := pc (k_s st) (k_pos st) (k_q st) (k_sz st) in
  let st1 := k_parsed st r in
  if r_rc r =? NGX_OK then
    match k_ok cmbs st1 with
    | None => inl (K413 st1)
    | Some (inl (inl st2)) => inr st2
    | Some (inl (inr st2)) => inr st2
    | Some (inr st2) => inl (K500 st2)
    end
  else if r_rc r =? NGX_DONE then
    let (a, o') := alloc (k_or st1) in
    if a then inl (KDone (k_end st1 o')) else inl (K500 (k_setdone (k_fail st1 o')))
  else if r_rc r =? NGX_AGAIN then inl (KAgain st1)
  else inl (K400 st1).

Fixpoint kloop (n : nat) (cmbs : Z) (st : ck) : kout :=
  match n with
  | O => KFuel
  | S n' => match kstep cmbs st with inl o => o | inr st' => kloop n' cmbs st' end
  end.

Definition kfuel (st : ck) : nat := Z.to_nat (Zlength (k_s st) - k_pos st + 1).

Definition kfinal (cmbs : Z) (st : ck) : kout := kloop (kfuel st) cmbs st.

(** ** Invariant of the walk over one buffer started at [p0] *)

Definition outs_ok (p0 len : Z) (outs : list (Z * Z)) : Prop :=
  Forall (fun o => p0 <= fst o <= snd o /\ snd o <= len) outs.

Definition kinv (p0 cmbs : Z) (st : ck) : Prop :=
  0 <= p0 <= k_pos st /\ k_pos st <= Zlength (k_s st) /\ cwf (k_q st) (k_sz st) /\
  outs_ok p0 (Zlength (k_s st)) (k_outs st) /\
  (forall bl, k_b st = Some bl ->
     p0 <= bl <= k_pos st /\ exists st0 init, k_outs st = init ++ [(st0, bl)]) /\
  0 <= k_cln st /\ (cmbs <> 0 -> k_cln st <= cmbs).

(** ** The walk ends within its fuel *)

Definition with_or (st : ck) (o : list bool) : ck :=
  mkck (k_s st) (k_pos st) (k_q st) (k_sz st) (k_len st) (k_cln st) (k_b st) (k_outs st) o
       (k_ev st) (k_done st).

Definition kok (st : ck) : Prop :=
  0 <= k_pos st <= Zlength (k_s st) /\ cwf (k_q st) (k_sz st).

Lemma Zlength_move {A} (s : list A) k j n :
  0 <= k -> 0 <= j -> 0 <= n -> k + n <= Zlength s -> j + n <= Zlength s ->
  Zlength (move s k j n) = Zlength s.
Proof.
  intros. unfold move. rewrite !Zlength_app, !Zlength_sublist by lia. lia.
Qed.

Lemma kstep_progress cmbs st st' :
  kok st -> (forall bl, k_b st = Some bl -> 0 <= bl <= k_pos st) ->
  kstep cmbs st = inr st' ->
  kok st' /\ k_pos st < k_pos st' /\ Zlength (k_s st') = Zlength (k_s st).
Proof.
  intros [Hp Hw] Hb E. unfold kstep in E.
  pose proof (pc_facts (k_s st) (k_pos st) (k_q st) (k_sz st) Hp Hw) as (F1 & F2 & F3 & FOK & FAG & FDN).
  destruct (Z.eqb_spec (r_rc (pc (k_s st) (k_pos st) (k_q st) (k_sz st))) NGX_OK) as [Eok|Eok].
  2:{ destruct (_ =? NGX_DONE); [destruct (alloc _) as [[|] ?]; discriminate|].
      destruct (_ =? NGX_AGAIN); discriminate. }
  destruct (FOK Eok) as (O1 & O2 & O3 & O4 & _).
  set (r := pc (k_s st) (k_pos st) (k_q st) (k_sz st)) in *.
  unfold k_ok in E. cbn [k_parsed k_cln k_sz k_b k_s k_pos k_or] in E.
  destruct (andb _ _); [discriminate|].
  assert (Htake : forall o', inr (k_take (k_parsed st r) o') = @inr kout ck st' ->
            kok st' /\ k_pos st < k_pos st' /\ Zlength (k_s st') = Zlength (k_s st)).
  { intros o' E'. injection E' as <-. unfold k_take, kok; cbn.
    destruct (Z.gtb_spec (Zlength (k_s st) - opos r (k_pos st)) (r_size r));
      (split; [split; [lia|apply cwf_data_taken; lia]|lia]). }
  destruct (k_b st) as [bl|].
  - destruct (andb (r_size r <=? 128) _) eqn:Ec.
    + injection E as <-. apply andb_prop in Ec as [_ Ec]. apply Z.leb_le in Ec.
      unfold k_inplace, kok; cbn [k_s k_pos k_q k_sz k_parsed]. specialize (Hb bl eq_refl).
      rewrite Zlength_move by lia. split; [split; [lia|apply cwf_data_taken; unfold MAXOFF; lia]|lia].
    + destruct (alloc (k_or st)) as [[|] o']; [apply (Htake o' E)|discriminate].
  - destruct (alloc (k_or st)) as [[|] o']; [apply (Htake o' E)|discriminate].
Qed.

Definition kbok (st : ck) : Prop := forall bl, k_b st = Some bl -> 0 <= bl <= k_pos st.

Lemma kstep_kbok cmbs st st' : kok st -> kbok st -> kstep cmbs st = inr st' -> kbok st'.
Proof.
  intros [Hp Hw] Hb E. unfold kstep in E.
  pose proof (pc_facts (k_s st) (k_pos st) (k_q st) (k_sz st) Hp Hw) as (F1 & F2 & F3 & FOK & FAG & FDN).
  destruct (Z.eqb_spec (r_rc (pc (k_s st) (k_pos st) (k_q st) (k_sz st))) NGX_OK) as [Eok|Eok].
  2:{ destruct (_ =? NGX_DONE); [destruct (alloc _) as [[|] ?]; discriminate|].
      destruct (_ =? NGX_AGAIN); discriminate. }
  destruct (FOK Eok) as (O1 & O2 & O3 & O4 & _).
  set (r := pc (k_s st) (k_pos st) (k_q st) (k_sz st)) in *.
  unfold k_ok in E. cbn [k_parsed k_cln k_sz k_b k_s k_pos k_or] in E.
  destruct (andb _ _); [discriminate|].
  assert (Htake : forall o', inr (k_take (k_parsed st r) o') = @inr kout ck st' -> kbok st').
  { intros o' E'. injection E' as <-. intros bl' E'. unfold k_take in *; cbn in *.
    injection E' as <-. destruct (Z.gtb_spec (Zlength (k_s st) - opos r (k_pos st)) (r_size r)); lia. }
  destruct (k_b st) as [bl|] eqn:Eb.
  - destruct (andb (r_size r <=? 128) _) eqn:Ec.
    + injection E as <-. intros bl' E'. unfold k_inplace in E'; cbn in E'. injection E' as <-.
      cbn. specialize (Hb bl Eb). lia.
    + destruct (alloc (k_or st)) as [[|] o']; [apply (Htake o' E)|discriminate].
  - destruct (alloc (k_or st)) as [[|] o']; [apply (Htake o' E)|discriminate].
Qed.

Lemma kloop_stable cmbs N : forall n m st,
  (n <= N)%nat -> (kfuel st <= n)%nat -> (kfuel st <= m)%nat -> kok st -> kbok st ->
  kloop n cmbs st = kloop m cmbs st /\ kloop n cmbs st <> KFuel.
Proof.
  induction N as [|N IH]; intros n m st HN Hn Hm Hk Hb; unfold kfuel in *.
  - destruct Hk. lia.
  - destruct n as [|n]; [destruct Hk; lia|]. destruct m as [|m]; [destruct Hk; lia|].
    cbn [kloop]. destruct (kstep cmbs st) as [o|st'] eqn:E.
    + split; [auto|]. unfold kstep in E.
      destruct (_ =? NGX_OK).
      * destruct (k_ok _ _) as [[[?|?]|?]|]; try discriminate; injection E as <-; discriminate.
      * destruct (_ =? NGX_DONE); [destruct (alloc _) as [[|] ?]; injection E as <-; discriminate|].
        destruct (_ =? NGX_AGAIN); injection E as <-; discriminate.
    + pose proof (kstep_progress cmbs st st' Hk Hb E) as (Hk' & Hlt & Hl).
      pose proof (kstep_kbok cmbs st st' Hk Hb E) as Hb'.
      pose proof Hk as [Hp _]. pose proof Hk' as [Hp' _].
      apply IH; unfold kfuel; auto; lia.
Qed.

Lemma kfinal_step cmbs st :
  kok st -> kbok st ->
  kfinal cmbs st <> KFuel /\
  match kstep cmbs st with
  | inl o => kfinal cmbs st = o
  | inr st' => kfinal cmbs st = kfinal cmbs st'
  end.
Proof.
  intros Hk Hb. unfold kfinal.
  pose proof (kloop_stable cmbs (kfuel st) (kfuel st) (kfuel st) st ltac:(lia) ltac:(lia) ltac:(lia) Hk Hb)
    as [_ Hnf]. split; [exact Hnf|].
  pose proof Hk as [Hp _].
  assert (En : exists n, kfuel st = S n) by (exists (pred (kfuel st)); unfold kfuel; lia).
  destruct En as [n En]. rewrite En.
  cbn [kloop]. destruct (kstep cmbs st) as [o|st'] eqn:E; [reflexivity|].
  pose proof (kstep_progress cmbs st st' Hk Hb E) as (Hk' & Hlt & Hl).
  pose proof (kstep_kbok cmbs st st' Hk Hb E) as Hb'.
  pose proof Hk' as [Hp' Hw'].
  apply (kloop_stable cmbs n); unfold kfuel in *; try lia; auto.
Qed.
