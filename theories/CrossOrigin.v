(** * Y06: independent origin records across protocols

    As [ChainOrigin] (X03) for the HTTP/1.1 chain: each component keeps
    its own record.  The front end labels its streams ([orgsF], by stream
    id), nginx its writes ([orgsM], by position on hop 2), the back end
    its commits ([orgsB], by position).  On a multiplexed front end the
    commit order is not the stream order, so a position on hop 2 is not a
    stream: the records have to be compared through nginx's commit list.

    - [h2_origin_corresp], [h3_origin_corresp]: if the back end's record
      agrees with the front end's through the commit list
      ([OriginAgree]), every back-end commit carries the origin of the
      one stream whose request it is ([R_h2]); with distinct front-end
      labels, no other committed stream has that origin;
    - [h2_origin_hops], [h3_origin_hops]: agreement on each hop (back end
      with nginx's writes; nginx's writes with the streams) is enough;
    - [h2_origin_iff]: the back end's record names the committed stream
      of each commit iff [OriginAgree] holds;
    - [h2_origin_positional_fails], [h3_origin_positional_fails]: on the
      concrete runs ([H2Run], [H3Run]) a record that numbers streams in
      the order they were opened, compared position by position, does
      not agree, although every back-end request has its stream: the
      comparison through the commit list is needed. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain H2Run H3Run.
From FvHttp Require H2State H2Wire QpackH3 Qpack H3Msg H1Ser Abnf Hpack ReqFwdSp.
Import ListNotations.

Section Origin.
  Variable O : Type.

  (** The back end's record agrees with the front end's through the
      commit list, on the first [n] commits. *)
  Definition OriginAgree (orgsB orgsF : nat -> O) (cm : list nat) (n : nat) : Prop :=
    forall i, i < n -> orgsB i = orgsF (nth i cm 0).

  Definition HopAgree (orgsB orgsM : nat -> O) (n : nat) : Prop := forall i, i < n -> orgsB i = orgsM i.

  Lemma origin_hops orgsB orgsM orgsF cm n :
    HopAgree orgsB orgsM n -> OriginAgree orgsM orgsF cm n -> OriginAgree orgsB orgsF cm n.
  Proof. intros A1 A2 i Hi. rewrite (A1 i Hi). exact (A2 i Hi). Qed.

  (** With distinct front-end labels, a committed stream is named by its
      origin. *)
  Lemma origin_names_stream (orgsF : nat -> O) cm s s' :
    (forall x y, orgsF x = orgsF y -> x = y) -> orgsF s = orgsF s' -> In s cm -> s = s'.
  Proof. intros Inj E _. exact (Inj _ _ E). Qed.

  Section H2.
    Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
    Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
    Variable q : Profile.
    Hypothesis Hh : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
    Hypothesis Hp : forall b, concat (part b) = b.
    Abbreviation HR := (HReach p r limit early hostv buffering part hp ch ReqFwdSp.qw_bytes_sp (spec_full_mr q)).
    Variables (orgsF orgsM orgsB : nat -> O).

    Theorem h2_origin_corresp S : HR S -> rt_ok (h_ws S) ->
      OriginAgree orgsB orgsF (h_cm S) (length (s_got _ _ _ (h_s2 S))) ->
      forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
        exists s x rin, nth_error (h_cm S) i = Some s /\ orgsB i = orgsF s /\ nth_error (h_log S) i = Some (s, x) /\
          h2_req x = Some rin /\ R_h2 hostv rin a /\
          ((forall x y, orgsF x = orgsF y -> x = y) -> forall s', In s' (h_cm S) -> orgsF s' = orgsB i -> s' = s).
    Proof.
      intros H Rt Ag i a Ea.
      destruct (h2_chain_corresp_sp p r limit early hostv buffering part hp ch q S Hh Hp H Rt) as [C _].
      destruct (C i a Ea) as (s & w & x & rin & Es & _ & El & _ & _ & Er & Hr).
      assert (Li : i < length (s_got _ _ _ (h_s2 S))) by (apply nth_error_Some; congruence).
      assert (Eo : orgsB i = orgsF s) by (rewrite (Ag i Li), (nth_error_nth _ _ 0 Es); reflexivity).
      exists s, x, rin. split; [exact Es|]. split; [exact Eo|]. split; [exact El|]. split; [exact Er|]. split; [exact Hr|].
      intros Inj s' I' E'. rewrite Eo in E'. exact (Inj _ _ E').
    Qed.

    Corollary h2_origin_hops S : HR S -> rt_ok (h_ws S) ->
      HopAgree orgsB orgsM (length (s_got _ _ _ (h_s2 S))) ->
      OriginAgree orgsM orgsF (h_cm S) (length (s_got _ _ _ (h_s2 S))) ->
      forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
        exists s x rin, nth_error (h_cm S) i = Some s /\ orgsB i = orgsF s /\ nth_error (h_log S) i = Some (s, x) /\
          h2_req x = Some rin /\ R_h2 hostv rin a.
    Proof.
      intros H Rt A1 A2 i a Ea.
      destruct (h2_origin_corresp S H Rt (origin_hops _ _ _ _ _ A1 A2) i a Ea) as (s & x & rin & E1 & E2 & E3 & E4 & E5 & _).
      exists s, x, rin. auto.
    Qed.

    (** The back end's record names, for each commit, the stream nginx
        committed in that position, iff the records agree. *)
    Theorem h2_origin_iff S : HR S -> rt_ok (h_ws S) ->
      (forall i, i < length (s_got _ _ _ (h_s2 S)) -> exists s, nth_error (h_cm S) i = Some s /\ orgsB i = orgsF s) <->
      OriginAgree orgsB orgsF (h_cm S) (length (s_got _ _ _ (h_s2 S))).
    Proof.
      intros H Rt. split.
      - intros N i Li. destruct (N i Li) as (s & Es & E). rewrite E, (nth_error_nth _ _ 0 Es). reflexivity.
      - intros Ag i Li. destruct (nth_error (s_got _ _ _ (h_s2 S)) i) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia].
        destruct (h2_origin_corresp S H Rt Ag i a Ea) as (s & _ & _ & Es & E & _). exists s. auto.
    Qed.
  End H2.

  Section H3.
    Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
    Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
    Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (q : Profile) (t0 : Qpack.dqtable).
    Hypothesis Hh : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
    Hypothesis Hp : forall b, concat (part b) = b.
    Abbreviation JR := (J3Reach lim early reject mp qpf sget promised hostv buffering part ReqFwdSp.qw_bytes_sp (spec_full_mr q) t0).
    Variables (orgsF orgsM orgsB : nat -> O).

    Theorem h3_origin_corresp S : JR S -> rt_ok (t_ws (j_h3 S)) ->
      OriginAgree orgsB orgsF (t_cm (j_h3 S)) (length (s_got _ _ _ (j_s2 S))) ->
      forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
        exists s c0 x rin, nth_error (t_cm (j_h3 S)) i = Some s /\ orgsB i = orgsF s /\
          nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\ H3Req reject c0 s x rin /\ R_h2 hostv rin a /\
          ((forall x y, orgsF x = orgsF y -> x = y) -> forall s', In s' (t_cm (j_h3 S)) -> orgsF s' = orgsB i -> s' = s).
    Proof.
      intros H Rt Ag i a Ea.
      destruct (h3_chain_corresp_sp lim early reject mp qpf sget promised hostv buffering part q t0 S Hh Hp H Rt) as [C _].
      destruct (C i a Ea) as (s & w & c0 & x & rin & Es & _ & El & _ & _ & Hr & R).
      assert (Li : i < length (s_got _ _ _ (j_s2 S))) by (apply nth_error_Some; congruence).
      assert (Eo : orgsB i = orgsF s) by (rewrite (Ag i Li), (nth_error_nth _ _ 0 Es); reflexivity).
      exists s, c0, x, rin. split; [exact Es|]. split; [exact Eo|]. split; [exact El|]. split; [exact Hr|]. split; [exact R|].
      intros Inj s' I' E'. rewrite Eo in E'. exact (Inj _ _ E').
    Qed.

    Corollary h3_origin_hops S : JR S -> rt_ok (t_ws (j_h3 S)) ->
      HopAgree orgsB orgsM (length (s_got _ _ _ (j_s2 S))) ->
      OriginAgree orgsM orgsF (t_cm (j_h3 S)) (length (s_got _ _ _ (j_s2 S))) ->
      forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
        exists s c0 x rin, nth_error (t_cm (j_h3 S)) i = Some s /\ orgsB i = orgsF s /\
          nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\ H3Req reject c0 s x rin /\ R_h2 hostv rin a.
    Proof.
      intros H Rt A1 A2 i a Ea.
      destruct (h3_origin_corresp S H Rt (origin_hops _ _ _ _ _ A1 A2) i a Ea) as (s & c0 & x & rin & E1 & E2 & E3 & E4 & E5 & _).
      exists s, c0, x, rin. auto.
    Qed.
  End H3.
End Origin.

(** ** Positions are not streams: the concrete runs *)

(** The front end numbers its streams in the order it opened them. *)
Definition open_order (al : list nat) (s : nat) : nat :=
  match find (fun j => Nat.eqb (nth j al 0) s) (seq 0 (length al)) with Some j => j | None => length al end.

Theorem h2_origin_positional_fails :
  exists S, HRex S /\ ~ OriginAgree nat (fun i => i) (open_order (h_al S)) (h_cm S) (length (s_got _ _ _ (h_s2 S))) /\
    OriginAgree nat (fun i => nth i (h_cm S) 0) (fun s => s) (h_cm S) (length (s_got _ _ _ (h_s2 S))).
Proof.
  destruct chain_h2_witness as (S & H & O & _ & _). unfold hobserve in O. injection O as Eal Ecm _ Lg _ _.
  exists S. split; [exact H|]. split.
  - intros A. specialize (A 0 ltac:(rewrite Lg; lia)). rewrite Ecm, Eal in A. vm_compute in A. discriminate A.
  - intros i _. reflexivity.
Qed.

Theorem h3_origin_positional_fails :
  exists S, JRex S /\ ~ OriginAgree nat (fun i => i) (fun s => s / 4) (t_cm (j_h3 S)) (length (s_got _ _ _ (j_s2 S))) /\
    OriginAgree nat (fun i => nth i (t_cm (j_h3 S)) 0) (fun s => s) (t_cm (j_h3 S)) (length (s_got _ _ _ (j_s2 S))).
Proof.
  destruct chain_h3_witness as (S & H & O & _). unfold j3observe in O. injection O as _ _ Ecm _ Lg _.
  exists S. split; [exact H|]. split.
  - intros A. specialize (A 0 ltac:(rewrite Lg; lia)). rewrite Ecm in A. vm_compute in A. discriminate A.
  - intros i _. reflexivity.
Qed.
