(** * PES-III-C2-B (PES92-PES96): response contracts from P3-III-C2-B's
    components

    The components are P3-III-C2-B's ([P3Resp]): a response reader
    Profile, with the reference reader [RdRef] built from the ES
    parameters [ser wok cls eqv], and an early responder, with the
    reference [ERef ef].

    - PES92: the projection is [P3Resp.RdReal rd P] (every answer of
      [rd] is an answer of [P] on the same context, bytes and end flag)
      and [P3Resp.EfReal E ef].
    - PES93 [pes93]: the empty-input half of [ESBytes.RdOnline].
    - PES94 [pes94]: the content half ([eqv x' x]).
    - PES95 [pes95]: the remainder half ([rest ++ z = y]), and [pes95_online]
      the whole of [RdOnline]; [pes95_ref], [pes95_ref_iff]: on [RdRef]
      itself the premise is [RdOnline] (for a reader returning
      suffixes).
    - PES96 [pes96]: [c_ef] from the early responder; [pes96_ref_iff]:
      on [ERef ef] itself the premise is [c_ef].

    [RdOnline] does not constrain [kp]; nothing here does.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes P3Core P3Compose P3Resp.
From FvHttp Require ESBytes.
Import ListNotations.

Section Rd.
  Context {Ctx Rsp B : Type}.
  Variables (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.
  Variable P : @SP (rin Ctx B) (rout Rsp).

  Local Abbreviation Ref := (RdRef ser wok cls eqv).

  (** PES93: no answer on no bytes. *)
  Theorem pes93 : SObsLe P Ref -> RdReal rd P -> forall cx eof, rd cx eof [] = None.
  Proof. intros Le Rl. exact (proj1 (online_of_ref ser wok cls rd eqv P Le Rl)). Qed.

  (** PES94: the response read is equivalent to the one written. *)
  Theorem pes94 : SObsLe P Ref -> RdReal rd P ->
    forall cx x y w z eof x' rest kp, wok cx x -> (cls cx x = true -> y = []) -> w ++ z = ser cx x ++ y ->
      (eof = true -> z = []) -> rd cx eof w = Some (x', rest, kp) -> eqv x' x.
  Proof. intros Le Rl cx x y w z eof x' rest kp Ok Cl Ew Ez Er. exact (proj1 (proj2 (online_of_ref ser wok cls rd eqv P Le Rl) cx x y w z eof x' rest kp Ok Cl Ew Ez Er)). Qed.

  (** PES95: the unread bytes are what follows the response. *)
  Theorem pes95 : SObsLe P Ref -> RdReal rd P ->
    forall cx x y w z eof x' rest kp, wok cx x -> (cls cx x = true -> y = []) -> w ++ z = ser cx x ++ y ->
      (eof = true -> z = []) -> rd cx eof w = Some (x', rest, kp) -> rest ++ z = y.
  Proof. intros Le Rl cx x y w z eof x' rest kp Ok Cl Ew Ez Er. exact (proj2 (proj2 (online_of_ref ser wok cls rd eqv P Le Rl) cx x y w z eof x' rest kp Ok Cl Ew Ez Er)). Qed.

  (** PES95: [c_online]. *)
  Theorem pes95_online : SObsLe P Ref -> RdReal rd P -> ESBytes.RdOnline Rsp B Ctx ser wok cls rd eqv.
  Proof. exact (online_of_ref ser wok cls rd eqv P). Qed.
End Rd.

(** On the reference reader the premise is [RdOnline], for a reader
    that returns suffixes of its input. *)
Section RdRefIff.
  Context {Ctx Rsp B : Type}.
  Variables (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.

  Local Abbreviation Ref := (RdRef ser wok cls eqv).

  Lemma skipn_app_len {A} (u v : list A) : skipn (length u) (u ++ v) = v.
  Proof. induction u as [|a u IH]; [reflexivity|exact IH]. Qed.

  Theorem pes95_ref : ESBytes.RdOnline Rsp B Ctx ser wok cls rd eqv -> RdSuffix rd -> RdReal rd Ref.
  Proof.
    intros (Ne & On) Sf cx eof w x rest kp Er. destruct (Sf _ _ _ _ _ _ Er) as (u & Eu).
    assert (Sk : skipn (length u) w = rest) by (rewrite Eu; apply skipn_app_len).
    assert (F : FrameOK ser wok cls eqv cx eof w x (length u)).
    { split; [intros E; rewrite E, Ne in Er; discriminate Er|]. split; [rewrite Eu, length_app; lia|].
      intros x0 y z Ok Cl Ew Ez. rewrite Sk. exact (On cx x0 y w z eof x rest kp Ok Cl Ew Ez Er). }
    exists (length u). destruct eof.
    - exists [OWait; OWait]. split; [exact (eq_sym Sk)|]. exists (RS [] [] false true). split; [reflexivity|].
      apply (SCons Ref _ _ OWait (RS [cx] [] false true)); [left; split; reflexivity|].
      apply (SCons Ref _ _ OWait (RS [cx] w false true)); [left; split; reflexivity|].
      apply (SCons Ref _ _ (OResp x (length u)) (RS [] (skipn (length u) w) true kp)); [|constructor].
      right. exists cx, [], x, (length u), kp. cbn. split; [reflexivity|]. split; [reflexivity|].
      split; [exact F|]. split; reflexivity.
    - exists [OWait]. split; [exact (eq_sym Sk)|]. exists (RS [] [] false true). split; [reflexivity|].
      apply (SCons Ref _ _ OWait (RS [cx] [] false true)); [left; split; reflexivity|].
      apply (SCons Ref _ _ (OResp x (length u)) (RS [] (skipn (length u) w) false kp)); [|constructor].
      right. exists cx, [], x, (length u), kp. cbn. split; [reflexivity|]. split; [reflexivity|].
      split; [exact F|]. split; reflexivity.
  Qed.

  Theorem pes95_ref_iff : RdSuffix rd -> (RdReal rd Ref <-> ESBytes.RdOnline Rsp B Ctx ser wok cls rd eqv).
  Proof.
    intros Sf. split; [exact (online_of_ref ser wok cls rd eqv Ref (fun _ _ O => O))|].
    intros On. exact (pes95_ref On Sf).
  Qed.
End RdRefIff.

(** ** PES96: [c_ef] *)
Section Ef.
  Context {B P : Type}.
  Variables (E : @SP (list B) (option P)) (ef : list B -> option P).

  Theorem pes96 : ENoEmpty E -> EfReal E ef -> ef [] = None.
  Proof. exact (ef_of_component E ef). Qed.

End Ef.

(** On the reference responder the premise is [c_ef]. *)
Theorem pes96_ref_iff {B P : Type} (ef : list B -> option P) : ENoEmpty (ERef ef) /\ EfReal (ERef ef) ef <-> ef [] = None.
Proof. split; [intros (N & Rl); exact (pes96 _ _ N Rl)|intros Ne; exact (conj (proj2 (eref_noempty_iff ef) Ne) (eref_real ef))]. Qed.
