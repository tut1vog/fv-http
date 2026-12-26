(** RFC 9000 §2.1 as used in RFC 9114 §6. QUIC delivers ordered bytes
    per stream and accounts for stream credit. Stream type is learned
    from the first integer on a unidirectional stream, not its ID. *)
From Stdlib Require Import List Arith Bool Lia ZArith.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Lifecycle.
Import ListNotations.

Inductive direction := Bidi | Uni.
Definition opposite p := match p with AtServer => AtClient | AtClient => AtServer end.
Definition residue who dir :=
  match who,dir with
  | AtClient,Bidi => 0 | AtServer,Bidi => 1
  | AtClient,Uni => 2 | AtServer,Uni => 3
  end.
Definition number who dir index := index * 4 + residue who dir.
Definition in_range id := (Z.of_nat id < 2^62)%Z.
Definition identifiers who dir id := in_range id /\ id mod 4 = residue who dir.
Definition initiator id := if Nat.even (id mod 4) then AtClient else AtServer.
Definition direction_of id := if id mod 4 <? 2 then Bidi else Uni.

Lemma residue_bound who dir : residue who dir < 4.
Proof. destruct who, dir; cbn; lia. Qed.
Theorem classified who dir i : number who dir i mod 4 = residue who dir.
Proof.
  unfold number. rewrite Nat.add_comm, Nat.Div0.mod_add.
  apply Nat.mod_small,residue_bound.
Qed.
Theorem unique_type a b d e id :
  identifiers a d id -> identifiers b e id -> a = b /\ d = e.
Proof.
  intros [_ A] [_ B]. destruct a,b,d,e; cbn [residue] in A,B; intuition congruence.
Qed.
Theorem recover id : number (initiator id) (direction_of id) (id / 4) = id.
Proof.
  unfold number,initiator,direction_of.
  pose proof (Nat.div_mod id 4 ltac:(lia)).
  pose proof (Nat.mod_upper_bound id 4 ltac:(lia)).
  remember (id mod 4) as r. destruct r as [|[|[|[|r]]]]; try lia; remember (id / 4) as n; simpl in *; lia.
Qed.

(** The high-water mark is a count, including streams implicitly opened
    by use of a higher index. Delivery on a lower stream may occur later. *)
Definition allocated who dir count id :=
  identifiers who dir id /\ id / 4 < count.
Definition extend count index := Nat.max count (S index).
Theorem opens_lower who dir count i j :
  j <= i -> in_range (number who dir i) ->
  allocated who dir (extend count i) (number who dir j).
Proof.
  intros L R. split.
  - split; [|apply classified]. unfold in_range,number in *. lia.
  - unfold extend,number. apply Nat.lt_le_trans with (S i); [apply Nat.Div0.div_lt_upper_bound; pose proof (residue_bound who dir); lia|apply Nat.le_max_r].
Qed.
Theorem not_reused who dir count i id :
  allocated who dir count id -> count <= i -> id <> number who dir i.
Proof. intros [_ A] B ->. unfold number in A. assert (count <= (i * 4 + residue who dir) / 4) by (apply Nat.div_le_lower_bound; lia). lia. Qed.

Inductive first_uni who supported seen id e input : registry -> bytes -> Prop :=
| First k tail :
    identifiers (opposite who) Uni id ->
    ~In id (map fst seen) ->
    read_type supported e input = Typed k tail ->
    register who seen id k (Added ((id,k)::seen)) ->
    first_uni who supported seen id e input ((id,k)::seen) tail.

Theorem recorded who supported seen id e input seen' tail :
  streams who seen -> first_uni who supported seen id e input seen' tail ->
  streams who seen'.
Proof. intros S U. inversion U; subst. econstructor; eauto. Qed.
Theorem from_client supported seen id e input seen' tail :
  first_uni AtServer supported seen id e input seen' tail -> id mod 4 = 2.
Proof. intros H. inversion H; subst. exact (proj2 H0). Qed.
Theorem from_server supported seen id e input seen' tail :
  first_uni AtClient supported seen id e input seen' tail -> id mod 4 = 3.
Proof. intros H. inversion H; subst. exact (proj2 H0). Qed.
Theorem request_pair ext hop other id rid q r m :
  in_range id -> exchange ext hop other id rid q r m ->
  identifiers AtClient Bidi id /\ rid = id.
Proof. intros R [I [E _]]. split; [split; assumption|assumption]. Qed.

Example stream_classes :
  map (number AtClient Uni) [0;1;2] = [2;6;10] /\
  map (number AtServer Uni) [0;1;2] = [3;7;11] /\
  map (number AtClient Bidi) [0;1;2] = [0;4;8].
Proof. repeat split. Qed.
Example client_control :
  first_uni AtServer (fun _ => false) [] 2 Open [x00] [(2,Control)] [].
Proof.
  econstructor; [split; [unfold in_range; cbn; lia|reflexivity]|auto|reflexivity|].
  apply open_once. cbn [admission occupied]. auto.
Qed.
