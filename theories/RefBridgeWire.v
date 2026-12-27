(** Reframe one completed message. The HTTP/2 input includes the preface
    and uses only stream 1. The HTTP/3 input is a FIN-delimited request
    stream following the independent control exchange. Every emitted
    message is read back through the destination decoder. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import H2Wire H2State H2Frame H2Send H2Enc H2Msg H2Resp
    RefH2 RefH3 RefCore RefBridge.
Import ListNotations.

Definition exact2 role x :=
  match h2_incoming role x, h2_prefix role x with
  | Some y, Some z =>
      bytes_eqb y z &&
      match frames h2_limit y with
      | WOk fs => forallb (fun f => f_sid f <=? 1) fs
      | _ => false end
  | _,_ => false end.

Definition read_query v secure x :=
  match v with
  | 1 => parse1 secure x
  | 2 => if exact2 RServer x then
           match h2_requests x with Some [(1,r)] => collect23 r | _ => None end
         else None
  | 3 => match ref3_read x with Some r => collect23 r | None => None end
  | _ => None end.

Definition read_reply v m x :=
  match v with
  | 1 => parse1r m x
  | 2 => if exact2 RClient x then
           match h2_responses [(m,[],[],[])] x with Some [(1,r)] => answer23 m r | _ => None end
         else None
  | 3 => match ref3_read_response m x with Some r => answer23 m r | None => None end
  | _ => None end.

Definition encode role v p :=
  match p with
  | None => None
  | Some (fs,b) =>
    match v with
    | 2 => if forallb short fs then
             option_map (fun w => emit_preface role [] ++ w) (h2_write role (h2_block 1 fs b))
           else None
    | 3 => ref3_emit fs b
    | _ => None end
  end.
Definition write_query v secure q :=
  if v =? 1 then to1 secure q else encode RClient v (to23 q).
Definition write_reply v m r :=
  if v =? 1 then to1r m r else encode RServer v (to23r m r).

Fixpoint eq_fields (xs ys : list field) :=
  match xs,ys with
  | [],[] => true
  | (n,v)::ns,(m,u)::ms => bytes_eqb n m && bytes_eqb v u && eq_fields ns ms
  | _,_ => false end.
Definition eq_query q p :=
  bytes_eqb (method q) (method p) && bytes_eqb (proto q) (proto p) &&
  bytes_eqb (authority q) (authority p) && bytes_eqb (path q) (path p) &&
  eq_fields (headers q) (headers p) && bytes_eqb (content q) (content p).
Definition eq_reply r p :=
  Nat.eqb (status r) (status p) && eq_fields (lines r) (lines p) &&
  bytes_eqb (payload r) (payload p).

Definition convert {A : Type} (read : bytes -> option A) (write : A -> option bytes)
    (back : bytes -> option A) (same : A -> A -> bool) x :=
  match read x with
  | None => None
  | Some q => match write q with
    | None => None
    | Some y => match back y with
      | None => None
      | Some r => if same q r then Some y else None end end end.
Definition bridge_request_as src dst secure :=
  convert (read_query src secure) (write_query dst secure) (read_query dst secure) eq_query.
Definition bridge_request src dst := bridge_request_as src dst false.
Definition bridge_response src dst m :=
  convert (read_reply src m) (write_reply dst m) (read_reply dst m) eq_reply.

Lemma eq_fields_ok xs ys : eq_fields xs ys = true <-> xs = ys.
Proof.
  revert ys. induction xs as [|[a b] xs IH]; intros [|[c d] ys]; cbn [eq_fields];
    try (split; [discriminate|discriminate]); try tauto.
  rewrite !andb_true_iff,!bytes_eqb_eq,IH. split; [intros [[-> ->] ->]; reflexivity|].
  intros H. inversion H. auto.
Qed.
Lemma eq_query_ok q r : eq_query q r = true <-> q = r.
Proof.
  unfold eq_query. rewrite !andb_true_iff,!bytes_eqb_eq, eq_fields_ok.
  destruct q,r. cbn. split; [intros [[[[[-> ->] ->] ->] ->] ->]; reflexivity|].
  intros H. inversion H. auto 8.
Qed.
Lemma eq_reply_ok r p : eq_reply r p = true <-> r = p.
Proof.
  unfold eq_reply. rewrite !andb_true_iff,Nat.eqb_eq, bytes_eqb_eq, eq_fields_ok.
  destruct r,p. cbn. split; [intros [[-> ->] ->]; reflexivity|].
  intros H. inversion H. auto.
Qed.

Lemma convert_ok {A} read write back same x y :
  (forall p q : A, same p q = true <-> p = q) ->
  (convert read write back same x = Some y <->
    exists p, read x = Some p /\ write p = Some y /\ back y = Some p).
Proof.
  intros E. unfold convert. split.
  - destruct (read x) as [p|] eqn:P; [|discriminate].
    destruct (write p) as [w|] eqn:W; [|discriminate].
    destruct (back w) as [q|] eqn:Q; [|discriminate].
    destruct (same p q) eqn:S; [|discriminate].
    apply E in S. subst q. intros [= <-]. exists p. auto.
  - intros (p & P & W & B). rewrite P,W,B,(proj2 (E p p) eq_refl). reflexivity.
Qed.

(** Same method, scheme, authority, path, ordered regular fields and
    content in every accepted cross-version conversion. The reverse
    implication gives progress when both codecs support the message. *)
Theorem request_conversion src dst secure x y :
  bridge_request_as src dst secure x = Some y <->
  exists p, read_query src secure x = Some p /\ write_query dst secure p = Some y /\
    read_query dst secure y = Some p.
Proof. apply convert_ok,eq_query_ok. Qed.
Theorem response_conversion src dst m x y :
  bridge_response src dst m x = Some y <->
  exists r, read_reply src m x = Some r /\ write_reply dst m r = Some y /\
    read_reply dst m y = Some r.
Proof. apply convert_ok,eq_reply_ok. Qed.

Theorem request_chain a b c secure x y z :
  bridge_request_as a b secure x = Some y ->
  bridge_request_as b c secure y = Some z ->
  bridge_request_as a c secure x = Some z.
Proof.
  rewrite !request_conversion. intros (p & A & B & C) (q & D & E & F).
  rewrite C in D. injection D as <-. exists p. auto.
Qed.
Theorem response_chain a b c m x y z :
  bridge_response a b m x = Some y ->
  bridge_response b c m y = Some z ->
  bridge_response a c m x = Some z.
Proof.
  rewrite !response_conversion. intros (p & A & B & C) (q & D & E & F).
  rewrite C in D. injection D as <-. exists p. auto.
Qed.

Lemma query_host v s x q : read_query v s x = Some q ->
  HFResource.a_host (HFResource.parse_auth (authority q)) <> [].
Proof.
  destruct v as [|[|[|[|v]]]]; cbn [read_query]; try discriminate.
  - unfold parse1. destruct (check_q x); [apply collect1_host|discriminate].
  - destruct (exact2 _ _); [|discriminate].
    destruct (h2_requests x) as [[|[[|[|i]] r] [|a l]]|]; try discriminate. apply collect23_host.
  - destruct (ref3_read x); [apply collect23_host|discriminate].
Qed.
Theorem conversion_host src dst s x y : bridge_request_as src dst s x = Some y ->
  exists q, read_query dst s y = Some q /\ HFResource.a_host (HFResource.parse_auth (authority q)) <> [].
Proof.
  rewrite request_conversion. intros (q & _ & _ & D). exists q. split; [exact D|].
  exact (query_host _ _ _ _ D).
Qed.
