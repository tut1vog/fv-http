(** * HF-X-IX, HFX92 (file HXBackSpan): a response taken in hand from HTTP/3
      upstream, and SD-TR's message

    [HFXBackH3.Shown3] says what an intermediary may take in hand on an
    HTTP/3 connection, and [TRConn3.Conn3] what that connection's events say
    of its messages.  Both cut the frames read into messages; here the first
    is found in the second.  This file is a layer between the two, and
    neither rests on it.

    - [same_begin]: with the same sections decoded, a response begins where a
      message of [spans3] does;
    - [shown_span]: a response shown begins where a message of [spans3]
      does, the final one if it is final;
    - [shown_claim]: and the connection's facts have the intermediary's
      claim about that message, with the octets it had read by then;
    - [declared_claim]: if it was declared whole ([HFXBackH3Done]), they
      have the claim that it is whole, which is that act's;
    - [span_shown]: the other way about, each message of [spans3] is a
      response shown, or begins with content;
    - [content_first]: which happens: [XRun] lets a server write DATA before
      any HEADERS, a message for [spans3] and no response here (RFC 9114
      Section 4.1 has it malformed). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXBack HFXH3Free HFXH3End HFXBackH2 HFXBackH3 HFXBackH3Done TRCommon TRConn3.
From Stdlib Require String.
From FvHttp Require HFXH2Front HFUri HFXBackEx.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation interim_fields := HFXH2Front.interim_fields.

(** The two cut the frames alike. *)
Definition part_as (p : part) : part3 := match p with Sect o => PHead o | Cont b => PData b end.
Lemma same_place d l : forall a n, place a n d l = map (fun x => (fst x, part_as (snd x))) (frames3 a n d l).
Proof. induction l as [|[txt u] l IH]; intros a n; [reflexivity|]. cbn [place frames3]. destruct u as [ty|f|c|f]; try apply IH. destruct f; try apply IH; cbn [map fst snd part_as]; now rewrite <- IH. Qed.
Lemma span_of e e' x l : forall a w, In (a, w) (responses3 e l) ->
  exists z h, In (a, z, negb (interim_fields (se_fields w)), h) (spans3 e' x (map (fun y => (fst y, part_as (snd y))) l)) /\ (interim_fields (se_fields w) = false -> h = e').
Proof.
  induction l as [|[[a0 z0] [[fs|]|c]] l IH]; intros a w I; try destruct I. cbn [responses3 map fst snd part_as spans3] in *. destruct (interim_fields fs) eqn:E.
  - destruct I as [I|I]; [injection I as <- <-; exists z0, true; cbn [se_fields]; rewrite E; split; [left; reflexivity|discriminate]|]. destruct (IH _ _ I) as (z & h & J & H). exists z, h. split; [right; exact J|exact H].
  - destruct I as [I|[]]. injection I as <- <-. cbn [se_fields]. rewrite E. eexists. exists e'. split; [left; reflexivity|auto].
Qed.
Theorem same_begin e e' x a n d l f w : In (f, w) (responses3 e (frames3 a n d l)) ->
  exists z h, In (f, z, negb (interim_fields (se_fields w)), h) (spans3 e' x (place a n d l)) /\ (interim_fields (se_fields w) = false -> h = e').
Proof. intros I. rewrite same_place. exact (span_of e e' x _ _ _ I). Qed.
Theorem shown_span Over t r e x : Shown3 Over t r -> exists d z h, Decoded_on AtClient (p2_stream r) t d /\
  In (p2_start r, z, negb (interim_fields (se_fields (p2_seen r))), h) (spans3 e x (place 0 0 d (heard AtClient (p2_stream r) t))) /\ (interim_fields (se_fields (p2_seen r)) = false -> h = e).
Proof.
  intros (_ & d & e0 & D & _ & I). destruct (span_of _ e x _ _ _ I) as (z & h & J & H). exists d, z, h. rewrite same_place. auto.
Qed.
Lemma on_request_is i : on_request i = true -> is_req i.
Proof. apply Nat.eqb_eq. Qed.
Lemma decodes_later who i t t' d : Decoded_on who i t d -> Decodes who i (t ++ t') d.
Proof. intros D j fs E. destruct (D _ _ E) as (s & f & I & Es). exists s, f. split; [apply in_or_app; auto|exact Es]. Qed.
(** [t1] is what had happened on the connection when the response was taken. *)
Theorem shown_claim Over t1 t2 r : Shown3 Over (xs t1) r -> exists z h, Conn3 (t1 ++ t2) (Says (claim3 (p2_stream r) false (p2_start r, z, negb (interim_fields (se_fields (p2_seen r))), h))).
Proof.
  intros S. pose proof (proj1 S) as Rq. destruct (shown_span _ _ _ false 0 S) as (d & z & h & D & I & _). exists z, h.
  refine (N_read _ false _ t1 t2 d _ (on_request_is _ Rq) eq_refl _ I). rewrite xs_app. exact (decodes_later _ _ _ _ _ D).
Qed.
Theorem declared_claim l r t2 : shows_done l r -> se_whole (p2_seen r) = true -> interim_fields (se_fields (p2_seen r)) = false ->
  exists z, Conn3 (l ++ t2) (Says (claim3 (p2_stream r) false (p2_start r, z, true, true))).
Proof.
  intros S W N. destruct (whole_declared _ _ S W N) as (t1 & t3 & -> & S1). pose proof (proj1 S1) as Rq.
  assert (X : exists x, Told AtClient (p2_stream r) t1 x).
  { destruct (existsb (fun e => match e with CEnd AtClient j => j =? p2_stream r | _ => false end) t1) eqn:E.
    - exists 1. left. split; [reflexivity|]. apply existsb_exists in E as (e & I & E). destruct e as [y|[|] j|w j]; try discriminate E. apply Nat.eqb_eq in E as ->. exact I.
    - exists 0. right. split; [reflexivity|]. intros I. apply not_true_iff_false in E. apply E. apply existsb_exists. exists (CEnd AtClient (p2_stream r)). split; [exact I|apply Nat.eqb_refl]. }
  destruct X as (x & X). destruct (shown_span _ _ _ true x S1) as (d & z & h & D & I & H). specialize (H N). subst h. rewrite N in I. exists z.
  refine (N_done _ false _ t1 (t3 ++ t2) d x _ (on_request_is _ Rq) _ _ X I); [rewrite <- app_assoc; reflexivity|]. rewrite <- app_assoc, xs_app. exact (decodes_later _ _ _ _ _ D).
Qed.

(** ** The other way about *)
Theorem span_shown e e' x d l f z la h : In (f, z, la, h) (spans3 e' x (place 0 0 d l)) -> (exists w, In (f, w) (responses3 e (frames3 0 0 d l)) /\ la = negb (interim_fields (se_fields w))) \/ exists z' b, In (f, z', PData b) (place 0 0 d l).
Proof.
  rewrite same_place. generalize (frames3 0 0 d l) as q. intros q. induction q as [|[[a0 z0] [[fs|]|c]] q IH]; intros I; try destruct I; cbn [responses3 map fst snd part_as spans3] in *.
  - destruct (interim_fields fs) eqn:E; destruct I as [I|I].
    + injection I as <- <- <- <-. left. eexists. split; [left; reflexivity|]. cbn [se_fields]. now rewrite E.
    + destruct (IH I) as [(w & J & L)|(z' & b & J)]; [left; exists w; split; [right; exact J|exact L]|right; exists z', b; right; exact J].
    + injection I as <- <- <- <-. left. eexists. split; [left; reflexivity|]. cbn [se_fields]. now rewrite E.
    + destruct I.
  - injection H as <- <- <- <-. right. exists z0, c. left. reflexivity.
  - destruct H.
Qed.
Import HFXBackEx.
Local Abbreviation B := HFUri.B.
Definition bare : list xev := content3 AtServer 0 (B "abc").
Theorem content_first : exists s, BConn h3_back bare s /\ Conn3 (map CX bare) (Says (claim3 0 false (0, 5, true, false))) /\ forall Over r, p2_stream r = 0 -> ~ Shown3 Over bare r.
Proof.
  destruct (xgo_conn bare ltac:(vm_compute; reflexivity)) as (s & C). exists s. split; [exact C|]. split.
  - refine (N_read _ false 0 (map CX bare) [] (fun _ => None) _ eq_refl _ _ _); [symmetry; apply app_nil_r|intros j fs E; discriminate E|vm_compute; left; reflexivity].
  - intros Over [i st v] E (_ & d & e & _ & _ & I). cbn in E. subst i. vm_compute in I. destruct I.
Qed.
