(** * IV859: what HCC-X v0.1 asks of a response before it can be safe

    Facts about [XOneH1B] alone, HCC-X v0.1 on one HTTP/1.1 connection; its
    definitions are not changed and no program is here.

    - [safe_reads]: in a safe observation each response written for an
      exchange has a request of that exchange which the server read whole, at
      the place of a listed message of the client, and both views of it have
      no part missing;
    - [unread_not_safe]: so an observation in which the server answered a
      request that it never read whole is not safe, however the rest of it is
      recorded.  RFC 9112 9.3 and 9.6 allow such an exchange, when the
      connection is closed after it.

    [XOneH1B.partial_not_safe] says this for an observation that records the
    partial read.  Here it is said for one that leaves it out as well.
    No axiom. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneDec XOneH1B.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma read_key b x : In x (r (xdir b)) -> bp b = None -> exists y, In y (br b) /\ rk x = bkey y /\ rs x = srcof (bw b) (bsp y) /\ rv x = bval y.
Proof.
  intros I P. unfold xdir in I. cbn [r] in I. rewrite P, app_nil_r in I. apply in_map_iff in I as ([n y] & <- & I). exists y. split; [exact (indexed_in _ _ _ I)|]. auto.
Qed.
Lemma key_in b k : In k (rkeys (xdir b)) -> bp b = None -> exists x y, In x (r (xdir b)) /\ In y (br b) /\ rk x = Some k /\ bkey y = Some k /\ rs x = srcof (bw b) (bsp y) /\ rv x = bval y.
Proof.
  intros I P. apply somes_in, in_map_iff in I as (x & Kx & I). destruct (read_key b x I P) as (y & Iy & Ky & Sy & Vy). exists x, y. repeat (split; [first [assumption|congruence]|]). auto.
Qed.
Lemma answered_key b y k : In y (bw b) -> bkey y = Some k -> In k (wkeys (xdir b)).
Proof.
  intros I E. apply In_nth_error in I as (n & N). apply somes_in, in_map_iff. exists (Wr (0, n) (bkey y) (bval y)). split; [exact E|]. unfold xdir. cbn [w]. apply in_map_iff. exists (n, y). split; [reflexivity|exact (indexed_of_nth _ _ _ N)].
Qed.
Theorem safe_reads o y k : HSafe o -> In y (bw (hr o)) -> bkey y = Some k ->
  exists x m, In x (br (hq o)) /\ bkey x = Some k /\ In m (bw (hq o)) /\ bkey m = Some k /\ bsp m = bsp x /\ hfull (bval m) /\ hfull (bval x).
Proof.
  intros (W & N & (E & _ & F)) Iy Ky. destruct E as (_ & (_ & Rc) & _ & Sq & _ & _ & _ & (Fw & Fr) & _). destruct F as (_ & _ & _ & _ & _ & _ & Pq & _).
  pose proof (answered_key _ _ _ Iy Ky) as Kr. destruct (in_dec Nat.eq_dec k (rkeys (rqs (xone o)))) as [I|I].
  2:{ exfalso. apply N. assert (O : forall o', hq o' = hq o -> bw (hr o') = bw (hr o) -> HConflict0 o').
      { intros o' Q R. left. right. right. left. left. unfold xone. cbn [rqs rsp]. rewrite Q. split; [exact Rc|]. exists k. split; [|exact I]. unfold wkeys, xdir. cbn [w]. rewrite R. exact Kr. }
      split; [apply O; reflexivity|intros j _; apply O; reflexivity]. }
  destruct (key_in _ k I Pq) as (x & z & Ix & Iz & Kx & Kz & Sx & Vx). destruct (rs x) as [i|] eqn:Rx; [|destruct (Sq x Ix Rx)].
  symmetry in Sx. destruct (srcof_some _ _ _ Sx) as (n & m & -> & Nm & Bm). pose proof (nth_error_In _ _ Nm) as Im.
  assert (Iw : In (Wr (0, n) (bkey m) (bval m)) (w (xdir (hq o)))) by (unfold xdir; cbn [w]; apply in_map_iff; exists (n, m); split; [reflexivity|exact (indexed_of_nth _ _ _ Nm)]).
  exists z, m. split; [exact Iz|]. split; [exact Kz|]. split; [exact Im|]. split; [|split; [exact Bm|]].
  - destruct (okey_dec (bkey m) (Some k)) as [Q|Q]; [exact Q|]. exfalso. apply N. apply (req_viol o W). left. exists x, (Wr (0, n) (bkey m) (bval m)). split; [exact Ix|]. split; [exact Iw|]. split; [exact Rx|]. cbn [wk]. rewrite Kx. congruence.
  - split; [exact (Fw _ Iw)|]. pose proof (Fr x Ix) as Q. rewrite Vx in Q. exact Q.
Qed.
Theorem unread_not_safe o y k : In y (bw (hr o)) -> bkey y = Some k -> (forall x, In x (br (hq o)) -> bkey x <> Some k) -> ~ HSafe o.
Proof. intros Iy Ky N S. destruct (safe_reads o y k S Iy Ky) as (x & _ & Ix & Kx & _). exact (N x Ix Kx). Qed.
