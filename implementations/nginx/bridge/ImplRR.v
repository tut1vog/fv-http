(** * RR: requests and responses on the pool, one request instance at a time

    [ImplPool] has the request direction: which client's bytes become
    which request on which upstream connection.  This file adds the other
    half: the back end's response bytes on each upstream connection,
    nginx reading them, and nginx handing each response to a client.

    - RR01 request instances: the id of a request is its position in the
      forwarding record [p_log]; [rr_instance] gives, for an id, its
      client [i], the index [j] among [i]'s commits, the [j]-th tile of
      [i]'s bytes, and its index among the requests on its connection;
    - RR02 each upstream connection keeps the ids it carries that have
      not had their final response yet ([r_pend]);
    - RR03 the back end writes response bytes ([r_in]); nginx reads them
      with an exchange reader [xr]: interim responses, then a final one
      ([Response.spec_exchange]);
    - RR04 nginx reads with the context of the request it forwarded
      (its method, whether it offered Upgrade);
    - RR05 an exchange ends at its final response: interim ones do not
      take a request ([rr_exchange_shape]); [ImplRRWit.naive_leak] is a
      run in which a reader that takes the first response as the final
      one hands client 0's response to client 1;
    - RR06, RR07 every response nginx reads goes to the oldest request
      still waiting on that connection, and is handed to the client that
      sent it ([rr_queue], [rr_owner], [rr_unique]);
    - RR08 a connection goes back to the pool only once every request on
      it has had its final response, the last one kept the connection
      open, nothing unread is left and the back end has not closed
      ([RRelease]); a request is sent
      only on such a connection, so the bytes read for it all came after
      it was sent ([rr_read]); a connection nginx stopped using is never
      used again ([rr_dead_frozen]);
    - RR09 [ImplRRWit.rr_sat]: two clients, one upstream connection, each
      gets the answer to its own request;
    - RR10 [rr_e2e]: if the back end answers each request it reads with
      responses that conform to RFC 9110 ([Server.server_ok]), every
      response a client gets is, up to [rsp_sim], the back end's answer
      to a request that client's bytes made.  [rr_pool]: every run here
      is a run of [ImplPool], so its theorems hold. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  NgxPolicy InstH1 SpFull Response RSer Server.
From FvHttp Require ChainRun NgxReq ClosePolicy.
From Stdlib Require String.
From FvNgxBridge Require ReqLineStep ImplDecide ImplTarget ImplConn ImplScope ImplTiles HeaderLowcase ImplRaw ImplPool.
Import ListNotations.
Import FvNgxBridge.ImplPool.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

(** ** State *)

(** nginx's reader of one exchange on an upstream connection: whether the
    back end closed, whether the request offered Upgrade, its method, the
    bytes. *)
Definition xreader := bool -> bool -> bytes -> bytes -> res (list response * conn).

(** The response side of an upstream connection: the bytes the back end
    wrote ([r_in]); how far nginx has read ([r_pos]); the ids waiting for
    their final response ([r_pend]); whether nginx stopped using the
    connection ([r_dead]) and the back end closed it ([r_fin]).  The back
    end's side: its answers so far, one per request it read ([r_ans]),
    the interim responses of the answer it is writing ([r_cur]), and
    whether it ever wrote anything else ([r_bad]). *)
Record rup := RU { r_in : bytes; r_pos : nat; r_pend : list nat; r_dead : bool; r_fin : bool;
                   r_ans : list (list response); r_cur : list response; r_bad : bool }.

Definition rfresh : rup := RU [] 0 [] false false [] [] false.

(** A response handed to a client: client, request id, connection, the
    exchange, what it said about the connection, the bytes it took. *)
Record ev := EV { e_cl : nat; e_id : nat; e_u : nat; e_rs : list response; e_c : conn; e_s : nat; e_t : nat }.

(** The pool, the response side of each connection, the responses handed
    to clients in order, and for each id how many response bytes its
    connection had when nginx sent it. *)
Record rrs := RR { r_p : pst; r_u : nat -> rup; r_ev : list ev; r_mk : list nat }.

Definition rinit : rrs := RR pinit (fun _ => rfresh) [] [].

Definition d0 : nat * nat * D.creq := (0, 0, D.CReq [] [] 0 [] []).
Definition rq0 : request := mkRequest [] [] (0, 0) [] [] [].

Definition is_keep (c : conn) : bool := match c with CKeep => true | _ => false end.
Definition ev_on (u : nat) (e : ev) : bool := Nat.eqb (e_u e) u.

(** The ids carried by connection [u], in order. *)
Definition ids_on (l : list (nat * nat * D.creq)) (u : nat) : list nat :=
  filter (fun k => up_is u (nth k l d0)) (seq 0 (length l)).

Definition setp (s : rrs) (p : pst) : rrs := RR p (r_u s) (r_ev s) (r_mk s).
Definition setr (s : rrs) (u : nat) (y : rup) : rrs := RR (r_p s) (fset (r_u s) u y) (r_ev s) (r_mk s).
Definition setpend (y : rup) (l : list nat) : rup :=
  RU (r_in y) (r_pos y) l (r_dead y) (r_fin y) (r_ans y) (r_cur y) (r_bad y).
Definition setdead (y : rup) : rup :=
  RU (r_in y) (r_pos y) (r_pend y) true (r_fin y) (r_ans y) (r_cur y) (r_bad y).

(** The back end's [k]-th request on [u]. *)
Definition got (p : pst) (u k : nat) : request := nth k (I.u_got (u_be (p_up p u))) rq0.

Section Step.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.

  (** The request nginx wrote for id [k]. *)
  Definition fr (p : pst) (k : nat) : request := qw_full (I.fw hostv part (T.fwq (snd (nth k (p_log p) d0)))).

  Inductive RRStep : rrs -> rrs -> Prop :=
  (* the pool's other steps: no new request, no lease changes *)
  | RPool s p' : PStep early hostv mr2 (r_p s) p' -> p_log p' = p_log (r_p s) ->
      (forall u, u < p_nu (r_p s) -> u_lease (p_up p' u) = u_lease (p_up (r_p s) u)) ->
      RRStep s (setp s p')
  (* RR08: a request is sent on a connection with nothing waiting and nothing unread *)
  | RAccept s i u q r c w : u < p_nu (r_p s) ->
      PStep early hostv mr2 (r_p s) (commit (r_p s) i u q r c w) ->
      r_pend (r_u s u) = [] -> r_dead (r_u s u) = false -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
      r_fin (r_u s u) = false ->
      RRStep s (RR (commit (r_p s) i u q r c w) (fset (r_u s) u (setpend (r_u s u) [length (p_log (r_p s))]))
                   (r_ev s) (r_mk s ++ [length (r_in (r_u s u))]))
  (* RR08: back to the pool once every request had its final response *)
  | RRelease s u : u < p_nu (r_p s) ->
      PStep early hostv mr2 (r_p s) (setu (r_p s) u (setl (p_up (r_p s) u) LIdle)) ->
      r_pend (r_u s u) = [] -> r_dead (r_u s u) = false -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
      r_fin (r_u s u) = false ->
      RRStep s (setp s (setu (r_p s) u (setl (p_up (r_p s) u) LIdle)))
  | RUpClose s u : u < p_nu (r_p s) ->
      PStep early hostv mr2 (r_p s) (setu (r_p s) u (setl (p_up (r_p s) u) LGone)) ->
      RRStep s (RR (setu (r_p s) u (setl (p_up (r_p s) u) LGone)) (fset (r_u s) u (setdead (r_u s u))) (r_ev s) (r_mk s))
  (* the back end: an interim response, the final one, other bytes, close *)
  | RAnsI s u r : u < p_nu (r_p s) -> r_fin (r_u s u) = false ->
      length (r_ans (r_u s u)) < length (I.u_got (u_be (p_up (r_p s) u))) ->
      interim (rsp_status r) = true -> one_ok (got (r_p s) u (length (r_ans (r_u s u)))) r = true ->
      RRStep s (setr s u (let y := r_u s u in
                 RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y ++ [r]) (r_bad y)))
  | RAnsF s u r : u < p_nu (r_p s) -> r_fin (r_u s u) = false ->
      length (r_ans (r_u s u)) < length (I.u_got (u_be (p_up (r_p s) u))) ->
      interim (rsp_status r) = false -> server_ok (got (r_p s) u (length (r_ans (r_u s u)))) (r_cur (r_u s u) ++ [r]) = true ->
      RRStep s (setr s u (let y := r_u s u in
                 RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y ++ [r_cur y ++ [r]]) [] (r_bad y)))
  | RJunk s u b : u < p_nu (r_p s) -> r_fin (r_u s u) = false ->
      RRStep s (setr s u (let y := r_u s u in
                 RU (r_in y ++ b) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y) true))
  | RFin s u : u < p_nu (r_p s) ->
      RRStep s (setr s u (let y := r_u s u in
                 RU (r_in y) (r_pos y) (r_pend y) (r_dead y) true (r_ans y) (r_cur y) (r_bad y)))
  (* RR03-RR07: nginx reads an exchange for the oldest waiting id and hands it
     to the client holding the connection *)
  | RRead s u k ks i rs c x' : u < p_nu (r_p s) ->
      r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false -> u_lease (p_up (r_p s) u) = LBusy i ->
      xr (r_fin (r_u s u)) (offers_upgrade (fr (r_p s) k)) (req_method (fr (r_p s) k))
         (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) x' ->
      RRStep s (let y := r_u s u in
                RR (r_p s)
                   (fset (r_u s) u (RU (r_in y) (length (r_in y) - length x') ks (negb (is_keep c)) (r_fin y)
                                       (r_ans y) (r_cur y) (r_bad y)))
                   (r_ev s ++ [EV i k u rs c (r_pos y) (length (r_in y) - length x')])
                   (r_mk s)).

  Inductive RRReach : rrs -> Prop :=
  | RR0 : RRReach rinit
  | RR1 s s' : RRReach s -> RRStep s s' -> RRReach s'.
End Step.

(** ** Lemmas on ids and positions *)

Lemma filter_ev_snoc0 l e u : filter (ev_on u) (l ++ [e]) = filter (ev_on u) l ++ (if Nat.eqb (e_u e) u then [e] else []).
Proof. rewrite filter_app. reflexivity. Qed.

Lemma ids_on_in l u k : In k (ids_on l u) -> k < length l /\ up_is u (nth k l d0) = true.
Proof. unfold ids_on. intros H. apply filter_In in H as [H1 H2]. apply in_seq in H1. split; [lia|exact H2]. Qed.

Lemma ids_on_nodup l u : NoDup (ids_on l u).
Proof. unfold ids_on. apply NoDup_filter, seq_NoDup. Qed.

Lemma ids_on_snoc l e u :
  ids_on (l ++ [e]) u = ids_on l u ++ (if up_is u e then [length l] else []).
Proof.
  unfold ids_on. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S, filter_app. cbn [filter].
  rewrite app_nth2 by lia. rewrite Nat.sub_diag. cbn [nth]. f_equal.
  apply filter_ext_in. intros k Hk. apply in_seq in Hk. rewrite app_nth1 by lia. reflexivity.
Qed.

Lemma ids_on_nil l u : (forall e, In e l -> snd (fst e) <> u) -> ids_on l u = [].
Proof.
  intros H. unfold ids_on. apply filter_none. intros k Hk. apply in_seq in Hk.
  unfold up_is. apply Nat.eqb_neq. apply H. apply nth_In. lia.
Qed.

Lemma nth_snoc {X} (l : list X) e k d : k < length l -> nth k (l ++ [e]) d = nth k l d.
Proof. intros H. apply app_nth1. exact H. Qed.

Lemma nth_last {X} (l : list X) e d : nth (length l) (l ++ [e]) d = e.
Proof. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

(** The responses on a connection take consecutive stretches of its bytes. *)
Fixpoint chain (a : nat) (l : list ev) (p : nat) : Prop :=
  match l with
  | [] => p = a
  | e :: l' => e_s e = a /\ chain (e_t e) l' p
  end.

Lemma chain_snoc a l p e : chain a l p -> e_s e = p -> chain a (l ++ [e]) (e_t e).
Proof. revert a. induction l as [|e0 l IH]; intros a H Hs; cbn in *; [subst; auto|]. destruct H as [H1 H2]. auto. Qed.

(** ** The pool outside its connections *)

Lemma pstep_fresh early hostv mr2 p p' u :
  PStep early hostv mr2 p p' -> p_nu p <= u -> p_up p u = ufresh -> p_up p' u = ufresh.
Proof.
  intros St Hu E.
  destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                 |p i v q r c Hi Hv Cl Ec Em Li Fr|p i v q r c w Hi Hv Cl Ec Em Li Fr|p i Hi Cl Ec|p i Hi
                 |p v i Hv Lb|p v Hv|p v d Hv L1 L2|p v q r c Hv B Ec|p v Hv B Ec|p v Hv];
    cbn [p_up setc setu commit]; auto.
  all: try (rewrite fset_ne by lia; exact E).
  destruct (Nat.eq_dec u (p_nu p)) as [->|Ne]; [rewrite fset_eq; reflexivity|rewrite fset_ne by exact Ne; exact E].
Qed.

Lemma pool_fresh early hostv mr2 p : PReach early hostv mr2 p -> forall u, p_nu p <= u -> p_up p u = ufresh.
Proof.
  induction 1 as [|p p' Rp IH St]; intros u Hu; [reflexivity|].
  pose proof (pstep_nu early hostv mr2 p p' St).
  exact (pstep_fresh early hostv mr2 p p' u St ltac:(lia) (IH u ltac:(lia))).
Qed.

Section Gen.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.

  Abbreviation RStepX := (RRStep early hostv part mr2 xr).
  Abbreviation RReachX := (RRReach early hostv part mr2 xr).

  (** RR10, the pool part: every run here is a run of [ImplPool]. *)
  Theorem rr_pool s : RReachX s -> PReach early hostv mr2 (r_p s).
  Proof.
    induction 1 as [|s s' _ IH St]; [apply PRInit|].
    destruct St; cbn [r_p setp setr]; try exact IH; eapply PRStep; eauto.
  Qed.

  Record GI (s : rrs) : Prop := {
    g_fresh : forall u, p_nu (r_p s) <= u -> r_u s u = rfresh;
    g_mk : length (r_mk s) = length (p_log (r_p s));
    g_queue : forall u, u < p_nu (r_p s) ->
      ids_on (p_log (r_p s)) u = map e_id (filter (ev_on u) (r_ev s)) ++ r_pend (r_u s u);
    g_ev : forall e, In e (r_ev s) ->
      e_u e < p_nu (r_p s) /\ e_id e < length (p_log (r_p s)) /\ fst (nth (e_id e) (p_log (r_p s)) d0) = (e_cl e, e_u e);
    g_pend : forall u, u < p_nu (r_p s) -> r_pend (r_u s u) = [] \/
      exists k, r_pend (r_u s u) = [k] /\
        (r_dead (r_u s u) = true \/ exists i, u_lease (p_up (r_p s) u) = LBusy i /\ fst (fst (nth k (p_log (r_p s)) d0)) = i);
    g_lease : forall u, u < p_nu (r_p s) ->
      (u_lease (p_up (r_p s) u) = LIdle -> r_pend (r_u s u) = []) /\
      (u_lease (p_up (r_p s) u) = LGone -> r_dead (r_u s u) = true);
    g_mark : (forall e, In e (r_ev s) -> e_s e = nth (e_id e) (r_mk s) 0) /\
      (forall u k, u < p_nu (r_p s) -> In k (r_pend (r_u s u)) -> nth k (r_mk s) 0 = r_pos (r_u s u));
    g_chain : forall u, u < p_nu (r_p s) -> chain 0 (filter (ev_on u) (r_ev s)) (r_pos (r_u s u));
    g_read : forall e, In e (r_ev s) -> exists pre more eof x',
      r_in (r_u s (e_u e)) = pre ++ more /\
      xr eof (offers_upgrade (fr hostv part (r_p s) (e_id e))) (req_method (fr hostv part (r_p s) (e_id e)))
         (skipn (e_s e) pre) = Ok (e_rs e, e_c e) x' /\
      e_t e = length pre - length x';
    g_nodup : NoDup (map e_id (r_ev s))
  }.

  Lemma fr_log p p' k : p_log p' = p_log p -> fr hostv part p' k = fr hostv part p k.
  Proof. intros E. unfold fr. rewrite E. reflexivity. Qed.

  Lemma fr_snoc p e k : forall p', p_log p' = p_log p ++ [e] -> k < length (p_log p) ->
    fr hostv part p' k = fr hostv part p k.
  Proof. intros p' E H. unfold fr. rewrite E, nth_snoc by exact H. reflexivity. Qed.

  Lemma gi_init : GI rinit.
  Proof.
    constructor; cbn [rinit r_p r_u r_ev r_mk pinit p_nu p_log].
    - intros; reflexivity.
    - reflexivity.
    - intros; lia.
    - intros e [].
    - intros; lia.
    - intros; lia.
    - split; [intros e []|intros; lia].
    - intros; lia.
    - intros e [].
    - constructor.
  Qed.

  Ltac fsplit v u := destruct (Nat.eq_dec v u) as [->|?Ne]; [rewrite ?fset_eq in *|rewrite ?fset_ne in * by assumption].

  Lemma in_filter_ev e l u : In e l -> e_u e = u -> In e (filter (ev_on u) l).
  Proof. intros H E. apply filter_In. split; [exact H|unfold ev_on; apply Nat.eqb_eq; exact E]. Qed.

  Lemma filter_ev_snoc l e u : filter (ev_on u) (l ++ [e]) = filter (ev_on u) l ++ (if Nat.eqb (e_u e) u then [e] else []).
  Proof. rewrite filter_app. reflexivity. Qed.

  Lemma filter_ev_nil l u : (forall e, In e l -> e_u e <> u) -> filter (ev_on u) l = [].
  Proof. intros H. apply filter_none. intros e He. unfold ev_on. apply Nat.eqb_neq. exact (H e He). Qed.

  (** The back end's steps: more bytes, nothing nginx-side changes. *)
  Lemma gi_setr s u y : GI s -> u < p_nu (r_p s) ->
    r_pos y = r_pos (r_u s u) -> r_pend y = r_pend (r_u s u) -> r_dead y = r_dead (r_u s u) ->
    (exists b, r_in y = r_in (r_u s u) ++ b) -> GI (setr s u y).
  Proof.
    intros [G1 G2 G3 G4 G5 G6 [G7a G7b] G8 G9 G10] Hu Po Pe De [b Ei].
    unfold setr. constructor; cbn [r_p r_u r_ev r_mk]; try assumption.
    - intros v Hv. rewrite fset_ne by lia. apply G1. exact Hv.
    - intros v Hv. fsplit v u; [rewrite Pe; exact (G3 u Hv)|exact (G3 v Hv)].
    - intros v Hv. fsplit v u; [rewrite Pe, De; exact (G5 u Hv)|exact (G5 v Hv)].
    - intros v Hv. fsplit v u; [rewrite Pe, De; exact (G6 u Hv)|exact (G6 v Hv)].
    - split; [exact G7a|]. intros v k Hv Hk. fsplit v u; [rewrite Pe in Hk; rewrite Po; exact (G7b u k Hv Hk)|exact (G7b v k Hv Hk)].
    - intros v Hv. fsplit v u; [rewrite Po; exact (G8 u Hv)|exact (G8 v Hv)].
    - intros e He. destruct (G9 e He) as (pre & more & eof & x0 & E1 & E2 & E3). exists pre.
      destruct (Nat.eq_dec (e_u e) u) as [Ee|Ne].
      + rewrite Ee in *. rewrite fset_eq, Ei, E1, <- app_assoc. exists (more ++ b), eof, x0. auto.
      + rewrite fset_ne by exact Ne. exists more, eof, x0. auto.
  Qed.

  Theorem gi_reach s : RReachX s -> GI s.
  Proof.
    induction 1 as [|s s' Rs IH St]; [exact gi_init|].
    pose proof (rr_pool s Rs) as Rp.
    pose proof (pi_reach early hostv mr2 _ Rp) as (_ & PL & _).
    pose proof IH as GIs. destruct IH as [G1 G2 G3 G4 G5 G6 [G7a G7b] G8 G9 G10].
    destruct St as [s p' St Lg Ll|s i u q r c w Hu St Pe De Po Fo|s u Hu St Pe De Po Fo|s u Hu St
                   |s u r Hu Fi La Ir Ok|s u r Hu Fi La Ir Ok|s u b Hu Fi|s u Hu|s u k ks i rs c x' Hu Pe De Li X].
    - (* the pool's other steps *)
      pose proof (pstep_nu early hostv mr2 _ _ St) as Nu.
      assert (Fr : forall v, p_nu (r_p s) <= v -> p_up p' v = ufresh)
        by (intros v Hv; exact (pstep_fresh early hostv mr2 _ _ v St Hv (pool_fresh early hostv mr2 _ Rp v Hv))).
      constructor; cbn [setp r_p r_u r_ev r_mk]; rewrite ?Lg.
      + intros v Hv. apply G1. lia.
      + exact G2.
      + intros v Hv. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl]; [exact (G3 v Hl)|].
        rewrite (G1 v Hl), filter_ev_nil, ids_on_nil; [reflexivity| |].
        * intros e He E. destruct (PL e He). lia.
        * intros e He E. destruct (G4 e He). lia.
      + intros e He. destruct (G4 e He) as (A & B & C). split; [lia|auto].
      + intros v Hv. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl]; [rewrite (Ll v Hl); exact (G5 v Hl)|].
        left. rewrite (G1 v Hl). reflexivity.
      + intros v Hv. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl]; [rewrite (Ll v Hl); exact (G6 v Hl)|].
        rewrite (Fr v Hl), (G1 v Hl). cbn. split; [reflexivity|discriminate].
      + split; [exact G7a|]. intros v k Hv Hk. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl]; [exact (G7b v k Hl Hk)|].
        rewrite (G1 v Hl) in Hk. destruct Hk.
      + intros v Hv. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl]; [exact (G8 v Hl)|].
        rewrite (G1 v Hl), filter_ev_nil; [reflexivity|]. intros e He E. destruct (G4 e He). lia.
      + intros e He. rewrite (fr_log _ _ (e_id e) Lg). exact (G9 e He).
      + exact G10.
    - (* a request sent *)
      set (l := p_log (r_p s)) in *.
      assert (El : p_log (commit (r_p s) i u q r c w) = l ++ [(i, u, q)]) by reflexivity.
      assert (Eu : forall v, v <> u -> p_up (commit (r_p s) i u q r c w) v = p_up (r_p s) v)
        by (intros v Ne; cbn [commit p_up]; rewrite fset_ne by exact Ne; reflexivity).
      constructor; cbn [r_p r_u r_ev r_mk]; rewrite ?El; cbn [commit p_nu].
      + intros v Hv. rewrite fset_ne by lia. apply G1. exact Hv.
      + rewrite !length_app, G2. reflexivity.
      + intros v Hv. rewrite ids_on_snoc, (G3 v Hv). unfold up_is. cbn [fst snd].
        fsplit v u.
        * rewrite Nat.eqb_refl, Pe. cbn [setpend r_pend]. rewrite app_nil_r. reflexivity.
        * replace (u =? v) with false by (symmetry; apply Nat.eqb_neq; congruence). rewrite app_nil_r. reflexivity.
      + intros e He. destruct (G4 e He) as (A & B & C). rewrite length_app. cbn [length].
        rewrite nth_snoc by exact B. split; [exact A|]. split; [lia|exact C].
      + intros v Hv. fsplit v u.
        * right. exists (length l). split; [reflexivity|right]. exists i. cbn [commit p_up]. rewrite fset_eq.
          split; [reflexivity|]. rewrite nth_last. reflexivity.
        * rewrite (Eu v Ne). destruct (G5 v Hv) as [E|(k & Ek & [D|(i0 & L0 & O0)])]; [left; exact E|right|right].
          -- exists k. split; [exact Ek|left; exact D].
          -- exists k. split; [exact Ek|right]. exists i0. split; [exact L0|].
             assert (Hk : In k (ids_on l v)) by (rewrite (G3 v Hv), Ek; apply in_or_app; right; left; reflexivity).
             destruct (ids_on_in _ _ _ Hk) as [Kl _]. rewrite nth_snoc by exact Kl. exact O0.
      + intros v Hv. fsplit v u.
        * cbn [commit p_up]. rewrite fset_eq. cbn [u_lease]. split; discriminate.
        * rewrite (Eu v Ne). exact (G6 v Hv).
      + split.
        * intros e He. rewrite (G7a e He). destruct (G4 e He) as (_ & B & _). rewrite nth_snoc by lia. reflexivity.
        * intros v k Hv Hk. fsplit v u.
          -- cbn [setpend r_pend r_pos] in Hk |- *. destruct Hk as [<-|[]]. rewrite <- G2, nth_last. symmetry. exact Po.
          -- assert (Hk' : In k (ids_on l v)) by (rewrite (G3 v Hv); apply in_or_app; right; exact Hk).
             destruct (ids_on_in _ _ _ Hk') as [Kl _]. rewrite nth_snoc by lia. exact (G7b v k Hv Hk).
      + intros v Hv. fsplit v u; [exact (G8 u Hv)|exact (G8 v Hv)].
      + intros e He. destruct (G4 e He) as (A & B & _).
        rewrite (fr_snoc (r_p s) (i, u, q) (e_id e) _ El B).
        destruct (G9 e He) as (pre & more & eof & x0 & E1 & E2 & E3).
        exists pre, more, eof, x0. split; [|split; assumption].
        destruct (Nat.eq_dec (e_u e) u) as [Ee|Ne]; [rewrite Ee in *; rewrite fset_eq; exact E1|rewrite fset_ne by exact Ne; exact E1].
      + exact G10.
    - (* release *)
      assert (Eu : forall v, v <> u -> p_up (setu (r_p s) u (setl (p_up (r_p s) u) LIdle)) v = p_up (r_p s) v)
        by (intros v Ne; cbn [setu p_up]; rewrite fset_ne by exact Ne; reflexivity).
      constructor; cbn [setp r_p r_u r_ev r_mk setu p_nu p_log]; try assumption.
      + intros v Hv. fsplit v u; [left; exact Pe|rewrite (Eu v Ne); exact (G5 v Hv)].
      + intros v Hv. fsplit v u; [cbn [setu p_up]; rewrite fset_eq; cbn; split; [auto|discriminate]|].
        rewrite (Eu v Ne). exact (G6 v Hv).
      + split; assumption.
    - (* close *)
      assert (Eu : forall v, v <> u -> p_up (setu (r_p s) u (setl (p_up (r_p s) u) LGone)) v = p_up (r_p s) v)
        by (intros v Ne; cbn [setu p_up]; rewrite fset_ne by exact Ne; reflexivity).
      constructor; cbn [r_p r_u r_ev r_mk setu p_nu p_log]; try assumption.
      + intros v Hv. rewrite fset_ne by lia. apply G1. exact Hv.
      + intros v Hv. fsplit v u; [cbn [setdead r_pend]; exact (G3 u Hv)|exact (G3 v Hv)].
      + intros v Hv. fsplit v u.
        * cbn [setdead r_pend r_dead]. destruct (G5 u Hv) as [E|(k & Ek & _)]; [left; exact E|right].
          exists k. split; [exact Ek|left; reflexivity].
        * rewrite (Eu v Ne). exact (G5 v Hv).
      + intros v Hv. fsplit v u.
        * cbn [setu p_up]. rewrite fset_eq. cbn [setdead r_dead r_pend u_lease setl]. split; [discriminate|reflexivity].
        * rewrite (Eu v Ne). exact (G6 v Hv).
      + split; [exact G7a|]. intros v k Hv Hk. fsplit v u; [exact (G7b u k Hv Hk)|exact (G7b v k Hv Hk)].
      + intros v Hv. fsplit v u; [exact (G8 u Hv)|exact (G8 v Hv)].
      + intros e He.
        destruct (G9 e He) as (pre & more & eof & x0 & E1 & E2 & E3). exists pre, more, eof, x0.
        split; [|split; assumption].
        destruct (Nat.eq_dec (e_u e) u) as [Ee|Ne]; [rewrite Ee in *; rewrite fset_eq; exact E1|rewrite fset_ne by exact Ne; exact E1].
    - apply gi_setr; [exact GIs|exact Hu|reflexivity|reflexivity|reflexivity|eexists; reflexivity].
    - apply gi_setr; [exact GIs|exact Hu|reflexivity|reflexivity|reflexivity|eexists; reflexivity].
    - apply gi_setr; [exact GIs|exact Hu|reflexivity|reflexivity|reflexivity|eexists; reflexivity].
    - apply gi_setr; [exact GIs|exact Hu|reflexivity|reflexivity|reflexivity|exists []; cbn; rewrite app_nil_r; reflexivity].
    - (* nginx reads an exchange *)
      assert (Hk : In k (ids_on (p_log (r_p s)) u)) by (rewrite (G3 u Hu), Pe; apply in_or_app; right; left; reflexivity).
      destruct (ids_on_in _ _ _ Hk) as [Kl Ku].
      destruct (G5 u Hu) as [E|(k0 & Ek & [D|(i0 & L0 & O0)])]; [congruence|congruence|].
      rewrite Pe in Ek. injection Ek as <- ->. rewrite Li in L0. injection L0 as <-.
      assert (Ef : fst (nth k (p_log (r_p s)) d0) = (i, u)).
      { unfold up_is in Ku. apply Nat.eqb_eq in Ku. destruct (nth k (p_log (r_p s)) d0) as [[a b] q0]. cbn in *. congruence. }
      set (e := EV i k u rs c (r_pos (r_u s u)) (length (r_in (r_u s u)) - length x')).
      constructor; cbn [r_p r_u r_ev r_mk].
      + intros v Hv. rewrite fset_ne by lia. apply G1. exact Hv.
      + exact G2.
      + intros v Hv. rewrite filter_ev_snoc. cbn [e_u e]. fsplit v u.
        * rewrite Nat.eqb_refl, (G3 u Hv), Pe, map_app. cbn. rewrite <- app_assoc. reflexivity.
        * replace (u =? v) with false by (symmetry; apply Nat.eqb_neq; congruence). rewrite app_nil_r. exact (G3 v Hv).
      + intros e0 He0. apply in_app_or in He0 as [He0|[<-|[]]]; [exact (G4 e0 He0)|]. cbn. auto.
      + intros v Hv. fsplit v u; [left; reflexivity|exact (G5 v Hv)].
      + intros v Hv. fsplit v u; [split; [auto|intros L; rewrite Li in L; discriminate]|exact (G6 v Hv)].
      + split.
        * intros e0 He0. apply in_app_or in He0 as [He0|[<-|[]]]; [exact (G7a e0 He0)|]. cbn.
          symmetry. apply (G7b u k Hu). rewrite Pe. left. reflexivity.
        * intros v k0 Hv Hk0. fsplit v u; [destruct Hk0|exact (G7b v k0 Hv Hk0)].
      + intros v Hv. rewrite filter_ev_snoc. cbn [e_u e]. fsplit v u.
        * rewrite Nat.eqb_refl. cbn [r_pos]. exact (chain_snoc 0 _ _ e (G8 u Hv) eq_refl).
        * replace (u =? v) with false by (symmetry; apply Nat.eqb_neq; congruence). rewrite app_nil_r. exact (G8 v Hv).
      + intros e0 He0. apply in_app_or in He0 as [He0|[<-|[]]].
        * destruct (G9 e0 He0) as (pre & more & eof & x0 & E1 & E2 & E3). exists pre, more, eof, x0.
          split; [|split; assumption].
          destruct (Nat.eq_dec (e_u e0) u) as [Ee|Ne]; [rewrite Ee in *; rewrite fset_eq; exact E1|rewrite fset_ne by exact Ne; exact E1].
        * cbn [e_u e e_id e_s e_rs e_c e_t]. rewrite fset_eq. exists (r_in (r_u s u)), [], (r_fin (r_u s u)), x'. cbn [r_in].
          rewrite app_nil_r. auto.
      + rewrite map_app. cbn [map e e_id]. apply NoDup_app; [exact G10|constructor; [intros []|constructor]|].
        intros a Ha [Eka|[]]. subst a. apply in_map_iff in Ha as (e0 & Ea & He0).
        destruct (G4 e0 He0) as (_ & _ & Ef0). rewrite Ea, Ef in Ef0. injection Ef0 as _ Eu0.
        assert (Hin : In k (map e_id (filter (ev_on u) (r_ev s)))).
        { apply in_map_iff. exists e0. split; [exact Ea|]. apply in_filter_ev; [exact He0|symmetry; exact Eu0]. }
        pose proof (ids_on_nodup (p_log (r_p s)) u) as Nd2.
        rewrite (G3 u Hu), Pe in Nd2. apply NoDup_remove_2 in Nd2. apply Nd2. apply in_or_app. left. exact Hin.
  Qed.

  (** RR02, RR08: the ids on a connection are those already answered, in
      order, then those waiting (at most one); an idle connection has
      none waiting; a closed one is never read again. *)
  Theorem rr_queue s u : RReachX s -> u < p_nu (r_p s) ->
    ids_on (p_log (r_p s)) u = map e_id (filter (ev_on u) (r_ev s)) ++ r_pend (r_u s u) /\
    length (r_pend (r_u s u)) <= 1 /\
    (u_lease (p_up (r_p s) u) = LIdle -> r_pend (r_u s u) = []) /\
    (u_lease (p_up (r_p s) u) = LGone -> r_dead (r_u s u) = true).
  Proof.
    intros Rs Hu. destruct (gi_reach s Rs) as [_ _ G3 _ G5 G6 _ _ _ _].
    split; [exact (G3 u Hu)|]. split; [|exact (G6 u Hu)].
    destruct (G5 u Hu) as [->|(k & -> & _)]; cbn; lia.
  Qed.

  (** RR06, RR07: every response nginx hands out is for a request that was
      sent on the connection it was read from, and goes to the client
      that sent that request; no request gets two. *)
  Theorem rr_owner s e : RReachX s -> In e (r_ev s) ->
    e_cl e < p_nc (r_p s) /\ e_u e < p_nu (r_p s) /\
    exists q, nth_error (p_log (r_p s)) (e_id e) = Some (e_cl e, e_u e, q).
  Proof.
    intros Rs He. destruct (gi_reach s Rs) as [_ _ _ G4 _ _ _ _ _ _].
    destruct (G4 e He) as (A & B & C).
    pose proof (pi_reach early hostv mr2 _ (rr_pool s Rs)) as (_ & PL & _).
    destruct (nth_error (p_log (r_p s)) (e_id e)) as [x|] eqn:E; [|apply nth_error_None in E; lia].
    rewrite (nth_error_nth _ _ d0 E) in C. destruct x as [[a b] q]. cbn in C. injection C as -> ->.
    destruct (PL _ (nth_error_In _ _ E)) as [Ha _]. cbn in Ha. split; [exact Ha|]. split; [exact A|]. exists q. reflexivity.
  Qed.

  Theorem rr_unique s : RReachX s -> NoDup (map e_id (r_ev s)).
  Proof. intros Rs. exact (g_nodup _ (gi_reach s Rs)). Qed.

  (** RR03, RR04, RR08: each response was read, with the context of the
      request nginx wrote for that id, from a stretch of its connection's
      bytes that starts where the previous response on that connection
      ended, and at the byte count the connection had when the request
      was sent: no byte that arrived before the request counts toward its
      response. *)
  Theorem rr_read s e : RReachX s -> In e (r_ev s) ->
    e_s e = nth (e_id e) (r_mk s) 0 /\
    exists pre more eof x',
      r_in (r_u s (e_u e)) = pre ++ more /\
      xr eof (offers_upgrade (fr hostv part (r_p s) (e_id e))) (req_method (fr hostv part (r_p s) (e_id e)))
         (skipn (e_s e) pre) = Ok (e_rs e, e_c e) x' /\
      e_t e = length pre - length x'.
  Proof. intros Rs He. destruct (gi_reach s Rs) as [_ _ _ _ _ _ [G7 _] _ G9 _]. split; [exact (G7 e He)|exact (G9 e He)]. Qed.

  Theorem rr_chain s u : RReachX s -> u < p_nu (r_p s) -> chain 0 (filter (ev_on u) (r_ev s)) (r_pos (r_u s u)).
  Proof. intros Rs Hu. exact (g_chain _ (gi_reach s Rs) u Hu). Qed.
End Gen.

(** RR08: a connection nginx stopped using stays so: no request is sent
    on it and no response is read from it any more. *)
Lemma rrstep_dead early hostv part mr2 xr s s' u : RRStep early hostv part mr2 xr s s' -> r_dead (r_u s u) = true ->
  r_dead (r_u s' u) = true /\ filter (ev_on u) (r_ev s') = filter (ev_on u) (r_ev s) /\
  ids_on (p_log (r_p s')) u = ids_on (p_log (r_p s)) u.
Proof.
  intros St Dd.
  destruct St as [s p' St Lg Ll|s i v q r c w Hv St Pe De Po Fo|s v Hv St Pe De Po Fo|s v Hv St
                 |s v r Hv Fi La Ir Ok|s v r Hv Fi La Ir Ok|s v b Hv Fi|s v Hv|s v k ks i rs c x' Hv Pe De Li X];
    cbn [setp setr r_p r_u r_ev r_mk setu p_log commit].
  - rewrite Lg. auto.
  - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|]. rewrite fset_ne by exact Ne.
    rewrite ids_on_snoc. unfold up_is. cbn [fst snd]. replace (v =? u) with false by (symmetry; apply Nat.eqb_neq; congruence).
    rewrite app_nil_r. auto.
  - auto.
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|]. rewrite fset_ne by exact Ne.
    rewrite filter_ev_snoc0. cbn [e_u]. replace (v =? u) with false by (symmetry; apply Nat.eqb_neq; congruence).
    rewrite app_nil_r. auto.
Qed.

Inductive RRStar early hostv part mr2 xr : rrs -> rrs -> Prop :=
| RS0 s : RRStar early hostv part mr2 xr s s
| RS1 s s1 s2 : RRStep early hostv part mr2 xr s s1 -> RRStar early hostv part mr2 xr s1 s2 ->
    RRStar early hostv part mr2 xr s s2.

Theorem rr_dead_frozen early hostv part mr2 xr s s' u : RRStar early hostv part mr2 xr s s' -> r_dead (r_u s u) = true ->
  r_dead (r_u s' u) = true /\ filter (ev_on u) (r_ev s') = filter (ev_on u) (r_ev s) /\
  ids_on (p_log (r_p s')) u = ids_on (p_log (r_p s)) u.
Proof.
  induction 1 as [s|s s1 s2 St _ IH]; intros Dd; [auto|].
  destruct (rrstep_dead _ _ _ _ _ s s1 u St Dd) as (D1 & E1 & I1).
  destruct (IH D1) as (D2 & E2 & I2). rewrite E2, E1, I2, I1. auto.
Qed.

(** ** RR05: an exchange ends at its final response *)

Lemma exchange_shape rp eof up m x rs x' c : Exchange rp eof up m x rs x' c ->
  exists pre fin, rs = pre ++ [fin] /\ Forall (fun r => interim_up up (rsp_status r) = true) pre /\
    interim_up up (rsp_status fin) = false.
Proof.
  induction 1 as [x r x' c _ I|x r x1 c1 rs x' c _ I _ (pre & fin & -> & F & I2)].
  - exists [], r. auto.
  - exists (r :: pre), fin. split; [reflexivity|]. split; [constructor; assumption|exact I2].
Qed.

Theorem rr_exchange_shape early hostv part mr2 rp s e :
  RRReach early hostv part mr2 (spec_exchange rp) s -> In e (r_ev s) ->
  let up := offers_upgrade (fr hostv part (r_p s) (e_id e)) in
  exists pre fin, e_rs e = pre ++ [fin] /\ Forall (fun r => interim_up up (rsp_status r) = true) pre /\
    interim_up up (rsp_status fin) = false.
Proof.
  intros Rs He up. destruct (rr_read early hostv part mr2 _ s e Rs He) as (_ & pre & more & eof & x' & _ & E & _).
  exact (exchange_shape _ _ _ _ _ _ _ _ (exchange_exec_sound _ _ _ _ _ _ _ _ _ E)).
Qed.

(** ** RR01: request instances *)

Lemma skipn_nth_cons {X} k (l : list X) d : k < length l -> skipn k l = nth k l d :: skipn (S k) l.
Proof. revert l. induction k as [|k IH]; intros [|x l] H; cbn in *; try lia; [reflexivity|apply IH; lia]. Qed.

Lemma filter_nth_pos {X} (f : X -> bool) l k d : k < length l -> f (nth k l d) = true ->
  nth_error (filter f l) (length (filter f (firstn k l))) = Some (nth k l d).
Proof.
  intros Hk Hf. rewrite <- (firstn_skipn k l) at 1. rewrite filter_app, nth_error_app2 by lia.
  rewrite Nat.sub_diag. rewrite (skipn_nth_cons k l d Hk). cbn. rewrite Hf. reflexivity.
Qed.

Lemma tiles_nth early w a qs p j q : ImplTiles.Tiles early w a qs p -> nth_error qs j = Some q ->
  exists b b', ImplTiles.Tiles early w a (firstn j qs) b /\ ImplTiles.Tile early w b q b' /\
    ImplTiles.Tiles early w b' (skipn (S j) qs) p.
Proof.
  revert a j. induction qs as [|q0 qs IH]; intros a j Ht Hj; [destruct j; discriminate|].
  destruct Ht as (a1 & T1 & Ht). destruct j as [|j]; cbn in Hj.
  - injection Hj as <-. exists a, a1. cbn. auto.
  - destruct (IH a1 j Ht Hj) as (b & b' & H1 & H2 & H3). exists b, b'. cbn. split; [exists a1; split; assumption|auto].
Qed.

Theorem rr_instance early hostv mr2 p k i u q : PReach early hostv mr2 p ->
  nth_error (p_log p) k = Some (i, u, q) ->
  i < p_nc p /\ u < p_nu p /\
  (let j := length (filter (owner_is i) (firstn k (p_log p))) in
   nth_error (c_reqs (p_cl p i)) j = Some q /\
   exists b b', ImplTiles.Tiles early (cwire (p_cl p i)) 0 (firstn j (c_reqs (p_cl p i))) b /\
     ImplTiles.Tile early (cwire (p_cl p i)) b q b' /\
     ImplTiles.Tiles early (cwire (p_cl p i)) b' (skipn (S j) (c_reqs (p_cl p i))) (c_pos (p_cl p i))) /\
  nth_error (filter (up_is u) (p_log p)) (length (filter (up_is u) (firstn k (p_log p)))) = Some (i, u, q).
Proof.
  intros Rp E.
  destruct (pool_log early hostv mr2 p Rp) as (L1 & L2 & _).
  destruct (L1 _ (nth_error_In _ _ E)) as [Hi Hu]. cbn in Hi, Hu.
  assert (Hk : k < length (p_log p)) by (apply nth_error_Some; congruence).
  pose proof (nth_error_nth _ _ d0 E) as En.
  split; [exact Hi|]. split; [exact Hu|]. split.
  - cbv zeta.
    assert (Hq : nth_error (c_reqs (p_cl p i)) (length (filter (owner_is i) (firstn k (p_log p)))) = Some q).
    { rewrite <- (L2 i Hi), nth_error_map, (filter_nth_pos _ _ _ d0 Hk); [rewrite En; reflexivity|].
      rewrite En. unfold owner_is. apply Nat.eqb_refl. }
    split; [exact Hq|].
    exact (tiles_nth early _ _ _ _ _ _ (pool_tiles early hostv mr2 p i Rp Hi) Hq).
  - rewrite (filter_nth_pos _ _ _ d0 Hk); [rewrite En; reflexivity|]. rewrite En. unfold up_is. apply Nat.eqb_refl.
Qed.

(** ** RR10: answers that conform to RFC 9110 reach the client that asked *)

Definition W (ans : list (list response)) : bytes := concat (map (fun rs => concat (map rser rs)) ans).

Lemma W_app a b : W (a ++ b) = W a ++ W b.
Proof. unfold W. rewrite map_app, concat_app. reflexivity. Qed.

Lemma W_cons a ans : W (a :: ans) = concat (map rser a) ++ W ans.
Proof. reflexivity. Qed.

Lemma W_split ans D : W ans = W (firstn D ans) ++ W (skipn D ans).
Proof. rewrite <- W_app, firstn_skipn. reflexivity. Qed.

Lemma ugot_mono early hostv mr2 p p' u : PStep early hostv mr2 p p' -> u < p_nu p ->
  exists l, I.u_got (u_be (p_up p' u)) = I.u_got (u_be (p_up p u)) ++ l.
Proof.
  intros St Hu.
  destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                 |p i v q r c Hi Hv Cl Ec Em Li Fr|p i v q r c w Hi Hv Cl Ec Em Li Fr|p i Hi Cl Ec|p i Hi
                 |p v i Hv Lb|p v Hv|p v d Hv L1 L2|p v q r c Hv B Ec|p v Hv B Ec|p v Hv];
    cbn [p_up setc setu commit]; try (exists []; rewrite app_nil_r; reflexivity).
  all: try (rewrite fset_ne by lia; exists []; rewrite app_nil_r; reflexivity).
  all: destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exists []; rewrite app_nil_r; reflexivity].
  all: cbn [u_be setbe setl I.u_got]; try (exists []; rewrite app_nil_r; reflexivity).
  exists [q]. reflexivity.
Qed.

Lemma offers_upgrade_sim a b : req_sim a b -> offers_upgrade a = offers_upgrade b.
Proof.
  intros (_ & _ & _ & Hf & _). unfold offers_upgrade, elems_lower. f_equal.
  match goal with |- context [field_values ?nm (req_fields a)] => set (N := nm) end.
  pose proof (field_values_sim N _ _ Hf) as V.
  assert (L : length (list_elems (field_values N (req_fields a))) =
              length (list_elems (field_values N (req_fields b)))).
  { rewrite <- (length_map sq (list_elems (field_values N (req_fields a)))),
            <- (length_map sq (list_elems (field_values N (req_fields b)))), <- !list_elems_sq, V.
    reflexivity. }
  destruct (list_elems (field_values N (req_fields a))), (list_elems (field_values N (req_fields b)));
    cbn in L |- *; try reflexivity; discriminate.
Qed.

(** Nothing can be read as an exchange from no bytes, or from interim
    responses alone. *)
Lemma no_exchange_interims rp eof up m cur rs x' c :
  Forall (fun r => interim (rsp_status r) = true /\ rser_ok m r = true) cur ->
  ~ Exchange rp eof up m (concat (map rser cur)) rs x' c.
Proof.
  revert rs. induction cur as [|r cur IH]; intros rs F X.
  - cbn in X. inversion X as [x r x0 c0 R _|x r x1 c1 rs0 x0 c0 R _ _]; subst; pose proof (Resp_length _ _ _ _ _ _ _ R); cbn in *; lia.
  - inversion F as [|? ? [I Ok] F']; subst. cbn [map concat] in X.
    pose proof (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _
                  (rser_roundtrip m r eof (concat (map rser cur)) Ok)) as HR.
    assert (Iu : interim_up up (rsp_status r) = true) by (unfold interim_up; rewrite I; reflexivity).
    inversion X as [x r0 x0 c0 R0 I0|x r0 x1 c1 rs0 x0 c0 R0 I0 X0]; subst.
    + destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ HR R0) as [(_ & Hs & _) _]. congruence.
    + destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ HR R0) as [_ <-]. exact (IH _ F' X0).
Qed.

Lemma ids_on_map l u : map (fun k => nth k l d0) (ids_on l u) = filter (up_is u) l.
Proof.
  induction l as [|e l IH] using rev_ind; [reflexivity|].
  rewrite ids_on_snoc, map_app, filter_app. cbn [filter].
  f_equal.
  - rewrite <- IH. apply map_ext_in. intros k Hk. destruct (ids_on_in _ _ _ Hk) as [Kl _]. apply nth_snoc. exact Kl.
  - destruct (up_is u e); cbn; [rewrite nth_last|]; reflexivity.
Qed.

Lemma skipn_len_app {X} (a b : list X) : skipn (length a) (a ++ b) = b.
Proof. induction a; cbn; auto. Qed.

Lemma firstn_S_snoc {X} (l : list X) D x : nth_error l D = Some x -> firstn (S D) l = firstn D l ++ [x].
Proof. revert l. induction D as [|D IH]; intros [|y l] H; cbn in *; try discriminate; [injection H as ->; reflexivity|]. f_equal. exact (IH l H). Qed.

Lemma skipn_cons_nth {X} (l : list X) D x : nth_error l D = Some x -> skipn D l = x :: skipn (S D) l.
Proof. revert l. induction D as [|D IH]; intros [|y l] H; cbn in *; try discriminate; [injection H as ->; reflexivity|]. exact (IH l H). Qed.

(** The back end's side of one connection, when it never wrote anything
    but answers: its bytes are its answers so far and the interim
    responses of the next; nginx has read the first [|evs|] answers, and
    read each of them as what the back end wrote; each answer conforms to
    the request the back end read. *)
Definition CIy (y : rup) (evs : list ev) (g : list request) : Prop :=
  r_bad y = false ->
  r_in y = W (r_ans y) ++ concat (map rser (r_cur y)) /\
  length evs <= length (r_ans y) /\ r_pos y = length (W (firstn (length evs) (r_ans y))) /\
  Forall2 (fun a e => Forall2 rsp_sim a (e_rs e)) (firstn (length evs) (r_ans y)) evs /\
  length (r_ans y) <= length g /\
  (forall j a rs, nth_error g j = Some a -> nth_error (r_ans y) j = Some rs -> server_ok a rs = true) /\
  (r_cur y <> [] -> length (r_ans y) < length g) /\
  Forall (fun r => interim (rsp_status r) = true /\ one_ok (nth (length (r_ans y)) g rq0) r = true) (r_cur y).

Lemma ciy_fresh g : CIy rfresh [] g.
Proof. intros _. cbn. repeat split; try lia; try constructor; intros; try discriminate; try congruence. destruct j; discriminate. Qed.

Lemma ciy_ext y evs g l : CIy y evs g -> CIy y evs (g ++ l).
Proof.
  intros C Hb. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  repeat split; auto.
  - rewrite length_app. lia.
  - intros j a rs Ha Hr. assert (j < length (r_ans y)) by (apply nth_error_Some; congruence).
    rewrite nth_error_app1 in Ha by lia. exact (S1 j a rs Ha Hr).
  - intros Hn. specialize (C1 Hn). rewrite length_app. lia.
  - destruct (r_cur y) eqn:Ec; [constructor|]. assert (Lt : length (r_ans y) < length g) by (apply C1; discriminate).
    rewrite app_nth1 by exact Lt. exact F2.
Qed.

Lemma ciy_ansi y evs g r :
  CIy y evs g -> length (r_ans y) < length g -> interim (rsp_status r) = true ->
  one_ok (nth (length (r_ans y)) g rq0) r = true ->
  CIy (RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y ++ [r]) (r_bad y)) evs g.
Proof.
  intros C Lt I Ok Hb. cbn [r_bad r_in r_pos r_ans r_cur] in *. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  repeat split; auto.
  - rewrite E1, map_app, concat_app, <- app_assoc. cbn. rewrite app_nil_r. reflexivity.
  - apply Forall_app. split; [exact F2|constructor; [split; assumption|constructor]].
Qed.

Lemma ciy_ansf y evs g r :
  CIy y evs g -> length (r_ans y) < length g -> server_ok (nth (length (r_ans y)) g rq0) (r_cur y ++ [r]) = true ->
  CIy (RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y ++ [r_cur y ++ [r]]) [] (r_bad y)) evs g.
Proof.
  intros C Lt Ok Hb. cbn [r_bad r_in r_pos r_ans r_cur] in *. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  rewrite length_app. cbn [length].
  repeat split; auto.
  - rewrite E1, W_app. unfold W at 3. cbn [map concat]. rewrite map_app, concat_app, !app_nil_r. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
  - lia.
  - rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) D1), app_nil_r. exact P1.
  - rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) D1), app_nil_r. exact F1.
  - lia.
  - intros j a rs Ha Hr. destruct (Nat.lt_ge_cases j (length (r_ans y))) as [Hj|Hj].
    + rewrite nth_error_app1 in Hr by exact Hj. exact (S1 j a rs Ha Hr).
    + rewrite nth_error_app2 in Hr by exact Hj. destruct (j - length (r_ans y)) eqn:Ej; [|destruct n; discriminate].
      cbn in Hr. injection Hr as <-. replace j with (length (r_ans y)) in Ha by lia.
      rewrite (nth_error_nth' g rq0 Lt) in Ha. injection Ha as <-. exact Ok.
  - intros []; reflexivity.
Qed.

(** ** RRC02, RRC03: an exchange consumes a non-empty prefix *)

Lemma line_suffix blf bcr x c x' : line blf bcr x = LOk c x' -> exists p, x = p ++ x'.
Proof.
  unfold line, next_line. destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> _].
  assert (G : exists p, raw ++ LF :: z = p ++ z) by (exists (raw ++ [LF]); rewrite <- app_assoc; reflexivity).
  destruct (strip_cr raw); [|destruct blf]; intros H; inversion H; subst; exact G.
Qed.

Lemma pline_suffix p pos x c x' : pline p pos x = LOk c x' -> exists q, x = q ++ x'.
Proof. apply line_suffix. Qed.

Lemma suffix_trans (x y z : bytes) : (exists p, x = p ++ y) -> (exists p, y = p ++ z) -> exists p, x = p ++ z.
Proof. intros [p1 ->] [p2 ->]. exists (p1 ++ p2). apply app_assoc. Qed.

Lemma Fields_suffix p pos cur first x fs x' : Fields p pos cur first x fs x' -> exists q, x = q ++ x'.
Proof.
  induction 1; eauto using suffix_trans, pline_suffix.
Qed.

Lemma Chunked_suffix p x d tr x' : Chunked p x d tr x' -> exists q, x = q ++ x'.
Proof.
  induction 1 as [x x1 zs ext tr x' E _ _ HF|x x1 hs ext d x2 data tr x' E _ _ _ _ Hx1 _ IH].
  - exact (suffix_trans _ _ _ (line_suffix _ _ _ _ _ E) (Fields_suffix _ _ _ _ _ _ _ HF)).
  - refine (suffix_trans _ _ _ (line_suffix _ _ _ _ _ E) (suffix_trans _ _ _ _ IH)).
    exists (d ++ [CR; LF]). rewrite Hx1, <- app_assoc. reflexivity.
Qed.

Lemma Body_suffix p minor fs x b tr x' f : Body p minor fs x b tr x' f -> exists q, x = q ++ x'.
Proof.
  destruct 1 as [y body tr0 y' _ _ _ _ _ _ _ _ _ HC|y n body y' _ _ _ _ _ Hy _|y _ _].
  - exact (Chunked_suffix _ _ _ _ _ HC).
  - exists body. exact Hy.
  - exists []. reflexivity.
Qed.

Lemma Resp_suffix rp eof m x r x' c : Resp rp eof m x r x' c -> exists q, x = q ++ x' /\ q <> [].
Proof.
  intros HR. pose proof (Resp_length _ _ _ _ _ _ _ HR) as L.
  destruct HR as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh _ Hb _].
  assert (S1 : exists q, x0 = q ++ x1).
  { destruct Hh as [x c x2 ver st0 rs0 fs0 x3 Hl _ HF].
    exact (suffix_trans _ _ _ (pline_suffix _ _ _ _ _ Hl) (Fields_suffix _ _ _ _ _ _ _ HF)). }
  assert (S2 : exists q, x1 = q ++ x0').
  { destruct Hb as [y|y|y|y|y body0 tr0 y' f _ _ _ HB].
    1, 2: exists []; reflexivity.
    1, 2: exists y; rewrite app_nil_r; reflexivity.
    exact (Body_suffix _ _ _ _ _ _ _ _ HB). }
  destruct (suffix_trans _ _ _ S1 S2) as [q ->]. exists q. split; [reflexivity|].
  intros ->. cbn in L. lia.
Qed.

Lemma Exchange_suffix rp eof up m x rs x' c : Exchange rp eof up m x rs x' c -> exists q, x = q ++ x' /\ q <> [].
Proof.
  induction 1 as [x r x' c H _|x r x1 c1 rs x' c H _ _ (q2 & -> & _)].
  - exact (Resp_suffix _ _ _ _ _ _ _ H).
  - destruct (Resp_suffix _ _ _ _ _ _ _ H) as (q1 & -> & N). exists (q1 ++ q2). split; [apply app_assoc|].
    intros E. apply N. destruct q1; [reflexivity|discriminate].
Qed.

(** What a reader reads is a non-empty prefix of its input. *)
Definition XSuffix (xr : xreader) : Prop :=
  forall eof up m x rs c x', xr eof up m x = Ok (rs, c) x' -> exists q, x = q ++ x' /\ q <> [].

Theorem exchange_suffix rp : XSuffix (spec_exchange rp).
Proof. intros eof up m x rs c x' X. exact (Exchange_suffix _ _ _ _ _ _ _ _ (exchange_exec_sound _ _ _ _ _ _ _ _ _ X)). Qed.

(** RRC08: the contract of a response reader.  Whenever it reads an
    exchange, the RFC reader in profile [rp] reads the same exchange (up
    to [rsp_sim]) and stops at the same byte.  It may wait or fail more
    often: the contract says nothing about when it reads. *)
Definition ExchangeRefines (xr : xreader) (rp : RProfile) : Prop :=
  forall eof up m x rs c x', xr eof up m x = Ok (rs, c) x' ->
    exists rs', spec_exchange rp eof up m x = Ok (rs', c) x' /\ Forall2 rsp_sim rs rs'.

Lemma rsp_sim_refl r : rsp_sim r r.
Proof. repeat split; apply fs_sim_refl. Qed.

Lemma refines_spec rp : ExchangeRefines (spec_exchange rp) rp.
Proof.
  intros eof up m x rs c x' X. exists rs. split; [exact X|]. clear X.
  induction rs as [|r rs IH]; constructor; [apply rsp_sim_refl|exact IH].
Qed.

Theorem refines_suffix xr rp : ExchangeRefines xr rp -> XSuffix xr.
Proof.
  intros Hx eof up m x rs c x' X. destruct (Hx _ _ _ _ _ _ _ X) as (rs' & X' & _).
  exact (exchange_suffix rp _ _ _ _ _ _ _ X').
Qed.

(** ** RC02-RC04: the response input domain and the restricted contract *)

(** RC02.  What a back end that writes only answers can have put in front
    of nginx's reader, when nginx reads for a request [a] (whose
    Upgrade offer and method are [up] and [m]): the bytes of an answer
    that conforms to [a] ([server_ok], RFC 9110), followed by further
    conforming answers and the interim responses of the next one
    ([BTail]); or only interim responses that conform to [a]; or
    nothing.  The domain is built from the back end's rules ([server_ok],
    [one_ok]) and the serialiser [rser] alone: it mentions no reader, so
    whether an input lies in it does not depend on [xr]. *)
Definition Interims (a : request) (cur : list response) : Prop :=
  Forall (fun r => interim (rsp_status r) = true /\ one_ok a r = true) cur.

Definition BTail (y : bytes) : Prop :=
  exists l cur, y = W l ++ concat (map rser cur) /\
    Forall (fun rs => exists a, server_ok a rs = true) l /\ exists a, Interims a cur.

Inductive ResponseDomain (eof up : bool) (m : bytes) : bytes -> Prop :=
| RDAns a ans y : server_ok a ans = true -> offers_upgrade a = up -> req_method a = m -> BTail y ->
    ResponseDomain eof up m (concat (map rser ans) ++ y)
| RDInt a cur : offers_upgrade a = up -> req_method a = m -> Interims a cur ->
    ResponseDomain eof up m (concat (map rser cur))
| RDNil : ResponseDomain eof up m [].

(** RC03.  [ExchangeRefines] restricted to a domain [D]: on every input
    of [D] that the reader reads, the RFC reader reads the same exchange
    up to [rsp_sim], with the same connection state [c] and the same
    remainder [x'] (so the same boundary).  Outside [D] nothing is
    required. *)
Definition ExchangeRefinesOn (D : bool -> bool -> bytes -> bytes -> Prop) (xr : xreader) (rp : RProfile) : Prop :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
    exists rs', spec_exchange rp eof up m x = Ok (rs', c) x' /\ Forall2 rsp_sim rs rs'.

(** RC04.  The universal contract is the restricted one on the full
    domain, so every reader that meets it meets the restricted one, on
    any domain. *)
Lemma refines_on xr rp D : ExchangeRefines xr rp -> ExchangeRefinesOn D xr rp.
Proof. intros H eof up m x rs c x' _ X. exact (H _ _ _ _ _ _ _ X). Qed.

Lemma refines_on_full xr rp : ExchangeRefinesOn (fun _ _ _ _ => True) xr rp <-> ExchangeRefines xr rp.
Proof.
  split; [|apply refines_on]. intros H eof up m x rs c x' X. exact (H _ _ _ _ _ _ _ I X).
Qed.

Lemma refines_on_mono xr rp (D D' : bool -> bool -> bytes -> bytes -> Prop) :
  (forall eof up m x, D eof up m x -> D' eof up m x) -> ExchangeRefinesOn D' xr rp -> ExchangeRefinesOn D xr rp.
Proof. intros S H eof up m x rs c x' Dx X. exact (H _ _ _ _ _ _ _ (S _ _ _ _ Dx) X). Qed.

(** SR2-02.  The contract without the connection state: the RFC reader
    reads the same responses, up to [rsp_sim], and stops at the same
    byte; its connection state is unconstrained. *)
Definition BoundaryContentOn (D : bool -> bool -> bytes -> bytes -> Prop) (xr : xreader) (rp : RProfile) : Prop :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
    exists rs' c', spec_exchange rp eof up m x = Ok (rs', c') x' /\ Forall2 rsp_sim rs rs'.

Lemma refines_bc D xr rp : ExchangeRefinesOn D xr rp -> BoundaryContentOn D xr rp.
Proof. intros H eof up m x rs c x' Dx X. destruct (H _ _ _ _ _ _ _ Dx X) as (rs' & E & Sm). exists rs', c. split; assumption. Qed.

Lemma forall_skipn {X} (P : X -> Prop) n l : Forall P l -> Forall P (skipn n l).
Proof. intros F. rewrite <- (firstn_skipn n l) in F. apply Forall_app in F. exact (proj2 F). Qed.

(** RC05 (the step): on a connection whose back end wrote only answers,
    what nginx's reader is given when it reads for the request the back
    end read next lies in [ResponseDomain]. *)
Lemma ciy_dom y evs g eof up m :
  CIy y evs g -> r_bad y = false ->
  (length evs < length g -> up = offers_upgrade (nth (length evs) g rq0) /\ m = req_method (nth (length evs) g rq0)) ->
  ResponseDomain eof up m (skipn (r_pos y) (r_in y)).
Proof.
  intros C Hb Ctx. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  set (D := length evs) in *.
  assert (Fa : Forall (fun rs => exists a, server_ok a rs = true) (r_ans y)).
  { apply Forall_forall. intros rs Hi. destruct (In_nth_error _ _ Hi) as [j Ej].
    assert (Lj : j < length g) by (assert (j < length (r_ans y)) by (apply nth_error_Some; congruence); lia).
    exists (nth j g rq0). exact (S1 j _ rs (nth_error_nth' g rq0 Lj) Ej). }
  rewrite E1, P1, (W_split (r_ans y) D), <- app_assoc, skipn_len_app.
  destruct (Nat.lt_ge_cases D (length (r_ans y))) as [Lt|Ge].
  - destruct (nth_error (r_ans y) D) as [aD|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    rewrite (skipn_cons_nth _ _ _ Ea), W_cons, <- app_assoc.
    assert (Lg : D < length g) by lia. destruct (Ctx Lg) as [-> ->].
    apply (RDAns _ _ _ (nth D g rq0)); [exact (S1 D _ aD (nth_error_nth' g rq0 Lg) Ea)|reflexivity|reflexivity|].
    exists (skipn (S D) (r_ans y)), (r_cur y). split; [reflexivity|]. split; [exact (forall_skipn _ _ _ Fa)|].
    exists (nth (length (r_ans y)) g rq0). exact F2.
  - replace (skipn D (r_ans y)) with (@nil (list response)) by (symmetry; apply skipn_all2; exact Ge).
    cbn [W map concat app].
    destruct (r_cur y) as [|r0 cur0] eqn:Ec; [apply RDNil|].
    assert (Lg : D < length g) by (assert (r0 :: cur0 <> []) by discriminate; specialize (C1 H); lia).
    destruct (Ctx Lg) as [-> ->]. replace (length (r_ans y)) with D in F2 by lia.
    apply RDInt with (a := nth D g rq0); [reflexivity|reflexivity|exact F2].
Qed.

Lemma f2_sim_trans a b c : Forall2 rsp_sim a b -> Forall2 rsp_sim c b -> Forall2 rsp_sim a c.
Proof.
  intros H. revert c. induction H as [|x y l l' Hxy _ IH]; intros c Hc.
  - inversion Hc. constructor.
  - inversion Hc as [|z y0 lz l0 Hz Hl]; subst.
    constructor; [exact (rsp_sim_trans _ _ _ Hxy (rsp_sim_sym _ _ Hz))|exact (IH _ Hl)].
Qed.

(** SR3: one input of the reader, inside [ResponseDomain]. *)
Definition PointD (eof up : bool) (m x : bytes) : bool -> bool -> bytes -> bytes -> Prop :=
  fun eof' up' m' x' => eof' = eof /\ up' = up /\ m' = m /\ x' = x /\ ResponseDomain eof' up' m' x'.

Lemma bc_mono (D1 D2 : bool -> bool -> bytes -> bytes -> Prop) xr rp :
  (forall eof up m x, D1 eof up m x -> D2 eof up m x) -> BoundaryContentOn D2 xr rp -> BoundaryContentOn D1 xr rp.
Proof. intros H B eof up m x rs c x' Dx X. exact (B _ _ _ _ _ _ _ (H _ _ _ _ Dx) X). Qed.

(** SR3: [ciy_read] needs the contract only at the one input it reads,
    and only when the back end wrote nothing but answers. *)
Lemma ciy_read_at rp xr y evs g eof up m rs c x' e ks dd :
  (r_bad y = false -> BoundaryContentOn (PointD eof up m (skipn (r_pos y) (r_in y))) xr rp) -> CIy y evs g ->
  xr eof up m (skipn (r_pos y) (r_in y)) = Ok (rs, c) x' -> e_rs e = rs ->
  (length evs < length g -> up = offers_upgrade (nth (length evs) g rq0) /\ m = req_method (nth (length evs) g rq0)) ->
  CIy (RU (r_in y) (length (r_in y) - length x') ks dd (r_fin y) (r_ans y) (r_cur y) (r_bad y)) (evs ++ [e]) g.
Proof.
  intros Hx C X0 Er Ctx Hb. destruct (Hx Hb _ _ _ _ _ _ _ (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (ciy_dom y evs g eof up m C Hb Ctx))))) X0) as (rs2 & c2 & X & S2). clear X0. cbn [r_bad r_in r_pos r_ans r_cur] in *. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  set (D := length evs) in *.
  rewrite E1, P1, (W_split (r_ans y) D), <- app_assoc, skipn_len_app in X.
  destruct (Nat.lt_ge_cases D (length (r_ans y))) as [Lt|Ge].
  - destruct (nth_error (r_ans y) D) as [aD|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    rewrite (skipn_cons_nth _ _ _ Ea) in X. rewrite W_cons in X.
    rewrite <- app_assoc in X.
    assert (Lg : D < length g) by lia.
    destruct (Ctx Lg) as [-> ->].
    set (a := nth D g rq0) in *.
    assert (Ok : server_ok a aD = true) by (exact (S1 D a aD (nth_error_nth' g rq0 Lg) Ea)).
    destruct (server_exchange_roundtrip rp eof a aD (W (skipn (S D) (r_ans y)) ++ concat (map rser (r_cur y))) Ok) as (rs' & c' & X' & Sim).
    rewrite X' in X. injection X as E2 <- <-. subst rs2.
    rewrite length_app. cbn [length]. rewrite Nat.add_1_r. fold D.
    split; [exact E1|]. split; [lia|]. split.
    + rewrite (firstn_S_snoc _ _ _ Ea), W_app, E1, (W_split (r_ans y) D), (skipn_cons_nth _ _ _ Ea).
      change (match r_ans y with [] => [] | _ :: l => skipn D l end) with (skipn (S D) (r_ans y)).
      rewrite !W_cons, !length_app. cbn [length W map concat]. lia.
    + split; [rewrite (firstn_S_snoc _ _ _ Ea); apply Forall2_app; [exact F1|constructor; [rewrite Er; exact (f2_sim_trans _ _ _ Sim S2)|constructor]]|].
      auto.
  - exfalso. replace (skipn D (r_ans y)) with (@nil (list response)) in X by (symmetry; apply skipn_all2; exact Ge).
    cbn [W map concat app] in X. apply exchange_exec_sound in X. revert X. apply no_exchange_interims.
    destruct (r_cur y) as [|r0 cur0] eqn:Ec; [constructor|].
    assert (Lg : D < length g) by (assert (r0 :: cur0 <> []) by discriminate; specialize (C1 H); lia).
    destruct (Ctx Lg) as [_ ->]. replace (length (r_ans y)) with D in F2 by lia.
    revert F2. apply Forall_impl. intros r [I Ok]. split; [exact I|exact (one_ok_rser _ _ Ok)].
Qed.

(** RC07: [ciy_read] needs the contract only on [ResponseDomain]. *)
Lemma ciy_read_bc rp xr y evs g eof up m rs c x' e ks dd :
  BoundaryContentOn ResponseDomain xr rp -> CIy y evs g ->
  xr eof up m (skipn (r_pos y) (r_in y)) = Ok (rs, c) x' -> e_rs e = rs ->
  (length evs < length g -> up = offers_upgrade (nth (length evs) g rq0) /\ m = req_method (nth (length evs) g rq0)) ->
  CIy (RU (r_in y) (length (r_in y) - length x') ks dd (r_fin y) (r_ans y) (r_cur y) (r_bad y)) (evs ++ [e]) g.
Proof.
  intros Hx. apply (ciy_read_at rp). intros _. revert Hx. apply bc_mono. intros ? ? ? ? (_ & _ & _ & _ & D). exact D.
Qed.

(** The original statement, under the full contract. *)
Lemma ciy_read rp xr y evs g eof up m rs c x' e ks dd :
  ExchangeRefinesOn ResponseDomain xr rp -> CIy y evs g ->
  xr eof up m (skipn (r_pos y) (r_in y)) = Ok (rs, c) x' -> e_rs e = rs ->
  (length evs < length g -> up = offers_upgrade (nth (length evs) g rq0) /\ m = req_method (nth (length evs) g rq0)) ->
  CIy (RU (r_in y) (length (r_in y) - length x') ks dd (r_fin y) (r_ans y) (r_cur y) (r_bad y)) (evs ++ [e]) g.
Proof. intros Hx. exact (ciy_read_bc rp xr y evs g eof up m rs c x' e ks dd (refines_bc _ _ _ Hx)). Qed.

Definition gl (p : pst) (u : nat) : list request := I.u_got (u_be (p_up p u)).

(** SR3: the contract asked only where a read step is enabled on a
    reachable state in scope, on a connection whose back end wrote
    nothing but answers, and only at the input of that read
    ([RRead]'s premises: an id waiting, nginx still using the connection,
    a client holding it). *)
Definition ReadContractOn early hostv part prof (rp : RProfile) (xr : xreader) : Prop :=
  forall s u k ks i, RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) ->
    u < p_nu (r_p s) -> r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false ->
    u_lease (p_up (r_p s) u) = LBusy i ->
    BoundaryContentOn (PointD (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k))
                              (req_method (fr hostv part (r_p s) k)) (skipn (r_pos (r_u s u)) (r_in (r_u s u)))) xr rp.

Lemma bc_rc early hostv part prof rp xr : BoundaryContentOn ResponseDomain xr rp -> ReadContractOn early hostv part prof rp xr.
Proof. intros Hx s u k ks i _ _ _ _ _ _ _ _. revert Hx. apply bc_mono. intros ? ? ? ? (_ & _ & _ & _ & D). exact D. Qed.

Section Content.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile) (rp : RProfile).
  Variable xr : xreader.
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  (* RC07: the restricted contract; [refines_on] gives it from the universal one.
     SR3: only at the reads the runs enable ([bc_rc] gives it from [BoundaryContentOn]). *)
  Hypothesis Hx : ReadContractOn early hostv part prof rp xr.

  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RReachC := (RRReach early hostv part mr xr).

  Definition CI (s : rrs) (u : nat) : Prop := CIy (r_u s u) (filter (ev_on u) (r_ev s)) (gl (r_p s) u).

  (** Bounds and scope hold before a step if they hold after it. *)
  Lemma rrstep_back s s' : RRStep early hostv part mr xr s s' ->
    Bound (r_p s') -> Scope (r_p s') -> Bound (r_p s) /\ Scope (r_p s).
  Proof.
    intros St Bd Sc.
    assert (G : forall p', PStep early hostv mr (r_p s) p' -> Bound p' -> Scope p' -> Bound (r_p s) /\ Scope (r_p s)).
    { intros p' Ps B S'. destruct (pstep_mono early hostv mr _ _ Ps) as (Mc & Mu & Mi). split.
      - intros i Hi. destruct (Mi i Hi) as [L _]. pose proof (B i ltac:(lia)). lia.
      - intros i q Hi Hq. destruct (Mi i Hi) as [_ M]. exact (S' i q ltac:(lia) (M q Hq)). }
    destruct St; cbn [r_p setp setr] in *; eauto; split; assumption.
  Qed.

  (** The request the back end read [|evs|]-th on [u] is, up to [req_sim],
      the one nginx wrote for the id at the head of [u]'s queue. *)
  Lemma ctx_head s u k ks : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
    r_pend (r_u s u) = k :: ks ->
    let D := length (filter (ev_on u) (r_ev s)) in
    D < length (gl (r_p s) u) -> req_sim (nth D (gl (r_p s) u) rq0) (fr hostv part (r_p s) k).
  Proof.
    intros Rs Bd Sc Hu Pe D Lt.
    pose proof (rr_pool early hostv part mr _ s Rs) as Rp.
    destruct (pool_secure early hostv part prof (r_p s) u Hc Hp Rp Bd Sc Hu) as (_ & Pf & _).
    destruct (prefix_by_nth _ _ _ D _ Pf (nth_error_nth' _ rq0 Lt)) as (b & Hb & Sim).
    destruct (pool_log early hostv mr _ Rp) as (_ & _ & L3).
    destruct (rr_queue early hostv part mr _ s u Rs Hu) as (Q & _).
    assert (Ek : nth_error (ids_on (p_log (r_p s)) u) D = Some k).
    { rewrite Q, Pe, nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Nat.sub_diag. reflexivity. }
    rewrite <- (L3 u Hu), <- ids_on_map, !map_map, nth_error_map, Ek in Hb. cbn in Hb. injection Hb as <-.
    exact Sim.
  Qed.

  Lemma gl_commit p i u q r c w v : gl (commit p i u q r c w) v = gl p v.
  Proof. unfold gl. cbn [commit p_up]. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne]; reflexivity. Qed.

  Lemma gl_setl p u l v : gl (setu p u (setl (p_up p u) l)) v = gl p v.
  Proof. unfold gl. cbn [setu p_up]. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne]; reflexivity. Qed.

  Theorem ci_reach_rc s : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> forall u, u < p_nu (r_p s) -> CI s u.
  Proof.
    induction 1 as [|s s' Rs IH St]; intros Bd Sc; [intros u Hu; cbn in Hu; lia|].
    destruct (rrstep_back s s' St Bd Sc) as [Bd0 Sc0]. specialize (IH Bd0 Sc0).
    pose proof (gi_reach early hostv part mr _ s Rs) as GIs.
    pose proof (rr_pool early hostv part mr _ s Rs) as Rp.
    unfold CI in *.
    destruct St as [s p' St Lg Ll|s i u q r c w Hu St Pe De Po Fo|s u Hu St Pe De Po Fo|s u Hu St
                   |s u r Hu Fi La Ir Ok|s u r Hu Fi La Ir Ok|s u b Hu Fi|s u Hu|s u k ks i rs c x' Hu Pe De Li X];
      cbn [setp setr r_p r_u r_ev r_mk] in *.
    - intros v Hv. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl].
      + destruct (ugot_mono early hostv mr _ _ v St Hl) as [l El]. unfold gl. rewrite El. apply ciy_ext. exact (IH v Hl).
      + rewrite (g_fresh _ _ _ _ GIs v Hl), filter_ev_nil; [apply ciy_fresh|].
        intros e He E. destruct (g_ev _ _ _ _ GIs e He). lia.
    - intros v Hv. rewrite gl_commit. cbn [commit p_nu] in Hv. destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq. exact (IH u Hu).
      + rewrite fset_ne by exact Ne. exact (IH v Hv).
    - intros v Hv. rewrite gl_setl. exact (IH v Hv).
    - intros v Hv. rewrite gl_setl. destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq. exact (IH u Hu).
      + rewrite fset_ne by exact Ne. exact (IH v Hv).
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      exact (ciy_ansi _ _ _ r (IH u Hu) La Ir Ok).
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      exact (ciy_ansf _ _ _ r (IH u Hu) La Ok).
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      intros Hb. discriminate Hb.
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      intros Hb. exact (IH u Hu Hb).
    - intros v Hv. rewrite filter_ev_snoc. cbn [e_u].
      destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq, Nat.eqb_refl.
        refine (ciy_read_at rp xr _ _ _ _ _ _ rs c x' (EV i k u rs c (r_pos (r_u s u)) (length (r_in (r_u s u)) - length x')) ks _
                  (fun Hb => Hx s u k ks i Rs Bd0 Sc0 Hu Hb Pe De Li) (IH u Hu) X eq_refl _).
        intros Lt. pose proof (ctx_head s u k ks Rs Bd0 Sc0 Hu Pe Lt) as Sim.
        split; [symmetry; exact (offers_upgrade_sim _ _ Sim)|symmetry; exact (proj1 Sim)].
      + rewrite fset_ne by exact Ne. replace (u =? v) with false by (symmetry; apply Nat.eqb_neq; congruence).
        rewrite app_nil_r. exact (IH v Hv).
  Qed.

  Lemma forall2_nth_r {X Y} (Rl : X -> Y -> Prop) l1 l2 j y : Forall2 Rl l1 l2 -> nth_error l2 j = Some y ->
    exists x, nth_error l1 j = Some x /\ Rl x y.
  Proof.
    intros H. revert j. induction H as [|x0 y0 l1 l2 H0 _ IH]; intros [|j] E; cbn in E; try discriminate.
    - injection E as <-. exists x0. auto.
    - exact (IH j E).
  Qed.

  (** RR10: within the scope of [pool_secure], on a connection whose back
      end only ever wrote conforming answers, every response nginx hands
      to a client is, up to [rsp_sim], the back end's answer to the
      request it read at the same position on that connection; that
      request is the image of the one nginx forwarded for the response's
      id, and that one the client committed from its own bytes. *)
  (** RRC01: the same, with the four positions tied together: [e] is the
      [j]-th response handed out on its connection, its id is the [j]-th
      id sent on that connection, the back end's [j]-th request there is
      [a], and its [j]-th answer is [ans]. *)
  Theorem rr_e2e_indexed_rc s e : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> In e (r_ev s) ->
    r_bad (r_u s (e_u e)) = false ->
    exists j q a ans,
      nth_error (filter (ev_on (e_u e)) (r_ev s)) j = Some e /\
      nth_error (ids_on (p_log (r_p s)) (e_u e)) j = Some (e_id e) /\
      nth_error (filter (up_is (e_u e)) (p_log (r_p s))) j = Some (e_cl e, e_u e, q) /\
      nth_error (p_log (r_p s)) (e_id e) = Some (e_cl e, e_u e, q) /\
      e_cl e < p_nc (r_p s) /\ In q (c_reqs (p_cl (r_p s) (e_cl e))) /\
      R.FromWire early (cwire (p_cl (r_p s) (e_cl e))) q /\
      nth_error (I.u_got (u_be (p_up (r_p s) (e_u e)))) j = Some a /\
      req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
      nth_error (r_ans (r_u s (e_u e))) j = Some ans /\ server_ok a ans = true /\
      Forall2 rsp_sim ans (e_rs e).
  Proof.
    intros Rs Bd Sc He Hb.
    pose proof (rr_pool early hostv part mr _ s Rs) as Rp.
    destruct (rr_owner early hostv part mr _ s e Rs He) as (Hi & Hu & q0 & Eq0).
    set (u := e_u e) in *.
    destruct (ci_reach_rc s Rs Bd Sc u Hu Hb) as (_ & D1 & _ & F1 & L1 & S1 & _ & _).
    assert (Hf : In e (filter (ev_on u) (r_ev s))) by (apply in_filter_ev; [exact He|reflexivity]).
    destruct (In_nth_error _ _ Hf) as [j Ej].
    destruct (forall2_nth_r _ _ _ j e F1 Ej) as (ans & Ea & Sim).
    assert (Hj : j < length (filter (ev_on u) (r_ev s))) by (apply nth_error_Some; congruence).
    rewrite nth_error_firstn in Ea. destruct (j <? length (filter (ev_on u) (r_ev s))); [|discriminate].
    assert (Lj : j < length (gl (r_p s) u)) by (assert (j < length (r_ans (r_u s u))) by (apply nth_error_Some; congruence); lia).
    set (a := nth j (gl (r_p s) u) rq0).
    assert (Ega : nth_error (gl (r_p s) u) j = Some a) by (exact (nth_error_nth' _ rq0 Lj)).
    destruct (pool_isolation early hostv part prof (r_p s) u j a Hc Hp Rp Bd Sc Hu Ega)
      as (i & q & Ef & Hi' & Hq & Fw & Sa).
    destruct (rr_queue early hostv part mr _ s u Rs Hu) as (Q & _).
    assert (Ek : nth_error (ids_on (p_log (r_p s)) u) j = Some (e_id e)).
    { rewrite Q, nth_error_app1 by (rewrite length_map; exact Hj). rewrite nth_error_map, Ej. reflexivity. }
    assert (Ef' := Ef).
    rewrite <- ids_on_map, nth_error_map, Ek in Ef. cbn in Ef. rewrite (nth_error_nth _ _ d0 Eq0) in Ef.
    injection Ef as Ei Eqq. subst i q0.
    exists j, q, a, ans.
    split; [exact Ej|]. split; [exact Ek|]. split; [exact Ef'|].
    split; [exact Eq0|]. split; [exact Hi|]. split; [exact Hq|]. split; [exact Fw|].
    split; [exact Ega|]. split; [exact Sa|]. split; [exact Ea|]. split; [exact (S1 j a ans Ega Ea)|exact Sim].
  Qed.

  (** RR10, RRC09: within the scope of [pool_secure], with any response
      reader that meets [ExchangeRefinesOn ResponseDomain] (RC07), on a connection whose back end
      only ever wrote conforming answers, every response nginx hands to a
      client is, up to [rsp_sim], the back end's answer to the request it
      read at the same position on that connection; that request is the
      image of the one nginx forwarded for the response's id, and that
      one the client committed from its own bytes. *)
  Theorem rr_e2e_rc s e : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> In e (r_ev s) ->
    r_bad (r_u s (e_u e)) = false ->
    exists q j a ans,
      nth_error (p_log (r_p s)) (e_id e) = Some (e_cl e, e_u e, q) /\
      e_cl e < p_nc (r_p s) /\ In q (c_reqs (p_cl (r_p s) (e_cl e))) /\
      R.FromWire early (cwire (p_cl (r_p s) (e_cl e))) q /\
      nth_error (I.u_got (u_be (p_up (r_p s) (e_u e)))) j = Some a /\
      req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
      nth_error (r_ans (r_u s (e_u e))) j = Some ans /\ server_ok a ans = true /\
      Forall2 rsp_sim ans (e_rs e).
  Proof.
    intros Rs Bd Sc He Hb.
    destruct (rr_e2e_indexed_rc s e Rs Bd Sc He Hb) as (j & q & a & ans & _ & _ & _ & H).
    exists q, j, a, ans. exact H.
  Qed.

  (** RRC07: on a connection whose back end only wrote answers, nginx
      hands out at most one response per answer, and the back end answers
      at most one per request it read; once its request side has closed
      ([rr_bclosed_frozen]) the number of responses is bounded for good. *)
  Theorem rr_deliver_bound_rc s u : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
    r_bad (r_u s u) = false ->
    length (filter (ev_on u) (r_ev s)) <= length (r_ans (r_u s u)) /\
    length (r_ans (r_u s u)) <= length (I.u_got (u_be (p_up (r_p s) u))).
  Proof. intros Rs Bd Sc Hu Hb. destruct (ci_reach_rc s Rs Bd Sc u Hu Hb) as (_ & D1 & _ & _ & L1 & _). split; assumption. Qed.

End Content.

(** SR3: [Content] under [BoundaryContentOn ResponseDomain] (the SR2 statements). *)
Definition ci_reach_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  ci_reach_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).
Definition rr_e2e_indexed_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  rr_e2e_indexed_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).
Definition rr_e2e_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  rr_e2e_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).
Definition rr_deliver_bound_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  rr_deliver_bound_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).

(** The theorems of [Content] under the full contract (SR2: the section
    now assumes only [BoundaryContentOn]). *)
Definition ci_reach early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  ci_reach_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).
Definition rr_e2e_indexed early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  rr_e2e_indexed_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).
Definition rr_e2e early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  rr_e2e_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).
Definition rr_deliver_bound early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  rr_deliver_bound_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).

(** The RFC reader itself meets the contract. *)
Corollary rr_e2e_rfc early hostv part prof rp s e :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  RRReach early hostv part (spec_full_mr prof) (spec_exchange rp) s -> Bound (r_p s) -> Scope (r_p s) ->
  In e (r_ev s) -> r_bad (r_u s (e_u e)) = false ->
  exists q j a ans,
    nth_error (p_log (r_p s)) (e_id e) = Some (e_cl e, e_u e, q) /\
    e_cl e < p_nc (r_p s) /\ In q (c_reqs (p_cl (r_p s) (e_cl e))) /\
    R.FromWire early (cwire (p_cl (r_p s) (e_cl e))) q /\
    nth_error (I.u_got (u_be (p_up (r_p s) (e_u e)))) j = Some a /\
    req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
    nth_error (r_ans (r_u s (e_u e))) j = Some ans /\ server_ok a ans = true /\
    Forall2 rsp_sim ans (e_rs e).
Proof. intros Hc Hp. exact (rr_e2e early hostv part prof rp (spec_exchange rp) Hc Hp (refines_on _ _ _ (refines_spec rp)) s e). Qed.

(** ** RRC04, RRC05: response tiles *)

(** Response [e] took the bytes [[e_s e, e_t e)] of its connection's
    stream [w]: a non-empty stretch, and the reader read exactly it. *)
Definition RespTile (xr : xreader) (hostv : bytes) (part : bytes -> list bytes) (p : pst) (w : bytes) (e : ev) : Prop :=
  e_s e < e_t e /\ e_t e <= length w /\
  exists eof x', xr eof (offers_upgrade (fr hostv part p (e_id e))) (req_method (fr hostv part p (e_id e)))
                    (firstn (e_t e - e_s e) (skipn (e_s e) w) ++ x') = Ok (e_rs e, e_c e) x'.

Lemma tile_of_read xr w pre more s t rs c x' up m eof :
  XSuffix xr -> w = pre ++ more -> xr eof up m (skipn s pre) = Ok (rs, c) x' -> t = length pre - length x' ->
  s < t /\ t <= length w /\ xr eof up m (firstn (t - s) (skipn s w) ++ x') = Ok (rs, c) x'.
Proof.
  intros Hs -> X ->. destruct (Hs _ _ _ _ _ _ _ X) as (q & Eq & Nq).
  assert (Ls : s < length pre).
  { destruct (Nat.lt_ge_cases s (length pre)) as [H|H]; [exact H|].
    rewrite skipn_all2 in Eq by exact H. destruct q; [contradiction|discriminate]. }
  pose proof (f_equal (@length byte) Eq) as Lq. rewrite length_skipn, length_app in Lq.
  assert (Ew : skipn s (pre ++ more) = (q ++ x') ++ more).
  { rewrite skipn_app, Eq. replace (s - length pre) with 0 by lia. reflexivity. }
  assert (Lq0 : 0 < length q) by (destruct q; [contradiction|cbn; lia]).
  rewrite length_app. split; [lia|]. split; [lia|].
  replace (length pre - length x' - s) with (length q) by lia.
  rewrite Ew, <- app_assoc, firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. rewrite <- Eq. exact X.
Qed.

(** P1 of the RRC review: [RespTile] leaves the remainder [x'] free.  The
    strong form binds it too: nginx had [d] bytes when it read, and the
    reader, on [w[s, d)], returned exactly [w[t, d)] as unread. *)
Definition RespTileS (xr : xreader) (hostv : bytes) (part : bytes -> list bytes) (p : pst) (w : bytes) (e : ev) : Prop :=
  e_s e < e_t e /\
  exists eof d, e_t e <= d /\ d <= length w /\
    xr eof (offers_upgrade (fr hostv part p (e_id e))) (req_method (fr hostv part p (e_id e)))
       (firstn (d - e_s e) (skipn (e_s e) w)) = Ok (e_rs e, e_c e) (firstn (d - e_t e) (skipn (e_t e) w)).

Lemma firstn_skipn_pre {X} (pre more : list X) k : k <= length pre ->
  firstn (length pre - k) (skipn k (pre ++ more)) = skipn k pre.
Proof.
  intros L. rewrite skipn_app. replace (k - length pre) with 0 by lia. rewrite skipn_O, firstn_app, length_skipn, Nat.sub_diag, firstn_O, app_nil_r.
  apply firstn_all2. rewrite length_skipn. lia.
Qed.

Lemma tile_of_read_strong xr w pre more s t rs c x' up m eof :
  XSuffix xr -> w = pre ++ more -> xr eof up m (skipn s pre) = Ok (rs, c) x' -> t = length pre - length x' ->
  s < t /\ t <= length pre /\ length pre <= length w /\
  xr eof up m (firstn (length pre - s) (skipn s w)) = Ok (rs, c) (firstn (length pre - t) (skipn t w)).
Proof.
  intros Hs -> X ->. destruct (Hs _ _ _ _ _ _ _ X) as (q & Eq & Nq).
  assert (Ls : s < length pre).
  { destruct (Nat.lt_ge_cases s (length pre)) as [H|H]; [exact H|].
    rewrite skipn_all2 in Eq by exact H. destruct q; [contradiction|discriminate]. }
  pose proof (f_equal (@length byte) Eq) as Lq. rewrite length_skipn, length_app in Lq.
  assert (Lq0 : 0 < length q) by (destruct q; [contradiction|cbn; lia]).
  assert (Ex : skipn (length pre - length x') pre = x').
  { replace (length pre - length x') with (length q + s) by lia. rewrite <- skipn_skipn, Eq, skipn_len_app. reflexivity. }
  rewrite length_app. split; [lia|]. split; [lia|]. split; [lia|].
  rewrite !firstn_skipn_pre by lia. rewrite Ex. exact X.
Qed.

Section Tiles.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.
  Hypothesis Hs : XSuffix xr.
  Abbreviation RReachX := (RRReach early hostv part mr2 xr).

  (** RRC04: the responses read on a connection, in order, take
      consecutive non-empty stretches of its bytes from 0 to what nginx
      has read, each read exactly by the reader. *)
  Theorem rr_resp_tiles s u : RReachX s -> u < p_nu (r_p s) ->
    chain 0 (filter (ev_on u) (r_ev s)) (r_pos (r_u s u)) /\
    Forall (RespTile xr hostv part (r_p s) (r_in (r_u s u))) (filter (ev_on u) (r_ev s)).
  Proof.
    intros Rs Hu. split; [exact (rr_chain early hostv part mr2 xr s u Rs Hu)|].
    apply Forall_forall. intros e He. apply filter_In in He as [He Eu]. unfold ev_on in Eu. apply Nat.eqb_eq in Eu.
    destruct (rr_read early hostv part mr2 xr s e Rs He) as (_ & pre & more & eof & x' & E1 & E2 & E3).
    rewrite Eu in E1.
    destruct (tile_of_read xr _ pre more (e_s e) (e_t e) _ _ _ _ _ eof Hs E1 E2 E3) as (A & B & C).
    split; [exact A|]. split; [exact B|]. exists eof, x'. exact C.
  Qed.

  (** RRC05: a response and its request instance: the id's client, the
      stretch of that client's bytes it committed, and the stretch of
      its connection's response bytes nginx read as its answer, which
      begins where the connection stood when the request was sent. *)
  Theorem rr_instance_resp s e : RReachX s -> In e (r_ev s) ->
    exists q, nth_error (p_log (r_p s)) (e_id e) = Some (e_cl e, e_u e, q) /\
      (let j := length (filter (owner_is (e_cl e)) (firstn (e_id e) (p_log (r_p s)))) in
       let x := p_cl (r_p s) (e_cl e) in
       nth_error (c_reqs x) j = Some q /\
       exists b b', ImplTiles.Tiles early (cwire x) 0 (firstn j (c_reqs x)) b /\
         ImplTiles.Tile early (cwire x) b q b' /\
         ImplTiles.Tiles early (cwire x) b' (skipn (S j) (c_reqs x)) (c_pos x)) /\
      e_s e = nth (e_id e) (r_mk s) 0 /\
      RespTile xr hostv part (r_p s) (r_in (r_u s (e_u e))) e.
  Proof.
    intros Rs He.
    destruct (rr_owner early hostv part mr2 xr s e Rs He) as (Hi & Hu & q & Eq).
    destruct (rr_instance early hostv mr2 (r_p s) (e_id e) (e_cl e) (e_u e) q
                (rr_pool early hostv part mr2 xr s Rs) Eq) as (_ & _ & I1 & _).
    destruct (rr_read early hostv part mr2 xr s e Rs He) as (Mk & _).
    destruct (rr_resp_tiles s (e_u e) Rs Hu) as (_ & F).
    exists q. split; [exact Eq|]. split; [exact I1|]. split; [exact Mk|].
    rewrite Forall_forall in F. apply F. apply in_filter_ev; [exact He|reflexivity].
  Qed.

  (** RRC04, strong form: each response's tile binds what nginx read and
      what it left unread. *)
  Theorem rr_resp_tiles_strong s u : RReachX s -> u < p_nu (r_p s) ->
    Forall (RespTileS xr hostv part (r_p s) (r_in (r_u s u))) (filter (ev_on u) (r_ev s)).
  Proof.
    intros Rs Hu. apply Forall_forall. intros e He. apply filter_In in He as [He Eu]. unfold ev_on in Eu. apply Nat.eqb_eq in Eu.
    destruct (rr_read early hostv part mr2 xr s e Rs He) as (_ & pre & more & eof & x' & E1 & E2 & E3).
    rewrite Eu in E1.
    destruct (tile_of_read_strong xr _ pre more (e_s e) (e_t e) _ _ _ _ _ eof Hs E1 E2 E3) as (A & B & C & D).
    split; [exact A|]. exists eof, (length pre). split; [exact B|]. split; [exact C|]. exact D.
  Qed.
End Tiles.

(** ** RRC06, RRC07: closing *)

(** After the back end closes its side, no byte is added to the stream and
    no request is sent on the connection: nginx only reuses a connection
    whose back end has not closed ([RAccept], [RRelease]). *)
Lemma rrstep_fin early hostv part mr2 xr s s' u : RRStep early hostv part mr2 xr s s' -> r_fin (r_u s u) = true ->
  r_fin (r_u s' u) = true /\ r_in (r_u s' u) = r_in (r_u s u) /\
  ids_on (p_log (r_p s')) u = ids_on (p_log (r_p s)) u.
Proof.
  intros St Fd.
  destruct St as [s p' St Lg Ll|s i v q r c w Hv St Pe De Po Fo|s v Hv St Pe De Po Fo|s v Hv St
                 |s v r Hv Fi La Ir Ok|s v r Hv Fi La Ir Ok|s v b Hv Fi|s v Hv|s v k ks i rs c x' Hv Pe De Li X];
    cbn [setp setr r_p r_u r_ev r_mk setu p_log commit].
  - rewrite Lg. auto.
  - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|]. rewrite fset_ne by exact Ne.
    rewrite ids_on_snoc. unfold up_is. cbn [fst snd]. replace (v =? u) with false by (symmetry; apply Nat.eqb_neq; congruence).
    rewrite app_nil_r. auto.
  - auto.
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
Qed.

Theorem rr_fin_frozen early hostv part mr2 xr s s' u : RRStar early hostv part mr2 xr s s' -> r_fin (r_u s u) = true ->
  r_fin (r_u s' u) = true /\ r_in (r_u s' u) = r_in (r_u s u) /\
  ids_on (p_log (r_p s')) u = ids_on (p_log (r_p s)) u.
Proof.
  induction 1 as [s|s s1 s2 St _ IH]; intros Fd; [auto|].
  destruct (rrstep_fin _ _ _ _ _ s s1 u St Fd) as (F1 & E1 & I1).
  destruct (IH F1) as (F2 & E2 & I2). rewrite E2, E1, I2, I1. auto.
Qed.

(** Once the back end's request side has closed, it reads no more
    requests. *)
Lemma pstep_bclosed early hostv mr2 p p' u : PStep early hostv mr2 p p' -> u < p_nu p ->
  I.u_bclosed (u_be (p_up p u)) = true ->
  I.u_bclosed (u_be (p_up p' u)) = true /\ I.u_got (u_be (p_up p' u)) = I.u_got (u_be (p_up p u)).
Proof.
  intros St Hu B.
  destruct St as [p|p|p i b Hi F|p i Hi F|p i d Hi L1 L2|p i d Hi Cl L1 L2
                 |p i v q r c Hi Hv Cl Ec Em Li Fr|p i v q r c w Hi Hv Cl Ec Em Li Fr|p i Hi Cl Ec|p i Hi
                 |p v i Hv Lb|p v Hv|p v d Hv L1 L2|p v q r c Hv B' Ec|p v Hv B' Ec|p v Hv];
    cbn [p_up setc setu commit]; auto.
  all: try (rewrite fset_ne by lia; auto).
  all: destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; auto].
  all: cbn [u_be setbe setl I.u_got I.u_bclosed]; auto; congruence.
Qed.

Theorem rr_bclosed_frozen early hostv part mr2 xr s s' u : RRStar early hostv part mr2 xr s s' -> u < p_nu (r_p s) ->
  I.u_bclosed (u_be (p_up (r_p s) u)) = true ->
  I.u_bclosed (u_be (p_up (r_p s') u)) = true /\ I.u_got (u_be (p_up (r_p s') u)) = I.u_got (u_be (p_up (r_p s) u)).
Proof.
  induction 1 as [s|s s1 s2 St _ IH]; intros Hu B; [auto|].
  assert (G : u < p_nu (r_p s1) /\ I.u_bclosed (u_be (p_up (r_p s1) u)) = true /\
              I.u_got (u_be (p_up (r_p s1) u)) = I.u_got (u_be (p_up (r_p s) u))).
  { assert (P : forall p', PStep early hostv mr2 (r_p s) p' ->
              u < p_nu p' /\ I.u_bclosed (u_be (p_up p' u)) = true /\ I.u_got (u_be (p_up p' u)) = I.u_got (u_be (p_up (r_p s) u))).
    { intros p' Ps. pose proof (pstep_nu _ _ _ _ _ Ps). destruct (pstep_bclosed _ _ _ _ _ u Ps Hu B). split; [lia|auto]. }
    destruct St as [s p' St Lg Ll|s i v q r c w Hv St Pe De Po Fo|s v Hv St Pe De Po Fo|s v Hv St
                   |s v r Hv Fi La Ir Ok|s v r Hv Fi La Ir Ok|s v b Hv Fi|s v Hv|s v k ks i rs c x' Hv Pe De Li X].
    all: cbn [setp setr r_p].
    1-4: exact (P _ St).
    all: auto. }
  destruct G as (Hu1 & B1 & G1). destruct (IH Hu1 B1) as (B2 & G2). rewrite G2, G1. auto.
Qed.

(** RR05 for any reader that meets the contract. *)
Lemma shape_sim up rs rs' : Forall2 rsp_sim rs rs' ->
  (exists pre fin, rs' = pre ++ [fin] /\ Forall (fun r => interim_up up (rsp_status r) = true) pre /\
     interim_up up (rsp_status fin) = false) ->
  exists pre fin, rs = pre ++ [fin] /\ Forall (fun r => interim_up up (rsp_status r) = true) pre /\
     interim_up up (rsp_status fin) = false.
Proof.
  intros H (pre' & fin' & -> & F & I). apply Forall2_app_inv_r in H as (l1 & l2 & H1 & H2 & ->).
  inversion H2 as [|fin ? l0 ? Hf H0]; subst. inversion H0; subst.
  exists l1, fin. split; [reflexivity|]. split.
  - clear H2 H0. induction H1 as [|a b l l' Hab _ IH]; constructor; inversion F; subst; [|auto].
    destruct Hab as (_ & E & _). rewrite E. assumption.
  - destruct Hf as (_ & E & _). rewrite E. exact I.
Qed.

Theorem rr_exchange_shape_xr early hostv part mr2 rp xr s e :
  ExchangeRefines xr rp -> RRReach early hostv part mr2 xr s -> In e (r_ev s) ->
  let up := offers_upgrade (fr hostv part (r_p s) (e_id e)) in
  exists pre fin, e_rs e = pre ++ [fin] /\ Forall (fun r => interim_up up (rsp_status r) = true) pre /\
    interim_up up (rsp_status fin) = false.
Proof.
  intros Hx Rs He up. destruct (rr_read early hostv part mr2 _ s e Rs He) as (_ & pre & more & eof & x' & _ & E & _).
  destruct (Hx _ _ _ _ _ _ _ E) as (rs' & E' & S').
  exact (shape_sim _ _ _ S' (exchange_shape _ _ _ _ _ _ _ _ (exchange_exec_sound _ _ _ _ _ _ _ _ _ E'))).
Qed.

(** ** INT pre-work: the reader contract in three layers

    [ExchangeRefines] only constrains successful reads, so a reader that
    never succeeds meets it ([ImplRRWit.never_vacuous]).  Coverage is a
    separate property: [ExchangeAdequate xr rp D] says that on the
    declared domain [D], whenever the RFC reader reads an exchange, [xr]
    reads one with the same connection state and the same remainder;
    [ExchangeComplete] is adequacy on every input.  Safety (the
    end-to-end theorems) needs only [ExchangeRefinesOn ResponseDomain]
    (RC); coverage on that domain is [ImplRC.adequate_on_reads]. *)
Definition ExchangeAdequate (xr : xreader) (rp : RProfile) (D : bool -> bool -> bytes -> bytes -> Prop) : Prop :=
  forall eof up m x rs c x', D eof up m x -> spec_exchange rp eof up m x = Ok (rs, c) x' ->
    exists rs', xr eof up m x = Ok (rs', c) x'.

Definition ExchangeComplete (xr : xreader) (rp : RProfile) : Prop :=
  ExchangeAdequate xr rp (fun _ _ _ _ => True).

Lemma spec_complete_x rp : ExchangeComplete (spec_exchange rp) rp.
Proof. intros eof up m x rs c x' _ E. exists rs. exact E. Qed.

(** A reader that refines the RFC reader and is complete accepts exactly
    the RFC reader's exchanges, with the same boundary and connection
    state and the same responses up to [rsp_sim]. *)
Theorem refines_complete_agree xr rp : ExchangeRefines xr rp -> ExchangeComplete xr rp ->
  forall eof up m x rs c x', spec_exchange rp eof up m x = Ok (rs, c) x' ->
    exists rs', xr eof up m x = Ok (rs', c) x' /\ Forall2 rsp_sim rs' rs.
Proof.
  intros Hr Hc eof up m x rs c x' E. destruct (Hc eof up m x rs c x' I E) as (rs' & X).
  destruct (Hr _ _ _ _ _ _ _ X) as (rs'' & E' & S). rewrite E in E'. injection E' as <-.
  exists rs'. split; [exact X|exact S].
Qed.

(** ** INT pre-work: delayed observation of FIN

    [RAccept] and [RRelease] require [r_fin = false]: the model assumes
    nginx has seen the back end's FIN before it reuses a connection.
    [RRLate] drops that assumption: nginx may send a request on (or
    release) a connection whose back end has already closed its side,
    as long as nothing is waiting and nothing is unread. *)
Inductive RRLate early hostv part mr2 xr : rrs -> rrs -> Prop :=
| LStep s s' : RRStep early hostv part mr2 xr s s' -> RRLate early hostv part mr2 xr s s'
| LAccept s i u q r c w : u < p_nu (r_p s) ->
    PStep early hostv mr2 (r_p s) (commit (r_p s) i u q r c w) ->
    r_pend (r_u s u) = [] -> r_dead (r_u s u) = false -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
    RRLate early hostv part mr2 xr s (RR (commit (r_p s) i u q r c w) (fset (r_u s) u (setpend (r_u s u) [length (p_log (r_p s))]))
                   (r_ev s) (r_mk s ++ [length (r_in (r_u s u))]))
| LRelease s u : u < p_nu (r_p s) ->
    PStep early hostv mr2 (r_p s) (setu (r_p s) u (setl (p_up (r_p s) u) LIdle)) ->
    r_pend (r_u s u) = [] -> r_dead (r_u s u) = false -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
    RRLate early hostv part mr2 xr s (setp s (setu (r_p s) u (setl (p_up (r_p s) u) LIdle))).

Inductive RRLateStar early hostv part mr2 xr : rrs -> rrs -> Prop :=
| LS0 s : RRLateStar early hostv part mr2 xr s s
| LS1 s s1 s2 : RRLate early hostv part mr2 xr s s1 -> RRLateStar early hostv part mr2 xr s1 s2 ->
    RRLateStar early hostv part mr2 xr s s2.

Lemma rrlate_strict early hostv part mr2 xr s s' : RRStep early hostv part mr2 xr s s' -> RRLate early hostv part mr2 xr s s'.
Proof. apply LStep. Qed.

(** One step of the delayed model on a connection whose back end has
    closed and whose bytes have all been read: the bytes, the read
    position and the responses handed out on it do not change. *)
Lemma rrlate_fin_drained early hostv part mr2 xr s s' u : XSuffix xr -> RRLate early hostv part mr2 xr s s' ->
  r_fin (r_u s u) = true -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
  r_fin (r_u s' u) = true /\ r_in (r_u s' u) = r_in (r_u s u) /\ r_pos (r_u s' u) = r_pos (r_u s u) /\
  filter (ev_on u) (r_ev s') = filter (ev_on u) (r_ev s).
Proof.
  intros Hs St Fd Dr.
  destruct St as [s s' St|s i v q r c w Hv St Pe De Po|s v Hv St Pe De Po].
  - destruct St as [s p' St Lg Ll|s i v q r c w Hv St Pe De Po Fo|s v Hv St Pe De Po Fo|s v Hv St
                   |s v r Hv Fi La Ir Ok|s v r Hv Fi La Ir Ok|s v b Hv Fi|s v Hv|s v k ks i rs c x' Hv Pe De Li X];
      cbn [setp setr r_p r_u r_ev r_mk].
    + auto.
    + destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|]. rewrite fset_ne by exact Ne. auto.
    + auto.
    + destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
    + destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
    + destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
    + destruct (Nat.eq_dec u v) as [->|Ne]; [congruence|rewrite fset_ne by exact Ne; auto].
    + destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
    + destruct (Nat.eq_dec u v) as [->|Ne].
      * exfalso. rewrite Dr, skipn_all in X. destruct (Hs _ _ _ _ _ _ _ X) as (q & Eq & Nq).
        destruct q; [contradiction|discriminate].
      * rewrite fset_ne by exact Ne. rewrite filter_ev_snoc0. cbn [e_u].
        replace (v =? u) with false by (symmetry; apply Nat.eqb_neq; congruence). cbv beta iota. rewrite app_nil_r. auto.
  - cbn [r_u r_ev]. destruct (Nat.eq_dec u v) as [->|Ne]; [rewrite fset_eq; cbn; auto|rewrite fset_ne by exact Ne; auto].
  - cbn [setp r_u r_ev]. auto.
Qed.

(** Even when nginx may reuse a connection before it has seen the back
    end's FIN, a connection whose back end has closed and whose bytes have
    all been read hands out no further response: a request sent on it
    late gets none, so it cannot get another request's. *)
Theorem rrlate_fin_no_delivery early hostv part mr2 xr s s' u : XSuffix xr -> RRLateStar early hostv part mr2 xr s s' ->
  r_fin (r_u s u) = true -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
  r_in (r_u s' u) = r_in (r_u s u) /\ filter (ev_on u) (r_ev s') = filter (ev_on u) (r_ev s).
Proof.
  intros Hs. induction 1 as [s|s s1 s2 St _ IH]; intros Fd Dr; [auto|].
  destruct (rrlate_fin_drained early hostv part mr2 xr s s1 u Hs St Fd Dr) as (F1 & I1 & P1 & E1).
  destruct (IH F1 ltac:(rewrite P1, I1; exact Dr)) as (I2 & E2). rewrite I2, I1, E2, E1. auto.
Qed.

(** Every late accept starts from a drained connection, so after a late
    accept on a closed connection nothing more is handed out on it. *)
Corollary rrlate_accept_unanswered early hostv part mr2 xr s i u q r c w s' : XSuffix xr ->
  u < p_nu (r_p s) -> PStep early hostv mr2 (r_p s) (commit (r_p s) i u q r c w) ->
  r_pend (r_u s u) = [] -> r_dead (r_u s u) = false -> r_pos (r_u s u) = length (r_in (r_u s u)) ->
  r_fin (r_u s u) = true ->
  RRLateStar early hostv part mr2 xr (RR (commit (r_p s) i u q r c w) (fset (r_u s) u (setpend (r_u s u) [length (p_log (r_p s))]))
                   (r_ev s) (r_mk s ++ [length (r_in (r_u s u))])) s' ->
  filter (ev_on u) (r_ev s') = filter (ev_on u) (r_ev s).
Proof.
  intros Hs Hu St Pe De Po Fd R.
  destruct (rrlate_fin_no_delivery early hostv part mr2 xr _ s' u Hs R) as (_ & E);
    cbn [r_u r_ev] in *; rewrite ?fset_eq; cbn; auto.
Qed.
