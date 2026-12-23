(** * IV171-IV177: what nginx writes on an upstream connection

    Independent of C, CompCert and VST, and of the reference parser and
    the candidates: nothing here reads a request back.  Bytes are their
    unsigned values.  nginx 1.31.10, request direction, at the
    configuration of [SpecProxyRequest].

    Three moments are kept apart (docs/iv-v-b.md):

    - assembly, [Assembles]: [ngx_http_proxy_create_request] returned
      NGX_OK and left [u->request_bufs], the header buffer and then the
      client's body buffers.  Which bytes: Verif_pcr_writer.v, from the
      function's contract;
    - an attempt, [try]: a connection is chosen and the request is sent
      from its first byte.  One assembly has none, one, or several;
    - what is written: the bytes that the kernel accepted for an attempt.
      Not what the peer received.

    [Sends A o ts] is the premise MI3-P1 on one connection: its bytes [o]
    are those of its attempts [ts] in order ([sd_order]); an attempt wrote
    a beginning of the assembly it used ([sd_begin]); and there is a later
    attempt only if the earlier ones wrote all of it ([sd_next]).  No C
    proof gives it.

    - [w1]: from the premise, the bytes are whole requests, one after the
      other and none empty, and then at most one that is not finished;
    - [w1_bounds]: the same as intervals of the connection's bytes, which
      the writer alone determines;
    - [next_needed]: without [sd_next] this fails;
    - [UStep]: the sending as a machine, with partial writes, failures,
      retries and connections used again, read from the source and not
      proved of it.  [ustar_sends]: the premise holds of its runs, so the
      premise can be met; [ustar_grows]: later bytes only follow.

    What a request declares about its body is not looked at:
    [length_free] is a run whose Content-Length is not the body's length.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From NginxFV Require Import SpecProxyRequest.
Import ListNotations.
Local Open Scope Z_scope.

(** ** IV171: assembly *)

(** What one call reads: the request line, the header script and lines,
    and the data of the client's body buffers. *)
Record input : Type := Input {
  i_vf : Z -> option (list Z); i_hidden : list (list Z);
  i_m : list Z; i_t : list Z; i_host : list Z; i_es : list hent; i_hs : list hdr;
  i_body : list (list Z) }.

Definition head (i : input) : list Z := request (i_vf i) (i_hidden i) (i_m i) (i_t i) (i_host i) (i_es i) (i_hs i).

(** The data of [u->request_bufs], in order. *)
Definition bufs (i : input) : list (list Z) := head i :: i_body i.

(** The call's result: the buffers, or none (an allocation failed). *)
Inductive Assembles (i : input) : option (list (list Z)) -> Prop :=
  | AsOk : Assembles i (Some (bufs i))
  | AsError : Assembles i None.

Lemma head_nonempty i : head i <> [].
Proof. unfold head, request. destruct (i_m i); discriminate. Qed.

Theorem assembled_nonempty i b : Assembles i (Some b) -> concat b <> [].
Proof.
  intros H. inversion H; subst. cbn [bufs concat]. pose proof (head_nonempty i) as N. destruct (head i); [contradiction|discriminate].
Qed.

(** The requests assembled so far, by a number nginx does not have. *)
Definition asms : Type := nat -> option (list (list Z)).
Definition Made (A : asms) : Prop := forall q b, A q = Some b -> exists i, Assembles i (Some b).
Definition Whole (A : asms) (q : nat) (x : list Z) : Prop := exists b, A q = Some b /\ x = concat b.

Lemma whole_nonempty A q x : Made A -> Whole A q x -> x <> [].
Proof. intros M (b & E & ->). destruct (M _ _ E) as [i H]. exact (assembled_nonempty i b H). Qed.

(** ** IV172: attempts, and the premise on one connection *)

(** The request sent, and the bytes written for it. *)
Definition try : Type := nat * list Z.

Definition Begins (A : asms) (t : try) : Prop := exists y, Whole A (fst t) (snd t ++ y).

Record Sends (A : asms) (o : list Z) (ts : list try) : Prop := mkSends {
  sd_order : o = concat (map snd ts);
  sd_begin : Forall (Begins A) ts;
  sd_next : forall l t l', ts = l ++ t :: l' -> l' <> [] -> Whole A (fst t) (snd t) }.

(** ** IV173: W1 *)

Lemma last_case {X} (l : list X) : l = [] \/ exists l' x, l = l' ++ [x].
Proof. induction l as [|x l _] using rev_ind; [left; reflexivity|right; exists l, x; reflexivity]. Qed.

(** The end of the connection's bytes: nothing, or a request begun and not
    finished. *)
Definition Unfinished (A : asms) (tl : list Z) : Prop := tl = [] \/ exists q y, y <> [] /\ Whole A q (tl ++ y).

Theorem w1 A o ts : Made A -> Sends A o ts -> exists ms tl,
  o = concat (map snd ms) ++ tl /\ Forall (fun m => Whole A (fst m) (snd m) /\ snd m <> []) ms /\ Unfinished A tl /\
  exists l, ts = ms ++ l /\ (length l <= 1)%nat /\ tl = concat (map snd l).
Proof.
  intros M [E B N]. destruct (last_case ts) as [-> | (l & [q x] & ->)].
  - exists [], []. subst o. split; [reflexivity|]. split; [constructor|]. split; [left; reflexivity|]. exists []. auto.
  - assert (F : Forall (fun m => Whole A (fst m) (snd m) /\ snd m <> []) l).
    { apply Forall_forall. intros t I. destruct (in_split _ _ I) as (l1 & l2 & ->).
      assert (W : Whole A (fst t) (snd t)) by (apply (N l1 t (l2 ++ [(q, x)])); [rewrite <- app_assoc; reflexivity|destruct l2; discriminate]).
      split; [exact W|exact (whole_nonempty A _ _ M W)]. }
    apply Forall_app in B as [_ B]. apply Forall_inv in B as [y W]. cbn [fst snd] in W. rewrite map_app, concat_app in E. cbn [map snd concat] in E. rewrite app_nil_r in E.
    destruct y as [|b y].
    + rewrite app_nil_r in W. exists (l ++ [(q, x)]), []. split; [rewrite map_app, concat_app, app_nil_r; cbn; rewrite app_nil_r; exact E|].
      split; [apply Forall_app; split; [exact F|]; constructor; [split; [exact W|exact (whole_nonempty A _ _ M W)]|constructor]|]. split; [left; reflexivity|].
      exists []. rewrite app_nil_r. auto.
    + exists l, x. split; [exact E|]. split; [exact F|]. split; [right; exists q, (b :: y); split; [discriminate|exact W]|]. exists [(q, x)]. cbn. rewrite app_nil_r. auto.
Qed.

(** Where the messages stand in the connection's bytes: the writer's own
    lengths, no reading. *)
Fixpoint bounds (p : nat) (ls : list (list Z)) : list (nat * nat) :=
  match ls with [] => [] | l :: ls => (p, p + length l)%nat :: bounds (p + length l) ls end.

Fixpoint Chained (p : nat) (l : list (nat * nat)) : Prop :=
  match l with [] => True | (a, b) :: l => a = p /\ (a < b)%nat /\ Chained b l end.
Definition reach (p : nat) (l : list (nat * nat)) : nat := last (map snd l) p.
Definition slice (o : list Z) (i : nat * nat) : list Z := firstn (snd i - fst i) (skipn (fst i) o).

Lemma reach_cons p a b l : reach p ((a, b) :: l) = reach b l.
Proof. unfold reach. revert a b. induction l as [|[a' b'] l IH]; intros a b; [reflexivity|]. cbn [map snd] in *. destruct l as [|[a2 b2] l]; [reflexivity|]. exact (IH a b). Qed.

Lemma bounds_ok ls : forall pre tl, Forall (fun l => l <> []) ls -> let o := pre ++ concat ls ++ tl in let bs := bounds (length pre) ls in
  Chained (length pre) bs /\ reach (length pre) bs = length (pre ++ concat ls) /\ map (slice o) bs = ls.
Proof.
  induction ls as [|l ls IH]; intros pre tl F; cbn zeta; cbn [bounds Chained map concat].
  - split; [exact I|]. split; [rewrite app_nil_r; reflexivity|reflexivity].
  - inversion F as [|x y Nl Fl]; subst. specialize (IH (pre ++ l) tl Fl). cbn zeta in IH. rewrite length_app in IH. destruct IH as (C & R & S).
    replace ((pre ++ l) ++ concat ls ++ tl) with (pre ++ (l ++ concat ls) ++ tl) in S by (rewrite <- !app_assoc; reflexivity).
    split; [split; [reflexivity|]; split; [destruct l; [contradiction|cbn; lia]|exact C]|]. rewrite reach_cons.
    split; [rewrite R, <- app_assoc; reflexivity|]. f_equal; [|exact S].
    unfold slice. cbn [fst snd]. replace (length pre + length l - length pre)%nat with (length l) by lia.
    rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite <- app_assoc, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

(** The premise as intervals: consecutive, from 0, none empty, each the
    bytes of one assembly; what is after the last is unfinished. *)
Theorem w1_bounds A o ts : Made A -> Sends A o ts -> exists bs,
  Chained 0 bs /\ (reach 0 bs <= length o)%nat /\ Forall (fun i => exists q, Whole A q (slice o i)) bs /\ Unfinished A (skipn (reach 0 bs) o).
Proof.
  intros M H. destruct (w1 A o ts M H) as (ms & tl & -> & F & U & _).
  assert (Fn : Forall (fun l => l <> []) (map snd ms)) by (apply Forall_map; apply (Forall_impl _ (fun m X => proj2 X) F)).
  destruct (bounds_ok (map snd ms) [] tl Fn) as (C & R & S). cbn [app length] in C, R, S. exists (bounds 0 (map snd ms)).
  split; [exact C|]. rewrite R. split; [rewrite length_app; lia|]. split.
  - assert (Fw : Forall (fun x => exists q, Whole A q x) (map snd ms)) by (apply Forall_map; apply (Forall_impl _ (fun m X => ex_intro _ (fst m) (proj1 X)) F)).
    rewrite <- S in Fw. exact (proj1 (Forall_map _ _ _) Fw).
  - rewrite skipn_app, skipn_all, Nat.sub_diag. exact U.
Qed.

(** When every attempt was written to its end, nothing is left over. *)
Theorem w1_all A o ts : Made A -> Sends A o ts -> Forall (fun t => Whole A (fst t) (snd t)) ts ->
  let bs := bounds 0 (map snd ts) in Chained 0 bs /\ reach 0 bs = length o /\ map (slice o) bs = map snd ts.
Proof.
  intros M [-> _ _] F. cbn zeta. assert (Fn : Forall (fun l => l <> []) (map snd ts)) by (apply Forall_map; apply (Forall_impl _ (fun t W => whole_nonempty A _ _ M W) F)).
  pose proof (bounds_ok (map snd ts) [] [] Fn) as X. cbn zeta in X. rewrite app_nil_r in X. exact X.
Qed.

(** ** IV174: the sending, read from the source

    [ngx_http_upstream_connect], [ngx_http_upstream_send_request],
    [ngx_output_chain], [ngx_chain_writer], [ngx_http_upstream_next],
    [ngx_http_upstream_reinit] and the keepalive module.  This is a
    reading, not a theorem about them. *)

(** [ngx_chain_update_sent]: [n] bytes less at the front of the buffers. *)
Fixpoint sent (n : nat) (b : list (list Z)) : list (list Z) :=
  match b with [] => [] | d :: b' => if (length d <=? n)%nat then sent (n - length d) b' else skipn n d :: b' end.

Lemma sent_concat b : forall n, concat (sent n b) = skipn n (concat b).
Proof.
  induction b as [|d b IH]; intros n; cbn [sent concat]; [rewrite skipn_nil; reflexivity|]. rewrite skipn_app. destruct (Nat.leb_spec (length d) n) as [L|L].
  - rewrite IH, (skipn_all2 d) by lia. reflexivity.
  - cbn [concat]. replace (n - length d)%nat with 0%nat by lia. reflexivity.
Qed.

(** One upstream connection: the bytes the kernel accepted; the attempts;
    the request on it, with the buffers still to be sent; failed. *)
Record conn : Type := Conn { c_out : list Z; c_done : list try; c_cur : option (nat * list Z * list (list Z)); c_dead : bool }.
Definition new_conn : conn := Conn [] [] None false.
Definition tries (c : conn) : list try := c_done c ++ match c_cur c with Some (q, x, _) => [(q, x)] | None => [] end.

Record state : Type := State { s_asms : asms; s_conns : nat -> conn }.
Definition start : state := State (fun _ => None) (fun _ => new_conn).
Definition upd {X} (f : nat -> X) (k : nat) (x : X) : nat -> X := fun j => if Nat.eqb j k then x else f j.

Lemma upd_same {X} (f : nat -> X) k x : upd f k x k = x.
Proof. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma upd_other {X} (f : nat -> X) k x j : j <> k -> upd f k x j = f j.
Proof. intros N. unfold upd. rewrite (proj2 (Nat.eqb_neq _ _) N). reflexivity. Qed.

Inductive UStep (s : state) : state -> Prop :=
  (* create_request returned NGX_OK *)
  | UAssemble q i b : s_asms s q = None -> Assembles i (Some b) -> UStep s (State (upd (s_asms s) q (Some b)) (s_conns s))
  (* an attempt starts, on a new connection or a kept one, at the first byte *)
  | UTry k q b : s_asms s q = Some b -> c_cur (s_conns s k) = None -> c_dead (s_conns s k) = false ->
      UStep s (State (s_asms s) (upd (s_conns s) k (Conn (c_out (s_conns s k)) (c_done (s_conns s k)) (Some (q, [], b)) false)))
  (* the kernel accepts [n] bytes *)
  | UWrite k q x r n : c_cur (s_conns s k) = Some (q, x, r) -> c_dead (s_conns s k) = false -> (0 < n <= length (concat r))%nat ->
      let w := firstn n (concat r) in
      UStep s (State (s_asms s) (upd (s_conns s) k (Conn (c_out (s_conns s k) ++ w) (c_done (s_conns s k)) (Some (q, x ++ w, sent n r)) false)))
  (* all sent and answered: the connection is kept *)
  | UKeep k q x r : c_cur (s_conns s k) = Some (q, x, r) -> c_dead (s_conns s k) = false -> concat r = [] ->
      UStep s (State (s_asms s) (upd (s_conns s) k (Conn (c_out (s_conns s k)) (c_done (s_conns s k) ++ [(q, x)]) None false)))
  (* closed or failed, at any moment; the request may be tried again elsewhere *)
  | UClose k : UStep s (State (s_asms s) (upd (s_conns s) k (Conn (c_out (s_conns s k)) (c_done (s_conns s k)) (c_cur (s_conns s k)) true))).

Inductive UStar : state -> state -> Prop :=
  | US0 s : UStar s s
  | US1 s s1 s2 : UStep s s1 -> UStar s1 s2 -> UStar s s2.

(** What holds of a connection at every moment. *)
Definition ConnInv (A : asms) (c : conn) : Prop :=
  c_out c = concat (map snd (tries c)) /\ Forall (fun t => Whole A (fst t) (snd t)) (c_done c) /\
  match c_cur c with Some (q, x, r) => Whole A q (x ++ concat r) | None => True end.
Definition Inv (s : state) : Prop := Made (s_asms s) /\ forall k, ConnInv (s_asms s) (s_conns s k).

Lemma whole_grows A q b p x : A q = None -> Whole A p x -> Whole (upd A q (Some b)) p x.
Proof. intros N (b' & E & ->). exists b'. split; [|reflexivity]. rewrite upd_other; [exact E|congruence]. Qed.

Lemma inv_step s s' : Inv s -> UStep s s' -> Inv s'.
Proof.
  intros [M I] X. destruct X as [q i b N As|k q b E C D|k q x r n C D L w|k q x r C D E|k]; unfold Inv; cbn [s_asms s_conns] in *.
  - split.
    + intros p b' E. unfold upd in E. destruct (Nat.eqb p q); [injection E as <-; exists i; exact As|exact (M _ _ E)].
    + intros k. destruct (I k) as (O & F & U). split; [exact O|]. split; [exact (Forall_impl _ (fun t => whole_grows _ q b _ _ N) F)|].
      destruct (c_cur (s_conns s k)) as [[[p x] r]|]; [exact (whole_grows _ q b _ _ N U)|exact Logic.I].
  - split; [exact M|]. intros j. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite upd_same|rewrite upd_other by exact Nj; apply I].
    destruct (I k) as (O & F & _). unfold ConnInv, tries in *. cbn [c_out c_done c_cur] in *. rewrite C, app_nil_r in O. split; [|split; [exact F|exists b; auto]].
    rewrite map_app, concat_app. cbn. rewrite app_nil_r. exact O.
  - split; [exact M|]. intros j. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite upd_same|rewrite upd_other by exact Nj; apply I].
    destruct (I k) as (O & F & U). unfold ConnInv, tries in *. cbn [c_out c_done c_cur] in *. rewrite C in O, U. split; [|split; [exact F|]].
    + rewrite O, !map_app, !concat_app. cbn. rewrite !app_nil_r, app_assoc. reflexivity.
    + rewrite sent_concat, <- app_assoc. unfold w. rewrite firstn_skipn. exact U.
  - split; [exact M|]. intros j. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite upd_same|rewrite upd_other by exact Nj; apply I].
    destruct (I k) as (O & F & U). unfold ConnInv, tries in *. cbn [c_out c_done c_cur] in *. rewrite C in O, U. rewrite E, app_nil_r in U. split; [rewrite app_nil_r; exact O|]. split; [|exact Logic.I].
    apply Forall_app. split; [exact F|]. constructor; [exact U|constructor].
  - split; [exact M|]. intros j. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite upd_same; exact (I k)|rewrite upd_other by exact Nj; apply I].
Qed.

Lemma inv_star s s' : UStar s s' -> Inv s -> Inv s'.
Proof. induction 1 as [s|s s1 s2 X _ IH]; intros I; [exact I|]. exact (IH (inv_step s s1 I X)). Qed.

Lemma inv_start : Inv start.
Proof. split; [intros q b E; discriminate E|]. intros k. split; [reflexivity|]. split; [constructor|exact I]. Qed.

(** IV175: every connection of every run meets the premise. *)
Theorem ustar_sends s : UStar start s -> Made (s_asms s) /\ forall k, Sends (s_asms s) (c_out (s_conns s k)) (tries (s_conns s k)).
Proof.
  intros R. destruct (inv_star _ _ R inv_start) as [M I]. split; [exact M|]. intros k. destruct (I k) as (O & F & U). split; [exact O| |].
  - unfold tries. apply Forall_app. split.
    + apply (Forall_impl _ (fun t (W : Whole _ (fst t) (snd t)) => ex_intro (fun y => Whole _ (fst t) (snd t ++ y)) [] (eq_ind_r (Whole _ (fst t)) W (app_nil_r _))) F).
    + destruct (c_cur (s_conns s k)) as [[[q x] r]|]; [|constructor]. constructor; [exists (concat r); exact U|constructor].
  - intros l t l' E N. rewrite Forall_forall in F. apply F. unfold tries in E.
    assert (J : exists l'', c_done (s_conns s k) = l ++ t :: l'').
    { destruct (c_cur (s_conns s k)) as [[[q x] r]|]; [|rewrite app_nil_r in E; exists l'; exact E].
      destruct (last_case l') as [->|(l2 & y & ->)]; [contradiction|]. exists l2.
      rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. exact E. }
    destruct J as [l'' ->]. apply in_elt.
Qed.

(** Bytes written stay, and the attempts that ended stay whole. *)
Lemma ustep_grows s s' k : UStep s s' -> exists more, c_out (s_conns s' k) = c_out (s_conns s k) ++ more.
Proof.
  intros X. destruct X as [q i b N As|j q b E C D|j q x r n C D L w|j q x r C D E|j]; cbn [s_conns]; try (exists []; rewrite app_nil_r; reflexivity);
    destruct (Nat.eq_dec k j) as [->|Nj]; rewrite ?upd_same, ?(upd_other _ _ _ _ Nj); cbn [c_out]; try (exists []; rewrite app_nil_r; reflexivity). exists w. reflexivity.
Qed.

Theorem ustar_grows s s' k : UStar s s' -> exists more, c_out (s_conns s' k) = c_out (s_conns s k) ++ more.
Proof.
  induction 1 as [s|s s1 s2 X _ (m2 & E2)]; [exists []; rewrite app_nil_r; reflexivity|]. destruct (ustep_grows s s1 k X) as [m1 E1].
  exists (m1 ++ m2). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** ** IV176: runs *)

(** The steps as a function, to compute runs. *)
Inductive op : Type := OAssemble (q : nat) (i : input) | OTry (k q : nat) | OWrite (k n : nat) | OKeep (k : nat) | OClose (k : nat).

Definition exec1 (s : state) (o : op) : option state :=
  match o with
  | OAssemble q i => match s_asms s q with None => Some (State (upd (s_asms s) q (Some (bufs i))) (s_conns s)) | Some _ => None end
  | OTry k q => let c := s_conns s k in
      match s_asms s q, c_cur c, c_dead c with
      | Some b, None, false => Some (State (s_asms s) (upd (s_conns s) k (Conn (c_out c) (c_done c) (Some (q, [], b)) false)))
      | _, _, _ => None
      end
  | OWrite k n => let c := s_conns s k in
      match c_cur c, c_dead c with
      | Some (q, x, r), false =>
          if ((0 <? n) && (n <=? length (concat r)))%nat
          then Some (State (s_asms s) (upd (s_conns s) k (Conn (c_out c ++ firstn n (concat r)) (c_done c) (Some (q, x ++ firstn n (concat r), sent n r)) false)))
          else None
      | _, _ => None
      end
  | OKeep k => let c := s_conns s k in
      match c_cur c, c_dead c with
      | Some (q, x, r), false => match concat r with [] => Some (State (s_asms s) (upd (s_conns s) k (Conn (c_out c) (c_done c ++ [(q, x)]) None false))) | _ => None end
      | _, _ => None
      end
  | OClose k => let c := s_conns s k in Some (State (s_asms s) (upd (s_conns s) k (Conn (c_out c) (c_done c) (c_cur c) true)))
  end.

Fixpoint exec (s : state) (l : list op) : option state :=
  match l with [] => Some s | o :: l => match exec1 s o with Some s1 => exec s1 l | None => None end end.

Lemma exec1_step s o s' : exec1 s o = Some s' -> UStep s s'.
Proof.
  destruct o as [q i|k q|k n|k|k]; cbn [exec1]; intros E.
  - destruct (s_asms s q) eqn:N; [discriminate|]. injection E as <-. exact (UAssemble s q i _ N (AsOk i)).
  - destruct (s_asms s q) as [b|] eqn:Q; [|discriminate]. destruct (c_cur (s_conns s k)) eqn:C; [discriminate|]. destruct (c_dead (s_conns s k)) eqn:D; [discriminate|].
    injection E as <-. exact (UTry s k q b Q C D).
  - destruct (c_cur (s_conns s k)) as [[[q x] r]|] eqn:C; [|discriminate]. destruct (c_dead (s_conns s k)) eqn:D; [discriminate|].
    destruct (_ && _)%nat eqn:L; [|discriminate]. injection E as <-. apply andb_true_iff in L as [L1 L2]. apply Nat.ltb_lt in L1. apply Nat.leb_le in L2.
    exact (UWrite s k q x r n C D (conj L1 L2)).
  - destruct (c_cur (s_conns s k)) as [[[q x] r]|] eqn:C; [|discriminate]. destruct (c_dead (s_conns s k)) eqn:D; [discriminate|]. destruct (concat r) eqn:R; [|discriminate].
    injection E as <-. exact (UKeep s k q x r C D R).
  - injection E as <-. exact (UClose s k).
Qed.

Lemma exec_star l : forall s s', exec s l = Some s' -> UStar s s'.
Proof.
  induction l as [|o l IH]; intros s s' E; cbn [exec] in E; [injection E as <-; constructor|].
  destruct (exec1 s o) as [s1|] eqn:X; [|discriminate]. exact (US1 _ _ _ (exec1_step _ _ _ X) (IH _ _ E)).
Qed.

(** ["POST /p HTTP/1.1"], [Host: a], the default script, no other line. *)
Definition ex_in (cl : Z) (body : list (list Z)) : input :=
  Input (proxy_vf 0 1 cl false) default_hidden [80; 79; 83; 84] [47; 112] [97] (default_entries 0 1) [] body.
Definition ex_a : input := ex_in 5 [[104; 101]; [108; 108; 111]].
Definition ex_b : input := ex_in 2 [[104; 105]].
Definition out (l : list op) (k : nat) : option (list Z * list nat) := option_map (fun s => (c_out (s_conns s k), map fst (tries (s_conns s k)))) (exec start l).
Definition bytes (i : input) : list Z := concat (bufs i).

(** Two requests on one kept connection; the first is written in three
    parts, one across the end of the header buffer and one across two body
    buffers. *)
Theorem in_parts : bytes ex_a = head ex_a ++ [104; 101; 108; 108; 111] /\
  let h := length (head ex_a) in
  out [OAssemble 0 ex_a; OAssemble 1 ex_b; OTry 7 0; OWrite 7 10; OWrite 7 (h - 9); OWrite 7 4; OKeep 7; OTry 7 1; OWrite 7 (length (bytes ex_b))] 7
  = Some (bytes ex_a ++ bytes ex_b, [0%nat; 1%nat]).
Proof. split; vm_compute; reflexivity. Qed.

(** Half written when the first connection failed; whole on the second. *)
Theorem retried : let l := [OAssemble 0 ex_a; OTry 0 0; OWrite 0 20; OClose 0; OTry 1 0; OWrite 1 (length (bytes ex_a))] in
  out l 0 = Some (firstn 20 (bytes ex_a), [0%nat]) /\ out l 1 = Some (bytes ex_a, [0%nat]).
Proof. split; vm_compute; reflexivity. Qed.

(** Whole on both: the first failed while the response was awaited. *)
Theorem twice : let n := length (bytes ex_a) in let l := [OAssemble 0 ex_a; OTry 0 0; OWrite 0 n; OClose 0; OTry 1 0; OWrite 1 n] in
  out l 0 = Some (bytes ex_a, [0%nat]) /\ out l 1 = Some (bytes ex_a, [0%nat]).
Proof. split; vm_compute; reflexivity. Qed.

(** Assembled and never written: no attempt, or an attempt that wrote
    nothing. *)
Theorem unsent : out [OAssemble 0 ex_a] 0 = Some ([], []) /\ out [OAssemble 0 ex_a; OTry 0 0; OClose 0] 0 = Some ([], [0%nat]).
Proof. split; vm_compute; reflexivity. Qed.

(** ** IV177: what W1 does not say, and what it needs *)

(** A request that declares five bytes of body and has two.  Assembly does
    not compare them, so W1 holds of it and says nothing of the length. *)
Definition ex_short : input := ex_in 5 [[104; 105]].
Theorem length_free : head ex_short = head ex_a /\ out [OAssemble 0 ex_short; OTry 0 0; OWrite 0 (length (bytes ex_short)); OKeep 0] 0 = Some (bytes ex_short, [0%nat]) /\
  length (bytes ex_short) = (length (head ex_short) + 2)%nat.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Without the third part of the premise, a request that follows an
    unfinished one leaves bytes that are not whole requests and a
    beginning of one. *)
Definition only_a : asms := fun q => match q with O => Some (bufs ex_a) | _ => None end.
Theorem next_needed : let ts := [(0%nat, [80]); (0%nat, bytes ex_a)] in let o := concat (map snd ts) in
  Made only_a /\ Forall (Begins only_a) ts /\
  ~ exists ms tl, o = concat (map snd ms) ++ tl /\ Forall (fun m => Whole only_a (fst m) (snd m)) ms /\ Unfinished only_a tl.
Proof.
  cbn zeta. split; [intros [|q] b E; [injection E as <-; exists ex_a; constructor|discriminate E]|]. split.
  - constructor; [exists (tl (bytes ex_a)); exists (bufs ex_a); split; [reflexivity|vm_compute; reflexivity]|]. constructor; [exists []; exists (bufs ex_a); split; [reflexivity|apply app_nil_r]|constructor].
  - assert (O : forall q x, Whole only_a q x -> x = bytes ex_a) by (intros [|q] x (b & E & ->); [injection E as <-; reflexivity|discriminate E]).
    assert (Hd : exists r, bytes ex_a = 80 :: 79 :: r) by (eexists; vm_compute; reflexivity). destruct Hd as [r Hd].
    intros (ms & tl & E & F & U). cbn [map snd concat] in E. rewrite app_nil_r in E. destruct ms as [|[q x] ms].
    + cbn [map concat app] in E. subst tl. destruct U as [U|(q & y & _ & W)]; [discriminate U|]. pose proof (O _ _ W) as X. rewrite Hd in X. discriminate X.
    + inversion F as [|m l W _]; subst. pose proof (O _ _ W) as X. cbn [fst snd] in X. cbn [map snd concat] in E. rewrite X, Hd in E. discriminate E.
Qed.
