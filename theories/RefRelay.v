(** The proxy as one execution.  The controller below reads the downstream
    connection, opens one upstream connection for each request, writes the
    request there, relays what comes back, answers itself where it must,
    and decides when the downstream connection goes on.  The program
    outside only moves octets, opens sockets and closes them.

    [relays] is the relation: one downstream connection, all the upstream
    connections of its life, and the record of where each response comes
    from.  Every step is a step of HF's server or of HF's client, and in
    every state each request sent upstream is a forwarding of one received
    ([FwdReq]), and each response sent downstream either is the proxy's own
    or a forwarding of one read from the connection that carried that very
    request ([FwdResp]).  [upstream_aligned] is this in the terms of
    [HFInterleave]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RefLife RefOutbound RefTransport HFProxy HFRoles HFExpectConn HFInterleave RefProxy.
From Stdlib Require Import Sorting.Permutation.
Import ListNotations.

(** ** The controller *)
Inductive phase :=
| Listening
| Calling (q : request) (u tail : bytes) (last : bool)
| Asking (q : request) (u tail : bytes) (last : bool)
| Hearing (q : request) (tail : bytes) (last : bool) (e : ending) (x : bytes)
| Finishing.
Record relay := mkRelay { r_down : bytes; r_dend : ending; r_out : bytes; r_phase : phase }.
Inductive order := Dial | WriteDown (w : bytes) | WriteUp (w : bytes) | ReadDown | ReadUp | Release | Proceed | Done.
Inductive report :=
| Connected | Unreachable | SentDown (n : nat) | SentUp (n : nat)
| FromDown (y : bytes) | DownEnds (e : ending) | FromUp (y : bytes) | UpEnds (e : ending).

Definition relay_open := mkRelay [] EOpen [] Listening.
Definition relay_next r : order * relay :=
  let say w p := mkRelay (r_down r) (r_dend r) w p in
  match r_out r with
  | _ :: _ => (WriteDown (r_out r), r)
  | [] =>
    match r_phase r with
    | Finishing => (Done, r)
    | Calling _ _ _ _ => (Dial, r)
    | Asking q u tail last =>
        match u with [] => (Proceed, say [] (Hearing q tail last EOpen [])) | _ => (WriteUp u, r) end
    | Hearing q tail last e x =>
        match proxy_out q last e x with
        | MoreUp => (ReadUp, r)
        | FailedUp => (Release, say (unavailable q) Finishing)
        | Deliver w z true => (Proceed, say w (Hearing q tail last e z))
        | Deliver w _ false => (Release, mkRelay tail (r_dend r) w (if last then Finishing else Listening))
        end
    | Listening =>
        match proxy_in (r_dend r) (r_down r) with
        | EndDown => (Proceed, say [] Finishing)
        | Local w => (Proceed, say w Finishing)
        | MoreDown => match proxy_early (r_down r) with
            | Some w => (Proceed, say w Finishing) | None => (ReadDown, r) end
        | Forward q u tail last => (Proceed, say [] (Calling q u tail last))
        end
    end
  end.
Definition relay_did r (o : report) : relay :=
  let phase p := mkRelay (r_down r) (r_dend r) (r_out r) p in
  match o, r_phase r with
  | SentDown n, _ => mkRelay (r_down r) (r_dend r) (skipn n (r_out r)) (r_phase r)
  | FromDown y, Listening => match r_dend r with EOpen => mkRelay (r_down r ++ y) EOpen (r_out r) Listening | _ => r end
  | DownEnds e, Listening => match r_dend r, e with EOpen, (EFin | ELost) => mkRelay (r_down r) e (r_out r) Listening | _, _ => r end
  | Connected, Calling q u t l => phase (Asking q u t l)
  | Unreachable, Calling q _ t l => phase (Hearing q t l ELost [])
  | SentUp n, Asking q u t l => phase (Asking q (skipn n u) t l)
  | UpEnds _, Asking q _ t l => phase (Hearing q t l ELost [])
  | FromUp y, Hearing q t l EOpen x => phase (Hearing q t l EOpen (x ++ y))
  | UpEnds e, Hearing q t l EOpen x => phase (Hearing q t l e x)
  | _, _ => r
  end.

(** ** The execution relation *)
Definition hop := mkScfg true true no_limits Should (fun _ => False).
Definition upc := mkCcfg RoleProxy true Should.
(** [w_ups]: each upstream connection with the number of the request it was
    opened for.  [w_org i h]: where the [h]-th response to request [i]
    comes from: a response read from an upstream connection, or none. *)
Record world := mkWorld { w_srv : sconn; w_past : list sconn; w_ups : list (nat * cconn); w_org : nat -> nat -> option (nat * nat) }.
Definition here w := Pt cfresh (w_srv w) (w_past w).
Definition seen w i q := observed (here w) i q.
Definition said_at s i h r := exists g, nth_error (vgroups s) i = Some g /\ nth_error g h = Some r.
Definition own_answer r :=
  (exists m st, In st [403;417;501;502] /\ r = reject_response m st) \/
  (exists st, In st [400;501;505] /\ r = bare_answer st).

Record Linked w : Prop := {
  lk_requests : forall c i k, nth_error (w_ups w) c = Some (i,k) ->
    c_sent k = [] \/ exists q q', c_sent k = [q'] /\ seen w i q /\ FwdReq Should gateway q q';
  lk_replies : forall i h r, said_at (w_srv w) i h r ->
    match w_org w i h with
    | None => own_answer r
    | Some (c,n) => exists k q q' u, nth_error (w_ups w) c = Some (i,k) /\ seen w i q /\ c_sent k = [q'] /\
        nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r /\ FwdReq Should gateway q q'
    end;
  (* each request is sent upstream at most once *)
  lk_once : NoDup (map fst (w_ups w)) }.

Inductive relays : world -> Prop :=
| RL_start : relays (mkWorld sfresh [] [] (fun _ _ => None))
| RL_down w s' org : relays w -> SStep hop (w_srv w) s' ->
    (forall i h r, said_at (w_srv w) i h r -> org i h = w_org w i h) ->
    Linked (mkWorld s' (w_srv w :: w_past w) (w_ups w) org) -> relays (mkWorld s' (w_srv w :: w_past w) (w_ups w) org)
| RL_open w i : relays w ->
    Linked (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w)) ->
    relays (mkWorld (w_srv w) (w_past w) (w_ups w ++ [(i,cfresh)]) (w_org w))
| RL_up w l i k k' m : relays w -> w_ups w = l ++ (i,k) :: m -> KStep upc k k' ->
    Linked (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)) ->
    relays (mkWorld (w_srv w) (w_past w) (l ++ (i,k') :: m) (w_org w)).

Lemma linked_start : Linked (mkWorld sfresh [] [] (fun _ _ => None)).
Proof.
  constructor; cbn.
  - intros [|c]; discriminate.
  - intros i h r (g & G & _). destruct i; discriminate.
  - constructor.
Qed.
Theorem relays_linked w : relays w -> Linked w.
Proof. destruct 1; try assumption. apply linked_start. Qed.
Theorem relays_down w : relays w -> SRun hop sfresh (w_srv w).
Proof. induction 1; try assumption; [constructor|]. eapply SR_step; eassumption. Qed.
Lemma nth_lt {A} (l : list A) n a : nth_error l n = Some a -> n < length l.
Proof. intros H. apply nth_error_Some. congruence. Qed.
Lemma nth_swap {A} (l m : list A) x y c z : nth_error (l ++ y :: m) c = Some z ->
  (c = length l /\ z = y) \/ (c <> length l /\ nth_error (l ++ x :: m) c = Some z).
Proof.
  intros N. destruct (Nat.lt_trichotomy c (length l)) as [L|[->|L]].
  - right. split; [lia|]. rewrite nth_error_app1 in * by exact L. exact N.
  - left. rewrite nth_error_app2, Nat.sub_diag in N by reflexivity. injection N as <-. auto.
  - right. split; [lia|]. rewrite nth_error_app2 in * by lia. destruct (c - length l) eqn:E; [lia|]. exact N.
Qed.
Theorem relays_up w : relays w -> forall c i k, nth_error (w_ups w) c = Some (i,k) -> KRun upc cfresh k.
Proof.
  induction 1 as [|w s' org R IH S E L|w j R IH L|w l j k0 k' m R IH E S L]; cbn [w_ups] in *; intros c i k N.
  - destruct c; discriminate.
  - eauto.
  - apply nth_error_In, in_app_iff in N as [N|[N|[]]]; [apply In_nth_error in N as [c' N]; eauto|]. injection N as <- <-. constructor.
  - destruct (nth_swap _ _ (j,k0) _ _ _ N) as [[-> D]|[_ N']]; [|rewrite <- E in N'; eauto].
    injection D as -> ->. eapply KR_step; [|exact S]. apply (IH (length l) j). rewrite E, nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
Qed.

(** ** Steps that keep the record *)
Definition past_ok (P : request -> Prop) n past :=
  forall s, In s past -> length (s_log s) < n \/ (length (s_log s) = n /\ forall q, s_mode s = Bodying q -> P q).
Lemma seen_same s s' past ups ups' org org' i q : s_log s' = s_log s ->
  seen (mkWorld s past ups org) i q -> seen (mkWorld s' (s :: past) ups' org') i q.
Proof.
  intros E [N|(I & t & J & T)]; unfold seen, observed, here, history in *; cbn [writer HFInterleave.past w_srv w_past] in *; rewrite E; [left; exact N|right].
  split; [exact I|]. exists t. split; [right; exact J|exact T].
Qed.
Lemma seen_take s s' past ups ups' org org' i q q0 : s_log s' = s_log s ++ [Took q0] ->
  past_ok (eq q0) (length (s_log s)) (s :: past) ->
  seen (mkWorld s past ups org) i q -> seen (mkWorld s' (s :: past) ups' org') i q.
Proof.
  intros E P [N|(I & t & J & T & M)]; unfold seen, observed, here, history in *; cbn [writer HFInterleave.past w_srv w_past] in *; rewrite E; left.
  - rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
  - destruct (P t J) as [L|[_ B]]; [lia|]. rewrite <- (B q M), I, nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
Qed.

Section Down.
Variables (s s' : sconn) (past : list sconn) (ups : list (nat * cconn)) (org : nat -> nat -> option (nat * nat)).
Let w := mkWorld s past ups org.
Hypothesis R : relays w.
Hypothesis S : SStep hop s s'.
Hypothesis Sn : forall org' i q, seen w i q -> seen (mkWorld s' (s :: past) ups org') i q.

Lemma down_quiet : vgroups s' = vgroups s -> relays (mkWorld s' (s :: past) ups org).
Proof.
  intros V. destruct (relays_linked _ R) as [A B C]. apply (RL_down w); [exact R|exact S|reflexivity|].
  assert (E : forall i h r, said_at s' i h r -> said_at s i h r) by (unfold said_at; rewrite V; auto).
  constructor; cbn [w_srv w_past w_ups w_org].
  - intros c i k N. destruct (A c i k N) as [Z|(q & q' & Z & O & F)]; [auto|right]. exists q,q'. split; [exact Z|]. split; [now apply Sn|exact F].
  - intros i h r H. specialize (B i h r (E _ _ _ H)). cbn [w w_ups w_org] in B. destruct (org i h) as [[c n]|]; [|exact B].
    destruct B as (k & q & q' & u & N & O & F). exists k,q,q',u. split; [exact N|]. split; [now apply Sn|exact F].
  - exact C.
Qed.

Definition put i h src : nat -> nat -> option (nat * nat) := fun i' h' => if (i' =? i) && (h' =? h) then src else org i' h'.
Definition sourced past' i src r :=
  match src with
  | None => own_answer r
  | Some (c,n) => exists k q q' u, nth_error ups c = Some (i,k) /\ seen (mkWorld s' past' ups org) i q /\ c_sent k = [q'] /\
      nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r /\ FwdReq Should gateway q q'
  end.
Lemma down_says g pre r src :
  vgroups s = g ++ (match pre with [] => [] | _ => [map fst pre] end) ->
  vgroups s' = g ++ [map (@fst response bytes) pre ++ [r]] -> sourced (s :: past) (length g) src r ->
  relays (mkWorld s' (s :: past) ups (put (length g) (length pre) src)).
Proof.
  intros V V' Src. destruct (relays_linked _ R) as [A B C].
  assert (Nw : forall r0, ~ said_at s (length g) (length pre) r0).
  { intros r0 (g0 & G & H). rewrite V, nth_error_app2, Nat.sub_diag in G by reflexivity.
    destruct pre as [|p pre]; [discriminate|]. injection G as <-. apply nth_lt in H. cbn in H; rewrite length_map in H; lia. }
  assert (E : forall i h r0, said_at s' i h r0 -> (said_at s i h r0 /\ (i <> length g \/ h <> length pre)) \/ (i = length g /\ h = length pre /\ r0 = r)).
  { intros i h r0 (g0 & G & H). rewrite V' in G. destruct (Nat.lt_trichotomy i (length g)) as [L|[->|L]].
    - left. split; [|left; lia]. exists g0. rewrite V. rewrite nth_error_app1 in * by exact L. auto.
    - rewrite nth_error_app2, Nat.sub_diag in G by reflexivity. injection G as <-.
      destruct (Nat.lt_trichotomy h (length pre)) as [L|[->|L]].
      + left. split; [|right; lia]. rewrite nth_error_app1 in H by (rewrite length_map; exact L). exists (map fst pre). split; [|exact H].
        rewrite V, nth_error_app2, Nat.sub_diag by reflexivity. destruct pre; [cbn in L; lia|reflexivity].
      + right. rewrite nth_error_app2, length_map, Nat.sub_diag in H by (rewrite length_map; reflexivity). injection H as <-. auto.
      + exfalso. apply nth_lt in H. rewrite length_app, length_map in H. cbn in H. lia.
    - exfalso. apply nth_lt in G. rewrite length_app in G. cbn in G. lia. }
  assert (Pt : forall i h, (i <> length g \/ h <> length pre) -> put (length g) (length pre) src i h = org i h).
  { intros i h D. unfold put. destruct (Nat.eqb_spec i (length g)), (Nat.eqb_spec h (length pre)); cbn; try reflexivity. destruct D; contradiction. }
  apply (RL_down w); [exact R|exact S| |].
  - intros i h r0 H. cbn [w w_srv w_org] in *. apply Pt. destruct (Nat.eq_dec i (length g)) as [->|]; [|auto]. destruct (Nat.eq_dec h (length pre)) as [->|]; [destruct (Nw _ H)|auto].
  - constructor; cbn [w_srv w_past w_ups w_org].
    + intros c i k N. destruct (A c i k N) as [Z|(q & q' & Z & O & F)]; [auto|right]. exists q,q'. split; [exact Z|]. split; [now apply Sn|exact F].
    + intros i h r0 H. destruct (E _ _ _ H) as [[H0 D]|(-> & -> & ->)].
      * rewrite (Pt _ _ D). specialize (B i h r0 H0). cbn [w w_ups w_org] in B. destruct (org i h) as [[c n]|]; [|exact B].
        destruct B as (k & q & q' & u & N & O & F). exists k,q,q',u. split; [exact N|]. split; [now apply Sn|exact F].
      * unfold put. rewrite !Nat.eqb_refl. exact Src.
    + exact C.
Qed.
End Down.

Lemma up_same s past l i k k' org : relays (mkWorld s past (l ++ [(i,k)]) org) -> KStep upc k k' ->
  c_sent k' = c_sent k -> (exists new, c_got k' = c_got k ++ new) -> relays (mkWorld s past (l ++ [(i,k')]) org).
Proof.
  intros R S Es [new Eg]. destruct (relays_linked _ R) as [A B C]. cbn [w_srv w_past w_ups w_org] in *.
  apply (RL_up _ l i k k' [] R eq_refl S). constructor; cbn [w_srv w_past w_ups w_org].
  - intros c j k0 N. destruct (nth_swap _ _ (i,k) _ _ _ N) as [[-> D]|[_ N']]; [|exact (A c j k0 N')].
    injection D as -> ->. rewrite Es. apply (A (length l) i k). rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity.
  - intros j h r H. specialize (B j h r H). destruct (org j h) as [[c n]|]; [|exact B].
    destruct B as (k0 & q & q' & u & N & O & Z & G & F).
    destruct (nth_swap _ _ (i,k') _ _ _ N) as [[-> D]|[_ N']]; [|exists k0,q,q',u; auto 6].
    injection D as -> ->. exists k',q,q',u. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
    split; [exact O|]. split; [congruence|]. split; [|exact F]. rewrite Eg, nth_error_app1; [exact G|]. apply nth_error_Some. congruence.
  - rewrite map_app in *. exact C.
Qed.
Lemma up_begin s past l i org q q' u c : relays (mkWorld s past l org) -> ~ In i (map fst l) ->
  seen (mkWorld s past l org) i q -> FwdReq Should gateway q q' -> ReqOctets strict u q' c ->
  relays (mkWorld s past (l ++ [(i,mkCconn [] [] EOpen [q'] [q'] [] [] u (if says_close (req_fields q') then MQuiet else MSend))]) org).
Proof.
  intros R N O F U. pose proof (relays_linked _ R) as [A B C]. cbn [w_srv w_past w_ups w_org] in *.
  assert (Nd : NoDup (map (@fst nat cconn) (l ++ [(i,cfresh)]))).
  { rewrite map_app. cbn [map fst]. apply (Permutation_NoDup (Permutation_cons_append (map fst l) i)). now constructor. }
  assert (B' : forall k0, forall j h r, said_at s j h r -> match org j h with
    | None => own_answer r
    | Some (c0,n) => exists k p p' u0, nth_error (l ++ [(i,k0)]) c0 = Some (j,k) /\ seen (mkWorld s past (l ++ [(i,k0)]) org) j p /\ c_sent k = [p'] /\
        nth_error (c_got k) n = Some (0,u0) /\ FwdResp Should gateway (req_method p) u0 r /\ FwdReq Should gateway p p' end).
  { intros k0 j h r H. specialize (B j h r H). destruct (org j h) as [[c0 n]|]; [|exact B].
    destruct B as (k & p & p' & u0 & N0 & O0 & X). exists k,p,p',u0. split; [|split; [exact O0|exact X]].
    rewrite nth_error_app1; [exact N0|]. apply nth_error_Some. congruence. }
  assert (R1 : relays (mkWorld s past (l ++ [(i,cfresh)]) org)).
  { apply (RL_open _ i R). constructor; cbn [w_srv w_past w_ups w_org]; [|apply B'|exact Nd].
    intros c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (A c1 j k H)|].
    injection H as <- <-. left. reflexivity. }
  assert (K : KStep upc cfresh (mkCconn [] [] EOpen [q'] [q'] [] [] u (if says_close (req_fields q') then MQuiet else MSend))).
  { apply (K_start upc cfresh q' u c eq_refl eq_refl eq_refl U); [intros D; discriminate|reflexivity]. }
  apply (RL_up _ l i cfresh _ [] R1 eq_refl K). constructor; cbn [w_srv w_past w_ups w_org]; [|apply B'|rewrite map_app in *; exact Nd].
  intros c0 j k H. apply nth_error_In, in_app_iff in H as [H|[H|[]]]; [apply In_nth_error in H as [c1 H]; exact (A c1 j k H)|].
  injection H as <- <-. right. exists q,q'. auto.
Qed.

(** ** The downstream connection *)
Definition idle a x e l g o w := mkSconn a x e l Reading false (length l) g o w WOpen [].
Definition busy a x e l g o w q p := mkSconn a x e l (Bodying q) false (length l) g o w WOpen p.
Definition good_pre m (p : list (response * bytes)) := Forall (fun e =>
  RspOctets rstrict m (snd e) (fst e) CKeep /\ interim (rsp_status (fst e)) = true /\ says_close (rsp_fields (fst e)) = false) p.
Lemma good_final m p : good_pre m p -> pre_final p = false.
Proof. unfold pre_final. induction 1 as [|e p (_ & I & _) _ IH]; [reflexivity|]. cbn [existsb]. now rewrite I. Qed.
Lemma good_wrote m up p r w k : good_pre m p -> RspOctets rstrict m w r k -> interim (rsp_status r) = false ->
  (rsp_status r = 101 -> up = true) -> Wrote m up (map fst p ++ [r]) (pre_text p ++ w) false k.
Proof.
  intros G W I J. induction G as [|[r0 t] p (O & N & C) _ IH]; [now apply W_final|].
  cbn [map fst List.app]. unfold pre_text in *. cbn [map concat snd]. rewrite <- app_assoc. eapply W_interim; eassumption.
Qed.

Lemma answer_step a x e l en md due g o pre r w k (cl : bool) :
  Replied en (map fst pre ++ [r]) (pre_text pre ++ w) k -> k <> CTunnel -> (k = CClose -> cl = true) -> (due = true -> cl = true) ->
  (cl = true -> says_close (rsp_fields r) = true) -> pre_final pre = false ->
  SStep hop (mkSconn a x e (l ++ [en]) md due (length l) g o [] WOpen pre)
    (mkSconn a x e (l ++ [en]) (if cl then Halted else md) due (S (length l)) (g ++ [map fst pre ++ [r]]) o w (if cl then WLast else WOpen) []).
Proof.
  intros Rp T C D Sc P.
  apply (W_answer hop (mkSconn a x e (l ++ [en]) md due (length l) g o [] WOpen pre) en [r] w k cl eq_refl eq_refl (idx l en) Rp T C);
    cbn [s_due s_pre].
  - intros E _. auto.
  - intros _ E. destruct cl; [|discriminate]. rewrite last_last. auto.
  - discriminate.
  - rewrite P. discriminate.
Qed.

Lemma vg_idle a x e l g o w : vgroups (idle a x e l g o w) = g ++ [].
Proof. reflexivity. Qed.

Section Answering.
Variables (a x : bytes) (e : ending) (l : list entry) (g : list (list response)) (o : bytes) (past : list sconn) (ups : list (nat * cconn)) (org : nat -> nat -> option (nat * nat)).
Hypothesis Lg : length g = length l.

(** The whole request is taken and answered. *)
Lemma answer_taken s q z c pre r w (cl : bool) src :
  relays (mkWorld s past ups org) ->
  (s = idle a x e l g o [] /\ pre = [] /\ past_ok (fun _ => False) (length l) past \/ s = busy a x e l g o [] q pre /\ past_ok (eq q) (length l) past) ->
  Req lenient_req x q z c -> (cl = false -> MayGoOn true q c) -> good_pre (req_method q) pre ->
  RspOctets rstrict (req_method q) w r (if cl then CClose else CKeep) -> says_close (rsp_fields r) = cl ->
  interim (rsp_status r) = false -> rsp_status r <> 101 ->
  (forall s' past', (forall i p, seen (mkWorld s past ups org) i p -> seen (mkWorld s' past' ups org) i p) -> seen (mkWorld s' past' ups org) (length l) q -> sourced s' ups org past' (length l) src r) ->
  exists past' org', relays (mkWorld (if cl then mkSconn a z e (l ++ [Took q]) Halted true (S (length l)) (g ++ [map fst pre ++ [r]]) o w WLast []
     else idle a z e (l ++ [Took q]) (g ++ [map fst pre ++ [r]]) o w) past' ups org') /\ past_ok (fun _ => False) (length (l ++ [Took q])) past'.
Proof.
  intros R Sh Rq Go Gp Oc Sc I J Src.
  set (md := if cl then Halted else Reading).
  set (t := mkSconn a z e (l ++ [Took q]) md cl (length l) g o [] WOpen pre).
  assert (Md : md = Halted \/ (md = Reading /\ MayGoOn true q c)) by (unfold md; destruct cl; auto).
  assert (T : SStep hop s t).
  { assert (En : Ends hop e x (Took q) md cl).
    { apply E_took; [intros N; destruct cl; [reflexivity|]; exfalso; apply N; exact (proj2 (Go eq_refl))|unfold md; intros ->; reflexivity]. }
    destruct Sh as [(-> & -> & _)|(-> & _)].
    - apply (W_take hop (idle a x e l g o []) (Took q) md z cl eq_refl); [exact (R1_take _ _ _ _ _ _ _ _ Rq Md)|exact En].
    - apply (W_take hop (busy a x e l g o [] q pre) (Took q) md z cl eq_refl); [exact (R1_rest _ _ _ _ _ _ _ _ Rq Md)|exact En]. }
  assert (Ls : s_log s = l) by (destruct Sh as [(-> & _)|(-> & _)]; reflexivity).
  assert (P0 : past_ok (eq q) (length l) (s :: past)).
  { intros s0 [<-|H].
    - right. rewrite Ls. split; [reflexivity|]. destruct Sh as [(-> & _)|(-> & _)]; [discriminate|]. intros q0 E. now injection E.
    - destruct Sh as [(_ & _ & P)|(_ & P)]; destruct (P s0 H) as [L|[L M]]; auto. right. split; [exact L|]. intros q0 E. destruct (M q0 E). }
  assert (Vs : vgroups t = vgroups s) by (destruct Sh as [(-> & -> & _)|(-> & _)]; reflexivity).
  assert (S1 : forall org' i p, seen (mkWorld s past ups org) i p -> seen (mkWorld t (s :: past) ups org') i p).
  { intros org' i p. apply (seen_take s t past ups ups org org' i p q); rewrite Ls; [reflexivity|exact P0]. }
  assert (R1 : relays (mkWorld t (s :: past) ups org)) by (apply (down_quiet s t past ups org R T S1 Vs)).
  set (u := mkSconn a z e (l ++ [Took q]) (if cl then Halted else md) cl (S (length l)) (g ++ [map fst pre ++ [r]]) o w (if cl then WLast else WOpen) []).
  assert (U : SStep hop t u).
  { apply (answer_step a z e l (Took q) md cl g o pre r w (if cl then CClose else CKeep) cl).
    - exists false. apply good_wrote; [exact Gp|exact Oc|exact I|intros E; contradiction].
    - destruct cl; discriminate.
    - destruct cl; [reflexivity|discriminate].
    - auto.
    - congruence.
    - exact (good_final _ _ Gp). }
  assert (S2 : forall org' i p, seen (mkWorld t (s :: past) ups org) i p -> seen (mkWorld u (t :: s :: past) ups org') i p)
    by (intros org' i p; now apply seen_same).
  assert (Now : seen (mkWorld u (t :: s :: past) ups org) (length l) q).
  { left. cbn. rewrite nth_error_app2, Nat.sub_diag by reflexivity. reflexivity. }
  assert (R2 : relays (mkWorld u (t :: s :: past) ups (put org (length g) (length pre) src))).
  { apply (down_says t u (s :: past) ups org R1 U S2 g pre r src).
    - unfold t, vgroups. cbn [s_said s_pre]. now destruct pre.
    - unfold u, vgroups. cbn [s_said s_pre]. apply app_nil_r.
    - rewrite Lg. apply Src; [|exact Now]. intros i p H. apply S2, S1, H. }
  exists (t :: s :: past), (put org (length g) (length pre) src). split.
  - unfold u, md in R2. destruct cl; [exact R2|]. unfold idle. rewrite length_app. cbn [length]. rewrite Nat.add_1_r. exact R2.
  - intros s0 [<-|H]; [right; split; [reflexivity|]; unfold t, md; cbn [s_mode]; destruct cl; discriminate|].
    rewrite length_app. cbn [length]. destruct (P0 s0 H) as [L|[L _]]; left; lia.
Qed.

(** A message that is refused. *)
Lemma answer_refused st : relays (mkWorld (idle a x e l g o []) past ups org) -> past_ok (fun _ => False) (length l) past ->
  server_says RefCore.reader e x = SRefuse (Some st) ->
  exists w', relays w' /\ s_left (w_srv w') = rser (bare_answer st) /\ s_write (w_srv w') = WLast.
Proof.
  intros R P E. set (s := idle a x e l g o []) in *.
  destruct (answers_for x) as (m & M). pose proof (server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as H.
  rewrite E in H. destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-.
  assert (B : ReqBegun Should x).
  { destruct (begun_dec Should x) as [D|[->|[_ ->]]]; [exact D|destruct e; discriminate|destruct e; discriminate]. }
  set (t := mkSconn a x e (l ++ [Refused st m]) Halted true (length l) g o [] WOpen []).
  assert (T : SStep hop s t).
  { apply (W_take hop s (Refused st m) Halted x true eq_refl).
    - apply R1_refuse; [exists x,[],e; rewrite app_nil_r; auto|left; auto].
    - apply E_stops. split; [exact H|]. split; [exact M|]. split; [|exact B].
      intros D. destruct I as [I|[I|[I|[]]]]; subst st; discriminate. }
  assert (S1 : forall org' i p, seen (mkWorld s past ups org) i p -> seen (mkWorld t (s :: past) ups org') i p).
  { intros org' i p [N|(I0 & s0 & J0 & T0 & M0)]; unfold here, history in *; cbn in *.
    - left. cbn. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
    - destruct J0 as [<-|J0]; [discriminate|]. destruct (P s0 J0) as [L|[_ B0]]; [lia|destruct (B0 _ M0)]. }
  assert (R1 : relays (mkWorld t (s :: past) ups org)) by (apply (down_quiet s t past ups org R T S1 eq_refl)).
  set (u := mkSconn a x e (l ++ [Refused st m]) Halted true (S (length l)) (g ++ [[bare_answer st]]) o (rser (bare_answer st)) WLast []).
  assert (U : SStep hop t u).
  { apply (answer_step a x e l (Refused st m) Halted true g o [] (bare_answer st) _ CClose true).
    - exists (bare_answer st), false. split; [reflexivity|]. split; [reflexivity|exact (bare_wrote m false st I)].
    - discriminate.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity. }
  assert (R2 : relays (mkWorld u (t :: s :: past) ups (put org (length g) 0 None))).
  { apply (down_says t u (s :: past) ups org R1 U ltac:(intros org' i p; now apply seen_same) g [] (bare_answer st) None).
    - reflexivity.
    - unfold u, vgroups. cbn [s_said s_pre]. apply app_nil_r.
    - right. eauto. }
  eexists. split; [exact R2|]. split; reflexivity.
Qed.

(** The header section alone is answered, and the connection ends. *)
Lemma answer_early q st : relays (mkWorld (idle a x e l g o []) past ups org) -> past_ok (fun _ => False) (length l) past ->
  HeadOf x q -> In st [403;417;501;502] ->
  exists w', relays w' /\ s_left (w_srv w') = rser (reject_response (req_method q) st) /\ s_write (w_srv w') = WLast.
Proof.
  intros R P H I. set (s := idle a x e l g o []) in *. set (r := reject_response (req_method q) st).
  set (t := busy a x e l g o [] q []).
  assert (T : SStep hop s t) by exact (W_pass hop s (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)).
  assert (R1 : relays (mkWorld t (s :: past) ups org)) by (apply (down_quiet s t past ups org R T ltac:(intros org' i p; now apply seen_same) eq_refl)).
  set (u := mkSconn a x e l Halted false (length l) g o (rser r) WLast [(r,rser r)]).
  assert (U : SStep hop t u).
  { apply (W_early hop t q r (rser r) CClose true eq_refl eq_refl eq_refl eq_refl eq_refl (proj1 (proxy_error_wire _ _ I))).
    - discriminate.
    - intros X. exfalso. destruct I as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
    - reflexivity.
    - intros _. split; [intros _ _; reflexivity|discriminate]. }
  assert (R2 : relays (mkWorld u (t :: s :: past) ups (put org (length g) 0 None))).
  { apply (down_says t u (s :: past) ups org R1 U ltac:(intros org' i p; now apply seen_same) g [] r None).
    - reflexivity.
    - reflexivity.
    - left. exists (req_method q), st. auto. }
  eexists. split; [exact R2|]. split; reflexivity.
Qed.
End Answering.

Lemma local_cases e x w : proxy_in e x = Local w ->
  (exists q z c st, Req lenient_req x q z c /\ In st [403;417;501;502] /\ w = rser (reject_response (req_method q) st)) \/
  (exists st, server_says RefCore.reader e x = SRefuse (Some st) /\ w = rser (bare_answer st)).
Proof.
  unfold proxy_in. pose proof (server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as R.
  destruct (server_says _ _ _) as [q z k|[s|]| |] eqn:E; try discriminate.
  - assert (Q : Req lenient_req x q z k) by (inversion R; assumption).
    intros H. left. exists q,z,k.
    destruct (expects_continue q); [|destruct (eligible q); [destruct (relay_req _ _); [discriminate|]|]]; injection H as <-; eexists; (split; [exact Q|]); (split; [|reflexivity]); cbn; auto.
  - intros [= <-]. right. eauto.
Qed.

Lemma early_cases x w : proxy_early x = Some w ->
  exists q st, HeadOf x q /\ In st [403;417;501;502] /\ w = rser (reject_response (req_method q) st).
Proof.
  unfold proxy_early. destruct (preview x) as [q|] eqn:E; [|discriminate]. destruct (preview_sound _ _ E) as [H _].
  intros W. exists q. destruct (expects_continue q); [|destruct (bytes_eqb _ _); [|discriminate]]; injection W as <-;
    eexists; (split; [exact H|]); (split; [|reflexivity]); cbn; auto.
Qed.

(** ** Every run of the controller is one of the relation *)
Definition fits q tail last ux ue left ph :=
  ((ph = Calling q left tail last \/ ph = Asking q left tail last) /\ ux = [] /\ ue = EOpen) \/ ph = Hearing q tail last ue ux.
Inductive tracks : relay -> world -> Prop :=
| TK_idle x e w a l g o past ups org : length g = length l -> past_ok (fun _ => False) (length l) past ->
    (forall i k, In (i,k) ups -> i < length l) ->
    tracks (mkRelay x e w Listening) (mkWorld (idle a x e l g o w) past ups org)
| TK_busy x e w ph a l g o past ups org q tail last pre b all ux ue got v left m c : length g = length l -> past_ok (eq q) (length l) past ->
    (forall i k, In (i,k) ups -> i < length l) ->
    Req lenient_req x q tail c -> last = px_close q c -> good_pre (req_method q) pre -> FwdReq Should gateway q b ->
    m = MSend \/ m = MQuiet -> fits q tail last ux ue left ph ->
    tracks (mkRelay x e w ph) (mkWorld (busy a x e l g o w q pre) past (ups ++ [(length l,mkCconn all ux ue [b] [b] got v left m)]) org)
| TK_over r w : r_phase r = Finishing -> s_left (w_srv w) = r_out r -> r_out r = [] \/ s_write (w_srv w) = WLast -> tracks r w.

Lemma not_opened (l : list entry) (ups : list (nat * cconn)) : (forall i k, In (i,k) ups -> i < length l) -> ~ In (length l) (map fst ups).
Proof. intros H I. apply in_map_iff in I as ((i & k) & E & I). cbn in E. subst i. specialize (H _ _ I). lia. Qed.
Lemma opened_more (l : list entry) en (ups : list (nat * cconn)) k0 : (forall i k, In (i,k) ups -> i < length l) ->
  forall i k, In (i,k) (ups ++ [(length l,k0)]) -> i < length (l ++ [en]).
Proof.
  intros H i k I. rewrite length_app. cbn. apply in_app_iff in I as [I|[I|[]]]; [specialize (H _ _ I); lia|injection I as <- _; lia].
Qed.

Lemma idle_next x e a l g o past ups org : let r := mkRelay x e [] Listening in let w := mkWorld (idle a x e l g o []) past ups org in
  length g = length l -> past_ok (fun _ => False) (length l) past -> (forall i k, In (i,k) ups -> i < length l) -> relays w ->
  exists w', relays w' /\ tracks (snd (relay_next r)) w'.
Proof.
  intros r w Lg P B R. unfold relay_next, r. cbn [r_out r_phase r_dend r_down].
  destruct (proxy_in e x) as [| |wire|q u tail last] eqn:E.
  - destruct (proxy_early x) as [wire|] eqn:Ea; cbn [snd].
    + destruct (early_cases _ _ Ea) as (q & st & H & St & ->).
      destruct (answer_early a x e l g o past ups org q st R P H St) as (w' & R' & L & W).
      exists w'. split; [exact R'|]. apply TK_over; cbn; auto.
    + exists w. split; [exact R|now constructor].
  - set (s' := mkSconn a x e l Halted false (length l) g o [] WShut []).
    assert (S : SStep hop (idle a x e l g o []) s') by (apply W_shut; discriminate).
    exists (mkWorld s' (idle a x e l g o [] :: past) ups org). split.
    + apply (down_quiet _ s' past ups org R S); [|reflexivity]. intros org' i p. now apply seen_same.
    + apply TK_over; cbn; auto.
  - cbn [snd]. destruct (local_cases _ _ _ E) as [(q & z & c & st & Rq & St & ->)|(st & Rf & ->)].
    + destruct (answer_taken a x e l g o past ups org Lg (idle a x e l g o []) q z c [] (reject_response (req_method q) st) (rser (reject_response (req_method q) st)) true None R)
        as (past' & org' & R' & _); try assumption; try reflexivity.
      * left. auto.
      * discriminate.
      * constructor.
      * exact (proj1 (proxy_error_wire _ _ St)).
      * destruct St as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
      * destruct St as [<-|[<-|[<-|[<-|[]]]]]; discriminate.
      * intros s' past' _ _. left. eauto.
      * eexists. split; [exact R'|]. apply TK_over; cbn; auto.
    + destruct (answer_refused a x e l g o past ups org Lg st R P Rf) as (w' & R' & L & W).
      exists w'. split; [exact R'|]. apply TK_over; cbn; auto.
  - cbn [snd]. destruct (proxy_forward _ _ _ _ _ _ E) as [(c & Rq & El) [_ (b & cb & F & U & _)]].
    set (s' := busy a x e l g o [] q []).
    assert (H : HeadOf x q) by (inversion Rq; subst; eexists; repeat split; eassumption).
    assert (S : SStep hop (idle a x e l g o []) s') by exact (W_pass hop (idle a x e l g o []) (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)).
    assert (R1 : relays (mkWorld s' (idle a x e l g o [] :: past) ups org)).
    { apply (down_quiet _ s' past ups org R S); [|reflexivity]. intros org' i p. now apply seen_same. }
    pose proof (up_begin _ _ _ (length l) _ q b u cb R1 (not_opened _ _ B)) as R2.
    eexists. split; [apply R2; [|exact F|exact U]|].
    + right. split; [reflexivity|]. exists s'. split; [left; reflexivity|auto].
    + eapply TK_busy; try eassumption.
      * intros s0 [<-|J]; [right; split; [reflexivity|discriminate]|]. destruct (P s0 J) as [L|[L M]]; [auto|right].
        split; [exact L|]. intros q0 X. destruct (M q0 X).
      * constructor.
      * destruct (says_close (req_fields b)); auto.
      * left. auto.
Qed.

Lemma busy_next x e ph a l g o past ups org q tail last pre b all ux ue got v left m c :
  let r := mkRelay x e [] ph in let k := mkCconn all ux ue [b] [b] got v left m in
  let w := mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k)]) org in
  length g = length l -> past_ok (eq q) (length l) past -> (forall i k, In (i,k) ups -> i < length l) ->
  Req lenient_req x q tail c -> last = px_close q c -> good_pre (req_method q) pre -> FwdReq Should gateway q b ->
  m = MSend \/ m = MQuiet -> fits q tail last ux ue left ph -> relays w ->
  exists w', relays w' /\ tracks (snd (relay_next r)) w'.
Proof.
  intros r k w Lg P B Rq El Gp F Md Fi R.
  assert (Same : exists w', relays w' /\ tracks r w') by (exists w; split; [exact R|eapply TK_busy; eassumption]).
  unfold relay_next. cbn [r r_out r_phase r_dend r_down].
  destruct Fi as [([->| ->] & -> & ->)| ->]; [exact Same| |].
  { destruct left; [|exact Same]. exists w. split; [exact R|]. eapply TK_busy; try eassumption. right. reflexivity. }
  assert (Mb : req_method b = req_method q) by exact (fq_method _ _ _ _ F).
  assert (Close : forall k0, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k0)]) org) -> c_sent k0 = [b] ->
    exists k1, relays (mkWorld (busy a x e l g o [] q pre) past (ups ++ [(length l,k1)]) org) /\ c_sent k1 = [b] /\ c_got k1 = c_got k0).
  { intros k0 R0 Sk. eexists. split; [eapply up_same; [exact R0|apply K_close|reflexivity|exists []; symmetry; apply app_nil_r]|]. auto. }
  destruct (proxy_out q last ue ux) as [| |wire z again] eqn:E; [exact Same| |].
  - destruct (Close k R eq_refl) as (k1 & R1 & _). cbn [snd].
    destruct (answer_taken a x e l g o past (ups ++ [(length l,k1)]) org Lg (busy a x e l g o [] q pre) q tail c pre
      (reject_response (req_method q) 502) (rser (reject_response (req_method q) 502)) true None R1)
        as (past' & org' & R' & _); try assumption; try reflexivity.
    + right. auto.
    + discriminate.
    + exact (proj1 (proxy_error_wire _ 502 ltac:(cbn; auto))).
    + discriminate.
    + intros s' past' _ _. left. exists (req_method q), 502. split; [cbn; auto 6|reflexivity].
    + eexists. split; [exact R'|]. apply TK_over; cbn; auto.
  - destruct (proxy_back _ _ _ _ _ _ _ E) as (r0 & a0 & kc & c0 & Hr & Fw & _ & Es & Ea & Oc & Ew & Sc & Ec & Cs & Un).
    rewrite <- Mb in Cs.
    assert (Rd : reads k) by exact Md.
    assert (Sp : interim (rsp_status r0) = true -> says_close (rsp_fields r0) = false).
    { intros I. unfold unusable in Un. rewrite I in Un. rewrite !orb_false_iff in Un. exact (proj2 Un). }
    assert (N101 : rsp_status r0 <> 101).
    { intros I. unfold unusable, tunnel in Un. rewrite I in Un. cbn in Un. rewrite orb_true_r in Un. discriminate. }
    assert (Src : forall k1 s' past', c_sent k1 = [b] -> c_got k1 = got ++ [(0,r0)] ->
      seen (mkWorld s' past' (ups ++ [(length l,k1)]) org) (length l) q ->
      sourced s' (ups ++ [(length l,k1)]) org past' (length l) (Some (length ups,length got)) a0).
    { intros k1 s' past' Sk Gk Sn. exists k1,q,b,r0. split; [rewrite nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|].
      split; [exact Sn|]. split; [exact Sk|]. split; [rewrite Gk, nth_error_app2, Nat.sub_diag by reflexivity; reflexivity|split; [exact Fw|exact F]]. }
    destruct again; cbn [snd].
    + symmetry in Ea. pose proof (K_interim upc k b [] r0 z kc Rd eq_refl Cs (interim_not_final b r0 Ea)) as K.
      rewrite (Sp Ea) in K. cbn [k c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode] in K. change (c_owner k) with 0 in K.
      pose proof (up_same _ _ _ _ _ _ _ R K eq_refl (ex_intro _ _ eq_refl)) as R1.
      set (ups1 := ups ++ _) in R1.
      rewrite andb_false_r in Sc, Ec. subst c0.
      destruct (snd (req_version q) =? 0) eqn:V; cbn [andb] in Ew; subst wire.
      * eexists. split; [exact R1|]. eapply TK_busy; try eassumption. right. reflexivity.
      * apply Nat.eqb_neq in V. set (s' := busy a x e l g o (rser a0) q (pre ++ [(a0,rser a0)])).
        assert (S : SStep hop (busy a x e l g o [] q pre) s').
        { apply (W_early hop (busy a x e l g o [] q pre) q a0 (rser a0) CKeep false eq_refl eq_refl eq_refl eq_refl (good_final _ _ Gp) Oc);
            try discriminate. intros _. split; [lia|auto]. }
        assert (Sn : forall org' i p, seen (mkWorld (busy a x e l g o [] q pre) past ups1 org) i p ->
            seen (mkWorld s' (busy a x e l g o [] q pre :: past) ups1 org') i p)
          by (intros org' i p; apply seen_same; reflexivity).
        eexists. split.
        -- refine (down_says _ s' past _ org R1 S Sn g pre a0 (Some (length ups,length got)) _ _ _).
           ++ unfold vgroups. cbn [busy s_said s_pre]. now destruct pre.
           ++ unfold vgroups. cbn [s' busy s_said s_pre]. rewrite map_app. now destruct pre.
           ++ rewrite Lg. apply Src; [reflexivity|reflexivity|]. right. split; [reflexivity|]. exists s'. split; [left; reflexivity|auto].
        -- eapply TK_busy; try eassumption; [|apply Forall_app; split; [exact Gp|constructor; [|constructor]]; cbn [fst snd]; split; [exact Oc|]; split; [congruence|exact Sc]|right; reflexivity].
           intros s0 [<-|J]; [right; split; [reflexivity|]; intros q0 X; now injection X|exact (P s0 J)].
    + symmetry in Ea. assert (Ff : is_final b r0 = true) by (apply final_interim; [exact Ea|intros X; contradiction]).
      pose proof (K_final upc k b [] r0 z kc Rd eq_refl Cs Ff) as K.
      cbn [k c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode] in K. change (c_owner k) with 0 in K.
      pose proof (up_same _ _ _ _ _ _ _ R K eq_refl (ex_intro _ _ eq_refl)) as R1.
      destruct (Close _ R1 eq_refl) as (k1 & R2 & Sk & Gk). cbn [c_got] in Gk.
      cbn [andb negb] in Sc, Ec, Ew. rewrite andb_true_r in Sc, Ec. subst c0 wire.
      destruct (answer_taken a x e l g o past (ups ++ [(length l,k1)]) org Lg (busy a x e l g o [] q pre) q tail c pre
        a0 (rser a0) last (Some (length ups,length got)) R2) as (past' & org' & R' & P'); try assumption.
      * right. auto.
      * intros L0. rewrite El in L0. unfold px_close in L0. apply orb_false_iff in L0 as [Lc Lv]. subst c. split; [reflexivity|].
        apply (kept_req_proxy _ _ _ Rq). apply Nat.eqb_neq in Lv. lia.
      * rewrite Es. exact Ea.
      * rewrite Es. exact N101.
      * intros s' past' _ Sn. now apply Src.
      * eexists. split; [exact R'|]. destruct last.
        -- apply TK_over; cbn; auto.
        -- apply TK_idle; [rewrite !length_app; cbn; lia|exact P'|now apply opened_more].
Qed.

Theorem next_tracked r w : tracks r w -> relays w -> exists w', relays w' /\ tracks (snd (relay_next r)) w'.
Proof.
  intros T R. destruct (r_out r) as [|b0 out] eqn:O.
  2: { exists w. split; [exact R|]. unfold relay_next. rewrite O. exact T. }
  destruct T; cbn [r_out] in O; subst.
  - eapply idle_next; eassumption.
  - eapply busy_next; try eassumption; reflexivity.
  - exists w. split; [exact R|]. unfold relay_next. rewrite O, H. now apply TK_over.
Qed.

Theorem did_tracked r w ev : tracks r w -> relays w -> exists w', relays w' /\ tracks (relay_did r ev) w'.
Proof.
  intros T R. pose proof T as T0. destruct T as [x e w0 a l g o past ups org Lg P B|x e w0 ph a l g o past ups org q tail last pre b all ux ue got v left m c Lg P B Rq El Gp F Md Fi|r w Hp Hl Hw].
  - assert (Dn : forall x' e' o' w', SStep hop (idle a x e l g o w0) (idle o' x' e' l g (o ++ w') (skipn (length w') w0)) -> True) by auto. clear Dn.
    assert (Same : exists w', relays w' /\ tracks (mkRelay x e w0 Listening) w') by eauto.
    assert (Qt : forall s', SStep hop (idle a x e l g o w0) s' -> s_log s' = l -> vgroups s' = vgroups (idle a x e l g o w0) ->
      relays (mkWorld s' (idle a x e l g o w0 :: past) ups org)).
    { intros s' S Ls V. apply (down_quiet _ s' past ups org R S); [|exact V]. intros org' i p. now apply seen_same. }
    assert (P1 : past_ok (fun _ => False) (length l) (idle a x e l g o w0 :: past)).
    { intros s0 [<-|J]; [right; split; [reflexivity|discriminate]|exact (P s0 J)]. }
    destruct ev; cbn [relay_did r_phase r_dend r_down r_out]; try exact Same.
    + eexists. split; [apply Qt; [apply (W_write hop (idle a x e l g o w0) (firstn n w0) (skipn n w0)); [symmetry; apply firstn_skipn|auto]|reflexivity|reflexivity]|].
      now apply TK_idle.
    + destruct e; try exact Same. eexists. split; [apply Qt; [apply (W_arrive hop (idle a x EOpen l g o w0) y); [reflexivity|discriminate]|reflexivity|reflexivity]|].
      now apply TK_idle.
    + destruct e; try exact Same. destruct e0 as [| |]; [exact Same| |];
      match goal with |- context [mkRelay x ?z w0 Listening] =>
        eexists; split; [apply Qt; [apply (W_end hop (idle a x EOpen l g o w0) z); [reflexivity|discriminate]|reflexivity|reflexivity]|now apply TK_idle] end.
  - set (s := busy a x e l g o w0 q pre) in *. set (k := mkCconn all ux ue [b] [b] got v left m) in *.
    assert (Same : exists w', relays w' /\ tracks (mkRelay x e w0 ph) w') by eauto.
    assert (Rd : reads k) by exact Md.
    assert (Up : forall ux' ue' all' v' left' ph', KStep upc k (mkCconn all' ux' ue' [b] [b] got v' left' m) -> fits q tail last ux' ue' left' ph' ->
      exists w', relays w' /\ tracks (mkRelay x e w0 ph') w').
    { intros ux' ue' all' v' left' ph' K Fi'. eexists. split; [eapply up_same; [exact R|exact K|reflexivity|exists []; symmetry; apply app_nil_r]|].
      eapply TK_busy; eassumption. }
    destruct ev; cbn [relay_did r_phase r_dend r_down r_out].
    + destruct ph; try exact Same. exists (mkWorld s past (ups ++ [(length l,k)]) org). split; [exact R|]. eapply TK_busy; try eassumption.
      destruct Fi as [([X|X] & Y)|X]; try discriminate. injection X as -> -> -> ->. left. auto.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & Y & Z)|X]; try discriminate. injection X as -> -> -> ->. subst ux ue.
      eapply (Up [] ELost); [apply (K_end upc k ELost); [reflexivity|discriminate]|right; reflexivity].
    + assert (S : SStep hop s (busy a x e l g (o ++ firstn n w0) (skipn n w0) q pre))
        by (apply (W_write hop s (firstn n w0) (skipn n w0)); [symmetry; apply firstn_skipn|auto]).
      eexists. split; [apply (down_quiet _ _ past _ org R S); [|reflexivity]; intros org' i p; now apply seen_same|].
      eapply TK_busy; try eassumption. intros s0 [<-|J]; [right; split; [reflexivity|]; intros q0 X; now injection X|exact (P s0 J)].
    + destruct ph; try exact Same. destruct Fi as [([X|X] & Y & Z)|X]; try discriminate. injection X as -> -> -> ->. subst ux ue.
      eapply Up; [apply (K_write upc k (firstn n left) (skipn n left)); [exact Rd|symmetry; apply firstn_skipn]|left; auto].
    + destruct ph; try exact Same. destruct Fi as [([X|X] & _)|X]; discriminate.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & _)|X]; discriminate.
    + destruct ph; try exact Same. destruct Fi as [([X|X] & _)|X]; try discriminate. injection X as -> -> -> -> ->.
      destruct ue; try exact Same. eapply Up; [apply (K_arrive upc k y); [reflexivity|destruct Md as [->| ->]; discriminate]|right; reflexivity].
    + destruct ph; try exact Same.
      * destruct Fi as [([X|X] & Y & Z)|X]; try discriminate. injection X as -> -> -> ->. subst ux ue.
        eapply (Up [] ELost); [apply (K_end upc k ELost); [reflexivity|discriminate]|right; reflexivity].
      * destruct Fi as [([X|X] & _)|X]; try discriminate. injection X as -> -> -> -> ->.
        destruct ue; try exact Same. destruct e0 as [| |]; [exact Same| |];
        match goal with |- context [Hearing _ _ _ ?z _] =>
          eapply Up; [apply (K_end upc k z); [reflexivity|discriminate]|right; reflexivity] end.
  - destruct r as [x e w0 ph]. cbn [r_phase r_out] in *. subst ph.
    assert (Same : exists w', relays w' /\ tracks (mkRelay x e w0 Finishing) w') by eauto.
    destruct ev; cbn [relay_did r_phase r_dend r_down r_out]; try exact Same.
    destruct Hw as [->|Hw]; [rewrite skipn_nil; exact Same|]. destruct w as [s past ups org]. cbn [w_srv] in *.
    pose proof (W_write hop s (firstn n w0) (skipn n w0) ltac:(rewrite Hl; symmetry; apply firstn_skipn) (or_intror (or_introl Hw))) as S.
    eexists. split; [apply (down_quiet s _ past ups org R S); [|reflexivity]; intros org' i p; now apply seen_same|].
    apply TK_over; cbn; auto.
Qed.

(** What the program does: it takes the orders and reports, in any way. *)
Inductive RRun : relay -> Prop :=
| RR_open : RRun relay_open
| RR_next r : RRun r -> RRun (snd (relay_next r))
| RR_did r ev : RRun r -> RRun (relay_did r ev).
Theorem relay_runs r : RRun r -> exists w, relays w /\ tracks r w.
Proof.
  induction 1 as [|r _ (w & R & T)|r ev _ (w & R & T)].
  - eexists. split; [constructor|]. apply (TK_idle [] EOpen [] [] [] [] []); [reflexivity|intros s []|intros i k []].
  - exact (next_tracked _ _ T R).
  - exact (did_tracked _ _ _ T R).
Qed.

(** ** In HF's own terms
    Each upstream connection stands to the downstream one as
    [HFInterleave.aligned] says.  To one of them, what another connection
    of the same execution brought is a reply of the proxy's own making,
    and [local_ok] says exactly where it came from. *)
Section Aligned.
Variables (client_side server_side : line).
Hypothesis Srv : srv client_side = hop.
Hypothesis Cli : cli server_side = upc.
Definition other_answer w c i h r := own_answer r \/
  exists c' n k q u, c' <> c /\ w_org w i h = Some (c',n) /\ nth_error (w_ups w) c' = Some (i,k) /\
    seen w i q /\ nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u r.
Definition link_to w c i := Link client_side server_side IProxy Should gateway cli_user (fun _ => i)
  (fun j h => match w_org w j h with Some (c',n) => if c' =? c then Relayed 0 n else LocalReply | None => LocalReply end)
  (fun _ j h r => other_answer w c j h r).
Theorem upstream_aligned w c i k peer past : relays w -> nth_error (w_ups w) c = Some (i,k) ->
  roles (link_to w c i) /\ aligned (link_to w c i) (here w) (Pt k peer past).
Proof.
  intros R N. destruct (relays_linked _ R) as [A B _]. split.
  { split; [cbn; rewrite Srv; reflexivity|]. split; [cbn; rewrite Cli; reflexivity|discriminate]. }
  constructor; cbn [HFInterleave.reader].
  - intros j q' S. destruct (A c i k N) as [Z|(q & p & Z & O & F)]; rewrite Z in S; [destruct j; discriminate|].
    destruct j as [|[|j]]; try discriminate. injection S as <-. exists q. split; [exact O|]. intros rr. split; [reflexivity|exact F].
  - intros j g h r G H. specialize (B j h r (ex_intro _ g (conj G H))). unfold reply. cbn [origin link_to].
    destruct (w_org w j h) as [[c' n]|] eqn:E; [|left; exact B].
    destruct B as (k' & q & q' & u & N' & O & S & T & F & _). destruct (Nat.eqb_spec c' c) as [->|D].
    + rewrite N in N'. injection N' as <- <-. split; [reflexivity|]. exists q,q',u. split; [exact O|].
      cbn [HFInterleave.reader]. rewrite S. split; [reflexivity|]. split; [exact T|]. split; [reflexivity|exact F].
    + right. exists c',n,k',q,u. auto 8.
Qed.
End Aligned.

(** A response the proxy relays was read on the connection that carried
    the request it answers, and no request went upstream twice. *)
Theorem relayed_origin r i h a : RRun r -> exists w, relays w /\ tracks r w /\
  (said_at (w_srv w) i h a -> own_answer a \/
    exists c n k q q' u, nth_error (w_ups w) c = Some (i,k) /\ KRun upc cfresh k /\ seen w i q /\ c_sent k = [q'] /\
      FwdReq Should gateway q q' /\ nth_error (c_got k) n = Some (0,u) /\ FwdResp Should gateway (req_method q) u a /\
      forall c' k', nth_error (w_ups w) c' = Some (i,k') -> c' = c).
Proof.
  intros H. destruct (relay_runs r H) as (w & R & T). exists w. split; [exact R|]. split; [exact T|]. intros S.
  destruct (relays_linked _ R) as [A B C]. specialize (B i h a S). destruct (w_org w i h) as [[c n]|]; [|left; exact B]. right.
  destruct B as (k & q & q' & u & N & O & Z & G & F & F'). exists c,n,k,q,q',u.
  split; [exact N|]. split; [exact (relays_up _ R _ _ _ N)|]. do 5 (split; [assumption|]).
  intros c' k' N'. rewrite NoDup_nth_error in C. apply C.
  - rewrite length_map. eapply nth_lt; exact N'.
  - rewrite !nth_error_map, N, N'. reflexivity.
Qed.
