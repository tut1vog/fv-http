(** * IV1249 (file ConnDrawn): what the proxy takes for each octet it writes

    SD 2.1 has, for every octet that is written towards the client, the
    octets upstream that it was taken from.  Here that list is read off one
    step of the proxy: all that nginx takes out of the buffers of its server
    connections in that step ([u_used]), on every connection there is.

    [drawn] looks at the buffers alone.  It does not look at the request at
    hand, at the record [p_src], nor at what the octets are.  So it is what
    was done, and not what should have been: nothing in it says that the
    octets are of a response to the right request, or of one response, or in a
    response at all.  An error page has the empty list, since for it nothing
    is taken.

    - [in_drawn]: what is in the list;
    - [step_drawn] (IV1249): if a step writes an octet of response [i], then
      each octet that it takes lies in one response [m] upstream, which is the
      one that [p_src] has for [i].  This joins what was done to the record
      from which [WholeCause] concludes for which request it was;
    - [drawn_there]: it had come before the step;
    - [head_taken]: the list of the first octet of a response that was made
      from one upstream is not empty.  So [step_drawn] is not about nothing.

    What is not in the list: the head of a response decides how its body is
    read, and a size line how much of what follows is data.  Both were taken
    in an earlier step, and they are of the same response.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts Compose.
From DMNginx Require Import NgxSide NgxOrigin NgxFacts.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMNgxProxy Require NgxProxyWide NgxProxyChunk.
From DMJoint Require Import RespAgree PassOn.
From IVPair Require PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition used_at (cs : list uconn) (c : nat) : nat := match nth_error cs c with Some u => u_used u | None => 0 end.
Definition drawn (p p' : pst) : list (nat * (unit * nat)) :=
  flat_map (fun c => map (fun q => (c, (tt, q))) (seq (used_at (p_cs p) c) (used_at (p_cs p') c - used_at (p_cs p) c))) (seq 0 (length (p_cs p'))).
Lemma in_drawn p p' c y q : In (c, (y, q)) (drawn p p') <-> used_at (p_cs p) c <= q < used_at (p_cs p') c.
Proof.
  unfold drawn. rewrite in_flat_map. split.
  - intros (d & _ & I). apply in_map_iff in I as (r & [= -> _ ->] & I). apply in_seq in I. lia.
  - intros L. exists c. split.
    + apply in_seq. split; [lia|]. cbn. apply nth_error_Some. unfold used_at in L. destruct (nth_error (p_cs p') c); [discriminate|lia].
    + apply in_map_iff. exists q. destruct y. split; [reflexivity|]. apply in_seq. lia.
Qed.
Lemma drawn_same p p' : p_cs p' = p_cs p -> drawn p p' = [].
Proof. intros E. destruct (drawn p p') as [|(c & y & q) l] eqn:D; [reflexivity|]. assert (I : In (c, (y, q)) (drawn p p')) by (rewrite D; left; reflexivity). apply in_drawn in I. rewrite E in I. lia. Qed.
Lemma used_set cs k u v c : nth_error cs k = Some u -> used_at (setn k v cs) c = if c =? k then u_used v else used_at cs c.
Proof.
  intros E. unfold used_at. destruct (Nat.eqb_spec c k) as [->|N]; [now rewrite (setn_at _ _ _ _ E)|now rewrite setn_off by exact N].
Qed.
Lemma used_is cs k u : nth_error cs k = Some u -> used_at cs k = u_used u. Proof. unfold used_at. now intros ->. Qed.

(** Octet [p] of all that was given is in the response [i]. *)
Definition In_resp (n : st) (i p : nat) : Prop := i < length (s_resp n) /\ upto (s_resp n) i <= p < upto (s_resp n) (S i).
Lemma upto_all E : upto E (length E) = length (texts E). Proof. unfold upto. now rewrite firstn_all. Qed.
Lemma last_resp n E e p : s_resp n = E ++ [e] -> length (texts E) <= p < length (texts E) + length (e_text e) -> In_resp n (length E) p.
Proof.
  intros Q L. unfold In_resp. rewrite Q, length_app. cbn [length]. split; [lia|]. rewrite (upto_next (E ++ [e]) (length E) e) by apply snoc_at. rewrite upto_more, upto_all by lia. exact L.
Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Prun := (prun cd host).
(** IV1249 *)
Theorem step_drawn p p' pos c y q : Prun p -> Pstep p p' -> length (texts (s_resp (p_n p))) <= pos < length (texts (s_resp (p_n p'))) -> In (c, (y, q)) (drawn p p') ->
  exists i m u r, In (i, Some (c, m)) (p_src p') /\ In_resp (p_n p') i pos /\ nth_error (p_cs p') c = Some u /\ nth_error (u_rd u) m = Some r /\ Holds u r q.
Proof.
  intros R S L I. apply in_drawn in I. pose proof (px_turns _ _ _ R) as T. destruct S; cbn [p_n p_cs p_src] in *; try lia.
  - (* the head *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn [reads u_used] in I.
    exists (length (s_resp n)), (length (u_rd u)). eexists _, _. split; [apply in_or_app; right; left; reflexivity|]. split; [|split; [exact (setn_at _ _ _ _ H)|split; [apply snoc_at|]]].
    + match goal with A : answer _ _ _ _ _ |- _ => destruct A end. cbn [s_resp] in *. eapply last_resp; [reflexivity|]. rewrite texts_app, length_app in L. unfold texts in L at 3. cbn in L. rewrite app_nil_r in L. cbn. exact L.
    + unfold Holds, rd_to. cbn. destruct (over f); lia.
  - (* the body *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn [reads u_used] in I.
    destruct (flowing _ _ _ _ u _ _ _ (NgxProxyWide.wide_good _ _ _ (NgxProxyWide.old_is_wide _ _ _ R)) eq_refl eq_refl H) as (i & e & l & r & Q & Ps & (Ee & Fe) & U). cbn [p_src p_n] in *.
    assert (Pc : exists z u1, piece z u1 n n') by (cbn zeta in H1; destruct (over f'); [eauto|]; destruct H1 as [(_ & ->)|(_ & X)]; [lia|eauto]). clear H1. destruct Pc as (z & u1 & Pc).
    assert (Rb : r_beg r <= u_used u) by (apply (ro_beg _ (px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ H) (length l)); rewrite Q; apply snoc_at).
    destruct (cr_on _ _ _ (px_runs _ _ _ R _ _ H) _ eq_refl eq_refl) as (On1 & _). destruct On1 as (_ & _ & l0 & r0 & Q0 & _ & Op & _). rewrite Q in Q0. apply app_inj_tail in Q0 as (<- & <-).
    exists i, (length l). eexists _, (if over f' then Rd (r_beg r) (Some (u_used u + m)) (r_fin r) (r_for r) else r). split; [exact Ps|]. split; [|split; [exact (setn_at _ _ _ _ H)|split]].
    + destruct Pc as [s lf b kp bg at0 tb nx out g w t k0 ls E F n y1 _]. cbn [s_resp] in *.
      assert (i = length E) as ->. { refine (place_unique _ _ _ _ _ T (conj Ee Fe) (conj (snoc_at _ _) eq_refl) _). cbn [e_no].
        assert (W : forall a, In a (finals (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k0 ls (E ++ [OutEv n true y1 Open]) F)) -> e_upto a = Open -> e_no a = now (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k0 ls (E ++ [OutEv n true y1 Open]) F)).
        { intros a Ia Ua. destruct (tu_fits _ T _ Ia) as [X|(o & _ & _ & X & _)]; [congruence|exact X]. }
        rewrite (W e); [|apply filter_In; split; [exact (nth_error_In _ _ Ee)|exact Fe]|exact U]. symmetry. apply (W (OutEv n true y1 Open)); [|reflexivity]. apply filter_In. split; [apply in_or_app; right; left; reflexivity|reflexivity]. }
      eapply last_resp; [reflexivity|]. rewrite !texts_app, !length_app in L. unfold texts in L at 2 4. cbn in L. rewrite !app_nil_r in L. cbn. lia.
    + cbn [reads u_rd]. destruct (over f'); rewrite Q; [rewrite fin_snoc, Op; apply snoc_at|apply snoc_at].
    + unfold Holds, rd_to. destruct (over f'); cbn; [lia|]. rewrite Op. lia.
  - (* the end of the connection *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn in I. lia.
  - (* given up *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn in I. lia.
  - (* no response *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn in I. lia.
Qed.
Lemma drawn_there p p' c y q : Prun p -> Pstep p p' -> In (c, (y, q)) (drawn p p') -> exists u, nth_error (p_cs p') c = Some u /\ q < length (u_got u).
Proof.
  intros R S I. apply in_drawn in I. unfold used_at in I at 2. destruct (nth_error (p_cs p') c) as [u|] eqn:E; [|lia]. exists u. split; [reflexivity|]. pose proof (px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ (PRS _ _ _ _ R S)) _ _ E). lia.
Qed.
(** The head of a response that was made upstream is not made of nothing. *)
Lemma head_taken p p' i e u m : Prun p -> Pstep p p' -> nth_error (s_resp (p_n p)) i = None -> nth_error (s_resp (p_n p')) i = Some e -> In (i, Some (u, m)) (p_src p') -> exists q, In (u, (tt, q)) (drawn p p').
Proof.
  intros R S N I Is. assert (Old : ~ In (i, Some (u, m)) (p_src p)) by (intros X; destruct (so_of _ _ _ (proj1 (px_src _ _ _ R)) _ _ _ X) as (e0 & _ & (E0 & _) & _); congruence).
  destruct S; cbn [p_src p_n p_cs] in *; try (destruct (Old Is)); try (apply in_app_or in Is as [Is|[Is|[]]]; [destruct (Old Is)|try discriminate Is]).
  injection Is as Q1 Q2 Q3. subst k. match goal with E : nth_error cs u = Some ?v, Hd : read_head (there ?v) = Some h |- _ => exists (u_used v); apply in_drawn; cbn [p_cs]; rewrite (used_set _ _ _ _ _ E), Nat.eqb_refl, (used_is _ _ _ E); cbn [reads u_used]; pose proof (PairCover.head_some _ _ Hd); lia end.
Qed.
End PROXY.
