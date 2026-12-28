(** * IV892, IV895, IV896: the client, as a program of its own

    What the client is, beyond the octets that it writes ([HccEarly.EClient],
    under any policy): it receives octets, a front part of what HAProxy has
    written, and it reads responses from them, one after the other, each by
    RFC 9112 ([Response.Resp], for any profile [rp]) for the method of its
    own request at hand.  A status below 200 leaves it at that request, any
    other takes it to its next one.

    Its state [cli] is what it has received and what it has read; the place,
    the number and the response of each event are its own.  Neither the
    places at which HAProxy wrote, nor the source of a response, nor the
    server is looked at.  [Reads_own] says what holds of such a state by its
    own steps alone.

    [client_matches]: when the octets are response texts ([Speaks]), the
    client's events are the first events of the writer, with the same places
    and numbers, and each response is the one written, octet for octet in
    its fields.  Its proof uses that responses are read in one way
    ([Response.resp_unique]) and that the strict reader finds no fold
    ([HFExact.fields_exact]).

    This is the part of IV-O417 that the first hop needs.  Not modelled: what
    the client does with a response, when it closes, 101 and tunnels, and a
    response of which only a part has come: the state has the octets, but no
    record of a read that is not complete.  No program is here, and no
    axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Prefix SpRun Response H1Ser HSExec HFExact HFOctets.
From FvHttp Require ESBytesRFC.
From IVLife Require Import HapFwdObs HapRelay HapRespObs HapRespOut HapClose RespCut RespEvents HccExpand HapInterim HccInterim HccFeed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** One text is read in one way, with its fields as they are *)
Lemma resp_agree rp eof m x r y c r' y' c' : Response.Resp rstrict eof m x r y c -> Response.Resp rp eof m x r' y' c' ->
  y' = y /\ rsp_version r' = rsp_version r /\ rsp_status r' = rsp_status r /\ rsp_fields r' = rsp_fields r /\ rsp_body r' = rsp_body r /\ (rsp_trailers r = [] -> rsp_trailers r' = []).
Proof.
  intros B A. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ B A) as [(V & S & _ & _ & BD & Tr) <-]. split; [reflexivity|]. do 2 (split; [congruence|]). split; [|split; [congruence|intros E; rewrite E in Tr; exact (sim_nil _ Tr)]].
  inversion A as [? ? ? ? ? ? ? ? ? ? ? ? HA]; inversion B as [? ? ? ? ? ? ? ? ? ? ? ? HB]; subst; cbn [rsp_fields].
  inversion HA as [? ? ? ? ? ? ? ? EA _ FA]; inversion HB as [? ? ? ? ? ? ? ? EB _ FB]; subst. pose proof (pline_mono _ _ (profile_le_strict (rp_base rp)) _ _ _ _ EB) as E'.
  rewrite E' in EA. injection EA as _ <-. exact (proj1 (fields_exact _ _ _ _ _ _ FB _ _ _ FA)).
Qed.

(** What a client's record of a response has in common with the one written. *)
Definition Same_rsp (v w : response) : Prop := rsp_version v = rsp_version w /\ rsp_status v = rsp_status w /\ rsp_fields v = rsp_fields w /\ rsp_body v = rsp_body w /\ (rsp_trailers w = [] -> rsp_trailers v = []).

(** ** The client *)
Record cread := Cr { cr_ev : ev; cr_rsp : response }.
Record cli := Cli { c_got : bytes; c_log : list cread }.
Definition cli0 : cli := Cli [] [].
Definition c_evs (k : cli) : list ev := map cr_ev (c_log k).
(** Where it reads on, and the number of its request at hand. *)
Definition c_pos (k : cli) : nat := stop 0 (c_evs k).
Definition c_here (k : cli) : nat := length (finals (c_evs k)).
Section CLIENT.
Variables (rp : RProfile) (qs : list request).
(** [sent]: how many octets it has written.  It reads a response for a
    request only when it has begun to write that request. *)
Inductive creads (sent : nat) : cli -> cli -> Prop :=
| CTake got log q v rest c : let k := Cli got log in nth_error qs (c_here k) = Some q -> xlen (c_here k) (map ser qs) < sent ->
    Response.Resp rp false (req_method q) (skipn (c_pos k) got) v rest c ->
    creads sent k (Cli got (log ++ [Cr (Ev (c_here k) (200 <=? rsp_status v) (c_pos k, length got - length rest)) v])).

Record Reads_own (sent : nat) (k : cli) : Prop := mkReads_own {
  ro_pos : c_pos k <= length (c_got k);
  ro_run : HapRelay.Run 0 (map ev_at (c_evs k)) (c_pos k);
  ro_cnt : Counted (c_evs k);
  ro_each : forall n r, nth_error (c_log k) n = Some r -> snd (ev_at (cr_ev r)) <= length (c_got k) /\ ev_fin (cr_ev r) = (200 <=? rsp_status (cr_rsp r)) /\
    exists q c, nth_error qs (ev_no (cr_ev r)) = Some q /\ xlen (ev_no (cr_ev r)) (map ser qs) < sent /\ Response.Resp rp false (req_method q) (skipn (fst (ev_at (cr_ev r))) (c_got k)) (cr_rsp r) (skipn (snd (ev_at (cr_ev r))) (c_got k)) c }.
Lemma resp_some rp0 m r rest c : ~ Response.Resp rp0 false m [] r rest c.
Proof. intros H. apply rsp_octets in H as (u & E & U). destruct (U false) as (N & _). destruct u; [exact (N eq_refl)|discriminate E]. Qed.
Lemma resp_more rp0 m x r rest c y : Response.Resp rp0 false m x r rest c -> Response.Resp rp0 false m (x ++ y) r (rest ++ y) c.
Proof. apply ESBytesRFC.resp_app. Qed.
Lemma skipn_low {T : Type} (l y : list T) n : n <= length l -> skipn n (l ++ y) = skipn n l ++ y.
Proof. intros L. rewrite skipn_app. replace (n - length l) with 0 by lia. reflexivity. Qed.
Lemma run_stop l : forall a z, HapRelay.Run a (map ev_at l) z -> stop a l = z.
Proof. unfold stop. induction l as [|x l IH]; intros a z R; cbn [map fold_left HapRelay.Run] in *; [exact R|]. destruct (ev_at x) as [p q]. destruct R as (_ & _ & R). exact (IH _ _ R). Qed.

(** *** By its own steps *)
Lemma own0 sent : Reads_own sent cli0.
Proof. split; [apply le_n|constructor|exact counted_nil|intros [|n] r E; discriminate E]. Qed.
Lemma own_more sent sent' got x log : sent <= sent' -> Reads_own sent (Cli got log) -> Reads_own sent' (Cli (got ++ x) log).
Proof.
  intros Le [P1 P2 P3 P4]. unfold c_pos, c_evs in *. cbn [c_got c_log] in *. split; unfold c_pos, c_evs; cbn [c_got c_log]; [rewrite length_app; lia|exact P2|exact P3|]. intros n r E. destruct (P4 n r E) as (A & Fi & q & c & Q & L & H).
  split; [rewrite length_app; lia|]. split; [exact Fi|]. exists q, c. split; [exact Q|]. split; [lia|].
  pose proof (run_le _ _ _ P2 (ev_at (cr_ev r)) (in_map ev_at _ _ (in_map cr_ev _ _ (nth_error_In _ _ E)))) as B. rewrite !skipn_low by lia. exact (resp_more _ _ _ _ _ _ x H).
Qed.
Lemma own_take sent k k' : Reads_own sent k -> creads sent k k' -> Reads_own sent k'.
Proof.
  intros [P1 P2 P3 P4] S. destruct S as [got log q v rest c k0 Q L H]. subst k0. cbn [c_got c_log] in *. set (a := c_pos (Cli got log)) in *. set (i := c_here (Cli got log)) in *.
  pose proof H as H0. apply rsp_octets in H0 as (u & E & U). destruct (U false) as (Nu & _). assert (Lu : 0 < length u) by (destruct u; [congruence|cbn; lia]).
  assert (Lg : length got - a = length u + length rest) by (rewrite <- length_skipn, E, length_app; reflexivity). set (b := length got - length rest). assert (Sk : skipn b got = rest).
  { replace b with (a + length u) by (unfold b; lia). rewrite Nat.add_comm, <- List.skipn_skipn, E. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  assert (Ev' : c_evs (Cli got (log ++ [Cr (Ev i (200 <=? rsp_status v) (a, b)) v])) = c_evs (Cli got log) ++ [Ev i (200 <=? rsp_status v) (a, b)]) by (unfold c_evs; cbn [c_log]; rewrite map_app; reflexivity).
  assert (Po : c_pos (Cli got (log ++ [Cr (Ev i (200 <=? rsp_status v) (a, b)) v])) = b) by (unfold c_pos; rewrite Ev'; unfold stop; rewrite fold_left_app; reflexivity).
  split; cbn [c_got c_log].
  - rewrite Po. unfold b. lia.
  - rewrite Po, Ev', map_app. cbn [map ev_at]. apply run_snoc; [exact P2|unfold b; lia].
  - rewrite Ev'. apply counted_snoc; [exact P3|reflexivity].
  - intros n r En. destruct (nth_snoc _ _ _ _ En) as [En'|(_ & ->)]; [exact (P4 n r En')|]. cbn [cr_ev cr_rsp ev_at ev_fin ev_no fst snd]. split; [unfold b; lia|]. split; [reflexivity|]. exists q, c. rewrite Sk. auto.
Qed.
End CLIENT.

(** ** The octets of a writer of responses *)
Section MATCH.
Variables (rp : RProfile) (qs : list request) (out : bytes) (E : list ev).
(** Event [x] of the writer is, for request number [ev_no x], the text of
    the response [w], by the strict grammar. *)
Definition Says (x : ev) (q : request) (w : response) : Prop := exists c, forall rest, Response.Resp rstrict false (req_method q) (at_place out (ev_at x) ++ rest) w rest c.
Record Speaks : Prop := mkSpeaks {
  sk_run : HapRelay.Run 0 (map ev_at E) (length out); sk_cnt : Counted E;
  sk_each : forall p x q, nth_error E p = Some x -> nth_error qs (ev_no x) = Some q -> exists w, Says x q w /\ ev_fin x = (200 <=? rsp_status w) }.
Variables (sent : nat) (k : cli).
Hypotheses (Ro : Reads_own rp qs sent k) (Sk : Speaks) (Le : starts (c_got k) out).
Lemma one_read n r : nth_error (c_log k) n = Some r -> firstn n (c_evs k) = firstn n E ->
  exists x, nth_error E n = Some x /\ cr_ev r = x /\ exists q, nth_error qs (ev_no x) = Some q /\ forall w, Says x q w -> Same_rsp (cr_rsp r) w.
Proof.
  intros En Fr. destruct Ro as [P1 P2 P3 P4], Sk as [S1 S2 S3], Le as (z & Eo). destruct (P4 n r En) as (Lb & Fi & q & c & Q & _ & H). pose proof (map_nth_error cr_ev _ _ En) as Ev'. fold (c_evs k) in Ev'.
  pose proof (run_start _ _ _ _ _ P2 Ev') as Sa. pose proof (run_le _ _ _ P2 (ev_at (cr_ev r)) (in_map ev_at _ _ (nth_error_In _ _ Ev'))) as Ba. destruct (nth_error E n) as [x|] eqn:Ex.
  - pose proof (run_start _ _ _ _ _ S1 Ex) as Sx. rewrite <- Fr, <- Sa in Sx. pose proof (run_le _ _ _ S1 (ev_at x) (in_map ev_at _ _ (nth_error_In _ _ Ex))) as Bx.
    pose proof (S2 n x Ex) as Nx. rewrite <- Fr, <- (P3 n _ Ev') in Nx. apply (resp_more _ _ _ _ _ _ z) in H.
    assert (Hx : Response.Resp rp false (req_method q) (at_place out (ev_at x) ++ skipn (snd (ev_at x)) out) (cr_rsp r) (skipn (snd (ev_at (cr_ev r))) (c_got k) ++ z) c).
    { replace (at_place out (ev_at x) ++ skipn (snd (ev_at x)) out) with (skipn (fst (ev_at (cr_ev r))) (c_got k) ++ z); [exact H|]. rewrite <- skipn_low, <- Eo, <- Sx by lia. unfold at_place.
      rewrite <- (firstn_skipn (snd (ev_at x) - fst (ev_at x)) (skipn (fst (ev_at x)) out)) at 1. f_equal. rewrite List.skipn_skipn. f_equal. lia. }
    assert (Al : forall w, Says x q w -> snd (ev_at (cr_ev r)) = snd (ev_at x) /\ Same_rsp (cr_rsp r) w).
    { intros w (c1 & W). destruct (resp_agree _ _ _ _ _ _ _ _ _ _ (W _) Hx) as (Er & R). split; [|exact R]. apply (f_equal (@length _)) in Er. rewrite Eo in Er. rewrite length_app, !length_skipn, length_app in Er. rewrite Eo, length_app in Bx. lia. }
    exists x. split; [reflexivity|]. destruct (S3 n x q Ex ltac:(rewrite Nx; exact Q)) as (w & W & Fw). destruct (Al w W) as (Eb & _ & St & _).
    split; [|exists q; split; [rewrite Nx; exact Q|intros w' W'; exact (proj2 (Al w' W'))]]. destruct (cr_ev r) as [n1 f1 [a1 b1]], x as [n2 f2 [a2 b2]]. cbn [ev_no ev_fin ev_at fst snd] in *. congruence.
  - exfalso. apply nth_error_None in Ex. rewrite (firstn_all2 E Ex) in Fr. rewrite Fr, (run_stop _ _ _ S1) in Sa. rewrite skipn_all2 in H by (rewrite Sa, Eo, length_app; lia). exact (resp_some _ _ _ _ _ H).
Qed.
Lemma fronts n : n <= length (c_log k) -> firstn n (c_evs k) = firstn n E.
Proof.
  induction n as [|n IH]; intros L; [reflexivity|]. destruct (nth_some (c_log k) n L) as (r & En). specialize (IH ltac:(lia)). destruct (one_read n r En IH) as (x & Ex & Er & _).
  rewrite (firstn_at _ _ _ Ex), <- IH. apply firstn_at. rewrite <- Er. exact (map_nth_error cr_ev _ _ En).
Qed.
Theorem client_matches : c_evs k = firstn (length (c_evs k)) E /\ forall n r, nth_error (c_log k) n = Some r ->
  exists x, nth_error E n = Some x /\ cr_ev r = x /\ exists q, nth_error qs (ev_no x) = Some q /\ forall w, Says x q w -> Same_rsp (cr_rsp r) w.
Proof.
  split.
  - rewrite <- (List.firstn_all (c_evs k)) at 1. unfold c_evs at 1 3. rewrite length_map. exact (fronts _ (le_n _)).
  - intros n r En. exact (one_read n r En (fronts n (Nat.lt_le_incl _ _ (nth_lt _ _ _ En)))).
Qed.
End MATCH.
