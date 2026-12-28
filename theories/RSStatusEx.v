(** The same status, and what it leaves open (RS12, RS17, RS20). *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Spec SpRun Response RSer HFContext HFOctets HFServerRead HFClientRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefRelay RefRelayJoint RefClosed RefClosedEx.
From FvHttp Require Exec Main HFUri RefUser RefRelayConform RefOriginRun RefLife RefWalk RSFate.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSHops RSTwo RSVerdict RSWhole RSStatus RSEx.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation B := HFUri.B.
Import Stdlib.Strings.String.StringSyntax.

(** ** The first status on the wire *)
Definition status_at (x : bytes) := decimal_value (firstn 3 (skipn 9 x)).
Definition starts x st := 12 <= length x /\ status_at x = st.
Lemma starts_more x y st : starts x st -> starts (x ++ y) st.
Proof.
  intros [L E]. split; [rewrite length_app; lia|]. unfold status_at in *. rewrite skipn_app, firstn_app, length_skipn. replace (3 - (length x - 9)) with 0 by lia. cbn [firstn]. now rewrite app_nil_r.
Qed.
Lemma strip_ends raw c : strip_cr raw = Some c -> raw = c ++ [CR].
Proof.
  unfold strip_cr. destruct (rev raw) as [|b r] eqn:E; [discriminate|]. destruct (byte_eqb b CR) eqn:B; [|discriminate]. intros [= <-].
  apply byte_eqb_eq in B. subst b. rewrite <- (rev_involutive raw), E. reflexivity.
Qed.
Lemma strict_ends pos x c x1 : pline strict pos x = LOk c x1 -> x = c ++ CR :: LF :: x1.
Proof.
  replace (pline strict pos x) with (Spec.line false false x) by now destruct pos. rewrite line_nocr. unfold next_line. destruct (split_lf x) as [[raw x']|] eqn:E; [|discriminate].
  destruct (strip_cr raw) as [c'|] eqn:Es; [|discriminate]. intros [= <- <-]. apply split_lf_spec in E as [-> _]. apply strip_ends in Es. subst raw. now rewrite <- app_assoc.
Qed.
Lemma head_starts x ver st rs fs x' : RHead rstrict x ver st rs fs x' -> starts x st.
Proof.
  destruct 1 as [x c x1 ver st rs fs x' P S _]. apply strict_ends in P. inversion S as [v s r V Q _|? ? ? ? ? X]; subst; [|discriminate X].
  pose proof (version_len _ V) as Lv. pose proof (status_len _ Q) as Ls. apply starts_more. unfold starts, status_at.
  split; [rewrite length_app; cbn [length]; rewrite length_app; cbn [length]; lia|]. rewrite skipn_app, Lv, skipn_all2 by lia. cbn [app Nat.sub skipn]. rewrite firstn_app, Ls, Nat.sub_diag, firstn_all2 by lia. cbn [firstn]. now rewrite app_nil_r.
Qed.
Lemma octets_start m u r k : RspOctets rstrict m u r k -> starts u (rsp_status r).
Proof.
  intros O. destruct (O true) as [_ X]. specialize (X []). cbv beta in X. rewrite app_nil_r in X. inversion X as [? maj minor st rs fs x1 body tr x' c0 c H]; subst. exact (head_starts _ _ _ _ _ _ H).
Qed.
Lemma wrote_start m up r g u d k : Wrote m up (r :: g) u d k -> starts u (rsp_status r).
Proof.
  intros W. inversion W as [? ? ? O|? ? (minor & st & rs & fs & h & H & _ & _ & E & _)|? ? ? ? ? ? ? O]; subst; [exact (octets_start _ _ _ _ O)| |apply starts_more; exact (octets_start _ _ _ _ O)].
  rewrite E. exact (head_starts _ _ _ _ _ _ H).
Qed.
Lemma pre_starts c s : SRun c sfresh s -> forall r t, In (r, t) (s_pre s) -> starts t (rsp_status r).
Proof.
  induction 1 as [|s s' _ IH H]; intros r1 t1 I; [destruct I|]. destruct H; cbn [s_pre] in I; try exact (IH _ _ I); try (destruct I; fail).
  apply in_app_iff in I as [I|[[= <- <-]|[]]]; [exact (IH _ _ I)|]. eapply octets_start. eassumption.
Qed.
Lemma replies_start l gs v k : Replies l gs v k -> match gs with (r :: _) :: _ => starts v (rsp_status r) | [] => v = [] | _ => False end.
Proof.
  induction 1 as [|l gs v a g u k _ IH Rp]; [reflexivity|]. destruct gs as [|[|r g0] gs]; cbn [app]; [|exact IH|now apply starts_more].
  subst v. destruct g as [|r g]; [destruct a as [q|st m|m]; [destruct Rp as (d & W); inversion W|destruct Rp as (r0 & d & X & _); discriminate X..]|].
  destruct a as [q|st m|m]; [destruct Rp as (d & W)|destruct Rp as (r0 & d & [= -> ->] & _ & W)..]; exact (wrote_start _ _ _ _ _ _ _ W).
Qed.
(** What a server has written, twelve octets of it, tells the status of its
    first response. *)
Theorem first_status c s : SRun c sfresh s -> 12 <= length (s_out s) -> exists r g, nth_error (vgroups s) 0 = Some (r :: g) /\ rsp_status r = status_at (s_out s).
Proof.
  intros R L. destruct (si_said _ _ (run_inv _ _ _ (fresh_inv c) R)) as (k & u & E & Rp & _). apply replies_start in Rp.
  assert (S : exists r g, nth_error (vgroups s) 0 = Some (r :: g) /\ starts (s_out s ++ s_left s) (rsp_status r)).
  { rewrite E. unfold vgroups. destruct (s_said s) as [|[|r g] gs]; cbn [app nth_error]; [|destruct Rp|exists r, g; split; [reflexivity|now apply starts_more]].
    subst u. destruct (s_pre s) as [|[r0 t0] p] eqn:P; [apply app_eq_nil in E as [E _]; rewrite E in L; inversion L|]. exists r0, (map fst p). split; [reflexivity|].
    cbn [app]. change (pre_text ((r0, t0) :: p)) with (t0 ++ pre_text p). apply starts_more. apply (pre_starts _ _ R r0 t0). rewrite P. now left. }
  destruct S as (r & g & G & _ & S). exists r, g. split; [exact G|]. rewrite <- S. exact (proj2 (starts_more _ _ _ (conj L eq_refl))).
Qed.

(** ** One request, one answer, two verdicts *)
Definition one_get := match RefUser.user_session (B "GET") (B "/") (B "a") [] false false false 1 true with Some u => u | None => RefUser.mkUser cfresh [] true None true end.
Definition lose_up y := let '(Sys u g t r ds) := y in match fst (relay_next r) with ReadUp => Sys u g (t ++ [UpEnded ELost]) (relay_did r (UpEnds ELost)) (joins (UpEnded ELost) ds) | _ => y end.
Lemma lose_closed u0 y : RefClosed.Closed u0 y -> RefClosed.Closed u0 (lose_up y).
Proof.
  intros C. destruct y as [u g t r ds]. unfold lose_up. destruct (fst (relay_next r)) eqn:N; try exact C. eapply CL_move; [exact C|]. apply MV_relay_does; [rewrite N; constructor; discriminate|exact I].
Qed.
Definition asked := without_desk 12 (system_open one_get).
Definition desk_goes n y := Nat.iter n desk_turn y.
Lemma desk_goes_closed u0 n y : RefClosed.Closed u0 y -> RefClosed.Closed u0 (desk_goes n y).
Proof. intros C. induction n as [|n IH]; [exact C|]. cbn. now apply desk_turns. Qed.
Definition lost_unread := without_desk 12 (lose_up asked).
Definition lost_answered := without_desk 12 (lose_up (desk_goes 8 asked)).
Theorem lost_same : RefUser.u_conn one_get = cfresh /\ RefClosed.Closed one_get lost_unread /\ RefClosed.Closed one_get lost_answered /\
  y_user lost_unread = y_user lost_answered /\ y_gone lost_unread = y_gone lost_answered /\ y_trace lost_unread = y_trace lost_answered /\ y_relay lost_unread = y_relay lost_answered /\
  map (fun p => (fst p, rsp_status (snd p))) (c_got (side lost_unread)) = [(0, 502)] /\
  map (fun p => (in_of (fst p), out_of (fst p))) (y_desks lost_unread) = [([], [])] /\
  map (fun p => (length (in_of (fst p)), status_at (out_of (fst p)))) (y_desks lost_answered) = [(39, 200)].
Proof.
  split; [vm_compute; reflexivity|]. split; [apply without_closed, lose_closed, without_closed; constructor|]. split; [apply without_closed, lose_closed, desk_goes_closed, without_closed; constructor|].
  repeat split; vm_compute; reflexivity.
Qed.

Lemma finished r w : tracks r w -> r_phase r = Finishing -> retired (length (s_log (w_srv w))) (w_ups w).
Proof.
  destruct 1 as [| ? ? ? ph ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? _ _ _ _ _ _ _ _ Ft|r w _ Rt]; cbn [r_phase]; intros F; [discriminate F| |exact Rt].
  subst ph. destruct Ft as [([X|X] & _)|[X _]]; discriminate X.
Qed.
(** The proxy has one connection upstream, and is through with it. *)
Lemma one_upstream y svs w v : stands y svs w -> r_phase (y_relay y) = Finishing -> d_ups (ledger (y_trace y)) = [(0, v)] ->
  exists k, w_ups w = [(0, k)] /\ c_out k = u_sent v /\ c_mode k = MClosed.
Proof.
  intros (_ & R & _) F D. pose proof (RefRelayConform.rr_same _ _ _ R) as Sm. pose proof (co_wires _ _ _ Sm) as E. apply (f_equal d_ups) in E. rewrite F in E. cbn [shown wires_of d_ups] in E. rewrite D in E.
  destruct (w_ups w) as [|[i k] [|? ?]] eqn:U; try discriminate E. injection E as -> E. exists k. split; [reflexivity|]. split; [now rewrite <- E|].
  refine (proj2 (finished _ _ (co_tracks _ _ _ Sm) F 0 k _)). rewrite U. now left.
Qed.
(** The user has a 502.  The proxy has sent the request on, whole, and lost
    the connection.  Whether the origin server had read the request is
    known to neither. *)
Theorem unread_any svs w : stands lost_unread svs w -> RSFate.Kept w -> TGap J11 (both_hops (side lost_unread) w svs).
Proof.
  intros S0 K. apply (stands_gap _ _ _ S0 K). intros [_ T].
  assert (D : exists v, d_ups (ledger (y_trace lost_unread)) = [(0, v)] /\ u_sent v <> []) by (eexists; split; [vm_compute; reflexivity|discriminate]). destruct D as (v & D & Nv).
  destruct (one_upstream _ _ _ _ S0 ltac:(vm_compute; reflexivity) D) as (k & Uk & Ok & _). assert (N : nth_error (w_ups w) 0 = Some (0, k)) by now rewrite Uk.
  destruct (stands_joined _ _ _ S0) as (_ & _ & Up). destruct (Up _ _ _ N) as (Ju & _ & _). destruct (conn_ends _ _ _ _ Ju) as (Kr & Sr & _). destruct S0 as (B & _ & _ & _ & Ds).
  assert (Q : 0 < length (c_sent k)).
  { pose proof (ki_texts _ _ (krun_inv _ _ _ (cfresh_inv upc) Kr)) as Tx. destruct (c_sent k); [|cbn; lia]. exfalso. apply Nv. rewrite <- Ok. remember (c_out k ++ c_left k) as t eqn:X. destruct (c_out k); [reflexivity|]. rewrite X in Tx. inversion Tx. }
  destruct (T 0 0 k N 0 Q) as ((q & Lg & _) & _). destruct (server_at svs 0) as [s past] eqn:E. cbn [fst] in *.
  assert (A : s_all s = []).
  { destruct (nth_error svs 0) as [p|] eqn:N2; [|unfold server_at in E; rewrite nth_overflow in E by (now apply nth_error_None); now injection E as <- _].
    pose proof (nth_error_nth _ _ fresh_server N2) as E2. unfold server_at in E. rewrite E in E2. subst p.
    assert (N3 : exists h dk, nth_error (y_desks lost_unread) 0 = Some (h, dk) /\ in_of h = []) by (do 2 eexists; split; vm_compute; reflexivity). destruct N3 as (h & dk & N3 & I).
    destruct (Ds _ _ _ _ _ N3 N2) as (_ & _ & X & _). now rewrite X. }
  pose proof (si_reads _ _ (run_inv _ _ _ (fresh_inv _) Sr)) as Sq. rewrite A in Sq. destruct (s_log s) as [|a l]; [discriminate Lg|]. injection Lg as ->.
  assert (H : exists rl fs x1, Head lenient_req [] rl fs x1) by (inversion Sq; subst; eapply req_head; eassumption). destruct H as (rl & fs & x1 & H). inversion H as [x x2 ? ? ? _ P|x c x2 ? ? ? P]; subst; vm_compute in P; discriminate P.
Qed.
Theorem unread_gap : exists svs w, stands lost_unread svs w /\ RSFate.Kept w /\ TGap J11 (both_hops (side lost_unread) w svs).
Proof. destruct lost_same as (U & C & _). destruct (closed_exact _ _ U C) as (svs & w & S0 & K & _). exists svs, w. auto using unread_any. Qed.
(** And here it had, and answered 200: the same user, the same proxy, the
    same events at the proxy, the same 502. *)
Theorem answered_any svs w : stands lost_answered svs w -> RSFate.Kept w -> TSafe J11 (both_hops (side lost_answered) w svs).
Proof.
  intros S0 K. apply (stands_exact _ _ _ S0 K).
  assert (D : exists v, d_ups (ledger (y_trace lost_answered)) = [(0, v)]) by (eexists; vm_compute; reflexivity). destruct D as (v & D).
  destruct (one_upstream _ _ _ _ S0 ltac:(vm_compute; reflexivity) D) as (k & Uk & _ & Mk). assert (N : nth_error (w_ups w) 0 = Some (0, k)) by now rewrite Uk.
  destruct (stands_joined _ _ _ S0) as (Jr & Jd & Up). destruct S0 as (B & R & _ & _ & Ds). pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
  assert (A : exists q r, c_sent (side lost_answered) = [q] /\ plain q /\ got_of 0 (c_got (side lost_answered)) = [r] /\ rsp_status r = 502).
  { do 2 eexists. split; [vm_compute; reflexivity|]. split; [apply plainb_ok; vm_compute; reflexivity|]. split; vm_compute; reflexivity. }
  destruct A as (q & r & Sq & Pq & Gr & Sr). assert (Hf : has_final (got_of 0 (c_got (side lost_answered))) = true) by (rewrite Gr; unfold has_final, XOneH13.has_final; cbn; now rewrite Sr).
  pose proof (jo_whole _ _ Jd _ Hf) as G. rewrite Gr in G.
  assert (T : nth_error (s_log (w_srv w)) 0 = Some (Took q)).
  { pose proof (RefWalk.walk_expects _ _ _ (RefRelayConform.rr_machine _ _ _ R)) as Ep.
    destruct (answered_how hop relay_dec BySent _ _ _ _ r (fun _ X => X) Ep G (or_introl eq_refl) ltac:(now rewrite Sr)) as [(q1 & T)|[(st & a & _ & _ & E & I)|(_ & _ & h & I)]].
    - pose proof (jo_taken _ _ Jd _ _ T) as Q1. rewrite Sq in Q1. now injection Q1 as <-.
    - rewrite <- E, Sr in I. cbn [In unread] in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
    - apply relay_unread in I. rewrite Sr in I. cbn [In unread] in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I. }
  split.
  - intros i L. rewrite Sq in L. cbn in L. assert (i = 0) as -> by lia. split; [exists q; split; [exact T|exact (proj1 Pq)]|]. split; [exact (nth_lt _ _ _ G)|].
    split; left; [rewrite (nth_error_nth _ _ _ G), <- Gr|]; exact Hf.
  - intros c i k1 N1 j L. rewrite Uk in N1. destruct c as [|[|?]]; try discriminate N1. injection N1 as <- <-.
    destruct (lk_requests _ Lk _ _ _ N) as [Z|(q0 & q' & Sk & Sn & Fw)]; [rewrite Z in L; cbn in L; lia|]. rewrite Sk in L. cbn in L. assert (j = 0) as -> by lia.
    pose proof (seen_taken _ _ _ Sn (nth_lt _ _ _ T)) as T0. rewrite T in T0. injection T0 as <-.
    destruct (Up _ _ _ N) as (Ju & J & _). destruct (server_at svs 0) as [s past] eqn:E. cbn [fst] in *.
    assert (N3 : exists h dk, nth_error (y_desks lost_answered) 0 = Some (h, dk) /\ length (out_of h) = 38 /\ status_at (out_of h) = 200) by (do 2 eexists; split; [vm_compute; reflexivity|split; vm_compute; reflexivity]).
    destruct N3 as (h & dk & N3 & Lo & So).
    assert (N2 : nth_error svs 0 = Some (s, past)).
    { destruct (nth_error svs 0) as [p|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in N3; lia]. unfold server_at in E. rewrite (nth_error_nth _ _ _ N2) in E. now subst p. }
    destruct (Ds _ _ _ _ _ N3 N2) as (_ & Du & _ & Ao). destruct (conn_ends _ _ _ _ Ju) as (_ & Rs & _).
    destruct (first_status _ _ Rs ltac:(rewrite Ao; lia)) as (r0 & g0 & Gs & St). rewrite Ao, So in St.
    destruct (told_taken RefLife.origin RefOriginRun.early_decision BySent _ _ _ _ _ (fun _ X => X) origin_unread (RefWalk.du_expects _ _ _ _ Du) Gs (or_introl eq_refl) ltac:(rewrite St; split; [lia|cbn; lia]) ltac:(now rewrite St)) as (q2 & T2).
    pose proof (jo_taken _ _ J _ _ T2) as Q2. rewrite Sk in Q2. injection Q2 as <-.
    destruct (conn_request_text _ _ _ _ _ _ _ Jr T (taken_exact _ _ _ _ _ _ Jr T)) as (? & ? & ? & ? & ? & ? & _ & _ & _ & Rq & _).
    split; [exists q'; split; [exact T2|exact (plain_passed _ _ _ _ _ _ Rq Fw Pq)]|]. split; [exact (nth_lt _ _ _ Gs)|].
    split; [left; rewrite (nth_error_nth _ _ _ Gs); unfold has_final, XOneH13.has_final; cbn; now rewrite St|right; unfold closed_down; now rewrite Mk].
Qed.
Theorem answered_safe : exists svs w, stands lost_answered svs w /\ RSFate.Kept w /\ TSafe J11 (both_hops (side lost_answered) w svs).
Proof. destruct lost_same as (U & _ & C & _). destruct (closed_exact _ _ U C) as (svs & w & S0 & K & _). exists svs, w. auto using answered_any. Qed.

(** ** No verdict from the user and the proxy alone (RS-F05, RS29) *)
(** All that the user and the proxy have: the whole state of the user's
    program, its connection and every octet on it included; whether it has
    ended; every event at the proxy, on either side, in order and with its
    octets; and the whole state of the proxy's program.  Of the origin
    servers, nothing. *)
Definition near y := (y_user y, y_gone y, y_trace y, y_relay y).
Inductive verdict := IsSafe | IsGap | IsViol | IsIll.
Definition gives v o := match v with IsSafe => TSafe J11 o | IsGap => TGap J11 o | IsViol => TViol J11 o | IsIll => TIll J11 o end.
Lemma gives_one v v' o : gives v o -> gives v' o -> v = v'.
Proof. destruct v, v'; try reflexivity; cbn [gives]; unfold TSafe, TGap, TViol, TIll; tauto. Qed.
(** Two executions that both can happen, the same to the user and to the
    proxy.  Each has machines behind it, and whichever these are, the first
    is open and the second is safe. *)
Theorem near_same : RefUser.u_conn one_get = cfresh /\ RefClosed.Closed one_get lost_unread /\ RefClosed.Closed one_get lost_answered /\ near lost_unread = near lost_answered /\
  (exists svs w, stands lost_unread svs w /\ RSFate.Kept w) /\ (forall svs w, stands lost_unread svs w -> RSFate.Kept w -> gives IsGap (both_hops (side lost_unread) w svs)) /\
  (exists svs w, stands lost_answered svs w /\ RSFate.Kept w) /\ (forall svs w, stands lost_answered svs w -> RSFate.Kept w -> gives IsSafe (both_hops (side lost_answered) w svs)).
Proof.
  destruct lost_same as (U & C1 & C2 & E1 & E2 & E3 & E4 & _). split; [exact U|]. split; [exact C1|]. split; [exact C2|]. split; [unfold near; congruence|].
  destruct unread_gap as (s1 & w1 & A1 & B1 & _), answered_safe as (s2 & w2 & A2 & B2 & _). split; [eauto|]. split; [exact unread_any|]. split; [eauto|exact answered_any].
Qed.
(** So no function of these is right about both, with any machines behind
    the two; *)
Theorem no_near_pair (f : _ -> verdict) s1 w1 s2 w2 : stands lost_unread s1 w1 -> RSFate.Kept w1 -> stands lost_answered s2 w2 -> RSFate.Kept w2 ->
  ~ (gives (f (near lost_unread)) (both_hops (side lost_unread) w1 s1) /\ gives (f (near lost_answered)) (both_hops (side lost_answered) w2 s2)).
Proof.
  intros A1 B1 A2 B2 [G1 G2]. destruct near_same as (_ & _ & _ & E & _ & X1 & _ & X2). pose proof (gives_one _ _ _ G1 (X1 _ _ A1 B1)) as F1. pose proof (gives_one _ _ _ G2 (X2 _ _ A2 B2)) as F2. rewrite E in F1. congruence.
Qed.
(** and none is right about every execution, not even if for each it may be
    right about some machines behind it only. *)
Theorem no_near_verdict : ~ exists f : _ -> verdict, forall u0 y, RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y ->
  exists svs w, stands y svs w /\ RSFate.Kept w /\ gives (f (near y)) (both_hops (side y) w svs).
Proof.
  intros (f & H). destruct near_same as (U & C1 & C2 & _). destruct (H _ _ U C1) as (s1 & w1 & A1 & B1 & G1), (H _ _ U C2) as (s2 & w2 & A2 & B2 & G2). exact (no_near_pair f _ _ _ _ A1 B1 A2 B2 (conj G1 G2)).
Qed.

(** ** Answered on the header section alone *)
(** The user asks for a 100 before it sends the content, and the proxy
    says 417 at once: a final answer to the request, and a correct one.
    The content is never sent, so nobody has read the request whole. *)
Definition one_put := match RefUser.user_session (B "PUT") (B "/") (B "a") (B "xyz") false true false 1 true with Some u => u | None => RefUser.mkUser cfresh [] true None true end.
Definition told_early := without_desk 12 (system_open one_put).
Lemma never_came y svs w : stands y svs w -> r_phase (y_relay y) = Finishing -> d_ups (ledger (y_trace y)) = [] -> 0 < length (c_sent (side y)) ->
  Exec.spec lenient_req (d_came (ledger (y_trace y))) = ONeedMore -> w_ups w = [] /\ ~ Through y svs w.
Proof.
  intros S0 F D L M. destruct (stands_joined _ _ _ S0) as (Jr & _ & _). destruct S0 as (_ & R & _). pose proof (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R)) as E. rewrite F in E. cbn [shown] in E.
  pose proof (f_equal d_ups E) as E1. cbn [wires_of d_ups] in E1. rewrite D in E1. split; [now destruct (w_ups w)|]. intros [T _]. destruct (T 0 L) as ((q & Lg & _) & _).
  destruct (conn_split _ _ _ _ _ _ Jr Lg) as (u & y0 & Ea & Tx & _ & (z & c & Rq)). cbn [firstn] in Tx. inversion Tx; subst u. cbn [app] in Ea. subst y0.
  apply (f_equal d_came) in E. cbn [wires_of d_came] in E. rewrite E in Rq. apply Main.spec_complete in Rq as (r' & c' & Rq & _). rewrite M in Rq. discriminate Rq.
Qed.
Theorem early_gap : RefUser.u_conn one_put = cfresh /\ RefClosed.Closed one_put told_early /\ map (fun p => (fst p, rsp_status (snd p))) (c_got (side told_early)) = [(0, 417)] /\
  exists svs w, stands told_early svs w /\ RSFate.Kept w /\ w_ups w = [] /\ TGap J11 (both_hops (side told_early) w svs).
Proof.
  assert (U : RefUser.u_conn one_put = cfresh) by (vm_compute; reflexivity). assert (C : RefClosed.Closed one_put told_early) by (apply without_closed; constructor).
  split; [exact U|]. split; [exact C|]. split; [vm_compute; reflexivity|].
  destruct (closed_exact _ _ U C) as (svs & w & S0 & K & _ & G). exists svs, w. split; [exact S0|]. split; [exact K|].
  assert (X : w_ups w = [] /\ ~ Through told_early svs w).
  { apply never_came; [exact S0|vm_compute; reflexivity|vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|vm_compute; reflexivity]. }
  split; [exact (proj1 X)|]. apply G. exact (proj2 X).
Qed.
