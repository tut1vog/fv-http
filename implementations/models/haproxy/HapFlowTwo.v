(** * DELTA-O97 (file HapFlowTwo): responses that were sent on in parts

    Executions of [HapFlow], from the start, with one client and one connection:

    - [part_then_whole]: the head and three octets of a content of five have
      arrived, HAProxy has read two and written the head and one.  From this
      moment there are two ways on.  Either the rest comes, HAProxy reads it,
      and the connection goes back to the pool while the client still lacks
      octets, and gets them later; or the connection ends there, the client
      keeps the head and two octets, and the connection is not in the pool;
    - [until_close]: no length in the head: the client is told that its
      connection ends, gets what comes, and the end of the connection to the
      server is the end of the content.

    So the states of which [HapFlowSays] speaks are reached.  The octets are
    chosen; no program was run.  The tactics [fl_*] take one step each and are
    used again in the joint execution ([HapFlowServe]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts HapNormal HapPool HapPoolLine HapPoolFacts HapPoolTwo HapPart HapFlow HapFlowFacts HapFlowSays.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation b := String.list_byte_of_string (only parsing).
Local Abbreviation Frun := (frun unit stg kfw 1024 thr0 3).
Local Abbreviation Fstep := (fstep unit stg kfw 1024 thr0 3).
Local Abbreviation Mstep := (mstep unit stg kfw 1024 thr0 3).
Local Abbreviation Hstep := (hstep unit stg kfw 1024).

(** ** The state, as far as it is looked at *)
(** [rd] is being read on connection 0, [wr] is being written to client 0. *)
Definition at0 {T : Type} (v : option T) (i : nat) : option T := if i =? 0 then v else None.
(** From [f0] in any number of steps. *)
Inductive later (f0 : flow unit) : flow unit -> Prop :=
| LtHere : later f0 f0
| LtOn f f' : later f0 f -> Fstep f f' -> later f0 f'.
Lemma later_run f0 f : Frun f0 -> later f0 f -> Frun f.
Proof. intros R. induction 1 as [|f f' _ IH S]; [exact R|exact (FRS _ _ _ _ _ _ _ _ IH S)]. Qed.
Definition FAt (f0 : flow unit) (d : view) (rd : option reading) (wr : option writing) : Prop := exists f, later f0 f /\ Sees (f_m f) d /\ (forall c, f_rd f c = at0 rd c) /\ forall k, f_wr f k = at0 wr k.
Lemma put0 {T : Type} (v v' : option T) f i : (forall j, f j = at0 v j) -> put 0 v' f i = at0 v' i.
Proof. intros E. unfold put, at0 in *. destruct (i =? 0) eqn:Z; [reflexivity|]. now rewrite E, Z. Qed.
Lemma fl_pool f0 d d' rd wr : FAt f0 d rd wr -> (forall m, Sees m d -> exists m', Mstep m m' /\ Sees m' d') -> (rd <> None -> u_rd (vu0 d') = u_rd (vu0 d)) ->
  (wr <> None -> cs_out (vc0 d') = cs_out (vc0 d) /\ cs_keep (vc0 d') = cs_keep (vc0 d)) -> FAt f0 d' rd wr.
Proof.
  intros (f & R & V & Rd & Wr) Q H1 H2. destruct (Q _ V) as (m' & S & V'). exists (Flow m' (f_rd f) (f_wr f)). split; [|auto]. refine (LtOn _ _ _ R (FPool _ _ _ _ _ _ _ m' S _)). split.
  - intros c r E. rewrite Rd in E. unfold at0 in E. destruct c; [|discriminate E]. cbn in E. rewrite (se_up _ _ V), (se_up _ _ V'). apply H1. congruence.
  - intros k w E. rewrite Wr in E. unfold at0 in E. destruct k; [|discriminate E]. cbn in E. pose proof (se_cl _ _ V false) as X. pose proof (se_cl _ _ V' false) as Y. cbn in X, Y. rewrite X, Y. apply H2. congruence.
Qed.
Lemma fl_open f0 d wr a s sv h : FAt f0 d None wr -> u_own (vu0 d) = Some (0, a) -> cs_heap (vc0 d) a = Some s -> b_cur (u_back (vu0 d)) = Some sv -> s_put sv <> [] -> u_res (vu0 d) = false ->
  opens (meth_of (s_h sv)) (skipn (u_pos (vu0 d)) (u_in (vu0 d))) = Some h -> FAt f0 d (Some (Rdg 0 (so_no s) h 0)) wr.
Proof.
  intros (f & R & V & Rd & Wr) O H Cs Pu Re Op. exists (Flow (f_m f) (put 0 (Some (Rdg 0 (so_no s) h 0)) (f_rd f)) (f_wr f)). split; [|split; [exact V|split; [intros c; exact (put0 _ _ _ c Rd)|exact Wr]]].
  pose proof (se_up _ _ V 0) as U. pose proof (se_cl _ _ V false) as C. cbn in U, C. refine (LtOn _ _ _ R (FOpen _ _ _ _ _ _ f 0 0 a s sv h _ _ _ _ Pu _ _)); rewrite ?U, ?C; auto; try exact (Rd 0). unfold came. rewrite U. exact Op.
Qed.
Lemma fl_more f0 d wr r n : FAt f0 d (Some r) wr -> u_own (vu0 d) <> None -> r_k r < n -> n <= length (content (r_head r) (skipn (u_pos (vu0 d)) (u_in (vu0 d)))) -> in_bound (r_head r) n -> FAt f0 d (Some (Rdg (r_cl r) (r_no r) (r_head r) n)) wr.
Proof.
  intros (f & R & V & Rd & Wr) O Lt Le Ib. exists (Flow (f_m f) (put 0 (Some (Rdg (r_cl r) (r_no r) (r_head r) n)) (f_rd f)) (f_wr f)). split; [|split; [exact V|split; [intros c; exact (put0 _ _ _ c Rd)|exact Wr]]].
  pose proof (se_up _ _ V 0) as U. cbn in U. refine (LtOn _ _ _ R (FMore _ _ _ _ _ _ f 0 r n (Rd 0) _ Lt _ Ib)); [rewrite U; exact O|]. unfold came. rewrite U. exact Le.
Qed.
Lemma fl_last f0 d d' wr r n a s' : FAt f0 d (Some r) wr -> (forall m, Sees m d -> exists m', Mstep m m' /\ Sees m' d') -> oh_bound (r_head r) = BLen n -> r_k r = n -> u_own (vu0 d) = Some (0, a) -> r_cl r = 0 ->
  u_rd (vu0 d') = u_rd (vu0 d) ++ [RdEv (no_msg (u_back (vu0 d))) true (u_pos (vu0 d), u_pos (vu0 d) + (oh_len (r_head r) + n))] -> cs_heap (vc0 d') a = Some s' ->
  so_resp s' = Some (whole (r_head r) (firstn n (content (r_head r) (skipn (u_pos (vu0 d)) (u_in (vu0 d))))), oh_why (r_head r)) -> FAt f0 d' None wr.
Proof.
  intros (f & R & V & Rd & Wr) Q B Ek O Cl Er H Rs. destruct (Q _ V) as (m' & S & V'). exists (Flow m' (put 0 None (f_rd f)) (f_wr f)). split; [|split; [exact V'|split; [intros c; exact (put0 _ _ _ c Rd)|exact Wr]]].
  pose proof (se_up _ _ V 0) as U. pose proof (se_up _ _ V' 0) as U'. pose proof (se_cl _ _ V' false) as C. cbn in U, U', C. refine (LtOn _ _ _ R (FLast _ _ _ _ _ _ f 0 r n a s' m' (Rd 0) B Ek _ S _ _ _)); rewrite ?Cl, ?U, ?U', ?C; auto. unfold came. rewrite U. exact Rs.
Qed.
(** The head is made while the response is being read. *)
Lemma fl_head f0 d r a s : FAt f0 d (Some r) None -> cs_cur (vc0 d) = Some a -> cs_sent (vc0 d) = false -> cs_heap (vc0 d) a = Some s -> so_int s = [] -> r_cl r = 0 -> r_no r = so_no s -> may_write (r_head r) -> (oh_bound (r_head r) = BEnd -> cs_keep (vc0 d) = false) ->
  FAt f0 d (Some r) (Some (Wrg (so_no s) 0 (length (u_rd (vu0 d))) (u_pos (vu0 d)) (r_head r) (cs_keep (vc0 d)) 0)).
Proof.
  intros (f & R & V & Rd & Wr) Cu Se H Nt Cl No May Kp. eexists (Flow (f_m f) (f_rd f) (put 0 (Some _) (f_wr f))). split; [|split; [exact V|split; [exact Rd|intros k; exact (put0 _ _ _ k Wr)]]].
  pose proof (se_up _ _ V 0) as U. pose proof (se_cl _ _ V false) as C. cbn in U, C. rewrite <- U, <- C in *. refine (LtOn _ _ _ R (FHead _ _ _ _ _ _ f 0 a s 0 _ _ _ (Wr 0) Cu Se H Nt _ May Kp)). exact (RyNow _ f 0 s 0 r (Rd 0) Cl No).
Qed.
Lemma fl_pass f0 d rd w n : FAt f0 d rd (Some w) -> w_on w = 0 -> cs_cur (vc0 d) <> None -> w_n w < n -> n <= length (head_out (w_ka w) (w_head w)) + match rd with Some r => if w_rd w =? length (u_rd (vu0 d)) then r_k r else size_of (w_head w) | None => size_of (w_head w) end ->
  FAt f0 d rd (Some (with_n w n)).
Proof.
  intros (f & R & V & Rd & Wr) On Cu Lt Le. exists (Flow (f_m f) (f_rd f) (put 0 (Some (with_n w n)) (f_wr f))). split; [|split; [exact V|split; [exact Rd|intros k; exact (put0 _ _ _ k Wr)]]].
  pose proof (se_up _ _ V 0) as U. pose proof (se_cl _ _ V false) as C. cbn in U, C. refine (LtOn _ _ _ R (FPass _ _ _ _ _ _ f 0 w n (Wr 0) _ Lt _)); [now rewrite C|]. rewrite On, (Rd 0). unfold got. rewrite On, U. exact Le.
Qed.
Lemma fl_end f0 d d' rd w : FAt f0 d rd (Some w) -> (forall m, Sees m d -> exists m', Mstep m m' /\ Sees m' d') -> w_n w = length (head_out (w_ka w) (w_head w)) + size_of (w_head w) ->
  cs_wr (vc0 d') = cs_wr (vc0 d) ++ [WrEv (w_no w) true (length (cs_out (vc0 d)), length (cs_out (vc0 d)) + w_n w) (Some (w_rd w))] -> FAt f0 d' rd None.
Proof.
  intros (f & R & V & Rd & Wr) Q En Ew. destruct (Q _ V) as (m' & S & V'). exists (Flow m' (f_rd f) (put 0 None (f_wr f))). split; [|split; [exact V'|split; [exact Rd|intros k; exact (put0 _ _ _ k Wr)]]].
  pose proof (se_cl _ _ V false) as C. pose proof (se_cl _ _ V' false) as C'. cbn in C, C'. refine (LtOn _ _ _ R (FEnd _ _ _ _ _ _ f 0 w m' (Wr 0) S En _)). unfold to_client. rewrite C, C'. exact Ew.
Qed.
Definition flow0 : flow unit := still unit (mstart_of unit stg (fun _ => wreq)).
Lemma flow0_run : Frun flow0. Proof. apply FR0. eexists. split; [eexists; reflexivity|reflexivity]. Qed.
Lemma fl_start : FAt flow0 view0 None None.
Proof. exists flow0. split; [apply LtHere|]. split; [exact start_seen|]. split; intros []; reflexivity. Qed.

(** ** The steps, as in [HapPoolTwo] *)
Ltac fl_tidy V := match type of V with FAt _ ?d ?r ?w => let d1 := eval vm_compute in d in let E := fresh in assert (E : d = d1) by (vm_compute; reflexivity); rewrite E in V; clear E end.
Ltac fl_own := intros ? ? ?X; vm_compute in X; first [discriminate X|injection X as <- _; reflexivity].
Ltac fl_holds := intros [] ? ?X; vm_compute in X; first [discriminate X|injection X as <-; vm_compute; discriminate].
Ltac fl_plain := split; [split; vm_compute; intros; first [reflexivity|discriminate|assumption]|intros ?X; vm_compute in X; first [discriminate X|repeat split; vm_compute; reflexivity]].
Ltac fl_calm := first [intros ?X; destruct (X eq_refl)|intros _; vm_compute; first [reflexivity|split; reflexivity]].
(** A step [t] of [hstep] of client 0 on connection 0; [lem] says what it does
    to the pool, [r] what is left to show for that. *)
Ltac fl_pools V t lem r := match type of V with FAt _ ?d ?rd ?wr => let p := eval vm_compute in (seen d false false) in let S := fresh "S" in
    eassert (S : Hstep p _) by t; eapply fl_pool in V; [|intros ?m ?W; eapply (lem m d false false _ W ltac:(fl_own) S); r|fl_calm|fl_calm]; clear S; fl_tidy V end.
Ltac fl_keep V t := fl_pools V t see_keep ltac:(first [fl_plain|fl_holds]).
Ltac fl_put V t := fl_keep V ltac:(eapply HBack; [eapply BPut; [reflexivity|reflexivity|discriminate|cbn [s_p s_h s_c hx_eom]; t]|intros []|exact Logic.I]).
Ltac fl_asks V :=
  fl_keep V ltac:(eapply HFeed; [apply XEnter; reflexivity|left; reflexivity]);
  fl_keep V ltac:(eapply HFeed; [eapply (XHead unit stg (no_undo unit) 1024 _ 0 0 (length wreq) MDone 16%N 0%N (HLine (b "GET") (b "/") (b "HTTP/1.1")) [whost]); [reflexivity|discriminate|split; [split; [vm_compute; reflexivity|vm_compute; repeat split; reflexivity]|reflexivity]]|left; reflexivity]);
  fl_keep V ltac:(eapply (HStream _ _ _ _ _ _ _ 0 true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|right; reflexivity]);
  fl_keep V ltac:(eapply HFeed; [eapply XDone; reflexivity|right; reflexivity]);
  fl_keep V ltac:(eapply HFeed; [eapply XLeave; discriminate|right; reflexivity]);
  fl_pools V ltac:(eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]) see_take ltac:(first [fl_holds|vm_compute; reflexivity|left; reflexivity]);
  fl_put V ltac:(eapply SReq; [reflexivity|vm_compute; reflexivity]); fl_put V ltac:(eapply SHdr; [reflexivity|vm_compute; reflexivity]);
  fl_put V ltac:(eapply SMode; reflexivity); fl_put V ltac:(eapply SConn; reflexivity); fl_put V ltac:(eapply SEnd; reflexivity);
  fl_keep V ltac:(eapply HBack; [eapply (BSent _ _ []); [rewrite app_nil_r; reflexivity|discriminate|reflexivity|discriminate]|intros []|exact Logic.I]).
(** Octets [x] come. *)
Ltac fl_comes V x := fl_keep V ltac:(eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x)).
Definition hd_part : bytes := Eval vm_compute in b "HTTP/1.1 200 OK" ++ crlf ++ b "Content-Length: 5" ++ crlf ++ crlf.
Definition hd_down : bytes := Eval vm_compute in b "HTTP/1.1 200 OK" ++ crlf ++ b "content-length: 5" ++ crlf ++ crlf.
Definition cl_back : bytes := Eval vm_compute in b "HTTP/1.1 200 OK" ++ crlf ++ crlf.
Definition cl_down : bytes := Eval vm_compute in b "HTTP/1.1 200 OK" ++ crlf ++ b "connection: close" ++ crlf ++ crlf.
Definition head_of (x : bytes) : ohead := match opens (b "GET") x with Some h => h | None => Oh [] 0 [] [] 0 BEnd false end.
Definition h5 : ohead := Eval vm_compute in head_of hd_part.
Definition he : ohead := Eval vm_compute in head_of cl_back.
Lemma h5_may : may_write h5.
Proof.
  unfold may_write. cbn [h5 oh_bound]. intros x L. split; try reflexivity; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|discriminate]|].
  exists [], (b "Content-Length"), 5, []. repeat split; try (vm_compute; reflexivity). right. exact (eq_sym L).
Qed.
Lemma he_may : may_write he.
Proof. split; [reflexivity|]. split; [split; [split; apply Nat.leb_le; vm_compute; reflexivity|discriminate]|reflexivity]. Qed.
Ltac fl_less := apply Nat.leb_le; vm_compute; reflexivity.
(** The head is read; so many octets of the content; the head is made; so many
    octets of all are written. *)
Ltac fl_opened V := eapply fl_open in V; [|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity]; cbn [so_no] in V.
Ltac fl_reads V n := apply (fl_more _ _ _ _ n) in V; [|vm_compute; discriminate|fl_less|fl_less|first [exact Logic.I|fl_less]]; cbn [r_cl r_no r_head] in V.
Ltac fl_heads V May := eapply fl_head in V; [|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|reflexivity|reflexivity|reflexivity|exact May|first [discriminate|intros _; vm_compute; reflexivity]]; cbn in V.
Ltac fl_writes V n := apply (fl_pass _ _ _ _ n) in V; [|reflexivity|vm_compute; discriminate|fl_less|fl_less]; unfold with_n in V; cbn [w_no w_on w_rd w_at w_head w_ka w_n] in V.

(** The response [r] was read whole, with the text [t] and [n] octets of
    content: [HFinal]. *)
Ltac fl_lasts V t r n := match type of V with FAt _ ?d ?rd ?wr => let p := eval vm_compute in (seen d false false) in let S := fresh "S" in
    eassert (S : Hstep p _) by (eapply (HFinal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true t [] r); [reflexivity|reflexivity|discriminate|vm_compute; reflexivity|discriminate|split; [vm_compute; reflexivity|split; [do 3 eexists; vm_compute; reflexivity|fl_less]]|vm_compute; reflexivity]);
    eapply (fl_last _ _ _ _ _ n) in V; [|intros ?m ?W; eapply (see_read m d false false _ W ltac:(fl_own) S); first [fl_holds|vm_compute; reflexivity]|reflexivity|reflexivity|vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]; clear S; fl_tidy V end.
(** All of it was written: [HPut]. *)
Ltac fl_ends V Ok := match type of V with FAt _ ?d ?rd ?wr => let p := eval vm_compute in (seen d false false) in let S := fresh "S" in
    eassert (S : Hstep p _) by (eapply HPut; [reflexivity|reflexivity|reflexivity|exact Ok]);
    eapply fl_end in V; [|intros ?m ?W; eapply (see_keep m d false false _ W ltac:(fl_own) S); first [fl_plain|fl_holds]|vm_compute; reflexivity|vm_compute; reflexivity]; clear S; fl_tidy V end.

(** ** Partial, then whole *)
Definition one_wr (n : nat) : writing := Wrg 0 0 0 0 h5 true n.
Lemma seen1 f0 d rd wr : FAt f0 d rd wr -> exists f, later f0 f /\ Sees (f_m f) d /\ (forall c, f_rd f c = at0 rd c) /\ (forall k, f_wr f k = at0 wr k) /\
  from_server unit (f_m f) 0 = u_in (vu0 d) /\ read_at unit f 0 = u_pos (vu0 d) + match rd with Some r => oh_len (r_head r) + r_k r | None => 0 end /\ to_client unit (f_m f) 0 = cs_out (vc0 d) /\
  out_at unit f 0 = cs_out (vc0 d) ++ match wr with Some w => firstn (w_n w) (full_out (w_ka w) (w_head w) (skipn (w_at w) (u_in (getu d (w_on w))))) | None => [] end.
Proof.
  intros (f & R & V & Rd & Wr). exists f. pose proof (se_up _ _ V 0) as U. pose proof (se_cl _ _ V false) as C. cbn in U, C. do 4 (split; [assumption|]).
  unfold from_server, read_at, to_client, out_at, given, came, to_client. rewrite (Rd 0), (Wr 0), U, C. cbn [at0 Nat.eqb]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. destruct wr as [w|]; [|reflexivity]. now rewrite (se_up _ _ V (w_on w)).
Qed.
Theorem part_then_whole : exists f1, later flow0 f1 /\
  (* the response has not come to its end: three octets have come, two are read, one is written *)
  from_server unit (f_m f1) 0 = hd_part ++ b "hel" /\ read_at unit f1 0 = length hd_part + 2 /\ out_at unit f1 0 = hd_down ++ b "h" /\ to_client unit (f_m f1) 0 = [] /\
  (* the rest comes: it is read whole, the connection is in the pool, and the client still has one octet *)
  (exists f2, later f1 f2 /\ from_server unit (f_m f2) 0 = hd_part ++ b "hello" /\ f_rd f2 0 = None /\ l_line (m_pool (f_m f2)) 0 = [(0, false)] /\ out_at unit f2 0 = hd_down ++ b "h" /\
    exists f3, later f2 f3 /\ f_wr f3 0 = None /\ to_client unit (f_m f3) 0 = hd_down ++ b "hello" /\ cs_end (m_cl (f_m f3) 0) = false) /\
  (* or HAProxy gives the connection up: what was read is still written to the client, and its connection ends *)
  exists f2, later f1 f2 /\ CutUp unit f2 0 (Rdg 0 0 h5 2) /\ CutDown unit f2 0 (one_wr (length hd_down + 2)) /\ out_at unit f2 0 = hd_down ++ b "he" /\ l_line (m_pool (f_m f2)) 0 = [] /\ cs_wr (m_cl (f_m f2) 0) = [].
Proof.
  pose proof fl_start as V. unfold view0 in V. fl_asks V. fl_comes V (hd_part ++ b "hel"). fl_opened V. fl_reads V 2. fl_heads V h5_may. fl_writes V (length hd_down + 1).
  destruct (seen1 _ _ _ _ V) as (f1 & L1 & S1 & R1 & W1 & A1 & A2 & A3 & A4). exists f1. split; [exact L1|]. split; [rewrite A1; reflexivity|]. split; [rewrite A2; reflexivity|]. split; [rewrite A4; vm_compute; reflexivity|]. split; [rewrite A3; reflexivity|].
  assert (V1 : FAt f1 _ _ _) by (exists f1; split; [apply LtHere|split; [exact S1|split; [exact R1|exact W1]]]). clear V. split.
  - rename V1 into V. fl_comes V (b "lo"). fl_reads V 5. fl_lasts V (hd_part ++ b "hello") wresp 5.
    fl_pools V ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]) (fun m d k c y W M S => see_back m d k c y W M S 1) ltac:(first [fl_holds|vm_compute; reflexivity]).
    destruct (seen1 _ _ _ _ V) as (f2 & L2 & S2 & R2 & W2 & B1 & B2 & B3 & B4). exists f2. split; [exact L2|]. split; [rewrite B1; reflexivity|]. split; [exact (R2 0)|]. split; [exact (se_line _ _ S2)|]. split; [rewrite B4; vm_compute; reflexivity|].
    assert (V2 : FAt f2 _ _ _) by (exists f2; split; [apply LtHere|split; [exact S2|split; [exact R2|exact W2]]]). clear V. rename V2 into V. fl_writes V (length hd_down + 5). fl_ends V wresp_ok.
    destruct (seen1 _ _ _ _ V) as (f3 & L3 & S3 & R3 & W3 & C1 & C2 & C3 & C4). exists f3. split; [exact L3|]. split; [exact (W3 0)|]. split; [rewrite C3; vm_compute; reflexivity|]. pose proof (se_cl _ _ S3 false) as Q. cbn [no getc] in Q. rewrite Q. reflexivity.
  - rename V1 into V. fl_keep V ltac:(eapply HBack with (v := EDetach (Rsp false false)); [eapply BDetach; reflexivity|intros []|split; discriminate]). fl_writes V (length hd_down + 2). fl_keep V ltac:(eapply HEnd).
    destruct (seen1 _ _ _ _ V) as (f2 & L2 & S2 & R2 & W2 & B1 & B2 & B3 & B4). exists f2. split; [exact L2|]. pose proof (se_cl _ _ S2 false) as Q. pose proof (se_up _ _ S2 0) as U. cbn [no getc getu] in Q, U. unfold CutUp, CutDown. rewrite Q, U.
    split; [split; [exact (R2 0)|reflexivity]|]. split; [split; [exact (W2 0)|reflexivity]|]. split; [rewrite B4; vm_compute; reflexivity|]. split; [exact (se_line _ _ S2)|reflexivity].
Qed.

(** ** Delimited by the end of the connection *)
(** No length: the client is told that its connection ends, gets what comes, and
    the two connections end.  The pool has no response of this. *)
Theorem until_close : exists f, later flow0 f /\ from_server unit (f_m f) 0 = cl_back ++ b "hello" /\ read_at unit f 0 = length (cl_back ++ b "hello") /\ out_at unit f 0 = cl_down ++ b "hello" /\
  CutUp unit f 0 (Rdg 0 0 he 5) /\ CutDown unit f 0 (Wrg 0 0 0 0 he false (length cl_down + 5)) /\ l_line (m_pool (f_m f)) 0 = [].
Proof.
  pose proof fl_start as V. unfold view0 in V. fl_asks V. fl_comes V (cl_back ++ b "he"). fl_opened V. fl_keep V ltac:(eapply HDown). fl_heads V he_may. fl_reads V 2. fl_writes V (length cl_down + 2).
  fl_comes V (b "llo"). fl_reads V 5. fl_keep V ltac:(eapply HBack with (v := EDetach (Rsp false false)); [eapply BDetach; reflexivity|intros []|split; discriminate]). fl_writes V (length cl_down + 5). fl_keep V ltac:(eapply HEnd).
  destruct (seen1 _ _ _ _ V) as (f2 & L2 & S2 & R2 & W2 & B1 & B2 & B3 & B4). exists f2. split; [exact L2|]. pose proof (se_cl _ _ S2 false) as Q. pose proof (se_up _ _ S2 0) as U. cbn [no getc getu] in Q, U. unfold CutUp, CutDown. rewrite Q, U.
  split; [rewrite B1; reflexivity|]. split; [rewrite B2; reflexivity|]. split; [rewrite B4; vm_compute; reflexivity|]. split; [split; [exact (R2 0)|reflexivity]|]. split; [split; [exact (W2 0)|reflexivity]|]. exact (se_line _ _ S2).
Qed.
