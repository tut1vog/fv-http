(** * DELTA69: two nginx and a chunked body, from the client to the origin

    One execution of the joint system of [ChunkPass], step by step, and one
    that stops in the middle:

    - [chunk_exchange]: the client sends its body in chunks; the proxy reads
      it whole and writes a request with Content-Length: 2; the origin reads
      that, its handler takes the body, and it answers; the proxy gives the
      answer to the client, and all connections are kept;
    - [chunk_exchange_fits]: this execution meets the conditions of
      [ChunkPass.body_agree] and [ChunkPass.body_kept], and what they say of
      it: the request of the origin has the content of the client's message;
    - [half_proxy]: the client goes away in the middle of its body: one octet
      of the content was taken, one waits, and no server ever gets a request
      for it.

    The octets of the client are in chunks and those of the proxy are not:
    [forms_differ].  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require NgxPassed.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer FwdSer Pair HFOctets.
From FvHttp Require Exec Sound.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require NgxJoint SentText.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk NgxProxyNormal.
From DMJoint Require RoleRun NgxReadsAs ReqMade ReqAgree ChunkPass PairRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module X := DMNgxProxy.NgxProxy.
Module Y := DMNgxProxy.NgxProxyChunk.
Module W9 := DMNgxProxy.NgxProxyWide.
Module RQ := DMJoint.ReqAgree.
Module CP := DMJoint.ChunkPass.
Module PR := DMJoint.PairRun.
Local Abbreviation hostz := (ReqLineStep.zs PR.hostb).
Local Abbreviation wup := PR.wup.
Local Abbreviation wupz := PR.wupz.
Local Abbreviation cdo := PR.cdo.

(** ** The system *)
Definition cclient : bytes := zoct cfull.
Definition ponce (c _ x : bytes) : Prop := c = [] /\ x = cclient.
(** The execution is there whatever else keepalive may leave on the two sides,
    and whatever else the client may send later: [joint/MixedRun] goes on from it. *)
Section SYSTEM.
Variables (K1 K2 : SE.kept -> Prop) (L1 L2 : SE.copied -> Prop) (Cl : bytes -> bytes -> bytes -> Prop).
Local Abbreviation cd1 := (coded K1 L1).
Local Abbreviation cd2 := (coded K2 L2).
Local Abbreviation PX := (Y.nginx_proxy_body cd1 hostz).
Local Abbreviation ORG := (nginx_body cd2).
Local Abbreviation J := (@Joint PX ORG).
Local Abbreviation Joined := (jo_run PX ORG Cl []).
Definition cstart : joint PX ORG := J [] X.p0 [] s0.
Inductive Moves (j : joint PX ORG) : joint PX ORG -> Prop := Mo0 : Moves j j | MoS k l : Moves j k -> jo_step PX ORG Cl k l -> Moves j l.
Lemma moves_app a b c : Moves a b -> Moves b c -> Moves a c. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma moves_run a b : Joined a -> Moves a b -> Joined b. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma cstart_run : Joined cstart.
Proof. apply JoInit; [reflexivity|reflexivity|]. split; [exists []; reflexivity|vm_compute; discriminate]. Qed.

(** ** Steps of one role in the system *)
Lemma chunk_reads cd a b : chunk cd a b -> (read_to a <= read_to b)%Z.
Proof.
  intros S. destruct S; unfold read_to; cbn [s_got s_octs]; rewrite ?length_app, ?PR.lost_app; try (cbn; lia).
  unfold came, took. destruct (_ <? _)%Z, (_ <? _)%Z; cbn; lia.
Qed.
Lemma cless cd a b c : side cd a b \/ chunk cd a b -> covers_down b c -> covers_down a c.
Proof.
  intros S ((z & E) & L). assert (O : (exists x, s_got b = s_got a ++ x) /\ (read_to a <= read_to b)%Z).
  { destruct S as [S|S]; [exact (conj (on_got _ _ (side_onward _ _ _ S)) (PR.read_grows _ _ _ S))|exact (conj (on_got _ _ (chunk_onward _ _ _ S)) (chunk_reads _ _ _ S))]. }
  destruct O as ((x & G) & R). split; [exists (x ++ z); rewrite E, G, app_assoc; reflexivity|lia].
Qed.
Lemma mo_origin c p r a b : csides cd2 a b -> covers_down b r -> Moves (J c p r a) (J c p r b).
Proof.
  induction 1 as [|b d _ IH S|b d _ IH S]; intros C; [apply Mo0|..].
  - eapply MoS; [exact (IH (cless _ _ _ _ (or_introl S) C))|]. exact (JoOrigin PX ORG Cl c p r b d (side_body _ _ _ S) C).
  - eapply MoS; [exact (IH (cless _ _ _ _ (or_intror S) C))|]. exact (JoOrigin PX ORG Cl c p r b d (BChunk _ _ _ S) C).
Qed.
(** The client side of the proxy moves on its own. *)
Lemma side_not_headed cd a b : side cd a b -> ~ W9.Headed a b.
Proof.
  intros S (h & x & u & A). assert (E : exists e, s_resp b = s_resp a ++ [e] /\ e_final e = true) by (destruct A; eexists; split; reflexivity). destruct E as (e & E & F).
  destruct S; cbn [s_resp] in E; try (apply (f_equal (@List.length _)) in E; rewrite length_app in E; cbn in E; lia). apply app_inv_head in E. injection E as <-. discriminate F.
Qed.
Lemma csides_px a b cs t sr : csides cd1 a b -> Y.pgoes cd1 hostz (X.P a cs t sr) (X.P b cs t sr).
Proof.
  induction 1 as [|b d _ IH S|b d _ IH S]; [constructor|eapply Y.PGS; [exact IH|]..].
  - exact (Y.YOld _ _ _ _ (W9.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => side_not_headed _ _ _ S)) (side_resp _ _ _ S)).
  - exact (Y.YChunk _ _ (X.P b cs t sr) _ d S eq_refl).
Qed.
Lemma mo_sides c a b cs t sr r o : csides cd1 a b -> covers_down b c -> X.up_covers (X.P a cs t sr) (s_wire o) -> Moves (J c (X.P a cs t sr) r o) (J c (X.P b cs t sr) r o).
Proof.
  intros S C U. induction S as [|b d _ IH S|b d _ IH S]; [apply Mo0|..].
  - eapply MoS; [exact (IH (cless _ _ _ _ (or_introl S) C))|]. refine (JoProxy PX ORG Cl c _ r o (X.P d cs t sr) _ C U).
    exact (Y.YOld _ _ _ _ (W9.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => side_not_headed _ _ _ S)) (side_resp _ _ _ S)).
  - eapply MoS; [exact (IH (cless _ _ _ _ (or_intror S) C))|]. exact (JoProxy PX ORG Cl c _ r o (X.P d cs t sr) (Y.YChunk _ _ (X.P b cs t sr) _ d S eq_refl) C U).
Qed.
(** The other steps are the old ones; the request was read whole. *)
Definition ReadWhole (n : st) : Prop := exists o, s_cur n = Some o /\ whole (o_c o).
Lemma whole_old p p' : X.pstep cd1 hostz p p' -> ReadWhole (X.p_n p) -> Y.pbody cd1 hostz p p'.
Proof.
  intros S (o & E & w & e & x & Ph). apply Y.YOld.
  - apply W9.WBase; [exact S|]. intros (o' & v & E' & _ & P). rewrite E in E'. injection E' as <-. rewrite Ph in P. discriminate P.
  - intros o' q y E' _ P _ _. rewrite E in E'. injection E' as <-. rewrite Ph in P. injection P as <-. exact I.
Qed.
Lemma mo_proxy c p p' r o : X.pstep cd1 hostz p p' -> ReadWhole (X.p_n p) -> covers_down (X.p_n p') c -> X.up_covers p' (s_wire o) -> Moves (J c p r o) (J c p' r o).
Proof. intros S W C U. eapply MoS; [apply Mo0|]. exact (JoProxy PX ORG Cl c p r o p' (whole_old _ _ S W) C U). Qed.
Lemma mo_net c p r x o : starts (r ++ x) (X.up_gives p) -> Moves (J c p r o) (J c p (r ++ x) o).
Proof. intros S. eapply MoS; [apply Mo0|]. exact (JoNet PX ORG Cl c p r o x S). Qed.
Lemma mo_answer c p r a b h t m w : answer h t false a b -> resp_ok w -> h ++ t = resp_text m w -> holds a (fun o => Meth (o_c o) m /\ r_keep w = o_keep o /\ (o_left o = false -> whole (o_c o))) -> ReadWhole a ->
  counted w -> covers_down b r -> Moves (J c p r a) (J c p r b).
Proof.
  intros A Ok T H (o & E & w0 & e & x & Ph) L C. eapply MoS; [apply Mo0|]. refine (JoOrigin PX ORG Cl c p r a b (BOld _ _ _ (WBase _ _ _ _ (OAnswer _ _ _ _ _ _ _ A Ok T H L)) _) C).
  intros o' q y E' _ P _ _. rewrite E in E'. injection E' as <-. rewrite Ph in P. injection P as <-. exact I.
Qed.
Hypothesis KU : forall x, x = PR.ukept -> K2 x.
Hypothesis LC : forall x, x = ccop -> L1 x.
Lemma of_cdc a b : csides cdc a b -> csides cd1 a b.
Proof. exact (csides_more (fun _ => False) K1 (fun x => x = ccop) L1 ltac:(intros ? []) LC a b). Qed.
Lemma zsides_c a b : PR.zsides a b -> csides cd2 a b. Proof. intros S. exact (csides_more (fun x => x = PR.ukept) K2 (fun _ => False) L2 KU ltac:(intros ? []) _ _ (sides_c _ _ _ (PR.zsides_sides _ _ S))). Qed.

(** ** The two forms of the request *)
Theorem forms_differ : octz cclient = cfull /\ octz wup = wupz /\ firstn 2 (skipn (54 + 3) cfull) = chi /\ skipn (List.length wupz - 2) wupz = chi /\ List.length cfull = 66 /\ List.length wupz <> 66.
Proof. do 5 (split; [vm_compute; reflexivity|]). vm_compute. discriminate. Qed.
(** The client's message, as RFC 9112 reads its octets. *)
Definition cmsg : request := Eval vm_compute in match Exec.exec_fuel strict (S (List.length cclient)) cclient with Exec.Ok (q, _) [] => q | _ => mkRequest [] [] (1, 1) [] [] [] end.
Lemma cmsg_ok : (exists c, ReqOctets strict cclient cmsg c) /\ req_body cmsg = [x68; x69].
Proof. split; [|vm_compute; reflexivity]. destruct (Exec.exec_fuel strict (S (List.length cclient)) cclient) as [[a c] z| | |] eqn:E; vm_compute in E; try discriminate E.
  injection E as <- <- <-. assert (E : Exec.exec_fuel strict (S (List.length cclient)) cclient = Exec.Ok (cmsg, false) []) by (vm_compute; reflexivity).
  apply Sound.exec_fuel_sound in E. apply req_octets in E as (v & Ev & H). rewrite app_nil_r in Ev. subst v. exists false. exact H. Qed.

Definition tefield : field := Eval vm_compute in (zoct (SW.codes "Transfer-Encoding"), zoct (SW.codes "chunked")).

(** ** The exchange *)
(** The proxy has read the client's body whole, and written its request; the
    origin has read the head, and its handler waits for the two octets. *)
Record Between (j : joint PX ORG) : Prop := {
  be_client : exists l, s_lives (X.p_n (jo_px j)) = [l] /\ c_ph (l_end l) = PEnd (EAcc cfull 66 chi) /\ chunked (l_at l) = true;
  be_wrote : X.up_gives (jo_px j) = wup /\ jo_net j = wup;
  be_origin : exists o, s_cur (jo_or j) = Some o /\ o_hand o = true /\ to_come (o_c o) = 2%Z; be_none : s_lives (jo_or j) = [] }.
Definition kx : SE.kept := Eval vm_compute in SE.mkKept cfull 54 0 (SE.cp_hand ccop).
(** How the proxy read the request of the client. *)
Record ReadChunks (l : life) : Prop := {
  rc_line : l_beg l = start_in [] cfull fresh0 /\ l_tb l = cfull; rc_meth : Meth (l_end l) wpost;
  rc_hand : got (c_ph (l_at l)) = cfull /\ stands (l_at l) = 54%Z /\ chunked (l_at l) = true; rc_end : c_ph (l_end l) = cend cfull }.
(** The whole state at the end: only what the two lives hold is left open. *)
Definition ended_as (l l' : life) (F F' : list oct_ev) : joint PX ORG :=
  J cclient (X.P (N None (Some kx) [] false cfull wtext false c0 [l] [OutEv 0 true wtext Whole] F) [PR.wconn] None [(0, Some (0, 0))]) wup (N None (Some PR.ukept) [] false wupz wtext false c0 [l'] [OutEv 0 true wtext Whole] F').
Record Through (j : joint PX ORG) : Prop := {
  th_client : jo_client j = cclient /\ s_got (X.p_n (jo_px j)) = cfull; th_net : jo_net j = wup;
  th_read : exists l, s_lives (jo_or j) = [l] /\ whole (l_end l) /\ s_got (jo_or j) = wupz;
  th_back : s_wire (jo_or j) = wtext /\ s_wire (X.p_n (jo_px j)) = wtext;
  th_keep : s_cur (X.p_n (jo_px j)) = None /\ X.p_tx (jo_px j) = None /\ s_cur (jo_or j) = None /\ In (Kept 0) (s_octs (X.p_n (jo_px j))) /\ In (Kept 0) (s_octs (jo_or j)) }.
Local Ltac cov Lo := apply PR.cover_flat; [vm_compute; reflexivity|exact Lo].
Local Ltac ucov n := split; [exists (skipn n PR.wback); vm_compute; reflexivity|constructor].
Hypothesis CC : Cl [] [] cclient.
Theorem chunk_exchange_in : exists j1 j2, Moves cstart j1 /\ Moves j1 j2 /\ Between j1 /\ Through j2 /\ CP.Sent PR.hostb (jo_px j2) /\
  exists l l' F F', j2 = ended_as l l' F F' /\ ReadChunks l /\ Meth (l_end l') wpost /\ lost F = 0%Z /\ lost F' = 0%Z.
Proof.
  destruct (to_end Processed) as (m0 & q & lh & tr & [A1 A2 A3 A4 A5 A6 A7 A8] & R). cbv zeta in R. set (s1 := St (cend cfull) q lh tr) in *. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false true _ (Some m0) cfull) in R.
  destruct PR.up_body as (m0' & s1' & mid & om & F' & ou' & Z1 & (V1 & V2 & V3 & V4 & V5 & V6 & V7) & Z2 & E1' & Mt' & Lf' & Gg' & Gw' & Ln' & Ls' & Tk). cbv zeta in Z2. set (l' := Life _ _ _ _ _) in Z2. set (o' := Obj s1' true false false [] false true _ (Some m0') wupz) in Z2.
  pose proof (PR.none_lost _ _ (PR.zsides_sides _ _ (PR.zsides_app _ _ _ Z1 Z2)) eq_refl) as Lo'. cbn [s_octs] in Lo'.
  assert (Ut : X.up_text hostz o wup). { exists wline. split; [exact A6|]. unfold X.up_head, X.up_len, X.body_octs, X.body_chunked. cbn [o o_c s1 c_rq c_ls c_ph cend]. rewrite A8, A7. vm_compute. reflexivity. }
  unfold cstate in R. set (n1 := N (Some o) None [] false cfull [] false (cback Processed) [l] [] (cevents Processed)) in *. set (n1' := N (Some o') None [] false wupz [] false kback [l'] [] F') in *.
  assert (Lo : lost (cevents Processed) = 0%Z) by reflexivity.
  assert (C1 : covers_down n1 cclient) by cov Lo. assert (C0 : covers_down n1' wup) by cov Lo'.
  assert (Wn : ReadWhole n1) by (exists o; split; [reflexivity|do 3 eexists; reflexivity]).
  set (px := fun k u ph => X.P n1 [u] (Some (X.Tx 0 wup k ph)) []). set (uc := fun g w => X.Uc g 0 w true [X.Att 0 0 wup] []).
  assert (G1 : Moves cstart (J cclient (px (List.length wup) (uc [] wup) (X.THead 0 false)) wup mid)).
  { eapply moves_app; [eapply MoS; [apply Mo0|exact (JoClient PX ORG Cl [] X.p0 [] s0 cclient CC)]|].
    eapply moves_app; [exact (mo_sides cclient _ _ [] None [] [] s0 (of_cdc _ _ R) C1 Logic.I)|].
    eapply moves_app; [eapply mo_proxy; [eapply X.PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]|exact Wn|exact C1|exact Logic.I]|].
    eapply moves_app; [eapply mo_proxy; [eapply X.PConnect|exact Wn|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply moves_app; [eapply mo_proxy; [eapply (X.PWrite _ _ _ _ _ _ _ _ _ _ _ wup); [reflexivity|reflexivity|reflexivity|discriminate|apply starts_refl]|exact Wn|exact C1|split; [exists []; reflexivity|constructor]]|].
    eapply moves_app; [apply (mo_net _ _ [] wup); exists []; reflexivity|].
    apply mo_origin; [exact (zsides_c _ _ Z1)|]. clear - Z2 C0. induction Z2 as [|b c _ IH S _]; [exact C0|exact (IH (PR.covers_less _ _ _ _ S C0))]. }
  set (n2' := fun a b => N (Some (Obj s1' true false true [] false true PR.ustart (Some m0') wupz)) None b false wupz a false kback [l'] [OutEv 0 true wtext Whole] F').
  set (kept' := N None (Some PR.ukept) [] false wupz wtext false c0 [l'] [OutEv 0 true wtext Whole] (F' ++ [Kept 0])).
  assert (G2 : Moves (J cclient (px (List.length wup) (uc [] wup) (X.THead 0 false)) wup mid) (J cclient (px (List.length wup) (uc PR.wback wup) (X.THead 0 false)) wup kept')).
  { assert (Lk : lost (F' ++ [Kept 0]) = 0%Z) by (rewrite PR.lost_app, Lo'; reflexivity).
    eapply moves_app; [exact (mo_origin _ _ _ _ _ (zsides_c _ _ Z2) C0)|].
    eapply moves_app; [eapply (mo_answer _ _ _ _ (n2' [] wtext) wtext [] wpost wresp); [exact (NAnswer wtext [] false s1' false true PR.ustart (Some m0') wupz None [] wupz [] false kback [l'] [] F' ltac:(discriminate))|exact wresp_ok|vm_compute; reflexivity| | |vm_compute; reflexivity|cov Lo']|].
    { eexists. split; [reflexivity|]. split; [exact Mt'|]. split; [reflexivity|]. intros _. do 3 eexists. exact E1'. }
    { eexists. split; [reflexivity|]. do 3 eexists. exact E1'. }
    eapply moves_app; [apply (mo_origin _ _ _ _ kept'); [|cov Lk]|].
    { apply sides_c. eapply SdS; [eapply SdS; [eapply SdS; [apply Sd0|]|]|].
      - exact (NSend cd2 _ None wtext [] wupz [] false kback [l'] _ F' ltac:(discriminate)).
      - apply (NFinResp cd2); [reflexivity|discriminate|discriminate].
      - eapply (NKeep cd2 s1' _ m0' wupz None wupz); try reflexivity; try eassumption. apply KU. reflexivity. }
    apply mo_proxy; [exact (X.PRecv cd1 _ n1 [uc [] wup] [] (Some (X.Tx 0 wup (List.length wup) (X.THead 0 false))) 0 (uc [] wup) PR.wback eq_refl eq_refl eq_refl ltac:(discriminate))|exact Wn|exact C1|ucov 99]. }
  destruct PR.head_ok as (H1 & H2 & H3 & _). set (beg := start_in [] cfull fresh0) in *.
  set (n3 := N (Some (Obj s1 true false true [] true true beg (Some m0) cfull)) None PR.wdown false cfull [] false (cback Processed) [l] [OutEv 0 true PR.wdown Open] (cevents Processed)).
  set (n4 := N (Some (Obj s1 true false true PR.whello false true beg (Some m0) cfull)) None PR.wdown false cfull [] false (cback Processed) [l] [OutEv 0 true wtext Whole] (cevents Processed)).
  set (u3 := X.Uc PR.wback (List.length PR.wdown) wup true [X.Att 0 0 wup] [X.Rd 0 None true 0]).
  set (n5 := N None (Some kx) [] false cfull wtext false c0 [l] [OutEv 0 true wtext Whole] (cevents Processed ++ [Kept 0])).
  assert (S6 : X.pstep cd1 hostz (px (List.length wup) (uc PR.wback wup) (X.THead 0 false)) (X.P n3 [u3] (Some (X.Tx 0 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))])).
  { refine (eq_rect _ (X.pstep cd1 hostz (px (List.length wup) (uc PR.wback wup) (X.THead 0 false))) (X.PHead cd1 hostz n1 n3 [uc PR.wback wup] [] 0 wup (List.length wup) 0 false (uc PR.wback wup) PR.whead_read (X.Deci (Some 5%Z) false false) wpost o wline X.Plain [(n_length, [x35])] false [] [] [] eq_refl H1 _ _ H3 eq_refl (A5 _) A6 eq_refl _ (Forall_nil _) _) _ _); [rewrite H2; discriminate|rewrite H2; discriminate|discriminate| |].
    - cbv zeta. rewrite (proj1 PR.down_ok : X.down_head PR.whead_read [] [(n_length, [x35])] [] [] (o_keep o) = PR.wdown). exact (NAnswer PR.wdown [] true s1 false true beg (Some m0) cfull None [] cfull [] false (cback Processed) [l] [] (cevents Processed) ltac:(discriminate)).
    - reflexivity. }
  assert (S7 : X.pstep cd1 hostz (X.P n3 [u3] (Some (X.Tx 0 wup (List.length wup) (X.TBody 0 (X.FLen 5) X.Plain false))) [(0, Some (0, 0))]) (X.P n4 [PR.wconn] (Some (X.Tx 0 wup (List.length wup) (X.TDone 0 false))) [(0, Some (0, 0))])).
  { refine (X.PData cd1 hostz n3 n4 [u3] [(0, Some (0, 0))] 0 wup (List.length wup) 0 (X.FLen 5) X.Plain false u3 5 PR.whello (X.FLen 0) eq_refl (X.EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)) _).
    cbv zeta. change (X.piece PR.whello Whole n3 n4). apply (X.NPiece PR.whello Whole s1 false [] true beg (Some m0) cfull None PR.wdown cfull [] false (cback Processed) [l] [] (cevents Processed) 0 PR.wdown). left. discriminate. }
  assert (W3 : ReadWhole n3) by (eexists; split; [reflexivity|do 3 eexists; reflexivity]). assert (W4 : ReadWhole n4) by (eexists; split; [reflexivity|do 3 eexists; reflexivity]).
  assert (C2 : covers_down n5 cclient) by (apply PR.cover_flat; vm_compute; reflexivity).
  assert (Sd : csides cd1 n4 n5).
  { eapply CsC; [eapply CsS; [eapply CsS; [eapply CsS; [apply Cs0|]|]|]|].
    - exact (NPass cd1 s1 true false true PR.whello [] false true _ (Some m0) cfull None PR.wdown cfull [] false (cback Processed) [l] _ (cevents Processed) ltac:(discriminate)).
    - exact (NSend cd1 (Obj s1 true false true [] false true _ (Some m0) cfull) None wtext [] cfull [] false (cback Processed) [l] _ (cevents Processed) ltac:(discriminate)).
    - apply (NFinResp cd1); [reflexivity|discriminate|discriminate].
    - eapply (CKeep cd1 s1 beg m0 cfull None cfull wtext false _ [l] _ (cevents Processed) kx); try reflexivity; [exact A4|]. exists ccop. split; [exact (LC _ eq_refl)|]. split; [reflexivity|]. vm_compute. reflexivity. }
  assert (G3 : Moves (J cclient (px (List.length wup) (uc PR.wback wup) (X.THead 0 false)) wup kept') (J cclient (X.P n5 [PR.wconn] None [(0, Some (0, 0))]) wup kept')).
  { eapply moves_app; [apply (mo_proxy _ _ _ _ _ S6); [exact Wn|cov Lo|ucov 99]|]. eapply moves_app; [apply (mo_proxy _ _ _ _ _ S7); [exact W3|cov Lo|ucov 99]|].
    eapply moves_app; [apply (mo_proxy _ _ _ _ _ (X.PKeep cd1 _ n4 [PR.wconn] _ 0 wup 0 PR.wconn eq_refl eq_refl)); [exact W4|cov Lo|ucov 99]|]. apply (mo_sides _ _ _ _ _ _ _ _ Sd C2). ucov 99. }
  do 2 eexists. split; [exact G1|]. split; [exact (moves_app _ _ _ G2 G3)|]. split; [|split; [|split]].
  - split; [exists l; split; [reflexivity|split; [reflexivity|exact A3]]|split; reflexivity|exists om; auto|exact V5].
  - split; [split; reflexivity|reflexivity|exists l'; split; [reflexivity|split; [do 3 eexists; exact E1'|reflexivity]]|split; reflexivity|].
    do 3 (split; [reflexivity|]). split; apply in_or_app; right; left; reflexivity.
  - intros a k I E. destruct I as [<-|[]]. cbn in E. injection E as <-.
    split; [|intros _; unfold X.body_octs, X.body_chunked, RQ.life_obj; cbn [l l_end l_at s1 o_c o_at c_rq c_ph cend]; rewrite A8; vm_compute; reflexivity]. exists wpost, [x2f], [([x48; x6f; x73; x74], [x61]); tefield]. split; [exists wline; split; [exact A6|split; reflexivity]|]. split; [cbn [l l_end s1 c_ls]; rewrite A7; vm_compute; reflexivity|split; [apply FvHttp.NgxPassed.passed_b_ok|apply FvHttp.NgxPassed.passable_b_ok]; vm_compute; reflexivity].
  - exists l, l', (cevents Processed ++ [Kept 0]), (F' ++ [Kept 0]). split; [reflexivity|]. split; [split; [split; reflexivity|exact (A5 _)|split; [exact A1|split; [exact A2|exact A3]]|reflexivity]|]. split; [exact Mt'|]. split; [reflexivity|]. rewrite PR.lost_app, Lo'. reflexivity.
Qed.
End SYSTEM.

(** The system of these octets alone. *)
Local Abbreviation PX := (Y.nginx_proxy_body cdc hostz).
Local Abbreviation ORG := (nginx_body cdo).
Local Abbreviation Joined := (jo_run PX ORG ponce []).
Theorem chunk_exchange : exists j1 j2 : joint PX ORG, Moves _ _ _ _ ponce (cstart _ _ _ _) j1 /\ Moves _ _ _ _ ponce j1 j2 /\ Between _ _ _ _ j1 /\ Through _ _ _ _ j2 /\ CP.Sent PR.hostb (jo_px j2).
Proof.
  destruct (chunk_exchange_in (fun _ => False) (fun x => x = PR.ukept) (fun x => x = ccop) (fun _ => False) ponce (fun _ E => E) (fun _ E => E) (conj eq_refl eq_refl)) as (j1 & j2 & A & B & C & D & E & _).
  exists j1, j2. auto.
Qed.

(** ** The theorems speak of this execution *)
Lemma cdc_contracts : RQ.Contracts cdc.
Proof.
  apply (RQ.Ct no_mod gHost (gCall 1001) (gDisp gT) gPrh gKeep _ _ (fun x => x = ccop) [] (fun _ => False)); [exact (g_calls no_mod gT (S.run_table_exists no_mod))|auto|contradiction|contradiction|intros x ->; exact ccop_ok|auto].
Qed.
(** The body at the origin is that of the client's message, though the octets
    on the two connections differ. *)
Theorem chunk_exchange_fits : exists j, Joined j /\ Through _ _ _ _ j /\ CP.Sent PR.hostb (jo_px j) /\
  forall n l, nth_error (s_lives (jo_or j)) n = Some l -> exists a d, nth_error (RQ.asked (jo_px j)) n = Some a /\ RQ.SameRequest cdo PR.hostb (jo_px j) n l a /\ X.a_no a = 0 /\ NgxJoint.Held (l_end l) d /\ req_body d = req_body cmsg /\ req_trailers d = [].
Proof.
  destruct chunk_exchange as (j1 & j & G1 & G2 & _ & T & Se). pose proof (moves_run _ _ _ _ _ _ _ (moves_run _ _ _ _ _ _ _ (cstart_run _ _ _ _ _) G1) G2) as Ru. exists j. split; [exact Ru|]. split; [exact T|]. split; [exact Se|].
  intros n l E. destruct T as [(_ & Gc) _ (l0 & El & Wh & _) _ _]. change (s_lives (jo_or j) = [l0]) in El. change (s_got (X.p_n (jo_px j)) = cfull) in Gc. assert (W : whole (l_end l)) by (rewrite El in E; destruct n as [|[|n]]; cbn in E; try discriminate E; injection E as <-; exact Wh).
  destruct (CP.body_kept cdc cdo PR.hostb ponce [] cdc_contracts PR.cdo_contracts ltac:(discriminate) j [cclient] [cmsg] [] Ru Se) with (n := n) (l := l) as (a & m & d & Ea & Sm & Em & Hd & B & Tr); [constructor; [exact (match proj1 cmsg_ok with ex_intro _ c U => ex_intro _ c (IVLife.SentText.TxStrict _ _ _ U) end)|constructor]|rewrite Gc; vm_compute; reflexivity|exact E|exact W|].
  exists a, d. split; [exact Ea|]. split; [exact Sm|]. destruct (X.a_no a) as [|[|i]]; cbn in Em; try discriminate Em. injection Em as <-. auto.
Qed.

(** ** Given up in the middle *)
Theorem half_proxy : exists p, Y.pbody_run cdc hostz p /\ HalfRead (X.p_n p) /\ X.p_cs p = [] /\
  forall p', Y.pgoes cdc hostz p p' -> RequestContentPending (X.p_n p') 0 58 /\ s_lives (X.p_n p') = [] /\ forall k u m a, nth_error (X.p_cs p') k = Some u -> nth_error (X.u_att u) m = Some a -> X.a_no a <> 0.
Proof.
  destruct to_half as (s & R & H). pose proof (csides_px (fun _ => False) (fun x => x = ccop) _ _ [] None [] R) as G. pose proof (Y.pgoes_run _ _ _ _ G (Y.PB0 _ _)) as Rp. exists (X.P s [] None []). split; [exact Rp|]. split; [exact H|]. split; [reflexivity|].
  intros p' G'. split; [exact (half_for_ever _ _ H (Y.pgoes_goes _ _ _ _ G'))|]. destruct H as (o & m0 & St0 & A & _ & _ & Lv & _). destruct (Y.unread_unsent _ _ _ _ o m0 Rp St0 A G') as (L & U). cbn [X.p_n] in L, U. rewrite Lv in L, U.
  split; [|exact U]. destruct (s_lives (X.p_n p')); [reflexivity|discriminate L].
Qed.
