(** * ES-VI-E2-C: the HTTP/2 to HTTP/1.1 instance of the response side (ES299, ES300, INV188)

    The request side is the ES-VI-E2-B instance ([ESStreamLifeH2]).  The
    back end's final response echoes the committed body with status 200
    ([rf2]); its early decision answers 413 when the unread bytes begin
    a POST request line ([ef2]).  Both are models of a back end, chosen
    to make the generic events observable, not descriptions of any
    implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser FwdSer ReqFwd CompStream InstH1 Downgrade H2Msg H2Trans ESStream ESStreamH2 ESStreamLife ESStreamLifeH2 ESStreamResp.
Import ListNotations.
Import String.StringSyntax.
Open Scope string_scope.

Definition P2 : Type := bytes * bytes.
Definition rf2 (m : request) : P2 := (bs "200", req_body m).
Definition ef2 (x : bytes) : option P2 := if bytes_eqb (firstn 5 x) (bs "POST ") then Some (bs "413", []) else None.

Local Abbreviation rstep := (rstep (list field) h2req h2req (list field) request P2 (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 rf2 ef2).
Local Abbreviation rrun := (rrun (list field) h2req h2req (list field) request P2 (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 rf2 ef2).
Local Abbreviation fbrun := (fbrun (list field) h2req h2req (list field) request P2 (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 rf2 ef2).
Local Abbreviation R0 := (rs0 h2req h2req request P2).
Local Abbreviation rst := (rst h2req h2req request P2).
Local Abbreviation RL := (RL (list field) (list field)).
Local Abbreviation RGen := (RGen (list field) (list field)).
Local Abbreviation REarly := (REarly (list field) (list field)).
Local Abbreviation RDel := (RDel (list field) (list field)).
Local Abbreviation RDelE := (RDelE (list field) (list field)).
Local Abbreviation r_l := (r_l h2req h2req request P2).
Local Abbreviation r_rs := (r_rs h2req h2req request P2).
Local Abbreviation r_er := (r_er h2req h2req request P2).
Local Abbreviation r_stop := (r_stop h2req h2req request P2).
Local Abbreviation r_dv := (r_dv h2req h2req request P2).
Local Abbreviation r_ed := (r_ed h2req h2req request P2).

(** ** The contracts *)
Lemma efc2 : ef2 [] = None.
Proof. reflexivity. Qed.

(** ES297: the response depends on the committed message only through
    the request it stands for (the reader's message is similar to the
    translation, so the bodies are equal). *)
Theorem respc2 : RespC h2req request P2 Obs2 rf2.
Proof.
  intros q m m' (_ & _ & _ & _ & B & _) (_ & _ & _ & _ & B' & _). unfold rf2. rewrite B, B'. reflexivity.
Qed.

(** ES300 for the instance. *)
Theorem es300_h2 es s : rrun R0 es = Some s ->
  Concl300 (list field) h2req h2req (list field) request P2 (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 rf2 ef2 s.
Proof.
  destruct contract2 as (Mo & Pc & _).
  exact (es300 _ _ _ _ _ _ (hv pS) hd q_body (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 rf2 ef2
           Mo Pc (fin2_ok pS) (iv2_sound pS) (lim2_ok pS) (faith2 pS) stab2 efc2 es s).
Qed.

Lemma rinv2 es s : rrun R0 es = Some s -> RInv h2req h2req (list field) request P2 (fin2 pS) Tf2 Tp2 lim2 Obs2 rf2 s.
Proof.
  destruct contract2 as (Mo & Pc & _).
  exact (rinv_reach _ _ _ _ _ _ (hv pS) hd q_body (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 rf2 ef2
           Mo Pc (fin2_ok pS) (iv2_sound pS) (lim2_ok pS) (faith2 pS) stab2 efc2 es s).
Qed.

(** ES298 for the instance: equal request observation and equal delivery
    counts give equal delivered final responses. *)
Corollary es298_h2 es1 es2 s1 s2 b1 g1 b2 g2 : rrun R0 es1 = Some s1 -> rrun R0 es2 = Some s2 ->
  ReqObs h2req h2req request P2 s1 b1 g1 = ReqObs h2req h2req request P2 s2 b2 g2 ->
  r_dv s1 b1 g1 = r_dv s2 b2 g2 ->
  fst (RespObs h2req h2req request P2 s1 b1 g1) = fst (RespObs h2req h2req request P2 s2 b2 g2).
Proof.
  intros R1 R2. exact (es298 _ _ _ _ _ (fin2 pS) Tf2 Tp2 lim2 Obs2 rf2 s1 s2 b1 g1 b2 g2 respc2 (rinv2 es1 s1 R1) (rinv2 es2 s2 R2)).
Qed.

(** ** ES299: executions *)
Local Abbreviation ev := (rev (list field) (list field)).
Definition rl (l : list E) : list ev := map RL l.

Definition qv (s : rst) i : option (bool * nat * bool * bool * option (nat * nat)) :=
  option_map (fun r => (match l_q _ _ r with Some _ => true | None => false end, length (l_wr _ _ r), l_fc _ _ r, l_ab _ _ r, l_c _ _ r))
    (s_r _ _ _ (r_l s) i).
Definition gv (s : rst) b g : list P2 * option P2 * bool * nat * bool := (r_rs s b g, r_er s b g, r_stop s b g, r_dv s b g, r_ed s b g).

Definition evG : list ev := rl (getB 0 ++ [LRead _ _ 0 0]) ++ [RGen 0 0; RDel 0 0].
Definition evG2 : list ev := rl [LStart _ _ 3; LHead _ _ 3 fb; LAssign _ _ 3 0; LEnd _ _ 3 []; LConv _ _ 3; LWrite _ _ 3 (length (hb2 hbb)); LRead _ _ 0 0] ++
  [RGen 0 0; RDel 0 0] ++ rl [LFCommit _ _ 3].
Definition evQ : list ev := rl (postA 0 ++ [LData _ _ 1 (bs "i"); LEnd _ _ 1 []; LConv _ _ 1; LWrite _ _ 1 1; LFCommit _ _ 1; LRead _ _ 0 0]) ++
  [RGen 0 0; RDel 0 0] ++ evG.
Definition evE : list ev := rl (postA 0) ++ [REarly 0 0; RDelE 0 0].
Definition evK : list ev := evE ++ rl ([LAbort _ _ 1; LClose _ _ 0] ++ getB 0 ++ [LRead _ _ 0 1]) ++ [RGen 0 1; RDel 0 1].

Definition evN1 : list E := postA 0 ++ [LData _ _ 1 (bs "i"); LEnd _ _ 1 []; LConv _ _ 1; LWrite _ _ 1 1; LFCommit _ _ 1; LRead _ _ 0 0].
Definition evI : list E := [LData _ _ 1 (bs "i"); LEnd _ _ 1 []; LConv _ _ 1].

Lemma wit (o : option rst) (Q : rst -> Prop) : match o with Some s => Q s | None => False end -> exists s, o = Some s /\ Q s.
Proof. destruct o as [s|]; [intros K; exists s; split; [reflexivity|exact K]|intros []]. Qed.

Lemma wit2 (o1 o2 : option rst) (Q : rst -> rst -> Prop) :
  match o1, o2 with Some s1, Some s2 => Q s1 s2 | _, _ => False end -> exists s1 s2, o1 = Some s1 /\ o2 = Some s2 /\ Q s1 s2.
Proof. destruct o1 as [s1|], o2 as [s2|]; try (intros []). intros K. exists s1, s2. repeat split; exact K. Qed.

Ltac solve_wit := first [apply wit | apply wit2]; vm_compute; repeat split; first [reflexivity | discriminate].

Local Abbreviation ReqObs := (ReqObs h2req h2req request P2).
Local Abbreviation RespObs := (RespObs h2req h2req request P2).
Local Abbreviation LifeObs := (LifeObs h2req h2req request P2).
Local Abbreviation GenObs := (GenObs h2req h2req request P2).
Definition s200 : bytes := bs "200".
Definition s413 : bytes := bs "413".

(** Normal path: a GET is validated, written, committed by the back
    end, answered and delivered; the response is request 3's. *)
Theorem es299_normal : exists s, rrun R0 evG = Some s /\
  bcv (r_l s) 0 0 = [(GET, [], 0, 27)] /\ s_ids _ _ _ (r_l s) 0 0 = [3] /\
  RespObs s 0 0 = ([(s200, [])], None) /\ qv s 3 = Some (true, 27, true, false, Some (0, 0)).
Proof. solve_wit. Qed.

(** Reuse: a generation takes the next request once the previous one's
    response is delivered; assigning it before is refused. *)
Theorem es299_reuse : (exists s, rrun R0 evQ = Some s /\
    bcv (r_l s) 0 0 = [(POST, bs "hi", 0, 48); (GET, [], 48, 75)] /\
    RespObs s 0 0 = ([(s200, bs "hi"); (s200, [])], None)) /\
  rrun R0 (rl evN1 ++ evG) = None.
Proof. split; [solve_wit|vm_compute; reflexivity]. Qed.

(** ES292: the five events are separate.  Each state below has the
    earlier events of a request without the later ones: validated and
    completely written but not committed; committed but not answered;
    answered but not delivered; delivered before the front end's own
    commit record; and an early response delivered to a request that is
    neither validated nor completely written nor committed. *)
Theorem es292_separate :
  (exists s, rrun R0 (rl (getB 0)) = Some s /\ bcv (r_l s) 0 0 = [] /\ qv s 3 = Some (true, 27, true, false, Some (0, 0))) /\
  (exists s, rrun R0 (rl (getB 0 ++ [LRead _ _ 0 0])) = Some s /\ bcv (r_l s) 0 0 = [(GET, [], 0, 27)] /\ r_rs s 0 0 = []) /\
  (exists s, rrun R0 (rl (getB 0 ++ [LRead _ _ 0 0]) ++ [RGen 0 0]) = Some s /\ r_rs s 0 0 = [(s200, [])] /\ r_dv s 0 0 = 0) /\
  (exists s, rrun R0 (removelast evG2) = Some s /\ r_dv s 0 0 = 1 /\ qv s 3 = Some (true, 27, false, false, Some (0, 0))) /\
  (exists s, rrun R0 evE = Some s /\ r_ed s 0 0 = true /\ bcv (r_l s) 0 0 = [] /\
     qv s 1 = Some (false, 47, false, false, Some (0, 0))).
Proof. repeat split; solve_wit. Qed.

(** ES293, ES294: an early response.  The back end answers 413 from the
    47 bytes of an unvalidated POST and stops; the front end delivers it.
    Final validation can still happen afterwards, but no further byte is
    written, the back end reads nothing more there, and the generation
    takes no new request. *)
Theorem es299_early :
  (exists s, rrun R0 evE = Some s /\ gv s 0 0 = ([], Some (s413, []), true, 0, true) /\ bcv (r_l s) 0 0 = [] /\
     RespObs s 0 0 = ([], Some (s413, [])) /\ qv s 1 = Some (false, 47, false, false, Some (0, 0))) /\
  (exists s, rrun R0 (evE ++ rl evI) = Some s /\ qv s 1 = Some (true, 47, false, false, Some (0, 0))) /\
  rrun R0 (evE ++ rl (evI ++ [LWrite _ _ 1 1])) = None /\
  rrun R0 (evE ++ rl [LRead _ _ 0 0]) = None /\
  rrun R0 (evE ++ rl [LStart _ _ 3; LHead _ _ 3 fb; LAssign _ _ 3 0]) = None.
Proof. split; [solve_wit|]. split; [solve_wit|]. repeat split; vm_compute; reflexivity. Qed.

(** ES295: cancel after an early response.  The request is aborted, the
    generation closed with its early response and 47 bytes kept; the next
    request goes to generation 1 and gets its own final response there. *)
Theorem es299_cancel : exists s, rrun R0 evK = Some s /\
  s_gen _ _ _ (r_l s) 0 = 1 /\ s_clo _ _ _ (r_l s) 0 0 = true /\
  bcv (r_l s) 0 0 = [] /\ RespObs s 0 0 = ([], Some (s413, [])) /\
  bcv (r_l s) 0 1 = [(GET, [], 0, 27)] /\ RespObs s 0 1 = ([(s200, [])], None) /\
  qv s 1 = Some (false, 47, false, true, Some (0, 0)) /\ qv s 3 = Some (true, 27, true, false, Some (0, 1)).
Proof. solve_wit. Qed.

(** ** The boundary between streaming and full buffering *)

(** Under full buffering every early response is to a validated request. *)
Corollary fb_early_validated_h2 es s b g p : fbrun R0 es = Some s -> r_er s b g = Some p ->
  exists j, nth_error (s_ids _ _ _ (r_l s) b g) (length (s_bc _ _ _ (r_l s) b g)) = Some j /\
    qSome h2req h2req request (r_l s) j.
Proof.
  destruct contract2 as (Mo & Pc & _).
  exact (fb_early_validated _ _ _ _ _ _ (hv pS) hd q_body (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 rf2 ef2
           Mo Pc (fin2_ok pS) (iv2_sound pS) (lim2_ok pS) (faith2 pS) stab2 efc2 es s b g p).
Qed.

(** With streaming the early response of [evE] answers request 1, which
    has no final request; full buffering refuses the same events. *)
Theorem es299_boundary : (exists s, rrun R0 evE = Some s /\ r_er s 0 0 = Some (s413, []) /\
    s_ids _ _ _ (r_l s) 0 0 = [1] /\ bcv (r_l s) 0 0 = [] /\ qv s 1 = Some (false, 47, false, false, Some (0, 0))) /\
  fbrun R0 evE = None.
Proof. split; [solve_wit|vm_compute; reflexivity]. Qed.

(** ** ES297: the three observation levels are independent *)

(** Same request and response observation, different lifecycle: closing
    the connection after delivery. *)
Theorem sep_life : exists s1 s2, rrun R0 evG = Some s1 /\ rrun R0 (evG ++ rl [LClose _ _ 0]) = Some s2 /\
  ReqObs s1 0 0 = ReqObs s2 0 0 /\ RespObs s1 0 0 = RespObs s2 0 0 /\ LifeObs s1 3 = LifeObs s2 3 /\
  GenObs s1 0 0 <> GenObs s2 0 0.
Proof. solve_wit. Qed.

(** Same request observation, different response observation: the
    delivery count is a condition of ES298. *)
Theorem sep_resp : exists s1 s2, rrun R0 evG = Some s1 /\ rrun R0 (removelast evG) = Some s2 /\
  ReqObs s1 0 0 = ReqObs s2 0 0 /\ fst (RespObs s1 0 0) <> fst (RespObs s2 0 0).
Proof. solve_wit. Qed.

(** The early component is not determined by the others: with and
    without the early response the request observation, the delivery
    count, the delivered final responses and request 1's lifecycle agree,
    but one run delivered 413 and the other nothing.  ES298 is therefore
    stated for final responses only. *)
Theorem sep_early : exists s1 s2, rrun R0 evE = Some s1 /\ rrun R0 (rl (postA 0)) = Some s2 /\
  ReqObs s1 0 0 = ReqObs s2 0 0 /\ r_dv s1 0 0 = r_dv s2 0 0 /\ fst (RespObs s1 0 0) = fst (RespObs s2 0 0) /\
  LifeObs s1 1 = LifeObs s2 1 /\ snd (RespObs s1 0 0) <> snd (RespObs s2 0 0).
Proof. solve_wit. Qed.
