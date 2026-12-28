(** * IV-XI, IV934 to IV937 (file DeltaSerial): executions of an
      intermediary that takes one exchange after another

    A [round] is one exchange over the two hops: the request with its
    text, the request made of it with its text, the responses read
    upstream, and those written downstream, each with the number and the
    value of the upstream response that it is made of.  [serial]: a list
    of rounds that fit ([Valid]) is an execution of [HFXProxy.PRun], in
    which no exchange begins before the last one is over, and what the
    execution shows is read off the list ([Shows]).

    The rounds say nothing of a safety definition or of an implementation.
    What an implementation has to give is [Valid]: texts of the strict
    grammar, the framing of each response for its request, that nothing
    follows what ends a connection, and that each response written is made
    of one that was read for the same exchange. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops.
From IVDelta Require Import DeltaExact DeltaHop DeltaPath.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Instances laid out in order *)
Fixpoint qins (i a : nat) (l : list (request * bytes)) : list qinst :=
  match l with [] => [] | (q, u) :: l => mkQinst i q u a :: qins (S i) (a + length u) l end.
Fixpoint gins (i a : nat) (ll : list (list item)) : list rinst :=
  match ll with [] => [] | l :: ll => gnews i a l ++ gins (S i) (a + length (gtext l)) ll end.
Fixpoint tags {A : Type} (i : nat) (ll : list (list A)) : list (nat * A) :=
  match ll with [] => [] | l :: ll => map (pair i) l ++ tags (S i) ll end.
Definition qtext (l : list (request * bytes)) : bytes := concat (map snd l).
Definition gtexts (ll : list (list item)) : bytes := concat (map gtext ll).
Lemma qins_app i a l m : qins i a (l ++ m) = qins i a l ++ qins (i + length l) (a + length (qtext l)) m.
Proof.
  revert i a. induction l as [|[q u] l IH]; intros i a; cbn; [rewrite !Nat.add_0_r; reflexivity|]. rewrite IH. unfold qtext. cbn. rewrite length_app, Nat.add_assoc, <- Nat.add_succ_comm. reflexivity.
Qed.
Lemma gins_app i a l m : gins i a (l ++ m) = gins i a l ++ gins (i + length l) (a + length (gtexts l)) m.
Proof.
  revert i a. induction l as [|x l IH]; intros i a; cbn; [rewrite !Nat.add_0_r; reflexivity|]. rewrite IH, <- app_assoc. unfold gtexts. cbn. rewrite length_app, Nat.add_assoc, <- Nat.add_succ_comm. reflexivity.
Qed.
Lemma tags_app {A : Type} i (l m : list (list A)) : tags i (l ++ m) = tags i l ++ tags (i + length l) m.
Proof. revert i. induction l as [|x l IH]; intros i; cbn; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH, <- app_assoc, <- Nat.add_succ_comm. reflexivity. Qed.
Lemma gnews_tags i a l : map (fun g => (ri_group g, ri_rsp g)) (gnews i a l) = map (pair i) (map fst l).
Proof. unfold gnews. generalize 0 as o. revert a. induction l as [|[r u] l IH]; intros a o; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma gins_tags i a ll : map (fun g => (ri_group g, ri_rsp g)) (gins i a ll) = tags i (map (map fst) ll).
Proof. revert i a. induction ll as [|l ll IH]; intros i a; cbn; [reflexivity|]. rewrite map_app, gnews_tags, IH. reflexivity. Qed.
Lemma gnews_in i a l g : In g (gnews i a l) -> ri_group g = i /\ In (ri_rsp g, ri_text g) l.
Proof. unfold gnews. generalize 0 as o. revert a. induction l as [|[r u] l IH]; intros a o; cbn; [intros []|]. intros [<-|I]; [auto|]. destruct (IH _ _ I). auto. Qed.
Lemma gnews_len i a l : length (gnews i a l) = length l.
Proof. rewrite <- (length_map ri_text), gnews_text, length_map. reflexivity. Qed.
Lemma qins_in i a l x : In x (qins i a l) -> i <= qi_num x < i + length l /\ nth_error l (qi_num x - i) = Some (qi_req x, qi_text x).
Proof.
  revert i a. induction l as [|[q u] l IH]; intros i a; cbn; [intros []|]. intros [<-|I]; cbn; [rewrite Nat.sub_diag; split; [lia|reflexivity]|]. destruct (IH _ _ I) as (A & B). split; [lia|].
  replace (qi_num x - i) with (S (qi_num x - S i)) by lia. exact B.
Qed.
Lemma gins_in i a ll g : In g (gins i a ll) -> exists l, i <= ri_group g /\ nth_error ll (ri_group g - i) = Some l /\ In (ri_rsp g, ri_text g) l.
Proof.
  revert i a. induction ll as [|l ll IH]; intros i a; cbn; [intros []|]. intros [I|I]%in_app_or.
  - destruct (gnews_in _ _ _ _ I) as (E & J). exists l. rewrite E, Nat.sub_diag. auto.
  - destruct (IH _ _ I) as (l0 & A & B & C). exists l0. split; [lia|]. replace (ri_group g - i) with (S (ri_group g - S i)) by lia. auto.
Qed.
Lemma zip_app {A B : Type} (a b : list A) (l m : list B) : length a = length l -> combine (a ++ b) (l ++ m) = combine a l ++ combine b m.
Proof. revert l. induction a as [|x a IH]; intros [|y l] E; try discriminate E; [reflexivity|]. cbn. f_equal. apply IH. injection E as E. exact E. Qed.
Lemma map_snd_zip {A B : Type} (a : list A) (l : list B) : length a = length l -> map snd (combine a l) = l.
Proof. revert l. induction a as [|x a IH]; intros [|y l] E; try discriminate E; [reflexivity|]. cbn. f_equal. apply IH. injection E as E. exact E. Qed.
Definition row {A : Type} (l : list A) : list (nat * A) := combine (seq 0 (length l)) l.
Lemma row_snoc {A : Type} (l : list A) x : row (l ++ [x]) = row l ++ [(length l, x)].
Proof. unfold row. rewrite length_app, seq_app, zip_app by apply length_seq. reflexivity. Qed.
Lemma row_app {A : Type} (l m : list A) : row (l ++ m) = row l ++ combine (seq (length l) (length m)) m.
Proof. unfold row. rewrite length_app, seq_app, zip_app by apply length_seq. reflexivity. Qed.

(** ** The program of an intermediary that asks and answers only with what
       it has received whole *)
Section Prog.
Variables (cd : ccfg) (sd : scfg) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop).
Definition relay_prog : program (h1_front cd sd) :=
  mkProgram (h1_front cd sd) (fun v q' => match v with Whole q => Send q q' | Headed _ => False end) (fun _ => False)
    (fun h x => exists n r, h_view h = Read n r /\ Pass (h_req h) r (ri_rsp x)) (fun _ _ => False) (fun _ => False).
End Prog.

(** ** Rounds *)
Record drow := Dr { dr_at : nat; dr_of : response; dr_it : item }.
Record round := Round {
  x_q : request; x_u : bytes; x_a : request; x_v : bytes; x_up : list item; x_dn : list drow;
  x_de : bool; x_ue : bool }.                         (* it ends the connection downstream; upstream *)
Definition x_dit (x : round) : list item := map dr_it (x_dn x).
Definition Leg (px : bool) (q : request) (u : bytes) (l : list item) (e : bool) : Prop :=
  req_trailers q = [] /\ exists cl k, ReqOctets strict u q cl /\ Group (req_method q) l k /\ (e = false -> cl = false /\ ReqPersists px q /\ k = CKeep).
Record RoundOk (px pu : bool) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop) (done : list round) (x : round) : Prop := {
  rk_dn : Leg px (x_q x) (x_u x) (x_dit x) (x_de x);
  rk_up : Leg pu (x_a x) (x_v x) (x_up x) (x_ue x);
  rk_send : Send (x_q x) (x_a x);
  rk_pass : Forall (fun y => nth_error (tags 0 (map (map fst) (map x_up (done ++ [x])))) (dr_at y) = Some (length done, dr_of y) /\ Pass (x_a x) (dr_of y) (fst (dr_it y))) (x_dn x) }.
Definition open_round (x : round) : Prop := x_de x = false /\ x_ue x = false.
Inductive Valid (px pu : bool) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop) : list round -> Prop :=
| V_nil : Valid px pu Send Pass []
| V_snoc done x : Valid px pu Send Pass done -> Forall open_round done -> RoundOk px pu Send Pass done x -> Valid px pu Send Pass (done ++ [x]).

(** *** Events that end nothing *)
Definition still (e : xev) : Prop :=
  calm e /\ match e with XcEnd _ | XcClose | XsEnd _ | XsShut | XsGone | XcQuiet => False | _ => True end.

Section Serial.
Variables (cd cu : ccfg) (sd su : scfg) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (P3 : k_lv sd = Must) (P4 : c_persist cu = true) (P5 : k_persist su = true) (P6 : k_lv su = Must).
Local Notation F := (h1_front cd sd).
Local Notation G := (relay_prog cd sd Send Pass).
Local Notation Run := (PRun G cu su jfresh).
Implicit Types t : list (pev F).

(** What an execution shows, from the rounds. *)
Definition dq (x : round) := (x_q x, x_u x).
Definition uq (x : round) := (x_a x, x_v x).
Record Side (t : list xev) (ql : list (request * bytes)) (rl : list (list item)) : Prop := {
  si_begun : begun t = qins 0 0 ql;
  si_gens : gens t = gins 0 0 rl;
  si_takes : takes t = map took (begun t);
  si_reads : reads_in t = map readof (gens t);
  si_still : Forall still t;
  si_out : outs ToServer t = qtext ql;
  si_in : outs ToClient t = gtexts rl }.
Definition hand_of (i : nat) (a : request) (at_ : nat) (y : drow) : hand := mkHand 0 i at_ a (Read (dr_at y) (dr_of y)).
Record Shows (l : list round) t : Prop := {
  sw_dn : Side (down_ev t) (map dq l) (map x_dit l);
  sw_up : Side (up_ev 0 t) (map uq l) (map x_up l);
  sw_holds : holds t = map (fun p => (fst p, Whole (snd p))) (row (map x_q l));
  sw_sends : map sd_src (sends t) = map Some (seq 0 (length l));
  sw_conn : Forall (fun x => sd_conn x = 0) (sends t);
  sw_picks : map (fun h => (h_conn h, (h_for h, h_view h))) (picks t) = map (fun p => (0, (fst p, Read (dr_at (snd p)) (dr_of (snd p))))) (tags 0 (map x_dn l));
  sw_gives : map snd (gives t) = map OfHand (seq 0 (length (tags 0 (map x_dn l)))) }.

(** *** One more exchange on a connection *)
Definition trip (n o a : nat) (q : request) (u : bytes) (b cl : bool) (l : list item) (m0 m1 : cmode) : list xev :=
  XcStart n q u o :: ask_ev n o q u b ++ answer_ev n a l cl :: XsWrite (gtext l) :: XcArrive (gtext l) :: read_ev n a l m0 m1.
Lemma read_ev_shows n a l m0 m1 : let t := read_ev n a l m0 m1 in
  begun t = [] /\ gens t = [] /\ takes t = [] /\ reads_in t = map readof (gnews n a l) /\ Forall still t /\ outs ToServer t = [] /\ outs ToClient t = [].
Proof.
  cbv zeta. unfold gnews. generalize 0 as o. revert a. induction l as [|[r u] l IH]; intros a o; cbn [read_ev map fst snd insts]; [repeat split; constructor|].
  destruct (IH (a + length u) (S o)) as (A & B & C & D & E & H & K). unfold begun, gens, takes, reads_in, outs in *. cbn [flat_map ev_begun ev_gens ev_takes ev_reads app map]. rewrite D. repeat split; auto; try (constructor; [split; exact I|exact E]).
Qed.
Lemma side_snoc (t : list xev) ql rl q u l b cl m0 m1 k : Side t ql rl -> length ql = length rl -> req_trailers q = [] -> Group (req_method q) l k ->
  Side (t ++ trip (length ql) (length (qtext ql)) (length (gtexts rl)) q u b cl l m0 m1) (ql ++ [(q, u)]) (rl ++ [l]).
Proof.
  intros [A B C D E H K] Ln Tq Gr. destruct (read_ev_shows (length ql) (length (gtexts rl)) l m0 m1) as (A1 & B1 & C1 & D1 & E1 & H1 & K1). cbv zeta in *.
  assert (T : trip (length ql) (length (qtext ql)) (length (gtexts rl)) q u b cl l m0 m1 = (XcStart (length ql) q u (length (qtext ql)) :: ask_ev (length ql) (length (qtext ql)) q u b ++ [answer_ev (length ql) (length (gtexts rl)) l cl; XsWrite (gtext l); XcArrive (gtext l)]) ++ read_ev (length ql) (length (gtexts rl)) l m0 m1)
    by (unfold trip; cbn; reflexivity).
  rewrite T. clear T. split; unfold begun, gens, takes, reads_in, outs in *.
  - rewrite !flat_map_app, A1, A, qins_app. cbn. rewrite ?app_nil_r. reflexivity.
  - rewrite !flat_map_app, B1, B, gins_app. cbn. rewrite ?app_nil_r, Ln. reflexivity.
  - rewrite !flat_map_app, A1, C1, C, map_app. cbn. rewrite ?app_nil_r. reflexivity.
  - rewrite !flat_map_app, B1, D1, D, map_app. cbn. rewrite ?app_nil_r. reflexivity.
  - apply Forall_app. split; [exact E|]. apply Forall_app. split; [|exact E1]. cbn. repeat (constructor; [split; try exact I; try exact Tq; cbn; eauto|]); [|constructor].
    apply Forall_forall. intros g Ig. destruct (gnews_in _ _ _ _ Ig) as (_ & J). exact (proj1 (Forall_forall _ _) (group_calm _ _ _ Gr) _ J).
  - rewrite !flat_map_app, H1, H. unfold qtext. rewrite map_app, concat_app. cbn. rewrite ?app_nil_r. reflexivity.
  - rewrite !flat_map_app, K1, K. unfold gtexts. rewrite map_app, concat_app. cbn. rewrite ?app_nil_r. reflexivity.
Qed.

(** *** Paths, as parts of the proxy's execution *)
Lemma down_path t b l b' ups : Path cd sd b l b' -> Forall (fun e => ev_gens e = []) l -> Run t (mkPst (F := F) b ups) -> Run (t ++ map (PDown (F := F)) l) (mkPst (F := F) b' ups).
Proof.
  intros P. revert t. induction P as [b|b e b1 l b2 S _ IH]; intros t N R; [rewrite app_nil_r; exact R|]. inversion N; subst. cbn [map]. change (PDown (F := F) e :: map (PDown (F := F)) l) with ([PDown (F := F) e] ++ map (PDown (F := F)) l). rewrite app_assoc.
  apply IH; [assumption|]. exact (PR_step F G cu su _ _ _ _ _ R (PS_down F G cu su t b ups e b1 S H1)).
Qed.
Lemma up_path t s b l b' : Path cu su b l b' -> Forall (fun e => ev_begun e = []) l -> Run t (mkPst (F := F) s [b]) -> Run (t ++ map (PUp (F := F) 0) l) (mkPst (F := F) s [b']).
Proof.
  intros P. revert t. induction P as [b|b e b1 l b2 S _ IH]; intros t N R; [rewrite app_nil_r; exact R|]. inversion N; subst. cbn [map]. change (PUp (F := F) 0 e :: map (PUp (F := F) 0) l) with ([PUp (F := F) 0 e] ++ map (PUp (F := F) 0) l). rewrite app_assoc.
  apply IH; [assumption|]. exact (PR_step F G cu su _ _ _ _ _ R (PS_up F G cu su t s [] b e b1 [] S H1)).
Qed.
Lemma picks_path t s b hs : Forall (PickOk t [b]) hs -> Run t (mkPst (F := F) s [b]) -> Run (t ++ map (PPick (F := F)) hs) (mkPst (F := F) s [b]).
Proof.
  intros P. revert t P. induction hs as [|h hs IH]; intros t P R; [rewrite app_nil_r; exact R|]. inversion P as [|? ? Ph Pt]; subst. cbn [map]. change (PPick (F := F) h :: map (PPick (F := F)) hs) with ([PPick (F := F) h] ++ map (PPick (F := F)) hs). rewrite app_assoc.
  apply IH; [|exact (PR_step F G cu su _ _ _ _ _ R (PS_pick F G cu su t s [b] h Ph))].
  apply Forall_forall. intros h' I. pose proof (proj1 (Forall_forall _ _) Pt h' I) as (k & s0 & N & Ns & Ok). exists k, s0. split; [exact N|]. split; [exact Ns|]. destruct (h_view h'); [|exact Ok].
  unfold up_ev in *. rewrite flat_map_app. cbn [flat_map ev_up app]. rewrite app_nil_r. exact Ok.
Qed.

(** What the parts show. *)
Definition only_down (l : list (pev F)) (d : list xev) : Prop := down_ev l = d /\ up_ev 0 l = [] /\ holds l = [] /\ picks l = [] /\ sends l = [].
Lemma of_down l : down_ev (map (PDown (F := F)) l) = l /\ up_ev 0 (map (PDown (F := F)) l) = [] /\ holds (map (PDown (F := F)) l) = [] /\ picks (map (PDown (F := F)) l) = [] /\ sends (map (PDown (F := F)) l) = [] /\ gives (map (PDown (F := F)) l) = [].
Proof. induction l as [|e l (A & B & C & D & E & H)]; [repeat split|]. unfold down_ev, up_ev, holds, picks, sends, gives in *. cbn [map flat_map ev_down ev_up app]. rewrite A, B, C, D, E, H. repeat split. Qed.
Lemma of_up l : down_ev (map (PUp (F := F) 0) l) = [] /\ up_ev 0 (map (PUp (F := F) 0) l) = l /\ holds (map (PUp (F := F) 0) l) = [] /\ picks (map (PUp (F := F) 0) l) = [] /\ sends (map (PUp (F := F) 0) l) = [] /\ gives (map (PUp (F := F) 0) l) = [].
Proof. induction l as [|e l (A & B & C & D & E & H)]; [repeat split|]. unfold down_ev, up_ev, holds, picks, sends, gives in *. cbn [map flat_map ev_down ev_up app Nat.eqb]. rewrite A, B, C, D, E, H. repeat split. Qed.
Lemma of_picks l : down_ev (map (PPick (F := F)) l) = [] /\ up_ev 0 (map (PPick (F := F)) l) = [] /\ holds (map (PPick (F := F)) l) = [] /\ picks (map (PPick (F := F)) l) = l /\ sends (map (PPick (F := F)) l) = [] /\ gives (map (PPick (F := F)) l) = [].
Proof. induction l as [|e l (A & B & C & D & E & H)]; [repeat split|]. unfold down_ev, up_ev, holds, picks, sends, gives in *. cbn [map flat_map ev_down ev_up app]. rewrite A, B, C, D, E, H. repeat split. Qed.

(** ** One round *)
Definition at_rest (l : list round) (t : list (pev F)) : Prop := exists gd wd gu wu,
  Run t (mkPst (F := F) (restK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd, restS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd)
    [(restK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu, restS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu)]).
Definition round_ev (l : list round) (x : round) (hs : list hand) (ks : list source) (m0 m1 n0 n1 : cmode) : list (pev F) :=
  let n := length l in let od := length (qtext (map dq l)) in let ad := length (gtexts (map x_dit l)) in let ou := length (qtext (map uq l)) in let au := length (gtexts (map x_up l)) in
  map (PDown (F := F)) (XcStart n (x_q x) (x_u x) od :: ask_ev n od (x_q x) (x_u x) (x_de x)) ++ [PHold (F := F) n (Whole (x_q x)); PSend (F := F) 0 (XcStart n (x_a x) (x_v x) ou) (Some n)] ++
  map (PUp (F := F) 0) (ask_ev n ou (x_a x) (x_v x) (x_ue x) ++ answer_ev n au (x_up x) (x_ue x) :: XsWrite (gtext (x_up x)) :: XcArrive (gtext (x_up x)) :: read_ev n au (x_up x) n0 n1) ++
  map (PPick (F := F)) hs ++ [PGive (F := F) (answer_ev n ad (x_dit x) (x_de x)) ks] ++
  map (PDown (F := F)) (XsWrite (gtext (x_dit x)) :: XcArrive (gtext (x_dit x)) :: read_ev n ad (x_dit x) m0 m1).
Definition at_of (l : list round) (x : round) (y : drow) : nat := match nth_error (gins 0 0 (map x_up (l ++ [x]))) (dr_at y) with Some g => ri_at g | None => 0 end.
Definition hands (l : list round) (x : round) : list hand := map (fun y => hand_of (length l) (x_a x) (at_of l x y) y) (x_dn x).
Lemma given_all n a0 (H : drow -> hand) t : forall (ys : list drow) o a pre, picks t = pre ++ map H ys -> (forall y, In y ys -> h_view (H y) = Read (dr_at y) (dr_of y) /\ h_req (H y) = a0) ->
  Forall (fun y => Pass a0 (dr_of y) (fst (dr_it y))) ys -> Forall2 (GivenOf G t) (insts n o a (map fst (map dr_it ys)) (map snd (map dr_it ys))) (map OfHand (seq (length pre) (length ys))).
Proof.
  induction ys as [|y ys IH]; intros o a pre E V P; [constructor|]. inversion P as [|? ? Py Pt]; subst. cbn [map insts length seq]. constructor.
  - exists (H y). split; [rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. destruct (V y (or_introl eq_refl)) as (A & B). cbn. rewrite B. eauto.
  - replace (S (length pre)) with (length (pre ++ [H y])) by (rewrite length_app; cbn; lia). apply IH; [rewrite E, <- app_assoc; reflexivity|intros z I; exact (V z (or_intror I))|exact Pt].
Qed.
Lemma ask_none i a q u b : Forall (fun e => ev_gens e = []) (ask_ev i a q u b) /\ Forall (fun e => ev_begun e = []) (ask_ev i a q u b).
Proof. split; repeat constructor. Qed.
Lemma read_none i a l m0 m1 : Forall (fun e => ev_gens e = []) (read_ev i a l m0 m1) /\ Forall (fun e => ev_begun e = []) (read_ev i a l m0 m1).
Proof. revert a. induction l as [|[r u] l IH]; intros a; cbn; [split; constructor|]. destruct (IH (a + length u)). split; constructor; auto. Qed.
Theorem round_run l t x : at_rest l t -> Shows l t -> RoundOk (k_proxy sd) (k_proxy su) Send Pass l x -> exists m0 m1 n0 n1 bd bu,
  let t' := t ++ round_ev l x (hands l x) (map OfHand (seq (length (picks t)) (length (x_dn x)))) m0 m1 n0 n1 in
  Run t' (mkPst (F := F) bd [bu]) /\ Shows (l ++ [x]) t' /\ c_wait (fst bd) = [] /\ c_wait (fst bu) = [] /\ (open_round x -> at_rest (l ++ [x]) t').
Proof.
  intros (gd & wd & gu & wu & R) Sh [(Tq & cl & k & U & Gd & Ed) (Ta & cu0 & k' & V & Gu & Eu) Sd Ps].
  set (n := length l) in *. set (od := length (qtext (map dq l))). set (ad := length (gtexts (map x_dit l))). set (ou := length (qtext (map uq l))). set (au := length (gtexts (map x_up l))).
  assert (Lq : length (map x_q l) = n) by apply length_map. assert (La : length (map x_a l) = n) by apply length_map.
  set (m0 := if says_close (req_fields (x_q x)) then MQuiet else MSend). set (n0 := if says_close (req_fields (x_a x)) then MQuiet else MSend).
  exists m0, (after (x_q x) k), n0, (after (x_a x) k').
  exists (doneK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x) (x_dit x) k, doneS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_dit x) (x_de x) (x_de x)).
  exists (doneK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu (x_a x) (x_v x) (x_up x) k', doneS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu (x_a x) (x_v x) (x_up x) (x_ue x) (x_ue x)).
  cbv zeta. unfold round_ev. fold n od ad ou au. set (hs := hands l x). set (ks := map OfHand (seq (length (picks t)) (length (x_dn x)))).
  set (E1 := XcStart n (x_q x) (x_u x) od :: ask_ev n od (x_q x) (x_u x) (x_de x)). set (E2 := ask_ev n ou (x_a x) (x_v x) (x_ue x) ++ answer_ev n au (x_up x) (x_ue x) :: XsWrite (gtext (x_up x)) :: XcArrive (gtext (x_up x)) :: read_ev n au (x_up x) n0 (after (x_a x) k')).
  set (E3 := XsWrite (gtext (x_dit x)) :: XcArrive (gtext (x_dit x)) :: read_ev n ad (x_dit x) m0 (after (x_q x) k)).
  assert (Cd : x_de x = false -> cl = false /\ ReqPersists (k_proxy sd) (x_q x)) by (intros Q; destruct (Ed Q) as (? & ? & _); auto).
  assert (Cu : x_ue x = false -> cu0 = false /\ ReqPersists (k_proxy su) (x_a x)) by (intros Q; destruct (Eu Q) as (? & ? & _); auto).
  (* the request comes in *)
  assert (R1 : Run (t ++ map (PDown (F := F)) E1) (mkPst (F := F) (askedK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x), askedS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_de x))
    [(restK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu, restS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu)])).
  { refine (down_path _ _ _ _ _ _ _ R); [|constructor; [reflexivity|exact (proj1 (ask_none _ _ _ _ _))]]. unfold E1. rewrite <- Lq. eapply PA_cons; [exact (start_step cd sd P1 _ _ _ _ _ _ _ _ U)|]. exact (ask_path cd sd _ _ _ _ _ _ _ _ _ U Cd). }
  set (t1 := t ++ map (PDown (F := F)) E1) in *.
  assert (R2 : Run ((t1 ++ [PHold (F := F) n (Whole (x_q x))]) ++ [PSend (F := F) 0 (XcStart n (x_a x) (x_v x) ou) (Some n)]) (mkPst (F := F) (askedK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x), askedS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_de x))
    [(mkCconn (gtexts (map x_up l)) [] EOpen (map x_a l ++ [x_a x]) [x_a x] gu (qtext (map uq l)) (x_v x) (if says_close (req_fields (x_a x)) then MQuiet else MSend), restS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu)])).
  { eapply PR_step; [eapply PR_step; [exact R1|]|].
    - apply PS_hold. cbn. rewrite map_app, nth_error_app2; rewrite length_map, Lq; [rewrite Nat.sub_diag; reflexivity|exact (le_n _)].
    - rewrite <- La. unfold ou. refine (PS_send F G cu su _ _ [] _ _ _ [] _ (Some _) (start_step cu su P4 _ _ _ _ _ _ _ _ V) eq_refl _). cbn [MadeOf qi_req]. rewrite La. exists n, (Whole (x_q x)). split; [|exact Sd].
      unfold t1. rewrite <- app_assoc. destruct (records_kept F t (map (PDown (F := F)) E1 ++ [PHold (F := F) n (Whole (x_q x))])) as (-> & _). destruct (records_kept F (map (PDown (F := F)) E1) [PHold (F := F) n (Whole (x_q x))]) as (-> & _).
      assert (Lh : length (holds t) = n) by (rewrite (sw_holds _ _ Sh), length_map; unfold row; rewrite length_combine, length_seq, Lq; apply Nat.min_id).
      rewrite (proj1 (proj2 (proj2 (of_down E1)))). cbn [holds flat_map app]. rewrite nth_error_app2; rewrite Lh; [rewrite Nat.sub_diag; reflexivity|exact (le_n _)]. }
  rewrite <- app_assoc in R2. cbn [app] in R2. set (t2 := t1 ++ _) in *.
  assert (R3 : Run (t2 ++ map (PUp (F := F) 0) E2) (mkPst (F := F) (askedK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x), askedS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_de x))
    [(doneK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu (x_a x) (x_v x) (x_up x) k', doneS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu (x_a x) (x_v x) (x_up x) (x_ue x) (x_ue x))])).
  { refine (up_path _ _ _ _ _ _ _ R2).
    - unfold E2. rewrite <- La. eapply path_app; [exact (ask_path cu su _ _ _ gu _ _ _ _ _ V Cu)|]. eapply PA_cons.
      + eapply (answer_step cu su P5 P6 _ _ _ _ _ _ _ _ _ _ (x_ue x) Gu); [|auto]. intros ->. destruct (x_ue x); [reflexivity|]. destruct (Eu eq_refl) as (_ & _ & Q). discriminate Q.
      + exact (reply_path cu su _ _ _ _ _ _ _ _ _ _ _ Gu).
    - unfold E2. apply Forall_app. split; [exact (proj2 (ask_none _ _ _ _ _))|]. do 3 (constructor; [reflexivity|]). exact (proj2 (read_none _ _ _ _ _)). }
  set (t3 := t2 ++ _) in *.
  (* what the upstream connection shows now *)
  assert (U3 : up_ev 0 t3 = up_ev 0 t ++ trip n ou au (x_a x) (x_v x) (x_ue x) (x_ue x) (x_up x) n0 (after (x_a x) k')).
  { unfold t3, t2, t1. unfold up_ev. rewrite !flat_map_app. change (flat_map (ev_up F 0)) with (up_ev (F := F) 0). rewrite (proj1 (proj2 (of_down E1))), (proj1 (proj2 (of_up E2))). cbn. rewrite app_nil_r. rewrite <- app_assoc. reflexivity. }
  assert (S3 : Side (up_ev 0 t3) (map uq (l ++ [x])) (map x_up (l ++ [x]))).
  { rewrite U3, !map_app. cbn [map]. replace n with (length (map uq l)) by apply length_map. exact (side_snoc _ _ _ _ _ _ _ _ _ _ _ (sw_up _ _ Sh) ltac:(rewrite !length_map; reflexivity) Ta Gu). }
  assert (P3' : picks t3 = picks t).
  { unfold t3, t2, t1. unfold picks. rewrite !flat_map_app. change (flat_map _ (map (PDown (F := F)) E1)) with (picks (map (PDown (F := F)) E1)). change (flat_map _ (map (PUp (F := F) 0) E2)) with (picks (map (PUp (F := F) 0) E2)).
    rewrite (proj1 (proj2 (proj2 (proj2 (of_down E1))))), (proj1 (proj2 (proj2 (proj2 (of_up E2))))). cbn. rewrite !app_nil_r. reflexivity. }
  assert (R4 : Run (t3 ++ map (PPick (F := F)) hs) (mkPst (F := F) (askedK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x), askedS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_de x))
    [(doneK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu (x_a x) (x_v x) (x_up x) k', doneS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu (x_a x) (x_v x) (x_up x) (x_ue x) (x_ue x))])).
  { refine (picks_path _ _ _ _ _ R3). apply Forall_forall. intros h I. unfold hs, hands in I. apply in_map_iff in I as (y & <- & Iy). destruct (proj1 (Forall_forall _ _) Ps _ Iy) as (Ny & _).
    eexists _, _. split; [reflexivity|]. cbn [hand_of h_for h_req h_view h_at h_conn]. split; [cbn; rewrite nth_error_app2; rewrite La; [unfold n; rewrite Nat.sub_diag; reflexivity|exact (le_n _)]|].
    rewrite (si_reads _ _ _ S3), (si_gens _ _ _ S3), nth_error_map. rewrite <- gins_tags with (a := 0), nth_error_map in Ny. unfold at_of. destruct (nth_error _ (dr_at y)) as [g|] eqn:Ng; [|discriminate Ny]. injection Ny as Eg Er. cbn [option_map]. unfold readof. rewrite Eg, Er. eauto. }
  set (t4 := t3 ++ _) in *.
  assert (P4' : picks t4 = picks t ++ hs) by (unfold t4; rewrite (proj1 (proj2 (records_kept F t3 _))), P3', (proj1 (proj2 (proj2 (proj2 (of_picks hs))))); reflexivity).
  assert (R5 : Run (t4 ++ [PGive (F := F) (answer_ev n ad (x_dit x) (x_de x)) ks]) (mkPst (F := F) (askedK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x), saidS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_dit x) (x_de x) (x_de x))
    [(doneK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu (x_a x) (x_v x) (x_up x) k', doneS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu (x_a x) (x_v x) (x_up x) (x_ue x) (x_ue x))])).
  { eapply PR_step; [exact R4|]. apply PS_give.
    - cbn [f_step h1_front]. rewrite <- Lq. eapply (answer_step cd sd P2 P3 _ _ _ _ _ _ _ _ _ _ (x_de x) Gd); [|auto]. intros ->. destruct (x_de x); [reflexivity|]. destruct (Ed eq_refl) as (_ & _ & Q). discriminate Q.
    - cbn. intros Q. apply (f_equal (@length _)) in Q. rewrite gnews_len in Q. pose proof (group_len _ _ _ Gd). destruct (x_dit x); [congruence|discriminate Q].
    - cbn. unfold ks, gnews, x_dit. apply (given_all n (x_a x) (fun y => hand_of (length l) (x_a x) (at_of l x y) y)); [exact P4'|auto|]. eapply Forall_impl; [|exact Ps]. intros y (_ & Q). exact Q. }
  assert (R6 : Run ((t4 ++ [PGive (F := F) (answer_ev n ad (x_dit x) (x_de x)) ks]) ++ map (PDown (F := F)) E3) (mkPst (F := F) (doneK (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd (x_q x) (x_u x) (x_dit x) k, doneS (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) wd (x_q x) (x_u x) (x_dit x) (x_de x) (x_de x))
    [(doneK (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu (x_a x) (x_v x) (x_up x) k', doneS (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) wu (x_a x) (x_v x) (x_up x) (x_ue x) (x_ue x))])).
  { refine (down_path _ _ _ _ _ _ _ R5); [|do 2 (constructor; [reflexivity|]); exact (proj1 (read_none _ _ _ _ _))]. unfold E3. rewrite <- Lq. exact (reply_path cd sd _ _ _ _ _ _ _ _ _ _ _ Gd). }
  assert (Et : (t4 ++ [PGive (F := F) (answer_ev n ad (x_dit x) (x_de x)) ks]) ++ map (PDown (F := F)) E3 =
    t ++ map (PDown (F := F)) E1 ++ [PHold (F := F) n (Whole (x_q x)); PSend (F := F) 0 (XcStart n (x_a x) (x_v x) ou) (Some n)] ++ map (PUp (F := F) 0) E2 ++ map (PPick (F := F)) hs ++ [PGive (F := F) (answer_ev n ad (x_dit x) (x_de x)) ks] ++ map (PDown (F := F)) E3).
  { unfold t4, t3, t2, t1. rewrite <- !app_assoc. reflexivity. }
  rewrite Et in R6. clear Et. split; [exact R6|]. split; [|split; [reflexivity|split; [reflexivity|]]].
  - set (tl := map (PDown (F := F)) E1 ++ _). destruct (records_kept F t tl) as (X1 & X2 & X3 & X4 & X5 & X6).
    assert (Y : holds tl = [(n, Whole (x_q x))] /\ picks tl = hs /\ sends tl = [mkSending 0 (mkQinst n (x_a x) (x_v x) ou) (Some n)] /\ gives tl = combine (gnews n ad (x_dit x)) ks /\
      down_ev tl = trip n od ad (x_q x) (x_u x) (x_de x) (x_de x) (x_dit x) m0 (after (x_q x) k) /\ up_ev 0 tl = trip n ou au (x_a x) (x_v x) (x_ue x) (x_ue x) (x_up x) n0 (after (x_a x) k')).
    { unfold tl. destruct (of_down E1) as (A1 & A2 & A3 & A4 & A5 & A6). destruct (of_down E3) as (B1 & B2 & B3 & B4 & B5 & B6). destruct (of_up E2) as (C1 & C2 & C3 & C4 & C5 & C6). destruct (of_picks hs) as (D1 & D2 & D3 & D4 & D5 & D6).
      unfold holds, picks, sends, gives, down_ev, up_ev in *. rewrite !flat_map_app. rewrite A1, A2, A3, A4, A5, A6, B1, B2, B3, B4, B5, B6, C1, C2, C3, C4, C5, C6, D1, D2, D3, D4, D5, D6. cbn. rewrite !app_nil_r. repeat split; reflexivity. }
    destruct Y as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6). assert (Lh : length (picks t) = length (tags 0 (map x_dn l))) by (rewrite <- (length_map (fun h => (h_conn h, (h_for h, h_view h)))), (sw_picks _ _ Sh); apply length_map).
    split.
    + rewrite X5, Y5, !map_app. cbn [map]. replace n with (length (map dq l)) by apply length_map. exact (side_snoc _ _ _ _ _ _ _ _ _ _ _ (sw_dn _ _ Sh) ltac:(rewrite !length_map; reflexivity) Tq Gd).
    + rewrite X6, Y6, !map_app. cbn [map]. replace n with (length (map uq l)) by apply length_map. exact (side_snoc _ _ _ _ _ _ _ _ _ _ _ (sw_up _ _ Sh) ltac:(rewrite !length_map; reflexivity) Ta Gu).
    + rewrite X1, Y1, (sw_holds _ _ Sh), map_app. cbn [map]. rewrite row_snoc, map_app, Lq. reflexivity.
    + rewrite X3, Y3, map_app, (sw_sends _ _ Sh), length_app, seq_app, map_app. reflexivity.
    + rewrite X3, Y3. apply Forall_app. split; [exact (sw_conn _ _ Sh)|]. constructor; [reflexivity|constructor].
    + rewrite X2, Y2, !map_app, (sw_picks _ _ Sh), tags_app, map_app, length_map. cbn [tags map Nat.add]. rewrite app_nil_r. f_equal. unfold hs, hands. rewrite !map_map. reflexivity.
    + rewrite X4, Y4, map_app, (sw_gives _ _ Sh), map_app, tags_app, length_app, seq_app, map_app. f_equal. cbn [tags map]. rewrite app_nil_r, length_map. unfold ks. rewrite Lh. apply map_snd_zip.
      rewrite length_map, length_seq. unfold x_dit. rewrite gnews_len, length_map. reflexivity.
  - intros (Od & Ou). destruct (Ed Od) as (_ & Rq & ->). destruct (Eu Ou) as (_ & Ra & ->). match goal with |- at_rest _ ?T0 => set (T := T0) in * end. clearbody T. rewrite Od, Ou in R6. apply persists_close in Rq, Ra.
    destruct (done_rest (gtexts (map x_dit l)) (qtext (map dq l)) (map x_q l) gd wd (x_q x) (x_u x) (x_dit x) Rq) as (Q1 & Q2). destruct (done_rest (gtexts (map x_up l)) (qtext (map uq l)) (map x_a l) gu wu (x_a x) (x_v x) (x_up x) Ra) as (Q3 & Q4).
    rewrite Q1, Q2, Q3, Q4 in R6. unfold at_rest. do 4 eexists. rewrite !map_app. unfold gtexts, qtext in *. rewrite !map_app, !concat_app. cbn [map concat]. rewrite !app_nil_r. exact R6.
Qed.

(** ** A list of rounds that fit is an execution *)
Definition run_shows (l : list round) (t : list (pev F)) : Prop := Shows l t /\ exists s bu, Run t s /\ nth_error (p_up s) 0 = Some bu /\ c_wait (fst (p_dn s)) = [] /\ c_wait (fst bu) = [].
Theorem serial l : Valid (k_proxy sd) (k_proxy su) Send Pass l -> exists t, run_shows l t /\ (Forall open_round l -> at_rest l t).
Proof.
  induction 1 as [|l x V (t & Rs & Re) O Rk].
  - assert (R0 : Run [POpen (F := F)] (mkPst (F := F) jfresh [jfresh])) by exact (PR_step F G cu su _ [] _ _ _ (PR_here F G cu su jfresh) (PS_open F G cu su [] jfresh [])).
    exists [POpen (F := F)]. split; [split|].
    + repeat split; constructor.
    + eexists _, _. split; [exact R0|]. repeat split.
    + intros _. exists [], [], [], []. exact R0.
  - destruct (round_run l t x (Re O) (proj1 Rs) Rk) as (m0 & m1 & n0 & n1 & bd & bu & R & Sh & W1 & W2 & Op). eexists. split; [split; [exact Sh|]|].
    + eexists _, _. split; [exact R|]. split; [reflexivity|]. auto.
    + intros F0. apply Forall_app in F0 as (_ & F0). inversion F0; subst. auto.
Qed.
End Serial.
