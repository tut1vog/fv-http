(** * SD-2.0-X-A, continued: the four that begin with HTTP/2

    PH-19, 20, 22 and 23.  The client speaks HTTP/2, by frames and octets;
    the intermediary passes a request on over HTTP/1.1 as it has it: the
    method, the path, the fields and the content, and compares none of
    them ([copies], [TRHistAnyEx.as_is]).  Then the origin does what it does
    in [TRHistAnyEx].

    - [put_behind]: the events of any connection, with any rule for
      writing, are those of an upstream connection, if each request begun
      there is made of one in hand;
    - [wrong_length] (PH-19): the content-length field says less than the
      frames hold; [wrong_coding] (PH-20): the fields say chunked;
      [too_long] (PH-22): the field says more, and the request of another
      stream is taken for the rest; [line_in_path] (PH-23): the path holds
      the end of a request, and the origin has two whole ones;
    - [any_front]: in every execution of an intermediary, whatever its
      front and the rules, an upstream connection with one of these
      breaks the core;
    - [only_line_any]: in the executions of the nine, [k_line] and no other
      clause ([TRHistPart]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFUri HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFDuplexEx HFXRun HFXInst HFXOctets HFXProxy HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx QARead QARecv QAPair TRCommon TRHop HXWrite HXWriteEx TRHistMech TRHistEx TRHistPart TRHistAny TRHistAnyEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One connection upstream *)
Section Up.
Variable F : front.
Variables (dn : f_st F -> f_ev F -> f_st F -> Prop) (w : wrule) (h : krule) (r : rule) (cu : ccfg) (su : scfg) (G : program F) (d0 : f_st F).
Local Abbreviation Wr := (Written F dn w h r cu su d0 G).
(** [src]: of which request in hand the [i]th is made. *)
Definition put_as (src : nat -> option nat) (e : xev) : pev F := match ev_begun e with [] => @PUp F 0 e | x :: _ => @PSend F 0 e (src (qi_num x)) end.
Lemma put_behind t0 d src t b : Wr t0 (mkPst d [jfresh]) -> WRun w h r cu su t b -> (forall x, In x (begun t) -> MadeOf G t0 (src (qi_num x)) (qi_req x)) -> Wr (t0 ++ map (put_as src) t) (mkPst d [b]).
Proof.
  intros P0. induction 1 as [|t b e b' R IH S]; intros M; [cbn; rewrite app_nil_r; exact P0|]. rewrite map_app, app_assoc. cbn [map]. unfold begun in *. rewrite snoc_flat in M.
  refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ (IH (fun x I => M x (in_or_app _ _ _ (or_introl I)))) _). unfold put_as. destruct (ev_begun e) as [|x xs] eqn:E.
  - exact (J_up _ _ _ _ _ _ _ d [] b e b' [] S E).
  - pose proof (begun_one _ _ _ E). subst xs. refine (J_send _ _ _ _ _ _ _ d [] b e b' [] x (src (qi_num x)) S E _). apply madeof_more, M, in_or_app. right. now left.
Qed.
Lemma put_as_up src t : up_ev 0 (map (put_as src) t) = t.
Proof. unfold up_ev. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold put_as. destruct (ev_begun e); reflexivity. Qed.
Theorem any_front t s c : Wr t s -> M_length_short (up_ev c t) \/ M_pieces_unmeant (up_ev c t) \/ M_length_long (up_ev c t) \/ M_two_in_one (up_ev c t) -> ~ Core (Wire (up_ev c t)).
Proof.
  intros R M. destruct (written_up _ _ _ _ _ _ _ _ _ _ _ c R) as (b & U & _).
  destruct M as [M|[M|[M|M]]]; [exact (length_short _ _ _ _ _ _ _ U M)|exact (pieces_unmeant _ _ _ _ _ _ _ U M)|exact (length_long _ _ _ _ _ _ _ U M)|exact (two_in_one _ _ _ _ _ _ _ U M)].
Qed.
End Up.

(** ** The intermediary *)
Local Abbreviation F2 := (h2_front lim top).
Definition said_ (m p : bytes) (fs : list field) (b : bytes) : f_rq F2 := HWhole ([(B ":method", m); (B ":scheme", B "http"); (B ":path", p); (B ":authority", B "a")] ++ fs) b [].
Definition copies : program F2 := mkProgram F2 (fun v q => exists m p fs b, v = said_ m p fs b /\ q = mkRequest m p (1, 1) (host :: fs) b []) (fun _ => False) (fun _ _ => False) (fun _ _ => False) (fun _ => False).
Section Behind.
Variable r : rule.
Local Abbreviation Wr2 := (Written F2 (f_step F2) as_is (kstd cx) r cx px hst0 copies).
Lemma acts_written : forall acts t tt w l es w', Wr2 t (mkPst (F := F2) (Hst tt w l) []) -> drive w acts = Some (es, w') -> (forall i, Follows (for_ i l) (said_events i (tt ++ es))) ->
  Wr2 (t ++ downs es) (mkPst (F := F2) (Hst (tt ++ es) w' l) []).
Proof.
  induction acts as [|a acts IH]; intros t tt w l es w' R D Fo; cbn [drive] in D; [injection D as <- <-; unfold downs; cbn [map]; rewrite !app_nil_r; exact R|].
  destruct (drive1 w a) as [[e w1]|] eqn:E; [|discriminate D]. destruct (drive w1 acts) as [[es1 w2]|] eqn:D1; [|discriminate D]. injection D as <- <-. unfold downs in *. cbn [map].
  change (t ++ @PDown F2 (HConn e) :: map (fun e => @PDown F2 (HConn e)) es1) with (t ++ [@PDown F2 (HConn e)] ++ map (fun e => @PDown F2 (HConn e)) es1).
  change (tt ++ e :: es1) with (tt ++ [e] ++ es1) in *. rewrite !app_assoc in *. refine (IH _ _ _ _ _ _ _ D1 Fo). refine (Jt_step _ _ _ _ _ _ _ _ _ _ _ R _). apply (J_down F2); [|reflexivity].
  constructor; [exact (drive1_step _ _ _ _ E)|]. intros i. destruct (said_events_more i (tt ++ [e]) es1) as (x & Er). specialize (Fo i). rewrite Er in Fo. exact (follows_less _ _ _ Fo).
Qed.
Lemma holds_more t vs d l : Wr2 t (mkPst d l) -> Forall (fun x => f_shows F2 d (fst x) (snd x)) vs -> Wr2 (t ++ map (fun x => @PHold F2 (fst x) (snd x)) vs) (mkPst d l).
Proof.
  revert t. induction vs as [|[i v] vs IH]; intros t R S; [cbn; rewrite app_nil_r; exact R|]. inversion S as [|? ? S1 S2]; subst. cbn [map fst snd]. change (?x :: ?y) with ([x] ++ y). rewrite app_assoc. apply IH; [|exact S2].
  exact (Jt_step _ _ _ _ _ _ _ _ _ _ _ R (QAPair.J_own _ _ _ _ _ _ _ _ (@PHold F2 i v) _ eq_refl (PS_hold F2 copies cx px t d l i v S1))).
Qed.
Lemma holds_downs es : holds (F := F2) (downs es) = [].
Proof. unfold holds, downs. induction es as [|e es IH]; [reflexivity|exact IH]. Qed.
Lemma holds_holds vs : holds (F := F2) (map (fun x => @PHold F2 (fst x) (snd x)) vs) = vs.
Proof. unfold holds. induction vs as [|[i v] vs IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
Section Parts.
Variable src : nat -> option nat.
Lemma ups_downs es : up_ev (F := F2) 0 (downs es) = []. Proof. unfold up_ev, downs. induction es as [|e es IH]; [reflexivity|exact IH]. Qed.
Lemma ups_holds (vs : list (nat * f_rq F2)) : up_ev 0 (map (fun x => @PHold F2 (fst x) (snd x)) vs) = []. Proof. unfold up_ev. induction vs as [|x vs IH]; [reflexivity|exact IH]. Qed.
Lemma down_downs es : down_ev (F := F2) (downs es) = map HConn es. Proof. unfold down_ev, downs. induction es as [|e es IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.
Lemma down_holds (vs : list (nat * f_rq F2)) : down_ev (map (fun x => @PHold F2 (fst x) (snd x)) vs) = []. Proof. unfold down_ev. induction vs as [|x vs IH]; [reflexivity|exact IH]. Qed.
Lemma down_put t : down_ev (map (put_as F2 src) t) = []. Proof. unfold down_ev. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold put_as. now destruct (ev_begun e). Qed.
Lemma holds_put t : holds (map (put_as F2 src) t) = []. Proof. unfold holds. induction t as [|e t IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold put_as. now destruct (ev_begun e). Qed.
Lemma holds_app (a b : list (pev F2)) : holds (a ++ b) = holds a ++ holds b. Proof. apply flat_map_app. Qed.
Lemma down_app (a b : list (pev F2)) : down_ev (a ++ b) = down_ev a ++ down_ev b. Proof. apply flat_map_app. Qed.
Lemma ups_app (a b : list (pev F2)) : up_ev 0 (a ++ b) = up_ev 0 a ++ up_ev 0 b. Proof. apply flat_map_app. Qed.
End Parts.
(** From the frames of the client to the events upstream. *)
Theorem from_frames acts vs src t b : goes acts = true -> (forall i, said_events i (told acts) = []) -> Forall (fun x => f_shows F2 (Hst (told acts) (ends_in acts) []) (fst x) (snd x)) vs ->
  WRun as_is (kstd cx) r cx px t b -> (forall x, In x (begun t) -> exists j i v, src (qi_num x) = Some j /\ nth_error vs j = Some (i, v) /\ g_send copies v (qi_req x)) ->
  exists t' s, Wr2 t' s /\ down_ev (F := F2) t' = map HConn (told acts) /\ holds t' = vs /\ up_ev 0 t' = t.
Proof.
  intros Go No Sh U M. assert (D : drive wst0 acts = Some (told acts, ends_in acts)) by (unfold told, ends_in, goes in *; destruct (drive wst0 acts) as [[? ?]|]; [reflexivity|discriminate Go]).
  pose proof (Jt_here F2 (f_step F2) (WStep as_is (kstd cx) r cx px) copies cx px hst0) as R0. apply (acts_written _ _ _ _ _ _ _ R0) in D; [|intros i; cbn [app]; rewrite No; exists [], []; split; [reflexivity|constructor]]. cbn [app] in D.
  pose proof (holds_more _ _ _ _ D Sh) as D2. set (hs := map (fun x => @PHold F2 (fst x) (snd x)) vs) in D2.
  pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ D2 (QAPair.J_own _ _ _ _ _ _ _ _ (@POpen F2) _ eq_refl (PS_open F2 copies cx px _ _ []))) as D3. cbn [app] in D3.
  assert (Ho : holds ((downs (told acts) ++ hs) ++ [@POpen F2]) = vs) by (rewrite !holds_app, holds_downs; unfold hs; rewrite holds_holds; apply app_nil_r).
  exists (((downs (told acts) ++ hs) ++ [@POpen F2]) ++ map (put_as F2 src) t), (mkPst (F := F2) (Hst (told acts) (ends_in acts) []) [b]). split; [refine (put_behind F2 _ _ _ _ _ _ _ _ _ _ src _ _ D3 U _)|].
  - intros x I. destruct (M x I) as (j & i & v & E & N & S). rewrite E. exists i, v. split; [rewrite Ho; exact N|exact S].
  - rewrite holds_app, Ho, holds_put, app_nil_r, !down_app, down_downs, down_put, !ups_app, ups_downs, put_as_up. unfold hs. rewrite down_holds, ups_holds. cbn. rewrite !app_nil_r. auto.
Qed.
End Behind.

(** ** The four *)
(** Literals of HPACK: the name by its place in the static table. *)
Definition lit_ (n : nat) (x : bytes) : bytes := o (64 + n) :: o (len x) :: x.
Definition ask_on (i first : nat) (m : bytes) (p : bytes) (more : bytes) (b : bytes) : list act := pass_ Client first (HFXH2Ex.head_ i 4 (m ++ [o 134] ++ lit_ 4 p ++ lit_ 1 (B "a") ++ more)) ++ pass_ Client 0 (data_ i 1 b).
Definition v19 := said_ (B "POST") (B "/a") [(B "content-length", B "0")] gb.
Definition v20 := said_ (B "POST") (B "/a") [(B "transfer-encoding", B "chunked")] (ended ++ gb).
Definition v22 := said_ (B "POST") (B "/a") [(B "content-length", B "30")] (B "abc").
Definition vb := said_ (B "GET") (B "/b") [] [].
Definition v23 := said_ (B "GET") (req_target q9) [] [].
Definition f19 := ask_on 1 magic_len [o 131] (B "/a") (lit_ 28 (B "0")) gb.
Definition f20 := ask_on 1 magic_len [o 131] (B "/a") (lit_ 57 (B "chunked")) (ended ++ gb).
Definition f22 := ask_on 1 magic_len [o 131] (B "/a") (lit_ 28 (B "30")) (B "abc") ++ ask_on 3 0 [o 130] (B "/b") [] [].
Definition f23 := ask_on 1 magic_len [o 130] (req_target q9) [] [].
Ltac shown := eexists _, _; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; apply whole_last; vm_compute; reflexivity.
Lemma says_none es : Follows [] es -> es = [].
Proof. intros (rest & rs & E & F). inversion F; subst. now apply app_eq_nil in E. Qed.
Ltac silent := intros i; apply says_none, (nothing_said i); vm_compute; reflexivity.
Ltac made m p fs b := exists m, p, fs, b; split; reflexivity.
Definition one_ (_ : nat) : option nat := Some 0.
Theorem wrong_length : exists t s, Written F2 (f_step F2) as_is (kstd cx) length_first cx px hst0 copies t s /\ down_ev (F := F2) t = map HConn (told f19) /\ holds t = [(1, v19)] /\ up_ev 0 t = short_ /\ M_length_short (up_ev 0 t) /\ ~ Core (Wire (up_ev 0 t)).
Proof.
  destruct short_run as (b & U). destruct (from_frames length_first f19 [(1, v19)] one_ short_ b) as (t & s & R & D & H & E); [vm_compute; reflexivity|silent|constructor; [shown|constructor]|exact U|intros x [<-|[]]; exists 0, 1, v19; split; [reflexivity|]; split; [reflexivity|]; made (B "POST") (B "/a") [(B "content-length", B "0")] gb|].
  exists t, s. rewrite E. exact (conj R (conj D (conj H (conj eq_refl (conj short_is (length_short _ _ _ _ _ _ _ U short_is)))))).
Qed.
Theorem wrong_coding : exists t s, Written F2 (f_step F2) as_is (kstd cx) chunk_first cx px hst0 copies t s /\ down_ev (F := F2) t = map HConn (told f20) /\ holds t = [(1, v20)] /\ up_ev 0 t = unmeant_ /\ M_pieces_unmeant (up_ev 0 t) /\ ~ Core (Wire (up_ev 0 t)).
Proof.
  destruct unmeant_run as (b & U). destruct (from_frames chunk_first f20 [(1, v20)] one_ unmeant_ b) as (t & s & R & D & H & E); [vm_compute; reflexivity|silent|constructor; [shown|constructor]|exact U|intros x [<-|[]]; exists 0, 1, v20; split; [reflexivity|]; split; [reflexivity|]; made (B "POST") (B "/a") [(B "transfer-encoding", B "chunked")] (ended ++ gb)|].
  exists t, s. rewrite E. exact (conj R (conj D (conj H (conj eq_refl (conj unmeant_is (pieces_unmeant _ _ _ _ _ _ _ U unmeant_is)))))).
Qed.
Theorem too_long : exists t s, Written F2 (f_step F2) as_is (kstd cx) length_first cx px hst0 copies t s /\ down_ev (F := F2) t = map HConn (told f22) /\ holds t = [(1, v22); (3, vb)] /\ up_ev 0 t = long_ /\ M_length_long (up_ev 0 t) /\ ~ Core (Wire (up_ev 0 t)).
Proof.
  destruct long_run as (b & U). destruct (from_frames length_first f22 [(1, v22); (3, vb)] (fun i => Some i) long_ b) as (t & s & R & D & H & E); [vm_compute; reflexivity|silent|constructor; [shown|constructor; [shown|constructor]]|exact U| |].
  - intros x [<-|[<-|[]]]; [exists 0, 1, v22|exists 1, 3, vb]; (split; [reflexivity|]); (split; [reflexivity|]); [made (B "POST") (B "/a") [(B "content-length", B "30")] (B "abc")|made (B "GET") (B "/b") (@nil field) (@nil byte)].
  - exists t, s. rewrite E. exact (conj R (conj D (conj H (conj eq_refl (conj long_is (length_long _ _ _ _ _ _ _ U long_is)))))).
Qed.
Theorem line_in_path : exists t s, Written F2 (f_step F2) as_is (kstd cx) (std px) cx px hst0 copies t s /\ down_ev (F := F2) t = map HConn (told f23) /\ holds t = [(1, v23)] /\ up_ev 0 t = two_one /\ M_two_in_one (up_ev 0 t) /\ ~ Core (Wire (up_ev 0 t)).
Proof.
  destruct two_up as (b & U). destruct (from_frames (std px) f23 [(1, v23)] one_ two_one b) as (t & s & R & D & H & E); [vm_compute; reflexivity|silent|constructor; [shown|constructor]|exact U|intros x [<-|[]]; exists 0, 1, v23; split; [reflexivity|]; split; [reflexivity|]; made (B "GET") (req_target q9) (@nil field) (@nil byte)|].
  exists t, s. rewrite E. exact (conj R (conj D (conj H (conj eq_refl (conj two_is (two_in_one _ _ _ _ _ _ _ U two_is)))))).
Qed.

(** ** Of the nine, too: [k_line] alone *)
Theorem only_line_any : Only_line cl_te_ /\ Only_line te_cl_ /\ Only_line te_te_ /\ Only_line header_ /\ Only_line two_one /\ Only_line short_ /\ Only_line unmeant_ /\ Only_line long_ /\ Only_line early_.
Proof.
  refine (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (conj (only_ _ _ _) (only_ _ _ _))))))))); try (vm_compute; reflexivity).
  - destruct cl_te_run as (b & R). exact (cl_te _ _ _ _ _ _ _ R cl_te_is).
  - destruct te_cl_run as (b & R). exact (te_cl _ _ _ _ _ _ _ R te_cl_is).
  - destruct te_te_run as (b & R). exact (te_te _ _ _ _ _ _ _ R te_te_is).
  - destruct header_run as (b & R). exact (header _ _ _ _ _ _ _ R header_is).
  - destruct two_run as (b & R). exact (two_in_one _ _ _ _ _ _ _ R two_is).
  - destruct short_run as (b & R). exact (length_short _ _ _ _ _ _ _ R short_is).
  - destruct unmeant_run as (b & R). exact (pieces_unmeant _ _ _ _ _ _ _ R unmeant_is).
  - destruct long_run as (b & R). exact (length_long _ _ _ _ _ _ _ R long_is).
  - destruct early_run as (b & R). exact (early _ _ _ _ _ _ _ R early_is).
Qed.
