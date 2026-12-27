(** * IV671 to IV680: HAProxy with its pointers

    [HapRelay.yst] names a stream by a number that is never used twice, and
    the number of a request goes with it.  No C variable holds such a number.
    Here is the same part of HAProxy 3.5.0 with what the program has: objects
    at addresses, pointers to them, and the two connections.

    [strm_obj] is [struct stream] with its two channels: the request of the
    channel [s->req], and the response of [s->res] with its reason text.
    [pst] has
    - [p_heap]: what is at an address, or nothing;
    - [p_wait]: the stream whose request waits for a server connection;
    - [p_fcur]: from the client connection, [h1c->h1s->sd->sc->app];
    - [p_bcur]: from the server connection, the same way;
    - [p_back], [p_res], [p_in], [p_pos]: the server connection;
    - [p_keep], [p_fsent], [p_fend]: the front end's [h1s->flags], and
      whether it has written its response, or closed;
    - [p_got]: how far the client connection is parsed, in requests;
    - [p_out]: the octets written to the client.
    No stream and no channel holds a request's number, and no response says
    where it is from.  Two things here do look back: [PRead] takes request
    number [p_got] from the record of the client connection ([Taken_in],
    [ends]), and the server connection [p_back] is [HapBack.bst] as it was,
    with [b_log], the messages it was given, and [b_sent].

    [PFree] frees a stream when no pointer refers to it ([f_free]), and
    [PRead] may take any address that is free, the last one again too.

    Results:
    - [simulated]: each run here is one of [HapClose.hrun], for some numbers
      of streams ([Rel]).  So the records of the past there decide nothing:
      they can be added to any run, and what was proved with them holds of
      this program state;
    - [ptr_bound] (IV678): the [k]-th request on the server connection is
      a request of the client, each by its number, in order;
    - [ptr_relayed] (IV679): what was relayed is a response that was read
      while its stream was attached, for that stream;
    - [apart] and [stale] (IV677): a stream that waits for a server is not
      the one that a server connection points to.  With the rule [f_free]
      off it can be, by the use of an address again: the response to the
      first request would then go to the second.

    Trusted, still: that the C code makes these steps on these pointers
    (IV-O408, IV-O409).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Grammar Spec HSExec.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From IVLife Require Import HapOrigin HapFwdRec HapSafe HapRelay HapRespOut CloseRules HapClose.
From FvHttp Require HapResp.
From HapFV Require Import HapDemuxSem HapFinal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record strm_obj := Strm_obj { so_req : option htx; so_ch : option (resp * bytes) }.
Record pst := P {
  p_heap : nat -> option strm_obj;
  p_wait : option nat; p_fcur : option nat; p_bcur : option nat;
  p_fsent : bool; p_fend : bool; p_keep : bool;
  p_back : bst; p_res : bool; p_in : bytes; p_pos : nat;
  p_got : nat; p_out : bytes }.
Definition p0 : pst := P (fun _ => None) None None None false false false b0 false [] 0 0 [].

Section RUN.
Variables (f_free : bool) (K : Type) (e : exec K).
Inductive Taken_in (n : nat) : option htx -> Prop :=
| TFwd h : Decided K e n h -> Taken_in n (Some h)
| TNot w c : nth_error (ends K e) n = Some w -> rec_of K w = Some c -> (forall h, D c <> DFwd h) -> Taken_in n None.

Inductive pstep : pst -> pst -> Prop :=
(* the client connection: a request, and a new stream for it *)
| PRead hp bc bk rs i pos kp fs g z a rq kp' : hp a = None -> Taken_in g rq ->
    pstep (P hp None None bc fs false kp bk rs i pos g z)
      (P (upd hp a (Some (Strm_obj rq None))) (match rq with Some _ => Some a | None => None end) (Some a) bc false false kp' bk rs i pos (S g) z)
(* a server connection for the stream that waits *)
| PTake hp fc bc fs fe kp bk rs i g z a h ch p b' : hp a = Some (Strm_obj (Some h) ch) -> bstep bk (EAttach p h) b' ->
    pstep (P hp (Some a) fc bc fs fe kp bk rs i (length i) g z) (P hp None fc (Some a) fs fe kp b' false i (length i) g z)
| PAway hp fc bc fs fe kp bk rs i pos g z a : pstep (P hp (Some a) fc bc fs fe kp bk rs i pos g z) (P hp None fc bc fs fe kp bk rs i pos g z)
| PBack hp wt fc bc fs fe kp bk rs i pos g z v b' : bstep bk v b' -> ~ attaches v ->
    match v with EDetach r => (rs_done r = true -> rs = true) /\ (rs_kal r = true -> length i = pos) | _ => True end ->
    pstep (P hp wt fc bc fs fe kp bk rs i pos g z) (P hp wt fc (match v with EDetach _ => None | _ => bc end) fs fe kp b' rs i pos g z)
| PRecv hp wt fc bc fs fe kp bk rs i pos g z x : pstep (P hp wt fc bc fs fe kp bk rs i pos g z) (P hp wt fc bc fs fe kp bk rs (i ++ x) pos g z)
(* a response goes into the channel of the stream that the connection points to *)
| PResp hp wt fc fs fe kp bk i pos g z a o st q11 t rest r v why x : hp a = Some o -> b_cur bk = Some st -> s_put st <> [] ->
    skipn pos i = t ++ rest -> t <> [] -> Reads1 q11 (meth_of (s_h st)) t rest r -> HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x ->
    pstep (P hp wt fc (Some a) fs fe kp bk false i pos g z) (P (upd hp a (Some (Strm_obj (so_req o) (Some (r, why))))) wt fc (Some a) fs fe kp bk true i (pos + length t) g z)
(* the client connection writes what is in the channel of its stream *)
| PPut hp wt bc fe kp bk rs i pos g z a rq r why : hp a = Some (Strm_obj rq (Some (r, why))) -> Out_ok r ->
    pstep (P hp wt (Some a) bc false fe kp bk rs i pos g z) (P (upd hp a (Some (Strm_obj rq None))) wt (Some a) bc true fe kp bk rs i pos g (z ++ hap_text kp why r))
| POwn hp wt bc fe kp bk rs i pos g z a rq t : hp a = Some (Strm_obj rq None) -> t <> [] ->
    pstep (P hp wt (Some a) bc false fe kp bk rs i pos g z) (P hp wt (Some a) bc true fe kp bk rs i pos g (z ++ t))
(* h1s_destroy, with the mode as it is *)
| PNext hp wt bc fe bk rs i pos g z a : pstep (P hp wt (Some a) bc true fe true bk rs i pos g z) (P hp wt None bc true fe true bk rs i pos g z)
| PEnd hp wt fc bc fs fe kp bk rs i pos g z : pstep (P hp wt fc bc fs fe kp bk rs i pos g z) (P hp wt None bc fs true kp bk rs i pos g z)
| PDown hp wt fc bc fs fe kp bk rs i pos g z : pstep (P hp wt fc bc fs fe kp bk rs i pos g z) (P hp wt fc bc fs fe false bk rs i pos g z)
(* stream_free *)
| PFree hp wt fc bc fs fe kp bk rs i pos g z a : (f_free = true -> wt <> Some a /\ fc <> Some a /\ bc <> Some a) ->
    pstep (P hp wt fc bc fs fe kp bk rs i pos g z) (P (upd hp a None) wt fc bc fs fe kp bk rs i pos g z).
Inductive prun : pst -> Prop :=
| PR0 : prun p0
| PRS p p' : prun p -> pstep p p' -> prun p'.
(** What a step writes to the client, by the program's own state: the place,
    and whether the stream's channel had a response.  [plog]: with these, in
    order.  It adds nothing to a run ([log_any]). *)
Definition answers (p : pst) : bool := match p_fcur p with Some a => match p_heap p a with Some o => match so_ch o with Some _ => true | None => false end | None => false end | None => false end.
Definition wrote (p p' : pst) : list ((nat * nat) * bool) := if length (p_out p') =? length (p_out p) then [] else [((length (p_out p), length (p_out p')), answers p)].
Inductive plog : pst -> list ((nat * nat) * bool) -> Prop :=
| PL0 : plog p0 []
| PLS p p' l : plog p l -> pstep p p' -> plog p' (l ++ wrote p p').
Theorem log_any p : prun p <-> exists l, plog p l.
Proof.
  split; [induction 1 as [|p p' _ (l & IH) S]; eexists; [exact PL0|exact (PLS _ _ _ IH S)]|]. intros (l & R). induction R as [|p p' l _ IH S]; [exact PR0|exact (PRS _ _ IH S)].
Qed.
End RUN.

(** ** The numbers can be put to any run *)
Section REL.
Variables (K : Type) (e : exec K).
Definition here (hp : nat -> option strm_obj) (o : option nat) : Prop := forall a, o = Some a -> hp a <> None.
Definition in_chan (y : yst) (c : option (resp * bytes)) (s : option (nat * resp)) : Prop :=
  match c, s with None, None => True | Some (r, why), Some (m, r') => r' = r /\ Said y m why | _, _ => False end.
(** [nm]: the number of the stream that is at an address now. *)
Record Rel (p : pst) (y : yst) (k : bool) (nm : nat -> nat) : Prop := mkRel {
  re_own : y_own y = seq 0 (length (y_own y));
  re_new : forall a, p_heap p a <> None -> nm a < length (y_own y);
  re_one : forall a b, p_heap p a <> None -> p_heap p b <> None -> nm a = nm b -> a = b;
  re_ch : forall a o, p_heap p a = Some o -> in_chan y (so_ch o) (y_ch y (nm a));
  re_no : forall s, length (y_own y) <= s -> y_ch y s = None;
  re_wait : match p_wait p with None => x_str (y_x y) = None | Some a => y_strm y = Some (nm a) /\ exists n h ch, x_str (y_x y) = Some (n, h) /\ p_heap p a = Some (Strm_obj (Some h) ch) end;
  re_front : y_fcur y = option_map nm (p_fcur p) /\ here (p_heap p) (p_fcur p);
  re_back : y_bcur y = option_map nm (p_bcur p) /\ here (p_heap p) (p_bcur p);
  re_same : y_fsent y = p_fsent p /\ y_fend y = p_fend p /\ k = p_keep p /\ x_back (y_x y) = p_back p /\ y_res y = p_res p /\ y_in y = p_in p /\ y_pos y = p_pos p /\ x_got (y_x y) = p_got p }.


Lemma upd_at {T : Type} (f : nat -> T) a x : upd f a x a = x. Proof. unfold upd. now rewrite Nat.eqb_refl. Qed.
Lemma upd_off {T : Type} (f : nat -> T) a x b : b <> a -> upd f a x b = f b. Proof. intros N. unfold upd. destruct (Nat.eqb_spec b a); [contradiction|reflexivity]. Qed.
Lemma text_some ka why r : hap_text ka why r <> [].
Proof. discriminate. Qed.
Lemma chan_more y y' c s : (forall m w, Said y m w -> Said y' m w) -> in_chan y c s -> in_chan y' c s.
Proof. intros M. unfold in_chan. destruct c as [(r & why)|], s as [(m & r')|]; try tauto. intros (E & S). auto. Qed.
Lemma len_app1 {T : Type} (l : list T) x : length (l ++ [x]) = S (length l). Proof. rewrite length_app. cbn. lia. Qed.

Local Ltac flat := cbn [p_heap p_wait p_fcur p_bcur p_fsent p_fend p_keep p_back p_res p_in p_pos p_got p_out y_x y_strm y_fcur y_fsent y_fend y_bcur y_res y_in y_pos y_ch y_out y_own y_att y_rd y_wr x_got x_str x_who x_gone x_back option_map] in *.

Lemma put_live (hp : nat -> option strm_obj) a o b : hp b <> None -> upd hp a (Some o) b <> None.
Proof. destruct (Nat.eq_dec b a) as [->|Q]; [rewrite upd_at; discriminate|rewrite upd_off by exact Q; auto]. Qed.
Lemma put_at (hp : nat -> option strm_obj) a o o' : hp a = Some o -> forall b, upd hp a (Some o') b <> None -> hp b <> None.
Proof. intros E b. destruct (Nat.eq_dec b a) as [->|Q]; [congruence|rewrite upd_off by exact Q; auto]. Qed.
(** A step that writes nothing to the client. *)
Lemma hrs_nil s z k a s' k' : hrun as_read K e s z k a -> ystep code K e s s' -> y_out s' = y_out s -> y_wr s' = y_wr s ->
  (y_fcur s <> None -> y_fcur s' = None -> y_fend s' = false -> k = true) -> (k' = true -> k = true \/ (y_fcur s = None /\ y_fcur s' <> None)) -> hrun as_read K e s' (z ++ []) k' a.
Proof.
  intros R S O W U D. pose proof (HRS as_read K e s z k a s' [] k' R S ltac:(rewrite O; cbn; lia)) as X. rewrite W, Nat.eqb_refl in X. apply X; auto. intros w m r Q. exfalso. apply (f_equal (@length wr)) in Q. rewrite len_app1 in Q. lia.
Qed.
Local Ltac go R S k := refine (hrs_nil _ _ _ _ _ k R S _ _ _ _); flat; auto; try congruence.
Local Ltac fin := split; flat; auto; repeat split; auto; try discriminate; try (intros ? [= <-]; congruence).

Definition wr_is (w : wr) : (nat * nat) * bool := (wr_at w, match wr_from w with Some _ => true | None => false end).
(** What a step keeps of the numbers: a stream has one as long as it is there,
    and the records only grow. *)
Record Keeps (p p' : pst) (y : yst) (a : list bool) (nm : nat -> nat) (y' : yst) (a' : list bool) (nm' : nat -> nat) : Prop := mkKeeps {
  ks_name : forall b, p_heap p b <> None -> nm' b = nm b;
  ks_att : exists l, y_att y' = y_att y ++ l;
  ks_rd : map rd_at (y_rd y') = map rd_at (y_rd y) ++ (if p_pos p' =? p_pos p then [] else [(p_pos p, p_pos p')]);
  ks_mode : exists x, a' = a ++ x }.
Local Ltac keep := split; flat; repeat match goal with v := _ : yst |- _ => subst v end; flat; [first [reflexivity|intros b Hb; apply upd_off; congruence]|first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]|
  first [rewrite Nat.eqb_refl, app_nil_r; reflexivity|rewrite map_app; match goal with |- context [?q + length ?x =? ?q] => replace (q + length x =? q) with false by (symmetry; apply Nat.eqb_neq; destruct x; [congruence|cbn; lia]) end; reflexivity]|
  try match goal with |- context [if ?b then _ else _] => destruct b end; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]].
Theorem sim_step p p' l y k a nm : hrun as_read K e y (p_out p) k a /\ map wr_is (y_wr y) = l -> Rel p y k nm -> pstep true K e p p' ->
  exists y' k' a' nm', ((hrun as_read K e y' (p_out p') k' a' /\ map wr_is (y_wr y') = l ++ wrote p p') /\ Rel p' y' k' nm') /\ Keeps p p' y a nm y' a' nm'.
Proof.
  intros (R & Lg) [Ow Nw On Ch No Wt (F1 & F2) (B1 & B2) (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8)] S.
  destruct y as [x sm fc0 fs0 fe0 bc0 rs0 i0 pos0 cn out ow att rds wrs]. destruct S; unfold wrote; flat; subst; rewrite ?Nat.eqb_refl, ?app_nil_r.
  - (* read *)
    set (N := length ow) in *.
    assert (Sx : exists x', xstep K e x x' /\ x_got x' = S (x_got x) /\ x_back x' = x_back x /\ match rq with Some h => exists n, x_str x' = Some (n, h) | None => x_str x' = None end).
    { destruct H0 as [h D|w c En Er Nf]; eexists; (split; [first [exact (XRead K e x h Wt D)|exact (XNot K e x w c Wt En Er Nf)]|]); cbn; eauto. }
    destruct Sx as (x' & Sx & G & Bk & St).
    eexists _, kp', _, (upd nm a0 N). split; [split|].
    + split; [rewrite <- (app_nil_r z); refine (HRS _ _ _ _ _ _ _ _ [] kp' R (YRead _ _ _ (Yst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) x' N Sx G eq_refl eq_refl _) _ _ _ _); flat; [rewrite Ow; intros X; apply in_seq in X; lia|cbn; lia|intros w m r X; exfalso; apply (f_equal (@length wr)) in X; rewrite len_app1 in X; lia|congruence|intros _ _; right; split; [reflexivity|discriminate]]|reflexivity].
    + assert (Nx : forall b, upd hp a0 (Some (Strm_obj rq None)) b <> None -> b = a0 \/ (b <> a0 /\ hp b <> None)) by (intros b; destruct (Nat.eq_dec b a0) as [->|Q]; [auto|rewrite upd_off by exact Q; auto]).
      split; flat; rewrite ?len_app1; fold N.
      * rewrite seq_S, Ow at 1. reflexivity.
      * intros b Hb. destruct (Nx b Hb) as [->|(Q & Hb')]; [rewrite upd_at; lia|rewrite upd_off by exact Q; specialize (Nw b Hb'); lia].
      * intros b c Hb Hc. destruct (Nx b Hb) as [->|(Q & Hb')], (Nx c Hc) as [->|(Q' & Hc')]; rewrite ?upd_at, ?upd_off by assumption; auto; [specialize (Nw c Hc')|specialize (Nw b Hb')]; lia.
      * intros b o Eb. destruct (Nat.eq_dec b a0) as [->|Q]; [rewrite upd_at in Eb; rewrite upd_at; injection Eb as <-; cbn [so_ch]; rewrite (No N (le_n _)); exact I|]. rewrite upd_off in Eb by exact Q. rewrite upd_off by exact Q. eapply chan_more; [|exact (Ch b o Eb)]. auto.
      * intros s L. apply No. lia.
      * destruct rq as [h|]; [|exact St]. rewrite !upd_at. split; [reflexivity|]. destruct St as (n & St). exists n, h, None. auto.
      * rewrite upd_at. split; [reflexivity|]. intros b [= <-]. rewrite upd_at. discriminate.
      * split; [|intros b Eb; destruct (Nx a0) as [_|(X & _)]; [rewrite upd_at; discriminate| |congruence]; specialize (B2 b Eb); destruct (Nat.eq_dec b a0) as [->|Q]; [congruence|rewrite upd_off by exact Q; exact B2]].
        destruct bc as [b|]; [|reflexivity]. cbn [option_map]. rewrite upd_off; [reflexivity|]. intros ->. exact (B2 a0 eq_refl H).
      * repeat split; auto.
    + keep.
  - (* take *) destruct Wt as (-> & n & h0 & ch0 & Es & Eh). rewrite Eh in H. injection H as -> ->.
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R (YTake code K e (Yst x (Some (nm a0)) (option_map nm fc) fs fe (option_map nm bc) rs i (length i) cn out ow att rds wrs) n h p b' (nm a0) Es H0 eq_refl (fun _ => eq_refl)) kp)|reflexivity].
    + fin.
    + keep.
  - (* away *) destruct Wt as (-> & n & h0 & ch0 & Es & Eh).
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R (YAway code K e (Yst x (Some (nm a0)) (option_map nm fc) fs fe (option_map nm bc) rs i pos cn out ow att rds wrs) n h0 Es) kp)|reflexivity].
    + fin.
    + keep.
  - (* the server connection *)
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); refine (hrs_nil _ _ _ _ _ kp R (YBack code K e (Yst x sm (option_map nm fc) fs fe (option_map nm bc) rs i pos cn out ow att rds wrs) v b' H H0 _) _ _ _ _); flat; auto; (destruct v; cbn; auto; destruct H1; auto)|reflexivity].
    + destruct v; fin.
    + keep.
  - (* octets from the server *)
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R (YRecv code K e (Yst x sm (option_map nm fc) fs fe (option_map nm bc) rs i pos cn out ow att rds wrs) x0) kp)|reflexivity].
    + split; flat; auto; [|repeat split; auto]. intros b o Eb. eapply chan_more; [|exact (Ch b o Eb)]. intros m w. exact (said_grows _ _ _ _ _ _ _ (YRecv code K e (Yst x sm (option_map nm fc) fs fe (option_map nm bc) rs i pos cn out ow att rds wrs) x0)).
    + keep.
  - (* a response into a channel *)
    set (y1 := Yst x sm (option_map nm fc) fs fe (Some (nm a0)) false i pos cn out ow att rds wrs) in *.
    assert (Sy : ystep code K e y1 (Yst x sm (option_map nm fc) fs fe (Some (nm a0)) true i (pos + length t) (upd cn (nm a0) (Some (length rds, r))) out ow att (rds ++ [Rd (nm a0) (pos, pos + length t) r]) wrs)) by exact (YResp code K e y1 (nm a0) st q11 t rest r eq_refl H0 H1 eq_refl H2 H3 H4).
    assert (Hp : hp a0 <> None) by congruence. pose proof (put_at hp a0 _ (Strm_obj (so_req o) (Some (r, why))) H) as Pa.
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R Sy kp)|reflexivity].
    + split; flat; auto.
      * intros b o' Eb. destruct (Nat.eq_dec b a0) as [->|Q].
        -- rewrite upd_at in Eb. rewrite upd_at. injection Eb as <-. cbn [so_ch]. split; [reflexivity|]. eexists _, v, _, x0. split; [cbn [y_rd]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn [rd_at fst y_in]. rewrite H2. exact H5.
        -- rewrite upd_off in Eb by exact Q. rewrite upd_off by (intros X; apply Q, On; congruence). eapply chan_more; [|exact (Ch b o' Eb)]. intros m w. exact (said_grows _ _ _ _ _ _ _ Sy).
      * intros s L. rewrite upd_off; [auto|]. specialize (Nw a0 Hp). lia.
      * destruct wt as [b|]; [|exact Wt]. destruct Wt as (W1 & n & h & ch & W2 & W3). split; [exact W1|]. destruct (Nat.eq_dec b a0) as [->|Q]; [|rewrite upd_off by exact Q; eauto 6]. rewrite upd_at. rewrite W3 in H. injection H as <-. cbn [so_req]. eauto 6.
      * split; [reflexivity|]. intros b Eb. exact (put_live _ _ _ _ (F2 b Eb)).
      * split; [reflexivity|]. intros b Eb. exact (put_live _ _ _ _ (B2 b Eb)).
      * repeat split; auto.
    + keep.
  - (* a response to the client *)
    set (y1 := Yst x sm (Some (nm a0)) false fe (option_map nm bc) rs i pos cn out ow att rds wrs) in *.
    pose proof (Ch a0 _ H) as Ca. cbn [so_ch] in Ca. destruct (cn (nm a0)) as [(m & r')|] eqn:Ec; [|destruct Ca]. destruct Ca as (-> & Sd).
    assert (Lt : 0 < length (hap_text kp why r)) by (pose proof (text_some kp why r); destruct (hap_text kp why r); [congruence|cbn; lia]).
    pose proof (YPut code K e y1 (nm a0) m r _ eq_refl eq_refl Ec Lt) as Sy. unfold y1 in Sy. flat. fold y1 in Sy.
    assert (Hp : hp a0 <> None) by congruence. pose proof (put_at hp a0 _ (Strm_obj rq None) H) as Pa.
    eexists _, _, _, nm. split; [split|].
    + rewrite ?length_app. split.
      * refine (HRS _ _ _ _ _ _ _ _ _ kp R Sy _ _ _ _); subst y1; flat; [lia| |discriminate|auto]. intros w m' r'' X F. apply app_inv_head in X. injection X as <-. injection F as <- <-. split; [exact H0|]. exists kp, why. auto.
      * cbn [y_wr]; replace (length z + _ =? length z) with false by (symmetry; apply Nat.eqb_neq; lia); rewrite map_app, (z_len _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ R)); cbn [map]; f_equal; unfold wr_is, answers; cbn [wr_at wr_from p_fcur p_heap y_out]; rewrite H; reflexivity.
    + split; flat; auto.
      * intros b o' Eb. destruct (Nat.eq_dec b a0) as [->|Q].
        -- rewrite upd_at in Eb. rewrite upd_at. injection Eb as <-. exact I.
        -- rewrite upd_off in Eb by exact Q. rewrite upd_off by (intros X; apply Q, On; congruence). eapply chan_more; [|exact (Ch b o' Eb)]. intros m0 w. exact (said_grows _ _ _ _ _ _ _ Sy).
      * intros s L. rewrite upd_off; [auto|]. specialize (Nw a0 Hp). lia.
      * destruct wt as [b|]; [|exact Wt]. destruct Wt as (W1 & n & h & ch & W2 & W3). split; [exact W1|]. destruct (Nat.eq_dec b a0) as [->|Q]; [|rewrite upd_off by exact Q; eauto 6]. rewrite upd_at. rewrite W3 in H. injection H as <- _. eauto 6.
      * split; [reflexivity|]. intros b Eb. exact (put_live _ _ _ _ (F2 b Eb)).
      * split; [reflexivity|]. intros b Eb. exact (put_live _ _ _ _ (B2 b Eb)).
      * repeat split; auto.
    + keep.
  - (* its own *)
    set (y1 := Yst x sm (Some (nm a0)) false fe (option_map nm bc) rs i pos cn out ow att rds wrs) in *.
    pose proof (Ch a0 _ H) as Ca. cbn [so_ch] in Ca. destruct (cn (nm a0)) as [(m & r')|] eqn:Ec; [destruct Ca|].
    assert (Lt : 0 < length t) by (destruct t; [congruence|cbn; lia]).
    pose proof (YOwn code K e y1 (nm a0) _ eq_refl eq_refl Ec Lt) as Sy. unfold y1 in Sy. flat. fold y1 in Sy.
    eexists _, _, _, nm. split; [split|].
    + rewrite ?length_app. split.
      * refine (HRS _ _ _ _ _ _ _ _ _ kp R Sy _ _ _ _); subst y1; flat; [lia| |discriminate|auto]. intros w m' r'' X F. apply app_inv_head in X. injection X as <-. discriminate F.
      * cbn [y_wr]; replace (length z + _ =? length z) with false by (symmetry; apply Nat.eqb_neq; lia); rewrite map_app, (z_len _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ R)); cbn [map]; f_equal; unfold wr_is, answers; cbn [wr_at wr_from p_fcur p_heap y_out]; rewrite H; reflexivity.
    + fin.
    + keep.
  - (* the next request *)
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R (YNext code K e (Yst x sm (Some (nm a0)) true fe (option_map nm bc) rs i pos cn out ow att rds wrs) (nm a0) eq_refl (fun _ => eq_refl)) true)|reflexivity].
    + fin.
    + keep.
  - (* the client connection ends *)
    eexists _, _, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R (YEnd code K e (Yst x sm (option_map nm fc) fs fe (option_map nm bc) rs i pos cn out ow att rds wrs)) kp)|reflexivity].
    + fin.
    + keep.
  - (* the mode *)
    eexists _, false, _, nm. split; [split|].
    + split; [rewrite <- (app_nil_r z); (go R (YRecv code K e (Yst x sm (option_map nm fc) fs fe (option_map nm bc) rs i pos cn out ow att rds wrs) []) false)|reflexivity].
    + flat. rewrite app_nil_r. fin.
    + keep.
  - (* a stream is freed *) destruct (H eq_refl) as (N1 & N2 & N3).
    assert (Lv : forall b, upd hp a0 None b <> None -> hp b <> None) by (intros b; destruct (Nat.eq_dec b a0) as [->|Q]; [rewrite upd_at; congruence|rewrite upd_off by exact Q; auto]).
    eexists _, _, _, nm. split; [split; [split; [exact R|reflexivity]|]|].
    + split; flat; auto.
      * intros b o Eb. destruct (Nat.eq_dec b a0) as [->|Q]; [rewrite upd_at in Eb; discriminate Eb|]. rewrite upd_off in Eb by exact Q. exact (Ch b o Eb).
      * destruct wt as [b|]; [|exact Wt]. rewrite upd_off by congruence. exact Wt.
      * split; [reflexivity|]. intros b Eb. rewrite upd_off by congruence. exact (F2 b Eb).
      * split; [reflexivity|]. intros b Eb. rewrite upd_off by congruence. exact (B2 b Eb).
      * repeat split; auto.
    + keep.
Qed.

Theorem simulated_log p l : plog true K e p l -> exists y k a nm, (hrun as_read K e y (p_out p) k a /\ map wr_is (y_wr y) = l) /\ Rel p y k nm.
Proof.
  induction 1 as [|p p' l _ (y & k & a & nm & R & Re) S].
  { exists ys0, false, [], (fun _ => 0). split; [split; constructor|]. split; cbn; try congruence; try (repeat split; congruence); auto. all: try (intros; congruence). all: repeat split; discriminate. }
  destruct (sim_step _ _ _ _ _ _ _ R Re S) as (y' & k' & a' & nm' & (X & Y) & _). exists y', k', a', nm'. auto.
Qed.

Theorem simulated p : prun true K e p -> exists y k a nm, hrun as_read K e y (p_out p) k a /\ Rel p y k nm.
Proof. intros R. destruct (proj1 (log_any _ _ _ _) R) as (l & Rl). destruct (simulated_log p l Rl) as (y & k & a & nm & (H & _) & Re). exists y, k, a, nm. auto. Qed.

(** IV678: which requests are on the server connection.  The numbers are of
    the parsed requests; the program state has none. *)
Theorem ptr_bound p : prun true K e p -> exists ns, Forall2 (fun n x => Decided K e n (snd x)) ns (b_log (p_back p)) /\ StronglySorted lt ns /\ Forall (fun n => n < p_got p) ns.
Proof.
  intros R. destruct (simulated p R) as (y & k & a & nm & H & [_ _ _ _ _ _ _ _ (_ & _ & _ & <- & _ & _ & _ & <-)]). pose proof (run_x _ _ _ _ (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ H))) as X.
  destruct (run_who K e _ X) as (F & _). destruct (counts K e _ X) as [U G _ _]. exists (x_who (y_x y)). auto.
Qed.
(** IV679: the relays of the numbered run go to the request that they answer;
    its octets and its server connection are the program's. *)
Theorem ptr_relayed p : prun true K e p -> exists y k a, hrun as_read K e y (p_out p) k a /\ x_back (y_x y) = p_back p /\ y_in y = p_in p /\
  Bound K e (y_x y) /\ forall j m, Relayed y j m -> In ((0, j), m) (fwds 0 (y_x y)).
Proof.
  intros R. destruct (simulated p R) as (y & k & a & nm & H & [_ _ _ _ _ _ _ _ (_ & _ & _ & E1 & _ & E2 & _)]). pose proof (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ H)) as Y.
  exists y, k, a. split; [exact H|]. split; [exact E1|]. split; [exact E2|]. split; [exact (run_bound K e _ (run_x _ _ _ _ Y))|]. intros j m Rl. exact (relay_numbers code K e y j m eq_refl eq_refl Y Rl).
Qed.
(** IV677 *)
Theorem apart p a : prun true K e p -> p_wait p = Some a -> p_bcur p <> Some a.
Proof.
  intros R. revert a. induction R as [|p p' R IH S]; intros a W; [discriminate W|]. destruct (simulated p R) as (y & k & l & nm & _ & [_ _ _ _ _ _ _ (_ & B) _]).
  destruct S; cbn [p_wait p_bcur p_heap] in *; try discriminate W; try (exact (IH _ W)).
  - destruct rq; [|discriminate W]. injection W as <-. intros ->. exact (B a0 eq_refl H).
  - destruct v; try exact (IH _ W). discriminate.
Qed.
End REL.

(** The same program, but a stream may be freed while the server connection
    still points to it, and its place be taken again.  Then the server
    connection points to the second request's stream, which waits, and what
    it reads next, the answer to the first request, goes into its channel. *)
Theorem stale K e h0 h1 : Decided K e 0 h0 -> Decided K e 1 h1 -> exists p, prun false K e p /\ p_wait p = Some 0 /\ p_bcur p = Some 0 /\
  p_heap p 0 = Some (Strm_obj (Some h1) None) /\ (exists st, b_cur (p_back p) = Some st /\ s_h st = h0) /\ map snd (b_log (p_back p)) = [h0].
Proof.
  intros D0 D1. pose proof (PR0 false K e) as R. unfold p0 in R.
  pose proof (PRS _ _ _ _ _ R (PRead false K e _ None b0 false [] 0 false false 0 [] 0 (Some h0) true eq_refl (TFwd K e 0 h0 D0))) as R1. clear R. cbn [upd] in R1.
  pose proof (PRS _ _ _ _ _ R1 (PTake false K e _ (Some 0) None false false true b0 false [] 1 [] 0 h0 None phi0 _ eq_refl (BAttach b0 phi0 h0 eq_refl eq_refl eq_refl))) as R2. clear R1.
  pose proof (PRS _ _ _ _ _ R2 (POwn false K e _ None (Some 0) false true _ false [] 0 1 [] 0 (Some h0) [Byte.x30] eq_refl ltac:(discriminate))) as R3. clear R2.
  pose proof (PRS _ _ _ _ _ R3 (PNext false K e _ None (Some 0) false _ false [] 0 1 _ 0)) as R4. clear R3.
  pose proof (PRS _ _ _ _ _ R4 (PFree false K e _ None None (Some 0) true false true _ false [] 0 1 _ 0 ltac:(discriminate))) as R5. clear R4.
  pose proof (PRS _ _ _ _ _ R5 (PRead false K e _ (Some 0) _ false [] 0 true true 1 _ 0 (Some h1) true eq_refl (TFwd K e 1 h1 D1))) as R6. clear R5.
  eexists. split; [exact R6|]. cbn. repeat split. eexists. split; reflexivity.
Qed.
