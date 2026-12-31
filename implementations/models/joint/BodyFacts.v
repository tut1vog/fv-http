(** * DELTA32 to DELTA35, DELTA77: the facts of a proxy and an origin that are both nginx

    [CommFacts] read off a state of the joint system.  Each kind of fact has a
    function from the state ([gen], [put], [got], [decided], ...), so what is
    said is computed, and is what the role itself holds: nothing is compared
    with the other role here.  [says] puts them together, and [jsays] is the
    same for a state of [Compose].

    - [says_grows]: a lasting fact stays, at every step;
    - [says_dec], [fact_moment]: so each fact that was ever so has one first
      moment, and a longer history does not move it;
    - [sent_up], [lined_up], [octet_moments]: on the connection between the two, an octet
      is generated, written, delivered, arrived and consumed in this order;
    - [got_is_put]: what the reader took for message [i] is of message [i] of the
      writer: from its first octet, never beyond its end, and to its end if the
      reader calls it whole;
    - [decided_right], [decided_moment]: the end that the reader holds is the
      writer's end; it is held not later than the message is whole.
    The states are those of [BodyPair.BodyDomain]: the client's body may come
    in chunks, and both programs may refuse a request.  For a body in chunks
    the end is held only when it was read ([foreseen]); a request in the form of
    HTTP/0.9 ends at the LF of its line ([life_end]).  A request that was refused
    or given up has [Quit] ([quits]) and never a whole [Got].

    The client is not a model ([Compose.Cl]); so nothing is said of where its
    requests begin and end for itself, or of what it reads.

    What was taken of a request needs no condition (DELTA-F13): a state in
    which the request has ended short does not say any more how far it was
    read ([half_on]), and the moments before it do.  [BodyAll] has what is
    known then.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From IVLife Require SentText.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxChunk NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From DMJoint Require RoleRun RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd.
From DMJoint Require PassOn PartAll ChunkPass RefusedLook.
From DMJoint Require Import ChunkPass BodyPair BodyAgree BodySide.
Module PO := DMJoint.PassOn.
Module NE := DMNginx.NgxEnds.
Module W := DMNgxProxy.NgxProxyWide.
Module Y := DMNgxProxy.NgxProxyChunk.
Module NB := DMNginx.NgxChunk.
Module NR := DMNginx.NgxRefuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.

(** ** The client side of either role: it reads requests and gives responses *)
Definition grade_of (u : D.upto) : grade := match u with D.Open => SoFar | D.Whole => Complete | D.Cut => GivenUp end.
Definition resp_at (s : D.st) (i : nat) : option span := option_map (fun e => (upto (D.s_resp s) i, upto (D.s_resp s) (S i), grade_of (D.e_upto e), D.e_final e)) (nth_error (D.s_resp s) i).
(** Behind the last chunk that was read a body in chunks goes on, and no
    reader knows how far. *)
Definition foreseen (c : cst) : bool := match c_ph c with PChunk _ => false | _ => true end.
Section SIDE.
Variable cd : D.code.
(** A request in the form of HTTP/0.9 keeps no place in its last state; it
    ends at the LF of its line ([RefusedLook.nine_after]). *)
Definition life_end (l : D.life) : nat := match c_ph (D.l_end l) with
  | PEnd (E09 w) => first_of cd l + RefusedLook.nine_end (skipn (Z.to_nat (NgxFacts.starts_at (D.l_beg l))) w)
  | _ => end_of cd l end.
Lemma life_whole l : D.whole (D.l_end l) -> life_end l = end_of cd l. Proof. intros (w & p & o & E). unfold life_end. rewrite E. reflexivity. Qed.
Definition req_at (s : D.st) (i : nat) : option span := match nth_error (D.s_lives s) i with
  | Some l => Some (first_of cd l, life_end l, Complete, true)
  | None => if i =? len (D.s_lives s) then match half s with Some (b, e) => Some (b, e, SoFar, true) | None => None end else None end.
Definition req_end (s : D.st) (i : nat) : option (nat * nat) := match nth_error (D.s_lives s) i with
  | Some l => Some (first_of cd l, life_end l)
  | None => if i =? len (D.s_lives s) then match D.s_cur s, half s with Some o, Some (b, e) => if D.o_hand o && foreseen (D.o_c o) then Some (b, e + Z.to_nat (D.to_come (D.o_c o))) else None | _, _ => None end else None end.
(** The request at hand is not read to its end, and will not be. *)
Definition quits (s : D.st) (i : nat) : Prop := i = len (D.s_lives s) /\ (exists o, D.s_cur s = Some o /\ D.o_left o = true) /\ NE.OriginRequestAbandoned s i.
Lemma quits_dec s i : quits s i \/ ~ quits s i.
Proof.
  unfold quits, NE.OriginRequestAbandoned. destruct (Nat.eq_dec i (len (D.s_lives s))); [|tauto]. destruct (NE.completed_dec s i), (NE.over_dec s); try tauto. destruct (D.s_cur s) as [o|]; [|right; intros (_ & (o & X & _) & _); discriminate X].
  destruct (D.o_left o) eqn:L; [left; eauto 6|right; intros (_ & (o1 & [= <-] & X) & _); congruence].
Qed.
(** The octets that were taken as parts of requests. *)
Definition req_used (s : D.st) : nat := match half s with Some (_, e) => e | None => match rev (D.s_lives s) with l :: _ => life_end l | [] => 0 end end.
End SIDE.

(** ** The server connections of the proxy *)
Definition att_at (u : X.uconn) (j : nat) : option span := option_map (fun a => (X.a_beg a, X.a_beg a + len (X.a_text a), Complete, true)) (nth_error (X.u_att u) j).
Definition rd_at (u : X.uconn) (i : nat) : option span := option_map (fun r => (X.r_beg r, match X.r_end r with Some e => e | None => X.u_used u end, match X.r_end r with Some _ => Complete | None => if X.u_open u then SoFar else GivenUp end, X.r_fin r)) (nth_error (X.u_rd u) i).
Definition rd_end (p : X.pst) (k : nat) (u : X.uconn) (i : nat) : option (nat * nat) := match nth_error (X.u_rd u) i with
  | Some r => match X.r_end r with Some e => Some (X.r_beg r, e) | None => match X.p_tx p with
      | Some x => match X.t_ph x with X.TBody j (X.FLen n) _ _ => if j =? k then Some (X.r_beg r, X.u_used u + Z.to_nat n) else None | _ => None end | None => None end end
  | None => None end.
Definition on_conn {T : Type} (p : X.pst) (k : nat) (d : T) (f : X.uconn -> T) : T := match nth_error (X.p_cs p) k with Some u => f u | None => d end.

(** ** All of them *)
Section SAYS.
Variables cd1 cd2 : D.code.
Variables (c : bytes) (p : X.pst) (r : bytes) (s : D.st).
Definition gen (l : line) : nat := match l with
  | Line Down ToServer => len c | Line Down ToClient => len (texts (D.s_resp (X.p_n p)))
  | Line (Up k) ToServer => on_conn p k 0 (fun u => len (XF.whole_of (X.u_att u))) | Line (Up 0) ToClient => len (texts (D.s_resp s)) | Line (Up _) ToClient => 0 end.
Definition wrote (l : line) : nat := match l with
  | Line Down ToServer => len c | Line Down ToClient => len (D.s_wire (X.p_n p))
  | Line (Up k) ToServer => on_conn p k 0 (fun u => len (X.u_wire u)) | Line (Up 0) ToClient => len (D.s_wire s) | Line (Up _) ToClient => 0 end.
Definition arrived (l : line) : nat := match l with
  | Line Down ToServer => len (D.s_got (X.p_n p)) | Line Down ToClient => 0
  | Line (Up 0) ToServer => len (D.s_got s) | Line (Up _) ToServer => 0 | Line (Up k) ToClient => on_conn p k 0 (fun u => len (X.u_got u)) end.
(** Between the proxy and the origin the network has a state of its own; what
    comes from the origin is delivered when the proxy has it. *)
Definition brought (l : line) : nat := match l with Line (Up 0) ToServer => len r | _ => arrived l end.
Definition used (l : line) : nat := match l with
  | Line Down ToServer => req_used cd1 (X.p_n p) | Line Down ToClient => 0
  | Line (Up 0) ToServer => req_used cd2 s | Line (Up _) ToServer => 0 | Line (Up k) ToClient => on_conn p k 0 X.u_used end.
Definition put (l : line) (i : nat) : option span := match l with
  | Line Down ToServer => None | Line Down ToClient => resp_at (X.p_n p) i
  | Line (Up k) ToServer => on_conn p k None (fun u => att_at u i) | Line (Up 0) ToClient => resp_at s i | Line (Up _) ToClient => None end.
Definition got (l : line) (i : nat) : option span := match l with
  | Line Down ToServer => req_at cd1 (X.p_n p) i | Line Down ToClient => None
  | Line (Up 0) ToServer => req_at cd2 s i | Line (Up _) ToServer => None | Line (Up k) ToClient => on_conn p k None (fun u => rd_at u i) end.
(** An octet in a message, and one that was taken away without a message: what
    lies behind a response in the buffer when nginx forgets it
    ([NgxProxy.PLeave]), and what a server reads after it is done with the
    connection ([NgxSide.NLost]). *)
Definition count (l : line) : nat := match l with
  | Line Down ToServer => S (len (D.s_lives (X.p_n p))) | Line (Up 0) ToServer => S (len (D.s_lives s)) | Line (Up k) ToClient => on_conn p k 0 (fun u => len (X.u_rd u)) | _ => 0 end.
Definition in_msg (l : line) (q : nat) : bool := existsb (fun i => match got l i with Some (a, z, _, _) => (a <=? q) && (q <? z) | None => false end) (seq 0 (count l)).
Definition lost_at (n : D.st) (q : nat) : bool := existsb (fun e => match e with D.Lost a b => (a <=? Z.of_nat q)%Z && (Z.of_nat q <? b)%Z | _ => false end) (D.s_octs n).
Definition dropped (l : line) (q : nat) : bool := match l with
  | Line Down ToServer => lost_at (X.p_n p) q | Line (Up 0) ToServer => lost_at s q
  | Line (Up k) ToClient => (q <? on_conn p k 0 X.u_used) && negb (in_msg l q) | _ => false end.
Definition decided (l : line) (i : nat) : option (nat * nat) := match l with
  | Line Down ToServer => req_end cd1 (X.p_n p) i | Line Down ToClient => None
  | Line (Up 0) ToServer => req_end cd2 s i | Line (Up _) ToServer => None | Line (Up k) ToClient => on_conn p k None (fun u => rd_end p k u i) end.
Definition gave_for (x : conn) (i : nat) : option nat := match x with Down => option_map D.e_no (nth_error (D.s_resp (X.p_n p)) i) | Up 0 => option_map D.e_no (nth_error (D.s_resp s) i) | Up _ => None end.
Definition took_for (x : conn) (i : nat) : option nat := match x with Down => None | Up k => on_conn p k None (fun u => option_map X.r_for (nth_error (X.u_rd u) i)) end.
Definition sent_for (k j : nat) : option nat := on_conn p k None (fun u => option_map X.a_no (nth_error (X.u_att u) j)).
Definition shuts (l : line) : bool := match l with
  | Line Down ToServer => false | Line Down ToClient => D.s_shut (X.p_n p)
  | Line (Up k) ToServer => on_conn p k false (fun u => negb (X.u_open u)) | Line (Up 0) ToClient => D.s_shut s | Line (Up _) ToClient => false end.
Definition quit (l : line) (i : nat) : Prop := match l with
  | Line Down ToServer => quits (X.p_n p) i | Line (Up 0) ToServer => quits s i
  | Line (Up _) ToClient => exists a z fin, got l i = Some (a, z, GivenUp, fin) | _ => False end.
Lemma quit_dec l i : quit l i \/ ~ quit l i.
Proof.
  assert (G : forall x : option span, (exists a z fin, x = Some (a, z, GivenUp, fin)) \/ ~ exists a z fin, x = Some (a, z, GivenUp, fin)) by (intros [[[[a z] []] fin]|]; [right|right|left; eauto|right]; intros (? & ? & ? & Q); discriminate Q).
  destruct l as [[|[|k]] []]; unfold quit; first [apply quits_dec|apply G|right; intros Q; exact Q].
Qed.
Definition says (f : cfact) : Prop := match f with
  | Generated l n => n <= gen l | Written l n => n <= wrote l | Delivered l n => n <= brought l | Arrived l n => n <= arrived l
  | Consumed l q => in_msg l q = true | Dropped l q => dropped l q = true
  | Put l i a z g fin => put l i = Some (a, z, g, fin) | Got l i a z g fin => got l i = Some (a, z, g, fin) | Quit l i => quit l i | Decided l i a z => decided l i = Some (a, z)
  | Answer x i j => gave_for x i = Some j | Paired x i j => took_for x i = Some j | Behalf k j n => sent_for k j = Some n
  | Source i k m => In (i, Some (k, m)) (X.p_src p) | SelfMade i => In (i, None) (X.p_src p) | Shuts l => shuts l = true end.
Theorem says_dec f : says f \/ ~ says f.
Proof.
  destruct f; cbn [says]; first [apply quit_dec|apply ospan_dec|apply opair_dec|apply onat_dec|apply src_dec|idtac].
  1-4: match goal with |- ?a <= ?b \/ _ => destruct (Nat.le_gt_cases a b); [left; assumption|right; lia] end.
  all: match goal with |- ?b = true \/ _ => destruct b; [left; reflexivity|right; discriminate] end.
Qed.
Lemma got_count l i x : got l i = Some x -> i < count l.
Proof.
  assert (Rq : forall cd n, req_at cd n i = Some x -> i < S (len (D.s_lives n))).
  { intros cd n H. unfold req_at in H. destruct (nth_error (D.s_lives n) i) eqn:E; [assert (i < len (D.s_lives n)) by (apply nth_error_Some; congruence); lia|]. destruct (Nat.eqb_spec i (len (D.s_lives n))); [lia|discriminate H]. }
  destruct l as [[|[|k]] []]; cbn [got count]; intros H; try discriminate H; try exact (Rq _ _ H);
    (unfold on_conn in *; destruct (nth_error (X.p_cs p) _) as [u|]; [|discriminate H]; unfold rd_at in H; apply nth_error_Some; destruct (nth_error (X.u_rd u) i); [discriminate|discriminate H]).
Qed.
Theorem in_msg_is l q : in_msg l q = true <-> exists i a z g fin, got l i = Some (a, z, g, fin) /\ a <= q < z.
Proof.
  unfold in_msg. rewrite existsb_exists. split.
  - intros (i & _ & H). destruct (got l i) as [[[[a z] g] fin]|] eqn:G; [|discriminate H]. apply andb_true_iff in H as (A & Z). apply Nat.leb_le in A. apply Nat.ltb_lt in Z. exists i, a, z, g, fin. split; [exact G|split; assumption].
  - intros (i & a & z & g & fin & G & A & Z). exists i. split; [apply in_seq; pose proof (got_count _ _ _ G); lia|]. rewrite G. apply andb_true_iff. split; [apply Nat.leb_le; exact A|apply Nat.ltb_lt; exact Z].
Qed.
(** On a line from a server, what the proxy took away is in a message or was
    dropped, and not both.  [used] alone tells neither. *)
Theorem away_split k q : let l := Line (Up k) ToClient in q < used l -> (says (Consumed l q) /\ ~ says (Dropped l q)) \/ (~ says (Consumed l q) /\ says (Dropped l q)).
Proof.
  intros l L. cbn [says]. assert (E : dropped l q = negb (in_msg l q)) by (unfold l in *; destruct k; cbn [used dropped] in *; apply Nat.ltb_lt in L; rewrite L; reflexivity). rewrite E. destruct (in_msg l q); [left|right]; split; cbn; congruence.
Qed.
End SAYS.

(** ** What is so stays so *)
Lemma texts_le E n : len (texts (firstn n E)) <= len (texts E).
Proof. rewrite <- (firstn_skipn n E) at 2. rewrite NgxFacts.texts_app, length_app. lia. Qed.
Lemma more_texts E E' : More E E' -> len (texts E) <= len (texts E').
Proof. intros (x & ->). rewrite NgxFacts.texts_app, length_app. lia. Qed.
Lemma lives_req cd s s' i a z g fin : More (D.s_lives s) (D.s_lives s') -> g <> SoFar -> req_at cd s i = Some (a, z, g, fin) -> req_at cd s' i = Some (a, z, g, fin).
Proof.
  intros M N H. unfold req_at in *. destruct (nth_error (D.s_lives s) i) as [l|] eqn:E; [rewrite (more_nth _ _ _ _ M E); exact H|]. destruct (i =? _); [|discriminate H]. destruct (half s) as [(b, e)|]; [|discriminate H]. injection H as _ _ <- _. destruct (N eq_refl).
Qed.
(** A response that is not open any more is not changed. *)
Record RespOn (n n' : D.st) : Prop := mkRespOn {
  ro_long : len (texts (D.s_resp n)) <= len (texts (D.s_resp n'));
  ro_each : forall m e, nth_error (D.s_resp n) m = Some e -> exists e', nth_error (D.s_resp n') m = Some e' /\ D.e_no e' = D.e_no e /\ (D.e_upto e <> D.Open -> e' = e /\ upto (D.s_resp n') m = upto (D.s_resp n) m);
  ro_shut : D.s_shut n = true -> D.s_shut n' = true }.
Lemma resp_refl n : RespOn n n. Proof. split; auto. intros m e E. exists e. auto. Qed.
Lemma resp_app n n' : More (D.s_resp n) (D.s_resp n') -> (D.s_shut n = true -> D.s_shut n' = true) -> RespOn n n'.
Proof.
  intros M S. split; [exact (more_texts _ _ M)| |exact S]. intros m e E. exists e. split; [exact (more_nth _ _ _ _ M E)|]. split; [reflexivity|]. intros _. split; [reflexivity|]. destruct M as (x & ->). apply upto_more. apply Nat.lt_le_incl, nth_error_Some. congruence.
Qed.
Lemma moves_resp cd n n' : XL.moves cd n n' -> RespOn n n'.
Proof.
  intros M. pose proof (XL.shut_still _ _ _ M) as S. destruct M as [n n' Sd|n n' h b u A|n n' x u A] || destruct M as [Sd|h b u A|x u A].
  - apply resp_app; [|intros; congruence]. destruct Sd; cbn [D.s_resp]; first [apply more_refl|apply more_app].
  - apply resp_app; [|intros; congruence]. destruct A; cbn [D.s_resp]. apply more_app.
  - destruct A as [s lf b kp bg at0 tb nx out g w t k ls E F n0 y H]. split; cbn [D.s_resp D.s_shut] in *; [|intros m e Q|congruence].
    + rewrite !NgxFacts.texts_app, !length_app. unfold NgxFacts.texts at 2 4. cbn. rewrite !length_app. lia.
    + destruct (Nat.lt_ge_cases m (len E)) as [L|L].
      * rewrite nth_error_app1 in Q by exact L. exists e. rewrite nth_error_app1 by exact L. split; [exact Q|]. split; [reflexivity|]. intros _. split; [reflexivity|]. unfold upto. rewrite !firstn_app. replace (m - len E) with 0 by lia. reflexivity.
      * rewrite nth_error_app2 in Q by exact L. destruct (m - len E) as [|z] eqn:Dm; [|destruct z; discriminate Q]. injection Q as <-. eexists. rewrite nth_error_app2, Dm by exact L. split; [reflexivity|]. split; [reflexivity|]. intros N. destruct (N eq_refl).
Qed.
Lemma goes_resp cd n n' : goes cd n n' -> RespOn n n'.
Proof. intros G. destruct (goes_answers _ _ _ G) as [M|M]; [exact (moves_resp _ _ _ M)|]. apply resp_app; [exact M|]. rewrite (goes_open _ _ _ G). discriminate. Qed.
Lemma goes_abandoned cd n n' i : goes cd n n' -> XL.Abandoned n i -> XL.Abandoned n' i.
Proof.
  intros G [(e & I & No & U)|(Sh & _)]; [|rewrite (goes_open _ _ _ G) in Sh; discriminate Sh]. left. apply filter_In in I as (I & Fe). apply In_nth_error in I as (m & E). destruct (ro_each _ _ (goes_resp _ _ _ G) _ _ E) as (e' & E' & N' & K').
  destruct K' as (-> & _); [congruence|]. exists e. split; [apply filter_In; split; [exact (nth_error_In _ _ E')|exact Fe]|auto].
Qed.
Lemma resp_at_on n n' i a z g fin : RespOn n n' -> g <> SoFar -> resp_at n i = Some (a, z, g, fin) -> resp_at n' i = Some (a, z, g, fin).
Proof.
  intros R N H. unfold resp_at in *. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|discriminate H]. cbn [option_map] in H. injection H as <- <- <- <-. destruct (ro_each _ _ R _ _ E) as (e' & E' & _ & Same). destruct (Same ltac:(intros X; apply N; rewrite X; reflexivity)) as (-> & U).
  rewrite E'. cbn [option_map]. rewrite (upto_next _ _ _ E), (upto_next _ _ _ E'), U. reflexivity.
Qed.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Step := (jo_step (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl).
Local Abbreviation Pstep := (X.pstep cd1 (zs hostv)).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation lnk j Do := (body_linked cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Lemma good_of j : Dom j -> W.Good (zs hostv) (jo_px j). Proof. intros Do. exact (body_good _ _ _ _ _ _ (proj1 Do)). Qed.
Definition jsays (j : Jt) : cfact -> Prop := says cd1 cd2 (jo_client j) (jo_px j) (jo_net j) (jo_or j).

(** While a response is read it is on the first connection, and what is to
    come is known. *)
Lemma body_first j x k f c cl u : Dom j -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TBody k f c cl -> nth_error (X.p_cs (jo_px j)) k = Some u -> k = 0 /\ exists n, f = X.FLen n.
Proof.
  intros Do Et Ph Eu. destruct (PO.flowing _ _ _ _ _ _ _ _ (good_of _ Do) Et Ph Eu) as (i & e & l & r & _ & I & _). destruct (pi_pass _ _ _ _ (inv j Do) _ _ _ I) as (-> & _). split; [reflexivity|].
  destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [discriminate Eu|]. pose proof (body_part_response _ _ _ _ _ Ct1 Ct2 Nh Ex j v cs x Do Ec Et) as P. cbv zeta in P. rewrite Ph in P. destruct P as (m & r0 & e0 & n & _ & _ & _ & _ & _ & _ & _ & _ & -> & _). eauto.
Qed.
Lemma no_hint j u k x ca h : Dom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.THead k ca -> X.read_head (X.there u) = Some h -> X.uh_code h <> 103%Z.
Proof.
  intros Do Eu Et Ph Hh. pose proof (lk_fed _ _ _ (lnk j Do)) as Fd. unfold Fed in Fd. destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [destruct k; discriminate Eu|]. destruct k as [|k].
  - injection Eu as ->. destruct x as [no y pp ph]. cbn in Ph. subst ph. destruct (linked_head _ _ _ _ _ _ _ _ _ _ (lnk j Do) Ec Et Hh) as (e & a & q & r & _ & _ & _ & Ok & _ & ->). destruct (O.ro_code _ Ok) as (L & _). cbn. lia.
  - destruct Fd as (_ & Fo). rewrite Forall_forall in Fo. rewrite (there_nil _ (Fo _ (nth_error_In cs k Eu))) in Hh. discriminate Hh.
Qed.
Lemma eat_some n a m y f' c : X.eat (X.FLen n) a m y f' -> X.dress c y <> [].
Proof. intros H. inversion H as [n0 x z Ne L| | | |]; subst. destruct x as [|b x]; [destruct (Ne eq_refl)|]. destruct c; cbn; [discriminate|]. intros Q. apply app_eq_nil in Q as (_ & Q). discriminate Q. Qed.
Lemma done_there j u k x cl : Dom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TDone k cl -> X.there u = [].
Proof.
  intros Do Eu Et Ph. pose proof (lk_fed _ _ _ (lnk j Do)) as Fd. unfold Fed in Fd. destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [destruct k; discriminate Eu|]. destruct k as [|k].
  - injection Eu as ->. exact (linked_done _ _ _ _ _ _ _ (lnk j Do) Ec Et Ph).
  - destruct Fd as (_ & Fo). rewrite Forall_forall in Fo. exact (there_nil _ (Fo _ (nth_error_In cs k Eu))).
Qed.
(** A connection that the proxy has closed is left as it is: nothing is read
    from it or written to it any more. *)
Record Still (u u' : X.uconn) : Prop := mkStill { st_open : X.u_open u' = false; st_used : X.u_used u' = X.u_used u; st_rd : X.u_rd u' = X.u_rd u; st_wire : X.u_wire u' = X.u_wire u; st_got : X.u_got u' = X.u_got u; st_att : X.u_att u' = X.u_att u }.
Lemma still_refl u : X.u_open u = false -> Still u u. Proof. split; auto. Qed.
Lemma shut_step (j : Jt) p' k u : Dom j -> Pstep (jo_px j) p' -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.u_open u = false -> exists u', nth_error (X.p_cs p') k = Some u' /\ Still u u'.
Proof.
  intros Do S Eu Cu. assert (Sr : Still u u) by (split; auto). assert (Sc : Still u (X.closed u)) by (split; auto).
  pose proof (W.go_runs _ _ (good_of _ Do)) as Ru. pose proof (body_first j) as Bf. pose proof (no_hint j) as Nh1. pose proof (done_there j) as Dt. destruct j as [c p r s]. cbn [jo_px] in *.
  assert (Set1 : forall i y v, nth_error (X.p_cs p) i = Some y -> (k = i -> y = u -> Still u v) -> exists u', nth_error (X.setn i v (X.p_cs p)) k = Some u' /\ Still u u').
  { intros i y v F H. destruct (XL.setn_nth i k y u v _ F Eu) as [(_ & G)|(-> & -> & G)]; eauto. }
  assert (Sh : forall x, X.p_tx p = Some x -> X.tx_on (X.p_tx p) = Some k -> D.s_shut (X.p_n p) = true) by (intros x Ex0 T; exact (proj2 (XL.cr_on _ _ _ (Ru _ _ Eu) x Ex0 T) Cu)).
  destruct S; cbn [X.p_cs X.p_n X.p_tx] in *; try (exists u; split; [exact Eu|exact Sr]).
  - exists u. split; [exact (more_nth _ _ _ _ (more_app _ _) Eu)|exact Sr].
  - refine (Set1 _ _ _ H _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H0 _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H0 _). intros _ ->. congruence.
  - destruct (Nh1 _ _ _ _ _ Do H eq_refl eq_refl H0 H1).
  - refine (Set1 _ _ _ H _). intros -> ->. pose proof (Sh _ eq_refl eq_refl) as X. rewrite (XL.shut_still cd1 _ _ (XL.MAnswer _ _ _ _ _ _ ltac:(eassumption))) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros -> ->. pose proof (Sh _ eq_refl eq_refl) as X. destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H) as (_ & n0 & ->). destruct (X.over f').
    + rewrite (XL.shut_still cd1 _ _ (XL.MPiece _ _ _ _ _ H1)) in X. discriminate X.
    + rewrite app_nil_r in H1. destruct H1 as [(Z0 & _)|(_ & Pc)]; [destruct (eat_some _ _ _ _ _ _ H0 Z0)|]. rewrite (XL.shut_still cd1 _ _ (XL.MPiece _ _ _ _ _ Pc)) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros -> ->. pose proof (Sh _ eq_refl eq_refl) as X. rewrite (XL.shut_still cd1 _ _ (XL.MPiece _ _ _ _ _ H1)) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H _). intros -> ->. split; cbn [X.emptied X.reads X.u_open X.u_used X.u_rd X.u_wire X.u_got X.u_att]; auto. rewrite (Dt _ _ _ _ Do H eq_refl eq_refl). apply Nat.add_0_r.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H0 _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H _). intros _ ->. exact Sc.
  - refine (Set1 _ _ _ H1 _). intros _ ->. exact Sc.
Qed.
Theorem closed_stays (j j' : Jt) k u : Dom j -> Step j j' -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.u_open u = false -> exists u', nth_error (X.p_cs (jo_px j')) k = Some u' /\ Still u u'.
Proof.
  intros Do St Eu Cu. destruct (step_body _ _ _ _ _ _ St) as ([->|P] & _); [exists u; split; [exact Eu|exact (still_refl _ Cu)]|]. destruct (body_shadow _ _ _ _ P) as [(C & _)|(p1 & S & C & _)]; rewrite C; [exists u; split; [exact Eu|exact (still_refl _ Cu)]|exact (shut_step _ _ _ _ Do S Eu Cu)].
Qed.
(** When the proxy closes a connection, it does nothing else with it. *)
Lemma closes_step (j : Jt) p' k u u' : Dom j -> Pstep (jo_px j) p' -> nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.p_cs p') k = Some u' -> X.u_open u = true -> X.u_open u' = false -> u' = X.closed u.
Proof.
  intros Do S Eu Eu' Op Cl'. pose proof (body_first j) as Bf. destruct j as [c p r s]. cbn [jo_px] in *.
  assert (Set1 : forall i y v, nth_error (X.p_cs p) i = Some y -> nth_error (X.setn i v (X.p_cs p)) k = Some u' -> (k = i -> y = u -> v = u' -> u' = X.closed u) -> u' = X.closed u).
  { intros i y v F F' H. destruct (XL.setn_nth i k y u v _ F Eu) as [(_ & G)|(-> & -> & G)]; [congruence|]. apply H; congruence. }
  destruct S; cbn [X.p_cs X.p_n X.p_tx] in *; try congruence.
  - rewrite (more_nth _ _ _ _ (more_app _ _) Eu) in Eu'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H0 Eu' _). intros _ -> <-. discriminate Cl'.
  - refine (Set1 _ _ _ H0 Eu' _). intros _ -> <-. discriminate Cl'.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros -> -> <-. destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H) as (_ & n0 & Q). discriminate Q.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. cbn in Cl'. congruence.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H0 Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H Eu' _). intros _ -> <-. reflexivity.
  - refine (Set1 _ _ _ H1 Eu' _). intros _ -> <-. reflexivity.
Qed.
Theorem closing_keeps (j j' : Jt) k u u' : Dom j -> Step j j' -> nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.p_cs (jo_px j')) k = Some u' -> X.u_open u = true -> X.u_open u' = false -> u' = X.closed u.
Proof.
  intros Do St Eu Eu' Op Cl'. destruct (step_body _ _ _ _ _ _ St) as ([Q|P] & _); [rewrite Q in Eu'; congruence|]. destruct (body_shadow _ _ _ _ P) as [(C & _)|(p1 & S & C & _)]; rewrite C in Eu'; [congruence|exact (closes_step _ _ _ _ _ Do S Eu Eu' Op Cl')].
Qed.
(** Every lasting fact is for ever. *)
Lemma or_goes (j j' : Jt) : Step j j' -> jo_or j' = jo_or j \/ goes cd2 (jo_or j) (jo_or j').
Proof. intros S. destruct (step_body _ _ _ _ _ _ S) as (_ & [E|H]); [auto|right; exact (body_or_goes _ _ _ H)]. Qed.
Lemma px_goes (j j' : Jt) : Step j j' -> X.p_n (jo_px j') = X.p_n (jo_px j) \/ goes cd1 (X.p_n (jo_px j)) (X.p_n (jo_px j')).
Proof. intros S. destruct (step_body _ _ _ _ _ _ S) as ([->|H] & _); [auto|exact (body_px_goes _ _ _ _ H)]. Qed.
Lemma src_more p p' : Y.pbody cd1 (zs hostv) p p' -> More (X.p_src p) (X.p_src p').
Proof.
  intros [S _|n' _ ->]; [|apply more_refl]. destruct (W.headless_shadow _ _ _ _ S) as [S1|[(n & n' & cs & sr & _ & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & _ & -> & ->)|(s1 & S1 & _ & _ & _ & _ & ->)]]]]; cbn [X.p_src]; try apply more_refl; try apply more_app;
    exact (proj2 (proj2 (XF.pstep_onward _ _ _ _ S1))).
Qed.
Lemma more_len_z {T : Type} (l l' : list T) n : More l l' -> n <= len l -> n <= len l'. Proof. intros M L. apply more_len in M. lia. Qed.
Theorem says_grows (j j' : Jt) f : Dom j -> Step j j' -> Lasting f = true -> jsays j f -> jsays j' f.
Proof.
  intros Do St La X. pose proof (proj1 (step_body _ _ _ _ _ _ St)) as Px. pose proof (px_goes _ _ St) as Pm. pose proof (or_goes _ _ St) as Om. pose proof (closed_stays j j') as Cs.
  assert (P1 : NgxFacts.Onward (X.p_n (jo_px j)) (X.p_n (jo_px j')) /\ XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j')) /\ More (X.p_src (jo_px j)) (X.p_src (jo_px j')) /\ RespOn (X.p_n (jo_px j)) (X.p_n (jo_px j'))).
  { destruct Px as [->|S]; [split; [apply XF.onward_refl|split; [apply XF.con_refl|split; [apply more_refl|apply resp_refl]]]|]. split; [destruct Pm as [->|G]; [apply XF.onward_refl|exact (goes_onward _ _ _ G)]|]. split; [exact (proj1 (body_conns _ _ _ _ S))|]. split; [exact (src_more _ _ S)|].
    destruct Pm as [->|G]; [apply resp_refl|exact (goes_resp _ _ _ G)]. }
  assert (O1 : NgxFacts.Onward (jo_or j) (jo_or j') /\ RespOn (jo_or j) (jo_or j')).
  { destruct Om as [->|M]; [split; [apply XF.onward_refl|apply resp_refl]|]. split; [exact (goes_onward _ _ _ M)|exact (goes_resp _ _ _ M)]. }
  assert (C1 : len (jo_client j) <= len (jo_client j') /\ len (jo_net j) <= len (jo_net j')) by (destruct St; cbn; rewrite ?length_app; lia).
  destruct P1 as (A1 & A2 & A3 & A4), O1 as (B1 & B2), C1 as (C1 & C2). specialize (Cs) with (1 := Do) (2 := St). unfold jsays in *. clear Px Pm. generalize dependent (jo_px j'). generalize dependent (jo_or j'). generalize dependent (jo_client j'). generalize dependent (jo_net j'). clear St.
  intros r' C2 c' C1 s' Om B1 B2 p' Cs A1 A2 A3 A4. set (p := jo_px j) in *. set (s := jo_or j) in *.
  assert (OnN : forall k (g : X.uconn -> nat) n, (forall u u', XF.UOn u u' -> g u <= g u') -> n <= on_conn p k 0 g -> n <= on_conn p' k 0 g).
  { intros k g n Gr L. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:E; [|lia]. destruct (A2 _ _ E) as (u' & -> & U). specialize (Gr _ _ U). lia. }
  assert (OnS : forall k (T : Type) (g : X.uconn -> option T) z, (forall u u', nth_error (X.p_cs p) k = Some u -> nth_error (X.p_cs p') k = Some u' -> XF.UOn u u' -> g u = Some z -> g u' = Some z) -> on_conn p k None g = Some z -> on_conn p' k None g = Some z).
  { intros k T g z Gr L. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:E; [|discriminate L]. destruct (A2 _ _ E) as (u' & E' & U). rewrite E'. exact (Gr _ _ eq_refl E' U L). }
  assert (Wh : forall l l' : list X.att, More l l' -> len (XF.whole_of l) <= len (XF.whole_of l')) by (intros l l' (x & ->); rewrite XF.whole_app, length_app; lia).
  assert (Num : forall n n' i z, RespOn n n' -> option_map D.e_no (nth_error (D.s_resp n) i) = Some z -> option_map D.e_no (nth_error (D.s_resp n') i) = Some z).
  { intros n n' i z R Q. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|discriminate Q]. destruct (ro_each _ _ R _ _ E) as (e' & -> & N & _). cbn in *. congruence. }
  pose proof (more_len _ _ (NgxFacts.on_got _ _ A1)) as G1. pose proof (more_len _ _ (NgxFacts.on_got _ _ B1)) as G2. pose proof (more_len _ _ (NgxFacts.on_wire _ _ A1)) as W1. pose proof (more_len _ _ (NgxFacts.on_wire _ _ B1)) as W2.
  pose proof (ro_long _ _ A4) as T1. pose proof (ro_long _ _ B2) as T2.
  assert (Rds : forall k i a z g fin, g <> SoFar -> on_conn p k None (fun u => rd_at u i) = Some (a, z, g, fin) -> on_conn p' k None (fun u => rd_at u i) = Some (a, z, g, fin)).
  { intros k i a z g fin Ng. apply OnS. intros u u' E E' [_ _ _ _ Ur] Q. unfold rd_at in *. destruct (nth_error (X.u_rd u) i) as [r0|] eqn:Er; [|discriminate Q]. cbn [option_map] in Q. destruct (Ur _ _ Er) as (r1 & Er1 & Rb & Rf & _ & Re). destruct (X.r_end r0) as [e|] eqn:Ee.
    - rewrite Er1. cbn [option_map]. rewrite (Re _ eq_refl), Rb, Rf. exact Q.
    - destruct (X.u_open u) eqn:Op; [injection Q as _ _ <- _; destruct (Ng eq_refl)|]. destruct (Cs _ _ E Op) as (v & Ev & [So Su Sr _ _ _]). rewrite E' in Ev. injection Ev as <-. rewrite Sr, Er. cbn [option_map]. rewrite Ee, Su, So. exact Q. }
  assert (Atts : forall k (T : Type) (g : X.att -> T) i z, on_conn p k None (fun u => option_map g (nth_error (X.u_att u) i)) = Some z -> on_conn p' k None (fun u => option_map g (nth_error (X.u_att u) i)) = Some z).
  { intros k T g i z. apply OnS. intros u u' _ _ [_ _ Ua _ _] Q. destruct (nth_error (X.u_att u) i) as [a0|] eqn:Ea; [|discriminate Q]. rewrite (more_nth _ _ _ _ Ua Ea). exact Q. }
  assert (Fors : forall k i z, on_conn p k None (fun u => option_map X.r_for (nth_error (X.u_rd u) i)) = Some z -> on_conn p' k None (fun u => option_map X.r_for (nth_error (X.u_rd u) i)) = Some z).
  { intros k i z. apply OnS. intros u u' _ _ [_ _ _ _ Ur] Q. destruct (nth_error (X.u_rd u) i) as [r0|] eqn:Er; [|discriminate Q]. destruct (Ur _ _ Er) as (r1 & -> & _ & _ & Rf & _). cbn in *. congruence. }
  assert (Clo : forall k, on_conn p k false (fun u => negb (X.u_open u)) = true -> on_conn p' k false (fun u => negb (X.u_open u)) = true).
  { intros k Q. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|] eqn:E; [|discriminate Q]. destruct (A2 _ _ E) as (u' & -> & [_ _ _ Uo _]). apply negb_true_iff in Q. rewrite (Uo Q). reflexivity. }
  destruct f as [l n|l n|l n|l n|l n|l n|l i a z g fin|l i a z g fin|l i|l i a z|x i m|x i m|k m n|i k m|i|l]; cbn [Lasting] in La; try discriminate La; cbn [says] in *;
    try (destruct l as [[|[|k]] []]); try (destruct x as [|[|k]]); cbn [gen wrote brought arrived put got gave_for took_for shuts] in *; unfold sent_for in *; try discriminate X; try lia;
    try (exact (more_in _ _ _ A3 X)); try (exact (Num _ _ _ _ A4 X)); try (exact (Num _ _ _ _ B2 X)); try (exact (ro_shut _ _ A4 X)); try (exact (ro_shut _ _ B2 X));
    try (refine (OnN _ _ _ _ X); intros u u' [Ug Uw Ua Uo Ur]; cbn; try exact (more_len _ _ Ug); try exact (more_len _ _ Uw); exact (Wh _ _ Ua)); try exact (Clo _ X); try exact (Fors _ _ _ X); try exact (Atts _ _ _ _ _ X).
  all: assert (Ng : g <> SoFar) by (intros ->; discriminate La).
  - exact (resp_at_on _ _ _ _ _ _ _ A4 Ng X).
  - exact (resp_at_on _ _ _ _ _ _ _ B2 Ng X).
  - exact (lives_req _ _ _ _ _ _ _ _ (NgxFacts.on_lives _ _ A1) Ng X).
  - exact (lives_req _ _ _ _ _ _ _ _ (NgxFacts.on_lives _ _ B1) Ng X).
  - exact (Rds _ _ _ _ _ _ Ng X).
  - exact (Rds _ _ _ _ _ _ Ng X).
Qed.

(** ** A response that was not read to its end *)
Lemma open_end j k u m r : Dom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.u_open u = true -> nth_error (X.u_rd u) m = Some r -> X.r_end r = None -> exists x f c cl, X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.TBody k f c cl /\ S m = len (X.u_rd u).
Proof.
  intros Do Eu Op Er En. destruct (W.go_runs _ _ (good_of _ Do) _ _ Eu) as [A Bb].
  assert (No : ~ XL.Ends (X.u_rd u)) by (intros H; exact (H _ (nth_error_In _ _ Er) En)).
  assert (Dc : X.tx_on (X.p_tx (jo_px j)) = Some k \/ X.tx_on (X.p_tx (jo_px j)) <> Some k) by (destruct (X.tx_on _) as [y|]; [destruct (Nat.eq_dec y k); [left|right]; congruence|right; discriminate]).
  destruct Dc as [T|T]; [|destruct (Bb T) as (B1 & _); destruct (No (proj2 (B1 Op)))]. destruct (X.p_tx (jo_px j)) as [x|] eqn:Et; [|discriminate T]. destruct (A x eq_refl T) as (O1 & _). unfold XL.On in O1. cbn in T. destruct (X.t_ph x) as [|k1 ca|k1 f c cl|k1 cl] eqn:Ph; try discriminate T; injection T as ->.
  - destruct (No (proj2 (proj2 O1))).
  - exists x, f, c, cl. split; [reflexivity|]. split; [exact Ph|]. destruct O1 as (_ & _ & l & r0 & Q & El & _). rewrite Q in *. rewrite length_app, Nat.add_comm. cbn. destruct (Nat.lt_trichotomy m (len l)) as [L|[L|L]]; [|congruence|].
    + rewrite nth_error_app1 in Er by exact L. destruct (El _ (nth_error_In _ _ Er) En).
    + assert (H : m < len (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia.
  - destruct (No (proj2 O1)).
Qed.
Theorem half_read j u m r : Dom j -> nth_error (X.p_cs (jo_px j)) 0 = Some u -> nth_error (X.u_rd u) m = Some r -> X.r_end r = None -> X.u_used u <= upto (D.s_resp (jo_or j)) (S m).
Proof.
  intros Do. pose proof (proj1 Do) as J. revert u m r Do. induction J as [p o Ip Io Co|j j' J IH St]; intros u m r Do Eu Er En; [cbn in Ip; subst p; discriminate Eu|].
  destruct (X.u_open u) eqn:Op.
  - destruct (open_end _ _ _ _ _ Do Eu Op Er En) as (x & f & c & cl & Et & Ph & Lm). destruct (X.p_cs (jo_px j')) as [|v cs] eqn:Ec; [discriminate Eu|]. injection Eu as ->. pose proof (body_part_response _ _ _ _ _ Ct1 Ct2 Nh Ex j' u cs x Do Ec Et) as P. cbv zeta in P. rewrite Ph in P.
    destruct P as (m1 & r1 & e1 & n1 & L1 & _ & _ & _ & _ & _ & [_ (_ & Pl) _] & _). replace m with m1 by lia. exact Pl.
  - pose proof (body_domain_front _ _ _ _ _ j j' J St Do) as D0. assert (Up1 : forall i, i <= len (D.s_resp (jo_or j)) -> upto (D.s_resp (jo_or j')) i = upto (D.s_resp (jo_or j)) i).
    { intros i Li. destruct (step_body _ _ _ _ _ _ St) as (_ & [->|H]); [reflexivity|]. destruct (body_resp _ _ _ H) as (x & ->). exact (upto_more _ _ _ Li). }
    destruct (nth_error (X.p_cs (jo_px j)) 0) as [u0|] eqn:E0.
    + assert (Q : X.u_used u = X.u_used u0 /\ X.u_rd u = X.u_rd u0) by (destruct (X.u_open u0) eqn:O0; [rewrite (closing_keeps _ _ _ _ _ D0 St E0 Eu O0 Op); split; reflexivity|destruct (closed_stays _ _ _ _ D0 St E0 O0) as (v & Ev & [_ A1 A2 _ _ _]); rewrite Eu in Ev; injection Ev as <-; split; assumption]).
      destruct Q as (Q1 & Q2). rewrite Q2 in Er. pose proof (IH _ _ _ D0 eq_refl Er En) as H. rewrite Q1, Up1; [exact H|]. pose proof (pi_read _ _ _ _ (inv j D0)) as Rd. destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [discriminate E0|]. injection E0 as ->.
      unfold Reading in Rd. rewrite Ec in Rd. destruct (re_rds _ _ _ Rd _ _ Er) as (L & _). exact L.
    + exfalso. destruct (step_body _ _ _ _ _ _ St) as ([Q|P1] & _); [rewrite Q in Eu; congruence|]. destruct (body_shadow _ _ _ _ P1) as [(C & _)|(p1 & S & C & _)]; rewrite C in Eu; [congruence|]. destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [|discriminate E0]. clear St IH D0 Do Up1 P1 C.
      destruct S; cbn [X.p_cs] in *; subst; try (destruct k; discriminate Eu); try discriminate Eu. injection Eu as <-. discriminate Op.
Qed.

(** Where the origin stands in a request is known only while the request goes
    on.  When it has ended short, [half] is [None]: the state no longer says
    how far the origin had looked. *)
Lemma half_on s b e : half s = Some (b, e) -> ~ NE.Broken s.
Proof.
  intros H (o & E & L & (x & P & N)). unfold half in H. rewrite E, L in H. unfold taken, scan in H. rewrite P in H. destruct x; try (destruct (match c_ph (D.o_beg o) with PLine _ => _ | _ => _ end); discriminate H); exact (N _ _ _ eq_refl).
Qed.

(** ** What was read is of what was written, on the connection between the two *)
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation jput j := (put (jo_px j) (jo_or j)).
Local Abbreviation jgot j := (got cd1 cd2 (jo_px j) (jo_or j)).
Local Abbreviation jdecided j := (decided cd1 cd2 (jo_px j) (jo_or j)).
Lemma put_asked p s i a : nth_error (asked p) i = Some a -> put p s asking i = Some (X.a_beg a, X.a_beg a + len (X.a_text a), Complete, true).
Proof. unfold asked, put, on_conn. destruct (X.p_cs p) as [|u cs]; [destruct i; discriminate|]. cbn. unfold att_at. intros ->. reflexivity. Qed.
Lemma text_some p a q : MadeOf hostv p a q -> 0 < len (X.a_text a).
Proof. intros [_ (cl & T)]. destruct (IVLife.SentText.text_shape _ _ _ T) as (x & y & E & _). apply (f_equal (@length Z)) in E. unfold ReqLineStep.zs in E. rewrite length_map, !length_app in E. cbn in E. lia. Qed.
Lemma lives_got j i l : Dom j -> nth_error (D.s_lives (jo_or j)) i = Some l -> end_of cd2 l <= len (D.s_got (jo_or j)).
Proof.
  intros Do El. pose proof (body_sends _ _ _ _ _ Ct1 Nh j Do) as [_ _ (z & Ew) _]. destruct Do as (J & Sn). destruct (body_roles _ _ _ _ _ j J) as (R1 & R2). destruct (asked_made _ _ Ct1 Nh _ R1 Sn) as (qs & Fq). pose proof (texts_read _ _ _ Fq) as Os.
  destruct (places_of _ _ _ _ z Ct2 (NB.body_client_run _ _ R2) Os Ew i l El (origin_whole _ _ R2 _ (nth_error_In _ _ El))) as (u & q & _ & _ & [_ I2 _] & Lt). unfold end_of. rewrite I2. lia.
Qed.
Lemma asked_text j i a : Dom j -> nth_error (asked (jo_px j)) i = Some a -> 0 < len (X.a_text a).
Proof. intros Do Ea. destruct (sent_made _ _ _ _ _ (body_sends _ _ _ _ _ Ct1 Nh j Do) Ea) as (q & M). exact (text_some _ _ _ M). Qed.
Lemma lives_kept j i l : Dom j -> nth_error (D.s_lives (jo_or j)) i = Some l -> life_end cd2 l = end_of cd2 l.
Proof. intros (J & _) E. exact (life_whole _ _ (origin_whole _ _ (proj2 (body_roles _ _ _ _ _ j J)) _ (nth_error_In _ _ E))). Qed.
Theorem got_is_put_req j i a z g fin : Dom j -> jgot j asking i = Some (a, z, g, fin) ->
  exists z', jput j asking i = Some (a, z', Complete, fin) /\ a < z /\ z <= z' /\ z <= len (D.s_got (jo_or j)) /\ (g = Complete -> z = z').
Proof.
  intros Do H. cbn [got] in H. unfold req_at in H. destruct (nth_error (D.s_lives (jo_or j)) i) as [l|] eqn:El.
  - rewrite (lives_kept _ _ _ Do El) in H. injection H as <- <- <- <-. destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh j Do) i l El) as (at0 & Ea & [Sb Se _ _]). cbn [jo_px jo_or] in *. exists (X.a_beg at0 + len (X.a_text at0)). rewrite Sb. split; [exact (put_asked _ _ _ _ Ea)|]. pose proof (asked_text _ _ _ Do Ea). pose proof (lives_got _ _ _ Do El). rewrite Se in *. repeat split; auto; lia.
  - destruct (Nat.eqb_spec i (len (D.s_lives (jo_or j)))) as [->|]; [|discriminate H]. destruct (half (jo_or j)) as [(b, e)|] eqn:Hf; [|discriminate H]. injection H as <- <- <- <-.
    destruct (proj1 (body_part_now _ _ _ _ _ Ct1 Ct2 Nh Ex _ Do (half_on _ _ _ Hf)) b e Hf) as (at0 & q & Ea & _ & [Ib Ip It _]). cbn [jo_px jo_or] in *. exists (X.a_beg at0 + len (X.a_text at0)). rewrite Ib in *. split; [exact (put_asked _ _ _ _ Ea)|]. repeat split; try lia; discriminate.
Qed.
Theorem got_is_put_resp j i a z g fin : Dom j -> jgot j answering i = Some (a, z, g, fin) ->
  exists z', jput j answering i = Some (a, z', Complete, fin) /\ a <= z /\ z <= z' /\ z <= used cd1 cd2 (jo_px j) (jo_or j) answering /\ (g = Complete -> z = z').
Proof.
  intros Do H. cbn [got used] in *. unfold on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate H]. unfold rd_at in H. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate H]. cbn [option_map] in H. injection H as <- <- Hg <-.
  destruct (proj2 (body_response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) i r) as (e & Ee & [Sb _ (Fr & Fe) Sn Sg]); [unfold answered; destruct (X.p_cs (jo_px j)); [discriminate Eu|injection Eu as ->; exact Er]|].
  exists (upto (D.s_resp (jo_or j)) (S i)). split; [cbn [put]; unfold resp_at; rewrite Ee; cbn [option_map]; destruct Sg as (_ & _ & -> & _); rewrite Sb, Fr, Fe; reflexivity|]. rewrite Sb.
  destruct (X.r_end r) as [b|] eqn:En.
  - destruct (Sn _ eq_refl) as (-> & _). split; [rewrite (upto_next _ _ _ Ee); lia|]. split; [lia|]. split; [exact (pi_used _ _ _ _ (inv j Do) _ _ Eu _ _ _ Er En)|auto].
  - split; [rewrite <- Sb; exact (rr_began _ (pi_reader _ _ _ _ (inv j Do)) _ _ Eu _ _ Er)|]. split; [exact (half_read _ _ _ _ Do Eu Er En)|]. split; [lia|]. intros ->. destruct (X.u_open u); discriminate Hg.
Qed.

(** ** Where the octets are *)
Theorem sent_up j w : Dom j -> let c := jo_client j in let p := jo_px j in let r := jo_net j in let s := jo_or j in let l := Line (Up 0) w in
  arrived p s l <= brought p r s l /\ brought p r s l <= wrote c p s l /\ wrote c p s l <= gen c p s l.
Proof.
  intros Do c p r s l. destruct (body_order _ _ _ _ _ j (proj1 Do)) as (_ & _ & (y & Ey) & (z0 & Ez) & _). fold p r s in Ey, Ez.
  destruct w; cbn [arrived brought wrote gen l].
  - assert (A : len (D.s_got s) <= len r) by (apply (f_equal (@length Z)) in Ez; rewrite length_app in Ez; unfold D.octz in Ez; rewrite length_map in Ez; lia).
    assert (W : len r <= len (X.up_gives p)) by (rewrite Ey, length_app; lia). unfold X.up_gives, on_conn in *. destruct (X.p_cs p) as [|u cs] eqn:Ec; cbn [nth_error] in *; [cbn in W; lia|].
    destruct (XF.iv_conn _ _ (W.go_inv _ _ (good_of _ Do)) 0 u ltac:(fold p; rewrite Ec; reflexivity)) as ((l0 & a & n & (Ea & Ln & Ew) & _) & _). assert (G : len (X.u_wire u) <= len (XF.whole_of (X.u_att u))) by (rewrite Ew, Ea, XF.whole_app, !length_app, length_firstn; change (XF.whole_of [a]) with (X.a_text a ++ []); rewrite app_nil_r; lia). lia.
  - pose proof (lk_text _ _ _ (lnk j Do)) as T. apply (f_equal (@length _)) in T. rewrite length_app in T. unfold on_conn. fold s in T. destruct (X.p_cs p) as [|u cs] eqn:Ec; cbn [nth_error]; [lia|]. destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & S2 & S3 & _). fold s in S2, S3. lia.
Qed.
Theorem lined_up j w : Dom j -> let c := jo_client j in let p := jo_px j in let r := jo_net j in let s := jo_or j in let l := Line (Up 0) w in
  used cd1 cd2 p s l <= arrived p s l /\ arrived p s l <= brought p r s l /\ brought p r s l <= wrote c p s l /\ wrote c p s l <= gen c p s l.
Proof.
  intros Do c p r s l. split; [|exact (sent_up j w Do)]. destruct w; cbn [used arrived l].
  - unfold req_used. destruct (half s) as [(b, e)|] eqn:Hf.
    + assert (G : jgot j asking (len (D.s_lives s)) = Some (b, e, SoFar, true)) by (cbn [got]; unfold req_at; fold s; rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl, Hf; reflexivity). destruct (got_is_put_req _ _ _ _ _ _ Do G) as (z' & _ & _ & _ & L & _). exact L.
    + destruct (XF.last_split (D.s_lives s)) as [Q|(ls & l0 & Q)]; rewrite Q; [cbn; lia|]. rewrite rev_app_distr. cbn [rev app]. assert (El : nth_error (D.s_lives s) (len ls) = Some l0) by (rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite (lives_kept _ _ _ Do El). exact (lives_got _ _ _ Do El).
  - unfold on_conn. destruct (X.p_cs p) as [|u cs] eqn:Ec; cbn [nth_error]; [lia|]. destruct (body_stages _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs Do Ec) as (S1 & _). exact S1.
Qed.

Theorem consumed_arrived j w q : Dom j -> jsays j (Consumed (Line (Up 0) w) q) -> jsays j (Arrived (Line (Up 0) w) (S q)).
Proof.
  intros Do H. unfold jsays in *. cbn [says] in *. apply in_msg_is in H as (i & a & z & g & fin & G & L). pose proof (lined_up j w Do) as (U & _). cbv zeta in U. destruct w.
  - destruct (got_is_put_req _ _ _ _ _ _ Do G) as (z' & _ & _ & _ & A & _). cbn [arrived]. lia.
  - destruct (got_is_put_resp _ _ _ _ _ _ Do G) as (z' & _ & _ & _ & A & _). lia.
Qed.

(** ** The decision where a message ends *)
Lemma body_one j k u x f c cl m r : Dom j -> nth_error (X.p_cs (jo_px j)) k = Some u -> X.p_tx (jo_px j) = Some x -> X.t_ph x = X.TBody k f c cl -> nth_error (X.u_rd u) m = Some r -> X.r_end r = None -> S m = len (X.u_rd u).
Proof.
  intros Do Eu Et Ph Er En. destruct (XL.cr_on _ _ _ (W.go_runs _ _ (good_of _ Do) _ _ Eu) x Et) as (O1 & _); [rewrite Et; cbn; rewrite Ph; reflexivity|]. unfold XL.On in O1. rewrite Ph in O1.
  destruct O1 as (_ & _ & l & r0 & Q & El & _). rewrite Q in *. rewrite length_app, Nat.add_comm. cbn. destruct (Nat.lt_trichotomy m (len l)) as [L|[L|L]]; [|congruence|].
  - rewrite nth_error_app1 in Er by exact L. destruct (El _ (nth_error_In _ _ Er) En).
  - assert (H : m < len (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia.
Qed.
Theorem decided_right j w i a z : Dom j -> jdecided j (Line (Up 0) w) i = Some (a, z) -> exists fin, jput j (Line (Up 0) w) i = Some (a, z, Complete, fin).
Proof.
  intros Do H. destruct w; cbn [decided] in H.
  - exists true. unfold req_end in H. destruct (nth_error (D.s_lives (jo_or j)) i) as [l|] eqn:El.
    + rewrite (lives_kept _ _ _ Do El) in H. injection H as <- <-. destruct (proj2 (body_request_agree _ _ _ _ _ Ct1 Ct2 Nh j Do) i l El) as (at0 & Ea & [Sb Se _ _]). cbn [jo_px jo_or] in *. rewrite Sb, Se. exact (put_asked _ _ _ _ Ea).
    + destruct (Nat.eqb_spec i (len (D.s_lives (jo_or j)))) as [->|]; [|discriminate H]. destruct (D.s_cur (jo_or j)) as [o|] eqn:Eo; [|discriminate H]. destruct (half (jo_or j)) as [(b, e)|] eqn:Hf; [|discriminate H]. destruct (D.o_hand o) eqn:Ho; [|discriminate H]. cbn [andb] in H. destruct (foreseen (D.o_c o)); [|discriminate H]. injection H as <- <-.
      assert (Lo : D.o_left o = true) by (unfold half in Hf; rewrite Eo in Hf; destruct (D.o_left o); [reflexivity|discriminate Hf]).
      destruct (body_decided_end _ _ _ _ _ Ct1 Ct2 Nh Ex j o b e Do Eo Lo Ho Hf) as (at0 & Ea & -> & P & Q). rewrite (put_asked _ _ _ _ Ea). do 4 f_equal. lia.
  - unfold on_conn in H. destruct (nth_error (X.p_cs (jo_px j)) 0) as [u|] eqn:Eu; [|discriminate H]. unfold rd_end in H. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|discriminate H].
    destruct (proj2 (body_response_agree _ _ _ _ _ Ct1 Ct2 Nh Ex j Do) i r) as (e & Ee & [Sb _ (Fr & Fe) Sn Sg]); [unfold answered; destruct (X.p_cs (jo_px j)); [discriminate Eu|injection Eu as ->; exact Er]|].
    exists true. cbn [put]. unfold resp_at. rewrite Ee. cbn [option_map]. destruct Sg as (_ & _ & -> & _). rewrite Fe. cbn [grade_of]. destruct (X.r_end r) as [b|] eqn:En.
    + destruct (Sn _ eq_refl) as (Q & _). injection H as <- <-. rewrite Sb, Q. reflexivity.
    + destruct (X.p_tx (jo_px j)) as [x|] eqn:Et; [|discriminate H]. destruct (X.t_ph x) as [| |k1 f c cl|] eqn:Ph; try discriminate H. destruct f as [n| |]; try discriminate H. destruct (Nat.eqb_spec k1 0) as [->|]; [|discriminate H]. injection H as <- <-.
      pose proof (body_one _ _ _ _ _ _ _ _ _ Do Eu Et Ph Er En) as Lm. destruct (X.p_cs (jo_px j)) as [|v cs] eqn:Ec; [discriminate Eu|]. injection Eu as ->. pose proof (body_part_response _ _ _ _ _ Ct1 Ct2 Nh Ex j u cs x Do Ec Et) as P. cbv zeta in P. rewrite Ph in P.
      destruct P as (m1 & r1 & e1 & n1 & L1 & _ & _ & _ & _ & _ & _ & _ & [= ->] & N0 & P). assert (m1 = i) as -> by lia. rewrite Sb. do 4 f_equal. lia.
Qed.
(** A reader that has a whole message had decided so. *)
Lemma whole_decided p s l i a z fin : got cd1 cd2 p s l i = Some (a, z, Complete, fin) -> decided cd1 cd2 p s l i = Some (a, z).
Proof.
  assert (Rq : forall cd0 n, req_at cd0 n i = Some (a, z, Complete, fin) -> req_end cd0 n i = Some (a, z)).
  { intros cd0 n H. unfold req_at, req_end in *. destruct (nth_error (D.s_lives n) i) as [l0|]; [congruence|]. destruct (i =? _); [|discriminate H]. destruct (half n) as [(b, e)|]; discriminate H. }
  assert (Rs : forall k, on_conn p k None (fun u => rd_at u i) = Some (a, z, Complete, fin) -> on_conn p k None (fun u => rd_end p k u i) = Some (a, z)).
  { intros k H. unfold on_conn in *. destruct (nth_error (X.p_cs p) k) as [u|]; [|discriminate H]. unfold rd_at, rd_end in *. destruct (nth_error (X.u_rd u) i) as [r|]; [|discriminate H]. cbn [option_map] in H. destruct (X.r_end r); [congruence|]. destruct (X.u_open u); discriminate H. }
  destruct l as [[|[|k]] []]; cbn [got decided]; auto; discriminate.
Qed.
Lemma head_step (j : Jt) p' i a z : Dom j -> Pstep (jo_px j) p' -> (forall x k f c cl u, X.p_tx p' = Some x -> X.t_ph x = X.TBody k f c cl -> nth_error (X.p_cs p') k = Some u -> k = 0 /\ exists n, f = X.FLen n) ->
  on_conn (jo_px j) 0 None (fun u => rd_end (jo_px j) 0 u i) = None -> on_conn p' 0 None (fun u => rd_end p' 0 u i) = Some (a, z) ->
  exists u x ca h d m n, nth_error (X.p_cs (jo_px j)) 0 = Some u /\ X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.THead 0 ca /\ i = len (X.u_rd u) /\ X.read_head (X.there u) = Some h /\ X.decide_head h = Some d /\
    X.method_of (X.p_n (jo_px j)) m /\ X.up_frame (X.is_head m) (X.uh_code h) d = X.FLen n /\ a = X.u_used u /\ z = a + X.uh_len h + Z.to_nat n.
Proof.
  intros Do S Bf' H H'. pose proof (body_first j) as Bf. pose proof (no_hint j) as Nh1. pose proof (W.go_runs _ _ (good_of _ Do)) as R1. pose proof (body_one j 0) as Bo.
  destruct j as [c p r s]. cbn [jo_px] in *.
  assert (Le : forall l e, nth_error l i = None -> nth_error (X.fin_at l e) i = None) by (intros l e Q; apply nth_error_None; rewrite fin_len; apply nth_error_None; exact Q).
  destruct S; unfold on_conn, rd_end in H, H' |- *; cbn [X.p_cs X.p_n X.p_tx] in *; try congruence.
  Ltac here k Hk H H' := let Q := fresh in destruct (Nat.eq_dec 0 k) as [<-|Q]; [rewrite (XF.setn_at _ _ _ _ Hk) in H'; rewrite Hk in H|rewrite XF.setn_off in H' by exact Q].
  all: match goal with Hk : nth_error ?cs ?k = Some _ |- _ => here k Hk H H' | _ => idtac end; cbn [X.emptied X.closed X.asks X.reads X.u_rd X.u_used X.t_ph] in H, H'.
  all: try (destruct (nth_error cs 0) as [u0|]; [|discriminate H']).
  Ltac fin i H H' := match type of H with context [nth_error ?l i] => let r0 := fresh in destruct (nth_error l i) as [r0|]; try discriminate H'; destruct (X.r_end r0); congruence end.
  all: try solve [fin i H H'].
  - (* a new connection has no response *) destruct cs as [|u0 cs]; cbn in H, H'; [destruct i; discriminate H'|]. exfalso. fin i H H'.
  - (* 103 *) destruct (Nh1 _ _ _ _ _ Do H0 eq_refl eq_refl H1 H2).
  - (* the head *) destruct (XL.cr_on _ _ _ (R1 _ _ H0) _ eq_refl eq_refl) as ((_ & _ & Es) & _).
    destruct (nth_error (X.u_rd u) i) as [r0|] eqn:Er.
    { exfalso. destruct (X.r_end r0) eqn:En; [discriminate H|]. exact (Es _ (nth_error_In _ _ Er) En). }
    assert (Li : i = len (X.u_rd u)).
    { apply nth_error_None in Er. destruct (Nat.lt_ge_cases (len (X.u_rd u)) i) as [L|L]; [|lia]. rewrite (proj2 (nth_error_None _ _)) in H' by (rewrite length_app; cbn; lia). discriminate H'. }
    rewrite nth_error_app2, <- Li, Nat.sub_diag in H' by lia. cbn [nth_error X.r_end X.r_beg] in H'.
    assert (Fl : exists n0, f = X.FLen n0 /\ a = X.u_used u /\ z = a + X.uh_len h + Z.to_nat n0).
    { destruct (X.over f) eqn:Ov.
      - destruct f as [n0| |] eqn:Ef; try discriminate Ov. cbn in Ov. apply Z.leb_le in Ov. injection H' as <- <-. exists n0. split; [reflexivity|]. split; [reflexivity|]. lia.
      - destruct (Bf' _ _ _ _ _ _ eq_refl eq_refl (XF.setn_at _ _ _ _ H0)) as (_ & n0 & Ef). clearbody f. subst f. cbn in H'. injection H' as <- <-. exists n0. auto. }
    destruct Fl as (n0 & Ef & Ea & Ez). do 7 eexists. split; [exact H0|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Li|]. split; [exact H1|]. split; [exact H4|]. split; [exists o; split; [exact H5|exact H6]|]. split; [exact Ef|auto].
  - exfalso. match goal with Q : 0 <> k |- _ => pose proof (proj2 (Nat.eqb_neq k 0) (fun E => Q (eq_sym E))) as Kf end. destruct (nth_error (X.u_rd u0) i) as [r0|]; [|discriminate H']. destruct (X.r_end r0); [congruence|]. clearbody f. destruct (X.over f); cbn in H'; [discriminate H'|]. rewrite Kf in H'. destruct f; discriminate H'.
  - (* the body *) exfalso. destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H0) as (_ & n0 & ->). destruct (nth_error (X.u_rd u) i) as [r0|] eqn:Er; [destruct (X.r_end r0); discriminate H|]. destruct (X.over f'); [rewrite (Le _ _ Er) in H'|rewrite Er in H']; discriminate H'.
  - destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H0) as (Q & _). destruct (H3 (eq_sym Q)).
  - destruct (Bf _ _ _ _ _ _ Do eq_refl eq_refl H0) as (_ & n0 & Q). discriminate Q.
Qed.
(** The proxy decides when it reads the head, by the octets of the head that
    are there and the method of its request, and by nothing else. *)
Theorem resp_decided_by_head (j j' : Jt) i a z : Dom j' -> Dom j -> Step j j' -> jdecided j answering i = None -> jdecided j' answering i = Some (a, z) ->
  exists u x ca h d m n, nth_error (X.p_cs (jo_px j)) 0 = Some u /\ X.p_tx (jo_px j) = Some x /\ X.t_ph x = X.THead 0 ca /\ i = len (X.u_rd u) /\ X.read_head (X.there u) = Some h /\ X.decide_head h = Some d /\
    X.method_of (X.p_n (jo_px j)) m /\ X.up_frame (X.is_head m) (X.uh_code h) d = X.FLen n /\ a = X.u_used u /\ z = a + X.uh_len h + Z.to_nat n.
Proof.
  intros Do' Do St H H'. cbn [decided] in *. destruct (step_body _ _ _ _ _ _ St) as ([Q|P] & _); [rewrite Q in H'; congruence|]. destruct (body_shadow _ _ _ _ P) as [(C & T)|(p1 & S & C & T)].
  - unfold on_conn, rd_end in H, H'. rewrite C, T in H'. congruence.
  - pose proof (body_first j') as Bf'. unfold on_conn, rd_end in H'. rewrite C, T in H', Bf'. exact (head_step j p1 i a z Do S (fun x k f c cl u => Bf' x k f c cl u Do') H H').
Qed.
(** The proxy sends no body in chunks, so a handler of the origin knows the
    end. *)
Lemma origin_foresees j o : Dom j -> D.s_cur (jo_or j) = Some o -> D.o_hand o = true -> foreseen (D.o_c o) = true.
Proof.
  intros Do Eo Ho. pose proof (handed_length _ _ (handed_origin _ _ _ _ _ Ct1 Ct2 Nh Ex j o Do Eo Ho) o Eo Ho) as By. unfold D.by_length in By. unfold foreseen. destruct (c_ph (D.o_c o)); auto.
Qed.
(** The origin decides when a handler gets the request. *)
Theorem req_decided_by_hand (j j' : Jt) i a z : Dom j -> Step j j' -> jdecided j asking i = None -> jdecided j' asking i = Some (a, z) ->
  i = len (D.s_lives (jo_or j)) /\ exists o o', D.s_cur (jo_or j) = Some o /\ D.s_cur (jo_or j') = Some o' /\ D.o_hand o = false /\ D.o_hand o' = true /\ exists h k, c_ph (D.o_c o) = PClose h k.
Proof.
  intros Do St H H'. cbn [decided] in *. pose proof (body_part_handed cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j) as Ph. pose proof (fun o => origin_foresees j o Do) as Fo.
  assert (Nc : ~ NB.chunk cd2 (jo_or j) (jo_or j')) by (intros C; destruct (pi_stand _ _ _ _ (inv j Do)) as [R _|(Cl1 & _) _]; [exact (sent_no_chunk _ _ _ _ _ Ct2 (body_sends _ _ _ _ _ Ct1 Nh j Do) R C)|exact (closing_no_chunk _ _ _ C Cl1)]).
  destruct St as [c p r s x Hc|c p r s p' Hp H1 H2|c p r s x Hn|c p r s s' Ho H1]; cbn [jo_or] in *; try congruence. destruct Ho as [[[Sd|h b m r0 A _ _ _]|L|a0 b0 _ _ _ _ _ ->] _|C]; [| | | |destruct (Nc C)].
  4:{ exfalso. unfold req_end, half in *. cbn in H'. congruence. }
  3:{ exfalso. destruct (NR.last_at _ _ _ L) as (_ & o1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & El & _). destruct (NR.last_closing _ _ _ L) as (o2 & E2 & Ho2 & _). unfold req_end in H, H'. rewrite El, E2, Ho2 in H'. cbn [andb] in H'.
    destruct (nth_error (D.s_lives s) i); [congruence|]. destruct (i =? _); [|discriminate H']. destruct (half s') as [(? & ?)|]; discriminate H'. }
  2:{ exfalso. destruct A. subst a0. unfold req_end, half, taken in *. cbn [D.s_lives D.s_cur D.o_left D.o_c D.o_beg D.o_hand D.s_got] in *. congruence. }
  assert (Hd : forall o, D.s_cur s = Some o -> D.o_left o = true -> D.o_hand o = true -> i = len (D.s_lives s) -> False).
  { intros o Eo Lo Ho Q. destruct (Ph o Do Eo Lo Ho) as (a0 & q & b & e & _ & _ & Hf & _). subst i. unfold req_end in H. rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl, Eo, Hf, Ho, (Fo _ Eo Ho) in H. discriminate H. }
  assert (Il : nth_error (D.s_lives s) i = None) by (unfold req_end in H; destruct (nth_error (D.s_lives s) i) as [l0|] eqn:El; [discriminate H|reflexivity]).
  clear Ph Do Fo H1. destruct Sd; cbn [D.s_lives D.s_cur] in *; try (exfalso; unfold req_end, half, taken in H, H'; cbn [D.s_lives D.s_cur D.o_left D.o_c D.o_beg D.o_hand D.s_got D.final] in H, H'; congruence).
  - (* a new request *) exfalso. unfold req_end in H'. cbn [D.s_lives D.s_cur D.o_hand andb] in H'. rewrite Il in H'. destruct (i =? _); [|discriminate H']. destruct (half _) as [(? & ?)|]; discriminate H'.
  - (* its head *) exfalso. unfold req_end in H'. cbn [D.s_lives D.s_cur D.o_hand andb] in H'. rewrite Il in H'. destruct (i =? _); [|discriminate H']. destruct (half _) as [(? & ?)|]; discriminate H'.
  - (* the handler *) unfold req_end in H'. cbn [D.s_lives D.s_cur] in H'. rewrite Il in H'. destruct (Nat.eqb_spec i (len ls)) as [->|]; [|discriminate H']. split; [reflexivity|]. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. do 2 eexists. reflexivity.
  - (* its body *) exfalso. unfold req_end in H'. cbn [D.s_lives D.s_cur] in H'. rewrite Il in H'. destruct (Nat.eqb_spec i (len ls)) as [->|]; [|discriminate H']. exact (Hd _ eq_refl eq_refl eq_refl eq_refl).
  - (* its end *) exfalso. apply (Hd _ eq_refl eq_refl eq_refl). apply nth_error_None in Il. destruct (Nat.eq_dec i (len ls)) as [->|N]; [reflexivity|]. unfold req_end, half in H'. cbn [D.s_lives D.s_cur D.o_left] in H'. rewrite (proj2 (nth_error_None _ _)) in H' by (rewrite length_app; cbn; lia). destruct (i =? _); discriminate H'.
Qed.

(** ** The same, along a history *)
Local Abbreviation History := (jo_hist (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
(** The domain is asked of the last state only. *)
Lemma hist_later h M : History h M -> forall i k, i <= k -> k <= M -> body_later cd1 cd2 hostv Cl (h i) (h k).
Proof. intros [_ H] i k L. induction L as [|k L IH]; intros K; [apply BL0|]. eapply BLS; [apply IH; lia|apply H; lia]. Qed.
Theorem hist_dom h M : History h M -> Dom (h M) -> forall k, k <= M -> Dom (h k).
Proof. intros H Do k K. exact (body_domain_all _ _ _ _ _ _ _ (hist_run _ _ _ _ _ _ H k K) (hist_later h M H k M K (le_n M)) Do). Qed.
Lemma hist_step h M : History h M -> forall k, k < M -> Step (h k) (h (S k)).
Proof. intros [_ H]. exact H. Qed.
(** What was once so. *)
Definition Fact (h : nat -> Jt) (M : nat) (f : cfact) : Prop := Known jsays h M f.
Theorem lasting_along h M f i k : History h M -> Dom (h M) -> Lasting f = true -> i <= k -> k <= M -> jsays (h i) f -> jsays (h k) f.
Proof. intros H Do La L. induction L as [|k L IH]; intros K X; [exact X|]. apply (says_grows (h k)); [apply (hist_dom h M H Do); lia|apply (hist_step h M H); lia|exact La|apply IH; [lia|exact X]]. Qed.
Theorem fact_now h M f : History h M -> Dom (h M) -> Lasting f = true -> (Fact h M f <-> jsays (h M) f).
Proof. intros H Do La. split; [intros (k & K & X); exact (lasting_along h M f k M H Do La K (le_n M) X)|intros X; exists M; auto]. Qed.
(** A longer history keeps each fact, and its first moment. *)
Theorem fact_kept h h' M N f : Same h h' M -> M <= N -> Fact h M f -> Fact h' N f.
Proof. apply known_kept. Qed.
Theorem fact_moment h M f : Fact h M f -> exists k, k <= M /\ Since jsays h k f /\ (forall k', Since jsays h k' f -> k' = k) /\ forall h' N, Same h h' M -> M <= N -> Since jsays h' k f.
Proof.
  intros X. destruct (since_some jsays h M f (fun s => says_dec _ _ _ _ _ _ f) X) as (k & K & S). exists k. split; [exact K|]. split; [exact S|]. split; [intros k' S'; exact (since_one _ _ _ _ _ S' S)|]. intros h' N E L. exact (since_same _ _ _ M _ _ E K S).
Qed.
(** An octet that was taken as part of a message has its five moments, in
    this order. *)
Theorem octet_moments h M w q : History h M -> Dom (h M) -> let l := Line (Up 0) w in Fact h M (Consumed l q) ->
  exists g wr d a c, g <= wr /\ wr <= d /\ d <= a /\ a <= c /\ c <= M /\ Since jsays h g (Generated l (S q)) /\ Since jsays h wr (Written l (S q)) /\ Since jsays h d (Delivered l (S q)) /\ Since jsays h a (Arrived l (S q)) /\ Since jsays h c (Consumed l q).
Proof.
  intros H Do l X. assert (Ln : forall k, k <= M -> let j := h k in arrived (jo_px j) (jo_or j) l <= brought (jo_px j) (jo_net j) (jo_or j) l /\
    brought (jo_px j) (jo_net j) (jo_or j) l <= wrote (jo_client j) (jo_px j) (jo_or j) l /\ wrote (jo_client j) (jo_px j) (jo_or j) l <= gen (jo_client j) (jo_px j) (jo_or j) l) by (intros k K; exact (sent_up (h k) w (hist_dom h M H Do k K))).
  assert (Nx : forall f g k, k <= M -> Since jsays h k f -> (forall i, i <= M -> jsays (h i) f -> jsays (h i) g) -> exists k', k' <= k /\ Since jsays h k' g).
  { intros f g k K S I. destruct (since_some jsays h k g (fun s => says_dec _ _ _ _ _ _ g)) as (k' & K' & S'); [exists k; split; [lia|exact (I k K (proj1 S))]|]. eauto. }
  destruct (fact_moment _ _ _ X) as (c & Kc & Sc & _).
  destruct (Nx _ (Arrived l (S q)) c Kc Sc) as (a & Ka & Sa); [intros i I C; exact (consumed_arrived (h i) w q (hist_dom h M H Do i I) C)|].
  destruct (Nx _ (Delivered l (S q)) a ltac:(lia) Sa) as (d & Kd & Sd); [intros i I; unfold jsays; cbn [says]; pose proof (Ln i I); cbv zeta in *; lia|].
  destruct (Nx _ (Written l (S q)) d ltac:(lia) Sd) as (wr & Kw & Sw); [intros i I; unfold jsays; cbn [says]; pose proof (Ln i I); cbv zeta in *; lia|].
  destruct (Nx _ (Generated l (S q)) wr ltac:(lia) Sw) as (g & Kg & Sg); [intros i I; unfold jsays; cbn [says]; pose proof (Ln i I); cbv zeta in *; lia|].
  exists g, wr, d, a, c. do 5 (split; [assumption|]). auto 10.
Qed.
(** The end of a message was decided at one moment; no other end was ever
    held; it is the writer's; and the message was whole for its reader not
    before that. *)
Theorem decided_moment h M w i a z fin : History h M -> Dom (h M) -> let l := Line (Up 0) w in Fact h M (Got l i a z Complete fin) ->
  exists kd kc, kd <= kc /\ kc <= M /\ Since jsays h kd (Decided l i a z) /\ Since jsays h kc (Got l i a z Complete fin) /\ jsays (h M) (Put l i a z Complete true) /\ (forall k a' z', k <= M -> jsays (h k) (Decided l i a' z') -> a' = a /\ z' = z).
Proof.
  intros H Do l X. destruct (fact_moment _ _ _ X) as (kc & Kc & Sc & _). assert (D0 : jsays (h kc) (Decided l i a z)) by exact (whole_decided _ _ _ _ _ _ _ (proj1 Sc)).
  destruct (since_some jsays h kc (Decided l i a z) (fun s => says_dec _ _ _ _ _ _ _)) as (kd & Kd & Sd); [exists kc; auto|]. exists kd, kc. split; [exact Kd|]. split; [exact Kc|]. split; [exact Sd|]. split; [exact Sc|].
  assert (Pt : forall k a' z', k <= M -> jsays (h k) (Decided l i a' z') -> jsays (h M) (Put l i a' z' Complete true)).
  { intros k a' z' K Y. destruct (decided_right _ _ _ _ _ (hist_dom h M H Do k K) Y) as (fin' & P). assert (fin' = true) as ->.
    { clear - P Ct1 Ct2 Nh Ex Do H K. pose proof (hist_dom h M H Do k K) as Dk. destruct w; cbn [put] in P.
      - unfold on_conn in P. destruct (nth_error (X.p_cs _) 0); [|discriminate P]. unfold att_at in P. destruct (nth_error _ i); [|discriminate P]. injection P as _ _ <-. reflexivity.
      - unfold resp_at in P. destruct (nth_error (D.s_resp (jo_or (h k))) i) as [e|] eqn:Ee; [|discriminate P]. injection P as _ _ _ <-. destruct (body_gave _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ Dk Ee) as (_ & F & _). exact F. }
    apply (lasting_along h M _ k M H Do); [reflexivity|exact K|apply le_n|exact P]. }
  pose proof (Pt kc a z Kc D0) as P0. split; [exact P0|]. intros k a' z' K Y. pose proof (Pt k a' z' K Y) as P1. unfold jsays in P0, P1. cbn [says] in P0, P1. rewrite P0 in P1. injection P1 as -> ->. auto.
Qed.
End PAIR.
