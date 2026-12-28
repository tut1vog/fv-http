(** * IV805, IV807 to IV809, IV811 to IV820: the fields of nginx that decide on
      the connection, and what became of each octet of a body

    [ctl] holds the fields that [ngx_http_finalize_connection] and the two
    readers of a body look at: [r->main->count], the call that the handler
    made for the body, [discard_body], [reading_body], an error of [recv],
    and which calls of [ngx_http_finalize_request] are still to come.  [xstep]
    runs them beside [NgxEarly].  It is a model read from the C code
    (nginx 1.31.10); there is no C contract for it.

    Three ends are kept apart: the response is out ([o_sent], nothing left in
    the output); the request is finished ([k_end]); the connection goes on to
    another request ([XKeep]).

    [fev] is the record of the octets: read from the kernel, taken for a
    request (and by which call: processed or discarded), read and dropped with
    no request, the connection kept, the connection closed.  The places of
    [FTook] and [FCame] are places in the buffer of the request object
    ([stands]); those of [FLost] are places on the connection.  [NgxOctets]
    gives the one from the other.  Nothing is recorded for an octet of which
    the program did nothing: that it is pending is not an event.

    [FLost] (IV845): the octets that the lingering close reads into a buffer
    of its own.  Such a read begins where the reads of the connection ended,
    so its first place is given by the state ([read_to]), and there is none
    after a terminal [recv] or after the close.  That the octets were there
    is asked where the connection is known ([HccEarly.ENgx]).

    - [fate_past]: each octet of the body of a finished request was taken for
      that request, once, and all of them by the same call;
    - [fate_open]: for the request at hand the octets in front of the reader
      were taken, and those from there on were not.  This holds in a closed
      state too: they are then neither processed nor discarded, and the
      record says no more ([shut_stays]);
    - [reuse_done]: where the connection goes on, the body was at its end,
      the response was out, and each octet of the body was taken;
    - [no_reuse_early]: so not from a state with [early].

    Premises.  [duty] (IV-O419): a handler calls the reader or the discarder
    before it finalizes the request.  It is a contract for the paths that were
    read in the source, not a theorem about each handler that nginx has.
    [k_gone] stands for two things.  IV-O420a, of the connection: after a
    [recv] that gave 0, or an error that nginx takes for terminal, no octet
    comes any more.  NGX_AGAIN is not such a result.  IV-O420b, of nginx: a
    connection whose input ended so is not used for another request
    ([k_gone k = false] in [XKeep] and [XRaw]).  In the source,
    [ngx_http_finalize_connection] closes on [read->eof]; it does not look at
    [c->error], and may set the connection to keepalive then.  Such a
    connection is closed at its next read, and by IV-O420a no request can
    begin on it.
    None of these says that a body was read, or whose a response is.  With
    [duty = false] the step [XRaw] exists: the connection goes on, and the
    buffer that is handed to the next request holds the body that was not
    processed ([HccEarlyWit.no_duty]).  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxLateRun NgxEarly.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The fields that decide on the connection *)
Inductive how := Processed | Discarded.
Inductive called := NotCalled | Inside (h : how) | Back (h : how).
Record ctl := Ctl { k_cnt : nat; k_call : called; k_disc : bool; k_read : bool; k_gone : bool; k_resp : bool; k_open : bool; k_end : bool; k_ling : bool }.
Definition c0 : ctl := Ctl 0 NotCalled false false false false false false false.
Definition c1 : ctl := Ctl 1 NotCalled false false false true false false false.
Definition with_call (k : ctl) (c : called) : ctl := Ctl (k_cnt k) c (k_disc k) (k_read k) (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k).
Definition came_back (c : called) : called := match c with Inside h => Back h | _ => c end.
(** The body is at its end. *)
Definition ended (k : ctl) : ctl := Ctl (k_cnt k) (came_back (k_call k)) false false (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k).
(** NGX_AGAIN: the call comes back, and the body is read on later. *)
Definition again_drop (k : ctl) : ctl := Ctl (S (k_cnt k)) (Back Discarded) true (k_read k) (k_gone k) (k_resp k) true (k_end k) (k_ling k).
Definition again_read (k : ctl) : ctl := Ctl (k_cnt k) (Back Processed) (k_disc k) true (k_gone k) (k_resp k) (k_open k) (k_end k) (k_ling k).
(** [recv] gave 0 or an error. *)
Definition gone (k : ctl) : ctl := Ctl (k_cnt k) (came_back (k_call k)) false (k_read k) true (k_resp k) (k_open k) (k_end k) (k_ling k).
(** [ngx_http_finalize_connection]: with a count other than 1 it is only
    counted down. *)
Definition final (k : ctl) (resp open : bool) : ctl :=
  if k_cnt k =? 1 then Ctl 1 (k_call k) (k_disc k) (k_read k) (k_gone k) resp open true (k_ling k) else Ctl (pred (k_cnt k)) (k_call k) (k_disc k) (k_read k) (k_gone k) resp open (k_end k) (k_ling k).
Definition lingers (k : ctl) : ctl := Ctl (k_cnt k) (k_call k) (k_disc k) (k_read k) (k_gone k) (k_resp k) (k_open k) (k_end k) true.
(** A reader of the body may be called: [recv] did not end the input, and the
    lingering close has not put its own handler in place of the reader. *)
Definition at_work (k : ctl) : Prop := (k_gone k = false /\ k_ling k = false) /\ ((exists h, k_call k = Inside h) \/ k_disc k = true \/ k_read k = true).
Definition kind (k : ctl) : how := match k_call k with Inside h | Back h => h | NotCalled => Discarded end.

(** ** Records of the octets of a body: places on the connection *)
Inductive fev :=
| FTook (n : nat) (h : how) (a b : Z)      (* the filter took them, for request number [n] *)
| FCame (a b : Z)                          (* read from the kernel *)
| FLost (a b : Z)                          (* read by the lingering close, and dropped: places on the connection *)
| FKept (n : nat)                          (* the connection goes on behind request [n] *)
| FShut.                                   (* the connection is closed *)
Definition losts (F : list fev) : list (Z * Z) := flat_map (fun e => match e with FLost a b => [(a, b)] | _ => [] end) F.
Definition lost (F : list fev) : Z := fold_right (fun p z => (snd p - fst p + z)%Z) 0%Z (losts F).
Definition tooks (n : nat) (F : list fev) : list (how * (Z * Z)) := flat_map (fun e => match e with FTook m h a b => if m =? n then [(h, (a, b))] else [] | _ => [] end) F.
Fixpoint Tile (h : how) (a : Z) (l : list (how * (Z * Z))) (z : Z) : Prop := match l with [] => a = z | (h', (p, q)) :: l' => h' = h /\ p = a /\ (p < q)%Z /\ Tile h q l' z end.
Definition came (a b : Z) : list fev := if (a <? b)%Z then [FCame a b] else [].
Definition took (n : nat) (h : how) (a b : Z) : list fev := if (a <? b)%Z then [FTook n h a b] else [].
Lemma tile_snoc h l : forall a z q, Tile h a l z -> (z < q)%Z -> Tile h a (l ++ [(h, (z, q))]) q.
Proof. induction l as [|(h', (p, p')) l IH]; intros a z q T L; cbn in *; [subst; auto|]. destruct T as (-> & -> & Lt & T). auto 6. Qed.
Lemma tile_le h l : forall a z, Tile h a l z -> (a <= z)%Z.
Proof. induction l as [|(h', (p, p')) l IH]; intros a z T; cbn in *; [lia|]. destruct T as (_ & -> & Lt & T). apply IH in T. lia. Qed.
(** Each place is in one of them. *)
Lemma tile_at h l : forall a z q, Tile h a l z -> (a <= q < z)%Z -> exists p p', In (h, (p, p')) l /\ (p <= q < p')%Z.
Proof.
  induction l as [|(h', (p, p')) l IH]; intros a z q T L; cbn in *; [lia|]. destruct T as (-> & -> & Lt & T). destruct (Z.lt_ge_cases q p') as [Q|Q]; [exists a, p'; split; [auto|lia]|].
  destruct (IH p' z q T ltac:(lia)) as (b & b' & I & B). eauto.
Qed.
Lemma tile_in h l : forall a z h' p p', Tile h a l z -> In (h', (p, p')) l -> h' = h /\ (a <= p)%Z /\ (p' <= z)%Z.
Proof.
  induction l as [|(h0, (p0, p1)) l IH]; intros a z h' p p' T I; [destruct I|]. cbn [Tile] in T. destruct T as (-> & -> & Lt & T). destruct I as [I|I]; [injection I as <- <- <-; pose proof (tile_le _ _ _ _ T); split; [reflexivity|lia]|].
  destruct (IH _ _ _ _ _ T I) as (E & A & B). split; [exact E|lia].
Qed.
Lemma tooks_app n a b : tooks n (a ++ b) = tooks n a ++ tooks n b. Proof. apply flat_map_app. Qed.
Lemma tooks_came n a b : tooks n (came a b) = []. Proof. unfold came. destruct (_ <? _)%Z; reflexivity. Qed.
Lemma tooks_other n m h a b : m <> n -> tooks n (took m h a b) = []. Proof. intros N. unfold took. destruct (_ <? _)%Z; [|reflexivity]. cbn. apply Nat.eqb_neq in N. rewrite N. reflexivity. Qed.

(** Where the reader of a body stands, and where the body ends. *)
Definition stands (s : cst) : Z := match c_ph s with PLen c => (BSC.l_d c + BSC.l_p c)%Z | PEnd (EAcc _ p _) => p | PClose h k => (HSC.h_d h + (k + 1))%Z | _ => 0%Z end.
Definition to_come (s : cst) : Z := match c_ph s with PLen c => BSC.l_rest c | _ => 0%Z end.
Definition by_length (s : cst) : Prop := match c_ph s with PLen _ | PEnd (EAcc _ _ _) => True | _ => False end.

Section RUN.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z).
Variable Expects : cst -> Prop.
Variable duty : bool.
Local Abbreviation Estep := (estep C V Call Disp PCall KR IR BR CR K0).
Local Abbreviation Elog := (elog C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Step := (CStep C V Call Disp PCall KR).

(** One step of [NgxEarly.elog]. *)
Inductive i1 : ist -> list tev -> ist -> list tev -> Prop :=
| I1Base j j' t w x E : Estep j j' -> j_wire j' = j_wire j ++ x -> i1 (I j t w) E (I j' (match j_cur j with None => false | Some _ => t end) (w ++ x)) (E ++ head_of j j')
| I1Hundred j w o E : j_cur j = Some o -> j_over j = false -> o_hand o = true -> o_sent o = false -> Expects (o_req o) -> i1 (I j false w) E (I j true (w ++ s100)) (E ++ [Tev (now j) false s100]).
Lemma i1_log i E i' E' : Elog i E -> i1 i E i' E' -> Elog i' E'.
Proof. intros R S. destruct S; [eapply ELBase; eassumption|eapply EL100; eassumption]. Qed.

Record xst := X { x_i : ist; x_e : list tev; x_k : ctl; x_f : list fev }.
Definition x_j (x : xst) : jst := i_j (x_i x).
(** How far the connection was read: for the requests, and then by the
    lingering close. *)
Definition read_to (x : xst) : Z := (Z.of_nat (length (j_got (x_j x))) + lost (x_f x))%Z.
Definition x0 : xst := X i0 [] c0 [].
(** The object at hand, with the same request and the body where it was. *)
Definition still (j j' : jst) : Prop := exists o o', j_cur j = Some o /\ j_cur j' = Some o' /\ o_req o' = o_req o /\ o_hand o' = o_hand o /\ o_left o' = o_left o /\ o_at o' = o_at o /\ j_lives j' = j_lives j /\ j_got j' = j_got j /\ j_over j' = false.
(** The caller works on the object at hand. *)
Definition moves (j j' : jst) (s s' : cst) : Prop := exists o o', j_cur j = Some o /\ j_cur j' = Some o' /\ o_req o = s /\ o_req o' = s' /\ o_hand o = true /\ o_hand o' = true /\ o_left o = true /\ o_left o' = true /\ o_at o' = o_at o /\ j_lives j' = j_lives j /\ j_over j' = false.
Definition handed (j : jst) : bool := match j_cur j with Some o => o_hand o | None => false end.

Inductive xstep : xst -> xst -> Prop :=
(* up to ngx_http_handler, and that call *)
| XHead i E i' E' f : i1 i E i' E' -> j_cur (i_j i') <> None -> handed (i_j i') = false -> j_over (i_j i') = false -> xstep (X i E c0 f) (X i' E' c0 f)
| XHandler i E i' E' f : i1 i E i' E' -> handed (i_j i) = false -> handed (i_j i') = true -> j_over (i_j i') = false -> (forall o, j_cur (i_j i') = Some o -> by_length (o_req o)) -> xstep (X i E c0 f) (X i' E' c1 f)
(* the handler: it calls the reader or the discarder, once *)
| XCall i E k f h : handed (i_j i) = true -> j_over (i_j i) = false -> k_call k = NotCalled -> k_resp k = true -> xstep (X i E k f) (X i E (with_call k (Inside h)) f)
(* the response, the output, "100 Continue", r->keepalive = 0 *)
| XStay i E i' E' k f : i1 i E i' E' -> handed (i_j i) = true -> still (i_j i) (i_j i') -> xstep (X i E k f) (X i' E' k f)
(* octets of the body *)
| XBody i E i' E' k f s s' : i1 i E i' E' -> moves (i_j i) (i_j i') s s' -> by_length s -> by_length s' -> at_work k ->
    xstep (X i E k f) (X i' E' k (f ++ came (Z.of_nat (length (got (c_ph s)))) (Z.of_nat (length (got (c_ph s')))) ++ took (length (j_lives (i_j i))) (kind k) (stands s) (stands s')))
(* the reader sees the end of the body *)
| XEnd i E i' E' k f o o' : i1 i E i' E' -> j_cur (i_j i) = Some o -> j_cur (i_j i') = Some o' -> o_left o = true -> o_left o' = false -> at_work k -> xstep (X i E k f) (X i' E' (ended k) f)
(* NGX_AGAIN *)
| XDropAgain i E k f o : j_cur (i_j i) = Some o -> (0 < to_come (o_req o))%Z -> k_call k = Inside Discarded -> xstep (X i E k f) (X i E (again_drop k) f)
| XReadAgain i E k f o : j_cur (i_j i) = Some o -> (0 < to_come (o_req o))%Z -> k_call k = Inside Processed -> xstep (X i E k f) (X i E (again_read k) f)
(* recv: 0 or an error *)
| XGone i E k f : handed (i_j i) = true -> at_work k -> xstep (X i E k f) (X i E (gone k) f)
(* ngx_http_finalize_connection, when the response is out *)
| XFinResp i E k f o : j_cur (i_j i) = Some o -> j_over (i_j i) = false -> o_sent o = true -> o_rest o = [] -> j_out (i_j i) = [] -> k_resp k = true -> (forall h, k_call k <> Inside h) -> (duty = true -> k_call k <> NotCalled) ->
    xstep (X i E k f) (X i E (final k false (k_open k)) f)
(* and from the handler of a discarded body *)
| XFinDrop i E k f : handed (i_j i) = true -> k_open k = true -> k_disc k = false -> xstep (X i E k f) (X i E (final k (k_resp k) false) f)
(* its last part: keepalive; neither the body nor its length is looked at *)
| XKeep i E i' E' k f o : i1 i E i' E' -> j_cur (i_j i) = Some o -> j_cur (i_j i') = None -> k_end k = true -> k_gone k = false -> k_read k = false -> o_keep o = true -> k_ling k = false ->
    xstep (X i E k f) (X i' E' c0 (f ++ [FKept (pred (length (j_lives (i_j i))))]))
| XRaw a s bg s0 tb nx g w ls t wi E k f x : k_end k = true -> k_gone k = false -> k_read k = false -> SH.hd_next (SE.kp_hand x) = skipn (Z.to_nat (stands s)) (got (c_ph s)) -> k_ling k = false ->
    xstep (X (I (J (Some (Obj a s true true true [] true bg (Some s0) tb)) nx [] false g w ls) t wi) E k f) (X (I (J None (Some x) [] false g w ls) t wi) E c0 (f ++ [FKept (length ls)]))
(* the other ways *)
| XLinger i E k f : k_end k = true -> xstep (X i E k f) (X i E (lingers k) f)
| XLost i E k f a b : k_ling k = true -> (a < b)%Z -> a = read_to (X i E k f) -> k_gone k = false -> j_over (i_j i) = false -> xstep (X i E k f) (X i E k (f ++ [FLost a b]))
| XShut i E i' E' k f : i1 i E i' E' -> j_over (i_j i') = true -> xstep (X i E k f) (X i' E' k (f ++ [FShut])).
Inductive xrun : xst -> Prop :=
| XR0 : xrun x0
| XRS x x' : xrun x -> xstep x x' -> xrun x'.

(** ** What the steps are *)
Lemma i1_cur i E i' E' o o' : i1 i E i' E' -> j_cur (i_j i) = Some o -> j_cur (i_j i') = Some o' -> o_hand o = true -> o_left o = true ->
  (o_left o' = true /\ o_hand o' = true /\ o_at o' = o_at o /\ j_lives (i_j i') = j_lives (i_j i) /\ (o_req o' = o_req o \/ Step (o_req o) (o_req o'))) \/
  (o_left o' = false /\ o_hand o' = true /\ o_at o' = o_at o /\ o_req o' = o_req o /\ accepted (o_req o) /\ exists s0 g, o_at o = Some s0 /\ j_lives (i_j i') = j_lives (i_j i) ++ [Life (o_beg o) s0 (o_req o) (o_tb o) g]).
Proof.
  intros S Eo Eo' Oh Ol. destruct S as [j j' t w x E S _|j w o1 E _ _ _ _ _]; cbn [i_j] in *; [|left; rewrite Eo in Eo'; injection Eo' as <-; auto 6].
  destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_cur j_lives] in *; try discriminate Eo; try discriminate Eo'; try injection Eo as <-; try injection Eo' as <-; cbn [o_req o_hand o_left o_at o_beg o_tb] in *; try discriminate; subst; auto 8.
  - right. repeat (split; [reflexivity||assumption|]). eauto.
  - injection Eo' as <-. auto 8.
  - injection Eo' as <-. auto 8.
Qed.
Lemma body_step s s' : Step s s' -> by_length s -> by_length s' -> (0 <= to_come s)%Z -> (stands s <= stands s' /\ stands s' + to_come s' = stands s + to_come s /\ 0 <= to_come s')%Z.
Proof.
  intros X B B' P. unfold by_length, stands, to_come in *. destruct X; cbn [c_ph] in *; try contradiction.
  - inversion H; subst; cbn [BSC.l_d BSC.l_p BSC.l_rest] in *; lia.
  - lia.
Qed.
Lemma tooks_took n h a b : (a <= b)%Z -> tooks n (took n h a b) = [] /\ a = b \/ tooks n (took n h a b) = [(h, (a, b))] /\ (a < b)%Z.
Proof. intros L. unfold took. destruct (a <? b)%Z eqn:Q; [right|left]; [apply Z.ltb_lt in Q|apply Z.ltb_ge in Q]; cbn; rewrite ?Nat.eqb_refl; split; try reflexivity; lia. Qed.
End RUN.

Section OF.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Elog := (elog C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Klog := (klog C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation One := (i1 C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xstep := (xstep C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xrun := (xrun C V Call Disp PCall KR IR BR CR K0 Expects).

Definition b2n (b : bool) : nat := if b then 1 else 0.
(** What the fields of the program say of each other, and of the body. *)
Record Fields (o : obj) (k : ctl) : Prop := mkFields {
  fi_cnt : if k_end k then k_resp k = false /\ k_open k = false else k_cnt k = b2n (k_resp k) + b2n (k_open k) /\ (k_resp k = true \/ k_open k = true);
  fi_disc : k_disc k = true -> k_open k = true /\ k_call k = Back Discarded;
  fi_read : k_read k = true -> k_call k = Back Processed;
  fi_resp : k_resp k = false -> exists h, k_call k = Back h;
  fi_new : (forall h, k_call k <> Back h) -> k_open k = false;
  fi_back : forall h, k_call k = Back h -> k_disc k = false -> k_read k = false -> k_gone k = false -> o_left o = false }.
Definition FInv (x : xst) : Prop := match j_cur (x_j x) with Some o => if o_hand o then Fields o (x_k x) else x_k x = c0 | None => x_k x = c0 end.
Lemma fields_ext o o' k : o_left o' = o_left o -> Fields o k -> Fields o' k.
Proof. intros E [A1 A2 A3 A4 A5 A6]. split; auto. rewrite E. exact A6. Qed.
Lemma final_fields o k a b : Fields o k -> (k_resp k = true /\ a = false /\ b = k_open k /\ (exists h, k_call k = Back h)) \/ (k_open k = true /\ k_disc k = false /\ a = k_resp k /\ b = false) -> Fields o (final k a b).
Proof.
  intros [A1 A2 A3 A4 A5 A6] H. unfold final. destruct (k_cnt k =? 1) eqn:Q; [apply Nat.eqb_eq in Q|apply Nat.eqb_neq in Q].
  - split; cbn; auto.
    + destruct (k_end k); [destruct A1 as (A1 & A1'); destruct H as [(H & _)|(H & _)]; congruence|]. destruct A1 as (A1 & _). rewrite Q in A1. destruct H as [(H & -> & -> & _)|(H & _ & -> & ->)]; rewrite H in A1; [destruct (k_open k)|destruct (k_resp k)]; cbn in A1; try lia; auto.
    + intros D. destruct (A2 D) as (O & Cl). split; [|exact Cl]. destruct H as [(_ & _ & -> & _)|(_ & D' & _)]; [exact O|congruence].
    + intros R. destruct H as [(_ & _ & _ & X)|(_ & _ & -> & _)]; auto.
    + intros N. destruct H as [(_ & _ & -> & _)|(_ & _ & _ & ->)]; auto.
  - split; cbn; auto.
    + destruct (k_end k); [destruct A1 as (A1 & A1'); destruct H as [(H & _)|(H & _)]; congruence|]. destruct A1 as (A1 & _). destruct H as [(H & -> & -> & _)|(H & _ & -> & ->)]; rewrite H in A1; [destruct (k_open k)|destruct (k_resp k)]; cbn in *; try lia; auto; split; auto; lia.
    + intros D. destruct (A2 D) as (O & Cl). split; [|exact Cl]. destruct H as [(_ & _ & -> & _)|(_ & D' & _)]; [exact O|congruence].
    + intros R. destruct H as [(_ & _ & _ & X)|(_ & _ & -> & _)]; auto.
    + intros N. destruct H as [(_ & _ & -> & _)|(_ & _ & _ & ->)]; auto.
Qed.
Lemma keep_left o k : Fields o k -> k_end k = true -> k_gone k = false -> k_read k = false -> o_left o = false.
Proof.
  intros [A1 A2 A3 A4 A5 A6] E G R. rewrite E in A1. destruct A1 as (A1 & A1'). destruct (A4 A1) as (h & Ch). apply (A6 h Ch); auto. destruct (k_disc k); [|reflexivity]. destruct (A2 eq_refl). congruence.
Qed.
Lemma handed_is j : handed j = true -> exists o, j_cur j = Some o /\ o_hand o = true.
Proof. unfold handed. destruct (j_cur j) as [o|]; [eauto|discriminate]. Qed.
Lemma one_over i E i' E' : One i E i' E' -> j_over (i_j i) = false.
Proof. intros S. destruct S as [j j' t w x E S _|]; [|assumption]. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; reflexivity. Qed.
Theorem fields x : Xrun true x -> Elog (x_i x) (x_e x) /\ FInv x.
Proof.
  induction 1 as [|x x' R (L & I) S]; [split; [constructor|reflexivity]|]. destruct S; cbn [x_i x_e] in *; unfold FInv, x_j in *; cbn [x_i x_k] in *.
  - split; [eapply i1_log; eassumption|]. unfold handed in *. destruct (j_cur (i_j i')) as [o|]; [|congruence]. rewrite H1. reflexivity.
  - split; [eapply i1_log; eassumption|]. destruct (handed_is _ H1) as (o & -> & ->). split; cbn; auto; try discriminate.
  - split; [exact L|]. destruct (handed_is _ H) as (o & Eo & Ho). rewrite Eo, Ho in *. destruct I as [A1 A2 A3 A4 A5 A6]. split; cbn; auto; try discriminate.
    + intros D. destruct (A2 D). congruence.
    + intros D. rewrite (A3 D) in H1. discriminate.
    + congruence.
    + intros _. apply A5. congruence.
  - split; [eapply i1_log; eassumption|]. destruct H1 as (o & o' & Eo & Eo' & _ & Eh & El & _). unfold handed in H0. rewrite Eo in *. rewrite Eo', Eh, H0 in *. exact (fields_ext _ _ _ El I).
  - split; [eapply i1_log; eassumption|]. destruct H0 as (o & o' & Eo & Eo' & _ & _ & Eh & Eh' & El & El' & _). rewrite Eo, Eh in I. rewrite Eo', Eh'. exact (fields_ext o o' _ ltac:(congruence) I).
  - split; [eapply i1_log; eassumption|]. rewrite H0 in I. assert (Ho : o_hand o = true) by (destruct (o_hand o) eqn:Ho; [reflexivity|]; subst k; destruct H4 as (_ & [(h & Q)|[Q|Q]]); discriminate Q).
    rewrite Ho in I. destruct (i1_cur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 Ho H2) as [(Q & _)|(_ & Ho' & _)]; [congruence|]. rewrite H1, Ho'. destruct I as [A1 A2 A3 A4 A5 A6]. split; cbn; auto; try discriminate.
    + intros Rf. destruct (A4 Rf) as (h & ->). exists h. reflexivity.
    + intros N. apply A5. intros h Q. rewrite Q in N. exact (N h eq_refl).
  - split; [exact L|]. rewrite H in *. destruct (o_hand o) eqn:Ho; [|subst k; discriminate H1]. destruct I as [A1 A2 A3 A4 A5 A6]. assert (Op : k_open k = false) by (apply A5; congruence). assert (Rs : k_resp k = true) by (destruct (k_resp k); [reflexivity|destruct (A4 eq_refl); congruence]).
    split; cbn; auto; try discriminate.
    + destruct (k_end k); [destruct A1; congruence|]. destruct A1 as (A1 & _). rewrite Op, Rs in A1. rewrite Rs. cbn in *. split; [lia|auto].
    + intros Q. rewrite (A3 Q) in H1. discriminate H1.
    + intros _. eauto.
    + intros N. destruct (N Discarded eq_refl).
  - split; [exact L|]. rewrite H in *. destruct (o_hand o) eqn:Ho; [|subst k; discriminate H1]. destruct I as [A1 A2 A3 A4 A5 A6]. split; cbn; auto; try discriminate.
    + intros Q. destruct (A2 Q). congruence.
    + intros _. eauto.
    + intros N. destruct (N Processed eq_refl).
  - split; [exact L|]. destruct (handed_is _ H) as (o & Eo & Ho). rewrite Eo, Ho in *. destruct I as [A1 A2 A3 A4 A5 A6]. split; cbn; auto; try discriminate.
    + intros Q. rewrite (A3 Q). reflexivity.
    + intros Rf. destruct (A4 Rf) as (h & ->). exists h. reflexivity.
    + intros N. apply A5. intros h Q. rewrite Q in N. exact (N h eq_refl).
  - split; [exact L|]. rewrite H in *. destruct (o_hand o) eqn:Ho; [|subst k; discriminate H4]. apply final_fields; [exact I|]. left. split; [exact H4|]. split; [reflexivity|]. split; [reflexivity|].
    destruct (k_call k) as [|h|h] eqn:Ck; [destruct (H6 eq_refl eq_refl)|destruct (H5 h eq_refl)|eauto].
  - split; [exact L|]. destruct (handed_is _ H) as (o & Eo & Ho). rewrite Eo, Ho in *. apply final_fields; [exact I|]. right. auto.
  - split; [eapply i1_log; eassumption|]. rewrite H1. reflexivity.
  - exfalso. cbn [i_j j_cur o_hand] in I. pose proof (keep_left _ _ I H H0 H1) as Q. discriminate Q.
  - split; [exact L|]. destruct (j_cur (i_j i)) as [o|]; [destruct (o_hand o)|]; try (subst k; discriminate H). destruct I as [A1 A2 A3 A4 A5 A6]. split; cbn; auto.
  - split; [exact L|]. exact I.
  - split; [eapply i1_log; eassumption|]. pose proof (one_over _ _ _ _ H) as Ov. destruct H as [j j' t w x E S _|]; cbn [i_j] in *; [|congruence]. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_over j_cur] in *; try discriminate H0. exact I.
Qed.
(** The runs of the program with its fields are runs of [NgxEarly]. *)
Theorem fields_run x : Xrun true x -> Elog (x_i x) (x_e x).
Proof. intros R. exact (proj1 (fields x R)). Qed.

(** ** The octets of a body *)
Definition body_end (s : cst) : Z := match c_ph s with PClose h k => (HSC.h_d h + (k + 1) + Z.max 0 (Q.rq_cl (c_rq s)))%Z | _ => 0%Z end.
Definition working (j : jst) : bool := match j_cur j with Some o => o_hand o && o_left o | None => false end.
Record Spans (x : xst) : Prop := mkSpans {
  sp_past : forall n l, nth_error (j_lives (x_j x)) n = Some l -> exists h, Tile h (stands (l_at l)) (tooks n (x_f x)) (stands (l_end l)) /\ stands (l_end l) = body_end (l_at l);
  sp_open : forall o, j_cur (x_j x) = Some o -> o_hand o = true -> o_left o = true -> exists s0, o_at o = Some s0 /\ by_length (o_req o) /\ (0 <= to_come (o_req o))%Z /\ (stands (o_req o) + to_come (o_req o) = body_end s0)%Z /\
    match k_call (x_k x) with NotCalled => tooks (length (j_lives (x_j x))) (x_f x) = [] /\ stands (o_req o) = stands s0 | _ => Tile (kind (x_k x)) (stands s0) (tooks (length (j_lives (x_j x))) (x_f x)) (stands (o_req o)) end;
  sp_new : forall m, length (j_lives (x_j x)) < m \/ (m = length (j_lives (x_j x)) /\ working (x_j x) = false) -> tooks m (x_f x) = [] }.
Lemma i1_none i E i' E' : One i E i' E' -> working (i_j i) = false -> j_lives (i_j i') = j_lives (i_j i).
Proof.
  intros S W. destruct S as [j j' t w x E S _|]; [|reflexivity]. unfold working in W. cbn [i_j] in *. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; try reflexivity. discriminate W.
Qed.
Lemma i1_shut i E i' E' : One i E i' E' -> j_over (i_j i') = true -> j_cur (i_j i') = j_cur (i_j i) /\ j_lives (i_j i') = j_lives (i_j i).
Proof.
  intros S O. pose proof (one_over _ _ _ _ S) as Ov. destruct S as [j j' t w x E S _|]; cbn [i_j] in *; [|congruence]. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_over j_cur j_lives] in *; try discriminate O. auto.
Qed.
Lemma i1_hand i E i' E' o' : One i E i' E' -> Elog i E -> handed (i_j i) = false -> j_cur (i_j i') = Some o' -> o_hand o' = true -> by_length (o_req o') ->
  o_left o' = true /\ j_lives (i_j i') = j_lives (i_j i) /\ exists s0, o_at o' = Some s0 /\ stands (o_req o') = stands s0 /\ (0 <= to_come (o_req o'))%Z /\ (stands (o_req o') + to_come (o_req o') = body_end s0)%Z.
Proof.
  intros S R Hf Eo' Ho' By. pose proof (beside_inv _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ R) as X. unfold EInv in X.
  assert (Kl : Klog i E). { destruct (early (i_j i)); [|exact X]. destruct X as (o & j2 & w2 & E2 & m & r & u & B). pose proof (bh_cur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B) as Eo. pose proof (proj1 (bh_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B)) as Ho. unfold handed in Hf. rewrite Eo in Hf. congruence. }
  destruct S as [j j' t w x E S _|j w o E Eo _ Oh _ _]; cbn [i_j] in *; [|unfold handed in Hf; rewrite Eo in Hf; congruence].
  destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_cur j_lives] in *; try discriminate Eo'; try discriminate Hf; unfold handed in Hf; cbn [j_cur o_hand] in Hf; try (injection Eo' as <-; cbn [o_hand] in *; congruence).
  - injection Eo' as <-. cbn [o_req o_left o_at] in *. pose proof (proj1 (proj2 (proj2 (klog_facts _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ _ _ _ Kl eq_refl))) eq_refl) as Lf. cbn in Lf.
    split; [exact Lf|]. split; [reflexivity|]. eexists. split; [reflexivity|]. unfold by_length, stands, to_come, body_end, body_of in *. cbn [c_ph c_rq] in *. destruct (Q.rq_ch q =? 1)%Z; [destruct By|]. destruct (Q.rq_cl q <? 0)%Z eqn:Q0; cbn [BSC.l_d BSC.l_p BSC.l_rest]; [apply Z.ltb_lt in Q0|apply Z.ltb_ge in Q0]; lia.
  - rewrite Eo', Ho' in Hf. discriminate Hf.
  - rewrite Eo', Ho' in Hf. discriminate Hf.
Qed.
Lemma at_work_called o k : Fields o k -> at_work k -> k_call k <> NotCalled.
Proof. intros [_ A2 A3 _ _ _] (_ & [(h & ->)|[Q|Q]]); [discriminate|rewrite (proj2 (A2 Q)); discriminate|rewrite (A3 Q); discriminate]. Qed.
Theorem spans x : Xrun true x -> Spans x.
Proof.
  induction 1 as [|x x' R [P1 P2 P3] S]; [split; [intros [|n] l Q; discriminate Q|discriminate|reflexivity]|]. destruct (fields x R) as (L & I).
  assert (Kc : forall i E k k' f, x = X i E k f -> x' = X i E k' f -> kind k' = kind k -> (k_call k = NotCalled <-> k_call k' = NotCalled) -> Spans x').
  { intros i E k k' f -> -> Kd Nc. split; cbn [x_j x_i x_k x_f] in *; auto. intros o Eo Ho Lo. destruct (P2 o Eo Ho Lo) as (s0 & A1 & A2 & A3 & A4 & A5). exists s0. repeat (split; [assumption|]). rewrite Kd.
    destruct (k_call k) eqn:C1, (k_call k') eqn:C2; try exact A5; exfalso; try (discriminate (proj1 Nc eq_refl)); discriminate (proj2 Nc eq_refl). }
  destruct S.
  all: try (eapply Kc; [reflexivity|reflexivity|unfold final; first [reflexivity|destruct (_ =? _); reflexivity]|unfold final; first [reflexivity|destruct (_ =? _); reflexivity]]).
  all: unfold FInv, x_j in *; cbn [x_i x_e x_k x_f] in *.
  - (* up to the handler *) assert (W : working (i_j i) = false) by (unfold working; destruct (j_cur (i_j i)) as [o|]; [|reflexivity]; destruct (o_hand o); [destruct (proj2 (fi_cnt _ _ I)) as [Q|Q]; discriminate Q|reflexivity]).
    pose proof (i1_none _ _ _ _ H W) as El. split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?El; [exact P1| |].
    + intros o Eo Ho _. unfold handed in H1. rewrite Eo in H1. congruence.
    + intros m Hm. apply P3. rewrite W. destruct Hm as [Hm|(Hm & _)]; auto.
  - (* the handler *) destruct (handed_is _ H1) as (o' & Eo' & Ho'). destruct (i1_hand _ _ _ _ _ H L H0 Eo' Ho' (H3 _ Eo')) as (Lo & El & s0 & A1 & A2 & A3 & A4).
    assert (W : working (i_j i) = false) by (unfold working, handed in *; destruct (j_cur (i_j i)) as [o|]; [rewrite H0|]; reflexivity).
    split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?El; [exact P1| |].
    + intros o Eo Ho _. rewrite Eo' in Eo. injection Eo as <-. exists s0. split; [exact A1|]. split; [exact (H3 _ Eo')|]. split; [exact A3|]. split; [exact A4|]. cbn. split; [apply P3; auto|exact A2].
    + intros m Hm. apply P3. rewrite W. destruct Hm as [Hm|(Hm & _)]; auto.
  - (* the call *) split; unfold x_j; cbn [x_i x_k x_f]; [exact P1| |exact P3]. intros o Eo Ho Lo. destruct (P2 o Eo Ho Lo) as (s0 & A1 & A2 & A3 & A4 & A5). exists s0. repeat (split; [assumption|]). rewrite H1 in A5. destruct A5 as (-> & ->). cbn. reflexivity.
  - (* output *) destruct H1 as (o & o' & Eo & Eo' & Er & Eh & El & Ea & Ls & _). split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?Ls; [exact P1| |].
    + intros o1 E1 Ho Lo. rewrite Eo' in E1. injection E1 as <-. rewrite Er, Ea. apply (P2 o Eo); congruence.
    + intros m Hm. apply P3. replace (working (i_j i)) with (working (i_j i')); [exact Hm|]. unfold working. rewrite Eo, Eo', Eh, El. reflexivity.
  - (* octets of the body *) destruct H0 as (o & o' & Eo & Eo' & <- & <- & Ho & Ho' & Lo & Lo' & Ea & Ls & _). rewrite Eo, Ho in I. pose proof (at_work_called _ _ I H3) as Nc. destruct (P2 o Eo Ho Lo) as (s0 & A1 & A2 & A3 & A4 & A5).
    assert (St : (stands (o_req o) <= stands (o_req o') /\ stands (o_req o') + to_come (o_req o') = stands (o_req o) + to_come (o_req o) /\ 0 <= to_come (o_req o'))%Z).
    { destruct (i1_cur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Eo Eo' Ho Lo) as [(_ & _ & _ & _ & [Q|Q])|(Q & _)]; [rewrite Q; lia|exact (body_step _ _ _ _ _ _ _ _ Q H1 H2 A3)|congruence]. }
    destruct St as (B1 & B2 & B3). assert (Tk : Tile (kind k) (stands s0) (tooks (length (j_lives (i_j i))) f) (stands (o_req o))) by (destruct (k_call k); [destruct (Nc eq_refl)|exact A5|exact A5]).
    split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?Ls.
    + intros n l En. rewrite !tooks_app, tooks_came, (tooks_other n) by (pose proof (proj1 (nth_error_Some (j_lives (i_j i)) n) ltac:(congruence)); lia). cbn [app]. rewrite app_nil_r. exact (P1 n l En).
    + intros o1 E1 _ _. rewrite Eo' in E1. injection E1 as <-. exists s0. split; [congruence|]. split; [exact H2|]. split; [exact B3|]. split; [lia|].
      assert (Tk' : Tile (kind k) (stands s0) (tooks (length (j_lives (i_j i))) (f ++ came (Z.of_nat (length (got (c_ph (o_req o))))) (Z.of_nat (length (got (c_ph (o_req o'))))) ++ took (length (j_lives (i_j i))) (kind k) (stands (o_req o)) (stands (o_req o')))) (stands (o_req o'))).
      { rewrite !tooks_app, tooks_came. cbn [app]. destruct (tooks_took (length (j_lives (i_j i))) (kind k) _ _ B1) as [(-> & <-)|(-> & Lt)]; [rewrite app_nil_r; exact Tk|]. exact (tile_snoc _ _ _ _ _ Tk Lt). }
      destruct (k_call k); [destruct (Nc eq_refl)|exact Tk'|exact Tk'].
    + intros m Hm. rewrite !tooks_app, tooks_came. unfold working in Hm. rewrite Eo', Ho', Lo' in Hm. destruct Hm as [Hm|(_ & Hm)]; [|discriminate Hm]. rewrite (tooks_other m) by lia. rewrite (P3 m) by auto. reflexivity.
  - (* the end of the body *) rewrite H0 in I. assert (Ho : o_hand o = true) by (destruct (o_hand o) eqn:Ho; [reflexivity|]; subst k; destruct H4 as (_ & [(h & Q)|[Q|Q]]); discriminate Q). rewrite Ho in I. pose proof (at_work_called _ _ I H4) as Nc.
    destruct (P2 o H0 Ho H2) as (s0 & A1 & A2 & A3 & A4 & A5). destruct (i1_cur _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 Ho H2) as [(Q & _)|(_ & Ho' & Ea & Er & (W & pos & out & Ac) & s1 & g & Es & Ls)]; [congruence|]. rewrite A1 in Es. injection Es as <-.
    assert (Tk : Tile (kind k) (stands s0) (tooks (length (j_lives (i_j i))) f) (stands (o_req o))) by (destruct (k_call k); [destruct (Nc eq_refl)|exact A5|exact A5]).
    assert (Z0 : to_come (o_req o) = 0%Z) by (unfold to_come; rewrite Ac; reflexivity). split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?Ls.
    + intros n l En. apply nth_snoc in En as [En|(-> & ->)]; [exact (P1 n l En)|]. cbn [l_at l_end]. exists (kind k). split; [exact Tk|lia].
    + intros o1 E1 _ Lo. rewrite H1 in E1. injection E1 as <-. congruence.
    + intros m Hm. rewrite length_app in Hm. cbn in Hm. apply P3. left. lia.
  - (eapply Kc; [reflexivity|reflexivity|unfold kind; rewrite ?H1; reflexivity|rewrite ?H1; split; discriminate]).
  - (eapply Kc; [reflexivity|reflexivity|unfold kind; rewrite ?H1; reflexivity|rewrite ?H1; split; discriminate]).
  - (* gone *) destruct k as [cn [|h|h] ds rd gn rs op en lg]; (eapply Kc; [reflexivity|reflexivity|reflexivity|split; first [reflexivity|discriminate]]).
  - (* on to the next request *) rewrite H0 in I. destruct (o_hand o) eqn:Ho; [|subst k; discriminate H2]. pose proof (keep_left _ _ I H2 H3 H4) as Lo.
    assert (W : working (i_j i) = false) by (unfold working; rewrite H0, Lo; apply andb_false_r). pose proof (i1_none _ _ _ _ H W) as El. split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?El.
    + intros n l En. rewrite tooks_app, app_nil_r. exact (P1 n l En).
    + intros o1 E1. congruence.
    + intros m Hm. rewrite tooks_app, app_nil_r. apply P3. rewrite W. destruct Hm as [Hm|(Hm & _)]; auto.
  - exfalso. cbn [i_j j_cur o_hand] in I. discriminate (keep_left _ _ I H H0 H1).
  - split; unfold x_j; cbn [x_i x_k x_f]; [intros n l En| |intros m Hm]; rewrite ?tooks_app, ?app_nil_r; auto.
  - (* closed *) destruct (i1_shut _ _ _ _ H H0) as (Ec & El). split; unfold x_j; cbn [x_i x_k x_f]; rewrite ?El, ?Ec; [intros n l En| |intros m Hm]; rewrite ?tooks_app, ?app_nil_r; auto.
    apply P3. replace (working (i_j i)) with (working (i_j i')); [exact Hm|]. unfold working. rewrite Ec. reflexivity.
Qed.

(** ** What became of an octet of the body

    [Went h n q F]: the filter took the octet at place [q] of the connection
    for request number [n], and the program was then processing the body
    ([Processed]) or dropping it ([Discarded]). *)
Definition Went (h : how) (n : nat) (q : Z) (F : list fev) : Prop := exists a b, In (FTook n h a b) F /\ (a <= q < b)%Z.
Lemma in_tooks n h a b F : In (h, (a, b)) (tooks n F) <-> In (FTook n h a b) F.
Proof.
  unfold tooks. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e as [m h' a' b'| | | |]; try destruct J. destruct (m =? n) eqn:Q; [|destruct J]. apply Nat.eqb_eq in Q as ->. destruct J as [J|[]]. injection J as -> -> ->. exact I.
  - intros I. exists (FTook n h a b). split; [exact I|]. rewrite Nat.eqb_refl. left. reflexivity.
Qed.
Lemma tile_went h n a z F : Tile h a (tooks n F) z -> (forall q, (a <= q < z)%Z -> Went h n q F) /\ (forall h' q, Went h' n q F -> h' = h /\ (a <= q < z)%Z).
Proof.
  intros T. split.
  - intros q Q. destruct (tile_at _ _ _ _ _ T Q) as (p & p' & I & P). exists p, p'. split; [apply in_tooks; exact I|exact P].
  - intros h' q (p & p' & I & P). apply in_tooks in I. destruct (tile_in _ _ _ _ _ _ _ T I) as (E & A & B). split; [exact E|lia].
Qed.
(** A request that is at its end: each octet of its body went one way, and
    all of them the same way; nothing else was taken for it. *)
Theorem fate_past x n l : Xrun true x -> nth_error (j_lives (x_j x)) n = Some l -> exists h, stands (l_end l) = body_end (l_at l) /\
  (forall q, (stands (l_at l) <= q < body_end (l_at l))%Z -> Went h n q (x_f x)) /\ (forall h' q, Went h' n q (x_f x) -> h' = h /\ (stands (l_at l) <= q < body_end (l_at l))%Z).
Proof. intros R E. destruct (sp_past _ (spans x R) n l E) as (h & T & Ee). rewrite Ee in T. exists h. split; [exact Ee|]. exact (tile_went _ _ _ _ _ T). Qed.
(** The request at hand, its body not at its end.  The octets in front of the
    reader went the way of the call that was made.  Of those from there on
    the run says nothing: they are neither processed nor discarded.  That
    holds in any state, also in one where the connection is closed. *)
Theorem fate_open x o : Xrun true x -> j_cur (x_j x) = Some o -> o_hand o = true -> o_left o = true -> let n := length (j_lives (x_j x)) in
  exists s0, o_at o = Some s0 /\ (stands s0 <= stands (o_req o) <= body_end s0)%Z /\ body_end s0 = (stands (o_req o) + to_come (o_req o))%Z /\
    (forall q, (stands s0 <= q < stands (o_req o))%Z -> Went (kind (x_k x)) n q (x_f x)) /\
    (forall h q, Went h n q (x_f x) -> h = kind (x_k x) /\ (stands s0 <= q < stands (o_req o))%Z) /\
    (forall h q, (stands (o_req o) <= q)%Z -> ~ Went h n q (x_f x)).
Proof.
  intros R Eo Ho Lo n. destruct (sp_open _ (spans x R) o Eo Ho Lo) as (s0 & A1 & _ & A3 & A4 & A5). exists s0. split; [exact A1|].
  assert (T : Tile (kind (x_k x)) (stands s0) (tooks n (x_f x)) (stands (o_req o))) by (fold n in A5; destruct (k_call (x_k x)); [destruct A5 as (-> & ->); reflexivity|exact A5|exact A5]).
  pose proof (tile_le _ _ _ _ T) as Le. destruct (tile_went _ _ _ _ _ T) as (W1 & W2). split; [lia|]. split; [lia|]. split; [exact W1|]. split; [exact W2|]. intros h q Q W. destruct (W2 h q W). lia.
Qed.
(** After the connection is closed nothing more is taken: what was not
    decided then is not decided later. *)
Theorem shut_stays x x' : Xstep true x x' -> j_over (x_j x) = true -> x_j x' = x_j x /\ forall n, tooks n (x_f x') = tooks n (x_f x).
Proof.
  intros S O. unfold x_j in *. destruct S; cbn [x_i x_f] in *; try (split; [reflexivity|intros m; rewrite ?tooks_app, ?app_nil_r; reflexivity]);
    try (match goal with H : One _ _ _ _ |- _ => pose proof (one_over _ _ _ _ H) as Q end; congruence). cbn [i_j j_over] in O. discriminate O.
Qed.

(** ** When the connection goes on to another request *)
Lemma one_next i E i' E' o : One i E i' E' -> j_cur (i_j i) = Some o -> j_cur (i_j i') = None -> o_left o = false /\ o_sent o = true /\ o_rest o = [] /\ j_out (i_j i) = [] /\ j_lives (i_j i') = j_lives (i_j i) /\ j_got (i_j i') = j_got (i_j i).
Proof.
  intros S Eo En. destruct S as [j j' t w x E S _|]; cbn [i_j] in *; [|congruence]. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_cur j_lives j_out j_got] in *; try discriminate En; try congruence; injection Eo as <-; auto 8.
Qed.
Lemma elog_done i E o : Elog i E -> j_cur (i_j i) = Some o -> o_left o = false -> accepted (o_req o) /\ exists ls l, j_lives (i_j i) = ls ++ [l] /\ l_end l = o_req o.
Proof.
  intros R Eo Lo. assert (Ea : early (i_j i) = false) by (unfold early; rewrite Eo, Lo; reflexivity). pose proof (settled _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ R Ea) as L.
  destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ L) as (j & Lj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ (projects _ _ _ _ _ _ _ _ _ _ _ _ Lj)) as (_ & Iv). cbn [i_j] in Iv. rewrite (sm_cur _ _ Sm), Eo in Iv.
  destruct (ob_done _ _ _ _ _ _ _ _ _ _ _ _ Iv Lo) as (Ac & l0 & s0 & _ & Ls). split; [exact Ac|]. pose proof (sm_lives _ _ Sm) as F. rewrite Ls in F. apply Forall2_app_inv_r in F as (l1 & l2 & _ & F & Q). inversion F as [|a ? m ? (_ & X & _) F' E1 E2]; subst. inversion F'; subst.
  exists l1, a. split; [exact Q|]. symmetry. exact X.
Qed.
(** IV811 to IV820, goal three.  Wherever the run frees a request object and
    keeps the connection, the body of that request had come to its end, each
    octet of it was processed, or each was discarded, and the response was
    out.  The premise is in [Xrun true]: the handler had called the reader or
    the discarder before the request was finalized. *)
Theorem reuse_done x x' o : Xrun true x -> Xstep true x x' -> j_cur (x_j x) = Some o -> j_cur (x_j x') = None ->
  o_left o = false /\ o_sent o = true /\ o_rest o = [] /\ j_out (x_j x) = [] /\ accepted (o_req o) /\ j_lives (x_j x') = j_lives (x_j x) /\ x_f x' = x_f x ++ [FKept (pred (length (j_lives (x_j x))))] /\
  exists ls l h, j_lives (x_j x) = ls ++ [l] /\ l_end l = o_req o /\ forall q, (stands (l_at l) <= q < body_end (l_at l))%Z -> Went h (length ls) q (x_f x).
Proof.
  intros R S Eo En. destruct (fields x R) as (L & I). unfold FInv in I. rewrite Eo in I.
  assert (X : o_left o = false /\ o_sent o = true /\ o_rest o = [] /\ j_out (x_j x) = [] /\ j_lives (x_j x') = j_lives (x_j x) /\ x_f x' = x_f x ++ [FKept (pred (length (j_lives (x_j x))))]).
  { unfold x_j in *. destruct S; cbn [x_i x_f x_k x_e] in *; try congruence.
    - unfold handed in H1. rewrite En in H1. discriminate H1.
    - destruct H1 as (? & ? & _ & Q & _). congruence.
    - destruct H0 as (? & ? & _ & Q & _). congruence.
    - destruct (one_next _ _ _ _ _ H Eo En) as (A1 & A2 & A3 & A4 & A5 & _). auto 8.
    - injection Eo as <-. cbn [o_hand] in I. discriminate (keep_left _ _ I H H0 H1).
    - destruct (i1_shut _ _ _ _ H H0) as (Q & _). congruence. }
  destruct X as (A1 & A2 & A3 & A4 & A5 & A6). destruct (elog_done _ _ _ L Eo A1) as (Ac & ls & l & Ls & El). change (i_j (x_i x)) with (x_j x) in Ls. do 7 (split; [assumption|]).
  destruct (fate_past x (length ls) l R) as (h & _ & W & _); [rewrite Ls, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. exists ls, l, h. auto.
Qed.
Corollary no_reuse_early x x' : Xrun true x -> Xstep true x x' -> early (x_j x) = true -> j_cur (x_j x') <> None.
Proof.
  intros R S E N. unfold early in E. destruct (j_cur (x_j x)) as [o|] eqn:Eo; [|discriminate E]. destruct (reuse_done x x' o R S Eo N) as (Lo & _). rewrite Lo in E. discriminate E.
Qed.
End OF.
