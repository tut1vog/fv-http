(** * FS-II-C, FS39 and FS41: which request an HTTP/2 response is for, and
      what it owes to it by its meaning

    A server sends the response "on the same stream as the request" (RFC
    9113 §8.1), and a response has to be a correct answer to its request
    as far as HTTP says what that is (D9, R-semantic).  Both are read off
    here from the events of one end:

    - [knows_request]: a server that behaves has read the whole header
      section of the request on a stream before it says anything on it.
      So the dispute that HTTP/1.1 has, over a response written when the
      method is not known (H0 and H1), is not there on HTTP/2;
      [method_same]: and what it has read there is what the client said
      there, the method included;
    - [Asks c l], [Answers c l]: the messages that this end has finished
      are well formed, by [HFH2Message.request] and [response]: the
      latter for the method that this end has itself read on the stream.
      [c] is the reading of the checks on fields that HF has as a
      parameter ([HFH2Fields.policy]).  This is HSD-H2-06 as an
      obligation of the sender;
    - [answers_right]: with a connection that conforms and a client that
      asks well, every response that is finished answers the request that
      the client made on that stream, by its method;
    - [head_no_content]: in particular, none to HEAD has content.

    A CONNECT is left out of [Answers]: what follows a success is no
    message.  A message that is not finished is not judged, but for the
    header section of a request.  Whether the answer is right in the terms
    of the resource itself HTTP does not say, and neither does this.  No
    axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into FSH2Local FSH2Conf.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The messages of one end, by stream *)
Definition on_ (i : nat) (x : meaning) : list HFH2Frames.event := match x with
  | Some (j, Msg (HFH2Frames.Fields (HFH2Frames.Headers f) fs)) => if j =? i then [HFH2Frames.Head f fs] else []
  | Some (j, Msg (HFH2Frames.Payload f d _)) => if j =? i then [HFH2Frames.Chunk f d] else []
  | _ => [] end.
Definition said_on who i (l : list iev) : list HFH2Frames.event := flat_map (fun r => on_ i (snd r)) (isaid who l).
Definition heard_on who i (l : list iev) : list HFH2Frames.event := flat_map (fun r => on_ i (snd r)) (iread who l).
Lemma said_on_app who i a b : said_on who i (a ++ b) = said_on who i a ++ said_on who i b. Proof. unfold said_on. now rewrite isaid_app, flat_map_app. Qed.
Lemma heard_on_app who i a b : heard_on who i (a ++ b) = heard_on who i a ++ heard_on who i b. Proof. unfold heard_on. now rewrite iread_app, flat_map_app. Qed.
Lemma isaid_own who t : isaid who (FSH2Local.own who t) = isaid who t.
Proof. unfold FSH2Local.own, isaid. induction t as [|e t IH]; [reflexivity|]. cbn [filter flat_map]. destruct (by_ who e) eqn:B; [cbn [flat_map]; now rewrite IH|]. rewrite IH. destruct e; try reflexivity. cbn in B. now rewrite B. Qed.
Lemma iread_own who t : iread who (FSH2Local.own who t) = iread who t.
Proof. unfold FSH2Local.own, iread. induction t as [|e t IH]; [reflexivity|]. cbn [filter flat_map]. destruct (by_ who e) eqn:B; [cbn [flat_map]; now rewrite IH|]. rewrite IH. destruct e; try reflexivity. cbn in B. now rewrite B. Qed.
Lemma said_own who i t : said_on who i (FSH2Local.own who t) = said_on who i t. Proof. unfold said_on. now rewrite isaid_own. Qed.
Lemma heard_own who i t : heard_on who i (FSH2Local.own who t) = heard_on who i t. Proof. unfold heard_on. now rewrite iread_own. Qed.
(** What is heard on a stream is the first of what was said there. *)
Theorem heard_said t who i : Consistent who t -> exists z, said_on (other who) i t = heard_on who i t ++ z.
Proof.
  intros C. unfold said_on, heard_on. unfold Consistent in C. rewrite C. set (n := List.length _). exists (flat_map (fun r => on_ i (snd r)) (skipn n (isaid (other who) t))). now rewrite <- flat_map_app, firstn_skipn.
Qed.

(** ** FS39: before a server says anything on a stream *)
Definition Known (evs : list HFH2Frames.event) : Prop := exists f fs rest, evs = HFH2Frames.Head f fs :: rest.
Lemma known_more a b : Known a -> Known (a ++ b).
Proof. intros (f & fs & r & ->). now exists f, fs, (r ++ b). Qed.
Definition Read_first (t : list iev) i (st : state) : Prop := (st = Idle /\ heard_on Server i t = []) \/ st = Closed \/ Known (heard_on Server i t).
Lemma first_other t e j st st' : Read_first t j st -> heard_on Server j [e] = [] -> st' = st \/ st' = Closed -> Read_first (t ++ [e]) j st'.
Proof. unfold Read_first. rewrite heard_on_app. intros H -> [->| ->]; [rewrite app_nil_r; exact H|auto]. Qed.
Lemma written_other b i t j : j <> i -> view (write b i t) j = view b j \/ view (write b i t) j = Closed.
Proof. intros N. unfold write. cbn [view]. destruct (Nat.eqb_spec j i) as [E|_]; [now destruct N|]. destruct (_ && _); [|now left]. destruct (view b j); auto. Qed.
Lemma says_open st op t x : op_of x = Some op -> advance Server st Local op = Some t -> st <> Idle /\ st <> Closed.
Proof. intros O A. destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in O; try discriminate O; injection O as <-; destruct st; cbn in A; try discriminate A; split; discriminate. Qed.
Lemma on_other j i y : j <> i -> on_ j (Some (i, y)) = [].
Proof. intros N. cbn. destruct (Nat.eqb_spec i j) as [E|_]; [congruence|]. destruct y as [[[?|?] ?|? ? ?|]| |]; reflexivity. Qed.
Theorem reads_first pol limit t l : Behaves pol limit Server t l -> forall i, Read_first t i (view (p_book (l_peer l)) i).
Proof.
  assert (One : forall j txt x kept, heard_on Server j [IRead Server txt x kept] = on_ j x) by (intros; cbn; apply app_nil_r).
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j.
  - left. split; reflexivity.
  - cbn [l_peer]. destruct Sp as [_ Sp]. destruct x as [[i y]|]; [|subst q; (apply (first_other _ _ _ _ _ (IH j)); [reflexivity|exact (or_introl eq_refl)])].
    destruct Sp as [st (op & Op & A & _) _|g _ _]; [|(apply (first_other _ _ _ _ _ (IH j)); [reflexivity|exact (or_introl eq_refl)])]. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [|(apply (first_other _ _ _ _ _ (IH j)); [reflexivity|exact (written_other _ _ _ _ N)])].
    destruct (says_open _ _ _ _ Op A) as [N1 N2]. right. right. rewrite heard_on_app. apply known_more. destruct (IH i) as [[E _]|[E|H]]; [now destruct N1|now destruct N2|exact H].
  - cbn [l_peer]. destruct Le as [_ Le]. destruct x as [[i y]|]; [|destruct Le as [-> _]; (apply (first_other _ _ _ _ _ (IH j)); [apply One|exact (or_introl eq_refl)])].
    destruct Le as [st (op & Op & A & _)|Cl _|g E Ey _].
    + cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [|refine (first_other _ _ _ _ _ (IH j) _ (written_other _ _ _ _ N)); rewrite One; exact (on_other _ _ _ N)]. rewrite write_here.
      destruct (IH i) as [[E Z]|[E|H]]; [| |right; right; rewrite heard_on_app; now apply known_more].
      * right. right. rewrite E in A. rewrite heard_on_app, Z, One. destruct y as [[[f|pr] fs|f d z0|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A. cbn. rewrite Nat.eqb_refl. now exists f, fs, [].
      * exfalso. rewrite E in A. destruct y as [[[f|pr] fs|f d z0|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; discriminate A.
    + destruct (Nat.eq_dec j i) as [->|N]; [right; now left|]. refine (first_other _ _ _ _ _ (IH j) _ (or_introl eq_refl)). rewrite One. exact (on_other _ _ _ N).
    + refine (first_other _ _ _ _ _ (IH j) _ (or_introl eq_refl)). rewrite One. subst y. reflexivity.
  - (apply (first_other _ _ _ _ _ (IH j)); [reflexivity|exact (or_introl eq_refl)]).
  - (apply (first_other _ _ _ _ _ (IH j)); [reflexivity|exact (or_introl eq_refl)]).
  - refine (first_other _ _ _ _ _ (IH j) _ (or_introl eq_refl)). destruct e as [| | |w tx x kp| | | |]; try reflexivity. cbn in N |- *. now rewrite N.
Qed.
Lemma on_op i x : on_ i x <> [] -> exists y op, x = Some (i, y) /\ op_of y = Some op.
Proof. destruct x as [[j [[[f|pr] fs|f d z|]| |g]]|]; cbn; intros N; try (now destruct N); destruct (Nat.eqb_spec j i) as [->|_]; try (now destruct N); eexists _, _; split; reflexivity. Qed.
(** Of a server alone: whatever the client does. *)
Theorem knows_request pol limit t1 txt x t2 i q : Behaves pol limit Server (t1 ++ ISay Server txt x :: t2) q -> on_ i x <> [] -> Known (heard_on Server i t1).
Proof.
  intros B Nx. change (ISay Server txt x :: t2) with ([ISay Server txt x] ++ t2) in B. rewrite app_assoc in B. apply behaves_front in B as (q1 & B). apply behaves_last in B as (q0 & B & D).
  pose proof (reads_first _ _ _ _ B i) as Q. cbn [Did] in D. rewrite is_end_same in D. destruct D as (pc & k & c & p & _ & _ & _ & _ & [_ Sp] & _). destruct (on_op _ _ Nx) as (y & op & -> & Op).
  destruct Sp as [st (op' & Op' & A & _) _|g _ E]; [|subst y; discriminate Op]. destruct (says_open _ _ _ _ Op' A) as [N1 N2]. destruct Q as [[E _]|[E|H]]; [now destruct N1|now destruct N2|exact H].
Qed.

(** ** FS41: the meaning of a message *)
Definition finished (evs : list HFH2Frames.event) : bool := existsb HFH2Message.end_stream evs.
Definition method_of (evs : list HFH2Frames.event) : option bytes := match evs with HFH2Frames.Head _ fs :: _ => match field_values (B ":method") fs with [m] => Some m | _ => None end | _ => None end.
Definition Asks (c : HFH2Fields.policy) (l : list iev) : Prop := forall i,
  (forall f fs rest, said_on Client i l = HFH2Frames.Head f fs :: rest -> exists m, HFH2Fields.valid c (HFH2Fields.Request m) fs) /\
  (finished (said_on Client i l) = true -> method_of (said_on Client i l) <> Some s_CONNECT -> exists m fs, HFH2Message.request c m fs (said_on Client i l)).
Definition Answers (c : HFH2Fields.policy) (l : list iev) : Prop := forall i m,
  finished (said_on Server i l) = true -> method_of (heard_on Server i l) = Some m -> m <> s_CONNECT -> exists st fs, HFH2Message.response c m st fs (said_on Server i l).
(** Each is of the events of its own end. *)
Theorem asks_own c t : Asks c (FSH2Local.own Client t) <-> Asks c t.
Proof. unfold Asks. split; intros H i; specialize (H i); rewrite said_own in *; exact H. Qed.
Theorem answers_own c t : Answers c (FSH2Local.own Server t) <-> Answers c t.
Proof. unfold Answers. split; intros H i m; specialize (H i m); rewrite said_own, heard_own in *; exact H. Qed.

Lemma method_more a b m : method_of a = Some m -> method_of (a ++ b) = Some m.
Proof. destruct a as [|[f fs|f d] a]; try discriminate. auto. Qed.
Theorem method_same v r pol limit t i m : Conf v r pol limit t -> method_of (heard_on Server i t) = Some m -> method_of (said_on Client i t) = Some m.
Proof. intros C M. destruct (heard_said t Server i (conf_consistent _ _ _ _ _ C Server)) as (z & E). change (other Server) with Client in E. rewrite E. now apply method_more. Qed.
(** With a client that asks well there is always a method. *)
Theorem method_known v r pol limit c t1 txt x t2 i : Conf v r pol limit (t1 ++ ISay Server txt x :: t2) -> Asks c (t1 ++ ISay Server txt x :: t2) -> on_ i x <> [] ->
  exists m, method_of (heard_on Server i t1) = Some m /\ method_of (said_on Client i (t1 ++ ISay Server txt x :: t2)) = Some m.
Proof.
  intros C A Nx. destruct (conf_normal _ _ _ _ _ C) as (s & L & _ & Bs). destruct (knows_request _ _ _ _ _ _ _ _ (Bs Server) Nx) as (f & fs & rest & E).
  destruct (heard_said _ Server i (conf_consistent _ _ _ _ _ C Server)) as (z & Ez). change (other Server) with Client in Ez. rewrite heard_on_app, E in Ez. cbn [app] in Ez. destruct (proj1 (A i) _ _ _ Ez) as (m & V). pose proof (HFH2Fields.method_required _ _ _ V) as M.
  exists m. rewrite E, Ez. cbn [method_of]. now rewrite M.
Qed.
Lemma finished_said l i : finished (said_on Server i l) = true -> exists t1 txt x t2, l = t1 ++ ISay Server txt x :: t2 /\ on_ i x <> [].
Proof.
  unfold said_on, finished. intros F. apply existsb_exists in F as (e & I & _). apply in_flat_map in I as ((txt & x) & I & J). unfold isaid in I. apply in_flat_map in I as (ev & I & K). apply in_split in I as (t1 & t2 & ->).
  destruct ev as [w tx y|w m|w m|w tx y b|w y|w|w b|w]; try destruct K. destruct (is_end w Server) eqn:W; [|destruct K]. destruct K as [K|[]]. injection K as -> ->. apply is_end_eq in W as ->. exists t1, txt, x, t2. split; [reflexivity|]. cbn in J. intros E. rewrite E in J. destruct J.
Qed.
Theorem answers_right v r pol limit c c' t i : Conf v r pol limit t -> Asks c t -> Answers c' t -> finished (said_on Server i t) = true ->
  exists m, method_of (said_on Client i t) = Some m /\ (m <> s_CONNECT -> exists st fs, HFH2Message.response c' m st fs (said_on Server i t)).
Proof.
  intros C A S F. destruct (finished_said _ _ F) as (t1 & txt & x & t2 & -> & Nx). destruct (method_known _ _ _ _ _ _ _ _ _ _ C A Nx) as (m & M1 & M2). exists m. split; [exact M2|]. intros N. apply S; [exact F| |exact N]. rewrite heard_on_app. now apply method_more.
Qed.
Corollary head_no_content v r pol limit c c' t i : Conf v r pol limit t -> Asks c t -> Answers c' t -> finished (said_on Server i t) = true -> method_of (said_on Client i t) = Some s_HEAD -> HFH2Message.body (said_on Server i t) = [].
Proof.
  intros C A S F M. destruct (answers_right _ _ _ _ _ _ _ _ C A S F) as (m & M' & R). rewrite M in M'. injection M' as <-. destruct R as (st & fs & R); [discriminate|]. exact (HFH2Message.no_response_body _ _ _ _ _ R eq_refl).
Qed.
