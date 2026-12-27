(** * IV661 to IV670: one run of nginx, for its requests and its responses

    Two models speak of nginx.  [IVNgxCaller] has the caller of the parsers,
    with the fields of the request; [NgxRespGen] and [NgxClose] have the
    responses.  They met only in a number: "the [i]-th object holds the
    [i]-th accepted request" (IV-O401b).  Here is one run of which both are
    projections.

    The state [jst] has one request object at most, [j_cur], as
    [c->data] has.  An object [obj] is a [ngx_http_request_t]: its address,
    the fields that the caller works on ([o_req], a state of [IVNgxCaller]),
    and the fields for the response.  The steps:
    - [JNew]: [ngx_http_create_request].  The first object begins on the
      first octets; a later one on what [ngx_http_set_keepalive] left
      ([Begins]).  Any address may be taken: the old one, or another;
    - [JReq]: a step of the caller, on this object;
    - [JHand]: [ngx_http_handler]: a step of the caller, too.  Its answer
      is [r->keepalive], and that is the bit of [NgxClose]: the two models
      have this field in common;
    - [JDrop]: the bit is cleared;
    - [JBody]: the caller has accepted this object's request;
    - [JHead]: a handler gives a response, made for the value that this
      object holds ([Held]).  No number is named;
    - [JPass], [JSend]: the octets go out;
    - [JKeep]: [ngx_http_set_keepalive]: the object is freed; [x] is what
      the call reads and leaves ([SpecBodyEnd.kept]);
    - [JClose]: the connection ends.

    [j_lives], [o_beg], [o_at], [o_tb] are records of the past.  [JKeep]
    names [o_at], to say which call the record [x] is of; no other step
    looks at one of them.

    Results:
    - [control] (IV667, IV668): the responses are a run [NgxClose.crun],
      where object number [i] answers with the value of life number [i]
      ([AnsL]).  The number is counted here, from the lives;
    - [requests] (IV665): each life is a run of the caller that is accepted,
      and each but the first begins with what the one before handed on;
    - [two_exec]: with two lives, the requests are an execution of [NgxTwo]
      with all of its premises [TwoExec], [TwoRepr] and [Continuous];
    - [any_place] (IV666): the objects may stand anywhere, all at one
      address too, and the lives are the same;
    - [all_lives_of]: each run of [NgxTwo] in which the second request passes
      [ngx_http_handler] is one of two lives, with the same states, and with
      any two responses that fit the two [r->keepalive].

    What is left of IV-O401b is IV-O410: that the C code works, for a
    request and for its response, on the one object of the connection, in
    steps like these.  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From NginxFV Require SpecBodyEnd SpecJoin.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The request that an accepted object holds, read off its fields. *)
Definition Held (s : cst) (d : request) : Prop := exists w r o z, Agrees w s (RsAcc r o z) /\ d = NgxHF.ngx_reads r o.

(** Records of the past: one life of an object.  [l_tb], [l_te]: all octets
    of the connection when it began and when its request was accepted. *)
Record life := Life { l_beg : cst; l_at : cst; l_end : cst; l_tb : list Z; l_te : list Z }.

Record obj := Obj {
  o_adr : nat;                       (* where it is *)
  o_req : cst;                       (* the fields of the request, and where the caller is *)
  o_hand : bool; o_left : bool; o_sent : bool; o_rest : bytes; o_keep : bool;
  (* records *)
  o_beg : cst; o_at : option cst; o_tb : list Z }.
Record jst := J {
  j_cur : option obj;                (* c->data *)
  j_next : option SE.kept;           (* what keepalive left in c->buffer *)
  j_out : bytes; j_over : bool;
  j_got : list Z; j_wire : bytes;    (* from and to the kernel *)
  (* record *)
  j_lives : list life }.
Definition j0 : jst := J None None [] false [] [] [].

Section RUN.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop).
(** What was in the buffer before the connection's first octet. *)
Variable K0 : list Z.
Local Abbreviation Step := (CStep C V Call Disp PCall KR).
Local Abbreviation Star := (CStar C V Call Disp PCall KR).

Inductive Begins : option SE.kept -> cst -> list Z -> Prop :=
| BFirst i q w : IR i -> InitRep i q -> Begins None (start_in K0 w q) w
| BLater x q : InitRep (SH.hd_init (SE.kp_hand x)) q ->
    Begins (Some x) (start_in (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) (SH.hd_next (SE.kp_hand x)) q) [].

Inductive jstep : jst -> jst -> Prop :=
| JNew nx out g w ls a s d : Begins nx s d ->
    jstep (J None nx out false g w ls) (J (Some (Obj a s false true false [] false s None (K0 ++ g ++ d))) nx out false (g ++ d) w ls)
| JReq o nx out g w ls s d : Step (o_req o) s -> (forall h k, c_ph (o_req o) <> PClose h k) -> got (c_ph s) = got (c_ph (o_req o)) ++ d ->
    jstep (J (Some o) nx out false g w ls) (J (Some (Obj (o_adr o) s (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o))) nx out false (g ++ d) w ls)
| JHand a h k q lh tr lf sn rs kp bg at0 tb nx out g w ls r : KR (Q.ka_of q) r ->
    jstep (J (Some (Obj a (St (PClose h k) q lh tr) false lf sn rs kp bg at0 tb)) nx out false g w ls)
      (J (Some (Obj a (St (body_of q h k) (with_keep q r) lh (tr ++ [CaClose])) true lf sn rs (negb (r =? 0)%Z) bg (Some (St (PClose h k) q lh tr)) tb)) nx out false g w ls)
| JDrop o nx out g w ls :
    jstep (J (Some o) nx out false g w ls) (J (Some (Obj (o_adr o) (o_req o) (o_hand o) (o_left o) (o_sent o) (o_rest o) false (o_beg o) (o_at o) (o_tb o))) nx out false g w ls)
| JBody a s sn rs kp bg s0 tb nx out g w ls : accepted s ->
    jstep (J (Some (Obj a s true true sn rs kp bg (Some s0) tb)) nx out false g w ls)
      (J (Some (Obj a s true false sn rs kp bg (Some s0) tb)) nx out false g w (ls ++ [Life bg s0 s tb (K0 ++ g)]))
| JHead a s kp bg at0 tb nx out g w ls h b d r : Held s d -> nresp_ok r -> nr_keep r = kp -> h ++ b = ngx_text (req_method d) r -> h <> [] ->
    jstep (J (Some (Obj a s true false false [] kp bg at0 tb)) nx out false g w ls) (J (Some (Obj a s true false true b kp bg at0 tb)) nx (out ++ h) false g w ls)
| JPass a s hd lf sn x y kp bg at0 tb nx out g w ls : x <> [] ->
    jstep (J (Some (Obj a s hd lf sn (x ++ y) kp bg at0 tb)) nx out false g w ls) (J (Some (Obj a s hd lf sn y kp bg at0 tb)) nx (out ++ x) false g w ls)
| JSend cur nx x y g w ls : x <> [] -> jstep (J cur nx (x ++ y) false g w ls) (J cur nx y false g (w ++ x) ls)
| JKeep a s bg s0 tb nx g w ls x : BR x -> ExitAt s0 x -> got (c_ph s) = got (c_ph s0) ->
    jstep (J (Some (Obj a s true false true [] true bg (Some s0) tb)) nx [] false g w ls) (J None (Some x) [] false g w ls)
| JClose cur nx out g w ls : jstep (J cur nx out false g w ls) (J cur nx out true g w ls).
Inductive jrun : jst -> Prop :=
| JR0 : jrun j0
| JRS j j' : jrun j -> jstep j j' -> jrun j'.

(** ** The responses (IV667, IV668) *)
Definition AnsL (ls : list life) (i : nat) (b : bool) (u : bytes) : Prop :=
  exists l d r, nth_error ls i = Some l /\ Held (l_end l) d /\ nresp_ok r /\ u = ngx_text (req_method d) r /\ nr_keep r = b.
Lemma crun_more v g g' (A A' : nat -> bool -> bytes -> Prop) n k a : g <= g' -> (forall i b t, A i b t -> A' i b t) -> crun v g A n k a -> crun v g' A' n k a.
Proof.
  intros G M. induction 1 as [|s k a s' k' _ IH S U D]; [constructor|]. apply CRS; [exact IH| |exact U|exact D].
  destruct S; try (econstructor; eassumption). { apply NBody; try assumption. lia. } eapply NHead; try eassumption. destruct H7 as (b0 & Ab & Hb). exists b0. auto.
Qed.
Lemma crun_low v g A n k a : crun v g A n k a -> crun v g A n false a.
Proof. intros R. destruct R as [|s k a s' k' R S U D]; [constructor|]. apply (CRS _ _ _ s k a s' false R S U). intros _ X. discriminate X. Qed.
Lemma ans_more ls l i b t : AnsL ls i b t -> AnsL (ls ++ [l]) i b t.
Proof. intros (l0 & d & r & E & X). exists l0, d, r. split; [|exact X]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact E. Qed.

(** The state of [NgxRespGen] that goes with [j]: the object number is the
    number of lives before it. *)
Definition shown (j : jst) (n : nst) : Prop := n_over n = j_over j /\ n_out n = j_out j /\ n_wire n = j_wire j /\ n_acc n = seq 0 (length (j_lives j)) /\
  match j_cur j with
  | None => n_obj n = None /\ n_own n = seq 0 (length (j_lives j)) /\ n_hand n = false /\ n_left n = false /\ n_sent n = false /\ n_rest n = []
  | Some o => n_hand n = o_hand o /\ n_left n = o_left o /\ n_sent n = o_sent o /\ n_rest n = o_rest o /\
      let m := if o_left o then S (length (j_lives j)) else length (j_lives j) in 0 < m /\ n_obj n = Some (m - 1) /\ n_own n = seq 0 m
  end.
Definition kept_bit (j : jst) : bool := match j_cur j with Some o => o_keep o | None => false end.

Lemma acc_stuck s s' : accepted s -> ~ Step s s'.
Proof. destruct s as [p q l t]. intros (W & p0 & o & E). cbn in E. subst p. apply end_stuck. Qed.

(** ** The requests (IV665) *)
Record LifeOk (l : life) : Prop := mkLifeOk {
  lo_head : Star (l_beg l) (l_at l); lo_entry : exists h k, c_ph (l_at l) = PClose h k; lo_body : Star (l_at l) (l_end l); lo_acc : accepted (l_end l);
  lo_read : exists d, got (c_ph (l_end l)) = got (c_ph (l_beg l)) ++ d /\ l_te l = l_tb l ++ d }.
Record Handed (l : life) (x : SE.kept) : Prop := mkHanded {
  ha_call : BR x; ha_exit : ExitAt (l_at l) x; ha_still : got (c_ph (l_end l)) = got (c_ph (l_at l)); ha_keep : Q.rq_keep (c_rq (l_end l)) <> 0%Z }.
(** What a life begins with, after the lives [ls]. *)
Inductive Follows : list life -> cst -> list Z -> Prop :=
| FFirst s d : Begins None s d -> Follows [] s (K0 ++ d)
| FNext ls l x s d : Handed l x -> Begins (Some x) s d -> Follows (ls ++ [l]) s (l_te l).
Inductive Chain : list life -> Prop :=
| Ch0 : Chain []
| ChS ls l : Chain ls -> Follows ls (l_beg l) (l_tb l) -> LifeOk l -> Chain (ls ++ [l]).

Record ObjOk (ls : list life) (g : list Z) (o : obj) : Prop := mkObjOk {
  ob_run : Star (o_beg o) (o_req o);
  ob_read : exists d, got (c_ph (o_req o)) = got (c_ph (o_beg o)) ++ d /\ K0 ++ g = o_tb o ++ d;
  ob_young : o_hand o = false -> o_at o = None /\ o_left o = true /\ o_keep o = false;
  ob_hand : o_hand o = true -> exists s0, o_at o = Some s0 /\ Star (o_beg o) s0 /\ (exists h k, c_ph s0 = PClose h k) /\ Star s0 (o_req o) /\ in_body (Q.rq_keep (c_rq (o_req o))) (o_req o) /\
    (o_keep o = true -> Q.rq_keep (c_rq (o_req o)) <> 0%Z);
  ob_open : o_left o = true -> Follows ls (o_beg o) (o_tb o);
  ob_done : o_left o = false -> accepted (o_req o) /\ exists l0 s0, o_at o = Some s0 /\ ls = l0 ++ [Life (o_beg o) s0 (o_req o) (o_tb o) (K0 ++ g)] }.
Definition Between (ls : list life) (g : list Z) (nx : option SE.kept) : Prop :=
  match nx with None => ls = [] /\ g = [] | Some x => exists l0 l, ls = l0 ++ [l] /\ Handed l x /\ l_te l = K0 ++ g end.
Definition Inv (j : jst) : Prop := Chain (j_lives j) /\ match j_cur j with Some o => ObjOk (j_lives j) (j_got j) o | None => Between (j_lives j) (j_got j) (j_next j) end.
Lemma hand_of ls g o : ObjOk ls g o -> o_left o = false -> o_hand o = true.
Proof. intros [_ _ Y _ _ _] L. destruct (o_hand o); [reflexivity|]. destruct (Y eq_refl) as (_ & X & _). congruence. Qed.
Theorem inv j : jrun j -> Inv j.
Proof.
  induction 1 as [|j j' _ (Ch & IH) S]; [split; [constructor|split; reflexivity]|]. destruct S; unfold Inv in *; cbn [j_cur j_next j_got j_lives] in *.
  - (* new *) split; [exact Ch|]. split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb]; try discriminate.
    + constructor.
    + exists []. rewrite !app_nil_r. auto.
    + auto.
    + intros _. unfold Between in IH. destruct nx as [x|].
      * destruct IH as (l0 & l & -> & Ha & Te). inversion H as [|? q Ir]; subst. rewrite app_nil_r. match goal with X : l_te l = _ |- _ => rewrite <- X end. econstructor; [exact Ha|constructor; exact Ir].
      * destruct IH as (-> & ->). cbn [app]. constructor. exact H.
  - (* a step of the caller *) split; [exact Ch|]. pose proof IH as [R Rd Y Ha Op Dn]. assert (L : o_left o = true) by (destruct (o_left o) eqn:L; [reflexivity|destruct (Dn eq_refl) as (Ac & _); destruct (acc_stuck _ _ Ac H)]).
    split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb].
    + exact (cstar_trans _ _ _ _ _ _ _ _ _ R (cstar_one _ _ _ _ _ _ _ _ H)).
    + destruct Rd as (d0 & E1 & E2). exists (d0 ++ d). split; [rewrite H1, E1, <- app_assoc; reflexivity|rewrite app_assoc, E2, <- app_assoc; reflexivity].
    + exact Y.
    + intros Hd. destruct (Ha Hd) as (s0 & Ea & S0 & Ph & S1 & Ib & Kp). exists s0. pose proof (in_body_step _ _ _ _ _ _ _ _ _ Ib H) as Ib'. pose proof (proj1 Ib') as Ek. rewrite Ek.
      split; [exact Ea|]. split; [exact S0|]. split; [exact Ph|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ S1 (cstar_one _ _ _ _ _ _ _ _ H))|]. split; [exact Ib'|exact Kp].
    + exact Op.
    + congruence.
  - (* ngx_http_handler *) split; [exact Ch|]. destruct IH as [R Rd Y Ha Op Dn]. cbn [o_beg o_req o_hand o_left o_keep o_at o_tb] in *. pose proof (SClose C V Call Disp PCall KR h k q r lh tr H) as Sx.
    destruct (Y eq_refl) as (_ & Lf & _). subst lf. split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb]; try discriminate.
    + exact (cstar_trans _ _ _ _ _ _ _ _ _ R (cstar_one _ _ _ _ _ _ _ _ Sx)).
    + replace (got (c_ph (St (body_of q h k) (with_keep q r) lh (tr ++ [CaClose])))) with (HSC.h_w h); [exact Rd|]. cbn [c_ph]. unfold body_of. destruct (_ =? 1)%Z; [reflexivity|]. destruct (_ <? 0)%Z; reflexivity.
    + intros _. eexists. split; [reflexivity|]. split; [exact R|]. split; [cbn [c_ph]; eauto|]. split; [exact (cstar_one _ _ _ _ _ _ _ _ Sx)|]. cbn [c_rq with_keep Q.rq_keep]. split.
      * split; [reflexivity|]. cbn [c_ph]. unfold body_of. destruct (_ =? 1)%Z; [exact I|]. destruct (_ <? 0)%Z; exact I.
      * intros B E. rewrite E in B. discriminate B.
    + exact Op.
  - (* cleared *) split; [exact Ch|]. destruct IH as [R Rd Y Ha Op Dn]. split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb]; try assumption.
    + intros X. destruct (Y X) as (A & B & _). auto.
    + intros X. destruct (Ha X) as (s0 & A1 & A2 & A3 & A4 & A5 & _). exists s0. repeat (split; [assumption|]). discriminate.
  - (* the body is at its end *) destruct IH as [R Rd Y Ha Op Dn]. cbn [o_beg o_req o_hand o_left o_keep o_at o_tb] in *. destruct (Ha eq_refl) as (s1 & Ea & S0 & Ph & S1 & Ib & Kp). injection Ea as <-. split.
    + apply ChS; [exact Ch|exact (Op eq_refl)|]. split; cbn [l_beg l_at l_end l_tb l_te]; assumption.
    + split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb]; try assumption; try discriminate.
      * intros _. split; [exact H|]. exists ls, s0. auto.
  - split; [exact Ch|]. destruct IH as [R Rd Y Ha Op Dn]. split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb] in *; assumption.
  - split; [exact Ch|]. destruct IH as [R Rd Y Ha Op Dn]. split; cbn [o_beg o_req o_hand o_left o_keep o_at o_tb] in *; assumption.
  - split; [exact Ch|exact IH].
  - (* keepalive *) split; [exact Ch|]. destruct IH as [R Rd Y Ha Op Dn]. cbn [o_beg o_req o_hand o_left o_keep o_at o_tb] in *. destruct (Ha eq_refl) as (s1 & Ea & _ & _ & _ & _ & Kp). injection Ea as <-. destruct (Dn eq_refl) as (_ & l0 & s1 & Ea & El). injection Ea as <-.
    exists l0. eexists. split; [exact El|]. split; [|reflexivity]. split; cbn [l_at l_end]; auto.
  - split; [exact Ch|exact IH].
Qed.
Theorem requests j : jrun j -> Chain (j_lives j).
Proof. intros R. exact (proj1 (inv j R)). Qed.

(** ** The responses *)
Lemma seq_snoc m : seq 0 (S m) = seq 0 m ++ [m]. Proof. rewrite seq_S. reflexivity. Qed.
Lemma len_snoc {S : Type} (l : list S) x : length (l ++ [x]) = Datatypes.S (length l). Proof. rewrite length_app. cbn. lia. Qed.
Lemma gen_same (l : list (nat * bytes)) x : (length (l ++ [x]) =? length l) = false. Proof. apply Nat.eqb_neq. rewrite len_snoc. lia. Qed.
Theorem control j : jrun j -> exists n a, crun as_read (length (j_lives j)) (AnsL (j_lives j)) n (kept_bit j) a /\ shown j n.
Proof.
  induction 1 as [|j j' Rj (n & a & R & Sh) S]; [exists ns0, []; split; [constructor|repeat split]|]. pose proof (inv j Rj) as (_ & Iv).
  assert (Go : forall k' n', nstep ngx (length (j_lives j)) (Under as_read (AnsL (j_lives j)) (kept_bit j)) n n' -> (n_obj n <> None -> n_obj n' = None -> kept_bit j = true) ->
    (k' = true -> (kept_bit j = true /\ n_obj n' = n_obj n) \/ (n_hand n = false /\ n_hand n' = true)) -> exists a', crun as_read (length (j_lives j)) (AnsL (j_lives j)) n' k' a').
  { intros k' n' S' U D. eexists. exact (CRS _ _ _ n (kept_bit j) a n' k' R S' (fun _ => U) (fun _ => D)). }
  destruct n as [ob hd lf sn rs ot ov wi ow ac gn]. unfold shown in Sh. cbn [n_over n_out n_wire n_acc n_obj n_own n_hand n_left n_sent n_rest] in Sh.
  destruct S; cbn [j_cur j_next j_out j_over j_got j_wire j_lives o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb kept_bit] in *.
  - destruct Sh as (-> & -> & -> & -> & -> & -> & -> & -> & -> & ->). set (m := length ls) in *.
    destruct (Go false (Nst (Some m) false true false [] out false w (seq 0 m ++ [m]) (seq 0 m) gn)) as (a' & R'); [apply NNew; [reflexivity|reflexivity|]; cbn; rewrite in_seq; lia|cbn; congruence|discriminate|].
    exists (Nst (Some m) false true false [] out false w (seq 0 m ++ [m]) (seq 0 m) gn), a'. split; [exact R'|]. repeat split; cbn; try lia; [f_equal; lia|rewrite <- seq_snoc; reflexivity].
  - eexists _, a. split; [exact R|]. exact Sh.
  - destruct Sh as (-> & -> & -> & -> & -> & -> & -> & -> & P & -> & ->). destruct (ob_young _ _ _ Iv eq_refl) as (_ & Lf & _). cbn in Lf. subst lf0.
    match goal with |- exists n a, crun _ _ _ n ?k a /\ _ => destruct (Go k (Nst (Some (S (length ls) - 1)) true true sn0 rs0 out false w (seq 0 (S (length ls))) (seq 0 (length ls)) gn)) as (a' & R') end;
      [refine (NHand _ _ _ (Nst _ false _ _ _ _ _ _ _ _ _) _ eq_refl eq_refl eq_refl)|discriminate|intros _; right; split; reflexivity|]. eexists _, a'. split; [exact R'|]. repeat split; cbn; auto.
  - eexists _, a. split; [exact (crun_low _ _ _ _ _ _ R)|]. exact Sh.
  - destruct Sh as (-> & -> & -> & -> & -> & -> & -> & -> & P & -> & ->). rewrite len_snoc. set (m := length ls) in *.
    assert (R1 : crun as_read (S m) (AnsL (ls ++ [Life bg s0 s tb (K0 ++ g)])) (Nst (Some (S m - 1)) true true sn0 rs0 out false w (seq 0 (S m)) (seq 0 m) gn) kp a) by (refine (crun_more _ _ _ _ _ _ _ _ _ _ R); [lia|intros; apply ans_more; assumption]).
    eexists _, _. split.
    + refine (CRS _ _ _ _ kp a _ kp R1 (NBody _ _ _ (Nst _ _ _ _ _ _ _ _ _ _ _) _ eq_refl eq_refl eq_refl eq_refl _) _ _); first [cbn; rewrite length_seq; lia|cbn; discriminate|intros _ ->; left; split; reflexivity].
    + unfold shown. cbn [j_cur j_out j_over j_wire j_lives o_hand o_left o_sent o_rest n_over n_out n_wire n_acc n_obj n_own n_hand n_left n_sent n_rest]. rewrite len_snoc. fold m. replace (S m - 1) with m by lia. rewrite <- seq_snoc. repeat split. lia.
  - destruct Sh as (-> & -> & -> & -> & -> & -> & -> & -> & P & -> & ->). destruct (ob_done _ _ _ Iv eq_refl) as (_ & l0 & s0 & _ & El). cbn [o_beg o_req o_tb] in El.
    match goal with |- exists n a, crun _ _ _ n ?k a /\ _ => destruct (Go k (Nst (Some (length ls - 1)) true false true b (out ++ h) false w (seq 0 (length ls)) (seq 0 (length ls)) (gn ++ [(length ls - 1, h ++ b)]))) as (a' & R') end.
    + refine (NHead _ _ _ (Nst _ _ _ _ _ _ _ _ _ _ _) _ (length ls - 1) h b eq_refl eq_refl eq_refl eq_refl H3 (fun _ => eq_refl) (fun _ => eq_refl) _ _).
      * cbn [n_own]. rewrite nth_error_nth' with (d := 0) by (rewrite length_seq; lia). rewrite seq_nth by lia. reflexivity.
      * exists (nr_keep r). split; [|intros _; exact H1]. eexists _, d, r. split; [rewrite El, len_snoc, Nat.sub_1_r; cbn [Nat.pred]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn [l_end]. auto.
    + discriminate.
    + intros ->. left. split; reflexivity.
    + eexists _, a'. split; [exact R'|]. repeat split; cbn; auto.
  - destruct Sh as (-> & -> & -> & -> & -> & -> & -> & -> & P & -> & ->).
    match goal with |- exists n a, crun _ _ _ n ?k a /\ _ => destruct (Go k (Nst (Some ((if lf0 then S (length ls) else length ls) - 1)) hd0 lf0 sn0 y (out ++ x) false w (seq 0 (if lf0 then S (length ls) else length ls)) (seq 0 (length ls)) gn)) as (a' & R') end;
      [refine (NPass _ _ _ (Nst _ _ _ _ _ _ _ _ _ _ _) _ x y eq_refl eq_refl eq_refl H)|discriminate|intros ->; left; split; reflexivity|]. eexists _, a'. split; [exact R'|]. repeat split; cbn; auto.
  - destruct Sh as (-> & -> & -> & -> & Sh).
    match goal with |- exists n a, crun _ _ _ n ?k a /\ _ => destruct (Go k (Nst ob hd lf sn rs y false (w ++ x) ow (seq 0 (length ls)) gn)) as (a' & R') end;
      [refine (NSend _ _ _ (Nst _ _ _ _ _ _ _ _ _ _ _) x y eq_refl eq_refl H)|cbn; congruence|intros X; left; split; [exact X|reflexivity]|]. eexists _, a'. split; [exact R'|]. repeat split; cbn; auto; apply Sh.
  - destruct Sh as (-> & -> & -> & -> & -> & -> & -> & -> & P & -> & ->).
    destruct (Go false (Nst None false false false [] [] false w (seq 0 (length ls)) (seq 0 (length ls)) gn)) as (a' & R');
      [refine (NKeep _ _ _ (Nst _ _ _ _ _ _ _ _ _ _ _) _ eq_refl eq_refl eq_refl eq_refl (fun _ => eq_refl) (fun _ => conj eq_refl eq_refl))|reflexivity|discriminate|]. eexists _, a'. split; [exact R'|]. repeat split.
  - destruct Sh as (-> & -> & -> & -> & Sh).
    match goal with |- exists n a, crun _ _ _ n ?k a /\ _ => destruct (Go k (Nst ob hd lf sn rs out true w ow (seq 0 (length ls)) gn)) as (a' & R') end;
      [refine (NClose _ _ _ (Nst _ _ _ _ _ _ _ _ _ _ _) eq_refl)|cbn; congruence|intros X; left; split; [exact X|reflexivity]|]. eexists _, a'. split; [exact R'|]. repeat split; cbn; auto; apply Sh.
Qed.

(** ** Two lives are an execution of [NgxTwo] *)
Lemma chain_snoc ls l : Chain (ls ++ [l]) -> Chain ls /\ Follows ls (l_beg l) (l_tb l) /\ LifeOk l.
Proof. intros X. inversion X as [E|ls' l' A B D E]; [destruct ls; discriminate E|]. apply app_inj_tail in E. destruct E as (-> & ->). auto. Qed.
Lemma follows_snoc ls l s d : Follows (ls ++ [l]) s d -> exists x, Handed l x /\ Begins (Some x) s [] /\ d = l_te l.
Proof. intros X. inversion X as [? ? A E|ls' l' x ? w A B E]; [destruct ls; discriminate E|]. apply app_inj_tail in E. destruct E as (-> & ->). exists x. inversion B; subst. auto. Qed.
Theorem two_exec l1 l2 w z : Chain [l1; l2] -> K0 ++ w = l_te l2 ++ z ->
  exists x e, TwoExec C V Call Disp PCall KR w e /\ TwoRepr IR BR x e /\ Continuous e /\ e_k0 e = K0 /\ e_s1 e = l_end l1 /\ e_s2 e = l_end l2.
Proof.
  intros X W. apply (chain_snoc [l1] l2) in X. destruct X as (X & F2 & O2). apply (chain_snoc [] l1) in X. destruct X as (_ & F1 & O1).
  apply (follows_snoc [] l1) in F2. destruct F2 as (x & Ha & B2 & T2). inversion F1 as [s0 w1 B1 E0 E1 E2|? ? ? ? ? ? ? E]; [|match type of E with ?a ++ _ = _ => destruct a; discriminate E end].
  inversion B1 as [i q1 w' Ii Iq Ea Eb Ec|]; subst. inversion B2 as [|? q2 Iq2 Ea' Eb' Ec']; subst. destruct O1 as [H1 P1 Bd1 A1 (d1 & G1 & Te1)], O2 as [H2 P2 Bd2 A2 (d2 & G2 & Te2)]. destruct Ha as [Hb He Hs Hk].
  exists x, (mkExec K0 w1 q1 (l_at l1) (l_end l1) (firstn (SH.hd_used (SE.kp_hand x)) (SH.hd_before (SE.kp_hand x))) (SH.hd_next (SE.kp_hand x)) q2 (l_end l2)).
  rewrite <- Eb in H1, G1. rewrite <- Eb' in H2, G2.
  assert (T : l_te l1 = got (c_ph (l_end l1))) by (rewrite G1, Te1, <- E2; reflexivity).
  split; [|split; [|split; [exact Hs|auto]]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2]; auto.
    + exact (cstar_trans _ _ _ _ _ _ _ _ _ H2 Bd2).
    + exists (d2 ++ z). rewrite W, Te2, T2, T, <- app_assoc. reflexivity.
    + intros d G. exists z. rewrite G2 in G. cbn in G. rewrite <- app_assoc in G. do 2 apply app_inv_head in G. subst d. rewrite W, Te2, T2, T, Hs, <- app_assoc. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2]; eauto.
Qed.
(** What the connection had given when the last request was accepted is what
    it has given, up to its end. *)
Theorem read_so_far j ls l : jrun j -> j_lives j = ls ++ [l] -> exists z, K0 ++ j_got j = l_te l ++ z.
Proof.
  intros R E. pose proof (inv j R) as (_ & I). rewrite E in I. destruct (j_cur j) as [o|].
  - destruct I as [_ (d & _ & Er) _ _ Op Dn]. destruct (o_left o).
    + destruct (follows_snoc _ _ _ _ (Op eq_refl)) as (x & _ & _ & T). exists d. rewrite Er, T. reflexivity.
    + destruct (Dn eq_refl) as (_ & l0 & s0 & _ & El). apply app_inj_tail in El. destruct El as (_ & ->). exists []. cbn [l_te]. rewrite app_nil_r. reflexivity.
  - unfold Between in I. destruct (j_next j) as [x|]; [|destruct I as (I & _); destruct ls; discriminate I]. destruct I as (l0 & l' & El & _ & T). apply app_inj_tail in El. destruct El as (_ & ->). exists []. rewrite app_nil_r, T. reflexivity.
Qed.

(** *** IV666: an address says nothing.  Put the objects anywhere, all of them
    in one place if wanted: it is a run all the same, with the same lives and
    the same octets.  So a life is counted, and is not known by its place. *)
Definition placed (f : nat -> nat) (j : jst) : jst :=
  J (match j_cur j with Some o => Some (Obj (f (o_adr o)) (o_req o) (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o)) | None => None end) (j_next j) (j_out j) (j_over j) (j_got j) (j_wire j) (j_lives j).
Theorem any_place f j : jrun j -> jrun (placed f j).
Proof.
  induction 1 as [|j j' _ IH S]; [constructor|]. apply (JRS _ _ IH). destruct S; unfold placed; cbn [j_cur j_next j_out j_over j_got j_wire j_lives o_adr o_req o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb]; try (constructor; assumption); try (econstructor; eassumption).
  - exact (JReq (Obj (f (o_adr o)) (o_req o) (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o)) nx out g w ls s d H H0 H1).
  - exact (JDrop (Obj (f (o_adr o)) (o_req o) (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o)) nx out g w ls).
Qed.

(** ** Back: from an execution of [NgxTwo] to a run of two lives *)
Lemma enters s s' h k : c_ph s = PClose h k -> Step s s' -> in_body (Q.rq_keep (c_rq s')) s'.
Proof.
  intros E X. destruct X; cbn [c_ph] in E; try discriminate E; (split; [reflexivity|]); cbn [c_ph]; try exact I. unfold body_of. destruct (_ =? 1)%Z; [exact I|]. destruct (_ <? 0)%Z; exact I.
Qed.
Lemma step_from s s' s1 h k : c_ph s = PClose h k -> Step s s' -> Star s' s1 -> accepted s1 -> exists r, KR (Q.ka_of (c_rq s)) r /\ s' = St (body_of (c_rq s) h k) (with_keep (c_rq s) r) (c_ls s) (c_tr s ++ [CaClose]).
Proof.
  intros E X R (W & pos & out & A). destruct X; cbn [c_ph c_rq c_ls c_tr] in *; try discriminate E; [injection E as -> ->; eexists; split; [eassumption|reflexivity]|].
  exfalso. inversion R as [s E1 E2|s s1' s3 X _]; subst; [cbn [c_ph] in A; discriminate A|]. exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X).
Qed.
Lemma head_only s s0 h0 k0 : Star s s0 -> c_ph s0 = PClose h0 k0 -> s = s0 \/ exists s', Step s s' /\ Star s' s0 /\ forall h k, c_ph s <> PClose h k.
Proof.
  intros R E. destruct R as [s|s s' s0 X R]; [auto|]. right. exists s'. split; [exact X|]. split; [exact R|]. intros h k Q. pose proof (in_body_star _ _ _ _ _ _ _ _ _ R (enters _ _ _ _ Q X)) as (_ & N). rewrite E in N. exact N.
Qed.
Definition with_req (o : obj) (s : cst) : obj := Obj (o_adr o) s (o_hand o) (o_left o) (o_sent o) (o_rest o) (o_keep o) (o_beg o) (o_at o) (o_tb o).
(** Up to the end of the body: along any property of the states that lasts
    while no response is given and nothing is written. *)
Section Along.
Variable P : jst -> Prop.
Hypothesis Pq : forall j j', P j -> jstep j j' -> j_wire j' = j_wire j -> (exists o, j_cur j' = Some o /\ o_sent o = false) -> P j'.
Lemma lets_along s s1 : Star s s1 -> forall o nx out g w ls, o_req o = s -> o_sent o = false -> (forall m, Star s m -> Star m s1 -> m = s1 \/ forall h k, c_ph m <> PClose h k) -> P (J (Some o) nx out false g w ls) ->
  exists e, got (c_ph s1) = got (c_ph s) ++ e /\ P (J (Some (with_req o s1)) nx out false (g ++ e) w ls).
Proof.
  induction 1 as [s|s s' s1 X R IH]; intros o nx out g w ls Eo So N J.
  - exists []. rewrite !app_nil_r. split; [reflexivity|]. subst s. destruct o; exact J.
  - destruct (step_reads _ _ _ _ _ _ _ _ X) as (d & Ed & _).
    destruct (N s (CS0 _ _ _ _ _ _ s) (CS1 _ _ _ _ _ _ s s' s1 X R)) as [->|Ns].
    + exists []. rewrite !app_nil_r. split; [reflexivity|]. subst s1. destruct o; exact J.
    + subst s. pose proof (Pq _ _ J (JReq o nx out g w ls s' d X Ns Ed) eq_refl ltac:(eexists; split; [reflexivity|exact So])) as J1. destruct (IH (with_req o s') nx out (g ++ d) w ls eq_refl So) as (e & Ee & J2); [|exact J1|].
      * intros m R1 R2. exact (N m (CS1 _ _ _ _ _ _ _ s' m X R1) R2).
      * exists (d ++ e). split; [rewrite Ee, Ed, app_assoc; reflexivity|]. rewrite app_assoc. exact J2.
Qed.
Lemma life_along a nx out g w ls s d s0 s1 : P (J None nx out false g w ls) -> Begins nx s d -> Star s s0 -> (exists h k, c_ph s0 = PClose h k) -> Star s0 s1 -> accepted s1 ->
  exists e, got (c_ph s1) = got (c_ph s) ++ e /\ P (J (Some (Obj a s1 true false false [] (negb (Q.rq_keep (c_rq s1) =? 0)%Z) s (Some s0) (K0 ++ g ++ d))) nx out false (g ++ d ++ e) w (ls ++ [Life s s0 s1 (K0 ++ g ++ d) (K0 ++ g ++ d ++ e)])).
Proof.
  intros J B R0 (h & k & E0) R1 Ac. pose proof (Pq _ _ J (JNew nx out g w ls a s d B) eq_refl ltac:(eexists; split; reflexivity)) as J1.
  assert (N1 : forall m, Star s m -> Star m s0 -> m = s0 \/ forall h k, c_ph m <> PClose h k).
  { intros m _ R. destruct (head_only _ _ _ _ R E0) as [Q|(? & _ & _ & N)]; auto. }
  destruct (lets_along s s0 R0 (Obj a s false true false [] false s None (K0 ++ g ++ d)) nx out (g ++ d) w ls eq_refl eq_refl N1 J1) as (e0 & G0 & J2).
  destruct R1 as [s0|s0 s' s1 X R1]; [destruct Ac as (? & ? & ? & Ac); congruence|]. destruct (step_from _ _ _ _ _ E0 X R1 Ac) as (r & Kr & Es). pose proof (enters _ _ _ _ E0 X) as Ib.
  destruct s0 as [ph q lh tr]. cbn [c_ph c_rq c_ls c_tr] in *. subst ph. cbn [with_req o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in J2. unfold with_req in J2. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in J2.
  pose proof (Pq _ _ J2 (JHand a h k q lh tr true false [] false s None _ _ _ _ _ _ r Kr) eq_refl ltac:(eexists; split; reflexivity)) as J3. rewrite <- Es in J3.
  assert (Gs : got (c_ph s') = HSC.h_w h) by (rewrite Es; cbn [c_ph]; unfold body_of; destruct (_ =? 1)%Z; [reflexivity|]; destruct (_ <? 0)%Z; reflexivity).
  assert (N2 : forall m, Star s' m -> Star m s1 -> m = s1 \/ forall h k, c_ph m <> PClose h k).
  { intros m R _. right. intros h1 k1 Q. destruct (in_body_star _ _ _ _ _ _ _ _ _ R Ib) as (_ & N). rewrite Q in N. exact N. }
  destruct (lets_along s' s1 R1 (Obj a s' true true false [] (negb (r =? 0)%Z) s (Some (St (PClose h k) q lh tr)) (K0 ++ g ++ d)) nx out ((g ++ d) ++ e0) w ls eq_refl eq_refl N2 J3) as (e1 & G1 & J4).
  unfold with_req in J4. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in J4. pose proof (Pq _ _ J4 (JBody a s1 false [] _ s _ _ _ _ _ _ _ Ac) eq_refl ltac:(eexists; split; reflexivity)) as J5.
  assert (Kk : Q.rq_keep (c_rq s1) = r) by (rewrite (proj1 (in_body_star _ _ _ _ _ _ _ _ _ R1 Ib)), Es; reflexivity).
  exists (e0 ++ e1). split; [rewrite G1, Gs; cbn [got] in G0; rewrite G0, app_assoc; reflexivity|]. rewrite Kk, !app_assoc in *. rewrite <- !app_assoc in *. exact J5.
Qed.
End Along.
Lemma lets s s1 : Star s s1 -> forall o nx out g w ls, o_req o = s -> o_sent o = false -> (forall m, Star s m -> Star m s1 -> m = s1 \/ forall h k, c_ph m <> PClose h k) -> jrun (J (Some o) nx out false g w ls) ->
  exists e, got (c_ph s1) = got (c_ph s) ++ e /\ jrun (J (Some (with_req o s1)) nx out false (g ++ e) w ls).
Proof. exact (lets_along jrun (fun j j' R S _ _ => JRS j j' R S) s s1). Qed.
Lemma one_life a nx out g w ls s d s0 s1 : jrun (J None nx out false g w ls) -> Begins nx s d -> Star s s0 -> (exists h k, c_ph s0 = PClose h k) -> Star s0 s1 -> accepted s1 ->
  exists e, got (c_ph s1) = got (c_ph s) ++ e /\ jrun (J (Some (Obj a s1 true false false [] (negb (Q.rq_keep (c_rq s1) =? 0)%Z) s (Some s0) (K0 ++ g ++ d))) nx out false (g ++ d ++ e) w (ls ++ [Life s s0 s1 (K0 ++ g ++ d) (K0 ++ g ++ d ++ e)])).
Proof. exact (life_along jrun (fun j j' R S _ _ => JRS j j' R S) a nx out g w ls s d s0 s1). Qed.
Lemma text_ne m r : ngx_text m r <> [].
Proof. discriminate. Qed.
Lemma answered a s kp bg at0 tb nx g w ls d r : jrun (J (Some (Obj a s true false false [] kp bg at0 tb)) nx [] false g w ls) -> Held s d -> nresp_ok r -> nr_keep r = kp ->
  jrun (J (Some (Obj a s true false true [] kp bg at0 tb)) nx [] false g (w ++ ngx_text (req_method d) r) ls).
Proof.
  intros J H O K. pose proof (JRS _ _ J (JHead a s kp bg at0 tb nx [] g w ls (ngx_text (req_method d) r) [] d r H O K (app_nil_r _) (text_ne _ _))) as J1. cbn [app] in J1.
  rewrite <- (app_nil_r (ngx_text (req_method d) r)) in J1 at 1. exact (JRS _ _ J1 (JSend _ nx (ngx_text (req_method d) r) [] g w ls (text_ne _ _))).
Qed.
(** The conditions besides those of [NgxTwo]: both requests have a value
    ([Held]), both responses are of the kind modelled, the first keeps the
    connection, the second announces what [r->keepalive] says, and the second
    request passes [ngx_http_handler].  The two lives are of the given
    execution: they end in its states [e_s1] and [e_s2]. *)
Theorem all_lives_of (a1 a2 : nat) w x e d1 d2 r1 r2 : TwoExec C V Call Disp PCall KR w e -> TwoRepr IR BR x e -> Continuous e -> e_k0 e = K0 -> Held (e_s1 e) d1 -> Held (e_s2 e) d2 -> nresp_ok r1 -> nresp_ok r2 ->
  nr_keep r1 = true -> nr_keep r2 = negb (Q.rq_keep (c_rq (e_s2 e)) =? 0)%Z -> (exists h k m, Star (start_in (e_k e) (e_r e) (e_q2 e)) m /\ c_ph m = PClose h k /\ Star m (e_s2 e)) ->
  exists j, jrun j /\ map l_beg (j_lives j) = [start_in K0 (e_w1 e) (e_q1 e); start_in (e_k e) (e_r e) (e_q2 e)] /\ map l_end (j_lives j) = [e_s1 e; e_s2 e] /\ j_wire j = ngx_text (req_method d1) r1 ++ ngx_text (req_method d2) r2 /\ exists z, w = j_got j ++ z.
Proof.
  intros [T1 T2 T3 T4 T5 T6 T7 T8 T9] [(i & Ii & Iq) Rc Re Ru Rr Rn] Co Ek H1 H2 O1 O2 K1 K2 (h & k & m & M1 & M2 & M3).
  destruct (one_life a1 None [] [] [] [] _ _ _ _ JR0 (BFirst _ _ _ Ii Iq) ltac:(rewrite Ek in T1; exact T1) T2 T3 T4) as (e1 & G1 & J1). cbn [app] in J1.
  replace (negb (Q.rq_keep (c_rq (e_s1 e)) =? 0)%Z) with true in J1 by (symmetry; apply negb_true_iff, Z.eqb_neq; exact T5).
  pose proof (JRS _ _ (answered _ _ _ _ _ _ _ _ _ _ _ _ J1 H1 O1 K1) (JKeep _ _ _ _ _ _ _ _ _ x Rc Re Co)) as J2. cbn [app] in J2.
  rewrite Ru, Rr in M1. destruct (one_life a2 _ _ _ _ _ _ _ _ _ J2 (BLater x _ Rn) M1 ltac:(eauto) M3 T7) as (e2 & G2 & J3). cbn [app] in J3.
  pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ J3 H2 O2 K2) as J4. eexists. split; [exact J4|]. cbn [j_lives j_wire j_got map l_beg l_end app]. split; [rewrite Ru, Rr; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  destruct (T9 e2) as (z & Ez); [rewrite G2, Ru, Rr; cbn; rewrite <- app_assoc; reflexivity|]. exists z. rewrite <- Co, G1, Ek in Ez. cbn in Ez. rewrite <- !app_assoc in Ez. apply app_inv_head in Ez. rewrite Ez, <- !app_assoc. reflexivity.
Qed.
Corollary all_lives (a1 a2 : nat) w x e d1 d2 r1 r2 : TwoExec C V Call Disp PCall KR w e -> TwoRepr IR BR x e -> Continuous e -> e_k0 e = K0 -> Held (e_s1 e) d1 -> Held (e_s2 e) d2 -> nresp_ok r1 -> nresp_ok r2 ->
  nr_keep r1 = true -> nr_keep r2 = negb (Q.rq_keep (c_rq (e_s2 e)) =? 0)%Z -> (exists h k m, Star (start_in (e_k e) (e_r e) (e_q2 e)) m /\ c_ph m = PClose h k /\ Star m (e_s2 e)) ->
  exists j, jrun j /\ length (j_lives j) = 2 /\ j_wire j = ngx_text (req_method d1) r1 ++ ngx_text (req_method d2) r2 /\ exists z, w = j_got j ++ z.
Proof.
  intros T R C0 E H1 H2 O1 O2 K1 K2 M. destruct (all_lives_of a1 a2 w x e d1 d2 r1 r2 T R C0 E H1 H2 O1 O2 K1 K2 M) as (j & J1 & _ & J2 & J3). exists j. split; [exact J1|]. split; [rewrite <- (length_map l_end), J2; reflexivity|exact J3].
Qed.
End RUN.
