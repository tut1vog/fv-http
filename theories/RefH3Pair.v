(** The closed system: the HTTP/3 client and the origin server of this
    repository on one QUIC connection.

    What one side hands over on a stream comes to the other in order,
    without change, and cut anywhere; the streams overtake one another as
    they like ([brings]).  A FIN comes after the last octet and once.  A
    side hears of the end of the connection once, at any moment after one
    of the two has closed it, or, if [cuts] is on, at any moment at all;
    what was on its way is then lost.  This is all that is asked of QUIC,
    and nothing is said about which event is next.

    In no such run does either program give up the connection or a stream
    ([joined]): what each writes is known ([RefH3Speak]), and it is what
    the other can take. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Verdict RefH3Speak.
Import ListNotations.

(** ** What the transport does *)
Definition finned es id := exists d, In (H3Came d) es /\ r3_sid d = id /\ r3_fin d = true.
Definition closes (acts : list action3) := exists code, In (H3Close code) acts.
(** What may come next to the side whose history is [q], when that of the
    other is [p]. Resets and refusals are carried like all else; that they
    do not occur is a result. *)
Inductive brings (cuts : bool) (p q : trace3) : event3 -> Prop :=
| B_begin : q = [] -> brings cuts p q (H3Begin alpn_h3)
| B_came d z : q <> [] -> ~ In H3Ends (events3 q) -> ~ finned (events3 q) (r3_sid d) ->
    heard (events3 q) (r3_sid d) ++ r3_data d ++ z = sent (acts3 p) (r3_sid d) ->
    r3_data d <> [] \/ r3_fin d = true -> (r3_fin d = true -> z = [] /\ ended_by (acts3 p) (r3_sid d)) -> brings cuts p q (H3Came d)
| B_reset id code : q <> [] -> ~ In H3Ends (events3 q) -> In (H3Drop id code) (acts3 p) -> brings cuts p q (H3Reset id code)
| B_stopped id code : q <> [] -> ~ In H3Ends (events3 q) -> In (H3Quit id code) (acts3 p) -> brings cuts p q (H3Stopped id code)
| B_ends : ~ In H3Ends (events3 q) -> cuts = true \/ closes (acts3 p) \/ closes (acts3 q) -> brings cuts p q H3Ends.
(** One history of both; [true] stands for the server. *)
Definition history := list (bool * (event3 * list action3)).
Definition of3 who (t : history) : trace3 := flat_map (fun x => if Bool.eqb who (fst x) then [snd x] else []) t.
Inductive closed3 (cuts : bool) c0 s0 : history -> conn3 -> conn3 -> Prop :=
| K_open : closed3 cuts c0 s0 [] c0 s0
| K_client t c s e : closed3 cuts c0 s0 t c s -> brings cuts (of3 true t) (of3 false t) e -> closed3 cuts c0 s0 (t ++ [(false,(e,snd (conn3_did c e)))]) (fst (conn3_did c e)) s
| K_server t c s e : closed3 cuts c0 s0 t c s -> brings cuts (of3 false t) (of3 true t) e -> closed3 cuts c0 s0 (t ++ [(true,(e,snd (conn3_did s e)))]) c (fst (conn3_did s e)).
Lemma of3_snoc who t x a : of3 who (t ++ [(x,a)]) = of3 who t ++ if Bool.eqb who x then [a] else [].
Proof. unfold of3. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Theorem closed3_runs cuts c0 s0 t c s : closed3 cuts c0 s0 t c s -> runs3 c0 (of3 false t) c /\ runs3 s0 (of3 true t) s.
Proof. induction 1 as [|t c s e _ [A B] _|t c s e _ [A B] _]; [split; constructor|..]; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite app_nil_r; split; auto; now constructor. Qed.

(** ** Where one program stands *)
Record under x0 ins (t : trace3) x : Prop := {
  un_some : t <> [];
  un_family : supplied (c_server x0) ins (events3 t);
  un_sound : sound (events3 t) (acts3 t) x;
  un_forth : forth x0 x;
  un_tidy : tidy (events3 t) x;
  un_uncut : c_server x0 = true -> c_cut x = None;
  un_mild : mild (acts3 t) }.
Definition running x0 ins t x := under x0 ins t x /\ c_life x = Running3 /\ Forall stream_act (acts3 t).
Inductive stands x0 ins : trace3 -> conn3 -> Prop :=
| ST_new : stands x0 ins [] x0
| ST_on t x : running x0 ins t x -> stands x0 ins t x
(** the client has its answers and has closed; what still comes is nothing to it *)
| ST_done t t2 x : under x0 ins t x -> c_server x0 = false -> done_with x (acts3 t) -> acts3 t2 = [] -> stands x0 ins (t ++ t2) x
(** the connection has ended *)
| ST_over t x : (t = [] /\ x = x0) \/ running x0 ins t x -> stands x0 ins (t ++ [(H3Ends,lost x)]) (with_life x Finished3).
Lemma acts3_app a b : acts3 (a ++ b) = acts3 a ++ acts3 b. Proof. apply flat_map_app. Qed.
Lemma events3_app a b : events3 (a ++ b) = events3 a ++ events3 b. Proof. apply map_app. Qed.
Lemma lost_apart x : Forall (fun a => ~ stream_act a) (lost x).
Proof. unfold lost. destruct (c_server x); repeat constructor. intros []. Qed.
Lemma speaks_still server outs acts y : speaks server outs acts -> Forall (fun a => ~ stream_act a) y -> speaks server outs (acts ++ y).
Proof.
  intros [A B C] F. pose proof F as F'. rewrite Forall_forall in F'. constructor.
  - intros id. rewrite (proj1 (sent_still acts y id F)). apply A.
  - intros id x I. rewrite (proj1 (sent_still acts y id F)). apply in_app_or in I as [I|I]; [exact (B _ _ I)|destruct (F' _ I); constructor].
  - intros id code. split; intros I; apply in_app_or in I as [I|I]; try exact (proj1 (C id code) I); try exact (proj2 (C id code) I); destruct (F' _ I); constructor.
Qed.
Lemma under_speaks x0 ins outs t x : party x0 ins outs -> under x0 ins t x -> speaks (c_server x0) outs (acts3 t).
Proof. intros P [_ F S Fo T C M]. destruct (pa_says _ _ _ P _ _ _ S Fo F T C) as (A & B & _). constructor; auto. Qed.
Lemma speaks_none server outs : speaks server outs [].
Proof. constructor; [intros id; now left|intros id x []|intros id code; split; intros []]. Qed.
Theorem stands_speaks x0 ins outs t x : party x0 ins outs -> stands x0 ins t x -> speaks (c_server x0) outs (acts3 t).
Proof.
  intros P [|t' x' [U _]|t1 t2 x' U _ _ E|t' x' [[-> _]|[U _]]]; rewrite ?acts3_app, ?E, ?app_nil_r.
  - apply speaks_none.
  - exact (under_speaks _ _ _ _ _ P U).
  - exact (under_speaks _ _ _ _ _ P U).
  - apply speaks_still; [apply speaks_none|]. unfold acts3. cbn. rewrite app_nil_r. apply lost_apart.
  - apply speaks_still; [exact (under_speaks _ _ _ _ _ P U)|]. unfold acts3. cbn. rewrite app_nil_r. apply lost_apart.
Qed.
Lemma stands_never x0 ins t x : opened3 x0 -> stands x0 ins t x -> forall w, c_life x <> Failed3 w.
Proof. intros Op [|t' x' (_ & L & _)|t1 t2 x' _ _ [L _] _|t' x' _] w E; try congruence; [rewrite (proj1 (opened_fresh _ Op)) in E; discriminate|discriminate E]. Qed.

(** What comes from such a peer belongs to the family. *)
Lemma brought_family server ins p q d cuts : speaks (negb server) ins (acts3 p) -> supplied server ins (events3 q) -> brings cuts p q (H3Came d) -> supplied server ins (events3 q ++ [H3Came d]).
Proof.
  intros [Sp En _] S B. inversion B as [|d' z Ne _ _ E Some Fin| | |]; subst d'. apply SU_came; [exact S|destruct q; [now destruct Ne|discriminate]|].
  assert (H : heard (events3 q ++ [H3Came d]) (r3_sid d) ++ z = sent (acts3 p) (r3_sid d)) by (rewrite heard_snoc; cbn [heard1]; now rewrite Nat.eqb_refl, <- app_assoc).
  destruct (r3_fin d) eqn:F.
  - destruct (Fin eq_refl) as [-> (x & I)]. destruct (En _ _ I) as (ps & P & W). rewrite app_nil_r in H. left. exists ps. split; [exact P|]. rewrite H, W. split; [exists []; now rewrite app_nil_r|auto].
  - destruct Some as [D|]; [|discriminate]. destruct (Sp (r3_sid d)) as [N|[(ps & P & W)|[[I W]|[I W]]]].
    + exfalso. rewrite N in E. apply app_eq_nil in E as [_ E]. now apply app_eq_nil in E as [E _].
    + left. exists ps. split; [exact P|]. split; [exists z; now rewrite H|congruence].
    + right. exists my_hello. split; [left; auto|]. split; [exists z; now rewrite H|congruence].
    + right. exists (vint 3). split; [right; left; auto|]. split; [exists z; now rewrite H|congruence].
Qed.
Lemma acts_mild acts a e x : mild acts -> Forall (act_ok e x) a -> (forall e a, act_ok e x a -> forall id code, a <> H3Drop id code /\ a <> H3Quit id code) -> mild (acts ++ a).
Proof.
  intros M F H id code. rewrite Forall_forall in F. split; intros I; apply in_app_or in I as [I|I]; try exact (proj1 (M id code) I); try exact (proj2 (M id code) I).
  - exact (proj1 (H _ _ (F _ I) id code) eq_refl).
  - exact (proj2 (H _ _ (F _ I) id code) eq_refl).
Qed.
Lemma stands_on x0 ins t x a0 a : under x0 ins t x -> acts3 t = a0 ++ a -> Forall stream_act a0 -> (c_life x = Running3 /\ Forall stream_act a) \/ done_with x a -> stands x0 ins t x.
Proof.
  intros U E F0 D. pose proof (un_forth _ _ _ _ U) as (Sv & _). destruct D as [[L F]|(L & a1 & -> & F)].
  - apply ST_on. split; [exact U|]. split; [exact L|]. rewrite E. now apply Forall_app.
  - rewrite <- (app_nil_r t). apply ST_done; auto.
    + pose proof (so_life _ _ _ (un_sound _ _ _ _ U)) as Lf. unfold lifeful in Lf. rewrite Sv in Lf. destruct (c_server x0); [congruence|reflexivity].
    + split; [exact L|]. exists (a0 ++ a1). split; [now rewrite E, app_assoc|now apply Forall_app].
Qed.
Theorem stands_step cuts x0 ins outs p t x e : party x0 ins outs -> runs3 x0 t x -> stands x0 ins t x -> speaks (negb (c_server x0)) ins (acts3 p) -> brings cuts p t e ->
  stands x0 ins (t ++ [(e,snd (conn3_did x e))]) (fst (conn3_did x e)).
Proof.
  intros Pa R St Sp B. pose proof (pa_opened _ _ _ Pa) as Op. destruct (opened_fresh _ Op) as (W0 & M0 & G0 & _).
  assert (Known : forall e', brings cuts p t e' -> t <> [] -> e' = H3Ends \/ exists d, e' = H3Came d).
  { intros e' [Z|d z|id code _ _ I|id code _ _ I|]; [intros X; now destruct X|eauto|destruct (proj1 (sp_never _ _ _ Sp id code) I)|destruct (proj2 (sp_never _ _ _ Sp id code) I)|now left]. }
  inversion St as [E1 E2|t' x' On E1 E2|t1 t2 x' U Sv D Q E1 E2|t' x' Z E1 E2]; subst.
  - (* it begins, or is cut off before *)
    inversion B as [_|d z Ne|id code Ne|id code Ne|_ _]; subst; try (now destruct Ne).
    + unfold conn3_did. rewrite W0, (proj2 (bytes_eqb_eq _ _) eq_refl). destruct (begin_right [] x alpn_h3 Op (fun _ => eq_refl)) as (c' & a & E & So & Fo). rewrite E. cbn [fst snd].
      destruct (begin_acts (H3Begin alpn_h3) [H3Begin alpn_h3] _ _ _ E M0 G0) as [Ac Ti]. pose proof (begin_ends x) as En. rewrite E in En. cbn [ends_so with_life c_life] in En.
      assert (Ct : c_server x = true -> c_cut c' = None).
      { intros Sv. unfold begin3 in E. cbn [and_then with_life c_server] in E. rewrite Sv in E. injection E as <- _. destruct Op as [(name & ->)|(name & jobs & O)]; [reflexivity|]. destruct (client_open _ _ _ O) as (-> & _). reflexivity. }
      apply stands_on with (a0 := []) (a := a); [|unfold acts3; cbn; now rewrite app_nil_r|constructor|exact En].
      assert (Fa : supplied (c_server x) ins [H3Begin alpn_h3]) by constructor. destruct (pa_says _ _ _ Pa _ _ _ So Fo Fa Ti Ct) as (_ & _ & Mi).
      constructor; auto; [discriminate|unfold acts3; cbn [flat_map app snd]; rewrite app_nil_r; exact So|]. unfold acts3. cbn [flat_map app snd]. rewrite app_nil_r. apply (acts_mild [] a (H3Begin alpn_h3) c'); [intros id code; split; intros []|exact Ac|exact Mi].
    + unfold conn3_did. rewrite W0. cbn [fst snd]. apply (ST_over x ins [] x). now left.
  - (* it is running *)
    destruct On as (U & Rn & Fs). pose proof U as [Ne Fa So Fo Ti Ct Mi].
    destruct (Known _ B Ne) as [->|(d & ->)].
    { unfold conn3_did. rewrite Rn. cbn [fst snd]. apply ST_over. right. split; [exact U|auto]. }
    pose proof (brought_family _ _ _ _ _ _ Sp Fa B) as Fa'. assert (Al : alive x0 t x) by (right; auto).
    pose proof (live_right _ _ _ (H3Came d) So Rn) as L. pose proof (live_acts _ _ _ (H3Came d) So Rn) as A. pose proof (live_ends x (H3Came d)) as En. unfold conn3_did. rewrite Rn.
    destruct (live_step x (H3Came d)) as [c' a|w] eqn:Ls; [|destruct (supplied_lives _ _ _ _ _ w Op (pa_script _ _ _ Pa) R Al Fa'); unfold stopped; rewrite Rn; split; [exact Ls|discriminate]].
    cbn [fst snd]. destruct L as [S' F'], A as (T' & _ & A'). specialize (T' Ti). assert (Fo' : forth x0 c') by now apply forth_trans with x.
    assert (Ct' : c_server x0 = true -> c_cut c' = None).
    { intros Sv. pose proof (R3_step _ _ _ (H3Came d) R) as R'. unfold conn3_did in R'. rewrite Rn, Ls in R'. cbn [fst snd] in R'. pose proof (so_life _ _ _ S') as Lf. unfold lifeful in Lf. rewrite (proj1 Fo'), Sv in Lf.
      apply (proj2 (run_closing _ _ _ Op R' Lf)). rewrite events3_snoc. intros I. destruct (supplied_events _ _ _ Fa' _ I) as [X|(q & X)]; discriminate. }
    apply stands_on with (a0 := acts3 t) (a := a); [|apply acts3_snoc|exact Fs|rewrite <- Rn; exact En].
    destruct (pa_says _ _ _ Pa _ _ _ S' Fo' Fa' T' Ct') as (_ & _ & Mi').
    constructor; rewrite ?events3_snoc, ?acts3_snoc; auto; [destruct t; discriminate|]. exact (acts_mild _ _ _ _ Mi A' Mi').
  - (* it has closed *)
    unfold conn3_did. rewrite (proj1 D). cbn [fst snd]. rewrite <- app_assoc. apply ST_done; auto. rewrite acts3_app, Q. reflexivity.
  - (* it knows that the connection has ended *)
    exfalso. assert (I : In H3Ends (events3 (t' ++ [(H3Ends,lost x')]))) by (rewrite events3_snoc; apply in_or_app; right; now left).
    inversion B as [Z0|d z _ N|id code _ N|id code _ N|N]; try contradiction. now destruct t'.
Qed.

(** ** What is on its way *)
Definition flows (p q : trace3) := forall id, (exists z, heard (events3 q) id ++ z = sent (acts3 p) id) /\
  (finned (events3 q) id -> heard (events3 q) id = sent (acts3 p) id /\ ended_by (acts3 p) id).
Lemma finned_snoc es e id : finned (es ++ [e]) id -> finned es id \/ exists d, e = H3Came d /\ r3_sid d = id /\ r3_fin d = true.
Proof. intros (d & I & A). apply in_app_or in I as [I|[I|[]]]; [left|right]; exists d; auto. Qed.
Lemma flows_read cuts p q e a : flows p q -> brings cuts p q e -> flows p (q ++ [(e,a)]).
Proof.
  intros F B id. rewrite events3_snoc, heard_snoc. destruct (F id) as [(z & Z) Fi].
  assert (Calm : heard1 id e = [] -> (forall d, e = H3Came d -> r3_sid d <> id) -> (exists z0, (heard (events3 q) id ++ heard1 id e) ++ z0 = sent (acts3 p) id) /\ (finned (events3 q ++ [e]) id -> heard (events3 q) id ++ heard1 id e = sent (acts3 p) id /\ ended_by (acts3 p) id)).
  { intros E N. rewrite E, app_nil_r. split; [eauto|]. intros X. apply finned_snoc in X as [X|(d & X & Y & _)]; [auto|destruct (N _ X Y)]. }
  destruct B as [|d z' Ne N Nf E Some Fin| | |]; try (apply Calm; [reflexivity|discriminate]).
  destruct (Nat.eq_dec (r3_sid d) id) as [<-|N1]; [|apply Calm; [cbn; now rewrite (proj2 (Nat.eqb_neq _ _) N1)|intros d' [= <-]; exact N1]].
  cbn [heard1]. rewrite Nat.eqb_refl. split; [exists z'; now rewrite <- app_assoc|]. intros X. apply finned_snoc in X as [X|(d' & [= <-] & _ & X)]; [contradiction|]. destruct (Fin X) as [-> I]. rewrite app_nil_r in E. auto.
Qed.
Lemma flows_write server outs p q e a : flows p q -> speaks server outs (acts3 p) -> speaks server outs (acts3 (p ++ [(e,a)])) -> flows (p ++ [(e,a)]) q.
Proof.
  intros F S S' id. destruct (F id) as [(z & Z) Fi]. rewrite acts3_snoc in *. split; [exists (z ++ sent a id); now rewrite sent_app, app_assoc, Z|].
  intros X. destruct (Fi X) as [A (x & I)]. assert (I' : In (H3Send id x true) (acts3 p ++ a)) by (apply in_or_app; now left). split; [|exists x; exact I'].
  destruct (sp_ends _ _ _ S _ _ I) as (ps & P & W), (sp_ends _ _ _ S' _ _ I') as (ps' & P' & W'). congruence.
Qed.

(** ** Both sides *)
Section Both.
Variables (here there : bytes) (jobs : list job3) (c0 : conn3).
Hypothesis Oc : conn3_client there jobs = Some c0.
Let s0 := conn3_server here.
Lemma jobs_good : forallb (job3_ok there) jobs = true.
Proof. exact (proj1 (proj2 (client_open _ _ _ Oc))). Qed.
Lemma party_c : party c0 (down here there jobs) (up there jobs). Proof. exact (client_party _ _ _ _ Oc). Qed.
Lemma party_s : party s0 (up there jobs) (down here there jobs). Proof. exact (server_party _ _ _ jobs_good). Qed.
Lemma client_side : c_server c0 = false. Proof. destruct (client_open _ _ _ Oc) as [-> _]. reflexivity. Qed.
Record joined (t : history) c s : Prop := {
  jo_runs : runs3 c0 (of3 false t) c /\ runs3 s0 (of3 true t) s;
  jo_client : stands c0 (down here there jobs) (of3 false t) c;
  jo_server : stands s0 (up there jobs) (of3 true t) s;
  jo_up : flows (of3 false t) (of3 true t);
  jo_down : flows (of3 true t) (of3 false t) }.
Lemma joined_says t c s : joined t c s -> speaks false (up there jobs) (acts3 (of3 false t)) /\ speaks true (down here there jobs) (acts3 (of3 true t)).
Proof. intros [_ A B _ _]. split; [pose proof (stands_speaks _ _ _ _ _ party_c A) as X; rewrite client_side in X; exact X|exact (stands_speaks _ _ _ _ _ party_s B)]. Qed.
Theorem closed3_joined cuts t c s : closed3 cuts c0 s0 t c s -> joined t c s.
Proof.
  intros C. induction C as [|t c s e C IH B|t c s e C IH B].
  - constructor; [split; constructor|constructor|constructor|..]; intros id; (split; [exists []; reflexivity|intros (d & [] & _)]).
  - pose proof (joined_says _ _ _ IH) as [Sc Ss]. destruct IH as [[Rc Rs] A1 A2 F1 F2].
    assert (A : stands c0 (down here there jobs) (of3 false t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e))) by (apply stands_step with (cuts := cuts) (outs := up there jobs) (p := of3 true t); auto; [apply party_c|now rewrite client_side]).
    pose proof (stands_speaks _ _ _ _ _ party_c A) as Sc'. rewrite client_side in Sc'.
    constructor; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite ?app_nil_r; auto; [split; [now constructor|exact Rs]|exact (flows_write _ _ _ _ _ _ F1 Sc Sc')|exact (flows_read _ _ _ _ _ F2 B)].
  - pose proof (joined_says _ _ _ IH) as [Sc Ss]. destruct IH as [[Rc Rs] A1 A2 F1 F2].
    assert (A : stands s0 (up there jobs) (of3 true t ++ [(e,snd (conn3_did s e))]) (fst (conn3_did s e))) by (apply stands_step with (cuts := cuts) (outs := down here there jobs) (p := of3 false t); auto; apply party_s).
    pose proof (stands_speaks _ _ _ _ _ party_s A) as Ss'.
    constructor; rewrite !of3_snoc; cbn [Bool.eqb]; rewrite ?app_nil_r; auto; [split; [exact Rc|now constructor]|exact (flows_read _ _ _ _ _ F1 B)|exact (flows_write _ _ _ _ _ _ F2 Ss Ss')].
Qed.
End Both.
