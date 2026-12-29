(** * SD-2.0-X-A: which clauses are needed, where no past case says so

    Of the seven clauses of the core two are needed by past desyncs:
    [k_line] ([TRHistPart]) and [k_answer] ([TRHistOrder]).  Of the others
    a past case says nothing.  Here three of them are looked at on one
    connection of HTTP/1.1.  A clause is needed if there is an execution
    that is a desync by [TRDesync], which does not know the core, and of
    which every other clause holds.

    - [k_stray], by [stray_]: a server that has waited says 408 on its own
      and closes, while a request is on its way; the client has that for
      the answer.  Both ends keep to HF's own rules ([stray_run]).  By the
      definition it is a desync ([DA_none]); whether it does harm is not
      said;
    - [k_out], by [out_]: a server gives a 200 to CONNECT as it would to
      any request and goes on with HTTP, and the client has left HTTP.
      The server's rule is not HF's ([TRHistRsp.passes]);
    - [k_life] is never broken on one connection of HTTP/1.1, whatever the
      rules ([life_always]): the client counts what it reads, and is done
      with a request once.  So nothing here can show that it is needed.

    Beside each there is an execution that is none, by HF's own rules:
    [unread_fine]: the 408 is written and has come in, but the client has
    not read it for an answer; [open_fine]: both ends leave HTTP.

    [line_right], [line_as]: how [k_line] is seen to hold where the core
    does not. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFSwitchEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv QABound TRSettled TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRCheck TRDesync TRHistEx TRHistPart HXWrite HXReply HXOrderEx TRHistRsp.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation Claim_ := (@Claim nat bool).

(** ** The boundaries by themselves *)
Section Line.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Ltac both := split; [intros ? ? [= <-] [= <-]; auto|].
Theorem line_right t b : QARead.Run r cc sc t b -> BoundaryB t -> TRHop.Ends_ t -> P_line (Wire t).
Proof.
  intros R B En. destruct (filed _ _ _ _ _ R) as (_ & Fk & Fo).
  assert (GF : forall t1 t2 g l s z0 e i a z f s', t = t1 ++ t2 -> In (g, l, s) (gives_ t1) -> Commits t1 g z0 e -> In (i, a, z, f, s') (files_ t) -> Meet (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f) -> Agree (Claim_ None false (ri_at g) z0 e l) (Claim_ (Some i) false a z Whole f)).
    { intros t1 t2 g l s z0 e i a z f s' E I C J (_ & M). cbn in M. assert (I0 : In (g, l, s) (gives_ t)) by (rewrite E; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). destruct (ends_commit _ _ _ So _ _ _ _ _ _ _ _ _ _ R En I0 J _ _ _ _ E C M) as (E1 & E2 & E3 & E4). pose proof (proj2 (commit_low _ _ _ _ (gen_some _ _ _ _ _ _ R (gives_in _ _ _ _ I0)) C)) as Ne.
      split; [discriminate|]. split; [exact E1|]. split; [exact E2|]. split; intros W; cbn in *; (split; [auto|auto; discriminate]). }
    intros c d Pc Pd M. destruct (c_line c) eqn:L.
    + apply (begun_agree _ _ _ _ _ _ _ R); [exact (up_claims _ _ _ So _ _ _ R B Pc L)| |exact M]. apply (up_claims _ _ _ So _ _ _ R B Pd). destruct M as [E _]. congruence.
    + inversion Pc as [| |t1 t2 g l s z0 e Et I Cm|i a z f s I| | | |]; subst c; try discriminate L; inversion Pd as [| |u1 u2 g' l' s' z1 e' Eu I' Cm'|i' a' z' f' s' I'| | | |]; subst d; try (destruct M as [E _]; discriminate E).
      * assert (J : In (g, l, s) (gives_ t)) by (rewrite Et; unfold gives_; rewrite flat_map_app; apply in_or_app; now left). assert (J' : In (g', l', s') (gives_ t)) by (rewrite Eu; unfold gives_; rewrite flat_map_app; apply in_or_app; now left).
        destruct M as [_ M]. cbn in M. pose proof (commit_low _ _ _ _ (gen_some _ _ _ _ _ _ R (gives_in _ _ _ _ J)) Cm) as [Lc _]. pose proof (commit_low _ _ _ _ (gen_some _ _ _ _ _ _ R (gives_in _ _ _ _ J')) Cm') as [Lc' _].
        assert (g = g') as <- by (apply (gen_same _ _ _ So _ _ _ _ (Nat.max (ri_at g) (ri_at g')) R (gives_in _ _ _ _ J) (gives_in _ _ _ _ J')); lia). assert (E : (g, l, s) = (g, l', s')) by (exact (give_same _ _ _ So _ _ _ _ R J J' eq_refl)). injection E as <- <-. split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
        split; intros W; cbn in *; [exact (commits_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (gives_in _ _ _ _ J) Et Eu Cm Cm' W)|exact (commits_agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (gives_in _ _ _ _ J) Eu Et Cm' Cm W)].
      * exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Et I Cm I' M).
      * apply agree_sym. exact (GF _ _ _ _ _ _ _ _ _ _ _ _ Eu I' Cm' I (meet_sym _ _ M)).
      * destruct M as [_ M]. cbn in M. destruct (Fo _ _ I I') as [E|E]; [injection E as <- <- <- <- <-|destruct (Fk _ _ _ _ _ I), (Fk _ _ _ _ _ I'); lia]. split; [cbn; congruence|]. repeat split; cbn; auto; discriminate.
Qed.
End Line.

(** ** One final response for each request, always *)
Lemma filed_any g c d t b : GRun g c d t b -> Filed t (fst b).
Proof.
  induction 1 as [|t [k s] e b' R (I1 & I2 & I3) S]; [split; [apply Nat.le_refl|split; [intros ? ? ? ? ? []|intros ? ? []]]|]. assert (Lk : len (c_in k) <= len (c_all k)) by (destruct (reply_before _ _ _ _ _ R) as (_ & _ & _ & E); cbn [fst] in E; apply (f_equal (@List.length _)) in E; rewrite length_skipn in E; lia). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). cbn [fst snd] in *.
  assert (Q : files_ (t ++ [e]) = files_ t ++ ev_files e) by (unfold files_; rewrite flat_map_app; cbn; now rewrite app_nil_r). unfold Filed. rewrite Q. change (fst (xapply e (k, s))) with (kapply e k).
  assert (Mo : kpos k <= kpos (kapply e k) /\ c_owner k <= c_owner (kapply e k) /\ len (c_wait (kapply e k)) <= len (c_sent (kapply e k))).
  { unfold kpos, c_owner in *. destruct e; cbn [kapply with_mode c_all c_in c_sent c_wait] in *; rewrite ?length_app, ?length_skipn; cbn [List.length]; try lia; destruct fin; try lia; destruct (c_wait k); cbn [tl List.length] in *; lia. }
  assert (Nw : forall x, In x (ev_files e) -> ev_files e = [x] /\ let '(i, a, z, f, _) := x in a = kpos k /\ i = c_owner k /\ a <= z <= kpos (kapply e k) /\ (f = true -> i < c_owner (kapply e k))).
  { intros x I. destruct e; try contradiction I; destruct I as [<-|[]]; (split; [reflexivity|]); cbn [gfacts fst] in Fa; destruct Fa as ((-> & ->) & Lz & Nw); (destruct (c_wait k) as [|q os] eqn:W; [now destruct Nw|]); (split; [reflexivity|split; [reflexivity|]]); unfold kpos, c_owner in *; cbn [kapply c_all c_in c_sent c_wait]; rewrite ?length_skipn, W in *; cbn [tl List.length] in *; (split; [lia|intros ->; lia]). }
  split; [apply Mo|]. split.
  - intros i a z f s0 I. apply in_app_or in I as [I|I]; [destruct (I2 _ _ _ _ _ I) as (A & B & C); split; [lia|]; split; [lia|]; intros F; specialize (C F); lia|]. destruct (Nw _ I) as (_ & -> & -> & L & F). split; [lia|]. split; [lia|exact F].
  - intros x y Ix Iy. apply in_app_or in Ix as [Ix|Ix]; apply in_app_or in Iy as [Iy|Iy]; [exact (I3 _ _ Ix Iy)|right|right|left].
    + destruct x as [[[[i a] z] f] s1], y as [[[[i' a'] z'] f'] s2]. destruct (Nw _ Iy) as (_ & -> & -> & _). destruct (I2 _ _ _ _ _ Ix) as (A & B & C). left. repeat split; auto; lia.
    + destruct x as [[[[i a] z] f] s1], y as [[[[i' a'] z'] f'] s2]. destruct (Nw _ Ix) as (_ & -> & -> & _). destruct (I2 _ _ _ _ _ Iy) as (A & B & C). right. repeat split; auto; lia.
    + destruct (Nw _ Ix) as (E & _). rewrite E in Iy. destruct Iy as [<-|[]]. reflexivity.
Qed.
Theorem life_always g c d t b : GRun g c d t b -> P_life (Wire t).
Proof.
  intros R. destruct (filed_any _ _ _ _ _ R) as (_ & Fk & Fo). intros c0 d0 x Pc Pd Wc Wd L Sc Sd La. inversion Pc as [i y Y| | |i a z f s I| | | |]; subst c0; try discriminate Wc; inversion Pd as [i' y' Y'| | |i' a' z' f' s' I'| | | |]; subst d0; try discriminate Wd; try discriminate L; cbn in *; injection Wc as ->; injection Wd as ->.
  - rewrite Y in Y'. injection Y' as <-. lia.
  - subst f. destruct (Fo _ _ I I') as [E|[(E1 & E2 & E3)|(E1 & E2 & E3)]]; [injection E as <- <- <- <-; lia|specialize (E3 eq_refl); lia|]. destruct (Fk _ _ _ _ _ I'). lia.
Qed.

(** ** A response to no request *)
Definition Only_stray (t : list xev) : Prop := ~ P_stray (Wire t) /\ P_line (Wire t) /\ P_answer (Wire t) /\ P_cross (Wire t) /\ P_kind (Wire t) /\ P_life (Wire t) /\ P_out (Wire t).
Definition late_t : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Connection: close"; B "Content-Length: 5"; []] ++ B "hello".
Definition late_r : response := mkResponse (1, 1) 408 (B "Request Timeout") [(B "Connection", B "close"); (B "Content-Length", B "5")] (B "hello") [].
Lemma late_text : RspOctets rstrict (B "GET") late_t late_r CClose.
Proof. pose proof (resp_exec_sound rstrict false 200 (B "GET") late_t late_r [] CClose ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Definition late_g := mkRinst 0 0 late_r late_t 0.
Definition stray_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsAnswer 0 [late_g] true; XsWrite late_t; XcArrive late_t; XcRead 0 late_r 0 (len late_t) true MClosed].
Ltac step_ e := match goal with R : XRun ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _); first [exact fine_a | exact cn_octets | yes]
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _); yes
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _); yes
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _); yes
    | _ => idtac
    end end|]; [..|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Theorem stray_run : exists b, XRun cl2 origin_idle stray_ b.
Proof.
  assert (Am : HFDuplex.AnswersFor [] (B "GET")) by (split; [intros m' t v x1 S; destruct (blank_no_start _ [] _ _ (eq_refl : blank [] = true) S)|left; split; discriminate]).
  assert (Wr : HFDuplex.Wrote (B "GET") false [late_r] late_t false CClose) by exact (W_final _ _ _ _ _ late_text eq_refl ltac:(discriminate)).
  assert (Cs : ClientSays RoleUA EOpen (B "GET") late_t (CRead late_r [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r late_t). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (late_text false) [])). }
  unfold stray_. assert (R : XRun cl2 origin_idle [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] _ eq_refl)|]. exact (E_idle origin_idle EOpen [] _ eq_refl I Am). }
  step_ (XsAnswer 0 [late_g] true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")), CClose. split; [reflexivity|]. split; [exists late_r, false; split; [reflexivity|]; split; [reflexivity|exact Wr]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step_ (XsWrite late_t).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  step_ (XcArrive late_t).
  step_ (XcRead 0 late_r 0 (len late_t) true MClosed).
  { apply (step_std cl2 origin_idle); [vm_compute; lia|]. apply rstep_std.
    match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_read h r c d k s qa [] late_r _ [] CClose _ _ _ _ _ _) end; [left; reflexivity|reflexivity|exact Cs|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|exists []; vm_compute; reflexivity]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma stray_line : P_line (Wire stray_).
Proof.
  destruct stray_run as (b & R). apply run_std in R. apply (line_right _ _ _ (solid_std _) _ _ R); [apply boundaryb_iff; vm_compute; reflexivity|].
  apply (endsb_right stray_); [vm_compute; reflexivity|]. intros g I. vm_compute in I. destruct I as [<-|[]]. apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem stray_only : Only_stray stray_.
Proof.
  split; [|split; [exact stray_line|split; [apply answer_right; vm_compute; reflexivity|]]].
  - intros S. specialize (S (false, 0) (Claim_ (Some 0) false 0 (len late_t) Whole true)). cbn [c_who] in S. discriminate S; [|apply (W_file stray_ 0 0 (len late_t) true false); vm_compute; tauto|reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity].
    apply (W_none stray_ late_g true false); vm_compute; tauto.
  - split; [intros m q r q' _ X; inversion X|]. split; [intros m r c d X; inversion X|]. split; [|].
    + destruct stray_run as (b & R). apply reply_hf in R. exact (life_always _ _ _ _ _ R).
    + intros m b b' W W'. destruct (exits_there _ _ _ W) as (a & -> & I). destruct (exits_there _ _ _ W') as (a' & [= <-] & I'). vm_compute in I, I'. intuition congruence.
Qed.
Theorem stray_desync : Desync (deeds1 stray_).
Proof.
  right. right. left. refine (DA_none _ false 0 (len late_t) Over 0 0 _ _ _ _); [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply stray_ late_g true false); [vm_compute; now left|exists (B "GET"), CClose; exact late_text].
  - apply (H_unasked stray_ late_g true false); vm_compute; tauto.
  - apply (H_used stray_ 0 0 (len late_t) true false 0); [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.

(** Of an execution of HF: no desync, if both ends agree. *)
Definition fine_ (t : list xev) : bool := boundaryb t && hopb t && endsb t && forallb (fun g => ri_at g <? stop g) (gens t).
Lemma fine_none_ c d t b : XRun c d t b -> fine_ t = true -> Core (Wire t) /\ ~ Desync (deeds1 t).
Proof.
  intros R. unfold fine_. rewrite !andb_true_iff, forallb_forall. intros (((B & H) & E) & G). apply run_std in R. assert (C : Core (Wire t)); [|split; [exact C|exact (proj1 (core_is_no_desync _ _ _ (solid_std _) _ _ R) C)]].
  apply (hop_is _ _ _ (solid_std _) _ _ R). split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I).
Qed.
Theorem unread_fine : (exists b, XRun cl2 origin_idle (firstn 6 stray_) b) /\ Core (Wire (firstn 6 stray_)) /\ ~ Desync (deeds1 (firstn 6 stray_)).
Proof.
  assert (R : exists b, XRun cl2 origin_idle (firstn 6 stray_) b).
  { destruct stray_run as (b & R). assert (L : forall t c1 d1 e b1, XRun c1 d1 (t ++ [e]) b1 -> exists b0, XRun c1 d1 t b0).
    { clear. intros t c1 d1 e b1 R. remember (t ++ [e]) as u eqn:Eu. destruct R as [|t0 b0 e0 b' R0 S]; [destruct t; discriminate Eu|]. apply app_inj_tail in Eu as [-> _]. now exists b0. }
    exact (L (firstn 6 stray_) _ _ (last stray_ XcQuiet) _ R). }
  split; [exact R|]. destruct R as (b & R). apply (fine_none_ _ _ _ _ R). vm_compute. reflexivity.
Qed.

(** ** Only one end leaves HTTP *)
Definition Only_out (t : list xev) : Prop := ~ P_out (Wire t) /\ P_line (Wire t) /\ P_answer (Wire t) /\ P_cross (Wire t) /\ P_stray (Wire t) /\ P_kind (Wire t) /\ P_life (Wire t).
(** The same execution, but that no response of the server's is the switch:
    what is said of where things begin and end is the same. *)
Definition stay (e : xev) : xev := match e with XsSwitch i gs => XsAnswer i gs false | _ => e end.
Lemma flat_stay {A : Type} (f : xev -> list A) t : (forall e, f (stay e) = f e) -> flat_map f (map stay t) = flat_map f t.
Proof. intros H. induction t as [|e t IH]; [reflexivity|]. cbn. now rewrite H, IH. Qed.
Lemma fold_stay {A : Type} (f : A -> xev -> A) t : (forall a e, f a (stay e) = f a e) -> forall a, fold_left f (map stay t) a = fold_left f t a.
Proof. intros H. induction t as [|e t IH]; intros a; [reflexivity|]. cbn. now rewrite H, IH. Qed.
Lemma stay_begun t : begun (map stay t) = begun t. Proof. apply flat_stay. now intros []. Qed.
Lemma stay_files t : files_ (map stay t) = files_ t. Proof. apply flat_stay. now intros []. Qed.
Lemma stay_book t : book_of (map stay t) = book_of t. Proof. apply fold_stay. now intros [] []. Qed.
Lemma stay_wrote t : wrote_ (map stay t) = wrote_ t. Proof. unfold wrote_. f_equal. apply flat_stay. now intros []. Qed.
Lemma stay_shut t : In XsShut (map stay t) -> In XsShut t. Proof. intros I. apply in_map_iff in I as (e & E & I). destruct e; try discriminate E. exact I. Qed.
Lemma stay_settled t g m : Settled (map stay t) g m -> Settled t g m.
Proof.
  intros (t1 & e & t2 & E & I & M). apply map_eq_app in E as (u1 & u & -> & <- & E). destruct u as [|e0 u2]; [discriminate E|]. injection E as <- <-. exists u1, e0, u2. split; [reflexivity|].
  assert (L : logged (map stay u1) = logged u1) by (apply flat_stay; now intros []). assert (H : heading (map stay u1) = heading u1) by (apply fold_stay; now intros ? []).
  split; [now destruct e0|]. destruct e0; cbn [stay method_at] in *; rewrite ?L, ?H in M; exact M.
Qed.
Lemma stay_commits t g z e : Commits (map stay t) g z e -> Commits t g z e.
Proof.
  intros C. destruct C as [L|F L|m k S O L|m r S O L X]; unfold put_of in *; rewrite ?stay_wrote in *; [now apply C_sent|now apply C_more|exact (C_done _ _ _ _ (stay_settled _ _ _ S) O L)|exact (C_shut _ _ _ _ (stay_settled _ _ _ S) O L (stay_shut _ X))].
Qed.
Lemma marks_any gs b b' g l s : In (g, l, s) (marks b gs) -> exists s', In (g, l, s') (marks b' gs).
Proof.
  induction gs as [|g0 gs IH]; [intros []|]. destruct gs as [|g1 gs]; [intros [[= <- <- <-]|[]]; eexists; now left|]. intros [[= <- <- <-]|I]; [eexists; now left|]. destruct (IH I) as (s' & I'). exists s'. now right.
Qed.
Lemma stay_gives t g l s : In (g, l, s) (gives_ (map stay t)) -> exists s', In (g, l, s') (gives_ t).
Proof.
  unfold gives_. intros I. apply in_flat_map in I as (e & Ie & I). apply in_map_iff in Ie as (e0 & <- & Ie). destruct e0; try (exists s; apply in_flat_map; eexists; split; [exact Ie|exact I]).
  cbn [stay ev_gives] in I. apply (marks_any _ false true) in I as (s' & I). exists s'. apply in_flat_map. eexists. split; [exact Ie|exact I].
Qed.
Theorem line_as t : P_line (Wire t) -> P_line (Wire (map stay t)).
Proof.
  assert (H : forall c, Wire (map stay t) (Says c) -> Wire t (Says c)).
  { intros c W. inversion W as [i y Y|t1 t2 a n f E I|t1 t2 g l s z e E I C|i a z f s I| | | |].
    - rewrite stay_begun in Y. now apply W_req.
    - apply map_eq_app in E as (u1 & u2 & -> & <- & <-). rewrite stay_book in I. now apply (W_got _ u1 u2).
    - apply map_eq_app in E as (u1 & u2 & -> & <- & <-). apply stay_gives in I as (s' & I). apply (W_give _ u1 u2 g l s'); [reflexivity|exact I|now apply stay_commits].
    - rewrite stay_files in I. now apply (W_file _ i a z f s). }
  intros L c d Wc Wd M. exact (L c d (H _ Wc) (H _ Wd) M).
Qed.
Definition up_g := mkRinst 0 0 r200 t200 0.
Definition open_ : list xev := [XcStart 0 q_cn cn 0; XcWrite cn; XsArrive cn; XsTake 0 (Took q_cn) 0 (len cn) Halted false; XsSwitch 0 [up_g]; XsWrite t200; XcArrive t200; XcRead 0 r200 0 (len t200) true MSwitched].
Definition out_ : list xev := map stay open_.
Lemma cn_says : ClientSays RoleUA EOpen (B "CONNECT") t200 (CRead r200 [] CTunnel).
Proof. apply CS_read. rewrite <- (app_nil_r t200). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t200_octets false) [])). Qed.
Ltac tunnel_ := apply (step_std cl2 origin_up); [vm_compute; lia|]; apply rstep_std;
  match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_read h r c d k s q_cn [] r200 _ [] CTunnel _ _ _ _ _ _) end; [left; reflexivity|reflexivity|exact cn_says|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|exists []; vm_compute; reflexivity].
Ltac writes_ := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|exists []; vm_compute; reflexivity]; split; [exists []; vm_compute; reflexivity|cbn; auto].
Lemma pre_run : exists b, b = replay (firstn 4 open_) /\ XRun cl2 origin_up (firstn 4 open_) b.
Proof.
  assert (Rc : forall z, Req lenient_req (cn ++ z) q_cn z false) by (intros z; exact (proj2 (octets_strict lenient_req _ _ _ cn_octets) z)).
  assert (Gc : ReqPersists false q_cn) by exact (kept_req _ _ _ (Rc [])).
  pose proof (Rc []) as R0. rewrite app_nil_r in R0.
  assert (R : XRun cl2 origin_up [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  step_ (XcStart 0 q_cn cn 0). step_ (XcWrite cn). step_ (XsArrive cn). step_ (XsTake 0 (Took q_cn) 0 (len cn) Halted false).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_take _ _ _ _ _ _ _ _ R0 (or_introl eq_refl))|]. apply E_took; [intros N; destruct (N Gc)|discriminate]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [vm_compute; reflexivity|exact R] end.
Qed.
Theorem open_run : exists b, XRun cl2 origin_up open_ b.
Proof.
  assert (Wr : HFDuplex.Wrote (B "CONNECT") false [r200] t200 false CTunnel) by (apply W_final; [exact t200_octets|reflexivity|discriminate]).
  destruct pre_run as (b & Eb & R). let j := eval vm_compute in (replay (firstn 4 open_)) in replace b with j in R by (rewrite Eb; vm_compute; reflexivity). clear Eb. unfold open_ in R. cbn [firstn] in R.
  step_ (XsSwitch 0 [up_g]).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Took q_cn). split; [reflexivity|]. split; [reflexivity|]. split; [exists false; exact Wr|]. split; [intros _ X; discriminate X|]. split; [intros q [= <-]; exact r200_ok|reflexivity].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took q_cn). split; [reflexivity|]. destruct (cut_wrote _ _ _ _ _ _ Wr) as (us & C & E). pose proof (cut_len _ _ _ C) as L. destruct us as [|u [|]]; try discriminate L. cbn in E. rewrite app_nil_r in E. subst u. exact C. }
  step_ (XsWrite t200); [writes_|]. step_ (XcArrive t200). step_ (XcRead 0 r200 0 (len t200) true MSwitched); [tunnel_|].
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
(** The server's rule: any final response may be given as an ordinary one. *)
Definition loose : rules := mkRules strictly (std origin_up) (kstd cl2) (passes origin_up) lstd.
Lemma loose_more : GWithin (ghf cl2 origin_up) loose.
Proof.
  split; [exact (fun q u H => H)|]. split; [exact (conj (fun _ _ _ _ _ H => H) (conj (fun _ _ H => H) (fun _ _ _ H => H)))|]. split; [exact (conj (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ H => H))|]. split; [|exact (conj (fun _ _ _ H => H) (conj (fun _ _ _ H => H) (fun _ _ _ H => H)))].
  split; [intros v en ps cl H; now left|]. split; [intros v en ps H; exact H|intros v q p cl H; exact H].
Qed.
Lemma loose_step t b e b' : GRun loose cl2 origin_up t b -> XStep cl2 origin_up b e b' -> GRun loose cl2 origin_up (t ++ [e]) b'.
Proof.
  intros R X. assert (K : len (s_in (snd b)) <= len (s_all (snd b))) by (destruct (reply_before _ _ _ _ _ R) as (_ & E & _); apply (f_equal (@List.length _)) in E; rewrite length_skipn in E; lia).
  econstructor; [exact R|]. exact (gstep_more _ _ _ _ _ _ _ loose_more (ghf_step _ _ _ _ _ X K)).
Qed.
Lemma loose_xrun t b : XRun cl2 origin_up t b -> GRun loose cl2 origin_up t b.
Proof. induction 1 as [|t b e b' _ IH S]; [constructor|exact (loose_step _ _ _ _ IH S)]. Qed.
Ltac more_ e := match goal with R : GRun loose ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with XcArrive ?y => refine (x_arrive c d k s y _ _ _); yes | _ => idtac end end|]; [..|let R' := fresh "R" in pose proof (loose_step _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Theorem out_run : exists b, GRun loose cl2 origin_up out_ b.
Proof.
  destruct pre_run as (b & Eb & R0). apply loose_xrun in R0. let j := eval vm_compute in (replay (firstn 4 open_)) in replace b with j in R0 by (rewrite Eb; vm_compute; reflexivity). change (firstn 4 open_) with [XcStart 0 q_cn cn 0; XcWrite cn; XsArrive cn; XsTake 0 (Took q_cn) 0 (len cn) Halted false] in R0.
  assert (X : let e := XsAnswer 0 [up_g] false in forall k s, (k, s) = replay (firstn 4 open_) -> GStep loose cl2 origin_up (k, s) e (xapply e (k, s))).
  { intros e k s E. vm_compute in E. injection E as -> ->. split; [|split; [exists []; vm_compute; reflexivity|reflexivity]]. split; [split; [reflexivity|split; reflexivity]|]. split; [reflexivity|]. exists (Took q_cn). split; [reflexivity|]. right. exists r200. repeat split; reflexivity. }
  match type of R0 with GRun _ _ _ ?t (?k, ?s) => pose proof (GR_step _ _ _ _ _ _ _ R0 (X k s ltac:(vm_compute; reflexivity))) as R end. clear R0 X Eb. cbn [app] in R.
  match type of R with GRun _ _ _ _ ?b0 => let j := eval vm_compute in b0 in change b0 with j in R end.
  more_ (XsWrite t200); [writes_|]. more_ (XcArrive t200). more_ (XcRead 0 r200 0 (len t200) true MSwitched); [tunnel_|].
  match goal with R : GRun _ _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Theorem out_only : Only_out out_.
Proof.
  assert (L : P_line (Wire out_)).
  { apply line_as. destruct open_run as (b & R). apply run_std in R. apply (line_right _ _ _ (solid_std _) _ _ R); [apply boundaryb_iff; vm_compute; reflexivity|].
    apply (endsb_right open_); [vm_compute; reflexivity|]. intros g I. vm_compute in I. destruct I as [<-|[]]. apply Nat.ltb_lt. vm_compute. reflexivity. }
  split; [|split; [exact L|split; [apply answer_right; vm_compute; reflexivity|]]].
  - intros O. specialize (O (false, 0) false true). discriminate O; [apply (W_out_s out_ up_g false); vm_compute; tauto|apply (W_out_c out_ 0 0 (len t200) true); [vm_compute; tauto|apply Nat.ltb_lt; vm_compute; reflexivity]].
  - split; [intros m q r q' _ X; inversion X|]. split; [|split; [intros m r c d X; inversion X|]].
    + intros m c X. exfalso. inversion X as [| | | | |g l s I N| |]. subst. vm_compute in I. destruct I as [[= <- <- <-]|[]]. vm_compute in N. discriminate N.
    + destruct out_run as (b & R). exact (life_always _ _ _ _ _ R).
Qed.
Theorem out_desync : Desync (deeds1 out_).
Proof.
  right. right. right. exists (false, 0), Ends_, Leaves. split; [apply (H_then_s out_ up_g true false); vm_compute; tauto|]. split; [|discriminate].
  apply (H_then_c out_ 0 0 (len t200) true true); [vm_compute; tauto|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
(** With the switch it is HF's own execution, and there is no desync. *)
Theorem open_fine : (exists b, XRun cl2 origin_up open_ b) /\ Core (Wire open_) /\ ~ Desync (deeds1 open_).
Proof. split; [exact open_run|]. destruct open_run as (b & R). apply (fine_none_ _ _ _ _ R). vm_compute. reflexivity. Qed.
