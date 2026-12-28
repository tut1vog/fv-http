(** Messages on streams, for HTTP/2 and HTTP/3 alike.

    On a stream, an end has a list of header sections, the content so far,
    and whether the message is through.  [asked_msgs] and [answered_msgs]
    make of these the instances of HCC-X1 with the views of [XOneView]:
    the ordinal counts the messages of that direction on that stream.  Of a
    message that is not through, the content and the trailer fields are not
    known ([veil]); to give the octets so far as the content would be to
    say something that no end has on record.

    [Tabled] is what is proved of the two reference programs over either
    protocol: a table of exchanges, each with its stream, its request and
    its answer, and books that hold the first part of these.  [tabled_links]
    takes it to [RSLedger.Linked], and [tabled_verdict] says when the
    observation is complete. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response XOne XOneView RSLedger.
From FvHttp Require XRun SNTarget RCore5 RSer RefH2App RefAim HFUri HFOrigin HFResource HFTargetUri HFTranslateTarget Grammar SenderRules.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.
Set Default Goal Selector "!".

Definition veil (through : bool) (v : view1) := if through then v else match vrole v with QInterim => v | _ => V1 (vrole v) (vm v) (vt v) (vf v) None None end.
Definition asked_msgs id (heads : list (list field)) (body : bytes) through : list (iid * view1) :=
  match heads with [] => [] | fs :: tr => [((id,0),veil through (rqview fs body (flat_map regular tr)))] end.
Definition answered_msgs id heads body through : list (iid * view1) := map (fun p => ((id,fst p),veil through (snd p))) (indexed (rinst heads body)).
(** How far an exchange got at one end.  An end that has neither the end of
    the message nor a connection any more has it broken off. *)
Definition far (dead fin : bool) := if fin then Ended else if dead then Aborted else Going.
Lemma far_ended d f : far d f = Ended -> f = true. Proof. destruct f; [reflexivity|destruct d; discriminate]. Qed.
Lemma far_yes d f : f = true -> far d f = Ended. Proof. now intros ->. Qed.
Definition ended_ (t : st) := match t with Ended => true | _ => false end.
(** The exchanges: stream, request and answer. *)
Record row := Row { r_id : nat; r_ask : list field * bytes; r_answer : list field * bytes }.
Definition named r := exists t x, target_of (fst (r_ask r)) = Some t /\ RCore5.tcls t = SNTarget.TIdent /\ RCore5.tid t = Some x.
Definition ask_view r := rqview (fst (r_ask r)) (snd (r_ask r)) [].
Definition answer_view r := fnview (fst (r_answer r)) (snd (r_answer r)) [].
(** As much of the message [v] as an end has: nothing, or the head with
    content that is only known at the end. *)
Definition Holds (v : view1) id (ms : list (iid * view1)) t := ms = [] /\ t <> Ended \/ ms = [((id,0),veil (ended_ t) v)].
Lemma asked_holds id heads body t fs b : (heads = [] /\ t <> Ended) \/ (heads = [fs] /\ (t = Ended -> body = b)) -> Holds (rqview fs b []) id (asked_msgs id heads body (ended_ t)) t.
Proof. intros [[-> N]|[-> E]]; [now left|right]. cbn. destruct t; cbn [ended_ veil]; [reflexivity|now rewrite E|reflexivity]. Qed.
Lemma answered_holds id heads body t fs b : XRun.interim_fs fs = false -> (heads = [] /\ t <> Ended) \/ (heads = [fs] /\ (t = Ended -> body = b)) -> Holds (fnview fs b []) id (answered_msgs id heads body (ended_ t)) t.
Proof. intros I [[-> N]|[-> E]]; [now left|right]. unfold answered_msgs. cbn [rinst]. rewrite I. cbn. destruct t; cbn [ended_ veil]; [reflexivity|now rewrite E|reflexivity]. Qed.

Lemma final_section r : 200 <= rsp_status r -> rsp_status r < 600 -> XRun.interim_fs (RefH2App.section_of r) = false.
Proof.
  intros L H. assert (G : forallb (fun n => negb (XRun.interim_fs [(HFUri.B ":status",RSer.st_bytes n)])) (seq 200 400) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in G. specialize (G (rsp_status r) ltac:(apply in_seq; lia)). now apply negb_true_iff in G.
Qed.
Lemma veil_ok a b v : (b = true -> a = true) -> vok1 (veil a v) (veil b v).
Proof.
  intros I. pose proof (vok1_refl v) as (R & M & T & F & C & Tr). destruct a, b; try (apply vok1_refl); [|discriminate (I eq_refl)].
  unfold veil. destruct (vrole v) eqn:E; try apply vok1_refl; (split; [exact E|]); cbn; (split; [exact M|]); (split; [exact T|]); (split; [exact F|]); split; intros x y _ [=].
Qed.
Lemma veil_role t v : vrole (veil t v) = vrole v. Proof. unfold veil. destruct t; [reflexivity|]. now destruct (vrole v) eqn:E; cbn. Qed.

(** Both programs send only requests with an http or https URI for their
    target ([RefAim.aimed]).  HCC-X can tell which resource such a request
    names, but for one form: OPTIONS with a path that begins with "//" and
    has no other "/" and no query.  That is a path, but by itself it reads
    as an authority without a path, and the request then as one for the
    server as a whole ([wide_target]). *)
Definition wide_target (m p : bytes) := HFTargetUri.server_wide m (HFUri.parse_ref p).
Lemma narrow m p : m <> Grammar.s_OPTIONS -> wide_target m p = false.
Proof.
  intros N. unfold wide_target, HFTargetUri.server_wide. replace (bytes_eqb m _) with false; [reflexivity|]. symmetry. apply not_true_iff_false. intros E. now apply bytes_eqb_eq in E.
Qed.
Lemma looked_up n fs v w : lower n = n -> XRun.lookup n fs = Some v -> field_values n fs = [w] -> v = w.
Proof.
  intros L H F. unfold XRun.lookup in H. destruct (find (fun f => bytes_eqb (fst f) n) fs) as [f|] eqn:E; [|discriminate]. injection H as <-. apply find_some in E as [I E]. apply bytes_eqb_eq in E.
  assert (J : In (snd f) (field_values n fs)) by (unfold field_values; apply in_map; apply filter_In; split; [exact I|]; rewrite E, L; now apply bytes_eqb_eq). rewrite F in J. destruct J as [J|[]]. auto.
Qed.
Lemma aimed_target m sch a p fs : RefAim.aimed m sch a p fs = true -> sch = HFUri.B "https" \/ sch = HFUri.B "http" ->
  XRun.lookup (HFUri.B ":method") fs = Some m -> XRun.lookup (HFUri.B ":scheme") fs = Some sch -> XRun.lookup (HFUri.B ":path") fs = Some p -> XRun.lookup (HFUri.B ":authority") fs = Some a ->
  exists t x, target_of fs = Some t /\ RCore5.tid t = Some x /\ RCore5.tcls t = if wide_target m p then SNTarget.TUnsupported else SNTarget.TIdent.
Proof.
  intros A Sc Lm Ls Lp La. unfold RefAim.aimed in A. rewrite !andb_true_iff in A. destruct A as [[[[[[[U C] _] _] P] _] _] D]. apply HFResource.http_uri_ok_iff in U. apply negb_true_iff in C. apply RefAim.is_one_ok in P. apply (looked_up (HFUri.B ":path") _ _ _ eq_refl Lp) in P.
  destruct (HFResource.host_port _) as [h|] eqn:E; [|discriminate]. apply bytes_eqb_eq in D. subst h. pose proof (HFTargetUri.host_port_host _ _ _ U E) as Ho.
  assert (Cx : exists cx sc, XRun.cx_of (Some sch) = Some cx /\ HFTargetUri.in_fixed cx = Some sc) by (destruct Sc as [-> | ->]; [exists (HFTargetUri.mkIn (Some HFResource.Https) true None),HFResource.Https|exists (HFTargetUri.mkIn (Some HFResource.Http) false None),HFResource.Http]; split; reflexivity).
  destruct Cx as (cx & sc & Cx & Fx).
  assert (R : exists r, p = x2f :: r). 
  { destruct U as [_ _ Pa _]. unfold RefAim.web_ref in P, Pa. destruct (HFUri.cut x3f p) as [pa q] eqn:K. pose proof (HFUri.cut_join _ _ _ _ K) as J. cbn [HFUri.u_path] in Pa. destruct (HFResource.path_rooted _ Pa) as [->|(r & ->)]; [|exists (r ++ HFUri.pre [x3f] q); exact J].
    exfalso. cbn [Datatypes.app] in J. rewrite J in P. unfold HFTranslateTarget.path_for, HFTargetUri.server_wide in P. cbn [HFUri.u_path HFUri.u_qry] in P. destruct q; [rewrite andb_false_r in P|destruct (_ && _) in P]; discriminate P. }
  destruct R as (r & ->).
  assert (F : HFTargetUri.form_of m (x2f :: r) = HFTargetUri.FOrigin) by (unfold HFTargetUri.form_of; rewrite C; reflexivity).
  assert (T : exists q, HFTargetUri.target_of cx (mkRequest m (x2f :: r) (1,1) [(HFUri.B "Host",a)] [] []) = Some q /\ exists i, HFOrigin.ident_of q = Some i).
  { unfold HFTargetUri.target_of. cbn [req_method req_target]. rewrite F. unfold HFTargetUri.host_field. cbn [req_fields]. change (field_values Grammar.s_host [(HFUri.B "Host",a)]) with [a]. cbv iota. unfold HFTargetUri.named_auth.
    destruct (Spec.host_of a) eqn:Ha; [contradiction|]. destruct (HFUri.cut x3f (x2f :: r)) as [q1 q2]. eexists. split; [reflexivity|]. unfold HFOrigin.ident_of, HFOrigin.origin_of. cbn [HFUri.u_sch HFUri.u_auth]. unfold HFTargetUri.in_scheme. rewrite Fx.
    destruct sc; cbn; eexists; reflexivity. }
  destruct T as (q & Tq & i & Iq). exists (RCore5.tview_of cx (m,x2f :: r,[(HFUri.B "Host",a)],[])),i. unfold target_of. rewrite Lm,Ls,Lp,La,Cx. split; [reflexivity|].
  assert (Hi : SNTarget.hident cx (m,x2f :: r,[(HFUri.B "Host",a)],[]) = Some i) by (unfold SNTarget.hident, SNTarget.hreq; rewrite Tq; exact Iq).
  split; [exact Hi|]. cbn [RCore5.tview_of RCore5.tcls]. unfold SNTarget.tclass_of, SNTarget.supported. rewrite C, F, Hi. unfold wide_target. now destruct (HFTargetUri.server_wide _ _).
Qed.

Section Table.
Variable rows : list row.
Hypothesis apart : NoDup (map r_id rows).
Definition Rowed (v : row -> view1) x := exists r, In r rows /\ key x = r_id r /\ Holds (v r) (r_id r) (msgs x) (stage x).
Record Tabled c s : Prop := {
  tb_keys : NoDup (map key (out c)) /\ NoDup (map key (into c)) /\ NoDup (map key (into s)) /\ NoDup (map key (out s));
  tb_out_c : forall x, In x (out c) -> Rowed ask_view x /\ msgs x <> [];
  tb_into_s : forall x, In x (into s) -> Rowed ask_view x /\ msgs x <> [] /\ exists y, at_key (out c) (key x) y /\ (stage x = Ended -> stage y = Ended);
  tb_out_s : forall x, In x (out s) -> Rowed answer_view x /\ exists y, at_key (into s) (key x) y;
  tb_into_c : forall x, In x (into c) -> Rowed answer_view x /\ (exists y, at_key (out c) (key x) y) /\
    (msgs x <> [] -> exists y, at_key (out s) (key x) y /\ msgs y <> [] /\ (stage x = Ended -> stage y = Ended)) }.

Lemma same_row r r' : In r rows -> In r' rows -> r_id r = r_id r' -> r = r'.
Proof.
  revert apart. induction rows as [|a l IH]; [intros _ []|]. cbn. intros N I J E. inversion N as [|? ? A B]; subst.
  destruct I as [<-|I], J as [<-|J]; auto; exfalso; apply A; [rewrite E|rewrite <- E]; now apply in_map.
Qed.
Lemma holds_ids v id ms t m : Holds v id ms t -> In m ms -> m = ((id,0),veil (ended_ t) v).
Proof. intros [[-> _]| ->]; [intros []|intros [<-|[]]; reflexivity]. Qed.
Lemma rowed_ids v l : NoDup (map key l) -> (forall x, In x l -> Rowed v x) -> NoDup (ids l).
Proof.
  unfold ids, entries. induction l as [|x l IH]; [constructor|]. cbn [flat_map map]. intros N H. inversion N as [|? ? A B]; subst. rewrite map_app, map_map. cbn [snd]. apply NoDup_app; [|exact (IH B (fun y I => H y (or_intror I)))|].
  - destruct (H x (or_introl eq_refl)) as (r & _ & _ & [[-> _]| ->]); cbn; repeat constructor. intros [].
  - intros i I J. apply in_map_iff in I as (m & <- & M). destruct (H x (or_introl eq_refl)) as (r & _ & K & Ho). rewrite (holds_ids _ _ _ _ _ Ho M) in J. cbn [fst] in J.
    change (In (r_id r,0) (ids l)) in J. apply in_ids in J as (y & n & Y & N' & E). destruct (H y (or_intror Y)) as (r' & _ & K' & Ho'). rewrite (holds_ids _ _ _ _ _ Ho' N') in E. cbn in E. injection E as E.
    apply A. rewrite K, E, <- K'. now apply in_map.
Qed.
Lemma rowed_carried v x y : Rowed v x -> Rowed v y -> key y = key x -> msgs y <> [] -> (stage x = Ended -> stage y = Ended) -> exists ms rest, msgs y = ms ++ rest /\ Forall2 same_msg ms (msgs x).
Proof.
  intros (r & R & K & H) (r' & R' & K' & H') E N En. assert (r' = r) as -> by (apply same_row; congruence). destruct H' as [[Z0 _]|H']; [contradiction|]. rewrite H'. destruct H as [[-> _]| ->].
  - exists [],[((r_id r,0),veil (ended_ (stage y)) (v r))]. split; [reflexivity|constructor].
  - exists [((r_id r,0),veil (ended_ (stage y)) (v r))],[]. split; [reflexivity|]. constructor; [|constructor]. split; [reflexivity|]. cbn [snd]. apply veil_ok. destruct (stage x) eqn:S; cbn; try discriminate. now rewrite (En eq_refl).
Qed.
Lemma ended_says v x : Rowed v x -> stage x = Ended -> msgs x <> [].
Proof. intros (r & _ & _ & [[_ N]| ->]) E; [contradiction|discriminate]. Qed.
Theorem tabled_links c s : Tabled c s -> Linked c s.
Proof.
  intros [(K1 & K2 & K3 & K4) A B C D]. constructor.
  - auto.
  - split; intros x X; [exact (proj2 (A x X))|exact (proj1 (proj2 (B x X)))].
  - split; intros k K; apply in_map_iff in K as (x & <- & X).
    + destruct (D x X) as (_ & (y & Y & <-) & _). now apply in_map.
    + destruct (C x X) as (_ & y & Y & <-). now apply in_map.
  - split; [|split; [|split]]; [eapply (rowed_ids ask_view)|eapply (rowed_ids ask_view)|eapply (rowed_ids answer_view)|eapply (rowed_ids answer_view)]; try assumption; intros x X; [now apply A|now apply B|now apply C|now apply D].
  - intros x X _. destruct (B x X) as (R & N & y & [Y K] & E). exists y. split; [exact Y|]. split; [exact K|]. split; [|exact E]. destruct (A y Y) as [R' N']. exact (rowed_carried _ _ _ R R' K N' E).
  - intros x X H. destruct (D x X) as (R & _ & F). assert (N : msgs x <> []) by (destruct H as [H|H]; [exact H|exact (ended_says _ _ R H)]).
    destruct (F N) as (y & [Y K] & N' & E). exists y. split; [exact Y|]. split; [exact K|]. split; [|exact E]. exact (rowed_carried _ _ _ R (proj1 (C y Y)) K N' E).
  - intros x X. destruct (D x X) as ((r & _ & _ & [[-> _]| ->]) & _); cbn; [lia|]. destruct (final1 _); cbn; lia.
Qed.

(** *** When the verdict is good *)
(** Broken off with nothing said, or through. *)
Definition clean x := stage x = Ended \/ (stage x = Aborted /\ msgs x = []).
Definition Through c s :=
  (forall x r, In x (out c) -> In r rows -> key x = r_id r -> stage x = Ended /\ named r /\ exists y z u,
    at_key (into s) (key x) y /\ stage y = Ended /\ at_key (out s) (key x) z /\ clean z /\ at_key (into c) (key x) u /\ clean u).
Lemma ask_full r : named r -> XRun.lookup (HFUri.B ":method") (fst (r_ask r)) <> None -> vfull1 (ask_view r).
Proof. intros N M. split; [exact M|]. split; [intros _; exact N|]. repeat split; discriminate. Qed.
Hypothesis asks_ok : forall r, In r rows -> XRun.lookup (HFUri.B ":method") (fst (r_ask r)) <> None.
Hypothesis answers_ok : forall r, In r rows -> XRun.lookup (HFUri.B ":status") (fst (r_answer r)) <> None.
Lemma veiled_full t v : vrole v <> QInterim -> vfull1 (veil t v) -> t = true.
Proof. intros R (_ & _ & _ & C & _). destruct t; [reflexivity|]. exfalso. unfold veil in C. destruct (vrole v); cbn in C; congruence. Qed.
Lemma ended_yes t : ended_ t = true -> t = Ended. Proof. now destruct t. Qed.
Theorem tabled_verdict c s : Tabled c s -> (Fulfils (observed c s) <-> Through c s).
Proof.
  intros T. pose proof (tabled_links _ _ T) as L. rewrite (fulfils_settled _ _ L). destruct T as [(K1 & K2 & K3 & K4) A B C D].
  assert (Full : forall v l, (forall r, vrole (v r) <> QInterim) -> (forall x, In x l -> Rowed v x) -> known l -> forall x, In x l -> msgs x <> [] -> stage x = Ended /\ exists r, In r rows /\ key x = r_id r /\ vfull1 (v r)).
  { intros v l Nv R K x X N. destruct (R x X) as (r & Ir & Kr & [[Z0 _]|H]); [contradiction|]. pose proof (K x ((r_id r,0),veil (ended_ (stage x)) (v r)) X ltac:(rewrite H; now left)) as F. cbn [snd] in F.
    pose proof (veiled_full _ _ (Nv r) F) as E. split; [exact (ended_yes _ E)|]. exists r. rewrite E in F. auto. }
  assert (Back : forall v l, (forall x, In x l -> Rowed v x) -> (forall x r, In x l -> msgs x <> [] -> In r rows -> key x = r_id r -> stage x = Ended /\ vfull1 (v r)) -> known l).
  { intros v l R H x m X M. destruct (R x X) as (r & Ir & Kr & Ho). rewrite (holds_ids _ _ _ _ _ Ho M). cbn [snd]. destruct (H x r X ltac:(intros E; rewrite E in M; destruct M) Ir Kr) as [E F]. now rewrite E. }
  split.
  - intros [(F1 & F2 & F3 & F4) (O1 & O2 & O3 & O4) M _ _] x r X R K.
    destruct (Full ask_view (out c) ltac:(discriminate) (fun x X => proj1 (A x X)) F1 x X (proj2 (A x X))) as (E & r' & R' & Kr' & V). assert (r' = r) as -> by (apply same_row; congruence). split; [exact E|]. split; [exact (proj1 (proj2 V) eq_refl)|].
    destruct (M x X) as [(u & U) [(y & z & Y & Z)|[Ab _]]]; [|congruence]. exists y,z,u. split; [exact Y|]. split; [exact (proj1 (Full ask_view (into s) ltac:(discriminate) (fun x X => proj1 (B x X)) F2 y (proj1 Y) (proj1 (proj2 (B y (proj1 Y))))))|].
    assert (Cl : forall l, (forall x, In x l -> Rowed answer_view x) -> known l -> over l -> forall x, In x l -> clean x).
    { intros l Rl Kl Ol w W. destruct (msgs w) eqn:Mw; [|left; apply (Full answer_view l ltac:(discriminate) Rl Kl w W); congruence]. destruct (stage w) eqn:Sw; [destruct (Ol w W Sw)|now left|right; auto]. }
    split; [exact Z|]. split; [exact (Cl (out s) (fun x X => proj1 (C x X)) F3 O3 z (proj1 Z))|]. split; [exact U|exact (Cl (into c) (fun x X => proj1 (D x X)) F4 O4 u (proj1 U))].
  - intros H.
    assert (Hr : forall x, In x (out c) -> exists r, In r rows /\ key x = r_id r) by (intros x X; destruct (proj1 (A x X)) as (r & R & K & _); eauto).
    assert (Hc : forall k, (exists x, at_key (out c) k x) -> exists x r, at_key (out c) k x /\ In r rows /\ k = r_id r /\ stage x = Ended /\ named r /\ exists y z u, at_key (into s) k y /\ stage y = Ended /\ at_key (out s) k z /\ clean z /\ at_key (into c) k u /\ clean u).
    { intros k (x & X & <-). destruct (Hr x X) as (r & R & K). destruct (H x r X R K) as (E & N & Y). exists x,r. split; [split; [exact X|reflexivity]|]. repeat (split; [assumption|]). exact Y. }
    assert (Sk : forall x, In x (into s) -> exists y, at_key (out c) (key x) y) by (intros x X; destruct (B x X) as (_ & _ & y & Y & _); eauto).
    assert (Ok : forall x, In x (out s) -> exists y, at_key (out c) (key x) y) by (intros x X; destruct (C x X) as (_ & y & Y & Ky); destruct (Sk y Y) as (z & Z); exists z; now rewrite <- Ky).
    assert (Ik : forall x, In x (into c) -> exists y, at_key (out c) (key x) y) by (intros x X; exact (proj1 (proj2 (D x X)))).
    assert (E1 : forall x, In x (out c) -> stage x = Ended) by (intros x X; destruct (Hr x X) as (r & R & K); exact (proj1 (H x r X R K))).
    assert (E2 : forall x, In x (into s) -> stage x = Ended).
    { intros x X. destruct (Hc _ (Sk x X)) as (_ & _ & _ & _ & _ & _ & _ & y & _ & _ & [Y Ky] & E & _). now rewrite <- (keyed_once _ _ _ K3 Y X Ky). }
    assert (E3 : forall x, In x (out s) -> clean x).
    { intros x X. destruct (Hc _ (Ok x X)) as (_ & _ & _ & _ & _ & _ & _ & _ & y & _ & _ & _ & [Y Ky] & E & _). now rewrite <- (keyed_once _ _ _ K4 Y X Ky). }
    assert (E4 : forall x, In x (into c) -> clean x).
    { intros x X. destruct (Hc _ (Ik x X)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & y & _ & _ & _ & _ & [Y Ky] & E). now rewrite <- (keyed_once _ _ _ K2 Y X Ky). }
    assert (Nm : forall x r, (exists y, at_key (out c) (key x) y) -> In r rows -> key x = r_id r -> named r).
    { intros x r J R K. destruct (Hc _ J) as (_ & r' & _ & R' & K' & _ & N & _). rewrite <- (same_row r' r R' R); congruence. }
    assert (V : forall r, In r rows -> vfull1 (answer_view r)) by (intros r R; split; [exact (answers_ok r R)|]; split; [discriminate|]; repeat split; discriminate).
    constructor.
    + split; [|split; [|split]].
      * apply (Back ask_view); [intros x X; now apply A|]. intros x r X _ R K. split; [auto|]. apply ask_full; auto. apply (Nm x); auto. exists x. split; [exact X|reflexivity].
      * apply (Back ask_view); [intros x X; now apply B|]. intros x r X _ R K. split; [auto|]. apply ask_full; auto. apply (Nm x); auto.
      * apply (Back answer_view); [intros x X; now apply C|]. intros x r X N R K. split; [destruct (E3 x X) as [E|[_ E]]; [exact E|contradiction]|auto].
      * apply (Back answer_view); [intros x X; now apply D|]. intros x r X N R K. split; [destruct (E4 x X) as [E|[_ E]]; [exact E|contradiction]|auto].
    + split; [|split; [|split]]; intros x X E.
      * rewrite (E1 x X) in E. discriminate.
      * rewrite (E2 x X) in E. discriminate.
      * destruct (E3 x X) as [E'|[E' _]]; congruence.
      * destruct (E4 x X) as [E'|[E' _]]; congruence.
    + intros x X. destruct (Hc (key x)) as (_ & _ & _ & _ & _ & _ & _ & y & z & u & Y & _ & Z & _ & U & _); [exists x; split; [exact X|reflexivity]|]. split; [eauto|left; eauto].
    + split; intros x m X M.
      * left. destruct (Hc (key x)) as (_ & _ & _ & _ & _ & _ & _ & y & _ & _ & [Y Ky] & _); [exists x; split; [exact X|reflexivity]|].
        destruct (proj1 (A x X)) as (r & R & K & Ho). rewrite (holds_ids _ _ _ _ _ Ho M). cbn [fst]. destruct (B y Y) as ((r' & R' & K' & Ho') & Ny & _). destruct Ho' as [[Z0 _]|Ho']; [contradiction|].
        apply in_ids. exists y. eexists. split; [exact Y|]. split; [rewrite Ho'; now left|]. cbn. congruence.
      * destruct (Hc (key x) (Ok x X)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & u & _ & _ & _ & _ & [U Ku] & Cu). destruct Cu as [E|[E _]]; [left|right; right; exists u; split; [split; assumption|exact E]].
        destruct (proj1 (C x X)) as (r & R & K & Ho). rewrite (holds_ids _ _ _ _ _ Ho M). cbn [fst]. destruct (proj1 (D u U)) as (r' & R' & K' & Ho'). destruct Ho' as [[_ Z0]|Ho']; [contradiction|].
        apply in_ids. exists u. eexists. split; [exact U|]. split; [rewrite Ho'; now left|]. cbn. congruence.
    + intros x X E. destruct (proj1 (D x X)) as (r & _ & _ & [[_ N]|Ho]); [contradiction|]. eexists. split; [rewrite Ho; now left|]. rewrite E. reflexivity.
Qed.
End Table.
