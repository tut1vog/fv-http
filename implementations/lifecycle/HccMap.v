(** * IV611, IV617: changing the views of an observation

    SD-II's observations have a parameter, the type of a message's value.
    IV-X-B and IV-X-C1 observe whole requests ([request]); HCC v1 observes
    fixed views of them ([RField5.qview]).  A view is computed from the
    value and its place, by [f]; everything else of the observation stays:
    the places, who answers what, the records of forwarding and relay.

    - [vm], [vm4]: the observation with other views;
    - [vm_wf4]: well-formedness does not depend on the views;
    - [vm_hccix], [vm_cons4]: consistency carries over, if for each request
      that was written and read, and for each that was forwarded, the old
      relation of the two values gives the new relation of their views.
    General in the views; nothing of a program is here.  No axiom. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import RHccI RHop4.
From FvHttp Require RHop3.
Import ListNotations.
Local Open Scope nat_scope.

Section MAP.
Context {V V' : Type} (f : span -> V -> V').
Definition vm1 (x : span * V) : span * V' := (fst x, f (fst x) (snd x)).
Definition vm (o : @iobs V) : @iobs V' := IObs (option_map (map vm1) (iw o)) (map vm1 (ir o)) (ip o) (ig o) (ic o).
Definition vm4 (e : @hop4 V) : @hop4 V' :=
  Hop4 (map (fun x => (vm (fst x), snd x)) (cs e)) (vm (up e)) (ux e) (fq e) (fo e) (fr e) (fl e) (pexp e) (ust e) (fqc e) (frc e) (fe e).

Lemma vm_places l : map fst (map vm1 l) = map fst l. Proof. rewrite map_map. reflexivity. Qed.
Lemma vm_wof o : RHop3.wof (vm o) = map vm1 (RHop3.wof o). Proof. unfold RHop3.wof, vm. destruct (iw o); reflexivity. Qed.
Lemma vm_nth l i sp v : nth_error (map vm1 l) i = Some (sp, v) -> exists v0, nth_error l i = Some (sp, v0) /\ v = f sp v0.
Proof. rewrite nth_error_map. destruct (nth_error l i) as [(s, v0)|]; [|discriminate]. intros E. injection E as <- <-. eauto. Qed.
Lemma vm_obswf o xs : XObsWF o xs -> XObsWF (vm o) xs.
Proof.
  intros ((A & B & C & D) & X). split; [|exact X]. split; [|split; [cbn; rewrite vm_places; exact B|split; [exact C|exact D]]].
  intros w E. cbn in E. destruct (iw o) as [w0|] eqn:E0; [|discriminate E]. injection E as <-. rewrite vm_places. exact (A w0 eq_refl).
Qed.
Lemma vm_cs e c o' xs : nth_error (cs (vm4 e)) c = Some (o', xs) -> exists o, nth_error (cs e) c = Some (o, xs) /\ o' = vm o.
Proof. cbn. rewrite nth_error_map. destruct (nth_error (cs e) c) as [(o, x)|]; [|discriminate]. intros E. injection E as <- <-. eauto. Qed.
Lemma vm_cinst e c i : cinst (vm4 e) c i = cinst e c i.
Proof. unfold cinst. cbn. rewrite nth_error_map. destruct (nth_error (cs e) c) as [(o, x)|]; reflexivity. Qed.
Lemma vm_refa e a : RefA e a -> RefA (vm4 e) a.
Proof.
  intros (L & H). split; [cbn; rewrite length_map; exact L|]. intros o' xs w N E. apply vm_cs in N as (o & N & ->). cbn in E. destruct (iw o) as [w0|] eqn:E0; [|discriminate E]. injection E as <-. rewrite length_map. exact (H o xs w0 N E0).
Qed.
Lemma vm_refk e k : RefK e k -> RefK (vm4 e) k.
Proof. intros H w E. cbn in E. destruct (iw (up e)) as [w0|] eqn:E0; [|discriminate E]. injection E as <-. rewrite length_map. exact (H w0 E0). Qed.
Theorem vm_wf4 e : WF4 e -> WF4 (vm4 e).
Proof.
  intros (A & B & C & D & E & F & G & H & I & J & K & L).
  split; [intros c o' xs N; apply vm_cs in N as (o & N & ->); exact (vm_obswf o xs (A c o xs N))|]. split; [exact (vm_obswf _ _ B)|].
  split; [intros Q k Lk; cbn [vm4 up] in Lk; rewrite vm_wof, length_map in Lk; exact (C Q k Lk)|].
  split; [intros Q c i m Lm; rewrite vm_cinst in Lm; exact (D Q c i m Lm)|].
  split; [intros a k N; destruct (E a k N); split; [apply vm_refa|apply vm_refk]; assumption|].
  split; [intros k N; destruct (F k N) as (F1 & F2); split; [apply vm_refk; exact F1|exact F2]|].
  split; [intros a m k n N; destruct (G a m k n N) as (G1 & G2 & G3); split; [apply vm_refa; exact G1|split; [rewrite vm_cinst; exact G2|exact G3]]|].
  split; [intros a N; apply vm_refa, H, N|]. split; [intros k N; apply vm_refk, I, N|]. split; [exact J|]. split; [exact K|]. intros a N. apply vm_refa, L, N.
Qed.

(** The relation of the values gives that of the views, on what was read. *)
Definition Lifts (ok : V -> V -> Prop) (ok' : V' -> V' -> Prop) (o : @iobs V) : Prop :=
  forall w j sp v0 v, iw o = Some w -> nth_error w j = Some (sp, v0) -> nth_error (ir o) j = Some (sp, v) -> ok v0 v -> ok' (f sp v0) (f sp v).
Theorem vm_hccix ok ok' o w : iw o = Some w -> Lifts ok ok' o -> HCCIx ok o [] -> HCCIx ok' (vm o) [].
Proof.
  intros Ew Lf (H & Va & Rst). destruct Rst as ((W & Cp & Cm) & (R & P & G) & X). destruct (W w Ew) as (Sp & Vl).
  exists (map (fun x => (isp x, f (isp x) (ival x), iresp x)) H).
  assert (Nh : forall j, nth_error (map (fun x : itx => (isp x, f (isp x) (ival x), iresp x)) H) j = option_map (fun x => (isp x, f (isp x) (ival x), iresp x)) (nth_error H j)) by (intros j; apply nth_error_map).
  assert (Rs : forall j, resp_of (map (fun x : itx => (isp x, f (isp x) (ival x), iresp x)) H) j = resp_of H j) by (intros j; unfold resp_of; rewrite Nh; destruct (nth_error H j); reflexivity).
  assert (Is : map isp (map (fun x : itx => (isp x, f (isp x) (ival x), iresp x)) H) = map isp H) by (rewrite map_map; reflexivity).
  split; [unfold ValidI in *; rewrite Is; exact Va|]. split; [|split; [|]].
  - split; [|split].
    + intros w' E. cbn in E. rewrite Ew in E. injection E as <-. rewrite vm_places, Is. split; [exact Sp|]. apply nth_error_ext. intros j. rewrite !nth_error_map.
      destruct (nth_error H j) as [x|] eqn:Ex; [rewrite (hw_nth w H Sp Vl j x Ex); reflexivity|].
      assert (Lj : nth_error w j = None) by (apply nth_error_None; rewrite <- (length_map fst w), Sp, length_map; apply nth_error_None; exact Ex). rewrite Lj. reflexivity.
    + intros i Ne. rewrite length_map, Rs. exact (Cp i Ne).
    + intros i k s I L. rewrite Rs. exact (Cm i k s I L).
  - split; [|split].
    + intros j sp v' N. cbn [vm ir] in N. apply vm_nth in N as (v & N & ->). destruct (R j sp v N) as (v0 & g & Ex & O). exists (f sp v0), g. rewrite Nh, Ex. split; [reflexivity|]. pose proof (hw_nth w H Sp Vl j _ Ex) as Nw. exact (Lf w j sp v0 v Ew Nw N O).
    + intros sp E. cbn [vm ir ip] in *. rewrite length_map. destruct (P sp E) as (sp0 & v0 & g & Ex & A). exists sp0, (f sp0 v0), g. rewrite Nh, Ex. split; [reflexivity|exact A].
    + intros j. rewrite Rs. exact (G j).
  - constructor.
Qed.
Theorem vm_cons4 ok1 ok2 fwd ok1' ok2' fwd' e : (forall c o xs, nth_error (cs e) c = Some (o, xs) -> xs = [] /\ (exists w, iw o = Some w) /\ Lifts ok1 ok1' o) ->
  ux e = [] -> (exists w, iw (up e) = Some w) -> Lifts ok2 ok2' (up e) ->
  (forall c i k o w w' sp sp' v v', In ((c, i), k) (fq e) -> nth_error (cs e) c = Some (o, []) -> iw o = Some w -> iw (up e) = Some w' -> nth_error w i = Some (sp, v) -> nth_error w' k = Some (sp', v') -> fwd v v' -> fwd' (f sp v) (f sp' v')) ->
  Cons4 ok1 ok2 fwd e -> Cons4 ok1' ok2' fwd' (vm4 e).
Proof.
  intros Lc Ux (wu & Eu) Lu Lw (A & B & C & D & E & F & G & H & I & J). split; [|split; [|split; [|split; [exact D|split; [exact E|split; [exact F|split; [exact G|split; [|split; [exact I|]]]]]]]]].
  - intros c o' xs N. apply vm_cs in N as (o & N & ->). destruct (Lc c o xs N) as (-> & (w & Ew) & L). exact (vm_hccix ok1 ok1' o w Ew L (A c o [] N)).
  - cbn [vm4 up ux]. rewrite Ux in *. exact (vm_hccix ok2 ok2' _ wu Eu Lu B).
  - intros c i k v v' N Ev Ev'. unfold cval in Ev. unfold pval in Ev'. cbn [vm4 cs up fq] in *. rewrite nth_error_map in Ev. destruct (nth_error (cs e) c) as [(o, xs)|] eqn:Ec; [|discriminate Ev]. cbn [option_map fst snd] in Ev. destruct (Lc c o xs Ec) as (-> & (w & Ew) & _).
    rewrite vm_wof in Ev, Ev'. unfold RHop3.wof in Ev, Ev'. rewrite Ew in Ev. rewrite Eu in Ev'. rewrite nth_error_map in Ev, Ev'. destruct (nth_error w i) as [(sp, v0)|] eqn:Ei; [|discriminate Ev]. destruct (nth_error wu k) as [(sp', v0')|] eqn:Ek; [|discriminate Ev']. injection Ev as <-. injection Ev' as <-.
    apply (Lw c i k o w wu sp sp' v0 v0' N Ec Ew Eu Ei Ek). apply (C c i k v0 v0' N); [unfold cval; rewrite Ec|unfold pval]; unfold RHop3.wof; [rewrite Ew, Ei|rewrite Eu, Ek]; reflexivity.
  - intros Q a m k n N n' L Q'. apply (H Q a m k n N n' L). destruct Q' as [Q'|[Q'|(i' & Li & Q')]]; [left; exact Q'|right; left; exact Q'|right; right; exists i'; rewrite vm_cinst in Q'; auto].
  - intros a m k n sp v N Ew. cbn [vm4 up] in Ew. rewrite vm_wof in Ew. apply vm_nth in Ew as (v0 & Ew & _). destruct (J a m k n sp v0 N Ew) as [(v1 & N1)|(Ek & P)].
    + left. exists (f sp v1). cbn. rewrite nth_error_map, N1. reflexivity.
    + right. cbn. rewrite length_map. auto.
Qed.
End MAP.
