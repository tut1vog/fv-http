(** * TD34-TD37 (file TDAlpha): a contract over the language of the RFC grammar

    Concept TD-alpha, docs/td-iii-a-v1.md.  An internal concept, not a
    registered candidate.

    The parameter of [TDContract] is a set of messages.  Here it is taken
    from the specification alone.  [RfcMsg]: the strings that are exactly
    one request for some choice the RFC leaves to a request parser
    ([Spec.Req], transcribed from the ABNF of RFC 9110 and RFC 9112;
    [Spec.Profile] is that list of choices).
    - [rfc_dec]: membership is decidable.  [rfc_code]: a stream of such
      messages has one first message, so the language frames itself.
      [ambiguous_refused]: why this is needed.
    - [rfc_read p]: the reader that follows the grammar with choices [p].
      [rfc_reads]: every one of them, for all [p], meets the reader's side.
      [rfc_safe]: so it is safe with every writer of the language.
      [rfc_inhabited]: safe may mean refused.
    - [GenMsg]: the messages that need no optional choice; [gen_weaker].
    What a contract does and does not say:
    - [diverge]: the first message the reader takes with another length:
      its index, its length, the length taken.  [diverge_walk].
      [answers_no_place]: the two answers do not tell which message.
    - [blame_reader], [blame_writer]: if there is one, a writer in the
      language puts it on the reader, a reader that meets its side puts it
      on a message outside the language.
    - [verdict]: guaranteed, or open; [verdict_sound].  [open_safe]: open is
      no evidence of a fault.
    - TD-F11, [count_open]: how many messages are read does not follow.
    - [contract_equal]: under a contract every message read is a message
      written.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia String.
From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec Exec Mono Sound SpRun Complete Prefix Main Catalogue Ambiguity Stream.
From FvHttp Require Import MTSufficiency JDDomain JDProfile JCLocal JCComp TDContext TDJoint TDLayer TDContract.
Import ListNotations.

(** ** TD34: the language *)
Definition RfcMsg (x : bytes) : Prop := exists p r k, ws_colon p = false /\ Req p x r [] k.

Lemma rfc_lenient x : RfcMsg x <-> exists r k, spec lenient_req x = OAccept r [] k.
Proof.
  split.
  - intros (p & r & k & W & H). apply (Req_mono p lenient_req (profile_le_lenient_req p W)) in H. destruct (spec_complete lenient_req _ _ _ _ H) as (r' & k' & E & _). eauto.
  - intros (r & k & E). exists lenient_req, r, k. split; [reflexivity|]. exact (spec_accept lenient_req x r [] k E).
Qed.

Definition rfc_msgb (x : bytes) : bool := match spec lenient_req x with OAccept _ [] _ => true | _ => false end.
Theorem rfc_dec x : rfc_msgb x = true <-> RfcMsg x.
Proof.
  rewrite rfc_lenient. unfold rfc_msgb. split.
  - destruct (spec lenient_req x) as [r [|b rest] k| |] eqn:E; try discriminate. eauto.
  - intros (r & k & ->). reflexivity.
Qed.

Lemma rfc_lang : Lang RfcMsg.
Proof. intros x (p & r & k & _ & H) ->. destruct (spec_complete p _ _ _ _ H) as (r' & k' & E & _). apply spec_consumes in E. cbn in E. lia. Qed.

(** What follows a message does not change it, whatever choices read it. *)
Lemma rfc_after p x t r rest k : RfcMsg x -> spec p (x ++ t) = OAccept r rest k -> rest = t.
Proof.
  intros M E. apply rfc_lenient in M as (r0 & k0 & E0). apply (spec_prefix_accept lenient_req x t) in E0. cbn [app] in E0.
  exact (proj2 (req_unique p lenient_req (x ++ t) _ _ _ _ _ _ (spec_accept _ _ _ _ _ E) (spec_accept _ _ _ _ _ E0))).
Qed.

Theorem rfc_code x y ts us : RfcMsg x -> RfcMsg y -> x ++ ts = y ++ us -> x = y.
Proof.
  intros Mx My E. apply rfc_lenient in My as (r & k & Ey). apply (spec_prefix_accept lenient_req y us) in Ey. cbn [app] in Ey. rewrite <- E in Ey.
  apply (rfc_after lenient_req x ts _ _ _ Mx) in Ey. subst us. exact (app_inv_tail _ _ _ E).
Qed.

(** In any language: where the first message is not unique, whoever meets
    the reader's side refuses. *)
Theorem ambiguous_refused M r x y ts us : Reads M r -> M x -> M y -> Forall M ts -> Forall M us -> concat (x :: ts) = concat (y :: us) -> length x <> length y -> r (concat (x :: ts)) = None.
Proof.
  intros H Mx My Mt Mu E N. pose proof (H x ts Mx Mt) as A. pose proof (H y us My Mu) as B. rewrite <- E in B.
  destruct (r (concat (x :: ts))) as [((m, c), k)|]; [exfalso; apply N; congruence|reflexivity].
Qed.

(** ** The readers of the grammar *)
Definition rfc_read (p : Profile) : rdesc := fun s =>
  match spec p s with OAccept _ rest k => let n := length s - length rest in Some (n, n, k) | _ => None end.

Lemma rfc_valid p : Valid (rfc_read p) /\ Tight (rfc_read p).
Proof.
  split; intros s m c k E; unfold rfc_read in E; destruct (spec p s) as [r rest k'| |] eqn:X; try discriminate; injection E as <- <- _; [|reflexivity].
  apply spec_consumes in X. lia.
Qed.

Theorem rfc_reads p : Reads RfcMsg (rfc_read p).
Proof.
  intros x ts Mx _. unfold rfc_read. cbn [concat]. destruct (spec p (x ++ concat ts)) as [r rest k| |] eqn:E; [|exact I|exact I].
  apply (rfc_after p x _ _ _ _ Mx) in E. subst rest. rewrite length_app. lia.
Qed.

Corollary rfc_safe p w : Writes RfcMsg w -> Safe w (rfc_read p).
Proof. intros W. destruct (rfc_valid p) as (V & T). exact (contract_sound RfcMsg w _ rfc_lang V T W (rfc_reads p)). Qed.

(** Not vacuous, and safe is not served: a chunked request and one with a
    bare LF are messages; the strictest reader takes the first and refuses
    the second. *)
Definition msg_chunked : bytes := list_byte_of_string "POST / HTTP/1.1" ++ [CR; LF] ++ list_byte_of_string "Host: a" ++ [CR; LF] ++
  list_byte_of_string "Transfer-Encoding: chunked" ++ [CR; LF] ++ [CR; LF] ++ list_byte_of_string "1" ++ [CR; LF] ++ list_byte_of_string "x" ++ [CR; LF] ++ list_byte_of_string "0" ++ [CR; LF] ++ [CR; LF].
Definition msg_lf : bytes := list_byte_of_string "GET / HTTP/1.1" ++ [LF] ++ list_byte_of_string "Host: a" ++ [LF; LF].
Theorem rfc_inhabited : RfcMsg msg_chunked /\ RfcMsg msg_lf /\ rfc_read strict (msg_chunked ++ msg_lf) = Some (length msg_chunked, length msg_chunked, false) /\ rfc_read strict msg_lf = None.
Proof. rewrite <- !rfc_dec. repeat split; vm_compute; reflexivity. Qed.

(** The same specification without its leniency: what remains when a
    recipient takes no optional choice.  A second language fixed in advance;
    its demand on a reader is weaker, also strictly. *)
Definition GenMsg (x : bytes) : Prop := exists r k, Req strict x r [] k.
Lemma gen_rfc x : GenMsg x -> RfcMsg x.
Proof. intros (r & k & H). exists strict, r, k. split; [reflexivity|exact H]. Qed.

Definition picky : rdesc := fun s => match rfc_read strict s with Some a => Some a | None => match s with [] => None | _ => Some (1, 1, true) end end.
Theorem gen_weaker : (forall r, Reads RfcMsg r -> Reads GenMsg r) /\ Reads GenMsg picky /\ ~ Reads RfcMsg picky.
Proof.
  split; [|split].
  - intros r H x ts Mx Mt. exact (H x ts (gen_rfc x Mx) (Forall_impl _ gen_rfc Mt)).
  - intros x ts (r & k & H) _. unfold picky, rfc_read. cbn [concat]. destruct (spec_complete strict _ _ _ _ H) as (r' & k' & E & _).
    apply (spec_prefix_accept strict x (concat ts)) in E. cbn [app] in E. rewrite E. cbn zeta. rewrite length_app. lia.
  - intros H. specialize (H msg_lf [] (proj1 (proj2 rfc_inhabited)) (Forall_nil _)). vm_compute in H. discriminate H.
Qed.

(** ** TD35, TD36: where a contract fails *)
Fixpoint diverge (i : nat) (r : rdesc) (w : list bytes) : option (nat * nat * nat) :=
  match w with
  | [] => None
  | x :: t => match r (concat w) with
              | None => None
              | Some (m, _, k) => if m =? length x then (if k then None else diverge (S i) r t) else Some (i, length x, m)
              end
  end.

Theorem diverge_walk r w : forall i, walk r w = true <-> diverge i r w <> None.
Proof.
  induction w as [|x w IH]; intros i; [split; [discriminate|intros H; exfalso; apply H; reflexivity]|]. cbn [walk diverge].
  destruct (r (concat (x :: w))) as [((m, c), k)|]; [|split; [discriminate|intros H; exfalso; apply H; reflexivity]].
  destruct (m =? length x); cbn [negb orb]; [|split; [discriminate|reflexivity]]. destruct k; [split; [discriminate|intros H; exfalso; apply H; reflexivity]|]. exact (IH (S i)).
Qed.

Lemma diverge_at r w : forall i j n m, diverge i r w = Some (j, n, m) ->
  exists x t c k, skipn (j - i) w = x :: t /\ i <= j /\ n = length x /\ m <> n /\ r (concat (x :: t)) = Some (m, c, k).
Proof.
  induction w as [|x w IH]; intros i j n m E; [discriminate|]. cbn [diverge] in E.
  destruct (r (concat (x :: w))) as [((m0, c), k)|] eqn:R; [|discriminate]. destruct (Nat.eqb_spec m0 (length x)) as [->|N].
  - destruct k; [discriminate|]. destruct (IH _ _ _ _ E) as (y & t & c' & k' & Sk & L & A). exists y, t, c', k'.
    replace (j - i) with (S (j - S i)) by lia. split; [exact Sk|]. split; [lia|exact A].
  - injection E as <- <- <-. exists x, w, c, k. rewrite Nat.sub_diag. repeat split; auto.
Qed.

Lemma writes_skipn M w n : Writes M w -> Writes M (skipn n w).
Proof. unfold Writes. rewrite !Forall_forall. intros H x I. apply H. rewrite <- (firstn_skipn n w). apply in_or_app. right. exact I. Qed.

(** Where they part is not in the two answers. *)
Definition second : rdesc := fun s => match s with [] => None | _ => if length s <=? 2 then Some (1, 1, true) else Some (2, 2, false) end.
Theorem answers_no_place : exists w r r', Writes Counted w /\ Valid r /\ Valid r' /\ Tight r /\ Tight r' /\
  fst (joint (sys w r)) = fst (joint (sys w r')) /\ diverge 0 r w = Some (0, 2, 1) /\ diverge 0 r' w = Some (1, 2, 1).
Proof.
  exists [[one; ax]; [one; ax]], (interp (Cut 1)), second. split; [repeat constructor; exists one, [ax]; split; reflexivity|].
  split; [apply dsl_valid|]. split.
  { intros s m c k E. unfold second in E. destruct s as [|a [|b [|d s]]]; cbn in E; try discriminate; injection E as <- <- <-; cbn; lia. }
  split; [apply dsl_tight|]. split.
  { intros s m c k E. unfold second in E. destruct s as [|a [|b [|d s]]]; cbn in E; try discriminate; injection E as <- <- <-; reflexivity. }
  repeat split; reflexivity.
Qed.

(** The writer is in the language: the message found breaks the reader's side. *)
Theorem blame_reader M r w i n m : Writes M w -> diverge 0 r w = Some (i, n, m) ->
  exists x ts c k, skipn i w = x :: ts /\ M x /\ Forall M ts /\ n = length x /\ m <> n /\ r (concat (x :: ts)) = Some (m, c, k) /\ ~ Reads M r.
Proof.
  intros W E. destruct (diverge_at r w 0 i n m E) as (x & t & c & k & Sk & _ & Ln & N & R). rewrite Nat.sub_0_r in Sk.
  pose proof (writes_skipn M w i W) as W'. rewrite Sk in W'. inversion W' as [|? ? Mx Mt]; subst. exists x, t, c, k. repeat split; auto.
  intros H. specialize (H x t Mx Mt). rewrite R in H. exact (N H).
Qed.

(** The reader meets its side: some message from there on is outside. *)
Theorem blame_writer M r w i n m : Reads M r -> diverge 0 r w = Some (i, n, m) -> ~ Writes M (skipn i w).
Proof.
  intros H E W. destruct (diverge_at r w 0 i n m E) as (x & t & c & k & Sk & _ & Ln & N & R). rewrite Nat.sub_0_r in Sk. rewrite Sk in W.
  inversion W as [|? ? Mx Mt]; subst. specialize (H x t Mx Mt). rewrite R in H. exact (N H).
Qed.

(** Two values.  [wb]: the writer's messages were checked; [rb]: the
    reader's side was proved. *)
Inductive averdict := Guaranteed | Undecided.
Definition verdict (wb rb : bool) : averdict := if wb && rb then Guaranteed else Undecided.
Theorem verdict_sound M w r wb rb : Lang M -> Valid r -> Tight r -> (wb = true -> Writes M w) -> (rb = true -> Reads M r) ->
  verdict wb rb = Guaranteed -> Safe w r.
Proof.
  intros L V T Hw Hr E. unfold verdict in E. destruct wb; [|discriminate]. destruct rb; [|discriminate]. exact (contract_sound M w r L V T (Hw eq_refl) (Hr eq_refl)).
Qed.

(** A writer outside the language, a reader that breaks its side with it, and a safe pair. *)
Theorem open_safe : let M := Counted in let w := [[one; ax; dx]] in let r := interp (Fixed 3) in
  ~ Writes M w /\ ~ Reads M r /\ Safe w r.
Proof.
  cbn zeta. split; [|split].
  - intros W. inversion W as [|? ? (n & y & E & L) _]; subst. injection E as <- <-. discriminate L.
  - intros R. assert (A : Counted [one; ax]) by (exists one, [ax]; split; reflexivity).
    specialize (R [one; ax] [[one; ax]] A (Forall_cons _ A (Forall_nil _))). vm_compute in R. discriminate R.
  - split; byb.
Qed.

(** ** TD37, TD-F11: what is left to the execution *)
Theorem count_open : let M := Counted in let w := [[one; ax]; [one; ax]] in
  Writes M w /\ Reads M lenb /\ Reads M silent /\ joint (sys w lenb) = ((false, false), []) /\ joint (sys w silent) = ((false, false), [(true, 2); (true, 2)]).
Proof.
  cbn zeta. split; [repeat constructor; exists one, [ax]; split; reflexivity|]. split; [exact (proj2 counted_reads)|]. split; [intros x ts _ _; exact I|]. split; reflexivity.
Qed.

Theorem contract_equal M w r : Lang M -> Valid r -> Tight r -> Writes M w -> Reads M r -> forall s m c, In (s, m, c) (rd (sys w r)) -> In (s, m) (wr (sys w r)).
Proof.
  intros L V T W R s m c I. destruct (contract_sound M w r L V T W R) as (Nc & Ne).
  destruct (in_dec (fun a b : nat * nat => ltac:(decide equality; apply Nat.eq_dec) : {a = b} + {a <> b}) (s, m) (wr (sys w r))) as [J|N]; [exact J|exfalso].
  apply Nc. exists s, m, c. split; [exact I|]. intros a b J (-> & Lb). destruct (Nat.eq_dec m b) as [->|X]; [exact (N J)|]. apply Ne. exists s, m, c, b. auto.
Qed.
