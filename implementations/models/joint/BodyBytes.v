(** * DELTA76: octets on the line, octets of the content, octets of the framing

    [Consumed l q] says that place [q] of the line is in a message that the
    reader took ([CommFacts]).  It does not say that the octet is content.
    [NgxBodies] says what of the body is content and what became of it.  Here
    the two are put together, for a request that nginx read to its end, at the
    origin and at the client side of the proxy ([Reader]):

    - [message_taken]: every octet from the first of the message to its end was
      consumed, and none of them was dropped;
    - [body_octet]: an octet of the body is one of these, and it is one of
      two kinds, never both: content, then it was processed or discarded; or
      framing (the size of a chunk, an extension, CR LF, the last chunk, the
      trailer), then the reader took it with the body, it has no class as
      content, and it is still consumed and not dropped;
    - [open_octet]: the same of a body that is not read to its end, up to the
      place where the reader stands.

    So [Dropped] is only for octets that belong to no message; an octet that
    is not in the decoded body does not become [Dropped] by that.  The same
    content may come in chunks at the proxy and with a length at the origin:
    then the places and the framing differ, and [ChunkPass.body_agree] is about
    the content.  [body_all], [open_all]: under the contracts of the C code each
    place of a body has its place on the line, for every request.
    No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From NginxFV Require SpecBodyEnd.
From FvNgxBridge Require ReqLineStep IVNgxCallerRun.
From FvNgxBridge Require Import IVNgxCaller.
From IVLife Require Import NgxLife.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxChunk NgxBodies NgxOctets NgxBytes.
From DMNgxProxy Require NgxProxyChunk.
From DMJoint Require Import NgxCorr PxReads ReqAgree PartRead ChunkPass BodyFacts BodyOctets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module NY := DMNginx.NgxBytes.
Module BO := DMNginx.NgxBodies.
Module NC := DMNginx.NgxChunk.

(** ** One reader *)
Section SIDE.
Variables (cd : D.code) (s : D.st).
Hypothesis R : NC.client_run cd s.
(** Place [q] is in request [n], as far as it was read. *)
Definition Within (n q : nat) : Prop := exists a z g, req_at cd s n = Some (a, z, g, true) /\ a <= q < z.
Definition Framing (n : nat) (z : Z) : Prop := ~ BO.ContentPresent s n z /\ exists h, BO.Covered (D.s_octs s) n h z.
Lemma life_span n l : nth_error (D.s_lives s) n = Some l -> D.whole (D.l_end l) -> req_at cd s n = Some (first_of cd l, end_of cd l, Complete, true).
Proof. intros E W. unfold req_at. rewrite E, (life_whole _ _ W). reflexivity. Qed.
Theorem message_kept n l q : nth_error (D.s_lives s) n = Some l -> D.whole (D.l_end l) -> first_of cd l <= q < end_of cd l -> Within n q /\ ~ SO.SideDropped s (Z.of_nat q).
Proof.
  intros E W L. split; [do 3 eexists; split; [exact (life_span _ _ E W)|exact L]|]. destruct (BO.bo_lives _ (BO.body_forms _ _ R) _ (nth_error_In _ _ E)) as (F & _). pose proof (proj1 (BO.form_whole _ _ F W)) as P. rewrite (NC.place_whole _ W) in P.
  refine (proj2 (NY.life_taken _ _ _ _ R (nth_error_In _ _ E) _)). unfold end_of in L. lia.
Qed.
Theorem body_kept_octet n l z q : nth_error (D.s_lives s) n = Some l -> D.whole (D.l_end l) -> (D.stands (D.l_at l) <= z < NC.place (D.l_end l))%Z -> NY.OnLine cd l z q ->
  Within n q /\ ~ SO.SideDropped s (Z.of_nat q) /\
  ((BO.ContentPresent s n z /\ (BO.RequestContentProcessed s n z \/ BO.RequestContentDiscarded s n z)) \/
   (Framing n z /\ ~ BO.RequestContentProcessed s n z /\ ~ BO.RequestContentDiscarded s n z /\ ~ BO.RequestContentPending s n z)).
Proof.
  intros E W L O. destruct (NY.body_on_line _ _ _ _ _ _ R E W L O) as (B & _ & D0). split; [|split; [exact D0|]].
  - do 3 eexists. split; [exact (life_span _ _ E W)|]. unfold first_of, end_of. lia.
  - pose proof (proj1 (BO.le_life _ (BO.ledger_run _ _ R) _ _ E z) L) as Cv. pose proof (BO.OfLife _ _ _ _ l E eq_refl eq_refl) as At.
    destruct (in_dec Z.eq_dec z (BO.content_places (D.l_at l) (IVNgxCaller.got (c_ph (D.l_end l))))) as [I|I].
    + left. assert (P : BO.ContentPresent s n z) by (apply (BO.present_in _ _ _ _ _ At); exact I). split; [exact P|exact (BO.completed_taken _ _ _ _ _ R E W P)].
    + right. assert (P : ~ BO.ContentPresent s n z) by (intros P; apply I; exact (proj1 (BO.present_in _ _ _ _ _ At) P)). split; [split; [exact P|exact Cv]|exact (BO.absent_no_class _ _ _ P)].
Qed.
(** The body is still read. *)
Definition CurOnLine (o : D.obj) (z : Z) (q : nat) : Prop := Z.of_nat q = (NgxFacts.shift (D.cd_mem cd) (D.o_beg o) (D.o_tb o) + z)%Z.
Theorem open_kept_octet o at0 z q : D.s_cur s = Some o -> BO.with_body o -> D.o_at o = Some at0 -> NC.in_chunks (D.o_c o) \/ D.by_length (D.o_c o) -> (D.stands at0 <= z < NC.place (D.o_c o))%Z -> CurOnLine o z q ->
  let n := len (D.s_lives s) in Within n q /\ ~ SO.SideDropped s (Z.of_nat q) /\
  ((BO.ContentPresent s n z /\ (BO.RequestContentProcessed s n z \/ BO.RequestContentDiscarded s n z)) \/
   (Framing n z /\ ~ BO.RequestContentProcessed s n z /\ ~ BO.RequestContentDiscarded s n z /\ ~ BO.RequestContentPending s n z)).
Proof.
  intros Eo (Ho & Lo) Ea Ph L O n. destruct (NY.ex_cur _ _ (NY.extent_run _ _ R) _ Eo Lo) as (((c0 & Bg & B0) & F1 & F2) & _ & Q). destruct (proj1 Q Ho) as (a & Ea' & St). rewrite Ea in Ea'. injection Ea' as <-.
  destruct (BO.bo_late _ (BO.body_forms _ _ R) _ Eo Ho) as (a & Ea' & Fo & _). rewrite Ea in Ea'. injection Ea' as <-. destruct (BO.form_low _ _ Fo Ph) as (Lo1 & Lo2).
  assert (Sc : scan (D.o_beg o) = Some (NgxFacts.starts_at (D.o_beg o)) /\ scan (D.o_c o) = Some (NC.place (D.o_c o))).
  { split; [unfold scan, NgxFacts.starts_at; rewrite Bg, B0; reflexivity|]. destruct Ph as [(c & P)|By]; [unfold scan, NC.place; rewrite P; reflexivity|]. rewrite (NC.place_length _ By). unfold D.by_length in By. unfold scan, D.stands. destruct (c_ph (D.o_c o)) as [| | | | | | |e]; try contradiction; [reflexivity|]. destruct e; try contradiction. reflexivity. }
  destruct Sc as (S1 & S2). unfold CurOnLine, NgxFacts.shift, IVNgxCallerRun.PL.blen in *. split; [|split].
  - unfold Within, req_at, n. rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl. unfold half, taken. rewrite Eo, Lo, S1, S2. destruct (Nat.eqb_spec (Z.to_nat (NC.place (D.o_c o) - NgxFacts.starts_at (D.o_beg o))) 0) as [X|X]; [lia|]. do 3 eexists. split; [reflexivity|]. lia.
  - refine (NY.took_not_lost _ _ _ R _). unfold SO.SideTaken. lia.
  - assert (Cv : exists h, BO.Covered (D.s_octs s) n h z) by (apply (proj1 (BO.le_cur _ (BO.ledger_run _ _ R) _ _ Eo (conj Ho Lo) Ea) Ph z); exact L).
    pose proof (BO.OfCur s n at0 _ o eq_refl Eo (conj Ho Lo) Ea eq_refl) as At. destruct (in_dec Z.eq_dec z (BO.content_places at0 (IVNgxCaller.got (c_ph (D.o_c o))))) as [I|I].
    + left. assert (P : BO.ContentPresent s n z) by (apply (BO.present_in _ _ _ _ _ At); exact I). split; [exact P|]. destruct Cv as ([|] & Cv); [left|right]; split; assumption.
    + right. assert (P : ~ BO.ContentPresent s n z) by (intros P; apply I; exact (proj1 (BO.present_in _ _ _ _ _ At) P)). split; [split; [exact P|exact Cv]|exact (BO.absent_no_class _ _ _ P)].
Qed.
End SIDE.

(** ** Both readers of the joint system *)
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (NgxProxyChunk.nginx_proxy_body cd1 (zs hostv)) (NC.nginx_body cd2)).
Local Abbreviation Joined := (jo_run (NgxProxyChunk.nginx_proxy_body cd1 (zs hostv)) (NC.nginx_body cd2) Cl B).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
(** A line on which nginx reads requests, with the code and the state that read it. *)
Inductive Reader (j : Jt) : line -> D.code -> D.st -> Prop :=
| RdProxy : Reader j (Line Down ToServer) cd1 (X.p_n (jo_px j))
| RdOrigin : Reader j (Line (Up 0) ToServer) cd2 (jo_or j).
Lemma reader_run j l cd s : Joined j -> Reader j l cd s -> NC.client_run cd s.
Proof. intros J [|]; destruct (body_roles _ _ _ _ _ j J) as (R1 & R2); [exact (NgxProxyChunk.pbody_client_run _ _ _ R1)|exact (NC.body_client_run _ _ R2)]. Qed.
Lemma within_says j l cd s n q : Reader j l cd s -> Within cd s n q -> jsays j (Consumed l q).
Proof. intros Rd (a & z & g & G & L). unfold jsays, BodyFacts.jsays. cbn [says]. apply in_msg_is. exists n, a, z, g, true. split; [|exact L]. destruct Rd; exact G. Qed.
Lemma undropped j l cd s q : Reader j l cd s -> ~ SO.SideDropped s (Z.of_nat q) -> ~ jsays j (Dropped l q).
Proof. intros Rd N H. apply N. destruct Rd; [exact (proj1 (proj1 (side_lost cd1 cd2 hostv j q)) H)|exact (proj1 (proj2 (side_lost cd1 cd2 hostv j q)) H)]. Qed.
Theorem message_taken j l cd s n li q : Joined j -> Reader j l cd s -> nth_error (D.s_lives s) n = Some li -> D.whole (D.l_end li) -> first_of cd li <= q < end_of cd li -> jsays j (Consumed l q) /\ ~ jsays j (Dropped l q).
Proof. intros J Rd E W L. destruct (message_kept _ _ (reader_run _ _ _ _ J Rd) _ _ _ E W L) as (A & N). split; [exact (within_says _ _ _ _ _ _ Rd A)|exact (undropped _ _ _ _ _ Rd N)]. Qed.
Theorem body_octet j l cd s n li z q : Joined j -> Reader j l cd s -> nth_error (D.s_lives s) n = Some li -> D.whole (D.l_end li) -> (D.stands (D.l_at li) <= z < NC.place (D.l_end li))%Z -> NY.OnLine cd li z q ->
  (jsays j (Consumed l q) /\ ~ jsays j (Dropped l q)) /\
  ((BO.ContentPresent s n z /\ (BO.RequestContentProcessed s n z \/ BO.RequestContentDiscarded s n z)) \/
   (Framing s n z /\ ~ BO.RequestContentProcessed s n z /\ ~ BO.RequestContentDiscarded s n z /\ ~ BO.RequestContentPending s n z)).
Proof. intros J Rd E W L O. destruct (body_kept_octet _ _ (reader_run _ _ _ _ J Rd) _ _ _ _ E W L O) as (A & N & K). split; [split; [exact (within_says _ _ _ _ _ _ Rd A)|exact (undropped _ _ _ _ _ Rd N)]|exact K]. Qed.
Theorem open_octet j l cd s o at0 z q : Joined j -> Reader j l cd s -> D.s_cur s = Some o -> BO.with_body o -> D.o_at o = Some at0 -> NC.in_chunks (D.o_c o) \/ D.by_length (D.o_c o) -> (D.stands at0 <= z < NC.place (D.o_c o))%Z -> CurOnLine cd o z q ->
  let n := len (D.s_lives s) in (jsays j (Consumed l q) /\ ~ jsays j (Dropped l q)) /\
  ((BO.ContentPresent s n z /\ (BO.RequestContentProcessed s n z \/ BO.RequestContentDiscarded s n z)) \/
   (Framing s n z /\ ~ BO.RequestContentProcessed s n z /\ ~ BO.RequestContentDiscarded s n z /\ ~ BO.RequestContentPending s n z)).
Proof. intros J Rd E W A P L O n. destruct (open_kept_octet _ _ (reader_run _ _ _ _ J Rd) _ _ _ _ E W A P L O) as (Wi & N & K). split; [split; [exact (within_says _ _ _ _ _ _ Rd Wi)|exact (undropped _ _ _ _ _ Rd N)]|exact K]. Qed.
(** Under the contracts of the C code each place of a body is on the line. *)
Lemma contract_kept cd : Contracts cd -> (forall x, D.cd_set cd x -> SpecBodyEnd.kept_ok x) /\ (forall x, D.cd_late cd x -> SpecBodyEnd.copied_ok x).
Proof. intros [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf]. split; assumption. Qed.
Lemma reader_contract j l cd s : Contracts cd1 -> Contracts cd2 -> Reader j l cd s -> Contracts cd.
Proof. intros A C Rd. destruct Rd; assumption. Qed.
Theorem body_all j l cd s n li z : Contracts cd1 -> Contracts cd2 -> Joined j -> Reader j l cd s -> nth_error (D.s_lives s) n = Some li -> D.whole (D.l_end li) -> (D.stands (D.l_at li) <= z < NC.place (D.l_end li))%Z ->
  exists q, NY.OnLine cd li z q /\ (jsays j (Consumed l q) /\ ~ jsays j (Dropped l q)) /\
  ((BO.ContentPresent s n z /\ (BO.RequestContentProcessed s n z \/ BO.RequestContentDiscarded s n z)) \/
   (Framing s n z /\ ~ BO.RequestContentProcessed s n z /\ ~ BO.RequestContentDiscarded s n z /\ ~ BO.RequestContentPending s n z)).
Proof.
  intros A C J Rd E W L. destruct (contract_kept _ (reader_contract _ _ _ _ A C Rd)) as (K1 & K2). destruct (NY.body_place_there _ K1 K2 _ _ _ (reader_run _ _ _ _ J Rd) (nth_error_In _ _ E) W L) as (q & O).
  exists q. split; [exact O|]. exact (body_octet _ _ _ _ _ _ _ _ J Rd E W L O).
Qed.
Theorem open_all j l cd s o at0 z : Contracts cd1 -> Contracts cd2 -> Joined j -> Reader j l cd s -> D.s_cur s = Some o -> BO.with_body o -> D.o_at o = Some at0 -> NC.in_chunks (D.o_c o) \/ D.by_length (D.o_c o) -> (D.stands at0 <= z < NC.place (D.o_c o))%Z ->
  let n := len (D.s_lives s) in exists q, CurOnLine cd o z q /\ (jsays j (Consumed l q) /\ ~ jsays j (Dropped l q)) /\
  ((BO.ContentPresent s n z /\ (BO.RequestContentProcessed s n z \/ BO.RequestContentDiscarded s n z)) \/
   (Framing s n z /\ ~ BO.RequestContentProcessed s n z /\ ~ BO.RequestContentDiscarded s n z /\ ~ BO.RequestContentPending s n z)).
Proof.
  intros A C J Rd E W Ea P L n. destruct (contract_kept _ (reader_contract _ _ _ _ A C Rd)) as (K1 & K2). destruct W as (Hh & Hl). destruct (NY.open_place_there _ K1 K2 _ _ _ _ (reader_run _ _ _ _ J Rd) E Hh Hl Ea (proj1 L)) as (q & O).
  exists q. split; [exact O|]. exact (open_octet _ _ _ _ _ _ _ _ J Rd E (conj Hh Hl) Ea P L O).
Qed.
End PAIR.
