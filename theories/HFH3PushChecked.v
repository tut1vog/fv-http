(** RFC 9114 §§4.6, 7.2.5. A strict success path for usable promises.
    The policy is evaluated on the very fields delivered by QPACK.
    The caller supplies connection history, current credit and origin
    verification. A refused promise does not imply failure of the reply. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFH3Fields HFH3Message HFH3Frames HFH3PushOrder HFInterimSeries.
From FvHttp Require HFH3FrameUse HFH3Lifecycle HFH3Delivery HFQpackDecode
  HFQpackSection HFHpackWire HFH3Examples.
Import ListNotations.

Record policy := Policy {
  cacheable : list field -> Prop;
  safe : bytes -> Prop;
  indicates_content : list field -> Prop;
  authoritative : list field -> bytes -> Prop
}.
Definition usable pol ext hop other fs m :=
  request_message ext hop other m fs [] None /\
  pushable fs (authoritative pol fs) (cacheable pol fs)
    (safe pol m) (indicates_content pol fs) False.
Definition prior (history : list association) : promises :=
  map (fun a => (pid a,request a)) history.

Definition allow_promise pol ext hop other limit history id fs :=
  within limit id /\ consistent (prior history) id fs /\
  exists m, usable pol ext hop other fs m.
Theorem repeated pol ext hop other limit history id fs sid old :
  allow_promise pol ext hop other limit history id fs ->
  In (Associate sid id old) history -> fs = old.
Proof.
  intros [_ [C _]] H. apply C. unfold prior.
  apply in_map_iff. exists (Associate sid id old). auto.
Qed.

Inductive checked p pol ext hop other limit sid :
  HFQpackDecode.decoder -> list association -> bytes -> list event ->
  HFQpackDecode.decoder -> list association -> Prop :=
| done d h : checked p pol ext hop other limit sid d h [] [] d h
| ordinary d h input r rest e t es u log :
    envelope input = Some (r,rest) -> tag r <> 5 ->
    event3 p sid d r e t ->
    checked p pol ext hop other limit sid t h rest es u log ->
    checked p pol ext hop other limit sid d h input (e::es) u log
| promised d h input pl rest id block s ready fs f t es u log :
    envelope input = Some (Raw 5 pl,rest) ->
    HFH3FrameUse.push_frame p d sid pl id block s ready fs f t ->
    allow_promise pol ext hop other limit h id fs ->
    checked p pol ext hop other limit sid t (Associate sid id fs :: h) rest es u log ->
    checked p pol ext hop other limit sid d h input (Promise::es) u log.

Theorem projection p pol ext hop other limit sid d h input es u log :
  checked p pol ext hop other limit sid d h input es u log ->
  reads3 p sid d input es u.
Proof.
  induction 1.
  - constructor.
  - econstructor; eassumption.
  - destruct H0 as [_ [_ C]]. econstructor; [exact H|eapply Push3; exact C|assumption].
Qed.

Definition reply p pol ext hop other limit sid d h input es u log m :=
  identifiers AtClient Bidi sid /\
  checked p pol ext hop other limit sid d h input es u log /\
  accepted ext hop other (Reply m) es.

(** Consume the entire suffix of the push stream, including any
    informational responses, on the actual unidirectional stream. *)
Definition fulfilled p pol ext hop other limit used sid d input id log m es t :=
  exists rest carrier fs,
    HFH3FrameUse.push_stream limit used id input rest sid ext hop other m es /\
    reads3 p sid d rest es t /\ In (Associate carrier id fs) log /\
    allow_promise pol ext hop other limit log id fs /\ usable pol ext hop other fs m.
Theorem method_bound p pol ext hop other limit used sid d input id log m es t stream fs :
  fulfilled p pol ext hop other limit used sid d input id log m es t ->
  In (Associate stream id fs) log -> field_values method_name fs = [m].
Proof.
  intros (rest & c & x & _ & _ & _ & A & [[[_ [M _]] _] _]) I.
  now rewrite <- (repeated _ _ _ _ _ _ _ _ _ _ A I).
Qed.

Definition bad := [x05;x03;x00;x00;x00] ++ h3final.
Example unchecked :
  reads3 HFHpackWire.unlimited 0 q0 bad [Promise; Headers HFInterimSeries.no_content] q0 /\
  accepted unextended no_hop web (Reply get) [Promise; Headers HFInterimSeries.no_content].
Proof.
  split; [|exact complete3].
  eapply More3 with (r:=Raw 5 [x00;x00;x00]) (rest:=h3final); [reflexivity| |exact final3].
  set (s := HFQpackSection.SectionData 0 0 0 []).
  set (d := HFQpackDecode.Decoder (HFQpackDecode.resident_table q0) 0 [s] 0).
  eapply Push3 with (i:=0) (s:=s) (ready:=d) (fs:=[]) (feedback:=None).
  exists [x00;x00],d. split; [reflexivity|].
  split; [split; [reflexivity|constructor; reflexivity]|].
  split; [constructor|]. split; [|reflexivity].
  exact (HFQpackDecode.deliver d s [] [] true eq_refl eq_refl).
Qed.
Theorem no_credit p pol ext hop other sid d h pl rest input es u log :
  envelope input = Some (Raw 5 pl,rest) ->
  ~ checked p pol ext hop other None sid d h input es u log.
Proof.
  intros E C. inversion C; subst; [discriminate| |].
  - exfalso. apply H0. assert (r = Raw 5 pl) by congruence. subst. reflexivity.
  - match goal with A : allow_promise _ _ _ _ None _ _ _ |- _ => exact (proj1 A) end.
Qed.
Example excluded pol es t log :
  ~ checked HFHpackWire.unlimited pol unextended no_hop web None 0 q0 [] bad es t log.
Proof. eapply no_credit with (pl:=[x00;x00;x00]) (rest:=h3final). reflexivity. Qed.

(** A complete success witness. All origin and cacheability assumptions
    of this fixture are restricted to the single promised request. *)
Section Witness.
Import HFQpackSection HFH3Examples.
Definition pol := Policy (fun fs => fs = query) (fun m => m = get)
  (fun _ => False) (fun fs a => fs = query /\ a = [x61]).
Definition log := [Associate 0 0 query].
Definition block := [x00;x00;xd1;xd7;x50;x01;x61;x51;x02;x2f;x2f].
Definition input := [x05;x0c;x00] ++ block ++ h3final.
Definition lines_ := [Indexed (Static 17); Indexed (Static 23);
  Named false (Static 0) [x61]; Named false (Static 1) [x2f;x2f]].
Lemma allowed : usable pol unextended no_hop no_extra query get.
Proof.
  split; [exact query_valid|]. split; [reflexivity|]. split; [reflexivity|].
  split; [tauto|]. split; [tauto|]. exists [x61].
  split; [reflexivity|]. split; [discriminate|]. split; reflexivity.
Qed.

Lemma on_request :
  reply HFHpackWire.unlimited pol unextended no_hop no_extra (Some 0)
    0 q0 [] input [Promise;Headers HFInterimSeries.no_content] q0 log get.
Proof.
  split; [split; reflexivity|]. split; [|exact complete3].
  set (s := SectionData 0 0 0 lines_).
  set (d := HFQpackDecode.Decoder (HFQpackDecode.resident_table q0) 0 [s] 0).
  eapply promised with (pl:=x00::block) (rest:=h3final) (id:=0) (block:=block)
    (s:=s) (ready:=d) (fs:=query) (f:=None) (t:=q0); [reflexivity| | |].
  - split; [split; reflexivity|]. split; [reflexivity|].
    exists block,d. split; [reflexivity|].
    split; [split; [reflexivity|constructor; reflexivity]|].
    split; [constructor|]. split; [|reflexivity].
    exact (HFQpackDecode.deliver d s [] query true eq_refl eq_refl).
  - split; [exact (Nat.le_refl 0)|]. split; [intros x H; contradiction|].
    exists get. exact allowed.
  - eapply ordinary with (r:=Raw 1 [x00;x00;xff;x01]) (rest:=[]) (t:=q0);
      [reflexivity|discriminate| |constructor].
    set (r := HFInterimSeries.static 64).
    set (u := HFQpackDecode.Decoder (HFQpackDecode.resident_table q0) 0 [r] 0).
    eapply Headers3 with (s:=r) (ready:=u) (feedback:=None).
    exists [x00;x00;xff;x01],u. split; [reflexivity|].
    split; [split; [reflexivity|constructor; reflexivity]|].
    split; [constructor|]. split; [|reflexivity].
    exact (HFQpackDecode.deliver u r [] HFInterimSeries.no_content true eq_refl eq_refl).
Qed.

Lemma on_push :
  fulfilled HFHpackWire.unlimited pol unextended no_hop no_extra (Some 0)
    [] 3 q0 (x01::x00::h3final) 0 log get [Headers HFInterimSeries.no_content] q0.
Proof.
  exists h3final,0,query. split.
  - split.
    + split; [exact (Nat.le_refl 0)|]. split; [tauto|].
      exists (x00::h3final). split; reflexivity.
    + split; [split; reflexivity|]. split; [reflexivity|].
      destruct complete3 as (i & h & bs & [[S A]|(tr & S & _)]);
        [|discriminate].
      injection S as <- <- <-. exists [],HFInterimSeries.no_content,[].
      left. split; [reflexivity|exact A].
  - split.
    + eapply More3 with (r:=Raw 1 [x00;x00;xff;x01]) (rest:=[]) (t:=q0);
        [reflexivity| |constructor].
      set (s := SectionData 3 0 0 [Indexed (Static 64)]).
      set (d := HFQpackDecode.Decoder (HFQpackDecode.resident_table q0) 0 [s] 0).
      eapply Headers3 with (s:=s) (ready:=d) (feedback:=None).
      exists [x00;x00;xff;x01],d. split; [reflexivity|].
      split; [split; [reflexivity|constructor; reflexivity]|].
      split; [constructor|]. split; [|reflexivity].
      exact (HFQpackDecode.deliver d s [] HFInterimSeries.no_content true eq_refl eq_refl).
    + split; [now left|]. split; [|exact allowed].
      split; [exact (Nat.le_refl 0)|]. split; [|exists get; exact allowed].
      intros x [E|F]; [now injection E|contradiction].
Qed.
End Witness.

Definition coherent log :=
  forall a, In a log -> consistent (prior log) (pid a) (request a).
Lemma extend log sid id fs :
  coherent log -> consistent (prior log) id fs ->
  coherent (Associate sid id fs :: log).
Proof.
  intros H C a [<-|I] old [E|P].
  - now injection E.
  - exact (C old P).
  - injection E as J K. subst id old. symmetry. apply C.
    apply in_map_iff. exists a. auto.
  - exact (H a I old P).
Qed.
Theorem history_checked p pol ext hop other limit sid d h input es u log :
  checked p pol ext hop other limit sid d h input es u log ->
  coherent h -> coherent log /\ incl h log /\
    (forall a, In a log -> ~ In a h ->
      carrier a = sid /\ within limit (pid a) /\
      exists m, usable pol ext hop other (request a) m).
Proof.
  induction 1; intros K.
  - split; [exact K|]. split; [apply incl_refl|]. intuition.
  - auto.
  - destruct H1 as [B [C U]].
    destruct (IHchecked (extend _ _ _ _ K C)) as [A [I R]].
    split; [exact A|]. split; [intros a P; apply I; now right|].
    intros a P N.
    destruct (Nat.eq_dec (pid a) id) as [E|E].
    + assert (X : request a = fs).
      { apply (A a P). apply in_map_iff. exists (Associate sid id fs).
        split; [cbn; now rewrite E|apply I; now left]. }
      destruct (Nat.eq_dec (carrier a) sid) as [Y|Y].
      * rewrite E,X. auto.
      * apply R; [exact P|]. intros [F|F]; [subst a; now apply Y|contradiction].
    + apply R; [exact P|]. intros [F|F]; [subst a; now apply E|contradiction].
Qed.
