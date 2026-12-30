(** One dynamic section. Capacity 64, one blocked stream. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3Fields HFH3Frames HFH3Message HFH3Lifecycle
 HFH3Examples HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackState
 HFQpackSection HFQpackDecode HFHpackWire HFQpackWire HFH3Audit HFH3RequestPath
 HFXH3Free HFXH3End HFYLocal HYDirect3 HYBasis3.
Import ListNotations.

Definition entry := hd ([],[]) head503.
Definition initial := Table 64 64 0 [].
Definition updated := Table 64 64 0 [entry].
Definition block := [x02;x80;x10].
Definition sect := SectionData 0 1 0 [Indexed (After 0)].
Definition h := [x01;x03] ++ block.
Definition ins := Insert entry.
Definition suspended := Decoder initial 0 [sect] 1.
Definition awake := Decoder updated 0 [sect] 1.
Definition clear := Decoder updated 1 [] 1.
Definition gone := Decoder initial 0 [] 1.
Definition ack := Deliver sect head503 (Some (Ack 0)).
Definition abort := Abandon 0 (Some (Cancel 0)).
Definition start_log : log := [(Block 0 None block, Begin sect)].
Definition done_log := start_log ++ [(Local,Instruction ins);(Local,ack)].
Definition cut_log := start_log ++ [(Local,abort)].
Definition no_push (_ : nat) (_ : list field) := False.

Theorem decoder_fork :
  parse_section unlimited initial 0 block = Some sect /\
  decoder_step gone (Begin sect) suspended /\
  decode_section initial false sect = Wait /\
  (forall xs f es, ~ completed 0 xs suspended f es) /\
  decoder_step suspended (Instruction ins) awake /\
  decoder_step awake ack clear /\
  completed 0 done_log clear no_push [Headers head503] /\
  decoder_step suspended abort gone /\
  (forall f es, ~ completed 0 cut_log gone f es).
Proof.
  split; [reflexivity|]. split; [apply begin_section; reflexivity|].
  split; [reflexivity|]. split.
  - intros. apply no_blocked_completion. now left.
  - split; [apply decoder_update;reflexivity|].
    split; [exact (deliver awake sect [] head503 false eq_refl eq_refl)|].
    split.
    + split; [intros s []|]. split; [intros f [E|[E|[E|[]]]];discriminate|].
      exists [Item None sect head503 (Some (Ack 0))]. split; [split;reflexivity|].
      apply header_frame; [reflexivity|constructor].
    + split; [apply abandon; now left|]. intros f es (_ & N & _).
      apply (N (Some (Cancel 0))). right. now left.
Qed.

Definition wire := events request_prefix ++
  [XSay AtServer 0 h (UFrame (FHeaders block)) (Some head503);
   XFin AtServer 0; XArrive AtServer 0 5; XRead AtClient 0 h (UFrame (FHeaders block))].
Definition stopped := map CX wire ++ [end0].
Definition dec op := CX (XDec AtClient op 0).
Definition success := stopped ++ [dec (Instruction ins);dec ack;done0].
Definition cancelled := stopped ++ [dec abort].
Theorem histories : exists s, CRun stopped s /\ CRun success s /\ CRun cancelled s /\
  x_live s AtClient = true /\ Drained s AtServer 0.
Proof.
  assert (X : exists s, xgo ist0 wire = Some s) by (eexists;vm_compute;reflexivity).
  destruct X as (s & E). pose proof (proj1 (xrun_c _ _ (xgo_ok _ _ E))) as R.
  assert (L : x_live s AtClient = true /\ CStep s end0 s).
  { vm_compute in E. injection E as <-. split; [reflexivity|constructor;reflexivity]. }
  destruct L as (L & F). pose proof (CR_step _ _ _ _ R F) as A.
  assert (D : forall op, CStep s (dec op) s) by (intros; constructor; constructor;exact L).
  exists s. split; [exact A|]. split.
  - exact (CR_step _ _ _ _ (CR_step _ _ _ _ (CR_step _ _ _ _ A (D (Instruction ins))) (D ack)) (CS_done _ _ _ L)).
  - split; [exact (CR_step _ _ _ _ A (D abort))|]. split; [exact L|exact (end_inv _ _ _ _ F)].
Qed.

(** A local log for this fixed schedule. The single initial block is
    interpreted before the first insert. Instruction is the decoder's
    input, with no claim here about its peer's encoder stream. *)
Definition log_of : list cev -> log := flat_map (fun e =>
  match e with
  | CX (XRead AtClient 0 _ (UFrame (FHeaders b))) =>
      match parse_section unlimited initial 0 b with
      | Some s => [(Block 0 None b,Begin s)] | None => [] end
  | CX (XDec AtClient op _) => [(Local,op)]
  | _ => [] end).
Inductive steps : decoder -> log -> decoder -> Prop :=
| Nil d : steps d [] d
| Cons d d' d'' src op t : decoder_step d op d' -> steps d' t d'' ->
    steps d ((src,op)::t) d''.

Definition released := stopped ++ [dec (Instruction ins)].
Definition delivered := released ++ [dec ack].
Theorem log_paths :
  log_of stopped = start_log /\ log_of delivered = done_log /\ log_of cancelled = cut_log /\
  steps gone (log_of stopped) suspended /\ steps gone (log_of released) awake /\
  steps gone (log_of delivered) clear /\ steps gone (log_of cancelled) gone /\
  (forall es, ~ completed 0 (log_of stopped) suspended no_push es) /\
  (forall es, ~ completed 0 (log_of released) awake no_push es) /\
  (forall es, ~ completed 0 (log_of cancelled) gone no_push es) /\
  completed 0 (log_of delivered) clear no_push [Headers head503] /\
  success = delivered ++ [done0].
Proof.
  destruct decoder_fork as (_ & B & _ & N & I & D & C & A & K).
  do 3 (split; [reflexivity|]).
  split; [eapply Cons; [exact B|constructor]|].
  split; [eapply Cons; [exact B|eapply Cons; [exact I|constructor]]|].
  split; [eapply Cons; [exact B|eapply Cons; [exact I|eapply Cons; [exact D|constructor]]]|].
  split; [eapply Cons; [exact B|eapply Cons; [exact A|constructor]]|].
  split; [apply N|]. split.
  - intros es (H & _). exact (H sect (or_introl eq_refl) eq_refl).
  - split; [exact (K _)|]. split; [exact C|reflexivity].
Qed.

Theorem finished :
  existsb tell delivered = true /\
  finished_message unextended no_hop no_extra (Reply post) [Headers head503] NormalFin.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  exists [],head503,[]. left. split; [reflexivity|]. split; [constructor|].
  destruct (proj1 valid503) as (st & H & _).
  pose proof (status_unique _ _ _ (proj2 H) status503) as ->.
  exists 503. split; [exact H|]. split; [lia|]. split; [exact I|].
  split; [intros _;reflexivity|]. right. split; [intros [E _];discriminate|].
  right. split; [unfold no_content;intuition (discriminate || lia)|left;reflexivity].
Qed.
