(** * DELTA-D3-B (file NgxCaps): what nginx counts on a connection

    As [NgxTimes], these definitions come from the system of two nginx
    (DELTA-O93, implementations/pair/CapWorld.v) and look at one connection of one nginx only.

    - [caps]: the limits, and [dcaps] their defaults;
    - [reqs]: c->requests, read from the state; [deed]: what one step does to
      it, and to what the object says;
    - [Rested]: what holds between two requests;
    - [throws]: that what is read is only to be thrown away, and for which of
      two reasons; [sec], [rest]: the time that is left for it;
    - [ok_after], [last_after]: the two records of CapWorld that nginx keeps
      for a connection of a client, after a step on it.

    Read by hand from nginx 1.31.10 (docs/delta-o93.md has the lines).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMNginx Require NgxSide NgxChunk.
From DMNginx Require Import NgxTimes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module NB := DMNginx.NgxChunk.
Local Abbreviation len := List.length.

(** ** The limits *)
Record caps := Caps { cp_req : nat; cp_ms : nat; cu_req : nat; cu_ms : nat; cu_room : nat; c_drain : nat }.
(** keepalive_requests 1000, keepalive_time 1h, for clients and in an upstream;
    the cache of an upstream: 32; lingering_time 30s. *)
Definition dcaps : caps := Caps 1000 (3600 * 1000) 1000 (3600 * 1000) 32 30.

(** ** What is counted *)
Definition is_kept (e : D.oct_ev) : bool := match e with D.Kept _ => true | _ => false end.
Definition kepts (n : D.st) : nat := len (filter is_kept (D.s_octs n)).
(** c->requests toward a client: the requests that were begun. *)
Definition reqs (n : D.st) : nat := kepts n + match D.s_cur n with Some _ => 1 | None => 0 end.
Lemma kepts_app F G : len (filter is_kept (F ++ G)) = len (filter is_kept F) + len (filter is_kept G). Proof. now rewrite filter_app, length_app. Qed.
Lemma kepts_came a b : len (filter is_kept (D.came a b)) = 0. Proof. unfold D.came. destruct (a <? b)%Z; reflexivity. Qed.
Lemma kepts_took n h a b : len (filter is_kept (D.took n h a b)) = 0. Proof. unfold D.took. destruct (a <? b)%Z; reflexivity. Qed.

(** One step toward a client, for the count and for what the object says. *)
Inductive deed (n n' : D.st) : Prop :=
| DeSame : D.s_cur n' = None -> D.s_cur n = None -> kepts n' = kepts n -> deed n n'
| DeNew o : D.s_cur n = None -> D.s_cur n' = Some o -> D.o_hand o = false -> D.o_keep o = false -> D.s_shut n' = false -> kepts n' = kepts n -> deed n n'
| DeOn o o' : D.s_cur n = Some o -> D.s_cur n' = Some o' -> (D.o_hand o = true -> D.o_hand o' = true) -> (D.o_keep o = D.o_keep o' \/ D.o_keep o' = false \/ (D.o_hand o = false /\ D.o_hand o' = true)) -> kepts n' = kepts n -> deed n n'
| DeKept o : D.s_cur n = Some o -> D.o_sent o = true -> D.o_keep o = true -> D.s_cur n' = None -> D.s_shut n' = false -> kepts n' = S (kepts n) -> deed n n'.
Ltac kcount := unfold kepts; cbn [D.s_octs]; rewrite ?kepts_app, ?kepts_came, ?kepts_took; cbn; lia.
Lemma deed_side cd n n' : D.side cd n n' -> deed n n'.
Proof.
  intros S. destruct S; subst; try (eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount]; fail); try (eapply DeKept; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|kcount]; fail).
  - eapply DeNew; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|kcount].
  - destruct cur as [o|]; [eapply DeOn; [reflexivity|reflexivity|auto|auto|kcount]|apply DeSame; [reflexivity|reflexivity|kcount]].
Qed.
Lemma deed_client cd n n' : NB.client cd n n' -> deed n n'.
Proof.
  intros [S|S|Sa|S|a b (o & E & _) Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->].
  - exact (deed_side _ _ _ S).
  - destruct S; subst; try (eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount]; fail). eapply DeKept; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|kcount].
  - destruct Sa as [(o & o' & E & E' & Sc) _ _ _ _ _ Oc]. destruct Sc as (_ & Hh & _ & _ & _ & _ & Kp). eapply DeOn; [exact E|exact E'|congruence|destruct (D.o_keep o) eqn:K; [destruct (D.o_keep o'); auto|right; left; exact (Kp eq_refl)]|unfold kepts; now rewrite Oc].
  - destruct S; subst; (eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount]).
  - eapply DeOn; [exact E|exact E|auto|auto|kcount].
  - eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount].
Qed.

(** Between two requests. *)
Definition Rested (n : D.st) : Prop := D.s_cur n = None -> D.s_ctl n = D.c0 /\ (0 < kepts n -> D.s_next n <> None).
Lemma rested_side cd n n' : D.side cd n n' -> Rested n -> Rested n'.
Proof.
  intros S R. destruct S; subst; intros Q; cbn [D.s_cur D.s_next D.s_ctl] in *; try discriminate Q; try (split; [reflexivity|discriminate]).
  destruct (R Q) as (A & B). split; [exact A|]. cbn [D.s_next] in B. intros L. apply B. revert L. unfold kepts. cbn [D.s_octs]. rewrite kepts_app. cbn. lia.
Qed.
Lemma rested_client cd n n' : NB.client cd n n' -> Rested n -> Rested n'.
Proof.
  intros [S|S|[(o & o' & _ & E & _) _ _ _ _ _ _]|S|a b (o & E & _) Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->] R Q.
  - exact (rested_side _ _ _ S R Q).
  - destruct S; subst; cbn [D.s_cur D.s_next D.s_ctl] in *; try discriminate Q. split; [reflexivity|discriminate].
  - congruence.
  - destruct S; discriminate Q.
  - cbn in Q. congruence.
  - discriminate Q.
Qed.

(** ** What is read only to be thrown away *)
(** Behind the response: [Some true], the lingering close; [Some false], the
    rest of a body, or what follows a request that was refused. *)
Definition throws (n : D.st) : option bool := if D.s_shut n then None else if D.k_ling (D.s_ctl n) then Some true else if D.k_resp (D.s_ctl n) then None
  else if D.k_disc (D.s_ctl n) || match D.s_cur n with Some o => negb (D.o_hand o) && D.o_sent o | None => false end then Some false else None.
Definition drains (k : tkind) : bool := match k with KDrain | KLinger => true | _ => false end.
Lemma drains_throw n k : side_read n = Some k -> drains k = true -> throws n = Some (tkind_eqb k KLinger).
Proof.
  unfold side_read, throws. destruct (D.s_shut n); [discriminate|]. destruct (D.k_ling (D.s_ctl n)); [intros [= <-]; reflexivity|]. destruct (D.k_read (D.s_ctl n)); [intros [= <-]; discriminate|].
  destruct (D.k_disc (D.s_ctl n)), (D.k_resp (D.s_ctl n)); cbn [andb negb orb]; try (intros [= <-]; reflexivity); destruct (D.s_cur n) as [o|]; try (destruct (D.o_hand o || D.o_sent o)); try discriminate; try (destruct (D.s_next n)); intros [= <-]; discriminate.
Qed.

(** *** The time for it *)
(** [ph]: where within a second the clock of the worker stands when the
    system's second begins. *)
Definition sec (ph x : nat) : nat := (x + ph) / 1000.
Section CAPS.
Context {Tm : times}.
Variables (ca : caps) (ph : nat).
Definition rest (clk x : nat) : nat := Nat.min (hi KLinger) ((x - sec ph clk) * 1000).
(** r->lingering_time, after a step that led from [n] to [n'], at [clk]. *)
Definition last_after (clk : nat) (n n' : D.st) (x : option nat) : option nat := match throws n' with
  | None => None
  | Some b => let new := Some (sec ph clk + c_drain ca) in match throws n with Some b' => if Bool.eqb b b' then x else new | None => new end end.
(** What ngx_http_update_location_config finds when the head is there. *)
Definition ok_after (young : bool) (n n' : D.st) (ok : bool) : bool := match D.s_cur n, D.s_cur n' with
  | Some o, Some o' => if D.o_hand o' then (if D.o_hand o then ok else young) else false | _, _ => false end.
End CAPS.
Lemma sec_le ph a b : a <= b -> sec ph a <= sec ph b. Proof. intros L. apply Nat.Div0.div_le_mono. lia. Qed.
Lemma sec_up ph a : a + ph < 1000 * (sec ph a + 1). Proof. unfold sec. pose proof (Nat.div_mod_eq (a + ph) 1000). pose proof (Nat.mod_upper_bound (a + ph) 1000 ltac:(lia)). lia. Qed.
Lemma sec_down ph a : 1000 * sec ph a <= a + ph. Proof. unfold sec. apply Nat.Div0.mul_div_le. Qed.
