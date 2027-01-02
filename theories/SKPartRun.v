(** * SK-Q7-E3-C (file SKPartRun): a cache that keeps parts (T130)

    [SKCacheRun] with parts.  What is stored is a [group]: one response, or
    several that were put together (RFC 9111 §3.3, §3.4).  A whole response is
    a group of one, so this has the whole ones too.

    - [New_bit]: what goes in: a whole response, a 206, or a 200 or 206 that
      broke off (HF's [HFCachePolicyStore.store]);
    - [Joins], [joined]: a new one is put to some that are there: one
      resource, one strong entity tag, GET, 200 or 206.
      [Head_of]: the fields that go with the union.  The new one may make
      valid again what was invalid, on the terms of a 304 ([strict],
      [raises]); that it may at all is a reading of §4.4, as the request for
      it has the strong tag for its condition;
    - [pstep]: taken, with what an unsafe request makes invalid (§4.4); a 304
      and what it updates (§4.3.4); dropped;
    - [PGrant]: the leave to answer one request, at one moment, as
      [SKCacheGrant.Grant], with one more ground: the part that was asked for
      it has just come ([On_fill]);
    - [Whole_of]: no gap, and the length was told.

    What follows:
    - [inv_run]: what a group rests on, whatever the origin does;
    - [grant_answers]: with an origin that says the truth, each octet of a
      group is where it belongs in one content, a whole answer is this
      content, and the resource had it each time that a part was made or a
      304 confirmed it: the last time too, though most of the octets may be
      older;
    - [fill_while_waiting]: so for the content, and for no more than that, a part
      with the same strong tag does what a 304 does: the old octets too are
      of a time at which the request was waiting;
    - [pgrant_clean], [pread_after_write]: after a write.

    [Saw x ex ended]: what the client has of the exchange [x]; [ended] is
    [false] if it broke off.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Range Cache CacheMore Origin Client206 HFContext HFOrigin HFStatus HFCacheRange HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse SKReuse SKCacheRun SKCacheGrant SKPart.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Run.
Context {X : Type}.
Variable Saw : X -> exch -> bool -> Prop.
Variable Window : X -> nat -> Prop.
Variable rl : rules.
Variable sure : list field -> bool.
Variable reg : registry.
Variable strict : bool.
Variable cap : capability.

(** ** What is stored *)
Record bit := Bit { b_from : X; b_ex : exch; b_end : bool; b_ps : list piece }.
Record group := Group { g_slot : slot; g_root : bit; g_more : list bit; g_checks : list (X * exch); g_mark : nat }.
Definition g_st (G : group) : stored := value (g_slot G).
Definition g_id (G : group) : ident := identity (g_slot G).
Definition g_off (G : group) : bool := invalid (g_slot G).
Definition bits (G : group) : list bit := g_root G :: g_more G.
Definition pool_of (G : group) : list piece := flat_map b_ps (bits G).
(** All that it rests on. *)
Definition exchanges (G : group) : list (X * exch) := map (fun z => (b_from z, b_ex z)) (bits G) ++ g_checks G.
Definition b_ans (z : bit) : resp := x_ans (b_ex z).
Definition b_tag (z : bit) : option etag := resp_etag (rfields (b_ans z)).
Definition Gets (z : bit) : Prop := req_method (x_ask (b_ex z)) = s_GET /\ Content (b_ans z).

Definition New_bit (x : X) (ex : exch) (ended : bool) (z : bit) : Prop := exists impl policy ignore reason fs part, store impl standard rl (record_of ex) policy ignore reason cap (x_ask ex) (x_ans ex) ended (Some (fs, part)) /\
  match part with None => z = Bit x ex ended [mkPiece 0 (rbody (x_ans ex))] | Some e => z = Bit x ex ended (pieces e) /\ (ended = false -> status (x_ans ex) = 206 -> values s_content_range (x_ans ex) <> []) end.
Definition marked_g (t : nat) (G : group) : group := Group (mark (g_slot G)) (g_root G) (g_more G) (g_checks G) t.
Definition raises (ex : exch) (m : nat) : bool := negb strict || (m <=? x_sent ex).

(** ** Put together *)
(** What is stored with the union (RFC 9110 §15.3.7.3, RFC 9111 §3.4): the
    fields of a new 200; or those of the one last heard of, updated with the
    new 206; or those of the last 200 among the old ones, as they are.  The
    two documents differ there, and both ways are allowed. *)
Inductive Head_of (p : field_policy) (ex : exch) (G : group) (Gs : list group) : stored -> Prop :=
| H_new : status (x_ans ex) = 200 -> Head_of p ex G Gs (mkSt (s_uri (g_st G)) s_GET (req_fields (x_ask ex)) 200 (rfields (x_ans ex)) (x_sent ex) (x_got ex))
| H_over : status (x_ans ex) = 206 -> Head_of p ex G Gs (mkSt (s_uri (g_st G)) s_GET (s_req (g_st G)) (s_status (g_st G)) (overlay p (s_resp (g_st G)) (rfields (x_ans ex))) (x_sent ex) (x_got ex))
| H_full H : status (x_ans ex) = 206 -> In H (G :: Gs) -> s_status (g_st H) = 200 -> (forall H', In H' (G :: Gs) -> s_status (g_st H') = 200 -> s_resp_time (g_st H') <= s_resp_time (g_st H)) ->
    Head_of p ex G Gs (mkSt (s_uri (g_st G)) s_GET (s_req (g_st H)) 200 (s_resp (g_st H)) (s_req_time (g_st H)) (s_resp_time (g_st H))).
Definition last_mark (l : list group) : nat := fold_right (fun G m => Nat.max (g_mark G) m) 0 l.
Definition joined (st' : stored) (z : bit) (G : group) (Gs : list group) : group := Group (Slot (g_id G) st' (existsb g_off (G :: Gs) && negb (raises (b_ex z) (last_mark (G :: Gs))))) (g_root G)
  (z :: g_more G ++ flat_map bits Gs) (g_checks G ++ flat_map g_checks Gs) (last_mark (G :: Gs)).
(** [G]: the one that was last heard of.  Its fields are updated. *)
Record Joins (p : field_policy) (z : bit) (e : etag) (G : group) (Gs : list group) : Prop := Joins_ {
  jo_tag : b_tag z = Some e /\ weak e = false;
  jo_new : Gets z /\ target_of (x_ask (b_ex z)) = Some (g_id G);
  jo_old : forall H, In H (G :: Gs) -> resp_etag (s_resp (g_st H)) = Some e /\ g_id H = g_id G /\ Forall Gets (bits H);
  jo_last : forall H, In H Gs -> s_resp_time (g_st H) <= s_resp_time (g_st G);
  jo_fields : refresh_ok p (rfields (b_ans z)) }.

(** ** The steps *)
Inductive gsweep (pick : ident -> Prop) (t : nat) : list group -> list group -> Prop :=
| GW_nil : gsweep pick t [] []
| GW_keep G l l' : ~ pick (g_id G) -> gsweep pick t l l' -> gsweep pick t (G :: l) (G :: l')
| GW_mark G l l' : pick (g_id G) -> gsweep pick t l l' -> gsweep pick t (G :: l) (marked_g t G :: l')
| GW_drop G l l' : gsweep pick t l l' -> gsweep pick t (G :: l) l'.
Definition Swept_g (t : nat) (ex : exch) (c c' : list group) : Prop := match target_of (x_ask ex) with
  | Some tg => exists others, gsweep (chosen reg (req_method (x_ask ex)) (status (x_ans ex)) tg others) t c c'
  | None => c' = c end.
Inductive Stores (x : X) (ex : exch) (ended : bool) (c : list group) : list group -> Prop :=
| St_no : Stores x ex ended c c
| St_new z tg : New_bit x ex ended z -> target_of (x_ask ex) = Some tg -> Stores x ex ended c (Group (Slot tg (record_of ex) false) z [] [] 0 :: c)
| St_join z p e st' G Gs rest : New_bit x ex ended z -> Joins p z e G Gs -> Head_of p ex G Gs st' -> incl (G :: Gs) c -> incl rest c -> Stores x ex ended c (joined st' z G Gs :: rest).
Definition renewed_g (y : X) (ey : exch) (G : group) (st' : stored) : group := Group (Slot (g_id G) st' (g_off G && negb (raises ey (g_mark G)))) (g_root G) (g_more G) ((y, ey) :: g_checks G) (g_mark G).
Inductive grenew (y : X) (ey : exch) (hits : list stored) (changes : pairs) : list group -> list group -> Prop :=
| GN_nil : grenew y ey hits changes [] []
| GN_same G l l' : ~ In (g_st G) hits -> grenew y ey hits changes l l' -> grenew y ey hits changes (G :: l) (G :: l')
| GN_new G st' l l' : In (g_st G, st') changes -> Persists rl ey st' -> grenew y ey hits changes l l' -> grenew y ey hits changes (G :: l) (renewed_g y ey G st' :: l')
| GN_drop G l l' : grenew y ey hits changes l l' -> grenew y ey hits changes (G :: l) l'.
Inductive pact := PTook (x : X) (ex : exch) (ended : bool) | PChecked (b : request) (y : X) (ey : exch) (changes : pairs) | PDropped.
Record pnote := PNote { pn_at : nat; pn_act : pact; pn_cache : list group }.
Inductive pstep (t : nat) (c : list group) : pact -> list group -> Prop :=
| P_took x ex ended c0 c' : Saw x ex ended -> x_got ex = t -> Swept_g t ex c c0 -> Stores x ex ended c0 c' -> pstep t c (PTook x ex ended) c'
| P_checked b y ey pol pool hits changes c' : Saw y ey true -> x_got ey = t -> conditions_only b (x_ask ey) ->
    validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) (map g_st c) (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
    grenew y ey hits changes c c' -> pstep t c (PChecked b y ey changes) c'
| P_dropped c' : incl c' c -> pstep t c PDropped c'.
Inductive prun : list pnote -> nat -> list group -> Prop :=
| PR_new : prun [] 0 []
| PR_step past t0 c t a c' : prun past t0 c -> t0 <= t -> pstep t c a c' -> prun (PNote t a c :: past) t c'.

Lemma gsweep_in pick t c c' G' : gsweep pick t c c' -> In G' c' -> exists G, In G c /\ ((G' = G /\ ~ pick (g_id G)) \/ (G' = marked_g t G /\ pick (g_id G))).
Proof.
  induction 1 as [|i l l' N S IH|i l l' P S IH|i l l' S IH]; intros I; [destruct I|destruct I as [<-|I]|destruct I as [<-|I]|]; try (destruct (IH I) as (j & J & H); exists j; split; [now right|exact H]); exists i; split; [now left|auto|now left|auto].
Qed.
Lemma grenew_in y ey hits changes c c' G' : grenew y ey hits changes c c' -> In G' c' -> In G' c \/ exists G st', In G c /\ G' = renewed_g y ey G st' /\ In (g_st G, st') changes.
Proof.
  induction 1 as [|i l l' N S IH|i st' l l' P Q S IH|i l l' S IH]; intros I; [destruct I|destruct I as [<-|I]|destruct I as [<-|I]|]; try (destruct (IH I) as [J|(j & s & J & H)]; [left; now right|right; exists j, s; split; [now right|exact H]]); [left; now left|right; exists i, st'; split; [now left|auto]].
Qed.

(** ** What a group rests on *)
(** [str]: every 304 that updated something had a strong tag. *)
Record Inv (str : Prop) (t : nat) (G : group) : Prop := Inv_ {
  iv_bits : forall z, In z (bits G) -> Saw (b_from z) (b_ex z) (b_end z) /\ x_got (b_ex z) <= t /\ target_of (x_ask (b_ex z)) = Some (g_id G) /\
    (Gets z -> Read (b_ans z) (b_end z) (b_ps z) /\ (b_end z = false -> status (b_ans z) = 206 -> values s_content_range (b_ans z) <> []));
  iv_uri : s_uri (g_st G) = req_target (x_ask (b_ex (g_root G)));
  iv_tag : forall e, resp_etag (s_resp (g_st G)) = Some e -> weak e = false -> forall z, In z (bits G) -> b_tag z = Some e;
  iv_one : g_more G = [] \/ (Forall Gets (bits G) /\ exists e, weak e = false /\ forall z, In z (bits G) -> b_tag z = Some e);
  iv_checks : forall y ey, In (y, ey) (g_checks G) -> Saw y ey true /\ x_got ey <= t /\ status (x_ans ey) = 304 /\ target_of (x_ask ey) = Some (g_id G) /\
    (str -> exists e, resp_etag (rfields (x_ans ey)) = Some e /\ weak e = false /\ forall z, In z (bits G) -> b_tag z = Some e) }.
Hypothesis No_dates : forall fs, sure fs = false.
Hypothesis Same_uri : forall u v, same_target rl u v -> u = v.

Lemma inv_later str t t' G : t <= t' -> Inv str t G -> Inv str t' G.
Proof.
  intros L [A B C D E]. constructor; auto.
  - intros z I. destruct (A z I) as (S & G0 & R). split; [exact S|]. split; [lia|exact R].
  - intros y ey I. destruct (E y ey I) as (S & G0 & R). split; [exact S|]. split; [lia|exact R].
Qed.
Lemma new_bit_ok x ex ended z : New_bit x ex ended z -> b_from z = x /\ b_ex z = ex /\ b_end z = ended /\ (Gets z -> Read (b_ans z) (b_end z) (b_ps z) /\ (b_end z = false -> status (b_ans z) = 206 -> values s_content_range (b_ans z) <> [])).
Proof.
  intros (im & po & ig & re & fs & [e|] & S & E).
  - destruct E as (-> & M). repeat (split; [reflexivity|]). intros _. split; [|exact M]. apply extracted_read; [|exact M]. inversion S; subst. match goal with H : retain _ _ _ _ _ _ _ |- _ => exact (proj1 (proj2 H)) end.
  - subst z. repeat (split; [reflexivity|]). inversion S as [|O N K A En N6|]; subst. intros (_ & C). split; [|discriminate]. apply R_200. destruct C as [C|C]; [exact C|]. destruct (N6 C).
Qed.
Lemma overlay_tag p old new e e' : resp_etag old = Some e -> resp_etag new = Some e -> resp_etag (overlay p old new) = Some e' -> e' = e.
Proof.
  intros O N H. unfold overlay in H. set (sel := select_fields _ new) in H. assert (S : field_values s_etag sel = [] \/ field_values s_etag sel = field_values s_etag new) by (unfold sel; rewrite selected; destruct (_ || _); auto).
  destruct (field_values s_etag sel) as [|v l] eqn:F.
  - rewrite (tag_of_same _ old (update_raw_keeps _ _ _ F)) in H. congruence.
  - destruct S as [S|S]; [discriminate S|]. rewrite (tag_of_same _ new) in H; [congruence|]. rewrite update_raw_replaces by (rewrite F; discriminate). congruence.
Qed.
Lemma joined_tag p z ex e e' G Gs st' : Joins p z e G Gs -> b_ex z = ex -> Head_of p ex G Gs st' -> resp_etag (s_resp st') = Some e' -> e' = e.
Proof.
  intros [(T & _) _ O _ _] <- [_|_|H _ I _ _] E; cbn [s_resp] in E.
  - unfold b_tag, b_ans in T. congruence.
  - exact (overlay_tag _ _ _ _ _ (proj1 (O _ (or_introl eq_refl))) T E).
  - rewrite (proj1 (O _ I)) in E. congruence.
Qed.
Lemma head_uri p ex G Gs st' : Head_of p ex G Gs st' -> s_uri st' = s_uri (g_st G). Proof. now intros []. Qed.

Lemma joined_bits st' z G Gs b : In b (bits (joined st' z G Gs)) -> b = z \/ exists H, In H (G :: Gs) /\ In b (bits H).
Proof.
  intros [<-|[<-|I]]; [right; exists G; split; now left|now left|]. right. apply in_app_or in I as [I|I]; [exists G; split; [now left|now right]|]. apply in_flat_map in I as (H & J & K). exists H. split; [now right|exact K].
Qed.
Lemma join_inv str t x ex ended z p e st' G Gs : Saw x ex ended -> x_got ex <= t -> New_bit x ex ended z -> Joins p z e G Gs -> Head_of p ex G Gs st' -> (forall H, In H (G :: Gs) -> Inv str t H) -> Inv str t (joined st' z G Gs).
Proof.
  intros S Gt N Jo Hd Iv. pose proof Jo as [(T & K) (Gz & Tg) O _ _]. destruct (new_bit_ok _ _ _ _ N) as (E1 & E2 & E3 & Rd). assert (All : forall b, In b (bits (joined st' z G Gs)) -> b_tag b = Some e).
  { intros b I. destruct (joined_bits _ _ _ _ _ I) as [->|(H & J & I')]; [exact T|]. exact (iv_tag _ _ _ (Iv _ J) _ (proj1 (O _ J)) K _ I'). }
  constructor.
  - intros b I. destruct (joined_bits _ _ _ _ _ I) as [->|(H & J & I')]; [rewrite E1, E2, E3 in *; split; [exact S|]; split; [exact Gt|]; split; [exact Tg|exact Rd]|].
    destruct (iv_bits _ _ _ (Iv _ J) _ I') as (A1 & A2 & A3 & A4). destruct (O _ J) as (_ & Q & _). rewrite Q in A3. auto.
  - exact (eq_trans (head_uri _ _ _ _ _ Hd) (iv_uri _ _ _ (Iv _ (or_introl eq_refl)))).
  - intros e' H Nw b I. rewrite (joined_tag _ _ _ _ _ _ _ _ Jo E2 Hd H). exact (All _ I).
  - right. split; [|exists e; auto]. apply Forall_forall. intros b I. destruct (joined_bits _ _ _ _ _ I) as [->|(H & J & I')]; [exact Gz|]. exact (proj1 (Forall_forall _ _) (proj2 (proj2 (O _ J))) _ I').
  - intros y ey I. assert (J : exists H, In H (G :: Gs) /\ In (y, ey) (g_checks H)) by (cbn [joined g_checks] in I; apply in_app_or in I as [I|I]; [exists G; split; [now left|exact I]|apply in_flat_map in I as (H & J & K0); exists H; split; [now right|exact K0]]).
    destruct J as (H & J & I'). destruct (iv_checks _ _ _ (Iv _ J) _ _ I') as (A1 & A2 & A3 & A4 & A5). destruct (O _ J) as (Te & Q & _). rewrite Q in A4. repeat (split; [assumption|]). intros St. destruct (A5 St) as (e0 & B1 & B2 & B3). exists e0. split; [exact B1|]. split; [exact B2|]. intros b Ib. rewrite (All _ Ib).
    rewrite <- (B3 (g_root H) (or_introl eq_refl)). symmetry. exact (iv_tag _ _ _ (Iv _ J) _ Te K _ (or_introl eq_refl)).
Qed.
Lemma renew_inv (str : Prop) t b y ey db pol pool hits changes G st' : Saw y ey true -> x_got ey <= t -> validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes -> conditions_only b (x_ask ey) ->
  (str -> exists e, resp_etag (rfields (x_ans ey)) = Some e /\ weak e = false) -> In (g_st G, st') changes -> Inv str t G -> Inv str t (renewed_g y ey G st').
Proof.
  intros S Gt V _ St J [A B C D E]. destruct (changed _ _ _ _ _ _ _ _ _ _ V J) as (Q & Ih). constructor.
  - exact A.
  - cbn. replace (s_uri st') with (s_uri (g_st G)) by (rewrite Q; reflexivity). exact B.
  - intros e T K z I. exact (C e (kept_strong _ _ No_dates _ _ _ _ _ _ _ _ _ V J T K) K z I).
  - exact D.
  - intros z ez [I|I]; [injection I as <- <-|exact (E _ _ I)]. split; [exact S|]. split; [exact Gt|]. split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)|]. destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V Ih) as (_ & (Ut & _)). apply Same_uri in Ut.
    split; [|intros Hs; destruct (St Hs) as (e & T & K); exists e; split; [exact T|]; split; [exact K|]; exact (C e (hit_tag _ _ No_dates _ _ _ _ _ _ _ _ _ V J T K) K)].
    unfold target_of. rewrite Ut, B. exact (proj1 (proj2 (proj2 (A _ (or_introl eq_refl))))).
Qed.
Definition Strong_checks (past : list pnote) : Prop := forall t b y ey changes c, In (PNote t (PChecked b y ey changes) c) past -> changes <> [] -> exists e, resp_etag (rfields (x_ans ey)) = Some e /\ weak e = false.
Lemma mark_inv str t t' G : Inv str t G -> Inv str t (marked_g t' G).
Proof. intros [A B C D E]. constructor; assumption. Qed.
Lemma step_inv (str : Prop) t c a c' : pstep t c a c' -> (forall b y ey changes, a = PChecked b y ey changes -> changes <> [] -> str -> exists e, resp_etag (rfields (x_ans ey)) = Some e /\ weak e = false) ->
  (forall G, In G c -> Inv str t G) -> forall G, In G c' -> Inv str t G.
Proof.
  intros S Str Iv G I. destruct S as [x ex ended c0 c' S Gt Sw St|b y ey pol pool hits changes c' S Gt Co V Rn|c' Ic]; [| |exact (Iv _ (Ic _ I))].
  - assert (Iv0 : forall H, In H c0 -> Inv str t H).
    { intros H J. unfold Swept_g in Sw. destruct (target_of _); [destruct Sw as (os & Sw)|subst c0; exact (Iv _ J)]. destruct (gsweep_in _ _ _ _ _ Sw J) as (H' & J' & [[-> _]|[-> _]]); [exact (Iv _ J')|exact (mark_inv _ _ _ _ (Iv _ J'))]. }
    destruct St as [|z tg N T|z p e st' G0 Gs rest N Jo Hd Ig Ir]; [exact (Iv0 _ I)| |].
    + destruct I as [<-|I]; [|exact (Iv0 _ I)]. destruct (new_bit_ok _ _ _ _ N) as (E1 & E2 & E3 & Rd). constructor; cbn.
      * intros z' [<-|[]]. rewrite E1, E2, E3 in *. split; [exact S|]. split; [lia|]. split; [exact T|exact Rd].
      * now rewrite E2.
      * intros e H _ z' [<-|[]]. unfold b_tag, b_ans. now rewrite E2.
      * now left.
      * intros y ey [].
    + destruct I as [<-|I]; [|exact (Iv0 _ (Ir _ I))]. apply (join_inv _ _ x ex ended z p e); auto. lia.
  - destruct (grenew_in _ _ _ _ _ _ _ Rn I) as [J|(H & st' & J & -> & K)]; [exact (Iv _ J)|]. apply (renew_inv _ _ b _ _ _ _ _ _ _ _ _ S (Nat.eq_le_incl _ _ Gt) V Co); [|exact K|exact (Iv _ J)]. apply (Str _ _ _ _ eq_refl). intros Z. rewrite Z in K. destruct K.
Qed.
Theorem inv_run past t c : prun past t c -> forall G, In G c -> Inv (Strong_checks past) t G.
Proof.
  induction 1 as [|past t0 c t a c' R IH L S]; [intros G []|]. apply (step_inv _ _ _ _ _ S).
  - intros b y ey ch -> N St. exact (St _ _ _ _ _ _ (or_introl eq_refl) N).
  - intros G I. destruct (inv_later _ _ _ _ L (IH _ I)) as [A B C D E]. constructor; auto. intros y ey J. destruct (E y ey J) as (E1 & E2 & E3 & E4 & E5). repeat (split; [assumption|]). intros St. apply E5. intros ? ? ? ? ? ? K. exact (St _ _ _ _ _ _ (or_intror K)).
Qed.
Lemma prun_time past t c : prun past t c -> forall n, In n past -> pn_at n <= t.
Proof. induction 1 as [|past t0 c t a c' R IH L S]; intros n I; [destruct I|]. destruct I as [<-|I]; [cbn; lia|]. specialize (IH _ I). lia. Qed.

(** ** The leave to answer *)
(** The request for a part that is made for [b]. *)
Definition For_part (b q : request) : Prop := req_method q = req_method b /\ req_target q = req_target b /\ forall n, n <> s_range -> ~ In n cond_names -> field_values n (req_fields q) = field_values n (req_fields b).
Definition KeyG (b : request) (G : group) : Prop := key_matches standard rl (req_target b) (req_method b) (req_fields b) (g_st G).
Definition DirectG (b : request) (G : group) (obs : observation) (out : list field) : Prop := check standard (g_st G) Validation (all_no_cache (config rl) (s_resp (g_st G)) out) /\
  exists v life, direct standard (evidence obs) (freshness_policy obs) (config rl) (req_fields b) (g_st G) (at_time obs) (age_model obs) (wishes obs) v life out.
Inductive basis := On_check | On_fill | On_window | On_self.
Definition PChecked_now (past : list pnote) (t : nat) (b : request) (G' : group) : Prop := exists y ey changes c0 rest G st', past = PNote t (PChecked b y ey changes) c0 :: rest /\ In G c0 /\ In (g_st G, st') changes /\ KeyG b G /\ G' = renewed_g y ey G st'.
Definition Filled_now (past : list pnote) (t : nat) (b : request) (G : group) : Prop := exists x ex ended ps more c0 rest, past = PNote t (PTook x ex ended) c0 :: rest /\ g_more G = Bit x ex ended ps :: more /\ For_part b (x_ask ex).
Definition PSuits (past : list pnote) (t : nat) (c : list group) (b : request) (obs : observation) (G : group) (out : list field) (g : basis) : Prop := KeyG b G /\ g_off G = false /\ match g with
  | On_check => PChecked_now past t b G /\ out = s_resp (g_st G)
  | On_fill => In G c /\ Filled_now past t b G /\ out = s_resp (g_st G)
  | On_window => In G c /\ Window (b_from (g_root G)) t /\ g_more G = [] /\ g_checks G = [] /\ out = s_resp (g_st G)
  | On_self => In G c /\ at_time obs = N.of_nat t /\ DirectG b G obs out end.
Definition PGrant (past : list pnote) (t : nat) (c : list group) (w : want) (obs : observation) (G : group) (out : list field) (g : basis) : Prop :=
  w_at w <= t /\ PSuits past t c (w_ask w) obs G out g /\ forall G' out' g', PSuits past t c (w_ask w) obs G' out' g' -> date_value (config rl) (g_st G') <= date_value (config rl) (g_st G).

Lemma grant_inv past t0 t c w obs G out g : prun past t0 c -> t0 <= t -> PGrant past t c w obs G out g -> Inv (Strong_checks past) t G.
Proof.
  intros R L (_ & (_ & _ & H) & _). assert (K : In G c -> Inv (Strong_checks past) t G) by (intros I; exact (inv_later _ _ _ _ L (inv_run _ _ _ R _ I))). destruct g; try exact (K (proj1 H)).
  destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & I & J & _ & ->) & _). rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S as [|? ? ? pol pool hits ? ? Sy Gt Co V _|]; subst.
  apply (renew_inv _ _ (w_ask w) _ _ _ _ _ _ _ _ _ Sy (Nat.le_refl _) V Co); [|exact J|].
  - intros St. apply (St _ _ _ _ _ _ (or_introl eq_refl)). intros Z. rewrite Z in J. destruct J.
  - destruct (inv_later _ _ _ _ L1 (inv_run _ _ _ R1 _ I)) as [A B C D F]. constructor; auto. intros u eu Iu. destruct (F u eu Iu) as (F1 & F2 & F3 & F4 & F5). repeat (split; [assumption|]). intros St. apply F5. intros ? ? ? ? ? ? Q. exact (St _ _ _ _ _ _ (or_intror Q)).
Qed.

(** ** After a write *)
Definition Clean_g (t0 : nat) (G : group) : Prop := (g_off G = true /\ t0 <= g_mark G) \/ t0 <= x_got (b_ex (g_root G)) \/ exists z ez, In (z, ez) (exchanges G) /\ t0 <= x_sent ez.
Lemma renew_clean y ey G st' t0 : strict = true -> Clean_g t0 G -> Clean_g t0 (renewed_g y ey G st').
Proof.
  intros Sr [[O M]|[H|(z & ez & I & H)]]; [|right; now left|right; right; exists z, ez; split; [|exact H]; apply in_app_or in I as [I|I]; apply in_or_app; [now left|right; now right]].
  destruct (raises ey (g_mark G)) eqn:Q; [right; right; exists y, ey; split; [apply in_or_app; right; now left|]; unfold raises in Q; rewrite Sr in Q; cbn in Q; apply Nat.leb_le in Q; lia|left]. split; [|exact M]. change (g_off G && negb (raises ey (g_mark G)) = true). now rewrite Q, O.
Qed.
Lemma join_clean st' z G Gs t0 : strict = true -> Clean_g t0 G -> Clean_g t0 (joined st' z G Gs).
Proof.
  intros Sr [[O M]|[H|(y & ey & I & H)]]; [|right; now left|].
  - destruct (raises (b_ex z) (last_mark (G :: Gs))) eqn:Q.
    + right. right. exists (b_from z), (b_ex z). split; [right; now left|]. unfold raises in Q. rewrite Sr in Q. cbn in Q. apply Nat.leb_le in Q. lia.
    + left. unfold g_off. cbn [joined g_slot invalid g_mark]. rewrite Q. cbn [existsb]. rewrite O. cbn. split; [reflexivity|lia].
  - right. right. exists y, ey. split; [|exact H]. unfold exchanges in *. apply in_app_or in I as [I|I]; apply in_or_app.
    + left. apply in_map_iff in I as (b & E & I). apply in_map_iff. exists b. split; [exact E|]. destruct I as [<-|I]; [now left|right; right; apply in_or_app; now left].
    + right. apply in_or_app. now left.
Qed.
Theorem clean_run l : forall past t c t0 x ex ended c0 p tg, strict = true -> prun past t c -> past = l ++ PNote t0 (PTook x ex ended) c0 :: p -> Unsafe_done reg ex tg -> forall G, In G c -> g_id G = tg -> Clean_g t0 G.
Proof.
  induction l as [|n l IH]; intros past t c t0 x ex ended c0 p tg Sr R E (Tg & Us & Ok) G I Ti; (destruct R as [|past t1 c t a c' R L S]; [discriminate E|]); [injection E as -> -> -> ->|injection E as <- Ep].
  - inversion S as [? ? ? c1 ? _ Gt Sw St| |]; subst. unfold Swept_g in Sw. rewrite Tg in Sw. destruct Sw as (os & Sw).
    assert (K : forall H, In H c1 -> g_id H = g_id G -> Clean_g (x_got ex) H).
    { intros H J Q. destruct (gsweep_in _ _ _ _ _ Sw J) as (H' & _ & [[-> N]|[-> _]]); [|left; split; [reflexivity|cbn; lia]]. destruct N. rewrite Q. apply always_target, non_error. auto. }
    destruct St as [|z tg N T|z q e st' G0 Gs rest N Jo Hd Ig Ir]; [exact (K _ I eq_refl)|destruct I as [<-|I]; [|exact (K _ I eq_refl)]|destruct I as [<-|I]; [|exact (K _ (Ir _ I) eq_refl)]].
    + right. left. cbn. destruct (new_bit_ok _ _ _ _ N) as (_ & -> & _). lia.
    + apply join_clean; [exact Sr|]. apply K; [apply Ig; now left|reflexivity].
  - specialize (IH _ _ _ _ _ _ _ _ _ _ Sr R Ep (conj Tg (conj Us Ok))). assert (Lt : t0 <= t1) by (apply (prun_time _ _ _ R (PNote t0 (PTook x ex ended) c0)); rewrite Ep; apply in_elt).
    inversion S as [x1 ex1 en1 c1 ? _ Gt Sw St|b y ey pol pool hits changes ? _ _ _ _ Rn|? Ic]; subst; [| |exact (IH _ (Ic _ I) eq_refl)].
    + assert (K : forall H, In H c1 -> g_id H = g_id G -> Clean_g t0 H).
      { intros H J Q. unfold Swept_g in Sw. destruct (target_of (x_ask ex1)); [destruct Sw as (os & Sw)|subst c1; exact (IH _ J Q)]. destruct (gsweep_in _ _ _ _ _ Sw J) as (H' & J' & [[-> _]|[-> _]]); [exact (IH _ J' Q)|left; split; [reflexivity|cbn; lia]]. }
      destruct St as [|z tg N T|z q e st' G0 Gs rest N Jo Hd Ig Ir]; [exact (K _ I eq_refl)|destruct I as [<-|I]; [|exact (K _ I eq_refl)]|destruct I as [<-|I]; [|exact (K _ (Ir _ I) eq_refl)]].
      * right. left. cbn. destruct (new_bit_ok _ _ _ _ N) as (_ & -> & _). lia.
      * apply join_clean; [exact Sr|]. apply K; [apply Ig; now left|reflexivity].
    + destruct (grenew_in _ _ _ _ _ _ _ Rn I) as [J|(H & st' & J & -> & _)]; [exact (IH _ J eq_refl)|]. apply renew_clean; [exact Sr|]. exact (IH _ J eq_refl).
Qed.
Theorem pgrant_clean past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> prun past t0 c -> PGrant past t c w obs G out g -> In (PNote tw (PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  tw <= x_got (b_ex (g_root G)) \/ exists z ez, In (z, ez) (exchanges G) /\ tw <= x_sent ez.
Proof.
  intros Sr R (_ & (_ & O & H) & _) I U Ti. assert (C : Clean_g tw G); [|destruct C as [[O' _]|C]; [congruence|exact C]]. assert (K : In G c -> Clean_g tw G) by (intros J; destruct (in_split _ _ I) as (l & p & E); exact (clean_run l _ _ _ _ _ _ _ _ _ _ Sr R E U _ J Ti)). destruct g; try exact (K (proj1 H)).
  destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & J & _ & _ & ->) & _). rewrite E in R, I. destruct I as [I|I]; [discriminate I|]. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. apply renew_clean; [exact Sr|]. destruct (in_split _ _ I) as (l & p & E). exact (clean_run l _ _ _ _ _ _ _ _ _ _ Sr R1 E U _ J eq_refl).
Qed.

(** ** Content *)
Variable W : world.
Variable year : nat.
Variable Made : request -> nat -> resp -> Prop.
Variable Asked_by : X -> Prop.
Hypothesis True_ : forall q t a, Made q t a -> True_all W year t q a.
(** What the client has is all, or a beginning, of what was made for its
    request. *)
Definition Owned_part (x : X) (ex : exch) (ended : bool) : Prop := exists g a, Made (x_ask ex) g a /\ Received a (x_ans ex) ended /\ g <= x_got ex /\ (Asked_by x -> x_sent ex <= g).
Hypothesis Own : forall x ex ended, Saw x ex ended -> Owned_part x ex ended.
Hypothesis Strong_ : Strong_res W.
(** The resource had [b] when the origin made this one. *)
Definition Had (b : bytes) (z : X) (ez : exch) (g : nat) : Prop := g <= x_got ez /\ (Asked_by z -> x_sent ez <= g) /\ exists r, W g (x_ask ez) = Some r /\ sh_body r = b.
Definition Body_get (G : group) : Prop := Forall Gets (bits G).
Definition Told_of (z : bit) (n : nat) : Prop := Totals (b_ans z) n \/ (status (b_ans z) = 200 /\ b_end z = true /\ n = len (rbody (b_ans z))).
Definition Whole_of (G : group) (d : bytes) : Prop := (forall i v, has_byte (pool_of G) i v <-> has_byte [mkPiece 0 d] i v) /\ exists z, In z (bits G) /\ Told_of z (len d).
Lemma bit_true str t G z : Inv str t G -> In z (bits G) -> Gets z -> exists g r, g <= x_got (b_ex z) /\ (Asked_by (b_from z) -> x_sent (b_ex z) <= g) /\ W g (x_ask (b_ex z)) = Some r /\ Tells r (b_ans z) /\ Forall (true_piece (sh_body r)) (b_ps z) /\ forall n, Told_of z n -> n = len (sh_body r).
Proof.
  intros Iv I Gz. destruct (iv_bits _ _ _ Iv _ I) as (S & _ & _ & Rd). destruct (Rd Gz) as (R & M). destruct (Own _ _ _ S) as (g & a & Md & Rc & L & Lo). pose proof (True_ _ _ _ Md) as T. destruct (read_true _ _ _ _ _ _ _ _ T Rc R (proj1 Gz) (proj2 Gz)) as (r & E & Te & F & _).
  exists g, r. split; [exact L|]. split; [exact Lo|]. split; [exact E|]. split; [exact Te|]. split; [exact F|]. intros n Tn. destruct (told_made W year (Source (x_ask (b_ex z)) g a (b_ans z) (b_end z) (b_ps z)) n) as (r' & E' & Q); [|exact Tn|exact M|cbn in E'; rewrite E in E'; injection E' as <-; exact Q]. split; [exact T|]. split; [exact Rc|]. split; [exact R|exact Gz].
Qed.
(** T130.  One content for all: of each part, of each 304, and of the
    answer. *)
Theorem inv_content (str : Prop) t G : str -> Inv str t G -> Body_get G -> exists b, (forall z ez, In (z, ez) (exchanges G) -> x_got ez <= t /\ target_of (x_ask ez) = Some (g_id G) /\ exists g, Had b z ez g) /\
  (forall d, Whole_of G d -> d = b) /\ forall i v, has_byte (pool_of G) i v -> nth_error b i = Some v.
Proof.
  intros St Iv Bg. pose proof (proj1 (Forall_forall _ _) Bg) as Gs. assert (I0 : In (g_root G) (bits G)) by now left. destruct (bit_true _ _ _ _ Iv I0 (Gs _ I0)) as (g0 & r0 & L0 & Lo0 & E0 & T0 & F0 & N0). destruct (iv_bits _ _ _ Iv _ I0) as (_ & _ & Tg0 & _).
  assert (B : forall z, In z (bits G) -> exists g, Had (sh_body r0) (b_from z) (b_ex z) g /\ Forall (true_piece (sh_body r0)) (b_ps z) /\ forall n, Told_of z n -> n = len (sh_body r0)).
  { intros z I. destruct (iv_one _ _ _ Iv) as [M|(_ & e & K & Te)].
    - unfold bits in I. rewrite M in I. destruct I as [<-|[]]. exists g0. split; [split; [exact L0|]; split; [exact Lo0|eauto]|auto].
    - destruct (bit_true _ _ _ _ Iv I (Gs _ I)) as (g & r & L & Lo & E & T & F & N). destruct (iv_bits _ _ _ Iv _ I) as (_ & _ & Tg & _). assert (Q : sh_body r = sh_body r0) by exact (Strong_ _ _ _ _ _ _ _ _ Tg Tg0 E E0 (T _ (Te _ I)) (T0 _ (Te _ I0)) K).
      rewrite <- Q. exists g. split; [split; [exact L|]; split; [exact Lo|eauto]|auto]. }
  assert (Pl : forall i v, has_byte (pool_of G) i v -> nth_error (sh_body r0) i = Some v).
  { apply true_octet. apply Forall_forall. intros p Ip. apply in_flat_map in Ip as (z & Iz & Ip). destruct (B _ Iz) as (_ & _ & F & _). exact (proj1 (Forall_forall _ _) F _ Ip). }
  exists (sh_body r0). split; [|split; [|exact Pl]].
  - intros z ez I. apply in_app_or in I as [I|I].
    + apply in_map_iff in I as (b & E & I). injection E as <- <-. destruct (iv_bits _ _ _ Iv _ I) as (_ & Gt & Tg & _). split; [exact Gt|]. split; [exact Tg|]. destruct (B _ I) as (g & H & _). eauto.
    + destruct (iv_checks _ _ _ Iv _ _ I) as (S & Gt & Nm & Tg & H). split; [exact Gt|]. split; [exact Tg|]. destruct (H St) as (e & Te & K & Al). destruct (Own _ _ _ S) as (g & a & Md & (Rs & Rf & _) & L & Lo). destruct (proj2 (proj1 (True_ _ _ _ Md)) ltac:(congruence)) as (r & E & T & _).
      exists g. split; [exact L|]. split; [exact Lo|]. exists r. split; [exact E|]. refine (Strong_ _ _ _ _ _ _ _ _ Tg Tg0 E E0 (T _ _) (T0 _ (Al _ I0)) K). rewrite <- Rf. exact Te.
  - intros d (C & z & Iz & Tn). destruct (B _ Iz) as (_ & _ & _ & N). exact (all_there _ _ _ Pl C (N _ Tn)).
Qed.
Theorem grant_answers past t0 t c w obs G out g : prun past t0 c -> t0 <= t -> Strong_checks past -> PGrant past t c w obs G out g -> Body_get G -> exists b, (forall z ez, In (z, ez) (exchanges G) -> x_got ez <= t /\ target_of (x_ask ez) = Some (g_id G) /\ exists g, Had b z ez g) /\
  (forall d, Whole_of G d -> d = b) /\ forall i v, has_byte (pool_of G) i v -> nth_error b i = Some v.
Proof. intros R L St Gr. exact (inv_content _ _ _ St (grant_inv _ _ _ _ _ _ _ _ _ R L Gr)). Qed.
(** The octets of an answer of parts are among those of the group. *)
Corollary part_answer past t0 t c w obs G out g asked r : prun past t0 c -> t0 <= t -> Strong_checks past -> PGrant past t c w obs G out g -> Body_get G -> partial_use (pool_of G) asked r ->
  exists b ps, HFReceive.Holds206 r (placements ps) /\ ps <> [] /\ (forall i v, has_byte ps i v -> nth_error b i = Some v) /\ forall z ez, In (z, ez) (exchanges G) -> exists g, Had b z ez g.
Proof.
  intros R L St Gr B (_ & ps & N & H & Sb). destruct (grant_answers _ _ _ _ _ _ _ _ _ R L St Gr B) as (b & A & _ & P). exists b, ps. split; [exact H|]. split; [exact N|]. split; [intros i v I; exact (P _ _ (Sb _ _ I))|]. intros z ez I. exact (proj2 (proj2 (A _ _ I))).
Qed.
(** The range does not select (RFC 9110 §14.2), and conditions do not. *)
Definition Ranged_world : Prop := forall t b q, For_part b q -> W t q = W t b.
(** A part that was asked for since the request came, or a 304. *)
Theorem fill_while_waiting past t0 t c w obs G out g : Ranged_world -> prun past t0 c -> t0 <= t -> Strong_checks past -> PGrant past t c w obs G out g -> Body_get G -> g = On_fill \/ g = On_check ->
  exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ exists tm r, tm <= t /\ (w_at w <= x_sent ez -> Asked_by z -> w_at w <= tm) /\ W tm (w_ask w) = Some r /\ (forall d, Whole_of G d -> d = sh_body r) /\ forall i v, has_byte (pool_of G) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros Rw R L St Gr B Hg. destruct (grant_answers _ _ _ _ _ _ _ _ _ R L St Gr B) as (b & A & Wh & P).
  assert (Z : exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ For_part (w_ask w) (x_ask ez)).
  { destruct Gr as (_ & (_ & _ & H) & _). destruct Hg as [-> | ->].
    - destruct H as (_ & (x & ex & ended & ps & more & c0 & rest & E & M & Fp) & _). exists x, ex. rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S; subst. split; [apply in_or_app; left; unfold bits; rewrite M; right; now left|auto].
    - destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _ & _ & _ & ->) & _). exists y, ey. rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S as [|? ? ? pol pool hits ? ? Sy Gt Co V _|]; subst. split; [apply in_or_app; right; now left|]. split; [reflexivity|].
      destruct Co as (C1 & C2 & _ & _ & _ & C3). split; [exact C1|]. split; [exact C2|]. intros n _ N. exact (C3 n N). }
  destruct Z as (z & ez & I & Gt & Fp). destruct (A _ _ I) as (_ & _ & tm & Lg & Lo & r & E & Q). exists z, ez. split; [exact I|]. split; [exact Gt|]. exists tm, r. split; [lia|]. split; [intros Lw As; specialize (Lo As); lia|]. split; [now rewrite <- (Rw _ _ _ Fp)|]. rewrite Q. auto.
Qed.
(** A write was answered before the request came: then nothing of the answer
    is from before the write, though it may have been fetched before. *)
Theorem pread_after_write past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> prun past t0 c -> t0 <= t -> Strong_checks past -> PGrant past t c w obs G out g -> Body_get G -> In (PNote tw (PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))) -> (forall z ez, In (z, ez) (exchanges G) -> Asked_by z) ->
  exists z ez g r, In (z, ez) (exchanges G) /\ tw <= g <= t /\ W g (x_ask ez) = Some r /\ (forall d, Whole_of G d -> d = sh_body r) /\ forall i v, has_byte (pool_of G) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros Sr R L St Gr B I U Ti Nf As. destruct (grant_answers _ _ _ _ _ _ _ _ _ R L St Gr B) as (b & A & Wh & P).
  assert (Z : exists z ez, In (z, ez) (exchanges G) /\ tw <= x_sent ez) by (destruct (pgrant_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sr R Gr I U Ti) as [H|H]; [exists (b_from (g_root G)), (b_ex (g_root G)); split; [now left|auto]|exact H]).
  destruct Z as (z & ez & Iz & Lz). destruct (A _ _ Iz) as (Gt & _ & tm & Lg & Lo & r & E & Q). specialize (Lo (As _ _ Iz)). exists z, ez, tm, r. split; [exact Iz|]. split; [lia|]. split; [exact E|]. rewrite Q. auto.
Qed.
End Run.
