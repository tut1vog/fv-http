(** * SK-Q7-E3-A (file SKReuseSD): reuse of a stored response next to SD 2.3

    [SKReuse] says when RFC 9111 lets a stored response answer a request.
    SD 2.3 says whether what was used on a connection was made for what it
    was used for.  Neither speaks of the other; here they are put together,
    for connections of any of the three versions, any number of them.

    Two ways to put a reuse on record:
    - as a second use of the same octets.  [two_uses]: an octet used for two
      requests is a desync, in every version and whatever the sources on
      record.  [use_says]: with no desync a use says that the octet was made
      for that very request.  No source on record, true or false, lets one
      octet be used for two requests: a reuse has to be told otherwise;
    - as a reading of what was stored.  The cache takes the octets for the
      request that they answer, once ([Booked]), and the later request takes
      none.  Then the verdict is on the first transaction, and the leave to
      reuse is [SKReuse.AuthorizedReuse].

    The guarantee, [reuse_whole]: no desync on the connections, and the leave
    of RFC 9111.  Then the content was made for the request that it is stored
    under, each 304 was made for the request that it validated for, and the
    stored response fits the request it now answers.  [reuse_current]: with an
    origin that says the truth in what it makes for a request ([Honest]), and
    a strong entity tag in the 304, the content is the current one.

    HTTP/2: [Saw2], [Octs2] read an exchange off a stream, of the client's or
    promised.  [whole_path2]: what is stored was made for the request, came on
    its stream, and was taken for it.  So what [SKH2Push23Ex.gap23] shows
    (SK-Q7-O6) cannot happen to an entry that is [Booked].

    [Logged2], [reuse_whole2]: with these, a cache over any number of HTTP/2
    connections, and what has to be shown of each of them is that it conforms
    ([HConf]) and is no desync.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFServerConn HFClientConn QARead QABound TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRUnits2 TRFreeRun FSJoin FS23H2 FS23Nine FS23Trust SKH2Push SKH2PushServe SKH2Push23 SKReuse.
From FvHttp Require Import HFConn HFXInst HFXOctets TRTalk SKH2PushDuty FSPush23 FS23H2Old.
From FvHttp Require HFH2State HFCacheValidate Cache Conditional HFCachePolicyUse HFContext HFCacheValidateUpdate HFCachePolicyStore CacheMore HFH2Frames HFH2Fields HFH2Message HFXH2Unit HFXH2Wire FSH2Local FSH2Msg FSH3Push.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** One connection *)
Definition Made_for {L X} (a : side L X) (n : nat) (x : X) (p : nat) : Prop := exists l, s_for a x p l /\ s_deeds a (Asked l n).
Lemma stray_desync {L X} (a : side L X) : Fair a -> Stray_on a -> Desync_on a.
Proof. intros F S. apply (proj2 (spots_desync _ _ _ _ (f_plain _ F) _ _)). now right. Qed.
Lemma loose_desync {L X} (a : side L X) : Fair a -> Loose_on a -> Desync_on a.
Proof. intros F S. apply (proj2 (side_desync _ F)). now right. Qed.
Theorem rightly {L X} (a : side L X) x p n : Fair a -> ~ Desync_on a -> s_takes a x p n -> Made_for a n x p.
Proof.
  intros F N T. assert (Nl : ~ Loose_on a) by (intros Y; exact (N (loose_desync _ F Y))). destruct (f_cause _ F Nl _ _ _ T) as [(l & H)|H].
  - destruct (f_req _ F _ _ _ H) as (j & A & _). exists l. split; [exact H|]. destruct (Nat.eq_dec j n) as [<-|D]; [exact A|]. destruct N. apply (stray_desync _ F). exists x, p, n. split; [exact T|]. right. now exists l, j.
  - destruct N. apply (stray_desync _ F). exists x, p, n. auto.
Qed.
Theorem twice {L X} (a : side L X) x p n n' : Fair a -> s_takes a x p n -> s_takes a x p n' -> n <> n' -> ~ ~ Desync_on a.
Proof.
  intros F T T' D N. assert (Nl : ~ Loose_on a) by (intros Y; exact (N (loose_desync _ F Y))). destruct (f_once _ F Nl _ _ _ _ T T') as [E|[E|E]]; [exact (D E)| |exact (N (stray_desync _ F E))].
  apply N. apply (proj2 (spots_desync _ _ _ _ (f_plain _ F) _ _)). left. apply desync_u_is. now left.
Qed.

Section Links.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation E := (engine23_of r cc sc).
Local Abbreviation sd := (side23_of r cc sc).
Lemma fair23 v t : g_run (E v) t -> g_good (E v) t -> Fair (sd v t).
Proof. intros R G. exact (g_fair _ (lawful23s_of r cc sc So v) t R G). Qed.
Theorem use_says v t x p n : g_run (E v) t -> g_good (E v) t -> ~ Viol23_of r cc sc v t -> s_takes (sd v t) x p n -> Made_for (sd v t) n x p.
Proof. intros R G N. exact (rightly _ _ _ _ (fair23 _ _ R G) N). Qed.
(** Of every execution: whatever the sources are said to be. *)
Theorem two_uses v t x p n n' : g_run (E v) t -> g_good (E v) t -> s_takes (sd v t) x p n -> s_takes (sd v t) x p n' -> n <> n' -> ~ Trusted_of r cc sc v t.
Proof. intros R G T T' D ((N & _) & _). exact (twice _ _ _ _ _ (fair23 _ _ R G) T T' D N). Qed.

(** ** Any number of connections, and one cache *)
(** Each as it is when the later request is answered.  An exchange has the
    name of its connection and the number of its request there. *)
Context {C : Type}.
Variable V : C -> version.
Variable T : forall c, list (g_ev (E (V c))).
Local Abbreviation X := (C * nat)%type.
Variable Saw : X -> exch -> Prop.
(** The octets that the client read as the answer. *)
Variable Octs : forall x : X, g_X (E (V (fst x))) -> nat -> Prop.
Definition Booked (x : X) : Prop := forall s p, Octs x s p -> s_takes (sd (V (fst x)) (T (fst x))) s p (snd x).
Definition Sourced (x : X) : Prop := forall s p, Octs x s p -> Made_for (sd (V (fst x)) (T (fst x))) (snd x) s p.
Hypothesis Runs : forall c, g_run (E (V c)) (T c) /\ g_good (E (V c)) (T c).
Hypothesis Safe : forall c, Trusted_of r cc sc (V c) (T c).
Theorem booked_sourced x : Booked x -> Sourced x.
Proof. intros B s p O. destruct (Runs (fst x)) as [R G]. exact (use_says _ _ _ _ _ R G (proj1 (proj1 (Safe (fst x)))) (B _ _ O)). Qed.

Variable Window : X -> Prop.
Variable rl : HFCacheValidate.rules.
Variable sure : list field -> bool.
Local Abbreviation Kept := (Kept Saw rl sure).
Local Abbreviation Authorized := (AuthorizedReuse Saw Window rl sure).
Local Abbreviation Confirms := (Confirms Saw rl sure).
Hypothesis Books : forall x ex, Saw x ex -> Booked x.
Theorem reuse_whole db b e obs out : Authorized db b e obs out ->
  Sourced (e_from e) /\ (exists ex, Saw (e_from e) ex /\ e_body e = HFContext.rbody (x_ans ex) /\ Cache.s_uri (e_st e) = req_target (x_ask ex)) /\
  (forall y, In y (e_checks e) -> Sourced y /\ exists ey, Saw y ey /\ HFContext.status (x_ans ey) = 304) /\
  HFCacheValidate.initial rl (req_target b) (req_method b) (req_fields b) (e_st e) /\
  ((exists y ey st', Confirms b (e_st e) y ey st' /\ Sourced y /\ out = Cache.s_resp st') \/ (Window (e_from e) /\ e_checks e = [] /\ out = Cache.s_resp (e_st e)) \/
   (e_off e = false /\ exists v life, HFCachePolicyUse.direct HFCachePolicyStore.standard (HFCachePolicyUse.evidence obs) (HFCachePolicyUse.freshness_policy obs) (HFCacheValidate.config rl) (req_fields b) (e_st e) (HFCachePolicyUse.at_time obs) (HFCachePolicyUse.age_model obs) (HFCachePolicyUse.wishes obs) v life out)).
Proof.
  intros (K & I & P & _). rewrite Forall_forall in K. specialize (K _ I). destruct (kept_from _ _ _ _ K) as (ex & S & B & U & _).
  split; [exact (booked_sourced _ (Books _ _ S))|]. split; [eauto|]. split; [|split; [exact (permit_key _ _ _ _ _ _ _ _ P)|]].
  - intros y Iy. destruct (kept_checks _ _ _ _ K _ Iy) as (ey & Sy & St & _). split; [exact (booked_sourced _ (Books _ _ Sy))|eauto].
  - destruct (permit_why _ _ _ _ _ _ _ _ P) as [(y & ey & st' & Cf & O)|[W|W]]; [left|right; left; exact W|right; right; exact W]. exists y, ey, st'. split; [exact Cf|]. split; [exact (booked_sourced _ (Books _ _ (proj1 Cf)))|exact O].
Qed.

(** What the origin says is the truth about a request where it made it for
    that request.  Nothing is asked of a response that was not made for the
    request it is read for: this is enough for [reuse_current], and it does
    not say that the origin was truthful when it made such a response. *)
Variable Tagged : bytes -> Conditional.etag -> bytes -> Prop.
Variable Current : request -> bytes -> Prop.
Definition Honest : Prop := forall x ex, Saw x ex -> Sourced x -> Truthful Tagged Current ex.
Theorem reuse_current db b e obs out y ey st' t : Honest -> Strong_tags Tagged -> (forall fs, sure fs = false) -> (forall u v, HFCacheValidate.same_target rl u v -> u = v) ->
  Authorized db b e obs out -> Confirms b (e_st e) y ey st' -> Cache.s_status (e_st e) = 200 -> CacheMore.resp_etag (HFContext.rfields (x_ans ey)) = Some t -> Conditional.weak t = false ->
  Current (x_ask ey) (e_body e).
Proof.
  intros H St Nd Su (K & I & _) Cf S Tg W. rewrite Forall_forall in K. specialize (K _ I).
  apply (still_current Saw rl sure Tagged Current Nd b e y ey st' t Su St K S Cf Tg W).
  - intros ex Sx. exact (H _ _ Sx (booked_sourced _ (Books _ _ Sx))).
  - exact (H _ _ (proj1 Cf) (booked_sourced _ (Books _ _ (proj1 Cf)))).
Qed.
End Links.

(** ** An exchange on a stream of HTTP/2 *)
Definition regular (fs : list field) : list field := filter (fun f => match fst f with c :: _ => negb (byte_eqb c COLON) | [] => true end) fs.
Definition one (n : bytes) (fs : list field) : bytes := match field_values n fs with [v] => v | _ => [] end.
Definition ask_of (m : bytes) (fs : list field) (d : bytes) : request :=
  mkRequest m (one (HFUri.B ":scheme") fs ++ HFUri.B "://" ++ one (HFUri.B ":authority") fs ++ one (HFUri.B ":path") fs) (2, 0) (regular fs) d [].
(** What was asked: by the client on its stream, or by the promise that it
    read of a stream of the server's. *)
Definition Asked_on (c : list HFXH2Free.iev) (i : nat) (m : bytes) (fs : list field) (d : bytes) : Prop := match HFH2State.owner i with
  | HFH2Control.Client => HFH2Message.request HFH2Fields.base m fs (FSH2Msg.said_on HFH2Control.Client i c) /\ d = HFH2Message.body (FSH2Msg.said_on HFH2Control.Client i c)
  | HFH2Control.Server => d = [] /\ HFH2Fields.valid HFH2Fields.base (HFH2Fields.Request m) fs /\ exists j txt kp, In (HFXH2Free.IRead HFH2Control.Client txt (Some (j, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise i) fs))) kp) c end.
Definition Saw2 (h : list hev) (i : nat) (ex : exch) : Prop := exists m fs d st gs, Asked_on (hconn h) i m fs d /\ HFH2Message.response HFH2Fields.base m st gs (FSH2Msg.heard_on HFH2Control.Client i (hconn h)) /\
  x_ask ex = ask_of m fs d /\ x_ans ex = HFContext.mkResp st (regular gs) (HFH2Message.body (FSH2Msg.heard_on HFH2Control.Client i (hconn h))).
Definition Octs2 (h : list hev) (i p : nat) : Prop := Held (took2 (hconn h) false) false i p.
Definition Booked2 (h : list hev) (i : nat) : Prop := forall p, Octs2 h i p -> Takes2 h p (lane i).
(** Made for it, come on its stream, taken for it. *)
Theorem whole_path2 v rd pol limit h i : HConf v rd pol limit h -> ~ Desync_on (side2p h) -> Booked2 h i ->
  forall p, Octs2 h i p -> exists k h0, Says2 h p k i /\ Made2 h k (Some (lane i)) h0 /\ Takes2 h p (lane i).
Proof.
  intros Cf N B p O. pose proof (B _ O) as T. destruct (held_says _ _ _ _ _ _ _ Cf O) as (k & S). exists k. destruct Cf as ((s & R) & Cf). assert (Oc : Octet2 h p k) by (apply octet_says; now exists i).
  destruct (octet2_made _ _ _ _ R Oc) as (src & h0 & M). exists h0. split; [exact S|]. split; [|exact T]. rewrite (proj1 (quiet23 _ _ _ _ _ (conj (ex_intro _ s R) Cf))) in N.
  assert (D : src = Some (lane i) \/ src <> Some (lane i)) by (destruct src as [x|]; [destruct (FSH3Push.tx_dec x (lane i)); [left|right]; congruence|right; discriminate]). destruct D as [->|D]; [exact M|].
  destruct N. exists p, (lane i), k. split; [exact T|]. split; [exact Oc|]. intros (h1 & M1 & _). destruct (made2_one _ _ _ _ _ _ M M1) as [Q _]. exact (D Q).
Qed.
(** As the general form has it. *)
Lemma booked2_is r cc sc h i : Booked2 h i <-> forall p, Octs2 h i p -> s_takes (side23_of r cc sc Http2 h) tt p (code2 (lane i)).
Proof.
  split; intros B p O; [exists (lane i); split; [exact (B _ O)|reflexivity]|]. destruct (B _ O) as (x & T & Q). apply code2_inj in Q as ->. exact T.
Qed.

(** ** A cache over connections of HTTP/2 *)
(** It knows of an exchange when it has taken the response for the request. *)
Definition Logged2 {C : Type} (T : C -> list hev) (x : C * nat) (ex : exch) : Prop := exists i, snd x = code2 (lane i) /\ Saw2 (T (fst x)) i ex /\ Booked2 (T (fst x)) i.
Definition Octs_of {C : Type} (T : C -> list hev) (x : C * nat) (_ : unit) (p : nat) : Prop := exists i, snd x = code2 (lane i) /\ Octs2 (T (fst x)) i p.
Lemma logged_booked {C} r cc sc (T : C -> list hev) x ex : Logged2 T x ex -> Booked r cc sc (fun _ => Http2) T (Octs_of T) x.
Proof.
  intros (i & E & _ & B) [] p (j & E' & O). rewrite E in E'. apply code2_inj, lane_inj in E' as <-. rewrite E. exact (proj1 (booked2_is r cc sc _ _) B _ O).
Qed.
Theorem reuse_whole2 {C} r cc sc v rd pol limit (T : C -> list hev) Window rl sure db b e obs out : Solid r ->
  (forall c, HConf v rd pol limit (T c)) -> (forall c, ~ Desync_on (side2p (T c))) -> AuthorizedReuse (Logged2 T) Window rl sure db b e obs out ->
  Sourced r cc sc (fun _ => Http2) T (Octs_of T) (e_from e) /\ (forall y, In y (e_checks e) -> Sourced r cc sc (fun _ => Http2) T (Octs_of T) y) /\
  (exists ex, Logged2 T (e_from e) ex /\ e_body e = HFContext.rbody (x_ans ex) /\ Cache.s_uri (e_st e) = req_target (x_ask ex)) /\
  HFCacheValidate.initial rl (req_target b) (req_method b) (req_fields b) (e_st e) /\
  ((exists y ey st', Confirms (Logged2 T) rl sure b (e_st e) y ey st' /\ Sourced r cc sc (fun _ => Http2) T (Octs_of T) y /\ out = Cache.s_resp st') \/ (Window (e_from e) /\ e_checks e = [] /\ out = Cache.s_resp (e_st e)) \/
   (e_off e = false /\ exists v life, HFCachePolicyUse.direct HFCachePolicyStore.standard (HFCachePolicyUse.evidence obs) (HFCachePolicyUse.freshness_policy obs) (HFCacheValidate.config rl) (req_fields b) (e_st e) (HFCachePolicyUse.at_time obs) (HFCachePolicyUse.age_model obs) (HFCachePolicyUse.wishes obs) v life out)).
Proof.
  intros So Cf N A. assert (Runs : forall c : C, g_run (engine23_of r cc sc Http2) (T c) /\ g_good (engine23_of r cc sc Http2) (T c)) by (intros c; split; [exact (proj1 (Cf c))|exact I]).
  assert (Sf : forall c : C, Trusted_of r cc sc Http2 (T c)) by (intros c; exact (right23 _ _ _ _ _ r cc sc (Cf c) (N c) _ [] (eq_sym (app_nil_r _)))).
  destruct (reuse_whole r cc sc So (fun _ => Http2) T (Logged2 T) (Octs_of T) Runs Sf Window rl sure (logged_booked r cc sc T) db b e obs out A) as (H1 & H2 & H3 & H4 & H5).
  split; [exact H1|]. split; [intros y I; exact (proj1 (H3 y I))|]. split; [exact H2|]. split; [exact H4|exact H5].
Qed.
