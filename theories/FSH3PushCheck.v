(** * FS-VI-B, checks for the witnesses (file FSH3PushCheck)

    An execution of [FSH3Push.QRun] is a list, and what is asked of it can be
    computed:
    - [goes_q], [goes_qrun]: whether it is one;
    - [astrayb], [astrayb_is]: whether something is used from a wrong source,
      in each of the four readings;
    - [push_plain]: whether its connection is in [FSH3PushConf.PushConf],
      where no table is used;
    - [labelledb_ok], [linked_by]: and it in [FSH3PushMsg.Linked];
    - [verdict_by]: then the verdict of SD 2.3 is the computed one.

    No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Msg FSH3Done FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg.
From FvHttp Require HFH3Fields HFH3Frames HFH2Push HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation makes := FSH3Push.makes.
Local Abbreviation Octet := FSH3Push.Octet.
Local Abbreviation Made := FSH3Push.Made.
Local Abbreviation Takes := FSH3Push.Takes.
Local Abbreviation fields2 := HFXH2PairEx.fields2.

(** ** Checks *)
Definition nameableb (c : list cev) (n : tx) : bool := match n with TReq i => (i mod 4 =? 0) && begunb i c | TPush _ => true end.
Definition qok (t : list qev) (s : ist) (e : qev) : bool := match e with
  | QMake src => x_live s AtServer && match src with Some (TReq j) => on_request j | _ => true end
  | QPut k e => cok s e && carriesq e && (k <? len (makes t))
  | QConn e => cok s e && negb (carriesq e)
  | QDecode _ _ => x_live s AtClient
  | QTake i p n => x_live s AtClient && reply_lane i && in_message 0 (heard AtClient i (xs (conn t))) p && nameableb (conn t) n end.
Definition qnext (s : ist) (e : qev) : ist := match e with QPut _ e | QConn e => cnext s e | _ => s end.
Fixpoint qgo (t : list qev) (s : ist) (l : list qev) : bool := match l with [] => true | e :: r => qok t s e && qgo (t ++ [e]) (qnext s e) r end.
Definition goes_q (l : list qev) : bool := qgo [] ist0 l.
Lemma qgo_run l : forall t s, QRun t s -> qgo t s l = true -> exists s', QRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s R G; [exists s; now rewrite app_nil_r|]. cbn [qgo] in G. apply andb_true_iff in G as [K G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. refine (IH _ _ _ G). destruct e as [src|k e|e|j op|i p n]; cbn [qok qnext] in *; rewrite ?andb_true_iff in K.
  - destruct K as [A B]. constructor; [exact R|exact A|]. intros i ->. exact B.
  - destruct K as [[A B] C]. exact (QR_put _ _ _ _ _ R (cok_step _ _ A) B (proj1 (Nat.ltb_lt _ _) C)).
  - destruct K as [A B]. exact (QR_conn _ _ _ _ R (cok_step _ _ A) (proj1 (negb_true_iff _) B)).
  - now constructor.
  - destruct K as [[[A B] C] D]. constructor; [exact R|exact A|exact B|exact (proj2 (in_message_dec _ _) C)|]. destruct n as [j|q]; [|exact I]. cbn in D. apply andb_true_iff in D as [D E]. split; [exact (proj1 (Nat.eqb_eq _ _) D)|exact (proj1 (begunb_is _ _) E)].
Qed.
Lemma goes_qrun l : goes_q l = true -> exists s, QRun l s. Proof. intros G. exact (qgo_run l [] ist0 QR_here G). Qed.

(** *** Sources *)
Definition promisedb (q : nat) (c : list cev) : bool := existsb (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise q' _)) _) => q' =? q | _ => false end) c.
Definition toldb (q : nat) (c : list cev) : bool := existsb (fun e => match e with CX (XRead AtClient _ _ (UFrame (FPromise q' _))) => q' =? q | _ => false end) c.
Lemma promisedb_is q c : promisedb q c = true <-> Promised q c.
Proof.
  unfold promisedb. rewrite existsb_exists. split.
  - intros ([[[] i txt [ty|[]|y|g] fs| | | | | | | |]| |] & I & E); try discriminate E. apply Nat.eqb_eq in E as ->. now exists i, txt, block, fs.
  - intros (i & txt & blk & fs & I). eexists. split; [exact I|]. cbn. apply Nat.eqb_refl.
Qed.
Lemma toldb_is q c : toldb q c = true <-> Told q c.
Proof.
  unfold toldb. rewrite existsb_exists. split.
  - intros ([[| |[] i txt [ty|[]|y|g]| | | | | |]| |] & I & E); try discriminate E. apply Nat.eqb_eq in E as ->. now exists i, txt, block.
  - intros (i & txt & blk & I). eexists. split; [exact I|]. cbn. apply Nat.eqb_refl.
Qed.
(** Something holds somewhere in an execution, with what was before it. *)
Fixpoint some_at (f : list qev -> qev -> bool) (a l : list qev) : bool := match l with [] => false | e :: l => f a e || some_at f (a ++ [e]) l end.
Lemma some_at_is f (Q : list qev -> qev -> Prop) : (forall a e, f a e = true <-> Q a e) -> forall l a0, some_at f a0 l = true <-> exists a e b, l = a ++ e :: b /\ Q (a0 ++ a) e.
Proof.
  intros H. induction l as [|x l IH]; intros a0; cbn [some_at]; [split; [discriminate|intros (a & e & b & E & _); destruct a; discriminate E]|]. rewrite orb_true_iff, H, IH. split.
  - intros [A|(a & e & b & -> & A)]; [exists [], x, l; now rewrite app_nil_r|]. exists (x :: a), e, b. split; [reflexivity|]. now rewrite <- app_assoc in A.
  - intros (a & e & b & E & A). destruct a as [|y a]; injection E as -> E; [left; now rewrite app_nil_r in A|right]. exists a, e, b. split; [exact E|]. now rewrite <- app_assoc.
Qed.
Corollary some_is f (Q : list qev -> qev -> Prop) l : (forall a e, f a e = true <-> Q a e) -> some_at f [] l = true <-> exists a e b, l = a ++ e :: b /\ Q a e.
Proof. intros H. exact (some_at_is f Q H l []). Qed.
Definition holdsb (i p : nat) (a : list qev) (e : qev) : option nat := match e with
  | QPut k (CX (XSay AtServer j txt _ _)) => if (j =? i) && (at_octet i (conn a) <=? p) && (p <? at_octet i (conn a) + len txt) then Some k else None | _ => None end.
Lemma holdsb_is i p a e k : holdsb i p a e = Some k <-> exists txt u fs, e = QPut k (CX (XSay AtServer i txt u fs)) /\ at_octet i (conn a) <= p < at_octet i (conn a) + len txt.
Proof.
  split.
  - destruct e as [src|k' [[[] j txt u fs| | | | | | | |]|w j|w j]|e|j op|j p' n]; try discriminate. cbn [holdsb]. destruct (Nat.eqb_spec j i) as [->|]; [|discriminate]. destruct (Nat.leb_spec (at_octet i (conn a)) p), (Nat.ltb_spec p (at_octet i (conn a) + len txt)); cbn [andb]; intros E; try discriminate E. injection E as ->. now exists txt, u, fs.
  - intros (txt & u & fs & -> & L). cbn [holdsb]. rewrite Nat.eqb_refl, (proj2 (Nat.leb_le _ _)), (proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
Qed.
Fixpoint owner_ (i p : nat) (a l : list qev) : option nat := match l with [] => None | e :: l => match holdsb i p a e with Some k => Some k | None => owner_ i p (a ++ [e]) l end end.
Lemma owner_some i p k : forall l a0, owner_ i p a0 l = Some k -> exists a e b, l = a ++ e :: b /\ holdsb i p (a0 ++ a) e = Some k.
Proof.
  induction l as [|x l IH]; intros a0 O; [discriminate O|]. cbn [owner_] in O. destruct (holdsb i p a0 x) as [k'|] eqn:H; [injection O as <-; exists [], x, l; now rewrite app_nil_r|]. destruct (IH _ O) as (a & e & b & -> & A). exists (x :: a), e, b. split; [reflexivity|]. now rewrite <- app_assoc in A.
Qed.
Lemma owner_none i p : forall l a0, owner_ i p a0 l = None -> forall a e b, l = a ++ e :: b -> holdsb i p (a0 ++ a) e = None.
Proof.
  induction l as [|x l IH]; intros a0 O a e b E; [destruct a; discriminate E|]. cbn [owner_] in O. destruct (holdsb i p a0 x) as [k'|] eqn:H; [discriminate O|]. destruct a as [|y a]; injection E as -> E; [now rewrite app_nil_r|]. specialize (IH _ O _ _ _ E). now rewrite <- app_assoc in IH.
Qed.
Lemma octet_hold t i p k : Octet t i p k <-> exists a e b, t = a ++ e :: b /\ holdsb i p a e = Some k.
Proof.
  split.
  - intros (a & txt & u & fs & b & E & L). eexists a, _, b. split; [exact E|]. apply holdsb_is. eauto.
  - intros (a & e & b & E & H). apply holdsb_is in H as (txt & u & fs & -> & L). now exists a, txt, u, fs, b.
Qed.
Definition owner (t : list qev) (i p : nat) : option nat := owner_ i p [] t.
Lemma owner_is t i p k : owner t i p = Some k <-> Octet t i p k.
Proof.
  assert (F : forall k, owner t i p = Some k -> Octet t i p k) by (intros k0 O; apply octet_hold; destruct (owner_some _ _ _ _ _ O) as (a & e & b & E & H); eauto). split; [apply F|]. intros O. destruct (owner t i p) as [k'|] eqn:E.
  - f_equal. exact (octet_one _ _ _ _ _ (F _ eq_refl) O).
  - apply octet_hold in O as (a & e & b & Et & H). pose proof (owner_none _ _ _ _ E _ _ _ Et) as Z. cbn [app] in Z. congruence.
Qed.
Fixpoint made_ (k : nat) (a l : list qev) : option (option tx * list qev) := match l with [] => None
  | QMake src :: l => match k with 0 => Some (src, a) | S k => made_ k (a ++ [QMake src]) l end | e :: l => made_ k (a ++ [e]) l end.
Lemma made_some l : forall k a src t0, made_ k a l = Some (src, t0) -> exists b c, t0 = a ++ b /\ l = b ++ QMake src :: c /\ len (makes b) = k.
Proof.
  induction l as [|e l IH]; intros k a src t0 M; [discriminate M|]. assert (St : forall k', made_ k' (a ++ [e]) l = Some (src, t0) -> len (makes [e]) + k' = k -> exists b c, t0 = a ++ b /\ e :: l = b ++ QMake src :: c /\ len (makes b) = k).
  { intros k' M' L. destruct (IH _ _ _ _ M') as (b & c & -> & -> & Lb). exists (e :: b), c. split; [now rewrite <- app_assoc|]. split; [reflexivity|]. change (e :: b) with ([e] ++ b). rewrite makes_app, length_app. lia. }
  destruct e as [src'| | | |]; cbn [made_] in M; try exact (St k M eq_refl). destruct k as [|k]; [injection M as -> ->; exists [], l; now rewrite app_nil_r|exact (St k M eq_refl)].
Qed.
Lemma made_none l : forall k a, made_ k a l = None -> len (makes l) <= k.
Proof. induction l as [|e l IH]; intros k a M; [cbn; lia|]. change (e :: l) with ([e] ++ l). rewrite makes_app, length_app. destruct e; cbn [made_] in M; try exact (IH _ _ M). destruct k as [|k]; [discriminate M|]. specialize (IH _ _ M). cbn. lia. Qed.
Lemma made_is t k src t0 : made_ k [] t = Some (src, t0) <-> Made t k src t0.
Proof.
  assert (F : forall src t0, made_ k [] t = Some (src, t0) -> Made t k src t0) by (intros s0 t1 M; destruct (made_some _ _ _ _ _ M) as (b & c & -> & E & L); exists c; auto). split; [apply F|]. intros M. destruct (made_ k [] t) as [[src' t0']|] eqn:E.
  - destruct (made_one _ _ _ _ _ _ (F _ _ eq_refl) M) as [-> ->]. reflexivity.
  - apply made_none in E. destruct M as (b & -> & L). rewrite makes_app, length_app in E. cbn in E. lia.
Qed.
Definition knownb (r : when) (q : nat) (c : list cev) : bool := promisedb q c && match r with RTold => toldb q c | _ => true end.
Lemma knownb_is r q c : knownb r q c = true <-> FSH3Push.Known r q c.
Proof. unfold knownb. rewrite andb_true_iff, promisedb_is. destruct r; cbn; rewrite ?toldb_is; tauto. Qed.
Lemma not_is b Q : (b = true <-> Q) -> negb b = true <-> ~ Q.
Proof. intros H. rewrite negb_true_iff, <- H. destruct b; split; congruence. Qed.
Definition lateb (r : when) (t : list qev) (i p q : nat) (t0 : list qev) : bool := match r with
  | RMake => negb (promisedb q (conn t0))
  | RSend => some_at (fun a e => match holdsb i p a e with Some _ => negb (promisedb q (conn a)) | None => false end) [] t
  | _ => some_at (fun a e => match e with QTake j p' _ => (j =? i) && (p' =? p) && negb (knownb r q (conn a)) | _ => false end) [] t end.
Lemma lateb_is r t i p q t0 : lateb r t i p q t0 = true <-> Late r t i p q t0.
Proof.
  assert (U : forall r', some_at (fun a e => match e with QTake j p' _ => (j =? i) && (p' =? p) && negb (knownb r' q (conn a)) | _ => false end) [] t = true <-> exists a e b, t = a ++ e :: b /\ (exists n, e = QTake i p n) /\ ~ FSH3Push.Known r' q (conn a)).
  { intros r'. apply (some_is _ (fun a e => (exists n, e = QTake i p n) /\ ~ FSH3Push.Known r' q (conn a))). intros a e. split.
    - destruct e as [| | | |j p' n]; try discriminate. rewrite !andb_true_iff, !Nat.eqb_eq, (not_is _ _ (knownb_is r' q (conn a))). intros [[-> ->] N]. split; [eauto|exact N].
    - intros [(n & ->) N]. rewrite !Nat.eqb_refl. cbn [andb]. now apply (not_is _ _ (knownb_is r' q (conn a))). }
  destruct r; cbn [lateb Late]; [apply not_is, promisedb_is| |apply U|apply U].
  apply (some_is _ (fun a e => Holds i p a e /\ ~ Promised q (conn a))). intros a e. destruct (holdsb i p a e) as [k|] eqn:H.
  - rewrite (not_is _ _ (promisedb_is q (conn a))). apply holdsb_is in H as (txt & u & fs & -> & L). split; [intros N; split; [exists k, txt, u, fs; auto|exact N]|tauto].
  - split; [discriminate|]. intros [(k & txt & u & fs & E & L) _]. assert (X : holdsb i p a e = Some k) by (apply holdsb_is; eauto). congruence.
Qed.
Definition openedb (j : nat) (c : list cev) : bool := match said AtClient j (xs c) with [] => false | _ => true end.
Lemma openedb_is j c : openedb j c = true <-> Opened j c.
Proof. unfold openedb, Opened. destruct (said AtClient j (xs c)); split; intros; congruence || discriminate. Qed.
Definition readyb (r : when) (t : list qev) (i p : nat) (x : tx) (t0 : list qev) : bool := match x with TReq j => openedb j (conn t0) | TPush q => knownb r q (conn t) && negb (lateb r t i p q t0) end.
Lemma readyb_is r t i p x t0 : readyb r t i p x t0 = true <-> Ready r t i p x t0.
Proof. destruct x as [j|q]; cbn [readyb Ready]; [apply openedb_is|]. now rewrite andb_true_iff, knownb_is, (not_is _ _ (lateb_is r t i p q t0)). Qed.
Definition tx_eqb (x y : tx) : bool := match x, y with TReq i, TReq j | TPush i, TPush j => i =? j | _, _ => false end.
Lemma tx_eqb_is x y : tx_eqb x y = true <-> x = y.
Proof. destruct x as [i|i], y as [j|j]; cbn; rewrite ?Nat.eqb_eq; split; congruence. Qed.
Definition rightb (r : when) (t : list qev) (i p k : nat) (n : tx) : bool := match made_ k [] t with Some (Some x, t0) => tx_eqb x n && readyb r t i p n t0 | _ => false end.
Lemma rightb_is r t i p k n : rightb r t i p k n = true <-> RightQ r t i p k n.
Proof.
  unfold rightb, RightQ. split.
  - destruct (made_ k [] t) as [[[x|] t0]|] eqn:M; try discriminate. rewrite andb_true_iff, tx_eqb_is, readyb_is. intros [-> Re]. apply made_is in M. eauto.
  - intros (t0 & M & Re). apply made_is in M. rewrite M, andb_true_iff, tx_eqb_is, readyb_is. auto.
Qed.
Definition astrayb (r : when) (t : list qev) : bool := existsb (fun e => match e with QTake i p n => match owner t i p with Some k => negb (rightb r t i p k n) | None => false end | _ => false end) t.
Theorem astrayb_is r t : astrayb r t = true <-> AstrayQ r t.
Proof.
  unfold astrayb. rewrite existsb_exists. split.
  - intros ([| | | |i p n] & I & E); try discriminate E. destruct (owner t i p) as [k|] eqn:O; [|discriminate E]. exists i, p, n, k. split; [exact I|]. split; [now apply owner_is|]. now apply (not_is _ _ (rightb_is r t i p k n)).
  - intros (i & p & n & k & T & O & N). exists (QTake i p n). split; [exact T|]. apply owner_is in O. rewrite O. now apply (not_is _ _ (rightb_is r t i p k n)).
Qed.
Corollary astray_not r t : astrayb r t = false -> ~ AstrayQ r t. Proof. intros E A. apply astrayb_is in A. congruence. Qed.

(** *** The domain *)
Definition lanes_p (i : nat) : bool := (i =? 7) || (i =? 11).
Definition push_plays (c : list cev) : Prop := forall w, (exists o, Out unlimited unlimited 0 0 w (hat lanes_p (xs (own w c))) o) /\ (exists i, In_ unlimited unlimited 0 0 w (hat lanes_p (xs (own w c))) i) /\ gives_up w (xs (own w c)) = false.
Lemma gives_hat w t : gives_up w (hat lanes_p t) = gives_up w t.
Proof. unfold gives_up, hat. induction t as [|e t IH]; [reflexivity|]. cbn [map existsb]. rewrite IH. f_equal. destruct e as [| | |v op j| | | | |]; try reflexivity. destruct op; reflexivity. Qed.
Definition push_fits (o : order) (v : HFH3Control.side -> level) (r : timing) (c : list cev) : bool := let l w := own w c in
  each (step_ok_ true (v AtClient) r 0 0 0 0 AtClient) [] (strip lanes_p (l AtClient)) && each (step_ok_ true (v AtServer) r 0 0 0 0 AtServer) [] (strip lanes_p (l AtServer)) &&
  (each (push_ok lanes_p o (v AtClient) AtClient) [] (l AtClient) && each (push_ok lanes_p o (v AtServer) AtServer) [] (l AtServer)).
Definition promises_of (c : list cev) : list (nat * option (list field)) := flat_map (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise q _)) fs) => [(q, fs)] | _ => [] end) c.
Lemma one_by (g : nat -> option (list field)) c : Forall (fun x => snd x = g (fst x)) (promises_of c) -> One_request c.
Proof.
  intros F q i txt blk fs i' txt' blk' fs' I I'. rewrite Forall_forall in F. assert (J : forall i txt blk fs, In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) fs)) c -> fs = g q).
  { intros i0 t0 b0 f0 J. apply (F (q, f0)). apply in_flat_map. eexists. split; [exact J|]. now left. }
  rewrite (J _ _ _ _ I), (J _ _ _ _ I'). reflexivity.
Qed.
Lemma one_own g w c : Forall (fun x => snd x = g (fst x)) (promises_of c) -> One_request (own w c).
Proof. intros F q i txt blk fs i' txt' blk' fs' I I'. apply filter_In in I as [I _], I' as [I' _]. exact (one_by g c F q _ _ _ _ _ _ _ _ I I'). Qed.
Theorem push_plain o v r c g : goes_c c = true -> push_plays c -> push_fits o v r c = true -> Forall (fun x => snd x = g (fst x)) (promises_of c) -> (forall w, Whole_units lanes_p w (xs (own w c))) -> PushConf lanes_p o v r plain c.
Proof.
  intros G P F O U. split; [exists (state_ c); exact (goes_ _ G)|]. unfold push_fits in F. cbv zeta in F. rewrite !andb_true_iff in F. destruct F as [[F1 F2] [F3 F4]]. intros w. destruct (P w) as ((ou & Ou) & (i & I) & N). unfold PushEnd, plain.
  split; [|split; [destruct w; assumption|split; [exact (one_own g w c O)|exact (U w)]]]. exists 0, 0. split; [eauto|]. split; [eauto|]. split; [apply final_by; now rewrite gives_hat|]. split; [exact (early_zero _ _ _ _ _ Ou)|destruct w; assumption].
Qed.
(** [hat] has lengths up to 2^62 in it, which the virtual machine would
    write out. *)
Ltac hatted := match goal with |- _ _ _ _ _ _ (hat lanes_p ?x) _ => let y := eval vm_compute in x in let l := eval lazy in (hat lanes_p y) in
  let E := fresh in assert (E : hat lanes_p x = snocs [] l) by (replace x with y by (vm_compute; reflexivity); lazy; reflexivity); rewrite E; clear E; cbv beta iota fix delta [snocs] end.
Ltac push_play := intros []; (split; [|split]); [eexists; hatted; fow|eexists; hatted; fir|vm_compute; reflexivity|eexists; hatted; fow|eexists; hatted; fir|vm_compute; reflexivity].
Lemma lane_none i : Lane_units lanes_p i []. Proof. unfold Lane_units. destruct (pushes lanes_p i); constructor. Qed.
Ltac units_ := repeat first [apply PU_none|apply Un_none|eapply PU_one; [vm_compute; reflexivity|]|eapply Un_one; [vm_compute; reflexivity|cbn [next_kind]]].
Ltac unit_lanes := intros [] i; do 12 (try (destruct i as [|i])); first [split; match goal with |- Lane_units _ _ ?l => let k := eval vm_compute in l in replace l with k by (vm_compute; reflexivity) end; apply lane_none
  |split; match goal with |- Lane_units _ _ ?l => let k := eval vm_compute in l in replace l with k by (vm_compute; reflexivity) end; unfold Lane_units; match goal with |- if ?b then _ else _ => let b' := eval vm_compute in b in change b with b' end; cbv iota; units_].
Definition promise_unitb (c : list cev) (h j : nat) : bool := match nth_error (heard AtClient h (xs c)) j with Some (_, UFrame (FPromise _ _)) => true | _ => false end.
Lemma promise_unitb_is c h j : promise_unitb c h j = true <-> Promise_unit c h j.
Proof.
  unfold promise_unitb, Promise_unit. destruct (nth_error (heard AtClient h (xs c)) j) as [[txt [ty|f|y|f]]|]; try (split; [discriminate|intros (? & ? & ? & E); discriminate E]).
  destruct f; try (split; [discriminate|intros (? & ? & ? & E); discriminate E]). split; [intros _; eauto|reflexivity].
Qed.
Definition unlabelled (t : list qev) (a : list qev) (e : qev) : bool := match e with
  | QConn (CX (XDec AtClient (Deliver s _ _) j)) => promise_unitb (conn t) (stream s) j
  | QDecode j op => match op with Deliver s _ _ => negb (promise_unitb (conn a) (stream s) j) | _ => true end
  | _ => false end.
Lemma labelledb_ok t : some_at (unlabelled t) [] t = false -> Labelled t.
Proof.
  intros N a e b E. assert (F : unlabelled t a e = false).
  { destruct (unlabelled t a e) eqn:U; [|reflexivity]. rewrite <- N. symmetry. apply (some_is _ (fun a e => unlabelled t a e = true)); [reflexivity|eauto]. }
  destruct e as [src|k c|[[| | |[] [] j| | | | |]| |]|j op|i p n]; try exact I.
  - intros X. apply promise_unitb_is in X. cbn in F. congruence.
  - destruct op as [| |s fs f| |]; try discriminate F. exists s, fs, f. split; [reflexivity|]. apply promise_unitb_is. now apply negb_false_iff.
Qed.
Lemma no_done3 c : forallb (fun x => match x with CDone _ _ => false | _ => true end) c = true -> Read_out c.
Proof. intros H w i c1 c2 E. rewrite E, forallb_app in H. apply andb_true_iff in H as [_ H]. discriminate H. Qed.
Theorem linked_by o v r t : goes_q t = true -> PushConf lanes_p o v r plain (conn t) -> some_at (unlabelled t) [] t = false -> forallb (fun x => match x with CDone _ _ => false | _ => true end) (conn t) = true -> Linked lanes_p o v r plain t.
Proof. intros G C L D. split; [exact (goes_qrun _ G)|]. split; [exact C|]. split; [exact (labelledb_ok _ L)|exact (no_done3 _ D)]. Qed.
Theorem verdict_by o v r t : Linked lanes_p o v r plain t -> if astrayb RUse t then Viol23 t else Safe23 t.
Proof.
  intros F. destruct (astrayb RUse t) eqn:A.
  - apply (push_verdict _ _ _ _ _ _ F). now apply astrayb_is.
  - split; [|exact (push_closed _ _ _ _ _ _ F)]. rewrite (push_verdict _ _ _ _ _ _ F). now apply astray_not.
Qed.
