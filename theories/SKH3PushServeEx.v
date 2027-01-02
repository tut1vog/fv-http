(** * SK-Q7-T82, T84, T89, T90: executions for the server layer of HTTP/3
      pushes, checked by computation

    - [made_early], [send_told_apart] (T82): the four readings differ.  A
      response made before its promise and sent after it is a desync under
      [RMake] only; [RSend] and [RTold] do not contain one another;
    - [blocked_not_known] (T84): the client has read the promise and used
      the pushed response, and no field of the promise is decoded.  It
      is read and not decoded, in the abstract: no dynamic table entry is
      shown to block the decoder (SK-Q7-F29; that is F-H3-6).  No desync under [RUse] and [RTold]: [ToldFirst] does
      not give that the client has the request;
    - [known_not_vetted], [vetted_use] (T84): the promise is decoded, and
      its fields do not pass the client's check; still no desync.  The
      verdict does not look at what the client may use: that is its duty
      under RFC 9114 §4.6 ("MUST NOT be used"), apart from SD.  The check
      [ok_get] only asks for GET: it is not the whole of §4.6 (E3);
    - [mixed_safe] (T89): one connection with a request, one push with two
      parents whose data is read before the promises, a cancelled push,
      and a push used with its promise read and not decoded.  No desync
      under any reading, and the client never has the request of a push
      it used;
    - [full3_all] (T90): a connection with MAX_PUSH_ID, a request and its
      response, a promise and the push stream, with the octets of the
      frames, QPACK sections that decode to the fields, the promised
      request a valid GET, decoded and checked by the client before it
      uses the pushed response.  Its record is the one of
      [SKH3PushServe.every_use3], which uses all that the client holds.
      No desync under any reading; and without the events of the push it
      is a connection that conforms to FS ([full0_conf]).

    These are executions of the model.  They are no protocol NO, and do
    not say that real software behaves so.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3End HFXBackH3 HXMade3 TRConn3 TRUnits3 TRMade3 SKH3Push SKH3PushServe.
From FvHttp Require SKH3PushEx TRVia3Ex FSH3Runs FSH3Done FSH3Entry FSH3Conf FSH3Use HFXPairEx HFXH2PairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation ask := SKH3PushEx.ask.
Local Abbreviation promise := SKH3PushEx.promise.
Local Abbreviation push_out := SKH3PushEx.push_out.
Local Abbreviation push_come := SKH3PushEx.push_come.
Local Abbreviation push_read := SKH3PushEx.push_read.
Local Abbreviation arr := SKH3PushEx.arr.
Local Abbreviation rd := SKH3PushEx.rd.
Local Abbreviation say := SKH3PushEx.say.
Local Abbreviation put := SKH3PushEx.put.
Local Abbreviation HD := SKH3PushEx.HD.

(** ** Helpers *)
Definition no_take_b (l : list qev) : bool := forallb (fun e => match e with QTake _ _ _ => false | _ => true end) l.
Lemma only_take pre s0 pos0 n0 s pos n tu : no_take_b pre = true -> QTake_at (pre ++ [QTake s0 pos0 n0]) s pos n tu -> tu = pre /\ s = s0 /\ pos = pos0 /\ n = n0.
Proof.
  intros N (t3 & E). destruct t3 as [|x t3 _] using rev_ind.
  - apply app_inj_tail in E as [-> E]. injection E as -> -> ->. auto.
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. exfalso. rewrite E in N. unfold no_take_b in N. rewrite forallb_forall in N.
    specialize (N (QTake s pos n) ltac:(apply in_or_app; right; now left)). discriminate N.
Qed.
Definition dec_fields (c : list cev) : list (list field) := flat_map (fun e => match e with CX (XDec AtClient (Deliver _ fs _) _) => [fs] | _ => [] end) c.
Lemma dec_fields_in c s fs f j : In (CX (XDec AtClient (Deliver s fs f) j)) c -> In fs (dec_fields c).
Proof. intros I. apply in_flat_map. exists (CX (XDec AtClient (Deliver s fs f) j)). split; [exact I|now left]. Qed.
Lemma no_dec_unknown c p fs : dec_fields c = [] -> ~ Known3 c p fs.
Proof. intros E (i & j & txt & blk & s & f & _ & I & _). apply dec_fields_in in I. rewrite E in I. destruct I. Qed.
(** The client's check, here: the method is GET. *)
Definition getb (fs : list field) : bool := existsb (fun f => bytes_eqb (fst f) (B ":method") && bytes_eqb (snd f) (B "GET")) fs.
Definition ok_get (fs : list field) : Prop := getb fs = true.

(** ** The readings differ (T82) *)
Definition me_pre : list qev := ask 0 ++ [QMake (Some (TPush 0)); promise 0 0 (Some [])] ++ push_out 3 0 0 ++ push_come 3 ++ push_read 3 0 ++ [arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))].
Definition made_early : list qev := me_pre ++ [QTake 3 2 (TPush 0)].
Theorem made_early_split : (exists s, QRun made_early s) /\ (forall x y, made_early = x ++ y -> ~ QAstray RSend x) /\ QAstray RMake made_early.
Proof.
  assert (D : SKH3PushEx.duties_b RSend made_early = true) by (vm_compute; reflexivity). destruct (SKH3PushEx.duties_safe _ _ D) as [R S]. split; [exact R|]. split; [exact S|].
  exists 3, 2, (TPush 0), 0, me_pre. split; [exists []; reflexivity|]. split.
  - exists (ask 0 ++ [QMake (Some (TPush 0)); promise 0 0 (Some [])] ++ [say AtServer 3 (UType 1); say AtServer 3 (UType 0)]), SKH3PushEx.b1, SKH3PushEx.DT, None,
      (push_come 3 ++ push_read 3 0 ++ [arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); QTake 3 2 (TPush 0)]). split; [reflexivity|vm_compute; lia].
  - intros (t0 & t1 & M & _ & St). assert (M0 : QMade made_early 0 (Some (TPush 0)) (ask 0)) by (eexists; split; reflexivity).
    destruct (made_one3 _ _ _ _ _ _ M M0) as [_ ->]. cbn in St. apply SKH3PushEx.psaid_b_iff in St. vm_compute in St. discriminate St.
Qed.
(** [RSend] and [RTold] do not contain one another. *)
Theorem send_told_apart : (QAstray RSend SKH3PushEx.data_first /\ forall x y, SKH3PushEx.data_first = x ++ y -> ~ QAstray RTold x) /\
  (QAstray RTold SKH3PushEx.used_early /\ forall x y, SKH3PushEx.used_early = x ++ y -> ~ QAstray RSend x).
Proof.
  split; [split; [exact (SKH3PushEx.data_first_strict RSend eq_refl)|exact (proj2 (SKH3PushEx.data_first_late RTold eq_refl))]|].
  split; [exact (proj1 SKH3PushEx.used_early_told)|]. apply SKH3PushEx.duties_safe. vm_compute. reflexivity.
Qed.

(** ** What the client has of a promise (T84) *)
(** Read, not decoded: [came_first] of [SKH3PushEx]. *)
Definition cf_pre : list qev := removelast SKH3PushEx.came_first.
Theorem blocked_not_known : ToldFirst SKH3PushEx.came_first /\ ~ UsesAfter (fun c p => exists fs, Known3 c p fs) SKH3PushEx.came_first /\
  forall r, Late r = true -> forall x y, SKH3PushEx.came_first = x ++ y -> ~ QAstray r x.
Proof.
  assert (D : SKH3PushEx.duties_b RTold SKH3PushEx.came_first = true) by (vm_compute; reflexivity).
  split; [apply SKH3PushEx.told_first_ok; unfold SKH3PushEx.duties_b in D; rewrite !andb_true_iff in D; tauto|]. split.
  - intros U. destruct (U 3 2 0 cf_pre (ex_intro _ [] eq_refl)) as (fs & K). revert K. apply no_dec_unknown. vm_compute. reflexivity.
  - intros r _. exact (proj2 (SKH3PushEx.came_first_safe r)).
Qed.
(** Read and decoded, with the fields [fs]. *)
Definition sec0 : section := SectionData 0 0 0 [].
Definition dec_pre (fs : list field) : list qev := ask 0 ++ [promise 0 0 (Some fs); QMake (Some (TPush 0))] ++ push_out 3 0 0 ++ push_come 3 ++ push_read 3 0 ++
  [arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); QConn (CX (XDec AtClient (Deliver sec0 fs None) 0))].
Definition dec_use (fs : list field) : list qev := dec_pre fs ++ [QTake 3 2 (TPush 0)].
Definition get_fs : list field := [(B ":method", B "GET"); (B ":scheme", B "https"); (B ":path", B "/b"); (B ":authority", B "a")].
Definition post_fs : list field := [(B ":method", B "POST"); (B ":scheme", B "https"); (B ":path", B "/b"); (B ":authority", B "a")].
Lemma dec_known fs : UsesAfter (fun c p => exists fs', Known3 c p fs') (dec_use fs) /\ forall s pos p tu, QTake_at (dec_use fs) s pos (TPush p) tu -> Known3 (qunder tu) p fs.
Proof.
  assert (K : forall s pos p tu, QTake_at (dec_use fs) s pos (TPush p) tu -> Known3 (qunder tu) p fs).
  { intros s pos p tu T. apply only_take in T as (-> & _ & _ & E); [|vm_compute; reflexivity]. injection E as ->.
    exists 0, 0, SKH3PushEx.b1, [], sec0, None. split; [vm_compute; reflexivity|]. split; [|reflexivity].
    unfold dec_pre. rewrite !qunder_app. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. vm_compute. right. right. now left. }
  split; [|exact K]. intros s pos p tu T. exists fs. exact (K _ _ _ _ T).
Qed.
Theorem known_not_vetted : UsesAfter (fun c p => exists fs, Known3 c p fs) (dec_use post_fs) /\ ~ UsesAfter (Vetted3 ok_get) (dec_use post_fs) /\
  forall r, Late r = true -> forall x y, dec_use post_fs = x ++ y -> ~ QAstray r x.
Proof.
  split; [exact (proj1 (dec_known post_fs))|]. split.
  - intros U. destruct (U 3 2 0 (dec_pre post_fs) (ex_intro _ [] eq_refl)) as (fs & (i & j & txt & blk & s & f & _ & I & _) & O). apply dec_fields_in in I.
    replace (dec_fields (qunder (dec_pre post_fs))) with [post_fs] in I by (vm_compute; reflexivity). destruct I as [<-|[]]. vm_compute in O. discriminate O.
  - intros r L. apply SKH3PushEx.duties_safe. destruct r; try discriminate L; vm_compute; reflexivity.
Qed.
Theorem vetted_use : UsesAfter (Vetted3 ok_get) (dec_use get_fs) /\ forall r, Late r = true -> forall x y, dec_use get_fs = x ++ y -> ~ QAstray r x.
Proof.
  split; [intros s pos p tu T; exists get_fs; split; [exact (proj2 (dec_known get_fs) _ _ _ _ T)|vm_compute; reflexivity]|].
  intros r L. apply SKH3PushEx.duties_safe. destruct r; try discriminate L; vm_compute; reflexivity.
Qed.

(** ** Mixed (T89) *)
Definition mixed_pre : list qev := ask 0 ++ ask 4 ++
  [promise 0 0 (Some []); promise 4 0 (Some []); promise 0 1 (Some []); promise 4 2 (Some []); QMake (Some (TReq 0)); put 0 0 HD; QMake (Some (TPush 0))] ++ push_out 3 0 1 ++
  [QMake (Some (TPush 1))] ++ push_out 7 1 2 ++ [QMake (Some (TPush 2))] ++ push_out 11 2 3 ++
  push_come 3 ++ push_read 3 0 ++
  [arr AtServer 0; arr AtServer 0; arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); rd AtClient 0 (UFrame (FPromise 1 [])); rd AtClient 0 HD;
   arr AtServer 4; arr AtServer 4; rd AtClient 4 (UFrame (FPromise 0 [])); rd AtClient 4 (UFrame (FPromise 2 []));
   say AtClient 2 (UType 0); say AtClient 2 (UFrame (FCancel 1))] ++
  push_come 7 ++ push_read 7 1 ++ [QConn (CX (XStop AtClient 7))] ++ push_come 11 ++ push_read 11 2.
Definition mixed : list qev := mixed_pre ++ [QTake 0 2 (TReq 0); QTake 3 2 (TPush 0); QTake 11 2 (TPush 2)].
(** The data of push 0 is read before any promise of it. *)
Definition mixed_early : list qev := ask 0 ++ ask 4 ++
  [promise 0 0 (Some []); promise 4 0 (Some []); promise 0 1 (Some []); promise 4 2 (Some []); QMake (Some (TReq 0)); put 0 0 HD; QMake (Some (TPush 0))] ++ push_out 3 0 1 ++
  [QMake (Some (TPush 1))] ++ push_out 7 1 2 ++ [QMake (Some (TPush 2))] ++ push_out 11 2 3 ++ push_come 3 ++ push_read 3 0.
Theorem mixed_safe : (exists s, QRun mixed s) /\ (forall r x y, mixed = x ++ y -> ~ QAstray r x) /\ Serves3 RMake mixed /\ Client3 RTold mixed /\
  Parent (qunder mixed) 0 0 /\ Parent (qunder mixed) 0 4 /\ (exists b, mixed = mixed_early ++ b) /\ SKH3PushEx.told_b (qunder mixed_early) 0 = false /\ heard AtClient 3 (xs (qunder mixed_early)) <> [] /\
  ~ UsesAfter (fun c p => exists fs, Known3 c p fs) mixed.
Proof.
  assert (D : forall r, SKH3PushEx.duties_b r mixed = true) by (intros []; vm_compute; reflexivity).
  pose proof (D RMake) as Dm. pose proof (D RTold) as Dt. unfold SKH3PushEx.duties_b in Dm, Dt. rewrite !andb_true_iff in Dm, Dt.
  split; [exact (proj1 (SKH3PushEx.duties_safe _ _ (D RUse)))|]. split; [intros r; exact (proj2 (SKH3PushEx.duties_safe _ _ (D r)))|].
  split; [apply serves3_iff; split; [apply SKH3PushEx.own_ok; tauto|]; split; [apply SKH3PushEx.timely_ok; tauto|]; split; [intros _; apply SKH3PushEx.made_ok; tauto|discriminate]|].
  split; [split; [apply SKH3PushEx.bytx_ok; tauto|intros _; apply SKH3PushEx.told_first_ok; tauto]|].
  split; [exists (Some []), SKH3PushEx.b1, []; vm_compute; tauto|]. split; [exists (Some []), SKH3PushEx.b1, []; vm_compute; tauto|].
  split; [eexists; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  intros U. destruct (U 3 2 0 (mixed_pre ++ [QTake 0 2 (TReq 0)]) (ex_intro _ [QTake 11 2 (TPush 2)] (app_assoc mixed_pre [QTake 0 2 (TReq 0)] _))) as (fs & K).
  revert K. apply no_dec_unknown. vm_compute. reflexivity.
Qed.

(** ** A whole connection, with the octets and the fields (T90) *)
Definition mp_t : bytes := [Byte.x0d; Byte.x01; Byte.x00].
Definition pr_blk : bytes := TRVia3Ex.blk_ Byte.x62.
Definition pr_t : bytes := [Byte.x05; Byte.x0c; Byte.x00] ++ pr_blk.
Definition st200 : list field := fst (fst HFXH2PairEx.ans).
Definition pushed_fs : list field := HFXH2PairEx.fields2 HFXPairEx.qb.
(** The connection is cut in pieces: [s1] to [s4] are without push, [p1]
    to [p3] are the push (MAX_PUSH_ID, the promise, the push stream). *)
Definition s1 : list cev := FSH3Runs.greet ++ TRVia3Ex.say_q 0 Byte.x61 HFXPairEx.qa.
Definition p1 : list cev := [CX (XSay AtClient 2 mp_t (UFrame (FMaxPush 0)) None); CX (XArrive AtClient 2 3); CX (XRead AtServer 2 mp_t (UFrame (FMaxPush 0)))].
Definition s2 : list cev := TRVia3Ex.get_q 0 Byte.x61 HFXPairEx.qa ++ [TRVia3Ex.say_h 0].
Definition p2 : list cev := [CX (XSay AtServer 0 pr_t (UFrame (FPromise 0 pr_blk)) (Some pushed_fs))].
Definition s3 : list cev := [TRVia3Ex.say_d 0; TRVia3Ex.fin_ 0; TRVia3Ex.come 0 5; TRVia3Ex.get_h 0; TRVia3Ex.dec_h 0].
Definition p3 : list cev := [TRVia3Ex.come 0 14; CX (XRead AtClient 0 pr_t (UFrame (FPromise 0 pr_blk))); CX (XDec AtClient (Deliver (TRVia3Ex.sec_ 0 pr_blk) pushed_fs None) 1);
  CX (XSay AtServer 7 [Byte.x01] (UType 1) None); CX (XSay AtServer 7 [Byte.x00] (UType 0) None);
  CX (XSay AtServer 7 TRVia3Ex.head_t (UFrame (FHeaders TRVia3Ex.blk_ok)) (Some st200)); CX (XSay AtServer 7 TRVia3Ex.data_t (UFrame (FData (B "abc"))) None); CX (XFin AtServer 7);
  TRVia3Ex.come 7 12; CX (XRead AtClient 7 [Byte.x01] (UType 1)); CX (XRead AtClient 7 [Byte.x00] (UType 0)); CX (XRead AtClient 7 TRVia3Ex.head_t (UFrame (FHeaders TRVia3Ex.blk_ok)));
  CX (XDec AtClient (Deliver (TRVia3Ex.sec_ 7 TRVia3Ex.blk_ok) st200 None) 2); CX (XRead AtClient 7 TRVia3Ex.data_t (UFrame (FData (B "abc"))))].
Definition s4 : list cev := [TRVia3Ex.come 0 5; TRVia3Ex.get_d 0; FSH3Done.done0].
Definition fullc : list cev := s1 ++ p1 ++ s2 ++ p2 ++ s3 ++ p3 ++ s4.
Definition full0 : list cev := s1 ++ s2 ++ s3 ++ s4.
(** The record: made as each frame is written; the client uses all it
    holds, once it has read the promise of a push. *)
Definition full3 : list qev := record3 SKH3PushEx.told_b (fun _ _ => true) fullc.

(** Checks of a connection. *)
Definition answer_b (past : list cev) (e : cev) : bool := match e with
  | CX (XSay AtServer i _ u _) => if on_request i && message_frame u then existsb (fun x => message_frame (snd x)) (heard AtServer i (xs past)) else true
  | _ => true end.
Lemma answer_ok c : SKH3PushEx.allp answer_b [] c = true -> AnswerAfter c.
Proof.
  intros H c1 i txt u fs c2 -> Ri Mu. apply SKH3PushEx.allp_at0 in H. cbn [answer_b] in H. rewrite Ri, Mu in H. cbn [andb] in H. apply existsb_exists in H as (x & I & M). exists x. auto.
Qed.
Definition first_b (past : list cev) (e : cev) : bool := match e with
  | CX (XSay AtServer s _ u _) => if server_uni s && message_frame u then match header_of (said AtServer s (xs past)) with Some p => SKH3PushEx.psaid_b past p | None => true end else true
  | _ => true end.
Lemma first_ok c : SKH3PushEx.allp first_b [] c = true -> PromiseBefore c.
Proof.
  intros H c1 s txt u fs c2 p -> Mu Hd Us. apply SKH3PushEx.allp_at0 in H. cbn [first_b] in H. rewrite Us, Mu, Hd in H. cbn [andb] in H. exact (proj1 (SKH3PushEx.psaid_b_iff _ _) H).
Qed.
Definition promise_fields (c : list cev) : list (option (list field)) := flat_map (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise _ _)) fs) => [fs] | _ => [] end) c.
Lemma one_promise c x : promise_fields c = [x] -> SameFields c.
Proof.
  intros E i i' p fs fs' (txt & blk & I) (txt' & blk' & I').
  assert (G : forall i p fs txt blk, In (CX (XSay AtServer i txt (UFrame (FPromise p blk)) fs)) c -> fs = x).
  { intros j q g tx b J. assert (K : In g (promise_fields c)) by (apply in_flat_map; exists (CX (XSay AtServer j tx (UFrame (FPromise q b)) g)); split; [exact J|now left]). rewrite E in K. destruct K as [<-|[]]. reflexivity. }
  rewrite (G _ _ _ _ _ I), (G _ _ _ _ _ I'). reflexivity.
Qed.

Definition ssids (c : list cev) : list nat := flat_map (fun e => match e with CX (XSay AtServer s _ _ _) => [s] | _ => [] end) c.
Lemma said_sid c s : said AtServer s (xs c) <> [] -> In s (ssids c).
Proof.
  intros N. destruct (said AtServer s (xs c)) as [|x l] eqn:E; [now destruct N|]. assert (I : In x (said AtServer s (xs c))) by (rewrite E; now left).
  destruct (in_said3 _ _ _ _ I) as (fs & J). apply in_flat_map. exists (CX (XSay AtServer s (fst x) (snd x) fs)). split; [exact J|now left].
Qed.
Definition once_b (c : list cev) : bool := let l := nodup Nat.eq_dec (ssids c) in
  forallb (fun s => forallb (fun s' => if server_uni s && server_uni s' then match header_of (said AtServer s (xs c)), header_of (said AtServer s' (xs c)) with
    | Some p, Some p' => negb (p =? p') || (s =? s') | _, _ => true end else true) l) l.
Lemma once_ok c : once_b c = true -> OnceHeader c.
Proof.
  intros B s s' p [Us Hs] [Us' Hs']. unfold once_b in B. rewrite forallb_forall in B.
  assert (In1 : forall t q, header_of (said AtServer t (xs c)) = Some q -> In t (nodup Nat.eq_dec (ssids c))) by (intros t q Ht; apply nodup_In, said_sid; intros E; rewrite E in Ht; discriminate Ht).
  specialize (B s (In1 _ _ Hs)). rewrite forallb_forall in B. specialize (B s' (In1 _ _ Hs')). rewrite Us, Us', Hs, Hs', Nat.eqb_refl in B. cbn in B. now apply Nat.eqb_eq.
Qed.
(** Units compared, SETTINGS too ([SKH3PushEx.unit_eqb] gives up on it). *)
Definition pair_dec (x y : nat * nat) : {x = y} + {x <> y}. Proof. decide equality; apply Nat.eq_dec. Defined.
Definition unit_eqb2 (u v : unit3) : bool := match u, v with
  | UFrame (FSettings a), UFrame (FSettings b) => if list_eq_dec pair_dec a b then true else false
  | _, _ => SKH3PushEx.unit_eqb u v end.
Lemma unit_eqb2_eq u v : unit_eqb2 u v = true -> u = v.
Proof.
  intros H. destruct (SKH3PushEx.unit_eqb u v) eqn:E; [exact (SKH3PushEx.unit_eqb_eq _ _ E)|].
  destruct u as [a|[| | |pa| | | | |]| |]; destruct v as [b|[| | |pb| | | | |]| |]; cbn in H, E; try discriminate; try congruence.
  destruct (list_eq_dec pair_dec pa pb) as [->|]; [reflexivity|discriminate].
Qed.
Fixpoint prefix2 (l l' : list (bytes * unit3)) : bool := match l, l' with
  | [], _ => true | (a, u) :: r, (b, v) :: r' => bytes_eqb a b && unit_eqb2 u v && prefix2 r r' | _, _ => false end.
Lemma prefix2_ok l : forall l', prefix2 l l' = true -> exists z, l' = l ++ z.
Proof.
  induction l as [|[a u] l IH]; intros l' H; [exists l'; reflexivity|]. destruct l' as [|[b v] l']; [discriminate H|]. cbn [prefix2] in H. rewrite !andb_true_iff in H.
  destruct H as [[A U] P]. apply bytes_eqb_eq in A. apply unit_eqb2_eq in U. destruct (IH _ P) as (z & ->). subst. exists z. reflexivity.
Qed.
Definition sound2_b (past : list cev) (e : cev) : bool := match e with
  | CX (XRead w i _ _) => prefix2 (heard w i (xs (past ++ [e]))) (said (opposite w) i (xs (past ++ [e])))
  | _ => true end.
Lemma sound2_ok c : SKH3PushEx.allp sound2_b [] c = true -> Sound3 c.
Proof.
  intros H c1 c2 ->. revert c2 H. induction c1 as [|e c1 IH] using rev_ind; intros c2 H w i; [exists (said (opposite w) i (xs [])); reflexivity|].
  rewrite <- app_assoc in H. destruct (IH _ H w i) as (z & E). rewrite !xs_app, said_app, heard_app.
  destruct (SKH3PushEx.heard_one w i e) as [N|(txt & u & -> & N)].
  - rewrite N, app_nil_r, E, <- app_assoc. eauto.
  - apply SKH3PushEx.allp_at0 in H. cbn [sound2_b] in H. apply prefix2_ok in H as (z' & E'). rewrite !xs_app, said_app, heard_app in E'. rewrite N in E' |- *. exists z'. exact E'.
Qed.
Lemma fullc_run : CRun fullc (TRVia3Ex.state_ fullc).
Proof. apply TRVia3Ex.goes_. vm_compute. reflexivity. Qed.
(** The promised request is a valid GET, and it is what the QPACK section
    of the promise decodes to; the pushed response decodes to status 200. *)
Theorem full_fields : pushed_fs = FSH3Entry.ask_ FSH3Entry.get_ (B "/b") /\ decode_section (start 0) false (TRVia3Ex.sec_ 0 pr_blk) = Decoded pushed_fs /\
  decode_section (start 0) false (TRVia3Ex.sec_ 7 TRVia3Ex.blk_ok) = Decoded st200 /\ st200 = [(B ":status", B "200")].
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
Definition pushed_accepted := FSH3Entry.ask_right FSH3Entry.get_ (B "/b") (or_introl eq_refl) (or_intror eq_refl).

Theorem full3_all : QRun full3 (TRVia3Ex.state_ fullc) /\ qunder full3 = fullc /\
  (forall s pos n, (exists tu, QTake_at full3 s pos n tu) <-> Elig SKH3PushEx.told_b fullc s pos n) /\
  (exists tu, QTake_at full3 7 7 (TPush 0) tu) /\ (exists tu, QTake_at full3 0 19 (TReq 0) tu) /\
  (forall r, Serves3 r full3) /\ (forall r x y, full3 = x ++ y -> ~ QAstray r x) /\
  UsesAfter (Vetted3 ok_get) full3 /\ Known3 fullc 0 pushed_fs /\ Promise_said fullc 0 0 (Some pushed_fs) /\ SameFields fullc /\ OnceHeader fullc.
Proof.
  unfold full3. pose proof fullc_run as R. assert (L : x_live (TRVia3Ex.state_ fullc) AtClient = true) by (vm_compute; reflexivity).
  assert (A : AnswerAfter fullc) by (apply answer_ok; vm_compute; reflexivity). assert (P : PromiseBefore fullc) by (apply first_ok; vm_compute; reflexivity).
  assert (S : Sound3 fullc) by (apply sound2_ok; vm_compute; reflexivity). assert (H : HeaderFirst fullc) by (apply SKH3PushEx.header_ok; vm_compute; reflexivity).
  assert (Lb : forall c p, SKH3PushEx.told_b c p = true -> Told3 c p) by (intros c p; apply SKH3PushEx.told_b_iff).
  destruct (every_use3 SKH3PushEx.told_b (fun _ _ => true) fullc _ R L A S H Lb) as (Rt & Eu & Ex & B & Ua & _ & _).
  assert (Ex' : forall s pos n, (exists tu, QTake_at (record3 SKH3PushEx.told_b (fun _ _ => true) fullc) s pos n tu) <-> Elig SKH3PushEx.told_b fullc s pos n) by (intros s pos n; rewrite Ex; tauto).
  assert (Kn : Known3 fullc 0 pushed_fs).
  { exists 0, 1, pr_t, pr_blk, (TRVia3Ex.sec_ 0 pr_blk), None. split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
    unfold fullc. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. right. right. now left. }
  assert (V : forall r, Serves3 r (record3 SKH3PushEx.told_b (fun _ _ => true) fullc)) by (intros r; apply record3_serves; [exact A|intros _; exact P]).
  split; [exact Rt|]. split; [exact Eu|]. split; [exact Ex'|].
  split; [apply Ex'; split; [apply (proj1 (in_message_is _ _ 0)); vm_compute; reflexivity|split; [vm_compute; reflexivity|intros p E; injection E as <-; vm_compute; reflexivity]]|].
  split; [apply Ex'; split; [apply (proj1 (in_message_is _ _ 0)); vm_compute; reflexivity|split; [vm_compute; reflexivity|discriminate]]|].
  split; [exact V|]. split.
  - intros r. apply (serves3_safe r _ _ Rt); [unfold Joint3; rewrite Eu; exact (conj S H)|split; [exact B|intros _; exact (uses_weaker _ _ _ Lb Ua)]|exact (V r)].
  - split.
    + intros s pos p tu T. pose proof (Ua _ _ _ _ T) as Lp. apply take_in_record in T as [Q _]. cbn beta in Lp. rewrite Q in Lp |- *.
      assert (p = 0) as -> by (revert Lp; vm_compute; destruct p; [reflexivity|discriminate]). exists pushed_fs. split; [exact Kn|vm_compute; reflexivity].
    + split; [exact Kn|]. split; [exists pr_t, pr_blk; unfold fullc; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; now left|].
      split; [apply (one_promise _ (Some pushed_fs)); vm_compute; reflexivity|].
      apply once_ok. vm_compute. reflexivity.
Qed.

(** Without the push, it is a connection that conforms to FS, at every
    level and timing. *)
Theorem full0_conf v r : FSH3Conf.Conf v r FSH3Runs.plain full0.
Proof.
  apply FSH3Runs.plain_conf; [vm_compute; reflexivity|FSH3Runs.ends_play|].
  unfold FSH3Runs.fits. generalize (v AtClient); generalize (v AtServer). intros a b. destruct a, b, r; vm_compute; reflexivity.
Qed.
Theorem full0_strip : fullc = s1 ++ p1 ++ s2 ++ p2 ++ s3 ++ p3 ++ s4 /\ full0 = s1 ++ s2 ++ s3 ++ s4.
Proof. split; reflexivity. Qed.

(** ** A connection that conforms and has no such record (T87) *)
(** [FSH3Use.ahead_] conforms ([FSH3Use.ahead_conf]): the server answers
    on stream 0 after a frame of an unknown type and before any request.
    No record of it does the server's part.  That is of [Serves3], which
    asks [TimelyReq]: it is no desync.  SD 2.2 has a record of the same
    connection that is safe on every prefix ([SKH3Duty.ahead_split]), so
    the duty may ask more than safety needs (SK-Q7-F28). *)
Theorem ahead_no_record r : ~ exists rt st, qunder rt = FSH3Use.ahead_ /\ QRun rt st /\ Serves3 r rt.
Proof.
  intros (rt & st & E & R & V). pose proof (serves_answer _ _ _ R V) as A. rewrite E in A.
  assert (Hd : Heard_of 0 (FSH3Runs.greet ++ [FSH3Use.strange; CX (XArrive AtClient 0 2)])).
  { apply (A _ 0 TRVia3Ex.head_t (UFrame (FHeaders TRVia3Ex.blk_ok)) (Some st200) (skipn (len FSH3Runs.greet + 3) FSH3Use.ahead_)); [vm_compute; reflexivity|reflexivity|reflexivity]. }
  destruct Hd as (x & I & _). vm_compute in I. destruct I.
Qed.
