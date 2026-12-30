(** One direct connection, one initial field section per request.
    G10 erasure forgets application handoff and the reason for no source. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Abnf Grammar Response HFUri HFWebTarget
 HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
 HFH3ControlWire HFH3Control HFH3Transport HFHpackWire HFQpackTable
 HFQpackSection HFQpackWire HFQpackDecode HFXH3Free HFXBackH3 HFXH3Units
 HXMade3 HFYLocal.
From FvHttp Require HXMade3Ex.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Inductive act :=
| Net (x : xev)
| Pass (i : nat)
| Make (i : nat) (d : choice)
| Write (n i : nat) (txt : bytes) (f : frame) (fs : option (list field)).

Definition old_source s := match s with ForRequest i => Some i | _ => None end.
Definition erase := flat_map (fun e => match e with
 | Net x => [MConn (CX x)]
 | Pass _ => []
 | Make _ d => [MMake (old_source (source d))]
 | Write n i txt f fs => [MPut n (CX (XSay AtServer i txt (UFrame f) fs))]
 end).
Definition local := flat_map (fun e => match e with
 | Net (XArrive AtClient i n) => [Arrived i n]
 | Net (XRead AtServer i raw _) => [Read i raw]
 | Net (XDec AtServer (Deliver s fs _) _) => [DecodedHead (stream s) fs]
 | Pass i => [Handed i]
 | Make i d => [Decided i d]
 | _ => []
 end).
Definition run p env t := (exists s, MRun (erase t) s) /\ follows p env (local t).

Theorem actual p env a i d b :
  run p env (a ++ Make i d :: b) -> d = p env (local a) i.
Proof.
  intros [_ F]. apply (F _ _ _ (local b)). unfold local. now rewrite flat_map_app.
Qed.
Theorem two_runs p env a a' i d d' b b' :
  run p env (a ++ Make i d :: b) -> run p env (a' ++ Make i d' :: b') ->
  local a = local a' -> d = d'.
Proof.
  intros R S E. rewrite (actual _ _ _ _ _ _ R), (actual _ _ _ _ _ _ S), E. reflexivity.
Qed.

Definition post := B "POST".
Definition req := [(method_name,post); (HFH3Fields.scheme_name,s_https);
                   (authority_name,B "a"); (path_name,B "/")].
Definition qb := [x00;x00;xd4;xd7;x50;x01;x61;xc1].
Definition qt := [x01;x08] ++ qb.
Definition head503 := [(status_name,B "503")].
Definition rb := [x00;x00;xdc].
Definition rt := [x01;x03] ++ rb.
Definition dt x := [x00;x01;x].
Definition section_of i b := parse_section unlimited (start 0) i b.
Definition unpack i b :=
  match section_of i b with
  | Some s => match decode_section (start 0) false s with
              | Decoded fs => Some fs | _ => None end
  | None => None end.

Example wire :
 read_unit unlimited (kind0 0) qt = Some (UFrame (FHeaders qb),[]) /\
 unpack 0 qb = Some req /\
 read_unit unlimited (kind0 0) rt = Some (UFrame (FHeaders rb),[]) /\
 unpack 0 rb = Some head503 /\
 forall x, read_unit unlimited (kind0 0) (dt x) = Some (UFrame (FData [x]),[]).
Proof. repeat split; reflexivity. Qed.

Lemma req_valid x : generated_request unextended no_hop no_extra post req [[x]] None.
Proof.
  split; [|left; reflexivity]. split; [split|split; [exact I|split; [discriminate|left; reflexivity]]].
  - exists req, []. split; [reflexivity|]. split; [|constructor].
    unfold req. repeat (apply Forall_cons; [split; [reflexivity|];
      split; [reflexivity|]; split; [discriminate|]; left;
      cbn [fst allowed_control In]; auto 6 |]). constructor.
  - split; [reflexivity|]. right. exists s_https, (B "/"), (Some (B "a")), None.
    do 4 (split; [reflexivity|]). split; [discriminate|].
    split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|].
    left. split; [right; reflexivity|].
    split; [left; apply matchb_spec; reflexivity|].
    split; [apply matchb_spec; reflexivity|].
    split; [exact I|]. unfold h3_required. cbn [agreement]. intuition discriminate.
Qed.

Lemma status503 : response_control head503 503.
Proof.
  exists (B "503"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
  split; [reflexivity|]. lia.
Qed.
Lemma valid503 : generated_final unextended no_hop post 0 head503 [[x61];[x62]] None.
Proof.
  assert (N : ~ no_content post 503) by (unfold no_content; intuition (discriminate || lia)).
  split.
  - exists 503. split.
    + split; [|exact status503]. exists head503, []. split; [reflexivity|].
      split; [|constructor]. constructor; [|constructor]. split; [reflexivity|].
      split; [reflexivity|]. split; [discriminate|]. left. reflexivity.
    + split; [lia|]. split; [exact I|]. split; [intros _; reflexivity|]. right.
      split; [intros [E _]; discriminate|]. right. split; [exact N|left; reflexivity].
  - intros st C. rewrite (status_unique _ _ _ C status503).
    split; [split; [reflexivity|intros _; left; reflexivity]|].
    split; [intros _; discriminate|]. split; [contradiction|intros _ _; left; reflexivity].
Qed.

Definition send i := Net (XSay AtClient i qt (UFrame (FHeaders qb)) (Some req)).
Definition arrive i := Net (XArrive AtClient i 10).
Definition take i := Net (XRead AtServer i qt (UFrame (FHeaders qb))).
Definition decoded i := match section_of i qb with
  | Some s => [Net (XDec AtServer (Deliver s req None) 0)]
  | None => [] end.
Definition ready i := [send i; arrive i; take i] ++ decoded i.
Definition request_prefix := ready 4 ++ ready 0.
Definition fixed := Env 7 true 0.
Definition deny src := Choose src 503 head503 [[x61];[x62]] Reject.
Definition route (src : origin) : policy := fun env h i =>
  if existsb (fun o => match o with Handed j => i =? j | _ => false end) h
  then Choose (ForRequest i) 200 [(status_name,B "200")] [] (ApplyTo i)
  else deny src.
Definition writes := [Write 0 0 rt (FHeaders rb) (Some head503);
  Write 0 0 (dt x61) (FData [x61]) None;
  Write 0 0 (dt x62) (FData [x62]) None; Net (XFin AtServer 0)].
Definition receive := [Net (XArrive AtServer 0 11);
  Net (XRead AtClient 0 rt (UFrame (FHeaders rb)))] ++
  (match section_of 0 rb with
   | Some s => [Net (XDec AtClient (Deliver s head503 None) 0)]
   | None => [] end) ++
  [Net (XRead AtClient 0 (dt x61) (UFrame (FData [x61])));
   Net (XRead AtClient 0 (dt x62) (UFrame (FData [x62])))].
Definition rest x := [Net (XSay AtClient 0 (dt x) (UFrame (FData [x])) None);
  Net (XFin AtClient 0)].
Definition trace src x := request_prefix ++ Make 0 (deny src) :: writes ++ receive ++ rest x.

Lemma only_decision (a b : list observation) i d (p : policy) env :
  (forall j c, ~ In (Decided j c) a) ->
  (forall j c, ~ In (Decided j c) b) ->
  d = p env a i -> follows p env (a ++ Decided i d :: b).
Proof.
  intros A B E l j c r H.
  destruct (Nat.lt_trichotomy (length l) (length a)) as [L|[L|L]].
  - exfalso. apply (A j c). apply nth_error_In with (n:=length l).
    pose proof (f_equal (fun t => nth_error t (length l)) H) as X.
    cbn beta in X. rewrite nth_error_app1, nth_error_app2, Nat.sub_diag in X by lia. exact X.
  - assert (a = l) by (apply (f_equal (firstn (length a))) in H; rewrite !firstn_app, L, !firstn_all, !Nat.sub_diag, !app_nil_r in H; rewrite <- L, firstn_all in H; exact H). subst l. apply app_inv_head in H. now injection H as <- <- _.
  - exfalso. apply (B j c). apply nth_error_In with (n:=length l - S (length a)).
    pose proof (f_equal (fun t => nth_error t (length l)) H) as X.
    cbn beta in X. rewrite !nth_error_app2, Nat.sub_diag in X by lia.
    replace (length l - length a) with (S (length l - S (length a))) in X by lia. exact X.
Qed.

Definition routes src := src = ForRequest 0 \/ src = ForRequest 4 \/ src = Connection Overload.
Ltac transport_run :=
  eexists; refine (HXMade3Ex.mgo_run _ [] ist0 _ MR_here _); vm_compute; reflexivity.

Theorem reachable src x : routes src -> run (route src) fixed (trace src x).
Proof.
  intros S. split.
  - destruct S as [->|[->| ->]]; transport_run.
  - unfold trace, local. rewrite flat_map_app.
    apply only_decision with (b:=[]); [|intros j c H; exact H|reflexivity].
    intros j c H. vm_compute in H. intuition discriminate.
Qed.

Definition message := [Headers head503; Data [x61]; Data [x62]].
Theorem paired x :
  exchange unextended no_hop no_extra 0 0 [Headers req;Data [x]] message post.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exists req, [[x]], None. split; [reflexivity|exact (proj1 (req_valid x))].
  - exists [], head503, [[x61];[x62]]. left. split; [reflexivity|].
    split; [constructor|exact (proj1 valid503)].
Qed.

From FvHttp Require Import HFXH3Plays HFXH3JointEx.
Definition events t := xs (under (erase t)).
Definition plays t :=
  (exists o, Out unlimited unlimited 0 0 AtClient t o) /\
  (exists i, In_ unlimited unlimited 0 0 AtServer t i) /\
  (exists o, Out unlimited unlimited 0 0 AtServer t o) /\
  (exists i, In_ unlimited unlimited 0 0 AtClient t i).

Ltac check_plays t :=
  let l := eval vm_compute in t in
  change (plays (snocs [] l)); unfold plays; repeat split; eexists;
  cbv beta iota fix delta [snocs]; first [outw | inr].

Theorem compression src x : plays (events (trace src x)).
Proof. check_plays (events (trace src x)). Qed.

(** Read the G10 labels, including their order, from the actual output. *)
Definition tagged i := flat_map (fun e => match e with
  | MPut n (CX (XSay AtServer j _ (UFrame f) fs)) =>
    if i =? j then [(n,match f,fs with
      | FHeaders _,Some h => Headers h
      | FData b,None => Data b
      | _,_ => InvalidPlacement end)] else []
  | _ => [] end).
Definition decisions := flat_map (fun e => match e with
  | Make i d => [(i,d)] | _ => [] end).
Definition group (n : nat) d tr :=
  map (fun e => (n,e)) (Headers (fields d) :: map Data (pieces d) ++
    match tr with Some h => [Headers h] | None => [] end).
Definition bound t i n d tr :=
  nth_error (decisions t) n = Some (i,d) /\
  response_control (fields d) (status d) /\
  filter (fun ne => fst ne =? n) (tagged i (erase t)) = group n d tr.

Theorem group_identity n d tr k e :
  In (k,e) (group n d tr) -> k = n.
Proof. intros H. apply in_map_iff in H as (x & E & _). now injection E. Qed.

Theorem binding_stays t i n d u :
  nth_error (decisions t) n = Some (i,d) ->
  nth_error (decisions (t ++ u)) n = Some (i,d) /\
  nth_error (makes (erase (t ++ u))) n = Some (old_source (source d)).
Proof.
  assert (P : forall l, makes (erase l) =
      map (fun q => old_source (source (snd q))) (decisions l)).
  { induction l as [|e l IH]; [reflexivity|]. destruct e; simpl in *; now rewrite IH. }
  intros H. rewrite P, nth_error_map. unfold decisions. rewrite flat_map_app.
  rewrite (nth_kept _ _ _ _ H). auto.
Qed.

Definition own := ForRequest 0.
Definition other := ForRequest 4.
Theorem positions src x :
  bound (trace src x) 0 0 (deny src) None /\
  map snd (tagged 0 (erase (trace src x))) = message /\
  heard AtClient 0 (events (trace src x)) = said AtServer 0 (events (trace src x)) /\
  (forall a, In a [0;5;8] -> Source_of (erase (trace src x)) 0 a (old_source src)).
Proof.
  split; [split; [reflexivity|split; [exact status503|reflexivity]]|].
  split; [reflexivity|]. split; [reflexivity|].
  intros a [<-|[<-|[<-|[]]]]; exists 0; split; try reflexivity.
  - exists (firstn 9 (erase (trace src x))), rt, (UFrame (FHeaders rb)),
      (Some head503), (skipn 10 (erase (trace src x))). split; reflexivity.
  - exists (firstn 10 (erase (trace src x))), (dt x61), (UFrame (FData [x61])),
      None, (skipn 11 (erase (trace src x))). split; reflexivity.
  - exists (firstn 11 (erase (trace src x))), (dt x62), (UFrame (FData [x62])),
      None, (skipn 12 (erase (trace src x))). split; reflexivity.
Qed.

Theorem contrast x :
  run (route own) fixed (trace own x) /\ run (route other) fixed (trace other x) /\
  events (trace own x) = events (trace other x) /\
  Source_of (erase (trace own x)) 0 5 (Some 0) /\
  Source_of (erase (trace other x)) 0 5 (Some 4) /\
  ~ Own_stream (erase (trace other x)).
Proof.
  pose proof (proj2 (proj2 (proj2 (positions other x))) 5 (or_intror (or_introl eq_refl))) as D.
  split; [apply reachable; left; reflexivity|]. split; [apply reachable; right; left; reflexivity|].
  split; [reflexivity|]. split.
  - exact (proj2 (proj2 (proj2 (positions own x))) 5 (or_intror (or_introl eq_refl))).
  - split; [exact D|]. intros O. specialize (O _ _ _ D). discriminate.
Qed.

Definition finished t := In (XFin AtServer 0) (events t).
Definition early_at p t k d :=
  early (independent_at p fixed (local t) k 0 d)
    False (In (XStop AtServer 0) (events t)) True (finished t) NoError False.

Lemma early_rule p t k d : run p fixed t -> at_step (local t) k 0 d ->
  finished t -> ~ In (XStop AtServer 0) (events t) -> early_at p t k d.
Proof.
  intros [_ F] A C N. split; [exact (proj1 (lifecycle _ _ _ _ _ _ F A _ C))|contradiction].
Qed.

Theorem early_answer src x : routes src ->
  early_at (route src) (trace src x) 6 (deny src) /\
  resource_ok (local request_prefix) (deny src) /\
  ~ In (XFin AtClient 0) (events (request_prefix ++ Make 0 (deny src) :: writes)).
Proof.
  intros H. split.
  - apply early_rule; [now apply reachable|reflexivity|unfold finished; vm_compute; tauto|
      vm_compute; intuition discriminate].
  - split; [exact I|vm_compute; intuition discriminate].
Qed.

Theorem continuations :
  run (route own) fixed (trace own x61) /\ run (route own) fixed (trace own x62) /\
  firstn 9 (trace own x61) = firstn 9 (trace own x62) /\
  octets (said AtClient 0 (events (trace own x61))) <>
  octets (said AtClient 0 (events (trace own x62))) /\
  independent_at (route own) fixed (local (trace own x61)) 6 0 (deny own).
Proof.
  split; [apply reachable; now left|]. split; [apply reachable; now left|].
  split; [reflexivity|]. split; [discriminate|].
  exact (proj1 (proj1 (proj1 (early_answer own x61 (or_introl eq_refl))) I)).
Qed.

Definition zero := ready 4 ++ Make 0 (deny (Connection Overload)) :: writes.
Definition zpolicy := route (Connection Overload).
Theorem zero_cases :
  run zpolicy fixed zero /\ plays (events zero) /\
  early_at zpolicy zero 3 (deny (Connection Overload)) /\
  eligible OpenStream (local (ready 4)) 0 /\
  ~ eligible RequireInput (local (ready 4)) 0 /\
  bound zero 0 0 (deny (Connection Overload)) None /\
  accepted unextended no_hop no_extra (Reply post) (map snd (tagged 0 (erase zero))).
Proof.
  assert (R : run zpolicy fixed zero).
  { split; [transport_run|]. unfold zero, local. rewrite flat_map_app.
    apply only_decision with (b:=[]); [|intros j c H; exact H|reflexivity].
    intros j c H. vm_compute in H. intuition discriminate. }
  split; [exact R|]. split; [check_plays (events zero)|].
  split; [apply early_rule; [exact R|reflexivity|unfold finished; vm_compute; tauto|
    vm_compute; intuition discriminate]|].
  split.
  - split; [exact (implicit_open [] 1 0 (Nat.le_0_l _) ltac:(vm_compute; reflexivity))|exact I].
  - split; [intros [_ [n H]]; vm_compute in H; intuition discriminate|].
    split; [split; [reflexivity|split; [exact status503|reflexivity]]|].
    exact (proj2 (proj2 (proj2 (paired x61)))).
Qed.

Definition ok := Choose own 200 [(status_name,B "200")] [] (ApplyTo 0).
Definition ok_writes := [Write 0 0 [x01;x03;x00;x00;xd9]
  (FHeaders [x00;x00;xd9]) (Some (fields ok)); Net (XFin AtServer 0)].
Definition processing a := a ++ Make 0 ok :: ok_writes.
Definition premature : policy := fun _ _ _ => ok.
Theorem processing_cases :
  run (route own) fixed (processing (request_prefix ++ [Pass 0])) /\
  resource_ok (local (request_prefix ++ [Pass 0])) ok /\
  route own fixed (local request_prefix) 0 <> route own fixed (local (request_prefix ++ [Pass 0])) 0 /\
  run premature fixed (processing [send 0; Net (XArrive AtClient 0 1)]) /\
  ~ resource_ok (local [send 0; Net (XArrive AtClient 0 1)]) ok.
Proof.
  split.
  - split; [transport_run|]. unfold processing, local. rewrite flat_map_app.
    apply only_decision with (b:=[]); [|intros j c H; exact H|reflexivity].
    intros j c H. vm_compute in H. intuition discriminate.
  - split; [exists req; vm_compute; tauto|]. split; [discriminate|]. split.
    + split; [transport_run|]. unfold processing, local. rewrite flat_map_app.
      apply only_decision with (b:=[]); [|intros j c H; exact H|reflexivity].
      intros j c H. vm_compute in H. intuition discriminate.
    + intros [fs H]. vm_compute in H. intuition discriminate.
Qed.

(** Two equal 103s, then a 503 with two pieces and an empty trailer. *)
Definition hints := [(status_name,B "103")].
Definition hint := Choose own 103 hints [] Reject.
Definition interim n := [Make 0 hint;
  Write n 0 [x01;x03;x00;x00;xd8] (FHeaders [x00;x00;xd8]) (Some hints)].
Definition sequence := request_prefix ++ interim 0 ++ interim 1 ++
  [Make 0 (deny own); Write 2 0 rt (FHeaders rb) (Some head503);
   Write 2 0 (dt x61) (FData [x61]) None; Write 2 0 (dt x62) (FData [x62]) None;
   Write 2 0 [x01;x02;x00;x00] (FHeaders [x00;x00]) (Some []);
   Net (XFin AtServer 0)].
Lemma hint_valid : interim_message unextended no_hop hints /\ response_control hints 103.
Proof.
  assert (C : response_control hints 103).
  { exists (B "103"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
    split; [reflexivity|]. lia. }
  split; [|exact C]. exists 103. split; [split; [|exact C]|lia].
  exists hints, []. split; [reflexivity|]. split; [|constructor].
  constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|].
  split; [discriminate|]. left. reflexivity.
Qed.

Theorem distinct_groups :
  (exists s, MRun (erase sequence) s) /\ plays (events sequence) /\
  bound sequence 0 0 hint None /\ bound sequence 0 1 hint None /\
  bound sequence 0 2 (deny own) (Some []) /\
  accepted unextended no_hop no_extra (Reply post) (map snd (tagged 0 (erase sequence))).
Proof.
  split; [transport_run|]. split; [check_plays (events sequence)|].
  do 2 (split; [split; [reflexivity|split; [exact (proj2 hint_valid)|reflexivity]]|]).
  split; [split; [reflexivity|split; [exact status503|reflexivity]]|].
  exists [hints;hints],head503,[[x61];[x62]]. right. exists [].
  split; [reflexivity|]. split; [repeat constructor; exact (proj1 hint_valid)|].
  destruct (proj1 valid503) as (st & [L C] & G & _ & _ & F).
  pose proof (status_unique _ _ _ C status503). subst st. exists 503.
  split; [exact (conj L C)|]. split; [lia|]. split.
  - exists [], []. repeat constructor.
  - split; [unfold valid_end; lia|]. destruct F as [[[E _] _]|F]; [discriminate|now right].
Qed.

(** Two schedulers use the first and last decoded request, respectively.
    Neither takes the desired source or response as an input. *)
Definition decoded_ids := flat_map (fun o => match o with
  | DecodedHead i _ => [i] | _ => [] end).
Definition scheduling (oldest : bool) : policy := fun env h i =>
  let ids := decoded_ids h in
  match (if oldest then ids else rev ids) with
  | j :: _ => route (ForRequest j) env h i
  | [] => deny (Connection Overload)
  end.

Lemma scheduled oldest x :
  run (scheduling oldest) fixed (trace (if oldest then other else own) x).
Proof.
  split.
  - assert (R : routes (if oldest then other else own)) by (destruct oldest; unfold routes; auto). exact (proj1 (reachable _ x R)).
  - unfold trace, local. rewrite flat_map_app. apply only_decision with (b:=[]);
      [|intros j c H; exact H|destruct oldest; reflexivity].
    intros j c H. vm_compute in H. intuition discriminate.
Qed.

Theorem independent_wrong x :
  independent_at (scheduling true) fixed (local (trace other x)) 6 0 (deny other) /\
  ~ Own_stream (erase (trace other x)).
Proof.
  split; [|exact (proj2 (proj2 (proj2 (proj2 (proj2 (contrast x))))))].
  intros h k d G B E.
  exact (suffix_independent _ _ _ _ 6 k 0 (deny other) d (proj2 (scheduled true x)) G ltac:(reflexivity) B E).
Qed.

(** A partial observation has no corresponding G10 source until a decision
    is known. Only project known origins to G10's binary source type. *)
Definition lookup t n :=
  match nth_error (decisions t) n with
  | Some (_,d) => source d | None => UnknownOrigin end.
Theorem lookup_stays t n u : lookup t n <> UnknownOrigin ->
  lookup (t ++ u) n = lookup t n /\
  nth_error (makes (erase (t ++ u))) n = Some (old_source (lookup t n)).
Proof.
  unfold lookup. destruct (nth_error (decisions t) n) as [[i d]|] eqn:E; [|contradiction].
  intros _. destruct (binding_stays _ _ _ _ u E) as [H J]. now rewrite H.
Qed.
Example unknown_before : lookup (ready 4) 0 = UnknownOrigin /\
  lookup zero 0 = Connection Overload.
Proof. split; reflexivity. Qed.

(** One generated body's cuts need not coincide with DATA boundaries. *)
Definition realizes t i n d :=
  nth_error (decisions t) n = Some (i,d) /\
  exists bs, concat bs = concat (pieces d) /\
    filter (fun ne => fst ne =? n) (tagged i (erase t)) =
      map (fun e => (n,e)) (Headers (fields d) :: map Data bs).
Definition joined := request_prefix ++ Make 0 (deny own) ::
  [Write 0 0 rt (FHeaders rb) (Some head503);
   Write 0 0 [x00;x02;x61;x62] (FData [x61;x62]) None; Net (XFin AtServer 0)].
Theorem recut :
  run (route own) fixed joined /\ plays (events joined) /\
  realizes joined 0 0 (deny own) /\ realizes (trace own x61) 0 0 (deny own).
Proof.
  split.
  - split; [transport_run|]. unfold joined, local. rewrite flat_map_app.
    apply only_decision with (b:=[]); [|intros j c H; exact H|reflexivity].
    intros j c H. vm_compute in H. intuition discriminate.
  - split; [check_plays (events joined)|]. split; split; try reflexivity.
    + exists [[x61;x62]]. split; reflexivity.
    + exists [[x61];[x62]]. split; reflexivity.
Qed.

Lemma locate t n i d : nth_error (decisions t) n = Some (i,d) ->
  exists a b, t = a ++ Make i d :: b /\ length (decisions a) = n.
Proof.
  revert n. induction t as [|e t IH]; intros n N.
  - destruct n; discriminate.
  - destruct e as [x|j|j c|k j txt f fs]; simpl in N.
    + destruct (IH _ N) as (a & b & -> & E). exists (Net x :: a), b. auto.
    + destruct (IH _ N) as (a & b & -> & E). exists (Pass j :: a), b. auto.
    + destruct n as [|n].
      * injection N as -> ->. exists [], t. auto.
      * destruct (IH _ N) as (a & b & -> & E). exists (Make j c :: a), b.
        split; [reflexivity|simpl; now rewrite E].
    + destruct (IH _ N) as (a & b & -> & E). exists (Write k j txt f fs :: a), b. auto.
Qed.

(** The G10 frame index picks out a real decision even on a bad route.
    The output stream i need not equal the intended destination j. *)
Theorem from_frame p env t i a n :
  run p env t -> Frame_of (erase t) i a n ->
  exists l r j d, t = l ++ Make j d :: r /\ length (decisions l) = n /\
    d = p env (local l) j /\ lookup t n = source d.
Proof.
  intros R [pre F]. destruct R as [[s M] P].
  destruct (made_before _ _ _ _ _ _ M F) as (src & _ & H).
  assert (L : length (makes (erase t)) = length (decisions t)).
  { clear -t. induction t as [|e t IH]; [reflexivity|]. destruct e; simpl in *; auto. }
  assert (N : nth_error (decisions t) n <> None).
  { apply nth_error_Some. rewrite <- L. apply nth_error_Some. congruence. }
  destruct (nth_error (decisions t) n) as [[j d]|] eqn:D; [|contradiction].
  destruct (locate _ _ _ _ D) as (l & r & E & K).
  exists l,r,j,d. split; [exact E|]. split; [exact K|]. split.
  - subst t. eapply actual. split; [eauto|exact P].
  - unfold lookup. now rewrite D.
Qed.
