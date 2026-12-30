(** Ordered receive queues. The first queue has arrived, the second has
    been prefetched. A third holds decoded data awaiting consumption.
    Consumption can put data into a fourth queue for the application. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFContext HFOctets HFGiven HFSend HFYUpload.
Import ListNotations.

Inductive phase := Free | Active (s : slot) (l : list event) | Sealed (s : slot) (l : list event).
Inductive reception :=
| Arrive (x : bytes) | Fetch (x : bytes)
| Assign (s : slot) | Decode (s : slot) (w d : bytes)
| Last (s : slot) (w : bytes) (tr : list field)
| Consume (s : slot) (d : bytes) | Give (s : slot) (d : bytes)
| Discard (s : slot) (d : bytes) | Reply (s : slot) (code : nat)
| Commit (s : slot) | Close.
Definition belongs p s := match p with Free => False | Active q _ | Sealed q _ => s = q end.
Definition incoming e := match e with Arrive x => x | _ => [] end.
Definition fetched e := match e with Fetch x => x | _ => [] end.
Definition charge e := match e with
  | Assign s => raw_head s | Decode _ w _ | Last _ w _ => w | _ => [] end.
Definition content e := match e with Decode _ _ d => d | _ => [] end.
Definition consumed e := match e with Consume _ d => d | _ => [] end.
Definition settled e := match e with Give _ d | Discard _ d => d | _ => [] end.

(** A step can only remove a prefix of the corresponding queue.
    No close constructor appears here. Close is terminal in history. *)
Inductive path (c : nat) : list reception -> nat -> phase -> bytes -> bytes -> bytes -> bytes -> Prop :=
| Fresh : path c [] 0 Free [] [] [] []
| Network t n p a b d u x : path c t n p a b d u ->
    path c (t ++ [Arrive x]) n p (a ++ x) b d u
| Prefetch t n p a b d u x : path c t n p (x ++ a) b d u ->
    path c (t ++ [Fetch x]) n p a (b ++ x) d u
| Start t n a b s : path c t n Free a (raw_head s ++ b) [] [] ->
    connection s = c -> ordinal s = n -> live s [] ->
    path c (t ++ [Assign s]) n (Active s []) a b [] []
| Block t n a b d u s l w v : path c t n (Active s l) a (w ++ b) d u ->
    live s (l ++ [Emit w v]) ->
    path c (t ++ [Decode s w v]) n (Active s (l ++ [Emit w v])) a b (d ++ v) u
| EndBody t n a b d u s l w tr : path c t n (Active s l) a (w ++ b) d u ->
    Ends (kind_of s) (snd (header s)) (body l) w tr ->
    path c (t ++ [Last s w tr]) n (Sealed s (l ++ [Finish w tr])) a b d u
| Use t n p a b d u s v : path c t n p a b (v ++ d) u -> belongs p s ->
    path c (t ++ [Consume s v]) n p a b d (u ++ v)
| Application t n p a b d u s v : path c t n p a b d (v ++ u) -> belongs p s ->
    path c (t ++ [Give s v]) n p a b d u
| Drop t n p a b d u s v : path c t n p a b d (v ++ u) -> belongs p s ->
    path c (t ++ [Discard s v]) n p a b d u
| Early t n a b d u s l code : path c t n (Active s l) a b d u ->
    path c (t ++ [Reply s code]) n (Active s l) a b d u
| Submit t n a b s l : path c t n (Sealed s l) a b [] [] ->
    path c (t ++ [Commit s]) (S n) Free a b [] [].

Definition open_at c t := exists n p a b d u, path c t n p a b d u.
Definition history c t := open_at c t \/ exists l, t = l ++ [Close] /\ open_at c l.
Theorem balance c t n p a b d u : path c t n p a b d u ->
  flat_map incoming t = flat_map fetched t ++ a /\
  flat_map fetched t = flat_map charge t ++ b /\
  flat_map content t = flat_map consumed t ++ d /\
  flat_map consumed t = flat_map settled t ++ u.
Proof.
  induction 1; [repeat split|..];
    destruct IHpath as (A & B & D & U);
    rewrite !flat_map_app; cbn [flat_map incoming fetched charge content consumed settled];
    rewrite ?app_nil_r, ?A, ?B, ?D, ?U, ?app_assoc; rewrite ?app_nil_r; repeat split; congruence.
Qed.

Definition interval (f : reception -> bytes) t e :=
  (length (flat_map f t), length (flat_map f t) + length (f e)).
Theorem separated f a e middle e' :
  snd (interval f a e) <= fst (interval f (a ++ e :: middle) e').
Proof.
  unfold interval. cbn [fst snd]. rewrite flat_map_app, length_app.
  cbn [flat_map]. rewrite length_app. lia.
Qed.
Theorem interval_stable f a e tail :
  firstn (length a) (a ++ e :: tail) = a /\
  firstn (length (f e)) (skipn (fst (interval f a e)) (flat_map f (a ++ e :: tail))) = f e.
Proof.
  unfold interval. cbn [fst]. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
  rewrite flat_map_app, skipn_app, skipn_all, Nat.sub_diag. cbn [flat_map app skipn].
  now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
Qed.

Lemma no_close c t n p a b d u : path c t n p a b d u -> ~ In Close t.
Proof.
  induction 1; [auto|..]; rewrite in_app_iff; cbn; intuition discriminate.
Qed.
Theorem closed c a b : history c (a ++ Close :: b) -> b = [].
Proof.
  intros [H|[l [E H]]]; destruct H as (n & p & x & y & d & u & R);
    pose proof (no_close _ _ _ _ _ _ _ _ R) as N.
  - exfalso. apply N. apply in_or_app. right. now left.
  - destruct b as [|e b] using rev_ind; [reflexivity|].
    change (a ++ (Close :: b) ++ [e] = l ++ [Close]) in E. rewrite app_assoc in E.
    apply app_inj_tail in E as [<- _]. exfalso. apply N. apply in_or_app. right. now left.
Qed.

Definition completions := flat_map (fun e => match e with Commit s => [s] | _ => [] end).
Definition headers := flat_map (fun e => match e with Assign s => [s] | _ => [] end).
Definition current p := match p with Free => [] | Active s _ | Sealed s _ => [s] end.
Definition complete s l :=
  exists t w tr, l = t ++ [Finish w tr] /\
    exists k, ReqOctets strict (written s l) (materialize s t tr) k.
Definition pending p := match p with
 | Free => True | Active s l => live s l | Sealed s l => complete s l end.
Definition archive (t : list reception) :=
  forall s, In s (completions t) -> exists l, complete s l /\
    exists left right, flat_map charge t = left ++ written s l ++ right.
Definition charged p := match p with
 | Free => [] | Active s l | Sealed s l => written s l end.
Theorem ledger c t n p a b d u : path c t n p a b d u ->
  headers t = completions t ++ current p /\
  length (completions t) = n /\ pending p /\
  (exists prefix, flat_map charge t = prefix ++ charged p) /\ archive t.
Proof.
  induction 1.
  1: repeat split; [exists [];reflexivity|intros s []].
  all: destruct IHpath as (A & B & D & (pre & W) & Z);
    unfold headers,completions in *; rewrite !flat_map_app;
    cbn [flat_map charge current pending charged]; rewrite ?app_nil_r;
    try rewrite length_app; cbn [length]; rewrite ?B;
    split; [now rewrite A, ?app_nil_r|]; split; [lia|]; split.
  all: try assumption.
  all: try exact I. all: try solve [unfold complete; exists l,w,tr; split; [reflexivity|]; now apply complete_wire].
  all: split.
  all: try solve [eexists; exact W | exists pre; rewrite W; unfold charged, written;
    rewrite ?flat_map_app; cbn [flat_map raw]; rewrite ?app_nil_r, ?app_assoc; reflexivity |
    exists (flat_map charge t); now rewrite app_nil_r].
  all: unfold archive,completions in *; rewrite flat_map_app;
    cbn [flat_map]; rewrite ?app_nil_r; intros q I;
    try (apply in_app_or in I as [I|[<-|[]]]).
  all: try solve [destruct (Z q I) as (l0 & C & left0 & right0 & E); exists l0;
    split; [exact C|]; exists left0; rewrite flat_map_app, E; rewrite <- !app_assoc; eauto].
  all: exists l; split; [exact D|]; exists pre,[]; rewrite flat_map_app;
    cbn [flat_map charge]; rewrite !app_nil_r; exact W.
Qed.

Lemma earlier c t u : open_at c (t ++ u) -> open_at c t.
Proof.
  induction u as [|e u IH] using rev_ind; [now rewrite app_nil_r|].
  rewrite app_assoc. intros (n & p & a & b & d & v & R). apply IH.
  inversion R; subst; [destruct (t ++ u); discriminate|..];
    match goal with H : _ ++ [_] = _ ++ [_] |- _ =>
      apply app_inj_tail in H as [E _]; rewrite <- E; unfold open_at; eauto 8 end.
Qed.
Theorem before_next c t s u :
  open_at c (t ++ Assign s :: u) ->
  headers t = completions t /\ length (completions t) = ordinal s /\
  archive t /\ flat_map content t = flat_map settled t.
Proof.
  change (Assign s :: u) with ([Assign s] ++ u). rewrite app_assoc.
  intros R. destruct (earlier _ _ _ R) as (n & p & a & b & d & v & P).
  inversion P; subst; [destruct t; discriminate|..];
    match goal with H : _ ++ [_] = _ ++ [_] |- _ =>
      apply app_inj_tail in H as [E X]; try discriminate end.
  injection X as ->. subst. match goal with L : path _ _ _ Free _ _ [] [] |- _ =>
    destruct (ledger _ _ _ _ _ _ _ _ L) as (A & B & _ & _ & Z);
    destruct (balance _ _ _ _ _ _ _ _ L) as (_ & _ & D & U);
    cbn [current] in A; rewrite app_nil_r in A,D,U; repeat split; auto; congruence end.
Qed.

Definition head := raw_head counted.
Definition first := [Arrive (head ++ [x61]); Fetch (head ++ [x61]); Assign counted;
  Decode counted [x61] [x61]; Consume counted [x61]; Give counted [x61]; Reply counted 200].
Definition again := Slot 0 1 (header counted) head.
Definition drain := [Arrive ([x62] ++ head); Fetch ([x62] ++ head);
  Decode counted [x62] [x62]; Consume counted [x62]; Discard counted [x62];
  Last counted [] []; Commit counted; Assign again].
Lemma start_ok : live counted [].
Proof. pose proof first_byte as R. inversion R; subst. match goal with H : ?t ++ [_] = _ |- _ => destruct t; [assumption|destruct t;discriminate] end. Qed.
Lemma waiting : path 0 first 0 (Active counted one) [] [] [] [].
Proof.
  unfold first,one. apply (Early _ (firstn 6 first)).
  apply (Application _ (firstn 5 first)); [|reflexivity].
  apply (Use _ (firstn 4 first) _ _ _ _ _ []); [|reflexivity].
  apply (Block _ (firstn 3 first) _ _ _ [] _ _ []); [|exact first_byte].
  apply (Start _ (firstn 2 first)); [|reflexivity|reflexivity|exact start_ok].
  apply (Prefetch _ (firstn 1 first) _ _ _ []).
  change (path 0 ([] ++ [Arrive (head ++ [x61])]) 0 Free ([] ++ head ++ [x61]) [] [] []).
  apply Network, Fresh.
Qed.

Lemma reused : path 0 (first ++ drain) 1 (Active again []) [] [] [] [].
Proof.
  apply (Start _ (first ++ firstn 7 drain)); [|reflexivity|reflexivity|].
  2: { apply Begin. exact (live_sent _ _ start_ok) || inversion start_ok; assumption. }
  apply (Submit _ (first ++ firstn 6 drain) _ _ _ counted (one ++ next x62)).
  apply (EndBody _ (first ++ firstn 5 drain) _ _ _ _ _ _ (one ++ [Emit [x62] [x62]]) [] []).
  2: { change (Ends KCount (snd (header counted)) [x61;x62] [] []).
       constructor. exact two. }
  apply (Drop _ (first ++ firstn 4 drain)); [|reflexivity].
  apply (Use _ (first ++ firstn 3 drain) _ _ _ _ _ []); [|reflexivity].
  apply (Block _ (first ++ firstn 2 drain) _ _ _ [] _ _ one).
  2: { apply More; [exact first_byte|exact (PU_count _ [x62] 2 two ltac:(cbn;lia))|].
       intros _ n N. rewrite (announces_one _ _ _ N two). cbn. lia. }
  apply (Prefetch _ (first ++ firstn 1 drain) _ _ _ []).
  exact (Network _ _ _ _ _ _ _ _ ([x62] ++ head) waiting).
Qed.
Theorem alternatives :
  history 0 first /\ history 0 (first ++ drain) /\ history 0 (first ++ [Close]) /\
  (forall u, history 0 (first ++ Close :: u) -> u = []) /\
  flat_map content (first ++ drain) = [x61;x62] /\
  completions (first ++ drain) = [counted] /\
  headers (first ++ drain) = [counted;again].
Proof.
  assert (W : open_at 0 first) by (unfold open_at; eauto 8 using waiting).
  split; [now left|]. split; [left;unfold open_at; eauto 8 using reused|].
  split; [right; exists first;auto|]. split; [apply closed|repeat split].
Qed.

(** Raw overhead is the size and extension line and the two CRLFs per
    chunk. Last retains the final chunk and all trailer bytes separately. *)
From FvHttp Require Import HFDecode.
Theorem chunk_accounting w d : Chunks w d ->
  exists overhead, length w = length d + overhead /\
    (d <> [] -> 4 <= overhead).
Proof.
  induction 1 as [|hs ext data0 u e H E L P C IH].
  - exists 0. split; [reflexivity|contradiction].
  - destruct IH as (n & N & _). exists (length hs + length ext + 4 + n).
    repeat rewrite length_app. cbn [length]. rewrite length_app. cbn [length]. lia.
Qed.

Lemma block_valid c t n p a b d u :
  path c t n p a b d u ->
  Forall (fun e => match e with
    | Decode s w v => Puts (kind_of s) (snd (header s)) w v
    | Last s w tr => exists l, Ends (kind_of s) (snd (header s)) (body l) w tr
    | _ => True end) t.
Proof.
  induction 1; [constructor|..]. all: apply Forall_app; split; [assumption|];
    constructor; [|constructor]; try exact I; try solve [eauto].
  inversion H0 as [E|l' w' v' _ P _ E]; [destruct l; discriminate|].
  apply app_inj_tail in E as [_ X]. now injection X as -> ->.
Qed.

Theorem wire_cost c t n p a b d u s w v :
  path c t n p a b d u -> In (Decode s w v) t ->
  (kind_of s = KCount -> w = v) /\
  (kind_of s = KChunks -> exists overhead, length w = length v + overhead /\
      (v <> [] -> 4 <= overhead)).
Proof.
  intros R I. pose proof (proj1 (Forall_forall _ _) (block_valid _ _ _ _ _ _ _ _ R) _ I) as H.
  cbn in H. split; intros E; rewrite E in H; inversion H; subst; try reflexivity;
    apply chunk_accounting; [constructor|assumption].
Qed.

From FvHttp Require Import FwdSer.
Definition chunk_trace :=
  let w := raw piece in let v := data piece in let last := raw seal in
  [Arrive (raw_head chunks ++ w ++ last); Fetch (raw_head chunks ++ w ++ last);
   Assign chunks; Decode chunks w v; Consume chunks v; Give chunks v;
   Last chunks last []; Commit chunks].
Theorem chunk_received :
  path 0 chunk_trace 1 Free [] [] [] [] /\
  length (charge (nth 3 chunk_trace Close)) = 10 /\
  length (content (nth 3 chunk_trace Close)) = 5 /\
  length (charge (nth 6 chunk_trace Close)) = 5 /\
  content (nth 6 chunk_trace Close) = [].
Proof.
  split; [|repeat split].
  apply (Submit _ (firstn 7 chunk_trace) _ _ _ chunks [piece;seal]).
  apply (EndBody _ (firstn 6 chunk_trace) _ _ _ _ _ _ [piece] (raw seal) []).
  2: { change (Ends KChunks (snd (header chunks)) (body [piece]) (chunk_enc hex [] []) []).
       constructor. intros y. exact (no_chunks_close [] y eq_refl). }
  apply (Application _ (firstn 5 chunk_trace)); [|reflexivity].
  apply (Use _ (firstn 4 chunk_trace) _ _ _ _ _ []); [|reflexivity].
  apply (Block _ (firstn 3 chunk_trace) _ _ _ [] _ _ []); [|exact (proj1 chunk_fork)].
  apply (Start _ (firstn 2 chunk_trace)); [|reflexivity|reflexivity|].
  2: { apply Begin. exact (proj2 (HFFlowEx.stream_request [] [] CK_none)). }
  apply (Prefetch _ (firstn 1 chunk_trace) _ _ _ []).
  exact (Network _ _ _ _ _ _ _ _ _ (Fresh 0)).
Qed.
