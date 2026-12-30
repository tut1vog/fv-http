From Stdlib Require String.

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFUri Spec Response RRole H1Ser HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFExpectEx HFExpectConnEx HFXRun HFXEvents HFXInst HFXOctets HFXPairEx HFXOctetsEx HXFinalEx HFYLocal HFYUpload HFYHead.
Import ListNotations String.StringSyntax.

(** Only this projection to the old domain materializes the whole request.
    The early response is accepted before the first body byte is written. *)
Definition projected x := [XcStart 0 (request_for x) (ser (request_for x)) 0;
  XcWrite hd_e; XsArrive hd_e; XsHead 0 (request_for x);
  XsEarly ge false; XsWrite ok3; XcArrive ok3;
  XcRead 0 ok3_r 0 (length ok3) true MSend; XcWrite [x61;x]].
Lemma reached x : exists b, XRun cl2 oe (projected x) b /\
  c_got (fst b) = [(0,ok3_r)] /\ c_out (fst b) = written counted (one ++ next x) /\
  s_all (snd b) = hd_e /\ s_done (snd b) = 0.
Proof.
  assert (F : Fine (request_for x)) by (apply fine; vm_compute; reflexivity).
  assert (R : XRun cl2 oe [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 (request_for x) (ser (request_for x)) 0).
  { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_start c d k s (request_for x) _ _ _ F _ _ _) end; yes. }
  step (XcWrite hd_e); [match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_write c d k s hd_e [x61;x] _ _ _) end; yes|]. step (XsArrive hd_e); [side|].
  step (XsHead 0 (request_for x)). { plain; [split; [reflexivity|split; [reflexivity|exact head_e1]]|exact (fin_same _ _ _ _)|split; reflexivity]. }
  step (XsEarly ge false).
  { plain; [|exact (fin_same _ _ _ _)|].
    - do 4 (split; [reflexivity|]). exists (request_for x), CKeep. split; [reflexivity|]. split; [exact u200|]. split; [discriminate|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|intros E; discriminate E].
    - do 5 (split; [reflexivity|]). exists (request_for x). split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ u200 (Cut_nil _)). }
  step (XsWrite ok3); [side|]. step (XcArrive ok3); [side|].
  step (XcRead 0 ok3_r 0 (length ok3) true MSend).
  { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_read c d k s (request_for x) _ ok3_r ok3 [] _ _ _ _ _ _ _ _) end; first [intros z; exact (post_reads _ z)|yes]. }
  step (XcWrite [x61;x]); [side|].
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|repeat split] end.
Qed.

From FvHttp Require Import HFExpect HFExpectConn HFH2Fields HFH2Frames HFH2Message
 HFH2Control HFH2Examples HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Ex HFYWire2.

(** A synchronous application callback is a separate event between two
    wire steps. Its parameters are copied from the decoder, never from
    a later request or response. Positions count the underlying steps. *)
Inductive event (A H : Type) :=
| Wire (e : A)
| Call (id : nat) (h : H).
Arguments Wire {A H} _.
Arguments Call {A H} _ _.
Definition forget {A H} (t : list (event A H)) :=
  flat_map (fun e => match e with Wire x => [x] | Call _ _ => [] end) t.
Definition sync {A H} (decode : list A -> nat -> H -> Prop)
    (t : list (event A H)) :=
  forall a i h b, t = a ++ Call i h :: b -> decode (forget a) i h.
Definition invoke {A H} (pre : list A) i (h : H) post :=
  map Wire pre ++ Call i h :: map Wire post.
Lemma erase_wire {A H} (xs : list A) : @forget A H (map Wire xs) = xs.
Proof. induction xs; [reflexivity|]. cbn. now f_equal. Qed.
Lemma erase_call {A H} pre i (h : H) post :
  forget (@invoke A H pre i h post) = pre ++ post.
Proof.
  unfold invoke. unfold forget at 1. rewrite flat_map_app.
  change (forget (map (@Wire A H) pre) ++ forget (map (@Wire A H) post) = pre ++ post).
  now rewrite !erase_wire.
Qed.
Lemma unique_call {A H} (pre : list A) i (h : H) post a j g b :
  invoke pre i h post = a ++ Call j g :: b ->
  a = map Wire pre /\ i = j /\ h = g.
Proof.
  unfold invoke. revert a. induction pre as [|x pre IH]; intros [|y a] E; cbn in E.
  - injection E as -> -> _. auto.
  - injection E as _ E. exfalso. assert (L : In (Call j g) (map (@Wire A H) post)).
    { rewrite E. apply in_or_app. right. now left. }
    apply in_map_iff in L. destruct L as (? & F & _). discriminate.
  - discriminate.
  - injection E as <- E. destruct (IH a E) as (-> & -> & ->). auto.
Qed.
Lemma bind {A H} decode (pre : list A) i (h : H) post :
  @sync A H decode (invoke pre i h post) <-> decode pre i h.
Proof.
  split.
  - intros S. rewrite <- (@erase_wire A H pre). apply (S _ _ _ (map Wire post)). reflexivity.
  - intros D a j g b E. destruct (unique_call _ _ _ _ _ _ _ _ E) as (-> & <- & <-).
    now rewrite erase_wire.
Qed.

Definition decoded1 (t : list xev) i (h : head1) :=
  exists a q, t = a ++ [XsHead i q] /\ req_head q = h.
Definition decoded2 (t : list wev) i fs :=
  exists fin, HFYWire2.seen t i = [Head fin fs].
Definition h1 x := invoke (firstn 4 (projected x)) 0 (req_head q_e) (skipn 4 (projected x)).
Definition h2 x := invoke (firstn 4 (told (late x))) 1 (ask_ (B "POST")) (skipn 4 (told (late x))).
Definition decide1 (p : policy1) env t n i h v :=
  sync decoded1 t /\ nth_error t n = Some (Call i h) /\
  v = p env i h /\ exists b r cl,
    HFXRun.XRun cl2 oe (forget t) b /\ nth_error t (S n) = Some (Wire (XsEarly r cl)) /\
    HFXRun.ri_group r = i /\ HFXRun.ri_rsp r = snd (fst v).
Definition decide2 (p : policy2) env t n i fs d :=
  sync decoded2 t /\ nth_error t n = Some (Call i fs) /\
  issued p env i (forget t) (length (forget (firstn n t))) d /\
  exists w, nth_error t (S n) = Some (Wire w).
Definition route1 (src : origin) : policy1 :=
  fun e i h => let '(_, r, op) := reply1 e i h in (src,r,op).
Theorem one_callback x src :
  decide1 (route1 src) env1 (h1 x) 4 0 (req_head q_e) (src,ok3_r,ApplyTo 0) /\
  s_all (snd (replay (forget (firstn 4 (h1 x))))) = hd_e /\
  decided1 (route1 src) env1 (waiting x) (made x) (request_for x) ok3_r ok3.
Proof.
  split.
  - split.
    + apply bind. exists (firstn 3 (projected x)), (request_for x). split; reflexivity.
    + split; [reflexivity|]. split; [reflexivity|].
      destruct (reached x) as (b & R & _). exists b,ge,false.
      split; [exact R|repeat split].
  - split; [reflexivity|].
    destruct (project1 x) as (_ & _ & (A & B & C & D & _) & _).
    split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|].
    intros q r t M P _. injection M as <-. injection P as <- _. reflexivity.
Qed.
Theorem two_callback x src :
  decide2 (admit2 src) env1 (h2 x) 4 1 (ask_ (B "POST")) (reply2 src) /\
  events_of (kept_units Client 1 (forget (h2 x))) = answer2 /\
  body answer2 = concat (pieces (reply2 src)).
Proof.
  destruct (reached2 src x) as (I & _ & _ & _ & _ & C & Body).
  assert (E : forget (h2 x) = told (late x)).
  { unfold h2. rewrite erase_call,firstn_skipn. reflexivity. }
  split; [|rewrite E;auto].
  split.
  - exact (proj2 (bind decoded2 (firstn 4 (told (late x))) 1 (ask_ (B "POST")) (skipn 4 (told (late x)))) (ex_intro _ false (proj1 (wire2 x)))).
  -
    split; [vm_compute;reflexivity|]. split.

    + exact I.
    + vm_compute. eexists;reflexivity.
Qed.

Lemma call_input {A H} decode (t : list (event A H)) n i h :
  sync decode t -> nth_error t n = Some (Call i h) ->
  decode (forget (firstn n t)) i h.
Proof.
  intros S N. destruct (nth_error_split _ _ N) as (a & b & -> & <-).
  rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r. eapply S;reflexivity.
Qed.
Lemma forget_cut {A H} (t : list (event A H)) n :
  firstn (length (forget (firstn n t))) (forget t) = forget (firstn n t).
Proof.
  assert (E : forget t = forget (firstn n t) ++ forget (skipn n t)).
  { unfold forget. rewrite <- flat_map_app,firstn_skipn. reflexivity. }
  rewrite E, firstn_app,firstn_all,Nat.sub_diag,app_nil_r. reflexivity.
Qed.
Theorem local_two p env t n i fs d :
  decide2 p env t n i fs d ->
  exists fin, d = p env i [Head fin fs] /\
    HFYWire2.seen (forget (firstn n t)) i = [Head fin fs].
Proof.
  intros (S & N & (_ & _ & D) & _).
  destruct (call_input _ _ _ _ _ S N) as [fin F].
  exists fin. split; [|exact F]. unfold decision in D. now rewrite forget_cut,F in D.
Qed.
Theorem local_one p env t n i h d :
  decide1 p env t n i h d ->
  exists a q, forget (firstn n t) = a ++ [XsHead i q] /\
              req_head q = h /\ d = p env i (req_head q).
Proof.
  intros (S & N & D & _).
  destruct (call_input _ _ _ _ _ S N) as (a & q & E & Q).
  exists a,q. now rewrite Q.
Qed.
Theorem fork_one x y :
  req_head (request_for x) = req_head (request_for y) /\
  (forall src, decide1 (route1 src) env1 (h1 x) 4 0 (req_head q_e) (src,ok3_r,ApplyTo 0) /\
               decide1 (route1 src) env1 (h1 y) 4 0 (req_head q_e) (src,ok3_r,ApplyTo 0)) /\
  ~ decide1 (route1 (ForRequest 0)) env1 (h1 x) 4 0 (req_head q_e) (ForRequest 1,ok3_r,ApplyTo 0) /\
  ~ decide1 reply1 env1 (h1 x) 3 0 (req_head q_e) (ForRequest 0,ok3_r,ApplyTo 0).
Proof.
  split; [reflexivity|]. split.
  - intros src. split;apply one_callback.
  - split; [intros (_ & _ & D & _);discriminate|intros (_ & N & _);discriminate].
Qed.
Theorem premature x :
  ~ sync decoded1 (invoke (firstn 3 (projected x)) 0 (req_head q_e) (skipn 3 (projected x))) /\
  ~ sync decoded2 (invoke (firstn 3 (told (late x))) 1 (ask_ (B "POST")) (skipn 3 (told (late x)))).
Proof.
  split.
  - intros S. apply bind in S. destruct S as (a & q & E & _).
    apply (f_equal (@rev xev)) in E. rewrite rev_app_distr in E. discriminate.
  - intros S. destruct (proj1 (bind decoded2 (firstn 3 (told (late x))) 1
      (ask_ (B "POST")) (skipn 3 (told (late x)))) S) as [fin F].
    vm_compute in F. discriminate.
Qed.
