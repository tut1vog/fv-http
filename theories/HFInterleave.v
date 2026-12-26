(** HF-III-H2. Persistent HTTP/1.1 connections at an intermediary.
    One step changes one connection. The route and source maps are
    witnesses for a finite history, fixed across all its prefixes.
    No equality between the two request numbers is assumed. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec Response RRole HFContext HFClient HFProxy
  HFSeq HFServerConn HFClientConn HFConn HFDuplex HFMulti HFExpectConn HFRoles.
Import ListNotations.

Record line := Line { cli : ccfg; srv : scfg; decide : dec_t; timing : elevel }.
Record point := Pt { reader : cconn; writer : sconn; past : list sconn }.
Definition start := Pt cfresh sfresh [].
Definition history a := writer a :: past a.
Definition valid l a := EJPath (cli l) (srv l) (decide l) (timing l)
  (reader a, writer a) (history a).

Inductive move (l : line) : point -> point -> Prop :=
| client_move k k' s ss :
    JStep (cli l) (srv l) (k,s) (k',s) ->
    move l (Pt k s ss) (Pt k' s ss)
| server_move k s s' ss :
    JStep (cli l) (srv l) (k,s) (k,s') -> SStep (srv l) s s' ->
    ExpectStep (srv l) (timing l) (s :: ss) s' -> EarlyDec (decide l) s s' ->
    move l (Pt k s ss) (Pt k s' (s :: ss)).

Lemma extend l a b : move l a b -> valid l a -> valid l b.
Proof.
  destruct 1; unfold valid, history; cbn; intros V.
  - eapply EJ_client; eassumption.
  - eapply EJ_server; eassumption.
Qed.

(** An early commitment may outlive Bodying (drop or close). Once
    consumed, use the actual request including content and trailers. *)
Definition observed a i q :=
  nth_error (s_log (writer a)) i = Some (Took q) \/
  (i = length (s_log (writer a)) /\
   exists s, In s (history a) /\ length (s_log s) = i /\ s_mode s = Bodying q).

Inductive source := LocalReply | Relayed (up_request up_read : nat).
Record link := Link {
  down : line; up : line; kind : ikind; rules : level; agent : proxy; ua : client;
  route : nat -> nat;
  origin : nat -> nat -> source;
  local_ok : sconn -> nat -> nat -> response -> Prop
}.

Definition endpoints d : endpt * endpt :=
  match d with MReq => (AtServer, AtClient) | MResp => (AtClient, AtServer) end.
Definition forward p a b d qq rr :=
  endpoints d = (a,b) /\
  Duty (kind p) d (rules p) (agent p) (ua p) (req_method (fst qq)) qq rr.

Definition linked p a j q' :=
  exists q, observed a (route p j) q /\
    forall rr, forward p AtServer AtClient MReq (q,q') rr.
Definition reply p a b i h r :=
  match origin p i h with
  | LocalReply => local_ok p (writer a) i h r
  | Relayed j n => route p j = i /\
      exists q q' u, observed a i q /\ nth_error (c_sent (reader b)) j = Some q' /\
        nth_error (c_got (reader b)) n = Some (j,u) /\
        forward p AtClient AtServer MResp (q,q') (u,r)
  end.

(** vgroups includes s_pre before the request log entry exists.
    c_got indexes actual reads, including interim responses. *)
Record aligned p a b : Prop := {
  requests : forall j q', nth_error (c_sent (reader b)) j = Some q' -> linked p a j q';
  replies : forall i g h r, nth_error (vgroups (writer a)) i = Some g ->
    nth_error g h = Some r -> reply p a b i h r
}.

Definition roles p := ServerOf (kind p) (srv (down p)) /\
  c_role (cli (up p)) = (if is_proxy (kind p) then RoleProxy else RoleUA) /\
  kind p <> IOrigin.

Inductive run (p : link) : point -> point -> Prop :=
| initial : roles p -> run p start start
| downstream a a' b : run p a b -> move (down p) a a' -> aligned p a' b -> run p a' b
| upstream a b b' : run p a b -> move (up p) b b' -> aligned p a b' -> run p a b'.

Theorem projections p a b : run p a b -> roles p /\ valid (down p) a /\ valid (up p) b.
Proof.
  induction 1 as [R|a a' b _ [R [D U]] M A|a b b' _ [R [D U]] M A].
  - split; [exact R|split; apply EJ_one].
  - exact (conj R (conj (extend _ _ _ M D) U)).
  - exact (conj R (conj D (extend _ _ _ M U))).
Qed.

Theorem correspondence p a b : run p a b -> aligned p a b.
Proof.
  destruct 1; try assumption.
  constructor; intros [|j]; discriminate.
Qed.

Theorem connections p a b : run p a b ->
  JRun (cli (down p)) (srv (down p)) jfresh (reader a,writer a) /\
  JRun (cli (up p)) (srv (up p)) jfresh (reader b,writer b).
Proof.
  intros H. destruct (projections _ _ _ H) as (_ & D & U).
  split; [exact (ejpath_jrun _ _ _ _ _ _ D)|exact (ejpath_jrun _ _ _ _ _ _ U)].
Qed.

Theorem proxy_source p a b i g h r j n : run p a b -> kind p = IProxy ->
  nth_error (vgroups (writer a)) i = Some g -> nth_error g h = Some r ->
  origin p i h = Relayed j n ->
  route p j = i /\ exists q q' u, observed a i q /\ nth_error (c_sent (reader b)) j = Some q' /\
    nth_error (c_got (reader b)) n = Some (j,u) /\ FwdResp (rules p) (agent p) (req_method q) u r.
Proof.
  intros H K G R E. pose proof (replies _ _ _ (correspondence _ _ _ H) _ _ _ _ G R) as A.
  unfold reply in A. rewrite E in A. destruct A as (I & q & q' & u & O & S & T & _ & F).
  rewrite K in F. split; [exact I|]. exists q,q',u. exact (conj O (conj S (conj T F))).
Qed.

(** A dropped request has no Took entry. Recover its sender from the
    earlier Bodying state and transport its index across client steps. *)
Definition same_start (q r : request) :=
  req_method q = req_method r /\ req_target q = req_target r /\ req_version q = req_version r.

Lemma historical c d dec lv z ss : EJPath c d dec lv z ss ->
  forall s q, In s ss -> s_mode s = Bodying q ->
  exists x, nth_error (c_sent (fst z)) (length (s_log s)) = Some x /\ same_start x q.
Proof.
  induction 1 as [|k k' t ts P IH J|k t t' ts P IH J S E D].
  - intros s q [<-|[]]; discriminate.
  - intros s q I M. destruct (IH s q I M) as (x & X & A).
    exists x. split; [|exact A]. cbn in X |- *.
    inversion J; subst; [eapply grows_nth; [eapply kstep_grows; eassumption|exact X]|exact X].
  - intros s q [<-|I] M.
    + exact (conn_head _ _ _ _ q (JR_step _ _ _ _ _ (ejpath_jrun _ _ _ _ _ _ P) J) M).
    + exact (IH s q I M).
Qed.

Theorem sent_downstream p a b j q' : run p a b ->
  nth_error (c_sent (reader b)) j = Some q' ->
  exists x q, nth_error (c_sent (reader a)) (route p j) = Some x /\
    same_start x q /\ observed a (route p j) q /\
    (forall rr, forward p AtServer AtClient MReq (q,q') rr).
Proof.
  intros H N. destruct (requests _ _ _ (correspondence _ _ _ H) _ _ N) as (q & O & F).
  assert (A : exists x, nth_error (c_sent (reader a)) (route p j) = Some x /\ same_start x q).
  { destruct O as [T|(_ & s & I & L & M)].
    - destruct (conn_requests _ _ _ _ _ _ (proj1 (connections _ _ _ H)) T)
        as (x & X & (B & C & D & _) & _). exists x. unfold same_start. auto.
    - rewrite <- L. exact (historical _ _ _ _ _ _ (proj1 (proj2 (projections _ _ _ H))) s q I M). }
  destruct A as (x & X & Y). exists x,q. auto.
Qed.

(** Keep the hypotheses of HFMulti.conn_responses explicit. In particular,
    no unconditional agreement on a response owner is built into run. *)
Definition associated l a :=
  Steady (cli l) (srv l) (reader a,writer a) /\ Framings (reader a) (writer a).

Theorem read_source p a b i received :
  run p a b -> kind p = IProxy ->
  associated (down p) a -> associated (up p) b ->
  In (i,received) (c_got (reader a)) ->
  exists g h r, nth_error (vgroups (writer a)) i = Some g /\
    nth_error g h = Some r /\ SentAs r received /\
    ((origin p i h = LocalReply /\ local_ok p (writer a) i h r) \/
     exists j n q u v ws,
       origin p i h = Relayed j n /\ route p j = i /\ observed a i q /\
       nth_error (vgroups (writer b)) j = Some ws /\ In v ws /\ SentAs v u /\
       nth_error (c_got (reader b)) n = Some (j,u) /\
       FwdResp (rules p) (agent p) (req_method q) u r).
Proof.
  intros H K [D F] [U G] I.
  destruct (proj1 (conn_responses _ _ _ _ D F) i received I) as (g & r & N & R & S).
  apply In_nth_error in R as [h E]. exists g,h,r. split; [exact N|].
  split; [exact E|]. split; [exact S|].
  destruct (origin p i h) as [|j n] eqn:O.
  - left. split; [reflexivity|].
    pose proof (replies _ _ _ (correspondence _ _ _ H) _ _ _ _ N E) as L.
    unfold reply in L. rewrite O in L. exact L.
  - right. destruct (proxy_source _ _ _ _ _ _ _ _ _ H K N E O)
      as (J & q & q' & u & A & _ & T & W).
    destruct (proj1 (conn_responses _ _ _ _ U G) j u (nth_error_In _ _ T))
      as (ws & v & M & V & B).
    exists j,n,q,u,v,ws. exact (conj eq_refl (conj J (conj A (conj M (conj V (conj B (conj T W))))))).
Qed.
