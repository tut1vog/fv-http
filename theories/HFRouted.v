(** * HF-II-A, the target from end to end (HF50)

    The URI the client means is the URI the origin server finds in the
    request, straight or through proxies ([direct_target],
    [chain_target], [relay_target]), up to normalization; so the server
    acts on the resource the client named ([same_resource]), and one that
    is configured for that origin, on a channel that fits it, takes the
    request ([direct_served]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Prefix Response H1Ser RSer Proxy LastHop Conditional Range Cache Origin Server
  ClientReq SenderRules HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFCheck HFProxy HFReceive HFRelay HFTrip
  HFUri HFResource HFPercent HFOrigin HFTargetUri HFAuthority.
Import ListNotations.

(** ** One message *)

Lemma host_port_nosp ui u hp : HttpUri ui u -> host_port u = Some hp -> ~ In SP hp.
Proof.
  intros H E. destruct (host_port_parts ui u hp H E) as (a & h & p & _ & _ & -> & _ & _ & M & D). unfold print_hp.
  apply notin_app; [apply (no_char SP uri_host); [reflexivity|exact M]|]. destruct p as [d|]; cbn [pre]; [|intros []].
  apply notin_app; [intros [X|[]]; discriminate X|]. apply (no_char SP port); [reflexivity|exact D].
Qed.
(** What a recipient reads names the same target. *)
Theorem sends_sim d w u q q' : Sends d w u q -> req_sim q q' -> Sends d w u q'.
Proof.
  intros [(ui & H) (s & hp & S & HP & T & HF) NC] (M & T' & _ & F & _). constructor; [eauto| |congruence].
  exists s, hp. rewrite <- M, <- T'. do 3 (split; [assumption|]). apply (field_values_sim s_host) in F. rewrite HF in F.
  destruct (field_values s_host (req_fields q')) as [|h [|? ?]]; try discriminate F. cbn [map] in F. f_equal.
  apply (sq_eq_nosp hp hp h (host_port_nosp ui u hp H HP)); [congruence|reflexivity].
Qed.

(** ** One proxy *)
Definition next_dest (px : proxy) (t : bytes) : dest := if px_next px t then ToProxy else ToOrigin.

Lemma same_target_trans m u v w : SameTarget m u v -> SameTarget m v w -> SameTarget m u w.
Proof. intros [(i & A & B) C] [(j & D & E) F]. split; [exists i; split; congruence|congruence]. Qed.

(** What a proxy finds in the target it receives, without looking at Host:
    the URI [u] as the client meant it. *)
Theorem proxy_reads w u q : Sends ToProxy w u q -> let m := req_method q in let v := parse_ref (req_target q) in
  HttpUri false v /\ u_frag v = None /\ meant true m v = v /\ SameTarget m (meant w m u) v /\ u_sch v = u_sch u.
Proof.
  intros [(ui & H) (s & hp & S & HP & T & _) NC]. cbv zeta. set (m := req_method q) in *.
  assert (NCb : bytes_eqb m s_CONNECT = false) by (apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (NC E)).
  set (W := w && server_wide m u) in *.
  assert (WS : W = true -> bytes_eqb m s_OPTIONS = true /\ u_path u = [] /\ u_qry u = None).
  { intros X. apply andb_true_iff in X as [_ X]. unfold server_wide in X. rewrite !andb_true_iff in X. destruct X as [[W1 W2] W3]. split; [exact W1|].
    split; [destruct (u_path u); [reflexivity|discriminate W2]|destruct (u_qry u); [discriminate W3|reflexivity]]. }
  set (p := if W then u_path u else if is_nil (u_path u) then [x2f] else u_path u).
  assert (PC : p = u_path u \/ p = (if is_nil (u_path u) then [x2f] else u_path u)) by (unfold p; destruct W; auto).
  assert (TT : req_target q = s ++ s_scheme_sep ++ hp ++ p ++ pre [x3f] (u_qry u)).
  { rewrite T. unfold request_target. rewrite NCb. unfold p. destruct W.
    - destruct (WS eq_refl) as (-> & -> & ->). cbn [andb pre]. rewrite !app_nil_r. reflexivity.
    - rewrite andb_false_r. unfold target_uri. rewrite path_query_pre. reflexivity. }
  destruct (absolute_read ui u s hp p H S HP PC) as [R V]. rewrite <- TT in R. rewrite R. set (u2 := mkRef (Some s) (Some hp) p (u_qry u) None) in *.
  destruct (host_port_parts ui u hp H HP) as (a & h & po & A & PA & EH & PH & _).
  assert (HP2 : host_port u2 = Some hp) by (unfold host_port, u2; cbn [u_auth]; rewrite PH; cbn [a_host a_port]; congruence).
  assert (SW : server_wide m u2 = W).
  { unfold server_wide, u2, p. cbn [u_path u_qry]. destruct W eqn:EW; [destruct (WS eq_refl) as (-> & -> & ->); reflexivity|].
    destruct (u_path u); cbn [is_nil]; rewrite andb_false_r; reflexivity. }
  assert (M2 : meant true m u2 = u2).
  { unfold meant. rewrite SW. cbn [andb]. destruct W eqn:EW; [reflexivity|]. unfold u2, p. cbn [u_sch u_auth u_path u_qry u_frag]. destruct (u_path u); reflexivity. }
  split; [exact V|]. split; [reflexivity|]. split; [exact M2|]. split; [|symmetry; exact S].
  destruct (http_ident ui u H) as (i & ID). split.
  - exists i. rewrite meant_same. split; [exact ID|]. rewrite <- ID. apply (ident_swap ui); auto; [exists s; auto|].
    unfold p. destruct W; [reflexivity|]. destruct (u_path u); reflexivity.
  - rewrite SW. unfold meant. fold W. destruct W eqn:EW; [destruct (WS eq_refl) as (O & P0 & Q0); unfold server_wide; rewrite O, P0, Q0; reflexivity|].
    unfold server_wide. cbn [u_path u_qry]. destruct (u_path u); cbn [is_nil]; rewrite andb_false_r; reflexivity.
Qed.
(** What it forwards is what a client that means the URI in the target
    would send to the next server, whatever Host said. *)
Theorem forward_reads lv px q q' : FwdReq lv px q q' -> let v := parse_ref (req_target q) in
  HttpUri false v -> u_frag v = None -> meant true (req_method q) v = v -> req_method q <> s_CONNECT -> Sends (next_dest px (req_target q)) true v q'.
Proof.
  intros F v V FR M NC. set (m := req_method q) in *.
  assert (NCb : bytes_eqb m s_CONNECT = false) by (apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (NC E)).
  constructor; [exists false; exact V| |rewrite (fq_method _ _ _ _ F); exact NC].
  destruct (http_text false (req_target q) V FR) as (s & sc & a & S & SC & A & T & X & _). fold v in S, A, T.
  assert (HP : host_port v = Some a).
  { unfold host_port. rewrite A. f_equal. pose proof V as [_ (a' & A' & _ & _ & U) _ _]. assert (a' = a) as -> by congruence. rewrite <- (print_parse_auth a) at 3. unfold print_auth. rewrite (U eq_refl). reflexivity. }
  assert (PN : server_wide m v = true /\ bytes_eqb m s_OPTIONS = true /\ u_path v = [] /\ u_qry v = None \/ server_wide m v = false /\ is_nil (u_path v) = false).
  { unfold meant in M. cbn [andb] in M. destruct (server_wide m v) eqn:W; [left; split; [reflexivity|]; unfold server_wide in W; rewrite !andb_true_iff in W; destruct W as [[W1 W2] W3]; split; [exact W1|];
      split; [destruct (u_path v); [reflexivity|discriminate W2]|destruct (u_qry v); [discriminate W3|reflexivity]]|].
    right. split; [reflexivity|]. destruct (u_path v) eqn:P; [|reflexivity]. rewrite <- M in P. cbn in P. discriminate P. }
  exists s, a. split; [exact S|]. split; [exact HP|]. rewrite (fq_method _ _ _ _ F). fold m. split.
  - rewrite (fq_target _ _ _ _ F). unfold next_target, next_dest. fold m. cbn [andb]. unfold request_target. rewrite NCb. destruct (px_next px (req_target q)).
    + rewrite T at 1. destruct PN as [(-> & -> & P & Q)|(-> & P)]; [rewrite P, Q; cbn [andb pre]; rewrite !app_nil_r; reflexivity|].
      rewrite andb_false_r. unfold target_uri. rewrite path_query_pre, P. reflexivity.
    + rewrite (origin_target_uri false m _ V FR). fold v. destruct PN as [(-> & -> & P & Q)|(-> & P)]; [rewrite P, Q; reflexivity|].
      rewrite andb_false_r. rewrite path_query_pre, P. destruct (u_path v); [discriminate P|]. cbn [is_nil]. destruct (u_qry v); reflexivity.
  - apply (fq_host _ _ _ _ F). rewrite (uri_authority_uri false _ V FR). exact HP.
Qed.
Corollary forward_sends lv px w u q q' : Sends ToProxy w u q -> FwdReq lv px q q' ->
  exists u', Sends (next_dest px (req_target q)) true u' q' /\ SameTarget (req_method q) (meant w (req_method q) u) (meant true (req_method q) u') /\
    (forall s, u_sch u = Some s -> u_sch u' = Some s).
Proof.
  intros S F. destruct (proxy_reads w u q S) as (V & FR & M & E & C). exists (parse_ref (req_target q)). split; [exact (forward_reads lv px q q' F V FR M (se_connect _ _ _ _ S))|].
  rewrite M. split; [exact E|]. congruence.
Qed.

(** ** Chains (HF46, HF49) *)

(** Each proxy but the last hands the request to another proxy, and the
    last to the origin server.
    For this target only: [t] is what each of them receives, as a proxy
    hands it to the next unchanged. *)
Fixpoint Leads (l : list proxy) (t : bytes) : Prop :=
  match l with [] => False | [px] => px_next px t = false | px :: l' => px_next px t = true /\ Leads l' t end.

Theorem chain_sends l q q' : Hops l q q' -> forall w u, Leads l (req_target q) -> Sends ToProxy w u q ->
  exists u', Sends ToOrigin true u' q' /\ req_method q' = req_method q /\
    SameTarget (req_method q) (meant w (req_method q) u) (meant true (req_method q) u') /\ (forall s, u_sch u = Some s -> u_sch u' = Some s).
Proof.
  induction 1 as [q|lv px l q q1 q2 q3 F R K IH]; intros w u L S; [destruct L|].
  destruct (forward_sends lv px w u q q1 S F) as (u1 & S1 & E1 & C1). pose proof (sends_sim _ _ _ _ _ S1 R) as S2.
  assert (M : req_method q2 = req_method q) by (rewrite <- (proj1 R); exact (fq_method _ _ _ _ F)).
  destruct l as [|px' l].
  - inversion K; subst. unfold next_dest in S2. cbn in L. rewrite L in S2. exists u1. auto.
  - destruct L as [N L]. unfold next_dest in S2. rewrite N in S2. assert (T : req_target q2 = req_target q) by (rewrite <- (proj1 (proj2 R)), (fq_target _ _ _ _ F); unfold next_target; rewrite N; reflexivity).
    rewrite <- T in L. destruct (IH true u1 L S2) as (u' & S3 & M3 & E3 & C3). rewrite M in *.
    exists u'. split; [exact S3|]. split; [exact M3|]. split; [exact (same_target_trans _ _ _ _ E1 E3)|]. auto.
Qed.

(** ** What the origin server finds *)
Definition SchemeOf (cx : inbound) (u : uref) : Prop := forall s, u_sch u = Some s -> scheme_of s = Some (in_scheme cx).

Theorem direct_target cx w u q q' : Sends ToOrigin w u q -> req_sim q q' -> SchemeOf cx u ->
  exists v, target_of cx q' = Some v /\ SameTarget (req_method q) (meant w (req_method q) u) v /\ HttpUri false v.
Proof.
  intros S R C. destruct (target_kept _ _ _ _ cx (sends_sim _ _ _ _ _ S R) (fun _ => C)) as (v & T & E & V). rewrite <- (proj1 R) in E. eauto.
Qed.
Theorem chain_target cx l w u q q' q'' : Sends ToProxy w u q -> Leads l (req_target q) -> Hops l q q' -> req_sim q' q'' -> SchemeOf cx u ->
  exists v, target_of cx q'' = Some v /\ SameTarget (req_method q) (meant w (req_method q) u) v /\ HttpUri false v.
Proof.
  intros S L K R C. destruct (chain_sends l q q' K w u L S) as (u' & S' & M & E & CC).
  assert (C' : SchemeOf cx u').
  { intros s X. destruct S as [(ui & [(s0 & sc & S0 & SC) _ _ _]) _ _]. pose proof (CC s0 S0). specialize (C s0 S0). congruence. }
  destruct (direct_target cx true u' q' q'' S' R C') as (v & T & E' & V). rewrite M in E'. exists v. split; [exact T|]. split; [exact (same_target_trans _ _ _ _ E E')|exact V].
Qed.

(** ** The resource the server acts on *)
Lemma meant_wide w m u : server_wide m (meant w m u) = w && server_wide m u.
Proof.
  unfold meant. destruct (w && server_wide m u) eqn:W; [apply andb_true_iff in W; apply W|]. unfold server_wide. cbn [u_path u_qry].
  destruct (u_path u); cbn [is_nil]; rewrite andb_false_r; reflexivity.
Qed.
Lemma same_ident w m u v i : ident_of u = Some i -> SameTarget m (meant w m u) v -> ident_of v = Some i /\ server_wide m v = (w && server_wide m u).
Proof. intros I [(j & A & B) S]. rewrite meant_same in A. rewrite meant_wide in S. split; congruence. Qed.

Section Trip.
Context {St : Type} (A : app St) (L : local).

(** The application goes by what the request identifies, not by how it is
    spelled; "*" may be a name of its own. *)
Definition Names (cx : inbound) (nm : bool -> ident -> bytes) : Prop :=
  forall q u i, target_of cx q = Some u -> ident_of u = Some i -> a_target A q = nm (server_wide (req_method q) u) i.

Lemma relay_hops lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen : RelayVia A L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen ->
  req_sim q q1 /\ Hops [px] q1 q3.
Proof. intros [w ws2 ws3 _ _ _ S1 F _ _ S2 _ _ _ _ _ _ _]. split; [exact S1|]. eapply Hp_cons; [exact F|exact S2|constructor]. Qed.

(** Through a proxy the origin server finds the URI the client meant. *)
Theorem relay_target cx lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen w u : RelayVia A L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen ->
  Sends ToProxy w u q -> px_next px (req_target q) = false -> SchemeOf cx u ->
  req_method q3 = req_method q /\ exists v, target_of cx q3 = Some v /\ SameTarget (req_method q) (meant w (req_method q) u) v /\ HttpUri false v.
Proof.
  intros R S N C. destruct (relay_hops _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as [R1 K]. pose proof (sends_sim _ _ _ _ _ S R1) as S1.
  assert (N1 : Leads [px] (req_target q1)) by (cbn; rewrite <- (proj1 (proj2 R1)); exact N).
  destruct (chain_target cx [px] w u q1 q3 q3 S1 N1 K) as (v & T & E & V); [split; [reflexivity|]; repeat (split; [try reflexivity; apply fs_sim_refl|]); apply fs_sim_refl|exact C|].
  destruct (chain_sends [px] q1 q3 K w u N1 S1) as (_ & _ & M & _). rewrite <- (proj1 R1) in *. eauto.
Qed.

Theorem direct_resource cx nm lv c p rp s q q' ls s' r seen w u i : Names cx nm -> DirectVia A L lv c p rp s q q' ls s' r seen ->
  Sends ToOrigin w u q -> SchemeOf cx u -> ident_of u = Some i -> a_target A q' = nm (w && server_wide (req_method q) u) i.
Proof.
  intros N [? _ _ R _ _ _ _] S C I. destruct (direct_target cx w u q q' S R C) as (v & T & E & V'). destruct (same_ident _ _ _ _ _ I E) as [J W].
  rewrite (N _ _ _ T J), <- (proj1 R), W. reflexivity.
Qed.
Theorem relay_resource cx nm lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen w u i : Names cx nm ->
  RelayVia A L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen -> Sends ToProxy w u q -> px_next px (req_target q) = false -> SchemeOf cx u ->
  ident_of u = Some i -> a_target A q3 = nm (w && server_wide (req_method q) u) i.
Proof.
  intros N R S X C I. destruct (relay_target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R S X C) as (M & v & T & E & _). destruct (same_ident _ _ _ _ _ I E) as [J W].
  rewrite (N _ _ _ T J), M, W. reflexivity.
Qed.

(** ** Who answers

    [ByChannel]: the server has no other knowledge of the scheme than
    whether the channel is secured. *)
Context {Addr Cert : Type}.
Definition ByChannel (sv : server (Addr := Addr) (Cert := Cert)) (ch : channel Addr Cert) : Prop :=
  in_scheme (sv_inbound sv ch) = match ch_cert ch with Some _ => Https | None => Http end.

Lemma routed sv (ch : channel Addr Cert) q v i : target_of (sv_inbound sv ch) q = Some v -> ident_of v = Some i -> HttpUri false v ->
  fit sv ch (i_origin i) = true -> sv_serves sv (i_origin i) = true -> route sv ch q = VServe v i.
Proof. intros T I V F S. apply http_uri_ok_iff in V. unfold route. rewrite T, V, I, F, S. reflexivity. Qed.

Lemma ident_origin u i : ident_of u = Some i -> origin_of u = Some (i_origin i).
Proof. unfold ident_of. destruct (origin_of u); [|discriminate]. intros E. injection E as <-. reflexivity. Qed.
Lemma ident_scheme u i s : ident_of u = Some i -> u_sch u = Some s -> scheme_of s = Some (o_scheme (i_origin i)).
Proof.
  intros I S. apply ident_origin in I. unfold origin_of in I. rewrite S in I. destruct (u_auth u); [|discriminate I].
  destruct (scheme_of s) as [sc|]; [|discriminate I]. injection I as I. rewrite <- I. reflexivity.
Qed.

(** *** The channel the messages take (HF-F31)

    What is sent on a channel in either direction, by the channel; the
    messages of a trip are on one of them.  [on_up], [on_down]: the
    request and the responses are the octets of this channel and of no
    other; each end reads what the other wrote there ([read_on_channel]).
    The rules for using a channel are asked of that same one: the
    client's before it sends, the server's when it has read. *)
Record link := mkLink { ln_channel : channel Addr Cert; ln_up : bytes; ln_down : bytes }.

(** The channel is one the client opened for this origin, §4.3.2, §4.3.3:
    the part of being an authority it brings about itself. *)
Definition Opened (W : world Addr Cert) (ch : channel Addr Cert) (o : origin) : Prop :=
  match o_scheme o with
  | Http => Located W ch o \/ w_alternative W o (ch_addr ch) (ch_port ch)
  | Https => ch_host ch = o_host o \/ (ch_shared ch = true /\ At W o (ch_addr ch)) \/ w_alternative W o (ch_addr ch) (ch_port ch)
  end.

(** What follows a decision about the target (HF-F31-R2).  A request
    taken is processed; one that is refused gets an answer with that very
    status, for the reason the server found, and nothing is applied; after
    [VDrop] there is no answer, so no case. *)
Definition refusal_facts (st : nat) (s : St) (q : request) : facts :=
  let f := facts_of A s q in
  mkFacts (f_kind f) (f_implemented f) (f_allow f) (fun c => f_sit f c \/ c = situation_of st) (f_temporary f) (f_preferred f).
Definition Refused (lv : level) (st : nat) (s : St) (q : request) (r : resp) : Prop :=
  status r = st /\ ErrorOk lv (refusal_facts st s q) q r /\ Framed (req_method q) r.
Inductive Answered (lv : level) (s : St) (q : request) : verdict -> St -> resp -> Prop :=
| AN_serve u i s' r : Exchange A L lv s q s' r -> Answered lv s q (VServe u i) s' r
| AN_reject st s' r : Refused lv st s q r -> a_side A q s s' -> Answered lv s q (VReject st) s' r.

(** The reader of a request, and of the answers to one, over exactly
    these octets. *)
Definition ServerReads (p : Profile) (up : bytes) (q' : request) : Prop := exists d, spec p up = OAccept q' [] d.
Definition ClientReads (rp : RProfile) (q : request) (down : bytes) (seen : list response) : Prop :=
  forall eof, exists e, Response.Exchange rp eof (offers_upgrade q) (req_method q) down seen [] e.

(** Everything about the request up to the decision of the server. *)
Record AskedOn {Id : Type} (net : Id -> link) (k : Id) (W : world Addr Cert) (sv : server (Addr := Addr) (Cert := Cert)) (ag : HFAuthority.agent) (st : step)
  (lv : level) (c : client) (p : Profile) (w : bool) (u : uref) (o : origin) (q q' : request) (v : verdict) : Prop := mkAskedOn {
  on_origin : origin_of u = Some o;
  on_agent : AgentOk ag;
  on_opened : Opened W (ln_channel (net k)) o;
  on_may : MaySend lv W ag st (ln_channel (net k)) o;                (* the client, before it sends *)
  on_client : ClientReq lv c q;
  on_sends : Sends ToOrigin w u q;                                   (* the request is for the URI [u] *)
  on_up : ln_up (net k) = ser q;
  on_read : ServerReads p (ln_up (net k)) q';
  on_route : RouteOk lv sv (ln_channel (net k)) q' v                 (* the server, having read *)
}.
(** The whole trip.  There is one stream of octets back, [ln_down]: what
    the server wrote is what the client reads (HF-F31-R1). *)
Record TripOn {Id : Type} (net : Id -> link) (k : Id) (W : world Addr Cert) (sv : server (Addr := Addr) (Cert := Cert)) (ag : HFAuthority.agent) (st : step)
  (lv : level) (c : client) (p : Profile) (rp : RProfile) (s : St) (w : bool) (u : uref) (o : origin) (q q' : request) (v : verdict) (ls : list response) (s' : St) (r : resp)
  (seen : list response) : Prop := mkTripOn {
  on_asked : AskedOn net k W sv ag st lv c p w u o q q' v;
  on_answer : Answered lv s q' v s' r;
  on_down : exists wr, Writes r wr /\ server_ok q' (ls ++ [wr]) = true /\ ln_down (net k) = concat (map rser (ls ++ [wr]));
  on_seen : ClientReads rp q (ln_down (net k)) seen
}.
(** The other end of the matter: the connection is closed without a word. *)
Record DropOn {Id : Type} (net : Id -> link) (k : Id) (W : world Addr Cert) (sv : server (Addr := Addr) (Cert := Cert)) (ag : HFAuthority.agent) (st : step)
  (lv : level) (c : client) (p : Profile) (w : bool) (u : uref) (o : origin) (q q' : request) : Prop := mkDropOn {
  dr_asked : AskedOn net k W sv ag st lv c p w u o q q' VDrop;
  dr_down : ln_down (net k) = []
}.

Lemma server_reads_sim p q q' : ser_ok q = true -> ServerReads p (ser q) q' -> Reads p q q' /\ req_sim q q'.
Proof.
  intros O (d & R). split; [intros y; exists d; exact (spec_prefix_accept p (ser q) y q' [] d R)|].
  destruct (ser_all_profiles p q [] O) as (q2 & c & E & S). rewrite app_nil_r in E. assert (q2 = q') as -> by congruence. exact S.
Qed.

Lemma client_reads_unique rp rp' q down s1 s2 : ClientReads rp q down s1 -> ClientReads rp' q down s2 -> Forall2 rsp_sim s1 s2.
Proof. intros H K. destruct (H true) as (e & E). destruct (K true) as (e' & E'). exact (proj1 (exchange_unique _ _ _ _ _ _ _ _ _ _ _ _ E E')). Qed.
Lemma client_reads_sim rp q q' ws seen : req_sim q q' -> server_ok q' ws = true -> ClientReads rp q (concat (map rser ws)) seen -> Forall2 rsp_sim ws seen.
Proof.
  intros S K V. destruct (server_seen rp q q' ws S K) as (seen' & V' & F). refine (sims_trans _ _ _ F (client_reads_unique rp rp q _ _ _ _ V)).
  intros eof. destruct (V' eof []) as (e & Y). rewrite app_nil_r in Y. eauto.
Qed.

Section OnChannel.
Context {Id : Type} (net : Id -> link) (k : Id) (W : world Addr Cert) (sv : server (Addr := Addr) (Cert := Cert)).
Local Abbreviation ch := (ln_channel (net k)).

(** Each end reads the octets of this channel, all of them. *)
Theorem read_on_channel ag st lv c p rp s w u o q q' v ls s' r seen : TripOn net k W sv ag st lv c p rp s w u o q q' v ls s' r seen ->
  ServerReads p (ln_up (net k)) q' /\ req_sim q q' /\ ClientReads rp q (ln_down (net k)) seen.
Proof.
  intros [[_ _ _ _ C _ U R _] _ _ S]. split; [exact R|]. split; [|exact S]. rewrite U in R. exact (proj2 (server_reads_sim _ _ _ (client_ok_ser _ (proj1 C)) R)).
Qed.

(** A decision is followed by what it says. *)
Theorem decided_on_channel ag st lv c p rp s w u o q q' v ls s' r seen : TripOn net k W sv ag st lv c p rp s w u o q q' v ls s' r seen ->
  match v with
  | VServe _ _ => Exchange A L lv s q' s' r
  | VReject x => status r = x /\ 400 <= x < 600 /\ a_side A q' s s'
  | VDrop => False end.
Proof. intros [_ X _ _]. inversion X as [? ? ? ? E|? ? ? (E & (B & _) & _) D]; subst; auto. Qed.

(** The final response is the one the server decided on. *)
Lemma final_on_channel ag st lv c p rp s w u o q q' v ls s' r seen : TripOn net k W sv ag st lv c p rp s w u o q q' v ls s' r seen ->
  200 <= status r < 600 /\ Framed (req_method q') r /\
  exists wr f, Writes r wr /\ ln_down (net k) = concat (map rser (ls ++ [wr])) /\ Forall2 rsp_sim (ls ++ [wr]) seen /\ final_of seen = Some f /\ rsp_sim wr f.
Proof.
  intros T. pose proof (read_on_channel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (_ & S & CR). destruct T as [_ X (wr & Wr & SO & D) _]. split; [|split].
  - inversion X as [? ? ? ? E|? ? ? (E & (B & _) & _) _]; subst; [exact (exchange_final _ _ _ _ _ _ _ E)|lia].
  - inversion X as [? ? ? ? E|? ? ? (E & _ & F) _]; subst; [exact (exchange_framed _ _ _ _ _ _ _ E)|exact F].
  - exists wr. rewrite D in CR. pose proof (client_reads_sim _ _ _ _ _ S SO CR) as V. destruct (sims_last _ _ _ V) as (l & f & -> & F & _). exists f.
    split; [exact Wr|]. split; [exact D|]. split; [exact V|]. split; [apply last_app|exact F].
Qed.
(** A trip whose request is served is one of [HFReceive]: the client
    there reads the same octets. *)
Theorem trip_direct ag st lv c p rp s w u o q q' x i ls s' r seen : TripOn net k W sv ag st lv c p rp s w u o q q' (VServe x i) ls s' r seen ->
  exists seen0, DirectVia A L lv c p rp s q q' ls s' r seen0 /\ Forall2 rsp_sim seen0 seen.
Proof.
  intros T. pose proof (read_on_channel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (R & S & CR). destruct T as [[_ _ _ _ C _ U _ _] X (wr & Wr & SO & D) _].
  inversion X as [? ? ? ? E|]; subst. rewrite U in R. rewrite D in CR. destruct (server_seen rp q q' _ S SO) as (seen0 & V & F). exists seen0. split.
  - exact (D_trip A L lv c p rp s q q' ls s' r seen0 wr C (proj1 (server_reads_sim _ _ _ (client_ok_ser _ (proj1 C)) R)) S E Wr SO V).
  - refine (client_reads_unique rp rp _ _ _ _ _ CR). intros eof. destruct (V eof []) as (e & Y). rewrite app_nil_r in Y. eauto.
Qed.
(** Dropped: there is nothing the client could take for a response, and no
    trip of the other kind on this channel. *)
Theorem dropped_unanswered ag st lv c p w u o q q' : DropOn net k W sv ag st lv c p w u o q q' -> forall rp seen, ~ ClientReads rp q (ln_down (net k)) seen.
Proof.
  intros [_ D] rp seen H. rewrite D in H. destruct (H true) as (e & E). assert (N : forall r x c0, ~ Resp rp true (req_method q) [] r x c0).
  { intros r x c0 Y. inversion Y; subst. match goal with Z : RHead _ [] _ _ _ _ _ |- _ => inversion Z; subst end. match goal with Z : pline _ _ [] = LOk _ _ |- _ => cbn in Z; discriminate Z end. }
  inversion E; subst; eapply N; eassumption.
Qed.

(** For an https origin a client that checks, and was not configured to
    accept some other certificate, uses only a channel whose other end is
    an authority: it follows from what it did. *)
Theorem used_is_authority au st o : au_check au = true -> o_scheme o = Https -> (forall x, ~ w_pinned W x o) -> Opened W ch o ->
  MaySend Should W (Automated au) st ch o -> Authoritative W ch o.
Proof.
  intros K H P Op M. destruct (send_needs_identity W au st ch o K M H) as (x & X & [V|V]); [|destruct (P x V)].
  unfold Authoritative, Opened in *. rewrite H in *. split; [exists x; split; [exact X|exact V]|exact Op].
Qed.
Theorem opened_http o : o_scheme o = Http -> (Opened W ch o <-> Authoritative W ch o).
Proof. unfold Opened, Authoritative. intros ->. tauto. Qed.

(** *** From the URI to the answer (HF-F31-R3)

    The server makes of the request it read the very target the client
    means; so what it takes is that resource, and what it refuses is a
    request for it. *)
Theorem target_on_channel ag st lv c p w u o q q' v : AskedOn net k W sv ag st lv c p w u o q q' v -> SchemeOf (sv_inbound sv ch) u ->
  exists t, target_of (sv_inbound sv ch) q' = Some t /\ SameTarget (req_method q) (meant w (req_method q) u) t /\ HttpUri false t /\
    match v with VServe t' i => t' = t /\ ident_of u = Some i /\ i_origin i = o /\ fit sv ch o = true /\ sv_serves sv o = true | _ => True end.
Proof.
  intros [O _ _ _ C S U R Ro] Sc. rewrite U in R. destruct (server_reads_sim _ _ _ (client_ok_ser _ (proj1 C)) R) as [_ Q].
  destruct (direct_target _ w u q q' S Q Sc) as (t & T & E & V). exists t. split; [exact T|]. split; [exact E|]. split; [exact V|].
  destruct Ro as [t' i T' I _ F Sv| | |]; auto. assert (t' = t) as -> by congruence. destruct (se_uri _ _ _ _ S) as (ui & H). destruct (http_ident ui u H) as (i0 & I0).
  destruct (same_ident _ _ _ _ _ I0 E) as [J _]. assert (i0 = i) as -> by congruence. pose proof (ident_origin u i I0) as X. assert (i_origin i = o) as Y by congruence. rewrite <- Y. auto.
Qed.

(** All of it at once.  A client that checks certificates, and was not
    configured to accept another, sends a request for the URI [u] and
    reads an answer: then on the one channel [ch]
    - the server read what the client sent there, a request for [u];
    - it took it for that resource, or refused it with the status of the
      final response;
    - the client read what the server wrote there, and the final response
      in it is an authoritative answer about [u]. *)
Theorem answer_on_channel au st c p rp s w u o q q' v ls s' r seen : TripOn net k W sv (Automated au) st Should c p rp s w u o q q' v ls s' r seen ->
  SchemeOf (sv_inbound sv ch) u -> au_check au = true -> (forall x, ~ w_pinned W x o) ->
  (ln_up (net k) = ser q /\ Sends ToOrigin w u q /\ ServerReads p (ln_up (net k)) q') /\
  (exists t, target_of (sv_inbound sv ch) q' = Some t /\ SameTarget (req_method q) (meant w (req_method q) u) t /\
    ((exists i, v = VServe t i /\ ident_of u = Some i /\ Exchange A L Should s q' s' r) \/ (v = VReject (status r) /\ a_side A q' s s'))) /\
  ClientReads rp q (ln_down (net k)) seen /\
  exists wr f, Writes r wr /\ ln_down (net k) = concat (map rser (ls ++ [wr])) /\ final_of seen = Some f /\ rsp_sim wr f /\
    rsp_status f = status r /\ rsp_body f = rbody r /\ AuthoritativeAnswer W ch u (rsp_status f).
Proof.
  intros T Sc K P. pose proof (read_on_channel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (_ & _ & CR). pose proof (decided_on_channel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as DC.
  pose proof (final_on_channel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (FI & _ & wr & f & Wr & D & _ & F & SF). destruct T as [As _ _ _].
  destruct (target_on_channel _ _ _ _ _ _ _ _ _ _ _ As Sc) as (t & T & E & _ & V). destruct As as [Or _ Op M _ S U R _].
  split; [auto|]. split; [|split; [exact CR|]].
  - exists t. split; [exact T|]. split; [exact E|]. destruct v as [t' i|x|]; [left|right|destruct DC].
    + destruct V as (-> & I & _). exists i. auto.
    + destruct DC as (<- & _ & DC). auto.
  - exists wr, f. destruct Wr as (Y1 & Y2 & Y3 & Y4). pose proof SF as (_ & Z1 & _ & _ & Z2 & _). assert (SE : rsp_status f = status r) by congruence.
    split; [exact (conj Y1 (conj Y2 (conj Y3 Y4)))|]. split; [exact D|]. split; [exact F|]. split; [exact SF|]. split; [exact SE|]. split; [congruence|]. split.
    + exists o. split; [exact Or|]. destruct (o_scheme o) eqn:H; [apply opened_http; assumption|exact (used_is_authority au st o K H P Op M)].
    + rewrite SE. unfold interim. rewrite (proj2 (Nat.ltb_ge _ _) (proj1 FI)), andb_false_r. reflexivity.
Qed.
(** The scheme the server assumes is the client's, on an https channel
    whose other end is an authority, or in the clear. *)
Lemma scheme_by_channel u i : ByChannel sv ch -> ident_of u = Some i -> Authoritative W ch (i_origin i) -> (o_scheme (i_origin i) = Http -> ch_cert ch = None) -> SchemeOf (sv_inbound sv ch) u.
Proof.
  intros B I Au H t T. rewrite (ident_scheme u i t I T), B. unfold Authoritative in Au. destruct (o_scheme (i_origin i)); [rewrite (H eq_refl); reflexivity|].
  destruct Au as [(x & CK & _) _]. rewrite CK. reflexivity.
Qed.

(** What the server took the request for is what the client asked for, and
    on this channel; and the application, going by the identity, acts on
    the resource of [u]. *)
Theorem served_on_channel ag st lv c p rp s u o q q' v i ls s' r seen w i0 : TripOn net k W sv ag st lv c p rp s w u o q q' (VServe v i) ls s' r seen ->
  SchemeOf (sv_inbound sv ch) u -> ident_of u = Some i0 -> i = i0 /\ fit sv ch (i_origin i0) = true /\ sv_serves sv (i_origin i0) = true /\
    forall nm, Names (sv_inbound sv ch) nm -> a_target A q' = nm (w && server_wide (req_method q) u) i0.
Proof.
  intros T C I. destruct (target_on_channel _ _ _ _ _ _ _ _ _ _ _ (on_asked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) C) as (t & Tt & E & _ & _ & I' & O & F & Sv).
  assert (i = i0) as -> by congruence. rewrite O. split; [reflexivity|]. split; [exact F|]. split; [exact Sv|]. intros nm N.
  destruct (same_ident _ _ _ _ _ I E) as [J Wd]. pose proof (read_on_channel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (_ & Q & _). rewrite (N _ _ _ Tt J), <- (proj1 Q), Wd. reflexivity.
Qed.
End OnChannel.

(** Conversely: on a channel to an authority for an https URI, a server
    that knows its certificates and serves the origin does take the
    request; so with the exchange of any such trip there is one on that
    channel, and it is served. *)
Definition carries (ch : channel Addr Cert) (q : request) (ws : list response) : link := mkLink ch (ser q) (concat (map rser ws)).
Theorem authoritative_trip {Id : Type} (k : Id) (W : world Addr Cert) sv ch ag lv c p rp s q q' ls s' r seen w u i :
  DirectVia A L lv c p rp s q q' ls s' r seen -> Sends ToOrigin w u q -> ident_of u = Some i -> o_scheme (i_origin i) = Https ->
  Authoritative W ch (i_origin i) -> AgentOk ag -> ByChannel sv ch -> (forall k d, w_valid W k d -> sv_covers sv k d = true) -> sv_serves sv (i_origin i) = true ->
  exists net v st, ln_channel (net k) = ch /\ TripOn net k W sv ag st lv c p rp s w u (i_origin i) q q' (VServe v i) ls s' r seen.
Proof.
  intros D S I H Au Ag B K V. pose proof Au as Au'. unfold Authoritative in Au. rewrite H in Au. destruct Au as [Ve Op]. pose proof Ve as (x & CK & VV).
  assert (C : SchemeOf (sv_inbound sv ch) u) by (intros t T; rewrite (ident_scheme u i t I T), H, B, CK; reflexivity).
  pose proof D as [wr CR RD R X Wr SO Se]. destruct (direct_target _ w u q q' S R C) as (v & T & E & Vu). destruct (same_ident _ _ _ _ _ I E) as [J _].
  exists (fun _ => carries ch q (ls ++ [wr])), v, (cert_step ag true). split; [reflexivity|]. constructor; [constructor|..]; cbn [carries ln_channel ln_up ln_down].
  - exact (ident_origin u i I).
  - exact Ag.
  - unfold Opened. rewrite H. exact Op.
  - intros _. split; [congruence|]. split; [apply (cert_step_ok lv ag (Acceptable W ch (i_origin i)) true); intros _; exists x; split; [exact CK|left; exact VV]|reflexivity].
  - exact CR.
  - exact S.
  - reflexivity.
  - destruct (RD []) as (d & RR). rewrite app_nil_r in RR. exists d. exact RR.
  - apply RO_serve; [exact T|exact J|split; [exact (http_uri_weaken v Vu)|auto]|exact (ends_agree W sv ch _ Ve K)|exact V].
  - apply AN_serve. exact X.
  - exists wr. auto.
  - intros eof. destruct (Se eof []) as (e & Y). rewrite app_nil_r in Y. exists e. exact Y.
Qed.

(** And a request that is refused is answered: whatever the status a
    server may refuse it with, if no field is required with it, there is
    a trip that ends so. *)
Definition refusal (m : bytes) (st : nat) : resp := mkResp st [] (if bodiless m st then [] else note).
Theorem refused_trip {Id : Type} (net0 : link) (k : Id) (W : world Addr Cert) sv ag stp lv c p rp s w u o q q' st s' :
  let net := fun _ : Id => carries (ln_channel net0) q [write (req_method q') (refusal (req_method q') st)] in
  AskedOn net k W sv ag stp lv c p w u o q q' (VReject st) -> In st [400; 403; 421] -> a_kind A <> KProxy -> a_side A q' s s' ->
  exists seen, TripOn net k W sv ag stp lv c p rp s w u o q q' (VReject st) [] s' (refusal (req_method q') st) seen.
Proof.
  intros net As I KP Sd. set (r := refusal (req_method q') st) in *.
  assert (RG : 400 <= st < 500) by (cbn in I; lia).
  assert (NT : tunnel (req_method q') st = false) by (unfold tunnel; replace (st <? 300) with false by (symmetry; apply Nat.ltb_ge; lia); replace (st =? 101) with false by (symmetry; apply Nat.eqb_neq; lia); rewrite andb_false_r; reflexivity).
  assert (EF : ErrorFields lv (refusal_facts st s q') r) by (cbn in I; repeat (destruct I as [<-|I]; [apply plain_fields; [reflexivity|discriminate]|]); destruct I).
  assert (Fr : Framed (req_method q') r).
  { apply framed_bare; [reflexivity|reflexivity|]. cbn [r refusal status rbody]. intros [B|B]; [rewrite B; reflexivity|lia]. }
  assert (EO : ErrorOk lv (refusal_facts st s q') q' r).
  { split; [cbn; lia|]. split; [|split; [exact EF|]].
    - change (status r) with st. cbn in I. repeat (destruct I as [<-|I]; [cbn; first [right; reflexivity|split; [right; reflexivity|exact KP]]|]). destruct I.
    - intros _ NH. cbn [r refusal rbody]. replace (bodiless (req_method q') st) with false; [discriminate|]. symmetry. unfold bodiless. rewrite NT. unfold no_body.
      replace (bytes_eqb (req_method q') s_HEAD) with false by (symmetry; apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (NH E)).
      cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I. }
  assert (OK : server_ok q' ([] ++ [write (req_method q') r]) = true).
  { apply single_ok; [|cbn; lia]. apply write_one_ok; [exact Fr|cbn; lia|exact (proj1 EF)|]. constructor; try reflexivity; left; reflexivity. }
  pose proof As as [_ _ _ _ C _ U R _]. rewrite U in R. destruct (server_reads_sim _ _ _ (client_ok_ser _ (proj1 C)) R) as [_ Q].
  destruct (server_seen rp q q' _ Q OK) as (seen & V & _). exists seen. constructor; [exact As|constructor; [split; [reflexivity|split; [exact EO|exact Fr]]|exact Sd]| |].
  - exists (write (req_method q') r). split; [apply write_writes|]. split; [exact OK|reflexivity].
  - intros eof. destruct (V eof []) as (e & Y). rewrite app_nil_r in Y. exists e. exact Y.
Qed.
End Trip.

(** ** The premises can be met

    An application that finds its resources by [ident]; and a GET for
    "http://h/" that reaches it through a proxy, for the resource "/". *)
Definition by_ident (cx : inbound) (nm : bool -> ident -> bytes) (q : request) : bytes :=
  match target_of cx q with
  | Some u => match ident_of u with Some i => nm (server_wide (req_method q) u) i | None => [] end | None => [] end.
Definition toy_named (cx : inbound) (nm : bool -> ident -> bytes) : app toy_state := toy_at (by_ident cx nm) (fun _ q p => p = mkRepr (req_body q) []).
Theorem toy_names cx nm : Names (toy_named cx nm) cx nm.
Proof. intros q u i T I. cbn [toy_named toy_at a_target]. unfold by_ident. rewrite T, I. reflexivity. Qed.
Definition path_name (_ : bool) (i : ident) : bytes := i_path i.
Definition clear : inbound := mkIn None false None.
Lemma via_sends : Sends ToProxy true (parse_ref s_h_uri) via_q.
Proof.
  constructor; [exists false|exists Grammar.s_http, [x68]; repeat split; vm_compute; reflexivity|discriminate].
  constructor; [exists Grammar.s_http, Http; split; vm_compute; reflexivity| |apply matchb_spec; vm_compute; reflexivity|exact I].
  exists [x68]. split; [vm_compute; reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; auto]].
  constructor; [exact I|apply matchb_spec; vm_compute; reflexivity|exact I].
Qed.
Lemma via_relayed q1 : req_sim via_q q1 -> exists q2, relay_req (ex_px false) q1 = Some q2.
Proof. intros S. rewrite (via_sim q1 S). eexists. vm_compute. reflexivity. Qed.
Theorem toy_reached L p1 p2 rp1 rp2 : let A := toy_named clear path_name in
  exists q3 n s' r seen, CheckedRelay A L Should via_c (ex_px false) p1 p2 rp1 rp2 toy_s via_q q3 n s' r seen /\ a_target A q3 = [x2f].
Proof.
  intros A. assert (R : exists q3 n s' r seen, CheckedRelay A L Should via_c (ex_px false) p1 p2 rp1 rp2 toy_s via_q q3 n s' r seen).
  { apply checked_relay_nonempty; [|reflexivity|exact ex_px_fields| |exact (toy_at_ok _)| |].
    - split; [vm_compute; reflexivity|]. split; [intros _ _ X; destruct (X eq_refl)|]. split; [discriminate|]. split; [discriminate|]. left. reflexivity.
    - exact via_relayed.
    - destruct toy_wire as [W1 W2 W3]. constructor; [exact W1|exact W2|exact W3].
    - intros k a. eexists. reflexivity. }
  destruct R as (q3 & n & s' & r & seen & R). exists q3, n, s', r, seen. split; [exact R|]. destruct R as (_ & q1 & q2 & ls & R).
  destruct (ident_of (parse_ref s_h_uri)) as [i|] eqn:I; [|vm_compute in I; discriminate I].
  assert (C : SchemeOf clear (parse_ref s_h_uri)) by (intros t T; vm_compute in T; injection T as <-; reflexivity).
  rewrite (relay_resource A _ clear path_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true (parse_ref s_h_uri) i (toy_names clear path_name) R via_sends eq_refl C I).
  replace (path_name _ i) with (match ident_of (parse_ref s_h_uri) with Some j => i_path j | None => [] end) by (rewrite I; reflexivity). vm_compute. reflexivity.
Qed.
