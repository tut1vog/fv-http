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

(** What it forwards is what a client that means the same target would
    send to the next server. *)
Theorem forward_sends lv px w u q q' : Sends ToProxy w u q -> FwdReq lv px q q' ->
  exists u', Sends (next_dest px (req_target q)) true u' q' /\ SameTarget (req_method q) (meant w (req_method q) u) (meant true (req_method q) u') /\
    (forall s, u_sch u = Some s -> u_sch u' = Some s).
Proof.
  intros [(ui & H) (s & hp & S & HP & T & HF) NC] F. set (m := req_method q) in *.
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
  destruct (absolute_read ui u s hp p H S HP PC) as [R V]. rewrite <- TT in R. set (u2 := mkRef (Some s) (Some hp) p (u_qry u) None) in *.
  destruct (host_port_parts ui u hp H HP) as (a & h & po & A & PA & EH & PH & _).
  assert (HP2 : host_port u2 = Some hp) by (unfold host_port, u2; cbn [u_auth]; rewrite PH; cbn [a_host a_port]; congruence).
  assert (SW : server_wide m u2 = W).
  { unfold server_wide, u2, p. cbn [u_path u_qry]. destruct W eqn:EW; [destruct (WS eq_refl) as (-> & -> & ->); reflexivity|].
    destruct (u_path u); cbn [is_nil]; rewrite andb_false_r; reflexivity. }
  assert (M2 : meant true m u2 = u2).
  { unfold meant. rewrite SW. cbn [andb]. destruct W eqn:EW; [reflexivity|]. unfold u2, p. cbn [u_sch u_auth u_path u_qry u_frag]. destruct (u_path u); reflexivity. }
  assert (V' : HttpUri false (parse_ref (req_target q))) by (rewrite R; exact V).
  assert (FR : u_frag (parse_ref (req_target q)) = None) by (rewrite R; reflexivity).
  exists u2. split; [|split].
  - constructor; [exists false; exact V| |rewrite (fq_method _ _ _ _ F); exact NC].
    exists s, hp. split; [reflexivity|]. split; [exact HP2|]. rewrite (fq_method _ _ _ _ F). fold m. split.
    + rewrite (fq_target _ _ _ _ F). unfold next_target, next_dest. fold m. cbn [andb]. rewrite SW. unfold request_target. rewrite NCb. cbn [u2 u_path u_qry].
      destruct (px_next px (req_target q)).
      * rewrite TT. unfold p. destruct W.
        -- destruct (WS eq_refl) as (-> & -> & ->). cbn [andb pre]. rewrite !app_nil_r. reflexivity.
        -- rewrite andb_false_r. unfold target_uri. rewrite path_query_pre. destruct (u_path u); reflexivity.
      * rewrite (origin_target_uri false m _ V' FR), R. cbn [u2 u_path u_qry]. unfold p. destruct W.
        -- destruct (WS eq_refl) as (-> & -> & ->). reflexivity.
        -- rewrite andb_false_r. destruct (u_path u) as [|c r]; cbn [is_nil]; destruct (u_qry u); reflexivity.
    + apply (fq_host _ _ _ _ F). rewrite (uri_authority_uri false _ V' FR), R. exact HP2.
  - rewrite M2. destruct (http_ident ui u H) as (i & ID). split.
    + exists i. rewrite meant_same. split; [exact ID|]. rewrite <- ID. apply (ident_swap ui); auto; [exists s; auto|].
      unfold p. destruct W; [reflexivity|]. destruct (u_path u); reflexivity.
    + rewrite SW. unfold meant. fold W. destruct W eqn:EW; [destruct (WS eq_refl) as (O & P0 & Q0); unfold server_wide; rewrite O, P0, Q0; reflexivity|].
      unfold server_wide. cbn [u_path u_qry]. destruct (u_path u); cbn [is_nil]; rewrite andb_false_r; reflexivity.
  - intros s' S'. cbn [u2 u_sch]. congruence.
Qed.

(** ** Chains (HF46, HF49) *)

(** Each proxy but the last hands the request to another proxy, and the
    last to the origin server. *)
Fixpoint Leads (l : list proxy) : Prop :=
  match l with [] => False | [px] => forall t, px_next px t = false | px :: l' => (forall t, px_next px t = true) /\ Leads l' end.

Theorem chain_sends l q q' : Hops l q q' -> forall w u, Leads l -> Sends ToProxy w u q ->
  exists u', Sends ToOrigin true u' q' /\ req_method q' = req_method q /\
    SameTarget (req_method q) (meant w (req_method q) u) (meant true (req_method q) u') /\ (forall s, u_sch u = Some s -> u_sch u' = Some s).
Proof.
  induction 1 as [q|lv px l q q1 q2 q3 F R K IH]; intros w u L S; [destruct L|].
  destruct (forward_sends lv px w u q q1 S F) as (u1 & S1 & E1 & C1). pose proof (sends_sim _ _ _ _ _ S1 R) as S2.
  assert (M : req_method q2 = req_method q) by (rewrite <- (proj1 R); exact (fq_method _ _ _ _ F)).
  destruct l as [|px' l].
  - inversion K; subst. unfold next_dest in S2. rewrite (L (req_target q)) in S2. exists u1. auto.
  - destruct L as [N L]. unfold next_dest in S2. rewrite N in S2. destruct (IH true u1 L S2) as (u' & S3 & M3 & E3 & C3). rewrite M in *.
    exists u'. split; [exact S3|]. split; [exact M3|]. split; [exact (same_target_trans _ _ _ _ E1 E3)|]. auto.
Qed.

(** ** What the origin server finds *)
Definition SchemeOf (cx : inbound) (u : uref) : Prop := forall s, u_sch u = Some s -> scheme_of s = Some (in_scheme cx).

Theorem direct_target cx w u q q' : Sends ToOrigin w u q -> req_sim q q' -> SchemeOf cx u ->
  exists v, target_of cx q' = Some v /\ SameTarget (req_method q) (meant w (req_method q) u) v /\ HttpUri false v.
Proof.
  intros S R C. destruct (target_kept _ _ _ _ cx (sends_sim _ _ _ _ _ S R) (fun _ => C)) as (v & T & E & V). rewrite <- (proj1 R) in E. eauto.
Qed.
Theorem chain_target cx l w u q q' q'' : Sends ToProxy w u q -> Leads l -> Hops l q q' -> req_sim q' q'' -> SchemeOf cx u ->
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
  Sends ToProxy w u q -> (forall t, px_next px t = false) -> SchemeOf cx u ->
  req_method q3 = req_method q /\ exists v, target_of cx q3 = Some v /\ SameTarget (req_method q) (meant w (req_method q) u) v /\ HttpUri false v.
Proof.
  intros R S N C. destruct (relay_hops _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as [R1 K]. pose proof (sends_sim _ _ _ _ _ S R1) as S1.
  destruct (chain_target cx [px] w u q1 q3 q3 S1 N K) as (v & T & E & V); [split; [reflexivity|]; repeat (split; [try reflexivity; apply fs_sim_refl|]); apply fs_sim_refl|exact C|].
  destruct (chain_sends [px] q1 q3 K w u N S1) as (_ & _ & M & _). rewrite <- (proj1 R1) in *. eauto.
Qed.

Theorem direct_resource cx nm lv c p rp s q q' ls s' r seen w u i : Names cx nm -> DirectVia A L lv c p rp s q q' ls s' r seen ->
  Sends ToOrigin w u q -> SchemeOf cx u -> ident_of u = Some i -> a_target A q' = nm (w && server_wide (req_method q) u) i.
Proof.
  intros N [? _ _ R _ _ _ _] S C I. destruct (direct_target cx w u q q' S R C) as (v & T & E & V'). destruct (same_ident _ _ _ _ _ I E) as [J W].
  rewrite (N _ _ _ T J), <- (proj1 R), W. reflexivity.
Qed.
Theorem relay_resource cx nm lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen w u i : Names cx nm ->
  RelayVia A L lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen -> Sends ToProxy w u q -> (forall t, px_next px t = false) -> SchemeOf cx u ->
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

(** A client asks the server that is an authority for an https URI, on a
    channel whose certificate it has verified; the server knows its own
    certificates and serves that origin.  Then the server takes the
    request, for that URI, and the final answer the client gets is an
    authoritative one. *)
Theorem authoritative_trip (W : world Addr Cert) sv ch lv c p rp s q q' ls s' r seen w u i :
  DirectVia A L lv c p rp s q q' ls s' r seen -> Sends ToOrigin w u q -> ident_of u = Some i -> o_scheme (i_origin i) = Https ->
  Authoritative W ch (i_origin i) -> ByChannel sv ch -> (forall k d, w_valid W k d -> sv_covers sv k d = true) -> sv_serves sv (i_origin i) = true ->
  (exists v, route sv ch q' = VServe v i) /\ exists f, final_of seen = Some f /\ AuthoritativeAnswer W ch u (rsp_status f).
Proof.
  intros D S I H Au B K V. pose proof Au as Au'. unfold Authoritative in Au. rewrite H in Au. destruct Au as [Ve _]. pose proof Ve as (k & CK & _).
  split.
  - assert (C : SchemeOf (sv_inbound sv ch) u) by (intros t T; rewrite (ident_scheme u i t I T), H, B, CK; reflexivity).
    pose proof D as [? _ _ R _ _ _ _]. destruct (direct_target _ w u q q' S R C) as (v & T & E & V'). destruct (same_ident _ _ _ _ _ I E) as [J _].
    exists v. apply routed; auto. exact (ends_agree W sv ch _ Ve K).
  - destruct (direct_sees A L lv c p rp s q s' r seen (ex_intro _ q' (ex_intro _ ls D))) as (_ & f & _ & F & X & _). exists f. split; [exact F|].
    split; [exists (i_origin i); split; [exact (ident_origin u i I)|exact Au']|]. rewrite X. destruct D as [? _ _ _ XX _ _ _]. pose proof (exchange_final A L _ _ _ _ _ XX) as [Z _].
    unfold interim. rewrite (proj2 (Nat.ltb_ge _ _) Z), andb_false_r. reflexivity.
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
  rewrite (relay_resource A _ clear path_name _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true (parse_ref s_h_uri) i (toy_names clear path_name) R via_sends (fun _ => eq_refl) C I).
  replace (path_name _ i) with (match ident_of (parse_ref s_h_uri) with Some j => i_path j | None => [] end) by (rewrite I; reflexivity). vm_compute. reflexivity.
Qed.
